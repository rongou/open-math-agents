import OMAReductions.R_Green14_W_3_19_R3_H4_R1_H2_R1_H4_R1

/-!
The case with position 242 red on residue board 52286.
The binary search tree is checked by propagation of blue sites from red pairs and
red sites from blue nineteen-term progressions. A leaf closes if some site must
have both colours. The packed checker is adapted from the merged companion H2
proof and its antecedent in PR #8395 by @nijv. The search tree was independently
computed for the initial assignments of H1.
-/

namespace OMA.Green14Case242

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

-- Group small subtrees so that each group shares its initial pair of masks.
-- The branch rule infers the intermediate positions for each kernel check.
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group0 : Impossible (0x1000000000000000000000000004000000000004000000000400000100800000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5f6793ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 30
  (branch 134
    (replay 8 8 12 0x14664428dab0c516a5b9d60d332451829a508d65b81394a4c11a4332568c51994e434c6aa2a3081856103e6290d3192bfa9a5081a443c60545324d31810691815359328cad2747b14d09c94201acb71dca1154310db05a15b6e5ab028c3b2b4fb0ad182768d20fb4a41f6e5828ac3b96d2bf23eacc83ec40d5b8a4266d284ed590dfa7714c62c0ba23091e1da31c2b42dc0b74cd8115c0d2569b64e9921ce031c532dc6b15cb50c116a2b206dc905e78ae0d5d5997446e49c89c8dc93934cdb1bf05b8ee818f386e60d1ec0b76e54f3e5335d581284892bc073adadc8f60ad1ec31c4e9469381b61d25850302c7b0db0b50e75150356c8c4fb2bc39c0ed6e49cab651899839d9328447ceb01451dc7b2b59113315b056de76ac456e41d42662b8fa9d11847b664a12bcdb34c28c31c3143b462942738f61d230413a304af23cdb1ac91 (by decide +kernel))
    (branch 147
      (replay 8 7 15 0xf902447b184d501463b9a6b084dc305f96e48a9ce3020c521c488c26a93a00f674a9e199285ab34d5b066cd33ed3b0acba22b27d43ed992841d11d5a761c28c28c5fd8721c2d6a282671ac752d60b285b939d6d04e8358629f600eca13540bb261ac9d1847b0ac8d61ce518ea05d55b0ba8d6879a61ad8c4fb1ec29e28a0d6698a314f14f18e0b6e47b015b2da359a6dcaea3a9ce488448630ea0fb56c1f6564af514336564fb1df0dc94702ad73ea3e09657556e05017556cd3966055ac1bf34c3ed1f56c2d6a7b0215e06fe3339d751466087393723d5964c37218e309aaa293a2030d315947d7f5ac20d8c4354d35145145157f5ad5b6b4079ddf6e5910c8b331e9d2372322c98645e74846e5993056d21ced (by decide +kernel))
      (branch 173
        (replay 8 7 13 0x225451855f834035913069da3e61aa2be6e489565d10a2834caf31ced13b1753b4d5645bf0d383a26e5bf2853357c1d66484ecfb4e414d284891a53ed4551d6b04ddb723c325030769a6015a7d9478656b31c13a649d68189b86649d2dc3a63a6cc93a69856807564ced34cb513d3b21d21013366cc73ec6d84dcad09d03049d1acc721cc93ac206ba86da7220d3b475869a720baba2d39b90ba9a53b5ab4cd591b9036d9357cfb03d92222904e9da3db227db7e09c9a61d6318d2c3a8a578db89b9b621c69cdf83ecd34e415f16179d9314d4e5a74ccaf4ed1f0d528a3724e86e4af5b515 (by decide +kernel))
        (replay 9 8 14 0x1a63041ce0d38147b22424411e3d8c63084856b29e1d830714c627dac2205069c0a3d9121221b657847c8f18c610454b5644306b598a2d616b1853723c3b0c1322e985786441d281aff14c627dabe40616180db90354615158309091f5fd152746442424e83ed6b23cc9066c7b04ea526d9463ac910fb09d04ea9ecca7609c8ea5a8fb0c11993a4a139c2d46acc10ad0e99f67598e6486089d062a9e51834cc5050afe47a06b515f574c47d614cc324fb23cdb21d6d028a57abe20b4cc5154ea1f02ba606e4612848903250318416d2853314643ba6bf8324ad0e8c62698af8759830af4ecad14511f242c093b1483558109d18121957c9ba8ad2c1a7da9a2312dad580818a6a1f0695e8f942bf81b9514a18fc43e310999b60e92246157c43c9bb5a0604a35b50f01126dabe21ed6a8a5792206458143c3726050f2454f090ada2bc09d36cad0d3069a423d9aac0a7643c062da3a2cc85345365943c3227494d044abe0c0abf06a9b2c90ed2826702b02133604c8a8a28a605ad0878484e921d4f696313eced066d598343e42bc7c95ac08a7881b4e26660dd314f10369cb58d6dc851815a878fa922a790e26610f3241b6b59f235887a9e57b321b964c322dca1e0bfb728f8568c087dbce1931857f2854f2bc75a9a1ce0fb0fb0e72450f53c8708909d3ec28eb6c061372313ee0d0a2adb01a3e1125141925a9450c38c94cc6956b53cfb07c8890332c993a6d8d6a286e55f0b598f0694505694247d475b60343caf3b575 (by decide +kernel)))))
  (branch 78
    (branch 192
      (replay 8 8 13 0x45457cd317f11f1335b6031333ed7504cce717f17534cfb4a527103077d878cd330c38cc92c99969c4622dad6ba2bfa667db3615f0dcabebfa6619135b188cc9ad6e6031018b6c1ae88416d3bbee58cc86b56d1e449d1f4a4fb64de70c9aea49c2d421a4a54d2857f01142b0b68aa44ac20a358410eb693716d23c1b63da1a56816991224530b5afe24e4485b45baea0a2a4eb69aa5084ccaf10d4ec4553723c3b80c2eb148579b61151e78a63f17524113336ced8c490514b5a4481aa9d46445d5b99647b5b48f419b0568f650c52f3b224b241b18864e750a2bcf2c89060d8c6296e4d34a42ea21a8aa6627610d5fc5195e699f27db7e0b7205314099c0a69afe86a9a2420c721c284af47c322b5808728d476456d49cd51b737201ecd38fdb93ec34c4ccdb0b59f96e4fb3546e44c6815b934d4d01557f0552dcaf16d2450d5d5d3 (by decide +kernel))
      (replay 9 8 16 0xc89ad1bf1456b52164c182c88acb06d28694306d2a52c8882c6fde70cdaeaacada1a53ec48450ab234ba28f8ba9a51a5036caf34c2b657a06bab3605d42d16b21ced3eae8b321995ac0bf90e699822310485b721e3f34cd564c1273555902bc8705790f1f9aa948c22d6047b4ebac7e1f26084484a5bf34c5642255b304c70a6ab21a629a16b5363f355291851f03554514d14f08757cd52255909655b043a8a3d84388a42d1751847b3b4864695bf5acd54a5036460d02a9a61453326995e4a263851423c32306b26ba8a28f38f39dabaccb1490c90c8e9ad73aca31f864c9086b5930898fe6564416b9d545945f90290a339c0a47382ea40a60e2956cd3021cd5514fb3b60d073a8a0aa1cea28ed83631019934c2d2bd4505fc795d4cc98eb6cb202a9466a87d8608d663b4a16141a2c305a1a0189aabf8752d5150e7064a1a0c91acc71dc0f26a8568eb324fb1e710f19131c6452920d37e8640c437ead80c5bf31d6b4a63f00f220d1e42d2bdf35d631964252c1b4a768d28123158fcada31b0e1150ed6fe0d1875b40ed2260d17f0d5224c7086c3ac391f188d2811486453355876b477d0c8325f36fd6b2d5031ad16d1934854d0b50e9c161b62460351410e23c6fcaf9f644836cfb2853335410307d98e2dd0f122a790e16b2b46dd450cca1ea7864d451b702b2c99a706a1ea7a9a16b118912089514a143c1f6a2a3f06861df314729edbada7695eba88c4a695e28a24240b21c16db840b18ac21a6a69d616b35460d6113313b1753243251f40c584cca2ab685d5bf0f39b72bcd6a4210e1f66b464d3b2da2065195e8f9db01879d03061c694cc455031ad2454f0c9a429dafead81752d56d3e409f0f2b695e15e6383b4a339cad1831595fc23c28c5d4d31e45d40f27d8e9942b58cca7643ada0ad96d2847b00e72259164d5b2da48811423d6d2840543225b42d2d48921ced35527185b9 (by decide +kernel)))
    (replay 9 10 14 0x18795cd5034dbf1160556406445d55f355bf965598343028fe051756de2904885203c91e2b24896a22b5b1881bf564af5d4835997d4534534534a10bc20d305990c42c248823d61145534870a44a46ac4dcfb77c03a60d285a56441275660d7455b08f035461744a107d91e06a8c2e89434e9920c0b4afc9068c9b02e8bce229da043b269082dae8b3205aa664389995ec884a59110cb6e06dd6b10f0ca4276b3281c1a0bf9f2c886456d665ab1450a29f64393712956c1f318b5a2521ab60419964cf969d8705ae3f604115ad094ba27d5996456d49c252322302fcb5b188332b5a8afaa1a5685d5030baa060bf8c3a3f1896a43c520ba9f213961d1f8c40ada8b188f628aa7a521bf1bf47e311270d353d29355e7121051c618fc66dab83430ef3b72cc89486fc4856b3ed450c98fb0d2908b68b686fd93514fb47d5b0e997f64c0dfc66f3b260c99a65687585695e309f634e40a37e7d853de72317cd2164c5556c64411f64d4519153caf0793ad750b408f9123d90e0af1f65088a2316e413b56db947cad6954d16b0baa53188949148515e799e313ec09cbcf1f918caf0682598ce3164dcb14d39682d9b175133b264de4109dc34c51c672cc6314b7f028698df86ad938ce311bf074e338c5cb0eb51e051925a84825796e5ac5691885acb095adc8d2d28fa82d62b072e2b584556e5994361d (by decide +kernel))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group1 : Impossible (0x1000000000000000000000000004000000000004000000080400000100000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5f6793ccf0799e4f33c1e6783ccf8799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 134
  (replay 8 8 13 0x34e0692b5a50814ad07dc0aa6c66cdc3a21d20596575040a24eadcef2cc3acd898e1d05b65783427285d2b89bcef4ec3b2cc52948093c7ec9c1a1e75ac82d9b5b57523d3721a503095e64cb21aa28a6d90daeaf3c1accba20ee5141b71f80a11d4638fd5b036c8f44ca692747c0eadca8a57816a3c91e13acc9450790568f23a9d619b0758d6ad96e2da9995e2a849d6b087b263324520ea1e823c7b5b5b949d750e95140552dcfb06d94216b39c49ca16e59900e72d5394a44540c28c2ea94914b7e0628f65ab7289826e6d83e1bf2d46e85a578a62ea11edf88f8e8a4e508cc8939427c81d5bf19b0756fe0d14d0c149c6293adc85e4f849cad06085527cb5066529184ed1450c54e4751ac916443ea1455b5d10d2a72c8c5243a251275904b56441ce5349db220baadb14ba32180af1ae33876316e561 (by decide +kernel))
  (branch 147
    (branch 182
      (replay 9 9 14 0x1d23149c81032d4d32843d69c7685687c9aa1332d5390224b50489d27687aa2b5a0432478f6143069a6304891b94623324620c76e591584893e41a637e0a177cd33b56b0865918cd99051920c16c0ac29485ad9b0fa8c134c6fced69c8140f911289b02a2b5b1493a072e193ed992053227d466cdb8fabf2cc9f20f972c33701b7e0d306093a087c627d98e439209dadfb4e0d694669821ca115a08fb3672c8f1f6638274af031caf5d4b506062940ca10f4ed0790a11d42a83eadf905c1a8988a73ad6dcbce02295d5915ade73b4355991df08fa1e638c10372bab363d9ce2ea0f3cca2ea1e75ad819649d4ccbead3b220875d437ebac520558a428c8713b2245ac2840a18f5f33edbf1ed8166cd54a40fb6fc2bd6b057d4f21c1e460866cc721c9f06454f82caf56d75066c8707dad6c0856d033057534c61c585b90b5ac2c8840c74cfb5ac9f41915ae1b08f9f6f391e1f66eab6ba9461aa0d33ecc3861db9305750c50ad3ec1ec3d016b021a644832281c621f56060b374af06b0dd0114d569c66c3555f375e723c17531da706e5752240d56055f3748f82c2b4fb2456b0075a06afaeac8c1a3360ad2443ceba95e0e71ec3d5adb956d133e5d1 (by decide +kernel))
      (replay 9 10 15 0x53dd10c0c6319853dd11811bf7d6330a791fc66899f73b81f2d39336fd910cc9f2cd84ed29007744c66c5ad21284d33e4d56041f22d6cc8a796b1ecd50c9c3201549f355d1665456dd5f0b5ba2057c0694b223329cab604fa3e5080d32856b6e5990f3b7e2d6e58dfbea087c6732c62c8869444c489f2112326252e88c2cc95f35436e699cf1931b9018e4490f1fbbe64d9947c206508dc90e0ccb728c59164c36e37243c7e0665b9462c890ec9ceea785b84a2dcbcecc831d9914f1a72dc6e519b326981ce639121a734c8cd993e43d0b55f5d5810fb03963da31225b96442b446634ecd9a6579198dca0637218a2dca13ec871a537239c3a2cc8ccb366ea26b5825318b220482d3ad644b3202251f6fdb902058fe9d6fdb98c59166d5b0d2b321a5664f900d3284ad5ac3262d6cdcae08a34eccb225b93b8c1ccb18aea1d214f14f1131f9a65087adcabea29da229644044ad6b093a014fcb724540c55849d0d51ce2744ec4a434d5f56ced2bc1f3188638d50f44a41e95a0449a6183584fb3e460c5fd5b4a49d21d450c89813e4322a2bea18228ab080bf91f1fceb148274b71453b434f3283e48f2dc514ed2d5910f5b9245ad (by decide +kernel)))
    (branch 173
      (replay 9 9 17 0x3a2dbadac88e88d20b6b96c88c88697e5ab01d6a7b4ac88a285156d47c2ea90864d4523e7cac2e8c5202436dc57ca7bcea2b4a7d5d16648f4b586dd753ea25969cd2a9a1ba064db78c6571a713953c4845143ec7b0af5ad0357e3f12108717535a3d82ead3abeb5a060ac0625969c53cc1b4aa69aa4620b564c28ac9a4235a9cc523aa521d103ed1f31d5f5b429aa7a42073a52332cdc329c9f2c8c1a35626753df5034db74a428ad584e5e7436cd98e0baabf18c1adf881961082d1340c1f30c889a8a9cbceb5894869d9b0a789e0d5a9e578c321a8a14524428a9c8dfb4e36e0afcb30c8dfcae27c861bf8ccd588a069a8a1455d4c38f29c9f7028698738d22426480a10b5451ecc5184ad5340a2c66899ce20b69c448569d68f8c3861d151751d31756fcad40d1323c20620660840c53c28adba4186cb718427f53a30ccb18881ada76aea2ea86cdf8db85d56d7464320510eada28ad6ccb18ac30181551322a22a2429d8645211bf3a2baa2681afe4e84dc6ad7f8344370687587684e4272f389c8874890b63f01c8f2bc16d1da4491e819a62863180c3ce834d5b4e0d23241141a415e3d99230a9e2424ea9a2da09054d6fc0c2b5aeaf9c1a76c6628a069c865b96a14557d6b14f040c911dd4504ee3164c534d34e51f02d4ad5149c85b83b4b501dc9164d450569b69c9a6c8a2619134c36c87053633864324451d11373e50331c0d2568349d20c22754d0744142b5a52f386fd9353c693b4b74862906650302aafed282c2d6850ada568a794d12116d5d60328c48461da75fe3f74407ca9eb5a0617f8fcc51370baad68194214f90cfc82de19040d1323c2728995f2bd6b06dd9b8645fc5b67d7454f8fcd36460b0f5b9 (by decide +kernel))
      (branch 186
        (replay 9 9 15 0x4889646e59b39eefb0226ec9a260cdc62dc937514026669bce6dafe20510f069b4edf869dbf2243b66c40d6b3ed131131831a716f189f603eddf5adb96654557c3ac744b5102ca21035ae752740dca31645931b906990ec9cee5a80a0b73ec3320db43cd5b7250843cd5b72c895e11fcfafa8d5b7243a8a06db26e880b7466a2942dcb0234a9e76839e40d6b6440d32c8db8b5c06c888c47b3ec1b740732b7e9f51f66c0fb8a5a708791e0af21d873540b557d0f47c0d3caef980c21a58144cfb6fd030835f340c80c3ce6dd9b8641a444caf4a421e57843cafb370c95ac0ad67c8d589cb7e17f6fc1f61f6878dba06af88763161d9b306d380f92d53979c40c834462c3881a530188986d9f62061030d31ecfb44d2966c22a40e031e71f6cdb225693a034ee8cef3ea1e2061bf40c6b47c4fa3561033b4b582d9144c3d5adb908711f08aa9f0595e20557c4c6fa8455d30966199f43d6e56b43c66c3561e7835a76e40dcb5669a1e2068f82bec8b7206ec7edb83cedcb4f0186e5e76ad8144e0b00d396b1fb7248a263acfb5acf96656d1bf2052fe17f816591f31936de196440c9b6f0cc1a40a20d0835bf66da75fe291f30645e78c5b7865813e402298ac8c322d62d62d694a07328416137515ab5acad07dc7e19343d18abe452326bf83e6e8c0b2c84a305b6e5fcfac668c4d30b581d71fa067db6e075b6e81b0216b66c8c4fb5156d2760d057a8a0ea6082d6dba72396c99222721035ad290326a7c7f0589b890a9ed5877d9b0206dbb3689b227da8a568206cd82d630b370cb6e09ba9f1997f64c9d875b91836954d (by decide +kernel))
        (branch 30
          (replay 9 8 16 0xfa837453cdb9f263ba2356302a7b3209c836d453ed1369c4e599306c8814d66e750ac0cc90e7c8cc9d2d38d68272f9b5a87a9a69b0e1a53e428a2768acca24182df502ddad4eda560434a34b069f21aa17f8f5330d36dc83429acdb6f0c814f34c7b012287a26864d3374d69aa36e5fc8ccbfc522660d2c1a44b6f0ca9a7cb02e884e6191cf6ad995ac7e416d4e5910909f2e8c52010e5ab5a7d82d6e8b4ec38b584e9b61a67cb22b69028d51913e46b4c953581584814f38d69068e8b5af386b5933be36e193994fab5af3ad7148814efb5a39677c2598fd1320579dd36de0b0115b753cb58cd9336645842c2dbb32b685863d07488a0f9644452448c9604b5994fab5a03eb199f215eb5b026a82c2c09b6b691e8604dd9948a5f56b420d3a4b0b6ecc8c3018698fcbbe37e1d174c43118cae0f9a06a2ad6f391e0d6bce698818c0a7635ab5a8b148302a2c52192e9c160d335416d8c58134a231605ad5146b42336059b5340534b744da5744d6ad705c323321aa15ad6ad607ca317456d1816b56180cfb057a2618e3082bce98c123c18e3b9ce3a8286051330e94847710c40c35a3a5032bc09d0aa5ba0618e43a423d86386d8d386da7699c0a206081c52c084858166cd2b7e22986411536caf2dc19399631325ad23c6b5fd5f (by decide +kernel))
          (replay 8 8 14 0x17f6445b4694f974451413b328c8bead6a3e3a214d09b9a62da2db3ecae43b22508193514d54a435aa29a50c2b0c5214214d286331bf074b5a90c528fc3600a1694fabce6aba2cc8cc8d28d2b5ab5833281a6608991e3a464c17f4ecfb1ecd54a54557d918340a42854d0d51145b444d21028c629b6cd86961919969d6b4e43eacd8d688cc99c3240a28a696198a434a2ad22a680c534ca30892dd1312935b01899afed3ad61135ac6b6031290b744cfb02d50f34c12257a261f26b4bf8818818f221ca14847b57cd53740891914556d28c118cb251a661f65b54534aa689463134a33625757c5154d35a6988a5455b52918710cb26c89019911018b69b6c3c52d388f58716d7d5ad34a7c90c89d51347aaf8c38865616dd6d664d527581 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group2 : Impossible (0x1000000000000000000000000004002000000004000000000400000100000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5f6793ccf0799e4f3bc1e6783ccf8799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 20
  (branch 30
    (branch 67
      (replay 9 10 14 0x81b4e0899f27d98e22661c66c7b39c53c5153306093a35a9a09996a1f64e8b6ba73e8e88535b98ce050dfafe2660432b439c2b36c34a6d96ea7c8603b4ad31c40a2dadf9da06d88f96e4793a35a26a7848436d8153d3b8c5610c0a9a016e5ab2289ba616e0b69b6e88d6a7b261812da1da2765a8c2b0c063221d3436c0834a7cb5b14ac23028654d3ec13a898f98899b65b8c75fd5f0a312128457c2becc839cb511528461c2f1ad4f31c08923c9d06091e3584e86449d1591ae0d43c6946e4e70dc9a687c0aa682b2478df8fb39d1315f114c32b5850b4a0dbc32cc98396444e311831830ed4d43ced5d46ac1da5b9f61391a41593548142f5ac9d13b29e07ca0639d4f31d6d4544cc6943198e0b68c714f30e0291eb08b085196a7d9ce8980569b63a46e42d66da2ab6a26c398e43a8c434af388aba3058835211ad4e430eb6a2b28a6611e1450a110c66dcf36c5155f31c4ccaf96e81a3ead8448ac84486981a6af8ee6a8c27c8ac84484485fd1523c773e5b72744e40fb53c372b093a0b50ad31d5f8f47b0c08757e4565d169cf95b422b945d10745916e460d4f8a416edf86dccca26ba8644d31990ba96e309aab5834dbf14f1458c57f069abe0612dca11ceba9f21bf0adabeba8878af9f6b5a063027398f0c88c59304794f285750dc9ce63c0a3020c2749836b41b9224c11030c718c31c613a56d3b527 (by decide +kernel))
      (replay 9 10 15 0xad24e15a07b2b4d316d29a49c9d23c6108fc321915ae0d15f073ad689b72039d753b60d2dc89191073c3218ef9b3208f19156c3254f2b428aa797514f5fc9d0638c20e953c7e4fb325a553430415f39cb52241b6a2b4a41a47a37328bf2cca1a0f90609f229aacba3068c8894879cb52250d03048f2742b5ab535b93ac5505b93a0e9184c714f16b61ca315f0a2a1a769a621a4a24ea6e0d574415a3024e96ef3b4a07b27427d69d5b1a52297450d0e70c720615863863b4a2aa9e3082b41216fd8128ce7057dbf604b73b40c2b08945b9275371a51a57e41818648a587175694f9744fb32429e2318cdbf12113a9bb72057d032dcad0ed02be5b9f681aea64b4a758d2031aea3a818a218ea2b20c618250b723491e1b928c182478299911d6639b641a0e731cccb0241a41a5a86e50f0fb49ca15d4b71ec16b0cc9b92dd9156c7b0adaea2ea5649d28c2724780f3a4eaf91e869da17f79d37064cfa876c630c98747c093ad63d95a181274b740d91023ead8c62244e41bf1ece70ad3550d1dcb70228892dc39c39cc08302f385b9f622ad68182723a9ce05fd6b10d0d354771ec8f2d5130835596042be8c5bf047d9144c9bbcedc9d669818428c508d207705a8c66391323c518ea7381a48f06284e4693048f284db1ac91 (by decide +kernel)))
    (branch 78
      (replay 9 8 13 0x324872854d0a60c72c25a8188184f90b6ac2302189923b90e161324324530648ee508d2219068c0b222b23559b0bab36dc824ef3afe09998ea78b5a0556c73b6e251745a7664183694fb0a116e089604c99a532448428cef9a544d7514511e1916dd7f56c6153439c39cb70a315c2d60914a4b706b31cb50dcb32648ea3ea2b234b14ba242edc8d2868aa29a1ce4cd75034a261222ea50a670186a8452e8aeae983024891e94853c7b05d4739f2439420d624414c1ecd51a48f1541293547b16e1aa74c2d6fca522a84fad3ba7018a6853494b264782b513060e0b6dd4d5d6191dd0304a47b23c0d523c7b1e42dc2dc7914c0ea7c8d6860cd69daf3c524386a8870c10488f69498e0e72443046b4345549c4501548f306b68324154d51dc2dc69d4d14d06a96a478ee22a060d36b45b428c3b23c1d69485b521112bf8a2c32a68514771450896e43ec551132443b354610b583f23bbcec98c99da3087588aa9e069a9a13353477185136046dc4dc34c29ef9ba2dbb7e30e0d323cc729ae9a06ba84484555f118c0ac386d831d189a63325ba3e8991e1a51a75b5d3106ada1b911521c22936e578ad871860580c18e909150a294d1dd035fd5b0949ce2c22c20ac8ee309f26a83e4d339c8715f1bf15f69cd30252228f66081dcd3584e707d9a6079c8f5acd31ecd55b40f63048707605323c1d98e0a60ec0a64783b31cb700c721d5f23d755b4ed49c2d (by decide +kernel))
      (replay 9 9 13 0x1a4534ed01750d647a1a16e6396a0796946918c53076b3207686131d450ad1a5a50a6a520b09467c86395a4385683f2d38c2648d3188860eb5d51480ea0d5245a7965d166439c0ea9398e5341d2cca1a1a629e638e8a9a4523a2cca1a6d95a2a81814a4285991548f039d292d4910fa8948949ce0f38f27c90e5a91e10f07916e9392216d1e4f38e90f966487284ed0c702d48f18e4e51314f00866d98e2a9f690a060a11540e918e3da5248a4e02859923c5505a8f6094a1eb58c0abe699228695a228b08645bf79c1ab3f2f39ce24301b3226e10c4e5df1e7272094b7e89b6e4664e5df56c12164c5518a2d62d6508db8aa105942f393977d5b079e1964428cfb0f3b220a15145fc75a527d98e30e4e5df5d42d10290e242228b0860c3256b4aa6826f02b7e0c891ea287d42ff46c62c9a72f384e65111491e093b26f3a732cc2e0a2bce478d58c92d424ed589399b1925a98eef86382b5b91a5a506e6517e5994361d (by decide +kernel))))
  (branch 42
    (branch 134
      (replay 9 9 15 0x31874c6643eab5a0621a261b67596e19224e1bf40e6323c6fc37e7dafe1d6a7b2651864d5f0d558420636cc93ec24ec986a87d881ba621b4e23eada6611543c6653906d8af942d3a66a795e0af1a41f6cd87d9b64481b6af9f615e0db2bd815d5290bab221457d5a78a441ac98d58482f9b7e7dad6175145874b71270baabf19a5217f6fc37e89b26b596a0f3cc70e8cd866e8b0dbc8746ccf2c8875bf0a2bcec9c52456fcc0adc86e5f91d1049de757e054cc0bf96b19920bf2fa8758ad946e8ad6cc9a608a31c06383134ca111eaea1d22b64cc0d328474c162b85e639127c96e1811ce578c0ac2648a686d9820e70bc6e4a3015c2f44c53ca32bc3020d3604c7133324150c08dc98e5b873992b096a05b9922b8a68c11a4a12249d11514d2840b75d4649125a8ea0938c08123020a86fce706db020a85e049dd15ac5ac6316b0ec0907d75030afea686e49cc0a192c181b6a7b260b56e46e5752416655f4a43d834645148515f56663d093aea0e758545161694075585b96661d2b46b (by decide +kernel))
      (replay 9 10 13 0x1d39645ada707d8f3a9eaf80f653db7604acb4ec8839c80cfa9aac08baab20c9bce6a853d189aadbc32cd849dab047b56bf8c0879c9de596ad6b82db906a98e23e69844c53c9d2d4e70b5c1614f3e5815843cea78a782d701abeada3e14f66c79cdbabe266949ce5082745ac8743d3e4a1043b6e14218e142648d67381b953e515d475091022b223e466c41af3abe308f69495a7db3203ec3ec630bcf913b29e244770baa1e15b4ed2121ca10d28860a7a8ad5890829f1fc16a2b6e14f5d59310308f942a2912112d2c3a1682282c2d58d5b4aa2c3a102abf069ab4cc0e9514afb4a7d8dc86449b81f6a2a42a7b730eaea0a295e3e5b71b706395e2723ba06322d5b4a02db19b6e818db82d7058c281a8b0eb72ad95a1b932453c5182da30a9ec981425b8d29923091240a0908c21823ba9ec987a077ce7225130908916e54f04171fc667d8e8887ad6a7b6ebac3216d53c4a5910c08c98ad864d4f744fb5d4616e57f2754d (by decide +kernel)))
    (branch 53
      (branch 80
        (replay 9 9 16 0x6fc8a83154f4cc34eba880d9110cb22d58b59ab1757460d66432239e0b6e55b00b435681b727c8f22b63a2d38891d5270909ce18209bb730eaea12974416d4a434d45875b956cad09099226643c29ebaa427385b80c23d8896e4c936c9d5341f61b915c114792725a96e1032b4e915b187062a9e18aada0616e7daea20618e5a9d2738c183d8c157c37234ab61924e84e8c91d4db4340d2608184749a65a815f8656b6e56d2191911d1665f51270db4dda58f41921b90ad8c2ccc1a5baea29e14f5d5e70d30a7aeadcafea693a05b96aba8ccc7a30424e1a4450ba8c21e8f6628318f919905b54d0b4a339c16a6983e5590869a6648c63080b74a4e713c06993a1d96e3491232649c53c0188eaa7b320b56043d6ac1456452719917f864666054a55b39c56c302d2a9a2b20e9564d3034e879b618a7da9e1b624e14f36d0f0f449c1b70d8fb0f4075659313304f31464c2ea308c14ccdb16b12149c5ad8134d45834b71ec433b4af016b6e60b1469390582d5033041d26089e57887401dd6b0bd2734db904f0fb53c0c734cc149c2d5d47539c0e88dcbce569f21753b40819ceb69da169820d21da168818f66291e3723a40a6a1eba9da1753b42d3043a40bf9f21e8ea3a415b39c7b2b44dc3b3b4d32bcdb2443041276ad6b6e47443a411274b6e16a1127496b0bfad616b56db757ce78659916d09d276a2899c0a2be372ad834aad9b64ea3e29e29ebaa1ea681f22283b514348664f93021925680baab6819a6939824e860819256a8a748a2818cd327416e9382dd270bd211ab30629e1ed3743d750f41141b949d750faa4f1e87a0d349c9d127182191664e95156d09da8a2da206ada3e1b951453d7543d4d3b487 (by decide +kernel))
        (branch 125
          (replay 9 9 18 0x1da0af060428ac998123caf3255f1ec3024e8348648ee15f0c91a63d8d2478c25b91993b075a2608731ce939c63056d1f23c0ee47826e3a5291ec60407766c7b23cc92bcdb03084500770f4171ec610f2a295e3f26947e5611a4114061114c951405a308ba88a0f205a0ed32445185452bc34ad6894ba23491e07695e086638fc9923490e5b85b83246123c3f26947e5612dc13a638695f93248f1a40b523c7b2441f93246921c6369c1751611a40b0992898d2639ce319465680ea0e90c545054c7003d10c3082a5798e3483b5030ed1b91d2af95e4385149d0690d39da1a7324690c91dc2d0d39922be181324691dd132b4db02745a95e2b82d4570d22783023a4c92d433216a3a8f607747c570eb034d752d457605450274771ec8709d1a40901cea68b51dc4303e4af18e56827476b026481d6c0847cb534d451811a45703b0ae21c0c92741d8f608c5136049d11f2d45704e8ee43a8a09d0a69932bcc72b437e4e88cc30289a9f0cac2648d21787a0a8568278872d407aa69189d264856821cad5846042d46e55b0bc4e46dc5714c6040f46045714e0d10ea280f55f1b956c302d29da3480b31c3106103c95a2d50d069058434d4d1dc430c70ec612743320274ed10d0f2bc1812743024e9da7c98e0274af3b47b644ad0698186195846902eac098e2c21a6a68ee0a93a1da3a99201f22bba2578604c7031caf5d5a51a58c4ed83431c40a648b093b18b5a5a87a1696e0d21d62b634821d612d40f88607531c43829ac093a348621396e41a461047a292b4244b50910bf99b6e6315850d1610c724428c8a8d20870b716156c693240d36b56105698e3d96a18358428c43a9a073aea29a0ac1a768861752d41225a80e1d8c24e85a3191205ba9e7583ac348f21780b47b1460f86d8579ce1b60af64ce707c9109c8d20d22743a2454772d43e59169c2bd5921cc5 (by decide +kernel))
          (replay 8 9 13 0x252a289103095a4e8308628890450229821828185608a18a158ea29e0e8b4ea2a265b91e57831d4505a489ce07502d2b40a65693a578169220c215a24e1d2122122a2aea0892b50f44caf09d47ced0f4d317503a48f1e41124a43110d0792742d1d4e7021cc7244302b093a0c72d613adf85a1143a25789d1d46ac2b6cdbce10339d4f21d6d0ad874527416dc8f21bf16e3c9d2869f2049cc51d43106106121c4502bcd31820c2b685a1292bc112114d301152740c04539c7b1d6a798e4795a4e87c8939d607b31d0f021e47a2643811274848844a8aba82254543d132bc3025ba3e6987a7696a1da60c304d3076a8a05a6083e10d6e41859909099328860ced0168f6184b51131830dfa2660c6353e430648c22261d12ea89c36434697d43b094b226647e48a85848f0d595e9da06bf83e62949da72b537 (by decide +kernel))))
      (branch 105
        (replay 9 8 18 0xa28f6448448eadc8584630e75d4c915f1ad4ec10d06336d5f0ba93aa68c21e86b4b517553405089abe18e1a71426d87d8ee8fab602d4e91ecd515f0168f2899ce93ada0b51ec0ee0f28991e05a4481128996a2185e06d88a1421dc1e5130bc7518c1e4112168ea29a8a5785ad130af8206c89f61274a42eaa6ba2b5a263b821e6d91e28447c28d271370adad60ec57c1d10bdbf3ec604864db1d2b587a3ba266a85a0770af96a1a71ce6a8ee4788f82d647b72899b694849c49d2956c5d54d3a44505154d08987607949c5fc0665e76455b5ac0b42283b6fcb744c8f355b907911f0afbbe0604a68ee3085a5b91e89814d2dd5f05c049d6b1dc302898766a8c216808fb4e508866d88a57a52298f60449ce061224514b587a3d80fb0b4792741e4478f62d61d23d84e815f61e030bc2d093abe309128981ab56cb52d63d95e6ab720612dc23d158a30ed1e47b05ad0f0a68c2478f61ce49c6e45347d5030e70ed3ede76fd0f1142d63b80b7814fb1dc2746122436e1b757d1f0610fb0f50f2dc2eaad83a456ce72d44515b18153415b2d42f076081b2217856c6054d0bc0901c2d049d6b40c9b85624e0ee14d2755f43c450f48f1ecd544c4cc0a316b0e90ec5ac9b8128982b68996a049c8f44c2f5ac2b3541275d4a691e057d7556dbf093a2617557d5b5acd50b46113307d52723e508afc567487d55f40615b51515b566d88a3d95e948c648857ccdb7e1131216fcfb0ba8449da4787a14d181434af11f0ad96e0899b644abe4e9f6cd84dd7504ed7f814253069da86b26dc8fc8b0861e2910d7e48a6316e4fb6b469 (by decide +kernel))
        (branch 118
          (replay 9 10 15 0xc73ec430bc1a409e3a96a0a8348df8b5a4e17814f1ec431a43320f8870d23a8ad8df8ad879d5b10c613ec24430207514c7d942578f69385ed381b610e5ab024880b524439e9b92723caf1ec610ec45040c3c9b62983327d8db14c8701a53ed6b0bc4305ac1e4af3ecc70b58860ef8d257862818a6089869324451847b04dcd56e43a87d88f98e18e14c750755b42d1810914a44503110c82448f06924e57bce178860f20f2021cfb31d4f3e414663a1a07b2bc1b9514b707931e4156c3114d030578f6044cc923c6905c1b6488c90899923485e0adb721916e583056c44922bab3306836cc75b42d184630af0a783c8c27391e19969c29acd8578f686806914e0d0b46e49388a47a6e26605a1e749c450a68189082dc4eca7a6e29a066d9421593a1613e40fb44c3b53c3a4514a1056448159461d166c07621856226226218275a53ecb71ec57c2bc3ec2f3a44a474814c36ca1644fb1ec1f6c086041131ec153254f21c302fc87da9e21844d0f34e0c9b72508dc864db92847b90c122d39f6178d231818c690b71a531c1228988a0739b657843cdb05ba1e1d60baa1e948c6a283ee0d12918c9d01c3b02bca136c2b089834a73a261f66388a1d82e47847c2b0dc8d21d23262b61f64ea063acdb2444301ce6d8758d21583a49110cb723c0fb43cb71291913a46443a4b736c45028d0339c14281992056ca140ce708f081942a280a15d50f4a4072dcdb18caf0bc7b1843d (by decide +kernel))
          (replay 8 9 13 0x4341d4b70fb2065180acc90a30319467380b73ed5f40d4556c0e9224fb07dada56ca349c870dfa9a57c14673ada05849d39d03081a8a4e48756c0a3454fb1bf07a75a1a348302a7a9a302af84e415f39e1934eb6a2a2da2721f6b6a2a0610d596a3c81455ac7b2dcfb39d1340d5b0fb0fb4541872be818fb39d6d49c1b67d8cca9e3023323a873903056dfabe0c91b63a828db92c234ab68695e07921c6e4690d549c0c0c1b1891208f98e0d56950351451527a2d150cc9d230e251664e932433222b02ab6069c8718cfb03ed5b0894cd0308720d56d1f57cc736d6d1912da08af98df8b6b0e37205a3c89994302aea18e0c940c8cc0898650357cdb0d50b5a060c9584693a4b72bc3ec4e60521d5b53521 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group3 : Impossible (0x1000000000000000000000000004000000000004000000000400000100000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c7f6793ccf0799e4f3bc1e6783ccf8799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 53
  (branch 232
    (replay 9 8 15 0x6b54534a0af28c406c99b61a5665030dca8a696295acc10349ce08a40a7d853c2d314db03e42b6db929286776e415f864879ce4323ec864c536c9d0f46e4039d270f51f6fc6e46e52982ca13042da2ff18c0a2525655f0adb263223a8758cc8adafe6d866d933ec49d6b57db700c92243b024b50182759f22a852322099abe5b9f60509f22aa4e2282441930e9b4e999b6579423b853cdb0df9330c09a65a95e5bafe0550a139c224eb2dd270f5b943456ca79bf146093b36326a7ab60515f38cd936fcad08926e093ab6cd9f206de051b77cd936fe590bfab607dc171fad6cc96e332462c98cdb7220347c8c480c64cefb36b5a4e34a99853c64d6b2bc8c51f6dde70c8d1a2b6462dcc0a3be0dcb22938372c8a4f02ab6cd8dc8b71b91b92de05515bf69ced5d40c1063b7e89a1ec98102d1adbc630c87d5bf8a5451f5044ce757cc56043e4fa85fced14f114c0a32629edbaeac8874e0b5fc2b6309f64eb7273c0dbab732c621da0baab6dbc630c8a28a2a1a3ea3ea7c8815a71bf64db944d7f8ccd31930c9bceba87c86059b6e60b19b0dcc360dcba6a7c1650afe1a70d3b227cc623e61e7966316e4fb5b54d (by decide +kernel))
    (replay 9 10 17 0x2726945b4fa92914516d4ec7c82b65fe29515f58644cc114c1b5a10ec0a1ba3063aafe948ada3f26e2be0e93746dd0bc3b2b81ba43a27243942ada2995e594a6196fda5644cc8d28cdabe33614d8642bea6c7ec8c163362dac18d5856dab3e4945f579da71ab0d6cae90487520a9e034de749d9b57d911830c1b6e15b49c28b05a9ed5c321b766c4348754f6ac336128a8b14c3321857d91874336c884a2a2c530c8646438766704a2a2cfad58226245456ae190f9a2636eafb372cc1604eb332ca1d1b7306073a4e43a7da2701c5210eccf01c82d3bcf1f866d753023025a866c3cecda8b0c9208f3b36d3cb318ad62fe15f8c46ad9b0d5a8a604a169c5d4274a143456c10f27453ccda1a50a660a2c63328cd88c4cdabf2ba1a02b6afa5230a9a4e9f70282be4e52739c21e57ddf07c9d22b6738618fc60464d5b8c5130d390d5d415eaf9392430e828aa6cca15b5349d8c4fb09d46223139c0fb5163143de7069a4e1b6438ba87390f2b49d8fc11fccaa7c0aa6848a1a50ad6e981db14ad645285d93069abe1913b527076b220613b6312de050c0832274c072cc5286803b4b55ad819dc24ef9876874a421d369c899de598a42d4452c88648516317ce053b6654a413919b34a5088a4d395ec8a1a5a894836e8d2521b6c896b514053e055d41f6a28ab1fa264854d06dcee3ec9485a8456450d2b61d0d28a297f5acc106dbe679c252d3991304874904644c18cc28a0d23c96f14a1a1328db244c706383d224d3193133c66b5846319c0ad398234e3227c9832dced5d40a29a6c0b366948146461d08cd6b81419b6dd6b1e764c64c466c98b5a52db9f2bac320d364c39dd35fe3f5349d6fdb9 (by decide +kernel)))
  (branch 220
    (branch 30
      (replay 8 10 12 0x7483a4a79aa3183a4d50d553c0913a4b714508908943caf23ced1ec3141222247b02bc613a4d549c18e818a780918c4af030a9ea2b26ada4eaf83cf1f8c193a0f3c7e3064ec062991e13b57c1e78fc60c9d23d4f44d0f2d4434348484693b53706309110d13b23e3156c80c57d3b049d452455b2744ec073a4e69aea1aa22b64cd357d5b2d41e73a2af8309ce1ce3ba4e0d29b89b82069394d6fd9309d9b6afa3eb580b72245344334c40c0a2a3e3b886638304f91990775149d08f3a660c664185452743b43cdb0348c639c1dae88e71189a6dfb265195e0e914631d0304509083b1a4ed36c8753ca1 (by decide +kernel))
      (replay 9 9 15 0x1019ceb682be69df3534611394825343326ac3cf01b4f2c9218fc0cdb56f3cb318ad60a2c6332895d5f43428ad390d132c6302885cfb2854f034ea6ccb1887d94216d56d02b22b5ba60f3b4ec886de8d0fb4a43a416a4f90ec8894ad6a289b91f0040cfb27d4f5163f44c16ea7a42ada9a1f64a40691e6311d50d6fc462a28c880d36de2b8fd2956c1d38c545089b6e3cebf9148a6a52af8486290afb6ed39e78c55b74419319969d5f7444a5d3056d9379ce981f63326dd5b64de716d74ca147c12956e31094a1a50829a94abe2ea252e9b4e2be665e7056ced8fc4563107dabe05352934d5f56ca147dd18154f1ad43243266c3371fcee30266423112766e4399d7569de7057da7326ad86dd7521a2430e8a6c627d849c43e3f5d486821f208c2a6942e9853db7024eafaea94ba62ea86c5d56d0ccc5619144e5112914f6649061b82caf79c64c332f383555f86da7193102c663ce76b4f18819969de740c12979c455d369d932851f7456b17532207d912db83ec8949c087354fb05d4d58c41aaa791e89a8a07d87dc3aaf95e0fb6dd0325703b5275d519b6ea2a520dbc0a1b73ee297443b52cc6290ab629a16b57ccd830a9a0fb2d41518c0638c2898d20d222a7c82a2d60552252701daafa8a509b63021e756c36eada8aba91983b4d37440ac0938c24894231c62c9a521da0ed996314842d14c1753ed1314536c34d211151f6fc9d (by decide +kernel)))
    (replay 7 9 10 0x49d5f0b6a4efa85ac93a76d28252b69a53e59106fd935146fc1dadbaea818ba81216dd755b6193e413364db70b693716d26ed3cb2fa82bcd5049d9b47c8aa9e03ec6fd03275755b54d3e5817440a7a038f53306a8c951428a4ae2eb1fb2244b361298f44a61b7d55b74599 (by decide +kernel))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group4 : Impossible (0x1000000000000000000000000004000000000000000100000400000100000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5f6793ccf4799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 163
  (branch 191
    (replay 9 8 16 0x8752930225216b1f70bc5210d3e5156941ab8752930243e24e53466d6d79db972c1d20e7ab694a72c8914914b2248a5b58186426390de72177d40816198fdab34ab5c16dcb5a1cb8642da4487c9927e5811f508a9f6b690588164387dad09385b9def3b96dcb320bac3a949811290a2c2f148c0a2ad2874437e7ca4ec09028d5b7edcb5a66421d4a6291991f6332252a6b22c0824eb685b5f923f05acf921d9663f8660b6ac7e453c8744fb0cb027cc16c8bcedcb97528df8f9bea114cca5a84eaad98302b723071884dd990e737e2059f539645cf0c9b56396dc82064ec3a1996e4c943575115019931db936d870c9049cc923c9d03e6e89868198e1a61ad744c3069a4e4396aaf9f247e4546ac1b6c0b5a1e7945993e437f1f9151ad0d39838fdcb1ad6fcf902e455b6031990899f2b684ce670c98ad4d02dcdb16d3bc3d0ef66dab15f118c52d68fc8e8a2adc9158184c71a41875ad6d0b6a4e4f86e48f1b99141aa5a83024496a7695a639867c857d6b21a10d61c604e78c0a9ab5a260c0b362be6e5ab61c406d58afb9e0dc9a68aa9ab59865ba0616d44c56d27090e1b81430e6d9f980dab1bf040c9d27d5f0e5b3315830811e64b02768d215a1030f38b689d57e030d59bf6e5f934e570b51270d5ad6e780a51379c6b1dc8f0ed05691e4e8ba83370faeadc886889ada05b5ab07d031a616abe5a83b88c5b929a47946449867c849de71130e8c52f98a7837f14c36898a781126dc5289b3733844de70afba293caed583327cb5ac096e73856d5f0ef53c4e4d304fa064fe998c0bf2131a7d15d3307de7086c861ad946171ad1ab40acdccee78694d58873e46b46b4fb57d274eddf (by decide +kernel))
    (branch 200
      (replay 9 9 14 0x1f91a51993e6190865993e494bbe4621120b50f43c9f30cb5634a074c320b696ae8ad62eb018355d11ce0b723c29e3d95a57be6448d282b661a72449228d29130da760a816d2256b74c2da3ec0a34a35a21d5ac56c355395b5d10d52421ad64e1b4ec154a4518a41f24e87c85ac66416b328c2a7c060c52dceb1f434c3b4b500a26996a9c9d63327c87b1582d4e70c519939ceb00a65a8f2664ad3e52706282d5ad28c23e6982d5291e42d418a6d90e878a27587ccb50ccc1616a06987aaf8fabf2ccbce0bac168c6597448f040e314a43e718c32205275ad1e4f95b4314314f912118a2063543d0c508a9f61e9f315a9ac085d45d5e7030244ddf30ca319b5d40f27ca4f0c849e1915f1815ac3b6199947d02d687bce043e3f82de787e29029e3dbe630e4387a1e41f21ab3e5751b71f2ad843cc7054893b6199f56d02be7dbe6e8879dd161c1a761d1f011230b26c3a8a35672cfa82bc7cbce40b18ba2a79da1157444e46656b4ec69c3a2d3b0e1d14e416a1126189386988930df379d995acf95b44847d44489dadaa2a9b0e840714b4e035693b033296ab589383ead3adadf81f6f3927093c533296a0609818a61f15f08731c8a5bf866055ae3f0b6c52028af396a93b027ce65193816316b5b9 (by decide +kernel))
      (replay 9 9 15 0x11379dd13e4fc86fdb96b6299d40c3c3a86abe3ce10366ce73251899996414f82e1919973c28ac0c6203ce5ac52b5c3237ed3932869de726585df910cad60648288c6a2d230e90c96b1e71e75ac865bf2769d8fd9b01e85ae293364cb18b72c0b5a119b72192e7bce09cbcedc9750d5912c0c7ecc8172285361934a34e2286063d1b918377c37301861d5b23c899f54f23315f2da30e2da35bbe89a6610c96a4484330eca2dcb323320db1833e8304db695b928934a1a5875b98c41276056d16d1f4868698c08275811a56d23dd1324694ad834ac0b5a0ad695ab08a9ab5155b5353708aa9a372b685154d10eb72b6c7e0a2ab6a68dca051b97e56d04554553443adcadb3ac362da1b961d750ba9ce93a1a06db4ac08b5830c99c7e34b3b9f2c386e46e448c166d8694db604435758146fc6fdb70db36ed28dcb32fc8ee18769460e290a6b4ac0822a49cf986461c87d0d5d42d462815ab6aea7585d51f08191ea28a290f4ed0c9b64e8a69d12192197e61b4160d6b0302c3e29a302d68a6c6629a22a618fc86fca38fcdb5b5f31f5b914c6e430230718b72d6827d452193328a83326d93a3025a862817566ce93961d4b52b412743c7396a2d62d68788c5a76fca3275b93e56d80c6648c4462b5a4ec08605a50c1a8aada9a1838a45d46db721838a435a63b723b8d29990c3ba26647e5b91de33435df3edd3 (by decide +kernel))))
  (branch 229
    (branch 191
      (replay 7 8 11 0x1750252d59e73b54f1ee1d22910c9f2a6b022b60ef1d587081aa564d4f06ad0344c15e48281a26a79da53416a28cf908994f61d9b5b5b9040d1353c1f56e54f43422b0c8c3b021b76e4fb10cb26432cd88660b0c75adb96ad6d6641f35ae190dc8fa82da9395e8f4f9606652d449c66d6d00a29cb7ec88436fab7ec985a96b6062916b6654509b8dc85ba7213b435933ed9b815ad (by decide +kernel))
      (branch 200
        (replay 9 8 15 0x16d16d8ce191f510cb32fcbbe2317e46940e753d990f27c82d55f566196ac0a21a74e428c0c13b53924e579d2b5b4a06198e29e56abe3068790cbf280c6b5e70948a243a6b5e739c2530e9ad16b0948fa2197e61b06b4b54a4b73a5a52bc05a9aad3b4a34a49c37ec9c3674a760ac523ea0c995e4322b689a9eaf9da0c9b6e3eb0da8a5ad4d1932195adad0c3c3e24e4b31f88ac321276acdba761e72d405aabe6a91ec3809cc3244abed589c89cb32c3ad67cc16b6b721222b20b53ac798a40c506b629314513ac910ad02d56d77d6b20b0c53ac3eb14853d5f053caf0faada61abe9388a5d369e0b86c53c1f30c8a685d5bf865f577de714c794a41936fca7b0606aa8ac1874cd3c7a47a4e29e1ce3b4eb05a9ce1ce75a4e3e81f33ecb70ed0f62b5343a2818768939d60eb49d1f06aa3e7798e15e47c416a78416a7bcecc9218d5b322a82d5ab80c27693830eafa0689ba6479ce07395e0ae28a9391e8986acb530e18637e49cb574d1f34d6d22581 (by decide +kernel))
        (replay 9 9 16 0x243199966196e60b039cdb44c9d810331d0d23c5684789d16a30abecd8c984af1f96a3732cb362056b63106ac864f96e461c61cd3192afc1610d34e6481930cb3226628db939d9b02e4515b15b105c7e49d0d0b6c86efa9e11fd227385b439d752d58166444ca78cc893b720afbbe89861d5b53e7769466cd2887e03233815b98c434c0db434771f46b45b449c4f14d1f0d69a60c16e4432a28d2b691ee899233230e11f5155b15b6ad4d4dc0c318e0b0dc9f24543f2ad83e4c7154af09461da44518fc9dc7e47e63f9946e502cb30d8c08dc8ea17539c2ea738a293a1a043d6b21f22b87429b14c326ab731f829e358c6d281b6c382ead58db26e35ceed28c08d6a596e63181429a416b6b720db2b48c50d695f91dc82c82ca791f9a51a522b7cdd157de705a91e30e69c6e457e0508fdb916b3e6e8abf0cbce738ea326306ad8fca069486b45b6197cc7cc18663861e2b47e0b8fc4630281937cc60d1f225b78661f36c531990af869d0f49d4560460421761e0b6e56d02bedbb02d680f92b4db57cb695e34e30edf81e8309aa15b184c9118b026940f6899ce3cabe0754821b626631e1b06196ab69f218774430ee8b72adabe0c1b6ed6a1f1f91e115030cb53e42923c74499db9332ada9e86c060afa4ec08c39f9031b4aada9a1d18a47e482d876e418c0c62185a1460f831cdb24e2982066a9a614893863851a4e47824e63abe15ec3a1e3bcae03e0afc7f158ccc0a1a54a5f91de33435df3edd3 (by decide +kernel))))
    (branch 306
      (branch 97
        (branch 191
          (replay 9 8 15 0x564229745ab6945d45358114d2dadc87450322943421edf8a2c3aa6b4adb88a5930f38ee21e49d3753c1814350f0b6a1e32286879d3b49cf95ac1a51a50ede74e48a545040aafbce9c92287455f8a5450a55b1451a53e42d5590646297ce313edad07d6418fc0c2454fb5b43ceb687d4f94ed810c0beae7b320b564c2d608ad5f31c533ec5ac87464cf9c627d85f2b8dc8a6c0b1f85ac646056acd6ab6f38e888ce0b6ac29ac0b5ae78b69cf1933ead68d2be6dfd4a2ea6dc3a2a2b9e1f357ccc86440c8a0663c52dbba30ea1a0dcb327c8ccc8ab686e5bf09da4e0e76dc4ed271f59110581a4af0e71dc8979c20b4e42720ea73abe44bce9381b723ce74ec664c8abea2ab616d09d6e4605916fc452f39830878768d21dabe3721da1812b463866310568ea16a19239c6b0f4775acf96b6030fcad614d56d8705348f57c332c3ad62da1f92458766ce70a7b36522b688996d35b188a68ccadafc95e02d5273e56b093ad65b85ad2707e6310cc9930cb7221ee8a9eaf889837287a722180c6a79d240682c8f081a1e35a1dd2757c322a2a9a698a681392b4f949d5f1872036fc57c40d0f1276de439dc372df8df8b6b72058dfa2911308f0b5b964430e638a321b3f25b9f7338d673818849c8f14c6fc105c326991edc91210cc7adf827256913148d68a6bf2dcb2207913c1f469049df96e41cea78891f42d0a6a261124352710321a060e3164df36b418aa2a9aa782a0868fa5a89384f85a226456938a6568167d95ed58d581f6d59f564d5f0b6a2ab58372ccb5a14f3e46ae455b43d6041ce4fe87a9a5b42dadf96ba7464460434c32302dcb5a0e779c5ad270db9ce2d69394615f49c7d56b5147710d19948ab6869545534554eddf (by decide +kernel))
          (replay 9 9 16 0x10316b39c60486b5adb8df8bab36c3999019b23db953c665cf86407e59b276196e6310afb324321f2c3860d4f28c0a2b0e4ec62b5b7205c8a3be30ea78187864f95b42ea5ab02cc8d299921f0778cdb90d696a34a3030fb73188695811b961c5b5bf0d305156b61d6d23dd132490cad8cc849d812b4f904f9135146b519834c770c43d0c39155155b5353721d14d115b6e3723eadb0c86e61d47b1f843a7cb7211fab6dca9a16d7cdad86c1d434ac0a4e8686e473d810dbb270fad639e14d39c7504e59356d291ad0332adb0e60521324db8140c3ab6a6b72665f91dc17566d6d0e8a1ad28c985154d14d605a56dc7e5991a50c18c9a0549c814db8c5b96b453145034b0256857c43d27514452dcab64481a5b919919927c604b50cdba21878c40792d41491e1d93adc9f2b68fc8d6c5235a21d695d11f90d2987746298fc8f07c96a3f235b14ab6a7a1b018604ad0349f22d6938dcab64486b46947d8a4302d287a1f96955b5346b434b14ba286bbe7dba616d8646b5bf15f02d4af8f5bf6ac51435ab5b4a0c10b6b5a9d8fa0a822462a7205b6196b42d449c5d41da47ada29bcee891203265691257a729d82a94c52089534112ccb5a15f6dc39e5ab5a0892d4eb0c51a58ad4d4a41ad0f4b5031c7b0f474c08a95e2d4151ec3d23cad1ad1e4f960447c1036ad4f57c14564d1f1215ad4d0c9877e416656b0f3b263261e72d58103ab26f9b0718b5a1148adb3721bbe4571f83558303548957cf961c8648ae3f30e5186647cab653c2746646643330e9aa03d9130ca9e3331fc167cbce27222b82ddf10f665875ad6d6e591 (by decide +kernel)))
        (branch 191
          (replay 9 8 13 0x13a8186aa4e4886d830e739a693856cdb2b48709dabe2d6478c3bce2036b5cf1a509d1835b5b96fc6b45b464c275b96b5bf0ad0c9b7e3569386b50f1bf4846ad2780c2762184ec4380c48493ab65691e33286bbe05c8a05147940c3a4d331451409d49dad093b5a47881a1a276276868a2b5a1dc0612723ca2ab656881886ab61b95d49d24416b43cdb0939d26982d6879b65690ec88d2881485dab56e2909dc0a416d68d28c88d596b14be6f39338db8315ad9fdd173c456fc9ad1f91a50e91a6c8c52f9b7e34a27633621aadb57148cd8d69f33e46b4f982eb0e95a4487ce1d6455b79c1816b5d173c6e46e5ad16d7e4695f36fea51270e8a061ce0b71ac571225a91216e0913b4a318318379c2f081a5220649ca305189d9da276a695e1d8a6628438e7093a1a8a89d856e294348150cb5a16b20627a52016e3da06ada4232613b66d5b6b460c4ed5b5343b03a98e14527443d2905ba06908f609dab605a308f61d820714a1a40a865ad0a316b0f627a5210348464c276cdab6d684ed5b5343b14c2f2bcad77cfb (by decide +kernel))
          (replay 8 11 13 0x1188cc9121d615f2d53b1f91030eb4355f5ad1f0dc8a79cf79e19017566c9d865b98c434ecc88a84550da3e878a784f8c18a61835ad1f43d030b5b323026650f08790e34e5ac5ac879f216b0e69b7205c8a145306a691484edf36fd930815816b474461db9875e70864c1b5a44b321bf0afc566b5e78a430edb832669c0af38815e76fdb91bf3ce37e79db70c3b6e336f38815e76fdb9a9421d4e46b5e78a42d70590f8b584ed6d3e60b34c35aa2b06dcbbead86ac61df35ac1275ac90e77181815df2052311ad815b956dd108fcad6b45b448ab68d6c0a93ab6df86058317514569c37e7687b0f56d16d1272da0f95b54f30ed5c3af385b89110cbce4488658173d9980c1e7462b6b4e1b769d870cdc32b5843302b5ae78c096b0c1b6f0f840adbc52d38c18a2887e191871756de8d34c515ad5b49d03e70cc07189a58f5bf86d91 (by decide +kernel))))
      (replay 9 9 14 0x66440c27c4ce0328c964532243020818c31fabe246751f321982ccccb28f828af9b72199075bce1471fb730c92233666456c2eb148eb79c3371490fbea288a7824f14ab63a80f96de2b87422b82d750c3c56a2c5228c7e3e61457ce298c5b902e45094ab62b26089485654586d3b079d4f90cdf856c43305a8b148f98dfa8b218a2935a1d87e4177c2ea6982eb14b6e1ab57de77cc2daa2c061451755b49d6fc82ca2861ca2ada1155158334c3370f8a290f8c3bcf0ec16f9bbf1f8d3843f0cc3af98a296d6fe316e411220b64c2b85a205199184890f5ad1cf1e71bf39e37299c0a34e4ec1e41e4ad094a9a4495ef99f601e5f38ad4d4dc0698a6948f2016a3e6986b4fb2b489024510332731b5a7d95a4487aefc36003d6ae193ec890225451dd836b41f21291e4c553d6d80d816441999146fda710ebe63e6dfa1a4487cc749ce06b4d3745e76e417534a4499179c1ad815e76fc37ef39148d6b723495a14ab60f969cd69cf0f3b563370583a54d33246237e28ce96dd33814694206d2c5234ac09cf1a503a5456b5911a516d2d5d16fdf33ec373218d6c7e22ad28c1b9e2da2516e5ad6fc6b4326d6834b14b5adcb7f2284e8a295e40a4387488ab02d2b23018604c39864b21e71cf2c93a4886e59b066e2921b7d5b91464505a816ae89861491e0c085ba0657b7222ae89124821b93a6292b48cc8743ec8990c8761f2410dc9d31495b3bb4a0566296b5911a543adcc62266259252e8b563a2066e57462c89f54edad99dcf77d7f (by decide +kernel)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group5 : Impossible (0x1004000000000000000000000004000000000000000000800400000100000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5f6793ccf4799f4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 191
  (branch 163
    (replay 8 8 13 0x56d2969440c815151030fa9928abf20df9f2af87cbf228a81a4e1396fda560447a337198d69930c88fc644f3b9ed58c885b5f534e50bf2e5b321914e41815159b02b6cda26a29f663815ed3ada07c9ba9c81f6af9a60c89a6af83c84f8f662a266ab02938a690d0d357c6ad750cca2a7da6e2da2da9d90e89988aa1a57d6d32218145487514bbe43a30306b32d2b565a835ab6bce2dad583547d56d6ac30e80cd579c8912cabe18157d9316d4ec0758f4326938695136ad816640b544d918a6410484dd1a51482ea1bad2be647a9a1ab1cb6fcad9aa9dc329c8d58899f557c6ac8359121b37efac7e006306361cc76ac89865918c4f940dd11812da0faa436ada76645b42da3ebcedf84b2d5c0618369c452b6b36fcbbe0c71033047488747da7286ada21aa69058226e8b223becc81226651336d938757572db9 (by decide +kernel))
    (replay 9 9 17 0xa6829a3da06afc6624e29aad9a61030b5be67c820715abec9b561a511eb3286869094b22436296ac5d4d6881a9adcab6e88ad893b5699dcf17534a2059fc81533d1a3221b934c81c3b3abbe053591875b9057945355a56dc34a9c822a81b26c0b5adf8c18306fab56f3866c1ad6ad815ac6b520ccefca31864114a4ed5866dab605f573c24ec883b4e90d6c32c0b4a17564c5b5290c0a6ed685b4d6c621ab5d5f916d1817e5f577db96fc2036dc2d6db8b690d4ee290c9b6edc880db70b5b6e10d4e53b8a4326dbb722bb7e3222ea6b415a45482d0331c6fc91535b956c0d28c8c529ca1e0e74e50d050abe93be636e322f9856d2915b5367f44c3ea1396456b53487443b3acb210f645bf57d0316d2521594355f2d4036c738f701c32b686dd150ba9f234a5d4ed49e1d02db01b6edf8ac9bf56c1ce899029f614d43c3be6fcd5454a18ac7d6e5ab744c30605ab8c4456af8ef8d2bce2b22574ce1d0b58c60508a46de053ea9ca1e36e0c34563105b63180dad0c0c0616f0b98e8993a93a9ce08795e739da81ad64a28c422adb842ec09baafb4a0fab323362d643a42af879e3f05a85f33b72b6a4e15f8f43bea6c0a1b966c2d5591f323d101b72f39f21f21f379d4d10d6b3b50d6ac69c81809995e7da422a8515ab16b21c899a6a691894d5655b74408c55f49dad6ac695d100c99baafb56b6932beae8b32e78d2847b189a58659105651305693aa5156c8f1447ccd3047e206ada9a3dc3b0cb22e88b6843b28b561d164d01c52f381933ec7d79dad16d114c8230332c62efb72dfc1a1e70ba85ad590c856e3da24ad534272c98ac99113764ced0ed18766d6d04168ac3ac88105aeb0ec66c8a2620d8ac5d61904861d26ed5bcec9a9adc8c8902b721b98750d044c2d5a766c0ed49cc31751391f564d270944f9484ed40d5f6ad6d664604206c099233237e8abea18787db96b5cb (by decide +kernel)))
  (branch 200
    (branch 204
      (replay 8 9 13 0x69d75074c321d148469cdd8756d0c9ad62d62031f57cd4715440d13259484ad3f2432482d3b5a23f5d41277d64179c27549de702d721bbe09dab71989c9f2e884e56b8fe1d82e195b5b90b585135408f2b489120c0a4322733abbeaf87a0694ad2bc891028ee2511a53753977d5f49c8f437235647aafb97059123720e7a53219f63ea1b951428a488a3355d185d2708f464d6b80c77c4a5cf30c8f5cb6ac3beb581d16ae4169df551e2b5b5810904f3ad6e8847a36f3286ae3d040a4395b77e3399489746410adb56093bbed59f564e195b443adc866e7709461d746059049d53386e4adb56f38396b5ca20e95b5b71b71f549ddf64e198fe0d (by decide +kernel))
      (branch 173
        (replay 8 9 13 0x83435a8183a2f9a8e432efa3e2ea6b46dcef85d5b980cd344d6d07d98608654557dab2bc2dab5a060af8afad66394764c21d4b2efad68145148144e56b9de0d6ad1f040cd557c28aaf876193354a313b8babbedcc0689c7e1ab6dc36ee88db92199430ef982724cda774434ee8a3e0dcb6e3e63f39f15b573bc0b188d396d0b6a731489c8dbada06b5bf64d6d1211ad025777d5f64dd1355395ae1983440ad68a2ada16b49c5d49d64169c2d693b9609d63f64e0504ca7d95edf9da14569d6d6de1d0c386a95e898c986ddbf16b5b57549c9d6e68b0d3c3a0f964c13977d4d0b5b7eaf9130680a6b2648c3ae887440b51e5d14e56d3e49641938fe41874e914d1874e49048c4515d41035b54500f42ac62e88f9adaba835469cb55b43264e869b5aa2869e1d4e5132b4896e667 (by decide +kernel))
        (replay 9 9 17 0x1cb64ca389c86dd6d604c726e0a693ad6bbe36e0dd2bd8306e5ad64c34ee886b5a718330cd56056b80c16d6dc770d2b027d8db80c66dd6d43c3b1390a2c3aa68a6b4a7db560b5b9ed682854505ae8b99c2d624334a44a1eaf9f66e8db85ad5f35a6ec321f241a73d391395ae7d6addf0d3ada2597441b90d57459316d5ad5f864c70c99b61ad3067dad6074a8aaf95e898d6805aa06afba228adca72b6a1f0187a06a86ae6577e2906a86abbe2312bc82d01bbed3c525a8d59f23020f98667d6e56d074b560dbc0a15e15f019dac9844c36f028ed5159311380d396e61d5d46fc4ea48c320f941b3aada41ad28b58dfc0637331b5a30669c7441cf36f02aeb2b86dcd3c520e8b4e7cb72b6873cdfc3a1bf64db70c98d38b595e76c0ad6c06069dab5d59309d27508a4c7245d15d56b77cfb08a4e769c0dfa06e8a0b69d6d10316d1ad77d9305b57551c6b5936e440c5d41757cd6d0ed0f1031751b93e50f1030d6a0d7449f01df746778c4dd2ea87a73219158ba906a1ea3c16d3ad60566195adad20d04069cc5306c3a2d6d68d58ba8d51059f2d3ad6dcadaaf8f7459018242e8ada09cadadc8f205d4d3a726a9f241a6e9d23062be3090696a159744c1986057b4edca0d060d4557dad2b4893ec5b416d0f2e8b7216b14769e3f2656fcf980c8349641755ad6d875b93a41a74e41a675b72b68dc857c77ba2b68206e8b26db85b5450ef3b5ad80c69c6e45d505b4e1b90dcaea63a722da1b9744af6ae775ac1816b4dd119b6e06ad6b8fdb982d6d57ddf2247b99d27 (by decide +kernel))))
    (replay 7 9 11 0x865b9664175865b982dd10fcbea15f1ab7d64108ce417d581664dd2414b21e74c69663160c33619b60479e3382c66c61c2ea45306b56c0c171fba33a8e583730cba2f385acc3c3a02655ae776ae196e575010f6de19745b92460b664a1 (by decide +kernel))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group6 : Impossible (0x1000000000000000000000000004000000000000000000800400000100000000000000000000000000000001, 0x7d9e0f33c1e6783ccf0799e1f33c5f6793ccf4799f4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 239
  (branch 68
    (branch 182
      (branch 204
        (replay 9 8 16 0x4864cc6b43a43a5914a5930d3b721b769c69e5757c34e8f8dca1e94ad6f390e82eab5c0a73e65122b231e8c0bf21b9039cb572d216440dd6063311e839cad72d27101b9f1591e336436818866336e5b77465904ef4691e21d64d9b37437464c1594e499a4e396ba8375036dc8f74591905ab0e989c8d38adad6cd8326af8644af90d5ad9b6ae3f816590e9b0e66c0b5bcec0b720dcb36ad8ba9cf8add16dc2b615b57d6b66c05ad478fe595d5b910e9b956c57c1478fe596e57509cabe1f2dc83729cab6028aa3c7f2cb72baba2438103272f3abee58dbb3690b220a396b1f8455b95d5816ae191cb0f9c1a86469c9d14888ada73e72cc1ac0b7228d57c43ad58834f9965b92754ce27f835ab09667f835591e713fc1ad584ff2cc1aac85e9cba22198fdf90744e9ab6db83a23ce7390ec88adb36d5b9f20c1647a11e8cdc7e56ad6105c7f06bce02bc8f5036dd5f834dd9646044e405d55b3e48779d916e4105d1af385acc98adb6ef3a4e28e20b31cad05ad1a43b0581752d60da36033540878ee4e443cc739cb51811b70a355b1de034a4d50bdab23c19b0326adc7a16b9de598748fa360d375d190451 (by decide +kernel))
        (replay 9 9 16 0x17507c98eb5c0a0326b5c7f06c0a28cb22721938346ace79648150585ae051932d694c5228bce39604e55b5ad298a472c4a62949c5ae19041a4a62969d27145093aea7cb560b53549cbeaf3cea2521a733618646306b0647b0229a36e356cd8dbb7e6a81cb82d87a36190a68afba229b1f85d4c70d50eb2d50f5adab1d1265080d751460d4e42eaadb6e257056dab90c8763f965d182da779d9110fb021819153e829b148864d3bcec8c8a432fc8644cdc7e219646459dd6b99c18190dd10515e7646190a2b362b6e9874d812431d11f61b6ac15b6454505ada70c8abed5c1a45629b06ba2c0bcf1fcb22ea30e21e835a7a35832846fc69c66cdb23c61c0b59f314836e87ad677b4e14d86d9b604a10dbc3229a2bee8821d8660b3e487ad605ae436ae0b69c2bed5b6ef3b223060cd9b6b5828b06478c3882c0355757460b5ad5f69c2295151366d812841ab82e190a690c90c8a69f30589c8938d55d50f5adab106889ba30598369de76463f21f1b786436ea2bce1cb3e40d528a30e6543c7d4fac0bf33ab7237e35637e12957de781416b3549d53923c6443e4c3948afe47a26c0c3202299f5133e4b560466cb5a8adc81b63b88abf2c88a285a89d074e1973c2b23c29a4e82bee79864781923ea9a2669c87b1589ca1ac0b0614799428a74869e8d04391e37e74a526dd396444cafa8c0b22fc82d45344e46b23d8110da8a306c08adb6e61c03acb579c8f6056b645b9145ad (by decide +kernel)))
      (replay 9 10 15 0x4ff32a7d132a9a241605ad98c35b0c9151f91f9865bf9d45ac7449116b142308c108f95f5d50684eaafa72d696af385d5ab1751a740c5d56b8fc2ead587d5396b5cf664664d68d2b7e05ab5ac09f202451f6ac3e5035345acafb32e888184e55b35ab58c086ad391816b56b6fe0d0afcc66fc6046b5993e45d414d8ac535756ad0321d0afaea8c5f314d66d6b7454730c0e8b563723732cc7eba8864875b95d60d3b443adc8dc905a1972c99c6ac3a305b272cc1b468d2ccaa6844c64c242579d6d5aea037257a8b0eaea3760d0d5cee2ea16b56cdd0dfa67a36650a2cee32660e8d1933072b93b06a9af3836d8127d028c864cf22920c7f3285aceb98c6052757c2734694556c16b57c28a81ab6c1bced6834e1a75ac3572ca26dcaea0484f969dd115b24169c15b5adab965b934b069da09163f23c6da7213a13a4782d43d40a9cabe1931396055f515ad664ad07443732cc7eba88646adb95d60d3b46946e490502c3306a9a0dcaea433069da43243306a9b3a8a29328db8dc98647a72272748ad8a3c32c1b5a0e9132b7edcaea0d5132b7f0eaeb068c99835340dbb7250aea1f36e60d1b9536750a6b021f36e5391d23020c38a45ae2b57c40d5b60dad79c2ea34e965b90865b957c34ee8840c8f16b275b944c5d5a5834ed05aa72326a282d46e46e61957d39605ad6647d1ab08a5ab57d5b3020e956c44c1d24fedcb22d5aea0d59f2dc82beadb566041b957d5b5d5a5834ed22b0c0b4e372605a55d41a59de0d074b4b1e82ea7da5987440c40db972c6ac8190eb721d2d2c1b4686964140b32b22a68206a29151a528a4548a4a2b0631b2210d4e4434374fb9441a580d5f27345b02d684caf3b7216b604995f573c8740f3b966055f6adcf5d422b6add10d5a2ac080a157d037455b010336e776ac40d5f744875b95d5a56657f (by decide +kernel)))
    (branch 182
      (replay 9 9 14 0x9f5a7994865030f90e7326ad824e79dab82c4e6195ad291b733636edf80a382d87a3619183015b744af44e5903e50f44c534d323d290e71031ce9c9d2f3887d810c0c8a9f486520ad733830321ba20f93963bd9186428acd9d30e9b024863a23ec36d5844d91191121b228988605ac56c09f2f3c7f2c84526461906adbf3e641a34a467d60ca110581f289b562ea3f27460b1f91f95d50f5ada70a68c1a261eb36c0ceadc875828a74b22fc89d54d1450623ea1ba3485abce69a72c084ec44d87644206d38dfb2640adb8c89ba28ab61ba432c885fe296e437ec98dc864d0f8a5ab18107b1816e53979c40c22a6a9a6db84786459b814605f93745149dad1cb034edcad6db8dc86e4e96464379c10e4889487530466c2d7068309818fc8f19b06119247b9e6eb5622a43c6dc0c718447abf8af8e8a8eb58ab01b57218fc8d59e71d1069a72948ef20b4e1b91b98659108756b6e4c95d435666c2ea64942e88908dd0dcc321cb865213a59156e0b0899f2132d1a48c821b97e4e91f520d20d904081b6eafc1a0dbabe3260d9048f744dd14599 (by decide +kernel))
      (replay 8 10 14 0x37274aea09cb722eaa29d3069da1f51ab44db91b920b432e58272b5ab60906336adb93a60da34696655342d61933a5ab5d41930dca4e579d2ba8dd83424321972dab9dc089aeb3bc3a1758759330706a9af389f434e7d68d133d1722cca98c6052757c326b594556c16b57c28a81ab6c1bced68c08482d3a596e41212ddb983464c21956db95d5453a59906e8609a549dab05103134ad5ab62291f96e4d6abe06960d9de4514dcfe14583691106d2322cca063c16818dca521398ccd29d3469338c99159946e46e6570c1a27228c6d6ab6a68dc86dd1519b4354d1150cc9154e5ad07387d4546b4192699b686a9aafb02040e0324186d5b26506948f3b5d1009396ead9da6a9a53a59102852110cd1b20b220dcc16e8992ccb570e92c856db99dc2336e691994356416c9cb20e94e605a353a8205965d16650d1b920b257664372afc32d5856c9bba30281ab3e5b9a340a2dca05695bf3b60d5d57f (by decide +kernel))))
  (branch 68
    (branch 191
      (replay 9 10 14 0xe8ab6af8818ed030d031bf3b55f56dab0285ab69c2be11357d0f8351560439637e2bd5f1cb37e1bf57caf04cd1334cdb3b4332ac87cda739611e2063723c95eaf9dad5c3a205205a2533b721b97448c4d2c0a1996e411ed58206e8b321994cd1336c6b0f4a1069abe3722be819de2056e4332dc8c18d6509b6878665ab0a2c3228adfb2237e2661993a521284db1832060af183275131bf34e819b6879db06aea3562be10f226d5b4edb882c8fe19010e15e8685a8faa723d91ed5abe6e85ade706e55f5d60b285d10288cd8aa36c1b936d5f5d4d521910c96a3ea6eba29cb02ccada0608d67785183e9aa462608b595a868e886aab20f94e5811810d3abefa9b972c8f54723c16d4e63103a8439f20b557c7c95a9cb022726644cc1e730c8f1f26ab0205c8a2456642bf06ab206acb523e650631331e757c7b1226187e461d1523c0b51ed5f08710d2dd3b30cd50b52d606dabe9c8562062d689a4e56b026e89c849d5f206a284ec5ab0e0e91ed45087a7628aad8cc9453047d1031cb57c1b72195b5140e5b72ccab21d2a2cae3b833289a1e047b46c829cb32af8c08fc856cb70d720b32ac85a840ce949c0e91ed931f434c1450356d4586c8f645ad (by decide +kernel))
      (replay 9 10 14 0x30606db9605869e3f8358105acf957cc3866df360ca10db823f284f9605d169de7019b85d5f5158104e5816e4516b469c4568f99339ec383eb1f94790430ed39ba28b324323a2dc85b4dcb564161a76ae0d694ed0d3845281932b731fc3a7693e8f90e8b5669db95b5b70dc89386fdb7226dcb4eba83eb1ec162636fd0cb72b6d1220573c121995396fc103275933a30c837256a724526e41a69086e422a699d2d399323c515b5b76b411374424edc942ba88c5ab02beb585f339a71a71de4530cb7edcada2da09cadad5a06050c1a206b6ab613957c49d06830cfb1a744d06c62285b964dbf6dc14557c60448228b32a72df95ec18090c62d58f957dbf037edcb4f328e88e8c1a2d620637e37f0c96a0512d6054e50f8a48f5b5ad79c4b3058f389fe5920528d4ce17c829c91e18199479c81c1a22b6b479c89c1b3bb4a08656d1541755b455095e5982c5b431d935655f8ac4370589460b8ac43b28c86d3bce12cada9c8ad8d39daba857cf3ab60d3c1aba834eafb72b6a3d6ad036de3f18114536e1ab39e190b59817440fac3229861354b5b5a61cca08795f6ac181905d169d6d07cc8ad6a8ee78d3869e0d8ac1275b4d295aaf8e7b061215b442eafc7a60c5b4bab6e2da8f587865cb66591 (by decide +kernel)))
    (replay 9 10 15 0x33642e13b605b769c36e0db9f2c0ba2d3bce0cdc32c085ad816e4f3b5a07d8fab02d3ad63a2009f86caf44d275158166c372ad99339ec3b321216ac7482d6b6905b72d5874b4a76809f5a73a63f874ed0745ab34edcadadb87c902b722728644c6dfa196e56da2418324442ec1a4eaf8432c1abea283a248a720ef69d3b0d38514e96ae3f40c7e49944853b8a55b1a728e4a4206909d293adad686e4a10147374fb8c5ab090d6b99cd383b5a7182dfb72b685b593081adad38206b6b5634e4de058fc0a18340f93edb95b55b04e55f40c49c9960d0619f628e8987cc1b188a16e5936fdb70af8c08a29208a2cca9cb7e57b061938a469c1f2d3b731f9cf046263a1764d451393023023729cc8614556c28a74b26dbb4edfadad6bce40a47b0c81867c9812445ac0899f2b683b927604914e63f4a4604744db8fac3216b302e88af8612d6d698732825257dab0509e7745a75b41f322b5aa3b9e34e1a78362b06e5273a55f1cf60c2beb6844d6b8f4c182856d2eadb987865cb66591074835a3ba728181ced68f693b560a200a2af9a657a4205157da56ad5b1bf24e094b326e9b60f9864696674e40db4329cb3212121a9ca2a3563321869ca2ad2abec086d86da723966fc19957d912bc1934851336ced0c91a714774428599040c899b66a812744d216e42058fda7284b7644ed6ac2590f91b6c0ba25083bc332e89b650a1e1b69b851d030cca4243c13969dab137139432df8d3887b7e57a06609b646243228adfb22ad9db06aea0455ab69db709cb023a260c296b40dd4e5d101426e88694b02cc826681abe34e1d13028155f664db5d460c0fac5606e98f15a6681abe372cd8f604f98acd8f9abe2651ba0e96ad9957d035ad275b57f (by decide +kernel))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group7 : Impossible (0x1000000000000000000000000004800000000000000000000400000100000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5f6793ccf4799f4fb3c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 68
  (branch 182
    (branch 204
      (replay 9 8 16 0x2becd84e5030154f969c69e3325921d57cdd07ca336464544d6b23323380c21f66db947d29075c3e33615f37487e774e5b71396b53379c72c13964d5f040da74a47cd4799419366c374488e78655f08fe431b943d0351e3347c64469c34f06a8a1757448f48f5f379d4766d13106a721d228e32241b3ba72b5c6619106ec3ae8c1b1ea66d589c86046053b51d130e5c3234e9d90fb72ad879c4e443ad5b360c9abe2be23f0eb36d5c7f02cb2056cd5abf06c3a0dbaeb19843cdbaeb1fb7208fa72f384e5e751c1cb56d3961c81464e916b40c998e8fbce47e4072b915039e61cb28fa72a3b56c8844e4348a1cb51c375399658186472cac83e706a722064e8a452cc1ac0b722192198365915f1b71476ad038744ed33906b5609667fa360d564133a0706bce41ad5827f9668d835590bd397444329163f7e46b4915813f20afc1b0eba2e7c82b580226afc3af3a0706ba26b47440a1875d166c485916ac79c8649058124351dab5d447e72e590afc1aac81ab5ac758340d5cb2e89cb1d619485394ce0b23d051c8f093ad715c3a23e8f415f2b56b20b79e3f8340c99f56dc6dd3357e0d3765918103cf06c7eb583f213aafad6f3b22dc8fa8ba8ef6042eb1f8a2e3f0af9331dd7544c27757d1301aa5aad67cb72ad91e1935d456ce7bea45615b4e423eaf9475d48f26617b5614723c2261933b4e731c2263d864cafad66a9a656a4e2573561456ac43b4688768d0bd395ae0d375d190451 (by decide +kernel))
      (branch 214
        (replay 9 12 16 0x15a29a0db79d87744f9606296e41396fc86b031884e4f925203254d5ad9b02d48f3e58702c14d4627c85a844d6b20b356a6a8a05b02dcc8a0a6819301beac3a8e25240b188909157d55f0a68995f561d470d509d5355f44d8137416a1bf69d458a429aa2bf228a433029148c0c620d56056b9943a437ea29aa14d604a3061d6b86461c34ee5b5627429ac09461ec562b20faa72564c337435426527d99d6b57ca2a054e48f1931474e416aa2a4274a4e8f8a28c0869a8a478c381866ab02b5869d870ad1a70a30c415a6d8ee47a1e0865476042d31c30ed3880c513ac2b0f62b2291a76e416b57e190c09155adb982c4e41aaa2abe3f28a5471452744c51c51c30ea39a6433028c98c9a66102a72d5906b26afc873391f839f0cc0b228515f960e6556e1b09162903a647a3e9c890bf33296a105abf0c8a69329f931e318143543ea3eb0ca5261887cc31d449c61d5b06e4c307a9c8ea698618a6a2614d8acef040e2b5354743d4579d91 (by decide +kernel))
        (branch 220
          (branch 181
            (replay 9 9 16 0x3366ad290a69278fc6fe316044ee29a4cb0682d68d1d47d6ac39c1bf5d5274e41d38344e55b10f3a71f8998266bac1a9c8a247a3e16a4521bf011e3b95acda8e63a4eba89654703e55b2d4c34e51379d911151f943ec0829b1488a40f92d4c75d5e7646452197e48340c0b2306bce15b8359b8fc114bcecdb2322cef338ad85164374421d6ad9186456c60490e1b6ac51440c0cd93a7cc1a89b02f3c7f2c85d691043d135146455ba35832844a48cc35628af9b0e50cb20c930ef983370ccb3058c3942e880a105e534af6ae5927d30e9c840c69c79d4749c13921cb557d754a591024eba85140a6b0289a8b2cc1650ba23220baa4e192f996ae8ba636e08a58136ef9abef3b7ed384162a86dd291f928ac095aba90c8f9a193b54d66c9d219014cc34e5bf01dac0ccaba82b6ba942089cca3ad7543d296448a421f33a3174421edb82b66dabef3914c8adfb4e3ed3a4864824ca949421398cd870964f918653402438660d66c18e61a3e9cbce93810eada4ed5abebab2224e0eb21ca6a3e1a753409d3e4a122920d2850f515130d3a8a1d65351f093a8a8998ec0890407a7c821e16c163ca525089cb0e0adc861d38a539057856e7d6ae297cc0ed9641f2ad9a74a41f2e5c36d58904f908a5f330c51d1343c4521f366cc351c43c18e43e299f55f49de782d756440c907736d0347c13e698db8ee898d391482bd0f1270d5a063b9a660ca144d4505d4a2a4e69811ea381752b5476ac1392d5911455f40d1f043a8a06d91ea38c3a8a3ea2663b031f830d75034da75143243230c89950fa361b1f40f3aeac398605a90f5d5294faa3a3e2be24ea286fe1972c8a4432568fa9f54744d817e675 (by decide +kernel))
            (replay 8 9 11 0x14766c29a2670faea43a29b14b56bf84a43f2a290e02bf46ab656b222a8faceb2085d59b2261391d6cd9f321d15f26b56c15f44d9b43e435d5e724115b0f91f99d456c0f96455b51d2979e436acb569c4eca6a7d015b354a121e034e45d46fd0c8fa2038c61d028e3eba6d3bcec889148641d14e6192d57566c9f5a71059458654da7418121ecd866d132b66a811366e1f51c089b370fa8e47946ba8cd86fe291817e61f19b15b15b7e62b3bda79d587 (by decide +kernel)))
          (replay 9 9 14 0x40a60437ea38af851d138fc770dbab66e86048f79d2918130e5d69d203061b02f3851c77847e3f82c66d8186c23eaf847d5f11311372d4786d295d411f4a61d034e27247c7f05a3e1750c9a3ecdc7e0c78fd331d324217505aa3ecdc7e12939d3382c5157e0d56dab02b6769a6142133a8ebaad66aa522be066da75ae3f82c00d32d68d8f61b5d5ab0af9ab82d3323c40af38a3902a3f1983b63f66d814e5270899aa28e40ae9902b362661bf5d5036dc8f19b0adb4e778a3c6606fda73b5036dd2710307695a6d83e88981ec8f21c5182b64790eaf96a6ab562d66dc5ae0b0a6ad636e35616ae7a8f058ea0afb4e5a8309b62d615f2d6413545102451c7cdd3079d811459b133064cd56fd036dc3e6e983746a8a2cd89983b5bf40db749c2d6e986fcfaa8f0d8af8ad85a85155b64d036fc6040dd21cd52d415b90c8ad5f82cc35ade76ad298a415f7cde7013979cb566e5986c64c0b5caef985a1e7876758cc17579c22951d756ad6b0d596a20d79e1d9d48f44c834818ba88ce771758348f23e2ea3545d4c739ea3861825250a9a76a661458a45145ac11f5ad5f64c484f95d5e7875ab82e19 (by decide +kernel)))))
    (branch 191
      (replay 9 9 16 0xbaabe28a9d881840cafaea93840ca6a8a9da8e332145484d683a21d34a44a6296fd5f515a56460d1211b91b92440f986d2b9f637248c1a938cc8288d69a56fc4cc35490a721032054853914453424e206af96f0e902b9e94b561214e42054853914494a76c8a8a568cc839d3b1a51a58c527644372d28acb5a3a228e9da4245587037e37f1991540cc312b98e4543b48a95e99a8a245242d68ccab29d841abac620f3b721a520523d75834ed199114c8a665456b59149d5f1f45d4d6825314b226054d102ab222b6ad4d03a5918a4cc8af873a9aadb4a2055645ac39d5b5343048a54d15f0e75355b6946b8341ad6458106db5ae7869591013a479aac0b5aaf8cc8508fc96b534129695bf5159156d4702b14508ab02a696e28a9385154d08aa9ac085160d0618c08d621b694fb6fd4d5d420d66d7504a5bf644374d6b02a2a4eaf88a539062272d286ad470c72d6694e753436e61d2706644ae69b965bb3609149ce71e7095c8f6458751dab0e5b361b934ac8b7f068dc8dc922206a2a9abaab65681d2ad860d5b1028a3c06d39596ad75064d5919106fd0349d5f56d75834ed0949421d11d351d916941d169487cee3721b94a58157c814dc8f3b4b4ec1aa68514c38d289da8a31b2215f6044a2e5ab2cc815f6fd45645836b47d44c5d45642720454c32bd3944da5093abe815995d5d1079cb5b7234accc1a2b240a40b20a724621a54e4b5455ad6050d (by decide +kernel))
      (replay 9 9 16 0xc3a0637e37ed58122a69f630ea38fa11357c3729c869db740d4751402be031d2119c3251e038c5b766c86d871d10698752852100bb7e1b786d8721dab10e80af80e43875e727721da366510fb734eb7e2060fb4a46fd03372af8fb069da93aea0815136647d0ed03cf3ea3166c0a3b36f3c866fc910dfb4e3e8e884859902bcc72dc30e596e4876ac1a6d3839db9081a4219366ca3b327c9f603e4af66de715f6fc2519f61d6ac91063b5610cca2dcb323e872e190a3b5637e9655f6e631834ed49d751e717551c1291152bd5f4e5591874ed4d5ac5d43a314a9a09c96a1994e52757dad093b021590acb56a6abeb58272ad9ad5ac0c9a069cb02272272489ad5adbf1ae0d114c1a142ba8d598322956d870871f50b549cd521d534226e895f29abaad6a386e416edcabe0f9b72af864c3727dad6ada4e7786fd270afb0ead88985ade70dfabeadbe6d5a8eba8c0819349d3957c1a740d2901036ad6b6e55f49d5b5d4604dd8342ea8fd6b15b0e8a26375a79dc4570b9591b9103064d7543cd50dc9a621999440e5943c3a5e72dc1a71d10dd6fdb72dd292bcfb44d5f53418786416e18635649c2d0cc9ce2891e9c8c9864c29a90c8f98ccc9f62b9aac0abe183274432cc94715f35415f4e4e9564b55adad1f51f (by decide +kernel))))
  (branch 182
    (branch 173
      (replay 9 10 17 0x1032d591073d9936c3727387c87cc3237e28a06baad60e8b4ec8828ebab22dc84a5914cc241664dd06e46fc794a41b9835130dc9cb2bc0863da0628a6b47921ce939c1de9d83a894ba22524e9ce1295acd534d911452719906ad135acccaea1a7664dd47c43a33250ba20c12260793e4e939d91089b22c18cc85ad2764466424edc9d3645cb0cc9ba2260793e4e96454714587047e1d0c3b7250ba23723a29981f30cad63ce4fa3ce07c8508938c674cae81c7f2cc321e79f479c1d2286578fe5966db90375ab4a62915449c456dc9d21f208f3546109cba273e4106e5f995ce95ada76441915adb960c9041450914e63f644cc918a4151cdd1992293321228a5870e914d4a4d3229106b2746914cfa5ab2322823f0e9ba105ad6dc8dc85a89383a71fba241adc91e5787c88c5229b9354611dd6b105b7274b4e28e484193835334a46fdb98a5919646e437f06840706a06f3b22040c79e0b6ad915ac19b79db96640375ab835294ccdcc522a861db90e5a4e30e30e25240e459dc5ae7d1f43a4276276939d2b581ce3a91e769a627d74c40c44d7504e4e78a4c179c13b6ace9664b5644226cc92c8ccad6c88c899951cdd69e571455f (by decide +kernel))
      (branch 147
        (replay 8 8 12 0x3ad811b91b98359b015ed3b963bb0e075876c39de16b4162a8745990cda72c085adb907cb3682ca15d60d0ed1993a5cb03d8d637eb581e72d5b911eb3299b361ba37274ad706866c77206e5a26af8af987119b7285d6b17f1911b934eafad6f3840cc719916b746330d3b7e34ed6c522d60c769c69e293e45d45ac25269b4e33247c8a58157d13375e7039ced44c3b63306390e2bf21982e5b3618734eb583a56b2456b51f075b0e41a1863743a306b732c80dd79d9b90e195ad1310f8865755adb97e45ac61c43289b22d6b9f05948847d6b0b5a8a2be22a26192cc844c871393adad6043a2b587c843cf940c5ac05527d5f66ce744d911810baad6cc82a86656b114ba2bab4e1aa3321812d59b27d5f44cdd14547 (by decide +kernel))
        (replay 9 9 14 0x1450f985ab569c86ada71994e56b60428c10369d5f72c27214d324536044e59951d870698cdc1a87839ce90df9a60e747a3bad620b30c1bf23d0339d7f4ed5f191191272d58af8af9ad7e43ced586ad18b7306ad6c0a9a1398a4114bce8790e6382731484398ec88c8939064ad6fc82d5878a5816b43a273d391068d5a91905d18f59951d131991832846646aca17cc0c91ec8f064887d3b1dc8c40f66189d90e05c0647c8a0611ec18769c8f0b5b7218190c511dc8c45ac61d3902e039151f14c252878619a60c95ac7c8b5a760b5b02d6b06148b58c3a0636e0db98687ad69d876e99de0afa1e26615e28a531f86dc1e743d476ac57c57a193e52944c1ab9046ac8996acd97f06dd5f1b71392d45117f0dbc3a3565a8a281b36a38d38c0a2608a8519a78fc81a72cd83e58160d4761c7cc3030cbf20c89ce3b83b8965f334c129995817e43561f2144c723c2918c490ca166c3b43566d9f2c8a1f1fa8e89882d9b3a218e69e0d20b0e9a7261d9b1ab69d4d04a4c76ac1f26380758eecd98f1fa72f3a8e8fad6dc8a38a3c1610ca7d43d47241106c82f381dc142e8b5661a8e8f86dc2be7c840c51325a71b710369c1ab3e641144605f98cc43ce589060d69c6dc36f0cbcf21c16a380eb66d0f51c1811dde757d4544d6b66575 (by decide +kernel))))
    (replay 9 10 17 0x139276206a288a9ab02455f4a47d086834e61db76e51357c14d44c44ce74e4466dba06a3a8a27d74c6fde71e766433613ec86cdbceb58995e701f387d9b79e19a75bf3b40918a5d10e8ad6cc81f240e0b57c372d38964d3ad637240a489420d622b7d46e5a723c172dce91f518734a74c5276b562051f54a62912cad6dc8818f3b72cc8406f390fc32cd807c95e9cc862bedfb36b5823cb7047abe3e86087c85acfb3bc3d03ecf94620d36e55f5ac372748c30d344c172dcaf0f9285ab0c9c324620dcb331f8fab5a0676c1a93aea00a2dfbeaba843d815352904884885b9da61b7237e3ea76c1a5340b75d4c3b72a29d29b8a289d873c1d395cb744d150dcb5a86b02a68396d5a4e3029d849c4f6fc30293ad60579d29d8a2a9a0dfa2aa6b020c18341e74cc6046b043c9d694fb6fd4d5d407cc1acdaea0dd35ac0a8a93a2629a37261d7514d1298a480db9229302d688a5911ad8c5f92291bf07cbce0f92bcef4cdab1810cc992308c08d2cdb4ad38c08372c8b7e266332cd9029a56fe0d5d46e460675534554355f0e906269439c4a47d1bf037f0ea06948949d2d5a8a2420a281902a1a1b91f4e94ed4d04a59120d6941b9694c71a4e71b70dcc6226720b5648881814d95dab87529332a28db86fc6fe033b58708a5913325b8396d3b220e92030e8b4ecd942c8861e036e4b73b5ab1d11b934adf8cc866c7b0f3b361e786d22abedc88168d695bf3b60d49d7556d7f (by decide +kernel))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group8 : Impossible (0x1000000000000000000000000004000000000000000000000400000100000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f3bc5f6793ccf4799f4fb3c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 191
  (replay 9 9 14 0x1376b4664dd1a713b073b9693b0eb6813b6ac43a7210e18293b32c382765a8dd037f1f96e89830e9c96e9d927455810cc9a761c39c272d58664f97e58749d6d5ad47044b260c44e44cc516940874329cb3208f7e42d47d4dd21a9ca2a0b5ba30680af4e56b6acf9093b5a21a9ca2ad2b021033041226085631c1b74a4870778ee81830210f0ec2b4a5d107448909c9b66060b6663323c16b224db306639860c60d3484530ed0e734c60cc31ac1d23d8c19a61d2618ee1812d42531ead624532472c66de76654544d275b437e1a4d305a89986116d865031a51ab72c322898d5b965ab36df8f612251474440a6187c9a53b5bf8346dc44d87332b69b6baabe1938a4664274b5069caf4ee574cc1886fd39133145a5034cc736c1b934cdb2446654501cb6e4e957dbf0d31914e58749c18748503081a8e8f8cca8a1833960e5b6edcabedf86a8dbb4ec3a4e768865cb1d10e596a12764449db98141a76ddb93b5bf57e0d5d55b (by decide +kernel))
  (branch 200
    (branch 155
      (replay 6 7 8 0x206df96b6b55f074abea285154715f089a8e4fb5637e37e74874982768206a3840d2756dbf0a15ac089b4eb595e40ced83575 (by decide +kernel))
      (branch 173
        (branch 119
          (replay 8 10 14 0x6a84e86a8f2dc8d30dbc0a19334f1fb7e6ac091745b91bf30cd33b41f21b78146dc18657a72df9da7dc1a37240ad38456411b71b77ce31396af824e9047b48a17517598dd18c52906e5f986c0c9a4e76c8637333890b5af3b4edf8914fb3eae780af36c0eb64da721d210ccba23a294a66af85d5bf034f0ec62dca2aa39028698cc9cb5ada71229f6e7a4f2b8075b26d3a4201d489665d11d13ea94a66af81dad396b4e419930cfb4554706a8af45430c3a4d595e0c569d3b3e440c356dfad6739029a71f573c1ad6e5a708a9f6e8b7e69a4f1fada1b91d11031a72bc0a13ed4749db93b457c49c40c6fcaf57ced835750dc9f669c90469e31396af80f3a8ed5c866984e5031a76b5936fc7d5cf0af1d234e73d2722a1a749d2195c11531d5f1a709d455470d595e39c454fb49e3f5b545 (by decide +kernel))
          (branch 287
            (replay 8 10 13 0x2d7188baa1a34e21b5b58749c10e9152bc91040c2062bdd1396699dadc93b8898819f74ec1aa2aea1450d686b5395ac6344de7057b4e45214595db944c36e9951361e1b5b5bf0af0e9b4e0e896e7d8c38c39dadc95e0fb2bc40d6b1db06a4e1bf5d435ae9b4e16a1b78647ccb55d5d110582bd758a5d1103372db8484af6b5e718704b315b56b58aa193093cb315c1a30edbb4e187865cb6641cb69e450244d50c7a8da70512df9f6d3c86db86fdb93324621936fe294a66517517513327637e81b6f58834edbaeadc816b69e8d82c865cb66659036f0cc168a5d125906de0b865cb6642eadc8b5b3216b74c4cadbb7ee5834caf0af2d46fccc8dbba61032bcd331d4769e5786d6d06acdb34c66431d213a40e5b332c9a637218e909d30d8814355d1133102a4ed598eb6b2616d49c44c0ed31e0d0c361d271330c3b721d18149149dab2bc26586d4740d755155f (by decide +kernel))
            (replay 9 10 16 0x2eb18822a48820615e72cd33b4fcb724ee1a73ee9d835455d402849f3ec6a8639032bda734d6d6fc41a57830e3b5b92bc0f93edab0ccb4eb58ed8352712cad62eb18882d6b1bf485cb06995e15e5a8df8dfba61032bcd331d4717522a0578a263a6605327c3ac4f81ed0310327c510ac8a4064c5140cc769d6b18d270186b586194231a4e0516ac0a28193a638c2448ba8416d5aea7c893918c1a9c8995750f3aeab5b722194840874a6777459915424e462e8a8e30e486291ad0d30d32d44ec4e4d56fcfb063aea0e7bce6ab32b5a521bf0db4853905305161cd51cf073d0331d6b3060d60c73756b10c5ac39c6396a288c62d63e431cdb30615912051dbf6ad7517504e60d64e310bab7e818bab72db872d3313fbce34ee7ad6cc8aa3b86fc4e5e76e42d6ba9ad4a413b72d2166449c0dfa06dbc1a9486b5e70309ba2286de590e5a52228a2d39cf0d509c9ba948e588c651452a381badbb7e1069aaccad694b4e30e37239f15cb22290a3c5318cb221f39746c82289133bba21dada00c351dbf2bced060834f4ea8e76b7f06aea0dd4a43748a40e744e59114516fcc382668198e24218699a4e4483a4665ab81434e73d29372df8aa35a61c28e94987182ba8948948938112455bf40cdb0bdd1127485391dc186938dfa060579154e5d11f34853b1cb12974423118d876e4a10ed6d5155f (by decide +kernel))))
        (replay 8 8 13 0x64c39cdb276af8db85d5d16fc61c6056b1812596e4fcaeaafa8e093b4e336f3abe18e2d6938af81ba6d8f92bc515d547030abe0438d70b89984eb0edb86385ac61d0f1ad2715f1a70db0f90ecaf1457595d4786c0e736c9dabe0b59b6878665d11aa1995acf91871aa0cc9b6878fa1f2228a2ba8146b58d621e75a4ea38ef1f872c4a449cd6b2681a720dca2687a8e1ba21ea3a8a32634e24196469e3137281a7234e6fc37ed3a06a3824436e93a526e8122d39baa3a8a32634e1d164c6fda740d3906e9423e6318d3861da757d0351c0dba4e949ba1393326ea8ea2c7e479f60b5cee69cbaabe14636c8c56b0b5b4e9390f9bf105c32fcaeaa383a2999e72eaaf8518518758f66d8b59860fb0699124ea2a10e34c6e430cf923d0f5d460c354228605752756b49d478fcef (by decide +kernel))))
    (replay 7 10 12 0x115ad62d6cd8c38511f93ec1f6336819f230ea2a3e2be2067e493a8e18a175605f915f0dfbf20b5b033e8532b8a68f9de18360411895e43a72c3b6ed3856e290b5b36c08c082bd395adb96b4226938dcb0e37237233630edca3f1f85ad1f30e90ab637243235643edcaeb1f869cdb0fb14566c6e5875ad8151d99 (by decide +kernel))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group9 : Impossible (0x1000000000000000000000000004000000000000000100080400000000000000000000000000000000100001, 0x799e0f33c1e6783ccf0799e1f33c5f6793ccf0799e4f33c1e6783dcf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 80
  (branch 238
    (replay 9 8 15 0x23121d0866a58fe7d2199d43220ed1913eda52b548c3234b14849d48c333acc61aa21e76844d0f0d51b6568fccea7d85fc6940d2e596a89b0234a2da0b53e48910babe7db02c38d2ab7188326e591e0456196467d53c12144e6710cb233ea770ecaf1e8606294620e98a5188766643be34acc8dc82298e40a02a98702834d270b43b18de726611f8143e59936e190115b4f0596a79d6d3e5f96444161157e50d3ec1f982cc747c4166389c94544c4e5e780c36c7cd871a527261cfb0272699b661c5ac515133ee7d225df0c8c32322fc9aa0fcb22df9cb0f9191865990cca26516030318a698e7d8a687c8c89d229adc83a0f92290dc9f26dc321f2fccfa44a26ef876bfc8a069a8a748ef902a2b6445cc326df8fb03b4b53ec9f18177d9130c2db148b68226c0a458662917318177d876e481411334d817e59121cf910e9a55cc07cada63821e698f6272ad922a788f87dab607498e1393ecd35147d4ed851a40a2a2b44d93115b6e73c3a0b9a26cd86de1d6ac4e45cc3e44cd936ad1334a34c320769d2b587690e8b5ceafccce29b99c1d2b583b513076ad6fcccf0cb36dcb3221a08abbe08a9da16acdb72cc8d2748266155132724f86981543b48769c21d852d4753e57f07d6297445147481f549d39876751811df21a99882e2943ced6e41d3228d289384cd9b9ddab8749d403b56b9d513876196e59932651 (by decide +kernel))
    (replay 8 9 17 0x6ac562267e4a30e5c5628aad8948c979d0303a8d2c6234887c61d9b44c0609a689b2702a8a0698cca6689b2648aea1297444e4a78b5a3e2eb0182eb2cd221d11d51574c34a94839d1523f0c38c46960b11898f0fb36dcc0b0ea1a06acb302830277b0a7c886529694514219815456145fc304304c30a2a064cc691eda58754d036ca323d0f4ed1855d41152312ea479dac0c32102aeb0c82294eda727d66c87614f904530fb362291157e449d856ac7d8640f9646199148a422a24e45247b0ad58b58a28605f32d421e61cf92762907c80dbc8b21ad6f3bbf148b58a28ef96a1873e49d8a6038fc56df966e199f45d42eb2c90fa2ae984541f220b77cad23d856ac4e4ba8e8829e56b6e3a2778c73189c91e2d6a2b370cc3adc8356519f2049cf927423f36e5925923dcb865b909455b8646e430e438815b703edb7275e7156193e5916656d (by decide +kernel)))
  (branch 86
    (branch 68
      (replay 9 8 14 0xee81211f65a9b6c38627c92c8876599f434c4ecfb13328a175396998ba8f940c8f44c2d43261f2faa72ad81f30fb0ebaa3f0c834e0d2b6f15c16d5a1e06d946043d1313c696ac8f0d5a1eb5a3e2fe023d812d51343cfb774ed04cc6645b823cb56ac613241f2b687c8ef5d50f21d1f20d23e4b5031a26060ab689abe64a3e768484cccfa19944c3e527011369c3c96ac385ac5d513946756e539875dd0fc89cc3aa7836d1f3f22730ead694c062ea4a419322995d130dca2637322ae606e67d776298cced34c2292299d45143e5395cdd11811f55d41f31485d5d1181614c91a48f3b56d6fc14c07730cf918c21d14d5ce456e428a1f6355132d5a51a46e4908d51848c43a6c9b563f2fa8c98318f20c60f8318e9a0643be687c1b95b61903e6190eec3247b2322c161683e5f90ee9f30cb3221d10e8f98660b9646944324848f0738d29f6ee9dac0c7a01f31ed12fcbba1f20f9b22768c8a0b3e4fb0f90693548f866455fd15 (by decide +kernel))
      (branch 143
        (branch 109
          (replay 9 8 14 0x7e43326a837248c332cafe0690c2e9a6e0ed0648f611e9bada3083ec818d20ea3188a1da46226e13a456ccb0b28bba2522ea43aee87461d19b87e7d6e437328b32b68a63ba0f96041e41e4532fe18c0aa68298244fb0bc1228565a8819f61f61dd8a428b02c623b8863493a1229a6dc89499208991e7685b96a488c21eb4e2455fc3082d41d640c771221788a1035fc3089e3d812207a618c23d86fc3d1dc03087a478748623d8fa3180768568783a98e4391490e9028919de6310e9bfa7651074a2a09d0c4f99d46944c34d0189dd812dadf8b6887c3e2da0ed7758199d6b30c3b4275dd09d114eb0275991f930e13a7cc52349aa29ae643222b0fcb9f0c96ad581a44dd219dcc913924e0cca4e37261c32fc8af8d2873c06ada9e6fe3311889bbbadc83c8326ada9e2b65fc6acfab4ec3b730e93a861d855fcd2bf314816d865b9a44115c0aadb0e4863be0f949dcb0615278fcd2b030c87c83e5a727629965d1048a34c32432dc96a21907752190d8514f8cc9d3265182ca3 (by decide +kernel))
          (replay 9 9 17 0x46234e0ed69e574dc7d40d51dc748fac381aa7ca262b639ec19467dba6027cc91b96ada73b41aa0f603d1a48f1220ba261a590c1b94e4696b4a33ed850c1ab63a4915b903e41a6899daeeb02df8c9915cea03a5455b4305dd326510e91ab22b0eb986e4e71870f903eb72c3ae6769188d28276196e43b5f50df98777c0f9605bf8cd7333328bba1f50f966ccc96a19b10fa293b5a76fc66c30676b4ec3b72b6aea17f09d0c4f9034afe608746191dd17f5b4d2c52df881a6e1f58742178c49bcaec9902887b260c943d6d6040c23ba5a8f60d696d7cda707ca1edf9f61216fd378a40f97462914f22b28e511d10fa893c331f88acc7606515ae0b614031d0d1ec6113c0d27c8626a86484386fc63184e9018c3055b614eb0949463d86e5b70eeb7319876b025fc4346e6315ad731b710373d3708701ec1e8c27493e7d85e0f61f7218c983ec60b7321898d4f0ed1ab1fc172c8768dc86488b02c621d18a46fc64b720e93243244fa6080c2638c977cfb6e469c6e4649f689860a6ec2cae1d20ed6e443cc96156d9448f1f44841de129355030ac7b07d9aa1f243c21d1528c0563be57114a1b35487039cc10c960448a27198434c95147b10c4843eca305a9f21ce0e72d469304488f62421ce0b4a30bc551151923a874839cd51f61b93a51510c115864d50e904e8aa186a6992778f6308ee08991e618898909813e4df9920325df30d6b40c53c5ac53c3bd2156c3027c8664e979c1d2a28f90e9454553ecc331c0ea76811556c6907b09f1a443184e934c0c93a46986e51310308ae519f51353c43c81ad62a8f61292d4b5a6e1d22b66481da48837e74922ada9e1d29398e7db0a09d1ec18e34844cb5274873ac16a4387e4b51924e8cc92222974411594619664610199774f9274690c4d514d5f (by decide +kernel)))
        (replay 8 9 14 0xdf9756e46a806280c770e7154f90d51f437edc86fce75fc0df9ce2aa2622a1a19210d128a2aee8d27c9f64e828c691860a6086886188d26d8664613247511510ea2ac3816e48836c7b184ed0439d157de75ac051851a9e898c64784793a08f072c8f6fc2f05185e10323c1788a06310c551eced24453c28a8999205344318c28a8984dcdb0b47b3b4e9184e70c90479827c8ee21d0909f22424ec52e892891508ac32fcb3228a018575325130db90ec3e8993ae88a2832676a9f0cc8a023d9b19b274c18a43ae898c43bb0c8326a7a8a2748aa2728b723484784880ec699a507b0873a21d96a21879ce71a61d277816a8a90e37216a899d27d85e349da03d8aa332484693e49d0c55b (by decide +kernel))))
    (replay 9 9 15 0xc25a8c91f914d324910d50dca261da1dad38c22056e54d3247d21908cdab1857ce193f25b8349aa02eaf398676812979cc33b5f30690f428a7684e87aad84e42f1ad0771ad1464e8d21ea265a82a82269988993a7683aa1a5a8627c83a29cc524a45142758a6192195cd1310ebe6bf9da11f0d67c847c9d11f3b41b68f8d2f984e860d1f3b434ab60d316a0e5a665a946768768d29f23589167d3ba43435adc8818eb1dd3e5733b6031991991815343329385a86950f27469774f91753321dd2d4a2c661ab86440cd35fc66453443ddd8cd733b5f344c613248911ea2a37ef38898b6a760c7304324e75fc25207c9ce89a2a6386aa4ead89c861a2a37214630c690616297462b61c272af84e50f36d6b47e051f90e8c7a8a86965921d3f33ebce29a1a603b1a43243d0742d4d693a89cae6e890f9ad0c91395cdd123d6d0fc9aaa686a94d0c4f90c2851b72b68515132dad681ec6a98615f3542be6aada89b0e35a016b15986879b60c921c39705946afadab58a294d05a81a4d50c4f915b0c0887be65b8c26483a7d86b46905509d87a3483a0c110f0d264a26302272ad8d530c9105a9f205a8c085aa1e69c56899923091e76c32449de146146698cc8313545b42287d864c7b324e71290c43c96a3ea1913b6290e58b5a3e818d696e09108194d28cc13b4534182ee9da6192c864d45945f5076a8a2314e42d53b1188649a736d1f9ae056b5f31750db87d98e7693e1da0d33b4a330443e9484a49f1a4b56fdb91f40baadadc8648b68ef9f96fcb51ad290d510d2d5151dce9 (by decide +kernel))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group10 : Impossible (0x1000000000000000000000000004000000000000000100080400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5f6793ccf0799e4f33c1e6783dcf0799e0f33c1e6783ccf0799e1f33c0) :=
  (branch 182
  (branch 204
    (replay 8 9 13 0x6d9d23ea0db44ce93242242840c3c171fa2647905901ab62e69babe6db960611125083ba36ce92446901dd314f9184db11321e1aa7492264b361d205ab22189f2d687c844b2204f840d9b285456dc0d21915ac66d85284e908996a7cb970eb562516dc4fe9d461e8921d21d23c3aca2ee902872d0ea9eeeb562197d419b7754508a912c8942db9f2fc874da71058f38775135159b24187df51f9031d1f3e47750f0cd9f2bfc3f0cb0e086b0a27528641120ccefc8e9c3ecd887e3f05373accf1fba60514c921f33d2240622a87ceaee93abf2fa8749f51e74e422acd98624e1428a86489387ca2a7495a1277cc21e489921dd7cc1d24899333a730f84559b3f272c02b4eb44cc93b43ac1da8a94274bba27779c61e1d03beb99da818db93b4e5130f94555b82e195adb9 (by decide +kernel))
    (branch 214
      (replay 8 9 13 0xdf9d294c52c886461906fdb91b90e9644ed4e430adc87c87c9d23723e98a938c8c0ad5a8a09d1aaa782bd27087c0a0c24e87ab5914918a291bf20346332b725a83143147da4e5a81b918a5aa1eee8d21895a0af85c1ab77cad21f645bf2d6219021e036ae652b437eeea2618894816a21e77c32b598a30912043d1f354628eb22410f47c289f21f4628043c9166c7b96418a519d69482d42d45118a4480d25ab56569f21ec562d6075b720c4b52b406db568fa1e898056b7edc992c2816a4389d2b4f93eddd3b581 (by decide +kernel))
      (branch 220
        (branch 205
          (replay 9 8 14 0x2d6819f24628644e56b8741d67487c93a1753a43e49d34c22a11f3ec69a267482061eb021464e9f2c3834e27223e8aab6629f21f20f28a8c381038651889cb6e6194229e9dab6569d32c8c235629a56e19219043e0317587e2921f8667d0d340606dcd344df990c11586df92172176ae030515e7606458c43f2d5afeeeb7e4320d30dfb6e1e863b56d38c21ce087b4eba942518115095e1b6ddf37763169d8508ab7e22a1a71ce44a26ef86ae0372d7f61c4e4454738775f96154508ab5614d285bf0949b614209d4a4db3ec21e8a8a299289bbac0ad676861d1521f08c60369d0f0a124186ce8840cdb32444c28f3a518942ef87c83ecf95d50f79d872031a71dd43c23e56ddd07df3061e3169d756ad390c522a11f047ddf79d0f4a411380c272bfc3f0cb0e087a1f21f866039f414247cf91f39f5873b57509c88f877e03145916310d31df6ad0f043c2b4db2851306ae3f80c80ddf1df9163161da73e4266c2842f0188ac8b18914885e0361485cfcb568781b650a2621b80c3be7cc8b18b0ed389488f9d61f60f6478c96156b3b5dd604b5 (by decide +kernel))
          (replay 8 8 13 0x864604a30604452c0bbeb5c861d18a430b3284e41857cddd2d629114bbb22ad718b7e1f96145fd4d1850c2bba30a07c91276be69c84e5bf023c892d43b50f77c1f2628c09dac2a8b1488fc3e5e730c4e4272f3bbe0e977443cee91ec2c8632213b284e70325276050e9f2e5c16b5c32d5856d871d35ac5ac7cc86dd30c0ad621b74d8749d4515c2e6c384e434c6da8ac38e98406879daeeb02b593e2e660c1277cdd35ac36e1875ac6110dbba0f960421eeeb0eb5a4ea293f0f8c088aba62292658c5dd61c0db2d430b3ebba044df33eced516290f90c936c1f2c3a730ead6e885d5e7043c8f80c47e2d6f9c530fcfa06ad810c0a4ee9a8b14821779d8199603122a178a44a21dac0a8b0fbea1df2d41a6c0a7624186c3021f33e49d77cb536c2d42262267cb0216b6051534ced7e5dd6fda7 (by decide +kernel)))
        (replay 8 8 12 0x7d4ba88153920b0b50b5244ed6041540890b4ad1e416ac08e593973c313e5ab0ba814289a2a15f69c0d534e87c1eca144d8179cb5224f97e4029ed596a49e59017566dab2d659286193e42721038a4a15d42ea8c6590ba8b5c328a8f391e87a7d4913b43cf1886fd75132bcf189188630c9f2c0a5246232213a0a153d9109d0d396ac88ae336ee91e76845410f1ecdf9f6dbb361276fc13b28ca106de0366dbf965a75d41cf43c432c0a2a20b8645d6296dd9b081b020bac06878515f549c1f5285756de2969cf9615d1 (by decide +kernel)))))
  (branch 200
    (branch 148
      (replay 8 8 14 0x4620302a6c0b1e8bac3a569420bac3a6b4ad0fb1d14340604fb2d4ed24474b5a9c87482670eba234a74539434798a4302302c2cca0e928408a82ca123c7cc16e50c0abab5605ab57028509d1694089b2719b020fb2b4113184b512250aea044dbf64d8113291218147c3ed5f285756ac47cc082dc7d72c1f36fc56cc2afe8a9f6d2bba768455a506aa4e021e6a9433ac821cb3eda50f98f9c628ab56eeb02a683a490c52082c6293a5a912112c1b02d6c3213912cba211f6dced5d61d10c90cb2630656a7214f31429e628a7b0693b02d683b5751d11f631205119cc6a6e7f0d6c3f4490e8d6c3e10fa9e768868a79da22a733a8814076c2e3e6bab7f0190b843af3ab6f9c0a56ccb1885343ee651ec3ec15a8142d604f90f9bbe14d6ad9b0babbe618535bf1e7121113605bf6159301d2d6b26dfc3e0c0b36f38905810454a36054d5ae0b3b619775b9 (by decide +kernel))
      (replay 9 10 18 0x508ae43a29aee91e26e09c9a6c98aa358a68a6b366188182aa2a2663368aa264388a9390c13ea0db64ddd5d4142578a3081bce488df8df939774c3015d212842843121d5b1f415486829e90a061421895e9d861c61dcb8740f48685a82ad6a8a22a22a2ea514ed1ec28c122608d628a0fa909b614534c29a28a44ced2b46283150316b454c139c5141f52136c7b64c4dc3badf8d69f63e86294d1151f53147d0908fa6da4e1f5874d6a8a5b82065791e1df14540af9b5a0739462b4ed6fc7d4ec1ad2d487418b3ac82ee8faa8a4882b4c70c534c7d0a68f2044e8b82d32c824827764301da56a2657831ced47e1f24418a0c52d47b2b47d36c87145b91f274835a778a2887c5ad9b3970e840d05b562062b93b77477450877418c06356e1d3ba3d96e899a6fa90e14202bc571f4a101eb5a20666c40c570eeb0a154fb1ad514912d487054e93b40769de6996a15a1543142a8ee85362b1420a8d61423a87a07a07a50818a439390d61e8760154d543c2d0df85a1880d523dcb69c5cc15e47b0adf83548f33260c1aa1680ac3a265690c8568cd87acc8306568568478f61ec320168c52743d06d87a60cad0ec316b4b5604f90ef0b9a8a3ba226698629136b422a5a8ae35a2415154d36c873a435a10f22656928a06ee9188c50cc97544cad2316b4b5604f914489 (by decide +kernel)))
    (branch 290
      (replay 9 9 16 0xe5839d0d11511f51437286a76cd94237204ed9b6e50d6655b14d0baa4e868cc8f9b968a8868435990dfc32f986057582cf90c1a3e37286992298628508dc98b2b8fc9b94340cca3f0cc8237245628d225685e3961dd6e5ad4a43970586fda53f21f972d997ccdb3ec0dcaea86b321d2314396cc8439bf1cb66db902dad80c1ab99c3bafcb96cc85a8d5a0b2b46b408aabe56a723487620361c9db36dc81f2ccb5a1ad10d7e59972c6b4302d6b4e27629aa7b36dc98a3f21a545434a8a8761864ec40c8a8d29f909da0605cfa63840df99ad9b6e40899db0cca216b6b40cd8db44cf9605dda4422adf835a89b361dd6042676b56b40de786469469599015a899f2eeb0348cca3f21bf432d589d8ee90fb4a63b36dccfa20b08a9db0cca2105ca219b6b619a768b037f45caf28cfb3596a0eec063bb0d8c08d68eeb72ccccb4888a477451a44964694d69da3f286ca33e8c244bbe0ad6fc3e42b477c56cd85ab0606205363f31c77b962313e5f3225a510d015b1ec628a9f2fc840ad2861c18256b4a76c330e864d451bf69c2056fd453a434e7c8e5a8ac1b5a1bf2911bf8a6051b760d4518706224256b4a35a0879da4f843cc969cc3a26012169c51324ed061830e05535153e5131ad0c39f20c33e42d50f0d308f06ac5123d1f43da73b513224ad1ad0f934e9b98ac0bbadc8192077a8a8786061928c815a76e4f93140f90afc161f2fcb968991222a66c1f22be1f2fcb96899121f29d8d205a8d30285a9d240a72e2b0f90e920569d6b6e5ad2b49444a240b0fb361ad905f56e50d66573 (by decide +kernel))
      (branch 191
        (replay 8 9 13 0x17587430efa905cc6315dd021cad192192087144e90eddd0871920871443b1f527008aa2676b7248bbac08fcc7a34a5d434a3edad4cc5d59b06054d3f25686e4fb4343970591f3b5858a42318f45348c43d4cc1cb90e0b434118bbe76c3abab3606969d0f63d21d5d421a648e98356949424886e50d0284311ed3b814fb4cd859643f23f305c7a3f218243a7cba314810cb32fc9f5905dd2590c2cb233261ad70eb732880b5775b93a41f24323063a6296163d08f5279643a6296b4ad1ad3f219972c77da55d404e4515036ade70ec3e474a2a35626640de7081c323eb15b0e89ca237e3970e8dfbeb1ebba7680fb8a6431f2dc86e58543ae8805a9b6dc993288874874c9964876297442f4367d (by decide +kernel))
        (replay 9 10 15 0x1754ec1a490b5a56830e30264ca2eea9a10d61c30e3bafcc521937760b23c1059f6d3c0b0f80c15ada56dc6e61f43c14d746193f2df86acad0510b73a48a83363a9f24548f43e21a1dd61e0b0dcb6f0fa1e30e7e5bf3ec2f1b90dcb32868515b96b6031831990f9306d695a37260d4d77d130c38775b91214a44ec3ba769872b47d14e030d3bba416b58eea296fc8ac80e290d382ddf086c0636ef386e5b701131fc06cdb0e0325b97748add36dc43a309b6b5c161220c93b47d10e90ec16ee849db96b4ad22b08c5ad80e290b5c8705bbe30e1b97759908760b774462dcb5a8f86e46e61d80c0e9a2e291b98760b77c89115a3e2760310d36b4ad29a8f91e06a95a7c9bf43dd369cfb44d850baba60e95d53b0a79f22d63159360428a8787da3e05377418aee8c24ed733b40fb3e437253c8f49fa45457754d082e515d41b96067553424460c9f07553c454332308760c936e36da50fab72cc8ee50a1a0bab56e5860d7530c28ac0a9aef8ee9028a6a8aef86483e61d0f97e48914d0c721c5d419256b361d21893e14d3badc8dc8774ed224c9245453ed851450e749c324a28618c927cfb129094bba4554d064a1e36d0d2842d47754d0750f93b4452eea9a50869e0527ddf05b93e0d3982326cd942d5a6e1df086a511a415ecd942d282eadcc7eccc3a3020dca1e509da1f234a1f2cc986568d58c0b6e40ad2b7e0e8942c98fab320c9b56c0a9ab5bba8f8fa96b06656b43c2d6eea3e768695dd534895cd130c394f43449c49d4512753d4d09d8d55d419b31c664b50e8b7262c3a86886a19535733be33 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group11 : Impossible (0x1000000000000000000000000004000000000000020100000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5f6793ccf0799e4f3bc1e6783dcf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 181
  (branch 210
    (replay 9 8 14 0x4540f47443b40ef57d3b12910c3d6e4b5076a3e23e89bba9c856c2751f11494474b5a11f11f56c451b76b4c33246901273a49996a618898898e90bcd54e4251775130a10d5912cc9d2648aa05135a22a4791211303251323143e1b774ed21c35a1b70f953489455811541ab37edc8df87d8dc8dfc5689ab70c9da21d6e51551415b6e4db0d59bf6e429a99866515a26adc321b98751551427274874afe06dc893a4432e5bf322857d930d3844d0f7753947db96653b1ad11321a7580d544d2177515604692b41828683ed390e75fced048248235a8f912eeb728683267d13986c064a26f3c8221a86651047e41435cb6e4ed664864508252638909ce0af484ed284d5076b72034a267394260a2a1156e416a1483b4a101619043b1fca2dc8dfb0e0d208a89d8a2eea4edcafe56861c3ed1f56c304d6afe0ad0fac82288a28bfca2d6b72cc99208949c47ca291588f9450644c747cfb7761b3b42b61aa4557f77418756c5fdb76e5bf435393a47d (by decide +kernel))
    (branch 214
      (replay 7 6 12 0xee8565910c6450908b586421f8fd2709db6f0cc0adcb3210f4dc4cc36e8691f24f0293a2661221dadcb323bea6992114b4e2da19947e653e4b51dd11f6e43e424eb6a3eef8314f93b605485810ccbbe1dd865cf032662ada30869d5b74631193060d22c2e5ab32fa901899bbe03e58177d332170879f70f86aced15b31c2b70fbbf05b6e0ef4cc6dc1df1fb26adb4eaf877c3beadba6d3877928ab63a299b6e93827464ced43d376e545 (by decide +kernel))
      (replay 9 8 18 0x1ab43c3250d44c1d240b1f88a90f03f28796b33bbe89b720e7284905f510ca1e22622636e9dbbead89444f8c29bb7276b321156fc43631882c7cce9cceefc0621e6fc4e4e9bbef3c5627210f6fc22a36d0f1ed458640eb47cdfb0e28a0f922a8fa72c08a2810f34cc58ac86c1d67cc7ee9b0e252272354f90f9c523ba7e4e8c1610d515d33ad8177c4e477cfca8a2723be7e54560c35415f3b5453ac60cdf920bea8ab02dbb4e0af912a287ccb50f91374554536c6057f66c3ea998fa9421931430eb5622a6ac864774c13ea50bf20349f31f89d84ed5b905dd09d845675904e97e436e486eec823ba3cf3abf2cd83b675087d223be43e75774fcbea2721b71d664856dcb3e60b07ccea1b740d48bbe0b50c479c1f328c1650b567489c8ad834c9f4dc2d53987cdb865b966466419964de74cc372ccab21ab49c8647446fe1786cef20501e9f2454fb0c3030257bce1598e08a1ab57cd50359127690e30e0a23e8ef15c22ac0c2e5aa3e1296ac1da448c50ad0eb4325ab02e881de0a39d43e4f9b568f93b2d5816e5df1a701867c8f3a0339dab2657d4b5605cb105b9603570c87cc3a8fabe5ab72cca7221b6fc23e434ed139485d11157e42b2d59f91931d318166e0307c959815ab74403ad1f0ef80dab2765ab02dcbbe1b93e486474c3e5e76e4896650f6456d1591924dc23f2086994223e90823e44a526a843ca1114a1a10f3b48934cc944c22aa283547ca2a22aa284cd450df9a73b407adf9f28ab3608aafee98285333a6cd9ab36d815b406e5dd64df94842fe1a734c34de74841ab4a5dd77e051291371d64846ac6acf95b5b9455816454d (by decide +kernel))))
  (branch 195
    (replay 9 8 15 0x43ddf4cc1df2d4ed0fccea3563f261adadc887db90b52312843a210f695913b4871931b720356e1f1931b7074bf33a8c715b72ee9b636e1d68a813e6487c9d2db84a28fb26e9a66a6b7e0efafe1b9515b744c36e4c6ee9da1dea6a661d16ac77c10fa45df6e421eefb6eeea4e2663ce22a939f60e9a1b515df08a9f62fe818515913327487d905a670f820377ced44cb76dd5b18c535288ee88749c44c7448f08c528c7f45bba3226642fe5aba30fab60ef4cc49cfb14d1d123c0bfa4f1f8c8c6345bba23e23edb97f87d5b18dcb07c864816d80d931f4516dceb21f0e9a1aa28fa83a9450148a81d2c8a8b028f228a56421ac98fa0cc95a564d307d8fa64b6e3f20df9a674a8abf91e57834cacc0640c80cc883b1b90ea1aa19274b26b685b60307dbba818562882b5dd0af07d8fa63ada3188a5bf1ab77c3b4e93bc3bb0183be40e1d1df5657523c1a674a8abfa262b237e1d6d586acaf5fc0ed305590c11bf3a6631f48f08aada08fa1eefb561b9904115b7257b5650821e479d647ed58fadb88a83e4af03b50f86ddf6ad7f5153723f1158d2b96a2ab610fb72d28cc992db877c6ac1df01bbedf95e3be060b6e74a8a89afe999b6d38d3828a7c9f569c093b6e47ab61370dbab6bab4ea2bba10dc7e27e0b35608c6031f947db71134ddbf229075a3ec0836f01937a2c0eb47d5b87dbf0eb24e1b734e1f8ac9f69d6d6e456c3eced66583 (by decide +kernel))
    (branch 223
      (branch 200
        (replay 9 9 18 0x1294671f83a59377c6b419377df30d6be70298e8f89167d122bbe87848af9843dad80e298141ad4ccb50b51d26981de43a7615a2dc2762038a4b53b4d33ed0f87da710d036d334e4fb1cf0fb1d26e5931ad0dc86e50f8a5930fb231135c329da173a5cf31d1f6dc16afc8faa722729d83e5df06dced21c8f0dbcce51a1e074864cfcc865aa3ed58c987488796a2980b70c5b93b40ae7485b8e93e45134c05690f21c434ec56c9ca3e639f6afb4e15b23f74c19372d9b4de17043e8d05b5398141393547ce3da36313edd308fe1772c28a7d90b8a34edf366da7147a03066c9ccea80e8b8fe59073a3e2296b47708f93764e1798c3b422a56da7074bbe23d964fc88c4fb7ce3f64d5f1189f62195b5b91393a51f0454ad2313f2519869bccedb8f6114a72d38336d39121b92bcad2446dc8644ddb743c36e04dcc343c7d99529484a100fb31da72259b11528415a63932863a9a3d88a1dd1b969d391b70ed4ec9b95a289d207ccdb4a50f139018c2b08ac99b63369bc2e39e10d1b944d5b64c1d2c980536758168b9641d21d123ca17ce6764e3f14c22a61a6e35a2191ad64cc75b51f6dc6e456c56db94a40eb6dd131cb14d2dd1f3a443c72c80e4366c3a42b7019ad40adcb6e76887a0505b4fad1b01ba61b95b47e5dd66cb569cd51861b04dd4d01b93b4fb605754e40efc0aa6b02cdbba09bbbe8788fdcf66c1213e4c0b36fc8898769f3406618c082056048fce5b2715abf3e9373ea5aba205aa1e42e10f90ddf4e422b10f8c6033b5b769db95b5e70b51371370d3a6674b4aa683541d3199da27f9061b8645644542b4b53e5f914d1e71295359b0356d3a2a44bf218179c6ad4d6e5df113113132a267e4a12b4a6b96ee83e4c30fa22969451448cea749836b57f (by decide +kernel))
        (replay 9 9 15 0x274d3090a3ef9a270289b83b59308fb26cd8d58cd946efa268a811f32447d3b2243ce6dc3249443b48a651a34b7a7633285135142fe9c823e056dc1d689b0227240a1f58fe1b2050fb119a26c0c36f3b6ec98605e72418148c49fe1986c1f58fe1b120c0a4ca3ec0c2878c08f669c36f3b6e0f3c8301879df5101c66f9b36ef83a0ed34cc087d901a4143c2fe3ad0f66c43c47c90b6ec9a7656aeaee8d587e55b027320c06ba9dadb836c21f0d93b2d5df115087a2622980cdb20309ac513e4554eced6dd81047c9cbce22980c455ab43c18179c13943e296ae0308a60347c87c22a778ae8796aef8462bac061f98fd45009c9f287aeb14c06406fa9dadbb4e08a9f2c090d844e29604605ab31ce5afecdada1d372c3bafaada1f23e613322421adb8f9c569d856bea7c87da9ac08c080fb14a4215b74d458fc06156c87db7514e964db96b42b44dd4d056bba26ea6bf20bf80f97e5a747c47d378fc631f317f85d288ef8142cda2686df38cd5f775b914d07751f2253b056a2a0d5534434b51ec9f02667dab64dc2b413944d1f64c4cd7f1eddd17f6b5b93a5a5 (by decide +kernel)))
      (branch 258
        (branch 125
          (branch 90
            (replay 9 8 15 0xc183b4d5866dab24e276d289383ba9cb36d5ccaad912f3843dad15b5fc322748e598eef8c9832699b36d68998284e923c695936ac44c16d6ad3947dcf39c21aad9229208ef64cf9074e3f3e47690588fb32eeb720d547c26623ea2a7221a93873cb73ac56c3a47690d5d6652245b41dd645df73c56c19149d5b43447d6d1ecf96ade757c56464839714a7217f6b460d0d49c3968fe2905d4514ec076a72cdc3a32322c861dd355f999c6e4325d1964eb10ea1a0eb4e439e87856ddd4e5933b665224252ee87cddd6e5150dcab60dcc86639990eb21d94456cc71ad87ddf1b913b1d15b4753bc3ce638fc8e88f3c566387a133605211b94551f66c2292bcc72422b6229484ed1b90a286a660c9154b68ac8948aa86a4e1cf1a40ab1481459b64d131d11b9028a76adbba768e8ada8fa7239e0a31e43b0c1873e4580dad2248f522bbe0b6a723ba9dc8a1dd57c5b6030dc90e16d7753b82ced114a1f6b5df47d0f3e5a7 (by decide +kernel))
            (branch 116
              (replay 8 7 13 0x272332a2834c28ac991289a7639e998454c727673872c2b43223098a63b6e0372adb22dbaea9482b415a7ca729d875873dab13928ad395e8aa6602bd7f0d34ec332d383a44b961152bce744d5f1210665a72fe1df1df14d5f86575008957c1453b56c7d485ad2b435a33235ae9abe56873cad3bc2b4454c55156d49c1917740f3b6e8a61b0cca7656bba535b91ec6dc15f6959972c10195aee8c8a9a3db730c86650f96e19111f98e2da3bb56a28768b6b569c8769596955f1059058c61a52b5f966421f8659972c15f1f93b119c7e898a6b96dcb6e19119133206461d64cf91918c6511eddd09d8ad79c535d36e5a766c1a7225b9029aafc324eceb184332648865992b5216b51f (by decide +kernel))
              (replay 9 9 16 0x27423169d812b44a40c095a43b4e7c9aa01b6c095a449f21e86aa8a0d229a6484a51535422a508a699214afe05698a325455b421947cf911f112c8822a6aa4e3ba86b4a2724843220f92bd3357c6444e43149d0d8a55b04860b0a29f2c98cd874ce5aea94a730e819b56d297443b466e1b47c482768770d59132b51f665dd1ad10fb96af84ec4ecad44c4e5cb06d89da26ee832332a9afcc86122c063bb19cce2338c6659041de7760b0ed416048a9a3585b8c60f95347b8cd3fbce272272e5844ddd044ddd864645f998e43203076c661d844ddd9964187d5f47c4349383150e91592179e1b47c90487c56a1d86c4368f8ad887e1b15a8fc8a47823d5f08ae331ed1f79d130938af90ec368fab6e98121874ed1390c712134c1d44c4e43b5914ed9b11328a10d4e46d90586aa3387d910435294ec15a90a26cdab6afba31fb6e4863f235a21b56dd3904056a26dbccf2286b5dd03370ebbb21cfe24385e591d30181535b71ee2b1dd80c86e7f79c8a44663bdf39061f99d5f47c21d645b7090d9b6642528989082b59123c2260d58748f56d2974435a1aac8ab6e9b6eaf813b31c61326ad9ad09db361a666d131dd1453262721dac9a522299944854d6461d7448acfcb32f385348ac9949962b8761b56dd347e3f69c22a8688aa3e09d4a44e4c904e4a1454d556c69c4ec4ed0f09c8a6a1e648d6ee920b3272ced5fdb9 (by decide +kernel))))
          (replay 8 8 13 0xa683495aad9f20db56c47ceb43413b4352714d1e7233965cb57c60c60d0d0a69f218349d0d1dc1ad6de67120cce93b4e46608f1de410f924f318775131df0b849e4123385d2cb4e32246621a3b87a1d69387c83addd4347b79d5f47c6dc69c34ee899979ced5fdb9086c29a6a8f6e59de03d304182768a6912d39b60519da89828a60a2633269d1516d03056d28d131b706959931dab47d9b2b45b41127c9da9c9ce3222446443b46456d0bc3b4874e4d30dbbba1d32bc1dea2c2ed6822513030462c82eeb72cc992748c186950d01da5bb2660dab305e7073dad64464c146e59936ac326d6b9e73877e4511f1dec98d28ed245060c1731bbadc8432eeb2215b3e4b683e60ea35cce06e4891ae6705e2b4347b6ade757c1395641d1b907ca42356c9a26ba82593e5a507462b43ef9b730ea1a37248a452fc8ef833289b9656c83338e58cc8cca2633621b1eb570eca2ee8e88916036e5ad69cb5 (by decide +kernel)))
        (replay 9 9 15 0xfcbce20b4ec08aa8a8195e779019058695e72250344ddf16d18340c60c60ce93bc79d1f8ad8c89d20e994432314b5a73bbed3a4e064d5b30db710d7cc5a90f90dbcee5905844d9964c1de432ccb96d589643543e41716d1ddd13ec43416d56d393cee59228b689f65985e0b21d42e4b2ccb264783e4e7085ca164cdb1dd031911dd66472c8661782ce96dc4165d5cb094b9624e17549d0d22aadba603e61d945f91450d68c8942ad98e868898eeeeb4f1f834ef9b5621943c4a4fab36e581f99146966434ac987cb22e881a58762982c8c482c8a61b48a57b363a212982ceb1148c8c86579f566e5909ca4f28b968187e599105a0615ad2882c865216453972ce9069d0364435a24e6ab262524b30db227d81a569d0364412756d914341774ddf57c8a48a5a70d30f399b57c1271de3d9f279da76add11f909cabe7e59904883bcc36ad5f74422acc82859949ce906d9aa2764543ec8aa4e74827687b4e24e11531ce90c89d213b49cfb05d5f185d36dd7f (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group12 : Impossible (0x1000000000000000000000000004002000000000000100000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5f6793ccf07b9e4f3bc1e6783dcf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 194
  (branch 192
    (replay 9 8 14 0x2055fc6fc2d51347c6641b6b68434db4542d6868b6a2a35a28ced6acb522429edc91507c86da2a89821e1dc8f44c8c50d0ed3e68a83247391e0ed4ecef1b922a2524eced435ab22443021e5b8d25a80a64396a12157c3131c21e5a8909a60d3afe5a87c9ce299da0d5a26ee81a55f1ad434613251f2b45d41de6382d50f39e190699aa4661ab8fc0a7c7e73c56dcc322eafa9da488898739bf04e4d315a47a267782be16ab6a2a8982a85a87a272535273bc3105795a09d2d4890c50775150dfa2a4e96a448623c9f2c88244ed14f14f4071fc320c953c8651f02be5a8f944ddd4544565969447f14902902d2315835a89cae2dafc85adad1bf1f320c7f0c86b5131ad14f8ac1ab53d6d1d3044de790ce79d482e038663f965b910d10d3721a54351543c3729d8ee9b957c3a2f98516198156d324272948eea2a21a64428d865dd4543d086a1e0819d63595a3c8ac8021cd33b4b543c890b71b92766395a898d21882d4b68515d10698ad44d15224ed04e8d61291e46b43f27690e34829e638d28a95a0c97447e515224f9486313ec0c57751f1290f953442e1f2fca3d8c5dd3ec2526d818a9dbba8f8f983551523c47cd30f911f4ec3ba37302b7e3721b77cc6e60b6455f28d933ec1f2ee9029910769a6a69f60c94ec93a1a14afe4628a4a69de0fb21a2459b036cfb2ea86c485b766e1933203bf2cc33059aa2fe128c32d5c166db7229e1018a7c323da521f67795a2d616b865214e5915b4a1 (by decide +kernel))
    (replay 8 8 15 0x3ea7e40fb8f56d1f91f95d502a521b73f2c885b6597467d2411f98c48c56d2192199667d47ca10efbf23265b453da51a57e61d1211b76944a44067c9cec88090c0acdb3211e95a7cb230ebf250b561d219314547cd37441d2d683b4e98645d41aa435396952964629003f2af9f65688151f316193a5452330814206ada8a3da9f2ca42089c2e40adbc6634a17f815148d5829f0bc52c992094882ff02bcf33cb319d1b18c561a52d694bea86c3a20582c11f6fd93053d936440ad695b70dfc7e13ea726a8fa939f62d63cec984e5b7696753a498c2438c56b0c891f95eaf899b7ec9a8ac1c52d6843b3395f5fc6647c89061d99c15b79c6649186419b51415adbaeb0c853d9b10ca06ccc3b1fcb206ad5b0cca26a7cb30c896619275905f51b73eafc813949c6dd9990c6643bed5cfe21d44c645275ae598667739e0b5b5b9 (by decide +kernel)))
  (branch 191
    (replay 8 8 13 0x36e22aa78cd833653d137451561c4e4fc8f3a9e26e2b2a78ac99b56d873b4a6905844c893b4ac86fdab115206c3b36b682d5bf0b566c53c8fba230243e605936e5ad1870c09da4890e8c08e9244a114f23f15f5adf56b453c23ec996a10f79ca7b36d583027cb4e12166c565f5285f9062840d133b54f10cad6d6849d6b2194543cf0596b6ad6d6e59912bb5a1de14624e699f61d360435a76c52178c6114a3d8c657a943ba56cdbc32fa87c8c0a9a6e5f90768e9774605ad80c77410cb57058db8f9b7e89a2a1271273ed4d47c9bb26086abf018f914d0fcb56eeb7eadb0e432044b033296a082d87105ba2d3a2ac0a9ab58d582760f961d5b355b957c11544c1da5a8ada065091e16a0aa50abeee8302e7918b7e87e5707c8f9b7f0cbea3021d3148604f90e96fc8fcdf9def9c06d688a873c1da3583f332bba7db568ab025154d53d91 (by decide +kernel))
    (branch 200
      (branch 135
        (replay 8 7 13 0x22974485c355a510cc167ca9a0ed604604ad0ba8bab56696194a42d405b9da2a94605bc32a796ac0816a1f26aa2a2761aa21c6fc60cccb5647a9e76b025685a8154f935406a8863e61b53c252ba96b14f20b69cd2a06ef9da508c08327189f6c393b024250a9e76843276a52a6ad62196ac8658105ad811f68a95a29e1427d9295d4b50ec897746fc3eaa7b3207c880dcf1dd20b79cb52241f511f53de722593865995ac11f0cd9daa7cca5a94560dad (by decide +kernel))
        (branch 156
          (replay 9 9 14 0x1292d6d68dc830edca299f4776453ec3721a55ad0d4a4eea4f0e8899590aca3e768694ed0915ab1225a90eba2b6ad62da3ac6e4948d687a6a8d68939d608acee14f49dab5b4d69aaef8c394f021790dab5b54f77c3ce4871fb721152438fc949aaefabe73cb21336dc77c0eb485990eb39c891ab14f6de433e63d86477435b0bbbe121abe76815a89bce24344e17053d132b4776fe190d30f39123727496a0694e93725aa52229744c543466469c3a6dfb5a5a95a93bea0439f25088a88a9420eec32769121d80a79cef3c173e8b68dcb322196e4182af85b4e922428c774890a4ed05085e86a3f19ab641621a16d95d0587a1d9058aa105caeb689e23f2311b9566575b41dd28d274342f0dfcae82c49c57ce904ed0bc328fd5f3ec1aa7d91f9188dcab32bada0eec7e93a1a8f85e47ba61120fb3a41dd3ecad2265721f079e1d6e43ce86c530588a94520b0d29429381e787518b72b69450ed1f8cd5b06121d3ba0893e6572d434a50a1a15f15f49c2f05784ccaf8fd5b0f3a4e8fc1601ac893e4b503e48a9f6af95a08a9d2178939149f624e8fc168687647ba752be64321da43440d6b0e8cfa0fb6fd874cd5f0d50510d6c521123bd214a4e91dd305271ad114c7a4523030ccb2e888a67d0965d182e194845ac252b5a1d3a410d57dd1455a586c0d5912b68dbc7a7c9b966603 (by decide +kernel))
          (replay 8 8 13 0x30294828adb83a5136661910cb561995b4c0a271ea9e22a2ea05091276a2a9488a8b6b7274b7e2ea1b97e4745d3454112768448949d23e8af87e56d6fc26ec987cb031ea2a4b214f7cc53c551f50a7caef98a6c984ddd339d038640ed2bcfb1058eb3ec771290c3c16dc8e8886b73198af8bac5218782db9183057cf982c26eafbe6d5c666aab61b921a30e6aabee9d4a34e3068987d87d9de9385b5b961c61c4cdbf05d56d56c69d870d387cd50d5abe75c36105c3261db908900a140d5f6ad4f5b4f9666030948a207e56d85da71b96dc21944df579c4661df44de78647d46e5f986e9d08a8d5875184485e731d376fc372c087e5cf21d18134f019f96ad6d1f56b415b8651eada219484896654f66cad (by decide +kernel))))
      (branch 233
        (branch 155
          (replay 6 7 9 0x3f23a2664a110c95a11511521da52db0e83a28ab4a29eb6942d583a5a58a43325ad6d18753445451461d5b1ad08a9d2b6a4e28a56d9b2b46b50f0c5b9 (by decide +kernel))
          (branch 137
            (replay 9 8 16 0x16a79d2922a21a302d6894bce34a0f9865810416b6c3273b72cc95a01ab56cad3e4555b419918e3f1b904a4c939c5149d0d23121d0eeb4b18cca4328165986c6e413b3a4e88c0862d2c321876e4ccc3a37e3721a52b5b757c6ac3a2ad8b6ceb0d856d3b8cd4f06b66595c43de70874512b474bba8fc0a0dc8b6862569f21a52da569d2fc8ee1876fc0c92bc372bac360f618cdb39c534c18648d5118b726985287abe36e36c1336b61943c3366955f0d2bba87bf218743c0633269d57c7746dcdb0edf31b7099b6e6d89488cda58650f0cd88ab4aaf83ba869f287bf23bc7e1d11a57e42b4f9b32ad81aac0814a1a448df92906aa1a8a95a18769c3e422ad3b566390598149d6d0d5c3a30f148c18baa29865b956c630d3a2a1dd53443d2713307ca1e439124e869d9b0fcc32dcada1ab5d55b1554f0b50b51dc4331fa050dcadafc88154d21d7744870e8b50c4891870e8c3ad386b65710f79c43a288e9776050dcadafc8ee5686a8cc860d5b14d16e93b72748fa8f85e13b694332d2b023720f9605456b44547c845481abe24e2d663857db71550f09488acfa8785244864828a218ee13b43cc73327c91e8686fd1519b1b96b40ad8fd1f664f95b423d61cccc3a35b149058dbc3edcab701861d2727630e206af8c38372c09a6206a2abe0f957d3b2b469c40d5f1568d1ab1811123088f918929565e7187664290d5b720c3abf15b4a4526660500d26d95a06e41895a449f26aa1efcc661f96941d161da58a43f2f39876e55b77cfb0c9a9e53466d6d061cf97e4605d10d553430f0186390d9aa8a812939e1d6e4e9435a51a511eaea86861e1d0c386ae1d18e3f53d6d1b901b9154d5324893a491664a1 (by decide +kernel))
            (replay 7 8 12 0x454e728445466c45599284e9015cb513b1f5b901811826489093b2d4533e6572b44cccd81b6a7b0ecc9428f90c8c3b3243e1875660b6e4fb0b702dc91434b50c39ce19960d1f14f40c7d1872060c3a4eaf89da9e3b8e90939f20d36e58347cad1750fcb0e3f2ccc3a0435d161da58a42db0586661f60c29e7e45114f115864fcadabab727d89d87c82428f9156add161ccc8306a7aea53466c5d5995b5b92855b (by decide +kernel))))
        (replay 7 9 9 0x69d8719964c433229030a36e58110318728c3bac0b5a1873f228b32568c0a410d69da3727495a28a9041876e4a12b60b0cc91511508a9d26d9da8986e58740e1924410cb72cc91ea410569de372454918655f82c2eadc8dcc6237216a2b4cc92cb7205c8a20b79c219224e9664a166d39 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group13 : Impossible (0x1000000000040000000000000004000000000000000100000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c7f6793ccf07b9e4f3bc1e6783dcf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 97
  (branch 191
    (branch 239
      (branch 29
        (replay 8 8 13 0x29e07b3b53b3021912b5390b6837e7db5674a529384dc4e42846e4ef5b4634a43265a8c98611dd0df8d27c9f65684a4fb1f410e7c98a0fb31cc3831d3b30627211e6492918cf909c86fde74ec0fb31cc396a159f2dc8c0803d8ae314e4f95ac893b50f0af92756c44c5154d089b32534e915b0b6abe11343ced354f95ac37289839cb50e751486c0c931c77abe4498343ced53d031f91f561c36ead856db734e1f0db8f956ce9c162335b48c43f3189dad29028a2bf2a684e5b728c3723263bd0f6dc1d20dca9aaf9426aa4f21b561932316ac20b534768a614d644913552902846acef5b406b66ca119b3eddd18cf960515 (by decide +kernel))
        (branch 62
          (replay 8 7 13 0x45431ced4a415f2b46902be5087a81b7274843453415f6950f10c6953c4a4c8a76f9844cc1113050c166a816b6ddb953c27d131a4e91148b5c62af8b5c560fb3a456d3b09cab676b7e94bba056ddd4555f01f6adbbad586ad5f534d6a9e114ba2d2b261d27e40c429a5683b45317540a7dd3a50a52c881d2455275ac21a1da89ab61f30f995f0bb7e7d51557d871990a10a7942ee9ce0afa2a8985084556b187695dd39d031dc890ed0819f610353c899da7487d85300bcfb18c81418157ca1534868ed14cd507cce73b4754a41d2948514e91b918105342f18c39c29224613eced32455 (by decide +kernel))
          (replay 9 8 14 0x2776fd7543c3729ba2a15b03b47b6fd3b79c3b5874e412913928aada2610f080d0f6e4c76fd3b09ca263bbce11353c1ab44d4f4541d37741033b5b96ad1356d8722425235a53410f0dca1e6391276b7e9d88184e4dfa7689ab6f383269da1e22a22a73ba69b8aa1d20ae1688a87698a1394ec45411321c434e54f56c6905b4e915f6ac3e5810245b93a42f45444c3ba5094d14d82db90ad1395ac6956c0ee3d81dc4336c05a348a6628c205a1032d4690771870c401dc693bc21c3bc9d15c0b34c61c44c9d11534c1f18407689d18cd309d0b534c1f0b416e348620a8a60a61f24e85088a8819423b8570b40c68982b40b07761cef20511534c40c1de3d85e0c4ed2dc0bc0c410f36c630bc2d054690fb056c40d87074ed2d41e49d93a04ed1a438adb5a15a3b808718c2f0b405a568ee9383e5f9043e0382db915b6658736c21a206778ee0648ee1682a298c221912047912768898b503b8d2218a60e90910f28991e20b0ada2b2b83a30220b81418d2757c95d05894c0aba8a60f229a093a76afc2e37e49d152267728c18128c2f03242f2dc139276d594634840d1507651049c6145403a43886081b6e8aab629c867d80e9184d345440c2767683bc8714c432241d20913bc749a63f27db721f912753da51270fb4ec4ed0d12715f53d0379e4556c7b154d5 (by decide +kernel))))
      (replay 9 9 15 0x1ab3ec3ce12964cdb6add1114a763260b5c3b1584a62b8a5e714d0ef225bf6ad910b5ba601f687bce0fabceaf95aeeaeac9876840d6b07cdd387c49d5b454db0a2b7e0b598e535d36e4e969457c8750d0f904edd36fda50dcabf0ea9ac8b6e14f4a464c2729dad68f834a34a1dbce9c94501d18155f79d391915142956c47c1d2a28326e9a7244c0a4521bf95c53629645f33edad10f1ab1b915b53cb5bcedb885ddd16b276c082b6b58fc9f60fb354fc8c27c81f6938630f90939f240c2f23d1f16d454e96e5d3087b5a61c7747ce575ac6adf973d99094bba1933ce455ab744534060cfe76ba2094abec987cbce0948d617914c0a29a3bc4a46b2b5bf285ab6442b62b6afba601f287bce118c0a7455f2b5dd5d59301bf7e5ab8c43a81f25686fdf91f361ca16ac3d3b43a43f2508dc9d12b4d50ed0509da8a87756b076ad68c437e6a946dc9d23e852d28629b91b91a5434094ba6e8b023730ea9a6ab22db8326356d2a72dc88f8a2adac0b5a432486b5822b8665182d9b02436ad6b79e516dc4a2db90e95b0b5b5af381156e55b5adb79fdd30d5bba06ae51324ed1ab3a61973d99a94129145456317742be45439c8a942d5ba2252076c3af382772ba26dfb56c88745cf1031876950d2dadb86fdb90769033a59106941b928dab30644bce9c8c8a8aad82b485c34b0b9aadc8c0b22df8dc8314610c095a31c32b59f2d6889893ad616b82d9b087d6d09d9f20cdc327cb72d6ad6086942ad8eea2aa7ba621d7740f3abe7c9f58adad1dd7e5cf66603 (by decide +kernel)))
    (branch 200
      (branch 135
        (replay 8 8 13 0x3a64ecf90db847ced305391150ea15a1992748a9422a9f321876876ab31487781468a828e2b3bcc15641395b411f23cef3b4c13540f416d79d9b2d43365a8154af454ad03b0c387a5a8dc8359395b51f01daac8ae1e82d70295a2aa2a508604ef15f0b58aa15f79c2b5212d54f0d69f61f6eeb0676877d4d02bddf53429ab58302efa9a7da26af86a8d59421b949cef0dc9b76054d53d1514d0533146e4d693ba943565365709c9f70da9e22a0af534ed02d4ed604550a10a11ac18b02a72b6bbe8f8627c91226e1b96dd5f01dadcb6eafb7e26e0fb6ac9bbbeb58b6873d81244d2869437f33b5a9b8e79a56de190dfb6e114c16d597577db986c28c6dc82c5ac3ec3ecb52d6768a70da9e2d6e98b687903023bd6d82d4f226030d2831418eafb5b0c96ac08695815346b439c5ac3ac3bb33b2657b028f8b58769d620b6ac5ae053e54f4e5df79d29 (by decide +kernel))
        (replay 9 9 14 0x739120ada9a8a8f21127685351507a0a9f208aada10cb5674d5f874e908161d1216b440b0e890b5a30c360b6ab6ba98317529e2ea3728ac0ac98a694809d61ca31153ec7908a88a98728d6d08a98e4854d284f935415e37e7d8508d5aeaf98c382426988a9f676b7e20643edf8ccb0eef9aa748c08dc9427ccc18ba94f17522b02b26948fa090ab62dadfb6e2062da32651b6e14d16a8a86fc8f514e744c3028a8b6827663b5614531d5b3a5b753c023c610af355456e4e917501ec6114caf175275294dc4340ea509f621a14228a0e9f72b8c98908c98ccb021ec565b828a7dbbe24277a261b93a4326dcb7e1d216d6e5bf47c5b4514e953db703a9f615b6dc284c745481a6e4f83726fd5f0dbb729b8774bab730da2a1149f58fcac9d2a2922cd856cc9ad630637243575064d5f7cc87d216fdb70dcba63ba25982cf977c1f620b5b5d347c60c462b6837302c3a8fabeadb6ec38904dfa3e20b1b79056d1130ed515ad3a416b3a5291f31ad87e196941d2b686b5b78646dd028f985ab5ab69f212bc32ee83a56b6b5b94861b0775b90b5b723155b57c1f681875077cfb0dcadaa7b5616d57c7454f6dcc549c0ba95a6a87549d1306e55f5b4151912ee9f6356b6a9e1d157c206948dfb72b6b6e10babeb582d5930d59820c207cc0ae8abe5a91eb6b5a35a4523ac35ac09f2af8ee8e98b59d37cc0a10f4f982d6d6e6a516d37218ab58508769f62060c98c0a9e769f644a521da0f21ce1421e912b69f2afbbe8fbce1836dc44c1f2b691f8818e705a9127dbba76a3e1da2260f95b43e432648bba76a3e7488a485b966539 (by decide +kernel)))
      (branch 233
        (branch 20
          (replay 9 7 14 0xcca2a748818cca2a7d8184b513b1f44ec4ec49d6b13b1875ac1777c4ec73c1f2dc8224f9744c9332ef8a65686a83728a8c2748244690dcabe4630d8aa0dc9d28a8c2569f633610f915865b9664a147c181284f912195a35515040cad454e9057cad6b41aa2b4f90c116d0d52b4749f24793e1f23a443c1d4771f61e8fc8c0b32ee83a82b46ab7287a4e18a3e9b8a681ad2d4f9604a4477e316e61b0868c195a40cf91d43541f6af8d2ad6074a8ac9c0a37286c9bbbea68664b50a127424e50a1a3ce1bf36d810c39126a95a0ad6b42ea30eccbba1b982dad95c13b288b5cd60613ce93ba2b6c060649424e88c4690c709b96a6db02cd809f36d275b460c28410c4495afc8d26abbe7ca3e16d8c415ac0b4a1b97759945513019b6643e475875dd057da5775156ac1d1775a58a479c1f98c63f86c9648a54d882e29253488e8d4b1f87c91517529b19ca2ef8c998705b5393544a42da9ca2a749f60cc9d63481a4d695a53460caf82eac9b6edf8a6b0f2b83a43e3ba21f8763f82d6d3e48f6e55b (by decide +kernel))
          (replay 8 9 16 0x4ec86b570e836ee8b4b148938cc861e0b875751b7406d68fca9adc864d0dbba1dd57cdfb6e372cc8372af830e6ddb957ce9775752843330e8d6c52416193815751b766482d4d0db6b5b90c9bba3730d822aeeabe6fdb71b96641b721b6955f7757528417043db945461d1f1a51296b440c69515074a8a34a24243293b263ea3e178774775155160308ab020e95346e515515df57c87439cf90ee8879f2afa3e9d840c40d1f774a681b74530eb26ee8454454611a522581535df8cc06962b775ab8743a2d2c5220b8ac66432705c3aba8a2b5a535b956c4ec199325a508f95f0cda9e34ab60cc9aa8ab020dbb266955f5d4ad77440a34b19bbea6942898b588ab021921d2dc9d15d43a40c50c4b50dcb324e9f2d684546fd276942053e5156054d4dc43222a87ad62d60c51dd6056b77d9b1028e7a6ec081e41e4ad1f67c856de7745936b46ac5adf507388ab02b5b721b95d416b6e65147d3b6656d (by decide +kernel)))
        (replay 7 8 10 0x456c187c844ced43cdb8272f3c5705ad60c09f21d13e48961c6041133b50f61ca308c6194e44dc356f988a8a689a8a10cb568a83e5e706b0f91de750f425276825276c361e9b6c0ad6cd82264dd1f16b26ea7b020b5b6ecd8406629f29b9d164dad02b630e2b6db9930cb3610e99205159340ce973e1957c43db924599 (by decide +kernel)))))
  (branch 223
    (replay 8 8 14 0x51701b02c28c28694ed4ed4d08a5f32d42840ef9f2d3abe5abce087b26ba9911751751210648c99db02b4e16866c66df38669d8c51f017f44de78ad9308fddf4a417566e19066ced4a6298c6036058502176dd817e5151810f91f6ba85d411580cbfb3669a3e5086053b1ab5fc69d91175076a761f228cbf96b44cd32848943c56c2244368aa26db81df44db769d6b514406d387ca8a23169d1514522b4e84862d71f9da878f38b5b5643e69c321a702b643c8701a3f4e6297cc0f96046061f865f99f48f6e56d023c610f46948902d4f90d5090c0b159da448448449aa02b4e94e52903ece94a4890562964444c11f514246033b41d0ee23134c075a8aaf91e1213b44e9f68989ca3107c93a9383e4b523107cc06ad815e308f6299da1ea3e568a291f9d22727c87d8308a29d2302bfa4e1292b53944c3ec306efa3e2da069c06b68a284e91f6443d8aced43c896e5ad (by decide +kernel))
    (replay 9 10 17 0x356dbc7e0c09455b6038c460df579c10e5085d55f5fc2dabfc630c866e192195340f960e4119b4661d2fc8afaff0cadac38d686ddad2246b416d7e599044d5f61d9b56c1154dd6d1ad13704e5038a55b0f92b60aa13b42f158fccfe43b0a73ada1eb570cad6243049d6ba763177c29ebf8f914f1ad13b2d51334e051199277cc19b1758c53b90ddf0f9cb21f3131a7314b6f1586dd0eb4f21825301bbe1df2d57f8c60564c90c19b6adb98cc90c066db99661da763115f29edbc0621d34adb88c45ad1992cc62dbbbedc83b57f057c8756ba749fe3d8c5df6adf302ea94cb20bfa2b645b76e41da9c8c2890db918566cd34841b94e4644b68c38509aa21f184fb1f269a42dbbe6175875df8a63f137021f57cd348418718521a25b77cc43adb90e8d69928f8c8b56ef8bf9ad0c2a1f6ddf36e6318155b21d025321b5635a09db6ebac3adcc5215b2b22b669c563360dca72cdab721cb31f80c76dd756e421ecd82b6c2b3619156cc744d6d15b089ab6cd8bf86e490ab6cd8568869aaafa7669c6234e3becd847d5f3360ba96d56d9b77dab61c2b6ba86e55b2522b64a62b1ec2426ae050c613956c272ad8c694abe16d26e2fe76b561931755fd21034b0e9f6bfa72ada76a7bcee881a55ae1940a102b4ec3a3ead860d81145183605910cdb062429da9e30209ba8a34ab6b5b5a15b12cb2262a7635a29e5acd6a5216b14f79d9169dd16adcf (by decide +kernel))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group14 : Impossible (0x1000000000000000000000000004000000000000000100000400000000000000000000000000000000000001, 0x799e0f33c5e6783ccf0799e1f33c7f6793ccf07b9e4f3bc1e6783dcf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 191
  (replay 8 10 12 0x466fa91553c7d45110eb56d28d2a1d8c4372c08d6b2608ac06dcb5635636edc81213b5036ac4a2dbb733b90190d086a523bedcab68ab4a40a4a240c6e5596ac12cb4ab5b6ef985a88155f14f40db716d6b45b4d68c38c140c22998dad2d6030ad93364c372b6b36c2bcf1fba2127044c0a7da761124cc5b4d68b5a52e8b563a2074b23149816b66773c244a68d28749b9645ad02b6290c107cc525693ad68e8901b72b6a3e0c29aa276d2a9a114cfa36efab72b6860d911816e5ad225bf (by decide +kernel))
  (branch 135
    (replay 8 10 13 0x3ad813ce1b78a518b4e1f21ab82d151f530ebab361833e40916064522460464d272b5ad10cb72cc82b8771cf14c64c5146fe3d5341a65786b5cf31c73cc514c8905186ab6eb68c198a9b8c08605cf314306e78605cf082db96dca12256d26f01815a908ba8b6b722b4a14a40b53e5991995ac8ad8304854f28c60c252939421f2105b027cb721754ec8f44cad5b42d6f983e5ad8648643067687b15840d9349d4d225df64479c6e5f30e8c0a29a7d91230613a448a286045162964e191148ee60ada37260c81430edfb3637e5ae195b43d0c19f206d95a1f26ab7e0613ec23118515355b75b52719b1b92523728f8c3a1766dbf43603028adcb56b58089645ad6fd932292038ac2036e5836ac372c198a32614580e2b085db97cd6b19321a372b6902b4ed5912db842e44a661a779c3d074633865752174359b77d85 (by decide +kernel))
    (branch 205
      (replay 8 8 14 0x1f390482cf9454432fa882da72b2c3aea205605ad087c511158fdb966416d5d4890cc840ad3b7ebaadaad81a67487d84cd831156ac7b69c8919956d4f06fd6d5d412164d5b315370ba8f9b7edc8dc9188815d115b05b57556db91e4ad3ec12cba2c9a6f0cc362521ab604815bf48603076912102b4ed69029996dc3e47495e1e83a4739121aa16adc942069b6e1e8484e918456c5a8ae628142b697545453429e578ba96e76a660ec322d639c1121e51321c1b95d5290d5081b6e478535814627d9122a86655b53c1752bd5b4dcad77c9f6442338addf0dc94d1d116b142ada3177e331df0d5bbe86914ab70bbe60e7d1e435f3114873da54862b1d1372372d5be61d11bf6e5f38cd5b07450d8cc744664e8c66f9bbf0287456d1b70896049f0b6a1d47c605290f46e4cc86656d61d5b10eb726651580d85 (by decide +kernel))
      (replay 9 9 13 0x15b0c38c1a8b0e8c0a52d388643b44e9f54331fb72cc8f9843b01c7e3a314b262da3be15e50be7198b59d1090ad620336d9318489099b26077ced7cd5b5ac14d3ec8944d4f04ea260f93ac2da1f6a7860ab644a261b92450d4cc13a0c53a4d33ec1872748944d2181410cc3b188b58b6b7f14b721b95b5d14a5851b90515b93255f19923e1b9454628769b86984dd271b93a4c93ac09db728fc8a30e0c9c32af9128985d46fc28b20b4ec3b726655b0a2b7e14561cd6a6e939aa2da1ce1f2639120e8912768af8baab67390e0d33a420b46302b721bf462dc9d27d853c7b1a65d430e745b956ced2bc0d5c323c9f61156e43727db06289d60c39bf0f2309d20aa0c395e7686fd754a46128477c4dd8711528aad98a18e0a1454f9001d6e4fb31d453a48935591024eadc7ef3837319bce466efb567d414d3ce206149f64488a5bf08a5bf64ce7c0a3a22be29a815bf6e63356c6e4466dcc621bf462c9c2e3a237e74633815df7cc0c385156d6fdb96ac372a2b06d38868515b910cb22b690d6ac53c28adfa77159148515ad6e55b64e03614ad (by decide +kernel)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group15 : Impossible (0x1000000000000000000000000004000000000104000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5f6793ccf0799f4f33c1e6783dcf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 148
  (branch 48
    (branch 116
      (replay 9 9 14 0x1dd063ae6dc90e5a80dfad6b690e5a8ae005ad6d66c7b21db951cb527c4521bf49c19b51c7b79db9045332b72a3c625a9222595140cda4eb68f60c73ec7d4840495a105c7e53c0fa908dba4e15a2246954d57ced0d696a3266fd6b40c82c18e9ccae37e1b7244890d2b7e73c3a06391f0b551539696313ec093a8e6fd6b40c3ceba82fe9388191ebab5666429a9cb4a7d9430c82d421ab9c36d2c520ad0ad8a5131030fb66c076ab693a061f6cdc82a287d84625b9f616b40c57c8648831c5ad0349c1f61547944c894e453416a89c168c45ac2b55f0a7a72738fa9080f449d7f47c5140f50315c1a61e834c3d2bc3267696a24ebf9220df96a47831d1f206a6a7224207daeaa681f6ba94229a5b9129c8769227790edc9aa175040db9874a104856b40c23c3b922579aa13e5680e721947d39284873742442726987706fc910ba9220913ecc751ced2d42765786981df56d1353c485bf2bc6b2b5b9036c47c9c9a693847c6e4d35b41b93b4910db4e42b6b6849d6d47d473ec872d412736d3306ad6d0afadab5a3e1752d40ba91ea39dab59a61753b45d457d1f5acd540c244372b6a720ac08612243b361b94e41031dda7056abe3bd2766cdb34cfb2bca11ec45 (by decide +kernel))
      (replay 9 9 17 0x3ecaf0cd94728411351caf244d31471f66383ecaf051c7b28411351caf244d30fb147244c727412182c89039c89454244d30739227dbba077e5982c56c7e21e48857d2777415b10f775273ecd3284b75d42bc4b251c228f617508a3db9648806e5a7275d13ed4530607d9212758105682d056c7b5b49d28e28e3bc870db9f6132a1e7db7248a4eba9a650a9a0ad5342054847447450f96412736d1f063a8a34a0a2c0a6d88a16e01ecad8158134c43484fb8654d01ce7dab6df99910c85a83ecb58ac7b0a3851c66c2d2d47b10f1dd28e6391e7d90e6d88a9c9426e823e8185cc5321a21a819b61813325687683026642f2b4ef0eca30699ba21e29e9c9de16b1b61b66e96e56834d2117315b2dc28a14f18d9956cad081a424785f0b847d030ed21a23e819b60879a656821e29e6995a7787651a8e21843cdd01035b42eab6c52e88765686e820616ba215a179df0c8f63c829a87834e5723e8194f3bc7701de93c1a8f87693e0a6a8aad89d1bf47d471bf0fb1149f67d4152dc0ba8f67696a3bc9f01453411551cc70a2ae637e8f9b622a664ef3753921c13a76849d6b0ed43cdd040cef0aa27d5b13a1ba2d705a3e00eca32ddab05a8f629aa293e02afe03c98e7d828a639f6ba808710c10e21ab6639f614d3ed755fd390890206225933b4ef21a09093a5b856ca79de578123d8ad84855b14d5ac36d4f3bc2767d8604fb2245d4276ba9de13b3bc2767793abfab6af87688194f0c73ecef514632b47d2840ee89889b5a53c2849f05aad64550d02d4fb45422a5081426da8b2c8fa10d0c9a26479155d42dc2067d873823cfb66db936c40c40cef285451ec15e14d1458c60d14f1b95d4b505b4b5ae67795e3d9428f828a7d85ac479b608788791e5a96e31a262b603da2687821ebaa2618136d4f72c6339cad028a81827451d4d08f2d60d47d2714d53cfb0b73bca1224ed244d5 (by decide +kernel)))
    (branch 72
      (branch 80
        (branch 87
          (branch 204
            (replay 7 8 12 0x2eafa8a7b6e4563bb0288ad06c7e1a74e45fe053ea7441d2d3ba6eec6645616d5ae0d1392060a7bcf21a8e2fe21ea7b262eaafbbb05b73208467058efb56b5877831cad3ec7487d575102a0b47abaada76c7e18182c77c60479ddf82c8f1e764c51c2d6a78b585ad4f82c8f6e5ab77619 (by decide +kernel))
            (replay 9 8 16 0x8f80569f263be7199f628e2eaa682ea76874ab22eaa6c66df8a38baa9a0ba9da2eaa6c66df91ed585d4f914d0569a6769f60a79aa28aa6b022d6ba80ad19b34c66d329f51ec793b629049cef3541f374cd50638698f67db36c0cb2dfb4e14556c28a2b621eb9c62a682b6699dadf9f62b60fb5154d53db774411581641053e050af9f65a9f222a40ac08f9a9a76c620a6814f56d3979ddd1dd0ed8157f8665920d3060a2ccb068534f92033ea22c3b1f8bf822a6616b5fccdc321e716f3aa8e0450b98a3cea9380a9c821ea3869d758fdbf2571f324e145a8e93b570cbce1db261272053ed7557ddd90428b0281f6ada9a1bf5b4b54e43563260f3ccec9a72f9c3a29a51479c28d79c99b26adbbb02cb21d16fc99413bcca878a7902c7edbae643a2054e4ba89cc2eb9c8746bce0a795f49e030db9db02aff20c63198b58ba8272b5c332ca0525986e3115f2da1da1da3a9f61f615b34ced2de3f0a681b62b864d1f0b50f5d40534db51cb727d453b4890baad628ac18df829a14d79d935ccd514d514514816635d42fe2e6c996b835cb3b44349c869906876b2681a8a74c7e28a28ab68515033a481466c818cdb022193b5935146fc114e94e6590c98e999474421b3185cc5ad6d3b49d6fe8d906311ee292191ab12bcfaf3ad64322ea0e934d735ae330afc5629ae8866c56cdb13ea1e69c328154f07cb021a63361a647ceaba87d847d393a54d10f29a2beba8a68c9aeae88d58efaeae59dab5c7e0699f6f3816b42f21bce0e92b48f4e4e8cb21a76045fd750bf876a381129cbce0629334e42d68faeaf3876c981f549d6b5d55f905dd82db9 (by decide +kernel)))
          (replay 9 8 15 0x16e31421ea698e7d816a28aa69da879b602b4db4e418e9c9153a56d09c98e1f687a9a1e8744fb1472191189b6c98a6abe7c8665813b50f03143154d36d3947ddd031cd51f29c81dabf9f68aab6a780f9c66af9f6c085d54d05d4ed2b22eaa6c66df8a38baa9a47b561f20698a396a6a8bf84e91256b0217f11240a8f9ab189f608a5471dd53cd5145535810c0ad6ba857cd52ea04cb218f276c520e9b26326af9aa05fdd3274fb66e59605bf69c3b418aa282da6d9f233618a29e69b2676b02a685145fe311450adc1a1e731d6d8c5bf3ec3cec08c0a9aa79aadbba216e09f3b4b51f24541733563317315f0ba9da7dc665a834cfb2250f0c50fb18a5b8a78f9b4e432356b5bbe6991e1a796423c4dd0fa3437e7d847eadc0a1bf996318cc34ee88905a75ae0b1ac416db86fdb70ec36f05c32e586dd3902d4ed5142d5399d440b2c869c5ae758fe0b0a457ca78b5b4e2723b43b431d4d3a5bf01daa2c7f3abbe41653c1dadb8e9b36d3cae1da8e168224d50d508f9a70293a029ee5cb2327189f6a68c98c9a0674a8a16e07b2d49f014cc51ec21a5a9f205a8a28aa6d9aa749a69c8ee8a3b7e1bf18e31069855224e9027d5b31c16ac99b67c83ec5311f11f5145cc7763364ced43c3b40a3c86b5856dbf8163f1ec4161f58ac458fe41102840adbcc714d1b18a1ababce22a16a9c90e89bbce266099bcf02818e86c525bab6dfaeabfb721f50a79aadb92c8eec0a10ec568363f1390d3814fa9d124374ddd8cdb99043b4bf9ab1b91b73ec6e46ac57db73ec8f410f5d4c55b4ed8fc77c79d9301f6749935adb96addd8ce1966527 (by decide +kernel)))
        (replay 9 8 15 0x69d4535a0dbba33282bf0c8df8dbb4ea2ba21cb6641b78fe0b4ef2cc3b46c1a0dbbce2573a6baad70687681db46a4e1daa295b0286fe0d3061bf4fe1755acdbccb0686fd751f543441a7d8455361d8fc2ea1f35d66583496479d31931c0a3e608ab9cb346c3b188d385d5ab5345fcad1992eb0c85d429a43a733aa8e4fe0bf9bf49d5b1bf102bceb9a6746843437eb5c32f382ea76c322725ba8f3ab2615b0f9a263ed275d55f776330c50c55342d44f85508a74815a93856a8a76815f40ce964c10d8fd934e4834874b75d4b50f629028adbabf1592cba201a6dba72a6c3aa783270ea7221d49c2bf0ca6777c6ac74d9369d755ac51b0e9158ba927086b2633644a72f382febabce76c0a3a257c1135d59b010f49d7579d5f21b8fda764d6b7760b6e41ec1aae98455593bd0d1bf06b14c4cc10357cfb2242663d82a8ee1a71dc53008769d273ec7b1392bcb51acdb17f0af8cd9ce31834c1a62d657c627d8f61e9127681a62aa2601ce768afa8a898867d8698aa449aa5684f8a681188a6b98f6229f60ef1d63b82723ba898f622a06b5a1a29a0f45b4a6a4e2d4534336f382e6cdbceeeb721df9941939957577466d6d8c60501e50f51c2b4b55aced31581 (by decide +kernel)))
      (branch 80
        (replay 9 9 18 0x2beee96a1686d84e96ab68df836cb55cc5350f1331d209d1ecad0d329a1f656b02359da1aa1141211ac2d0434b514c10d147484b51333147b008ad1f51cb536d270869212d440cc539c7b86c6b115390d38c740c40c07da066d96a7c8f61030b6ab6768d63195a3c89c85693e13a20b4849f14c27429e9c8ae1392b49f2d436c13b0696a1393744e48696a2b82a16a6a84f88a2a83ec08a699da014582c2d9660d3b4b75d41274cd0d0ef06e89d5813e5272747902eab99da69851499a4e374fb05b5275d423e6e8699dac09f290a9a1ce069c8f34ca6890b32b69f22b669ccc9ba9c8ea14d57c47c34d4f5b41b93a5470e909f14c568d6768114570c505142f0b4dd4e42d428a099b56a796a7d91221e1813ecb51031033548904e96e3bced10cad1e408787aaf9f60d35b40c73ecdd47d5b0fb0b6b729c83a4db15b374b72d41122b6168879a67c8a685709d07937443c31828d39224b70630938086af98ea29128795b029f615a18c05343d390ee9f61f68195a4496a6a82bd4d12143c08f2e66389d9463bcf92b43185a85a8523588a2a823edfb4e1cf53d990b687da1e56a9a0b75d431437e0fb79e3109d6e50f34d4d3b4093c0a6952153456cd39994e4dd1d48702bd391d40d3a723a8c61de03edbf4e47513c7b28c09d0f54709d1ba3a8b536c1e457890851a723024e413939cfb3a445374c70a68a6a1e4e84e84e95e7682b82bd030e73bc16b40c4351c9f0143ec0f26380fb5ad0349c3ed455d4894e404318c3328a848657086154ef2755b031d5b09cab6b5a060e92da9d81b980e0b4ed5f0879f613b40ce918c55224ad3547d (by decide +kernel))
        (replay 9 10 13 0x16b0cada27282c07d8b72b47b2bcb50542b40a396a6e95a3321752d47b0545360406fc5696ec0c322720b7865bf21cb50f405349d1ec2d0a693a4380fa3d85a27828aa386b21c3e8ae18e13a3e95a1e9da039e0d06fc8f2b70c9f29c96a23136c21caf0302afc1a2783026d9f23b8291ec23107c3e4b507d95e1ab07c3e4b50b4770fb2318355b374552b47502d4552b42b45d437ea6b020eeb0318a2ae8cb215b0efb02dfa723024e83a86dd7321c4e4313141b64780752bc8f36c6b0b6a9a056d392d4db90c2da5a8354b53ea2791e0baa338ac2bc06b2d45556e439660b0b4ad8640fa3582281146b02d0fa1796a9c810e2186dcfb085dbf2bced1ac2d2b4e91b70f3a9a1bf81479c79db7535a7076902c2e86e3166d8101ab2bc7b36cad0ad02f374750c51d24e431034abfb7e07c96a9cc8718829ee583e5cb0ed39e439660b0b406240c034d132bcad0b4ed66c272188776030d5c1b028f384e4317cca2e05966338c5818645340568ea6985a768769f56b62922479 (by decide +kernel)))))
  (branch 124
    (branch 68
      (branch 72
        (replay 9 8 13 0x1b70b5205155391b71dd36ee8b3202b42d0aed38f2018e535132b5a71e55b0ad14c16d5d4e8a2a768ba82269384ca56b4e9c815a9ca9eccbba2eae890e089b26ba93a5ab720b996b51c8f0535134cc2e60db6de8b47ced0cc91e29a1d1535130b9c6661c1398342d14d1f066db72b2e89da6395e34e0d30ed2be7785a14f1ec21c21d033ec8f8aa6a96a6e851cb509980b4793b451d9931d0f021c3d31d15057cb52dc3b8455dd0999ba3198e37e51ccc8a68999ba05b899b36b9c0aafc664ea2629e1030d521ddd2662663196a22a10e5a8d601f66395e3d87a7691e56b0222a0871068b9a9a438866ea3e22a14f1de63a3ec383180f4dd4e48aab604e5270b4dd09ca3e878604fb0c71d57314c1a61e829a2b8d32dc9d0c086205a569aa7682dcc705d50f0b423e878aa0d30d35d42d063155273542721f68786ea3eee849dab0ed6e423e1a693bba2a872d810ad6e41a6ee8aad39aa0b723c374c710c863a3e23e6abba1a70dc85a47a7257a1ecc876843d750631a62a9aae890e0cc9da5b80d349d750b410f34c8711f18c553549d2d4a1 (by decide +kernel))
        (replay 9 9 15 0x33223347c2ea0e5a9ed5b330cc16b68694454b711f013c2d1e416d6dd9b21ced535d11d11ab5b414f774ad1dd14f21c3d2dc6dca3a72ccb020af85a2be359ba03755f2d42f1ec36c242278db4e47505ad991aca680db2b58111f2dacc87a3d93a0dd069a9a8780d65b9ba4f8ae15a29aac8ea0551d437e8f85655b3ec1463a82e3581e87382f1150f4755cc5320d11f1ac0fb36cad1d4b531c3540ae28e2aa1e06dd759660b74456c1f687c06d385a11fa8ec08e911f1b7069c6e55f77c3a45382c7753d6d05a87a76b3213911556d590dd19922a1ab82d0f3ec2bec3a3ec0afe18a01816642d3ecad69c21e56a9a4e8cc864cfb01f677a728fab6139047e419645b5e78141a6ad89c97f1b98154f03a4ad6e5bf775a72d42d31c23e0ed2744304e42f2d4570b447c2724555b09c8f20dd4e51f6fcfb0b702be8a8c65698e27256c18cd32d54f154d549c47c1ba5bc0a0dd05d453ddd2dd0f2d42d0f42dadc8ea034f028998d6cc8aa16843cad5349d0a6ab211e2987d96a0a6ba29085693a15b69c3a306847ef9c1aefa9a778374749f60aa15a4e9b6298b68b6b3213947c51c90b3274874834cfb374b72d42d31caf21ca1 (by decide +kernel)))
      (replay 7 9 13 0x1e42721a618942031a3e5085a142745e70a68cc89ca4eb69423a90e13a047aea6095a4ca0c98dbb4ea7adacc8a6afe11529a13a15accada29a819f6205664a69de939422a86a82d40cc851b725791e1428fa4eba85a839c1b947d0d2840c16e4af1b928e5350d0e70639aa7da3e47a4eba8f67692208a9da6a90d03f236e3f24789054769db90b5753b4911e4e9 (by decide +kernel)))
    (replay 9 10 15 0xbac0aaf829a86845434c55224534534b73140fa28a0eecea3e96e7d915224a10c504ec8f1bf3bc2d6f385eb690e1a60d353d130a298e3151f534613a4534cd8ea9c84540faa2c529c8776190a10534b75d42be0fb19b26df93e0c73ec1a689a8e1751845347d2dcad5141132b59b08195ad6a1d2433323be7788a8a69a629abf95a05154d864c522a229865189de9c8fa6a9d290b720b598a2bc8a54d4342d46fe19115021cb777c5351f04509f1ac0628c289b270cabea281426d8698d6093bce5a8c243afe488628a1115063a9a45429a3e98a3085e0b51f43ecdf83154d4e46b4df8455bf4e4ef1849f14518a3264e4374818699ad1ba0dd3153944de70ed272076a3e1ad3b5bf5141ba62a72f3a4e438d6862a72a69226a9d20b6b726a818ac997f08f83760d0b52743d450cca4e57c6643566e9428794d0a68a6afe11f5cc744ef08fae627629abf9de219ba508620f20dd03aa4e87a8aa685a449da093b3222628a3d88a3321f57f244e930559 (by decide +kernel))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group16 : Impossible (0x1000000000000000000000000004000000000108020000000400000000000000000000000000000000004001, 0x799e0f33c1e6783ccf0799e1f33c5f6793ccf4799f4f33c1e6783dcf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 9 16 0x219076ba291429a76c331f823eeec3a22a50ca2dca720ea0790d52856d21cf9087a8a036d451a68681ada715a2da8696a0878fad2a0660860828424410c315154d00793ed458754d8c5b9315398a40611f30c8434242bf84ec1f51f31c90a72309aa3ba1f69d8a284fa766d82b4c70b536c37e568dfa426a8c20b54e457145b94542b2a282bc7b013b8654d0569a690b72139535591847d022a722dc22a29a43a720ad44cb718491354c501a7964af8c414287e190f995e4526ac623eb721aa7c834c05d63134cd56e47b1f456411521cdb69c9f0462d3b5aa28a6847a3e29a05139d5b0bcf92457f028be60ba95e28a2602b6569ad44d456e47d0cc8ba8ba8869428f8761750af19923c5156c2f244f951c1bf566191598a477c34c8a66712151b32c0616d21adfd3a28b2316fe41015e699863087da8a1451f5478661b0d3a197cc2767cc516316ddbf815b94e4ed3a429a7686a82fe5a9ba768621aa053559184d52846e406d8ae62a3e0c70f4b543c15c18a0676a721bf18469c2887a1155349110d94d1f469411f3bd15515591150fb09dafe8a810c9108188629a1275d42d41510c2f1f487034db71f559184d5022a6ac56dc8af06d840ced2b4d50ccb26ee95921c08aa763e9aa10592216e1270bd7515b2eadf8fa6a90e56461145393a408a4872d40efcb2eeb4e096581775a721cdd4e4514840750c46319910f5b41aa9389c86a85eac82741ddf5049c2b05431564af0d50d55b40ea1884e9f50f55921ca115c34c4e8dc88a87dbba07d87a3da0676802f905d14e4b531c6648c45aada908455b903bdb723c028118c372091edba067684ea8fc8213920505b51f25187db9905d10154f2b25a8cc9188b55b52121c564272638db9b6d38dcb060454c739c2b48193a319da1ad8341a764cad20b5b5b92d416a36cdd06d95a13a81869cdd0d53acb523c1d129a4160db23c82c7718c3b53cad3ed81244513e489 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group17 : Impossible (0x1000000000000000000000000004000080000100020000000400000000000000000000000000000000004001, 0x799e0f33c1e6783ccf0799e1f33c5f6793ccfc799f4f33c1e6783dcf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 191
  (replay 9 8 16 0x818c33547c8608609221221f26098609d9da608fa778154f90ed8a45d417517510c91534ed02ea768c6489aa9494208691f1ec519a6145244791122b237227c10310318cc34a49100ec1e986488125086e4ed1447d14509b84a46144c514345643ea272ada521a54a619514ed2d45142442260d094a72056caf4a539694a15341862442444ed7531c0535131ed032dc1425aa3e57a520891541752245518cf93b4285f9015e949d31db02a7209096e7693b5d5b9354e90f995e0ad887c3e2a8948d6ab23a9de61828539056475285293ec1441450c364cd5285291841229c81822aa72039d4d6ddd10c714f34c3561977cf92247446140c2840308ee6a8a29120516942f4e4272a69ad244553a48747c9dd04487455f1f969c63181a2455094a8a1069b6a290e1f2252e88aa28b4a079d9b865dd1393f21f31298a539145a577c4a4acb5a5a9ba2521293a545028a8198e7690c9aa181864604293e4252a29d2a6840c1f33ec9131c6e83e6eea2a091276dcab61e744c83659020689c1a7dc32a69aa94843d7510f3025a90e836ebac3f1f84884891230441b0c879d756e54d8cc553e451428a8198e37428a48a193543ba8a90c850852a69f31e93a12153c4a54530612153c10c9aa81a52a29838fc5148150c87ce058fc516410864e977c45321be72ca9b198748a798104861d5d5b90a78e95d4b53e40911d289aea046706ab676a060e98a5ad51529a2c53c4a5810864d540c4a4e95163d2dc87c432ba82eae8c871485d4d56de3f1ab0a6a52748eec361ce534466f386e434ce756e1f355b78141aaa288cca3b562299949964179c73dcb034db9056cd33b60d355b75d60312904ee7751313b03ac3b14c7f3286083063f516595d55b036f02c3b1487cc61a8a07d1d2f9874c0a89cb2a6d3a1b91d153c3b43d14f24472ddd5d43726a8dbbea053ced40dd121b865f3536894e4ad (by decide +kernel))
  (branch 243
    (branch 219
      (replay 8 8 17 0x3b4510452ad95a94843ad5c7ea682b694b4e1454e4d522b41a43a129875ab10eb56f9c7ea6b26818ad8a29d228a2727ca522053f27d84e4d300f715a9f028aa0e92bc3b4c7182a2b56a687cc7cd03514089c5702c329c89c84529cc0a7482516ad035148141138162b865398760d3f2c9887880ced69c10f80ced1441da15a0c30619aa7da3e02b4fb21aadc0a898f64882270e9f62260fb47c7b34cc74e405b95e569da1d27d82b645865210a6c1a0f951d6d43e3f145090a9e0449f663a8a7681f346869c3a7685155b1452650a2ccb4ec3a76b270688782722727cc82d39dab6c62bab7204a5ab40dd121f5d5a5 (by decide +kernel))
      (branch 229
        (replay 7 10 11 0x1830514d347c1de4495ad586943ecc1a9e44c328789ca0d0875a77e5dd21d22923341af9a52128b4f0683abf2ee914894420694c52d3c1a7e4fb90c1d173c112568a2886ced534b764dab0f96961951c2d447ee78484f97e56d1751811814e40a69daa2b56d383ec7c94235686cf990ebba44b2681821a229515395d61d106cb23e70cada5aba227243a7441295141374a4c31f33b51310d89aced2b6198363f535936e59b (by decide +kernel))
        (branch 239
          (replay 9 7 15 0x3027e5dd14536c1ec748f9810380df320586cfb60409f62b8fd28c1a81a29056cb2080d0356d29515b96ad3990c8a480d18894ab64523a6054e437420d40dab3b4145835033ec45706a2907760d6ac4a62940c4827cb729cb02cd8485dd10eb4e118c1ad592898127d0309490d40e29102bbb0ca724a211fc52b6886dab21e0f99443762957d032294ddd166d9303729c9a68783729c87483729cc52948f6d389b9a564c2661ba508cd993128c0715a1b6ac19b57cb73ed130e93e4db1470949a53a6050fcca23026e914ada5a8ee90845220d3b421b90ccda8e7cb72c0821e7cb729cb4e26e2193a53922915b1377460366d9331c2524e4d3043e034e49b89c9453a4864303289f21f2749ba1d22293a410f8a5396e4ed21d2b62524eedcc525a8aaf98087b727cb02087c06dca72d389492190c9d29c8fc825314c7e4ddd166d9331e9d01458748766535714a732187c8e91816e6510372a6adb0f90fa7221e1f37459b64e199d575 (by decide +kernel))
          (replay 9 8 14 0x64ce947c2b50f9141a53e4326d5844d4756c2298ce0547d3990c96447da766d0d089b360fb4e440d2907b0b53742b6c998e89a8e21b3ec0e7c071fc8694ada203225a73bc4c720874931c822670e94de8d8fd9b063b2609caea488285755b5470bab369b81d113905ba730295f21a1b69c2da878b69b94e5936ad1f43427219316aa38fa29a29a9ca9e1a54e5598741393550321d15f2d4fb1392310905393e52969db95b4efa241b9744fb0e8b36e788adab1b91d18a4452d5a73218dc9219f611387410291f21a526e6296ad9b64c8ac8ad5b115b568f8a287c9f6452229815ab2292298151f4e64304a5456ac2bed5a9e1b98a48a48a6056ac05bb2715cee85c39ea688ad21ab663a9f0ca7245614543473cfb90c8ad2189d16d252114a72e8856c76a26c9c2e44a9e3ba34aad85143022bf3b9da30214590e3f815932dc2294e5d106da26c9c2ed5a3ea38771990f9ab03bac99d243e4521f9061986e75 (by decide +kernel)))))
    (branch 269
      (branch 48
        (replay 9 8 16 0x1a77743728aab26a845413a879a6a68432618cda72228694fb2d4dd1150e7b6e1ab224ad5340e798681a9a9c80f64495a0481f489139034cef64c80caf74cdd36c43c43db702abe61f30d336cb53753921cd505785d4d344c21a31837287aea69942a6844814540d5b36cad4e41f63d9150dcaea18ea2ab60f621a0633b48943c0fb18ca69daa281215a4dc16a31c8906e54518c53c745451ec28aad843ca120628a5d47b274892b4ed1d1434db0ed0619de4490e6a92294816d34d4d07b14d3bcd5066d391141938fc3ecd291f159de1a74e4b5375290814816291ed3908a4b574411e0d32dc226a395e3d95a0dd22985d392d5293b48948464c96448731c3ed386b44b2e5b4f21875b4a1cb4e45148c53974c6e59b64e17044cfb31c044caf2dcfb3b5212650b6b375890696d8c529019330caf51420d5d6198c4ed28466c10ca9a21d5354f44d393f33a9aa3261451450792bd5b484ad6b431c18e949422b5a56dce9 (by decide +kernel))
        (replay 9 8 15 0x34dd164c3e6c9c3e8791e93903e43b35b218d59d328c28a4e5df14551c5348a88a822635a727dc86a79cec9c2e206432a29148252e888a86a721ba0c14e47ce3130c21a6a88666739ea6a061f35147cc8161f834fcb721aa29a7c83a43029495aa6a8ad6b26326101ba2e792ca290f98879a72ca0645611f6acd5120a7314b72c9c7e2b60898ee61c7e1cf146a3a3f0faeadb84554d06e4ed0dbc3e7ca1eba85b87cdb953475132836d93966050224dd0b53b46b0a6e658fc1d15b54fa3451e9d1dc96473c66db723d3191f8285b703aadb44a9e0b683b54f8760514f1dd291ae8d1e6030fab9623139ee5c861469209d32cc7e45251b02ccedbb569c8778516673ec19328498ce93ec1f2cda263361d266db753c147018cd96a0f92d64500d621a0647844c2769091edb9461ab35b0b96b1f83365a9cf6ac2ea908cd9031b728e3f0d59f207c076c5228a2635cc701a9ea3ab625227c1a62187391e1b910d151d41dc99418edca721391ace721c0861036dd31a261f6356358b70dc9da6d91e7cb023f2908a24495ad381d357e179fc77c564e8c523f28a5a7122a2b09b8ef96f149cf07e5cf6ac6390d9306b53390e7f85e631d14ea0e7c06e888a5290dcc329cceb45880d18b9ed38db87450d80c746751d108a59380c8c5b966c11fb6ec9be6d695b0bcb228a47e11f72e436ac814305450285a58a447f2cc0a9cb6e022aef9f6e98534a351df3114c323befc92c8ef92cba25788163d6ac3bf4dbe71fb6e19b24574cad229114c86fccfa3f302c2ec98c9848a7dba610fc322dd0f51df32291f38c44330288a5df114ba2c9a337ce3f6dd7599c7b (by decide +kernel)))
      (replay 8 11 14 0x1ba040e2b23df330d2919305d59344df38ce3f00d540e3f4a41d27ce3f6b59377c3be1b939ec9c66f98486050ed1454853956c01b924605186d59188746318748a456d29834fb8fd93074c66e7be663a3e1b92056b45d4d5b971f845233719be73b86e50d1151292dd131b914544ced6dddf07cddd44c2dc751f30e9074cfb289f648848719be63e70281dd77e438cc374ef92c9148e977e33814fb4e51f03a63b4fb87d1f0fb07c9f6a68c990287cbf2a6a6645240645306c66114c1b1983e49cc0715cceafbbe87b4e21f56c8646e48ce1987d1f15b0b569c74425269866db9744ef0c990f66c3725bba2618514e96b434c13b56d758a4016a89ab714ba23f2eeb4ed58fc86acb556dcf72e0306e6296ac28ad581852923d0d06102d55b184b69de094a8a08a60d534ed0f940db764dab745f38fd47 (by decide +kernel)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group18 : Impossible (0x1000000000000000000000000004000000000100020000000400000000000000000000000000000000004001, 0x799e0f33c1e6783ccf0799e1f33c5fe793ccfc799f4f33c1e6783dcf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 167
  (branch 258
    (replay 8 9 15 0x1df51c1da568358db3143365686659b3150f6ac2b65fddf15f090c3ed5f224dd0c98a28406d395e9cab62fe9bbbecdcb22fe17f79cefa4e1753e466c3cef9a8e89b270eb565a8485474321838f57f00d3534e90e90e90908892dcad31c87355dd1812da1813e5377443ba4ddd119b15f26ee8c333a842e80cc790c80c60cb75fdad6adcf07695a28e3acc507695a29a2eb1898a87851e4314714743dd173c914cd9d2db9188416d3a72121a6569e416644a42653555f6661979c43c7c8cd80faa3bcf3a9dd12104855b6dcb746210f79d7f3bced022493a26304f90406dbab6cda411b71290b72865910f15480c485f38c4ef3b4ad745b9 (by decide +kernel))
    (branch 286
      (replay 8 8 13 0x2334063e641a23321e94914922bfcceef8332d2c661d486cef87e59972c3d133869cb51a772e0d44d5b12917f4dc2befa89c95f40c07c8c681b4e26e94a26e8a4f0b87d527086ced8a46b4f972d83122c0609bb261cf26ec9abe93b360f91ec578948e966c1d10f90f97455f6de0b3bf3b85b440d2764e1772c49c2fe93b96c192188c593089b36d5bbe206db844d9b10fbe63e65fe296b5cf10316d85c40c5189113714d33685d5f285b772d5b86496448217f36c9d54740e1769c2da6abbe1a57cc1f23b54760443650885e193f2d681f62191aa7ca0644b0243a7d4fc840cfb436c0942ccb56e78b684561b1ce21b224b508907740cfb6043063a43370eb9eb6851c2d46b1033edcf60416d7e4f901f5354f95d599745a7129694a172ddd (by decide +kernel))
      (branch 249
        (replay 8 11 13 0x3baf3a1b9dc0873b54d0afba223357e1b8ac98c396d597f8ce178649049448340e73b481ba262a72bfcfe11fc1adc89486e55f77d0bc3228e466d3ba226e36e396949d226ee88696198a57f90c28b3290b828a74cee18a056d5f44da53a4af2dd7f6b47443bb5a85d4f3ada2754e5dd6e62b0456ef8875dd64e510d5bba86c485a540c890db8b78fc3ced5866c4a2d59e78addf775a708adb7115b6eb6c82069d753e5df7760b6e60d0509b903e55f8ad219121cb5fce924377e771b91b719b77c890949da748375d15fe170ef97f6acdc8374610b6a7216d79c27290bbe41b0da3e509d21390ef72d5f05a9a53a48786e5290b51cb694e9284611472ea040d5b4e56d051c873e5d11289ded2abe2a9126a835a6e46b5cf99ddf1b70af9377457f85cb786599 (by decide +kernel))
        (branch 257
          (replay 8 8 13 0x225210d3a42818864b53e443279d3926e94810ebbb21b4ee8b9e3a21a7137775753b409c9f2f3b4eb6b72d586e5ab15f34e7684e47741d17757577ced6ad7f72c432ba8865cb1a72195d61d83440c3ce6a80aad3863354f96e56d6dc252e88776b50ba8dbbceb680baa26b69f2efbbadcc561e721d94486c34e76b4a819120e8bced3803e5b78ade769d6d8fc2d4089aeb058b6c3a7cbbeeeb730682245504859b51ced060db94e4750b69da1d61273b5394a45d4c51ab18177405d440d5ba363f6dc486af8adafef3c17069126a872cada260e91b977e0b8341476e5df774b786599 (by decide +kernel))
          (replay 9 10 15 0x24314542ea68e5bbe1cb057e756de2b8fe2964c6e4db94d1993bf288452e5c7e128bbb2186e5dd05ab567cc7eef9aa2316ac0b551dcb090d931459459906dcce1034e5b70a18a401f29c91f40c7777489945ab8ae3f436e8b4e10309cbbb328dca2915f039dd169c7b1b915a63a521d190e1b79dab1b945234a34e30219b112579de1f643c3ba7dafe63c86d5a521d18341a59dde78661b72c66c2be5099b72c21b42ee5c32d5843ae8cee0fb15f0fb1de334a490c6961986c3a2af9d6d5bcedb840c57c3727d90cc36adcca0d3c7e272dcc560af8c0bbb0cb72094906a3f39c7b69dd190de76ac0c0abed5bba2be77c08f6ade7031c8739ea3c7f19cee15f8fcd2c2e21911fceebf95e4320d3c7f3bafe63cfe0dc8c26a8dc8eeb3637216a9c8515ab246193b41440d52bce91844a428b0eba2081c3ae8b4e3cedc9da6290c8c086ad06b029cbceb6c86e5815f4ee90dab745e70cda8e077ce96e54d103013972ce98fd4d6e4610ea14d77c44ccdc7e694ed57e196de75094ba20ed193775b91d14a62b009ca656ace769ced22b0c0b571fbba4485b6410adbbeeeb730685657f0874c13b47742445d4c35b4f972c2da2a866dcb1ce7689c8eac98b688a83b539047c3babeb69f28191216d41ae58eeb721227c8a289cb4a17518428a694612247b0b68f3906c3732a52ad942749aa39e336c98d28dc8db9a5834695dd3b5cb2de196660b (by decide +kernel))))))
  (branch 258
    (replay 9 9 17 0x21914d015c3d03e55f31c75224dd47c09131475a52175332949f2868868ac9f221b1bac9825250bba2594a4eeb5ad5b9e23164cbf914a0d69c4325fdad73db73a417f8641a58a59373ce90bf914b267483e425286849cf91295fd5b2dd7505b4062922c0b32c9b372ca72e88252ee830593744c70515933ba74b5ae7b565a8336c9848b33c66d3874d208e9cc70f87c8cccc60f92454d0e91dd4347b79d5f47c3a6cd8e90535d179ced5fdb902b72cc7ef982bd295fc374276ada720fb0cc3e01214e6298fc9dc5b61f03e50d80d05c7f28c3a0758f686856adb2cba2d38375290c0c327c8c98868ee089604f9355ad05652711e4862b277a1a948ba8a6b2635a62803ba5248a72e8a1a1e848423e6d8cd9869c9ba0d379c23e9ca66ac87c85d4c757c5b447c664bfa8e73d7566c0efaeaa3bba61a4ead89082be32669ba22286e9aa94a8ad588a88a5a74840c2455930354a1774485149dd6b5ab73c5fc8a54d229028c7f06b4e2290f9865ad73db73a464c5fe19030b26e783a545086abe3e58135447eef864d7f86445614217f56caf912738a28ba9f21f210d28aaf9aac0803da3ead9da44828e76b027ca721aa04e63f4a2adb4e7cba6cdcb228a0ef9da94877e1912744cf956c0911f2baa4e6ac3ae88695dd0acbba7484a57f3ba1a764c64d7f355ad73dab2d486c21b69d1f0f908f9f32087e520c3aadb32f38939ad0775275d59924514d7e421f82db71b73361aa47dad69e3f515d3024269b6ed689955b05151356d9919969c7cd4d0a2b6e0ee3e5936b65904e6412413e6090a729397f050a428fb6e76ab613964c48411f82c48520be663a8adba9b0e8f982be87db7064e3f3bde77ce1d8c466c8f85fd1366421b5d59969c8cc23e44d9979ced775d16e4fb (by decide +kernel))
    (replay 8 8 12 0x12ca52a2c2e0695997460d21b8a5df1cb60c3e403163f64d9b44c2fed58cd8535cb57db756ced864142142ad9da04888a5098aee828a5b90c8d296f1490c8ee8eebead5942e786b54d0775a756d270fcbba09c8a2948774f988a508f99641f2ccca2afb96748775a70af9dd15f15f2244b29ca5281b56ef8664e90bf9d20f986450b3219b4844e45d4a1745df6adcf03a2afb4f1f8ad920860c94a72199484e91a527f7760396528abeefb965a822ae79b60579b71f9ba0b6a76af85ba4e0758643e4a14541b6127564b71442b2939f281ab63f22294a49d069d754a5d1435d3 (by decide +kernel))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group19 : Impossible (0x1000000000000000000020000004000000000100020000000400000000000000000000100000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5f6793ccf4799f4f33c1e6783dcf0799e0f33c1e6783ccf0799e0f73c0) :=
  (branch 86
  (branch 305
    (replay 9 8 16 0x6fdb75153b102b9e93831ca106dd456fd331cf49d1512712766c4328a828a4218a06ad80e7a721328c30bca330ebab6e16d3972c839eeeaea90ad6a385ad6d1058eeba8c08f396b5d45d45d5d1a7479193093adabaa8a28e1b742e4eb7e9dabe3e61336dc23143d291458f460c34e0f3c3322cce29b7e20b40e3d274fb57c2ea2d722d224323e6b5ccaa3a9a89bbe21721f1f4ef21745479c61ddd49c29a94828862a28d68c08d6a8a5ac6b464d458f4233775752d635a5163d2755f093bce1bf99520bba2521d2d6a8aad8ee9f92d61223a443eada431e8fc8fc8ee9da1f379c5340c6056b1811cf1cf3e5038f49d06e5d11e777605114cce8154ec7a9ca9a89afe34a34af3a1904169c9f6f3b723ba0b53ba9491e0a39f24e4d540c1b62d6a3ada2421d15ad473acc7102ba21f945346b730c84cf0cb7224301bb21ceeb6a4f2cba305b56074a8a438514e92dc1aa73839d393a42033553921c5140f943c873543117504ebbaa68ee81816d80e5930641733bbe3ba4327e67779cc772c3e43a2289d63a43be3acd30744d39de1d6e5b70df9aa09cb72579cb4a41d239e76b7e1d6dbc8609cba30188167779e41a2439e1b60db6ad9369cc7090c2e60c85cc193abf873e293ea4cafca8e17f0f9ccea3bbf0c914829a8a9f2819458dca8a12134d6d3a5b76b42d62bed2c0a47a456dc88f6030142b6ba27ca2681879cb51e76e6059041d4372e893e03a98eefa1f47b059a506ad2177c2be2ea3bb02f3bbb0c86e6052055d5f96654f (by decide +kernel))
    (branch 326
      (branch 300
        (replay 9 9 13 0xfb0d59f6cd877cb5010c870fb2425b8aa768f63563564e4eb040d0f3b43a5296dc511a711502f1d1144304206e8a423d9d6372106a1ee8b4eccb56ba89983a2ba8bac1a76850821c7591e6e8438e96e56d05148a4515b5936b42ea37440db774407c9d21da81abedbc32ccb5693a9e13a1292bd9b13e25223336c758ee2da25225243a9a768f62291d6f381ec1ec873b42dc99857d4d2bc3e440c69b26cda52db8a246215f6dc36f3383e733b6edcd3b1f8d399907591e0f9354456d3b32219da4cdab5d415f6dd33023d64dad66c5b4baad6a7b5693a2617f49c1a60a20aa529c83e4864e90d3aeabfa4e016a43a9eb6a529cc0617f29f0585add11e721982e0d14f0f90a121d395b60340c1b94a49d102a9a9ca2a3a61b73a6dc8252909ba1b764c6e6333e5d157c4cedb8a28b6b26d6b7ef98748ba9f2051103835750304551d4454768a2b6a72758664769033ec073d9344e0553c910fb0948ed44c36edc942a782851307495ed6a4e053d2744cd31271d20a2dc9f614f2ea7d8c318a8a0a643250857d3340c8646e499a0674839c998ee03e47777dd117557c0db8a6949da99a4e1ab6e48150cb32a7a2612940c478dc8372b5a4e819d20ee39c3721dddf0f3bbeaf8c9a669390e914b7e1d180e0553d131456d66d5b (by decide +kernel))
        (replay 8 9 13 0x2296b43bf0285fc8f17f0eb53ce90a28154ec3ad4f3ec1298ae2923d8c5a78fe8b23104e4e91d347ed6a53148354e902053b463185b94a416a4a5213e61904eef3c7e9480d6cfacdc7e94c7a0dfbce3723720e9c0a7cc7edbbbf22c324327d47d6458c64399c3e436ea78a2242a286dc5110594543cb521c39c72d4f04329d9d2dc90c90c96a7cbbe34e2b6fc9158fc90d4881dd664f9bce90db98640f94563f7e56b99c372948184e935436e3ba36e949f30c86dc3e49d1ad1ad2de198c49045d4c096eeeb72769359148eec333388fdf987479d0c91fbf2fa96adf8432ccbce3a4905d31a71d33370fa8b1b98a46e5f90db8d6bbe3721993e5b757e770ccbba3f314ccf0cc8a1b97e61d81665 (by decide +kernel)))
      (branch 290
        (replay 9 9 13 0x4321b95b5270b59394a45b59b1aa8186dc5121f3964b24cf32893823d966198fd999dc206cccfaef8a6a789385b5272bc8accd8309aa48682c5116e8185a89385b5272bcef0cda661292dc99a8a23f73c79c0b75ac87865df49d0323c39c8645b5273bc6e41215b4485472d4f940d4f3a42be90906a4e14d4540a3b7e818c294894a42a292c8432eeccf3287ce8b11eb5acccee04caf9b5b0cb333e89ae65a254f3ec514372b6a4e2da3550301ec1f0f90f94842f144406d688a86396ae587c87e56d66452332b72ef8a6a785a8938a28b6a4e579de1a72d66a849d6d66c5b84a5331335140f95b58707cadab5a4e47a061ce28a2da939de3721212d4f940d4f3a40a6c3e77a421b98352706e54d4541bf40c614a44a5215149940f676835a938767cb0202895e768819d23084540ea43266c7b31c431391dd291f93e52153cfb1dd1cf9f40efc0ad6c5245237f0ccfb338db88adad2411b98a6059dc5231886b5298a6679943cf1587cc322038ac1b94a44a463186193542191ab53db977c4facc8a75810ed1d230b731f84eee5a05865cf66e5944eb1 (by decide +kernel))
        (replay 8 9 14 0x47a0dfd367482916fe038c427766e1d1f56b6294a43a70290e85d5a780e3121d115c3a5abf27ccca1d221982c865cb5d40ed2be89ba241ad2cfa3321d2d6cca08190f1cb454ed53c13eba301b56a3803b59353d5f8a48a90e020705ad6b69154a42f0db91582c8a4ccc06a3a4e28a1d182e0d2191e71456d1d110cc170690c94f2291456d40c6e51556cd50af0fb31c4f919840aa696e768f628a37301890a3d8345106ada7105bbe6fd4744d752050b5c170681f26a8a7a8ac9b5a0f60611eca11d216b79c2774a61910cb9719b56053da7815ab0dcad6f38a289ada9385345aced2067d8a792237e37e1420a153d213b51303b43d02415e37e16e3b4af0ec5507c1da508527da8a0a140c0f61d85342e9390c8326efad6819462196e48667f3a441ad3810f48ba30b834ce9266dba260610ec4782034a48f40ce91b91cb3b44533e91e2299f617051d4d34db744c515b55b66e59 (by decide +kernel)))))
  (branch 156
    (replay 9 10 15 0x18424413ed291888f81556d5f0c4063a0639c9f0fb0a33bc1e764ca31e42f0546106de2b64c0d344d750179b78ac3badcb7e3096e289d23e823ea7aea06954d31c3262441e449ce7054c75d4a300a61782a6389389140cb71841ce819820fb10c3d87484782953c0c4baa9a18347c076619f607a3d8148665213ec752dc53314ed0938c505123cef147076076288618af040c3b3e4870288ccc2eee85e748aa08f28c1d48198a206144e90779461de1ec2b6db861b564f821931df30c382d7528d4d0ed03a4c72849f1f30ef3b415b2be18a060b544c2be5a8a140c613a42f21cd51f42d40f6779da18aa28dc828a2614207cb32dc96a9485a851514e900a4532266281da1f25796a3d83e47b144e98cc1a6508dc8484751bf122144871dcb506103a98627cef3b416a3b47b07707698e3d8a27491e0155212d4094a06909d2768f603b98f2086fd5f4523d8a21d87ab687748a4c0b37449319d3131ba2cd82427dba62598ce19694b72312318a48c43a2f3c32cd8ad8768a69d314b4aef8534d50e898769d0f91e0eb43c534fb9d40f6454fb1a521961c4a44a4511842297461d8151fa340a29224780c627c8f304d53b409f0548f0c70fb23c6b0511843d159159354288fa81815956c0553555b515bf86466d993a5b7007a8fa9aac8744488f62881991dc7b5b40af0f4b53b41f20965813e6331edd1082e33744a314416ab59b707cad6077146e896ad380faeeb4a60d7f02885e7483e948ee8cd8ea1836dcf9102ada4b219b5b441b20b4e482ee9f2c0ba20c15641223d8a2a2818883466d211dcb5083466cef564752852923c103515d10af862d28a683b82d56d69c7d54d5d413e2063b90e0255f0b50609460482063a4db2d430c51c609460482e1dd43c1440c32d4630a24886093e4382a1d828a18248ab6a686207d02a318a2820d904f9744b51442f154d56acdd (by decide +kernel))
    (branch 268
      (replay 9 8 19 0x2a8630dd244252a6a1e0dd3a4b50949d209f1f43105aada0e93ea0f9ba2a83a416a74922478748a618461c3a4142748c2db93e21e18e4f81ba618c140c3146e9d2db85d5990f90550484550ed474a4e92dc7b16d0dc9d2a2829aa28c15648706087d93a6d87484a4fa9ba4782bce91824398613a1d25a816aba85aa42948c083ed291d24391e508534609ba8787d9450e905b942a6a521993a42d462a52439223d82420916ad810f940cdd5342d410e158a28b52849107c8b5244553a46b0ec3a43040db942f3ba2a69ba0d5b0240cdd04fa4210e284913a46b0c4570f42ea5a83a4b507d07d3744328415e7484846b21c242a28c11a55355b0c46e4142375455349f0c1175030c7d2852912900f59b47e8d5154d0bf894a8e5a8664e908a4e92d5290f4872440506092910c1d23745530c22a29ac0874a062a88152717517579d9939c1841823e4dd1544a44a49d1f4c318c1841d2478fa0e95b43047c9ba2a8ae05ba3e6e83a416a749224787618e298a689486e922748c2129159244e902066e93a25228e7495e1210c12bd3b0af0749ba5ba526d9860284af3a5290ac9828790e3e8a3851c609b61d8a3873d4736c8f0c11cf28cc70c10911821d8a694723c04e94694a9a63b6e0ac9828781d2dcbce73d4716d1593040a69bab6922284e96dc871290d35fc7d8f90186afafe07d7743b5d42d4d343cb71ac570f4093b41f22b836e6194230813e76942063986509d203b477a528788a9270a6a3e16b4a50f57c4318c311f4284206a296e1f203dad64786984556b23cc30ed3e4ef0a3839d7528ced3a56d0508a6982ac86addd05ab02819f26e8aa0534948867482a04554d244630c42842520fa639426e828e5a9d2034c50a8a74a9a3e8a68a689f054dd24455014d51211ba259484a281486e87a05d4a330c62b72dba52a687692130475 (by decide +kernel))
      (replay 7 9 11 0x50844c8764d271f219990d18bba1991827682439d64198c0b50ec8f2293a41463321d8126e90e043d275ac2d4f95d49d3556d048294a2ac08c080f5b906e87a7ca1e482372d3a2abaa9a2420665212dced5d43e43ce0c53b5cb6ad6b2290c510fba235647d9b24172d6b3b52953475 (by decide +kernel)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group20 : Impossible (0x1000000000000000000000000004000000000100020000000400000000800000000000100000000000000001, 0x799e0f33c1e6783ccf2799e1f33c5f6793ccf4799f4f33c1e6783dcf0799e0f33c1e6783ccf0799e0f73c0) :=
  (branch 191
  (replay 9 8 14 0x28840de716b49c2526aa8b1f8749130d39d29481a78fdbf4ec4a4d28e888998772c1f301c62dc830c7d040e3f2423085220549c4a47d0f4a156c3a4285f31151f26aa9eba81b715a9e19915a6aa8a37e22b142f385ac8aad8dc87462b3146964577c79ce5844e031037442066a844ca7ba321b960f9b3663844dbf396d3d3b0e86e6051a753c356c0b96ccc7ebac1a768077144f935418a6a843cd5745590949aa2525682884a4ad834e9515ad0d69871a714579d751390d6b4edcab7318d29f30694ed3743d1450a3a2a6a8df8a2c3a0f3bf2dfd3a89aea43a30e8a84e4d51391bf834dd0290621d4c51f32671e70ed0f5038ac8f44d5b77c35a1d20e96b5a551418ae990bc82d3cc600a9464f8c11f90e913ad698a09493b56c2421b944d3b56c791f44a5452b5df91464c452e8b4a10369c4e5b972c28a7d84855b0ac857be70686a9f63da061395645184e61d835b91d3121ba66a8452dfba2f9b4adb8f98454750749f64526e87b158749b956dad8fd4d (by decide +kernel))
  (branch 204
    (replay 9 8 15 0x21915f0455a716b122c06b68ae85df977e2b09d4ed8751588161d8f46e5d31a501ad9dcf9486195b645060d4f43c074b6f0c84c6adc3b28c7a0adada7cc8a90c070f8326af88addf69dab11f11353c69d6b1470618fa0ea121186030a42b69381ec4a45751c7d0f5752849442726dda7051d275aca295ae88b58354f916b6e5cb0d3ad607c07c1d42914c3e43543cea3a1f3f818ca1128ab630caf28a4e8818484f918aa7a7256ba2bac1a7683ec2d4b751428e37228a8a12910314f15c778f4d564c12228803d3065177c1a749d1324487ab2b5b5a39e3a653c3723a8616dcc521f08f5cb4e5213a41d46e4a10749aa8191e83098a8995a2052058f479d02c5694889847cf957c1758763d1e716b8162b4a5ab20d03e61d8adab08ae0d3a70189fe0d6adb99048146e49d7e40a3b56b5ab61e76ac0f93555f6dd75187120bbe1cf56c79c0c4484550354a11543b39ddf965ab0f90ba98a56872d4f03728991e48ba2438a7874abe90b6e9cc330591e81f2d5a7247a40a372dbc1a94cb2080e0b8ac04e9a6b5a523a6456a7843e2b6acf92b57518710305ac5623cf974539904515b63f (by decide +kernel))
    (replay 9 9 15 0x6fc73d871d337e9482b50180752b6035b4b531c002a56ab71fc06a38178568620cd98e206738f643e0cdc7eadc06b682b0c8cd82d63d82a87c30eadc070ec0a768534ed056dbf5ad29115bbe3e64a46de0b0dba76535cf8fcc7375d1090c6dc6dd478fe038741d20baa26db87680d33b5cb9dd1351e3f80e290a2bf28a8336ad95a1b95151574c43eef8372db8516296b60b0d6b9e0949d2094ccb14ba67db6f0fc7e4521138a4ed0e935a19b49d151390a29d2db8cdb5a89c7f01c0ad38534f905155f534fb077e0569d8701da90a8a9c843ac98354f9b26dbc32a6a061a715f3e61d1ab1ab57c139965ab0939dae5b4e01bf4e6598fddf69e035b4b5082e195d42529c836edfa26ba9d23026dc1442b689817528e0d4e47d354e95346dcd381861982c15b6fc8ae6369e031394a264c11318498e2b089843d753e62b99dbf21d64db70482dfa2b80da777e31069ab649c49d1301787a24e24e899d224e24e89c3b0683e53909c889b7ed58ae1d11136fdab6dc43c44da730ebaada32634c47cc703098e11f31c34ca113aa2c1a17535443cc9847d3919b1ee0b8641f643d3902b257a3e9cab63c946a6c7e76b720c9a72326df9838341d28983a30c95a76840d391f386451481a198fc4a49c8fcbbe416159745a76dca13761d695e7 (by decide +kernel))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group21 : Impossible (0x1000000000000000000000000004000000000100020000000400000000000000000000100000000000000001, 0x799e0f33c1e6783ccf2799e1f33c5f6793ccf4799f4f33c1e6783dcf8799e0f33c1e6783ccf0799e0f73c0) :=
  (branch 239
  (branch 191
    (branch 137
      (replay 9 7 16 0x91744f922aa7aea1b90244d53e54f5d43ce014491744f953d75774ed06fd459942439de659051eb5a2b21592d45109124276835b21b9e076a9aac8302a69aa7cb7e1f21db4e9158355ad57c51c2ea7c9daeeb32e89ba07c866545484ed5d43e4356b5b7221d13a5bbba2d74ea9a14d604514e906aba26e599306d698b28813e29a1782a308ba89496e2b25a8a20b7904609da1aa1213a47d103013e9cbba05ba06309d26a8faa686a8ba8eec3b0c9da628416eea1f99d3588a65914d06aa9acda721994a54506134a34a7687e54d7747990c1e41e6030ee8a2c0733c2e20b86460c3961ce768faada7622918c6081ce94837e1dde74a4d518c6130e770790908909f235a3bb37018332cdccf0bc5610ccee99e6587e8d0dcaea774326a2b5a1f60314d5a35397746e575536632b64501f2e8c3208754d355ab6e65104e5ab6e514c8240a69456ddd07c9a62d62071e93a10cc7b05873ce9815395366b03cedc93a452d29da39628e39687d5b3546e59b5342723ce040d474e4ad53c775d440c4e411553cd50c98c228a06638c1860d4f79d0f535dd90c41a5a87742d4ad3e4911450e94e4c10e88ba9ce34b33a291a5834ed04e5bf5d5dd040a9cc3233714c8615b0eebce61d1e2d62293a60599e59079e198c48346056b77651534a1a748140948fa81b4a7680244f9745a7028d905a74e4ad1dd4f5d5dd66633 (by decide +kernel))
      (replay 9 7 14 0x509f24542729d8baa4e9084ed1514517549d213141845145d52748420587527129514ad9144ecb58d296b13b6e5150a3a8a30e5ad2740e330a2a423728a8818515031843e69d835a76a8a93a42115184515210164513b20d49c24276839d3b53a0154d45428ea2890a4e81c661454ec515271b90ed3731984889d8fa33202c8a16a7ca2a061a5251d4507cb4e28a90a4e8191e7482427698e1db2286aa450ed6645301469c87a0fa6a8ae07d484750a46e44a52117514d45414d23c7cc3e6879b657876489f22ea0dca523e4d55340dcc8210f21a9a6960b2193a2356b5c0a768ba8a286e55f5d4ed666332b422b14412718c55091146330fa818144c70ee87d40e451ac35430e81c8a20628a8ccad1dd3723721216acdc91f199dacc80a252206488948578eea0648c6637e284454103354a10244a13b59910c29a8a92194445440c610639da90c8a7d8fa1d9d21155d41030f4a10f90ba87a50bba768c0b5a1155d4605ad1dc60443d4d099a1e43edf86054d5ac31c0c4d50dbbcf15a061d182c74887890ba27c83a4c36b43bae7843cf90afa7290ba2cc85e7d8288e910f121744f9087a9a22aacb5a10cbbae7887434b15abe81ba2cc91f2880aaba942452a6902902b7e1ab6056b0f9105a72eea06081a1ea68356c0ad641681ba20e94a5a50bcfb01f281a1ea68ba92109cb56b58ee90c9f281ba22064523a5296948f1a70695dd73c1e73ed0f2d620d4e503745ab666333754f (by decide +kernel)))
    (branch 204
      (replay 9 9 16 0x19b07ca421da3e490ad6d6872c60cd553c8148fd295ac20d0f65681ed9b0f44e43196473c0a15d4e9030cb540d3915c090e5ad637475029eee8aaba8e589483d53c1cb79d1f1cb1b766d4f82d6d3e5216ac1d2ac85b4a11b78141f5a2d8101cb53e196ad6d914b53e5f9132902ca212cb4ed5aea9c834ebaa1e1dd53cf381dd44e51875a766d9307da720fb87de70291270909daee812293c3a7d95a0eec8319905a191a744c3e42427ca4f0ec7eb6b560d3c7ec9b5ab580b78fda78ac034e89c7eb683ee03432f988ae3f034e89c7eb6aea5ab56b5b361aa1596ac949da4b2079d398fc6ae195b5213e44a46aca28a2a265696f0e9f540c07687cc7e81b4e81410b8485dd5adab53c484eb3b46b42d54f17541618e7762b83482c16b6ad6d8ce053e59b9649d45ac6acb53e5f56043b453c29e81a4e5acd50036f0cbe681cb228f06ab676a521029f60dd5b4151540755ad9b0f4f95d4a1744744272f3879d1380c4e5dd8ac20b4e5e72657740e8bce9cadb0ec1a4321dd051d812d4a13e5d15d40dba2720ada3a58704e43d5b41398cde70d3851d9b83424e89adaf3c7e43a82c14294b36ee9da09d4911d720a52226b6812716d3564356ca13a4016e47c7ea3aea18a75a5227260ba24387c83a2a3850b3676881819b90466e3f49de73b4f95d49d5adb9 (by decide +kernel))
      (branch 243
        (branch 314
          (replay 8 9 14 0x2ea9cbba37214535414f0ec613ed393b41453a47d0d5ad6206a68a6b9e09cc870588784a42f0f60d0878faa6b7203d49c43c2269487adc887a9aee9da628433029f20302afb26d58aa302949f96fc3ea69869d75139206272898949035154d875d11f9694dd0df89c9bf4a5ab0604d53e5f90ed20b35425982dab3e42be10315f43d278a42be6ae0b8651f0d539e0f90f489840db78760b31539057c8ac1036de1d82cc549d39040cd580f4dd081c3b0598a93a731484a5ab0f98142069480f489a721754a61d6ae0b8648f10ca06284fac66e887687695e1f213a0d5c66a6843305b027c9da50a2605d43d2d53903e9aa0a6a728189c9f243876882cd54e633284e96e56d (by decide +kernel))
          (branch 334
            (replay 8 8 12 0x1a59645154724e40651c939f60a3b562335b56b075252629da094942144e910cbe60c0bba6e9226dc34c6296e76a0606953916b8ccdd4a4514d28a2869529354a13a4fb14d1032592d462ada1392b22727462b30c3b45d41035b63f6e56b49ca13e51f09cad605ac18a8eb696a07462b31cb514460413ab68865d11acb5284f905358137418cad0ba8a2810f6056ba2cdb534ad244ed0510189da1278a48a451185290d2862093b569c9a5184d53a513 (by decide +kernel))
            (replay 9 9 15 0x72e6387c5ac5d461e637762b94482c12780da73ac2db05bba60443a8191588161d82cc0a729485b505ad620d6ac3b5b74a62909c81399656b82d296ac1213e651036eafa26a6cb20d513923c66d136ad6d7461900ed87506a8e89c0620b69d87094b021136046ac302d5c0621999e0b5d4c75adb98fc4b21135d4186ba9f210f05ad4d43d134a440ce91f48667d6e56d102cca8641135b4ed01871fadb20aeadcc1a1275d449c3e43731faeab6a721ab0d51dd1316d61c1754e56d56d4d16d21907cb72c0b0e12cb025a81ba3ba1ebaad6a3bbb3588c420d47d398fd14b4e28b0c8272d5880d391b7106a3ed5b7294b4ee883a42294e581994b5105bba48a08351f43dab24106149db91456d5d407460b6ad1496ac0cb2b58127744fb74c0eb5d6190b5c663ba48b3e8d58653914f0cdba25143ba9ca9e9381d13b5278748641a6a6c669ca3e7d8252e8ad61d15acfb16b29a0b5c1ae8ada8fa1ed5c0a1293b42294a5133a440c7747484e4eb18e32669a52899ba175074a9aa296e21740c74843d751810eec0b069ba0f96041932d4f9069b264fa0c996a94ccaba91e28ada89c063b89c84e4d55342eacd877605050aea834865dd3b60337428b018ee81f2638a38f689c3a14544ce95d41d2142768865dd375751290dbaea64e19534d32b4fb081bba1a71ec1214e5d15ac5142193b5dd43d0323c514515470a3a52909d228e21e0ed40ddd14512134ceb53cfb04665a9f227209c9aaa68a6a8a7d8fa7484a63f0ee89ca298fe0d69c4a4c9c2e14d1f21dd5ad0f1ec51df58ccdd47dab6fe43 (by decide +kernel))))
        (replay 7 8 12 0x2531f9ba252d68d69d243edf88a89482eb2ca52cd8181964609dae8a7213a4b2a452974d6b114a7223ec0835aafc063f28a80bac7f14abf019dadb90e856db710f80e2922a30243a94bbad5b7e1b78351988ccb5a270182730f8db94544c3b474a9a94c5228afcc0ad3829a30250818a60a3e7698ee883b539047d393b4e951587 (by decide +kernel)))))
  (branch 59
    (replay 9 9 15 0x73c2daa385fda753e038fc29ee7834c510d38c61f21d9aabfc2e23f3ec0513551f3ac0fb8fd290f3a9a7cb7214d4a46b479d4d144664f93a5b70d39d149c34e0949a6d3b72f3ada023e5793e7d8a21ab6fc53d7f0a7afead9aa081975745e766d4d01453a60369d132050d3ad705a3e1cf1cf8fc4edd3534355455fdad0a2ab62be2b6bf8bf9d181533101b9e20b17f74d1f56c7e42598ae0d2fe23e3a5b979c6045b45b6196adcf51d6b10315b0b5c1669d6d0775032feb581f315873ccb06815ababbb28b4ee8bce18122aba89fc28b56b68fa89163d80dad73d4f666432194061423ed2914d0d683a80a26aafe61c1aaa3a9e47aea17557c5d54f3ecad0355470ccb726054f03554f21cc1853c873071994289ada5a9f228a0fa9483ed29034d130d503ce2ea0fc7e8995b069f6948c2288b69f274b960dfceedb885c82db73960d5b4e6e80f96e4e5bbaaf95ef3adacc839e3bafaa720faa7274a9af38814fc87e4d5535e76dc2196dce5872cf90905d169dcf0874dbc833393382d643ccf2086de1d40b2ca7347bceb6b3229a2b2288a683547d06a8faa687662818718657a9adb8e89996b4dd06aa9a29a06a8faa687662c8ae9a3e0fb6dc4b2d38c30e93e60b04ea2628a0a39aa3ea9a74841a6a9d20a24a4d29badbbce03e58118a6a8a29d2d6828851d030f46dc6ac19b7e52769dcf3743e4206dba7239e6dc5ac0626aa721d98a25228440c66c0a7b565a8a26d87a7c9d28f853ddd1ab72c43a6e890cb51ab3745179c3e43e46dce7cce36e0d56dd399661901ac3d66dab82d135b5998fe75 (by decide +kernel))
    (branch 143
      (replay 9 9 14 0x516196fc30f19c1630e1f2865ad0879dae58948908816593e43e49086e43edcb964153b44a440a3d9da30ba2f9c7e1198ae0489f069d133ec1ba6d93e2884a5f33e61f0938f614524469c06b6e4b50f41aa898fa9c9d2119abe2be25314c7e27218ec989cc66dfb566e890857e193e4486e884529cba20af9f2e8c3319b7f0b83141da9385154d1edab57c087a26a6abe047e7daea93abed5ad627253404e5d1945936ac1443a55f0745454e4604d2c3276c666eb7e5b87486290ec3218a7e5a73e45341134e54d5acb772c3031f8274554a41542529c820d8fc7d3a5b96fcd51d106e9220556ac31013a94986dc8131f844d4d29e27208363f1f4e96e5bf3546303163f01f513354e96e418b1f89ca42e88a2dbbce28a24179c21ef386e64174421d6e6415ac915d40514841aa3e814814a8a2b62bc3d3b45731403d66d06c3a6eca203d16b0871f4d506add1904515b472c73c315cb60416d79c69c3159b1b70c566c8f82e590dbc3b28864c62bba21953c7d48f1293156d605d10c505a8c59dce5862ba243b7276a721a706353c1e85ac55010f45c323e96b0e5c321cb8658728e0b3545d403ea5a9f2d5ba320a7228ada39e1291a52d5931a55adcb1a5063102906b971fb4ed59069f540c5d44323ea28b56b68775a7834b5744774102ba2dbbe71f84173bada1f243c5bbbaf3b7276c660d3c0b2887c8e798a0c318c604b59aa16b9941ab376414e4518fd6d74d99 (by decide +kernel))
      (replay 9 9 14 0x49c28a938df85ad5f49d391bf22a35aa287c95f49d4740c146818b50eb28e01566c7443a702b6eafa4e6e9f62061d2d69cb1028a24a4484964f906fd29244ed745f31ab0c099357c1d1374fb0c9c1ad5a8edf851d6b051dbf4a4e90ba93949c0f621d81314f972c2523a428e74b72dfb6ef387c8e88a20d398eb593e0553b41d30b8a22d64fa4e0d50f9c0a699221b90e5bced3ad6a3abe3561b71ab79dd108656b51cc1b9e6e81391ad6b51c6dd5f3150f665130965d16ac07460b1d721b5648a8e1ab82c1bf375d190d39031d275b45b53921ee583ecc70375d18a4fc8749d6103745f364c27281874b9705b6e0e5a52142dc9da063ab60ed0f48f6ac3b41ce44d3940c1f2e7a4274ada1b725125136ed38875ab2bde77444e43563ea7691e7c82a882da70313b463285cf37599090a061ab7443e494b7e898113865bf4a443a6eba29c81cf2be0b1550f0a2c164166e86ad2944c8a46ea1e0b8484dd21d3e42294e5d107cba30cb7f0b818e93ada2da9c90f72c74407d354e96e5b7089b963badc873c3ce3ce9485d641106c3b28b4ed5ba2769ba2062427c81daadb6e03190eadb5650876831b563ba1da57844d3940c73d213a41d293866dcf1810ed01ecaf7cde75ac7d503745ab3748f5b5998cd4f (by decide +kernel)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group22 : Impossible (0x1000000000000000000000000004000000000100020000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5f6793ccf4799f4f33c1e6783dcf0799e0f33c1e7783ccf0799e0f73c0) :=
  (branch 86
  (branch 98
    (replay 7 9 11 0x2992896a0a63a2a6c0adca7206e56d332438a67c8868768608b50d59658702461d1d16dd4d815b98a404e8f613adcb02302438a20291d4a107d08f42757f076a9ae58b6b023d8a235808ac0abaa4e868ee48a520d50c404554d61cd30ec2443087a3d83e88992924445035a4fa8a09f0ee0629d9a66a8fa45214540cb70b50b70f63ca42948f9144e9 (by decide +kernel))
    (branch 173
      (branch 148
        (branch 80
          (branch 305
            (replay 7 7 12 0x53c6dc53db91e79041b744d4f8a61d0cc84891e0df9aa3d8b73b409392247c3aeeaea372452af869a6e1aa2d66e83e5bf332dc9deb6c064624531e8e5c82fa82da2aaea2da1d1774b68d70c89c9216e466c2db0ca2944cdd0450a2a062743e834c9d03b4af40c7d0f46303e83e98614f6dc4e8908121e9aa2061a615ef981ce8995e6e9f6228c23d9b628a4fa4dc4b27c87c83e659664c33bd6d0c31f475 (by decide +kernel))
            (replay 9 9 15 0x535451d1664452452efc7a2778646fc5d60345318cca2263ec09169c7b0f9154ef15f05553cd51148875b966e038c65990c27f6e6312312312318f62b96641031dab1ab34f059cf99c1ab8c42ea93a8eefc8622921a1935fdbf48332824e579da0f93a4c703730cbbe8985b5df774e70bfc2e0e9515df3ee5966c30c5d4a78ba8a7a9abf85e0fb07a3b80c240d45114514b73b439ee587db6e081a05482cc817569e59775270dcc823ba2de595fd131dd48229abf9f6ef93a479aa10ec331e82a9b91b73730c9dd03b5136fc372db874bbf02806dd3964d138154d2de3199407cb7edcc6320828adf9aa4e41dd8ad4d5fc7cc7c90286de0b05c40c6e52721d131390dc86e5dd4327cc8705d5e4520f3abe1e757c8f6fd35c320c9bba3ba9caea1b77441e73561957d6d90e0377c355189391dd5fc1e749d1347a36e29edcc324071890c96d19908660b5ad756e5dd77c49c664e973e670a2ba21d15b59985e59a36330452b6cfb1ea410536776e4120aeab6b7e17f64c36e76ba20aa7c96f1882a8899338b76fc0b6b7eba8f384854f6dd935347b6e6299945d418ee89de21a3be4cc372242df9276dcfb66c03d2dc49c37f3e9de4eba26a95e23d80c4060ab19aea375d1016b1d4555d4f96e599082d031ba0dfb4e0910f57f8760d744326df8efbba43237e7db36dc83e5750cd88aa9edc8484e90d54e48647cb360cdabe0aaa79aa4782a87459b0f4ef3ed6d6668d06101e81ec1b1896e20340c9d332272031d4d6dd1353c226242bf8ba93aa696edc815f69d7566408a35a72435dd14f06a90e90864cdb9036e4430206d5bbedca2a16d74415f865df0db986a7b727c8768ccad606de1986d6d0dca8aa6a9e1b966437ea68dc9e7029a638d67ca2674b6f0290b843203d6dd4f82c04531c1d45582cef5b4f980cfb66eb19663f (by decide +kernel)))
          (replay 9 11 17 0x1450a29993ec272054551e55f09384396a63a6602a11416d154c707914c1f39c22a6388196a0a636e22a093aff0687a638289a626e5a8760b81a61da2627222849d130541f00f88996a1d8c65780d364dbf514372b5b3214d127a24226ba844d751f41518c1b74e5b91143e445431dbf5d41f22da2263e8a2319b62a9ce1930228d36fdb70dcb6f4485d4b50f214540c0ec5142d51323c3e87a5bb9631840c5a87794f28c34c206748792d43b18c552bc2f06308aaea6d8ba816a5791e7c9aa02be7db26dfa8a16a16a7d8450fb15424e206bfa891446e431c1f1547d39c1156e4a28ba83d91ee58c601f14c2595fc28b2c81a689a4edc91e049d75a359b114170a788198e7d82a1d89384541f0ba96a3bc1523c63154af3b49d034d4d2bca349c9ce1df0f9873afe638f62883183ba18e774150ec8f1ec36e31844c3b0db05c2d47d49944f77c151ecaf08698e18e0c344c1bf3a48777c150bce7154ed014d31d39964510db8a21155d45509ccb2ef80baada2ac7e63c16dc9f23584ec8a43d31c5a82187763f432b687d9451755ac16e898baad60d51b923c512bc2f07761b0ec31836c02a578f7148a2359d23ca42063b7e0fa28a4796e04524532c8763d80923c552bd2108f114a42288d60b50af1cedba7235607daeaa28790149aa3eb6e08b4e85782885aa723ea424f88186fd0344c276df851dbf535b714d07a1e4206226578a23e829a8995e3596e5b48f6e434c073a26a69aa3d87387728d332051e3f0a2a073395e9ccb23d8a21990fb1de579da1d15d423186db7535396e41a60698a23d95e76839c0e76fd451eced40cb724461 (by decide +kernel)))
        (replay 8 8 14 0x14d18cd504ecef304ed6e53903044eb730e94d0304866431548f02a9427d8154d53bd6d3e41273bc5350d3062905516d18c0913e440adb83e8f977df36e45101e95e40a3ba908c6073c3e77890a76288c20ef96e16e4389d8a296d6dd15066dbf40c6dc0efb369154d864b744c34c77c30472d4d9661d8c49648140a26986dda761d13044caf1bf113915a734d4d35440c3ec61d4744c994815ad8c5451f5216e41e449c6e50d1135340cd98293a2611531c37ecd85a8f657849c4528424ecc82d6f38f628caf0452842f3556d244f93b4e9 (by decide +kernel)))
      (replay 9 10 17 0x1bf40ccd8cd98621740cdb081c862060b54a64319b5fd1337435a1d8df824e22a8a89b360a28a9d21f6206081a9a899f6122114c319b1bf08a478534ba8c0a3108aeea267d9b61811815fd4d0d3306cd8cd81ce57b361812d65796e6d857d4d3326991e14d039d7f5349d0610a25ba267d9da3ba0259604ed7754d44d6b3752902888989c830b370c9dab684541136fdb966ced514045184bfa4207966c44c9b8c214702da7694230b370cb331f81e59b11326e308dcafe00f6768c2cdc32ccc66949d2ef84f89c87c881527245750e95155f0c39e712977ced08991490584de8d7ce598fe050749daf3b560e59db2c8ee8605dd244510e5b72cd872e591dd0c0bba488a2102cb2dcb3719afea6a1a02890e1f24e81477ccdb1441b6289ba28a22ac39aadb830c53428ec3a06308a29dd36e318cc8d506e451454e91b719b6fd03156b11bf1875343a44a4dd0d51cea6a8b4682e0a20a20f8818a2b320a28a8d60d52069493a1ba1a780c51093b4e2a8dbbce11ea0543d476641706a81f1443743e50305145440c14515a346b0514b59aa948949f24e837415e748a213a6a93e869cca0dd0dd49d4566c51c61879774631991aa0dc8a28a9d21b6336dfa062ad6229a1151bacd8d51bf40d5fa341786c770510f91d416b355291f24e9df1f85348f16b16b12712723cf9274d507c85b52912918c5ac51185153a53707d09dd993bc6e60d49c3e40c23e902a4e12cb7294c1aba874a8aaf8244c31aa1d2a288783be634cc3e4fb4ed4d435d3 (by decide +kernel))))
  (branch 191
    (replay 8 8 14 0x8c4910610ea1821826189114cef1b916a16a358288f21dce90550d2ab623eb58b514d34a309aa1d43e5148ba80ea578c3534ed14d01dd4d0f4913552914c023e9c9462b9aa1d48f0d50d51543b4750d50a6ab23a8f60281f23b8aa1d43541d54d4e4af07daea01b96dc753b54d5641a6478698ee37e2b2302b58ae2a9aa61809b8ea76a9aac849ca6861c611dc3d354af2442f2841a530421a608d69c8c083a822a1e90c9d3515a535485c60db718318177d6b534a14a406d8c62b8873543c87683b83583b5590542f21c9106653935406da722b89c90e6a8aa1da06dd2744ced22a439221e9d26e89485653915921adc8a6821ca10a2baa523a80c2252489aa3a5ad094ba207da5248c3a129814a78308520dd814774dc93353c2f3b5750f4c5 (by decide +kernel))
    (branch 204
      (replay 7 9 11 0x3721db0c804e96a1e8dc87763f7e50d154a13e41d48750d02dab59ba2da2a94221e3141dc24e7c9421f224efa91e2ea6e50f744913540db9bb0c94218a48a72948b68dd14708a05a91e515471ec0dd1156d0a39da1b766cdd10c8711528e10d355392bc3d16d04546147c0dd4a4451ac09496a22ada4380af18d151840dd4a4451ac4a466cdd21c2f4e45501a749d6d3b4f91ab0c5062a3e76816a2856b5b4456e539244e9 (by decide +kernel))
      (branch 243
        (replay 7 9 14 0x9105ac91314d523136e86b720793142eae881816e5d15b48700eae8aea0ea6dd0d27455284f901b7944dd0768ea6295f0c5010d8c5f35aca29bad5a9a60a720746050819827686087a62a72dcc5222901853901827d5270d686a7202b7210e08713cb50eea72488865bf0434c16e4291147923c514488564610f4a13b40515033b5b94e41f614540c07adc8a63d9da5b879314e9 (by decide +kernel))
        (replay 9 9 15 0x6e5b74e50d05098a1033edb7029a7592262816b4e4dd3ec2730c8ba8606192eb058302e8a030f605964f9285df05ac913140d51bb14a7216b355cb080cef20340cd51f6db94247a520948f28183cb6e08a22a6e9220d551421a1a777d4d10e9c8aa21a3e41baa6a724887a7481da6292228a0ed0314453b6598cc24430440a76b7262c7e9c8f209d4840eac08d588fcc1b4edc81d676c86b59226283edb70911b769d0d2290746297cc432b586dd938160b965df03b0358620a834c3188a1594e40c58154d0ed272ac8863a83e4786955f26e072d9b57c66ddf4e411369d5f13713756d6b35401eb4ecda7207cba20f8154150f4d523e3f80c73c99c8651580c1aa4b20a8776fdb70815b78a440b14a1f47c16d16d055471b747dbf0fb266175244ed8150d7cc3b41b96fdb7036e61ab2a686056b21a314d52450f1b91f60dd40b14b4e9cbbf199429481aaa2810e30a722a87a1aa03e308ba9f21033b418adca9a9c922748a61ba0ed3149114516d36e24430440a76b7262a723c82dd1eabe1420a13744e4744c53ec6fdb981413987659114821d8c603965df4e60569e3f0275d14841df5ad810758764898a1936fc0515f357d0f6fc6fc6dc77127435477444530587db6e06a905cb314a72efb4e5086955f26e21a3961ba1427dbbe122142d2a1a9c862843ca1434d58fe0323c0c09df4e5d12d41df5ad810dbb720ed69d6b244c51cf10ca2b01840dbf6dc102b6f14a1f47c13b51c6dd1f6fc39e939590ba92276c0a86be60dfb6e06dcc35654d0c53549143c6e47d866c8c6598a5a74e5df286334a40a29ba94a721a55143d0374434d51841a516a9488a3583ecdd21d391543546e4965a71845d4f90819da0c56e54d4e49108682a0a3b0e07cdbf4a5a55153905154d4e491114793a42f (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group23 : Impossible (0x1000000000000000000000000004800000000100000000800400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5f6793ccf47b9f4f33c1e6783dcf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 68
  (branch 204
    (replay 9 7 15 0x13b8a3928a72c091f9f52172657d5cf72c6b421ea3ad61de2596043eacd96a7ca4204e487abf05cb20ad2720e95163d3b42bc1ec5b59b2d51e9f290b96d5857c74b5adb824435ae5982ac82422767485b4eeb566b4c39940d5c3250ada2eac0a8ee7835ad393a00f4af24169ca13b52772cf97e4874115b4e0d3a059fdab82e65087575996572b60d0eeb0207c84858131dab8ac1215fe058760d94464ca384e56d0eeafea3879d7f875ab8645b42425b5137743e4fa843ced043cb53e42f1278643e4484484509de0d3a264780f513089bbac9b029cb372cadad58076c8302a4ed583e55f56dad5ac34e738f90afb560f95d5dd4843b43bb329f2c08769210fa8fa8c66a9f250a06e888790f83e5138cd3905d56d82c82c7cb562720b69f2ad9daf3c7e10f4a42dacd8cd85d42b6ba9f656b565a9873e5dd04e50f3b44a44a417f57d13354e956c3560b6a72d5b025a9873e416ad5879c17582e198ce5907c9ab146414e41755b60b1b7056df39660d0cdc170cb562722d61753e55b3b5e78fc4a48a85d55b0ba9f62a8cd82dac0a7222656d756acb530e7cbbae890e1f22b65ad75275b9 (by decide +kernel))
    (branch 214
      (replay 8 8 14 0xc998f02828f149ba478b69b93a460464c6ad5b69c4fe964af1ce0e7b2632643dab9dda731c40a45290ada2da7388a60569d39101b9e0fcb56e7c2ea395a2291156ad031390e964c8148159315e1f51b90fca4274c06d38df9028d33a5932b4515b5b71f31d24b29c8b68e915b1813e58764c1aad5ad70c81f21f2c9a06a68485815ac0f91baafb060a23a21029ba3e45121e0d5b45b43a2c9986103744dcc1a4f81f26a8e90c9abe32669a8a4f84a5830b5abe129375835b50f8653909ca8a302629dd05b56b0e78eec1b0220369c7e47e5a7775ab90c51451539016a479aac0ad70ca8e2b62295b48a4e964db779c69444c81a8a1b906a98b28811ef9b7e06a83e5f957e658c5aba2d814548a440d4560d7f (by decide +kernel))
      (branch 314
        (replay 8 10 13 0x18135515534fab5629ae884556d0f95d42654a5815adb9072dd19646e4482a3ba31482066ab562d6e88f98534e5b563eb730ca720819f2c3830328824ebabe620d945a75ad5f6fc25169cf91453a46b20d23f6e4286290dcc170f87d46fd293a2d580dfbe6baad6d5b730c86dda706de0b834fab261bf252745ab86429b288db86dcd510cb562b6db90e74b7edccce34e3a221d7447446fe0d27ce714d98cfb099b7243234a2198141aaa6ad634a6e8768f9f64321ab3a4302a28515ab21d1f6e50357e434e427229ad5b721dac18ef219129744d29ba06a9f22eae5b5674443614d515290b53e4ed6e4c543de7 (by decide +kernel))
        (replay 9 10 16 0x36f058eecef228dc85d5b90f961d0fa34484e8cfa4ce41643a40a6e60b80e59267219964482d58999db01b9623d20541746c1a2db1485add18667d120b7332a721dd01cb44d4d6adb99de4502eb21ceeb689c9758fcd282056acb504a5139661d5b63d1a59167d27d1bfa6c482c09059dd6e691994452d588a5ab3726387749fc0ef484af1ecc76ae0b1ce1936ace78d58ad8745936ac7b82da70965d18346ac6e46e60d27d0cc060745276e60d0865ab9643572c843a061ab98c34ad5cb23dc7ae5c169c85ac3e5a731c0c1ceed3c069c8dcc320f960c1f20374db80d6d5acc71d134e81b5705a1e1a76ac37ed39d63a43ac34eb6b36dcb6f4695a1da2527d8744fb4e4372b58b59ba8781d250a4e35681857cf91291f2e88836051b70fb40e036fd390b68272b5a9a375274a46050c84eb727ca1e3720ba9f6878c188653964cc76fe1f354372ba90287c87c9f6568dd8344e427314cb224216b4a6291443e44eb72b69d654a302432bacfa41a22b8360b08356b3ee430d58641ab82cb517531db94e405d5cb9ddab8644b31585d5ab8660b043276a52b580509b6c09f26aa061b93e42d69090c8d5b727c8a62521033e4d2b271f81f676a52302272b68c9aea7c8c663c8613bccadca0b102c8a20731c330da1eeebce32656c3721d13e4d55d47448a5a5834ed06e55b0c4834c704b2baa26dc9199bf8341dc372ad8621d26e4c787cd5181372cda9a0dc9d22721865a830c630a6b56baa1e7c9aa0d29d221e181285d13e575102c62372d386e68d1b91b943c9190c2596e4918743960d330c611292847d0818c0986df9ba1033e441a6a9d23061f6115355033a432643d033755f0a3aea1da2724a4e91acdb2b463534c77757f (by decide +kernel)))))
  (branch 116
    (branch 14
      (replay 9 8 18 0x1471058a6a8e8f905947455390d380c3ab6309da6991e7cdb91153e40adc3aa2b7206aa264ea8a9da7ca8e1cb09d8fb56c44c40d215344161215360d355dd6adb909984ccfb454ed3e5395d428ad581a656a06cc8a281546e4912d48344b2d3b7256b3289857cad090b4e0244e7145ab0a69cea3a4e0ba9a6dc80dcc1a9395a578a2db818e7cbe617549d4701e4f90f92591446b57c515ad1dd4853940ced0e590ccca508cd8d584ecad34c51028e9169d376e41f25687e4ad485994555b199094ab6938534a114d2440f92845147749130d4d51e190a38d3b6e0c9c7ed681426aa2a32676c36afa060b54541ce0b54a47923ced3e53947d6d0308775752b2478514790515751e4b5154ed0eeaea0a211524ecd8a68dc8a248abf2b95a013e6395e3e4ad44c53429a6a94235606fcd51f93ed5f18633242dca2a05347d1ecad0565f91a5914a102847d3ed3b0a6a42dca2a1222842853b02b47d2b26a94561c49cdb8a681b690893b962888714527c396a69225782b8c102b8fa3c834e9495910c61285ab00f657a4256a765ba260a11451ad5f2193e62430680d705811e3192227e75534d68356dca9a8a92157d391990510ae1154e4630911b92b23e8f66ab0e819daad82b2d593b184514791dd1750ed6644ec6651369dcb01212dd5b1f4ed05d60b9654d6e61d0d39596e5b73157f (by decide +kernel))
      (replay 9 9 16 0xacc164f86aa7233223e9c9ba3321ac1292d56d21c1f6308948d625223e6e90e0c22063584a4b50fb374870bd391540e59f53f2cc942d5824ef396a15e1e72d4a14e423e029a4e898f67698adc92212218a016b875b923cd53e4ed4e40d5b7e4785abf8f228a28a3361b91449195d7f0b6b367e41860d24325169c9acb501038745590e19965b966426e3181e44307e6331f49b8c61f39649b82844fa26908f6dc86fcd50d31130a6a26e595e5b8a20af534b58372578455342054e54d3e51302d1cf1541b9904c70cc948c82dca8e28a2a358ba9f934e04e68d536331931f51f50ec433e42dad5b360c99aa7cbf2df90c914cce1b7a447763f9940b74e5ab19b6de8d09c9220babbaa3942f3821d57d21354082d39355038cd4d5fdb934a3563544a41295fcaf2dd456b48645b47c9f96ac0f96adcb83427609dbba482d3a72482b6ad733866ceec5615f6ac4e5dd1b766c20b66e0369e0d1e73e60614860b13b28e19965b9664ed56c1f26183084884855b184af44c452e786ac66d6b99db91442da0d59aa8191e3e428a356eea265bb7216d4842be5ba8ad68056d75834af1f47c8515132ddb9665a71292061b9184484454c71d61aa113354c72bc7d4eca3314ad (by decide +kernel)))
    (replay 8 10 13 0xd356db906e46e862a3e32611f1e5a540cc14e4ed16b0b591e26e438a615adc85a8b5c0a4ca013b06a4e8995eb58628154c32b53904ead616b1188f3c32b696a47a7229b02908a283149b83b3a8a685155b057a9a0a698ebfa8e0c74546e5450749f014d50db9ba16b3757f2190375ab8656d02d4f95b5b90753915b2d619b6049ba9a0f96acb5828ad586ac5331633535b90dca7212c9933b56b057d153544b29b9f263a9aee830c6e822690e194e60b5b5992b4a104e4616ac6e40e8284fb5fcc509c96a0ad9f6226618a689b8b544cdb1acad3e411e6186e54514d54a8f8ef3544e443d7f0d529a0e98a226372ad844db95b42bedcb020dca8a43c28ad58eeb02299860515136e55b15428a665b90c5605cb2bc8146e5b719972ca12b4ed24529 (by decide +kernel))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group24 : Impossible (0x1000000000000000000000020004000000000100000000800400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f3bc5f6793ccf47b9f4f33c1e6783dcf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 269
  (branch 68
    (replay 9 9 16 0xb6b4e4fa995cb04530bc8b338bf81b76fdb94e5a704ea175143729cb4f4dccad689166710eba236e0db840db769c2eaaf85b5a74e69b8fe0d56c4331fb970590cb9f2c90c879e773972086ddf9102c82d6935c334dccacc84ced3aea4821a787dcb7746fcdb87746dcef6e5a7085e1d905d15b472c16d3a5299f4dc8e7857d9351485c51499d6d69c276c1847ada6d8c6568e8c32064d7f6fe1722937215e1b91453a5a710364cad1456d6ddad11ec3a3cf0c922bf24ca3a30bc82cccc60dcba2ba847a5fda751c1d2d38878d3aea89b96ee8dc86fc57cef6e5a707ca062298f60b7456d0b6a727e45ac8153b1936e43a4fc830314cca16d8a428a3bd0f57e8d6e4ad31c8a440ab6825269ada579d2db81820914a4c33b4af27d746196b45ac36ea455b82c48746bce0836434e68d26b8f43a2f3902c3edcc8235afc8dc9cf120b7273c8f122a4236f1e83e6eeccb448f39a59043725d60b0e7cef20873e598f5d131e19666570d3aea1d2336898d5840d1318ca118739d6d10590f6943e4df869ceea430bb56768e88f90145217443ecf93ac69c759d215f1d70e8e88905bf69d6d6e5b71831b9306af81d6c9927454c18356bf95eada8a13b31c10f8a5391393f2c991486e434ce969c3547e4e964cad6dc515b5ad121bce45672e410db96b1f55d4f97e411596677066db76ae3d122a421cf6ae3d51410307580c6509aa4398ed59f2af816d6de0ba35b95d619666b1 (by decide +kernel))
    (replay 9 10 17 0x1f5033289d1adcc1a0d3cca5093284cadc8fa769d2ee882dcb0f3cb2186416818f38c39ce89879d131dcf96e473c72da7031ca118502b6e9d8618e884a5d1814ef06dd9b34c72ce744c3544e4086489f276a061290627685507d1d437209cb727c88676843821cf91aca124408f0a4186768319aa2194203a80770ed272bc7b28529374613ec043a2648a522292bc9f4f93a4516ac3f26e4e91752063a21756fda76e5b70304295d47446adcb4e45d48186fda76e5b7a24864485f96b4795b434a74814443adc9da74a421995b40fb9f4dc8285213a56d6ad295141ab3a4af0dd28441a7683e4ed4e434e3e4e90c308a59b3a4dd28440ad38949d209496a9c8f29dada5690c8fc873d998643b434e7d8e79f96656d914a108651e8ba8c98dbb32b6c8a7d9429d8272914a15d45b5290b6a527783babaa4274b728a90b864d6d6fc1ce9497501cb82e3f66c8701849121cd55b4af1a50489da7c836e769aa2da0aa7cb3243873866d991993ed6d4a4a11990b6a7236e4e43d284015e7da5263a42b695a9d824276a8a2fe2fe50aea2ea45464c396d3c169c88fcdfb4ecdada34e30e3f2acb5a13372c794ecb51b708aa72ba879d9900d396a3590f46ada9c9d219999413295ecc9d215e7c9da0d5a527c88368d3a418e3a4f95d56d074ada326105b6e57a4276a8a56b728984e46652183e431a2b2b95ab682429c9db14905a3d07cada298ba8a2814451adc9a63eaea9c8326dfbe62eaa390e88a641332439151dd485395b4ed3a5030743961cb85e6577406a9222893e84b346ba2dc83327d8c9c3a9cad629a521dd73c3ba89b9674b4e0482866656e6050e90fab729c9daba8748e8872d390819b6dbb4e1154a44dce916b094d1622ad6b4f2ba8f1f8e78e5b4e0e951ceb1cf1cb69c1d2a39d63cc3eb69460acabe45215957db75fc0e912945293b4ea2816ebfb4ead95ad687768910fcceaf89f4e969d75074c5 (by decide +kernel)))
  (branch 119
    (replay 8 8 16 0x1476e4af5d40a3b4f18b5618369db95b40c9c62b6c5634e04a5453556d6ac2b69bc0b1f83b440c4a5b95b55b0afa0615edcb26dfb6e05b4e96ac1da1830c93716d85dbf39e6ab260e8c0a044c62769836fc2db15abed58102b5718b6e0486314e48344e41da6083b149d2dfc86b6ab6d3b5a21f9041ce22aafca247a4e4ad69409650cb56c09126e886416d82c4e4fb2bd5b1ab40db700819a72ba4182e2b69de73148748acdb90eabe0dc9daba98a44ca243a864062b7248a7294825982c1a7815ab3ae2b95c5b435ac983b528c56d3cae1aa24289a06db90f8d58206afb26f398ef991256c7e11e942d5860e1903ad6b6ad6d605cf23d30630e1cee7c32e5b322526fc2be664f9ab63967cc6e55f18eba8df82bf0eb6e11321ee5b32bac1a76837e899ce1036ac3e6d5ab6a286a82b64eb32455590c1b961034855b514c56b57f (by decide +kernel))
    (branch 299
      (branch 191
        (replay 8 8 12 0x26e3f2d383a575664081ba30682d68187c8a6d58f6cc9ba056d592d4f96b410328e449f21f2252a28a28354f95d4890ba894a8ad38d6768147225753e451c3e56b1295142242260d040c356eea1e6a9127caea7691e1dd44c1296aced5141bf34cd528a2421ce15a9dabe44810c9a66aa42242449da818fa748760a285a9821b61aa7caea7684a545129206ad863840c49d47224d50dc8f63330682a8142319aa449f276aea56a260f928a56828a28a0e5bbad391e8ac62818454d51f222aac894a8a899da748298a11590dbc62159305132248f028a7230836f18a060cd94235aa3b561456fe0d44ce90a3a26175745ab1d1302ee885c69de71ec206afb9ecc8629596b4b53741d (by decide +kernel))
        (branch 204
          (replay 9 10 15 0x6a94213928472c3ced5986314e90f56d0b59423a212220651986629ba1150f3b72899d21756dd5b0818e71b944ce90284553e4050a266a8285133e56d0e8a2720a52ad85b5209f637203e41f1447b4dce9315a706e8914a486448440c144454614ecc55b4e928cad1159ab1038fcf91ab1a72d60f9266d5a071f81f289c7e06ae3f44d6d40db77446adcf0eb139106ba2c0839d6d284f907caea0ad3e5ad3ec2b4e972c89022a7c92923c7d81841cb3e4c70f4b53a4a10244ed3ec8646de0d018ef39da7c9cb6e4e92b440c27294830831c6e5032d43d3a46e46e4396d38aa7c9f6508ee8e8a8e3a3069ba051db9285dd0eeb721dd6e6193a428ee88c9b6e3727e43e4fb048a7209cc3a89c82948dc9d2d387d8dc9d213e2761aa2266e9427da5251ada1756dc6e46e4e969d452b55b05a9ce2ea7683b416e2896a7c9aa0d53e41a6489da0f39aa7c87c9213b4ad2841a75d5391ce02b631942103744513e5750f96b4d512cabe13957d450d38488aa7c8b5a5921957d215d4ed3ec40c1f70c840e192853939e0ad1da9c85ac6acf98652172ce9081b9e003b50f23d3979d6b6ac15f4e56b865d18340f3ad6e886dd9b285ab874dd2243b072d47372b68e78e781f2e89dd69c356d39cf2d63d355930ee8dc8ee8695dd2d4775b92241ad1a5775d12d4dd6055f13babe39ec98adb7206e4f94a4910e7069b6e6a83727c9227d8819ba47ba2b6a7218111fa26604b57443bae890683cee8b4eeeb26dc89660b10f79c3ba374896046dc6ddb964c0a3bf3159f20a13e46e481844c145033e4d5225d169d5f5d41d (by decide +kernel))
          (replay 7 9 12 0x252d580df9dae8b56b6a1e21d77464c0f96e61d774af0afba20dcc86e8876844c52dfad63a201baeeabf21ad6dfb4eb6a8e22b064e598ae315b469c094a8a6aadad58d38baa6f02c7e076a26206226dcadaad857d0308795edcb26dfb6e0e896ac994502d6c9a7251c3545ac40b188adb7f06a7251cdb5b4e7069d5b128a2943c0749b6d39b78c41f349e2943c5116b0adb7e16b56ceb834fb6ad6d2bdad (by decide +kernel))))
      (replay 8 8 13 0x1b6028ad5a52e8ada6a8c990ca061a740ceb0c0b060b569c13adf869d470e898b28c7f188452dcb4f22adb21b5a0b6c7edb848aa3b5ae784569cb4e35b1f851da70891a73e494ad6040d935b63f6ddd105b49641e757d6d774a16ac081bbb1ebf2c0a8ee7c862d6514103284f910321711e942dbc32d5ada2d64ce0f9745a75d473c99c9cb5621d4a2e8b4eb6bbae5b32074b56ba81d28ac7e0a3ba27c96ae58605cf36e6e88183ba449f2af81d26dc8656d456b57f (by decide +kernel)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group25 : Impossible (0x1000000000000000000000000004000000000100000000800400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf079be1f3bc5f6793ccf47b9f4f33c1e6783dcf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 191
  (branch 299
    (branch 173
      (replay 6 7 9 0xd29ce1135d5dd0dd056503534d29db1481e744e050e999619081a4256406aa5274a2640d458760d06de1953448413944dd153433289bba0ed4e55979db9 (by decide +kernel))
      (branch 53
        (replay 8 8 12 0xb51290a29593043e5750744a428aafb361121b67c8774db4a48f01b64e9ce7c8cc929183094b26738a2182cdabe0e95a7682887c95a276396d5890b0e28a5b9da748a68ba816a9a1f22423e5391455341d1d10cc9f2ee8a6ad60c737e7c87c861922ee8a689ba8acdabe036c8f284f9036c3b3e4510f90cc90e488df9dd0665813e4e71443729cb36af83a569da0512241b9244512b418e3e421d964890b5cb03e6e5a4ecd8332dcbba4895a1b914439c45473d2766c332dc844ce71449157c53559074ed3a4fb (by decide +kernel))
        (replay 9 10 14 0x31c4a5a70699ce1cb69c7b8fc5313b021cdb6ada70ccb3628d5f11509d535590741b913d4d03a8ae2423083a15921c4889c9a70dca521814e4a357c53559074533ec29a2054e41ce6a8f648b7220b72c1e85355949c1866aaea0570db49d590d55d45642b2219b6105b96dc87385789ec08f61783a6281a6d386e61d1b91b73740b534ef05d4ad6640b51e8acb6ea68ee5083cf0c8a2c3b0689c9028df86395e43922dc8488396219ce438f39cf0af13c564355751931810a3b3657abe5642f0747b31460c1ceb5b560b5c166abce41657db71592294a42b2d5b6e1a777447b05a9ae5d1209db56834ed04ed475d5dd664a18fc774df88a8f930c416454d50d6a9ab589487cb360a622a0f960547040dcb51da71ecd557cad0e8b4e34eee8a6a1e2331ad5350f5ac66cee8e5aea37e0babe6dfb028a82a8770f60e934c512bd5f0ec7cc6fccca8e33245482ccc882dab69ce772c3e4147355814ec13b8ad9301ce319da81b9607603b3b4611f34ccaf36d5f0e91031034e54d5641d23c3ce6a8c1a9a0dfc0aa686a95979c2f0d5181534c514d03104395e6380c5a70bd5f14d66c535590f4372326a69aaba86acd51ab1835356b07495e5355949c28ad386e4d553410c8c36ad1351ddd0f91ad5356b018d0f2dc738a6a8a1f229ad3830ced6dd0306b619093be718b02396dca2a2423e44a4998f228a3b4612bd5f0ec37e1f377443a8983e61d3b5cb6ada71b7102b721bad3d12a686a899a061ab3baf387752935af99da0b560472db94541291e4ed1ad2ea3330e894bba288748a68dc8f2073d273a5ab514ed66caf57c1d276843ae59ad4e54d5641d3ec89 (by decide +kernel))))
    (replay 8 9 14 0x6b54706b5473751306e4d55d47e4355816b42297cce5c62a69de0fb08a8c25a86e4911451cb30cb5064db92bc15e488f22a8e78835bf7cc44dcb0911031393963c96a2a8d6479da0b53e43545ac664b53e48f08a9aa3e4e90e707c95a748d63b869527372037e449d2768dca2a484d50534ed4e46e515565030356f99cee5825249df385c79da76fc6ac372ad8d3b56f391486ae7f7446ad4773c1ab33635a1e3ce356f99cee598a11217569c7460d3b469469cdcb962063726d881a1edba9a50a2606e4d55d5069da1ba454a283e5e722a396272aca4ec0b5a04861d3b4d2c52081c3ae8840db78660d1b7079dcb745936e54d3ecef8fc1f60dc8f63087c9f65a9da0dc92228a3966196a043b72578774911e4553b48f1b70dc9f21aa0527c91e20d6dc2bea3874a3d535cb225131de33 (by decide +kernel)))
  (branch 281
    (branch 204
      (replay 9 9 16 0x16d09d1540f92bc51c3b48730d6d03a4ed6e43a44a4d547c374910f3b720b6b566e9f61cb3a51f30c611ec089b72489d20913a51f050a7224227261844db9244e90a116d04856d4e4c303edb93b4913a51f1ec8f034e1e73ec091874fb30dab3b4dd121103242479069ba0af6dc0f466c5149d135b47b04885b9862be6a96a0910dc85e619da2741d20d1f52448a89d1445d41f5604ed37428c834dd1cb1cb6dd135b45518c890ee80bab56e785aee8ba88a9595b45516d28e73df31b98165905541a1755b4834dd0bc2262756d5661d056ca1864d38c0b9e40a73df303548643565ac3b1fabedc851c910a10d3aeaee91209cb570cab27dbce438c61d23bb028242c0b562176adcf23f1cf66d6d1dd396564e7be60dcbceeec0b2c81213edf366c1ab2246dd5b7446dc64c9056b745cb83451c44836e61c638fca1081bce10344c439123e61dd865e709f2064495e56b730e8f630219b605b70c9b6edc83ba898f3aeae59cf28c1dd8adb91750c09aaf38a2dcb73e1916d2ea396776197cc1d11370adabedbc32e5c1611fb26af84a55f72c775a77ce3d1e709bb2628ef3ba302b560a3b26e587387b05b5dd69c6ad753ec3a43a85d5471ec1a572d8301d64357c9fda76acfb64c5d436f0ec1a2ea5666756df31470c0a431cf35593864486af874a8f02bce9383b2b80adb369dadae583eaa3b560e8a52132cb2e789b807da066ab6e7cba20ec32b6b970581b9945752b46047743ba1dd2851f44e3f07ca8e72ce96e56d79c77 (by decide +kernel))
      (replay 8 8 15 0x27dbf9d5ab49c374c747c356e8a8a08c5ab7456d02eb28b56eecea8782298163f6ac0ba9f2d5c3adf84564871fb56e8805361944d756ad936fc5144e8744d547c5144e8372514ed3a51f23c3e43721f30cba2ee8d58b58e8b565781f2639939dc302c9a8a0453219ba9cba23a30cc2edf9da448773aa8e118a3e0b6abf18c0adf820595e773e41da4dc3567cadb0ec7e03a42bc3a51f95ced2db0ec0adfa8edb821d4e56d2d43ba289d20d5a730ca673f22316e407dc3a73c9b9db0cb7f44cae05a821f0caea63b563f2d39f21454e4e99d5cb (by decide +kernel)))
    (replay 7 9 12 0x1213b4d5c3a578372ba9f2b68749031209a76e45d5213e5471272421127c9218ba9ad64c35a11f2d6dcccec9a4e63840ad6b262da10fc0b15b5a72c2da6b5b999d2720d17535ac9829abab733398ed3837274ada21d5b50307ccdd4841a76fdb93a4fb515390eebf219390c90d6b85c205945d17cc72c904904482b6ad6449f57460d1a72514e43bb0ebe60dbc3af38355b70dba06b685d48653979ddd6ae0b6e599 (by decide +kernel))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group26 : Impossible (0x1000000000000000000000000004800000000100000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5f6793ccf47b9f4fb3c1e6783dcf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 68
  (branch 143
    (branch 156
      (branch 204
        (replay 7 8 12 0x1843964a56b6ac39651d6b1ad0e79baaf819b1de0b86c1cb5ad5f56d6d3e52125123357cc3903001e98b0591eb69f56acd6ad60b58a3851d6b3156d66e592334eafab02e88073ab6b5c7f0587c83e6a3ad67698a15b7443141593b4fb1427483561f6eea8e40ced7456b21db9 (by decide +kernel))
        (replay 9 10 14 0x2d66e86e83ecb53bc510c3887a4e769821d237221e609daa28ba8604dd066d5b5d4e953415b8a67d1818140d3b56ad96abab7e020d56cb582d036ac1cb0c2e8cb23a314b4eb5a52452127604dd34a0d3b6ea6b722d61b98660b30c4320dbc8b0cb2705c1a0f91ddcb05a9f236e3e47d60d16b1f505b6297d50f6fd473743541ab5ad470b5a520610b4d530c533163305a9f20b53b48642d4356769aab590e043a425a8a27781f6e98d698616b4a5478a424ec08814909f261861d3ab0306887df3087b56b598751e1937435414d6e58721d1155346e4485028eb6ac775ac533148f0bab4a0d56ac1dd41b22c0ad6c320adadad58d3a171bf0416adb0ebac32db850882cfaab6bab56a6b7274c363a61ba0e96fc74dd1865750eeb262190835f30dd1461b49d935b4c3a060fb3a46b47cdbf05164349d9331c28ac08a2a4ee5a6606e4fb6fd2729a1da37e354eea9a6187d86fcfb31c1d30298a2316fc30cc501aa48b7e74a4e1d27c9db0681ad0319da5198e7cb0e24e2bc66c3e4ed2d41d26dcc7066dbf1b95d4c72d46b39628adaad8b68d5869d135d55b0a284890c9d230d6d56d8751c0aa0c5604916ac03eced6ac533140d5a425aada6eba20f96ac1da0b530dbf076c533abe6bab7203acc37cc7d044c16ef9b7e3d8c3374186074a06b68c21298a4510b4872d45b413e93c0a0a39bab682338c5277ce0536c28e0cd9db0ca756fdf35d4553546b435ae88534af6060d0dd0374ed1d619043d333b5b95d40c523d2706ea8e0c549d6d24416d30cdd0cdaeaad80dd57d275b48f03db4e94a420ea0e5b4e15ec0a06326085e1b3b4dd5b50f49c1dd375753ec872d4c75ade7 (by decide +kernel)))
      (replay 9 8 18 0x1bf3b5f95d4f90baad6cc8534cca522d6482938ef23129a6e9f287831ddd0c2114aeb3e92214d3e50f0e90dcaea7c8dc87c8acba22423e4c531c7507c874b7e40aadaea1d2b587c8a29d24887c8d343c3d79c1873e5dd21d0f9354057d0356e3f8ac5d416b485758361d315d107c83a5596b56b6e5999446043031583a4fb83428a266514af83464e1d2dc3d03560d5342dd5b0e90c1332b587483a56b82c1d35d431d4d5ae2b79c51428ad5a9a326cc84781dc2d037453154750f40dd31d6b1b90e91995acc30f46b79e0d57d2707cd936fdb71451456ac4cd8105154d4cc5acb740c1758354d031e413e464d4556c0a69f306be620d5d43e494ad61baccb561752bc3a2ba83e575064cf95d54d5adab37e121aea302a6ad71587485358114d0e95b5753e43a43a4f91ae0d396f3abe9381f2c9b7edb9221b987c6e4f387c9e7535870e905352902dcdb31c759f29387d5994544a44167d52957c11553443715ada6187d8915754a473d9949df340c073a42d587c9d24789381273a5f379d9b4a5133b43041f33e58102dc8f30c2b81f693a524381e4fb1f24fb56489aab5a8e0dcad66a98307c9aa1ab5ac3558323cef0ba96b1458346acdb85b55f79e058c40dfad67687afa9ba1f21455d414d4d05ad29534c32bcc543e19 (by decide +kernel)))
    (branch 173
      (branch 129
        (replay 9 8 15 0x4a474c1dae5a4e9c829b0c83a5290db74c5157d6d01296ae0d1467f35a3a23a2252e98a2cdafe073be61ab1598c52785d7f040647a52b68057a8b0e9db0181da57a8ad58ba8568ef80c2592bd21b565aada93896415a509a6e896d64c5142177754d64c28ad5aea0dd1dd535aba757f66c1da1db0e887529436d58638a31750bac06778db89db564790e08a63f3a43ce49c8790dab2d56d69c83440706cb24828646dc6dc8f3542844ec8f3e6650336a2c521ded5adaf3b262b20ba96e50a520c30c29c9aa1aa27214515d213b4129284ed1ab0a308991e488aa6aa9a0e8a288a60d1224e8836194529c9ba36e49c0e98ce1d101889c86915273b47d1a5048c3a0d51f64517534b19a4ea6814539252a295abfabedf921879e0d1d182da71995fc56439e11e37250a72b6a8e1756fc35accb720834ad484374ef04cf0695a51e1b082cad4e4515b57513907c95a19386cd3095e3f2b43a21de914772b43bd4786d6d5d4b56ad2766c1aa093b3706a72c988a89994713bc32121864e94e420d966411dd8f4515b59903bb5669c1cf5b5ab06fd135b5a72b410e4cc3a2f9b32d581de2aa526fc3728c47d1d22311f4372629d293bbad3a7201ac8f49e670e7b4e1ba3bc49d216ad9951d7557d6b1b703e51317f72d395641f67c83e575744cc93a0a25b43ac3ad332b21395d4f98865993a53b45417523d471ad0875b9454871451331c1427c8a39d61f21391d69dc3a8a83bc1b71448f3e56d0915651335587 (by decide +kernel))
        (replay 9 9 16 0x30ced834ad1291f42d61863ea52a681ed5f09cc0a1dabab3637e61a8a3ba1f21d15d54566ca149c4e43e4374d305ae593e5992b42529c83b47b5fc3b5991f41395add1534272288375393a6665755153b033293a430c834aac8b695e1299642dae5986939de21949c2430c8514b715939ced874fb0b69de14d5143ba7694d49cfb914a10a110c8fc83e4ed6ae1d0ee9da53645284fb4ec15a7383969395e02aa4eee828b0ec16a69421ab3e606aaea93ad69486de1d3f27cc7e487cbfa8e029d2309f62310af5353316d0f915961c332cd8f934caf06656b66c3e58739d273bdb945494482d6d019b8fe299f5271a721b7d443e76be6db84e41427cb32cdad6ba8ac83a5396fc3b411e288a15b4f961c0f9076c533ea4e0f995a748c3101b36127904f93b5b75d44e4139514e96fc69c18e9cada7cb0e01f263c1acda4e22a10d899c06d3bce93b320f9021df33bcc74e5875acaf034d2707c9a6ba82dc510c521cb54e4244355393041daba84557f063a9a29ab586a8d38c9b3694aea939d23083965ba2a2720b5d170582ea73d151a528ac3caf15afe7784a5b90c72d65b5dd20d36e13936c1f6ba96edf8488639b6b5b361da1293b43b09cafe61d5904386e8ea9c8bf8ee863ad66fc872dd9b30d272bc2727383badf9d216b834b7080dd169e5702bd4d2dc0af745a795ce749c2727384e436ef397f5d4b70bfa2a638638f9a72b5a8e015f2c9f2baba26e472cc984f8c6998308948ea1ba1b934d4d4e4fb102933c362734ea9a272b58dc81aaa686fc872b4913e5752dd2766c1a73bc7d24228a79c39c1dedfd3abf82da47bbaa390ec3942d58748d30c395e29a61dcb4540c323c2bc3a4d398e5bc6239c34e9cb367780e934d2121c1335fc1a6909332b5b769c2da5685a84ccad72d1539d5f028a3e48f61cc706ac5167d23d8702dd4561d1505b4e961db734d474ed13 (by decide +kernel)))
      (branch 137
        (replay 9 8 16 0x2727c849de70818c640a7747744cc22a94bba568c719b02a686fd9b06fced1d34847d4ec3e407d6fd7549c6ddb95341f34a5bf0a11d30769d2dfa429da8a14d4541bf40a7da9a29a0c615e4391488aa9a4e95a769220f999995c74db74a52119b0c9c6609118d8740c5356b0f38c3bbaba96a7cb02af8cc860a2a1156054d06aba2115604455ad5355f08ab5677435622a9cb4e6b54d4ed59139041a8c548bbad3a4ea683e68a8998835277cd754a437e94a8aaf8d5894ad60dbb7ed3abe14541a87b0e9d81f2fca8e9dc28a49cd5193416ba857d930af9863723aa66a6b6e12949c0d587769d2949d4d1ab2671dc06d9ba3bba243818ac08d38eeb5a9aa38b5906b0e4b230e4fb1fb6e1876de6351d3b4e451461c69c73c7740c4cc37ebac32dbabe18326611549dab53457c768302c9b7e93a8ad6861ddd1d16dc32632705c2e1a740c356a3a4edbb5b318748a39f22be396d59219338d5873d4d69e3f1dd475ac28ecd8206cda52e8a6633629aeeb064b2259535cb06ae8d49e650afa060774db57e034ed211290d596b4a5b918451ac4ad86c32693814466c43cbaa52d3a4ea687c89085ad06a4e1e822b39694a4eba872d29514910b586298323d2905a881ad6949aa87c322ea1f234e0d343d6b08f1273745acc536e57a52c0819b6fd291dc0ed40d93040d814a53349d452b55f17505aa53148c08d58779d29cb0e1ab2d47c80ee5a9f21ab39c21e638ee93aea20331c4f80a2c09f287a72b5a8ef38dc8a2864ce91aa30c320e9184266afa421aa3e4354484f923dd19643e43e42be206a3ad643bce1293e5d190451c61caf839f0c8ee89c9756ae59744e588187c88790e9cbcea3ad60d5a8eba84e4c12423aa670591e90e8a38d50d51ba47a47a776572431e78ad1e88154507ca8ed5c171f95a47c1b2c851cf902d732a8e7c85ad47051d5f5aceb6e5e70a3ad628e28e2d63b8245756acb53e5d1904516656d (by decide +kernel))
        (replay 0 2 0 0x0 (by decide +kernel)))))
  (branch 116
    (replay 9 10 15 0x28a426287690d0b5b569b8948948c393901aaafc3301c62dc9da06ad5f4842be90afe0a2315393b60d08c5a71ce9cbbaad95e03b48693766e435ac3046988996a0899a6ad90196a61b7e13757c0f90c36fced6e421c3724dced4360d08f7740f90876fced6e4ee84386e49b9da86c1a57866cc333202190e26e869db06876845774a156dab08983b5214dd5f09ba5225230e16b87cc309dad616b7cdbf57db93b425230e30e2bef9a8e13b3053910cbe718b7276c1a0fab56835291870c10fab562315ad2951d5f07dad67d4cc986dcbbaad8fa93816b82c90986dc87e461c34ead889986dfb72ba88985ac86c0a372baab69c8081ab6768ad840c36e89abead9a690aeadc87d87755f56cb5869d5f2d641a3ce26eb5b72eeaea948fa93a9a13b13b2dd291754dc10c869e031a7836314e57507d5211131134ecc55d5876e440c6b57f1a70d5a0634e5b9993b5754a55b51439c30c39c285ab49cef0cca522763148a8cd96b4a5b916b082db95ad27085e1b0dca2adb8a2c3866439694a42b598322912116a3088a691a348a67d229066d6b49c80cc3b6edccb2066d278354d093b72f38fcb332b8a2af91e818618619b60c38f2579d61f21d618336c876acef0db914b26778a2bce09f3e58740d37062866caf19912756ca10484dd57c8a8dfb6e9d9da29a35adf86fd5f5ad034a43b42d4332939db06920818dab8347912702d1e4332cd8d6509f20336f3abe5181a6adaeaa2857d9b1e76acb569c18a438629f2c382bead83370c942a3aea15f37e2bea6aea1754632c81aca10f5473e41f26285d54d34d395adb944d6d (by decide +kernel))
    (replay 9 10 15 0x20669a1aad98221a1822d4356596e4c51e72654544cb18b3603cf18c66af96a5adb90dfcca17518145466d6d74659066e5903ec8154d49e592da478ab0c90285b581865ad48439690c1f66182188a9f66a8fad582eb0e8b697f6fe6543241a37e5fe1d02ea7dad721906a1d69ddd0c0ada16b3bd330a2b561152b7029b7274fb66e597445b43b5f509dca2c3aadb5617f6ac2036ad135d5e70ad91890594766d1307cc8287aea14d6044b3058996411136fde75d5ab5adb90c0be616a3ea2b67da72d585347b01ac29aad88681849d933742d51416d6fc48702c3332829b21906b4eee8629aa2264168a67d14d2da4eb372cb02e886183ed7536c2d59b14d0b5081aeaa2ab6768864f3cca14d3e5395adb9a745b4115ab6417068aa7caea28a1f24b21f2d5ad6ba83e60d20d965b99043363a6dbc0a1475d40fb8cd9b9643b44dd21adad5ad70cb32508515b711485b54540d4d6ac744315d304dd7f49c1aae98e98665a72dd7556cfb03e5d307451574c4328aa6e7dabec0c0a1f60f6288878fb060db931c513e42eadc857c511862be6d8d60d3abedc864cb51a64e9aae980dc8a2638db4e46b1b903dbe71487d5ab1030dcaea7d8dc86e4fb514611554d0939f60fb515ad01ecaf3ba81849cfb6e4614e4ed05d5b927407b14630a4e1b91b999629081a4e9cbce10323c10e819de1b76e464c5b4dcc3a81a26a29da6aab6df8d58d38cdb7e1209f68987c9d1285ab49c49d06a6e0d310f4dcef0d5a63050ba67ca8e057a4eba881abeada26b68dc83ce89b028c66502298a115102a4ead9f69ccb2102b570c8ee879c9d3142846ac50b2607751351d15605399669d5356b24529 (by decide +kernel))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group27 : Impossible (0x1000000000000000000000000004000000000100000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f3bc5f6793ccf47b9f4fb3c1e6783dcf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 173
  (branch 162
    (replay 8 8 13 0x1b921a69443444c897445b42742bef9843edbc6273c372db86de3157ce791e1d21471edd306e5d16dce7834c9d1757455f23e3f3ed138143740baa261de939aadc93a01472de1d3ed751e406995edc83ed3908195e93ada76922e8b7e948336939428343a250869ce79d29dada272252748d38f9b4a5a851cd31f50d3abe3ec7d503a75b912921b034e5ba8e47a2618318b7306aea07d98e49d391270513a5ad5b5bf069d132bc2da77ba63a41f64dc514ec1a741aa391e3edb961d21 (by decide +kernel))
    (branch 182
      (replay 9 8 15 0x8a809f374fb17535513074a0657b4e69b7e0babce769210baa0639c0babceb5b72939f203b4e89aa509f28a48641f29c86d890a723759b0cc86652779d6b354a108a9da089b4e13921c793b48341b635b4ee89f248a527d89c82d487473d274e50379c1130c869839eeeb566183e466ca103088633650a767d8d58b5b328198e94a4274abe011289a72f3b7e36e0dba4e0dd31cfb5d5d1069b566b4121cef3eb7edbb4e1934e407da5293b5690bce3ce61c40cdc87c8db8dc87c87c8d706946949f6e883e5132190d528461cf93edcb6655f040c4a434d132bda76fc6fc0f93547daeae88462dbcee44c43a6b5ab0c72773b5b71446b436f0ea2ac3b4e1131473edbf1216b44e4d579c3a3029058dbb26c3b32af83a25951c8a48a53930e10fa72274d31e5bf1990f96e417540d27242308cc8fc8cd932c8216b5d6314a5a7051d39376293ec22a2721b9284873542eadca52d38865cb664e957e1b8fc61c36c5d437edbb0e819da0a257cc501e5213e45ac1475ad5f6643e430c6aa520ba91edf8a320b1a651da73a61b454fb4dc34eba890837e9c9aa94abe0c3b4eb5869d8717579dbf6e4069db78fdbf74440a6e57586c1136dda70e9b4eb5b329d82d6d39d602ab4edc830c18c87354911d10dc9430d84a5d137461129081a73148069a731491ed3b7211528efcb5a28b7e27213e36e618332309d219926ecd9427da420af69c1936ddd10fb0b595e9bb4f1f83a25095f0ba2aafb560dcbe65a82299646e5158fdbf0dbb7239f2c890ce5ad67dc32ba847e0baa3f8a643965b78743730ea2a0dcc3a8aba6d383540e7ad72cc164ecf95d443adf85ada720b8660d4e44e40d3b6f45a0d6fc746195d5b92291217e5ad86c1b94a41034e5d13b5bf09c903485ad0af07690e61d39355e71e4ef (by decide +kernel))
      (replay 9 10 15 0xc54342be7da2a1d643a8a8284f91bf834ef6ac0c14353904a5b73b5210fb09496b4842527dc1a77b562420fb4a41290d3864ef3b5212bd031f44543ed02b3241673c6642bf06b6f02839e6dda757ca3b7e578485b7069a42cc81f650a5222a1429480fb4a5a76dc28ee8be623151c28f19abe1d16fc1d0dfba277c3222636e61834d1351e05484ed1291b72fe432e584ef0eb6e2d60fb1edb9a75bf3b60d23130e1da61cfb26e20b1ab73c3a5bf40d47774af1f53b03547c942e886ddbf1292d424136dcb0509f27da8edc80ef6dc1dedb986dfb720bfb7edc8fa2421b7814bf869c1f626764da73bcd36ddbf10cb0e0fb8fd19b7ee5b725791886d9f21b61f32d46e9f2d582fe6a9d20dfb727da523e9427683e60525928d9043e47d62928d904550995d17ce314a466d0c894479d0d2bc132c3afab6e4a24523ada7a747d0af10cd3a3e84cecd95ef3c62695bf0f90f9129434129a350d8c430c3e61d07cc3b18b565781a6db82421edb7874c36fc26e8686de0537e7d95e2aba276c1a3ce37215f814a16ac482e8c360dfb570c83e6dfc3306b96014332bcedcabe03edb979c0fb6e5e707db7225294479c9d69e3f51c1dc73d034e55f5ad9977527 (by decide +kernel))))
  (replay 9 9 16 0x1330e94dc51477461cfb4e58306ac89864d380dd49cf92259926e0e9354868908eea2a604c55d40c51d228c7e3a21d2638749f260844ca10e928cfb0948e9061315154dd6d5ad470699b62524b2dc9f95d4302b587c80db30257be6b5b4eba86056b187048257be6b5b4eba8f21bf40c0eedf8c29d8948909d2a291e1e71ec3a46116b16b1750fcb970da2a18740d4769c770c0ad61153e46dda75d45ac3e46dda75d4790dbaea2d61bf40c7986c34edf8c29d8948909d2a291f1f887cdd16b22ad38462c087cb72948455a748514c3625236e6b4dd79c452253069ba2d6455a71291b735a6ebce3261938a4550a2a523f20d331d47455a786c6ac6acf90c39aadb8dc8dfa06d68ef1f89d8e92d6226f392088361d8fc69c7cb72ba9de7d8a2860899b6e9d8c084ecf92743b04ccaf69c1449d3140f96953b119b0272c6fc1199f2eeb7ec08c9b726d8c083e5dd0d2bba2a861dcb1f41bf7cddd0e58fb0e8f2d3861ccc8ee1876fd0f8cd3b5d43a44845d49d4a54544d7f0c0a520d38f2129274604b55fdbf13b1753056b4543a4768c0915028d471453b5acc54dd5f (by decide +kernel)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group28 : Impossible (0x1000000000000000000000000004000000000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5f6793cdf0799f4f33c1e6783dcf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 296
  (branch 144
    (replay 9 11 16 0x1ce1757759b05ccb75ac3e91996b05ac3a06123cfb44c76b97068d2bf201895e3f2519aa26e4cc29a43837464ddd0ed29edbc62cdc32064b4a0d53763183409d22a63aea08a8c157cdd1f55345d4a7b6ecd81151d60d14d36eeec62d39a6acba210c836cdd3b54700d27686eaeadbbba16b15b1cb1a5473b443206940cdd51ddd746596941f6b581f6b5a9e6e8b9bf30eb3250830423136df30305158c60534e0d10295b2196ac03b63f8343748348f5d5b77743ce8155b11315f37443276aeb06ba32cb4a2d60c923c7ca2601cec9a8eb5bba6e856bf30eb324624564323a32c9ba1994e44563a32c99256a2ad286657529a29a34e7c8a2b4a19b0dbc332cb4acc86fcfa8535d133293c1a1f228ad285ac5ad47695997751f37410f3754d00b9b4ef39baa69a67c89cb4a09c86e8768416879ba3491e56b36015f2bd475adb7866596959944e330cd9f235a534cca722311153bc664aca3e5087ca9abaafec09120c96dc16aafb9618e1dc36f2282d663873d5f3761d3b41cf5ad5f184ad66c1ad27635a3e9923081f2466e7abe047db791515324ad2451cb16b64c2beb581da438f67cb36d596a349b61da1151a4064d4f5ccc92b41b764d7303e605325cb6ae19915f914d205079d938c6196dc29ea6829b18b370c9b62313041ce6388f902b4e6d84632cc1a60aeaac866c2b5ab0e915a61df9914336ee82b706982e8880c73ae614f0c5266b5bba30ae5823e82cc1835d136c8643a5737e5b70769d274430ad38769d27d83a61903b4c1745a7053ddd27ce75cdab875992856d (by decide +kernel))
    (branch 192
      (branch 68
        (branch 134
          (replay 9 8 14 0x19922a17344c3560ea87a2abfc1a035689bba9060d0ed1f5b95346643bc23e77a2646261c1bf44d1511561405530d1553d9b1151bab5afe0690741ba768dca2a2aae6489aa22a66472c779998cc266d6a2905a8dd964d2a9e11557c35ae8b9604560d77cfb145b903762b40c4fb2cb7234b02b32bf84168a8266319f6898ef0e59dd82c2d44565931411518cfb44c778f622a22a7d8ef08ac1a3bd7f16b089a2a6a906b37228a2dc81bb15a061593a2c3b7234b02b32b982fe22a619aa115355bf1f41e79fd3eafe914cdb3250a720168f228a15f39c632d5b92313748c4610835598c441ae581a68c46d943069dedcc661dd1f96fd1506aa722be4fa6a97553cb50e9816a9cb566dc1a356ac86e5e71b90f3c1a9c8eab591888a879ddf17572ced6e5bf66c20b455391b93320308f61aa19b4e4af1a60d3143a705a31454ef1331f309cba2115b560f6219f66dc1a8a8d58d50e9a663d86a9750246da9e61b0ebf87759905514d07a5687754f2d433660de705159b57c6654f13a5a8a2dc86b4324324b5145b9106b72cc9de19b80ccc882cdfbba1dd6660d1bf047d3953ddd2d5b9229332120b7f06b7277840a29ac99596de31245664dd8cc372372cc922b9f06835706b32628354b518747ddd0dc813e2aa9e6a81ab53e0b6e41da2a9ab1f9921dd6e54d4557f5ccf9 (by decide +kernel))
          (replay 9 9 14 0x374d50d50d522a4e80b4d50fa86a9428787d46293e89aea489da15937428a6649dc320ccbbb0c83bf05bba514064e1982db97754f44cad325390454b56e48c4dd23123113914d994051d4f77413eef8766485a7db72628c20349aa2ea30a1e1aa332baa3e53447c3ba6da8e1aa2eaee9f566c13347c8142052450f05d4fb66d1f285738c5b73326e83556b1f566c1028db274fb8c5b7332031db969dd1040ab9bbad381392d5730d5c32dfbbadcbce1dd6e5992b43baa399b08149d8c5b7066e316de193321aa199354dd0354ed2318154f7742754d3146144e3307d57528c47c7d46fca7bba07751c6b55f864d52d413aa68dbc32664610b507a1392d42744e4af14d49d6b99c22a6ac7b09c86e47b53c6b1873742d057a9e1b961c36c3551305307aa7abe1690e22a0f40d536c3555f53ddd06e54757c15e8783b60d0dcb5616a515477751353d751a6593140d536db90ac8db69ccc9ba0dc9aacc918834cd53bc6e54d06a9da3725154d36d3343c13a3bd754542be7d8af9b64541032d55922a21e19b354b5a4e6dba21756e59947ca15fcf9 (by decide +kernel)))
        (replay 9 11 15 0x10f06ebba08a89f069aa8f9da22a2314560d12084565908ab56dfbbb06a9a1da1da0ae29ab9986155153550d0cc9ba0c9514914dcb3215f28adb86dd9b372cca1eb6828aee920b3662862a9a07d83515016aeec566286499b455994353913b08aa7272cb5034eba9b672d9b51c87ce5862bce3561dadbafea78306ee9aa2721b6051e0357ddd79c4e4ef0ec314274ef6dda71130db4dc454939de24ee5879ddd0939a73b4ef6dd9b5cc30eb5847cd50dba1e23e6db361b97e43546e5f95fda753c15f16b66c0f3b4f1f9877760d4e44540c2d59da089cee1dd4f0db27469355b95cd99026706c16a688a8d51b739752ada06dada9c9188f38a2b2653c1b66addd1a42170db87e77a36418359b0455dd1ecd55cc3bb228f383ce3566aa9f158a29b6ee8eebf2dcb328684342668f9f5246331453370c87d847de736ecd8775f5102bbb18b4e0a2ae6a7879c3ce8f96b18b370ca1e0c98342e63cecd8a682949d5f13b087a767790686ac6ae3f9660b3ed4f5fc0fb07d9468fbce0b5ae6dbb3687816a6fca3c1a4173191e0d53b5456ad6d6e43be36e0d5adaeec5706857c43235669e598fc6b5b56b6e5990cda3e4545341f539676c1a08fb7f06b6ecd8835148a6bbb18b4e879995640af5acb68c95ccfa82dd750f982d714a06b6a3e6a83ba64c6213e12729f18c32b6b6ecd843c406f3c1a24e0cdc567dbce815dd8c439699ddd7d445229aeec62acb4e17577421a077a4ebaa3e4e8a78ef3b68d106c524dc4dc31476a1e1de0ed5cc77a6686c666985684398a0c769ca281a661c873150f51c51c0a3c1a20731b4eba91e2061035cddd02d49f00b95a57a06cdabe8fadadc81aa4dc23e1e740c87ae6b583ceb5a0648687c16b6c324664673386dd7532602bc6953ddd8ae59835b9664db614f9 (by decide +kernel)))
      (replay 8 10 13 0x3d01eaea8182315ac6fc34b18ab6af9de1f561c8ac8c55b5ac1a55356b1ac964d29995cced834dd0dc8dd02d4ed8346e4d28c58cc898ccc0ab9aea9c81275b61d3540db21e2663c86aa8b14c6219b5d5f56141a58650f1150a293a76a1a21e1990a50d24440a37236d6d274454b68dc96d66433281b0a489aa6480c9ab64491f40c4cd0f145534057c16baa06629da0d514f0d556d5f3bc05d51f43cb710c0d2a06ad8c384555b5ac6b83424e8f841693bba15ea68d2bce81ae6db9da6e849d991b901e9855ad33199115614454090a79da1b953d991f513b8ad851a57582d6d304a1 (by decide +kernel))))
  (replay 7 12 10 0x14d133aea076ad6bac7eb984ec79d134a411366ddd3b46905d5a557c326d5876b7e0ed2b4694a440adb99b14d0d30dbbcf1fae6c9a8a149029028f3a26ee8c994d876290af9ab15b03b56b514fb8ae2904e415b7754569e2b8a63f0e5c660514fb6ac35674e0d95e29036ea29f628a89bbb19bcf02849c1f630b7e2726ac661218d55ce3344c53a53b1fc523ce1478cd13774ed80e59 (by decide +kernel)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certificate : Impossible (0x1000000000000000000000000004000000000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5f6793ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 128
  (branch 194
    (branch 119
      group0
      (branch 163
        group1
        (branch 229
          group2
          group3)))
    (branch 176
      group4
      (branch 167
        (branch 338
          group5
          group6)
        (branch 239
          group7
          group8))))
  (branch 176
    (branch 163
      (branch 20
        group9
        group10)
      (branch 185
        group11
        (branch 229
          group12
          (branch 306
            group13
            group14))))
    (branch 200
      (branch 194
        group15
        (branch 185
          (branch 14
            (branch 195
              group16
              (branch 223
                group17
                group18))
            (branch 68
              (branch 269
                group19
                (branch 119
                  group20
                  group21))
              group22))
          (branch 167
            (branch 239
              group23
              (branch 257
                group24
                group25))
            (branch 239
              group26
              group27))))
      group28)))

theorem checked : OMA.R_Green14_W_3_19_R3_H4_R1_H2_R1_H4_R1.H1 := by
  intro w first last support red154 blue230 color1 color2 color3 color4
  change Goal w
  by_contra avoid
  have hv : Valid w 0 (0x1000000000000000000000000004000000000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5f6793ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    constructor
    · intro x hx h
      have shape : ∀ i : Fin 349, (0x1000000000000000000000000004000000000000000000000400000000000000000000000000000000000001 : ℕ).testBit i.val = true →
          i.val = 0 ∨ i.val = 348 ∨ i.val = 154 ∨ i.val = 242 := by decide +kernel
      rcases shape ⟨x, hx⟩ (by simpa [AtBit, Bit] using h) with e | e | e | e
      · simpa [show x = 0 from e] using first
      · simpa [show x = 348 from e] using last
      · simpa [show x = 154 from e] using red154
      · simpa [show x = 242 from e] using color4
    · intro x hx h
      have shape : ∀ i : Fin 349, (0x799e0f33c1e6783ccf0799e1f33c5f6793ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 : ℕ).testBit i.val = true →
          i.val = 174 ∨ i.val = 230 ∨ i.val = 248 ∨ i.val = 212 ∨ i.val = 224 ∨
          (0 < i.val ∧ i.val < 348 ∧ (52286 : ℕ).testBit (i.val % 19) = false) := by decide +kernel
      rcases shape ⟨x, hx⟩ (by simpa [AtBit, Bit] using h) with e | e | e | e | e | ⟨pos, lt, off⟩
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
      · simpa [show x = 230 from e] using blue230
      · simpa [show x = 248 from e] using color1
      · simpa [show x = 212 from e] using color2
      · simpa [show x = 224 from e] using color3
      · cases hw : w x with
        | false => rfl
        | true => exact Bool.noConfusion ((support x pos lt hw).symm.trans off)
  exact certificate w avoid hv

end OMA.Green14Case242

theorem OMA.solution : OMA.R_Green14_W_3_19_R3_H4_R1_H2_R1_H4_R1.H1 := OMA.Green14Case242.checked
