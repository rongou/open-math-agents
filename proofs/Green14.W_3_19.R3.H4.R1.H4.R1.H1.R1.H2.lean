import OMAReductions.R_Green14_W_3_19_R3_H4_R1_H4_R1_H1_R1

/-!
# A branch of the W(3,19) upper bound

The search tree assigns colors to points on the 349-point board with residue
mask 52286. Each leaf is contradicted by propagation from red 3-term and blue
19-term arithmetic progressions.

Reference: Ahmed, Kullmann and Snevily, arXiv:1102.5433.
The kernel checker is adapted from @n1stal's merged proof of
Green14.W_3_19.R3.H4.R1.H1.R1.H1, which credits @nijv and @romius.
-/

namespace OMA.Green14Board52286CaseH2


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
  have := bit_low.mp ((tile_bit g (by decide +kernel : low 349 < 2^512) hj hhi).mp h)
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
    exact (tile_bit g (m := 1) (x := 0) (by decide +kernel) hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := diffuse_bit 9 _ _ (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (by decide +kernel : low 349 < 2^512) hj hx).mp mask)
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
set_option maxHeartbeats 0 in
private theorem boardClosed : Impossible (0x1000000000000000000000000000000000000000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
  have branchBlock0 : Impossible (0x1000000000000000000000000400000000100002000000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f33c5e6f87ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 176
      (replay 6 7 11 0x57c1272764fb6e87ad62be1d33ad0f24ec3ab62d6bf8cc8f39cb12730ee99c16054f0b9b6e1e786d991c10a7a064ec53ceb87d8117308196b7e61b61cef (by decide +kernel))
      (replay 8 8 11 0x3ee36e9991357c181705e71330d3c3674d6b6dcc39de1de1733bc47a3be8fc9f6dd0f2beb58c0857d031271454ed0f86c1d68792774c56494a1924e77b0ead82ea3e2cc8949451d6dbabe3a23ada544c6dc19934acd9b744c142949d6afa661276ac57db71ab6956b5fc85c9381b6d58eb57de70eb61c79ce70eb093abe818f3a1739dcb1f318115f27de73f2044e1717f79dab86dd10ef0f3a1740d5f2173ce8790b8eebce73b9621d79c4a61f42e86c5ac5d5737ddc131c11ea0644da585c90de71f90d5bce7e61b1e70778eb20719b0ef9b9a332605d33754f (by decide +kernel))
  have branchBlock1 : Impossible (0x1000000000000000000000000400000000100002000000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      (replay 7 6 11 0x43cb58ba922b3224e3f287843d993ad6b74c17387e457cda70af97f6642ff27b56fb8b597f17317f7ddc13970b8302b09452639161f0f98a28f2b08b995f64494c7e15f8a41751d6e09ab5cc8a45fc9b09b3ad5f3b5f70b09a75cc3eeacabe99b6e09496b865df3ee15b7744a45ad0f95b3e464bf221f24e6d8649363229d81d23247d21930ddd56db786c4528fd5b24f4869384a60d1b78a456cb58ae43239cb58c275882d9928a4a64574d87 (by decide +kernel))
      branchBlock0
  have branchBlock2 : Impossible (0x1000000000000000000000000000000000140002000000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f33c1e67c3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 232
      (replay 8 6 12 0x11f08cce9b0ea797f15f1873bc8fd7f79c3a673a1b2d65fd1f0bfc2e79cc38dbad6f8c3a2be61c40cfba9e5fc85cfba3e0888e744ddf0b5b6e85c77d878cc2d6dba1714f2fef3c3623e1031f6768cda22a7844476b3639d7f7dcc70ad934a9f198b98fb1ce3ad7f3ce0e71e73ed7f13330eb991f0b98e75fc72d4f23e75bee94c1a2522770d8af8998eb30e77ae62e63b46ad291d339c2be5cc31d0136c768479cf0d91153c77c5cca7c36bf849c39c63a22a797f14f1dec385cce58af8e786c88a9e17366c1cf069d6bfbce29e5fe177de3d (by decide +kernel))
      (replay 7 6 10 0x1df21b2fef3b9a11f4447de1912912953c4a5732231eb962be2d6192444aca26a78b590c8c986c5ac3e50cb0e53d810b5a1e3cea78efa1b61d3b0dbc328fab611f15f7dc86488a9e898a788f94f7cc2d653d81043e0b605877e55b515dd (by decide +kernel))
  have branchBlock3 : Impossible (0x1000000000000000000000000000000000100002000000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f33c1e67c3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 210
      branchBlock2
      (replay 8 8 14 0x1b730eadbba15b44411f56c865616dc44cad99b1d6d3b9afc88885cc8891494f09f3bd0379e191111cb2456641d65ad0f6dcb988f91161cef7e43f28789f15f18166d4f0f9a3e10f4454f17315f21e88ad614f452e6b022e6444432ef90c91174d8110cbe61733e434d117e61b61d5b0f891153d13775450a7b96744222f3847db71117041f653c89abe276778eb15b29e938a79131c124e77a22f3c3206da3e3adb71293a218e88bcf06888866d11865f973575 (by decide +kernel))
  have branchBlock4 : Impossible (0x1000000000000000000000000000000000100002000000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 250
      branchBlock1
      branchBlock3
  have branchBlock5 : Impossible (0x1000000000000000000000000000020000100008000000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      (replay 8 7 13 0xe88e70b09a773d7302bc8a8f9056bbee88f9a2907c8c30e9f908aa530693e7da4e3ba122bba695f386428a7c9117e50687e4db93e36df543c1d141a7c83e5df7d50f3ad5b0cca4e34a6186643e6adc3a939a53ec3a23030c9867d50104e9860c32748659949ce70e6c3234ae887d561332739d68f894894c1a1293328f84547e5a54a43f261a8aad8514ccb020f969d7311547ceb86423e5cc75b4ae887e4cca3e2526644a4a2c321816dd270acb6e88ab634a36ec097319947ceb7d4ef (by decide +kernel))
      (replay 8 8 14 0x3a27d434a8751f088beaadbba1f63a27c447df54044a44a5f556c4a4ef5655f0baa521de88894ab24528750d83ea874c34364051f584b98949069f5202c0a9e6d82dc738606195d477a9e0f90f9915cf10c9f55143e4fab024a4ef5cceb10cbca77440c49c819453e488bf214536c454c90db40c7586da4e445f51f53f294ab6d388651f106b02266739113ea3ac34afaa023bd4f030c88a9e3ac8a9a511f2063ac88beab0873e193f214640c88bea94885ddd4328346642527785b9d6446337d47750ca0d73d8156d9b (by decide +kernel))
  have branchBlock6 : Impossible (0x1000000000000000000000000000000000100008000000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33e9e67c3ccf679de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 238
      (replay 7 8 12 0x15f3ec47c9994786c51dab5841153eaef87e4c31153ac73c368fad65cc2763eab5b6e28e03ec749464459b82d0fb0221e28afc8a28a28eb66c1924451528a4fbe61d21923a4eb1031d6f9beab5bbe1117e47483adf34547e4f9b3228e3264168a434d617cd9b1152225cc3f24fa06d3a9e28a28e1864fac269c4556b04fa0613b5ad0f13b34e888af91134ea782be4fac269d1f7d5b786d5b (by decide +kernel))
      (replay 8 8 13 0xf384ed4f0b0ad6c88b0afed58f886ae337d429ebabf2694695614cc8646ac8cde734afa887c2dc3ad470faad64ec9f16130e3340c3244fa6636e41a2d687c66c3bc9f8cdf5604d37e55b10116128b0f8eb20d66c4a5f50326ad864c81ab6cd81deadb26b5bf2ef8d28d3bf22b6948adad6dbc322662b63acb9828e75bf30db4e34a302778834fab02bf83330fb0234b0dab6cdbcee687d4ba9033262ea2ea7d5296ac28a1d61f27d475ab6bab56b5bbe3e21295d5ab0999f556d6b6dc336f88b097f6acb98f3851ddf6ac43ad5b369485fdab1737c56b695d1 (by decide +kernel))
  have branchBlock7 : Impossible (0x1000000000000000000000000000000000100008000000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33e1e67c3ccf679de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 231
      (replay 8 6 16 0x16b1058ba9451d70db4e30286d9b7e44ec9156b09d9113031990f8c0a9f22b36f989d84ec5d4eb86c2192064449dbf23ae1b56cb98b9b02d38b995b103094c1ad29d64edd110ca1d1d68f8d2a6620d39c4cc9d8eb7457f106b0220d6061b56d9b79c86c332bfb3643ab597321b2e62fecd8b9ad699be227614747ca7c362191d113339e1d0e786d1f5acb98515f90b5ae70589d88a58166c23e4459b2292061d1835149f64449f48ab5be622a514516291457e61b56ddd (by decide +kernel))
      branchBlock6
  have branchBlock8 : Impossible (0x1000000000000000000000000000000000100008000000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 233
      branchBlock5
      branchBlock7
  have branchBlock9 : Impossible (0x1000000000000000000000000000008000100000002000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfe79de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 248
      (replay 7 7 10 0x7442e64464543a8a85087948a1996ace98e8ae71e8cc857d4f0768eb4cca3ae6e8c3aba839d1317f66c28e6ad4f21927632275ae65fc2763ad731331d6bfc3ae8b4a34a8748f453c0ea73ba643e85d4791429ed5947875731a55fd45 (by decide +kernel))
      (replay 8 9 13 0x11e9d11d11d14a60d07e61b2e6a788f61b1d15cd131731731733ada55fc396f287ddcb69591027c69c36436b9bf234a3963ac834332514611d6a3b3722be6adc3211569c30294c1a1455cc734d2a3f47aad8735a7644694c08c0a8a34a6647cd4566c664a2915302d3c8b0cba60a291566cd28a29730748eb36c768748ed27c88b3611f28eef9d339e4560491411fbf28a5df132bf30d914be64459b6055b08ab0221e332af874d9943673b4a29e57c8fd4708f93b2433e6939f640c9f0ed436e88694ed39c2be27273b4a88c3a1da10cc8ac09ce445f9645dd (by decide +kernel))
  have branchBlock10 : Impossible (0x1000000000000000000000000000000008100000002000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e67c3ccfef9de2f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      (replay 8 7 14 0x28a3acfa857d0115f37457cd29d6e8842f22a1e34c758b99a522218186df5375dd1f13967d443c7c4faabee885d4d2ba27d4dd145396744ee927a3d1d6fa8949455cc72da544dab18115957c8f50f1a6114aea7351e886545914d28fc9817d50f08723d27c7e4c0bea69a0221e2eaaf8898cca1efa9ba222664695290e6c322e70ea3d51457c332f9a1e3324a4d37d4ef0775456043023245709d1751813245743dcd061a8ab9877b4a1860fa274571455cdf53add3 (by decide +kernel))
      (replay 5 7 11 0x74c7781f3864faaea7e4865069f53ba3eae5b02a38a2ba63e27d4998ba8d2a6689abe396744999d33bd73 (by decide +kernel))
  have branchBlock11 : Impossible (0x1000000000000000000000000000000008100000002000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e67c3ccfef9de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      (replay 7 7 15 0x43ae88879f386506874c14240d451d70c840c43c770618ee7c8ac93e698819de3add15d4c0abe2e6302af90f7741df0c8b9906a1e53df369421ee99cd10f1453baa7ae629e43c53d73695f91d306390e9f934e1b0775453a281c7ea781de69c360a11752b45b91493e8191105b91493e8188183c9f275b56ef86045851134dd357c47a6648f4eb2dc3be87d14b0243213a28c69ba6ba88363f1dd43f22a3d6649f43df5 (by decide +kernel))
      branchBlock10
  have branchBlock12 : Impossible (0x1000000000000000000000000000000008100000002000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e67c3ccfe79de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      (replay 5 6 7 0x2e6fc9a50d37d42e6d2be62be6943ac4f9f17d5331d115f7d41f65cc3e4eb11339dd1695ab (by decide +kernel))
      branchBlock11
  have branchBlock13 : Impossible (0x1000000000000000000000000000000000100000002000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6fc3ccfef9de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 211
      (replay 7 6 12 0xc89d353c8fbba0adbba1f63ac6987d51f222878e774d617e40818eb53c86c8aa3ef9bba1157cc1d6eea8a03ad0fa4ea78738eb47c77be6faba6c08cd8222b9b96f883ad4f09d39dd31d126623e1297e50f12184ec8aa7a4ee9be6ba83ac4448fb363f2e9b9a073a22c8bba087be6a78ee9f310f48a758ee95f44d1f1cb56c53c778a791f39c29e3bc8fc1623e8f5f943dd37d599 (by decide +kernel))
      (replay 8 7 13 0x26626647cc8c2e74c23e445f5114a1941a3a6fa84541d6a3a8a452ada9eeebe6c08e98fcab6ba822247d9b10f07723e4459b7755b10bb36e995f64c2ea42efa8fa945222fcab61d63323ad131f51d63eac8a1e21e40c87487df944c2844d9d6cda3e0222fcaea87b9a42e0eb605f97d47d42228a88a91139c43ae891121efabbac88874fc8adb02fa8758e722218634c758e7222fca2a0eb7743adf55159b53c252ba83754f19b3a2ada8a1d10808eb7454f5d4875457c41d60eb6451f0eb56e177d55f6addf (by decide +kernel))
  have branchBlock14 : Impossible (0x1000000000000000000000000000000000100000002000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6fc3ccfe79de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      (replay 6 8 9 0xe690cb967d472d9934a1f3734694874fc96177db90878e70eb57ddf03ae1d7ddc17d41f3735452177d43eda57443a28654515f7947ddf572dab (by decide +kernel))
      branchBlock13
  have branchBlock15 : Impossible (0x1000000000000000000000000000000000100000002000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e67c3ccfe79de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 219
      branchBlock12
      branchBlock14
  have branchBlock16 : Impossible (0x1000000000000000000000000000000000100000002000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfe79de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 231
      branchBlock9
      branchBlock15
  have branchBlock17 : Impossible (0x1000000000000000000000000000000000100000800000400201000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfe79fe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      (replay 7 7 11 0x129075a52e68e7b4b0c8d58fcaea664e79a58f40d28f634a4f9f3734222d2b9eccc1a1df1df0874db8f61b1df43688bce41a24e3ce779471291e73e28993f0eb9eba83ac57d0e90e93ef8bbe1111473b475c3a3ef1eb9e14712925144c9f8744861da4463d44c445296644a4eb79da5744332fb8f883ad476addf0b73e228e49c53c75abed5c2e2be69447acc9110779138f475999695d179df5 (by decide +kernel))
      (replay 6 7 11 0xf9bea6dd7369c1a779ce7aea69439e22647b0ebceba8e78af695d109c9815d4d2869b6e6adf506e5e739eba9a50f39cf5d4285a5014315bceba9a53e5d1175356050aea664d2bce142db9ab3e5f53ad5f (by decide +kernel))
  have branchBlock18 : Impossible (0x1000000000000000000000000000000000100000800000c00001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfe79fe0f33c7e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 213
      (replay 8 9 15 0x34a2e60f675beaaf857de534ab08d283ea73a063ac3ce874f2843a818eb5cda51730eb43e0eb1d43e8798f5037d61b1734a4db57c39d3b7441d6638b0a1e1d173c75ae62e6129834f89f6199835030e8929834eb12711ec36818509d6faabe08985087691e75c3a8f5e50e89d62063ad5f7d4e772c1f939e89c324324442dceb45451d068c08a2a2615f49c1ed471ce75c3214744ce5c7af28b98b98cc9d147a4fa262e62e6739d6d28518f99f714586cd321d02b91136c4fc2e7e431ccc8cc9d127da51a58f51307b1a51d4eb7d59b (by decide +kernel))
      (replay 8 6 13 0x5cc694ccb361737cdcb0c91ce3adcf04459b64ce58e5b6e1a566df315f23d72c4547cda566dcf56c0e7745470a3ba23021291ec739d6d3ae61751d620d40c8885cd2910eaea2e6d2c366dba22b24442b2db9990819117461b36c75beaaf9a756c2e6d385cc878eb1cebaba21a75cdf51616953b1452224a421d0f0c091144c665030948f675abe28a10e98eba9451d6e8831c7b13e43ae7a52b987cc878e8945252778eb5cc40c332ac9b60f675abefa88755f0c75d457cba9d63023a23ad755cc2be898f9ae62ea664eb7d4e772de7 (by decide +kernel))
  have branchBlock19 : Impossible (0x1000000000000000000000000000004000100000800000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfe79fe0fb3c7e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 213
      (replay 7 7 10 0x147276b089d849cdb57dd110f03d98e2b22b9f651c4a423349c1923d9d694c1a7d55f72c834fa87d5451a57447d4cc8865a5744871111da2ba26043c3e938b99591d649cfaabe0aa1e5474a59b0b98d347c7d47d55f026c5551c93b3681869834c6166d130ac8309cb515131270acc3249c49e0d57d293ec9f (by decide +kernel))
      (replay 7 6 12 0x32673c6ddcb1159159d62330e8a263ad296dd7357cd38b09a74ec1757450c9f55cc2e6ba9991590fa4fabe3020ac8eb57c7b20d4328f43e93e949f6e58a28e8aea694456d2b3241a7d41a6438570d327cccc3ec08b98c09731e47451e8b9c323967cc793ed2966de7 (by decide +kernel))
  have branchBlock20 : Impossible (0x1000000000000000000000000000000000100000800000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfe79fe0fb3c7e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 230
      branchBlock19
      (replay 6 7 9 0x8759320d103874874eb5cc64c745cf17339e9d8e89e710e8745138f5e773d9b0faa3d514644b9be611ebce89aea1031738f61d73dcb51c4ec0ed7945cc4fa517d5c120d73d9b0ed20d39c5863d72dab (by decide +kernel))
  have branchBlock21 : Impossible (0x1000000000000000000000000000000000100000800000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfe79fe0f33c7e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      branchBlock18
      branchBlock20
  have branchBlock22 : Impossible (0x1000000000000000000000000000000000100000800000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfe79fe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 153
      branchBlock17
      branchBlock21
  have branchBlock23 : Impossible (0x1000000000000000000000000000000008100000020000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e67c3ccfef9fe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      (replay 6 7 11 0x39a7d469e1d3ac44cac86acf93ad5f5d4445a57441de56da72be2be4459110e9f969ce595f3ba8987761915f34e13a88beac08af90e99107b44c1861ee19605473ad450d59a564422a8ce1960529 (by decide +kernel))
      (replay 7 7 11 0x28a72c44cc30eb69c2c30f8b094586c5d4a29f922ad3a761a528a4ec69cc31cb865470a3a8a28e94ba67784d9451d6322322915cd30c6447ddd14ec079585f928a1917dda572c7941da9d8769d70e9f509f3eaee87d53b0c31291ec8a9d651430c75aeae6b4e8f8c0860475b56d2844c3eceb7442b2618745e744c864fb9d694aea3e27d440e1d0ee9f10e774cfb85c47cfab5621d3e2ba8c8b5675a8aaf8d383ada557d33 (by decide +kernel))
  have branchBlock24 : Impossible (0x1000000000000000000000000000000000100000020000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e6fc3ccfef9fe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 211
      (replay 7 9 15 0x11347c5155f1453bc3bdc114710d92979ce99333bc322f281e49487d0c92524461f72dcd47ca7bf2013f0fb72e0bca382fa8e084f8965290698eb51c0a26993ea2be6eea9ec08e68878c0a6644c75abe3f274c738898eb1cd1cd0d31d631c6184e93ef3a26a78e78642261da75b9a1e753c53ceb875d110f15b53c222f38adc3e898a78e70c73bc87d0f4ec79c879d6fa98170575 (by decide +kernel))
      (replay 7 8 12 0x39a43ae89f50e8a3e7d5ab07d5616041dec98e69f5605451451f6252998eb145302898a2861a5244c758758e88eb4a5333bd751611594a43ec48b0cb56a2874575193515130748519de44d292c29984cdd10e73a2c89d6d2b961f51116ad8110cb02948d28e6c521de31c7381ecc71ce75c3ae8887439c39ceb57d751011d644473b4a0c744c758a38ee9f539c88b02a280fb222638f60e931c9f1ced29068964e70a315c324eb7d5814a5cb53de7 (by decide +kernel))
  have branchBlock25 : Impossible (0x1000000000000000000000000000000000100000020000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e67c3ccfef9fe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 219
      branchBlock23
      branchBlock24
  have branchBlock26 : Impossible (0x1000000000000000000000000000000000100000020000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfef9fe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 231
      (replay 7 8 13 0x72d9151c19172ccda524523970ea8a32275abe18657cb08864fc986a28864fca8a9d8898fc9d34ec8344a5d33ac15b23e7593b08190f1d661861a22a2bf2dbb4e21f74d0cb36e68645cb19b396739d11611131d63bd4719139d1512920d43ae8aea33615f44c644eb72c3ba39d3b1d6b0872e3d745a54cc10cb9666da5219605290eea451b78755f47a47ad39cb1dd1818659b51451423d86e1d5d457ccd90d9199ce4a61d1e78f5a57454f (by decide +kernel))
      branchBlock25
  have branchBlock27 : Impossible (0x1000000000000000000000000000000000100000040000c00001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfefbfe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 211
      (replay 7 6 12 0x81881abe0a313b0d9d62331f91d70da1e9d83825655f07387b31c6e49f3ec2844e9d6f39cf0e70c08759cef39cf57dcb4cc2bec98af9f56dc7e5cf09d91164c73cfc93e3263ac88abef3ab61f986cc0847cdb0c916e758648b707d27d3b222878e702b30e9f515927d032230d8e09cb39c7d58157dd3 (by decide +kernel))
      (replay 7 7 11 0x21d07d8e73ad3b28a089ba2638d59e72265150f1d139dcb2193e27d4758dbba673c21d40e1b0ac8eb40c43aac8f39d70d9f22b21df3822b30dbce759ce0a3ab273a22e890f9813ea1334048750310e9f5564f910344411e818f391ebea7c9d628e1478cdcf0cca66f39cee8b561d61cf51ce9a062268888993314709d136f39d67388787da6636e3e2e7a0641a7d58105b947744eb14539dab72d5f (by decide +kernel))
  have branchBlock28 : Impossible (0x1000000000000000000000000000000000100000040000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfefbfe0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      (replay 8 8 14 0x28a1f64fa770f86193b73c0eb1927784a5e727c1927789493ee9873cfcc3639e7e5d347cfb69c466db844c759590d31de3acaca52dbba272c0f92b28f87ca4ee9b4e24e6048987450c9868f95903e9de888899812222454a5d31a73270dc1a1de47d069d6f3860489bce6dc40ceb7d55f0f9881bf2a38fcb4e34e34a74e1f11f30244434d0fba6af8d28cc8eb57e1b79c206a3a1973d9b0949a70c0a522523270d8eb0cd99386c49c47d1327c875295642524fa22e8bce1117443ac3ae1b835cf57d33 (by decide +kernel))
      (replay 6 9 10 0x3727d4e89f1114ba27d87dc363ea74515a1b3ac199734664445d14cde70998eb875cf66c4cdab1d13562223ef0e9cf66c998d58d3914a1d744fb6ddd3 (by decide +kernel))
  have branchBlock29 : Impossible (0x1000000000000000000000000000000000100000040000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfefbfe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      branchBlock27
      branchBlock28
  have branchBlock30 : Impossible (0x1000000000000000000000000000000000100000000000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfefffe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      (replay 7 8 11 0x4ec0c3584d31614edb714529e28a9db9e43214534aa7bba34b06814f515e76ace5914b6efaabe14779c835cf0438c31f55144f911332f39069f574e1f106b568648350cbe651c4b28a5dd432432fac2e2297747ce191f3835cf53d9b (by decide +kernel))
      (replay 7 7 11 0x734ee8e9beac88e69f53bc734ee8e983bce772c43c72ce99ce7588784f9d334d3b7d41d651c99bba3ba8647cdf574d9b53c3bc5143ea695031f5515d347c514664515cf66d131a54cc795068a2bba41ad58356a2bca695cb0d2a666ac6ac998d294574e171dd08f90d8eb51d138642760d73d9b1993a609d86ceb3962174cce9b3619186ce9a336adf553d5f (by decide +kernel))
  have branchBlock31 : Impossible (0x1000000000000000000000000000000000100000000000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfefbfe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 186
      branchBlock29
      branchBlock30
  have branchBlock32 : Impossible (0x1000000000000000000000000000000000100000000000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfef9fe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      branchBlock26
      branchBlock31
  have branchBlock33 : Impossible (0x1000000000000000000000000000000000100000000000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfe79fe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      branchBlock22
      branchBlock32
  have branchBlock34 : Impossible (0x1000000000000000000000000000000000100000000000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfe79de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      branchBlock16
      branchBlock33
  have branchBlock35 : Impossible (0x1000000000000000000000000000000000100000000000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 195
      branchBlock8
      branchBlock34
  have branchBlock36 : Impossible (0x1000000000000000000000000000000000100000000000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      branchBlock4
      branchBlock35
  have branchBlock37 : Impossible (0x1000000000000000000000000000000000140000000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfcf9de0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      (replay 6 7 10 0x405031f647c2b3058e74cc7586aced85c1ce87df93e61da226738ef1d70bb7e23e1f951c77a2a3ea7447e4f98a31821111da7d5153adbf645b71d108a91f99428e3ae3f15f8ce1d05a8ad64645865cf (by decide +kernel))
      (replay 7 7 14 0x21f7e447c738dd4cc3560cc9cf05a6674d5f01da444ad1bafcb560e71d63bc6ec32f9851c2ea783754f73d9b1111ab42e2331ba7d86e9ce43c44cad8dd0dd39d270dd0dd39cc89d6f9857e0b1ce99b7e1e51d6df8afbba2bead8888508c91bb0c8878c91bafaa9edb828c85d5f36c864518518c1192939f642e7cd0e8cc9b77d4dd03e449cfb454ad1ba758874664dbbea6e9cee99328f9c8a3967461d73d6b (by decide +kernel))
  have branchBlock38 : Impossible (0x1000000000000000000000000000000000140000000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfc79de0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      (replay 7 7 12 0x77dab0b50b539ccdbce73c87c608cd9e5089bce36f0b9cf5cc332f3a667cc3b4b98444ad1ce8a9d70cb7e03ee331bab5be616a2b466cdd14739de70dbc2e73cf9a1d1ce8aba21471d64eccdbce1f35accd8cca761ba16a3247ccdd3bd330ed22a374eb6fdf5 (by decide +kernel))
      branchBlock37
  have branchBlock39 : Impossible (0x1000000000000000000000000000000000140000000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 195
      (replay 8 7 13 0x1df3ec8f83b51f26651de73a6e88336f3c361cee985adf71dd416b9836c7398215b5ac146809b637e202b59d6568dd74db7047d6b049c75c3656ab615b49ca79baee8df8ad97f5ade57cc794f38f2be677c32105c322e70f8eb6fcdc88f9d34443ba6e4819730dd74c753046e40dcbbead93353d9b173266df8888e774cb57e45ac53c6fcef4cc302efab62fe7dd73024e3acad1baeeb6e16b222998b59d6dfc362b60ad87415a6d8eb3230da3e40456cdd74df5 (by decide +kernel))
      branchBlock38
  have branchBlock40 : Impossible (0x1000000000000000000000000000000000140000000000400011000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 7 5 11 0x2e624e61d5b1d6fcc1a0f396ae08608af1e728c734db9d661dd38643cf1e90c8b983ecb55fde787439c7d9e70c115efb9d310f2263ce15f64c999877dcfb2d477c18261d6b7dce99d706ba20b9bee2666ae1b7447ddc111ea1e23e53ca324e2d65cceb1272193ad8774df5 (by decide +kernel))
      (replay 8 7 13 0x9990c9f574d8756c4cd0c9d339e43261ce7ab6cd82d475a1b1871f63ac3ad336ad5f0d58e8c7afa839ee09f34365ac32cdafe36e0bfa66f98899331362173ec8989b5fdab30e1b76acf98874fb18728c898a79134ce1b73c3a4e98e98e973ceb6fc43afb8af8878eb6fce9c2e265865cf66d7307cc18226675be685de56fe1911f1f71f7436e7a9e6dddd1b717f2e686dcf30e2191d63ed7f1f717f86ce9a2241a226fb90ec368fb32e88c39f71c11132173ac3bc75a6661e1b6fc4cc57d131c13a2b9b6e43a49cdb8ad8b99d647c864ef61dd37d56b (by decide +kernel))
  have branchBlock41 : Impossible (0x1000000000000000000000000000000000140000000000400011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 110
      branchBlock40
      (replay 6 6 11 0x29e5fc648e723d41ac18649d22847d45ac396b995f2d660e173a430ead88aae63a22e673afe60cc11923e856c192df8e7ad63ce24f069f560d7f1f4b5 (by decide +kernel))
  have branchBlock42 : Impossible (0x1000000000000000000000000000000000140000020000440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679df0f33c5f6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 195
      (replay 5 7 9 0x1b63bd4701f33bd153eaada1eb590e8f28dd86447e0b4369d86e8ad0ef454eb (by decide +kernel))
      (replay 8 6 13 0xc88c16fcbf847df92196447457f2192225fcc16dc7d472c2023b4e779d4f0e5c163970f87594f23f0dabe0c918221d3b4874649d656a0243a6ea8e3228f50e88acc89368991f0874ed0c93ac6ea8ea788f94f57c4327d5010faa192b5132193ea6ead61ce1d631d6b3a2bfb6ed5829ed59d357cdf85686aced29e3ee4450f9229ce8f9d20eb51c778e7455cb1cb0ed1d315f56c8f9923ea864ad2193ea6e95e222745916dc0c12dcb585adf531c818eb6fce8aff0b81d385e4519129f19c3221931c864e8a061ba2b4eb875cf (by decide +kernel))
  have branchBlock43 : Impossible (0x1000000000000000000000000000000000140000000000440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf67bdf0f33c5f6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      (replay 7 7 12 0x20b1277cc49c72d0f1df0b83243f2df95a27e1f1cb1f542ee9a1e3323ba7d6173a6afb6e0ef86475b9e3e621e3ec49ca39d6e98df87ce193e2e78dc9d10af7d5d33bd8701bb0c9f639df311e9f51cb3a70ca0222223d49c9151e8eb2dced1ce8990c9f5375ab21973d4f0f29f33eadf86aced744865cf074486df57cdbf1e53ea745ab1f3436745cf44d7f (by decide +kernel))
      (replay 6 7 10 0x1cf44c1f36fc7cd4f66cc383bca78eb2061de36c75ba70cb9ead873e1b03750351dab0faa8e1f513e64a763561da51d3b44dbf0f2c363caf98eb1f340ce881f73b61b40c6fc3e63ac88b7e6ad4f44df566d7f (by decide +kernel))
  have branchBlock44 : Impossible (0x1000000000000000000000000000000000140000000000440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679df0f33c5f6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      branchBlock42
      branchBlock43
  have branchBlock45 : Impossible (0x1000000000000000000000000000000000140000000000440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f33c5f6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 7 7 11 0x5688f9d314724e53cbf91f86cdd0c116a3ce744ad1f314f20235686d1f7dc664f98eb30e48a7dd1f74cdd86456c56cb99ba20216ae98e68fb856a22e9a3e23e6fc2d460ba66ec32fc87583b4dd77415b0eba2f88744ed14f14f2be8991f375f5 (by decide +kernel))
      branchBlock44
  have branchBlock46 : Impossible (0x1000000000000000000000000000000000141000000000400001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679df0f37c5f6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      (replay 7 8 12 0x10c8a7899afe47c40c899337dc6dce797f86cd5ba228e1f721943b0d9daa7843f0cba6486fb89961986d1f77429e44c99844ce99333ac9959b865cf0e99921cf3a70fa3e1924454f77443e8f8a3a9e2fe6dce7a261da4868fc2e1059cf31c308afc2e8f8ed3ac39e81885ce7afe898a3a9e24e48686dcf42e61d1f0bf9da47ceb875d17c46ac3263acd5a8ea78e0a1b56c7dc8647ddd186d1f21d74df5 (by decide +kernel))
      (replay 7 7 11 0x51c3a6c3ab611311f3adf117f86c41a7682b276a063ae1b23e3261f13ea7699386d4f0c0ab653cbfa66d5abe14786cc09871f31f54cce990cb9ea7856ca79133b409b3b43a276c368187387461d47a7694f44d471111cf864fa828f0e96a0ed31e1b745335fd9b (by decide +kernel))
  have branchBlock47 : Impossible (0x1000000000000000000000000000000000141000000000400001000000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f37c5f6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 8 7 12 0x87cfba1b2193ea74430e3ae1d74d6b10f24e8345acc3bea86475849ca38df9d147a7d4ef3b5032174163ba7d50c96b122a4f0d8759b742ee9c3e8fab63ee3eb0d8eb1594cc76886c999130518ea7596b7c511111432e68f3851c89b56ef87d9132175adf12174323ce85cfb222fb8a38f9bee1b64447dc2e28e1f67691179e1b7448750b9f10c39e786e19222e9a9e2d644c53ce703ed4f39dd11d11d11cea78fba173ce31c0ed875f17449161944d9b21b2665ac39c7461b53c8651ea26fa844df50ed1f742e15f7c4c75ac753ad7f (by decide +kernel))
      branchBlock46
  have branchBlock48 : Impossible (0x1000000000000000000000000000000000141000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f37c5f6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 86
      (replay 8 7 13 0xad87db06768e88e8830e8a9d23b475c32a790684edf38643b449c9d992f8ab6e783ba865cf56cbf86fccd90c9dd5ac36d0db0ead8cdaff0f90c8ad98715b7e61f17f85d8347c3b41923b53b13b61c22ac088ab0e302a7b36ad8a383e27d4e58e594f3eb0d9da81ab647c82c41673c75ab61d6778cdaff0da66af8e883ac76b5651d4f074bba7d4f88eea190ed192f8b9ead8c397f11353d1f5ac56c3b45ac4ec3b464a9f0dab647abf9f63ce7d50c8fbad623d432c087da76ad89387da764324454f86cef23d21d3ce85cfb44c4327c47c6179151f60cc7 (by decide +kernel))
      (replay 5 8 7 0x2be66d4f19b5fc83583047cef2b639ebfad6133306bf95b3247d (by decide +kernel))
  have branchBlock49 : Impossible (0x1000000000000000000000000000000000141000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f37c5f6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 110
      branchBlock47
      branchBlock48
  have branchBlock50 : Impossible (0x1000000000000000000000000000000000140000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf479df0f37c5f6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 7 7 12 0x7683ed7542e43a8f61b1b730e466f98dbc361f661df742eb595a30e1f144ddf0efa2653e33088b7e1111da75b6e0cdbe289851ce73addf0ed7cd0bafe2195d4c3a177dc1de3e2ad97f6dc2fedbbeeb58f99e742e7d477ca797f1b747e1d0fab6e2e6445e735685e3d86cdd (by decide +kernel))
      (replay 7 8 14 0xe7040573127276ad97f10113b24e85d5b23eb59f6568075a6647ca7bce6fce7ae65fe1b17f0ef2fedb90db9eb59ba0e70fb1cebf84ecad5cc1733bc8f8fb2b56b3b426664d5f336075c6657db719b14f57dcf5cc5cc2763ad7339c53c998a79333ad5f0ed66d7f0eb2e6c38e79b75acdd7c444c66cfb1ce1f639c39c7d4e7c36c8ad60fb5ad870fb0db44cb58e75fd15 (by decide +kernel))
  have branchBlock51 : Impossible (0x1000000000000000000000000000000000140000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f37c5f6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 204
      branchBlock49
      branchBlock50
  have branchBlock52 : Impossible (0x1000000000000000000000000000000000140000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f33c5f6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      branchBlock45
      branchBlock51
  have branchBlock53 : Impossible (0x1000000000000000000000000000000000140000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 148
      branchBlock41
      branchBlock52
  have branchBlock54 : Impossible (0x1000000000000000000000000000000000140000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 176
      branchBlock39
      branchBlock53
  have branchBlock55 : Impossible (0x1000000000000000000000001000000000100000040000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c7ccf479de0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 110
      (replay 6 6 9 0x53cad97373ce99cd1816fc86d830705e769c29e445a774c60482dd30c0b4f0d8cd8c0ab674c48a4455b3370db32df90ca1b30229e61dd360df5 (by decide +kernel))
      (replay 7 9 14 0x1f451494ae628e1f57f07351e844cada3e61df5514ed032640c889deb5a8e3ac9d0e99cb73439a4eb4e8aa9e3ea13a2e647cef11f5fdcd60c1f64cdcb0fb6fc08fbe676a8a39a2b68fb321d3274eb864432e686fd0f7d40fb2e6f9856cc316e34c878c93ae1904e9d6e9b4e8a83be3be4586434e61ddf03ac93c8ad398774df560cad12921f43a17f51ca791f0ef9cf40c40cef1a733660d1f736190f397f72e3d0d3a8e47c3a6d3ad6605f551501 (by decide +kernel))
  have branchBlock56 : Impossible (0x1000000000000000000000000000000000100000040000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c7ccf479de0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 252
      branchBlock55
      (replay 7 10 14 0x72ccdaff068c89730dd39c6659b87469c3ee39d5f0ad94f2b5a76e457c6eba243e08fb070eba21130af90f0e5a2669a8e2b6356fb9cf5ad4540429e57d1304e9d144d4714f28eb59d61ab21b47d5f66479d83865cd14f2b647ccc88083b4a115a3a65fcb993a2b65ccdd3ada7199306f3853c5fd19b4eb9be615b2661116dd6b3066acdd0f39b72021ba75ba229e2be28e74cef5ad455ce1d7d5c1 (by decide +kernel))
  have branchBlock57 : Impossible (0x1000000000000000000000000400000000100000000000440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c7ccfe7dfe0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      (replay 7 10 11 0x2fe3bcad90d8769d639d1f85ce9b821bf336202e5c2e17f21f47dbf0818eb1bf2fe1b6d39a6e0a9ef9b020df834d9b85d7f0bf88097f34e1753dc1075905a1f4368f8e590fc36a7bce23e2fea79cb85d5f6ac3028786e86e9d243a76a3e43abf94f1cb17f3ac21b26c85d0f9868f87690b8c897f86ce91baa790b83b4ad1bb0d9d6d5abe21d37ef98df8f89d639a27619122b0f9d6dfbe70d851cd3bf2875d33bdb7 (by decide +kernel))
      (replay 8 8 13 0xe9a3e3bc1a61cee5a8e396e983e685d477059b53c0c8c36769d347c3562b5010eb3bd4f0a79d334c15aa79d63ce74c1d6a7b32cda26af83a70fabe2bedb87791fa3e3830fb7e051d0fa0628e2dc569d6d59cb3a60e92d51157c87c34df30c706d9d29386da1e1e53e6df9c134e1766d4f56c356076a26f9b7e9d86fd5b35603b5f97cdbf4ec735cb34c738a78a787cd816fc37469a173ee2b644cb529ed5b82cd810134dcb1d6c08cd99940cdb8e6839d4719947dcb08191156c72d4753d930a79a60ed6fc202e5872ced86d4f40dab57d7f (by decide +kernel))
  have branchBlock58 : Impossible (0x1000000000000000000000000400000000100000000000440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c7ccfe7dde0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      (replay 7 8 13 0x1f31d6df88795f74c6dc6dce5c2e7cc7cdbf0878e71a6e087e4ad44c6eb561de11549ce70ad20237477a1e38215a21e39d011defc9f334c13a3bdf90a3bf2568dd3add353c3be87dab3e61bf396878df9cb57e17015afc9d6e9a1719942eafb6ead8ad9d31d33e6c08df95b1bf3a6778df95f85db70e0a9e36e85d5f6ad730605bf7cc57cb9b6e38257c699731c14042b421e1da6995ae0a2621d704dd6ad7f (by decide +kernel))
      branchBlock57
  have branchBlock59 : Impossible (0x1000000000000000000000000400000000100000000000440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c7ccfc7dde0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 6 6 9 0x2d70da1e10db9aa7a2614f2d687ab60ed40c7595b21b44c3a476a3eafbba2b6436a7879cd5a9e5fcb9b9a43e86c3e66de1b1993567ccdbc3ee6a3e1e73e6a782b6748ef49d6b74df9 (by decide +kernel))
      branchBlock58
  have branchBlock60 : Impossible (0x1000000000000000000000000400000000100000000000440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c7ccf47dde0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 195
      (replay 7 7 12 0x74c4461b17f2e61d63e637e37480c36698698eb60d5b7e40eebe660c60c7587ccaf4366d91174ce956d271df0202a3856a22fc9a6f98efb065cc22269882d5b2026d82b482c56b0690d273add315b07cd5b3a6939b615b30c2b5d32be7588883255b2fe17f7cced20215b0fa15b1a49d3a5117e4d30ad90f9b62b6769017e58386d1f0db849e1b36ed38f9b7ead8f98f9b7eb5815a75901222ad880ad6e98b991f60cef (by decide +kernel))
      branchBlock59
  have branchBlock61 : Impossible (0x1000000000000000000000000000000000100000000000440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f37c1e67c7ccf47dde0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 242
      (replay 8 8 13 0x10e88791f16b56c39b0c9de0d594f36cb582bed594219b6acd33b473c32bf98170487c74d6b0609de11587cad5cc1f647c3a47dab65ce1f61c073b564edbf1cd72c64c2c276a066059b5fc73c39ae7a8e0c151cef061b6e324ad1bab98ad8ef2fe6056b13b18156c5fc778878fb1deadad61473ad7361e1919330e1ab57c6fd5b1bf5fc3728786ac2bdd36055f1ceb583bd5b0ef51c2bc778e71473add361c51c51c949d6b9b6e0c8ab61cebf9733bdcb8f5f9 (by decide +kernel))
      (replay 7 7 13 0x5fc252bfbce0eb57c8787dd1347c778326af97379d7f86420251c79cd5a9e56c72d730a3a02e9c7a28e28ecd8cd84054f23ed5abe2026fd6b23347aad853cfb23e56d870dfa0223e749155ce1f1bf39632640d9b088c3674d871ab30e2023bdd35ac1e764dcb05b9d23246e8e79873bc3748a9d6dbae70c8a797f2265cc3ad1f1131d63a48fa2223e222df9cb91472c3ad990eb61cef60df9 (by decide +kernel))
  have branchBlock62 : Impossible (0x1000000000000000000000000000000000100000000000440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f33c1e67c7ccf47dde0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 238
      (replay 7 7 12 0x18329e5ac3618730687860c9f10eae661cc1c368f85b8d33e661cc1a9e768c098717330ef98939b730ec19923363026dca7ae660c43af2b0e7488a8699228b9a3e3e6a796e76876b0619214f8a4ed11511f87573306508e682d44e9f953d9b2be39a914e795f122b9a8f876a3d0b5915815cc8a43b5f960ce944c5ac3f27cd4f66c43c8651f61c57c40c87d0f10fb56af90fa3ec087e54723e875b75cc2748751f0f9a8e47e4560cdd (by decide +kernel))
      branchBlock61
  have branchBlock63 : Impossible (0x1000000000000000000000000000000000100000000000440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c7ccf47dde0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 250
      branchBlock60
      branchBlock62
  have branchBlock64 : Impossible (0x1000000000000000000000001000000000100000000000400001040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c7ccf47dde0f37c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 176
      (replay 7 8 13 0x3ec5ac3a54734d4f093b7ec18456a385acfb56c0e951cd353c3a43a51160ddd0c9bbe1a6e59cf193222bf9731b721e15a69888c16c1c32e68c0885ce951c938c98c139c14766d7f16b11f1dea383bd472d675ae66046e45fcc139e19794302a391f22237e74c6fd5b1bf5fc32669df321972c3e64455b6dcdf8405a736ee9ad6302c1a1e11f69c5fcdfc2e1d647cbf830d1f445b71cd1f36fcef5cc42e66440477a663adbf39df5 (by decide +kernel))
      (replay 7 6 12 0x21943c73873beacc8948c883a4d306995a324eb2193bdcd039d1f64477beacca9e0d337e864c19117347ccd591f11f665f55fc2227d5991995fc372077b6ee6b9632249dbf3ec0eb73485c332e9b6efaad66fd0f1df3e639b0f8f29cd73c0c31a6a78e69dee7c2ecdb0202d51f915991997358356c4a573 (by decide +kernel))
  have branchBlock65 : Impossible (0x1000000000000000000000000000000000100000000000400001040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c7ccf47dde0f37c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 252
      branchBlock64
      (replay 8 7 13 0x18106650eb568657f1815ccc1b9a21756c6650b9f31ab39d7f1812c2c187cc44c8090f1a72228f894a9e1a736c88afe15b53c998f9b7e77c2ec0ae6fa842ecca3e332874fb2e612960447d99029e47da77cc21f51ca7a530bb026dd7344c77c49df342e66418185d273ec60466cfab32749058b598309393f0fbe62523eacc9d2c3ab6051c93b2223e14734d5b61df36650eac2ee90c8865292c20192a78e744d6b0b5b220ad3ac74b3616b22274b0eadbbaccc8a875cf (by decide +kernel))
  have branchBlock66 : Impossible (0x1000000000000000000000000000000000100000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c7ccf47dde0f37c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 138
      branchBlock65
      (replay 0 2 0 0x0 (by decide +kernel))
  have branchBlock67 : Impossible (0x1000000000000000000000000000000000100000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c7ccf47dde0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      branchBlock63
      branchBlock66
  have branchBlock68 : Impossible (0x1000000000000000000000000000000000100000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c7ccf479de0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 186
      branchBlock56
      branchBlock67
  have branchBlock69 : Impossible (0x1000000000000000000000000000000000100000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 210
      branchBlock54
      branchBlock68
  have branchBlock70 : Impossible (0x1000000000000000000000000000000000100000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 98
      branchBlock36
      branchBlock69
  have branchBlock71 : Impossible (0x1000000000000000000000000000000000040008000100c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de1f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 229
      (replay 6 6 10 0x3bd0da8e8183ea0d30c8db1aaa38c940d5b1cd1cd7441d23bcb51f61f6444c57e47e4dcbca9982026d885d0d9b6818fb56dd3 (by decide +kernel))
      (replay 8 8 11 0xe8880c368f8e8b5651c79477df94363ca1f6fc9b9147745ab4cc3f2744f28e79d11df794db6e437237237264bca0e9405f94cc4366d8c940da70809b6372778dc9d637230264a06a3ab606ea229995b10b8fb202ad8bf8454ad3ad1169c1ce5fd0310f10118a1926aa06ad8808dd0dc8f2629d6a3ba60949117e5ab016afc8eb47d9356c43239f0da1743c64c519f61ba28e568a38a38f2629d6e984a5d11df0fb1f143277be63bf05b021ce1932d4629f61d21d2568c5445f94cd9b (by decide +kernel))
  have branchBlock72 : Impossible (0x1000000000000000000000000000000000040008000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de1fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 147
      (replay 7 8 12 0x865cb5ac628998c99cb74c252e9ad63a64ccdd3ec39664d473bc744a39bf1ab051cc53add35ac6e477e1f3ea18a3541df315b9325e50ef1d63edd14cd7f1df1f17cc77db90efb72e98bf83ecad74da70fb43643c14687ba6e58314f91cb103146e69f10e90890ea314f97950f1330ef3a2f9afe1aa15a3964d8c33e472c1d4db1f27d83e4ad3add35ac35430c5198a794314eb1cb103372f99dea386fd0c9f57c40ea0a3814c56e5e53255b (by decide +kernel))
      (replay 8 8 12 0x43c7d83144d8e594680a3e28e5cc865333bc39e39ee9a8e14646246251ba68f8518649058c94cde53bd5b05fe1b1368f8ef13328e1d347c7ccb99de1f626c3ecef4ccad4543ea9998a0ad45418628c72c7c4fac367e50311f74d470779cb21c4da66628f27583bd730c947c1733a657885e19324db072e175cd0f56c372768dc9921d330d5b01df059cb1e57ce193f2b586d830ce5c3264a3eb99f60c947c0f2c9ab61a747c18a8fa8ee9836d1f07951d733ad45 (by decide +kernel))
  have branchBlock73 : Impossible (0x1000000000000000000000000000000000040008000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de1f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      branchBlock71
      branchBlock72
  have branchBlock74 : Impossible (0x1000000000000000000000000000000000040008000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      (replay 7 6 15 0x1b951ce598a1011de3f23f242e7e61972c22a3144545a8c551dd10c51dee599b7cd5b40c192628a79ba404864f39bf03c98a29e5ab9677a6621e080b4e202e598a8f8d39bf1f9432315cb3bd737343040dc9828a9f6ad81b98150cab66a9de0fb192ad85ce051733970c9de62bca192146432648eb0c93ecc5062a9e29f0c9ba18a1f639cc1405d3 (by decide +kernel))
      branchBlock73
  have branchBlock75 : Impossible (0x1000000000000000000000000000000000040000800100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc79de0fb3e7ee787ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 137
      (replay 7 9 12 0x1ab0794e79cd8646fc6ada77e4b71decd869cdc8f983e9f340a60ba2372745cf56c1ba305d137239dd31731453cacd9931e539c88b7eaf874c74d5f06eab677b6e3e639c219744dfbe66642e70cb9ead873ba61b61e53f30d9f33a25bb56a2ad616b33637ec98ef86ec361aa374ef93615e0fa609df36dab39eb987d4e88dc8f8b365ae173323a2e7a06af82bd9b35673c3a2d59cf5ac7448f4c9bf2795bf39d47 (by decide +kernel))
      (replay 7 7 13 0x1d2d58e8be6336e7ae63e674ce7ad6074ce89bf0f95ac3e5c16ace786d8f2ad647df32bc3e488bf2b99f628e0fb69d5b0cca8e1d128efc8e89cf39b0cab674d9b0432e8be6ad86e8c50c573437462ba2d583e6adc32e7ad60745f756ce98fc99951d9b26d03 (by decide +kernel))
  have branchBlock76 : Impossible (0x1000000000000000000000000000000000040000800100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc79de0f33e7ee787ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      (replay 7 6 11 0xfa83eb72ad8c99f606dba6c094722233651c888444c70f9c32111864fcb365b9f63a266c43da728e6db5639e79ce986e5e50a3b32fcb261b616a2bc60bf243264de51d10dd7e4f2a8ed59ce89856c36c57c9f6ada71ab39c3eacc8c90405b96ace751d03 (by decide +kernel))
      branchBlock75
  have branchBlock77 : Impossible (0x1000000000000000000000000000000000040000800100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc79de0f33e7e6787ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 147
      (replay 7 7 10 0x73a063561cea39b610304a5f53a4db57d5b1b937e7d86a8f91f639c1aae6839cc57947c4f28f298adc8f28c5745030568c57e4f28f89f93cadf8c08878c91cef2bea15a2526e86e8fb1ce62ba2f985687507526c28c26cf943c324fb14722a28ce774d6b (by decide +kernel))
      branchBlock76
  have branchBlock78 : Impossible (0x1000000000000000000000000000000000040000800100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc79de0f33e5e6787ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 153
      (replay 8 7 13 0x2197e436e768c93a677e051d31e56e60b0d51de0f2abe6ab721de0fb31c354ef865bf23106a8c78ad9966de70c71a728e1f6df95f0f8ef8dfbe6336ccbea0d51ba5b857cdb07784a4a17cd5f35434e51df33566e95e73dd107cce78dc8dfb0264ab63ca7e4e88fb6ac6e464ce99cf7d473c73caf744db57c39af983cafb936d586e8afbee3ec6fc51cf8a1937ef99de578e8b9ecda9e1f110c9aaf286abf22d6fa8314d5745030f9bca1f2e98355e518adc8815df3a673df50dd18ae89b63ed27 (by decide +kernel))
      branchBlock77
  have branchBlock79 : Impossible (0x1000000000000000000000000000000000040000800100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc79de0f33c5e6787ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 7 7 15 0xef3ec5cc3bcfb7440c5705ab3a67386ace783be1739e7cdbf3b46ac39ce99735ac64c51b7e4ccd5099903146d398a748604c50c91821ce326b993335464c3ed33315e56e40b58ada9e0f99db0ca3d222df9d2878432cd96e7d95a1d25a83566fc5a9d216a5ace9a3e8797312719b2dcfb2051ba7398207da063ea6e55b3a64cce9315f90dfbe27d4e98df9cd0c174df919b37e778e693318a7d873cc539d99 (by decide +kernel))
      branchBlock78
  have branchBlock80 : Impossible (0x1000000000000000000000000000000000040000800100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc79de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 117
      (replay 8 8 16 0x3bca3a9e4ccd51f93a26e87e4dc834f0c8a791f7d545664ed2052197cc815ab39e1ab865e53a229e146d386dc7e4f89d17cce79735adbf093ad6e9a1e1da3a2889f61f63ca2a5686d8cc9da1da738d5836d1310327d5b09493e998cca8e3ca7451f12939e2524fae616b0a356cb743c739aa1da354664e7304432f89f50f89332e63564ccb9b4f0c9b9794c91f44a4284f91733a6372744e7a6610357d4f0fb3e4790c08a374c1f177de56e474cb993329efa99239cc5 (by decide +kernel))
      branchBlock79
  have branchBlock81 : Impossible (0x1000000000000000000000000000000000040000020100480001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfcf9de0f33c5e6787ccfa799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      (replay 7 6 13 0x6adf95ac4da262763a256428c608dcc8a645e544ced1f30f91461daa2b560f8c2ed5872e1728cfa922c321da87432619515cf064a8ac99b60ad0d3ab672e1739f0c8ee8f2c32565ab1590ad18a2312b462b3687df91452b22b2e7c32e686aa1739e0e89dd86d0b8afc3287c62b5642e1421e61b1923150cb9ec0ad68183e86193b314e7 (by decide +kernel))
      (replay 7 7 12 0x5b90f2760c136c374648d539e85d031ce3963564cddf21d73cc526c3a2c8902a1772c1153e4ad0ed3043e2509aa32437e72d9139de50578c737415e4d9aa39c15e2d4ed0ac929284d51ab3e67d4dd2dc06ead6f38f39ceaf9bf305c10dc86491526dab266ef8f899173d13 (by decide +kernel))
  have branchBlock82 : Impossible (0x1000000000000000000000000000000000040000020100480001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfcf9de0f33c5e6787ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 119
      (replay 5 8 7 0x5ac998865bf454325f10e5c164ce0516b39628c72c72d6b40c6fd9385c4ecac919a3f86428b0c981915cf (by decide +kernel))
      branchBlock81
  have branchBlock83 : Impossible (0x1000000000000000000000000000000000040000020100480001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfcf9de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 117
      (replay 6 7 12 0x1da45422a325132b456427dc13a66e8192569011bad58c139e252c893615a0c16449b47c374454ad3bc2b68f872c605cf5ac999de644c5 (by decide +kernel))
      branchBlock82
  have branchBlock84 : Impossible (0x1000000000000000000000000000000000040000020100400001800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfcf9de0f3bc5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 6 6 10 0x3e642e39afcb264cc43c75835456c8a999de26685c40477be662860873c161da3543b4e919230428c7498ad38a28629d63061f6dc9143a5910629114cdd121910c98a75b02565cf (by decide +kernel))
      (replay 8 7 16 0xb51aa9990d87955f03bd3369d6b2193260b1bf3a60914d582d3369cdb9188f8c8a864c97cc1a78c4644f2c320b72be1f44dab0325cb34e5ac324c58c6171dd3eae781e4d51923bce781015ac79192d398a75b0210bb4e768d39920ed19239cc1069c6dc1129ae4572e1719173e193b4864c92bc324eb57c2022574d64449ae4572e1719273e197340c71cedb874b970b830457a26f990b8f2be6649110779f33a6649d6dfa8a1a71ce73cb51aa31559 (by decide +kernel))
  have branchBlock85 : Impossible (0x1000000000000000000000000000000000040000020100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfcf9de0f3bc5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      branchBlock84
      (replay 7 8 13 0x1f71cf85c39f0b9b61b6324fb20b1cb3a70bad61de3ed59073d936fc33639666cc143c1ab058c918219251b6e119c323230b96ee7ab68983043061940a85ce7b7e3ee0f2db9a739ead8888865814a5913ac0d58cdcf0efa263bc1df3965ac72cc944ce71a73be0b07793e75b0220218a324136ef9d3405ab0eb73d594cd5f (by decide +kernel))
  have branchBlock86 : Impossible (0x1000000000000000000000000000000000040000020100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfcf9de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 163
      branchBlock83
      branchBlock85
  have branchBlock87 : Impossible (0x1000000000000000000000000000020000040001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfcfbde0f33c5e6787ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 81
      (replay 6 7 8 0x73b9e898ac8568c572cfb0898fb8143ec462e5a3f05a663361d239c80b96a7824f1e9f639c43d0dbeab5885cb5a3e16ea783a50f0db18a7da4e19b73cb5a3d16b1cf404db0a7a1e40cdd51d5b (by decide +kernel))
      (replay 7 7 14 0x11f5ac15eb5ab61135ace70f92192523e286472cb556cc93ec47c53cdd0e588c50ca3d3bb0d9cb5adab44c36d5b10110113b374fb10153c73c7951ead60e59922b470486c3a5cb49cd55ae0b44c462864f89920d515b058dc99b3ea36f0cb9e6dab657a1e0af9b644415ed39927d83149f15f29e3ecaf39d330e7b361cf66d0c8949158f4fb2663f285c41685caf8f4cd851d0cb36e7ab610172c8f55b53d03 (by decide +kernel))
  have branchBlock88 : Impossible (0x1000000000000000000000000000020000040001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfcfbde0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 117
      (replay 6 5 8 0x44cad8ada9e39cd515b0cdab6a394f37422a47d6b023ecc8c2b5a1e28e3e6a78a38a3a9e865cf66cad0c89cf47cad8518790c90f266d5b53cc5 (by decide +kernel))
      branchBlock87
  have branchBlock89 : Impossible (0x1000000000000000000000000000000000040001000120400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33e1e67d3ccfcfbde0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      (replay 8 8 16 0x2260c77cc31c4dc2e818568793ac314a307798e1b73bca34cd5f0416e0ad60ad1ba3bd6b31c3be3be6eb565aa260f9abe186779423246e87918a3e65a88f837462be6e0ad68186e8cc8792b4eb075abe37462830ca116a374629de51a8e0b71f62d4462e698e8981ba898ef51ca313b40c2b4374793adcf06a95e3322b25bb567cc8c4f9b9e1ba31443c62a762023746286a9dea39189f373ca30ad1ba2053f27d4ad66428dab09f28e14656be61ba51c6650c95a315cf08a95a3746286e8c573c793ac3ec27c4d87d8ef28db74cd4f (by decide +kernel))
      (replay 8 7 14 0x3e46483ac6d95a37427cc5192a7b6e18a6fce78865bf39ee0819236cad1aa1f9864b744dcb03e4ad1ba355ab39e0c91ba1ba3247c95a3a46ab56578eb062c160e92b462bf218aa7873462bf27c4fab3285ce7a0628db743c1aa324af10c9dd2bc7d4ee8f28183ea568c222a3c9d628c192f98a3094942324454793ac7cce78fcc2e81a9e0db9470d55661f07d9017e5cb0e8b82322795cb39e3821d2f2b6eb58dc84490c8f26d9591920e92021f63a63d7e47961972c864808dd18a3254753d0301f63a464a9e47ca36dd336ad5f (by decide +kernel))
  have branchBlock90 : Impossible (0x1000000000000000000000000000000000040001002100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33e1e67d3ccfcfbde2f33c7e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      (replay 8 7 12 0x1010dd2027d8324fb49c11557c35624edfa2a7d95a2023e86498a202454628f2758e583a46ab96cc8949477cc3e6df8f2b9621ef39461dd9150c8915dd4330db9e1011111da568cc9f13741dacc9927d8f38e89f92b2db87e5cd219795cb43c704e59ced588f9ab0dd51c23ecc87d59973c0b77e50c8d2d595a11f28ecc8a3a1973c43c73b563247d0dd11f2b48a8f275a260c91c1665470c906a942324778dd18accb6e00f275abf0da8e865cf2190e71baa38e58e790110cbe26ec36af8e89dd0c9864c56ad03 (by decide +kernel))
      (replay 7 7 15 0x49c1f43c9d62be664cd880b5673d030a39bf7cc1f96fe0b28ee587cc75b7e22aa3b6e21e3ac7391f075abe0734f9284864ee9f537464b6e3ae2b1ce64547664454a387054739c3f2db894b828786fc7061943c734f2b3639d1f6ac21edf87d59951c8f9ab322356644eb73d13 (by decide +kernel))
  have branchBlock91 : Impossible (0x1000000000000000000000000000000000040001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33e1e67d3ccfcfbde2f33c7e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      branchBlock90
      (replay 7 7 12 0x5ac8afba3e11f1c151caf05abe638239a5aa8e818eb0faa0551ca30a394639a81851cad3adcf44c0ef0f2629d61d226c1923546ea8e51851ca373c39b0f8768890fb1ce8a8769e53f274b9620b28e39ce7b961f114747afcb9b0f936d58a382846ea8ecc82b464b7e51df30dd1472b5ab21919943256b9e1aa374a3856b5673c793ad1353d9b (by decide +kernel))
  have branchBlock92 : Impossible (0x1000000000000000000000000000000000040001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33e1e67d3ccfcfbde2f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 153
      (replay 7 7 11 0x72c3ca5783c9d6122bcb058758ef1916dd9972c2023ee0b0dd08895a39a192f89ba4060b53dab57c3bc8f87591f11593615a759de0e972c1cf05bbe1aa0e782d0fbbef985790d8739f58addf6651357c0d52bc569011ba3140dd7dcc71ab332142314eb51c9b0649d223d735993be0b53d9b (by decide +kernel))
      branchBlock91
  have branchBlock93 : Impossible (0x1000000000000000000000000000000000040001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33e1e67d3ccfcfbde0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock89
      branchBlock92
  have branchBlock94 : Impossible (0x1000000000000000000000000000000000040001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfcfbde0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 233
      branchBlock88
      branchBlock93
  have branchBlock95 : Impossible (0x1000000000000000000000000000000000040000000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfcfbde0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock94
      (replay 5 7 11 0xfc8ad8878fb1d639dd3018a8fabe3ec738eb3f2d59cf86dd1 (by decide +kernel))
  have branchBlock96 : Impossible (0x1000000000000000000000000000000000040000000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfcf9de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      branchBlock86
      branchBlock95
  have branchBlock97 : Impossible (0x1000000000000000000000000000000000040000000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc79de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      branchBlock80
      branchBlock96
  have branchBlock98 : Impossible (0x1000000000000000000000000000000000040000000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 195
      branchBlock74
      branchBlock97
  have branchBlock99 : Impossible (0x1000000000000000000000000400000000001001000100400001020000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33e1e67d7ccf4f9de2f33c5e6787ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 5 6 8 0x432322e683adb7073abe3bea3856a9e73d9b1a739e5ac0eb454ad53c734b543dc1 (by decide +kernel))
      (replay 8 7 13 0x15adba3e37ea79331bf1b72bee68ee8eb0eb43dc10354d36dc7350f0eb6461b51c29e1f986dbf43d3b0416e685abf2a7a1e39c39c2d473888b6e8f8a78a78d30db2d61b51c3ee8fcdb3be16b0d9b74cd5f72c8647e61b1c139a8f84455f07ccd51a63ad4f21e39dc11f73be3e30da19645470f88f91d61153a4d31ba1f2448e6a1ea3877cad4cdb75ac22222453c88b9aa38ef8c89df1ceaf8445cd53d33056b9a8f834e73c445b72b51f0dbabe39c22256a9e9984cc8ad031d60f96dce78eb43c0e9355b739e4448cdf334cad044a1e73c3addf375477059b (by decide +kernel))
  have branchBlock100 : Impossible (0x1000000000000000000000000400000000001001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33e1e67d7ccf4f9de2f33c5e6787ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 137
      branchBlock99
      (replay 4 7 7 0x43610cb22b58cda66062a1f0db066e91f (by decide +kernel))
  have branchBlock101 : Impossible (0x1000000000000000000000000400000000001001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33e1e67d7ccf4f9de2f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 119
      (replay 6 7 9 0x7e487b7e61c7c43f30db7e4ec3e245462a8eb587c55f11518ac3a66db822adb8f88f8c36c8a8e382998f88fcb7e38299a9ecd828ee093b66c11518a7cc563f30db6e32583 (by decide +kernel))
      branchBlock100
  have branchBlock102 : Impossible (0x1000000000000000000000000400000000001001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33e1e67d7ccf4f9de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      (replay 8 7 12 0xe599260c28a4544495a8f847cc9315b7047d02992db830e64b6e66e17040c87c3621f31992629f953c21e0ef315471b71b761c45460cc51d687a4e7ca19222c882b462a9e60c44428a568c55ac0749aa6995a3154f0ed0c55ad836dc1b747c0a11ba3149f6dd3357c1cd2d650902a19375b739ea384363bcd31f743e445331cf3acad18aa7b361cf66c3eecdb6e33673c5145088918adbad60ad82c39e1aa3ade72b5931cf0eb79cc553c42e79ce78c553d8343dc1 (by decide +kernel))
      branchBlock101
  have branchBlock103 : Impossible (0x1000000000000000000000000400000000001001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33e1e67d7ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      (replay 5 6 7 0x1f910f4edbf08798728f15b96113266446051871f96fc6fd3353d9b0cd9cb314c9 (by decide +kernel))
      branchBlock102
  have branchBlock104 : Impossible (0x1000000000000000000000000400000000001001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 233
      (replay 7 6 13 0xdb454ad1d6878e7073a8e1155ad0f1a73064454f2b630e4cc8aafe7483ac444d32fe0f39cf66cdb98756cbf86dc49d8756d8343cad47c39cc190c887b8273d9b1cf21e8656b1cd53c66d7f086481a8ecd90f21961d5b14f2fe61d3337447c2063aca7b361a619275834c15ceb5accd98353d0f21961d5b19b5fcc5 (by decide +kernel))
      branchBlock103
  have branchBlock105 : Impossible (0x1000000000000000000000000400000000001000000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock104
      (replay 7 7 13 0x29ead9830778c566d7f0a38c1a7630e60d1f734e08ad9472663a48f8c50c185aa3e3150f4ed7f062a221114cc1d672cb5b228f815a315cd47c0c5734e5a9e818698c54455b61c7340d3a8e698d3a1e1a628a49d0f61c4ec87b6ee6a3ec197f86c2fe1152b64ece923eb585fd4727611127674ad66995a2fe15b2fe87ad6628e718314f03a4889a622262ab68fb0e5fe1b74df9 (by decide +kernel))
  have branchBlock106 : Impossible (0x1000000000000000000000040000400000001001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f33c1e67d7ccf479de0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      (replay 7 8 13 0x1f60c51921badba9e1910c8850c324fbbe1b73754f23e6988a8c53ad4766c79c3ee7349f0f90ad45462a9edb834d1f07347347c8e68f94554f6dcd344c47c13edfa2a314eb51d5f0753961b63e4ad0fbb72734c88af946322322508c95acd50704704e69bad5a8e5a86a8b51d60e6a2aa386ab6e698a316b0eb28cc574c24edf8e688a8c574db760d0f12710fb7e8f83ef158dfc3ee6b0619266ce5a660f934c6a91588f90f6e4c574d87 (by decide +kernel))
      (replay 7 8 13 0xfb27633661d33075a1e44443cfb23ec187d8a3b0ee9874d8337469c0876dc4f8e08ea998ef8eb20b7346ea8e698c883a653c3a46e8a177cd351d9b093a3e3be74c8c5cd4550f5ac21928464a8e1df28c734e0847c8abe6ef9a613e23e77d153ac79c1541dc5b89f1a46483827c9423247577d3366c0518c98ad47105c5632533735cb57c2194366995a28e79cb50dd118a1ee688f90f28e445911b70e714713e6dcd31d643dc157e0b60d13 (by decide +kernel))
  have branchBlock107 : Impossible (0x1000000000000000000000000000400000001001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f33c1e67d7ccf479de0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 258
      branchBlock106
      (replay 7 8 13 0x891f61121a6112878889f656a9e21e2665ac34e6de1b42e82d832b436c284d51d60d285c7c9a607c98386cad0ad82c0d2748348b598385ca13550f1cea3a260e90939f661cf91871a68895a14f0d55acc195a2d70ba1e06d96a1832d5130a330641685d1343cad03554f1f947cad3ac11134c2250f06a8c3222a79cf37f0dbf20c30b9d2a38af91f11153c23e53db730e4f847c3e54f34d47044bf260d0f3155b (by decide +kernel))
  have branchBlock108 : Impossible (0x1000000000000000000000000000400000001000000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f33c1e67d7ccf479de0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock107
      (replay 3 7 4 0xc3b7244443d59 (by decide +kernel))
  have branchBlock109 : Impossible (0x1000000000000000000000000000400000001000000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f33c1e67d7ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      (replay 8 8 13 0x18a3bb36a3a9e0e6a2a8780c95ad0f734192e6b36a7882dcd57c33619357cc97351f0225c13743243256b0c90c93f2c9abe112cdb9aa3a260b590b915c0a64b9a8781114a2a39b7325cd57c192448e08e9902b82a39ba28e1d68783a830c75c0a64a3e6281927d8fc9a64490c8fb08943cdd0a39a643c7598aa7b36ad86fc4f94747ca787d87d8c92228fb261029a63ad0f1f618a88ba6c3820630287a9e20543c43c1f23049f3ec62bf2ad8a794704fb6e3f23ad4757c864069a8e74c8b0590582d6197e61b43d1373583 (by decide +kernel))
      branchBlock108
  have branchBlock110 : Impossible (0x1000000000000000000000000000000000001000000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f37c1e67d7ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      (replay 8 7 14 0x2be29e878e9b0e5fcdf88995b3a61136ac3255b0898fb08f99287b6e61c57d7f72c0c39a6f9ab6cd85acc383e5872fee5a4ee9c6302881862ad6060a4e20662afee9c32047dbf2b6336a38a3ba6dc8dfa225681a63ad5b086d5b47d9361c24e22449c9f6ac2d687b6e40c47c9d90372c28ee5b2627624eb59cb10314f34d4774d7f865f90648ef8c48c41f21f2bf9f643c57c51d9b0c53e4159914690ef22462a1e8180d2564d315943cd547c1a6748779123153b0e90d31de568c5446197e583 (by decide +kernel))
      (replay 7 7 14 0x4320fb5fcc38b595b43db921960c888df9833e243e192628ad8bf95b324324c3ba61130ef4cc23f158c956d5f15f5fc1d33e464ab61923bd3361dcb089192cd9838c60560449c28e5fdcb57c604dd13b09d96b5fcc3a3e0bfb9666d8130ead8c3a6660cef1873146fc31440aa38c53bd870dfbe60d5c2e814a151ce98c55fc07d18a7d90f7e58345559 (by decide +kernel))
  have branchBlock111 : Impossible (0x1000000000000000000000000000000000001000000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f33c1e67d7ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 238
      branchBlock109
      branchBlock110
  have branchBlock112 : Impossible (0x1000000000000000000000000000000000001000000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 250
      branchBlock105
      branchBlock111
  have branchBlock113 : Impossible (0x1000000000000000000000000400000100000001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      (replay 8 7 15 0xad1ba3142b4778dd18a75ae634c99822a314eb0948e92b41d48788f8e927cc534e2b56cc18ef902c3e3065fda70efa8e0dfa2aa3869d154ccc19de32669d0fa3e1d62667788a8c534d4f0ef9a65ac9988a88a9d60e945447cc534d4f56db77cc2be6fcefa8e3be57d333060f8b9aa3837e0d321c5789b9151540aa3a667784cd5f0dba8e7790f56c56ca388154711540a77a66bf8878e71f32b269887886d931dd7ccd351c39c82cfba1f34d333062763e61a6c9869a76a38568c54ccef10f1a651c7cd335fc4cc87ab6a7c2e3f2965cf (by decide +kernel))
      (replay 7 8 14 0x21f91422a60d5f1d339c6fc8654f34db7056db757cbf8db8ef06a88a95a314d356cbfa9f0b8e9b9e0c1902be673c1b623f02bba13e47ce79d669a8e20529ea393312c9f97cc699cf5ac26640a73c69a8e454ad3ad5f1029cf51ce990294f01d269c8a56a3e9d8e79d639eb598343d131de5fda7 (by decide +kernel))
  have branchBlock114 : Impossible (0x1000000000000000000000000400000008000001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 98
      (replay 7 7 13 0x3bac38ac8f275abf0d99b0c921e1e4bfad616b1d6778564c39361cf914ee9862452fe325a73ad1f5cc3bc66d4f3222d6bfa661733ac998759332d6bfba61229a661861b0e1cd27c8654f03ca196e5912191592223a62974d5f01d28193eaf8c39cf43c77873d0f53c1a68784550f3add35ac21e43230c4da064cc9f21915f4cd91133432a7873ca799288b36ad86451f1273bc21efc99156d83 (by decide +kernel))
      (replay 7 8 12 0xb5888b361335fc88ae67483368fc0a1d28151534c43e8fb06e684446a9d260c5cc9998337419b3268f95b30637e1d2c1a2a2b688b9a69c362fe17f34d5b15b2fe15a889d22b2444c19bae988a8dca8e14f34e69a6660c7e50c83b4a10ed43c3b488a3e3a51556ddd (by decide +kernel))
  have branchBlock115 : Impossible (0x1000000000000000000000000400000000000001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 219
      branchBlock114
      (replay 6 8 14 0xad8eb66de76e410fad643ea3862a220e91d32b4998c53ad7f79c56e1711f219222ad835afe14f16a43262ab677b0ecd9a77e40898eb86da77e40a3a264cd9b3e4759b9865dd21911369dcf (by decide +kernel))
  have branchBlock116 : Impossible (0x1000000000000000000000000400000000000001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 224
      branchBlock113
      branchBlock115
  have branchBlock117 : Impossible (0x1000000000000000000000000004000010000001000100400001040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f33c1e67d7dcf479de0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 86
      (replay 8 7 13 0x3270b88f9277cc7cccd97311f42ec9bf2df85fc5ac3b49f10b90cbf2c996e69a9e20247cbfabe1135acbfa4ed581f634dc166c6ad7f19b087c0a7789151ec167cc5cc638878ef28c75c0aaf90288993e4621f63bc74c7aa79a6db857c36caf9d23ee82cfb0e934c75b561f257df349d5b0f98eec2e819029de3e6357029d60a366c758618ef1d6b988c5131860f26d8eb6ad0f08c55b3970289f1de08fbe677c7cd4f14f3be61a177747e5bf3a4d351c36c1f66d8d369c814a795b2dc1d2618d351c186878e92053ac2b67c9f693ba615b77587 (by decide +kernel))
      (replay 5 8 11 0x808ad9cb3a674823e0f996e6998756ced077e0b42e7cc40b0db6e69a8e42ebf8ef864a1 (by decide +kernel))
  have branchBlock118 : Impossible (0x1000000000000000000000000004000000000001000100400001040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f33c1e67d7dcf479de0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 220
      branchBlock117
      (replay 7 8 12 0x1ab3a63e6ada1b57c66c7cd5b3bc85dcb0fcc8a056bf2dfcca42e1f2fcb96ee8db877dab74451c8ad7f20b40a22b2b480c2eaf90bc7a2528f4acb6e202c3b963f23f30f885df98f5bf0509d35641f67751e93afc825151c8784a2adb6e7d8a395b47ca7bba43e85e3d7e4ad66dcd (by decide +kernel))
  have branchBlock119 : Impossible (0x1000000000000000000000000004000000000001000100400001040000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f33c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 98
      (replay 8 6 14 0x35674c6dd6b10c8e71d6b59471b707493e6dd0f2be2b2c3ab6ee8fc8e88e74326dd9115961dcb01296ace79d6b598743da70758d347c999f13a615f23e1f63ad4f0e91f261c9f021cd353c36e36ee798721ceb43d5b7759b10f1d357c8f9011de3363eeaf81d6d5bbe3be61828d0f0d59d309f7ccf934d4f19b87d47105a063ac48b059461b63266187493e2d648aa39f269b6ead8e9afe15f43c39687ad651c808ef1d31df18674c1d635666cd33e54f51c3a702a45432dbab63a6bf8f261db9 (by decide +kernel))
      branchBlock118
  have branchBlock120 : Impossible (0x1000000000000000000000000004000000000001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f33c1e67d7dcf479de0f33c5e67c7ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      (replay 6 7 12 0xc91593721dd2b613e53dab6e4c907059b322a38c888fb723a8704e7afe768dc9de39a6e5013546e4ad34c324325dd1271a647c69ccd8d38e0a9ed5a265ccad9dd15b3ba19251c3255b49dd36e4e9 (by decide +kernel))
      (replay 7 8 15 0x356af9d3132a456e4bf8ef5cc0948fba1f6e43add334d5b0bf830c87d4f3a6adb7269a3e56869814f6ddb902a94753c28eadba67c9a60ad28eaf9d68980556dce780aaafb6edc9a6ad8e0a667794211f774e081a6a7889abe34eb997f47ce988097f4cc3bc87827db757d5b6e4e966c1d6898ef20215b284f91dd37274b221d634c9388097f1a73bd3361e05 (by decide +kernel))
  have branchBlock121 : Impossible (0x1000000000000000000000000004000000000001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f33c1e67d7dcf479de0f33c5e67c7ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 98
      (replay 7 8 14 0x173267028d588149f56c99ad64edb73a63264ec1b728e43c64cc393ead97f1b73bcd35ac3e41472d6db8f25650157dd12051931f140aaf8d5a055fc565878adcb07d8b99d33ac51c51d3b34c99c0acd88791f04ed1f5cc1f653c8f89f34d5f0b70d327d0f0d59a643d911b90e96dce5b0e074a063ad5f09dc0a61c75a1e0c30c94cc7913b30e27630d4734c28e324793ad1f0c90c921e21c3ec7c8e907c93adb98727c1d24f8f951cd353d9b56ddd (by decide +kernel))
      branchBlock120
  have branchBlock122 : Impossible (0x1000000000000000000000000004000000000001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f33c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 138
      branchBlock119
      branchBlock121
  have branchBlock123 : Impossible (0x1000000000000000000000000000400000002001000120400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f73c1e67d7ddf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      (replay 7 7 11 0x11511f0ad3ecd33068cc47c444fb40b158a287e4ad4561b08a9f2444324fb85dcd06ac454eb2661aa22a749a660e050999f20f27586384f94734c2dc4f9d68abe656821e5b8d33e42b4fb1d30bb820fc88fbe66988a9d660dcd1149a6814c181f24f9f61931156dc9f28e698eb7cc43e17704c5 (by decide +kernel))
      (replay 7 8 16 0x28a3823824ce050a2b6e1156dc35469b8302a26af8e6850a2a22b34c7588789f0639423e63e61df7ccdb93e509a67c8eb7041f3374d339e3add38140d321e22a75c0ae09d2a3831c3b4d31d6e086e4e7c0a8a83ec76a8a3f28a8326051f91128ac56e6a3e28e22a147029871d6878748c91864ec51ceb47cc50fb23e3143ec8f8c57e410f8154770583 (by decide +kernel))
  have branchBlock124 : Impossible (0x1000000000000000000000000000400000000001000120400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f73c1e67d7ddf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      branchBlock123
      (replay 7 8 10 0x1f957c3f2afa9e15a3146fdf918373d0f217115bf285dcd1cd1f342ea79cf315470914c56e46fcc18c9735450a398a39660c22a8f88a9cb30662a8e22a22a22a60cd504559327cc547c454c99cb53db77345148a83ad6b39660cc511522b315b974d87 (by decide +kernel))
  have branchBlock125 : Impossible (0x1000000000000000000000000000400000000001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f73c1e67d7ddf479de2f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 137
      (replay 8 8 13 0xd59330308a28f302a8e036e82d1f5cc2d63ad1f57c51cc98a79476ad152b5c13a6dc83251f0c93f2a38a78fcabe056b6efc9cf43c1cf43c1d215a86d4f914d37e547455cd077c515b77e5cd60c29e2be53cd3b823f23ac18ea38d20eb51c998f2ef9d274c3ac0ea769420d3034c87abf05c561e5c13a51f023dab3f273dcd60c8150b9f31d313e3a6af83beaf94f915476e410e27c5ba1753c1338144ce172b55f03be749a61f32261b7e50b8af847e0b43c8ac769a614627ceb39f02a8ee6a2a21951c53c3251f03b4a111229e74c527e5477347e5835159b (by decide +kernel))
      (replay 2 7 2 0xc194f (by decide +kernel))
  have branchBlock126 : Impossible (0x1000000000000000000000000000400000000001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f73c1e67d7ddf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock124
      branchBlock125
  have branchBlock127 : Impossible (0x1000000000000000000000000000400000000001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f73c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 200
      (replay 6 7 13 0xe91f656856c2e14722443c69c49c738df9a643ddf1f386d0b9cf51ce97e447ca788f8fcab660d0f0306fc93630d5b1f330e73ceb51c34efcb966286286e8c586605 (by decide +kernel))
      branchBlock126
  have branchBlock128 : Impossible (0x1000000000000000000000040000000000002001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f77c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 119
      (replay 6 7 11 0xf3abe4ec6447062b51cd311514f314eb0e79c1118b82db9a60568c53ac3725691134db70c512928434d1173d1556c6dce7b063825fc4554717f79c28c30c5185691894669a2adba6629e0c58acfca6660d87 (by decide +kernel))
      (replay 7 8 12 0x1153e4374226879333542b45648f9aa69a023ac2b422a998fc95b0fb7242e1f643c4546aa2656c15a8a8d547db78c42b62228fc3e8c5cf0af8ed13347c1f2639f643d152311116e4d30e7a1ec188a9d6e084cc61d8353c30c56d832764cc1d24449f34d1f11f27608aad8618ad94634cc3ba618739ea7b06878dc8e7ba626639e61dd330672d4f3acc5 (by decide +kernel))
  have branchBlock129 : Impossible (0x1000000000000000000000040000000000000001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f77c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      branchBlock128
      (replay 7 8 13 0x7cb6e1a615a314eb0354d35cc2e66195a1460ef21e6187c9d6b99333155f276dc8fc813b34d7387db96fc18ab5810156cd5159314d30808efab624e24e4fafe62ad6db8998ad97f5ac2fe9997307c8d547d5b87db915b08f9ab159d36fc7e47d81366aba6808759275fdcb61c1f23ac82dab74583 (by decide +kernel))
  have branchBlock130 : Impossible (0x1000000000000000000000001000000000000001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf079de4f77c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      (replay 8 7 13 0x808ad18aa382b46eb565acc3b6e10110fa8e62b5674db901aaa395a10f0e8a3e69a8e27cc56ac35443cc56dc61c758809a68f5d372c2b42d4e91d615a47a449a60c343c26d030793ac43e53c7934cc515b2fe0efa1b44cbf9d2a3851c889d28fbce21b2bc81830d0f2066290d9a63ad1eba6cd86e83748098687843c93986115222b998e7d85ccc38c3a1ec99de15a758e88e5a45404d31871d615a699011130f87d90bae61dee588787da4e34c2b4eb74e3d6fc72c3a68788f8ef18a86dd16dc23e3bd590ad4450da1f6fd83 (by decide +kernel))
      (replay 4 6 7 0x1b72fe2fe77d476ad0bb962178f5bf (by decide +kernel))
  have branchBlock131 : Impossible (0x1000000000000000000000000000000000000001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf079de4f77c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 252
      branchBlock130
      (replay 3 9 4 0x72cc515f18a85d9b (by decide +kernel))
  have branchBlock132 : Impossible (0x1000000000000000000000000000000000000001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f77c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 258
      branchBlock129
      branchBlock131
  have branchBlock133 : Impossible (0x1000000000000000000000000000000000000001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f73c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 238
      branchBlock127
      branchBlock132
  have branchBlock134 : Impossible (0x1000000000000000000000000000000000000001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f33c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 242
      branchBlock122
      branchBlock133
  have branchBlock135 : Impossible (0x1000000000000000000000000000000000000001000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 250
      branchBlock116
      branchBlock134
  have branchBlock136 : Impossible (0x1000000000000000000000000000000000000000000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock135
      (replay 7 10 11 0x4a5ab222d3875b72999831b949c0a3876b7f328e76e5e50938c1a9f0d893ad614f315117d43727d55b14764ce59831b922293b0efc864dbf336356e59871bf0fcb96d59b70d598772cdba8eb98a3b063566dce7a761f53ac9d9cb0dba8ecd89d869a260eb455736fc4ece599b1156fd83444102a1ed59da40a39d470d588ab7e23e315b74444ec61a8efc84ed110699864ec75a8ee78e59bf3ca1d6b985cd0f0c31a6a392756d876e545 (by decide +kernel))
  have branchBlock137 : Impossible (0x1000000000000000000000000000000000000000000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 204
      branchBlock112
      branchBlock136
  have branchBlock138 : Impossible (0x1000000000000000000000000000000000000000000100400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 210
      branchBlock98
      branchBlock137
  have branchBlock139 : Impossible (0x1000000000000000000000000000000000000100020000cc0001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679df0f33c5e6797ecf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 105
      (replay 7 7 13 0x43ce886049f6e4c56ac6e5f91b9139745cf19b01dae68748e6a52adbe60f29cd43df342f0db7e3720508ada1b3a5e569e1910cb9a1da0a2629014370eba22b643290db97d5e764c1821da56a020ee27c6e44d8ea1ec3b41ece74e4c5231085c87b2621e8abcb0c83144e469d9304fc5686dbf44c87b9b0689c8d3a1b43e1b91f6171a707d85e6b91485e437d4e96ac3024627d4e966d0c89adf51f34369ae199144e64373dc1 (by decide +kernel))
      (replay 7 8 12 0x1d22bc7e4cd9ba1a56ac6adc139634ae79ce06a9de372738062bcec99cee086accd9cb39b0c8e5a437d51eb9e7498e898704915cf864948704ed1ce3bc454c56e40c56e5ab3f273c3b46a9069ce19b39687c7e4f2a0d181272fab4ed58865f33f24323f2fabcec99cf36dc13a50f (by decide +kernel))
  have branchBlock140 : Impossible (0x1000000000000000000000000000000000000100020000cc0001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679df0f33c5e6797ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 129
      (replay 7 7 11 0xad70407b31443de51e518a4fb82749cf056b8273c1f386dc139e74b7e1aa39e568c57447cc1430ebce3e6df8fab9e1c139e509069e53ea13e6995a0a11ecc56adb908fe697d42023bcc70f998e73ce907b316190a107b1de3144d9cf3a4d507d0745391ecc539dcb (by decide +kernel))
      branchBlock139
  have branchBlock141 : Impossible (0x1000000000000000000000000000000000000100020000cc0001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679df0f33c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 117
      (replay 6 7 9 0x7d3045080f6dc8db9ab39ecd83d85772c9b3140a11ecc54a43141ec28415c21e73c7b6dc9d7042749f4a4e9 (by decide +kernel))
      branchBlock140
  have branchBlock142 : Impossible (0x1000000000000000000000000000000000000100000000cc0001000200000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf67bdf0f33c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      (replay 6 7 13 0x1cf1f50c523f436569cf3ea3c8e08eb39e7d4a16e4e583acad0b5075c32834a1119c1a8649a61b2194363c95adcb7e1e53a41d2315c139e744e58f26aabe3a21c14363db7e72c1e44e43a43cc32df9cb3550f (by decide +kernel))
      (replay 7 7 11 0x7d5c16e4e8abe0a109b09b86c790a1074b823c8748748ad23d73c7986c9f57c372508c539ceb0e89f90e885127cc50f2c327d50db82436e7a1e142202e083ca1d73c629ce0fa9d222473cc51bf1aa3a262b6f1986a8e88e69d25a90c95a0f63a24d8e89b927cc5039c9b0d515a4f8f275c36afb561de3ac3a4758ef354144c50d51d673e1b0a10db1e4d58eb0b514213686c86dab1e4d557c09d794e90af8f60e90f286d5f6acc539dcb (by decide +kernel))
  have branchBlock143 : Impossible (0x1000000000000000000000000000000000000100000020cc0001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf67bdf0f33c5e6797ecf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 105
      (replay 7 7 15 0x1c10e09d2d5b4e3824327787946ae0d1f37d5c13a5bf074a263be1121e5f31d2c0b360efc161d70d9f31de508285ab069c47ee89f579cdfc1686d93705010e7b26326fa8795936fce907060b4366198a0a119370477c7d5c16aced0dfb261d215a0efc16e094276b56f28c99870c30ef8aa1d22893ed598b2190586fcaf7cc3cb05bbe73c142d59cf4041e4e90750a273cc566db9 (by decide +kernel))
      (replay 7 6 12 0x1b925306a193ea7055f64c7781828f87cce7b361d2e5873d9b6e4af57d130cc90db9ecd8e8886e1973c73c768d56fc3a4cc886e3d73d9b016a768c118adc9b647a37e7d5753a5ab44d0f0a107930430cc50c998727cdf9b91870c993e87bea1aa30c0d543dc127c793a4eb (by decide +kernel))
  have branchBlock144 : Impossible (0x1000000000000000000000000000000000000100000000cc0001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf67bdf0f33c5e6797ecf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock143
      (replay 7 11 12 0xd3704cc85a8e772c39ce78cc9cf26c86ce78ad27ceb0e7a1e1d20e9795f30f2c7a3ca2264543647a7d4e973caf1f31f321b64dbf03a8893bf22a1b73cd30c51d275b361cf2bc1d2cd9a63ac66ce58d2b9e73afe1c1744404628e91c134c16a3ea4f9d2afb7272c13627d1f076b725083b5b91e4eb1bf0f29d20fa1443d83c87b3acc572ce71990d53a41824f9d620d3ea37e73c44c32cca1b34c7e43a5c13720fa8fa748c572ce76ad75 (by decide +kernel))
  have branchBlock145 : Impossible (0x1000000000000000000000000000000000000100000000cc0001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf67bdf0f33c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 129
      branchBlock142
      branchBlock144
  have branchBlock146 : Impossible (0x1000000000000000000000000000000000000100000000cc0001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679df0f33c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      branchBlock141
      branchBlock145
  have branchBlock147 : Impossible (0x1000000000000000000000000000000000002100000020c40001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e67d3ccf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      (replay 7 8 11 0x4327e5930c504049c8e9704d30fa9f91d2638eb315a707911218e27257b4e0c713ed398a3caaf9da1c14e411369d0b9da09f396d3a1721e629d25bb561d20ad14276831ced31431c628b73a4fb06290e26c3f28150babe6d8fca0542e5ba1e0b709d27ce93adb7 (by decide +kernel))
      (replay 7 9 13 0x938eb0751d13b4d30c9874a4e6d8628d30db1e53b52727d130e90373029d26d86ac3a4cc96e15a16a1e4dd18a4fa4e0e92dc6643a5e549caf3b5130fcb561f53f2af8fa874bca1d2fca4ec998613e2dc618c51d21d23c9d61930808f22241b91e4513143a84383a87927ced0e93725bb56ef88084f98a3a49382bd270a121c1429393e7687483c83c9d2dc96ef981ab1cd7cc791124f831dc185c3a5f93b5bf34d81 (by decide +kernel))
  have branchBlock148 : Impossible (0x1000000000000000000000000000000000002100000020c40001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 231
      (replay 6 7 8 0x1931f90e98150c83f2dcb9a432fa9dac08fc9f51391d636e87c0a1a63ac628e98646e46e487e6b42efa9d11cd0c721e1a643c9f316193b573 (by decide +kernel))
      branchBlock147
  have branchBlock149 : Impossible (0x1000000000000000000000000000000000002100000000c40001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock148
      (replay 7 8 13 0x3a5930e70878f99cf2bc64ce7047c9f1cec99cf34c75b02899da1f93b44a44a4c517f3b5e56ac106a1e1cd3b4d307693e75abe7e593064e190c7182dc9f60864e97ccfb2dc15a284ed3adb71f53a239b0cb9e16a1121d4d304f9d234c75815ce943c7ddcf3144040f27498a5b815a314790d321e3aca105a85b89f34c890748d32dca10870f627cc547c15e7d8e71a63ade57040568c59161979490c43c75c2efa9d173ced6ad73 (by decide +kernel))
  have branchBlock150 : Impossible (0x1000000000000000000000000000002000000100000000c40001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ecf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 115
      (replay 6 6 9 0x1017d41752fedf8af889afed583e89d5cce97945cc2195d43ea41b0c9d2b9a021135d4835734e4272e883a61d7957f6acc5 (by decide +kernel))
      (replay 8 8 14 0x16e7d8758578eb2dc66474a1e899da1f60e927c66474a1e8998ad586acdb21e2fe31487a06ad80949b641a794ed6ac914f2a3ec99f60a13b4eb10f074afe578326628e943d1f11f3ad1305fce956c1f43c83c8eb44c18e75c3630286c638eb864ad8db82843cc7e8cc13f1fa3385d811011d70d81f49f315ab2fe76a06af86fc6fd0c8c521918a80a3e2261b63b4fb6acc7069ce9864142315ab2fe1cf6fd393b5030d3c323f21ab0686dbea1a727c5b8db864e943c0948c53a5ab2dc454ed3ad73 (by decide +kernel))
  have branchBlock151 : Impossible (0x1000000000000000000000000000000080000100000000c40001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3e67d3ecf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      (replay 7 6 11 0x34a08ab566941a6f9b2673d290e71ab69c2dcd2c2e73ce909f0c98b739eafc8639d397042ea3ac0e7864e96adc11d12170c118ef98eb865a539ebf81ab6e43a61943d13031df334a73e190d5c3a21d3a477be618eaf9cf6e4fb085d5f39edc8638638638f2d29cf865031293adb7 (by decide +kernel))
      (replay 7 8 13 0x3a44367d82744d89f3a4e78794e9704e70ad20227c73886de504fc1613e2b47946686c2b415afcc36bac1a7d844c2b61b6e4949d6afb262066dc0ad40c30c568608eb27db964c18630430c796e5b71cf0fcbea1cd0892b5f901e52730c26cc704e4b785cd37042b4eb8359360422943257a2640d7f57d5b (by decide +kernel))
  have branchBlock152 : Impossible (0x1000000000000000000000000000000080000100000000c40001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3e67d3ecf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 118
      branchBlock151
      (replay 6 6 12 0x3a46e8d34a4fb64c21e2530bb262020e717f21e74a4370418e43ce9695296ac1d27db6eb98878dd021e6ab5606957f2bd137cde53a432682c49df357cd356c0e764c13a74ab609d3a5734a4eb (by decide +kernel))
  have branchBlock153 : Impossible (0x1000000000000000000000000000000000080100000020c40001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3ee7d3ecf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 129
      (replay 7 7 12 0xaf86990c9cf86c15cc55cc4e4285ab0ef07b31486410e50c1a7c486df557db739e3a23a2e0823c43b8273d390779d12b450b6eb997f1390eb2bedb9cf01a6f3a72e08e09ab6dce7ae60d37041f5390ef2be7e5b739e3c8694e0b5679cdb99939e3aca127ced (by decide +kernel))
      (replay 7 7 15 0x1a6bf8698769f60834e957c744fb0808c51da1cd834fa9d139e5ba722724f9a68fc3627206adf73eae09a6808699da898508508f23a43b43b4791d24f9d6c98c381d2639f6d58356898fb3a5b70e09cf34a314c70af1d12ddb713e44ced079ce7c368087e5069f5704e79d20c54a49c80a13550698e7d5c11f573ce96acdb0b72fe09f314e7a7210e27c3a4b70b77d48a8769f51e541a7d5ab1d13eae7a72e09a60e936c5b85b8ad0b73a49f3ad73 (by decide +kernel))
  have branchBlock154 : Impossible (0x1000000000000000000000000000000000280100000000c40001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3ee7d3ecf679df2f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      (replay 8 9 13 0xea0ea80821e90dc134d291b943222634c39e27ce943c75a526281c139e31c321422b44fb727d8568508ad6e50305693e758224224e910e1427385687d0ad1cd864a11d23a27d48927dc134c0ea7381acdb21c73c570bfb8273c7b03e9d2382698e89f506b865cf0f64f98a768768c538273c694865c139e9483b456a020c71ec8998adc8694fc9b77343ca7692906291331c7349c9a60fa3150f3cb0c887beae0899e452198f4fab9e748568948ed284628e93acb7 (by decide +kernel))
      (replay 7 8 12 0x568d30ad0d327ced05689f3b5031d6034ca115a3161b3b43ee8fd0d8c50a10cc90e5690d96ee889f3b44e4e73ec4040ea5098a75aea0ea06ab8269a021b91d4e789f3145fc18215afc9c139e878d321c3827e50f074a1e3adb72fe73cb70dbb723323ac304759f62fe69b8273c9f3b41d43a4795c139e3a2704e793e382bf9da09c942e09cf13927cc539d13 (by decide +kernel))
  have branchBlock155 : Impossible (0x1000000000000000000000000000000000080100000000c40001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3ee7d3ecf679df2f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 213
      branchBlock154
      (replay 5 6 10 0xc510c8c51da3d90c8ed18a4f9a6432749f613a1d43a41d4a118a3d89f3ad73 (by decide +kernel))
  have branchBlock156 : Impossible (0x1000000000000000000000000000000000080100000000c40001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3ee7d3ecf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock153
      branchBlock155
  have branchBlock157 : Impossible (0x1000000000000000000000000000000000000100000000c40001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3ee7dbecf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 213
      (replay 7 10 13 0x40440cc51932e65fd2936c1cf1b72dd7343c8a827c7d3b432661c40db756cb9841ac99731d6dba172dc39c5b9da3260793b473ae660a021f61f621d1e543af3b2687c875cf404db1df10db26f39028818797e4fab9e023c4fa06c9c2ef29da5687d8e71d63ce73c40ce793e76814247a834faa1d1e5b786c19379cf9a1f73461c30486d198f2db90dbcf068c9a3379443c4d30da06faab62193eaf3921b9e46673db75ccdb315b9 (by decide +kernel))
      (replay 7 7 14 0x744744dbae619936cdb8fba33436326c38814e91d61d20f3a338350db26432b99421290e98659310f2063ace7ae6569b63ea32644c3a5731931e539eb98f2608819731933ec82cc99cf1e4ad0db19330c64c15e6dbe65b8b99821732dce79d6509da0a21e4758759da21d41a864fab261427590ca0643a40c759cf5ccdb315b76e55b (by decide +kernel))
  have branchBlock158 : Impossible (0x1000000000000000000000000000000000000100000000c40001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3ee7d3ecf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 211
      branchBlock156
      branchBlock157
  have branchBlock159 : Impossible (0x1000000000000000000000000000000000000100000000c40001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3e67d3ecf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 223
      branchBlock152
      branchBlock158
  have branchBlock160 : Impossible (0x1000000000000000000000000000000000000100000000c40001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ecf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 229
      branchBlock150
      branchBlock159
  have branchBlock161 : Impossible (0x1000000000000000000000000000000000000100000000c40001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      branchBlock149
      branchBlock160
  have branchBlock162 : Impossible (0x1000000000000000000000000000000000000100000000c40001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679df0f33c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 163
      branchBlock146
      branchBlock161
  have branchBlock163 : Impossible (0x1000000000000000000000000000000000000100000000c40001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 7 6 14 0x37e759ab11366c0f2638eb5cc69c1e493b3634e24e7d59b73d5b0af84e83e93e2b5a70c36fc43c4e8638ad57df564c6acdb856a8e15a7347d5cf69c2b46dcc36fd73061beaad8d286fd7f21e51c86573735cb0c31bf17351cad95a758898569d63561b6878eb39eb9b36748a38a3ae60ad13e0fb7345cdf51f5a72bed587455f09f69d5b12902e6fa8a24f8ada1e748a389cb5673b9615b3ec51ce966cc5 (by decide +kernel))
      branchBlock162
  have branchBlock164 : Impossible (0x1000000000000000000000000000000000000100000000c40001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 7 9 11 0xfb86d7f3b41daef86d8ed28f0db562b41f6ef98ae89cb21d3e21031d63966d9117de1973c5fc47c629733a41f63adab24e694e7851cf38eb6ac72d271e7694e7c3294862843dbf0c50c724e3ac878c57e4865cf66ce9445cd (by decide +kernel))
      branchBlock163
  have branchBlock165 : Impossible (0x1000000000000000000000000004000000000100002000c00011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7ccf479df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      (replay 8 7 12 0x66c6ac939131ab24e44c791d6af8ef8e78e0b56898b994687869cf39cf7044528655f219452e0b7e12722650b5620566c1421dd5f1f3452e0b7e73c1cf2dc49d5f285ab56cd3051cd334ef983ec8781ec3b9a63ad5f69de71a773c66c336b98efa1b28d0f10c8865df21979ce7ab64387d90f2b63b9198b9c367cc43c7dc864f9a6d598a0ef1d628e6fcd315f37e7dbe60e934c759189cb3ec15a72cfb57dab39e0d31d6f99cf04fbe6ad83a4e5a1e13e72cfb0793adab31515 (by decide +kernel))
      (replay 6 6 9 0x93abe43c4e4eb0a134c087b4e0eea389f34d3931443c19327cad3967d8326569cb3ed5f10f13913e72cfb07d3acc5455ab (by decide +kernel))
  have branchBlock166 : Impossible (0x1000000000000000000000000004000000000100002000c00011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 210
      (replay 7 8 11 0x17f326396d58f983b46aa1972dab43c4545792c8748e595f0ca1eb98865f310f73c39687b564555f0154af43c8643aae622aaf9d650843df33960eb60490c3a48fc69e1b8650f03d94275ae6e78af8e889c8638a313f0cb967d83a43a61972d0f0a10bf9f634e72d5f1e4eb6acc5 (by decide +kernel))
      branchBlock165
  have branchBlock167 : Impossible (0x1000000000000000000000000004000000000100020000c00011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479ff0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 210
      (replay 6 6 11 0x865cb3142b63ac6dc31d5b1d70b85186dce7ab65b85793e15e31418ad596e36d0f0db13e75b4e0c52dc4cce70db1ab2dc738c543dcb864e9 (by decide +kernel))
      (replay 8 7 13 0x698eb3260d31dead8e90e93adb708f9ab1ab3366dd5b2841ab28431c7944c73890cad83d95b51dab1ab39ecd8d58e0ab6db9a615f6accd8df836dab57ccdab6878eb3a581034e51d5b34c1361dd471ce146d38a13ad3906e55b0fb0e956dab57c15a28ce90d314627c7b69c36e21f34d4739eadb3634e66c9d604c50569d273c3a456cef69c266f98adb6e73c1d2c0882d0bab6db887b9e63abe266738698698999ce1a6879d247a47a56df302844dc330bb26432e79de1a60f67784f8c343c37227dab39e356e59ce6284f8c30c3314eb51d15 (by decide +kernel))
  have branchBlock168 : Impossible (0x1000000000000000000000000004000000000100000000c00011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47bff0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      (replay 8 8 13 0x455f30e785ce7b7e10f147028c50e91ce31515074a2a3148150cb6e73cd31b739e0ea629d6a3885c865ab1cf07734c738629d6a3a2ac9869cdb81ec4f9f639dab34a6282b46fc82dab1cee59d21de3ac4f8e7315154cc51c20d3a4454eb6fc42e73d1564c6941d25197f39e694c522a22a18a454d307522a0f2629d6a3b563560f99f6d5a2ae5abe40a6fcd5a1739e15adb8774870f27487ddab36e73c73cdb93a6282b41e55f3a450a2a1dd3a434c74a2a0fbb566dce79a61a64e86990f1d627c3bc759cf30d153154766d5b (by decide +kernel))
      (replay 5 6 10 0x6d9a543c2dc66ce598a7d87d88a80aa3d89f3ecc54cc454284c53ad5f6ac6ace7 (by decide +kernel))
  have branchBlock169 : Impossible (0x1000000000000000000000000004000000000100000000c00011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479ff0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      branchBlock167
      branchBlock168
  have branchBlock170 : Impossible (0x1000000000000000000000000004000000000100000000c00011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      branchBlock166
      branchBlock169
  have branchBlock171 : Impossible (0x1000000000000000000000000400000000000101000000c00011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f73c1e67d7ccf479df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 98
      (replay 7 7 13 0x66c759cb3ce4ccd583ad0f5ac5fc778eb2d60eb6acdbb3621ee5ab61931f76ac0eb5acafb56f38cdc2e69dc1087a263adcb86466c336afb6e72e291e760c45260e3f075843c75a8e47d6b35689843e175cc3364e87919b3bcf99cb56c43c43c778eb9ad83915cf (by decide +kernel))
      (replay 7 7 16 0x57c35673d13146878e09a607489b1d6a3b3639ae58d59c11cd48a1cf66c9b34c3a4eb5cc5cc5cc89abe15f6ace09cb03a55f1cb3ce6ad0c94289b3221944dcf43c13909f0f6a3942af90f3ad6b47c1ab1d68991f66447c39ecda261ab39e3ad1323f0cbba0e91de0b5664e7a26af8c983a43ce85cb518e50b3273d130748ef6650b9cf28d0f1d647e3e615acca1739f229a6e0ab660c1e42452198fc2861b27cd33b4778e69cf3a515 (by decide +kernel))
  have branchBlock172 : Impossible (0x1000000000000000000000000000400000000101000000c00011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f73c1e67d7ccf479df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 138
      (replay 7 7 14 0x1ab41614734f22be673c9f34ced099c0a133815f303187b6fc31df313e699f62d60c31df34d471d6cd877cc3abe2e64445cd5f2b5ab1a70ad66d330efabe3becd9bf56ce79d216e27c35672ce71d6a3885c21ea391182ddf3e672c7dc074b56a391177ce5c161f6f98f9861c1672d8727c75ab673cc5 (by decide +kernel))
      (replay 7 8 14 0x13ecd847ced1d635673cc543d6b0cd8f20e91422b4629a68990c8865ab31447c62b82878eb5cc1d6b980508ad18a69ae6a3b5689836c3a56b18a1d277c75abeb9a1e018447d0da1718a3ca8e69a260e9055146508ef84fbee85c7944c0f27484f94247c1443c98a69a4e03a5ab77cdb1460ad0870aa77ca182d0b9a60f228cc543c759cf66d5b (by decide +kernel))
  have branchBlock173 : Impossible (0x1000000000000000000000000000000000000101000000c00011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f73c1e67d7ccf479df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 238
      branchBlock172
      (replay 8 9 18 0x1eca134c8a95a1b61e4c556db706da1e3ac202454a10fb2b42843c98af9b5603bcd322a5686d9113155b10122a0b98a356c9996e4446d98a1f636d7f1d6d5ba2af88788f915093bbe1a643de71d662ba2b5817f46706abead8ad8eb22a73d730758d37056b6fc37ef99b71f320b42e24ed5bbe35628e6993309d3ac21e34cad0698eb22afb9420797dcc556db78c41df6ace0a8e08713eef84555b37e1ba3149f7cd2787c85dcf66c6fc73d9b60e05 (by decide +kernel))
  have branchBlock174 : Impossible (0x1000000000000000000000000000000000000101000000c00011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f73c1e67d7ccf479df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 250
      branchBlock171
      branchBlock173
  have branchBlock175 : Impossible (0x1000000000000000000000000000000000000101000000c00011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f73c1e67d3ccf479df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 210
      (replay 8 7 15 0x7483ec75c366e80d5219374a395e3adbf1336ac44dcf57d5b0e95cc15b2e66a9f53a5cb1ab38272c3cee881f6f9c160d582ceb6fc2be5ccd572dcd10ba191d63a30dae6735cf5ac73c3ec6d8eb6ac27c7450c9871d1432d59cf1d6b9b4e173080828df327dd13ec2e6f3a1e3adab2193eae7ad615b266cc87d8b9a1e21e3ad5f17339dab30e7d473e1972cc50e0c1a0fb7cc75901105a330af8f3a1f05c3630e4cdf71d70698ae89f50dd1c139673cc586583 (by decide +kernel))
      branchBlock174
  have branchBlock176 : Impossible (0x1000000000000000000000000000000000000100000000c00011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f73c1e67d3ccf579df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 210
      (replay 8 7 12 0x30ec18d597311f105a433ec759117dc3e67d8eb6ac3ec64c51a1e3ac79c7d8eb6ac88c36b5856ddf0fb0fb5cc888b99d6fb8938865f343c518f38878fb7cc9995e3bed591186d833740fb1d6afb56222b98f9a1b2225cc43c7d8509d65cc88b9673c5cc898e0a1e4665fcfb1732261da8782723dbce73cbf9f70d8509d6d5ad63be72c57cc38fb7dc7cce790cb96b988088cdf33ecefb561de272226bf9ce3ec3563ca023e62b6ef9e71e73be51a1f0d9110ef9cf39639677dab1e4eb60cc5 (by decide +kernel))
      (replay 7 8 11 0x7798756c44dab0898ef1131dead8eb6dd7316b18756c61cdbae66adf512760c4e4db81d650875abeccad624ec1a3e1f35ac7cd5b30e0ed3edab2228a8cd81d6f9b4e79d6b0eb13934cb989cab61131d6b587d9111d6ada2ad58b9b0e2221a679c75b5661d831331d6222ad89c9b75cc2728f9111111d62e643c888eb79d935ac49c3ad3917f1275ac8a5391393ac8ac36d58c998721b6ad837d4c5 (by decide +kernel))
  have branchBlock177 : Impossible (0x1000000000000000000000000000000000000100000000c00011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f73c1e67d3ccf479df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock175
      branchBlock176
  have branchBlock178 : Impossible (0x1000000000000000000000000000000000000100000000c00011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 242
      branchBlock170
      branchBlock177
  have branchBlock179 : Impossible (0x1000000000000000000000000000000000001101000000c00001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679df2f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      (replay 7 9 14 0xaf8759ce20b4327d59343c1753b4d31d117f8341aa3b48893e39ddd432115774e7b361dd432878865dd39dcb44c86411127c2224f9ce9cbba818d287d0ea75b56063beac988987d59343ca319b3563b4704835d13e43b4e6b9e265432e7bea698d58f39f17340a1745e739e72da51f1432fa864c6e89161b432e79f52be4449f04493e284e7775030a30e91f24d89d3ad47 (by decide +kernel))
      (replay 7 8 13 0xee83ec75b4e3ce998759b70eb79c3bb0db9ea3aea34e57c23e13b0dabe7593b7d436e3eae7a7603ea0640a7e53b43c82c4f84ed135fce70ad3ec759cf69c7343ae0d3ea2223e43e4eb1030f93adf54cd5f6ac1da9d91126622640c7581f5031d6a3a1e1d63eabf8f3a663eaa39ce0f89dd40c284739d614613618e0b59949f86d030a11ce86ceb7d547075c1a7d5ab266afb963560eb814814f8a1939e0ea73ceb7d5471f54cd9b (by decide +kernel))
  have branchBlock180 : Impossible (0x1000000000000000000000000000000000001101000000c00001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      (replay 8 7 14 0x21e3e6c38c31b730e3ba432fab9e9d87cc5fd0cbcf0682fef3b570288641d6d5c0a6d906a053e488ba22050b52063adab3e488a197d55f06940faef8d381475ba215f1a64f87e4355e73ee4fa1e1df2be518d303e95f27d031d6a3bba0ae1d5f56ac7750c843e45432fab9eb586960d4322223ecaf98777473d0c8e7861c888fa8183a63328d0f7d5cb0225f942e0eb51c88b9eee8fb887df32661d2224519116addf36f028f986ac9990f82df742e6dc865cf7d59b (by decide +kernel))
      branchBlock179
  have branchBlock181 : Impossible (0x1000000000000000000000000000000000001101000000c00001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 6 6 10 0xb59cb0afc1685cf3864df310f82d0bab6e087dd9b7341bac38e71e7396879116941df4367ddab3827c8e5c32fa888a192196948fd22a197d5cf (by decide +kernel))
      branchBlock180
  have branchBlock182 : Impossible (0x1000000000000000000000000000000000001101000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f37c5f6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 116
      (replay 7 8 12 0x1874ec8f8fc857c2be34dab5ac44d9b736053ea76866cb5a1f734fa8ad9477e51508abea13b2d68a9331c160c1df66cc1bba7055b81415f31c69bea22a2bed593b09cb7ead869ce78af95b7e51551c57c57d4760c51cad8fcb9ecdbba449f215b7d511 (by decide +kernel))
      (replay 8 9 13 0xee8dbab64cc6a9f23ac454224ed0d53ad0f0ed34c14281434ccd9121e74327d48986d4704d9f29986950c86e4154f97ce05205432fa942ad844840a7c98e3ea865cf56c1f250c36c19de17522420541a638eea052755b0ed4cc48aee83adab0d59bf5ad5b2661d6c1c0a8a9f27d8ee857c774e78fcb7e57ced6ac9986ad5f56c86481a8e2196fc1131f302a72d59475ac39ca387dabe08990315f7ce196fd5b0579da39c90c57e1b40c39c7d9037cd6b1ab10f86c7da1960da5224dd (by decide +kernel))
  have branchBlock183 : Impossible (0x1000000000000000000000000000000000001101000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 98
      branchBlock181
      branchBlock182
  have branchBlock184 : Impossible (0x1000000000000000000000001000000000001100000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf579df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 68
      (replay 7 8 15 0x5acc18336695335fcc196b3ec695133b40ed6ac34c432dfa1eada8e1dac187d84327698a87ad68f834e4363e2f9b7e73d5b3961dd3ea3151ea1e57dab51c51c4fafe60c34c3e2d2a1e09f0ae8798ab5a061f62066dcc54ec2fe66cc19ba2fe1a51d56b314e70c50c540cf9 (by decide +kernel))
      (replay 7 7 15 0xfb073afe1f564d6b3066282b5ab37e08f8c536dab69c40dcb076b564cc56c99b4e206df88a9f572d7f3062062b66a84f8c9ab660cc523e22a60cd2afeb5847cb511f0d39bf3ba73d931ab2b660cb5a1b7d5030d588189f5adb9454d330e0db6ac73469c1ab0db7e72ce7a06c986a8c5075a3e1a63adab454734ee91f8e6c661d669e1b7d5031cd3eac9ad660d0f51c7382dc73b263068a8c38e7073b96326b598343cc5444e9 (by decide +kernel))
  have branchBlock185 : Impossible (0x1000000000000000000000000000000000001100000000c00001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799f0f33c1e67d3ccf779ff0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      (replay 7 7 11 0xd29f51d6819ce1d61f63ac73b9689843672cd59ce818af8eb44d4707d9476ac1f63ada739e9d87c91157ccda663ce3e651dab2766947cc75835457c9f40c9db4b06889bea0db28ed587d8eb1de9dc0a3722be15f694fa93e81c3640a22640df54455b (by decide +kernel))
      (replay 7 7 14 0x15f39e81ab62be0fb43673cdb07d4364f90cabead8878eb0db1d6afa3e44443cdba7641a4ec864835f73e28191315b2220db7cce7a064ec34ef99e739e4ecd31110f8b6e1aae59cf40d5f86c75a8e2721d69983963adf1436e7a8e73b261f622686c758d3a7687834db721e4cc445030f93ad5f13b0894e4e70d3069ab687856df303755f47a47a3ebe673e1b40c3ad131e711373ce751dab (by decide +kernel))
  have branchBlock186 : Impossible (0x1000000000000000000000000000000000001100000000c00001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799f0f33c1e67d3ccf579ff0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 5 7 8 0xeb3562721363ada539c818fa9f20fa8888191106a89cbea8191186d5b (by decide +kernel))
      branchBlock185
  have branchBlock187 : Impossible (0x1000000000000000000000000000000000001100000000c00001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799f0f33c1e67d3ccf579df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      (replay 8 7 15 0x1390c98eb0f940c88abe34e73cd31cf1a53eaf3a1e3e6694e7afe32673d9b56c3ac1f2818eb21ee5843cd30773ad9b0818eb4360afc1a818eb7dd0b91177472df110321e34c738eb07c91157c738eb86de764c4c6f8a1b73d470326519123e50f1ce34c5fcfb0ad0a135428e69df339e46686c2850dbe67c5a53ea4fa061e71e739d391cf1a63e673d0351c21e3ede71031cef8b4a1a6073a72f3a1f0287c5a585c7d0509f275b561a643c31c49cd33ced587395f21e5fc9cbea42e79c39c7d827d3940df71f173da50f93ad83 (by decide +kernel))
      branchBlock186
  have branchBlock188 : Impossible (0x1000000000000000000000000000000000001100000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799f0f33c1e67d3ccf579df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 98
      branchBlock187
      (replay 7 11 13 0x1d603ad9344c2256b51c99876850b724455b306102ab6b59113070d9de276076b563260db7cd031d6ad9335d41d6ad902a2ab59833e4889f61f103e276a06d38e713357c4e56b28ed587d87d93328e5fe1b10356c3b440c89a8e5fdab08f9f156cd586d87dafe2be39d4786d8307d9037dcd5873be21da39e1b5ada5224dd (by decide +kernel))
  have branchBlock189 : Impossible (0x1000000000000000000000000000000000001100000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf579df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 252
      branchBlock184
      branchBlock188
  have branchBlock190 : Impossible (0x1000000000000000000000000000000000001100000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock183
      branchBlock189
  have branchBlock191 : Impossible (0x1000000000000000000000000000010000000100000000c00001000010000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3dcf679df0f37c5f67c7ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 105
      (replay 7 7 12 0x2725fd8136e66c3364ec3ce4fad6c98272ba8f393ec99cf69c7d4865751a727702b6e21721f814e7b36432dbb02ad89d83aca113e2730db4e2eabf89cae60eb5d46ab0209f0e75ccbf839d7373d9b34e768864bfa4e6049c84e45527d6b6ac4e48185cd0dbce73d93219075ae61738150cab64ed756dc2723acdb85089f7cd75139814e090ea050d536e73c9c8eb5d61b6ac704d599b106a195d502be686c1e47b1aa0fcb4e6dd753ea8149d60547 (by decide +kernel))
      (replay 6 8 11 0xeb17f4cc5fc3961d6f9abe39d4739e818382a3a063ac2fe2063bcaf8eb51de786c1731d6a3bceb58ee8705472fef39cec983ec759035d5b7 (by decide +kernel))
  have branchBlock192 : Impossible (0x1000000000000000000000000000010000000100000000c00001000010000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3dcf679df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 138
      (replay 6 7 12 0x15b0e71d61d627669c36c98758509a639dab0284d31ced5afe0e735689933089b564ecd31dd40c758758fca053e673c6187b13e69ab6c09111a732673c1a60f26a83c9d6ef9cf6ad6b (by decide +kernel))
      branchBlock191
  have branchBlock193 : Impossible (0x1000000000000000000000000000010000000100000000c00001000010000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3dcf479df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 5 5 8 0xfa8fac36d5838286cc76acd39cf1df3823ce69e1b7d581 (by decide +kernel))
      branchBlock192
  have branchBlock194 : Impossible (0x1000000000000000000000000000010000000100000000c00001000010000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3dcf479df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 98
      branchBlock193
      (replay 7 9 12 0x1ce2fe998449cf40c3743cebf9f61ba73b2609d95a374759f6dbaea18136e0a1436a3b26e09cf356181284d51931752193f2c0b7e13b2242ea5b942d58432bab02db9ba698285cd2d615b43c354afa260c356c999de1ab0778f2ada1e758f99931f316b64c39e7cde540ac0ab640a44533066ddd22440ac096b7cc75b567d95a8a87050d9cd6041ba705817d583 (by decide +kernel))
  have branchBlock195 : Impossible (0x1000000000000000000000000000010000000100000000c01001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3dcf479df0f37c5f6787cdf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 98
      (replay 8 7 17 0x795d4ed1e730e3eae78cd99339e1b63acb58769474364ae7dd0dad6c9bcee08a38ba9a579c0f39cf4047b5d4d2a66455cb39c1ce1a651cd5a7672c64ce78698e76acd2ad63e836c75b561a6ad8d29931a5326f388a53193ac36a3914ab6e7830d0f1ce0ee698eb6ad6b15b0bf94734ef98ad95f28edb9cf3ce22a6961715b2be39ca3c363da0606d9a63ac89b560db34d5b0c9bbe72c43cc9bce07734dab5ac8191528c35657c6dc47dab51cd31d628e818e08699036ace726c793548888886a91169583 (by decide +kernel))
      (replay 7 8 15 0x699472d669422ae58d2ad673839e6988155b3bc34e34e8193b13b4cd7534a102b02ad933454c19f6769112b40ea4457536e0fb5cc9d8db8df881a8ef9ab604dae664c7586cb5983694dd04ec73cafab61cf56ce09a55ad0f1c110da17382a3abe695031ce60c28ead857d4740c7384ecb585ac9d993356f2a8e698e7704d29831f5011029a51f41f49b1b71e53ea2d65ce056acdd47cd5 (by decide +kernel))
  have branchBlock196 : Impossible (0x1000000000000000000000000000010000000100000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3dcf479df0f37c5f6787cdf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 156
      branchBlock195
      (replay 0 2 0 0x0 (by decide +kernel))
  have branchBlock197 : Impossible (0x1000000000000000000000000000010000000100000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3dcf479df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 124
      branchBlock194
      branchBlock196
  have branchBlock198 : Impossible (0x1000000000000000000000000000000010000100000000c00001000000000400000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33d1e67d3dcf479df0f37c5f6787cdf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      (replay 7 8 16 0x864df9f556c795069f56addf2053eae79c14048a8c509da021132e64365cc44cb98f2b4e85cb734c5d4e71f573cfc8794faa06afa02069c9d90e0db1d6d3a1b66ddd0ae3c98ad58ee844da76ac9d8d599b57c2063ad391ce15f48672d1343c32673c315ab44c618eb66d6b0e083b4797743ba3c98a9cae68f837e37e3cabef2879cc38797e5f521f17330e18aafc1602847b0c31e52782cfc9cf66ddd56ce9 (by decide +kernel))
      (replay 7 10 13 0x272b589db6e11f3ac9db26df82b4808c508f8c536d1369c43d3b19317f4ece59ce16e64c4548fa4e0b70aed398a39d6b10323e18a73ae615a3ac69d0bad618a47d7357dab16b16b82c1ecb59131b72fe2d705a060791de6984fa3e41681a72af86acf3a720ef815b703a475c1624e3ade764c416818eb6ad5f20b21b416815b761da756c6ace5844dab5fc64cbfad6064c2babe81afe18757d0f56df9 (by decide +kernel))
  have branchBlock199 : Impossible (0x1000000000000000000000000000000000000100000000c00001000000000400000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33d1e67d3dcf479df0f37c5f6787cdf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 220
      branchBlock198
      (replay 7 9 12 0x3025accd8c0b4e69a0260dc108186294644c73b9613b64c40cc9ae617f2d6d599357dbf08f9d60c53ac39d136ac3153b062aea64cd2ad6206206c998756c4541d64edb722a694c55cda710f14711f2d6c9b7e17312744d0f1cee581d6a38e723ec9843d132061cec991f5ac64cc3ab62023148aae6d3847dcd30e695837e4e9 (by decide +kernel))
  have branchBlock200 : Impossible (0x1000000000000000000000000000000000000100000000c00001000000000400000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33d1e67d3dcf479df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 124
      (replay 7 7 14 0x794fac2e39669de71cd0551ab69de557c865cf01555b3262b6e7b360aad58818eb051d029cf66ce5abe89815462b56b9b4eee9c121960ca12193f21cb15f1a6df99b15f15f64c7cc57cadc1664d9b7742263ba819ab075a2702abe5cda73a5c10d31d669cad9ab1cb20d1f97d5a779c57c4ed0f28e35651cadb361ab44cb9a593f2d3bba62862a190fab9a1ab39e69df5315f960c79 (by decide +kernel))
      branchBlock199
  have branchBlock201 : Impossible (0x1000000000000000000000000000000000000100000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33d1e67d3dcf479df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 106
      branchBlock200
      (replay 0 2 0 0x0 (by decide +kernel))
  have branchBlock202 : Impossible (0x1000000000000000000000000000000000000100000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3dcf479df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 232
      branchBlock197
      branchBlock201
  have branchBlock203 : Impossible (0x1000000000000000000000000000000000000100000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 204
      branchBlock190
      branchBlock202
  have branchBlock204 : Impossible (0x1000000000000000000000000000000000000100000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 148
      branchBlock178
      branchBlock203
  have branchBlock205 : Impossible (0x1000000000000000000000000000000000000100000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      branchBlock164
      branchBlock204
  have branchBlock206 : Impossible (0x10000000000000000000000000000000000001000200004c0001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e77d3ccfc79df0fb3c5e6797ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 148
      (replay 8 7 13 0x30681877c9b18340c202e598347dab1033560c540db78643ca306628c19e526c2d439a794af28440cc51f726e196ada511fc32436e8b9e15e34c818cd9363ce3a220630c7344d9a6dfb263a2e78745069363ca1069d29c95e41a7449b47c2bc69a2641a0508c547dcd745036ae291130d5bee30c2bc694b544c3be7dc2bc63b7ed5936878748c50f99f72bd1f94239c3a4734a107b3151f40c23e57ce68e6b7ec9843cfb9bf26c47ef2a2609f2245089148f13e89843efb9bf2245095e0f21ec9b47dab34c2433e733a6b915cf865c1 (by decide +kernel))
      (replay 7 8 14 0x86464cd58e8b9e4d84487795a06dc374695f36fce795e38273cd356c47c85ce79dee5c323e8c51a5023efbb56cd84061941a7d5bf704874e8b9e4da061a70e772c39dbf64c43c73b5621e10bb366fc9b40c87c40c87b4e22685c43da7396af889886da715b8cd036fcaf6dc8fc814df91321e39e4573ce9 (by decide +kernel))
  have branchBlock207 : Impossible (0x10000000000000000000000000000000000001000200004c0001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc79df0fb3c5e6797ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 220
      (replay 8 7 15 0x62862a3e32616e1d24d8ad93b7cc4ec4e8c187c1d231460c1685c79462be60fa314e7030461c1685c795f343c18af9a0650c32db87940ef64cd374447f0cbeaad9cb79c1cd4049b1f51017dd030738e6b36878735df34d1306093639a508898c313e21c1e43a9360a134c285031ecc547dab10f1f33bc64cd58c998289815a4061d6acf38fa914c1a3ea4530688cce9865131def9847c80b570ba063e65d439a8993b1f50e5a270cbce1cd44c26d1f85d93101040caf2844da3e0790fb0ca26d59a6dfb8243a18a142314d31bf4ec7d617735cf (by decide +kernel))
      branchBlock206
  have branchBlock208 : Impossible (0x10000000000000000000000000000000000001000200004c0001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc79df0fb3c5e6797ccf6799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 97
      (replay 8 8 14 0xfc83157540db71cd1cd86c6986dd358fcc36e6a06e781ba34c62ba26e4284e78699ba1a662a528086e9ce1df0c1a0615e40c1ab18942dba3ee6877c6fd0fc36e6b9e74b5604fba21d11e49b10315e062a061aa3151f07911287b563ee87d0ca4510cbce3a6fbc7ec99cf34d2940441686ce9b4e3263a6d3a526e4ef1ab32636e87d2906acd387db90d34ec3266388f88fb26698136fbb561ab26e170dd6dd0310c98e34c8650373d9b3a413e6989b2521ba73886d930fa92964ce7ab677880815ac9c8a36ead83bd931cd40e294a4e96fdc1 (by decide +kernel))
      (replay 4 6 6 0x41ae0a527489d9de129374e7 (by decide +kernel))
  have branchBlock209 : Impossible (0x10000000000000000000000000000000000001000200004c0001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc79df0fb3c5e6797ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 118
      branchBlock207
      branchBlock208
  have branchBlock210 : Impossible (0x10000000000000000000000000000000000001000200004c0001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb3c5e6797ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 195
      (replay 4 7 6 0x618d293634c18a18a9489b6950f094ab65fcef (by decide +kernel))
      branchBlock209
  have branchBlock211 : Impossible (0x10000000000000000000000000000000000001000200004c0001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb3c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 117
      (replay 6 7 12 0x2851f10cb7e778c507dcfa8699f5182dfb826947ddcf0c147c9b3b41866e83d9cf1420ea274c31cf61cc54a427c704e789f4a41f9865cf61ce9 (by decide +kernel))
      branchBlock210
  have branchBlock212 : Impossible (0x1000000000000000000000000000000010000100020000440001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fbbc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 175
      (replay 7 7 14 0x1f526c43c9c89f32613a3143e89f6dc734315e566cfb1d61e541a73864c21e1e4b71ce305b739e89b3619b79c66c66d9385c3a4568c9c2e42e60b6e73cfb0ad3adbf1931930f28c566d8179ce7820d3ea814b744c7595a0f26082dc60a1e1e5864faa0d40c7594240a83418e30cad08198650844df30f21f4c1794759f613e07910ef29f540a8798adbab63be3141a736e50b9a85c72c1d5b707d27cc547dab (by decide +kernel))
      (replay 6 8 13 0x3263bc43c7ccd5b361e7356e694213a04ec73b7e4e9d24d88184ec795a742e7483ac665789d8e726c75942db8f389cb5607564c1d5ab27c13e3db6e62a3e10e98ae887455b4edcf (by decide +kernel))
  have branchBlock213 : Impossible (0x1000000000000000000000000000000000000100020000440011000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e77d3ccf479df0fbbc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      (replay 8 7 16 0x1f5027227e2979dc139e206dbab613970413e69ba27d5ab0d5b6e39ad28698448a118a81869ab616a39a698448818d328427c3d98a57b56e08f29cd73e191d6d38e087359339e3ac13e26c75abed59a58644b2619130c307495e89c323adb76fc6dcd58d585089b6fe0d0db97f2844d8e79ab30e27cc5744fa839cdbbca2be61cc50afb5643ed29b730ee6c32e582053ea0aa4f98ad5b4e6dc3eae6835618ec99b7864e9075315e557c0891423166739b0c90ea3f7d4e8b9ecd8e78f99cf74583 (by decide +kernel))
      (replay 6 7 11 0x60c66c5fce7b0687869c21e695e772c66cd3a1773c15e396734e7a070cb6ead8e5b561ab5fcd2840e191d6db9cf0d29b78341cec99b734a73e1944dbf1ab60d5f (by decide +kernel))
  have branchBlock214 : Impossible (0x1000000000000000000000000000000000000100020000440001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e77d3ccf479df0fbbc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 148
      branchBlock213
      (replay 7 10 10 0x30e10339ead89dafedf9de1b766c2bed28e730ee58db8305130af4eda56fd0f19b07d8ef0ef26de572c85c69cef4ec37e4eda50e9112e090bb9e3ca735cb07ddb739e7359b0db8e779487dcd72c9b47c6dce7873cd316ed398374539 (by decide +kernel))
  have branchBlock215 : Impossible (0x1000000000000000000000000000000000000100020000440001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fbbc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 220
      branchBlock212
      branchBlock214
  have branchBlock216 : Impossible (0x1000000000000000000000000000000000000100020000440001000000000000080000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fbbc5e6797ccf4799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 148
      (replay 8 10 14 0xf2b0269420269ba21158f662b6e7d8694c507db6e34dcd72c5d4d28f9a1764c375b710f2fe1d27db963adbf1b721e20d3eadb8b51b743262a061ba39a72cc53ec374d36ac0d3404374628568748eb03127cc56e4fb6ace783a43a47598adcb6e382432d288986aa063ad7f0dd0569d23266e9863adb76fc4047486ace7857a596dce944c1ab1012bdc139e9c87d4d5a7257ce7a26698356e08c5404e7830cc51d2dba063ada70ef17f36e748749f6202226af9a60e918a7da1e61dcb56c30e628d2862b6e36e6961973583 (by decide +kernel))
      (replay 6 8 8 0x37e18a2be61c62b720dca1ec39d2ad82850307d0b5704735cf34c2843e8d59b739e62b7237e74a3e3a273c1cf1d6ada1ec386291f73583 (by decide +kernel))
  have branchBlock217 : Impossible (0x1000000000000000000000000000000000000100020000440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfe79df0fbbc5e6797ccf4799e0fb3c1e6783ccf0799e0f33c0) := by
    exact branch 148
      (replay 7 8 12 0x1b71cd0c543dcf0818eb73c85c3a6e682263add13eaf393ec9902b9e69874cd31d677b4e3266ace788651f66c2030bba618e1d34330ba063adb71d33568787cce78d2a1d74c432f2a1d79c794e77dc34c73c09f315e569c272d3ba287c0a1d364c18ad3873b96f38d388798ad5843cdd0c7315b78343970c97f09d15e34dd33563960dd10f315e566c1d334cdd07b315d156e173ed5f (by decide +kernel))
      (replay 6 7 11 0x356075b6eaf8dca1ead81cec99ab704e78748c56dc36ee6b961ba2d418a4f9d2d386e8c57442843266ada721973cdb9d23ee13979c40c1f50f1d6e985089f6ada70c31d6db8865cd73cc56e51f (by decide +kernel))
  have branchBlock218 : Impossible (0x1000000000000000000000000000000000000100020000440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc79df0fbbc5e6797ccf4799e0fb3c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 4 5 6 0x3a20d39b74a50f21973dcd (by decide +kernel))
      branchBlock217
  have branchBlock219 : Impossible (0x1000000000000000000000000000000000000100020000440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fbbc5e6797ccf4799e0fb3c1e6783ccf0799e0f33c0) := by
    exact branch 195
      (replay 5 5 8 0xc51cf34c3a48a9d6062c36e7a7615b0f9c330d86ac9b1d6fb87590f87da513b73d83 (by decide +kernel))
      branchBlock218
  have branchBlock220 : Impossible (0x1000000000000000000000000000000000000100020000440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fbbc5e6797ccf4799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 91
      branchBlock216
      branchBlock219
  have branchBlock221 : Impossible (0x1000000000000000000000000000000000000100020000440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fbbc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 118
      branchBlock215
      branchBlock220
  have branchBlock222 : Impossible (0x1000000000000000000000000000000000000100020000440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb3c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 163
      branchBlock211
      branchBlock221
  have branchBlock223 : Impossible (0x1000000000000000000000000000000000000100020000440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 7 7 11 0x89834e6ddc139ead9de3f20b51f418e3adb71f939ec193ae68af9830c719335673cd31d6a39a52b4e915b1d157c6ac40db727273c0fa8f8adb9e43cc369c36e61c43c698fab9ed39d29d847c879861d23ea3e93e28e694c39cee58e69d160c73c0a147c87b9e6186ad0b9e736e43c510ea3f2744145cd73c9b66cc5 (by decide +kernel))
      branchBlock222
  have branchBlock224 : Impossible (0x1000000000000000000000000000010000000100020000402001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 210
      (replay 5 8 9 0xb59472663b4628d522228e2fe51d331d67c82d662be63ac99877cc50fb26d8713373d83 (by decide +kernel))
      (replay 8 7 13 0x1111dabf83e4d31de11f1de768f9795a717f17f13913e8f87789ca3e5fde53ead398a28e2fe2fea398a37e18afc8704628ef51c3bdbf077b7ebfc2efa80fa315391c11f2314fca1ed385fc7e5bf0d31d68fb822fe43cc51f91f96fcef51d7564c79460e050e99337d5029833143ec7591f0f91bf3bc75a8ebab6e2221cb60472c62a727db0e0f97940fac38d38d3c3677877a6616b4e51f07d0f986c4e51f0bf9117c43e61b3bd475d41133963ad751810d32223ad395ac47d8751c604774fa869d0f91134e054e55b102a7299983315cf (by decide +kernel))
  have branchBlock225 : Impossible (0x1000000000000000000000000000000000000100020000402001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 232
      branchBlock224
      (replay 7 9 14 0xc98ad91f73c47da522ad39d2087ab6db9876e43f2c9828e47c51c80b7efcb26d3860cdf9a747c40a7d46fd0cbca1de4d9f2a3856e0506e62b3a4814fa9de0779f269936df98310cb7e60da53b5b710fa3e1dd4327ca8e432c1870477a1b3b447c1f31fa8e382c18e0ba61f2864fcc36b5b4ee788088655b1cf60cc51b91a526c86472ce7b4e6e4c547d87604d5 (by decide +kernel))
  have branchBlock226 : Impossible (0x1000000000000000000000000000000000000101020000400011020000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e67d7ccf479df0fb7e5e6787ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 238
      (replay 7 7 10 0x11f0e71028314e5c32babce87abe11f72c1ba2b4d377c1d2432e5aeaf3839de52192be8abe61cb3826acd50e7456170374568568a1864d377c416ef922c3622a416efa66d38864864a110cb7e569a637e8a84326e827e192842dc8649f2b4d377dab8142d657c5ac3da3ed381a61ed6b79c39c9990f66c82c8647d0878d321c5b8f2d5bbe4b226613ed596b865cb31547 (by decide +kernel))
      (replay 8 8 15 0x34e20231434c3ec39d9b315e76e4794734fa83a4739aa1a639cc5795e772c1bf3ea1aa22a56b7302b9a18621940a569a62fe1d2ad9aa4328abca3ea3a30290ca057940d31e5750998a31a6dcc0a222c1b9a62b6e11579447c39cb5afe4330bbea19b22a37e0748a115a314ed66d4734db70c50748a118acd9a737e8aa6616b3546282d435426d0cb7e27cad18aa39a6455ab3060b7115087d18b9acd9bf34d476ac15aaf83b4d345457c43ea388fabe6998a37e749836dd5b815c1 (by decide +kernel))
  have branchBlock227 : Impossible (0x1000000000000000000000000000000000000101020000400011020000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e67d3ccf479df0fb7e5e6787ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 210
      (replay 6 6 11 0x382d3828e5781f46e95e2d663afef9b7e1d23a262b6e22a09b6acd516a3ce20d3ea8791f6acc572c4cc744fab56c1879c1b72bcdd11f315f760e19 (by decide +kernel))
      branchBlock226
  have branchBlock228 : Impossible (0x1000000000000000000000000000000000000101020000400011020000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb7e5e6787ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 231
      (replay 7 7 12 0x23e36e4f98a4459b043a3e4443bb058eeb9634a34a815b756cb71e71110fac2ee5b7e73abe219794ee91ebea18e30c628ad8e09da314d381440a3ba87c10f0fc0a452fa9a63ba7d4c566dcd51c205432dbab63ea0749a70f86fd0b9d216b31c6990d98650ab63ea62c0a3ca3161951d151cd1cd7d583 (by decide +kernel))
      branchBlock227
  have branchBlock229 : Impossible (0x1000000000000000000000000000000000000101020000400011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb7e5e6787ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 137
      branchBlock228
      (replay 7 8 14 0x136808774774e79c17d4f284d8e09cf18afa862b4a80a06a38baa1e3e67d5028f3ba63be2ea45502b6ef28f99f51b7794c511518334f02b823966fc77d8334e3bec3b4a245704ad86dde539e62851de53ea8a8adb4b0b9de0a135439660dcd3ba432d28fa0d53a5e51028efb56a384525ad5f6ac39dcb1f540ae0bce0d320640a87bcad398704ebca7d474e05106887c0b19b9a705b7087b566dcfa89655f39e69cdb89d794d2c2e34a7d5833151f (by decide +kernel))
  have branchBlock230 : Impossible (0x1000000000000000000000000000000000000101020000400011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb7e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 117
      (replay 6 7 13 0x1d44549d1dd34a3eae79aa0df9a73066ace7ad6898704e986ace7a26fb8ead29ba0fa1873bc3065b8571ceaf86ad471a53ead3828bce61c1edb747c22a4387b1cebf8ee9d13ea865cf11530622a60dcf43c791c11d4c5 (by decide +kernel))
      branchBlock229
  have branchBlock231 : Impossible (0x1000000000000000000000000000000000000101020000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb7e5f6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 106
      (replay 8 7 16 0x3bc5acc506ae0534a73d6b44c0f236cc330e07926c56c7d3b443c81881481942d387d0d39837040fad3b4a1465fcc51cd17f315cf44d6b0d3ad61da0ea34af38e8b9e062d3ad6629d68f83a23c9361cf1d126d0147c382e89de142142e78b50356ef9cb6fc7926c628143029f5306e09a51d11cb85c7461b73c62ad6898eb1d22192841d28f8df90ca3d73c8f9363ea454454e7bba0df82bab67486adbf26c34d6b7046ac69b9f028699cf3150c8568618573a447ce798afca263ac793e547 (by decide +kernel))
      (replay 7 6 14 0x2023acdd22204e5c130e5fd3311f2053ea44c44c4d8eb47dc11131d6e7886502b8277a8eba8c1b4a7687944cc2d54744cdd0af8efa8e47c85dcf26c75b067c88f856d6b1cd07c9112fe1f24e9a62198fc88a1b73d6b51c16e21d9b0d34e4af87c46e5e73bc31ddf51cdb83b48893e3e57f4cd131d61f21d6d2888a1973d83315d1 (by decide +kernel))
  have branchBlock232 : Impossible (0x1000000000000000000000000000000000000101020000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb7e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 148
      branchBlock230
      branchBlock231
  have branchBlock233 : Impossible (0x1000000000000000000000000000000000000100020000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb7e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock232
      (replay 6 7 11 0x64c43cbf894a8e252e7894b260d31de314e7ad64440ef355cb1cb73c354629d6a3a7225257c3b46e476b822be73cc551c4a457ca398a75b6eba8c18d51ab42e73c314eb4a5a5 (by decide +kernel))
  have branchBlock234 : Impossible (0x1000000000000000000000000000000000000100020000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      branchBlock225
      branchBlock233
  have branchBlock235 : Impossible (0x1000000000000000000000000000000000000100020000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      branchBlock223
      branchBlock234
  have branchBlock236 : Impossible (0x1000000000000000000000000000004000000100000020440011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf67bdf0fb3c5e6797ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 105
      (replay 7 8 14 0x1f70fb4e41648adfb820fb0891c11e4c313686443c3bd471c1405bf64c3147d9198c51bf51cd3830c62c16efa170efa8e4da02d58404915e764c3eef992ba1b79c7961743e7d864d0151c1f5604891ab3266050b8f276b3610e0772b49f43e69c1932176ad011933bcc351dd357c1da3ea3ea85ced0efa173b54766cdfb02e7987 (by decide +kernel))
      (replay 7 7 14 0x57c3a6c39de0db97f2bd5f44c3a66185fcc744c27cd39bf17f66c37ef982bc3149f2859b3b5273ec3bc57c6a85b85ac3647c0db9bf8cd0fa4e57c6650ca2973d9b19b06343ee5afe579da89a1e0efc1621982d0bb6e4330d9d33bc5a8faa0d432404ed022adbabe2fee5906a29101865bf22946218f0c823d5f1e573e1b42e3159b3b50f0d3827df31e557c27cc566c6fcbf95f834ed3ed03 (by decide +kernel))
  have branchBlock237 : Impossible (0x1000000000000000000000000000004000000100000020440011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf67bdf0fb3c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 117
      (replay 4 4 4 0x1471866e843c30d9b1e4c5 (by decide +kernel))
      branchBlock236
  have branchBlock238 : Impossible (0x1000000000000000000000000000004000000100000020440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf67bdf0fb3c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 148
      branchBlock237
      (replay 7 9 11 0x3e98a193206af864c51dab57c51dcf34c34d874040a3b266ad5f15f28ee798734c8a83ad5f0c9abe73cd30d31b93bd87314790a3be608fa33057a06bfc1a28e47d811810fcc328f9cf86d1366c3e61a679cf98e0b0286d9b08cd7f2b449c778d308f936cd82dcfb03ec62698cd936bfba23ca069c81a63ec27686d933bcad09b314796e4ed (by decide +kernel))
  have branchBlock239 : Impossible (0x1000000000000000000000000000004000000100000020440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf67bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 5 6 6 0x1cf5fd130fa9bf7ccef0fb1cf3bc8783e93e1f643c1449f66cc5 (by decide +kernel))
      branchBlock238
  have branchBlock240 : Impossible (0x1000000000000000000000000000004000001101000020400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf67bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 68
      (replay 7 8 10 0x7d86295f1872be30e18edfc66d2861d477e40d313ebf9875ae0510f36e8f5f5089c0a36e7d4c566ced0c70fb374698af98728e5a8af98a11357cc3844d5f30ea3bba23f0f86283756b2bf02857d1518adb862906a052d49b66cf9 (by decide +kernel))
      (replay 7 6 13 0x3e4694758629a56dd290eb1b95fc51cbf8309d6af89d844cd507d3ad5f6dc3b45acf9122c567786a9d6df8ee9b913b0eb30eb5c62e991583e63383482cdb842f19a0b1de94abe0aa3ac76aff18857e3141a3b48f8eb0553bc9b66e051cf131a1b6dd5f20520574c81466e1798d7f0e59f23ad1f2054362056de6319b74cef7d4a1 (by decide +kernel))
  have branchBlock241 : Impossible (0x1000000000000000000000000000004000000101000020400011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c1e67d3dcf67bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 138
      (replay 6 7 12 0x3ea03e5f33a65accdc62938eb19b37e142a38b5a1e2312bce79b757d130a121e2ff15836e6fcad7ce1f436462e99df028a3874d6b43caf8cd8dbabe814794b584391166ce598a7d9029d33be17 (by decide +kernel))
      (replay 8 8 14 0x466e8bbea39228314eb77d5f6ace59229cb382df872c354354ad18a93abe0ad20231475b56a398774c2b4888628f29f58cc3ee73e313eb0d87de331f78c6050b5101354628f99cf2b61f2221131de6a8c585d5f07d5bf8cc8c5df1e73be452dfc360d515af29c187c3ea80b9e3ea3be1723106a8aa2750115b0291981e4eb77c0f275c3e85c275cf3154766c74c15f15f3b60544cad1cf0fb05789f3b5132b5750c307908090e44c758f381e50174d4707c8ef74c1dc439b70f911744faabe1e557dcb2310e795f28f198619cf2be3cc0a7d59b315b7 (by decide +kernel))
  have branchBlock242 : Impossible (0x1000000000000000000000000000004000000101000020400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c1e67d3dcf67bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 148
      branchBlock241
      (replay 7 10 13 0x814db9a60bf915b7e8188adbf09b66d1f276ba84393b314790dd19b2d44ec23366cd5bbe61cbfa8e57c4f98a3ea3ea1d6afbe685c6acdf862b6efc8df9b71b761c3bc6fccd9b74cd5f815153e41e73a66fd1f1cf44c1b766cdf95f746054048a8404793e4d5 (by decide +kernel))
  have branchBlock243 : Impossible (0x1000000000000000000000000000004000000101000020400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf67bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 204
      branchBlock240
      branchBlock242
  have branchBlock244 : Impossible (0x1000000000000000000000000000004000000100000020400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf77bdf0fb7e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 147
      (replay 7 9 12 0x3b46e6053541de3ad0f1b93ed29074cad0ad285b921b10db366fced1df19b1f757cc54a5031a7133206cd8e98315291bf86d0351cef1a70c557c2be43cc551c081b6e4f98a119a8eef876b6e4db368f834c6aa060dd04f98a699da0629dacda668f8dc8769f23e64546e840c7b1031424f98a949f6bf8c99a50948f92b464d150e99de1d6af90f1291933567c93e5fcc53ec5fccd88798a8fad6e8911 (by decide +kernel))
      (replay 7 8 9 0x9c9b721e06db6e3ad2957c37e8786dd1f1b740c75abea3834c75a8e88842e9cb3228e1aa4550f6ac51c7e50f075a524455f64c1aa8782bc75a52afb4ab5837475abe18a43c28e8a9a6768b58d30818eb4a43adb957cd50c54457f (by decide +kernel))
  have branchBlock245 : Impossible (0x1000000000000000000000000000004000000100000020400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf77bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 8 7 14 0xc3b723261f61df3b48f8ef66da70779a60ed0eb1de6ab7e87a8e21e22b8c447ce086189f314e9c3e1b93b47c91186cd31b922b43687ce99f2444fb6dc64c938d30fa87d9f94543e449c779aa3acfcb26695bf43d6b04e4d335451c9c98a28e445150d30f93ed2701da6998a1a643e85cfb4546fcd5704fcb260938c52228a9f61aa23140b2b8dccc67691134db707c9f6d2afe3be6958774430e24eef9029a55fcfb2051a586cef07db6e21b3a67787da3ed3887869b4eb598720d0ef1d70288798742efa9115fcc511f7e599 (by decide +kernel))
      branchBlock244
  have branchBlock246 : Impossible (0x1000000000000000000000000000004000000100000020400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf67bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock243
      branchBlock245
  have branchBlock247 : Impossible (0x1000000000000000000000000000004000000100000020400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf67bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      branchBlock239
      branchBlock246
  have branchBlock248 : Impossible (0x1000000000000000000000000000004000000100000020400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 7 8 13 0x3150db320af98721b43cc54a5a50cca2964c49c49e1b69444c7587c8d326db730e8f91107d887c36cc9870d37e53b20530e39e1de40473cc398a47d0f9363c89388fa8e3ea10f1a686d0fa2a48a47b0dbea814893e599082e31744452dbbea1b77047d4c534b06a52c08939470d31f6bf874d0db6e0faa1941a3ea8350c98a81b6eaf83acc3c32d28fab9e948e78c544545 (by decide +kernel))
      branchBlock247
  have branchBlock249 : Impossible (0x1000000000000000000000000000000000000100000020440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5ee7d3ccfe7bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 125
      (replay 7 9 13 0x56ba26e40ad1ba938c5175356d382b462c32afbca34a34e5fc315b757e0d049dab69c47c34c62a1e1d23ca604ad49d9b8143266add11d12fed38bf9ab72cb74a4372db8c99b757c1ab17f15a27d03864dcbcacd849cdb88fbced38314f29cf5d59b03cacd96e3364fa064ed7f74423e4ed06b36336e8c0a76911 (by decide +kernel))
      (replay 7 8 11 0x21e1c1356698878dd0791d1225f91f573d750c0a1e4ec888758a39d126d031d110f1a615e6ac64cd593e81b823ea7444fb9e89afecd88886042fe3ca06e0b3634a222604d31cf40dcb0795f339e3caf3b360f9bca175794fa9f943d1305685693e899d60babca7d4a10bac1a7d47940db76e55f (by decide +kernel))
  have branchBlock250 : Impossible (0x1000000000000000000000000000000000000100000020440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5e67d3ccfe7bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 223
      (replay 8 8 14 0xd51c13a4ad0c99866eabe3364321a636e81beaaf881afe2be2becd849c778c9abe618cd96e3adb70f2887beae08cd90f0b70b726c2bcad49df95d42dc4ecef5fc34c64d5f1c1103326382dbabe15f6dc7e59b49d750578eb20d40d5f1a6bf93e899da18e1ab57cc302265689b7e4ed08345a9d261837256bf21ab8ccf9bca13630df53b55f0af99b136768794fab36619ba8182064d93e2be619d6074527206ba83a43c8dc9db069f50ed5fd810eb0834ed2fef29f540dab57c2454ed7f0f9c3e20322b02fc9a6a3911 (by decide +kernel))
      branchBlock249
  have branchBlock251 : Impossible (0x1000000000000000000000000000000000000100000020440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5e67d3ccf67bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 195
      (replay 6 8 10 0x604ef1d60fb6acdb74dd10fa9b690cdf9472760939de404db74db91d1080bf2df8808eb0eb49ca3ba661911 (by decide +kernel))
      branchBlock250
  have branchBlock252 : Impossible (0x1000000000000000000000000000000000000100000020440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5e67d3ccf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 2 6 2 0x43c4ecfb (by decide +kernel))
      branchBlock251
  have branchBlock253 : Impossible (0x10000000000000000000000000000000000001010000a0400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5e67d3ccfe7bdf0fb7c5e6787ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 258
      (replay 7 7 12 0xad3ec3ea7456b04a48895a7d56b6fc15a315110c515a7d87c8fb74d9b34c47c2b47ca4e618808ef02b4629f2445d136e2d6445bf0dd115794794664750f93324a49f3159b49d3309f1aa3a2db834c1543a8748c51e5273e40c274813eb5a4e6dc890c547d9908a4ad22921982c9f49c1a64388a4774e8c166993e30dbf39e6dd2966d13 (by decide +kernel))
      (replay 8 8 17 0xad0438b7222db8d5ad6628628568c5455dd02fe6eb7e2fe6dd3366448adfbf2d28628ee9a519b19b36e698cd9ab5acc54a4774774791b709b10e0af2fe4d8f2cd9a61b734c836333260612591e464cd58c99ab1e6298343565fc26db7834d33b5bf0550c21dd66c705bf3563c82294321dde73f2704e7a8e898cd8f91d293893b5669ad66a9059f9132ba30ba2af286961739e085e1b34c22a3ca06cdb6e3f20b58644544a4439a630c5ac8b0ba296fc1b71b68ac2e0db98a94c5215a37462a22998fc880914a261ba8f91498af39cf1dd11f6ae175adf5 (by decide +kernel))
  have branchBlock254 : Impossible (0x10000000000000000000000000000000000001010000a0400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5e67d3ccfe7bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 117
      (replay 6 6 9 0xa14546a8cc8819aa6e83e5991e50dfbf273df51d1815150748c21d2416815151e4d52b43266183087566c1363a87c99b0ea5ba660f232673c1e5ab21c2b8755acc5 (by decide +kernel))
      branchBlock253
  have branchBlock255 : Impossible (0x1000000000000000000000000000000000000101000020400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5e67d3ccfe7bdf8fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      (replay 8 8 16 0x3ea814315f939e04d8b583a8ed27d131d70281443c89f2d6446055d4dd1cf09b1d6136fa902b9e0c71463564448f93b34c1e4eb8157537421e8982243ca3e698ba87940c7586988f91144c818879d6b598aa3bba0ad34c356a39ba205184374790baa8e2fe6fd028e094240a569da1bf15a9383a4ad03e5ab39ee081f54b2898eb774e7b56ba942a3ad6699aa1dd27c1e4b71dd16e4e861c0a1b727d332d60ad12926c1849f1dd40cd31030eb0772064e9a6b5a8e62932947455e5 (by decide +kernel))
      (replay 7 8 14 0x3553b079469b6e938cc8c70ad12728cccbf28787789152734c794915a531d7f0ad444a3b7e1752fe9386fd2734c1271d656ba21111aafcc1a0dd44c1aa3265ba2634c75bce7e4e7bea2eaf2832694a261f54a4889d225228ecc9ba1029753ea5b864ced0dc9f96fce949d130e93acd57748341d6d5bca0a3b5673ceb7d43a65181f49f3f2818eb774c543d6b (by decide +kernel))
  have branchBlock256 : Impossible (0x1000000000000000000000000000000000000101000020400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5e67d3ccfe7bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 175
      branchBlock254
      branchBlock255
  have branchBlock257 : Impossible (0x1000000000000000000000000000000000000101000020400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5e67d3ccf67bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 195
      (replay 7 8 11 0x40a40a62ba27d413adcbca05a9f69385a8769a622a4da3e4161152b4eb1bf1e5136fca768786fce916b3746a86a9862d675ba60dc9f51f4d30cc9a69d8eb06d9d23326e8c30ad10cbea6e9d6e9a8e075a2ae88e78f2c1613e4eca393387db9315dd1f906da6617f835033a61f21e4eb74415a768d51d33741da375990e9355f96fda5 (by decide +kernel))
      branchBlock256
  have branchBlock258 : Impossible (0x1000000000000000000000000000000000000101000020400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5e67d3ccf47bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 5 8 12 0x22a314eb28e276445870fb10f09160d3ea9495e28c638fa856b7e1e4eb39eaf87d8c561da5 (by decide +kernel))
      branchBlock257
  have branchBlock259 : Impossible (0x1000000000000000000000000000000000000100000020400009000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5e67d3ccf57bdf0fb7e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 242
      (replay 8 7 14 0xdc9da1336e466d348374864c540e5986cf974423e40d9b103372af87c827d5f3a451c15f6dcd5a2604f87b6de1b40c226af936768f2df9aa36e74cdf90f0769473159b139061b7ea389f03b4fb6acad0568a313e2742dd2c94215a3c9f60ea1eccd89f4ccc557d290fb03d8af95e27d294cc82c76933356dc821b66c2dc4f8f2e89da33657c0fb1ec1f49f57cc54a466c1f5bf2be6aa06bf80f24550f9aadcb0e0f939ee981ba99a3e40d9b17508aba28fb26372c38898af90f4a443c66cdd0bf9390bfa524e49f3148743e494aea454ad3edd16ad6b (by decide +kernel))
      (replay 6 8 10 0xad3bc6ac6fd032226e8fb07d91f07b13e819113140f9815ab1f540c889bacd8af86e83a8791114ccc566c9b1032224cd7f04daea2ea568878fb10f1f6d599310f1f6052cd8878eb26d753156b (by decide +kernel))
  have branchBlock260 : Impossible (0x1000000000000000000000000000000000000100000020400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5e67d3ccf57bdf0fb7e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 147
      branchBlock259
      (replay 6 8 12 0x1b63b5a728e28ebf8e78a3b56034c6293ed5c0a1d6baa7264d6b1390fb695830d511519347c2d66aa063ad2957c5d511 (by decide +kernel))
  have branchBlock261 : Impossible (0x1000000000000000000000000000000000000100000020400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5e67d3ccf57bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 7 7 14 0x8884d9f2ba9a5026ced222cd88f9029d33bc66c7d93e445a728e3ea73c6ac5b87791127d3334a1aa66488c0abf87db061753ec5d4cca1eb581e5f5139307029a561cc51751a736e62860d0f695f909cba266c3367683f30db26dfa1e0c566d470f906e477a6618e2ea699a56fd02ba2769028dfb266aafe0f91aad584e5d121ec9ad63a2354d29b961de5 (by decide +kernel))
      branchBlock260
  have branchBlock262 : Impossible (0x1000000000000000000000000000000000000100000020400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5e67d3ccf47bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock258
      branchBlock261
  have branchBlock263 : Impossible (0x1000000000000000000000000000000000000100000020400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5e67d3ccf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      branchBlock252
      branchBlock262
  have branchBlock264 : Impossible (0x1000000000000000000000000000000000000100000020400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 230
      branchBlock248
      branchBlock263
  have branchBlock265 : Impossible (0x1000000000000000000000000000000000000100000020400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 248
      (replay 7 7 10 0x24e3ac1d6d2a26cc82264ecfb09b61da540408fb56276b598734a80a726a8d396b0ed51c73d7f2be0fb0f27686a9d29387d9011de3261d2db902b0e40a61cd5794fca7607db4e1f6af98736ca380fa748a10f2a38938dfa1e1a6a386dd9357d133b5456e4139375d10e951511 (by decide +kernel))
      branchBlock264
  have branchBlock266 : Impossible (0x1000000000000000000000000000004000000101002000400001800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc7bdf2fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      (replay 6 7 8 0x6a8948e88faa53148fa8225131d702b326e83c83adf508713e44b323a66ac13a75a8eef8448948f2112ccbce13a1e48a99973cc5 (by decide +kernel))
      (replay 8 6 13 0x4a4dd1da41a22a39662ba20c57450f8eb6657f0ed16a2523ba7d475b326e87745abbe24e818eb3543acbf98a16a3545fcc572c2ea8a4355f96fce79059f93eaccb2640a7d47587d4b50eb31529113077ccca4e7794618a759aae98df9cf60d0f1d10949ba37e26cd51cb314314eb4e41366a872dab0ba9a5834fa8eb6fd2940464c3a4664dd19918a4061b40c665130d5193314eb51c4cc758093a263acd583431c75beadfbe616a35479cc543ee5afe16a3142d462bea21e1b977c4543c9f2939aae98809d3075b5673d4760d5f (by decide +kernel))
  have branchBlock267 : Impossible (0x1000000000000000000000000000004000000101002000400001800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47bdf2fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 195
      (replay 6 6 9 0x3bce58d29834a4774e584dc3e454fab320eb51cc1901060ce949c75ba61016fcc1875ba6778809366a8774fa8faa2ad598307d3a6cc8454d2ba220260df572cc5 (by decide +kernel))
      branchBlock266
  have branchBlock268 : Impossible (0x1000000000000000000000000000004000000100002000400001800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47bdf2fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock267
      (replay 7 7 13 0x9c89cb0e43cd50c5175326af8ba8c543cd2a5208659361cd54ec2725fda5099b4a25251d9357c6ac315932721da35435476b96d2a1e17f31c272cc86fdf339674cc1b4a2297d4d2862bf2c9a1e61d3b0c99393ec79ce5881b56356694ccba63be8a4f3b2660d0f1331df0892664fb5669477d933062fe74c64cf390366c7db326ea4e22a69449cd29ba2520ef8ae26c794e4c53add1 (by decide +kernel))
  have branchBlock269 : Impossible (0x1000000000000000000000000000000000000100002000400001800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47bdf2fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 230
      branchBlock268
      (replay 8 10 14 0x37e332fa9dd021b1df02b0289887c66e1b05543ed5c0a87527665d13741f61128790332645422460c8a8f29c857c7393644c4e4a39874ec75aeae881d6d5ba23562be43dc17d5068748948818cd851a8e899833b47391220672c8a9831031d6a39029f522a60d0f1e5dd604c51ab1d13746a869d3939e0e99dd3ce3c9cf66d8110eb4ec981d702abe19b1d702a1e39c64e1d6ac7446e49d61cc50dc8875d16acc5455e50d506e8d58d587d49b61ce7b9662a72e88888dd181089744c5665f1 (by decide +kernel))
  have branchBlock270 : Impossible (0x1000000000000000000000000000000000000100000000440001800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf67bff2fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      (replay 8 8 13 0x5b911744c506e8eb51c3741d45b98a7d813a1e462bce6ac44cc9b7e4d9daf2827430c30dd33745a83c98a948b710f0e99cf604d30699867486e9e72fe2ff0c86a8c526c2ea73cc374c219452509aa4326e88a4e7ba6864c586d031d6a384389f08721986d030c99e739e16e2bdb78643266dce7c324fa262022525088648661b40c79c865bf44c890fb94787c79cd5c6243efa8c98d59bf8ce0d0c50fcb270c88ce196dd751e43566fe3321f6657f26ced0c5445cd (by decide +kernel))
      (replay 8 8 17 0x74474488ba60dd09b31488ba2c386e89b0898eb7d47946dc9b834ed222df8cc851dbf30ee8862a22f88768375b70ed13a808628d583be3cbf273e194043e28649d1ab3e27e50c8f2dbc3636e36e2ea2750136dd330c3142d436c6fcdb9cb51ca11e737e18a9ca193a65fcdb8db9cb51c793546fc6acdb97f72ced26c18a80a19069a020c527ce5c325b8df9da444fb0dc87db6e74827ced2246dc34e382dcaea878c101dc4fb82d39a60c31bf3a669a527da021069f65fc878c117f34d0172d130d51823a228e3b5cb314eb73593 (by decide +kernel))
  have branchBlock271 : Impossible (0x1000000000000000000000000000004000000101000000400001800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf67bff2fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      (replay 7 8 12 0x1da2523a4889990cc9da445b72740ed51c8893a8a8b5118a2986c454094c1702b6e73d0144c40a509366a81e418715a1b452e8a064cc43681a5244c4cc949110793b434c66482ce7a2986d0351c2528993387c1aa8181e4d577c225998349b1473acc5 (by decide +kernel))
      (replay 7 9 12 0x13a6a88a9f5315d337e332332628618c574c1864544d9aa22622a6191593662ba21d3455f537edb86a8db98a758769151aa3a25a8c510daea31435462918a2adba1f02843c9aae8929404c310117f665330d518a75b563ea3543561f0705229132843c9aa8090586dd9335674e171a5835148898c39d64cdf5315cb (by decide +kernel))
  have branchBlock272 : Impossible (0x1000000000000000000000000000000000000101000000400001800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf67bff2fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 230
      branchBlock271
      (replay 7 7 13 0xc3891462c167e426c75a72ee87686293644c314eb7d421f436c39bf0eec366ac36f0db7e76aea3147e43ad39455e564c0dc8939d24e9da354815157943a7069e503a87915ef987dbce73ddd1470ea7589384d83a93e698eb814c566c374454e583a48abcacd93a19b375991011991d466c4d99927cc54cc355f1 (by decide +kernel))
  have branchBlock273 : Impossible (0x1000000000000000000000000000000000000100000000400001800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf67bff2fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock272
      (replay 6 8 9 0xd53a672c13627dbf356ef8efb720a113e618c50c713ed59cb2291d61d6df9ab77d290452a3c366e86e87c840cb73159b0f898abf9f603a9113159b0f9222bfa6611128e7586a84a5b773418a355cd72d7f44dd1 (by decide +kernel))
  have branchBlock274 : Impossible (0x1000000000000000000000000000000000000100000000400001800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf67bff2fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      branchBlock270
      branchBlock273
  have branchBlock275 : Impossible (0x1000000000000000000000000000000000000100000000400001800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47bff2fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 6 7 11 0xe683146ab6e0eb4a5a544c354629069f54629144cce7a2618a75b4a7c41f26a8e88faa5280b9ac083ee628eb222f881e6191da1ab36f069f50d298736efbc329491173545 (by decide +kernel))
      branchBlock274
  have branchBlock276 : Impossible (0x1000000000000000000000000000000000000100000000400001800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47bdf2fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      branchBlock269
      branchBlock275
  have branchBlock277 : Impossible (0x1000000000000000000000000000000000000100000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47bdf2fb3c5e6f87ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      (replay 7 8 14 0x354739d109cba2cc8df9d33561298155f18a7c41029d34a5270e8a1f34d47105a1739e1d7029d34a47e4e7902b32a3abe6a887df91bf85ce78df8355bf85c6fdcf57d151e739674ce787d4870ae33224ee89cb27dab315cd6040d56ada73060769116fcc1b9acc8c18355e70f39da2be6a8fa3ad9906a8fa3adf1745a5 (by decide +kernel))
      (replay 8 9 16 0xeb3752904a413694bca07926d4572c49c7593e819da1cb8343b5f139c0d51a61de3723730d9a63ae05604ed0c09ba7c4e766c88b7e111514695028df9cb2dc18a81a220db6043ec6da061ba315117352974c6fc665cb073b32f88dc8e8b323ca3ce3ca0d64f95a314eb604605cf0e8b32f88888cc85796a28a40acc9a6c08eb21705789b13e3c9cf514e8a06e6b36a3851c738eb6941dacc876b6e73c88839a7c4eb664e7b4aa2b061f21f2628e88dc9111029f5315d166cc1b3222a60ce88e69d12d434ac09ba1031d6e881d44389f6059b11160cc54a533 (by decide +kernel))
  have branchBlock278 : Impossible (0x1000000000000000000000000000000000000100000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47bdf2fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      branchBlock276
      branchBlock277
  have branchBlock279 : Impossible (0x1000000000000000000000000000000000000100000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock265
      branchBlock278
  have branchBlock280 : Impossible (0x1000000000000000000000000000000000000100000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      branchBlock235
      branchBlock279
  have branchBlock281 : Impossible (0x1000000000000000000000000000000000000100000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      branchBlock205
      branchBlock280
  have branchBlock282 : Impossible (0x1000000000000000000000000000000100000000800000c00001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf679df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 186
      (replay 7 7 11 0x1477e59910c8509aad59471ce081b563ad5f06a9116ad0f1451d67e4e77d457c6e4fa9ceccb9606ad47734436f8bea14740e1d57c874e7744734b9874444cd51d65cdab11174db90e72b6266266d5850a1e5ccdb1ab2e61d32dd0f1ce758c09f93e69d9117d5a7 (by decide +kernel))
      (replay 7 8 13 0x40a0f21731e4e76ac1068eb57dab72c1f131c758d357dd109987493b3e2a3be674cd58e9b9e2b66ac36c77a8e1de2ddd314712774c9f85d9b7340c75cc73879e2b43e86c4c686c793ad5f6ac1f136c24e6db56afc2e3567cc56c2dc4fa666ae1766cd390c8e992cab6cd86ad5f15b66e1773df510f1932666ac206a39ab72d5f11311351c999d366d99 (by decide +kernel))
  have branchBlock283 : Impossible (0x1000000000000000000000000000000100000000800000c00001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf679df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 210
      (replay 7 7 14 0xc99733a6dca1e0579cf56ce9a2618136c88a661aa8190f1ab2764a426640c9f69d737d44a5d1049df356c6653311321e1b627c889f6d590e8778939b70bba673d9b0af8f675864c40c4a4eb73d470e91b93a23c8cc8eb13b1d164c9f44c34e74836d0f04fb4e745034e44a4eb5cdab11524e3f2c990eb9e40c4a4eb74ce7 (by decide +kernel))
      branchBlock282
  have branchBlock284 : Impossible (0x1000000000000000000000000000000100000001000020c00001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      (replay 8 8 14 0x16e0f24389f7cddd20b43f02844c5190f9a63adf308998e24e518eb0eb0889d2664a343c6acee87750ccb213b22bca69c16a38c99069dd0fb1d33bc3bc7d93e8a81aa15c79454eb0a38f63ba0eaf290e27674cee93e69be61f30af0871364ecc71e4e904d8f2758a389f34dab0c993377482df5222ccbee1420815df834fa81aa758a285790f05902c368a50f774e91e41d2fb96b00f26a90e1e582cc351c4fa2a22909d9e521e0b51cee89f274d36dc0e9136fbc0a7741dd1e4e9796170749d607cc8aa389d93e69885cd374dcf (by decide +kernel))
      (replay 7 8 13 0x7973422a87851de534c2761e5744774f29f2a38f2828a8a4f9a6f39cf6e40d374e0d24f42eee81a6e9b9a0d5929734d3795d157c73c9d84e84e93e08710327cd379ce7ad6021c793a56b2762d64ed750eb73d0f10fb5673d0b8f9a1739e8aabefa99913b1d343c2764a4e95cc40c7586a83da53059d10795ac1297d4e943ed5abe1f54324ed730fb2063ad5f1f543274d0f73da5 (by decide +kernel))
  have branchBlock285 : Impossible (0x1000000000000000000000000000000100000001000000c00001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df2f33c5e6787ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 128
      (replay 7 7 15 0xf281a6a2bce0eb515d305087c4c71e4e9a8a4a5cb0e995f10f0d59d33e4d3086cd598e698f89d30eb79d0f3f23ca8ebaba2e680ae39dcb51494bea08784e9d6b993335674d75094a1b57cb99d37d5a710f09d3ac43c75ba6cd8748a2874cd5a061d143263a663ad5f1333a6738f24a5a5 (by decide +kernel))
      (replay 7 8 13 0x24f4a4774d3ae641a34e6641e5297755f00ae39de716b77415c73ba6a28795ab3ce0db1452dd732d62b5dd0bac8ae9b4e3cb7209db4e99873b56252e9b4a0b736e252a382b84543c7387c84508708a87b4e3cbea1ab814ee9d31ce7947c87c9cf22408728e69d0bbba7d47386ad14a0b21c51a1743cd505751421e39cf2c6234e3eedba1b11f18e26c73c1610e15c64cc71cef981ed471cf0bbba7d5291e59b (by decide +kernel))
  have branchBlock286 : Impossible (0x1000000000000000000000000000000100000001000000c00001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df2f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 119
      (replay 7 7 13 0x7cc432744d33eadb887b9eb5879ce7b9a1cd09d1a6f29f509d3ae1b57d933361031ec1eceb5cd4703727d5e757d930dc9f569d73336998695028f266c1464a4790a28afa52c98fab4e3ee24f0f99342ecd93b228734fab2669c51d9b73dd3 (by decide +kernel))
      branchBlock285
  have branchBlock287 : Impossible (0x1000000000000000000000000000000100000001000000c00001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock284
      branchBlock286
  have branchBlock288 : Impossible (0x1000000000000000000000000000000100000000000000c00001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock287
      (replay 8 9 16 0x759cef3839de73566381ab27e173a2fbb9e15f1cee58acbea1f5080905ab643cd51e427ce76e4acb4e0e6c327d5a77e409f07b05127cb9ad60ef43c1541ec790a26984e9d70da8e0438f2698eb21e39c7d8508608d327d136ac1421824f9f64160a24f9a6adb721cefca8a2d643c13aa39a62e62b2af843e1b1d6a38fa9f15ac18635674cd321ed38f8863ab2af81ecc739e39a87a8e818f23ca7d43a651cd38742be436a387b3ad5928428e73c44c698eb79e1d39dd110f66575 (by decide +kernel))
  have branchBlock289 : Impossible (0x1000000000000000000000000000000100000000000000c00001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf679df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      branchBlock283
      branchBlock288
  have branchBlock290 : Impossible (0x1000000000000000000000000000000100000000000000c00001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 7 8 12 0x3c90e27c80844c75a1e13e404ad8c991131df766c445cf73485c664d5a177dcd3882df756c57c6661f47ee7beac090c9991f939ad38e79a73f2fa8d390e8f3c3669df5745751111069f54321e743c75ab6c0a520fb35685d290fca177d4e99e739d59073885cfb9e71d6508e731d590c11331e4d5a171332193ad0bbee94ba221e86415f7de0d3ea3ea73ab2129875d173da5 (by decide +kernel))
      branchBlock289
  have branchBlock291 : Impossible (0x1000000000000000000000000000000100000000040000c00001000100000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf479df0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 211
      (replay 8 9 15 0x3a2b993335674c3ce6acfb795b9043e2b416dc85b8305030b594263815a2756b82d0d9a615a28e5089d3ad5f22b1470d5a8a3e56b82d0da1f0c82dc77a1b1058ef0ef86ced31cfb06ac624550f16b0ed0ad13aa3851d730d50d52b5ab5ae0b21d86c23f0eba669834cad142274eb74491448a4e8dfa452b60b24586c5ac9161b74df90d53ce73d837340db31c35715a1f1f186d0f0d5c1687435687a1d86cd324539d450d589d57c7385090f1ce2761b21d21d86dd13ac4cb1fa457e443c5ccd33a66e5811813f23a27e50f60df5 (by decide +kernel))
      (replay 7 9 15 0x432e690e843c79c63abe60e1b604fcbea39a0c7735cb03a669bcefcb72073cb737f0c9b93f2878875e707e6195ad0eb7e698f28c137273beaa28af9f515f0878c13bc3acb70779da0d54e50f1f108f9aa3ade757cc703e96e10cbeedb81424fa2b5cc95e1b79c2e6274f96fc1aa2b60b6acc734d6b3060c19b6638eb03e4d56dcfc831cad0a123e6ab5669818e432db90cb7e699833b44e4d543d47735d1 (by decide +kernel))
  have branchBlock292 : Impossible (0x1000000000000000000000000000000100000000000000c00001000100000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf47ddf0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 230
      (replay 8 11 14 0x818c990317f4ccc721e01d247d7351c77c94ab610e51c77e0b43e9993acd9a660c2be60cac8d583a59b34c85cc99cf43d47355151471e7356229835bf118b723e31483cbf273d0f07e62b3967d5e722b6fc21ea3a2a3a2f8abe63856831c2dd4739eaf93a7583b5ab3a602b5ab744fabce74d6b1f515a15ae9835456bce15ae9ba2a3843e86ce9c8a8ad471d13ea452914e993ab5b7e6981bf3a4769f66390f08a5bf3a673c9d3ac7ccd58769068510777e4e7ad6df86fd931ab37e3566fd1f7cce7a8e3f27cce7a1774cd366d45 (by decide +kernel))
      (replay 6 9 11 0x6ac3ec738455b734d9308a5b756d9b22939e452699330454eb1b90faa4551d6b34df32054cda73561ab2b66a89d64d5f (by decide +kernel))
  have branchBlock293 : Impossible (0x1000000000000000000000000000000100000000000000c00001000100000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf479df0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 186
      branchBlock291
      branchBlock292
  have branchBlock294 : Impossible (0x1000000000000000000000000000000100000000000000c00001000100000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 210
      (replay 8 9 14 0x30616e73c57df31d6a29da3061189f53b4e9514ad05fc85d933eced28a4a41f67692960cc10c71bf3a6462d58a3a725650308ad0fb4ef98d38f29d15fde703d8f2a0d2197c4db69ca3c1673c1a7604bf9b656422a4da8e63a660c7564e8a1760c3a42bead9733a62e674c74d5f6ac5cc37269e45146e9b9e3727d50c9e53a2ba959284744fa9f912934ef99e742e245865cf60d0f3541cf3563ad453b45d4bf9833046ac9999306ad7f10d9823f251b265cc73dd33063e8d59d30ba98ec998326e45354e7 (by decide +kernel))
      branchBlock293
  have branchBlock295 : Impossible (0x1000000000000000000000000000000100000000800000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f33c5e6787dcf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 210
      (replay 7 9 13 0x39a899732665a9831b6219276df9831451f30fb6ac999831733070b98e73d9b3b428a454ad44428a3726fd151132e6949831f4e71d32661934ec44c75abead98304ccc195e8986d98340c0db23d031cf1933bca3056cd5946f28dfb9e8998343c1333e6d383ca87b4ef39de2666ac7950f2dc638cd98373c2064edbf1031b6d5c2eb98794e79ab44c226d5ae660ce73b4d5 (by decide +kernel))
      (replay 8 8 12 0x2770b83adbf5144a48ad0fa6628e4cce99292228a8445bf2316ac8c5cf5159b115b7e0db1d646269a8e23177d3366c81434ed58df9ab85d156e5e51e53e673c6e46d93b1ab1b6afc2e3567cce78f29cf85d9b34efa8e99830a3a2633622715a66206c1abe0fca8e818eb063b363ec75a662666aca39117cc73c88b068a8d58a3b961113eadf9473a6b58898eb1a644434c89b56226a39d366d456648c4889e51e51ab0c75cd473061bf796197344cc5cce9b4e1d62b64ccd5088ba6d3bf234ef2b723061bf3b4a3a8a2b61ab51cad93357cc1b323f2795a77d575 (by decide +kernel))
  have branchBlock296 : Impossible (0x1000000000000000000000000000000100000000000020c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0f33c5e6787dcf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 210
      (replay 7 8 11 0x604ed07cd9b063c1618ef9a1739eb99daa28cda191391990af39ecd8e787d27d13079205416db922b9e0fa1e49f2728aabe0f29cf2e631c64ccc8b9c2e519da60c7d43cd50c9a1757cc19e51733064f8cd9d30d55cc73d8343d29 (by decide +kernel))
      (replay 8 9 16 0x13b10357c57c1b743eafbe619957e0b454ad6e41a64cc7590f7dcef8d59111937cc0c318e43826cc71f349c9f0793725b87587598e30661a8e445df82d151933e70bb361f309d34d451f941687d1579440a41686d0f90f664ad07b2e61e61711528a13915aa290ba2aaf90f1f325985d9b795f56043badc86dca38eb18334c2b50f665f53f2043e1b2dc0ad1429cc36afbea11f0d54e4416818a151c274354759f52b450c36af81daf3c5687c0d52b44eb7305922c363ce3ce7e61b1f982df55cda779575 (by decide +kernel))
  have branchBlock297 : Impossible (0x1000000000000000000000000000000100000000000000c00001000000800000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df2f33c5e6787dcf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 5 6 6 0x2527d433682d99082d9943da5834336c08c0aea695cf (by decide +kernel))
      (replay 8 9 15 0xc9bce0698eb64d290fcb268aba611574dcb0d3075c1a034d477cc4ee1739f06c8ac9b7e1e757c85cdcb7e37ed3bca1734cc4a5d3129222dfb4a33273ce987cd471bf0f2c2e3cf0da8ec986650db96999d357c74c7c4dfc2e73cd3ae6fa87d5291f517381440a5cd157954707d5bf2b53309d39ee9b36c08604fcb26444e9874df91e71d674df509da1b21b3a6fcb9a15a3ac86c6a8eb7947d58157c13af382764586c7584ebf23727d5815cda70e9c0a39e74df5040c88b2610364c8893b43dcd7e59951c64c7e46e4fab02d38dc9f51937e5994cd75 (by decide +kernel))
  have branchBlock298 : Impossible (0x1000000000000000000000000000000100000000040000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df2f33c5e6787dcf8799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      (replay 7 8 13 0xdc88c5cd3ea16a2b5b943c3ca3f2e6887c75c8afaa1e21e445bf076921a1b3f26048c50c9f56dc9c96e445a75cc2b4758df8e995ac9abe8f8fc9e5118a198ac3f26dc3e86c2d46a90c8d58c5cb1d60faa1934ced1f23ea8c4d51d6b5b9a3ea3f243ae7b3216a274f28796193ea56847c4461b27ceb64d5f1b93ba7d4774fa905a1b0c71d63ba8649d8a41da274d3875e52197e5935cd47 (by decide +kernel))
      (replay 6 9 11 0x2312313ea21d7d445619794fcb2623e4543567691534c3b48a9423ac37e8793a13a2b5f90f2c6213a74cee9f93cadc8dcbeac0b4e2310ed1ce43cafc570287595f7d47d50c83ea2230cb263ea8650f735477e599 (by decide +kernel))
  have branchBlock299 : Impossible (0x1000000000000000000000000000000100000001000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f73c1e67d7cdf6fddf2f33c5e6787dcf8799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 238
      (replay 7 9 10 0x11f085d4722b42edba8a69d730d39152b55f08f96a1d64ed1501a6db9dab9817347e0b69ce9abe0eb326afa2a56b72064cd318e40b15a8e8a8f98c9c368a418e5089d82c4b2f98c9c521422760b51d4542e42e0f24cc72c75a3ed388f8eb5ac3e619972c34c7593a34e3cc168fabe0c99daf98a38372ef9aa4a55f82c3a651d5f85d152b59b (by decide +kernel))
      (replay 7 8 14 0x28e64c0ed5156b6ac4541f634c878eb28ea2ad6e98b98e9abee585140eb6dd455cc1aa147454eb64d5f835bf10fa1739eb986dd05a1f47ce7abe45603560b1d6afc1a40b18a1f39ea38fc922b7273ced057d4739f18a528a83ac69be673c835ab094514be618e49d11835bf16b22221e3ac41afc9a687d0b9cf51dd35159b (by decide +kernel))
  have branchBlock300 : Impossible (0x1000000000000000000000000000000100000001000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f33c1e67d7cdf6fddf2f33c5e6787dcf8799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 242
      (replay 7 9 12 0x42edf84164e57369c3566fcad51457c51c28e75abed3a2adc905a1b34e85c50877c998d31d6af93a0dcc1664cd3a172843730599320b69c2b44dc2e3c9290871bf2665b84a55f27c04389f77cd357d47275150c99f343615e1ec3cc166a89d0d320d6fcad5159b (by decide +kernel))
      branchBlock299
  have branchBlock301 : Impossible (0x1000000000000000000000000000000100000001000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f33c1e67d3cdf6fddf2f33c5e6787dcf8799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 210
      (replay 4 7 6 0x4540b76adb93b48885b8f39d35ad29 (by decide +kernel))
      branchBlock300
  have branchBlock302 : Impossible (0x1000000000000000000000000000000100000001000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6fddf2f33c5e6787dcf8799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 250
      (replay 7 7 11 0x1a71d36ace796a21b794e7a8a10da1f6accc9cf2b59b02b4795144e877dab0999ab85cd3be65a90ba1f11f64c15a3c89d69c948d59bf0fcbce85d470eec16d38f99bf079112d5a1766d4534ce7ae60db1d63f24a4e99a63e687d0bb36372795a70d31d679ce9b9e105a171936dddd0eb79cf9a3e73d992b55f (by decide +kernel))
      branchBlock301
  have branchBlock303 : Impossible (0x1000000000000000000000000000000100000000000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6fddf2f33c5e6787dcf8799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock302
      (replay 0 2 0 0x0 (by decide +kernel))
  have branchBlock304 : Impossible (0x1000000000000000000000000000000100000000000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df2f33c5e6787dcf8799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 186
      branchBlock298
      branchBlock303
  have branchBlock305 : Impossible (0x1000000000000000000000000000000100000000000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df2f33c5e6787dcf8799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 6 8 11 0x8783a62bf059cf664354c98cc92918f05918b9ecdb9a0ad5cc6655f39efab02118b32e683ad9939efa857c87beafcaea2224a42b4faa197e5a5 (by decide +kernel))
      branchBlock304
  have branchBlock306 : Impossible (0x1000000000000000000000000000000100000000000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df2f33c5e6787dcf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 119
      branchBlock297
      branchBlock305
  have branchBlock307 : Impossible (0x1000000000000000000000000000000100000000000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0f33c5e6787dcf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 173
      branchBlock296
      branchBlock306
  have branchBlock308 : Impossible (0x1000000000000000000000000000000100000000000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f33c5e6787dcf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      branchBlock295
      branchBlock307
  have branchBlock309 : Impossible (0x1000000000000000000000000000000100000000000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 128
      branchBlock294
      branchBlock308
  have branchBlock310 : Impossible (0x1000000000000000000000000000000100000000000000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 98
      branchBlock290
      branchBlock309
  have branchBlock311 : Impossible (0x1000000000000000000000000000000100040000820000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0fb3e5e6787ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      (replay 7 8 10 0x43e0d3ea864b70c539c51c878629ce4d8df8749069f543262ad610cbeecd9bf0e95ac9b31c1ba818e70db3370c8af8fb90fbf2cd9f61f93a43cf0c9da1ba1ba898899cea3b7e3ea0f93ec3a51382cfcad63a22262be66d1f86423e7455f21943ecd9f634e1d13eaf39ab44d6b06ec32dfbe6579cf (by decide +kernel))
      (replay 7 7 13 0x9b6ad476fc3f2f99ab5ac1ba3d87d5e736c28e4d83be2b1ec40a9c9b6efa661da8646e879cd5ad63ea34f02a66864d52192d43eaf3a191a714713e39d9b03e8ae7d56b6ac5ad0cb9e62a521112526e8a3840c40cef1ab39e64c9b51ced2d60ef0fa0c728e5a82ea6ac6939ea3a724d9ba999aa0b5a8e1aa998fa628998d560dd1 (by decide +kernel))
  have branchBlock312 : Impossible (0x1000000000000000000000000000000100040000820000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0fb3c5e6787ccf2799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 6 7 10 0x16b1a73066fc64db91bf28c4d874e0b39eb59aa51418a9c83e61f5a73066d84327d5f31f537eef89cba2579de1d226df935533 (by decide +kernel))
      branchBlock311
  have branchBlock313 : Impossible (0x1000000000000000000000000000000100040000820000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 117
      (replay 6 10 11 0x1451d22526e83e4c1ba20949ba3a942638748ed02dc6dc7b1bf26d813a22524f9ba999aa09d9833b5d1304604cd98318169c1ecc1ba21293ecb598339cc5 (by decide +kernel))
      branchBlock312
  have branchBlock314 : Impossible (0x1000000000000000000000000000004100040000800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf67bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      (replay 7 7 12 0xad9473a621f43221943e310f2768e9a8e4da061d143e9990318126633281ab619928b0f87c918a1916b744ed231432949ba1ab3e44324390c93e9498a7da4e1ba3ed3b06fcc70b59334e4d58341baf98a3b561da0f274cc516b0bba23f220d31c7e4dd6ae1f088c1a0efab6d58fb94764c56c2b52728ef9836c40ced56ca3c2ee8b328986d9111da374226768744a14ccd50a113369c2dc69ce7ad651dd3314eb (by decide +kernel))
      (replay 8 7 12 0x7c8e89aa3f218a4060d3ca818d39d615b0ed10e15dab23ee8be6080ba26a90c9f21aa1aa939463a275ba6b58d5875ba63a23ac3add369cfb106a4e2d6759333a628a2225aceb0fb2061368085a911101355130e7ba6103354638818fb08895a89b32f9ad61aa64c3e488be635664c355332221997cd6b27ceb835bf10305a90356d130cca2699889a8e44432674c49dab4a43544a457a26999b609cbe66e8c50fb2069382bd9944d6b1110dd1aa3153306fdf313e6e8c55aceb7455f (by decide +kernel))
  have branchBlock315 : Impossible (0x1000000000000000000000000000004100040000800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 5 7 9 0x1ba8190f16b2222231598e1ab79caf19b20d10326cd549c9d84a4dd3add1 (by decide +kernel))
      branchBlock314
  have branchBlock316 : Impossible (0x1000000000000000000000000100000100040000800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c5e67d3cdf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 136
      (replay 3 7 4 0x76a261da75945 (by decide +kernel))
      (replay 8 8 14 0x24e4eca28336898eb6656b181087b7e1bf44d5f1cf0c135673d135ad450514b5933306638c53ec5acc18136818eb0af44d9966cdd744ed044d9b0898eb27676b7e0fa1a46ace78744ed18acca261ba3f2516451d628dd31d160d6b43c0ed6fd031d139eb5860d6b04d81a4e956cc19da23e3156b40d2707d0dd1e462a6632606928e4d8c0b9ecd98309399b3064d9476fc3a23a2e79836656b1df0b57e4375994cd130744a10f23a273d135acc18794e8942999d6af9aa1d10eb6fc28eccb368982d51360c3a21ba3a2768e88eb3159944c3ad835ace7 (by decide +kernel))
  have branchBlock317 : Impossible (0x1000000000000000000000000000000100040000800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5e67d3cdf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 4 7 7 0x222af857a661111da4ccdd18a758878375d13ed3b (by decide +kernel))
      (replay 8 8 13 0xeb51c1011d656851d993759b6fc2527dba6043c75c0a89b363723ea81abe07b3b414766ced26c2be768dd49c1bacd84d8b51033755f44c374eb6fc49c6fd130332dfa050d58e8c0a93902b9e4fa2676b3615f44c49c49c40d1357dd10875d344c44e0566cdb3ed5b0899b92456fd0f102b366fc375d13ed3b1271d34ec665029cf0db13e758136639da9d874474502c626ea4ecd80fa6e9f640a27ced1d121f3a257902c1a6d8f29f9102b33069068779aa444332579b6e8a26118c16c0a050a136c31c664dd27ceb57d33 (by decide +kernel))
  have branchBlock318 : Impossible (0x1000000000000000000000000000000100040000800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c5e67d3cdf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 248
      branchBlock316
      branchBlock317
  have branchBlock319 : Impossible (0x1000000000000000000000000000000100040000800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 230
      branchBlock315
      branchBlock318
  have branchBlock320 : Impossible (0x1000000000000000000000000000000100040000800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      branchBlock313
      branchBlock319
  have branchBlock321 : Impossible (0x1000000000000000000000000000000100000000840000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 230
      (replay 7 7 13 0x26651c7447d83e27d58140c43e564fb49d5b0db14727c7448ac9f7cc72c6e4df9f5604e88e894727d933ac0445f16fe2b66466472d4511128ee8b2689835674e1f37ec088886a8c9a266d8889473add14cd5f1cb3a213610f0f9136fcd3856488b7e69c69dd13ed3b0ad8fb2263add113b2be3564ecfb56583 (by decide +kernel))
      (replay 7 7 12 0x2762663ca9d9f63720dca2640d5b72c72c665b90d5911815d13ec226a286acdd5643266eba23cadcb7e60c79422628e444eb875d14cc40c44c664ef9363ad9303e4819113a55b0d3b96898eb6fc1f13566e8c5565831d130634e3a2cc98344c77c3bec09d14e46ada73ad337d55f (by decide +kernel))
  have branchBlock322 : Impossible (0x1000000000000000000000000000000100000000840000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf479df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      (replay 7 8 11 0x2665649d83ad471471b728e7593b1ce2763adf56fd4515f0e76fc57d3303ea4db7e4cdab39ea38738ed039c9b47c47c6ace789e4fa8e0c557c315474cceb0ed4edd11f50c19ba39c6d860cdd18a7dab2372356fa8fa8c51f9081ba262ab2c18dc86dbea3ea60dd14cd1307d5813a428a74874583314fb0dc9f5605334ec1ce6284e89f4447942ddf5372306629da0510750a21e5f5605333ada7 (by decide +kernel))
      branchBlock321
  have branchBlock323 : Impossible (0x1000000000000000000000000000000100001000800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf67ddf1fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 181
      (replay 7 8 12 0x7691f06de2b44d5f11f11f23f13936e3ae2b7d51311f3a619b0dbabe1da28d0f1d621e63c5689c0ac09ba07da3e40c898eb74443c2263ad5f21efab026288644fa0621e51c43c758f9857e2b3adbf20b66c3e621ef8ba2818835f343a3a2a38e89f54321aa18a75856be706a1ed59ba43a865cf44d45 (by decide +kernel))
      (replay 7 9 11 0xb51f639643ecda8a37e43ecda660eb8ac24e76911093c0a998c98814dd1932d62b0dd16af99cf51d9b12728ee5a261d106fcfab02818dba2715902851c6da8ae889cbeaf9869cdb04ec564f9d6af83b4a3a261930449b63b43b5476ad130f99da81a8a46287cfa851df321f28ee99118158166d5b (by decide +kernel))
  have branchBlock324 : Impossible (0x1000000000000000000000000000000100001000800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf67ddf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 172
      (replay 6 7 11 0xf636cfa8df9f527d0322608996adfa1e15f44cfb56c47c44c8f84e5f108fa73069f57cd0f5ac2b605b9123155b44d3902a88909f315ab02a8c54e5f308713ee9a4e09c96a8984d8769f544d0351d9b (by decide +kernel))
      branchBlock323
  have branchBlock325 : Impossible (0x1000000000000000000000000000000100001000800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf47ddf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 5 6 9 0x3ea2b62267d56b0ed26c62a4e3ac9d821f158fa31559 (by decide +kernel))
      branchBlock324
  have branchBlock326 : Impossible (0x1000000000000000000000000000004100002000800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0f99e0f33c9e67d7ddf47ddf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 258
      (replay 7 7 10 0x3ac4a488a264edab0b713e13e75876a76445330d30769a6898629d61d11d187c87cc744c75a66a3835443ef996a9c8266759aae98222df87d529222d5a2616b3541463acd54a488ba63be999d21aa444354871110fb2229cbe64cc2666aba60fb4ec9f31527 (by decide +kernel))
      (replay 7 9 13 0x101514404d5075bbe628745150b70fa89f31c3b5d12b45aa8a3be13e34c18e34d472840552843ca8e4da026a824e4384d8871d6a389f77cc582c7c45148a8c57e61f6ac7450f8d58a2874a2adfc1a28a26628a698a29f5375d113311540c9d8514d316a8998e15e1ab44cfc9a63f28ac3e0e91428a8c53ad471e53ea1d24561f49df3 (by decide +kernel))
  have branchBlock327 : Impossible (0x1000000000000000000000000000004100002000800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0f99e0f33c1e67d7ddf47ddf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 231
      (replay 6 7 10 0xd556c4fa261da9d9470fb2221de3edd31189aa462949111f54e46fc9f44d2709d051314eb022a314fb21f15ab627618e89874d4522a8189d94534c314eb51d01 (by decide +kernel))
      branchBlock326
  have branchBlock328 : Impossible (0x1000000000000000000000000000004100002000800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7ddf47ddf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 267
      (replay 7 7 11 0x24e24edf86a9152053147c4b556c5cc26c6e8c51cf22b26d7340c6fc62840cdd27d1303a48a9f56fcf88d5c0a8996aa383567e55f2228a86e4db13e0fb49d39815330e90e93544a44f98a37227d150ef11540c8153351dd3 (by decide +kernel))
      branchBlock327
  have branchBlock329 : Impossible (0x1000000000000000000000000000004100000000800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7ddf47ddf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      branchBlock328
      (replay 6 9 10 0x13b08a8d54edbf05a85aba2514454629d6a391588aa226e53b5cc1297d4c51330b5396899aa1bf3a64a61722b73c8ac2666ac3e93a2a106a062b60ed2030693663b7e72d45133115b56456e7a2a3a27d4c53ad5f (by decide +kernel))
  have branchBlock330 : Impossible (0x1000000000000000000000000000000100000000800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7ddf47ddf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 230
      branchBlock329
      (replay 7 8 13 0x6e8cd8749ce62ad60dd66dbf0acc0a2d662a8e0e91aa45413a13a4389f3ecb598a8159b56c3e6df8b588a8c53edab1138155f102b3640aafa66073cd5a26ac933814356af96b7d5f11a728a16b42ed58d5933814d51bf06aced51485c3b43b4999aa9cc0acd8fa8f99472666aceb69cdd15b0e76ac3ead5ad64cc4e44f9a715b6e60531573 (by decide +kernel))
  have branchBlock331 : Impossible (0x1000000000000000000000000000000100000000800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf47ddf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 204
      branchBlock325
      branchBlock330
  have branchBlock332 : Impossible (0x1000000000000000000000000000000100000000800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf479df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 186
      branchBlock322
      branchBlock331
  have branchBlock333 : Impossible (0x1000000000000000000000000000000100000000800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 210
      branchBlock320
      branchBlock332
  have branchBlock334 : Impossible (0x1000000000000000000000000000000100000001020000400001800000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67dbcdf4f9df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 6 7 10 0x7cd0bb4a026c7944c7596b51c31c75beed581d25649493ee6831c758e989b1d6ad8578eb7ddd16944a50f8e891fa52fbbeadb90c8d2a52744744995297d5cf (by decide +kernel))
      (replay 8 9 14 0x3570b8dc9d1139775e70511cb1d6fb96b51c4e4a38738eb74dcf0eb15b85c43e619cb2d61f72d673c793ad4769413a618514949860510ae618f21d4514758f613a4f91581e50121e3e4695031d7198d29113ec695337455f1d134a9db6e063b563ad6b030d0f09b3adab2053e6afbee1a61ec4ae949863ac0e956cc30fba8e3d8749452dcaf13a0f27440f2d5a8a1a61a6638699862be99ab64d8744949a60a29293ec7b2bc64c9d27db713b1d67d469494a0209d3ac5153b9148649d8e99d67955b73d9b (by decide +kernel))
  have branchBlock335 : Impossible (0x1000000000000000000000000000000100000001020000400001800000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 211
      (replay 8 7 13 0x4ec7b306274565228eb4a421e3ac871111d22b8768eb1ec1443d93ea2856427e193747d86983a89f13a8198621e20269a76081929284dd13a75840c751d618e1f9416ba9ab43c3a4c19d64383a93e1471b93eadb89f34c758948f29f53cea3a063da26fb90c8898eb276e883d87513e0ea1d20f6819b91e5137742263d8eb0e90799153b7d5331e739e4046e4758e99ab0eb73e0d0739291e5dd0814d59e718443c949f908792982de71e4e7a261ce7e4e7851a1e9d8309d6fa9d213a0eb745a510f1d6fa9cf60d6b (by decide +kernel))
      branchBlock334
  have branchBlock336 : Impossible (0x1000000000000000000000000000000100000001020000400001800000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3edf6f9df0fb3c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 211
      (replay 7 8 11 0x2766ac1d46ac7b1d34ed331e539e1da41689b560551ed335ac5aceb81474c3e6ac8f28f295ed58f38af35636e2454ae3cb57029d276a8a0f21ab1e5e501ec9d9aa74c0aba81ee0b0ed1b6818794af226d590ca1f0d582d3307460b1d1432f39cf44d6b2451461d31d182caf4cd3b1753ada506392c95e252699b606aa266da662ea03d9ab05a1b43289ad64167e4998ba93315e43d6b1751d35147e49d9153b1331da44413a5d4e7ad64ccef3adf5 (by decide +kernel))
      (replay 6 8 15 0x1b70ee89d8cc945ab51c898eb1131d6b583ad45175087df930c9d8eb515b704b30b9d356cc32d63a69d8769753a675beadf8b5836e1f34e4af83442ed5bea8663315b87c7593b1e7252b58e8929432e79d36fda5 (by decide +kernel))
  have branchBlock337 : Impossible (0x1000000000000000000000000000000100000001020000400001800000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df0fb3c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      (replay 7 8 15 0xe99e50735f9515f340a40a40a6986394509f0fca05734fa89f6fcd344c0808866293b4d31dd40d457dcaf07693e75b56a3837ef29a53ea24543ed295ef9922876bca3cad28fcbead5831c7d4514fb0308798c5132bc3ca5791334dab10f9f52bd330ac8db13e3b4d313a75c0ad39059591a60c207b03dc62d3c0a5087d518b4a3c89f1331d64e918a8a74b6e1d64523a718a8a12943275b4a1d640a4a422545914275a7795cf (by decide +kernel))
      branchBlock336
  have branchBlock338 : Impossible (0x1000000000000000000000000000000100000001020000400001800000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 6 7 10 0x274f921f73413b02aea1ab7dce788646dd7539e898769331331cf43cfcaea9d8768ef3ada77d436f0d85bc1685ce784f8fa9d1432db90fb563570b8e89f573cd508c50c9f56ac7dcfab9e898eb4a5a5 (by decide +kernel))
      branchBlock337
  have branchBlock339 : Impossible (0x1000000000000000000000000000000100000001020000400001800000000000004000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 128
      (replay 7 7 14 0x1bf10fc0acd9830d31f95d4c1ba26a823151cc334d290a38c772ce9863b6e1da1a6a3ba20e99a618e43c74cd383475a8e1b7834ed6fc16edb876b7e35604fb7e69be621e3ac7ccd381413e69bf273d473a6cda8ae6896466cd59a73b50306dcd3cb26aa663ce23326715c2e638639d61d134ebaa1e13928a5b84e4d551cd3866ce98e98fcb3660d47915291a74cc336a284da7227c6e51f8eb69ced34df507457509cba285d8331da5 (by decide +kernel))
      (replay 7 7 16 0x66c7761f075918a1f44dab39ea380d230d0f8eb8144d8814a39da3d89f66c0c21e4c327628e326768f627dbf6dc7d5832310eead61a676b723061472746e4610f322bea37240b189029830690f322bea77b4e6a851c6fcd589db4e1ab34f02902b9ecd81e42b702b3718b6e76b7240a7d4ad8619d688a8a16b69c06aa1e36e69c619a702843c30cd3815e58c59b2317d529 (by decide +kernel))
  have branchBlock340 : Impossible (0x1000000000000000000000000000000100000001020000400001800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6787ccf07d9e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 86
      branchBlock339
      (replay 7 9 13 0x99a17051cd366c34dbf834fa91f8d2c2ee9879d0bba60dfb260618f6698c76ad4766c814fa91503dc0b19b6f158fab06509aa0965334e496499ab60b728edb818ea2c1a80b9a6a874d0134e1cd3f2c983f2a2b9a27db739ecd93a2d4e9 (by decide +kernel))
  have branchBlock341 : Impossible (0x1000000000000000000000000000000100000001020000400001800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 110
      branchBlock338
      branchBlock340
  have branchBlock342 : Impossible (0x1000000000000000000000000000000100000001020000400001800000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 98
      branchBlock335
      branchBlock341
  have branchBlock343 : Impossible (0x1000000000000000000000000000000100000001020000480001020000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e67d3cdf6f9df0fb3c5e6f87ccf8799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 211
      (replay 6 10 11 0x77caf8790d27485a89d51407b3b6310e927415e40c2b4d31d6768878af1d63ce81448a57c3e698578d31d6afad6a2bca3ca1423e474c0aba875b4a3ca5d4af8964e92665acb70b73ac0e91f257caf1d6a289d915f5 (by decide +kernel))
      (replay 7 9 14 0x6a9f54e5d15d45d4a2abe0c75d42027c83f30698e3adb751485df56fc1f342f0cb7ed282d61d24fc0a6947e5456dc5143a269c0a1e58a434cfc8ee88088973629515ab07696a694fa84f8b5219914d29f54a42193a287cd30e8901734c78a5457cc09f2195164534a40a452a28d59337d4d2a72fbc2edf80f913e3ad453a4b713a13331c28a5ba1e5a89c83f287934c3e08977442e82d0f913349f927dab514fa86ad45102a1f51539794d377d9b (by decide +kernel))
  have branchBlock344 : Impossible (0x1000000000000000000000000000000100000001020000480001020000004000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e67d3cdf4f9df0fb3c5e6f87ccf8799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 5 6 7 0x735df34e1ab7dcd3bea2663ac5acefb56d2831c759f70c716aefba20ed13b029f569d75 (by decide +kernel))
      branchBlock343
  have branchBlock345 : Impossible (0x1000000000000000000000000000000100000001020000480001020000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e67d3cdf4f9df0fb3c5e6f87ccf8799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 110
      branchBlock344
      (replay 7 9 15 0x45637e13eefc1a13e4d9aa0d286aaea60cc743c6e4d32b44a4e58a2831d45835bf0df82230682d51185dbf51411528a28a4549f34cad13a3065abbee688c529106a052b42b53910f1d637e69c3ea2bcacd8949397d419b4a4ad0df9e787cfa919a1743e8a4af9df66cb56e422a37e7e5756e4fa8514ad0df9a64e9150df96e1bf2b5229a70f86a8d37d5e569ce9 (by decide +kernel))
  have branchBlock346 : Impossible (0x1000000000000000000000000000000100000001020000480001020000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c9e67d3cdf4f9df0fb3c5e6f87ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 98
      (replay 7 7 13 0xe91a6cd98309c8355393e27d479306ba92904389f3a5455ac3ce27d6b69c33621940c75b6ea28db8e69e53ea695e74a44cc1f24a5b70f9252f3ad63ada757c0d36dd9b0eb69c66c40a08a15dab66c2d494b06e68758284d5146f399b10cbca0873a5450a15d4c1b56b5a1e2ea31c0b593b69d75374a307d0c26989d27ddf (by decide +kernel))
      branchBlock345
  have branchBlock347 : Impossible (0x1000000000000000000000000000000100000001020000480001020000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6f87ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 231
      (replay 5 8 11 0x1f534a34a60e45106b7e7d44526e813e69915834fa9aa2d59b73466c5d4c1ad6629a7 (by decide +kernel))
      branchBlock346
  have branchBlock348 : Impossible (0x1000000000000000000000000000000100000001020000480001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6f87ccf8799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 137
      branchBlock347
      (replay 8 10 15 0xba8b59bf336a2bba37e42ecdbca0fca59515b739e37f0bbea0e7ad66fc18adb82bdab37e1421e42843c9cf34e051b75ade566d4543c7583553b1293ac1d643e0b3f273c72c7587d5ab22a8788a60d0e91a63adf922adf8d59f91df454454eb0b73ea40a7d4fc8fc9f54a4ad22a25262a1ecdc5635673d831f90eb7440c727e3f3f273df55d418e315ab2ea2525186a9159291aafb8df915bee355750c1bef0ba0637e37e57a661452b44e4a29293745d4c53ac514948a320628a4a4eb73da526d01 (by decide +kernel))
  have branchBlock349 : Impossible (0x1000000000000000000000000000000100000001020000480001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6f87ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 119
      (replay 8 8 13 0x2665ac1aabab7e0815df31c75ba23a694b0621f3bef9840af293a13956c306f99296944e9ba15b13f0290293a62b6e3e240a99c2ecd8e68dcba63723cae89f579c79422ae68b52450dd3ad297cc22b1b99145abf2a28a2915794fac2edf8db827274cf8b9adbba23f2dfaeac987ccc19ba22942edf8748c5815e510c9d137436c9db721ba432744dc98a3724e9d648afaaead3837462b4a34a69ce99831f96fe451d32293a6df9830ad8eb74c81485dd30e9a17915f54a59b735cf (by decide +kernel))
      branchBlock348
  have branchBlock350 : Impossible (0x1000000000000000000000000000000100000001020080400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fbbc7e6f87ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 137
      (replay 7 7 12 0x39e34e73cd31d639d0110134a043e0b1bf7e4e92bc1aa748dd3adb756c774e685ae197d40a33b49f0698c543d6b814354864c51bad2866d930b58eb374d2b6e73dbf0758d3514794e69f53145a8dc9f5695e70808b587791166c404d33ea5687cddd34a7d4759ba73dbf69d291a519b73d83 (by decide +kernel))
      (replay 7 8 11 0x1aa0ed3066a85a8e7b06949ba07c8ed3ee0b21973c105c0adb83ba6d8568fa8f276a730b9d2cd834cad19b0f2b370b856ad642e5a9d20ed6fcb58b590b9dacd9ba2d662936a286a8dd15a0e91ba452e7a8a0ea60d292dc66cc18189835ac3ba834faad660cb7314eb (by decide +kernel))
  have branchBlock351 : Impossible (0x1000000000000000000000000000000100000001020080400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fbbc5e6f87ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 153
      (replay 7 6 11 0x639a72313ea948814c70d28cdc0b189f54a5390c73360c726db70af087e453ea416d295ed38d28d293edba2640a274948cd8c54e427da73acdd0c722a1b969d75039cc520b3744d9aa3ac094c567460b79c3cf158629d6d398ed28374629ce0ef18a7582d664e2b26c5d4629d6f398e22625275b4e19331e177d501 (by decide +kernel))
      branchBlock350
  have branchBlock352 : Impossible (0x1000000000000000000000000000000100000001020000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fbbc5e6f87ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 175
      branchBlock351
      (replay 4 6 6 0x1013a68a8694ba9ba1a53eab598a73d83 (by decide +kernel))
  have branchBlock353 : Impossible (0x1000000000000000000000000000000100000001020000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6f87ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 163
      branchBlock349
      branchBlock352
  have branchBlock354 : Impossible (0x1000000000000000000000000000000100000001020000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      branchBlock342
      branchBlock353
  have branchBlock355 : Impossible (0x1000000000000000000000000000000100000000060000440001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf7f9df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 143
      (replay 7 9 12 0x1f70e9031d639c2be51c40c62831e1d44c758769ced3bcadc90f843ad3a264f84f89b4e5f51e53eae883551320618a758186a3a2648a9d8a39d6dc9f90af8d590f0d313680a8e4ec28e569d62224ec1aa808c551d134e5d17342b434c6093e3ea4047955b3f23721867484db567e51310f06989b86ced09f13673a7643a3a427c4d9da75a8e445bf (by decide +kernel))
      (replay 8 8 15 0x3156b1f50768b543c43c3a4609d6dbab689abe09cc36818eb1f709b27cfc8fca1e3f273c87bea21e7e426c7349f7d4eb4046e4372ee8f889c98a69cfcbeab5815adc8b518ae89f973469c2b4628b51d6e687e5a71f52b462ad6af8f283728788098e15a274eb73439de58a43ac374404d309b39c75b570e86ae1d7d43ea808d39d2fcb7e1f54321cd0c29c8eb27cfbc3ae7a2621e3ac4e4878eb74440462bf23f23e2db8878eb3f221e3adf574c3ac864e9bf2e7ad621d07493a75bea20213a748eb7e5bf3bd47 (by decide +kernel))
  have branchBlock356 : Impossible (0x1000000000000000000000000000000100000000060000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf7f9df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 162
      branchBlock355
      (replay 6 9 9 0x8fab63bda73f211f2663153901aa3e8c54e4eb51c0ef51c629d69dba22be1d69981d689ba2a38628af851dd126cd5057cc5745f540559 (by decide +kernel))
  have branchBlock357 : Impossible (0x1000000000000000000000000000000100000000060000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf5f9df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 7 7 16 0x69c47c23e3ee73d4707d3acdd1cf3151307d51f1366a80eb39e8fc3a9c90c828ef99e70898eb815b78cc57c44c7593b05b89f44c4da66efc1673c4328ad477dc3ee82c77a2628e4dc3663b4a6e84cc7598e1e731d5f1331d63568fb4e11357c26c8993b034cc33eaad93b7dc75a3edb8a393973cc5565d1 (by decide +kernel))
      branchBlock356
  have branchBlock358 : Impossible (0x1000000000000000000000000000000100000000020000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf5f9df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 186
      branchBlock357
      (replay 7 8 14 0x44c7589b1de266e7880abe6e83acd5875c2eaf8fb91309b1ce44c75a8ee798a1820fa1ce4d9aa0dfc2e79c5adf543c3e7069f5356578eb1361d15acfbabe23e1e72d5130c726c31ceb08094779c57c3cee8a72fb88f8ef69caf4cc2bc31c57a6613e2bf0b9d13acadb9e6e8778998c757c69c4cdb7094beed5840c75bef0ba3e2174a44cc75ba256dcf31583 (by decide +kernel))
  have branchBlock359 : Impossible (0x1000000000000000000000000000000100000000020000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock354
      branchBlock358
  have branchBlock360 : Impossible (0x1000000000000000000000000000000100040002000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4fbdf0fb3e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      (replay 7 7 12 0x18e3acad18adba3e332354ef9cd1df31475a1e1993e685c7595a3a2252e6885c9b07d95a75bbe638508793155f089abe37e74c7cdd12527d8cd8fa86387cbe6e886ac2e1e751c3eaefa72ccabe818639cd06a9cd1cd28db742ee984e5d137e735e71390dfc1689bbe8789c8aca1935443c136af94777d991cd4a42be6a9291e4eb37424e39a949f63a24a40f306a0641a314664e8a192b4eb57c24ecc9df0ac929835cd0cca192b4eb43dcf (by decide +kernel))
      (replay 6 9 9 0x3ec6dce7a1743c336a38f8aea85c7c5cf40c206fb8f3c36139355f149c73409b47d397c4eb1bf39a73c1f66283a6db9cf734dd47d59 (by decide +kernel))
  have branchBlock361 : Impossible (0x1000000000000000000000000000000100040002000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4fbdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 157
      (replay 5 5 7 0x8343366e8c519b18ae7ba27d877ce9b9a3a2b581d6779aa31dbf1df332564835cd73d0f (by decide +kernel))
      branchBlock360
  have branchBlock362 : Impossible (0x1000000000000000000000000000000100000002000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4fbdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 210
      branchBlock361
      (replay 7 8 12 0x85c1f10c586df57457506ddf15d44e451df15641d6b588fa721031d6e89597c5f56647d415f31c2be26ced3743b4af98a1031d66ea8eefb02cd88a843efabf21017cd5920522b43efaa522b23ea94b9ecd8d3aea2d6252c09111811d30ed18a4fa4ecd834c88a263ac7d43149f40c41664ce7a263ac5650366d47040ae9886506ad705b6e206f38565f541ae7a261da5ac9489495922251dd33ad0f665cd (by decide +kernel))
  have branchBlock363 : Impossible (0x1000000000000000000000000000004100002001000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6fbdf0fb3c5e6787dcf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 219
      (replay 6 9 11 0x2b41e4628578c71d63ba3150302ac1673c62b4a7d5028448c540a4db324f85089b1f50618144da8a1a610e3087931539 (by decide +kernel))
      (replay 8 10 13 0x3caf983e43e4b70ed35488a728ae050e89f24a488c521de09b3b5391f548aacc2e1f213aac9111999161f0e99e50f29a687df3034cad13ef9c0a2057cd997dc089664949112b45144da720ad5146aba70babe1f37e4456df9df1df8c60b1df1f36fc7cc56ba626c6fcefbcb1481291daa2c52df8ef85c07593ed5b7e77c094a292d5136fc27c889d6f9843c69bee85c2b44e8c53add3814062a269cc0a112665f10f984e8c53ae051291df0bba70fa8e3e21f54a43ea0891db18a8a698fa8c53ad39815cf (by decide +kernel))
  have branchBlock364 : Impossible (0x1000000000000000000000000000004100002001000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6fbdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 128
      (replay 7 8 12 0xc534d331453ac1d702a261450f90f262a1e0ef11577cc74cc9b034df387c34c5087928a22a1152b41e4d518a8998f0d90284f98a1aa8ac5605ba263acad18a1451e49492ca296fc9f0df98618a7693719a3edb8898f8a0622a758dd1150b5a261de519aa3150f04a49ca26b584e48fc664d86aa2a16b8142749493e6287cddf02762b43e2730bb260eb5ac4dc66df918a1b46609d0f24f939915cf514d310f42e0d35142b44a4c53adcf74d47 (by decide +kernel))
      branchBlock363
  have branchBlock365 : Impossible (0x1000000000000000000000000000000100002001000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6fbdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 230
      branchBlock364
      (replay 8 9 15 0x7d415f1ed2728e0b50f2af90e16a3ac4a4889a64f8af98f0287d59969423e0ad6dc79774c51b748a23e1132b463abe11357c0d31e42aa268f93b27c664998d391447caf94713e75c0a3e685df50ed37e66473df512946209395e28c63a261f675b3302b4a6e80d54e442e8a95aeea053a40af1452dcb5a1eeea053143ba34c77469a723564f84f9f56fc86514ad6a29a503cc620f98354af95e2be51c7790d0fad7189a610f8f29383cabe99c0a6ebca0e7b4a6e834ae8a72102abe50ab26a81f322676849c63abe9987687cd030ed44c8951c7cdcf694dd665f1 (by decide +kernel))
  have branchBlock366 : Impossible (0x1000000000000000000000000000000100000001000080400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3edf6fbdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 201
      (replay 8 8 13 0x5ac1d2315e579c90e171f974c101354e89cf076a8a37e2d4d585d3921b35673d0b86aa02ac84e4dd665f17d43ac3ad991bf1293ad4717507d13687d4517518a75a7274c15a3324f83b46da721994e56b1366389c9d6a283caee9f53e4456ee88f9f118ae89f50c53ad395d5b71b71b925251dd31131361d147d39118b7237237222626cf96fd470f974d450f384db7e74d454a4d304168f9b979c3eaba8dc9f9455b78ac3ce22a47df96dc36f19915266252dfc2e4d98e27213aba84398a454eb405cd (by decide +kernel))
      (replay 7 8 14 0x2451cf7d41ab15915a0d6fc44c8160d3e4fa9ba39a272fa98a2263ac6fe0d199051933206664dd745f169474c41a0dd835a582dbf048b06a316960b1cb87d3320d21f062c8adb8759bafaad60d540c759010b5a064cc7586aa02e88f2a171e75ac85c80a6674df57c431447d3928e22b1aa0a38ed2bd390ed2b54518a8184a47c8eb51462ad6db9d3085ce5c6239642edf9f31cb74e0d40c6dd3309987c95a3162b3ad01735ab (by decide +kernel))
  have branchBlock367 : Impossible (0x1000000000000000000000000000000100000001000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3edf6fbdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 175
      branchBlock366
      (replay 7 9 15 0x5ac4553b2b45ac4f98adb86e8c537ed2839e74d454ec28a4043b48883e4ed31d3b735bf1dd0e995a315f5034d391d61a6808c50d518afc81aa80b7f148f8b9ea28889f5127c52e88f906fcd33ea3ad451189f54e4d540427cc50eb7e575115bce1d705902ba62ea23174e0541a118ba7029f58adb7665cd06e83ac2d4e7a726e880913355d17c41011d6101744a3355f174da55ad0f (by decide +kernel))
  have branchBlock368 : Impossible (0x1000000000000000000000000000000100000001000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6fbdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      branchBlock365
      branchBlock367
  have branchBlock369 : Impossible (0x1000000000000000000000000000000100000000000080400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf7fbdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 204
      (replay 6 7 11 0x69c56447d6b28e2b251c8ac7c8eb28eb5bbe0db28ef98fa851d1f7356b86c86d110fbb266dc9c83ad6b1932d68990d9f32261391d66da0b43ab5a06a39117c5d1 (by decide +kernel))
      (replay 8 9 15 0x1b92b226537427c7c50321b7343bf0c8eb1597c56b69c16b736196fc6dca39bf1b71476fc9f027e0b34c82c4f9d6d383ee51cc337e568c10c71ab37e618df9824f834c4570e8f24570587de1d22660a1f0dfa8e7595ad3be2dc828469837e56c3a818eb0e6874b6e4f90e86fc734df9a63ad1f20b40c794e4c386c6ac1059cf40c758ef4e6677c56b7d439adc8e6beafca8a06aa72f88938314793ac89b9a0dba06436939131d6e6a8e0d57c55911f062c36fa849c3151340c49d1f1d6e68564dd159159226809aaf8ad6445d1 (by decide +kernel))
  have branchBlock370 : Impossible (0x1000000000000000000000000000000100000000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf7fbdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 175
      branchBlock369
      (replay 7 10 13 0x4ec15a4f9d6e894564c4449d8eb111514acba66dc744745b749c4ece68fa94539a34a7d43b488b9a9db7e3a26943a2f8bea08f91149c4526a8c54ec75ba23ea6e46dcdf84365b8eb40462c52e89f9515cd5ac3ea735bf276047e058ac37e8f91186dcd06aa4e3acdb8898349d6d2be27e56b6650f (by decide +kernel))
  have branchBlock371 : Impossible (0x1000000000000000000000000000000100000000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6fbdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock368
      branchBlock370
  have branchBlock372 : Impossible (0x1000000000000000000000000000000100000000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4fbdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      branchBlock362
      branchBlock371
  have branchBlock373 : Impossible (0x1000000000000000000000000000000100000000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      branchBlock359
      branchBlock372
  have branchBlock374 : Impossible (0x1000000000000000000000000000000100000000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      branchBlock333
      branchBlock373
  have branchBlock375 : Impossible (0x1000000000000000000000000000000100000000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      branchBlock310
      branchBlock374
  have branchBlock376 : Impossible (0x1000000000000000000000000000004000001000800000c00001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 252
      (replay 7 8 12 0xa39bf0eb28e3723ec4a4a39d615a1b63ad474cd5f6ac57c2bed59f611557c9145a98751d0372c444d58f98eb326a3840b0fbbe7d53366c1d666cfa9cb6ac51c3ec6490f9a6df8878d31467d5ab7cc72c4a50f74c3151115f0ed112314f9a1e1f5455bf28e81ad63967d4df9d328e26651d754ec49c3ec75b4a1a743c432df9f557d0319b0db16e75a224ed83 (by decide +kernel))
      (replay 7 8 11 0x759931270f991518a699f60629d67cd6b0d572c28ef99cf66d136ac0fb1a613e62ad603d89f18b19ad6afb562d61b6e59ab51d030cda263ac8c47cda539e314fb0d51cf324864db0fa9bf1d6af93e8191160c336f99bf1bf094894a26af828d5f315cb79c72c57db98141daf99bf057dab3a664b96f8872cc97d581 (by decide +kernel))
  have branchBlock377 : Impossible (0x1000000000000000000000000000004000001000800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 167
      branchBlock376
      (replay 7 9 13 0x1116fc74c445bf0e58fa1f534e8795ad5ad6356a38879059cf0df93e2d4f8abe8191160c3367d59319b1b772d13089b7e7d58347c39e60d0f4ec456f39d313322619251ceb2330325f940a518eb8ac7e61f5adbf08ad1383479e3143ecd857c8fc1a115a26afc0a3a61029922d5bf28f1588ad5f30e8fbf2e59199d37d581 (by decide +kernel))
  have branchBlock378 : Impossible (0x1000000000000000000000000000004000000001800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d7fdf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 229
      (replay 7 7 10 0x514948698ba98e3ad0112928a25251453cd5405ab57c5146ac5151f28e28edfc3e252a78a2813b8cc9b2e68f9aac3834c7594f57c3553b14f2e6a38206a793b35587405f904ed750a791f14740dd13eaafbce1451d129e49d2957c28ebabf210353c75b0ee986a9f5127081ba27d54f0a290e3a27d54f3ad5f6acc5 (by decide +kernel))
      (replay 7 7 12 0x14f6fce78df8df8a29151f943e3cb189aa14774487d0bbea62a9e3f315851d150a3ba2629d680abed588a82e64cd016ac30e40a99a02e99aa0a33eae9836cfa8eb4a5ab31436c53c36d3335436cac98ae893b0809aa3a22e674df53156b0b593b16b2767485ac87c3266388091f2dc2025b9d715ae674a8a2023ac3a53b455f96fdb7 (by decide +kernel))
  have branchBlock379 : Impossible (0x1000000000000000000000000000004000000001800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d7ddf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      (replay 7 7 12 0xf2b561aa455d38c428e4d94f1293ac04ea0322bcedc98aaf8e9b9e43e06a8c57d415c61c8713f0f8629d6d58778d30a349c3548a9d6dfa9e1de4ccc38df8314eb51c6ac99b0ea787590bb0e2064ec9996ee9a02fc88c60529e22a51444c79cd598740a1e49b29e6aa0243e22aa78e99470d553c29e6ab0e80bf21e7356af849dd315b61c6ac4ed8753df9315cb (by decide +kernel))
      branchBlock378
  have branchBlock380 : Impossible (0x1000000000000000000000000000004000000000800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d7ddf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock379
      (replay 6 8 9 0xe9889b3629e2665cceb226afa020949b656453c898eb7442526d9591132b21f275ba262abe4edb70aca5222618a75864cdb1933ad4f74428e53d017e5cb (by decide +kernel))
  have branchBlock381 : Impossible (0x1000000000000000000000000000004000000000800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3ddf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 210
      (replay 6 8 12 0xc94a44a4a31452520d54048ac56b989489d851a026a86a929375d37e5bf06a8db604b993b08997326612940c252a7ae64ccdb57c2b46e88a98e2e61bf40c99851ba6779aa14229e3c98ab585ccd518a9db6e60dd1 (by decide +kernel))
      branchBlock380
  have branchBlock382 : Impossible (0x1000000000000000000000000000004000000000800000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 204
      branchBlock377
      branchBlock381
  have branchBlock383 : Impossible (0x1000000000000000000000000000004008000001020000400001000000000004000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4f9df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 6 6 9 0x2ba3e08fbf2a29293a2e98ad8dd1f62be898e79de1ba73d0f21f07d0a27d5291f95143e4d5ba28f8e89454ec9f (by decide +kernel))
      (replay 8 10 14 0x13e8788880eb3bdd318727df951403e87943ca7ad62023ad5f4a457d456adb901e43e8ae226af94f1de47c88a52e5888873d6b2be4a4a2b56fa85143e494aeaaf9a5744136ad83acc707790e94a661ba26caf9cf09d27c4a444c7e5031d6a29d23bc88a8e16e15e4ec7584489d30c570e79d18fc31c31c75b2673e1b0c70fb41a57851c793ae331f90af2333be618eb57e2b1ec7443a54526c1543089d93a4fa3e1d6372ad888bba1422b23c9d10748aa1e52907491131c75a8ad59f153d9b (by decide +kernel))
  have branchBlock384 : Impossible (0x1000000000000000000000000000004008000001020000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4f9df0f33c5e6787ccf8799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 110
      (replay 7 9 12 0x1d2cd853ce91f543e8ad18a3ed58e8aea3e229e057a1f3a4db47c404a7853cdf95a4628cd1593e8fa0637e25247d9b3ec456a79d6fca8a2526fc1aae8be2d28d586ada54a42527483564fc5687d1f07d8eb57c44c9d90f23e2527596e73d457e583 (by decide +kernel))
      (replay 8 9 13 0x13b47c37e1d61471a49b13e1e59b3068fb564a47c41293ec8895a14757c43c7599347c66c759f519b3566fc6fceb32715a9e64bf2a2827d2911f0ad43c0ad7e4af3243727e4ad1f13f260c9d2dc32479cc1918c0a7c48adf93ecc70569837e4eb5141931b98ccdb0c740d4f1f13ea85cfc9331f92663c94f26c0ee4625d5159f52dd4f1f927c31c698fc8f24da3e6a8cd8e9bea60c948354c1bf2a2b9e0ad14f0a347c28c9b355f909496e18e56860c2863343e26d1f355d169501 (by decide +kernel))
  have branchBlock385 : Impossible (0x1000000000000000000000000000004008000001020000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4f9df0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) := by
    exact branch 119
      (replay 6 6 13 0x1aa22a1d2baa5228a37e74c1113a5e73a63ad295d48a8a2be2c9885dd33e22054a59b306e78326df98340448adf9f1514252444e90d51d322b6fce928e44593455f906fdf95143246ea52745a5 (by decide +kernel))
      branchBlock384
  have branchBlock386 : Impossible (0x1000000000000000000000000000004008000001020000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4f9df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 98
      branchBlock383
      branchBlock385
  have branchBlock387 : Impossible (0x1000000000000000000000000000004000000001020000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f6fd3cdf4f9df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 229
      (replay 7 8 12 0x94abe28a53d9b0efb361f96fd1112928ad5a8e34a252cd84459b51c252d2b0e77842f22ba60c551c2dc60c6395a3ce62abecd8a39bf61c4a479d0b874cad7e54507d14f79d0b8a7831c3c8d379d0ba3e4d9aa09f063aea5148717528a3acb779d0b98ad5879dab08f9aa09b35475a8e1aa28e568c531c1366a8c18793158707789b0573158728df969501 (by decide +kernel))
      (replay 8 8 15 0x43ee9b4a080bf261d6b0e8869ba680abe027cd56fce8a02a3b561de2668981a623efcc56a2818a7e56b8acc7404326695bf1bf2668884cc9485ac8713e8aa2634a8084048713e62b56a78a78eb06ad4f7e4e7a261117e4e79de18a73c3ac7e4d30e923e26c34d452dc23efc828a4560b47c759a553cc739e0d321c21ca28a798e308638698c71cf3ac8716e3c98ad5a02a3b363ce61c12918aa7a1e51c66ca3a262d60c52de0b030ea29a60db2b41f2568f6638698c521c6fc9b1461d15146290f9aa7d4b753c3749f7e5016ad83 (by decide +kernel))
  have branchBlock388 : Impossible (0x1000000000000000000000000000004000000001020000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4f9df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 219
      branchBlock386
      branchBlock387
  have branchBlock389 : Impossible (0x1000000000000000000000000000004000000000020000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4f9df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock388
      (replay 8 9 16 0x19b14f2be09f47c66c75a8e3560ae1ec4fa3e18e3accda8e62a8adb823e1d6a3b0e10fbe218a75b26dba8a778af862862b2673d450878fb2263acad043c21d8fca79b6638d31f656a8a3ad9308786a8eb2dd390b5b5628a7d8ac9a63adb70d32261a618ed5a9e14f6aceb64cc57441de53d937e5010dd0d553c314eb0d50a1314142a38638eb47cdd1e718e13628c74cb737413379cc39ab2843e8c39ab26cd51f31f37dc3e68f95f29e5093b31583565a5 (by decide +kernel))
  have branchBlock390 : Impossible (0x1000000000000000000000000000004000000001000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d7cdf6fbdf0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 205
      (replay 7 12 11 0x61cf38a29296dc2064ce1720542e36e8f93653c45414f21c55355df6ae310dba8a30e79c0f64fb6e9484f847db73be0f30b936115564fa87953dab31422a778c508a8c53bc45519a3edb8a28dfa2a3ce6ac26d8727ddf028ddf51c8ad0d8a289b85d8774c23e698d58e9b0ea28568d545428cc553df91ab0a3c8ae987e5754a424534df95141d64edd335606993e648a28f26adb7315cf (by decide +kernel))
      (replay 7 9 14 0x4ecfb6dc36e85c9d9f6df828a3edd3087bf2dfb6ee78df8a2844cad09f31423e3a647d0da9e6a83ac3549b10e27dab315d11d17c5750dfbf28a84554f115131a1b53c8f9aa314949a622a314eb7d5b757c74c7d4fcb7217528a4ecd36fc1cb0ad74cd35141f256a2a13622b77c53c3eb15a3177c56426dcb85dd308f19327c82d0f8fac2e4da3e699aa45613e0a7c3e4389f16eacba209f10e69b967d4c56ad87 (by decide +kernel))
  have branchBlock391 : Impossible (0x1000000000000000000000000000004000000001000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf6fbdf0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 210
      (replay 7 8 16 0x1ba35462a064cc06e95e1e462a064cc75abe0fb8cc62a9eb5b560f8a064cc758818eb081c6685c75abe3ed6b6dc8f5876fc3143144d9aa18a355f93e2cd8878fb1032661aa878639f6fcb962b215a314c3bf210f43ee89aa4a475ba621e06aba272d0f74c374628ef9cf74c3bed586a8c56dc8f61739ea7b3661ca3 (by decide +kernel))
      branchBlock390
  have branchBlock392 : Impossible (0x1000000000000000000000000000004000000001000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4fbdf0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 193
      (replay 5 9 9 0x29e61df922939e0fb45473cc3a8afcb6e3ce7c45d43ec87894a9e518568c510da1f27653cc528d877e5a5 (by decide +kernel))
      branchBlock391
  have branchBlock393 : Impossible (0x1000000000000000000000000000004000000000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4fbdf0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 192
      branchBlock392
      (replay 7 10 11 0x73caf81d6d5abe62ab211895a1d662a721f6db9cf514081a263ad5f515931f90eb31427269a8ac383ac86c75ba221b31c75a8aaf86a8565d1314e79f961d4f0dd0f8b0ea78568dd18a75837462a263ac43c4cc8cd1f1d351dab26c77d871e73e661d83565a5 (by decide +kernel))
  have branchBlock394 : Impossible (0x1000000000000000000000000000004000000000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4f9df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 185
      branchBlock389
      branchBlock393
  have branchBlock395 : Impossible (0x1000000000000000000000000000004000000000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 191
      branchBlock382
      branchBlock394
  have branchBlock396 : Impossible (0x1000000000000000000000000000000000000000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 230
      branchBlock395
      (replay 7 8 11 0x32618a36e898c39130d3a261a6e99ab266c0bbe40a3f23a66ae1745479c999d33266acc509986283ecc772d937440d518a99b56d3aeaa7abe2be16b2be89ba25141d137ee9a1e39d3b0c09d616e3b4515bf28e1d36e55f44c57c0949ba315d157ceb4cc9dbbe04eda71a728cd5252e982766ac324a5bf15f3a61ab10374c3541ec4a46393e62a66afbbedc861c1b681abe1da36d0f0c118a182314db3ed392523260db40d5f39dd153da5 (by decide +kernel))
  have branchBlock397 : Impossible (0x1000000000000000000000000000000000000000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 224
      branchBlock375
      branchBlock396
  have branchBlock398 : Impossible (0x1000000000000000000000000000000000000000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 200
      branchBlock281
      branchBlock397
  have branchBlock399 : Impossible (0x1000000000000000000000000000000000000000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 176
      branchBlock138
      branchBlock398
  have branchBlock400 : Impossible (0x1000000000000000000000000000000000000000000000400001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    exact branch 212
      branchBlock70
      branchBlock399
  exact branchBlock400

private theorem checked : OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1_H1_R1.H2 := by
  intro w c0 c348 support c154 c194 c134 c214 c144 c182 c166
  change Goal w
  by_contra avoid
  apply boardClosed w avoid
  constructor
  · intro x hx bit
    have shape : ∀ i : Fin 349, (0x1000000000000000000000000000000000000000000000400001000000000000000000000000000000000001 : ℕ).testBit i.val = true →
        i.val = 0 ∨ i.val = 348 ∨ i.val = 144 ∨ i.val = 166 := by decide +kernel
    rcases shape ⟨x, hx⟩ (by simpa [AtBit, Bit] using bit) with eq | eq | eq | eq
    · simpa [show x = 0 from eq] using c0
    · simpa [show x = 348 from eq] using c348
    · simpa [show x = 144 from eq] using c144
    · simpa [show x = 166 from eq] using c166
  · intro x hx bit
    have shape : ∀ i : Fin 349, (0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0 : ℕ).testBit i.val = true →
        i.val = 154 ∨ i.val = 194 ∨ i.val = 134 ∨ i.val = 214 ∨
        i.val = 182 ∨
        (0 < i.val ∧ i.val < 348 ∧ (52286 : ℕ).testBit (i.val % 19) = false) := by
      decide +kernel
    rcases shape ⟨x, hx⟩ (by simpa [AtBit, Bit] using bit) with eq | eq | eq | eq | eq | ⟨pos, lt, off⟩
    · simpa [show x = 154 from eq] using c154
    · simpa [show x = 194 from eq] using c194
    · simpa [show x = 134 from eq] using c134
    · simpa [show x = 214 from eq] using c214
    · simpa [show x = 182 from eq] using c182
    · cases h : w x with
      | false => rfl
      | true => exact Bool.noConfusion ((support x pos lt h).symm.trans off)

end OMA.Green14Board52286CaseH2

theorem OMA.solution : OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1_H1_R1.H2 := OMA.Green14Board52286CaseH2.checked
