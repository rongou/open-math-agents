import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1

/-!
# A red endpoint with red sites 104, 108, and 111

Appending red at 217 must create a red progression of length three. The
bitmask propagation and its soundness proof come from Michael Siebert (PR #61848).
The general first-red endpoint lemma comes from the merged proof in PR #98530,
Green14.W_3_15.R1.H1.R1.H2.R1.H3.R1.H4. This file specializes the
batch checker to explicit branches, without heuristic splits. Each
terminal assignment reaches a forced red/blue conflict. The branch
certificates and this specialization are by KSchonberg.
-/

namespace OMA.W315Red104Case

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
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
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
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
lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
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
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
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
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3
lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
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
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

/-- All leaves in the encoded binary tree acquire a conflicting bit after the
specified number of simultaneous propagation rounds. Each lane uses 512 bits. -/
def rejectBatch (N g rounds height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (height + 1) code s
  let M := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let out := advance M rounds (Nat.land z.red M, Nat.land z.blue M)
    let clashes := Nat.land (Nat.land out.1 out.2) M
    let active := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active) active

lemma rejectBatch_sound {N : Nat} (hN : N ≤ 218) {g r0 height code : Nat}
    {s : Nat × Nat} (hchk : rejectBatch N g r0 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold rejectBatch at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s0.1 s0.2) M0
  let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    exact Nat.mul_lt_mul_of_pos_left hj0' (by decide : 0 < 512)
  have heq : Nat.land (diffuse 9 clashes) active0 = active0 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j0) := by
    have := ha0
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j0)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj0g hxpow).mp hxm)
  have hct : c x = true := fr0' x hxN hxr
  have hcf : c x = false := fb0' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))

lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hd109 : d < 109 := by omega
        apply hno
        refine ⟨⟨d, hd109⟩, hd, fun t => ?_⟩
        have ht2 : t.val < 2 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht2)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 2 * d := Nat.mul_lt_mul_of_pos_right ht2 hd
          omega
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have hmul : (2 - t.val) * d = 2 * d - t.val * d := Nat.sub_mul 2 t.val d
          have htle : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      have hne217 : a + 14 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hlt217 : a + 14 * d < 217 := by omega
      apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
      intro t
      have ht : t.val ≤ 14 := by omega
      have hct := hap t ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | h217 | hxm
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm


lemma batch (g rounds h c : Nat) {s : Nat × Nat}
    (ok : rejectBatch 218 g rounds h c s = true := by as_aux_lemma => decide +kernel) :
    ClosedState 218 s :=
  rejectBatch_sound (by decide) ok

def seedR : Nat := 0x2000000000000000000000000009100000000000000000000000000
def seedB : Nat := 0x4000006000000000000000000000000000

lemma redSites : ∀ x : Fin 218, Bit seedR x.val →
    x.val = 108 ∨ x.val = 111 ∨ x.val = 217 ∨ x.val ∈ ([104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma blueSites : ∀ x : Fin 218, Bit seedB x.val →
    (108 < x.val ∧ x.val < 111) ∨ x.val ∈ ([134] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region0 : ClosedState 218 (0x2000000000000000000020400009100400000000000000000000000, 0x4000006000000000000000000000000000) :=
(br 121
(br 154
(batch 7 6 11 0x126a50974084ddf6814184bbec67cdd224249398a8324e103097d9dd4aa30774c88da641ce49a888b4ca94ca0fdb09344bb34a89cea512dbf92d4bef248d3bb08e7b78506d6fb8fcdc4586f4cc6d02b312331a322648da0440acc4bd6c84c8dae18512a4e2d637511164a89540c254aa7)
(br 159
(batch 7 7 10 0x1fa9709358aec04b389e4ee3154a0fa6f122245fa774c8408d74c8ad2eb323a48df6504a0cb425df652d8448df737408fd71a8c7892d12260c756606e81077a29c69127a84911969f5464f40fb952473d8ed4511085a059a2168148d053213b8dd4496c2d4ab7)
(batch 7 6 12 0x47454429d66fd8c8b31665dd4e8b8ecdc286ffa89410fdbdde68b2f0f1a0850522c1a2c9d25097296129692f1673b466a249c3cb368249c4be470916191a5a8c9278f893e15191266799a4ed4b2da8cdd0248d1d097a9d1da8bf5fe4b45b94f23718a5c8c87d4497d0452d16a093b5b6a31d0c5918995988312622cfeb329648e76a352cb5e35d)))
(br 107
(br 113
(batch 7 8 9 0x464f22a3374fd16a71512473d87aec8e92547c9fa0c226765b9bd5e1ff3f116445267905f3d91d44a354efd1321fc3fa956e4ec4ccfd5e4fc93282790fe1ed168d04d51a513d9262d27e5061e4fe068d8454ee9)
(batch 7 7 12 0xa70b625c969344837a2d32b317620c3da4c8e91db6a6497598a716e5042e8cd26b39ba0423a5dd454eff1fe252a75b805b8fc4a8141abd0349841a04b110e57a541f46f5788ebfd6e991121334111644a0d02a75d84b926266362dc4592648d06a5949944995e4584cacb413c91b2828910aa08a0bf63a99378934ba0566e90975884a88d49ac576132bb1067b12942d2f40a4d5efb))
(br 135
(batch 7 6 10 0x53b9c53ba454537505d2e30877491a1f4b74c87888374878d644a0ee430654cbc6868753aec1768116f3d07739de27d4c9410b7739f45b5ce914b82a3439285bd46828913716e4b37a2c14e8b62b9c2192250d671cf5345bc54ab3)
(br 142
(br 120
(batch 7 7 12 0x29c294f6b712d54e46a31439f85394a8b9b96f968a52589348c9ec7d22b30b72cd32166993e8488eeb757aec9d92d4184ed1f23f4f23a65221dc538915992c5993374a0d4b4129ece92db694b287155645c69f41c2899d3c9b9754de96a7e16ba25e9342ea72914a29f43287539182654f25a945999199cfeda07da2c8c24cfe7b51)
(br 113
(batch 6 6 9 0xa7266bb057995129292591820d46912ce22444c1d8aafa094527f5d13f3dd4632fd2b256512112af9f83d8895dcfe66046d64faa396a36e9)
(batch 7 7 10 0x2bc518cb2525e4cd76ff1372ec9ba44a8c9503410a32eca2a45024dc91d45ff190964a50312e4c8aed062a4a606815992d4a44a65a8a8a8cb62e22b2981a0546e71290831ee7e815187fa0d76146810b749aec589294c85dadca9ca5467d968498894084c9bd76af7e837aee36e9)))
(br 184
(batch 7 8 10 0x2ea0450506fd252999fae325227b6191bc4102830831e87d489745164e3fdf68957a4c3f51a19440a0c1ba4c38cba1e249304ca8757a5454ce37e9e21274288591ba4a9bc4fa4fc793ec46bc47883293d1a09e591d2cf40a0c41e161e27b1d27897e467743a8c3f4895794324e23f357e8fd78c8c45bfd0ea7)
(br 191
(br 81
(batch 6 8 9 0x1352cca8d4ce33ec4ce82f11027d80e4ca9910767a05d210c8b9a5e220c2fa0ef106f42902e93ba1c7888713b2ebc4a983d9949fa8a81438e342ba4b27d)
(batch 7 7 11 0x5d40a0c43bec439fae327a0f66f8f91594bc43a4fa10283083409138d09194bc43688937bf48590b62bed5e930fe1d2b51ec5aa150e1028306e93078994921f66512521323348f185a0cba8757a540fe951f5620fa59a4c1bcb63e848cd25b4aa1d5e3c43e9070b0a20da8732a356e99))
(batch 7 7 10 0xa70329245aa152a1d3231fb435392350c206468b8fd102e98ca0c5890a409dd46870849c6fd3c546910d63f4f64482f86541a04204ca93a25263ec93a6a4d4a0b14defd1fef148865102830f29328660878924c132a1d2aaf)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region1 : ClosedState 218 (0x2000000000000000004000400009100400000000000000000000000, 0x24000006000000000000000000000000000) :=
(br 121
(br 107
(batch 7 6 10 0x42c41a2c8d91b445024892724e4b122a549acc212919050a3e4054588f5a9032068f22d06a71234a841428e316a9524642dc685418b50c20fe691ea148491b4bcf6910d20f6912ca94de4fc8d9cc8e8f68f2768593f8d93f1072d46e46e33ca7c23c8591e813c85d12724e8138a3c3da556a4dca1a8f0b45879093d76326d0c2951024fce28f147859092176193a0d22ab)
(br 102
(batch 7 7 11 0x27c8b41a9438cde1fce3418424d27f47a8c9189f2c88b295c6081889c481a951eab24e0ca8f49c960fe71a144786937906815187f0834288f236e33c8dc23e82914f88dc9c43c8e23c532d9fc34869476124fea26f07f328349fd1e83528931266705f24e373fad4a385a9c428e214d64e7f47a040492fa3c4251e693fa9447496476ce1fc830d21b6ce35a0a4556b3)
(br 82
(batch 7 6 11 0x42c22567211025bc448fa1651c85a0d562ce61577aca765b2b2ab9b935166f98dc9c9991b27b27cc89fb8c5589245818a2cd22ac3d0ee5593522411c6a3a8c745983fe0493d651b2881ed4e7f32893a8c3283fcdd46b33790b08f3fa064d53d9397740d17374181b566b7051edf43479462868f0d224c6e24e4eb3279fd5709)
(batch 7 6 11 0x2ac48d561853cd0cc59ba9c27ca39b8831f27953a3c5063e156b38d859a7c8ca8c46d269a91b236b3acaae6e5049fa66e313f23f33719141a4f24fc8a9f10647891aef5d8c95929f3fa089ba0c3584aa0812c2a5bacacc9a26e830ce1a43f96d8b0f612671338b4f2b322aae3a2ac28cab9ba3c1dc9a4793e2327909e14335d76326d55ace1291))))
(br 115
(batch 7 7 10 0x2fc632768eccc0e6915f844a7c2253f3b538531227c98d1f431692a34784a3a2a223a3e3e5f82c8ca286693fa3c50d1ecf25a90c1d470b055afc38ab28366a1e0bf11522a346c29c89166915b977166b7528630c74306d48836a468681949592ab3f8daae3b03)
(br 116
(br 82
(batch 6 6 10 0x87a06204892523d9468f85d74116b38782250a24c893face3609359b5e0645c2c86ba7cff1b23b0f719bc22cab1aee387822d6ed7818e305bd061e93b5e16830a742842c6e4e2368521c36a3daeb5)
(batch 7 7 11 0x55d0c47c2d0313e4f4167513cd0c2e8193751cbb9ac6c4fd0623c4518283b7885aec8514e8110b5d8a740886a6870832688311b5db052a2130b1353163647e16bb14e1566547820d826d49c750238c2cea6a88932fd8b1b047c7d830b44abc49d0b4191e11e49a9c7e8e3858718da7d0a46c096de41c0c55a3c81835212a760a4d020e238d0b919ec84b052ad7))
(br 123
(batch 7 7 11 0x49abc23e16a30b31c73b578565f2fd519e44995e519bc236b338d5e1c6fd5181473f9db8cde11b59abc85a8d7f471661dd2a444695284899ab32373712266859b35c63307366c8cf2276e3378711672311e11284ace4679121335c66fa3a7c5382bd7f0b4984fc8c2153f1b5988f07f4a87b42a7c41d5e22c4865e9311197a467b5386308f9d8cc9dc8d3e790919193711f3b237632422567b474f9bdc6d7)
(br 124
(br 107
(batch 6 6 10 0x41c4a817eb1296a68f4993b09103e2d1a6d3430fd4892d52d05570b14e29484a9d2622e931cd67030915593b2be0e2ac55a463e13f079f849acc3ca9e061478591fa1a54b6a965ae3)
(br 142
(batch 7 5 11 0x1565b8d2237751652975d81a36b748ca4a5a7a38cc2c6e6e14eab13e46c0d5124523e4d55a4445e060d236ad636a5a185389f23d5e8909eaa7032ab1b55943206e30f6388a19c75d1abf49a0d238a8c62512ab22a445a12623d56af15e539142671b2371755827ab335a7c4f4a1afcd641aac9a236af1060a7170dabf44aac8a9127a418519fd232eb1755a942359)
(batch 7 7 9 0x99a44471077192223ee3378e345d56fd047c2d5646c691bd3ea505f8a5a0d845863eab858cacb56128ea1852e565b598dc9c4ed6612aaf5d8b3085a1aec9b98528f6da1a46b21435ba945baae062449dac31f143a3a3e1709)))
(br 132
(batch 5 6 7 0x9a969089488bbb4dbe86ab10633d1e50c21d1f531438fc8d570b)
(batch 7 9 13 0x26a04718919c53385a2405483718831432d8d5562073f08333d4c5593f5bb8c8a911562cdc616355a44538b72baab489122caab22851a04cb1d8184f8bf51c8e16cd0918f8409230f40d66d706bc5c2974749d4c2bd068183887da46b85bdbe3b3f8182dedf3f42c27c9baad670f091106afab80af37cec56939fc1dc741312a0a2e033dbec651a441664fcce71aad231d35e0719)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region2 : ClosedState 218 (0x2000000000000000000000420009100400000000000000000000000, 0x4024000006000000000000000000000000000) :=
(br 107
(br 85
(batch 7 8 11 0x15f2724642d168d29e4fcbe11b9493f8c904e2912162233dad853e5a7910b719ac933884b8bc939ba3c9388f468969fa6d9b92d045579272138a247ea4e48c1ce462df2185d3c4466a7ecdc9bc9d5e95096c568e24224355b09c5119189f0da48d21268fd44b8c939b8a3d0d3722a84890d548938d864e83)
(br 79
(br 113
(batch 7 6 9 0x8dcbc0f71b9e9198ac8c46c6e0f66f24ce6850893584ac8ce62764f52a6b1ccde2948941abc4f6462f2950c285908419ee32b504465a713e8214a27d0639ba24f21132f09088d133737888cb49bc85068b)
(batch 7 6 10 0x790f22b35c6c8aa4e12f539088d0b673084cde4e85479190104e26f4292f217fa4c4d636234c525a8f24251d3539d6ce225a8aa774727ef712139a4e6e8b2464de424dce649c0a21e4b72742a4d1e83))
(batch 6 7 9 0x1274792eb112123c18cca93127235262465a97d0e9558aec26ec54edc65d827e8191a0cf64452914394c9c195173712a25c1e52b3f629210fb1938cbc2972f45c2d26af)))
(br 65
(br 147
(br 155
(batch 5 8 6 0x2c2425ce612867f8ab183559095f13f7f91ccc558af1feabaa8ff8a852d3559bce1293)
(batch 7 7 11 0x52a8caf0af5dbfca89239a8afa195550ca7899d06ab1525a594f957c8c578a32bcbe234af60c668a51d07060be70b431225195f1912214583d9c3a6742becf070631eba4bf55948b1c545593f2327e0e5570b27e57e8b0711ea392148e8a58ca324649acc5f4fb0dfc4a48f48c1324d2aa942154a9f598bb11e39ca52ad142f8c5528b384ca54639c5de0c6087f9561343212286ff38d8484bf5575b))
(br 127
(batch 6 6 9 0x294bb25291850eef3311539eaa48c8adc4bb3762855491c662a911129f38abc51c449c439a2291a3666112710679086791a366eab)
(br 132
(batch 7 6 10 0x111055ca4908ab2ee53434667e4668f0b05da1e864fcf3a78a1cb4aea8729a3c8c51855a368e23c4688d179cd3e236523149aac3298a8b32acbba6a514c25589f0ca972ae8e2f11a25cca4d48d39b3e4615113f6f39a364337)
(batch 7 7 10 0x223639accc48cdf0724647123206aa48c9993348d563222a919a9c48a9232466f83844a7c91d566efd09bc8c934b8931c55e232919bc2bc9e719ec4b646246839ee2206f42d5642612463986f3f66e3cdc64d51899d540f33d9c666e7035ddeaa1b44d63279975cf3f25a438c229452a1c48cce9126d1c3f4be2949aa449a11b2149cdd56cd))))
(br 93
(batch 7 6 10 0x1568711a55a7c9189188d939cd3f0915641c289f483a253eff25e133217f823cdea32ac5598affad97c5155647c348aa26a8cc7dfa65126558ab287a38dc9d5e2143515ec115621d3d18a97a4f4357a261248c97c442347d93c848da124bc8788cf42bf3f09f93d164307093a3c1550a8758839b053e182791826557c65fe95)
(br 121
(br 81
(batch 6 7 8 0x26acc558ee4797c8883ec465a4de4223e96be64ea51234a83bd6c93116469230ef3539b166f0912e1ac425032725cfa1410c66b8fccd1e28b211cf5b0977e84d3787149cdceecd)
(batch 7 7 10 0x9f16223d3e11a9f49cdc58926ff1262689e9e49f12f09489212b32722290921939054a0f2770c6a509ac7ca297dfa9766acc204245164bb349a1c52609a911fa6f1fe974491911f66d6c26a6b4893526b1b4459a711110ca3cd059a564565233f448339e5273747822c9f09123272464dd117fccd2aab))
(br 79
(br 163
(batch 6 6 8 0x1f48f11e930465fe974a8505233344aac48c254c31111f27528c53e423a548f84a8c479564b444c9d4a4d53d09762cde12b3)
(br 170
(batch 7 7 10 0x91d44ff0892456625d46a512229512314faaf08d9bd4a1e4449dd5e29089266a2264912220f28990837a243ca4e6e450b1399f55e0515886f22a4c0c24544aadfe711111e47fa45560c2a5518ab0a19c5562d242a58499ae4e3f0d624e961f562450895585349890bfc184ab45719bd5e95)
(br 177
(br 74
(batch 6 6 8 0x2941dcde4b5126b1117f8970fd29a255eab0ee07739a966a24f437c85d1e43b8af559a43791971cfc4b9231bd4b35269090e693abcd6a3)
(batch 7 6 11 0xab062a8e662f22a62b8c8d88da3cc6338b3112633c96113d44c8c44a6b1b378890c2a33b8a40a3589e4913b8913e884a8cab468b36287d08b3e8bcd16fe2cc45abcab3fec32319e57c6c5592359c9e6e4d11b9e935b0810f2d8a8878cb8c9baac4d6363de6f270e644848c64fa2464d12248c8dd649a419b86b26b19446db455788cc5448cfa8b091cf46f44aadfe71))
(batch 7 7 11 0x12324e4e631112a72d3e92224cb344b14469090d36144849a3c48a24f222448a8c48a4cee291f224d6626a8f558b3224919f424cfa4488e53d66224939bc9d5e1198ab8c3e93537a4c08b3d44512ab7f9c4222ff55891a9424e6f09518f91ac3e81f8de7135a4c4dcde247337fb8c11d2e0a67144aad5e95))))
(br 163
(batch 6 7 10 0x4994a127094bacc1be06859c64a4e31c89727a949c49e93d84a54c208e11e127b0953da5c872689397c939c526a31354263e25419d2a49d7e71998a52826d478599c4389848f92a24ebf3893482ab)
(br 170
(br 74
(batch 5 8 6 0xa88637f844d05faab06b2833793a8c17caa6082abf50e0d6ab08b55a8ca2b8cdeaf)
(batch 7 7 11 0xf94d47cca4378a0a25571f15e37c6c11293a09f31508f938898f8af2ae3649c49cef2310b15948a43f45586d49b363205b9494a4bacc1859a1ce4ea324eba933235277eaaeb62c351167350a3b0ca449ea20c32794855a26820c3279ac7c49e52224e7a0c566e5f26a24e520de8f11ecd518931128f5783d9548f887919b436967938cd7c984054da932cc7ca2a890872aa3d5671))
(br 85
(batch 6 7 8 0x50438cf49ed144f493ca4893893d4252a612ce23c954b8954d41dd6e4e6b166232959a8890be21d5efd1120f6af5f9c68a0f655127439c40cf1f2facc3d9277ea54824d)
(batch 7 8 10 0x47cde48c919239bc54379357fc6d16af0e75781ee76af3c9094bacc9aa1625335252e31c86f42cd62473528648e8af90e224e353b9450f73f3eca4c214a2ce770911ae30a09e5fa8103c8cc7b10e530ee239ad033f077426522968a4dc1ad334540cd49aa3)))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region3 : ClosedState 218 (0x2000000000000000000000400009100400000000000000000000000, 0x4024020006000000000000000000000000000) :=
(br 131
(br 113
(br 127
(batch 5 5 7 0x24c9fa9ca1a436113e50c57cdc90cfd164ed3f5dd549492320d1620d4e0c6831fa90a357745)
(batch 7 7 11 0x14e578af9484dd23438ec6c09f22682a56b8af11aa306a9f38cb448c57c668e29c3e8de31676af13f8ca5acd4f89312337abc48e422473b116b0921a19c65a9f6bbdc4dd3e23ab38b8b1c761e2be662769fabc3890f4fe86d796ba44f8655988f9293793e1e5773b57bc496837d563220c91a766fa2887cb5ae4fc4fa7f456689fd4c85cb496c8c2ca8da290ba0cee3afd))
(br 93
(batch 6 8 9 0x49c8bccc4193b91c6424e32132d78587f91d504f31b08357c2e7ee902cd32d73288babc9392794c2c57c6d1ef91064b44a996762672114eaaca5fef1)
(br 89
(batch 7 6 10 0x51437cec7e87cd163b372523d8fd8ba049398594a5af128a3c67e13eaf628af09f6b9293c494bdd5f431ef19b6849ad448abc318f9488935aa7c11d579e5228b24e474af749477c8ee6e14b411034515e791ee789954f1b)
(batch 7 6 9 0x2c2aa8f1628aa8e34b1023888b8acce1c4c24341abc35d620da991aeb102f90c32925ae48d855ebf09dd85e24b4a7c9d1da0832d048aa4e90bc44651f4767693a3eaa1f499a4e17ccd49ec6bf1cf1d0e78ea0e52a3))))
(br 140
(br 121
(br 107
(batch 7 7 10 0x53cbc5a84bad4fa24c97408830ab93a4d222372f12e16a42cf54f37bb92711b71cbed2b307720d3e0f64b91b3985112e937fa1420d163da054ec111107b81a154e4887fa9cab4b884aac3df373510614e2f1064342c853f23)
(batch 7 8 10 0x1569513e1669355cdc59849a46ab9bd745dd3e49c59b055625ee30ab49d834107d0ad16ba28c4f56db7aae071d15625c35aad661ac7e8e51e11e2468359a14fa2ac236cf9ba3c34923123a2b05023f4f20f67909f41b050aa739c2423e3a0e26b4f89325c719769f3e8ab0b167a3c2ed3ee3097408c14f93726e4fc8ccf58a9ce625eada9c26e83558974bc458b4c266b433154f2312e26e8b53b3cd2ff))
(br 113
(batch 7 7 9 0x11dae91d9fd44518a8cecde2cc4ac8d57452c66b91d9986bcdc9fc76770316a2cc13e7959d8d9a4bc51e376d6bbdc102b35782349dcdd4f030b6d467e2348f5454f1b6bba41576b81aaa2ad373de7a35c27d0a27f5597c849b9512d2a8d567efd91855b5ca1a8b6517653cbc1fa694a90a28a7e2aff)
(br 115
(batch 6 6 8 0x9f9c49f9ac53a7c50e668a810243a1a3c28dd236a2abf55c2c429fe14f37156ff10acda3841b34999ac84a8cb34892919a09aab48e244685989aab48b063b03)
(br 116
(batch 7 6 10 0x15184aaca2a7e25c25e7efd55bfc6b98212a2564655246475d89f13ed75988535c6baacb88ff2aca1ced4e6baee6b1b047c755e35e3623f3f33c6b98235e373584c2c9b9377f824d6697129aa929234b19e87fcdd2341a9daf03)
(batch 7 7 11 0x147099d8d561065f276bb2ce8b2305467ea755bfca8a8a0bfaaaad3b91848e8a8d14555a4416b155473f4689faad231d99897166cd0b34bb5c2ad060d251a459b45026aad2229daf419bc0c51897236af59885a8c0e64646d5e4bace8e28c1f4939e636b34f8a5ca44fd4e85a4c9189110a9f8dacdaef7)))))
(br 143
(br 83
(batch 7 7 11 0x4ecd71fa79a8c1127b8783c9ee0616a7b35de611ef310a3cd1247c3e36b303067b437c887748cd7e823cfea507947b3444b5e363f4234e2235fb1d81860a67271664bb5de6ab09521c50df2d791835d56e915ef98d9e6bb)
(br 155
(batch 7 7 12 0x1e6a315e28cde45e461bc4b89718d467979acc5295e0af31a6424437a3d4a23d323b59c6c17e735b848adcc640d1b378e3b088f6087323dce276a514a91c74448953992ed7748b340c24448b5cde254811fccee37e8d70fe6ba244487609744cfc968f0976b9631d86ba5c96337598eacde6ab)
(br 74
(br 173
(batch 5 5 8 0x9a9e6a328225ef208dcd64e9178893a4666ab1561571b84874c8daebb)
(br 191
(batch 6 5 9 0xac86f0eed735abc9d87b3f479a5c4ecd66f48a8c578973cc8627aaf7184d4fd48e8a91358974f44fdd2225f2af6baac23d562acc5848991f2ab6b839aac28a8755b8c0ef5339c2d5ebb)
(batch 7 7 10 0x4f44fceed735b8c4f5c68593d0e39da95e6a31c6246124d4f922e42eaafd5792d135748e37eabdaeab039cd52110b3e64e7906b8b88bbf68aab5792d1562ad5ef928ae98485665af92462ae6ae96baec7192155848c55b8d76fd0f13167aa08455faab5dced5e42c3f522ab043a3d56bb8483786f39abc5aaec96a7a1bc7ea04349027357aadaf91)))
(br 173
(br 38
(batch 7 6 12 0x112ab132bb156aca82a2e4450c9dd74f1236e7948f12c6068cd23763be8ab0fd48a46b32089911b59afdef519a8858f3294f75d1af59a0e146b90f558468a544aae161af231330f5d89916655b349ab5de7791355589abdd1b598e723673ace8e1571b5d848bc43b9562426d59b35e761)
(batch 7 7 9 0x8f1cacc5a8b54087c87947b351a0f63cd1f850559a878c9e535548aac7c9324fd3533522a326a6b8fd3e61e35dee2cc6b89159c5d5635c8f1e2aaa8e1611e91166995d85bacc23d464fc9a92136acd56cd0fdac89759b5de65f))
(batch 7 11 9 0x8735b8c3f8790de6b5788f11e7b2bd6699242858949f421735939e44f457b8e766f4887caab51132af07b23cf238c7b37a463aa30e63f8630be7b2086bad408b1d79a45121c6af16a3e51a3cc79c4502cd0aa1e33d2ea451eab)))))
(br 116
(br 155
(batch 7 7 10 0xab4f48e9358493d8bbfc99855d6c7f6b845aac8ea961e11d91bf42535b3154b0f7fb8c48eaa8480abbba9652ff878247519dca5af0308b116126b552a9c9fabdc610a9f037a253eaf099aa8932d81650a9f5a863126449fcdea503fa2445a64de29c31a247f4fb5d662342b31d8b88b9fd0c60cd5571b)
(br 158
(br 83
(batch 7 6 9 0x8d78854eb7235d91171bfca58d7558ff48d7623494a46ff475c70f0d79fa5e2bb29878ff35e4703052b1566235562ec46b8c9392738cb68f12322d1aab9f852acce3132d70ff4c87942aee6a48e071b)
(batch 7 6 10 0x22e296664a6062dc6bdee46ab1c61669987aec215fe2b238d3f1b579c445c8e91d52ccdc621f2981844abc1124d4facd0315e59b8ce222e47442932a599b8c4be2e4bc52b161f032fdb412d6bc5c5dbfe460bf55889265664d8d84693e3f87d8d88d87b5c91a222ac45ea32387bfdc75b))
(batch 7 7 10 0x2242adfe13e89579c49693552a5408d55a0e121470b57afc09f87c8d0643c87a06835282253f1b57acc27f1b948919966a48c8dcd44c8ab8dd4442d260cabf4cca4e23fc96c3d0324694c2d0649c84a4638e37351564d6372d4ab5c8e871c761e49c8ea1e4748ed2c2978fbbcd556ff9184764e282790bacc4a4e2ab25238e3b3f40c22d562aca3b8d3e27d3f5dcd636a7)))
(br 155
(br 85
(batch 6 7 8 0x23ab0c5c66a46f308d94a421227f27cba4544d5af21b0852cd622ff04fe3a8b538f323acd59887c75aefd)
(batch 7 8 12 0x911e6244f35b9cc2ccfe3cd0345d466f121798bdc55fe242d78187cb5e2e931ee4b427d6647522f18b8f7486064b08ac85fe1bc484f253bfe4643ca188a98d4effb592343c242d74fbfeb68b0459a4b30f31112a97d053e8185b53ed7908d708b6ba7c1fd3e888d7a0acc1676f545af210d74f845b5d673f7982b277399669f23a23ab337a9439abdf22cc24d3eaf1222ccaf27a334cc75e31b))
(br 127
(batch 5 8 8 0x56c4cd4f8f14f61266116f725f0f91a3aa528a8790f91ca455821f354fccc9acbe2b11)
(batch 7 8 12 0x5445b9bc37891a4676af25e4d6362a35b088a7cf73b91b5c48d1b9f89fc6c46d224ed1b42c8dae48c29cb37b86f8db5c48d071d5288db5e82236d788bcc4191b28648c91bcd33593893b0b38ec6d5ef125e1565949792f9dd4533038e896b5c11e55855daf233b31252ccea31d8b896b5c5788529daef7266528856bbce46f9)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region4 : ClosedState 218 (0x20000000000000000000000c0009100400000000000000000000000, 0x4400006000000000000000000000000000) :=
(br 85
(br 116
(batch 6 6 9 0x19b230898ea32d72128ea9c5393144da48b845a7c8593ee313584a9e4612b1a647790e69bce4112d7aacc63a61071c751208b9cadcadcdc41a3a4766ae311d9aa9e468d)
(batch 7 7 10 0x3cd1524e9188e822e871db3ac49c88ec55aecd9bb8c88a2e445c627e0b6978bbcd1e2631d1358ba55e24ec4eea3554d450d4b4a95558cc61e33466a0c3368652ca8cfc9aa7f0935a9e472b1439182052eb9106a684ea0eaa753c84ba9c3c85f4ba2a8f588719d4719718aa44418e20e39595191c76aa8d66871c9c4bcac71cec8a8b1aac8c25d3e4544ba7c7225d1b4d0f34bc452b19))
(br 120
(batch 7 7 9 0x262ad11d418a2af09f262262694cc4d6e2ce3ca2c215062549792fb29ad171915d459731353bcc8e84be9f238c93345e5624648ce448ec65395e65067438875392b57a0e0e4ac9d9459cc8c578af4994f6515e2bd5a53c7626bb)
(br 135
(batch 7 6 12 0x44a9c4f8a771a0c25c41a656e20c899318e86514b2198d5a2631d41d0c4c6324bc9cd96566753851e628f0b953c4de61d2469512eaa8935b4cc4f2a771a2c9aa3235e2610c8b06398a12ad0e91da9d06bb)
(br 140
(br 65
(batch 7 6 10 0x23aa711a5b15a25c2b4aa4ad0b6b0851fd2d4e8b14e26242ae6aa33ca6cdc10a6953caeca4a84c56ead25663d16a789bcc13f311e73756d161d26d13e5195b8c2463a06d23b711ca4495a626956907116469b54ebb)
(batch 7 7 12 0x1131139bdac588b5cdc53cbe874b057e96a7a1cac5b869254226b9a198d4f0314e29e6e246268b88987529e731d03c9cd4f3781a4c0a7979ad2e8b94305f53cde0629c2dd3e6b71891850d2ea79794d33ca699f4b9bd741354e07ea7b48196ca34a9e472b066cfcd753b8c5b832c75470aa256851f8ad21d954f034586d127b3c1c56b3d768d))
(batch 6 9 10 0x319ac4f89f5c94f2b14e8a8a70af98d4f090631a54f1379a2c25c89a72991c638e569f5b86b0f38ea0e47507749390bc9a6132b23ae3a1a2d4e0cf0722e4e4b1839518982467307aa9ad768d)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region5 : ClosedState 218 (0x2000000000000000000000042009100400000000000000000000000, 0x4480006000000000000000000000000000) :=
(br 92
(br 85
(br 102
(batch 6 7 9 0x2570912a25c4ba54ae58c4459ada8f93992c5caa86f939391473ccc63e244a583ca56ab3192c3c9a8859e49ac264e42c3392f118fbec1ce3e14758cf331878958889abec59c961212240ace2f23)
(batch 7 6 10 0x26a652c4104ce1e66222298c7d0939895c45ae9512b2a90b2321cd3478cd46bd2c8792324b174fd652a91034a9cca23259955624441bcf605339a5c7219d1b4724b0b4aa2c20d3e45cb70a247511accc4be3d8b723c3c97d2ea3))
(br 120
(batch 6 6 9 0x4ac59a3e49df70f0b74f87b51c2c4e8974284fb3d2a13a8b22e85165429e495a594d0a333ecf6597c644c52a5944ad162628551898a152f5112e59cfe8b13)
(br 125
(batch 7 6 10 0x889193db5c14589a225119c71c9d3ab313e11e27506513787924e27e553ca3c24f09464a26f2ba8c20c399ed3a2544aa2d62102650ae2b23e63599352ce4ccc71113bb7c643cc25462224be3246435ca69ccf31199a553e97)
(br 135
(batch 6 6 8 0x8b13a8324a9f10622d2e4fadc234469e446a5c46a14f62268d24a8f45a9c0f6a78981ec5a8b10a9d22e2aa7cf2334850726f27d2eb3)
(br 140
(batch 7 7 11 0x27420686790de3d90345145162b3318594d6a3146575ba144594545d469514e16e2dd0b6514e35e574d03494c21d3d4f23286b2b3d162c43ca9cf68d26e93a2e27c9ba8d2a53c53cdc4f81bd3a658eacc998a79b8959ec3da5643123b28a7dc662a19af16791274f94695a582e8b332d952b167a2c451713a4acb313b2532c762683)
(batch 6 6 8 0x262a307b889559dc7c4193e4253b539172133b59cac4c40e92b353c89a8f77d03dde585a2e44cb1313e25c9f5b86b23a8488b2567b3de2267040ce5164d4585172b84d0d4e8d))))))
(br 102
(br 85
(br 74
(batch 6 6 9 0x8f11f1f2aa5544e22331a0b5c445ae7b08b123392b887a2e5737893d048fa57112829cc5dae1318f9cc13115dd71641049e1648e22fba3a0cce5f272889358491755423cf3311c92335c5697)
(batch 7 7 9 0x5f4b9d4328338ca5f4ba0407f3a8a4be21e753ca441e48f9fc459c4ea0f275489250fe32ce50207cc3eaa750fe072814b9951a8f087c9cf21c448df62467322e56654688d23c479d447946076d7459950283))
(batch 6 7 8 0x4442c70b1322273132518aa9d43aa3e6559cdc4f88120d468d0e325d670f1132473711f4798c0ce75515022b4b92728298c4c1563e91c4411b359bc2546fb))
(br 107
(batch 7 6 10 0x13509989a744ae229f016d673723a8b84eabab353c4d061ec4fbbc539662cceb374bc644b61218b2f25e324ae22fb21625719233553a89108312d3a489764a49c4fc9795c44a087cd05231724a47c8b888f9125a0a462f5928e938a3c96160bef9282918bd2d2aab)
(br 72
(br 137
(batch 7 6 9 0x12e25cee19e5541a8c1dd464bacc8e825ede835188311f9a8978c95d67371463c926e30fe1de321dc1fc8b4b3c88315c8c89abecf2770c5499bd469d07723a98ab56e09a4ad744bc5d460c6ad2144e53a4c4a35bb1566f1)
(br 132
(batch 6 6 10 0x15903eeb337bccd5250ab92e44159a5c3e4b7d02b4f33513a4192356d16f28d28a514d226f89545458e931b89374bca2c5c59a8a4ec8b9bd9e9b19)
(batch 7 7 9 0xa6cad35494959317d853ec29578c2c076ab1569d4a8f14944ceba78cc4f30f147ae9312ce8ab88e33bc3de82504a0cde4ab328aaeb3eca25628cabb3cdca395d9199e95a6c64818f14ae3209d62c64a788cd766f25071840d766f0f59cbcf208fd16470326e78c5c29b179ba5e102b3b3c65471d)))
(batch 6 7 8 0x9f0f64652ea7125539470d6ef0979bbed575922e45c93beece494246979bbeeb2a30ab3c887d9c8f8c9452ae564dd2b233677dac423e324dc53cad2ef7)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region6 : ClosedState 218 (0x2000000000000000000000050009100400000000000000000000000, 0x4482006000000000000000000000000000) :=
(br 113
(batch 6 5 8 0x2445193948e3e256af0fe21e471f88a0624eaf35e16ab2564be4e8f8514914b55f238393123e93abe16f1)
(br 85
(br 133
(batch 6 6 8 0x4ed27139277416b852d26d78b96950498a82bf93c94918bf48c725b9e21273cd04b72af23b0cac48a22334ca2132d2725d55598c452a14b84c8e4b1f)
(batch 7 7 11 0x4b48ac8d2516233484db448d6d2514d3c9e31559909336472b12a474732a32d2120b7a5cc53966c8e3e2c49d915a9848d4d6eb319b2395c3c5888a9158ea44928958fabe46ef23e287590a59e4355bc8e4a2a3574544a95788d8488cdc5663a2469598c7d9b03))
(br 93
(batch 5 6 6 0x95ab4438179cd6291a345190722e23c834acad5ef1)
(batch 7 6 12 0x4ea4478931495231f0cd5f8bf3c6470721235ea628c5064aaf4e92778a4c5b8b1858b70a75f891a9e0ecd16e5fb5d1652c4ec8c474515f91d83b3547031e20f1578bf39c5cde27d178885399b0f0bf8b8912a70f9b9cd6e4c466cdc5b99a2ddaebf8189d0f691092a83653c9e2668f157c1c2453a78c7c879ee41ca8c252245c0f7455fbdd5e12e2fe6e7366cae46b3))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region7 : ClosedState 218 (0x2000000000000000000000040009100400000000000000000000000, 0x4492006000000000000000000000000000) :=
(br 133
(br 85
(br 146
(batch 7 6 10 0x25b3910654c570945448947122a3afe132328e52cbe9c65f878158cd2fa1e47350b3d1e1e08348ade471d1274888366874a6aaf1234ab344a89d418950d522bf02bc9d220eb1557a3ca3863d23352fa2ad7158d728ca3946171226bd2d6f41)
(br 152
(br 74
(batch 7 6 10 0x334a395bbeb5c3990e0ce912e97c334ce3350e52c22e23476b9ec2870f6b91f23ed712610639984ca11ed71d2573cd544191623daf2d2f8e424e911ec3dafe3e2a67b335277d90f2ce28335a3c541e51e0d25f33aa72747dae2b)
(batch 7 6 9 0x9d6bc74669235b15a24d121ecad1268921a0c28cf221c59dae834e8439ec8f23a45a4d126513e24683122b93d88f2744391e4e8a30f659eaabf489544e8cd24647a46b6752fcd46689f9471af672fcd5222443c5552a9e57315))
(br 143
(batch 6 6 7 0x11247ce423e3a7127248c5c67f118e9944767e476473502765ad724696c24f642491ce44248da6c451295)
(batch 7 7 12 0x246116758ea244fe821615c9476bc465a919615064e26b2328291c5686fb17e1539aa559a50ca0c5c91d1e3a26b159385fc8e1243c8891295b68d71839cb3491cd49399ab1aa848ae4d712747972b12122c74d0b941d9e4ebf24649c46bed0648e8609c711419aa448894791a357ecdb090f2128926a4741cd06b766c8dd32b))))
(br 120
(br 87
(batch 7 6 10 0x1c445516e32728f083994478872196dc64992716c8bcb5466b2464ad418e9552ab2b9ae0462923568bf4d53216c1ac7989a832d19f354a924628ea1153250428c9a5b0e98ea0d0220eb0c547dcd5234d)
(batch 7 6 10 0x12d4e41947909949add5a132ad062a35dd042557625aa334dc420ea35f851cd427d477f4a84195ab72622fccf4ea8eb609356d845da47311465bacb39899132273926a2de2b318ea443692f13a834f89f7190720e262bf1aa2c8fa262156e7729b17115839150ba5f43898a156f670a3c5428c9df68fcd546b9))
(br 95
(batch 6 5 9 0x8949abc48a8c518a3095a091d1da4d5f531137d9262260f24fc574183a4d5e24c4683897d269151a742629d1220da9d2450efb45891125429a441cb742879489ed46b9)
(br 125
(batch 7 7 11 0x22267a7c4251ebb11e4aa8c11eb9097a16228ab5d3e2448f25a91d4c4a91e54dae93093d065a22b418885f9ab8d5e1a407a8f5ca7c5f035ae53e7b519e42ed5a4fc7b8959fa572d0933d8bb67cd55e13128ab54665084aed5a0f239a4645ae449d0aa5b5d3e2832724e21d2acd13593ba55e0d2771728709d5789d5c85ca7c772b9444f9c62631527f23b7898c4513969ed4683)
(batch 4 6 6 0x8571adcbb13aa30995b8954ac56a0d770f)))))
(br 136
(br 92
(br 85
(batch 7 6 9 0x8f0fe8d1313d9c73514635d2e0cd91a5e3a17e81a2c974491f1f63fafc8c97d5863ecd46994154aa945020aa91f3158954f31523e47e1e098dbcd69f778ef1463dc7dc64c425d626726210d2ba5a0e062c43c9168902bd1ce65184911a550e395b5d167b102102670f4ca1949219c3f02a571330a98c564114b47a8d3ca5df695)
(br 113
(batch 6 6 9 0xa31467b098931a39ed4e4543facd3e28c51a1c8a92a9f7d9e45162627e1e1124aa7df68303dcac8cb5d4e2253e8d)
(batch 7 7 11 0x4e99eaf01da54976783ca555e9f13a4ac4de8b195382047b95a9e2a10eaf274106cf4e88113f3dcca2b57a5c0f2cfa3a2a9f7da2c0f6838c84aa5c12e4e994f71d89825c9d3c8974aa7df6a307b4e88ea248b12b2471f3da7444a7c4f9eefb3c8958a3a99ec7dc55062069596c195068b11f8998c2293a44a7d2eb3)))
(br 87
(batch 7 8 9 0x9d22614132c4d3a5925647dee25e96a4c9989a5c24c1273732a6449a7566bf23e9581d4814aac64625610e958fc8dde4ac4664e8f23221c8fc8923aec7dc6ab24625425507454253e4ec99b0f530672b9094fcde565d87107b9aa648a8a0b165e5592b4bcf6810288db2d4981699be16a72d84a25aefb)
(br 102
(br 74
(batch 6 6 10 0xe249835cf68d71a9c4fa8c1ec8d398fb4b83dd4ce24ac5f309312569abec4c63e2354d4c656262a693195bee6a17c2486726872738a9d447df69892b47e2a54c25cb1cdce6fb9a8f4f2ab)
(batch 7 7 12 0x11eab0b3089acd6e814b934459c648c0e2a7aec6491a0d460c48f985563ec419f6a30fb8faad0265033acd624f87926497879266627b2acd425d563c8a74c82adf659e1503151197b853a0c53b8cfba3871a366a85))
(batch 7 6 11 0xf728b1722f374c49a9de26e98d6e1f2b2624c6ba514a2cdd318f93595898d1ca7c8d2b19e54eb27bcde5afb13a29c274f6a341840a8c576468d5d8bb44c9f94597851bbc28dde2196a264ec9db0b458f90f47c9190f96d1e62fb84a1c5d97e2143dd16bf0f789a5d6638c2827971c3d4e38c454e64191571844d1c20ca255458954bbed3e1594abec4adc615996cdc5fcadf68b11f0c3314aaed56d7))))
(br 139
(br 93
(batch 6 6 8 0xf14643c51a455571f1e30715a4f88d1e227d12ab4a8af58cac2649125a2672d43c1de3132b241c4b5e3134389ac4ca293b8cc252223e161a0d1626f12ad5f23)
(br 85
(br 129
(batch 6 6 9 0x15192afc5f9b45464a494a8c663ab922a03aa4647458c9512a2b696d158b3338b32df6387d0440c764acd)
(batch 7 7 10 0x4fcd419b453ad351529b1f22a9a96335e835b2328a8bf13966a342fca62c4cd35d15154a8af1d20aa6b59b36822c75115b9297995d2c496c62c612e99a9354dc4d686ef04486b4ac24bb8afb0ce68a2bccd1859cac66b1f122287393583be72959d93751c051579168b395c848afc27d22b366c96b323))
(br 89
(br 149
(batch 6 6 10 0xc68712583892cb33526b4d48c4b9e3153dc4b9ae11257579510832829722d6c5fc7c9625e25caeaf12e1fc7eb9359bc102b94b85ca5d3e27c4652ecd0cda289740a46825151f4563ab7)
(batch 7 5 10 0x27c9299a0f139b3e765b1093995b2fc4fbc6c611fa2ae44092f3b9c9ac37848d9a6f2de4995d2e08149a5c3c5269135c8c8853788123a9178cecb62d71d06f5ca5c9ca3af135c4c6b8de2e52e35d7e21e7926f512d87f23a4746e5ca5e7703))
(batch 6 7 9 0x4b922b7162bf1722c23c6b3239d8912e43c52225d0e5b0be234e2234d620e24682f156cee723c4a2ce43c5225b11a2b44091a539ccee3a2e4516331d08ca463a5b0a1d163226f194bcee06a3))))
(batch 7 9 11 0xb28ac8e4d2ad2122e626af2121359b9cdd29f020d22812b626a321e27df60837da757222489a0d5e2268309f9a89f3a88cc548a7948acc838b159859a7441a7c59841cfd354553eb91554881e4aab920d3eaf7da2c469f6788fb3c66a2130f10e378775bc4ea6bb1d28f9768384eae42329d5ca0c20d22a32ee261068d2630f14b44e8b1907b4e84b92c12ccb4b45ae6071d))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region8 : ClosedState 218 (0x2000000000000000000040010009100400000000000000000000000, 0x4440006000000000000000000000000000) :=
(br 119
(br 158
(br 113
(batch 6 6 10 0x2bc8e91d37c7d2714e2552b57c8c438eb3c891abd2a0711c81f22835c8ed22b527a09e4175a09e55af14889115e48a1c47a554aab)
(batch 7 6 10 0x3c42bde32b058aeca3939374ac5d96b51c9d3e2c2af24ea28d62bc6b78a8e46fb07d89396a8e6e13e670faaf0691e54e851710954647c919c55e910919180c771519f53e24efb49ab5e2eb25a789111792ed2d26f2b84d4df64b425ca1cb61f5324ea9c5dd62bc2295e912c6106955786b489543981e6aaeb8fcdcb19d660892da492d05225a495d8539579344e6e210711aac7646ab))
(br 146
(batch 6 7 9 0x1c7450a393a94a28a397bac96a162161071757bac9c879a0dd54648d62ab0aeaad22424488871c49175d548e4ac5184d55a44d6bf)
(br 170
(batch 7 7 12 0x25aeb27e4e4488731f526b7a9c6c5f9462adae4b497e0451956a575c2c8e92d54d2f75a8e2adaf23058aae463ac75a4c244955faae37370976b88ea457e245c64bd7614a38e467b0f1a38bb97a7dd72b123439565340b2cd5a95739b1897de499933ba92358dc63b1f2be4cece162ab1634f6b937137b3cb43986151a94918bf94a449ba9a2fe836313e2fe838112ab3d15d614a49abc1ad0647a8d9afb)
(br 176
(batch 7 7 12 0x2bce3049ad4ab4a95aeb09366866d1c9baaf0649ecefb08375bc41656a2ac2d59aeb91ce4a192b247ab9b9097dca442891a0c5f9c52a273430af44bec2688f4acdd6a2144be56c6a55e34502ac9295092cd3a8f21f6978a375834a55aea516e3ecd224cf2cd0e8bf156163a1a0dd77d0997db34ab41)
(br 188
(batch 7 5 10 0x7dcdcb28691f44a9c6d34326e84895da495cbc1f65a4b613430a322e93758ab7dcdc3b4d24e3365648e6e849650978f52a7110b4db4d1491893d5cd722f632168648c56bac9999afb9b8bb3ec93aae3e49c93927569ae45ec60a348bc50b431d631aad2a8d760cdc93c7c3b41)
(batch 7 8 10 0xb8d154127225b5b49e831f1459192d2c5f65945c6cf45093bed2a66d06d609375d9e720fb49b363737272b48afd04174ff691a85d5052a49d2d169a2a5b2910f5d5573938855ca54517555ce4c0855d4ca7dbefa4b4a9baeeb412a9532cb2916a87ce71343))))))
(br 133
(batch 7 6 11 0x1331ae2c25593d042fec32919a4b52a4a5412a896d9c5066696b5ef23343fe535bb0d0c51a5a2fcce12aa525a25b33b3b3494bfd0e58cb08a39e6833328f2d163296bd54b2a86276b4855cee221da69291e34db085baac2dd574f4ec7194d156e34ab5eab2b1ae32a50efb694e45888f506cf1716747a832796a4625ea55a8ab51c5768696c257f25)
(br 91
(br 146
(batch 6 5 7 0x11b0a5599467311228d4ab508188a9151afc21291229030913ccac122616bce67a0711a8d72691b5050922a457eab)
(batch 7 7 12 0x59cbc2949311737a45573d2865a503a68244e63eda68a0d62657e6faa8e71e46bafc112b38d81368a8926606cdb09712ecaf8238ae12e57258a72d9e5673708925cf229491378bb40e12ab38e7b2b15539e7246c81cf6125ac5d8ab71ccd2b8e816b95d8d9b39048aaec60919bd8dae40e133d1713c67a38c244f22454771aac76f6225390898d8a714a876bd84536c309a185dc3c29ca0a66c31b38e4f1f))
(br 147
(br 42
(batch 7 7 9 0xff1d623d633c6c33d1d6968b0bacb0c5e7b2b1612a654f0b37a095729f71133a0d867b1f141bc98128379b29418d94f28b712822bf416bd9ca28afaae837915fa095b2c6add1cafd06e33db584cb349f97b919419bcf6c2fb)
(br 56
(batch 7 6 10 0x4ccf442d14aea524bc95a4a978fbb3abe8a3d0b1e54b8a562b7890ae15c8a9548da67a7909492f257614aabe8a1f6912b68514591d867af107d225262e33d4c836a3c5193e7d036a66e2891a96914688b352b2d)
(br 49
(br 14
(batch 7 6 9 0x16550c7d91fabaa74112babd141bcab7d8e388855bedff4d1f626efb4ae8a59c3fecefb10af1a689bbecc6c7e836116129b377584a94eab7197128f5f534a28d7a6cddf61573b2947594d7dd1e573d1c651d2d75a3725)
(batch 7 7 12 0x5154d4bc5052b4ab34584b3cddf6079b0d063f85009cf284bec3ee8f2bb486112a792c65fe5637b0cf475a363ae232513d4c851b9c8342894e14a2ac33728b2b237251e8a3cf43fd377dd343fdf643c9b93784bece39e91b92da4f22c3434dc4ddf72911b958cd7dd144ddd7255a8b0d354578e2412b4aad68a3c45898925771b3cde9a1f7475342561278d867a38d1b093b0bae4a39))
(batch 6 7 8 0xab0ab5fc6c1677b2bb2d75c7c4f976236915590f2c2eb418a5156910a555a3c6691743e7a9f59cac5054f036a1d4a479e8a33fd6a4f4b0a95e2e3))))
(batch 7 8 12 0x21226eab52c0c2457f1b08baae062add71f2c245cb61473b3fd6a1e43c52223d4b3d55b8c96a7a4b475bc68e4f455cb455bc54b2b25648c6684ab3743557d8669e43fdc77d9e8eb2fe4a4bc48d5695b3427df6ffa28929fe3fc4a88758ea44a9236991aae7228b251563acbf92851d1cff162d77dd565223e954a47d8fb2567966cf49e917959557dd16c271)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region9 : ClosedState 218 (0x2000000000000000000040020009100400000000000000000000000, 0x4450006000000000000000000000000000) :=
(br 133
(br 176
(br 60
(batch 7 6 10 0x2cb3f121556ca58e23312269389fae51398d041c5262bd32cd222909313c66a22617e6a47286c5a0d7441e86133132cb312a627ecb092aa83c467e1b456954cd22331a0cb426a9f909463345685f222467511e4fa0c17e9ea35c89a93490a0c7228d2113251a0d8a23ccd1474f425df4d)
(br 65
(batch 6 7 9 0xdcd2a52121f439a944a87212294294d28f07352a1e637511624cea3c475b88875d8af6bc4c4c8a3428671e9332ab3f2662ecaf9f8a342d353578c845052211d4a0c27b3bd461129324288a955ecd)
(batch 7 6 10 0x44c28cbf4f0bb9f8bb998bb96d9c56d2651c9c11e33578a551b9c49848c66911ae93578811265f0711e9ed46bf12747835ab49a0913acd4723c4e22824d147ba8e6622b4392524a5fe71a185fc2457b5dde4ac2457e11331c2dd4518e647c9c9faa6a7894a5b67a193117ef1a384891438891579d6aa8708f1e88f17e911988fc2b5d72ab)))
(br 170
(batch 7 7 11 0x9fd9ca1888e067f2113f5c87d5292727e87b38710116527148aac38a8d7e123196696424d5a2327d4f84a932bb1766bab69f9097e0732aa941ad7e15d0eb951a142557e2bd3e2547f9e5762bc479e4bf4984fae54635d290ea3692938dd40ea35c6a815cd349d8b9a38952d44ecaaaf6bc4556b1)
(br 140
(br 166
(batch 7 5 10 0xd7242ff14190909518cdc890919a5f24233e6aff4a96527f631467f8a30be4d49b6305f9ad1d0f675c91c96a561aeb15f95d4ec48d63a7cd70656cc4ac642334969630712a2e53e24cda24cb1172a32fa1c2ac48a7d72d7b38e427dae24c51ae4cda79474d612ef)
(batch 6 7 10 0x4d6274f2ce73cfcb3d1c9f93f16594cce9e16596d9e8f07093b387fca60e09ad9ec77d5a4b1a564a6cf65a795b096dbecf65a393128f4115a28cd6bb43))
(br 152
(batch 7 7 12 0x44c9f855b5e9e146b914af1a3dd439a8e8893f1416bd3c78d1eea135a1dd4a1d8c2e22e56375a0975147babbed250c7f885225de06151a157375b2d3c89d4c3a470d717e6066a5d8bf42bc484cb6ca12aab27e9a973b185c8b947a8c2deb9b1ac69f752a713a095428e9ab02f128e306132db28a1c4c44e7e1ff3f73dd6ba39)
(batch 7 6 10 0x28769049e134fb8909b4cd4ae88f15a40cb6122b4a35cca41733f96883cb6862cea327f5b27f538985a6232327e2e255b5c9e9f41088d3e9a53c958f162d36764255d17e4b6134da18bad3c53e875d2464aea649dff090beccc3fd6ad7a7c466a54c15d46093d3ec6a3788bba9a1489ab6113bac8527a7cd68379)))))
(br 115
(br 98
(batch 6 5 7 0xaf87311b5695d161ac39dd490d8506af0978f80f69948afd025842964337089a46828112e15ebf48ca4aeb3)
(batch 7 7 11 0x484a38b3d0447e83791134acf6a63ac27aeb4aaae3628cff0a375cdc96ae313b098c9a95b29e53e837128355113a0d1455bfcaa44ca0abf372564a49ea27419a894d56425526a48491949c6c22ae37272de24eafb2889d166a157277f8aac7c98a3f7d24e49d6fa09139ad144ed56ff2a899d049dca4ff83807137ab52a44d22af15e9f27e4aaae3719))
(br 127
(br 79
(br 85
(batch 6 6 9 0xb1244952ce2b49560eca0f3619a8569e4c18c9549b89720e320834a864419441e52a1e642979a98cb089ecce22162518c95d48d1108328cd64271)
(batch 7 6 10 0x119057429cc4866e4b8909c4f29313b90a2c26b3348e7a26b3726b3329b2390a0c629351832126a267114667a314889f6435b38809333c1c6ab513124582449e52abb13b90845ceece26a8327a4d49ad8e8a48eab192a9612671126a9ec640deada293f446ab213891912e2b683439194acf420cfa2b4e244c858aaf))
(br 85
(batch 6 6 10 0x1444891e13519a3ccf2711e4189109295339c4b089bcd6c619b3557449e7a8cd8e8e49c93c648492f37a6884b3493d9e86630794b99a59c87c852b6512a1d6952a822e429524ce2b1)
(batch 7 6 11 0x56943227539a98c9307125449c4c4f4c64858b530f2314a9a269119e954189a9551e695685721c9307d438994785b499e4479266f58aec2b96226a952530726aa288720e7f272a8b3ca490923242ad9bcd49f9439d92983c644191910763247559fc9ce220c4ec99a42731dd4d8aaf)))
(br 136
(br 98
(batch 6 5 10 0x2643e8184953ea7e6e14a7d0f68a732049e839cf6462469f13e38d2191d3dae0851853e7384a0c518870973dc8d5ebf)
(batch 7 8 10 0x17112bb4d4c2642d4f29f26d840aa792559b3d13da995328acf28a9da1e3e20c9895d9e8a9cc6fe9525698ae68e4f49ea6212a3aa7e76a508329b2b5592d4853eb92be588835a4b138d3ed79b98c9b8bf28caf9062bd7e519ee462551b146369d6b104bb5d63231379e91fb3d4c5188f1b562162b521ebb2bd1d5624ca30a9c266f672564ac96d8e8e0e646dd6ab11b19abea61f54715635e9e6b91cf53eef))
(batch 6 7 8 0x16a61164a3858a5f0a812442d6aa71025d5b4f89c6427c58a5e6e13e27e6f433884d69e8327684d1e3323)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region10 : ClosedState 218 (0x2000000000000000000040000009100400000000000000000000000, 0x4470006000000000000000000000000000) :=
(br 120
(br 127
(batch 6 5 7 0x21650c45c6d4eab062d3e46bb15e27e6218a4dd5eeb09967aee43072525b890a6222d4f532468ecf57713)
(br 133
(br 137
(batch 6 6 10 0x2ce50f0b2927e216a73113ba78a7ae2a31462af5316506bb43815b319f957c690d6f5d131568bc924860f2a342d04a194398ae22dc5bcc5710a34a8b756aee8361)
(br 119
(batch 7 6 11 0x2dc2452aab1415e6c648d5ea303aaab9d4890a2aca352cc4aa8b759e8298894a629314351a657f1d147968bf998132835f95c2c2a396a5e10735165694a6ee4cd2fc0a1e861221e4aae4d474728f2f087518a34f85868f1755d9e62eb)
(batch 7 7 12 0x2449fb1a8c24506b708b10b35519530a35525f414756eb92422566a122bf0711ed7ea309f9db8d731913b5785c8873526a22c295164a89fb090e42830950ba409270ce7b9aa4506bf5585708b9aa42ab71cac5d89d8a3cc5071710e52887cd86914796badcf67518bb146e72aa2669a4fcb914657bac8602945a8d0a839084a52749abc0f731a38811264c68e5d48a8d7f07)))
(batch 7 6 10 0x14b2b4748fc8c51e624c45597eefa0c5c1227909714e8b2de27755993d057e633dabcd409790aceeb1f14e48c93ace831375b9c2ee422cc59ca4579418989dcacf629f130bf75895d1627292273b59b15ce15ebed14958af12162baec34d13314b312a64c6ceeb779310a33f95e9f62d062f07)))
(br 119
(br 133
(br 85
(batch 7 7 11 0x2d45a82a975233509a1a4862565a0dd43759414c63a23a6b23a794942443ad227941cc4a38799880f24341a1e872dbaa8c8784ac8dae2631db389481d46b8ee166a9286d98d06eab1071578714a8955190f424a193f359095be0caa92524a53c92d0e6229a0dd4988a3cc5d68ed9d22bf)
(batch 7 9 11 0xb70eba1a22bb089a4d5e0cda7c8d46226af28dc627c4fb361e8310e5d8439c4af2ca89b3496c4450e3a669252477989d05022ec5ba4e361070744ca304fc8cfa08521c4d06b771ad4122af3d89109194a625b2c4555228d94123b2923b1b40abd2641c4187b2ed040fb431c63b2901356e913dae546bf))
(batch 7 8 11 0x13d1aeeb13d04de9a14ea6a3b3a5dd72d1462829315326ee375a8c4faed6a5fc1c4984bcb0d4e7a2fe56eb968e312b51d3e25ab58bbae0e0b5a3bac9316aa3236b71264bdd6bf1120955cac454e3a24cb33d4b89ecdc5288f58d1cfe4e5230a543a1283518eb262a55aaae0711))
(br 117
(br 127
(batch 6 6 8 0x4844f89cc8d4e2225955c3c4be7a29e87312a64196a24d5e4844886b650f249c45a9d9b1d55cdc13e8329dcf07)
(batch 7 7 11 0xc5102888b347e2f2d22e85aac28d4312d92d1e16bf11385b9c4393e28e2e2bc5783492d4f1312b4085165757899ec245164ac48afd02b3738b3a0c66acf2d0a32b8a396858a64a38aea3a0afc4c953578496a68151b9e17070a309ccad2347445ca54e4c51d4a566e7628e30a1c3d566b8ab5fc961703))
(br 115
(batch 7 6 11 0x11b12225257899132947d9589723a4766294a458a4a4911719dc2632095b0c2c528425234f5f8a50834257e915bc945c676123377f89513725a459b19558505069108340c4c2e33b84c6492c2d464ac29626244f2b32563e9663fd7c5288ecc4f2c50954a6570b29e516ca2468225ca39489dcc49ddc6121d49514691668ab106a77fc651703)
(br 90
(batch 6 7 6 0x832729514e29d2b131399e8c198c3c25449c749f55cdc53927103394988329c2faad2a2143c9773d0853487d17685838d53f19)
(batch 7 8 9 0x9927b312329f0c64bc0a5682b63a234f9355da9c4fd224fe161168553817a148593f56e46434f89aa9c2649ecc4f253aee1e8313e22c9516f3913193a6b0f9e93112b211124c4f36519a22c9124cf31d08928a7e6e20c36d349f894c2cdacd20433927478550872ecd22ece2af21a5632ab))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region11 : ClosedState 218 (0x2000000000000000000000000109100400000000000000000000000, 0x44440006000000000000000000000000000) :=
(br 136
(br 142
(batch 7 7 10 0x13592c2c8da345f9564c6a60fe91aaca0d4e1e2ee360295573d75c3c566572d84bbc2f89713ee36b85197c58b5c4b849c2d7eaf3294725d4a0e35351aa3090c2d7eaf2958a4b493a04599d6971d6bfa2c1c99862cf4a594baecc61e38c71c3e32ff)
(br 146
(batch 7 7 11 0x9890f558ab28d7f0b0ab14aeba085b5574713e27557239884f6a641bac13da9c3dd64c616ab10e274a375afe12ef1562c855aaf23758abaac274b5baca42c5573795859ad4bf6b8a9a9ca5aac262ab4ec2c53b5c558ab4a9412628cd753acd0b3bb8ab16f0ba089ebbdd613b4b1d6ab408851669d15d4eaacb2a587c0c0fe42ac5ae13f0b28c9189fa5acd6af7)
(br 150
(br 123
(batch 4 8 5 0x276fb2bc59b349184bad566d7)
(br 125
(batch 7 8 10 0x599069f44c4a8b0a74b220c531264944c242542353a59848419c421cc29512fa9a055f6d041d3f3b13b8393b9fd155e28a711659b1904faec51e46a324608daa994b2ab7594528a9f1374fced5e10e4e954b48534490f17657d147a9512a12e1b6d29d2c89d276af44b1612ef066cde8e1094b979a6aae564bc4add7475d92b095079a3de66f0921c26495adabd3f35)
(batch 6 7 9 0x4a912ab44c878979590f13f2b15f13ada7aeb12b227295988ca0c6bad57624c5f82ea7d295acec4a56b1775921232830cd51a35c707)))
(br 154
(batch 7 8 13 0x22612aab98a3626ebf84bbc46d4f1d7311761772741cac486bb134dd6a8cbfc5192e28c09f38a3c3ca4e36b35a8931470b5fbdc588935f808e67399194ba540f6cd3c9334ba3d56236a514a9325e975989fcdc998ab8cd1d0658c9bc6ca9a1613baea6369a3c26562568dbac166858d8952ce570924297a1c4c8974aabc20d0aa54f8a31d6b50e33b91e792364ae124250e4bc98a568fa548375d1d76fb)
(batch 7 8 10 0x103176ff2122564ad3eaf7fbec42c64274519f4a5818a31063e87d448594eabdf69707da255ebf04fbec43861accfe128d1375b84e89d919c6323fc38c6424e06b73a919232f707ba1633074f89f29c29e525587fa9cf22ac51a14e2b51fe2944984346ad606b709f318e243cc2aba2371a795ac667acd)))))
(br 115
(br 89
(batch 6 7 9 0x103093d1e6afb242565218e84652e1167956bdc9dade9491927256b163b078990742425d024a42065ac54ec65f6af11e8e8990892126d819138ea2d6e1328b11627607251164e89b9bc963bc758aa5)
(br 85
(batch 7 6 9 0x5284188f34a963b0b23a27f435391923c27f2b41c7616ff14a25632485199e84a92b3db348ba562772b4781a68622d6f4153a964b031fe09530c2d064f52d9582966b1b2171f8494525694cb423466a5434cc4f64cd5b2fe634bcd632fb)
(br 81
(batch 7 8 9 0x2be320fa6b96bdc8c8b3ab65a4648ccb5212963b072424649f495ee2945782b4ef1352c75e30b1298c9310e31951e7a2147b216a508152ce64b030cd2470342d062bc41d5f2d1352c89da3b36322ca2cb3f91cb4898a59bcd612fb)
(batch 6 7 11 0x48e12859aa7c5860e19b07aa927848478f2ad127a08c594a74858cf9aa5632af066a6419420cf59a8490b92a94bf5b8ad538a508ca3e6a9f2fc21695a0e4225c9f256838cabdf68b))))
(br 127
(br 142
(br 85
(batch 7 7 9 0x22c48c6b6ba24408712066aa726227d0650cf19a9394ad31ca90b26f09116106754f8a74bc8efe6109d0f247cd4aa52cf41073790a324dc669e269107390e33485547907292524de43553a93746429c53e428b91de4918a5ada48ef255a1ce66a8d)
(batch 7 6 11 0x4f8af41ce457bc421e48c264ff3752a0d2e0719ba0d5e1168d1532b88325ca5a1c3c41a6a4d4ae2352616719a0c1f8ce8b11657a1bc54eeb14e29c538a724eaf4ec6506182b712145a9d1ae309f3a85b87f53a648f6289ea264c53d5ba64a70369f425669479e55b1941844d16a709330ab444d6e226659086598a65e2bb))
(br 154
(br 140
(batch 6 6 9 0x2c45689741abc578cf7da4c4f841a2d4ee30a71a42bd2b0b418a77889319f477daec2b43ca9d1629a690711cd06cd4681a5e206746b367f232f8538a778c8d2e23582ab)
(batch 7 7 11 0x2948d15e1d68355c5c2ac40abcbb7da570b2ea99ada2adae1fc55b5e627d820d57230d791cc4a3951bfcde2e1235ab5c5d827c72bb9889fa1c9f95f27aabee162ed371772315e5dbee272122e11aa72ec538a7b288b1440a37945a3506ab918bb33b1b49c11683558955dc8df709))
(batch 7 7 10 0x719fc71909465f6af10f08d8790f9bc850975a9c848b2c85098788f1264fa1632bb20e12e30ad652226b7b287d12e38d7711d2a694a6322ac5ac0c0c2b52068346ca4236076509f5a8ab0975a9a65227c4f9a424cda790d229c41aacb28da6c647d921b2c267acd)))
(br 133
(br 142
(br 120
(batch 7 6 10 0xa3a8644c4ea628990c498ab4ed54ea08d55946ef9abac67a5613b3f8c850dd6819aabc418519f4fe194512748fa3c2ae5648d7589a0c4191647ce450e9a44eee14713a59395763f294092b07b579469915e51a3c5ba2cd2a5)
(batch 7 7 11 0x4d4576872502fa8e4628d194189312107125b1526af057418eb62a8d7f071412fc87c5cfe2246157824d5f395184fcc4578af5fa4c15f19998839ca8c39a4628d094197eab4e9334245b8a3b289d558eb4961f39099afc52c3d021d6a3047912659cabd5741a988d0b75d57f334e48fa670f94841e87415c4494bba0db45c56d55a0f4f2c69f8d7a0855c3d07bad5636ef))
(br 146
(br 119
(batch 7 6 9 0xbf41abc8d95e9f1195791941857a0d7e9315e2bd2a2d53ebb24610e9d5a89d5fa8c3d9090cb29218752bcb61ec810a68910fb3a0ce60fe9d0f61cd5e9513e296825055e891a891a24930875a95e95309434e48cc2546ab)
(batch 6 6 11 0x28d3abf26a2561e2757eab0d738d06465175184989358a74a35f94121e0ff1f4790f41cc50904a88752c3dc65fbac38cce28c33a757e4ac30c3d06cd55c0c35d265184fa4d6af7))
(batch 7 8 10 0x77d5c4ccc424e864cabc938ea3b8a324e811a506a5126898a517eeb052a56c31f0bb518854f94b317885599c52a1c57aec1954a15f2766d55f72106938e422bcc4cccaac6dde52c5a8cfb8d751b7b88133de3191f6465de2fc91d0c041a34e6c18cbbede3ac908a1cfe46fba988cbbe3709)))
(br 139
(br 129
(batch 6 6 10 0x11914a9bb5c2cdd68ca12c512916e755a93b3ad5650cb70b6dbd3116f5955b344e8ab14b37a7566eb87852cfe2fd26b32ddaf25)
(batch 7 8 12 0x50ca3a876d0d2a1dd40b4b066f35558ab029a8cc2aaddf4d474969598eb145194d48d2e4c44692a25c8d126efb588d12a46dccd7a6cdd573575c24918499ac24d5e928979aacc3c51a9488d9aa8e26f72322be8228c578a3468afa0bc6ea00df3bc2d35c7195a8af0d257acc25cf250509468e34fa8d8a075a8c17dd6599fd194b8b35fb163b07))
(batch 7 9 11 0x28c5d849abe32fb15a5b91a4d47d13a10660d14caaf8c8932747dc1de32d4948c890c4df614eeb13efb26e75a0e123acf11799ac265a92c8c237354688b11b459a44194eeb7888d14ab3089ab4af41aee0f1d))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region12 : ClosedState 218 (0x2000000000000000000000001009100400000000000000000000000, 0x44440106000000000000000000000000000) :=
(br 142
(br 127
(batch 7 7 11 0x695d8a5cbc93a5f4379a9c55a1627b0f26e19f374188b1a54f4b799e42384fd2d0629c171a5d454ef32ecca464a5cc66a3cc55ccc9acf42ac4c91ea215f27908939519a9567a8308c9442891a1d7514ccd4aa22cbb13257e42eb32a9cd72b04b9ad1613152a2d4e29c2bd6f0b4985a9b44c88b5397d7713)
(br 133
(batch 7 7 12 0xcf47c24d562ac35a0e57210a1939a388345c45c85395ccc5c64b49cdd44886947ae63e47c2fe1c8f832a96872d053662a5172b796d9ddea30af41a3e2ac24e965ad363246445d569d096cc5469915e9377afc2bd262bd3a08157a743b8eb57a4d6a0ee69106245c6b708375845a0d6e22c19507793f8570840f6ee488779950699122ad3ba8d4b13)
(batch 7 8 12 0x4dd235909177e141f6621f55eb50619c8b79ba3e50c8328aeb77a9414f37544e22ca8b5b82956e8b90850e6e71b38a53ac45adc52acdce234f313a2756a244a72dd4a14a8b9083bacca7b3845a9c5aacdcf132788d116991de3beea9119e5c88facc90a9cb99a9942acb9569d4f21d6ef45d7f0f)))
(br 150
(br 133
(br 82
(batch 7 8 11 0x10727441a2c21dc645adc948fb9091b4868e15a40a1cfe4eaac4987d126735687700e72339328a27d30875a26834095144c89db41569595d84d2af0be4788f29a771e91f07f239569529a771085d18412c554722da4cc27d5684c52a5b4f83e9441f4be32aa20ca43c4cb6990772d88996cca810651088996c4a0bb3111798a3c991e9a506a3)
(br 92
(batch 6 5 8 0x1fc3f88b67a7c46a7420d5e274ad519944c47e9a931614959f735138a3146ab2e89890789dd5062bc438fc3081268243b29755a95)
(br 117
(batch 6 6 10 0x4ca8c90d9451857d960e932528fcd4898e25793a3cc41a340727909d2343926ad51b1415e811062634818974264ba699891f9a96315b132262276d3ece424cfb61b889194b98bbc91c7df295)
(batch 7 8 10 0xe23fab4568bb15b4b8395350662c51234a5467d01e52a491414a88dbe55a411f271956da46456ca483a327ca544a494db60ec53e8950bbd6e522ab4bb88b8a572a7d9381069f90e870709312707b6b1626af))))
(br 131
(batch 7 6 11 0x3ec7da9490c8c2b6e39180834fd6e478593859c6cb289530c8d4af90adb392118b230a29293e9ad5a90a57135982571362d0490ca5d6e72262553e0d6eb5194d8c89f246650eb4fa8a2bcbba0895aedf295146a5778a32565da76af2469c8b6ab6b21643cab683130b3147a5a8c959cbad8b17)
(batch 7 7 11 0x8d62ac294ab41fc8d35840a5c25cfa48d16ad59b9c4b8979194622e0bf5d9da8c3b8938bacd4af31324c48fd4545098a7cab262a377dd52a0eb17655cacacc7dde9557849e72611668f875d05de9952be4798b0c8c62d644592151a9626fb)))
(br 154
(br 140
(batch 7 7 11 0x499234528b2308fa68fb67c2c59895aceda2cdce12159ced317982acce146854bbcdf64cca5e349994bc6e24b899f39085a6845a7d9f3b29b3185ae4428217023cd72a74683ed06af156a74e8710f28318a8d116854f8ab10a48a4cf30fb5589d3154f232f841b144989ccad16a7242ab4b93b276fb0b94e82aa2d4e8d0fb57c2d9eff)
(batch 7 8 10 0x28e7da2eff1ce14afb678fba58e3051edaebb4dd67a5fc3c8798d1d61d69b8915620d46a5aa8eb14a7fbec879ff2bb683be96a30ef75afe630b131ac89522de628e163ac29cab2cdd6e70959889525d72564256375575bcc518529a4ea10ab9aa8a7895bed9e630b8f8a523e4ed72f30bb14acf87bfc234955593e24f555784fc3d275c825516ab24ef310a4a97228cc6995335552c2df721))
(batch 6 8 7 0x8753bac7d92b8d8bb89bfc08d53bae1e227650a746ca5ff2121e1f643e269179842a9c4bbec7da4c488469e424cdf2f56aedff19))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region13 : ClosedState 218 (0x2000000000000000000000010009100400000000000000000000000, 0x44441106000000000000000000000000000) :=
(br 142
(br 95
(batch 7 7 11 0xef23f538790922f2922222e7594bbc4a613258daac8385bcb45ae8b278b81bd3b071570f918889c493c1c48a0e2749184c9636b309da2495c8ce629cb30f24f4e214f5546aac55c7c51a87076692b13a47d5675067558a2d64e20849e48aab5bc95220496767149acca1addaf03246048a36aa7555895bbc8f9df258489ea75294948f9ce6f24aab81877a37230efafaae22eb)
(br 60
(br 90
(batch 6 6 8 0xa70d2ab41c9bb8c22498a2293778ab15629d1f88d551aeb1de1d624d631112646e22b7aa91b1d63addf1192abc1d6aacd)
(batch 7 8 10 0x206b70b15c6232d1fe11eb188aac0f6cd448ab1ed1e0be5b98c2cdd62addeb1156544c6ad4b8ef0b76ba2c246d7b88ef98aed330f13721f913f933444445df2326e8f91fa891a1ae56ac5df0faa9d408922d66123cc4ade709888ac933aec4509918818a1aad224ed6459533ace45cf25))
(br 81
(batch 7 6 11 0x47c4e852cde3ef3079a0e4ee31564b54a31625cf655c8dd6ef12779850ddeeb8f822259aea764b092b25a9091450fab5b1bac58dd65e63e07d75ad6632d7788304ea0d4b2d093988b69be6e4c44ecdd4ab5718294b14ead64b1715513ab5a19c61fc5bc8e3f0314a13b25d0dce26ea5718e716a81a764707)
(br 88
(batch 7 7 9 0x11f39d0d2d126ef1161253f9953a43d5111f250fe25d164446bc3d1f553aaac13755bbe1e15a2b44eab9485dcb4a8bfc2adde546870f0eb4b87f23d571132853c8c1fd4eaba2a342acca1ec25c57aacbe8f3a83ae6e933e87d14eeb15553b351ab5)
(batch 7 8 11 0x16e8d49475a4ae71fe9e8a7aa8ff4b52e29d1f13b2573859a5c186229f16646e22af5acbc4b8ab5b80c6895aacc4e9220e33740d1e1cc87a067f53aae3e13e48e4eb38394557d2d0cb3725a2d56f314f446c41badfe4a43d8b5469cea781d565642441adc2369f87baddecd)))))
(br 146
(br 85
(br 133
(batch 7 6 11 0x41a1c8fabc3488343a949392704896673755182960649d061d1178d8168eb179cdb69741153167a9d5e862d4a507158a5676194c8a1c4aa8e722cea312a3493b0d31752d2e8245c4ed2aa0d9ca1a3e5764f4b98cb46b8d7ae84488755444cc444d048a915b89d24448a2526bf041d0e121075d2ba98c25ae12243b5c60d0eb12f65bd2e3e1396bd2eaf23)
(br 132
(batch 6 7 9 0x46c1e8671d4f24dd1b498a3528a9a3f1b09b9ce9af3939fc11293089246833ca448a28d4ab71271d6339689dc6c9591ba6bce6eef)
(br 136
(batch 5 8 7 0x12a9ec5c35e473f1e6918d75667b2d11215e832254ab725a7194b75835e6ef399a3f27)
(batch 7 7 13 0xfeeb46c489599196909d2bd635905cf2b2daccf64e46d3b1699688dafd2228d4a2829110ea59ec9cfe4b448b5c14d4b43a241cd4a1d43ae76870d7ac95d26951e63ce5a2be368f0bf8d82bd46919cca47595e21ca588928bac479750ecc65b1f141938899c959273670f227759b4b5e5b3d77856a943ca4c52a24368d7283272288752a456f17))))
(br 90
(batch 7 7 11 0x83bbcb311ea310e1a54610aa32243b31034d668ab08c0cee0e8582c983450a2e0569a0e743a2cc612970742f13271c64456e23ca309342dc6ef9d8a2e0438f02410a32ce9641e6f8911722f2bb090b1c745c0a5ace8764eaf0b3166891e53a0e695106af030a7d2a2548541a8ca3879106894ec45de1473115ee346c4a906224af25a2206941a8d4a4712a14b29418e616eb)
(batch 7 6 11 0x1172d24190351c247114615e2f388519471ccc6f384c9c46c5991b11641c8de67384adc1fd2608375a9d1242c8b29c75a8c3894675abd2a3ac7115e759e475073abd6639dd72b0e20398493196c2d6224d66d74e83aabd1b0fe8f15ea28a31468f05d5189359a74398a33783dabc9d848bc5baaa28c064ba9da5d36d23d2162cd3a28c4194659a748a42c8593aa34a9e522bf)))
(br 150
(br 74
(br 133
(br 152
(batch 6 6 8 0xbf17f6f24f4b11224cf22c4a3a9a74baaa248e9652c51a9444526d7b7888d9ea65043914d889859aab19a52e3e2ee0f1b)
(batch 7 6 9 0x48c75c7c919098fdbc2c65628f278fb8c9d94717f418ba3641c596122eca577c3e8635c55c5d111562aeab88b8e576d2468d8a3ac5c641c848ab52855a95df0f21323a187b15e7789c5d13942556a58fe14888ab5287b12f88b8c87cec4bcb8d1d3b88db5ae46d4b091d46c71f75891c7c8f91f6bd4c83c6d9b55))
(br 132
(batch 7 5 9 0x14d17e5dc3c9591f516868d10f5d8a6bee6f27156146972b249e9a49c25caf3788aade62bc9894387aac2ae2f4529a2ae8b377594d25f1f0abac8baaaea62ee8f0f0a62289f2bc5dd1c15e939bdbc7a4aca3b0b37b8c45f6ef)
(br 135
(batch 6 6 8 0x6122c24efb27293c7d56cd0b15d8959cc2345dbbea6fb0ef1b8b8cacbbc7ea72355b5ca19621fcbf9b87da7e3650c56dded7276fb47d56eb)
(br 136
(batch 6 6 9 0x22b5d3717e0ab79d55ae1e6ab2d59b2b1c7070e383871caef24ac95d6e63270bb98891bae7a21c5a2ac5da4e21c3898c30b068aaf1064c556eba58612ac4987b55b5de6ef)
(br 139
(br 119
(batch 7 6 11 0x33451c8eca837d16f32b030d36f246f0b3728a514a2d6efb3d1560c2c1a2855dd63e5366e4ec34ab6da2ad459ed642ed5e35c1a68b79958e32ae7a3363f412565a67a51ca9cf4536c71fc2ce4146b53093227cbb25cbf0bb294a6ab39855bcc55c6eef31)
(batch 6 6 10 0x47c4f976c123e2ee56719cc35eb21141a88aacbae7a1af5b8382fcdf75958d72466bcf4176eba2cac334a6baf0b1fa8a34758ab71879d145ceb3310e3a2de65727))
(batch 5 7 6 0x33c1df710af7be15c7230af4984f926b5719771b))))))
(br 82
(br 119
(batch 7 7 12 0x106222a332a6443e822ad099ea240fa8ba5d4621d561461b4654b957111570f3182530b41abc9789b9f62e4a4b585a8c4f62e1a546ab23844aac28de671c5c79c3c6b8cd958a32d6630b5bdb49895621c55a74da1fc47a0cd228c51a0d32552623682ad2e8715e10d467d1ae9e9a55a15936a1d8239)
(br 65
(batch 6 7 9 0xfb2dc7d156650b736cf4990b73284fa74ba8905d448d23ccfb0ceab0fe42d6e891a4cacd2623e84fc5cd2216690ca9d7d8859547d09da5a648590b3f9a60ea3)
(batch 7 7 10 0x1f60fe71c5c7dc45e624d1756a8c3cc79accfe4444c9fc8ba256ecd13a1a546499124ac37a256e20ea314627d66b508b9a546973f8a4448fe878891c67f1321fd1e28d0e55938349121a55aab8584c9fd0f20e23e23279b8991670f1e638c4b8973e8ab448de2eb7034a3c8955c2eda5f)))
(br 90
(br 87
(batch 6 6 8 0xe391bbc448553e84add6efb6c5c0834f9f70a0519ccc2256eb3cbbeab11049a7e766686164eaac1c66cad070b)
(batch 7 8 10 0x77cac77877d8e3f8503e92341a8ddf3113a4ac55b051a2fddf0f127958a327428c931b5f61e428c9320876635b77c444e923139b1c7c13e7d156870e8792744ea1cab3177c2c2cc9224e5511155a4c888ba9f3c8972ac5593e42eaa2ae72354451a46c8dc2c5470b1712e20c975988f0925951ce423e0e95c44facd))
(batch 7 8 11 0x992627d8a32e22ccf420ce29d77c447787d91895a662e0fb565064c9c44c9f622af07d0fbaca3623090ab77858966990a3c7cfe77a5e1e28e98bbc518a391c7e162b422d568d1665b90f5da642656e24c4cadd667d09756824e16ab44887cdd33316b88d237710fe1252e24ca385a0f3966931262ef12f2b0ef3ce631122e41e22cd0c177a4611aa31def388c268a65))))
(batch 7 7 10 0x3bc9d91c1ca0a0e2fca377c5c1cd56556064c4ba83ad06db2b8b859c6c518a3aac8e0f291562ae6e3ed2783c445b9232ae1e16e8521e510ef1df33bad062e166eb51436875aac521df752cd0b0f04c91b2b878ab50d318fc0e520698fdd4a508fa530fba893da4428584821caba2c8c539634e52b2b0f38f8a595ade233d))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region14 : ClosedState 218 (0x2000000000000000000001000009100400000000000000000000000, 0x44451106000000000000000000000000000) :=
(br 115
(br 146
(br 121
(batch 7 7 11 0x1315ca8ca8841ae6ba1849d8aba19cc2250ab910a9c878a3aae868f0478a5194893b232630a33dd2242add72b32424ec39957433f893acc245673b09ba06bb235bd643f844d44b3d649be44f220454546b915197a46331d22644caea8ea7c648e2fb310e655d0cfe226a30834e8e6a704f90b3748848cbca3cdd7d5caccc735)
(batch 7 7 9 0x28623e8f0b0466bb4791acc4292242ca1a7a2af22792ba2cea24fc9fd453db7951a2c663b032462ce1ea38a328f2923f1d22643e633523a3a8bf1122a73587a9cb7433f8408fe0d2954748ebf0a38ec7e16eb))
(br 154
(br 125
(batch 7 7 9 0xa1a8d064653e2324668683a39214a41d6ab8da2663ba974ba9375191b678b31843ad46574884fc6c59c9c5196719a3820e429f17d5c99eb312351e8a2966ea379a144bc8e193a191d0649c52a2c975590b10e51cc697246eb518b5abc9767848a32550854898d66ad)
(batch 7 6 11 0x46c59bdc0f2975683da9c91acd0a4dc832de41acd2219e8f2863de468da9ce6f30a511b29328489dd661061e4a1a354e59c3dd620c4694b319372951629eb926248d1aeb41a9c4eebea5a1653e3209135a044c632b9a28f74c66ea302468b4f8c8f731820d46851469123acde713))
(batch 7 8 14 0x12905bbce27650519f5e60ad46db6520ada1a36e220422d3e4654608351cfc558ab458651aad2a83dc8b49ec22ce93d84ab3b0f35bc8c93d640892e6630b7d8f389d954a24635c4c9391907951dad5a10743919695d616fb2465851385bac49df65853f51bcc93d6444ec23ed83654acb425c519519ea368a2fc9d8566f34575a8cb6a360e01f6764f5e6a356d16331d)))
(br 125
(br 150
(br 136
(br 98
(batch 6 8 9 0x294fa076a34aa7e6e7315e10eaf10610e3132a8cfa0faa346843849a0c871299451a353a5915e15f3739852acc41abd3a89)
(batch 7 6 13 0x51c4fe638525615b9fe14aaa51e64bc97bacaa4ec5d9562d37157d4c13b30d3451ddd3e89a5f4510f98dd52a2ac438a6dc52a1953a471465552bbc4dc31da50256c9bdc52a43c4dd568d137a5937a3dc4256ea073a998e6f69b684beb74f14b4f8efad87304a9e53e83a3cdef335))
(br 121
(batch 6 7 9 0x51c28e8a810a34aa3c9a9455d86b4d44486b4ba55564840d69f4aced467304baad2acd126275661169512785b355606e832264de4ec551a945ae4e486fa2469d3d9214589d1279ba5556d7)
(batch 7 8 11 0x2a7132eb6d29b232d25a6ea4c45793ac1b288fa04988838c9ec54d06c1a696927eb1d842bccf6512757853662a195d468328621e83b2839a42ada6aad4a1077114a2275d09329687612cca58a2e34b29b1928691d4c5c696a1ca66b0b)))
(br 154
(br 136
(br 70
(batch 6 8 8 0x97a7d8aa6a5c27c83a3a26eb059ba8c50eb8d95d97967033d0ee27aebae95329747958177539ebae4379)
(batch 7 7 11 0x53c4bd3b0b14648572f313f1ed262bc4c6bab14bb5c574ca14620d3e2109d2589f8da5e594292f4094446cd710ac5b6824ea729c285febb4728e237473990b52c40a9619637471edb6562fc0e69d31842d1eea6525e1cc39a74ea29494832db5de472ea0cb6da398d0a591621950a51c97a5ccd4a986636915d95b0a2374d12b46dd6ef9e828cca874dc1cd4ba3cac39c6ed279))
(br 121
(batch 7 6 10 0x52c4c89a5e44c89a0ece9751c989599e87b27eab6b87b1af2fa3c6c15a794b97612e9512e8d5584baac4292f4bb5d3eff179899fe25f3122646573674b84b89d289ac214a2215065d23691aadaf7d246558cfc48a39797924c8d9695af133d1938da435b4f98519e8d08d83cab5069fc4cf48dd1f0223ccf15b518c5c4a7e7737)
(br 127
(batch 7 6 9 0x24620e329723242c8e232baa4c4f55a486ea8362abc21e98a1dd6bb10b5288ccf55a48c52a563620c4bb5c2b7894acf44a97f568956bc869a23448616a524297baaac4648c9e48ccf45fd5b21a68ad1770b047aec9356a36eacf)
(batch 7 8 8 0x43c59e269b97546ed2650b14e848aec48a4d5a05556d667a8d13797826e9faf98c27e6e8ca369b232ce1944fa0dae4fd75559130a555c84b19439fc8ea60b8d3efa6527e2759f6d0695d56932cc6530b))))
(batch 6 7 7 0x27d29069468ad23673acbcc8fa5e28c4ea245189f4e8bb28cfb3f46c4408d9fd355615446aac93893d351aa379a22cd)))
(br 121
(br 85
(br 146
(batch 7 8 13 0x9f24481a8c28c489e69a5be3ab726a052945674b9e935242b38d888da6562ba1e6de58d36067f2baa189fd0d61b28449163b2313711eb108147922793f88b5b814e89a3ace4214b5983ca9e864766e7f9a8246973177c3c0d24e884ce56d2b2c523ac8b142e222cb2728f0ba6cb49a8a3cf636244368b7d3e9647918a72969114e4891d6719)
(batch 7 6 10 0x45e172d26f3504aa5d3e27a9712e4689798a561e11746e7b378e88925c41a7a27a41c3d2a7313151a965aef066d6ca3911adde43ca3b3d9a91d0b2c76f28d9184590bb2a5429711adcdc4748339d165b2b1171de953994d4ac4dd462b563458e840ae4468754888d2ca555c9e44ba544b860e24c4d94878a7e2697792acf40d2a74a89756c866b19))
(br 75
(batch 7 8 12 0xb312b6094322695de65e3fc33e569f418a715197c4d1a287233be1e2276f4ac1734b01d42cf55b4fa0c44d723dc6b0d69f6bcbc2e6e20b491c8283c483ab5cb313a42a9d83658ccd42af51958a2aa2651370f335b7897bbeca758cc748b86ba7cb314b614e84fa5451897a26f73289f4acd66e44c56c65311023eacc27e7d8983dd031322e44eb6ef24a8c3eade8b2d)
(br 70
(batch 7 8 9 0x2dd069f16545937116ad9aa9c2ca9f96d844e845e74c19a84ecb6c31325a608b7065246a185756bae6aa789c3c45ca69f68a13e0e6db4d055518ad58d163a62812d8a8533a28c5ca9e9a7b13e1229356b3c56835d06514fb066b19)
(br 65
(br 135
(batch 6 6 10 0x1250698e8b93354a12545cdd3eb7088a254a244a59729d1729f3c85ca7c7b668091ae8e55a4e9e6324b43dcd626b31721fc9e22e3213b35898850ae1a6968b09d9a8c592bacf2a7)
(batch 7 7 9 0x4ad0b45cb43c82455b4551c7412a734f89d14e339559e45c4fcac6b9ad662143cc745ca8c3c85142a7c349238eacd160d74eacc2759e6ba7ceb3513e2cc072794f9053a146b3204315669d4889bb3ce627b4d2cb5125685e2427e7b272964ae3b3721642e9a2176fb2d1d7325))
(batch 6 7 9 0x26a67a9c4893542acc62a5e2765a13ab308b5ca9e6b1313e26aa73dbbc27c735d8c504091c5b8b516b90f650d721d6c53b8429ec4673538910479ed72a70b98ea7c1fd225ca756725)))))
(br 117
(br 133
(batch 7 6 12 0x15b13a6509d5f94755da48d8a1c3e62ef17f1317e8fc7447dae28c87161a3aac4ea8652d4397a8f235f894cc49784f89f13eb9b3a0e962aea7350f347153a895d54eca13e2ad53aeda66b4387c9427d762ed1f13f0f468af0aea31022c50e9d5f94714743851a554b98bbc043dd48ea377c7c2a73147d2a2226592b5d572d)
(br 127
(batch 5 6 9 0x9795146cd45954e2ec10646d9d3e0839ea34aea79ac3d07)
(br 136
(batch 6 7 11 0x5fd6d13a2cb444e5a14754c2cd3a63b3c9407953a7ea65b6532b87cd49288713d98aac52a5241c17730a553e3909f4aa768dada5e5a27cab1479282ae5a87039aba5a799e9cc28eabb1a0e1eef)
(batch 7 6 12 0x4d52e53c3c47e1f1d22644ef22c22ae6b95a3f7946c8c1459ebbc46e7b0f8e812a9d2bdaeef11b230a5a0dde5e52909f59cf6570f9a84aab44ae7a830950e615d5e9d4f5311131f77aac8989307d32a8c37acd8a24c49aac5294b4f53e2c75b47d5aa377a5c8f91fb0809356bbca61de7335a8d2e47d562eb3d27b2b87a365b17))))
(br 119
(batch 7 7 11 0x27b599b8a59aaac3061e474c1558ab3063689aec40d46183530959e8f31b5d811295a9cb49b8a9c3c60cde6b1b23b0355c4413ec18784acb448c65461131d26209da6a34f7194994d179183430c150eeb318782369b83306333528e50c2766ac112258844a0e97318793b306332515ba3841a054a28c41abc174af41a1d7e21c5d94aa316e51e4a83a5cb5570b)
(batch 6 7 8 0x11314e16f0b4988bd15471922e819230b795896ade464d6331759a5c49a060b39aa462e13a2bdae9328e16bf))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region15 : ClosedState 218 (0x2000000000000000000000020009100400000000000000000000000, 0x45451106000000000000000000000000000) :=
(br 154
(br 117
(br 119
(batch 5 7 7 0xa31465da4c8fa36ab1462bcbb498811e48355ad449896c3d1b559cc8d88dcbeb64ac95cb68e9f)
(br 49
(batch 7 7 12 0x46d2b13b4ad1b9ec3c999559ecbc9d93ba6a8b1f25e4ee5212f96a7c32b0f96d9e8e46ca3cbe624cc4f97ed713e1794aa7f4e2ce360834aa7e67479588d964429e44a8b246c41864aa8d9edb497a3e13f536b91f0506eb6d95cb45593f1b2f21ae9fb6cce8eb916b13)
(batch 7 10 11 0x1474fc6d1315627cee242ff25a51d1d061909555ac289d14518bca7a9555b3425c59e8e4bd55564fae42ce1e21e1565f3d4f85dc84a2b3c71cbc4bc97d553e1cc55db61f6743855106b90a33dafc97a5aa282ad2f96d56da8727aa28598b34fcac0e6b31669f20d56da3342fd169d27d7267a392f0b94fd1c2bea7131324beb64bd1ba3d55ae71)))
(br 123
(batch 5 7 7 0x24d66cd25a4b431a979bd155e9f16212f3da2c42d7e4aa4d5e242932db1908f52cdd3ed7)
(br 150
(br 82
(batch 6 7 8 0x1467b21620a0c898e629eb944d06590156f283328672aa870a3329dcc2950a377849924e61ae35cee39994ba990ca4eca3a6ecd3985586151bbe9e81)
(batch 7 7 10 0x42c4ac6e32aad1cbc8c599d3c57815556b5669330f2274794aa7d733f0b89550b5784399441a541e52a9f5cb3c9789f3166e1069d5c99ab31e635e5e584c51268d9b80ae794ab34249752834f32ae68e09fb0d3c5869f4d2768ca273f145b49454beda51e568998c15f85a2b166633d0f0ab46b5e5297))
(br 135
(batch 7 7 11 0x47c23295398956bcf48c89759b34335668c87b28f2f9882ad2ecdc2944978b30b3b68d7aada6a62949f23298aac4c59ab3a38b312baecc69e0a3dd662ab1315c93157d9ab3cd91f0d799859d1cc0d4ec73d11f2eb1b55b370a671562ad66bf)
(br 141
(batch 6 6 8 0x464b0a322cec6cd19eff2c67f95c51d5651c57a4c8997263315660815a9726367cdc898e3978b4a5563a389f08b31aad4ad7)
(batch 7 7 11 0x2574705cc653e2e68f3f0b9a3857c6493226a3aed0ecf2824ac4ad0611f39a7546656294112f49a7435ece6731a9457a2627d06518671569d23e9e92fa5dd479d148f92ba5d3494a3e47e8219ca307766a4e333f46823f674ad8c8ca3e3fd2f47eea7917e24c529d59e9d31a5c4193f42c12aa557a7dfe5d89f2cca313b8f899aad1a97051a367f3779889cfc31a5c4188b4a8772e53e2549957a95af21))))))
(br 150
(br 119
(batch 7 7 12 0xa52bcbb17642d3751a7c24c5caac53e46a34f8970b53cabc5caadae23d7642cbba585c24dae2546ba4d76a5844d0b4993d55b5c5aaeec22d0fa1569d0c8a315687ae441abca3d14ca21c32a7428cfa156654edb4438399953a1467d0873288340a745795657b691c1063199441a053a55528a527c2474544d5e8313ebb10e89a8d8a59085a26a352849cdc9b93d5aaadaef3)
(br 133
(batch 7 9 11 0x51d2b20ea32bc9595527cc1156a5a384fcaca9a9b3309f8cd1ec6d715da69476b8add1c334b9a3d36325cc28c0e573674fa1c3cd165ab5eaa2c438dae2e5469f0b951cfd2b83cec4eca9d1e9651cd728e5ccfc38e576dba828d3ab90b9baa54723342e747bacac2e6aa28f55586eb3f2acc4a0a5e3ce7f13)
(batch 7 8 11 0x16627f3d41a7c27c9557897abd4ad715e21e4679c4c265664384399420d26710c29525e81578972bdae1025515e51964208832c867458872cd2f57921519942b92a979460fa594fa5d4b6d21e8994f2d34516966c3e8e16ab1296a7871abcb983a7e7651cb4d3c9dd565e4bca392faaa549993a94ad6ba2b6a2cecaed1c28ab94f8931729f9dc1d132aa89cbe7e38c6b9315cd1e5719)))
(batch 7 7 10 0x28c255aeaf0a23fcfa24cb30a29f448a53fcc24cca315eb32ca5c5184fd8e1e48c4f86d4ec6666224919ae54c57d7dff5590a0c12ed74f87d51a344dd569193728de648ca79573313a1233da756613a59559d63213f3d937908872c646ab1e6a32462adae12e46d56b587c667acd)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region16 : ClosedState 218 (0x2000000000000000000000000009100400000000000000000000000, 0x45471106000000000000000000000000000) :=
(br 121
(br 150
(br 107
(batch 7 6 10 0x2645a831cad2eb30669cd194692b4b83da3c4783dcad2b1b5aa7c4863a2dc5bc9415d2aefac8ef1de039de7265f9bcad2e11a954f54712b1b28f0b45823d6a79097959068d0a799ce62bb312eb2b262928f4f24fd0b38a559aab)
(batch 7 7 10 0x12aa3051ade468d0f7204ca970b0d151b3289311ab726e9740ad40beb39585aa8c8d9f416aa32ccadd153a5f89bac4c8834b8e30b75a8814bc4d4602c99495a56628307b7189724e5f95a3d560dd6d0494cb47559475ac9d3559b34598449153e0a347a04479556a25683146ef11351cd52e4dd2b102ef147988cd95c2d56a5))
(br 142
(br 90
(batch 7 8 11 0x4dd191459bc94495d68c9714e4eb918cd27e23ddf599bc7d0b1398997526e91ce466c3e3e46c9aa1f1faa889b5c7fa267d8c81aeeba0dd452ece4cd45ac90faee249ba6611ed712624c6ba3d566d3c8a54ee064b6f26e898890ae41cacacc4c6b8d73e895aad077b2ea0aeab95a275f5b8275064795413e8308a366a06b0895bc6d56d70a330a95de35c609f6333d)
(br 85
(br 140
(batch 5 7 7 0x40a9cd711a2c4f25190f0a3b791a11e7558d8d16b9)
(br 160
(batch 6 7 9 0x48d3353c7c2c51a2427945b5c95a3e3bede12b2054eb724695a35161e48b51ae48f810283afde4269d66a0935b9964acd)
(batch 7 7 10 0x23f45066dc54dc28c19aa348f8d78d8e390d54a588d29a46eaa75c08e3909e4237557786699466a056e2345295546ade9a27c5be6e3be7e4de424968b55ac89c96e46cf46b93171ccc1df3d24337aadbebf2326e26b4f9e8a5aa8a577898ab2b114f9ab363e0f3892635f0b93cd664b0f)))
(batch 7 7 11 0x4ac47e8b7b272ef13a47cbcc84ca5744dd71b1c7cafcf4539d755a28899f58a8d23e1f4ea9aa060aec7d4e51ae66625c7505cc4d4e51a040ea7112e1954e5998d729d418b705cc7e727b058a9c4f9d5721729f28cfb230834fb051b1916646562166cd4189f1de4cadc75a9d1a2cc449729f0b959a749b8b7a5c9d5c9d66513a2753e234aa9d6a72a92132cd45c8894f8eb23eb34ec94f30f)))
(br 146
(br 90
(batch 6 7 10 0x1c4a29cc2ad2a3ac82d716223cf74087f1c455893aad2a49d1e2de8a811e847a7c166ab49a0442d569510b3423e161944fa9cc242d12a5)
(batch 7 7 11 0x27566cd0894f84d6aa715389f5bae4514a7d2cc0ccc99c9d720b924ecd4eacc4584089d3dae4f2a72162e6ea10a794585d33c5ca9d3a9f87a0c56d4e2cc2ce827f0fea72f885a55ae0b323c47a2d021611b9fc3fa0d3a6514750616956685b9e40f29f4aa8c204a3328794a83da54422c487a3c33a54ea8b5c89a9fc26355a3c2d4aab))
(br 154
(br 135
(batch 6 6 8 0xa52acb323660cf409d93aad9b31236558ab52bbc4a9310b342cf44b99e955cc644a8992554a234b31669d2424aa5d7211ee32cd9b1f)
(batch 7 7 10 0x971274192725460a37369f0fe6694f47c8fc2d020aacd1e48f897778859ecaab94a89ebbc60cac75a9e19b85a2c7d1b41052853a7d06ff9587fde6260a790a5c6ba4e46e569f9b842a9c328ea4908fa9e262adae1462aa559a8111f13eb3669e682b515625d3e08d27e36851ee816b825c92950899453a8314e67ccc55c6d7319))
(batch 6 6 9 0x4641ae9f28cfa8d08d9b825d674111b8914655c9e3e03ea8d1ab716620d6e2cc41adec2b58992b1c6a32463fe56ab2468f91fc492b4f8b5a0ade7acd)))))
(br 123
(batch 6 7 10 0x14e2dc42b5d3ee328c18a8b38d4e35c35e0ee34f947191174b427c89add9a4b58b235991981a5c5789746d6611e3fc2ca3872af126b36bafc2bd3e818a5519231271b15b8da7c4fb5d66b5)
(br 119
(br 129
(batch 7 8 11 0x14aa324c27691a9c8397c91853855a74b34b87a1dd62dc28d1eb51062253b4786d274a32caad4a0b575a9daf250972622e67ea3259ae2ac25d6f1325691a16bf12e51d4e5fddc8646452855afc39a9dd69d21e4f68a48d8b8d13a274975392f46475a5f2351ddcb214655ae4519f52512655ad5631d)
(br 131
(batch 7 8 9 0x10f085a0c35a7e9642d7e4c61eeb17225c51ad55e938bb87898afc53c3dd71d0932e53a2fce310b419294b97eeb578b1c2c2aabf859644661627ea5c2cf6830a3c5dd61c4b548e169f5183ba8c5abac4aabd772d)
(batch 7 8 11 0xab2268fad44648f60835d0319b6895a32ab5cce51b23e4ad29418b171c3c5584aaadae4c420d574b0ab4eafdd72524655931a995d123468b75ac4e7217f4f8d8e30abaeafe1f1d15e2776904eec252e82abb6a964a52c57ae4d70bf3dc763223a56e8ea323a2fe7628c5f9668f671534193bb38eba3d2e6256c584b95bcfc2d56f670b75ad5e272d)))
(br 117
(batch 7 7 11 0x1554fc744ac6ba0d3e27cbf4ac71d9e7625256d47c2ad62f2d1252cf2d43899ad53f270a393851a7427e772bd3b4b8ea5a2669d28c4a6aa2c4996bcb42a6a32bc757f0b0ab256bf9e841926a32ae3a35c2aeae52e1f2585c0c17c9e9273191d0613149c760e26b470bb157639acf454c5d85513d2aa34107639e95d4f559acae1eff)
(batch 6 8 8 0x2571d2433523a608c111d4de0e839c91d93c642ed8a4ac4f92b55a9453956c19a82ae6ec11333ccc63b0f)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region17 : ClosedState 218 (0x2000000000000000000000004009180000000400000000000000000, 0x4000006000400000000000000000000000) :=
(br 88
(br 144
(br 142
(batch 5 5 7 0xaba1c3c4d92e25c6a43c735a94340c5d8cb5ac3eea711360bb87a6c9e1cc4d9e4ee99)
(batch 7 7 10 0x2069bca441d5f3fdf62860abb25e424fb948295447f9c60af31e68487d972f318928bfc4248c2ae870f9a82f95c2ca942c97528e24819135dd86533d129ac851136790ab33955332d1237d87fd447fe3491d0e26246874b4508a151ca60e564ab1f69abfe1e4f4eb4bc9b94589839a66bf230fb2b9238189989ca5e77d))
(br 148
(batch 7 7 11 0x2470712e4dc4c2d49799c5c83889c15759e903083dd597552074dcc9135552d416a31d15641ee225c83a2efe41ca1c4c40eea226cb74c163a6711f81923849092132b8988e9c48582bcc509364cc2650f230b87726c0a226fb0a33ec8ce21c483861329f448cfa45a649b6588b9fe7daad72bb)
(br 132
(batch 7 6 11 0xab136bcc14a6953537124fc9bab34daf89bc5c45cfdfb232d27c87cc3c1e72f89a4f5f1590f1f61ce1ef912b5bbccaf3d21e44e0a0d6b91de4609e29eab230a895c3c9ba572312b8784bccf652276f91d7caf35077a6828bf68a28b35898a6c8d720a4136fd189053f47a5109b3991e611357e9e6d220f171462ecee2ee2723ac84d8fb1314d91ae6e32d)
(br 124
(batch 7 7 10 0x40c9ea5b050cb0954789939aee5b17156157a8c7c54cc72b9a87f16945d0c288453c89dc680fb3d0c9544e8a6e29996c3c9e90f31d6e1567913a818a78797414399dd61e71ac865c144ea5a29e1e5d12e276ea829c6a31d)
(batch 7 6 11 0x45c15351e1e6710f33c5e5a22723113978779bc3c65853c3d56671137585d14e67288fd38826e1eab278f63b5922e45c8990f14a1b08fbcd6a3999cf60a0b2156cb74c14878a31fa8f5d847972bb83c5e5a43c378fd278f41770f1a87d1885f11c525d1fe2accb8790319705a6859e2683c3dfa5907fa3cb218e598285b14efd878e44ccbe40c651434d46a4d6aafd23e47d3312e75d0e761e829c63b51)))))
(br 90
(br 142
(br 156
(batch 5 5 7 0x83d0c2dc4c81883d0e4229c9d8997457d23818a7899ac2eccb8392948e06a3)
(br 56
(batch 7 6 10 0x13d554b70d63c839ca53b4313326791556ce0ce3d44d4405d21d0e4213c5d839ac9e444e7e1d755156bb1a90ea21e321095b2dfe52d2189d469e25cbb2ac8791e7d0ba28759be94b04bd2e5751c890f297291ff519e9a4637513f90927199878899a67f219e897c0c2ad7321143b19059fbc6b23fc759fe3fd72351d67fbc497c3ea39d)
(br 46
(br 166
(batch 6 6 8 0x564f114e1f49e36ca44994e3cc7d278f34fd445389f0a3948c4fa610ab0fea39488314628d967f20a4f9055599ea2590ab1fef33aea279)
(batch 7 7 9 0x510a790cf43c8793ed647c84f8627d3489ebac55efacb2cd442978918889d2f2220650c634b065e4e1f219e8f11f2790be3b877539a4398c23e4f21d10f789f6b213f330bb99d2cafc3c4994e278eb3cd3e690d643dd6276260ee41c867f1264e89997d566765966a375))
(batch 6 6 8 0x7c9b427d460fe6310729a7cd66909688fccdd6520ff41686cba89642acd21e6691feb9a89e432c199a6a240c13c59a8c154621))))
(br 148
(batch 7 6 10 0x40e7b051037b90751c5c29eda4b5435c8659653b130a37984993a539de0e081499965d9dd2b89d3c518518fb55a0e0a3ee0640e2e12eb9083499469d899fc0d317a6881aac45d2e55d34b24847bc5c15717a6cac4860f554191f11f050a74194713798ff414418834142bc1eae226833da8d7631)
(batch 7 7 10 0x96c8495841b2e4243e5b1711783d3440414707a882ed474d2ec5c21c2ea56730f96be4348f3388a9a5e69a89334deb22671754c21f8999aac99a3e8f02ad1f1744e4f0123e4fe46f19e9172022ecee54d17478f32ad1722f51a68d43e6b21e71f27c2ae3f51a69765b05)))
(br 92
(br 142
(batch 7 6 11 0x87aec20638d6687390ffa8951af89bacc4c0ff0f658559fc0cb1ec3d3e206659fd5743908a713a53c3e265d0598989f23ea72b2b2a73219180aa42ff789ac9089b0a72ec7c136ff95bc45dcb6a2554a22ec22cbeab10f89a6eb279)
(batch 7 6 13 0x694b44850b1722e45e5a117234f6134d272145815a44ece4b7cb450edf218787dd6c898ebaadbe1248420d4eaac244da4284bec47ea290891e247dcbe130f79890c8c26ca8a16021559cc8dfb0f7f889a5f2d48427e460aa670a27f245568317647d2b3ac41c8d56f18bcd44252d5585390f0926b1f1134b9134e957439189709790a2c23e3e89a7438a06ab0f31c6423fca8bcc3d9d73989a6df729))
(br 91
(br 76
(batch 7 6 10 0x25b1721e2070f9e8f396be45d9f22432b8189b05d9565a2ee464f1366d89ca4558e9458ab3c440c89d95599cbf45d93922cb4621cc7729c43cb62ec9e9b3684729c5da6c0533d7c855a0c39a8e4228cf19c91451889cb5365393c1bc9a1fee941a2cab1d)
(batch 7 7 10 0x1ff0f12d9fc1429d170312b418a70732ea0d1628c959350f0309ce4223e819fc1536f308b41445c3c84c5d0629e06ab2460f396c269a4f443de72d7c830d3479c8448cf11692355cf431de659e272d828ff11f3589b246832dbcc14f270af2379c243fd065dc5c8f92b91c0ca28819b8bb969450a33d08141cb4fa4dd3d1374d976557fc4e52a1))
(br 93
(br 80
(batch 7 6 10 0x7fa6c4b58e84c1428c57488ff4d92d48c4986b26d8efb0b83ba443ba6c0b290ee25b053ea54849134ce5207dde612f926a9187f93c148292784883c8e2e3ec7db1e27294883c65b050a183922c4cae1758f293e827b1d3683)
(batch 7 6 10 0x8f0e62571735a0c838831fe2e1562470744c632d27a8c7c8f125a8ec8e0e23af1878f923b591e68ba1f3580a7c8b83c8f987bece645c24e5d33c147c8731f65d82cb521349130e705117789fc484738b873839130732ad1489de4d6570c72e9330e73520e8fcb62e8f5192312191c1c7c879bee6b0f0aa32e1e1ccf191c5d3e95))
(batch 5 6 5 0x95a9c99c14968f9123058f9050fea108939a9642fb))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region18 : ClosedState 218 (0x2000000000000000000000004009180000040000000000000000000, 0x4000006000400000400000000000000000) :=
(br 88
(br 148
(batch 6 7 9 0x32e6a7113538aa27d9032067d9e92345c81c4f1a5912d5587f4b41c51f255ac7447e0649c9395e1249c84cae26f3)
(br 124
(batch 5 6 7 0x41d0f24e2cc9ba6e1ef30718784b8b551c5d1eeb1564761f0326a4de7a0fa99969094d63efb)
(br 132
(batch 6 6 8 0x7da2bf455a7f590fb658fb3b9132276f878851967195cd44f6562adfa11e87dbc3f66f512be6b17125898a3cbece44df628afd9192d25c1d4ae4da86b2f3)
(batch 7 8 11 0x1238782a865aace30f8e812a5d1031755bf65b590598b81f2d4575434716a44e6b179293b43c2e9d208155b2dfa11365bf66b179687920e23e4a96ad4328799790712f3f904e225a7f0e29712e89a0ed09e5fa0715a9fe4b0f8ed449192524eff48e1e13b23f679bc3c496072321e40c59c3ea317ac8598ab65c8c7b82cc63ace361f179a84dc3ceb2ac136753f96acb02ae1e7f32c963b31))))
(br 124
(batch 6 7 9 0x3ec3cc50c3d4ec11e623a474c77989b959e61e25a47c9ecb4f30f7dacc2ce2e1672d1071d878f321eeb2a887d9441d0e510595190745d0f49cbe43974feb5)
(br 82
(batch 7 7 11 0x11312da995c7f8e95461f1d0e644cea1dc9721e1668389c746610c7514e599828322675a5cab2b87510a974fcd487881a88494ea410ea2ad125d1031570f92d0e2e20c41902b33fc4b90f4fc5e6a2cc1949159c4c898fb95826ab332ae5061f6652ad22579490f166e916aa30b94b844d456b138e9fc1646d5c9130c174c3e3a9b)
(br 76
(batch 6 6 8 0x20e730f641c559d63a71156c120e475318788fc8d1710620e471305f919e22acf19c8ab20e556076f98c75fab3)
(batch 7 8 10 0xf10f29c9e2b9098974b226c8302a4d9fcf2b3151598c10cb87acdd2ab1092ad8248c3bc5c5564709578a125e4b48278c3c7b971488fb57c244d847ea27987909136a189bcc9592b848a1bf50f4fc5d662d49cbec79cb420ef11e2830fea15987bc1d175a95c839358f8418410ff2d50accb5899ee5281)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region19 : ClosedState 218 (0x2000000000000000000000004009180000000004000000000000000, 0x4000006000400040400000000000000000) :=
(br 126
(batch 5 6 8 0x1e32359848e2a8bbc5761fc35a5c78acc48de2bb8ea644a889bcc31d3e23a7f4dc3cf2b1)
(br 91
(batch 7 7 10 0x10543c8091d7fa1f2b107032023b8ff07382c7c2c66e2c5f30f4d8285f2284ba4252351cdc8ecad06f31295290550882a2c9922a4090563a8506b3050ac60a8aa7212b91a849193940e52ff9e826d02a11e6a998ea50b174901162c735c1424f7131d768b8a324c4184cac576a1a9ca65a29482a0c0de9b528969466b4ca5c24e521261d7fad63b13)
(br 147
(br 42
(batch 6 6 8 0xf90a1289f29f2262cdf299087509fe27c991055aa54e613e4ac151eb1089963712e94528ab321e5ace5f230b5105ab2d036182cb411eb54f859bc53215e997f8b2d4e471d)
(br 49
(batch 7 6 12 0x8558a7c27e3a83032ea33d5d810acb41acd4a2145da266f58c144ad66f1047976b14a8691f234a4c5d88791ac479a05461e2b30f975a3d3e2cc44ea29596c24d06eb22a3123fe568f24c8ea8c3a4a495d9cbe87894c4c1a50b172531da8b2d4ab5)
(batch 7 9 10 0x1d63cc46410eb7c84f27cd3511055d84f3dd6a39226378c70ec3341e3c4f88f58879c150f5d89f256a159d1c256bb50879aed62ff12628d6227295bcd6a12d8988323a890628f9596d66a522a9c84fac4f10f313ecb58c1494858a8c9f82ad67a15e99132b109f47ad63a71)))
(br 77
(batch 7 6 10 0x3e43e58f2d1667f9394c458a56f91d3297dc544a67a4bc94858b2e0b2d40c4c1fef14c86f12ec1528989e5631d14225458bce0a3ce023e43e6623c67b1f0b17ca0b2d879050b125c82abe5a81252ff89837982a52c63b5123a5d895578af304598af7d91d78a644588f3f91d23a71a8834c3e62b13c8a9914770af9b8ec5d9f28325e6b0838aa5a61508731847b9a460abd2f43)
(br 63
(br 161
(br 90
(batch 7 5 10 0xf72ec38a7c4793e475264a626076937f85c27df6358933c45995c588968f0a814d26fb1ac2e3314a7f8588fb5284c518a54b85cca40c950c628c1325a951e31049a5d82828730875193ef92e847aec8ea8d624552b0675084f2892d4a1d1264f8931269727cd223c0e51e19974ff58811e26fb0694b8fb498695192d4a23)
(batch 6 7 7 0x1157da4c7d86949a5c41d324f87505794a6542bb0494988b52acc27c5190f98a64f23fc17699898ec5da5542b1))
(batch 6 7 11 0xf913f2d10f598b175858aec528a52face571727a2d434a4c60841ca566a51464aac65b1309584ad068b2e87a690d2c15288f588789a49727cb1112062f325b1334a956b1d))
(batch 6 7 7 0x1f2b0c545856280881c5c58c4e520d248d3eb514627cf2b182cf4196af4c847d456210547a7d6b1d))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region20 : ClosedState 218 (0x2000000000000000000000004009180000000000000000000000000, 0x4000006000400040404000000000000000) :=
(br 66
(br 126
(batch 6 6 9 0x14e29c9b3cae459898c8d6e27c1e30f919238b936b39aa644c822afb91a2ca34b917127798b7c8e6b090ee2463fe6b0f2acc4f2b1)
(br 54
(br 166
(batch 7 6 10 0x4543de568a9fc95a2a286121094789aa531c9c3ce1222ef920b09928f923f0312350c26523e481cbe2ab70a184850be4a5166424b3529a60a42453be4529bc246b352bc64a2cc8716ef98a883a5eb32e44dd4278ade521d2123c65214ab741c206a182c264a3c4ff4a62b6d)
(batch 7 7 10 0x143230a15abe48790f808a725eb32de122dc79c7df3051662e5e629cb51947d8b6b12c19bbfe0b21226599131425d5b88bc045ba2f090935a85ba845bad6a63ee5f29528294fe2852f5b9745a92923c229cf1251093528a53f8b3166a54d9a60a2529921e50a9c4d9321765750addf33d))
(br 46
(br 158
(batch 7 6 12 0x13e58e2478de4414f1b589f1062c4d6a1a1dc43b89f06749a950678819d1eb513e83166f19398c4c8b1166891325c9acde2ccb909f166a5828598e7051f8b32e47a231462e54a2e566331464f8a506144115066911e33ac445ce7055a9fc24c415068b819130a141bfd762d428d42b108339be5e62e487bc566b7)
(batch 7 7 9 0x16684851aee670522e5cbc49b8bb928eb1f250ea2835a89f25675a95e327137416a213eb33ac5ac0e2e252b51e3278a86b0c182a0e127f21240e2e3c43a3e479c2447d6b03949031f22d60717207090835194a40cf350c164a202b33fcbfc0e2ab7))
(batch 7 7 9 0xb70df458284f9cd6a511295a8b716eb52b8b90b35cad65e144b54fa942ddfe252b378a642560a2dd2e43d6a14f0f21e5f4c8971e481a1eb52b84ac14759469710f09fb19ccceb5108b913f090f65a897254df5f26282a7f3309f538414a95c7ab1))))
(br 74
(br 126
(batch 6 6 8 0x3a62eaf0550baab8ba723ce02b922e21e8b8419ce5aab051c8ea6659aa648b8f645cfe41c83a1f594c4f3065a0556102aba8c5e5ab1)
(br 54
(batch 7 7 10 0xb512625d72a51564c9c42389a2ed321f295c5482c85f622705749051721e6b9529a4f9a185c9f30f0bb7cc544b6263ed612863fd764305b6a6c9c8cb176242ab2a9a60a126a714e14e5d75ad415542559157faedf327)
(br 46
(br 150
(batch 7 6 9 0x20a4dc58ba70b5126a16af99cdc4788589045c9626137860a9422ecb82abd0641482c5d562048f081308f933a0c3adf23e465d460b370cb57bc64e631135d90f7585dbed0f798a31f68ba3c43d620b17d9cd6b377c840ad4408615da8c24a960a7f)
(batch 7 6 11 0x8fc14828f94548bc156b271f217698ad62e0fb7cad62a7f1175a91232c57bc50e2ec4f8ab27ea305176f94185890452a4417291399053daac304922941caad22830891228335858a3cab398b137c9cc62c45895f351125d962ab2a22a899d44f149e0ab5388a31462e54a8313e08bd64aa7358ad4ff3d))
(br 38
(batch 7 6 11 0x2e54a4ca241564daec3e62aaf0f15dc0532791062d5ee10e92d84aa2e4b14d9a44068a44c44dd213ef380c16c2176b117211697589845890157a0437839abcbb438a315eab4082ed5e611566741c9cc61030516af916a529465dc9c4f973353f90f21e58a04176fb8a840ac4ab87be4878379a4609f6a5908799cc2c493358fc15372d)
(batch 7 7 10 0x15556bb03caed56af15e2ac44d362864dd4596af828ab22e899132270560abe6a8126a12eb9039a6ceec130824ce430465a8c5c7f20a9b40a94a8951248479cc7f0ff313080e60b510de414fe6122e2aa05d2b1)))))
(br 82
(br 77
(br 54
(br 182
(batch 6 7 8 0xb90fe40a847da1e16f29898c144c8787dd855d60c860a691666087f22c290b8f11fe304c789c146610f559fc4844960a0c9f1d)
(batch 7 6 10 0x21c79b0479a2c20b59899057987425c8104da591d60a0e2621de78908e9257222afb6390521f1d2ad825e529081828b22120a2ccc192889ca460c167a4569a6908360c743b5f22612eb92cd16475051d6ab20aa16084f16e0ef0520b1d60a0c722dc304fea120a18247418b9226b74b9a45b8cb558e94bc743b43))
(batch 7 6 10 0x2de0a304b11072909f27c150230484d348aca420df61833779c14d21cc1cca3968c44fc8675047bfd822ccf1518433f8311dc7f8f382a3c60972834b9a63a3d0de3987f18283113949445890160c14d21468322609e693fb043cd2b7f889058d74927587a2e3a10f9ca861569cd66da8916e5883982889bce52810fe2dd0622729226acc743ee4305b69a65a4d))
(br 91
(batch 7 9 10 0x23aff0a12ecac41a8c8794e25c06d1f8d33741965e68b15b7f8ff116e995820e971d1534892b4192b45c3d4e0918fa9e06ab06d2650610f40d567f28d124148287763a84a5bc4878a1c0e0aab489053cc41882d1d570313dc485d13b8e87391aac55855c0da38e9068695c3d16b3)
(br 63
(br 147
(batch 5 8 9 0x2d2a69571702ef2520a5da596d671312b25849ad48295f1762695accb6f313e127376091eeb)
(br 154
(batch 5 6 9 0x244cb1d0b3125032d045c3cf18e932226c110f33acd229697423a8f5888e9d42ea4447a05663d)
(br 161
(br 54
(batch 6 5 10 0x24224c875a8ab5cbeceb0ee87855b04b33a83f2536516a44d722ad831d41d2c16b035588b20b294ad135990c3ed26485821072959bcc43a26c7)
(batch 7 7 11 0x162412266910682843e4a6911265a899c40a4a41c4551e20cd239a6cb45a88b905a982309221c490d063cd1220e3ce2729058642833484fa0c895a91359c165a0570826941b0455ae4298ceb38e93459893225f61dd6a2cc890b382a3d56182eb07780929b28478453491c599de3b4b13e5989f5abcd065d))
(batch 7 7 12 0x47ca4b105362f2b408f32270522f4d34acc4485890455926673a8f12572d21e13e8321c94d31d0b108f24d763a182ab12982892c0d56b34891700eace4b050b5418f147845d57031e32b2c5671d20e2d62e4bc8bbc63b4d0833cd0508395d356641c82c5c4162f2547cb4d21e27b84945acc638c784aad125d))))
(batch 7 8 10 0x19d1d0773063a3d0653982ace639ae9748b96220c8ba3c7a8109f828ab172f10f18791357934588e9aa9e23d8e9d42244b5984fb0423c4799c4fabd9705418475232b3ade227c5349a89204196a743841c751e6d5a836a0c8911780a8c23cce0ff3aa3c898e8b316a8991c155727))))
(br 64
(batch 7 8 12 0x20a24c7cc571224b17167153f8932523ccd6835b824df35d0ab4791349d44616a2550a30e75d13e551a8a315821cb88d6ba1d9391301ae160b2522627c499960e0129a79a89fc285061e71349ade5a5d20208f1ad865a25c47aac5385575c9c559e6b77c8ab25c5391e350fb49a848a94354e2624c552dd06226a179cb6526d)
(batch 7 9 10 0x21c2f893415f26d0a32a8553f81ce3b030e6f35b88e9cc32d2e53c044f63af106b8ebe4a249438a4f21544538971365af90932dd4e0ab1ea5cd61cc2065592adc105a8aacaa3d51c74d2891562888f588f90be591134b5264ad1f1d0b943887055994ba9334d0cfe1fe930ff4c51eb10519685531234976a250c41849aacdb5d90c142f966475e624d6123a75cdcff31880d952d2abe64e79)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region21 : ClosedState 218 (0x2000000000000000000000040009180000000000000000000000000, 0x4004006000400000000000000000000000) :=
(br 74
(br 92
(br 136
(batch 7 7 11 0x1767b12d29f4d36a5c4d8af419561e457a0c15576ab2f87327c6519632a5c4baae760fecb3fc588792a8792f8cb3b87a04a2898d654b878ba84052e9f3ccf44f89ba63672fb3f4b8af32d148a26e53e7efb167cc8fb5d6e3190577d9190a64648635ba89f08f9ec9a9b13f3b809e69a690af0cdd3df613b330e7858ca7d060673daa41cd0241abd565d)
(br 88
(batch 7 7 11 0xab266bb22a55c2c2ec81081b3a5e32f313f8c9070a719556ae4662b2306f1565d9681ad555d9541132988f1aaecaa8146837abc2bc26da502010be26819e66bb2aa367298cd40e4aa9286924a5d5365a0f43da5c5d05599d1a41df65503d25c9a2175511b852a844559131570b48e5a61057a055644c8992755c2d2396906722b4ab3cc55c8e6359)
(batch 6 8 9 0xe44e6b21c97426c8a2b43583f8d49e272024dac9e442df621efb4f8615f70b4d8ff42c5163f1755821984578fb216af5580405f5599c8a3ec671fcaa8d9c84d8c7137537d92755c2c4dbce0281)))
(br 88
(batch 7 7 10 0x9ab2c4dc3c22d5e2bc8b1354ea6e1682bec4d48b9189b9770510245996738c93604f99d9631822f1f1e99ce68157aac0d713438989e7192bd1620491c6440abd5613f98c4488898c65ff1313727662465fef34da5c25c7d31e26093d16330524674cd5fe8d)
(br 93
(batch 7 7 13 0xa909aa3305a2abc3486b1f681045e3f23a2c155ef122e7f8fb57aac1ccca7c8ff55889a449b51913089886770aa674092226cd30520a19e2641dff0b3e55e8309199ca926c51c16263e4ab232b191945aa5fe8d)
(batch 7 7 10 0x1231d31704e19c552086b24e8348c2c226fb858fb4fc448383cc7c7d34885a0445dd34741883106814d4839f7454fc141573b92883bc63ef90719c92521e57c7df2ad2261e4aa10b398be9b4c891c642233185a6d5624c1318cbcd2655bfc0c2758990b55a6d52c7))))
(br 78
(br 88
(batch 7 6 11 0x45acc4d5370b0811f67f3887f7f95e4daac23c232445f7552c84b1139a964899bca29b3a891a2d0a970772e61e4642e95156c7489853546133507626c439648f65859145352fd54ea12c899f7090575ccd44f8b33d98d0a790a3478ab23dfe2128f4387db2c9714f7d92e8b5c88e9641ff191192c92f1daa9d5368d)
(br 89
(batch 7 7 13 0x91c4c2ce7d79c444c48babd32f10af4c9e648c79a8de26f0a9cec89d649bd54ea41df22047cc7e2223a97c4e6a1332326a8cbcde20b3092269911348932f3137978751ede60b23ac24b94fc45f67923a74a2645c7f7896f0f2b7944226af3ac4632227352264cc8c969099e9237b94589c45f68312248d038f8913ee7a2468bc75d2ab)
(batch 6 8 10 0x8307dd9c7dcd622751617d8ea8b855c948989b85c7c89bee6a812b45187d9d5363ed561268722655a6d52c7032a62fb9a85d21e1e29b85884aab2f7d8165391ed96970de9b89cd51ab9)))
(br 86
(br 124
(batch 5 7 8 0x12d21211a58b2c26e16c78788d2169b27a4d432c5e6e9155c7c8e98f07)
(br 142
(br 70
(batch 7 7 11 0x30ba442481c1d1391848aec488a8c5d762cf091a58ea307d3088f0726f518268c45139ac6322c4ff0c787a6c5590f5da466a55172838c73a6120f363922a33a6320835dc6480951165968499f67719899ac44cfa245964ec1a6127d0de915da8e8a44ce99a9941fe5d9e70939839aec65a5d3627c97152589455dc64fa1269b0c7748bb09ba6d2eb18cbfca20d21a4fe398c4398b7226c74d9e46a75)
(batch 7 7 10 0x244265223fa6c245262a8932269192874aecea2ec44ea69b18e9f0bb0eec74d9d44e49acc6262bb3174a661e8318e1d40fb193ace53624e0616e20cc74c9948998e589d5e624c7565a5c808082792a8aaa0c2dd227332cc5d22463cc241fe169b3a8c71063c91711739b2d22a30994183fe7f235b976e934840e471f24a7f1193c89b3aa3d62ab))
(br 88
(batch 7 7 10 0x44c4b8b3ced6f1914621ca33e853a34975cc8c11e970559d6468d9c82ed1b271564bc8e32ff22626e1e2269b4b89b1368d10afb13647aae1642c7d24a11a559cae62e28c439467d24a21c8ba5a3cd179b9ce8b0912e4e51ab991d6444c38ccd7247c22a8f5d8730f27f4dbec4d87f27d1e0724546aae163ec11b639b8fbaf95c51851b1e128712e12eab29d1ab991826cf33112355ba5ff35)
(batch 7 7 10 0x3ecab027caa7985a6c1d29155832bcc89c2df6bb087a45e60ca2ac5e9191acc3dc89d667245e020797dc242471351a1c85a6d8e246fb0fb84c044c9367fc4d7645c870149e4ab594e42a31f8595547e1efb08385a2f011512ee462449b7d8432ec79a5a9b9d8ff27b2387c4d728d))))
(br 66
(batch 7 8 10 0x27c48d134890f1117d8f3899e536b32621e6794da0289adc4d88d7f88d13179bc56e26c6f12265598931139fbfd8ea912e6393128cfa5147da3c4f9f445905518fb4f9ce1229cbb1770705dcd51a4bc4dfeb12260bb711091f4d85d9655207b46bcc9b136974093510b4dc7c25e794dbec25efb4da5e2226a8d0f345a5d62b9)
(br 88
(br 130
(batch 6 6 9 0x25c28d1f0904b8a92bf238cd15fe14e4d14653d7c539b612871338e88cbfe8a4670a44c99c76864245e6124d96a6c89847c2440c4d46232bb0735bc75367d)
(batch 7 8 11 0x5ca16ab0ab4ba130f0ff87a3e44d237daec1ce2e28c5397707051c5d761ce3b1f9192326e29de7670ab2cebbc88a78fb67bc8ab136ff2885d4faa31cc763214f230b9173238584daee1f1f0a7438a726e1f1321e91bee6a5512e1651925d0e3fc3fde62331d89a5c26f1d26e738ca2d36045b2e72bb176c704d5d8e22ec718ea643991945a6cfa75))
(br 92
(batch 7 8 11 0x97116a72321ed4f13122459172170f246fb4f880a171f1e697879a5e913cc4d363ed5642c97a171d1971709c88ee16ce5987c4c26ea243e265467b1f1369188725e9b89bec8a1712e91644d2f0123e1ee26a72accb35)
(batch 7 7 9 0x7da6c8b91d4f86b227512ac8fbc546bb23e7c826c8b1f2a31306244d01a291f406aa75113a8891809963ab70778c8a34381ae26a33e8874653310f6314643cb4246ff3ea2d7624410e8b79a9c4e5fe1798cd14ca28b1982c4d6ea9)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region22 : ClosedState 218 (0x2000000000000000000000400009180000000000000000000000000, 0x4044006000400000000000000000000000) :=
(br 70
(br 142
(br 116
(batch 7 7 10 0x2ac556660ee3ea46b21070b26c083948ce16ab52adc566260aa4de52236330672928b2c0ef296581de52cb28a3d4a3fc4dc6c9984f2876d94c2c4d93e2366394a32cb55b0442e3e2ae6e2177110b84d347fcf6322ba3d2ca6114357596590ff99943aae444d89b2c867236574ca5952dc652b1)
(batch 7 7 13 0x13683ac40ab156b74dc6e0226cab8fb04608c14d8c126eff9392f4dcc184937083106a7a5c9c608c14dccece266a7818b51829b24e7fd0c22c655296a26d8337808c1294609375b91e9b8f8c74fc50c94d9ea30f46e26f314a388ff04d9dc3547d4ab715625cfa52ad602f1049c4c25b4b89dd552113ac95644c89db6eaa55a822ca24188b20c9ea510647aad82e7))
(br 127
(br 158
(batch 6 6 9 0x11b7daa4789f6a114e22729101799d389528f30cee944d42b708da96020a78ca3de67891b7dad48d9898c93311b45a6cbb7d894b2dd2b1)
(br 166
(batch 6 8 8 0x9bc8c246ab609092871b7da033527e4ce0e2c32315591cfc7994f34ccdf7210ab9a8f73ce4e2a47d9e6b5348f31ef37b285daacb51d24d44d9b582390e9558f35a8ab1e6bb508871319)
(batch 7 7 10 0x40d0108dca62646d472273526a60cde32f311b9489ac8602f10a1ca4226bb94cd6360738dcd63208b79a0f1b05aa4de7371377989b2acce42fb0b0c6d0920e6a2dd0f94ba481a024d5270da60cdc5a8a79382ccde430113794c4de6788b1163137485dc8c2956191c2457e6a2c4295e6c19b8f399c85f75d)))
(br 132
(br 54
(batch 6 6 10 0xfb0baa11d2154599e8ab10655a44428e963a6d42b710644c9ba26f34d89123ee706393d064d86748bed563ed2d1363cca63ccef3d1371306589890a6d0b7da0d4ac1045a6e1e136a73ec4dc4de6b1)
(batch 7 7 10 0x8fd1c2c5ce44de651c89d1519408c151c6092943db4cb2f113a58a5c4edb2d0b1539197d89b0fb50aee273522623d361d313037a6d02a15b84dbccfb123798fbba9c487ba56226c9f1134dadc26df626e26a560d7c74844d8ea3bec1554626d8eb70ba4d8e95b976ab50842c30c4d36b71d22167326e9b7daac1962626f2148c44e7f0b7da958283))
(br 137
(batch 7 7 10 0x196b109752b044ce8a9a849a965b1b11f5d852b04608b6d461e1de5b5d1824d54b87d9de7291524d9199f8e9879271432d15193c6453eda52c4b6979d3eeba304a5c3ecf2979b1c799824ce8a2ed3343e6a1d30f236f3948f34dc136c1afd14488f3878e951667350e9878c10b1a8c3de729ae84bb045d8a5609d29b079a8cba749f65a81)
(batch 6 8 9 0xf13cc2d5e3070e78b94e1e6b51e6c196c0458845d1e4f53ecb60ba41ceab6097614f1f94853976f38c91f1ee4dcbb1436779c669a1423e556a7106c12ee7a91)))))
(br 74
(br 127
(batch 7 6 10 0x2ad761f7195a9a4348857dac48da2a2ec9aa44f60af9bd945a85ac65e6a9348788877daec464f62664cf02fb34ad67a5d034cde4220f33266548e9578fb1f6f35a9335d9a69a099bed76232fb5a9a4223898c846e67117dac67a6d09b5891911957cdc2c4cb579773d918fb16245d53119988f2ec74b2e4e7d)
(br 137
(batch 7 6 10 0x13d4b51927e2a6e31123e8d97114ac196c0403d9f546b512d54b1e02e709332883051cfd3610759c6cb5020873f27f5d1193edc421e5b8d6392d0a92c65b5187ba44f6ba8d91f26a4d5f72d26b1b889454f51b0975a8b5be89b16b352fcb602f3)
(batch 7 7 12 0x9b4fb2c0ce818f833a0686bb11b37a3223e6117647d96811f68f865a046f8da6e5a4d0837d9622a44da0d762369b1e2a9659f455873d14465ee74a04fa1615dc6c8fc2c4fbdc9b8831965d9f502e9a68e73e45591b65bc67a11f13e50ba5771b1733c63f0b0817884fc6dd2cb968a32ac2168374abcb11261021b45550ba596c152878aacc10a1d664a9e90b20f4d7489f13ea179aed2327)))
(br 82
(br 125
(batch 6 8 9 0x9f0cab326a9490b4d49ac465a27b1b093328a2cbd352fcb6031306f608b528ac75485acf521a984b8974dbcd62ff08f3f8419b5821624d226af9067f2be4198e6a4a4b147c9fd544589b58bce1709)
(br 116
(br 89
(batch 6 6 9 0x49c1171dacc3c49e868389ec9e2f230da379560aba1927b888b9fca40ce6911ea937875153532862a66f1755d663b1b2522463b13)
(batch 7 6 11 0x554458559535944c7440a7c06d8ec4d360af3489b8ec6c4cc41d0e3b0b55847a0c3a8a1c5e4e631064253d08310669acc74da9b21e09fa1a0e3b0b65b04418ff4b8879b4a1a2e1610650de30b51820e3b0b55adc8e849476260df0b5182a84fa1ca68522c8793711626cfb298e9bd96b1))
(br 115
(batch 7 7 10 0x10b1e642e3e1f49b89aa455826a9389bccfe11f55a3c4f9568385b04898479fde62161f63a8f5181b442ea2758ea3d56b50a779a0e2227d5185187f36c9443d03134dac421e9b15110a5593c051f7981d52624d8ea910a10a5f63a6e26b3)
(br 120
(batch 7 9 10 0x43479370b21e85aac22455523298e89791b9b839c6d0ba191e022ac9b8fadc46de608947d463a2a22264b1d808a38388ec2c4091eab8fad487a0e92887c948f8a5c3c59cd29fd464b1d7989fad2287692ec94a98891427f4fcb49688f2e96a17145cb74d9b816d1574d1ed0cd35192c7636b3)
(br 121
(br 137
(batch 6 6 8 0x12fa8c74848b30ca42f06519685b24c4f4ee37a6e373f0971344b8b3509965b35037ace4e24c49922b33f837acd5251441a5b4f3fd3625b4b31e175d)
(batch 7 8 10 0x2ce3685974166f741c449b8c7b3c8426d6224e6d1bc3289e8359c245b8b33789eaceb246ea20735ba0c20d6a46ca8995666909fa456e26f59378832068f5a9b6531d16607d4dca63b1f10b16735968c17f90b27aa89742d437acd0b938b32e26f8dcfc0df1b9b85da1c863b01))
(batch 5 7 7 0x166914445de3747122a3c242c69f93c1c106698b8b52ce3701))))))
(br 87
(batch 7 7 10 0x4392e1194095542cb08705d41a059647d2e2cd26752320833e9c5f6217251e23e65a4b6c70793a7c3a84d28841a7c2cd266d3c8969b50204fc9ebb4524e12e719e824cc29f969440cb93d768a237270933196f4596a04fb01059a4e3623637a24937384b9c51f2162e2518087192a25e31d)
(batch 7 8 10 0x24c80851c05ce11196cfc28d264bd75e6810639697628dce4b4878a396ca5e68709365a0213354aec9081f55393d0d97017889ba3c23cf6a714e25cfa3dc048e8a1949358dc4de62ecab176a107d5086954a4c8093f909212ef372234799a5df6ff)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region23 : ClosedState 218 (0x2000000000000000000000000009180040000000000000000000000, 0x4444006000400000000000000000000000) :=
(br 138
(br 124
(batch 7 7 9 0x8765851a067241081578c8ce65a952ae47ce643a3c11e95658a32de3e12acb7d9f45392e3ac5da05421571f4951e40c93bac2055f2524e40d6f1f51893bfc3ee56a292d93a16eb4ad9c1264ab2dd621d1b12a47cfaf114e59a055f2f)
(batch 7 6 12 0x10247a2623c35967139ac0489a3247ec62943c92f7394a46ee31d23e5164e256e738c460223b3710250c1ce86a72ba23ce2cb58c65feeb26226f532a6908ee520b14bca4e226248ce2ff21e25d1358ca6321069f5dca7b9c27cff5d850cffa6c85070785820c20ea69727a87529347f94a2965a075a54e6410f3110ce3fa967a5d2b66afb23e24cea25f294092f1565b834a3a5d57c854af1))
(br 142
(br 120
(batch 6 6 8 0x4fa0d2311aff09343d961fe8d0754994346c06425d09f8589fa5c9348413e5d2b33d75a36026b24a2bc65c7e160fa57a9602a3)
(br 124
(batch 7 6 11 0x499a429e0eb109d4ad0644488c944ad3f014790f2c4499627512b419e407344849c04faa347907273192d1cf0312e94bfc2c503aac7c1562ad5b4b3c831ab5470146bac28d121069723693127273196eaf)
(br 128
(br 115
(batch 6 6 9 0x3cae43ea4c0e26b4b951478af226eb499d40e247d462b4a39ba3cab758a724256606ab5ca34498ab23c44eca75956932e832875cdce6891119b9f546a5)
(br 117
(batch 7 6 11 0xa2ab4aa8516ce52c9d477111244cea1743c9dc9598d1b5907946aa2444975d6e32d2ae44cea4dc47aaa27d8960cd4ff46c6425c794781ac273fd5a8f2a89bc9c29d1f574bcbe1ac4988f239e4ea04199622a35283b87554a4c8d06f11a7126e7d51875444469f4d88625f3ca3cbb4b)
(batch 6 7 8 0x4dc24e3649dfe7d09f4788f3a8a72ec53a0d1a25c15a8f7fc9e32287210834face6eb9059cae424fc2eace3612bb2a365d26ea39689708f1650629d265d016c8f3747a8e96a5)))
(batch 7 8 11 0x24ca342c8ca5689829c2a51eb1a5cadfeeb09387f59a9546093a8e6ea5c08a33acb9ac84de96ff0b32969f0f63aa3cf2b98c8971195c8b3bfdd6a705ba9c319d69f3c8d683023d3f27113214f572b39585c9ec29546892325c93752a3e3e28c41946a50fa3feca2be499ea4c418d6970a559a16075d14ea7d8ca7626f3))))
(br 146
(br 124
(batch 6 7 8 0x2cb2d22247d17257119398c3b9298f9392371f96c2c10e476592da591142dd645d0b0a38591b59d664e236b32de8aaf)
(batch 7 8 10 0x87859b9e2e1cf179aa94166652054a0a752bae5228d2313128d4b2983a02f110325b0b808b313365d1c166b981c05ee24f1f13aa288f4ae6e12695ace261028f24cb39da947b8f79d89be064e4ed199e847acc23ccea73687b0873da9c938831065d38acd3ab9799134ad0b054ae52a43e7a49d2b96c042e6830f6a795a2608f73a8ca78fbcdd711))
(br 124
(batch 7 10 10 0x16d1070f13f110439de1e2369585c7c4e4a9d644188f929b69566a55456d4539a1a361efb23628c88d945195451c2c8d90f46f2a8d3e8adc468b0120e41eaa9591142dd6404b7a2840a7c59c6c4191f51c2e4eaf)
(br 128
(batch 7 8 11 0x11a57c4c50c8fd5d724e6a6eb085a3c2ea05d611341a354af311303ba974257468899134e5725d40b9c4b885d9c39f2a2d2167b91342dce11373c9ec22577942c49c645a1d71921d94fa3ac1e5560fb41aad2a3ac93acd3eb92e8eb0fb9f92f2e23ee6e226a3b08bc83b39944bcad4b11)
(batch 7 9 10 0x8c885c1d3ef70830834fbae56097959f4958819c8e752ace26f307b5c81953aa50955e4ba1744f9e506b93f851cca95baca5c4cc625d4511b9c9f48993b23abc5568a2391397a1eeb0aa0ae9736841a7c4b8b4d25c4a6ab71b13b292eae63232cab02edf52b5ccc45dc4e16fb))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region24 : ClosedState 218 (0x2000000000000000000000000009180000000000000000000000000, 0x4444006000440000000000000000000000) :=
(br 86
(br 138
(br 124
(br 125
(batch 6 6 9 0x47c2bd332d1fec11febb137a38973893625c559a89ba3c25d3743094db4aab39cdfe4dcbad3c94a17550751c53621c4aeea479adb612b128e7f83ae568fd353613655da51f4ce6b3d)
(batch 7 6 10 0xb32c4ab0ab3fc6c75c3c26d6243d1759b9c4be36122b38b86521e7511b4dac5d7372367587f1965a2dc3f92b2d55895c9dcf250ba39e8e4dd6e2aa9abad1d9c8759e475a8451dd6e7b08e725ab784c7c3ac75cf475cb55626a9dcb4758eb34893d1c799eda45d9ff398782ae56b331dcf01))
(br 125
(br 88
(br 148
(batch 6 8 9 0x26a7f0a7a1e268d87c438ab3984da1c4790e735d859a3d0a284e913616463a1db42731350c6c26d7226c4da66272d3f9549688f1b61625c398a5969fd3709)
(batch 7 6 9 0x7f18f19262b389750d199d82db2136a6ea6ff233230790794be2c8e4243cd3c65c1e174d0eb3987325d0a31d0e14343c4cc3d3c426ce4793f2ad8f53858ab0fe9b7384da84399312545d8871fce63ba9bac0fe75508879fc4ba6e620f2978cd0dff35))
(batch 7 8 10 0x27a6dfe0951768390bfe163fc899c42a83eacdce9b226638bb14255b1c770b948670e6ff2429482edfe79a99c490a7c4f9764b58f0b9aa6426dfe3a431d4321858ab0bab29a474a6c4d98e18eb910ecb2c8af31c770b9490925226cb31e9fc2cce9a993e630ca185014acb4185361fd6665a866aa5))
(batch 7 8 9 0x14f4250b0ab14655acc44e5ac78ec04216b15195324f2b0ff1b5991d01da6507295dba4508ff9a8a112f355288083a9fcca978e8ff08355c75762029721296cd57242c1f6332311f55897b8c748983ca3d5648d134bcd49184392f19a69238ec0c4bbfd62eb)))
(br 142
(br 116
(batch 7 6 12 0x1d51f37049c666e83011c3093d06ab9ba34bb04b9171da3e6eb1085ac5460758cb9c95a0d6626448d3224e32835dc1c589763ac5b8fa12b1d9394d926bb3aa0c227394d84db05d68d8c8b12ec60a164e441a96269b879090e60c741ce686a718e538a79cc3c918c7039ce646a7a194795c644cca711eb175cdd56ff)
(br 124
(batch 6 6 10 0x1e62c5d66511b9597180a7a32d4608f8d9d7093fd622033596aac2467a11b355888d2460f0f2062464a8f89f08f35a4c75aad821dc246022464af325a94cad66e7)
(br 128
(batch 7 6 11 0x35adc89946c716e304ea44ca30b748c942e582754195111ed0a5b350c19e9474546c643fe3223c498a18e7453589b3ca343caad8215628c3bcd51b195dbac4f9261e55607d52a8cab59913097bce129b06b81aad7242c23d6629546f32170925e28ba195c0c4c87d1367f52cb58ee7)
(batch 7 6 10 0xb317224567190a39dc1c16694995ce52d3b18e3a89ac8d0615497a6d1b4f26a59e9652ca5cbd23b7cde320f24b52e9b12d4ba328395bcc8c88ca0e561ae3e2468d47d7628c4792f6f079a5d372b0f207351a349e464c71f5889ec648f91951a5d96eb))))
(br 124
(batch 7 7 9 0xeb41c194b7488eb2a8244de450b14e9d537090832c4aa03fa8d0e18e87cccc4cb2d2368b83fc6e1222e2561683093208ca262654e9fe5aab10979a0645c4ddd6932ad823cc46de69b588af41c49e12f340d66e7)
(batch 7 8 9 0x2462cd23948831730b758b32e4638b72ea85e63dcc7137690493f92239087758f75989163d65cea513621e462cc43c8e52036a94fe9b1368779842d36a3bdc4da4659ca1acbcdceb11564245c9fc514d5cf01))))
(br 82
(br 138
(br 120
(batch 5 6 9 0x42c4abec1f687a6a3ab925683822cff2b3ecba5192b22f0709b94bedd2b315d87a3622e16b7)
(br 125
(batch 7 7 11 0x16297254116959693444d661166f58974988c7156489063b948b32c42cc959693427d6224442c45665d9a9fc2569a1f5355884bac49baaa5b43796d4b8f6a70f1d20e572839483f9828307558a6a978883a66ab31113689c9f49f3f8754bac5ce9b07550865abc2c58f29065abe0e2c58f4d3692b223311d289ca4588af162c794d749590630484ac5434d3e827d16b144c98c3c14d32d63559dc1e5b0b)
(batch 6 6 9 0x1fe446022028b559011fe25b1180a552eb91fe1372d84845c0caac2542b1048ed2a1588a183ba4405036092b15389a6d66226eb40d62e7)))
(br 120
(batch 6 7 9 0x37a8c51bcc85aac79955126162acbab908b53a36798737f847d46f380845ba428c51a35371f85adc2aa0feaba1c6dd22574d23695db49b86f8fa8e02b3)
(br 115
(batch 6 8 10 0x44de61565d0faa380aa436889bce5a23e5d848b287763895d0ca7559760274b0411aab8090b26de6b90c74ae0208b95a3ef32dee90de44d7996c055225b1306f51bcd36b3)
(batch 7 7 10 0x4789b9585966f2d89a5c20c4da5e57091822dd47010ab11f2ec2453c058244c4d91a0ce8d8fc2562eb09baac17141aae6e8d6090f246392469758858a360e234a711e20d5ecb12e558975889594b45a0d6f2309b468a75589b1369758913246ab5bc3dfee9))))
(batch 0 2 0 0x0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region25 : ClosedState 218 (0x2000000000000000000000400089140000000000000000000000000, 0x4000006080400000000000000000000000) :=
(br 125
(br 121
(batch 6 6 8 0x8f08f2aa34a5077077908fe6eb112e234264795511f2d12f4158aac485464b889a232d26f210599689712e75a0a2d621212fcdc888da7ca0d56c7)
(batch 7 7 11 0xb122249952bf1158f8975891f5a8972d51e1418aa657eab121638995590b4840a293549c55e13746622c723293888a662aaba3a0c1550eb454cd05196388717d4723e8da6c8aa0d5628c7c8c78ca341b63247df2504175adc64bb358aaac558ab4986f22d474715b5584651aa31478ca6aab38d557e91))
(br 137
(batch 6 7 8 0x4cc99c9447ca34141c2af67a0c5440d6e2940cea5aeadd8f0f0b7a05624a494896a8aa540d756e4a53513b50a958ef3)
(br 131
(batch 3 7 4 0x17e4696329)
(br 140
(batch 6 6 11 0x2aa6d282aa89f123639ac54048aac48d3e677546d7e2844d8a1ccd569115599899d765375368baaac2aa4d69f7548afe2b0b09bca42c543411255fd54da2845fa6e2ea462b03)
(br 143
(batch 7 6 11 0xb71cc516b63e4e614b2526e3bd043b8f72fa4502f309126d4a1c437a94023a65032d4d8910a54da041f9cceeb70659f94a2a32d7cac5e6a30e627f41073aabe439adcc7488731035b13639be61e16a39a961608f3f08d11a979f91eb508894fa0cfd3647ac5e6ab)
(batch 7 8 10 0x1230b5f94e93236a0adc26eaa3d909055afc5389b40add225056b1d8185baac46d6e46d569b79cfc22d4e1ec814d85aaad43858a9a6c558ab46d361cc9b0b23496eab53d0ca8884add073781848aac213272375b9ba3c58851077a8a056e2b2b555a6de6a5))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region26 : ClosedState 218 (0x2000000000000000000000400089100000000000000000000000000, 0x40000060c0400000000000000000000000) :=
(br 70
(br 142
(batch 7 8 12 0x5fd6450eb33f16e5494a17e20d529116e63a954606d2a4ac88326b057e910691022760906a5558809014c862ca5d33f4dc2c6289160c0c29c2d5370b0c14192327808c1156b716e5745bbc67e9b182a58fbcc998a3c48b774841a644198ea56085aa8e0f13)
(br 150
(batch 6 7 8 0x87a0e58430557017d93f42c55c7c306167cbee4ea51438f8952bab12fc449061ecab52b05f70918e2a44dadc2956a5ba8e022943e8f152a2c5ba8ca78c10faa39d852d3e96c70a963cd5e713)
(br 158
(batch 7 7 10 0x8b25c2a7134d8934791322644eb73b5187d91b3ecd2ff11f3d8e6444daa555ad48991380afc43d198191913b52c7de61e22d2530389adc5088fa12f35b8f31063edf21a9cc087339b51e1f72741a9556c1)
(br 174
(batch 7 7 11 0x47c44e4e49d338fc4443e264244f90b55b042a4b5518c755a964e43cfb146f30f355c9c99a1f138fcd43ce3e585551471f3fc5897e2c285aad83097d89b27631eb6f30a15bb0627291e631463bcdf60f355c7c4dd165f850d55849cca555bed83212064be12206ff554da2c4a91e654adc4d94ec54b836863a45261230b106f35ba84206122850e12735afc8348aad8319)
(batch 7 8 10 0x1571b28631c55c05f7210c1a18bf17e951b463a5c5589a906ab5fb06321b4484d69506d79ac4bf085ca48d9219b9cd56c17dc249a9828c93726f1981929484484e647b048d890c442deab90d5666c77dbfc29c9b9493546451a1f2f8086290963cbc50ea2426b62dd832908db154e46cc163cd5e713)))))
(br 74
(br 150
(batch 7 7 11 0x7da2693136127277da7c84a2631484a4ca2c05f6c113e55824a04ab04dd0e1620315183270813ed15f69f57ad42030b368932e8799ec32974459b492408932261367d1367f24d32a5548f311379a4d6223efb0fb8a9cc93a9423f0b84a6d56c70ab92842d564d1115789989d1602bf)
(br 158
(batch 6 7 9 0x1111753efb111528f32ea9c46d0979837a0c49d8a9357b04538f355845622fb4f83f8e29b2bc2226d43aad6228c7994657a4c0f6fb7faacbab522615611eaf1ebee02bf)
(batch 7 7 10 0xab18eb125e2ae3e4648abedfe31454b1c788b163bcc4cc0626063a94ea9321647d6a63aae4f4113644c5f8b163c25263c4af14ec111624d82c75290b14ac715eb555c94578b517e8b1f6af8a8a50935395e7314eff60c849992f638b541c638b17fd5642242af11954b1c8996220d26bfa2858bfc4fa2a1f7155788b2a58e3ec499ed7f4518e2fc445f6af8ac86ba7d)))
(br 82
(br 142
(br 137
(batch 7 7 13 0xb75c53d1464dd337489994f2bb4b9bddde3591672675d133489663114659a247f8b32864dc95e23d1335186f23e7f1169987fbf93305990d137f04e243a27b252872db7976ee25b6783d4454493598a8a6c9b880d2e5ab33b8bbdb450e5a9ba1628e6785ae8a318f2d166f18b859d4451ccc51cee0741)
(br 121
(batch 7 7 10 0x9993d4cdf351055d65f33705b09c329bd6e47d6629cc70b711f109895e69e3d23a64821759993385848cfc41b064f5911fb798e2eb3f78d44bb0111b5b96616e4f5670911b5a89b5988304d4082e935225b1162ad22244aecdd43409056ef9ac88fccd43166af91f46cc7bbcfea325)
(batch 6 7 9 0xb7cfeaa16b17a1c9417e0e638b531d4631cb50a3a19251474329add361d492d64a1c7ca1b0431d5930a6c60a0d570b16e5458e26c4db1e9e505772677d11e498b524c6e8703)))
(br 150
(br 121
(batch 7 7 9 0x4dc858b390c949bbecaf943bb888aced24d50b8095926a658f90b23ef97dc9c26f5d58893a8d661b5822dc5864eb316e3992c24b78ac9349d996a205bd6c874f78859ceca588b9dd3d8e2cc3bb1c1ea066b13)
(batch 7 6 11 0x16943c496b69b80a0e0b73ba8e4e304a1c7e130b166939530a462982830c52ce2220eb27d0b55196616aa31467f9b8b3102c141d8c8891e444a359837cdd8f474f854e8a0b31d83b1ea66c28acecb08306c35b8594f31d618ac9e02fb0a96388b1169d88122d25a7b1d6631c63a4c4c8b51994131cbab311624c5d6383d40cd40ba8923e8aa056653c49d665163d4e0313))
(br 158
(br 54
(batch 6 7 8 0x12724f4723e4bd258184d96649426270f0ab24eb3226c17dc0421293598c547c84a3eb739844e6e42536b78d85bc944251bacc9d56f3)
(br 62
(batch 5 8 6 0x4444795eb523e3ed1f47acc8990147ce64bc3b8f68da6dfeb7)
(batch 7 7 11 0x11f0835b967270fe11e730775b9fde645c7fc9d063d15620d6e49d67011523fc46cf6ab5b88b116b30ff7dabd8a890a35a881aa56623e81a36733fd6e85106106ab3f853a4d6a44d59086a959820d1679a9c418f347acd8a6909f2150603397532ab3f8495367f13651a14558fe4da256a1f3612ac55a6d660938d04be270f819672ade640e368922649c20de7333988d917137fa156e4d)))
(batch 7 9 9 0x8896d89cbc42df689c9c89823d82fb5592744d671f13b798b3126c113755bcdf7210b7a189b9d82de1709819433c499d66261e3131219bc9c49ca3aad6e23c45acd8f0979c942272f5b880cbc99a36b78a91f15e49d6644d6f1109b7da2715ae858bec9ba03590b33cdf625efb80d1454c59a0c2a58e47d66f37dd76427d))))
(br 90
(br 79
(batch 6 7 8 0x47a6c47ba424d5e24b1d4dc2c4d89b80bcc26e7d09b3e9c480a661f6433b1261013ecb503275784da4c8d87938aadfefb)
(br 73
(batch 7 6 11 0x1251d25851b948b3ae9f411542c72a2abc4d85d55bfdf62671525e93bc429cda25a6d5791116e5795351cb4fa8189c043c451a1c599e2b39f626f321611e4dd0cf38089bd04a0b0494a2f078985182deb21d36d2c14d8a2cc8f168de790d242c7a5ba242b26d8d88da833f44a6e4b1d)
(batch 7 7 10 0x57a8c80881c4c89c043c6266f1fe203158998ca224a8523690881c4e52226ffae9f4449013e8949f62b1d3aa6c44c0f2a787bfd36b104054e892068f7f850e4a859f68f578226033b236404daff20246c3aadd121d48f1f27f1122d3cc7536ab)))
(br 76
(batch 7 7 10 0x47c1f5664b463d0420567294d81664d4d8fb2d8085389eca43ec9d2d59d75e71314e22624536b73ebfc7989b5f89710b499414f5371508f9dd22c15b826bcc3989126a6d4e26f270914dc7c4da7b1314394c0d671d)
(br 73
(batch 7 8 10 0x57d44116af8e974544baae9d426e2631dfe2333f4f4ba6d089a6cdaa109f26d6e26d6622ab32268ec2c0b6812e2ff4fbed5e8902f84d97c66411367336894abcfa1c4578af119a3ba65244e4a6d34844c82bf2bc57a272515d949f42bd712da4971b5104fb1d835d1ec74ea91)
(batch 7 8 12 0x2cc23aff899251e21ac968fd0357503134592544d5e9b040a7a6d4da8453849c8329748a72269b9289b3e822d4e4d93422d4e40c8aba536478e8af15e167134dc9444d5d949f4579032073f4dc74ea911252cc1fe837d966af4488e9eca70ff7dabd5224a1bde659c75229f)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region27 : ClosedState 218 (0x2000000000000000000000000089140000000000000000000000000, 0x4400006080400000000000000000000000) :=
(br 138
(br 125
(br 85
(br 88
(batch 6 8 7 0x18726c4d9e426e5b37063388506067f9b85f4ac22ca739479d409e792c27f1484b843a8cab352a6146559abe4e2ad)
(br 87
(batch 5 6 7 0xa50994d8733384867ea541ce4a984ca5b4f889875d53726f4512a85d4e6b2b)
(batch 7 6 11 0x10b0d32d09b1fe6e9928e0eb6d0fe4c52b81a944192d95a55371114fa0896db536f9147bb84a8834d8833fd4e6e12a690a5a999cb4834dd6672db6cd44c622505322642649a2b8409ccea959584c9d44adf375099a08819ac6d22bf10226e5626cea12bafa6df226f630fe21c9a1515a14a9ea3c34a56be570813892a56cce6ab5)))
(batch 7 6 12 0x11eb111e4d82e9450626df211b584a3238590fe8729a2c504da0ff133aa6d4a1f48707d3a8714649ac2d5a8b58b1c2852228532bf22226aad26e9b7c85845e8301ccea23a0dff0b1120daad4584b2aa8741b154a0ae7326c4b8734ad36755881f49539a6ca28731bc4dc2e72751264d89b7cab532af))
(br 129
(br 91
(batch 7 6 10 0x13baaca53d4649dc94528a5aa8ad136b18c96314f3b1331174cdc58d06538bf4884dec6732c51646c670949ceae5567e2ff31a3c2c20d560f2995fa9d372b23a056945176594a7a4ecb496d4c67729a988e8c4afa3b1ba2a8313)
(batch 7 7 11 0x2964a44656ab111408952847549afc5594ab52565186353ac44ad255587f4f44acdb2528d622941fc2ca964a28e6795aad8e44ca109588aac929425aa4d7f5f1471635b55b4510e3688f15aa73c8eb4158c6412555ac428e7f5898f2b4d88ed544744ac45574f5fc2c5284ca857e23a69122a525244513498794da654ec5))
(batch 6 7 8 0x2530b1532c44a68299a790b55bfc54c244e7555583392747e7caa935516a6730915bcce56f90ad5884e54ac5538a3a8c53b157e06d1c4a09e632a77f84dac4bf141ad95b93c7df2eb)))
(br 116
(br 125
(batch 7 7 9 0x2ac2a6472b1134f55ea51132ac55ad6722bc3ace54b35063dc4b8c8d7e5c44192ec755c64102952b4bf12752abe6b09091a658e28b3326f2d55854afc8d9335f96aab054a6d7e1345a8dd57353a8ab2673513555cb65711)
(batch 7 7 10 0x52abc4e55f0b11d57888a9c4d55f0b55bfc5f8af2fe4a14a9d2d44cabc95adc578a592c2d36f725609991add4a0a783a665215ab717eab8c89b26e838882cc649bc4429e22b521e559192430f53919156839b8a0a0c26ea541c4656b70aa4694123498c4656bf9e9231562ae1f1110f5a8abc2d0f07340917111021cd364dd13415ba964b03))
(br 124
(br 125
(batch 7 7 10 0x41c31d5697857a8f2f4dc4424711212ad519115f895c455f3d0bf46851c8e8628d1f26f2784857a5455a96232d15e2675508fad93395dd55612f1aeb7231e61c4f3ad8ad2fe8f1b84897a3f3914a5f8b6d3c2d52db1a9f5355cac256b555bce2335)
(br 131
(batch 3 6 5 0xbf1222aa8d2d63aa3)
(br 143
(batch 6 6 10 0x1332d4745596a759fc8ed0c558f314f33047aaeb3278e8b0d4c56d56eb040afa5d6d74155bce6b1103fcd562294b13cd3611e3998e1028f2b239a9d6b350e650d6aeb00ed2ab547bcd570f15709)
(batch 7 9 9 0x56e4e8f13523e67112665893396c3c0f33fa185ad0d1eff16a4fc7929e8f27a4b536b11371fd4a25b5b2366b4dade22f309f87899933299ed1a44410b3539c3d6246c53ad57eeb141948a7252b708516effbac467a23403d5457d5650d4ebf1450a57fe45062a2aa955b5aac8d83da96aa9b53ade3b03))))
(br 132
(batch 7 7 11 0x85aad0717e28f2544d36f7226294284daad9289dc8c5c855a0455a757e2042256ea5a1c945fc1e3b03094c0d562acb108b56962c71262c55743478ab14ab713f558a352ac5360ee4f52eb115a0d72558b1c2b6ae5c8a5909114865a0f231cff3148498d9e4ab789bcc578ab156f3588559e71115a44456916c75885691d5ea5968af1e71315a48d2e246ad5792115ea555bfc5594741846d8eab799ee6afb)
(br 121
(br 91
(batch 7 6 11 0x116a521e9ba6ca3a4626696a64be4c5254e42f82f52cb69e4b42965a9927e4e25b310beafacf5b23a96c2c46c8dcfcda4e496d7d2e6b4dcac4b842ae4775191b494accac56c5c9d50a17c9740d05371f29e53d16938a5cf44b8ae24e7d40973457b853e9641b1e5a25c18f2d45a0c9693d8da6e5648e42253454844994f1174ba2bdecf13)
(br 99
(batch 7 7 10 0x970236668395a7c0a5d7527273ecee4ac95c9d1eb103ccc65a14f968f498a6e679a853e66fb1b44ccc506ab08d2da6913e3749d062969320e2646c89877528bc899fc1a52a4ad4a46cd43d81dd4a4d5184d20d56257474bcb5f6a9)
(br 81
(batch 6 6 7 0x971549f0eb479237d835c7c1e8b943bee7e12f1313510bee5ab5127a286526e2647c52e272d4b85b10221cb26508d11a6c7d89b92a3d4ab1)
(batch 7 10 10 0x7120456467439452a52efb23e3f87f3c91b47c8ecad1a27a6d0ce36aa54a9b10f2572dad89299c2366a2350254d6d4a141addbdd68f087a29f64f65610f3c9b64a49c2fa5c49e8aeb47ac41e46b4d88111a67272970f24c4ce8304a9e6628f958872349709210e46cd4ce09b354ba6c9a8a949e622b6bed14add05d68f8f91f13f33c6c2373f3d8954bcd5f6b9))))
(br 125
(br 149
(batch 6 7 9 0x11e26d32a9246af0bf20ebe17f6d2daa998aac15e837f9d647ceb8d87faaceb99cd41364baaea62acc69189aaacb22bc12a793d832a955e27e7b63aad072d)
(br 156
(batch 7 6 9 0x11e4cb1c4dae425a8752abc2a81965aa55798eab172136ab0f64eaa58e2475b29737152106a524f1a215793f0835287349abc8f841aa447ac475ae632ab9a9d44983aaa5361d48126e8fa357226c29536a911ba288d52906ab6392315644d3d1275b13d4c8c94f9a8a59ecfd5e67)
(batch 6 8 8 0x11e02f62cb532c7136b909511a7f9689accc2637599cb58eab13623e9b5489b2d445aa57e47c999315cc655646c75926bf23e515758daae6a75)))
(br 129
(batch 7 8 11 0x12329e5a4a3371470713746a1e8982a49d75a345f89b628c52ca9c14b6d988a557d16b709e29662ab95cf45295955852b14ce2972929f5f2c8638eb95a6c42d3699a56ab87c940b555a953613aab5f93129cab84ebae7e48c919469ebf8c91b14a46d33311fe8b3ac1ad367f94146662ab9593317eeb0c7abcc62624b3f4c60f1d)
(batch 6 7 10 0x732c44fa4ab927e1de2e0d64b62e85a7d6a4c45acb562a31455492b1074512da2c751abf11b11e4d6172b55813f2b9a96a2648ca3c1e4e65958a9dd6ff24a2be264d52508b5b94f57c4d36f7))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region28 : ClosedState 218 (0x2000000000000000000000000089104000000000000000000000000, 0x44000060c0400000000000000000000000) :=
(br 136
(br 89
(br 82
(batch 7 6 10 0x5d399d474aa48e8fb2f723a28e9408f747a2c9388ea65d289a74226671ee8ea3d163dc44902755790325b136396c44d8d2c8fb8a8f31f6f79688acdc89913a2c0c96bce3a65226127132031d9b90110649bee8a3ec819ee8f548931dc7309f2d63893bdc3392625afb41c4d3a51)
(batch 7 7 9 0x8902da052e9304f697458e843095a0ccef32023cc7b4b96a644f6067982f93f264d7033ce3a25cc709d5f8851d4ce931164b58e9989a6c4d8514091d448890fb1cdee814e84ec0416cfa5485717c674e93989bed26af))
(br 87
(batch 7 7 11 0x1294049991d83bfc4f4f7449264fc4067e7585a6c3a87589843ce41792d4ed1485bfd062949b0759193f53c7527a2962b5f99a0c2668741bfd3e024a065a3052a0b66910e59529f4438979a87d52a74999334de2a27e7aff29e54e7a20ca59692d80c4d26fb)
(br 91
(batch 6 6 8 0x23a20d32a50ff4c84ca5c2644b9f626ff81a4c4184751aa720d4af31ee475fe17f3d12b9ebfc3988945c76061062650b31798ad94b7fcf44591b98c744e656799677bcb6269b)
(batch 7 7 10 0x116fb1f6772068f0775289b0a54dbec43bce5a11352a4c9b8eaa42887d608819a48ea353622c819313da6d52bf2367b8f780820cd252a4c23446ca4b22fd069b8189ace40fe42a64a29b046a2cb3d1495a7b3926b1b89832d9d1b8ea95e6a7))))
(br 138
(br 82
(batch 7 7 11 0x1f6af4a84058f6715e209019dd4e272d1662bf7510b63cb43693125b01b492d1e325bad4d5d89ab4112106ad1d89520ce622caeaf7dcf414234abdf62cc4a8f65a18e419a426e26ff1013a5221fcd2fb56cd4ab955908b37484dc4dfe5b4a097602272306424f14f32976071d)
(batch 7 6 10 0xa759a443e8f274a6c405669f0fa2bd1249e522d43eab4a2112a2c4c97883cdefe4b2073d31a4c859fe0b326cfb138184e54589c0c48c063a4753e1061d2ae9f5232914e3e857c1c7fd05122db134056b1d49a047fa5a4041bd8e870c74c4933f8eb459755a40c485137dabab301f506fb59cb4b689322cbaad94880cb4af826d6f137f89b913b3bae03411168994f12eb77fcf4166eb80c9e3a99))
(br 116
(batch 7 6 10 0x2173520f2d1f614eff16e8d9484da53132365a2948d9ac848188d96840a4c29f137d94e8d9ac64528a55985b85b4ad66a514b0b7b840a6c4e91348a4c8994e4ed1759a960725129578a54b44854b231224c9575bd4b13598992bc578a5a373189a6dff1d)
(br 120
(batch 7 7 11 0x3acb7095bad4eff11341d5e20ead46859984458faad15a22d6e1d71357c2c4984f14567072024a9071062bd2e819c95b4152cb429cb38390f08b1bc3589acc05b48a9e1e83baece26c75c1e532502451aa78c8242107438ca35d6a714ab3878a50b345d4af314e256a77f8b310a564f68d8f841a34b387bae021a452893202a54eabc80afe1735)
(br 142
(br 95
(batch 5 7 7 0x9b10215e75488b50f2b34ea4c276eb539368d16e2dd2759936069ae88fa4eb3accddd699)
(br 60
(batch 6 7 10 0x973aab42cea289a4428229aa2751e8755a8c74bd3a931fe116ad53a3412624506c15b89dbac27eebac91390cdc2575175bfd4e4ec49d224db1c4d834ad6a0bacba39cdd6699)
(batch 7 8 10 0x9dadc55e7622e6e2c893244e2b325e5b89ba4cb729ec7bf92c1a68a3054a612ca11a9d3aeb2081d2e7ea53aea231cff095bfd4eeb90853a4c9a9d659c844ed66256b363c0e265d0b3819513cc4b4937989381ace7e126b375853a34758a77fa66422b453e5a53c59b1c969309159a6413aeb53a36266b)))
(batch 7 11 10 0x2a71309b166f789d14758eb878af15e878588131c2cd022cd8f6710b0b37bdc5322ce775389a942a90215481be88b90e8f568b308fa9d0eeb05d599d62fa0c942bcf312b8bacd3a097226eb579175c5669d4991710f450c73f843995234110211ea9106af23e1ed1379a9cca9d0f389889bdd66484419024ec4d5f2d5289b1e612d2117e90c64214a67989d4dc7c095a2bcd0250d3b1375a9d1b35))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region29 : ClosedState 218 (0x2000000000000000000000000089100040000000000000000000000, 0x44000060c4400000000000000000000000) :=
(br 138
(br 91
(batch 6 6 8 0x2ae5f2a6ff17f0b21614b0189a8c095a96068953aac3fe1610157bc48e8f219d62ff898ff156476c61348a2acda792760fb1d9589310c57e8a4989c6e069b)
(br 133
(batch 6 5 9 0x10323a9307d08fa79137fac53644c44cea9b49abc789f6127138e95aa320649481cad362b498c45f6ab)
(br 77
(br 154
(batch 5 5 7 0x348f47d88552889c04af969347c8429a4b311eaf4987547556ad)
(batch 7 6 13 0x3ecff20689c743ed663a5561672f15a13134ab4db292271d499d47f8490eafb1f6ff3683fe72410ea6db289c8fa6d7cac4519474bc97bfc5591b92cedf28ea9401dcf47a4a9c6221c48887f339e4e93a9f23e47c8599f5f7114f91d031819137d89fc0e2240c57c4e3a754981e43aa1c923fcce6d25647847bec89bfd5e519f5623a49f9d2ab28c8da9d4b5f))
(batch 7 6 11 0x1fe2b5f6ab10189a8c28df6254b325a2565640488bee7aeb4f809588badf62b5fe690814b9012051f1d559c412f477d87da8c1e4e657acd3e059a0626eb0b3a9859bae8efb498254d2a2bec7fabc3ed4628e7b12a799ebad56630ff12652bed563ed4628c08157bed4659a7c908b19eaace228c3ed4623d669f04facdd60adafd142cdd7477da4c254a39a5f63e55e095224d33d75aacc727))))
(br 142
(br 128
(br 85
(batch 6 6 11 0x751e68d0a726d034683cd368d909ac2351e578891fc29cd606d1aa3d828d5c90b23e13753a367eeb2562827592c0d363fc93a063fc4dd0dd68d9e84da36427901d6811eabc1027f32a951ea3)
(br 73
(batch 7 7 10 0x9fa6c4bd36f344c8382c88d40d9e26eb136838b32269b79851c9c082b33a95960d7c51855e8b1349d66f375cdc152599754a50c49d66f39f84bde73726e4dc4cea32fb3c4dd6f121642c75a6d5e3ad4eff)
(batch 7 7 11 0xfaa31469711210b44bc4ea9b020e5d40ae54641d662048f1f285a6de60a77fa7a792aa41e8aa375a7c1f53623cba0fa8f49426d663f11e42e4b1724e8f839a241f4c3114d81f4df1f59bcd46a50730e66b4d8a501a974aa23ef32fbac31a3e27e1f2e40b2eb38a74d69b5389d29c40c39e75d640c05138a75d66388a6d7e097c0cc69b11e26e22a524e3d8b3c7d13798731745c4faad9dbad468d)))
(br 120
(batch 6 6 8 0xb6cac93c948f84da944dadc4dace270f17e27229572a38f8a7c84a7877aece42bd1775db452d362a2938bcc6270b0ba0fe5ba6e26ff)
(br 124
(batch 6 6 10 0x2369bdb45b82529b81a9d1b2f0a726d1abf21e15579c466f1f14628d1b0724e8382dd46a514b15731b783aa76529b818f301ac939fdbd370314b79bac798eba2c9e2325)
(batch 7 7 11 0x89a7f4520e1369324aa3126b316e3ae2663054ae656ab2589b0c1c95369311e23d26b30734dadc9085beeb414c64aab3ac0c539364f521558a78390b09eadc829b89bfc29c8d1ad0baa9214d44dade7a2474f24f55075d566b3d8f89d035a256e11e7129681126a54ea8c9fa1e112ab5c89fd9c52d56bad65d6799285bd04a790babce5252429acf626f3))))
(br 146
(br 124
(batch 6 7 9 0xab4d48196f312c215659bce222acb0a5a558bc9c5589f48d66af2ca5965a4cd1122e4ae232731bac146a5758a5a8731819313ae229b)
(br 136
(br 78
(batch 6 6 9 0x11e6dada8ab912d4ade7131d67b8a544c4cf02eb79cd412d51a9499e048fd65d63ce270b1418b95385859a94ab7590b7b851d3747a8c5589331acde727)
(batch 7 7 10 0x53e66102eba3d644aae4c0a1e2cdee24e29f33acaae0259c55d3c2ae5694d1c4dcfde61d080abe664cd6e1e6ab54e4f8914a8989a44d6e2143ae0216575e05e65d9acf4899013cc89935361614add7012ee898a595bce4e555671574717255d06172d))
(batch 7 9 13 0x42c8790f02191c8243d7528d76b2eb0be759330ee872a828c6714619449550245c5588151c2eda089598ab3fc5e7a2dc2772d51c2c499177b9462fa0917059b690b0a287328590ee8740a766aa520e156ad9890f13b2940843d37670ca408818f83f9948187cd54af114a14ab4a6c4da570b7b898a6c2ccea1774da762698a9606e9)))
(br 124
(batch 6 7 9 0x4ac8dc4423d562ad114d96e2cc95d7c3b9663793917236ab136b39da948096e1f7114d89b9d9114064eaf1668f94323cb38789889b2fe372b888bcbec59a57270ab9bc7c55c3e02eb)
(br 128
(batch 7 9 10 0x59c4c13b449354659d0f390b2559133697489913a291311fba893c2d3eb92e849a749b085ccd72ab1132aa8d1a0ab10e1dcb2a332a742e88fa3d468d52cd49a8da226a30c62f24e9f09719e26b73e8a91d64fa8c5990b1f75d1033908f59d0556b92e8b71d7710ab408b444d6e7d13642cfb55ae51a2af130fa2ce1e5bd7c1567f2890228d1b3516e2acb32fc9d4b11)
(batch 6 7 11 0x28c98acf0b759ee14f89cd43ae6b2b04ccd6aba78999ad455792b758ab85a7df614aeb3ec4382971bbc9f56e13667136a559c4de711))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region30 : ClosedState 218 (0x2000000000000000000000000089100000000000000000000000000, 0x44000060c4440000000000000000000000) :=
(br 86
(br 138
(br 91
(batch 7 7 11 0x5a422c635d4dc4c49c28329a7a6e270b0a998c1e52222c835284debb418eace2701216809294cc3c93108b33ac6a611635835944fa3f17ece9b89bfc18e911163ca6e26405135287497589913634aa35059a5c49a2cfa226e94d9d6520f32b2ae4c683138e86512652acc3fd169b58c0c43c8fa572359820cab9bc943ccae06f9)
(br 89
(br 77
(batch 6 5 8 0x21f1357c89abea5025a844297d4ac72564ddf606f5292c9381858cd63e8f0b124cea141588fb9aa5cf2ab)
(batch 7 6 11 0xab0fb49abc0ea45ac556eb1563e55e227011564adf68fbe423caa155f244e12b17598c4283aa4d5e132c707cabd32f13e89344d223ec94c4c44cf995abc1f6832bd262bc3a6c6254ca444c93e96bacc62443793e8513255852bedd20f29989a0c8091f23f617c851cf5d616174cd44f6e21419edeec2f97da3cab270af49894c4c53e26fb08f9d893a08fb9abad6319))
(batch 7 8 12 0x1467d3e444c89d06161bc2cf553791c4d4c28f51897a1c2d823cb67d34a8c5b4a38e8a110e414766b134da9411d163e48ec4c21e075f07fcee270b4da648c89f94d0e0db0b52847c0c899134386f42d4afb51ac47fa161d29b818a50ff43ac41d5094dba4418a29c48343a8df6ab1135282827541a94948ff2a6748e616935794e2947dba556c1)))
(br 142
(br 91
(batch 7 8 12 0x3a9e64af314a59a330320625b132ad66283032062ce265d52c0428ab389852d95fe09b52c4e164952f14a59875166794da02295fe26c4ca961713ae90142e7ef109b4c89314a9b85852939116a589a6c4ad06ab7fba44588b59884cbcd629691156329a4f2f9)
(br 89
(batch 7 7 11 0x24ca512334875126912964af313e2455609f9a9e4ea52bac52bc41e53e1e55613a6b4c82ea4c40d271308f4f89b559e4ea106a30fa0ee7d51a6d4b01256419014883ba9529178fa212246b32503ccb6023ac1e6df5984cd4c61564e55532a448f89f2464aeb15992c9c12ba8cb6022476f84cd4e2117251272f0979e9324f9e4a34dbe424c4caa60ee9)
(br 99
(batch 7 6 11 0x47ca524a79a8c20de62ad8226c969565d1438587dbba8d4b0108d59d164d95626c4887f52bce02294ab7f81dc3bc7d4aa31362448b12245e1c4d9fd4b1385bc44d8ab7fba4565e628e12136a5818ab29497a4b0380a3ef9)
(batch 7 8 11 0x1069f0759a8899ace21d23985a4c458714988352a9c2a2754f427d1e43e7af93c83fa9d0b74aac55a0e28c3aa4aab819290ab46c65e6052c0d36a7097081a3ceac14f4f2ab09f3c810d060ef773f8c425a8f859f54aa3808ab1568d11a5590b51a95e2b9))))
(br 124
(batch 7 7 9 0x52c5c8dc0c798439155647d621468f26d4b091092123fa9dd640c8b91721247c7d0eeb55b0452895863b49774f6b3278ba0e2c44f98c4dc0c9da3eeb0912b852c8d2741bce12b309ba6e063cc58b1c94aae12b7)
(batch 7 9 11 0x15514259bcc26d665bbdc5a41d556b92cdd631c50dd42157283798558ab85966eb05593d6606daea458ef3aca944d84dadc4dacc59d1dee142a518e295675d059994db2979ac497a1e8b8a2172eb23f0b9a90b2bc5998f6d16e690fe13e7f518a3288ab12aa320ae45b8eb598b3348a310b1f5c8be830109b43d6e41c5bd9c5191f80820a142ac927f87ae54af1))))
(br 82
(br 138
(br 91
(batch 7 7 11 0x13b1414dc4c2769b89c2c0bb2d59c59d4626cb3ababf1d89c0412f1d06745ac626ff11651956f92aa48602212837489894e8b0fa74a6e5626e53a2c9b899472768ed1463c4c06551d4f3b3997b638e955d9ca093b2ae7a3ecdd6703)
(batch 7 8 10 0x444db0b24c7da8c0ce959683aa42954daac3ed561f6ab3f91124c749417dabc7daae16c111e20c1cc837da3d5e4dc8f42880d1440657818e88f2bc586ca594c887b61bf82db8a8e5a3e47d85f81d1c89855c0e8e4310a93051c747a404a326cd4809425188549d7d36b3))
(br 91
(batch 7 9 11 0x9926e85a2ca793381d0440e830101a662754d8a898f5d40498c2de6f10f359885a2c8d166f18993c405661597996640cf3c28a7206b3bac06420ff212068b0deb314322d0659bc6265d2123cc788f53640cf35992113216d6759c0c81a16f3808f903bcfe030b12d9f859c0522f38f826e659094b96bcc4193179bc44dc99bbc0626a30b38988311345a6c41aae162168b090aab2b41aadfee9)
(br 89
(batch 7 6 15 0x3cc80cacc5879c068a2f0690d2a304aedb4ba88999689913313a0921504b280ef7589d9e834b1161e3754491f512d87b1472f99d565d8088fbcc8189ec0e264065a5d05b4ca5a23d16a38888992ba3c1dd2a91e62be6726602789d205f1f11f0cca2770405e67b8f9bd469b)
(batch 7 8 10 0x506262164dc4dfe44de644c89bfc518514dc2de242c9b0fb1313679cfe02a9080bccee47847bad5e3cd2720274cac95a3d563fc838ba40626eb0a2f353b041fd3607b4e936f35388d11a234bb2b559171071312d839171373f25b0785c048393a25c1dcfe9d80925196130309d8990120222501a890d524fd131e31f4dbcd46b9))))
(batch 0 2 0 0x0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region31 : ClosedState 218 (0x2000000000000000000000400009100080000400000000000000000, 0x4000086080400000000000000000000000) :=
(br 137
(br 159
(br 142
(batch 7 6 12 0x3c6673d1832d1fa9ec647193723f2d137337484d9c4a908326d8e990f64da95e3592368f84cd2c6bace8fe2cc590ba58de5a09b2cf9bd0c2d1f9d85ec775fd36e91ff3715d9d874dd6bf6799d04978e39e85d426ecf7b7895f8dcbc4c8977f899789fb331e3233584dac491bcc2d536f11b91911b62d3c78952b2db67751)
(br 121
(batch 6 6 7 0x48c8f8afc9e03112da3c5378f8890db65132584db5d93d04af888bf45d89928761b2bc6473d0da718a0944ee5054227656c7e9b4b9112232313d888bb80d7c38e02294afc0511abd84fb2d)
(batch 7 7 9 0x8fa7a1619da6e5a09154976e2f1246b392d6392d14244c5d23b8909c6bd49e84da065a57421477c8cf426576265372d788978a596825d6b194b44f6771c048f94628dd227aa125a99789230a33585c9188c9189c0f9d428d23358509467b1e228e5abb2382b3bd7dc6d7)))
(br 129
(batch 5 8 8 0x3a5292da475ea4bc546da22daf29748e935ed2a5252285aec1)
(br 139
(batch 6 7 8 0x2466b0a930616930a51adae4cca51e24cdc75b80a8c3c4aa1fee3438fd0fe6f3e8771e26b12d35a649e8a1cda0c3c4a2a391982bb)
(br 174
(br 99
(batch 5 5 6 0x6b56c4d9c60f4bba2de6a50a5106a179b043cd164ec3b84f3e9457723)
(br 69
(batch 6 6 9 0x711fc9189bdb653092daa79263066e1f44dcdd032d21e4b50f40ba415228f167d91bf44d816e1c9191874ca4a5e5c4dcbd4af1)
(batch 7 6 10 0xff246fd3c4475d2143237e9332948e91d74a6dfe788b49983f65f4111333a8982652124dc87cbe8228af32c323136c1948c129e6b8ea041332d6b9093fc164ce42a6d4a26c52936f360d9c9689bbcd4a15284dee4614a5178879a6c4b54a2ee46f1246a297b4dc52ccea2e3168e31d2718a578906510fa6b4087b08696c8c1772779b04ca77)))
(batch 6 7 8 0x25f41152418d72d0bb9684bd772d3793c798f3ada5c28a84ca5160564ccff279edc62132947536a512d5653649de6c1)))))
(br 128
(br 113
(batch 7 7 10 0xfa1f1410fb17998894fe42ff09b8d91b0a338cfd12d7044c5e665347d90aa43382ac84fe4852e26f1b6b84bccc19c914dc6d170551184d1f25d091149543e1ac5d08a7c6b92f489de3a9925a35e364bc1f677338b844a8c48946592a253c738d93b0ff2da69763aa5)
(br 121
(batch 7 6 11 0x14655b5c3c45a1c46b55a6c558ab6b86b474304ce25cea2648eb04d6ab4d914558936b8c50dea54da040b693216836b8832ed4e3350b03c8ac2f228909ac8eff26e1bc5b133a79ae7e1031d282517cc6d369f13f23a9dc866e35e1635c475377c8811374f80e7e9b8da2c155521276b88b4c8ff0ff8ec85367360841ac68b0591367e9b52853c6c47e6e0ad1f14b718d9cc52a05f277)
(batch 6 7 8 0x43c7fbc45385d448a71524ca25e226c4dad426ce6997c844c5c45a2ef927e4d91744bc5571b24e3363647c66c6e5a08b30c84296871d13b8e92db3c7de30b)))
(br 143
(br 83
(batch 5 5 6 0x46c91a361528726de6770978bfc1a6d021fc16e86871fa79a6d5703)
(br 155
(batch 6 7 9 0x1dd4a19c6c971c638cb6a313b0d79fbc499a36f97188da04162269cece7779826be4848c725d1c2d94346ce6f381a6c3987f718d7448819fc819cd7e3e43abccc71ea0eacd79c0d36ab)
(batch 7 6 11 0x1ccf579a6c1cdae282d750885b1d36ab01ae46a15598ea31e61f28ca464e2362ede72d7a84c929252f34d9dc91c5dae4d15635c5592d3617385cb4969855565343182132aac76a33316208aab4ccf5f228c5590b4dc0c16af14d807d2e9b55bcc5a84d12cc5488c58489b16aab6bb8e7e0f34bb8c51c2c4b8f53a56a60aae463e43bb5c1f5ae2d4a33cdeb2d1e63cd463e43e58e9b55b36b671)))
(br 140
(br 113
(batch 7 8 11 0x26c25ce61424f50f23418642a49f9187b177559f9f43f66e3de52246fd0470f722a9e7e6d5084dc0d8a91047106a7368ff6282d5ff2948cfad70ff9f848cf462a5e6e45c418c548cfc106731b54262cde47090a33d9099b8ff5a87e9ec425d25acfc53c8d631d)
(batch 7 7 9 0x13f2ec5dc5c6b891b34d79bc0c26d098584d909a3d0e06f71fa5362e18253eba9b2470985937073083a3a466f0912304226d8291948c11833b9bb5e06e9156425464242fa454e17d096b89ba0c5396309908833fc41b5e0609bc0e86b14b8c52448189be4e122433b242206c527cddfe9b0e2574e620d4208181ca48189f3726f774db5d82f3))
(br 122
(br 155
(batch 7 7 10 0x4862e0e7231122f2b623a8b91be4399af178daac4864621329099b0c86aa4868a25f2146c8dcfc2c4e2f9b6941a6836b5c919518d9cc8d91b91aae7b0315627f278e8ab9188b8d8ab23a53242486375b53891a2c4c945219f2ab14b9388b91a8c2428e91da6d2cb640d565d41887c7455a061cc1ca3a4f7fc84408c5498735884288549a047327c6d36f3)
(batch 7 6 11 0x48d1b1738183a6468307b48a8406b4197e469955afc3fec245d562ad1d25296c8de622c919ce0613ef345cb9c0e36d710f13b539294b5f31b558968ab93be42c63a10665204d73f23a27b2306b55c9df2a779d3c3b8a5132893285184a5f24bb6c7448de68dcb4e240c9fab72341820c73498b120d17030a105521a65f2ab5f90f2424fe3a4851db692941c0c1f30338c6d3743))
(br 116
(batch 7 9 9 0x4cd271af294b425d0945dc656455667292524a5836d1419989fcce528385c74458fda58d78b88bd0c2467321f5d94b5e064bd232671d40c3ea4635824cb28355c5dc73d155bd93d8b92307f27aac8e94d9684b4be892b66ba0d57177183fd4aab0a535e531125f171561feab41c8e0737)
(br 155
(batch 7 9 10 0x7f51b5c509e6a51034b8a128c3ccfa97398799f5265b0f92684b54b173ccb88a184be4fe27e474a17cc25271b1068e8ff8b8418f3889943f87f975066d528931fe836baac7f8ff8184b9299fbfe422664cbfe3a12242cfc4f45ac767ef10992d4918ebe6369b)
(batch 6 7 8 0x1291ef2f21225ad77c9ff17206788f14b6e71b12f4d932798a8cbc266a3337f95f2072f2065285af12914cccdf31d1e62bf513c51b8e88dbcc9f87b8dbc5ae2be616d21e73fbb93f7e93f7bd45ff23))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region32 : ClosedState 218 (0x2000000000000000000000400009140080000000000000000000000, 0x4000086080400000400000000000000000) :=
(br 121
(br 137
(batch 7 6 10 0x13658ca44de3a92bf459c9c545fa6165a4a44cbf42658f2d0789b06726d667921e205464da5d6225b2985d748f9271254dc6cda46c4ba4c41aa566404a8bf49bc6e3a24c9b03a8da814d9252cd26790be474d64da5d6224c519be173f)
(br 143
(batch 7 7 10 0x1126b099359bc3ea5c224de0df372052eb316a216820893acdc318637c9e424652123039b9bc48a5ce618c58bdc8d8a52a9ee6f0b28784c90af99b9e5029b08112930be606244488ac5a83a99c26979f8970ea3fa4566ab)
(br 128
(batch 6 6 8 0x2671d49c858a50b596be42967e1f5f3378da6c46c0c71b4dad5124ec55c9c96c2c448ab9fc6d4ad723a1d4915589127c529bc93aae36b3)
(br 146
(batch 7 6 11 0x1948b0489663aab1560ab52c2ece1571b9f8a5a18add74bb86f2ae7f1b07958c0e6e9b09b58848a0e461029b10a4a52226f0340a0d4ad7116206919489122d29408a96388d9ac22265ae88e996064b0932d85558a6c229229f3c8a881e4fa9444aa4de43c458935489348c7556b3)
(batch 6 6 7 0x2c51b1f294c8c5052213f0f1f32341acc49e422ae4648c5492348a0d6621f214dd0c2d4fa1bd122072112d7c8ab49c6d364844da7c4b61e27f2991be50737)))))
(br 122
(batch 7 6 10 0x4b4f7287290918792d43df2ab08b5489f2a4de11693be5571b0b118f414d89fcbc49d22136b544d0603130a1cbc58c8e421566bc7c266aa9093b5549dd86473744e5220447d362eca50f0b59f85aa0562d7928a313640a2426cdeb11125848fd55f299226157258b84d9bcab8fa468303)
(br 123
(batch 5 5 7 0xb3a6c1cd37190929f2734da8f0323247e524bc4952341ca606116a923e24517939e636b3)
(br 124
(batch 7 7 11 0x949cc115309b66e4765e85c0c47437d1d3685a8c9492f8d894c0e3ab31022054a14e6d0fe790a338936814c8a0994398c23294a48d414a4835548aac174f2215275288129491123175591b4cc8fc9c52cb61701)
(batch 7 7 10 0x26f172470b1624dc9ba05220d7b793f8e92f1236f87ace83032768b959112aa8ab92c76062772585c7c122b38b93750445c8c9b853bfc59aacba910938e84d9ccdeb181c6424aaeace8209132d04ff6b82463292d4455e6e4ce321376792d063b13)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region33 : ClosedState 218 (0x2000000000000000000000400009100080400000000000000000000, 0x40000860c0400000400000000000000000) :=
(br 62
(br 65
(batch 7 7 10 0xf604a8b2e9642f8b33992e990e30928b13645c0d022f1427b8875495e2bce60492ca6c3db8d2e4a511459d438c733a81db8d32202859cc475fe2273f8581902a2f8acf6e32c81ee2297216128922d8094b24937a8c319113691124a2d024d0c60c68b329c62270b5081dc2d327f)
(br 55
(batch 7 7 11 0x4b9b4599d23dcf31f2d7718f4718d7ad97c51851a656611ba8cb48784d9ee5b2926c7c578855982f5189f46c1f2b34c92e5b16a23e94c0dea28c4f79a6c9a2bb1d3cd1b0853f89f79acc8d8ce4ba6c773707f7ca161cc6579885c748aa3b1723a4dc16cbab38b8992167f1b71c0431cbe28451a649fa256628c51a36494d89b7488d92c4c8964dc2de64741650951bcc8e8fe42c05c713)
(br 75
(batch 5 5 7 0x8126be5e618f1f0ce3aba4f389a6c1d43a964f91ee5b4d874c4c44e5a8ec04f6e3)
(br 80
(batch 6 6 7 0x7992c4b5f31b0614f84b1e71b9b9344489f429ec3f836c6c798f3236f52fd550ab31f2398490e61b63e4d44d6a1f26106730d550a9b)
(batch 7 9 10 0x928105f57a242033d428e9449ec3d4d7408809841650b23a248fa15c6a30ee3983e5e7290673d9249a12926d74908ec18cb674b8c164ce735887307b0f98c18cb247492674490b092e31fe888823e55f080b8cef7319c6c7a89e91f9b87c7c83912e7e477999c888e380bdcc29b)))))
(br 54
(br 142
(batch 7 7 11 0x166730ee7f1c6970f607c96d5673538e324a71aac3cc5955a9d06106282f5106f155934399032ad0607a9d6691079d65561eaab07c90cb22ac2196492830e60fc4b2c82ebcc09482f555a9e7a20c16506f5106081d0e535592a26f30732c8de245e2b33ba2c3384b134718ea38c965941959408f508141a9c788d73bc2d169b)
(br 150
(batch 6 7 9 0x71bdc7bc2c5043da46ab2268dacdeb0f15644c7f788a10fe28506377cb5c4ecb5136accfe261364f11655c864a00e5033f26a5c40a85621fc3f8874d925418ddf2f3)
(br 158
(batch 7 6 10 0x212f5226f31061d33b20d360baa1116b15989b47c4d89b9bbe5e673246a091b4d9e620c87a6dd20a2f389bfc2361231f819edea1fc43a9c29e3e213297988329e46f52064cde7257caac48c91a85fea387b1ee390f9509844ec9620d093d9344bc99c8dfe7cd543e6134748850966853e5e627e550917491f48df31546daee3)
(br 166
(batch 6 5 11 0x40c7191b26a445988ab8daf2f03a5af898f828f6f9fb5c58c9dc0dc6e9206f5123418b3a3bde4a7b166222e3136d77488fc444d9432579ac48a8f38f850e12e91435589b1c74384bce4b0b)
(br 146
(br 77
(batch 6 7 9 0x7bc0d132870f1f27bc2c608f9638593050642c8331d0a2c45890420d6a6395659b492c2d5d279c446096a25259305060de591064bc425145821a847adb50a77)
(batch 7 7 11 0x108c728879ca6dab316649d5683085934820f6772168371820c4198a2f749e27b59820a843d9064d12339a9d56910f61e6f95587b3b885ca499b8c1654e245aeab41a1c1bcb22b34341879c4d4e1f343086b32763c4a1d7efaa70f88388878a53131070327e85bccee8b))
(batch 7 7 9 0x2225b6272f167271ea49c789eb5548a1f1f22a48dc642493909b799c78937305e7551e63ccbe3ce6e21cb153e163e21e4cd3bacdb413b45ba61e06f84cede78589ca47889b42de61eeb326e5bcef033cdeb21))))))
(br 46
(br 142
(br 68
(batch 7 6 10 0xce4979a2c3d9e63abc41d616e314d1162a476b378844cf6910f6249fdc66f10390896b8c1fdc66f11f2498d166125475d1ebc6a240ce9216e30f6939bc3f87b59913117bcc5546f1a09941bdc61fc7523e6fa088fd44378718fe61bed64121fc4e38c248fe65116751ea22dd2244ea549bc4210b13d0448d419dbd485ba48493b3f90151b8cf6ab)
(batch 7 7 9 0x590611e70b3ba2c3c4ee2065f0e6773f8a3252f510bacc04858f145e24328f345896c06176f1e640c575e60f7ac850699057515a09fcca1411093459019934f607a20cf4fe5f55871994670cc749cd4e216ab1943291607a9c71807acde62c9350691))
(br 150
(batch 7 7 10 0x1cc20c45867418960222c731ea2270b28a0c8620cfe990ce5489fc06d244c7aaaeb20ce78db45595489aa68206f9dc047a8f32370171a7c7a941809ee9a5643f883518899eea23d1425513b1067ad447a212832abdc598599bcca4ed56a992889bc4f70fe216d7b7be53289)
(br 158
(batch 7 7 11 0x2f8ee7f156831172f1c6f90f63f8b2538276e3999cc23e211c6f928315269ed4238d06910610f6594f8e33b899132773793b0777180ea9d32b303b719ed4212379bfc40626203131f323adb8d06850f6264de22dfe11f81ba55689)
(batch 7 9 10 0x7aa17510339eb5da8a44428b32247895285b49443a5019d9171333de475d4f850cec38e1246daf4385d647f8b311685c05e250c10620d0a5bbbc94a1a3f0b79c845c6020b8a26370178871c25d31506bacc4ed3759c05e21d2d7818d785844c949288951c048bbfc1233b9f8898db5dc741))))
(br 38
(br 142
(br 68
(batch 7 6 10 0x1cc37aac911568b2b222d6643c91d65561728214ef5287250f5938e99ed041ec4230831cf43a1844944e5f1bd65560e6e324a3a48986e168b031ac87e0ed67109fcde4f0e60c71312cb6d06ba1243288b408fc398213292d061942f901a2b8c3d8f3bcb5d56a3)
(br 64
(batch 7 6 11 0xf65555a44399163cc8b379644882145c6f51994459320e69122d56a718e38d094b90113e27d645352f7f308730e60e339aa34d8fa5c7193f206738f9bd469b0734f8599cd221370b1365508e40c6659074955666f0f32d8f191995468305f2d8a310b8f96c12a12834885b07e550a30d9bd3e77)
(batch 7 6 11 0x7705525a46830633987b3b81f03a443253daac18dc6105e6832a8b314626647b1a0c08e25159dc1d2a7398ee63033598a3419ecb21dc5143bd45f2630e62992cca911221fd064d89126c6a0fe79a445593e839388b116910962a9bc45a0cee75)))
(br 150
(br 68
(batch 6 7 8 0x459cc398df6d07371d0455841b8d5e1ecab3fa1c89a2e166f56b9e607f79c946e19c6f4f93c7b8d778889d04718e32f8e33b8f31c741329567e226f53c62ea3)
(batch 7 6 9 0x22622cee246f544d061fc898ab92a1d426504f9cdc626416499519bcee1bc379469f0399bcb28b5989dc2c79956c1079cfcdea31011e73744cde8b101898633e5e6974d9011564ba1c789c61ce161cc4bc046e0e6f74f8cc4f8659f9131163cd3f5b59a8d0681))
(batch 7 8 10 0xee495420e33da8429ce63bccc3983199df248c0c9476f3da0cb21e656c2c8edc6830fe20cf6ab2aa442a2f5279233a51b28af939846dea9b0a2f37f92349481ba41d92527be556890f61e6a11169937841833c4d36f510128962f37f89b13626e3ea10663cd368339837ac4398a13792c2026f59c6c929015a82c944e69b09193df248c81be4764bd33809edc685)))
(br 30
(br 142
(br 68
(batch 7 7 9 0x7318417d5e490ab3d87e1846525c94238be0aa4b07e7332a644f8a0925ea037996a2f14c8551e3410757985f205e3519293c489452662faacaa146f103d995473327e2ac8ba0c55abe66e32667193378c2e82055aca4442c672a9fe12e9)
(br 72
(batch 6 6 9 0xa3236e3146650848ccc202dbc55e61519bc0b20b2632d9cd56a72820b6771fcaa1d21d259539cc2a8ca7f55acc31837904fe06f518458a42c19a9c379fcca1ec0caab31a9cb283)
(batch 7 7 11 0x3a49704b1c84b21a8c3a482264fe0ab27d52291d24b905067503ce4aa72c878c9485a8c184366f16cee0752dc941d2750dc2d064b8a702d99546830a3329dd321eaab1517a9d2c105903819964c2970de3085521a8d3681)))
(batch 6 8 9 0x44c4c83293e7716730a6c6a2cc39a0c7998e20d469b0f3589139994341a5cb2810ab0b3378593daa40ec599942494cde2cd567f27825acc1cc3292e16194213da0c202e33d84b8baad4689))
(batch 0 2 0 0x0))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region34 : ClosedState 218 (0x2000000000000000000000400009100080000000000000000000000, 0x40000860c0400400400000000000000000) :=
(br 90
(br 46
(br 73
(batch 6 6 10 0x226830ce5586750a0453a14508c11e71d538a103586b8da05e6a77a9cc1e30b89833b04f97aa1c216c5418f2af13e4045fbd5f213ee304f146e39fc4cf67d)
(batch 7 6 10 0x3ea0479aac38bc43e8405c6796b8f13ddea851131e678b5d460ee3e4e6bb21c3c5ae1ea271ea775d9ec799ea1e5aea342878b5c062159edaee30fa6b91921d0b81bcc3e87a9cc1d9f4a642c3e9edaebb41a84719ea1ec719dc39a9c20cf5ae1ec518f6d73e8bb146d72a2474a6c54e60d6435791707b9fc6c3c69b156bb8d02182f32167c840616d73db8d069f))
(br 64
(br 62
(batch 6 7 11 0x9705191e0227caa25cdb2d071a4cbf4d11322622ae344e9f5d94844e02e33ce5a1f23cdea8ed4425de63fdef19a69240a3719ed3e1d52e7114624c80a7de711)
(batch 7 7 10 0x7725c38d5e9309bdc5e654571675ea544a8bd5824507327899d454605b21d4439a9d3e551462da11bb6c96a2554f9031574314646d3ed714614ef34f9034b86b29d26f5398e30b64b8e324c970ea0c1ad260f538954a69854689578f420e3a0768703855a1c2a17c5da243e5772750857b8cab4b90323a46df2f30e32f9ea7314e44cd6871063e4838eabd266d))
(br 40
(br 62
(batch 7 6 10 0x26c5c5017a9e73d1367ad3424c79cf4be10a7b27dae4f47b9d3110eeaeca431a5290a9a2d1212431b7a889798ed36ff20235c4dc7de63fc26daf0342dd224c2c47c95536f31218d89b2aaedea7323e406363a44dc067625d1548490897c567b017f89f48451a247491b4567a4869a9b6b8645d24b5e72912e14699ab33d42c0626e3)
(batch 6 6 9 0x2d30142842a7c26ca142d14823c41ed4e076874da25ea079448b43c8f93d51273969344389b10b4ddd221449c95e6a122654bc6b224c49889926591c5368510a10a9b3d8771e67349a85ea6d))
(br 58
(batch 7 7 11 0x79c94789ec3fde63cca0bfdc6286b2411ee3cce985874c947fdb4834d2521c69b1e61edc69738899aa3191064d90f7f90389ca5d225c80bdc9484644bca6d21f38b8eba0f73dc646451f79c4412f19719191124dc54cee9a69f41c4fa26c771e51204b4d9f62a5341f536777f8a913c2ad374112e44eae50c1f6db3fac919a687913c4dbfefe61127277984da25e31d)
(batch 7 7 12 0x454448a136cb40a89269af544c744f8f5498f310ed71dc3d8f29b10a061499ecfa48c49c0dd21266d798ec8e89b10e1d3134d9ec1e73f89a4cfa2d7f8851233d9f42a83da6cfae923a4764a1f5eaf90c64389b10f1f0faf57c92ef33987103ccf94dc74da931ae851d2475f21d2d71f31d3d91327c57d34e94984f9c41edfe6113e24c823d429f5c6b1)))))
(br 98
(br 76
(br 62
(batch 7 6 12 0x6546c908f740566790be35a5c74848acdea28cb3378d727a74a03133c92e33083748833f409799bfe7ae3a8891bd64240ca329e48c544d92348acc9719929203791d21fcde89096638a3a5a5c7a9c63f494bd606b307c74898e98a8fd1d313454be28d130b1c628e46598a8cf44dcdcde38d2e9f)
(br 46
(batch 6 8 8 0x106bb28c419fc3ce02106bb7189324e81a0c599bdea7327a7a98da0a16871ea1ea835183d033cfd02550bb1bdeb214488daec2028340d1b8ebcd82d7)
(br 38
(batch 7 7 11 0x3ccd713759045cbcca25c8b40bd4136ff718d78f8accb44bc764fe9f4189bf41950625d02116408771168379b05ae1fa790c13ca0c3cc358ef4f3ca053630b89027e5f639e6021fdd35912e25cfe44c93bd583411fa3048380d45231d)
(batch 7 8 12 0x35c3c80be91209bc2f85f939e426c7f4893f41841cfc1be7e073c9546b8b348995e650448a5255122a0995d31d0e313648c4e821c737073176671ea263a23b5106bc76a22cc89a0c4ca891523a8ba0cdcca2cc1e5060ed225f07f26d2241067031749cd0689089c76a37d12201ddb68313419943793d888195473f226b3a087420d2207f7fa27418a91d0f29b10249d234159834aafd))))
(br 68
(br 46
(batch 7 6 10 0x1e43390b36a0c4587991c40ebe7b9e6837191378a8c0daf54986d03c97cf62465541b5d763c479a1c3f5c678b5d4620c38daea31c63c4f53d8e313d1193d2ae0d06bb57a8438d5e216e31f4de38c71abd069f)
(br 58
(batch 6 7 10 0x142771e30b05f05f26d2229a080a64a9185d34536227d23e38c4d92313a08af1cc26cc6e317e26cf2f192bf47983c95e9b71889ccc4d8a0bf55e26d2ee30794dcdc6a1ea931069f93841a7cef1d)
(batch 7 7 10 0x8e8b4ac8654745a5505084dbcdeb412281faaf50956166d1e63ce9a7e9138e871cb41863b59749371d225e272d889f444ca315e9f27a1cc12d4dc4d06e3acbf4aa27c51a5c1fad75197c9f95974a221e7119ec4cfa51)))
(br 72
(br 58
(batch 7 7 10 0x3c54277020a4d4278c2c7a9250539fa6de27b24e9b8a12661ea9b798d6821e2a10f16ba6e4b4d0e912f5d949f489891c4c4da26e309a17eca27e9a44cf3a0cde3226c14d36451c67b0f63bc8c1e536b392bf43c93e2fc8195d0d4f2b34d87b2269b13626e064b15e137aca9a414d9852f1d)
(br 62
(batch 5 7 8 0x9d9234cee212e41e469aa8c649491649d154753e071c54c3192b31d11504ca55ee9)
(br 54
(batch 7 8 10 0x9b032f314f27074b0536538a709e42e260f189906d29b928f358682351e26044bdfeb8d563224a0df3f22a6c53c9e82fd15e24c41aed4e0f320c944be322d319269841e3252780ee7f4142c465fe531ee619d8d5374d)
(batch 6 8 9 0x2bc305365f95417d0316da8b05ea016e32c14d9e5e629a2ce535d15e42e4f59749348c84bc76a21518ca9c970686f113a8829cf3519284face820d2a89bc743cc94a08334192e3b09f59c5c9afd))))
(br 46
(batch 6 7 9 0x5042ec4b4d115a08770e3579b67a1199f9d42bdc66d8487502fc4d766d7aa0c518f32ecda183090c153bd4e612978c4c3ca8c8c8909b5eac16ba4c3d8732bca08f632a8dfa2bc790d7859d69a87)
(batch 7 7 11 0x3f4418970e319a0cf61ea330ee0ee2d9ec364118e1dc8312c63d3c369b0ee2ecf673499b422a5f2a87aa4c789e644dea44e9e9b1764fd2727368b6955fa811021e2931070985824e4a35106773d94128278c2c789ea7ba68b6c4c6388391c949ba2e554af9fc65fa75)))))
(br 66
(br 122
(br 54
(batch 7 7 11 0x8b20c5050241a6c4d85544341638b0be49dc24297038fd069a0e65115d97891d2c8a7b252575765d9e84dd04750e607e73419743a31c639048dd342267b5d88dd34a0a5e94cf5665d206daa107fc0eba948f19e9297c91f15dc4cdc47e7af323e3c4499ec4e8299129488a20486375594ace5ea9)
(batch 7 7 11 0x3cd3e8312eb11661ac973c4764049fbc431bfc929909bc0e3e2ec63a0cf19289324441a7c115761cd663febe4a49f976ff41844acde2a1089c9e820048ed064148a667a5d13791859bcca18f39bc8e422c69a2847b13244c41da6522c6a2ff046caa9f3f86b2e84dbe5322cca108299589ce7a7d))
(br 76
(batch 6 7 8 0x48d1513f25f117fcf406f7ccf5af1f22210f45a091507fd061f2fb68a8cfc9784bd45c6788ec4993625ea287b51109267b13)
(br 80
(batch 7 7 11 0x4f43fe7b15266b0a8a0a2d79e871d16131f2120551c63b43ac5093c67a4549fc9cb689b5761f2fa0c4c819412ba48ea309798a0a6d8e07b89d45e3250ba1f43ebce2627c8f91397b8dae48d2713771c549791791d443d92f4dcfc174fa7912371bddfe1af512262cecef313b9bb8c4de8a2ef4625ebbae97d1c7899fc8e1319)
(batch 6 6 6 0x12624cdb091462ecd6870f21e52638d3e7d08b3fe3222cbf3fd0e1dc8917e290ff3d9197b97522a9))))
(br 80
(batch 6 8 9 0xe928a97891bce6e166f303926e3139c8ceb2113741d348185140cf622729163517f8f91f25f0417c8ba251362a25d4187ca66aa5539cf49f91ba8879c6df32d)
(batch 7 7 10 0x599fc2cce69b10e28c734d9bc459210f3389d31d3aaa43f828d268d97cca4a41dd22a3408f32261ade6a312339896c4e52b34b83ce8a4f051cbe3a6517643de64ed378d9cc46e0226c9ec742aac6261229b9bd7c8985b22625a55a2a8d6644c39b5c5897d77273789bc849ba5cb3097909669f21e2532d7989b81be50699)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region35 : ClosedState 218 (0x2000000000000000000000006009100080000000000000000000000, 0x4400086080400000000000000000000000) :=
(br 90
(br 124
(batch 6 7 9 0x2248da092d2728ea8e6f1f07396c6c2ad374d94b8e892a6e370308ecdc5055628cfa50cb5de26ea341c5ca09374184dd36cd77a3b0f)
(br 128
(batch 5 5 6 0x8d860a96431d093a8eaa4eea32d11217c4ba350341)
(batch 7 6 11 0x55855b5e6f2109311b2394c6c9b9ae2346ba0cba13d909c5631d0898e851a2523106a514221ca53eac4ca11b4115190a37290632367209bb39f6431d7f86b08d284d68328d03132820fab1306422b226e3f3f12691c6e524842ad4a4b927291554ae43232424088fcfd1b418ec0c8ba72a0845ea2a592853112ab48c4dac426cabaca964229c55a3460a6c539065d1764dc4c4dac63b0f)))
(br 85
(br 102
(batch 6 6 9 0x25c22e464841ccd697a0a348d841c8e06a920246c283518fa37039488bca446e73017ca44235f223e87be52243d0699)
(br 70
(batch 7 7 11 0x1164d96422cda398a1538a511ca141974a0825b172f9fd4222422f412f89e7f09722f417f8897c9b53240484c8e426b21e10935bbe8629c949b448a8436a967a206a1c8c4587f50d0642871ae1cc7a04b5f26b2ac5c4f4c86b5487f1027311f8b9ad4222f230a935b5c349173286914a739e838964a190cdd06a3)
(batch 6 8 7 0x1172907f1ec7422e524dc10df487cb63a5d25a48c6536a1c22e6e1a47cd6c34b5d1235c2e87b372127ccb506a3)))
(br 80
(batch 7 8 11 0xadcf48bc24ad8ae8f95712e8fdc5de49d4b2062f1325625652ace2e11b4108da0d6c54ca626c7090ca6271b13d968812ee2623e5b818bb20c95a04599769595e1244c44e56837f8ff2067cace372305296d665d822e859891390d05fe25ab13e6370f0912c51a2c458bbc25cbf133e8570ec40e560ac3b89975064d9032128ba765b08940a6d4737)
(br 75
(batch 7 7 11 0x2651a9bc7d092564dd2b7c8991327d7ec5c9ba7e2cc46d06ae55e9650452a578b4fd3707d54ca6722643f8d62a55f46c75131312b41884ced663f509022a157313089a64fa21572b31328486918251a64fa1722f28c4a6269942a0cd60e243c8441c248ebfcbd8aba979735c4d17230de2d8855c8874185895c4394c831723eacd162e490a1c5285933a7146ac5370f)
(br 70
(batch 7 8 12 0x2124088bbe6526b1de212cd9582f8866295317089aa4a38bd2c2650a3fd2d54cacd683032a64a389889aa4ee0f9349ad4ebb0b1849132154a17489a64a736820d4a26ea6e254f09090caeab0313fb292921365a78a1d96af1328a2c485527789e9dcff539230a5247653b91d4dca6ef26e62a9d1623b370a590a2d0619a7310aa504ccb59a122cd40be5370f)
(batch 5 6 9 0x912643e98e2642ca653fe3aa50c54c8594cb1d52c4cba8b0f9a390e9b))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region36 : ClosedState 218 (0x2000000000000000000000002009100080000000000000000000000, 0x4404086080400000000000000000000000) :=
(br 126
(br 98
(batch 5 7 8 0x4c506ef051cdd129690f10b1dc4e62a1045d74c75988b136134d2911de918c759c3d071d13311)
(br 66
(br 146
(batch 4 5 6 0x53a2c43a8422e51e13373c542f9)
(br 162
(batch 6 6 9 0x1131630907d106cd4c834966655cc444f5de29cb98f895d56128d17228c519ac8f9451a04535a96f7226ad172318b61728bc8cd6b14bc6498a32f1)
(batch 7 6 9 0x84a232712b5045c846ae6e33d88c8c06aa191835d074d26e25c4da367ab98884ae12a109f50acc5c8b92d87fc8cd69758c643c50f938858a3be61f3127b118f8ef23f0342422dde4f67e84c4646026cf28d5cc4477923a684bb8c17ce6a77f82fa34a3099c8cd6975cac63355)))
(br 70
(br 58
(batch 7 6 9 0x2b487020c6f418e83be831d4cb340ff8ca6d2e12e871524b9474582646b11113991119d522574123af111d5689b58c652e25c8986b8cd043e99a4c87d58c443e8b12f95dbc87fb36ab1d91d1415250caeaa444508a1222a99fc9c669331d44899c6426e332b034aa6327d4b8ef44c39cac3365755119a093ea114203c58d548a1decd4f9f64765)
(batch 7 7 11 0x7fa64f911d4c9f2f109f4591d5691d11626a1c7d2233d4c87322ca708997cfaa358c8c156445f2d751806f418eaa59a12319122a925a2a63249c4b4d24cde6266b1460a9a0a252e19ab9045359f4519565f1fe5e6268991c740674bc4cfa1072366848e2687113359139c9f532041b3646a911f66aad731102ad9b1748be68a65))
(br 86
(batch 7 6 11 0xcd12e7d0ab3c891154db2512e0b35108b4dc94789239f84b9e6a2117238cd96261368310149aac348efaa9371a49697669d444e5a43c78d166222c55cac24497a2c4c10faa9e4eacd8ea644390345821d36593a831d0e7510e21d193ad954246484d6412c7422e33452261e633654bac46b99a3c40da91145567908758a864af9)
(batch 7 9 11 0x81122b30faa95543e9112aa9941891116204beb1599d444d2e1232542d0647448c948f8b1929cc2627936ae5370f04452e658e841a4c329160968b419d55217c506b26d0a88432559994692ca20345599d4f9488268be750a26ba0d32ab)))))
(br 120
(br 98
(batch 5 6 9 0x44dff2914a2349fa629b11644c4488346c5d46a585852cfe032d22e44e5325)
(br 90
(batch 6 6 10 0x10f29aa53e412e91c4cd2156ff6b8832021ff3d1f32534a244055642cda4f94646485c4c9e8d4d813d37130ca2727f44a8d4b1d)
(br 86
(batch 7 7 11 0xa50b6a4c796b8b4d3448a95eef924e7f83ac647cc953d3c93d38c9b9272968701908b2a942cd364ec2e54b51091529676545d744d86f1167f1065d52c2c4d96622cb9244969519f9754b0111a4d84fe6294d94ea14b90a2ca752bfe271d)
(batch 6 9 12 0x4cc2173fa1c0446846d96427f89b858253777fa173949420d223d04592261b68b9c2a4a6d209010fe831fe3fd31908ac9073f85a2cbb130730be835591744d1f858999176711396c8602a3))))
(br 124
(br 102
(br 162
(batch 6 6 8 0x1294744bc5c5a92d25d26ef04450659a5aab5291b44488cb45191b3e9114191d0b2444fb1b4dcdd6b01)
(batch 7 7 11 0x8d09b77c3c889114691f879172ab2b2231f43c8fa6288c8d56a515a4e44467265203652135520620e23232aaae89b77c3d4a2233709bbbe1f552ab015ac74878975684188f9ce1e8d095cdd0609a814da5c9b8599a459a06024ac4188d3491d40c046e1060e4612ca0499aaaad4a2168e94f8da6c889110bad3e031b4dcac87a2e2b4138929b8dbbc2254642c8ea83014dc7d6b2d))
(batch 7 10 11 0x22c77c3c96a5c1372d4b8730e68d0fe0fe654492227a6946a0d56a308b0ee22c728d5287f10ec711b16703424ef231061fc8558cdc3f82ccaa14e7a91144f222f272672d2129ec8d0eab92ab45082852b1ba0e5a0730692c91a8355a8c8188891a791c67d58a6e3ab5))
(br 128
(br 90
(br 150
(batch 6 6 8 0x11f4ac157618fcfc1463e970714b889a5dc627d8228c28d128350502106c152c745589592e73228609cd3e0faa325655a5d0242c858651f5af3f4ad4b11)
(batch 7 6 13 0x11724a514a2ce44692541a959b1124e4863626c27d1a7917408d909e53f776083368a333459edc460657592c6b5a5727060bfc72095d9ecb59554ea4cd4b2112695c6e7f1d24a26d138ec644e59a33419447e666b5188d4d92566c767e23f114f4032924ea2ac86cd99c752f41))
(batch 7 8 12 0x15789a943e91a56847506691368152b3412758d21a2995462866524242d06a39692d2821e42cd4b2d90c755a23459a4aa911b48845c46ca22210e7a8346a9412b23a0c9b5282e8ea7959c745991a568834744da3b2b083459a41fd068d52cb405f48a04ba514ea2a62223415a9b8e8a99c9d52f4166aac0eab38e81a5231d23a4fa358b19))
(br 132
(br 102
(batch 6 6 9 0x5765226ddf0f0596872395c743c80da794da0441a161164710e21c86591061cc612ca06aaa555c9458828e468d6284b841a2d56690b355826cad06810ab418c78989777a354b2d)
(br 98
(batch 6 6 10 0x174a54640e68d77a230f0aec3d061b424506a550c94112a152828e272311352a4643c85a2e91b8c91c4c5f2946cb424632246a346887accf31d)
(batch 7 8 10 0x87a2c4dd164f07f1e92d48d1a2468d2ecac26c4bb8cef46ac49388bcdc9bbbd1aa3216598b309b59a85621a44589143aac2c6b248a854a126754b448c8c4dcb1398fa08b8cac68a970919284d9e4ea25d62b311627848d1a4f9587f04b1f4c28d58a963aad)))
(br 102
(br 146
(batch 6 7 8 0x1729b1214f8a54da0c4d8459946d5483499491a0c870b4935029b52aac5186d0da812950610e42a9536b5)
(batch 7 8 10 0x216a51214fe460c57fa0c2c6b2a0a6d6a4f54148c9b95f5667ab58e8810feb308b5589baac9a8331425d3614b3741ad65b2b172297121368d628b92b29fcde3a2cc4689b0f49a166b932d049bad43dd2e0735ca343e9624f5729735c8e8b1f15227a5151895b14289ad161ee3debeb913d1ef4559a2c8b9625289b996bf2d4b84b897328b297d267d2527f89325d02831619fa6d6b13))
(br 98
(batch 7 8 10 0x529b5830f052c8e72227235189fab638ef31343c4dc665a11db38d728a6c7fc3c6b8d7276a53988521c9f295c7239ea34408bb468d74f860cf43591d7f9f446e2639a248e9d439a35362141373739a2439a3546b5)
(br 90
(br 142
(batch 7 7 10 0x930ab3594a8d039a8d4a0a34b64628cd6ab6ba245284f64648d1aab6ba0c2951247c95cdc1ae7a2be8995c6ce64ac999128cb5dfe093349b4369ac9b83ad56572155a6c959fe29b2b9b88ddbc87c7c9b86b42d072baa84ad833746c4194b89bfe7a3fc89c8c4db06327d)
(batch 7 7 10 0x5291aab6bbbc6bc4c5293746444c4dae8322646c1acd246cadae9b1ae0a79cdae9b95895a36d77784feca45e8a651265194bbca042c4ca614aede50339899f410a4fb5c55a94295072d268931ae9b09b52ca414a876baacdb25))
(batch 6 8 8 0x4191626e1e20438e26a396a5c4583d9589893141cb4246694c87f10673448f546ab12395a2643c27aef878fd620e63bd06ab11341c8d468d)))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region37 : ClosedState 218 (0x2000000000000000000000010009100080000000000000000000000, 0x4402086080400000000000000000000000) :=
(br 102
(br 85
(br 82
(batch 7 6 10 0x45d0b0ad85887216c2d049a45c4d89139c6e2a10340a6cb39b91b00b67b0336a1ca186723a65a99fd4f1f09ba2ce61cc814d839a441ea056626c4da04459a6164dc8fa3a6911b9bc4607010ce469024dcfe216474c5062444ca0c1965a57122205366111d46a82186b22648fa444561e4b06a8da1a9eaa43c8d0734da0453839a05367b1667f1024692319d22216474ca0c6f2b)
(br 90
(batch 6 7 8 0x4748aa711f4383522a6c49a048586b40e3a3091d06b959ecb24187ac3c219013dc6c3fa3a88c0d4e8d)
(batch 7 9 11 0xc41a94487cb49e93626c7f2361a9e63e2726bca41fc8b33c55ea6d10620d361fe3e25a7110f46a6c81a1e837a954b4853d063e0f5ea4e48b8a706d1aa66072946895a0c8d847e2b8933914599020d1062d245063398a9012ab1f8e9c45565603546d563efd32a441cc1444898e7a9bc0cb0c8c458793491f476070111620d693c879244d20f4459b43f851419541fcaa354ccae2aad)))
(br 129
(batch 7 7 10 0x8e53caca30794892911539c2c670992390b2191f1ccce8d2561fb314c8a0a062a794dc3c0ba734586ba2d464d8931ae5195c122b0935368f94122a41ca5ea814cafc8583ec05264a51d051448fb15101378fa4050b451454747d28a94a14b2419cd36b5)
(batch 7 7 10 0x11f8482b65a978b9291394f6527312e25c794894a818791d2fe3627c8aa444f89598d22832fc3387a3c89f4282b96d2226f2b56a5e46b3098c8d2904f5fc55de4b63e4c413994c3e5715129418f24ad7e252735acb53626c9914103e946372d77ad5270b)))
(br 90
(br 122
(batch 6 7 8 0x29d0645d468daac4d91f43c53bfe462144da3636bb0830b18e9438dafd2643d1f0fab115339afd3610f1f2522b8c54703)
(br 142
(batch 7 7 11 0x14e55cac4be6ee30932c5c6035c5512e351abc1f446c6c7f9ed6238d4611f3db8c0d3672c91a8355a944dc40e576d46847e068d0d83bc92115067902072bc4d548a0ce5521e4ad95536aa4516a241ce06404588ff1acddc67d3192524a8fc0d569b)
(batch 7 10 11 0x2241f6372b1570f1c60efa59e5570b10625628dc7172a6ac8e341c2e7211236bbe22050a0dc63793a948b8e33e895c2c8fe1424e3628c9371c064eaf23640e2221c448ab226da692821134171879559461614f85a0c719472ae161df0b10627ce7172acb4438e327e5b275291705190f1f859c72757c9446dc620c51b8c8588396a964e405ff15)))
(br 86
(br 138
(br 88
(batch 6 5 10 0x4f48790f47e069724622e45c2ee0c5714ace6e26c8d97e3e2376910f2313610a8486d6737928c72eddea1)
(batch 7 7 12 0x23f2340c8f976e30d21bc6d52aac9685d975422074d4b52355891bbc3be3ee378842557032566261e5db4871bfc48d5669b085c6062ecba91a09e4426c27f88ec8c6ba1317055eae46ff719ac5060243c95a47034b828cb442a942bc933e893439754222e122797791792aec56d3714143c7dae8eb8de32f))
(batch 7 8 11 0x23894571335db5c538970308b4c89bccdc62ae56ff16622c458728d58a94358964e491cc50e10f6bce487d7e5e47c8f895c3c84c8f2b3142bf421e161fe3620c21283429171dd22b3918910a263a6c47c84ca60635e2eb39b87f1095043f84d0feb32ad2d22289e4818e38b92723e93d2e162844d9e48bd7e5a2173391a1d562620f748ace362ec9894af771c5de325))
(br 82
(batch 7 8 11 0x3c4718e34bac415384c7c2867f44c5dc647e06a306f1ed422848b24a1b5c681a6c4d845e5aa171824646891b5573d4388bb8c38c896b89b91794b8e3af103db8c71cb43da073d1e92d086810734492d0ecd33d41aad460215ae1b59a85631503e8852c4baa15981cd0a235162354723054e3e874d883235170f81853c7c8fc3c9292e43c44c7e9602c9cd124d091539b67b2311577a0645d0341a8d56f5)
(br 122
(br 62
(batch 6 6 10 0x3f92e24f2d9184cc8e1e21ebf8dacc26d2e28c4dc3c137159b89ba191b23731071aa90729bdafd3228d0f09345afd6248c8d91ba1830c7d462c4834dcdd4303)
(br 66
(batch 6 6 8 0x8d6ba8c46d760ff9ec544ae7b3181c3c5d88b9252ea8487acc5190f45c0e7a28650cb1aa9039eca51b23)
(batch 7 7 10 0x4daeca2851c8e5245e3b0317608d9cd765d8b82571ba6847e5abb2ec5c28e72538a32ae2e286bf8dc0e5245c94845daf3781d349e845e073d11b28e074d9497612a121e2070f9e82ae37170ab8b84d9b63f039490343c3fe465d891a52bf819b45c45240cbcd5c81dd67a1ac51d0e72558e846c8fa37235d91b2af2355c5c55c3e5a99)))
(batch 7 7 11 0x9b26e8e92d2a31d95a641772b9c82ee572384a8447cffaaa5a1ff2b1c60a2bf9592f4b4228531d8fd55326512e4c61e13184b8dfe2569ec3ca09ff151e247c91acc4d9f61ea2cc53222e78b5c9ea823c45356195cddae2473d7fc546b8ff3c61687cc447dc61673d87885c94718e37ba2f4591c254285))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region38 : ClosedState 218 (0x2000000000000000000000080009100080000000000000000000000, 0x4412086080400000000000000000000000) :=
(br 113
(br 126
(batch 7 7 9 0x9b15e0e6434c84d9d6329711348e62a10e62c53f0fa39cacd62c410e9758c8d4245498875256634bc7556ad09f548b1163194b91503ecae32b150a142649f95f898e92127d489135dc8e3a888a11434514528b415495523a25e7f45589d4514d65d89788a16328d)
(br 138
(batch 7 7 11 0x1ad328ca5c137374ca8453e2613313133375089b079a081ae86a79e63a6910e4f52e4dcff2155ab44f50e50513227375087b091a09b556a512624cba15a89a4c2b5265d3a91313e4bddc20cf21e4ea9b27b23133908792621a94d29b6dd585ae43aba79a537378e8504f609f1d0db414dc4d4ab5)
(batch 7 7 11 0x10309b94c65092064fc444d94a2e244e82b525f2703c8eb6b5ac860225c50d2f37091272242693aa5e7f231824ba32c509712f419989ca5c25cb2c191a95d250c14595de52f2312e26d1a1454fba646c52861455c52220d2f5591a96131d)))
(br 122
(br 93
(batch 7 6 11 0x43c908484e6a13162a5363b4f11d4fe9e2e73f9eb5c1294ccf41ce3a0afc76432335d3d4e4c491ca4b995391c75af1b0559cc838b88523498ac61e4842a67aab0ba1751a58ad63b2b11d9f8348b11dc848ec56822d48e91d44a35e24ad1d0a69b2568ea0e1e1427b11a2348b4c85f11a33509ac10e8d9c894a36c2a714222d3211b89948998ea0e4713)
(br 129
(batch 7 7 13 0x3eca6362c63a44c8eb5c5a2dea71da6e2941b4624911db686ba95823ba0ad42148d2d54f0f2763053612989d2c0ef433de96835aa4c2432b468063a59746d52844cbaa58ea0c554aa8d87a2c94921d58674991d9582356a934d915106a0c8466cad4eab)
(batch 7 8 10 0x23a257294180ee42b19b894cac8ec55390219b54a1b5263ba0ad48093b2b68d908a559e52264b52963af1121046c85d22fa08adba54f0f22e22e6b9588bc55ae13d9cc84b790f0f14b0d2e95296b1d5394321f2b0adcf6462bf238ec8636ab)))
(br 126
(br 137
(batch 7 7 11 0xa8906a704bcee2a4694142c3c10b3126e4ba2e3226498c7616931164c81d4c31d418af2c54246498a850a1e224632832858a2f29ca3a29c8cd46cb2346aec8a8a11423b22a1e450919a0c54db655889cbc43ca663a23af111d7887887e32184ad07ea1b29d51a28445662994450a21ea121f152624c6331d4458a9b)
(batch 7 7 12 0x4245390f4758b3123a8b91781cdc2a51a27ea75594b08a9b51623556a711a25d629b81c648e84582ed265f3aa2a2ed8b1d25e62c4662445312631d8cb5c858a714f658c8b10afd96468d111b2a161e0c588cc48c84bef74b87c0d3635c48cd6a70b18787391a844748cb15d2835d93112325dd31d13d3584ca0c26cce4651db29d5d28d083a0a0627f0b1524c9aca791b35572b))
(br 116
(batch 7 8 11 0x29d1b1923295a6c1372b4492344532bb10645891a562954353c0d5645c41c642356a1068d45829a7f52cdc52a86a755c0e7acd272899e2266f10434bcc408931b061ec50c62488b78a9443d8a2861071378a2d4b0b4d8489e4939e2830ea6d14e24e9143d06c55d854a342a51a2442a4ca8d2fc8ca71760e68d256839192ead2f620d371073d9fa561339589fcad1a8385a95571d)
(batch 7 7 12 0x44484884c0d26cd25225ebb8c899aec4d885aecbb1310b8c83f8af26caecc4eaad89ca42b4aeadb298990155a962a24c49a0415e9311a9b8993c1568d41974177158089b0af5d8834dc5626136974690b217010bb98b5c2825945fa5b5d765943c9312c904319ad37133aab4112b512e1b48e4189848e62d755a963af1)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region39 : ClosedState 218 (0x2000000000000000000000000009100080000000000000000000000, 0x4492086080400000000000000000000000) :=
(br 133
(br 126
(br 98
(batch 5 7 8 0x1af312fc256834d92d25b1318f315097f411065fc745f92b2fd3311)
(br 66
(batch 5 6 8 0x89ac420c5493f8fd36228d15528e9a58afc4c87731d7622a992625cc45370f23e44e2af1)
(br 70
(batch 6 6 9 0x66a0c2ad731115617bb8cfce991c742055628d1d88c7c2ad7206754cfd13011329c8572836138d06272bcc742b5e22fc9988d062627ea915289809110ae506c271a0d1f11d548a944c06aa75)
(batch 7 7 11 0x4c9727318e2c4555c9e434afc4d88b5489b106691d522116a98884c6de5f0c72624d95c5532ab13608a09a7936a45560834daac2bc0df3f89a2c459313ca0d36f13a88989397e62752271506d19b2755841a6c7f78c753210e9b0ea4da8562ad))))
(br 138
(br 119
(br 82
(batch 7 8 11 0x22c459f50f4b426d6a26c96a82ab6b94784c944b67e17928cb6831323a2ae8e0e65d1060928b2696aa32ae8246c99c3c419462231d55d1cae8ba26455c465b3f0ab518699684b546832e88366d04462ac59555a3c3e0731040a0c39896b5518474caa345839a0c43ac2ca843a2d7251c8415e738e88351ba55743)
(br 86
(batch 6 6 11 0x20c9309f4190c4896b2b44c0fd06086833c47608b30ba4da22c428ab369a4559e261498424e6bb2128521e849b5420f189a6c7886d89a4e3a7523a4765648c3abc6269913631c49aed42b1)
(batch 7 7 10 0x4c667411364ca0c1d652224815c8915184895c43894a6e5650626814cafc2ed3278822d461751d0ba8ecc51349a657e44c9950b144d8451b5063e94d4491322739408a0a26af0f29f1123ea6cea4942aceb318885fa4c431363351749c6d62b5)))
(batch 7 8 10 0x33495a633f051d9aab95c8c295ae0995fb355627711277294dc3c08b6bd5c2459b3f94c642d57e0518ab56c75069ba182b6629b8c91d4642c72f52885141569b44bc528ed5b55948aa9d33f15ab98ecc5c613635dfca51225a837aa63b15da7a2d5b291121264c441e1d36755688353ce328628dd29b52c7626f1))
(br 142
(br 120
(br 82
(batch 7 7 9 0x20c418fe20d5ee90da0961ca0c418e94c9a51613d6a9b29625b75136621dc53e268308998c5c36106470ca20cdf310ee418833fdd43f8ef11d061bc54a9669ba934448ef47e5a1bc5b196aa3d4ca8c083a191ca193dde25a1edc68905f1742654326cb5de835189fb8c20c9aef0ea224e62249b41d0c504919fc7dd2ab)
(batch 6 5 9 0x20d367511b23024c831214191eaa2e56598a6cea6d1262266b29a34a8d1219c8306bb68f68d29a4c4d20dabf3aa2536b5))
(br 119
(batch 7 8 10 0x2fc51a345188b6ba641627d49855d5455cc5364ac51c8c87c9455833a6ceb3144ad45a932013dd5120d33141a8d56a5162568c59f88b106a343d4b0911a136751734d5f98a28c50eca5d682b5448a688922c28741a69cd472d073a3aaa19e82b552c043c939488936289b5290f14187a0c4c846a8c2fa659abf948a1845dbd6591a120e6449069127613e868b87a9556e9)
(batch 5 7 8 0x96849506914b4b2a50aadc67e1559fcb6325d513a0ad4e9)))
(br 146
(batch 7 6 11 0x112b515a2b652136b988bdc2854a2c4a5668ab1a496c3d5a212ab0abcb682b5808bf093368988753ca6ca52ce0fe434d1362254a0f29b10ea536cb556b588bbc244a53684d941719b56a2ba44a045a89b55a959a13652b35ee2fcb50bf40b35dee9)
(batch 7 7 10 0xa580bbc227117b9430dac1044d65c6a50995fc0428d7e28c52d5471cac9597f1346c45de1b4519294da3439883578439b41853b89a2d3609f41824a0ca269083a0a2546a578b14899130f798c6c08752cc506242d74daadde0a2cd2942fe771105d52b8e02b5)))))
(br 126
(br 98
(batch 5 7 8 0x10e2266b43cea971034d889a8cd2bf19a0d651cb471a1ccd4b851b5d7e99)
(br 66
(batch 7 8 11 0x7d09771871a9ce61e4fb0921e8988da2b34164ee5f88b3e88d38daea919a3351a11681b5c0f3314d8256674d9e5676387859a62d75fa641068a6b94b277194d93b2629b0ae48ebe52d0e2022ca9c4da5c91a36768b818630652326d4ba05662a458a5c4d8f74b86d127a6a04116aa7946c65c6b9)
(br 70
(batch 7 7 10 0x7d51c8c2ecfa1569b022aee467d44a643f89f1567b45ae471871b5d3238c369c6a7009e8918c757eab5c88b10181848e6ea389b344044a09ea33ea641adc638d4e246ef11791c7d56b9a29942066112ee34d86bd0450527b0c041f672a6c6471881aad9a38cfb45024cce896bd55520627d113010bb448896bd553275)
(batch 6 8 9 0x43d1310395825c4b59d0626a920650626990975482ce269740822e46b310e47cc7898ab10655a2e06a909b89a64eb450ab40d0f40821e7959cad6210f4d92355cad3315))))
(br 123
(batch 7 7 10 0x276a320725091c0c4fc6c52841a951a23632e39e93b28c4b89726d3252acc27d4a12e8ca7d1ae396b148d93f9683193f96c0676233138185393eb92522e65a08ba2ac411341d14cab991a5c45afd66cd)
(br 119
(batch 7 8 11 0x156e323e95a371509f5d89f0a33ea95c6c5146234a3146ab9184ed36b18789b2469728e74aae2a26cab1262ad366d1561073d4d81cec69b6bc544982fafc8d9cd3626d571d5a823a8d13b74c3d4a2fca5226164699ea354e8b04c9f57e9327a45a8d8b0320640c81a8e2a08d26dae18d571b22a35c3ea6e3b035a88daec6bc0d8b01)
(batch 7 9 12 0xab11755c544dd161370f4b956156871366d09b6b89baf8d73cc556a2d45b4fb150fa4c88d2630f52a133d628d71332b21e486464ed33243239b9cc13d1a22c165060fe8395a354aab1520e6811028722d4b2514d40828f6341cdc4c5064dc3c4dd5398afd3226c4d9e56b1513622a999bd159ae9)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region40 : ClosedState 218 (0x2000000000000000000000002009100050000000000000000000000, 0x4000086080480000000000000000000000) :=
(br 122
(br 83
(batch 6 7 8 0x3ac90bbc4a90e3ca6c283214a67a5d23e25d03a09032971b206571058dcce5248c5790a34498aa24c553c834a0503102711e90f226932063e61e8f2e8ff43c145f226e074d10fa89c51b1d)
(br 81
(batch 6 6 9 0x10f1f1dea123e3ae6e8f23e4dc8ebad1e1ec949f46223a8f3bcf245c47c753b0325a25ebe274873e9371306b40846b5c43a04fa4d941129818f993c751f05)
(batch 7 6 10 0x7b27e4b88da3d4a50d3748447497418187dca4294fb211379fc75fe9b12a4f88f43c43c4cf644dd609b23a8fa192d48e3f051264b52a47c43d0d1f177caec4b92623e8725e0612e4b8795b7f9050f42488192be44b647214a88d06ba6a5c8ebac0bf4d4b90f75d043d86a40ceb408eb38ca41fc329e5264dd0f1258fa528ec144dd262a32d1c92525aac96c5b1740be51eab)))
(br 130
(br 83
(batch 6 6 10 0x47d4b6746c7f8f22327b07b71a6dee29f7b9e82772109b8cdb4d2d7222a5a69b42ae3e296ce1ec8f14a813186bc66068d0499b64a2363ca3481a36810f23da6c23469a8a969b1d)
(br 81
(batch 6 6 9 0x1ad02cd0fe4b82ca5dc69b0be25a8d1fe3e1fd377d8fb1f61da1d022344650249a7dc67d081318632ca7e23a4f9492588873214319c52e24f1d24a8ec7df28f)
(batch 7 6 11 0x25c4b9ac11ea53ee16496327b10e4947d8e48dc447193d7dcfcf62328fbdc7f99d2e38c19c718ecfa3ecff370fe47c954a9b1fe1ff273384ac4c10a6d7dbfd0ebb088cf5f60f6889b5ae2364bb5c928b6ccd2e47df2cd47887a1c8da4c92c448fd141e64a7c88d99c9487992a1cdb4f10e10e6d1ca22d71217d92eff1377fc7536ab)))
(br 124
(batch 7 5 11 0x75cb44dc7423aeb23e939172ab1d3ec8ba232b9bb351e1552365acd10f3684cceb119bc7536ab23e10f1f2843be6e2964a8f8b84dc96163ecef1de19b370d64e92596e0c9e3bc8594a0faef2f93c7798cca8f1f640c639ba6e22a30a5888a51373740c047558fc3e3aa7)
(br 142
(batch 7 6 10 0x2167b2ec8f81d1954a75a8c4ad2e4fc95a5dae75aac1cd0249d765142d830a94bf37519f40ce9724a9683aa5e6f3f3ad5615297518ef23e7fc652d0754b8f3376ba6c26e6e2327b0124f23536a6c40a969a11a8db5e462372b2572723e47e8a7fc65d6a7)
(batch 7 8 10 0x13726c06b279f63ea311e4ad562b255cad373d1f628a958983ed9a9b1f625e568f55887232fb0874ea6c295f68f5188f093cadd67310e4651ea32325653b2777311f7595a6c11b2b6681ee56cd4783dcad2aab6bcb42149f6b87b52812d438f75955b5d2a0fea525a42d0e0879f9b47966aac55a75364fc959aecd1365387313a6551a951f25)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region41 : ClosedState 218 (0x2000000000000000000000002009140010000000000000000000000, 0x40000860804c0000000000000000000000) :=
(br 85
(br 122
(br 92
(batch 5 6 8 0x4944dca41412aa3c9b929e44a51e1cd36750e24254190839956528d)
(batch 7 6 10 0x7e97c43c91c14befb01eea25f46b5c2052e3f48b9fb6d2f8930f25484e97cfe27c931267faf8ac24cf24b4fe5792acc4de3e84899d1e1e10e7912d7da04aa2127f21c438909fc8f4723647e82813a81cc8e4999ca39c49b90e9597d1a9b0593c8671367521e8bbac598bb251d87525a45e62790f27ea648da1e2827945dfb250f93f62f6d2f8eb42482be4e28f))
(br 130
(batch 7 6 9 0x1169199c929ec4992335e3e0f7411239bc85f65f0f923625e433f7d87911d27be4978f881087286799f9b64a9b2362065592811c3ec8e079f9c52e4a54f3edf28f04ba061e2374124f4f04b97c909fcdb377d88f0751fa8191a5e3e0d70da4c40a3a551024581e486672361b499b64ab3)
(br 126
(batch 7 6 10 0x56822e6f1123b2b15a19e6f1fa288ec248ec3c2d847c761e47612292162731f0e38ecde1e5f11f8e90b9c9c6aa751265688bacc3c90e9b368a148c1c4f22cd161c49891d9ba8279479746a0814fc8c8ec3d0b06d84a84459432634706b510ad2f88b91e34f21340fa4ea140d04ab25)
(batch 7 7 12 0xa908f9389c9894112345cdcea5048dc9e3f4501c8e27b24c24d366d021accfe85974f222c3da3c11f2b3d9030ff1d98a6caa0be07fa5c9d26b30138b238accf254a3ccb252ca15191cae3a117ab26f2b3a8791433129a1b4a69148e956b24ae8eb303fcae4e1370b3dcb4a79470ff275988790c3c45c8e4b090b31f70f42c87c7423e2f453292b21f5508f8bd14eaf9))))
(br 81
(br 80
(batch 7 7 10 0x4b4918b39bc9407391d04a0cc491acb0942bf41943fcde060ae32a5c919ee1248c2112d1ed043bc824cca626f52124cc9bc24ca44c8ba089997c99a126523e92946521f421e4a659692302aa04b3258186525c8589c35a648f24a9186b0b27789d7e7e49c8f83d9964a4b24a4ba4c7dc8e4305)
(br 75
(batch 7 6 9 0x1fa850fd42ab442acc8882bcdc247651bbf449bd612fb07a48d1321890d7c52a4e13052262341dcd2a5889138289bc45134d823e223899444d029b2263d51e8daf83fc7d131f61c4ae87a7311a318f89989c16a32d)
(batch 7 7 10 0xb2c24889114788f4090b4ea9424e421f44b64ef984bd44288510e3bcce4211e85cce5b05071439134454d18ef90f616c89b1cbe2225f43c8c88890bed139f8870969097c319188fcb48f91f9497df3053e82fc7c8fa94849112f8444e73352bed1e8d)))
(br 89
(br 80
(batch 7 7 12 0x38cdaa514b2d1020f6370ca07f3736a94fe16c24e6e6d4dc9427d0a2269324f2924a89b1c0fc413681c97cca8109392c0c9b98f213f80933c9266ee324a0be25cdb412487f3da05370513e4280b69363c1444d8efb020a4e27430ae2f89389c9cfe4c42a93a12d89a76be2b4dbd48288b091c4d16570a0c4e0a93639514e448d379291382d0502fd)
(br 75
(batch 7 7 11 0x7188d144ebd44ae120f5899d5520960be4b4084b459d431a15fb231217a842c85238488588bec4a50223a811432d9fc0e3f442ae6b23d4774f8fb554505eb13318f52a484bf5210eaf925c3c44c3fd048223c909110fd04ea4444dd044dca41fb4189b1c8f8ae9163f9bb8cda0854997d432a49d92d7d9c4cb05)
(batch 7 9 11 0x3d1ed4a7a9fc7a87f3ba4c8494a7a8a91532d82a3c12c23c97274e85cbd4204fe1025b3b8fd47c953e3e4f513e58cf53bbf492840bd4ef5f4d833a3c26a044098c71a1e7b0ce7a81a5033f2164a9f226389137e91d5ae6e25e3dc9433c4c4be4a898259963b4324af52da4e0a21257102479090c7273fa743895d3f86324e4b3ba4c4dcf53ba6df679)))
(br 99
(br 69
(batch 7 6 10 0x8f0fa9311e991054c52d4cbec426463e92f14b13242fb3ba3488911212f57d898c4c52c255a4bc7e9f604a8d96c4cee4451e97051ddf3748e4a247257e821626977a8fd11a19c8d52a12495fb5d096c4e16227257ecfc0fe4b7dc860aa1)
(batch 7 5 11 0xa114a8f11795909256fd1219bc15f69711e4ad174b9ac25a9d1dea921e4442ec3d3a20a354c9e49584b657110a9098132586f1b7da351e44487bbc87887bbe62772223d4a2b94b9ec89a6e1fc8f2d90b44c7ccdc1ed1e5b3c8fd11a33c14968194fe36a9a5b82a954244c89c148b93989a852e93))
(batch 7 8 9 0x770e3969f484882a3b2f3b8569e43b9d4d6970932467b848f5030a94f72582a8492a223d91d7c92d11f1b7d81ee5a7123e3d9cc8290b0ee7388bed1a1023ecf7090da4786d3c8e7055087347496c448fa6e242fb1c71f38c152e9b)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region42 : ClosedState 218 (0x2000000000000000000000002009100010000000000000000000000, 0x40000860c04c0000000000000000000000) :=
(br 89
(br 86
(batch 6 6 9 0x1fd36ab0aa12624cda7f5287f0ff2b4da8448c691361fc9baa9d52e0ead71269b55c748d84b4fed78b85784884a6d56071849233aa5c1e5ae1d536ab8ebe40c78cc4d424951324d36fd)
(br 82
(batch 5 7 8 0x25a8f0fe3b849c4e4ef510a1f53621424f5d94a426d3f8408c73e9fdeaa1)
(br 78
(batch 7 7 12 0x212fb0ea1d626a110a4bae459c2aa84ab928972ac1567f3c91906b650ce38d552f110ee1c52e813aa6c4fd2989a123e5312629913624a5fa8a4626c8d9feb31d2267c8fd98a12fb3c8fd1fb6d2462bc942a941496be2a29297caf1350849847463a0c8dfa5f11d3cae443cea40a6d2e43c811027b1264dc9424a7f49e1e24f4109348e83177e97d56f5)
(batch 6 6 8 0x991344c849b1cf215196926c711696ca5431322626313508a715531a5d720fe9709f2a8fea125232a65ea85))))
(br 92
(br 122
(batch 7 8 9 0x40c2b8f6850fd42a8c4a50218d2e40cfd458875da345a52e3d8459214ba143c88b8ea354e12a8d5dc3c4f9214254603d46ca52163bec9094d8492721c73246672463387153a2c475fa1e42c884621c422867408e373212211ea5d1aab)
(br 126
(batch 7 7 11 0x7b17d651685024aa745a14aa23b2591b1c47946fb12a1dc8529a954591f117235d88881350211471b2c644088b35c450b2353a3446887cc445e471108d8ca134d4a8875187923423cce48d0e9545aac358f611b4745848e1f3106d46c448c89fc8e124644de4709b4d35560c71908ca7efb45c8c0ae35c640d51a23497234584d3da9c3de320e2a791a8d0a97)
(batch 5 7 7 0x43c29e464ec89ce5028d12b9183b94f236384ad4f234b8ab0ab458632352e0ca8d52c755b09)))
(br 93
(br 122
(batch 7 7 12 0x5f05598a36918870eba1a3cce0befb3983dcc552ab07f093a1a3cfb398771fcef0ba89bf4bea109f21e8f3c894dc4ef117a090f2fbf542851232f8ef26c758ff98a64264befb414f21160993fc3e625f226eb1de7b509f4558774389910c219cc828931aa6df223c24cef133bc731518287789a1cf612a8726c8fa3dd68d)
(batch 7 7 11 0x4d891a4e875581cd570943e3af907fa1cda23210e6d7dbfd5642447e4213f238c9f54238d191f619e8e88c2448d193edfe1ee12950933b90e2364b50f413681ecee8b18e266ba8791c4d1b05043c8ce210e8f3a8e31ec733fd2a09b3f89b479d43ec558489f534fa951fe4242ac65313ea154225f0912784810caf1328cfa1b44a9dd0e23e871de2f2321226e3e77be51afd))
(br 122
(br 85
(batch 5 8 7 0x11b3f86c1d652f92344b87c99cbea710e46c7fcc4f64c48ba052e95)
(br 61
(batch 6 6 7 0x8da3c8782fc3d1e7920a4ae3a23aef0bacc65afb87a5c539418e88ea9e1e95804c4b47c6c518ee95c85f68d)
(batch 7 7 9 0x23d4a8d12726f177ca8423b3b2068e92e6e25a2867e4789a5c3e89b94b27848a589bec474fa29c93cdc3b88f2da951a25a8d11a5b11723cfea55088d13aa111382a9d2e9314e11d1cbe4fa4750943ca190f8ea951a0852bc3c8790f77be40625d468ef20a95422350525a2948f13085a0ae70f0a52988d5390f47c752e8b)))
(br 126
(br 67
(batch 6 7 9 0xf912d88a54968ac7c9f63e5de45c458ef0fba95c49956254933b8ab1f673359b4ff1232f9261f44cab407da797e468d2ca48cbea145845a542625f45c8d2f13)
(batch 7 7 9 0x4ba143692e950f62b69555cac4b92a4c49549c4c0ea53458a123c972587d9342860b1911938d551a22c46aac1dcb73111a7b25a974a89895d91a5450a142ae872b7f9cc98a0a48c8cc14959552a87cde65a12b4d98c24139b2c4d16ff5085184a95cbe8b12a49bfc5192b96a3a25491d1477c76f228c4be9a7b8cc251a7d))
(br 130
(br 70
(batch 7 6 11 0x45c8c7d10aa52bed71099493390895a6846e8f291337fc86da4b41ff299fc6c2ad53112be2acdb09a78446da2acdad70daa59bbec8e87d51e5e23a9bc2487212d74b855c0c4de124250e28cfa4ddaf5d91c64849092128b5289688ea510e4651723ae888cb45065b611268494196db67f13)
(batch 6 7 10 0x1f49ba3c54a5c42d162267f49a8428e738589714a812262ac977d9947a26e50c2493d044de47190ea4b89bc25574d24eb0a821ed7184893c4421ce2b8c267f2d3688b2324ca4cfa95))
(batch 7 7 10 0x4243d9dca312b50d16a7111c2c3c3be9a1c7397c88d43c878a998a267721e8f88a5c56556142734594a14e8b039a36461cc2355623ce7553aa5c0fb2330845cacef4ba963a21c84b5c8b10e48daeab1de494e611b0940dae43ce311622cea1651a9752c75f2ad)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region43 : ClosedState 218 (0x2000000000000000000000010009100050000000000000000000000, 0x4002086080480000000000000000000000) :=
(br 93
(batch 7 6 11 0x8f65847cce8f053409ed2b2d0ef47c7424cba1e44a98c3fcba7f938ab77855a3c4a98c55bbdd65f23a24c24cee9512a551174a9fc24c21872952ea35ea216a11968f22a1b424d1e27dc65d2571196a55d67311145411eab96c7dd6235ea872367a90b24a6f9697e42c42d264f3b8fb23d0e9b)
(br 101
(br 58
(batch 6 7 8 0x1deaf153139397d831d5656cd1153e8731458a98d1ea510e47a8438dfe19d9a1cd6121ecd3f91d033c74c3114683b96418c664acef30c44fa40c7fd1d0e9b)
(br 51
(batch 7 6 10 0x24a0c67db3c54446361f62acd1424a8a746c8c368a3c2d3622f1f7590766cb40c68f22eff11e3fd1a46eaaab9b9079194741c46855a351e5196cac7f8d63e8538739ba05261f53641c5297453823986aa2922e4d9f44cf3a26f4d20b337a89bc46aa3546c744692b7f831a6673479313fd3611a11aa7aab3448d9b1f3d5570f)
(br 44
(batch 7 6 10 0xf26d1f41748b86355b35022844d85555b34f2294fa8f09b175ea42e6a1765a8d03b9cd0241c2ebbcfa24b390ff3fd44498b3c5dde7d478989f53641c838932bf478da723519a40e9a24cda5d46c74256433d956156631564e4c239ccd034780c7713e86146ce5370f)
(batch 6 7 9 0x469ec4aaac45cc61ce664748ece439cce368f14e1f53625b3b20e8287f2f7373e853a0426c6a7d36c6d261b50314795c445191b29527074682ad4e8d010e76cd55a3c29e567aa6e1e4b))))
(br 85
(br 71
(batch 7 8 9 0x88954778ef2f8e33bd5e46c718ffb6a5d36750673a8612a88bbad0f77a0410dde08eef5787197c0eabcea3d0ce18431954be082c6c3eecb119b954f20c44107640e5614c3b7d8a48b97ceacd12a3d5050593c90245eb29cc746a4ac5506acd0ebaac76228d)
(batch 7 8 11 0xda9307a26e9336a042c83d964a623af512b3d83597cf2cd33a3419cfe3ed25438339fc929157d93e40e1e873a8ff0ce6d0ce7f12d2693e873c89712b539643c8734b90e5310b23b1f88933414071e066f558e9e46a6746a6c29cf60399553a814f81bcda9b0989fe9b369ec05385b8d3a810aa30a34ce95))
(br 81
(batch 6 6 8 0x26ca707d1ed4a1f536e323e9ca061bc8fa6e8f8bbac83923445d68192c8a837c2e4a1d74b3edde222fb0794ec2cee4548ba228e88f8abbcfa9f)
(batch 7 7 11 0x1d52343821cce953dbac49893479113d5f61edd649477bae169b066bbe16117779f693758ff18c4789da7d2b0b13e8284aa7e166b11d4790723a9f3ea4dc60f6750533ea7c8ea2a26ea9bedfeeb11b4f9fee322a3363e9292b7bc2d36af0791ed3647425257566472b24cef26e3fe1e9b759074147f87b3fe462069b82c75c6a7)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region44 : ClosedState 218 (0x2000000000000000000000010009100010000000000000000000000, 0x40020860804c0000000000000000000000) :=
(br 102
(br 85
(br 125
(br 86
(batch 6 6 9 0x12d07f4c91e42d1b127849fc51a1cb08a32a9613f914e2236ff12442d0e511092666e659e4eb350659684d6ca791699a9d45224c49a1d962d2654f43f896ced23a189935e17391612acd4e315)
(batch 7 6 12 0x3aa5c7a843e6a492c8be9d03f95449b5c4988a896594b8739d87faf924454de9d94e6e9b0570ae153a859c3c234933c8ead714849cd4be43d968f10f1d66a49905084a6e413acd52e23e7f0a643c159d676970639692d8886f25b6d8ab5d360636b84ed67350b38ace4ea070ca934787f12d0e68d63c3d9671))
(br 122
(batch 7 7 9 0x8d99c4d91746d342f2598bcb48b84bc5e872300d68f4c954f2204829643ca3c9b3aa7c2ce2e1d49194db09e49b871519671775b5c4249ea860e68d50eeb2d26648ed33538823ce32d08d968711e4752766b6907b1365f181124aa8f3ccc5330f)
(br 143
(batch 7 6 12 0x10f11a277232ff314e61efd21e2a70f42e5a650ad4b6164f42f93d95d661e1c488cdc4e96619d969bc3cea175acc3c21ecb38c2c85c8c5661e2b42091b39aa8e408daac8e1e21c4c90ead85d5c6b865c3caf2b2acd456e721e69a14375c8ec246c75c8cfdaac5494929aa84d6ab0f42dae4a491d5494a470311e18ecba8c5e3b05)
(batch 7 6 10 0x7931c3c1e64e8b8632869b87bac439370b0c8c556622b5f819037f88ebf42236d59c562e0e6a71fa29e12ff27b170cb38c2e464c53d2ab150792767a08acb4693726e55aacd61e2aab3167371370b08acdc8a9159b99ebf1b2a22c96d8ac5e5b2b))))
(br 75
(batch 7 9 11 0x27c4fc3c22e839c4de4f48f9bca731c8c23e8f13932ace2e28c0e32b8a9fea791848cf6a713eb387bac4d52d97a2a15a49cb551115568a32bc7a4b4933f91548daf3526a4ae2b6d3882b6466f01fd5b2d8aa4e6e43c51c55defb)
(br 70
(batch 7 6 10 0xa510a0aeeb4588ea527b11d958839ecceff65a9c53843bac81a9daea31366b87329c8ea16a313645e3acb8f814f238eb2e0f05008e8b4cb1cea42c43c8c23d4625a4b4e7354dc45aefb061063309cc399fe996583c964aa92312b9a9e4f6cb5387b2567311e4e8e6d729d370f)
(br 60
(batch 7 7 12 0x7784f264e6a72064b6161b54e9b0f61357fa651e1022048f9990c479ec31cfa4298d3e03bccc869f4dd36cb11718c7b4e9364dc137598dbd4a3c1d3eb31614c8cb26b0b4d847a7c27d332d8387150cb312365c3c67465545972d7ac142467b5987fc6c65abd3227465bfd1e2bc98a5a8890b8ab5d362748f03ed352d8aa6d26fb)
(batch 7 7 12 0x1967fa3c4e89d246c7438296168707143c555aa321646c4388738cb62a4441c65b156ba4c1354dc6d0f659298189f246a3237371662bd3251ca4919299bc760e1968f0fa47a6485a6c91a8e3e26aa508f45b1cb30997f88f11e9926e2b391964d9670f09d858fe18d23598850849f482ef021e46c713935123aac54a271518c721c144e299043c8d8ea30713be369365ab449d5e42d154db5df66f)))))
(br 95
(br 78
(batch 6 6 9 0x8745c43c3c458710a27d26e56b312f4753703093578674c5370b22e25a55c5c9da4a91c0e3a07355c9c5989393c1c838ab48df62ad2375c249189b4391d45d27036b84ca1c2771d3887f4caae1ef5)
(br 74
(batch 7 7 10 0x4d8cb579f46b8ab11540aee9b091af0703183530c257605fa69275daadaefb067969690ff0936c94558bb26f071561ce57455789715620f23157379599c12671123838738b9868abb84bf42d343a6839936659fc1c556838ea8b878eb09aab0f64da5c758fb499fdae092d0e2e7d9d68f0968af4712d39c5d271b0f61cc752685546aad76f5)
(br 70
(br 122
(batch 7 8 10 0x9322ebb23a11d639e424cfa2f9fc1f4ff451ed340c27b4594e0f72d1ae6127a11e05a68f5265d12f5663a45c5595c1645243c8a57eb3759689b2aa25e5a5726b6125a4b5ae22e935ddd4c24b4499cc4790f1cd56bb11d49a5c7a710ab96ac24d44d26a96da421cae55ca46206a14cf4a2cb48191b9ad84aa99)
(batch 6 6 10 0x1762acea9b25611748d77452ac2421d5613736aace64b87332cfe4b4cb5d8938bb91b5c25ce25dc25f62165db5e0f05))
(batch 5 8 7 0x21c43a6c1e4ba0f212d349647415f278abedae9322e24d1e24c0ba3549a3cfe99))))
(br 89
(br 82
(batch 6 7 9 0x2749323a22c85268853e885075a3a7d2313632cc6f501050b3d4b53f057d9bc0e69f429361f6828be7d04fcac4fbee6e0ca214eb3792ab4fea1)
(br 86
(batch 7 6 11 0x11f1d73712643e6a3ac3cc8cea971163acf21e61e1d71f0e3090eb8f92b84cd4ca2a71f11f8788fd4c71cd61337117233aaac509950831d0a198a1487cd4e643c4261f354dbf443c6bc8d2e0ff1727d4226e7922c38816e6e6f4d9fd561cc25e466f04d9bcfe26c8ea5cf2ab8f8479759a9cc559612a87193bac4b824e8f6d84a6df71513e09d959fdae1d53640c50a2cd71033fa6d5725)
(batch 7 7 11 0x1164d0fb49b2c95a464f90f49cc61941bd967d3f92b20ae30bc92b3fa860e737ea144ad420ab2aa1e45c8baae6f2b12e558977b81ca2c8510a9f0e297c1c8ce621281a1f1d4d887a6c93a468797c95a462052355c95ea9d)))
(br 93
(br 86
(batch 7 7 12 0x6524d2324621c98cb61623f0b11f13c8e12ab08dbfdf60d72ad399591b043a8e6d6bc2df76d2a84999445c8c9a88791aac21d5626c1d6524ab5c6a17424d0ecb0b4cd4ca9513bee131525683a1e11a5526a2ae467513835a34ab43dfe0e30921e08275139feab4387321ea14dbf43fd2346877bac07679478730e2650ab3546b5d571d)
(br 74
(br 130
(batch 6 5 10 0x21c0c70923f2710249df673578439cc757a88126a6310996c2daeab1fa47c49c3340a7cd73d6c24948f87b7ede612a111f4d9097e825a736b93db0955328d)
(batch 7 8 9 0x839fe8708f849ff0f09f95893138ea1c69f43dfe1029f0814fc8d5ea107322c1c6674091f2d57885a131f23e47e12e343aac3f90e1941ee5a3d55810d3e77975420ab7dcf448e122a37d87cd429843a46433886b22e711e841e8a992acb51af5))
(batch 7 7 12 0x3ba7c4f83ca3cb8a867a5d10f1317f90f3fc2542fd123a288b43dfe2ac55c250e1ff0f4d8a1196712aa0e7559a88f236cb83851eaa5666a49e7a7184bec958aba19691564cdf66a13759132cb8ec3c4d89311e996589b48cab0a21575fbad655111724cca43eea610f4e32d7a855a849b03b90e8f21e9b7ab2e0a8d)))
(br 99
(br 82
(batch 7 8 10 0x17d4383137a1bd49a92d4fc1436a0a3d492c16069311a1af058186f20421cca7d13e27cfaf507d9192d4fc15f6a30a722e0b28d31829cf78391a5e3a06d25a47379430b12d6ba360ae303e9cd1e08f92c2c849ea51c10f2d85d562afb37829a7c9311556926ef50896bd48388b3d88f07b31a2e1e82c751acb)
(br 86
(batch 7 9 11 0x22c91a1cd7123439170539185950c2daeab1161428b6584a6864fbec25afbb6aadae1f40caa15182d1f77555a1c42c73928a11f44b4e7757da2c26a8738838aacea9784c544d4929165a1b4c1a86463e92515643e6a551564791a75399fefd12e25c8206531a5c83a2cf22ad1a7f87fa34fa0d6e30ef46aadaf1d)
(batch 7 8 12 0x115146474f224cef50d340a18abee9a5d12651887d0cf271050c55f645445c28c553f4d3e9fa850879c6124243ec368d6124eedb2907d518439262511e5769e42edb0938cb40bea37188fd45331d6b838d54ff12d8fa1c7f88eaaae3849f5fa13794a3b0310f8fa3635e522ae5afb039aae1e17c5d8eb2dea8d071c254242ce33fd0e1ae87c0c2fa1e47d4655bedea9d)))
(br 66
(batch 7 8 10 0x22c0dafd3fa841237ac3e6a82a34438417e80824f9bc2451d0e51eaa9bbee2aa326a4dd1b37a4c105fa07e8ece6a13a86342c7a898bd4aeff87a3c8d9238a891b8cf5216a5828711238283f4c6519888f0a34d8a9f48a8871fe7d7acbcf222aa5035076877e9542045d528fe7b0824249a294865b0fd71828bf5fe38c7ebfd0e3fd3b5294d429f)
(br 63
(batch 7 7 10 0x24c328937d9bc2f6fb8d89f879e41423ecadfe8287fcac818a8c6c9982c7407d3cda5330f7aa3427c8721eff5088f04f89e3627e1efb7a89f09f8d837cb61ef582a540e7378490b023a6e6f095589346c46d2613efb3c84b13e7550bac1fe759b811d3737558ff12a60caf377dc262a21e1d482ab029c829b23e8755c2429d0387bfdfa1fe11ca74daae3aad)
(br 69
(batch 6 6 11 0x9526e77ab44abd427d3609b369d52b0521e4bd3e262ff4544fbed5a7920a1b48491eef24b05528848db25093398ef2bc555aa110e43c874d87a806d23d564667529ec8753882c6c7a8a583c75268d)
(batch 7 9 12 0x829e42ce3d3392d4792d4383927c1aa043a8aa8f22e849174fcb43ea7b235084789f13aadea061399bc8384384840aadea9f82a54204256770b8289c9cd2f3bc39a130550a945283111f8b8de610c63e923379551a29481882954de53a34961e43ea953e0e61f6212fb2ac54e21562aca2553ca1c4d915438a1a1df67d06f8ea355aa3)))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region45 : ClosedState 218 (0x2000000000000000000000080009100010000000000000000000000, 0x4012086080480000000000000000000000) :=
(br 102
(br 113
(br 126
(batch 7 7 10 0x10aa12b9449b93946543071261f53e1dc24e327d378117198295542116479d52eaf13228655049c76aa6d8284799c9a8f61ed5247516594688b24c4690a7b4b84266a851234fc1542a712b8c88ec14da26f1908f3acad2e23425c36a9ca629ce28b17216e866b11982a8646ab)
(br 130
(batch 7 6 11 0xa8c7455853c85239b90f89cd4498a5052c0d0f3dc4d07539231512fcdd568d1358b90790883a1f21c283ec449087d0fa759ba7edaa925e5463a2a28d11eab6b81b4f6a706f84a0e2eb0923a7d0a40e2319)
(batch 7 7 11 0x4649f25629d1aa527252c749b855d9e334513e5391947919242fbad86914e8d5294710f47a3451e7a4ee32a713e4e632ab75cd44f88c9ec95a2c9f4b88d5283cab494823caaadaa9d446a963a0ab5524e87cf46b89f42c644288d0455595e714b88d52d0c28f2bb48ab4688d52c440b743959f616d578c838c66b632cfb52dd66b09)))
(br 117
(batch 6 6 9 0x14312712687b3887a3c23c8e0e35b29ab66afb04fc651e1fd1949b2c504459b493a0657e6a791c632a717225621ce68f11e7da4d962964d61f2b15b3c929339032cc654f11)
(br 125
(batch 7 9 10 0xee425727514a14323142338aab444425e2a12f093d6567545abc8d82bcd5230998aabc8ca3cea1321fd431507f24e418aa4d5acb1053691115b2125656caf9ac652e4dc47d544b91f4307f569354b8439179357d42730da4c935388569c5ae938a811b35adb5c04728cd62aad0a19c845ab6de28425cd66da194e46ab)
(batch 7 8 14 0xa1cfc9b8a0cdd2353c0c4785111605921a9d1b5528b1740e46cb08d8c81ecab2323d5611a2154e7b14e465428b65cac4ad422329f14e8d27282a8647071053d82b54f03498a123a9311a29c95a85170707b468a718e4ad4ea145c8d97131fa196fd899052169332e32f708d22a935389494f03073949152372914f8dc854f2355843d1baac852913e828a8a372b94c1c94849d1f43246fda0c5596f5))))
(br 90
(br 122
(br 93
(batch 6 6 8 0x4f8bf2710f9889b82934456e282889d7c87d9427e47059e9f45467a20f554144dd06422ac54a7e7b07d3387d49c1e528d11a3e89b54487dd4e31d)
(batch 7 6 11 0x29c456661ece61c45292b4debe6f04fc772baf9ee0605b1edaf035389747494a3a6713efb57a6c8aa0a3ec46887236b92b11b2340d4e50c4acac95bed034788ecac8aa0a07b388e6d794bec25cb3034daac4e89b1ed23828a8cf63a484aa89b4dedb2909da0c3c978388e641cfe5dbac74b248c89a8321083a36428dca45467a46eeb1d2562ae8629e2611aa791c3ccecb))
(br 130
(br 116
(batch 7 7 10 0x1c438a1c38a1426d76136a594842b2c46d36d7091e0542bb9e9b49790306ba6e7f1b20719948999ec1ae9b94a96ba4cc14596a50af529cc4d9333d88db5d4a17687918ee7a7d15649d2909b1ed9655cf61e40c465c69b2adae8d)
(batch 7 6 10 0x23dae9b32c23c735589312aab4f91b2367308f17aadae15d949b44550f1327e0d6a3071152f87f1114a8fa8736cf576fb2424851a2493b197033dc4989f3eaa4252a752a350a12387cf51d26e24745ae91d81c6423536152a708d6b91d9fa6cf647491ced572912e26c4d9bc46aae6e2360e8cc84e2e3))
(batch 6 7 10 0x23cae26e8ecb2ac233434466a26288a5494a229b4f4da4842ec5b31267392635d1264c617112ce4e5219f8afaeca4fa4dc88a524f4579f536fb26a2c77121f5d369672ceaf3ec65d715)))
(br 92
(br 122
(batch 6 5 8 0x43d1d1338ed04a08952ea3a2266b05952955918b0c8d566746c842ed21469235596d23632d2b3aa75f729)
(br 126
(batch 6 6 8 0x2b8874d88b42a9c15a699ab2c5391d4e60e87859116950e345a9e468d04da555e22c7b53a5c3c829cdd1a27b234a87905591a344c61e0ce3da366a959587928e71a5632ab)
(batch 7 6 12 0x8d4b9073a891a5ccb52c2410a97116154691767547aae3226c329f44b89745837a2c22d2a4dc4c6644c22ceaab16189e344d923465175d24e9caea31c45aae87652ce2092350d752b93f1574399cd42ad1e2ad2e2ad372929ab5f715)))
(br 93
(br 122
(batch 7 6 9 0x5d28448c478f63ad0542fd1314f8fe1c49a22619e465f7ea144989894489ca41529991c14de0fb38c9c8e89b7dcc483d44f244c91ca4a8c14fd509f4398559c50e44c4591335d0f233d8872822aa5194bec4852a8ec160e8d)
(br 126
(batch 7 7 10 0xda23cea731262469595d167d08771aac21c43d5495ba5c60da550f64f61e7d07b0da552e83f9ee6a2471922f07829cd429509f9191e0be8b1fc1bd3e3fc148787f23c22cae5f2a9cd42850339f51622eaa9ad0e47493c65231238ba1c19c8791927247178c9f60e8d)
(batch 7 7 12 0x19623c76eb0eae920e0fe22c7f85889cc4ea6d049dc63611d9651099a9f13369315749fabb8f0a7a2e16226758ce74a3291131e50e44eda2555d9397528321227678cd943ca3249e6223265dd44588f49c6ca3357dc5450848632ab71883a4c65043cf4daab7d848d0e5112910f33b69b4908479f4f62ac548434aa1e4610f2183b8d1b05)))
(br 99
(br 125
(batch 6 8 9 0x9a93a5306d26b094386ba360a1cdeaab142286160ec5311c3e9fc4a89555814d4a6d508cd5a27e0a46d0f28651cfe1cd1a7507d38a7dea8b)
(batch 7 8 11 0x48c8c9193e81cd56d71971341d1b050227318cc0d2627cad24e22d5a730f65687b0f2ad34c0d564c448d171309f9189528663190852988d24682a8516475267d12313e794293513136aad2a6908b2ace908b256eb1998905839cd96fd0a71167923a236264760f056584aa3a32e1e9d23556f5))
(br 130
(batch 7 8 11 0x24efd1199bc1c136a93ea942660e2ac08b3e96527074688b13d425d26f52c743f91e14a8d15233b8c469239ebd44756ba7915b3c4d4e11374952a526a338e99ba3cde1fd570f0337e815ea183bf52a0f648d3d154851fcde9524237bd4fa0ce9b07d549bd4a9f)
(br 122
(batch 6 8 10 0x4c8d2a791cd44f9f409b9adce629d11e908a90f6458be6791a344c61e49c931266f4fbec5791a43c7525438c8d3aab)
(batch 7 7 10 0x97c3dd2a50a115b40d428b8c83e94227d5f0b08b2a67f1473f8492851641498930eb1a9fc264d63c8de8b4fab5f71514e4d81368f3acc53a1f48a8699a9550a48d1a0af91d4c1094f9f6472b0719ce1e27c4392aaf91cd420f1913e2555f23a283da3c9313a9b1074fa328798d054221e7f0953383fcad374d91943a745789521d3b2345556fd))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region46 : ClosedState 218 (0x2000000000000000000000400009100010000000000000000000000, 0x4092086080480000000000000000000000) :=
(br 122
(br 168
(br 82
(batch 6 7 8 0x4752703146b50933f88f0fe9f40d1337acc4d8690d27d8e89e9348e820a14faa90b28e88b2691b3a4fa9b37881126590598bc3d1acb)
(br 89
(batch 6 7 9 0x23d962142765b49c0dae50d0710224e40954f24d46342c6d3ecd13d8da264f437b2e9a4a423e7aaa9050a7d)
(batch 7 7 10 0x11b23a51e37251f62d463a8e5e2a71b2670355c7c2ee3e2ed472591d1371b4f9030bf40a6c4d8c754a8e5e53d13089ad63b2f1f7471f63ee369f49cfc25b1b485f627c1f695438e4929f647446cfe362367611b1b11b8e8d62e935d93323a13f8b99c84928811bd3e4ec92cccf753126b3893126771f424e676746c5d9707136099aae3f4d1360968d49afe060cd97c8481c7df697)))
(br 132
(batch 7 6 14 0x5299b2507b3e91b338a5518c74bba4978328fab3196a5a184fa1c1f7358d8d72ec24ad766976a39f8870fa5da8e467b25c32d25146aabed8ea5af8ac2ad9a5983352f6938843cf6cb9a84fa143989ea14aab3939046694a2964e1f43eb2c24c48df6976bb34e229a7d11366a5d36af)
(br 144
(br 85
(batch 5 5 9 0xb319a234cd09ac6e6e7d97c3ee9e7b3883ecf6cd0aa3981c516bf0eacd2fa353323)
(br 99
(batch 5 5 9 0x879c424eaab6a14235768e82153e3ed0f811335750b79afaa5271f69283ab342a2ab1b3ee6735)
(batch 7 7 10 0x2c2bf166a547432cdecd1265f90f658b287dd5682511038e8d65220f8d4b496d0c9b8b33d88ed1d2755096c1c578f7235dd144a86597d1b358d99483a061ef4317693c1e4619afb15e49b2e6e1755868e9311a597121f73511a52a1c55e6e6fb0c8e521254da7c92a66a51264b42ed275551687072f2af8bb2ceaa2cc3891a19b0c8e3673)))
(br 148
(batch 6 7 10 0xab8d84bace46cd23e2d4ab8d9033344bacc5a88d8daae46d711327f1b11348ec21e9332d3e9232471346aec8da5a5d7322cb5355489aeb4125a41eeb992072f2aa40e8347499571d)
(batch 7 7 11 0x11b2468b923818730fa0525542a66373d0b38da461561ea5448e4e12727b19f5761535d9671b6bcb411739a360e43c87a6c839179e9ef2722e43d373310f6688f26c87a354b43658bb7d849b34bb855c961e2963a9b087296668f91f2869ddd63a8d818811338ea4c3dcbc4392d8ec5e2741)))))
(br 126
(br 102
(br 79
(batch 6 5 9 0x48d0f2770713b9f84cd36e37b84788f3a85542b2e2f19023dc70708f59cd41650f233c8772820e64d10a8458ea385408a883523eaa550cb479bc268674647f65a850b25)
(br 135
(batch 5 7 6 0x5a4898ab26a6792d044dd798f84bc4e6a4dcaacd4a399c47da64b09)
(br 142
(batch 7 7 11 0x5121671062088ab2a2a7388c7288c7045a9e4671146639449638c91c1c4d9230f79951c64b2351c629b793c8714088d1370b2587b29a556e27913623ee3aaa363222737103bac9492a264949b8592e826d27e26d258588f1c68d8c84d91a351322cc4a2ae864b04d9be5e2364667a8889cdd2509b8592e8255045934de26d5123ee312f07aa881aac459672312e25e4622c8f559be3275)
(batch 5 6 7 0x4ba3c23c9b71abc3391547aac0f22bcc7154788b54885c5536cb))))
(br 66
(batch 6 6 8 0x31c5164612b23c385f91b23a8aec1bd764658e7d19625576176e30a8cb368919235d86d59b8cfa4dca102fd2b233dd7c4dd3d879b4e709)
(br 70
(batch 7 7 10 0x9b04dc76a244e227d1694d61e1de3a22c2cf518ec1c28c7da54f7093e8a3a6a43ceb0943b1c44c55c261e24d0912e9b136738eafc849098583789544d167d05a6389584a1e4622e8e89da8b138c9f60ebb)
(batch 7 8 10 0x2127f0490d6554fabc1fe120e7450e321a7d5e6f06d57aac282e3458971253a9b41b4de7d0fb378308ea414b892a6e75369ce12c70ab12365d155e44c10e45aae4625c9ea267b1ec261ebf20e24c83d150947851646872164bcfb0963822cbe42cfb8aabd56126849f4408819184903990d02554fabd42bb))))
(br 116
(br 70
(batch 7 7 12 0x10b117291179dcf54b0f0a324f4d52a3222e531d26a8788f8e8a39353ac250e1265188b91c4c51919474f7093e92910e8490981a8c8ba36ab0a3838518ab290a32acb6a24266a46e32e36bb1c25d364f48da171d8490b26cab6bafc14f130f60ce594a428cf596a5878ab1365299c43dc626cda968ab44c4fe530312a2acb212d4d9b4731bb6955aeb5)
(br 74
(batch 7 7 10 0x655da1c38cd265976154420cabb9398c6b87d9c4815587f1367b6583da86ab5d8f444c872964a19cbba08cb1965db8c1fe12c7a68cb13663b5cb096134aee5a6d1261fd3e11984a7c308fe935d84996c476389309bd362a43e5acb3785dc645147a0cf4d3084db5caf1c9cc4b57657a3d6a7d)
(batch 7 8 13 0x499ccfaaf07d1370f71c4c3d8e33a84b9b50a27c9b26e1067a4a5367303d4d90351a3cfad709f13e2aa14af50827c2af3b84a8c43abc8f0b08fa0aa4a894645a6cde09336a849393e8484298c9a24c8b12727126a9369bd662144284dc3c43927273984ba1493719b410b1ba88d72da2d9489326ce60b2a31465f0ce4ee1ecb479f56aa5)))
(br 123
(br 107
(batch 7 7 10 0x2164850a41cfe1f70946a4c46cfeb32324653e2328590b81a3c4667e1f51b2953ee34d93b1ec3e91efb11a3b81ec96714fb8d46b52462db1911931a7cf61f485a7c4bdc6a749852c949fa6efb09bc6492ced2608152c96170309bc66064f90346d1f9d84fcfab51f67997b8d362047f07f3da144d881246e310b074f84665ee3499e491a5d66cd)
(batch 6 6 10 0x888fb66a944954a9b2fc5083c9ed9ab3141464b3c1d9613365a1dc6af0fe07b37abc0551be8e18e76e3579f56a26c4589b2687992b8c408c626dc6204850aa09a671eec6798dacc8390971a9d9a9f))
(br 107
(br 102
(batch 6 6 9 0x91a5c4b81bce27d49abc90a4641d2f48d0e0ec1867e40e9f3b12171cbd26a309092646c8ca376d3dcfc3a8552227d96937aac54e29b0872a83997d1a0df1b12e25cdf374d8a7cb5271154bcdd1eab)
(batch 7 8 12 0x11a953dc8c85a3c4844b9c52a9f08732889a468746a8c39893a6e734aaac8d86d2bd5610249102ab498859b49b12984a4d1abf0a20874c9b6260c727147858439f64624d558397cb688d889b52abb0874a88d08f0852f0e72394a1c14a7d9ba7d461ec2232da3a6e859cc1478da7d0b38a3d3624207d28c849e9f11a42d364d5194b44a8fb214f9edc642c46cdc46a3c1a69a1ee4288a5556b5))
(batch 7 8 11 0x1664d422ed222ccb43ca676a50e64b8950731dd3c14d2b15459561bd670911e2948f658a9232970ca7b5988fa5c1fc972666e9b1664cc998ecbe1fc599e5968f1558c9152a66a7155b343f95e2467325d8e0fa26f118a85193abd6a047a8d6b114841666fa0c9c32e7a2aac725ecb3dc254a9f07d0fa51a1e260ab3f25e1b50f134252a04ca1cdb134251abb))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region47 : ClosedState 218 (0x2000000000000000000000000009100010000000000000000000000, 0x4492086080480000000000000000000000) :=
(br 126
(br 95
(batch 7 9 12 0xf6ab11e1f55e4d845c261e67043aad13579367515e44d8e44cb93d836893b88546387b2c72311f410a8cc3a89a48c862943848e4eaf087368f6b955aec4ae3a504458b93dc4405563d565b094a909156b92264d8955c9ee6a8d21222d0943821d767f5ca144d90326e1e4fd1340c9b3789b21c17d3621d5e75559269d)
(br 99
(batch 7 8 11 0x12a6d0874a9159a93120f274569ab924610a4594546cd28228e7f130994793e494721328b918ad0cd98a1466cd5f679028e0e6f256878e328e3e7b7d83e97c132cd2f895264de8b05f898fb226bb36a1e468d0a34e442cd50e4d6121348728c65a7c4392321d16fb43d9aa115a19c1d49e6d4a8950d66d4388d4547d8469b596a10a31b50e45ab59aab)
(br 93
(batch 6 6 8 0x98c546d0eaa10438ed1eab0f62bd1e10e5f0f63ed5e10d0e8f55a543687350a148f88710e779181032d4aae60e8d)
(br 101
(br 85
(batch 7 6 10 0x3ec2763e9512a5051113b1f4381d9fc21cea9d10e3ab34be24c0ea950be7f4d99c4989b6689b4ea1cdb3108d07b4e92aaf33857c7c4e8ec51e630327d0f230872565f3f88f4a8930f20bf477da1d9b15)
(batch 7 7 10 0x27c8f04fcb6ce27ea6b907b4f8774553626a27caa8509f43ab44f8479d6a60a67b0bf619aa75f679093c1df621e468d0cd4555e22aaf05b4555e2b4f88a90a9f7d9099693121e91c9515a089d544cd0f62059a4aabe6aa1))
(batch 7 8 9 0x26dc66f3abec7da8c22c8771851a1c499b5f621cfb38d424c492a841ee630f24a4947f36a1d36ab13a27cde26a4ea7c9a89d5553e6f518cd06b3c92a9f06a24725ac84391a45662511159c81d9e6625f9aab556b9)))))
(br 138
(br 125
(br 86
(br 148
(batch 6 7 9 0x11e553788545a8c23ceaab0a343876cb0931ae6f11626cea2aa7149a1ca226d2310e8b36aec1d62652887558a51468f2263b10e559b4a9a4627f2d19a2cdec7)
(batch 7 9 11 0x10ec70355c9191b50e79051dad8e51d274ad5324e96a8d235c9bc3aa428c8b9051438ccdaab17224c116c7668ab26d726f2463c89b3aa1cda2141d5728b10a172c7459bc1333aae6ea8f0cd55877b3445899a98a1aec4d8e1366689b459d5728728822d8f610b0cb4398eb890b76b43994638a32468baa8aea0f3b989bd4b4108b6381d66687b0849aec99aac98b1ca335))
(br 102
(batch 7 8 10 0x49b5c55a6c28d36b904d9d6c229428e2faad3635d4205b6cd49f92b13307a9851ae4126d743aae9e19426d734113626e636912624cca172710ea9b55db429f339a826d56790b955dd66361a3c44509362649b3a89326daf4d)
(batch 6 8 8 0xaf176810754d9214a8d798aac27f675b4fa127644fb2d188751364990e7d57ca4578873bcfa51d2747865abc93997295a86583ea3d466f5c90f27c5551ea310e0666d37a2d8ea5)))
(br 119
(batch 7 8 11 0x1ae9b10e0da8b21d8e0f69918e8b2de758c78c86592a1e4626e1ea109a89faad05720ab2923c4d4dec72bb0f14621d9663c8d4224612ab9a0849c6445c8e9a6d0794788f2d8eb3fa571d55ab4658c745863d744590e1ea521e266bf1393eaeca340891b5c50cb623c2e9e4a226c9336dbc26e8274d4d562ac4dcbc5d8810fb731fe9b0715398c5e36b5)
(batch 5 8 8 0x9fad4bf17e26d1b5ac0c898d75c94a2fcabc644a536d781851b342535b54cdeb507b4aafe0eeb)))
(br 116
(batch 6 8 11 0x1966d0879d51e51a94534166fa9d4db5c47a361af3114b98a467b0d74d8cb3a81af755f6828f32a953af70564cb3aa754a06b9bd3649a74daef1de43d4b1d)
(batch 7 8 14 0x15e9f14755b5c44d7626c262874aaadae6d13e6ba95f628c98b5dee27d2910f14657dbd3a4860e26c9309b98aacdaef92844ea70714617e9d8fd2655bbe3ab513e8189b1966bad5ee35c6b9073ba9410eab878d711a77528591dc711564fca6351322965a4d3dcd5f6cd1721b4ef21e75c755a13657856cb596a126a4ed354689b87bbc2b54a464465c73121ea511624daeaf9abed9b09))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region48 : ClosedState 218 (0x2000000000000000000000002009100042000000000000000000000, 0x4000086080490000000000000000000000) :=
(br 130
(br 102
(br 65
(batch 6 6 9 0x49492a866712548d0e42d23938750f68d24aa590d444764e43c3fa6a5d47842c863e4c239a042ea6a7c9e53f2d242918a7a1c88a6ea37d90b13652936024744fc8ca5c9e4b3f)
(batch 7 7 10 0x5908ea04be930ea4b502971013d830a1c1849a7b236269d54a2023a96412e399f9c51a24c8710e7512d3d93736a34f29b1020818fd35f21d5271f64961e8fa1c8fa5e664941ec8d2a6eb1b0a0a363f4327e7cc9cda0ac97687010e21ecf20e3594087b0fe8152c963a8f))
(br 142
(br 107
(batch 6 5 7 0x26f27296294872d1ea50e6f2121624e8da6d9c9284dc0636286f18f8e37f83da0c1ace2812353f3f)
(batch 7 7 12 0x2054f191035393714f43719a48787f9b8a8cf63e24c235825d80893acc59ea2891462cf590bb511392737a3e4aa52320d2ff538369fc0a66953819cd293169e4484d20753084e084df5936a94821c6ff23229a8d3099c87a3ea72782a63e9711aa735a6c8d8ffa18599fc47bfe4e26d4316623dff27338205664123e6b4b892a7a2ee6747e675126ecd852dde0249c9d4ef5))
(br 107
(batch 7 7 8 0x444889b453cdc20d5d46ca4468939b67f1b12a2548e1367924e47e7f4d36c84496464849e8954f51b3f8f94d11b1f13d9fc0636f112e25d120f6690ba4de42792353e127888fb91a0c23686939b67f2d)
(batch 7 8 11 0x13a3c47acc23c4799e4a4f55c338aa808738fa9c56e4248e8648e7a24d272ce81d0c8d90e8f8c852cf44d93e8d80813f94db51b37027d0751918a8cde433346c9091910723469214669a465239ec9df6ff08d7c90328646be499847d0e076f26610f03a192911a24b4dc7a064e6b8f896a7c94c0e3650c9b9679e92da3d449293e7f95d1ff43236df418786094750f1e6913794a344b9374fcb642f5))))
(br 122
(br 135
(batch 6 6 8 0x3bca516f43847e473966be42ec944487991947147969b54b2104695e7a50d66234ba29ea8a9c348698b883236833d0fe46c84f31d)
(br 129
(batch 6 6 8 0x4ad1b2527c94359c5c4cd5223c97a1c74a692119b439492946c92c5df3370871124bd7d52485df23252929de2534b2528d8ba424848b936791de810ef2fa363b41)
(batch 7 9 11 0x3f85459a5f40a3c51a0c28e971d1332b6b39593723456e82ef8fcb449cfe2972d47ddf25147948485063351f298b88d05f9ec9c95a4e08946d36975112395899b066f218ebfc25a451de25cef03a04336728da09478d849df3252a29394b3d8b846c9c484f20834ec9d47372432d11a2088d5c8f91f28d081389ff272f81962ea352d2e3b01)))
(br 120
(batch 6 6 10 0x52c9c8f92aeb14b011d6f92e204cd07559f8d711a5d7fcac11aad3a93d11a24eb33f2ec064222f0123f0b27247e1624eeb80a75471d)
(br 124
(batch 7 8 11 0xa310ba5842eab598fbac47a5a1069d51911096a871f47c2c9b896c7d0e9b75c94928831177187f4189ba048d47a95471d095297352b71b58622858a2cb62e2549b08d47a6f0f0a7a56829bc44aac744d92e0f29526e1658e2f2d8f840ce45be5b0b28a4fd4526f4f9ac45f64ac8bc6c0e7378da4e0c28d40c442349381d028d9418588d11a7912ba0828a36be8188cb49591a23446c9e5a2b2ad9bc7602cd)
(br 128
(br 142
(br 117
(batch 6 5 9 0x5ae4f3724ed707340d1b3d2663fe4e4fe5a23446a041d5ae1b64e92aa68259c4792749927a5cfe6ecd11e4dd06a3)
(br 159
(batch 7 6 10 0x12e23a0447e66d708d408938dc9399c40a5ca65744bdd4dacd1272bb2b6684aebab8b3682556432d2b22aa8d1553ac84f24acacaaa6d2b34311b33c9d9a4ac66c9ca2ab2aac86ce49c2f94b6b51cdc49d3e598792570306b4688f27478a35289f09754acc4086d5495546a3d9a1738d9adaf4b)
(batch 6 5 8 0xb309b599e4939ac5c867242451369f4693719b27127928e2815988db34a32432d06d47890a0c7b4690302197687173fd2d4b77)))
(batch 7 7 10 0x3aca54848f9419989b8b3a0c6ebe4dc0ea679fc6e4f1112b889112354b3d017d0339669271af192431f9a8eb24ea524e5990b26f279f859c9e56cd88cb4389d62670b4d45c8a0d650e7508f668f640c4dd9b275983893b6f0f22a4794788ce052ab975976222a52d06ba0d3a96c2d4b25))
(br 146
(br 52
(batch 7 8 11 0x4fc8915944935858a3d9cacc8d5ba0c7c8c89b136a512749b34ce24c3fa6cf2b30d66684080a4f64315c134f63f3ca7d064cc1ec8191a0c3890208590cf6833ca7c8590b3ca6d0e50449ec61df9996d64859063d83b20c43a6b352ad7)
(br 46
(batch 7 7 12 0x5993f0ac9551e2828f439463eeb2424ce4696b5c4b5ae13385b5d0621f1f13385b5d1e232eb0a5bacf31d53dbc1fc9f0e25055987a3d9a14a8f1669f6bcdc2a51e35d0e0438747147aa4ae10e53d1f3385ca403b412a94d24e2ad0452d4185d65021336ba7c418d73aa950e20c4f4436b8852a023878a5cceeb5905d9b6c6294793ae043c95b8783cd8c75c093f296eb2970fbad051eb9)
(batch 7 6 10 0x22218c210e430f60f6cd439244d91e43945526d0fe4748f5189d43a24498879c44a93b193d90f48c9ad6c274e23acd72accd3e0e48f3bc4d6ba93c7c99b5e168117229f335344da754b43849c9e4275)))
(br 142
(batch 6 6 10 0x3f92351d5428eab6f2369f844c6e473d19a09b9d44497e4365aa955303599ecac11acd5549f90f77cf4af1f02797d1a4dc3aecea7081d5c8fdd66623eeb87cf4f23ac919d6832e54719)
(batch 7 8 9 0x13d27b3926a5167b2111b1b12e4dca08974ae6cce23667b088dcd5599ecacad94a46e4e5048dc9ec29e92b1f70b2c2ad84795d6627ab975d066b1f2468d841ab2d79b81a5272fb5c8593526b61a788f13eb35864ecd958eb0833cb5c75d163256c30a8d4ad950b27e0f6cda78691750bacb5df72d))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region49 : ClosedState 218 (0x2000000000000000000000002009100022000000000000000000000, 0x40000860804d0000000000000000000000) :=
(br 102
(br 84
(batch 7 7 10 0x9890f9bbf42ab413a88fcb496c754b0107f1c4ca1f62588f929946d34820c927b23a6d0674184199d16096930ce7f479a54a24c8e895896654599c474ca22cd21470299d367f22e3f8eb12d16973ac44329251fc7b3683fc9c19522450d67b2e883404639ec4887180c74ea23c49b1c43cfe24cfb418dc9188b3788b1ac4590620e8e75bb92c1b682474833787f51d221c47da6a7f47c9cd305)
(br 126
(batch 7 7 12 0x45a5d1f1e48793121f353c84ae133710125d9426d279bcd4939c44aeaa43e62809863a75282a10933281fe4a5463b412e91743c43e6e98895d06031d23eb6c14ea9113602f849553e458219952e5041e60a2acd5420da0ea5f0c249994560e4fe6706b338450127f2e85d4f9e52281)
(br 77
(batch 7 5 9 0x236751218286111d569d46d849fc20a913a8879fcf6105489d42752620a75489e440c2e44448c74b627c50d0427cea91159fe6e6709d4090548b5c829058794320aa190522c7c3acae3a21e2599c424eaad0ea4085f21e313ca75f297)
(br 63
(br 147
(batch 7 6 9 0x44490a223ee137f0fb8491f82cdc52e6e296220912ed2e0b25057613357c8929112e9a44081dd741d8dcd28f5288297c3ca0c4fa0542071222833a95c0de229f0be0ace221e95cde9e1d4810aa719c88b955014fbe53a49)
(batch 7 7 10 0x414ba4de065f26e80a06eb1254b47ccde2f690489a6820d2a59bcf44163efb0971219bc0c47df30f75d0c45e720f65d8789692d52c450f1f64b495c24ae4ad8e23256a58de9e23e52c441747ca75ea88c3dd735))
(batch 7 7 9 0x11727c82a3c8306f4e884ab51e12150c1423c2ba7cf21d4814ec25064909713a4b123014163a07520a5c25a741d4794ba45f21224453af908299d220cf374ec74478a2be53a4993821ef94bab482a442571d3a87588841c3c42656757ca766a71)))))
(br 86
(batch 6 6 9 0x4da94244fe24f172b70909b244d33d3cbe426cf24050fa087f1176b86b9467a797cbf40ba913f89ba027f0aa1764a9112ed7016c24424d3252acf4f209b9b8ac9374be0e570908b52c06431d)
(br 82
(batch 7 7 12 0x1295941e9ec4b565349741fe562870f7a840526a920226eeb45927449fcbb1d2461531d0fe5f8f819e9ea914e368c7248f67f7a841a449b0f611e328dc23e4e47348690f5127f0d25463a4b58f36aa64a4d426a6a5f12d36aa4d71327cc9c3f8919bc4224420d523d4cc748235ca19ae1fd21938d71f9a44893d26f5d24289044c9cde693f82d8d32754c74bb05)
(batch 6 8 9 0x1332726c8b932d70b3c7484d964e17e2e26a42519b2c9d2212359484cd5f2459e9e44d88bbf5320be3d8ac2782ec9cbe7f11f4d9414ccf4f2f5))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region50 : ClosedState 218 (0x2000000000000000000000002009100002000000000000000000000, 0x40000860804f0000000000000000000000) :=
(br 92
(br 82
(batch 6 7 10 0x6922c2a51a11a8b257111ae35d16f12792311623c47c2de26911e8951c7447460c0d0927846d09a6a352a212ef518a70864a63f03426462a52111b354761e43c3ac25f6f5)
(br 102
(br 136
(br 70
(batch 7 6 9 0x958f27b0794aa5c95897a28a925e6afb1f61f634d140fcf33d4ac8c75845c8c43c7cca035299a41887a792561b60223cd2394a95c1ac8f9e51e106a91c697328e348c3686d26b4195a3c4b8d62047947c7d2a4306922c3d93e1eccea9a292b3ae6a75)
(batch 7 7 9 0x479741ed1e6d0474ca674584594535439d43d8339255226e799a86d05f516826511f15e9a2a9e4d2950721e8953284b99495268eb14b4f927a0c94154f29512a4b9948627c4aca613653269cc9a9e4ea81))
(br 122
(batch 6 6 8 0x206a906b3d8794264a25c879edfa2129b94a048fa424e487bf422d063d87d95d2f099a845e12970425072333956528d)
(batch 7 7 11 0x9521626c3a810cf7552a9466a1c52b2a3258ea0447415d2f359b92395890a5c35d0df68d04340a7a4cc4b927494db3f0f210675548754692f378ec0412b41b035513f392a90b07ddc4aa11420da52b093c88fc5c8ba1f3924648df648e570946824b179ca049ca350f02b408a887fd452f5546c8e3afd)))
(br 86
(batch 5 6 7 0x848269e52efd09b12efd3c81c52e6b202654688f2024689f45c84eb1d)
(br 74
(batch 7 7 10 0xce7b07b0614bda61279054c7d233d91722f450af094ba342a82aa7d460b69f4b84ba174d2631934854c2cba21c4b80e5c69722f133d27e4ad1623f9b4bd9d1b110269edfa47c91c842e901103097ecd51af5)
(batch 7 7 10 0x203350d645835a5c8a79091116790513382699c5f4891721f094b9166b3d26a26b172671d4792323a53d768f538fd4a50f2470943880d052303147a665463a43c91406827912e2a9031b481a5e466b9e845dfe971034d66e1365912f03a0bac4a4e22828b9e9398ec8e42f5)))))
(br 93
(br 86
(batch 6 7 9 0x8b92d1d4a77592748e121a4eb26be4718e322eef84884b8dfefd2022033d71887bbcff39943286a7758378fe5506b0d629d0d4e1f21764a559e9e43c98e47a8d231d)
(br 74
(batch 7 7 10 0x23c39bec369ac3ece709119233237181750e8923208f819e93d5044ff0269469b5f6ff1027189f23c7c8561c7431ecae870ce4c477be54e1def92b9ce1248c919238cb8dfefd1fa14e898791780887a3c438d67b9a84794f0f0ea4486739c5c43e4639847c3dd643d1b2fcd53223e21e42a906b44836bece61125d43a360a1a4584e28d13221e4d7789c415f610e8d53c8c8d9418ba4df2f5)
(batch 6 6 9 0x2247fa64848a348a841ac874787f06b34a3c218793586b488aaa74c8359cc48a9d42f51195089f1ea60a1c3d50e3fd328f8088f9017f87f48a654f05)))
(br 96
(br 130
(batch 7 8 10 0x1166721649ca6c84ba5f1ea49c42cce5d7da0c236909b450bd41dc7cfea713f239010f61ee3f1d20853cdc8d91c9a9518ec7c9e9b06397c8488da32c7489adf604b86b12bfcd2fb4490104f4889eb569125a1ac9bc847e7384bed0640c8dc044bc7c13df70904f9b835ccc4ce43377d821c8a9f80bfd368d)
(batch 7 9 9 0x4dcdc9e8bb2b25a9e9ac46883464eb0113d3cbe41d55910659278248b355849594b602a511622d064d5de1327f0fe8303fcf63a1fcd29b2788fab248df26d4387f20c6d2069914a23e5110f9aa8441d2c144db3d7ca1d3af5))
(br 83
(batch 7 8 10 0x23a235ea9d2023fc697eab4444adcac8ca127302fd8d2b88b5dfa26b1b0a550c3dea950974a87f0ef2a834a64fe1cc7f2ec754a12b7f92b8493780c755b211ea4c93326a6b848a863323202974a89111b33a342e86d46cdd010913fc954b05)
(br 65
(br 102
(batch 7 7 10 0x36a85110a136a0428502511117ca070113524f0f7cbd427e829b426af584a22f99391112254c9646d71ea11b030f7018e92d11a94a3b238480f53f4a89536a5a6b02a40f413acc6232b054a9f2309ad3e5a53e471112d7cc3f1e48ca310991923369231234cc450f2f9cc46fb)
(batch 7 8 11 0x10f439ec51bf42667b7dc14212735189185d36bee0a0e6a33e5eaa124e8b84dc9b2314f919ee0a991478886d43919296a39a5fe10193c449aa4b176b821e89a0a35ea2329f9b47f9110ea9fc8cda4ccf6fb24e49646d782a540ad19202a1c264e50e2e3fc46b5d0e0f48ba3b311172f84faf887d2d0e164389548d51be5ea9d0adbe6123e47ca1c234d2ff7e84f9e436880945fe732563bd4636a463aad))
(br 107
(br 86
(batch 6 6 8 0xff07321e4a08b969f6cd85be41d47da1e6a08722be64a0ea8b2363b0911d4b9192171d459174391d3e51afd)
(br 74
(batch 7 7 11 0x4b43d89192efb46c24a092129f2b7d839952759887b246a59283d8731ecf29926e27f4f8087b1ac3d886566906ba787b12e6b95a365b1124e2632785895a262e42d172623993135c9cb396d2cf3185cae22fd29a485fe3f4a0c062e12e8d84bd48d9279b92124f414d41ae4f4f4ddf64d4486b70b80923246f1147859b64b05)
(batch 7 8 9 0xa322ef523246426947377dc1442d0e1954622ef97aa74468931bc573688bbf491c14becd0f11d4de129489026f3690b19c25b05859b428f05859bd16a525651822e7351a85ea08d2fc744751a21c8ea05f2f54e8809bc1bc868b28c0df1d8092d8bbd54a89)))
(br 119
(batch 6 6 9 0x7c91a1754af510e10f2ea85ea1038ebd53a0b22870b279471d52a248089bbe6124d5fa0459754b091092ca8e3aad12724e444a6737e8238f6a50a6c248e4254135a35ea95)
(br 86
(batch 4 9 7 0x42c9ac241954a10f5b42c9bc3e6af919afd)
(br 74
(batch 7 8 10 0x9a8d67324e51cff8d85714a5387bd43d9373489bc45024449ac2d4a2234f5bc1ce233312796c2c8e404469fb0f2da29f3f469374adfb11037c9dfa4fc3ccc6230b2f88d91b25e6a8d08d46e9e3fc9729e7395c44d6cd2463980708d93c2c8e14a03d5537298a511aff13f23c24c226ea50470dbfcf526853636ff1fe972363fe66939b4d705)
(batch 6 7 10 0xcd13e1cd2251c85a336743854a448b9b94c8590fa78fd98a3221e66896c8d1b82d3c6691942d0e46cff31ad83abd4fd11a1fd321847f059b97c4851b14a14b212fc3dea89))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region51 : ClosedState 218 (0x2000000000000000000000010009140002000000000000000000000, 0x4002086080490000000000000000000000) :=
(br 90
(br 122
(batch 6 8 9 0x22a8311522845a688aa0c9315457c8a9b249e43584999c3690f536728f3fa0443cf621e790fe4b4f28f21e3ca9c6a8d)
(br 125
(batch 7 7 10 0x5d4568e48d067a984a924c29b1362b48593e5a1249b0f2ad8fd9c4a84ac555a0d27b11e569d48d2c83fa3c9540a5c8a92e02095cf2752be814784b53533a543a8791a8adcd6228f4687323e6722a23cc233d7d373711547a0210695a68404d69501547966721ff350fe8f087ace6a7910e3ca555b27)
(br 128
(batch 7 6 9 0x6d10695021cd61ed152a8d2724546d23a35529642489b2b459472750014989326e9b249162a15b590cb518e843934452365a791418a8cb08f19d1b1b4541947212847a54920b21fcca8f2cc1b2d9c823a5447915759672742e2281)
(br 143
(batch 7 6 10 0x13585ab52a8712a8d075438889d51e2aa874a8b0cd51a6113605f0a8aa9254a754787546964338752b50e1fc8745c65d4d1e4d42a935b09a52a2c28ec451a790fe206cb10f65ced1747888a1e0865a1ad2b5799d2a81)
(br 64
(batch 6 6 9 0x27c216474fa0c0e87f0740ff372d8ff1819ac3d9659aa91b20650d967f32a3c47818e368f1388308dc451a8f2191740c85a0cd695)
(batch 7 7 10 0x6d1113aa3c2ba544b5068d03da6e2a45423d179c9244d93712e3147ab4ea1351ee675511d5391d3f8d51a590ad2c88d14e83a18975988d4448dc56c22544452a8312e7f0731aa36f26904d9166211b0faa89b1517fd563a4462a0a33110b4a8a231b1b22b613aab40dc112a8ea42d3642c454a89b479266a79))))))
(br 86
(br 89
(batch 7 7 10 0x9122eeb2a624682425179691b45c5625ccb25b752b87508b3511775cdc48b2e3b1f0910f2499d62a11d11eeb3f9a54b0122aa9867818209fc57cea8f89c246bea548e1e07f48a962f2b0849fcd22965a57ca50f2498650fea548c9e2a48d1f12db1cdca789bda45a592469396b9bc24ba9538fc3e6afb)
(br 99
(batch 7 7 10 0x10f0e60e75b2fc2c8b87948826e5b0b23b033f92d1145186d85d6c48e2a3f62e4d4570ae090e2a385b2d0f1f25a294504ca0ff4134a44969c62b010695288b0aa9d4f220c93a1c91a2eb70927e1ff5538a4e244969163f0b0794889cccc7343857d4f4ec9d070f9a92d22c93a0c818994187146c4df0723458650591e94132d7d224707f4b8834c83ac8d350cb2d38d940c4a6c250e48c71458b62afb)
(batch 7 7 14 0x26a0f8cea70670ce0923b31cf419ceb311a8a726d2245d2e790ce83094c3e6a20c18e1e4ca9dfe7f14e1bcce26a690399a54e10c4dcea6737a5422afd8ba5cf24d46342d033f8530a7571fa518911c673170f207998bf6470343c7c2369b8a93d8787196c0442e669190b8f827ccc14ea685c7ece2471543c438773523e7f4b84b62a6712613851339154bcd440d3b8f81c4ab2d8a9fe6efb)))
(br 87
(br 74
(br 122
(batch 5 5 7 0x2370914d425f62a2bca049aaa2798dc9c2bf378aa369b)
(batch 7 7 12 0x751ecddaefb22b011ae42c3592f23136634091108a34c2d06216818088b880cb616818f841c9c27c54092830aa67408d738cb5f79111e8591b043ce6470b8f92313324653e6a718ab5c217650d84986c4f017dddc418bf20c7a20cd6115a7aa70b6b90b80865c2c45c5066a1ae5b0b1ea0491a364d496d0616798f8238573ccac13d02d726a48c33c55af0b12b257156b82f9d4818f92b9ba6df673))
(batch 7 7 10 0x46c3d9393ed1e4d99c949177ab5c2188889b85b5cf62fc21a6d0232c434795418cf6498633eccb4795f256fb216d74d88f08b5fc8c8b91b4088bc8e566303392df693389d428df625b2b32cc611f2b3ec4387da1c8f0b41a94438630c65f4087503d65a3d1396928a04e224e88bec256fb9ac2d064048112b3ac4449c6c8fc2d369d))
(br 89
(br 78
(batch 6 8 9 0x222124466509b3a91b0fe29c5c18cca17c3f994eb0f9ca4443c8a21f351361abd4ea79024a6aa53d43a0be80b1c2f8c626c428894c1ac2a445064926a048793942495994a224f114d4a2994ea71)
(batch 7 7 10 0x830e2631ea3d58e931518e9a43f9392731f7ea04938c74d89309b24d8e633889a93726f018ec142062b7e89338994ce46c3f8d47e994714582fa6c4ac98c7e1e2471f81bf4f27526a4d46a21249aa88b2c8124ce1d256651f68b0de04d249d4fe9b408958fb45c8e8f22cd21d535065339fd22a5))
(br 95
(br 72
(br 76
(batch 6 5 9 0x42c5f041cd49af5026cf223102138188b0e279499b442ce241883079358d45191620c8a28c4e7191a3423c9b88c138182fa6c7d9c52675)
(br 126
(batch 6 6 10 0x40e9a40c2d703a9d54ea26a9526a206678e9d421e462704a9d66248e0a6dac91d26248e3b0326b0b20622e33e264627a8c7c859150e24751b554c6472b)
(br 56
(batch 7 6 10 0x16924e2470395c748e8919b62b3d26a54445c063a26b1f42c7da3e4d5972311d328743a88fc744e4f4db3b228ac917b5829cd6278fc74b4a0b3546e2443dd64d4758a93d4ac8f92b8dc7443e565463f351790b26b4325643e6b1b26a3ac559775)
(batch 6 6 10 0x950794a840ca9c7ce66f0da934d9149a86f239354a91d3f847d96c720a81cdd367510365849c0c2c92b1969336c6cd62366d2067953a3447e0a274fe11b9bc153621))))
(br 74
(br 57
(batch 7 6 11 0xd701715dfa630676ba6c58c9248dae35c6f3d85326a7e9046a45057118532fa3447c3c8e5fa26ad74d8830fd2490c104f235228202431194c93469843c89e8e422e353cc7dfa1b42b86d238d51a691172fa04094d232d1a35d2624d0271)
(batch 7 6 10 0x10b21c0445491c45d648df6d712d09b0a89c7d97d029d2169585f4b62a11146c063626f2b91a2c23c4615d061ae3713c8d88d1b95d261f695c5495c9c8d88090e0620ebe85d3c360ae18cce41cac9da2f0f6584ae1e42dae7b10bb09bc0574ccb4f56ba0e4679))
(br 76
(batch 7 6 11 0xa33ac989432594f030e24d9531e51f0f2a681bec48e2a11e4d49620c9b0ae55a0891cd6627913650e6a7f87bd433885a0c339154de23033f82b9549e8171a84f6e30f2ac54419310af358789a8d51a753c8319e50b21620e1e5506a754ecac8791f0f30f759311273aa0e16235271055187b319c43a90f7aa0e46d7)
(batch 7 8 10 0x80914298419ac628d202249d40d6154689a9d6221f67aa34474eb11298f5249e41d6220c7114749228c9b474d64acf541a04445f643d3540412c831781c2ba4dea1345465af54088e9944d5ea4d1ea23a65259352a81ca202f9440e15d1b3514532c74ea71))))
(br 72
(batch 7 7 9 0x1e5270f53ca3447c8ed46067f0fe11afb4ca0c14c8da2a85cd46a0b285a367247c09a6d40bed329b1598d91b7a89b101a1994228ea23633d0c19e867532ce62a4149d8d7acc3c235970b06a1c9060673aa3596fb08dc16a22370f9cbd66a71)
(br 76
(batch 6 6 8 0x7541c3d0b0fe87846c3c4695d4e40d371f1355b439d0c3ad561e18c7b07b339d47f4d82bccc2232d9197c888718a94506fb)
(batch 7 9 10 0x22c5907f809a48d0da20a6d4387b4687f20a6d234c20db0b1ae1650e490398a73726bec4386d8584b964f70140a6c234373c92326a8d11a8792ce21d431a163d8318743eeba4d24a047d91d3a88d925ea792be20247e6b1b1eb2d999c5361eb032464d52d87828a472d88bed069d))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region52 : ClosedState 218 (0x2000000000000000000000010009100042000000000000000000000, 0x40020860c0490000000000000000000000) :=
(br 130
(batch 7 7 11 0xc11063d53626d122ec37977254a9a44d81da1d12a521610bb4c054a1268323c43c1ed4a599da6dea202a51018d90f11234aecc62abd64e6d1298f82edeb2da68611f68326d828d236023e4b5936d0c496372711f47a354a494ac86d19a94ac8f26f09bdb4df3b4d891b0454eb253ea31b2870311a4ceb22db43a8c5deb1d)
(br 81
(br 165
(batch 6 7 10 0x219e41bd021ac8fa055e0de77a0d4a9d125809258bbd406335abd0242d122468ba16ef4193b08377a3eeb22ef54682f88b97ca27908e24e2e6956cb449e028187f08f7a9018fa362f1d)
(br 172
(batch 6 6 9 0x1e4204aa14157a24a29d2020ab258bbd4112554185f47d1a569312bc9c9c63be620e6ad8fbae1688cb448dde80a063bc7ac7c1a662f113327cde2f1d)
(br 179
(batch 7 6 11 0x1df0145432d0246c5c0f6474fbac45c1adde9f40abc0b65540857c5c18dd7371e8792943c8811854b1d05f11c6af546a3c93a0614d77cc475bc43f8e33addf378b80c2a52bd023d2161df1d42eee38c46d062e598088710e935da247da161949f75898a6eeb06f71892966024de3aa58b810cd29f0fb93abc44837a053a1a51aa5238fb4948d43a0c10e469e4234f242cd23908734a4dd6ad)
(batch 5 7 7 0x42d0e7923eab8833d471bc447ddf2d8ba748890b23b17a19173d478c763e8d))))
(br 74
(br 165
(batch 6 7 10 0x830d6af17605b43bad5a6914d9888192bd40c6478d8eb1d68d88849c8f57923111b3bbd1f54dd6878589c8497a9962f2d)
(batch 7 7 10 0x9bbac0f2eb569a4959615b55b150ce22f254e91af511738c44676fb57840623450fb499149887249443ab5266922e444aa27223ed6354451a817588ba4c3ec9246a05eb2d21e43d1134893c2d11579311558fc2c918989a55b0f267117582aa741553aeb1368f8bb36875c2d5a699290f23c43cd29b235eb59))
(br 67
(batch 7 7 10 0x4d23c9393987885d5622fb14a2b523859391d6ef87c7c4e616b6927568eb1179cbbe460ad77c5c8b88bd04646cf3b778a548e3f0b96c944e60247c338e64b6a73987881c94418a9bbd1f2d8bbd444616a181b55b0b8f91f06552c2e023bd0320648ddf1124e48d5e23eef75c5c478409b50623d27578ad20c77a861e55a8f758818419b6ab674dc2e4a07947a031715d98c3deb4b)
(batch 5 7 8 0x8f11e2342cc2a25a3dea5f11eaf10b7592b2031d2362b51d75c962e37)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region53 : ClosedState 218 (0x2000000000000000000000010009100002000000000000000000000, 0x40020860c04d0000000000000000000000) :=
(br 86
(br 126
(br 89
(batch 5 6 7 0x212711ae26b2b47e1e26e0608f489546b9467a79)
(br 93
(batch 7 6 11 0x1ff1512392c5c11a8b3892208b38a9e462450b06bd4e4e4f4d78b86bcadfe6706948a9ce69524608a6f488736ba8c36833b5d26494654a91f469252b284c7c2563e25ad792884e21096b91432a352287)
(batch 7 8 11 0x12343c2446909439a487891a5448e6a75849e48f88d0a71aa963aa6cf22172520684c7d0e7f0fe45e6e48d0ea323a0de7922a4d656ff4740d7230db7d3cc24d228c1949a9522a4447c3fc95366b86b9d487925109c43a9e48f9fe6bd2d0e42ca19ac65a468735d46c7)))
(br 138
(br 158
(batch 7 7 11 0x254d2830aa870e23ca5c3ca2e8e8ff1ac09a791a8b4d220c26bbd4a9123a4ac26cf22648f35154d27f0f223a7902aa44f2353486752b043188b954938ffb4871c9e82794884991671246792889a8e2ff093c26d235123b0a5a24e122d737e56825534aec244e61fc2447a5534823e4e9124631835d7c8e8919399e6a244134ae7f2a9a4f2b3)
(batch 7 7 10 0x1fe910ea1e46ba4c93bfcd2bb11f23e87ab88fcb62e1e4d712a23ce33ccb48fbec21ce221cf2515d8459bc0d5226508b14a8796943555f655638871231d10621c86c70938e95f0734a8953cd044992a254f32d34aeecea3))
(br 142
(batch 6 6 9 0x3fcf112e24ad75d9231ae1a5232721281a2e4b5991f26f01117acc958e1662ec59c24ae929567a79081a5cfe2354a1cc974890945d036388fa470945d76a3)
(br 96
(batch 6 7 9 0x42442e820c69a62f3d759e475a4e49e1642c85bae062179111f75836a9617414f442ca122d665a42d0940e4687)
(br 89
(batch 5 8 7 0x489a41a4fe4507f0fe5548917288d70fe9b3a89b0fe911467a79)
(br 93
(batch 6 7 8 0x11b45c6364f0b1260da8f3c92b2d02f995220ce418552b2324e4e52724e6d7592748c93b5e1625612750918f8438ef13b5c77bae2e1deeb091398ac8ed0ed78583fbbc38d64b091facc8e1245)
(batch 7 7 10 0x10b0da1d66f0921621c3990f31528a708d9cd2b3784a444190e47c77cdc1644e2454b5584a8c2067f35cea42491c5c47c860ea4504a4f0b20649e2e16c194459d4a60949e174b43842506213235350e4529546c7)))))))
(br 82
(br 89
(batch 5 6 7 0x4898c2688b0927f37cec09b27083269548b4c9044791646cfe1fc124fe4d1387f1d67633)
(br 96
(br 130
(batch 7 8 12 0x94c74818a1cf61e48d1722f038ec7c26c8fa9e7623e2ef50831071d1e87b184879a48f86980cb41ed371d2689e93b96da448c7ac3e7a45c65a3e3a11e7b22c5a23c4d9427f27a8e84b50a0c2359155c49277d881c764b29369040b267419030cefb3991b40d9643c8fc9e1646d0f21e93c048788f93c2c43d973b0ca2071d6588f49e1777138cc85891c3e5a43c8fa4b039e89108f30c051a87)
(batch 4 8 6 0x23e9b2c8ca29c36a6d3af5))
(batch 7 7 11 0x1fe23e373713b82c2c46e124ae2e4f52b0da2c8474cbd5458a92d8ebbc25b0f2072511f81d2dea13c81846cedf6f50ef3d83be5acb39c754632c2048791b5c3fa061fc818cc87cec4ea707f8e84ba047f236271992543849492879d84ed966d23e7385a6e0ac7)))
(br 78
(br 122
(br 95
(batch 7 6 9 0x4f5af2726e52d1d48c6c4d436e251a246eb246fb6bc2491891cde3648e3e287678b89889ba1b1d238ec0cb59618f892c5d1f8193724e9bc941cccb2d8dc04968d73892d408b7bac8fc6e6a1cc98c0e2e4b4969c4318e7350e6819d94f49c39c6c106d7c4840df5822fa834cd0e470f)
(batch 6 7 9 0x4053721e4f1258f93123e87878a39bc0c84bec3f906369034c91f0652065a50d6787bac77c8d0ec11232470344820e4e5f0be7f25a87a6c4748bd4c2244199eb225928498d4494ccf4f2b3))
(batch 7 7 10 0xd72243a90e9b09ba6e4b031ff2314b26e3a5b46bc944acb2d6e6a3114192a26164251d2222461eef22e22f09489172855f2b125849038ec7e46bf22e26ce240c4889192c5caa48c4c6570f1370302475948e542465684cd48b3d3c88fc8c9289292539a46471722e4dc0d7eb3))
(br 74
(br 93
(br 126
(batch 7 6 10 0x878fb5c4b5af173fc213178fc8c9389694339b5c41434a4daf171172cf536bc9e4a48c57a3c9693582b5e3f0b15e273237f84560b3b10943c8e3ee323e47f1e1af0b1af0f9a9177f84cd229f17e9644535087bc66a690244f6551391722ed77f91419cc219cd72a884d8cd28d9e90943ca9c440e71757c8d7f2b)
(batch 7 6 11 0x1b41f73d47e4e17f3b0fb9e8872063f2739abc16d0224a815791b0922e7d82b24d9a98c9ea364614d9aa34809238f959159369a64b2d85b5c3d83d9c6460ce790be894987b1e40ae553ca6418dfe691121693ca666b2d26824e7a571de14e5f1e64e631264b4aa779a47f9de753688908a0e66d3480ccb48d83c9361f353fcaa9907213e3905a117accb4726d0ce368f4e6349c51af5))
(br 95
(batch 7 7 12 0x1067db5c9290f495ae8b24e49c2269a6936a4449df624f3f8588bc6c6bbece6af1178d891bac91bedae47d030f63c9174249346b5d4643c43cea43daf3b143234587b0ce43cf66929a3a9b522f51ae42cd7458d72472709a42448e1e15e16becd4721121d379a44259614c819cc8191740ce61d3783088b9cc5f099191522514516572304c8732fc5646ef27e23f3fc8893c7d3fbbc2d5efd)
(batch 6 7 8 0x7da129f21246cc64d88bc8c95a3ddef515784875256ff0eb09c889ea4b172464fc24ffbb88105e40cac4093343a0c2867228317959d4e6fd)))
(br 96
(batch 6 9 7 0x46c4f491c3ce3092464cd238187323e2f1d27a09b48c6e3b0113e2fc9393e831069b13641a4612fb)
(br 76
(batch 7 7 9 0x6bc7c48dae08bb5e46278fc14888d75191722eff06b3491e7922ea37a839cec4486b53c8c3988da7e7627ca79192e0abb081c7485cd63e2173526cd79591f48c6b87b3ee46278291f13da9c3d05146271039e882cb68622e36096a8cd7170a8d7117430871b13c8deabf)
(batch 7 7 9 0x81a8c878a38fbf49a8cb24f371093392d8bc7c1cd46f51ac14425464243bcaaa37e86758436922a70a78fbf60abb1ae27a409b69a29e5f32df61cc8b2ec425ae1652222ebb1f6d736d35ea2474326b1f08b9acadfabf)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region54 : ClosedState 218 (0x2000000000000000000000080009100002000000000000000000000, 0x4012086080490000000000000000000000) :=
(br 102
(br 87
(br 113
(batch 7 7 11 0xb923c47a644dd324053788a5421c50a0c2e4666e0d73513541a749aa86121728124c9ba84204de38a662a51101116285073723841cdc47a4f931058c88f264b98ed8cce23afd23b059189ba2c60d3733840a8447a648f3f04c91e6e4051d93d9e2a6d09d0c605b31a3d020868f0c6404ea9d41c9c8e1d41d66b0b43a943c89b89a7140829a7c2d9192687929cdd2a4a431ccc8e863a3cad1e97)
(batch 7 7 11 0x11e4aa2ecb075549962548391cac41646059e4f41a1c544146b4f8a0a7e872365bd4858871024749a23c8ea168321a9596e904ac8d0540875115424ea8152848e2a8122a85a94216992962a4de227524615488aa6828599e7222b3f5348d9194ccb31114a20d5305809111234a9cc216a593a0e56fb))
(br 90
(br 116
(batch 6 6 9 0x11b141252f50e2858fb8dcd51a1fc1667a8d27e8352c8443c115078906b410ba9ecb246c9cdd4561652941cd51b192364de322c220e828d253199e93f48449c6c7d96395cce6b11)
(br 122
(batch 5 4 7 0x22a8f11f2724211f170539ee471b94a348b92394891a364305)
(br 113
(batch 7 7 9 0x24e6e752541c66e8113d20682791192391d38cfc48d0611a7913e1751a83097469c66e40c55e2a790a6a9e068d8cc14369024f51a2ab4312746c644685d0ba4340899dd4f3418e9434551947446c860b01)
(batch 7 6 10 0x20d1b1123a23a9f339114f424e9fa1c767e1024f51a88c9c50e6f1db3c0450c4391ea58a91b4f48da7a8d12a255264ac4b8614a91ed79986bccc12b0b8ca576341cd62211900e3a85349cfd1a8f099cfe8e6ba0e0afb))))
(br 92
(br 122
(batch 5 5 7 0x3d94147a448788a9fc47976528124243c2ab1b91c866a11b45956528d)
(batch 7 6 11 0x11122b0114130612f4346c249590f4ad3341c466afb08d15a0fe23469d63a2542ea04534a699cf65a4954ba366a266464244ea8d9fc760206d35a351d0758c84d5352e465d7358882835f3ca5c93a6e9aa54458794a82f86b8cca52275111a084f9fc5326a719b84acd5f6818ab8c9188ea34273438eb5e6e6649ca3a9726b0f2a223a8b9ae6b239598944632fd))
(br 99
(br 125
(batch 7 6 10 0x11522a919ac8c048a1d971503f9a62a514a70152ab4282552984d09ad0e1715099d0e2a84a94e6a11111110c24ce871585a94a611a4ce2a6b212243551339ad0e2b0b39a54111a7aa4be2228acccd63f927213236588d12b3dd8cb7c8c4683)
(batch 6 7 10 0x1271420721fa354f231962560657c29e7eafa86472b1398ea1229d2e122889a48e91b0862849553c8e6a8d8c9232468312a57e46cb95ba482895a9e0645596f5))
(batch 5 6 9 0x7f10e39a9452a021275067a24c4c8ec4c90e6e7f07f9e9e62ae312224ceafd)))))
(br 130
(br 90
(br 125
(batch 7 5 9 0x6b8954f88dcfc4aa7e8e6913e27e6a27d1e1ed2a1e452a0c35cf60f28f0f695bbcd67a5d0834984866ed74d927107290836bc86ee29a9ea6c46eef193d9b42ee322533f8d92926a94c8c94c46662c29ac06428d)
(br 116
(batch 6 6 10 0x99c6d4e890fe44a944ce6a91a3208323cf679043c8d3e719e9748d93508dccc8d91b999a6da751338ba3283a393f1439aa7b1b6b891d448dd049eca61e8d)
(batch 7 7 12 0x24e47686cb04751f4329f3fa0a7b1b26626a90a36b6454cec76861159a9349488b9351a4a499a3a8d238a8d346b4315b87a42d79b84dd6cd71061e4ea474d3030db158c91711d468f34325226f192671d41c0c94923a1c3c4189aa32693c8591a54b159eb8c4849bc0d9647436a94475974f20737479236b849e2f410894ce2e17180a67178d92991cf49392981a461266765c7686f5)))
(br 70
(batch 7 7 11 0x11d276cb2071b23646dae46d23b184191b4a8955299eaafb24e1ce46254a9748419adf71920640d9643d1b2524a63acba18cb9b88dcfc80c8424646e665324e99a4e7e2670190d342452111214d1f27369231372199d75f6c11236b9230fd91923549edc6485332b6f10534f6668e95b90b8e022424853f2127ec8cf6e38c93d27a8c9294064f3f12a48c1a67e29b51adc9e7a1e6028908091f5d93b05f6bb)
(br 74
(batch 7 7 11 0x4648ad049388c915a0d0e8e830e3308f53f471887919c49b44a7c7d9520fb93d0426df74d36853c8dfac707dd6e021f6551e46d15b53408522338a8891cd3e4047ac6d233d9743d88b9f75191891b8c20e465f2028d8e3919ee6a13f44901b3bee4e699e9231c67512329dc62466d7d9a632bb)
(batch 6 7 11 0x374491b47aa419ce938d1e63036a9c53d3dea2aa9b7db1c0da11d36b2ceb27039c9e6ea71fc26e818ea6dea2224d941a69b5f6c1))))
(br 122
(br 70
(batch 7 6 11 0x2069acad1719695a37291d31d0fb3d8878fb8ddb6b72124e8b9011fa247418e9e4919358ba1e9640480d4480c3c94c6c2469a46d2335c767a22c973ec46e675b11654c8e42b91278b89bc5d039089192365c5c16439c8dd31b9492317495a0648646798ead44cc999e65605c9e656f18d890c5c0b93ccae3a0a8cade31d8dd35124ac8b917949398ecf429ea78dc8646bb)
(br 82
(batch 7 6 10 0x15e831325d10660ba446d729510613244914ba2bd2b2714e2e441d0e062430f05f43c55f67f090ae52a2e54d18e9d3d8b9246833a63aa91214392a21c590cb2789d2888aa074126a24749a56a19c36a1c3ed2e955c8a1c74749a4439b5829b)
(batch 6 7 8 0x4da2429d2626c4f9750679081a3e3a8111b63860ba63a21ca08c794ba502224c14ca740b991c5dfa4547e9f646c8d9ee6a23cd708b91c3c919f715a0aed3295)))
(br 126
(br 93
(batch 6 6 8 0x2473122a74d0423ceb1d21222f232a9232471943a34283338a915918d798891b8e324642823742513170d243cb3c2d320d799d054b88aa65695)
(batch 7 7 11 0x3a4456229508a8eab48c93544450ce70b15d888a3c669b0395898a4606d4a9a4ad97d9719034c0d235681d50681a6d3a20c41a6d2328e51cd3034acae96254475128d23298c0c12aa73989512b9a9324d52a8d34c8dd2c7053c8d192461fc87915c73d4692304b9e4d32b0a5d56568112b458e34b8aacac4ba7e6e4c454d9c2a6074b8cc452ab9))
(br 138
(br 86
(batch 7 7 11 0xfb1f6c72e413134aee4e991f612ae35c8488f27f1c6bb4c85dc043f83c9457652bec3c89ac9cfe22f4126218c95a0cd576528ba8b5a19370835aa6e9e798eb8cd33d0cb80a322e5d61fc4ceea79534989239b89317652750939a576997195d5844d8b09b6176d1262ecdc24e17551760bb419458e991062e516116c10fec72e87f1725558f0b43a95f721)
(batch 6 7 9 0x7dc444a84d8f34f0f275718348bb117dc840959abec38cf31d34cf43ac2a8af448b541becba20c57a24282b97d85a8835cbee9a6d1f62d4afa0cf50e49cfb03d99d3642d16b91217db1d2aa5))
(batch 7 8 10 0x4dd2e870138c2244697538cac46975e321026d6b438093719687cf43ca6f017188c96a8d23211719aa8d7083b9cae42757882865553c8c48875a3cea1c691246999eaec484f226e690be1273734b8cea0732f9542f87f2426334863479d51ac174ab4246d70892e50648d2b6b93de245c9cd3454cdc409361d44ad3681a0895a6c2066e8f46b05d2a5))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region55 : ClosedState 218 (0x2000000000000000000000000009100002000400000000000000000, 0x4092086080490000000000000000000000) :=
(br 96
(batch 7 9 10 0x7163ace7324c399192f87317e6ea118e8306620c4198e23c832f8ce4ea514747c6d388912425502993cf491a161ce5a8b0567541c248b87a4892d22e7dd6c4d62e5a5378c887cb6468384819d3691c3c133acc5e871b119999432833b8bc2e3ae9)
(br 90
(br 122
(batch 7 7 13 0x32c28753acc8c478ad92c39cdcadc040d64ad467a1d3519bccc19d4a24c3a6a2674bd0d964f52d91c5c91a42fb11d164f3032a248ce251c74d0c9685d52c7c4d86bcf4534f652c7ea29389c9fa9a0623ca508f9eba62f1b)
(batch 7 8 10 0x96c3c3346b97ce24ce83170939371d11bb6a96020b0cfdc6d71af3d09b38c763ef104465a44ced4a0da3da0c3895b5288c9c4446668f097b684e7f016690b12a29e7b41c8c3388f36c9ca392312d47d4cdb1b6bbec65a4647c96c3c52c6c48e7a246a527a4a6da5587a0c8da529192346e7a2373d8fbc5aee9))
(br 93
(batch 7 8 10 0x23c23d1b6bbc4439276bbec508d74a84592d0cf3d41a847883108e697aa54ba1cca74cc8c1423991fa3bd6363c61611b6bbc67e12b0901adc6d78fbc447e1ef5919ec9687da8cbf23e3d51f968731b67ad75088f24653c9c731f618cda39b5d323ec1750e21d4ef50737d94e0da5d43b5d2a89)
(br 95
(br 125
(batch 7 7 12 0x7305466b27ada443aa6499933519098f89522c8d82692a5f63cd567a381d555a3b346b8d651cc69991880901308533ab3491b5e7e7b1236b8fe54a24a089b9492724f231c5222a448c9e02424265226b2862472da3c2dae6d)
(batch 7 10 9 0x23b0b0fe8921f110959691d91c244f44897e4613791d8d1d81c648faa60db5340c1eca308e8b4cc84244284874336c2646f52b21063ad65ea23e8913f8dd1c03aaa6b3232fccd420f75926c1d44191b3d93d2245b5c20d1b9a91b3dbd532e9))
(br 125
(batch 6 9 9 0x67a691b3344d4c94a9b073918d7528176526ba94398732681c93ceb232fa843d4ce4f89b93491a5a6d6ba544ce5a9093325a8c9ee8e17c2f13337132548f45366a17e6e254911e9846b9364683)
(batch 7 9 10 0x19aa2c8c91a3b0308c9b54248d2d2471d445324448c923969b52b1f12387896c9d1d85bc46b89514e994b8952a63211791b5c54c763ee91359993b486061421fd2753a96362550322e1b4ba26e0628236a0596a59b895135a6a9499c0e3ef5))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region56 : ClosedState 218 (0x2000000000000000000000000009100002000000000000000000000, 0x4092086080490000400000000000000000) :=
(br 82
(br 89
(br 142
(batch 7 6 10 0x660fe8f2ed0e3638e3e09b87b8c0e743153a19b6821034348ea31b92bc4398a9a1943243238789b5349499c5469b3d818a893da3c0c939321526729e7f198a19fcbb530cba18349fcbb178dbd4718a1b8d23878a917515337acc5c4954154d4e36e9)
(br 61
(batch 7 7 10 0xa918e7f1ae6f23e4848fd444e35cdf41153231353c636378136f58d9fd8e05d3c6367f53d4c27f938d91b9a901b491b3d480b8e7a04d8dcd5f63ed0f0f18db5c46df6cda08339c70f13d7a88978c6c9691b9abeea747)
(br 52
(br 169
(batch 6 7 10 0x8343c2ea022265b1b24a153430cf238b8812a4a69fc3f8a39b48e3308bc069a5d8dbd44dba435e4a43dd23352d45e02e326e33521242336376d5490111b1bd1e6afb)
(batch 7 9 10 0x4198ca90fb9488d9fd4e46dae46c0fe367f1163d4fea9b791b25af5908e91f63ed22cd2367dc9c6f4707f448719fd1e1ea74cf474925718dd23171360e69b122249ff1e31c47ecf0111245b5cde07fa6c943689da865d81bd43fba474a024049ad0d3b0bb8e2e45cd71f6cd1037ac843ee4e12646d22fb668de8f41))
(batch 6 8 10 0x1d48b339b54b23ee311b488cd408cd3a887b8eee270a9338fb3d4fe3f0cd4087f32893a64cd3a86d0fe1fcca36e3c7f3b15d938fb66881bd6421f6651117d9b47d96a47936810fb939fc6f47))))
(br 90
(br 122
(batch 6 8 10 0x9e3d0634d93424a0432e1e05d3fa3c81a6c4d849a0c23d527f2083c81a36338e823c865911b21aa4f66d050e2e8ea0d261467f448a707f0fe4f2688193cdf3b2a246c4f90d1d3669)
(batch 7 8 11 0x96b5d1708996c2c478e309b6b88991c3c23dae2eb5122f630d7a994136db63b1b92843a6c26d2392c763ef12762469ba0e222164f4c28f10e9b27ea18bb2126f116b890dd426e362066a486167b80bec4488f1a4bae9))
(br 96
(batch 7 8 11 0x13626d2f3b217270c2069939fc1366980cb49a46c8fc2c4dcec3f93f4790b41c9cda330aa42c50e53274197420cd229cba24c471173ec349b5968f0738da9e4e29c8d91f93becfe2061cc398cea31d0e61cc81d1c9a1f6730fe46ef24d199a44dd1b43d962070f21f0110e21ea721b69b536f51151a49aa44418d33d2e88d91b40a6c1a481a988f8bc2e3ae9)
(batch 7 8 10 0xf6458a954d1e2468b10e2a93433a4d06fb08f153177a90b06f4488919e171d749017db2c53e1e8581cd030f07f48936475260ce932044d9ee671b0915390f23f1d4dc0dea1fcbc891b0c2c2988e14c472a4ea2030b26a54426524569a46d37669ae0b6d4e22cd80a6df6c7))))
(br 74
(br 87
(br 90
(batch 4 9 5 0x3a65a444da690837488348cbe3d4da5d)
(br 93
(batch 7 8 10 0x21c43c5c8cc2c8da8e3ee1622c93c2e465f0423f4d20aa812487511c35823a2f23399553220c7a884c2ca97e9d41550e38d3e6b10e30871bf441b5c7ec9caa692ea247d8fd1f7278a893bee162161c7118fbf493becd26d)
(batch 7 8 9 0x22ef504d4b9272248f34bf48588c9d2225eb17a3a0c8b91722eaa93c4b5d20aa877dc54378fb91a4e4dd35120e3174ba7c42c46e3f157892742c6bc8c1ea164882fc2dae891216b8932164709e1d6429ba69b5f628f2312347ea6fb127aaa4a0de898fc2dfabf)))
(br 90
(batch 6 7 9 0xda6125a712e92d05d10c85110bae911b247259ebc4d2d7039a247d82a9be7a9b08dda64a47d27a0a426d34869102a19c4baf5)
(br 93
(batch 7 8 11 0x9ea32a0d348cbf48f90b0399250e43cf6fd3ed070928e1a42063e9197c19ea63c68e7b49cc6247433a61625a3da2b1f3ec06d96a245649e2b0b7eb5ca8a4620c4f51f8d9ec368be49884d0e472731824323349b552f5)
(batch 7 9 11 0x504dafb0489a4da4ecd6216889b4ea40c7b7488311f36a1c9d92e47c494eb3b4dcda737ec248b91b7484da1635cb49ba02889111ae5a6d7d91f1414de4efb7eb5c8d8da2071f54847df72d4bbd44f51991912504da10f3f226124b49924c27893a6c2dae116d778875101a9c6c43d439685190e13237a86f1125d0753699c42eab3f1f61b4918588b20c4f53f0c4da9134c24929277db5dfabf))))
(br 90
(br 64
(batch 7 9 10 0x26b1542c42d9b0f24e17d0b80824f4d479b5ae0759afb09392757d0e3a12757c763e08dc9e3aaf016d671b4f91746d1ed792bc44793e23c723ec47c2e9cea71b20223cc127812eeb03a0d0cfe14e9308dc94be21f4160a3c2871da8a8289236287418b9ac7da820b27f59a7e4ef5)
(br 60
(batch 7 8 11 0x8ec944d8859069a4d51166bece9066cd50610b41b5d3640c41820c9a9b08320c75832121e8da3b517a84fa1dd2691ea3f8f53ec3f6b8fb07d955069f438591d29a8870e8b2834985f07f8bb34155ae66bec6bba415446c7b49cfe5f59bd51e5d)
(batch 7 9 10 0x12ecd10e5d0598b2834984f0d4929217ac753608bc94fb66a3cba6d13648490a324bbed9a7529a14d24bc63a09b37c7c1264dd463b251796b812a7a4da8a22fb085935aee921e2763da891b938e921f5112e49d0d1f4d87f0febba291b0cb4b9271720645c9e6d2dbd4d289)))
(br 89
(batch 7 9 10 0x32bec3f9164997421e43c2a8f3f87da4d060878d4fe3da3cba6d02fd1cce4b917202e33d417ccefb4987ac0c41bed167511649c7a9f6410f51eaa72a9e5061371b40cfb24a27ea224c8b93e55a0bf502a123287824b1d8b92e061419284dd0c97032b6176520c6d4ec32936c6dea14136c3c4961e475198fbf5c623f4123e919d43289dc7e023f2360d2678c935a984d9d45da0d1df691)
(br 87
(batch 7 8 9 0x4b926651743d88f4187b2e9b424d0b23ee37e8931271b7a83dc2d2304dcfe77017d9d410dea0fba0954456826d7e86d134f50831ec392688b954459942a9b486fd2ea84475118f92307b90c6dea14f3d91bb69c49092149cddf699)
(br 95
(batch 7 9 12 0x36a44285099197436c7c9194d0918ec8e071926619899232918596126719032a46aa51c2e4624f4d11949c81c7c3f4113254c84a6a43231274c84069a4cc4dc06827548c54da053439236ba4404f299d523550a354c04998399d6aa22a91809232469942daf4f266133489ce9e48d0b9d81cceb3307538c8eab473dbec51e36143530eb0314222c7d9ed332142646f5)
(batch 6 9 11 0x43c7c4da64368a09b5024d63e21d038ca8420d36136714b9510506ab473aa6ca0a460ccf6834c8a0d1d2322aa09b5422a44091b0e7473aa6c8a91991a0d22fb0a98d80eacb38aa52ef5)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region57 : ClosedState 218 (0x2000000000000000000000002009100020400000000000000000000, 0x4000086080492000000000000000000000) :=
(br 90
(br 84
(batch 7 6 10 0x499b4829a441486415c63b1e228e2209d26650fa414f120a43202cd44880b5d36124808dd266f0b93d901668890a6f114f3a87b3683d9b50665498475e27d2143d912cd1127893d36670de1bc7f36849cb6931fc3f9f43186f66a241e46cf68f)
(br 77
(batch 7 7 11 0x10ae30d246c7628cde2153e7f1052787b224258de8f66888c7489c144483e4ea6123a8947b3442a3e4f9b99c3382799c23f05279bcfa3344059a6f4491b40446e0a23705788ec9d3fb5c2f91e1b427c46674289f20a673e895885af99c3350a236853698c448fe7b238338fed73c41d49236b3444cfa36cb48fa361d42599c7f6bc14b6f7)
(br 63
(br 147
(batch 6 6 8 0x670657b9137d9841d8652e8ce690812d9bc3351e4e8498a747be4c211e4f1f2cd44851a241da14d26313a16c5394d029f)
(batch 7 8 11 0x4146f25223af195d14899138dcdc80853c15f290cec96a5208f9596e2e176376923a89a021a60b3d1eea30851014493ed74ac4852d6bcecb7430858299a0a69d0caa31424f87c9551ecd4088308351a141d8824185d32a4cd20ea8f0ba11f116699c44c6bcb423e22cd2dbdcc335))
(batch 7 6 10 0x13a8321e1d4a78ea3c1d4b60766753a7c4ad022564b419bc1bcb2328cd4751e1d4f61644e9d4338934f9a5061d6f907a2196c0747b03a75021261a5ee834287c9bc8ba86c4a768f10a8b91f7c93f570cd3387b99d3a202f93dd1e4053f2b1022269d41a9e4e63))))
(br 80
(batch 6 7 9 0x56a445690566a1437a0a1bdf207b269040ce19d59369360acd42a6c09293969353d8650379250b3d13e7d0673d9b60a137929b44dd8e211c69f21e719eca88e33d8e34fc159a7f)
(br 65
(br 130
(batch 7 7 11 0x23a1750345951898777dd2c056771320fe911f96c5395235cde8ba5913152993dca407267629253ec6e3ed46335168104a696fb938fb0f792c9e2228e22e6f258782a3258784793d2e3a8f286476465464e1271d8088ea4c8e86f45d9c22d43348a76286f1267754d7626f1)
(batch 6 7 9 0x4ea6ecd07b66c24f509d668674e4b97ac4c4244f54f94c4e4e274888849de52222774ea8d8a19432d943b9ec26f0993be59afb13543c22dee94a4b136281fe270f07f44cba1167f51c063af1))
(br 55
(br 120
(batch 7 6 9 0x1178089fbed2589b143f91355c224bb2b08b44cba1fc8f9ed463f8085487f116410fe4fae89bb3c4e1f1d0992268b26865218499ec1fcf68122646d13b693707d90a16026920824ceea949c8d89bcb63e2be6951e4af92e913276d7132c713b92a4e5446789a4c9f05)
(br 125
(batch 6 6 10 0x1394b44b66b1322632c2496a622973590a124b462d6cb2d2d3d2972918f5989bd44d58a2373d23e9098b4d8090112d8d89b87905f2cd18e224459dc4b5161fe422114593be4ca404909dc91b1cf705)
(batch 7 7 11 0x10f0ff1b1528d8a38ea3c11e44d325d2d842cec96c727e3e64e27f51b687f3144dc754596414645cb44dc6e5e6971851a141da4d8e4f0893f840a8c963149b866cdd532504227f518ec4d166523622663a5e774988928d3623f2912363cb40da89b35161f547096288f902d7113459948f91f6ba24fe7b)))
(br 50
(br 120
(batch 6 7 9 0x1fcc71d23b0f18a1dc18cee22e427f8ec4c21f294c87f46c6b94e7b8f84ed45b6d740f68baecb45b6ba4ec3fdb6a31d8988b1123d2771d0893f8da4f07f3483fa7f518e9764b05)
(batch 7 8 10 0x106722b73f26aa396c444be6a2e6124b459e9f2989bd404b45c8e2212695b14f996b3422eba0f49bbe43f18e7b96921090a2cce7d2225a4da22e472d208116c548cd23e5132d24f21669214d4549115c4d21534fb48999acb4bb05))
(batch 7 8 10 0x91101226f79293b2db294fc9ac0422e26f796b1418e07cc79083b98ecf138789ba560ef511fe265d0c63ea76a5a8e031d077918778d83fb5c1fcde3e4ec9dc743b8d20fe698e8850ee7b3693c369220ff1d348853b9511514794d125d929371528e8a92ecfc4fe3b1f0918ec9e0208b4dc749683baa63b3f0ce19c9622d8e3d9855bc9b89bdb5532924a4feef518ed762705))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region58 : ClosedState 218 (0x2000000000000000000000002009100000400000000000000000000, 0x40000860804b2000000000000000000000) :=
(br 99
(br 86
(batch 7 7 11 0x24f0b4949525a23a9713e8721e3ee568f84b342270b7d90b7c871a5c1dcd22440d25b96a358afb8492d78a8c2663a335f646c4965b0b43df225432cb44ddde0cb373fc942c8ca48d2d0aa9119542246aacd51ac51c68792f1d84889c2c87c947fa164046f42c3fa443794b564aa612e90b51c75e28b)
(br 84
(br 73
(batch 5 6 7 0x236e33b8e32366f47c1423c7b809138590b829011131320289c2d8af1)
(batch 7 7 11 0x6f1f487888a75f621dde1f498a548e56c71cc427666fb3ba5c43d2e42c92c3dc63c656222cd0cd889059487f8de15f68f03b994b625416cde7d1787daae7d12a1f50e77268949eafb1f612d9b2703f0ecee194613dccc0ca772d895049379f45e12a770c61dcde7d268630f66544cb4622547b0f68d19b0105e06f478909bcef3f30c14aa07b88821cfb1323e0b3b0de5448f78c2c86a3))
(br 92
(batch 6 6 8 0x10f14e87c2428e2287a5c9388b7f91311689bfd1a28c8f22c43d16392268d85bc44694f3d8a6cd445a35f6f5)
(batch 7 8 12 0x509b4414369754211c3b929414da5d46a2c4ad1a7b12e204a7087a55ea23b2f3ee0a973d8f51dc9b92d899091ae7f1af2d7aa848d8a79b84a9be0225c8d89c1526071c8d5584a344a865808a10a136a56132d1f244cee4bc74778b2a6aef87887be54218a7f7dbd49082ecddf60ae97e526d0da9a9fe264447f1218092d89b5c90a16fb4a91314244d1a7f3b92144c9753c1516c1))))
(br 81
(br 90
(br 130
(batch 7 7 10 0x18c379640c6d73da14468be12e731ec9a0764d3f9a43d890a7cd23f85f0e3268268ecfe696ba0c3d8730638fbe5033f8939ccf143a24184226694190d0211faec745651f90bdde227c8fa3af923a474f921729969ef3f719f485881a164b125309038edb47218c3190c42d3f2d1272fcfc9e8f)
(br 136
(batch 7 6 9 0x8f0f632cfc7788108139a742d9966e27cef91c940ef41a7caaa5e4624e5b23e9b9bc7440a4a26dde24f3724eefc193710b11c0440c4eae28efb0fa8108744a74f621c5150e274fe8913a40a3c7d8318988f4483106247924faa91137d89d47cd4cb2d)
(batch 7 7 10 0x47c47dd71723e12771cb64b0b1137b9252270b8ebc420dd64a48b9238ea76064842253b2d09b238fe2e52f1d137584fa5ca2e276cf2989bd490a7a48445e7a77cddea0f6d74de4a13996c9492c5ca89254b6671f7c8164ca9d1064f820cca9d2ecb66a5c55129623dae7d26e19423ccb4ba8c963b01)))
(batch 7 8 11 0x2450648c21dc7279a832cb48d093249a49ea4652fb27e2770925b1f39c0446922f1089b8cd226e8f0f6773289ba0c24f1d9ba3cde29e8f83fcb622691160ee9907f3ea2e5b290514ee6588b8df62168f224999f442c3d3488fc2c92c4eba29a71c2e2f2d78aa410d0905b9993310d3a48517a684b24e22e966985bc63a13484bedeab9))
(br 83
(br 98
(batch 7 7 11 0x414475ea439137891d1fc30502176fa8b1ee0a8309b2791111187a0cb221e833f80da8775a0d2244c959d6226594ec2477c4489a22446e70f2368e9139488993d03052024d60af145a3443e4a4a53523612a5d92a264a51387cf61226f3d033cbc36a2cbb310ba91ca5ea1063b91faea348985d46ca408b3dd74db250992e91b44c9b97747c961217447d1f5d94cf60aa1)
(br 90
(br 130
(batch 6 6 8 0x31a4c479271b039a249a2366a0d27f09a23cb28d2e9ec42885338239b47f0c2f14383f89a6920207ca6985e2719b4822153338c27e1e8f9cc9e9b)
(batch 7 8 9 0x14310294c3c0c25d9ba6b011ae27431974f613a87136f74fc4488903103114ebe43f901445062571113647e23132788fc4c758eb9bc0443cf6f92ec741fc873d90344d0620c8993c39913419766e475030f71391897d4444cbb1d11b06093d36b9acc861ef5))
(batch 6 8 8 0x11325c4f93a2544ac3d2e20cef50bd42268b3f91d4b843a0439c043191d4dbd5070510a23509060976130f20227bc63a10943a34418514851d46c3deab9)))
(br 77
(br 90
(br 130
(batch 7 6 11 0x553693ea106713c7669125368614fa413485348f3690a41202cd2c9d4379016680bd1e5b2ce67318691c68327a244851b4f87523c819fc520dacd07bbe93c19c8f3f90e1710e445ee8da5a299284ede32111d478da1d85b4fcfe026108213520c6c0b66f217f92f24b1b11b1f7881fe4b1f13e9fc6dc64d)
(batch 6 7 11 0x4743a88f30b3454bec4480ec41368f73e9841ecc28947cb423d9a14747c6df647d1d2371196c048e90343bd447602f1))
(batch 6 6 8 0x96c45062370178aa446c46cb6228e9031f6ff7a86d0fe2b721269bc8d9f646c94806f78fa044866e485f648446d1a2d80bfe0ac1))
(batch 7 8 11 0x3fc4184d6031778aa4829214a9057d91d4e820b1b37a851625c4892e951fea13d88b0ba7ba7506c104e854975fef18eae446e0a8590b478473e83e8fe631d624f01859bc4452e222a920b0b218608ecfe690f649e0223a82c06864066e4cc8ecd4998f725cb89fc9447602b9be9217d9d506b5)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region59 : ClosedState 218 (0x2000000000000000000000010009100000400000000000000000000, 0x4002086080492000000000000000000000) :=
(br 90
(br 81
(br 79
(batch 7 7 11 0x772a9cc14cef248828d40ea0c24b1721a3caa6f035408570fe5d498238fe5d0e3968e31fe0a294190520ae30767f0e38290cfa690e6378ee1157d91c7191a3ee4e85c044b52f8abbcfa6124a8a84ea3e1619a3e91a6125a2ea7423dd624a96b8e161b13975a162621a64b2d718262e1bc4b4fa4551e6121643829431dc8ba3c8abec45cfb47accc659)
(br 65
(batch 6 6 9 0x829bc83829a75de44a1c49cb223481aa94349e0a1940aa9dad8ef7592966a050f0b08586c429a44681de6592c2d3a59378329f446a250f17)
(br 128
(batch 7 8 12 0x870fe1898c3183d3b8f61cc21ce6650bc494f63d149542d88707a18c6a8f224aa22415d1e551174790c2f2161f4891969b863a5a3e2e3d32a041968f0b8a60943e8e48e0fe931d857c54c645d660ca8f0938ea248e9f431a347a38c939273bc2c5e611353191d718818af8a98d262b72713b25187a9c16160dee303797c8fceea2505decb14192c2e2e59)
(batch 6 7 9 0x7788d158b7172467b06f4151a9312747cef8a92381859baca291acb8b98c26240a3cb38b8f623c7f0fa46c152640c3fc5c8188f8bc9488a2e25b1765bbcc64b))))
(br 83
(batch 7 7 10 0x80c6c4ac418f7252c83523643a141b4b249a1a6c24cd22750220c939388913b3513a176369f3facc1fc469ecc641dee2033b0a8c6d1a2375992c760ae305995811a7b2ccac77cec5a2232510144b350eeb10219c3dc7439b35364a51d059216368883dcae6a21e630f68f8eb3447e5e4391b49c151acb)
(br 87
(br 119
(batch 6 6 8 0xa0c9442eaa20d3f2d0ba1b48592d8bc95d622e8365d2c8593a23c85a4c32e8a8396bdc8a885bed2618c2ea1d96cd)
(batch 7 7 13 0x1057da0c418249d413a8324a053eb3095c7466c55012c8c211ecd0820ff478ec412a8ff2569bc44921d1fe669650209a550f641a5c3fd069334880bdc0697ba7d064ad1e236752373749ace4e63133758890877da0d9a044b3596730e61644793a8105925a2506110773dcbc449a65a087659cc2d8ba0aa9f348e33ad828323875cb4cd0336b72d8388f20e576d0cd9cc04730b))
(br 89
(br 77
(batch 6 6 8 0x7f1c64f33413737c6cf7a3820b8c9d97a4c2031b3a9117b8fb1253d9f71b8284111b3ab36763ec216367bb8e5e9f)
(br 63
(batch 6 6 9 0x8913b35115419030cf1b8e8f70cd3acbd3b3090741542931f60ec613e8938677dc154202b8dc9e5e0faa19da7c4b5ee20c38cb69302b4992d7b984ba11e4fcad9b17)
(batch 7 6 10 0x20c3351e41c5c1ee593a8730e64e9d506495029f10247873276610d2832153e22afb20a42905474eb1b49841a24214ee20d3a3dc4e8c25d10acd47c5c2e31b80a629b8eb105ae875309764a9304949873478fa3350a1f4850ea07cfa933081dc6c8319a8534a7e4e63)))
(br 77
(batch 6 6 8 0x43c51d271d12f3b08585880c6d2608337c2cb242d12cd21624b1b24b113a90b3fe5612d30c4428e8f9d9ff1b80bdc7a86110b9682aa2602670ce819d51e87)
(br 71
(batch 7 9 11 0x1ccb275095b35fe8109623aff3b83906a554083d0bc398fa47015cc66d2381898c2e88cfb4330851e37050ab98d9aff0de214c64b424c2267214bb172ca347b88dc06761069dcb44b4b24dd0acd8b91f0e650d061134180c5d0eef06f21ce621c6d10e7311a936081b4ab2d989ff0b)
(batch 7 8 9 0x1f415d0620ce6870309ed02164404f6433ba3420cce1a47fa0cc61f471a0c25cfa5082ba142c99d121d2363dc3bc6e2246e2a08398cb5378b98dde1848ba5c0b2833395c44830c048ba3a4b829cd1a93)))))))
(br 89
(br 77
(batch 5 6 8 0x9f093669e21fc930fb10924c6cfe9f829bc8483390a9f11608267429f60aa1)
(br 63
(batch 7 7 12 0x5087aa84bf351116688d99a6503e9be362365d10941925f6692860a0fb32901194de0ba6548943059d882cd4328c26f20aa197a4c3e817637054487d83b7898c3ecaa415e2694183e8417dc1542113050e382a865e04f3e83723705027c6e0b51449bc968faa19da7c224b6415061078dc15e24ac8d92b0c9c14b71b31bc47b9054fa868619b2b20a20af12ec6c419c6958f192bae4f17)
(batch 7 7 11 0x146991468519a09d9ed1c36831463c4a2a575b2d8a3334418bdd7171ee41423e0b012021850a414398ee4d40d6cde1dc8124456a15421f68a91da29d4415f7231d695c5d069f23a4bc9313249bc4ca22a991f6f111b48d3226503053782a90a214d29f21e415ef23418489121ce769f1ef170a30ee937899413f158092578857a3e20473214771b09380bee0a6f09f10949bed9a10afb82a0e4e63)))
(br 96
(br 101
(batch 7 8 12 0xaf2125791a1c87c747783ecb47790b0fb0996a850e1f629d22ad13e5c6132d0ef50cbc45e1226e773d4ac548b9f613e4726c874bbd48785d378508e487c2616081b1d2e19e1608196bd50b10b1b4f9340597a85980db4206164d04180a4cde42d066d4d9070134df2d83a7c0966147c044190711f1f19c751b05)
(batch 7 8 11 0x1051111ff154991511547c1506fb11d4ebac0ff87bd40a4c7154a91506756c2c8fa1647ceb7ac3d0e14341aa70b0a1c96170308ea4e061bc8d85a3e0a9b0935088aa6c23ef54dc0c8ab8d0e1430b04060e8f85a4c1b64a469251ce062369f7da6e0ac720e3d5d60ef91c543786f4185727a8739a85c63bc77cf4f5020e9f294b617057dabc4152e212a17591d285c6a7))
(br 87
(batch 7 7 10 0x106a322a498a30959188742d465537877c8c25a9d26aff2a8aaa96ff23c2d06fb0814a90648d1512a27c6112a7323c14336463360a832464ae2a1cd0982a861611f1522a27c1b55a399681a5c71525b0722b1191a5c45c738aa85decb)
(batch 7 9 10 0x2449f0de9b1224b491a35471d13e1fe8710a9f216106692ba8df6096b8dd60db2d84bbd2e116930970ca22cfb2d97a1d431513e25a0c66f8da4df624c4999487a472926d2ecd22e22c215361172365a1d421c68b1c68086f06f46b2caea38e82c9429b0ef9681bccb2d50b2c38d165d0d28586f9782c9f486a38a83fa4448d052d096c5523459466f1234593606d1ca1c9b65a5d9ac7)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region60 : ClosedState 218 (0x2000000000000000000000000009100000400000000000000000000, 0x4012086080492000000000000000000000) :=
(br 101
(br 130
(br 84
(batch 7 7 10 0x931268d3ec484a1bdd0646c36bdcdeaf11b7b8850f63a91d25e7b219f4ee3a48dbdcce3a445d068e893a245a6718944602774991b4747188ec05119ea9a61080c5dee0f7a198e36431177b91d8da4d1eb5)
(br 87
(batch 5 7 7 0x9f0719d51e20440a54de071cf49a694181ef4319a3ca18f734a0e4e63)
(br 90
(batch 7 7 12 0x719d27b0399a5121dc808b51a630cd2861ee53d0c67273183d4741c63d27b039487bac33d47602610f607a2b31a9c2ea6a474f618474cdc7b90f15d0cc64346a3c27a50e3a699388f24e23cba71c748d9c64bdee1645a4a2770886d2d2511986166c051a9321e21f6729c664850e46c36a7a44e530f74894a15c63d490c05ee9b)
(batch 5 8 8 0x23cd223e9a8d04ecdb5523b374dbd4378931029f0a24f927371271346ba450890a4c93a7d1afb))))
(br 122
(batch 7 7 12 0x23c4aa6c48423cbb0f5ca34237355c88b1172146849c852954bec46c2a71b7baa662089808d33d14f0f24610687a1c549590f989134e92108789874454774308790db4da9b0899e8930c6428da088ba3c134de9b2ce26c89cdc46c8e56671179591781a0e5220624d82272770779b99e264f25e2366f29c8f469763ab5)
(br 138
(batch 7 7 9 0x49d5a044cf54331d056b01045a7d5a27c45a6c29e6e2b61ec11411392acd646af5089344c418c6af5ab8c0674fab66a0ea49ad44f91b4dd261171b23693a0ab44f85adcd2727318af08541a7c305262453e24353578e49089f5695616fb)
(batch 7 8 10 0x44c54ad4a99c629b1b7da43010af54847a4e8d2024191ea95ac442a5f6142854055a23667236932bc9091e2961746c442891b7595288c056b3d0d2508835a8af11a4089334ad622142e30a149bec206aa50abe1335081d2e56849270aa8c29393d2e0230509405c61134d91f0f2bdd31d))))
(br 99
(batch 7 8 11 0x1824be6a8711b0505050e9711d5ca361e2a51349c0c8e8a915a0cea90daa72d85693d1a63097c15522855a8705b8e849c75524755b0b4dbc4509ea12a8d828f50c63da5d5225c9091527e87c4d0ef55c9010ce4bc555a284508a1a69f44a915a6bd457d1b0522612f4d3e84dca434c85eab912a808a194c3f8532bc4c9723614c29a1e161342b899859d446e867f9a99413b39c2c8e6f8aab516fb)
(br 87
(br 98
(batch 7 7 10 0x7da0e87036ab50f151119588a8ed3e9503ea5c239d4b60ec9595c408973ea7df737123539ec8090995895c244f537a093784a85057189726a24f1520a94c25c66f1117484acd4ea17491b8e0a9f11527c22535aac2e4eb3a1df683083c54809078abade20739b8ec569079f82da553e5324e1132102e96e6f3f1d8974fa0df693)
(batch 7 7 11 0x455c663089bee2b0b0fb4191d22a23c3aa4c75a0e6ae331889bc444de25d2264e5f6aa81f76d89a0c8f1585ad422b0b09712e3f4155227f4d4d4de202a90a6a262b0b43a0c09fce6428354a4df621c5a9f6750b531915222a97d9094741a46d239072ec5616830752d91d0fb9ac2515859cc34a0a4548abee164144be233954a2dc6cd))
(br 83
(br 98
(batch 6 7 8 0xc1a7921176970511b48ba41031d74841a044185ae98288310297275e21eae91ea20dd30581a6c418f6788f1838a1cd4a690f9abc6021cc7b0774e8f68d141a1846a0c90a1e7b0f3c5d2eb)
(batch 7 7 12 0x3a43dc3e3ae323a23a7b1d281318e982a6ca1084c3dc6246973c478a1e2a26deab91d20734991d9596c8a843ea27f23a476028d82831c543f84d0da5946c14ba11da89fc4ad1d23b5f80a359a7b71843b3473030c44448b30166a35d610ef52367aba443dd34322aeb23a4062ae30c6789297a83186920d041a6b7514060a0833183fb05c6418ec4d36b5))
(batch 7 9 10 0x5091582972242a91059092124225682ad8ab0526242b920a8aa42b541bec5484bc557242c8ea2a7b5ab8c7d9e23d44c92afb236f15487aa0a09734bd66f0311d1431587b8c1be42234661026f3d416d27054abed823a4a18c64f4831991511599a168343bec319117b8e9129248591ee96f541c0c40e3a2027b8ab8d6a9b)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region61 : ClosedState 218 (0x2000000000000000000000002009100000080000000000000000000, 0x4000086080492400000000000000000000) :=
(br 89
(br 130
(batch 7 7 11 0x8f2324d92238d32fd0518e9461763fa6d1248b141060ecb2850fe1a92746e3a811e21e281359351353fa16364101ee7f5140955ae126269e4854dad47a9234448e8bb47bd532146449bd8a11ef509b718a33db5d6a7d1460a8c966a5908f2ea4238cd27d141808754784d8d5c67903396d8a4184048327358c53da056a04d89b9ac6d0325236e35088ea5c09a478d4ea19c8f0f6e32e9e522cd)
(br 124
(batch 7 6 11 0xa0d2d0f42488a1e9912b35cfa43d229d11e43c87a6ca13e831c3c7d842944fe7d0fb419553af510f3a90f1559889b9ac25fa1418bbc64aad0ba4be4e43cd24ac789a41e42971d80a0451a0e4e55758f74dad420d3a43c9686e9d4b9172da8ea232b08e964fe256474ab274792b085474ea9b8dc056acd)
(br 136
(batch 7 6 12 0x26c3a9729d0ea3e8e3256974eb3466b143e88518a7d2482492e7d5c83eb348e9ae0f30166c6c3c87902d9e64e565399ec74e209bc9c467911d3c9f506b92e89b0cd208e28f12741a3a669e493a3a7d1068ea74ea4b525083668b92f295b3482124a28cec53ec04968cd3f93b62d6d02b5)
(br 76
(batch 5 5 7 0x202917ec5c38dfa7ac3c1e227522fd8b871bf48dbd61f352562752b15af1808fd0794ebd61f1d)
(br 142
(br 52
(batch 5 6 7 0x172f518a4889711e4188f3a9e55b0915a2b5194b9e301)
(batch 7 8 12 0x286f54248ca2e24acd87897a75ae4d8c509d21f4fa5c9466cac1553ad70f29ba8bf4154c54e897a752e24ed7788bb0ac9859ac507b2a9c48d8b90f28d85d35b364f7712f15992c9caa0b66b28ce2eb5ac04274838c89589d8ca5e122744ea5c03b5545790cdca21f51b5c8390a0a04b73f236eb10246d212bb41a5824cb73f9b9443f926c193ad602465250f226e4a25dc6fd0f290bd61e75))
(batch 6 8 8 0x4ddbd2d7ac3c9698a0b56ba762f010591553a1544ba742aa859b092563ee4e2de8349e46142cd1229d8b92526c4ed461efd))))))
(br 93
(br 90
(batch 6 5 10 0x4154f10546b8c414d6fb0135ff050d71d08c9ae464be0a23af511d34c65ff4d539ec4d88b85d416367314f2e8794690e4da3deaf920243c8ea1f274791911d80d0d4eeb)
(br 98
(batch 6 6 8 0x26c21e997d8c709163b8e0a6f2329a875849057a967488449ad36a12ba388399c5c60ee85538a31f6870e3213677da543ebbd123fc82c04404465ff0593bec1f70939bbd828d)
(br 122
(batch 7 7 10 0x694c88da6e0a3fdf61ccc7969347c8750725d3985d08f2e9cceb2aa841c5f61cc26d32ff0a7829325d3c87f954fd50a14829054c882a64f2415427d0b993890cf54e0e6219ac23c861cc3ca3c6a990394388f39a55f210f47d0dd621ea720afb20a26d4208e314ca3c5090f4ab1c879238eae5128d)
(batch 7 7 11 0xaa0f92e956120aa5d488faa113d31df621e7b08da6c9a26d121ccf75f848991f5fe7902f4c9237c8a13063214e305371d054c85c6ff8093f18eff06091dfe18277182ff80c9df68d07e7d892c2442522f95083ea6448caa0f691978f94aa850a2e45c93d9ab8c8ea2e3edde91a242453d77be51afd))))
(br 99
(br 86
(batch 7 6 9 0x10f212973e427f2b8e9171af2f7c9ac3ec6ba3a974687d95485a15f2a31fa788d74b860c7425e3af106b4bbf51a25d3243ccd08f3c8e3404eb1d143257ca2c849fa0fb7ec3d32256ff2327fbf423612c10d23aa5e3a24a87335f283)
(br 84
(batch 7 7 8 0x8508e35dc633471bec765bc34cb4b68313a1f546234b611ab909d3aa0c51853829f4d69704059a8318b113a8fd21ef546a246283fe0afb378719f52e16c334d24710f668dc828f57da1c1b89d7d8cd95bfd067b)
(batch 7 7 11 0x95275ea22c8d13246a0d8aa7015c159a52e25680b8c8ca476f41c452a23a4b9ac4ea0c8b4688d1ec4a88d90a0c7e88346bedea4441cd1171a04418674adc68d03ca05061edea12b3529f110f6fd71c3d9ab9)))
(br 81
(batch 7 6 12 0x3f41ecde38c990696b84d3350e5141aa44a99a1e301079568fafd0978c99b113480c3092323c85b2324d4bc45fa9533502b91171cd9a49d062229723a45eb621e4a9bbe5de23485c148ea16b971849e3aeb22e49c93bae3a8124e49e6e2471d08f2893324f4127f233591921c9573110fa474e33da4e1eef191c15ae3c423e5b112469389bb8e43052e490bd5f6b5)
(br 83
(br 90
(br 130
(batch 6 6 9 0x236937a91d4dbe420cba0832e9ce0220c7fa6deac10e63c911288c54d4c110e46cf511b7aa32ff34d34ba07f11ba6984ba811022a9192e9e63a7b)
(batch 7 8 9 0x4748ec6414d210c1a89e63af5026e83257c9258c89b24e813e63b010b9929d61d71d7a91d7cc3c8c8812758211b4291ad79e8790710353cd35725d24e159479c5729d9283f89c75a34305060bab916799cacf64d47fdd49baeb1b1d70f9e9e495c863b11))
(batch 7 7 9 0x7910a275063e47ca1542f507f2e818c64794ac1420d5a3f4758424a28b91bd51ab911610a5d06e3f5ee7309582a1cf6468223254e9ac465ee2a49b958610555485d4e90e467b08520a5d9b9022050f4eb0506c5))
(br 90
(br 130
(batch 7 8 8 0x12125c4692e6b0fe4287f214a246c7346a6c7b8fb3991d4641d642fb02dbfce3234ba0c466422427f8591d2424767ee314b8c93546642ff97896a5471243191023c67e2d8e6c5918f724b4b27b2f0fa4292b2115b718861c4552dcfe367b)
(batch 7 7 11 0x1361d8ebfc0f68cc75fef107d2e4f61f441c9dd61e5823142971b3d88f24e8375c750246c3525c96cd41e45d758830e69b60c751b010469ac9595a4693aae2373f10a46b053613f92ae493a32191f67f91991a6e970fb39972c14188e9e47d0429f416d2b2d249191f71b2432b7f8831354959a951f572690734a9213c9192432b7f8792141f73d62a56365d1257b92b476724fd1d8da04f711))
(batch 6 7 8 0x789f688a0c474ea890ef0d22d1714689b8cc7484be582ad08b8e8ff7889aa344f435cad1b116684ae22fb13546bc5fab9)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region62 : ClosedState 218 (0x2000000000000000000000000009100000080000000000000000000, 0x4002086080492400000000000000000000) :=
(br 90
(br 87
(br 64
(batch 7 7 12 0x28c339052571741845c932b02cd04931b80acc4ece61cc71a8cee3fc82a4ae34187dc547188bdb60e0444929535ceeaa95cb4724ec8aa4aa31154948660a0c8f0b141518cd1d41bcad061d63ae163ac92c2c928314785a8c8e0ba2b9ac3985d41cac8b8a366c543a08e334d69522e28c35c06221ac358e3399242b65135a8e727d0d24e51d24a0c72ef)
(br 58
(batch 6 7 9 0x45466bbc8e8e647439c44c301069358f69721c2c824905364e8399ac3fca6359a44b93a7b9655a0392498466bbcfa9307d3092e1f4ad788ff30488a3a7d1c6792489b166cd21ce61e53a83)
(batch 7 8 12 0x79057779f41f6533e8c13ca0c2b7073e8ff3ca1c96877bec7187721df72d0e342c867d308186763b9cc38c868350a542025926c873c8309ac56d46870633782990cc218c18d46ef2ca4c7b80e701309243b9ee363de16222f777a6cfa510e3b387729e877d91d106b314f11bb6d362a5456d96becf238c26c93790931d09ba68e426e3620c20e577109b9b83996ab62a46cef8edb4fa69)))
(br 81
(batch 6 7 9 0xef20f235d905455f6f520e85b343ed2725aef8a93104ed15df2725efb88878bbc4543bcb64ae38587a87977d04ad9392632d7185d2165528e989a4358ee52d1e350ee52d1e5177c962eeb)
(br 83
(batch 7 8 9 0x24f1b040c6cfe6907f2e90acd0f57f882bd51a0f29b24b058eaec4de2a4bd1b0ff46c7536e311524f0f438a1c3caf94387915668764628a8ec4446c8d874e70f9d84391b43cff429453647420d9b2b23687c051aeb)
(br 89
(batch 7 7 10 0x3ec8523692c144760a5511b288813482065b1b829fc4748e96e5e0d32f1252165f2731bac0ae79079569d51e1849a95d02075958176567d3095907d0fa5947cae3727319371372ca04fecd0fe4550a19ce30678d9bcfa2141fe3a790fa4750571cbc8d91b82a1e23d1d9a91b2366699cf7afd1ca223c7f095b366e47505455c72f029a3c7f9d86f2370f20afb3391b7bd1cea9b)
(batch 6 9 10 0x2043d5de951ea7da0a7308f7fa1c438871c61c86721c7b10a54d212a730958bbacbb2d03ee234575a0a08bc6d2b2d10711b47d0e5b057aa34479113494323d023ac39a3c20a6746a6cf31d)))))
(br 86
(br 89
(batch 7 7 10 0x4d66e8393d809e44ad173fa5c14766c3ceb1d087a6a852892f117212f79ba8495c3ceafd048def373983c8429e4aa5178c949592e15c2b98c3c8fea37d87f1713ca3c668af78a0cba13d3583ee7a7e95c973cabd3226ee321e80b34eb15)
(br 101
(batch 7 8 13 0x2991a144ae6a15531cae7a7925c106ff958a121f354240ef314284c60e773a8425c6973488423483a1cd22bc839e441dff4b334ea0391891bfe2efd0ff43d1a4045d0b2cd3ac74216876390778c947f92f3c90f15d47646e34b9230573e8874d8849e5df69091bac97a46ff71cf54231c91bfdf606377a7a7d1d7615043ed460ba791de999edc5e315)
(batch 6 7 9 0x49925758932461e45147cf5f63ac3c9239ebed5e53b04398928e50fa19f649435e2e24ad785cbdc61e3171e30b127389332bbed46c7)))
(br 89
(batch 7 8 11 0x2bcde418a31466f2a91b24536990ba09b8dc14815091b2053238c1cca24f0793990948845e6f2b6b9549b09b22ed79590541dc6997ea1495a361371b8287522e0cf234adfa814bb348ba460ce3e8fe798783cc3c91a0df64d4475d67f20c1e65621eeb3fa5d9a41c928799dc8c1d52e27a7978cadfa9d)
(br 93
(br 74
(batch 7 8 10 0x1ac839cc50d142c3075085d1e5232711b92848d1b4324f3d7dc24264ba9f6ff2687f8879cdde5d5084d1c4438e62684389c3a8732e90c72610c2388f4438ee3f91b0e72310f9abfd320d21ac867310f9abfcba5546bd445dde1ff1795841e4643d1eff11741e4643d1f094690f22e71cf4298af090730860a3aa440e41c974ee0450725f2b40abd42fd)
(batch 6 9 9 0xf2991fe3047f828892867a5d107037955225d50bf43ece640536137014788ba7a6b3d44f43ac241dc4ea74887ac6d37055084dc7453bfc41d018ec14247171693cc3e7a0e68f82bd5328d))
(batch 7 9 13 0x4ec3c26e0a137054ab2c7789b42448c1aa85fe1e20d6b275c891726e1430712e9ebbe8a7fc8eeefd09b8289cc8df6f54a8cb1264dbec4d94d0de932369b7d81076396a05970560816d06952364dd1d83c159aaf)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region63 : ClosedState 218 (0x2000000000000000000000000009100000000000000000000000000, 0x4000086080492480000000000000000000) :=
(br 89
(br 98
(batch 7 8 13 0x1f4f526212c0f8e9417a9e4122639f62613f93a07297a88e9371f09ea466e0ca635389163c4c96813725d6523272ab1b8ec048f8fd8993d5749b84b1ed663a26f1d4d9eb413c84758f5111daeca447d0f9ba269b12723e9acb652f537c147ea0a1f441823498fa4d811a4e4e6709fa0cfac78988315c26b1b82811865b5d3c89a0e4e6710fb39ddeafb)
(br 86
(batch 5 7 8 0x4065a87be443ccaf104bbc68a07778c747d90f479134bcd5221e2774d9170979ac4daefd)
(br 78
(batch 7 8 9 0x7725c10e8b1d0ce2e9452a8670ef2f1d4f21e487bc44d47789becca910658991d1471744de2d703e8812097e2612d123e50310655c632fc4e4605f25a5c3cd044bbe51b8783b8633cc3c5066a2b69ad065a49d3594c4df6f5)
(batch 7 9 11 0x1f6404aa40448d0d36f905d808a990c14a588382905147132a9362264164f2d54ca4554a10c66f9e91b329024c4d7078cd50533a44519f21bc830ce9114e20e2e11626d7258f520a4ade3133d954414f53e8970832e99d2247d2720a8b94189bc5ae6302dc7c134f289cbcee47c878f6f133a6dfa85))))
(br 93
(br 80
(batch 6 7 9 0x4d89ea427d4a89b18e7d46c14829364b4fafd04abe64e8b88f94f0508b918af139483ec4c416422466b94a348794e43c6d226fd2f937417f87d1052fbe41fcfa0ae9539a3636f5)
(br 86
(batch 6 6 7 0x10f0ef879e5f24044068a651fe989d5e31d044d0e51919674d5f6226b3cc422e4648c91c4cd71d11d8fbe5e2fd)
(br 81
(batch 6 7 9 0x6513132a14899f6226a791a34899f6f52223f51122232a25f6c523e49c9b0d64d9bc14f738f9368d8e853c7c9e8a77c88fa368a737a843b1c29ea33518e4f48993cfe2705)
(batch 7 9 9 0x89a6a5b7886b12a8b91bf412a8791889ca5f6f50878f86b8987d234aaa5a1e25b13a54da0c535807cd68d4aa1e470503b1fe2821a67a6382a544c63a46c89c8e0ac53c90111d87889c7e46fd0c61f31b87bd4438f54d48d91fa38873d61e5d7c87b08f98ea28791c151aa7))))
(br 99
(br 86
(batch 6 7 11 0x10f10f7e9f28f1f697087bf48e87dc3d9af9478262879ac4c7e8f31d03c9d5facd4ba0c8e835cea797893f35c89a6f3121e01a3acc47da1c98b5e273511325dae66c75fa10f48c7485b35f28b)
(batch 7 7 10 0x12b1ec959cc1831382a44508c126f0182b5d8aa707d21c13a758883e9d60acd4b8c535c3ed06cd1053e87d66a5d461054abc41dd9a97498c509d4b92b53bfc23e560fe8f262977d8257117dcfdfa48d3f11f4f82b34f6a9))
(batch 7 9 10 0xee7b0f66f0e33dbed46a90637a887bf54202bc761ef57588d47420e1e2149ea365220c9ca363af511350bf42a9224a43c9ea7351c1646a72020f69d1fe24e6ea10c6778634d8c523a9d41c3dea1b43d8329b4f2951ea1343d954838eb160ac1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem closed : ClosedState 218 (seedR, seedB) :=
(br 94
(br 130
(br 137
region0
(br 146
region1
(br 125
region2
region3)))
(br 126
(br 127
region4
(br 121
region5
(br 124
region6
region7)))
(br 138
(br 124
region8
(br 125
region9
region10))
(br 116
region11
(br 120
region12
(br 124
region13
(br 132
region14
(br 125
region15
region16))))))))
(br 103
(br 122
(br 70
region17
(br 78
region18
(br 62
region19
region20)))
(br 126
region21
(br 130
region22
(br 90
region23
region24))))
(br 115
(br 130
(br 102
region25
region26)
(br 102
region27
(br 98
region28
(br 90
region29
region30))))
(br 91
(br 130
(br 70
region31
(br 102
region32
(br 82
region33
region34)))
(br 121
(br 122
region35
region36)
(br 124
region37
(br 127
region38
region39))))
(br 88
(br 121
(br 90
region40
(br 102
region41
region42))
(br 124
(br 90
region43
region44)
(br 127
region45
(br 130
region46
region47))))
(br 85
(br 121
(br 90
region48
(br 89
region49
region50))
(br 124
(br 102
region51
(br 90
region52
region53))
(br 127
region54
(br 70
region55
region56))))
(br 82
(br 121
(br 89
region57
region58)
(br 124
region59
region60))
(br 79
(br 121
region61
region62)
region63))))))))

end OMA.W315Red104Case

open OMA.W315Red104Case

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro r h108 h111 between h134 h104 noRed noBlue
  apply closed_to 111 (by decide) [104] [134] (by decide) redSites blueSites closed r h108 h111 between
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst q
    exact h104
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst q
    exact h134
  · exact noRed
  · exact noBlue
