import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` red, the next red cell at `p` and all cells strictly between blue,
has two red cells `217 - 2d`, `217 - d`.  We add a red cell `217` and refute the resulting
colouring of `{0, ..., 217}` by a branching certificate.

The checker (lane-parallel unit propagation on `Nat` bitmasks, `step` / `advance` /
`splitLanes` / `reject3`, with its soundness proof) is copied from the merged proof of the
sibling step `Green14.W_3_15.R1.H1.R1.H1.R1.H1` by Michael Siebert; the bridge lemma is
generalized to an arbitrary first red cell `p`, and the certificates below are new.
-/

namespace OMA.W315FirstRed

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
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))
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
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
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
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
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
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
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
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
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

lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk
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

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 4 3 3 6 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR114 : Nat := 0x2000000000000000000000000041800000000000000000000000000
def rootB114 : Nat := 0x3e020000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 108 ∨ x.val = 114 ∨ x.val = 217 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 < x.val ∧ x.val < 114) ∨ x.val ∈ ([101] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 97
(br 141
(br 135
(br 84
(k 7 12 0x234a5080a92873e94ecf10e1d57eb30ea52a6c4581d51643afd9e599c47d9117f88d4648ecc5ea14a4f0955598c55acca0a2211b5798a2dee222ff3ec47562f5b4843c445c936a5156b31a28889534662cf7ea145291d59adc2554a2549b1eed1137016788b0be8092a732d56699)
(br 66
(br 183
(k 6 9 0x2869517eb920a2ae4288a24538d158b3c1948d3f916c10799093d5c911415a2485eaa51fa7a8fd3d616768d11fb3d4360ab30a7bf4f58e831916f78884d98c529368b7f869d3e2f31)
(br 165
(k 7 12 0x474ff1053b50e59a2e3fc86a32ed638e6a711a4d9317eb3c5060b1f11e558ab29516224c74d82fa2c731566f59c2c7ea829aa321bc44aac3ea1c43a6d8e1cc4c5fa8c9ec899fa3ca1d6616652b4452a4b414c516f7)
(br 192
(k 7 11 0x69ac459a645ba6c23d624498a222c54a972ab11e11e5d224f7268790f2892cc58a0a8f2f8fd414f75ca94aa8fb3b6b2414ffb2959a189fd643d67e95d36d639cff2b32f45ec65e48cd94c3afe485199fcf482c7ea60a6cacb37e89eb460a7a974893deaea7)
(k 7 10 0x4dca0a9a41692c726f632aa0d192a6375ac8c745ec7430a726c8f2468763905599590fbb49fe2f4f25ea0a664147ed051916667c24295562e49526ca73cc867b53141b691f2e33da996b2436da6844bfd1148eaa1eb331fa82a133dac890bec26e430d4c6cb3f))))
(br 165
(br 57
(k 5 9 0xab0e248a9c3b522b323c598b32454eb70e215653c850144a4629d9e42cfd2dd6699)
(k 7 12 0x2268710b4d4ed43acc2ccf621ca726d824f22e598599ec9e1ec59add2221c45d0ea726d825b18247cab1193f4f23688d30a9cf6304994384f21d3614b0b47b1c3de621daf742c99598951a299678b923ca08f798bf46892a995289926c98a0a2e5fa7aa958233cb33049916e33c7ac2d824c8f5254b9405317ea94c28b))
(k 7 10 0x22c809ea8f2029b095245fa4cacca189126692cf22e4756e16a8d2f4b1389013de221fc4a94e4d94a59a45fb3110e4d90d4f4f512a5398cacc5c4aaccfe264415a27aa949b45b045984892afd55858a545c98a58a454e25489287230a768b3c3cacd322869512abf11f4ca247e96f311fa4cb3c1c53a3b5222756e4d4b74cacede73))))
(br 91
(br 115
(k 6 10 0x2e41632b26e7e475295fc0c4c8a526495a749b3c84ecfc94c7d464a57efd2a623a9918329958754a662ff14a1fc9b13a7b8686d26453b0423ca72ea95a20be9d30447a957305)
(br 127
(k 7 9 0x15b31458bd44cc041cc458e72b6884dc8e03051316294b28cb17a89ec8c91c1602b5131689497a8a3416022448f275721f4b90b15ccc42660b0113a4cbd6b6d30b951901918b9162f511b018a8549723f49d949d44dac4808be26c7b38a3662bf)
(k 7 10 0x162f525f190c12960221cb17aad48a8f552b4c68a1a2cca58c8c11324eacc478309774937a96030508f91e3b4ac9ba7e8fa6d6a21c4ad4eb169886cfc69cac9fadf371a2948d12e4b69f6831f8293747d7f03)))
(br 69
(br 115
(k 6 10 0x9b46426aa5898a54797e113354659f030d19a89bb3e33050cf8c8bf1532f988c133ce686bf44a8a52a5a2344449a2a98988526c710bd448e3353f662ff)
(br 95
(k 7 12 0x10522e67c0c7e83150b214c4712040e2a7aa662fd8e92916662aac44966bd14f8c8852a66ecf888b329e9bb3e0af70aacc53a28c98a76862551517a1c53b3126280b3d1a08974af4cf4d84e9725ecc427662cf7e91d4d451ca43f57a94885174718ecc446a2b410758a9112f5123a50167cb552ff)
(br 85
(k 7 11 0x10b074d0d129f26e204954147498b5b85a3c13768c15d22734f4de0213596a0a772327e8672027754acdeecf1d24c9523d50b1eafd479134b474a030b0a396aa5124152d42c3b51da09139690a74aa498bf572132d128680a5b0b0a5456822665aa92824465a1534198bf52aff)
(br 90
(k 7 11 0x53c679d2a9226828ff415d220b03609bc0a574c2e724044c63a76a222659ef75490508f9ac444c86f6091f0b81cdc131629319adbe0614a8f11ec1859055643063298a03036793112b4c58280a6c67d0c5c8c1748a998cd4506030b7f8ff25240a8280a65ef4b)
(k 7 10 0x5494b2f14a60a7c74a5276b3c3fc9f202a5a789b1325d3b47e936ff0b97e9018592f8ca969650d1913e4c87f17d4b0b9b8c11014d8e9404a5b44fa5252a2549b9ba951a29e9b27c59a7444d017fa5e3a51921701a7874cd5191d30b9ba94df05)))))
(br 146
(br 118
(k 6 9 0x2559ef70954291f0b28e27c4393e55a548f85b4c9899ee714e0ff3f518b92c51e11f3751c2ad6254cfcbe0eea9dbc589462e55653cfcf627c47a74b92c4dafb)
(br 142
(k 6 10 0x3f427e8226d6240bdc11e4dd2d238189f1829b7bad416238a749b27dee27ca323c91a6e06bf091a65a298853a649b58b4c2649d26eae28c4eafdfae7)
(br 115
(k 6 8 0x276ae9fca45e93b352522f5153051e2f52917a58947359f929136bd11eb15fbec94860d05322829aab2871364eafd7afd)
(k 7 14 0x7eafc818817bc647bc8c91a965f9a60ee2fa8c264da28f612835b2fa1c408c14c86528c991446d305627f0c14c93d08536982775ea7c5e96249cfd4087f3f6b21b66a8f05ea7d0a1b51e518a32a451a0447ac4febf7dc5c2653e2656623d9e2c447a645ea7c9b6084fa64b1698b304a97c399dd329f23c409594d53212a7758b3d570b))))
(br 58
(br 130
(br 164
(k 7 10 0x13acf0b5859fa0b39bc2eb25d1a24554d27573350b18a89d1d2b16784aba485599bc7ba062e50d4292f1a29f4c8a7c2dd3230fd0e65da65562553a23c9b11a4dba496a55621fca693b350855193ad35cbfc738d19a8e985a3225a952248f698b110ad140536255faa5)
(k 7 12 0x8ca94589c452c4d0114a4e93e4a53547ae423d3a16a69a3d4a2830b46474cd4d34f9013f4e92153613eb92c434519769faa521a80a76ea411214a5a24d52d7482554b2d809b42951368a1a4a55913752d05d31d091ac5417481ccbb6989555c85291664dcbe2952b4168852cb449d4a59d060299))
(br 115
(k 7 11 0x10d26c892542ed46b90bfad92f2633f518bf1cc9fa8cae21c51937210a343cbd7612a68c54ed434fefb2424b6c21372162855cd5a20d14c9831d45692136595471d23a21552215361471d38db4c5136479473598bfc5ca32234bd8aa1a17f2b2aea5cc455e63138ec0c2fcb6a932f8c98a8682965698d052afd)
(br 125
(br 118
(k 6 9 0x252d127e7bc64a0852b46d2ac8b52949aae6c215652b450d466ea4111313a519c6322d61a6892a5721a14d7ecc52a5c88f3f5a26d)
(k 7 11 0x2e6c32908f3062b4125218b212fe461eb29485034d11e4a5462aca3638892e50a11e4ac54f543563590850aea34f91e2c5213fa94628fd68a6218a5f9135b7acd4949414c5298a83f977610fec11ea80a665a203211465fd0c292a35c921689ea80b4c80a42c5a69210bf5857268c545f8bb2156290bd66aff))
(br 105
(k 6 8 0xed0a0cad138ec0c2a49d439561129926a52ba53e4055b45434541465d2a547c2ca4a5253515a08c52e65a4a44d6d296d262626ad12b65252d4aca44cc85ea4b44cd0602ff)
(br 95
(k 7 12 0xfd059cdd3110b13262fd8ebdc5244f9464793691cc5418ec0c13e479464dc76621ecfd94868d245bedaadcc66a18b31253430f5a495b98cd64627c9b04fa5a2aa31d24a546a99682347ea14bf3123a2ad8a4d8957e9ec54c5682ff)
(br 85
(k 7 11 0x2327ebb48691e7e8d12c5ea2429980894a034f4ddd30b11924676cc480d6c3b513374f8e909b9bc3476c643b65a954059ef718a74a02536620b148692f5042d6e6a50eca28e9b31406463144790ab91da7ea54628855c8fd4acac17c54ae63a14a957eba501a08809ea74d243a5374f0cf74d0c98a4274cacb0a86a4c4e5aff)
(k 7 11 0x28d52ed04d53f74aa50e1a2e91d2bd4f8b14d880a2458bd51926d472321625b0b80826d665851926d3f4b1324fc9c809d251aa5ee11eb940423c9b37cb426e632304cc858a4d5d223c9b11ec59884da7e034b7f8b931498ba50146491c3495a262db4b98c7606b5)))))))
(br 47
(br 190
(br 122
(k 6 8 0x5894a295a655c2c07fa1ca5f71704b51b01a68ab2c4992928d9a850d5b55d263a162951628f156991496893f58a3652ff)
(br 82
(k 6 9 0xfd1ce549a73d20a9e84c9f482956953bc04414ab3b90534e7ae907f8d37dcf42adfee9908a942e0289082d567eab91f4bec719085829ce404b1c651a2a4a355905206e928c7da3da6d1)
(br 142
(k 5 8 0x82b0455b149faae11a4c93affadb44ac87bcde965253dadc344295258932224d12fd1ae9)
(br 172
(k 7 10 0x132e94045fa5488a02c522260a028913faa91720286cbc86cfeb69e8d313e55c2e6ed112a74a0243552404fb3b44ec15a613e47b4cab859011024c90b1162868a649d20286a55fa4120294901888d17689d2660a7d)
(br 182
(k 7 11 0xda7ea04b10ff5a9563fdf6414fd73a648ca023054d88a34a1a6e9f8d146666ed0a94294b4a9014e851a145588951a349d0e7769fa9599855a249536873c44448fb2ada2ff4c9411565fc458a690997f943506222660a2a5da7d)
(k 7 12 0x7da7c89204a92c468a348088d3f5a2990ff40686699fa9517e559024cb1419e59c7eaa20341ad874a0317a195b55c97d5626233430fe8c95262cf48f8fb4166e27f2f898a1a55017fd54a6a52344e9a089d2a4c59ed6f02690f79482760ad3978991f72916a73c447dbb45a9014e93305b18a1c44ed13a275a7051ce82a65fe7d))))))
(br 201
(br 76
(k 6 9 0x26e9e9a246c14399762cd5252c80c8d8ab52461fc39a9eb2528fd8292918b4120262d35fefb21a29cbb629a2e718a2c5521facf286226b6ff399763f58eab)
(br 71
(k 6 10 0x699565a8ab8ea04464f55a8b555a34a1a6e9f880a75ff051313453e156b9274435a68cad67eed20a4fdfe3fdea85ac410a8d3387da0a8d638b522efb39cfe4bc81a173713a7acfda6a5)
(br 79
(k 6 10 0x1494b476cc45296a204a529252e3a8d54ba4449f65a91ac102b7315498b115f87fd6da629443bb5f62953d2fc9fa829ba7aa4b460a85)
(k 7 11 0x1053b4429d28291934d4e27ee955a943e9123f45f8c744ba55631c74962629fc34dd2a91058698a415a28c9ea8553a343b505539662350520a2acd31627f96975d21cc9691a769fa7927e33d05a19fcf6294b51fae72b25894b05235823f4bf17e69ac4328f2ed0d327b432fd630542a542cc7327f033d83f519529da1447182a9c7685cc14f558a1d0a9d))))
(br 76
(k 7 11 0x1a2fd42c85cdc2ee03230ff80a0a316521fb2927f3532bec7aa3a2027ace4bb3f8e99a888a55523ed2362ad41ce1650d4b8ba7e1fb291a2748b17acd4689ea4b6034d14944eae416b71d7faac435524458a445fae7)
(br 82
(k 7 10 0x10251a747e9ce1734d69858ae4a6b460a851561eeaa1dc7f1ee5a34c5352981a96fd3c827cf2c11eca31fe0a951561ea88b4c68c150a34d052add21573522255aa47d921445fe82b4d46891561379ca067f5a81465e7fcc511216979fe82b45a68f)
(br 88
(k 6 8 0x3fda6851f6738f55aa3c2fd05428739fd0b47a749ea9a4f4a1bb4ca1ea7f9fca934d6a1fe76d0e0a95)
(k 7 12 0x2fd4655b15120bf3ea1c7397e85548895a94d2872d17e5596a694ac4427d0a5649f28c51a157206944a8c34cfa9f5a9494449b8fd9fd64369a52a07142c84acc053b050fdaaa9a2acb52548ca76522d49d9a873a9c9d0f29f1524eaac47ad63a8115627ca32557227c1fe9fce512a32556a2869bdbc69a0a8ca14b0a6234da28cce53a0ab68c4455d0e42c6552ed))))))
(br 36
(br 190
(br 128
(k 7 10 0x7d9a6a0a460a9315562249569d35fe9914d8b847a1c55ba616455390891f53e4d91f2d7faf44a8ab34c46afeda25ab5282d33e84dd36b52469baac9c89ca266ed312a4dafeb31117a1367d5a8694a93a2729b49c9cb4d3305)
(br 74
(k 7 14 0xf740c07f52b4e4288a2aff222fd07f5284b4fea5a4c14888f794868d260b1304c94a69bfcfd416924e44d9a7211566087f52d0452ca5a2fb22a444ff969fa2c4a514b4982ba442d622c60a485da2469bad4e729abf88c348592da68a19ecb31f669a9652f5)
(br 83
(k 6 9 0x33c3de327aaac4447491a58c54a581b4c8c8f58b8f57fbecb092f11a4c9633f8689cc35a22aecf4bc84cfe32e7)
(br 56
(k 6 9 0x1eab147a7440874ad51a82881afd051fee95e87fba454c34f558a6c62a1a8c8b5222bd7495b305f69f266ad85fa349d3d8ed20488a351223a8d60882ba50d08d81c659ea3)
(br 137
(k 6 9 0xa30cab30d14c9dc4e9054548c87f68a948cb3cc1519f44e87f528bf1bcff55840cfcc710a631827751a2434d377498a28ca5276328f)
(k 7 9 0xb307f519667d156264c14f8a54151151a244298a416327aa6c42e0a14ad17d852c550b81a3c2148d18a993b87916260a346997e854d87b33c46b047d9d21bdeaa54788ea53033ec26642ff1a3053e8b30a9439f47a90b81a6c2f4b18a8d13a485bd54a1cd8267a3e6e3b))))))
(br 170
(br 118
(k 5 6 0x59868a54f6fd2824bc5ac4e6214b05688d1435628f)
(k 7 12 0x1a659a46992c4918da44a348092374af47aa9497a82949132fe067eb9c26e423f6824c52f20295156255a7212fe9a94bfc4bc7f8997e39cbf7e8a71a6739fc699d29f0a9439375eafe0614e4db9c4d93ed31d289aac4fafdff1111e2c5363042147f749721fd12bd4f88d07f5fac52a24280d6480bfd234e8651f495176559670121a7e8fad14c84d99c449bc74a7c85a3c479124a9d2689fd4b05))
(br 166
(br 125
(k 6 10 0x809828d1014c87f589742c4ff2312fb6ab27aa04a50952249b7b92f5d84eae4fe1fc3fae4d152c142d61a3f57212afd34c4a94a7f68bb412a5729c7fa18b940452cc5a64858aff)
(k 7 11 0xc52550d404f51ea80a6c3dca0a5a957f896bfdea25aff80aac888979ee4abfe623de1a1ec8f3fdeab508f9ba3e2c606344b93d4ad97331404a0a5a4b5ea80a62957fb4c4466e3f52313e215361ed2b117b8b93d50108946cc5febf0a56889d255721fc9f23c9b868952349ca760305))
(br 182
(k 7 10 0x9ca623de6e1eaa596c74a7a3254e5b1123252d5398bb4a1a96a994a4c897a96930527e3d501978a514a76cbdf63b43dd3e479371d9b94f22efb3d488bde5a4b442a223a5833782d648e9da468ff1f6ed9f8e9464538829fd1ed112a415a2415d29b5290b14a4a90a4cc14ed598fd4158341)
(br 150
(k 7 11 0x58c2e53143d6ca0ade505051fec64a47bc741fd6652c16d7492923f83fd0c7da0a255ef49a9852c7c4f91ed11ee9b2fcf5addc45588f304b17d8749fa9f254a92c57e53d374d8c12c5eb59252828e71f71742c5a97260c16b241529505fe254599374f9f44a889bfd1b318889f2a498a55da0fa4aa6c9f23c3e9ea23d7222ad34a9fd4b61)
(k 7 11 0x2b28d3b4274999cc14564809415c98b6120b495e8a5a2682d8486d65db1508f4068244cfb404283437494380c157a20ad114e53d1f1976891a35113b413a58a3c9f26e73058683edef2925288cc459919528a598d05fb750b9a98749eb3f1eb714dd05ad8adcc68256c9ba0b6ba49051723b86f44aac5c8e93e90544a7c9890589a6e7aa3c8292350505a48f59ba6eb31d))))))
(br 74
(k 7 11 0x34ca4c14ab19e599c43b505448a19cc7f6787f1ce828ba175fa7752a8c1565d829da888a32acb18a834c14ed16b111feb1678911fd4a8f12334e067d8b52c4ab48c892cc3fa960a20a8933c90a95ce990ff3d56a2648d3fdf63f5ce3f43f53e50d6223d4a6d24e7e93f3fa660ac1)
(br 128
(k 7 11 0x7d51c8c69a8227ccf91a6433cab858469469b2247da3c2add247d05fea51213a616156892344db042fe5e8f7f8ab2ecfd17e55a3e2ebd09f919235a95756da650c67cdc45cc744d3d5608946d344891a59d057f110ab27d7a08f4f9f56a156bd4888ba3cb34e87d2244dd827f2163fa3d4a0ff4349c91b4d3305)
(br 56
(k 6 13 0x21c9f232a18c5ada8c4e90d3a5363a53e6d1f67a8fe4451e1ff3f4d93a4f95209d829dafb3fd468914689905748a911eb5868a98cb3c7f8475eab51fe8d518bd4153ec109d8289927606b3)
(k 7 10 0xf29b122235a2629dc2c4d16788d608f552a3c33ca5518cf1a682a95d23ed054c8fb3fd827d1461e46f1f53e305361f451a2474acc4ca6cfe2170521a1fda2fb22e85c0d1e0cf519f4b326c40d4a4d50b58a3c773713a52844a95d26087d22289156770fa2ed127f4c881a7eb51fe314da679112ed12ab232a52751f13)))))))))))
(br 91
(br 129
(br 149
(k 7 11 0x8ec947f9f28e87394bf44c58a68d342949d7c8ffa68ff4c8c52e6533d14d9b91d94894ad5ea34ca6a35a2444afb4c1ed4e8d2d61a126d35cac488845ad5fee909fa3c8fa74528a568bfe920a2598993e9fe6e1830d2528694d7fb454e10aa713959a469d08b698f2a55cc145c87c9668b54859ca42f9671d41492be53a4a458c75051054eacc4ebe536bf)
(br 77
(k 7 14 0x203594f4a691d92d2c2764a80c8c28e3a8893121c86ac61e2c4e921a0cea32c4e97fd2537406468d26e919462230d13b2558b9c1630d91a3a3d4c13a6522c486a32c121b119b83c947294751116f86ac488a52e938860a6442cda3dac64a21f1180ad411a4e9255896b291631d3691d2c56612392a75f2bf094c367e4364617e3eca50d8f888c3452c666f05)
(k 7 12 0x20a7391608d94891a1e1b3f47c48d1f3e94eff1a68f5d94710e414b147cde163b1055384654f3f10553c9c8796a82c7c20aa720ab98fd2cf64dd1608d53ca48f82fa8c999fc348fa46ff0a793a3d7612349e928097341172478b98fce45c8829fcfa0e625ca51947cde177305cc7529a584ecde1649d3f09d2e6971f065859173782886849ac49992d2c87a2dce23a9d22d7eb3)))
(br 133
(br 105
(k 6 8 0x3ba64265053ea7c3a44f9f4b954c542427d4e832a76027abe43a66e46452652f520a94a6ee9479193d5063f572a5)
(k 7 13 0x29480982b506094b015a8b90912957214a3e9611f4d139a7e6ee91325989f245830d14a4dd330182c9c8689b7f8a92963226c7fa956a5248ca028f1830d82aec14b010a6a1c4954d41ac66ef58b84a5267d0e68f26c39ae6564944da1c52cbc4c94a4e8a55cc845ca0305458991943453232ca43ca747689d82ae5670f))
(br 127
(br 105
(k 7 12 0xa92749903454ab920e62809114845494b15ada2c86a02265a2bb0f65dc8c131358f69d252a6aa49cac61a028d361a8e8838aaa4990d6a56888ea7420e527caa441a94388f941a65ea02fa631d4150aa32948ba7498a3e7b26252a2d734b)
(k 7 12 0x26d0f058bd51a149405467d1a23467274a0d320ce4c49f57086a36933f4daec0e25c9fc1832f4443c97f4d38972930fe39a9e1e1629b14e5893252c142f92338ad42658ae75dcac4f4b12fd36131262a931440ae57e6b17e4056a9b518404b9529e4295a280b9c4054a40582b5172404534ea76ae62abf45880a6c27a998089962b9c4591e295062c4e9202a54dad57733))
(k 7 11 0x10504c9ada61dd465dccc1fdfa434b982cac42652136435769980c8c17f334582fe02769017cccd3622e5996c7ca2e9629b1717f2944458bd4afa9a14a274a55c9e4bf94bb41e43c94d5fa758af926e5361a07b42a9c22d661bc4f3da7447916a55cc16570f))))
(br 116
(br 133
(br 105
(k 6 9 0x12aab11547ae44353e2ad12b51114551a1ea8da6a1a3463aa91562562a1055cd3d1f4bd2eb10fe4fa525587ecbc535c89cc749cca468c5493c145366e94c0c8994195bf51ea5)
(br 130
(k 7 10 0x2e5234a4296333747c5890d405663291e585732f08f14a5252eb997aec59832a5c9f9b858ce44f92f2f868a5029a0cfe9327c5063a97a5d7211d6099eb126e9f25658a5c1dd2b4ba951f2723e4ad1f86a6e1494b8fd721732b1828a8468db4d52cdd1f03)
(br 90
(k 7 11 0x12e8f1194953ef723e2ad4d378653f903464f54f8a6c0d1f372e4a7a5e47c8f81840d634d7aca45590394880cd521b6aba0a544e022266e4850191cd448e0222643555e8958899bc4495c869aff0c14693211e97d34c148d624cca8cdc9bd36230d)
(br 85
(k 6 10 0x14133912ff232a18cecf0fdaba3c1589f3fc5f2994f2528ebfe864a51e9708f25501a78a548dfebb05494a8314a95224de0a28524a8caa47e21467aa4a653d411ff234dccef7)
(k 7 11 0x814741e5553995532af5290b136a3a50d1f53c80cbd7ab9080c854a2ab214257a0eb578ebfc4cc34549034b8689cd3e3d4a594893a6681aa61a40c26cee7ba06971324257a9f7fa3427d7a1068d23a974355225c8312e41ca481a3d4b19)))))
(br 127
(br 145
(br 77
(k 6 10 0x6d1e44c97a851f451a6681a344fd2e81858a5d767508d609521d433d2e8d5894d4b486d6d6a4157a7112e7b8bd638675da0ca68bb96a1a951392a54652d2e7b8bd63837d5c8297a6731d7701)
(k 7 10 0x4c8a1c752d58a5c35a7c33e865da8c31cf6958752949928c4a9055284aad53251d45767f0a196c5f8952d4ea7b4b86b4f87b0bfa89ad460954bb3c51ccc2c63af755a34046a8cb74b2acbb808a35361a13ef7256970d6a32ec22576194f5106677b88d1d48151aae3aa9))
(br 130
(k 7 11 0x17c9526cfd162710c17eaec25d6255b1c162869d52e5dcfc63867a8e960e34b4b9762d4b1304a5097a5d0ca5cd6721832d4d5397e81ed2b38a5c2d956a32ee7f131164dc26e1b3f9487ea8c9aaec60a96aba6c4f6967b8f8970de29a754b9ec7ea3e5703)
(br 95
(k 6 10 0x16a5c9ec5593604687533cc63a18d412ae33cde228b5484455289222cf51ccc8884dc7d2e26ca345c9bc466303)
(br 90
(k 6 10 0x5291144aac54aec13c4054aa98b93788a2c8692d888a390a6c19d164351f14d8689bd46233f4b90d445772b2420ff5150e522872d8894b1732d9ac4c94a124a61a4de2303)
(k 7 11 0x4fc88ac4b904696e965d83a9ecbb4ad6222d2b54c4c8b88b8e8234bf1d5488d0a38b875106478ee8b8ea968223454b3c8897a89968b910d0bf1da5a5ca487b4ab1c7e952bb958f71124588ecfd2e7ba343de6a2263aa91fa25ccf2251a33c8954cb626ab)))))
(br 129
(k 7 11 0x5f82fe9a9acdc5fca51a23246ad4234b135afd1f4b14a26e464dd0d4652e15d8ccfd3707b93a330d26e8f5a81f8f73f09b2656a4dd4a8f6987d2568d2c42354647ad426e529b91ebd5fc444aa2628e6e2471f147373992747d3f23e1243b9f9ec9ba3e91a8e1a10f2944d170e253a2653577270de38929436bf2b1179aa3295cdd1e2f412e52cf577271624f54ad31358fbf57305)
(br 123
(k 7 10 0x14b190a58c957130a555860c661a19eab15252a7e678cf60c66271d1375a845aa49b5f8bf232cf5592d4642a51967aae271123a1521dd1acf55a0217f3726c2fd1a8c9370d633d352d5444767f2554aae2323)
(br 130
(k 7 11 0x67a3e0ef1f08f8bb3d474b0fd97aec479358f88d25ca7292a8adeb397b1c52e3e4e42c52e52d265ed326e599371633986825e965866b5f5c89ac7c5dcbd8e2ed3919f4b296714dd1f271625188f448c7688971238686b63972a30e28fa5869a3c52aca444e259a5e562e44a932c723c63a322e5a6875d831b3cc70d167a8cbb0ee4792343b4d573f)
(k 5 7 0x2ac2d433d568d9ac5c9388f4bc55b3e5b110a5698ab15663c6452b4e3afd))))))
(br 96
(br 125
(br 81
(k 7 9 0x233411fa8cca48aa26f903fa966e4349308f8ca965e4bc9f26e869727f91c140658acfcfe1d5050fa47a9632264a529f297e87f23286d7c9946c5c2d61a3e9394b43ec5686177234d9011398295f94c351aff)
(br 88
(k 6 9 0x9092d2362a11b159886d928f945d291273991f059ea5437a167f91742c7fa6ca64fcff3d88d3fd05127a6c2d1e49d0b97c348aa1e7f84991f438b82ed2a4788f63cb616f5)
(br 82
(k 7 11 0x344a19fa950fd7a894c55a229c83107298ca044160643cfe2330520a85a552e8f226a5a161f480a6c26cb650d0b4ba561e20a90a6d76ff10a29b1725b059385d92e45cfe25e574d0fe5d92f2d85a324c5191ef297eae4415361a3059388f8587f10b464ba9712a8d9c8968bb132544aa344f94e43d3679a19274a517415fac7)
(k 7 12 0xf749e5ea192d3a87ba347b919639c44658e895ea7c7a8952f47fc153e10b80a32bd0712168c9f4b92792b2911e7f973054b8bd41482a1eff4dad43292a195728c90d53432bf4e721aff4c8fd4644fe32e73fd7a24e7d24293c0423e7a9524a90bd5f2254991336d12a18f2780d6449e0286a32912e60aa7))))
(br 133
(br 90
(k 6 10 0x5ca1a3f14b26e4a8c8a6d2d0586a3c2529b9284bca63225c9f5c89bdac4fcbe1af7052d2e47937295361aff2b2528a55e9724161a26a8b7fc04475324756223d4a475fe2d69794b47d361af5)
(br 130
(k 6 7 0x9f29431d6652b445994a272a54784aacc4da958f0116b23e722ce5f0d2861065d4a92d474954f8974b4fd11f1d0ba7ea0d4ab9)
(k 7 13 0xbb13ef70a4a9aa1a96c72e5663d562116b91169526d4a1eab129492a33290f752ae5070f0f78c847c0423e5280a547f9eed15290d58a34469fa162ff9684ae52a55c8589fb2d8685eb1cff2e50d26b0f048b1d665c94b2d8094d1fb350b19bc741631d7fa1b2312f2548f31d4a106479d4651c4478e29558cb5ea18ebd11f0314af50bd5994a5cbde3297)))
(br 129
(br 77
(k 6 8 0x4a50d0fa5ebfc98a0228e1a8d0a5948f788c642352a23d293fcf23d50d58c3c3e8e21f64a23e221624ac35feb52b29b91e6888f8c91124e1b05)
(br 70
(k 6 8 0x953da5c9f1137f8ff3e83dbfd2aa521ab111d8c82f99f4b0bf1f6891d05f8ea0b1f4d512a316289889a3a476326ba589512aa52c656465768f)
(k 7 12 0x194f51ce829015aa2482ae48e9ce8291d4056a710b94360a878717390511f3723a4460b0d9585cc14e75dc9c1d65213eb9129538739f4b551a063a1467d2d6221750d0b942c760a10547a7c73a664a63aa75e8a74dd291ea94a6e8f2aeb952c64888a3296523fc8722294a547f8b92e9e61e3444a67a952e60a404599472514652c643fd294154e4a9055ccadcefd)))
(br 137
(br 126
(k 5 6 0x5cbfd0d17263a231912e689f229c9aa5dff0f053946c76897305)
(br 127
(k 6 9 0x12d3d9769712eb523a4991d4b84b60a25e3a713d8a5ad517431464b4bd4b84b946892e56b3507d254894b895a5448c639f63a82b454a12e2d9769558880a6265105a59055da25468d)
(k 7 12 0x8b28d128ca3c93a1eb922e5c98e22e8f31d7a17296a942d51e63af48d9a89cc345191622e96235768f176a5a1e93ae49a8a59cb1e0a26e8f43429632c788c0452e522d48d1264b8813dc663a88bdc3f93d4061e23c23e73018288114e51994162719ca3dcef9)))
(br 149
(k 7 12 0x23e93a5a8eae449d2af91295396641572fd13d5c8c712aa508b9e50563a1aa725282ae5fa14a5396b177a88f26ef57cc3c1a25cc158e414435629087582cfca191d4351a23b434d85cc750d7ed2d2e12196a5ce7173055d90d5444d85f13d174b0fa4a8955a9625c8bd4344aa0afd53a5e1eff)
(br 145
(k 7 10 0xa34044bbfc2029f9b9055c9fe3fcf6f70a1a5c7b8788d41501465ee50cb127ca3202a18d62550168a35ff4b12a8085192a7f202449a28d7faec94a1a6392920a4651ac77b81363b311322d6724b69af54345e9354b60a294bd1465da369a234992f4f92b6aac16730120a16dee518f50ef01a5d0dfe9b)
(k 6 8 0x20c19e3a88a6c26e2208ba5a6dfeb503c92aa54585899c1e58f4b1ee7c9fe850ff3c8ff3d563154dc3c88a6a49447c05f228c8f972bb7e8a32028b26280aedfee7)))))))
(br 126
(br 82
(br 92
(k 6 10 0x44ec244d1739d0f9e851a5eed45ca8c747bca63281095b9e3a1fed33ee262532b0f2538783c8c2ed0c31d0a37bca6333123e4f5354662e4b61701)
(br 74
(k 7 13 0x2ac81524f510f55c04828559033d1566390350d2b7fcc5013d61e1f282aac4167a98bfe2625263c3cab406227b262404f58b8e7102d38f87f96e26a3094d2e1e8084f603177d8d34162645d1120a1fe8294a2e88d8c4c47fcf61e8bd365622695a44a0a5b018590b10655c5dea8f)
(k 7 11 0x26c8ba74879f6c722e28dce43e168f18e23c7bb1cc22268f888670f6f728c2731d4ec4d0258c85a3c14717a0a74c7809f4858ab0fb2ca3c9498e7f8c2409f4be0fb3de5243cfb8b9317f9848ba1e3de32815384c61eff29640c5d0b0678e9fe85bdd0642e02f5)))
(br 92
(br 130
(k 6 8 0xba971358f9274fe2695acc1ed3b29089a570f4b9273dc33c0c8b22695c3d6691081a8e7e254854b89721566d1)
(k 7 11 0x7d88f5593e1e4a312b7faacf639d0b10d73a1e85a33291134aca8cfe331d4ba044f88ba455640d1310f55952e70d397a2640c55c3d7eff9888791369a744eb9cf620689cc48110e4ac8cbee5ee7087afe564e53189bfc47c2d2e4650f42c81b9d66bd21e7d95643d1321efb3d87fa1687cac4b529879472932f8cbec8ca1e1472d7bc4d2e21f0b12e2ae1f135988ebfc4ebec2ec972e8bf3ecab7bc4e62ed))
(br 84
(br 124
(k 5 8 0x2c2715fc9444d5639c89afcab51a54859411569492b26dff3187931263130cf2b5f91f4adcec5)
(br 103
(k 6 11 0x80c2c81a2644d2f19116859370f20244da228c4450b0f4aaac8c89521aa381b9c4651743d0d3fd1622265255562230f25aff4d8ab9474b81851aae26bf)
(k 7 12 0x1ef2921e5f9571121ae708317a8b5f895739563d48790f33b451aff098bfc818e9197684ad3485a1e2221f0b10276bee524041c4f585a1cf723a88888cb5ff134c90f097cfdda87bed032567aa030b11d4e9567fc4cce4343ee1a8c89b8e84c63b4b8fc0c1d5fe55c4d469715642c40d130f7949c66220689afcab68c74ea10b4bc3c87aace74c887b45194a468aaddab3)))
(br 94
(k 7 11 0x3ecd31171e54e4eb9c5456111d81a1f314eafc12e28aacb342897a27314e8a740831d4e4ecc440d3acf12f47481ca53ab338c643ec8ba169f4798e4c44d11e8117e91559171670b4ec044c5fe1ceff1fe990f64ba054e1ec4751940a5c38be434d0f7fcc53a0ff989e430a2244e62850f79f9194ad134ba0556c5)
(br 78
(br 89
(k 6 11 0x7121f0b10b40ca5c4da226268c3ce72267ba531938c7440d1343ce738be43461e85838d2c68c3c38a5f1989bb42442729fdae064be26718cc1450420e16d12561966a7187a0a435014adce99)
(br 85
(k 6 10 0x7cb148e8ff44cf7768c51fe8328cc4678939ed2a910959ed2a505616293f33e328122f0119e858a5a724bcad137f87b28c87afc6792e0d39fa0673138e867c3d0b24e4bc4ddad1)
(k 7 12 0x1f689bb444e96ff09b99898bfd13a588ed2e06cf08ba2e2624a89a3f4b81be44a50f39d05818d3ad9034d91d4a4ed07fc0cf70f0cf81b9c4760689a2ed30ba2463305a584650f7691a40ca5171fe7c90d739a6991230595840c5c4a632ed0918cc15f6a7)))
(k 7 11 0x76a2282a8c889da6991f13f7fcae0aa70da42d9e4b917518ff2570f20a9cc4cf6ab12e7d84bbfc9583dbfe7e3fd9f0f34d4e25c25f138290b87b1d661664d59f1319f0b10b598979f91167c3c475358993f25e56ff55a6423a1ee22bf2221d4997fa5c8fa2669be5463e43c8f64b9f2811f23fd2e995390f2041ecd240c44898c288902f91119f9fe1ef0b4ac8ec4d2e205117ca6556c5))))))
(br 136
(br 71
(br 133
(k 6 8 0x12a2247cb1626ab1325588cc4c954b90140d9eb511340e322d4832ac4ac3c4aa5e02a516a559a2206b525e1ab1)
(br 129
(k 6 9 0x8ca9492ad487ac44b9a7130bf998a3ad4a589a2c8ca4a8085ead4a52c66e9b11a5e88d4aa0a1ce82bfd375289f899a3c4c62a556a1ce5ac94d1435632b20a3163244da6bb)
(k 7 11 0x3e422e033304dbe455937019985294f050bf62be6570f0174bd45afcae855a8c5297a8b8a977011a70d998c54cc0e35d68855a544bafd8b0f156bb95bfc27347698f91a6ff9990156ccf3e64e31c3d93f55b4c8c93f69aed0e1a6a71ce5fac48687d4c60225cd32edfe84ad4e234c973e45a8972333952a2c235190f944b15464cd163fd013e53f69aae6f13)))
(br 81
(br 129
(k 5 7 0x21a92a333f0ff7397e8b24a8ca5253c8ccfe1a44dfebb26e495374367e234815f9fe9b)
(k 7 11 0x11b1f808b511222552136a967afc678a95faadee08d9b92d0be8d4a88d2ecab62cc4535a62fc9b9bc34739a65f8bf34d365d8bf2247755c05ff33137436024dc63a6c80a4a6285490b258caadef232524e53f8692927f0d272ff3d8e74dcd320282cbc3b8e7152d344bfc3150a224f954afd1625489314628549dc9744bfc2a512cf13754afd56203574fc18e897fcb4449a3054657713))
(br 61
(k 7 10 0x92a32ab7bc8c414f987896b144b956c718a2ed563e52f3f12a68c3dff2b1768c8bd5f8f7949054fc5aa0b2734cf7868f720abb0d152b4dfe1eecf1a6ff12e464972d88d31576112ff69cfd57130fe879190b59fc951318a8c8e7678b12561f2b948a3b3c414d358862a649726d6b3f869311a7134adff03)
(br 76
(br 128
(k 6 10 0x21f234cc85a06878c7ab87f22cbb156c7a1a550521e55a0626cab91bdc7f98e31c9734cbb8f9059a85db3c67bfe5b131ee56d1648d7621ab50c796a5c63c3e172f)
(k 7 11 0x3dc2adf225dff2b032cddee39c53cddf2558aaa5a977fc4c399564dc8ec4e0644dee34c4fe0a4fdce87cac51d3f69a0b137fb4427d13699ce1a30b0b33ca6c22c9b9bad49698aab7b834616b326c9bad4e71299fb4e072509bcfd2d58a260d73f8185a957377b91340e0a12d5da7eff13785bdca612eff3de5f0d))
(br 134
(k 5 8 0x539333dd56c50bf819eea90f79ba0ab11628289fac5fe26f0b7b94c7ba0b2f)
(br 127
(k 6 7 0x17f4d17ebd1764b8f92249789aac859058990533d5d53656d10a911355b163a2fe9a44c698ab87afc1570f5fb157b31)
(k 7 11 0xf718af91190b343b46160e6d1829130b169c945497ac57c82c51a2163f5e9943151a344c5a6905136bf5e99e062fc528bf54a2c24abd32a6c68a330b7bcdc466167c8989a30f41452c65eec71f244d237b854bdc54bb64a4144fc895e88954bde3227d0f232466164c525918bf89bdd8aab)))))))
(br 81
(br 146
(k 7 10 0x40491be426d9e7ca46f71237b81953ae709d2ae7e47b4c2ad520e34b4eafdf31323a91894a6b4b48d9e14b67ca4679031d0ba3e98a3149b4ebe57e1ec4dbe40e29d9ab3dcf0325209d94a6b3f3d83f97f2313a3d5321c4b927e91bd5625f8b89fa1a8ac8ca58a97b8b91622e4a35f26aab9fc4dda2274718a3149d84a07370ba9189d8487d2760651d2389cfc4e89d698329747d5489d62c5df2fb)
(br 156
(br 125
(br 124
(k 6 8 0xfb371ff2113e314accf4f59f95f7fc8ca3a7e2744ca527d7fc4c4ea621944a8faa90a54492a264fad39e98b17)
(k 7 10 0x465054a44a62a14a58c55fe4560b371a63142c5dad38689fa62ed416332f252978698b19fcbe0a203350584e33f97c15297fc4c4fa5e46505113254b9248bf159f87a9fc4f67eb1aedff230fa4051a2e64610146cd48097305448b5232b92469908aa146568ac480a3268a628d2f9191721fc8a9f5a28c92469a7a3b93d2350a234fe27b21404d13e97d4b17))
(br 129
(k 7 10 0x8c98a464a9314b74b24647632bb20a868a71c63a9b0716794b2ee2e1630d4660a0f57faec4c5fe9b91a34252ff86a0a2e5412c4a5cc63a23a829c48ba063226b1780ad44647fc4ed62a44a453c761a80a369646438c3576455190e31d48d36e7)
(br 137
(k 6 9 0x559238b99f3524655bdc08946c066a4f50d948e7234d30a5ad5522e44c9f5a73d8ebfc5a97258897a7452d247fa6603050c5329fe82847b15562949d101549f5ce14a8f22e55cfc4e8993ebfda6f9)
(k 7 12 0x45e3ef926a7c94b8b89945c8ab3e47011014655641646f706b9b86b8b838a027b14d3b9172f9ae3e4044dcdc45e864dd2c1dc89548f52251aab22ae71212948ba3b31044d2cbe0fab945c548e91d7aa02f93589921b294db4e664f49eae41c43597655ae63b3105491aab2ed122a4d39ec044aa025d956f50717a871988638ef0580a6e46ff))))
(br 125
(k 7 10 0x10d45c62c848b9194b90543517b7a1290b4c464c518a4b94a9f12e4f909054d447901464bea58bd2c27e0af705053a94bd62e4f4d112124349389294854969ae60a13a713148d848a522e82a74828710e240d85dab909238ca6321d48112169a3305121466962a50aed094bfd8a54a6429d5269ac61b3f)
(k 7 11 0x869732341452a2a33c9991c042034b117155f901455ce0869ea4f1297a97cd74b6988f9ac4695262aee46ff246f71ce2745dae63269842d44d313a698719f9ec3462a8b08d68aee0a45498a2a8b0714ba4682aedfe267351768ac160313))))
(br 76
(br 146
(br 124
(k 6 9 0xb08f27f1625e88f32c0c53962c705ea0c659f832ac51ebb2263150227e46ab1034d8b12ae4e206a72ad8ae703998e4e92ab13f88594d3e2970b44d1ed3)
(k 7 11 0xe27abec26d6a55868c0da71d068c7606e7206559a626cf7162f53461e0b58ec0dce7b2061c5010f74faac809017a85d02fa0d3b3568c3e161370373acc09d59b461643d0112d85bdd56475130ef0b40d0105d4048185bd56a24f0373b3c2adee26c6721a7b818b52ec2e8b34eac41530f559a6d17a8d30f273acc84a8234c819fc9b436b2b516a69aa40e63da561e7baac55a1a63aee0323))
(br 128
(k 7 10 0x3fd0f39c4b9165dc4c17645d2d375a8a50f2b3879374350f18e3d6832d0ca4994b054bc2ca69ee4254d3992729b0f4241cd3e16b0d3bd2d2e25c7fa9576fb1520f2739cd663dd3e6387fa1a63c2d2e12f5331d7723)
(br 122
(k 6 9 0x94c2deeb51237f82ce8258cb616972167bbec4750b5890b849373fe820e262a5e430f11d7f847a9616d3)
(k 7 11 0x10d344899a6931a6a508296b0b86bdc5a9a642469c152a44d2b0bb21e9795c841767129d2f09628469a65dc144591322d2b4b9a648d771d6889707b4b8e725d76c542e1aff0b52744b976ff6289d68858a544b8975288723d76d18289ea542edfe9eb161216a589cc9095253961344849c5629711e53921344b14baee1afb))))
(k 7 12 0xb919eb51034e96a31481ae4b540ca485898ad48181c748590b7d93f4c4cf0c51fdcea70bf8b9f685a7c5fa6e06bd0cf8587b0535592e9fe2e1fd0d2f617157d8879ec4d5cecf81ac417e58c9e1a2ecd38993f2c61e0feb9136b18a8ab21e2ed56b185bb453956156511c469956915e8e7226d32fd3a09b81afc45e4e81b9c3984ebd58e27e93a168b994795d92781bed62f9)))))))))
(br 91
(br 105
(br 127
(br 128
(k 7 10 0xf61ac7b8dafca693d11b9ed060e9911b48cd60bb83a649d9088b41c1cd3f1b5faf422c96a631b4ed7f11045e7296c1e4610a488fb3d13b2199be44569e0fb399f8b5275159d8488fa8d1a23ea7c3ea664705)
(br 92
(k 7 12 0x14a5b1ac52a0c8aa8c8289128612689ec11668d34ea1a2798ea0a4e5630d13a23b171393f48a9467a56a2c97a4243b454a24d17424528a28b5e89d9ec8722a8ece4518f643c6d63310a3414c6859151471d4145094158c2452b44f61215eccd1707)
(br 122
(k 7 11 0x216f90bb8f93a5695f10b2ee968722a8fa433b52d0423b4b7c894be53a4a55a4bc8ea427d242ad27aa5a428352a2c146710e2819485d296a3252bf8e87d10ea12428352ad412f3a91b295491d50841ca43ec5446cd73d0fa35cbc52d072152b44216f923f41968509073d1a32f8e8569a23b2467c9c48fa16839488ec8c3e906a510652eb61074ba0c1ca5be64299)
(br 134
(k 7 10 0x3ca3c444a5c15a21e50538a7c3e9060833dd2ce2a32622444d17d7e20b391059cc84fa1f482c1ce29d13f83a621d48d688b505f46b465276856d3b46b445355b99c1e22a92969b87b488e26893b4ccbf4862214424ca271094a772f389ec0d7396892290846ced4b9897ddaad0d63d846bb4b527e5ac4484a2e85a6707419310f641a7c4753141a4da21ec9f0d198a12932455ab1)
(br 152
(br 104
(k 7 10 0x2848f14a468852356222c7f9b8ec588911629ba9a8d56876a1d424d176163498d8909623cab4589daa19d9214744754a7691b494de964a446d345688552850a15db151625293346c442ad1b1dad97c2c6662c6d64f521ad9212c6764769683)
(k 7 9 0x5197f410f24396a4862ea509d45509b2a3ab1156848bb8bbe445e9a475fa10f5b8dbb43b57e58a4252d5b9b8769453d14d3d9172f2c49a2ac6b45cb522e8dbb4be11690af52907b22d7e4ec9f58c442191b2f93b3dbb4e2ad))
(br 131
(k 7 9 0x42c85a0c90d6c5d8f6162bb41cf43e4fa0638eaed3246cbb84d24a0a128885e94d4c9c6421418aa435b9e8a0c5426683090935e9414cc8692ad2424869a486920a5a6c8511998a4c74498a123a995dc867e0fb2122a8e91da493491a661ec939f97c4566683a08992941f54b1514dadc44fd13258c7672d1)
(k 6 8 0x212ed0bf4f63b2316290a7aa513911b61a09da11b093b69b15176294d6424a6a2aed3dab40fa5b1ad4a13b3fc54a54f846ab6a110a3fa7c82a44f6d1)))))))
(br 133
(br 116
(br 82
(k 7 11 0x1f4ab23a8f0d147ca48ea325591da98b53445691f49949343ea5255897a4ed14797c1fd421fd5a13e45a04fa4a51d2d44a51d2ca2c0db4d4551d7ab447d47cdc8f91f0997acdd0220f271a28c929455eb3747a0c13b05a0941414fa20c9c9fe2e23b4148516b9)
(br 89
(k 6 7 0xeaa9162a116294a44878ad24afd4766e29a7e9b49bab65299202252752c64a474a7a5f054587710137a2d329d)
(br 117
(k 6 8 0x9ba1aa920a9d162274ab0ff378ea844a522459054eae41fd624dd32ad092a034193907998994152997850c75292528ea666e8f)
(k 7 11 0x1470ee568b57ac9c282774e89d4fc7c7acbc5495a2b522424b1475422c46f0a1aca02b51f53a0ff374a4ab4c84e4e7370fb0d4fc8c569422848d58c542655e22b2b2233329a82c9c4cc751e505334848ec9c4391d8ba0b394e8a4cbc82868a349d58ce413b6d24563338688b875a0c7449d394ec157307))))
(br 88
(k 7 11 0x53493264599266523a9d084d35da27239cde564552d4760e3b44399476c6c7c84176a3a9d92a842468a8912656725818b34ac88a2b3722a265672576ab421f2516652c7e0649410e4cacce73776b442b4b5346067592f09f56c54eb10a4153a48acddb0d13a2668bc1dd643c52c7e06b9)
(br 130
(k 7 10 0x12b528a4a96362453a7d16a276146727d4e9c4489393e89d9079c9f4e21393e8eb4f9c56b0d15611e998d8eb41d6a081264fb394ec0448d3e23e80acc11f2d8dc1d322ac7d232526568f20e8352b44959074ad0249d2223c8b11e8523295a45562cd1706f599d60de4d1f60f414e9212329589d22e0f413454ab9)
(br 144
(k 6 10 0x4945c89957c1cb089d8f838a76321d6992b653caf55a8449dd60fae759a764a126ad0b3738f29d86bb48383ea764af91f227c8da645ca757b01)
(br 151
(br 92
(k 3 3 0x5ec1c5e94afd)
(br 122
(k 6 9 0x8727623e9a3444d43a942750ef9038a4a8fa69617c847d849ca1337a0a644e9524c8a92789d29499525163e5159592b06152a2d5a2a49d244a0a5a43a656729)
(k 7 12 0xf95247e93788a5222aedb09094a692ad1dad12522f438a751b13e2cca5458a52cd0e47cdddb1902b8baeb4c83ebe57a1328b1225489f569423e4fd4c9cc7c857be57a424eb4ca3e6e17afd1662b56175bb4488e221d42f94e8f90d14c93ab32b6532511513a48acddb0d)))
(k 7 11 0x4551983ccd291f3370bdb08bd3b55a3b5a2869373aced8ca7c838b3142ed142f992d3c5263aa69da496823f6531f09293e0e9b852accf923c508e25c93e9e09d3e9014b5255097241d3747dbc9297241cf980d3c9282cd332580c3eb287))))))
(br 115
(br 130
(k 7 12 0x9129423675bb4e240d1b3ad4e9d071768a4a72713e848acceb53890a227d0fa257391474b8394b4ed274add6715a853a45630d24e9dc044fe5623d0d97896c3486cae0e11e4cd24264fa47d6c4f9327122a52a9e36d123e68880a748fa5e915991b47c3f8d147cad4a13f8cc6c4994f2b75846d2b4e91f242eb13b1b13a49cacfb4125a8d89395b460eb9)
(br 88
(k 6 9 0x11b11b56bac56a1a5cc1c888ad3462a1325d1b4ad2764a44424e565dca45396641cee1b0313a4c53d4946326542f9)
(br 81
(k 5 7 0x22301099978a57ec6c809093b4a5acc5ca95fb1f0a12e4c64448d973413a93d27438c6d3307)
(k 7 11 0x2f4a52745e94a4ea04848ad8392380a64285097c845a57258181ae7e5be631b25298c7dfa4951d17b3113a2f84c97a9d9297341839034042ad42f909981c6c2757a4053307083d05327c9da46d4afd9e9e48a9664645eab5d623c9d2e60e26286cec3990b2b2631f14a29e631b1412853a868bd5cc1dfa1f4a17ccbc23a76a85d60e69d24a9983899276022749b93a55a85f321))))
(br 117
(br 130
(k 7 10 0x29c53a941232f474e29d24e264b529e5245d23558a71cc4654f274eba476a924ece224e911031d53853a044753a4f92b539c56a08506593a467a2529195a9d630d09da764e9189d29c4fc9f3ead420f413ea6637012124265e13b1723701237190429754e528749cc5d4ecac4888527a969f54622c8f528852427349d3b07a0842cf44e50b0d13d8ba7562b9)
(k 7 11 0x2b497ae424d7307053ab66292838ba4528e946871496a68f27245e7e2c6670d8382473346ba446afc8691a3ead427d7ebd80c449584bd43314650d8b8a714e3fa5e47cde36ed0215db0fa69320ff378b89bc3c584ca5594d4ec5e6222e889173eaa4505213ea7455a121fc732ac57a762ea19289ba850917e2753797c3dea17f2343e02f9))
(br 129
(br 130
(k 7 11 0x11e9911ea50939fa9c1c5322354f1f16a09f3e94f1b23d4a14a59a9c714ec6495899122b111ea594895a468fd248ca9d3ae911a1c53e1c459a9d3a34424566a758c342cd4e48c53916b34e846673413454ab9)
(k 7 13 0xad2e44fa0c2ed068705f274fe41d3149afc2ed3b6884f9b40833fd34da107314ad1ad124a39ab453c356228e13256a3e7ebb11a4f88d194ad1a30d58cec14a4c9fe6f2b7489bc6d2b1273b5fc442764a2750122e4ca867a11ebb52d0e2749592b2764aa15885092549cac4ad374ea2d7ef9))
(br 131
(k 7 14 0x2e48dc045da564ac5063a5bd33a6d6c5ec06a64ce1b110d11c6560a09f48b5269695ba5014e8a5a3440a7448ac61a0ad9272f45d2c4893a295162c5272b5c8d116a4681f67293d053a1f48d4cc06370510950a021325ec944043e97b2554943534787b22c242997a8510a27d0bd32931288f2712864b4b1424c4e2484a192925b0cad3af9)
(k 7 13 0x4042b44cb465e5f846b44e92fe031112f4ad664f459a4a2ce572f12b50afdfaed1561062754e5c89d2e5622e49d8fba45993a29a7b5cc045a8b34e8b35890b0d9d8598f7018d847d6c71252a709a38ba4539630d09358ae65705111809ea2429e94d9ba8497bd656f9)))))))
(br 117
(br 130
(br 92
(br 131
(k 6 9 0x734eafc518a31cc3c8e693a585d429f422c90a4e9d599bc56c7f5187949c5c4b69246c97c5527a0a72ed)
(br 87
(k 2 2 0x24d23)
(br 164
(k 6 8 0x1633d2fc859414b52f87a46e9053cfe36919378592313a76c2c9397c641f4ed50842acc879cd034e839c7b2ec3d4e39d272b)
(k 7 11 0x10d0ed9f89d3b65f192b63f94e49cac40d3a13b090879cd66ed29d222123794e730deb342917143a0c3d2f459232470117a4e9db2b434245db19ba9049b8a722e0228d0348c9786f1f64eb3246458e649d664124645dd2659e90348d7e23c40d3a8b1093d9ce45d093b5627f13959a9ca0a5e508a7272ed7389d58a4e5627297a4e335f))))
(br 128
(k 6 9 0x93a5a43d2710d4dc8eba9904cd0e4e8da9c9b8b320e2ed334393859af6374113f4450f97a5a147392b2738da4e11a4e93e7d27e4fa6e46b5)
(br 134
(k 6 7 0x53a04712448b9da53ac49ba2e4dd3240c37a146553b048b853ce63613737526461324654e3b07322d4f2b18238a6e06b5)
(br 116
(k 7 10 0x95a362e93a4d0324e14343ce72f1261bd662fc6f39c9ede9d21e8ba46ab13d4aeb614a3ed0499216b5a493f0b38cc9c59c3d4f290993994611d8ba8c3f9cd4250d035391e10c48e127f10339a74ab28d7e14a872129114a8b2656737)
(k 7 10 0x4551727448d394bce61fd673710f399671b13d22f61ad839a751ba4c1c489032867321276afce229d4a11e4d98453a044bd0bae951b69298e9c56a1419ba4448a3a7123aa76091b2367115609d28c26374908e9ccb3858a367cdc2ad61938a33066e8da9d4319)))))
(br 115
(br 131
(k 7 9 0x5ec947693225f19496a68f0ed8c941908ed16681af64a2f63a9d04cc84b1318750c590a64e64748eafd471b21207151ad490a663a8889dafddb0d14143509588b35e93d4344892f49c644996651c95dab9)
(br 128
(k 5 8 0x14148cf92f45e9f321042d04f99e84ecf46b5ecbc1f5092d49991a8c207255e846ad622bf)
(k 7 10 0xb148492925888a74a53187be446d5a4a4bd3b57247497bb63248e1a1f288aac990e25a973292c21567956972bd92c244c63a8684eca44da643daf64a129539734309d9489f5ec967a4949f111868a78c8f94445c96a4eca64b3f518b91733143562099ca6321c63b4326286c449d89b1513a871585029d9489f22c9b5ec957f03)))
(br 95
(br 118
(k 6 8 0x318ab4dcb954ce659c3c38a4a4451914325a991d28238c645995339c953a2b5112c61a13339a3c879418aa5a99a2d7307)
(k 7 12 0x4044ec2480a6c8189b84ac428c51c960617b2584ca42864a5a83a53a712c4a18488b81c744cce223a3eaa4bd2b45a97a9b928478e7332d42f6a72513b4b64b0d838ad17a56c96122668d13346aa4558852466646d3345af44348d4dad6031112f29a56cde1e15b1509d1f6922b47d9bc3d1122301a09232524a662959c439a062b647378495315694c8c3e93a4da4e9bc0e4af9))
(br 90
(br 133
(k 7 11 0x4a52d2073743467a1f252128694192a22ef10d91a4b0119e465258788cce45ec95de1830d13e26e1f25232ef3cd2c919292992308f9ba534339cbc52d371de9b8689b20613238d253739a3deab107393a664e9569b9118688f26e52e9)
(k 7 13 0x1ce12e91624a451c74b18691948c8ca628694623d631d1195390e29d4658ca6061431d1ea3e8e3292929ba4b231235d8e72f84a02cf21a46d2343e02404ad9788d0ef91a6caf901919f54648d6243c8f2ac4c9630d74c44518a129671399195da0eed))
(br 85
(br 116
(k 6 8 0x14e50c751102354256c259f2308d475ea4741e54ebd2e6131708f9b9234ec1de462f64b430ad3996737878908bd94a4b41166195192b4e73748ddf0b)
(k 7 11 0x1090bd84c5c569425cbb487a46f90ed45d2384887c944a612264bd92bbe167cd2c8b9174790124a91be67e2525ec2d117793d091928f998ab4496167cb161e871ea29cf51da7c9953a5e840a6c5e8929e5f29d0737789d7ca658a246f926e928f953c3c29d0acf222ef5690b5c884c741e53252c2c85bb49c887a168645e4af950c846785097267c2646067c95f2a12e62ea3))
(br 80
(br 118
(k 5 7 0x26f1713b0f05ccbe321ce6f0912f8cc2c29a7324cb128d7307)
(k 7 12 0x992132f234b111b5291a3d48da6f0958c8c4e8519629d81887a469d4dc51c6e131d0e67482cc738dc84e912d47a369bd05322048f2e54a21f254dca4a0f21087a3ea69bba63a3bcf541d3758c2c9293d87898a7a92c5d0f478b121c43c8d3a48c90a646311549616cf2cc286929fe4619e3f9962ea312585a2e23c7faf89ed361e45d0b979ce6ef9))
(br 70
(br 145
(k 6 9 0x232989d3291d30d084b3d5a3154642c2634d84b3d3737111314e9466167a898d348bba51186bbc5190d748774bca362865314a33a53701)
(k 7 11 0x739b9df0b3b49b8a92744ddda88ab4e652d272f15e4dd1e4d848a7460c759ee92068e8a7889da424c527e9ca9d4b4de2ea312f2e937275d216274a9c8b26e0614b62a1a792c4406a63be5286ba52611950531262713cd2c2b4e280cbc4dac4569364dd0167ba4e70f))
(br 77
(k 5 8 0x91c950126280be4ed1254068212d80a4a99a183064b4b9bc2c13739ab49d84919435dacf)
(k 7 12 0x4893aad23c1f29d4ae06a7115216861f25ea9c5694e5d436068b212889f215ccf2a6437696242d1e216ad2168f286a59dd3215c5691e52d433bc2ccf4e94b1da7cd0c4955a3b6323b4f9958ed3e67b53539cc389d28098a869620ef8b838d2e12c5202a09f53a4653d18b2b1626297b294354e5045e9630b28258bb57293039ab49d14a5eae616b3)))))))))
(br 129
(br 130
(br 92
(k 7 11 0xb72b0a72c6571510ac12322947b8f88cc762e4f44fe7a7b848c127e8f9ed4e4353723b1f68a8c2863647ca1b0a7227c8ea7aa10fe8f93f43256e9848b59ec93a3b3b46cb5a82652968d89f9dc643992643cf72b5388fa14a08ea9124ca568acc4dcfa8e8289f4bd539374f966215824e54a8b)
(br 134
(k 6 9 0x33c9bb0410d82991620ca9109342c7582a7058aee7e44646256a70e2a36796d0e31d60ad44289ba6d1a2048d1024ed3746a8c2b26d3051a9b5a824e9b1d588599f491967590468db4da8c7532d1)
(br 116
(k 6 9 0x42d2b11f48e9253a743d93650e1650d3d2831f4189194ab511ad1a489fa1e8fdac4eced4f292469583da473d11a4e94a60d063eff2764ac3fcec68c2d66294c1454529828ac2d1737)
(br 140
(k 7 10 0x16b6d29d27142584e20f68eb3d4e9d282185111c56a0fa51ad491295a24ec7e9831d53ca49ea82294b528284a84214fd2354223d4ad1a4846b3d1f2133f49d3b39d4f1b04da3c5b509388fa9fa391b13e9b8f88d1164da7ce74ed4e22a529829b18252a0c4face1737)
(k 7 12 0x50407d216829b5fd243d860967418d87fd05094d9773d27246d3729e822d53713a399263fd76a79e93717e51cbb67c6c5dbfe932b13f8d8937f89fc6caf99e878932ee7e8f09b285764999e52bfe9214a8b26e6e26c479ec9343c94b3c4fccea191d4fd26ff538a113246a9c264ca52485cdc9123a9939acc46a3aa30fa26f2340937399577fa6e3ed1)))))
(br 95
(br 77
(k 7 10 0x74ccc468b58e9092d57a345633117a58c54a0815e6e38a365225258d263ac109daf45ed044fe4b29073369676f2b84ec742764b2949b9c1c57a4ad3324a2f667532670d838b159868a3a85266b5125349f4a09012df3724da20af3726f0199a35831109d2f6821ff2b47d2329a88cde122c443a8443a7448af64af9)
(br 69
(k 7 12 0x115232928b326f15a091524a80d35312662b430ae62b418b88acc5febd0690da60a35fe20c4ec9441a928d67915304b373ca44e8a92e62a276e7839664cc9360892a742a49d296b5989c446b042927523552d167c749b841e6667aa65626f0d27e7711125a5a6e1747fa4c92b3e56f9)
(br 81
(k 6 8 0x39c1734349c744e849c94faf90cf24ae79487f0c1344bacf8e87d236233b08d9487f8e90108d3fcde224759f1b)
(k 7 10 0x3fc7ccc4a6a871d1062b49d2e687291f2739298b89fca6872522e889294444ec7488ac4b73b1fe869a2222ff3888ebfc3e9a329a491113af92230d13a58ca64a3fc688be60c75732b1f28e83444ec967e939488687f1ce52910f93fa742c5118684ec96529395849ca468c3492a767624ab14a51d44636b3))))
(br 115
(br 88
(k 6 8 0x68c4424cbb56c543462b3d0ba13649ca4da4e92926cb32ed5b251761a2939889b2ca9294646136d18a841cee0e10a49b45670d)
(br 81
(k 7 11 0x4541f62a2767d8c9254cd0492be468919494fa465fa4fd3186c445c96a428b54d9312872516aa1a4699d9c2e66292d2cea27c689fe763453d4950d4cc745c94e5d8b9344fe435fe09d3dc6c1d572235a34b2eddf29)
(k 7 12 0x20f1d4952b0bd43662262b94363a3e4bd2664a29c9326652b3132948b69b23a3bc6095b49948fd2525ec551d98a1a4a47ca6c2b65286ace4a8b2be1729f2849b276761664d9073b5289d142637c84ebe4c11364ea065211e3b90659a2c9b1f291aed32274bb137479662cd4e4ed3741a2d7b3d)))
(br 90
(br 81
(k 6 10 0x8d4250d21a7aca4869417aa7a52e631d26e1ee12345624dcef3fd37112764ea224ed1d29c839491d2728d2843fd7683919233fc689318c86890258a0ca77aca429d161a32941c7696cf)
(br 93
(k 6 8 0x12513f86c8c4191e4752910f23679417fcf447542132832847fa6e46b124643498a3e2247c41c8dfee9)
(k 7 11 0xbd439d22b32943563231a2809d2a51258ea5221a434390d5892974b0468a1a0ef98a6e92a1ad15884953187ca50d74c442f67a4a498c7452cf4f24456f11d689eb435890d44453ca5d2ff0cf4c5fe0a760c6423b19435830b21a50e62ff094a9e32cfa591721a98bfc56c2c68c44306160d238cc5fe9b438a0a3d29252ff0d14054a26c5063294a95830b286959294dd4a8393b98c45d28b)))
(br 80
(k 7 13 0x2eea658c8c5364a5284652577a3f4122a92d650e5344c94b417489bc544d8e65693b2558c2c4c9093f44695a9ec5682ff1237f9021ff234c82e5663fd061cd26750e699a5873132678997fc8d6223627a7d27a997fc8d471d2a622f317f8bb07aa8d3d9cbfe4621ca31334950e147254ca6e6ef9)
(br 135
(br 60
(k 7 12 0x14b264b104c5fe5ba5a1743132274fa5c929162a5bfd4f2b2524a6227c8494e94cca4b909992a7616b31723fc53be67a14a591bdd23fc5e9f2ad23a9923a928f99b874a643ea94ad949317f9744c57a262bd3e55a4753273436968b16274898b15017c88694398d2c7c9a33d3a5fe1a3591a28c8994a64b4b28294ba6169b)
(k 6 10 0x4c99c91216a90ca8c9297fa2217aa9166992225565217632a585ba4152d12e63a4ec9b9ea1ab12b23e4989a3594d9621ff3141cc106088352ca616183290b3317fa228b14994a224a5317fa6dd28d))
(k 7 11 0x10d15a43506b11073d4fa41c67976f54184a50d41b3da2a31de43477c047fb450e30462c2499345464343be227fb456210d77a3f0b21aff74a6c7487527a749faa5948a528e3a33ca53a6221cc53885a7d16790a521c9f8bcf445847aee222a4a585ba57a12967a2c538cf45894b0536790d12768d8a9a5a9e5226e4db444ecbea727cef88a8c458a51414db061622c9b88ba51b19)))))))
(br 133
(br 93
(br 65
(k 7 13 0x16a494d1a09073465a99083d052d48d321b4ed10799aaeff205422acff464a6c054a3b486a0eff1424c92d4654aefa59e4869fe1a27aaa47aa95561ff231fe7aa94cf41d6a2a4a58ca1c23cff508ef688479ff2d7a92339e1ab107fa52a541d6a3fe4623a5e94aef8cba48b90193893c0519558e99494b4ee1b05)
(br 145
(k 6 10 0x344c13e8d12c55a38a028d12b5692b3ea64414e955a367fa849494f46c0ed324b5630da48e992874d4e0207325a33ac51b49405fe9b)
(k 7 13 0x16a73ca43d5253be968f056bbd164151eab2962968f5090733d6a3fdce4952111ee955ccc438ed1320efa5a64f23fc92bd5632d508a108f3fe97070b152d524cb3d6a0be80a64a4a36a182824a80b04fa9926c838993c96282a85ce23477932ad1057ca8556730ff52ce91feb15085f4060a314e9344ad28443a0af9558779e50514256ac5ce93)))
(br 89
(br 135
(br 57
(k 7 11 0xeae915a58a6c19e134ef5e962ad3c88ca5292d2c80c14e955a443460a2570510a877683e8e968c148290eed3a83b66ed158a84949294849096325369378e880c143aba490974b10bd1d612929e692404174e982ae6829d15a809d2494e9404f56783ac950125aa0c6d2910e58a0a23afd74cdda299)
(k 7 10 0x419373710556541429531b242828a974aac54905484b142a74106910e94166ea1328a92944247d828b1415daa15c858a84794e9fc20a74965561e44dd32651a2b92748e4a525296791df210b93cba44a452c55d305a78790689d4854c95265074a02a52a5a2ab24280a74ba8b))
(k 7 11 0x14ae92c42849d5c8b93e8b9849372e5a30519e738d11a2b12e4849a29106f5ca029d1d24bd1f1be02998284ddd2751a24247d0fd5366ed13ac14b118299509cc688d10e6998083050a9f08b5ca9468a029917280a74de294ed1334b13276cbc528734c9db2113a398feb110a4e87d424ed26ed13f8ed344e70550882b3c2f4ed266961e6422834b0cb2145bbd571b))
(br 73
(k 7 11 0xab1017f9dee710d20eb94060a558c173813eb94050d41c1482b9cff270ef748bd1825eba5063a556304b17383e8e255906e927293c0458b444652b8a98220e0eb982abc748ad5c9293fc779da829d258ae62a314f525f017c8f51d28f24a8c89b1f5d32911d749ea80bfc50ae5830f)
(br 85
(br 87
(k 6 9 0x1de247394ce028122c83202689425ca4612252c04d1122b92850705099234e64547aa324dd1d68a9506e9)
(br 135
(k 7 11 0x4a51904193650bb62a91c947aa324a4ed92892bb501346b28724a95901a9868bbd019188aa2c568ad4c8995093673a189911d3b4bd3ca148b41c84688735c891d3442d0e03050a95299e22e2a23c4d2e50133d15998a90689762a8b41915106a991826e867b11a56c545493a56b3ce6e9)
(k 6 11 0xf916a56b3c17b0190a0a20acf26e125a0a522465a79a594390bbce71b19e1d28f1a21f301908ad1dc8374bfc74b3e668b)))
(br 87
(k 6 9 0x39ad45093c50a1a24639c3cb57a86d2d5a2b125249529a5841a0467a34bd8c91947525184734a61ee926e8792b0e9a4ca6c69188faaee913f374350705)
(k 7 11 0x33c46b0441a95dee91a280a0e3a582b50ef91896bfced2924cbbc3a9323fc60bbd6a41dcf2118267ac48ca1a47d4fa4a6e304cf80c14e71b085a9a362c48aba66614b3c8ef58877ca5d33313714b94b05de83202949299594b24a689d32977c8cb633d1514b3c91574ccca5a0a30499c55d2834585557a94ba50520a5ea9a7b252459df1524258a0af92861ea92ac479a9905266e945b3ce70f))))))
(br 93
(br 115
(br 141
(k 7 10 0x12f4fc07f519c67f0725e304a151bf452a1a4bc31c7c97cac90cfd430509fc1c8e9db3112176a3a82cad4208b9798d235689b25691a0e9962bfc26c60a64c62349b28515132c13988ea84a521a4a6328d14a9b26546ef)
(k 7 10 0x2027ea227cc7d070a318a9ea0e3e242a12b66225e2f67b1508b5ec851180838a2290a0c88a428b83bfc559059489fa4e1a0a1b19cc539173315a284f223aa1828a12b562937fcac2f60242652868404faa327a8ea84aba6c4b51d83a1a3e54180a65ff23))
(br 127
(br 145
(br 65
(k 6 9 0x264a12628689980a6ca096a4cbd4a5936549423d532d12622649b809a27ace4808588dc7f8bc1c476828488ea8499a98d155468d2499cf67ee9)
(k 7 14 0x28c10d476b6809c56a55a643e931568ad0a52a4992b682609a27da48518a52660a7d80813cf535a8ce28d11a0bed129280c24f61d2a6c245a8e915a3ec86828bd6d013f85f51a84689055a9413e8475053ea843e8a31a3051a2b11da36923044753284ac4868b18eb443ea120ae27c7532a10b1234dab53885a91b5316a46cfe029b))
(k 7 12 0xb19cc8ea2e930ed264b1398731ed471b0734689ea42749f53645498c75262c51e28cb123ae941ccc0f2939585095a9597c869d2834066628c49cac2f931405f222f3d3a4a110aad52cce82ab12d14d27d2ce621c9e9563be96731de55a8e3621d071d280a941014dc84e9af95648436a0ee941cb48e94a1630d4766283d2e66b51a28084b47da4a8423aa12fa4e5705))
(k 7 9 0x10507c9631741ccc769335aa0a26c82a648d91c3419e4fd474b7690d1467d08d51b4439ae6a4a850182a471b086ad46090d3f59f198b8848b588d4c7eca433e1288aae564bca31daa114b8b9da88ad445c569a2ed9ea42314a151aae36ef)))
(br 141
(br 81
(br 115
(k 6 9 0x9fbbcf68ac242631d5091d3b572ff0ed5c94a49450a644c9cd82fd14a265828ac14688609f4a134692928769a30538941474ed272429a276c157307)
(br 127
(k 7 12 0x22e4c9db4b0c53d476a3b311ea5f29c62bbe96b520e41d7280c143151a0b2a366280c2433e3a7d265424056b2320a76a3a2349962842c248b262ed5caac2358a7a91d236620cf8e8c12a652829f69208598c7483c157225b1141602bf)
(k 6 8 0x11b2347450949689723457e33d23085235a2bf80c145c868a34b519e2fa8696ed26e9690d91909948a14b5238e8a5a84ab23309435da18a68c8c9b9239c952b509962aae22ef)))
(br 89
(k 6 8 0x1314744c97b0123a50bbc9797e2fe022addf11212878b110eb983843a42ef55bb4428e647d7222c732829ea15a28683db4456ca797d04979ce020a168d244f8ed3f86f45ae413a6f22c73a0c060f05)
(k 7 10 0xb9152fd40426c6b42941438b94594180bfc1949b808f509b9fc05fe77c8c488a126d0a458d622c3be462e865278d685908809425ca14528ed344f673a44539728b8298c8aa0a2849b29d311114160323878a9a2b1722ae748dde4c4235a34908d9897c5055a314d135bbc0d723a7a862354199c044162a2f662a77f877c35011324151ad11da235fe4452177ab59e73)))
(br 89
(k 7 13 0x938e74161a5cc1c495da485f222d5629ce63b43f96297c144594e3fbe66e20a7ea4445a64a919eae9529d04d29d16134a748952ab1223f94e73948ed1a2609630586824562ed03d9fd3a2ac3f9ed2229d1639cb149c15730f10d2e4ef2029fa96e7518b90b9274fa2144be0a916896c21ab1414b61f34b2c47cafd0539c7c8689b4e8266026947556cf10d2e5225087b4e9fe1f23)
(k 7 11 0x18a5cc245ca029c88d475d3330b54191d50b3c8899e19effa591157bbc7c8912147c891264ca509251f3533bd363e5174190eb6434f922217b4d9e97f011fee999874a3474c7474c1446899284d18ebd44c8a5a98e946c059f0f))))))))
(br 103
(br 93
(br 85
(br 133
(k 6 9 0xa1254b11ce3d65a25646991058094377c6c418b14790d44d12256aca272d4ac4468a0a29488a0ad14abf412b23a7ba43c9d224b2d48d62143969cd234a943296ff2324d6971749e26ad)
(br 137
(k 6 10 0x475111fa99a36ff0a947c5c509a22864a214998d8f94255a3bdd22b44c91ad17e9145a9a2568f99288f14a54a2477ab6222a4ef7488d2943e51246ab5fa5b046dff2d465df21)
(k 7 9 0xfd4ac224a12560a2b498a55fb1b1463a506a187cc9482a0311939194348cc45258bbac528a33a54256856c8d1b4691114d98a031b096ccd238eba5522232d2631b7ebfc888a38b909958a1254265125691154d2a732034307fa652a4491947a8e36ef)))
(br 127
(br 130
(k 6 8 0x74a0f2327e2d67313142284f6285633508989a36345824b491abf3983a3441ca33064629280d4d358da6c29626fd)
(br 145
(k 7 11 0x4c4509134693542d2e671da4c4f54051a5088ec4d6aa31429c868a5c7f17e9bab88e9f4869ea80a6546c109b20e664c84b9071d688424d141a84ce26458a6b0951ba4284568e28d9892d80c6c4d965588a906350a6e3a2d4838590911780a134d3b4988d19cc751b07)
(br 95
(k 7 10 0x58953338eba47c93176a3b071139ac6c2a63a3d5494c51a8d876cc626fd0f93b54258871568769f2a1266b14d9152570746d1a26a88ab5fb5509b101a9aa4a38d8b52b43aa843a4eaa91828d0c14d906b1998a915a54bf6272d)
(k 7 10 0x11322e778ad47626a323a5492185c1c3bce651c6c859113b62647480c6c5195f52e261014cc2d070713b4fe2711222ad5a8a593390946c12661328385c1c484c63bd471b26a589338eba42966a4e4e98e90776c4d432d))))
(br 141
(br 115
(k 7 12 0x768710e5fa2c1251221d5aa510e3f4ef44881a1d5a990b131888aa4b1399054445a8b543ac60695212476063b5078288ec0ced2330545a8420aa1429090ae83bb55a3f4ef4ca6c508990a182ad4589194d54309a484756b314351923283bb47698256932fd38911414ed1dafd4a8284ad9ac0c60bf64a0cafd08d5688150c2456a1a9294223a98dd4e2909fddea3)
(br 95
(k 6 9 0x56952fd0b52848d2c60a45c7ed1c68c8e3b0712a25281416a612a56c450534a3a2a4429428b2529aa8d1a2544ac156303)
(k 7 11 0x76c1d01051bbc5295b1376883bb5431922276a0222276a1e323bd0111376c64de23298c1c3991e23c2cd169928e12ef17b01a5ad45a91a4d8d13b52a528ed508a32949b22651a3451ad4458ee47a86961d280a9411f4981842ace26a137c142ce02344b50ee42cb13f87518c40962774da849ca62416028d8382656a2550146892ac505509fc4254f46a1c9288d8ca8e0723)))
(br 134
(br 130
(k 4 6 0x22e68b0447913234759031951ad43463ab1)
(br 115
(k 6 9 0x971092364677a8c3bd665652a9910e5f9fa3b60e22283a552f4c84cc0c88c8d46a90a34bce24c925123aca662248ddaad092a6491a4aa381851c0dde4eca8c8e0eb1)
(k 7 11 0xeb40c8196311056cce0eed085bd4ef948b122644e169715220ea93a962bf88cb41df2f46860a363a2a4b50a35a9d6220e240a8ca91dead76c648e91a5884cac6064ce1642e5e1024c9da8e9035891b5110246c654615a54962bf1622c54624f093d532b50870d6a316283819312a30976a360f23)))
(br 148
(k 7 12 0x7ac2d132063a61640cf546c8c5495a18274a0d4a206ad206c1206fd46c648484255af989811ad151a5446aa4b11259191ead81afc3452575a1642dea1472311e5195b1981ad45a9822d4ed4a8c1688d174c14608a92f45a8b54cc94e2146a930442d33253e885a0ac144485bf52a4c4fd4250b1fa84858bbe164c498a54ef12a4993325819955ae7)
(br 71
(k 7 11 0x4048990321276c4df288889be62ebf058bd62e1335fc1ceb17e5a9631388889a5e172d10b4697a2d475216bd8885fc1c4256b1376c64939d6466062d4a12c626234b185c1480841a27258583b5fb135f9131132c4de2c5012ec2e5a0bd74cd4468a9378bd2a5271d1faed8c91740c43c4c44d0193c2e0b53)
(k 6 9 0x1011257ca02bf125848a112f2f28c50ba603231093f67a26aa33f6021625199451ad49a9f276a864ae723e899173458244dfa44c41a730b74c14829da40c89c158222705748ed415fb19)))))))
(br 89
(br 141
(br 85
(k 7 11 0x3b50b0520b2709126d192a5da41511808911da889ec274a4a65a31d7ec3c6884dd3574a0ad17e911296030b0853a63a88895768e921285c8511405322848ea14509294452a992224b63ae945bbc4284e9431d11d48d0ab19296a0fd9ac9492ca4589431d22680a1e0f27322e6f111294064b234c88ca6250a747ea2c3d9321ec7356a4428a0a3bd42850ae8eaa5daf7)
(br 95
(k 7 9 0x13f2513a4d93f091a284ac44e903424fd4890358ca42a5a2143257b9238180e7534eb45fb1d0ea58a06274b10b137a86121c56a27c3aa84b168c142a61a7e97a4bc7b2069f2c4822ab6b2074f2b8b53463b11)
(br 90
(k 7 9 0x9f4750527298bb41746f82871254a17688943c9f21e95889ec4f8951428720e9f76ab477907404efa5876a22ef3994b2330548e061da75222225a280a9552a314b49c88aa5ee223238187324250a228b77838af60299)
(k 7 12 0x91a230907ea663a88b448891643d4e464e98484fa15a225468a9458a74df0508528e12688a3928f734437c25d24d451c8c87a4622cdf1d4c8849bc2748537c7410b1d9290384c8d6210e539a23908b275d24d49bc2d0a6f8291541482a3ae90749fda2ad2654a52d371433da330f41410e1474b3dc4e330704295a4cc4e6a28e321333777c25daa1))))
(br 129
(br 134
(k 6 10 0x13a548a92d5471d051aa5ce2a49dab57e2b4a31ed6b1111d878d10a368c7449d134ae724ae7f1173a648791141ca373ac43d94705)
(k 7 11 0x39d053da17271a283c741c60e7ec640d138a327b8e8e726b199d8f72c617251257ca3221725465ce23e8cbf60b6112a077a166592b9c88ad53227424632bd2944e9ec929ce997e85889384afc24d22212689ed3ae71114cad55a3442d4f7192fc4c9622d54a496461a2e713538ad4f74b08cb45ce345115aced4729))
(br 133
(br 123
(k 6 9 0x275a30f08b4e93226e9929492a329d68a0c4c8751a2b14ea84a5a1a25325435324a55a4dd0d88ad474a222851153d325a8b12445894219d233526f1148e4aab)
(k 7 10 0x1ce994bd21232e90a14c95a2844ec15d34b10541ce941839d330d10d3a60a9d3d9372d47e9d3053f8e71a30512a17b014cad4e727111132d17e868bf468ba4ad079809a299398fd0e6e994892bd4ad07968bf494a4a4de125649923ab1295a2e94e8589f2ad44480a4afd08ea2325a19374ec52a23434582b25d92d0d3b33ba5570f))
(br 137
(k 7 13 0x3dd434bc1f2fda5a8c2b49916a7b939253a61e152f951856946bf13d23b254cad5ef290af9785abdc4a9fc2d532af3d8f751c343e4fd51854a3249bde563e4b120ae93f43e4fda5a8cb649cf705b93c147cb9c3a4fd2dc3c7b9072722be4a87be474c148ea6a76bdce27791d0b70f415fb4b3da74748244f65b7e8489325a85b0917ed2dda7b19deeab)
(k 7 11 0x829059390520a73abe1b0720a265f21f2ad1a292a64e9949294145460eed869251daad0f990a4a414ed86c1ce94e925444e955c3c2428ca765e2b5f23a52594a0a4750511956bb61a4950f4142560b0d83bdc41474c3c4c5da92c1d3625644536f79b9111eead1eee91eea3948af09b74c3c2a61e93c1c9d8abb9d36a3868163254c849562f5568a19cca974c3c889d2222b11112850b1d92bdd5723)))))
(br 117
(br 96
(br 134
(k 6 9 0x10f48c26ca391ac4206a3468992356a11b3158ca4539368c97e2656a51c931472346c7427c77a8cb15a89f2c49b5fc449b8a38b842c754e24e91a7ca728d6b05)
(br 141
(k 5 7 0x48d19111919118c891a6e1ef70a52f6462d4bf88c042329f28d6a22639ce66d4754f05)
(br 148
(k 6 9 0x5a88324c9b878a31361f4aeb4506a58cbdc92be429e3221ea774c145894a0e30f39d0510252c654e27a652fc46b445287146c654703)
(k 7 10 0x1eb2117e5ac944493d74c14468a782c64828e64641c6570537881c744656b055f89ac04f94150b7390145c73a330b13945dcef910b5288cc5d1b05b0a3c5794e4d4f94151626b0b286f94153615e53a0c85a0a9b4087cc4c475195aa2f050f7414a70b4790520245df245e0b4b0f91d28cc1503395190142c465465a92753c14e737))))
(br 90
(br 81
(k 7 13 0x20a4d489c160239d3748c4d5193bc9f4b13744e6a2063277a5e132f1099a909948f7297098ec9477891cb4e612d89cd519286ef4b919232808919ac8f2468786cfd53112227a9118093d247014349ba264de2f1982ce48289aa33059c92344455e32f7405531b091c74206332910335929254648ba3a8f1eb2910540c36724a458c362303)
(br 86
(k 5 6 0x1314249aa6444cab8c8399c612ed1038690318d1e1eca739885c4d5711)
(k 7 11 0x40c82a24434e2434fa50da29f09a9950211cfa1f50d38a5c1c64e2073b1574385a544350154855c9c2c557392a4a61ee84a0282aacc613758c2505404e62848ca1654909156389b66a81929574ad352c443667512574d1564d43cc64ef1c486ac5073f17e3990639cbf25cf644d0555896b45634388a3c2371d5089523aa19291b0e254a1648ddf11868bd4d45ea1b118091d0a62c50139cbdea99)))
(br 95
(br 86
(k 6 9 0x2ac55c44434ab8891340d117cc942f6460739ba34b19a9357c855cd623091358ca1a1ec91a7e220891e55713445f22753744612ed)
(br 116
(k 6 9 0x1a31d28449d2343da2b12524a441a66b18689f4744b5a2b12f622f717b0141468a0a247055097a4cc831363890d418831fc979bc8d6309)
(k 7 12 0x1daa123a769f2a907384a0a24b1d4042c66b094150b1b17a4344a90ad158843a9b0d1daab125344eda1a668f54c4440c889f211b3a9c47d8eaa4819f2a19288d26a39a069d84884cbc46622a911589a0a84a4aa17691920284a344e91b29474ed096bdd034ac45a2a3)))
(br 94
(k 7 10 0x20aa720a9b20b110819c49b73897cdd1b80a6489a0226c979187d4949b26e8dc048591a445234dc261e26ea1c3c4dd064f9271713a2be6f092268ba4e8da9e0ae907692384a5ce64244dc3c84b9e36ad)
(br 86
(k 7 11 0x28c519133452f2d022a579bc25461fc84a8d4221ad121a4be6f094bc8c2a709222d1398735388dc8d370f10d22ef925e8893746e6b0951b9c8b87b1ce167c87b2168b9ce6a0be3ca2ef526e89c26460f642899a6cf33143431a17133be22ab)
(br 116
(k 7 11 0x10911e51c743dd098e846c2446bd62e1a2831068f85aac5089b86a227acb442dea14d1b4d8f58b8ab3dc25ca386bd5a22ac11546a8e6e86a0c3a8da389069b84c8c44c734b9565393d21a48e12d10ab91a2ef541895ca4a1c4446e13234dc3c26e3620c739384192d4e62686d852b14e48d073d8b89b11e525372b4f61305)
(k 6 10 0x8ba1220aa745e1a425ea11b0d08d84cbda2a320a4154e42ce7415234d853c152a42c4e62651a2f051370950850a1af711e29ca142c25a31b04ccb4e74161a4b50f21ae72ada311)))))))
(br 85
(br 90
(k 7 10 0xa1a2c892544492b1312b0b1ee3de22204b11352c5ef1189854bfc85c0454a2ca58a4c4e4e2326722d52f78da3c88a3680858c2dea4451248c3d69b0b0f73bd63110ef908779ce2280c6d2a99119889117784c63a897f8972a5252020d2897fce626234ef1de1fe88bbd2a73162222897ba02405fea98da8c3fe626888587377c853208d7f9ef310c68c9df2176844e32f714639bbc84c2e22ad)
(br 88
(br 141
(k 6 10 0x9ea1a8528c5251d4694385ba40b71315aa3095989cd1a4d823c8d2663ae907346b4552ff136434955490d44c954c9274d499a470b92bdc2b42b61268a3d46ef)
(br 133
(k 6 9 0x32942f709d68943351ef2325a8f25a3dd3312d7ba661a2bda3111231ce1e227330ee898e621647257b9130a6ef4252ead15e14c4b9528f09d92c8dee4dd2b0f70ca7348d3b2524a106d18ed0e1ee9)
(k 7 10 0xa97ba2299099a1839d0dfe7783be4b117bab4849de0d139d0c2450650ce65499e1e44488c95eee91ea5095a549ee45d25345dea308f7b897254d18884e5f277a5c888ef92bdd5a16ca90d12da1e41509a5a5caf2962a6663bca992bddd22a4ef1de4cd0947ba4469dea11dead3454713)))
(k 7 10 0x1527bba43b48d879117bab4748ed7ba8c7c943769351225b7e854bb4274a976bf4509224e88523d53257b87bc9454c447c9da2153a1db4b68952fd51c4c27632275362b48e905489a29d7e85694680c5c4162680c2428d428b146749357eb451a3fc68bf5291a2534ff12afd99c447f9fa434e9888ff5088f0ea44d1afd68c75531b)))
(br 129
(br 81
(br 90
(k 7 12 0x4965288c648c84ea53198ba2c9491d4a4b2589019a852a75290712053b358ccec9a9058c9359289ac5d0513535c751e263351ea8d3bc49492dbe3a82c653a475091438ecc5fe4d47a91d38d0ca918292c66534b1394c6228e89c8e21c6971db682a4718ed2c8994e928e288b9d05a188ecc44f6128ea842057f252b66a09ed5e3ae706ba7c8dde14b2914305446331b)
(br 95
(k 7 9 0x810fa68c7492be4153254091b291fe4a48896c8c925549acfa2048d68cec47529444fa14281236124a5192528d68c6ca7919a1929446663e44e9ff1d11b29a589d1554e9fc4a502a91024d53b1912947519435828d9d89d262496869a9d494a6a810d198a529aa36368b)
(k 7 9 0xef23a80a1a8da344363a8888129468a36531910d45846ca5a30524a8c9174748b4793512a1f55a234ef68d2e521c51925288bbc98a4afd14f358db9c3451a43446bd4d14191b509290d638c949292586cec5089ac24a75689ebbc8d68c6dce3460ab1)))
(br 73
(k 7 9 0x107224ad0718ea223f4ad94c6429c8b446330512b44dfe2b61a21b1d44456ca63223c4a95b29738a52844a5a2868a52966d476321ce6d21b1d95a9e0ac111e3048f5087faf4f94a4889f33b1097c8ff0fe8f88cad5abf)
(br 95
(k 7 10 0x7113538c6c9991998a22236719aa3c274e726a9f4789f26a8d60ad47c88dcd483be5021fec146a842f62e7c94b8e88ca02bd47480a6a4c63a858d92b4ed4346c95a8699a3e2211d98a3288ccca79354452924b1dabc6dfa047d2e4af90a1346b31d4460ea9)
(k 7 10 0xe71299ec650510d7e841a0494a963214a8f1fa9ec6dce0db354348e94b1982a9c539314950173a0a0829c6364147920d1e9f1297e9823067a3f51123ac182a9e32bd29612e4d5435384bd0d2b113d93211a9526a77cf47f838c7636466534b21a50d1b8cc15823dce72169a919948a1344a91c63b4b11b8c8c11cf1195c151eb5))))
(br 81
(br 141
(br 95
(k 7 10 0x1d53513b0911a2fb452509b4d6a64d53f6f04d91b1d213357f8750d145a35fb4b1023fd11416863fd059a87b1d5fa1431d21268cd51a850a1849a24593e284ea3049a8faa14083fe668b45c50c251b15042bde221fb330e23a6223fd431d3a888a1af73fd01408f712268bf4a4a5222e62ff4051aa9)
(k 7 12 0x344425d268c148ea0a7b92d1374b48dfe11d7fc8ddea110a2b62a45d492661a11ad182b9c68a7a8e8459a3051014c90d4062e4eda3234687fa647b9237fc742363b055084c94e29d251949e2927526b2539bf5cec11354660a809fe29d013fdde1ed3546480bbe965b48cbb427a68d0e0ae726252e86ff0ed446de80a1252dfeef398b144438a3307058a6a35917119ba46f74044c501a590191bfd52b5))
(k 7 11 0xb12d60b3f2729685896b052fe7e7b09e2a51939e2e2750d1624456aff9f89696a5fcfdef3b10750846c1dd256846c15a2414f93f43ea3c3460a7c91d3e5057ecdc7cca42651a5092eff6083fc4e9d5fa5b2527f9ed7e4140d63da06730101ee328176c1c9e84f2028d3dbfd6b4b))
(k 7 12 0x3484ac3c3ec650540932414f73a51a3e49987368a355a43c972372320c3dcb643d1945ccd4a25c73c844651af708da2e030513582a1e1ce4622d094b93343d06e95e8f725c304e941d5e4b5ee28692bde1e830d1829ce3a525879cc92a0e1d254b441fd43258dc8c8384f2bd421ea749cd1b87ccd630b)))))))
(br 115
(br 96
(br 93
(br 92
(k 6 10 0x25a569fe819fb290bf81c743f5014653d4ae2e7dc147da0e10e8bcb6162b53d4d63208736cd60242e3a28ca79064acec4ac5c45e5a8ca1dfa13d4acfe37c5c7ea9c7ebee0aa5)
(br 127
(k 7 12 0x58c2c8d3f40fb7cc5505469357e88d1d451a663aa11414a5fa3ec9497aef8a92b88ab4445261331d508fd4754ec515a0fd56ca51146822a88a2ca743ab4955287da55625ecc44b53212b2d5291f45535415114697b01)
(k 7 10 0x1053f47c9fa88b145197e3f50342ccb251265394652c641468d38885a65193e8bf1fa81a658a4f53110b48d331f2b298ac52a12ab12624c52a21761465de8d21623438a4df65756ca425a90bed624c8bf4149191d3f50537a654211643ab4a1206955288c9debd1324a90efd233051df03539192fc4aa33050c68cbec4c49e8f91749492c7cfe45d7efd11a4cbbd471b)))
(br 89
(k 6 9 0xa728cbd0ef819fa85a6481903759052f4aca964060a992c6167320615a972457a29c42e0725588fd1de8588fd25fa95216d14cca48e841d6a68c2c41e169594e68a4e0ab9)
(br 81
(br 141
(k 7 11 0x11d0fefb3fc68a7a4688d4ca3b05068c751b0311a5691d08b3594ead2360682cd47d8a52360682c644554a58932234b194899099aa9f5111312b6662b693157f846d249929e06ef1423a8ba448fb494994f8750994a9725d132890d64d51d38a7c9e12a4d5428d24a993987d9164c9ac529325711232a9e06fd)
(br 117
(k 6 10 0x1133ec8cc149a9f282a3a22ef94150146d2c3e880c8d1747c415074051b4b969cc568b120aa526471a18ad9a840a963220e3ee268ba3d2920282cdd1b390ad9a8a58c88f1a28cca48ccdd1b03)
(br 125
(k 6 10 0x92bbc8d3f44553f3f8a57784094b177e849c5d1546d848283aa2eef5296449a5282917126346728bca494a631546929778a0838a4e53177ed2c4a477c555ab1)
(k 7 10 0x7793b7fa5c7fc84889f22d48b8288b7f9df3923277c54468af23df27793b7f8631f2235fe8b3be2b3320a7f96214245d5af911f011325a89e45bfd1a77d2c7f9254648f22698bfd163f5192322d5729f13546afc2353589bfe762b43e93f1d20a2b4d19487d26a8b8a889b463a8d049c962e0fb258ebf43fd298abbe9703))))
(br 117
(br 79
(k 5 9 0x10720e8584f4e76f13e2e42e4e8f086414c6474fb27a8cc14e71b1215294341c8bcf60ab9)
(k 7 12 0x3e48ea845a9f64195ab11f282a1624c8ca6a859062351942d27331f626b13809434660a85d74c22531308d47895346525ca4e9648c5ca531308f8392f999292048f89a2c23d4a8307d408b147972939cabc202bd9a9052724acf713172478a52f44ba1a0c17b17a9a868d9ccfe1f68127f051f68184782a963222e8ebe48ea658aa7))
(br 125
(k 7 12 0x29d0b2164e4ff23e274b1051cd3e2f54f1b12f5e91941c90c6d3e5f8264e70757ccc41d1b359332357e1fabd2954f03095589721df031124a67a8ccfd4e2f48aa2e8394e41616121416176393a666f24ab157a0c48519297055782c4e727162338b70320a2fcb12362e52ea6af4791715e7ec157226715415fe40c56ac4629fa8c8b156a9c44d1599a4e2348ab143465a569c50ba5abe5293)
(k 7 11 0x45d052024044792ad102ecb52ab982abc8d9fe46dde10189a0a710812951f1915a44bf57a10715b1b35d2c9b8629ae373d11e8dc153e2842df1b3588f99a7d7e1ff2b25244c2565282cadfe7b058c3cb68f0c6494ea2e62e82a7c2d8b94a65645afd2703))))))
(br 93
(br 76
(br 134
(k 7 14 0x71415111de163253bd6653881a466b62877ac4358f311568b10da2fa7f11166919d683c852a808318792f8fd308ba9510a4a8bac510b3bd6654646ad08358a42808b377994835905f0be92d1c77cfe227d23692a7a48cef3f6523ed2397c24414a3a8891cbe223ad0748e431d)
(br 127
(k 7 11 0x96c6cfd1052c65a90c1c4fe424860a7e883a0a4f2569787d839e481a46a38ea8496955524712c65225696aab2f88ab494a3a2ab2b8885b65683c7642c512b83a463f4282a17e89569c142560e44c2636544ef20ec523683a863a1a6629df1b24648d36255a662c1e433d12148e5e16796a7b2383896cce2301)
(br 141
(k 6 10 0xa1c1c1faa548df72f050c154a2820ba52a54a1a4c160f1f20e27b092da62c85f62429509b90a860a3b64b3f23a88909445219f850c75114854aef)
(k 7 11 0x1211fac50bd97847d05a09f622505fb011099791f7ecf43e9422827d2564daf485bb5d67cc94424fd9e8fd4458a45d0b0b1aa8b19ec2511568fd40c758f70944419606b31fa7ca224451d8183da46ad849c488a4675c2e4b291f63ecbe4948924a95579173ed2b42ddeab))))
(br 86
(br 88
(k 7 12 0x12522ef924b030ef8a86d92bec4f65e4f47ca4755a18651e64b0904b18d2a5288d3bd461fd362067dcd48fc2d0f1b12584a16236bf7d884a5ddeab034e6277bb44fce246ddefb8aa2246c43cbc43c1e12ff20e0feeb28683a5e12b912e4a5174990b4389722f072ae8d8d342e0e7f21d2a5457d1f684d550a212971de9b3c8a8cc483c251b0d)
(br 85
(k 6 9 0x10a3aca530d04438be109a19faed5f91546dff3114624aed24af95fa842f8a3216797792b0be92ccd7f11)
(br 94
(k 5 5 0x1843ee5e7108b978979c50f1b0711fa38a1e62ff)
(br 82
(k 5 7 0x40cfd3bc3f8de77c5c88a1c22b4120f319d91143bfc9aa0e41e5e5190e0a243cc5fab9)
(k 7 10 0x25697bfc4cd2b88be44bd0e8b886a165121d175c828d0799a5f157fbb43e8c224b0922e4adfe25df6ed3892b40c7795c2fe56ff88ca42fd423ecfd98898945da8895120f3113f4bd0e5462f118683890f3105198bb450a62f91034cd0f117f83d98488843a9e625107fa5c7b3e9554361223e3fcb22d49ea321a4bdfe970ae7b989c6528d)))))
(br 81
(br 88
(k 6 9 0x83c251a46d2576a847fa0a1fcef84a5a76ae48f9fe9d8831c55213b83a467f47c48d3b83bfea24bd0346ddf0d)
(br 82
(k 6 9 0x77c643e93d8bc0477aac40cfb448897792b1b090a22ef4483be42fb242ed4a8fb20a9d9f602ff2067f9178088fa2f0116a41e2e7dc84fe10b2f47e323ed1b779013b48dbeca8a3280c5dfab9)
(k 7 10 0xff2549287d8b921475fea10eb4cdf64951d818eb8b8485f7052969f9d699bb60eb90951fabf3be2e7f889254205527eafcff11144bbe36ab0fa1f6322243e94f1988844bec32a9e621f444cd47d94ef98088895d4a9292228ebfce331139409314a51d389513be230d09ca24719a9074ce23015a91f24675c648baac97a728fa464c63aff0a494f054751220b0911d41e62ed3dc6d428d)))
(br 126
(k 7 11 0x9520a4a966b92023ee625c9074bd0e3e4ed4aaa484a2e1d5177687fbb4755f859a0eb93fe0aa11f210f314490b254989317fafd428d1123e55212b40a5d315c8f94143b66219df2bf50aac548852048d2254e14e54902c5404539527120246e628943a0abd0838b89e99c5380a3226240a26363bd562628928498a3e88a55fe4bc76a2e9523645e5a8ca1c4f67210b3950c1572a5)
(br 131
(br 56
(k 6 8 0x76aa48e9da50bfc76ae41fe9b5a8bf50a34988ff2e65a4fcff2e5da4bca8bed112164ad23a8bb61ab11212c469bfd36bd)
(k 7 9 0x82ae45ca5c9511d8290b768ed46a84449055092a48c8d42c414fa2856ad37f8d310e8e840b4e0ab5232ed5ca942c5522254a41525508ed4a845e2276aa44b91741526424ed4152ab1868bf2543ea1c48d3380a941a73d216ed4aac4698e64fd0631a85fe10e8e91d4f60aa5117415a686ac57285))
(k 7 9 0xa92848e9da4c454cf5fe3fd055faac20a532627310f0353af441482c3455bb52a3b46d0e6ab50ac4539de14e77c85124f4b12070550882cf51d5ca942fd562349521cbf54882c647fc054a1da9508d98c35622ac46a9c40d4e55ad47f90155a94f711))))))
(br 94
(br 86
(br 88
(k 5 8 0x1d642525819fc7fa5c8d9d644d2eab2521db0b55acc212839fd363fc8490b1b4f897c252ed3)
(br 72
(k 6 9 0x34c89a16b346c45936ff17e2a50b89a064d92f44da68f21225f092bda6b910f45d4346c99966759a725a591b3ad7e3ac972131b1a675c9626ab)
(k 7 12 0x13659ca44d91234c8b3d9d71b22a4d9a6ff1d6b913645a525cd440f2d347842cf2ab2e52e2ac55afd0a2ac7da1681cdc5fa071b45903425071a64596622c97559e4759a659cbc45afcc341089a9e363fc9f22638afe661ed1b1123ca3cff1febf8185393f1b13e4bae5d607181a1d3611b3acf34321e27cbf7587ea36790bf7e98517331d64b88945c4d5621e89aad660fd496967912f2f09759c4da731)))
(br 126
(k 7 11 0x2241133181a9c9893162876cc512ab08dcc5255593ed309192894cc572b315639832cc492a6e0640494c0d6620f2525b1b45da62070f0ab69c5c34e62838d35c93144c6eb287035abda643c4bae444972d359cbc29d023ed0334ca72a2914490334c76acce22cc6992b15efb55a046992b46556256ed59a4573050b9989662bc13e5493b0799a2c8d9cdf626e99883ccd528b2628ca0292a6c4eace06bf)
(br 131
(br 89
(k 5 6 0x9092319136174349bda7010ed8c8ed4764a7109740e3213a7b12eeb69852cf6af25e16b9)
(k 7 11 0x266af0ff2fc47abe662748f1335493d5053abf81a2c9289f8d9031ec92a0d3a1214153e7112d4949d5792e4f9ed72eb10b4788b202994e88b7f8428f74142572106494f69d14b3d96195a168f0973dae55ed31392689d1a6ff41869c848724681afcb19284397e8523c69a4291a4a9d12369bfe022fd0507fb4d6b2117e46cd382c6448ced8d9ff3110e40d7e58c94e29b))
(br 141
(k 7 12 0x8b0759a7253e91223298a2c82b4ce29f2628182e60a5320a879cdd6a708cc849a9f67fcc51228290bec90bfd8a465052667da94879de39a9d72ab11f3fcef3587d314989c50e42471207255fa6c8494141497a2682c654a12238a7c38a9c4dd2581a6c62aac3150238a4ad38a8d326c42bb469bfc9288926a54936539c516fb0b54953618b370ff539c5170398a3c698e2629123154e242c524675c953699)
(k 7 9 0x34c80acc7c881b153a12339b4d5e0e24ad8aeb5390b1f2d312343bac2050e58c0d3607348a027d2c2808ed8591d819c5663ec4d57e22d4e4dc0ca3a162bcab899412b29f26e0669c54938ab8988b26e0669be51f25)))))
(br 95
(br 85
(k 7 12 0xed3ecf905cbb63246612eb07cc9dd6099bb55aeb1339aa8df7250425127c952a349c44cce264253311a54d1c2a4ad21c9dd71113f4cc4d4e7277dbf43fc42bec4488598bf6663fd153ac8b8988a8a3c24a3bedd68509f54edefd398fb4144455a4754268a349f93144512fd1357daa5471b)
(br 73
(k 7 10 0x2b55e4543fd07769f246d2d47131fa2c49d2b4fd3f9074591522a25f177cab49fbf48ba0b07578751f3174a48ba66731059f892bb50583a151551bec2cdfa1f28b568b11fd1516256894a2f254ebe51e5048b91754e4af915b110d15cc760e4748d22efd26689a2c8a9f283bed4703)
(br 88
(k 6 11 0x8d838c1e069b2121ce0a4150a34447c362220a88a3c88a0a711da4453b6897286a0c8891138a6e0e56bac2b60621b072b5d6b3)
(br 70
(br 81
(k 7 9 0x22ca59ec949330f73f979190e32d20b15839174a5fafb1425687e9ac83a2c7ebeca22766b1fa2d6229b26afb44c0c8c95a1c4ad989a215c8492d4245d3b26268c743ac4450c151204f38cfc8b3dc6c3ed051f668c0482a53099790523a96a62ed839294163615281c4c40d6a689c622eb)
(k 6 9 0x829ce3641c4d6631b45bec41c839fa674d88accc7cbf435a2b1b11d446624767699c1d1703252286128284ec650d0e31d1425ac160e07340d36b52a62210e5318d5aeb))
(k 7 12 0x152444549d5fa41d1582c6c08cc1ddb334585c8c73f20b1b1fa6b24a0c70776ccd46fb05aa3c3f4fa26a7123a7ca6afd4e8715aa8c45a22ad35892c751199c0c7c8871f33b9291d147058d854c347d96b0527e475418f88cd0666ed83876a1a233413eaa48d9434cd1e86ad450d3347ab622eb)))))
(br 98
(br 85
(k 7 9 0xfb50c8ba1e4e626f923a2828ebad321a71715b137cc948689f9df357d91510a4cc75ff1b07322e3646d2a12b4bbfcf99084bbbc6992eff26615f394695af989c441a62e52e814c652505318e845c6c4da562245df2fd)
(br 76
(k 6 9 0x47496a3b1107fc4e22ad0ad3e5f6404fd47490c44f969a7c40e228e8eb1d6955487c9e48756a6c1fad33ed2e2268ec0c2227d476564db4df20899f5f32543481c75d6a7)
(k 7 11 0x83a229b22a94a3a40c7c897256f9899013e50ed388a9c44da62560eaf1f23ac75c4d034593623697ca425c4ba2e271169ab441cfd54823da623c9581c44409f2fd538f92264a617111d6474ea47475a3e2f071f645cfb42cd63e52afd5787cc5c1fe97469f3290d1949f244e225d1f28756a4c45d263e488a56062373520ef97d8475ff1b3f43d91e90c45a69f)))
(br 92
(br 81
(br 82
(k 7 10 0x11b0eb69c1c77bec34d1b558d38391b1fcef81c747593510e9d9ded181897d7499875a3cd5f71913d429de4f52d54899ced174b60e1feab45c3ea5b3b9cc0444cfb9c89cd0e3645cfb3b442b463223f4123f2123e83a72b514b83a731722683a36d169c144ee2e81a364051b465f6fd)
(br 88
(k 6 9 0x424fb40c4e61a0e297c34a1c255a970ed8489cc4e0a81acc4b64281a1a272899953d8289ecbc388f2ad84bac424ed7592d7d92d3b476c16861a2564938bbada707)
(br 85
(k 6 9 0x3fc23a82ce5124e52f13042ce5251da82bf67efb1fe1d4859f83be3a4c5da7544c6c3ee5246e0a2731723254c6ddaeb)
(k 7 10 0x4ec758d8a59d41de51a09f44968298ad6071d119232fd243077d88cc1d17758b53448ca6a758dc1484844c5d237d884c8d1f25a92a7317758a5952758dbb44250745e963bc7b0ed7fd2e260eb1d414948a98ea4a45dfa83d2e0612981cfc465177693f82a249722e464a1c860b077d89cc4c2329ec16731722e4860b072527691982cbdd693))))
(br 85
(k 7 10 0x21a9a90b76bac868eb227277689399c93bad6a3ac8ea955214aef3fc52c15a62c484bfd0520b0d1a634dfe77c750b1b0d321297212eb58846d433da447912249d0b3cbac9776ab41a6879aa3a42c99c6c7da5c8c90f46d4e27a858bb4d4a15e4bc2c548e71b7691b085539db2b12e57bee0afd)
(br 89
(k 6 8 0x529272b12d7695e295a70b0a0c25622c5da1bcb5272ed82bac24d5e81905699ec42c53cad2643c43e0a43c2dda14f0334d4afd)
(br 105
(k 6 10 0x2572f7ea0f1d2561d645e96504d195abe0f0509e90268a160a5684e45da09a3058382862e82a9dfaa521a425052be0e20e84a5d5ab1)
(k 7 10 0x3f838ac55f0714a465072960afd089c16362b4af588730e7051db25105388829c4e63b4a1c14f7072b53eeb1fa0b18b8a5cb42ece60aaf8387f1057ea0e970929455a2549fc15fa2c425b0ba5c160eaf7d8ad23a45d4a82bf47dc1e064a48ca16ed092a5f1776962ad10b5892f42d177691982c1dd693)))))
(br 104
(br 89
(k 7 10 0xd34ec044e9598690d0be9d8ec0c939a680cbc82858c25d69190589a06a308ac9539768b11632981ab485a062b4b112782a0699948ad21656a7c4150a51ac440d523ae4e3ad032be16998682d53f0b1d69594385c3d57110358bad3929194854a58913495da1d4549a685a663a34c9cc2c3b505499324bd2b58db43ae7e9da0c2769f265d669c961b07)
(br 81
(k 7 11 0x84a0f1d11746d1f75c4441e37052027d8d38291d445deab25e8da0240c4ba07099490d10d3be73030e3078e91b41e0a26ceb2ac83a2e228d097bed034b92d4350583838a353d43486c45d6b120e1df038e85d26a9d9564d62f3980881c6e0a09b349132d4748d9f622a5)
(k 7 11 0x2354e4fbac81a6c21d364153ed3043ce695a191b69857d1d4389aac3d91669c1c1fe82c6d5626a8694349c7382c6df616252a6e0641c40c94808b19c8b1a092f25ab1a1c45d604f46c4425f1146cc488bad0720e88a0aa569a3c25513558eb25c9789784ca44d9a61ff1355c451aad)))
(br 131
(k 6 7 0x255014cd042655a0e2b186c4450851c351a1fea14cc744692d4c82fa0458a567a09b7fcb6021c5110889f51d46ce61b05)
(br 86
(k 5 7 0x98ca4992624c61a49d2f84bb4538af898ff5193e167134c884c4d5711)
(k 7 11 0x9ca061aeb2949a9fe27cab285da52cc52520a909052133d4a909242ed1371d5090520ab3979011431d92a640f73d23b317f93d82898a24b18688fc853143486c1486aa63609975c25019288bbb49ea6286bfc204b11da7f9c61b050894693244d1782c0672a307fa8d1a28d569289b1d698a3c9f8eb22672a38689b133131d7050fa23eeb54a8e0311))))))))))
(br 94
(br 127
(br 105
(br 86
(k 7 11 0x4a497c549493d84a44524b98a90784ac44be6e27c9b25e9325e8b38897c55da44c8b3b5fa08b97cde133120e4dc499c66226683a2d7e4253322e5e2672d5740e33945d5627111561fc734f8839f5361770749867263570a5aaa632f14ba98939789385c1d1611676a127dcbc45c1d2f21)
(br 131
(k 7 11 0x10948490be448d365d8fb2f8b2ccd5322a88cbc97c4d1622cfb2ec91a6df331096c4438cc552c513d13d44cbf9991621d134ccb552132bb11a4e53da9a6d6b012164b5214c5f648498a429d22a8eaa516b9)
(k 7 10 0x4245d93ec50fba48b98484dc3e62112ab10e82a6c82a7e02112c508943936112874153f014c8c52e47121291213311394b5122ac9f8aa630147c6c4fa269785aafc45c4d1e47c0e29f5fcc49695713628970b547aac4685346d3f051334f96abf80c4488a362ae2613f1f44c4fa13316284751345cc498a944c48989aad72fd)))
(br 85
(br 116
(k 7 10 0x23b3314e29d019991d52c6c43e862029ba966625e12106a522290a256b0b17623516202909a488c749a91a31cbb22e3b314488796cbb23a52e168b52885a3a892b485a3c50e3aa707547ad52f13136234c22362e404832256a28680a24bb0ce42e8680a5e1323)
(br 86
(k 6 11 0x58a4277c2c9091a58858c3ca6d0e6277c6c5f87358839ac462c8636fb22e4c443ce6b1a18ef8dc8c2221faf998a2498a3443a458e3eced52d2e08d9fc4446c6d764c42f8a70b2351713)
(k 7 10 0x89cc442d1654ae498b1485943a6c0444cef98853cc52162885c2491c75055c8bf4f46513e85d548d416028507c91a8f8991346d0b2368588d89a3e022eca917e89a158b112361f229c8b8ea3e260bf98c6c7b9164752e98c4d722232b2373108998c4d8afd)))
(br 93
(br 125
(k 6 9 0x4c44dc844858a3152327f13809824a53142462c855b2f131448a9a6c97bbe024844853145cd484bbd5a29c9b62c6c4855a6289b2a66307)
(k 7 9 0x56a030b15a76c4c424c14c55a3044da12e913176a12ad4bc8c9088f9889b11b43a268f10748d0e99808832428d858cc6266f0a920e9b998a925e272d10620d3242d2e1c485c05372374ad4a88c14d491a6c46d4e8d8084cc8c349633514efd0838190991a6dd305))
(br 77
(k 7 10 0xe91ee74a1e8d0ad3a50791a5c96a72264c1909094852924294c3c80c8dd2b506096a8708f889fabf9884de227eafd8a21cb12355a4c438afc20ca794c3d2311f4189ec6d1f53c15d303056a03214158208b99c544b88363c860e304989c458bbc828b139a9c48d0e9097e82c0636fb)
(br 73
(k 6 9 0x1faa1cc44466294ba47ea232b1724a52b74c147e92b56887cc5d2bf21f0b12e2864c54e7321e2fe868b2422fcb1a1a5d5a12f012b58222e0efb)
(k 7 11 0x262c71117493d0c643cc4e9878b911b4fba60a4c44fc449984fcc572fd1f28886b1117ea873398ab4274a927e62e95f898a42122f942444cae4cc7cc3cc731a1ab443d134144495b15a18ad85b044858e14954a171599c1c98a862b5014689aa7c9aa2aa7318236631525a8aa630154c6df68b))))))
(br 133
(br 85
(br 116
(k 7 11 0x267014487ba668b5292e8f23a919238d919167257b83c830a15372575a7c23cb526f094b89b1ddd62054a26e8b2d5172029bc2512af1434b91250dd625292ae492c7495c252647509888a0a4280d2c41a028524280c5c8890680ad54a2d495c25010a9215372591c3c91966085309029b7591b3ae2e4048dc456a46c4b9e48f4ac25d1e225773516675c9612ef)
(br 86
(k 7 10 0x25cd3446263b562232ed2268b7ba3c1e64a2327da2479909214443ad2353523257b82a29176c95630f121a1a322c43b5a67992a7c50d253c88a9e448dee505d7251ef1b48925213138887b07984d24849b562ef)
(k 7 10 0x1251193bae42950e8293f0123292a0258859c95eeef0f78c8ef62a02089a25ef191ee77b15013dc4421e814458a09189abd0f2a2855c91380bf47b9de41602204948ed42502b912d89c05fa212c5406223dc84973153e64a8f)))
(br 79
(br 105
(k 7 11 0xfb25e908f20f2f94792f4858a2424b50e588f3610b37689d23df34f38c941c47711e891fa8d91f4f4393b82c043ca5e8287d1c62244438c551f1914192a324652590892d04a0955494eb88cbd213c8790ed92c6c7db1d62ad)
(br 65
(k 5 8 0x71404c507960c648cba4415fa4060e24709295d29d10520a74c66068f07123e0e7e883c15d2b9)
(k 7 10 0x16707183190934de82e90fa5c8c13b55a224b949bec3147dab5160c18cbdc60a0305246e94d860a0f190f2829eefb49a34628fa1f5095688931484912e94e94341c80a4d8e127070e6465214592146526ad0791f61245ba572971238e88f3e860966718c87589959921415371b23e02464eb05296c52c8e369b0a58d8714eacdd2b5)))
(br 73
(br 105
(k 6 9 0xaf24a8ca031120afd0fb5c962ad20a8f0b93f89d2e4c718e5cc141c572b157880c151f070e27d8c78392956a322568f0f941cfac792875ab492a56fd0be43c1d732f)
(br 125
(k 6 9 0x3dc2c5de2c51ebb12725a92d2e2e495074e87d494c52b6520f78cb04fd49490c1ea610944bf450d2f4bab4a5c1d72af)
(k 7 10 0xc720e56ae4305ee2bdd20e97791ebb20e8b8c1909d2af4182e5ee74abc404fa848b976cbc979d2ef4bc646089d23cc78089744ca588babd062152f075c85ca527f12f2f23c3ea124a48fa589ca4f17418891f4b94babdd3052324bc9b7489288374abc405fa2129b74a7441441ba55e8fa98569df4907d29656e91ee305d319162748f325948ad24a80bf459909257414bba572465014958f0f)))
(br 67
(br 89
(k 6 9 0x112c1212e914f389129913276a123cab4212ad212e94b869c9484ba5326507d4c8c18c88990977a3297568a574ca443d32529a6222713049cba43bdd280a64a55ac6c699073a52eb9)
(k 7 11 0x4bc11f012c41da8f8ca95a6c711a1830f14a758a560bbd6a10963c7c7491b31e025564b0f2222d64a25d2974852ad636ef9183dbbd011d28ca028d11f3be364951eb58183d8cf031253a65225cc140884ba53b0f1332530f74bbd069b12e69880c8cd3a78992468d14a4c936b510244d8e9705299d0740a0e3e0fa528fb56ca44bb1e5e41441d52831dad328ea7a5efb2d51ebb))
(br 61
(br 87
(k 7 12 0x1f652cfb8990544c8c95b2931e468d1de9493a5c88d316261de9b39a5c225d6274749cd363a474a7566b50fb1d2ef10f748e92ee3226e4a20f4b7dd4d0241d1e3f41c64b073a53a20afd3a47dc1d7283119404a3c4e227e89d245212c64a2e4c724b39243418384eacc83a322449992b1e5ed3)
(br 77
(k 6 8 0x2d43ddf64052e8f246418eb40d6a2d4b14145aba52f1f11a418b13a52eef24a46e0a46448d6b257b83296b25588832129713b8890152ad5d30f)
(k 7 10 0x3dc39c3c23292cbd1ed30ad20a51e268f1722e55b1f045a3c3b692c756856c24fb5ccbda69716a3a4448e94051eb54c92308f8992d77a5c47b4d5a1df1b25e779d280a04c752aec0f2736985ac6c69ae54a1a6ad21ee916a4950169c6d3211b8fa5f05109748f30f125389d280ad41c4b99287f80b4d3ab3)))
(k 7 11 0x1d29b16620e74a3d76830f712952ba5370f1765983ebdd3614a8f136c18c860c860211ebb18275a8e88888bbd0120d4a9b2027791641841a643fa966eb374ad45295a1cd5e11e41a64a55d90f41cf74dbec5292f569761224e9331f4bd661332f578959772f1f25684beaaf957c4d1ed3))))))
(br 139
(br 85
(br 71
(k 5 8 0x2a6671b0fd418bb49bec1fa88a24809629bcfc9cbe55e40531222893e57713)
(k 7 12 0x8ca248997f011f2c514e4f5de3bcfb628fb415721de3b8ca871de6b4145058a46afe031b172226f962888c65014490533bf4578c7918a93f41cd12ef8d86522489c1429bbdd6e90939cdf687869bbceb09f369d62ee86fb28234e7efd0bb4ce867e87962be4a60defb246698e92c5270f338eb1d644bbc22c87a0a6258a42fb1de5fa22a0bf636ad))
(br 73
(br 105
(k 6 10 0x26452bf477972ad0898885ca95fa484b15699c7787d9289597f25465313895a3eca8bf5732f0714e88ca4a80d2d8e2fd2b3ac90a62a0bed7307)
(k 7 13 0x8ca030508f899d227cbb41a1e3a42451152983198283891e5ca7cb108b5cab57f03262929d213ae913d4d5d2b982bac30632194c51c47d928a6a4a71316420e3251831924b0127e5352581cc4389825893d4d5250e331818ad2c576464c10d65fc04b11c55f6147901262713153a1c4993f429e322c4e2c10489b477a94c12e8efa78f9304e6ad948224e6459d62fd2157ab48c94afd12157c1d72fb))
(br 93
(k 7 10 0x82a032f3f48cb046088d5693d20638c95332931c448d33ed5a3ed4f1b16a304f92627ca24449f2a90a260ab43bd5ab17d853c060a8f24a2a4a5339053ecd39784cb1460c644bdf6ad948fb2958e2d50514f8188939bec4053252b4e361531315253c0c44e021531981ad4809038cc142b4da26b011f33144bed1e87)
(br 105
(k 6 9 0x1070fd5ca9483ab452e0e41c87428419170754863c1d5abf15a295fa3ac4e9ae0eaf1f60639b55a7ebeca618e891f67118ead97890a027d2248090148475d864a989c44291a3f93d4c52539ab6369f)
(k 7 11 0x14f43c1fc87548998fe6f56afc9e88f748712368391ee95a91b2229aa3c83ccd7e4660a9f14312c449f260d4ce631e2611e8390108daca6b318da7e062bc31d03479821adfa15e81a74b922ac783a7c45454be51e4658214b19225faa741bec414a61de738d91b0e6c10838793d82ba4de18b0709bc150741ba55e1070720ae90fb39c6c82ae53eeb)))))
(br 85
(br 136
(br 137
(k 7 10 0x2244bb14628a78cbbc75912bf0a94492e29cb54251a2255e4b50977ba429e0211b3f212ef74853a058a29c2bd6a45cd453a1498c25127b1093d909469f22f83da447ba2d7e4950977ab44168e17669d1c5dd4e622d443d1c5dd4e7e4ddf28f)
(k 7 11 0x6292398be498a32fd3a44d9a648e0a4cd235f88d2a52374c045f853a1eb12fd5a48c87a4698c25d243c91ba64a1370f12743cf705091ccd0abf23623491a6e1ee980bac2b5d6918ad8d96221e9fc8c4d6131b74bbc2fe6692859ba459c64294919687ea2e9b018d9194044282b2ae9863a8510a409ed361ecad48c9646f7))
(br 130
(k 6 9 0xc69134c48c6469ae4459a701112464d35c88b116fb80a143ee7e2267da05123ec2127b899f6915cbf42fc9fa1a462bc8c8b15a93584cfe2646c58ab72b0fd438fd37cec84c8e1ee9)
(br 124
(k 6 9 0x878879ec8f011f3337a2662c589bf44dc48c95f61269192748e4afb84890921a995d5f48c7bbf61e18b250ae47890c3e76afa474310f54d1254d2548bf626ad)
(k 7 11 0x11e227194848cbdc43d4e23e2677c251218cef2a5731b08da4632121398f3150f248c6442915489d61847924e9fa1e913dc9477931484b14291221f3549cef465231b7d845c4ca0a470f2264661e21489245df1b84ab4262fb1337dbde321ec525197bd4c0e67956d061e4c422448ab5df4b1418cbde362b42455a44d4c9289fc6676122b92266a7b08da2cbba9cc626fd))))
(br 145
(br 79
(k 6 10 0x9b0a1a6d8256bec808b3839d29d14341df6c70e9599093a5d6b92027da6a2fe86778a39dc38afcad398bf202b53b4304718c871748fb80c15361fc4957e2756af75992541477a4b0317e82c05a71b)
(br 61
(k 7 13 0x4caec3e9069718a3ee3292abc75901496067da6c578d340ce94d849ce269c1ce959a7487a06849821db191033dd3725888bb1a681a6c77a5c495da779ee819f6735684dc950574ca4295761d28c9dea52023890169880b4cf777a6484919495da9d599253ec7f2b67bc3c425255996abf3bd371b076a756624f072755e3b52eb924a8f9de17f01838f77d8389069925d76c7)
(br 67
(k 7 12 0x2d49d2a5d246d5aeb2228388dc1d7ed31ee9d94b4ee525c85a9a6a510169a6636b324a1d729888f9495111d27cca49d31cce22284a0a80bac9bc0eae2060e4641a699a091b012825abbc77bb43de3280c16369b092c0c75c04fb3385a92f019790540c7495a67948994bcfb638fb40636bb)
(k 7 11 0x10715eeb15a838404d7074bb4c18274ca4b94b9294c8e90819c63269c1d3a1053fa74998dacc609d225c929d2999498e8daec7b96240cf70f992ca55a49480c15823ad0f7484c5334e50338a760e3bc8c8717494f80c16369b))))
(br 79
(br 125
(k 7 12 0x90c05193f48c9275cc1c1ccb9908f7073479729334e332f0c61c6063ace61c501698f7044a1515318e62e607471832f45c6c4de2a908ad4858218e34d1e84d1e4a12623da7099792531e0ef905688f69c962a1c45862b25266fd0d39fa632f8c899a2c9d24ac71279288324e32b98382e5d6233474bd166312f233473d9d673131449211e55a1634792b4e36ed)
(k 7 12 0x444bf076925ef050ad8d897c6dfa25f1b88b4c34c2fd362fd1753478749353de32b52fca3b4e3634df22e45c8e223e22608a9a2c53ce25c94f3b8dc642748f8ca3e0b91c676b326e8b8dba60b0324a74a0e203112121cd3380afc2fe02d302d50924a76b325e73748598bf39d049db4e03058d820d7f070e274c1572eb))
(br 73
(br 151
(k 7 11 0xb90b982bdc5cc3c77aec578b94b838a74458b6b9878768e984c1577130714a4b913a5cace1e0e242626e940474ae60aeb1199d8ed3e65675909445de414584e23153a0d73324b5b63be60ed318243d135685dc4d0f4251e3153a252ad1fab90eb92a523acbb98c4c1c454ae64b072d2172a0bf425d72ad9f8a7274ad9884ea04712e60f197681c60e60c6447c041a72183ae60afb)
(br 163
(k 6 9 0x25e067b89789c64bf20623e0ed317e40c929254ec1da63045fc94608bb34e4a8f41df6f90889d32b758fd7d823d4f19232e92e60646444b049f91d5cbf4ad95175ba6261a68f2329d1a67dae60f05)
(k 7 11 0x75c3cbf23280b4c24ad32330f2fe063a5257bca469b1c2fcaf1ef257d83ed1943c3cf7057a993f43cf7137e89d31c759f6b983bb42fe0689a1e3f47dc1d3a44d8ef91d22263ed0353c65011d681ba502404899d681ba53a3a58e3acfb113b0bf42161e8194175ba57305)))
(br 151
(br 61
(k 7 11 0x8da9c53bdcf921e7e9318c88c94ef714f0fa1a26ed12e4a49d2e68618b292e49d898ad172975fbac10297758ed1db190aa4251b0589aec7b8489cc38a74b9878bb2d4bf0b92754f0f89880ad487c14bf8dacc44dfa15b0977813aaf112a57dc64a0a122bdf6b982892c1c24a5d5794afb11e2253b137c8710a58c9f4598276c31357a24759de899137e8972bc8f7dab5dad3)
(k 7 11 0x3e45492e56afc3a55256882ba4ad39bac415d63acf9109464ad94a36637d8ed16a4b9db191f2fb1fa4051b0589aec5d87bc14ef758b52fced0a58c9411bcbf7ec1636b313211f197d852c65fa14a296262760f190fb83ae60a0894c8bb47c4c5d93b077c9193ac8cbbc62852bf6331341e22d3))
(k 7 12 0xcf031313ac9299c8c9ee072920e20f03232d3a0962810b3879034050f166ef5a843d37010b54dbbda640d7f1b2267bb1c0a781c65822067dc65fa44c8989d29e3303748eb44c4dd3626d7f030de5a85cd054a1954e10f7499532b3059a6602d38d8bb1fa296325cace0f051fa2e60e2d4778e2d38d8b3236839f4b91f6ada087dab562ed24a24b03888d37e869c94fd949074e8fb44d8ef9)))))))))
(br 118
(br 93
(br 85
(br 86
(k 7 11 0x4352711f170f68da2248df27ec4c9f8bf1627ca3e4e1e6327e8eb0874797e89cc4a546bec928929f6b128269a551347c2c46921435a64ae162350b34e3644dfaff0f2214469cc8591ba08fb42e86798a8909e54a46c456870b14689c64938998d92189b4cf6ef)
(br 126
(k 6 8 0x4ac4adff3952a54989524cb4411b689ed2a52897232a540ae44a97e5187ca149ea943e6266db287fcc47fbe4e6a1)
(k 7 11 0x9187ca3e2efb3bc2a52a1de815cbfc15317247137c8b911751a46a10be36ac5f625477a9ea10a12b269b45414a9153e5628f85c943bd2a1a698bfc898e6ef50817df73f3fcef5181de7b5894f34c52bbe429507b7f90b2f94ed12163fcfb77a12a14c85486d46bec8bbbc778ef69bfc3be2b0b47c6c48c93afc3d92b2fd1a54c4c95a9f0b3bd2a12a3acb147c2da311)))
(br 73
(br 127
(k 7 9 0x1174544bc842c62a8b86550642d31337da8c27f137d8d125689a3aa14c885a1a90bec8ab4d5b2f26211d5095abf95898a8450afd0589bf442d7245d2b42c389327ec4d422c4426575f26c95a26fd5f8a8c4e0a4fd1727e99c55f707)
(br 133
(k 6 10 0x2849524a4aabcef23221c8aac5f62572f6992f8287dbe6a68f20a8cb1c7d8d3548d34756222a83beca6b4d5b0d1f6414711f68f8389593983c15fa29a43bed5ab9)
(br 139
(k 7 12 0x989515cc1cfd0b9758509960f19050a8df2284b107158b1c9694b7ea32b94360ebf0a14650d7590d899073f573050a1369d6469f213138bad621327e95a65a98992a47cab4a5948a913128ab4b1868ad2622873f0e34b979630714656bac56a9572fb068a64ad94a1ad3)
(k 7 10 0x86bbd1327ea78fd4ba328283895b655f8bf86905098a4a7158972bf63c1c21ad3778b91fb191f2869fabf052966b97e88f4351b058988d28425a715ca5c9f838ac58e18cfd27ea49c47ecad7286afe0e0a12a6328f23289ca42b53115aeb296321cc438b0994e31983ae42e52e49e0e2b4b198c35f72f))))
(br 76
(br 127
(k 7 12 0x90bed1341c2c48dc85f654529485095a8978c6f91627b69cf43ed2397871414fb48e0f0d1a648cd358852bec25c7b77a26d390ab420e89cb6aa25aef34d1d44d233f40c7238ec1e92544fd246f94750907b69c867aa11078d87ea1e2625d077d91d484fb44da62426921a9e9f441c7646d1)
(br 133
(k 6 9 0x49482a2634e4a49492bed050eb10707accb6c28f0d392c6c3460a2b5253bdf6c70b39792f82899c1df60fb4f4be470d)
(k 7 11 0x20a9fc4c8dc1c44c63c1e5a44e0a25a59c4da607eb460a345a713113948ad8da1afb43cbc21e1a2865a20ed14360a21a4bcc7071a254e4a11a58ce61aeb2daf915a50a95f64f52511b9ea9450a4af969c5c9e9a2928569a31324a68bee52284d1495078d92f10568a4afb6388d1ed2f47497c261b23)))
(br 88
(br 127
(k 7 10 0x8bbecb91314682951b177d85145da6ad0ad43cbc9ca42aaa26958a93bc4d90ed39e850cd4ef10ed398c6c89a462a2fb0e32d08d21471a8c8e2e2347f26c4c52d38a0e764b50542cf612dabc8c4f1134690d54cfc549234152da8c5d0f07)
(k 7 10 0x2d42ce0e89afc435ded308d83a27050fb5690521aeb18e8691ba1a4f073dc8c46c829a72f8991b23686cbdf646c2d50d54cbc4261a8dc8e0e870952850a246a5568a11de8d518ad1f28f3790d20ebf21a8dc8c83a270510a569134791b434b951becd343c5c4784b91e5145d5a17291a84b534c5a90d69cec172af23d2f83c14f64950724a83a374f17212f074a8fb56cbc7da3d0f0b))
(k 7 11 0xfd28c41cfd3d8ef51a042f8de77c6c839fa77b1c42df6262ff205a6205111ff073d90745c1e662ff51a5442c89a0a851314f626fd7f87fa467e9ec3fd233ca1636a110b9690b8292f8c8ff9188cc1c43bec77bfd4646505262fb1fe44d19414f6a17eae448df642d23216d31233790efb8d90742d230de77bed8e2470742c4590efb5c9294c44bdde858c72111a85c8c9494d988512847990b4dfead)))))
(br 92
(br 85
(br 126
(k 6 10 0xf70f1ee49cde2bca38b8f71ee1efb14a262a52cc4594645a98971eea5a963a4fd0f1844585d51d2c9749cf7130de1fe9f8ac458e66d3d9331b53e8ec6c7f95e4ae1e1b497102a54795b0b)
(k 7 10 0x3dc8b31a3254bec22caf8a8f7255d70b10b998b144dde414953dc939258aa44939059cad4c610b47502a5255531b0ff918b17d854a32fb929053ec8abfc9f8754fc647f8ff99a3aa91297fa464b5414e63aef8da8c4fc897d8917f8891e42c5f67ba464e17efb3dc8d8fba09a27910f75a367d9ee918c9230798aa13430f63c8e71b778b522424675c9477c56828ca448c91546d25a09e616ad))
(br 81
(br 125
(k 7 12 0x4c4b0a04d10f62a4fd3bd0f4b12ec722a466821332833f8393352e73157f854c4c409524593f9ac665e0bf4b4fc0be712a6972f8ba4c4be0e262892950707d4389f9c4ea4fceb9acbe3251c3c931504779e5ff338a91510298ad6364548aa0b351154166a21d053de32c791875cb492a5a9ac64175a2408815ace49fa369ca2b318ba7c49515a1832c148aab66a4c53913956c55deb1)
(k 7 13 0x9fa5c1cf704bcbec2569fa52c277194162aa5a844bd3b8aafc7ea5e3f676974990558c4c3fd4b1fea9071a5a7241d529f5a9431b11982923415622320e31982cbc4660e82c5d2617e5a83acbd178cc1c5f9439187545e3309045e6a718cc153eeb))
(br 73
(br 86
(k 6 10 0x25f1942cbf0a9878a57ba6657a0e1ee8b117758f628abcca23294cbc5890f074b941262a0944b124a455079887b94883a2c978c9c57efb)
(k 7 11 0x21f0b0a9bae325fbec43e761530f95897c3d05059cbdee20c972e8f3197583ae2e7f2a415f272a8fe7b1ee5892d49e0a4c5514657e717d83dcea9f0e29712e3c90e21def1924e7b95efb22a93889d265a2948f9cc1617071057b95305d4bca61e25d0f12f2f89883a26971ee92c3c89a0f0585889216978ce9724e4e50f458af99a9707142a527e4ed0b93929879edf6fd))
(br 89
(k 6 9 0x10f1bd1663c650b0e225491274a125e16b12162863625a7bc2c5ac6c8c96a4e60aeb38a7c42d4242d3efd)
(k 7 12 0x2b4fd44c3dcc6c720a9ba2e839252724e5fb17a98c73de863dc54a866312f3d8da839ce3641c8f0c6ad99a7c8c8638f625ab141485a46f738a7e0e1078ba7dfa83042cf7070975fab56221ab54641ce33050a9c64c6fb2325f92f45df725058c9ca942ce624f0b419430bf3194b8ba0a731058ba0ce220c5f906752a62fe866308385c14f7070711e4e62d62e12e2332f48d7f090bf9a962fb31ab53eeb)))))
(br 95
(br 85
(k 7 11 0x469123cc4c879318abfc4a857e425510626fb1d61128d28e7b89c2443c49d4258953137b8951ee2a546a121e1e63293ab5f725086a15620b38cbdd5221489c64758f7426268d56c444651d7b88ea84d10a9689741855a1f259c747caa73150bdc13b31445ee2847b5787ca3ca39ed164cc5490b3f1a214727bfe634b51a26261ec8915389cc5f6fd)
(br 88
(k 7 11 0x1f23dbec31c7ba15663450d698d113b3dc35d711054a144c52538a744e83dced2ac7598954941ce4a7112a9295121a8ab449542845ce73138a4df62744c6221c63b5313f0d75c1c1ed07398fe4b8930c7839ef2310d3f92e4ec4d6627e434c6435668713a86a7dd61d72f45c4365efb3fda6ad)
(br 79
(k 7 10 0x3dc9895a7eb4c8c8d14861a4641c58f1521b2f5682fc5ca9284ad9284e98f3f0e33145dfa25c466668b1a2388d1869fea313156b1e0efb1194960e4cd0722282854cfc92a333349e0f534782b63f094149291d496a7074e9234449989b266a9a3c1e1aeb)
(k 7 11 0x226a3113082cace30759841e971327e8b9f24651783bed469d1317da7611997bed131469dc1c519a717b087dc947da26fd1311c5257d8a322e2707a99131338a94b89c1cfd7fa844a61e7b88b45c7b87c9c53a86ceca5bfe26262ff698429443d984a128650c4bcc4a216d213087f274ff50c4c95041ea7312887b25e524a4a1c55217f9c5f6ad))))
(br 99
(br 86
(br 105
(k 7 10 0x11651bec22c959da2f0b22a47cef94949144799091748662ff24a0f7294952a4251107b2ce1725978ff0973cc2e42992424c8ac9e499859154644cc6d2524a8dc85f62624854afb8ba7c9083da829528d2177891a9690cc5fe112494f32124a9585aac4ecf65590f8484854b177d8511493dcec9909997a5c2b27b92aac928fe2ae822225f494f29f8591f4bc7d8f6a327c98aadfeb1)
(br 85
(k 7 11 0x85879317f8a30929ec6fa9d647f8af4377c6c86a4a4d5437f91146d4377931494ef465ef232669188bd64e646491bbca9a467b929177e9214cc92c8e360f6454e6b10ee3d8f23bce721a18954948dbbd46fb08cd0cf6163433983d9cd233c815e22a1cad1922a91830d649159c961e4850d2872b7f8530a5c9566919ec215661beb31b1211e4a595cf63b91524b4b1332139d0ddf0b)
(k 7 11 0x872468d25c3be46a30aaa6616b30c622f294943cc8532234794f89ca521e64a90a467b0486867b3ca7c4c5213ca9536254ef08f8b81ee86717f9154844e52543c8ddeb1236485fe1c525918798ba7d46fb)))
(br 88
(k 7 11 0x51bec7da16d310b46d5611e45d2383a0c989238392377a8df6246ef20b0b5988595929e368511a48cfb3fccaa369c340a537c1e0a7d891c1cef12f0b5990b1ee7790d0f75585c440f642bbd671b5593110b92a65a69514983905519051330b5984ac2cef1de254b385a64a355898c1c3891a77a8df627c7790b42c4485a36888b392a6445d1b7da8da6d1)
(br 82
(k 6 8 0x3de224447bc6dfa17cef51aac69885b4d6622ed32cc888f77e8ef51aad13191467ea0e0ef519faab98a54445a641c2149985b4d6642cef10b4aa0a9928d56d1)
(k 7 11 0x3be162168d9edfa11b7ebed46ab1f624b0b3eda646cfd3fc8d9feef11b82a42fb2461b536449234ac2d564bcf72470720e5591f10f2569c2d669910549851a7df624a99216fd6992321ed3090c95a682c2c1c61e25e169359885b4444877c85a2262890ef20acd0b1b04e5a244bee326992377a8c4a84751b28cc5120d32ce3685d2ca368bf5569d))))
(br 104
(br 85
(k 5 8 0x69cfdfb1312246e9f0b0152b192c2d3222c9121d5a13b3d8898ec4c43c2dfb0f)
(k 7 11 0x11b41c4c88c9fb1b50841533136991b41c50bde467b10f21ad3899d63ad0f4a50d9d87bca50d91a1c829d612f8cbae0e0fd3dd3b19416269320e7583f4997b87f20e8582a84d38da7c878998d8eb0b6a7e6ef713b0f418494e6991629d1ee2160a3dd054f885589331b5091b07b4eac42b2b1428ea43a0a9f2424be4a0e69f21e6e4e5258da65a70b))
(k 7 10 0x4342c62efb2621ec8986bfc82929465f61c4b1868a1225fe11e4267a9513d84a85332f1615053155931232989c485a12a14f8574744bd1786ce486aa54621321212951fe1673d84a85331b09f2ad058c93927e22672ef15685a3c89a167b86c447f9094455e2430b5992342484a42ff236fb1670b45c46e121e48b9c61aeb4f84cc853110d0a3317fa173921684c4556ad))))))
(br 124
(br 85
(br 98
(br 126
(k 6 8 0x1fed31ee073a09ee8192c2c4750226f394244e9399bc754224c43e76a99bc3794eff9889ca63375562313)
(br 136
(k 6 9 0x1ee1377fa66271d0d34adfe859ee25626f094497f3526e99c76268d0ff2fe563dc999289fd5626ad)
(k 7 10 0x1f71323a4051b170f7486164c4a38b84ca624122e7d91e37a862626323109919238ba8c48e1e2ee2ebf10b1124cc3e6b210f2908ff1fe4f0f645afc8b97c84a6a8f50c4e86ad22e7ba26858f744c1aca217cf29d4c85fa8445ca21a57e9d518991e41471718f0ba0a625121224d238b8f78592389a855b25)))
(br 95
(k 7 11 0x3ed13152a312a4051b110f733851a244247b22e9ba8d12495eea189bf42ecda3ed1217d49c5cafc4424df689c964e073255f7151262bc3c98a528a977172529bc4c95a2711468bb117449ee22e895dc4dfaad)
(br 99
(k 7 10 0x1138e9133dcdaa12031104ec0513698893d51aa30a38987bc2c1fe53b08992625328d131350bf445d2591858d0c1ed624cc961629d3711b1742c43d230e6ff5890f48ca590d0c48c6d455170da4cc2d3f257d88948c7ec3c8588d42e867ebfe26ad)
(k 7 12 0x7d88f4062e22efb44dfe8d12d4a9623ec379a647947172471314f47c2d43250479fe8d8992d4a848d1b1380c44898a1143258b819d2b2b11750c4dfefd1119388f8b848e7e93c24a1c5df623446c8e2644c2c5271711f4f8588ba2289a342565689c2c89bf5fead))))
(br 88
(br 99
(k 7 10 0x8397efb0da4eb4c859763fc4e91b1322e7fbed46146fb42e4a1267faec34e5a92bec92c2e0ea1087a4cb38588ba8c96b049089d9291742e5b077dbd49189913323050a1e121bd0f4cc2d6624b0b10ebf24a494de286a4a4b094cc8d7625d431233fc1c8f091a6a714f81ece3437fa8df6ad)
(br 96
(k 7 11 0x474fb03fe2afb468bb2648388f858bb7fbee5a4b64a2463ad179691782c9c4160687a0e9b24e41d36fb9ea54495179191729e1e2ed175f91713627d473703ca96c329129aabfdf6ad0bf15a9090b96beea622eeb1370b08ba7d0b4193651bee6e10b4ca5cbf07f42c9b96bedfef5)
(br 95
(k 7 10 0x22efb05d5dc4c24cbb8bc0c8b89592c441febb8b88f13624da69d929253fc24e934a90392a3c7a845d269d3fe621a69d929c5f7072960879ba5309599d62270908d47c5c46bfd760e72f0e64ba0625c81a4e7383a4c97846c5d1e7faedf6ad)
(k 7 10 0x49485884a560a22e7aa3485a2ead22e42d1792d4df68f06d34e4a11b2310e3791328c498af433f91345c9292b0b47852c5d1342e5efb56ca41328bc1da63ed1a22f073ec999688b88d4cc8c9089996bedea10b34d332f09996a1623a9945da7075089945c8b92f379093d533232268592345caac2e0e21d0b97bed5aff))))
(br 79
(br 99
(k 7 10 0x298e69ba46a141493216d322e0f7210e28ba8c45438c5d4648c5d0c6a590d0d5a4e48bcb42b4c551c549681e54b4356c8582146af3044789d51afc3d85da1a669185151ab64a20a2b65b2309d7a9425358a10b7fa467156c849987385c960efb)
(br 95
(k 6 10 0x34e4e1533f49e2efb11649c0c45c839473b22e8b81892a8c84ab5d62b48ba8c38c1df69d0ad3048f27645a8e073724245d462b4c123c45a8e063ed113f5a6ff)
(k 7 10 0x40c7f9472325e56915518ad41c28a8d3a41c1c62a90a8dfefb097aa61611754cbca37d9fed32162b5f612545d164dc0c41536405252b5670b2664960623c8294cf54191548490a47054d8f53148a87f8bab546fb9b8a140c52c254715688d62a8e2a12ead18aa390bedfec1)))
(br 99
(k 7 11 0xa10ad41c3fd330191aec46a0a4147e89956a8566415771311a44d2e7a89706f83c160221c43b047e95a47d0144d32bb1417e887568871bd32b3041e5a99306023f53989a4d430b0899042ee26a114622ca31466389d0d5a2270b242284ad89d0c90a0a9b28d824850522ea383bec13189bf5075083ac1dead3)
(br 96
(k 7 11 0x13d27afb08d899617dab487a0a7d90f22e85bedea810a37d846bacfb9789e9eaeb12afb1f6a38b88320a9320a9b85a3c524f54053620651976ad177014692d2468194922e1689ab42564626e0648d2d85bd5014b8909ee50cf781a6c4992f998839fc9b91aed4212a90a6c41d362b449a5616bb1362b50146a8df6ff)
(k 6 8 0x1fb3d4047a95b2912a568992b48bbf542284a31332f22e2853307918412845691aa31522b6172f22e9690b90c1df627b073f490bd425a99839177ea5425a8ea660e22f137ea85a6ff))))))
(br 127
(br 85
(br 141
(br 98
(k 7 11 0x3dc84216621ee121a429d5b318a90148d33412627a8ef8487dc85021eb211df094ccd42548fa69fa4c4d14685352d909a27b4c8fd40ca44865680a2621217c955a9a496a7c428953ad048782fafcf7a0aaa96889a6a366311123a489990949099216833d77a5605f51a347b946a5a3c8b94e859888d2648523c4451e8916a689ee271d)
(br 93
(k 7 13 0x992e44cab451a84484e996a3a891ea989313ecf53469253888ab4d189a342c5419e8a323c999684acc513113013d51a5249597c51ae5138eaa431e030b1ea14b3395935296264754198bf42669aa088e9128f16a225325f518abcb626ef2024062e23c4f5013096a879f84c9bc7aa3dded3)
(br 92
(br 142
(k 6 8 0x146891462d5a6344b554a3c7e8a5748a93f452ba6863bca93a4a5bf6263bc29682a951a2c9e8ef90a62588752c44ae127b0c669a9542146699ec988ef9e87729e8695a968285)
(k 7 13 0x1de42c8454c0469c1414b41549a6294b551854a95d20d352d04b1428a93bc58a66d32ecf4504ea1474142d4a34d622a51599cb4859a634c42cbf50cd469ac50a6d1de485a6858a1a2ca334e82122d358ab41b6524c52d52852d260afd))
(br 95
(k 7 11 0xb12549d20a8e93a850285f6849a3490531cc8b45e2b33a18749a2731f668d2422c689cdd24cd5a2823ee9298a85465f115569a3139aa34688d141468c75114484e91b412829544e62fd0f53f6524b54129ad18891558815b68cc5d244d31525465f14639a251a48c89123749465f44e3aa9)
(br 99
(k 7 12 0x23aa71df231125693313117569014cb4ca3077a75d2284529138eb4434d3b014c840532d304cc751144a3546136859a6a526311142f556ce452a46899a61fa3bd138ea84a0a22ad29ca229e2e0e9a0bf51105196331509ea224a774c7686286505de859a74d80a143d4892c444d1a2c63aa142895133468f58ea854628c7a90eb144d5b15)
(k 6 10 0x52c50d1348ccf3908d7488d569cc9e88d4751ea908908d2fab6b64a931485ea15b5b778d12b62641602d3))))))
(br 116
(k 7 12 0x8992948e170f2ba548e64d50b45ccc878fd1525192b45c754a4d5052c51d4b85a8fd47516a521e909412d652425418ea5e16152f7152a3296aba125aa5e46b91334695215333519417bafc5891a2351d448b11a24ca3468c752e2429cb444bc244d91b3323af791b1c4991d098cb6222963aa9052cc63afd99896bbc8ebf6264245c93d525431d21a224d12663aa99192923a4cd2ba6d0495c8e16bb)
(br 126
(k 7 11 0x23b3105f9eec623a44afe672b25a949292ec50e8268b1d0da58a0b14b97bc2c9893b4cd175d911131349024cca498c758a1093da172914b98c7572d314298852a8531639315f8a1205722347b6885da245da84a4ae49ab460a4c498aecc5262c78888b13ac72ec5d9315fa8426653a9662b9099a26a229e62c52669aa7225cb931e7e2848d98b463b13)
(br 136
(k 7 11 0x1522fd8b31105b18a54b6672b21a8092b4350163880b1c80c3da243c86c84f762c2c2c6621214492156cec17d63338690580b4c2ed5a688569a3391325acb52e27299b4eb610b370d1224ad69ce48b8a92ecc74596b2d98901254539524ca24ad22e5393256b1c1ed2a4495a404892b5a6b50f622f31468b58eb1423a7b69b467f13)
(br 86
(k 7 9 0x44c9b226d3116699134ad764ad1363c2c1ec3d92385aec34867858d33db1e4299115435135d87da63154351363a34858899eda6868c71debb11a4cd1742b4e2ab122e4c61e4a452e17238490b0f6c714628d13639295057e8d10b5c90b63ac62b43)
(k 6 9 0x82a26891421f6893d51a48dde2247aa3aa169b1c4551343489c75522968ec4dde4350128480a0a44e3a89246f546aec899134550d0b589c755244d232c491c75de43490a9505203412c442c75a6b9))))))
(br 88
(br 105
(br 131
(k 7 13 0xd12ecfb0e21724abecd18a93d8487186a1c1473386a5a7512a689395c849c5c4aa655a05d8bcf48bab6124b48d04aa4e2ead8ad048695b112125a84bce5a234576434d13a8bb28c938b8c74f4d14cc747d89b388fb2d48b9f68521a7125a9ea652a45c4e61a1ec7196bed724bc484f65d91d49cfda305)
(k 7 12 0x98ad40f6b58ea8422b4f195f6b91173f8fb3d89726c9f2669da4c1fdf6a313b7d93b689ee2a25c7b86ab424286bed721099e9ec8ea853228c932827b2641b441176993dca55b2f2622544aa1d7628484a0ad14f93d23aa1136d14c83dcc443c547d8f6b951917264428f6a326c8aa129f56c6c8b84da627b5a89327d09177172264ba655a1331d23e25e2610e7b98a3498849cfcf70d13e49ab5a311))
(br 93
(br 130
(k 6 8 0x1426d1d241da223b07508e9247074ad44869a21b43450991a0dd24b4c110748d0e994aa6c4c83dc6d0750a1a46d1141da28d)
(br 125
(k 6 11 0xa156a8c1bc8d0933791b672855b1543421d5a1269784824ddf2986cbc8a93623c9b28dde23ca11727acb4849a27aa343f91e43ab66b1b2be4fd0e22a4da16ad099216ad9090b7acb68307)
(br 145
(k 7 11 0x3a51b41d427f07aa8dd22a452a360e8325241ce93a8834ca6c20dd212e4d8994344ccb506e9aba5e8d9bc15a97234a12561228494a556a235a23d5094747acb5327b0e99e899345092fd5a252e941d2f8686f264389d2b596883c250d3d51a87)
(k 7 11 0x44d5a991d20dead3a66615149c1e2e3d4838db1d4ca84689ea3a4779767a344a18e90d4bc51c6c9ea1a8ec1c20e7a86ba6962233123aa14341c48383bd4223313892a1b50689ba65ab50ad499094b91322e930afc1e1241cc199a367304ab06663060689a1d1a4544cd0643c1d5246c99c1c36ba41b49599b0536bf))))
(br 81
(k 7 10 0x234749ea2730d4dad426cef1368d8688aa433b22e77d0477ca55afb08d0b650cef91a86364e41ed5a7ad0c508731ec6b5690746dea8d22a1ed5a86bbdf6c720a28705819099183da863612ead25a56d0c434ad9c921839154fc5693b438d9fc849398687b56bbdf6b9)
(k 7 12 0x12d3f91ac71d2415824444bba438b057e132c71727ac3e160fe4bab452d2f070f52b52e87b05f6930434f70388894a1b2327247882d0cf7037484bc1d110e24bba57e25c7ac3c999d27aad44ba1e15b2941636fb03794ead4750d8788d2826f5f90d828e93d51d2730d5ac0d829b))))
(br 93
(br 105
(br 86
(k 6 9 0x9e9427e9eb4129a255eb3112641d16172779be9e41d1b12f2f7da2e116309ec8384f348ba7f15f2f9de5c9f4525074b9074593679a0c8422e5e22e2711)
(k 7 11 0x890f2a13d5111674fd1b3e882a22892848e94182ae56a0fb4144422e79509175cc745057305282f542c1c27b214a87792b4d4b412b4183cf4978839e83dcf6271d5091d2847792a4760f217aa6450844c7d131179cc1d7212f45e0a81504a19e8892545ca1e6223e8da55eafd))
(br 125
(k 7 11 0x143152172121713123a0891a2f0146a8c4151a858950678aa469b242ef05694e430ba6b04266262b64282cbc4ce2a25499a474108325693a6c2e422360b070a0c8480a8c90a0b534d8b911af52b4a19a8a313218ca3a6c048994616aa331c85df1b)
(br 130
(k 7 9 0x9ec4d01246e941c898b92865646c91ba67a0ba7b0ba6344cd48085ac6c74c0e8220ea13a63a9b1075088948d1b16a246878bc1e028d12b47d1350840a248da2e89a867a226a745d7244c99226a7505d2fd)
(br 90
(k 6 9 0x1065ca032344d11089cb4899eb1d50a6444877c85723bdea0ce9cc5d1b273352271180a8c217214469a5052940477a4617683219e84aeba1df219ed04fae9)
(k 7 11 0x4842b50790a5f0b0b960a224455b1324230485a2e95499062429b0c13ca4c7ea0e6624d1789a842b4839d22b52f41ce9859f682101859f490ab53211790c1ce91d3351d220e9a20e834cc2c30499908834750174a6d422b4508a341e82f50c128e6641e828bc051b23)))))
(br 99
(br 105
(k 7 10 0x16189853989154851b7da8c0f2a325e9a5362a22c3e916a38e87b22c9382c1ca7a0e98bf40d297b469a44e164c5fa25e4acc44be2b411f645ca5ea0f23ea8c143393f8f29b22a226519ca2c3d8fe3c8fa97908ef12e45c4e22ad)
(k 6 9 0x41e82c12645ca5c80c3c4b8f54061e09990ab4d1406469b1724d91a4ba8c90a0a46d0715b53414c63048591b90ab6260f3210319e64282b053612a80a6c9092eef02b8d71556a3546fb))
(br 96
(br 81
(k 6 8 0x9b08ea027d91a343bd329714b8d87f3bd72234ef3e936b50a5ac2ad4684bc8456c55de4851b0fe2bc5536fb)
(k 7 11 0x41490a0a6344c82879285057e9de3a5054fc0c4adfa8289785890c2df6930e92d50f999262d40fa4ad06932d1a274ca45a9429991852e5a80a5221e9318e2a9523656a5a22d0f25c3fc6e9b2127e40637057d83ec545abd44769294943989e4455294461e9511d7abdc7ea52e911f4dda274c16069b))
(br 92
(k 7 12 0x20a5683fd05d228450c15fb0320e04f9e6428b29690a5d5afb1353f60a11d4598c7b23a74c0c9a94b77898c75531b5a82051b3f95b35202a90b525e42242ad8abbdf6a32263465e9094f7e90b22c90bee0e5b4ad1f68dc1c8dcf45688b8e9fb3107d8a9078e93d585fa812628fa7a13e0e15ec256907282ad8a8fb4b905504408fab59cc8546d3)
(k 6 8 0x444e981a2c40e222528325282a230374a6c509051a31147890bbc8e89990a0b07445361399092d88a24475020fb3990bd546d3)))))))
(br 130
(br 85
(br 116
(k 7 12 0x69ae4bf27e84c8c19d4e27ad35cc5c34d725d83f6568e9d68ad1c75c5d5e2eca7101444b169ad47ec242957263c5c4b51d699fa31d1ad19fc4c8da569da4614b1348c91b1c49afd1a14a345671b12d68c4dfa4f52d0f630a2a56c93968d18ecec8496a455a3230a53391e49cada70f2022928b34c8e94b0f10d8da1eb56892b0859cc344b95e505a71d22efd5c9354ac8e91595abd770b)
(br 126
(k 6 12 0x5d97e9546445e267d96644d195284fe368ba4efb44d7e53489a9576a10f64b80e7478da2e93bec28d13135f893bec2fd13135d90b21e89a6566d121642539899097d88ea050a217173ec9ca854ab9)
(br 136
(k 5 5 0x1172d434d6b0d17634d6b011366991a0d39fcb626d1)
(k 7 11 0xb51322c469c056b1305cc65d71713f31d1a4fcc72e632fb2264590b0ba46516635c89ca4e6324ed15a88d44d760ba912ec17602b5698a13445293b1934c5f92a4494268a351d5186745c5094b0111ebb102809621b51d23542bf10ba491934e7a42cd31f6759a685d261a8eae50a12a2354242cd325b2780b1c4348d4067ebb2169387349d665db45331b))))
(br 116
(br 133
(k 6 9 0x2749527c4d8b38e84e61a938b88da1a9b5ab0420e9320eeb4e84ea4e2e34c9327612b910d4d86d4348559b442936f0b984c7e3a3461abb)
(br 139
(k 6 8 0x52e72344c181a36a3107498c79d88aa545c98c5ca4e5627ca78db4c5389325424e7aa726e5461a836085194e49b4d72eb)
(br 145
(k 5 8 0xd33ace634d3a2754ab508146e7a8694a46c46b1e3ad118e31d1a4ea3b09)
(k 7 12 0x44c89acc5d8b55fbac579765f90934489a6566d31d620e31c86aeda3136982d4d1519771314e5d97eeb1366897e2fe37030a52e4a74361e194d189b4e768724e435764ada60c79db4e1e4342e67b0f41c4ca132b7590f21a5ccac2e61b2781893b1ca74249488d638b386b4626930de5f91f1366997f1b8183f9365f93d69c6c5396a2d57f271275ac1dd69f))))
(br 134
(k 7 12 0x40d1345c938b3859a72f099859a6246d3a48b31670b1d6d39cc6c8d8b315168a4e161a6b50b99cc5dd60d397a7ea88c79c9a493a4648e929112324e9aa4849c2c40926d39cae5f70724e586163ad0b3ee4227c9326c599264dc2c45d0b38c76721948186575a9c27c4dc2d2375ad412283838cb1710a32ada24e91c1d22fba8b0440c5fbac68a6c5a9a2d3348499d6a745d2311)
(br 104
(k 6 8 0x31c235f6a314626cb33790b48cf610a96bed3f1b09381a2711236639112951a13e52c6c446da34c51a354ac712ab996a3b07)
(k 7 10 0x63b4c5d97e25a9969c6c2ecd35a891b1d1b7dc1c3ee0e17f1b5d81bd7e2126d4cc6c8d93b076987d8fb4886f52c9c7d8fb9193b48e369b60cf43d936425661d71d838919f71b5d91b42c83bed8ea1176598d3538bb47884a2f1334c528ca194d34ebed4609d75c2cd31064b52669c5c858f634d4628ce246d271233d927211a7394ebee0eb9)))))
(br 96
(k 7 10 0x2647a9324351b230599bd5a26cad92925475d218ead2364798f2d1664dc75eb0f1061070d07396bd53e494e92768ebd48ea524768e4446f9b9494a64696c3536b5094cb463a362a929150399bd364f9272556823cc756c5424c9f4798f2d7a89124c26cf541891292f549d361afb)
(br 93
(k 7 12 0x1d24564af51434b8569294750743759252b62aef1ea12ae94b94a3a5d6838f5129a6a1ae921b07a5ad45c9250eb55ade8fab4a5ab3077acb4344b586892a1b4f47e06d312f7588d9bc2664a435d31f8180f70d7495b2946c4195eab7ac8c25f234c88aa4aa19fc1be2aef0a14962a8f14a91cbd5a29a8a91721e5ab931c979264bc8ba5693acc360efb)
(br 99
(k 7 11 0x20ef524a7ac3c928872655a689ea4b83d477d250ead04250ead77a6542b3048cf6952ce4a24687c955a22a1be1ead7a8d10b392a144a94268a648a8872366f2827b598494f75991ab5deab34c0ef919ec3b90f39d0d5a0731ec3dc953ead07b57c1da6fb)
(br 92
(k 7 10 0x9692d869150bb2d4355f0720e3d93eeb03f92e2755f077da4c1bd42838928f78ea844246f8ec3dd2b314d4550d21a1ed5efb83883a5efb5690925c1271783abdd2d31237791e4250d08f42c75d21ccf734c47bac7d84d61f4384a5d5aab)
(k 7 12 0x12a509d6991254ea1b0720e2750d4f956e91d227274a748f3d824e8f39906eb34d3e4345286f445d68f236948da247254a53a3ad2386ba53611175a3c43cef91894a544364694a0c8f75ba5560f23a42664af537a744250a29a858d892a3a9ac3c9323a7a9bd3aa1236125475d29d8790f75aac86843c1dd61253da7437a648781b4d66d1))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [107] [101] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
