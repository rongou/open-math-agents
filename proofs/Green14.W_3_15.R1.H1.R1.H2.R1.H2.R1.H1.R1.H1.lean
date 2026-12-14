import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1`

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

def rootR112 : Nat := 0x2000000000000000000000000011020000000000000000000000000
def rootB112 : Nat := 0xe000000000000000000000000000

lemma r_bits112 : ∀ x : Fin 218, Bit rootR112 x.val → x.val = 108 ∨ x.val = 112 ∨ x.val = 217 ∨ x.val ∈ ([101] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits112 : ∀ x : Fin 218, Bit rootB112 x.val → (108 < x.val ∧ x.val < 112) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed112 : ClosedState 218 (rootR112, rootB112) :=
(br 119
(br 102
(br 95
(br 86
(br 132
(k 5 8 0x7da1a9510b4b8ff838657cd5438cf627cb783c94718e30c65dab6ff4490d22ee34b88dbfdf335)
(k 7 10 0x24c92adc3ac8ba8632ff25a8ea4a25ca18cc2c99a52515558c8998e87328c7d24e51a864b0706fa2a4a22dab0109945e8642d0faa955354faf911b4b4f14c94b3ad27217330e71b4389a9f32d46d26fb25e4b62e2bc8b42d1b08b3796f338388bcb51b7c8a31464bcb51b10e1ed32af16e43a2e463fc459fe8708ba3a6a7fa7c4591d99addd70d))
(br 80
(br 73
(k 6 9 0x4d4d51254d4aa3d92536d3431cbb858bb86836c9445b560222e7306da39fc494dac787cc48e90b43daa9710da390d8b880c6dfe4cc3f8f29511b5d9b61715)
(k 7 12 0xdf1d051cccdf0115e459ec1aafb0df0b176ff8c81beab0b8e845d5485a2f45116d580880c5c31d465dc2c5dbfe2a8d12e1bd461ec63879171157fa8c869173fe2ae35da647d899c35c61cd231d68da4ee3045cbdc64bce73380a1c43daa4687b9390f1e27faec7fbacc622c1566a43d09429173fe2abb21e7fbadc69f))
(br 84
(k 6 9 0x94c548ea2a891154ca544cd2e458751f48b4f8954cc342836b13465a2a2a16e752344093465aac044a87d4f90d08b32c056f25)
(k 7 10 0x12f2f474d599c342992622b2571a7c3ed010fad53787d1f27149889107929f53ea30f135485c5427d4642577253e82edff1523ad508bb58f131d77311f6969e3254483cbac3caaa972aa46caa955094fa8c7fa2e8593197aee1a9910b3feaa22e7fa2c7fa1667a392613383a176346caac253e4350b08a9f71946932ff10da3a1d5e95))))
(br 125
(br 87
(k 7 11 0x4dc99886c9e467b23e266ad868bbc6e024e43e52329637018b89cc7c9bcce16871f25288b9188340442d1956a02a51638fa2e8dbe493c8d0e247273dbfc8484d64f0912396c053a42c7c94a4051b17a288924f01425fef3)
(br 93
(k 6 8 0x92c347fc9c87a323fc59bce4e146eb224b38ba3c3e55a3e5622168bd151b529dc4cc5995e1645d2614a56d15e697)
(br 89
(k 6 10 0x51d2679c9c3accb1720642cf324e6e2127b24e4e7f21a8088b9e66ac9d2697096c5d2e4bc4b54556a731775886867a2c8e0623286cb435632284b1869e509938a115b1f24e3687)
(k 7 11 0x459273f89e8a11c6328721a3e522419dd4649445dd70d14a49d1775c651eb10f9294de56d3342c2c8d59aa24a3bac31aaaf912241a950e0c68907387a36f921e939178da949ba4e879274651b45d0e4dc86d1d173bbad2621c1ec934ea136b10b435094c899c34f348d0b439214652749d549b9196aa952ead))))
(br 120
(br 146
(k 6 7 0x56acc2b53e5bbac48a3a21cb756c8c758eb498894c4a3bad6e2bc4dade470f0ad97857a7e8e28cad10eb30f6af918990eb21a456f07)
(br 76
(k 5 8 0x6a92b3d0755bcc420e7fcf5aa5563a2ab0b96ab45865a9890a2ee6a2bd2b0d)
(k 7 12 0x14724d3ead1626290756adc42d2a43d8a40d2d1671b568ad126bb1624357679142569765bc6c569311f24dd2ead85cb6666f1622372956856891ab4b36ac0c4f894b555a35563079e82b58b0b9683aab61a7d05ba24eb48e3221c21d5a2b53e8ea3215a8791d1c47531979194c53d91875ab5190ad759ab1d99ade0646c5bcbc5b8872debb238692146d2321a9189f48d5a12eeb15ad55bcce0e8b)))
(br 135
(br 91
(k 7 12 0x475250c72c6d5a09639299c4ca6631454c050d4947a266f34eca68ccb46a8891126192abc4290d8390d315f24a54b0911d6390994943868af4b5aa405190da54c549898b1d354a1a470db4865314969f48925a5c40519968f94a480b562a184799de4a1ab3b0999d92c4e9314c9ab690f9132eba39de1a79)
(br 87
(k 6 8 0x405251322664b0d45c45d1a1cd4a0e6a14c8d5286c73dc2c6a87721283a191b106d522a3dc366642dc69f12e4254238c14ae384a869245d0962889254a5094c55414a9e4838d593a864af3)
(br 93
(k 6 12 0x3cdc715217251624fc3438de685a2e2052e3cc49c2d8e21a935691938c2269a92932c7528e34fcb45089f31d127c849b1d4a1264fd0ca4bcd2f09046676936388f27e2f1b)
(k 7 11 0x1f4954e9ec9b09d4bc2c4bbcc4b51b3793292a4c38d1b434de5286aa1a24b47759fca149875b8c96b549d25a8ea1a1f5aa93a853e45c1be664ca5245c9952cb48b8aac35329d18aaa93e1dc94c9d264a4e352c252ead1c64553122a5094b25798928ef0b24af34d8568de672921f66242c9bbce4a869fc434e2435253e84ecde3e9b542c74989d13b45d35869e46a9194250d4286ac650d3ca853eb1))))
(br 140
(br 80
(br 55
(k 6 11 0x4266697126a30214ce9f818797588d4587fa2e8f518459271d1fe91a0d8eb11d63ad0310b84b1ed221d46b311b4edfe85867a392e0938d9099dbfc24eaea3c2d8e3fd0b425333ae2ebb)
(k 7 11 0x71aecb33ca7c2cdd651a1c3d90e254854f89f2c5fe4ed2f25b1715e20d76ff5285da5c12f353fcf212ebb42a7c2953556a1c8b091fe3fd623d88ba94ff4f8c74988718e93518819febb123839237fabd1a8b1165191b5990b3fd1d2167fa7d5e42c49d4a8abfd76ed))
(br 75
(k 7 10 0x22c4f9225d9292ed5b1708b91a2f0112f0b799cec2bcad99c8d162ccad14535666b72962e27c55666b72cddb07126528b325aad378a5254b32eddb0b1665b92a2554a13b42eaa9d25a2ee2e45d3b49c355b09)
(br 70
(k 6 8 0x8f7fd155511e22d8f1518e479947f9464f88ba247731d4abb22e9193b267233b60e48d1f2aaed85891c5c22b394abb5feaf)
(br 91
(k 6 8 0x354ad20e80a12a50a57f90995aec45522c718e48e0240445b560e20ead2461b3306accd162961303)
(k 7 10 0x9f4e8eb2169320e85a06d54a9072470342d4ab326a7690b0d299b552a3550113f090898494d76bfc4dd4776c2d4aaf216425fe27cd58389f8f92341d032070b425661d627c45b560f334261aad0eb48e6622d238193b24a486aa3b4ce6ac8e0e40cbb2be162468b038d564e8abb5fe3fc4e9947f99c63a4e12b1)))))
(br 80
(br 145
(k 6 9 0x519170d4390d4bab44962a8686307fab61a875190722a86a2d8eb121a808f640d2711541916c75894a45463c0422d5b0d43acc4050e21c80a351642d1515b0d4c894c1c79bfddaaf)
(br 150
(k 7 11 0x1150de0de590dea98a892aeddb0b22a3fc63a5f1d1ff1b4591f18e99c2c4bd8f1b37c049298a3d86526a37926c54ba2a0ca9722e79a1645d0b3ceb676abc9388bb8d2e3fd2f42d8ebb52852a4a892b43ce926559c245986f25d762bcbb4d8af2edc64bd0b45c848938bacc3549f8bbad5b0d)
(k 7 10 0x8d876c9d1b83c7441d661414fc0cffb190b8d876c2c76bfd5f1524a2c4af4d8991bc8712e57a7e0e4cd17237594a55b0d21695a3a20ce34f9252ab1524aa558892aaa9f1271d12593bcd664755509359c9449d2e24d67350ce3987392a955b09)))
(br 75
(k 7 11 0x13b1772f628978a579c9c5bc7d5b09052c264e4bc54e66b73ce3f012a6426764ce5f0d1aa9895a2b48ea5ec58484caecad86c5c59976194a5809172661a2bc434de49902bb202a562886d644ceaa5da4ca556c2c3ce7a23ac58a83567b333b51d8391d2ccc52b6162651d16e91266ad8691508b58ceb4cd6e2347519553551aa3555e4352d4556e7925a38cd58aa960323)
(k 5 7 0xb123e4552a41c8b1e717628d50b23898a8b45e02af))))))))
(br 118
(br 95
(br 153
(br 134
(k 7 11 0xbb07b4cabc235464fb042bcea2357626dca4554d11546b053eb9091b1d064f89b27c98a2a935dac4578758e8974f84ba2c3dabd924c493a2f1533c975d91721c3dabc4999e3daec4999ea30b7399465da15caa11461170730451b3c6e05f839843dabc93a8c4be0e679cc328ea51a1697aa8838b73da2c1ec8745b04af146e5948c10b23bb3d76ad)
(k 7 10 0x12912e17747b0ae44a8678e7374a55a22f5b53515252cf50c240a1a2c5e1218f558c828d428112f509cc58b1e4a12b395427331c4a8a09e5cab98a8aa9d45095b452145c92550a04193755095a57a56530722a2b52e12aaf2aa97182bb408af15a8ea5c608f54b8978aaed7247445572752ed8f0b))
(br 147
(k 7 12 0x33d2e5787b509567315667a0c41cfe5d98e1caad4ba4c67a122ab077fcac2ab157f915176518cfb19e45d98ee50878aabc2ed3251b061a1830d25460ab44485dc362aa184d0c558a14bd1141cfe15a9910da38fe2ac869521a83a855e21ccf4b8ab33cff51c8c949fe929238c83687b25d3279246af246e51324b9464fb061afb)
(k 7 12 0x324ad39696b1c3495a46ff12e8bbec305762ed8f0b111147177d8af2ec5c87550c65fe25cc71825084ba4d72bb85cb45350786926b193785a561ca2bd5a8910a56b0687090e5a5863d1d557fa562ec51b1e1643451ce55792f4b058a0ce586b1e4715)))
(br 125
(br 129
(k 6 9 0x4f44a8e543ab47294356a4f1b25e4492a48ccf56c844492a1957227c90a5ecf11b67a1d5b1116219e43accb126ea392e93aacca2ec4855651b04a3ac4ee1dc97a5c4ba462759e8710e90c9d5b0d)
(br 147
(k 7 9 0x2c4ca2e4bb2c66215a52bfe7a1835992c5c2c58230491982b13b8af0ab27dcac112ab19e848d5e7b25e970a325c9f90b055b0d09728c3cd2f4b5c8a31ca9756879a5c979fe27de6a55d84aab48f9e6a512a4954b2114d7fa2e79d2d5e2949294aa324a2752552abd6319)
(br 141
(k 7 10 0x12f16256a154b1721d55a15e48cf4ad86cdc13ee55c93909548b256627d6215c52a4ccf5689f24ac912b39578b1146c124a90a941cea6cf142488b132acd77172662acbb3685193eb92bcab4489ca8e4618451a14bb528ad2ac50aed9ed7)
(k 7 12 0x2e6228ccb49b8e648d1f4dd2f212168b897c2c51c5e5a45e42bb2322e452c941e6af44875195731117607fa7c5752c5d5e27caf1669725ea35cc665a4dc979e69712f86b5c27d76224b356d5e13a9f232f311a4f8aead4bc5e434b15e5da4227497ae42c4b9518cf5dd1c10ead94867ab4b14e8b14bd72d78c8ad2c491982a30ee6baec91abc97a5e1b33))))
(br 100
(br 74
(k 6 10 0x10940c49c6c818cf8da1483921679129d22c40d0994a1a4ea5c678cf93821e3e7b48c3b90f3133e0640d2eab10d72a121fc43a2e45e1283a16738d90d48433ce543ca606b3)
(br 144
(k 6 8 0x16e57a745d9ca929f45595e2acb78189bc0c42aacaf7fa245245d9f5ca468609953b0d103a488d869039a881d248193d0a0c193c364aad)
(br 67
(k 7 10 0x1ea83a1a10a72c64af84d2c4e9fe86a124255643486c8c84a0ef357c9c4b929578a11299aab6120979d52ead22eaf86ccc496963967a16719848979ccacc9c55a46245674b869194f4a1bd5ff1b11b5082ca34a4cbd5a49cad849ea0991ca9d97adc9aa4694832b965eb325e1eb2f94ab61b03)
(k 7 10 0x21a912244a51b598ff5d9f48d1ea46c8387325e1b3310d4592f035b8e546c458fe4a52f035992546452d321f52f0d24e8b90940d6e4352ea15dcbc7aa1a4944c5324ec356e21b271ea86c6c86c0d560b30d20e46bd55e79))))
(br 85
(br 129
(br 145
(k 6 8 0x18ef312179a745697250b945c87995b4d4e8912b63628c56cf5ca5112956aaa48537555ea146871dc569ca7f9e8e5989436f)
(k 7 11 0x56c6c5c95b1f15a7ac9c7991515b21609cb671215292156adc46d0e5ba4ea105560a7225d3e304975690b7283d5e6790ad4392e9d10e224f5638f32b52ec125226c878ab96ce1e5214f44e94a4552160bd41b62ab925290ab49223e8d8b93ca434115d6e2950d4a48d9433c94b72c554337))
(br 141
(k 7 10 0x49519455621af154dd2dac852a5b252af1990c2c216825067a1ccb31226b9ca5113d4893d7295a938cc249092a5894b2c4a1bd53d4893e50d5a19e4ca8daeff2b24f4ad598773d4ada191d4984eb5cad39472a4e3215b4d4f443d0e470d)
(br 147
(k 7 9 0x23298a4b4b484952622cf43286f37a8a331c79abe32ff0ad20d821cd9e534cf8c87719ef52b68635cad395110912b5474391c34464a1ab4924648918e4ba543f92ead9d8ad0caa4bcc518ada6a8679d2d4309)
(k 7 10 0x12325a25cd791a8c9d8848898ad0c4662af38f850e4a9bc5451cb4968a58cc861648443925284a3151fe8acb488a1b4b91abc959194548ac8e1a2552b8490945429495a08f346c8491a1248e2ab17f8519624952b150a5929472d052c96822952596835eaea58cc8616c7))))
(br 80
(br 140
(k 7 11 0x176ffa0c6c67a2e33d1783ccc28e6628d158d899c5509126afc6d7624715042b5e6b1b08583cceeab10bb8d8bb28e4e1494d52f3349e2e2dcb31fe8592ebb96cbc5355e21c9791898adc91a1e3614d91a1c9f93a2e2a69f176cf0e695821dcb418dadc2ee5672c5c9bbce1248cf310d276aa25c5cabde628ea0a1c67a8dca5145e0e1174b4f23990679aec3d8e641d069192d49de6af19e43a8dff4b)
(br 150
(k 5 6 0xb30cabb10ea524e95d545196e4555e28d76ff1464b92f28d665252557826dae4bcbd770b)
(br 145
(k 6 8 0x24b071464b95f0d20e868a32c50b1b15a4760e2bc51ab61b271722bdfe86c54292a394894a1e1a21c72a5ca35c897b3c22d1b94a1d6643486a1d6303)
(k 7 9 0x16e79c24569075cccc838f3569093fd073cd63270e5929158581cd5a1667372d661a39456ab30d84c6c4960e2ccacc1e1a23f554747fc9c43b9612106b152e2aaf16e47d665885bc265216e972cc59ab494c1e1a4bd0b2c2b910d1b443b965eb709f3fac62b03))))
(br 75
(br 145
(k 7 11 0x909950d3d4952cc55487598729f47551b0428c9533c49e1a3949d81a1e52ad06b1e5ea8a8ad49d034e5154a9156796728a81a228abccd712aad12981a5ae543ae47a8574a8e513af560883a07295690b40d1528a40cf68ac4572a5)
(k 6 11 0x4245287294aa35c8a34bdeb0b13a2aa9d5684aae421c9528e2ead8692f45e0e15a2e4ad93a430d16e5289d4345d2555b0916e49c1e76296b712aa513745e12ad222b97982e65b2f4861719))
(br 140
(br 70
(k 7 11 0x51bd4449612971152abc2555e2957622c45b1c52aee5e10e4f9ae8b1e6c713ebb22a27d0e3cd2aafa5ae411f43696af4388fa0e44abd2a35c7f9278399f0d51ab446e4631c988af31e473346e1614ac72bcbb09c8c75dcc52691c6c52a47277f8aace5278389cc2c9cc8c6395e5f2469790da3a2e2ab1)
(k 7 9 0x20f4b27ca5acc24f3d1ff2113e3fcf74b578ff5da94998ff4364e27c1665157a1e962cd0d908b310e27ccf8bc3546ad065868bb49dfe49d1e27251d2c91842c355583ccc9ca9a51c9d3a24c329ea9d13b49a558eb1))
(k 7 11 0xb911586ac4869071155899e3608b27a675c83a99d5a87057458ceb18189c8f24aae58e9b112136e5868f522b0d5889090349e1aff56a8c569724aa1612b558388d946ad255217f90b0f396a4248672ff7a84a9211ed5a61091439fe50cf727868b115d0d1394aae62aaf))))))))
(br 114
(br 95
(br 125
(k 6 9 0xab039aac9387d1ca389393cec4cc50bad0e1769f938a34bcbc49e3221c9714d2150f2786c8c2ecc654ce69191b51851cc493a5d2717)
(br 132
(k 7 10 0x10d2541ce5e525253e825ceb4f883ccd273dceca18b721c43d36672f8682dec67324c93ccc46d25a49f4518c699a364ce1a49d56858ea849794110d8394da0ced2622e9dc353e13339c1c9da5e94a5c99bad6e225561266546493a564a49f99d549da6a97a859ead)
(br 134
(br 139
(k 6 8 0x12743c4c61f4321f231828a89728c4ba1e474b0e6518a1498935dc6c12b3d8c8cf306c2284a928c2153e791264693ebb98857da48a99e60d865333)
(k 7 12 0x5bcec4be5a4be2a2de1f230ab19e55a54a11769f24e4e8785b9cc93476361929125448ab4759565b91b2bc8b64aa48787b4c6de808878aa86472516e678cf2de522a4a127c9395522e0e2858e93091398ad0f64c4d2a945ade762a449cf643a849f28e5e106a916e9b31c4396e2dc8756887508b754a2c43abc31d1a67a8e4733))
(br 128
(k 6 9 0x1744f9b4a6a1446d1148c97a47332631746aa4ad13b2372f409261ec879188acac8ca2b331aa63c8c4ce5e454a991c6cde1aaae8d5a2a349a86fa2ab62ea1)
(k 7 11 0x31d1699d1c9885cadd173b17255c8c1ce868d89f24d731715a7d16e4ad1b49856ade4623b1b1724a95b21454de2472123693c75153e8c10fa9523a2ab3746cfaa91aa505553eab456a3aa1928399471b8b9311422567a5555b1907d5c86ad555b2127a22ca3354c797c566707)))))
(br 81
(br 125
(k 7 10 0x11b51c3b92e6b947236819fc52ccd0f2f0be51dd61af1b40d5610d569732f23440d562b5195cd050f2328e51d23b184f99c7710a4494a8799c2ca78972941bd76c1a5852a4c52aee365053d25aa5a8b0d2b613ebba5c65d717)
(br 85
(k 6 10 0x4244ca4a454cf84c6ca382b68f2596892d1e822646099e8ac944e95b099bc2c46e022cead818418ee1e4bec52548aa24a14c9014349ca370b18a429124ac564b23)
(br 145
(k 6 10 0x21c56b3c3fa162c70b3790d2b59e970b92bd024750d4c84ec1c568fa3a89d2b65f011192b65f0d132454fb0b43a844b95257483cce062b4d520ec7a0857c3486b1e2a8d)
(k 7 12 0x97b1d4115a85c5c41e2a41d9e424ac95b0d8b8aca2a84a1c8390d4955a6f85819e9b2b4fa4c8ad37c2e5aa111b4f86b9aa83ccd1b6783790975c1e5e09356c2421a50cceae15ad5a7a6e3543aa965e4cd21a39be1612e37d5c50a122534b86bac6089f3554a35d0d4693141ccf50cce2f19))))
(br 74
(br 85
(k 7 11 0x1154851b14303121a695b0f0af31e2a43e4248d2186a6446d238681762aaf21a2b3154869ac78582bc909dcc7a6bcc143594869b0b0ee42cd563c8e1f2510b90839c364e46442ce6286f34bc861e8d91981bec9ba4e878c79d90385840c73a6cdd3b4f6de0c7a6c94a0c3c49d2e1ed8f3b25694a4292c2e86276a0b1d2709)
(br 125
(k 7 10 0x1721274156bcc5c88d27c935688d57c5c5794387c2c858a5798ae93ac54940af27799273ae5f3d59832d6499a3693a4c4b94139a955b09093a8eb33284584fc9e76b32be7a0d537d543550e6512e3da345991775a4d5b0d12e13e4bc344f9269d5c8eb1d6932162ba5d5a51c6aa5c51cae49c9d6642d171273394b8bbcd5f19)
(br 100
(k 6 8 0x67a1642d174b9cc8f2a427b1b83a161323ec45198195d53449e5e79cf6120e643c6c9293b84c9c84c0e1ab3)
(br 135
(k 7 9 0x1e68ca347ad34a914da0a1621a976a90b21ad5505263554d29b414fae446890a349711a4c9ce1635488a3290a528d7989d3550d4fabc2949f9ba52485196a89327e1a1432ba9490a32a0a7d2e22e8d9416ac84aac65292468bc351aad)
(br 140
(k 7 10 0x276184c745a3481cf48b8a545886a2d42b91266aa4a2961219e439ab231d72f45acc43a164f9aa13a9ea1b1742d2e43542434458a2c362f4b46abc348eb8f90324ceb59875cec8b868616a90d10d8babc1861a8b46884cec3ae5e2950d91a2d2ead)
(k 6 11 0x1070b337c2c5660f0d0995994b092228a90307baec45154351621b291e4a53562e2aa9ec850b14a569726ac0e822a4889ea25c8b86ab442d11456aa7a8a1c561aaf468b931c83c354323))))))
(br 67
(br 125
(k 7 12 0x1e67346d030932252314139a963614a4e9cc7f939194360624d233cc465e74b40d2eb912f398fe0ff2f75886a848486d8ca1a9193850c25194360622486a64b921aa14bacc0e6a525eb348e3612652966730a15990d919fe4e4652907f59cbd238188520d0303fa865eb31538ba4dd623e85c250143491a2c80a3286a852ead13347ea685a2e4352523f3991893c650945de6af)
(br 100
(k 7 10 0x8ca4a93a2f4b23249ceb15f339b9114653a8dc1c15e4d2949d8c9174d52f1f5421333d05bcf60e4bdd69d62c24a5a4e1ccab25e48ace361cc91a2eaf99c343ea12276321b48d1f5ea132b32662749997ade1b03)
(br 85
(k 6 9 0x42c85c6c42d4a5095b03086b1e460912868e9bb1e1642e372528215b030ad8dc2e6e15a50bce4f09)
(br 80
(k 7 11 0x1474cc8bc348da2e24ef32671723692c2e13370c793a068a88ac961b2313a26719868fa24639c6c84a0eeb11939ccc83c0d6e25c425d6633cc7321286c0d5a1093ac343f8e64b91b45ab423681c8cfe4592e7d59cbc11637ab63215a2b517198181cd5a59cbd170b94b95e5c43d2747d63c8e0216e9d14a9a92f9bab612206b7116b31254b5d699c5ca68ad4ce5e1ed2f92c8e1b4b)
(k 7 11 0x15ea52129d10d99a4e48dd681891c9e4213aeb1cc8fabe96ad0671cc7f22d5a10d8b9e74b0b28f89d6294b86c8d5e8d0b74e94a45d7245c4bd6f0922d5a45cf309963c2e5a0f30d10d97a2c4b5158092752e0e858b981d3c18a9d2e488c3697170ca638839f4a5a06ad5cd064697)))))
(br 144
(br 60
(k 7 11 0x11b4344bd8a21a628fb0f212868fa62a5d3ab713e1f70d3d44352e63b15324244993efb4eacc4944bbed823d53242444bed3a08d87d041cd8e53d434bc2d8aab13e978fb4653d44860c3deaa5141283238394145e165590b13f1714348cab4b9364f87d49d061e24cab29a9790f85a5c29582a6a7df6b9)
(br 39
(k 7 11 0x126ad1269d2645689d35632a510b578ad49bec1e6b70fa935c8931179187d26e1eb74e8505e64a646b710f9d90fa1a4d5a3cc49a16b321e3ad8ab726e868aac3daaad2ed3231c9d27a4450b969f46aab4a19e6b952a5c224c518a3ec35321e6891313e93362add3a13a8952b24428899284bab46798a5690f465129d15aa58491b7d842e1a652be91a16c50f348cfead21642d9296a2532ab)
(br 53
(k 7 12 0xa52748d21616e9d29632274d5434af2e44cadc5ca96469709f5c84652eb9528a527d5efb09925d6643432839c1d8a9d5b9093ed0d5d8992949d57b24a09235784ecff378d98e434505199d9e70921a8ca4679bee4eab)
(k 7 11 0x7349cbb064adcaf318fb5da64468b92ccaf7d9929d09d35506648f50d51cd5ead46a943b8d7212b70a53b93b0f19f273983bc3c849f7273f89d2655e2949d18a1961a9963aac4693a27a655055a3ed7216eb30b93796ef31b857a347da7a869ea9d1f6a0ae4849f63ecf621eb723682ad9491721ac91262e5e6fb5d88325a3567a7d05ba1673216ab35682ad232a0ae54a97))))
(br 60
(br 158
(k 7 12 0x9f4884f926fb4e90d24f091032b89f93bec47e76979e691a5d32b3031612c94c909212974eadca7a828bae45d9663ecbb448b72128daec2bb04d53e91741d035ca944047dc344498b099391527691c9c738d86098afb18b0921a80a6606ab)
(br 151
(k 7 9 0xf54b9f422a85a5d4a3cd034fae4869921f4fb5c863a24b925a7d528808a58ccb48cc3542bb05da070d4c881c353a22aeb2ec1be327340d42296759cc86c8d034badc1f64a8490341dea20693a661a49c27e4e577d87f24e7b22c96a1a995088aa5a7989bc550d37a64368b9354fa4ea7c86a1281add2eb3)
(k 7 11 0x9731c31d364bbd41bd2e26c8b9e69752ae4233013d4a9a12a16789779aec638de49cc70de97798d527484a849967acc20eeb1114e93b86a5d663ac8aa068b0d6388f6975c8a508894b278c95c975da7c40c732b9ae21a48e02990c593c252e3d51121e8d8a6d052591c0448d330d63aac1f606839258884eb16122129d8c892c8c8ba769f22a8f899819760f7237590945d2f5313622f1950b561ab7)))
(br 151
(br 46
(k 6 9 0x1325291e59bec0f667c34a55d87f1d63ee4e8f59845c34848bb86a6484a069d5bb2424e81ca55a1bc99598ad5d896a7a7d27a7aa5a8cae41ed7239ab54a296759ccb322b2340d6e97)
(k 7 10 0xbb08d27ca55dbec7a9525984fc5d764341d6c5848bb86a6475a756ec908f11ebb8b88c9f6bb132b3938325233face0e2958e23283bac8caecc75ba841d641d09a5adce61d6b7096c05155ca96462a4bb2e5e621a7527cb7176995985c94b232524261ac913d86bee0697))
(k 7 12 0x5d35512a522e1265ba74a58c8354de5495e991524e932b70fa5ca9646970a55d89da2e9f57bec22aa5abe460e7378d891cde0620286a64919e6fb18b0993aac16e57ccc2a62f1b8686796f1f16f1b15e52c5e123ac48d5e4bd2c45d5f3307f4fc6e0ec9))))))))
(br 106
(br 125
(br 95
(k 6 10 0x1472d02b4a38c99e8e43497c652f33056a5cb1a8e3212f2d09f4b9e61b271463fd2393c6c31850e8eab39839d1d2725d270f)
(br 88
(k 6 9 0xad49416c4388f27e4eeb4e89d2b54645c99a0687d1d171924e51e0687891c0c8bc3d1633d2f1232345e370d)
(br 86
(k 7 12 0x13a15d169711f88a4a8c929466ea0ae9745852de311126559121333da5cd3194e893a4cab27e369521a8888ca5e66434a5a7a22e5e8fc4452e2e2cd3397c65d608b97c451913b1f8190d3ccff0b33ae1b2d2329d939352448b2a67f9fe36870ff9b8ab93893aacee4651b3ac8dbfd172327fc9d3e2228ccd499a3681a4ea5127a3a16b32224d6323fe1aeb2168b8f152e36f94390b22e85cb52ea3)
(k 7 11 0x439cc40e7a7f21e9723693a8c1e6979692f43497c649cc5dd623280c7c86cbc435013f8a3254ce4bc8e064049f8d85293b194044fc364eb30a921e97112a396881a5c49e6a7924e8da1c46cfaa38082552e25cdb4d059cbd2e0eb409d5472d8c8a343c51897a66794ba7e1ab9))))
(br 69
(br 135
(k 7 13 0xde49ab449adc54849bc48d5643e95341569745298a4348da58629213ea956e445194a53513f0d097455034fc8572790a521a975686f3cc7aa1a935c8928a58cbcd5e951159288394b4114a2fcc5ea86841d15a3a7c2ebccb7296321213ebd4a3a763b9730d3c84a8ef2520e91bd447c65e215a8ec6486ae542b1286718a13d8638ef47498a3a9f1710749ced3e2c4ad90d8cab56ebf)
(br 95
(k 7 11 0x11d20c9f20e918f941d23a5ab4889177f93b45c51e96b1c8e1b2d1fe15a41d2e0ef1117a1a560af80d2d6391c5433ce633d467191d404ad33cb7918cf20f2949c6c10b1d13e6d22e8aa35725691713e438f691a14972471550898a2a67c5c1bd8e4b96f238687aa2a8d13e95a034d262aa9153ecf450919486aaad28e2b5478c9639186f13e85aac360f33)
(br 120
(k 7 11 0x51c5bcf495b1511075ab6228a8b78dbfc19ef5465625992311143d1d5a48c7a98a56cbc8e89d8cccd6f031d64ee964ee364bd3b24c9da0ec65992f81895d34418c548cf64612a48cfa50ac44eade661d72125e516470311a9ea328894748e4b4b24a48e7b1b2762de5e91ccd5b07)
(br 140
(k 7 11 0x8189f9889f86ae48393381899bad0386ab419eb327ab7528952cc27cb799c355a29642c853908586ccd152670358a0c99912598955289f40491a2e99bcd0d5c890c1d0310eb308722e919be670d56a5c7fa468b9334e51520e43867a3c0d621334391557a3458a752d13f0d146ada591519eb31e64fae44bab65ea1)
(k 7 11 0x56c5c8abfc8b843966ad97c3415af9434f38ba5c5c95a638a320e88a1a9512aa90a36291786c555e0af0308d4345757c5c80a3a436664750d81c1c28e2ac75086f1524eadc80a942e4b7aa8ad52cbc418f52e5e6294529755b21056c860e81a2286a542430740d157990d14f2bc9ba5a7b150f65996f03809e52f23)))))
(br 76
(br 87
(k 7 11 0x1f292a544b892a54877890b50d7ead0f39691b7f8bf3c60e4e45fcb6163cc1ed6225c7b5f92b431c679a3e1ef524e8d8468772ce7a7928e4623e1e4cc455274ccda6b5fc048ba164b55618c8aa8ce30f7335f8ab45e1e15a4ad753307b8789993593d848ad66027991c3480a4a8a822e8798d7ef99687f102bf28e3a49c3cc8c96a1e93a2a45647252d2b092d23e931707b9a8bf21e4fd2d0291cce1aa1)
(br 150
(k 6 8 0x8790f4b94621b21216a363aac25e2e31e1612e9f86acc3b8fe4b89743ab41430f3f891c343fa858e43cad4b88ea8426bd425ccf3ac3546bf)
(br 141
(k 6 9 0xad3f94628e46a116249c3c41e4a41dea5096620f3d2472556bc42d94628c793f851a7c80a1a7f939434c49a90ac5434ee4743cc350163aac216e324cfe26cab24d8e1fe86a7d1d14286c0546bf)
(k 7 11 0x11ea915223e4e4396c731622c5564344686350c3d7e7f10ea3083c850f4069a28c78afe3a142bf86b1c314838b381a1ef590a2a45499c2c63c1c2857e55c3e4a25c27b2381a1e4f64eab14650afe021672312390a064549148e4eab04ba7e429989f2470193afc4993b27691d65624ed2355c3e1a792061272425f81aac15b0390a3a80a5e461317aac4558ab27c977ac861e10349d66f507190ab5e29d))))
(br 139
(br 87
(k 7 11 0x950f25890d4aa0c3150d8783cb1452ab65a9712a4b92d434952c50643456a8e93cb50e51a8425ca143afc21ab11ea86a544353d4ac650623a56c8421a3f3d16e4353e56d2c5292a56a7af34b88728c7aa7a4f61a95468952b448ac57e6111f12b0f4197e2dc9f1e6874b88098457079254a39189587b149ea924469658443d2e8f0d0f2438529d7194f50d4ac7d1a53)
(k 7 12 0x2fc508ad5fc6c3c9625f83c93ab1478b11625f96d3f0f0ad2cd3a4689f87851d39719668723c96a7d42eb13a5890b4355a25aad468339025886756b3c86a2a968ff8ca1c4b6327192d10f1b569bd4211d5088956cb42b4de2b59e4fc6d7ea31d62b6322b4958790d14352d3d938b72fe670115d5cbcd0f3c85096e49d671916f0f4e82e5528d21cb70a33794b5ba3c86a1e799e4798a156a965a97))
(br 146
(br 87
(k 6 11 0xbf21ab12a441a9458845506ab2dc873298a2fd5a9110f7993e48cf955a544f91e2ad525688091eab52856bc432aacbf4887993e3cc3cbf13e91bc41de467caad2a61)
(br 150
(k 6 11 0x10f3ccf248b1ca355a94398859fd9e28f0d17f0b51a848da1e3cd21638ab51aa421cbf4892f4ed4748d0b4450f3f848d230d0f933cab9d6aa52c2d46ad)
(br 141
(k 6 9 0x5490f58923122b756bc42b4fe166589fc953e91d40443ab546a108954880a254631c7321d22224911e2ad284fe115acc34f2ab12a1f50d488949f50d56863a8c4a9f542bf)
(k 7 10 0x999e2a31e64366678b1c5f95679c9c5bbac18e9548556575630f0e62a5d62c483a4e87a84fe2c4535e2a929478a4ea163885a46a115a50c654628c4a91558c3c42d464550f3ea8456849a555258946f112a43cfa43d5a1cca350afcce10f4aaac4554620eb32dcfaa123255a1ea521e83a1a0fb0f21aa38a90778ac4f363))))
(br 62
(br 160
(k 7 11 0x47d33202999d72315312f6751d4f91c0c9d9e62de470f0b18787897e4bc1c7aaab0f9085fa7c81ade3a1e7312473d8ad8c1ea9ec1c7ac3e428084f9e73d10f5b967018a9e42b5f2809019e89f24cb78e8f12fe2b1b)
(br 153
(k 6 9 0x45456c3433d46106c75b88aa949d1e52f2312a1ea1e61a9327d630f1074a51d7a89f4752956bc43c652908f51466392f1d85898c761e4c53d8a8a324626c6c949e61abf)
(k 7 10 0x8dc751507f8d8b38191d4558e24ecf1bd155188e95b2109d1e67b034552f23216938798a8f54749ec5636bf09f22a8ea844453e9d598919671b31ca313d8ec0d62217554451d06f21e372956bc45696e4a893589554a450cc57e2ab214a4f30f)))
(br 153
(br 55
(k 7 12 0x10d43c52952c7246a30bf808f348e0e2c456962f1464bf85849ac61e1064d92e234a151c8c4ac3c9e8b18e8cf1429756c66ea670c518b4d3684050f4bae51a41d019e8914044b9d69f43c67887a5d7258d8e1a7910d678c797856c6456bc50f85829ea163a8e471b06392f238685f8a956a8cc71721b55a9785a1f2d)
(k 6 10 0x9327c3d50d588af28cad8ca0c5682169552c641e4f72357a342556256bc447572568f22e486ab65a27cb720e80c8d1f172569194abcd5e9713e24c83a5457c3562126590f649c355abf))
(k 7 10 0x1478fc0c75903a7c8c4860e45606254b1878ff9589b25c4d947471427f91d8c1d7079083cd2f4b27aeb8a8f5247012c4a1818529625c9b48d879e431dfe87cb45990155901978878ad80d3c56a03590d6404ff630c7808b787d6e463c4bf25a2fd1a21ca356a85ff1b))))))))
(br 98
(br 81
(br 85
(k 7 10 0xfb1f627e13030969deae6392518f2da39094b66f0b2224364a4b54184892c3515504fba390127c8095a4fc24fb7fc9c1f3414f9ae4049bc2e4a0858e95b41848ad1aeff7dc6c18e830a097cf93bc044b50135b5d321ae8d42c80d048dbe5f64b50135cad4764b23)
(br 120
(k 7 10 0x42c35df637bfc6b911569071e4569fc6b95b33918eb0fb1bd5a7f7f856c6c56cccc785a1c8394346cfb7f84552d999bcfb85a4c7f9334960e49d2f86a2a25efb888998fb1511599cb6163fc49a227fa36369f)
(br 125
(k 6 10 0x23613b094450f2f11143c8c49972235014ec5c2b50e21c9d2e65b0b09315a872789f1bc9348c3486a1208d609d70d4465a48ceb3e6421771727ad78d846a4c60a7e4eff)
(k 7 11 0x4393ee38489f2b456a361b17075638a54be824bc4994a2955b5784a2e2c6236c2569bc56a4c2c9ea56a96670b02e9fe3e66aad24e12212ad379324bc38d0e498ad86c5c2b4df0b1158b897bae124cbfe5aa1060b1d2e2e54a202b910b96a1ac71722755aa14386b9230d274c710135cfe42d0e37bfd1b23))))
(br 74
(br 85
(k 6 11 0xa6c9424ef35792f3d15e2bc9d7984e51b859cc8abcc57a37236b9935910d6390b4355e21ac74c8294f93b9cc44512af25df6494879c69d4344ba4e17497a09933d84d0c4550d4258e93)
(k 7 11 0x13f0f3ec38c8bc3e2a45c6bc8e7a9713e1f6f1888971264790b4bc3c1392ca2d1aa112e9f8a8d743c4ba7e1ab912740c4ea4a8923646e823ccf5f624c81a369f78888a1283c9492a2225c4ba3c7384cf445e4e49d1b22e7a25e0f0d64acc9288ac2e9a1e6fb9e95511242d2efb13a86a844ea1af143886a5c4352efb21aa121af14f8f10ff7dc449e9c67fc34246f3458869fe15de72321b0f8bc551aaf))
(br 144
(br 85
(br 76
(k 6 10 0xb716e1822f9de1e9396c40d1b5b8a53e4c13b9cc304899b9473b893939fcafa7691a1627d825aca55561296885b24d73ca5c2131daa91da091a3fd0b9690f21ad74acf2c7)
(k 7 11 0x85b1c4b9823cc3c2bd124292618f0b52c9421d2e4287923a4ecff46e7b414b51242c8ea5a892cc96b053a27464cf4638772261f2d12ead52c2440d0f49cd739881cdc7fa47273f88308d224a5b190ba19cd5e21b270e70f40d2efb))
(br 79
(k 6 8 0x42c4b97220d5e3fd76fb2064b89d2255e1c7173fd76c9045a35721ecff4e95e5dbc41fc8b13a46abde222cb322e7fabd9222f4342c789733338d2e87)
(br 82
(k 7 9 0x25f0942c20cad5790b22285b5c94ab52f2312e20e2e2bc37a5e1612e41d048abe56e27685a5c8d2827ca167949c3c7fa1e11a43abc97568af25e85a5dae42ca1c5cff5dbec5d87f9ec92c2d5e45d2e49612c9)
(br 78
(k 6 9 0x105927b25e85a1c7891742d2e64a4c35d0e3c425e170f3ed26b912345d1a246fb3d91748ce343abc3ecf149acc2b51d43d2e1ed2f789092127b2223bcbc40d0a84c7592b7)
(br 76
(k 6 8 0x22c498d77daec4988b4b61a71a5c648ad4752d25e85c352e4752d63acc3e4f21e463a1b2d4b94109786cbc458978491b42c7592b7)
(k 7 11 0xff44bec5d90a1bc8d45bc4758fe22516c9096c2d768e91d4090b25b1d216c94490f3e51d21c459f68ba0485a2e43a355e0be399926f1f69188b1e286cece3649ec84a1638e2e931e2719097595e3c484d0478a833d2eadc8887dacc86cce5e1172991832ca4e38b93385a1d5a97))))))
(br 67
(br 165
(br 125
(k 5 9 0x88a1a970fe22284a1b2f45d2ead12d11f41cdd277fa2e45de6af1163f8f30af175788fd4d2eb3)
(br 120
(k 5 6 0x35c9f3fd11048ab64a2b6670d13e4e9334595f07)
(br 100
(k 7 9 0x41c99846ab65a4b5258d92d15e56c964f0111736a6b1122e929252664e167178d845ab491a0eaf99c344946144459c9e5a2748892593ab66a2b456acd07868a51114e95a529b48bc3427d418bcd67b09)
(k 7 10 0x16c5318e2e45516af1094365e445398b88abe42b53a10b152232d5cc04404d73cc36469711a4b50711b96ab60224e5ccb457a362a41c46a4ead8682bc7f79c9e12a1057c8d272031b9284bc7c569ae80c6c285fe79c9e12ab))))
(br 158
(k 7 12 0x11f1f686cb422e47150f38a91715a57966fb868fb156e31f655bce132710d3c4fb48d164545b95b0d12f45d5b094b8f91f31543464c255f3308aa1a84a45661230d11a3c48d48c5464c255e193095287dc346492f0956bac4e5f60452355e59a44d72a67fa7c839fe86ab5e22b4d75587dc3486c7c45e1a3c5f73509d2b4a536c25931b)
(br 151
(k 6 11 0x789929b9f648cfb458e32ccff1b084bece7270f13256e325663c464c255aeb14f3e4a5224e350b1c426c61f6739390925ab3212ad7583261ab722a8690d80ae47893a42d093992986ab66697)
(k 7 12 0x92c8e1a85cb491a4b150f9719373c450455c968e425259bcb61621b2d13245c5646c720e8f91554cfb8b90d048c350157c5646eb15a3e62e4960e1e6af1eac7858324e72506d4bcb61242c971c65c98f233c62b330ab42ce64d672434639432329eab8a87dc7d3578c6c888c9236fb48e0213a46cf356cd42936379cb6124254712e7dc5c2b5f64cc8e1b27))))
(br 151
(br 60
(k 6 11 0x4365abb18e40c45d1599a06456466f202849018a909969ed2ea50436026f4b884a1a9910d37a5d92b3059c349d648e321a96a127b5085dc5509404f9084d2d034cd9280c352eb7)
(k 7 10 0x24ebb4fbec2ed3ef10eb4e87f598b75db244584fc5c37b1d764749d1ccbb31d6ea117213a86a65662466f11599a46426067b5284eae44b61a78aec4ea953e3ac8ea1b3314b235ba5c7d85ba75e222cb32b457516a5086a1281a2d6e9d6488493a639768f0fb6b98e8b509092126f02530d84b255a20303203233254a7b1e24053a21ac984add2e5d))
(br 158
(br 60
(k 7 10 0xaf6492f172062be0ef112e788d73cd57150b74e8ab2e92922f535054a2bc4e92eb72942955e8192eab368f3324578ee9392eab9ac2422ec935d3a4c82bd3ac9246d73d85ba44848ab7da746b96e5997699a987fa2eaf1f6ab46c3426566578fb52884abd56f9)
(k 7 11 0x2122ed398b8992dc6ba9646970f33fc869fe9f5d841a7d5efb1262756e4cd2746d3ef1133212eb46d3a3ad1b5991b12e4b51b424ff4f91b4254b175d84fa448888b9b612a524625d114762e1a6129d57b2448d5e4de061933735e364341fcaf4fbfc7f8992949d79c264eab))
(k 7 11 0x4b5069923c39abc4cbcc43cff6387ca948ba355e631f21f21f453602b991a5d4a18e86a65666f20625cc7808af8690d83896c2515798bb1f6af7f9ec125a9cb61253d2b0ff968f13feba452827f8975c897a99b62a1f495d3478c95f22e4f909d25ca625d335386adc1eb4d8792d16e4bc549aa5b0d4c893c04a0c3d0d928294af2721a96adcd710d8fa4e96a5e12ab)))))))
(br 122
(br 62
(br 95
(br 86
(k 5 7 0x25a60c9c7892371c3c25b178691b1e32d85867cb5febb14b20f3345899c2cabc5e5a41e3729)
(k 7 10 0x38cff1330d46cb71762050d3fd9ec11e29383ca7d1d8d91b43485926f126291982e38792913383a2a42c3ccee1e43e36936391b2770f14b86c5c7898f0b3fd76b12421fe8d27cb78a94d22a92d64aac860e43d1b4b5f225a45d1c99c74b724e22e668db26522770f22b171638aa362665b0b22a4b51b98bfd76a9))
(br 100
(k 6 10 0x40d0f46c87c9485cb49483f92e4cd170d22e13d4a41e527fc6d0ead20687854cf636b7078c1c25e5ea5c364e07998c3529818a5a7b0742c81a174f0ce39c5e36b311b8b84bc5d3d11b4fc34f2bb)
(br 120
(k 7 9 0x2642ecf6534998584caedfe4faa425f0748c83bfe4242cff2169327d4646c71a8f0312f2943ab443d164946ba8e4640c8dc2d6623b0b4359e46c9ec845554999c34a688d98e93258394d494ac904929662ab1)
(k 7 13 0x35dfea304b59e504feff51ab48aa1a38c99cbcf38b88b886ab4c199a8c5995a4a4c752cbe162744e91796ab47903e45790a2b3738d8256a9646970935d879a2e975289d5b830576ad12e8d98ea52e8bb3c8a0b052a3050d18233b8c49b1c8e88ea468ba176949e6290a74478ce2ee3645a341c663d74aebe66218e71d764256491a2f31869e5630f))))
(br 76
(br 135
(k 7 13 0x1e6af0aeab0f12756e235762dcaf0939b9e271a5e862ecaf2b6aaab48e1833b48e1a2ac49ced170c7236bc8443445b5d5a6088f15685b5d0d57a544aa3a1e23ca161a46c8b5691748d1d0d755983350f683983210f3314e841e427c94335c8fa4c748bc351511e3f9165dcc51ab10853b935568e29889328698bc44c51a117234d55ae3238a1a674712699cec99c8c456b2988c1a4c5e1abf)
(br 120
(k 7 12 0x2ec57a365dc544f48d1312cd3e48dae9d2b6422c5471565b85ba759f43262a98ec0c1b48d274d624b23598a9276630708d8a8b12fe3a15e5dd04569773396c2c2b65e85a4640c3c8974ec9ed60a3a2ec2b115590ab46baee670d)
(br 100
(k 6 10 0xf38ba16af10d8baec22e9771a0e858af14b8baee1b3315d2bc96bfe2e1e4c12be0e21c5dafd3186c9c86a3b03059c955a404ffa688d2026d9e8bf8e823ce64f6965dc5e1a2ecad25e85a965b1b)
(br 95
(k 6 9 0x8138c839ff2115e305fe204ff83c9c4a8ab38c5d95eff46c547f8ff56cb45188da18f25dc6c3288b0bea325caf4692a25d2712e7c98296c5d7649c91c851b2663188bbe4cf5dcb55b0d)
(k 7 10 0xb123a489aea312a0ef27454a9aa9178691b435aeaf0654e89d2b54a2ccf24551726f0b2662ee2f0d96a5c42d5e51a422469713785a561ac4b96f4b91abe2a15e3c857d05ff1523a9d87991a5b0d93851c2c9396e28daf23262599ae42cad92cb636242792634f06b28d3a25cca46897404f32306d60d0606ab)))))
(br 69
(br 135
(k 7 12 0x5ca945493a2dc499755a31d1b1433cae54a282b915a5d46c84568a92b51a11af315a46c5d4a1aead49a5445c83ced261528d1c6ad13b56ae53e13b39ab56ebf14a4652a2e48d9c65c91e7897e3a12691ae4e31079d94391bc55a3c53a4ec6391524e8e91ccd1786863ced2311999a8231e62f323a86c5d1ab1)
(br 120
(k 6 11 0x8799c8c4a51d678cf19eb715a979794725cb728e6490d56a1e470319ea3827d7e5495b3321b039791b9d90d11a86ac4a927459a1aad91c1c8a8af9185bc8e0648e36ff)
(br 95
(k 7 12 0x4349520e91a3483a46ad24621aad8bcb445e8616f4b91c545c8b92b62e2a4c95845897485304ad22e4b8ad43c8e1a091ca5525ca34ad0ad9181ee4697ab6ab0d83ccc4f8ff63a0e48c932b56e27cc92b449aee2f1b)
(br 100
(k 5 7 0x22eff0af2b62f0d1c62bc91ab61b3325e869fe11b4b8bc6c294ad4390d4a856c365f03)
(k 7 12 0x2964766679c5c4550d99a3643606455034357246caac0d0d568ff0b30745ca910e8bc548bc355e3cca92069d21a81ab4405727909d2b52183a2a4a606a54bc8c918cf2de962945293a56a7e42137033fc99c5d6215a5d9035895f471fe2c66286d5c2c4a5505fec70a556b5c2b666578cf29577174692345c266b980cbd2f19)))))
(br 55
(br 153
(br 86
(k 6 9 0x20e9199c64b0425e1687cb45f90e41d46087ba99c51a1f2d21ec12cd54278873984f18267d5d463052e45ccf25d770d0c14d8b1498b15d896ca4f112f96c352ed7)
(k 7 10 0x51b043052a86844aec434f245d0d4aa5d3e25546b90c94286392e9528c519763398ebf46aa418e6ba4c43dc678a7e3a21e9f24e1a2fc6bcf50d4a87c99ebb15235d26c70a326c872c88726e6233dae6746ac4469766397223287aec8c95587ae4f21472343cc98d90f26d821014ba1eb914628d364bb0487967858c76baee5aa5))
(br 139
(k 6 8 0x4852d28c518c115a79cb52f4b17e2ec5da4cb364c6c35d5a304b946d4a1765ca94f212ead4a89338d630f)
(k 7 11 0x13b207230b1819238a9232470790835d5a9520e8a89523d0ab187d8c29707908a32ee2a25659956a511ab18184aaac95a4690ae426c9346ac61e790a58a851d5e1687cb441e4242d238a93d1566d242ad8189523238e42ad4b61ec124625b0b5d90742d8e2ad3b10141cff231599b8d7a7aaf0b8d8a52b4529e48e95ab115656a561f25)))
(br 48
(br 139
(k 7 10 0x1749e8d727d0f86b046096251a1413752e373d112438c12bd1f2d64860cf52d4ba942a4a55d85da1f7510e47c6d622544191e491fe918bf649c55e8d21a878a327c4a946af469924b494d0c2349f24e924b6b294c357e4cc94a42af3049494a79cb52ead)
(br 153
(k 7 11 0x2fc9386946b905dc353e2370d49ac427d5e0f30f21ebfa69239e88727c5fa1e9386a542fc8717f0d578c728c91a543da9abf5485d9ae87d644d90f4714621a6bdd54d57c8c2547163a4d628d0954689b2bc64a5de62fc21abf64a5cf62529741d031365192d4bc359e12cc94f8c943c46e0ebf24296a5d26ad087aec4aabc3d8e6ad4689f2bc876484a9748521f4d12ac113642d732d12f96a5290ab52ea5)
(k 5 7 0x8eac451d7e87a5442d2727b1b43d92a51295997e6492341de2ad)))
(br 41
(br 139
(k 7 12 0x5293ad729649d630d096ab54633ca55d92d35c35d4791c355e8d2365d84fa9443a355ec908d95a9327d7623424e1aad5184352a870a3c8d3386a355ebf052b8d0d418bb498c12bcbf4fc3c5c9c64e94114557a3494ab51d15a2b54b2d0a53c95e4ea5a6bb3896a9452b049d988ad2969d5993352c790af46aee1a97)
(k 6 11 0x1e264aa449d1b8eac455b041930742d0fb3a62236c959a5446d2b0c796a4e8dc0451c2d5646d2d6484a8c73ccc4d787a94878f12ad662adaead))
(k 7 9 0xb313f1b16e2368696d3f0f03ca5aa5418c92fc3586b33d7e8d4faec08786a557e27aa56488ea2b4320e49e468ac344a962d746abc568bb25aad468cf24e7fa7d7ea326687886ae45ca94f223459ab44a95b0d57852c850d6085db243a88d2dd76ad2965a97)))))))
(br 86
(br 146
(br 120
(k 7 11 0x25f4d3ac6b90e57c8c2bd669191f4bc4993f4775c4447d2746d3b5989b8fba3a4c9d957a3a7cb77592d1173346df228caf91c343d8b775835ceeb191c3c4393e978b73989314675a669f33894a4c39adc3f947238d933267474ec5b96343c8c2476399cbd1621c25475a3a7c71add5f07)
(br 85
(k 7 11 0x10d4b4c11822aa96cecf3a699f0925a2cca533e12609cc33e425f83ed9ebf21d2221d8210e7324c43acd233fc6c1ee121ce3617e893f94a35c770ee7f918bf60c3c1de169187726e8735e3628ec133e4ea3)
(br 95
(br 134
(k 7 11 0x46c4fb0460a2c7599e4eccf8495e27d821464fb04878c199a2ca3550c23ad321f4858cfb09d6aa24ccf5dcb44991619e7f22c3dabd321cd2ac907b2e86f4287f3687f2bc733a85da36cf28d272f893cbc4399e85a467f3ea8421c93398870cf93a36933f893a46872ddd60f69929693a1d5e1ec9321cb74589933c7ca4d7665)
(k 6 9 0x2ecf925a64c244ce0e43e5218275c24f971d544989924cca426524a4bb8d885c248dbe5c67d10e4990f4265224ca38d85bbac54c1c8dbe4e6a1087759336790f9487cc5e36fb))
(br 100
(k 7 11 0x75a2c2bd322a4a54584c93649cdd1b12f4c9270d16ee327c8438ca9a471b21a7189332c9cfe1f71b21b3345834c6d0d0a5a5a4e6557901424e346d0a3ed274bc9919e3edd69310141e823da5ea539a1c26e1e3ac879d67f22cca22c7f085438fe658d8549fc598f68b8692713f1f24f0d718cf43467b5c1554a8399e11b426a6fb75a4c49e5e8b99e85acce695)
(br 80
(k 6 11 0x8b21a073a5d4c39bed5e2a67d9cc8ba470d758398b37d92367d2e361cd1b19e8ba5f0d93a1c27e3649c2ce4649c6cfe4590d1263fc6d76b110e214de33c931bc48c9e878682ebe50b1377ca4ce6a3)
(k 7 11 0x12a730eb2ecca42ce6b309327dc6868e30eb4993f0d4a83bca460a470d38d630f1262ec67ccd0f3993343e1a24d23296afc5e3621c43875a4e7f22cbb2bc34678968cf42e1291439cd0630499294cf19eb314aaf19e7592746ca9a8eeb4a87f58a4c598858d9d624e933f91642ceb48ca5a4ea557a1ccafb))))))
(br 134
(br 74
(br 170
(k 7 11 0x12f12e40d0f230fe4bd234595e9912375a421d67f33e064a61e0ae9d2bcc193bec3ad3e4399e232eb2fe6a25c678f6a910e4bbac3dafe4613b3da2d9211660afcde1cca3274839d67ca2d273321e7c9293e6a625d071264fc9e76207291d71f18283c9dff09)
(br 148
(k 5 7 0x43d170af9387f33e0687bec2a4bf24e773310f328970fe4b9c59309)
(br 49
(k 6 9 0x12f48c4595e9917e878bf276938c893bfc83ced930912148dd633e068789795952e6aa2cde362cc8dbaca2b064efb2968d92709f4197e27d934b9a91b49c46bae8b17)
(k 7 11 0x4bc4bd924666b33099cbd922a697b25199ac249d92149dfe4ce5e40c9bc6d3367bec3f833c9efb4e851c5d8217f2f21f17266874584bced3750c9dd6493a674d2664ee429391f48517bacf44de4297a2e06541b064e22f1999d1438e2e24ebf3ed0f3290f40d2764887a671713e4399eeb8ccd46f6b))))
(br 154
(br 125
(k 7 12 0x5152d758979992f216363e4b309f8bbac4ce5e8ba5e9651d3d2032f8196b4f5591034b9672f93a1c2cc97978a1214752ac937c93ea329633d763ae4e126651d52e22d1b1d667c250abf08b42696426661f28740c8c91735ec2852ee364264eb1)
(br 132
(k 7 9 0x67a5c5087749e1e1d68540cbb8cac43a8cf508cf24e3246d2755a8c466068b93340e5e2ac67b263625ea11c6ab0ca3ab264e870ee488913496b18cda17699176912a8ab21c8dbe4eb33c67a5e973292725c5593ec13ac50b3d0abf)
(k 6 10 0x43c4ec9c3253a3995e2752d4b8bf5d90324d3b4bd234587735c27a1cbf25e6092f96a5cdf330b127c8da6675a1e9617e9317e91a1cb5a0e4e116b10cf50a8c67afd0a10e9d4a52e264932c57717)))
(br 66
(br 162
(k 6 10 0x1d6b18c9e216e43a2e4624c8389e6f5fccc46d7e918c11d71d8cc5c4ea36458eb5193349d235f89348c93bfe42fb11d2fe2e12e75c766e232b129a8eafe762fc4ba0e67a865f09)
(br 170
(k 6 10 0x12f10e5bc8c94891a74c19392f90bec19e6f24d7e48d0e126fb4e88727d820bf97a766f24c5897eb716e58d0f2345ccc1d71d0974996f2923e40e52ff9b8930a15897eb799893a7cb70b799afe7709)
(k 7 11 0x524466127dd3446d0fa497e424fb90cec23287d254d3788ec656e21eb1126bf5dccc849093ee064ed47476660b79dac4a3a76bf87ca4878b705fcee324dc9da8f191265b88b37bc6436b21e24cb78caec87ca666093bfe9b211267fca5f765)))
(br 162
(br 58
(k 7 10 0x25f2312d4659e116b12fdd6216a3c660e274af25ca320e4b8f68b91ccc7592e3ad1628c8b3186792f2d5dc5c5192f33c7f8878ba5ea3508a325b2f4b9930912e13eeb33c975f9464bd27266978ff9392740c9791d550efb)
(k 7 10 0x13b14264cbc5187b16e915f8cf42c45c8d0f331462848d75891116579468d31867a357717126488910ee8d6087fa7c8d758832359e3d8b3142eb33d0efb0bb10e97379231233d90748d6f2f21d1647c4bcec21d2f2f19249c76122968b10e9715e4588724ce6630cf5faee2e22c67a5c4692642d2f4bc840f6af469264bafc7592e25e375091748d2f45a1df665))
(br 170
(br 50
(k 7 10 0x9e75a1e4ba749092197a2c67896a6e93a1ca1ca5fe23abf9dc2430475a756251c91926971563d92e91927275f8eb40c97d2c274eb2743bec6796e498bb588649eccf1bc45adc935f89d1cc84a5caf25e91a2d0f33)
(k 7 9 0xeb117032127dd2c2ce5e918ff84c9c91a5f3310f3ad3a4bd232473345ac44b6461094ba4c58e6684a5a6fab87c9d6fb7fa8c2333b48e1e9392312f83a468b21691abe6608791a2c91ccc25e467593367bee5abf))
(k 5 7 0x8da4e22c8da5ebb99d2449df621f073e6672926633c3adfea321df72d))))))
(br 95
(k 7 11 0x15d4cc80a332d11b85a0e80a128511646cde46d1785917838bb1492dd428c9928584d1417709a1893a668d9c70940543350f138c3faac7ca4ca1a7699add238784ba470f4ce161d72143c4cc9e0e12642c4992ecf32cdc5b99e32ca487a4eab12e93b8e1355)
(br 81
(k 6 10 0x41d0b19e49c246790942c6f4990945d0b4bcb41bd6246c8c4989f126a14e97319216f111b0a167c9e12ab)
(k 7 11 0x2dc5ba2c22d09a4a5d3504b99309a196625c4baae6a1942acc99ecd4559e20ab81b26928512616f0f13b234b881adde233c75a4671c1c918e34b9324ec0d92424a1a470f0994ec0d575527c848ca1e2dde2558eb43d033c53a41ceb2132740c9a879a4727aac3c81bc4fe1d71943d033c5161c68dc3c85bc5762844187b50adc35e1e78a4c24e12ab031c6d42559e29f1e250a2d0ab1)))))
(br 134
(br 74
(br 100
(k 6 10 0x7f0f667a2c971168daa433e4e8787dcc523132cf818e34baac45e121fc1950792d8c4b84fcecff0924a8bb064e125a9a1ccf24b0b16141e4a7d9fc8ba2e36424fb10f1941e06b3)
(br 135
(k 7 11 0x49cd54322a6097e759f245556455073acf949d1c1f2575f85f95e3ed82834cd3e2e431e324260eb11098388b7cafd273b08b58a8609b37ac6660653c4eeb192c8c2bd1a11938d1e4595d5655e6324d622fc3ae6b1938d3f17)
(br 107
(k 6 8 0x49509099495523ea2f2326a4ed35328f915eb10fa8bb067afb2c2888b119e49d3349aa4ca19e7cd1c459f33d3b892ac536f1)
(br 79
(k 6 10 0xb92ccc12128b8b12e5e23047724f197d91b0c19accc8d983275fbac849e21833d7d9fc445721fe93bec8a8c293afd82a31115c8fb2fd8297142424a28979ac5e32495e222e445227fcf48bc65f6af)
(br 72
(k 6 10 0x2e9cc5092e608d27ca16af1093ed1941d42b30de43865aa8657d83790e8ba0c6395571afe3221c6f2472578ac49d9f246d277d8f918f2312363a4f552468ad1e4aab)
(k 7 11 0xa32ccb91037d87587721d9f334557e78a2c465f69d20e49d15919178c899bac8b90f155f9e2af0f148d5219478c1d195988d2ad295f8fb22e679fe8b5886789b22a6f46a8c4552748cfb46a32b160843957251621431543c5d5e2ac584ca3c523838938cacc428c71f6eb4e863c8d16b1216919162467fa2d62bf125438f955abc24eeb28d9e1ec8d0458c2bf99a4e1f6591846549dd6b191b06aa83))))))
(br 66
(k 7 9 0x2127daac2028724e6625d0f8b8d77dae48793e6b899b5c9f90880a5cf197adc3ed723ed420931e263a39f5061ecab1073f98e930b975ade1e1f6789f53e1944cd357da1e789dc40ca324df68bc65aeb1)
(br 58
(k 7 11 0x7b27cb32e4b708bc456e1747dc457287078a2c45bed722aaf10cf39c6c649e291c0cc720699a5d6e1095ba5c4ba4efb59cbc45e0e3c5d613efb5c87da7c50b3d66a30ba3ad274248b8c917054d86ab339191748c3bade1e247550b33ae3293a07357d87d8cf4ccd5e2b1)
(br 50
(k 7 9 0x40d0f49c9ba1e64c845792324d62277651631d5bccc8e833e06ab648ab7fc24558ff48d5e598af127b0922eb43d62fb08347501182c98b89323aab182c984859a4501325f74507b4c8eb43867a649359849d1b9e8c1a5c2493bed5620cd743c91a1f2740cf10b33ad22878cf6bbed6335)
(k 6 11 0xb731c5c9064754264c5c5095664c24508c91ec9f21e963fd2f84bec10e3c53efb2655e464f1599093ed565c9422ccab087ac49225c8712ee32ea843d90e25c794fae48b35)))))
(br 82
(br 150
(k 7 11 0x9f2bcb725c509723ea4b4d15e4f9fe7ccdc2ae027cacc4ce027f9173cc9bbfeba2e4da15659c8cff5487f95659c0455a25f33d0c71363d89b37aec5c9668b5091918f0129a85ae52f2f1d6578af468b322c4c92245b1c49c8da5abd4231c3ce96574f992abd564045ba847d202b94ba1c57885c65061f4b94b8b918e6ba2556a3)
(br 70
(k 7 10 0xc72bd43371165788b555721c6c11e66babc8912e45ae67a133a6abe032312a45e4226658ae48898295aa8792c4888f345d829598a030f12a42cb1c8cce256362558210f4ab0421693639724bc33c2d76609be6633c52e5231c87a3bccff18ea3c8c75cbd1719)
(br 158
(k 6 9 0x1033cc71c8c22cbaff25e30479a02e32021b5e6b991a5c489090b748a03413992e5182649b010ffa09f2950d66ba255eab)
(k 7 10 0x891e41e6af44aac87c0415eab44860916834ac6442497a2e3243e4a19e8b2bd2aa1098c3d7210b87cc44266f25508a3a5e8b242979345791695217258c9012e420e954be4aa114b2123ad172f50909494a3a5697a2d2b19a69b44f92e35d8e0ceb731c8b25e464c4b917225d829526292ac492a62304b79b9c622c85a4c9f5c9e61e7d))))
(k 0 0 0x0))))))))))
(br 127
(br 99
(br 118
(br 134
(k 6 11 0x46493a070509f5bb4c49923a1aac8c9a609f5fc9e0e555192aad38a849d15aaa0c9aa8a9110a4aa128ab5c1951a51aee46b11069194d8284ad357e2468d29abf8aa06b90a2a34d34890534d3ec1)
(br 122
(k 7 13 0x9c8439473996a42a51633129690c54455628322a40d2b908b142d1596890cc44ae9635e42a522ab18caac464baa732129a1f6726bc6d4a8391b41d554ad830517683a2a11a4ac55722869f60afc4e479ade6224f1925f1546c9cc854a4c5210909f54b1546d82d3)
(br 140
(br 82
(k 6 8 0x534aa9ae6f043ae4924294948436902b90672bcc2959ca34909491e66bc85123346699c913cc5793b334cf394aaac3cd1f35ca4cbd214484891f4eccf4d13b22cc248ce52ad3)
(k 7 9 0x29c8a8caab1154689a9e4bb428526aa8d32ac48289f0db5d8aae45590a5560a2ac85448aac157241442a73352735532a7448d439c89cae44547baaac5160ce3daac79906b90710d47baaac6760b27b28c9f11a50d3eaf2861ee468aaad9a95))
(k 7 11 0xbf34d05a684fb4d4a4253991c7c4a5e282c1c8289cbf52d12b1522af12069192345507051364553ebf8f91511b49d2ba091b48d499cc160eb909f558ab4e8485aeab1216bb4d4a3c458b4c1771558afcfa1361d546f122abf5c8859623f51546e82ab1216b8d758b4c7ea2abf09f7ebc52b31))))
(br 134
(br 132
(k 7 11 0x12b15620e321e4b1254cd8784c922d510f60a2a955fd0c24455a54e609d669631912abf4188aa55a62ac8aa0e8303da65aa182734aafc3052ad39389f3e4aa9578cc548cc1d473b087508754c80f67955a6451a858a0ab3db3450cbc1de6ab14e879284870f6ab23250927aaac52a09528ca72ed7e9912a48ac5ab23)
(br 139
(k 6 10 0x4890512abf34d3ec148c12a9f609a62ee46fd1a715262545497e9352ba5fcc47ad46870f05888d5fcc6763065689820daa46d86472d)
(br 83
(br 145
(k 6 12 0x12a6a92f3c88ab557e991224aac44eaac549221365fd361e6b9491aa99315768d12b4c92a2c4f2354378f6955f860a14952869d5592f3f50306295e599589d4d97f0f0a362a445498abb35d1b5d)
(k 7 10 0x485150c1b187395a872714344e624ae0e2c48d1ecaf8a8499224fa55834b1262449328e76a1860d1c8fd2d4381c6495a4e4ac42b06070512b499150f6588f3311563cb06060d523662fd132468df2f8983b9365fcc47ca2a1e49d98d76870f))
(br 76
(k 7 9 0x554d715f2b2ec6ba020f2c596aaca69314bd4d958979e4954dc3c958d76090f4acd74044daee47050938f2d53e83cc9d1522a98c3d2abf29a989822ee4248460c9e0a305274ac8a9832112a2dcbb629aa5fcc61e2163db145fb5428d8ac11aaf9136b0c565b6b)
(k 6 9 0x2fcd717e4c52f87d0c87a5a9891513b0f97c4c2e5ea17246c54cd5fcec21eb1989052fd832b17211546a555e5188d4e9432447ecac3b97f0f5897723)))))
(br 122
(br 83
(k 7 11 0x35c87a94c524243d274e52182915535e24851544d7e7d03ccc61e44de25fbf487887898c9e42f32831355a7489a422fe2a485391e73187844c83a767243de72122e8aa067992f12a58bce1f31c5898c3c62c6487a2643de7216a9210f30f293051f290b145fa0a98aa5768d)
(br 139
(k 6 10 0x9d13b3112d52a628d0f29a852a4c3ea7c832628d9084c5e68b1154688d3ea4c4c62a7ca0d630f0fa1bd3e4b51a35d8283c142bb214a52d3e915a18b12a662bf)
(br 69
(br 174
(k 6 9 0x1e6a188395c64698b15f81f6aabf0d752b4e5f150b92dc1ac7d9c87da3a95a60933eac57f13079528a19e7311e27d588529648ad0d730f)
(k 7 10 0x8aae460a8c2630f3c5fa3e490c5487cc51a3f43e62a78cb4fab1113698d32630f42a744b549484dea59131bc899274b828792626ba361e4841f4379ae73132730f2431569a941827ccec60cad07908f31e24197e294b969ced438a841e428aa349d3f48acb62611ab91fab10d31fb132ca623f51234daea52761f41))
(br 62
(k 7 11 0xa32dc24da6c116e9d0798790f242d713eb769a940d587cc460c56ba226bf2630f7e898bf45fb065ab1049cb6369085193ea922ab17891b28c9094ab712f8a89f90a26a96988da26b10f64551b4faa57e0bb5493a830a62ecf6242a926296ac5069f0571dc3c93d4a0c23ccc5151bc7707998a5a4f58a4e1f4f)
(k 6 9 0x14b2f14b2b0ab628c54c54a6d0916293b4ac44b4c5597662c4d4b2d16244c89a254a21f314ad2afd12b57890a569f5c903226819fb2b10a5dafb2127685a2695cb54a20f21263033f498cb5628d)))))
(br 98
(br 150
(k 7 9 0x85a470120b2b44c28c9f5c89f28ce2609f410f238fa260f246cc4c18cc5c4d54210ea1112ab918d54051f529830917698915247050833c99aab8f90f35cbb44498c56261e42472754cf251aec49cf251aae0299)
(br 130
(k 7 11 0x14d5748ca0f2152490a264560e4850945e333b14641d2620c4851546907191af079d92f89d042ecda106a1668d74e89d29d178f89d8088da1e9d89cd421e8dd0483c851a0c1a5ac74136888cd493d053a58507126a520e99668b0a942ae1290b06ba2827d16e5d982992429383da74c181a9e9b2b)
(k 7 10 0x1274854f1909d22e53a363223290a9de220ef108d8b8469ec2760629a8d90a954f1966d1443c42c654e45d09368ab12f44e030f21221455c0d4f194e8ab1e31f2121ec43cf2a553c659b3520e29e32282ab3c519534da13ef13e91922e4d5418494e47d074ca844d5424652a4caad9a2471f23657455d05831341c2be424ecaf53c651b15)))
(br 102
(br 128
(k 6 9 0xa71464554ebf14eab29a418a7829569d28a1565fd052d8a87d82aa429e0a29d56a514125691a0f39828a541d27a2882c8c54d234594984a965a504a7ce44993e21d7e20c9354d4e2aa1)
(br 140
(k 7 11 0x2449d212a527214a592ec91a28918aa9c4554649883a2aa748841c8c41c1d3a710854f94e4e847d4e8d52a2450d3e24c9f09f43d15a19ed4e1bc3c8dea5106871069f579230c22c922a514e84c555695051c6d239aa0641d234544fafc27ea646aec54eb68ad05161bd0726a89033d360693a9446838cd51657c554e10f9aa8a96a72a548d078b94d29a6d0a582d249509fa6cd612a1)
(k 6 9 0xfd1e291c7c11aa778c1c84881c15095290542484d56468a90520a282fdaac8d15898fd4a5154247e8a745e0a84d260ea1)))
(br 126
(br 152
(k 7 10 0x89a9424c875290a46a8487a364ae0e42cabd1e269510378a462dc9f6997e48e0e4ac5da1634c4990ebfa3c4e827d2362561e8382fcfa2fd2b4b12b151e243cd7698bb5fd76268b13a1f54a518d5142a51528d8990f26a7ca856208d959e7233c41dc8d89c3d2a28450a342c5aa7d2264f88d87a557ea7)
(k 7 10 0x234ab41434d4a60c7d1317e69c1c2360a26abf20aa517ef98f92d26a96da422ca79abe62620b2b4a482ce60e1f23e52353a131f0a7506464e5357cc4c4e6464264e5050995c1eaaa111f2931396889cac69c7e7241e524149698291a2b1341d164149c86ba965a9ac4c2fd3e455071f1059cc1e2eb9))
(br 106
(k 7 11 0x23e5557f0912183c141325faab2d7c893c1e0a8aa84878892744aaa4b16987d2ec3ec545dac57e2352d25af9508bb12aa925aa178cc4aa92d6988b25b1729d1a58878a2a0f343a962f2d0bf459150ce37abd4e8d508a0a144a9062dcaf21d431725aa6aaa819070929d3b1915e5f88ac14fa5287d509391a650c9c2732382add3b01)
(br 130
(br 128
(k 6 8 0xa9a5e14f2f9191f2847d95d34439134ad4f4589f3e87b4ccb4958ab5281f5a73949e0e4d42a69f2d22e53ce6469d)
(br 140
(k 6 10 0x509b447c49a84da95093959219da2e294af538bb0a72ee462bb238ad54d7459031265da2a8b20657a9d1750a3450a7245ca6c25062561c61253d548b94f1f4f8c145ca7425ae9d)
(k 7 11 0xa524624284d354b1f2471302aa349d90c1c81a461cc95c0d1512d46c8e3e2342365b234562622a8d2744e6374983a8406f90a1ea53052608d9ca8211b5d4b692a511ac115d46c56262c220e5627d7e7d8f92152449a268bce45b4fa10c935b51a4ed060eb9)))
(k 7 12 0xf911a96c4d0706f22cd3aea5a234aeb4ec28fa0eb904da361e4b5561132d12a4491783a3427e3e3ce0e7d69cc424cba8983e5332d438f955c044492f508f343d2a19450e6b095765a4246b95350a2cda14f0314f4594f2109545d751b19)))))))))
(br 129
(br 83
(br 98
(br 79
(k 6 9 0x10d1219bbd42449d9ec644ea9a5290f4662a7c9829511a3f92b49ca54e983051e286833a347b21632cd)
(k 7 10 0x87a6426f3d338f51af3d3ca342acc94e8669f2ab42905325323c4c94892314d3cc84cd41433886c8d1948cf51a77055943194e919485ea304535768d15d9588d6b88cd35929d828bb324489924bd772330490a0aeb8683ad3a670f948cfed7244828469e646bb9ea04182d7828f335d421e44659aa152835e4687a32794687cc3cf30a6cacf63350f7c99d5611f4353b4d2948cc559295))
(br 120
(k 7 11 0x3e67a5892948d2a9ac7c23451d2b4198c4c3e63e15a8548c2568a9abae32cd1422155a24675ab52a25626ed1d69191f50850a3491a549d9ec1482a3215b210fd1ed2b0f98858c3d9e2ecad1766493a56cc4d70a95d8fd589f646f5)
(br 100
(k 7 10 0x2345291356bf4568ca8a92316590cc42cb3190b3d154abb425692276330520a4551a41422eaaa2a92654e88b0fe5192345d155a13148e927b33c54d4b988e39789b38cfa43e86c14ac3435dfa468a330446aa498a464c5122953148d1a8b5690d0c186cbc9cc4c48e73053e848cce15516ad12fb78ce568fa0faa9cc491a4f4986b052af5)
(br 85
(k 7 10 0x15a7f0f53f88fa7c8f9cc4b6f13e15a4ebd482162568856093af5a49444aa1a14ac1334b221a8299a852753e27c954888ca949d33466ab46790956a54e74315a5354f7a8a0c7d232264163e3d47ad0663472628f88d274ad3363343ba8a0c4c5892a89bb4919f2cd41444d215688d244855892160bd69267)
(br 80
(k 6 9 0xed075a9a5582a344ad0f29a3ad0b194fb349e9da7e845c659a4f4339174982a944f5f28694b2749ea95fa769495052f14a9f82adc3387b3f8eb1fc3b4fd4650d2da153e4ac8699b191e72343d16b1)
(k 7 11 0x1f45b962cd13a5292a58bf460885588954cc344344abf47d6090d1f562f51767a90d3d6ea09f759830d176f54c8464f54fa944f867a47514aac4868f55292ac137c148c8a499c917aa1a21e91bd55219c5507b879fd2a4643cc917aa1b232628c9ea86c3d16334256a5a4933051ea3d6926684869ef554c8c7ea1a7a891d260a66c3d7648d0f246ba99c7a90d3d61e2a70d91a2d5a8d))))))
(br 118
(br 122
(k 7 11 0x1625689cd9d4f5da1ca089d3066e505233b893b04858ff3716285c8d0e4851542c9086d8ad0467c8cce0ff415baac9199e588cf5b8750aba39396799c86a424d62e9f60846ae4c127a1f672a55dc144c51e21687558674f83e89ea727d28f3143a9576568ad176a55bb4c3b97613e43d0d3110e67a5556236870f667ca422d0f0d5690d2b497a656ec9)
(br 134
(k 7 10 0x1a655a3c34e7a34d5a9f162245562ad9e15ad34148a983374f91c509a66495c27d62324d3568510c94158267d0d5677246415d61d49f5c8559949f6084faad9225f05137235d845c8c22cf69198267b255a8709d28498ab5a64c4cf45592274eb33e0ab7)
(k 7 11 0xb12b44e982b9082a5482a34ce13d278ce13aa13da550eab0eb588ab3c5055ca3c4a9311d634e629ea8562608f1183055c869cc4c126e49e829ec2469945649e32156a7c7893d82852cf5a652434e2b310a152cf4dab7055592ad23d824159e2e62a2ac5095ad316e5d8952dd5af10adb289b8ab266313)))
(br 132
(br 134
(k 6 9 0x4a9aab11aa7599ead13e5d9371d68733d5a3156ea10a2454c1a1aac609aa4bd233055ad326e49d15306862b45698a8aade5ec9)
(k 7 11 0x4142de0a2842ad9aad1214fb166e2dc9f1153166eab34d059eb8c2b5aa3162a19aa4a84c5828ad0f96698aab34c419ae4f977059ec7c9aa6e4de7a5353d16227d82950715884fa24715b9829d828ab274ad16e4fcf58a242a6a6a69ab5aa10b3569aad2ec589768f0628b244a95062b556b710a9aa7a2866aab69a1ab378aa7d9b19))
(br 139
(br 122
(k 6 10 0x2373d6b90ebb175528bb22d5a2c53a15a5ddd49d22d1b190b727e422b4fd275621164551eb14682ee6258a7cf30f13d3791a50d3e2ee46275824d53d67c145b88d2b4d708d98b3d464153ec9)
(br 140
(k 7 9 0x13a9f16e46841a753f3d0bb4396e1433526aeb4fb346293a6689d34c8b5686793e9d1064393e45ab66a2848f48c27cf24e916eb1464e916cf9eb5411abb22d4233421d768d5285da1cd733cc15186bb3cb70ea4199233dae8b4e9395a4a9bac628c54695d4eb053f05)
(k 6 9 0x1a7354f418aa134e7af927a0f2a13242c33d4fb4e3e314cd0bb27da73d71c541f2a11a6b913ead1f221e4669cf63efd16e4f867ac6262dc871768f16160a7e3e0eb71a7c5463ebb19e91b5e7b05)))
(br 76
(br 134
(k 6 10 0x2c4ad2ec5b976588b14693128ebb2dcf30f131a1aac2dc3eaee462ddd62ed83051821274faacad2de862ecfac92564565e2dcd7988bb176eb3060a4bc6b9473bcc61f6b)
(br 122
(k 7 11 0x11b34d0f10e6b84fcbe4e2dc790c1a6aba952c61e27ad78dcc43062635e361af3d91c1420c60a7cd74e82ad3b6f3544f96e34d767dae9412acd33c443a355a3c4cf3e42a5ae21cb70fad75dc8e7b210b14f8a90fa9f9b8d33250e27a504fad33256f15)
(k 6 10 0x4f51123e5553d3c64288b345682467ccf5e2ad31642d50d3304315c69f9b8a143850cf4cd3156f150eb588cd11fa699b495089f0876a942bb14a91b5e7a2ec8a9829f35c3b8c64fadd8b05)))
(br 69
(br 160
(k 7 12 0x8a9ea82d1d72a520a8a860a2b478c898c3d157aac412f8a87d90bd46a99a2c505334cf19a3a7c2e62a0b92c446ab41f54a56aeecf237a8bb38d478c8b128eb92eca593137ab626871317ea0a8aa322b4c910689246f17aadc8d9318985c92b5da942748d8cb060a4f49e91b191fa46cc62a14a56c3dead7)
(br 167
(k 6 12 0xf111f1943c9192b1426789eae4c127ab147c647acc68e6710f46562679dc69a0a1830514315898d309e9f4ad5dc8dea1ac9ad0ca14c6328710f4662a256b9828a321e54aec8c8d390ab5ead7)
(k 7 12 0x4c5eb230b12e4f19594333c33d628f8c88aa42f519aa1c6487c34699e22948aac6328f2bd1c2630f5899e7720a7a856b245db4e1a2ecad0c997bd646414f10a55db4e26871a68292b5d90f2570d45414a7923657055c8c92624ae1a8d56b5ca189ebd43255b0d9186a95ad30ad698ad64c3448d3178992f5978a523282a0c4353a56b2656b7)))
(br 62
(br 160
(k 7 9 0x35471a2643c9e8a521e8f1398bf44c61e21cd711b9eadd4213e38d0e5bcc44f89f5b8a96bcf5a71527a2a46ba85761159ea856e44ce347ceb27b155cc14485ae49d1e5192113a872429f5687b294c1246609dc98a2a9f58893a9493a7d76324529234eb4d6ef5)
(k 7 11 0x28c88a62698b14447acc5e22e44e59e8aac60a8f22a4f4f590a62414486630f13d1eb3133b4c83a387cc847ac566e9f22a1e2fd4545cc1672485159b8f31067993eb11e291ab491aee7a47d231a7159884fac4ad26291aedea8709cac60a8a9154167a4544fc85ead7))
(k 7 11 0x2ac5d982a508735d4a558d754a2446a7a1528d829aa4144fc659a2629ba266721cd77ea8411a9ec54fd5888d41495bf582950439aea55d89523448cee262674abf56215621c7723d4a6d2464ad234abf582f50d33b890d1d2b4dd1f3393747c7ac8c8fc6c7eb050e46d131825d93e90bd5aead))))))))
(br 124
(br 105
(br 122
(k 7 10 0xbb27c4ab0425ab75488f35c8aa8d827d0d725ac122a919394bd3d89add4a07d5b90f6bd3d528b13e4b46baec8da5aaf5292146c6a9af2d54bec2feba4d6264c6364f44f9f44f9768d909410ae4fcdc872de2a35ca789f9bc549088d1f4fb5fc3c7dc6e5a99)
(k 7 11 0x44c5d8bb719af3d10f8b89e86b9c523aaac487a86130d094c1d1311758cf52a4550913991a362973d8bc1c45a2f13508254fab105dc4d162dcfaa5988b10a5a565291c2443ca2a1562215424ac5e1afd20221d4a435522370113d454faa312227917399e24062aa15f9071324f62f014355e43444a948aa724f93d8ba856ed5))
(br 135
(br 122
(k 7 13 0x2645796e5fd0495a9c90bec3c9175f9624acfb90a0c4a87dcb57e9c896c5e36930bf2c47dcdd3e6b96e2fcb18b8b10fabf338b722e7dac454afce62dcb11524b55abf45d0c5d96e5789b2657e538b10834c8fa45afed21e50d17f2d3085fd550d27254cb422d7e2aca52c4f35d3b85db5c57c5c9ca9d1b2307f2ecae11e7d3ecce10ab12a4ad3b96e2baa8cbd395387d2929ac344d5215fab453a351713)
(br 134
(k 7 11 0x24c8f22eb715e8992a15e95589290b12ae872d669dc58a2614f13628792352a9b25ea1a9a2c6a24bd17a5935133554b59b2b116469490a791a5355152524e68d4a8911fc4a612852ec7d8329de127311a8b58857ca41d53f2d6685ba2e26ad0912659a2127322c459d47d8735387745cd55a15c4bdf624e1277073a8c5c5554d526c6a8a9d2a122ad0a75d95157a64458fb39a85aabf)
(k 7 10 0x1314abf495a2ac503bcb55a3345fcc5aa176498da5699b3562bec182a714e8b568a766818cf260b162a2854915153917317ec4c899131e49aa5f156289a9e456c4c4be2a1f6ad9aafdaa27297c542b4777dcb59b01)))
(br 141
(k 7 12 0xfd043aee2ef522b01021ea74129f0196a848988719ab7a0a12ab14b4c52a4c4535418ac0439a6245602a16a94111fa0a5b0166822e62fd22684cd498a6a96b555a152568ad5ba2c43aec5694f4c65b177aafc6a99a35662282fd5698af11475686288744aec5190150afc989479aa5aad6a85db14ad25b01668559774d1315da728d17e51e6a4a5354c539289294c53946ab452d4f8b8b153d43a3cb5eafb)
(br 117
(k 7 10 0x56cb41764f55afb62c24668a11aafb9e827afb56942d596c5c5798a3143565a9b91791a867a14e176a18b8d53c4bf4fcf427b235db163e0af4396e53c8c53afe031522e538a2a5b171375798a4f5230eb2d56c25420bb3365a8aa6491a2aa71229593e2553556c257e10e5154f2345df70d)
(br 93
(br 125
(k 6 13 0x15a87968202cd2b4c539a1c9f27a63b1c7c424c66b886c253943c8c908f59cc4c14621ca3a5b565b17)
(br 120
(k 4 6 0xa76a95a62c7c22dfa8a8ad6a98b13)
(br 95
(k 7 11 0x11653a2ea114b8bc3455e469091796bd48b8aaa966584844d1755227357e8435318bcb5eaad14e4fa2629c9986853c5602485091264ccb55acd14e08fd0446a7b2380a1b1542445deb2d4c88b21b09132459578bcb55ad5)
(k 6 12 0x45c318634c8ad4587a9014362a3d50d96d5cfd15b398ba1c7a8a945e2ad710d7e8404f53191715b1a9c18b3d8a93d2dc4694aa77e81332f8085b9af639e88bcf5faa52128bab65aa1))))
(br 87
(br 165
(k 6 10 0x3146aa5b1f43486a031520e4bd0795c249690d454f5256d55fc5c8688b8096e15b0d4ae124ac9ea730120212a56a3672455071f8b92143486c260f2310d9b8629eb218392d4e62efb)
(k 7 12 0x1011099b8ad96c3428d3284c2c0a19bc553218aab27656afe12e3132434cd8484697f0d41d1611af59c91719b091eaaaa1a9921aa315583850c252d86a2d5a3348b95545c5603232028681aaf12fd5b2143486a03154c871c5490a2abf1fa245018ac8c3545151ac595bc54e050bf60f2315a1e307629392fdeb210c59e9377a845c8e0315a089bcb45555a41d8a4e5377ac85f763))
(k 7 10 0x17f1321a7d89f2b6133714122e268484266ead7da1c4c9167da12d70fd42646334f590c1c3d52d7d896ab542254ad51d015fc5c5f92d48443c553244c41d3d628bf7ac843d5015fc56822b42b61a7acb47a8f5968f5435018aafe2e2b50715a2b52d558aaa54ad5f87f91c361357)))))))
(br 134
(br 117
(br 79
(br 105
(k 5 8 0x96a133b47c4b6a64d6961aa7127460a5496ac29aab677170b12b62bab5f610a9aab5db27)
(br 125
(k 6 7 0x12110f2ee8f2d28a52e6a52c6aaee5b1713a6084eab50641d262352d11a9d07f46b045897225582a19e54727)
(br 135
(k 6 9 0x51d2709d4a9623cc5c2b62e4d61229d09a6a4c10e4e2b48d2fc8bae8778494f4314ea389aa9e86e3)
(k 7 12 0x834246ac5c2b67a4ee4245e9652c84a4c66b8d42085296d58bac48b9dab913b84a2ead41c641e43c9826328c1e4c193d54b595b2d4c94e4ec28e769aab6121072b0a33c88528d832776afc90a5a2dca73b65620c60afca7099a88632345b20d3a60bb64e38d2b1734994654507271264468e5d98271cb62f05))))
(br 106
(k 7 11 0x12b34c5bc8c2bd2a4855a58c3c4851a21eaf2ee0a43c3bcb6d6990ad152bb91a0a508e315f2b20a669dc8292a58a2e1ea720a69841abd2b24451aec43ab65a4c4919a671d461f170bb1e4d393843ac4bb2b65afb1322bd2a10e8334d5a43ca1cac41ab410ed33eeaa555358ca556309)
(br 88
(k 7 10 0x334879f6414fa9d03ea450f8a883828cf42887087718718c97f57257073a85f9d490919a2a6a4ad35aaa155a8b15e4588b45d0622a3064f550de3050f194892117e2354e14cfb0a627c650f6b1f6698831cc8b5fd555a45d2714e93d0c5557e82c1e564248b09338d1f170e629cf623c8b2bd0e1e95)
(br 70
(k 7 12 0x579dc56a1c4a8ad2ee462bcbb828418ea952b57e1dc872a610cbb319163bafed69915e4392d17721a9851afc8731907458ad2bceefb1724555e5d9454855aed1762b5462ed0f4790e12a82cac94c3d5f170af6285798a59878bf316023152231457aa57651442953210f63babc91a1e2a48590a2d5aa7)
(br 61
(k 6 9 0x54a3cbf0ad20d7f0704aafd5220cbf5692b579dc4589d579763ec45afd5a8717e17ead848d376adc5f9423ec93c14cd0eec58089519a4ad0e1e314a95d92312a45afd5aa7)
(br 52
(k 7 11 0x9d2b441a5449df629caf82895863938ad91d141de4631cd57e991525694e930ad5fadc4e92a29c3066eaf4384ad8aa72a47dae526314cd2fcd35b869bb449d0e34d26fb56d9480848a9caf28a24e42ad7d8ad698ed4044c9d4911322bc7343ab57f53)
(k 7 12 0x2e4ad0f30f15a4aafc56b4c256862b50e29cad49bec508775f9012ec5097e990775f9d59e19a22d5abf5b849d2d4254225acd5fa445b94e93c04bb1765088b25a735fab50e404bb13249ab412645add5ad315a4a866aec57a5aad4cafcaf53)))))))
(br 135
(br 139
(k 6 9 0x4c452d266995191bf4a582fd76832621c6adac6928b9187a9715fcc6775722a33eaeb488b162cf306922fcbaabab19886acc6a343)
(br 125
(k 7 12 0xbf27c93a5e7715ad71192b457916bfa1a9c10ab129d3e286b13b89f1a6459ed5a29c8c95a5f9b52a1174334dea28f2d13ed31625fa2644d4e8b6acc4215165d89ba7da61164fb4e5e16c9690a8ba1b042fd21a687322e86cf)
(br 132
(k 6 10 0x538bf56e4f3b0d517e56a564f4319a4e9aa2bcd729d2a184b74585692abf13229d2ad52923269b2f0a1d5428a1692b13bc8c9a93a2c4bf4298a28677252611a7274ab045f9621625fa65aacf)
(br 83
(br 181
(k 6 9 0x45c54cf22a609164541ed2a5f9633139d0c97a563b915304fe10a6acc51545c4c94a5e1ccbb16218c7b46a2e62e3)
(k 7 11 0x7188d89cc4a8c8c52555898adcc54971a472f256a5837cbc8292b2b7194b18a6aaec8297ea91dc951aa2eca94554b46a2e474d1c6a182c51a8b25ee325f130e645d0e6231471a7caf0fa4292a46a2e2a0e645d0d9e1e46a88d1e65e63176579522bd2b2b2922d95e770ad255925243b46a2e475d))
(k 7 12 0x14312f50e622bca1ac64629aabc8c5795258d0d9e771524e8bf5691348d433b93148d155c85897f4367adc5c9523248d56b5c9094338e4e2dc5db5c38e9277918458f26ba546484f8eeb13cbd4c50bb22d7ed59889da6f214c62a44cbf15e9508ba1ac4579625fb559e06ac869b2b0bf4f85f963313b91533d6f43098982773f86acc51545c4c9587398b8ed699)))))
(br 147
(br 79
(k 7 11 0x10524256982c920a9322a3250583a0c58926fb22a83982a1876c550741abc82942649821ec6d3057e212a1414849da3e8dabf182fb49aec4b6862644c9e4a6a75f6324bf45c8cbb45597f098a884aac3bafc2b4fe314953bbed8217f09151b99515350bb1bee0ea30bf2b50b768ad7d81ed5aed15a1b576fb988ed8a8ed23438a749505f42ab582d3)
(br 59
(k 7 13 0x1433ec7db4c4b5927d858cb4559f664a74e613afb5187a92ac969cc45b8a714e76a129d1da91192569052fcea9912a3c9fa6d578af12b0919256bb5a62168729c6a98a34d5a5151c8c3b5098ca0a0e6a7212a32bd9229c3c992a32bdf60f6af15b0969c1c2bcfb34c57946bf4888d146ab1563ed262355e51afcd3568254e6a72ac5151aaf1094aa8d92c1)
(br 74
(k 7 13 0xcf305628f0f22453141ccfa89151270784849cacad60afc8398248860afcab569071eccf2862864c9ee7671b0592a70d558952414fb498ad0f61ece360b254e7f0835f90964849afe0e08d31b258211aad14e76a2ec967a8c2b526182913251e10758a44c93050ed315a24476a2e838a8ed21e0e234bf608ad20d9eaf)
(br 84
(k 6 9 0xaf2ac5d95ebf1eac90fb0511e3256e5fdac28d7e3251547841c555e2fd0567c5c5f8a30f6af91a0efb0c63987b5d891404828d591aeea22b482b253a234469930733c829927d859919ed5ea7)
(k 7 12 0xc94bc69a7410b095b97e33d76a119e19280c8ce33f9a6ab09d235062759e6089d8487b12241c1cc17d8f5534c17689d33418c7b5f942d54cabc2fe0e1f5823044e91ac908d8b885769176aa859ea30d53249ec064671883a850124462860c14c54eb24e623467c04910e617e8d31b255e2fc71b046288da2c8d76192cf30546a7)))))
(br 105
(br 132
(k 6 10 0x9f2c42144fc55235096213e8560bb491a0e48cee4fb545595e41c9127c4f60ed75886bac49da7d829525e0ee7b9189ba4c58926d710a9f609370b745cbe0ead)
(k 7 11 0x304438ad5bc8c9b93712f7ab5d82fb08d35646146d71ae9d2b49f60c5c6b8ad1ead79d8c92ecb735e5e2ec3556ead91897b5c27d83370952b696324d754c1df613e4bcf56ba74648b16ba549792f12b4d3d89591ab44f976c176c8435e52162872de464d46b93e9541c5dc8e2efd0c9978a95b84a91b3b6b8b0d2d538b860a8ca1176b10a11f65e9ba7c4f9926ba55db15))
(br 93
(br 138
(k 6 8 0x17f2f25a29e333b08d5389e91aa745c8c8b8ed45d923b63244d3b3b5175f86794546a2e4757098d4ece2dc9e91b67918a7324a123626234991922bd1aa72531754846b241b5aabf4653f4b)
(br 132
(k 5 8 0x64a333b0855f9f6c1276cf10e668a72dcf6588a72de5e2c4996a8cd3550323)
(k 7 11 0x1311eac112b60d54c90c1539db19076d365629cc19dc14414c5356ce768d72c6b7a9c539aeed978af11a8b116edabc8c9182b582a735e5efb2769592b67982304cf25eabc8c7a9aa6099e2de468bae8c124687152d77d8c5354a585ba0c6f21eaf231aaabb3c568ad5891a4fb062f2d22e4a59233e5a55cb71426a8af46a9c234a1a8c5e46fd)))
(br 87
(br 165
(k 7 11 0x45c628fb56b04324ad538ad6092f55ced25ea791846ab4fb83c8414e8b1b6461949f314956091f13f372475532491cae0f09053895aac8c558874698c4aa8d22286ed45d0611b1780829d168d6484266eab3242561276c653f15)
(k 7 13 0x91a9c2b4c56086aa2d9e4ddf72d246678fb8386495b231aacfae82355ac115acf41ce61f707669230ad91992a720efb54c8491a8e9b9013254e50c5fc8c9f17e466869576c548a8ad3264220a5fcec2fc8d569924a65a7ea2b234592d22b238b856c8c465224f9931576841dc641d473b1923262b430bf56992354c50a3648995fab495308958a88b66c8e1357))
(br 171
(k 7 12 0x304cf07d42d05315826787710543a2e475d0bf9d8bf918ad3249f60846b259f17226324bf6099e3264620e9f0cf55b5c62b2532192c133c649af2376c844a8c14f85fb24d727dda3044fcb62e0de41c644ab243250f230c98bafd1715142558575f84a89f56afc50d170df154ab25824ee0e1aa81678bf1ae7f1626ab3e4709)
(k 7 10 0x4394e6ba2c9f05f2fe2e2b47eb254e6bc8c4266e1728b438bf3150112ac95389527c8b6b8c91aa4fafe2f150bf5390e568ad2344851553a55921f73721c2b65a9ac5d3e2544ab247ea2a8d6bb0476a327e897bee4248c64cbe1307))))))))
(br 139
(br 79
(br 117
(k 7 13 0x12d50c6428df64c438d1f56cf5a68489d1466989548506ad3345699b354b41c48125535ab927ad9214b440ce6a73d8cb544f5a62b5f61392567a96d2c9c8959ed4ca5aaf358cbb434e7a38cd38fa0f15112526564e49cd260e24ca320c5c92d50b8c58976fb9e95320e9cd2c9c88393a3c4e6969d939a9bec9ca863305)
(br 105
(k 7 11 0x2548fab447ce3bbcf46b8b1569420ed50ac4459464aab6ef1923e7194706d96b8ed610a36c654a2247d5d91b76cc4448fd4a95ac11615085c4bb2a4fa5851a2bd2b4b8f89e9aaaecec71d4e620fa50b560315)
(br 135
(k 6 11 0x283050a0a6a9cc1602484cd4b63225a8cac5051e7217aa942fd211065fa432d6a84191a3cc843c88b41ac45dafdeb3114312d3cbcdeac1286282f308d98d0dea50dc715)
(br 93
(k 6 9 0x38d9255d5b8c92b38e0a6f11522b05808a518ac18cd2c8a8fd4b512608cd19b013d52630531519314b496c55c6bf0933cdea3d4d5315122429329ea312da5bcd4a3b42265ac515396bd582fb)
(br 81
(k 7 10 0x105464a19c68312d9888092d98ced438aafc4160213d4197f438cc9c8a89ea4f433063283d2c37a2a7a86f8390120af527298a7b07648f541d7f1b0c560907908c141d4f2634351e3651cb3aba3d49ec16c2a51ea82b064efb)
(k 7 10 0x242a5b2460a870520a1533d1eb2112d5c98305a9becc61167a86783c148299a7e8fd7aafc4857256852983050f2f545bed271b11f468529eaad11ac56491522a9bc1d4223e8cd2e863b4f524e4051fa5a950720e808f5a1c5506297193ede6af))))))
(br 74
(br 87
(k 7 11 0x58673151fa4f62aa11fa8aafc95c14759618a93b37b4c28291c7d7e272fd69909272fd4554220d2b13d11a7ed85433982c1c3cd8a11b397693d82becae8f39e89cbaccf2422b697350eb9c9e73d6a81d667a0e7b39828f324e46ab41bd620cf7d91f055d51b397690748c87a34919394690f6aa959b1908da4f43a391941656465e624ef37d949287511e6a1d061ef5)
(br 81
(k 6 10 0x8d60a3ccf115ab8cf93afc60ce42830733d7e15c48dfa7aa32cf29d1aad11518327538f53b43d51b155f9150d30525250e4ef567b243f5152b89eb24454f52ba363624c829dda6d7)
(br 83
(k 6 8 0x224a533c7ea0ac122a24715508ad7d8c13144991aad8c8a2a726782bac4c8c14988ad0cfd5288b468f53f562464a8bd5ab0f)
(k 7 10 0x69ae43adf6ad105758f369ac443d054e95a21ec12a4ad46b3c3d515a091a588fd455a6d70fd4551a5491b21e8b23282bad72414fb033a4e0b1b1828ac3c8a89cbb632464e382bad628f22a678ad60923142304cf5885733d5a7315a938d84699e8b15a5899e830fd568c158a4e1e183053b4fd4550f10649ab5a6bf))))
(br 84
(br 122
(k 7 11 0xfb41498b2443d16bf0bb2be0a15ea544d0528d9215cb70da96a657f531f65f84553135d327d2965a2949ec1e0ab12424b5f64b60ad515e11ebb35879a46af21ed75894b49c5da3c8a85796b5d464a53d4b5452370725222cafa2c544595751a1e15c6f5dcc57e8d)
(br 130
(k 7 10 0x5045bb548d10615e7ea228d08f29d1ad55d85da728d355433d0934e9fa4b5aa4853943d2d46896b549ba428db692707d37ce47e9aa9ca0c6a86f46aee7ab909d29682274d220e8ad053908f2be3633c9d93cf49388fc54cf5d94357d151b01)
(k 6 13 0x28b0112d5ca620895bb4e7ad5057a0f454d55a355722253529448d0750b567afd17e142911aa830b8ac283918d5235a671aecc90d346b5e7a324225aed31a650b566232451a345fb360315)))
(br 69
(br 106
(br 140
(k 6 10 0x9cc140aa36a94529d687568eb66cd42dd3a256eb6692119aeb56d149c8ad0712355b3190cf4568b74e8d30dabb23c5dbed4a294eb33d432d)
(k 7 10 0x67ce483bf484ab43ee5a4b60a7ea2ab9069a9572568fd4554208756c45f73d11a69a5a878d343cbf8acc42729aa7b23142d38a93d27afb1318a8a39eafc4c93a50c16362fc9cc161f010bb15abf4164224667d2c33d3252aee5a2025dc145dbec56976bf8d85fcd5211625fcc61ef5))
(br 88
(br 122
(k 6 10 0x15a6f20cbf08d79d2c7d9311f6ae48e2a304cf18267d2c46bcc2fe622fcfa47d5e5a2fdfabb12b2ee0a10e47aedf6182bb176ad5fc6c2b4fd9a8a4aa2bb4565a48d1533c569bebb0f)
(k 7 11 0x2742eceb9abb475b348a9f44f52d4d5fa11a41a74429fa2346f11a164de879ca42a58290534e2ab9075ce4bb8c879a57094b5da4d5077e88da972b07da4a3220e7b3943c5292367aee0a1a7393ce2aa11195085285f3ae6b19768a134d350a59ec1dfaad))
(br 70
(k 7 11 0x295771928b0115a15b212332d5290713190ab68aed01a73d5255aa589869ce60efd176758a58090f2bc1be4648d2b67aed4248416692872749ca5aa12bd730520e21e50ae4bf9882be7b234c6031517246d0f2522965b4b10a59ca541e972156879bed5e2b43595e538f348d53439536ba9576f5)
(br 160
(k 7 10 0x1314045d9a66494334daf3d03048543ae4b74ec140bb9ea954227b1341d5afd0a58c9152960240491afd5a26475a1c57a9542cd1925bd5a38eae4852d3f43ee42ad57835e5a4b6aea52425fab45297efd5d8a50ad79c8430687052fe1ef5)
(br 169
(br 34
(k 7 11 0x272fd3d421c50b3e73050f5769fa2859a46443a847a9fa52b255b452631520a246c91215d95efb34d4a3d456c1ccf454698cf29d92485f6508fd6ba9696416133d0c1335464c93a3b4cd4554217ef55685ba251928443ab45d8d7a5bd54b2d)
(k 6 10 0x6688756d145d95a8092d50896c642b5f68cc85da27ac934dfaa5142648cd80c5417656c6df615e9914b9e8591af4b96a9496ab592f528a7e9da8a89d13ab982864a8c99275ea69))
(k 4 5 0xed3349d1464153ab913af5))))))
(br 106
(k 7 9 0x39afc698d34e8fd2033d4b542b71212dc405f68ca1d4abb21e315d6414bf18a8d5da9c678d320d233ad723ec91c049691b195da8c3f54251482cf60e484bf43c67c15ea4e482d144ecd41aca191cf6020c32d08d5293a50cf632af)
(k 7 11 0x18aa719aa314e3155e9d142808c92e4a17e89e8a596a84b909c95d4b197683ae333d15e445772d628bf17f1b08564a8c18b2d64abdea28ca70c557a744e883508a32bc4caed0e4582d4c18a19e6723e0abb508d723d4a28482b5c8f304829eabf51882baca31fa8298abb538ed3344059aa527a66b141ccf25f8cf40546f507320ea623c91a9cc64050f4ad3937c155e8d))))))
(br 144
(br 79
(br 122
(k 7 12 0xaf34c34e5e10b4179c3c34df71b23646e0a49d1b7d8c51f4933cc53bee1e2047d0de3eb5445ab5a6a51275d85194745ab5a6256e3276f324e9bbee1e1a6d70bb699db578dcc42ed2b82a1e43d277d8fb8d893bec4b5f70f7984e83b8fefb56ce5272eda6c125e21e69cbde61b4789a67d0f12fd0f5d9a662a36771524e79a3613949c6c79946b1c9df707)
(br 98
(k 6 10 0x1195d95e8d236c9176fb21e58d0929afb57a0c3ecfe3ed769320e849314561e1bd0f5db8c4263226f157186f8388db5c9ec9c9ba4ec10a5ac68d9ec1df6a3)
(br 86
(k 7 10 0x3ac75c7c555e30729a8388375c645791f3ed19a68a322d1b2d6d3989823ed197583395e4bd2751916fb11a8cb4d4aed21e212d38f92b47c579175b0a3b4ca745cc453bae322fc41857917451173d318afaabc60ed5)
(br 92
(k 6 10 0x2ab0f0e320e8b4693a38c71c7ca0c1cfa20e7d26e93a0e8d093d3512609d683a75f7050da20e5922a839e51a21e8ca0e8d4582ee2abf414fad5)
(k 7 11 0x272d352a2aed17e698bb78b54274699f6c1295da3b447d7ecd9ea24759aa469353ac608a775869b0497baeab0514ed54e8ed053bec4bdd75582a7415f153b69aa50bb8f90acd44c646094d294eb15f0710929cfb9d8d33adc719829053c4d320ebf1098c9d63c60eaf6a875bec759462c5a61a71f272fb578cdda3c476a9a6ac6451afd9a95)))))
(br 69
(br 122
(br 107
(k 5 7 0x830f325f4b52b4c2a68321ed352aec878a3176a57d8a9a95a6c11267d8a54bd0f41da6ad)
(br 125
(k 5 6 0x43c2357687860d2de6a710652de611b1b4bd5b07)
(br 62
(k 6 9 0xb11e291846c8cd352aec78ab416f46c8d7613956a361ea7059d4f5da945daa4a7a2683ab5a6b70ce418a95d860c4d1b41d5abf)
(k 7 11 0x246bb43e828d27455e4628323878d383ab49ca5a48e0a2ec83ab5e22b57e234a32a4609762256ea507f83ab5a61525694a778781c5622bd4a8d182236462fcd383ab6aa5915a5d85d95b4f5b81e246c8e72bb1a6f3b38f31234692f788bf296d3a0ab60e6b10641d5a0a74695af12fd235d8bb3c4bf8d8bf2dd07698b74b49d1575ad4f51ceead0ad53a361f31))))
(br 86
(k 7 10 0xb72aa89875d160ef1097a47558ca265560ebf11348d2f53a0efb192698a57d95b2369acc4fb14ad78c846cd3b2cc626ed1318985bc8ceb256529d629d5791d544396e53cc632107192468dafc4f56ed325e95a6255531a28899ac1c4fe7d9ebc60ed5)
(br 140
(k 6 12 0x833ccbb05da1caf06b32a9d1a48c53cac649069d8285ca349d6a8528bf2bd1a5916e8308952aed9b5511a2fcb72eca76a89d2949576cc4324bb7699a20ccd83bec1a7054e8b7cbc7b0db153b54ad7)
(k 7 12 0xd50d77d86720cd783c147da26ed079976fb66913324d73ed4a3b4af3c479b4c41afcc93ecd74acf435da68788d3c5aa1ae64885295771376cc42dcd789a0e35c3e8a5275af0709d6bbee0a4ac4f62b1341daab9))))
(br 84
(k 7 10 0xfa7dc1411aad5383ec1c6997653c7c839925dbee0b4911f35c339a67d8a81bde2ad15a69c7dab3d22b3116e3ccad2ec5b95a5d9f45f977311e269b5d322fc3e93a41d5af11468795e2bd768d5393719c579dc98a46a70ab8db5c2b46753846ab4f357c1df6f5)
(br 87
(k 7 13 0x11f15a770f38f9237ad9c829ea6acac3d4d5419e63d55a95c1c8f8d53d55a99095b551a4ad9a1c68cced530b3a3673231ea235aa2359b2b33841de2d5798d52fc47cc27aa355aa7256554296aaad6a8832ad8a504a6a4683d546ac659b0927259dea20cf319e75ab63eed119769ea41d9a34e1e54ceb41843e82296a654d4546bd483a464c94acd5690f3b41dd125288d83b35e6fb)
(br 83
(k 7 10 0x1e4ad0c1b797ec91e6568ad20a62b253a324bf6092b12346ab4f318a71b24fe11aad0ce18d7e62b25472720a4662a2743f93aad0fac17a867a147f275ab0f182464e3879e6354ed0e649becbf2355a33478b548cbb462c1656eb)
(k 7 10 0xd309d69ae4418d379ac4336363ec7dbb5d6ad2127d8a519e3669aac6495a7d8519d68dab5dacf24619d561eab12b44e8cf33aac2c60a1f62a7aa4e1e1dab11daad1625c95a931daab698829ea990aea533c69a4ca0aad46d7075a0d0f3b4c1588f53b43ee1ecd5591b1daeb34c84907335f6769cd5a19f531dc76b247690b20e937dab546bf))))))
(br 149
(br 84
(br 130
(k 7 11 0x20f1b47d132362c4bb2fc5d90671a7c41ade827d19e1271b1410fa46d36030f3b9013d56e09350c6e0e8b11ba4843d4a8f1767d7a89ea5a651f60299226919d6404f5878eb4e8a4a54a0a72a13d466c055ea7)
(k 6 10 0x96cf4a2c044b5e2d51ae8795e41cd78d896aec2c53a162a596c3c296831b3e86bc4c6ba0f1b16e6bc3d160f71320eaf49c2fca12349d98c3d4efd127858f189a3648d354b498a542366296ac61ef5))
(br 74
(br 117
(k 6 8 0x52daa18b4566c6505053c3e0a20a2359aa78cd746a8579dcaea9e0b0920a8484f97f270cda5a7293a9e32ed)
(br 135
(k 7 9 0x60c24a714ecd2125342be9aa78cb548894d56cc1a08af3067235e930515b306822bcc19c9438c95d49c5353949b5ca798bd4529822128f1725f9f4ee4264e2ac4688b5c982936b94d163311492c9ae98a2498a9257a9493b054efd)
(k 7 12 0xa0c1c3559e83d2c4591153bf4354cd53a0f0920a305621077ec248cbb57e415194c45fa24a520a64909415424257f0709d3f60ac1538c91fa88bc44f94e49c14fe23f05222828cd8ca9c2fdfa41e7a82c255f271191075f956fd0c16b847d5e6324e0f05a0860b5d0784883c144987f4fbc4ad20eb10cf33aaddb1b)))
(br 130
(k 7 13 0x8f94e1da60c6c8fabc264849daa10da7d9394ebb17eeba998c84876a12839fe4e1fe1e49d0775a0c212bb93876c9c5098a76c1e3618339504a68a752c061e404b91727d0b73694e76a12a175a4c2955e4243351252d04ae94b3729a27692a787888c2453c3dd6e3)
(k 7 11 0x284b90af52cf44f4f18da121762ddd74b8cbb45ca023c67a1425d9415c96f4b8cb5487a7af5045ab52d8c842a84f114a20dd7197693126283a84f143dfa46c9aa5a38c8398c3deab10c15d95a21e8dcc50a24ebb232eb76887a2c71aedaabf101878a749e324045fa1f0926a4d5aa2dced21ea7a6c651218a46c76c9d4241c643c8a19fa88a0ca184c3d4a2fcf18385fa1f010a138d4e76c65d6cd))))
(br 79
(br 125
(k 7 14 0x8fb4d0f0ad84c9c10e6b94f4b8ca3e232bf2561e1e2315774735e36213059386bc6c415a727ada244661e8da4e25f0f24f1b7a86bc6ddb311762bcd32ee222ee3e2ed198483c8c58c85d99e0a0a92ee0a677ad1cd78d88c9eab187856c24f51463d5a70593a9497a328da4e15b11465aa465daeb)
(br 118
(k 6 11 0x11b20af50f357a363c5d62548aa84ad69c7c056c251343041a568715579764dc6ba6f4b698b9126a19a65f286498a39aea1699b45c95a898d8379a71b47dd719)
(br 132
(k 6 11 0xc58a8d52b64f0127a0d7429826d1829d82857a75aa21455b058a52c855695729c9bb8c1c645d5d5e1de1f4315babc6d9b19)
(k 7 13 0x9bc548ca970f47c58d9a8f8ad6bc6c80931071a76a1c154b018a8d31a6871a6d72ae415156bcee32464466c6799c6a1ae480a3256c461e15a669af198da2c1dd277aa024163e183058d8cd31622142cd1a671a55311c6c518b018aa64336328f9d61e2f3938f522ae310a4e83d8eb3b8f34366c661ea7))))
(k 7 13 0x11315b014dc7eb5c899dc8295a4160244c5791e98a4e4c4ee6bc3d1b7aa64878d343c8aafe264160246c50d4f5c878d0d3153cef0f7a834d4b153d5ae8b2027a905454fd508f57880989ea7b87a2d0afd334ad5fa9c25ab92b6226684eae53d0eb49d3b018290f1473b8b16bc6deafb)))))))))
(br 135
(br 134
(br 97
(br 163
(br 95
(k 6 8 0x1023aa5c5388e7310a29ce63acfe3ad5e630539cc977dc5c244852d8fd4ba7c2a48d4b9d648c17dfa7acce0e8b)
(k 7 13 0xb709d396062e5169707ac0c5091a635392e2dd163d4e347881a9e420977ac0c5ba2e265d10a2dcaf368b729c46abd5216eb920ecf20e57a3516b114e2a454a752e57875b8c5792f074fb344b95e29c1bc8d7ea5d3619e3052efb8c8c125297718f93051533caf23232a2a9729a4c5fa3049797a9dea1528b27c274649430339a9c4591a2a4eb3793341abcaa9fa22caf1166f94a5e0e95))
(br 161
(k 6 10 0x734654f2f119539014bcd449c4ad66a3171160952bcf639a9e5614f358c87309ab3d2e5b94f6b1062dc9729c953d917235fbac57a2e2bc988958a9cc4fbad4e22c9f45d2ee3)
(br 165
(k 7 12 0x1367289d4cdea9729a11af53965ea7116284975c90572adc8b93545d2f4b897a5d313054efb0a78c8b729c29d2b1905729e6a919cabfa685b94f2b1ca4aafe4aeb09189b36916f14e84ba75563149192e9d3042e89d3049ee55389d5c87a93c22c9772975522a5621fa7ccac549fa7ca6c30453d349a237354c52f479357ebd52ad7)
(br 166
(k 7 12 0x35ca714e45cc459d2a91a6b270bf1ae95948b141475afc2fd0a4e9592b282d7c93d9d2aa716282b5e6b2b10a4e82aa6f7cc1d2a7a9075f92b38c4f8cf1bcb748d7745c1e0b332069587ccaece1d67a9f295588733ad7e46d034ae0b37095a669d315e22b3155751b2df234cdea29d0718a9b12e5b94ef58187f29df625699878cac9fb1a9dc72f)
(br 164
(k 7 11 0x41c1c65fcd5177ea0f2723737095334bf7e8d7b58f919a5fbf65209722e0f6791a2f3303d56e4bc0cfe46c3d52f131134ecd52309f7da076b67885394c11eb132f6b5c0d2353907246a7718cf305071c64d9eb670d767897608f583dae672f)
(k 7 12 0x11d4a417e57a55d7250eb31a564fdac1ce567d907306072f12e53925938a70f933d5650a542850ab12fe564d49d3d46b8b596d4e5b92f1307196d2a19ef14e9177aac483c1498a4683afe6612a92ca44fa4b351f68dc5e6f51))))))
(br 139
(br 117
(k 6 9 0x354f927c4694b6a8ad7c92b46427526ad38d3e9514e5b93ecd2628aa6a25298dd5354a8919a671d45aab115e24c8f5b89a8a99bd444fd24ee56656525c705)
(k 7 11 0x3d6923c8f53e52a3d5633348c1f2957ea4c4c6760bfa4b05fa12b591aa4ad444ad25f2d30d53357656898d1c4695b495f860ac4a194349afca8a92a725c524be9f7ab8c19e952c43c97e575514a951589cc609164f8c15399e63a185fa343d57e9f1eaf909e539f21775160ac52612a5fd249bd45a6fb))
(br 103
(br 125
(k 7 11 0x89cc458cb424d2a20493a8a9a2b6be2c456a55139b8bf11a7ca5422d4eb10b13b916d5a3ca4af8bf546ce25c5f95a8ca9e862a2ad10639ac43b9514292f139b9130854f9aabf04ad444e994ee53ac68f350bf96a4220eb114e83afd2145cec2bc971aaa7398579dc6ba2c970539ee6a2bca7649ce6629c3d89d3ba5e260ca1edea1ec7356a5c56a9e072f)
(br 129
(k 7 12 0x2dc4096eb90eeb11574ae46039b952ead2ec4e91672adcb1979134bc6bac66a990995b82fc9c4cadca19dd560f582c9d0720a774f86093af54b895414b145ccc2144590510b2f39a756e25e5247d7aa1497a2682a744bc9f318f6956091312e46cbc318f639a555a2147322d62a7)
(br 117
(k 7 10 0x13b256abc8c415725897e5bd0c5889b8997e4d45fa26f9b5a642b5262c4bfa186f2049511a6a9dc1628d2ca2e4689a9c788a928413e775c89f5f94e18d2357a560b2509d12ead9a9139b8ad106b109f56afe7709)
(k 7 12 0x93093a6cac275517891639893538f984cec2a55e2a4f145c8c2b4b116e58a744e9caaaaa23269aa9279294bd0514e5bac4ee2549f0e6a957878cbc469f21bdea52551535e2b11e248deabf415173325e1e3353e5059587a88b4aa4e761254abc453bd6460ad4bbe453a76fd8987ad243d69a79049ab5f31325e126ad7ca544a89d78857976777aac666d7))))
(br 91
(br 117
(k 7 12 0x12351c2fd733b12e5fd0c394de44ce54b8e55097e41496be4328ee629161953a2070572c76d69928e918d39d8ad17e8b20a9d394918ad9db4eba4a5311174313145c4c9ba76d31518ea6294c0ed6a72521163bd0e4604fab57ee59dc246aa5250d378e87909f82d0c1e4ee45c4e8e22ca19de4725)
(br 129
(k 6 10 0x58a47311ea44d5a4dcbc838859887720e51d2e9d7a8a4cbdca9923a396522f24dc1e8e3954d454a49424da4e0f331525cb079783ba6d2791a9c669626aa464bc41e5f55315057892f415cb33)
(k 7 12 0x4ec1caa742676930853c53b45949848a39e29b92c8c55479285625f955668b133466d243ccc5f246d510ee9d12f5698a4ea2de333045ced2607727697a2d5af1456264ed132c422de32f9987791858a143f90a458f2c508b89ab5f2d714d9d87b829232628a8ad58cedfa17e274ad5ccec919159da9dea1628513350b55f2d3)))
(br 79
(br 157
(k 6 9 0x3c50924c1e66224d6b3f6933305fa0e99425064248ca0e56a9d26eb18e4264e454c12325f95aeb3e54ed308b58a4224e53ac49b94f215692725c759a6a78c875c9c0f26369a9c975f899c660efb)
(br 151
(k 7 11 0x1e48cd54b5d260f33078ac417ed6ad2ed325266617d271829b53883931728aecc54d4e96960c9df70308a92760a9dea18256e9b277d8c7136a77cb4c4e89d538ee136258f6c71dc7a8792fa9e622c6a78a88b40d634ce0ee3)
(k 7 11 0x16266c740fead1f63ba743b8d393a156249d313e4974a8e366cd44c5e28186a94f3115a4c59b257588b266971155891566c0c3ba4a3c4719e54eeb0f25897e1e4be254bf4b8bf75bee6a14eeb4cc2c4bf9a8bf96bedf220f3349496a4b5720e75a9e0b47)))
(br 85
(br 125
(k 5 7 0x44d33263350d799be4898e653982335134bd1c29ce73b)
(br 83
(k 7 10 0x1fac70958a982235f2d30813f8d73d8d33b8639ec12c9b429dcae2c4c51c6cd2b47ca54d537c8c4745892a71c8de24c5232474d355ea1ab3326244d2e60cd460cec4a9ab237e89512ad37cd7c304ee1dd2e2347a937231cb1502d9dd3a415ca4aa5c4163a58b060747)
(k 7 11 0xbf31c719e2971fad70953b8951dc3c983034b84892ad363856ac47e9f2956b9bc255c65f84ab8cee638fd26af11224ac8daf250c13b81ab013c64677578919139a9dd2e0f3474cc82b8cad2464db1e0612a56bc4918952c666f527691be5ae9906bccc608e34bcd53b12e63c8dfa25456b5df309)))
(br 73
(br 157
(k 7 10 0x212730ad2c68e8b83afc2265fbec5fc1d1697095568fb58a562a44c4f98992aad45b5c1f260b4cc617f513950911a3c8e5aea12eb1d6608b12bb4e562c43c8f68e8bf6ab944295a5f9628d28e46507afbed16a7152539fa2a4b17c8c53e45487958bd4fd6b82c4d5bca9c789f3334260ec7)
(k 7 10 0x7d839becc62ec731f6b13b8609f2b12670745afc999f64cc3351356952fb3b899c145c95b132fd1697077839f20f272982774b889ab4c17588ecc4f91c7631827c86acc4c171c4c948c5254ad9abad16a70a74b982c7))
(br 145
(br 55
(br 83
(k 7 10 0x284812543c99a414cd8e82bd2af1182578f2f597905254eb4bc8299b077c8e33adaa9903e98d32525224a8354fa56a443c52257a54488c134c96853bac42bd8a2bd522bc7731c3adaa82aa4ba21442952d30f554abd6234c5525ca91aa549d6af4a87731ca88eba686397ceb98b14f28d)
(k 7 10 0x7a95a990bb2668d58a6c6b84aac516c7142488774a81dd22d5266458eb5c8f13ba556228ee31ea6aa0241ca4bd5533346854c1c31b5c71b1c2c495549e2774cabc7195a3d4e32b5321e42e4f21960a2b4a94aa345695ed59983babc1f3134cab61297))
(br 83
(k 7 12 0x2b4d54c90abf0f14cb3450ac46b850a64f175a544a8552bd7e2bd628d142117134688d3c8c72a59a31cabacee33ad7e0ee8515e8d22d6232479116758bc75afd2a570c782a26668953344aa35f22bc4bab5aa1dc2bd1ac70f156a2d635f13a7c88b29aa49fcaf788acde4bc87998d3422ef299d25eb2f)
(k 7 9 0xb10ad4caec588a95d936c707f838ee26d8e1c6a92670731d16bf176568e3459072cefd292a8bc6662ec3252a728c93b916ad84a5c15a9192856a44a127612125839ae631625f9dc3cb1d320fe99c1d16af)))
(br 100
(k 6 8 0x953d52ead2ec7d9c6bf107999a6af11a25ca926a7aa2d5a4e8fb40dca3c45354339bec60c0d2aa7)
(k 7 12 0x35ca731c41e074b20671883aa454a551a29c7ab1d63492d250c56d2c3d5f2b1ae8d726681a5cc71ea4e90372a9c29d2a928a77aac6925d1e27c82b5e27ab8d03538ad2bc81a9df61a6f93d457bec899c681a9d6244c63b8c5dc0c898bb819c66f4cd6435cc7378c7459f621445a554e2d22fd0afb0ad4b8ad53c0c1dd4e63b8d33350bf2be66142bf2bdf61428b2ecaf53866abc5a66653a0e71afd3281))))))))))
(br 114
(br 95
(br 125
(k 6 11 0x2b4c92e4405192b5aa5c86aa84465aa8dab68e93093a38935c856cd469cbc9692d8ccedaa9f07f11273a3aac5389f5c92514e4bbf552c309f6985ca5ca76189726a569b52717)
(k 7 13 0x12550b552f1252628b54942116d553b3c1011aaad959cd2207d29e56735092e1aaad0fab945adc2d6531aa8da2cc73f6669f172266d567845cce8e2e447542d50fa5c942c79da4c35542142d54bcf60f59dab43e62ea1498c7202d51016acec428f954c6d3e0faa92624c60248dea22e0ead0737e8d57ca856ed30a107340a9d9e4f83eaa424a639ba843eae43987322e365cab56e202a91054fae586eb))
(br 74
(br 126
(k 7 10 0x12b10595d24f544453cc38f85598697294c17dca423cc71e64fa9d8250439a355a24c4bb549da7d7235d330c2509413ca9cfb558cf1aa559729712954972d71aaa761cc44f894b04cf48d8619f290c133cca3cd661641c3ab068325)
(br 86
(br 140
(k 6 10 0x4c4a0bec7dc9433c9394825d477da7d7225c3794151d4f0314e4bbed560eb499e68b1d6af12179a5d036ad5481857a948b889974a5a1a5de64bdd62bc9729df75d)
(k 7 12 0x24284d24a0879c444b952f946cc4559aa504d722c89a3ea70f65295649bee521161654e26e734cbe4a086a9bca553bcc1ce6e9794a49bee4250452cdc4994b290fb94859a0b56123548fbcd0388d54a091b4691b2ac798ab24c5c956a5b6d0642f50cf9489f5c95648c833ccfb6a8fb328930d583bcc55bd68325))
(br 78
(k 6 12 0x1552934d20e1aa61a3e83d55e624c498975595e2acc353d35f7214441c6fa88834aac40abdaa0f64b9d6850c3819f6859e63eceb9797511aec65051569089797461a1632f5)
(br 70
(k 6 10 0x8398f151298a90715e53bee4214f0788b1441c57956fb90a0b490c7538d5548fb55cc414b57b54408c257b06da2bcab31d11aec644c8a915663c569af5)
(k 7 12 0x1821e4c941586639aaa72a48aa0ab90eb20a7ab0d4e41529548a4c15735d11e3d58e1e6c73555e14f90bec2bca7b1de72528212f3164bd55615992bcc798ab27ca57dc8448e4af55c8548a72a4b96192612698972fb3d54a1dd033ec5cbd557414140e6c35385392ef555b24bb4d)))))
(br 130
(k 7 11 0x9589989d3f656b783d044f818e3b370e71b5b913558ab41d8e2ac83adc9f4923e83861c4d2123f41aa840d6e4f9871f0eb4995661c4c4fc1e92b9096add42214732acc752896c6d524aca69d683d0448d8e558d761cd53a09f30d3b3512b41d5d3e85ba145d1874d4ed04a6cb57301)
(br 137
(br 85
(k 7 11 0x771473b8fe3e49e798fd3e5a60f97ecd46295b292871d81a9c18c77809494c4c333d3b475fa090a6a4f42ab5f2d71e615af3a58a716cee0fb7ecd52981a5c22662508fd6b8f50b2496628906f44b143ca85e6c7)
(k 7 12 0x18ef51ae1fa9d4baa44b897798973d9352767b35479c75261e64d5fa5481c66a7b24c819741e4659abf53a9761ae426d9e212cf1f615de7290f649a7413d26b94bab49487a9fac71aa63d1d260ad3b91d234c73708d6288d56ca4d507ebe4f21e51ac7799292524e9aaad6792f4748ea34628a9324fa46ca446b5413c4498e6240cf567a7586a7))
(br 60
(br 165
(br 92
(k 6 12 0x14a48cf3378f65584f22d17498fd09327a75869709748d8645d2655b5c79907282f349b1c45519495e646606187317eadc7da023e9012ba9ac653a4945293683cc5fa9f)
(k 7 11 0xc7262639f43d5257e8630ae378459d71946bcca091a9362846b14608eb62cdc4069a3d59e27e6275a7586a718e1429f2bac78c89714ec77a8cf23c8ca5c8ca9e061ea4f4ac7a9f27eb1daeab0838818a7077ea7424c7d7ea866240c7ccad3113a4869b07628a13cc50bf64a0f3aea7632b7))
(k 7 13 0xc73d43e8c54687d9eac34ea9c0c3505824ec65e60e64ba25f612efb62830d824ca5c8d1867da75eaab13a62adc2dd4a4d92d0c37dd352e216971f6932dc4bb0d3a26a41e9afb3cd3eb90fa1ea79a948f09d20e7a95d4a61a5c465f67a93581892d349d79a7d720a169c1cf92630325aa693b015b9013145298e494f5ae9f430d8a8d2623ce324c5ea1ccc780a754f2f))
(br 144
(br 39
(k 7 12 0xfb0c3428fa1f68955b047a875adcab62a646187da5d561e66d1f6839f53eb917212f2d7aa94297558c844aac4fae5f61e6972829ddd43e94e2ad33270c35396e55d2c5c96e2655648d876f7aa7425dd64edf63e45593e49bee863d6461f727698399aa6f0e63faac5c9aa55a7c55adc5b85be4e4dd553a464fb5591726aaad05729495547d196aa5de6ad)
(k 7 10 0x46456c942b49d3156f07262f926215b3512f2d8c849932ad92bcc5694a558ab2e45047b9aa9aad4b8992949d23296a9a9757855ab5250ad55a534d53bec4491a25d5a1dd3a10a9d26855a642648d39956ad19e6189930ca78ea74c60c74bcb54af5))
(k 7 10 0x54a3c20ec54e892bd519159505ead711e3d53b3169adc7d8f33ee4a5247dda4799f75d8c82751ac7061d370234ebb377aabc9294a6a98616f31282f52bb19698fb073aecdc62a7592464466bb37354c715d8ca027aa751aa70fb14b071f2ad9894d4b60225a3ee6b69187491f62b5e75d8c873172c31865796e5ca3c1ce6e6392d5ca95ea97)))))))
(br 124
(br 122
(br 106
(k 6 10 0x9ca6a50cc590a624169a6d03cc854a7d14e5595e314959ca6290a340e65dafe6207a9544cbf33c89bee6a1e69308b2feaaa09dccf23642ad2867d8a908e992b642828bb0737dab57f2d)
(br 99
(k 7 10 0x44d050418e956c106f22ca78eac4558b72ad12c520a3c83b91e6f0ee8b96a94609052fc82a26b75490534c791832d5292129b3110a608c149c7479cb5627d156116711e697974795395225a9890a7922a969754a262f30ab24e3a96a2b331271722a98a9d628d)
(br 141
(k 5 8 0x27c9313f331315fb0c16e8f4c8b73eb4c4d57e559860bf2c65b4730d3e17e61cb62efb)
(br 155
(k 7 12 0x9531434c47abd4a2bd8a20ac5a69b42a4a52c4ce24255e62b13c9a61a715a69f48a83ed5f21456da13357c569a8d0d73ee422067999e2bdf646c84e6ad0b17995e23cab608c169c7410b4cafd522643cc9e8a9528f0e233d32731528d589171f6af2c41a68f6b95e3ec774bb054a35cfb16299a2e7d9cd5b2d)
(k 6 8 0xa534c795348d1232468d1834190ab45289912e39bed5b2d099468851ae7dab66a50c5691b239888d47666264fb2347dab65b7d)))))
(br 128
(k 6 9 0xc70798998e226c78ab146291a16f4d4e41dd5252cb63617429cfa992958f0514d8a8a5968619f72d8d98ecd14d4d4f215b3589935234a10e65da6aad5f81bc93a0a72992860a113314e452c559ad5)
(br 98
(br 125
(k 4 7 0x5389f2bcab3692111713568ab156af29d9b35)
(br 131
(k 6 9 0x4a52114749a466185396e9330c1b56f4da08cd9cc144f92630d5e18e32a5ca15b885334469134299b3711a49b1d4f1d)
(br 137
(k 6 9 0xc32ac498f352849bcd56c7093528935692b2b556d72ba8a855b048b8e861956499e59a568f320b510638aa62790f349a2d1aa72721e4226ba8b8a8ab31d1b22e3ab7)
(k 7 10 0xad474a694d1270546846c56522acc378cac5062a11b15046bcd4e1bc8d55d352a16e2bd86558ab2dcf246d364247440d6e5592b2bc97618ab2dcc34d216559334fa360a29cc70991e69ab71362dd124b29226cf12acc7aa89f2dcaba69845792353a359b1f))))
(br 152
(br 106
(k 6 10 0x44c5591abf0a533a3696b34529f453897558cd2ad7e95083bf6260a5bec7d319fc9719e8b5fa843796e0e6950e645afc5bb360e14e8b126bf335f633c5392e4f8a72fd16fb9a87db347dafe5aad)
(k 7 14 0x2c50b2946c29d0aab11342bc45f831ca75596e46c4cbf508639f5623c442aac3e91653ac4bf568b70fab10ad559412847d638a114e4bab47d9bc4d4a1cd1b11af111e284d353ac491a1667afc35e6610a671e4d353aac509568db0d2afd25a8d9522dcc75283a8c796d54fa46cf12ac78a36969dc8d89796bed5a236c314efb17e2ad1b61bf52acd))
(br 164
(k 7 12 0x2ba18ed79691328296a263c656d741d1b05042aacb7236c38f8c38391a14eab2dc9ba948d8997efd14e3ed7e3ed5e0c34cd5e47d5641e374d8284792e4d52953b0430d42bf129838f330e3eaf22630d098faadfa9523e96829d1a29d9f1f25278956d72528fb34bf16e6795678a37137e8f34a4ab2528dc1c949568dc4e3aad)
(br 86
(k 7 14 0x2770716e29d33498b745c4ccd04f9266ba14735897e898952fc679265f962737e8b724c5b93f691dcfb66cdc2c4bf26a84a54cd8f89aa12fd1374ccef1d8992d7daac8f824cb745c4e3af10b7668bf468952fd9e17e66ca497a57218388b8992912a5f99b3506f3b8735fcb5f6d5)
(k 6 10 0xb79b98e7d23431cfa15f3720ec746c144252b41e0a2de26588a0a6b374a8588935fcdc5fb1d1afd0af4aa0a5f85b97efd8985fca60ed5)))))))
(br 99
(br 122
(br 139
(k 7 10 0x2867ea951512a3c96331162474fd4fb04548a94984b17e5f4f87d2748d13a49b056214e46cbcae87d23e5ab124b0552b8c2354a274529f48d9089f25ca52628d4a89325d3113ec12a250e42ac8a798a94f20faa51414c52d8a87d60a0c4b54a8d58bcc5486312a469bd6218c6f528a721646a94a914a60ac526d7)
(br 83
(k 7 12 0x23b33242d3058cc5c64160640c4e91ac555852982e349d1c4c5264c692046ac5051e69a255fa936b89c905a6aa4235aea51fa8e956274fd4fb05a73b0fa8186093a4b719ae34c34cfa61207271aa8d4fcbc4e8a53e8ab898c52e8fd23c7d4a8955888c8a598d747e9314ecd44ec84f22c498a544a91d58d243e91d98c851af3)
(br 62
(k 7 9 0x12d12e83c144bdc6495a6bf4faa44f8c11a69f9d9332bae320a9f978a0a4a95292a08d392c161625479485e6a50a57192f1be162348b05fa384baca0de61064b25e51d3bb49bc3ca953e1e30b14a98a2b5d1e6528f3838bf60d241834179c8526b10a9274a5908a51164ea5e2625ca91a6a582883a0d62b7)
(br 69
(k 6 9 0x20a5f962e312a294b262a4c22495528955893f3b1624cce352846972e34fcbc9da26276a569adc08d97a94ba2bc3166a90a94f21aa46a952a14b5d20e98a2a8323562f3)
(br 55
(k 7 12 0x89a0aa90d723d0ab1162b91124b526989ae0db0547a94414579735d3690b7ea54112ab62846a7d720ee35c8f2ecbc4491b210933b92d1b51f0518a47c4d4a24447a943063a7ea144785949a356235c8f14a579566d16257a345595e1653158bf52b41044d12ab62972415520d7499dc82d3425e9724cee44cb54a20c910a56ba4d622bb31085a94b14986d55b5d2a2a4a6cac4b55e25552588b15dd251b33)
(k 7 9 0x2ac9309f69a942ad2a25442d267952cc424d4ad723a5b93e24d622a5aa2c49f1417ea4d2a3f4989ae414368f72f47b4d4a136a51064bbcc5891a1368d529eca6869a9458a36921e452b4eba9317e34eba2c63a29479254bf46a7e6661))))))
(br 126
(br 146
(k 7 12 0x46c414bf93a8426d26b91722ad3550ac483a36579621272750b3469889285e6719412293513f0509f50b34b1b189f0933e942b19b8cd28213649d6e930585a9426e4645c9a9e68ba4c6baae822ac7194e579562e44b3dc8d170ee71bcd6245c71bcd3e2b35120a579a7392fa1e6b34351c95d0498982504a12570552d261695)
(br 128
(k 5 8 0x257412e45589d13aab294d591c4c284b99a9aabf22a2830b35542424449434145d4acd)
(br 152
(k 7 11 0x44ccd0795291b428b146a8424d0b95a0e952765b86697e589ecb791852ac5e616f9196e4ad270717e58a2a52b8e827d04eade265f9351c75d5887b17258a8e933cd2a8b14a234a0a96265f99a1354fa141bd0a38b544289f3ca943890738cb137a35424ec2c54a6ac8c89bccfa2074709f1bda624e0f3b0f637c8c44bcd2aa7)
(k 7 12 0x13523e89a5c4ae7244e83151098f88b1be27230939da470719a8985bc4d2e40c85b8c3cdc6cd0f346c4d4a83829d1794a341e6e344d074992b55d048fa0e9f2568ba130b4ad245b8954153e45523476aa25441d2705a4858b8d0726a8e91da4c4d1624e2eb9))))
(br 121
(br 102
(k 6 11 0x1131d112a7c54aaa930923a8a88ea8692628a527ca92c662e31339898aa4c1c41c894c9525884fa555e12aaf78889254f209f15c6f1dc3c9ee9e955594941c4786d1e5264550741c9d4325)
(k 7 11 0x22638e622555d4864a48444cb1509254ad763315262242aeac444d52890751f4731e64ea10da95928ab2aa4792f44d12a5226a113aa695e9529a275262854ab18cb542bb4d8c84651e45a84576328d0e3466ba14b199a9e65e09d536333514d15f5d8cc54a68a51566daec952a4745289d5388e9bd57351169883791b195292d0b95091a8b8ad7626c5))
(k 7 10 0x12625d3e4bc4d549979ec9f0af95c2d4b051175491514305153254453e1e4971268b94d4fa16a152b3441c41cde48c9345d25722e54941c1ee47254a90525e4fc949292582844aacbb4d0954153e7d15e4a9134ac4ae9ae314f0782a358a315190589f45f91aa116ec5a6c1daa4cc991625b957250f683a4624cab39a9c9282ae4b235399c828e39a92341e4a792462472583abd9af1))))
(br 129
(br 122
(br 88
(k 7 12 0x29c910c2234fa5399c23ca7429235120e528ab29d9e7915647b0423cb74c8b73ea745391e0fa46a9cce20f1d11a3ed36a22dd3aa90ce48dae45d1e33c8b8f1918f16799c3d99f513054e950f15383eb0d9e3c56e8b11d478952b43ca9662475154c4fa7d93113a992569892f9b9f49bbec9b915a3a0f4f258a52b4789f536304b72633507d3ca964e9f)
(br 74
(k 7 9 0x19e9d14e4baa442d1e4f9c627cc3274e353b047d84ea9c4ea5d86ab0fd4b88b27c45b3e8630c7ea6a9f09d3f66acf7d89aa5c61b04a0c551eb90a0a2f214b89f33e8614eab14e858a791bc6622ac3fa7c8ba9c354e6cf7d89d3c5aead)
(br 130
(k 6 10 0x991c6a5132272e3529f490a343e9ae13e8b30ca7609494e64629cd71f59e9d2669ca4607d5ba759e13eb960c745594a2ac9f6298626453b8d379c8b715671a9682286a914ee314354b563b4d)
(br 60
(k 6 8 0x559734114da5c64314a5276ba36cc429d8a528a5368538cf89a95fa29c538a767b0d3b351325c8b9528a53e92345c2e65f6d468ab2e448d2e6797253b0d3b21)
(br 137
(k 5 7 0xc32dccf0ab4b99f331823054e13a97618c12e4d50c34b94e9d67cd433e3a2a62b2f)
(k 7 12 0x15a2e54a970f1aea3a8aadc71a6ea713234d4a2ac42ae455b14998e899304a53e89f33d230e648d366b99e6f24e6b8bb4dadc5587d6aa955a25ca712ec314eab107409432d6a1cc66a9f1174094b50e6acf14f232624bd0723acf48eaa0fb2733cc6b72de6792f27d4ea54e83ed56cf1373c53222d3ab713a22d765454752a5c6294a2ace35688b26a799dd3a314c346a9cbb21))))))
(br 126
(br 128
(k 5 6 0xab09f13a979aae45389d618a730cd567c4c52a2a719aacd)
(br 152
(k 7 12 0x9d3044dd123ea943d9566788b5b9864d53eb9186678f12756e29ccf30e6b1308d2564da0e7d8a88b116a10d32468baeab4798a9574b927646859f54a3ecc313ea10e34f99ead9aac4538895b856bc42b4ce51e16e34fb341f572274f1539e635e162e4ad29d9e274f10fa7dae53e12ea09bc4b99efb0a091b4748d5aa75592b0b94b9ae9b0549bc37a9c59e461be8e9794c1d8695)
(k 7 10 0x216a59c947099c2d4a55cde52954140b96199f35898c32dc3e9162573909f4ecd586b9829412b59a09f9aab425ccf48e723ee6ab91358984dcd5398fa5683b0d2b550a730c618a756b3e6a4d4a516e52ab59a42cc314a8d11f67ae60a187050a7558fb678fb4f84bae4ab61cd46090b52897558c141d8647d0767ca52b49)))
(br 130
(k 5 7 0xa09aa5cadccf0cf8f8b93144756eeb89bc43ac58a56925c98ae3)
(br 138
(k 6 10 0x1e4950fa2427db6ae413eb983cc425447a2ca779c6471c048ca02d50b729e4222e2614a7d14e8d2ba2ae9a6d3c846a9cb92ad2ac516e1cd4e1c66a9569f18655a9cb73384dd86a72dc71a7cf2cd)
(br 142
(k 7 10 0x7192938e0f210f14854942a6ab11566781bc53a1662f15bc4c90a26c514183a2613e4788f142cf45ac632d511e5b90761871bad4e056bc6629f2dc46427d5b3178a9cce078a655a62a7cb713578a9d3acd)
(k 7 11 0x45cf309d53aac404f153cbc5591909575a754ec313a8c84ebc6429f26288a3209bbad87190eb4fa5e61a46f153b3416ead90a0222cfb0974a96ec38c825ead335f7110fb30e9a669d61f6ad4852e0b17d9869d67c64274f289c066ad5))))))
(br 139
(br 122
(br 113
(k 6 10 0x1510c14ad0460a3c46953310828f2295625f172c3459769f045ac4ad09f5691a96aa6621929f2a62a29cad60afc4c54f544de26a98a7cc3ab8bb172619e4a4a55e61265f127270a55c95a7330e8697)
(br 121
(k 7 9 0x4d44b98a47c6458896305862dce612a7330d2f3708d26a8a9e53e254b11e48aa355e0ad2749f2122a2766a7923230e6a8aa552eb9037cc4a785d9e6a2a54f890a32a55787928698c842be8298a552ed5)
(k 7 11 0x263515249ba6283102c315d564bb4189539d0c33c9f2c4d5057cdc98b559e7319e63a187ea4ab90e7372425897f1b498a715e53b045789d15e53a54e629c9d2be96cf096ae4d53c85ccd5fa9761bec618a7294418e6af15a30d3a13a936088357a542bd2a58aa66e53d5b1cc8f26661a2e36d7)))
(br 126
(k 7 11 0x254529730519e6a89552833e6abf0cf29652294cf9aa5692fb0cf2960a4ac772e4a113e50ab5622c4a127ca914224df6ad5f852bed9a173150b95794f23186588d34fb046b8d35789babd622bd3e1a6418e6af85a945f8c332b3d2b251724949aae4d55f99b01)
(br 125
(k 6 11 0xeb26222c33ca7a5a76321e456afe02d533462a622b6c50bfa7b56332d1725789f2bd4a609d61e4952c4aeafdaa0cf39a54a709557a0c2fcc679a2c588735fa4c20d726aa7d5a2bd9b25)
(k 7 12 0x38d8a4d5416ac642848f3169256c27cfab928e9c89531454a86a2a0b5461cdc2ecfa5c94ee392c1415ad55f89f4559a152c329c5051a66afc4b94f50e2a52a7e0b0112e3348ea2aa705db363a176cd8aa7e6215d9792ac504f91eb1969211e43ad5e56a566ad58c8b938c3c8af4ab14698952c4ae9e53e2847914ab12555ed508b25e5892ad35385c9c68b34ceb4f89557ab44f8d557b364af3))))
(br 144
(br 122
(br 79
(k 7 9 0x4bc61c6c9d89dcc5566a87d8db4c4e9436786789d53b0e5e58c8b34e76fb09cd052e29e5e23b471a63c91b2f98a2ae315b6a9c62633520f4193860cd51d1a62da6c2e4f2c39b9310af3b92e5bd6c7195715a18b913729d3a5cbee76f3)
(br 69
(k 7 13 0x3c4e30598389713953cfaa7719470b256c1c71a5cdf230e30d356afc3555aa7a3a4c23455e46b94b8a3a3444d2eb983b0c22a8d719076a823686a3b8c57a0e98b543695a468ad234b27dae52e1234c51ae312e46b554ef325e61b5c788a514156c1daa35491bc4ee13a56d54c55cadc2c93b7d861a75aecf)
(br 84
(k 7 12 0x2349d91a9cc303dabcb713a974c846c55874304ba3586591862b56e1c669a64c35f86a9c678ab4799c669a345b98646a754f311863ccf138c9d34d4e4b869cdd1b5b9f42ae76978f12ae464bd2361b5c30d3a9d84ea9e5efb)
(k 6 9 0x3ed2e67ae44c9866aabc1fd627d24650cfbb6a3424c9ab3df633cab5387da9cd710635cf2cf1132467927a5d869d0469e2a798857d04b22ac9792691bc5ae2ac274ab53bcc79a769333df6ad))))
(br 125
(k 6 11 0x26467a169310b33d5e3c54e3cd0b498a733d56950f197a2c9b9d63c55e126f126aab93a7c2acc3578ab4bcc3538a0b5ca745836d353528641d864f4fb142acbf097558ab27586a70f33babd2acd)
(br 120
(br 69
(k 6 11 0x6b83eae60e92c14aa8e335e621d629d0771cbc2560e98a86978a72c68ef392ab41f64a2763214f311472de4aeb25e88931a6c1d5ad50ad29d26234d72bd8641d3e1b4ad2756ec5)
(k 7 10 0xaf274d5155899aa15f2f92ab4628a76691f12e53b8cb6c1e0a1627d26446a9caf8a866a9cab0cd53cbcf333e4a95135668d53363247c9d5c8d5262cd4a838d7305176d53e8839e6d55682c5aa7d0af448af4ab34759c62bde6ad92828ea6ae4bb3ea4a2bcb961b8d8a9f))
(br 121
(k 7 11 0x9d38cd52e419a89d563a9a9aaad0ad5b8cd57c94233096aa2a232d5454356ce50cef25578ab454928ad27632d553a5444d2912ee3173255685bae62a25f070972354f3114f2528e2b52e2354f196aa2c38c22caf5c87f55c955a0f3258a89d11f56aac9893792b8d9a47c9b86fa0c1c30dc7310793e92756c94619622828d5c847cdb4d2752a0e24f15e9556c65aa9f)
(k 7 10 0x22c45a9c8aa4a9f1aa9298ab70d56986aa2a92a7dc72f04ea7c95668952e5aa0a6a8e6f4aabca762b0c25f255689f25497c94554954e847e9aaaa5d5b196a89330c6aadd8b091860b129e9a59718c30c33ec1d7216e29c8b61c1d8a23638d3ecd09f52ae42bc9f36a54538e31aa5cd1d3e46cb93556e7d186354b95bb164b05)))))
(br 149
(br 74
(br 126
(k 7 10 0x85abc9f216770b1949aaa7126919860ef230ae37c2cc35790b30ca54553e0fe8a982c32be5795f929eb2353b8c949aa24d3e2ab41283259184994e57ca58707282253775055626cab416161728aa0e60ca586d7)
(k 7 12 0x12515a6295d25ead92c2430d72628e3a492326e7194ec333e4b051aa668a75b4918a77599f5d8295d8a88389f75cbc5595e3354f230671ae8b2bebacf92bc4718e3355a66195e678cfa18cf29e6233c18325455c6a73e8a742c4bc57c2d4a60a2ae3478c318267c9497c5461c6c5892356bc5aef5))
(br 84
(k 7 11 0x14d6ac542de82504c35c8cd92c1419ab78282fc9f3b94d2754f05052abca727cb2cd71c041ec9f97a2a494ad6a8506daa6888d553ab94960af118648cc35f833b35054f8274f7235394119b291aa416833b28292c8c91a8294b0e0e30d3b6bbf44bd23538d35b8d50ce2bcee53b8c92c1e0a1f478c553114a4f93148d4ee323678b5d62f5)
(k 7 11 0x2fd0519a494b982c1c699075890720f1b20ed582bd449539828c366858c244be4b056abac455ea35485bf57e216fd0bb9894af55882754e97a17011868884c4da672be16fd668454cf370af334bb4494a759dc45586275d6a782b8c1f4c37a8c375905105a0cec82a4c2760b3319a2674d4e5415260ac383856afcb111192a6acd0af19ca74480fa67a6b162a75c15c6f1)))
(br 79
(br 125
(k 7 10 0x7ea25195cb542949d5cbd45c9e22e5196a8af2e5ea232973543565ef54e8ab2e45ca36f53555a24e4b9e2af0793c5123c5eab913a55972ad7ea543b92d274d329e324c5fa4949394a67bf4429166994f195684ecc4428b63ca9425b3741b3deab10f12e4da186f146c699866792e957e91b126b956833c974abf44bab433c5dcc68e938c34b9b5aabf)
(k 7 12 0x46d3b0a74dd279da36f51254c68e284950974aae58645498c6de215abf1434ec16021625f92546e0b4717e25e0ac30b91dc3b9b69a1de632f7ab8c0ef436a8ad92919274cd788cd828e3274ad80bac173196a93a7a84dcde61b14d53d48c853c658a4c5ea9d13749e4a7a8978cab49284495b27186b98fbf52a1873711256a231f0d515ef19383ccc4a59bc959af3))
(br 69
(k 6 10 0xf10959291d89bcc227233cc2552ec3719136bbf44bd5a25cf31aa5f962cf7ebec8997e1869d82c041ed4e24679a5d720df23226f33b92f7d9aef5)
(br 59
(k 6 11 0xaf126cf35c19af33d50157905678f56b9bc3ae0a5689d34cf32872335c69cc5ea13ae380a643364a808f53f4f1988cd2b4b2a72266696240458bd55644ccd79a5e3f456b559efb)
(br 49
(k 6 9 0xe31e675c950124a61bd44c9f63ad86bf17e569867db3c255fa5692f30cb17ab5c8a86aa06462b49511379a4697a74f63545699a5534c61a7512354ad2759ea7)
(k 7 13 0x4ebc44c58630daefd0ad53bcca795a668a725ca5b3dfafb0fb4b861cc54e30daef50a70a771cbcf634c97499013d4d30b17ab5cfb5589519aaf7989d35c33afc9687da84892e4953d53a971f67a8f3a687b75abd863f444b54355f6ad0fd7da759e34cf113afd13a0dead53bcc4e9d6126ad3f59efb1e625d861f661a5d3a3ec4b9aec39692f14f2369bd49f67)))))))))))))
(br 131
(br 95
(br 114
(br 84
(k 7 13 0x814342bcf64347b45a820f70d7dc8c34c8dd5c9babcdf1707ea4e2be670d3d88695e4bd2c7eccd1b8bb2428c7ea2c518e7178d846a8c86a2e66cf1d66987d29ce620c7593b54ca72a74193a36404fd999cd2245d2e48cd328aeb0e71b080a1b695049a505052e50d1b87d2b50daa8829cdfb3345adc4ed4693892ae50d758fd8d90d14180a22869348bbf6669f)
(br 86
(br 147
(k 6 10 0xcf2a64bd2331a1c4288325629ea673488ed4badc889092a69721a88a12556a6958c6739da4c4292e9f)
(br 165
(k 7 12 0x31a1c1bc8ba4c9f5189f1f29345c6c458834b9174ed262bc974383dd4c49cad1712f48eaa7ea2c5195e634693325c34a8ceb4fc344b8835b8971daa34f89ea83171464bced26b911313d1621d2e2467b57b54318f667845aa72f0c6a9c5d0e267472373b4ac86a8a9e8c6495fb174987c94e8b1d67ea44769168ba5d6e73)
(k 6 9 0xb70c645a34931418d9119984396eeb0b745cce5e34c2456eeb1271bc09cc90941425a675849ae4699fa1eb3baac366624c8d27c4f96e499fb418da148f9fa3ed2344e424dc9da470d3561297)))
(br 80
(br 126
(k 7 10 0x4cc46d333992e22c974fd1c24c4890aa739884a82a99ce3613e662571d69adc126469cc97a281925b90f4b39c96821aa7325e7b17025c8ba0b54f624e7f25d6e5043da544298c5050a8b4383b662a0a1463c9d1b23)
(br 118
(k 6 10 0xaf15f1513b49a46899235786f22e9333d474b1134396e4fbac45946116b98a84990e8b0e251515b0c5ce64dc458b721ce651c350b33039d4cf654d26073a9a4e56494af10e853193f27)
(k 7 13 0x4547ca0a1ab018a91b4c509203151024ccc74f8eb1fd6e276c749c94db4d081a681fd6e3e5024fcdcb916e4993f1b369153e5053e8939fcaf22a8b1f5ab3d2964c5251ce360a7a986369addd71d12514ed34cd6e2470946c438f651d233cccc4fc9df70d)))
(br 92
(k 7 10 0x76c7cfb43a54918b74ec16e8b7ec8e66216822ddda9b2965068e0d2a0c5e6612b0d3b51d1f676a31da418799990d125436668aa4eed3a8fd0c728e670d146fb2664be4eed4a88ada4759db41414495da3b6827929693a6682bf4fa9f)
(k 7 12 0x4cc9e735b93e7d1ea8ca043ed464fc6c328a727cfb0d0f54c47d9b9173ee361f68b89d9ee66af097454b2a386a343f92e2aa7da041cdf71b13645ce652d159dc35469519e117333ad0e1cd0d10d4a8f93eb1d2623245e1a8d0e64089586a1d5e254266733a876d2d02cf0fa4549da36999cd2a9311918f311270da592e8aa3546214448769f6894351a4aa8d3ec1)))))
(br 99
(br 79
(k 7 11 0x4eec7253eb54b193b92a663cc349287999b346a99af924e24b27456761e4938d8aaa34aa9f49d8deaac3666f50de1372b2172749bf428e4e58c588795ca4e564950d1254360a8c93498a327a8f14ae4a5145cd361a7955666ed)
(k 7 11 0xcd12a46bf425562ed14229dda0defd11b46bd4ed8e89980c5c808ed4cd36265460f1669da0fa50c751aa337c2c2c5ea768ed1ea9140457b4e1615e5c89925562ed1725055225562fd919ec2247a9f63a1da4887d8eb054e40476a6d723e4869fa1b50921a8a965db2b0650e645bd51a428ed11b9dbd4fb1d093c748d11b8e9f445e7699c35ea91588d503ad04fa8bbf54293))
(br 124
(br 141
(k 7 12 0x28486aa4a09530512b27e4a212a109327d43254c5fa4949127c498a961cae1a950439268d1229527d6222e6f30cb727d52f521a1a649c34f128e8089330e567350b5448d162a492b3c9f5187d8a11964b5312aa32768b0a354e4af1498cf21c48916b71aa928fb948a3aa7257ea4ce6ad152808918695a13f311164388739c352acd)
(k 7 11 0x1ea2559a56c8466c240de9561a1627a50b56462469515ad5848f5334d511a48daaad90850b54cd242ad78abc2b5ea15ead6a92b48c2475586ab44ab342555e56b561224aad354cd7886ac8ca37ed2c45d231272b848f1828a97a8af24aa16a8a1116d5216194d59186a8e6a11270d8ba55fad3))
(br 134
(br 79
(k 7 12 0x1f4ad215e215b111eb170ad789eb3b2784650a8abb6af331fa424499e64e0838587d33485255e27999a5c9d8793f63622af52aaa397c1d48d1f495aa9fac39985f4cc7aceeae2147d55c4999276c543d4d69193a8c4ac21a372761828b71b5c466620c35a8e765ac30547254cc51bb43ca5e8eeb)
(br 69
(br 86
(k 7 10 0x46bf4a3858bb4fd919bc699093f6467b063a991b91a1c8d9a629c6334dd6b70f19da369308d0beb1918948edaacbcf60e62fd1d17499532ab230973c6a6934387699519276a38a3d954d0874597bc432d556f33)
(k 7 14 0x3aca396e12661d1cb748dfa7689319a42b0de32b09b2c4992a44999f63958b91f465133454fd3c59e4984761d8c5c962872362a4b10deaf99bd68e750919bcb730e8e678aac8c1bd722aaf53c562cf06fa3837d1eaac316254932b799a0c668a7285aa30c4cd86cd75899a764ce5ecd78824e569990f17087329ab237e92f22e49893a3ccc99c8dea91))
(br 74
(br 149
(k 5 8 0xaf42cc30fe1cd0b69a4c69c8c24ce6579a6f10a8b3cfeed0735395eeb)
(br 100
(k 6 10 0xa92a6a72a68bc6c9da1691856bb479306a68d9fc84a2e61a5c20cd23a9170c11e6668db3c4ce128db0ce642d3b45cde2133b22f4b49cc6a3)
(k 7 12 0x1d67f25c45546790e615d463fc6c0a6878babc1fb17519d610f253b47ec5cc357892ccd27213230589530b99bc4eb3b6aa8312358a2e21269ac4f60af2864a1cd4e7dd4c57c5d0e13391d54fb3ad869113b48c33ce62172734d263bb3839b3c29ce6871a67b1253b4fe519828d9a693a99231cc4999ea30ed91abcd33acc6252f54251b12625d0e25c7346bf62ead)))
(k 7 11 0x46b242154e51b043f92e5195e991463d4ed4dae457a36759e24244dd86eb8e83fbb65664a844899233c699ec63568d31a72f1554cc2de24ccd32562448366b0dd610a46a8c859fc42ca2c8d1746abdfa4ccd31f61ee67230c93d8de7d91b4cc2c69adc919473266626e36c3236133378c68d57c5deaa9))))
(br 139
(br 141
(k 6 9 0x2c461aa43ca7c94ab5160f33b23a64b0d4657bd42c95e51846a4d5a1bc9321d42142c328d3e27afb0de1cd264f90ea14a81ea7d17d868b2bc325865b9cd52fd)
(k 7 11 0x91c7c7ea847aa8c66857ab5ea848b93d62a4dca37ed2c5190128aad2e48aa0a27d016aa8516282829ccb908d37abd5223e5099457b548aae4498a19ba824f549829cd2a284b9065a2ab48aa7c82857ae495a868a810af82a2a957687322c56a622a4b6a8aad4b95f471294b8952a4e657b24459024c553017accc142730879985949ae450b541cd622e4d5379263eca143a55fad3))
(br 144
(k 7 11 0xaa8b93ea5416e739784c94e45adc9f8eab42b56e106956193ecd09f264956a89527c5794622c9569a9b2f12f9293e29699c4499cbd16d55689f12f5b851c9442ccd3ead2164fa559af125e46cb93260a48d9afb1479988b9193346d3e48d4b46c9f08db0d0a4caa63a2831d1418ed1c69cbc4692a2e49985f1f682d545c8d5af5)
(br 74
(k 7 13 0x88b344f91161c141a645ccd1b82833c93459f51f284d59e9255692566bc42e59e1e25cb3c619ce4e1fc78a7c9b90942916c375bb4494fe4f90946ca0a0a8da2c8fa52a3abd862bcd3858c30d537b4e46fd)
(k 7 9 0xc31da30e361fb050fa6695b1146de28b05c88578c955a1e4b928a28e7d8a92542bc5da46c1f431a864af166bacaa9451552856e2229f78c955a116b70b7aab0d9a22c5b88b61c6c51646037d151aa161abdfaa9))))))))
(br 87
(br 134
(br 139
(br 126
(k 5 7 0x1693249bb4c8dbec9e8396b28da29452673d4b843ab59b23)
(br 148
(k 3 3 0x454a399333)
(br 60
(k 6 9 0x255155655125634dae336b23247ab5e6684a2b3d2664642549f20e670548e8e0de41c152334e5745)
(k 7 12 0xd30a337a4412a54a67053792e50a2c254de4554b1d672d14a2cccea8314552dca8712aac8a132472ccc72c25159e9051f66523495a3aa134c69c24698e582ccea20992560a6f13a8312a4eb4c4091651ce543895395062048739a8434cde394e68da29348ca0a2a48d69876d2c9d9453966e91a845692ad3326121597c9da91a844f87527c6b93e953791b051eac934e3634e2a63))))
(br 117
(k 6 9 0x9984bccc92bc68e4241be670515af13ee769f1099b9e24645492f059993b4cdc669adc9988ed4e6e3c68ec3)
(br 106
(k 6 12 0x4940f2468de9f14283829a60df6351c3799b5591ccc69c249191b6192b55441d1c97b4c948f2aa856aaa6f45c8e66f50de6984a9173326661cf646fd)
(br 84
(k 7 11 0x2c5ea7e93a3f4f556c8c509fa08b264ba3acbc1d52367a55e32519210645a34949ee460f68d34c4aa84aac15f2253237eccc11af528ea28839ebf646648953d60a2c5050ea41a75e2c310b9384453e67ccea649e7630c729924d29690a4e99d565e20c45b3c90a3620c8b999bc7ea4e162b08b256d56667b9184ac8415b553d89567ccc4bdea61c9e52fb)
(br 172
(k 7 11 0x4bc21d5b231a664943251a664c244a94223478a853e3c52227592c31662345c89f50c9e0a2971f0f26b92218d5b2746de227c48acd92ed24648e8a849379092fa5835c8c2566ecf8d859a448d122c325e85a1c35a169f93bec8da4e6b9ca11a31522c312a255ae4892746d5aed7889dc544ba6f270de3b66f1b2763b65f4b6490b2132f698a9cdc0f246a7e4f3b13b9389fa5cbdf63b)
(br 29
(k 7 11 0x10b0d393869c7e7a49d4b9bd4c32493c15da49df73b22a788415db378d878c94eda5d1c416663247d992cf2dea64141ca95379a661cdc1bdf6829a664cce164a430d9333a388d1cb05186f116ed31865684a91acf6b9cafb14b7d9495552599b265f6f)
(br 163
(k 5 7 0x1e32312e48d1733192255e3250979993312f234596631bb44891a5089178992c3)
(br 151
(k 6 10 0x50bb43d98631bc42851a1da8730d2a3c53b55212a28f11e2edb18489ec789da8708b99a4e751da8daaab478909698cf7db5c2928d11659a85da7db9448861b149d4089128566c9)
(k 7 10 0xf132420a64d352999b3c648fb67869ccd6f53105729253b4c39b9451f682d3472902769934915a4a8cd409da64d56670b0c39e8f1a287d9da95276aa2dc3b6164f5f28727a22e8a7b0ed319168d569554f46327ab364846521aaccc25c8b5b8a125d0e3d87718c8b46d143dcf5cb23)))))))))
(br 114
(br 130
(br 92
(k 5 8 0x5092a2ecf51d10e7da7421cca27d2a22a93d05454e4eaed29221c4fa5672fd)
(br 80
(k 6 13 0x45d239ca4e811f23d9cc21cca40b544558e26693a045b8f6739e9b491a4e8aa3423281355d71d043cf62e4bc877da7422e739993d4664e8abb491885c76923555345c6ac8e7afd)
(k 7 10 0x4fb047e87b3e4e6a50fd8b8919edf69d11a1468d1da73528a713910f5532bb4a990e4fbed3b1913a31c9d2a4d58f89d31cd5918fb1f69d18e4e5024ebb63221c47d0e730d228c834f8379a7177ca049d0818fa4637b567a9511f07148e3ed546885a3e91994a70d66bc5d3b01)))
(br 125
(k 7 12 0x12345c4f5459792f3ce4e13b2791c244c91742d2f4382b53737a644a865325174c8fd3b542873983269a285da4d13e85895a9bf5021da48dfa875cc949da463cc47d3f3b0ed92c5e964e4b92aa9d9781eea6810f64fa767b19091ab50e4691706f05d32a1d5a5291f42cf345d1b45398c522e91cf448e8a8d408504ba2666f4fab5721d6870e67b48c698e70b09fa5c5c1eede4bd17a2bcd3b21)
(br 105
(k 7 13 0x106a52648e9fa35ca19ea048d0fd1ab3d998990d59ea94c923696494a34bd21858c72e42567a809fad5919bc274d5486464cd4149450be45cbae5e7b132528d55693a2b48ca42264a59ec7cba1f292d5492c7c5293246a852af313a47cd72e8a12649d35adc5c901495aa1cc979f2812e44ce5e8b9e6d59e8a146925173237e9173cd3a87)
(br 100
(k 6 11 0xf5232ed3f4285da4f5fa23292a3a769faa1315022448926459cbd2112f7694b46a1ccb3706b13eaa3f48faab1944855696ed47493a9b093f5423cd8a9d)
(br 140
(k 7 11 0x13b5513aa5172255aa45d3a8e8eb45ddb4b0e6505aa4ec842cc735691f5c93a2743da054a2949d255ab3d1724e89d255aa166eb2429ebced60716aab476a76aa08176a54ad52a5c1aaad474aaa8221e4aeda591d24a2c3253abb65e0ca8720440a7ca99ec438e240b567aa11239ca2a33d1748c8b8717993776a548b84e9ab3379a4676a1e9623b39455559785052345c8ba2bce428d)
(k 7 9 0x14b998971f2739ea4f090b7294d59e9db152826aa5e0db3d0e6ad7c9fa24e39d648acbddb250eb9e8cf51c749e84ab554a354ed1da84a76aa2553d7e8928d59ec04205da4ec2451c74929463e4d59ebf542202a522212b4115a593164355031eaa959cbf51b23))))))
(br 124
(br 120
(k 7 11 0x1231428d11b10f234abf414b91cf542d512924291cf52acd11f46d237e81c67b216aab490819c9f46c868a3341be828d8294b48ca3a47219eb140bcac2a59767aa16a84a9433d628cf10f237e843c8cb71239c88990a363cd233eca3a59bd5b25)
(br 130
(k 7 14 0x13e95a564b4d22e234a5a28a12729593e9531445c37c8e72a54092371891d15ab3d3343552a1f68d7a8894744dd12cd12b338e34fa358b2109f4a98a8e88ea84a0a3a9cb151a11ac566c6c295121ae4ce3e38cd591cf4419a62067254c952a2ae99a0d3727aa924699a5c7190231c54ce7175292346ce542fd)
(br 105
(k 5 8 0x1179ea854a13d40c8c35d2b39c5d2afd1214f54af51217a93d808b31219e9fb554a93d3f542d5)
(k 7 12 0x1aa1327356c9462c749287345e7afd23a254c5669fa12afd315c605d254ad90cf4fd6a93d4744a8e39e9aafd508c51ab3d1214f50218a2c92e54c85aaf5474aa8a19ebf51b2314a2c7373794248ca18d850ab4619e61af214e5033d6287911a56ca452937569393cc679e67346c843c93946c6dea0f340cf59afb))))
(br 144
(br 122
(k 7 11 0x11d038d55aaad10e5b8f661a7454854d54b22b58a8d18a27c8335d3a292a5a8f2b48e3b0513e2759e275868d8d523461a7426566ad91bc46b95a2648711a8e88d2ced5569be465b8548c7a0a3463d5463b5de6d31e64f8da2e98a2826d5282a48b91a2e832829f15b5ca8af34688335c9f26648d17ad917a5bcd3a48c3d974a0a94aa8f345cb9a08d348de26f1e2548aa4bd173cd23a2a355afb)
(br 125
(k 7 11 0x459ec194b93c52a870ca3cde2990f34bde29f23621697d14e6a5037a255a45c8ba7c27592c39eb144a86493e812e58a20c9f46833eaa8335cc912a62a7d3b05095438de2ab2324b0b41842d23aa885bc4599968a8712f42ce632a955a51442d2f4abc5e6cd)
(br 120
(k 7 11 0x48c9f08ba3a46f34ab5425d1222cc32567ac50956a86732431a7d8a8d095315aa9d2460a7c8e7a48d2ba2a2c22de6a71239ea65aa27c698de4c92b2f132264d527d2af392ab491848daaad4c94e2244fb1586445474bc4c9474abce4acd)
(k 7 9 0x11a9eaaacd11ad50c75285cc955a2b51f12b556ab4cc90c78a88d12a18516ad2744fc7c25d5a4eacdab1914a2e4956a846c5c6abccb756892ab4c5648629ab1724a2548d8acbe321c49512a6b13ab30ce64b160aeb))))
(br 139
(br 126
(k 7 11 0x33499cf48d8509673d9bb244aa7a28af54953d5493d66855d43259cc8c334a94f48da674944895acca3a571f0ded74a8aba66832cc9cb5d7212b392a24cd239ccf44ba2a204958c385a46959cd841cc1cd072baba3628a6f99d254305125a0891986a956c67d4e7a9bbec5290e2358e2034514a82ce420a6f469ab3d4091513d496473928e6b9159585cac49ea36726f0b324685a84fb9ca1d2ad3)
(br 138
(k 5 9 0x6acf4ed137529da4f8da54b245292a6a98a5c9db0514a2a51a4f4b93cd2ad3)
(br 117
(k 7 11 0xc912a4e5031923214b79c667ad509cc655b25232273193ed2a252fba294552c64ce64aed11b23269d155a4644ba96a16a88162c7454850cac8c9431da289ea84c5998589865c9029513ea54745c8b94abb462a367305)
(k 7 10 0x628315022852b196acf42563247ca182bb482bd419f3d6b99233e723ed1d2466489f1929cd4df7250c99e8b091a1676132a5673057692923a3146b9eb244de3a31437b5c379ae7b0509eb264a94bedeb1b1a6296c59ea3a515db09))))
(br 149
(br 120
(k 6 9 0x12b1506aacd9e7990591a9c7a90b82905246957ed04334fd0796ac544f93d54c15421669d7a866a7c8162b0c1aa6f33d2a35467a54ba7e83793e95568992467b30c8894ba3a7d9b25)
(k 7 9 0x27c85a556266bf40de95162a9142cd7ec8c31494a2af53f4f2c922a7a859bd4fd3c86abcc5bbf5623d4fd1ea2528d8abcd2ad326613e5bd064e254528d74a9b48d27672133509669f1a6b718a6a93ac3758a712a1bd434119a5489f4ac9406fa2aa5421bd234ab0dfb05))
(br 99
(k 7 9 0x334ed3f6464152319a54bc4d3979ec698ed335e2b71333f4ed8282564acd3f4ed78a7c76876c651a12566bccfd508d511d97bd4fd698d53f48c84fa849592b343cc9f4abb5e23d44953e47dda274cd80ccc9293991bc450a368f93b92bf60b49)
(k 7 11 0x48d0e4fbc51d12e848a5c65d62742564aad78b544a646216c93ec80a5323939231e27d987298dbd48e9e22641bcda952744fa9637052464dd4523e92a3a21e5f4b082a55025cce5d62249d10e465254fa55e2ed1e64bcc33cdf6254ad3cc919e6d527c91a3648d3ac378b34253538fa4e34e361f692d650585892a1249df69f0a36489578b3e76fd))))))))
(br 103
(br 129
(br 125
(k 7 11 0x13a3f917231173313a4f8956487356cbc0c34a963311064895b3d918ad21458a7aa51660cf47539169594bf45c92a988ad28ab91e25ca5622284ad2943993a4bd6661a565227b234cc27cada2cbe1aed13a1069d27a671fc58a2e46122b312233a9c5392f59a7458a2e522548d29497a2e91a74aa91aad90bd44365e51c9125ead94858a7c4e9114fab67ad5)
(br 120
(k 6 10 0x30c8348c952521534525646fd0b12e4b73261a9483383ecf4f243516b114e22d869d91bd45b9662a586d5088a4694a5566274a15b88892359a5572ed)
(k 7 9 0x548913d5628b0d643516a71ea3d52213afd13af54354ea32128ea1a2cc2149545946c376a8499848d669da585bc5e7a2b51a22d1716f1d50c6422e53a76724366614f290a360c35ea2631b1429d25e28e670d7290d1cc9d1ea86a8c4f82cca50d4aab4435321fd4252d3ab709528e1a2449594acddac9)))
(br 81
(k 7 12 0x22c485ea7ec5c2a55b0d39446e1a728e5212b376a8411b72ab446d1550acddb192661257e9da4651ac1408c11627d35c5292a3cacca18d88b98676c6d2713e72cce1a434599e48696259a0ca14ec143d4958b899a561a1fa8146d0d72846d2a7a9372a5fb1712a7a9fb0d56894a1af50895288956bf4a581bce6958dbb566c90419ae2667d4fc35623d414264c6e4a76a5448dea76a7566f1)
(br 141
(br 69
(k 6 11 0xed3950d1caa104f566e576c6411a7d35ca1142b3a589315252accc337859b9647050b12cdaa3e5fa4e490b5c599872b829050de82acdda1d4d727e1af1082a7d725893924566fb)
(br 63
(k 7 10 0x92acd137ca844f50d2cdfac90f9598a13f64b050f9598b92c495a1a7e9aab392bc42b52a324f148c4fc161a2b5ca3c427d2ac91538a9e2a159bb43e52627305484a3c3451e1a6a821d432556be566fb)
(k 7 10 0xc37da7c649e2414f150890ae47cab5f6931927d8ed7887893d7da4d52105619daf1242fb4eacc7c83ed2ab161876c1416325489aef103eaddca54b253616e56952c917254bc4548b93e8b92a61b051053255211b1721af956bed260439955a48becf13256673)))
(k 7 11 0x1bc831ca11ab92c9422850d378b91625c9f4a11630d41c14908792c4f91af21a5886a42b924286ac506f11fa7a8d50b2f590858a0e1a72c8c4857258bec4a8c95695213aa919282a46e55b8ed1e212aad64a0a93192589253b572834f8fd394828e5649e3254256620a7884aa9ca964c341324eadd92e509d828fd3959235492a549d78acce727))))
(br 79
(br 75
(br 82
(k 7 10 0x7ea7b171cb1532445dfa848165da6ac0e22172e53d642fb1721215c98f274983eb1c49d213eae546304c518a9d1716093a2349d90ae47a9f2c79991f71c143b542484629cb3d1ca3ca74485aa22e0a8aa3472bb5722e49d6083689530b555b19)
(br 126
(k 6 9 0x26f0b1495ccec5cd2e0b1d20a4ec8b8fb1cac99dace963ec4aa97394f6071f1f28290d8a87ab244e573058bccc8687921c76a55054e8fb4158231c7d9930d848c9216fb0b9a9c15cb27)
(br 60
(k 7 12 0x12b0d1ea729aa3547d0eb8b9f695868d5434f166880a3290b55051f6e51f70d3d53ab310d50840ceb50c35da6a99a415213950d4eadc888eb45c88bb4fb8691714586bb62a43476a54485864352149a348690d90a760a2670d485ea27b3327b03484999f70d6a8fb1167d9b49d2624167a126d5a09f486a2a8cbb5cab9)
(br 170
(k 7 12 0x39472c644259b1d1d681cbc3e95a828f14259b1f09d38834accc34a8f1434d52649d2dc7aaa4fa424fb282eb56c842b4c735434a7482b968213b2109d59b9460c35f63ecf38482561a72ab5da1a44ac24c1095348e29d61c9c2255276927484672428b4259a12a38c0ca485b9a5cb270694492a2dce31f067448d238c853a1aa93c24979cb110e56ac647a9ca184716ac855a21)
(k 6 9 0x72ab4cd3d49ec244bcf1a29039e9cb111aa668b972c643b65e9e8e53052a66c548c878cf58a6a8b9334c58a8ad1f6b9729eb21)))))
(br 125
(br 147
(k 6 10 0x12143459b9421a7997c0c72a069099c485263950d42c434f2811fa909ca4be1ac95990981884b9521799fc8190b9083b4c99787985a461aa3)
(br 63
(k 6 9 0x7c92f86c943250f210d525eed929ca86872cbe42eb07976a1a6a92f908e53b4fd8fc0c5060a10f0d4f5391fa3e4f13cc968f1b)
(br 51
(k 6 10 0x2e6328fce4a93e5212421ca82ae672485e2eb061a9e938b93d5044295305a983c947254f45995305a3c6ca3a6646c7ec7eb20df1722ea3c7e7a3d64303)
(k 7 10 0x4ec408aa42b242b8ee40cf1358c67910d2a4f135a4497a76538a114a429e6668b1f28685693af39092545c64cbc85864c36773351953035b254649c5e3645d0535446cb98bbb49d93b99c34236ed435825688311fa5a666f1e572e57581e667111317a9da7e888a74d59ec5c3561290a221172186cbe064f))))
(br 100
(br 81
(k 6 10 0x1ca894688dcf52a2553ac1078bb52ab3314769fa3b53a47525718fd3b4216432578ab4454e24e98a495173052a20c871ea76d5d5b0d)
(k 7 11 0xb320aa90794dd4b49876c3456bc5060faf1598e31ea72872a0a7d2b5fa21ddab38d9fc90895ac84e9da2761b590f5434f218a729ad3a7d978e32762e1fa8ac5d2133876d2d210ed4e8b7869e271cbcff0311d45459b949ebb46191559c163624aad71825566ed0a92164aad788ed3943ec153aeb))
(br 120
(br 60
(k 7 12 0x3d4eb21a7e8eb929aa1aa46ceb92a8453a4a9566888a9c86c14d524e8da42f54eacc66881bb4d55090d4eadc7a89ec84456d63d515999db0d13b21a90d7d262427cc6e8e4ad0d76c94fa35486a4acd21aed50ac413390a3490a760a4552522a99a4a957e93324cb37a8931f4a8c961a24b3313d829455654d8a84dea2296b19f6826d2564b2b40c1dea631ca385903978a3206455d67fa3c35dab9)
(br 126
(k 6 9 0x3eaa43f91651ab48a92a31e0ab912563829c94c30ce81bb6364951b45a8447d25a88c32071f2768298676c9d3a2571528f2545a0c4a9164ae2a4cc639473b92a3e4ad0309598a4af924a61c36366f)
(br 49
(k 7 8 0x11b127270ed818c33b637370ed639168325679881a3667a387594663c96766f16e889da494ed1323adda9d418ed283032771b37c7c9b893b0ca78890331dda24a76bac5bb1c76a2d4240ca8b1c7598e81a2cdf2f)
(br 170
(k 7 12 0x2abacc724a7f15a4652566875cad037699c3890d334ed8ca4a8aa2c2b43aa4acd3b466952519f43ea14569da66956a21f4ed33490a56ad458869d45f12127946714ea0c3b4cd6383fc7c3f94725a88a33ad0307d58bb4ad24a90b34ce3b4cd1038ca4a90ab5166f)
(k 6 10 0xd64190d37b1c759111530d0833690b2563893c34939d7253fd444688d24acd3799c434f541a7420e66336562848a903869be5e2e41bdaaad06f97c3437b16428b)))))
(br 130
(br 99
(k 7 13 0x276a0c6c1c47d31cdd3303e94e76a4ebe282539ac639bc9ccd05f519613e5274b1724cd02888a92e462a9d2629c7e9f54a0c6b976a34668468a949c6c3e91a86ccdf238c8ba4a937ea8417249542fd9d90b21a72a2a7eced4626f1b1fb3b71814285336c70b1aa3e88ad3c972f0cd435f33b999bc9ba2e3f454e4eed95892bd4a0a2e47cc192bf6763b4b730460a77550ed5c96e609e66683)
(br 117
(br 65
(k 6 11 0x2cc95a4299a4e9d16259b540f27d3b49d959ca908c13949d8bae422f4595a76938a3d547999c3443666e3)
(k 7 11 0x504ed30c43642127413b490b0e4f5f0b34e892acdaa0fe7d5c917256ed86d2c54a1a4358222c455398ba427d435728d1266188bcbc95c6c95872d06368bce461c9ebe2cc1e5670d16631b543fae696a10c3508cd598a32cd0207f59bb48d27290a2a49515484fe549f57212f21ccc90b0c66acdaa0fa71485c62432b24b3b4ce1a6f))
(br 81
(k 6 10 0x3d4ed86ac4274b9a08f9434edabd2d271fa2e5db150c5435828d1fa2e4e3ab8c12e48b9530d99876c364e830b340861c6c6095333868769fb17484e5435722e5c66f)
(k 7 11 0x2a454a845c986599e438cc3428c3549bc1723d5627d21aed49925504a72856628276a743e90b54ddab94183187d7ea842dcfa4c9e4869fa7194f505666f12659bb6367f1864ec3cb0d267190d2e45ca345ca840fd54b0daa718fd284c55c84f869bc6190d1f57238c7eae50daba0e668b))))
(br 140
(k 7 13 0x454d53167a66c0c56903484cd33bac72a42435218a921818ad0f2b9a599a8b086bad82394ed4355aa3095799dac711719a678191716e768de53866a1ab1718cd61a1491758ed21471b34335d70d0ad0f2b9a5b944cd47a599a45d479ec0d163cd4b2c4cd63a846aa2e4f4394cd8093d484b1335ab33458ed405464cc5c93a61c9c354b97290986cec57d4b278e53549ea96af177589092a58bcc8bbb58e83)
(k 7 9 0x12f1fa395711db618ac5c8ba7a668e54948ea4ab17c8e5768669db091db158199c4267685909395e62e50d395da38cfd3b6364342e5db15819fc2127299b1d7992f2c5f214a12d2a49c4b42ac44ed1737b35fac7)))))))
(br 143
(br 75
(br 89
(br 67
(k 6 11 0x15507d2b5aa669db293f48690d508f326494a7a86a85aa21aeb629e44be967d897c3647090ad325057e8654147576b0497aa68592f869410fa7ebeced5c8a5d0497a8e2ebedaae5)
(k 7 11 0x49c93a0439642990d540915394d507293a6baa8f2574cbcc1d6f39e8c53546ab9472c144353d6a8e5629e532216f1649bc098bf6474ba78629ca991f3093b6c609982b94849ca474d57ed2e764254193adc0f2d51da7ea1a9523273818731bc2427937d8dd6c3))
(br 99
(k 6 8 0x69a95cb413b4809ca13b0d1fa95405521e2829f44e9caed5c9ec2ea42245013c923132f1668a11fb1d4060a414d30f282c8dcab7)
(br 129
(br 74
(k 6 10 0x2b4c9078b555a8710d6095a1521bdaaad2e4f61e2ad0e57ea1a76ae50f2315a3f43f4ed9c9cab9119729da7eab50f170f97288cab5aa2e5daf31925c87ea7552c3)
(k 7 11 0x1235ca1cb71325286aab4b943cf45697214ab92ccbc5089d43878b1462b54f239472bf46a941729e57231486b94a691da0b54fd56856b5448e628a8e53f4ed9eae54a6d1ca1ecc3628fd11d4f542d51424cb943cb156e21a769e443bf5721ca7eadc7287da1dfa76ae4c552a043c5e6504f15b9863cc8a8a2d04fb72cbcf61aa729bcd6a9))
(br 139
(k 6 10 0x1ca872120de43cf5fb2327a76a1a405397e89ebcced8c915435924060b331c61cb197984aa529d27a8a9e586eb12a234798a99cdcaa55c81cd4ae50e5529fa95568fd2a4a5b956ed3)
(k 7 9 0x5c92b0d07eb054a4256ef914e1f7530f7230fb52b4d721fb2334d6ee507db94f6246e534d6e61aa4858cd799863ccc354843ab4378c9264f6a90fd999d6c386884c8c3550d4255b337c83555b2324685b4c3555a5cbcdca4f)))))
(br 83
(br 105
(k 6 11 0x78cad030915891b0d091234be17ce61faa5234ad1fb2911b0d12254b54df170b15488bc952a2948d242d572bcc4e90a122e5399034344bd22e53784eacc86aa64853940d3a6ab94feb7)
(k 7 13 0xb33fade96484e57dc9c8c92f3cde213ac925ef1a5843bc4c90f15899a6710d2b46491b553290a3b4fd2130d4a98a7f9189130c1e26f56b344abb461bf4848a29ce2ee57dc0c45e96314952cce5378c578859c5c8bb0df6eb22e0f24e51d469ee46c7))
(br 91
(k 7 11 0x395032068324f0520620e4ef10f154966284a9395062cc59bc459c16363950918a769cac91daf1819fc3f9322665f4d8917882f9cb052467f5083960a991511e5aa25699a830572a8506c70d5588505ca4f5aa791aab15081f4f263b953220afd52886a0672a843c8ad58a449d3d82cd5a6a9caa1082a42e5a0a741f50172a64fed3)
(k 7 12 0xe522af330e060ad396466f206f369a6c14af31cb231fa72a1c6f8180de76ac52a3b53af12467690ea115a3b52ac93f8919ec7f0f14a9326f69acc4144a932f113a395323952a2661697b4cf63c4d31dab91fa78c2d36c7))))
(br 151
(br 75
(br 114
(br 91
(k 6 10 0x1273ac1da849fca09db55121a089d849e5d6b324e49cc7a0a1323141283237a80b2ad90d051715b0975b4c8a87d8483562b413b68e504ed4245d1e4ff03)
(br 67
(k 6 11 0x28c4347d275165be2e21a4ea2c86c5c8bbb6963ec899e6ed9391543606b924679845c65d61ce4e44d0d4446b246889fe06ad0a19e95a768ad3b4e61f4ed5c85d23288ab5aa4261ab3)
(k 7 15 0x1232cc7da2ed31dac715a15a5d15aed4c8b9409922ccb92b4a52585ca0456a34989f65094ea51fbcc07d51b04a903ea84c59b9016388ea7a7d6aa1ab31aa86ab53231ca72a4a2a1a6aab51a304a92cd0d6483eb044868a242d340daaad1191f721454aeb9529bc89a0654827a750d5692334d03206fb3b5727b)))
(br 134
(k 7 13 0x10922d03439035bab51d152d71334e89576b242dcf90ad35d16f199878ccd863c60635cc91aaa28f6ad2dda76b0b72668aaa4ea6b83796f3310f035681ec8799ab4b7266c34e8568f15bccc1ec6f56beda626676a1c29c95998fac360d5413b338c9034cd153d5924ccf56986baab3315a30daf277dca410ec12cc6a98ab7488b309d76ae5ae29cb32dd9279)
(br 124
(k 6 9 0x10935c78b344059a4869a4ce7a4cd214255ad5129818949aaad90bd418e4f4cd5bc066690c14919a681a1240d0934d6f1d)
(br 144
(k 7 10 0x3ccc50c34e9e2172fb6bc145cb5434de23c44694af3a6ab42ccad79b342cd8a34c7b5692379c7430d3a294aa9555b54a9d798469aa5bb4d238e8a88a545bec5b88da2a5211a6f2ddaad3103458b769bc55af5)
(k 7 14 0xd5212eb19a475096a8b77ac9c5c9525b8d54151d2268ebd46b8a579bb692c710569a8a3151d516123cc79cf4ed3d464a03059991d1da1db29649e6950f369aa62b1710927a10f3d56c449ec05aa14a9d45c2e4d591c04569928bca5ea2a21e2509d6eaa28b94087530d2b291930915b11768172f369830ddb2964a543cda6a98a86a98676d54355ead322a628c5152f594b263b03)))))
(br 99
(br 55
(k 7 11 0x232829014169a415da66a942550d3a922b1101394d352901394d33c5324750d39542b714a4152a3943b4e585c153239542b319a305da3d4cd43486bb52248ced8e8a5808c10d33e87d76a941f6468d72a8c2948d7689928469a363a8094d1431d3b48d798a11ea86b4c86bc52234c86a85caa7)
(k 7 10 0x404e5539ec275cab70f35396e45853ac4b73cbc41e279ac4789e6b94587b3cc79c8d4e062bce46a73fa3429cc629c669251631d919fde64748687d6a93a729fd6ea10a5285164d852916f3538a70a5799cc9b0e54a8e54c96e4d9ec9e2e479ac4395424eadcfed3))
(br 91
(br 105
(br 63
(k 5 8 0x3e542d5103485ea86a74494f5598d581a1aad13240d3a0652e4d58abac4568284c0d42e5)
(k 7 11 0x3e4435033eaa44eb9440c3eb953a87103408569cd520ba9121dcaa711635481bd47aab50d15a5290d48932e5b79bc1f2a1265ca1eb0343452be41ec7d509322854ee5428729f485224449ed5213253bd440d4ee54e8a92944ea3a869d44eb5c4347d549321729e9f54a3d53ae50b7a66d575890d05ea1ab211af0d78ab5164f))
(br 117
(k 6 9 0x12139422d4a2cd321aa5ca2d5229499729bc121aaab4c581bc41aa525da7f598ad275521aa18d0a3993a871154966e7f72a844858a2cd5a5489ea0a812a53a039cdd8a99059a067f9ba8439a75cac9)
(k 7 11 0x33602294a9729bc2a5ae10d56aa4def12424249d868a1325ca0f590a1a72c8cff271ca3b443b949e4248490142515a0b948a91572bb4fe3b50d08b2761a9109e2a4fe3b53a5550d242869bd16ad788729e4438f2435ca6f0ed3d532508c53d5220c55394286a45ca55486bb41f4f6e54e93c7a9097284ec34e5769fd9303)))
(br 83
(br 105
(k 6 9 0x3945693c8e8f51630d48992728d543478aa4e5569bc7a955868b364832cf47d434d572a1c484f97a84852a54b55622948d14a46c8445e4a950dea92429291a52b955af3)
(br 129
(k 7 10 0x3b44ebd44093ac51170d115769ca474ed43646a10b176a1a7a861a44f36290d3b47aa1a435da8d0aa6f56bc44350e0ed3950e4f1fe6e12a62c34f5918729cc7a895285da869ca4f18a729fcdec911162911769ea18355868399ec5550d32a1c424e66f56850c34a8bd59228b17435cafb)
(k 7 10 0x3261a72a1c86a2e6f0c92784f45cde15a2b4cd7c8ad86c8c56887728534ad92be47ac85e6fb45ccc3f94264864bc4f315a64bee420ed919e27da4446ab430df6166875187b3fb261a1e62cc24279a29aaf339bedcb27)))
(k 5 8 0x17d86142394c99993d0ea314b1cb6f0f14355a15af1435529b37852acc869625c90d5993d0ed3)))))
(br 63
(br 167
(br 91
(k 7 11 0x11d484f91233cd661534e9aa4f5057e9014f4f32372c9c48dca15af1285f206f56922f13247c837c15caa159c6c809ca7e8971ea5c8faa927462a660a265e2274524f93ebf491b9542c71aa44dea44dfa3d43f542d52758e3544e95af59088db55f20f31b10a28afd4bc8dcad3)
(br 99
(k 6 10 0x37a4a526370523a6ba021f23163a80a9cb31016688d7eaa47691d7eac4df2311337849a85663c5524951d0ed92bc4d31aa8e9da92c8d62f3)
(k 7 13 0x20a78c4c325ea8d91b78ca434e16fd0ad3ee160649af3d629aa82bc42b56645bd647212461aab32467eac5a68dbe4486169189310eb310f233ce4e48e3621c919e649ab443926b969b943f6823b4fd3c4b99885ca5ca79e86a9faad2c4de39458bd41ca9d56d542e662fd43821c9518a7991a9de703)))
(br 175
(br 91
(br 105
(k 6 9 0x3ea84f5095a3b0d539053d41f5eb21a0a74929412c606166f590875c8475ac61aad1fa8d98e46e1a7ca062c49d1d678ab642d52469e92b48e0a0eb27ab479a7642e5)
(br 100
(k 6 11 0x71a9ced4ea132746c485054ea36a90a7939d63f5413b636b32123d68276c0c3ce7a90a0a4743ec85d681850ace36e5)
(k 7 11 0xad3142572740e7a46d273e4c740d622a4f940e264947ca06639cb0991a8424b3b2732b48d8e3952b2572175859a747ac8476c343e9524c97248d42e5938990c54c93a790e5a09daa18dc141daf363921758c714f0d21a7910d2cd4e76a764e1aa7ad0494bb6061faad2722846f56c9486bb636f1)))
(br 121
(k 6 9 0x1210ad929daf10e50ef210d59e8d590c0d5a1ab2123aed59a5c769aa24f3724af1959f207b9ec9d13728699e325192e51a6f511a58966d590a9c3c6969087699af1598cd5491d0a166c94f53b562c7)
(k 7 13 0x728f13ae423c65639417258a561a549ca59c9c76a1249dca3b566970b31667917592ac5e22c4296f1929e492bf60ac79da4c7295240ce531ca98e853ab47898ea97c9aa146ed29d1a09559b5c7e89576b1d62206b12cc59a12c725c192b39393921afd3c50163a9cf607da9c34e514e51be48b17258c0c7da4a76acd0f23)))
(br 145
(k 7 12 0x42477869f223487355caad1cab91caa90ae378e53f4ed4250eb31e2828ad6a8f162845ab5ea1fad37c8789a622d1aad3261a0fc629ec6f12a6696219445a34c956a1e06a70b92a4f62a479ac4ae1fb1337b1c698fd15a64c347e9ea62cf6064342863669be4284d343b964a0b13e50f55516122aa6a89d7ac0c0977ea7a8756be44f58a7ac844253a275fa2366f9e8f590b9682b7)
(k 7 11 0x504789a7253ec3ee4e699294842b4c1868ad72c9d2e34c438df1b19243a4a7dc9d66105a09da970df3763c2ca390349475a0663c866e0e5354cda48f132642b331c9bc0e4ef3039a86a6283032ccde0a17cc94265f35369905141a99e69793872a1a90bac1f3253b5671b121a08a176c0c484e575dac72a2294a4a90bce6eb7))))
(br 55
(br 167
(br 99
(k 7 11 0x1192728e91d7c91d72c1489a66474e59dadc72a323942c672fd6991d3f5371495463a72cec469fa396273982c5c22a92b4cf14652a23aa11aaf18999af30d541442505486dee5a6862c85138e95547459bcc92a63016685c92a2c4faa32cca7768989723e5431d2dee50cd98c05fb23)
(br 75
(k 7 13 0x14b8ebf433513948cd2023555b3d3c50913d56bf6468ebe44ed0b8c90b44e3a0b9698d5a5bf646e507ab4d335b98634c2b5e333858355eb1d1f2355e208b6ad55eaad11d42d726ab96472110221691b9572246519f244e3a812028e9cab90e591b56964547db546a8fb5cb949189594bf5a7172428e88138c90b562e1da529fa8113d629faf11521cb3d599210d6a556b564703)
(k 7 11 0x39632788c38d8e51666ba67050ad908c50a935666ad7cbc56e8b242728e38ba8c246c17c9ca5992938c42952d58b890a3678ab442dcab90f1919154e4a985acdae15a6a9fb174843f445cf54af906aa2d4a46d3248b943d6423d4d57c9caa95bb4c3f5e219c8ea2e314f53b4fd91a04e31e6152fd91bc54f03)))
(br 99
(k 7 10 0x20671cdd2b19a4764295bcc1fa86b4d052f92b52ce61164e5274b6bc5c494ed518a33347e9dab15388b28ca72f9af23066be4fd3b64616266bb6321271b0a18e89392bf60a11958bb42546bac52651c95e33b)
(br 75
(k 7 12 0x18af11e3311ea7691d90ca42328ea1a35642474a0c85cab375861c64a0a132181cdc434e58c90d3e489b963b3b1a6504d52271d75921076a54ad5994262ca49ea8b3781872ae4d517339a5c5c59a2e4343f61af9356962cc7ea1a6ac5d09698a29da4a479142fd61d1e0723)
(br 91
(k 7 9 0x26ca12cc8684964286ab5e28b06493d50cdede2944a6def14585095ce327c0c5492240c729626ac5ede3c5163b51d24286bc495c1462b2482b949eeb07ed2d1b11723b7844aa4959e6569caa51ea72a649ed3)
(k 7 10 0x246772cc91a971711d4348eb94799ca66c856641486bc656514485cafb464959cb058bbac788f1798d53e50d1aa78a1b2b14a6aace4620271c14e5252fd27a4295239966d52970d8bb4c48de245c9199c8b948f11e2f31271748da6d7)))))
(br 99
(k 6 8 0x2a4b10c5468f280a9c2856248cd353bcc2469b3c942275a62a43ea6472a85063b4809e448e028ea743f62e3f4f53eb4c4152191b952eb7)
(k 7 11 0x394486468b1e61929d1faf191c0c3e4e579b4c475ea294a97c84ebcd2372854a4c3953a439293f5264f8badc569f62dc99b0dea48cc345849952475034b09ca05fad38b82a586415823c55a5bccc2956ed37c90b48c24d5a34d6e9d3545188bd2d2624f0b69853642859fa8791ae5ca246ad0e591ae42e68e5392399b0e0697))))))))))
(br 139
(br 125
(br 87
(br 147
(k 7 12 0x5854f1452c92f9a84ab4d2e20ca32164a9cad3529430a72ca35412c6461772f504ada9f0b59a1c304a0a954614a9d1fa8693a9159856acc8c95a92a95a69f21a255fa334c516691bf672166c564826b3d7e8a782a7440b34c580847a252324a8ca1a4a50d4ab05cac316691a1611a224775298a66a044692e314ad2950f2910eb91668f5d8872429792c529cd4ef3)
(br 141
(k 7 13 0x3250127c3d59280b0c27e1a7a94a7c8afb1672668fd112568cd80cf486a549ea1ac50654c9424492354c895692b2513d64bd6de570a53e4e64e546254ad3e43b4d74a95aa569939404d710166a1e466b052d4ce629e8791856a95a627c294ada98ad3149ebd69e8759aec0a62550545a347ea1ab19188b14a6495a65244955984a9dd8612a46db42c48da198627ad7a9994e6cf)
(br 117
(k 7 12 0x96d849aa7aed26b0d28a96a1aad15f918a51454350ec52b566bb1da5698a13b0524a56bb68ac9037c1461cb67a34cc38c94b23286b4cc3037a8c52b4cc335a3e5dcb6c220c27e96a313e43b4c194c9a5952c392b944f52a4f51946847d1b190a54acf5ca20440a1cc320a2e6328d628235532c67a8ca54b9769212e55b39)
(br 105
(k 7 11 0x56bb44653785a520dae52b5772d26ea79ca4a93efd15a274ad968ad272957eacc206329083949f9ea4a8910272a8472ab65a53c44dbc2ed12568734ad149e95a4ace5faa512d4e50286896c942848952cf5caf9)
(br 165
(k 7 12 0x2b45c95a4abb48ca02a51da82b04568a59ebe44f8e5618f5799391ea7699af35985cc945d99272a1c728b992a7c2349d72b0c5c8f594839dbe8af3ad88313b050d74492a1cd5aed1aef56793d3d4629411e54a56c95f3210a57c99e27c32b3d0613ea518372b04f9518a9d8488dc44f99e7cce56618b391f260b95861ea9d09e2da048f1cc3d6521dab33e6de57252334f547aede72d)
(k 6 10 0xb196a728312f2a7053365a314978cd9ca9642b309f1cc6f9692da7896d6e5ef308196a424b5212e682264a52048d414cd4868a27ab0d167323))))))
(br 103
(br 117
(k 7 11 0xb111b4aa7cbb1066494a4e89f2782354abb329354e54f0513927d4e27d7211a97a8481a7d76ed09f548972329f5c89f5884f55258d44794b576d508d06592be52620c4193d3e27ad52269d07320dab2d4b91340c931cd4ead)
(br 129
(k 7 11 0x2544a95b2915a2349f2c54a1e4619948d4acf44aa7a255861e56335064a55665d8a50cb454d57220cb30735392e9527d5aed232569fa3f5190f30109d8cab66a404ad2ec2a4ce3c8b145911464ad4edb45d95a58a467ad527241876889254654ecd43bce6922763220c61a7c4eb5c479aebb9ec149e88b2bab0a747e84eac4adb09ab519a853a3c468f258a76622349525c5895b511ae8b0b16ba7652f5)
(br 141
(k 7 11 0x1869f1495c94f56a4c41552b313d12659bb4d5a79aebb1222fc9e8a52c64a1aeb186a02651865889576a451e20aa911a17f257cab526730c6599264450127afd10132c169e14a2355258d0c6488f176809dcca5fd4ce620a6312a255fa7694a2e4a582d4dae8b)
(k 7 9 0x60a0c608f949c4c2e5fa9ca022a495569cc284b96a9ea02ba7506b92a5fac31519e8b12b672173053d6420b19ed4c909634f14a7ab5c3569e23c9724ea71396876a2c769eac10915993e195354a5164952960bf46b8e61cd6689cb696bb))))
(br 95
(br 147
(k 7 11 0x548935694e7325a8da8c498e5539012b4c927d461b576434ed13e1b526e50bb439474fb55a7310b14386b18d47230815d95a2ecfd3553e1b486a646aa7cf22b4ed4144fb55a627c50893569b5ca9709953846a0428d921cd5a9511a53b95262ec4a95aa309586b4d3ec1)
(br 141
(k 6 10 0x13128ef90d6ad8f912a569ca73214cd4981f29356a1d4f5d8dc518d34f9863f4cd394ad27c15abb7299b310b17a9ca3d47356b047292d4952956be5264f)
(k 7 10 0xfd394969ca15a7a9ab2d15ae55dbe44b4c92782b93dca0e527c4c13d26735db043055a187290f3357e8d51fa6a9eb470f549aec4d4f549ab65a040cecaea3226870fd54b0c7e8da9372a5c142d57c8ad608ad176d510ee54b8bb17249582ad396423952d28f3511a4955a4a52a4fb05fad3)))
(br 79
(br 117
(br 86
(k 6 9 0x2943266252e32465ca9d08372a4ab912552828cd63b8daa58c84f29cd388b54418b63b84f276a5b4cc70d)
(br 140
(k 6 10 0x2546d1728d14e9d14a3691a11b4525a9ed4d024e8a99b49d5cb94206a64e9494e44ed2d72ed25a93c342c67649ebe4b527ad92d4e6a634c52b952d27696d5)
(k 7 11 0x13a6a9db31079529526492b252630d0769472ee5b05a4890b945cbb6621aa72cb459972ed92a244a94a234954795b51e362954718238b4ca74e8bb3042ce5e2ecb32c6a68f16658c6dda2943e92a52a3d1b275ca26a9d25460b961a13aa90795293ab32c4468e23eaedab3d)))
(br 105
(br 106
(k 6 9 0x146a50de25b1952ac44b8717c94a14a8744aec5692d49e8e4e42fc0c80a33274e8fd1013e67b0313da3c9cf2111466d649cf3471fb1f4b87d0f2a52c576b3)
(k 7 11 0xb33e42b58293087b08fda788d2967abb0b3305da7293d28489528a32155a570e57c919528951399e888cf519769faa5599054644bd1b9e9fa9560a040dae525d5a4649a92afd23224ea751e7b05598fd0634a893d7436d86330560a741ca35d5b6f9696f214932ee3657c9726a4a95ab3125568774ab064f0d))
(br 129
(br 158
(k 6 10 0x568bb6aa948d8fd4e8889f4796a91b28e5db56d2b304ea2453a560a4151972905629eac11ca7a8288f246bd51e14af54ecc47a8a5729053950247daaf9)
(k 7 12 0x56b549aae44668a17305a085692752d3b019a9013d43555b19b4a945d922254a348505338406bad53d49bbf4f28d85f24e5b20a9099c3ca5d3ab31ea7e8c509da0bd51982b04729ea1f48d272c53d60af909d146ad8095d2b5f223c52a75ea095224ad4ec844ebd5db31))
(br 141
(k 7 11 0x15289294c16b8b1a198c41450ac4be930ad54cc612152ae452ab5263e5865999c304f9a387c94a8714a60b5f0615d6f182599f3471ae2464f5b3183f52a4e91ac16186491a5f091528c91e5832708d60b0d26a3043bd42950f5331890d3d27498774f54f3d4c13e446a254609e9e5aa62d0443a4566bb)
(br 147
(k 7 11 0x1fac33cc15b617e94a1e4a55c859d1ca56ad044a8b3869aa911124b4fd4b8ad3158235452972295ab2d1aa5987aac4b93154a9d1ea5c93ac1a08a51023261a4eacc4093a254c586b0522a30d5434f272863608a51aa97798a521ac535566bb)
(k 7 11 0x7c8dc908c12965a2cc72b06324ecd7568fd245136f1f218a434ad729da7e95d824f0ed5c95a609f22b54a464ed3145cb96420d5598e55c9e42c2534657256a965a24cb317221d5b2d1671f7ea5c1aa588c5354f551cb44b573210c54b91e4b4e55c8fd4b5ab4ba792d0fa6287d52cf459c6428cf3728a596a250ebb))))))
(br 107
(k 7 11 0x1761f290b4c1ca40b04e727538bb4592711b439827c93c5c9864a44ec8527539272b97d472f10d1823f54ab921aa769a0609f4b093899a76f40c206ad2950f1b5d9bc529f213d820a146be4c11ea284a9265cb2d3f576162630c131a8c28d82c38d8c111aa5263013e47cc1460bf47c83ccf48d98bd60639461c147a8c372cc4a520a2544ec154e52925435053d546254f51270d58b064e8f)
(br 147
(k 7 11 0x2cd29166d5202649e625c9e9d1da8695ad3039cc5124b94ae50a33b8c65150d1e63cdcb3d39b046690117664cf60a769012ee1a0c93e9aab37a8435054c94ab34e9392ec3d50d4ab2582126c10c960961495d64bb0dca8f)
(br 129
(k 6 8 0x3368ea9b0c728e5988e59bdbc3e67a4f54b729da3b49eb94649cb05b08ad1873d7ec7c618569ca73378ed3d4e527ac115a72be49e2021748172b0d2f2f)
(k 7 12 0x235452273915339c84598e5608f3394a52cc15c799bce6c15d8978e6f324c7e88124dcac34bd2c2b52e529f21e664976ed39425e7398ab6421674b0b130676a5c7dfad320a6690e398875191f5995a34c275868f47dca3964206762a0a6a851a54d572cf5190ed9294b4dc49986e51da6aa0a339cb5f9e8c1396328f0d530ca11a68d1a661b967a5695f8cc7e72eb))))))))
(br 117
(br 130
(br 134
(br 79
(k 7 12 0x956085f18c6f6a84ea0c4e92e9338d5c4ea9c3e8c14ab4c4cda6771614f64e2e49d395571a77f99c645b92d236abcd5624b576e328a4d63215e7110b1b496b20834ec9ca2a143eaeec24b53509d23533aecf441d2e232b)
(k 7 9 0x9925c8e8d572a9ca2abe4f5518e8e35d9ca47443aec4ae8a9eb954e8f13320e5651c37cce3a4f51944496d85ca21d2b5dabc3b8b1418a94cc45abc5895e83958a928e8d2763a12ed52568d5d8355432d08d274a18c8c3b0d1455c86354deb0cf5cacf))
(br 140
(br 71
(k 7 11 0x25e1c73509d25592275cb3dabc24476b69ed2ca08c1274ad8a725c83aba96e59ec9c46861a759249c61cddca2b7578e8832355795d148e8e52bca74696f668528af4a9345b95e4a89f529b48d9e857d4ddb39)
(k 7 10 0x2949d29c2354a22d62cf0a5719aa4ea7c409aa25d3aaf0a52765e29d6f2ed5e294d52e4ada569d4facc6a9ca274e5979392ece5538812e44e51672b544f6064752e9d67853aecb935499a8a9cb8d3e2748e96172a57450a79ece49bccd5ea114a5093a3554e4e41b48d9cdbc103399bccd5ec5))
(br 146
(k 7 11 0x95a949928438e5e53a3c2cd02192254779cdbd1e255aa1f459bb57223c9c90e51e42649f5c69f14227c9ca854a285aa13e23cda76ce52a324bb25a1b67b39474a394f2b62abc8e8a93e8d54751e13eb94187d255921f26ad1c30c858d8bb96cad1d07d2bc6d4ace542cf)
(k 7 10 0x5b92a62a3c33542275729f12a5c98a97cdc4b8bb53a5e2ec64add1e13a274713eae41b6724a91a25daaa14fcf45c9aa0e59eb554e2a2c512b5c9c7490a12a49d649773d978b9112959c6c523a5d9cab78c91aabb5bcf51e35458a74950d5274fa304a92551e1768f274d550cf42ee7aa4ae59f13))))
(br 124
(br 105
(k 5 8 0x57c945095ee50794f84fc94a913ea15b81e67aa157b5457895a553f0d)
(k 7 13 0x8aa7a7962a1a6f0d59e8772ec5892b2b2b61aaf15e18a1e5aa72cf63e0953cabcbb2b61a4345aca56a9c62ee1aad96a5c21dca3945692e72cbc6a9ca8f5b8ad3959e2733d12b0da40b9436ce67a3163a56c94aca370d578629aa244bb86a9c8690d08d378e2408f33d6aabe4627ccf1c62be4aa50b72be4ae51666796e47c2047992a3f3d2972b57b565aa1))
(br 132
(br 140
(k 7 11 0x19e4fd1433c9f9a8cf0ea28d0a9aa7d5a2bc9f4ac3427e921622853f494f52a25e9bd753d5284facc8f4366aed0655791e4a91f23d4a10611e715852eaf4e91d25f410b72bce33d50843abc9794241b3c4f61a9f56b94434de4751e05d9ea3d6e11f96a3a1ca799767a8f1ca186e54ba7461c355ec517627495a58ad2c54b4f8ad2aeb16784352aaf047d074b56a7da61124aa74c50b721d7652ab52ed5)
(k 7 10 0xc523c9ea7c6a98a978c9478c92859f131da27cd53951d0d54fcb55a25cc924664b958a1da8e89f569caa114e4b856b8d3ed30a52b58a0bbb0a85ca52d2ac99ec7c568c52746a93ead9695909f5698b2d25672c8d4212a589bcb712a56abc589822c4c14a92d56a7da70d))
(k 7 12 0x11b2346452e328f04ac8e7a9295b52e32af072d2e329f22a29c53c564619f1d13e4755b1f38d9208f1bd1a6196f3d09d38d3ecd13e6688b568f34e8aba969f9a8abb3c3c93a46a7e7ad509f4e99a62850d5c50d4ca989f33eae8b2a633eae9d6ac74a98cf8989f33d1fa585c9829f11f4f99e5ba5ca0a3a204b94f9aaa19eb963303))))
(br 121
(br 105
(br 143
(k 6 8 0xb10958aabc8a8fd3550211b31455ca3b51516246bf52aa71192b642206e514a6aa067a1faaf4aa5c2558227a8cb04515da72cc53a4547ea95aa9f)
(k 7 11 0xb15395efd4c43553e2855e0b950ac49f42e9f151625b850d3d8e394d54f83958e6aa855ef905ba969e55d2f2074f9892f2bc639aa9f50c64234579e44e942877e8a727c1f2a143abdab010c18e863cc431e16a57690b27c4ab044a8a592be5fa24a49501a7b1c52ae62ad7))
(br 100
(k 7 10 0x8b11626ef5978c1274e58fc0c7a98a3954a1ca892951abb0fd3d606d7152568e54e8e32748a40d86b7282254e545440bd65e27afd454e58f91325e39459bd6264ac9c80a323f5157ad2d1e9712e314e52964e4f446cb4f5212e5a59431da4698a8118a528972951546a3e8a3b4c5216a505743ab4396327aa365231410f238cb953aaf)
(br 140
(br 75
(k 7 11 0x275094bd130ad9a89f28f0b5290b13f094abb45791e90896c2c85a965e49d2d89bd4969099a84f95f4313ab323ca1a5859a742bc8ba2ab52d908af15e5991e9d40e7ad5226ad913639139384b5458f9430b44eae55c4fd7e0605f4f95f431725b8d52354a8f26e81a8696e5)
(br 80
(k 6 8 0x639772d27a85ccc8e857b567b270bb2bdda14b2d4753d6292327aa572c2472a3a3144c53ee53567b03)
(k 7 11 0x17cd74fa2c5296e13d52a2c5cb0452852b5d169d4fc0c3053e58b1c49c4e94a6acce7a254919669d296420e53aa745994ad51aa528c5354a543c044f98711a5abc8191630443a94609454f48b52c0c43aed3e1c672aec4cd0352a2d4e23c5c9829f12362a9cb11eaa288f96a958e39495314296792c4be45a9421c957290b62b049ec8d5e8d)))
(br 80
(k 7 10 0x848929cb4b7eb1c26a9ebf63f0310345492bf58e40c53aec971aa469137e99ac73789eadca72ec40e7a978f87ec7c7ec9426693cf5aa454fd4388d3559b0157c8c4593d13d7cc7d134b88f1c69f5d86a98b134c466a5e938bb72c958e0f92c4cd469ca354e53e67b1f127314cd0f93ab958e296f96ac955f2d)
(k 7 9 0x17237b1c40d16226bb31cde8fa9c2c4cd4f63e21ccd80896a8a5910ec535deaaf1314f6263f4e512a3e67b3327b038f8cd27a66b5435566234d5a1bd4669614a95a089408f94acce7b1f5787cc7c8a9ca6a8e339471a94fb3122627afd1ca5253d6abe63ead25e4dd3e4bd1e4bd3d59821e6693a7e624bc8f89bd65a97)))))
(br 129
(br 140
(br 114
(k 7 11 0x2b43051ea311ea510e15d4a21c5f25ca546846a5cc161a9c4c41aa878fa5c6aa967a82adc5689e9b5720872e55b4b4146acf54a23b4b11e5cc14b4cf5822745c935294b74ecf6629f0a711aa36088d0b76acf54a13d3691a8f1aab7508972dd3a1468d2969ea0d5acf)
(k 7 11 0x66a948e8a52c4aba66a74684bb555a234f22a6a527c4f99f1d12951494b5d3167a342e53ead45847a9431e0a9f172ad19e4153f1d6086092e29497236629f1663048d6bb3c2351e35d9e4fa9c204cf4689f4b8cf2629fabb0d3af5))
(br 130
(br 122
(k 7 10 0xb329c2dd2e64cbc9ea5e2eca7c758e539ae6f26a2829ec9d76183356b85bcbe3a8f27aa78b9a19494dca0d0d4a13a990b7a0b556650d41474409c66acf5f24d476a3a9aa83431db3708faba361bc81b08b9b48817ccf5829f0d7a788317697a182c5ab515263a0b94fbb44f9ae9d9a8b93555123a6ba742ec834751e6bb067acf)
(br 113
(k 3 4 0x8d2544256f3d16ec5)
(br 143
(k 7 9 0x109274cf254c51cab91924a98a25d72544c92ecc50b33050e3952eb9b09944d5fa7c89f23a9762872db47e9a74904bcd53f615ca2423c875d8a3a253e13b516b89f7682ed8b5142427c40b5d2ac10fd2a53e5db55f21611cd4ec11ae438b0be4e623d76a119e6b90e61982892e5cb3d)
(k 6 10 0x6514a4bd3959a548923af91354e51e6a93acf1355251d4789767ae4c523a23d766b9ca10e5b8de8135429e3a8f7c86aa8ca71768e8a172a3c4793a5ca5d9f3d))))
(br 100
(k 6 10 0x8e9352dccf768ad33dfb1322a4c63a2ccb7769fa274fd56c7ce311551430c9f4ecd5fb010d72634f3791515b4122b371378aade5e22b372048ea2a4be62e34f8468ada5ca59ef5)
(br 105
(k 6 11 0x6ab8c3965e3f4719ab3d1c66aab53137c4c226ad37c0427a792c56e0e6394ed3f53d3ca26b74b91d244ad1622b51afd098cf56e56b954f1f0ad22b3d8f8e538e621ab3d21e029f)
(k 7 10 0x1ca94bb46a9caf92c20e73d728e56b9c71511251535568f99e82b4e537cd626fd06f80853d2e2edae6f7a89e9314f5ca14259cf5ab011861766bcf44ecc51af56786b97633cf4769fa8d13d7e9ca454a731d1a870e56b98e4f56e831da194952b49ca6b017e86abe41e56efd9ea5e3f23)))))
(br 113
(br 124
(br 105
(k 6 8 0x499530d13e5f8a2a2abf27e1a9509f9e83ec960aa51314353e27a7d26286aa44fa856e1f48aa857ed5)
(br 95
(k 6 7 0x4b6769f1aa5688d8a8d505943ab65abb21a0bb96ac496aa5eac715221d764352a2c4bb0fa46aa5ea0e6a12edaa2ed5b1b)
(k 7 11 0x9727a9f31c8ec6c6a8305eaa516e5db544f8de2963ead4bcb45391f27a4e4debb4b823576c563c8c4f880adc4ba7e6614ab12a454ade3614a6f043a658a27a3d65a6f52adc25e762950e9f5d88e95d4b68e7d2a44995225a6f24ca98689f474bb50a3496a4a4b5ea80a9446d334fa3a9c89923a9ca844f90e8d5db158f05)))
(br 122
(br 95
(k 6 11 0x4f9165da6427d8eb1176ad23696aa4618a98d9772308b255924b5531510a3e91a2e427e6693b24f213e61ccd16234b92c2a926aad96a5c3e85d899a4e9564c354e22c868499f63ac72ed6222d5ac1)
(k 7 11 0xbb177050c193b24648c98d976b713119241a965a8a88320a64a8e6615242a942a662146ad52a2ac98d82346f52c14a792d46ebec95da7c589824c4a54689593e5dcb60ac724e4158e4ccde4b5274785d882ced0babcb496c5496a3246452c167661ccd3e97))
(k 7 11 0x49c4788137aecd3097c149192ed513d6aa95024bd0d4550554adc528a14159ac715a52a2a1764bb544bb36320f25da5c25a76a502f90f5f1bd4b1b0bb3c8c34586f8dc560a1ab3120b1569a7c22cd325e6622aa12a6362668da7c8294e51a648a92ea16a886ccd1b4549387349d09456ae2831548e36a11168daa59a25c22daa34e4e8dcc44cd1b45c8d5abf)))
(br 133
(br 105
(br 124
(k 6 8 0x142fd4c42849557837942d55f850bf47d0e5508bf3eb1d3f250af728af6ac042568d256955788d2b240a553e2569bbf4d52557f0d)
(k 7 11 0x24c43acdae20286a1c599ae4163e869bd5e12ec710d8aa557e1831f089255828a98f2540460a2b0d4fbf45d8a7a1d6610eb36384aac443a84ad5f8ad1124a8a52ed0e2562b251214b52510e4a9033952c6459a2b0d5791f22b312e6a7a6e294952258f250a1b4a631926659982516628ac353eed))
(br 103
(k 7 12 0x434fd1925792ef521a7ec6c28e1a28d125691315b0d4b89f21a92aa57e142d51465f90d4bab5f22ec4491e23d3e5988d40a8c93976bf08156d375194989a5deb2d272a281bd464bd5c97895204a1b954628c9f5d92f337ac6415e8d9c88dc949cc042ed1a2ee3699c35f22e446d464dc519765cce54a4e52b257e8abaed271762be568eccdeb05)
(k 6 9 0x45457bb4fd1ca7e857b945dacddb2d083528f51662e54aed5d98f190b3166ed4855ec9061a3c9f2ce361cc9f137b786f4fa4cb363847a0c6f5d829495599bd5f05)))
(k 6 8 0x67c6463a4f0534c2ed9e25abb34c142bb67c9e0aed063b9542212bb31e0a434e569be431d4a7c8cf49c5086f5caec8f8dec7828608ad67a8d9247da6fd)))))))
(br 107
(br 129
(br 143
(br 130
(k 7 10 0x789bd3f2b1fb3d0a1729e21625ca7c584b972adcfb4127a4750d858b34f87ccf5415ba64628bb03da853ab772c2416c6363aa62a36155e463c4e52469d5b87ea74428b34ebc59ea70ca6289529c25d665ba744bae5ca0a19a8a19ea749aae5fac3)
(k 7 10 0x2e4aabc46387d79c5412b3567a470d12a30d090b0aea799ec8df205bcf5f24f646a778b149ca7a16ec93c66626ea5b2479b4c5b82b5f33d7999ef153889d554b61bf48c9a64a48eae50d918212795bbe45b8a767987191865085cb0e732316ed39ea26e5))
(br 167
(br 103
(k 6 10 0x46cf532430c8b4e8ad2748ed2c8493a8dcf5cb191eafb0c12c51e4653d8d891bec459867dc6448d1d3e94e61bd53a5cc1482826b1d48d669d2329089d8eac5eaf1)
(br 79
(k 7 12 0x4441ac694ec6478c8446df6445e250e333d13d8cb948d8b18c83c98ef990bd43ed0b8dbf4698b142e6e42e3634cf36383691b195cc54324f19084c55a7abc5462b4f558c74789353253a257115c89b9aca7a992b24f5314a509324651b7d92b3e92e8e1f337464529024ebd61705)
(br 55
(k 6 9 0x22b370c58c8f58ebc51b27a8aa3af30f54c63606d5891959c166f0b15a9e8e527a90bd459c1502294142e59eaee3631505638548a958bd4829e5e323)
(k 7 12 0xfb3d44e973010ad20ab9728b12b5ea871ca828997ac2c548f55995a58bcc3ed72315e218a7abc44f6468aa628d18a46deac9268629cb3718af11cab90f5908f18e8f591a76aa3950523626290a7a9d2c646f53c8415669d1e2a91f6b97eb0c6297245562254b116305858a123257e57052627cbc47aa2a454f982cdc8dbec3950593a5d868f))))
(br 103
(k 7 12 0x43451b0c15b0d4bbd43049d5893d12f1372c648990d7ab248695323a9d4354f050b32e4a78293308b4e92b2b8685ba7410b1da8929484f2264c34eac5eaf1226195620cab114e4bc4d5a4f439ab52a0c327e6b1b7e9ea1629cc6d2382bec12e9929dea3d59214e4b9099eb963227b3514e9527afd1325b899246a758bd5e24745890d4ebc44366a0ba91a6a9d13eb92c4a19eb0c50c260b27)
(br 79
(k 7 11 0x46446586a0cc4789f6486333328241452cd5f71b0f5698952c5e21175d2c28dd060b2b1824f505888a0c147e93d88a0b471ea82c2e361cb3d14e84c15438c9051825bbd434dea3d60af9908a0a66395874742e2b37212728fb7e87dcd52b868b106b315e2508a1a3cd48ebce7a12b0d13578b1434ea6a39e6f5908a0a7b6f0a77a8a78cd4c3d53253831b05f7471417ac2e0b27)
(br 71
(k 7 10 0x466bec3232f32b2828aebd5630b20a2e453b14a52c5e62853120a7db0453abe97619132c420cd313261d7e9b055bc9c4c4de4c91146469c54b179853c647cbc42a62a7c94ad322a8e9627cc156e1ea25dcb19089a84b97e91328d8a2c5eaf10c17e8a72e5ca1f2b17abed8747)
(k 7 13 0xa53e47da32c348c2a4ad4596644d2ef1232c7054a5d8631c9791c34ab96f1ea48d1972cccce639230e554b0d2f370f590a52274f142e62434f516e43586f1414fb93890d75413cd0b09b368492dd123c5f220a9d39566c39b93708ebf5053d4e5a0acc9bbe4959094866ef31e218af18990d4a47cc866e16f4d20a72ace4ec31e23c5ea1e61a809014345895255d394ebd5864061228cc37dc8ebe7f))))))
(br 125
(br 114
(br 151
(k 7 13 0x5cc650d968ad2e64257852c6409eaf3d93e2b4b937cb456c26ded316d5c8ad848a313e2b4f6d330e1a34c4ba1c4c4a53054669a7c4bb0e334b0de25286ab4b915abb4389d2e50d4fccc25ca72bcf610d54a5ca7618c313a86b4d3f270bb438a36184494a6098c214f2a334d3f1b)
(k 7 10 0x25b0b11f4b34c0f3194fccc30cfe0a356a94c14fc6c46d1e2ad5e43456c2482c8434c609fe8f1b4fcdc998f94149c8bb34e9b0b908932ac9f42e32485094ce4654cab182c30ff238dd3c226304b982d1d26246af5584f29e15d5e77858b9089549fd860b9a59e4858c14c61a84a5485c8434d5e186975c90d2c2b960c153f27))
(br 124
(k 7 10 0x97bc467ccc57c2c2be6f09078d2d332672f89897ab425ea156c942be6e97cf612c50af92857ab6524be5af513792a461a6a548e5a2bcab15f3790c1409756b3c9f9989995ead9b92d1a74b18a15296abdea15e459bc9f12ecf56cce5f0d)
(br 134
(br 151
(k 7 12 0xcf15a12e87908b92b4c196b4c3d89f5187b0c18c87b56a7da630496a129761d2c518c5a58bb2bc279773115ecf3a8c109aaa4cacf45c6c579461bc69a7d8220456a1c9f4b8bb0a92b4a6970b4aaa54a555e1d52e539cc5d97254a2d9f3308f29c97618a725caf3d8c3040b0522a316225c7b568c960b4d3f27)
(br 147
(k 6 10 0x60ac68e9342c2c4eec30a3b04c62bec342d473ba3c48d561de16af1a634e6226aa31e5051868495e2b5a62e4f34d2769abf52e1fc48a8cd316290c2c58676a3c15829f)
(k 7 12 0x296fd4b428cc125d3e44cb167ccc27d821fc8b26a3e8b13b9058cdb412a8f58956548fe2a576459959f1b0af27d2e1269527d8211b5499499a3695679333f43053f1b7a81a6936092e7f2bc4a95e8db3c999461fc9712f2d69a7d5b37)))
(br 144
(k 7 11 0x4ed0909f62c4499c8c6989576c2c45a471b0b130cfe2ad5e20a61a5d1b20aaf679520fe7698b1111b449eb054fcdc21682d34f3494a93f8ab3cc92c2d5e29b3b424276770512582931495db0b4fc9c699727891949422c974fcb58a1461f516b911b45b14368fa9517227cc36296f22e329d8284955e954643c53e46516ad7685299e8b182588d352a4667c15eb2f)
(k 6 10 0x57ccf898cf8dbf434c3c58a56cce221e34b062a74b95299f338c855bf4c5156ad93815ad352d1c548f5988a334d4b2f0fe9b8af97b3e369f)))))
(br 121
(br 99
(k 7 12 0x5793129f014965a29f256992d234ae9b6331510e42495c552a11980a1221e2aa13c65e29478a9cab89b14909722ac9888aa544f92aa592b4c2742ccde92a965f1985832c6612ed26e11592a564e1e25591569a96959596f89bf48c893aac11b2f52846cbd52d38a849d2569a5455ac42a52e07b52abca969cbe16f5)
(br 124
(k 6 8 0x84cbd130f52b52f331239490b1624ac544a91562c7d5611ac578abc2ac55cf64a4549542dfa42c5595260c55ead3)
(k 7 12 0x2bc1e2957e9eb2724e49d3e4384ba750997878c45094a95f1fa59c9e27350a927d19324ab064accff37059c4dfa8abc64e18b0911b1522a4abf484a66a5ca4255faf15787ea2a79152b11da7e876c8cc1848ab116b915f293c62a9569cac2e54a34cf11561ec9f78c955a2329d294788af59916ad0af559a6649e295769eb21)))
(br 133
(br 124
(br 105
(k 6 9 0x24a8f20298a4a495eac70f52a4ab4795e254b14fcdc9292582901495ca4e44ac55ea08f52c95fb4f06391e7d92a0a11e63953257292d2cc23e5aaf25aa97a84fcce1b2f)
(k 7 11 0x2a462aac7aa5a4b61aad0b31cc286b3339b82646f39ab455a965a20496aac99c364624a84a0c42499a99cc47d5686d8e0aaf10d8fa5e4941bd5a4cd1b292670d91925125aba3d0d82aec294c51fa495caa19b84bd42e520292a942965ef5968978892355ec525ee5918c52849090d96a650918a3f49c9772d52c960ac7))
(br 118
(br 99
(k 7 10 0xd31c48910d8292b1f08969abc5592eb32464b92147d5608759cbc22633211157a92b3d64a956982bd6669c9490c6493bd60aa50af9188ccbd2e47c4f93a529049c89796d24af82ae449a4624c97acc57c8e0a1664ac7d564c44ad3e1dd2b4ac949989f939558ac3452c65a6b1)
(br 89
(k 7 10 0x954849692157a9e21a9797aec4bd424660a324bb868c92ae431b12d46d214f9215784a925455629f9b8e50df2b0bb8dc869e424fd4b44a9627325a90a5c909214ace63e4b496dbc43cdd0d24286c6e5ed3)
(k 7 10 0x156d30b169a7c4e94a568ad24aaf0a58d92e47da64955eab4ac84274ad255a627caf15597a5e6625f318d8af11e4b95e9525e579dc828af2b498ac5a69f938b12bc578b169a7e2b0d023e2623e5ea15d84492152c650d28492a555e12f37237190ee294974a9254fb4c5290e558974a90d3bc8d5a13e49d427f25e82abc52aec505374662a9c91947e5a4351f93a5d72e5)))
(br 122
(br 151
(k 6 10 0x4de4a2564cc7986c8d322670d2ccdeaf24e2472772859cb4c325a8ccce1a970a92cd2e82b1c11e7d6388f27d5227d5a12b2518e869bc72a655e4944958e8da1a7d25a8da6566d3)
(k 7 11 0x11b434999378d8b369b94495a634cab9bb1c396664c98631d27a092746d9224ecf21a4ae2a92abe464543f68325129495ca456574f2528692b3964b3711547893c95154f9254a50d24afd18ea7c54df6769a542be1a2cc99b1e320deaf31d56b11662ecc38682bd4b25638c74363626f3916652857a964ac74364f05))
(k 7 10 0x12529f2315e31c875090d46461cb52f2f27269a3212e55b0d3396c4ca092f9c8a530c5d98e31d4a999689915d4c987395064f051ca868c755872c953753da64952b18e99933424578a563c96b33722a958a51bc3794a9f9290d26e3969f2547eb2d34a8869ca972ec1419b9bd4255b1c9b91e2ad098fb4e2623ec70c34263ee50c72bd4234cc35ccac52869a55660dec1156379a6a563c960afd))))
(br 124
(k 7 12 0xe548c4dd1e86c146295af12ac24cc3788c32ad1e4159e57c1cab36190955c7c56b3d2f4b1ca212ad94a1a4245be5e8f4360a4147e85bcde97a2e4aad12f45b15e2bb11f558c521a7e98b5125e8b78ccc20a315e3474790d11a3f512ab8f8bb1ca1f60a86a1e5ec716e3f86f0a55ba3e8e4cc2c52b051254f62aa516663b965ed3)
(br 126
(k 7 12 0x30c2de6e3b44164a76dbc4bb0e8e8f0fe698a515661cd552187351e25598669cc461b061a24cc314b49d2e69aadca04ec15872759d7c2a4c1869ca0fe23b4969adc4752e4eda6ab13d4bb0d66112ab63c7c61a1a7284ce1a72a5ca35584e92ae5828ad146b311a4bc3592cf)
(br 120
(k 7 11 0x24a96a561627f47d2a2dcc347d3ab30b34552a62b1c6988acec166651de8ec312691a96698b720a92b0e4f5f3f83ba768ecc515479152cc1329d0829559cf412aed49566ad8f84eccd232373114e5892a54c565f0d)
(k 7 11 0x30e8e8f0414fec393d7c264c3156b393b3c67859a5d871f1465d884c6542829094bcbc2b4e5978e54be2a043a5cab56b9497c36460c34bc7c5d8a8a936f55da64bcbd663245dacc24eab5695348c5dcbd42e5678cf25e47cd32ee5a2e62a4bc9799f3554e36b31762759e48c4eb3e4f0d11b5989791b67a8576127478bb25e5f1912f8ad848fa5f495cb960aed))))))))
(br 143
(br 129
(br 99
(br 118
(k 6 11 0x20aab0cd55acc84c8c16ed33c6564d8b1067b389f0cf2b66aad2a14ab31a6b72ad13311565891a2cc3c5233dac49f2dc2faae5616755b05370d22a255e225c3c92a20a6743a6e46b9)
(k 7 10 0x3ea85aa48d8a0a74693229e02ab6684f9f51d23aa0a345094f3351d4c8a74cd1ac582be408d43cc64634d0520aab11b2353bf420b0b1f29f23a86c8cfa0ab2de62cd435320cd4c68eab19a315f29f1fa26d9a474fd4350546c8d4ef1))
(br 91
(br 118
(k 7 12 0x42c34335e269cc426279485a6a521a5cc54a4a1a5ca7b050ada084368a8acdd42244ad648a2995e21748a94ab169941172890ff2b14b3d82acc0a169cf54a4dc5cd062a292a6c3452cf60a6d27a1672f438870cb2f648ad262a0a7a7969897cf427c2093d43cbd425cd244289d25c85b09155cd060ae5)
(br 132
(k 6 10 0x3555a48d8a4549eb154228426489668e38e85dcbcb327c6d9eb160af910d4652f1433d3c8a14f51923227542ad4385343fcf4da25e8dcf4fa10ecf48d4d4ea860ae5)
(br 97
(k 6 8 0x18af9172e512b8298a48c1e67af96a8fd4ea8462891bf5054e862a1b2f2330572b246a8fd828d53f4f220afd4e85c93a871e45ae1a525415cc15ca97)
(br 160
(k 6 9 0x455051011f2ad558a2ab5e2cd056984544509e5f33d3788dbe4fad527a0a137cf4f226c50cf480ab42b4d59ec650e10a584993693a0b36adb46acf4faa12e60ae5)
(br 153
(k 7 11 0x1230fdaaa3b0513d1b646829e4475921ab1d78886a1c9b21a8e9b4a991862a1a9b12e4c8fae323a264d55d8bb3693e54cf60b5110548cce4f92354882a5c829cd3202da1c9b7ec8d053ea7448c979f287509920a19ed4491d245094a4ec660ae5)
(k 6 10 0xe53c44adf2435ca0fef95449d23a7cb967b0508ebf53a4755a1f2f166891bf54a3347ca948e9924fa760a3e51d0a5474f9a3c15ca11d4298af11317890572d2c294c5948cd8e9f24ad3d82aaed6a7))))))
(br 103
(br 75
(br 86
(k 5 8 0xe50e535cbc275ca871da9512913b3515133a55fa425aafb06d2553a55b246a92a425cb19)
(k 7 12 0x3c45299301284829ca7ea54618fd7dae430d428089abf4ed5c9052850120260976788c382c348a9dab9b0994274a9328bb294a93e8a914e7da0ac14a8e530d42414f130c32bb5733d152476665384ecd5f6122ab2e5da1517dbf501475096a8a9325ca186a126a8e9dab915630ced5c8673955253cf60a890c14a94a2e4fb30d096a8fb29c4fb0d3a30dcb19))
(br 83
(k 7 11 0x76bc4275570548c649e2808850c9829ca9d50876bc505394c94a904769357e878a44e59e864c145853aed395423944eb261a394c9809947e9f69189d192fd7889d214548674ed247289f3953a60cf60a890c17284cccf053953b190a9918769cc9d7d8a910e4aa759210a9f0aaa46ed33a5556ad)
(br 67
(k 7 10 0x4644e87687d99e0a9d4fae4434ca2467a187478c89ec14f113b194fac47e878a85dab320a78992355f64c8c94142249e995fafb27a3ed1b1952aec426321da9d64833a03354a44ebb49aa527cb55f6ad)
(k 7 10 0x1e282a460952b4c2ab999193250584878acc8292aab768589aaf14144652a3e67a15a957e8f94f60afb0f1415725985c95a4aa35563c495a7b054fbb68e671064f8832429f09576aaeaa476320b36a9f4990aaa7a9555bb5e22743b4c3afa3c1f5093b4a6ac247afa7c3e93d849da832126186776aae0b27))))
(br 121
(k 7 10 0x12f2c51507ccd5339b846a54b11f2a7a673d91856cf456ac4919f29578bf44bd21448a59e92a34cf12555a12a8d2ea69cf43f52a58a7b2745542ed0182818c9e24ddf33d3c8f927af14652ac511522b2f64a324f48cab5a6e5)
(br 97
(k 7 13 0x9d152cd314508ed558629fd1a214cd31442a8454a363a334c580964379560f24eb34ed3148ebf6463f4c57d89d31475b36329114155a323f4ed7d89d1bced82a7c2329d8288d0f2951420d22a8bb4d4e52a9d76891a0a9d7eb243144e89d3c8c13acf932cf49aa7a89465f643412a6f39a1aa90ba2542e9da89a6a760a182652044648998a741836132961535368cc3592e5)
(br 145
(k 7 11 0x4f58a7925486864a743c9faf1a79d6325367f20a338ad315054e864b14f25f0b11da8d948b12361a2b4136ad4a9528d095338954895ab17887ea9441576c5409bc6495a80848acc5298a812f882a0448992326deac8cd33a5536ab10143460cf48699b19225221824e93c4a9fd92102a53357609e75a555a87)
(br 85
(k 6 9 0x414f115a224c14fbb4808818e95af919a1278ca7a678289d3144892acd13d9a833cd59a8ecc5e219a82a7c56a55fa4f42fc3427566a11155099a952b5db47)
(br 79
(k 7 12 0xed1da72bed1924f050c182a7416c4e90267198c7451373723282c344a93a669762549d1db3119a7695aeb3e4b63e4c6f10e56494f182ed3e4609f2812760a2849e91256b95a63e42760a76a24ad7d8c518a56be5e32f0cd1e2ad44a2a314ad5284eb2433b4d8353)
(k 6 9 0x4ed542fac244b948e97664852cf43b53264d85cb050ad7cbc44f5ca1f27356bec3b5f678a023ed762cd92183053ec3051532912c9728f92027cb94c93c55a87)))))))))
(br 117
(br 79
(k 7 11 0x794647699af113d7683c52b3d1aaad9a92112e53cd425e5e29e76e58cbec5295a6684e972791f656a332f17256afdcb011da3edaa1da6aa9e5614e4bbb469a32d5908a08bf97a1c30cb34e9192b5aa970d39da9dcb091c66a8e34b8e35f8d57d93d78be451d06319093958628ef91db09aa8bf424a7698c34942fd322fd87359693b8c89accc69871a652f3b0ad5992571d1de30d)
(br 103
(k 7 9 0x29c9715aed202a90a73b424aaf418a8a9e569578c3410e4bcbd4223250abd920f6a12b57e284af2b4c30c35495abf80b945f92b15e83788a1142bf7287890d50abdaa495094b48d92d86afc14f136abed5af9)
(br 83
(k 7 11 0x15a951ee1a404d515a7893d2361a877c8f9152162914ac346297e548f922b094a9ee572311d7c891a4442522bf86839b360221abf728809f2a12029481fcf6424e6953961abf958f943480c648ca02465cafb59b0c569193c52a599ca8088ac8c6a8c58abc5f2f3)
(br 95
(k 6 9 0x394868ad335f2404fb434c972c8c2561a10d91a85ca12356be448d5a21b2350b94c687212549f21daa115ea392295a54a98684baa5cac3)
(k 7 10 0xe521a426572309ea85aa7883b51a9588a02f30b39b87c9cb094050d0899087cb14f21ca76bec3953a76a1b194aacd2ec31f60f14ac8e1a2468089eb5431646e38a92386d9df210d9184ebecc9619e767728629ca56c04568e5508e564c24fb232508c564848b15f6c320288bcd6687)))))
(br 125
(br 114
(br 95
(k 5 7 0x12e7b226998bb918c68715e1fa9754b0c9998614e93a247b04b6aa5da69f)
(br 83
(k 7 12 0xf93041a6a5a4f2589a0ab30a3c9d4b59aa6192b33e6121273eacc4ce92206a2958288724ec3304f932cf480a1290a0a25f091279ac4d05b0921266f912f52c242ec49ec2d34f8b0c9d87059ea24438c67993ead05d98de66193e3b41c53e3da756719)
(k 7 10 0x30c52e1282a7c4bcf642cf32b8b33790525497d2d861c49522479906b920a4aa053e9720a23321798b361884a329529b21089204b9b0c153f270c348c61a4705406ce4848ca0b2d4cc7cd2ea64f5192244a95a105a6c9d4b44a74b94f87ea5b0540461a5a80d2c7992185c9d6687)))
(br 124
(k 7 10 0x3565a314ad99a5c4f8bf2949f1aa5fab50e33d2e4844fccc5699a2b5ab0953aec5d8bb6a85da1d5a27d7f1b0e68d9e22848914280a342ad1b4fa560a12e9ca5499a36892341ccf143ab53d6284692a3cd12c510ead4059aaf)
(br 144
(k 7 12 0x1a6c93cc69ab41cc899fcd33049756afc858ab4190b568ed12e52b35e6af0a9ab55e3b4ad4bb3c4b9055399ea90c3938c34b8c518a768f366a547698a1e66566a9449616ad4387688756abcbb678cd19a2ed8b3d1da668f34ec654eb31a63c55e2fc44c944497eb91274ec660a4f455ab44b94d93c6434caf4495b257684e9e296a0c53512c30b9368974e8f156acc5da9d8a9f)
(br 154
(k 7 11 0x334a548c9392ebf19a30dfa1ed5aa703f55a9799a36cf19e0fd4399f5320a668cd29dfac3579a619a9bb0c338ad14a56aec1cd5a76a450ecf8d819280dae0ac30d57e86abf4cd449059ea9e4eb320a7e84abf5e24b4fd5d89cac6fd4b5a61a6a71014169a46455973056788ca0a80d4c82a32cfbba5e663c431aec61cdc19d66619a7478d8c30ad5fc0429d6646d8669c164e9f)
(k 7 11 0x2133d629aa7e88766aec769fa82b4c8c88ccf5aa6693b7ec9c354ce4b4fd20a670da2a4a533b5576cf0912965a21d099e89ea55fa25b1976827e7afd0c327d2e2950f2d82897a1c7984e9d48180b0d9aaf)))))
(br 121
(br 87
(k 7 12 0x12d3c496bf466c044a99a0d52b50f014456640478c453f351153f4f258880cb5233c59a45434d4efd4acac2329f2cdda15a76b4c8aa4a76bc6232104bcb464a3269c861648622e5046c558a1338aa559a2563149571850cf5ab159188914a7293d6aa8492ab5019686a93d4a88d62c55e2f9)
(k 6 11 0x9b890a7c4853a62acd562a4e50c3255fa6a9cab34bc9c1aab327e6a9086a98a56bc5f2465cabb13e2a4959589295a9f909cad312d7e83355727162d39585699a769a69f909ca25a4b8c578aedf2b7))
(br 113
(br 124
(br 99
(k 5 8 0xb113ea113311b4ca860a8d1154b4fd50a942848d9190d7883e88709576992945da360ac5)
(br 87
(k 7 11 0x9950c142a61a22a990eac350b5427e0a2ab2d3f4174998aa133d50a948a92b27c4ae664ac9f8acf44f6668d829232a64fc950913d91a0ac37e8919e2872669786a5408d4fcce2a424a988d4fc566e2af1508727cce46495e21b461a6684a84a510e33a544745d9b496294c2455339ea7c1bc9f99a360ac510d42cde4c8972fe12ad)
(k 6 10 0x54a7c45471435aa21d5abb13d187054f89f18a618d8ad25a99a1323153928ad62bc42854a09736a7ca5212a107f3193e9962c1576b7)))
(k 7 12 0x11d31c578b7548c54f9334941f5721f58b1563c145798e1628eb1e6624a9f13b4bd7e57a562b0d24e424c3578c32165589761afc46d2d5fa0ab75492310f2506f2665da1e470930c9392343850952c34bafc34d3391ade1a19c698d35f94d4560ab724a2669761cd425da68ac353e22a91ae44f96e91cc44d8b14a8d3528bf4553f2520a5292a6090d91c258efd))
(k 7 11 0xf112b39612fd097869ca284952b490a253e484950a59095c5095a4aa5d66ed0ed4a9522b4fd12e4950d93bb53ebf060a7ca513e2952f097e844abc4892ab1044abc972ba943891219d2aab15e52889608959f4955887b5fa7ddac702b65a30e0af909784986fd3c6ae13e971321fb0592d5d762ac829e2871fa868ad7c9cb378d82fcc38690572bf44cbc64ecf))))))
(br 147
(br 103
(br 129
(br 140
(k 6 9 0xc120ae513a2760a275aa08f59a75cac320a7a88ebd5824750510547672b0bd53a2bb294f42763b0572a9c4767b09)
(br 120
(k 6 8 0x5493a2dcb13a90629d92651da4a8ed13e47b0ca74ecac274a7ac4fa162791665ba7532205232dc214ce3eac43eb254ef5)
(br 130
(k 6 10 0x2e49c8ed5d8972ac84a24a172cf44ad865385593d27c9754b0c5451d32a9dca4f45093e538286b26d559072b76c342c458cf5393e81574360c844e9733976860ce51d1569f3254ef5)
(k 7 10 0x4f5ca849da4f6ce650ed32865396ce53ab47e92f728a79ec044b8a7a5cfa1214b9948d202794c84a49d2e6ce9711a8eaadda214972354ef51357e82b653557684d54efd8085b956ed13248d4f6112b2b226255daad868950ad2ccb729e1b2f21a3b50d9a872a9ced94c4deac9))))
(br 117
(br 128
(k 4 6 0x2b48ea0a8daa456c345f9234c90553986e5)
(k 7 11 0x5fae44453e5892b1469f5fa548e8b19584f66ab92c53e9d1da539524f5ca27414ea14ea546093b21186275da23ac12754ee58c860cac8d8bf20d8290876a24b99aa7c9aa36a9929191cabf05f499072b2325fa7c5484fafd2b2523a2a6564ad3e2fc9772b0c2ec42b95424ad3a3046093a4bae460afd3eed23a1e49d304bf4f8b0b0d134742c90b3372a9e1b05))
(k 7 9 0x5998630e272d41452464c9496c05ca2b461cb5233242b52a4cd3ebf86bf44ac28d2abf998bf1952b61bc44a89527c4f9f4408a4cbc2793f6164a661a12d64c944b5929959852cb44b95659c8c2ce5e89b25caf5)))
(br 95
(br 125
(br 79
(k 7 11 0x3f42b5ab091e27a892c2dda2acb982c843b43552e204b975893608b4559aa858c875b0cd38d869a249784b9428d8242c499ec126d550982914b829e8ec375848a6b4d3044b8bb989832f161216622c69a60c2da70d)
(k 7 12 0x2ac254977e99ac3028d56ed64884a468724c84aac76a4b0b2a55b212166189315661a9c34cf72f29a2ee4675a1c49986536468592356923305924fb39231772f51cc6304404c9bbabec32be2ed0f23292a2a9b0b101325863dcbc30d2e75983473bc341aa55c8c9d9869784b9ec42a1e470d10e618a12b52709b3850a1c60a9cc615f2f15a8715a9311b12f0d54b0c1fd5a5488560aaceee5))
(br 117
(k 7 12 0x2a64c9dd5ab70992859ac31424cd25568a3c9488ccca74a828e8e7915ad376a7c27e4a1729f1924fc6642186768cd25478a368592a7e5617253943197289929c58a1c10aa12a5cab711b8ea562a288aa5cac314e95933af881444ed4d533a993329e761772b29e8e9f86c145d95a30d9a2b4cd5482a56e4f8a928586cd16e438a74952d34d3ead86886a7c5b8ad4fc945b93ea730dcb01)
(k 7 13 0x15b0d1264393e5344fc947d63bd44f81b4fa4aa7cf5638ad284589421dd5a9321c4a94d25c6d21542568ad60a7e1aed19a4c442e2a9524aad86812ec354899285aa2dd2356c3449b1e0242c42c4692ac388a6aa90a6adcc3afaa63068e28ec38587791c3453a4610e49c950985b1dfa12389a16a90774c9234bd4f0d0b11272585b1deae3)))
(br 87
(br 125
(br 89
(k 7 12 0x12133505072c25011330d2b852b9486b254f2f1ca56e1a21282a1abb968e5436020f697d6c64a02a7282bb91a1c5c93a869094643fc36769f13d4e85692ae5948a525ee515a4ec8632f3080a9e0a27aa4bf4554ca8cc352a0a782cd44ec8494c358a25480c144ec64328a964a470d7285712a7f202a766b0c255fa25af5978fd21c928a596a1280cbc196c3057287b14d97a776186856d554943456c96430b)
(br 79
(k 7 9 0xfd4e94a4958a46d5b091254bde64bd058c93d0daab26a2b69a52a7612e50da4695a7693b0e54d53b0924b0bad9250952b53b0913a92c145be0a254a576c669b211a60fd419a73b42d2f4b8c52547b15aed325830d)
(br 114
(k 7 11 0x4144bcc3868f330e134d091a1c4eb0c7b8484ccd3979ec99aac32b0d238693c30e12434a0c243f4ad84a1a87ac884b0c86c8c53612f39e92553460b0c86886d3613233cca6a1a92c2e4242c1fac3328f723828438f73313a86c8ca2a521b49786982c314d4a6128cbce5e77)
(k 7 12 0x809de470521642d0648d0b56852c94cd799532107b97986274a9254ad18254b249e12e32582c3101325872f25ea6c2c558aaa0a8d3149561880a75290b14692f0ca2c4e3615353a56d542748d9e962fd3dc8cef0d))))
(br 121
(k 7 14 0x78cac8599219ac513ead18e4fa94951a70b0a52b49569c269a3245689566bc56614a4ab4c5899a4acac222a0d9d0e34d2ae50cd2951234cf14ac862b250a4b4e16f52567292b31c9e8b7d765ee51da7284ed35ab2184c649a84e9ab355989794b2d274fd638c518a569726aacc628a5b165a7e93ac74392b14a2465350b1d9b01)
(k 6 8 0x21a2660b0124a638b3a4a1a31c9982bd472890a258e415ea1dcf52b61aed10163909868509e30d61901203091ea43602990f186b0e16e3)))
(br 99
(br 121
(br 151
(k 6 10 0x24a4d602087336027f918a78ca84f122a8491d4b4cd809ea294a18ca5c8aa32216a512585a2aa929dead3)
(k 7 12 0x11b1110188901aca1cb1202cd0a14389929d5713084acd15928cd809ea525474de26202334f192c4450c26be0b184a8488a034b0b345509928a180b348a9e21eac125b1555846b148aa5a9aa864713a79fc898a74254214f138c91919a76d444c9db2d78880d6480d2da68f0c53c4d3888d3848ab3c4254dad38a8d34b46a9e44247d96b36023b498a4ad31a7217a8e53b501486329f))
(br 129
(k 7 10 0xed48c09d7ac156e435011daf55585c962ed406467f080a1da6788f58288ea0a99424829eaed5ba3c14e69bc4e386a022dc750fa53bc42ddda53b4deb2f26260a0229e3214ed31a69a9da3b583210812dca6a94fa2954e242c129a7d76c15ea9f)
(k 6 11 0xf114a304faf5146ed1da2e4b32a447a95eb2f20220aa912f415dac17aa7c5299a14b09216a10234faa129cff237e91911e10ea32a4a513a52adca797b4dea2dc58c2de2e3)))
(br 129
(br 151
(k 7 10 0x72c34f50f5435224f87acc4b6f104e9555695f5cdcb0d262f52db245384e932c926684a85ca27aa180864a644ea9deb2320a39602065619da9d4244f64682b961a24648dca993b5ea9722627a56bb47195aa7868e311e992deed1234e90a23c7354a9dead3)
(br 79
(k 5 8 0x1e2649a63cc848cac4435e2cd01e65733af8974aca7a38eb8c89d264ed132435da53d1deb05)
(k 7 11 0xf5242c908386bc50527a4c53d505ea1629930d0986c8c30d09282f591cdc828ab2744e98a56a5c72a861210d789929d21a9761886a7486a5ca1769051caa10eb4050272b144b872a847975c349192ef54cd7c9ea2666a6e0e54bb0c72a9e3221ac323a79a9ced7890d0f5396828e9ab3d1db136982c91972a9c8cdbc3f9193d5775f1ea8ca3a6a8b358d1e0a8f)))
(br 121
(k 5 8 0x66c043d4ff1307f55c2419aab3f83fc4d5234d3f2b15a7a93f210ab466222cc47c6612e5)
(k 7 12 0x89bd4fd192919e24784eb2469bd4f197c3451ced488e38e8ed568c33b430d9b1d478cd0857694e69ab53e27c2753f1907f2a6be13b5f34d3f2b14227c61a3d3ae523a5d89930dca958959caa7162993b45092ec34783f90aa11da57e667925c3e95229c7d58b4d3f0d82882a7c509924b9a6b32461ecc323c9f829a70d1239e91925e5e13aa713ac308534d3f3321a9982b9602eb)))))))
(br 151
(br 99
(br 121
(k 7 13 0x44c354cd14b2d8091544cb32a5ea97202405038e89687f22c8791b15253961208b899bc258e5236267f07f92a02af20292a1caea6a0af43b964a80cb62aa11da23c529caf98a8e52961214f1d26692c2c5483587d43d552d52c55ead318a818cd8592d89bc496a2a14333096a2a6f509154843bcb54b2511e2c64aed8589d1aa2932d52a86022c45351ea513a52a5c06b2d528a572a861319)
(br 129
(k 7 11 0x26c7546a03232366291d136c58984eadc758689b06f899d486a7d1d0ed8d86f2de3b4d07d4f8215627d8ebe5eb052622dcb17683691aa51154393e2ccb7a09f45b9211553ac554aed136a77ab4c62a261f4a77a83d53f1d4cc98a1a990f691a9ced2a9313d42ed2b988912ed2b91c34f22e4d53b50d0a754bd5a6f1)
(br 113
(k 7 11 0x237132370d11b44d2582a9423b23508bb82b1486854a72a58288d8d39ca9499a72f9456262bb1507d96c9616f512d52852636a5378227392ee5a4b62aa508dd254acd5084fb357f0105dc14f50bb8acb45dc350e5b8cd162f531417e7922aaf86a6616f1)
(k 7 10 0xe50fa245aa285cb254345c8bf4b5196a89f86bc445656728c107d2fd3eb18689688f9da9632ed087b3aaa8685992d72a1c9f12b8aa5aa5928b92ceaaa1a92aa44ad67a6915ae8b323c92d9e5aa5378a90ea4f9caa53e8b313ec129295a95daf5))))
(br 91
(br 129
(br 120
(k 7 11 0x414c51313acf9628f96a9da31462cf60a2e47cab4759f33d0a942cc63b1324629d9e23a9d116484a94c94ead98bd48e8ad065569a7694b8569368b26456936274792fa9c8e992c39184e9d4f503bb253ac523a850ea2d6f51d5327688b2154ead988ed131474ea64a759f0d)
(br 100
(k 7 9 0x10d2b44750138dd6c512919e9da486d0ca911053ea641947767a7432843d54eaad86bb44c92913a4cb3ec22449d19e91a64ee14e9127439a644e932c395b948691d1330d21eaa1c71d1ca54c550d26886ab4a9948971531533e26f5)
(br 105
(k 6 9 0xd51121b5155095aed1aae31152b54e21cad848828cab12569e88772a849892e1fd66ad76c3447522728454fa6ac4c3b54a3953a4ca1eaa2e412cfa9929ced8283ec847197315172245f28ac4e82f5)
(k 7 10 0x454e535452bd45d8f30d0f984836b8c36bb4e58a895c543990ee586862c75153544f50ee510f0d91a849ca3a354b93b4ea14262c6cd55d89ea2a8e91b4753d7ca841fd32c5718b92849d03e9bc7713a549234c99692e58683e90ab10fa99116a521a6194ea913e19e9d8ea5deb05))))
(br 117
(k 7 11 0x64a7313484549398984eaa5c61fce31c6c3242ed8dcac3b54a5083b4eb949082b4feb395812e3ca758a569431972c24283058d88dc148119246e0aa99590515abf27a8d8a125d724253b2372c044f4d55098a284c5828d52ec6a942e51426ac24529770592871c14bf0ad71c8e0211ea134c4f6030514a50b5452932788849fcbb5091d2133d4bb144060a5f9e2cd17e4752578ab626f9)
(k 6 9 0x48636f5082aa637011a60c97a89f78b0e370d099c14f15d933698a5282ad1846a8d53d57e27e0a27da67d15a629ea86a6636f9)))
(br 103
(br 125
(br 129
(k 7 14 0x1e4c9598a55d84e916c913a435624c4f54054a790b12b5aa1fdea9111e2649d5991665a39dc1ea86a5476a84a5355662747aa7d015c84f60a7aa1b47588ed132d50b9769016aa95763544f50d6ac6d092755a8719224489a42c9769013261a24445982c97a90d2744f1927356a9c60886c0572354769aaa55d83ad547aa1ac14255a97)
(br 134
(k 6 9 0x5495a7725c0ef552aa9756856a1c29a5d761768709d26a9539a9d9221c2ed0e53a2c298e697a3ccc5da6e08b2ecee438e42a4ad2ecee439968f1b)
(k 7 12 0xa176aec1968e176656ac6c354ad888c315eb38c82ec6d6ac651109d82aa6661aa5693b11464c32222760aa9758bb4dc45889967053fd1e373513a769ea2549d232ed649762bc465da972a425e669f236b356c842bd024a9ea202b3152bb6a8a3ca489a12d546d5af9)))
(br 129
(br 120
(k 5 7 0x9f2ed2b1765399430d525c9622c53a77045a7d724351d09145c8d62f5)
(k 7 10 0x10d459dc7a8b12b61a8721aa710d4394ea10ad6a89d354b97a87512c5d95a8730e1a970b91caa14389d538a11cb3d143611ca9d1dab94b94748d1114e395424bbb61a27c4fa1c2da9c5ca5deb0505995aed4389d53876ab52e80859a1c97099599dc4ba9c538a15d83ea649559bb4539234392ead86810ec186ab4254917693221d16b314b9492386a9deac9))
(k 7 11 0xaf1427a8bf7c90d78a1c599863990d3e4e55190d8dcdc0ad64ccc619925dbc61a30d09186f5728e526684d6486a05f29709f3958627ce5769160a512e5da85caed8989f4ad2192892a322cebf5691912f1350b961217e2c492a12a182c4df2294ad212286468db9602eb)))
(br 117
(k 7 9 0x10119b050ed2b5f69f19a8485493e7782cac5684fae5254660a3244bab5f7211428089f4a87dc059a2132556be4142878988da8454842a1d43138282ba5444d0ea12328993ead848c329a8d0852350ea12e443ab60213e5691b549dc236732154246d5a8710e4f8b961a5df6e5)
(br 125
(k 7 12 0x9f13e0dea31769f2be660fec38d9dc8d97669a6215abb7c850b4c7cc6cfe05dc8cdb0d11291b94f957a1c1a731869f21aaf92970d1127cb96122ecd39089f4846ab952313ec10c9868c9728ad3955e7b99a9c4b5097c821cc3a59a72d424404f62850f33868870d33d90ead9094b1a68730dca242465ca18735445aa30e1b4b24286ccc769ea729e26a8bb86b4d3e97)
(k 6 8 0x434974ac7c91b435ea0c143c35da9f2364551b868ad3350d85899a370d809211a69989f30e370d7a8d310d3b87aa7da70b0de15a8b4386a95b414fc6df2e3))))))
(br 155
(br 103
(br 117
(br 125
(k 5 8 0x6495b2112a6a8195272544d5af91065545792e650a9498e621299234933ba9d5b0d)
(k 7 12 0x23aa111e50c642855b130c12747f29c50abe561358da5725548b090aa1304528c329d825b8ed2748d58539355431972c1482846d42d517ee51ca6aab626f91ca426aa394f21d4ad0ad28612e5a98ed424c627472aa416e9d8ebc44e95b093b8318f10c354c14bf3bc74ad0c382b963647460b9484ab6262fc2b57e45489ab28550c244850a5152154c145c9621871b548c32c53a30d2557bc6570d))
(br 125
(k 7 12 0x13d44d5a226ad7c89f222ad9087cc4c4f95b21a5a5c908ad868ad7c87ca45662a47ca44c90ee3b49d32a7264922b30875987961a7c4f8b327d259088728f13868b344df2ad3fc6c7ea0a25b1124b090c34fc6e6a2b5f22549f3244abb44fbd45993e84ab642254328e29d27a7aa7c4e91ac9159438a924a94ccd1b4a89d91a6f90ab61aaf)
(k 7 11 0xa19292586d6430d4286c14495f24b4f924a61ab2e57aa8c2fc48eaaad3245f9192fd46f109e4f8ad47460b252e2a30557bd61a2b421d3e27bd4555ea82abdca3d4ad21a7a98256a5c1b46f50895c161aaf7cccc13e64bc61a495ca142e515956c35f31b)))
(br 95
(br 117
(k 7 10 0xa0ab4a14387d284ad5b986e50468e358cae464ad862dc92a3649656c3548a144dcb050ad5b8e533586254ad0a17295b25918b789be40f94a8a9469dc4183bc25227295a879184cb348d9238483fc95f2ad09293342c75425495ae55b94d21272c9495c6d870d)
(k 7 10 0xfd1faa906aadda6f91ea7eb1c7a8c727dfa26227d2afd35427d86f50a94fab5f31b061aa4a34f8212a14990e4fbf492bd58e3550d13e21c9f63a1afd09f63bd42c4ad27e1a13eb163bb41254fa55fa07d4faa5ea132a16abe5a70b))
(br 121
(k 6 12 0x2ac9f4aa4212a615899b25052a7e4b111db030f9928872c51e494874fc2c819035889f90c64918fd59878b144e5caa17c85a4e548dfa7ca84354fd395424b58a29deb6f3f90952d1f13)
(br 129
(k 7 10 0x16687058bb5eaab132849dab72168f1da1db0d466be3b47aa4225e1a8cd7d6e058bb4fdafc364623243a3e166f062be60a0a1a0c6dfa42e2a1829b8682c50576c6d150a39f5f22dddb217a82dcde53bd6329f)
(k 7 10 0xf13f4ed156e5156f507a9db391da913950e8f07e9da868ed7ad650eaf2327a8af4a82264a7ad650e3f43ebb5629f12b19b1d1a65050950a7dfa0b17e9ead32845098b057c87e9f33b48c4badc2e5263d4c55b9fe261323348299b55095829e2c51f2a137abc425257e89978882c55257ca7e16e3)))))
(br 129
(br 125
(k 7 12 0x439630d16222cc12760b19033a760a0ce9d6a8255faed0ee2b6a30d98853ab412b51328a5254ee2355aed15a19c774eb54338b12b6a226a408d54a99d3af594c4c6186f6a88d30d0e30c33b552a29c8d1164b95632b560a0ca4394f0d14f0558c8c355222b5194f4ed2329ec16724f4b08959ebb48ca922567ad594856963433544654a569dc3b8f956895415524f5aa7f1fa768d5568f9828a19e99e6b1b)
(br 140
(k 7 9 0x539869d050ac51627586d5186538ad23ab711333b0d3a25c6f29cc36092114a434b34ec14618e2275826aac516f513e558a32ac51b54de21c474d559a7b4f4589cc4c46ccc3991b1d538538ce4ba7586e5)
(br 130
(k 6 9 0x9aa72a11dab914e76cf49ea661d68b11a4fbb42d916a795c348685593e2e52e53cce3a9584bd3c8729e46f5)
(br 120
(k 6 8 0x27495266275da2554e77246999943acf25892b2b08730c45ac6462e446a1ab109f4594e4ad869d9089d0c395a9ea1ac63af5)
(k 7 11 0x8746986fd11a61b9430e7a51b5412a3ca5c4b94e8d2c5d629c8d2c50e1dc2a4b13b94e8d28432a5d870d0f25889d2558635453b0d2e254b117c255565388b58b0c5c93a86a1d1af50872551d7a839a5459e6629c8d91a1e1a3d4fd2670d14e3b8ab4bc744c52926269438b32acee2752957cab3382d8ef294bbb626c9)))))
(br 125
(br 141
(k 7 10 0x4a41965b05073598952c4ad3b8ad3549f12a44d5a773f8f12a43b5669130c4f566d51fa13a4abc67a82a7ccf3513e2c4ad5d8f10fea916256aec5483faa4ea2a55a162a95d994ef0d1422c5254a92d2561a0cea12cc86aa5aa0fe2ee5b0d0e65d8fe2fcce3bc955af9)
(k 6 9 0x11a6a9636386a26bb0569632d3294e89bac89856c9458a962760b194f8d57c8ad0775f8c953a2c4f95a2b4eebb1198284f95a5315a735f87789a5e1b33))
(k 7 11 0xbf1f495a86370505fb96370105b97e852a60a2dc470ea3c9dcbf7891d234c32b425d7e494ed1c8ed3292d5165610a3b9531d53c145c986588c32c4ea2c4f23b576f191c34869ca2b4e57c84ea9c8d93aa91aaf913a6ab94549da1dc9799c360b13)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 112 (by decide) [101] [] (by decide) OMA.W315FirstRed.r_bits112 OMA.W315FirstRed.b_bits112
      OMA.W315FirstRed.closed112 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15
