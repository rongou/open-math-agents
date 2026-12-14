import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2`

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

def rootR112 : Nat := 0x2000000000000000000000000031000000000000000000000000000
def rootB112 : Nat := 0xe020000000000000000000000000

lemma r_bits112 : ∀ x : Fin 218, Bit rootR112 x.val → x.val = 108 ∨ x.val = 112 ∨ x.val = 217 ∨ x.val ∈ ([113] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits112 : ∀ x : Fin 218, Bit rootB112 x.val → (108 < x.val ∧ x.val < 112) ∨ x.val ∈ ([101] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed112 : ClosedState 218 (rootR112, rootB112) :=
(br 134
(br 91
(br 86
(br 95
(k 7 11 0x4b509092be65b2b24624af1405099d8f9959fc4fc77c26769722e1f32792917809de4fd2b22e404f992af4a920292accff1b1fe24f013d42ce2ef19d9273f6563d48b9174764af109f8bc0636d31325554e1614887f4cbc64a425fe4252d0f639c6ddeeb)
(br 105
(k 6 10 0x41994388fad52b69294e5252535cbc2aaff3d4fa27e1249cf19289f53c8424a915e87f9ea7d29d53130971e275a153eb1)
(br 100
(k 6 8 0x438a71f49e9d23646d03236ef4e9cc9da4243899494f525f018d92f819fc136ef44e669692144e7e3161297)
(br 120
(k 6 9 0x12112290d352d13a96cbc3acfe579232512e8d9d7170a74292d45d22bd2361232f96841aa4ef4c94e25e89d4c97aa489a5eef9291313f37cbc36ac62ebb)
(k 7 9 0x7f9deeb2ec44d3a57890b544caee7e1aa59d56129727e99a1208399b1499a36d59e8c522e3e95ed593a847783acff176a8918df2f2c5760ff271423548748aed563bcc50ff84a2ed54bcb450e4e8d9762bd1b40c9287f4c94ebb978f946c98c0e2625c1b5064baed62e7)))))
(br 98
(br 76
(k 7 11 0xfe39c6cff3bc89a5f031923ba3632479398ab4b98e3fc55e2697be5761fe811dcef75c8c485762ec3bbfe4e8d88da2697974a19e606e71d699a3613e73a7f210c66393f334b845df275ccc205d73f1cf1b5d89d23e971ceb33ae0705)
(br 97
(k 6 9 0x1fc93a7e4da5caf1f26497e256f97389f13e48abc27d3ac909f4eb5de31b0851b5364f839e368ba26f148838cbc97c4c8da7f0550aec83838cf5422ede24fd0782848a857eeb)
(br 132
(k 5 9 0xbb44a5c9127489a8449e5625d3e2edde4acbb75cb46b97675907190a138848a5ddec9)
(br 139
(k 7 10 0x1233c4c705993f3b78a8c488d6971424baec4bbac4ac833f8835d83fbc53a31cbb4f8870c9af877c6d7e891e22ecee912627c92d8aa0d461126b3ac27d22bb4b9143c58e4b878ced4625e6aa44829e296a84416769f5d850b55d66f)
(k 6 9 0x4149094709d389460e1373f0e651a752d97bc48997e83bac4bde2918285772f96bbc2ad234145193ef1176e7448e7414518eb57bc5223ac9f26c8289b1d6af78a44414f148a8cdf25)))))
(br 106
(br 80
(k 7 11 0x12728d1b13ed31a6408911cc9728dde1cc971fed34f92f20241a042be5e9f1224b946ef37ccc75a4e0ab42922eb23a48a8e7e41c7c9d680c9da6a727e0d69799880ced2b9392b69880b4c80a8c4c53d809fe363bc47cac5255d5460a69c74588972ce0a9f75c5c4bcbf8d882cfd274b91b5790713f8bc15d6c3)
(br 84
(k 5 7 0x4149f94f4fdf2d31a71720ac313f738eb12182cac82aeda6a7)
(k 7 11 0x6997e4b1de81a0c89a5ebb0978c897a9da63bd7e8512e2ae4620e978eb93a9da62aa7d0d395a9cab5fa4439d461e57646ca3698ab26c1f546bf99891454449df2d92869afc5fa8e2e10aab146bf27e5db9d4ebd0ef4d8bb3be4a1d64197e69a7c5d9d6978b891a5a9734c5db9e120d34fa154e40c2ee7e8dc14bf236819465db9c499223fc399feeb4fb4cfab1)))
(br 94
(br 83
(k 7 10 0x2fc81b9cf10c92fd12324bf548c951cfc2eca33bd0364b042ecca15639c9c559cf0307391bac3be32919cebb449e449c1e487aac0ceb32a74475d63bd038c87ea03274fc4fa7eeb5f83fcf2bb0f241d3f51c0dce1274fceb8e9c4938ab3acf21d71d9f965e285)
(br 146
(k 6 10 0x113146548ef47d7693cb451826d2f96aeddec9051ced2313e51cbdfa35d1313f2f28df280b4c7584890ad33ad3e3ac7d5487d51afc4893e31caf2ed3623693a0e912142ccf23bcf9969f546e7)
(k 7 10 0x2a44b5fe77aec739a6850bb28dce2369f69c541922ad0a9d27d120eaa32243aa449d4d842a7ca35f8698ef5fa7c77a8c1cd929b3eccc13f33699e22a4bb3ac1d522f113e6f112518bf3c53e45a28d320cbf1925fa8c789a61df1b5fa7e2b17)))
(br 78
(br 130
(k 7 10 0x44438c84405531b1016393627d01325124048f90ad31464db1cfb3313346d034488dacd8e991119689709da7da689998c71a74915239c06364749f75c5c9993f8191741c90a0695cbda6a715b4ae7e25cc7999d6324a116c31ebe6f256e71cf111e254cf636c3)
(br 122
(k 5 6 0x30c6193e972ac35e36f108ec6eb6476264bd4ed3)
(br 66
(k 6 9 0x509d4d71df1913261b9c8e9ae4fbc450897a24de1f32f404d72271d2024f9af333e893c04d727d4ed3)
(br 58
(k 6 10 0x1dc4ba06c726c619a630dce77acc8c8c3969ce699e27104bbbd921fe77cb5ce6991318e4ba06c9121638a39f91393a06e7266d3aa9f41bdde25e73b1cc33890910197b0dfaa1)
(k 7 11 0x97c0d275392f999dc6bacc81b1c78a06939fe3065e8893349c53a670364889bf5af65133818c74c92188c741c5ce1131729da61a701206915087fa0677a25923e503236698d31dc97962b331e4e81a44619ce2231769c048d8a714ea97f9de81b24cb45)))))
(br 66
(k 7 11 0x1ce2646ba564fb0d7f1b15569ac43fda69197e34e5e4050e1632334c8d93e95a02bfa6a8445d2778a0a414f110548d7644d86a12fe7e28cf11328b91361a842a4a161932bf8d889a8454a9da60ab93a36bf14ed30bb34d0353c6582f5)
(k 7 10 0x4148ca0a226a35f9933f1524b8a951877a26a125ec963844d42fd5dcb44897e2ec9697f13176ef509054bd132d29ebbd931b162518912ed2e13f51a4f3b46d7e0e65dc9d1b40d92c107fa5e8ea8d820da63c4d422375b25f13549274bd4ed3)))))))
(br 96
(br 95
(br 86
(br 74
(k 6 9 0x23622e1e759944587319439a4eff75d54aaa4c7f8a7759517d873184759f67f996aab10e6212737d8de2127f1fe7322e6b9bcc28d21e9391b22d0b12e7b778a30f67321e8b7f927236939cdf6c9)
(k 7 12 0x18a8d021e4637d264a4792d499b44b4c99283e576872ac0de45e8affa4a34ca3ed8a10e3d8df334bc2ecb425c87899334bd4e7d7a8872168ba469795529d497f8a77d9447f8c28d42a2c97a128b893bf4a4949328faf90c924e4efb92acc1ccf64592e1ec53a2c9758889a4687a9c48947275591b222851d727216974384387b4ba2d1aef))
(br 74
(br 100
(k 6 9 0x85a3693bbc93bec9d81ce767b7784ace64b9ec8b7f81fcf7277da9c97a2e858424f642d2f37c9df61f7332163dc9dfea3)
(k 7 10 0x588ff3d8af49a9c91a16257231df190ef3ae475558946830939bd463d8399bc3786f1edff551233fcf64bd1b23697c9cdf19588651d67fa8f1912775d550e911d67f87dbfd2625e75a1c931d69782da14977f9ed4e1ec9ac5c318973dc8c93116498973dbfd630f2363ee163ed2624ef95989313baabfcfb51891c9cf53fc3fd2f398f649bed62d7))
(br 98
(k 6 9 0x3d4fb5da644c9269107f9de91438ff3ed263fc84bbc7f926fb46abc245262ecd74c91aa323a5768e0ee43a161e04b469dc7fa1d7620d1d1de50d253bc3c3bd123ed1a4caee4eab)
(br 106
(k 7 11 0x2ac4490aa714f1d12e5784490a8b1fe7b538fb3d44cbbd570f21e45c55c3dea7c9331570f77a0c24df67f916779493bc779fe65578890de499f5463bc77c9d5610a3fcefaa964146fb379267d1f6459566553a448f94787a5e29e46246ab1565396429cb391a648d7c887aac292654c94f2312746d0f4cc5dea29c53c5cab7d8a307b45832da432d551940a9dfebb)
(k 6 8 0x10b3fe9228e7faed566518f15146226935895728c9d9ec489932f5387731c8b2661de1e93aac918879ecfa2ac879eeae97a9d0af5)))))
(br 100
(br 122
(k 6 8 0x25eef0870fb81a4f3197a9c978c322f5722e22c939ce332f5392f3fc85c5d469514e978ef087cbd16d745c3887b4bc45e5e714aa9e92ad)
(br 119
(k 7 10 0x2ac2065dcbd12a722622d0e1366f9783e95481994f624e6555a744392721c97559134bc939354be068753ab40fa40e5e9b22c4b89e95f9d9cc973e95f24f2343e867b5389391b49c43c0cfb2f42c93c5d6695)
(k 7 11 0x25497946568a30df2f5e897b0d0f45d2aa705ecbd4e518931273d839c9e5ea7126a34ab5c5d956274bd53832a9cad1762ec4bce65d9472753af68a12f44a9e2a12ed31aea309b3ecae40ca322c919ce5e4ed2311190c9c88ccc4ca932f12e4c9f449d0fb392343e5f433da9d2aff)))
(br 125
(br 107
(k 7 11 0x3d457b141ee468598629dff210de23576578214f2bd53cbc3d88ba76f531526a315e4b8a7978651361bd2249af64a12653af50a10a3e9ddeab123693a164fdfe155378a32bd1b494443fc6faac865e127618973d8d397a9ca33e84be4ea728e2e10b3f43c4fe530315e51c9d2695)
(br 83
(k 7 12 0xc324c3995e49c81d1d2627e93a45870712a2b451aee7e4954393c5c12624e8e853556212ea4a8ec34a8a4ac62f0f07b75a1e938bb24ed55186a92a910d512e95216870f2b56212b0f0ca256aaad2ee42ff12740c24e819bd2ab124ec324ed54882bccabd56831889214debd26693b55764c44e890d554d4a87b30d0a3906f5e90abb1fe618bb37b561f2f)
(k 7 10 0x28c5892797aec6184aab56612a6f24d4707095588a32cd221bc8d24d5a12aad2edfe3fc6aa2e7fac49587a5c7fa5e4b824e4abd0de46926ad14628d5628d26c51fe61873246c3a18ad49a564e24c4ec4697b55379269143c515553784a9bd1a12a8d49ab60eaf)))
(br 105
(k 7 11 0x42c91ab52f0724620f230bb43cbe1e2c443b544a85da1daaf98ba9c20d0f7e9eac713a0df2f42c85925919f49314e51c5d2a24a29c511772d1f50f2f42dfa48c22d4f2f24dead72064a899a1d5612a972ac2552ea348843a6d760aaa34f590a26113a4a2e8d4aa5d5a11690845a36264aab44d86f25d2ab122a4aa8daeff)
(br 135
(br 85
(k 7 8 0xf53f47e9ead51357ea5c524e254e4a4a5356abbc29c773d88746bfc40d4e50c25e87237a8a19ab23778266d6849dc21c7784a35ff21093bbc2f9de97568bd2b48d1de7fa151e25cbd2b4388ff5e84b3ba154eb1)
(k 7 11 0x25e4a8979de4bd137fa343fd1a875dab4455164d9d61de84c8cc33fe421bcf53fcc397abc1ee463f58651e421eb233fc7ec4c1ed86954b92f2147f8ff908a9aee5ebd0eb4987fd4d2f3da54f2a71d614e639ed07918c72ee2e3f45d90af56182158e5da3c9b25e5e8eb3d50aa73c8ef3fc4798e61a146198e57a551a2543da2eef095618bb8b84ce927b91bd42353611a42ab51626c7b4abfd2eb1))
(br 140
(k 7 9 0x83a9caf04a9871f5789120d8e30d2342c55d62836bbd429d2221caf2ac9729d762c4a329daeff0af08558a9e4640c53c9d561626aa9c9388f28cd581aae8e29ca328eb11629723453aad222c48baf576ef)
(br 145
(k 7 12 0xc331c5692f3fdaebb07fd253622a6aa6ce241883116ad778eb08b21e8675ab4d74aabc778ef5395e1869b2cc50cd54aabc6a9554aac5228e87b41cff0b1abbd5ae1de50d2aaf16622d5e8716622c26dde7b53ac55a50c3dbd4fd16289bfd769715e244bb2b4a77f8ad49ca388549d2256baddeab)
(k 6 8 0xa3aec7c9eb2715a116875dbfca3a2a5d90993bbc8f98e44d0b6ba2e4ed0b45dde35c7aab45d9ae56a8c779575d9af211ae2a68b5dc4dfe97))))))))
(br 106
(br 95
(br 75
(br 133
(k 5 7 0x8fa2ed30953bd2256a033f03da44ad4a9115860327)
(k 7 12 0xa161c3c095ab8ee66ff09f2d6ad48dfe2b44393f6b8b8752b4499868b9fa779ff6b87a2c4f93f49dde2b49f8b84a93258a0c91a4e8aa13011027787b4aa4496ab496a1269a7dff3b10187a4610ef510f018b898917968a399a77711464cd2743d2da9a7653465febb2665ac5f8b89f30d2925aff06350e6b17878bb0ee40a442ec49a44ee40a9c3a8874888756a5426aadb0c064efb))
(br 147
(br 93
(k 5 9 0x23556c503d95637a44da59ab4b112f48cc60caaf29d0225efb48c80b9d6699)
(br 81
(k 6 8 0x216155f677166e74747d8931ce7b9f8ef8a8771bc2926f7dd1df29112a7784abedf21ed66ad28e276e70f67cbeec61031727e989de162166f12a4cb9d6701)
(k 7 11 0x1f6931fe7b135a9a8eab142545095383d92646d0ead1de4aa84a7489cc3c83dbed4e2248d2029917a915593b42c8dd3c8dc5cfb5092324a18e2e84ceca89239fa5b0b202539094a89559bec498ef73c6d5a7f07fa4d6245cfb5095a3ed4ed311b499561871b1870b2ae46236ef2369dc062a142914052b2b5f2254a12169190b73a6566af)))
(br 115
(k 7 11 0x4c43fe7715095a2e464ed2b8aabc7e8b196884a656629c991fb579189ea6448e02276997fd5e2abb2562467b4bdf61662fa4c569624b04b5095a7b8592b42d5e13b59bec24237d3c9977a030b51826647010962fbed773f2927e8a1aae9f7788b2be4628ca4a12af242bb9fa2b1b)
(br 139
(k 7 11 0x146508f94fc6d0f09f8d90f46e4622cfb147019fa1421627df68b9f89fa468b998ad20333425a6262fb246284b198a2e1f5d21e8d91b2033f4589f1f73f518405173f15a5092b1b59b346994643dde7f851af49926aa180c544f84492292a7d8a4b4911f28d5689f58843bec21e37052a298c3d32bb)
(br 83
(k 7 10 0x2ec8b11634c43a2e66fb27e22caf91bbc15a7b4c5234551607b4f902995d91557bfc4552329889455230b645bfe8615e731a6fb13ebb2a6a690e225154fa2e5e09f5d9175317639917231762633345bfcf70f)
(br 67
(k 7 9 0x13145485abc27e5ed31f2132f944c99bee5e4cc4f962569332f7faec598f9405162ec66976b30995dbe68f1b1354bd764d4ff3d85d8bb45d1c7d89f2657645cbc4589f26576ff988406a7354bc45bfe2b0f)
(k 7 12 0xa31460e7233e4b357d7448cb3578b351b34409663fd3ebb176978d37f90b3ec9193e2be56954067e4bd232862be9aff87887aac5dcbc55c8c45bfeae1f655c3c618a124cc32ae7e2ae1e8b2168d93f899fea32168d8ab4ad0bae99aaf12504b9f98afb4f842ac48955aee8e77)))))))
(br 93
(br 115
(br 89
(k 6 8 0x27f051361bd4644af447d2f43ab429d124bd161f653cbd0ea9116127adcbd0e0de9b27cfab111f48c4fcdf2faa9032c4873292325efb40cf240e0a99)
(k 7 12 0x4bd16929f6bd11b9889122c7d9f87d9c646b10a49067519516a929290a624bc28e7697bfe2a202af91a6427d7a28c8d8ff1565f9fc153228ca4c1425f2d46df68754a244c9fe7d91b43c45e5a9709f264be579373f82b143fa5e1c67e1f72d425fe21ca343c8b808808e22fcfe06ad12f8a866bf6467d9094552120a6694697cfdfe484a1a1ccd2869fc161ea7))
(br 127
(k 7 10 0x11921e9fbec4adf727232465055acdf1708f93abc8789b23df62241c61e8f8ba7c4bd2d1d7338287b15a44cbc9aa628f8789b2c444aa5a643ca9a8f2d4cd2724f2f7da1c0be38a7d8a3ec8fa43054c827f19479c5621b48790f90a4696a2d5a9719a9788d25e873361e28c8aa0e3221c99a129fa8ccd7d899123a886590aa60aa7)
(k 7 11 0x34c157474be5a8c90918637a5d2f918c318af982c7c69a323345199a97c9df60df3f828711eb1914737c142cc5260a898d8eb2cc891129fb165afb07ccbd0e82962d34fc5c8aa4675898d1d1725a98a5e1b4999aa1cc519a3362e51d174bc3ccd50e894f844a6420e0ac52c421d16ad4b9212463d4fda390197c4c9aa2e11afd3ee5e8709fa146f4cc145eb354f0f)))
(br 97
(br 87
(k 6 8 0xf93ac7c9d68727e8d9d74721675a5c24646246a17c8b380c9c508917e8a18c899bae0b0708aa9e5649c871434aa5d5641e3621c4ba0e95415d70f)
(k 7 11 0x1f6b324e9f93f4a84aa44835481e9229512aa987a5c8ca0a1431b7d875c148dbee0e33505284759f6bd0711b50e2552eab87a7c25e7e13f41d22fb93882a3c27e6f20d9a4b848cfdf623b3f82c1dd61f675a1c75b349094d48ceb41d2a82d444b8a97a8951194bb35f620a90aa43d8fe37b35d73f19a12eab3eceb4ac261ea7))
(br 98
(k 7 10 0x38a0a4aa5c1ddd69392e15b2596821d17292472187bbc264fb3f8793ed2e097a3c3c3b95a4f9032fcfd16e712e25d3e08bab52f2d778ad13f3a95b032424f95a9773acc738e78a92324282c3d2e1dee71439094382a5f0fae87c9d68724687c1c4f895558a3a470737a5e6643ce721e8390773923059292b15683a1eeb1214690f26b194abfe12af)
(br 94
(br 83
(k 7 11 0x2bcab15e20dff1908b12345bfe6612a5899a8b1fea39f87315aa393bec8a9214555e2b490a7c45abc7fa8e7ee707b3ad0e1d685669350f644a14a9a8866aac19a4ab9cf610ceb55a14a99f8898814392b350e72ac8d898654386525291aad2a85038a14a28cac51648cff22a8b3ad5f0f)
(k 7 11 0x27c256061f481ab49551b9c1d63f916879a88b3ae8e4b5de14645c9493bedceab04050ea37f843cd52f10eff25a58d359fa025adf23adff174f87fa7ca30fd42921549018a859cd6068b49451c5dced321e4550108d94c1dce49c7c9d68708391a1e69c1e66156809d70f20ed30b3455de83b9e4aaf))
(k 7 12 0xeb15a970ad4bb9c758852a473a8c56a5e7e27e12123779237fccc558ff1c5f62567173cfc8b93f485feeb45a9c4049f5384b9d4ad20a9f8392d13e27e5a46e46a177acc4184ac24a7157298790f8090f48dde20a6d13341c1c20cad27e764b52345a16977f88d95642d1b4ad169526c12a752b533230ef50c54549325092349d0f4a92708b96bfd5a97085a468ba78ad27e9592845cfd3b84c1dceaf))))))
(br 86
(br 95
(br 141
(br 115
(k 6 9 0x11742464c94448fb3c4f6953bc22e4b3117645c8c2927f2eca4a2d8a3ee6a4a8a32ec51e92b0bc64af9)
(k 7 11 0x39a7c9fa4c1670b48cde3e50942d4749c9c42d6622d23ab825f6b39976b3a3a1c1f72f3d8fd85878acd0e4b4fd3ec39a5e9dbc53ed71e21574fbc64a2ec8580a460be3686d4abd4ba92a2c49f92bc44985f1b48d3793f019f8951224abd4ef08b6695227ce70108ec94954fcde58bc443aed661267f126a32a428f6192bc443aedf317))
(br 146
(br 120
(k 7 11 0x1ee5f0f22e738991bc9f978ab27c69aa69336822d932f17669cecf73f10e3d869bed3e21e9fc5d173113b8f858aed2734c5d86f45cfe2eb308fd265a44d1747c1eec35328efb9f837926959f74793be449e2210a3991651a7e8eeb)
(br 100
(k 5 8 0x22ca31669fc9c1ecab3f8e645c3c49cfe1cf3f45bbc398fe4254643d16fb)
(br 150
(k 6 12 0x2170124e45c45d1cda44bec39c891b5f677a5e8bcfc85927809de27f1728f277dacc2c49985d5da1d232308727e8e42e4eeb0bb588a3378910e689ac8398b15da4e9122692f9)
(k 7 13 0x10f1d651cfc3edae8b24e3ee2e3edaed3057c9dce1ec7ecc4eb879335643f8e7419563d9165990f579190f39c49ceb9d90fa1d6455e463ae1e4fc5d95f2773d26fa6524e9f85da1e87176e791887a4e919619f9ec4bd4787a4e9f8af39e4689084cfdce93acdf64fc4ee4eb321f237785dc245dcfdf22ac9f21e9f88b5593ea749c878ef43e8e93a1dd755))))
(br 151
(k 7 10 0x14e399f70f13f8ba164fdf6a30b37dabc7d8f18b8fb27d4ed322e5392d7c9de4b429ea68baa480acd0e11e3d94f3f0da59abd32bb07b28e7e579a695873c049f8e745bbd771d037bbd76878fb3e65a1e296aed33135194c22ba5f46c3d163c4d729da60f145a550110f3da9c51916e712a2fb5e7f6b)
(br 126
(k 7 12 0x1472721e21e8fa55136b89993d4c13e45c3e623ec9f146ab9f9f34710193a3ee724e4ccd310653a268b9892b49df2ff0af4b64e0df2712d809294ab9e7f0b08b42c8092a7b4b8732bc28a32a66aebb15387a2d0e1f6af22cab93580aedce2ecab0f54690e8b28a43ea225e7e459ed4f23)
(br 136
(k 6 10 0x3fd163c4fb48d5f211fe7391348c5dc5eaf2d22ed3077abd323fd4e1e22eddf2d34e2f2722e789f611a4fb4c98cb5ff3312108b80cb5fe247214b5de132f14b453b4e4eeb)
(k 7 11 0x3fc87a4e991ff330f145c5c75a1e23eeb43d0e11622e12ff4b87dd1d3b1f7233fe4e24ea3738a31cc879e28b8ba5449df245de21f48b9cc48e4e7b7d875ccd0f49c4f8c64592b75c25fea71463997675885a4c539ce7b9f93357a5a25296c2c75c8c48e1f174590f1771717621d564ecff3dc9e12ef))))))
(br 100
(br 81
(k 7 10 0x25c34d12b323d3f1f6a72369784aa24b38b897c6d177a91b10f2f27649c4fcfe5e7b7db5c93a364b92746c4bd170398853c0c5391b494f6fb9f840e13431f72f21278a4f2559b9c4f929484559f727a68d326681a2e6225c3da9c538539edf72f9fbfc4cd1b8b873cec9b5391b92a1207f2c86f2a93f49cae4a44ed274d0b2388d33d26693d549e951a68da129fc95f707)
(br 105
(k 6 10 0x8db9c495ae738e75993e53cbc117256b9074b90753c8422d4e4bc4c3c62e3ec45d3f1b13f2f6b9172131b495ce06f97a254e4b81bd36499fc8f22e9729e0e95)
(br 83
(k 7 10 0x9a9ec0959fcbcf70307b4a9070e73d84a9ee5e5b81a7443d9a41e1241d230f6a927c41cd244a553a7309d98a6a26a9d9789d4264e274274f72f0fb97c1e064bc2a9363be4a2a49b83b3424f010ca2eaa4f6959f9fc7a81c51a9b2ac1ccb24fce248cd27b4aa5c39d9a89a8648cff3d89f1f6789ee5e25f1722e1ee46ef25eff998ff39c1edce7dcbe061744d4f68725e4d52f3da561e8b)
(k 7 11 0x99a0610ee78dd24979c422df7250f13fa064ba543a92f3888b9293f2744fcff07212974aa6c6b9273f8263037fa1cd74587a92b0f043d0cf6256aeef0cda1bfd2eab04fc1cd720e6b91721ddf1b10f2739848cab9391b8bbbc92923778957dc1c7a92ad73f887206d725e81b9d1611796a1245d5d2eb3))))
(br 93
(br 115
(br 67
(k 6 10 0x15347c4d545abc8c516ae2664e8ba3f1116648cf651c9448d35879494963f432ae8fc6c9a88b9884f54c21e51a9a2e461bc6549d032027dcb56624b2d46df32f)
(k 7 11 0x2ac4ba3488a868da642bc2e9fc4fcd66f488929bd361ecc52026b4687f142328de8b0da234651bd16599ad332f15255822f3f1372d97a4a8d9bd7aa31251b497a468ba2d32cd08322ca314617d171b10a5987d4d9172f11651897a2d6725378369168505f969d442d0d2eb1))
(br 127
(k 6 10 0x45a34ab0d745e5a90a66fb24289b4c989579186bc4cb1698a32468712eb144e5afd045a1cd729ca19180f68b4394e8d87887404468dea77d845b5da72f)
(k 7 11 0x78b5c49d2f5794e2cc4b5f278cbc789edaf230b1287530a7a1a368d8795746dae14ef94050f12d46c8b6b88b87bc443dae57bee5e87043a2c44c8745a9e1e25b1f10f7e88f7daf487a2dae54d4324292bc4a392f2d77aac5392e14f2f468ef588f91aeb146c879f629de32f3794346d2d24e96a36fb28a5164aa1a3697bc48d8b12368697c3d0f17)))
(br 98
(br 87
(k 6 11 0x3bcff3ac859fe97129116a14384ba126322c45a1d1b2311a9788b3ad0e66c3c918871be5e1f29327e4af110e418f192bec97a3625ef19292746df6e7)
(k 7 9 0x3899a970a327d0e25a9f4bbfc4587f28e4e4b92549ca1c3d0eef12740df692916e7037a4af1838425114bcb428e4a28c8da1e2ef17789725f0373acc438e73c64a22d5625e90a4afb39c1c5253591b43bc53e13f4fa4afb22e978fb45d1b4fbc546d7))
(br 102
(k 7 11 0x24a9f12eff12ee721e7387b788854f9235541850af145a9c495e20e24a89f92bc443bee0e21c9748c45a2e16c6f48e4af177acc7d8ef509e226c496a68b73873c8c73d6c919cf1b0f14b51692c2c979fe4b92739e4648d2f54c8b8392f59bed0e43c42e4e7fbec43e3a85bc44b5354fd1250d2ee7498778757fa5c4dc3c92bc496a568d90792b9d3eaf)
(br 120
(k 6 10 0x12ad38ba7c8bbbc41d2f458b38bb9c4bd238392341d2f739270e24193b37c1df6af0714387f2bc8b3283ad0e551633f075d153f8b89348e1e4452397a2d0a06f9198445e0e7ca4645d23759c52aa7)
(br 105
(k 6 9 0x2cdf6af0a99fc5c859fe1bc4bcdefb57c1c4d49da5f5924d2a2669b2ac44a0e8b7f8850f7250af44a0e957db5c81a0e40dfa8b851bf42c52f28dfa8549e4ae7)
(br 115
(k 6 12 0xab152a70ab2cdf653c0c559514fc83c0d4e7f0b3978a97e821c7b539568525ea987a3614f312530706f21e5eb381a2c53e0629e7e49df2839030df2759a8c8d95211259bee4eaf)
(k 7 11 0x3fd16a70a74a88b43abc29dd645a5aab0851628b0fe1eceb42897bfd168d53845a25073ad5e4947f043d0d4e92a147f90e3fc8781a2d570f04ac1d1e4f9073ac908eb43aa41ee7ea3071468ca8b9214cd3f7f87b41d2f87a2d4e13f0325a8d9cc42a6a4be4a4bd4e2252a8b6b8a91fe97a9c44b5c3788354c1c495f2565214bd1259c9d5efb)))))))))
(br 126
(br 94
(br 125
(br 131
(k 5 8 0x12925e919666ba2cd3252979295152538abc24d22a393ea3)
(k 7 10 0x246858bb97a246694697acc28caf3b90e1473f538a929cb32bc404f659a8e4ebf0c32c66a08b3890aa79785faac4297e43a7c379694c50f2f4488725e152879aafc22e5ea73dc3c4fe5e2369511ebf08b34d3e43cbd1249c87a4f2f4fcf6d70858197646d270bf29d1651cfcf64bd272630346c97a6aaf23657a5ebb44881cfc406065dcbc47a5e2554727598bf29d2746c97aecac95980abe46e7))
(br 83
(br 120
(k 5 8 0x11104ac5427586739ee1f3509a8b27b879034ad3e235772f256164712627b8797723)
(k 7 12 0x12f24eff10741a021fe97a35772310a1c4f223c71468b130c61ca498bfc3c88b46cbc4c55997c8cbe2148b838ab27c98bfd2311a3ccbd1230c589514fc9d61cd4565353ccbc564acd54ca12b4d5551a564f22eea3233dc3c95a2a9fa0e4bc41cad298184ae2b351532907b1beaa1843d9dcca3c94946cbe1e202af10a3dc3c57aee46e7))
(br 97
(k 7 10 0x5db5c0f69563c8c35d3626b2b25e8d2ad1e1ec6baac8aa352b0f11e87885a4697abe0e2c49b63bc45991b0e30f176b121e91a36cd05f428bb38cbd362570f0f958c6d1e2cc8d92738abd2ae70f924eb348848aacb12a4f62a30f4fc87a2c4ac6d0abf)
(br 146
(k 7 9 0x49cd71234bd5e4f88aa46af35d570f20e25e9f25ea36392f21489a5e87885aaa55aed310fa984fa24f9a38879ed2b9792751e1608b2ae1e8712ac791afc47871214879168f558589c466a246697e854f85d90a870e2b1335362cc66a4eaf15e6988545d5443d565653e599e52a51c93a8f0b41d46e7)
(k 7 10 0x31c6392f6b92383b4c9198ef124635dff0f2368792f48d8e454a96bafc9690f42e5220303978b1334bf17e95958831367117f012029591b9c5d889558d310a3891234d2b0f4f880c3d2d28d5e13ed312d21626ab6b88d9169f08945aac91952558874f9ec7fa8d7f33)))))
(br 102
(br 115
(k 7 11 0x2841173f43e4a4ac9f2469fa2d0aa7045a8562c7122458979398e284a98d92b26c1fe7eab46e1ec3095858a99388b0911d516a927e362a58e10b9fc9c4fc6d46bf1123c4e22652a4ec8ac9d23419234548995892aad1b4ac284959aa927108dcbe929987844c953eaf1165891507544d5492bc53226b312531526a8a9c542bb)
(br 135
(k 7 10 0x15f594c45f88941d5f492632325eff1565895229caf2ad2a13f42d95432909b5794e2ec78abd121c56254861a9c2d9094baac388f27888923eaa4fabd2a0bb2acae4f986552865f8ab84a14439265593e25d8612ec33da554335)
(k 7 11 0x4fd1f2272f3fc63a4e30c999fc2c2ed2e22cff5388095695284285769957883404bb06f49d86a1638ab0ab4a91b54880a1d427b10e25c8b31e165da657f2312f42d124b90b4bd669187729c8db0c871862ce5e4fd478583da5647275f8b32bc57b0e0efb03a90727578c347d1109f98cbc9789593a630b5f94727e4fcec4f9772f13e95a630b0b1959772363857a0c619669115e8d93b92a7e0ef1)))
(br 95
(br 74
(br 88
(k 6 9 0x12b43c958974f83d92f514a61ea125e85a9a4b92f49d66214a884d1a6127b918d37cd542369f43d2f42e7e34d2746df2f1)
(k 7 12 0x42c28cc72585198e4b469ec4bb0c51aac7d8752926d1fd32af2ae48cff99861b5c85b9e7e30c8d1ee1e8b0c73d88d3c50b48d0e7382da1c9fa567f22c7b215871b0c39aa461ce6193f3513d4d5cf151572336909264a37c8c327d2e22ca35992739cff554698e78da7c46dce93cac4d65e91c0410ed39485392c4bb0c22ea6879ac3cf6a1))
(br 66
(k 7 11 0xab28c27cfa39c8727c3e8ca7b4c89f61c6c7f8ff998ffab843986d739e361873551c3dcbc98bfe1e30ca726ad7216e79f8e721e8791a2c1065d9dcc71068b209234c4fab112785845d1e5e4bc9f12ec39a9097f9274bc0ba7b97c3c3d91695bfc7d9565d9163dc8d4e21c93c2ca99f73510f238089fd253118643cd626a1)
(k 7 12 0xc72a450953131313ee5e91a9c8094e919f231c730f9739febb3291b2ecfb42d0110f133a9ea0de3da9e2a44c5d9166392ef55896342c85c0444df288a4649c22c973f85d5480a62a492f42c85c44a2c8c45bfcf6236e71cf0b3fd4675236858a729b0191887a2dff150a797a8e4c429e1e7b9187d264a721e8b7fbd5528d)))
(br 99
(br 88
(k 7 10 0x1252164be1e788f973966265090e22ce56c3509d478a1ef508dbe5ce22de225ed348c4bcf70f5387cb9c94c3c8990653c8d428508d959071ed0627e9f698972cc95c8dce0f654543352563dca61e4ad274bd2310f20e472521e91cd5e295)
(k 7 10 0x48c46dcea344c2cc9f23516525012ccbb4c89f53cbc91923898f139c36c3d2397b0c91a1e73880b9d6621e739134bd432712a89a5d869d09544c61cb44aabde227c46d294a91b89b0c22a876188d3dcbe1e2351308d4c8f64ac7b46d86952021ee1e5d8a18da1e4628c9f21c519015252a9909b9787b4ad1b4ab0dcea9))
(br 97
(br 88
(k 6 8 0x95918bb4b89593abc4b8972bdf6495e30712a41d5e1513da52954b8839294ba554f0f05b52e7108ba3a6a8f3a92b12f3f12295c9d1b24683c3d2a49d1b12a4ad170f0ee4baed0ae7)
(br 74
(k 7 10 0x50a56809014cabc4b89d46c97839352cc9725e91c1d5efb1232bc8fa46979f8598fe4f52e9d11eaf93891256a39aea98db9c328850f7270ca979a85353526a9d3da9c8aabc975093525e1947b25e6b5907b97d243dca5530f)
(k 6 9 0x53c3cd71132bd4e8d23639c8d916d729e5e89a1415f2346845c1c5db9caf15ea79790f89a846b9ce46c91c3c53c9d0e35c73acc39d66af1ce49df687a9e5e29c1533587b5e269d)))
(k 6 9 0x9f1567d89922dce8515e738af3fce725a45a1dae53a348783790aa797828e132725c51a9dfe02e89e7146cbc97a4e8da8dcea1071918978792721e69a468710a977f8a29c438a15ceb1))))))
(br 131
(br 94
(br 81
(k 7 13 0x1173fc8ba0c45d3348879115514f3174cd3e2b72f4ec99a771737899ced0b45d06f104ecdeaf48893bfcaf418af4fbec45c255e32f24e99bfd228eb4c2531513685c869e4762e4a52146df646d1592b9c7fa2e9284fd36e7539253145393e24acd40c7fc9cde4da55f6c9)
(br 66
(k 7 9 0x1e287a4ca91d645952c31e2739f669a6c1173f738998799fa2df6106f13ad8612a3c93345bc58e9f24673837bc41e5d645bec38a06e74f92339cff1d627cff45ac43ee4e27cff999d6cd4192f25e9f9fc21ce74ea6cfb1861e4468f329a3bac24e8e919ce97a2e1ea7)
(br 71
(k 6 8 0x11540c63b248d88b29e06e711692b4c73a5f0f18e6992f45845cbd4e25eaf25e8b6191b091a2992c78bbc44893a244a969897c0d1b43d161226bc9d1b43d5efb)
(br 56
(k 7 9 0x30cd731c39e3a4887f649aeb32064e8e743cf13f84ed2a3cbc58e06f62bc5169f09b739e21373f64887b1cfb21eeb3c83ad9a8321e954e873a7c0f258ccd3e8322b0f45a9c41a46698eb878cd455ce35c598d64192727335f642d3b4bc53841c85874743de2af)
(k 6 9 0xd330c1a68787d64a6d52c70fe458495ae9569acc3f9036b84abc58e9f21e3249d1929d92551495919e58e39c93a06c924697c3cfe27d16a7)))))
(br 98
(k 7 12 0x73a2c37a8c8492a970ef4b90373c7421cc3789f640dce30c8724c23d86953bd2e910fb819ce3ed2e9f09f8da063bc953ecfe2552e27efb51b2422d1a46c4bbae0a4944fd1b4f92f48d22c37888b3ae1e27c93494ad94756636c373899a4e872369f43c4f926d77d9091e2738eb87b0d1e24c829e26f1ae4fbed46af)
(br 102
(br 87
(k 5 8 0xf1212e712142533a3a0d1d0994d9597dc3c25482a85329f)
(k 7 11 0x155494f6c9246216a1788e73ecf12a222e430512e1ee1e2a47f9e5063ad22651f66387b3ad3e27d168553ac41d68b47848cfc41a2d2e638c943c9954864b1c2458e9b21efb06f9fa1e20c429bd3eeb53b0c4144fd2efb3a92341493a46445474ed2392bc410e3cc952f47bed2224b051114a8a392bc53e5252522e92a543a8714a8c792bbc4253f5191b47bed92b3))
(br 100
(k 6 13 0x48463c15529d1277d848d4e4ca4a7b1f6c35490334c819a64a49930d259fa129b20693851b9e7e25ce784cec0e22ea5e7e69c2c48e7a9293d77c6c49ce66989f22e6f51849e77093fbed6695)
(br 97
(br 78
(k 7 11 0x44448d1d58a7a97a64919ce2449f7dd148ea4697893ac52f47841ac5321e32f12eb1389d44387d8bb2121d4e25cc718e45a3cd758a1491a1e7392f25e55647277da5443e5e29c9706bb9e435924c485e21d6a7429be7e2449f43e6705)
(k 7 11 0x3c4639165564649ac4539334194987aa439d163ec8db9d5e39cfb3ac7dc3ce63ee4e1f675c3c639d63ae1e6b9bc834293341445b9c4867e87a4efb28e87bad2e12399a3693be48790f4252e46d2743d5efb10a488854f9f68281be7f2987bad421070512e57bec8db9c7d92975c3d5295))
(k 6 11 0x22c8329e4649ac453aa49187b878b124634c6f1af23589ec496769325e9da7c4fc2de2951459791d9193b4ce0a24c4ceab2343dde9d))))))
(br 136
(br 98
(k 7 11 0x46c559662cd3303051a5e5a578bb8b88189f4baac4faed32ff11b9188da068b24e2ce068da65ce177250bb51c5e5aef11b4f8bf28ca6a46ab1ce63a4eb31ce59a46af92825e8e97b5c91a5e2ce8eef091cb69ee745825d3ea313e2369f51ace2e24eab0bf93accbb2bd86f125a2ce365f8972edfe11b4caedce40c3da2c5daac4492ea36b95efb)
(br 94
(br 61
(k 6 10 0x8d8d37d9e28f8c329c2aca96194f0193afc2fe5e78b1c818a79389ec6d037db5c0ab9398f2d92878c0c324834ec9d4eef)
(k 7 13 0x40cfb13ed318e538ab5f91b7d863a9de277c8c55855c9d3346d7e2fcff698a726627e36d71a68dafdf6890d34f87fbeca29def15388b2ac41916a72ae3be369f5fbac3ee0629e4e2267f9de7daa497aec4bdf71b1566997e7f9df271f703448ef1177d9df1b3c5030ab538bf3c5872759a3c13eff998d3938a3c2c8ba7e5a2fc77a1c26b1b3c62e9f5989694eef3fc698a7468d34fc5dd6a3))
(br 102
(k 7 10 0x1f6bf20640d52e725a2fd278092747d17789f62fcaf132bb7fa5c202a963880932a95f93349d4e29c9557c8c22e9f13e995d84c8ab28d2a54c9c4f94e2668b549194a932ff5fbac5194e49475a3693c057e0caf1638c94055230c55a9cc7075c14f18ba7d3a247013ec29d1f45d92237174fbc52ab3)
(br 78
(k 6 8 0x14e5189f4cbfc12b2753932ef0992bc41532b313ea780873a64a777b1c3ec47bad4e49d5e325056389a87f2bc59a3e032746dcec3)
(k 7 12 0x39c22e7fa9cb239c2bd4eff11f1f44aec2c851c851b147334494d809d6bf0b2c7242133013c4af9381edff4d203239991f216266032720aff758e707b21602878d9053c43bd014c8f7231234cb9d8e0f72339c758e78dc1439cd78dbed8629cab0ff93a8c25d564847887b77c9c5189f4cc0d667924631e423fe663fc97ace068b0738f723548bf3ec778ef549e33d12377d345f9df4559c6d9295)))))
(br 141
(br 76
(br 95
(br 102
(k 5 8 0x44c852517c8b9ce45ce79888b91bec7390f98a2a22e46ef1765784593ea398bc421d425193eeb)
(k 7 11 0x14285226a4a02a92027391739d477c88740646bb28e5162e6b88b2eca29341360a32a169222c7c9de2624727085459463f9771777bd44590135c9f429355150135c1ed46c99383f95f3f3e4eb7889f11651b262a117471863dc3c21e8e4fe470108759b5c459151b4fe31ce73db25529522a27d0a22cc7599274554648c97a1c359472fa7c4fb9d76c5))
(k 7 11 0xbb1bc5dbc431576fb17628d66c912f51c47913175dc3c254876490f5dbbc438a7c3d470957d9e327618a13ec4d55144bc59aaf0a99191a1169d176fb162548bb7d8bb91a3586628952cd92d70ef4054227454a46ef64854bbe1e15211e8d5dbe60ac712a20a7ca55861233e4e645b0c98a467cb1d620a39d52ac314291a2a1d49f44b355e284890da8a8fa13ec94490522aef50b3410ec94fb1576e7))
(br 81
(br 115
(k 6 9 0x92af45f9925d9af3f0cd5784a99a64cfd7e3357689057976ef669255ec542153a2557e52437a7d1d1611372d92d1d7a2f576f9)
(k 7 11 0x34cfb0f9a3880bed0b10b51e7e9393afc85bbc4bd334957e3be3224a9326692a7c4d4f72f8283d64f1d405a64bc4abd592c70b17d8fb438d318abf18a4ab253ed71e2324d310e2a4bb7cc158e274c92c4c56b8bb1768d1766f176166bb37bc40e2c5255ea2cde2c918a2cd7afb1660ee955eb4d3e09327d133104aaf4de314bd27e954facc8090b29e9f78c544692a23a9327d8a1647d24a955ebe57f17))
(br 66
(br 95
(k 7 10 0x27e911233ad221edae95075a34de738f622d8648c77901459eca3bad0ea10f64950e176873e92f0f6e722a758bb91a1d161d6771ae8b61aa4928759ddde1eceb4a812a7939bae8e17645cfc62c54eb4084c5eab10eb4aa0277af47398e75a84de45cc739d269f)
(k 7 11 0x7944bec9796239c3cb5d2ad34faf47384393e7d54882a5424ce77ca3c27d16a158b1c3adf610f48de221c957db5c4152ae7548f912a3e51ee712a47b5d62c30e721e699177d866a25cebd1f6b13153e08d6bbecd339d5251c3d61e7da0b173bc87a0a4162e4064621ef561b1c778cd38b9d42bb))
(br 146
(k 7 9 0x5fa7c82861a457eaf0a95f94734df27784fbe5ce2bc57952bf22ea394796ac5f6bd15e59a762c62e2bd864141f566f1159414fac94f816512af73b34488f22fd523c56228e9342c82b0c7cb9d5e3ec45d3ef109f8b98f0518e939177db256695)
(br 97
(k 7 10 0xaf14282992c7176464c94158e6f1764bd35578b16bbec7a8d7788cd274a11eab1989d62c463c1495a6c3c244cd4f8c5335428988aaf4454eb50b36023ac939f275a2a5d24f4d4aafc4584e922f9589153e55ee7)
(k 7 11 0x649ed8e6bcbd0b0a92557e1e2bf2edae1eb3b1923d65b2f19a5895305639f449cc79d8b173c246b8a3a025352abf03da557e5d8524e67b5eb5e5e2fc7cabdcefb0b1192738f982aa58e3e420a8ab3542415530109f8a8b12a49f7ca557e2246d2343e9154151aa92c41b5923c480c14448dafbb08e29f5d8cd2ec5d85e92a6f4fbc4fb2022450127d2abf06d1f5765492f42c9f4ab256717))))))
(br 146
(br 81
(k 7 12 0xd30f635d56bf1e27394d4fcb37db247d98e3ac5d99257bec57bc64e3ec9889f5989f75bc62e42d2d1d6f1778af4c47d9933f455cecd031cbf93c2e5a25abf18e17f2d8ba4ed37c92742d2d77859c9d1525a9f93f8abbc9692d93be5ce0b357c9c2ccbf96896a7e9f75c5c17664a6caf9f8b393b9df6bd0ab77992828eb18e6bc4c2ed0e2ed3f177886497657c9c7c93f4fc5c2ac930f2997cb5df6c5)
(br 76
(br 102
(k 7 10 0x10f90cfc5f92339c98c3cf229cbb64bbc5f9760f644a9e1e43d5efb18e43d765784f8715d88b0fabb64d84226ab219f85d95e63d864631cab063a9c9f2aaee62f11765581be7e3cc3d4e0eeab14787a7c7793578a0a3ca9d7eeb)
(br 98
(k 6 9 0x43cfb21f051273f87db5ce743d163bc82c3dd617ed720ae75daac3bce7458bf75893b9d056381e5dee71ce24f2f5fbec9fc1576b3)
(k 7 11 0x43d0521e57bec57b9c4fd523f90f21e93d453f10624e4343d1dd643cf107b8790e43e2e3e5aea9458a3a47010eba3a5e10eeb91c3c2a646d757afc77891bbe1e7390f4fce7828919ec3d9662576191ac5e2c70e626aa49499f8c393a9cfe1cc3d9e4849273c4f2b302a9ee7ea9638c32ac9facd16c9)))
(br 94
(k 7 9 0x1cf274b45f99a0ee8b2be5f0f127739a624e5dd248fd665af91ce25e4faec57b9c89aae5a26cbb25a8aaae1eef1a65792f45d7629cb34b4bb34c979f25652f59abe4e2a479214669ec6689f8b92d97a261efb)
(br 102
(k 6 10 0x828bb2bd174161f011767387b2ec93acd92ef0559c4c99fa621162c5771759bc457a7e29c64accbb166af938af4d51787bec2ae4e20a9aaac53b0e1e20aa727e2eeb)
(k 7 10 0x1ec859f6758eb15f2720aa3c3d56bf15e8793f2cc93be57e166f163ac44be1e93893aac5f94e63aa67e157018a9171e2c71ced30f2849a72759b24648f15f9051e208b8bbc52abf39d6649ceb1166497e82c3c939de4161ebb11675a55561d72d0c339e6aa3a7697bc487c155ec5)))))
(br 76
(br 87
(k 7 9 0x10129cc70a791b0c518a9459215da2abf059c9df63edce39d8e9d11578a0243d0139c87a4efb619212432b43c93a2b01116d75fa542fc9f43c5faedfe24e90916484dabb43df628a1f7699a92390a25e2cd)
(br 93
(k 7 11 0x13e43d1c449f26f242ff18e2a54f232628a84f9df313c8bf2668aa85161f5170e2899dec71353fe1e919f6a707f1bd421bc5f4d94ee7113788a77d9debf9fb3491a1e0f22a9fc819de8b17e40d273790eb3738b321e90a2c5f87f2cdce6bcfdf6c5)
(br 95
(k 7 10 0xfb10b3eca79fac60a7b59ec9fbee1e7f0f24398a40421e4bb5cfc4a9e4f6c71ceb5a164c4f9217153c889ced0b06f1ae649ee4efb9fa8c4558e3ed1504b324d74abc67e3c4439aefb999153c43c52ab111a4aaa61e8b)
(k 7 11 0x48cc5103738e735c8aa8c3d4e73ed47270c573c0d92b30f173a661929d3c4e70a73fbee4e13e2754e29cff2b26c4fcb6fb1628b87b0c7884a9ec668c339c8785516d927b4acfc194f69d5488b05867e95789ec4ebe5624148aa4e77b2480903648819e491629274eb9d66c7))))
(br 125
(k 6 11 0x9fafc215ce378bd7f89fafe8e9113f5fa7c6684e8b39695f275ec0449d3f62b5c2cd7a21d8a39c9f3e473ace5a39cff35e7ebb11a4e829e7ebf2ed1205e98a4ac9e7ebf3d921095378f269c9d66c9)
(br 139
(k 7 11 0x1f32d06f7cbc473c5435e5a27e0a788de2f5ce203153c5935b080a36b24f8bd20a7a9f28aafd0224478c7482c04de2fd013c4e722a255666f64cec5f8bf34d3e8088aafd0117ef164c2c314c95f8f12cc5e98af937844cb45ec55cebb)
(k 7 11 0x1ff211cf030e75dc9c31de235d7e176bd739a71524278873d5e2a39e0604ab25ce5fdac1e26f639a627d7e2fcc764c2eba8b1ae5f91581919176f12fdde414c934cbf7fccc5d85e9ae5dbc45e913416025dafc5f9ea78a06c93d85e8b3455922f44dcfd7703738bb41417abb37b246485ecfd76e707b22d925dafdfea7)))))))))))))
(br 94
(br 146
(br 125
(br 140
(br 147
(k 7 9 0xb32bec14fcae88f9ea424855ef30bf2bd6695a429fcec3b879e056632642304a52b6b3ae8a723c34d4a539ec3da8e7f2f039a3d662cc4087320cde49b054e3cc7b8e68f5288f21c58d2a6f04aa9ce737b0473a954717)
(br 123
(k 7 11 0x28e8f1aec12b690a5a28e4fc5d2ba28a3a5e8f2022ce8ea3256a3b06ba7328ea485c8e29adb67e5364225e91d25432462b69f2aca587d1c4f9562d94626a71b689aa7cc3b1cfeba22f4727d2ba2a14838a72fd0a1671727e5995f2f0935986d55d1d1ecd)
(k 7 12 0x4bc1669f5dc5c97a0f210c16b89194a8b28caf15ec173890a7ccd83ccc5f8bf27ca2d7dce83c6c14e4f89f6bcbc41d1739cb7b5d1651c850a25e2cd6290946e709b6091ed75d851afc26d76276c951b9c83abd9b3f13f4b42beef5d978449cc226ba58d5d9fa157e3cc53b0422e5f0790820e67b1a9c83abd9b0f)))
(br 128
(k 7 10 0x35d2d3dc2be4f0b27e7cc6c4fcce69847acc919675108f28e833f7b81528fa0a7ebf0d72556a215929f8dc5c2bd12529d615ec354c52c5d0e1764db5c45a7ea72be5e1d69f99c9fabd9a4fcaf0734595e22436a3d533529a28f17989477592f45e7e855f875cd42a6833f27e52c5def0f)
(br 136
(br 123
(k 5 7 0x10f13e7918643cd797842a24b5cb4429e53f211aa29d861d659944215d6599e53f17)
(k 7 12 0x97b5c2cd3e2fc59a7da71720e2b68947d2f5d91f41da72115e8f89d84a90ac910a79a2a5a9f8b9174860eeb1ae47d074bd5e08764cbc75d1cd75f91f14ad70f290c1d3f330a727d0aae85da6c52a1517439514aca8d4d3510e29c989d69f64898aee9f29caf3cd765e2ac60a6c2eea697abc618854d6a63050797a9ca692f50dd683a7e424cc22cafbba24aecc42168eeb5f8bf0f2a72bd9b0f))
(br 126
(k 7 11 0x1e72728ebf246f71e6d7089296822968e26ca327ca59a8a595857b344f946bf9fb9c25ed769a4f0b24e5f9ee3cd4ea984392a66d24a9953add054a4bccd10abf186669475f96297cd6624ad53608b13dc9aafc791ee851417baa4a0b367f0f0af0cf2f166518af28e4f41378d31ce9dabca3335063dca32885999cd325e8b2bcca43c3290f66abcd3a983ca8d2f1532924e54d067f07)
(k 7 11 0x15f271635f9462fcd76988f1129f5d8a334c538de2253ebb908a325e569474fd469f758a0a9209e791beb62c43c87337d668e9f13e54afe362eca335c146799e4dea725e5767a1ae7328cbbaca3c35d1e56837a44ad51afe4f171ae518a9579a60ad97a9c979529f28cd31e654abe6658c2a51e4fd1e362bd630519066f24d5ef335e4f07)))))
(br 126
(br 95
(k 7 12 0x14148c2ad014ae471515a2ae3e22c939eeab127aaa5aa0cad1e25e8b2a426b3f45aadaf130a9989538a8c395854b0c958a72ecbcf608f9fd1c45a7f355585494e7b12a4c55951d77228e243aae470f27e1cca1a4df21671d3e56e27d154fc4abe4b36191f22a475477ca3d3107b5693ed7738c322c874c4b391c6c549460852a693311520e24a95d4693be68e51c29cdc989418ac3ca0987274990f31e470b)
(br 115
(br 123
(k 5 7 0x93d048f8af294c10def947c6c4fd3627cab27e9b8f8a53051f0f)
(br 102
(k 5 7 0x14e791761bcbb4f95550c8f578578f30f53a2447c8f247433c88f24743a08af22a8399eaa95)
(br 151
(k 6 10 0x4fc27e9b29d122a7594a85552b3fa08f34acf31508b998712ce7f070608f2a73d88f2a6d7458a529d7610252d25351633f0a5acd4d370f)
(k 7 10 0xb347c26da7070a1d069250e6a14ad723ea70f1764f95a6bc6c49ca9c7e2a0614db4e0e252a0d2491cd45295645d4e1e23e9b2b447abc9f26ad78da544fd311477ca3e363054f8591b4cc9cd2499d4d3f83a8c1773111651ce65a214f25c88b24451976752155a27e608e693d052ab1))))
(br 105
(k 7 11 0x23e478b12632f4fc3c5c95a27f138fadc4d89b28ca55c827e1623e1f2f14b134488792385d5427e1e4be168f47d2ac71539188b1ec37a6e5e28c8f2be161467b1471b5bc1c54e1e8da0e27c85ab427cc2952e65e16ea521e9faae26d725e44c39cad2f4ed1e2469b2ae3e25e9da6c9f10a3d941529f2ab6b966f7)
(k 7 12 0x12357b3460ac45893e2c58f31292a998e107a9a6d0b4fc7c95a8e79883b0ea685a3c89a16d7050cd749a958e2e49512a5cb0d3e095a0964d71168f5793f0d7aea2c97a472b539e44550b578bb19aaf8f9136b941283137b8a7226669622c4cd4fcc4448674a93f54d354f9497bc7ca994754cce335133b90e938651e54e15b3bd1dee8f07913f9aa2e267bb5e1eab))))
(br 128
(br 95
(br 71
(k 6 8 0xa0cfc9fc9c2d64f0b093c6656153414662ef7115459562a72f45eb64bd1730e56216170f13b9f8669522246d8ad049fa630f8b824e6fa09cdf31b)
(k 7 12 0x48c58e6e9dc547b9cf3312651c9c75a4e87927858a942c75c9cd75511643d17398a39386d15a8722d5213b3acce45a9c335169f15a5baa5122a427ce2b513e5190f39d16c921622c9f87d550b310ab2369f42869c5d1b5bb5c28c8aadc4fe3271488b735512236969cc4992327568f7147150c0cdcd7303173793b9fc6c3da3646d0b57c9d2ab3))
(br 123
(br 90
(k 7 11 0x544950f90e33f4d92341ceb3e53f539f41eceb429231d6919c51621f354fd3648cf93ad2b4321e73a7e83855c650f41ce22c70f54a3c26c47aac69a6e9f9fb5c4aaba27e5793ef323d9a3cc408f63fa5497a2e6995650d5b73a3e4eb3)
(k 7 10 0xa0c750f27e4fe4e6694d1af3f42c6428c54946b710a5748528a7cfa6b891a2e7f27d6621e95d1d3b47b4c2be467c95b2bb233e48ccfcfa4fd5d43c4f94717a188785b95a2ea53e51e2831715e398af93c6566e7))
(br 102
(k 7 11 0x10715eef0a73395f0f0af29c8f87aac41d174f93f27f0f24e8797645c5d4e23c4a88f2cd0238cfd5e27c75a7ea70933e89523ce223d02b32465290b40abddeb527e8d89fc1c2163687c5d3e49c9fc1c26ccf0f53823c738dacc4fa2e79aedde045a24f61168942a9422f1b42a7c83a9c236594fd2aa31178a8549ecbb938a0c5e360734fc5c4d8f72f87a3d8ec9)
(br 81
(k 7 13 0x45cef10646d3f4a88dbbc59c5c93a369fc1cfa23cb73bcaf20e8b8b0cfe5e718c8b725e85bbe5a3cd0b29c9f136b709f4bd0b4aabe6eb50af3be4eab11b42d8e454506eb3f8391516647c6e2ec90c7938f954d0b8393f1669f8bb4c8589dc1e661a67793b9fc1cada77178a89f95e952768f5645dcbe4ee7)
(br 151
(br 90
(k 6 9 0x16c61c3cafa5a87aec4f53343d4e8b1ae4f92d0d75d95f3f15257c9d1e20f330c983cfd366b2662ce4e2a67b26c8b879d61c49fa055e95)
(k 7 11 0x8b0e6af2ec398a726d0a21d770f0a55d8f94fd5f270a726e7e54d164ad5f150c72bc8b2ed4a4dcb418e175770f42826d8e459773309f429770fba85393e4dd4cb1a2e21e8fa9a2c29c3fa54f63593626ca75d93145cfe2a2a48b152c711ebb1525d8d745cfe5ac9))
(br 158
(k 7 10 0x8f2bc49d1e2dd2759bbc5a847c6d9269c5c6488f2cd6a23da70713f41d3627cb345852c9d1ee724e8d91b1173f798a5136812a56e45cb1c9d1b47b5c77a4e3ac8b2bcd383a362ecd346e2e870d3328d322caeabe321666bc55271ae73a2d9246c46e2f150af99859abe4e3bcd78da7ef322a93953073d86a7153391630c1d6a95)
(k 7 11 0xd33260f3316a41d176489da56af4cdce41da7150c92ccab3390723da62ac9db9d5f2715e779ae20ef945da63bc8ba7d931b0b53e95339d072a67b6b85a95657a042ad925a9c51f0f15e49c6b8af47c3d564cd2722e9a91754e830f7391b41c27ea70f45da641c9a8bb11e85a9c3d1b17610a9f8dc5d9287)))))))
(br 124
(br 90
(br 74
(k 7 10 0xba9641132ca9c85abd8224e7b9651f2b1de49c93c2d075797e8311b39cd3428f734d1e0b337984a39a47b965469f2668d8e748dee39e2a15659bdc41cceaf308f73bc7ba7f3727e99a364fe2ae751855a9caf15e55bbd3715657b9e4ef3)
(k 7 13 0x1ce79a9c0b38ba167393a36698a72cdee8f0eb3dd4e5fa4c39e4234d6227ea72dcd38991d11e3f87f30bcdee9b1ce39e721bc93136b78e8b7418e71eea71de9fadde6a30b0afe367591769859c5dee11f1b3ac7bc1c5f9d669c2cee1671741c83c2d469f))
(br 105
(k 7 13 0x9f24c9b10b96a442266f47a1422ebf3ddaa554b30834acbb5288aacd3f1708752c4d6e1274897713479475560e891ce578e742d074551e49c939cf150de28d3f1727307598e710b07aa90b45c9c87a42c1c1e51f156ba54639ae28dce0f35d2a4a35b89f2728513b3cd745b9472d8b8d70a3aeafc90a5a9f858a526ca924e99a7e9ca160e2a4a32aac716651b9cb71415662e9f14a478855bb5e2a7d)
(br 115
(br 138
(k 7 10 0x1c516a726c3ca7c17e3cd64e29111e2bc8d95f2b13653a42bb5b89b44d2179a241e72f44d124b51b1068b304793ea942bd8227eaf7989fa2c1658279abeaa3048f15e2964ed72362ce4e19d5957bccf29510a27f41227554a9552369fbccfaa3)
(k 7 11 0xb307f9396621d76ad03990a4b0968b7ba9c8d95a428c72ec35916f746cde9f0854f8b5ce4f32e8accec96a4e5dd6cdea308b538f759847bcd8e4bc8da1d764b47951a9451837a5e8b25e77a8e6616e6395651b064e2143cd74559472711e62ce5ee2b4a528e9b0f2a0a8e371313e26d5e5186b28c5555e144659c8a327d0a8b998854e63707))
(k 7 12 0x3cc57a7e93b5c2555e938eb91bbc08f3c91238d650e226424ac7c5d93f7595d4e5ee1df571af3f1832724e9cbde83130eb779af0b24e14628d224fd05ee27ca349c56aa63627ca316293ab45b91ea9969413ac2de832146c5595b27898a0c8463cb4a38ad51d531b49e1611f57a44a31d647d22b716e91a5b2b18e2456e51d545495e5bb5e2abf))))
(br 123
(br 136
(k 6 9 0x27e86a709f4295baea2c53bac27eb61868b919664ed233d8b730c50e1e9f75afc9784dcbe424be6a8b93b26b5b25aeb4fb4c5466e879338c879cb4a3c3e424ecae95d8ec8ddeab)
(br 140
(k 7 11 0x53a3c45e72a080b75d47b9e8ea5045dcf3947b052308eaad1e628ab6bcfc4f9563cc5393f558ab3ba3d1250495a874d4fcf629af315db18bbd769a8f5283da9c9b2ac7393f4ad573960c3c2cc4dbbc4d9666bcfd215a9234bda707)
(k 6 10 0xab2dc60b9c29c9ba8c8c56e73411419fa922dc932474969c1ca8848ebb513c95d0d74d8558f7635751f4914eae89ba89f56a0eb1ed3e4d8d7499f43999a89236b5ac619a4bada3e830f)))
(br 121
(br 135
(k 7 12 0x3d9e42adde8bc541e54e2be164d85293e2633545d4e795dcbc22dce08f3c96c8aa2d5651d76176792928b5388b2a44bd16a763c4c538c72bcab49a32b11564d8af4489ca82af0f2bb0c7a0cfc5dc5e2a27caf88b344fd366388947c39d13435785d9dc379563cae4a18ab9bc453e2874d13645c1c97845974c92ac5d9e687154c54f21)
(k 7 10 0x3bcd7041b5d275a956af14a51b1c8a94756e362acb32be4ee7146459215792126f3f14648d1733095b194657c9d6a22e90898d7d419fa8c53946c7648aaa6c9da8ca0a428b15e45ccdcf0724e2ec2bdaf3314e2bd872755890b1cef0a363c2d9311))
(br 119
(k 7 11 0xaf146c719251d7e9ca5aeb19a48d3110aeb1ed7f0f19a5f94655e331b21e2fdd6578bf6389baacb1afc1f672e751c544d90b5195e2469b3ac759e61e2470f06727d671b16e59bac4992aaf12f0fb1d7588da7e16a35a84da9c87a367f16eeb060a15364a93914a852a6ea66b1d9208da3d9a42e2aaf2168da8dcf07)
(k 5 8 0x97aa69fa7c57cdc13e6f4dd6ec925e858af4fc48cbd6ed32425789529d862429fcbd3f0f))))))))
(br 128
(br 138
(br 74
(br 90
(k 7 10 0x73d052f26a8511b2be7223657a6e27da73951869cd50a6107322e918b34de5e679e869c1c5f91f1b3cd352e9354293f1af1b34c61a5eaf9ca044bd2311e4fc5e3645c4fd3645bfc97b9e0e4fd1b1ceaf79a6a0ae8f23669a7ca735c4ad3f97abc7fc1e7271)
(br 100
(k 6 9 0x13e851074f8f3639cea31e60f3639ce6951d041fc854f8a99fd6650547170f67989dc1cfe0ffa9a2f631079dcfd46a7053bcc7f9cea33493d1e68b9cf3514f2f4cce28b)
(k 7 10 0x57aac5597f4d1862ac7b0e72ad4e851a673a8e67551a634c6995ee72adfa2bcab7988bb4c7eb9d47411fe13599a82e7978bf8d8d327683838af2ac58d1627a7157b9de7190a73f8610d7539c51653511256fd0a722e866b9c461a3d5e25e7fc649787193a2ebf34c1bc9f9da5e4cca77fa2f371e65acaf1c65e7eb9d468d)))
(br 62
(br 105
(k 5 5 0x9b13646d3e8716e39cc74dc4c839077389d9fe2e45c75d4c4fcedfea3)
(br 115
(k 7 10 0x9f0b53ccb79fa6c16a5bcfd3623c47916a50bb45a9cbb2f18e30cc7095906d53ccbaa745c4c4588b25ebb6aa1c77aa61bcbb8b897acc97a6775338a7c5d394cca9cbd161754cea72f9693b22c819fe83a6c37ace7ea3)
(k 7 12 0x3347fa8c438d566c3c11e875d93621ccd4f843daa8b08b6ab354e3fd468d1074f9ae5b89f35cb70ac96c5d9162dcb75f43d1e5d9785da0e1fe799c516a735c1773f46cfeb78989b10759a3c9f0ce4593f22daaa76684bc8b4fd4f7311696a0c5393e5bcdd46b5)))
(br 158
(br 56
(k 6 12 0x1171aa23dce8b1192aa9c538ab28c6d47ad45597e9110e839ce1a65595e49d2f41c9daa6ff45c57aa6e751ad51e2acaf16a8ba8d7e2ec9fa8c98a2c7591ea1abd4e8d)
(br 92
(k 4 6 0x3d96e519aa811ae839e629c5fa2c43abdaa8d)
(k 7 10 0x519aa8d2446a848adcf36ba0c48acc39cd73d8ff39d46192815b88b30c45986816aa6c1b552146579a4a9468ab2228dafd2245c57b0d028f0b547857a3d4a16a931aa9b17e53a8c3254e618339756a8f4087f9aeab22e8d917889416aafd2217e2fd3f539ec2d90e2bd1ba68c329e228f2a62d4a797a2e15e9fa9e9a88a8c5195e4d895abd1e2ec51cfcb3a56af53b551a59)))
(br 38
(br 95
(k 6 9 0xb748916ab11b469165056ea90b71eda6355168da7c44c8bd6e6a9794d16b35959179d82de7e8bd06368f097a3491a086b9988b46e2ea3)
(k 7 12 0x11b11a8b1ce91abc5295e5988b478af2a68b30d3626c4793e4d95e874684393eb30de8f2669b64846a6c388ba8f5acbc5283cdae8b558e731cb74d8c31ae5ba3669ad439ea68b47c4c648b559857c1cef31d362acc90e2b547b341de6f1ce8b0e2b54d8d3116e72d566057ad64eab1fed30715a8b5aa72f45b9d1ea3))
(br 170
(k 7 13 0xc73d90a9b0e72bd6a8f136478bb2bd4e8710a5393f34d1f131662354e235fa798c32d51ecd1fabf11a1bcbf9992f4e469a156a1547795e4bce73fe7e8d0ff39e7e8553a8c3ccb7898fd0eab71a6854388b2149f88b2ad0afd2dd7e204699d44fc8b5f9a68551ae42159227e9b2bdce18e5d96e5594f3f1fad31fa42a2e260d322add110eafd4388d32448e1efd3cd9a117530ab91bf4698a775add7e89)
(br 26
(k 7 11 0x47ad4478895397447869a7ed70b59f9a68f558c953c4c07198a354e24498a5aa0a34b54785794e8d32512cd0a73188d505fa0ab3fcfcd3122af6a8969fc4fbac4fb4d6e2a4931fa4ee7e9f8d8b521e4be36c31418dc5d1ebf046d04de39c8dcdd418b88512f5f92d479c56a1d73727e57b9d4ea3)
(k 7 11 0x9b29c46b347ea36bf0a745ea629e9e23682a30a745c2148b5a91b3fac88bafca713e5facea628cab17e6b146668ab5fcc446d7ed7a79c44288d2157e1d48551ae4619598b8459ac46d7ed70bf45cc69e2fcf317645b568289)))))))
(br 154
(br 81
(k 7 10 0xaaafcd332445cb44cd2d97bec96aaaa0903988f713f73c0c5ac9d664bdd71d12f5f9030bfa0cfd27988c725e9cb9d4a2fdd713097bdd033ee7e1ee73cccfb5290359c6413379a72e7528fb1927d847dad3b73c0c9da823cd2f7dc9d6717)
(br 106
(k 7 11 0x98c4c98967170bf3dd164d8f74e8af4ac8c93a3a2fe46254458ab22cfb42afe1e2fcd30897394e8b27627550614a859a2c7ba1e730ab4ec9c59c0c8990f43aed13410bf2be462267e30cfb0fb429773f87859a751381c64899237b88b27d7e43d0316647c9d3a246a725e5facd02b5)
(br 121
(k 7 9 0x3ecb54645d89d9393349cc722e6389b73aee5e6b24e5d8a529d8f13022dcf17465239993f93a544794e22d664fcb348d6a0b645c4c96a831d10b190fe57a3b2355855a249b23d3f15f23045c5cc293acdcef7)
(br 126
(k 7 10 0x17e69bdc9792d7bbec5f844d05ef1d1164794e48c988657dcbd0e49c7dcbc558b3234a92d0ab52cad237b92b0c33f95242aac98a2c9f8852a662fb5fc3c6188f17643c47cfd16d71ae1534147bdd5611e23d3f6baada61562254e7f22c55a14478d745aa57f13)
(br 86
(k 7 11 0x111287230f739d17131cf1722e8991710f0fa19274fc57c3c3f9165995e5db9c3ae4e43d52bf97d04979439988990f0f0a997afc43e5e89b9ca1966f745897c45f72d045bdd5608b7bc5d6622c2aa1c9512345bdd4e0f64fbdc4cdee87a2c3ee4e1ecfb879d63ac3ecf62153f0f45cbd7ec9)
(k 7 11 0x1133dc75afc5f8f72fd571d14e6497f2f0eb4a8eb5f9373ed197ba7c3fcab1ee9f4582ae4ec943d4e40c97c3c43d2d4fa5ef77d90f61a3c6393e5f899bdc5fc3c5fcbd161132564e7bb247bafc1d6bf3dea697c3d4e35c5f95197c3c27e669d8a72ce5ef77d8fb1ef0f12a54afd867b))))))
(br 106
(br 142
(k 7 11 0x5dad473ccc41dcf0311e0deb34ec9c9189b5b9274cdcf2f0d35b90373c4c5587b2cd6a49da624f3f08f93acdcea30815a956cd047a26821ae4611f690fa2dd134173837ccc5193e7d2828f6989b1f438a828f5abdc9f92b48c47cfdee22491122cd262aaa1666214b38d88910a488a744d548f12644ace4ebf)
(br 158
(k 7 13 0x9cc8c5547f9cf3189a3234ca31a6262a77397e8b2ee2e29cab26c55936d31cc1f4fb53a2c53aec3bc8b35abe473322641e3216a9dace2f0326234df22447f2764612a4ec8c23d6a3e8af4a93ab38c8b711ebb046cfd76a710ea314e9d0814792a1bc814eace2e13ab534e0f270ef4d95e2fcef3d8d38388bb4c4088cb352abf0ef3e8af40ad5671b)
(k 6 10 0x17f3121e7bc8c6997f1b1de5f87fa6ecd14e579772f87a064bccd9cc644fe1e2dc06f2cc3d2aaf29e4648e2213e2572f53c3c29e5e51b9c5188b4488b28c87a369f246a742afe62fd)))
(br 126
(br 82
(k 6 8 0x23cd72661ae7bc4d0fa0aaca08999ef0f96b9c25ed739e6246c97c3e8235cbb2bca315293bde5afb)
(k 7 12 0x96a2c59b0c49e7efb0a78ea1421ccd878919aca3739136985195f274450f7d891a443da46a9116895f825ea74ce631325f110a3739a64cd3f42d7f1d16e638ab5f94f2342891b9c6b95efb25e2f90b4451283a468721e43d3f1ae8b558ab69c4c5790f4752353b345388b548fb42c45d4d129184690aab29ca99fafccb5510787857d564612346d362295))
(br 142
(br 90
(k 7 12 0x899ee519f447a0427c9fa067ba6c9f9167ba8e5e49c91bdde629c64a6c34d4727838bf28c6b96e9b8da140f68f2069b07b292e79f9d698a5aa397823e7b691de5f8bf6b96f3116647937498d91323c4da0626c98a8d0a29d9b3f05ba3e7b278384fe7a6b09b27c8f20bdc525669fa8c47b35e671)
(k 7 11 0x266f341c2fe4e81c4449d8628cd32fc81a4f11aa9d4699921cf3f4bd164fcf746489a5e7bb9d4e06b7397f3313f699ce46d7f3123646e5e2474f09f28e63179f84d9564f8eb46d7f5f1de5fc8e66c9ba883873a9e76146e797c0c25ebf53c9c5f9ce0a3738a75fcbd6e28ccd79cceaa85))
(br 150
(br 90
(k 6 9 0x59cbd2b3bcf910b3fc205672f8ca264bcf93be36a30a311ef711f2f2fe361ce7fce44dcbe26b70fa1647d9c8e23dd272273f3e51e1c445cfdae17693cbc93a8ccd08f93bdd66f3)
(k 7 11 0x22cbb31e2666bcc5b845aa57e639df110e6668f9578f75985fc6d135b88db35137991322c739067d3ed4625efb25e7b8b324ea39bd7f1b43c54917135687dc2d1313389adc28e26f3146459f711aa9d42ae228da1e0f36396e51aa473aecfa1ce97c4c97c3c3e94656c6e821ee2ecab2ebcca315644dceb70e75dab6663dc3de228f1769799af3097c9d5e21d76ad09fc65117f9ee27f1973a8df6a5))
(k 7 10 0x41c325661237b9ee224443ed7f1b45d4648cb37982bd07190fec983a542acfb7ba0e324fb5188db248ba4e8dbed1ea50e24be264e62e17e77cbd170718c9177da3e362332f3fc8d9171714e57c8e0e44c5991f1715e47c6de6b5)))))))
(br 140
(br 125
(br 106
(k 7 11 0xa35d90383a3c81903558b351896a7e9b28d76e721e46d0f39896a7e7397cb32257622e83cf6069f09f1773f4bdce1fe9ea5e45d46f319abb93893ac52f27ecd25e4eac64bcbb9f833a259b3587a9c25e9f99839a7c4fb9e3628c33cae4e4fc4299b3510a6289f36d361ebf)
(br 150
(k 6 9 0x4bd350a3976b318a5ca965ea3044ab72fb092735e9a4c48912773acce2f30cd878698715dd1dfe2edae13d4faeca38b8a511f457bc445d8ff25f27578af146bb295ce2c432abc3fd36b5295aec1)
(br 154
(k 7 12 0x4cc3dcfc3dce7ad897bdd2a2bc27d7f4709f59a5ef728ed739ce225ef739d462fc4abdce7172d742c6c8192f35e3635d2f9989f112c32632f17e6b9534bd4e7b8787b10e3dcbc87b0c2151210a8914758d66794aa7def1111f9083392f57b9e6617642b9cd78d82754e57cbe1ef3)
(k 6 11 0xe722e7bc443fd4e488b329ca3a3c1c4a91b41ce22943292b458889f1ee81c448d95ef30f715e5f9fe79c9e9a8889583a8d8b3d))))
(br 123
(br 154
(k 7 12 0x8b10ab530c2551d1672f1ec38a7d164bc2ad0a9f26643e5e7b538bf2b6ab17e7b61c444e48b3154a45d66a314e618a72b6854487b27ce752a4630d66f31864ac23c6781aac55a154e23d6a22e1ecab53a3c538855a88561a6cca1566f30c5590332a9d1215e6f15eb519279a1e4d88f2ce56a709b87b0d2ac1)
(k 7 11 0x11747891a9cc33dc4427c6761c1c1233da5429cf6a5888a727cc38383c5874d24644d1661a2f391868bc458b3d061c468a49d13628f32e513223330b3478b3315465bc5d4a26c7d3cc47c9ccd5acb4839820fa53b0507428b707b23cb353987110cd619a707a2826cfab74bcf30ce499033ec1d6a0899ecab9ca9ab729a59a46f31870708561c458b1d))
(br 127
(br 139
(k 6 8 0xc121ed553931315465b206519a66b0c13ce5a22279a7e6a28ca720e44a7daa8b09eadd0e53946224c54f844a7c60a9daabb)
(br 90
(k 7 11 0xa50a79cc545593623c38a6d761568f26c28c9f5d9f62ab7047aec97abc47a8c27ca75d9467d15e958abcc5b90f27e7d538bb2fc6996e9b21e938a322cbb9fa9cbe2ed13334bf22658a6cdad51460718aabc54e2ad34d89fc5517071132c43a992a3478d716f1328c878d34d5aeb14d90f40ca9a5e51c5493a1ed55388aa9c4592f4850f9aabd2ac1)
(k 7 11 0x27e6a851ae34cab47a9440d4a8aa8c579aef31ae2bd12295153e8af4ab0483851983030bb60c3c818f387d766a49c2fccd17e8b2ee9b0f6a90314657a6cab20687873dae7e8b1e69792349d3f4bcce235aa4bc66b55124ed2f49c669473f3eaee2aa7)))
(br 121
(k 7 10 0x909ce77c6c2d5ae7386bad65eaf22e8a92f2d8a327e6e45dcec71464ccef177179e9273be27110e74f84cddf15519156392745442e2b2157c1c50493d362a3044591555d8e6a454a55251715e23d864d8a75dcd65e12622ab99aa7c4d515448d54552aaf12a0b942cc66a56d270c997a6b438aa9e4239c5da3cc717645a9e26554b510a5ac745794d53b55630f)
(br 120
(k 7 9 0x1de9d0a58b91597c2c27caf2fd6a43d871b1138eadc26abf87a4645d664cd1729d4b110a727d8e5189f13f3f4585aa555e514951869187d4fad461b167a42d3b2449d96397a7c29ca6a2c9b97c3e2b07)
(br 119
(k 7 12 0x1471545c579155185722a9f8dad45196e608c19985b947416a8a32dc272a37396ec135428daa60cccfa0ab6086aaae4e8f27627f1d89946b75a88eadc4191328e3b1113d44d567385da56e78ab054f0322629ca39389d936a716e51ad6060b75ac0caf6a84795eb50518cf311f53619ca33da9d9a0af11b3ea8e82e71472f42e2b07)
(k 7 10 0x9f1468789528ea3295174793d16ed54f9f451a3627c9b28e0e45c4e9122cd2b416a9bc35c8994646e7a8f608b327e0e166519bc8f0e29f6aa2c4767e5b8a323a8b8390f23ca34d51d13b419ae9fcf582a7)))))))
(br 98
(br 138
(br 97
(k 5 6 0xbf88842a7e0ef11aaf90af78a1e44c57a55cef3)
(br 139
(k 6 9 0x1ce64a3c73bcc5d98e324c74796ea517641c4abcdce0d6c722c21ce2bb7885dbc4ff6487ca2d7e9f1764c5e62dcaf93d9bc1cff648f93fd7ea3)
(br 69
(k 5 8 0x3e50f1e2226f143de6c70c979b5c44daa13f4ce7a9544de6e710f1e66f788b32bdcf07)
(k 7 11 0x5b9aaf924e89a3e44e1ef30f16395e519d70717e26e1e39e061e6b32dcbf3f881a369f1e29b6385ba943cdce78a7d760bf85a0ef15182ed4a5197443d3e51b56827d0835b83788564add362dcbf21c6f2ed562fc33a365fa143cdce7897ec70d643aed3e1ce89354ff41c2ad0f0e2e74abcd5e12241adc1c4855bb2427d2d13f377faac55afd4733))))
(br 142
(br 123
(k 7 9 0x2bc618c3578f330d364fc3c2b4a327e3622cc388afc10737a756e12242add461ecb341d3ec90f98d84dc4de613f3345c9ea268b568b72bdaae7075a1e81dadaa2467c9d7139c92327e48cf945c4de622489a2c354852ce6e91b0e22ab)
(k 6 10 0x8ba8c8781bc9cc5d6ec9759cf071de83a5e518bb46c7398f0f89bcc41e465f9072371373be48991377a1e41c2cd3a4dcbc4d9162b51a3c9393553b3d13655c4dcf03))
(br 136
(br 125
(k 7 10 0x14abb10a2a73d1673578bdc4b53587a0645d764f49eb2499a6e8faadee9f2062069f4589f428ab29576d713e3dd6646c4fbdd0a1ee7b2aa891eeb34587bacd46bf0e65d87bacd07788f12ee5a30cbb3c66aaf)
(k 7 12 0x325ee5da062eca32fc81a0e9f78cf4879ee3cc7f9ee78a6cfe5184fa56ff3bd772d089cb5ee25ef741de28b0b76489f5f92d4f48b558c943c989134f5315dcb5fe21e9f798c70919eadcbf14a83a7de3330f75f84fafc4fb244fbc66a23616f237b976c99e8bb226f7051aed1af33c65b1721e21e96a46ab10f5593ebf7b8bf27af71ee57c1de2c3))
(k 7 13 0x5bc0c245661fc8b569460fb38a44ad578c92b49f90c1c1314fc5d1b8188f3ce1f3525e4bd5a79852a47390b72ae7e91bce263cc22d7e3ed5ead18e779f62945facceb8ba8e172d15e55889d54f746c56c9d7e7d8d739cb71e27dc7c2bc2dd5a1bd3f2148de22428b2bd03738579034f9af217dc1c5b956618c34e8d72fd163c4bf519233c577130f749d7e27cf3116ad2edce28cbb7dc5e7af9))))
(br 92
(br 126
(br 125
(k 7 11 0x39d7e6bc6c2acf613ea5a4c3ca49278592f355352961f2d0bf2be562950756845a95ae2545f94ed52944a94b4987ca4838a373817c8b5884396c7322e5f0f5384fcbdae28c27dce6bc6c6a8934289322e6b0f5fcc421d5e539311a657c7c44a630f5f89511221662bf2632f6b9ef11)
(br 97
(k 7 10 0x4752b63c8c42d0710b1363bc41ae8b9f885895959fe4e2a49f8d9eebf20ee723e4a539838954d69231c4457f2b23f3f0c729e57232a69f89595c56aa17e7b0d74ecd40675fcfd1a3cc5454b546b8a726e5e26ad731e265556224c8b5fa16630f)
(br 83
(k 7 11 0xf71ee4548ad553146c8c4ae228a87b146639173189afc40e3ae7042afeaa468a522a44c889e4f7552c8ff39c3dcbdae2fc21cbf448b14bd0b550d58990e2257e6510a6a8bf13f3d9172f8aa3449885459433ccd7558a545497d542ccd4f67998c3c2fd0a48c8acac5f89fa5f13aa9ecb228c87a2b2f2fc1ec8b97a3b139892748d66f1)
(k 7 10 0x4aaac3c55569833bc56e9b1565fa7c2dde23fda62631b41dce4557ea30d7558bf21e7baad0a1a6b74e93f48d071a69192b5faab155791517f1341c42cc5466f13e25f0f6389f10ead5f87fafc294d32fe5ec73dcd63dd660953dc9ac4d570f14a5991355b4c549114292d2bb354fe26214a99887fa5f558aafdae8b))))
(br 138
(k 7 12 0x87c1c28d175f9073561eef14654d035b8a315645d465783ea8d6ed39c855546bf4f88b16ed36b853b561eff0c38889bbbd1751845aacc34bd37878af07d3ca8d0f83bc429caf2ae4629c51adc9f86b28c9545b1c468f24aabde247d1318e29d163ccc61ef3)
(br 142
(k 7 12 0x778e78384ec0d6e0f2a714e55a2c7b8f224d62af21e4e5ce78a75e624c9b2bc7ba2d5a651464c5e23c451b9e06525ee39cf109d0f69f6395f0f79873d160e751365185bcc5075390f146e72ac8dafdde29cab39c6390756d132c47953c3de641c7924683a35ee2868fa267b48c6397e29d131e4bf878a722e53ade073178a1487822d4e57c3de6146e78192326e8fa928941deed5)
(br 136
(k 7 12 0x3dc45d475fbec3fd16618ff146bf2bcd77dd544f8d33c4fa15af7146ff458f735c399ee51a7df6a513e25e2fd0f4fbfcf33c5162fc97c3c43cf697bc54e2fc6b9ec519551d6799090f3ad7e9f0c62cd31438d73d8eb146794fcbdf6131879d6fb1662fdd6f161cd44c57e0ad9ebde461fe8b45da64c61e26275bfeaa27c2fe627ba2cc3968f71ee1e66a28cf796a7c7ba9c42a461cc8598afdf6d5)
(k 5 5 0x3ad470317e5553179c3c568a58984fa948bab6172d)))))
(br 86
(br 126
(br 125
(k 6 10 0x9393f49e5b0b252085acb9c37bdcbf9ac6c5f92d7bc448783dc3e6a43cbf1a687a072f88d5440e5e14f3f39d4641c5db9ca75893529d7f31)
(br 83
(k 7 10 0x2822fe6b130bf3c62641c9529449d833587d2448e2225e4d5235f9632b879234760e22ca913f3dafe27552222c6462acf1898854d4499169388546c4c42ac61e117131234bd0a4ac42aac8b9ac3d7f31)
(br 69
(k 7 11 0x10f6ba542cdceb11fe0b39fc2d1b738732a4856bafc87bdc037acde329476930710b478d325aab2824be7e7cafdaf130d348d0f44c55a1dfe838bb46c870ea42ac48da8dce23669a1f2f13f43d57136b8ff21e87236e710b43d13ae88797d1354b5d7f31)
(k 7 11 0x17e17ed79b8d710e51b9cbf98c6c4790e4aeaa6b8559768798c3c87a468dc1c1fcbb34d6e49d7e34c7f10ebb6bc4c5589126c835b93f41c51cc53e1135bcfd2311146d3e51cc57e5246b25a25f2d4d6931f2265048d4b692d721e2c487254bf8f93f3e6262be0f5509f58a265f88db9cbf51cc4df33))))
(br 142
(br 170
(k 7 11 0x40c9389128e07071e62ecbf8792149e0e4851328e062ec85a0e77c9c3c57e5dc3c779ae44c304dea373c0e9e7d0f1879033cdae21e44e072f226f3738851cf0383a2c3ce1e39cd710a48ade073310332845a4f076a88b24e43c57947272ede681a34aa44c979132c5e70f226979134bde273c0c44c75ac61e73c1d0aa7)
(k 7 14 0x1f211e6bc4dee34ce783a2c4e5ee26af387873d148583a9c5f8d3838f79a8d339dab171ce7890710f559a67397e650e77c88db9c539630f798e781a34146e781b2444ca3739135b90f5f88997f0f22651a5f0353bc50a43c5391373c0e6a29c87976f36acc422ca77b8b71d6a722ed3166e78188bb4ce7839039a9032076924e34ce781d05ab3d))
(br 136
(br 106
(k 6 8 0x14f0f045c8deeab087a2c897f81ee7b237bafc7b841e7aff13d4fbde662dc7b93d3ddd69f8bb4c7b8f74788b8eb7bb4d3e1ff3343cf75390f3dc999ee61112599cd7efb)
(br 154
(k 7 11 0x2fcd34fc5c2ac9ea26d312d4fafdfe325137ba2c3dd2f878eb3dd7e3cc57cf6f764a9c3ae427b8d73dcf622e8fbad330af4ac3c8fa6f210e236cf4969923267af74f8eb17e5398c9b8735f8459c46b1b47364a7c2a5d63291b166f764a1c5f9ee215ae43cf7539ee5efb)
(k 6 8 0x4cc758b33a8b279c5c7fa6e1c5ee2fc59a7e2efb1e245a661ef614bc79a7e2e15e837da942edfe28de610689bfd1621e20c891d48757cddf755)))
(k 6 10 0x2fca508f1f54b131167da2f0b1272a4bb5395e3dd0b1ef035581ce42f746c45e7b275f8bf2373124e81cf5f61f70b0bb7390624ebf6ac5e5af9))))
(br 74
(br 158
(br 138
(k 7 10 0x45c14e57cac5994e57b5dcec11de6b8959aec173c0c4444dd6b390719c91788b2546ff1fe28ceb6492f15e75a764ce229f7889c9926bbfda6276c1117b0a7cc935dcf070de49d562bc559332d55ed726657a9e4624ea723645b5d9229d07788af4fc57ccc4cd3f5187145822e825d1c55e29ca3116af60be5cef3)
(k 7 11 0x51c0c1c643071565fa722fcd33ee4e13ed381be43cc6a91af79197e15dafbdc7587b4dc3dc8deecd648eb13311aeb1aef7ae984998bf35e3627cff2fdd67b9cc3acaf95883abde63ad1b12f478f6f764b344794e1d6839e53e6bc0df62bc778919ec7da7deeb31deeb41de311))
(k 7 12 0x41d353e447da644de28791f4ac9793efb1f67b0c24588b7da94c11271a65fa2459986826184f9ec57a94b37dc6c52983139a8fb1a62fde2282af7394739cd77dc6c959af0b1225387da9e0e6089352c3e52fd))
(br 68
(br 126
(br 83
(k 7 13 0x1231239ac3c1034d6d69589f459e61e40cbb0de3291a22cf30f738439ab0f7dcbc4741e48d81c55ce2466725e91a567d9e61ecd1aa3fd5635479d0422daaab126791aa8d87c4c99a4e6391512f32cd4d508b7fa161ebf)
(k 7 11 0x55c3c46da61769b7389f87cbc2369f879cecd2fc529564ec4c5d8e7226d7558d3176275a7135b8cd4f846da69f5fccc22ad727da62daa52a5ce66887b1c698a0cfcff43d56d789842a2ad710b339ce6baa48aa1e8da169f5fa2c5491f43d7639c5db5c5d9a69f9799a43c8d8852a4ab87d257efb))
(br 138
(k 7 10 0x34c8396e29d1b13e4d89b22d4f0705dd4d4ec173c0c46cc142c8dc1dce5f9074461eef0ab25ea76488b42d13738bb31c3ca7cab2428988b2ecf2a787bcc798a739cd38388b1ce87a9e5e0fe5d95345a9e263acd322d7eff)
(k 7 12 0x2dcf308dbec4fb4e5e8997ed51a63ed7e43cd32362eaa787bec69c4c7dafe6a44c22d3e54afe5b110ea22260c0e6a19a3bcf29f222839e6a70793353e2ed331e70f40d4ee708b4d881cbccd4fb24798f389aacbf4282bb0f539565dc4c29dcecd2fdab1d)))
(br 138
(br 83
(k 6 10 0x27dd70713eff1d6bf12f116d57f81c5215d9e5e70f0bb1170725641976c113e4bd76b78188b27c97c3c2eb3f97aedfe2823c91b0f79b9c25f0f83838c3de6f1)
(k 7 10 0x51c0cff3cc43ce7799ff5b0b7549073fce751c4c639463c47f96eb55dbbc3cc9f28dce21649ad5deb323e2ddfe43c34d0effad873c0c0cea35a881a1c9f69bfe6e3fc69b9cc7027c0cbb5aade263c43392f839073fd2f5bad4978a7ce65a334354cea39f9418db9dde9b0445470b778458b775a7dfebf))
(br 142
(k 7 11 0xc72fc16a97cdc5a91b2d65eef359071a6e70bb2064f5aade2616aef58a6c11e73a070720e81add6a4dc830ef3ccbcb11debf429aa9f222838eb3c4194f11767942bce1e126889e22ddce850f64999243ce76084db9d6eb581a9c739e21f2d328e41d033cb9c42d034f90337926f1429aa1cf3945c77c2c2167e216364fcd339e73070b716e2ecdf4773c0d6aa3)
(k 6 9 0x11b7d8fb13e51afcd32168dad5f2d505ba1cb122ea39c8a3085a26a57391363bcde23ccff3bc7990b27dfe77a96232d)))))))))))
(br 102
(br 99
(br 128
(br 82
(k 6 10 0x14e1ed6647c145da5c25e854d8a325ef34489b1114962e8f5488884fe0e95929ec37a5ea307b16c6f97a3d66c912f479173cd0aa1)
(br 84
(k 7 9 0x12d919ec186f396a5c30d237e881186f345c61c8e2aa121623e36495114fafc32a0e2844f9f54624c95a369f47c143d88f8d84be9b158384fcfe47c55e628c5152a7b22e8f888479944cc91cfc653da544bd3f3d843e5e7b479f64ac9)
(br 80
(k 6 11 0x42c8abcc515158da0e85897a8315799bc8a8fd91885bf57e20b2f3cc97a46fd59a1c42dfa79a4c26f157e8812545d9b51e42a7c8a94523e0e257157991522a4ac8dfac3)
(k 7 11 0x82a3c851174ba0a42d7ea305da3d86a70c34b97eb320a4155e11b61c15669d1250e247abe1e2cd2e12343e227b2568f12f8888f1e73f18637cbe2a23ca324c872467b2168ba36938f39f9be4ab36483dc44fd192a313e8f2227e8932167b92acd7e95))))
(br 98
(k 7 10 0x52a644cc0c17ea322a9985a0e4ec92c2e12ef073a3d5e59bdc4f94a44d032730b518a32bc4aacc44d168b8812464aa5888a527e0ef10de4551141d16454a511b2343e1221e9327c78a54445cea5928e712350c244694a4fc3d7624b1142d66f3)
(br 146
(br 74
(k 7 11 0x7e9ee579071864f94a23d26af3cc3c28cb38589f7b88310e498f70f27dfabf10baa93f48d155789f11f0f109aabcd4ae710759a1214a43cf6a906f48d378492357e22b379b249f9111264dc3c4fc1d5e07b79c443dc1d66f1)
(br 68
(k 6 10 0x83a9ca3176554bb7384d5fa7bd057e21e90a9caf12187aede217683bc592990fd5faa47999243c424b685bcc849417eaedce43c1933f87aede2a5)
(k 7 14 0x11eb106d47a945f94e3c4bf325660f139d1e5fabc64a0a4c52178a9d3214f0f39c59c1562711e282882afd463dd07538bf5991520a7b1e24fd2382aec82882a0ef190a9d3212b39cf70f70f4fe0a1463d965e35b11f190f273a3244d0f78837acd2382d742cd0778c856248cf3247050872629fa7dfabf325527d)))
(br 140
(k 6 9 0x3dd0530c8285292ae79ac242fe0a61a1447616789174bc52c6e0a42606a3032d1505488b34e94a40c59a8af74ac449d87b27e668489f8b8a492b4528a9ca7ea4c1442bc58707)
(br 152
(k 7 13 0x40d7653a644d54e5194a295e683bc446e0683849aa4a5265e71506f26abf4c85dbc50f176e752bf412346891aa4eb557e8f30e743d1afd1527397e998a9f42666a0bb87bcc83bdc73c0d0a28c85bcd077891b11b73a16ef27e3be5a73a1ef38a8475861bc8b226c3246a75151a6506d37a468527e17e6d49c5422c4590f5d97e9929caa17644d7e9929c36b0d0b351134593248d0f53a95faa1)
(br 80
(br 164
(k 7 11 0x12d2368190f798a71e6c345e0f1d20e1624fa951d12a52cd5e70922e294a3978a52ce3645c9f236c383c1489873c6d134590f41487a95071cebb09f9a92b8eafd321078ea7d4e24c8f8958da7cf323ee78490525cb312f82c1d86fd)
(k 7 10 0x415150e78988abbe16a341c1234ccd6121963a21e95217130de2ecfa4e5164cbbc339332b8abcc848b341e722269b9bc930ca818e93f24c61a062a30d5d10a19d873912b410ca4ac264643d130cf232cc59a548992e91a166afd))
(k 5 7 0xb379c2427e367890973884932af25ea715e54b0e1efd)))))))
(br 89
(br 123
(br 121
(k 7 9 0xa4c951d3f461a4a324f18bc44958710ab38cae5a9182d4c58e9fc9f9b87f27c3fc8c5694b2d25627e6e91ad64b091232954223b2b27e52c8d5611e3fa54a508f8da2f456488d9418ba473d07f9184f91f498dcb49fa2f250931ac756b01)
(br 86
(k 7 10 0x4243ee6b1124a5ac742d63a88a7c4d525849258ea22ab088a2d9227d6a4448890181a1df72f109509923ed095f87f55855c94fb4250f2312d24afb34a3a588a1212c93c44f51f4d62292a02fb438f14b53f17)
(k 7 13 0x1565fc9d231017d93564cbc32482a06fb97821df64ba466493c8d9f6af12f3f61897bec324fe77c8cf707095a22fb17e325017dc6c9f1193ec84a0b2b92aae8e2228ca024659252479404c943bee5e3c5051f65053982c044f51948825efb9ea5592416024fc445a8932d88da7d7e24ca50a548ac5f7258ba3c4f9375584aaacc35f880cbdf647c409271d1f6619572582895c945592a52c0646fd)))
(br 119
(br 132
(k 7 9 0x202c94653727685c940974fced478c93b64c1c4d54211b34a4d6a4ed1b2371742d7e49d0310e4f6831b64ab41273acd55a49c9acdd4223693a4c8b89793cb4518fe49d2f375a92726f1b142bb10b96a7a93a5d92f3)
(br 128
(k 7 10 0x3cd0b45d231194a94a28cf38a91546d1723693c6493c8daaa1037a2f1b0da4aa5b25568a09175084fd2737d052b1b6aafc8ea2e839e614a2eb3d4ad06363ac23d5220f3d4ac6c8da3a83c9e4ac908da3c93bccde1e69724a96a3a8f26e5092ed54081bd2345b5449d1b8ba3d4a46c8ba161b63aad23646e3a85bcc476064ee4e8db552620e97bac6ac0d2d1418b8a39b87d11e7925a81abc6d3eb5)
(k 7 9 0x8bcb492c74325378d92ef31e6262a1262978e84bce51d8cb545f837b166e2d4bf25e3a27e6f51ca58c93923b1b78a8c2d6364755a23a8cad5ab031178a846e2a9f5a91b91856ad59245c8b93e97075a368f4fad42368f5a84ed3f1b06f47bae4ac98c92324615aeb8b9214fd143ae7613ea9bae2e91c95e307)))
(br 131
(br 125
(k 7 10 0x91a432705d1bd62174811bd873f23212264c66924448ba7649e5f194a861a44f324e8db248dc5c2c62e618a33c5e61ecc364cfe4a8f1e621697ab490bcd0e12a753cd86af097a1c495d6c34892740d92a7)
(br 75
(k 6 9 0x9f09fc25e63c4f361a6c3c501619e691a2c938f14648b96a61cdc7e9e28ca55019fc2c28b1d4858627c8ca0ab12331f26e9d9be2eeb)
(br 145
(k 3 3 0x2363c642af)
(br 155
(k 5 9 0xc337bac61abc7894628a88a2a8ccee0615e39ab42544da24de3f5026499c5a88764a8e369f)
(k 7 11 0x1934923675c94829e2af0b58093f46ceb92a7c538eb4f91b0b54fbae0a12547b0cf323646e4a9f7893b3ac61c6c3ad1b80a4a9f64d7c938579469f2967e8189da9c978a79fa7dd649d1b276f340c25e9dd2461a2e8ea4b3f47bad922033f057cfe031b1499d880a3d2529e7eeb828c345c909c49d92185a2e9529c4fde63ae2e27e9f9dc95e26f)))))
(br 95
(br 126
(k 5 7 0x1dc8714621e37372365d8bb4f9562849561c7c4a90e49891212ad5589129280a8480a558727)
(br 128
(k 7 11 0xeb0ad3569224e7f1b09f8d82053e4389535586284ad254df1ba48fb5de7f2f11d5689330ca30f64990ead8d8ab24c4751f2b928c38889724c3888dd0512ad236a111b7da1292a55ab272226a86f51a124442ed1e51c944a92e51b564e3ec5492b41414458e6ad10222d424ab544fa8e3717)
(k 6 9 0x4dc4fe4a147258b851c5e364448dab616f120a49c5dc5c8ba8c37885c9e12ad9284392661d1c5195b178d843cbd1b88884cfc6190e498958bc6c5092a2aa9aa4aad84c9daafb)))
(br 87
(k 7 11 0x10b222f31e22950548e1261bf43cd863cc79d8d0efb0a11258da1661bc5fa30c49ad495c2e024048490161a84929864962285bc492a36959258585b46d0b2bf2b80ad5e610e21dfb2310f2f1470b202255fac310b7e84d6aa9ea5461d249dc96125045050b4994b2b80bcdf727)
(k 7 12 0x2ec56a226ac0c6a8479bc51cdd6a2b440a8d92102d528e0b1b07d5d931496361194c61739445255190356bc44b49ecdc85a8cbb5a8bb4b9e2f308cb56062226ac652582bac7d9e21d60deeb9fc143ae7e3c64efb9287da54b11e2155f6875189ca7f19494939770108f1be729f9250df0193bedaaa7))))))
(br 119
(br 93
(br 121
(k 7 11 0x1010fa2658a50c5450a029713e5288bc549f2021ee12a550856c2493c052f2d11b14b1780b2425c2ca955a26b4950b9c9a95a24e97294a126a89a498a2964a2247392ead0de409319aa842649f20512c58e852c944c881266aaa10993f91e4fb162b0f)
(k 7 11 0x4b64e6f5097e29d930123646e121455092ec915aa580c5c1931d4551b819154961228c45e36c980a7c4c64a14b255688e890a662b2f14a266628ac6e061ec4494a8ac6c44a2a52c9612e709f8c95a16a5fc545a94f1939e5eff))
(br 95
(br 106
(k 6 8 0x4c4a124e8abfc9288da86624c4a18a84bad4a18cc2c458a33d8b53592743eaa1c66228b1b236a6c643d9ee9387b8dc742cc554301)
(k 7 10 0x8d26a87262404f775a7c14262c7498c5462c2636236758f70f1d657c2c3dc264a99050b9c9f8d84fcbc8dc5e0203ba7e32eb7f92d4fc26262c766e73c6c8a890a5b4775c9616a321e1172ccb6162aa92c2e3a13e27e5f1d8088da4c4758a46e6a92a2485a5c3dd0f49d1bad88db9d0b9f90ba69ee12ad))
(br 87
(br 131
(k 7 11 0xa38f147525267199da7c92bcc8ea4a8aa3278c2c22e32ff0d58c86a91b3d80a3a43cc592c8c94a1229453b542954f458c89cc2c62ca62a116a13149f08b569429914262a063a0d527e6b4ad549da3c52b164ae7)
(br 121
(k 6 10 0x2d69292a6d0b24a28cb52654243c85a4eb5216e762c548a9274b849d0b52a8485a5e5a12e8dd25258784b91252d253d22b2573c248a92e0ff8a94aa1216979685a9164da3445a864701)
(k 7 10 0x21ce720223b0973c6c425421cf091cf0b12323f0b4a9130f92a6447636809fe20c4063692cdc8ca4ae785a8c24725789fe4752380889294970a58db9e124b5011271d0a596c245a9cf2585ab412b53917197f92516b1985846c938ccecff42c7fc8e02d5)))
(br 90
(k 6 9 0x4051a49a8c4bab47b91508b388b32329602d51ee3984f91d25b9d23458f725e9da1e9f1253e8649c662e74dc1c20e165ab197f887c94d54984750a33c1c8eab48cb553eeb)
(k 7 12 0x48426e1f2514381a0f1d23a43e4b010e79a92e1cd4a2964a12b3d2428ed552583c243de0e354ad4961e496122428eab4878909f60f257883d9d6a312112e593d87d4d820d233ec94259fe91a14a545917059a2bfdd70712e2668325ca145927106eb7fb5632b1)))))
(br 129
(br 83
(k 7 10 0x1012c4bb20298a2ac9176992024a919405771102154b0f98845542ff13d8a85522e62e75dbf413f19a293d4654a21e649ec8e992e7119484398df1d4291d3da7d6b071fe8791221243ce78e9ee7e444789f7171114fc3c8e9fa32622e7989093f5115291d445d63c41be3ab53260ead)
(k 7 10 0x354fd133110ad2124cb16227ebfc8ca025289f9888eab50123a88a027b295aaf71aa5a91d2948e9fa88cc55a1314c93353d171162b9ca4a022226ac062e4546d43c8bc15190a1a4a7c56a32877f898a24c5222ad2321433d8a89aa2c4d9b662712228c850cf62a0df1543d1198a0c46e128c88926484a3aad15a4491d38b567e264ad1163795a4c94afd98d25cebb))
(br 84
(br 128
(k 7 11 0x1ff0724c9f08aa4a7b83b2422af37f9eeab0f37d90f126fb24eab4795aaf093c6c45646fd08b29e5ec93d83dc8d255590b46d3ebf21e7b98649cf743c56ad4c35392312691becf321e7d91555a3cad5795743d27123619564f9233dbf422d3ead1fe495560aa8b2d53e8f5fcac5195a27d8644525111469114953ea32b57f17)
(br 126
(br 159
(k 6 9 0x87a354e4b887a9c3fb9c3da5d2a0f6a725d42c30c34b9494690f55912126fb1f6e7568a72168b14940b0d42af24a46d0f47eb2116c32ae8e30cab21e8fa369f9a94d4de4622b5526e89cc616bf)
(k 7 11 0xbf156739f61f70fa087bc8cfb39d0f6190f0af87d557e9512e9188da1c8da7d7ead13e3eca757843cf69515e4f9b586a105092ae761830e6a7fc3c8b1860e73739d3f1b156415ce7fa46f75f8e748c1b5567d9cea50a78aa84ad13e9284993f25a0a255f2b))
(k 7 11 0x125075afdfe7b815f2b46965f61d6ff23623cbf75bec8bbdd922acbf1d6c992a543fd0f7d898cd5ee25ce710e499cefb5792d25ceb07b27e6af70eb438879ee73cd4f6fb5fab40ab5ace48ba7ec9139519aaa17f850889cc52e285cec3093aae4aaf79c546a88ba8d071173dd1f61b569213f4adee30dd6a71ee4fe3ebf0a35fa264b05)))
(br 79
(br 139
(br 93
(k 6 10 0x35633051aaff262f323679882c6c84bcc84a0ad5448ff1e284bcd8b490896aa9c31489798326b68929423c6f3ebae0b2522a5288550885112a54391149444a8c8ea8a92a159301)
(k 7 12 0x879ef2b0ad73a2c6a8f14160e5abac43cf73ad32264f36288123675a169ba144169285a6e99355422370f192eb478788a1829114961eeb53b0c495162254628c98c6d25445e227a8ca2dfe25c354ad99a2c22e669fa8c28e7e2be8f8a8d52b4514e68528e631b809354944bc444c4d64c516d510198c6deebf))
(br 144
(k 7 11 0x1074642ee4a8911541d32c521e20ac383bac738898f98a47ce785830e36850fa2ecaf448bb1f6629926292ab61e3144a98a2d52556abc4bc9b878e74594775a9e0ef11762ed1212587aac4960e8791541dceaf4a90f1e30756bcc17675a9daa41d1212e4dd19519d6ab1468887b6aafc45507518ab4c9aaaf4a84fe6e96cf4a6a0f55568a30bf43d32bb05dc15331141d8aff)
(br 149
(br 123
(k 6 10 0x73c7473c6416a64cbc8cbfcf63fdd70f21e7393228450906ad52abc7e9e6929aa32602406623fcf6ab0eb39e3618b3f224eb92892c144de3b01113096a882d1d353fdfabf)
(br 115
(k 6 8 0x10f18b1115e88bcc18b3388bfc6a87d8d91546d4214f3d933116293f92c149890b0e71b5f88914ea15d88aa8452ab492a255efd)
(k 7 12 0x14d50d25317e9192d4c3808739bc6c2860aeb20a889e62fdfa75c7c26f1199a7e17f1175bfc495e2525257e850abcb5222bf80925109a4a6292bf457c04325762032f5abac316226a9fa3f603673b892a64ad1aa88bfc2bdaa2855b01039a855e55bf66e27eb1c941ce5e88c04618618e76397bf41353cd4e22eb09cc05196aa22225497ebfd4f0f)))
(br 127
(k 5 8 0x4cce74dd4239d3762c54455565d9d71f2221d6a717675d044ac25ab19)
(br 123
(k 7 12 0x18a39cbf7ec6c2ac7b46ceba491b98c3c73992788b4a6e96afc8f95f4de7a98b255a2ac3dafcf162c44a09e21ec4a912315e23c96a9b27e98aaceb8784494ac582c945f98a2fcc3186eb31430d7f1b4292547d2f46d1f19)
(k 7 11 0x4c5fa3f66e4245098b0515a4a93750bf5cf1b1e21132539e0a5245dafc73ccc5797725142c37ec7c49430e3223cc59289930d2598c6de24dc8da3f490c34d8c32b5565da3731263257e84dabc4aa922b4a13166e0dac59893792aac224c5a4a4abb7988f08f91e9592bc5d70f))))))
(br 74
(br 139
(k 6 9 0x12b22c8387352bec41d1a3ad26b5038bcd2e10f8abccfb4051e1124ba0efb125879f683bad4ec31261f6ad458d524aad0fb9aa4aa3448731326a95a8b9188715a51c447da02d54b851c062abf)
(br 144
(br 87
(k 7 10 0x4650f0872668a92c1c27a8cc5546568aaa2d0b8384ba0f196abfc41d4627e91cac4fd0792c3d3241d0b3fc20f55bda1c9356bec87893738355cf3d21e495cf431fe4561e30cd583d54b221683bc63e48caaa5ce71461948d3b9257393d156672b52f3f1554fce730c3fa367a92c1df6f3)
(k 7 9 0x9779b9c6a9497985554979a5dfe43cd53cc79c55ceab1e2324eb8390720e8895a3eb25fe19256bfc28d930725e61c3df6a703dcbc9faac9fc2de228d1121e22d5a51b55fe26488a9c3ae22ab25e93a7e73a8c22d0e3fef624e7b222eb55ab5f6bf))
(br 87
(k 7 10 0x39c7e9f6799ce932128cbfc23f577e8fd4061e7b892bf53f1cf0f1326abdcdb232128c879a4c78a664a2fc8d2127da4dfa890c312533aace77e888b9de7151e2878937d86115d5626a9ec4525738fb3c4a1155494ee79aac3a9e6e74c84f52532bec85bc492a22e7569191fe7bc8c49c3c43dfa799097baac8cb9daaa5)
(k 7 10 0x21e3c4fd27e8b738d5494fd1923d88ca2d4a8f7baac23e1e7b884bfcf743d5a1d6932ac84ab56a2021cdfb0f3ad86a7091c96128a83d9271b3544692626b553dbf5420e745a647b911739eca687f22e7e935684c8e675b0c8aa4c9aa463ad4d889197f849612f73ae76424ff1fe939233fe1efdaa9ed4e22a9194d7f99c8b09da3d23929fa494fd3dbdd56bf))))
(br 139
(br 69
(br 95
(k 6 9 0x1010fb62a6423280a35aaa722a20a9922a3ee627108742c06364549147446cdf016aa844062a12c92a4d12a30d57f8356128ea6446e3a937b885c7488d14265ee9fc95e224a6f24c99a1e02ad)
(k 7 10 0x39c38a5ca11ce103074052e8f20e79898b9c9747ac41131c67a80a5d5a1aa8945480a5d1e0f352b144c94979a84849f6ad73aec3886ac054a499920ff468fb52b55761d6a1146838a16a96491588b511d7bb24f109321deee728a3dd3f3ae4a9a8b190bed5aa7))
(k 6 8 0x79a0e62a5c8d9f68392e495d68f1ce51901478a5628970fb9e90941692e750aec0e65da031b29225e02d550892a248ac0546bf))
(k 7 10 0x41453bec8d862c6e0a15e89798978bf2be36798bb3ccc992cfdf6e7062a5d6a39c919ceb1538a291b19224c512f265e2265f6ad57c1c17e53cbc2c54f070590ce5d9067d53b56324f483d547592e5395583bed5aff)))))))))
(br 126
(br 99
(br 74
(br 146
(br 130
(k 7 9 0x8fac4589ec34c6f58939618a921e4feaa4fe72b13dc8c61a164e4b12a6a624c9f1be7f0724685873bdd0b9589330daeb321623e8e1f485a4c859ece79591f12673a168f8786f4f92f25e7b27c9cc2daea5)
(br 120
(k 6 10 0x48c2965ef300f741a18faa59782d85b9f9ec50d172358c3c27e5f070935490f35cf3528f308745c8d6313)
(br 115
(k 6 10 0x46d0ba3a5687abc42e82aaa8c87a02114f22b30f42eaab91013ceb221f5d10facc9cf242d2b404478fb0fa0a941cc9fc9e82b1)
(k 7 11 0x6193eb9093a08f661aa441cb7c8e82b124e26c9f5c8c11ed4a791416093e16b56cf70f978b121e8da1c808b1879ee4624cb343d2322a1ee475512354a2a93d0616bf083acc8722a83a4e8209b87a1e5e10159c8c83a1f2f3d89326495857a5f416ba1ea58593e2a69f9f4b310f60a7e1bc7b9195383d5562d3))))
(br 128
(k 7 10 0x42c30d091ce5fd06172721642e1e6990b5f91573cac8a88591661a861e11b59a1c9f1ed7e2831573cbc618a90f6a52c915504fa5547912f739a65fd056614f45cbc24e6f4c90f41116e7099a0c2c0eeaf4cb0d4323)
(br 122
(k 6 8 0x7d29c8d893d0616bf25e8fa3689894a574185b4c89858d0616f1127a08368f622d4b2f9c895a9c2965e8b2366ba3e50b0e6b0f)
(br 164
(k 7 12 0x41ca521f2b1531b1e26992f878c31eca51871382ce414a9f39c60b0e560e7609522fe4f4120ac38d8829ec9f21e25cb382b0e3e14b2f23693d04c389cd4506365061614a50a2c79a9c4690750b0e1f291051ce568f90b17e73cd64f09)
(k 7 12 0x42d1f1358facc97a1707015c87338deb116699116c39c86784c8c42d2f48c9fb0e7224c2fcb34cc8e831513b1a72f257059c90743d159489ca6b1308d3c5e6498f12fd0f3dcad164ac8fa5625cc12567baac3c95b9c0f71f9a92b9cc1586b9)))))
(br 122
(br 135
(k 7 11 0x29c50a62a1a2d1b1365da360bf8ea2c5f96325a9a7c1f536454c12951646c44a2a52a2c5c94a9b4f8b12a423e4a5ca94294f246a9cf72f16213a52cbcc12fcb1a08a9182b12baa494997962a592c2c478fa1ec5ca2ca79785094a8b14abb898928a598d7562f312e3dd1350850cbc9ac4c4d8f6f75484ba2b133dc4da2a3dcbd7260853cfd3525cc112b53cc562c3)
(k 7 12 0x11342c44d1da7aba7d226a717646c9fc4cfa24e5dc4e8244c85a36b361880a9261c2c4fd87134bcb40a758c76061634130e1625c8d05bcfe3a8aa84b124a96aa4505259fa5a45976a589bc45b83e94e8ecbe064963e4bd258d82964a28682b78985098244d4b41097cac9f14997b5d4b2585b4c9aa364f91b9792f06f1f54258d0454c9616bf))
(br 146
(br 82
(br 105
(k 6 9 0x4bcb32b43c9f1399faa627cd74ad533690b43cf11ae2ccb305ae89f20e85a26d77c9f41ed1f12fa8ab2ae9f61e54c7b10f2f085a4c2daeb9)
(k 7 11 0x26b6f2b3271735d21e6b93e29c42e56b335ca3aecde27c599ae6f5cc1426247c3e5e2ee262a243ebb2f2c227e0e919395461f050bb439234bc7cbccb7133e82ee47131766b93f0506bc3ea221e5ba4cbd72f10b24ad0b4796642c2c9025b202575769b1053de5642d2f799095da02b33e89f3cc3faec8da16a321287bdc3ccbb8a8bb87cbd122930b0bb1ed0e4dc3c43eb29c91fa4c1572e7))
(k 6 9 0x91a8e82bdcb1bc446d0e4fafc3c5524bdf21f2791f30538ac44d8bf34eaa1263da9c87a6c4fd0769a8cf228c9b0db137889f9eca4c1e0ab9))
(br 128
(k 7 11 0x3dc7bb9c4cafc28d1653ae425c9f45889aecbf4c8f327d4ea112324ea32461e61e475cf2f04da5cd35b87554c4eaa3dc858c38ed24a9a292f2071d49c7bc8c61c4c9791612ec34d9133de570f9aa7442e260bb4fcfb139191342c44ca4c6e5e85cdc7b94109932cd65f23509131eea11e61e1ef2b047994a18a8f7878fb4f0479372f3de1e4bca38ad04938f791c25cea5)
(br 92
(br 97
(k 7 11 0x52444eaa6524687a5e89c549f92ba4c1454854c8ce7a292339c3c92f12f1332c3e6a12f3524695a3ea925e2ce574982a748aa62aa89aa7f134b85dc7c3dcda839bd42097898f250cd4979355888b89d561e4ac8d9ef31738b11163da0f2f0da4bc4de228b2b4fc83a573921e8984d9ec978fcd44be0e4bd260a85)
(br 83
(k 6 10 0x5fc3c08b44a14a58983da3b059da4c4163a2fe2a0f72f87a7c44de244c7b2ee1ef326a20a7b52879898c3cf72b1e6446aa44d0f98d751b23)
(k 7 9 0x43c91a73134744c51daaa1487ac29c90f94869c6c5d8f70f98a94898789a72f438f15189348d7f1527697a568ea5a1272b9cc148793e41d13979150a589a56f1798a52c419c85589bc529ec8791879cad23097cc62a25f314287987d97cc54b0f1318a9234bd0a2627d52c4eba8b)))
(br 80
(br 170
(br 66
(k 6 9 0x8fa469bbe49921683889958b12fe468b1f29789ac7d2b48e0ac320e619e61766f30e46a70b17989917e8b438bb17645afcde5b82dcfc4fc8b9194445a5d8713)
(k 7 10 0x4dca72c4858a791afc4560e20ea74de470506f5d825a9cc354c4c5d91544d862570553a3c47d130bb899bc8a977237ca6485a06839079389f9a6751f26f89845a4c2c9be2aa310b93962187492a461cd65e2c461aa409b91b0ceab789854c1c91a3eb325e0a9d))
(br 152
(k 7 9 0x1867516243d87350c38d86f30e164ae4628cbf22642d7e938aa34264c38da164bc53bdcbf918b78a85d9135fa645893ea7246878a8c3e26c39aa144585b9f446d0e7ba666e176b722c9989858c3c49c4d4ea5)
(k 7 9 0x21287212b720e46dee43e262268fa575382b0c3e48ec1e8a2a48da268fbe4789530782a345f94e44cd343d052fd3212f476269ac3c4be268da3e95c15868508da3e3b4c916538819771b2131f82896ade26a5)))
(k 7 11 0x2cd323cc9f538b3378d35ba7447dce28c54bdcbe2666e176f134d0f8991353a942269d0b217e69c2d137cac4878bf8996e11b1325abf91aa6aa085afd0f4696ea98a8d323685b9c7bc3c8a93f85a1f5b21e43e2b3705dbc4d343eba4acbb2470fa0c4c3ce264bc1ecb2b187a9d4a7d)))))))
(br 124
(br 95
(br 86
(k 7 12 0x73c6d0b44c426464263e85835d0b45cfe275523650491aaa8d84a54038943699e8ff95c9c9bc8e123dc459573f1762eca355c9e26099939cf41426373523e1b4b751ca1b9e4e91835c45a1d77570b7548d778cfd278985265aa0c9e1639cb71533f1ce8b27ca39cea32162ca93255ce505472a4b35bc9e3725)
(br 74
(k 7 12 0x11595c8c25d359fc4d1f2568586bc9e268f88f9464249930c8b50d1c7392761cac9f8dd244264e3dcab8fa4634d4714245956d789913226a94548a8ff84c9e573d0c32ae3e8591347d0baa9131621cea32c4a93ac6c54a4f0ba389318655aa478aaab19593e1571342daf25)
(k 7 10 0x2267d54cc448e12525378d94985884c8c84c7c54c2c6997713aa848dee426367314ea91098fa4689aee0a1333744c919fea7093aee4622c53aedff3d8aa8412785a3646d77314c885a3645a448da7c8acad42d5)))
(br 97
(k 7 11 0x2c64a7d11f7b9358992347d139e91b23f5324635e3f3d8290739c4c60e6ba471320e2ee3e47e930524682bdd0a0a4c155f1f20b0725a828af4e646f76aa8489a4e44dee1578fabc4b8a157c1c83a4af7918872169724a9189f8dc1cd71358fa3649646f782835d2593c2495c5493897999ef1f13d918af92c1ca4c6dce95)
(br 93
(br 86
(k 6 9 0x44c92bc4968af29e472710e265094956f1f0f18f845bc626d7052cf65a44e46ff12f8e8b14c51f496362c493a3ea196251c948fcf612e7)
(k 7 12 0x73c6d134955213373c6c919e269c4c44e4e1e282ade3e4bc8fc15cf2552a244f5ce7f91faa87f9ae20c458de717394f3d8a8ff1fed78994935c8d9498fb9e0a1fe73ac4aaa9234d4f2f1498fc147fc4d0a23653cbc4263f051098f85d0b78fcb5064154f3d44d4aa1))
(br 96
(k 7 12 0x12b35c95885c55aed314e26649de7154955e24f0921208b5793353bcc538a39985d29682d78acf4959664ac5662b55579af257392949489bdc84a368ab9c89bfc8a849c1d1342d1592b5da69510b14a1652a2954e41cf759c8d2e23e89bfc4786559bdd5648d1d23a8fa5c26a7bd24504659a94b3d84a4b270a38ec0dcead)
(k 7 11 0x46c95c946ba7412b89a36a59884f8a0c4daea5929f42274925689d5444e56a725689913989f50a46d1352a84236d34491320c9f048d26364fc7789d042069b4ad1b9b8918989f47d067d20a8a92b89a9d42d5)))))
(br 129
(br 96
(br 115
(k 6 9 0xae9654ea522435498a94fa7d81e622a553ae4a4911476aa11146d17315284391e4594f2f4f66aad21646d155189ac4495c556627b114554e95)
(k 7 14 0x3d51f15a15b13a0bfc4551f0ad98c4dfe226f511220d3744cfb415b93716f3d1417f96f131fe85a55ae2dd070bb5bcbd4ed3098a1dfe04bcb13e91b31439134bbfd761125c95a970f589a3d5612b0b6b88b25489aac1f6824a962ff0fa294953ccbd4f0f058a5f0f539aefb))
(br 93
(br 115
(k 7 9 0x49c80897c053d88882d253d8da9482a4e4065e8eacc46e8a1947511b4396335568a30da46d532f2c50a0a746cbd0f0be5cc6d4b310549f4234a997946a798846a867a53c33a1ca30ce0caa5234a145cbe0315)
(k 7 11 0x13144d16415135385687dd253152a1e5e11b2f414b14fc3cd712f47de214997a3ea1828569420faa52b54f2f47da6b727a19c8b2a6263d43ecc414e87989624d5152af3189a2e1e1338fa2aa114e44d2b45ae60a0b998cbc58c7c8a83ed048b98c4da6ff))
(k 7 13 0x9b1368137a84224de3e8898b20ee83c6e926f50d047a8a54495a23b3b2272b26236c6cfa4ad370ee4790655c4c43a0b4910e20627014c87d27e97cacab53b4c27c4b93f3f559ae39c82adc7393d0973dc153e46d4699b5c23e7b4bb4cfa053e1f3125da6ff1fe4fb5d162228ebc50f256e70ff4dd0f27ee795c1487a765b91d738b721e5ed35390f27c97a9c4bd668db9c46dce26b1b4fb5df6b9)))
(br 89
(br 159
(br 95
(k 7 10 0x46c8dc750b4948e96209625cfb313d436c05321864596446e3b3524f490fb93c0542d526a26ae793a2a20ac339e3e1af2f8d955127a4cac93c06161ec54a2b2b08b4c9570191a549388fa4ee748e1212649d2254ade3624c6f0a93c51651b9c970a337c9e16ad)
(br 97
(k 7 13 0x35cf70b715e4b9c47b8af35cb725e0b49246a75088e9953511d338974f91b6bc15727aa74838fb978af25c4bae60ad50a73de4629c9712f073ddf612f07246f72364bb5e0a11593a3e91a5c8aa2dce95)
(k 7 10 0x2ac3ea0b1b0fa80a5c82a8c406468fa0e0fa4cb5e36d323a808b712e9f39c8b29c2ad1634cab39d2b256b8d325ce722ca70b141437a8dcefb6aae4558a3738d769891b9c4ac2eba2547b994579bc5784a9bc37c2d46e70ad7baae4e0755b9aed3085a5645a4d2ae78a8fb47d2341c39de7151ef1d25a2c63a12ae779c2d2ec1)))
(br 149
(k 7 12 0x47c7893d0c33562b2f7397f5704fafe3e415ae1f64cc7c5fd5dcebb1055b8f1187056b854adc6b96f2f5fc6c5b833a7cb7978bf212b78f90909f97c6c5fa5f0b6b8954f52f415ced315e35c3ed86af142b739e7a39d6218673cd426a995692b1115ab75fc9c39d8220a1ce12b76985bc75351332310991a557ef7)
(br 154
(k 7 13 0x455ce7dcbc2ec5da3a57a5ed373c8c27cad9b8116a1255494c68261cbdaf1b061a863621c5552ac37d8f12adae11e254ad57c24618af84cf47dcbdce15afb25e61c6d7f27176698955f91b92856afcbb34df61f65f9056bc6d871f1a62b5ce27c49d560f7277388b264ab91ab57e29cd73d41fe470123e2fe3691a5586f7)
(br 141
(k 6 10 0x16e6b9bcc34dc6b97612ad72ecdf0506f6b986f11e63de5efb04aa0b0b1332f6b8a34144ccbd6ed324e4c8d749d2a12b370505ae952b4df2785820a93b5d2a569be5e28497ab56ebf)
(k 7 11 0x1ef1d1a69d861c14f734e3b071371af2f69c2c3ee0e1eeab1e6fb15a5052a9e9eee72fe1230497b5c2b49560b9c195ce4b89528cde3ee5eaf0a0c252a56afe17271a649c61bdcd37d84acee12057becf139d2a5fc9c5fb4e1630cf7172d30e752aee0b1f)))))
(br 84
(br 159
(br 95
(br 91
(k 5 7 0x47c9b9eb1313227cd73e87d3d83d93e85619471b)
(br 145
(k 6 9 0x73a2c25a26254b9a68aaa54b98595514e5cc3dea1f6488fb2f8968d809ec4ae9a8581ec8b3ec3deac31424a8774961e2e4a0a4a7da54ce22a8d21602ab)
(k 7 10 0x27cc32368fb9c21ef5255632f045a35cf0b25680a1e43d055590f10faccbd86455ce1294ad2531406165d11b4f847d2a6d21e89a155622d1346d860a37d9872d12e2154645cc6174723680a1e7386bc6d3e21e7721e7b21e8990f455ae8555822dae14e7b22e1e4fa158735)))
(br 97
(k 7 11 0x1f6d7226970652361ea71ae1ec7f1f6f722a8790f7aa345b5380f7232de26f54b9f421f2f3dc4b9ce5bc169221f053dd4e29c4e94e6b8975b93e26a125e1e69735c5392f0f89873cac9f07d1fc7b5387d4bc3e0a2627aa4b0f12587c15eeb9016cf70f538fb1233bc7d0f1f7075790f6b8af22c468b67f1673ed1f3f9edce23f0f11379a1e919ec9e91fa49752e95)
(k 6 9 0x29c558ab4590539d2312644cf70f538f729df61433713e5bbc50f39c4991b4fbec879151ef0f44e662164a7daadaeb9)))
(br 149
(br 95
(k 7 10 0x14eb92025ca147d0ff14e8b87a363fdee951fe5362225445a15564f91b3dd6e89222444b73a91ba28ff27e6a43c87a2c30e6b1b3dd0b311168d8c34a86bc3c6193d46abc39d871b8884c87b61c6d6f1525a264ad4955e0af22ccf5715ea787905495ef23)
(k 7 11 0xa71ee5b95e2bc44bdd4e3dc8d2bc9f2dc459eeab6bae435cb78f9fe39c57c3c284b973c6e5e35c87a5aff2de263d5623fc2e4a17fa9c50adc29572e782aec20a91a856e3edae46cb14148da55ce12ae72264ab5c26212f2e8cea19a9ed3aa78788d45497a0aa11ce91a555ec3))
(br 97
(k 7 9 0x1150a13dc3c73a1e8b172226d75086ba2c9f5fc6c87942f71723dd0f50b5443c6bc4cca46c7b8d74d94f0f7a8d710ee707b8f832c4d0587a5d7244c6bc6c4bc7c29cf644d2f0f50a7446ca73de1e1257bce50115e8d9170f918af202e735e2a08b87b5447d2322e1e7b9ed2e95)
(br 95
(k 7 10 0xb123625d16870f78091b22e1e7b1338aa464546d2255e7b91544d0f48d16ab0ab879f644cabc8c4492f3dc3d161aeab27c55a03237b845a1ce727e368523644d2743d1b3de4622dfe2ec87bed1b123428970a3233aa2d0e25f0f46d3ead)
(k 6 9 0x19df645c3caf1f67388b87a9c4f9563c64a53855a5f0f4593343c4fc6df6d71f6264fb8f8874b51b1622b50eaf8789f26450a2c50a9dfe21c22d0aab6b88b10e3ed72d5065808fb5ca9445ab5cebb)))))
(br 79
(br 149
(br 95
(k 7 11 0x5cc141731f43cff5db54999a68da6a2860285080c3d1b4450a951a642d16494a4a031d428d323687a168b78cfc15a7521e88b54f14583e96223572d55d87d2c45b9fe404a79aa8425f0f42eaa9aab50b3108b2dc87a3735508d72ed7315)
(k 7 11 0x44b9c8d88da3ae77ba848a8892865e46d628291f7bb4c879ee21e82c555e1e31b4547dcbc9508b8d95f053ddaeb91055092a43d7247c87cbe6243c50973058ab0c2e4a57385b94a53a844694ab98293129562bb))
(k 7 12 0xe71564c5170f0a787bec7f9338f9f61e2fb8db5c7da1e404a74e87da5d2a21f1525d420974e92b0f5cb0c2850a39ca71ce8912e7da1e47d1b73ae48da1e8fa854abb24a455fe49442cbc2850a56a2c22a8730cff42aac2850abb8785ca5c3fcc37baacbb8f8569474fe4a4c65f0f1ee0e685255a65d8618e6952e52f1f7d8b91625253750a1442ab435e7e8aa5636bf))
(br 95
(br 138
(k 5 7 0x22c39d16c324c39d264c986af246619cea711e3d8ce39d1650c6723d5eab)
(k 7 14 0x73a2c57b0c22e8e49cf12151eab10f46e528588582a4c7890b4290b4986b9ee539cc12f30e1f353fd4282a1450a2327a69ec116ab5c8ab1d5352228d56a241fc3b94e8b8782e4c28b7b957579a62ae55877458a69ed4f0f11628556494f6f734d0a34c20b25588f6f70a73dc3ce7231ce3dcaf468ff46d6248cff1ff13267111a70bae90b3fc859559aa221ccafa0a4e4ec1))
(k 7 11 0x34c8b03d9bd0a2144e53550e1e7b1fe6745b5c2355a1ae6f3ecce48daaaf0f74450f7d9157389339da63dd0f1ae9383999cde3dd2749bec4d54142c55d639ec44e64d5414464e0bb3d8ab9d5ec10a1182938788acfc214f68ac3d5610f58a2c7f738275423f8424f67391a2a60c3d4e1cf2710f8090f6ac8c539cf151f649e1e4451573b055ec3))))))))
(br 86
(br 122
(br 139
(br 93
(k 7 12 0xa51e64192e25d6a1fc971bde229ca19e67fa5d1a3c48328296a5d6f210de25d2312f2d799233c52d5bc4c46897968a1c0d1b7d8a912e4b51a8b8791f43d412368d78a1c77860a3c3cdfe43a5d1659ac422d2e4b5f20fe37cfc37a2c599f31b4c8f92cc8b588f924eb316645b554321e23e8223e5ac11825992d7cc6d0ebf)
(br 95
(br 141
(k 5 7 0x8727c47a7e930934a847cb5f212643a456727027a7e6224566f105f98a46599f2a9)
(k 7 13 0x13311e0fb47accf9a8c9d0f037be447acc7d9ce4e878f92cd461f259dad2f2d06d3e43ed265baccfe1fc7d50d2e2cc5490a4ba7d473f12e93851c9e160e64bac449e4a937db0448e7613f431664fc95f6f71411ae25bec4f92f13cde4b9532d9f8c125c2c5832d1ab239992328692bedee2625f0739a89321d0a6d0bea9121474b5cd68697878b5c3cb311f3f10e85963434bde28b))
(k 7 11 0x7893f7da2c9fa068db24448fb529f26091b3fc46d4a60bed92a31ee22ca30e645cbc43d16f3648c925d0f40c6ba542c48787a2c908504de9592bed82a709f5a9e2504873552e2d4fb60881a369524e81cbc25a8da253ea302565efb438fb4fbdd92b30d52ccf9938f14c521819233c4c97b92d2d4f11ee97b2636b7)))
(br 129
(br 144
(k 6 8 0x35ca72dc6b96ec516e7faec6b9de5056eb31fe5a9f6f9087a9ca0bbd56498aaa82ab34c49ad5fec1)
(k 7 10 0x34d0f25e7b89caacd329e273521e3dd2f2de3e2dcf78dcc4978fa3dd6a7d8c935cb5858b73ee361a6ff0d34b9ee5b94ea516ef989ca41ae5bbc45d9830f58877a5c77a9c9c825e733f77ade2609f64a9c649e25aade5e2dc9caac2ce9e2d6927b29e5356a0daab27c36aded2d315d13e6d649315bbc5ef1d))
(br 135
(br 119
(k 7 9 0x11690b14c11926086487d609ee46485e6a711622c47bdd9222cf7247216288990e93c952160aac496264d44bd0492ac453837d05354bc85e6bb13e558ab9a8a0cb525858ab07ba2e8650e4a7b46e46bf)
(br 84
(k 6 8 0x24c90bfd2324a4594e69ae497897a7da60f73553b240f6a7898ff4d50ebb2169187b3fe421f68d916872367f89910e8b29e5e7b1168d9257da7e6abf)
(k 7 12 0xc12b6608b955d1c5f8bf3050f2f0c14b94ef32a654c5c983412a62e6825a9ee724c5aa798c12fe5eff10e50cc12ad2e21d5e1ecab2a6875f87b25e8d11b3110e3d8f3469f54f230c1126b957848e6ac93054e15eb90d750e46bf0b25a8ff7db06429524a58925272ff7b8ab25cc50fb4aa5e29c53bedeec91ee539568d9f62ac98cbd162d6a1bed2ebf9a8c51fe971fe6292f3fd7f311a65fcfe429f)))
(br 137
(br 119
(k 7 11 0x51c9c9ca4af70f70fa8b64a9c7b8f1324b58dadc93a664fd3345891c85294b44bd044584ba8c4392e8b2cd54fa4d49388b97cb51b509571172f16f1b62afc969574e5274b5561414bcb5e64fc8dbc452a7e0c3414bcb56ebb)
(k 7 9 0xab48c559a625cd32fcfa2fc79a5eaaff04b91ed37b94e3057e950c94b9763fd4e34c69c8469a42968d392cfd6e48c14f2f3d8929ed6f3f5faa4272bb7f89faec5592e505772716b1b5b8282ffabaec9aa4b2746d7ef9))
(k 7 11 0x97c9d7e17e6d266214979fa7c92acdee0b597adc21cb764bbc23a91acd92f70b39f848e4ab37793126f250bb37cb5f2bf8dc044fd2b24ef9978a9153277f8d30649a72f59c9c6489569c6dae1af1b49c4592e24c478af4c92a6f9391b193290f64fcb5533f27e8d8a6a4b530a3379273f246a094996ace4ef95f91d17e504b5495472d10e494bf9bc6ddf0b)))))
(br 142
(br 79
(br 95
(k 6 10 0x12b45bdc47d0f7588bc6e0228e8b7b8f746df2732368791b8083dc443dc6dee2aa8fa1f0921ef775a1480a1e355ee2231f43dd60eb77c46169724a4c6162a725878759d52521622f1)
(br 123
(k 7 13 0xe716a43d2d27eb51122ad2ee76aae498a56494f6285d6292496026124a8511f4c69a137494c65f035ab4c1f259bcd0784a2212f09968ab8789ea5703445cec51031cf17a483f9164b9136b2728db9c9ea733f262559a92f1cf3345c4c6be9bc048bd250a40c404d645966404f675cbc39e56404f71b07b3ae7f075a88b13c445079d916445576d4ac52483cfebe739ed8ac9)
(k 7 12 0x73c6c9723701192eb3e4f104195f1174f38b15cf0316e5a9e240d932f075d062e3c5ae3260e1476bc0c819f31720664c1c75c3c9f212020b581b5d7220e7c90b77ad4ab62881b9c84a0680c5c81a430764a8c5c9a6b1)))
(br 89
(br 95
(k 6 9 0x57525125938938dbe411132d5449ad5e30b1ceb192593a3644473a47257b8b77591b1263d9572777c242456e4b8e75d837c6c5acbc6496aa0c964f01)
(br 123
(k 6 9 0xff3749ad47388f1fd56117a48a180d1448c956ed30b77388f25a7f55b1445ce7a4a021ce8b2ac8da4c4792e999a88f16e55a5d8a25c3ea3d6ac9)
(k 7 12 0x9d9bcaf1e6d71761be061f32740d3f3e90348d2b12b49cfd16e70f94b8d33c469a7e8ba12973fadc206e7206d34c8eb40422dcf03648c934d6f2f192324b56b8d30d33c53a7f22e3ae0e975b893578ab0932ad23628d55ba5c3f8c54bb25df211ce0459c4dee764a8c6b96eb1)))
(br 119
(br 95
(k 7 13 0xab25f0127e93be4938a1aed1249df245d2e75c2442dce45c7d0d521692a11eec54481cc853dbde461ee7b28ea1aadd645d2e1d63c67f2f14973c6df28b24a09342c2c39a4e2dd0b4bc26864bca18938d839c6d2797d25426d2227c94584a8212f0b24e42d2e2acb775c24f9aa822e8b113e439cf624ce62dd2f099e8f943c4bc2c25c851cc55c9e8624e73a4cb78dc269259)
(br 93
(k 6 10 0x7cb9c25e2e25d0f7990f16af34c8c55585ac0c4bcb4f15bc8425de644496bcd563c56f1328c78879a5e1eb1)
(k 7 10 0x16297116ab1d680889a42b5818b52852d7badc739260975ac84818b5758eb4bc4c1ed2ef75b8972dc879d6818714452f1324e4ba8c3f92e45bdd56c507d50d559089d25d032068b8987b12f3da2dee554c550c40d4e4452f131163148f88bdd5605ad2607130857592e1474bc9f5581c844f445d0b492cbdd6ec9)))
(br 124
(k 7 11 0x48c1ee83a4d5eb51462bd1ae70f740c99a071373aac0fea125eb51d6975b95e20eaf1d65792eb79190315e5bcbc2de07133ddcec512f5788bbc5236b84292d8fac457a7f211e22656b2f0f1929135a9b56e1c4992346d11a8b122428b7175321751b2f28dcebb125938f109378c962623e93d0c8fa4693c96122ed2724f4308b7895d93c962e1175da645aadc8b892c5e4e78a4c24e2e73a2e36bf)
(br 69
(k 7 11 0x539ae5fcc61ef112f539aef312314f0f79c1c35d264ac6297f1343d5643de64fd1391bdc6aa0e39c24de6d7518698b53061e931eec9538f3405762bb2546c429764bc042d66243c6d92bc57f1722683824e8f0f4bc49c5d4e3244988f55b4dee42c936b92f41c97aec4bd7644d56c514f9ca3629dee5183da9e5ec90750e2b598a5e156b59e8a712e8d24cab89b05cf03)
(k 6 9 0x937b9ae73842b252ed31cebb0c91927f23dee304354fe47ad5ceab0e7324f1428a4b9daa4840bed3988d5a4bdc4bd3fa4c4d6ab7))))))
(br 146
(br 124
(br 95
(br 147
(k 7 11 0x45d0b0c64bce73d9561548499541212b1cb50e0752251eb30b12a96a9537d645055616a9573cd43185da3c91176993788d95e46ce645d77413c445d7618c57acd1f2d43d1c579413c478b5c7895efb4a8789fc8dabd6621737368399d4578fe9929aa0909b09a56a930a74493242484acd222656a45d52b7)
(k 7 13 0x47aec2593e499623ecde8b78c5c48cab2ddd624c49a2c5596e499c5e31328e2ee821ee932dde228cf72ee2e2be17210b128c9dbdc23d62bb8ba172d0919191f3ec7dc8ce64ed4748c91b9d770911739d7647d5216337c5de224c548e69f51851d0f1739df71b))
(br 93
(k 7 12 0x47cd7226ef2265594e226995bad45b8b77783d9573f22dae12c6f29416c6f97a42b71ae97a1c43ac4438dea38bbc45290e57837c5daefb04bca337a9428c9137ac4564a31595b65ea596a36878b8a309137ac4938a9a86b38fa1e12e7)
(k 7 12 0x1133dc939fc23d52b511610aef759465064e7b8d710720d3e283274990749d0eaf7d8af15f2746cf77384fbdc3dd3ea312797a267ba656a226ef0deaf0ef89a8c3dd3f378a38ba7c5b9461ee6f838f70feb789a25e2c51ee45d4e3dd5e12649e2ea724e51b5c41d2749abdf64ccf72cc9388da1e0eaf09dc5d139c8b393a8dce08744dd6518a344e4eef24e49e26e724649c534b2b584bdd56c1)))
(br 120
(br 131
(k 6 11 0x28c91b4c5c96e4bd923ccb13dd673f1532cd6e4f8fb325e61925baa469a2c2b6b59f66f629929f97c84518a72dc90a7dd627c7393ea32c636166d71f6a72dda71703ea6d4e2547f5984fc858aef)
(br 135
(k 7 11 0x48d569525e8b0f710e7baadde3dd3ec50ef559132260f67d90a2c3daa491a7e95538a6c452f4fb24588d790890a1d5244cb177aec7793e27e8e1924fceb4a9527b0e621d163251175a7e5e06d49cfc4fcc62ebf)
(k 7 10 0x52b5c325127589552a9c1bcb121c933684990f411164888b1cd2ab159afc5f947698bf34e7e27ed3448a30fed3598c9758c5324d352a7c2c62e1aeb91aebf4a87b548c577c4c1a675cbc6296e5f89da953e59bde2e778a72fcaf2dc7ba7c27dee77d3447cf63dcd34facc8bbae4311)))
(br 128
(br 89
(k 7 10 0x12f28c8773aec5b89f39d2a5189f7bb4c73a5e5191741cef398b7236ef54854a1c951cea393b249a8f74b509ae8ef4d517398e745d763247b23687236b75487da565dc5d1b07b5487b5aa644d50e4d526af06f8b941a39099a9b64ebf)
(k 7 11 0xa72ec17642cc4dabf0e75a9920c9448f749cf675bed7e192a7064a25f6bf8ba54a096e3dd6a12a7bad5a628cb526aeb10f9aa2e732157e57443e6a46e2e731461d6fb5f92a8564a7c648c92ecfa0854ab251eef12f5b8a316e2d53ef76991741c878879ee7e3ad6f2f28d9245c75a3c8b90f9acc444887a37174388910e64bad3e21e93cd53f3dbed7ea9))
(br 132
(br 119
(k 7 12 0xbb0fe5198a0ca8549cc514ebb878a5304bb96aac5796649d4622ca355859ac576e7127599d65d87ba1582b50855a90b4ed4d9694d30485922ebaa8aad348913e85bac43b046d3e8c1216eb6282c6764edcf271d70b59afc3f8e745852c3c87a16ebae8eb1ec9f42ce62dd1318275afd0a1ec60afc9d9ceb32ae4ec9)
(k 7 11 0x53c3caf2fdd7471af0b3cc6989342df67386091242dd7555f8fb42cf324f2b5a87b42c6b8a783bcceb1ae3ad7f2b64a541eeab14a3de7e83bed8a0da44bec96bad7e135535f6f713f7d9ee7b41c43e6aeb5a90f4fd072942fe1e83bad929f16a35c4a9472764893aedce13e85c7d07758872172724307176e713f7388596273ced4728e73cd64ebf7d896d1cf32deaec8c91a6aae93593b9deeb3))
(br 119
(k 6 10 0x314bb10f60851985272ee5a315eeab24ee710a25b4775848d66654b5eebf0a72fe1e17f4741dd6c9)
(k 7 11 0x5ba2ed332449d0f559272edce49d0f64bcc4f873c7d2f17f2b9989509f64cbcbb8a8bae6a8bafe1e13e5fc5e5a4bc649570f20e60b5c8f8759668797a2ebf1762ed0e43d26af0ab628eb5f9a620f0f20e8bbac44b4d929f90bec4f8699565fa2c699f6b305fdae5a9f9085f9a69f16e39d665f9945f8bf4f8bf59cb62ef7))))))
(br 106
(br 124
(k 7 11 0x57c8c425237baac4fbec9f9f648d5e14e4852f2324289ad48ba12fb7faec2372f9b9215a8758ff1345c89aac22f274cd4245d2f239e82ee3e3dc972ecdf172424adef0996adc22e2e4c44597689cf5559085dc7c3dd5791a2735848bb4d6361f70b2823fe93092268da13350f78993f3de2f3d9388f8fb93c2c21e4e5d8bb8f8bb37c5c9b846c7c51e8727a4c265abf)
(br 128
(k 7 11 0x77c8c34d6e5fc6c1a65d8975fc5d161a65fc6c5b8975fc5d3e4bc8d91193afd663ec59afd2b4510e5f873c0c5c8875d97f174585f9a6294977ba07171f66997f1b4f91707f23c878bc9c6997e1c6931b59859afd2b3d21e8ba2622c952266da0845ce73590e8b07b21dceb35d85d92e59c5c59c8d270fb3bcb39388b27c951f66d87d041ce2e27c8b87a857e23cef22e91a2c5f86d25e2e9f2cd6b35)
(br 132
(k 7 11 0xa4bdcff41c5d8975fc5c958556472b7f9f69522e3ae561175192d7b97ec5308d32fce626a96c5c0e32da4875986ab214ba7c8389bcd58a5d8b511f69a6f4d5556f0316a559a6799f648d1f4d52d738e712ab0c9d7eb3)
(br 125
(k 5 9 0x7b9a696c5c75a5f3540c59b147f92f73846d2d9ec5d0ebb10e2249aa5d3e25d2a46d66bf)
(k 7 12 0x8dbbd031521ce9aa42ff25a4f66af74fa07331ee7f95587a463dd5625da624281bdc9ca064bbbd8a242ff5d899a42ff246908712266af75fa2c39c43d2145afdfe4d5ee43cb72fddea70f75f91f699033ddce2ecbf468bb39cd32fe6a1eebf13ed339c5d89192ef75f8bf2a49f69a367a1314fafc2cadc17e599893d75bfe5b17)))))
(br 98
(br 124
(k 7 12 0x5bbc4fb1e27dc841bc8b789337387f3dc972bc8b9193f49c7f8ff38c85f70712f9984badcbf3e9034c8d7156e72fd17130b725e4608b7ba06b373843acca37d9573dc51c9d7e04b0aa6f45a64a5097319168d1f673a1d771723e3fcef93849de6ab9b8ab24c49ddf435f838c1cf37dc242d4fb39e0612777aacbf17e778bf91d0c3be4ef31de4dd7f1b84891aec35cf7919ce49cf779aac938878dafe2735)
(br 132
(br 154
(k 7 11 0x35c7d9ae8b87b7ba2c5f9234ddeeb3192264935f9562fcf624e899eeab10f49d5687a9887a2f4314649d0ef317621de71ba0bbc7b90f27efb3be4243d418b93d156649f687c843ee6687afc5f9924b66e9ebde2243d17798fb07377afe369f)
(br 158
(k 7 11 0x5fc5c3dcd77dc0c3256e579175f84b5ee7dd4ce2b30f79595d25e2e08d88cdc9dbec3ee0eff908fb81a7c3fe868889f1e7494856a44493bcc5287592c6921d1b2d1d63049793d05561d69724e1b4714b92175aac43acd922ac9d94193a2f4309d9828d90c448bc6d7eef)
(k 6 9 0x3acd7222f71e7171e6445ee3ce7e52888bed2e9f1d628de6295113cdeeb317e49c9755885afcf709785c86861572711abb15345eb69d91385a5e2224ea31465dc4de6ef)))
(br 136
(br 154
(k 6 10 0x73c0c73a1e96bdc3bc5993ef764a1e3dd7e990e78190f27ae74fccc978bf1eec94f889c0c59bddcf1712e2b6d72bc3dafd1619296bdc81a24a527a7ba42484f796a5d3e39cbf26e12f2d38bdd66fb)
(k 7 10 0x11b4cc8d8b37bc5c45dee39cf18dbbc41de21b459739f703064a7c77a366e3de4627c91a2c459074fccde220e8ba2c2fcaf1ece2b30b24191f38a7df7210fb5f8598ab44d16f726e4dbee422cc9f1fe2cdee1764bbec4f9164bbdec2591664fbce2e2ecf312f7b9e68b0b211abb79c5ddf2d))
(k 6 9 0x1ce558d739d265bc0c0f64fade0606f21c7b599172383c845f9661173f4f91722e2622e9f0af439465facc9f88dafc37a8e828bbbe172d))))
(k 7 12 0x5793e5bc84bf1f63cdee7fa2e2fd3e325663dd1306955b04bf77a5c558c917e9359c9c3d8ff2ac89adceb77966bb2361cebb226b711a91a36bf548f72fdde49c5fc2c7b8c977c6d6701146a481a45977a34b75d897a36751a442686167278da4c548eb2032746d42b70d254a357ef9))))))
(br 106
(br 142
(br 119
(br 95
(k 7 12 0x4fa3648cf649c8555c3c0b9428e68b2bc979986f39c9924c7b2ae4e13e49ad442a6442881214738ba4e1cd6ea18dc042c4a1878a31563dc3c51c6d0a3145093251cc62a1ed2f0b12650a4e112b9284e62d49f2aca6a630f0a13d95723429115ad2ef7)
(br 91
(k 7 9 0x11b15e2d6362848da7e8aad5d70714628e664bc51ad637011424b93a4fdce06f51a84b1a08ab27eeb0599f8f29b25e51c0426e0e4b9492271975a856b03103508a12ba8192e7d5aa5a2744dad42d692aea8480a5e46f7)
(k 7 10 0xa322c40d3eb5146e708127e425188b58a5c4b8a125d161467ba7c42d072e8b33ca4d6aaf08b919234b8a324f075a840abdce4fc58a2e1e43d237ba9c4b9467b94e12e519ee855a93f28f032261b5630f246f745aac25c4c91703738e72855e206a310f4cc8473c4cb592d47a0610a4b94ca3a3e1e88bdd56c5)))
(br 129
(br 91
(k 7 12 0xb127444d3a890a33de02898550ee9da4a84418739a69d27e8fa8626079229bc574dea1808b147d727d0a113d7bb14b982a321bc5ca7dcf331762c489a85d646cbb0592067a25e6fa4bae0a276a169c5c4e9623de0262c2424e7144d1e4bc41cb225d028f808a48a33de0289cfc80c549e90246c7b26e93072764da5c8c840cfe26274378b73fa4bad42b5)
(k 7 11 0x1a6b30f5314b95589334e0e971766297246ceb34c34e92166b580972bb8ba0e9f17225cb98288f202b50ab4bae5a6f713213da7c542fcfd1623c4fa856a18aab608970975aaac5aa7d72143204b51f52e2d49f9f53eb9156484a1c153ec55d8c52322d490d3e7a71112508458de9d0959be0a9962d2427e795a9462665f0125e10249cfd2e2d49d8f228e7e7d4fae566e7))
(br 89
(br 128
(k 7 11 0x11716abf0e75d917698bf2e4282791760e8ba8448dce0fabb0fa8b8ba0eb59fc544dd6a45e0a205a65784acde9d34c4bce6a15b88b91739a84995fc6c27e7d4b932508795a8c31a7174e879abcb739d4639e5e28436a5e8da657f27)
(k 7 12 0x2e4998faec5cb4c5a89912e9d6294211f40aec975ccfc8ca3e0de46469c953e2c41bce64ba856f178286f15e4f94e1c692b507f2be6e53a92a106f9b905a4a42972162856ed383bac172a373851b9e1208b73890ae52f3f1235792f2783bcc24b275f8a0c7c2ee7e2fcbb8dc5e0af5))
(br 79
(br 123
(k 7 13 0x404989f4a10893792e738a76990534d622ba989f44292f015a91750adc28287cd5560ab4ba253a5a8eb4d542c316a4c4a1398f514301223314295b4ed2ebf20e5a9214e498a575d3e931117174acda1f52eb9088aac3990abf3d88544a0e4d47b2b68b11138aad2ec5)
(k 7 12 0x11f45d63190225768ac6e5646c8d844aee7656c96818b822576465252329ea856f1775c148f91b2ec459773f25e2e2c436afc6191b5f8bf5dc5c3e95b4c94e28697629732187bd45096a4dd7e22c5b8976188b25d7f3317ed31722dd425a9a6454855fc6c829722fd6abb8bc04102c322a4baee2e24309738bb0795cc84b187bcc16a4b91525d42b7758b93164307))
(br 139
(k 7 10 0xc6454bb37896bf09a98d4e0def55fac43dd354b89aa657ec3040616975c87ba5d8628c2e60a80a5d7611f0125c44896a32f560a8c22cf740512544f74052ea15f87a96a5ca8c9d27e25d15809ee838732145941cf775a856e2d4c12fc305a67bcac80a0e3dd72608f71eee75fa2ca19e62871580aec43d059285aa3e322dcc350bad4e81)
(k 6 8 0x799eea7162bf0bf7b899182a787bd429c4bbd61e43e0e4c5071b443e623ea5deeb902e5ea9787a0e2fcc304b4c93aab7b9cec5))))))
(br 150
(br 119
(br 90
(k 5 8 0xa12627fae41034920e2e8a9495557ef90ab28caf2fc5197e97858a348475adc50afdff19)
(k 7 11 0x3d4225162264aab2cc39e4a4450b4589759889c455d22b4114b2555b148a897998439ee8d1ef0f25c445ee8587921c29bde1eab4590b8bae42ba8aa947baa64a454de1d63ad46073a4be5eea10f79d89127c6f75a5e2eb714646855bd52215e51a448b897445154590b37a358a1572b1261b5570f12e8aa7d7228c97028e2ef99392b8a9bc4b88725d178aa2d42bf))
(br 124
(k 7 11 0x117519ee5f8379a6bb3dc8f8979eed352adcbf92a242957642d5e2edfe061aa63f0545d6e42d175fbd47f9ee10b4f44ae7a7ac163eaf22ef76185264625e3f05187152622452b47e9241c5d6e5548fa2e46d0b45dea989c442d1b618978bcdc1f6978fa360fb30e3e9709b2785848a572713e978bd257ea1)
(br 89
(k 7 11 0x11f09d2849724a9f8b84595e49576c524a8f84f8dea3176978bae5cf0512530e3e46cbb8b8c32fe16f51d62e4b50f2a52c576698bb13e5db148cad45d8754bac4a4a857e2a53920a97172a31625f94697a132711649d0e27eb9445094650244447d2fa4c1512bb73bec5d8b525d095784bd76fb45492c25cef3)
(br 84
(k 7 11 0x8bbece73fc4adfe257257badc7d9257bb0c7f8c382a8423e1e8b889a2c41c5c43bedfe11f44c144b943175b91309726a878796e26b0f7ba248b9ee3dc4bcde1e2de26a161bd425c9b8f93113648e3f057b88fcf53103da62bb46a2c27d76b57f9173fc21d7645d46e73dc4967f057d82bc9f25e6661177171ee235fe8ba2c8790f7bb0c45d3e43d2e43d177bbedeab9)
(br 79
(br 139
(k 7 10 0x508f73d49abed72c325613a894c4977b851a0ca125dea12eb9285d6b70fb3d4da262ff116f5146fb4b8ff8aafc7fa5e3fd7e589ea0fb26a4a873d51245497262ada3435a9492a24448fb3fd1a71628eb0973394625c8d29bfc759122250e4bd1138bec4490f146fb52bd572bb)
(k 7 10 0x3fc8485dc65feb11febf0f58784496ebb3adfe18b3f18b1573c144e60a31612f71614dcc57f839d4afb2e6222fcf78482d57e62bfc738b12fd2e2e4b1294895dbee32176ff13a528c39b86d5cc3deb3516a1feb55f9ea21ef505f5052ef70715dbfc5747ba1e7fa5ce29d6284b9d7051d64450f4bbdc4684baee7e9889775bfd7321))
(k 7 11 0xb52bc44cf54c5febb1eabf0f525e1e4ad0f25dee184bb262977fae42ac9d1237aa5e1e73887aac9d25deec51062dc20dfe7da1d762dd3a0e63adfe3adee7aadd422e45cb0cb71f6bf0a58c98a2431f414fb5caed2e17e0c1a4bed76890837dae4455725f8eb3d56ea1518b9142c316210efb3fc4bbd54abb1624554625d1550afd1717))))))
(br 78
(br 98
(k 7 15 0x95909054f913445051f281a0d2b022e2695cd612f312b0f1094163e90a229f7b881bec7dc4446607057390f3e44fa1f21445deab27227e321e47120e9f908a0a57057c895c1483a7c4ae0af96190541ceb25c414e29f0f391a0af984abc779057c9190df052ace79583ae070548881cac4ee0a9706f82b9d3eb715e23303739053ecef09bc0e0ae79c8e74150946c73890b9e0a3ee33034f873c9de6b3)
(br 97
(br 122
(k 5 9 0x978296f1f237172468ba0245c4fc860af70559427da9c974a8a7262ab4f92110653cc5530f)
(br 128
(k 6 8 0x2371743c0fb05285f2f70f98391b8b9177b9172567dcd61e7321e3de2e9713d7c87da56a7256af4a8b71fc7da3c9a91b9eabd6727)
(k 7 9 0xf73ec5591f49cf77dc243de6a508ab2d4fb22647deea198850c4c7d88750c5e7af911b7d91f3edee4ad0f1f739508b32a445e72f920e8b89ca449f7ba567b050958790722e8fa1e974f8a713553a5453acc5153f75a3687a7df613e5384bacd5f2145c1f69f87cd5e719)))
(br 91
(br 128
(k 7 11 0x22f3f25f072068d95d7b8b540ceeef13340e32262d31ae2e8da7c45cf282927ae92f28d05a4acc44d2350a32a682ce73178292b22ea1069c9e2eb32069b9ea040ff3d898b58d840d4255c4c5ac6e8224e81cf49ec5ca6c6da604fcdea126c4da05ee206673d918057a847d31cce7b230f795c5c1f4a19cc6e0af9)
(k 7 10 0x22446e6e919391664d11381d5491a368b881a3e819589c91781be5233d82a847f86f1397f9f6063ad03778b33bd053a8ef3fc9090a4bbac77c0c539de7f8699cc97758b3819c44ba06894fc641f2a12260646489b4c9091381c14fa465055388ca849da568dc162ef5))
(k 7 13 0x5794e22efb3fd034fc642bca72cd0243ce63e41bcaf23e7ab3938e73de07010fb39c4b9ceb334d2a3fd031ce77aac49d033cdce1d4f377acc779177d8817f9563bd068784f5df3304acdefb4a96677c9c90a6b0f79a9e3208345c3c59bec77a1eab1fe87b4c77893bfc909023ed2b0f53c65eac1))))
(br 70
(br 158
(br 93
(k 7 14 0x1114547f882bfdeaa903ead44bae4455ce2d4a747e329f12339d72a97fc84528a50f34393f7fc54799ff21538b90fb405cea528c4fce290a9d0217315111529d6414ff8a8a580a1c80a2a759c4f51197fc853e10eff3d5531717252a2a758d30975cc144f91623d6b197f852c6426e333f0dec104f9c58b1573c0c7f87da9cbf8b88abfd2713e52c5e024148aa26bf2467dbfc4fc5d8af9)
(br 95
(k 7 11 0xf749d1511693a36456561ee974553e3dc7349c408a72848745c549780c5c445ee22d2b12e8aa7dff211117b85195e4bc85157f927455550b52ccc602ef0a38991345c89a2f017b917156284a38bc064e1fe8fa7d2b11e3fd1722e8b50c062af9)
(br 97
(k 5 8 0x8fc144155f2b029d2e57bce0e7bc845a9523ad4e3ac7da043ae0a7dc453f17)
(k 7 11 0x718ba07010f38c888abd2ac111348c95a46ef1057b90177ad55622b2b20a3be32202f791a2c41c8a92eff908ff1e715405deb5578ff1d63f92e404f345c5c9f0af938af8a92eef1fe3ad3e415150eb3de0a5995aa54eb90992428b81905445ee4548aa068b7789f15679a56951de7b9fe73a0c7ca566f0f94860e1e6e78aa2d5ec5))))
(br 166
(br 144
(k 7 10 0xbf17f310ff539de29cbf388bf1f5824ac6487898c3de63bc8794e4655ef3839ee256f78284c54e256a0a7d771912e4f95e4154f557fae43dc4fbfd463bcf75592b554185ff19578415191730f4fbfd76c5)
(k 7 12 0x4144a88a9fe9f1337f92aaf080c561ea7829053fc3fc958790f8ac057e415ef2b18a4148cbfd770312962a02404c58aa3240487c644661e7f8a180c557eef0f722a82abd8a20b1f22aff5d9092564253e808c5405771b1769591b116ff80c557ef9))
(br 174
(br 130
(k 6 10 0x10114162a9230cbf1122c8fabb80c5c3fe2688a2b2f0bf29280a9c80a92bb8bc8ca293f17262bae824062b2b04dcff75d55721ce7ba1eab13ea324675abc5f93e454eb57cad8b21)
(k 7 10 0x2ee6262c5c2aef78bc045fa469bc8495a46808ff26e3ce46f745d8b091de40c3dd2f8bbed721f71780c445d97e43de62fdde3bc9088b98bfc097a2d0f3187bcd721ce77ccd27176a344c7fa2ea091198afe0213eff40c5fa6ef9094c3d2b48d1622d5e4ad0f5fbbd8b15))
(br 182
(k 7 14 0xbf1865d97f170c58bc243fcef5fc643ed72a92062fc5fbbd038888b2bcc130c7f9f64bafe329517e2ec5dafe2e2ec40576bf8dbe42fe2e2ee064bcc308525e7ebf14abb8cbd44468a1533f40c0e69bafcbb7ca071b0bb8188dafc62aedf31f1473fca75d88fae5532b0bf2ec5f9769f258bf2ecde2fcbb7fc5e82097999d612f334fceb5dc5c3fce75dc0e33051527c8a9a285fa7c5fbbc618875caa66315)
(br 138
(k 6 9 0x8b88b3bd7e2fdf3011f2c51e63be321e6ef1765fbe58a116bf40cef0ff5d91b5fbe603410a923622dfebf8b91328c80a1ebf77cc48c8eb40cff1febb43c48e8aa0bcd7321)
(k 7 9 0x8baec8ba36bf0bf8b9237cc2481a63110ef2fe362ec95186f71127c92ebf8bc043153e7787faed013bd7e2fc5fbbd034ac6441c57a16f35c93727cf34ac8445d7627cef3e57e057c9c35a5d7eef0ff5dc0e3243c87afc8b9fe4593e54aec7f92e2870f91ae642f5))))))
(br 158
(br 62
(br 124
(k 6 10 0x4fa5c29df60871bd4f1741da6c107f25cc120af753b0c22aa56988abac1e5378fd8c47e2a26e6e1fe473f3dcd350adc575ee45c4c9432b93869a7c69cae2abf)
(br 144
(k 7 11 0x9f0a760bbc5dbfc419e65d8ef1724f8c179c1c2ed72ff8ca5c3cd8213f035989726c9f5b90313e5889f5cbfd76e71073dd823fd623dc10245a0d46ff5cb4c27dee25c8b4ac3d92e8aa7c266b94faedfebf13e25c9f799ee27e0622a5da9c79a4c419e64648b5da5c5da6c34d3f27ebb8ca7dfeb5)
(br 129
(k 7 10 0x972c48fae4465011cf154fad416b07097759f669c5d3e2e423e2b2b27d0173acc5c8b32960213e4392f051022cc65fe14b110818ca03690818ca033f101ae8b24bcc526d031573aec46d3f739a626c912862a4151114226cf269c56ba39c4f94ad30eb82d744fceb4fa02b52c9191ef051d65dc5c80ad502b7)
(br 119
(k 6 11 0x609665b84ce024f9e6b9306329717260a22808c51e6c18ab9c8da4e4e5277f9078a8a3574359ee51a0602b523288a2abf)
(br 139
(br 74
(k 5 6 0x30cbf2cc97232808f430cb380837a5cb316661bae0b5d)
(br 64
(k 7 12 0xeb82ccd1b51c8acac0eb4bae4b57f9f60eb5192eb92d475adc2be9f75ace0b39232f304ba856e28c975c8a726e9f28c45a5c69a3693acd6b0111127f197f9197d84f8a34bae47da9447966b5808b308f1be03153ae0abb)
(k 7 11 0x52aec93a3c9c8878aa2c8da723fe2a9f2024faea27c8b41452c056a414f323669a7f011013cd4a8b1223c8bf508a52ca7e2b710f32ed4a3cc52aed0e1d69f977053cc25d721bd424cc05660b92dcbb4bc0437c145a9314b94af71394fd3382bac2de02798d37fc553f5d)))
(k 6 9 0xe741c46d3e39d77051237391b83c048da4e1170520ab523e39e36bb4f92a17f13446ba0c5236b52cdcf053ce2b2b))))))
(br 46
(br 74
(k 7 11 0x2a47ca03412842be7228e06404f34bc64699f630c8dace0240c609a69fa5c6097ea320eaf8c8f71671b18a59cfd03828f417e61c5e023fc8318625c8b59c04458c1518ff578c14bbce3212ebf091be52246e0295b0e0b4516680812f175fc05424fc30e2eeb07b2ae7f232ce0b5d)
(br 80
(k 7 10 0x47ad475a8c3ee72809e69718a6189706f80c557e8b0917f8910eb5b95f2b82aa439d5620c41a02b51bd6f0320639caf8288d91657c16560af93c65157984592e6f22e93845b0c871ce36bf80acc1ee69caceb1237b9a6a7202419226f5b9273ac3ed2f3f23ef711f82895c7e2aaf6195d15d8bc9c2bc8b95c557ef9)
(k 7 13 0x819de46455c05668f0ef2c97259a4c7988f25deab108cb04eb2cd463ac80a0abb4b845cef40d0629c8f79c64828f30bb8fc152eb90a191f1545927599152cd463ec8f2cd2f015aa042ee0aa91e65d9153e50322d06156ef5c8af1cebb232464e78abcc2dcb30159a94699f6828d31018bbed055397e91)))
(br 90
(k 7 10 0x793cc5b9cf030794589f50bfc5c83dacc8da723acb38182dcf3718aa7d43050eb1a7031358a8eb41e064d51540d1e794f8f32ec83a7c8ba06a1295171911e22a5da64a51ee73c0d162aca5265de4d4838838a841c566e791038383ddc5358a9c53e1ec22cd65f9c445d1b49ee29a9e56701)
(br 74
(k 7 11 0xb30d359c5c3ed4e57b047b9018da4ebf11741dd62fc83abe362a5ee202af93b0c9189f2be6639cd38b8791f679c65823ed231174ae0a918eb3ddf6732a479a03276188fbdc91921b79cc22eb380c9d7f45)
(k 7 10 0x799769b2c4a915e3dcaf61927455015f8a91fe7397e8b1f617f177aacd76991397c9e60fe57a046197e8b80845cac1fcaf4088bafd1701166f38aa84808f320cbb3282ecaf80b9cd33ec809422bcbb8c954405ce698a72dcaf50c5502a5)))))
(br 62
(br 166
(br 119
(k 6 9 0x43cb71467b90f465823ccc148d665ba5c29e328a8f925c8ca8d6ea10147155bc95317c85396f2102dc0d6eb11fe85a8e32b521616a50c2e1ebf)
(br 124
(k 6 8 0xf7304b30a727e4a243073fcf798ad48d9254c56a2d4a1698b5236a182adc47dee8590b49e12142910e69f8d9254ae2abf)
(k 7 12 0x80adc829425a9a64bc1c7dafc5f887ac4bf236878ffae90f9ca2b0513982bdd3e27c232c187a9c939fe82afd2b2b0ff5c8d30a779c3c53a0e5b895a8e8b1625c8615aa7def0592a6213e4bc1c1769f176a787bcc14ec12fd2a5c845946698a75da7d6aff8cc845a9662029f0a38cbfd763d413eb53889fc166e3fd07194056f03)))
(br 174
(br 146
(k 7 11 0x3ec27d6ed32768ba1687afc30cbb878b7698ef485ce424ef3e57f550b716ef769858a0c58a44bb1ee7da7d7e1725fa543de2e9f3bc79a02b37385f9173cd2f5da7e1e7913f3ad3e29cf72de423dc53c8c699462c5165dcfc5389f5bbae2e2ddf20d3758d39fc5c9fb9d670516639d461ec87a025db9cf35390520ab33bc75a7e939eef94787bbe4b33bd2639cf73bd362422c69cc15d67bc5c82c3d3eb5)
(br 122
(k 6 8 0x1131fe5bc5c87a4616f131665bc8e0b390fb2fd331f6f78b85d97f1717eef87cc41165dc4d7e44da62ec5dac61e117599769910359ac60b21)
(k 7 10 0x43c90bfcf31cea0b142d61e2fc5fc3d3e43dde2ece779cc489927166a344e8301081adcbf89a1e44d1721e59cac8b8a71d69f2ce57391fe14e4fc3cff75c85721378b89f2ce57410e75d91744d6e59ce4598b94b8f73fd4695c858a21f2b0b3958c32dcbb2ce2f394560305)))
(k 7 11 0x7bd0458873addee45cef3e57e732267bce417f177d8e780aec7793e44c84afc8ba8d021cd397cad42167e18a809b682166bb3e43e4e64fcb35d9b64b0517634ce75996e34d3e89a0a3bd7e146e72fc81a5e3be2645d47394085fc953941492b4df315)))
(br 166
(br 130
(k 7 11 0xff4fad43e49f5f96227d6a23687aec2acc37baa51325176236f95f967010ff5d9665f827ef75bc9552f521e839ee202af1f6b12cd7e9516622c8ca3e974f89f43c7ca06b73fd7612b25deeab139348831fe9f30abd2a2fcaf40d22c5)
(k 7 12 0x2e45c92a5fc045fbd47a84d94b015c90f2fcfb629445c98a5d986425011865dc3d2e2cdf62030f2c52121280bdd562ecb716ef7254f52e5016990912377c3c43d1b4f92a25c8daed154cc057f411324d9094f8bf5cad47d96a2dcef5293e07fa7d72b590827df6b9588698f327d2eb31deab12e485273792792a12af4a8ef20243d3f7d8b57fa7c809fe8490f257277da557f19))
(br 122
(k 6 9 0x4d53117e2fcd389a1e49c8bbdd0f928b92272343e42790b72ec7bbec4fd3e5dafe2e2ecbf2e61e1765bb4cbf1ee77aae27411764857e45d6616f230b77bc9459c855243c57a458b05)
(br 146
(k 7 12 0xf704f9eeb9315570f1eefb172d3122bf1237b9013dd7e404f7698f7405ce2e4bf23c55b161e39c84a1ebf3ddf6791e63de0226c7ba7d72b50c32dc246867dafce22ec618f75baa5122867dafd2a069a7e2eeb5985da7c739663ad5e9513e57a458b05)
(k 7 10 0x1765988ac157e3dd0526a55e2abf5ac0443d1380855bbcb72262fe8627e62ff26210f3187bcc27d7f018aae42e4bf0af34e4e5face02246f74048ba5690afe0a95079aae2643d6d8483cddeab045bbd5657c3c2069b2be5e0f345aae26e71f2245debf8a88ba574116e57a4490890b9d662472b57a560ac5))))))))))
(br 98
(br 142
(br 124
(br 130
(br 91
(k 7 9 0x9f1e44b8979ecbb4fa04388619c69a19672a12a25769238895b0c8fcce9a424bb2135d92a244494938889103379c69a07732a842667b379c6729d0bb9f9ee1cc97aee362ec638733ba74ca25f552065dcf62a1ee7329aaa88dc26930313f3f9024faee5699)
(k 7 11 0x149535392ba4e56b2509f27ec37b8b324aaf8da730705f98f2f378224bb25d1d3e558c74dc8dd1d0717f1749a8c4b9ee7393e25d7e27cbf3ac73c0c4797e4fbdc46e6e92b1c975987395d4e5ef255586ba2e73c94639cf1b09f8b9ae44d8e1666f73cbd7699))
(br 115
(k 7 11 0x5fad49392b7bacc2046f4c8f3508f34faec1773f13246ad27979a362dc5ba845f9662d33d5d96e9997c549e93da1a362cc4c936b797c0c12f599c60640c2d56f1b2be430711b2fd6a272f713a4bccc97c0ca8c6d6e22d3340d5713)
(br 145
(k 6 11 0xf72fd56c11ae639251772f46d7e991ae6392f3dd5e2bcd710928bdd56f30c357c1c1ee7d5a8eb3dc5d906318eeb52fd324e94341d2e46d43226eb2128dafd42b7)
(k 7 11 0x8992a2b1f44c25675cf414717758998dcbc75a37135b825deec30857b9469f146af04dc1cb2c6e423ae5e0ff1b3ae26b75a91b11b49b0422b1b4988ac6d3ea30a322a9925dd68dadd7e27a5fadca3051bde4a49cf779c2435cb79cc4d5737))))
(br 119
(br 81
(k 6 8 0x89a2eb713249837a132d5ba847990b212bb4f90b243074991b12ebb1412cbad6eb51ee45c8dade1244616bf088a5c90d1e164449fadc2cbde26444f3938f342e6eab)
(br 95
(k 6 10 0x1ec7b9ce9f24a3dd1610aab84c447b81dcf7a4bae1224f093de229791513e852ee369911b3ae122228525deeb7)
(br 123
(k 6 9 0xaf0c925d669f10f4794123dd62648f2464265a7b88aac4b956272977584e9f4f62d475aac3ac7d9ca0e97a084b9f425e72eb919394465ab7)
(k 7 12 0x73a7c2656a41d92275ceb31ceaf0974c9074253ab7079c9e1281aac55893aade65ba0625c3ad2e4cacc73abe0e7904cb9d7610373a65660f6265cf035bcbc39c7d4262213e4bacc73abe0e16a64897a86aac0dceb311684aad320b58d89775c1c4c93a73c0c6496b095bc840c750bcd763acbb31c6397624e0675a8475a069d27e8193f83a22975b9113cc2d60675add5713))))
(br 129
(br 115
(k 7 10 0x292b30995dc6c08fa7a2c995587d265671113e5c93d484b959c1c48497a65662d4a7c4417e7b4316a8f55b044fd3a414f74f8832aa9e98f1313f4bed64acbb494c93d243430faa19c51305f9f89360d256ab7)
(k 7 12 0x156f704cd265e899492ba1bc75976932f29313292f7afadc1568f0b92cd6f3f27d4641e262229f256b727288aadef191021ee63cbd3235c4653d4f956f75188fd0c9f8f795a3e256f747c3ae933f5a8f747e674d1ee8b8b51d7179fce42d6922643dad427502eb23951485492262649da4bacdf2f5bc142649f5d9570f))
(br 99
(k 7 12 0x44e7292adc4556e59a644289f24d46236bf44d8222aa10fa97237055bbd44dd274ce321770f9789d16e5da841bd42a389bcc4d9423055e3cc7b51873acd321ce51ae488afd3e56d2b1325764a2465f040ce5494e9ecde48d070520ea116626e2688b9d6ef7)
(br 89
(k 7 11 0x4cafc2056a485930712746d7ef507d5195e8395673bcc5ba360978396f3f73897adc9ea724bc5c4ba7e4dc38a5e430775c145756e1e69926e9f5a8b716e99039a64a39ba7d921324fc951b24f115f939243117382664b0924f115593944475c1d2ef7)
(br 79
(k 6 12 0x27e8ac6cb70af2de430722e85a1e1ae8bc150f17642a2abf8dbd483a5e45d46f3236888af28c97a4b5d17e445568544820cb5a6a7292adc4fe4b0917e90c44f64e415e9d9ac452e43c4dcde0ef7)
(k 7 11 0x3ad1e4bad44b942bf236799ee284974f5513dc4992f0575adc5b8973ad3279aec182f587897c3dae11aaf8390773846d075ab0cbf2bca3222ab7b89722a839d64bad439cf35092ebb08dbd48dbdd3246d42bf093799155fa8e2e8b)))))))
(br 150
(br 119
(br 136
(k 7 9 0x28c5d946f312f7b91328c89aede68b2424884188b55a054b251663dc2da5d6e46d4628c5fa7c51a95771714a2ad822fc1b53a46aae4e49ca311abf8a889146a522690a3576286bb13e8bd6c899ee46893aecf64fcec486869bc2d2f09)
(br 132
(k 6 9 0x4ec758a3a8e17251763fd5e518af28d0e17685a8d4a2fc975b8758a393a0c44d2f0f2ed56c1266938bb09d2364eab9e85dc5d2726f0b518b731c5594a46aee26f3)
(k 7 12 0x2362dcab2ede628cab2de72272972ad83130a0aad8279c3c2ccc72bde62bca52ad825751751c2c5188bce5255b84e6828ba8e16f121614a55c2e4a0ff46abc7f9ce8598e5da9446aad822ec4bd76ff5b85d93eff1fe5293e5c5392cc2d464f52f16e22d57130b72288b4689f2dc8d5a92755a8de715)))
(br 99
(br 121
(k 6 9 0x2929bc2c295cf1116645d255288a94a8b0e2bb87cbc494de9b846c5e2246612a30a5234529ce124e62278bdc2ed4222a60a7eb7235462ed0b08b60a3445b9d4b13)
(k 7 11 0x2ce4a8f1133e9392ed3f92adc4951f44d1e495135191f177130bb9793b4fc5d6e2828ba8e16f122e44c14a37cbebb0b14a8dc5d462831345d6e2dd174bc8ba5f0f0a34b8a35fc2d82f50b34788989f8bbc4598f652ce546424a387395d744468ef10fa928a38bce56ef7))
(br 89
(k 7 11 0x1e6bb1e61f5e21bdf6a31821f68779851bec928fb438fb51bce4eaf0ab28ceb8491f28c1871778c6c61848b246f97bae0ab721216f1f17651a37172230b78891305ea22ea3305f6bf11179849b05117d8bb82b9c45c4094b251924f84ba1e2ea32564ae4a46d2b4bc9f8b89727426d1fa4a4586b78287128e24647250abae847aae4ef384861cdcfb484739f69389d2449f788fb4bc5e22f7)
(br 79
(br 81
(k 7 11 0x25efb3fd150a5275f7111ee7dc6c13f97b5df6111425124bdad3f7b88cd35117fc84ae8bf23de22fcfb5d87d8debb5292e1f679a4b5d4e47faec979f8ff3ce621f4469c489044576ff9ea4a585ea594d62b17)
(k 7 10 0xd72167db9c4ad76ff156f721e20ab51ea78afe3645cff5d8bf2adee8f22e4fdae27a1867fcf4e3175d92f08d5dc5d0e2bc4fe1288aadeef30579114b8e72d577212fdfe2ec52576ff1ce5dc6c2951547dce7fcac4563649577178283ead49d109ae9e289222970d68dc5c7f95e424e69ccadeeb7))
(k 6 8 0x7b92f6ba8c25e1e6b9cec117e12e43a9576222ff0d675bdc649772f1ea7bb0d6e4548f0f552aecbf1263ed4a1f6c14689322a8d5fa8d1717)))))
(br 158
(br 78
(br 129
(k 7 9 0x24c44532e71e246c9dc1d6a45d077d9ce9f18239c3bcff4f9ce9988aac2e60e3fc46cd29f51982d71328b8e721237c1656464f10de264759be5f05489193c50520a78be4829f2e76b84acdf053c437b9c8d847e0a713dad53eb7)
(br 124
(k 6 10 0x73adc7da2e8985bc4e0b3918283038a8ef183882adc4ede2255f7078f8b78ba7c83921425393c484c9d135b8b760b5c272f749e26141558af7dc9e12f3)
(br 144
(k 6 9 0x9d89f8b9fea31de739aec11de3be127fadc246f7738ab2ccaf27df61deb7648419924fbdde31102467b77add9248c45b9dae1fe9739c4093238bec1f71f88bc53f07)
(k 7 10 0xd7222ab0f384a22af073cccf7888e71f6f18d839e37054247d9ce78c46569f2364e527519073cc27de6b96192f30c6491b8292e9f5bc5c12228d3e79bee3227278bde2247ceb12b4f89b9cbdc5b8c345cb7488f14fc6e0a244445ee9f07d8de55a564ef384acc1e2f71e31b888f327c8889ac9de6ab15d5bb2612ef))))
(br 70
(br 96
(k 7 9 0x3ce12af0e77d9ee5dc841f6d70fb6ba55465dc5c6b837aedcf030ab2ecf38889da225d9e6ab84bbc7395e20639e2aab22aaf4192739cf7093c8c45b9e2aaf7988b9f6a321239e2aaf6b8ef48cfb2128bafc20c718ab9d76f9)
(br 121
(k 6 9 0x46e228a9ee9f21288a2aaf04fad58651852b9c8c887739f69f5dc5c888ab08757c8c57b9e2a24eab84bbc84873a2e2a4247887191838ccdcf15578af3bc15e718ab9d76f9)
(k 7 10 0x207053e45fc548a87f22c8aa7df2bb05dc55de1dea53ad158b9170ef2fd7645daf157ca8c13f0545d7e1868bc15037389f22abf1debb4c9033bc4553f1751c6c4554639e065c8eb25d21618909aef91214fbbd5f072365d95e1eeab28caf1fe8a8af83a7e4228c7daee2e22abb2bd1b156f71922aca39bc25de1327da1239d16ab1fe779ae73aee0711)))
(br 62
(br 79
(br 93
(k 5 8 0x243255fc7c8191190bfc416569091181b9c7d8fb929731722a90a06324e72fe223248dafe12ef)
(k 7 11 0x7b7bb2412afb7bacc78a2e77a7e2cc8bcfdeebf0c95984adee831eec911f7ba36e75b9fc8b0f62e41c4957dace0e277090f6f75ba5c2fce78d9031ff21186739c4819ee8f8391b212f77993320b1b08da060b03105ae87b26e061ed2ef75bad41f32f2333f3d8b52fd1648484c0c8ba42f79d89fcdc9fa42bf8d88bacc8ba42b555445d7e5a9ff3f295f6a3))
(br 89
(k 7 10 0x3c4c90eb37a544fd86488eb64a5c2460a3ad92b712e958b7489e612f174847111e4ba5592f71222ed32176991f63d9269138875a4e7bcac7d9eec94aafc3cd169392b324f37b84acae061e6a52064fe0a995db9c7381ee12bf3c5225d9e624a950f18dc449da2e5b93779c2592ef)
(k 7 11 0x1168b9824dad4455f21e6e70c173c0c799ceef5da947b9d65d8c34b87faa69717620c97cdd36b509b97c14528832ed3222a90ad536e7818c11cebb29490a063acbb8aa2284a5dde0818ef2b3fa6426d06977cadc7f89321c35d26958b83db5c9796ab78181656ebf3c5de0d74cafdf2a3)))
(br 54
(br 91
(br 82
(k 6 9 0x12745426c829be0639dde4dcef50c2ee26eb7cccc829053dd66778e71d7057cc9420cf3206a19ba3240cf924a9f82c249c9413e6464bc9f8c821d76f912e5da7e0b17)
(k 7 11 0x22a20e06931069b0834b9194f841c0c931ee970831c4f65d857c1cf735a7d6a8110542606778f11863ae1297598c917645cde4bc147b9058dafd3e9120a84a2a30c5da7e2e4bc82c5c0bb2978a2a20e3227e9f2929ccbce782ad40e3054fc260641c41c551320e23e838a8bb89b0c759055dc5c9bc25f2a1))
(br 96
(k 6 9 0x26c73abc39d663ccf941c93bec46e0ee757a4c40aac35c41df2af7d8f92edce3dce720684bbd56a5)
(br 121
(k 7 8 0xf75aa7c1ee9f5ab0c778e73bd1647c84cac84be5eeab1ce3be4e16aef8d91124f097bacc7d89f7f852c4445d4af9738e777aec8a8fb39d194f90909593bec8ab9d6648ce777923212fb1695062ae7294849230e2e78aa85f2af)
(br 71
(k 7 11 0x9f1ee84a0ec9222ab15620b1f20b2b4450639daeaf17e30c78a0a81444237058b8953be12c95995e910bf4f9ce8b88bc14e761a0ea115645d863dd065d9ae1ee2fce78da053e27c8b9df0764ad44893e6b87b90977acd92a5)
(k 6 11 0x3bd66910f739d661930922d569511b4adce7b8d7116e7818c977a941ceb94f8255174b93eb56184b89777a444b861a12870fe7b4ab245a84252181a7efb46ce29f598c339c9126e7d92173a7d5f07)))))
(br 74
(k 7 12 0x414f13ecaf1eeab15e51897889823bc7cabe7283047b9d6622d562cca12d4c15f88ab9cc157cac46d7e25d563ec88bdc3acfe3ad2f07598ff45d46c91075a8b55f87ba2c97558e73055e17e930fb7f9ec7d9feab51b5c41d6a5591b0fef7598f73bc5a9927cb5d462d52f11b4251541d2655d04c31e241df6f920e88941445078ab9d5ef3)
(br 76
(k 7 12 0x9739cbf2ac849cebb12b5b8871fc47d175b905aba0d76f91095f84bc25562acd7818b71f6a37c9dc22ab525d7e10679993151cf05256f95b8455cf0355873c1410d1f82942f95da04243073dd8625cd739c73bbd5625d155f81f3174bdf6d7079c2682ef11581915829177cb9d768b0657d91b82a5646cf77993f49c5f9df1b0c382bdd9222af93bc4450540d160f38abe50543b9d76b3)
(k 7 11 0x2ad162ad668f0b7306563bcb379a4c8a8e78188b9de16e599590679ad52630c738ef40d6e35e0eb54ba0425cbb1825b9e6837c884d044bc8c2edf2e7325de494ef1e683458bb25e739153edf2f359a945b92e5d8bf2ed1628c4185d906b540ade0641c10e409171557bcc75884a0e5623c835daddf2a1)))))))
(br 78
(br 130
(br 91
(k 7 10 0x47d1b23644ebb2b2664b8c72e82ed244fd36071944425d3e388c35c89f0f7ad8c7958c975cbeba146264ef491c427cde4bae69b2120e8da5646c4dbdd6646c95bde2e2568da2e9f2368bcfc45e7ea6cbe060f66f0def52568da26e76391b2c33722f4922e8da567123697a566bc4df339)
(br 81
(k 6 10 0x1f69f9ac5c39a071913e7ca920e29f9ac6c27e8927e714f89b87b7dcbd076bc84909f22ac1c6428da329f7b881c651b07b38c85ae1074dce24ed0b8ca266f638a53e44face2f39)
(k 7 10 0x4adf3415246190f35ce727cef351f22d4ef3918639c3393ef706f81b1d6630cc718e4face369904d52e9f40d56578739ef39244819397ba7d661563ed3e61bdc81bfcc7a6c448c98e1865998f398b8d70a18dce5f22cc9cae44a8e25cd364307)))
(br 122
(k 7 10 0x18f132364bca38586bd74aecdc7bc8cf18b84f98655bde1f31206859fe5762e9a87dcd449df687d765e51427d6e1ed8231c9f97d7427d4660cd5ee1467996e60b1e271913e598d70b33e60689ce5463c4fb43cd716a9f8d8ab2d4f10715a9e29f35d6e16eb51ee7faacfb18e8343c5bb5d8321)
(br 136
(k 6 10 0x43cc93c4e71de144677b864bbc8cbdcf62128cbfd0f232f74f91373aac879ee3ddce25c9f578e70514fbdd66fb15e879ce12f0f7d9e23c49f2bc78acdeec3)
(k 7 13 0xd72aa9f81a8c7ba067d86b93f030448d29f7b92f0d29f6bbecff518b545c22dcf031aeff6091b1ce97abcff0b54fa26f71314f98f0f79c648fa361cf3935c639ce4e5ee2ae4ef389be48787f9ee323dcef55855c3e8643cc935c7da7e36232a322e93d6449e6e0f6c18cbdc619de3e5ae63c4de709))))
(br 70
(br 130
(k 7 13 0x17e6b93eb522644df245cc743e9290aec4fd8e8b8c78c8c7254f98a89f18ebb90a8c0d778a549593e18e995dbe6822ec5da664221eaf13e7ca564ae2a21d76bf25681bdc4fa06d722ac7a6c6c46df228e2e8ca2a14d5ca7ca30894f887d34e2af90c1c2ab1515f079082ee6721267031ae4f98e57cae9b11)
(br 138
(br 166
(k 7 11 0xf90ab0c122de6c720e256b52568b79abece950f94598610f45ae58e40c37be478bbd7608b79b1c9bbe55f2f1ae20ef13cd8e176f14ddde1af377ca8c4be1e3fc4c98251bbeaa3063227c87abe0f21087a563051b9bc2c5dbfdde26ea311f6b9764de56c146df2bf)
(br 174
(k 6 9 0x3e516bf1f22fce777aec819134ddf21debf4ddfea31764dcbb0a39bb5df215e910bf5595f2b1cebb77877aec28e06d77fb04578af639463e4c74ac91976ef978f92825dbbc9f899a0b1e26f3)
(k 7 11 0xbf1ea2831379b1c83947030505e6ab899464457eef1e61e7618b89f43ca28af10eaba0bcdde26f6151488d5606951135d93750dae1cebb8d8a30d731e831379be42fe621debf4086bc6c43ddf111dec119287c1ca1a7ef30e76091f4cc99a2f37888ef3fd7e4465f454a9551e65f828d3f3797d15f22ec31d7e3266ea326e256ab2bcbb73a1ec113373a1e304af9bc447399287c1e436d)))
(k 6 11 0x2fd212327c8fb90a8c5f8b52eca313ebfa49f235cc72bcbf18e779f2a3949038c89f3c4fb43e431b0a38ba2698a32f3)))
(br 62
(br 166
(br 130
(br 91
(k 6 9 0x1332ec5196a4bbdc8d8837bcac758977bacc245394ac837bb1c95a3e99895a3e9bad48fccd3e4865f031464b8959fc46e2aa325d3227d6af9)
(k 7 10 0x3dcff04bad58612eb90719fad53e27d8e1ee9f27e9759c1cad8f98f8f90c95aa565e0b54aa229f958879ef2b1864fcfcf992a3c31c9759897acc19d7e4ba7cc75da643dcff35e4235e0635df24bd0b63883a168db1c8da33030bf8d93f92be47ba0e2669fbedfe6390b3ecff41cf737c853ea3))
(br 138
(k 7 9 0x3fd47191de4861e28c7fc86329714a25d6620f214f8c713eef51bc441cb74f883a5c5d936b716e9f9090727cc335d2a20e7f91641cff9fa369f51ad426f0b4f9ea1464fc2dde2329f176ef7f91f4acd718e5192b8da7df2bf)
(k 7 10 0x5fa56fb256f73bc8789f43d7e2949da5641d0f9f90faea7deef10bf35c6ba0e7ba7df62222c6b583a7c41d3ea378c8449c93a8d7e78893afc48478bdd3f075abe43c60631cbf858bf8785f9470b0b551c0e5216ef72cc17f0baeb1c7bc0e32f5)))
(br 174
(br 146
(br 81
(k 6 9 0x8bbe50b2167b885a7d557cafc7bc64898a58b9177bbc445cf96b8f71ee9fc5d3efb0bf35df61f69da7c7b7b8f745dd631c49afcb722e4edee9f35df305)
(k 7 10 0x1093ecf720a7ba3c7bbcc849f231e0a42cf7176bf3245d9ef0559a643dc5aa0af95b89fb9c79bdd669b039de6f7598991f682b9cef5d83dcf7050f979bc43ccf27b982e7638899eee71ce7cc156ea522e848bb82a164fdf62fd058790914b0f147ada7f1915b4ad3b4793b27f2b5bc15ee9f))
(br 130
(k 6 9 0x2452b63acc37a26bb1ae7b8931f26f1193794a9f8b8b52fc5f9ee217374645dc4d8e6f97a8c8ca420998ba27414644f9362566f31d33219786f0eb8b84bcfe26670b98c89f95bde72b7)
(k 7 10 0x2d4bf0d72edfe35df235d2b2edce2d47c8a37fafe86c10bf518bf4c8a32e86b8ff40cef5db9d4b2f1194a89f2ccb51cea5978b72ec22ce752b1e2646546f305fa7cd722685ce5462fd131fe8ba06466266709cd6d2b8cbdd6e1765f96a7dc845d96a2dc99132a35fc5414b418b9fe8585998ea397c658216663c645ac55e6f5)))
(br 130
(k 7 11 0x4a88dbe533411660e29f83897a76388bb426229f26d6e4bc9320eb722238a7d462cc63947151665ba5c4fd2f8fa56a1aed33210b79f94a2a31754d3f4f92b45d3f408731518b8b306f36a7e7ef14a89f0f759941838b7759ccf11325188ba1f5b4fd3ebb908a32dc9f256a389f28c22682a1ade4250d47849cc46d3e51bc5f325)
(k 7 12 0x3dde2a520413eb51f6b38489f28c7bacc3bd1751a95e2950599769927ca3779ee0a359a0e9f7d9e32107bce5ce1cd7e28de21ee4e56e9b28c484bf8d90911f1b4fd4616e617ba7d6af9039d665aa547ca8c39d6e3e547130a3445e27f885c95317793f09f51cddf2bfbe8e712b3ccbb739e2b32d478a8cba41c8f28c859f2f32164fa5f0f11b4fdf2988f99cb9d4b15))))
(br 166
(br 54
(br 130
(k 7 10 0x15652bdcff0c327d6a24c4ba7d5e0f74fc843c44bbed3e64cfd67071f23e63e8889f0814f926b51355fb0e3609f5fc6c558bf2ad3b4fbdc5598e3c4bb4fc3e4a8f20e8fa561f22ed3e8918e81a4495a3e6f9989f2eca50f763a56919288fa36f9237031f22068f11b35cfcbb4fa056a4ac27ef73ad22b30bb8f91f46d2b44be586b7)
(br 95
(k 6 10 0xf93dc3e55e30c9350892a6af13d48abe47a9ee859f6854fc6c578ff3ed0f49956c105a8d750be62ab7)
(br 123
(k 6 9 0x3ed562cd86c914af11f7191f227e32b523687852956c12de32f505b93e8309f42a4eab8c89516f3091942a7d6a2d4b31e6b72ac21491288b52acce9f16ea1a95e325)
(k 7 9 0xf38cc3c21ef341d1649cd70af4993f075ac542889f2be32788bb2dc83acd9222abb13eaf30c61add422dc3bd035ba845b91926f1540a7c43c674fa556b2f1f61f655b048c992206bb78add123c49f2323bcb778aad0a16e9727c4d92e4fa156a15e55c6460a0eb516655b252b21))))
(br 130
(k 7 12 0x1f69712f42cf947ad4256f735d164fc8f579071f2b74b8b740cb31568b51a24266b78f8b72ee3635c5aade0663a845b8bb59a942adee1bdae2acbb2de0622abf1066b8419fe56b716ebb7c9494ac25d86c925ebb598b71ae47d76f963a64186f792897c6525518ab20eaf28e2a35c95afc7f31c10655c94c347abc2fd923edaea32a8bf1fe6725c55986f70ff51a3681b5c8787b30d926bc1d6a95)
(br 138
(k 7 12 0x3c478a1e465415596a1870f4652e4cc845996e2dd762cd923254a1de7cadc77aecc72bc579ae3e4f3639de8b50cbc3d58e06785c3cbb7788916ea1265f2bf16a22499598a1464f1638ef1e681b5c5ac1d16a30ef7f9e63fc5798ef38c84ac8b79abc879aebf093a0eaf79b0d4241c77cac7fa0f0f0ef276af93a0ef335d6a3cc5fbfd9295)
(k 7 11 0xa12d48d8c3888f387bc43ccff1af035a8853cca37d8fb3ccf761c6464828d7e57becf30895194a43c55bcd2af78c8af28c5f8bb1e69557bec5f95e83ad5f2484909eeab20e31cef3e50aa310743e5ea578c943ecb58d91b0f1459f65aca616878bf3dc45b1c1fed751c0e32f5))))
(br 121
(k 7 11 0x10915e87c64958c78cc547da1649e3214a4fc94f58784fa2cc331c63acc5093e0f32552aec92a32af8acbc93a1e3e487bbd761eab71265d8f139d16a563c4c2bcab2ccada7e320a578c4d091570f13650d4a59c664af7)
(br 96
(k 6 8 0x113424294ab7b92b35cbb7fc641ee9b5aa120ab5fbec5591752bde332509b908ff16e63c4c3fd3655bdc48afc52cbe32f5)
(k 7 12 0xf90a58991314b2f87bc444dce878e71d72f45e32f704fc5e7e758a52ac52a7dee13f3f22eeb87c1440e4214189aecff1cf0397881c64909032be5f1544c909ee4ae5f177a92b48c959099bc6444c84293191d62ed8e81c4eea38915b0cbc3de329186720663cfe261f24dd3ea52462f398291713652c4c75c244d94a8ba1245d2b27e32f70c7898bb8b87cc5dd626ca52569f7bc164ab7))))))))))
(br 122
(br 96
(br 78
(br 135
(k 6 11 0xd71ae851727da5c25d87170d71ae22efb4bb0c61a9e4230ca79aa543ccf63cd4355bbc2d6166988ecbd4e0b53ed369721ca755c0c7984594f2f6990b22e61d0c85bcd2ec7)
(br 125
(k 5 6 0x14af322e14ef390bfc4bd66818b330e2ef71034b62e40e321bc9fc5d2f3fe42d7)
(k 7 13 0x77a9cc322e89b1c7f830e7279c851d89a163fc31d630b0f363c4e5a1d4d747435dfe7b0c73fd16b111ec318e5cc2e32971de49dfe7b8a706f8f8a77fd043fd4f1981aac7ba4e42c7c8ab90bfe723dd0625ca72dde608f81adc81bde3a45c93c2c465217f86d146815bc0daeb516e6386ba4cab1f24fd1f46e3ab718e4756f2f8188ed0497b5e16173392448190390b5dfed3)))
(br 62
(br 142
(k 7 11 0xbf1ae9b1214bdae5f9ee92acc2069b24dae43d8e2cc63a4244d1b7ca4d7eb1102378bf206d731d26a30b517e5ac5df223669be46992ec789847a3e830975a9a71381adc2de06465022d50f4bc56e1ef3908bf34c89c8df2a7)
(br 150
(k 7 9 0x5bafc77acc7c9de42c85b5cef598ff09763c4d6e9b17e35cb72fdf259889afd0f63ac4598b31e6818b8f31e70b638b73fd0b7791b42c799af177ca8c6b8b71a6d77c8a31e6972edde34c69c2c97c3c4bc4d8ea5)
(br 158
(k 6 9 0x151929ee35cbf8d853946d72ee42fb12b49e2e48d41779f229cb70f391a5c5bb4c5dafe43131215b9ae7d9a7031de2dc799aea57c8ef2dcd75a87cadcd76982dd226bbe57f15)
(br 166
(k 7 10 0xc70f342e1eef236858b187c0c31e4e31c85bbe1f2514e49c24cc39fbdd6625ea52c50b638bb42d0f778419deb10b729dee51bfc5a92e589470b81c64698ef8786baccf913653ad65e14a970c2d318e5994f19186b54a90b20c5b9aeb51aed351885b1c5dbbc6bbe57f15)
(br 140
(k 7 11 0x28eef059bde7e2544aacd7e77c8c5f8bb2b85d9f7474fd624fd86206bb3ee83170b721d412289b2ecae54d4150d3f3d8f712b271af0358bfc7798e3fcef81c2c459f6958f722c6ba8e2e324b72fc5b97ea37790b6387bbed672f)
(k 7 9 0x63c9c2fd767992f2fc97a567dbdd93171f67ba2685c945d8a33ccbb7d8b735c2de5ed33ee062dc5bad42dca32edfed328e5dafe27210b33be824aca0bcc90b5d6a504899ff55216d72ed7e42c6bcbda715))))))
(br 142
(k 7 11 0xf30f61b1c6187bc0d32b711e126c75fac444e065b97e265eeab08f35d0245c49a5e90a2f0f4587b3cc5f898bce1e9330d8ea709729cd78785fa5c5f9ae47a8ca70a36b82ca4d7e43d4e8b8b85fc2d662fc5b88da4d7e597c847bdc97a9cd713647ade06b5)
(br 150
(k 6 10 0x35c55a3c2ad5e779ae9b17e598da930b9499462cd2e811177c857946ef162f908b6987337b1c3e4c73be5e31e266d478ff35c5dbbcc74d8878975dbbc8592f87b1d72a5)
(br 54
(k 7 11 0x28f255fc9c324fb97859b24fb7b97f1724b131a67d8b32be821af031de5b97f135ac843bcbf11ef755849ad5360fb42d26af0f72fd261f6f749d92b34a8d31de5b98e31cd347c4d2f11e49a867da2ef752c642d51b81835d6b2f24ebf8584ad045296b31878a52fc5a86f3bd033ed4af7037a958e3dd661ee93578b35fa56334d16a52855bbcb72fe261aed33ec7796e6bad6073d)
(br 158
(k 6 9 0x242164f3498bf242b34c91748c9ba47154097406b559a6f98a87cc7c778815b9af15818b53246b94efb8ba94818af166a72fcd78a8bf16261becc92962e16a699f7211ae35da65f96a64c54ba95)
(k 7 11 0xc915618ed73ed4f1906b9f7194554e5ca9414a51a5c879aed32fc5394659b262a28c6b47c93acc5797e59a2ca721ec30bf3de7e24e7babe5681bee32952060a72fdde8509728ca79fa04939ee126af959de24e06958c92f2fc19d5e4b94e5f87b4bcc36ba562ab5)))))))
(br 91
(br 78
(br 105
(k 6 9 0x10547c27e427cbfc90a3e4fd1f8ec0c5498e285f3132261fe899f4b5ad88fc150344c59c76760fa54bdd130b62d47d25c0e572f20a4151d9f913909052271d7c8f123e6bc1532142f91426bc0d6b1b)
(k 7 10 0x82a5a8ebe482a26973e91322e44e3a2728ea5b1b7ca847ba064ad0344e721473945e370537b1c47d5e12f13273056384765f5b48c91c05137b88ccfd17226f92d4f10c72a67e7c8a927c9cacd722cca99ec1636c3))
(br 62
(br 105
(k 7 11 0x47d1b22a8f92f89897cf636a9035d3f1b82a262cca97bcac7f89cbfc91c4d0554c8424aa9295017b85494b058d8a915d97a3aa129626c72b625e7b4ae2631c96d3ca5226a12644793eb58dbe43e47b899053e67a27f138e88ebdc476565063f05a688ea273b14e29cb625cae5e11347ad63703)
(br 141
(k 7 11 0x9f3e4909f2b109f3bc7c9139ba0ac7a789b9df2d4f62e27e2c50563cdc5dc047cc4d86a11524e5370ff3f3dd3e2a44162e9f11d96bbd76b50732ee0a59889a7ea1638b313d82a7e2e44dde5454d8190522e44ddf2d1059f9de8bcf552c910554a422cd158b91377847cb42c65a911135087358c75f2bf)
(br 123
(k 6 9 0x2cca9095d752d508a120e0ac702a64b3f82a8e8eafc31cef23e8ec0cf631cef2629ea5a8ec5c8ea27039d829e9a6f29a8310a266ba54c8e56c9)
(br 150
(k 6 9 0x8ec1513226bf30c8997f270ef3e56a54a8c8ba021675b4ad1f828971424ba8e26c7044c962e2470144c589932522e8354828497a7a3e1bc979fc4d8e242ff23a12ea19c8a592c4ddebb)
(k 7 10 0xc72ec5f992324bfb1c9c2ee0a5a9930318e5d854aecc78a8bb9382777544e32a108fd35770511d97a2625f1d82b260667089afd2e226a1325056388ea8447626bf5191548464a32638c954c4d055d8899631923b051194760a89b26073f)))))
(br 90
(br 54
(k 7 11 0x979037b92b1771723a17d770314a40ca99f8d3164bb7cc6e0a46cc90c954b4c54aee268f0bb7c9de81a6c979ee3dc49c6c81aee0a3dc8e87f95b4c24f39aea7a96aee26a11ee27eb62a4ef1ee9f9d88b9dea135c478d39fa7e36bf)
(br 142
(k 7 11 0x859f9ec34c8f8bb8bcfc90c6c8d9a70329a98a7ef742a7c4b8975084b97681cfc5fa2b1b3dd0aef08f236bf2065190e2a46cf70a19fc0cf62fd2e811055da3623da61a68f07f8dafd321a68f08f8dafd024a5391139c99430e7e8d91369a1440e9a415139c97542f9)
(k 6 9 0x34c82a5f1b1ae810818abbc2049ba862a1dea18dbe422a9f24e8da06774c852a0c52a3d523bc9f9ee8d9de81a04bb3d0ef5087ca3c7ca85032d)))
(br 82
(k 7 10 0x40cf134c9f9a71324a495178cbdc91a328b830bde4b0520677882c958e232f7081c7e8213f1b92c14db4d24e7ba069b8af3dd1b918f746e0a11b82acc8aa0a44c7ba7f0592aa4f911e4194e1ae8f20d330369cf48a897b1e263c4599de225f2ab1f263c147b90554829a3d8e599f2d39282449f7892e1b542c70de2c50650aee2f2d)
(k 7 11 0x8ab2519099818a14fc54c8def051625098646c97c55de2368aa84a7818a1415f21922fd4282a641431b82b0cdb4d2263c50526d723e5622fca325c4bae47c9434bac4aeaa25448aa18b84f902414d37ca854e2ec44d42c7082b1cf950c6c5c942f761846df3053c4bf1ee1ef315262e46cf777898a928981b244091336897a26d37ca85331d)))))
(br 121
(br 99
(br 135
(k 7 10 0x4947d2624f91ec30fa4a9621e492aa4af0fab13989d2a4b924a952c5870b1155785765e469754a14a5923a8aa85721192e90aa50ba9758a2c21c95548529643cd0d724b4a7a4e9fa4c96a4aa5589ec54896a6ac3235421f5135289729562bb)
(k 7 11 0x44d0b26a9ca3b1b22e11eb18589fa3e264bd1725f0126e4de5e58c2c1b67e30e2a4fd2e52c4d432d0b34a91a28c449665762b2f1418ac4d4225d47589312cc89a5d3a29b2f24a51e2f0b16246c4d4b1911b4a92d5184ae2a2a6374d4b65e2a42ba6f5292ab328e1622a8d07d5488f52cb626c9))
(br 93
(br 119
(k 7 10 0x49c3e4978b89ec55217f84bcfc36c9e26b5113508ab12e44d1e8d5a88ba8d1352cb499a4e2d64228e8d296263fd631922e282478b5143414bcb626c913f51c5d46932132264fa1751b41476261ec9726292a95630f)
(k 7 10 0x14af91f31f0b15485ca5ca72a49aa7e430f0975884392e8d5c94e1194b677214f91321e7da5b2154bfc11346aa51e2c4a14051310a5291ab94b8a547414a8baea42549f47d9523ed0f45a354e2327da1e1427196bfc9690f42a953f17))
(k 7 11 0x25af94fe1646d3f7d88c93f5a9f68129c7da5e2e4cc2a4b35aa329b8a97dc6dae0fb97a749512e275132566aa913f4553e12a8d16b9fae45067efb4b91553c844550253840c2c2c5219fbed2f1787b0c53811b1545a9cc38b89544cff29c46d154a8c39791727f1551b5d5249c45c3c8986d4b61eab77927097c567e9393f8da16d723685bbd66c9)))
(br 81
(br 151
(br 100
(k 6 7 0x53a346ba0629e2eb511a11ac710b46c5e2a1f68d4d4c73dafc7b95d2e90b3dc4f8df17968269e4991ae53a056a133170bf31cf62fcc7379752ab3)
(br 95
(k 7 10 0x2d4456026b9747d27ea48f71d15242cff8a88081562f15509bc2bbfdf222a93be4a914e93bbcc73da3424b0b45c3beb3153fcfa5c91722e46d2d8589fa5b1735e2b591155991b455f28124235d0b8abfd6a9f)
(k 7 9 0x11d35c9b91d7b8fb3fdae9f0f752a3ab91f22ccde2c5e20f94e8b325af93ea1d42113549f49d1529f6985d13e3da04589bd1a0fa35d1a4b47d29a96c04df050954888d1f53e6bbc48d87d898b92548b4947d85b4d4ac7)))
(br 141
(k 7 11 0x4e4c94747d92b1c7c82560b2520a9b9f58e2fdee16ac91665ab4c8aafdae9f0ef3e47cc9d7e3bd8f0b0508d752967056382960a2951a5aa7c788f92ce0a6f13efb5d82d51e4ac544aa948913e27e5a8eacd921f48d23a2b2c9858c95653f152161f53eb323a3e85752450c749946be57f17)
(k 7 11 0x325ee49ddeab113638b931def3b04fe5a4a89f9bd3a2946f3ed058f0b1ae22a3db5e4244df24857240d922945d16b2d13e7d5dbfc05fc153e2958f3b7b9197d877aae2606f2cd7f27025592bf93b1cef858c91924fa2ab51053ed7664a945d9926b827d66c90fb4faec4fb5d4b2d17e789923e56b1d0b32960a27de213f5993f7c8d78aa7d7e1666f27c3ed3ea55d9f62f25)))
(br 141
(br 76
(br 95
(k 7 12 0x10e61aa47da2cbb08bad5164f953311165d93527b6127b0120b49293219f8ef27ca6aa6626d2629389f9a9233dcd7908f124ea10faa92edde7b2166193e42c2860323778a922c48cdabb8bc5413f314551a23454a2a9f4069a45d158e89f0989bc8746c5d76f91ae45d0548c5d0de4d9e86b94d5264e6f8e92724f151926ba033d4a878a2a911923267aa922e77aecfab3)
(k 7 12 0xf914997a02b312187a7c4d8979ed6625521167054fb5c1349ea549b6b88ea7aef03ee5f3d4393ef704bd3f3d8734fc167a8eb5d66c913e779ae43c14b3d7d8449fc8f828a987b5c5887d82a7a9f8baec3260a2866e0b3b699c7f2edf61365092a6d2261e3ec5dc1444c3d5e21e4fc8444c5c64901578fb4facdee1234c62e90ad4bb246a92cdaec3))
(br 71
(br 97
(k 6 8 0x1667cafc4fc3c11ac95d9052556a284b15fc5c4e85fad53e4fd154ab5c2c6322849f9be0a648bb2c61ec7)
(br 90
(k 6 8 0x1f26bafc7b8bfa3a4c3e57f0b176698f95f87cafe8e7b8bf27ed36ba7c3dc338e69f5989f5d880a4c599f28aa7d7f17)
(k 7 10 0x1ccef22e29a957dbdc4143daa487ac4fa08582a94968fa1f592a920ab19284a952c943ca49257c9665252554c162ec70c713587d1d3e2344390521d1aa910546a847cac62ebb18e4d44f88d1f4f73f54851df642e4a955987d07d4b5632510efb7c84aacc11b314f6024f52aa10da3e90146aa44a85dcb51d7cac62ebf)))
(br 95
(k 6 10 0xf70f35e9a9502351d61a2c2362a878b8459bc3dd163e9ec8777a841928d3d9860c977d350ea90bb12645cfcda27e77a6b4d1af1d3d8d73bc8ec5e2a9f)
(k 7 9 0x12a27f0569a7d6ad70a52c4a96b89aa434745d3ebb26e225f6254a12261e2742866aa90a93fc5c9f7b8950f79b87f7da7c5361e7daa5aec303ec154a50827d927d5489510543d16a15884751b0f14f47d4b0534ca15c850c64c91423d8a17cc144f8b94d942988a92e4a1a6c3d86c7))))
(br 76
(br 151
(br 95
(k 6 11 0x9f9f5521347d4f9ec5496c324f61ee1e7f08d2426d549f242d66af08ec9d157c887a2a85a3c36a1c7b54887bec439ae7b4f91559b4c8ea2e9191d90835e42852a61e1ec9f9b5e221c87c5e2a8b)
(k 7 10 0x4acf92ccceaf15242d66d70f92ccce485ae0f68f26c81acdee1f28a99d2a9f1361a72714e77c0c43a3e3ee2e8ebdd66c9115578a90be54a2c1fd2a23491a629d54a9c54abc19ca79f8a79885092ab53262a9f878b59922ce47051370f2428b94d87bedeec3))
(br 62
(k 6 7 0x9faa61e0caa97bb0c33867548a93f88522e82aa5ee42d2369afc4fe462fe2e35c5fc5d662430f193174f887c5ddebb)
(br 54
(k 7 10 0x10f21e9f166137474fbdc82a42d71e243caf09587b5c9fa428bbdd6ac30ab3c50f77a2e43c59c15aebb13545de221e95828618970f2624792759c044ec3d90dee699169f24685a2ed728e45cd791aed6abf)
(k 7 11 0x7bc5d1530cc924659a9a3dd172ce0ab50a9699175da942bcbf35cbb17e77a2f15202186f72ee2eb35a829e2e77966bb52882aec7791559986c92d69a5d0f76197621e93d257e21e22c9f7bd24811ecb33e56b1d))))
(br 82
(k 6 9 0x27c21f2f7b90b6baa48b8859f645e7ab393845aae1e152d769b241ce5a22f0544c97c3de21527d07d54cb59223f0512b97c3d1310f368fa1b4a996c2da6c7)
(k 7 12 0xab8a885c9d66950c94a8c7102bf368c720abb0f16397e9f17e8116642c97c3cf6c93eaa47c8bf31c7b98eb33e52a2163c61ec70a987cc431cbb2a4f73f0c73de0a3dc8baedf6b325af93eac427c95879ee09f36c5e623ec618f722c87b4cbb4f9b41f5527b9f89f21e6bcacef09f5f89f5dc5e2a47cef09f5dc5c8ba5e5fc9c4fbdd662bc8baecd3080a4d7e69c9df2b5))))))))
(br 90
(br 146
(br 62
(br 124
(k 7 11 0x9194a27ee73dd26a7256758591ee83478831ef1d4dadc7983fa6dce5b839e36b14788f41cb713742bdd3ec3049a3dee20e519bca522e83a4d4e26c47966a514647a4dce0a38db9cf74f89f3ac418b24fa3d6ed312a20d2624e8d906b15b84aac45baa51e2131d518eb1cf1b3dc698ad9ce364bdd6b7236474218df638ba1684a8d3ebf)
(br 119
(k 7 10 0xf31370712a49de61d693cbc8d9d69547acc549d6b710742d2a45ce75387ba6d6ec11165b8a349885a8c8593b51e12eb4fafc28dce1470128e73c253e25f015b828d3f150ae7393eb30a745d0f4f90973a95e6bb)
(br 144
(k 7 11 0x2fc79a9c5ba8c3054e3cc459a6e707b79a9d9239c79bdd86951ae41dce378a38ded728e37b9d860b37998234cf6d720ee76496e9b1e62cdce41cf73cc3d9830f5396e43d7e9316628d0f7891728df61a66ba8c82addee39c1cc857d91b78b2445a367d9eec3838f726e7d9cea31727db0c87aede69f)
(br 139
(br 74
(k 6 10 0x3acb32fd1e51a4cc3236838b378a2a75a7c499923cd0723d865d0a727e0e237071eeb33ad1e16675a7d4705)
(br 84
(k 5 7 0x2dc5f94679a2c529625ba3c2de0a34c8d9f6a39b91541ceb2961620e75c15929f)
(k 7 12 0x2947ba4c23d4a3dd4e24d463683054eb114e2ba163cca323dcea50c15397e93aea2c1cc5da3c608f779a2d4e13c6f23cbf51a042ee0a7b8a8c167a1515857e8517e8f1eeb7368bb0eb4796e2dd77052fcf70b35f87dacd76a340859c1482bc4324bb34ca37dcfd15176295f679c3c4c4e259bdc3249e7b8d33dd6e51baeba9f)))
(br 149
(k 7 9 0xa523c7ba4c798f742cf320ab747aa422ae71e6d7598739e6c91eec1538859ecc148cc3182935fa545f810b059fbedae42c8dc15ce0759de0a539ce8f8788c9e2548eb428eb5bafc28f1dae9525bb4dee9f)
(k 6 9 0x5dbcdcf011ce27d7efb1cf0510130893939e2f70f327e7a24c7ba7cda3ac7dbdc8b28d0224e78b24c31929f4ac1c699765397e35de61e6d761887a0f4d1e73710782b253e0c947c1447c056ea9))))))
(br 142
(br 92
(k 4 6 0xa3136182f749acc80a167b92f28cf779a0e9f)
(br 56
(k 7 12 0x4c5073ad861b5768f262bf102a3116a70f6838bf75887cbd052c469bdc758f12ee7ebf36a7c44d5641d4e1b487bad763ac3ae13431324fcc57eef18649d562ed3e23c73a8c7595e848bb9fa367ba7d0239d0141d2f176739a6a32baa48d39cc14849e24050993afc4254993bdd32b3)
(k 6 9 0x3ad1b4794673069accf947c9c599275392747a045189f69a142fd3253875aaca726223dd6bb1314cafdde4bcf75985391ef71274cafdf265)))
(br 150
(k 7 12 0x24c77a6c59a3c0da8f17e3251eef1461b51e39cef1cebb2cacc5fbe4f223cb3408b717e4797435cf72fd1e6d54c049c9178a855acc39d0b55bbd1e2ccef4d8eb2cc2ed6e2fc7d9e6bb409b53e71146b9)
(br 158
(br 46
(br 74
(k 7 10 0x3ec7b9ce8f95891966991edae3ecd708b4cace02bf25e58858b5cf641484b5c23d670173b4c1edae22f077383dcfcef55893a0eef1e6d71464588f69b9d663bc84becf309f9edf70753b241fcaf7d8d7809ee15efb237013ad1e116d71d68f2be0e0fed713f45b9cf71ce83abde6c3)
(k 7 10 0x2e4b30f33ecbf152d71072cace0220e2ede6a738a2c4057e324bb0e30159a645990208b53b24c32ec7997609639c1d92b3176ef388992948aa04759415dbbc204e21cc81294b2b30f657cfb97883c9c8bc551ba0aa6028f))
(br 54
(br 74
(k 7 10 0x126d3090a46d73db0c09fcd5ce7b61bcc3ad3e1aeab1ee9f6991b49ceb61a3c58b0484a0a425f69c8fb2fc51d177db4d3e7990739c95abcf70f749d1b599f6bf1f61ec9f39d66d38092f5350520b17202839a6a6a0b4713f82a033513f7ba3669c8dae99)
(k 7 11 0x166a50bb4d8bf17e73acd39166f32ed32425074145f977350bb47adc8497622efb3dc39c257e814f9c427efb4f9de26c9f6b85dbcc4f9162bce299598829bc810795991b8bb0c559ce4fb4d1e26b3f35c0f76138acc1bc4f9c566454938e661ace2e8f5fc0414af74d8f741d3eb9))
(k 7 13 0x1ecab598c9575354f8f70bb52a4649d67354cc04799ce2662e264589ce8f778739ee7b193073ad3e20282aac9aa7ca4a423c5272ee6a99599c42867d9672b35c6b86f1ed67014c87ba36b3454eb4f8b11ee7d87b0de3dace0299699821cef320ed7077578fe990f324f01599d68f305860d727d06304a327cfe07359c1c698f18d95f93b5ce73d964829e43ccce27ce707b9f93ed7519a59295)))
(br 166
(br 54
(k 7 12 0xf726c35d7e3dcbb35d6677a647d8f143cfb909621d6b78284f3c4d37b90943cf71f625d1c7baa62ed3f35c9dbddf6812127badd7e9f035de7212fcf74fae42ccab30dee77842cfb939ef2b12661c3c7dbcd5e41c3ed0af721e23deed34f8859f72b23e479f70f11b7c947758851cdf623dee9f5f890a149aa4693c2484a42fb3cdae95)
(k 6 11 0x8f28c216bf77878b5cbb59a6449ae41a6af2fdf27787c9f6bf3bcf795875a3cfb0f6bf1077d9eec3879073dde620e79a9cef648c320e46d3f424f6fb3cdae95))
(k 7 13 0x39cd723c5991e3cd86f70d72cd32bf0ef08b8b9debf2161eed782acd321eeb33bd3621e85d947d9ee3ecf78b8bf87cd475a8e408eb5bc153e7109f1ee93c056622dae27d1e3ac7397e6b90f47c049f9d6fb21e809aef73cd861ee3dd2780acc4fe02d724e6b9ce7ba3da6126f760a54116d72bc7ba7de6b9))))))
(br 142
(br 92
(k 7 11 0x1de9b22e819de3bd563dca68e220281484fb1b13d73a1613ae781ce53ea314e485034993f07b81b9d3e07d429664fbdd870704f52e51d0d5617d0f498b315649c0deec114e4b889c3cf712187a9caf27ed74588b25cab24c49bdd66226972adde4bc8790743e7243ce32128ca688138bdd3ef3)
(br 80
(br 97
(k 7 11 0x9712ebf12e4057675a3c43cf79a87b9d7494063627b1525de683a2c8d88ac6d0780835cf5e616e9ea5f17758f346d077ba7c5f893c065e1ee71404759ef498385d4bc2ebdde6b322e5f91f46e0a23642c14f711b5bafe6e3cd074193f41c5dce45fc6e2623cbf1ee5fa6602f9)
(br 95
(k 7 9 0x3acef04cc8d2775be47c9df4d1195260a0ef75adc2be2a2ce4e99808b70f19fa2a93a65f32f1e280893989018a8f71ef3d1ee75d245d8e64dd0b014f898a9280a6566515414c45d90b4977851a4cb753422aefa1a65f31b)
(br 105
(k 6 9 0x44c819137ccbc3e5ce2073d1f2b14fc6c40cf9738b33d847be527071073dc4fbae2e41c3e9ec988839ea92899b60641cf708dcfd393f91f1314e2143e9fc8f89cbdf2b7)
(k 7 11 0x8bbbcd70f97792380b9d332f20287891c05ae14658c5dde14749146ef73c6c589020a380b9df21bd6628cb17793d4fbcc8086d25ceb8b84067f5d5244b9d6811624195d8993fa49b6060da75c0c3ad02a30eb80cbc4bdd71377812e0a899b4416da5d2266505d5190397a273104ccbcca3bc1dd1f2f2ec0451a261029927e8597d55f2b7))))
(br 128
(br 121
(k 5 7 0x23c9727cf912797acc7c92f49d66f722e23c7914f2f07d40a8dde45d2f26566bb)
(br 131
(k 6 8 0x40a8c47c6c53bbc4f946539370311e524e24cacc46d2738a2e3dd277cb0c3dd277c8a726e0626566d3)
(k 7 12 0x3bd030ef81a2ea322f05038afd022fd3e40c9f07140acd9213e850fa26d0af90a72fd3e13f5da9caf47a056e204779ae7ba6e91cd42ee7e1ee4f491ce40d362bc8aa2d7e654ccbc0fab7778102b75d9866f18644d055bd7cd347845cf74f9c4779ee995988aa7ca32cc13f4f69c0dae14647a04468732ed3e711de23cd74fa1498a923bcf932a657f1b)))
(br 140
(br 62
(k 6 10 0xf31d6272eb5b8f76093f0a7a9ce60e41cc179c5c8b9ee6089f4dca714ef7838f779acc102a760a0e26c83bad6f0325e1eeb383881798bf2ed6eef)
(k 7 11 0x5da5c759ee79a7c3de92b31435bc0c4bd6e79bbc9c96e79853bae0e14d7badcf341d3e3049cadc5b93f0781881ce52f13e7bc1cf359db43dcf309f75c1d664e4b74242dd1e53c1cf7176f38b92f2dcf341dde305071361b51eb781cf43ad438187bacc5bc0c4dbbe0e25cef1767bacde665))
(k 7 10 0xbf28c29d6707089c863613f2183bdc42d46839075bbbc27ce75190769992073a1e594992164a9d8223ec1242c934c0f659538c94db9d6f031865f88bb4d462271b3dc23d26d38391309cbad4ed32fd6ef9)))))
(br 150
(br 96
(k 6 9 0x6b8bf35c977f8d71f6bf8b8f33ed662acb7166f31463ccc94d97eff15e5f9393cd2f0b77c645797e6b8a312f217f91525c55bfddeb9)
(br 121
(k 7 11 0x8ba5c89c547bbe445e127c9093e5debb12e22e9735d164548baed3e09d9f49da352e4792f50aedde24eaf12e51b5cef24ef759c6439cd7598b311e59aedde116b330c778b373aee5e12773acc5493e1cf2f77893b9d66bb518b727ed7898f908da3d92a91ae2368f9391b61acdef01)
(br 91
(k 7 12 0x9f7b89da6e4ad061a67b26ceb2ece29f7f9090bf7588f5dbfddf1911782838a7ca97b92b45dfe11328d76ff12f5dc545dc25de292bb262aad3414697d262e82ce5f2a11ee2047d4ac4fcfb615489cc549797f1b7c92f25f1548c2fe769188f97c6ddf01)
(k 7 12 0x61cac61977178289c977493bdf2a128e1af35979ee77c645f9ee958bf3ddf23dddf010d722a9f5c84d4bb4fbec1f7354f8bb77bfe32292102bb778bb9ac643dc4c54a6a7c9df15808f70bb1769f5cc145dbbc2ed42f925e8582eafdf277c0636069a7e2efb14235d353bd175c8b91023eceb4fc5cef8cbfc35d720839e8d7a4ae62f050e735d525992f77c048b8ff3bd421fed380be672a3))))
(br 130
(br 158
(br 91
(k 6 8 0x2ecdaa11f45d880aee363ad018a9532b1d611e4e8fa9f808f746c7b9d6c32ed431709c9f4979ce5d27e8d9b54303)
(br 131
(k 6 8 0x1391ef1f1ef230f61bc8f6193f1b073cbe2a8d8e730e3e4551b47d533f0759bc931d6456369f64847c6c23d92eb61901146d729da717)
(br 141
(k 7 13 0x9fa7cf71034d53f4fb5c205391c53e99c5c52a2ae717e6b8f735c37c5d662ccaf26e2ce8e8bafc27d66f71154fb9c1929f39cc31ee7e9185d1233d93566d74a93f2cc8b9cf1517e5788b6b93ec31175f8b36b86d205cebb50a6426a9f167475f89f325ee08aa566a818d39fa7dae22a9f2ec8a966bf30e2e0d74ac55ce8f)
(k 6 9 0xb322a9f35c8ba26bb22a698b3455174f8ff3dd926ba542fcf78ba46116bf2ecaf8ac048b8b32071313e9fa071514a32459aecde176b33ac3acfb9ca94388afbad2ac94fc5e5ea3))))
(br 128
(k 6 8 0x45c1f28aa36db2f1152568b8d37cce4fab716d9f9f2117338bc1c3e4a9a085f9ef2b17ef911e8ac5d1a117699176bce53b1b)
(br 140
(k 7 10 0x5d9474dd3ebf10a81bdc4d8a69f53e40d1ed707593a9f8b89d7f8d78d86b9ed17192b312a469173ea7e5ea3099c5d21b69392728acfc35d163dd3eb58fb9fc869b07095bdc8bbac3acf795d349d08bbaeba1d634def2ba69f53e2754d2ba27e8f9ecb127617ca79fa6e9fa69f606b7)
(k 7 11 0xb730c9c92f27295c5d235b891c1cb72da2fd0735df71ba69b4459669d10f11769a7c879eed71ee6bb241edae35d1345d92a39784fbe49ca744e55e27c4f99d7e2fcc37b8368f6854e5036bd363635d3902cc861e6b91b48c499749d9cb0c12f3d8c37dc869ac983a541868b6b8935f86b90b3ed3f2f1ae2753f1b5181531fb6d053916da0a731711fa6859a76734906bb0c9fa68c327c1c53ed7b6c860eb9))))
(br 158
(br 121
(k 7 11 0x48c2ed42e70d77f8a708d51b5e2e8b202232ff39d210a173c5d760f251bfd075ca7c93a2e07da6c860e35c2ee7ee71e4a31867397602b31722347d2643e94d46c644d8fa49d66e75dbbc4852b4fe9a39c95ac6a712b12e55cfe9a4fcbad76492745c5793f45d2f0711e504bad722e4c91b22caf2eb9d86282d73bc8ba6ae70c3a09417391746c1d8295)
(br 131
(k 6 9 0x4853b15277a072f1a6458c94d8d31ae254d769a6c6ba2e4277bfc7593e14e5bb4e0239dae46c9d8d723e3675a559317)
(k 7 13 0x117182ef13f2bc5d9de30cbb738a322e2faec73a2d7e57a665e3bc7785dcfd0934e2e8112f48c7d9f91769aa56e246ef1374f859a7c98966bf4c8bf478815bc5e37010d38b9ae0995dcbc5dc6dce39cd76091b4ec4fc5c5da032f5bc0c27da65f8bf5d9330bb9f95e39da75345c132bb7790135c4caee6b2f518ef27c2e8e2810794f95245d030122e176d381a843ca7e848812a49f699f56eff)))
(br 70
(k 7 11 0x46d071dec11e68392f1773f1f5fe3cc2ede7214f8d78192f0faf330460afdde46d07186f31de51a0e4acc379d34579fe819dec14ac648b9ae48d175f93b2669544e0e255137987d1c65f0117e12ad783895d342ed3e5395f2f44c21e6721e8caaa9729cafa6c85e635c90abc2bde68bbfc6bc0c12390bcd5e55bbd82b9)
(br 62
(br 166
(k 6 8 0x1de7cafc3e56ea31de28dfe4acef7992183ae44f9033bd463be5e16eef5f849de6971fe43de6930bb7993f83a7c81ade4319)
(k 7 10 0xf30f35cca441c61bcd2a1e6b9908951ff213e5835513e3bcbf39e361524fb0e0e3bc25ed342aa43fec29f5b8ff60cc423cba7c8c12dc7989f7fc643cd263cd3eb9909211864dcd35baa4f98988393ed31ae83b0d2a10173aec819de7cb044062e7cb4d47390d335d3e13e8cbfc9f9a7034056e12b4318627d767905da0890ae6868b2033f798ef2072b1fed73cd835d))
(k 6 9 0x25425f0350adc12b438c8c944e02f309f13f2f28c2dd3ebf0ef978ff16eef5fa846997e192ff187070a764986f32ea563212b07087db6424abcd734d))))))))
(br 130
(br 74
(br 97
(br 131
(k 7 12 0x42953252e454a340de6d8d83dccd1b19237bdd8e2847da5c6f18e4b952c99f8549730f1ae5c9bc5495e832462e4de2ea5c25d4e54b264226725484808df1b7cd34919d68d88b454972a67e46c4f8c947bae2e2bc91bddf33d2466492e379212a435e428fa5cba888d729c485ae6f2469721e37b1e724e51e5153343d21123509234f4fb37ce48889f9ea5ce2554649233dcfb9cd24999924fc650a9d)
(br 76
(k 7 10 0x2ba7590f9a850c3cd79182fdd67b9b59227cd7324919528d8dd24918e743e565762e455239789598f4d8dc0432552428c92143ad7e63a1e2ac55c3c837baa69a39c3ea866b96691bdc878ab20dee8bbaebb25266578bf45cd739e364e439b2448d1b8086d64aa5ef3d)
(k 7 11 0x26691bdc2a5ef1f07baa64a31d2b80c3c46d0f9a90f9989ec5656e713a31c9d538f7598e731c639b5532f1ee21ef75493a29af72757213e6bcfc2fcc927dee638b96bd344f9496ba76368512f4ae1e27b177589fc3c8bbae4a3e5152142fe2e63acc4592235d394e8eb42ac4638f973abe368f)))
(br 95
(br 136
(k 6 9 0x9988b2be1e7bd4c1cef746e2e0f73346e561ec27e37153acb326cf4879d68d8b34562e2cceb146b9909f413346e573d405528d)
(br 141
(k 7 11 0x7cc946d0f675a15150e654a2a8d13e8a859d25015484f9cc9b98e6bc54a9518d728c6392f6b9ec63a1c932027da4a24e7e9f4282a89f369cc8512f80c544950ea947d3427c87a39ee6b89f9a83dcbe560fb6b9ec9327e7e2571573843932a911e4cc562f3d)
(k 7 12 0x10f4869a484ebaed248786731c8b2ce2b011e234caf8acf48ca2e909353fc9eb262aa30eb648f743d521f259bc43f90ea91ee1675d2a4f19f9d68f2268ba8e7a1522a53251954126648fba6cfcf621c9f75a141533f3d8f15988725e7b42c9f75d74fa2ac6b89f35d0a7883dcac55c3c7d9670154a64db25)))
(br 99
(br 78
(k 5 6 0xb30da2e4f659c6c4b9671107d4f92610a4ba7e0307)
(k 7 12 0x549ec9307b9187b1be5e43e17011664662235c39c7b7bace4a0deb10b192a4c3d88392aa4479324bc9f42d5e48d0b46d6701a69b427e322268ca2aa52665e0de27c2d9422ccdea7cfe034d8d91913e37a3242d2f48e034d8387b0f6f1166e72569f87b27c3da0c6f7bd349188f28d4a42d233d848cf6f742c9fb9d675d929f44c8a945636889232a45cbc60e8d))
(br 100
(k 7 10 0x242ff0d343cf16bc948fa1e7f887a3f530d795bfcf62023edd66d0f77da3e9d4fc4440c97cfc9291e4e51551a7e2e0de46d2f69a6427e368ba8dae4447d11e3d93e0a72d9f67b97d340fb4fc5e221ec8ba7e36264699f69f14e4c9f67b97cf5ee0a99284851937ce5f74d07dc7d237b836a7e363ad1b8b87da7c75c5d2f9fcf60eb3)
(k 6 9 0x972cc4e891c6c9fb4d6622e22d71ae8520e7b91b167257384fc6c8392f4fd077dc842cd07908ab9fc944fd1b738e7499254f4834fc5daea3)))))
(br 78
(br 92
(br 91
(k 7 12 0x4fceb23e4751b535399f9234ad0325675c5eba45ca71d68db0e9223675b0cd790acc4aeba909ce484893792e9f0f64ba069c8aaccd1705992e49146727dae873b0e922cce790b1c2151f095a37394b602c73e88db9c9f22f0111b73cad86a9)
(k 7 11 0x6b952c30f652b1c3fd2f458a7548a9618972958e1525393f0f3fc5493e59b9cc73dc44619ae4f878c6d39598856393f45c19673494f55235c619ce7d869a2dff3923e7d96608537935af4990c1c41c7dc5c3fd2f43926d7458e75988b46c8dc5c8da42fb4f83e9aea52cc90c1d8ea3))
(br 128
(br 99
(k 6 12 0x29c2dda60fb1b37acc46d5e34c8bb9d6619445d1348eba48d1b7c9f483a467c986a15b8ac508f93ea145ba5c1aca111b4c91b8ba3cca2dd1b1170f7238396e34e37394b4faa9)
(k 7 11 0x8ba7c8d8e795a2ea90146732b46cfa44d1b479aef9256919071533f8d839c6e2eb311d07d428978ba7d6e23695a2eb754b2416e839cc5ba5d3e41c8da2e46d3eb77c88ba460b739d253597bdc1e46f39c6d663dd0f41c3ea64bbadd52c3))
(br 140
(k 7 11 0x9caba90966819f427d1259c5c599ae3ad3ea713e51875cbc53a3b0314e215129f5bb248391e44453c1c25dd6b74f85bcfc5ba0eeb1394860e47d2f27b3f5bbdca4a731b59b0c4e4e20f68f186d70da83a849a0c329cf626d6e45d1f391865b94e853290303dcbeba851069b812d6f5dad94f393e8a503ea8e7288acdcec7)
(k 7 14 0x75a3b1723b035b88f4f423a6b92346e7349599524748e9ae48e733d7cc1c8d917758a6c7491a268bce52b35c56e3a9598c4e5ee759498dacca99eadd863e48528c147134acde3e586b71ef075558ea1))))
(br 82
(br 92
(br 91
(k 5 8 0xa931c40cf42926f598a9958409bd8e2c49f8bcb427e2e34e56505394f60639c8da7d8e7d)
(k 7 11 0x10e4b94eff20659b9c599394d53d81b5c53d259691ac70d35988d63c1c11a8b5388d5d91b81873aed524944594e8d1f58e8516663a7a3dce71f69f2cc39c9f59c5c92b1c6385d9e27920e2ed7968d739ca91af031ae8586b93c549fc599bdce27e8db5d3f1721646c9fc95ce12d8baa6871bc2edce37d765e4e515464a6c6c204a99689dbdebb254fb1cfaa3))
(br 99
(br 128
(k 6 8 0x237410bb369f254c94378da1849911e6f2690b0bb36c6d420df2f21e958a98da7c54c2cfb4d16e23c39e2aa3458b31528f92899a8c8da4689adcfb2d)
(k 7 10 0x43d2b35cae95d6bac428cde574a969a7c479232bb2f3d88f28d3ef10f1167392ee5a23c5da56b3aeb9c4789923eba216d32768da166f4f869ce52d6bbe41022dcdb4d1465bd7492a722ecbba273913e5dc96bae73ec64368fa0fa858da0e4654d22e7ccb4465374f9f56ea1))
(br 93
(k 7 12 0x10314e39e4a891ce43e6b0122e3fe0645e0239cd78d84f9527d92a14284da39cd72cc6b91f455ce35ce78da867a14e6b9ec11b9e9bd03409524bc84a7f2559b9cfa99112494fa7f8b32322ce4a89202929f5ce0ee43c5c8b9ceb36ba8c698a129c7d7387d495522c69f8b8a6d2439d0245c9936cf427ce73e8a1139a0a9a7d36c660608f9765a07f36a644b9065d9ea844fe2e96c05f2b7)
(k 6 10 0x2cc152b396a240db032cc1b566a6a7e321174aebab3256a910645d1b4f9aef9929f4818a709f8d853b4ca31fe7f0735c4c8a38c87b27ca980bdd66c9))))
(br 92
(k 7 13 0x4598ea10c3b6aa47398e9b0c74d94e10155552bf35cc705935e56a78a855afc998ff95a9dd645d2129b334b8ff23e0ffa69dce729e56a914e6bc0cc73dc4412ec34d95e53845a9e2e22d214f8a72155218649a145261e6bbc58f07)
(k 7 13 0xe745e2229c8f22f1b1ce11f152262f115d88510b1b27aa688acf62f115fc0441d8eb122a22af945d463e5030f94550229cdf1720614eff4f8b19bd471ae53c8df2995d9862331548c899134c91326692f963839a1439e7ea927e91a2b1713721d170de732a602f922e54b0c4f9869182fdf29fa387ca7d3d06f4c90b018b848e9280c5dae3e43e5334973aec8a8bb7cb1e362a4215158eb1e0ea1)))))
(br 82
(br 158
(br 96
(k 6 9 0xe71ce95102164813e89aa2246e82d74ac0c4ac73bcc8c9cebb3e8f35c8f339d2aef1ae116d7698d72bc2be56798af07f3ea2ea36bb9c4adce48ce74bd176bb4d2af9)
(br 93
(k 7 10 0x29c7fae4699ce7d097a6cb37385490159b9cfa3fc405f28db9d4299136132e7598ff5c8ef3fc2cdde46e06e73ea8c45ca71029b809010d336c0c73bbc812a4fa2024fc5c408db0306d4c87b20cbaf950adc7389fb9d6614e8d27c59942e78b897c644d966444fae7778b30af39d322dcaf116e72ea85f2f3)
(k 6 8 0x27e0635df27d0811b6060832e8fb397ca847f9e68196e206972ad4608ba8daeff69ae425e73bcc93a367586b93f1712ae751c0566c9)))
(br 137
(k 7 12 0x2ecb71e6b90506067cb4d6e13173c0c7996eef14635da6f9608305fe5bc0c7f9e65bbbd764bc69be47987cb0496a9a76e742c3c64a304789f2d397885cfde75d639f42157246c77bcd7646d0727ef363835cc78c9f41aeff3cebab918e6ba55828d1725b8bb778f11464bd6f01202495125088d39d0b3ebcd8f2d)
(br 151
(br 150
(k 6 10 0xb70bb77c643bdfeb91de112f335cbb0fad31766bd05f32502cdcef30ef2cdcea35d8c90a12ccbaf31251165dadad68da3c378fa64a8d8e31ca93e56f01)
(br 166
(k 6 9 0x950c72edde3be823fd4f1909fbcd921f5e32516e798ff41c6394ef346822daeff6984f98e6b96e6d0ef519f5e2b90c73592a116c72e8bb4686d0d7598a9639759301)
(k 7 14 0x4494253aecb912ac106d2563210ebb31e1e28c51a54f91f280b1c3688d54aedce3fd030d792be5a67d04cbbd7640d6e31d2a3cc69add7215e5092ac714650aecc11e62ecc735d82b94688b116c721e14e77cc519495ce7881751af3458f31313cdceef0ef73c0cf2bb172263033fd7640d6ed3045b5c819debb738f969b04fb5d)))
(br 81
(k 7 11 0x49464c0431e323fd92951fe4263245cef176f9928b3166c931e021df0b1de8bbfd732d11963a0231c79b052a8d085bbd728086bc0c49d76ef13b79b1e3212d79b1cbb7884ed3f92a32f34046bb042cdde3be324b60245cef92aedce3fc8bbe5a67d)
(k 7 10 0x3be625c8ef1335bbe4b992cb450a025ca3460873bcd015d88d982e78190f2ddde3cc79ae477860c3de73149501638b7305f27d0d741e9a3cd560fa4ad1692b5d723c501217072028f202990f139cfa3269a1ec5d46bcd8e2bca71a631ce78c9f4639ae1e6c78ca358295)))))
(k 0 0 0x0))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 112 (by decide) [113] [101] (by decide) OMA.W315FirstRed.r_bits112 OMA.W315FirstRed.b_bits112
      OMA.W315FirstRed.closed112 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
