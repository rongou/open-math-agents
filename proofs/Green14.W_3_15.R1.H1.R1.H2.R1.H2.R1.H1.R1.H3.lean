import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3`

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

def rootR112 : Nat := 0x2000000000000000000000000011800000000000000000000000000
def rootB112 : Nat := 0x2e020000000000000000000000000

lemma r_bits112 : ∀ x : Fin 218, Bit rootR112 x.val → x.val = 108 ∨ x.val = 112 ∨ x.val = 217 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits112 : ∀ x : Fin 218, Bit rootB112 x.val → (108 < x.val ∧ x.val < 112) ∨ x.val ∈ ([101, 113] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed112 : ClosedState 218 (rootR112, rootB112) :=
(br 121
(br 98
(br 123
(br 124
(k 6 9 0x9b09b9b87b63c8c9a850cd523929418591d10b3513f278df2324b41898a0a75134944f93f91c7602ab26a15b25838a714a56c9626f1)
(br 129
(k 6 9 0xa5419461168d1ed4e2e4a76185396a41d353f19192788a58c880ad4f116a27b4b27507194f8b53c51961cd4808c711e4fae63226e471d)
(br 99
(k 6 11 0x14f1d07b45a5a13f4b41c642965a22e3aa122244ca58c889a2c44d164cc05114265a232959ec27c6f9ba26898e895a7e7b1424653e6d216a592aac4450792845c465af1)
(k 7 11 0x15e55c24838ff84852c9632232818e90912d8886d80aac26f110614dc067e60ad43056a52d0655c6416a6d88bc66a9f0f68387fa6e4622ca76488494148e028ccd42149aa7f6f44a471d13b2d14a48d0b25256529014ad139fa2d56bd))))
(br 81
(br 124
(k 6 9 0x44d174249498e4e88aca49d22ac746c8c4961248e2a4749fcf4ad89aac2750727b139389d1292ac4fa764f3d0fa2855b2584bec1e64a08ba5ab62e1173d8989b44e2af1)
(br 119
(k 7 11 0x3fe2b4b0eb1b04526636459233da84a59413fe3627c5b88d9f53e3fd1b3d3d62a2b493cb49b8738dcf446e7b1104ac6e7b153d582b50494d71b80a262d45ac9d2d8888b12349deab58a893a6a8ea5a8912d44c5612ab1258d87fcfc2d48d9ec6e222ac49e7a96a244f911468ff96b0612fb)
(br 99
(k 6 11 0x7fa7c8395d052dff2d60d248a8f6a78ca344393246a842be2a96bc48a8998ea2284a2625a99425feab)
(br 129
(k 6 10 0x18641c64c93c4455297aa0e4a51b64a3220f3d78a2c32523808f19e88d9fec98aa547fa022773d9b89d8ffa59ac4eccd060f660c656a09b9069d9ec65e29f)
(k 7 10 0x3c4808c18cad488a128aa364cdfeab2224bd338c8a527b3f8dbec4191b5a94b46de227a92a6b1b13a305ff2d12552bc5f627c78c9452e0f15109a5a367dcf52a25a275933f4cc5291960a0e2e62b4b0f523b01456e71b22a2971583bc42953a3063678bed1717)))))
(br 74
(br 138
(k 7 10 0xa112b40d1e23cb945b0c7887f1727fc0c95a7b1b5aa7c31cf6458ff3c67a4a4f131e56a71e24192b11a8d91ee711af145abc3fd6a46d922bc92c6dce2d446abde29b109958678d89ebe444bbc509f24f4479274b92cad5e2268929e778715789ec467f2b458a0a1245a258eab)
(k 7 11 0x27e89a470142488d3449e023e43e55685306129d0e2a088b64a2232612bd20614e5795727226f1246739e3037c87d9ceaf0fb458ab6496b1b08b9fbc430453a2dce78845c1c4fb047b5ac0e2209b30e06b52bc207073056a445568b0ba3da0ea11f61332755be6133d0f985a222e4c78393f1cf110af55be47dc1e4e2f6362d455a475d07b5a9371ed56838ab7ccf464af61214e7d1119fa0e7ccf5e325))
(br 137
(k 6 9 0x7b2dc7c97ac346c5c8a11f2b77882f65b6f3c5562acef8da2c5289322d421e26b22d4e26a9686f24c8b9588ed052d44bbc46915a0bfd56c7)
(br 67
(k 7 11 0xa71e273a7e2e3ec8abc5f24247cc5c73c55de445151292e696275ce24b07789f7179fa2c889378493f7d878a622d62a6094a9f116c38b85a9fcb72964fd16ab77c6c2365762b19222f15c91b1ff190ef45c552521227d3f3be3625aef85d6556c7)
(br 60
(br 158
(k 7 10 0x46caf2128aa2c5389fa2d562e5253ec92c255ebd0234da448f6af13f23a8957916ab84bbc78a6626e41adc789f6a72ae4e10683c9c7dc24495571505d8abc55ef909d5c85acdd3626c45ae4ef1163fd36835b8e730c33932609ac9b0b21231aa347ca469d4097a7b1e273a2d4f03)
(br 165
(k 7 11 0x455252a31d08d8a915928b98ea5a8b14e2dc46916a78a8b729e3b032122bcab4264a25aaf2adea07b46abcb71094955e4ad0b45aae2aef12522d6e22d5629b154745351d50c955ef9047972af2568ca9c98a3295aae2a232af206a7232ab8e8a7172af10b45aae4abd093508a129480a4aaf206a78c9e246c7ca7f1d3fc77c2d56c7)
(k 5 7 0x7ca9c9b14e8b116c70c1296ba4955d6383c62a8d7c909494fb24a8aa2d7aaf)))
(br 151
(k 6 10 0x2f4c71097d98ea71233ed1a2358e39c4ebed7aaf052ca47dc6c7cbc55e6388ab9c84bed4e8b09f398c327cb78a5949723e5e26f1862d4f14fcfc26ab54fc6d163c58e6b)
(k 7 10 0x20e306129f0ab84bbc13aef5593f1b084bbd175396e20e84a74f14f89f8d9fc45d92739f678873c5d192e47cbc6661deb713f7d9ce9f8da2c5384fcdc3053eb905d4ea9c458814e8c14fa0e3213eb9246a7788c329c5694e8b26e5c94ec11f22e4a78e8a78ca75ce22c9b132c313a9a87d888991ecc140a7d6b03))))))))
(br 122
(br 99
(br 100
(k 7 11 0x2343be16a522a29434aa4c32343d8a961d66360c323696a98ba1c23d520f645a9445a355e12e7d10e45a956645d1553cbc49476c9e163050349e2e0fa459874d3b63611649d4e2576961d3423d5259956ed033ce5528d8aa548a94e13f4ac551b61a5a295fa12b07768c340d191871b0fd283154b6b64b515a5c5d1aa3)
(br 105
(k 7 10 0x46e02859feab27e7c94112b394860eaf15e42cf912b153fd56a11fe41c4ac2d5ea51861fb154a91541cff3e8458f67ca167d5290324e97c554ec108d4794e90897c5480c6c292ae9352597c2d0e42c2574d8aa344551a8f1868589383a2a854a83b636ff41d46a9)
(k 7 11 0x152529631514a549630b1862946194b4b3c9171531b266a5a5f0b4391b45c9322e8d30d46494ff24a8b92585be5621268e90695c5d1b16211d47ac5870b9ba842ccf23bd0e235462cd3a0ff538ff519f441a75821672f1de53a5c8d52859a8477a5c4688d5389daccc13e88323e8e1f44ecd63da9d4b0312e25a90ced06ff58c648c8a0a5b278a8fd8d89512aaf2829292d76bbe1645476c6dfeab)))
(br 100
(br 129
(k 7 10 0x94acca70c3948c38d83f4c26914e7b2528db0c61a36968726214b4de9ac38d9157f84d9c4539ec2834d2eacc38b0c4d8f634ce6ad94a548c93f9485753c9ba9e7f8d8a0a631511653c64a09294c51546c5dfea3)
(br 119
(k 5 7 0x16e55c6c25caf998ab93897cb45595e5bcf637010afa5a6652c2ccaba5cb6370b)
(k 7 11 0x42c69c551b069a369595826ca37fc544d895619471b9faa449e0e5261649d562564be9226a9fc949fa5f49a5bf44967f018dacc2ce4e25443aa452d3d254feb38d816f293fe967dcfc52d665bc6d1627e8aa2c8a91b5988d409e55e27e99a2c9b8a59485b9ac8b7fd2c4a5fafb27a26f3d4b515978fd3ed864b444cf51546c6d4717)))
(br 96
(br 127
(k 6 9 0x4b5df150a31ecfa96c841f4a781c644588cbbd032064bc85361f52d20677903190a78ca6f2151ad48da2e1464ba5453a2c999518da7e42fb04fa560627c770fa2556aa312a4fbee42d3)
(k 7 11 0x2071f42c13f2d7dc5c77a07191de08ba594b81c856a40da62828bc85f63bc9689f90bec13e8351c0e336f0a325afb8b877a5d2734e1652c2c51930d3685a5c8f9214fb4c296caa689b4ee42b581cdc1171914b2d7792314ba4c74aca96a3aaf210a3a6c660616e4dc0c309326196a9f6989f4844f54645c5df71b))
(br 97
(br 141
(k 6 12 0x9a952297038c836c0e6ea127e4644ad3f5091e4ad2b4b8a9190ff4b59ad490966ab16a2d52a0958a8959fad606255150de4fa253f54b4c4a93e21c4fcfe9522552fb)
(k 7 9 0x41d3f5a87cd3d568b08b2ce5e4848fbe6663ed159fa5c3ee0e56c7cd2c1f227a067efb8ba8c8c883a2a95959079090b45485a75f242c90c1c9592b4fe531554b4c4e890a74254978f94b9fca56a13d8ea3290a742563e12ab52a67f29698f90fe464d74b4ac58c2e6f03))
(k 7 9 0x7d51aa50308dab4a514e9d818ed11222d5b417fc8493a0e81894a962af908d4751e4553e203154388aa565615a4a953071062ad2a27b1527b074587d4fd154fbfe4214b210f69528e9ba7e8711a8a94aa711643adc8a87fc567a90a7e06b5)))))
(br 94
(br 74
(br 146
(br 90
(k 6 7 0x107127a592b69c5459cdc4fcf611f33bdd662473f4ac9b8aaac4f89f2461fe7e9b3d84d9fc8b246672bd671b)
(br 100
(k 5 8 0x22a7f22d671b22a27e5999e3642da65bd1b53c88a128acfd16ab0f61ed4e5050b1ed56c7)
(k 7 9 0x31c88a162ce12790f73d909588af7cc8c8591b809fa8ad043d8797c8a58d89faad1b4589fa4eab46d5efb1563f91622cb9216ab5793f52d5b29636e70c71732b26e2a0e230b1e0e3e45c98f073f46393d559075cc56821f23d0f6529f2fd13655a14ca0f69b9094551e4258e9f18e3891eaf09385a2a3e47b84aacf2d3)))
(br 138
(k 7 12 0x12e57c8cb086723caf958671ec8b83b4c638be458ab46c55bfd9222cab1171b7389f26cab18e5c9fe4cd565f09b378c776cec55a2da73113627e5793741559ce2ceab0e2af6989b11eaf2ad1a0e29b41d6a1566f18ea72d4445128b64c0449e96738b51e5a612e57b4d7219273a2e3626cb5324469624fb4dfe0735a9747f99c9f95e6997c6991e48ccef922695a2d573d)
(br 126
(k 6 10 0x4445f3e423c499173f89a37411354062e4d44692faace63ed3056c8b80c5d1b27e93a371f9a899c7c99c6e62e725e52612293274fc8b89a2e12f3f8893515657a2e36fb)
(k 7 12 0x236fb16a7db0c4b9821831b45845d04b5a4c24979ce618fb39c29dcf233287ba7f131571f08b34cfb449671704297cde174ea29cf655c8e822acb307b3f8694ba9c4fe2e8b64893acc40871598f73f0b326dce2acf7235ac045a8b29e47fa16c99891315aff9e92313d8dbec618f6b5889415246992e3fd1b45cf612ed))))
(br 92
(br 138
(k 7 10 0xf2530d63ca2418ea72bd1a227555843dcf52f23156638a71214fa0cab4586b29a429e483a267fa5e3fd2f42a2d2e216792c55f1913d4652e4c51f4952b216a527eab358b72bc7fa3e24b3d9f93d95aacf20fa9325d62d3)
(br 146
(k 6 8 0xc72bc2bdf6738b12bcf75592f1e4f769a3c2bd5614b83abdf6294428f30769a4c999134fcf7558a5243071563ccfdf62aca9295a68b)
(k 7 13 0x9325c85a069d0d35690348c57b9cd3aa9d42069d22cf78c8a77388b1ee8f24da612640cf6a7216c32328b4b92144c9fa46f755a143caaa1f699d549783ca5e4e8d9eea58cbb44765e8985bc7497a2755428699cf390653ccc54afd1a639cd34e88ea329d2952e1f6aabf4739f7010fb8dc665e3ec7f9f71990855cfcc72961f7271fe77d2d3a45832b0d419fa5e2735)))
(br 86
(br 85
(k 6 8 0x7bcd4294f923def251fe13e7e4fe2623289cd41c65b257ba2c96a6a2454a9711f3fd3f2788d84f9fa2e264851947525588c94753526b19123329238cc95ee85)
(br 127
(k 6 8 0x12d29a4851329d16fb14e48536c91f6484f72c5361ee97c651345a5caa89f52919485da4c5fa07522d372f2b67ba7e6ad3)
(k 7 11 0x3f425cea44d1725d4b2d23289cd4579ce2a5924bcf769c94479ee1eec93f84fd033dd36599952e212fb0c14db249aa5ce62069b2069fa5c4d92e24b2d4f9cc81a12978ed495ee8f69cdc45a3a7e9313f51d428d33f4a587f2be4f2d528911a68f22cb306f39c54cbcd67ba6c739a69f9a84f2c445a7caf0b14d916e711e48536c924258b4e4b1b)))
(br 128
(br 123
(k 7 14 0x166fd1a65591d46dfa8525aa513742a22388b32ac8f0a9479373fcfa38cfe5ab528211e8913342536459866596852a6d4b8c94130c4d9129f6988f29cb31666b25e8b0a7638a0a24a74e9ed9223a91a336708fa47414284490b234fccb512268b5588e88eaae7e8f0e24291f9f87b91a6c4f502b35acd44fd1e18e9f6985991d91cd48fbe42153e47cfd5725)
(br 53
(k 7 11 0x13f4d9671b1619f9fe4fe368b13a7fa5c8c8a764b1c478b54ea36458ab27459d2c57d567fcfd2e25c53b24ab63c4c4f8c952827e2aff46c7fa36a5458a50e669aad2209f8d9f455a345990322d4e55a056a0d344c9c9a96a7314a5ac0d3a19452a3c4fbfc4451a4253344aac44a752f3d)
(k 6 9 0x4b5573f13a5588f3fe96212892ce7e9708ca5a8b4b956c714a5393a4fc9d5a91b45855cb49d0ff45d2c59cfd2e11697324ab6388b116b318e45a9c1ec3fcfa8b8a87b2328b9aa5e5e5d)))
(br 140
(br 62
(k 7 11 0x34c9740c92bdd1509b27da616a9b27cb37ba0625ab52952f3714916aef4bd2124a8aac4f74d8b30f2a51df154fc6c25e58a6d8227d4a4b89ca943deca8514a4fa5dda1364fb4c9712e69cf42c6068d8abfc9da4a23e2a49446c554e3b483c9490963154f88b1da9725e4fb4d4ac7)
(br 68
(k 7 10 0x306432d22644ca6c85da8508599a069084bc4e5b5509d93890d350a4f4fb0af7dc9e5aa51092668dbee5e5348f93f0313eff3ee420c14bd2e2634c3990aab0be52c85538c389a5def3507fcf5214192f11b84cf5de2acc73fd4e08b55a5c53b1e2715)
(br 50
(k 7 11 0x9729429672389211de9741d0b6524f550932dd0a2cd0712f375a903aac746084e8f2efaa8b31de975a8833054b2d04eb0606a588f1665294e8b2127da5e5e2142154f2312e4d94ec19087fa5cb7a96c78989b116a72269724660a7485295ef3508b598b52bc8b1e54b25)
(k 7 11 0x4b441dda8509d969db550f79b9273dd2341cb37684db044eace5ab513346df646e2615efb9084590aab0b34591eb57bcd442dee8d88f2464e918f746d6615e4fb1e0f251568d88d7f853b1cff9089f0d335a6ca7978c78984d8ff47ad431d1eed0c77fa9d6315))))
(br 146
(k 7 11 0x152fb0f939c9c3cb4c4450742da6f7085be4b393888a6dee14a3ed0b7ca7c4fe229b69cdc529093dce70f2d33ed3e1f7211ce7dac4f74dc6c214a90614591ea5109a7a569f69b1c162af7d9ce6996a1ee444f969a7c2d5ee9b9b85a9f69f0fb589ee9b8d822b4f4ad114fb4d8e2c30b1372113f45c4c4989f31cd346d0ab1123167373c9115a8445369196bdd5671)
(k 7 11 0x12f110ab1a6c1848c388cd41567b40e22a505796dce69873bbd138d8c934dfe29c4b95eef0ff4fd171355c5452e1644c296272d888a68fb42c85da4cc55b1c27dce215571b8e91b04f94afb8dcbc4fcc727e7fa2d567dc4dfa0f2e734c2dc9f26dce69c6c29d9226c20cf29f69bfc649a6c72366989734cf21ff1345aae2b31)))))))
(br 118
(br 99
(br 140
(k 7 11 0x57a34067aa91e718a9252aa47c54fa1e48f42ac413f0792a2a10e58c551ab9038972ff9a8539e48f42a748a9213d87b5991e0f295a76468ff69ac4fa29cef10ba6c8421617494483c9ec8b15d3c9ee3dd2f52d16f107b3c92f45a5d72a5)
(k 7 11 0x42d0941c11b7ecd5214e88aa16ab52845592b30ff8aa2222aef85aac1fed38aac52b311324296213f54c545488358c1c13f0b5884794b0b54b4c41d52c93e9154450b12b85b4c1952b8aa22f1166c9152588831bd664fcb364c1d2b2520e22a7b46814b257ec5c0f69522dfa5864a256571507b4aa57110958a8a5a4c8b07bb186f1ed669592c1de2b9))
(br 92
(br 119
(k 6 9 0x2d4a551bed0b079274af8c8b5113256aaab88c9c50851a94952a556535357d859c649ec456b1b12a08bb0d056a25ca3918a346c4592e57c2e3315)
(br 139
(k 6 9 0x7da36732167dabc23292d2de25aa360894fcd483c95f6a322a2963213f334fc9aa2a4bc9f13e49c1e4b4b7894b46c9a86592cfdf68b)
(k 7 12 0x57c94fd142788ea284f14a9195abdc2d63a1f755889078a852a2c838daa12ae4a4547ea2aa111f495ee19d2e45aac8888ed2e0eb512a8a93d4962225c2ad1621d2e4f8992583bc5673f09892b1b7888dc4c8a91b8ca7dfe4fc4493f1b23699c65f735083a753e152ab22a9f03da55e2b38d87896ab312a4752554aadee0fb9794b7fc6ca59560713ca7c278f24aaade246d117dcfc2ce32788ff55bdd172b)))
(br 97
(k 7 11 0x2d43c91523e4f67eab6489fcf56a1fc9f8444af3f55a2c85a1223e2ad395a5442d074a9214d63222c92a2ad3254215ee4552b3550883a547da56a15aa7c226ab90a5242d1341c83d2542254a10952867e236c9142f12acd395c544fde30792aa4285e244d5609555cfd2e3c454b24a12d464a563613a23f1350cd43c4a950c940e32948592950f10bb3d50871292a18cad5eeb3)
(br 100
(br 89
(k 6 10 0x42c8c87f95a16f725644e963dcaf113a595e8225ca5902a314256abcf797ca4506264b91f7baac2be0e09ec852b137bbc49a8a38c8a3988a5bf456ad67a26a7b5050b929254f52b1b)
(k 7 11 0x7d1565794e891fe3fe62236559e27fc4e7ead045546a12255e44d254c51545c5c22c9b28c979082f912a38b91526c41d471727e3fcf644d2e44d0ba4c856a4f52522a8f9094567e5712517e7e7f9ed0b1152b91b49cf73d91585cad569520e22683ca51550883ca5215691514657c1e4aa9156578b50f6af0f629b6f2baae364fd3316a5b84a9ed571b7f84c636ab2be1608b5595e7b15a49d2f8ca5e12ef))
(k 6 9 0x2364dcb1958ad0ad7fa96429f24aa922e22a9f9583fe7b21425154a8909ed5a11752a2c45d4a8aa7e32b5)))))
(br 126
(br 92
(br 125
(k 6 9 0x51e629293c92c6c32c442bd3f2669f8d91b4fe273511b9791142d2b2b1164498227e8b34c4fa8d4b17)
(br 120
(k 7 10 0x214959a8c325e8b9fc543798699c6c8a9354567a4d4a54565e1171126b1526b174acac2ac9f9992b40d4e8bc7c09761cfd5230d662947fa2c42b0d8e25ea58bc4c1ed8e54917568ab26a9f24d2a39c51a7c27cd631c8b53cbd4b25)
(k 7 12 0x10316c59cad1b18e25d670b0a99594e4fc9fcae4aab0af8aa162ac8aa3d8612b8aa14a50a12362a4954a8b051c54c161a562e30c958a51b6622967a790ff2374f98a1c4c52b47d8695818a72168db0c8da2f0112a30c8b2bca74692652cf71172f52cac3d8c31ed2a52c958ed31864451f13f1b9a91f42d662373d4bc889258da56561f4a723625656c38193d1433512b69946a50a352c962ee7)))
(br 99
(br 128
(k 6 9 0x15664aa444d1daa87ba5f1d19269c5c5099255c4e6a9d04fe361dc8993d055645d1b69a5427c96c2d425592529e92cbc92c2d92a5)
(k 7 11 0xd32ad1304be6ab3295154a8b37b895a3a3e66a852549aa5aa50c3549561867ccd6c22ad152ce575589a8429d5211355cd53a264a7528ab29cc32343fd568523626616264a789a954242c22b3f2268dbfe82ab11650626f10c3304a58a8c38db4d2b311522367baa4ab5094122af12162acc39f9418a966a14a90b22a3e626f134c4bd1744de29511744df24f9274dd4b85a854b25))
(br 100
(k 7 9 0x20315304609018a844d46ad11e8d9e2af52a2c24b1550897454a580889a5d5aa908da8e03030559ece79ea024dcab3c49aa171b9288b1fc8dbdc45e7a979ef1f22ea0845c6cab9ac4c9f8fe578f151c955ab3)
(br 96
(k 7 10 0x739a7354ea248da3e4dd2946d1f9e83c8cab32073746e6223694a949e94f1f1038f8ff8a8a38dcc5a646c4a44693f372767b177da54599f226a4aca44fa3e9d0954f9471b7388da55177d89f09f8d93508d39d253d8ba55a6ad)
(k 7 13 0x4f452c5c4e841cf54a43c0c14b3d9588ba964af920246ce723e236779faad2a12e598e734df24fcfb34e62950d38184fa5c73ace6b014e8538a943947152564ad1f44df2153318d93121ca31532f2571378a14aa87ba26a908b25e267bace6a9d04f9672746e6a95a7e2069fa571545d1f46dce25df6256ab69a5542c3)))))
(br 90
(br 146
(br 92
(k 7 11 0x20ea30c31b62a5290729c6d2b4a590a2c28d862b491a7e8acad56951461b51d5589f8db151170761aa42ad2a236a312f90a7ef74389f9f445696789b516b32364fd1646507518a541dee46c3c67e8b2bc9fa56f73687bacc4ae233f14b7bc1e3a49d1b0789ee233f14645c1d5a9f)
(br 105
(k 6 10 0x26a4042b47155c467e52847a372b4862a9f26a9fa468388dc5c29c9b589864f9572b8aa548088f21e229194a0fa4d91f3f4ae2a21c15d1d9fa3e0ea9)
(k 7 11 0xa307d52a2a1e2ad9fa2c23d1b2ad4aef10756aa43d93613f9ec549f9ed560812ae7e41e2f3d2b546950ad1f5e25788115af151895938690ad9fa3e7b42e36b312a27a88a54256121fdf627ca913e711f69ba56226d9f92109f3e9424fd1b4acac458a11ce958d947178a83ed53291464589f7bbc60e2ac1f6229ebc52724e19c7f9ec6ca5a3627d1926c9f9966e47c9f5585f1fc9f78bdd66c3)))
(br 138
(br 92
(br 158
(k 6 12 0x908a322dde08b34d2b2183d3477a0625c3d9023ea8c8ea2e7e2aca5a7ca329a91a56362555e11a9569ce446d3e4a91a25ca32be462048b69c444a85192ec3294fa27c26a551ac1)
(k 7 12 0x44d014ac5593f192562560e069a565707b08ef486334d054ce5294394627c94c1d2a4652b03fe968b9cc1e4213381c644fcaeba11677c64b088b90c1c22d864fcae9a7d12e5592f28e9e1428b23c45aac9f95890a7e0f1d06d41e06779033bd2b3c90745cef4ae5e899394454d2daa6c1d2a8d))
(k 7 12 0x3fc95c6c558e722e36c3206839077fb4c588ae9995ec1107819de9591b13eff2563690308f69a55138d9e2c39ea841f5fe484969469ecd53e4b48d9f5661c4a7046a8ce24f542538ec46a7b4314b4f6362769eb4dfe7d8187d11623536ff77c64819a62cc9f22c256c33f3bd5645c1469e92a9f9aa2ed37f850539a78a123cb311a2ea567b1704fb4e7b033be3701))
(br 142
(br 92
(k 7 10 0x77a06a705f226839bd1641d034790751883aa445acc8fc0d2ec312b5489fa5c8b778f71ee8b59aac4860e7b881a0f3920e465ee712568ca0ec1409019a91b4fc7915a4fcfaa32561e47d9ec849ebde229f)
(k 7 11 0xef26c899ee58cad0721683a064fe2658947550f759a2e0ba5f0f227d6229cbad381cf44dd3e22d2f2073d3dc7bc7c459530769ab4839030faf759894c0da64d4598ad4fcdc4596616f5781ca583190f72069d2ac4dc6d6609d81cf454a8c4fd5281bdda701))
(k 7 11 0x9f2ccef2568987fb053e32566146731572713a7f91364a5dde1fe25e6f2144c4f966184731fe9777cf4599de54d8622ad236305fe1a64e9fec18b89713730942a513523eff56b053e1fe85a5c49c4fa5ca34e89b8d89b7fb05de22c8d93aaf28c30bdd2713a55a5d67191231567fcfd5230c9d28222cf6ab599271671b15646d674b12e59cbddf01))))
(br 86
(br 146
(k 7 10 0x4f8f145c84578445074fa8dce28c7ba7e8b5589516ea9698af4fd2f15e95a5422e0e9f09327e0ea9146255a62a307295171778ae43c54a4fd1b0f6f190846d367f0f63c54a2acf19fa2c3f91b3d8d22962ea34a91b1fc46d4a9fa2c52abdde12f78c1d522551b15639de28da2c458baaf23678a8d66c9)
(k 6 9 0x81ac483c84126b326e9f4e828d3a9f73881a4c88a364d53a9f6988b27c9bbe51ac112e81893549214589f126af05b73a8cd3131789a68b3a8a72c43795277a4c459a6b71deab428739a64fc0e6ab9))
(br 82
(br 92
(k 7 10 0xd312e4949eaba8b8c8c713e8b78885a2c5bc5c63c95a66d12e53442d3d99c84306075d8c92b0f64fc842a65690d348ca575d788a329c63a067b1074ad8eb142da67d1034b98e20481d74a6bc51631c98a7b0311653cacb6aba9ec5da68d)
(br 99
(k 7 12 0x494459a692a8458c6416297a9e324cc325172f80864a5436a864b4d0b380845c4c55a1c92ac5424cd1744cb44ad4e45845d2b41da68893341d82952228998843a268b29e328d0f948c5360ef125610f4f7c8b183b4e4a8092b40c58dc49da96a6c84116c1a58459a74785d76327d)
(k 6 9 0x2369f3e67a8913d4f92b7ca842a49f7f9f4519522430b55885aacf159b244594e1ff032367fbbcfa27b1b11769bfd2ac1)))
(k 0 0 0x0)))))))))
(br 141
(br 81
(br 119
(br 115
(k 6 10 0x2629ebfc4255b250ab5d99e15acf5ac7488a3a11952aec8cb05f65253d445fe2244953d5d9194f52556b3e12e50468faa15d982529250cf4acf56b1514b525f62c48d264ad5d84ca2e92ac59f0d)
(br 85
(k 7 12 0x1095043d9131d088b153215abb848b92ddda50418a56aee6b0918e5bbb5124054b531da7d83ecbe92b144cadcd6285257bc8c2e4a5a9ec535850912b7122505125f2ae9fa3d76ff052add12212e53b5424a83dc955a0f19ea5447ab56acf)
(br 90
(br 103
(k 6 8 0xa12548ec05250fa25f2d476025311e5251d247253e9231334b3c52b3d10e458769c51e1e4752054239478c45233fcfb192224760609f9ad2e1248dfead)
(k 7 11 0xad3d480d0515182a08f58a8a59f73f3de5e4bcb112d80d044f57262c5646870889d56640d2d3b511529178a888a6b156288aa5b2f22b1760a7c228a7a7a7f24733438a54553e10f234558a22a7f212969ea8accd825dbfca58999f5824544e88b3eb0435c8d8ab7))
(br 80
(k 6 9 0xf51dab93145d9ec1dab93150f2308d629762468ab150f170e53b57211afb2658a1ed76ff1ea1767d72844a658a465dab71094955a22b091ff2d08d80c8c9ac65ca1665dc65dacf)
(k 7 10 0x4a9da2467fd35cab907b27cff72b044389ebfcf6c508badd3a529ea45d233fc92a9aa508a4588b86add8a454cf123999ee4f89d5bb14b6f1119436461f6ff5d891c548a92386a32e56092f11586c5ca5bfc304a58b8306932d4f5fefb0fe7f89ea1afb3d8c71650e56561474acc34eb2362915394ed3c48a91558c8d9e8d)))))
(br 127
(br 114
(br 128
(k 7 10 0x5053907daecc5262bfb6a3418f3982a74505561528d5fa1248c31682ab34d322e4bf27ebb7dd341527d6988b1a67d5c87d5d97e13e3d9f4978952b8f65d5acf44688d54862a34a1172d33e822552b9314bb7d839adca90c663aed3233c5299ea908d26471a9aed6b2d)
(br 137
(k 5 8 0x2aea4cb445b9c62a7a9924282ad482a9669bb45260afb)
(k 7 12 0x2e4c518a485734f0bf3152b3d0a2968bb84842ae49faee0b490952e6829083b6c2b99c8a08b99cc16923ecd32fc5fd244856a5fa541a673ce60a90a2ab99ec1c2734f388bf27a94ad52a0a969845a249955cb43ee5248e5a8da4bd45097e54da6282ab152428952e89f5691abf182e74584e9c4b92551112af55a8d31a67125491a0eb97692105ad352a4b48da4bd5f731)))
(br 74
(k 7 13 0xfb225569d20e4fe220bb2178cf42e441e2e8487b33e42b59e85454f48d4b5ac8490a6af198bb417f419a873ca60e39c78ae4c726abf98bf44d53d628bfa493f304cf8993945e0218f394860f051618b96189a0240d1729efd296ed9889f14d5856b3f0cf5ac0cb0c5e7b150a9908570a197d6b0305f9ec5d926384c5154f97c7b5f890ad4c941582f5)
(br 84
(k 6 9 0x2e5010c9809722028d3e889a849eae48bc056b150b98a8ad10ab99885f9574189bf422490ab6264d5073ed72ed08d9ea8634c1f4bebf15ac905d9f54a448bf2fa36921f44f56a4f62e8d4b602f5)
(br 99
(k 6 11 0x113404b91f483850a3484a743de927d8c87d27603051721429998bf4162718c972ed2322362a17e7d274a4a360a13140532bb96b143dcbb3e8bf8b92d999daf5)
(br 129
(k 6 8 0x16af116a73c545c9cefd03895d6a1929d2360a2d58b190b90c59ead4b6455cf1314d4c5432734f38856b2692f5)
(k 7 10 0x8389d8cc1456bb43057ef50b93d501a587aadc8d5f8637d882cf49eae48ac045fbd503171724e52d1eb3118a809733d2c93d40896bd505a488ca622247d9eb1441d7231507a48c518a9d8cc14ed14f4f6da34cab2fe92f59088c9ea2d55ac10712248556afc4656a0e3435597e4fca57db143b49d7885693aa1ad478bb6323b4f17dae66a9f))))))
(br 115
(br 134
(k 7 13 0x2b47dcbc7f2fc4f97eab8fb1f7319789d25422d2525592ad09ec15192fd861fdf6b99f9ec324c34e864ab4ea30cbf2e50a1869d828a92ec525f656afc7dae5ca3ecc33247da6291afd2a8927a9d88539464a566215942ae4952b44ab264b070fa728c33251a30cc94ac549a87d2c5ca115b09f4b13251a30d3a1cb0919325568c911a82b0d2acf)
(br 114
(k 7 12 0x7d264bb30cb91865c9fc2d58261a3c2b53d3582d60f1d5ca7ca491d2b6624267a13ac38cb3c142cfa488eae49ccf60e30ca533c5cc1e33050c39885fd2c5cc1ccf159b797617e9f9f4952b696c192bf40ff3f3d9121432f2da38a4b3f5d883db4b0cb47ea845660f255c858cbc4968e9f9fc92a729e94a8f22ea0a8e9f6089aa4648a250712346b0415c859f9ed7efb)
(br 129
(k 7 11 0x17689176a12b482ae49527a8a8fd98a0e0a57ea0b490b58e9fb311733d9f9fc8a8fd838a541d7213141dfa2d47d234958aa3b6f60a3c568fb112475355692a6b6091d0d7173ecb55ca7c2947d1135aa867a416322d4fd569072b45acf52acf)
(k 7 11 0xa5ab7172b51507d22ead92bec4ea4a089296933d19e52c942867a1f64a4753d5ca062e2944eb04304849c53a3ec64294fb251828392d4f54a45cfb4eae53e19e468cf4ed245299f2524a294c141ccf8bcf52b050bf2e5f60999dd825fa5464ab64a2248aa84ad186952e42fcb9295f735548bb2e4c12944a4a5416929ec1c5c8cf568b95282bb045ca94cf4ac962efd))))
(br 125
(br 139
(br 97
(k 6 9 0x1dc7f10abf039495ad9fe625f04ac95fa8689ebd44abf50d2bc1c7a9412ee0a2fcc934e1a890958289ea564a112997293d13deac1)
(k 7 13 0xc52946498a5718a2e472b1682589fc52854a3512bb2b6838a51fac9a08c129562282c916246b051e19262977511fb410fd3d50d6498a4346292b3d608713d5768d17660972b19f85da245c98a5da949eb065e63172172813b486a7a92b260e2b4b93146297e4d53d56b25121124955ac92e44f59246b154a49454547868891eb49063a8a567a3d4ad58c2b68f6125a7e95b599295c279a6294c9a09fd829f))
(br 97
(k 7 11 0xf524aed0be3fbf49f9123dc4e9da894fcd43e9237a9da0ff4f0ff3f4bd2a53c88dbd3f3dc224c17acbc44bb53f2129e222829fcbb9f93f918bb9785492a83846a55824f0bf3ba0e4498291a3c3426b0d3f68e18a7aaecb59fc869fb479f90d3f4f54169f030fa3b97e0ae3fcfca5cbcf64d5230bb2a65a769d51248d251fa51e5a756087697691cfc3e9724495b7b9772f2b24658244d1cbee5)
(br 145
(k 6 9 0xaf0c539682bf0b1869597290d54cfc2a45db965e2b2e521a80a4a64972a99fa1c9f94f085b0aa2accfe1a4fdca53e067b)
(br 151
(k 7 10 0x2ecb90bb7282b66ab954a242ecb9548b92edcaa517e5c8e52b4c52829aae4868bf9ab25123143592d4d4ea3cae54a3d52d14a40b9445c35829f056afcd67b9195253120a4b58a7ad6e420b93267e750ae8b868bf21aa4ae43a9ac2fede573ddca7b)
(k 6 12 0x46c3448b9472a949c8e54364a15b350852b4bf9ab2496a8212a4ebc4bf5066ab92224fcbf9ab1512494c926a1e682b93154a414e52a292a5a88c35829f)))))
(br 123
(br 129
(k 5 7 0xc31194ed6a61905276b530e6e9f1235a9351575ac8dca2d60acf)
(br 114
(k 6 9 0x19ea12ac4c9864694233d5630d7e731722b4c5468cf50880a7ccf55851d16ab33c92907a0a7c5cb0d7e8503e8eacf5084450167cdc67c8d6a14244b3d5616640516cf0cf45b0c7ea5aa0a7d7ea9)
(br 144
(k 6 9 0x4757e16b1d3d64707010a78a2d8ac35f854cb51967c4c1f43990a9d3b63221cab2d460a46c33b5ea17e9da7cc333e4b05)
(k 7 11 0x50519157391da7aaa4325fa325ea1327313af18289f23a82b3c3dc8d6a3d448d2248cf7051ea7e90748e0a851922adfaa963d2446482a3293ad53e464b36789f0a192b3c679664fad45a98e4fb0e6e2d4ed33cc79183d6b656d129f1124653ecf558ab30c7e83dad566cf20a2b4957ea7d7f35))))
(br 129
(br 103
(k 6 8 0x10523a808a10719aad6324660a4c486a545083fd5d6b4911b0191b9498a3226a9d162858690d2d52af1)
(br 79
(k 6 9 0x2327ac1480a0a8c898a6a6ba58b31ae6e4149dcddeab515a21b054ddeac91661734f18a4c96b3741d5311d98c5cd6f1)
(k 7 12 0x5d98a1eb23618b92ec424991f5cab71237ab0d4243461bd59216f410f59196eb502351d7ab24af170a12b976c32fcfc5c8809eb1719241de245deab708989a9ec3a58788fd2b4f56498b171eab7136c39b94d4f50d1158bbd4649723d5013d9874f919fc1eab541498a0ef18b89b4dd868f)))
(br 131
(br 145
(k 6 8 0x2cce52428b87b86bc45baa43d878c356eaf054b0d177aafc2cc95828958684acf52511b0d7683892ab5405cacf)
(br 105
(k 5 7 0x3f4f54342fdeaa928ee508ebd5523d58e4161ac313a4694b505294cdfa4150d28ea7c95e317)
(br 95
(k 7 12 0x8b8469ae764141ae4a99cec78c5d022673b1fb17648fd3c68e9f2824f8aea390521a215faf18bb0c9e91a415fa11786a5482a4aa6a7ab578b3c868a97e82967d214d6474ff177a9170b59fced1916b050852e9fa3ed05cab7)
(k 7 13 0x49d3982a7c5793f3b1413f88abc53f1702d4a172ce60a455052770d78b3c3b41fa809fd933b076ad4c99fd1d3e16a76d4c284c92d67f3b5b84f5413fa1c80a4a9ea7ca110e8d0b77a9dab50b727e4af10b32a4fe204a9438ed3f501277254fb262e3f505475211da8289ca62ed5ab94406722d44ab267a4f44795a4ab24a192c5d9f4b))))
(k 7 11 0x4ee7eab30c30e6ea3b3c679092d4c39b84b552c35fcbc324728a9aae6b199f88694159b4e5e26b196790d82bb4192ab28ec347861c144495ac9186d319230dca4558e12a44d0552ab9f93721aa488aacce59e8953955ad39784495a4aaac548ad59b259e434e5115a3aac648a0c555272b0c2833f54adc1d52554875254995992572b3d7efd061a3c61afc3b6625853d2fc8b8acbe1af1))))))))
(br 89
(br 76
(br 122
(br 105
(k 5 7 0x48c8f8de255014fc0c98925728bf41443d2c929921d525968b5274bb829be930b)
(br 95
(k 6 9 0x48c3dabcb79053c68e8b25a57a1a09196aa49698496c9e930b064c2e5a82a46908fd9abdc0f6b51f692bb)
(k 7 12 0x85aec4057723176619422168ba5485a2ebb37c140792fa7586f110b3c4819770537822cbb859bc7b0ca2e976870bec3a58ef19caf10ebb91ad44faac4fa769789f8b83dcb6164f477a932f2064354985c14de4144fbdd563dc9e9ee8599c7310b3dcf6af9181f4918193c730be42cde4bc86a5b0b77a2c9ca5a928de4bc9ca5b0b3dabe96c9)))
(br 114
(k 7 11 0x10d18e39977010c74aa1a809bc7b87bc9484a0b3d3b52a0ce39a1c7b1de81aed5a4b53d80ad43394b4586f6384065acf2264065a4be0a6f203235da84898cf8084b52392a02cf7b83c9cc8b24a868953de02c777aac2b5054745692afda4897c4e7a216fd9286f27e02d3)
(br 118
(k 7 11 0x1a6648d3528814d60a42507226a15a8a12d4f134c0e6b582a12c94acf442cf134ca1529215a8699e2fd9a8b54acc491a5a2430b698bb508a5a430b648f712a67c1de223e4fa16c910b9cb1c9faee0b250bb829e21b4612bc78a2c319cc3e8ea0aa8b4aaa5930d)
(br 126
(k 7 10 0xab34d0517e2ac3dd16c9226d32fe6a34c22e2643b24a9a2e116c985afe4aad1a6449412ed421a655ab4459135da86922ac85a5e5da8443b4e62524d315669ab49da2e85a864a25e5da849ea82c980a9418ea113d609be0a788cf55833a1c41541859bc639ec33d0ba58cf78a2d7e45d2f2021be6292c2da695)
(k 7 11 0xf79a864c245fbdc45e0ef192ab4848508a597e7b56c75ee4c448e0f257884abbc21ddf2d1431d80ad42bc2ba168b09b1ed8e39916956488997e2fc6f48d76ad17e2bc8b67a55e30d18630d6a2fd2a0e2b512b9ea564a8689513e81a6aa48be2acc32fd2b3d18655a465f9273c56a52c948f97e4e473a4c05ef05)))))
(br 86
(br 120
(k 6 9 0xf71bc9296a5da1c22d921ee8b5faac7aa82768484fa4a9fe4a21c952fd6a9f08b17e9192adc1bd4a22c9294a7f2fd6e3bc92afc7ed050e0fe8717e69a553e3d483c956317)
(br 123
(k 6 9 0x19ebf14b42d16c92ac42c1ed22cf27d7e216bf26aa4b3c5fa2d57250fe3d8755488b122cf5588b27c54a5592ed095679032a50e4f956b5)
(br 119
(k 6 8 0x819354de12cf1da84916ab12a1cc818e6cf43ad44d4a53d5122dcab42d164d5253d454c350343884bb5253d44588b54c352ac9)
(k 7 12 0x10916e4fb4c48d0e4fad433d564bc5ba5f1313e5294137a55a62248b44c9a88b52a4a8764844c74cf27c324b792d4ca0cbc92c5c3264a5052b0b5fbf42dccfa5976116c925ed37e85892ad32424ab261612ab508792a26125a59fc732a52ac983bb45a9172d44ab24d317e5a92a2fd5992c8e0e0bb4392ab51274ab24a482ae52b54ab4c458872ad224aafe16f5))))
(br 96
(k 7 10 0x3bcf70d3216bf9285bafdca3bcd35e8c321c7b887778c3325ea7d5aa6c5f844b4d7a2e4f51727aa056a9f1053d5a63dc3f8be4fbd56a9d08727a9f779ee216c348dea21621c7b91bd497a160c30ba093efd5f86f06550616872169f1239290742d6af56983ea2f0d3dc247079e91786bd5921bc42cde20e6f4f986fd09f61bdc4593d8b83dcf56a0db354e436a0f3d61bd60a95)
(br 91
(br 78
(k 6 11 0x172d37e90776a94a0a12589561fa7d3b5a6e50ed69bd49189ea827f27a8b4047885d3996f27d24de0f67d149a7a826f69835d24ed2823b4c39fbc6261494353d3d4ff3f26f6f037dad871f33e0705)
(k 7 12 0x24abf1255fac44957e69aa41fe4a77a842c5221d4829b444cea369fd4220e7ab24d31ea44c87509a67554bb45885fa455212f415223ac2483bb48297e4d897aa47f439f542e517e1a6894f8d32fc77aad22bd15645ced488fd3b45894127c893d4de76c145ca4a769eaf13f897c1433c82ddd727abc5163c4293413ea2e2464afd24af512244bb5a6a5))
(br 126
(br 61
(k 7 13 0x296ed2ec37b0c49572295252ecc3508a512b838cfa4a5411f9ea7586a111f53d2fa4ae4df052760de9d6184aa0a9d67bc4494f54887d5083ed25012172552b2445a3e67882c7e1613ac31da9f33deeab02569682c7c43549a5a0b4f858449eb490bb9ec4e5ed3092a44a592754e82955e8978de30e6a9539542bf)
(k 7 13 0x8292a6f1a65f905292c937c2c10164943372fcd39784954a50b4c548a9a9afe16870de255e224aa5648955fb3c20a9d284de0faa92857ec308727e8b529423d4a1488f54e9411ca1bc81a4c2d2aab1251d443b95422fc5fa6c929a62457e9f08f93e42d7e9192aad7a1868b95342e4abf10b92b4c2ac9f5f90561a852a4144f986f113ed3116619ee3c52a82aad3a71))
(br 61
(br 131
(k 7 10 0xa13c476ad4769eec92fc3c4b516ac93fcec4163e1535aa84955fb0c3c53b4756a2d5ca24a952744aed6204c9a9ad60a20a4a9bc5a892c16574b76b3c1be0a6990549482a4abf7b886b245aafc52e72d37a83956a64d2c52dca6f76c2c0ed52bc4fe494f53b5011db0b24af7578911caa11257ba557f23)
(k 6 8 0x22a1db19405cabd21a7686d829e2951de78a0a4650534cf176a945c8b94053e0fb014d903405053c52ab5))
(k 7 10 0xb50a4d2d235ac945a93b0513b4961a187054e89b30c9f274679864fd356af119e33c9f34c4393ebfa388cced05378495425ab3e46e510b4399e4f885a1c4c4fe43b3c495925aa7e961424ab3e4620a5893e414f14a9427f139829e29d10567a2cdeed)))))))
(br 97
(br 77
(br 74
(k 7 11 0x40d6b0704f8789d58881b4c7f5a9ec26a19457a5a72819b56a3f432b3c868ca5a9b552990318f4c91fa26a9986995523f50520af54344f8f74163e5f99f2507b2b90f0f5583dcf52bd348aaf498bb56a8501ca8195c3ea74de3fbecd358872a06f71059e8fa4ebd56ac1)
(br 128
(k 6 9 0x2d4c517f5313a3dd7ac718a3157e82c34679f68793d52cf22a57e4e5237b8b582b949185ab94f59b8fda59239e872cc54b16b3d3c891ad5ef03)
(br 56
(k 7 12 0x11d3f47b98e47e070523a5e9fa769cb310305ee7dcd57a2f44296b2121f3576883923a4a349d18e90a6aed8287bad482b05cb190bd4389d2ae0a1db354144c51a96b95630d0a12c5da1357b9e29f5a83cac4a69eeb5728fd14742976fb0ab4296af75ec94818c740c9d1ca21e06b53684e9035ab4cf731c5a9fcf64492141490ad4b12fe0e2c47294d27f1d81ad582f5)
(br 146
(k 7 12 0x2a45f9ee82a6aa118e4fc99548c126aa1123439237b891cfd7ea942bd4869355096224219ea17ba1552ed1e228e3fbecf74f8f53ec91bdc3dd0a4592333c1d52b50f74f8f186b1416254c3dea7e8b11629f9ec5d962c17d85896a7b33cc17bb947e860d1c60aedf60ca85305eebd)
(br 155
(k 7 11 0x9f16a58b948aaf4c70795a963030f140cf543a0a3d57e13e638ceab13eb521a21cbf7aaa49a8516a7298a1a62a503338b53f9b5ea99036c14f57289f20a6d19e06b70e50ff057d8e50fab57b84f87f72ad5eac1)
(k 7 12 0xf783b14395ef31135739e227ef125e9fb9e0b0d131869214d5ee34d2383bd43a91a2fd0a3c4fd1765896b053e9053f54240c8190d87bc58a20ad30c542afc5886d548829b5770f7a881ad47d8b14160678a3c628b57a9cab716a6286d14d414dab57aa643de3a26af18689a8fb97a1c5abdc8ea1a9aafdea2d4c918ea182a143ddca0fab17ab041ed427290782883aa4f7152bf7abf49b49))))))
(br 79
(br 125
(k 7 11 0x24b471fc3fcc4cf11751ce707086a8f071355a922cf3984c56a6d225a68f131225a62d50716acf398cf224fe992b60fd9aa85ee21a4164ad312a7f17e508bf4acc4da28e7b9ce0e17e4ab4c7f448ed3f4829fa76c950d67a1434e0a44882bd48bc9486a4abd4a8fd2d4e50de88c1572c1)
(k 7 12 0x23c9887944882c351eed12a3c97e828c9225321a73117f1547982f515669a0a3b9ea45d0d5fbf4172fd3d4f24a91f33e0b032424aa0a20a3ea1af120aa0bf4285057e9e28b5fc1c299ea4c57e8395b0fd5fb3c3c9fb3117f07428b519e44aacbf4c8a1ad4829035aae582f7))
(br 85
(br 71
(k 6 10 0x3b4fd34c3157628e73b14879ce9545c3421a8c9131342dda21489aec5fc55fa20244aedf6bd26239d0b8a99e214449fa80af430ad5a649492d4d2b1f73f5d94f39c98c3d16e5)
(br 76
(k 6 8 0x23e9597c4ab3c7298e2fcc74a9ec878f512a891fb3f2f8f751c7ea0ae75f8bf1fa9567a2c12afd3ee7e42d4139c63c163e43419deaa91ce8b5f84abf4b53959e77)
(br 66
(k 7 10 0x82bdc5dbec5c9424a8e73ecef3f1314fc50b1d0e378495db41414ef1f1724acfd3d47ab1d423ed2b0f691bd52a3d45e913458f56392a4750d3d5526f44c3c458434dea9449421cc7b9fa82a2d2a1fa82ae4a12461cdf682a54eecf21a1ec389cca89dd1a1159aa7efd50826a98d4cf63bbdc3f6861b4cf7d882b3cee22afd959cd2a1fb313d4172cf7ed0d2b1fa7bc4d16bf)
(k 6 10 0x39512bd1ca5a9722ec7ba2d8a8d18e2f91687a541c4a94688d5c846b1d4227e5f9b4cf25643d058f85f1dc2f2de579f89d678a127e8b5f9ed2afd))))
(br 80
(br 69
(k 7 11 0x7ecfccf0f79aa5651d4f819bc7aa0a4adfa4d5174ae5e2067a87aaa5fa5f9f87aad4b947837c14ed67d2c2147aaed8e414fd3d62e23a769fa17dea8554c3c8391d2271581895b3cbb828bb7eb9c51d157e88aa3a7a810e6a871bdfa8554862bc4478f14c90af508d8abf62ebf)
(k 7 11 0x44c5d97c7aa0b1f27a4e9fa1077ea152a12b051234dc767dbd49ea2698a9e8fbf6063b43e93af529a4fdda40e2a29a76cfdea852061d66a4f47dc960e1cf3f45d038abf55213f2fbd42162afd63a1c5a8fb5d88ad1c838e78ac5c7a9fa76a2ad34a8c519f053d4fd0f54296a8127a16b1d1fb35898bb829b4828b57a9357ea560651c4150abb1055dbd58e8f))
(br 84
(br 69
(k 7 11 0x3c4e71cf070f12d50acf16a2dc20e873dcbe21cf767a15e2b91da3b4f56490d7388399f0f21a7eb9d329506f4290d41c4350b13255ce890b0a34be678b51f4895b8f521a26a657ea55320cf92a62f7131494b98a9314960e12b311e32567bf483bd50abf)
(k 6 10 0x1628526439cbe5c8995f912b720234dea214429ca9d5c84350a728d37aa7472821b24d37aa64fa5043b5eac91ea76ad412387bd50733ce6994a8ed3d51287))
(br 78
(br 91
(k 7 10 0x31423c899ec1482bd43d56a788f53e8f13d512811ce29642c3ce73e93d18a7aa0b490de73c351e226f139c738de0fee72066f9ec151221a62a0af15ca2c73887103369fc8b5c87b1ea82c8cfa34ce722c879ce829b51ee5)
(br 71
(k 7 10 0x315051cee512a3f57a20b5951dca31dda7917a63a3441d7a4152a458fd3b505639bc21d05398829ce0639c1be0b031ea89a0ae54592706f959cc37c0d2a0ed38c65015ead43d61e4c5f67384150f86bb44d60a87bd58e21a9a8e6fb20eed5e883c1419e839cdf6415ce6510541c17662f539ad52ab1)
(k 7 11 0x2d48914f21a82c1c7dbd50a0378bae79ec14fd16af560a544e60a76832cd440cbee50ca957e87b2f47e8f6c721a7e90782a550a18e4abf582b920e304fa1bc379c4c14a85a871215e34b10d788f19a9db0f16a87844a14c141e0a10b0d789bd728b)))
(br 76
(k 7 11 0x1cc7f7d87bc8e0a95086a352ae51f65f9ca2fd2af507abc516474e51dc8390f39cbf2fa2d8a17ea5bd47a8f58ea044f505475eb031378093f23ac17ab951e1027f103b588f99f3d739cc7d93d809ea8187b6987d85d7ad3410cda41ccf2ecf4e68f139878a6a7af5a59ce11e2f99f3d39e068b4aad47e9ea868449fc6289bbd56a8f8188094b7a8485eaf15fad439cbf44b151648c7ab05cab7)
(k 7 11 0xed1da7b0728bf829ea6fa697a262fb13f918a8afe6b0586837c145661a9f994b576a148a90d729ee1cf3d4360a2d5eac11da12b399f60a0e6434fefb0fe21acf41ce6e73287f4687b105679cd7e414fb28ef53b48193d7d93176931455ea41498bd692414a3bd4ed839cd6a8f))))))))
(br 105
(br 79
(br 96
(k 6 11 0x4751511222f3d4ac142f5125684d52b738ec92c5cbf4abf403b2fd2afd456622d4ad8cbfc255fa8690d1173fa1a958285652b1792bec30a4a4c84aa421c49582ab3035a9473fc99aa23acbdf6f5)
(br 82
(k 6 11 0x1f65ea247d2545a9122d54217a5894982c64f51f63c96282c94fa850fb465252557a1fe81a16f5216928617ac156a8f0ff8c9033f542454ed3f49eab6a4c1512415eab70fe4a962ad)
(br 138
(k 7 13 0x2fc4492abd17a5a9ec548ab648a11ea508fa872030509b4acda955a8929253c9f489266955e9251daa127e95a55623f4a0a629abfd7e8512b4a876b1d5224aa95f87d2030912aed4957a4d52b1479e90e8292b035aa3c3e8fd3b4f59583b47d72bfeb6b7)
(br 68
(k 6 9 0x42aac7aaa44a90a57886a555ac91fa769ea2b69d82adc4288ca1e6a2329e9348ca42712230172898a6afd4aaf41ca7e97a5b0855e93172a6dfe2a4850bd4790a5696c5e9edf6bf)
(br 152
(k 7 12 0x1e56a8f15a5a97e8d0b556a545696e1da871da955a8fb58886bec50bf57e8510a16a5fa1536324b72f48587980ad480afd1e2f48189b43ad4b11621eaff5aafce21dab107e95dfebf5083fcfb42ac4bf568c913d80ad43f5febf4a9b417ea14293a404715e8b11f6bf568712848c9ea395420c2e540d3679142b11350dae57fafd6a217251ea7ea647aad478a16ed3ed2a7b)
(k 7 12 0x12afd16b052422d4ed8ca02ff22e5a84a95a47ad4b613b8c9ea80ad537031fe1c5014968e24abd2d4ae3f8465114956a5fa3c2c496852b4b60a12550a5689a90a81c151eb508556af4c6fb13ba79358f87a95b2f7d8809eb5b2027f16e5697e1e56b1f7f8ad1db194345ec042f5db2516af58588285abd5fe2153915a7acbcff7dd6c56a1a3f5053ee4a3fc649fefb7a8b528495809fca090573c7e7e7b))))))
(br 85
(br 127
(k 6 10 0x5acfe2a7a8f576aa442484b9c3bac66a4269240480ad4ed9faf4486923b4b52f8b55c92a2d5ea1dc4c5da2b56b3f898a3a9e7716a4f5333f80b947e9330e24abb50a4c472c0532c7)
(k 7 11 0x9aa5672d1cad8ee63c7c86a0212b4114128c95fa2550d144a976cfc8892a8995b82815abbac9530d76863ab69513f31e771324b057e93518e5aa54549772112a63c15eb0f17a1eb0f1fa7aabc2d54b728a54c52a82a3ea629f0d21ea7b944ac84ee2643d6b70f1ea2629576c7d8f0b05097649572e524a23e96bd24a4257a957e844972e52560ae7))
(br 77
(br 115
(k 6 8 0x952a4568ad848e54ca4abb0ad255fa2564a13dada8e7726f0384af42f4e598a7a4552a12583a2a9582843a84ad25606b5)
(br 127
(k 7 11 0xe51ca54cc44c9ca63bd4395421cab1568bf7a8fd18f050bf5498ef510ea08bf4151a3d962e526d24588f55a98e262b512d4c542bf2c5ca52476a2b191f62c5da5acc57a71131428b52a5321fb3116af56085e9827740cde3ec64ab4b11cabf13d20f3172a06b53da542a58e142bb11a4f53227f4b20b394f4f6b57284397ee525a9ed4d7b01)
(k 6 8 0xf54043d6423c61a72c1c5dc0ca78af2fe0e2735b8787da5476871255f6bd31e5e7b0e5a78e52fe0e4042a6b6f5878fd18e54bd40f6bd2785e9c4959fbee5e87)))
(br 87
(k 7 11 0xeef541c3f5424c95a4a8a526452ab42554f3f8891629535c1cdf1722a52925768c77a856c3483c5cc737c2c509728695206b83ad52a5eb9c22e76a761a435013b4f554835a2476a3d7ab71224e8fd24aed14a4650d4f67efb5e886a4aed3d58e7b)
(br 91
(br 71
(k 7 11 0x13176a74829054ca1241482bd56b030ed4056a1fb4142421626ed4955a3fcfd3b54abd14a8a88186d4b69280a65ea3d64a3fd010d6f55a8f5435daa913223af55a9da9288186d7fad4ed9886f3b47d2862a54c6315a3d525405326b8390520a5b1ea6b5288ca7a989722d509a4dcc2d67ea9c1c4056a76d6cf6e5)
(br 61
(k 6 9 0x1032f43b56256d7ee50fd5e8b972a943d56a21c3b1db5b72a845e9ca2b6f540c56e0e8fa02e53e88290f3fdea80b94a4a028fa27035a8adb95da9d)
(br 67
(k 7 11 0x7aa248183ebd55272a643fce540e324bdea0ed7aaa48a9da7eaf5122065b1177f9ad72a52b6394809eaa9358f12a47a9cd12434fd414378fae55ca74818f53b55227a56cb6451eb2f72a844360654876a844eae5cab1)
(k 7 10 0xb12f4839075fb941fa76af512a50fd3d458ad6061dab12fdcaa10e75060a43476a2ee55887d17ca5204bd182772d8812f4b790a3d50141672e535a7427afd414f5818a140490a7a414da529f482976710b5569adca99))))
(br 93
(k 7 11 0x24abd17e2b426292bb50ae558a847a95a2e5022848911aad3d5ca5ea9456882d25017a8a14084956289a843887b92a26ad1428972a643eca91ca81c6481bd47ea243f606549cab952820292aa5ea7d22532870809ea7b7284c8f6e51fe85af55a2161edfee550880d34f517f0b0fa5a9ea4f4893d67e978fb435013d6a685a1d528f)
(k 6 10 0xfd3d4ed5284de1aed54c2c394bd7f87297aad284f61054544350afb21af14aac42158e2148b87b7fbf5caa124a4fe2a4d53f7a86f1f4fb868fb3fd531537ac2d1e27ef54caa50ebf)))))))
(br 93
(br 137
(br 85
(br 41
(k 6 10 0x3fd167b454779fe892a6cf1fe4f505434ed9f850a162a0ef4728f6154d9e450ad528852b512314ad18a894cc843b5de1ec89a987dcfe8e3f4ed11b157f99e71)
(k 7 9 0x1db470bd38a3c2367e8727e9d9fe6b2563c4ed3fe7e264ed424ff779ec1e27dcfc8aafe8e2d4ed1125293c2254a5a9415697dfe8b0ff7297a265de0b5778b55e9c51e51c33bfc568ff44c84a39152d5fe71458712829aab4c71124d541628e556cfc4788b56d1c2d4da3ed1252d4d0e33))
(br 67
(k 7 9 0xf13ed032f4e51e27d97a81a444087fab5162b5053edca63a64788ad1f689469531fa7fab43fdf6e55f89fcbd5322a7d08d47ae43fe623fd9ead5aaa4728ff2e56a1dae582903789053c4fd3b61e28f032a6ff27ea9cbdf6a5)
(k 7 10 0xbd3947e9da82a2cef0ed5ec3c72afc4c95a50856a94a0a24de1c51e2947d91aad2844c95a4854a6f4584854a56a2c72ad4285de285caed3dbfc2355215a90bed4a2b471508b543ca9a8efb2fd322a43b5427147b3c6294a828a53144c890c3d16494a537ab5e223c3898a22d5a995a8769093b4f6ef2a542b7)))
(br 129
(br 130
(k 6 12 0x39cfb0f6738e5a09f6a11624fd6a01bcda8f5abd4c5225322144f4de46a24c50ff37bd54a47c1be82468b7dccf6ff48c3956e7fcfc4acfb428fb47b3d43491f67e8879e83d99e8523d42b9)
(k 7 11 0xb51237abc4434f59f8fd43452bd69efb0b998a1ae7099788cf133235a91708d52b3df61faa5265ce2dc5ba6c4056ea516a405ca629ea993c8fb39c468ad295ce3d56b490a57d9235ac047396ab943cf426c995694a33df627aa5738a510e3bd6e3d4b752a6c7798a3ed237aa656b210a4bd4aba9eef8c8f57887288d0feb57ad24b9918e54544cc35ce39472a6b0d16d8bbd5f6b1))
(br 145
(br 77
(k 7 10 0x72bd47a9cf0d10d789197f88d2fc87ad5ea21a991cac17dd24729da1feed9882c692e57d8fb3fdea3b45ebee1a7117a3d4fb7294733cbf43c78d3e1a6382f5f7619fc947a96a4158e2dd7a2161a0a9cf53242bfdcb01)
(br 76
(k 6 9 0xed434195ea4352517e2350ef53e82fbd47dc955aa927a2253da48388befb868388befb27aff7a8fb92896994f522450cf602e510539602c7)
(k 7 13 0xbd1da2b5f70d202e52027a8ff434fb08943bd55aa9152639ca17a613ec416321fee57a8f5414fb928a6a16027d0ff3ed0a60ae47f9f65eab50e232ff4147288d8bbd4639ca8bc045c90afb44a946294a2acb1868a5638fb4057a4345fbd4869eab7548789f676a1c9a9ea92ac4868bf7a8f192aa4495f6bd56a442fd526383b4f2494f5588ab5fa15caa1)))
(br 153
(br 57
(k 7 10 0x17e8b132870994597c5095627aa1738e745d7f151ce43cfb39e5e3ece71ea8f9feab908b72a4379f6ad2650e3947fa14395fead5fa242fd522e5da0fd73aa5ca2a4995a82fe1e54df6a9394ef56b3c5f8ff7d862a65cec1)
(br 49
(k 7 11 0x10f1fe2156290aac7f9567d9ce15a80a330f39c509525295afb978e719e73bee428b1fe588789da7aac61e27a98a93210f221aad58b3df69b10d2a7193d43d55286ab61e22487a9456bfc5295216aa956b3df62f4225ca99112262fd56aa5ce87)
(k 6 10 0x454c12f44498299292928abc853d77a95ce1125ca94a11fa508b54cafd9e8b0bf1de6f7f86f2fd9e9b10a448a52158e242891628d3b89f99e7fc843fe628a8e567afd16ab)))
(br 57
(br 169
(k 7 14 0x8697b0f082a025fa85caff13250bbc0bf50b95fe778789421de80bfd6b4b2ac7e8a14cb9c4396221e5e2c4877fbec8b8ad2a5febf36cc45497a778a92b4a18b8af2acc52b4a1848ff1cebd21eab0712e55a877d8ef4ca247f8ff829f608b56bfd7e18a9973b048684d5f692aa5fa768ff21eed0b949552fb3bd5a132ef1fe4f602a95a90513256ad4bf2ac54936494a4a7b0d4cb9dcacf)
(br 161
(k 6 8 0x3947da4272b3c72a430b19e7e97a33dcae70b52ace74c8a133ce716e4caacf2ef0b18797e2fe2a1e50521c43afd1239cbf6085faa4992b59f17)
(k 7 10 0x33d36e73ec525ce19f477d9dc8284359efba390d979194047dd25fe8b149142b973838b9438a244cb05ff2b2965f87ea0b2b738a0a628903ec9532c10b156b3df7170ad4c8ad11e56932b539c8aa865e16acf2dcab359594bc73a5f3d1fe4c6162d65f4d16e448c560d04f2ef)))
(br 49
(br 161
(k 6 12 0xcf13290962ab0ad3d62e14a26d6a6291d56bc43b6a68bbd6423c4ed22ef5588f510f1782c3c87a8e0ad87a1e2e4844593705152872c59efb16290850936e58287eaa50ee7)
(br 125
(k 6 9 0x19e8d10542a24284a567a2c1e5fe14ac1214ad67a6c4c8855286095aa558889305ce0a12253305485fe17244a94a1242ad679fc3fd3639d2f43cff568ad44892a030f10aff528a52a454ab59e87)
(k 7 12 0x1ec879ea0aff1124893242562ab1e28092d4d5ea16a789db191db0d4065e3b44954a6290d4955af10874d889305324954af5909254344955af113586a4aed26a7694a60bd5623d50d21a265eb4913650c94429330182c3c435059289ea42ff3f66242443bf44cc15124144d612ad15afd678c5494fd41462a6582e7)))
(k 7 10 0x11e792fc4861e5f9ec4161e152fd5f85fa0a58a3c76a0a8b7db3c4fd36e727e5e890a24bf6385c9e4b17790520a891fa7a97a729de8d3b890cfc7aa0a484af0f3bd4717e82b3d162c4bd1129fa8e85b947a8f558bbd1eab)))))))
(br 85
(br 137
(br 69
(br 138
(k 5 8 0x404f13f68ebf0b9768f1415417ecfcef0e54d68e4d666ff)
(br 82
(k 6 8 0x1013f4ff21e2e473a2464ab5ff3313b879253b463992fd9f95c3b89ea563f5199ab251e7787ed05fef7)
(k 7 10 0x873fc3c58a5708523af1998c92f47db14ae6d0570c52bcee7e0af3b39e1e21e5f8bf3dcedee2caed3f4214adb2b945a97a739523de97357fcc441499c761e738bfa3872cf5051f673a8282cd5fe2eef70fd396763dcc53963a9ac3cb2a6a595caff988a0bfc9a8d241535a08ed8ed1c869fa3f6823f4f18eccc215921fa76a157a6295e7e89)))
(br 99
(k 5 8 0xa55052b2514a474fd448ff998f74140a65750bf4a592a145291220a6d22482a94ee99)
(br 51
(k 7 9 0xf73d15b2519eed18a5f9fe4159f2b1722e5fa3b44a972fd9f93f8a89512b769fab95289fa3c8e9fa769dd9ea927e54c9523c7ea3a855c8ff1ff151ff3f628ed077b7a4e9fd2487a7f59212768ad5ad4d9ee5)
(k 7 10 0x2545ecd47d9725fb94c50a9b957e4e8fd54cc421572243251414795a3dbb57a62a947e9da77876a155272b3c99a7e1fb33494ed529091daffad87715a2fd0ae51daa96792b05aa3d4abd0b57f97e11eb567b943b452d1eb567bbdee5b))))
(br 145
(br 119
(k 7 10 0xacc94a7a86ed1db5b16e26d32af12513785bb50a56c62c2d32c704ab24c54c96e21f5b908ed24b0f14180c9e962d5251f72721737ac9cc3b52556c7aa3a92aa492c050a494b55692518f2d2a44951d63c0532f7)
(br 99
(k 5 6 0x21e8514b87a64ed2325048ea66022fe4af723241442b9602ff)
(br 159
(k 5 7 0x3b52529a92c044f602ff0b9729524d53d4957a6795efb)
(br 49
(k 6 8 0x9b8e57bb3c5664a1365ebde9220276b3e863d480af454b94789530dadc3c5e8a99095720254d6dcaff)
(k 7 13 0x2fc8690d5fa542161a7a94aa91fe7daf4678fb5f8f1404f507b9f6e52f50a132f554afccf3395e2f4951f6bf12a4355272b3c56e1a1ca5e9e64b0f39d4c5789d2025ca15ca1eabf202869eeb95487f9ee855e824a857bafc728a9436aecf2b29885ed4c859ef57a485ec2c80b3e862f454b9499c36b70f1523b5355e95b72bfce677)))))
(br 57
(br 103
(k 7 9 0xb910aad2a476a0a7ea544e96a4143fe7aed4a8851da9556c844151a2c5054e8768bf7da155a495333b4a9a6e2a68efb4ac342fe1a80912214b11fe4f602b54a8f7266ff56b94255925c8955683fe7a56a556aef)
(br 138
(k 5 6 0x4348297a5fb9c4a97a628f518b0172bfc2e49aa82c54296eef)
(br 152
(k 7 10 0x17262a7c7d9fabf7b88526480adddf531e27d8e51334aaa47dae44488b5f92abd7eb9c76a1a3b57a264649da8577c2c314bf2f4a917e959594d908b2d24bb941b7d35ca4ac7a9daef1622557ee50fb5fcd686ff)
(br 68
(k 7 12 0x15b413ec56bb45790b779353949aa82ef7fb1490a1a15b412a6ed77b24888e222d5a42af410a9abeea615b3d4d5febf26676a827f9deb70bd858c52f5ee42e3e42c809014a98a3b57264876c856f53879093ed7e15ae5242c91cac50c538a022030f3ed2abd7f83ed8aff0f77d93d848b776d4ddf4d)
(k 6 11 0x11f4fc2c314629c53e405ca31495afd2aff1de4ace518aef7fd0c2bcbf7b8464ad2fedf434ac5fd6e1e3dc5692a5cbb63e424ed4f462bdddf53)))))
(br 153
(br 41
(k 7 11 0x2f43c51623552b9045c557a46afc509ea62a022d4f54950d789529910e488a545845c850d78ab4738c7404b95285ccfc63a2463972a533e4242cff31ccf588a94044f98e729fa808f53f5533115a3f5723f4a992b3dee39cff1cf3f18e3fce745c547ea1a72b3d7e85)
(k 7 12 0xa788fa6ea63fc788a0a55017fa6e7e10242bfe566717a29433e92fd5491fa98a91417f91d67a16562b4854fbdcc7072d04bf3d4a0c05fe2fdce4f5211fe67bdc738fd395febf95890c2c568f55fbfe868b0fd5e8cf7d8f1454fd738cf1fae712a15a9545bfe7a3ec7d9ea26ca0a54ce3d5522265aff90885588cf0c73154a44a647f8fd0a25055280d3487c7512404b9528fb26d2b67a15ee63))
(br 161
(br 49
(k 7 11 0xef394bd23ea385ebf5ce3fc7fbc4e73ee7a950952b4c523af5878ef8493f39df7210ad3b6127dac48f8c93153e0da9510a892964272c144950172880a0a7fad47fbb44d4eefb4a8ed579211e27d90f3fdda7ea5492a027d8e57fc1516cf)
(k 7 11 0xef14ae71fe3fd4a8ad1c2a4ff1ea264856295aefa68a93bc849055ab9e7e8ac7c225de3952129690bbd0a5483c962ef1db2198863d24e510eef414768c52e4ad77c854a8ac2c404ee3b525405ca2a55e4845cc1472afd16cf))
(br 123
(k 7 11 0x1013d592951327db144f8c52d45490ac94784ab24c53dcc4414fd428c531d3220a7ea14b93142a66abd7d8c72f4b976a244c8950ef018795e3b499215de0e55c97b193d4809dec947a948290520a855a9192e5dacf)
(k 7 10 0x13f43c73c7c47a1e8b2bc27d3f458629eca557cf45c98eb10adc3de27a85691233cfdf72119262a0243c9f3d8852e4c5448af31d4b052027e96a404ef8484ac3dda2543f52a8b7d87da54af139479254052b42a2e0acf)))))))
(br 77
(br 129
(br 90
(k 7 10 0x1494392af54744ac147b8b70d68aa7e6e13ef7808994ab140faef1627b9c6322147b4a83d96f3d80af44f9de7f8ff27ca4a1cb60e277e35ee16c1e66e23c4aa149ea3a792da7c4692a3e9be7618a3eb941f562f53bd6e27ca5a0a4abfc454f585bbd16c1)
(k 7 11 0x1823fd8a5ec64f108b1bd83052168ea2a7ea0ac91e2508c920ac131533230fd2b5924647eb250560877c8cc90fd4a9dee75ed04919422b592828569194dd3d778ad4aaf5cf0909aaf445b068e3040ce873ddde53cdebd91890a1a7e9353892a4353d77af5cefb))
(br 125
(br 145
(k 6 9 0xed182f531417e95588f157c3424282bfd822157ee512a72a4a13cbf3dd0abd24a8687aa1abf1dacf4c892b3d5aa921a2d492ab592214f75e896ab2e549582ef)
(br 57
(k 7 10 0xff0ad7f9cebd22451cc5325ce3d5050f5316a7210e262b95ff070779caffa99533f9ee7b0e543553a385fa5b531ee5e484ef314a9b9425b5390bd5057fb044e92a1fabf548950c11ed2b0d58849592950c94ac844ac34a9bbd5acf)
(k 7 12 0xf70c1458ed54b3c5292f0a957d4d3e0779ca872f4cf537f852a2c56aa59f331e2429521ed6a27c7b13ead6282955a8b2d43587b41ca54387b2252a7ba1429507458ce41deea95e892a5e4bd169f1ea90a0aff60852b059e63)))
(br 57
(k 6 9 0xb51ce4fb1498bb49283d93eb56283d5fe4fad582e518a6088b2b4a964c34589ee25521649193b5015a9cebd0ad2d5921ce953dd7a3947aa4ac907acb46f3cad582ef)
(k 7 11 0xbf1fa84a4b490cf27dee76c8433d1616b053dd3ee51422f492b14f55fb1c4fa1a778cf192ef9b9533bc77a161e45442932a95f90d484ef18e3dddf371ee7298e3ddde19ef754c3c5ea1a8a8fd54afca7330e54358a23280a4a5490ab55e8ed43460b944b5febd16a25592434f55faa6a620a72a4af722aff152ed638c71322655256b243e992495cebd1ca7a90d8aa4ac117a4552524b2d60ad5df23))))
(br 129
(br 91
(k 6 9 0x2b46f9ec64729493bdeb4b1fa7aa023d5de3fe26c90b91e696434f5908b59e94789bc4448ff27a5ccfd3a17341528959c43cae53e224b92959f050c54169277a26e7)
(k 7 11 0x4048e88f2667aa12028c87b9e9f48e9ea1eaf756b245aa0a4493d4855ac11ce8c87bcd5f60e2b5324fb80af4739de324b5908a5ad49abedee1820f73fa4ad60ac513d6095a40515476961357298b3d2344d67ab58c91d434fd78850d1e60c64a785a9fa713068e1c47b305ff2b8280fda4d1e569cc149f905a3cd5f6b9))
(br 95
(k 6 10 0xf70f15a8fd54b3c152b567ccc3d9fe73c4c4498245c9615283982e720e870851b60e60a7ea63fd2f3dcf622e9aad426b537eaa59e73)
(k 7 13 0x5a88582b3cf74cc92a7a908428f67d2b4428a947b3d6a1e23d91252ab58a21462a941c65e90ab5822b43ea0238a1444aa57a0da528fa4151a4855b392a41fa6296a7116aada9bc5726325e7b856af44d65eb9988b9838711f42d4f6b9678829eab50d6c516f51e0ab92b5827313e738a96790718a568f72f183170954cd82e716a21ac14ab3ce6af))))))))))
(br 125
(br 131
(br 92
(br 134
(br 81
(k 6 9 0x4c43a92b4912a72d34728f14a98b5124a769337f90e495473fc7fa7ce749d2c3c92e51cff39d2625d868513a24305262ac9e5cab1)
(k 7 10 0x24e99a7c87a4ea58a999abc4f93a3045364e9d39860a1f2f51ca3cfd2ec313e4852981885c9c4fccce613ec524ee54b892a7e95d2c8c895468f33357a4c4bc8324e96276938788524282892d4e9642a4e7e2544f9c44392a18c6f5fab424d7e8599a068b046a2d5a548979ed5e4cc99bfc90a4e99c2d2e25ca9275862541bd5b330b14e8b1a690f3f15953d4b9893fa697526d3))
(br 146
(br 94
(k 4 5 0x3dc47926d3126549334fa2c27d0645926af)
(k 7 11 0x14b7ea8c21d5a29693295fa146a514a49ab6428b18642d262bca334c579462169369bf62e18673a5ea31474d2b6429507ea8e9622ca39f8c31cc9f9ee42cbf1e6668b95822cf62d5467d2662954649ab6429f0a324d5a12661cfdfa13e67a2c43a4cc327ea376aa42a50e4595e22e919ce875193317d7e93376a0c409daa34f8519f48cab42ebf44595e51bb526e5))
(k 7 10 0x1a48513e52ad44f946499e44452a2957a7289389321ca39cb9511b2bb43964e4be2e1cb279896d207752568b9bc51a9652fd22e49c34e7e93c6424e4e91851926ed8cce5ca24c24d469527e146f74f89345825e5ed325ef712e28c8b42cfeda7d0a31752a24c6f4f8ff1bc9345a764305)))
(br 146
(br 120
(k 7 12 0x1172c699a2d6acf13e518a927ca322ed3568b52944fab55ec90f95685aa2cf74f84aa4d5e29a8bc8457be50d51b140ff3f458f70a12d59e2b53b4fa2e6609b6793f33398951ee730a590b5356a2caf498932663c9ee9f0a0a4e9717518f510e8b91749a5449ab5a6bf1262a61e2a5ee698f53dc97c9d46c3)
(br 134
(k 7 10 0x58a0c931822fdca568e5549cc4285119449a66bf5686510fa986599afd528b17e4bd3612a73215262169356843afcc930d52d324625f4b0cf458cf4accce6182952f5062f456b25a64fc9daa7332168b93f9dd2d26af09f2b57e13e49a54ad608499e58a09f48b143aab499a4e84a5592a3)
(k 7 11 0x3f58227e7d5a97a14254ccd7e8b19e499870f071284728da7ea6c7b398c12f45a8fd4ab3d062f4c517a9549abc7b860a8caf8b8f53b4fd549f228c930a33e9fac134dca30c5295e54b4d7a2fc3d85697b4b49abc498bd7e92f84b4c97c3ea68f0af2669b10b99a4d7a3dd634cd17266f9398c92d49330caf45cf99c8f70c395c3c19f2b3e55a51ccc26ca334d0e498a361cfd5329)))
(br 134
(br 74
(br 81
(k 6 8 0xf67f2129d8ea4f31427e660f6e73f890d2d332b890d2d274cd26bf13246846bfcc61cd174f8a5bfd26c104699284ca464c867e15e4ec3)
(k 7 12 0x60a5c304c94d842d2ebd325a609d819827f22cd34984cce61cc853c5169321645d0b49b4d7ead1366190343ccf2fc24e4ec1398cf126bf3f8bf30d2e2b32f3fc9b12785b0c45cfebf14b49ce63fa4da6b109b6488b34d7e21586a90c133ce622ec1419a627f2927f2149c9d9495561667ccd26af))
(br 65
(k 6 8 0x4ed3330c879a640caf67ac44688ba354613e854144f8fa42bd49da168ba46e558b044b8935788b25c9dabcea24e99ac499c850abd)
(br 56
(k 6 9 0x3149d1ca8d2422430345af44cd034f9264d88d304c951ab44cce669864a7d4641462c8526af072bfd461ff6f1f536242f541490b95262bd7a4cd9e11f271464bcfd86b1)
(br 164
(k 7 10 0x829eac91464b90a4e9a6046cfd46f51a68554b0c21430c93519f5ea2c451a35cac11fa8289915226845aa5fa8d099549f5ea234468eab12a5ca2c4519ca459a6a942afc5792e25c69c9d1e30c8b26697b4d0abd)
(k 7 11 0x23da6c307b69abc30c9f6087762a8c4595230cd358894a429305ecbcf6d35784867ec30fac113f90a6627e4ec551898d2c24d825e8a32c5873f0a334e96146429667e10a599996112e54cc4cabf1525884867ec3305467d15e26697c8481a672951b16da5f)))))
(br 122
(k 7 11 0x30c3e64f0510b9392740e468bcc417f277c8a330ccf8182fd162a5473f08f28d87038bca416a9913e57b04518b12eca4678a928caf91bc42657e6285d11669a656aff9e849afccf18a24d7ef112e266bf458b52fd462d4bf69bfd5a09b16aa37f84bbfd2620c49bfd3ec10a32f83feda9338b1414ac14d83da0d5e49b3c4bd1727f7d408a3498f791b0d3b21)
(br 130
(k 6 8 0x254bf0e2419a6b51ee7e8c52567290abc4f62e396323e64e8f27291a323e64e2d4c30cfb7c64578a324cc3b7b16429d04ec6451b1642ff)
(br 126
(k 5 8 0x1318589561c9d170bd5292b40c508bf152c32f6eb4913f8bcf52b29)
(k 7 13 0x789ff210f13fe436d1094e861c9d03059908c384a8e5228dfe2d490a8de2951fe5f92384860a545ab144f5555e89362a742b4c12fd164b8c1049cfc49cceaa2567ac55184aad4bd17ead69bfe425b4bd1833d1825f92f5ea3c629611068525e715ea7632e518654a2e21e93a5445ab57a13d5493f4aafcc3266bd8884292f879497ba4ebd11e4e88f5fb9632ed)))))))
(br 126
(br 139
(br 103
(k 6 8 0x31afc2fcc61c526b912629d8624b4324d7f0f0831957223d86292954f6530304a9ce862550549860a5506af042cd5255488d11a8f24d5a415134bd4abb)
(br 96
(k 7 11 0x1c5ca5f8a55cca444dca395732d12b4917e4dd46f506f9485192b497a8a312652d472972c344a53746861a9c9ba8dca13a5d7a8813949d13a9ba560a28c51bd49ba529552cf461861a9cb0a7ce630c5fa4e1e27d0f13f4b4587320a4aa0c93578528c34aa9c86a7da62b4812649329505132bf5d87d10241526951414987564ab42e5ce204b94fa954725)
(br 82
(k 6 9 0x7f14e8b34c479e2a3105499066989f51abc578af418952b503459a6bd09f4592f69815e762b64ae734d46b924a15a8728e524951328d2f78894a5aad9fc899bc4594643cbd72bb)
(k 7 10 0x2e4bd04fbc4c6bf15e0f15694c8f5f85fc04ad5ea4c2fd3ed307f19d5227c4e9fd72c308b5f84d57e9ea4d5e2bcbf2e546395271ca7acb4434b9569ca4357b355d881a7c5e8ce45878afd3d57a4c4f65ed310d5f9355ca8e7e89))))
(br 134
(br 151
(br 105
(k 6 9 0x4fab4aa92a28c97618bf43ae427d5ac909f2bcf626caf27d122549b2b5492bd334baf4929ea14e6f2052a15b254453ec1)
(k 7 11 0x25caf17a678971cd833327e878549730f678a743e2615ab92f444b244fb045c8a95fb3e668b0894399e21cc62127292e8708756b3e6625c8b21c1dd5acf89aec5398229e1e0faa913ab91367aa9d2e394c15db0c3d84ba1d7644499cd499a7e875c93f1ec3aa5d8630c46a05116087390f3f09d4264e2742bab67e7b30592a3))
(br 81
(k 7 9 0x2532717264cfc2b54e2fd3f558bf3051a2fc9aae4c14fd1c5594f3d889262ad4f82b64e7b6484ed944aa3492a229f60cec9884bc4d110f546ca67e93b0c2e4c99f864cd4971724d57e13b35649ee4ee7)
(br 61
(k 7 11 0x8190395d3c1825e95a5cca6062ac9332419ead96c453589cfc52d0e33d7e14ec333d2a0969e29d5c89553b0ccf9a8304cf94a544ba63139dc3c255861725fb9c4a8954eb0e6a1e45e982959d824d2a9f2bc49afe1727)
(br 71
(k 7 11 0x40d0f1a73f17a6199e950bb4ed264f8bd738d32ee164fc32a55874b060cde52183371829595849b04bb30e4f3d13f22485b06562169330e4ebf0458eb3f969032ecab33c6792e4eb0e6a19287aaccf9d93749e1713)
(k 7 10 0xbb44af42ec3ca24975e849a252b2fd72850cf25d865f9769917e5d90f2ac5faed1225513126bf216d34b90344d9ead08d678bf858956193d2fc93a553ec127e4ec25cb9559873f33e261479889f6085ca2d9f3313f2719e6998655848ab4bd49cfd7e17693d3c21d870f1261fd8669cfc44e1e5db3c878cf9f8932ac9f93afed653)))))
(br 137
(br 114
(k 7 11 0x23cbd3045d946bf0aeb910f5ccec4b856c3d1623c9ac3c4b9473f5c90514745a7e3dea7355f976ab0b99885cc9e0a2aca90ca9d0973297eb99ab0c49d1f0b13d618bba9a6e1ec6f26a890f62ed0ead0573d8bb43afd732f)
(k 7 12 0x156bb25eb908955afccf1ee4eb0c28c46a4c32aad7226a42aad7e2e44b8ceab678971425c94d2f142195726728d873f0bb262b9262c14982e41b4ca9d9acc58651c9d0619952ab967c0c4d498cee1e0975cb0c14c43ab47b4b83895a531ed16ab9f88b25c3d9310f73f45aad7e187350bb2a4972960242d5b2d27622ca9aed562758651d2785cc45fa6aa988b34e7f254785ca5ca9a2c5c95ad32ee5ebd))
(br 136
(k 7 12 0x28d0114643a54c915622cc649946b91724bd2ac315a5c90f4cc989555ccbd53351355c9550b0a5d4a9aae49f8a9a95ef019684b90a4acfc99afe62405310d320442ae67f552629b9733597af40c34da56622567b030a553a624dd2f2fd5a27e99afc3989f81b0481b0d2a2ac619a65567f2f1529a89faa50a4fd334aafc81a7e57c15732b)
(br 135
(br 151
(k 6 9 0xbf33c54d7a9b2ec549822a699a6d7a2f576630cf549ca12e44a1c26ea67b5e9cc10ebf728af26d7ad30959eaa772853ae57a4c4aa92a9a8bf729ea9717e4db3d52c3)
(k 7 12 0x186e50c353af45e97214a6199f3542e4a2e472a1667ab652871294ec92d4d56496162a6ab2570b5c8495ca95c2d820ad81ca59e195252172b14f4ad1e1949b0ff2b3dca586951292a685ae44a67ec3548ab25a92c2c4a526c10b9969254c4b994b0dca4a44ad242ae770127e61a17255ebdc94895a247b9a826a8555af4948fea96182569221587356784a5269525a92a5298af616bf))
(k 7 11 0x568ab5f98660a7c4d602bd049a855617f015e8a6aac55a5d7625586e509394894a55566199225e7b5e89525e4aaf58267c945f92a172a5262a4a565226cbf17f5392893c145e93111ea55c825526af24a9f60bdc55895949275cafd2f959294052525ebb252c30c396a4a2cea4a5c4bda695a9652b90b914a4ad2652073938ad2e5ee9f25e24deeaf92b05cb0b))))))
(br 96
(br 134
(br 151
(br 81
(k 7 11 0xf29913f72a342fc974c8699772d4cd274251a631099f8c912a81a5835a549d13a4ab264e12ac92deff446669f1ca4e8c94a8e546b0c1f52d1ea8498439495314993587d53a5e7e29c90a04c925aef426963d4c518a4ac8c13ca715d2a4ea044ab264e7b)
(k 7 12 0xca4aac666972bc5786f18caf999cc13ead29c53c3cc633c214f25fa7c64abc2fcff4453e6399864a9e268b045a34b1264cf8994b49c5e9622bd1a4cccce625ca9885494c599a6c5ea9cc6bb0c91954e8787a9245397c2fd2c24c9c53c3d2e08553af44689953b9576c30bf568ad4784cd7aad12ab14b925254255feb124abb4d87a83e9bc814ab0d4e2df092aa409932715b2d10a4accd3ed3))
(br 136
(k 6 10 0x2fc28cbf56c950507b5789f2354623576c51264fd3e12625449b152f3f3d89fa55472112e5f95e4f8ff27d473319e4993e2bb3b13f4f13e0b695414c553cfcf626f05478953154703)
(br 146
(k 7 10 0x30c49c3c4d8b12b5262fd3ed310b4d93215ab149aec4989357936314bd2153e26c42a7c648915fa4d5a531239fa1e4ec15ad34fc2e4e7b2265897e44c2ed0ab15e89312669afc64c4d5a42449992ad1274989f69afd2a82a3c24d8a30c91afd2a0d2931174fb255aa3)
(br 81
(k 6 10 0x2072920a4ac9c2042ca564f3b01652a1448d62c9d219da7c4aa6e093829f29593b0c2fcb1938ef254a74a5519f83ecfd872304a9ca62cee420634687749ca4555264fc8666ff)
(br 71
(k 6 8 0x878ad81849c0d0f72ca4214bb878b1416072b0f94ed262c43b9f29561869afe1634d0b24c4e92a369922546d49b0e0b27)
(k 7 10 0x43c87cac24cc37290319e49c3d2b2910558a1624cd34f8e52550561c9c4a67e878c308324d625fa7e4e49cf510649b9433d2e4f8c51337fa15272113f908c327c9393c143e95a24c93a7d72bfbf94c2bc7fb4e421df3b1df23818cf4852b12f239f84a9cb3b103499ff3120640c8549cac52d2b29878d31a693093262d34fc2d23049a556225c7f53b0e4e7b))))))
(br 122
(br 127
(k 6 9 0x9387a2f3146445c58c3df245d0f72cb4498a714a9b2ec56a4cce34cf61f5460c699a2c4ba9699a8c4d92e4fb4e5f21)
(br 78
(k 6 9 0x7b24c7ba1ec311798a5a8c88b25e42cf1278ba3224ca590a7c484f9878cf30c9f8ca164644f99f2119f2382ce42470543df228d2314669a964228e2f2f)
(k 7 11 0x21f2512faea9b1922e8793d9c8afa18579a75d97c8456a0a4bd2d7287bc2d038c849c9427cda5689f1f67b2740c61946529262b5772d8b869cb472a07190e5928b14bce596c3c9890f92a7a2bc49aee5b17a9a3c4fa8640d3925b21828c312d61cbe1e08fa8c95390ad92a5a9f127928a527e5af912d4d986e58589692d49abd032ba4867a96a8e2f37)))
(br 130
(br 92
(k 6 8 0x3948b93981a3422f3924f194f9394a833a4c6793f49a2c0a693a592f14cde9f90a74908594853e295cb2d)
(k 7 11 0x1024fcdc48e0628e2e9d394849ee22cd33de5e1ee4648d174e9232468bce481c452f9ba544790213661947370af95936328a52bd1e6d4ac942d49f4189f3688d3955e1028d2066d13946b951e485fe12653c5c112834089f36c0c4e5434187f9ec812869f53c853b1904d9b6428189b28c2555e40a4c4bc9b4ace69f9b86f24c40cf6a724291926a320614b434192740d2651a7d3a04ea7d465dc85fec5))
(br 114
(br 140
(k 7 10 0x5ecbc5ec945f9ee97d7450e433d092d1e2e28cc39789cbde1628e2065e711ef0ba9a3c5394a204a55d8a7618a72b5261024bd4a7b0a329d02c321638a4a93a58a72b52f378bf3dc6183892240bdd7b254dca4519265289728c931ce97a96ba28c44a7c5fa4222e71ae87d2164a93568a30de9f15a930f24bd7651a965ab9)
(k 7 11 0x14d0e21c6168994b1fe49c3eaaad097abca346b149b85fd2e273d26e3fce32d24e20c93578ad5d87d126ad5188128e9fa4e8f8989f15abb15aaf85c9445e7a2fc9b9284d98651c9456d0d2f9b897c3d3d085d352b4994852926ad18627c9385d341bd3e2b52625c97aed4b2d5c92f1760bf4292e9387d35ff21))
(br 146
(br 94
(k 7 11 0x2ec45d2f53c3c3892aaf14e12f95a54ad4f84f83ca555e734988515e8113e4bd2384a16734dcdc2c52f5d897c655e091206329b0738ca4dee25ebb8785395ec92d6132915e44da60dead2c5762c30b44c4f98658a5e89c664e4450b7b85dc461e54c39d4e24d627d0de6490b32ab432a56128f)
(k 7 12 0x2129511f2d13629a8f20488ae53e5344dc452a6d08b90845a9ca38b9de7d14a1f2932229f3988b8af4fc6502093458419b53f195cb1449cf734c7b9b51e445724252a14a87a2c958b88b246399629b1767ba268f254a37789307f1bd162552622c934fae64209384ca41961293a3df2ad))
(br 150
(k 7 10 0xa38bb7fc65110af1feb10ef97d963222289d555a751134790b41849a5c1a72f44dfebb3e91356a944f8ad2e62222ea514acf13a4857228cd37fa7c5299e4bca34f9feef12e4d93a5bd0b51d1e25c34d629b7faf632b5143859ce9791128e2e4651113a5c8448ea97266a37fc853e3fc2e4ff5d8ff51c45dec5)
(k 6 8 0x9f45c9493b130818b85f14e6f8185190653a753f19028d3a9f97c2499a062d64294845d5e51a069325e51a7e6f11)))))))
(br 136
(br 94
(br 61
(k 7 14 0x4842267a84b4c4991315e4f926539095598489926854588f2e461215a60d33594f2f4bcfc94a425565e2b50115b29202448aeab2e65a0a9a62734d839916ab42d0c2ad0b3f92853b0d2f9ac3c0979fb4e5e26a4acf49ac649fc96521873f48d5625f190979cd8b3d1014b96a62cb43993d40442c66ba255013152f35a9bdc15c9f0a72d67ec39a84f88b53cfe1b03)
(br 71
(k 7 12 0x15661a5caf1124dd2f39852a245789321cdb3f548c34bb4c9e8469873f89861cfe5ebb24b0911a4c4956192d4d4975f87318ca9a6a2ee7ed317653b0e5f0f12f9a9254d469cb54a4b88d4bc4588b31926495a69f9fbdc5291a4d53e4fc4bcd58703)
(br 66
(k 7 12 0x4653113f5593629cab4494a2fc9fc848cbdd3e40c90cfd0f232f76184b9365d9a68712e27e99bfd36632667b9a69f172c397cd4558a727cbe09f9950e9b0c39faac9f36842e1eab15669ae54b2527e2fc9727c25e6b2f99a070d)
(k 7 11 0x1164b52eff1554ba1c559a65783fd4a6145824e6a89398a55d95c4b6aa1135d9134bcb58a8d0f74d8d322d7e5d84aaaa89126a557933434899df2d4bc2c1cd5e3dd3f0da52ccc3dcda52d0d1613762cb4368eb354ba7c578e621d2e1cc4fa24a50c6974587fa5d7626c9721a39a7da72f))))
(br 98
(br 134
(k 7 10 0x3dabc26497a46a35dcb45f95e242974f8bb12e8b2be5e2352f1fe4ba7d47330a73d9461ed17030bb24e062bc3bd1356a5c568974caeca625c2b4da4ba2c4caee5e27ca70935695644d0353a2caf3d8851224690a510bb7fa24469864fa5c25e5a819ed473f)
(br 150
(k 7 9 0x25e9722499146a51ee25c55bc67e7b041aeca352c5c45d4629490a5c14aff90a8e661eca51e3357b85cce47f87b5ca5c2c8e23dbc67e9f0a18f68b2863da5d561ed5e12155a65764bd231ec25cbb9fbfd46ef)
(k 7 12 0x90c148d2423bc9f2062adeea52667bd6c2edfe3bc9f55cfe6aad099afd0595892bddde0daf15550507ba7e7b10a5d9b5565c87b78c964213e61c84f71030581d342ed122ed4a4852e22e55c847b84baacf19fa7c7b890aec97a2e7eef1267393f035691727eef13f499864fc0c3e8ff44c85462721ff214b8af25e8b78cfc2ad39779532bea9a46f190bdc3c6763de4614f2913ef19fc0cf73d)))
(br 90
(br 118
(k 5 10 0x11719eef2544852e3d8ab67ab4679863d8bb2a4f70a34f8a31ed163690254cfc95ccec2b9)
(br 150
(k 7 10 0x14a8f28c12e99568975cc844c87b1b49738869bfc8f3e8d35686d0979fa67355ca7c2adee12e8b28d7217256aad2b25e89946ff5dbbc294cf478d310e5fbfc7fa8c9f8ca4fda68f80821d766d25ccf5689727c418bb34cda8f12e52a8d72a9)
(k 7 12 0x959a6a52667bb3c9f9ec4ad561a69f3d88998669cfd1e48c1c58669cfd366d0f777826de2559c4b99087b26cbf10b33cc387a672b4ad34998a9328f71365d9a661cfc52a8c909ecfa27e1ce66cf0f17b9ed2b3d04faac4c956bb08f4fb4cda0f14acfc2174387889bc67f213d8f72ed9ead12a7b895aacb99088f33c47c648cae60705)))
(br 86
(br 146
(k 7 11 0x1dea310ea908b558d32ad766d21e2144a93ef19f8f712b0f21aae8b9116ab42848c3449ddc8578cfd7e09522e8697c3c15c69a3cabae8a3428164aa8b215e33f649ec87843d16ab909217888b27d723bd76a509322e732a61e2fdee0e6935784cc9954afc77aad76cf)
(k 7 12 0xcf1e2909dea5121428ae9644b8f6f12152abf0594f9de548ae9e2594aae45d9a6909378185f92f5da249733e661a72f1a65dc8424c875dc4c459a61ee26bf0f6a39f8d34b422d7e1764dcb44dc84eb3f07b28d925d85567c0eaa2fcbb2668192f5d889cfd335fa2c2fe66d34282fc90c4c93459473f1473307b28c8b64c0d2a226bf2ec25c9f518bb302b4a244fa5ccf97ccc89c0e6b0d))
(k 7 12 0x2fc478f6b94595e30cbf325473f0b94595e2e43fd124bafd47330a39f93f5487b112a35cc0c5f8a33dd564b5031ee81a55721ce559febb09f9684b9a67b27e4281ae54b0510e5f9861e2bf67825d7e67ccc6988d5d9873f1661a2fd2a214c3448f15289330ca30f19f9ec8b9de549ee9984ba7c52bbc52946a99fd844fd17a793f5f93f43e564fd0f3d96572ed)))))
(br 146
(br 81
(br 82
(k 6 8 0x5cc843e4fa3b8c59e8ef56c4c13562bc49aae53e39ddf1911e1767d3145d99269ab5e24b44092d3b53f192b57317)
(br 124
(k 6 8 0xe513f4b62ef51cabb0fa4352abf09350956434f124eab22e9fa4e935fab43c8a1949e23c4fa0f6539e4bf1095fa561a0af49bc47890945d26a113f42aad5ac5)
(k 7 11 0xc59fc3455bbc30cbf42a72e51da56a1aa91612fdca7a872a849517317768e5214958690d1def71728689555cfe465f04a95b2712a6295b3f23256ae43b56f97bc64214b5ccbc84842afcc5558ad10b195ccfdca778192ada5cbc6297e25f4d56c9c3253610b235f896ae4bf212c956cfe1a7b)))
(br 86
(br 103
(k 6 8 0x12624c339cd2a24d530f0851cd5627d26f704aae526af12d4845591f0977884a1c84a4c9faac45e5a8f7c92143d332573f2665567e6507f21d324993f47cb61abb)
(br 61
(k 7 10 0x10d4249317e57c5729d571307c9ce5e24e7eaf0bf1cc42e425fabd272709faae2685a4644d23246f16288cca41ce46ab5ebdc50ce656c4d516a7a985f91353a2e5e1cca9a4e170f09f44d0d9d82629f86c9e162168b26c869e29f048af49fa68b7c650d9fabe5ed3)
(br 82
(k 6 10 0x9b2ac13e85af526f71fc5591744de25e855c3c8ba26f16489f22ef15ca2c32526af10b4a8af8b93e27d7ad30ef8592f8797210f0f55843a42a0a5f1716289a42ef10e5887f89be5e2bb)
(br 124
(k 7 10 0x7f14227cab27e9378a2c3c526af047a2649cfd161bc9357af4318ab8992693849d1e9357afc4981be2e89a2c45d2f32a1d322168f27e872265fa4cea2ac49a3d0a4cd2724645d273f0b18589323cab89a8443a1655847a975986cb4a3a469788728e938988727e938bbc4dabb)
(k 7 13 0x48aacaf08f22d563dc7b8fe9322d7e5e90d43ce742ca3aa643c8fa1c5c78cbd7608f5fa4c8ba1a9f6988739c2e66a9f10e39d7a9b086cd49798d0e435cebb1137b89ccd51623247cd576ab1194353ed321a559e210d488ca7894c5791969a3d7e2c4579a7535e90d4652921ae70873d521a99ce3c563175da4e7e15ebd0ceab0ab21e7e97aee466d)))))
(br 71
(br 82
(k 6 8 0x58bdc8790f4595ec911622e8b8c89395ae49389799c8b2be1e24c85c4deebd09f5a97213f42c657ad3)
(br 103
(k 5 7 0x2d45f9725a98c1532d4fdda20489962ef2a56abb0b97688344d6af7)
(br 124
(k 6 8 0x12724ef52262a5a6e51ca69b0c2c424cdaa172aec898650afa5a7e79848af0e232aecd3968c31525890b55aecaf12a3c95e54b4e4ebd)
(br 61
(k 7 10 0x5ecbc5e9ca426ded3069cbc39c2d7af71a6618bd30ca9cbce678c3c25e85ae5ca256b907f5fc352a2acd32bd7a3952b4d56b2710d938e52f61f310b930dda12669afcc34a87f2bc369daa11a6b90b13fb0dca11669a7c34e5e30cd39ab956a54d1330cd30af69c9d7b3f)
(k 7 11 0x4344fcb142bb434c3c90a54c4e7e93af485a2ef511722ee52a57e0ab72a85761da285cabf5c8699756a49c5fc3d7a0b52e4bd45a7c3189aaee26ab1522d49a9dabd4fb4c2a57627d7a930fe284b56988bad4a15db0e7e6d)))))
(br 134
(k 5 7 0x19ebb0da679ca3e58a531276191626d5e315772f17e49ce64595e7b)
(k 7 11 0x5fa2c33d86116cf1ed7f0f0931ed7eaf09eb15f2679215289fa84a533ddabb16a6489b628b5698b521ea916a7f1f27ba1e730f52d4dad361cdc7792b909ca2d47ba1ec32fc5faecda13f45977130b536c267a2d420d76a524272b165a19e22d0f4ab247b952578879139f9ed16bf06d29616bb76aac5d81ed7f21768bf3d49792b2fd9eed8785d8cf5fbb62ef1)))))
(br 86
(br 151
(br 105
(k 7 11 0xde9b0de8b19227f195ea3c93a424650d9fa7c2c61a0b937ac5ca21299a42635e886af53e97084a561a72932648479334b98c425217f8b92561a6f5e90d0a314e8b86b247f89586af53e892424a93e12e8cae5ca17321173195ea942fc42dfe78a7c7aa5642295354242be52ed5e90946415d3f5fc4c29632b97284b8ae57af48992ac912e57ae61a7b)
(br 81
(k 7 10 0xf90c97a8c57c87ab24b92ed4b170f648427dff3527af9629614f5cb0914a1eca590890a6ab94f89aae5de14b2913e52ae5cb190a23d8e54b89f0f6918e54252d7fa358a144971094fcc615c6372a347c92e1d67e875d89f5f83fca79f89f45a2415c9d9f9ed930d)
(br 93
(k 7 11 0x5ec650905ec645fc25ff350992964254897264cf295de7c89729489a3c77a26ff5ecb43bcbd898ef0979faf6321171990bb4898972c4899f28d0e289a1ca59484fe3287116a55c9232c29ec244fdf3137fb9443d0e6792d19f0914f0f14e1d52e2e50f3f318f914e4bbfc369124ba1c9a8ef32b3e6625caf49d3f2e4578879fa9e4615c2248f22c666f27e8711e43b3e270d)
(br 69
(k 7 10 0x254b929c53c3c848649ec98a7e32f72122e462a9e32314bf2e61a0a562a9e1e6322e8ca160f131c5c53c667e485090c9538ed5cc65ee0f939a1c5c8b9324e67b17e5398e1f431f20bd7cd561e0f9aac2e422f49f13e890ed5c97a971e20a69f5ca96323e45e97e1bc9f64a244393e31a5e1b3307b86a6618c871ca9aa1a7b8790f4cd7f13)
(k 6 9 0x1c48798c788bd2be1a2f5ef231f29093d8484b5f3558784baf63218a2129698d7a972be1b330cf578cf99876af4c9192cf87891af5ee73)))))
(br 161
(br 122
(k 6 9 0x96a430f11651c5c589ca7b92d87894a8e2e33e43371358b89f33e0622e7fafdca314bb13187afdf22ac9f156bb0f6bf16a55b3e427111a5a83fcf18bcc5294857e45c8bca59295)
(br 118
(k 6 8 0xef3953545c858bf33e260519ed5667c4e7b2107b2964233c7ba9c9aae53e4fcbb21e99a2c45bdc1ed72af5e8bb0ab1ee26bf1354490f3dae5cb19)
(br 114
(k 7 12 0x9712f131164b8ff45d46c5085c4d1ebb226262ff87afc5064e1ce7f88b559269711e7f97ef91ce859fe7b9492791c242fd269b8934e87b22e85a4c9f5c93548c2edde5fc4d0b10b4b8a54590b39c3d572117a5f8a35390f23c4792155afe2614627f3544aac9f13f9a8f63dd2e93146a548d7319)
(k 7 11 0x17b1913f21212f9212ef09faf6328488b1de7b908a58b284bbc90afcff7cc4c40d3f89a1e17e8b0f64fa9c4b9764cd0f45921578bb29d339f9eebd8c9214644dd3e9187ccfd0f5585fa5ca37fb16133509aae53e27cbb848bb1630f4247f88b1567fa5cbb8988b2bd73195e885a4ca52329f22625e32bd0ff2c90b51cff84bbd8b2d))))
(br 122
(k 5 7 0x1f29f33c7b923729f30b085b252a2a6ab3fccf90c3c484a35d99e3fc9f3954f19)
(k 7 11 0x3bc9f33c8992314b179689f44e3210f0f1164e93f55c4c8b8a1166273d7cb149da4634caaaa6bb7f8a58b82e54a3dd561645d0b11742d1e19c5091aa327e8f7fc4c8b8bb28c55cfe26c57c84393f48d56bb14ec526251e7e11636a3c9f528a391ae632e51524a85c99e95aa8cf8b931908b52e45ca947b1924d5723dd9e9f12e26ab93d99eef045bdca35cb9632ed))))
(br 81
(br 156
(br 140
(k 7 12 0xef14b1722e77bfc5c8479fe5ca962e1f452ae53e2744eae607051621ed6a3e85a94b173bd72ed13e27ec381bd445d4a8192f25c5ccfca54fb14142ab5d89fa469d61891aad8a102ed14a51e7e91cd49194a1eca54ea1572e5)
(k 7 10 0x3fc6284ecfd86f913a5cc0c7c8c37a8b90714eb144e9fef582c84829013e5ca17661b944e9ff053b92f1f3050f61f5761f586e5129a3a469792313b474bdf2c59ec4c769ca1ca829da629dc7298b3d919010ed29ae4c5528bb2029e83ecf586e509d9eb15f317))
(br 134
(br 98
(k 6 9 0x1ec96a5c25d3f43872a5d8649c5f8f246cfcf65d05d93d3f43880cfcf7230f925e663e69653561176870f61d50e4fa5c21d768d9fbfc4a93f449270a793cfcf6c9)
(k 7 14 0x8d1ea7290a9f25a9091727e962764e0631d45f44aa4318ee25c9e2924ca444f3a8bf4709d2487b144ea2f9ac25c9e394921dae52fa9e7ec30589f67e4151a1128d21c25ceab172aec27f353a81ee9675728b14d53a224a6afd2a21cbf22410f3f72a5ca5a4e2fd199f9ed0ab9112548f5468073408ef279aa253a2669fafd2ac9))
(br 130
(k 6 10 0x5867a2ee5a49cbb52c5c2ee5a274b9176ff9f82eec25ccfe2e9185293a4d44ea15733f8cb9462be4628c58c8c37a8f53166e2ecc57f83e8ba9722427eeaa52bb231124a9023fd3e45d357321)
(br 118
(k 6 10 0x72ca45f9722e5122e54b1716a224a58b88f1f4891123e97c1ec975a9c44ce6ab94f83d9624ce6ab97793f4a49d087a5ae5cb19)
(k 7 11 0xef4b94b191de54c043e61213f425fe78974618f749cf645d194fa766a2948ca2e3c4a53fe429f212ef96b147f93d8093d3e666172a92ee5a27b014a52d8ba42404c512f3d8488d2946294b29123629869d042cfeba215354ea5ab98cb944e89d908a54a461a75ca49c64a2462be462a962ef5)))))
(br 134
(k 5 8 0x5f992af26657a2c2254e8789d394328e2b12124e8399744f72a9d2ec31da72884be49ea5d8abb)
(k 7 13 0x20a768f590abc969db0f1ea768f533d6a62890890bd4ed4b61f530f587bfc7abc57e8b1ea242ed0a987a42f55f83da544c61e3fe42f55ab4c4858a1a64ba74c90e6958291712a4c5530f7a84853af71ee879cc3d912d318a7a94b43e029772b0c3be023e60a1dea176844e7aa109ec4d1e18d137fc05ca4050520b211f24851372bfd8abb)))))))))
(br 133
(br 126
(br 95
(br 134
(k 7 11 0x262aa92f51e5abb04ca4cb39bb1c57aaa24cb39b9251874707d92d265b2722e619662cc19566990652e65ac34b84ca4c3052ab3638c72a44bc7b56acd762273122f2d4bd174b07b4a95e11524b3142af53e24b2d22e26283a4e4b4b56b4c4d9762b5a60cf176c1968cfaaa2cd31ea32a5ca64b55597849a2c15f27a4d560f33)
(br 99
(k 7 10 0x7d92aa4428eaa12ec4950aab1424c88a91aa12249555c4c08b80a257a22c6124ec14a88d1f49522aaf5c883a2a9550a4c4492a126952655e27c4fa2c3e9329350b4c3e92f11160cdc5052560d2cab24e24b4b49d82931374beba08b1eea725a587b93a652ab3)
(br 124
(k 6 11 0x24c7f91545b4eaaa124abd0af4983dd66499a73732850b4dfe2bc25d42c3050c96968ab4d1e26292bdd0f0df2755a549692a0b34b8995d917312132daa867d2c23d2655c9c24d1e55aee4aad)
(br 94
(k 7 10 0x854788555c044a51642825e62ed156297317fa2eaaad15e555293288b7f8455dad322cc347929117314555695166136c906156a4e522a430e4f074551e2cd2b54d572522a22e4a2bc8aa2dda3dc7f25caf095496968a93342a2d262a49761824cc224d0a4bab5a6b9)
(k 7 11 0xf5254ab172172937b9156982ae4ead59819d5713172c32cd5224c49972d31fe34d1e3dcaf43d575d2a42bcc34792530d7250433d35572725230ca6a4c53526d35cc552b2b166255a60b360a5449d66698b341d26ad948569530f2bcbb479051265d9a725125acc557317)))))
(br 130
(br 92
(k 7 11 0x22e24ea59a7174ac9433e2e8389323d072be5608b52a0441caf95a2e9592ce48ba6e959170b330e3a8bc1c39cd32ac6f5994b2b9c852c5c47cf695bb65a08b2bcd3838d33da548517652c95c3d161ec8569a964b49)
(k 7 10 0x1a647d564bd1f59b1c95b0c525662ac83a3e2826f9792b0df2f47e92b363897a1f49109a4c7c8a9497cc4d7624e9d096c7d2ba4b1c95aad86a10af142bb8b84786f55aec34caf4ab05f22ed27053939ef372ad6628425f2b41d6620f4b34c6f2bd82950c14a850aecab8994b2aca5a4e6f598872564e60e9569a958f25))
(br 123
(br 146
(k 6 10 0x14ac70b35c89330c9bacd8ea11424a8b931d4a14abd7c9661673714b2d67aac2ac7ca7d7a4dcab2e5662f4574c25992a504b33ea945994aa12e58ed3)
(k 7 13 0x94cdc72cb4598c9166d3568c3156699074ad1d64ab50a43d2d166a172818e50a4e1e559a72b15669a0f294ad2483a9211f2d7290f2acd395ae42ac61c3c3392b49b4d2a2cc558953b444d75a6c752cc4559a615b29648549a655966c995855b0dca4742f855ca52b4125e87b0d8ef5))
(br 137
(br 105
(k 7 9 0x1ec98c1c9b898d1c55cdede8f12e5593b2967b55d671f12e59a6e2cc975c8479164bae4b36389d1764bab61b2f1725e872ae4768a5cb516bd558bd142f925ae5172509311cb2d448e556a2d7625a8b2ad8eff)
(k 7 11 0x26661c34548c7435661febd2cd5a7518ea518e768b961b94618a91264593237accc3638c73fc7f89963a94528ed7fb9576a11721febd1cab933d2e4347f94abd3947fd05763fd8eab056af456a2b0d4b85492552a4cb32ad8ec9))
(br 151
(br 105
(k 7 11 0xf54c42bd2a30d422555a5252559ca4254ad5ebfc2f53e2f55e0e63ca7c32a1d673702965683a569229452a8495a56622cc30a94a0a9707928a49f4952bc4954a5052ab37ab1c222894f86f5784baf49d10237a5566116972555b0d25a4b64a30d0720f25728952bc9d116ad8687d95837a2c52a1e2eb9)
(k 7 9 0x10d43c4048d87af44cd7a12f3386b24324a139b1c4b863d0e1ebb0ea504ed728c77a824ae54c93726e6f52b1d4225d3712f0d06f3e8459bd4ac764acc4050d1ca86bd52e31c970972658eb3648f52572909b5491550b1c95ae61ec3))
(br 74
(br 105
(k 7 11 0x98cac1eca3907a08ec6798c54878b32acc34088b45d4a7f8ab2b4b32668bae4df2906f1ed4a618871726f59885454a0c3d5614a60a2a8f1ed3f2522e4c43c8c325529864a447d6647cb363cc45987941c652cd8f25609334551f45c8baaa3cc95735907b11661a3d0798a2e17263bfca795b0d3d65215a8f41c3291e5cd3e4a4a459ce45593e6392517272ce531599ec59c1e3f4b)
(k 7 14 0x31c63acc4257a678bd212b34b95e24a4cd0c67638af30c579fec7a0aac0fc671ec25292b94f9418871bc572b606c109981b1d3615ec10deb91724c51a4c47928696c74984951624b4319ced2568bb3af41eea6a1814b5992d0d26c75584c4c132a56b918e7aa56ab1724ad568f61c3c1fcaf49898a4a4955e9360909212ab2068b5e894d2c4b94139a97271314f93167c0d66e7))
(br 67
(br 165
(k 7 11 0x21a5cc5440d17554f5396731f176638c7599da6189b973034362b3115a294ad9885cc54e5868d37aca48b9531dab31cac30ed598e561b1c59a8631d093daee3f2d0c32cd8e47d56117a186559aedce0ab56af4e50e5558a17ab1e1e3d5070b33291e5cd3da725)
(k 6 10 0x4dc3d56661c7c25ac78faac22f035c94f2871f5db9c26ec7494f5528f560859d3d72d30c755881103395eac112580869cdc92d0deac75281f5864b58ef5548bb5692514f52c0cc7395730f))
(k 7 11 0xd363c944d89b63bd46489d294991da890e5a1a858eab1562ae1a2ac1fe8b3b5573144af483899284a527414e6e7fa784cbd44ca9437b963e21a8921b074f8c967acc14ab32ac3fa4c72a5cca1cad326250b0c9f1a6b3a78bd3945993e55c351234e0eb9))))))))
(br 96
(br 122
(br 93
(k 5 6 0x24e8cb946d12d5897eff232699274cd7e829050fa96ac6af0d)
(br 82
(k 7 10 0xf73fc9d4f88f26e929f41f59282a558e9312d729de3bdee282f925ae53be1e4b50f22a8cb9433cac274ceef9989312e1f59333638a6cc5150e5a094322eba22c23cdab5a6c66069b1fe4b5f2092c9c93cb4da8f2b53e50424f2d36c940c224e4f2536a544beba8a88b23c879683da3c932a687929f58ed3)
(br 71
(k 6 10 0x878c79b8c7929052c4f73990520a1b6628ca3ab581a6c57a1e274952be0a6487cc3cf72bc4a8fac75fa4c818829bc97a5a9763872c3c9bc0d6ac31274b53e20aaca7e0617e7ba7d5ad3)
(k 7 11 0x9b728af2b52a254ad4f9cc8c8734ce5a69bfc4160669c344291220a61d346997f0d4ab1c4bd6687837ace0a2cda620c955aa7412a5fa7da613a9f6184a95f0515ac90de4f93a454b13ddfeb521a63afd3612782837a7da69d25a255925f9a70d09564b1d664d2827293e6387fa7c3bce540dfe9b5a8ef31d0d12a935784944bcb4fa4c52ac712d4bcfa4ac356679))))
(br 134
(k 7 11 0xf69746505176698bb24c47a6e062428ab4c8ac652d458bb4c8bf12e9b17e8b09b9197ebb0936391614d3ed399bfc4957e495a6828bb25caf0955893ed39981674d4aafc12fa5d852a2569ad38a83891b054965af9099a6cfa12f7298a99a5e5a117034cd150b397b963207d81a5592ef)
(br 146
(k 7 12 0x22c9f10947a54b317a16a9b72872a6c8297a72972939585eb4c72cdcb94f8933945a84aad5cb290a5ad53e4aae5662569326c30cb336c1462afca894a2949f5eb4d8ef708f31d8a23d2a968c5176ad5f8588954faf441cfaa569be45e96a4a95a2f429458af5070f087a557ac914a5e8e647ad536252a50f30f39d76ef)
(br 130
(k 6 9 0x20f212564860f410e5a0a7222ee596d842ba9ccde562ec5dc5d2140dce0c7a0a728d275f2c524209f23e2e45ce606484b32725c94d11f5d9bc0c4de1261b1dee0b99cc749cd75cb19)
(br 114
(k 7 11 0x1212222d6423fe5aad21e5a8ef9692d8a849bde3ab90e7498ad4d92339d761fe9b5ab14948f24dd1e2f4529f4898b397d7497a8e8b96a99cb5de093abd2427eaf4111b3906f3388f33c4dd3352bbcfa5989f618af27c972528349d75ef19)
(k 7 11 0x1190ef8c889a66ff56a944f8389a7195e821cae9e6329b77ad42e49b639dec51721a659ab427d5a851364f91e11f032ccfa27c4eacd5a27d72b508d63b15ef1d1fe3fcef0b57f8b32d5debd4a81f4b58198e09b5a9c47d5ebfc18f5d3e8b33fd6a234832d42c5367d5ebbe32232a540c5d96aef5c826d8e81bfc4dd1346be412e45906a55dbbd8b15))))))
(br 86
(br 146
(br 123
(k 6 8 0x4dd66cf13759ad47c92959afc4595224c8f5e93e4a566d310e478674a8cf3bc67acd222e45c966730bd3bd4a59985163e4ef2670f13e499a7374646797e77c8d0aab)
(br 124
(k 6 9 0x33c58aec6791621c3790f2d48d76ab0b31dd210754c549869572d5d857acc4251e4b57657a4e4ebf)
(k 7 12 0xab02ada6b50cf87b252a2ed632b17693852a4e1f1715616691aada623cab2c576e5014a858790f45af556246af116ab2cd921fcaf2ac8b2cd7e07b4595259afc43d1643d7a72aad761dc8b27c2449555c8ca9a4272a1a7b17aa5242b369bb414a1ce46ab8795e09355c845a8cf55c4c738cf55ac576ef)))
(br 122
(k 7 11 0x4650343c77cb4156c9878c994a542ae1e4b887a3cab5dac47ca660bb22e5af987afc24c8b2ce5a394b38c8bf0b345b2459ad652f70972fe522fc2d52ab3939297b893a6729045afe670d69c1c579ee87833d2e64c366625286abcf70c9948c986c9d664ac4fb944593e4cd930d69cbc69869ca5661cac514972ab2bb43894ad41167194b252a136394ef55b141de8f4989f69891bbd5659b25ef39)
(br 118
(k 7 14 0x72c8d4d25eb32621572712b0f226d30bd93afeab1105fa0f3334cf74f8c92edde29a9ca92296baf7598699575d10e5fa1e244857bd9487d557a2e434e72b310e2aebb2341dcb19069afd3e41d523ddde59c7429477aed1121e394a55dd0d562acc92329894ad3152459de72aec22c98a7da622ce55dcbdff2117e177239789712ac915e45aaabf8381fe0e57afcab2ec27e5ed39386984bc64d35dcbe430d)
(br 134
(k 6 9 0x2ec53d16d325eef0bb778af1fe7caecd397cb52725a5d9074594d4bc4995545c1da625a972adf2123325369777ccc64a4303)
(br 114
(k 7 11 0x5550f2ac4b9562cd9e25f1f5dcb42ed628994d97c241deab34e82176ef3fd6a15743968ab0cf949415c96a17687d0d56ef12f41d2e5d90769bfeab2105dc4e5a234b54b58a1372268f4b9137396a55bbc44d7613945c4da6ffaac44ae897a5d0e81859a4616ab367d75ef19)
(k 7 11 0x223211135293199a12bd02e51719528bd2268b628a923289acd6af70b35a8b53161209762c242ce32b588bbc4ceaa52be4267131094b976b1779311a7070c92fd2627da655898b24bf2e516851362f491bbd56c515d8ca6234cb383ad5ef1d))))))
(br 131
(br 105
(k 7 11 0x2cd72f70c723df22e4c723deebd042ae5250b95f8a947ad5ef1d05cb9e422d44eacc4a96252b1c11f3963a42b97bc142d4bd7fc542755e479fe404ff5e88ece423e73011418abfd7215e5ec04a089399bfd8ee515e7c9ca4a49d598af05d4aa94549274547d52c9457cccc363bd43892511ec39394f52e2a1264bac464926af022deabf548ff58a16670d)
(br 123
(k 7 11 0x222b50bd14ac7272e58cbb44657a4a53146452d66b95a9192e5ca172c362c7408359d4cc78e8b317ec748e52f50e51caa18c859ae56a2f5290935eae499893a5b1d7f250ed5991e2cc90b0d3a4e4bf3952109d4593ec309790a72b35c92525f2125f4b12661ce58f05)
(br 147
(k 6 11 0x76a4a1bd5ec71dab909f5e90557b2424a50bd486a0a9293eed1ea2e5db51638639bc9906f63bb55ebf17a43486c15f2284bf3249d2524ead44e94986a65eab310d2760a152a89054ec35dac3)
(k 7 11 0x47c04c52e41728b989cb1510d7f8ff5c859ae5cb210b34e91e20a935c89d43420a9362be64221af5059cbe1aed8aabc142b391917172ed82892a0af99085fbd464a0a15552d2ab35fbb4126b982b962ac70b14852e638e7578769321da7aac50ac710d76a5caf5f8c71db1917a57b247fad48690d7a822d0b0d152c776afd362465fbd46389717e8586bb58733))))
(br 136
(br 118
(k 7 12 0x9b30cbb31c429151ef2314d5e9870f4aaac5857ad312a246ab42952bf055c9d3311544b4d7a2fc6992aa563cc48792d9290a25a972cdca1ca77a5c4f8f65992e715a88989ca3deebd2ec1ec857bb1d4b192464cd7e2248f698aac9c4fccd7b0d0ab2d5197b92b2f65a2961e25abf21eef8a9271275e98e2ac97a5ddf2d17e9598e77c3cf6b9)
(br 114
(k 7 10 0x2d426d6af71135d9870d07d5e96a818558c34baf496867a3ebab57bc6431cc32d52a11a23d7aaece53319e7f8c32d51f2d89825d525ab0cb397c043dd5e23a96a9a975a89544c89bfc4251e3d8c725d32ef22692bdd56c5)
(k 7 12 0xff0855ca4aef12d4964215d4acc51d81842ae43de32808972ac8f5cc7426e32809732d16610a47bdd5611eab5dc95deb51038a88a91396ad50925a87c95de04bad65b1910f908a6aaddf257baf409963cb5fe2f492c85ee262f781857a4c738995aaec556427b921928a1a2d098a84b8f64dd4344c249996aaddec5206999de192ef39d274cc64845acdcf034a88b0972ed332d2bd8b0d)))
(br 76
(br 146
(br 134
(k 5 8 0x1dac939d050ed5f9ce64857be4b382c9c7c99e5f9933308b2ed8b2d)
(br 99
(k 7 9 0x12317eb309b968b37ba945f852bdcf955b142ec1cc7b77aae461de7ba85660fa584daa17cb94698955f84aaac4aafe622bc9b0791ed2aab2ee46414ab12b4ab4d4a4845552aab2563b92132b4cc914b90834d527d96afd66ed)
(br 85
(k 7 11 0x2ec7914b3ddeab52463dd667cc147a8cf778cf72887a8450b9443c72d2cf77aad49392b7b9f30536d342de679debb508b33bd0119e59847d64daf55a833cbb36bd54a484ef3958b2d07bacc7bbbd6a3bd8a1ef2372c7448cb34a896bbce55d893cac4ac857eed)
(k 7 10 0xaf24ebf30c72a0a3b57ebb1f272b4c2bd6643d335f8ed43ce72d48ba56599f3051dabf5d90f0f92be4ebf1ca1b662296b52fd9e7caec7cb4d1f5307bafdf22bce56782bdf2bf4987bbe40fe7bb3d6ae5618a53944b57ef9698e51275fabc76b4c7696a72bdd6737))))
(k 7 10 0x18e77a42c50953be12176c590831c91bfd772d80b9490a62ed0b363861cdc44df2c750831d76f9628b32ec61976e580c14599f21a661c3d27988af34c72b0cb39c8f934c27c8f72b0c69ace5af51922ee4617e82aec72ace4e2ec76afc779dac917705908af1eac3159525ea72acc62aee5b0d))
(br 105
(k 6 9 0x952d476af476a1a3b57b310a9639ca13e4aaf4a125672aa5db1516a5c97a23232bb421c6f54bd58ea50e5548f55285483b9e53f470793e952930fa32a957af9)
(br 97
(k 5 7 0x2c58e43cb572bd40dab943455b962aed04aafd05589094b542f9)
(br 73
(k 6 13 0x31caf0bd879cc50aec31dea18e5ec9dda7bcc46398a43cab5e86d1f5ea1175fc3c2f4e53bd568797ebb2bc5fb1ddb1518a15e955f8af3dcbf5ebe42f61e2a4bd7b95e3258ea5)
(k 7 10 0x1dabd394f919e3e57af717ec716a588c95e9cc3be2a5287297a8b1da52a2a7cabc77bdd061f28c8cf17aa59688b3be96f789aac2c5de2f5da16af53b6622f455b9431d622c55272bd42a57e39556ed8a8f51421eb4b5ab959e12d50b94c52f5f2bb))))))))))
(br 129
(br 126
(br 130
(k 7 10 0x8fa7447d3ab711f7faec29c45c4c45c5d3ac103dc7d9e4f52b27b1f61927053a4e6f2b22e61c7d829511d5b87cc5cff2cc639e2879ff2b13d27a7b7fa2f1f5d893cf457cc78acac0f7352d65bcf53b1f61a842ee4e525398e93d0cf539ecbb07b2de7a1ee6ac38f88aa4cb31fe5b88ad3d3e8b23a27c937887b16eb313e73a944f54a8da4a9c9e915499495ba22274a19ab0e56b9)
(br 137
(br 105
(k 6 10 0x3ca624c6227c8f18e845a74f1a0adc16e5dcc532a0bfc9ac5c11f475d9314d49acf6961729d11ea129e56c3)
(k 7 12 0x9da56c72dc13b07172ad9d8a73d85c982ff0f2b731e5614160972ff17243452ae4f2b74589928456a1ca0b044adfe8b5d82e6631d08f50cd5074ad870f0ff53a2e2dd110879956f1d45c98bfd160ff45d729322eb363811731569d43fd1fa493b116ff98a95761d447542475728561bc49a8b726ac33feaa4dcc727e4fcc39aa76020a34ecd61a33ca0acc7fa8c4d427bc50d9fa1e7fa2d5ac9))
(br 81
(k 7 11 0x5682766b17475158089498f1d0c74de764d452ca697177a81ea9929e772714e2b51661ca61ac913b4ea2226b4f0cfa7bd63a176a58cf8e8b3186cf9abd62ef10f12e63a28429c8b60986958a9152525cc760e0a52cccf9ac5d154760215a459872949e1ae7)
(br 74
(br 97
(k 6 11 0xa710794a2c9a8989319a93194dccca2a5eb4b03dca5432b26c5c9424350f94a2e8f96b28e8f41e56d324e4a49b455119892949e1a4a60e0e2444f647ca447a229ac3656e7)
(k 7 11 0x6099e52c7b4ad8e3fc7fb0453972cf458c71412668d6097aff4dc3c45df23d8932cd8e1f48b45d72f124e94888a527d45d7245c2754e9b0ff1ff1598a0229e1a8b5e94b2cc11e7fa9cb38aa2c94c1c0f2a74991159cad82e708b0e787a9e52116bd0b3458833d507a08e753b047fae62a3fe3e41e2ed3))
(br 158
(k 6 9 0x61ae66a30deaf10c32b66a4ad297289aab4a58885c976a51865db962e30445a6ea58ab9c618a730e56296222341ed72a58aa3e41e2ed3)
(br 67
(k 7 12 0x43ce74cc43d075c826d86d339d0f4de1a34cf14ddeb290bb80878aedeb170f12dcc34d85cb045c9eaf15dc7c26d5a15a30dea30cb74dd9c99cde1a434c32dcb9172c11377aca45b99e1168d505fe14ebd73987318a82245c9966b010c730cb72ce52f58b91705bd4dfe9b30e3f4b)
(k 7 10 0x7fa8315042d45723c478a9dea2e6031d23e03d9ceb772a9e1a2cdeb2918219e9d2956614a8912672a856e29c4dcde3fd1639d4e895e8529fe5b8f64748ecad26a722a8e8b787a2c0ba7b2dc9332b0d7331)))))))
(br 131
(br 134
(k 7 11 0x24d633b11d4ca664a586c934c5193b59887a6e6643d2b61c8c2e67a51a22116b910633cfaa39d85b9633b878b142467a8c235829b919a6e51864ac62cce2253c0834ea7ccf5193631517339dbc4476762f516256b112b4852ac93153284894cfc51d3f4acad86e7)
(br 122
(br 120
(k 5 9 0x16a61c8d1716e998cf5a8cf61a2f29059b3cc5136b712bb6b0d3a133239e89f34d5b21)
(k 7 12 0x2473d08b5ac845b89b618a327d6b1d0a5867d2ce233d0680ad461b4e3a8f2469e91713254d6a61c8e6234d239084c91661c3c61b4c4e47bd24e233d0680ad433c45ade96878c369dbe3a9d00fb1d58c3e76619314762ec72920f66f4a88fb0ccf9185a8b51c58656a54a316a61bdd92116b72d454838a6c8f5a8714ab0da729))
(br 114
(k 7 10 0x2f6033911a44d7b1918b1d23e918b58e851ad441adc4db06333d088ad517988b72d48344c9c8a5ad662718e888b9e568f0de459232474d2473d808a0a2ce748e12246a344c13e67ad4b7a9cf63219eb5232bd23252542b714689b163a9d0e734e2e9187b2968b8c9178a8931267b93b51d05170f6b510f4996e0e34b4fa2e3ab9)
(k 7 12 0x123146f91114a8c3898c35cb9c5c889a2d6e2229f226b75a8b961bc4284d339c7bb253a2135594851b9d721cf31232808c322d72852de3e91644d87555e85b9870f186f718627a5eb0d3a30d72e76284fe562cc9b28e7729166518972cc9f28cf6b919e1ac4f9ec8b08b6193e8123ea61367133e522966199e8b5cbdd6b1d25608f4aaf44db165315))))
(br 136
(br 149
(br 130
(k 6 8 0x13731c1f56aff01ed6affa6b143e88d3c6bab90b7459862dd32182c553c342d53e6195f26f1533c53a6e5ccfdce1cebb31445ae4678b93dad5ff3d)
(k 7 11 0x31430d1a3155d2b5ce30c7b5ab94788c373c342d5ca172e786d642d5728a873c558a3c426cb322c7b4ab9e1b2117a0c347ad4d314e598932cd5ae7728c73c63a186f115167b9e1b1316a698b929422e1aad1865d9824a48d45b14a18d326c8b479613fcf65bad5ce2b4b509f5685a9873f3db15e33d))
(br 93
(k 7 11 0x4c50d26239e0239e1a13f4edca7d1ca62a3632a30e76295a86c8434c4990ee7568e7529190ad2647b35b9c91bc58a3143fe32a72c29aae50116e73bbd6b3d0bd2d66a2d63a19e810cf5a95a8f7288f09fab5caff6984fd6b1d18b0d78c4c9e85cb9c5abfe322e4265fe9fb161b05)
(br 77
(k 7 14 0x21a4363a1ce2b4bd296ba8b1feb530e333f1195a8ff39e9e8491961cdc0c5869cb374f9fe87ccc8ca029e93f3bd464350f3bd6f2310f1ca5abbe46395212645ea9a9ea9eb50e51e69e4fa1e47b0d099b8789fe87ade677b1217f8e55b843d056097a12b0d6484bbfd8aa7202b53d94f14e930a70574aad6628cbfd1a3c47ba4c3c946b78e8829e241632830f264a9e4856b37101aeb4d3f3b)
(br 157
(k 7 13 0x4192e648c92f45745bfc6295a1e2c52f4ae9308b869cab709ea32a52ccad458a32b53243c629cb191ff0521a63b254e1359ec6444dcaad5a9ec3fc829195e99262a4c5c992629ed4e21a435ca395fec55190d63a3448d0f4654e435ca126a723264a8d8a23c5191669ae4f1568b9232f15ac74649e28285ab4d053c67a1ca86b4c86bc5054495a16b3d14e4f56a72c16329f)
(k 7 12 0xe57f8b567a1f432024f5298684f61ae7988c31ee67ad482a7a869e239e3a25ce762a9e333f08cc149fc35ce39439d2a56c359f2727a27cf12e63223b0127b0d05acfe7a8288f3c5ef190ef23e8f139a9134f50d21a50dcb199489e8ff89c647fb4c7fc3c395fe3151386b9e6239c86a26ad4f46199e4f8789729f16acf51c66668b)))))
(br 96
(br 161
(br 115
(k 6 8 0x474b320a2e4a78ea4c27cb641467c75473b1199a91972853c660a4f453c6456ca45a8412b54eb98e9ec7283cae63a29e0a1731d59cac29e3215ae5316521471d41572bb)
(br 130
(k 7 11 0x95a3e9513e678539c48f4ddca0f64d9169d234459366d7fc644dc9d5b8f74f85193653c65fec50939d9761fe954dd3247490a551623a8f11f3d89f1ed2a9d272ff4dd6af509d5384fcec7b4ad6a16e4fc744d63246bfd16b9)
(br 90
(k 6 10 0x51bfe3335117ae851adc679ec4ed729f9eb9446444e328b26dff150b73e8b76294b5cc74a982c53651a756e2968b23d9e8b94711e573dc87946cf9d94122e8acc49bc65fef5)
(k 7 12 0x7b9628f33cfa27d16f508f5b99e28cf74fb9428c9b22dfe26c7ba7ca372a3422d3e14ee5678bd17a62c54f57fa5c7c9ca1f48b9febd23246562266ff4da362a2b458972e58e88ba94b70fa8e93ab11fe9729a47562797ac3c8e8958a87fa2c6d1ee7d11708b51c65fead475eac9))))
(br 171
(br 93
(k 7 11 0x1cb292e498bfc3ebd41ec8d3ec348e8b98a8ff868ff435eb0f17a6785b87d58c35ea20c4d94a790fa4191aa318713728899ed410fab121a8d7fc642b4b1868ff7ab4c8a8b98e935163291cab907d8abfe32e70a78c8f5479fe264a786873a9d7305)
(br 77
(br 127
(k 6 11 0x1050bd98c545a8bd2362a2d436cde0b190ada096f5a85ac86660f658c64be9494debb213ebd45259228cb184933b7887192630631de42519a47b13351a3469ac4fa34d270d)
(k 7 11 0x48d1918a23d6b1d11f628c38cc144c63a8288d1ec9bb0cb714e4156e51a0451ce29ba3e3243c254a39196e7d24e1ae508b18e2d51f3b4f92109d5ac7486a8e8fc156e23b1f14e21d6a37a748fcdc29d1f4ccfb0d918829b49b9f43c91e63c744790f48c9e3393d37a7586f527628d153d464c356eef))
(br 69
(br 149
(k 5 7 0x4544e94f0520ab918621ee55b8e52d59e18aa722a952b5cf2919e4156f0d)
(k 7 11 0x34d1527a82c749ea0b191154aa0b0f19273827d06a38cccc7f8e73fe67132627aa1a17cb78c9191ea86a33352332914e4a59e49cc61e1192b6530f21a4a5ceef26649bfe274b07fc551d98931041a953a7fc844153b1d7a890b250f243058694d13f0d47472cf43d53a869fe1e5732117213e8353c14a58e529dce27c7ab3d06a38c81ed4ee721a82ac2476329eadc2b61e7fa4e273b))
(br 61
(k 7 13 0x13d9ac645ca1b1d27a2c633290b1416328690d9888cca4b90cf82c367b2720a86a7b1312943c3e9ea5ca5d871f126918b712a5cb0c394b991ace3e41439c9398a7b1d0937388cb958729126ff89d2c7a8a714e37a4e32063a263a8acc50d0fa5a94f1910d67bd5063d50d13b19232935989ea64b516e73a9e273b0735a9ce2dccf25263a9d8613a6397286c14c920a94b9d272b)
(k 6 8 0x20cb313e738f54650d1ea1f6321f61a8367a8c464fa44d0d4ca4c538a75b93e20a73a9c678b94f92d862649f59887a34c934c2e5863eb9c41473738ed272b)))))
(br 156
(br 122
(k 7 11 0x20b231ee518a782c644153b8ca3c16acf908b5204415a65aa3e3a0a33ead44f9053dd1ed308e9f5024ea0e324748f0f64d91d45a761f530a70b3296766f43d2629d3e4149523e87a7586c7047b0e56243051f24f5055bc8d3737047d36b5369215690534c90ad53a242d32430511653c652628c478f6518959ec9b7bc645d8773d96e266b551c84faff)
(br 130
(k 6 9 0x26f2b14e9b8e789b149e89d246afcf656b92764f89d23cb99f89d2e59e1169d0da8d7f88d2744e91ab914ec549872cf62f19)
(k 7 12 0xce3d8b13dd1e652267b98e7f8c322cb5a99c424e1e4f5ce8cb140a7679ff13739171de4f54e45d1f531373707bd74fa22e73a1c9f24d5a9eae632e506292b372e67a099a6dfe9ea545a92345d46c512ab9468932557a4ac7c91373b149b9733d1ca7384dad42c51abd7fc64fb151720b954d6b3d1722d51ead898c716ab9988c505f4298af708f3884b9f4852dc23cfa42a4c9f5cb96331d)))
(br 122
(br 134
(k 7 10 0x649a6a72321933b8ea668b1a664b0c33cb7458c52b495538c94c885255863b1160b12694938a14ad53882a1586510a73c895698a32559208b5690aa730e320a742c660a9321e699922a6a72c441a8e327d)
(k 7 10 0x959054dadc47e0a545498e93b8c8c32dc1f632a39ba0498a2a20c538fa56b4cb58e8b516aad16a6d0b19d9f6328f0a52ce7612b0f10542a7d4e23287cecfa23e958812263aa70b1959f48fa2a9561b1c4aa0a918a5cc5058f8519f62a1f48b09b7ba0aa71161f43d9b536b50792056a3ea8e32ff))
(br 134
(k 7 10 0x9b94f5315a8d15a3156f210a73da5425426ea6c553c144b894a42956492182a8c3e91514e45a144b90a7d8c853c8cb787822c7d3da5592ef08b0f6a7136b72465b89b6192b49ac61e12749a2449a560ae5)
(k 7 11 0xe513a72c141234ee6f1526e1ec678fc167a954c411eb58eab45d94e235465b8475314dadc7ca55218785bc75155a8b51fea71771f82b141865f067ca48f3ead63a1024fa9c29cc34e96a71828a727d8a27c4f57a5a9233ec55de314b50c5276484fab551c545389f2d45aa34e2102a762c15ff19))))))
(br 91
(br 166
(br 130
(k 7 11 0x4d9a71f07b8fa941ec9b4e9fe395373fe56a11217fa3ec508b29ca53144ed062054eb53d8a50fab53153f1904acf6a724e72b0d3a26491a4ec362c34488a0bfd4223d0d5883fe825393761a84479e286ac50a3e44c90248a9c95a2c8fa569bb0d8a23e9f2c5415283fcf13b9022ec9b36cfc8b34d6af5)
(br 122
(k 6 9 0x5dc7ca09864551f5aca429cf630c72ad5363c5772311622de210a5d27e4fe329b9f54230c8b116856487d2041f59e8b4549fc756aa32321f485508857888ca3a788a994cfc94b956ab1)
(br 114
(k 6 8 0x53c3656262c54d9e448e028aa3a84a84568a59239eb163ab512b5893d8088ea133d4ad424355ad3)
(k 7 10 0x77bc41758653826d3a26cf2b57fc644e9e226c5dd4c9888b50e32f15a95314b7cca58b1d0539e5066988926cad78852e1e7908b1e64251b2430e46f162c3469a0208b539e5218c8d39e9290d39e88b29e32ff5293d13b50c9ea42485467d7fc656a2d43be56186a11fea79e83d9f2ff4d9e445a8d8b15))))
(br 156
(br 130
(k 6 9 0x11926ec5123789fe9bbd467a6e465fe5c9f42e656485237a83db3e329d2327ac747aa2618b13789237f861cac8ca469b9b8729f43da569d22d733d)
(br 142
(k 6 10 0xc51428cb94509925abbc0ef5096a7b33d46f50ad898b59e9eb2918a0f64eb15ce232a372ae4588cf4c49899f435a8a1ab49d28deaf1)
(k 7 10 0x91bc4275e2f913d8088bd2c5c8819e8b5276e74ea8e32e51ca314b9958e7284b54d85abfe32172143177fa9473b1434e6e7fad67a34cb54ac9b972116a77fc642d50e9b5ec548c89d1873d8f93d26cbb9185295a30d3af10ff458c326d3ab513714aff3e88b2655a0e3290faa54eb4e42246b51f433d6a50a7546f5)))
(br 130
(k 6 10 0xf51ff19136938b9908ff2e6561771f1732bb69f48f867bd6422cd3f33e329d1769589d8f941045a3d8a4ebe4e72e92b47d333d292538a7166e55c93d3d5e31d)
(br 142
(k 7 9 0x146e50a372a0c13ab150845ae49d3cc3c3d4c52b65219e8b4eb244d91654c7aca4f64650f52e628a890a968b67ad44d946314ad2d6521f42d885394f6a75cb9c599f24c4ea2c50a1365da648b7a83dcfc45b3d6af1)
(k 7 10 0xb64dc6498a4229df2f1242e721e4f60239e1207b22cbb3d13a19e5d9ea8e32e52520b54ea8cb18ca7a0cf45bc49899eb590bd47a98a3fd6a242ac8b9a0c3ca0a84b0ad4fa3fc7fad67a1418c9362247d1fea73cc3c4db2480ad57b15)))))
(br 86
(br 161
(k 7 11 0x4644d88b29d26f139c879ce2d4e73261213e7f99ef739e33350cf8783dc4dce2d4e78489339c3d976cf13e67bdc499ce4dca5a76b94f84d53a7b67a8e32e50ff33e1e52c4a5928b1e2bb8b8cf1fe649762eaa5d259ea31e267ac41ed9e2d48b7fbde3233cf12d642f51465d84e9730f146c9146588a364972f1498b5324b94f90f2d4c9678b30b53253a788935ca8dcf1d)
(k 7 11 0x26ee7246f12467891373be48988f2e445bfe33350973147faee4619f13738cf22e8f13d91a2f370a3738e73d91739d0e22d3e256e749ae632e50c96296a8c8cf8989b2edde44d3d948e719e235ce44c4597b1949a144fad57224cc913e4c62eb578c743d99e3252a324f113b4999e7fc654613ec511d7888b7fb25ee116bb0f6d312333d3a33dfeb509921c51a4c7b5dbc642f5))
(br 122
(k 6 8 0x9d14a30d3af10a5b3d3ab50ff64a6f1513f6199e2347d276762d5ff19047a9d8a31d3e618f12d4c967c743949d5a854bfd7613b3f33d8723)
(br 140
(k 6 12 0xfa45c5422cf73e8bb31d1a33cb30f70f6ff3e94e45ae4c34ec1419ef13fd1633d3ab527e4fb141ac7b5856a294b516a8f5d87d19e9d6198a23a7d13b351ce39d06126c34ba1572e5)
(k 7 13 0x485152631d22a39e3a39d163c4b111d4593a475cab516a16a9512e5a9f5cac322a8291548d1d72ae44f9dec5a5882a94b51dec50fae55dcf419273c75161e2c52d44757294b9576770c51fe8b18a61b962a2d4c53be3a9b)))))))))
(br 137
(br 93
(br 126
(br 89
(k 5 8 0x9328cfe378ad5fc5c3790d2e52e14ab9828c75f844a950d69cbc5c97ecf)
(br 56
(k 7 10 0x34d0a116a7468bf34dcab911a2628925644b4d2d55af46388aaaa8d7c917262ff34c474a5be517266968a9bb662ff49afdcaa114745d2f33c698ff87a5e8b8688486f24e1a22dff0f0aaccd2545bc5f22624965aab34d7a052ddb314b5febf0992347b7fb4dcaad)
(br 67
(k 7 10 0x96aa4651ca5e94b010cf548f1394c7529f472a2e28ca91e287a94ee097b4d4b170d34154ae59e84291aa95fae41a6a57c9091572d34d7a4b484cbd33729096384167a96b9419d2f69a962e8921a7f845bfca9a6a97c361e3fc7fbe45c899a2dfee528e45832c96a70d07f609f3175f843e823fe5abd21245be496b955645ca89334bd2545be5e2ad)
(br 45
(k 7 11 0xcf21a56cbc3dbfc434a92959e285861ca7cd7c5ea1a72d1d5677054943474982827cc9d1f5f2bf0f558a90faa5152a707b4cdcaa17fcac3e54286852a24529f2a17f89295aa578c5c558c35c92d5485f956e522a7c9128d50917282ff4bd4ac7)
(k 7 12 0x2acbf10a3fd171a72f46c34869f45e897c3cd3868bf34dfe6388fa9487a82bd55a2430c933e89733c932ad0a34d4a2a41a6a597a2d1ab90ad1dc7b22d1a41452bc4de3c452cb50629c60ab4a49e25ca95a615251a347f99e995f9010e53d8ee3e516ad116b912da087b1dc6f84a25560a563c050d0a5395563c61a890854b99e21556116f1528a921e8b9fe2a65e8b46ae6f245)))))
(br 127
(br 136
(k 7 10 0x34c0e35556ce482bc4699e3210ad728e50973a8d32adcaad1125c95aa54595113d6294b538b93b55c52a63531654f51e2dc7b3e84cd84e2394a922d5b3f5acb4224ad729e22d443ab49eac245862a658f5719e60d465b33)
(br 151
(k 7 11 0x608ed435330f14622d8315035c8c9751856b4c6f15a224ad69add1616a2b5a65fd7456bb486de4f64507b5196c8a90d272e514e51c544c96b2dae84697b1511669c3445cb66621e8ccfd150e52e6c28ca932d769c43c96a2a5a62945ea9d8248d4620ac73e482a02e525a2fe1f0d4c8f925b0d3955a87)
(k 6 9 0x1a65fc84728ad45cb46997f33117411f28ca7a31e0a3bca920a9e8ef2a65ab75a853c64809538cadd7a2347d0691ecfb3d305ca4b490b955b39)))
(br 120
(br 86
(k 7 12 0x5bbbc45c8454bb4295de54c9425f558e8a524d5713b51e42a592f99a2c2ad3217cab2fd262dca98ee9338824e7a3348c5b2ac49afd0f3f92be41db3faa98a10e8b4cc5b90f5516e4388745b165e4ed2f10f2312634d6e4752f98a466d13f97891919ec51e9624c91aa6879fbe44395349ace4b0d)
(k 6 11 0x7ca84b508754bb482a1a1619f97eb30e259ad43ea964a9920a1dc8f2fcef9291554486cb65ea318a3158e24c7b5987523431d46c586c443b54a2856a3e444c358ab7))
(br 124
(k 7 12 0x97a8480a4a24aab31e0aa51232fc4753d50a665e23a48c8f36a864a60b94558ab80a4abd0b78797e49453b04b7408a528450afe5213251afd8e4f45bce41b67a1b4995fc9556c50c14957a2fd2510f25723539472f62c34495ca84a1e3952508b8ec3c28697a2d8a25f097294b92afe52212bf15d26b0997c3e1a4850921245cd490a671d246e508b9a9238e9cb390da4581c66b3faaa464fd27a0c9556ad)
(k 7 11 0x4ed2345c4252e5fa460df2d21b234ccbc8c97e19f274fc61cb51e0a743cfd56156bd638a986c442cd5a1ca59a8494ab417f499194987c365e5562211f191ca59a8472a4a88ae492851c95115cc360aed1195e9252dd6a24aad08d97a84468b596919769c51e2b4a19498e26a449353dab42b59f2518b115592f056cee4aab43e1aef)))))
(br 85
(br 126
(br 99
(k 7 13 0x4acd444cec388255134151d1c5081f24ba15860ce8d53d84ca34cee5ac99425131f0679588b4ed130f0a39293f3dd164944764aa0cc423517152121ee854c9164254689a3afc2628d26af94c9315389910a264a746a8428c6798a5682ff)
(br 105
(k 7 11 0x4ecad08527542f913d4ad2a26af950b0c9a95ac904292a46cec42cd4ff868b28f7354ecc310f4fd3742c7499bfdcab907b0d653ade7e4763eb30ca3b92a21e7f94d122cc215125310e214ee474f937d5ce21bc9121e379fe8b27e7fa3e975690f282619da4d64b3f2229aa771f3d8b9122ad12d5293142a2a895b9475cc3b67e51c4890b3f2bd844892e4c51d42ab496a241125142cad1ebd)
(br 81
(k 6 8 0x2941a57e61a542e54a4a8891dd0b3f17e7f8cf3fe6633e4e4cd254242549d9ab0e7f0d095618a11279aa541a47192ab57ef913f3fd724cca91359f8d23cd2c11731a5a669fa157ee5)
(br 69
(br 135
(k 6 9 0x23a9aaf48ea6ab925a434ff989924b4a9cd45e9cb1d5ca2426b0d5e90d6493b4d5732b26a8e9254c4216be5b21c988b5a15f2715e90d64ab4999313e6d62249abe6a6256f94d5febf)
(k 7 12 0x23c3c5155fccc4b5724544557e8d193413e666ff11e325fe3953503dd2dcb312cc3fe96f95fbdc27427b354e97d421ed2a4789aa1c7107b52acc38a3c29cf646bfd72194ad1c48917c8f1daff15a298ad17d013d8ad5b91f415e9011c45490aa111da5a2a23e6a42a2492836a3c9c89e7b9a87142ab5921e32541446c5476a8251e4a8ed2c30c2412a7ba5a2a54cd441535368f73d84796e6344a157f3f))
(br 75
(k 7 10 0x4e8a0a6a9ea752ac30ad86b244261a4d41ecf331282774a90d4c449d5c53d0c9f9fe54e1e5313f539da84a3d1225a4d52da4bdce525a9ac255abd17a475ca598bd2cc4b4f68eb95da1ee8788d214959f96c298e54d4cb4b61935434214a633cfe66b9)
(k 7 12 0xa91865c99ee53e417a7b4495a26a29d0a84af4539dab919ebf0e52f50aad9f8bd266ff13acf3b87faf486b249a952b99596c9695223b3717f414285ea74288e55fa14a08cf29aa6662849517ead19e5fc945997a9d0b923a9aab5255e8e55fa14378892991ea9a593f294cf3e4ce17ef9186e50f647af457d413dacc5e8cf59a742944752547cfd7a2b48923ab909576a4a1ed42bf30dca494c37ca14b6f7))))))
(br 136
(br 123
(br 142
(k 6 11 0x1df572475154c5e95aa889fa2ea65708b28dde11285135314e544a8c3c5128b5f864cfc891ca9747d1c14e7b18a8b28dde2a4990894c50a8b5fd7c568855a9cacf)
(k 7 11 0x8b117213bc4b88b5697b3508b5289ac04b926aad5a8bf18645af484bbcc762cb4628ef33cb35686797ead1dec52f4f64fc4ab3cc52f5872524a1ed6654d7a1865f99f2590896ae5deed26a2bb259180f6bd234adaecfc468a361d1c45d4e3219e5f8b547c045e98e61a244596aad0c344b165ae5))
(k 7 14 0x5b07b5383d91a8ead4c30f6ed12a5698b092dcfc9aa1a3c45a91aff9fccc4490d234e77f884bbc3d8bd46bfc8689592895314b2090a256e478f70d42bc67e8b2424b47fccc67c9e1a2fcff19e7fccdca3152777884bb484bbc3d91aff9fa8c315e2264a3778c5116539328d7fb1c7684fe1a8529442ab5e21474fd1ee5809471cb33264909ca9fad5fed3))
(br 146
(br 123
(k 7 13 0x3943392d474e2b503da557eed27a3e57ec513b9f8bd8e8f63148caf54a27ac52f5f24b48ead59e8f0a5315de3947cb157e4659ea312208ca3e6a8ecfc4292243c8cda27f3512d72cec7297b233d8c50f6bd5284d4f658b94244b651bbd9e2548708ccd5233da444757e8b5987122c5f8c542947230915fbc5f2ad)
(k 7 10 0x6295a6390d0ad62c3cc7458ad19f0951bbc59886c3c86c9ddb052468e85fa544a94a8b768674fd233bc4fdde90a2d5a34c69accc78289588b28d7e950a35fb14518856993343c9da3b3f45ab61af10c7368d328d0d4a8c75289f9473d12763946bf6282de7e8b13f47b4d7a1e33f0e20939fa4e715f88567a8d5af9))
(br 156
(k 7 11 0xb51caa12e472872cb60a2e63a7720a1de7fae4c372872c056a27ef93bd8b3d18e2d5de19f013ddcb190f9528809fe8b5e867bfc22d7b015a8f9828a31de4fdf28b62adc5a9de4b499b95fe08b5ecd445cb433d238cb942f4b3458ef2de49af50a2f44bbbd8b1d7b8e51ca45af43dca742838a652e519330de9926a7145b15f2ad)
(k 7 10 0x1de275f2a303b6430f789fe2e4c57788aaf44ce3a5fa7ac57ca2c3be3a395fe12f2913f45a1f351664a487cd5233dbb61222c29d0a4cd2e5190f45cd49094e9988f43c51afe122430f45b943152e5389a96f0f458972148b99c75f2ad)))))
(br 105
(br 61
(br 89
(k 7 10 0x12724a78cfd1f09d3c5257b8f1434e58f88a9019c90d78c7eb72313924b4b8fb9c40456ac2fd088bb4fef19f876bf4254ad9291176bc63f3b13f49e0a7c8edb793949cfd5c85e93af9948f92bafd15a4a895a4c245a6128abb61b2f)
(br 69
(k 6 11 0x1fb3f2dd3b1fa4a49d2e5ca275f210a9d1daad86cbc7c89d9097eff0789dac39f8b91e2b79d8c3a595c3c58615ab77f95f1fac322a78adee716effa58c12e4bf09d86852bc642b79d9fc2d586f7)
(k 7 10 0xff3b45c8c12fd2a1fac34e9624244b97e5bbb55b0d0951dd462542553ab1618b12857e2949d5bbe45c9073f53a2b57e1fa7ca945a9da9d5b8ad274b912f56c247c8fd4eb0c7ebb52ebd15a5c89f883dbe5e2727f7fad5461da9fcbc5694b5abfd7e02fe5efd5ca8c3e67227eb97ea7586e5)))
(br 69
(br 97
(k 6 9 0x895c82e4c74abf582a305fbc4577ea848688578aa43c65e60886adc4b96e60ae49c92e3e5e33d1732b7e90511d2ab3142837ae67278bf60e9d)
(br 91
(k 7 11 0x14af9037d0432be5fa9d4a4528854e88ecfd2f59a2eb913a1fb3fa58f954a2a2762765efd032a0b3f4cd3af942c34264a9428fd042a265f0d25f054e8769fa891fab95289facc92a5e8ec5d2111d9f93f97c355af12b656e7e434a52d49ec548a99361998f12a67615a54ad47ca424167254a94b222abd3e50d0bd3e50dadcc43e5fa8a89d86ccd0a09f334ee96ff)
(br 115
(k 4 6 0xa59fead1217fad456af42760a254a32b5fec1)
(br 127
(k 7 11 0x22a9ca227ea944495ac10a12e444a8e76c717e5aa0e14ab97e883afd5a6f25e41ca320e60a354118e2fcb972a1b2fb5a1c90a1a2b57a25486a42ad6085ecbc8d505722a4a116a9913246ab57e1125087ea147eb0572a56393f17e9fccc3e67214a8ab950d1825fbe65e15aa54548ab04f999dac5f95a8a91227a3e9fab92b54a7c9053f51560ced4663)
(k 7 10 0x304b91922957260a9c52b1c428f954932bf0b3978fd3c4bf14ac7839bc9fa963f4c11fb07468639e2fda0886a4b3f52df23f45f9fac72e4a48c19ec345fbc4869fa434bd2fc2857ec77cd6c4ea1a27b0d7e90d2fcc778dae5e87)))))
(br 149
(k 7 9 0x9118e15b25415e2990d6b722e26e2757286bf4529054ebe56e7f18637a7e30c7cb9e1e13f59bf44ebe56e3b4f918efd1fa63bc47e9e23398e9f9ae5ea71e27c8a91f3471fc7e8a521a9d7c9ad6e2847e9f3471073f53a304f9539ad868f)
(br 157
(k 6 9 0x4e4fd3fa9c2e4f13fa8c3f54e4b8ad3f5666f14e3e47f518c159b9c17e8359adc0ad379fd6639c6f5391e11a479173b4aeff1fe47b9d465b)
(br 165
(k 6 9 0x39c4fd46c31f2b709d2a4bd5bbfc619ce39d463c4f95b8c339d1f251fe13abd23ab33e447566529f3175b93f45d86fd1f278a4631c92bc62e3c48f7393318f4145dff07)
(k 7 11 0x1f33f172972cc7eb1c83947230549215698d2eff17a394f95383e65e635192f59b9c29e5e83863a4e1967ea70b9435fa78a4e3b67e9d4784f61a728fd2258f2f0fd97cfd46c30f18f9417f8225f286cbc9e998bd43492a1af92ce4e125789fc549257ca3c868f918676c351f2f132a08a976bfe7eb7))))))
(br 81
(br 69
(br 95
(k 7 12 0x11a7e9f2a0cfc4298ea09e3331828a889304f94c83960e60a2b3346bfc31a9699b9c7c8b99f8b9b79e23c5ce7f9ee7b1ca7c8f739444bb5023b4fd5c8a3bf47ecfc8acce1a24286ccc629f2f778b0c5c8a5a2ab93e90d428f15a886a66f162adc4690d568b931d2a2e45f428a11da7eae4929fb0d31cff8a8ad01f64af924307a598ec52424c6ba7ea2a951338b9158690d3b51d90a15e293)
(br 115
(k 6 8 0x3e44ea1a7f3bc3e58664a3c41490a5ae545582ff0c17fccc448f960860b0cc9479de1158391256b05ff4b)
(k 7 13 0x22f3f1052d4c99f98e78cbc7ca667b93378d7c2e4b53267e172932debf3b0325fa7cc5c435273b21a27b0e7e1f260c5dde434b930c86b243c5873331e5e1e2b90f6b51928cb05fe5b17221a78bbc2d666ff5ba0c2e50d8296a172932dc44b0c569131722e90c1de24792541cf918e5c849b1cc3508892b592fd9f8f91e25aaddde21c931da509217895c7b0fd2bb1c2256e3db244690d2b5925ab05ff4b)))
(br 61
(br 165
(k 7 11 0x4fcff2fc4fd825fbe4305ce2d6be54d7e3e59e43483a73217f89d2e50d242ff9fa542e60e13b07678c12d4bf18641d6a9d434b99f882a9c13d725fbb441d9eb57fb945a9239f90d3c57e2d47cca43b60e7ea759eb316e7f8a7434ed5c9233fc7295ae7608f93fd9eef)
(br 157
(k 6 9 0x1153b48a8ed4495a5fc346097ef91f2629013b5725f8b57fb947e8b5728c12fdf221ac92464bae486afddb3f0ed5f9e218a92afcf17c8ff4b4b52fdcaf7)
(k 7 13 0xf939cbf09d679fef70b52759e738c939cbf0cf2ce5f3d8689ec3467a7433e7a86b9c1833586afc39cfe5fbc5f23c460b9ddf270b93c57e77880b94ef3e417256b9c9796c347cbc65e2743be46f17b8f10811e2274ad649de5e1829567c348aa1a829e2739056797ef90e7978b5414e7678f15facc314ed919e273bbe4e32472a4a76afc4bcb69d186494ed2be5b25e0a64c344b96a25e0a186e55fae67f5b)))
(br 157
(br 45
(k 7 10 0x9fa3cbf0608ed64cfc7ea32c7478f73b4254ad92be57e9339c3e533318bf3062e18264a25199f8bf1267d29d8eff0b12d5fe52c7fcfc9e07d729fa86b0480ad5021fa868fd7fc5c7e83ab261a7fcfd5224af93f566cf)
(br 53
(k 7 11 0x92b9c495cf5f05cb9672325faff0e5809f27f840b25facf1ce0f962bc4e722ec97fccc628ff5c96e246c11fec5468629722732149bfccf4b9015a90d10286bb410aad54bfd933f0c5325fe324b567bdc6491a4988325dfec7)
(k 6 12 0x1334fcbf1e25092e3e58a25d8223d92638ed1ee78a2a951e28abe43b62ae51153eb1d7e930f154adc13af96091e3e533979252d54b5fb9c455f222ec97e87e9f286c5e663f4f91930d9f9eecf)))
(br 165
(br 53
(k 6 11 0x16ae567c0445e7a56be48288d4f5ca56bfc414f93c67a8c8f93c55b251924fd6e3258630cc919281678c10a95bae444b1c56b25fefd1ce45c1fa769ca5ad4c7296b179ea059e4852324dff07)
(k 7 11 0xe711e1caf95fc5c395ceef0c70fae549bfc33e020c333cfb3d0e53eab5f24b4e51722e4fb3d18f197fce4252cf15a86b9dde3bde2073a3cf13ecf425526bf17e23dce78ab5f32517e224a0afd8e0ad52966c909347b04638957cafe2e0fb3d2fd862a4812759e45cc713163a4dfefd))
(k 6 9 0x1e264a4c2d4c93c6bec30c99f906b721a3f4f76489524e8124f0d82b3c3c4f9979de4359e7bc8c7c8b9778ad15a914564ee7)))))
(br 97
(br 69
(br 84
(k 6 11 0x50a744b97e4d61eb927e99bc405097e7ef105f3e6570f0b98aafdfa274b91da4fdfaf183a144a878cfd0f86a644fcc92fc7cc3dfa2fcc917243d12f17696ab7)
(k 7 11 0x4fca3a7ef7101408b93c643073047e92f6085c9ec9f98ec14aacc869ca1f286b156e4048f0bf9fa96f15aa648096660897a5cf10974ae1e43d3f8292b78ae5fa3b50f39c8e9dab517287c143f5055cbc60e4bd3f0657c90d42c3c1124e4cb4b9fa1ef15ba743c4f73b4f9928f94947bc7424e7e87c151513f59bb60e0de9d31c3b67ef114b9f8de4792b87ae46497278afdfaa1))
(br 149
(k 6 9 0x2a69d50bf4929fae5126a90b73b60a27460b9cbf7c89d2e4bf7e84ebf5e24147c9e3391e3251524e8954d572fd879fc14e6f14e49c3dfac7)
(br 165
(k 7 10 0xf13dcc71f23e58e8f1f2b71ca0fe0f73d4ba55f21199aa4abd21e5a89a9025ca5e32e57bb044e942152f125ca19f91731c7c8f9394c78285b9fe2f61328c913a789fc869524157259a5e7a2cc5c96d7efd)
(k 7 11 0x73a3c4eadcf711e83b1c2fdf27e84ebe4b37885faced63e55b0fd5e8c1869ca5053d7cdec5ca0e1cab9435fa78cfd2e10d97883af49ab94f9a9dec5b8793d4d4304b7290bd2791959a742856a7cbc5ee7b))))
(br 99
(k 5 9 0xe52745fa0e95905395169905fa4dcac127e126529fc6f20f4b282bf8b82550e4cafe5efd)
(k 7 12 0x1ec325522e62b5f0f63256f4b0fd86afc50c5fc1d262fcf614a56d2c92afd6ef104c98256c34b93c5161fa83ced260e7a1be417aef73b04fd17307a5a5c4999e13a6b5b90513af10f156afc252ad5f8952760a5ab3c8496b233d856982e74bc9c0f192ab4b64749917e649e2ad4580912d55b4b9484756ac14e8b5789ee461922656a6b16c254a5ab44aad65210776c64b54e9ed9ef7)))))))
(br 105
(br 131
(br 149
(br 73
(k 7 10 0x82bd478ab41cb41738af2fe2e2a4a113f86ac5865f115395423955a30dea2b4b1869c47a8bf2a4b1728c75287d15e589c57a2fc54ca50d3c55b251e24262a1528aca4f19284361e5fbe58630dce1fcaf1fa2b5e2bf8ba546188e97f4b8b8c38284ac5de212afd39457c15ce1ca710fe878f15f9f48797ec32594b255053c4414bf3f43c3f4f156afd16b9)
(br 91
(k 6 10 0xa4bf44e5273587190bd452d1649d4b35c940a95ec95f2495fb611217aca40fead22d22549331875b4ec342ccc34e89ea96792fc4ec15fab9)
(k 7 10 0x1471ac49672849e2b30f594a1a78a6c2644c9bd7e0fefd21a82a4a8abc5663f492a2af115a3f4f14a9726357c5c2645ea54c61fc962b4953586b22d6617a4ad0423d7b252d536e70b94e8bf5083d65e5fa15521055ca745a902a14787e9eb390854ac54264957aaa406b97bd55258bc536c3)))
(br 165
(br 69
(br 139
(k 6 9 0x132638a53f4f1599bc1fd7e1e27f59a1c60966e72da4750d4f533a487f4cd7292adc5c91516f3d2fe664151512a5ccf6422fe4a93)
(k 7 11 0x1f2bf086bd63a475257cadc92892cfcf1436428eb9ca08b72f57b436668c9412d415af5a0a4c21c5713d0d3d6a61c45e982952b4b949cce42ff04256f5331cb98e8c72e42f6833f8a9053d4c715af12b6b6bfcb99085e95b0910e5bcce1a172870ad23d7ae708f73ade4b2f))
(br 61
(br 151
(k 7 11 0xbd21292c34509255ebe45a856c34bd292e50b186a561217e950d6e51fabd92d4c172e52f6823956a2545bb9447972bd92cfc16a5bcdf494e9090ad4892b25868fd5cacc3a9f212a5c9f6824c8992c44daf47e86d3ea964ac7)
(k 7 10 0x3942d5ca86bd41418fa756672c1490872c264e294a192be447541599251e25cd042dc72a4d731d9fb9c22a729eb4115a992d642434a9a82e531e3eff1ea8689d2fdf24357a172bf47cff7285f95e6b125789fc4150d78c7c5a882a4b498f97ef75988ed047bc958f23))
(br 77
(k 7 11 0x1830d3c43c6428a8bd3c64a3e5258689d3c499a1292c364687030d05259fa4c5496a21b3f21292d4d7a078a64d6af056c365e4363e6f59b9c434de3951947d210aaccd09869cb23278f53f50d242486667d242990b12b61a729494f57b090874a97a09f2172ad6a617ab54644c8711fd6b219f852a824cd267d2658eff)
(br 139
(k 6 9 0x11912a255fa8ed243f67301021d2a82cbd33a4c348092a394fd4ea1a28c448a5a48a541addff3d08724e7e1fa936383ea949514649ab5e325)
(k 7 12 0x2a6bf21ab315e3c5662cd0f2317a7289d8684eacc4751e0fb1d4eb950d7a892aa413af52b68292acde213224253e3a7d5053af52130d0a92951f257cadc274c17c8ad2d5ca2748f5e84f53f4eadc84a4abd8692f4e5311e286d244365e91a550110f2559b9c51a46b38b7242396827d24299095868953f53d5e9cb09a99211ea72a667e2427a8a324e2a28c9386ccd8eff)))))
(br 145
(br 77
(k 7 10 0x7ad053d4ac843d52a8095392ce4405ca3e64a4961b332727f89ebdd86849553e47f952e52aa21c6f4ac366615a86bc64b7b054ad4c37a97a30c61bd51d2f5f24e4e721e8727a0fe27ad672ff7292143d3d07d2a50e304df338690d14b2530d8f5b)
(k 7 10 0x15a4746f4c92af52f430e0a2dcaf7abe42756e2fc4caddfee524e8484b9f4579865b946a999c348791d43612264973c642938e543521a69279e8f9212e50b9728977ac84f1a091d0ff72ad4829eac317a63c96727b))
(br 77
(k 6 9 0x1eb213e47eaf454c345797e930c7484f97a9fa2228525e5fa8e1ac32221825a95af590851861608712555a42d561a16a60880d557a8b126c705e9c4954050e49cfe2aff)
(br 69
(k 7 10 0xf13e488b0c86915b4a332f22a869fa455e31721a43622535558a884d5642ff13a78921455fee7186738c32dc9e3de1e1255b98e6b9794922b554f5fe2b47e9ca86a149715af11ca7a872adc88a161aa95fdac2f97e3787eca492be56e1fab91ea7e9e2c321a7c8ad78ade5e495157391113d9fa1b15056bd6822dcadaac85ff5b)
(k 6 8 0x3e47aa227cb0c5b8812750d43cbc949f272b9c2a4869eac72d2aaaf52e2a4ad5f854c54e54356eff))))))
(br 127
(br 145
(k 7 12 0x5abd4f6bf1ea9b2ec2fcb531d3631c39536b50c78cae672a31ea8c8849ca7b28cbb1521bd7a9b97ab45d8f916a84b94f61eaf922a7aaa422ea123e7d9e9ea56b9443af6723d44ea130d0bb97af44c8ad84b969ab720a988c72f63226ca322af97a8b70f69726635a8c25d5abb22a1f46f998bd0fa9584a6e1ac1)
(br 153
(br 134
(k 7 11 0xbf2e417a64a2cbb4489f18d2ead1315f9461d44b573353955b1109f4bc98a2abf5e97217a952fd5a324a591643956b951bf49d97615a4fafcb1b582c4a69b162bbab87c9769706f56a2c45a7c2b89f37a6e5e2b4f513e9516126d1a24c9f4ac5546c10ad448bbaa931595554285d9b5ca08545aa43e90aa307d2b68945a7e2ab7)
(k 7 10 0x9ec44fd1fb5b2234d25a4d5fac11fa608a127d6f150b7729da2fdfa2dd2145cfd8a8fd2b4b522a9eaf42b57ee588cc42d62a3942e4a17297b155b89ec544557e9eaf41128d13ebd2d57ee588c041372f878c72fc0fb3990ad4fd1f24b4534f8f951b062af5))
(br 157
(br 136
(k 6 9 0xe52b4b922a72d6c429ca82c345e9cb011ca991763956e518bf28d1a2947d24282a24bf2b53f17046b9454ae6622f63225a9ecc426cbf4fc5602b5)
(br 126
(k 6 10 0xc77bcc415651b1c4aaf663152622b65211b310fe5d927294b47da7c341ece5434fa76c7c4f860a2a7ca8e1b17)
(br 96
(k 6 9 0x1172deb596c6427633050bd988639f44fad4bd8cc548fa323e62a2ba1367d9c88b5dd4c8a93226d6a3ea8e42f522a1bc4a9ee421732d177211464a9731510590a2b5d45a2f0d)
(k 7 11 0x25b1547c56967a5a3f210ed09b51c566245c2d547158082dcc72d5471547c14a7d5b95b217a9212f426a7aa2e42ad08b1da811f6428b87d0faed63a8e333907a95e2a8ca1a1194557a3b61a8f0ed868b5142ed729ec454f513a54c36b68b5b848516f50ed4597b190bb56d16177211773f76c355a0b57ac85332f))))
(br 151
(k 7 10 0xf516a284957683dd6d161533f146c729e8b7ac544152154d361ea5692a5cc8484b94f71f1762dcc11daad15b354f98e4dc2dddb49116b95ec64908bb1ac3a9ecf9a4890ab4292ad2e5774f45890ab472844aa62ab7768bd136b1162951ca4a93e45ab6130d)
(k 6 10 0x2732116a5b8571ad827ec542dd7a3053f1903950da6a7dfa6083d58e86b045ca1a72bf4f6262831ec3969a396829f5bc7c465460831ad4b195b827d6e1f26b51c35fb17)))))
(br 123
(br 126
(k 6 9 0xb30ab7cccc24abd3e6671d4441567ab1e770f076d4d3e52d8657c3b8ce3dd4d56156c727e771f23a31cb98787c92560c253e4751f18e5c8b9a9c3d572b)
(br 136
(k 7 11 0x17ac317a52a029886d2964a8b1260c15e94ac73c53e12542af4b561a6c2e5526390111d9fc9492ab57a2f4b526a5aa4aad4faac5e8bd3d85ab0c5aacc80a4abd24ac74d9250b58e93d82a4b1f13f92c3d572315a5c93531e621354fad411e9f5aaf60231c49a5e18e9b3daf45a88f5e83daacf156a7e4b3b)
(br 146
(k 7 11 0x4f91eab47c12ab12958e5c8f984cbc97a0243e624bd4a212c7609f33305aa7d827c8b12e47891e9f11eab8293731cf197cac27d6a5e8f113e4aaacb91465cb1e0b3b172264a5639865986b4385e95b293c443b1d3617a9b2ccf116626d4ac73d843dda52b1c1dd5259ad45eab5561e2b33e476b1d4723)
(k 7 11 0x1230ed4657aab2470110146647052628c8c331dea166b513ead84863cac265673d46426566f52e60b2f05f8c884ab48ca1eb58e86194ac77a895256b912a1c4955a93d4754e479214ad3a1272b63bd413b2f5998e9189f95c660ac1))))
(br 135
(br 126
(k 7 12 0xb70ab33a546196ebf0b99284e8b756a2c9b86cbc5e9ca6389d29cad26e1a31dea21b1547d173045591f3db1c8b9ceb914e4dcbd2a292b982cec739861f25399d560b645adc5262e31d0d3ea9cbb97893095948935cb0c3e5424cadd7e0a563c94a4ae60b2b)
(br 122
(k 7 12 0x12155a46950368f23da96a64ad536189512ae591c948698e9c90d9184e92b2b12ab52ed86c11568685945693a164fb5ba9ce5259083950da6ced7e13b0d82adc07c9cd4f2b16e8b1ec2a5869ba982dd4f2b26e6e04da1d4ec113a15b5b4592b22d4eb786853b058f2f)
(k 6 10 0x125434a690d9180f6b1256a563c941633b5bc360aed2462fc48dcb055b84da0a2d4a95fb9623010e513772cc50125e4153b0d5b86189d5b8b729eae29c524de9b97c3582f9)))
(br 145
(k 5 7 0x2b51112b2526212abd92a1af9057b95462d4bd2e44ac364a3962301)
(br 139
(k 7 13 0x22aa30b392ab4495324953b5189d176b960c1488886c55470114614b2560be4172599acbb12515b0d53cbc3f87f35a8e9612ac1172a70b6af0f24a852a2491274952d916b30b982aec5696660972a39d82ecb957cf49e99c15a6f5d95e22a609f24f53cbe56fd)
(k 6 9 0x44412ab356c950116e608c114a3052ab39293d88c14728e512986adc59a1a72cf4f2136bd12ee507d53a4a39612b3978496767b17a6194e4d90959cbd2a304b749460a5429d25598a572ae60afd)))))))
(br 97
(br 149
(br 135
(br 126
(k 7 9 0x14325252a712594ae44547297a639e54f2f0f922ac75082354e4eb1ce55cc141c55622c7d5484d916a950845aa572bf049a2e5224c8b07b415269d5c84ca2d521ed0d18229a793db1d4e1cd4323c8291f29e865f9ed5695)
(k 7 13 0x1072e492a0f0d12a368b98890d5b841529a4a5422d425498f2516a82a2a22e4ab90c9a68bfa8c360eed09c92a9d829ca5e8296792fe9a82add8a0a94ac1e1af9044516b90509742849967afd17255a88b3e58a8284ec1e1a2c454c446391654c1ddaf113a67923394cf12a72a7e3962a8f92863ac449916a9838b1072c5450be4e63fcdc64c356e4b45aa043fcdc2556a9d09d53b1c64c3582f5))
(k 7 11 0x111047c9e4a4962a86be422a8f2231f1fe4e43577050b912b1f15259afc5c9fe4e22b2f41576fd04a97286c144785cc153ef1af9532e43e52b0d1261c53ef15f8f11523b62a152ed3140e36da3ad5e2bf115948a98685f16abf78b9c33dce3f46293d3b56af15fccd16152254a9769eac91252e515768a112a127495c9bdfb051524157224c8f58bc58f07))
(br 145
(br 131
(k 6 8 0x3dc3b50d9992217ef7a0a8c434f9938f92f5ee28d8e7b1ea868f13e50d518f14347c9e28693e1e4a47cbc5ee1ee2a52aed4158e9b)
(br 123
(k 7 11 0x29cb3166639ec63a6c4d8b57898e0bf82a5419d66b531487b95572519e5f892aae7e1ec9b10aab3b98ea324a7a80cb355ec65258489b12a3d5669d1cab9232c782b045994e39546404f13d892cfc92ca4f11ca5eb1d361da9524a5c92a90ad4c52329293d494f6bd21e8c90f808cf2fd3f92b955711)
(k 7 12 0x7aadc4c50d7ca0247cf1435ea7b2023e5013d50294860cbcb7868b73e44caa5e212a82a5ea763a6c7a9ca3c50188aac4950d789da16ea97aaec2dc5b9529d86862adcc1434264a15d947257c8629ca43e1a0e597c35769910d5dadc5a88aa561a2e50d1dc7f296bf21acf72a8e02e7)))
(br 131
(k 7 12 0xf10a378afce71da2e494a1b555f82761a25e5fa157aed8c84eaf4c7434f9878a12e45092545552ed15586a742648ba1552f5037c35724357ec524a8b8a6a14389be42b57885096a5ec948ba425ec54509155493afd73a2c8698e4852911651c357e31e820e26388586bb6322520e2eda9af4255faf91ea76b1c1c6525354997c361e3d51511187c9476b1c17e97c956a7a98b213e40e29722c9d97c35e29b)
(br 123
(k 7 10 0xc7394cf92c3c2d64b0912584a8c4956a17a7298e9b87b040cf3e557258483d5525ca2cab0c14c6529b87bf428e6e788b943cf114719459314642a5cb3731c27d8af14d84c5369f2d63f19c971212f58a21480a8dca8916a72b3d5711)
(k 7 12 0x12aab4b8872dd76fd05fa8e02405fb170c1232b78b88c9eb2f18e2fde23f573432321e5125fadd163d44a97f1112a19e8319f435fbf55618af90c57cadc62a2460c647e982f55d86733c78a031119e4b8cf21e862a454c92ddd525eafccefd12a7c89512ab17ab04305ca39498a02792c5f2b7202265ea5e8f5638992dc4a9eac186cbd370f)))))
(br 93
(br 145
(br 127
(br 151
(k 7 11 0x9691b0d43aa4469094d92d4245f4b88525c8d53af44352ee517a1be1a2e54a2b4729f4729c4b94b90d212bd4d886af54ec11da98949848c53960a3150529e44a7ae580872aa497152a70f21bc57398bf1e48d31a6e1a991225083ca64b54390d16abd4d915434a92f54eb70c713d3e96a84b9602152235026b1da2a54e80a6e1aa3)
(k 7 10 0x1e57a425ca4648cc856b530a12b5cb411523b57a728809eaf90b57aaa48a8e72d67abd0fa568834c8b54d90550b956e1ca4dc0454bd463c65473907b2361a4344b97ef57c846d244d917519c452946b9728ad25c9b29d7ac1))
(k 7 12 0x63c949793556c34988bd80894b0494a0a8eadd8a13253d0d295682929b29d824c838c24aaa64a756cbe1af90328a94dc95321f2c54356e4750d1532556bc4a196e2dd5227eb77883eaaec186bd4628bd3148ba12538439230992ab6524b4c515b09212a713f194489332d56c961a2f45eb94519cab9132518c55bc360218a4955af91222cd3243829d0ead14eb762c35e2e7))
(br 149
(br 127
(k 7 12 0xc12fc5fa424850525e7eafe9213321116bf388264c13cc850553c3c978717e8a4ac49929d82212a12d56e2b429e9a8925e7ebe61e2845f9c4a7105888bf7e8ad504a72669a8916e3c4bf568a12fdfaf917e4c94ec1b19cc5fa0a157214156e1cab12925cc16721ca8f415fa1e273c85052fe2293222569624447e9829b5f83c4e79e8b95fc44ce43473cf4b118a445565ac856f33)
(br 119
(k 6 9 0x25a495e239cf18abe4928a09f2ab39c3c5325b95a939087898c92a4d630f21e2dc92ac52f508cf5a8a5a42c51f2ad27b1122a7c8ad67c955709)
(br 135
(br 73
(k 6 8 0x304b91eb250ad788c5494b93cc844955a21aad7c8ad7683e4e3177eafc868ad7892576878d0d257aac4a48813c4c74364a18efd3b57305)
(k 7 12 0x172fd0fa5fa5aed3d47ea225ba2456855c15fa434c53d56ef914a7c9498b99e294f920a7cb9ccfab892a5b2141456afc3e4ed56b3cf6434829fa284ad76d24306f3251f27e9da7114a609f2a7978fd3e4b11f3215b98c2fdfa7a85897e82d24a77c8f53f58e156fd5c845c8445c14296224c9e43d8fd2647cab5567308d295fa494f54c8ed5698de3430cf5f8c14954358886ac56f33))
(k 6 8 0xad0c12b5258b92586be45b98227a9929e221f259a6429572c18bc14529332ce3e29d1797925117b1966a118272966b98289913249c5d7efd))))
(br 127
(br 136
(k 5 7 0x4d4e7056b957f3125a4b65e314e55fc0490a5e182e53157f0d1e2294b516a8b2f65b3d)
(k 7 13 0x671cee58aa8c729014f62a0ef2a6e53e63e86d2c4fe2b3d0892b55721a6adc2de2a112e54b5158f8e50c65bcb50f116878a5234205deb551c5602264194c63aab44d88d5555b56c3c22d5abf86cbc455de5e88b2f42b4c72f86810ead97c34f58791573890bd47ab94163574bca3a488d28d730d5fb048a9177a92f2fd5317f178f88d5549785c9528d5fc3c28d1a23446afd8298828ce2ad7ccb61afd))
(br 135
(k 7 10 0x1fa6095a870f5608ef56ac4678ed889822a5fabf1822ac7ec5c305ea2a5facf5f94c568f27c8ad588f96785e9f2872c5ce058bd55af18bd0c779317c94d868fd3c50d0fd98a0286be50e3e48ca4af115b0d58adc31de215af18c8fd2e4c780821e6aad15af10cf5f8ad43bf456bb44589b3cade1b2f)
(k 6 10 0x5f9ca5ec0454d7a2e5cafd06297ab724aad15a43bf55678be4314ad7c93d2e60214ab90874f4b952c05fb170e718af18b8e71cea32de02304e712eb54a4c78485b89797c64568c55bbc61aef)))))
(br 89
(br 145
(br 123
(k 7 11 0x52c2d5056084956ac1949e2394ed63a6c4c90951883a64ada58ad24b079587693aa32b4993c536cf15d7a97a49d4b5a84c92abf20e254e6a176882b053a17b251da92c1d119484e8998092a92c1492b949889d2963292bb58e1da92a9488a0ec9789ec5296a2fe0a8495a16a92c745a93f929ee22ab)
(br 131
(k 7 11 0xf13d9fc4db3c4aa124ae4226c7b0b54dc86c6af139728e52544ac25dac723a39683271ea7684055e4baf47ab3d3a1254a9db098685192e57b9457bb57223ee53b58e16a7f13a3b52567a8c869dac70b53b5253d92567abde34b)
(k 7 9 0xc18abe4638c74c96e172e52949d2d5470112e55911494f60953db1c60932979796e24af151c344b925579464f551495e28492542428e4b1517a92c35f209d12b0d4cabc2056a395724249912564a561a4ea8e02e7)))
(br 123
(k 6 9 0x82b04578f15fc1c83907192fd1fb370c1829fabfa9a7c4e860c157216b090993ec166e2d463b24f72f15a2131f7eaac92894957255692513a5cc1492bc60ecf)
(k 7 12 0xc1829fb271257c84552ac18290522a952e49ec9dfaaf17e789ce2d45aa7492c34b919ef11052fd6e73938929fac913a869730509586afc9297222e92d2d9e2b4b55fbc4788ad434e23f5154352a504b55c93f0a52b5e34b92b9d5e52c29495649ec57caf0b9496728a9be0a095458fa76d7c5c92a6f2bde2162ed21a7e9da955fa4d8f07)))
(br 123
(k 7 11 0x8e9da7ac3c4c9daa30e5425622a57e628c51da729b426cce3ba94629da729ed8e0539f94a852447b17a7cc255a1746296b1d1f30515b0951c948ca7a4045767f254f4f616b311325ab9480c148c8bf98bb4548c57787b5ecf6a617b250b95497ab512e2fd0a2158e24a7b28ddec518a92b963b11)
(br 119
(k 7 10 0xc70639ed2a58c3c4b87a9ed2509d5391d4b8e74387ab44b95e879594f48d4768625c5cc3c5e98aaf092a427953b1cf7111ea869ca928b5274e5ac886a4b4b3c85ad6ca79089922a43696794855eb713f8696a4568619eff16b019c8ed2d622454c733e4aa3)
(k 7 10 0x10d1925897ea918ae50f67891d2c44a9eddac70991ee0311125435e21925fa545a8b12fe4ae57a821d8a3d57f437cab4828915f862a4b0d78892b95ea2648aa0aa710e82ce5f2b70ed5c98e4c4f504ab947abe4e7430e53e6869728d5a1cb412425fbe486899d05ca7ca8d6eff)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 112 (by decide) [107] [101, 113] (by decide) OMA.W315FirstRed.r_bits112 OMA.W315FirstRed.b_bits112
      OMA.W315FirstRed.closed112 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
