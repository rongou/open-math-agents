import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` red, the next red cell at `109` and all cells strictly between blue,
has two red cells `217 - 2d`, `217 - d`. Further cells are fixed: `131` red.  We add a red cell `217` and refute the resulting
colouring of `{0, ..., 217}` by a branching certificate.

The checker (lane-parallel unit propagation on `Nat` bitmasks, `step` / `advance` /
`splitLanes` / `reject3`, with its soundness proof and the bridge lemma `closed_to`) is copied
unchanged from the merged proof of the sibling step `Green14.W_3_15.R1.H1.R1.H2.R1.H3.R1.H2`.
The certificate below is new: it was found by a look-ahead search that runs a port of the
checker to decide which states the kernel pipeline already refutes.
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
    (hk : reject3 218 g 4 3 3 6 h c s = true := by as_aux_lemma => decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

/-- Blocks checked with the shorter propagation schedule `3 2 2 5`. -/
lemma k2 (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by as_aux_lemma => decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR109 : Nat := 0x2000000000000000000000800003000000000000000000000000000
def rootB109 : Nat := 0x0

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val → x.val = 108 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val ∈ ([131] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit rootB109 x.val → (108 < x.val ∧ x.val < 109) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

/- The tree is partitioned into blocks of terminal colourings.
The kernel checks each bit-parallel contradiction in a separate auxiliary lemma. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem closed109 : ClosedState 218 (rootR109, rootB109) :=
(br 95
(br 93
(br 92
(br 79
(k2 8 21 0x19daa7d25a399c446a84790ae910a23b0e64b033338f22597c0fd02af99e3a9ec14cf6952244fcbe398f59d9fe19a2c24686468ce4590c62d77a1e4cab9873984625882a54f61ccae474ed19c892f8737aa17830f62867b12c8617d169d83b46793847a34ad19398e53d60255dcf230e676a3c1cd528c873468268710b4ec757a8e673a02465271c423b3d0b22dda42dd23b52777a4c4688746686498aa2ea4e50cce548ed74919478e212ee703)
(br 83
(k2 7 17 0x8b729ce779be43a04e908720516739fed50874596a850e96aa0a693d444ab43c8da3e9063fa443d916a103e8e2328da8121c3d90c43b7c43c0d162e8d2ed0ad4bd166f90e889028cb5465063152622cad46aa2a3cc341c6626d768d5809fe3b5d622e0a52cd348c8b7a84185ea6a862b9447aa1d053d8710ca7f18d428d)
(br 80
(k2 8 18 0xdf468f676bd4288f642c2476c94255da8112b291db1d0ed46c14468ea7d0b1428e2e52447688e58bd4951aa1a1fc363d4a21f8ed2f87f34dca39437408df1ece52788582a2c3d9da3b4e2469823d60a3b5d2cf0f633c36a3489a1505286812986644dcab187f8185369916234e68f0278be8e9fe72a2ce72545737d023a8a22ead472871b28ba398e53e84539582182ed8281abb52a3061a4a4753d5094750d39ce52c476a354124a769ce72c14f605d3a91a39bb47d435de127a2bb5093d5d205d74bb50520482902350f63f0bb1d494769256a93)
(br 84
(k2 7 15 0xed729d275239f5da2063a8b1ca5d1946d1ca850fa47a0c47bd43b516ad11e892447688ad0d1139d674c50e8f8404ba21e227b828cf47a542d5de22293d0d6737d1d345da10e739f5672160a16b437a8f54163e9887a9cc533451e3b515415d68d)
(k2 8 19 0x2900acb5ea769fc010f596a2c6f9f43dc3417c67459ce758e7190f5418f43b6166f9aa3f9ea10b89a86f596a067f9caa0a3c3d9da651be4786a88a9a86a342e8ca3ea3286a143b5aa428ae748454c67d214be17dea10ce99491d1f44e3d47d8b8431e48d09e1a1ab195a4464faed07d3c974355da650c68d1a80b5eb293b4f622a7d3d4a293084bd52a459d23e9d67791a6fa44116f54688788911948578ea4a3a9da0c68b15c4599c5f0ae7d4956228689a4a8b184871f4f62356a10d41a559e35487448731f4468e6ed22c469ec41c2c92b4d1ec13bd27769f45a9db151a64f10a7689ee9183251a71740d013fc8db9cf5232429a6e522210dda2ba1e97a369587d4284e7386e5511e2d4ea8b912428e23b50d394fa23c7d4364a612762f8477aa0680847748e9138861b95b7fa262c5ca44dda5b50e8b14177a4526ad)))))
(br 117
(br 134
(k2 7 16 0x8fcf44184aa3e320aeb3778b3259633f887628c515ee62cca647dff3b13b81c9c93c2c2af515cd072b1ce7b18c31ac4fe1f92e5993e1ce85acd0e125774ee0627c871ec862c4971ec4bab49f2b8258ed2b8f6954781fa3c491941f03c85a1c58c744395a07a3456b9c4a95a5a94e5741d0c425624f96a10f735689f50ace73)
(br 127
(k2 4 9 0x2b5ca8e95252e2a4ae0a59e3285a4e83)
(k2 8 20 0x4ec4c8a61d90b0ec259c47f4a922b3096970b14ca0c4f9cc21dcaa91070328458899258b11caa9284a64484ac2d3e50cf635906332d43f15283113199f45a95c29ca64792e4b16b630a61b0f62d506890fe1f8aeb31068296a6916a76a7d022a419d02888aeb31948d09641bb433907051666b1ed0e2185992a46a3f3b4ace7166ed49c93c152f56ce6166812a49912ea13191d1027691a31d044cb9c4355607450c596ada36a0a1f64a8a88176899194c912ac124425d02a11de25d8a3b216388fe8f20aa908f96a82b12e81c52e42a04752c476902990bea1086a95a818d2e4a8ce5d2828709629a3c81ad43612ab12d4c92848e26450932c5102911023156a95085a5566418fe42a3c4aac6ca12eb53446921443b14c11528f244f5152c91da4b9d45a92eb12b82550e5891e50acce729)))
(br 122
(br 57
(k2 8 19 0x778ba5a4c5757e36c791b43b0610f4b8b91b479274faccab94c1fcafa7cb1b18ae43b166b2c68312dab9279310f1f24eb1d6cafa9643ab67f90649dcc54a0a949aa8ea8252e3e2354249eb6b1b4c4f54558c43c9d524c5634955947c93d2493966699067ed5cb1cf55b4a82cdfa9549e822a4b31ec2bac454a2e962c48d5087ed15273551b4fc8c12a7f22d6211a912552346d5a1171fd1a828d7631d5422b59e0c5459de4690a6395b9392b6314d3e16333a34c560d1e2a573438319fca91d4912b49f314ef2856608f5b57d9f5cd8752c27c6d9327d273b)
(br 67
(k2 8 19 0x132c589b5469c3462a149f50d0320c9325c950b5a0a96a121f371a0b55174c9dab32366a92a46e462556629cd515e52c918a2161a4f92ad13fc1848d98aa2908f96882d8293d4b457348c51f495948868daf917469329293894176ad440541254d13256648a3c6aa5a8b91e3542ed2e9a42eca4b5fe37cffaa88d595275150ba087fbe54142d6a768a89c52d2d411084514c51f504852465247d2706d2186857252832366922d1f39646ad1f22d410cae3da0b2342c4ca46b316b1334e3655cd349dfe4ecffbd84720d1e40d3ea9)
(br 47
(k2 8 17 0x113129769bea095f5a93f431ab2d57ede355fa8183e2bc8ca1b1cb1a7e6ac2cb1abf1b123a1a4aa6a0a32a3a85ddca1a374b121b7a36bb94b8ea470d18e2b9514fcc53f8c720ebe316ce3161a29cad6a96357d03a193f77cec9da36ff1aa8583b1aa93af8938683b24d922475f588b1638c7354a7bb8f60ff030f835d7e364943b214c74f825506499943b2b47b27d9e2d4933445318c49a5c49b4c69d04699ec9f29dff27)
(br 52
(k2 8 17 0xa745b546b1fc81c6c7b48d4e3f8c6599064a4ca4b8162232bc6d262b4972cca76acec59854a0c932354312d09153039da3c11a54a0d5f1d57331676a1926c70b8cb68690890ca4356df2d919298ba4aa0903495232ae6f9578ba372d9d82ecb5414855f2437b11f252d67f1311d9d9265998e9f23e356869194e2b92d8998f7714e41820ebe31a9c4709cfe0329febe4731d2629cce20c7e27e4fdab5f31c1f03d2e12ab324c6b8d8996787b4fc9c4eec68d93bb9aae46da68fab6107278588bcee26ff)
(br 72
(k2 7 20 0x12e7b29c9f23c699fc418a758952832b856106549ac6620ca640d3e354fe45841a06270fc574788303d66195031fca1a3cb32582b9750d49cec7c8ea3b009ead418968d1d49f9da5249b16c70ba0bb179693ba09298d93b8e92da19095053fb286acb647130fe3554e4f8ae15cf62cd1e85a2663ddc11b3b5065a7e8938d9a623e3e4fbfc194c709c4b3f93e50cf629c971fdab27)
(k2 8 17 0x91c6d0d61cb34144691b8e93294a820ae932cd0d22ccf20d6246d3f3b08d2934357cc59d846ada4a4ed4eb7b5440c54a0d1a4b8ea3d8b14993ec713b5993b819a64985708d0612ce22cf168f2bf294749941427b293fad83a933294950b48427bd99e2433f8b8b2c768655cd5426461956b1311f4c55b1c4efa188b918a732a4a3562663ddc11a58c6ebe2358e57d0614d2607bafa4c8e4b8934f82aa7c93093599fc33a3489a46a7132c525c46926ad6a8419959f27045c4e7641893a5ab66989334e4e34e3e49e16ff))))))
(br 127
(br 137
(k2 4 9 0x1169d9cb57276f92832b5dd6f56d2f)
(br 105
(k2 6 17 0x394f9ab8ced18a6b7ad63d8d647c6d2d399f2778f69891e45ca64b8979392724ead264a9475314187cad50e21e174b02fc9cf9a5d8c9ed6c266972f1071f)
(br 73
(k2 8 19 0x52e825a8a4d7c9f2b344a4a9a9ec9d7f31d6f04c96b73242d18d9075711da5d9ca5e4c59e4ea5ae68a8f984a56425ca57e8255f273b13d4ec6ea0a42b7916c9d6cb794b4b98f2f0b597a370b2968ec5c56c84d354929a7d2645aa1e4e63aae4ada2b9a8ab7a828ba17a3292282834f55f4869694831c9d199d83dc9e164352159e5e49d3d485292832fad95b8b83bd6b2161cfd0e71b12e7ec24c3a441bb445aa122c4e22f90617d32505a24b5df2712f170b172b1e5763)
(k2 8 22 0x212d13bd09396564ee361f8f64ed0e458ef0ed3b276712245516a4ca9c8e96a9daa495abe8ae3d060e6a8a5b2b4a4fd57d152571bb98779067293274b564b87e53cac864ec832d4fd106ef396ae256838b91912795a0d150e72113eef0e71710eb63a5273e616256a745c93aa4a13190922d413bc8f4a65f6309e9da5606e21b94938fc4195d3b56c471064c97c4f90d41be40710773b1817ec68ba568377883c98734582654e34a0cf9254a12a4c74b041cad2956d0b52d1b1068710709256994bec63194ee727653))))
(br 132
(br 67
(k2 7 24 0x3e56a3b61a993048b1da5aa5d034644ab947d344c91da8f314df21a6aba50111959b9ca0a4e8ba52919a2fd2368d0b55990376a32629ca16a76acce6808f97e911748737391b919431cd169f0957c9327498a9107e9da95264892d56668899418e69305d8992244d324fa1a918435a821ad6061a5a60e2572644b0d886c8d038f8994189518d12435a2a7)
(br 57
(k2 8 17 0x1633f487bb52a729ce18df23e6361c5d292a4d23256c64088ba35a623d92948ae1f87b3187eca562145add2cc38378b8ae87a4e2798f2b49a841c6c6a17ca466f9ce809d224c8d30495769aa0e2a15acec4a9423d98a9104693cfd314912d64669923a58a1b191e97a2c8304a89594d8cd395a4e2c4a19da36102a14ec3d9426320e9667877a54f9648b13484a9ed222051247acc0d29599ccfb1a3687a462793b46e4e2766723c4faf95b4ac43638c713d269f)
(k2 8 21 0x3f49f2043f6368d166991fb0140c4fbe43899262b541de653e61a0fdfab113262a3a67a9ae90c6408a6699664f95f818ae2e723638b34784b037204c7431ab3f25e31a7e574ac76aa22ec5c3b559a1a7e95ca632258feaf9a6629fa4c5be3b6067286abf5ce516532306eaf83791a571b0b324d2f25c831b83c4c8b1259926293e509cac7057588ce25a3ec61325aba4950a8ac4fe256322658e60bb4389aa8d2868cb7c419aa20e1a4593e94b9c12ab176a7a73d7c40dcea1c6c8db142c4a1214957696a2d6364a58aef058accc156dda8198a8f9d8588c7748c68191a8e8ed4f9bed519463b9435446fd18e7ed841065e7293e919fb0d1fa74c6c46e92cf25f2913e97a36ef938d53f5291da4a8c462974769fadf2f6471db23252a1224e540c6aad6267d)))
(br 137
(k2 8 19 0x174a8b1dfa8c9ca888c782afa31e067d3e47ca0a72c6c2c5da8da047cc04af91b3f5621d9452487dc691d21aee42bbc2a4174b1305da8f41472b1cfa5aa02779f28dd8487bb5252b5415951148476b7d03475193ea467ca0a5aca443ca7265da2e8ed918ed8191248a0a808a77c96ad51da2429296b8d1f3611da996a9618182cbb51e034bb64ed5bb92549e0a24e595851740c2cced6f56c76d0e5223e023e4d549dfa3b48f355013f50a3e5413f63623d29354fd484b5405be87)
(k2 8 23 0x13ec51848b1f4ad264a774a4f1d505174ac95c548ea0493c6493cbdde252c596a064a5ce1d31d4b4ef8886980915040da60294932c50ef62c467615439b148f18a6540d0139e62344ef4753123a56a9cdf8684fb14e72cd015153b2860a1278dbbc8ec34df11b4363a81a02ad08553a046fc14c7468df3452a1923a64ea72c4ad6a89511b508eaa0a76b791e94a1a5992ed12648e92a86a9c53b546fa3a7e94ead16b4aa8246a3a45af268cc5f291)))))))
(br 129
(br 73
(br 77
(br 157
(k2 7 16 0x72a9c72c246118e53ba46f09e992bf2540494bec869d237162f9157554e550c9eaf90aed12244b7c394c1464f9214e937c9943c9eb510f47525b288f2661a435425a9fc6f9f2748b976aaa3aa024951d729518793e23aed435425b46fc77122bec15a9294758a2d5293a63273)
(k2 8 18 0x1be7e97a4b8f1aadf43c474352f1b8c64dc8684a82373b571534b567d0f37ce64a52543c5097286b371d173210e26fcc4b53f83f68274a1a769558ecbd8e0e7c7c755fabd8dea7c9324561a57e22b88f59097a25ef5a684f34d8620d2f768ed87a3217b2f5053144d718e8c924af530cb94747523b0f2cb130b2a721eb51319ba1a8394d4c29e3a58aaa245420b23fc756a474ea1fd9224489434b516a7516a836f84f4bd3e23dcb4313f92a3a4488ea69295a929afa1a8c93f8993e88e0c354f9465115bc7ad4c9f9f91d8a92547736af93d90a6e50dda24b6366c992449f474bd97892c74df3b61f4b))
(br 137
(k2 8 22 0x3b55a8b1b4792c4c12149d31c7f0e543f225395ab90ba76a5c72c048e9da58b7c8e962fd05d58991569faf915a5894ef505d5898a53a64769aa6292a4c8a75e90e07d328389f5aa8b2c469106911bc855684890ead4e80e2ad4590a7d2c4794247f37c3629d86274b129c831fca0975ea0bab147845906ad23ae533d722c4c943c8f650ed2ea3a809fa6f88097543739ca175ea24466a1122122d5569be7692a5e891538a73c8ad428a1848d5349864386322d7221532284814b98e89056a34be37abe418c5728878c8f98787693cf51bce511e4e16285264feb5)
(br 161
(k2 8 19 0x1161c53b3fae44f1ac1ba0c5ce2c1fd724113b5c9540ddcaaa94e6493f0907f5caaab1992c929cb52e555264e52846e29cb9c59ea4ec4f56897a9cb9bb91213d3e7d23a14e372331d9d88e8de5229f167a8df9b87f15d72bb8a71fc8691094c552145dea116f5b7872a2e36397161ca8b3d4b515e3a45ca737c99172ad488f53f84f0ad4590a38ae53b21af51ea9708b5ca7c7ab7c46ad45a9fcfa5f0f518ea72547168c27cdcfa1fcbe4b85f13cf93ed373d47f48827d047f3d5373ed73271be93a124594e5c8fe87)
(br 125
(k2 6 13 0x3252793aa69f1927515593a5ead24f7113fb8ae4929eae51870f27f1707392a5e90a1f4b2821787f97a96aac24a5e0c629099390972886c9d72212e52e4ad929274f849e135146a1e49e32466633b)
(br 65
(k2 7 18 0x10921ca9bd51143d1d094bd6a6749fa54cb91a4a99fdda5cd0525534913f488b9498cfc94cf437a7f1db583e923537c90f271375697c222ed2931d23af518ef92a2b1cde4f772c62fc5c5ca627aa2e909319bd2c988749eaafaaa72a12235224f93931b687a8aeb11d35f1d2b9394fe3b4e2212f54b83125c37434e931e3249cc71fdf33b)
(br 53
(k2 8 18 0x15a388e54748753a026f9ce9149427ce25383764ada3950e3952229c871d8e512f38876b11caa11cb3b3991739e03094dc14f27285225a93e168fa5f25e9ba3a6fb1517b1ade4eed62028daf89b9cdfa5052f6995f8d8279cd6fa985f13c8b9f8d3438d326471395254dc4349e399aa4b8714eab64ef50e245d2f808ea3c9622c5921c4b1488915e9321656a2454e4f89f5fc9e4dd3f13d17c583749d3740458c744f27f06c3)
(k2 8 16 0x5ad0d9392774ab4b18731be5e9d55c97d2cc5296b5a9c97c5c1a6ad29d277a987370a7728c5848f24e9272a8b9314e22d4fe476333b1ea5c9d28790d8e8594890d61ac40ad1a29d5cd8ce61cd869b9ea43a3c43d273d5679da97830e55c8e52446fc7437bd55a4dd2e2b6022b58a224811e4df21d4e1cd1e2d72729d3124f572368714f531732f1eb370bf4bcd8e53d59b5c51d2b49129c39ae562424910e6b9162c321cb518656a773726e5cc9c49d5a5c97c214de2fa9c261ca7a9376f9cc39bb4990ed56c9c4a972b51224e96ac315a5f037c9d22619a65ca9eff8b)))))))
(br 53
(br 117
(k2 8 20 0x4543167698a22a1a42af91d94951c1af6e749c94953254fd114e96fa893fc5aae29d295e56f9398b4f72694c9d154fd494853d2932f2528fa196f49c871fce624f5357e1abd8a924f0d2a69d0767f4245387c5391a5713241a3c49c8d438fe3a93e732a66f9d8628e6beced61c1d543164a54a52a1ac68a92990943ababf731774beaabdc7c88873939024ed4554ca9a1aa72da631d49de0e3a6491d94c6494a4e5bd295959f61d8b5cd519f93f3f953b396f54d27ab8a6d0eee5bebe2751dc18a1a4f5754c7f59d5f9d8b6dbe5e5152f3b5298fd04545da909532532539c76a532f0e5a1d062a8c92f80a4e49d2920e1b37)
(br 122
(br 83
(k2 8 19 0x315511224c9555699e475622c5cb2713267a4e5697c20e76c90a2b3d2f93952318ae0ccbe3484e8d06f0de912b43f5ac48b3c551a53b938be97a6e0f04341922649163fa1c978ce19e6e9fa3a919cac1a769b03cb1ca9289221f47e13d32418864587d4e8816784343a7c9b93e6990ac30672665e4f8da219224f99c6937cd322c7e49c672a8676780f3183e4b8428914c93e5682b699532733cde2348baa4ae11a67394c92649790c6f1329f4d89db1c7f2644e11a812649b10c4098c46b1c939bc9f13f1b0816998e571224ca02d12f84c99c9f4758763)
(br 86
(k2 7 21 0x33bed253b53e64b1cb107330a3c479bc5053e4789c3e9b4d3284992d42649f4191e39a741cd1e8511e58a4e2f8e667a4431d1a4711547706199459198d4f937b9937a189d9f96b9792f93a5c2769f3988e488be31ade5bc4e8b06f49d772351f165412888d2a5222a491208a9809421ccd5389fa25d92235ca87)
(k2 8 18 0x15514d38a7c7f34c8ea6c8eb94f913e7c9da9923a4eca491a6c8b0a29f1fec626d27245f22e291a7c861c4991413fa750627d9e2349f4b88322c8f27c4e9c491a6dca495513f54349c971c4cb8eac42d50691aaa4bb4494b147e9094b8fe42b250102344e63a6c733891648892a6c47428fe4c93727d1e17ce54388722c7311a9f23afd2c6851f2df10a3f9169905d8ba368e8e667a3e022528ee0c7f4ba8465d224a5929293e65d25729294f5234963a2527cd56421a31d4dcfb45e2a0e31d48d3776887808b4d35555253d5451547458e6e7dc5d2726e91a2f5f2c73fc18735252f3ed3726f23106cbb7955247015b4e53249b34d253ee3ea9)))
(br 97
(k2 7 17 0x45be4a9274fb39c8e916fd1cc4eac44a4d5275017ea1a8709bb1a4f83136ed23abd09d4dc7c339d27c86780992a71367cad492a6e8089647562339325ea3c3b4d57498a538994e9233e56a3b65e48c4ebb63e9f)
(br 67
(k2 6 17 0x24e91214cb1c4b1a9e1248a6ee53b49b17469728a17c93239593311da504a73e50d72a2a49dfa6a964671427509784a0c55d1633a3e539229f1ca84c0426d4e93af40ce9d23d1598aa4398cead)
(k2 8 18 0x524e732c8313b7294256a9d011ce4b1caf9276df34458d237285f6f9cebbbf421b114a54e4b8f944682434fd4c8a78e8f968c9c45dca589d27d9be7327d2e539a6236764fa9cce3f93b4588d41825a7d1d6391b25c1e15ca1648c920ede19250932418dc9fbb833a9c970dd6d32f161caa719d1b31cfb3b47f20e4e18a64a9c9f1ca9d12c275ca5d1a48118a991cab11d2d52f52227c509ca511624fa746295c72c5c69045194d51c5629713ec913a8108d4f91640906b5123291623f0cecf39c24133256291a7da1a4e8a71c57a2849f768bd27d6a14247b950d1f4913a562265922c4c96f90d354a73a44cbb41c5253194e8fb9473c0480af46a9cab187a2594eb584891d34fd50c90dc476ca4bbb7ca1b9ca48c592a468c9be73a023954e3fcec929ce2f94e80af63a9b)))))
(br 83
(br 49
(k2 8 19 0x235ea7d252639431d23a6d1eab91070d0b7329ea61a3a812354d33c73a64c31a487aaa744188ebb53a9bc94419625cc547387d26d1d49d092e5067d9d2bd2544a4e27eb142751f7a9028a8f962a222763a2758e5c8e95ec040e2c7204997a93a8489d7387a9f4fe3f50d10d0e25d8631df2c90468b1769beb79f6b94588d63844d8e7d3786f3d48b4e845ae4f53e50e21cd231d2ead10e1a6874e88b21d2540843a76122dc762b84ddea812f88ba2737424aa3d61a227458e84ecc4cb4651f28b1d16f0d4d8b11172f39d4145c86c745d17a8921d72e5)
(br 65
(br 43
(k2 7 20 0xf5275ca2a8d27a8b25c83f3e9c4231ea851da5e8dce70b13893e468a95eb2633aa2eb0e27583a2481e11ac6429745497a46a4adf1a610dbe4ea1c4452924a46c9901a697a8bba411ab9428aa7598e3c8b14884699d3a234712449d2e8890dce93ad52262e51650d3b4f50f8a92c52f3b0873e89d9499e5abe4b7)
(k2 8 22 0x235371c4fd34c67c9c9e5b8366508993cfa2ab1c0cb0d4c98e370e29f0bd27a6c234fe3b0854c9223f03f27c9b27a745899e4e99c27ccf39ced4a5172f49e33868a2675a34661b8671d88d5b84f9747eb90df154673a4b11f9ce44e2e678939f53e19c4607e7d0d8339f4bd4c83f19c760fd365ba0416ebd19c272648663a2e6793e4047e409a42127f078ce1f29d09d27a1a8ea5240a443d63a7cb4c275ea7f0fe869a5099384a5ea7ca4a76c9d093f58e27472a4433922810fa69424f52536f1eac789867434488409f50d274d331deb27b184e9c4512dc9934d0d205362f49953486ca481475d66f21a87))
(k2 8 21 0x488761332c99378134293cdf31c1d9fc1fa5c2f8fe8715c21dca488764cb4cf539479324b5224e9264d33790a308da6f86e6392e230bd4688d61962098c90fc512f4494ecde235a64c99c132674ec3394449434462f90e759865ca7c19d928e85f2144f3257a265222f52e264fe4a4995881f8ae671fcb12de9a2750e15c8d7283eb1c792e53e430e5108e52f85e04f469f4b95682317c361025c88e022045f4889b44c5f5351733cb12182dd221790c811645f3f81d681278bc5d08c370fd631988c8ca8133c230b919a340ccfa75af44bd9f773382e4ce869372f85f6788d1b0ceeb274434f88090ce52b49f06c370fd0e8b)))
(br 143
(br 77
(k2 8 20 0x282a1be51d2bf295157725254653413b475514bd8ea02749f623b257c8f99091d0dc4a5a6573e44337c8761d4c4a6a77b18754cc780aeeb3ade48a863386764909bd8a6d2e3b2f0f91757ac9545a9cfcbda9ab8a3a94a7e29623b4bc0db4b75151534d7b28b2948494a3b51466a6516ee54d29abcc424a64ae3414748ed5d552b33fa5a53830a99e662b0ab29e89a61aaa4c5ea4c6ce5061255cfb314d330f2e504c5318c3af8c994872d461e978a2c2525435593e472ae292c7420cfe37b36f53b69723)
(br 65
(k2 7 14 0x475172f4872d5cab94a4df98a7a9fa52cfa3a5b9a621e86f506fa1cb77a96af9087918e67c887cf933090f592a52989778e8df9fbb4769533b5094f5432e4e549682324e58eaf6505d3271529491a93849e52a8ac36b2368223b4b49f368c91dbb93dafaf6eb)
(k2 8 23 0x1d62e53a6998e3f89d2a4cf0fc58becc32847aab4b72970f398b9059733165499e48a12589cc991523750c468f5dc4349ccb0630e6ed565270e687ca5723947c86db89cd55152c90c67f153010a9144e63b046270e6cf7a863284b5254998481aab931b95293e5961cd51202f56f873758406a67d9ccc957ceb4fd860e55c9865a8ecb71c4992b4a1218c93d686870a108ccb254e633162395ca7da7571555014747d32ce64088badd122c57a2dd5a4c98e699860b939a02699d6619969d254ad4682b50e5b9cd2210124476b710ead32cde1cc39a1c3fb2ceb244c3304c734d424b03ee2c5157191becaba3c7dc9c91a3b4b0fb33cbce605886a19969f)))
(br 103
(k2 8 18 0xf525e7ab945bc24b111e3eab447a271d1da3fae425e9f4ed277a84fa343b3ed1d5c893bd4e5588912e55223c23d3ad19523b5b88e91e5ca1e649222ba7438a1c49174853f90f21d967308d5cbb4b521d3a5e96e275ca848b94f909588ed4ca0221dfa395224f53b1498693dbca8a98c9d4b544b72aa27d0c94b248eb4dea83033b96120fae55b8737690e809fa1435bd2caaced690e67ec8c872549f284d37a811bd473245f621c911b85b86e9d90f4b34d0f404fb5c8a13b4a93f4fb3e495264be8b)
(br 63
(br 183
(k2 8 25 0x2542e4c6809cccb3acb91c47d5b8379cc2621e867d929898169d17c224871da442a4b93ecc64a86e898268f01cddab71f4b10e68f04c6f3ed3a058be4b09d21dca87ad4868f93b45f658e205873479f689a841cd1e3316a5090ed311354942278de7a92218dd6354be44d7a5a840a849644da63ad6e1d6509728991a3298c4f1bd3a44d0e8b11e18cd212d222f9963e90e64a641ca2aa757a4892a1f45ca1e9d22c8d06728a44488dc69123289cc3a4baeb1314ea3c12d229958893c8cb955c4f6475f24e7324f0f2f6eb2474b44d434fd5215c9917c732d4b14256e830258d4ea2f858ca5a647409a0555404a23481d84d014c84b6491d34c09a4501285132a4c937872ad4b95e854aa26f5dc50e535f262750a25e95c91c3caac4ccdcfd060965ab4d2950d0e0ed1d50a388715890f6595ce69b)
(br 193
(k2 7 18 0xec8f2e4a925cd39290e3a83b9d8c644ed68bb948ee8c4951d9fa969181da1c0b1d4c61b09b0ec264696ed190e2b0ae6f8dea0a440a595d629b8e91326d417293f27e7521ec64323b730a0a7e434ecdf4db46b9b241728752d1759cc6bf826fb0b6aa37f5ae7625a96396be3964e26d92b19cc7aabe8ea26a58c6cb03562663abac64967e69996bba970f)
(br 203
(br 77
(k2 7 17 0x5fc75879679d93bbf8b59f9f6571ce589237284b64d7c5096286a644caa65eb4ca0a965064777087af49121a0264cbca1a46a59166f9922b09490c995883c21867264c723c9623c1e12d7a130ea9d9cc23c7137ccb258563993254a04919233e6a664a2a9087689a869d85609a5287)
(k2 8 22 0xe597a3d625a90e4b0594391ea1076a9022a747aad48f244a91d9423a90eb71525092a331f63ee5e5715221d423a9621d49d2c44b2a4e521d010e71703ea763a8913a995b8eb2c64eae5013d51e6f8873ad922c4b932472a1df6226eb8798c12c660cd1d066b73955f0671b898a14786d1f24309c993ac6e12c8f158be2750e0cc87699012a4cb152672c4952644b1d70f1d68f31a2c4ea5225a748f5dd5f03c271a43722c5ea45170ae8ba556209548ac46611758a74c60b97aa74bd244b54687d6487aa44c72f53213b7aa64b51ccb95b86397d313d4cb2d4198ae4e9cca8c9d133ad5283))
(k2 8 18 0xa95b96ab592f6592f50af64beee6fb3e196b9cbd274eefe0edbf9950932cb92d45a9c56e3b0bd3a284a937d5567d7f3252f7d897add1e7327ea9c4c9f8df3f92a7a9d95394b3e2634b4eece0df6310efe0ae138df6354cc51317eaf4a9cee5e4bc325ea5ec950daf9254bc8790ef60877757d7b4a5539091d1d42d06d4b399538990f474f552d5369a6c4496a218964a92e5888b4794244da67d8cd0984d464688ad65563a48e4a3d6a657e42a0a6287aee57e9652d1db3857ce66f59cb1d04a0d4cafadca98dcaf9625c96f6b0c9afe9ca0a4777155af9cb9f2ef0f938b5d559f89894bac94cec15d6254cc498ad4a9c4c98c9c5ad541c6626aa2488ba67e83))))
(br 43
(br 193
(k2 8 25 0x8b90e6fc4d090ac4f13ab931ceb11321d524b99c2a5a23b087509cc399529b90c3e9d639ac44bad44dce689adc9ba7c1da6e7ab4c9b913b9897648978e8e64fa36c30c3c582c2df17a33ec4a4e6cb12947adeab98a5e8de338e6b1a46a5a765c96a6990e4f9964b29623b574ec4c4df3f3e46144498cde823aca0c762a4770e0de58e3aaa993419484363ae54049b89e9d9a6f52e433b9ceb9289da8357898d510557544396a2629ea7c8737397f5bcec9ddec92d2c91aae94dbc9dc4e120cf3b18d6f7d84fc753744494be5869b)
(k2 8 20 0x21c9d0c644cc644a1c44a3c5d5499c89b1c3197c4193c13d1e41bac89906d31526f0b1246a09daa5aa506c59f68da5e7313a54b2c468735892c224e665a844767e9b90e39a46c314d274874198637942b50e6699424eadc9899d0f5758cb8d4d0969ca090e3aa7b4b91911a1a7e4c61e5c626337318a86a8eb7190a5e24709355414450130c72bb498c3c97bacaa9d7213e519a685556b4d3b5134252f30d3f8e844d05093ad0d09eb531ced30cd35e83799cfb3051d3b4b506791b0cd31930944d0f14127467b19f6699dabd90f5acbc2d63a75cfe529b))
(k2 0 0 0x0))))))))
(br 111
(br 86
(br 73
(k2 8 19 0x127378dc1bcec2b8c42ba5c6a97d2221d8c4ea53130e943522739f31b0d50faed3f47ea750f8985f44e3686a2c13c939ac832363325d22458879311b4363a7c9fa4388631d2c4ed293e4c148ab67d9cc9d44d3f94a5a7d8c6a5929a18ef22e9a22e761862e1dea2a87298d8b13b54d4ecaa25ad515cfb5058a16521468911292192e399224e9a4ed11a718e810bbd435654d52d415448d4fc630c7311c493c943987345c85f2f50c13ed2139a1e474f942d452a2fd22d1743e1a4a45f9f885305633f455194734ec43cfc7ea42312b84f17c733e494a7ef50df271eb1324a371f27aa1c77a2e7ca970d8d8c146d1ee1)
(br 65
(k2 8 17 0x5c92a479d63ad2e1de7ec352222ce23ae4225ceb2a4713aaf4f91ccf507ea1e5519ca29bc769fa75d2d275e98290aa2e135470870a4470cc61a1be261bd1e1bd4b7a8913d53a49d4b8f83f758916a89163a64708b9242f55d53f4b552385822e5162e4e1259234ace62d4a939d412f54d57c0f18dd63ac42c3439d14a2c9cf535515488639f4d52e48f1be268d24e3694b70927338ed3854549c1f54c8619c9d1b5ea2a71f48ef649d2310ce654c21cfd7750c8f8990d4a53144d2e1438fc2dd687)
(br 89
(k2 5 13 0x1224b93a4a8e223d7a219aa57096759ad1f122991cc6f)
(br 57
(k2 7 15 0x21c9da76e125ceb588362193b43d6c5895c93aa79705994a6f6f07091b5b458ae8e9723e48d4892a1c2b163491474c743d2e234976ac8ca99531ad620da3c2e287d053b4f54543962c1c7c5050e35a7698a4ec9)
(k2 8 23 0x38487274911722719c8709f5b14f6f8988e44cde48cbe08d3390e2fa9d4b119235bf262272321d1746d7352e161eb5bb193b7d83335a2c43e0c538b8a1e262366d1d0bcb797d6304c91d6c2161f4387e4311c57d1a1193c6b458af4310e3b1132345f458966490ec1ae6cb046358669708608d349c2571c2434b870a525710c9d49d0e1acfa2476f5c83f52f7b50c7d65c1b22e265bc5e242f521c45b854b1ea972433f226a1ae42c487899eab192f151c289c9d4e5bc6b75835a1cde48ce129ceb5ce3e631134ec6764d1f11fa19da9dbac8fe5c8b5cc8ed8c898bcc62593f8587635a3c90833a162354e738cc859fa6f2b64389848eb68590d0f53)))))
(br 100
(k2 8 24 0x1631d505fa4ea02405ce3f5363f5f627efd709014aaa43eb54929267ec247ec550d1c30504ea4e23a365ec151d20ae154a1296a2aeb2c24150147552f90ff273be1a9290daaa768b93f85a823bcd59490a4351a708ef4b58a1aaf94952d9e8d590877c363230d2d4edd642e0250c5653a4892ec34ec39bed138290d7382c8da931ed231cc84a1c36a1436a5c94a6cc70da48c4c89aa442a12e17ea8449dfa9d849e527d21d414444f61af910f3b848fd465294851d4249189891bf5ce8a8fd44e0a8081233e92a6332ec648927091edf61fae73bcfb3e489c1489a543f6869d4d87ec8cfb54d29405c2a7)
(br 128
(k2 8 19 0x39c9d46a0a4e906439134c9a2314c6b18c52452635572a713a7313a759366aa544748ea4c53384635389b398a7419f28bbd4498933ae0a428939e9054e89b905235271b504eb4252147c49c5dea0baf56a8969eb0542ce189a8420a96a351942ce13e54254d36284f24dd323152254d2e9587ca85aac312b42c8baa713509a2b2ab2a69ce8ebf4235d68d88d7e9054ea5a5153189882d4c82c4d4d7a88290689a347b204cb49446bd63a1165d0ba630ba995ed116287aa0b1311a8321d0aa902eaa4851ccd56298215d4230c6f1cd3a1fa77a75061c2672249b11d3210699219114754b3544345c6b4b8f5594912249b385263acabcb48e89d49a5a889aa59e3f3b25a7b1aa4ecc44ecf462cacfeb3)
(br 135
(k2 8 24 0x48eb68746d53bface659fc21d2991a7aa5a764f6a7574ac14d0f312b62f296ade5c98a976f2de272ef8f01c43843a775b067ab46cfe2871e9587f1784e98957b7843c8e961b10fa72969eaa62e46abe55b3b51b52cfb3ae824d977598879dc7d370b30be272d454c4e7f2968f21eee54e360f67621f1e0398e4b8138868d8468723c7b13c9d97c43e3d429309b3998e3d8ce19c935989347c8652d8f318a58e6932f98f2391617889a4d2e47ede52d1b1871f2ae8fc8c39ced0e3f1374ad134b8e1498b1a984dd31b1a4e961c25a93a9323e768f8708fa489deb13acfe2834b54d23256731f2751273b2a69bc4d4212a3bd263bd22b1274535e92927b534c484cecbd438509cc7b5c82363a3fa32b54189d10a5a92a2aa4a8321c31c7c43906531067f12341b2cb18ce7b2c69dcb47cc6d5257)
(br 142
(br 83
(k2 8 19 0x570832b94b15cc6a98ce15e2619a04b1162272bdddc28284e1c3775aec644ea64242bb85139183d95d0520f061113f5c259168709d65709c75d2ca218c2ba0c6722d23a682b98e768d0575a98a45a36849067aa4c4eec620dd6748be459fabd1c2939ead3b1e11a264d8fd172709da57136e91fb513e4b258cce58c9326d3b44c5620c8d25c9d14c9b758938d8f40af233585741857315264582782a44418bd2b9624b9364584e15cf644ca6b1f4315d834ad3b4687095ec62c77722cc616384a4e8d2eebd16fa1a2cb18ae8146e464b14315d62b1906919631d7255ea3e47d13d382bac4fd9b822e534352d3b47c90cdc3aeaeb1c551b408e117c62a44412778f44526938fc2f48d419162753626d6a3da463b57248d0548926e7)
(br 84
(k2 7 14 0x3d4810d69b22435b0c408fe9709b599bc4d9023fc2c1ad865998a42912859ec2b8d63daf435a341fc5ec2cea42d1a1657242d86408c3358a99bce71acce236812e5228b1d71f2269689175a3c769ea22cb93d62658d964893658d8630d12274b54ddd63f4f53adc21bc6b1fc894fc37a74b199c358fe4e83)
(br 78
(k2 7 21 0x5eba4ef26cc339ced3e4b30fe5a91a2f5a2868b38dbac4697b093552d5b50919c831ad4359a363991a122b377874bad1b628eb858835e8a5acd2e45a0461bf43e56a409da4690d3a9657e830d6648c6ea688a122d67a5ea4c26d5146cef7a93b889d2545da3be12858b5a686d3d4f9345fa344e92e57a1fb513bced3a62eb10de24c6f0def569ceb1cd1f5991a1bd6a08aeb5e8b11f837ad5863b57327)
(k2 8 26 0x70a9a94964817a8da429fa194ce244e624c736a84891a749aa93214673f8d5215661fc972451e3a4595eac448b144ed7a891c25e9aa8b98a4b03f4f52b8fe8cac531434ed1f4c517a8917a3f17a9107158b5458b452e750ea2ba0c24d62869aac112e12e932cc737a8f625dda1de973a8c34184389a0a1f4974c48149483434b37c9ce4489bcb5d6b502cc5c97498de1391e8b2e47a9826a8fe3e98a305265c45cbd5213bd0d242e7242f93ad6a0ed458dabb8feb91f460b145cb9c8fa3483408e72e5221ea9b9f47a8e6d51daf90de2ca346a89c6ac848a91a6d0f947bf4164fa6aad5629b))))
(br 149
(br 65
(k2 7 17 0x84d8d133fa74c31cc5abac952449707f49d3a4b9c27ed6c70972928e17e92256d86a592975aa4848fe898d6939c2758e6274863d932b307f5c96a9b1c2a1936545863e64f1f1232d527384b916b15b1c2c4c84dd7c57848b57095189a4e545d62750d2d4899297aa7)
(k2 8 20 0x9d3fa3eb198cc31cc39d6cb526447aa4479ac58d86399d69712e8f9ec61c2c44d53ad87b3596361953378b33f84385a6c48c33af91331a86a71fa3fa865497a1fa38622950f7094dc3fc4d662e5134688f2747356ca9618adb0c7f358c356d133ac424e67f2b63f2126b4b897859628f966733541b08c331624318c599ac31d0c3fc4c4dd5f21a8273b0c88a268fa34506c70b4d828626199f2938be319ec31abe19a6c849acc5a4743539641cf06989723187fa19111fc8691a2623d862cc5e60c9b3d87f4b8c34a5374ec7f54d2313f21c4eb62e4e144ceb2b8ed28b0d2ab150e6fb4b5238f83797270aa6a18f63f92f63859d4162732cdfa88835ace2a45536454598e6fd3f86b1fd23868c5434f93ed233563e1fb6323e1648d4e91))
(br 72
(br 177
(k2 7 16 0xf54c54d42c84cec8dd049bc649daf485bacfd27685a2f3f0938d9c33d7ea2aa0a321731585a7a42e8a3ae6e7d89bc56a62b6fd8b8e62f67650c9332cb32f637290e61f27ea1b3732cef2bea74997a5c8a7418835486759c9c86ba4f93d67a1fedea58f5a29aa28b0d8490949d0d355053a69a1fd7a434f52b905ada163d441c9cd53151b538a714e99142c32f47b2c422d42730b13facdfb23)
(k2 8 20 0x4f636a71534d27491c348dd2c53c1498a1a8c8e6a9a96fd23654cdc84bac29c8998cfc14d4e8dc7c7a94e499aa7e9824aa1a4ec9c44e124e9fa9b4150d4f652aca9a468eb70875a3682235d2989058ca12435f23acf5234e14258a415275046acc53f20b194ddfaa113a9e9f2a2a827e83ec8cf9988fd4a8f5708fd74a228cac4709624aa1a60a52689fb1524e779d6739fa4eaf49da4694a0a7c8a2414f543527408953d47558839c8cbd7e84b9ac7b305320fe2bc6d26b3))
(k2 8 18 0x4ab8495709d62a8eb45af445a350921260b54b1b0c61a6296a4e7790d758554c57a74a743ad3a61bd45f182730fa84b44939fa469aa29a1c4491a9b1de76927858ed9490d918c396a96262e9908a0a1ce14a5517a843204d52762621a85a271121b291cd377592d102f5234e17cad4938f549d6330e46a5a7e3d6f63d53d908ed92923828c3485964b5360a2a753f88ded374a5d61d68730c5f4849b44846bd5314949522dc2217313848f4f52d465faa9))))))))
(br 147
(br 75
(br 73
(br 57
(k2 6 14 0x65a853a37224e15895a4ea3a7abb456914408da569f40fe129f1d2d10b138b0caa86ea9b22bfa929ba52c69de68ad43fd2f10ab261a7665bec3042cad55a18a5a3c93a8489d1b8c1689f6699863b)
(k2 8 20 0xa9a264390c831ac6313c3db263f08643b841eea643bfc8997c1ca7f92353425132cc867aa775f08e1d89ec31098e941568ad7d92f729539585f538914aebe43b4c2865f219663da7c38cdcef4bccbb588e11ce1244fe3bd0e2470e5383590e911fc471d848a127c9ac431b81b94e848373e9ac4321da305dfe54d861fe438b11793e6b05c7f4181f5da1e5d2729227a9ec7e3fc37384f531872bfcb53bc95b44ed3d4a0c2c7a92b7f93e3b122872fd8c3e94e194698720e5224f418e2164160d8563167b274860fc7d54ccb168391ec764bcfe1667f13cd21c27f9224f1b84f3192f32cc7524ff0ec8e1223ebfce157d432b78b1c2a49f28ea7e1f922c5e0c34dfe72abe40bd47f9026993e5a8ecbe106ad2f4ff08eb5274a12927f32d0f4b))
(br 31
(k2 8 16 0x186286b152d0941aa66a867198834e98e509a2b1162fb224749f7611f6ad09f48b1c4a9aa4ec247695a3b11254889388e91d9c250ad4186a93a9027d3987a8c6d12b3091aae51a2bd1fee10e66a93a7f816c3142849ea438fa3d839cac9f61bb4875b0ce30cc61066938489106811f49218cc37f8671a46615124d643b30c1dbfcf610d4ca0e762b2709ed42384f52f8e517c4920cc35ea9c698f51eb41384fd1d3ab5ecb79eaed1ea5ac8c3a532d33ad0654d5b898adab5f612c385076321d870b)
(br 101
(k2 6 16 0x53d7cb72dced57d0763107931234188caf8cc7696ec30d687044c8d06e52963b676730d13b4e63b58691a97530e539bec1fea635bbc768d69da16d1856bb6a6118ed199867dcbc3d88713)
(br 133
(k2 0 0 0x0)
(br 91
(k2 6 14 0x48d5b18d83256ed3fced375bd3bc19669187341b163aea660efe54ede5be6e1da37ad8c1ceed66b10d13)
(br 157
(k2 7 19 0x296b19fc2b08c331672f25e10e7110ed50d52f3f8389fc4ba98c11c70610eafaa65ad6cb360cba338873ed5a7329c3f825a9e1aad87f2c90ea1966cbb0631a0c50cc6ff0d1399f69f0a4bacef4bd5f5984613e38c250e178976354d9357c7f418ff21c31e0e8613f83bd8cbacc831987f90e63ad877d8e4606958a0d2f5383498c56394591595096a9f16a691aa75109b0a344fb1c76ab427ce256ac4e66b)
(k2 8 22 0x2c6a741a5675a26699863314f2354cd32b4b5418ce0cf2b61937898e64b2cc898c31d9d6359ec394fe358f78310944d4e3598cff2d6a1e5cbd89e318e60d85eb59d62f7133f931a99fea1dbc1d50669d6c218d660e82d1ad6b784356da2848e9618731ad6a1f234a126b68d6b30cd5598630ac3b1ac7b54c59a44c192273212c93fa1c20e9a54ed60d96661ab29f043a0d3761cd33ed5f60d2b06343c8c4386e9181e3dabe431df2f5ecd619c0ccce8334c910ce7cb0c3b0673d90c1f1ac370d6348ce6193c3586c179060f0f6a12be5f25e64a3a6a9ca63143318f661bfd4e2a76b50cfb0ad3e04f99cd1a9836b5a5648cffc19f66b1ece623)))))))
(br 63
(br 73
(br 80
(k2 8 17 0x13c298f499384863d923531927090e878be1c5222863b6a71d4ad734b05f19dbc43553b198409e473e8be3099e5c8cb4886485ccf2987a14ce54395f1bcf71b14dea0984e058911986e03832304609d24f32c409c5055c853438b9264cb06481708532e4c25bd0d31e4ca087cd052557ccb3a437b8437ad4cf8d8e9689da2b0f93d5093e922748e95c932c72a6ada96af8ed9592fb5b2654eee08f2b257533792bc18cb439f673)
(k2 8 25 0xa0a127d0fa6f3ecb521a5a8b5898e2189960dd22238b57a8249f4851c4913489111caa254e6638e92969581e378e274ad21be823a65e236beed1db0524495a3aef3eca0b949799f0f5c87d3ecd10b33ec24312447ab2c60ad44e9d1da709d23eaf450eee0473786e13e0e961bf4e59a262774b2f529a98a59bd2231d530de437092b50d1315ade379c2431ec2b3b41bdc233296f9043708dfa72a7294ec378dc37aa6bd1c36f0862d2eeb5b4ea1a76630de0f17ec6125959bce613b8ed2c9dd8cbd43cb1b943e97a4890cb1aa6a2ca4426b694b16c99f6739784ee5a70aaaed44c9109194a5e89bd495ba495d2c84b24fbaf8534a4b3384e52f51357e36b10955a9924897a5c8d287018d3a833e9ea245aa6892a2f8835a883388915ea363a99299))
(br 101
(k2 7 18 0x3d64613896348f554ce69d254274f55bb945b9a2910919dab141b843d491588d2709525aa6458ce6a1064bd509244b7919caa72a6918e67ec14649ca2ddc248dda8705329dca3daa713132438874eaeeef13a29e46fb)
(br 137
(k2 6 21 0x1f241a0dcb775257b164671d49143c87a1c41dac37d4c3e94c8654e5629ca11590f415234b4f610e435ed665eca720cb360c911ed2baf8918dd5ceb)
(br 157
(k2 8 20 0xc65b972ad92a25c8c349426092a2148a7c96a389aa54d630ed3595229d24b3ac77f1428ec9472d6ca9cac76a4aeb5b9cc31a643acc7430631da36a9a9c72886d4e963052a123532e4bd4e86fc199e0a66f2a4261927ad2d094a5834c84ca9c638914e8c12c87d399bcb92127a92c5f2d532608a72d46e57cba13c340fa993797263162e9172b7096cfb19d6a1a0c06f4352ab12a453a34c91533a4f558e9cb189c58c4986a6486b3ceb4194297a863313a1ea9d424f93264a49552708b7488fb3acf51ea7296a84a1e3e9f67c9229da4949438f5244eb4183eb54911f272a5f090f986b847d9c4eb4a84a99e43c95092d44aa0d0f2a484a45deb3)
(br 143
(k2 7 17 0x9907bac54972275da73106f92656e296f5538b77094b13873198649327697a2dd7283218833e4b7414d628283a1d4c5be0ca0a8664b06870873d4ed246a64cb06538c67b09113b0921df28289d7a89d75891418fb28292bd47da447caef093ad2ab3)
(k2 8 23 0x5550d4a86fa99f4734eac4918735a945a0a3474aa6bd24664ebe282919c331b1931c1923bda9c4b58e3993aa95aca2d6c70953afcac91d2d061053d6a68307ca464624763083b1c76a615883bd91d8d9bc53246631ccd6384f62c458a759e42437b06a9a7467c8ce157c425232d4de6787cb864a9506f7093a67a24929a43da45660918e9ac630f54693a2453272923748399bd5f84a0ccf078538de5099ee95c8274b32459ed13b4a750509a187cc8c919cc7b192e1246e919c50acc7516f4a6470f05339bb4349f20da0aadb94a084a99d663e6c639476394d6a2a8687d4d0f57))))))
(br 57
(br 73
(br 86
(k2 7 17 0x43dac2c9d2371a7291c28506e28b2b63444e2c17c6e6ba0aa62a9f408f815a9845c8a98dcd31d96b8d96b9592baa8ef0dcb24490eb18be32963238ec5463b2b3171ba08ef1f27fcacfa5acf9ad9bc39545455822a9ea0dcf54e8375a821ae4f52a7553e48e3050eed0609fb370c51b5141bad5c21f53a21a4353aed395723d5a7250b9379fefb)
(k2 8 23 0x5913c1650f238e9378ed728e57dae4329caff1ca5abd427a449f18238b1c27d6ac318e384f5658653783f2146e1ea7d9284743cc9394c708e374a8cb3a4fb0fa915c8593947b304e20fd3e10a6586e4f1c44735ac4879ca1ca4f6992b0b9a2b19924f8374897c7297248a1c2184317c3e45f3b657633789ec162c769c421a1ce11b876cac7e017dfec13f46a8fe56373bc4618c3e93c411c48727dd23d88717d962c75b17f4bd4badc741833b52d2f54e3b8b196118f94eb242e09ec13595312569a1261d6c133057f1ff632b73b13a60b2c659a70f1971b20a7ca4a74986768b5708c168cac279acc92381793c5f05df630471255251ac92b547eb2d8ea1))
(br 79
(br 143
(k2 7 18 0x13b2be794ad571da33bb4f2828a6cb8ed748ed378795a9ff530505f2b333dac769ea5995392833d4ce28dd540b54a9224d1e5661fa1c495668db445a82f21c7912ea63780e830a9bd4deb716b95ab6a9b0c1aa6759a9783)
(k2 8 22 0x10c21d8d53469022ca125687d1c56207681599ac95214f576a465ab265cb06514532cef655eb6b19578dad62e6121db239e87cad484bd5535ac7d9d95709b3b08e4acf1eaad87e11b565c95a4a86c234d659b06c31d2299427d85958429983090bceb1b4d61f6298bc9660d3b598344c31ae46c1a36a5ac75754da35ac86183530d891c45053a459be443646ed6786b0d62475b2990c21eacad9730908635a124b46c35e0c1b52c851fa1c3475b1f9863a83e37a760dadcad8790795987e0eea6c3b3c6786c2f94460d22ad9ac358cc2d4d68495a5c92a8d33906109ad8b26b2548310c3e2455333d232e4832cc463785e071f654c54e4a2f5556b4246b3ec76c8eb61af063b43620dfac7))
(br 67
(k2 8 22 0x15afb47c62b0d093442a4ed30cc53ecb92d6b616aad0e57c9eab32a75535487b0cb98f87cc7cc358c835bf0665a540f559ad44524aa9246ed32d2a68a12cf15ab72220de8dd4d233b4d13ed5210d2208da647d868d0569a28d47c46a0c59549825a9ac54ce54ed938f89555c2f344eb087534dc6abfc8d1ab3b276f92a71fad90547df647cc1658461ca26aaa56a4b1f3556623f4b48f063948d2b461acc48b548135a8421a8555234c5246e91d28305f932ae1b5dd8305ed30fc9db54a2887533ec21b0c7d982cbad8e52d4671d4f554cad1a2eb106d330c91358b1aaab52a725164e92aa879caed21a889f38334d9e1ca6aa227c9235343e3e9d)
(k2 8 17 0xfcc34e9a71f13a6713a1b23e951525f1631f6091f4691f548e97e89d2a4c34284e9535b48c850d8c3c19bc162549235330cb58f8b53a6476f033338ba278a93a84e99d252240717d02639ac1bd3a5aab654837ac52264ab41523d9bcd530c910de4f8fa5e23acc37a842443f2363e4e836b701bd629507e37a74c92dd060ed00e8d32eb6348b78fa4a64a0d52619425990c13b4e8957f9a616309918e95c86f4896619a0d1b339525b88ecf))))
(br 99
(br 73
(br 83
(k2 8 22 0x57d6334cfa6309eaf84ce10cc3b3fc3e9066b1fe86a44489fe2b04cabe4f38491124713fcf23690c3846e530fb2f1229f1ec13cfa428629723ea15c21e4821c5922c84f418991ec8518cda1748528499142d50cc6abe470a3415ced226f10a1721a3d46b0dee527cfa7683ea15c238512244a6318379f4531ac592449f3c86d3a4ed214821c4852457210ab9544410da7e9f4f63f0f5a88492186613e76315f21e5da13c2e690916a932248f209891388a61b83e8f42b3189e2f)
(k2 7 19 0x6f06f18dda7f9ea848e592a74911ec611966ad05ea38a1a5c848a347d749fa7c84d3a4f1ec190ac6110c511a4c17683e9bc4f3681e5ea7d3964a1ea7d245c2b10ed385253f5133fc91464712e476ba562851da08570bb4b91c2ff11d622c5ea951f23e682bcad67e8fd92925425ea2e5097486d70a8413ab976a0a849fa7fa4abd0fa7e9da7c94299))
(k2 8 22 0x34d5a3d9927292295b26a9866298244de31a3481214e114cd62e53ea7236ab8c614e7ba5a7623846918674315f085a59eca19a6631a7ab53a765f0370be7b3193a0fda6a986d1ec960f85e18cd33793f6321653b2c1526f56ea656c9d9221be5cd691846504866f68d6bb195ba19ab27af6a595b69876a12a19ac99c18d31ac5f0dd4b0d8359bede3fc10c994fd050949427bb40757ca98dc1f04cafb4c4fe0c10d3f7b8f842446ed394e924a728e54f9c282ae4f9082a7c866993aadbd4729f2829ea911223185c709ea1f0463707aa7da35ed575ad3f5bc17a983ec1c7c47d631b8deff163af93e178df3b53a0c55cc93e9a63d4f956cd34184e978f51fa162f99713))
(br 105
(br 73
(k2 8 21 0x15f2f8d5adb461be96a702cc1122379d32b15a270da63256471caada1c238de539e4328632390e9d2fa522c92a4488e389824e8ea29da23c8c629c5e0b9323b0de7b05c892a7172b101cc137a6e3d4be7f93a43a0c11cd61eb0b164e54acf912b7c9d31b1721dbfcde2566f318a7438ac21c912c5f2394de1c499418912fa0a1fee50edf62c4b9284a7708ff3949d56848ab4711e46b21ca10f2a70fab521a0ca0c4897dd2370ef3c95a138ad1e5f61edf2395ea2d4ad4c83c972b57494b0b817e6e0b9de37906b536899354ad5387db84b93fd820df1d2d47aa9c7ad2c74cac74c44e53ed0515aff15a7a91c41a650b42860ad4fb3fcef3e4288c64184ef50fa6b30d3a4f)
(br 65
(k2 8 18 0x2e51d488f5708b982a4a21492245f22b652244ca2d50e3ca9c5c95a7fa24b315a15aff204e91025ca2474a9c539945ab451a22522a90b12d48fab47d33a1a19d6647c6e2a50e2fa54569625492a17c91545fe254ad1d8b1248a74090e3f1557a84a65a85994ff5a87aad515568f99292d4957a990c154d4b1186f8f843ad81bd334530485ab8279822355d5bb28e9394f52b6eb1f827b054b47f0e29c373fceb2641bb4427c945390c37a44c31e874ae4f93d4eb13cc3138c11750e04f5ad54e53a474974a5c7c85c350f298cf13c870f8608dc872152a9d)
(k2 8 22 0x13c278e213d6e6aa341f2145f1023f0faad1ea9919e40a5e6187e670f910a5f408d23d4d54c937588eb3e5865099e91539ac0fa4f729869d2c44ea549913a891cb2b13aa91ca1309d728f24308d27ad446a141ace23e4a67490a3e532214be8f8408775164c531f843198435ba440c68d8e9ca675385b8a746bd491384e53fcef3ed5a6f0d68f8de2389eb30a9284d6c1ade618f61586bad86b2cca633e1e1aa4eab691218358867b1f884a4a11b3c3dd6c2d53a50a12489f66b06b5486b508fdca1422343499276162845f15b8886b6a9c2298f9828d51fb942452335d8c1d653aab0d4e87057d220fd0a959ca245625684f0fd6e2dc81509632b532a769cff358618729ad1a1aac3488ce44a9cb12549907b7a9f67fab4de0cecf47d6607)))
(br 73
(k2 0 0 0x0)
(br 117
(k2 8 23 0x12b14c358b5b0a1c2703d2da1a0c4184c428cc4ac3b14d87530c343adc2991c5690663186bbabe549424e96eb31065f11f5990ea99bc096a741c4c358a1a6e47e1a40a6448952ad23e8927d065b9511bc6b46d4e2ae6ba9941898832f93c30d434389e2f87e3796e8993e2b1066185eb782e5b9ec06193c7f55474ad6ac1f4196e4faa6086c7d06371ad6621c563dc2c18e3e359868589d44d430ec4ebfd1f25494902af8deb323eb91224a93a85ab50611b8fb06b342d5b1ed3e12542922c312343286b51ec4dd067289688c4c82a7d4e6703f21eb656d86cb86ba980ed5929898833d8de0ce2c86b54522214f643b0c545febb8662f80f4315a4dd0672a2313538ad8591331835a1d6e2a635a7435aa70d46cb91ed3e59859a0c630ed2910ec30b386a7d8b46c358ce6193e31bfc47586439067b0c353ae63e43)
(k2 8 22 0x129123632e5314f44367a6e831ab2184333ec66ab1633ea633ede8710e2b4bc67a7c3b6a71f19e23f6b2c648be412a7b10e3e4fd4c7ac2d253863e4f9228999e85eac3d9524893a2310e67ced66414c92b54e3e6560f6b3a1854e16b39187b61827df2c35bd1f33c7948c2321c960f58f9ed9706c2f5bca942d1310cc3198ad27c4fb3c2753e43c8c5388c332d67b3588727d96152b308fdadf291b06aaa169f0e57a9bc59dfc4f922c906babc751330c37a9c4fb2c58bfca71b))))))))
(br 75
(br 165
(br 73
(k2 8 17 0x274874ecfb0962c5f09dc761e4390d84a42425194f515485cae11c3011c28ebf49d9c2fb14ee90ad45d3b70810ad4b1848e1426023a4a1314872b4e22a6ad2d4fa730a7749a215c73284fd84a767d91d7c91d708e143a448b85f62c5d15385932ce761fabecd9069092d2432f4dd1d08d96a3a908f31723b3f22f09b192f22a8bcec3f60d5f66f164b52143bd47294e484a13c8797c96a0e990e1eaa4bc79968e52a32b27df6484798b856b94e93ecbd29cc6435a22bf217a8f54bca718e2a485794547ac5cf99b931485c2475374c53d5bd0d4bc8ec543ac65faff)
(br 83
(k2 7 15 0x11d48c4307298cbe419c221283384fa3dd8c1f46312c7f57c5fb18dc9123a84c05419199220cafc8d1d386a210721a98919252fc981fa0c0e2475f4bd162f88b17c69235a69b11db1aa69ba2e97a473b063425069585f8a883b18579088321937a992b4bcf6ff02bcec8ea43511eca8cad063f8beeb)
(br 133
(k2 6 18 0x25a9b9665ae3a3d917734641378aa0e86a98fc20cff96e1c45475cb506239163dd9c3fe6e4326efd1072126f1734d3f2c67aa862f936219d72f11d3a4f54847f23)
(br 63
(k2 8 22 0x7ea4341039dcd6370b572f23b3d0f948cac871360dcc1ad6d5a6cae456be5ad225b915439f731039cbee6909362cf5648d96f510d879ea97cec9192f9db06a69a2af8755a97a20d323d4649cd2b1a62e2f48d3e86ac74915b87ab250f2d13b5b936598838ea633b0ac4b60d174bd6f48c2c49b41856098975750c4db4cae0ae3b4399619287264a1274c63d832a6c8710eb362c4b2190f277234ad5b32dab2ceafb56978cbb793bacd8c2ba2e832ae8bb4c97a3a90ad6c1a5643a2f7339c244b51d3b521cbabe97adeeb)
(k2 8 19 0x9188687ab9d6b19fe27a8e9ca5bcd58494170c8c21ac72f12397c3cff2c71712bafa2f8325eb190e759ff432c68ba5e6891169cdc7e1aa43659a7b9d6c424ff61e5a4ee3a23a9dcfd198aa562568387888cb47ac7441c3e6e475151517a9ca9ecb43ff0f2b50e2e1ff174fda6596461663ad06b516ab5c4459e6c98d4c96bfc2d5672f0875a8b570a3b2318c26ec641a62cd8599cea654ee6386461c32343d0e475237abb42cce695385019197a2ced658ee61069ba1891d16e248c9675891a74f9439234470658ceb479ff0908ecbe129f90680a6ed3b78399a658e876f27d0f4adf657)))))
(br 117
(br 157
(k2 7 15 0x1972c4d695ab65461eb09cd2d25a68d0c21eb639c2439e0ca728a56d978a94577945c981cc54712131d04b70d143598ec62c5522b7092a4a7a8884d7d453f8abc2567c187f878991c49f2b65a832132d4a5154dc962b96e9be1ca9cbc5bc772e4a746a0ad65fc3616e7f2645717894c270621e1eb3)
(br 155
(k2 7 18 0x2a6b19a62422f43cb32d71366d06599864589631b36afd8ede3f1292bd5c2ea2b2d2a6af9ff7325e61a56a1aa61b0e65a9da2787625ae641921475875b179363196620d5ba1e3c8aa8256edec3963516ae20d6aa88b5969878696f909ac61916a28216fae126d0645442d15a6a722a11b45b98c25162651573bd93a5cced9692dad896da6d634ea6466a30b)
(k2 8 20 0xff15b5454590ac654e2b2b2628cdbc2836354d1595a6284c749594322d094c5418aafe50d6f9094954d21ad884d0ea25bd55a2ca458e86c3b2ed5b272d306ad8a0e0d1d95b16beade86aa76702049d47531b7a5b4323d7f1fae71325a9496fa0a4289882a8b6f61c2cb3c3c556daa48d743b7863ec76f0bc6b5998fc5857b5af69586ba995342da65ad0b54e2630c212a098c333598630e1640e3c22a6b69bfc61d4d13ad856da2a0ad684a56d344d0bd5822aeda98588bda6c9d6c7695d2b39830eb6a1e3f2e3fcbc23b8396a8a5391d98a1a9eabe476de5165614595c76b61d453a55713b5455bd5b8a82bca52b89945a9a1f57)))
(br 135
(k2 8 23 0x849c3234dcfb1c3532461b398b14d96348d061cd235b839a138f2dd539d8434391d10c83c9891d8ce1c189d90e73b989490c8789894c249b4dc8138497ced1316e8f1aa9f19913246e14acc75b13b58d3f4dccbc18a0d5d364ef4658e564eed6276733b5ab58ee67d8a6c8ea655d7b2d6ed64e265715726e46b5b0684ab67d816294a0c39b54af6323b5318cb310dabc8e762a65789831d8c7354ece506de0e658e76d59f689a7f091ec433855326d0e4258344e5648d3b65dab979fc3e4b3cad574fd37465013b4aec307356c21b2ba898a77d8caba1d6f84aa6315094658603f1b8e684ced9f4fd9317cc321dc256d09458e17d92f22d5721c97dbc97d4e2693)
(br 159
(br 138
(k2 8 18 0x76d8441b0c8517c63408877b0be8993717cc3bd97b15994bda16a1aa68717b61b5464a268f0c3bda26849f69b1ca7acec25ec32dc9b8e9539da022032f899013b6be23d5a438adb0cf521d3e8b12f89a8649b1c8e9ea689418095a72a563d5f68bb4c7682bbb5531eb419487aa6e658b8a0995173d68a1daa0bd4e145d371db53408a0bd536252c32cc9b7d8814ad613ee1230ced18cbd394a934cfb2b430dda7da2eb347884bb491475054049b3bdab63)
(br 201
(k2 8 21 0x1311fab324d5f3d4c342c9da5f13131aab4c97b248e9fa80a1688d048cbed051318ba3b3d23a89cacb1cecaeb3adecd9924ad3ec3ad6ad90ebea5e4ee2e4eebe45e8624d3b51632465f70921647450e3a9db7876517567d85795b165951e476322234342ec21f74530e2e586ae515ab8988f2b649d156515d8b60e7655c8ce3d3b24d171871d212b11f685bd5ab2d1f261a6225ac34c493a2953728bd5063a82a027d9de27cfb24dea214c7708a09fe2721)
(k2 8 19 0x31c8ca1288cbc89d4d4512f89a7717232d54dc26d134f55b50dca9d89dc25aa4ed1661a8b1d2c669a272b23b298ea1282aca70a267c9ca22dea9588b7d95b44c5654d4330e5222e02504c33ec873d4e144c89698c3475058587cc754d4a4d52b6f52533d40449c2ec7210b35ed36698433952d3b62626c5f2d47eb863a3f49b3851614196c4d294388b9d8e526ce14c6c64ed3d475293ecc7c2c9f7a8c6bd4f910bb0bb583216572c2fd1647ea6d531fb2929d8623ae93d51734cfb29d2914e6515c329acb34042193a7f2b6a9dec8ec2e42a90b2cb65e8c8c3a9b56729134bef6131a9b2b1db19139b95b948fd4392f7d88ed8cc326d2f25bab21d1944e162266996e325872d465294bc69c7489386221867cc74b5565054c461b847cb95013bc45986f55ec97bec45c4e4226d294bd1162cc316396c74876ad5b44e136f)))
(br 105
(k2 8 20 0x26cc3a99faa89454891589913bd9139691372cbd570f5b79f23d52d899417eaa6a892dab893b18fd5391544da2505ca5eeb61f2749cb5367d732a77b3455b9090b8bcdc2c54e47557618c3bd891338ea80957458914c8c31871d3bd7b44ce1202f51d64231b1d405a21eb012df1d2aef92035f282ef96979282f53bd5a3862e3d4e14751372c8cb5aa6ad9fafb292354aa9eaa0a44a6a82e52835b1caadcbcadc747a9cb49919f69ec243e58689a4289a628ebe43f45eae30ce61aa7d3f6a21d2c3549f644dde245ca45cc344e5a8a8c36ad674555b8483f626848975717d21c98c7aaea70fd5b4d87c926808fb0914ec3186a918705212fb0b1619f715212ef1173e52984a0a809f677a46c72b)
(k2 8 20 0x516b629ebf2320d0b1360d69b458bf43247531173719376bb5374c51750d3b70a0214e9b748bd1ccf9908837a88b0c69b7289dc25ff571161fa8be4d05aba5e7f92f7cc4c26eae48ce67a9fe2af234be13ab07f93743b796f498565bee621b065e6261cf3f151234ece6a19ea4d88b8996fb9cb413689d0d5324d16399139588b9da5a84b06b992bc9e1ca99374562625f5339913969313b52f4b4e545cfb91dec4ad2d50dfe4da763a662475f22de737d9da7092105490649ced3796c5d0b7a846a56b1284aa9c476b852d1ab192da50b1441a6470af49b2869d2529da5a97a3a632329f25694bee120e9a8a323a61a728f9628e7092763e68b7941484c0474cb472c5c7cb84419368e95a54bb484bee4763))))))
(br 138
(br 105
(br 114
(k2 7 20 0x504a73ed0d4089370ae46512f849d6a0a4a7dac482a1c8294e49a244d9d4749127d1d24da34505fe82a548ea3c5c90eb7162b32225eb148b926929f6538eb88ab4458957f8e13e94e9294156e5e95a269f9f63fce121e2ea9)
(k2 8 21 0x94ac51d12956a2e4748eb158645e624388eb5612e90b174a52889a292a8298a13550e961c14b1c5cc52649b355594c5d268a4a84a83011375a97254bfc74c3c95895a5f314d93f4be969483fcae2e24b2b848738d894a6d094388ba0c6764d7b5bd1d58d2f46dfeef1253a562599524392a5c9fe56c2c25eef9fa3680a6f131522a45a9ed41152852ccb92dc54a3c2ca4c758e8b9808a96884a56b1d6292a2d50b5053216ab8a34a72655af5105a2aee9ea1e2df2f15d971fcbfa9d315cea64bd0fb38ad1febe21f5ba09418592b474ad8d92f526261327f91aa0a0cb710b5482e2c85e61d412b56242d2a8b152569328f25e8ea6c1171dc7aeeafa9e6e26f1d1070b5bc7f505114be9608f56aab4b4ac95cbd0f026ee2ffa5c751b8fbac4aea69fa1eada82a5a167fa2efb))
(br 117
(br 63
(k2 7 15 0xa641a64a9a18e6addcc769532b2dc9b083a191395a9c5dd0639a1f4b14b88a3b1f1da5489592a824dacc64e3ea9cbc709524586320ca947aa61caa93982ba3cbd244851bd5f315835999760ced5b857e1a94a0d4f3b)
(br 69
(k2 8 18 0x12f6188627b2641a7610ec62b4ce4eeae224b199c4181c3714cb793c4326f57a19373a6e75b2a6b1dbc43d5d3b20c4f548832656a56c674f95b4d89b1413198641aa48ead44196a9fa18592c483214ad90d5a6b28a979862a69b837a1e3c9b9863f3264f26f57ad9432192f87943b99939d86c39873b7c6ca9adeaba6e8dc4c2e7692b5454b66eb1841ac76f15247c745899c33a7cc7ab4b7dce864b48ecdc9e30e370b1534a494e1e6e4a6c69e9138c9375c9374152990a4a11a6558e62204396a7439d943286b9218e78693b4a53761cad1ec4354dfe415294753b3fe36a7)
(br 84
(k2 6 14 0x1ac20dfe430ac1b98c35acd6f1663990e92a26618a2a1c8610d2a1ef0e4f84894d1353c6d0f06e76a3d55a18561db5339ac646c66554863b5417395392876d0cc65bd1f1ad6641626e5)
(br 72
(k2 7 18 0x4d8ad419863593c879867b21c618ac6f17a4dc24951929f13ed10be89a76a714e552345342c9b386ca506a62372229e26bd912378b129d292e47b64c9b44e1229da246d3e6199ca098a4a95a6898673)
(br 66
(k2 8 20 0x56ca747d8330c868dd5cb70734dacc2bdbc72ac44da3c538e6ad2024180e1da6421c5710eaea9a869f0b31ceaec9a1ecc9ca43e26b9a862b06b26c83538835a96e29d6226d1e2556611ee529d5a29c92a563646d014c835a9c4d8794ca0c41a544d98c4dadc4c9bc4d9cc4dacc589368f0e54792aad0b147c6f0e21c5720d1f878dc2357a29d72398f647912649415689b5a88358a36161a1a8a834f89f6189f23cbd2b5662e2834ad0f325324f083b7ab66180dd06992b4d6106374a53b26c2b538438783785d8c5995a399c2448f64d8d6468b34c8b1a6c992cc872b56a42c7326cc34f93b30c532e45f133252549f26d4e67)
(k2 7 17 0x9e13cf28786e1c47a3aa6c1e506a712d25a7b4d9843d97426d06e921eb711a7307313cf63fd53388735ba7c76a223aab43c8969861a3d4da1e5fe3fe1213d0227e369923a7d4d8ea4a883958e661902449d2438b1878c34f89527c6b47c8959895a052946c9f3fd32504ed4455a67))))))
(br 99
(br 137
(k2 5 14 0x8b27f1d325ea828f580a1f415ece525ea0bfc58a647ac6c7ec9509)
(k2 8 22 0x1cc52e767f89d9ce821ce4a496361ce12b11c28b2f44fe76a71fe991175ece17aced054ad012f6e922c9dd7cfd3fee68310c27ca77f8962f94cb98395c29f99287dccb99ccad9d9f66309de0e967fa2e538ea4ed1629d32d1e2c95a779305ca4ca939a3a849ea7f8be7da177726e95a6c15d5f41a7e8d996bd91657cd62e44fdea74a9d7b3b45399c95a7ea93048b4d820e965c9d29b22c6e26ea72e6ee02f9da2c7f504c1276a0a4476cfc962774b2c48bc5850516f53942c5777095a54a3a22deaed182928ce45a6ce64ed0f4adf64ed1b4bcfb7fd4c5c8a6cf9ea15b2638429d2c8b20cc9af4b7bec1028b5398c96aa53664ce59d898a5e8b1cb4b24c7ac75fe29cff4a52d218b3cb52b0e562d1649dbca5e4cbba0c476975710d3bc388b26cf59f9414249dc5c49b863743))
(br 135
(k2 8 20 0x9b2cc989c37b08654d9e47ab6658f64dc4c3b4d58998c2b99ea9d8c498e14c4cb1265fb1849ac4959d90e258f6299321c28e93f948e1cdaee57126cf2a6874bd361231d5983ececc61db7b4b53f396267f0a9c75da80ae67e9de4a53f708939893b319f618b5c91e6aa5249bb47f5bd013be268b1dac315354a1a5abb4c541454bf5c296a0252cef9889b748435dae124dca16ae13b6e652d0e1294665e9bd354110d2d5249bbbc70c05311dae95c88cbb5f63b4e5599534bd8673)
(br 141
(br 57
(k2 7 17 0xb10fd126e113d627790f177792a809fa8e9c2489cf413447fc24499ea7f116c312a3fa0a8ea76b3122b71d2b508b5be828f8f6678fe2df635b88b5a87f2d48b438e13d64a23e2e5bd864ac8d21f0611ee14748e8f69130d66a92a69db0682986a09ce54d577f877cac6b39d269f)
(k2 8 24 0x708877aa2668a12b31e47aa9c89ad459a7c9da4427e167ea527f9c2c31864b0a761b2c5996a54846198f64794e2f8867f9ac0913d4e52fa2692a7664ac4874983dc4d525b8899ca954ec4abd40f2a448a2e72a1d662764394d4e7f0be1174ee871d4245cc04fd276f5385260a7575bcaabbdfe477463fd1d557261ca8e9c293a98a72586aab5012a49f438af8a4d5dff4332c6b68c4b219555045a9a31d415010fee11fee5898fd42cf55bd865bd4e4897a5685e219824a82e3d84eb99964388e2c4de55c371bd724c8ad5a82fac4fe4fa4ec68b055d37539271342d1684ac6123133f88b618d6e7))
(k2 8 19 0x30ce93d4ed153291eaf52648313eed6191db789f4d8fe4ec9b5388ed0ca620d373191d3be262c49f4989354d1380a045b8a6688e216e74b14f5345024c9825892a3ed7a91226ad13648aa6c58be298939d8c64250e0faed476263a586d506324dda4f876d4dd2475863b51d8991d709137788ebb5912255f4649f1db0523ae123aefa18ad3bd31225223a6027dae49d896619ea30d362c4fe54ca60e27f8984b1db13384c30b961a7c5326e168f))))))
(br 84
(br 117
(br 159
(br 118
(k2 6 11 0x465535153b5045ccaca2c14f54dcb0a82a9a1e5684ed568a13d3e9bc943850218e6e214ea4e9539d886c1c741885d95a3a219c243d1729)
(k2 8 19 0x1054156a9baa690e1c8eb948291d23b37445194870ea71869bc2c2d70ef530f5f4ec22d6b2f116ca96a61d4e90b1490a642dcc35aa227093a5e9325398b290a747cd3b988623a82a0e861a6b539ce923c3314d362d4d34770608b8ea0ec634ea61125a8ae2f9071d21cc943c9f618c618687599294cdac2d48d40569514e53151911ae98eb22394b588837ab72b21495dfc44c645bc849b2427b11c4ae36b52a73b16b29828e54148b4fd043163a94a22d108eaaea0e0d539485eb08b360e020d7834ed13253535842f22c7f4072e1fe9618669a264de5c8de0d4ba891b2c669b06959ac94d84a9d1494cdd012e47f218a99ac7d2854d5ad3b315295398f4bcc52da618c38e84389d4c69dad5721f2928b674eeb6505294749f30e3f25))
(br 141
(k2 7 15 0x11e4f1ee53574dc4aeaec30cc61a6e5311f431054a6ae9da868727c5bca7a1a168b04590e098af575389f1307b2bc3ca9adea19fc4891e298ae6983e42d0e21acca996fa9abeb30bcfe218ae2636fab96f699868f91f958c3c1a6e73)
(br 135
(k2 6 14 0x4a4769c3639ba4280a229492f89a3e82dbc23cad399068f89e5b93e4dd6c8f9729da53830993b53a5c9a22775692a42b7a968f9fc21ea64bda64d90661a268b)
(k2 8 18 0x2167b15c9d14e45ab499204459ac4ec7c8f22dc222d0a22d6e318de4dd3bcb84190cb38f86f1ac632ccba0d6534793b47c8e3705c9ec8b27486328d62f91e3086f15c9b17c6129c184de538ba6b32e8f23e471b81ca5a5e9daa6219cc476028c9ca768e582a82a9a225053d8f8a4c753144e5e1c31d47e536f2264de3a9288b9d869dc63e1175344efe4dd3146525729252871f4f853dfd779593c23ab39da568fa264ae862cec61129d11a73418a0c950144d1f39c92c75057291350c867f20a202a7395514ec9eca63a7aa824a622989375054b9294b554a5d7e3f571167a88e8e68b386de30e8b1b93722e0a2b4bd314f56992523af52f4c51a70513e4195a8b2788b3f85ea256f414c511c828aa3734cf527ec640423c14ad20a7327a4cb148eba43fadef527d3b21))))
(br 135
(k2 8 22 0x1dab53950520a72c7c9d972e54a47d61555769a292a0a3b5257e87f2e5de629f31d1d23990e698bc0ff3b5668274a3e4c9f6910274b9a8bb48b2d4d18e9fa7d9f2cf1d23a4889fcb5a0a024caf26887f9284d9df417e8b98f9f63959e3ecfd1848b264b57ccc47782b0fa8b13cb176b065bdf21dae5429365058e34d9e26445aae4a67654e7eed64d6f2a6fd1f31b4044ed0eef3fc4c3966223ae5a091b779322b529255113f5da47ca182820edaed395135c87f26602555f61167292b769ccb394c56ce75313191dec4a646632471f2c676a6e832a68fbec7db4c3fc4cc0bbe4ae125a2d4957697a555fa3b64a19d8a3b60a69916809f6c3)
(br 141
(br 57
(k2 8 18 0x48d3f5761d732dc7b08d2b13c33a7ac19573fd0e21c3e22c9e55e026b18f27d7f2b86c33aae2f05695380a7a72c95c26892227a2e5cb3c5fdea3d48719cd68286b7499e0aef533ce97f9cf51101416a6619054f8f5a59fe496764165627c9e3e6aa119a0a4b5352dca19f3e57cb3c3941415a71f1875743d4cb33963eb1887afa9612a8737a6e254fa1bd1e688d1678d65b868b3d164c6336f0a99ac877285e3a99223c6b4887aa4a873851d29963659639589296ef5274e51625bd0470a1c4aad5667f)
(br 69
(k2 6 17 0x53cec53d4d29b082614d62428df1310e6b33d0b080a9d05474b95fe268590c4762685b8415767a1c4f14e5f07bbf9fca62b6525fe1621edf230589fc6f89a4635a16678cc21d8cb7bfc476dec3)
(k2 8 26 0x3dbd4912e5435e5414159e7c962a083613811a9c87379ce33cb38e9412cce12bc4c4c9664aa461358c5397c2254e48a7ea1b0695966c331e334ec599ac9f1861c47d21d3e2556621d222ce7621dca5c842b0e3a1d2a73853b3793f2fa26530c310e6296a5295a76aba3e378664fbfc48d730f713438d607889a464ea2e709325aa1dea44e3a2cd413452214d7244cb93947d2451d4ed4e44c875b83dc4c661ec87a18434ecf5b192344cbe7f067b845319f3b0770b15c709f4408ac898ccd11fd66b19fe3da3c38438602b08ea48aae54dfeaaa1cad35868bfc7695972035d5c8633a9687298a78e957898415ea870ed2b3fce13e4b76190144c0f1bd66d30a6c715329d13338fecb)))
(br 105
(k2 7 15 0x17ce11c29b464fb21d132031747c45b163a77a4a4e9063a55a2d51a495f62d5c24a523474ad3ec91d2d1315a4ccbc94c7deb2120290af495a3e80aa285a529ea268ba47050fb6189b958e55c872cc6023a4b93e6962f5de2570530d3f52ce516af98e8fb5ad2f3e5fe4c6162b6abc45053fe2644c47626b516b2f5e51f49494bec9f91c7ca3b4b11fa59cca6a0aa29f294c8deb2d)
(k2 8 20 0x2448f2171312985dec8095a8ea7498a3b370bd89a244ea7c3d4994f97a2764a248f53289d56a523d5721c2f9226f510a9b30ce939e3a1368980c84a18b16184f89f76a3ac38596fc995bb99433185aa8763cb8832d4fe2868ea7d3b18d0164ca63d4b523aed3f50189cb64a7ac95297e8e6489728ca2244e0a496021fa671537ea7f2511b5124b0570889bd5fe13a8f1fe838b83ebf49b3fd321011f50bb1ade3867ea59fe4ebf6823d53f7d8ff1fa62a2f1d3d551415d222e7a9cc9b3ec7d9069f1f6f910c7aa77252654309ba194c4d9732344e5a2c68e8837a8b13991d888e32d24ae125b3f76b1ce5)))))
(br 165
(br 57
(br 135
(k2 7 17 0xf93f43e4755a9fa459de7da4a1d5da536b29b2a69bb3c76849cbd1f9d99e9893b7da024c5deb91314c5372346d0d5e498c448fa68b94c51b67a4a60e7a958d54355724e770907cc8e62889f6779da9da1c55f06b7ad6bbaa654e5eeb0ed9ba42394fb98963a08ed928ad2e622506565be5e25698a4d2fc98ed31c76c3509404f921afd2d49146e460cf9bd954126f514051f59c4ddbea6e1)
(br 141
(k2 8 19 0xb35696b872549f67c570bc5948e8f9708de6e7f9251ff2d4c53baf8d34de7a930b32793f1f1c22cd6362cc93f4e7af95f8baaa57d314251f95a3a7f0cf9ba3e1f2aa92941b9a4d6b57cc3cec49c5c8bb3e025882f9ea4645d3b14267a1c21d9f3d0fc57598b324d3e1fe4fa4f0614c9614180be5558f88babed395d5c3fe82a49ea848afa47092e4e10e9a0c74476c76b12ae70534391665bfe621fe70d054d475232d67a5ae6f6f)
(k2 8 18 0x914843f55d7191d05111fae12829bbe56b3ec28b234c5fa889728ec942a2fd405c31747c5bc9317a6226e3e12721b1bfc7a9637eab6a29ca8fade7fcbc395f25c8ea5899e4c6223a4f53463a4050e2b51f505fe58e5e21cfd244e92e62f2d142205662850e2863a28aa14992f7f91d4bd1e384f95b917808b36a8d52d4f55c88b24d2b26c91354955884dac507091424a9fe39458a3b17498a19288e8e55899256d5a80c5dfa3fd3e3fdf61fb254847fbec8b4d82562e23c8d508a1459924fbf4c526dc22343d6831d444e143525404fb5c8495c2b14748d354f52b5dac71518f8e19da22929ce98c7c88cb4a2c749edbd66908b395895c45a61065aa124d90e4fa7668c7d2b7f87fd6e6e2cc7f9796f4bea6eb)))
(br 39
(br 117
(k2 7 22 0x17a832d45710cb911ed323ea11bc34d427f1a65aa1e83545258fab62d61634ca634d8220d2234cfe47d4220c86284c6286ae9b1a61fe99418fe37dcc1327f31936b711f474c1434eda1a169f08fa6d2b4261a5ca7e9b8ef9da9c8f8ad47a8acb8a62193623cc63788fb789f8590d3f90b9baccb7a1753)
(k2 8 28 0x153276835bcae5b9170f1361b0ac379262346ca9b2c7b21e1311b43e765323a9f90c2ae9b87a37931169fe7c45e2c29d0c22d3b499ea4db46c997cb992698ddc2beb949b0eb7bfc5cd169d98c2771b49aef8315343484937772ee5f879ea9dc8c20c46c8c534c4c91ec9f264bd4d89b2f84d94d22395724b5ea18e761ea9da0ee611747d074342dfe25691a6ea2a768343ea6284b94eced0b976a6c991db3725a95c5d25276a749b1c24a9316f0f9dacc5dd17749de48c5f7ab3e3d51741977aa898a6e9fa427ae2cf97092384955111aaa4ce54c441c2c2fc6c20e2e6f1cb1f26e8f23e3794c8f9ec20e6e8b7f9773f4e920cef3e59f95883474e142488c7c4851f41bfc749de849ea3d23a95bf45063b2323a70a573f0f591a629ba5a5e9f67ea5633cff888e19f8937cb9536d3))
(br 66
(br 105
(k2 6 15 0x23a9b14e29d36396329e8e186bf44dae449c6c7ea468da1d234ad7158d01475fa4d9d25c9f677d144ac9197a4aab90e4467abbc24396de63aae9bbfc8e94d8f92ba0a161fe5e55e6e4f4a9c767eeb)
(br 99
(k2 6 14 0x24d0f2646e5093e9db848eae4b1d14708bf210bef51f67e8a61fb1d3b4f54edca29ea68782b98e462769295d063853e9b126979cab5a2e9dbfc1eb3b3fd263f8f6918bf1b)
(br 69
(k2 6 15 0x1d686532771b43d773fc4868687121a1996ad90e87d8c58d27a30b950cbe8313f90a4a97e4c2990643d4c1d48dab49f3fd26679bc21e93569ca4198c10d728daaf23)
(k2 8 24 0x2768fa0c5f21c41cfc431675701da1d66c183627629c7d2f4fdd624cbe1d6b3218eb959fc47c868591e8311ca71fcb706c9f21dd649d0c16a8355ca711c2727c1b21e86478fe9b1834fcaeb7936858be0afa4e571b4ec59c952f1073f26cfe11d8c21cb30dcfe2b9375348cb7926cb11d2cd2324cfe419ec5987c218ed26c873a44332c7b11d749da931c3013ec74ae4849c2ef23a238f67e9f674acc59883b9bacff0f085acd0e4ecb33ad2b324fe3b4e12e51b3ae1e2c4de2f87f3d8b326e4611893658ac5994321c4e9729d96e4c9427f23e3fb9c8fc3c868fc43967571361b23e73a1ecb8fe4312f8f836c187f5b75909b988738646678b34983e63))))
(br 48
(br 69
(k2 7 19 0x5f22e2fc84d37aa8a489faad13fb1b847ea7e9f4ec870c54fa6c63aaeff2464188649aae3fc244fd5a4fa471b09b21e7e3d572638d37fa8a9d9c248e124fd3e0bf73246533fd638dc0424c6f8d8ff6984bbb83e14f5743a7614ed32f83634d4312d23ad8932191b29d9e4db9433e46b7ab63852612731b98e131850c34b924cd5446130f)
(br 63
(k2 7 19 0x32526658f695b16a190e284a71b12ceb1d6830eb41a9c75a6c7ea37231924198c1fae11d4833bce93ae567ab4c50a123d54e7097a759721a6c54d9213f58f0104dae5dab79fa4ac91cc53d4ee1a3f63628463628b321dab0f)
(k2 8 20 0xab9223790e3d86e9f90c6313f1ba575b2ca832ca95d5c386569fe1c0ddca75c7c24c9b29dca418eb630837fab41bc2c4988641936073c83e1425692a5391a7907c9b8094d4c4fd1fb232476543472a3e91cf47283f2d106ad2038727e0f9d72b1c238526298ba59936918dc1ba5691d8d22d3166122b31aaa12dc48936b1222a70f2ad1229f926b18da7b15ac1698ac21c9326cad29c1f1d48323e4b62207e5e386c6346460adfa2ccff8da45a664dbc08757254a74fdca4fc5ca621e5fe3ff0e4fdd6e5698698864da0d231d6b31ec939587fa1e361ca83b783d9264ad36d315875a5a95a7e599363710d1b5bec655cb34fad41ba1b0f21e7a9fa048ac46d1bb847b1065fb185fc58ed3d4a79d83ca8499304e12f4914d88c94187bb5011cae9242f5514911271b5c8fd4c43e52721262d3121394f263245fec7)))
(br 63
(k2 8 22 0x1630ae41a6c7b172631da93096ba5724d9f67e91d485ea3d5f2d3041a9c9b3b58e4086ee113f80a2e8712227b255adc26891d8b8d325887c58935cc6c43be6364da867089b959ce7692b888878b895a6e5e34c9b21e0248f165bc9b8e89b4186321eee09b8e92241ae620eee58d6e4050ed350c969fc247687ca4c4994c0b127630a72306c2b126cb17e3625936418c73b2121db09a88ed5ca4a62a62809fa425de3b50e7d8439425896e12a87598963550634c25537c8b2a84992dcc55bcb92d429c6dc30f2862dca71d2b31c49b4e9454789dc75214c5252449dc3c88cae1a43511314f53b497c96c24445358c635c91f2e50d21892a1a9d254c53d5a64fea6eb)
(br 99
(k2 7 18 0xf532cc13f4e9126e11b4ad1268f0f549a44fb1ec9f1f270a642e5f65ea6c589f64d8ac3c870b94f524863509f648a768da9c142e1b184eb94f54d8f55c9f67ca772524a968b98e8797e89f29cb12b49d729eaed)
(k2 8 20 0xc61f56615a5741a746d11e4dd8c23c8761d3b0b23aa709dc1815cea9d1b44398c5f1ee861064f90e9d2a88329cb3345834884ea0d3f2cec68790c1071f15c532dc874e94f73087599822b11f5303748d3d61d374bc72cfc9fbac759d443c6d6a0f8b50dd5a262b5b7a02256b51047523ca18e89689b90cc49fbd4809d31d12d21bfcb58bd92bac4193f10d360709b3ad0653e1cb98ea6ceb2dcb3378b326d1e26c8e23ca63194e3e5263fceb438dc968d175dbc438b921ca7418d21f46d3a037cad364992b4ac25a361d6b06f2f4dc7d9eb3f212432629905f4d90e41a9c41a1a3794e8e926abc5c0dd0e21cde118962f9d64d92f5399f85a3e27e873e4eb21c94f24b496a7e8f86efb12d7d9f496c5c4355d1b1c29923a4da9c599427c9622854e0dc875bc248ca1297ade9fa3e8de1c8ea5e9fbad22d3)))))))
(br 66
(br 183
(br 159
(k2 7 16 0x1368e9ea26d8ac5af643987213f445c4c97a26d347c64a3a0d96b29093708e1438673a48b3258621cfe476271b1298dac6ad9f689c24415292b71d44d1b28783b985f26e85a0a8c9da476524f1378eb4c871172f1861ad663192f8986370929b18e19090637c785d20c7f54c85acdce2873d4863eeb)
(br 141
(k2 8 18 0x91d0494b0d871d246f52d67a485fe3ae324a627533449ec2445a5284a8214cb348cc3338b8987293bd21758673bd92485cb43121414e7475299edac39a466598612721a1943405661cddf630c394decbca12b59ce82c34a98c3ba4fd30cb5384b5bd4d194a3f49033a44eba1a42809ca739fe8fd7c8e874c74f529cfd2d692475c2b0aa2476028c9a24755f9088b9185ba32eb38501584e7614ef314fd4868337)
(k2 8 23 0x16b50cfb34c69c7c5064234d1da28fba1a6f234f4485459191394aa69ed5c505a697a9234e6e9e891b4e1a516321a691ca4fe515198989bc7529ab929466864bd1384bf48e89bae24dcbb1d57d5b54d1123a97c7c8ed0427b4344e3a8fab729a28c3030a9c9493e1a9b9174326e5709f1f5ed0b1fd65136e11c313117530fe70cbc3196661aa69786c7390884ca50d2831f54eaeeb1da3ed23398c62f9d68986e5731c2fa2d5b29267136a99fcb30d32ba3e5e153759faa89da9e9d32f44e5211d2bd4d215acfb56d093ae82406ae1364190e3995cc39b90954d13498e93aced3ee3f0f)))
(br 201
(br 141
(k2 7 19 0x256829d6439868f92b7f8eb8588791987d389ed146b58cb35a523cbd4c39e0c24ce71724b7b50ca0d7d6b12657d0192aa2c187391a1e4062e4271624b5329a860a670d4e3e8987f4949347d673b03fa1d6663b06c5916a18be22d866993b89a573f)
(br 135
(k2 7 13 0x5249ed4c7f14191d5ca0e0ca48ff5b14195a428ea4e92a9afe2831daba264765e8ca0223b55c195758eb6556473b2a695a76bac7c54e3e355da384d5276ca1fe0247d8e47f062a71fc584db4c6344c8331eb73f)
(k2 8 23 0x504fd91926a19ff630ac31e428ba3220d1621a6c9321c21b0ea604e26282c7494567d905476168fcfc1864fd4e7e8c9f633a1689a2e8fa464f23a92a467f07ec8eae7303cb84733fdfa769f72b4ec13fb1a8690a6c4dbd44da3b3b137131368b242ff2567363886e513e8096b0915b31d2f39e7e39a3e91a763fdec95a5e3f91326cb93ecef3a54524af52028724ac39f897b1f561cb2f1f9639183864a9facaad9fea4a0a86bf53dab91d8f891949a8acb57494a0d9c19e5697cf55f12babd6c95bec4f84b4c486865253b2434139d059595b97a1639cfe23aa0d0e3e32e69c747f4955f29ce73fc95d0543283212b711465130e75572e1bcbc4bd3ba195b95a331f24aa0c2e8aeb)))
(br 141
(k2 8 21 0x2a675a33051d682b845143e506929bbf473c25010a76997f85a32e923a0f81f5391d858fda695386bbc84c942933748d4347c3e90bd45ea0a7ea92a2a42485aa3f6324055a405ea4ed45868d330cb38f8a49de70bf4d53d47eb2448deb4d9498494a4a8092a6a90d508a7829254e8829cd2595ae47493b849c24aa0226f25568fd7f93782b3c3ace142682869058ca465663a80a2e92b9423b37b1a9a82cdd2b4a4b330f63464e726f41b597fc79fe2fe77a6e7591763514539d8b5b4e2e5ee265ae3e4de462ff4130c61dac61cfc61baccb94e67a2cbf9870f28253b2e61b1f63a9963a1909434e544d3b45d05404c339d511ca425cefd1867ebfc34e0a9bbd484a82bcad27ed0c84a8294a2e7fa26ef1ce4760a80aaa92d16af3d)
(br 135
(k2 8 20 0x5dc94d054d62e46506a634e6e8e98f54e7e26e7320d131fdd75b0c7c4eb6619d69bcf41aaa9a6e4334d73adcbc6595cad8c6599d641916abcec253633f94997b161fece4ee7e4ed1e639238687f436ae9be5c0d25ba6c7b4beb626cae5895a4a92f5991e4f81c9ea569d96755d51948adcf67e8c8a12b55b8e8a0a7e4ca47294364a384ef4766f8321a4364a90a229e876c36124ee3a82a024a5fa3966e475d25cb3c9faa695a1a3b67a3860a54e3a55e462a67348e771f1692e4c34dd833998e89a022e5d222c5777886a5309264b32e4fe2528ecec45cdd2144d3f6ac2b2787ecad01256ed2a72f2ae4f1df3722ce92192f384b5474ad30da693)
(br 117
(k2 8 20 0x13d4ed3b8e9ce76a0a94a82485fe495721fe5f6342c90c4c5365f532431f27aab9578f92197890d065221b218c957b4d0c5555358ce165ccf3710b4a68669ae6d5a2655e5610639b5659ae66b9d86720cb326cb91ccc355cd38f8abc7d37bd88fd5d3b44d3750d536aeb64ac835fd5f34d2f5ed013fd148f92b50d413d4c94ec84acca2c4eaed592b4766e9093c90a76486829be7c485254e9daa2a82444eda9a7a4960a4661628b259d8b5986a09da85d4c88a3ce54f5258e8ada3ce54f58b40583958c79cf5b2b6a9c1453cf48f27a572cb9714f012330b9b8a2c448f554e534e3e0b58e8cf3d1d48e9eb915c57f16b53212c95ec92a13652829138492c46520f6d3226632028b50c831cab130d733f)
(k2 8 23 0x22e8626d2615af6476a6598ce4398689cfcfd20258c1f3ece57e89bbf4ed3ecb9c19663f4fe30dcf510a9c74b0c953d14f374ae7e7ea536914e9498f9f089cdd8e9d88b928a791a3e3f4fe3f65757038656a1a6efd63a7661a26d58fe84e1c9f93b8e82695aeac38fe7e93c8990c55ea6730386b677a267dcfc9fc057918f0b11d9fca516384e609362ab6c718f4333c63c2c63ca6c60e69b3853f3f8c7a68f550d193bcfb44e7b2113f3d5ca246e51c32b1c3532af29282c3246f5257091ea72cbc97ac6fb2468cdec7acf5fa3d5fe4252b7791d4252b2e4f54dd3f74b4c749ea2ae9ba3294b0ed350d170ad69cbc55da653cadfa1ea8ea0a779c280a267da2ce79f834d2baba26d5bf5014fcff45))))))
(br 57
(br 183
(k2 8 19 0x4768aaf94184a529ec8d2113690aa67dcbc69856a0c9b9195b3f9f76325e7095ccf1fe468ca92385f64bc3ee5e4ea7b539491d4263e2549d6189b3ec7f33e630f063a829b21c831a67f15ba6c3ca6cc461abf3d91923b992fa48d3b5cb44250f284b92c49d4f6b62f212cf19f2154e4643df648d093ed0f639268b084a5a8eb4cc34a50f3b42cf0fadae243d726390f418878090fa9a434191a921fe7ab5d5c2d55b30d0997aaeb9bac87a4337098dcd8b63d264c6d634d8321d6a0ed864a67a21e3e908a0ca51d62d7359941919491fa989aa8fa427291d82d05792aa98c8c5e5665a8cb49a522826f4385332d161ca878f8c322d1f3d262a6b46a62823e69a56a3e72cc5054352154ebe2622c51d3a586b68a17f9ea3d56a4754156d5d63968a095c286c28e96261a4cb5ae659a0ac19bc49d7ca0c8c68b3e6f1b)
(br 141
(br 78
(k2 7 14 0x13719d232779f26e572fe4f26f6b26e5ca4c34d261b91eb18ce35cacaf84f49d4c34c9e33c7c505668bb0657cb9499a64ee3e4a53b919411a37fa99fcfd498d6344c3a9893569a70923cc3654b124f062b4f9678b15c8b977867ac52b4f87cb3d5359a3e1268b4248f1a49f2cd8b57)
(k2 8 20 0x739fcab95a4dcadb1ae63fea63867624aad35965728e52b4ff42656930de8713b49ae43855acf15b1f03863ef9404ef3d47922e913acc34a8d667acc479967f30465a5753256e762c7a972a99cb7349a46618c169849b54c11d4952b50e1968b1acc13c84ad267f13cc12ba3e0d51ed2a449fcad1e46b598abb1eafa4c811ec8747d371e4c348c3fb4f0627b1f1ac8b9fc394f93f68200a0a8ba4cd148a848f95f4ad8347d3b204afa1d4245a2e9b962b7087ab902488a624cfad58918f8fd305a255cf23461e55d864dd570f94133909679169f))
(br 135
(k2 8 22 0x4bc94a768ea929889397da44ae7697ab74d0a0d9cd3535495cd53b4a5ebbc8c2b72fb4e5c34e5f7b2765ca629eb3ca9870e3d53ad96661ae6c3b069d8aecb99f372b71f15370a525c95b758fd8ea921538ea1294d6ca9dacb330e5e98892bad2b60c5733e6e54c55ba9fd1f31c72a0cad85ca99e48b143091267ce0ca9ded0119ca9a12b30bfa4ee76b2e62b2b7239dd442d5c24dd8675b2e67929ad92b8492bb5953a0b06505534a6464a523356621c24dc8d53314ef1272b19eb39dd5c95a125c9297692998941be9096a92f4ae1a4ae7a4363a4bd214f5232e6a624d5356d1d9b8b913eb52c449bb4872445a9da9b1968b1723fa3b5b18e588bccf3442d5364f96e5085e598b567c26760ed5aa4d864adf763)
(k2 8 20 0x11d4ad4194a9298bf426e47211fa95d1495a3b373fc8ebbcbca8284bd490a12e507f90a7aa899f2f2571f1091517eaaea29d32b589369092b5095ac714163a426789bb4c1a5a6708ff2133eae9e92172869c7d2ba2a5f53256fb163909f6a984753d49a8b2b65c49cdd8326ecf1cb171f71f698c733d178713790a5e4855760cc72930926e5747c699fe4647d2f31d097ddec4a8e5b19aa62cec97a564ae829d967598d34ae422cf2e4eed2a98c3cec074e5d3b879d9fc95b4d6b2569ea3290a4b5b256c3257572777b070ac49f9dab6abc7e8a2f692d6e6e27d514af06eb))))
(br 135
(k2 6 15 0x123979fa86ad6a4cc44dd8c34e9aaba935b141abc7c98b0c91cf497a469ed4c97ab6eb27b131fa949aa96a469ea0b1b0ed89a3649ab737)
(k2 8 20 0x1010f63f82c4fe5389ee5498933a88b33872c4cf53fca640509918916184250e899fc9930c4f59c6c226c683096d8d1b45aee899feab9825aab4849667fa4670a266089e61b2458c4d9431e4f55350d5394149c84ed729222f6020c994d8cff242919368fa7ee51eb1322701848ff44d5a09332612426536355d137e84be269bd153fbdb1c3d448c6e02405724d9577f8879f9018981eb4191a627fcb501b189fd8d1f55ce9418fd58d01708406835b57d492475744d1f4f4838487fd5e36a99ea46e6f312373d4353f44d054451958d2f226a0a472d3edcad3097cf6327fa164be263b6227a8a18288fd161a47eae3950520ae742cf543636324f5948226a7729ec83142e91413fa6c38d8cb32c450adc53ab48295a9932642eb))))))))))))
(br 105
(br 83
(br 151
(br 97
(k2 7 21 0x474f71aa7bb55224cd4c8ed548d0d6bb176951d3390e962c0c8ea7440e1a92ab684aa6e714d8ea7a48a06929eea514d818e99ca1ab5ab66ac5486b248b8e994932a7abeb59a2ad9eefd1fa8ea07134ac4f5d288a1a95bec4ea1a64a067bb84536aa0be8d1bd292be2fcac196728f3384299c7e2531d178a12e4a9708949e497252fd2a4d5272a9a46a30de478fd92256674e532f5)
(br 77
(k2 8 19 0x5699e45bbd0339d5f192992a43555ac70d63fbdcf9067ab58e4cba4649eaf31927ab84385927abec64c240ca6f28a52434d5498d57983f3d4f922c5f9b9c23a5375288ab551a235034ead44a53164abe26612244ce122f5ca894b26aa19cc9236721d35f2c9292346f2655a144914863a2f6814ade623af92450d1518ea05155043a63b21a6b14529aa4490a488de214fb164e94342163a86b15022955a1b4571a4ad1bcce3855f1c2ad0b45f0def321479c0c52ac433bbd1a07e8b678691bc711e49133d26b9)
(br 137
(k2 7 19 0x2aac7584b9a891e545336b4e4a2cdca7b849cdccb5ca4bdc24aac545da735b0fdbda2b5f24a4c8a2638e98b8c7709172ba073f063adad7271693f5554a599b5a2eb9abe2ee1293ab640e2a2e7499c87ec5e7f6f)
(br 147
(k2 8 22 0x1971bd6f3eeb6b1896638764b88c570767da4633b1eb591d04cbd4fa5c9bc48a5ce1a9acc1515ca34b1379de4c9662e5a2c796e5198ccf6ad0312e589723f1f6ad92e338962b97ca59f62b4910a25f0a34b12299172a4a52672de6398eb63a59e61d532b92179a064355b4fd0354ec62522bbeed6930c6bb14da5ade2b9e65310d2521f96a5dc0c1fc84c9b1c31d2e15a1a6aa466f2aaa0afebcdbc81b3c79bbec631d41b590dcda9258e7e16f4953d99ad82d5cb5b40cb17d91d3a53910a2196e3863ab098ef52aa9c964529c3090de7a94267a447a94a37b96a66b)
(br 167
(k2 8 15 0x3dcd694a43531bd5b0532ccde7b9174b07629c244dc274fa4f35a2e1d81c9bd8ed191f032ec3e551379465d96613d1622d4a70a5e065289e5c91d35a94a99c86b8486b4b94622cf3a58330fd7613ca523d262b4531adc20d6a8a44e1218dc4b9291928ec249cb9435a7321a987f54497a59e60d7235d9399b84b9ac7f6385dd2ca614d164b07bdce9690879a3cb94dd172ee061eef31fca633cf321ae1ad9632ecfd14d5b52e465f)
(br 177
(br 47
(k2 7 16 0x6b2e48b922ada42d195ba5c742e6427b9ca489fb7306347498ae6e6294813591d49c0c489a32b2e645ce7819f274915294b14f45cad4bb7986aa964614afd95d158a4894a358b9798515a9522526b339aa1bd921bd46242f34984692cc93cd5a23c7f5b84799d9ef526eafa7ab791e67937b08f36a921a0a7e4fe2e1eb2547517a68f552d1d868a0a628aa23731ad1d33c81c5c6ac8c7acae8a7d)
(k2 8 20 0x18e630c7732ec79a06ada2c19eb6cf1de4991f2b2065b9f213a1a9f8169587e19916a99fc1d27f528a57b92e729f267915778e931486bbcc733c3dd4a8f1a6121f43eb3c795a4b499e910c4990fa529fc0ca3e8a33dc26b0de3f8519bc7f45cfe9f94677d2c850c69707f5182ccfb9a6e18a672ba46a9837b248552c51b944b8cf1d12e632a691599213bcf315cb35d9161fc990fe6f27437a5c4bc743fa3484a1479b841fa44424c24250a4b87f8a9ca425d20fdc353099426a679bbccf35812f09359eef553435c551739459b841f4fe708de8bbf47a95c2f33c19d663fbe4e71aaef12eb9a6e589666796e7398e564b))
(k2 7 20 0x5ccf545a3298a1aa4d2d9f68d9b64cf75ed5f4acaf89bbd49ba94b9a588ad2f3e52e42c994b3eef652e2e3d5e60d7738195b7b97c5b88f358de51916e105c97e9627a2e70a46c9af6818ceb598e5722ed5b46c99e67daf64347bc74f945ce5454204d649c0cbf6f0b3a58af09)))))))
(br 159
(br 139
(k2 7 14 0x81b9d0170a8a46a9e5890373870d2e02e5252fd29617303295457385f548b9415cb1d105475ce809fa476623f5231b11d72ab290a83130d662e367dac6bda26c3236c753d1b17e9e2eae63a53e621ff3e27ab943915818b7c74fd899862e503b19597dba42c4c5728e59ca8aa4dbd575463a494852c53d0fd5a8f93d41b951d272b341441c945f21c93a58830deb35bed64dec647652eb)
(br 142
(br 112
(k2 7 15 0xb72844b5ba522bb064991a6398630d92f509d2848d7a91f5a8e53e8e598ae42dc7f4e9925aacc2e4b73e91e458e258aaa8f8b5468f564ab45a8935cb0e508c9aa913638f540962324b961861d4d1fa789d23c812d4791f453244c328c8b5b8b7205678f)
(br 130
(k2 8 22 0x6291ef530cc554ea22fa325c8f5928a9b15d66f0ded116b1fae66494a7bacc7bb1675adc758eb909ee95c047b9d79b29f551ee93c7cfd172e52fa5bb3645b4e9cba418aeb1eec3515871d68f07f7d1d68ba996e3de56282eb45521ad9fa7295344dd23d5a22d3273f4e53dcb7a7e3c40a0223cc57aaaa929a2f918a5aa365c91a0a71b619255455b53f4e2a71e4e4e53ae267ce0c5aa5617e964d8c552dd63167252d66e7)
(k2 8 23 0x5f3dd031ef271ef8f2973930ca0a731b05da0c4c9ce1c8db0f7b31f6509bcacba1413797636bd9ee58d27a59379c94b93936749ee68afeabaf646dd661e0c92d8cb1cac95e6c7ac0d4f256a2a364066e4acde5b47bcad4953e823bd518889b8f5924de336b0812c506499861daa21bf160de21a0d6e494fe20d162457f0f4e514a831624b11ec335845a04a54dd4c7e54c504aeb4ce4272d3a75aca0a726f46437d2c3798e95a824e86fa5902395721bcf98d98f9b97453d394647eb9a962b85da096f405514f6d6050e5a8942379de8fa228a9f2b5080d0569a8a4a8ca22459f259bdca34d186e713db4a568da82759de2dc54cded3d3c5f66c5763d8340ca9c9c13a6c50662a7ae76356c54cac9c8c29395262bac2850aada563153663cddea54e2a2835353d6346dd2174eb53cb573893d4e3329)))
(br 148
(k2 7 18 0x1ea914548d8f59ea568aaec95c143d4a55d87641926b8ad49e9224d0a220b533ed1b4ac7aa467a8ace40bb3d95aa67db543d522146563d6b26a9529d27a6ac6d035b527495ea77a428ca224ea2a73b242cac97aa9ea2a62709aa48a32fd05f7aa2a7b8a51e4859396a3dd3649c7aa95152e6722d2a0bd69e4e5fa1fa8570ab42454d7a98a4e60a0b254cad3aeb)
(br 130
(k2 8 21 0xf5a0db4f9b6ab2c33d5323171254c8dba8a60e2b92646a264ba3e73a23f6d5b8f56a96d2ee832144472aab271214edf5192da5069693afe4ae221d69daa875d2ea6be9925dc94a0986fd04852737e352b564a0c4d110e937c6c80afa8d9fc7cafa8f4e9fb39236b5a2a5a9cea79f6a989d355532e4e15964a49632496222a751444e78fcf4405f27ba827594b90a92a2880c967a889278aa3232521395f629f1b49e723963ec788d30cf518b70a376b354f912a6a9f25b8a6a5a3ec7c9cb59f35916e909f3459588b5452713c809eb252446a8f561b2492a3c6486fa8a4ad3c7ea74d)
(k2 7 18 0x928a0acb254e95f9ea260c362d4ca993af518e423d53121d394f5134688da8287ac830d925dc95595149b4e69af93a449490add539299262a62f54acb6d04917c9d689c0456c64355219e9139287bc964e4969a4948781892ad545535d608fa6bac9d4c51372c44b594d92adaa09ea9ea7289a3e8c8ad394f590b84504ef2e4e99898693a26729ea70adb151254ad3145519536827a9c2fd)))))
(br 143
(br 167
(k2 7 19 0x13d4c52114191ba57b5cca0d4c5eea7292935b23b392a68ba0aadb948e97906f5ba0b6fa9b1eafc9c475cab9af6a4bccb526c81379453ba4e1b99e478fe1e66b1d8f348cbe48c661ac86282f354d060fd763a4e58b8bb61c0c2a7314e5ea9ea06a6a8264a02bb9cb1b)
(br 165
(k2 7 17 0x10157d419eab2959ce49ea6ab94192c15a75bc82e7cafbac5c9c284a627395fcdaa627a809245f4e53664e56515413de4e4f6a292841c9d6f110be75a4a3ae72c5aa626d9ed3a56cfb36939cf1d0fe1666f20c4f5724f17caf9fdd692b3f170749eb093dd2b17d3723)
(k2 8 22 0x9cc354138488c9d4941509456be5bb272b60d6f092c0d3923a84a73495449ce4d2babb172303d607236ac4adeaaa9e79b4151757eae2f9d693b16b9d142468ed5d3675dec24aeb5057b3d50da29ca64e12426de50642504c2485765262a534a0c74f539d115ed214ac8eca52323b2515f88a3b0d9c888a3b395558393d6cbd8545254da1323284f357eae476e61ef5725b3e5354139d7b5bd23c58be57dd657e4f31282a49299c936bb915b7a06bdbec94a8273a92b7a9a9cb071b08ba3aa12dd5195b26bdade91a073d13d30deec9a5672a2a4453d27b1d186f74144250b2323a84ca6de2524ddbd495155754894a6ef60df5726d7b90880a56c31ae360fb48c92728497480e4a64a48d329b8185049e95a62729074d1ca7bd7c6f33d29524a0c0ce13d47ad54a0c164f53)))
(br 103
(br 155
(k2 7 14 0x46d4b1d494fb3ccf924af51eab5434729c252a4a8694f52d8731dea51ad49d52d2331c63c5c6d1e47a54c84386462dd172c46d3d63a48e1a4e6527cbf42951d515d2475ea5bd0e89c547494a2226b294f944ce172a4a4391d5aa2a868a9a571d3cca9ca4a7c8deb27)
(br 156
(k2 7 18 0x86bd4a5095d5d6f0dec6bb91af52b51d3943d6629d20b551eb0d9391548e962c4b94dde48ea96bbc6c5c9f29496391936a5a372504591a2248e4a7c91a8da1c20a7aca6a67291b7c8949aec6819faa59e74f14b8e9ca70c5c1caa2c74f94848ec6d27a7aca95a2294aaa91c4c31e56fb)
(k2 8 20 0x49e2af33d4e152495c34a5c654f24f252575310d95a4a90be41f279a974593a4a7ea071d1d25cc6c93a9e5c9f6a69e67a9c3290f31e6f523a911e68793a56819fa92c8c28b2b8e9ca7ea9ea6c24a7a5717145589f2ad91a7ea3b130a940e468ba568a8516bf4d54d694a51921b239391b40c3d55b2745ca93948dbe48ebce9e3f5014551b49e9731021e97094849bab91b27909af833abf2b8a91546efe52e2ec38a5d5e9e414e5456de46dfa17e0646e262e4fd38503172f5297212a6462574d08d2957242a1a8dc755f23b2920a9496664be442a52749467cac41ad1a2b90d58c8e4f3d)))
(br 119
(br 149
(k2 6 16 0x16a93ad626f93e9ac4cc9464ab423dea8318aeb0b54a5d6930933ea84899d6b108d7aaec1ac968a897938a6568b1419265d8d5516264a5d6a50bb7c98a8ea44909253cd6a9b0f54750950a2ab9)
(k2 8 18 0x1094e42132945e26b1a974f3ad3154c47672a08f94e55fa691d53e4a8a94f909314e68a9e84292c9e3fd3c3715d131767ad5c6f0d2f92a6879495f44c877393126284a85392e593494eb8b93950531a5c6c40572489393ccf7142b924425ab48db2425acdea52cf5325362631b21e4a4f61a262a2bd539344b17e81fd3d533ce3a48491326272325252ca583535534e4924a6d2a597d4e6462657dbb85ab250e4a50d2c4d5509294851942511455e6285454a58f143191626f1e650c8e3a4464a475191537a98a2ba428c9d37d1eb452a71523a50c6c799423cca18e9eed549492c46821eab33cd09474910aebb11d91a95f327))
(br 167
(br 55
(k2 8 19 0x45e07254c4f34151739e267babea6a8298ab6819f292ce42a6429cac6adca553094cf474a14f9b78a4a62afbd5413a5523e48e95ab7bd4a69d30d2a6e51293e5eb9b23b7920b3d105b798f0145e7204c932648730e071b0e59ca4a7b8e570936849ea79a634b0fd234a3569558d9218e890bd5c2476124a53d7c8b7a62b1985211474b2de85242a98084db14c38185167b0312d31345292a54b14ca379c8c868349ab295348d385ea9c8afce5f254d924a4d5465e64c64a72939273533ce0a1539cdc521544d138523524314d6f35563a16723a58e9252a9a1290bd4e5465054942df797aa12545ca3cd6e59a0a5f5d254dee92c7430d3a7a966f9a098b354f94a4e91ea949f3233dc31652b596a5b972a4bccc5c0c5ad23b88f589ab613a4f20e062ab2386a936f0f3436aa48e96a49ca7cab6818ec3a52272c6e7b27)
(br 47
(k2 8 18 0x117414709ea8992382a324dd238e9235d8b8aa270c75259c917b1bf48bab6f32a2a59e68bcc4474e13ccd60d717b983f9ad0e08e962c68ea153952d360bd17898875d9171ad27031ca8ec5dd27c9ea31dc2b088eba572384971f8e54388745daa3861a40e9a82c845c64289a8ab79f279ca4af87f2324505384e52c6af98a5bbcd0331cd62dcee2dd460fca649849a0465234315ea74b54b943c9c3ced6c1abea5bdc48c52986a8c5c5dd7d6524329749174160245c5348d0121d5f44e92b991d819232470506b82dac82d7cb8b4ed1b0ec9ae6bd949afa432906b27a4dea09cc15ea289ac7d2447f1dcbd976b9a4687086c310e5324df31b)
(k2 8 20 0xd670a6e92a53131f214c6ba6be6ee262f9a9939af8ad13e5214c5e1ad764a5d21eab714e3b1b3dc94976929ce8ec2435977030c79ba068ca0a94a128311d9ca06f30a64590614e0b4b1fa272e512c9cbd49cc74215397aca48ed2c8e9eabb1d28e8dc15f3b9ad5325be636b1ab62530979887819363a457c875d8874891b64bd4f90e93d4f93268286a9292c247ac0c9ec74b8a929e936f30355766b14c962ee9652d0e2ee064053610ef564a3a3f5c22ede7319185dd7d015ace55dc20b39bbc747ec5c3f63ae92df23899fd27)))
(br 175
(br 63
(k2 8 21 0x8746cab89643c8d175d9e612d2ea09f6a991ba5a2b3101f2877ad4e3670aaeb18709ea409ada362c3b91ce46aa7286a6c58cbba693a46e724d9f686ca40d64b26cee1f9ceb59f6abaa643cf47aa464d94a70b567397c9ca52eb2469ea531327294d6c3d5632587ad2cbe0dd761eabb89871265361672146dd6109a0aaf814f49752c8dbac86a6d0a172529c24b17c9b2c7591fb4b2c68ba52eb262235ea4ea1b1b9c8479ceb74f62b2b)
(br 55
(br 145
(k2 6 13 0x1d27aab509414b1bf4aabe44868af32632529aa4ae3012427ecac186fda88a990a969396abca4b3d7a902fd4a586569623d56a12e363d4c6638b112d723d566166fd49c4b518c55553739)
(k2 8 22 0x1574a4b95057730d132a6e9186ab99272c14abbad533e4d19cb064e636b5a26a095392a92436c63949198955226f99e9390b5c349d9ea3698aa6f92e3411a482bdd921f75b3e5137095a17198a8af52a67ace47ac4c7ad6c505eb3d27aa4aa6f72c6e11069cbaca4a7af994c9c27ae593d2c3ae96849c31724a2ca7cd154958c7ca553d1219edc4569a64e9cab6f32a24145baa2f53cd091e71530f011eb253f4a8bece516e92a5286b847a2429c98f31486a0ca9acf0e4e73a1de36b99534154d676ae3d7c8829ea48be5251eafd21ae124e94c24828c6e5212eb29a92c0493bcd154a89ebac954945f44e2e2736d4a4c0a72fd1c2ad273011fb311f30d29715349273e513425ab525413ccfd3aeb72b))
(k2 7 17 0x14d319d61b9398287ca1e52618ce0c6f92fc6c86d8c4a61afb3cd1108acde8294c4c4a62b5b1fa869f284909899e68290988882bad2918c9bc4c42b0e3622682e1cc358d113ae2b2b02fa4e56b190f4b)))
(k2 8 23 0x84a82325ce54e0ab59f261856e3aeb40c8ed2d633ecb5d0475b9c8acc44650f8314d8ea2b7708770a3b112528eb0cac8c35de3a7391d758f943c6e6e26e4de9a4767a829712268221e1b1b4e51156d4bab881d047ea72a6af221d4b98a1b2302fd2e631d22a98d249ca3b1b4c5095248aa4717a5af6799f681cf41ad0e3d48739e4670a97530f5a9a06acb168bca452dfa8193a869318e94b9e9579ca6c9ca0aa0a9679baca5dac27a4c612a0a6c874e4fd919ca2f9d68ad8c3f6835b3f82536b60d599ba3d054449cc8c84d6d1789a4f6f))))))))
(br 89
(br 103
(br 125
(k2 6 14 0x1060ac1f2bb163d877a792c3b8dc6723c7f8ba964bdee3debe4bea6a78b974a1e84a3e7c9ea730b194a960fc7a9fe5e1fd2b3a9228789d7c8e18f92b54e0a9b262889c27ca9e87)
(br 132
(k2 7 13 0x3dcc939451c6cb11327317a96a052917b0d1327790ab51deb91ca86a3a7790a5ca0274a845aa5e508fa478a186972f594a463d65a74a2a535de2457a5892f729237087f2c62e4c4d23f4b9394a13be3aa5)
(br 139
(k2 5 10 0x14b1d41501514e12972f46cb1475c2919d2fd1d3312de74a4313)
(k2 8 17 0x2173726e8126cf9103112568f27493c6d2f0779ba5697c4c3862a938834bdea889cc4c64e7ea7a96a7b2347d1346cf94852d94a5e5e9573e4e164c853d4a90ee7a9f36f0bb43c9c43bbcfa3bd1d3e4f54bcfe137a5c752758d534e5ef4f13293a2290a2691a525ca720de89d3d4b415237a87ace5275e46f30823a64671fe5f87142285f24a9de8995a385464c905528409c2951e4892b47312a850faa12944aae44e4ad3da3a9d1f24093194a4250a65ea3d495174672b4a3265052951372ad425e72bf4a9708e58e97323384b5246fd42c872e442c3485d3dee324f7528e1828a9c748f4352946c87778a53847b21ce593877d3e261ca9e96ae126c5ac752d4344abf495a2672a75f21ccbb2e43fa3c47a6c5ca1442a844bd1ea30f95094a90a0a94a75eb25))))
(br 71
(br 143
(k2 7 16 0x7acbd8344484cac72c0426e96f714f7d9ee3712b39936c7e7c39ddc7aa02729eebb86eab909a589b9fa1f5314b4adea53ea61b9c21cdef7307ba7c6c29e5b9cdea70a7ebba030b10952d3695a3a85a9ee70de9fa9699386168ea52b3885d9d3f52941af94b97894b24a595852b444cb14d54088ecbd778490b50636eb)
(br 133
(k2 7 19 0x13726e4c9a27aa1c68a14439bc39d4ca0cbc97a6f8f1cb2529697aeeb3932c7a4aabaa6eb17397b1ea9bec372d7134ac08e961570a74b43924174df510ccb7a08e52ec474a6eb1d6d1b58758dc6f344b27d8eb14d0a59e273f26294a4a4394c3b1c4952e49290f3124a4383c988dccdba63621ce69b827bf53f4185ca1d7620c853254b475ee1ef254a65e1fa831ee274f)
(k2 8 27 0x3450905ca94955ad258d9364ae967f63c54e36ef21f4f29f13272a5e0c2271d1134747f2a64ad50ae89e2f063aebe1fdc21ab8382911cd8464971e60e52476a60fe9b1bc993454f21d13416de1fc5f3f10e1ea879c32b3ed090e6eb3bd6f20b4f3f94f8994bc1eac236d1b793fa59f737149848fb3f9d6a8b3e1380ea0dbd0f1f87d9585707836bb85c9d709b187f1796f3ece63adce1d6e642446292a56896b89a4a4ca9f2f1f61257da23415943ec7431cbe7ebba1207f2f21c5723a2bcfc332725486e7ba981f7252bcfd3611d97a0a9ba2241bac3308c7b62c25e5e9b12fb19cc8ca6e8725e8ed3c8ea5e41adccddde96141264eb2de5e1b97ac59364a4af2543c63d370d16e97d4d7795bdc4a4d142541414b98da228eac6212739795f8789787e99958828b27d2657721494c252b4be26bb)))
(br 75
(br 119
(k2 6 13 0x6b2f4fad51aa434a4730fab7d3c8ea46979fc899d697a6291c5c43a96f71827b9d61e8d29914f89aec97aa694a2a9ea3a8b92f7e9ea758bd5162709)
(br 63
(k2 7 16 0x1131f53f8ea6289c5d875e4afb452927f6b0fa689d72b1a35309d3792a8b8e2afa2630c8c7abec192eb44cd11f8e17d8fb4dcbc58d2f9194b4bd532f5364050e949f626e561ba2e0e32f7592989c251d48c3744c693796e4890b218b707abe44c432043f438e94762e0fd06255175248342ce607ef744e5f4f)
(k2 8 25 0xa4bd49b44c1cdeeb78939ef491ee7358c9544e121ce1610b4c92a848fcb59ad13a08eb0fd1368cbc1372f278e643bec39a1631c5c4c9a27ae0c44edeb58361781f4e72f7bb068bd7c0b09f616899ac858fc9b2788e3992913d5f2ddee19937438ef4f10e061408398c2913a8814c8f7428fc7bbee5e1b92f4246321c363dda21787bcbc860e668bdebe26cd60f73a8fc811dd6f1ac2f20e9ed5b061f1493eede1ac71b7a6cf51d63b0714d8d6e10d6691ccb7c9c15d367586c35d8e5e1f46b0383e95c5ec893f49e165ad3f55c6b89b561c4f544f061aac92c4872f52a0a0c4deb3f1cc872183847d54d3a4a895525aa869ac076f5a4a264ac2c474e185a26c9a79172274121c9b808a09aa8b9d6809a2869ad4faf9bc6aa5ebb)))
(br 91
(k2 8 23 0x12b15352ce71f1fa0c2b10647246871538f90c1fc2c54e9e6b14f21c3dc943db467e4c8e64f09e4190ea30915bc3f2145367d771cdea54d4f87b0e279dc089a9ae67b2649e738468fcbc5ca3eeb45c3bc7c7d13d834e9823ad52cb875a8d1f4c90b0d85ca0270a8cebb78b92657758d0944ce14190b39885a8cb1384f628c5e13c993588fa750f4484ca030b4393f2b8e11c24cbd485569bc70a1a9487524448a2439a0c44ae41fa1d4a07e8e9c29ca85ca11750dbc8314ab9a154b6a9823dc915e83f50a6aa84e55888752ceb518a357d4f2c4ee173253847d64d812467aa5ea79013a62e53ca6879cc23a958f69697bac72a16a58f596a3675dbca7c4c2823ebacf51e8b28b8ea854e8275eea79c2285ea449cca38fa2a7f)
(br 123
(br 51
(k2 5 15 0x21e3f8e61feaeb3aa7235ad373acfb42d2b0574dc7c4dcbc77)
(br 43
(k2 5 11 0x5e9022f53a7f3d41fe3ab5324398eeb12a464a9468a5e8fa8cad)
(k2 8 24 0x531fc7b0cc4b0a99f30f4fd0b1ed0e3586629b1e7787d1f0fe7701d2f3fa569ba4e4d9060980e18446518efa790f2187f3b9778f9739787f3585647d534dda75dd0f198a6271274dd3f2450f4381ecfe8727ea349c0f63c9d5de721fcee57e3e159521de488fe871dea51f49d1dcad47ce611f9c9fd4b246ef4ac5cddf370fe7749c77aa44e370e643d572e50e21e8a08f4e43d2757d4f4ff1e2a727868734e8ee1ee3e5ce5e2f1de1ea5aa12ef1539f9fd0e2a73f48d8f4ad4b49c3e4a50f1fcfb60d0b63e9e9791ca78c252c6b10d0b4dc42c3d0e264463bc9621d063b8428867f1c4ad0d69d2644b18c831ddd64e4561dede43d52494fb2949d1de870ee7d23ed110e9907d97a46758ef0f2c643b1ea7a9647398fc3f96f133393250e529523167f4e8294872750a7f1ec71264772a49b3995a4f)))
(br 135
(k2 6 17 0x54d2339cbb47c772a6b7a3eb19f61fe463bd3c21d7653cff0949e3a37a467380e118560d866258c64d906178ce3bc4cb7a3ecb8ce3bb06eb)
(k2 8 21 0xeb13c2baa635a82eb4ad535de3e404ebb190184828e3ec19734b5dd638b909919bc66e3e2f2de87153b7e5d1316f4d99c8fd7c35a262946b1f2759237aa2652e12c915335a4617c04cb9329106bc186c32636a590c21291c7992c1c9ca0933394383562e3f4fd7f59d773ac3796a4a61292d4c5be968be0c46c43c8d29b7eac45e369fd5ca98b591a4ac19d684b569b2df133fbbc25a4396a8b8d68fcfc5775922528b93ae62274778e8e6bba2633c2c0e74b7789e43a7e85a4693a56c7afe33abe8faec22e734a483474852468ba1c8bce49b273133f81bedf1313c2f4dd4b42c43c8dce1fc3fc5c6f60ce752c77c988754a4e08e9be16e71fe7e0df1d8f83f8e71703c1b1ec4b4fd1f13c875dd3c8e99226c51912e747c85136951de7b23e991cc43379135da172f)))))))
(br 77
(br 92
(br 103
(k2 6 13 0xf326250ace86bdd132032d2725ea0b4f96a1ab1aa6a597a8ca0a3d50d24d052a52d908f54b63efb14a7dad64aa0274a0b0f2c64ae969ba5f151212f63a4ae2a4064a7aa1b09)
(br 63
(k2 8 18 0x12d485164d1aa45a9a47af4459ca8a9b4712827b9cf1d2470d0b38f4debc8459d61921cc2958e36314a368d23d9266a87a43bd65a7bc3d0175a228aa1a3de562f5c28e86d475ea1ea53479417288f4351d1b51618501474e514d8f2521a43656968c5878757290f4857a43d0e354ff8092d484bd8ec24278f71bce7928514592f216d607b41b792539a069d12f3d5ee529aa27622294e51f9c223e0a4e5fe6392b3dce53690efb12343a5643dee418e78e85921cf621dc221d3972881b95aab5)
(br 71
(k2 8 18 0x1f6c1d8d572635343ca5cbc5344d2b112459f76b0a7251161174b3ecd5204ae468fb438a5cfd2f2a4a5d3c87152fb1ccdef727e24a3d2a4a52348713c95bec469cd037b8dc3dc714ad1d97a2643c24204b7a127ba950d474ae6108ec4ede889ce959fec30c27d8e23788d3d4f2154752366e4ac616383c9850a2821b9f66f21c7715c4f079379cd3a11595a5e6710a751849d2070143d86931e67297a829d21953cf73acf329f5b67541213011f7830e32ba6838a82bd2964a3a47140d861863dd348130830b06fb40525256c35ed097a85487b236726f0f6fb0f64f049379872527277294379cd3b1f)
(br 51
(k2 6 14 0x1f6f5184bd8f8867f91661b1c3fd1fadade2bb9c87a5e9308643bbc27a4681a3eada562f8ee77bdc54e3e759fe39a2a0da26afa5e7b9de6f)
(k2 8 22 0x43e125ac7d8303eef01c50bdc7ba2cc308eaf52943e52a0a7e959239c9d68287b39c7dce8a9ee6f05067e829be3e471ee4f06e52dee278be6190c272748e2495d71f2a45ac142361e8510f274de473bdcf5b06c2b4948c582cfc82d2c7337ade06f3fa790fafa6e2d46f779ee9323e499d72f042696a9dbd5744dce45886c389e2fbfc87aae48cef7b8f343d23a790f3bc9e304854985724dfe48cde1113cd0592a42f7296e71152bbfc2749e38a4c5bc73a4cf7a5ac6ada1f2d9f9233fe268721261830e72ff0f63f4bd097a8c33a6b64fd2620c7724dc23ee1e2f51d728a515ce524e4a0ef0f09d774bc937b8fb3dc43d2b40cfb52ebe138aec1b1e9fc7c3edee74d3c53246ada0643296ff2f887a5e7f95d16c7)))))
(br 86
(br 103
(k2 7 18 0x324639fa990a94c8f6bd1fac10ee4f132b117c57039c8e9e89a566f23e23e5e21a569188a54e5e87a567d23c3d6a7292571110b232b821cad31474be2634b4e4ee474f73d531379151dde64bd23968a94c8f589c941fae194a5615e5e909d2799fe6397a96a2a325eafb)
(br 99
(k2 6 15 0x11f4bcfb23cfd92a94948c297b245047b324fb7a9f4e51eebd14aa09925e9ee691ee72a2c7a9f68d25e7f9fa7dd3c1ee827d916e91ee92a9e72a2699)
(k2 8 18 0x14b0b5b7bbd5f23f4f057b7c3c2d5de8f91603d6c15ddeb11de2bbfc9c9fe6b23e4e5fea5a0639a6423a86af4b53fc7523e7fa64949ab131629d739820d9bc5bc832de9f9fe8b3bcae64a9ec1ab615e828d0d6b1282d51d45e9ec9cb24b7ab76b2824686c35bec15e469fe0cde218ff324f33bc691bce114146b0475294384e5a7ace3aaf435a2c1ae6efb3ea5c958b539cee4fe9697962609fe5ea4c2d4ae979f612f4bd3c99494b5378cef70a94ca6ea08c25e86f2b85ec9493274fa4949d2f63e1b4997a87d0a21f5c2590f6a90c43989e9925e2932553cb21f552166e24bd32264626124b0d0495192e42af5922f4997b8a5099358debd1d5160fd52b84bd282ff1c31d0df2917a8b137a0a3582192f32943253754e4aa6a1ae11929d3d5f68f)))
(br 98
(br 90
(k2 6 15 0x56d370af37439268fbfc739bc21cbe7f1fe9b9249b9cc94c9473a744e8ff131ce95092c75455b5377392a519830d26ef7)
(k2 8 27 0x2129709760a12399aaa51ee6f12ea10975ebfc7ba6e771464ca267fad6728a5516123e542749eac71094758e51c944397a299fe21cde50a74929163e8c15293d898c22f53252ca584ad650a3c639fefb0977c92635a3e4e8a57b9d2378ee7d90ec30bd22c3fa645f2554f528de9293ae71ce8f89a899f3411f41b655875e56b1acde26486879132784f638e71bcae39d392f8eb53dee1bd164a4873a55f4bc4f43cff6187fb1c937d8379873f0ae5f0be27bdc74d3c15d86ff0f66b22c7bbed2e18e80bde4a15c8e9ca7b9f2415d647c772523e7b9255ead64091fa792535c0452e4a5f1ca9ea4c24a7b8e90e5294f3e9fe49d6c928d69b9d6ada7a499ea99132409ea52ab68b04e9bcd645ade4cc4d1ea9))
(br 119
(k2 8 20 0x878b1929d2a52130d21458a740fd30b3c9d58d3c3e5297ed042c4a57ea64464b17e93a98b2430c7422d8292a2a24a58a02c14c90a3053ad5192a93d44364a2c613152963d3f860c252e12ea51fc7d434c211e4bcbd3748cce14a97a786125d2212fa5b3c7f48cf75191d2270925ca5b792312b419c898c54fd49501245394c852bad0923d6b14b412650a1418acc4d54ad234a53d2952d464ff44d1d1ff4f5486f202a94354b4eaf40b258b25faa6a3a51a1a4e99e7a952a12b610b5b2476f1cc55caf4b1826b3b932cb84c9dd2624c9ccdcd55bc57339e6324ff4dd4f038a0caf4b12c9f9fe7519c9bbcc96c8c9bc3d13439234ad1d7b8d5274c94fc90a5e8ebfc7fa0c8ec4c7aa62a2a3a276473912f7fd4c48e628ea7241c34436df0f073a2cacfeb5)
(k2 8 27 0x3041b51d6193249b54e5204a55488f608fee94dc60b24ff1fa4a9ca6494aa31826f14a7da747739c21a9561a4a4ea3a7ba2a729aa7f992b114a61a1c8690d4e5d21bdaa4c4e69b89cba53a4ddfeb50418e288c251d17d1321438a7460a5458a8494a64a9162fb152c774a4a64b3c31d5267c0415e720f72d3251d23e47e563fe269b86b97897a94ce22d1ec30a92791e7fa4d8e0573547b619f647a8245b1d3a11fa9b0c43518611f4c37b8de08ea267fcfcfb2ba464765e21843ad92351a56c34246b4b85f1bd23438ee3f91d20c4867e4ea1a9299289a5279a468723b1f26e771cd6a67bd4bd)))))
(br 86
(br 75
(br 125
(k2 6 11 0xbd708fc8697a489bcc711ef524ec514f1c5c24f2b97a3a9628892770937729a2628c72c54238582ff)
(br 104
(k2 7 13 0xaad15017fc748525458a9423dd65293a7fb145b98a7314b253274c4eb528eb314bb7f937898eb3893973c54474fafd09c90abd2c5d70d08ba1ac5468f6948ff4348f5e88d23d292f56e4a8f35293291)
(br 139
(k2 7 19 0x52a4d1306c2f49a4f1660a4dfe3fc362945e40e9ea2893d18b9a4e620edd6474eb9588b4fe265f1d69f94524d1d4fca50be968198389a56a7a0c27e571ccff2f96ee12e67792b3ccc93bce1315033ad2689eac296fd4fce52f9ce75c2c629fe728bd8596224d92af9dc13d068e9ce798eebb1d218ae948ac6398e9528a572886af5c2294e17989fbcdfe25f6357d574add66b)
(br 160
(k2 8 20 0x97b1c997f88295a463fe4e3d47e731a42f9feeb1ff1d0d33f1d64b44c458bee10d6911114ca267f9c28f1420e6b110b58bfc7fd2ca5b551644d0a3d58e31c63a648515d1ea511e5b9aa4c8d55d8d51f8b7799823d59223e3a2be5126485528d53ad7a1e68aa3a85bd58e57e2623d1d7084cc4c7720d3a444c757c7b2ec5dbcc63a8479b0479b2463a64e17f9f40668f1deb6958462dc7656d1642c9644c863fcc611eada470b10d2b15ce61cc5723c8b0bdde354c51feef1dce13252618f1d27463c4c48ca43d65247a26e112270c643d64e8ea022eb544fe26ad9e697a4260aa693bfcd66f)
(k2 8 17 0x6b0e1359f4911dca53ac7304d358f64198e20d7645bfc3798e8f2228abbc5c54a85a7e31c757a8e55e8a54c88b42c5f3fe523d4d23d45f918f5939294887f8f6a51949d31c91898c91ea91116ff49cde0ca529ca7b8965ba2d03404f5325c24bdfe9bb94ef3dc97ba50110b86a42acbd490c4c97cf4fd2267fcb489b9c0bce1978f537a26554fd3b9ce56d0b1f8938bdde17d772316e1fe5f3d46f3a90a5e88697c6f708bd52cee1bdde4dd4b1d5061be263d54d63c74fb4f)))))
(br 91
(br 71
(k2 8 20 0x1151a4a51d4d53e97a404fd70a3633cbd8592d4c89fa5e85bdd1ba691373d3c8a8f5262fd3855143d2d46e9f2926297a5a8d97ceb10f8e91a4cbcd110de418be8986f858e17584f44d6f08c5f15cc644c374c90b1bc9943d2b398eb3d4c7359132457631d2f1bd4f4dc85217132ec2bbcc39d2d17411ea53d295052f475aa354ba4057a404ea1ccf7888a09cca94c87d2e6261527a90a730dc1b8bc7aa3b391ea5f4dd1370870cfd114ad373552f52c9975845bd445bf485296e110aa10da9952c94444f35c94ad1)
(k2 8 23 0x45b846a8ee17cee689ec43ad88fa267bb988b05a5611a2e31a4445bac2c9ea3b06b3d91c3d86b0968b2e43b173252d447378c68ba7413d163c92244a942949ea785e878a0a7e508ac4f274384bd4889e7729e370e142c94489b4d113ab513a5eaa44e91c50a948b3d9f46a9165088b528a5328f586aec3583dda2a0af46b1a275122cf22cf622d4a1be2e5aa34ada3e3ba56118d64e9cc0fa6a96af516ae11c30d1eac7508a515d161ccde0ae37a2d72214a91bcd12ecb51848b1dd1a284c7678c72e47d33cbb079c9e827307d378dc749768fc5c5bcde7723e3e95c79a525e90a52b446887d396830f29e87a268b48a0c3847a8a0bd47d4ace145e8a9b8e18788e730e6a544d061ac732786b4e91363a3699))
(br 99
(k2 8 17 0x8356cdf413f448ba43e9dc8a984f71fe37a3efb1d286c9c1bc5f468ea67bd43cc7baf5729386f64c9419cfaa099e27a960279a2a94a22529257e9ca56dd21ed22476823a6261ec7d1bccf07d528df0b07d52c74a094a690f652b54808fa379d4a0a35ea0f585cc5411eb290e6910e7117da3c798737b9224bd3f7a925258737d92fbb85717d537f95b2f5298984bdee5e9bc1ee728f1ee852463597c7bbcc7ba5f4ba7a2c3488f52a641e68322dfe39626395f6398a5a0d0b1d48d06c2f3a4cf47d723fd4b17)
(br 81
(k2 8 17 0x2e485bfc46dfe10c45a2e6896a93246f70d149eb6119febd7782f8f82fd6cb149cf647cff418eb649dc16a8bb843499d064894a0ec833e84ea0c913fc2fa78a78ca92a4c8d87d7f9e6918ec6316a6729631877170c2a597a5a9e68308b95c6511a4a249bc86d6cbecf3ecd14294a0be933e8d11f436344465dd633ad411b8c518ad14687d294ea1725f3799e06f2f94a615dd922e4a5234c53251f7f868849b44be17e82b90fae10bea53fd7a22aff57d1f4bdf614b0b15cf7458930e1ad9ff3f1263b1a23ecdc37a2c9fbec2f4de8315b4be5a4f06e1599f1f0931d9dc7f84608e4a2f4de68c6e9e8f)
(k2 8 25 0xc11dc733b9ca95c5cef20c6b14a8b91c7e90c8b84c378ac3988a4f1828f1ee2e53a2295242c9445dc27ab24399c2429ea5c8b9548733b9226106e8b8b992af41cd1e3b9fefb092cbcc245e367d8de939fe672644c83d9523688a5f296959dc77cbe2246992222799c3558e90d274b93fdea1eb1d1dd11384ff0eefb94ad4679ea3bc29e95c75de45de67719cfd39467bd5261de74ae4f53d8185ea9493128b54cf1271124a752f439a3485a644ca445cb451e33c3a4ef3d59eb9504d12643ba464e2828f3a4ef0fa779de262365c9f5175282828db9532b1ab697a264bde65056b9f8998591f33a3c72ad4b5b0ea7a82ef1e6d145dfebb03e9e68f11ed1284a511e911a2453fd1722e4791acf19eb55d9f67b8ce3795c1327fcfd1d42d111d4bd47a2e33a468b14f43cbe41a3ee7)))))
(br 92
(br 81
(br 156
(br 94
(k2 7 14 0x11ac6f70dee50eeb73fceb202e70a088d26ef0fe688d15bb161fe4a6191b478ec97a3d0b1dd1f18a8fc8dee23dca738777588ad05df5b2ca72a3a888f762a0a779947788573a46439c24c5ca45d8a639fe3acc57b87f42d1e45d258d94c39e167f9c256de6689d683)
(k2 8 20 0x5c58a52a93054652125b1114a82cf427b0572a144b54b250a0a9a5b9354a62c55051e90e50a9a0e85a3a8ca488ba72a7a081949750a4f54170bd41f629bfd0e3b92d3a85d418c577ad4459c258902116853a8c258d0b46ce1454e75dcff8b9a231475618a0a3c7f20c933145d2154a18a52a3ce545e0a39d6b1d0ef5a8ba628b51de5aa2f29142f50b593a367ac14ea0e75ac74d214cef3dceb12d05246224182d6e30531c8f7286358c341fd4a618f63487f4150220442d1e63cb44d3a87acb6da4b4ee08f294ba26bd52511f1594848902751361a2d50570861a3e7a77a542158e3ec5318c7130ca547896a3d6f0dec724c2f7f8c324c763d863cfc52a3d273dd0623e3e11f053fcc37385710f0b24c8f49cf747c7b31cee126528dc7f93c29a1c8512cfe2d5172c5de1dd3f08c3b57d2f47d6e9d))
(br 142
(k2 8 16 0xa99ca12611893479842f8ddbc8fadeb1a6eb989e8314c29ef342d6c9f8bd294c52d48da14e5b793f41c2c214efb7c8c53d6e7f94f3fe7e3f877738b58894146c8dc94d158c81478e9a28ff47b94b740413c8fa7b9c8b18441682f5126b514f73b465a3a472bfcb784d2c394e99688f8d98e79a421bd2522cb57b85f2f47d31d06738a0a3cc77f8856188f77aa453cc7749de2ddee56e5e25af53ce3e56d2631dff2724e6190917cd149d1730c8e7096b15)
(br 134
(k2 6 13 0xac9c2a6a374b4152d1a34b3dd173ed09b1a44a2dfc1ff4b3ad05425cb811f62990aad8c28fe4c43c9c1e6423089e3950a93a0c429c315)
(k2 8 18 0x7acb511455252c4a52d42f8e9315233fe02282c54b4ba5063e10b9fc05494a51e1868f9e821f0b014ec149f9fd4f17d1f808ea479fea29de0ef309d67fc0480aa44f3dd279685bbae2a70af447bec2832d80a4a8a91f7aafe830c720cde17e9e97a3e279f629a877f9ea4e87aa4cf747c853b8839e88aa135b7783de4b3f46497c5497c7c49c251e13fad95b8fd04572c56ef327a5b925a5a6e85303195e8bd3aa8a9681e9c25b8eb4ba68bd215414089e9195e8c7909ce5bd2c9e1bcfb424e7495625152d4252139c27adc85528a2a5b193d531b78279f73f14f45d1f4f49ea4a0274cb49ec648548e0a4651b10e10d6e47c1482a9482a62e13d423d7b25548e117a98a6e1febd97a3c43adc4bc8e7d90f2d09ed054d70af696a0a84934384be385fe26b1c47a262ae5))))
(br 91
(br 78
(k2 7 17 0x16f22cae4f3d9ee1f857378ee530de97c2c37c7c45b3c80922430764592c21d0f298533e8531f9293785356c6fa0a561d9cc4590e631163bc5c3984e54b399d63bc94b99d6808ef1707a279f48ba569f8fcb99eca6395168190a7f1eec308e916e5a0a5a46ca7a2d4b47c8f9f447ce72b8290588853474233ad137a88b8687a9d5011a4eb39cf321a7d20aa544445af4759ece59287540d01414733ad868f)
(br 82
(k2 8 19 0x22e1e7294c8528443ce574a1c3aa243b4ac849cd097287392909878261085e424ea43e9e1cda2212e5298e53d8d1184a99c86d2158626f0f3947f45a3c0b2f546d034550947a1e2588f728f5468469f46517d132c45d285d211b053a4a173c749b91e17a3e43bcc4748ec5c95c25d2474a1798f342ce55054d8acacf342d0f5054540cd5468f35ea5a9291d8c89eba5655b5455352d494bd40d1594846bcc7f8288d425191b47f30c8b7b8f37088f1fca117ca91871f7a8e51d4e9425ce83)
(k2 8 18 0x5051107b97ce941a35311d26aa1c82a2448af41ec911cc83829f42f91f41bd43d90ee50eb9783e198a29f9066790e14c7e37a2c3dcfa4720c5322cf753d7a1c90a6791246845a260a22cf7494896a841682d5494e13088d7a9a28f11a125729d2809d49123c5d2050d8e883489d6435d2c33044d186651228d0c37aaa42189a2ad048fc5c8ba9632a827f1d640d86856a94d476121063a89e7f1446a9ec41914470f6851aa771743ba3487204fa0fa8e8da42a2e3fb948f152c370a841b4a7c5d063b90245daa618833e91ab1)))
(br 93
(k2 8 20 0x7d0eae5509ea34a0a3e8186f53aa84874aa221ec876aa3c41942e71ca859d27a87b6a8d23f94c20542ef093739deb50a9479ce298fe77a34829ca7a9de73906671de869d27ab3c2f843a0a7d4b51d494c345dce8aa127a8e9678cf4584258a749ea8e9fc254fe9339dde1de8a9d24aa1642a0a679ea7f3948329817e3b7356c3b79a9452845a3a49a95de7391a14daa39d06799cab10ef11d77a3477a0447bccb150a226783d586a1425414451d748936aa0a2056a0ea8f7290e77)
(br 90
(k2 6 15 0x142fb3cc37a759e1da4c9194c679dc438ee29b9c4759e7990643bfc3ed3a7f0f2ef1e6338677d9ea17d0a484fecf15c874b5263d8a6779cea5)
(br 97
(k2 8 26 0x9d434274ae96a5e6a9d483255ea3392b828b7c161e1054ecad3920dd63aca140d224ad39ad89cbad05476168f10e29aa41cc47ede3d6725ea3d034e8be338ee549ab0125e95bec1ea9d1651e2b8be3b9f6489d633a024a952ff04aa84812350547b1c2751e7598e8b04161e9d09d9cbd47ac05254751e8a97a54b84139869aa8e91a80a3d42255ce4598ae905f28454e230f1bd272452310a9d4050e21d0f458eef7045a549d63ac44ac4765a95bd485c148ec0c95bec75a0d1943c7ac248ea1e9cb9c4c63a23b0560a9a46942e9479eea5)
(k2 8 20 0x8bc14fb3fca911d4ec9493bcd15121828f38a90570a94929257ba9ebd0fa86bbc8ea84275f6528c2f50a543d5b2f9374e87d97e2e77a2c2391e7a97a3bc2410a9cb94f5508e5378c28a8ce3f8429ea5f11d0b1ece50bc7f1e6c1528a12f48d418a1488830ad3a17a7a9424197c3d99e9d24a231cb1308550a2c731f6a0a2a72905a787d916a09cc330e6637a88b898733da945048d40c951eccf39a2a89c251e162468e68b11692a8410a8b4e9bc5098450c247f3b85091e3721e8492aa0cbc3ecdd731bd1e8b96273039a951f8b29e5ea0c1be9eab916c581e8ba7420a749624a9be821069d92883819257a8b120e1252c9c1ef633a57762d275c4de8b9eaa90989f54154d274191685a128dab6ff49b1ce708da4f05a9a225e94252aee87))))))
(br 98
(br 81
(k2 8 18 0x6397c2a52e9111c48a3a7d1267dc24eb3dc224952f9fea512e7f08ba16a91197ca507dfe7b88e2b8ff4e9f68710d7b98e5294c75ae6877f8877b87723865298f73f8e51d875bdce2425271ef1d2958e1d6974a8877e890bfd277d85f294eb3ec3b27447424ff79af42a4232f876b98a97d8a521c8e29b0c05f9b8e27dbfc9d4955b3cc4743ad48e97a7b82f51a0ed271d56cfe17aff7987d4b9ea3fd39438ff6087fa5a9890e84af4f58089d2f43b3fd223fd4a1bc3b54bbc54854d05d60fb4f7f8ea475921a2a95281bd265290eeb92901494f7504d15e8652f51629f2f3fceb21cf346e122f5868f)
(br 93
(k2 8 19 0x950734ca7a8e8a6488c27a916265a292a3c29b9c7725cc30770e69311c8b25c5f778ff738851dd86028a34f3849ea298c2734948b2267c90ac30ea550ea91478f923c77154ef1fd02092bbce54788e619cc61a2c9739d32a100eaf3359f2ff17c9130c47c4d0f2d4e75492e3ba1c08e7fa64731245d3ccd61acf6ef21cfe1fcbe21c6b2542ebbc43a347790e990c27b3e835a1cae0d6870ec4723e43b9c73338ef21d134593d1f487498b097c6b2b6d50d78d3fc77d2d2e13d448e640bbc778fa8d2445f1de8b28464a54a6a5)
(br 90
(k2 4 9 0x39e1ea1274e919cff1cc7b22c77)
(br 59
(k2 0 0 0x0)
(br 84
(k2 8 22 0x4fd12358e26b439a23e86b7d8717786b1d8a51a8811f86b2487f93a7d21d329724a851a28f047b244c8de2f3ec6a9d47d91c37bbc5705fad90c219ac529652e7309923c9106f478d64c9f43ab441d8d659095979df4b30c254d6fb4ba4a2f9ec584b0b447f9de991643dbed171f6c323c479bc4798d2e6704e9ad390d6650ec2f9742c8d673117264d6ef075276c2471aa890c3388b2a115b2f90c1a2751ccbf4b4b92a47a4c3e51e798dea28f67fa4e8992e1f5d27d94f7ab1c43893345411f4673a4991ec7323c498bc49b0c47c2d2e23b9c355eec1886476163188f359258f9de531390cf1d0df0144c6b0ce173bc2f94a590d62c9d52e30c2344d6f42dce7d8a68b)
(k2 7 17 0x399866a97c2cbbc2d30a722b8ea2c2ff2c93a6b0ef1a329354ff359f709139338ea3ea3a489866512a2552b6091632d2c17dfa77a852e2993d2129135b0617a16c3256c16544552546d0b6198284d848ed2c61a34adc7cf3478688fa7db04ef4246530c894949523d264e48f1fd09117151f30311efd0c6458d6f71ec3ccd64aa4d2723a973fcfb3d58ea5))))))
(br 104
(br 91
(k2 8 17 0x47496a1a4886321dfa8ebe47cc0c7cc0486aaa5aba48ebcc4752279a12bd1622856a39a0a5ebdc5bdf2a120ce91f4757e982489467391b54a3a8ab0c2069af954d1d1f31b5091e235522a4ea3e50a11f1b584818287ca848d4b88fd342ec9128c49a6c6c46d14f329b230de47d0496a049089a8d91f054c83e485234bea11d505868832052556d1320d8d5f451429f2a147491264a994bd447d42938e6a120e4f1d0c37d24a418bf4d28e520ae831ce6e14729b6817d3751507274097a1372fa0d1a4dc4dd2e5f1cd1f1fd2b43cfa4dd151cd124a48343c81a98a11ac8928e3612b2fa4a7994d41bd43a4eb1d0f31fe3a8d2f51ea5)
(br 90
(k2 5 13 0x1cf1d7594a79a8c5f44c733d45da1c8312a50952ff10ef7)
(br 93
(k2 6 18 0x8fa568dbd52a42839bd52744dde3d5223d4fa3d63a23cfd4ba844b823d1a3ebbc7ea5d4249de6ff455051fe3fd3274922a90ff82a1c7a96247c344b932bd)
(k2 8 26 0x4742050146dd62063a2b88148af45e9ce3f8e30d0653e9d68a92a8f17b053d4778c115d1e7ba0a15c418ca40b045ec14ff0bd4a5067f5343066e0ca3c479b482bdc8d4b84baf50523c750c17f91e7c9df1d11f2b43cfa0f98e97a9723c4bc15260978aaf4e93e47fc150e1071530487929eaa517a891015ea1a7c9ea7ea74a912a4ba5af51ea6d1f50f12e831069c97d0311ee91eb051eaff12d47be44b60ae74940ed1f20ce94251e23cbe28dce35c747aa0a8d0e78aaf54a2548f378948ea4cbd4bd4e8238f697214a3126fb12e9bba43799d522a49d23d0e4e49d28deec30165f2758fe749e6a53be3a4292a7e93a5490e2761aa103ae5a84842a461abd4145e9df2713a3298682c7461bf546469ea7717a22a2f61a7ea0c953cc5ec752e1a5de25c952148d1f4ce1a4fe1ce7d30d09518834754ab1))))
(br 80
(br 122
(br 91
(br 65
(k2 7 21 0x751863547d3ad3ee213c7461145830c6f92268727f25384a7bcc42d4f61ca44fd02b52569495baaa8a968adcb42fd042f85945a59e71f29a94a3f5f05f8f9ef0318e3e8c786922518b540b3c95a7e8fa6e184539296b819328f0a59f50931a9e4247d3a87530909469091f4e65a9327f)
(k2 8 25 0x2264c92c3986c633f857732278f226b5aa65709f5b0fecf0fe870731c4cf0bba7c4cfe93ade7708993e9eaf87f9f92597922172577f019a46775cd130d72b3fa7f010e61f0439ae9e38a5e93a562f0428e63d976add3da33f946618af1f028902529ac35aec9298cafa7f133f92e3f19e3ba5e2309e9791c1c32342d3f3ad2b3f99e1fd464fc7f48d0e1ed254ae5e31d2f2a52721c7753e265310e679325a9862b8c6398ef370d53086ac951f808c31cee630cf6849014c94f30cbb2662647d1d3cca68f26e48daa86896b56163550b929e61d48723cd54945d94925122429e64394a7d1b43e922429750d7c875408bb1e6875a891a367d434979d529294b570825d0342a5ec31cc7f0ff251dc42a3c44e4a3e9aa3fab67b1ca531463da441d5868105d3ead63a2447530c8f28c873e4cf3cd1a5f))
(k2 8 22 0xf60ff43be4813dcef51a3a4c9553bc933bad4c925c31c498fa5f14c4a4be87097639271d0c785bfc439ad528f8eec323c06d3a90a2564a44e3a15d068f1e44295f0e9791e31a064a8e61d6b649a5c4bbdc991ee499ec41ae28b619de4399ea519e28d0e7f19e0ef529fdfe3291a33cf64a68a3fd263b913458cf1d48d868a098685a4eff1fe3d9868b29e7f99461c3477c24358ca41a652e132ff8d84a49761a5461a148d12a994248b2451e3fc27234abbbc779dd2349ce6bb))
(br 128
(k2 5 17 0x30d1d3bc8b21c9325ca0a552d31c9d16ee533cc91aac116ea3494a9)
(br 116
(k2 8 22 0xa55352d0759f5175b9216192189b5496a12b109b2912d2d5aa5d05bc25ca8ca526d0b7485ca61a7a96a346aa745d823d4a5bca513103656190e295222dcbb84840a52c323e9a425452dd13638bb2ddca28aa560bf46184bd2b093945f2d484c5d0b22eeb4a56230d0e30daa1aac33ad09305230d14ad552a5c533ac75565296aa448fa3c4b9856e2dcb1848a54985b92ec323d41548418bda0d4a48891a7adc7b24c8f72841b0d0a16ec74dd1a11ea54590931d9e31d095188badc8b33cc386853244b144d3a14a39b952944c9130d7621261b0a9091b3e929a088a8ba95820fab130ca32445156eb8a94a6b06bb14b29031a4b05fb1d)
(k2 7 26 0x2d4e11025a9324793a4b90e2d58223a3fad48f25c9d50529325263251a2364bd4f52d6f8491b7f90fad8ff2f8c98992ebb21dfaef10d4951d7c9c264b3cc331c16aff1dc932549d44cfa759c24b9863f58eb107f7eaaa8caed172c41fdfac912e5f212f912e9312e9922c8ead48eb3c24cff2521c8f7798e3f58670a944b94a4799243b943f4c3324b15292690a3a8c9ca8696ad516a7298e70aa4b7))))
(br 119
(k2 7 19 0x424bd14c7d20c1fcfac156c2f502911228bb3d4623c5e88a7ea6e9724c8ab3c5ec954a1f4eb43491264b53e4e2244b54387cb3dea16abd495294e9aa17b093fd131f4eb2d56216297305922d55214b52bf42c52f151cd25264295318aa4a5ea26949fc7fad424aa53f88e738935ac6c89a3667bd44bc344b9dca923d7695)
(k2 8 26 0x129025cde978971fb0c4bc25fab124c4bb9c58b3c20582a3080922a34fd867599f0516299063a5d867399e58aa428a48926c744ceb4e52d45562e5186f5061a5d2739c83304619f4eb1fd6267a0b0d08325c5f58a2624586529ce4c8fed51469d18687061a560a09cca6defd3d51d27b3735941178914ac5a4ae168fb0c8ea7b0910548d3430d828d0a2933948e982a5a3e8da12a308161a567d52884a959e425323f58e474a34353a474f554824662528a560c744eca51f2630f1054e94a2a4a24089d37905468a56086f4389d7ad04235523b9225299f131d6469ea6111da49ce899e7090712965272a5a8fa223d62a506129902ccf51f52a023a91ac35ba3cb50fd3551d2c4f5a79062c612bc909a08a5424993552e1dca520cf5354992a586295125b96abb))))))))))
(br 115
(br 93
(br 92
(br 67
(k2 8 18 0x52a033d3143953d52db49ed646ac2418ab547e7a91c443567a84a068d13d62ca4314d51fdd29492a52a32419ca8091b2d0b51e48d354ad88a5acd1aa818f22b6524191a4edfe59c34859aa818fe38a5262c9448d1a0b251652a748d2d2633913e53c36862468d1796614e5123552234b31671123891c442cca52510cbe2ccdf09f4327d0f17d238c88ccfc7746e1622285cfc6fca5034ec9dc3d251528ca17231525f41bb49fa4296cfd1f59ce3a2af6516b650eae47e9647d3f9d89dcfdca0a59f97ec614f212d491668a738dfe14ee32cd3e4ee1f05)
(br 79
(k2 8 19 0x4b519514258cea1a06519fd092d4a31f4b12248d38884b8ec62183894ce614dbe232d52c51d1f489598b52fcec50e5a95c44ed0be91896d7d6548e9e3567640e4a1bf1117ced7590d3b4eb294b149616445fe5c4a1886a5ad4df4943d9fe3bd3c7fc2451656a59cc848cf3b2771f8e9d44b4a762a165481f4c53da04b19fc62a54b32730b081bcc856a928b33c93b8c8548feb5184ed2730b28321494a72ccc1508ed50d1b05)
(br 63
(k2 8 20 0x2bf2b52c71cec51e4c97c0c8da07172e262c8c9dbbc5f46d035a8fa8b8ee518969dd4a17d624752d4e5de1ddd620475a9435544b1286120aa63224850cca3538509ec31a9c5392c509cc1ed4276a4c4aa8c9685a84a94b1146ef178a1a55513b458a4c60a8458a8c3ba9ca941d8c2c4be409434154a0bea51d9c60931b9dce351943505174182d4ce9328d52146754a4a51270545c73142e3286832985090572a1285538a521a2ea8d1206325a9cff1a4730b49320aa52c4a920ab51627514e7d46c84474c54a542669da1d5063e8ed548a35396a6a8a31ed1235522710a1ad6deb19064ace61cf1652f3e8f91f75afe58e7e414ed2f851ad5fe92c2c07e811d4a639942258a5428a7488d2468758a2a51a4754182248d53d0c8328cc617cf614d62df)
(k2 8 25 0x37c7e3da0d0338c6f89ea306fbad4e0f11c7594e53106230eb3b95c9192c11aa728c7b15ceb6f89e6307b295d646ac6318973f23f3b03b93c638f828dbe778c95213d8a9fb0c6fa9eaf9cc9320a2958a8c8eb0f0ee7690b5298a5488e318772b8a76a87b9f96249a1eb312a106952a446bacc34ec529cce96f9464999c049c5d1a59a323893c631223f2530f3ba772f082a0d1d38ca33948cc34c55389e49a5a23bfc1dc31a354e1187e1d88e278a69d8ae599fe3992633bbc24c7114e913bd0f3b94a4a8e629cc32d4a51ec73629055486341a16246a76f897a4cce5f))))
(br 113
(br 127
(k2 5 13 0x1299fa8296c5438cc484c74978fefd1298aa829c9fb574449dd3d215bd1f)
(br 97
(k2 5 14 0x5f1c56e9094e8acfcb19dc9fa4a8ad7d5745c97c8c539f233c6d1f23e27a1ca790f0f)
(br 102
(k2 7 17 0x2930d94a623be4b094e52d31492a3a8bc651f43c2131da1a532115777a76afc5422b0350cfe53ab72f48c4ed0998a9e94a1e9c90f9194f9790946ef21964afd0a562932908c54f90653917488b529d43052629295a8c98b11)
(br 162
(k2 7 17 0x50d2f3f50d4b6868fc252362c5290e91d3c5f252a4a5e5ec748fa8291a3a978a7c750948d7f47cb1cbc5f17de4ab9cc8d83fa5ea5474a30e69f07f17a9c971066723a5fb189f4251f43cec0bca721c4f25891d5d03a78870788e8bc872f9232469f4242fcfd2f10f1f3bcfa55ce78f07f27ca18494e2f95a22ea52b50d1ccbd1f63a424a7439144b91d4253e398ee4250e9195798acc29e1321)
(k2 8 20 0xb2873f52d8d8f9928bfa7c2e3f92d9f84f9f4a75fe2b3b07ecee37430878da7f051df170fd9dd3c4662a852c29d916ac8fe1ad0a39a9f2f0878dddc9da9e87a4a4ed438d90b2329e20aa7bb9778b8a72f8a79d94a45c2f5252296a829198b8ea1dd6628592a542852a1442d3c5697c98ddcfa46d2339c742cdfa56ac49d91b82a3a91c7c929aa2c73b29f2916b3154549869292d67a1de9d9f4c18e83eb54b54b51d4681c5025988a2cb0a4a9f448c54aa4a40fa718dced7b59c3fdbd8b5dd5b277230fb4f29f0f7e874a06779f44abf425a24b334829cef5a9126a8fd599f446236779068f93ebd9aa33b0f3b398235324fb54c14384767e96cec8edbd0343c9dc6cf927f251f31f21e8dc8d4b09)))))
(br 89
(br 117
(k2 7 17 0x53d0ca1a3294827b1429ce24898b4321aa30f845e96b5a1c6b1d93b33c7c992f4d6528ee1de3223946318833393f49b7c2452e27cbc8692e9dc3c1f435a3271232956a8874ee1a3ba7c8f86a9be9f3150d9d8ee8baae97a567311f4c9da47e1aa0a5292a2f0b043c7daaa29023993f87a5e6f8aea9)
(k2 8 20 0x45c8720c738c8ce2953e4bcec426328ba43432772b09939a9ea188e318e323276539d2c5232a19a41fb3b52c744ed0ea942c4ec9dbf51d45d4347e122b8ee979de6f94f0d1fa10da7bf4a5bbd61466124fd0d4389fb184653ed521c979d8fd434773984f8ef0919dbe7d09729d3b1fa9dac6951fb51494a19faa184a5685ca40737eb7d434bd3f52c871a61231439b7d3f355190f31f18a9f0ac8c91d4a03bb7d3b5293efd1a4874fd1f10ec512352a326acc480a3a27a62629f4aa1f51d4bcc64ed5221e1629c25a76a5c25291cddf4510d399da4358a1cec298879528df1384b538839486e2781b9acca10d40c248353c6b4b884c348129c7337ca52b884ca5390bd41a03454c41cc6ea521b0f3b886c249f13d0e91))
(br 98
(br 97
(k2 7 23 0x12f62d5b2fa1e26a029737c4fd8b4b8ae3badc4b8bc5a8ec4591c509ac1ad32a1a1c3ba44286a140cbe23a4ca292e9512ea52567313f286872fb4623a571b0812550e39aa41123bb7d265312eff0971ac861dcaa8f82fa1a553d881454f20f6a89fb2b53d1f7f8774fcff236364fc50e7f1b1ac7b53d0ea7)
(br 129
(k2 6 10 0x435237786b1b1d0eb8eca64b252fada3890d53b3475a52669f42463b1b15ad50a72f96e3b92e3b13b6aaeea5)
(k2 8 23 0x13e529cc3f8fa668e6158261197c8e93e39917668261192c5293ec59ac2f8cca190c27c8da94fe39846198865b99b3b22c33686630a114d32469224a9526a86652baceb2d4a64f8fa929de238d66f866338863b9165b8c67b22e970e68723695bfc23a5fb984cc04a54144863680e0c7fa541ff832f9c525a5973d189f94dd6306ebad94b8585a9ccff9597317d0b77897a369596a6fdcc47257a356c2fbaec62971b4ad6356d8b3bf261dc1ddbe3e94b1da187fc6c77514a92d4913ad0e93046a94638d91b489d646c632b8cd3ad1d1d875d1455236a518c7d408eb4753b6a89118c853365243a9c29c53c75fa398cd3582fa8a53bf54a14aa756dd20737ea960213e731d8cd1cc8e3345f4391d3b8a7334df21cc723)))
(br 86
(k2 8 17 0x86c6c5f62ceea7c753b1be41a3eeb0ca671d62ba5c758ec40c6f9df1b2949948a9e2f87675a9c20d2328c8b4445ba9e1a4ee3a3d8a352b34759265394a3392e490be66a1a297316fa9e2968a3ae3e8711f48d4a29686296062954e6690e475260df418bf432c49343d031272f5dc49d2c41c7dd6d521a21687d3d2566a3f2902d4bf2b52d3b4b8a743853a1c5e29dbe238d62564ad0b415e49590b6b10b4f2c642e8cb7c7c95ddc4cac506ff)
(br 83
(k2 8 20 0x9194b092444ed4a531d283212870834ed235290e8a8c9096a1a9e9d9f44ed2380a9480a1e12d509148d21a1a0a8ea7e43c6c41bac11f8d8fee9849d6a31225e96a2f90f0d3352913b4aec64ece9c191d106eb52ce9b99632183fdcca6bd8eb28ebe7ebfcb194686a364ed178d86e2a8f284b3446cfa3bd8c5728a66d3c669a466ca484831d8e3694a44b1922bba7681a189dc6d4a4bc534adfeef091a052917ca1c6dd27f9d6c32761d29da128ea0521a291bb787f868a532a5303)
(k2 8 16 0x9758922b13f4ff090714bb0c58b7c58a649f0c3a1ad44c9868710643a625aaa482a32988fd7f865768ed6aa2aa526248a5243c2c58d4618ca32590b58ce6334be14e76498b1c250653e522576327c630a64fa8c51a5dfeef052bbcffa29155e93e6ac0451494a55fa8487fbf53220b0d5a87330d494f45f2b3294adda0857eb0e3a13e8525522474831ff0546c7ea377f23a8dbb4955290d23684a3a914a5da3f52a771226b1638492a831fa5f23686a3aff1fb2514649ad495a5e98a4a90b063b4938da86a51624b8fd418be458b1a97094953f22d453f91b7693ecd7780e71d779ca7cd148d41602a1)))))))
(br 81
(br 97
(k2 8 19 0x53cbd3f1faff37c3bae4538a78c9d27ea3c46d4e47a0633ac63b972ade0caa94e9b16353a46adbec56e7e8db064310d53912b19f65ca4d0d15d435c92f50d1e23c91c180e152b92345c9c5262e475449422328da2e8f0ffa1ae47ea85d23448cae4572246711c3b60c8611f6f1bd360de4dcfdf613a669bc8f13b053f51553ce47cade075749a34348e721c4a91d48d758917dc7c688a78b8d19487729cfa0a71b828d1448d129cfd2851e244b75c88f344a75e8236868f23e9fc64e93f48fb7c4fd4e972dc962e449cbcff3a53f338428eeb90bc5c9bd5b10d1f3a847d0cdf40d371d25a3fdd697a3e3ae2a91925819056f8df7ec044fc7f93aa77da3e6f91ec9)
(br 102
(br 86
(k2 7 19 0x4d9d49b86a2226e2a436a20b67a4f50aa2a4a456324a52577ac47b2228708f9c50b26e227c9deb511598a5a7c8b2c467a929154b49d2147b184b14d93d4b5525092da8b24648c991a4a97a622c6523d93e7cbf4285923a8f71d131649f2a5)
(br 92
(k2 7 17 0x222eb17190c1420d45256227696a92a3208675d8c518284fd8ced1acb44960b7f40c123638297a949db1b092af49145e0a88891a28835b9624b49111f05275da5aa1a8290c55274fb2dcb12f482bb4888b586cb496a0b653a8754148723c9120a894f8fb4853123d1f4651b33ce4769630907b3b4bd32ad22424382905139054485bc146a928918c825a1542445052893b4153e3fc6727d6b1d)
(k2 8 22 0x132769f2831642d11f1718d03689224dac495038d32832451b45c4898c31a3d62a5bbc7c9d67794a54a228292a71a7c1328558a848587f14c39bbc7111d030e67746da21070d4dc5746c9d53adc5890d7189b5aa324a93e7520a7791a52a76949521054492e50e76b516ea927c38a4477a8529688a7318ea4191e2dd371d21a90a3a8ca7e8aa228db244ca7614eb525489285921fcb5a58b14ec9b6f8c9548b13a89b338a74890b2a5a2fb0de37c68a628ca1a94a164ecfe8f9fe37e47552aaef41868a0c970e4ef274611fca74a83792277d55364344a6aa953b4ea1c69129cef47871c34671c719083768ce908ee42e1a47a32d1136759c886a128ab45194c438a3286b8c4ea9c68c863a43419e2a9fbed093f592bd)))
(br 94
(br 117
(k2 7 17 0x47c833fe164754e27ab4568ec6314d1f0bd2f3b94e41a7e37838a17436fb4429c839da16249163a92a8d1066fdec868485a283a18f64b8ce3192b5f22a808625a88ea927256a6c3fadc404fe4f4b74150a175228695a10b0b29c6f9c87f4a885549010fee542d054a50d212ff4dae44a46f3888e29d6e1bc3ebf91f178c61ddbe2de5e47cdfaf936b3)
(br 127
(k2 7 17 0x53c055a53abe9493f9daa6aba174f1d2990a784bbc1f6865394b97aa685a76b90a797a168fadea1de4909deb520a8ca3e8591952d0b8abec41841c35724a97d5388ca7ea752ebe252759baa60ad53c66763ee42df053bee7ea79fabcb8c849d31b)
(br 92
(k2 8 19 0xdf598a64296e318ee18c77b18ce1fcf625994408f23f9be2f0ee3fa549124a6fcfd0e10cfe37e3a3b6ee4043fc1531ab87f848878187f465439d8871be9dcfc2f8f813e7280ac68755d031de9e47d6e832368ea129cbbca7a069da12474f22950e8f041c95311ca41c251d106a73f91e9b16e2de5a0c9ca3f8f47ba5939ab8a5decc28d89e7787d404ef4283aa373938ca78c89b5488fa144295c9d1538ca1cef38c9d9c71b219093a5be6f1ca3e9254ea3a329312c4ea23284a3d4a20c6e40d364b46720c9d8291b4b5193955a53c9ccb51d1850980919424e51dd05272b715a9b139828d52251)
(k2 8 18 0x11e8747c7e9fc97106b737c74aa49283e8fa6c489037191511f05688d1778570ea8f19d3b748b31a28f37c770dc599a29134834a3c6538c81c350156848b8c808e2d13a448ab4fa13f379c63ed04a7a3ca08df4b2032510692c0ca7bbc86ad5365ece310c91c04773bd4f1d2168d8de7789b456968dc2c85c748a9f53b14a872c51e344953f8862951b8f89b5389b40c49607014849fbf43f67f4f27f19136e913b4dd5c81a1c1751f1b718fd475159487791eab92e3fa6c7937d1b40e1b312e23f9364a9667d8b364a3e3f4929153fd4cb1bbcb38092523cb346c9d72864cdfa293d8dc75d309))))
(br 96
(br 117
(k2 6 14 0x3b4ad7289d7692a50d2c3b63a5996e731cb210e71916b0914b56c048b9da928ed88a525aae5caad88a629697294a4a5ba422363247d4a49603390b99ea164aa32aaa4a80c1449b0703)
(br 127
(k2 6 14 0x2e56a7eb0277a2a5316a1be5a439fae3424416728abeca0a2a8f08fab9de719cc1c73f1da5c5be82afaa694a3e77082ae48f3f877508e9468b97288d56a2a454a1255fa5bdde3ecb5264ef21e174b)
(br 92
(k2 7 15 0x16308e9cc9321eaf6f23b3f2b476b950911db68ba814749d4149fcec9196a8a4b64a2af439e8e54755a414a1c75514ece3494b7464ef8d89d476433910e0fe87a187a21c461fcaa474e62cd2d29e59c742cd0f3f3ecb7a3aa7a3e161febe318731bc775b884bb53d778b79dd2c23e3a9296f03)
(k2 8 21 0x45ce342cd111eed4bc1750f410758aa54991c64548d41519478ad38dfa3a4a60fee34dd2a5bcec11e41b447747d4a389125093759823cb2a57189d9488d2948f56c742dc955b62a2cdda294eda195538dde13f8ab8d4b968b59288f8c8a13bd3f2cce37ec240cb8120cad4fd4a12aa54fc8734452ab4b38a847a1677d5f262128dc5676c9ac69fa94b561c52a5c39cc4322945612ed12cca1394ad2784f9c6568eea521cc211ea5604ad21cb33482c8e38492637a5da56048ac6c8495a873e8abc75153f4e558ede27f091cd3b58d8146c9f95a7eaaf151c6ef11b7e9db314885fe3b1b396720737d91777c248eba425ab44ccc484a1c8fcec8fa1643ace9745))))
(k2 8 18 0x3aca9494b726487214b1048add4a428eb2950642d3a4e50e21d3eed11d4ec3452c248d2541f243a832d434eb4f9171d70d3e63a0e71d94ad452842d1e43a868893eb32331d2a48d75ab41671d47cdf4948ecb54a43a9e90c140e6a5a23054653e4e8ed56840a7ced2c61a3b49f415061da56a0e4a5a975254e49d2b4df484ef4650d40d118e91d2952958cb1848ad415220a32d45c8eab48518c9d4448780ae4869c609b71c34435c6ff3952d137255a90d3e5663952216b3d4a5d638c9dc3515234e58e8a125552284b37e8599fa98a24955283e51523d368da33310e381c754f23afd44486834d057928357276df8a8a78d8df1a56d7ea3a52bfc5aa829ea3292a3a8d93aeb568ad45c3ad5b251fea74249d3f602c9)))))
(br 97
(br 111
(k2 8 26 0x314930c521ca12b91d2f87a1d92e379fa50b149520d26a9126771268b16162a3c9d05747926b114a50b04298474be1db14c9495131f4532349543d26b510e0a705628de258f623dd641c7c4dd521b8e95aa26c9a3ebd91658a6c5a8a99ca3a26ca91364096a8691a668934b8e7391531d2269d43c4b96b2b0935495c4c9371f22d8a1523ab15421372d474fd8098226ced5890c9c9124c9226490650a5660a024591e6b08f2c4ae219528f8d64190ebd13a7691a5eab62190f5a8ed588c5528531da835488fa1c674d84e95e3ab905615339a3e3e1b8ce3d93647c733b9975bcd61ad1fc98c19dc86143405d6a7a7e5744d234ad2e4a5131aef6129a1a468b98dc18865892b20cde4ace63d95c77b1875cfca186f19e6e19e2e0af434ba224fea63d9434dcef6344d26b3)
(br 117
(k2 8 19 0x86aaacd2aaa994a5e4e91aed15576a82a128b1d25e8ea952511b090a929caa318ce4c88f1528629d4a608e3010a7469524baf4b515229d0d4287fa9c533d8c6238931bcbe14f193b8776091e47ce62949d33ae429cde978aeb72c68caa6978a7a183e1794321d2f1f8c65b92faf83394f1915d1e119a9a4e1e13d192a4631bc4323d511ce3eb325ea288791e7fd8c95e1d4126e8b14f1b2371f8a941475298c897c051f4765a475514acbd57cff16f94d4ca9c3d458688694a8f11f2f4fd198b92146d430932c8f65b8ea45891438cf3f1428692a538de8f2729fc3e0ac5)
(br 143
(k2 5 14 0x12b4f6a6506a2a4c3d2d2a745237392a7ab67d9353c2b2a0a9f5387abeb9ad67ddbc47e1d2f)
(br 129
(k2 7 19 0x33d4d6b2d65f2665e8bac68d90e9fa4c316de49a2c19d36498be571270f2dc0a597c056345d1db7b064991d2791d8d96f24e9e16249cbd1b4dce60cf5f53e7215f97ae61e8f05f49a1e3790c3165f979f6abaa691936137299f96bcb8938791e970fb25d8b0cc5f0ec7b1ac9b9f897218d3b2463654bd2465e45d538084bc751ea7)
(k2 8 18 0x4db8ce9245625496a6f17d1d2dc3ec9196a629c92929ea654e422c7299584e5c64a65629e43632c6a1e4c9cbec8ba3a7d94e2bdecbe4ad1d10d534e8c615becc94756b1364b6c7431f77b54cb18be93062ca6b62f90c484a9b1cadfe0be8319d1d45a5c20ea62f6a994ed5ce4a1c74ada3a8b4b8ff64a564f14a2c519339fa62a3c399bd2657c863d89345864d7dc65b90e09e5ca4e7e53c6c56c54ec6a70a7b1cacbdbed2e358fd7196f2f16f8da5e9fa02cb966959291662192e95d4c95a5495a849b256c52a64bc4c549731b22d262376f6888b3f52f12f45c044307eca5134b69e970868710f1b282829cdc626d0138cf913d0ad7b435532a6674e52f71bf471e5cb710e470f)))))
(br 91
(br 117
(k2 8 17 0x898d69f91e29e0640ea6ad14c84936274c6899fc8f42c9f26dda1fc7b2f4fa0ff039287f17b0353aa6b9053a9ade85a827310b18d1ec104342d363fad623d13538a744cb53d8a726e062d6a0d4d161f4adc4cc626d0f5fc81cbc6b0c68f14e4a28225f53928e22f9fc9b30e6b22cb542ce6c50bd42d0f0bc4ba168f404b9b79824c8862a66f27d3f3584bcae35d050b6290b92817b3f279326283e3c93a6f23d4eb3)
(br 129
(k2 8 20 0x15c9b25c4e897adf633986e21afe1ccf64b837a6e7e23b3f41b8c22d1ea706a93dc62192e9f2deaf92e2f2de4dc3cbb8b914a318763e9225f0c709b187b6685f9d89797c6329e260782f2845f25853a532f18d1e44cee12d1650d312871d44d25878e21c572bc87118a728688a8985e9291e38d3e58d25afcecb7c8490ddd234191d4bc7191484a5e7125f4b1c7215bc2ac3ce513b1d8b966a7441d4c9dc6c5cc8ce67f)
(br 135
(k2 8 18 0xed530a61d4e7234ad064a5164a4b94d8919cd63275874fe7660cc613b91aa6831ec9b14f561aa4bcec6322c4b26d2fcb9835e89e5714f56d062f0ae276a64788a5c9aa8d80e90b2e17c4c23cd534626c58e64eaee3b83b94afa74a7e50ade834bd4b46c5c9dc37b18ed2e56f1cea6282b99189dc8d5318c29c4d8a7f2cca9a462a6b940447ba4a1166d146c59c8c5cb145ccac5ccc48494c98a6c91c74a99dacd2a69da0ce71f)
(k2 8 24 0x4c529426c6adae66690ba78719d90b9ba0c4247f418bea587197ced4248f10938d312f67ebf82631a56919bd365bce350d5b1ac5f22c4626c7f42c85d2c6325820dc67787e84a6c7b1fc4bb191626e973f2972b29652c97431372317cfa05f418f625d8c6b22d4a4ad2f3bd093987305742d361798aef1ac8f2c631ab59a2528e84326dc6233831fe6226d3b3f1cc106e31fc2fb18d6d2a464ea94689decd9da5c276d1424c53bc4fc74e64ec5fa1884d8c849ad1d50c39a12426eeb1b8c960ff092199a105719fc633d86b458b79cc7f91c6c57c2c6b798e0b434acfec78e38fa7e779294eea691ae41726395916569df13))))
(br 89
(br 117
(br 98
(k2 8 17 0x23a9d474bd92a5a4949da292d3c92d47873275cb0125a47a3aa51254091ec90bd80ae464a3b1935529153338f22f5415b6521e48fa293b9b897175aa29c6f21c8625c793988f4de5a1bd521e51d4b56a54dcb1517a2752925c916fabe4392b1bd3237ea647c9e52e1e47e7647ca7264934792d475aa47e170d0a921cb54994e086934e9220cadf6044f60d15338e61639bb7c4f1cdab50c87dbca74acee232934b854a4c9b47837cfe1705)
(br 133
(k2 6 11 0x11527cd5325131bd4b45ca1acac2a89aa4b5924b6ce33c7c60a72a5aa6344ed378b96a95227d933f416a6b3aa2aba5292a628aa6f7f27ea5ade2792ebd)
(k2 8 20 0x19d1f15c915ec1bd7b832de970c95ae5c338874389f1f19c5ecbce21792e648574e51e608d129cc14f8d14743baf50529d534ec9b6fd0c6485edbc8f4d955688aab453a5bd8223c9b15c6b6256d324c1cb9266310a10a67275366094b2789b1b4671e4b5435be3986b1c52ed504da7cd62b8864708516a9b6a93a6898249ae49c8689834b3249ca44673893a398a726c6b4b855136b9504a713c73244d125dbf510ad4950d689be21505474e54e488ab5821ca8e95ac14e4d114a913089eb956f4e51d45d9221497a3e8f37c9f1bcd51e62a3949db54d13256b5bce625e9db242f18d2e3454f190355dab937a3e4751564887729be544e54792e3454e3448f29d3aa9)))
(br 137
(k2 5 13 0x25c86b954a8662ade358264881ad222466e2b272b94eef60ad4a0ac434d89b49b7d0b)
(br 111
(k2 7 18 0x31497488d24faa2569831d062a04ad2f63a7dc642f5233113a6297a71126a9232d52d446462c54bd4350548952d10ae13a7723c65628c55496349a126aa9450a3e4a89d6294a19d5247c864f8bd3152153ae410149a7e95a529dade8fc75312548eae58a4b8a55aa129b)
(k2 8 20 0x2f6124308d8b0869b11e8e95cefb7b062794f3b8861fb0953909498c6122579dd2c4d8fa3789ba5dec404c99693e8708752d270f03548694c2477a6e7e097e6d0b2babe43a6d8310c4dc7493122a711f3ba5cc4afa7e4749143d092e54313b47e1353326bdaae4b21b16bbade4241f90e4fcfd9f5157747456670abb8d1d52d3b03eae60a7c9325a9da2e5a24ee32346b298c7e1ea2a1215c9b2953b1dee342d9205f09609cc4985bd36629bc4da3c871839fa2e91a76ef2129f8d262a9c2be5c1de5395e7ecb90c62a7e538bc425df57212a5a4c49c3d2e5c809b779bc37c74939f8ee39a5d174dd2f3ed4321cb97194b63))))
(br 83
(br 111
(br 98
(k2 8 18 0x6b10126e429ca2b1348c95a46a59ec9d0f71b12148dd28a9f67e9d68da969da2c919d68dc3435a3a2fcfc9493629a6290a564e63621e86918ef5313e5e9924d94a3d9234c84dc74912f48b9489988c0c4dd114da3a9197a2f6968da564a686af8439d89ba990f6317266a0a40e1abd846a0a64ce4bd12d3b8e9fe33446c750347cba4eca8cdd1b2372b89881a44e946cfd9198c4a5298ed0d5bb192975903a79517f94390937a9b0e4e521ba91d3fd31a5880bfca5c749125303086eb10e2463a2b13c18a5e7e58d534588b5287fc753140ce91924fc850d8d894c0dab3ad2122e2693)
(k2 8 19 0x58b34f2429224e8c95a8b5469263355245898a1ac95051d24cff44d36335aaad4143190319263668d5849034f9153252218cb12449b1190352909499fe41bec235051c4935a95256af6afa3292a2ad115ae91112348548519495094359a14528bac435231b13f09405aa355298e847612d54e5192b4e927c8ec04d19dae46685c98d195045ccad232caa6818a91e49756889ab55340ca94587ec74f613f6690c2159a552747f99a529d68b055668f24e9651f42438a2631c95063f50945592bd))
(br 117
(k2 8 20 0x2e428b348d1c5724c8cd568ad4d92e8310638a066b0835caa481a2c829ec8e8853fa128ed0cad26c6f0fe469371f1377b4193f8190554af45697b531036895ab523254a4c4988d50c82aa4419eca19fe9b09395d4c419fc2a5269f27ead5c8218ed669ca5ea1a84a2a8307c2b25c8b2d6c6d50e55c9aa56b3ec78be37c4c2de7fa0d1d4dc81d4d135e9270104a6a66b21939548df3f0c4911e442abe4f43456ad48f4984326c871bc4bb1840dca808573f3d8934ba3e3f8728e58e91d8290d48a021ec8f4fe7253a1893458914e501474e52d626c5)
(br 129
(k2 8 18 0x13f9f9365f25f7f15ad10e32fb3417e7f01394628be911c61f20c629361fd3d5725e1f8569bcbca9ec503b378ae10cbe41af42f65e634d87b17d4a4a4814888ecbd3f68a5ca79164895a3154a589a266972c78560fa3c899363183ea7dbc6497d9b3f44d2f3186344d8a3147644cd631486bba7618a489acb921c71a788f11ebd24c4353c53cbec517850e7e72af4ad2c42757a6f32506315164f0c5264c9119362f90e5ca7c23672a427b2526b22c89a0c9b0878dd2ca893723b7835936439d9138b85f0e20e2435e9d24f8f64ca6c7e89b3163a477124a61226e86474c6316228bd8c2f9378b07b98a36948c6879f84daf43d98c993447d18aa52c4b533431a4448a2c5cb94132134d9c6c5a76c91368e86e2fa266b9791355d6331431ced1e7f)
(br 75
(k2 7 17 0x14a918be3e890a0dfebd14b212967e918bd4d8c629672abb149f9926aa45130c69f95a5eb342333f4c4bd7ea264894ab11925ea028e917091fe5ea1258a728095a48b448694b8ea4689a5656ad4265132458a4d9066a9625a992e504857b533ee7e8b8cd95a76648934ecc616398ab4d171a2715)
(k2 8 18 0x1fc7fb8d1d0d538cad41b345eb4417ae33a6a668c842f5c6b198c2c6bd419c70920a56a3ab51de931c6298e32d4bd3a51620a8b44d433fcbd688bd17b435c8ef9188d0b2bd2c491394ad31891b19ca3893e43ae48b45427d6acd19ab119aad6a85cb4521318a67f21d532c4ad3346b48c9e3bd271b0354bd319525896a919231b26ccd3faa62a5274b0c671a46c92c6a993b13e528594891d46ae46921c9131859458638f90a7f0b22310e9309c8b27f3348513cd649d4caf88998c7b27c89a1d150c689a445ca27392be7fd4c89a2cfe44d266690c5c9167f846a9d8c24477c74fe66c8e36c5)))))
(br 92
(k2 8 22 0x8190e672468da9621e0623ae39f8439fe867b2063da364b23621e064f0889ee075f03fc95c73b0919ee1e533067fa9ead89b2165369d8343abe9db7c04a19a76d8c3fb56e27512b3fd7ca193c58c87835edbe9d838cff3b1d487274c181a0c1fd3f719064dc142867f48525071304ff2b19b1f23e8f0fe6f8fc6fa0a8fb070b41bac2f9d64744d99c7f3fc81e0d0b3a8819d4eb1685b656eb82842505b2aa6a0bfca940d6357c82bae36932768ea4a38e3682ced534ac9dcdc48637710718df3b3fa6ecb8befe4df1e20b2b55d264ee9e1453b46d054aebe14ce343895c6e9612b82a4d414edd621d058f93b276834855f21c7726c21e46e327b05141a9a7620e4648cbe4d9c71f14b828a28da4e1e20aab90571a3f1b21e1628a9192385b06754f54143d4f46d370a73b21276a1dbe73)
(br 96
(k2 7 18 0x3b4d157d26eb07f424df3986b75a86b511f7f8d64994c85926b9a2c84c8c849d7030ef4aa443ad5a8308720d0539abe9d87fad83b0989520c829070b56ea61cd231190b6fa469d85e7319d4b4fd0f56ca6277231cd1620cc58f84e6a6779cd6b0cceb19d1525c8b20d3f3583fa0e860ee4bae2c518982a3c8285f39a4aa10c57f8b4832547fab55f49822dfa7da122a859629ae06a5)
(br 90
(k2 8 18 0x1cce319c59284779f44d9c543077a859a6b37c4dab45699a7b3ece926e2f85f4155f718a61df239d91d7f88b416a73b2147122c82c3c51276ef37d0b1526f9d4e6216731fc6b22d0e1ad3b4168675b443bc9b2b59a298e27d9d2d50d515f5b676e34d92a2b6867494303075414a93ad4920b0b4947f3bda24a9366aa4c206e320b0f54cdf11d81c35368d9021c7374452340d1d2875b254ef6693a24c8f9271b55d3f1269b1267b09b6fd0c9fa5c3db8dfec5)
(k2 8 20 0x14288b3492c7481a626fa6c25d06ff0ff8abac930de13745b8d231fd3626cf640d0f398e343d1b37c9bc0d256683d936a91ac9da2d4a23e7338dfe1223a90552aa454e0c730ea8ea6c6fa235f49b14444ef1113e95a9913271bfc9290aaca8426e465087e768b4719de5109b56be4aca2256a4628ae277c2c689f271d7d9a339064db34a143ceb25cdf14c8d9cc8cd6cfb3a4ef1ded1119ada2c41a4a50a467d9d27f21e75c7e76b1))))))))))
(br 100
(br 83
(br 75
(br 151
(k2 8 23 0xa293be4d559ac6b0a1abd9264edaa27646ef1676f24e2b1fb4b23b0127e8ec84ff18a4aaeaaaa8c315fe89967150b37798abb1f2c71fa80c0c4257693a2a4252ab68f25693aaa97af324e33a26a5a46518a098694c55179f9234fc6d19e06555134dd414f53f4e6a222ac744d2752ca6c34a0be486cf52384810e2633cfd270cf032126d292792130d7ebd45981be96b33cd1331cbb3e86e28cbe1c30d628a89f4f581849b146b2c4b3489273d51d535f229648a8d432ec7b1f5137f847bd54ae51377a98a7e824cb3a5bd49107e94a54cd186fd0fa66ad61a5281ed8ac352cb540d3a274e172851c64b347891886bdd35371275f2872949d3b0ac27d2c49bcdaaf7)
(br 127
(k2 8 19 0x454e5272fd1fb514259322b6326f21276bb077c25764e9ca7ecac9ba5672a1a8ca2a8e9379892b4de864ad5f7e8f59c915486de3ce774b0a8bf52956c698ea329c8f58a8f59d9197091d7c89dca51d7187f2852b44dca2da5ea7abec55113e4ef4e51d296f51c2df98871ab55b384894acef40411986c51ca3f0cdbda3ac9c4c28dc2569df4b90cfc52c63799c6ad96ab5a3a8aa3343434f531587286e356ec650cf38495bbd94118c6613fada8244b8d835ad4b4ac3b5d94b3cc43296ef1c75b07ebb1fcf541834ab457c99385c67b06c331fc6f033419dd3b31543a98f554d3b1c3431434fe2a86b8c38e8633c25460c638a86338eee320ca31bd2b3f58727)
(br 175
(br 63
(k2 6 12 0xc688a57633cd1541479a2284cec4edea71ca494d3c7a9f212dee5e6722f9faa793b6fc8c096f5b1b171710d7a8b262891335661b4c55284320cfb27)
(k2 8 17 0x27ef54354d52539253154447ac14e30bee5222f720a86c847abcc45d216a8d582aa6638c7b69c70953cdf5253d52c629e4e54861a3d50d404f338cdf8a942f544d234e521524ad0fd94a42c545493a5291a430dad88bbd47aca4fd256f94155b4788098ad538d1531c4a6c69da5691c344a5219ea568a8df8690d378d51ab0d93e44849faa19f28f24294a462193a9f9217285f93a8449df29f91e709e691942b3c38f44ad1784a723d5294ae2a918415f2849466f93898c56023e515405234fdc60df27a793d778f96f83be522fa630d444df7ba549da4e9faaa899397ea02446128b9398a915a087cb5505436421ab3d1ee3cc356d554c71c279c54455ea869aa8f1868696a9d2f662691aa7ea1a829c61c70548dee7294123cd5424ef2c5e719))
(br 55
(k2 8 18 0x14b9b9e690aae94dbd2754c3c8729eb4b2a271c0d634f44ece63a3f6521038ece51952d097b95b52e4223b0389859b95533dce33d50393d3c434e335529166792127b2c6630c69d3dd4b93a2eef1deb1a972b061c852744d2b829c2a0a1242676989058a881bd5193be52106c621b8e32809eeadd4c7bd2c34aa452c826329ead8d284a8c8c92635ae6285c787059d3e32ad9c68f1272b0fdd5a9f1318a8c9eac30b571a524eaab03166519c67f8e8e53d53b24c94c0c80b8e2f3f)
(k2 8 17 0x23d137acfc2fc0ca79fd111ca7ac149f9fb01103a791ee30bea78fe9dbdc17ce340d6b20a7f9f8c7cfe6f7f07ee3e8672ab6899eb6f081c752b7e906a1b7c3dd8a82a027aa07233cca69ea8e89fbd434bbdc21a5c61df238c8ef5e8df17cf523cef54ce3949295048f4a89bbd60637c5f48ce33be0221a9535503888f540dca40c6fa1290a3a6344d5348df23bde6570c57e95a8091527689a633f18f03425294ac3fc8dea40c8aa3d6f4144f7188f798a5a3309485df17)))))
(br 125
(br 81
(br 47
(k2 7 16 0xfd40c1ed52c70c3669fa5518ef71ef0d1fe9e8aa3de1a285fa5490d489293fcce3dd3f46b143151a4352a639fa7915270b940e2e5469427b9263c922b10b51a248e1235c62b9ea23536234f23288d1a61a3fd0e1de6e256522356249ad4264e21c52a349c20f6674fd1a7b8e1254f2bd)
(br 39
(k2 6 18 0x10241985ea812a53626c8d3889b1b89b3b9264785726c82351a49fa1c3855a8924684a4e97a963e676589447097ab313a62a4456dc643a1a9b98e4d909919254e887b9b34426b69f93ac3)
(k2 8 23 0x1ff2748d4b4dc93dbcf30ee93893a1c93bfc93d2d372ff3b245be6310e0ddfe0bcfc26e42686770c67b4edfeada062f0c52b5be43a6c21cc69da4c49caa831376fb0eb787ca5cbc628df31c7c242ff3d4e1334c65a9627f01d9fcd2384661185e0f67f234f96683fcf73f0f87f7a8ff8f8c5489366199c02707924e2254ce2886199d024890659867448f21a4fe8f1435bc1f2761d2162d835ed4b445177f892a3cb187d8b24d4b465879f8a1c54fd31d21b9a461a48f9b937bf9231fea09f29488791d8c9fdcc7fa7f4b18a916f93f81886c9d4b26e5e3fd3f8f95c908e13d487599260498ccf94164f5b40c572b34b24f6301e49cec93bfcb7a6c6a4ed6308cb331e2e1c492a047920c93acc910469b338cd18c31b15153944daf4178ae8aab4a20aaff4bd5b24e6924e672969b47cc30bcf66f)))
(br 129
(k2 7 15 0x48c349d2b4f921af513a86b3448ca44c56a669fa4890d8ab7c106b52449326c9e1b9868112f86aca669caf71ca489fa7aa52618792759a6716a4ea2a4f9227b9ca86b8c4a5ea3f5be71a2a2f5ca7baa426ce3384873d87ba996326cd6658b1318c54e8b5419fc4d9f27ea2a33dea0d6cd26cbe58e123d89f938f98f986c7)
(br 99
(k2 7 14 0x9fb263584619a862b1e66320c9c95193a2b278abfd1744686198f5258833d5223fea620cf766943b98ff4dd2c2447acfc36a545512a2719c4aaa47b464563c93ac3152212f3494330672354d2b4fcf63552529493bf484bd42f5e6e5318fd4fd21424cd37d5335893bd4ad24f25485392a47abf492b7c92af430b950649c4fc94f73d4fd23d8763)
(k2 8 16 0x1e631d8cff2a4c564c34b56c6a583b7e99a0ee1a0ec3ec5acc2bf6f58dec58e464b1628301dacec6e32f6a5c342b21ab52794b4343e127a593c2b9b815aa4b5948c30ad4b2d5236a8814a6c658dc61664b17c87478a591e4f58d2f1b81f24f0d03f48ec67b62c8f1066b16ae318cfef702798d930ce6b0dc7b1fcb1a0d4b7ba7420ea693a8618dfe13e8250c3e9d92719c6b12c9bbd831d0cfe50ee620f564653b2323fca458c542447f19cc69fd043fc44cb0ce7b272f910995aaa9e9257c93d8697133c8c3847f41d4c339063fa6ec624f714849546456df))))
(br 145
(br 123
(k2 7 13 0x11f61c14afa0af52127acbc97ae2a6bf47e94d7aa3e3860a2d59a7f14d7abbc84a4e7099a98b7c7eab48098abd37ccd258be5dede4c71627e6e1bf579d93b8f8e15345f978bcd6d492ce4e27505244c7384a361c74a094170a76989522d63a385465054b7ac756ae1274a32a4913d4778fe63166fdbc91166870c44cd3e5053f52946dbe0ce9f47d2146ca349d873d)
(br 126
(k2 7 18 0xb8c6d0d0d5b19667f5fe36a8abebb27aa910d939e427e6e9dc0c9d1f25c6368bb1e671332f0bd3f8cee10f52f8fe869f24ea8c819c2cf12949d013f9f266a4a9cbbc2049921d034358a4a5de54962434653155adf1beaa9f2c7)
(k2 8 21 0x82c6ccd474c771c05194454b27b2705dbccc7a6c24a32372543421e363355f49cfe2b92746d5249f1e46ccd27b2720b5117693e3c82c845da1d3e14386a7a7f57ede335463cd3d979578fbe47c98a92a7b3924e2b50edf24ee123a6f95266866c6e1a334aac74a53147cb54b1ace4e314cd9c84eb7e4aef062c24f9404a9929be8c9c286c0c18b57b19c21e41fcf25dd3c4319da3655810ce3cd04a7aa486de64e07f9394f62cc55552d2f49541848c54256910d81d5c674a6ea1e6bba07639c84305fb7a9e93abe12d7f2193b599fc2d4bb2cc813f95a8729f032f24e4fe86a025d986818ae9f1273154f6594fb98a79fca659a8e36f5)))
(br 65
(br 129
(k2 7 16 0x1f5315a9298f8febcbd44dd6aa91c6892ab0d284504febb2741c48d28cfd334bb7aa1a4eb1c284cd2758f011c672c641bc7f719e68f9fa679be86af41f29f194df3ca7e7b87ab1cce28dc6454da5287ba7c654fd2937d5223af73d56a495414754b5553aad)
(br 93
(k2 7 18 0x1531542676f50ff272b649ebe8b8ff5495f8993b57e0244e0ae30f5469f2939532b13b8ea5292a56fd50c348feb315f23cfd11ac749c93c34d57ad2d012250d4e50545d13484e571a86a5a9e8f9667ec647eb7c212fd7f909948ff8e909719258692533402425ea19b253d48637d6aef)
(br 81
(k2 7 16 0x1fe89348de40ad4c719ab13f45ab8c8f95258a1a479fa8d1fe589ef1908f71af446a8411ae1174891962a59c045aa742325586a624544e9290d7a90d708f53fd1f4fd3738caa9fb0d1e4d233cfd404f7a1833a351ead)
(k2 8 21 0x3d5fe65434e30769927413e960f527d2d6a12ec61fd1e13c3e1fd9a809c610e9bd2d63334815981f8b537d8cce16a355ea6693c6958c9d5686691a48a964b1de5a8dc5aaccbcc9c20566871aa3d55232ab48661bdc349c24c4cd3fd41385294749d5683bcd2b51b84ebbccd3fd7a2a4ef2f6323fa02df04690dea66a4a1f60a089aa1e4d23c90c3713c7e9f47ea6c58cd2670549bcd26d568514e8674892758c0f26cfe2c61fdfa5487f46bd5622b4cd58ce571892bf4f33fd7a136ad2a425cfc5515a27844348dc7b9fc9d39480af696136a5a4ea92c4d52989bc04f78c87acaccd56d4338d863d4f7067568aa7b93aa91fc3e9feb113ac3066bd0fa6aa4426c7))))
(br 55
(br 81
(br 165
(k2 7 20 0xe13cc72a2ac523cc770dcc72c0c45505b9e8d271e6ad1c35b2025322e97a7682a1280b2c47acc7fa6d1d15acd11e469965698afd09d1cb0d474fd6299a639529111597a4e79a0a8d84161ca0a3e3a5661224c959288d2b51d4dcb32d49bb1462c7e2e256022849147cc52cc7f2049fa3d52f5)
(br 155
(k2 7 16 0x1539cbdeb67a9ee56ac659c9ce315b7bdbc929ea7bab7573348ea4ab49cb3b24efd157b1ab715121494f738c93a4af5242cd456a659a2f3f02fbd4f73f6e6618f52995f6591d72966335c71b131979fa28942948e3aaade54d179f9277ca1b03)
(br 175
(k2 7 16 0x1c727b1bccaaa0a268673c98e47a823dd09416523e5c649c674851947dff5323e4f0d205ea4e95b63af679915719ca494f9454e138d053967e49d1f18cc77f92531d1549dfa4250d7bcec71c5c65823c4e3492a3fdcccb7a8cb61966335c71b)
(k2 8 19 0xf59f9ee71a027cd4c97bcd172a697c0c49ea68c9ff1b2c64951546d19a9a2e49de697a07412ee81ac64e67e599f327505255255138c7bc648ccf48c9ef2f136e5a991b416ae5ee3e494f5798953268d11b39414931529111a8f127aa9c4708d2610e3348a27f2729b2ab030f51c5011fc47acc9baa922cd0ff719e672c64818ceb19e677872a69da0a3dca8bd4e538d039f91d1f27aaa47f8d8a7ced257e93b8b8fd9790308ec15527fcfc81cbc9dbf517b6892ced037089fb8c8d244fd46ce51c2f730c7ba1e32070c567f3b2a4f71eef355c54be43cec76f1e67b0c3a78be43c0c1a8f69dd4c7fc6c43ace8373))))
(br 99
(k2 7 14 0x1f2c33cccd8e97a7e89d928bd308e18a9aa3cc04808c67f08f234e12847f11e810f6a99f552234f244bd41f51a47bd4f23399a729aa4a8fe36ac4929aa798d607d4698c8f1ec6d7a9ee335c6ad1aa49986729e691)
(br 63
(k2 6 14 0x38c635cd4b46c530afc9ce2254cd6a8f610e3dbd696b3142b32f49d14e4e4890ef30b571bdc10c6393a365a92c21d6671a0670b2c142b38da7e819ac7198aff2ae97a969b)
(k2 8 18 0x2b4b54d9e426d8a910cc4312263122c31746d2649314b499524886b818f24ecc649dc666831e6c9f618c3258319867199658a443ead501092931c65a95a469dea598ad5081354d63da3630cc67982349aa486f710318cad206f3279363da74718c62a5865a8c329926335664e896719ecff14ccb0fa6311ac311e61a4e361665499a8fc6c8da3c8d9667d23659cfc61a369dc983196a7d24cb342446b0c54b841f4f6cd0fa61a748d8fa4b2184ab3463234f73849d22ac326cf2262c33d461b1462a4c9b4887b2827d1a4790f6cd22737245632ab3b32c31b0c3853a4bd224fdc64f9418fa6c226639fb16bba2e8fa5eb1a6e4881f730f661937190c548a4e0667))))
(br 155
(br 15
(k2 8 24 0x773dc2b481ad49d468a218e7940cd21dd3231d220d51219cdf1185f408df62877868df29a6c4d95c37d364b033a345edfadf1be77899e67b88127c5f0ae1389f1f9e44f9364f1be77818c73dd866b08a9ac61c6d8e7b9be8f04899cb54facc0d69f13c861d8961b93a8704d9e51a2713c43154451445d2449930c572f83617ccf0be2753f46c9e691032b8ac2c8ae599e42ca3d0e23cc32d4b3265120cca60ae87234690be3b3fc2b86c8930c4314cca09e5aa1d0237d213dcfd40c8713cee13913cbe679222a8a62b9c4df258afa3cf526cc33fccea3)
(br 25
(k2 8 16 0x8193963aae6712635955033dd52679feb798430dee81c8449bdc9b0dc40b1c8f549ff3f08163c5440cf2569c62993659b342f98e3cd2c0ff9fbf552335f21fa79638a97bb7c7b99a63a064d93c27dee6f98f2716352ccb7b9ea296f7584e14fcf56284fbdcb19382d3f4f92a5be1e5363d58e9111ee13d49b37cc346932244ee19c432550230d120b2672a8e14fc9130d264fc672244693c33a3c46a0440954d29f8725737d5726c43484631fa7722a530937ec9c478c26740cf24bc9ca3deea3)
(k2 8 22 0x38d22432d56f3cc0ca6b2049117c9e498c703093218c72704f46cd6319364991e4086ea90869d09f21c0cb154cb3358967fa4e479c61d88f318a665903499037989f4d99c2d4b327d2c469ee709ca0d6a91e435a344b1dc637a8a618de647847bd52646ca7c0d860be7d0d4637187986b1ca589b08c91091869dc7ba7e87296ff2f89fa1c67278771a90221d0d6787cb3d663f44398a618cef5204a5b9438ac55b1cb532f2f93dc70bcd1ea3)))
(k2 8 22 0x7798ea1a567b798f321a7e2ed3e3be363cdee279056f81ed4a48bcc9d4fcfd46ce13dcfe2874f8187997621d0d2bb18799ec434387f40c536592729ecd7ba1c233845ecfe551f9ec5d8a6a90ac1ead53f9c24310e7911b2191e910f63b0f33d4ef205763692c3d95c4393c4097677598439fc5312c7ba98f537d3b4d83853b7fb14694148f2b4b31ff011414751b98a9e21e3e84a0a47e2e204cd92bd43d62e8f9dc7ea4adf087c5bcd463dc5d87f4f8ee7b9321fd22b35bc570e13f976810fe9dac68f1766adcc27a4cb1a86df0817baee6a91e9d9266fd4c7b8f6278ff030f5498c6a19cac70c663bfc479ca809360e13d91e48b14cb2b4b13f5fe3fcca39606395023958e142c718e8f3fd0d27281c7c97a828fa2eb1a3a4fe4b1518b0921b277a87ea4eff6fa8c674b)))))))
(br 89
(br 75
(br 132
(k2 8 19 0xb5799ee919f242b8cb2af477c7495877b8e32989035312b150e39ea9a5ea3a39b9422b312c32d2d4e13ad2a8e8e32929a3e90697db51d4b5655051538c838c89593b223cd96d5162fd08cd84fd479aa8ea2a1f5c70112a255de6596a809d6254e323cf73e67a4f5ca8a9298e9295e8914a5fa4bd326ab144aa567e8ae39a5a72a8435481a691e4a59a10341355fa49d4b9e94189893ca6aa8a823d2b61314a12d49996bd43892a4da4e709c62456d7c9ca4bdfa48d31bf8c52544abde1e25ef55bd0f464e13e59624ef750d7f464fd384e52876d296f520f221ef4b23287a525dced1d297170c193ad2a5d0ddf0d)
(br 97
(k2 6 17 0x3150f4352d4353e4aa1e8e962f716a62bac7c9c68521e7ba5e75b340ae713152671a16d514349a1671d3ca9902429aafd09f3f5ee37b8442cc575a3c3de523f5028291e6acfc23d2996a2a7ba1af5)
(br 139
(k2 6 14 0x454e11e72f474478fed59692d9796fb19465d885cb61a4b62a4fcbb58e52f511580a3ae30b7ac6abac2f544e5a8e8ce90bbc4b5aa9b8ef23ede4bd634652b94896cbd3b4acfe4852d4dea2eb)
(br 90
(k2 7 15 0x5052d8ab54e34146abcc3e8e6e53dc3566293b2a89be419dd6719ee7ca048aca42bbd47a9764d9c6c089a729ef0d0f325af966a0a729ee07f2f2329f3bcf7415d61be260e2cd8689543441145617ae1c3567e979f24086f399374f8fe354eb77870bcdc686893cbdea10e81434e37bdac15dc2439027ca26435417a936435ca26ccd6a8f9394e74f)
(k2 8 16 0x21ae53bc72a1e9b1f3132533f334889f2e31fae11debb296394c5708574399a42bdc7ca26669c67097b0515786a526a9ee48bd54d4a8da4a55a26d7a314733851e4dcd2a99c6758f53adaa254f5285ca4a4f52546938d0e3d50a3546acec573848f136f318a6a8bae31aa7aa1c7086f7a92b290d57a9ca428b2932f44ddca7a9a4479964aa3a6a9e65e982813ed049392f39a828a8c50e7153550575897b8676316f2314e5a7862bad0d53d71385223858223d4189824652c52a4d511ce17a8e13550e99)))))
(br 71
(br 93
(k2 7 21 0x184950cd0f1829f0c2911471725297c24f34a91230962a08cd51a3a3cd224ee2e12b4b7a8b143dd6531475f0373be1283162931173490e48aa41e54b3050146ce34a9523d6be729e643dd615d223bd3e7d0873d483a595236a1e3d52220e261b487758eb20d093e909198ce1b4a91cc8e99)
(br 81
(k2 8 19 0x4b501394f554d4f15e7e859bc37bf45327e92cdc8f92f47cf954cc1cfe4a1c3538a8f986d2c708c542cfd33c67b848fd34299fc7cb8e4b1b12547cdebca36a9a6eb78feeb03e92baccf47d0b378eb52c6e3acc246c6f42c8e47ebe3ac76414e22c71b808cf2df0b9b83fd8de671c5c1bd4fab8ce9f86e4646945cae14f549be3e256823fa0c1624294b4b9292a47d062f60222e835dd2f33c1f3f8eb238f371c24495297ea128faf69c93bb183371843a764dadf3f8a93f9bbec7da7242a8230a9280906f7)
(br 117
(k2 8 20 0x14d25214932a5ca7b8da4c9870f085729bc13c6154a0ca09ca914b42989e488c4418834886f090a621c9e1d9062b8de7910a85909279ee4723647cf27bade369864890acd0a52a49e3c8de66a2e158916187c4295a39525474ad27a5a2160a1952a48b0411c85c9509428934de822170642cf24e49e4e63e4e44d1850647d221869ca123ca4e1e2445e10987a15ee42d5f6ad9760c2f1e51f8a8912b8f747d9a670b7c5e1695a76c185e978614fabe879cc5dd2f5287d54abe1b4a98b90b3a83b1f56218cd54a883295092b87d1091f61e3d1b54b57c3ea0d267f)
(k2 8 21 0x24de677a6e9d9527ed8cfb47c79af67d84c158bd131cd4b0424ceef3e50b39493239fa33b350a39bf439b84339d515414bd0cd77a544fddee3226e530ec13787315866b3d690c2570c2934f47e8cee13966e11c9e0a924cde8599ccd2445713dea3bd0b3e42f3f4f5a588738cf9414fd3941b0bd1f87c6c46c77a1e92b14f52254f5291b588a54990910f299cccd4a8737d8528e64a92266a5f0f0cc833e90f0fe7e3eccd3cd534ed1d425774d81e7f1114394f08ecde9f4b1c4ef3e94b3be1220d49a08a5a0c43934efc990f8d88ea127dd8c14c4abed73a9a869b8ac58df6b9dad1b33812d221ed0e4f58ca94c8978958ca5687bec3152a77c24849ea99109a5c744fa9e8302d4cc6ce611c2963a708a5256122559a47d1d548dcfef7))))
(br 79
(br 113
(k2 6 14 0x14b1b43d975aca19e47ba8d57384c3398d5a08c28e96a1eec34291b9d88548e13810c382a7670a033f10f80aae339ee84a2270a0a51a7ecd14a849de48e1ebb11b3ee76aba1e72a0b15)
(br 106
(k2 7 16 0x49d0524e4f646a1a122ed8a4d9417ebd4499772f1774b1fb0f528fa4393621e1249cde609861fc735a852a1cb53091b43d094283fc9d9a184892d576f907d3f976439f687cfc0e2b521e324ed433f93b9388cc969a4ec9dc3c1f11c6f978c344541af95f1bd361c53224cb52ee0aeb08749cfe8d83fc45d64c8d6ef)
(br 134
(k2 7 24 0x10ba59ccf5097c24e661bdc3f89afb72a4a8287f3e87d7a87d89a7f628389356a4248613532568498e76b6087292b0921ce11cc913c84a9220e2e5254fa7f182430585a9ca7a982929feab2723e3c8797b9cb0f03f9b6aa48ce48781cd224c9f4f7315ca60a7256bf47dc543dce69395a278f78db341f6e12452a256aa3d5ca3d59a2e9ee629fa1eab53ed5aa31094a99a4c8fa829fa525ea3d5cabb)
(br 141
(k2 8 18 0x3f5f309414e128c93bdc8f9eecd10537bac918df0b0de33b0c5a92d11d0b48dea2d63a245fa2d4da1a4e12458a19cfa28ccf1ec873dd9a811094094a425ca7aaec2a627a1c9191923238b59b891976873de821fccf8e87f708e1858e137837c2dd648c6f6195c1f2bb282f787b0eb990f8281f3e64a23af74166ed59057094b85a02a4bdcf51eef95544395cd59ac791f2bb4dca4c947bbbc82a9f0b1eecf9187d42ce1264573790f21ecf21ebb42c9e8c37b92d7ca02414f7a8c8c20a4d3f9bc37c552a73)
(k2 7 20 0xcd0f55a8a366a4b3f1475519a7929a66a12828aa4d0417ac74fd1ea6d0b2fd7aa3a8aa0a929d67799a0537ebdd273ad424da325a90127af53dd054a8fd38a146696a879d67d10a5aa1e48b147e8338fd858fa9699e7324e4e55e0218630f0e7352c575accd2d5ee18a733f61e186f72958333c9315cf9384a37d8574f52d4050b08639bddde384fd9fcdcbb)))))
(br 103
(k2 8 28 0x7099af7272f5454779eb2520b0f10e24af9518a3218929cc9e19aa34088bbf44f10ea2544a3396ae1f2a32b4f39687d9ccb528c997b8431cca53b8f787cdcbb25a8a8b52c2412169ec996a2d6be2d55b2724696a645ace4c3c545ddac51c5dea2ee4a90896bd63a8c8bb3bd572b6221f60a1462c576f52b519425fa30e51c9cfd708a1a163ed3cf34ac66dad23425ee42525878f7246f57dca44a81fe5a951e489668a38e8bb3ea1e28c7f7b8939fe123b83fc25261ee7aa8d0f2ecbd22438a5493438204de95424432c4e628c874c87f494a37087f3ed370d0e13e50951a0a5485ab352a509223953221e020674a4f6952949110cbb778425f287244e1205263e4fd21cb51faa51f3052130116a7e9cae13f84c54a94ad491334735adef1b)
(br 123
(br 51
(k2 6 20 0x1f28724ca9244992a6878fac63d4873f5f627a5e21e1e506de15c96c590977887758fbb5ca43fabe879d71b0ef2b9f337236c3093949dc3152d43a4e5697a3b9ca82a3a61b8c2650e7da1273)
(br 43
(k2 8 25 0x10d53e964bdf6919fd392a44bdf62288e418ee7329f9f1df8f0fa9390e3bdfd6f2127da6f3f0fb52c873f9d651a471f1de2f0fe1fcfa3b87d5298221d524f0877d8fa668e63b9521b21254cfb4a52d20d233f87f669521537da5696a967f398ef1783f9ecb1334ad304a9278a4848a53f87f7d8fb0d87f1ba3e3edcb791f612afb24ca53fae619a6e77dac29e7da54892c4933f9525185e7794c3f9964887f38982568875487f519842547b3f8ba3b91f51927979de5488760d043f8334fe87384f54a95a759262787f5287f3ba5e21cad25512b509ec3)
(br 39
(k2 6 12 0x71a94932b4772250d429cce21cdde0f887249263b83f9cd0639596a11de8da643e5df3714221d0a56952419324988dbf51d658589fc872b61a21e6e65)
(br 35
(k2 6 11 0x61cfb294ef2470910e848fc7dcfc669fe5252a7e849df4f1ca5a9297a90996a3b4130c2a5865292621c85848ee21df70f10e99)
(br 31
(k2 7 18 0xf6873ac3fbbc38c71a1ceb3fa6e86986258c6778ef0f10243986759de8d87c75a9e47d0e778b43d92a8769cfe118663b88a58a168e896619d67799448cfe21586849067da5673094a1e7338cfe4c8d69b9272f)
(br 23
(k2 6 13 0x3f9df2328c7712c3f90c330a38f8e6fb1df8f10f3f12316b1f52d0e3b81e21cfa6193220ca37d8dc138ee8fcbc4a487434fe1cdc621c86618878d91b75896404ef0f)
(k2 8 25 0xfb0271ce12139cd4107c877da367f0feeb264535bcc363d4f4fc23109438f605906d3b1e0b9d609abe0fbbc3dcbc758cc399ac4384e3096aa30c6158fb1778794c1f4bc299dc718e62710f4f0a6332d4fe3583c3e884c3d0e46c731dc1f184b538c4e12f3fc264e1fed64c8996190c1592c42469878d6b7a9e9fa3e719863d9461277199b092053f0a74f16b5f0c6fb3f81f3b871ac68d9027f3aca35bc7763d4f4fc21c85218ee758f70f0881fcd68738ca314c7724c3f87f318ee4987f29c3c5a1c643a36758a6af952219fc9928cca08787a467f264831dc4ab4ec79f44ab0ce617752e12af9f665a9e14d6a7f12c6b3bc40e3c3f9dc43ee63e9de3b9864c9cc1e37)))))))
(k2 8 23 0x1231c648cb5244a533abe23c6d8310c8324c24d274dd8326d7b58cce6f21249509718de10d6b0f2df4b4fc8ba22355263496a84a76eb1233388e9fa4a3ea12418de219ac474a508ed06a60fa8653e77230cc186e66f0e78712252cb44aa4652a773d8d90d419172a63094a4c6129e95745e76425231ba589dae7534f4619f9098893612b3b2a6a152ca966c4ae0cf32249314f9da369faa7a711d8da4679a22a9ddc3e61279a963e646888d287878c53d52f5acd52972542c8dc0484c5ce12968bc45d60dd871ab4149a4a79a969d9bd4f10d37a0c94a768107aa547d37a1437aa6b509537a2491066a5491226ae4995ca0a36bbaa415daaa5296a0cbc87a7650a1c50a9e4ac8e4e7f11b338e699))))))
(br 101
(br 81
(k2 8 18 0xfe15ce37f8b51fdf2468ff37a1caf932a5a4693894bd47ad7d6a16a4a98a7f848e352e2e9709b86a067bad44db052e489c27fcbc38d2e2796a7d9ee62a942f8b54c51717d2e93922529c27faa407397a169749d1b7b9c27fb0c2d4ad294e5314c343c7c7aac49391758a3645e068086e555f23d4a645d8245dca395328490d7b8e1548f349545293e47ac75212631523b1b1eae51eb0324f0910ef70b244a947cc7d6acf15afb709fa7c922728e1629258e90e58886ab5417a8fb236ad528a52c471848e54c895295863f4e346c81295529f16a869024352a46a02629fe21ab57d8a97ea1230d3a212a1589c23fc551faa54c52149c86c54a8b847fa7503404929c27eaeaa8bec52bdd5adf)
(br 75
(k2 8 20 0x61b7d4f314254c37b9ea79ca497b544f18a7bc3c399fa6aabf5305730e1ee30e6ef0fa30cb594af7619de7e9ca739b8f5948c54c87f3bd0f455c625e87b0c996a831652fd6f8c31ae2ea90c36a9c69f1ee1ef014c54a2a5c63dc9e4492a508c5978fe38d3e708a9779e672a750d23a1f31d404fa0a5a09cc8554dfa8a93253c9b1bdaa13670b1475254d54e9033f62e275294551326dbe1bee1869413ccf71ab4b40d1722f0d7aab4979f2849d484bbe623bd0e498ef8e8ef6f90f61931729c682919798e389909938d54551d3cce38189790635a5a958f6939351d7b8f730d1d40d2717c7344c9b9487c9054a24eef1bd4f29f29081b0aa32f2530310b40e5261bddeab5)
(br 79
(k2 7 15 0x26cc52945738c54c0d0f3ead68492624aad718ad37892aa58a40df6672b233962c116203d26b9aa62c47d3d5631b5ad0f298b1508f54187a9fab149d412860640c9a3fdc6609fc0a2a938527414cec311b5289d618a5608e146d5a8685490dfedf)
(k2 8 24 0x43cad0a5608fd294b113a7717d1326dbe2c4f24886f50819d5adf54a4c6f9ed03136a52149b3cc576787e936df37a0633e4e15a58b7cf20ad305be4ea4cce2127db049d2c5ee37d2249cdf3d89b549427310d25f091eafd1f69147484c3c84b7c9b33d62709fc7c9faff1527d90f1bd367fb14a987d33c7317ca514a671bd1346c52b7c86a6d26485fe81ad45a8fe26d2b2b9fc9916ac1314a92845f2b491384a53de1e1fc936f839c3e3609bafc3d271fd233388d93b4da123fb7ce35ec5690d4b3dc77378df24cf616b1b49d9eef14b14b589fdee3dc863dd524d8e65693707356a6ca14348109556a743bd36b5296ff2c77348dbe81a0c678379bead26d4b499137f9273f9322b5ee126df46c73528c150a068707eaa49b43499274a129501086ff1ec5f13287385be87a06c3))))
(br 86
(br 81
(br 111
(k2 7 21 0x9494b318a90e4553618aa2669c24e53afb12aeb27e7fa1b214f420df618a4a75aa29ec64485ff011fe4ec7442e032d40c23dc2f718e7fa6e91927928cf40525534a58e93949e1af92a25499a0be93966e22a5c22a4423163a2a48a495f23857a252e13361afd)
(br 90
(k2 7 18 0xcf3d4871557a9f219f0260bfc7fb847a9277f88e3bd4caac3467a7442dfea9adeafa3e4ebad1b06f93aaea7b8c709eaf70f94d9c68aade38616a1bfd2e1788e419ee8d8ca4ecfc438b246936759e493a362b8f5385fe819ee3fcf57c8e1a98834e841bfdf6554f5868ff718e310aff3ec47274289e48720e7e9f1ee1c4cf1643da5479185ea1edc63dcea3d5262aa9721cc5799f729)
(k2 8 22 0x4a42b8be8fbfc471dc8313670a3e8f0e17fa7d5b13e4bc74ada3ac719e8f1bdc298a3a3393e2388f418f33b88f8098e3854a33e062526f0deadb1c478c42911463aa463a7c23d2a54cdc47c6dea26d2720df23e50f2525e8dbacf71014952753ccd384de7cb8c14a8f7ea02928ff23c6f718fd22a0611eff798bdbf59e3b8a56388314b41a860dab6c71151f11f96a163ca3c9314b1be5a8a8f233b3ca183c9853f41d5c20d8f0306f47c6c777a8429bc4538cf327447a24971dd9a23ce34389347c833fc4575c5c2b9ee8f94a3b85e47c8738c777f81ddc273274c721ae31ea90bfd3e57cff05e7fcfd9a1fec748536454bd31c370ec314e42943486bdc7baa48a86a953e51efb)))
(br 79
(br 57
(k2 8 21 0x7c89e7e9de793fd0b939d61f69a1f6be9d9273aeb61fa7d1bd2638470e0d5f4edde1f51b718857cc9443d1e3082326c92bd4e13e86f8a9fe2d13a0e26121419d1e7d928a49d95f3e87d70842528c2451de214c57087e1f52526dfa1c27d52837cec857a9257c870c943f75d0449dea77a9ecf14a879c27e9ee40dea316428a8e142e4e49dfefb10a4ea1c54d1d709f23fee2af8f754e764ecf74dd2d4851b358f78195311f1d4988ecec7e1f73b49d1b6794d3ae2a1de7eb84ff3e6825051b8585287efd9182cbe5773fc8548d0edf0217c9de3d5f66a92d7f92d75893cdd533fcce385821c61a3fd3a1360611a6b17e363e51b718cf3acf54546795c469ac81b8d0b3cad43d5fa3c9fe938fd3fd8e779c231ce231c639846b4d8219e461385115a820c8d358faaa90d520b46f26cc7478e14e847bd58a99)
(br 65
(k2 8 22 0x4964e7d26cdf3ec99638c77e9215aa2a7900f8f230b3d8e1f9c2851fe37d8f2d1fe5abac2646a98e433acaaa90669e4ff3d485639437587e81cfc37d8ec10758df7f924c7384867191ea79f66d19a254c730503174863fdd69d066a648652a4e7090e759f6f70f210ef933e06ad9c63e5036f8877b885468219be7bd6d523ecff8c89d7091940cff758df2750d2d5824f1aa124d54dcdf24e962b94b4e84315d0b7f89d428992d5c6264df6396297)
(k2 8 17 0xc73ca061858e71c0d0f7d870b8c8a672066f0e381a1e9930438e06b520691d0ceb1ee086c73dc9d818f585ab6405034dcc4f93dc87c7497132ff10ea57190f1c7033dc9770863bed9e7b1c61eb4d132cd132f73fceb1ef5b132970224d91e7f876e133cf69d8cc7b8c73dc7bce51571889234c11b446aa470a7437a5427ad47099a7aa6438df687818990e3a09bc5953cc6ad4b10a2c748d2e0cdd66b07a8f93ed36c70d63e8f6d50f6cf434e1276067783ee066b5acc77b86b54dd618e379626b4b84c20640e3acd23ae13acd67f9de47876a9b7c9da1e23d0337d363ac9e136b59893b26cfa3aee2222ebaf8479392524a8f5547db150d7084eb84e33552e5ad9e26dfa3850d10a8f25cd57a82bb7c451dc7d25d4a93)))
(k2 8 18 0x11b0764339a063bb84f31c22d63af71c33110d34a1c81c4c7ba06f526c24df63b99a9691e24a9b126e17e8fd8e8fd81a323f6023344dc75213fcfd46d0349df21c31d4652d434f97b88fbe53b43b7c455e68189b495c2808cd7c96a2626fa6ca54ece17d8ce7b8f943c3c1be2a7ca9e4b5be718ff86a3a37d15294857e83e845a08c26b0de730fa8322f0b0c5ea0df52bf4fb20d0b3dcf37e90637a5a31a3e3ea367b8a0d8cfb85bd44bc7aa34e6319c641a8689cc479c64379f63eaa46f952418e67d8f78c932cd07d929fa7ba3aa087342ca97a87d4c9ed1e91c7ce3484cf4353f23c81bec14c547cc3cff1f6fd0d67d99e7f9fa3ad3c0faf5a092f2953f929fe60a9e611253aa2694a3a3f54a3e63e85b7c3ee627fa6536c7)))
(br 98
(br 93
(k2 8 22 0x5093243952e51cc530c479184a312b092568fb0d1e264875a8235fe7f528ff338d546d013bce53fd3e47c8fa3cee1f50921ca518c5291f131f2c31c6ef0a947a4d03132b519c770c395a069da229f08f8da5271a8ebe3bd05404ff6f91c14c8f848775188f7988f438873cca53aca3929433cc878b81f499479cc4b10c3f94d9318c660ff734988f28c51c351b05319bfdbf4b2768d9866a91e4edbe718ef3e62643a06356021aa8ec24b55bdd623c731dde70f1097caa29690d6f877409093d4fe1dd0994a020ecdf2389f21e3646dca1ea849aa619be9f4bd6f4a4d6799c723077a84ae3390a435aa30c5f7c8d54c84ab55d6285020ae5f5a8c31adfe1737f9f25f15c9551850546ff7289f2949930c7fbe45f1fe872227d1863dad47fc145ab94a31cb03718618c38ba8c811ec84a654b1f51e97)
(br 97
(k2 8 21 0x309f4951641f52e7c91a4a9cc6a9b427a7e7b5dc4b893829fe8aa120fa977e8a6df47c184848c3612652e28aee8fa028f12a3b926790e34b9f26fa6c7c8da4ba6290a747a9024a93a28c672753713f4f9ac4391c519dc4b7b89f28ce610e9d1ddd613af73d86f27d2671821d0a9f7c8df4d8df46c733ac9d1ec9b7f8398f49b718eeff07aa34643bbdc7b87a5f0f6950f6f91ef2f43c4fcbf0337c7bb844a4be1d9feeb4bad43d8ee518954b93e7d88a7ea442361ac864ebdc6320aeb38c4e99c9308e379cd0e1013ea646f8ce8747c6f0fa5910ea10fd50a149ba44931aa43902238be71a3614526714f87eca51b51891a1c5f3ece319cf627287b7d3613ea37f893be5154b46f26d5728c8aa72f543c49c0c4dc0419dea4dbf421b7c3e5c69d3ac204be3ebdd2ea9)
(br 81
(k2 8 19 0x1c71714c9b08a976827a94a8f1c6a09140de72c5d1e7f9364b93f1d0eb3cc6f479c6969372527a8e91e23dee96a22df1369ea646f89b45c874ed01a094a4764a2864e23dea26d320de8f3d4a6fd13f3de7afb09d125ee1d83bbf5227b90e9295c49294eb07742c6f286532b86f3f87f1dbfc4a93b3490e2ca4a9d6f80eceb4abfc490bc2356c474b875a5d41434fb4d85290e771fc694049b32887385c61fee51c284bcc849fedf1fee3212424df7090e52bdd1ebd1c27589b0c28d2252e1c29714937438972242b92e198debf97c7b23e9b952877f93726f0d32870b7eb60be1b9dd974fceb7b82fb95711be592a470bdc25dca54a768738838e7eff0ee7a93a4d1cae10e2594f89713d829ca8ab844f49d708e6389329f02ecf5c3091c271bdd2a27ce14764ab5)
(k2 7 16 0x7b3e91ea50b43eb7c6f1449da9e6f8d64da449da1c1f45f48c9c3e936fb24e990f71ae6e219262987d3d9366aa362b91ef50733e932ff71bdcf6118389ad2e1ed32358fee113c5f1986b0f703218439ecf72983e89a7f8a634b8c433385110ea9254e139830a65363fc709ccf73bdbe12a7a9fe4d9ec4db7c421bee13d5261cc92a9a7f9ea9e9f4952042129a712069b42ad42993d7a9368e89b929fea1))))
(br 113
(br 93
(k2 8 17 0x2644f91b0111aa30fe631c50d22e4bc644f9327fb0c52c94529f32711d52bbc0d2837f8fa618f6529463fad411b23464f93bd3e3bd065189f8f9fe27d0e1f43ea35275547f28c6319aef1625a9470d0848dd4a5896a6b4b8a54250540c84be44bc9c86bbcc3a1a5408e7f77906639f218ea57289f435fe27e0a5191949d4a89b943e904750fa9507fc9e12cd2447fc3440632c31ca529f286d0c1061a5290aef4152ea1109284e5212a3265394547faa48e234a3395133bc3eaa51547d0657cf98d8a9284ef8786199b434ec7d1849928d2e8f)
(br 97
(k2 7 23 0x7b07b809f70125cbe4bdecfb54a6c54bfc4b90d1b14a730a57fa1e7d0977c93c4a952f71fe66ac4890be7ba4c809fe6a9ee4999c4b9dc4b9bc1f2a54158e8da024052e7f8ce8f042c9c7164c897f91e6389e49af6809f6338977b9368312a4b8be27a3e870a25490e214a982873388a1218a94b9c24c8ce9f04aa1aff50d31414969f441bdc7f8ac9fd5d2e25e1e8d9f6b5)
(br 99
(k2 8 17 0x4eaa4285ca7ca2a828e54aa94212a149dca92ac43e9422c495489c30d0657d92a8f1f47f20cf7549428692ecd08f52a3a4a9c29f12143d2d40d52528fb72a6c09f9ec8f92b35155048acc5130fb2d54a128ec0472a244c4a54d9324488f80a4e8e89b8988926d3a4a8a548880c94a970823dc26f3ec37c9d314743da946524a7713f8ca029b12b0d5190123c7f24d314b44db94e1434953e89fa6c66c048f44d1d49c8ab847d224e524d06bd)
(k2 8 20 0x22e952648ca6c95385fe3e4e62aa9579a06b521b052844352a8f2729d3dc23b014b8ca7b89e928ee44a943fe1a8ea4a8c9ee52ac4424848ee8a9064dad47f91499295054ba027db344aa9ea0a2e7da4a3f9eea92121f2b54da024184cad43f4a9423dd9a2d5fe07384ac497529154949b708455c295264a51dc831c5461c2953de0a1f4b1549129f1171f67fa024562f3f3dd1e3baf445582448c23e9324d92e5095287))))
(br 80
(br 128
(k2 7 23 0x7fa628ba7b1b13f3b1ff414252340dea14a853d63a4b60a3fde66f892bd5f2758ef48cc77eaed37096a4b4d11ecd1ec8519aa325afd25a8d11a42c746198e32d5427e3651cf5eaa90618c3a8aa53f26541425eb53212c1274d5)
(br 122
(br 93
(k2 8 17 0x1e647ac614cee218c61988f519263fd9f4b27c44d250da9914d1e0fa24ce27f28c2fa3d136388f86847d7c7f33dde23c47d7dfe30c8f50d034f91c869f457244c328d8e44c9e434c72f8e61cd0d09dde0fac733d6b18f4130dfe5c4cd215252651e11e53114c74944c97cc307f4c9f4779dd2a3fc3f8be51b1c73ad8a0ca50d55606831174249f86a3632c8c3347d4fcae1fd8e2f93f61abe31d3e30c954793244c993cca330dfe97)
(k2 8 22 0x8f1bc97ad8a91ea5e8197c30d1e532266b187251ec479fc5492e9304a54647aa50d63a544258e7709325d5b6191ef70f794a36870399858621838b0cd60e242b0ca63d9264aa7c30d0325cfd54a72759ca84a6c146469aa42b1c9321c8f25d5272a1218e9f21c8f25ca37ba0cef33c0e68f12e612048312ec31f58e25d9a1ee8da128f20d0a3d87f23c974988b9868f46829a4c83938731ac3f8f9429443f90a610a2cd0fc84a5d0b4f8819fd3649d4d77823cfec7678710be6791e8d22e38994a0984469ca3f8e2fb07ecb5ca750de47b0c396826188a7ca1417d0a2059a7cc9546b1))
(k2 7 18 0x31dca6f99a37dfa70a0aa31fa66a0aa52127099a52bdc60a4c3dcfd60962c33bc8725c66842ac440bbd4931dfa1f61a3f4b17c87ea9458a149113dca4393270a0a415869f051c256263a3270a0a7c9cacf1254a97307f4192239a548d24e1a4964207d3aa35fa424fd7c88da12fd428a493e3bbf5555291b4a5251faf94363abb05460acd05f31e0af720af97d92a72aaaa9)))
(br 79
(k2 7 22 0x1f29524c830fa2a52d929f50948d362c51ea79761365da54a62c4de4cbd44ac644db04126bb3dc971ccd5778c2379326f98e60c34a30739ba7e7f8591ad0d1f4bb24c1270f9b9fe6aa6c49d0c4b52a9389b8690d7b8e24ba0d2312a5da36a192641bd5deb52a6609770118e668f25ab0c63aa28a952fb0935d98689)
(k2 8 29 0x1e5030f63ebf46740c3ed8c3ed44a51fad51872d63aa425d52a312f091bc5192e77152518ca398fe388f2a59028f0fd30d523fa1466a4489234992f613f61a3d2511f095182bc54ca294973f88f39909818fab11fe4fd8672a12b0a6e81a1ab50708e2b556d4681a1c5abacef37cc12f40f6638fa5aa1a8f8ee52871589de9b7a9ee6f90e4991e6097a0b129a3d2911f411335f2f441ad452b342f54a5a91e9737c1fd623992e49c348496a775d93a31df69514b849fa106b52c51b3ddde26cee46e0226d1216af54990e424ef4793a26d5226d82639f6cf)))))))))
(br 90
(br 79
(br 104
(br 130
(k2 8 17 0x2064e1f3379692d7d873748409f5e6534e9a78a6d163a46d2d71a95e74996a2a8ea323ce8a5c492908e3288a2a04f7888836f89bcb5457caa6cd171a8a3288a3b0d2a2b0a8aa697608eaf3712dabd148ea436d1ec93cace6485511ee364b4737491b51692536829f9ee5052d29a8ea5b515d4710ce8525af72a3255245c6a31b40bd493d0545799413ce7e3ddea24f418da2a24b41968f77193f49df61ea46d06c23d4a6bccfb085611c64242ca938d1b43cf607d3dcb379a2a8fd347b4b4fb888f760ae49089ba8b27a6a1a4863a14d79c84adc74dfa0a2a27eb1c85c68f841d45114fc7b4648b47d2ba188b2ec7325cdf9d9513a636ff)
(br 142
(k2 8 23 0xb9a5a436961cca3a9bac205d6cd0ad9c4c128dd63aeca8fa2a66cec232878a30d455d69be0c425d6a514d435d652b7c0b47d0fe9a84ae437a96ff282ba91b3ec6e469ba561f4a2812a4a10ba791518d97c289c4a0bfc40c342e8e2a8ae458a941a8a28da693b4de4af512d1f537288a3145ea529fef91378d9f27fa7687b8c9b94a39a1e26eef3e8be4550f5c937435535f573555fe4fd0f71a3221aa293aaaa0c7321ab34251b4ec59c3c848e649e0d15758f949d09919d41ccb95557d24f537aa3288a12a2976868f57ca96879158db3c07384d6e8a87b169391156e6e759372b7458c873c18b949dea425192cd45a890f8f8972ed215e5413ad392125cd451f7f884cfdc6f3)
(br 124
(k2 7 17 0x2470d42d3b42491a5b4521a7d21b2d5159aa0a62aac445b4fe46a6f612745165a86a168fd34e311f05b3b21a754259a67c6c4352746d315359a9cb144e54593bfc3cd7596a7216a623e8eaa525a14b274eafab6a1a5b98a21e1656c9496a4a49eca2767e436f243545848a6c9d2da8886cb6164363e7f93747c9bc2e36f5)
(br 136
(k2 7 19 0xe64ea4e8c9ee8fd142741f68b6513b8d2ed7996c244eb1475c5492a8a9d98b530a5a05235951fa2b34a694d43ab6b2bbd455853b1de3f0e2b333e5a515615354129dee262f742e4a4563e2751f335e6465f6b925a1715ccb5257b9437da1655dde3dd8a262ef8a9d33710b15aef4dcdf3ee2a79bfc388571d4817ba9a3dd1a3dcdf5c8eb588eb859197f8f78f8eb515d23fdf70d)
(k2 8 16 0xcd3ae2a8d8e61d5fe3fe8a4247d9688ad356d5c5d24e8eb868ffa0ac4918735b5e643a628d11a810fc469f6824c52511b2d434ff9d879ac525437122c6e26792d10d3ea6248e127590d2f9e64dd9a0e7371365a4c636b12e4ffa6bd424e4b4fe7792e5ba8a42d3612b6a82594ff3bd2f3a4fa7187d2f87d3594e42d665c8398ea5d4b6774d8a8399027fa5e3f87a30937429734d2829d1a5ea9897284a5e7fa834d5b5453a565465213cd1a25e90a4a8cd35233cd9aa5)))))
(br 93
(br 145
(k2 8 18 0x6b21ab72a542730e67707c292a186a4a571f23e4e93d4e75b68c5fa28ae38a4ac521a095869564eb08953f8958c98a38a4ab30f98498a819be729da811da4268a7c9d2a71ea77594391aeae828c53d8c5a88f553a823d5be29e7a3d60614305505d21ea9529ce512b0d40ddb1b0e27494ad5093954a91fd0251886a4e84bb4e23cd161465f29dd210eed414670ecf34a859254876fa065045f484a17a8950ce5f7288741495315033b81c662ed3cd1ab91323a986a6a0a46e764ede68e99ae3)
(br 83
(k2 3 3 0x204e34ad4b)
(br 135
(k2 7 23 0xef0ef1df3b8490e66a327593b93acc8eb14c340cf31d279b8c76a4a3e9e63f9d226b54116530a67321c470bf5b2b63b2cde60a6e93171d4952103c4749ca6438531dab621d66f3a58e995893758e92cceb3b8e92ce1a3a636205be46d86818f3719113cd1d102b338ddeb9)
(br 75
(k2 6 16 0x1fe7798aa10ed6d524629de950be2f0ef7f9c4255de50a0462a1a749dc6b0fa424e5868a1668d2b3093bcdde358ee59bd4204be509dea48ee388cd598ffa79194ab8c1c632d5)
(br 165
(k2 7 18 0xff15c5f0a614cae2f84e62a4c1c4fe3b16638ac62fe4c8b049b14be49cba3da4cdf5c8f3b187612ae98d81f4875c92a5f1fd46146b946ce21d2b1a37273b94d3a49586885a826f9cabbabe1c5e61265f1d9d6b9a18748ba3a8e2531e6c512677508933cc8d1ddaa24c873b4cd1a4df46c6abe450a942e64ee93ac5cc3566470fe14679ae47994695284b3238beef0932dcbe73)
(k2 8 16 0x4c51d29b3f495651e68892b3b1427f9c68888dce57227eb990c1446e0a959e68f90592a62aab1492a7698a9ea1a3695da43fd423fd8a888ff8e9663fc761c5aa27f113fd3b1651b42c8dc751f5ca1a23a8b71cb412695284c37f8d63b9193cca942c79bbc7f0fe4a94c36a2c8d5c882ae4ed47485294eb59851265c6234b31f4e36ad042544abbcc530cce2e4b2758923e8763899d660932fae4716a942314cd3acf5354e930d03284d60388db156e132273a5057183fced1b3b462be4d5076d053b8ca5a8d91a14661284f330cb34860a3cdc6b911f1de75a07434fd3b5cc448f5f))))))
(br 159
(br 98
(br 92
(k2 8 17 0x1524ecf540a431d454f540ac296a4a8c9d34d1ea812363a969d28ca4284dc4799cb650cf5f1ee26c8b0fa931ed1f798e93f9bf110f32cc9b0ec7490c7b28cdf88a1c33936498fb3d9113f888a05163f22272a06469c6495ee56dd2396327504aba566499e610dee19d86308f74d9714751533516254b89f521518fb0bea33d4e929a909c553050da11b15416dabe8faa8a628c8a6c562216d909f64a4948d445194171a4e89d728a11028d1f4b89e65926f434863a22279cdd0326eff46452e3a6f2235f4bc7bc14378439b87e7ae1)
(k2 8 22 0x24cf340d532cc9b9c49bc6d02f5125310d63388679cdc79c751b1ed022990e2351b4585f518f746d6616b7b8a7818da7d90e81a9b848ec248783394c931ac433e435c0c7ca2c7cc6d0274b0c408a0a3af54455f3e4d24c86724c5328c1cb6154ce2568713ccd61027d22c822324e59a9c34a55c214c35bcd0e204532348b21c7ca65869d0f93ccd6298f35989517dee3e54e3d6a6cd26c1ea932f9423ea3624dbe42c9a1f58628d0b388fb1bcfe56cf64d89350c9b9b87d1ec9b46c8e24d4eff2428a8ada6f214bdfe41632456763ce4a729257c937989418487b28cf33dce54252526ef98e919474854950912ef94e451c54829fd1b2328b08b8aa6ef309b79c3d0323292bedc2e3))
(br 97
(k2 8 21 0x9b12d063789e26c86338e287b8c8f8ae7197c3b1c6531367fbec7b9f72508b4da16f51c64ba542f886419c63aa04a99c67d9d26b146284a71b0973891b718aa3ae4e0f89746c8609738a04e3708811bdbe1c6716a838bac9e3dd36b30fa4a9067aa74338299f4811c5463c91a0fa1e3ddc624c6f37d6614d0e1266721d36095234a66f21cb343ce326d5f07c86152d528c6713c7d1c503458a9071549168a8139393c8737d06b9)
(br 102
(k2 7 17 0x3e55a75a06b0a0d532551b3cca31427b8e14a8a17695a759ea3d6163b6323ae36b31067b8d64a9464097c6aa9c043adab50b29d0651bfc4c55a909429b1c28c90f7b9aa8e8f382a36255468195ae317182882bce42485ea415da1034d8f879c84c24863a4851da88b89ec213cc7f0e4df50925354a23b6620eaeb41482a8d032cca5bdc7bcdc59b7c41bfc46a96f31530f27676cc622b9)
(br 122
(k2 0 0 0x0)
(br 91
(k2 4 10 0x9b74a068e89b50b55271a4e12b4eb)
(br 96
(k2 7 20 0xeb8e93a829e68d9da74acc439d6ad0e15697c75a0cd51aa43a84498d243bfc4e9fefb2943edaa4695a9b1062f89320c418c33d3b52d4769620ef67f3ce4e2ce3610e7f3861e1fc3e106b31c45f7588124cce3dc9610656bdc670ff393ac33a35360ea49a0e062041d616828aa8ca76799d6833844099c299062c9027f1065f24c40a554620d0b1bc4b26dbe4e5153ac51bb4f340d16b9)
(k2 8 17 0x26cda409368c8f6508fa37cf2832070f1be549bc369025994237cf63e8e456dbe3e8f24707949a3454e0ca718354bdd154188e7191981903938f72988314d1a103439b47924c7b1bcdf4d8df1e48743d664f126b1aa6c0a1e79a4e599d66f99c49d663b5267b9c68189612d067f91147563395154d9fc17ebea89361d5064bf0258c935cceda5818c554b7985f115969c488cc479cbd1b1e71d2c26da192558606414ed56e328b)))))))
(br 82
(k2 8 19 0xfa6f94edf28ea63d66e29e62a28b38c89a3be36cf26cb73546ab8ccd21620a7fb8cef3b4eb3559a276d55b9377a89b335be7d88dacd9ea12165b93649d4ee912d46d3d3ecff354794754292b041e667408ed508a12e882a9a92a328ab3e4237c9298851a08f622a84bcd414b53d4c48ea627294442503251ca29d0250c648aa128714d97a3ac694da083b49676496461086d2a8fc21cf340a2a84a62ed6a890b544145493c15d21525f1dd460b284c9c46c84b6c748fc6476cc476bec17d1b1522b0b1da8f9fc3bbbcb8a9236a429b11d2393d36a5a4746a42dda7db9476a0ae923a26a7a92a85822428ca2ac11ecdf535253d5c2b9)
(br 60
(br 102
(k2 7 20 0x23271a0a84a8450a1a7d142e110d77a04709c6953e44150d50d4511115265de958f7310f69b9067fa9c8c8851747b50a62888e13acf34a83ec35f2b31664daa25460a7992a2a32d435420e71b4366226f4d216aaf51ef115f61a0eb0a188da4aa9216a9a8aaca2e9ea3fd1b435f2545aa26542ad075434cf084870da513fc953ce22085424685d828c23d4d50fe7b0ff4919cef23502b9)
(br 97
(k2 7 16 0x369da38ba44197476dc48d11a969f45097c40d2b50aa6519ee6a9fefb0d574a6c9d38c71c3c1c54241c74339d63acd5a68d527a1e3ac8e9cce99387319e5a38dee24e714e9371f51d54c7cb549d6facc28d03708eb6a8c13981e1832728d032a88328c47859d238cfb49c819dd1a3dd361364315c7321cb30e6836f870c846d5249d184e2b9)
(br 91
(k2 4 9 0x7bc2481bad053a4c14c527384a7)
(br 103
(k2 7 19 0xfab33b51d27549143092130d1dea721afb2b44e891946b304ead1dce616673274ef2b92733859c9d216f8b33f9162ccad7b883255154088117d4249d4e48ca181bd46fa4ef71fd3b3ecf5418834387f3d87b158838a84b339e611541c451d8183d8ce60c9d2620cbe3b5153cc7755c5f3bc7b3985f30516b9)
(br 83
(k2 0 0 0x0)
(br 80
(k2 6 11 0xae967ba4e4f09a6121a5540c768852505a7d37c829f26ab02569da1aaeb8e8d53b51d1146d43572c1)
(k2 8 22 0x7fa8ae30d5b4e94654552561093309213988d1fca2458b3759277b9bf41242b69de93a32a88241453b476a292a0a486ca496c249e8a4862b110ba418ed868fe3b91a810ff3e511568ed434ef20ae94942a9c42aa55d61ff112c4ed1c4951d4fb264e92ce622b5494953126d198e9197084f76d2d4149521464e95943b50ba0a3a92a1a8cc1413d0626d26459dad51da778e2730e63b936199268d12b13cf71fe9679c451d939278c89a8595a398be4a8e21cc5f469161cd3626c8b278ac1d5da829d279c544450628a76445663de3adf1da4c63a0289a8c92a5b4dab0a4ae120a43622a8a928c8da9290d6a9c3815cb04e3055475113b4399828d222711fd721411091f929dab93a46f4d8eb3585cc44ed2654d1f487255f63b51d7091d719eb03)))))))
(br 38
(br 181
(br 106
(k2 7 17 0x53cbcff60d713bc9dacd531f238a6430cfb411f2ad132ed0eb111664dd343362250a1c56bcc7696e7fa12e91d53643ae61d4763689b2a88b37887618ba308ee22cfa5987d3d87130473444311fd210512faa51a1d4873cd42b9)
(k2 8 19 0x1da9ba5a87ae4f91f2f51ea831f28d1668d93a1ce1e1f49d41b8426df21cd153b5c2455e61cdfe4f5453b4ff464e54950d88b042759e8da644d99e5094eb128a8d4b55a5ca2a7788d74afa42a4a385da509334138cb707393a366f9f24d90e25b11455713e525436122e295a6e87a2b113fcf3395721f2611c573554994dcfb7a8ad0513e8e2729434d242b954439d554522af507329aa64d9c681a8643d168d07172a75c2c50ad0d311228fa7c8ba0d27d28845175725091142870bbcad46ce34c8ff4bc95168e12c3112e5511f30d0a37552470db490d55153a8f538d622229ba54a176b34288732e5371446ba08f92ba1a3a90d4c870ae4733ec83434a6cde1618af94e8f9718eb3dc9d6350f2650d5f57f4ae5e4bc97c3d37a987cb7ceb7f89bb14b320c9d3847bae4fb43e22c3))
(br 170
(k2 8 19 0x39b0c61a22a09f270acc509c2cd0f5869de9b21a669f246a9c335c28d93675ab47098650bfc16a9a9d15ab711aff26d1b3ac712155a2b542214a1598e1928b3868b326d0d3b5f62c5d24e88d4ab047c99ae31114e9f2109c6b954111570db438964f50f534be51a274da2356d3e81cce24eb869a3e4ea2428d3e4952a53238475668a290b7f93b1138e5ac50b3758a1669da719fe29e123ad8630df6285d23355ad5)
(br 192
(k2 8 20 0x1f60ab90b92e942c107b21c8b5cbb460892b84b92a4e67cab42c59e758ea44572305f22873149d093addb0d1273860a759ca928e17a9629d76a82a69f6a2971888a6dc475918e19b86fc35f22bea0c9ceb958eb18235c9d1f484df172f7828b960cb3878834eb0c414c386a7aa6bfc50986b724aa6a2a5360a5484452a508eb4d5c8e1415fe2e4ffa28ff2b5251f5f220b4d494f9424e13d53a3e4a10a3051f29586b144958a7a95a7696e67a6427551709167ba12415864152e81861a0725435f258b8c47dfe97abe928693e61a4361e5890f7191138d711d6ff8c91191886accf51d4ff2660a1167d2a4a12545d5c8508eab976b3461966a2a76759de7fa121f4a15c59a26ccd43dc61eee35b8b737ceb538619f5d222acd568a10e239a2c5f26c4d81c3e8ec459bc3f9745511667222a914d8a9b43ed041098572d5)
(br 106
(k2 7 17 0x99569de2c8da3eb343355aeb30c66acc569672715aff1d6c120659c2498936568fa71bec618fae90e32ccad668e2a70ce7122c39b051a3f9520a2713e9059089b1fe821367f30e221f49b11c5f438c222c7d1fcda5988b3d87f22d053a4ed4845d18542b9)
(br 102
(k2 6 15 0x38495349cd0d264f90d2571324908ab108ae31f2868b4a291154a1a4c9628a9d4629ea5897479ae4445722e542ed1fe4b5c6a296638e92435ea2845a1f57305)
(k2 8 19 0x86acce11cc59bbd37166830c2709629513aad2843d9c2398b37687b8287b4595a4849ec45e61c27346ae4749413e4ed399c2136a17d8a13889b384ed12d533ad5a4e895123c182e732068b1d4a311c5f5c9274247525d313ace15984ec24e13ad06c116682ba4ed3dceb1ce1a3ac762cd0624e737d8a17f8b37a8df4d8b387881a1c43c9c9545446b7d0f22d723853ac3186b70e61c546b192e6f8438a28d3e446df4469a47f9d4993868a3fd15495054b6da29aa0afa536227ca163fe5a739b846a5438c845d0b238642a29f4889d4f524e4adc4e52843faa4709b57229a96a2aa2a227f952735685064f05445755b5311cc93d1497326f537cc292a90cb47cc9492a63034e891c9d4b40d0f42515464a6c84a8c14a8894a2c942669a1da23312a2b8a46b0cb61ac512e87986458977b96e54a06e3))))))
(br 170
(br 16
(k2 8 21 0x1c4e959b0cef3046196675214e6248c37f8f55b9026a8c33890d92a84a68da76a54305d26a8e27aa343892a92a743065a929aa76a1a7abec232e13b4989c3113e5827aa16ad1c259a122b4714e89d4a8ad3d4ed15c9da28ed86881508ef8db3c8796ee31c27a9d6a71f26a8d5408f94a8ea468a1425da464ad70895284759890d204e358b34718711a4e31651a19e9a07a468aa71165254e8e123499248692b88d3fcda3a8f540828e22ff968ff53636425152059a334ad495f2c5)
(k2 8 21 0x713fc9b09b3be22a09daeb136fb282e91362f8f37f9431d0e24a93ae10d24388715ae120c95519032b91621e1e204be28636cf23a819f240df68d9f422c4f4dadc24b0970a05194aa427ca1a98885508a16a9527a8a14c90d38c7d3e5313d4a2142ef26d62474b13547d3d4b728c3e99c990fa690fa7529a338697c9329520834932f9434a13855acd085bad193851b599167aa063ad2a22d368794671b0ca289340c7f22d0f708f96190322dea10372c45213bce94b5252aef51e71d1eac34e897c0d0f2071d25c79b353b30dc607d4bd2c6714c778ee668fa718932fa8cc326dfe14f4f52c7cc7c671f3370ff0f1c68b3fe36c5))
(br 160
(k2 7 19 0x40cf5aa54ada308d2b911a96a544a9b44ac946aa849d0813bd825092aa6bb46aadcf506fae5c2508a14c9c64b5d22e4b326ca24dd0e3b61ec3076b54ba969be428da4a9324e8f55b8d5749041f2e10e68d20d151c2ed6096ead06fa4e8d5c9114ea964b932718977f90f8d8e3234b9204991994d26cf52b5f2c5)
(br 166
(k2 8 20 0x939c29ba36989f34b172ed424fb2230f18a7fa7b213d4486c68da131511b62cac52deeb194b8d91654a064461e75c944458a368b986a2a4ddda989631914353d31889d69d9e6589327c9fe84cb498a7679a3ea1a5a2b65ccb53d4853146d5753ee23e6be4b4f749d1b9b93749efe1076346e564dd3187b342c240a12f31e6872843acc42d145727cb5496a567dafeb18ffa1a361072dcf92da7881bed2d8fabe4de1ec3)
(k2 8 20 0x24b2f16d769c23eeca87a6e7f90bb89f33114b97aa2b4ae27f92f6a962af92f7c8b4cbe6e596334514b4de5eafa56b8d844ba6ea59da7dcf458ceb97b129592fb29fe87ae32d3ccb296592ae2729718caa27a8ff5c61a5c5d272c65255e4ad58492db57d232cd40d2b5a51522b71545313d5c2494f5434cd1eb2d25ac124ad57ccec17275c9d0329638b7c3ac645cb8413ebead18ae54ac6621aeb2ccef1d6b9297035fc59bcc61ba493c7c4ab7d2b4187b52ca755dee18b2d585311074b18a713a52e485314bd7f3ccdf4adf63dd4b20d2750ce9136c525afb29731166419869713b7baae8b9ba1f11))))))))))
(br 83
(br 65
(br 103
(k2 7 16 0x4e5511c5195141307d152741c2875ec0f27ac650e9e89c0ca1dbc425517a95a595e6099f272c9c7087d1d8fa84c9dea8ba868c8708ba34a1d5a21c6946893a1da2076a1a1c7d3ca8c07d4ea8d2993972899fe2199c3d43b93adc9daaea5ac625aee7fa2c2c72746546ef)
(br 94
(k2 7 16 0xfb2cc1f6627f90977cec528743b51259b347fa2cb70fb7f9c2e341422b1177a12709ca718df7d8fb8f8ef1f4fe81c943ea62e35d8bb768ff4b877a8cf2728b37993f7d8fb3bdbe394e38187dbfd17191277793a91a0a819da5b8ff719167dc348ea2a3bd9a5b90d7190d888ef92a06295e682b443ea1a0f2551a67603929485314d90349dc68987fcee1226c694588d4e9095b857354ff2750e4854ae9)
(br 93
(k2 7 18 0xe323a47632143291d25b8fe82a5444ed3e452b545c83f6abad0323aef3b6322a4ef51aaa0e319948a16f8ed9196e810a68fd02295de204ba205fe45d6f4b23e279be528ff050555ca0a08d431ad1f349052e69a09eeb414433e8f50d827669055b86e2dd4a8d17347c3f37e0a948e25b9ec222df3890213d1a5b85713c6b548431787e10c5752dfe11a4f0fcff36857224ff3c88d3fe121e54a87)
(k2 8 18 0x95a7e0fe6292bac46952f71ef4f1fcdf34a0a7990d5c9e6f54150d468b937ceb3bd263acb93d84150d38a3277a047e3fd623a47f4147b11a8520adf23b1552b443ace27b9be799f4888e29b0aa8e9721a4554991d588fa528b13f9372907f45cd210daab7111434f92947fa3486ab494c5505689ca5c8435a2a5ab4f33bdee87384708e21a50e1a55a21dda1be75a1daa114ff354b11bcf610ead2e929958e18e83fcef2b8de3ddaa3da52b10d287142438e25d10ead1f87b9ee0a10d7bbbd034dc651fd295b8449a23f07ea13e48741442b854a1f6b91f563554874c51d38d1acd0d55550e3391a52814a4f235d621dbe4ecced549d0328d723ac234df6aae4671ab5319a6f0cd43bdd0310e94a8c235aa3b27e7b2192719aeb7f866a349b3f94b40d6f1f))))
(br 93
(k2 8 21 0x1f2749cb133acf6a58ae1fca60f7132f52a52ec61a4813ac5315cb99ecb75186a902892556352cbe44cf9718a5252953593f3fd161663fdc64a9131ed02295421ed5b51d7c9da2e32818cc0ce1c8feff348693d882408ff113408577f99a86bbd4b1e67b1de3d9c505102c50967f3e8389f4697a859946ef758811e6f538d03528409a4a52fa5c8707907d1b28e4e218a9038951b91b6291624ef5908375b92e21cb957cc516e939653e6bef5252f30a56aba486a0a7cb8c93c0c5c9da599e63b502748f36a8e9868f58b8ee3a505718a51dc877c86b81dbcfe11653cd538e12ab9fca7c0d392796f3a50d2945cbb4e33e484d7e5e52d03544f38f886a36f54ac46a1ab910a21c845c92a52ba5bf23)
(br 86
(k2 8 23 0xf37fa34d2468f2474c220a8c2b9c4469ac49d0e548e31111a4b0eb4d9eeb71f28b07cbfcf54754621e06359e689887458f75bb2c1a50e37a6ca22ea42548d638a3a3091729043947312896e79a3a21c8246e2621e22ed10e4d9165b90a9493ae111a8ea1a45b8c7f8b789b5421dd6d10a348d0e198ae2590d08d8a952d53851622cce7d8deb920610d7c8ff70a8c6b1f29b438668e88b899236a9c6cd1be10c27a3e1f55211a1d46198ee2596e33b3c0fe5207fa8ebe3323f234a4b71bc46a5ca21bc9779845addc223f234382f355f617cff344cd4a43f978abd2d13679ec26267a434b5063a7c80b33e6e33c61949da0cccf889c228df6066548deff46d0d0663e99434bed8a2a5aa4fd134488d57ccf1bcfb5c8a94b88d1b50d3e4952e5a293)
(br 114
(k2 8 18 0x339d693294a91fd1b2848da1c54a368b1529b07d26c6f718e33289b44887a58afb8c6614725465093fc6722df61f4893552e98a8b4b3ec3ec848492490cdc47dab054647fc6c4db8c43a743ca95d2bd2067586f3f8d6459eab71027088b274b726c79a1c3e50ea32ce6e384f628c6f2cc8b1ee96116712dc6628c51bfce91bcf949837a052e12640c853942519435f607b3e9265ba04459467103f1b1024b21c43a747fa6c26c351ac51361aa9b378be888fe505ea3d64e4de268291347e3a23a7cbd43712cf744e5e2964f25d1f52b2c1eb375554654a0a59a32206cb8d86633a4ecf)
(br 121
(k2 8 20 0x4252e9d9bc5197c3b2424b95c90a1c84b2c5312e516de7b13b4853751a5694a3f570cfb1a0a92aeb3915751c548497a6a8be971aa6b0d63bb1893a58aa3c86b4e8b325d9632ca614c6fbd834b2d7b2f4e3354973d80cef567a5e2f8ff2368c23166204bd166d12594b498566f1a297212c3ac6fb1c28eb8d4727068d0c0b242fba5a2a8b13a0ec51a74274d62310e461469da5821c8d162752e48ccb2dcc533e5247ccf8c8a35c894bd4ed9bc0c474a5658494f232b849b628cb7192f5e92732e3e425a229487204d10de935cbdc11a814dcbd275295bcafa8cdea584ecce6f4ddfe5b85c9026f4a45f52c9e4b92947511495a222a92a5282a6eb917daaeb)
(br 142
(br 51
(k2 7 18 0x414ef126eb1271920a3da343d91a7f3dc46446c16a69d9d68da8ca08f640adeaa8a327a745054675a6c4a5a262929899193be86113195549321566314ff2ce0a2cd3a24daa112cd345c6971f2759f27f89e8b99aa32145f0fc3350b132f4d59f89350dbe0a393bfdc61bc975994597cdc5e87bb85de8da122e5da3bd9e33d964bdc67a9a2345f323)
(k2 8 18 0x299db371d66fa4c4ddd6e114b6facd1b11703166f938cef1669ba0671bdc22dd64d9263d9377fa06719de7ba8c7f0d6598f68193638dee355262a91a8a9e4710fa9b092a911a612124f11ad12849d1a2810a67f519bc33451af5de9baae6f9daa5a0a8188b42555385f23fd09759374a4cb434e37b8cb1c53a970f219a79315ee86879828797c8794d92746d09aa8f9386063dd720f26acedda19eed40ce33bcf9529a289c8c2751b9f842a0566659ee6f8433f897504f625e8637d363ad154587f22ca60cc6fa587f1ea3e66e8c955759ee26e851fc8d3e67e6f1a27b414316aa688f64b9d74b27ea5a6c3d8dc9f9a28b06f759ee4bca54610c3ebdcf91fc8b71824e55b1aeb551f3511eb1b1ea66b446a9be2aa944ea5c294cd8da2c9399f092de7799af744e464b))
(br 149
(k2 7 22 0x358d2469feab9962b9362f8f62990c7b9fc26e467fd2c59cfc52d6727296218fe2b109918b37ba5c08657429963da4c25e7f130d68aa0a21526344be26c93378933da86eb1637a9ee9b8563f9be1ecaf8d66aa4c9b759138289358c4b1af263146f3d4e11c2ed24e7f2c6f93dd660f7637d8b325e863ad37414df3dca64843e5be889ea90a124dd8c5355e46670ce226673acff3bd053d4f73786f25a971b)
(k2 8 17 0x4dddb193154555ce924e76be44a521939217ca3e9d92789a8245bd470a33251461fe7099aa32a22b939722193f459c70526e7688d19a9daf5051fd411eac59f9f7153b529274432e6469f86b9b9365eca64dc5625d2615393a77634a4ff2a69d1273f2762b4dd5baf89dc66862c3630cdf6df1378a9da669fe828d18c8ffa89055c88aa05194147b62bac7a891c64f93d5054a59a2f537758cd2f9235c93748c5f6890533e2637d231da554654b1b))))))))
(br 91
(br 77
(br 135
(k2 6 13 0x3dc7b93779b2c9b9e6ef54c5eba4f340cc348ede92a26a9836c51ee91a070d252430ed274ef3a50d226eb2a737219e75b12532ccd399d31f)
(br 123
(k2 7 14 0x206973ce07194b9036597c2f8cc71a0c71c8d4b1aa2f9c691dbc27f3b2fa5e91a96571c71d2b4d59f9299da5638e46668cba59bc48e3aef0de77a5e72a570d2065199aa58df1f14b629ea1bce27199677a3e9d)
(k2 8 24 0x1071f0d6475467c9949d44cd538c4edc6f308371a0a9bdec6a84cde22c86a5a3f3f26e9d9c63ba3e5f1067315f8fadf5f4dd230fb4b66c3981c918ac729f3871448fb548fe0cde52c52e3e9bb2ec1b36a1a8ccb38cae4747397872a6ee352c4748c9e15f7193c861bd1703074a8e967c8e3798e74f10b2b4e39fa5691b0e38e5e28eb635897b8ca32f86f42e964fc876308fb94e922e06a79da79ac62f8fc948e91ad6f3ccad1ca749e641986e32de61bd4819d241af67a826458fe7e27f6fa586b978a3ad92f106279ca395aa17df33f1ac861866f3a44352d2f32e169719642d132767e07988e7e979b8972789d518a3868d57184342ce638d4b84bbc1bd0b17c4f52cd59f94942e5e0fcef4bc8642c8ec186f3592f25f0b4b86b3cebeeb)))
(br 80
(br 61
(k2 7 18 0x38dea4494a8697c52c3c43c9e8fb0c8d8bc3990a568be6f105169ea810bb828ea368ee409f43990a528ea7f18a658fe9d07aaec4f4746f428858795a3aca417d8a71b8461861c3d031cc7d658cb8286f358fe70a5c2fa261f5763f946cf0e57b9463fa1e13ce64ba1c5da1a619c61f5466a8867090e83)
(br 65
(k2 7 19 0x12b68cdd452ec4b5a267ca439ab42950f95b2c82b8c9392b3ec342ee564bb0c71a1695a1a0d2564b9c677b5484c3ce61ce3e6083f6a85e1ccfe38cef3e8659ccde32cbe38e2643925688e3619c202eaece661ca481187370e6ed0e67d54dea1cc9956d04398da6188a30dc63e8731b47d529aa3b552e9)
(k2 8 21 0x2ff23494bb358ee818967f04f438d6af86621d253d6461ea7f4ad0f3b90f1184d2392321ce90cc4743ce273033528e2e30e7370e314d763b887130e675bbc2edea70a4e7b8872350c1f3f9d63786b898ee818962997c0b2299cc872466b3f94acb21ec30be204c19de2f95c1b39a167b85f1785f428e55d87332cfe32dc6438294fae30cc4b17c93c4c89a2443384228ca873ac7335a5c37872b14e130d1d0e272bd4d1299097187191de65d8ef2ec291c5831d45dba462b94ee112751e47f0c3346828528279a1cbea3)))
(br 86
(k2 7 16 0x21e45bac45b844b33c83344cb0894ebd489aec17677a0ccf1dd0f46ce61accb31470a2d130d6bb176832430d43835a2dd69913a469c2439f4274f52360622d76709ee759ec8b46c7740c4ca0d0f398721ce561d4ae1d4ca445aa1d4fa428f6cd0ef3d5062968343866a0c877ba4e0bf29275e62465f19866bbc5f1ace60ae17a0cbb87873758eb8193718a9d8995b22c6b0c4e53dc9d708799f5c697)
(br 98
(k2 8 20 0x35a46279967f4ad0f0fe398d65310ef309e4721a4d0799d3233fa9623a6e5f0e64390279a24434e2650fe409bc394e6771e63f8ca77a1e14c961c5ca39596394ee8b032c34e9459d40e23d2252d1f4729ec3cce2131ea593987b7b8439cc8643ccb8187b7587b619391ccef1cacb1cb031963fbcc2992d16123718e7274dd1b3dceb35a74086a25f24c9d25f3ac5338d76928de9b8f926509164e1445de0f646a25371c4e309e850deef0d2770fe9d0e277a2cb69d6758e84c9dc8713a3b94c4e9f4469643ba2c88a3a6538dca09e87214ef27470b8c452248b79a8c28cbe1cc4b3bccb1968b1ec653963a1ee5955465224c34e5c61f4e53acef22471e0ce9554ea0f5a1946968fa2597d764bcef958e349c45c4c43394733dceb358659cc3bce6712ed0330e1e97)
(br 101
(k2 8 24 0xfa5722e1e97a168f962679cc4b05299f0f3994c2b8a6f7037419947b9066b03e5f11239a1e6f1127a90c449163ea267f1ea8a8fa71116398e2588fa7b073879dc3990687033e067b9e6a545a1a358e23fa4e4f2168689e218f545a1e3d5ee1eef5268f51ea833f835bd64a1cc28cc46b45d129907343c87bcd1640d0e0fb231c47743e4e1fc9649cd6246e543cf652dee9d0715559a3be1a20cca4ec717ba263454a20d0e1c5861067f9394b20cef1bcf77a83d662aaa1a831bc3b10c4b30cbe3dc93a0cd60e27f4be06134164e641aa27b8f745cc47aa6284b45131ad123bc71a56f73cd5b4bd0349c7b9e677c3c3d506798d6549ee278751d9fcfa97)
(br 78
(k2 2 1 0x4150d)
(br 76
(k2 2 2 0xc320d09)
(br 104
(br 82
(k2 7 17 0x97878ca2ba2c3d1ac39bcc1cd2ee3059458ee8121f3908b8a9d435a1487a1c878ee7b11d4b8fe4590e42a72a31377991a3d48dbbc7b1fce33e63a3a4f93be1e89097399ef2b045b3d094fc7f7a92782905a292d1fdf23cc7f718e328dde205ee4c43ebe61e0fb152350543dd283)
(k2 8 19 0x77a8c66a045751a5286a0c20e1279c743eb8c1167d5196419a84bbcf7519d2719c41023eb3546650a34697c459ac439dc3e99a7790e850f3434ef1237cc25462a516719d27ba242ec475627cc3441a3b290fa449948ea047cce43e9de2fbcd4610644a129683e51576224e2226363b90942a8c4322ce620a20df23e5762591aa343bd4458fa3d90f131e65d89fbccd689a6e398a31cdde17d0219a5710f66a3a691eb0d1eb4f0fe731eaef0573e8574089a368d7091ec849de40a1a749d4969031325240a1a39a1d060f3898ef4fe3a7b9f5c697))
(k2 5 7 0xfe41976a50fa8ea5c6aa3b0908a2ee12a312f0d)))))))))
(br 103
(br 89
(br 63
(k2 8 19 0x4a419cf35199689a04519f432aa48314a931268e8b25d90644ae4066c950f234b5461b866379f64195c9190b0d0372cb35028e9122b9f23a9c2418929952621ccb1c4aa21cf5214cd8685c9d4e115cfa2154aa10439947b519f6378b2408ea879067305c96479284713d838aece14383d90ea91047d1643d9cc712e8f53b61a46c8d86e6752ca33dc33c9c3ee567c8f487246bb1cc66c3cf34088144487435315ea5444d234ecce5193937cea44e561cdca798df4192d23a79bd479e0d051e6f92af392aa7994a4f2f4379ec7aa0a79cac91b964e0f74b20d237b8df7d87b2e5132961e9d)
(br 67
(k2 7 23 0x39a548dbe44b1d484a0cf309939ab425b274ad2c4ca244aaa43995c49c8e7b0678d8ac93152729f29391b49c3c8793c3d4e6a52460ce72a54e62794b0b0769f26755d0b8d90ca10f3948f3279ca868435c8e13963609ea987bdc7a90b4c9e649a3254919769291ece252aec0f57c9565a7092dba8e1b18b2c9dde8a85dbe6363be124360a3d5ca7b9374a47b7990d46c4d295295dddaa3)
(br 59
(k2 6 14 0x836fa263093244d233399ae112689c641ee9d0ac6770a324b2264f2270f1c2731ef0b10a3894abb)
(br 51
(k2 8 21 0x9509d254f6529543912aef12a4e9de7d1024e94652c2c769c4af8de7b0cd23554fb1f52a8e94ae11eaad0f6a912a8da123e912bd12351902750a591aa629636709f687a64254f33e47d2664e26552848957097a52ca42b8e60f53844793a1649dde39a5439a6502133295682ba0473528a29ccc3c9c953b46fc4d3a8303b5522a9ec4118531102e13bd2a2754a8e8eab90893d9de850e1329024a5ea49c93c650f24e87bdd3b3ec8dcb5723d46fb853a93)
(k2 8 24 0x61e4e89a5a8304aa4edf2b90a296f54c92744952529cc49cae170ae54c6c274de271f62b1274194a4abdc46cde6f8dc8170a5a2bb352d7c870bb48e3e4898e86f938f9828e17784195e121c2577284715de64b51712a1cce140912572aea19be2f24e993bdea20dee11ccd2f44e384cd2648527840a7495214fa12a6f2151d2644f1b88920cf73454aa3015d467544d065492a0aea59be89a0d028d8694c9ee3990c54a330f14b66a328487b5c8fa3a94a91aec20cf6398de6b06e93)))))
(br 81
(br 101
(k2 7 16 0x56de5f2939178a92d6fbfd05112ed3dcaaa724c86b559695a21c7649a2e55539414ce15b23b394d4a4a5414f93ebd45e5f28aa0a6f9ee769d43e5eae50e5a5a4e969df091263d4de338d12b8ea4dd1a162f59489bd54ef7f877bfc6724c6e3d50d2f87a9125947c3513c47194850ce859f54b1d)
(br 86
(k2 7 16 0x1cdea6691c4aa6e448758690a26ee1468e18d8932483b2a51513d0e334f93297c1c36d4c6e6798163888ca5d0d7f286952963b0de1f287372fbfc3fdc2142e14748daa87ac7576434bb769557c8e1176521bc67348ff1ff55435432ec22ca4f61852a3c9a283)
(k2 8 20 0x98bb4bd46498be45d9c440bccc1444419398ab844747b20cbe102833343dbccde205c22c44197cf3204472b87117cef438ff1bcea0a1ca5ea7ca0ce1474759c820d624c8e277926f51f576a11553794255c4e43ed547950a0af5224bb3dd063a94c3b23a09da0e96f946c9da8af324f231de53848f32f90981a724747123539252711f2551feae42d271547f8ea0caba46ef12d8eaaa471279b9deb1bccaaac4692943b1246520487535074b12739a1a24e7341a525f106a1a4f030f99491a86aec9ba8a79c15ea0fe235051c446c74529fd0649cbef56f9097bb442f9c2e5)))
(br 73
(br 86
(k2 7 17 0x75398ce7bbbc888d25cc6477a1c8cca43ce227b974e51df1308c95572899deed0ef7fa645d8873be4ea8be43bced1ec8710ef92f8ed2caaa659427d8d6a91be94a065d942f505f289f2b5931769215d8ff3b4c2475a23469a8d2321ed0344d3b45d1b0f719253537691a909317c9be2ab3752d137a86f17c39d546fc4c670e7731ef191552fd2e3a49cf70dd291ee7cc6c8dc4e4ae1)
(k2 8 21 0x4bd373ccf91de878873fc8317c6b3bc7d938ef528a53bd12cb26e7fd0c29596a921efb033a94f5448fa4ea340ed98982a565c64338fa47423bcc831dcdf1066752839a35124392a4151154b44e1235ee8d8e64583054a8d76893bdccb3f85d8192743c553dea27f8ed7d852b2dea3450a26f273ddde43cf73b63249cf60f67f3bd2a17c3da929d204957094321eed3fc87bec7dbcca1bbc7db2c7bcc5523b4f33bd76b909390f197b9323d9c23e4e16f84f1bee14e87bc64df32c8638539458b921d5211d7610299344f33051d32c8e982b9196650328b49d5c9ecfe2647f3cddea1))
(k2 7 17 0x770712466b07d192a55aa588d52a1e87095799ead10737a972529fc43c7f0fef552cbe10cee0cc8e56a844ec7f879ea5314b39a268c8eeef07c9ea47e1a991b477568ae779a21def522c8d5892796bbe22ff284d137ced4a439a1a4b65282bd47a9fe3b44d2a15a99329023b42ba84871d4ff5c86fae48d3bd4a83))))
(br 75
(br 93
(br 127
(k2 8 17 0x56c9f91d273947f499c64597c394bea107b9fa762f934214be8c90eab8fe3dc4c71962468f64388e79a5438c5f338e3799162b47d23d5456de531434e90bf2d1132fb142fa842fa9526a585f1dbbc17d8a3892a2b926508f6c3049b14eb4ece32fa1650afe4aa8c42d4242d2d5049356823a56da2b6be828e93f9a207193a42e945d132863227623a5a1ca9b1945d2144c7f71838a04934b468af4a545d41265de83)
(k2 8 20 0x7f07f599425690f4a8769ea529fc494642f418598fc5797821cfe87acca14083f1fd8b290b31462b9fc49545190e4472b438b14819493c1ecfe6b18a0e9189fc43314315867a9c43898a8b0e2ad18a671d6819497c339093e9e65299aef12f3bcb366a0a819d225ee96192f1f9da15cef7a8ef3362e2772d758f5728c31070f2cd0f0d0718c95a1670f758fe7c8893add246b54235dea0a529195c3f43e1257e262fa1a7491d52862cfd860fe0a48cf37289d8cd1330e2e44ca5819f2e3))
(br 101
(br 135
(k2 7 17 0x15f849c66a9128e80e0fe4694a6eb9bccafc0c86be4af9199bbdc4244244a32b98f788a2a4e8c38689d3551d44dcb2f2be81936778ec888ef434f9a68756a8757287e536064ad4b7b8cd2957324c49c349b48e7648dc6184f74249b3ecdf38e52223374a4d524c9b7995c9ba26669f2948f68488d8690943526335323bc7d6a9866f)
(br 111
(k2 7 16 0x218f956936218978d584590fcb4948e66723296c5456b0456a74399454dd0d45e5a8592d8aa972b1237aa7698937868c3608f54c53a4dd3b778877d87aca50b52d3b1f24698635cdcb1e1cb1d4c3d6537515f96c359a89ce43fc0c95a76f72327b9f24da261366f778573454a8b9290d1a0d450d40c94cb5ea2050d3453b1d)
(br 119
(k2 7 15 0x4dc9d94a95bdd6f6691639a34de335329886f848d53e93656d0919857528837bd2c3dd466aade4b07ba963a931826693a459ee52a128710211b41475ea3a9320850e10e836688763d4615ca15288e92688d8d4b48d2b2b47727)
(k2 8 20 0x40d0391c9d054452d4850b4ed137295f41a3a959fc3e50920c41bd4ad5aca5396bf4b0e669ca12245724e8701d131bd2b3fae681bcc9388757e4681a268ba765f13b56ebe8ea16cfaa6a5a4e2fafe95bdc24e919eae528c81c753b3f9275689dc750b4dce57b88e9fe9607b939fd5f40f4e8b876c8cf52c681cdcd144c7aca4e312930e3a9d9a2f7378498bf274ed4b4dda721d174650b0e47126d074f071c0d3b252f737a56b7a4f8f24e8a8f3505294adea3cdf21fc961e7093a8f352cf97d8891e63a88484cad7376849c74f5518f549c8d28c9b5684d29454a4e46bd46b1ea7f44dca1fca935606396161e6cd3b47d0e6f51ea5f1273b1eae526d034a4de294a32b456c0c72d4c754ac34acd092069b14a4dbcc59b3494b0def2f))))
(br 97
(br 135
(k2 6 19 0x9bb1f630af215250d23b1908f2f7b9bed5ade939f35318a71c8c7b9f62b936ed03b599069302bb8df6829da2fa6241a4e7ca5f6b1272b44c24df70318aeb)
(k2 8 21 0x17c3fe7ee32847325adf57d4f136f5126b313f2cef64f166eb216ed24d663ba06709f24a4f9628b3759fe1374fcae49acc4de7e6fa6c59d24a53386fbd5033a421bfe2626cb37d82048949a8a86b14572f83ad2685acce92245f3fd063d4b342d2a4b4b33a4f51648b10d4208396bfd4f4145f1fe7c99c52a0ae971ce457d634d8e617926939f637c935989fd6c7524d8a24eae0de4d9073f1ccdf4be163a4c515dd72b0389bd2f59897cdd495bd4f4d84f71837ace2622d061c4e320ceb464be0f55553641a8638a3298cfd573e4eb7f80ec9337cdc4320c8526c2917d136f86f894b7ccf3726f4f2db2f1361473737cbe59cfc37ca39b82f7f05f9f9ff5b1eea7ab64b1037a9f3130673a8a44d9ec3dcbe75966719fe819c58b1d))
(br 89
(br 94
(k2 7 14 0x334668fe692a63324e571472f504848d2869f4669e6d519a98c2c335de899ca6f9ef1d139475de1fabe3787293a5e87856eb23a2531d3ea724a5374a93d72895798339e695a293ae1112988fac10fc49232f328c859b9d20ea7d8683e9a652112c14e89d43e261bc672752a9b)
(k2 8 21 0xe29f86e79bbc3b0de852a67f1ba6e44a1a716691d31582418cecd1ccc14252b0b50f4a895709127d9e638542828c57c83786b34820712b8b2435061c5123fb351934a0470866bcd1943ca1408cd869ca828e16287f204c58e9f403bc9b357b304fe858fa49c4c1c6714090624e26748cd7bb443cca966a1a8598a4993a70bd4668ef859be7b92637c9368abe87bac1d4a120c890859a8c92675b54628e69926c88a2a8295a13d70a227699476a04211da451cb0b0fa72d4c70ab5824261a1c286a4e89b05f222277ab4811bc27f2d85ce44a4ae7cbcc7caa70f10d3a9e67f668e126486be45966e709f2829d42ea1e21a049b8aee56290919c7f43c3fb94e61195bdde35a16cd1fce543daa87))
(br 104
(k2 7 13 0xe6f317c409ee8310677086418ec41885256523390257162b2a04b2ac4588b59a3ccfa1f4f3528ef5e9943ae73532428ca2a33a2e9cb8d3f799d615dea3b9377782fca65e22e7720d021dc7fa987737879bbd1771c74388b1474fe438de9798a46c348699aad)
(k2 8 21 0x4da1683164952c41f4815e840c75423995586bbc50a2441bec2547f51481668bd4d89b94bcc21a3e906ef4d8e279912750ff4da0a86a12e908ea85fe3fa0a799533cebe2f8f3379191bddee31d23a5e62c90241a1a50a3a13f96bccb13e44ab850d71895948ff38d4a0aee9254a17d8a11f4eac121a20dd25292a7ab94379263989a3a84b6428ea2a8d1ddfe3ff02386521fe454387f95cf91cd9a3fccd328235fec11d61a3dab40eb370dcef7f9d6475c2086968cc437197c371247f468569373f24ccd2ba1a1fec1234e68e92638b02ff4dc651cc1b15c6f084ce0bea194867234c19c89638cf61eaad268674344688a948c17cab4470762b8e6a9438f533532090a4c371fceb7f97d5b0be7305f7f90e714342fb8c38a5488935cac5))))))
(br 111
(br 93
(br 67
(k2 7 15 0x17b1cc2fc8ec21dd0a05fadc8c2e2e4bf231cceb8f923afa8c9da46af8f63988c1dc471324c3a58a6895a6b0ee1dc76ab4d11eaf9918b90f851c8c996290c04776ae54649d2c3b62652a46619f223c3c8c91a3fc0edfe32ab47915d45204d507976ae696125d228d4f769eab9344f921aeb1ea9515aff1ff1315a9315238a6486286e942d233e63e83)
(k2 8 21 0x1324a899568ff49a0ca5043498e61435184f231cd8624c9e20c2723893338961eb5f2557724cf6552e49548c471ec71344c52c485224ad1fa36770a50fd067aa363e8955c92320ce63b9425188d9aac599d0f49acc081295063f5cd7746ceea59fe5303f398fa3b89e619426b076a54d52f4933b96224d522e4e928d4a0ce4aa0c4752d6648e1e1dd1a5728649877a544cab433b442ba84394185524e1e43d231397c52ced43c891ec8d20d72829fe18aff142a514a7315d0d2e5d2106a5254c5918b37c85290665126ff106730ff23a9a419db731663998b232bf0504aac63311dfea18a559a474b1f239c3446a363da5296ae5ea7f))
(br 81
(br 86
(k2 5 13 0x3fd2932cfb3b4873e4315fe8d11a7c9c33711d3a9f27691b0d0e17cb344398a9d216b910ed1)
(br 142
(k2 7 13 0x1c44717cb252d725717a2047f3dcae46c8c0f0753b9de39c5c919726592c52a2e658f63f91a078d15ea0c3d5233b4f74b44191caf8f26e419f2ff162344714fc79468d14e8eb5e85926ccb1f58a4fcf720d0a0c53e9a22f9652613a815988ba05726f)
(k2 8 19 0xab511dc874642c74b2a9bc5cdcc2ae1ca8cdc5cc8c3e4ef2aaa27d89b74912335660f97a62d54555969d0fe3790e3a646435f6284cb498cb4e8999bca45ca9410cc507d0e498f62b93a7dcfc3b972688ea7fcfc4d438c2659320924a48610c6e21c9a26ceecd08143b44689cc689865a1a243468ad8b985b351f32f0225466b457a2f4fe3454a2044a4eecd23465a1c6595c74966bd1967f196a510da9a6e28652d119b1f14ab92a8f532d4b3fd1f26cbd3846f2e47b4e8990ae15c2e4da3e21a1c59043932cd27502229bc2b99a5f1967f1a265a3440a4a74a22509d459b843ad66439de529c27faf6aa83)))
(br 89
(br 86
(k2 5 14 0x1829d3b9064490a26cde7a870b04f93e86f1f4776587d68a4ccd35473)
(br 51
(k2 8 21 0x1d75f264572228aa4e91933632c64314a4c9cc385021547b20c6e9fa26811a52a3a8731fc893591f4c8993b899619522a48f9fc7b3854a1bc629a437b0ca9c4c408ac6190c37baca54dc0b3374a4431bec64ea26833ed2624c4eb0c91dec4b44c5552a73126a5226379fc49a651fb7ce41ead124ac540a76369aa5e8ea20d26224ef24c7f528355069ba4c8154849aa46f42c749b9d68fa269d9f69b2c2448de1ac7f4a895548834c86f0deeb8f87b1bd364b47f918779b87b7d89ba47637bcac25572759861fd4ac18e647d0625563548b93ac731dc7530c864c93654d13b789394a9dd4cc301f371bc9ba6d270f)
(k2 8 19 0x2569b24c9d4e4372540b2931b9d63988f0f06e6b30ec66b2547b47d4b13abd1b8374c81b8aaeb49857274e624e3715ced3e42bbbd82204a113c9901c1b0bc8e254eb274ef1cc2f2644f1d71f5ec3e830ae0e2779ad6f13c7346506429124d92c4c93a7795275926139367509524cbd0ae9d54c49c4c9941a1e44c4e15cea2648e430734e8571cce141839a742b224a5258a1274ea18a7094257218a1358a14287b4d838c7d32464c526e1e09d609542ac742b13a9b32cc5498448964994a570fdee7711d32c7d1eccd43cb92c89d528c14d90f2e5aa1657a44c9b2944da1452cac4eaf4ea274a506ea5a4cb93544344d7b1cd067f)))
(k2 8 27 0x47c8582b6a654a726f7a87ad4df61bcfa4e5374d87fcdc9ba6f064754a29637a6d4f64d272957341a4d2b12b4d9ec418672528ea364e51b39a16ad4a5254651526c46ce4379d8a9cdcea125066f49c93a95260f8419be567d8859cc8f630f524e7749a567d8ce5f14b41abec1ae685a3e8d88395883239f67f037d4d0b52d1746d2687137a9c0c2a71b37abf1348c11d94be50d4da2a829f70f1069b98a20c62a24de2f88350889ce5d24a80ca8333a163ba5aad95fa193f359ef6344d7b23b032a63390d1f4d8938794109e399ea4da1e5ca0c29b148799c4d8f93a5050de9b274ea4fd551e86f0f8e9a089d918b93a49b3857b3e4f51d2eb418b9878e946e2739438431ad370ae56c3))))
(br 67
(br 119
(k2 8 21 0x49c42cce4983dcca8dcdc75b555a3debe0d71b9181ae47273ace61d73f2b55513d3d12d4b0dd9760d271acde282f71ef534ec49b55233ac738784a93689a36529730f091c3e7a88d5454e1e9dcfd273facc0c185ce4d53350f49c93c24f72b4cb599368307f87886a5bcc24c6f1fc93c8ca0a235b20e727b820e732d9bd2ceb45d1b2aaa9cfc9c99d7f0779ce6c26d07631072324c9cb2e1642c8d20c5d1a4e1296432166f222f721a7aa4e92be42f99693172ed568f9155a595b0b24c88bac9fc6c54bdc7b9272724eed15b171fc8e4dd5b45d232347f49de6a30f928246ab50b15a23c546748c9caa4569f2cd5189b79a1e8b)
(br 77
(k2 7 16 0xfb2ba96b7a3e41a8c9344c7f1cb3f47d23278ea4fd460caad2f8cbb18c993e1e2c6b33fbdc21e5cacccd4dc5f7b8f765a2a41dfc52d3742ccb5190a3f9175509b8cea360a868990620d7a7dce41069bb2cb31730f275eef30b39198ac3)
(k2 8 20 0xc58fa8ceb13d431472340d630a3b1a0c62946338ea4312c2f9ec6b1f6518de9315a8b0b937b2c7f1ea5c89e54a4ea598ae513f51a3e62916f30eb329725c4b950c72c8d1b3ee3e47d4b48de657cf33f8b9b197720d02194c3284a52a454c6c54986b91527f09921896c587acc93a9614b72a4efb2b49f8e220ae55c8ce2e553314f93a9bc3e55a70972759ca74a0caaa4e56b2c47d0660bcd460e72755c8e27e899d25cac60f8e23f9e69391ca30ab9d71f4fcafac64fe174b56aa22a5724edd22964465aad8c8a321b633ac84ba51f9389f90e268303fa6526798f651b15760a99f27519d269db2e2b6167d90b1bd062b5d615a62a4ccb20ec642dca24de6a356e6eff)))
(br 97
(k2 0 0 0x0)
(br 127
(k2 7 24 0x216718de4995aa35cc15ca138d0652ca60f850a0e5a5dae62f80e1d82e9cb563bd2ce3474a5bcca5d4d4351841d2c6f4585320d260eaa31be3611d49c6d274ac1f22d967f11b01f94299b18ce898ba2984cd04a5499c638896a4de6bb2ae6f2968b3f9d68c91c505275f1d69fa6c2a6a3939d737)
(br 119
(br 63
(k2 8 21 0x2cd1b2ee5dd273cd66958b39dc3d2352c9da6c4b4fcbd5e99d1d354732845e9d4a923693a4d6632d361e67349e9626e5624c9b419bc1f93637bdc65cbc79a3a91b0e17a708eb1d3ceee4184ea469789e960ee8dc8f4e4bd260f325b8c93d4c25c2c730cb8ec6c3cce74b15393a0cb9c8caba6cdea32360b337a8e3a3a9e6a594b41a5691c5c79887972cb66d262ccce5e8962f5063a8b946962528b1c3d4b48c75134a54fd365709fa9e6f50437c8c8ec5c71bcd467b9362a44f87a2c2944694b4cac24994bc383e730e63f0ec8e46d0229506212419cc7d47496b361a20dc607e2bd2d1707c935c89346cb338c53174e90ae3f23af321a71a661ebb)
(k2 7 19 0xd12950f2b4a13d5134992a43d4a22e2e2943ebb52c5361f2714a8487e4599a878ea8324671a6c879169919a9386e45bdc41a1eeb38452d9a4c9724084d609266286f0713ab343a964930eac519c41d7c66b8441b06aa0fa755554a32cf2051a6c74a5688d13155a57c5ca94b12047520d76a304dc2c85a54f724cbb21ae351a5644a1ebd))
(k2 7 17 0x3cd2d264e31ec82aa5366f0ce3a11cce2a49b3a8f3938852a6be31646183272a50632e067da8c52e3a4d8a5cbd971d254decfafe4767e199f641abe9307932e065064e26ed62689b7aa7e52b949d84daa25749916799c70f12928886a5906c9a3e8daa679cac0b34b38d367a9c226d722f4ea23a8540842b454a24d520f63390a9b2059a23a931dc332f41f3ed2305749a0c7dcae4eb3)))))))))))
(br 80
(br 135
(br 93
(br 113
(k2 6 12 0x4a4e94368284a6218f239396689bf50314fa6c0468cbc2470996a268ca82b5a7af30e705041bf52e48d3e47a26c3)
(br 134
(k2 6 18 0x1c4938496e82ba4df3e48d10aad314849d2fd09384bbc2ee9f53cdf246126792eb310576a4e7798ab91db03172629bec3252cd23a4fa0a3b94b6f92e4ee320fe527796eeb)
(k2 8 21 0x3cd25079c95090eb4d7687723e0a6292563ae4749da6695a829d6629df1d10575c0414d52a4aa0a3aed11b051d2c7202c55ca0474bf41739da9eed498b321a0a13b769c476c143facd218993b3193b47505398ed4adbe3f4ed1de46256ed6190580c6c8da3a7e91b6191d4791d7685bdfaa6c6ced84be43cdde629862aa4a4c99e3452d535da8ebbd055444bc642fa32cf2a44bb148a1f34d3a58e3b463d34fd1e6c5298970eeef3a4cf90844caeef33cd11dec53f852a428344d6e186953151e13d3bd8b091f4f33a4ba922ed18b251dab9122ad3ace2226571148111b3ba4c7eb1c92ac48f3e462b0ccf6f85c94a6f9fcad464973344bbf4733bd6729)))
(br 91
(br 63
(k2 8 24 0x12323c4f5cc6560d4958c77153a0a5e32b1462a4462e0c62e5d49298c54785379ac614da273053399e647ac6e902c0a75348477404e638982679d32b246928bc299ed0312729856818863bc4c81881b850953c6e39676384965c882ae4e114d0948471394e63e6264a5e6cb06aba572a08fa948a0b95963554a15d22282b960c3e122cb60ce9398b9808b947941a98cb958b9185216090d23da28324a1dab944c43c9527475aa2e6123b52520d4a275222e5961d45063675b5449194b924a29b3c93a0c92973533e85c9da8eb55271db25244eb1ef093992d3b485236fd435a21da114ea910eab927cf9172d51aa830ed6aa1c6a913769f28e9f582b3)
(br 123
(k2 7 15 0x23a5cd8d7b2b506c70c6870acb30831b8c68f0b31671b438de61aa64793c75a967b09b319863d996244a61ecde1ed3e06f48a14874e4e126d0620d8e4314f21d067996648d86479d63b4c3314e54da5d4f90925388c74ca12484c70658a425259188eb1c99a988f2469b4e9254ec913ac6f6a8473550e152b93bdda4c5a21414198b5346d862a676b0d094c461c8ca9cbc97bac68cad6673)
(k2 8 22 0x30ccf44c7726c244e12e5061331f4d92b9299e47e1247c9b47986c702829b27c0c8f2b9865990ead99e41dbc0fa9b47c573087a36b068f861219059c85742a06831fa4dc94c363966678cf3d90e3710670972438f661aa41a2769c28495c0bd2252d6c21a1d061fa57899093046f3b536506061837ca065761966970f3474dea98b9928e54d925309639396f1ca8310a1cb373e96384b2c52b445058353dca869a3210474b936c50a53eb54729aa711e670c94316123da74ae405321235b295092e41b65d832149d76895a6f836191b1db2d0f51921509172e51da5994c54ddb5b38448c043890ef31f2568f28ca03211da7ca7452d9703122e9242a69c256df261a06c78f9cc354629ceb6eb)))
(br 89
(br 75
(k2 7 15 0x62d53197294dc73424f718c7eb78de438734fb34318fe20486399f24fe0c3dccac119a218de609963aa742544726c637bb06c30c62190e399d6d507e9bd8630e12758c143922930c3a7a12378c1a0932829e630df64dda2e3)
(br 63
(k2 8 18 0xed769021edbe97b354110ef9474d52a2b124c4a4d5194635bce366a946a9dab90df1eebe7e87a9b1676fa3a979aa7c9fac10733ddfa8ea36bdabe5ca2654a4e6ab2c09ad5939da078fa3994a43927689fa54cd53b4e3668814955138d3649d969f0b965a122c4631072923a9f21d01668df3a9234753b528cd495e67c92d555257691d3b6823f4f93b582ef095a969bafa3a10a41d7e768d8afded3b8990d0858ea264a94a44e4aed152e5416a24a50d3e52537e4ecf)
(k2 8 20 0x1c6cd24e48b0c719dc71b444663f83399821dd269f5bc37136186669dafd54466a6c7ec2454ae4429fac1438c320acd27d591871d424cb26cb93989b0c34c49e54a125c9824da1ef620ac334477305d608dbb58652a1cf323b4b4be32334ed27d1d77bdc3351f60ceb4f98213d261b8ee4e952b79bc3b8fa4d9f2c130c1b498430f8430986ac7cf930d0624c560de8cc7d5f65d830fc961bc4f29837274773d91926ce624e7730d5f26c2e3053e23b7c1be771bca914d364189b438c637e323e64ecf)))
(br 97
(k2 8 19 0x13739b8dc2819a23ec8b7e98a80a3c479f6ed26ef7116c11fa14a91bf5c63f5f21fb2948d537b8f76296f145c20a57db8cf757d053152f4da5c1cdfa7192e73708c62393627916419966f12e7d9f2379ee47a06930e37e90c7bbac32dfadf1faa0a3a429f6929aa82a067b9827cb1c8712f355297d8f77c8829aaf7465c6758e33152e10e388ae8e8be928def73d8971c60227c976887ca5ce1404f765824dfac547dbe10b0563aa4459f64d8be3790e70a0235421e0a7daa41c60b6f1ab2310f3931c8cb04cb094c350e857b8e181873385054048b478629c28f11c7b14c8b24cf775875c7dbeb9)
(br 99
(k2 8 23 0x334659967d4248b264df197194956232bf5053144b51d5061282bcc1631d71a468298a79b945898af91fb010b138dfa849f279bec12692bf5632b0734bd1d37c9727612e923a7da44a0a4a6f99e4f893468934a9aa137416289f718fd7daa4a084c5fb414b54ac3899bc8de4c5be26eb21befd5ace58989b4188b26df626e4a44c13a94752669e4c4e344d1e0e627a94e332c4322c834f89f29499669193e5221cccd93891194e95063aad092b85ca58a5a90a1a3ce124a8f39491d529296683963b41a6872d3602818b17482be93d05e69322c49a6ca7a7c4eb850d3944fa4b0114146ba60a295f6b9)
(br 101
(k2 8 22 0x10d2e5de799aa71a067da027c9ca8289b7e8fd6f9827f136cf20aa50cf82aa45c8b96f98252b148e89b6f8e61ea5e318f6819de45ab40fae12e4a52a4ad30481418be206b94d84648ca66f8839b9e61fd268d89b40c23718505c6471c64f17c52b3ca90e5239fc931795c95a5495c4889d169f0934a494c6445cdc9b0f7231270d1aa8314aada5e6a9cd035690215a934e891ab52726ca57188ea6ea51950d27d8297)
(k2 8 25 0x4994a4f3a4f3186969c92542ae474ac476982fb2a7271730312522d267daa457d72cd09b5ca12929f6870ed44d72df404d11364ea0658ab4628f37b88611ae63bb06c554d039b8a63d9264182c59b3747c7f528ad54da21cccd3445724c8b47854b15aa316360df368f23fa9495c6c49a458246d9e1ee759be7d8fe748b168a0c58c0c9312ec50e162a2c2c59a689cc53869233152f3851d425c613c20c9e4d8ee37821a0cdac1122531ec418f6cd1d647aa41d4e212c9b40d2138e7e354f21ece32690e3049b1ecd5529fc09a7f2a5aa62887478439348f0c8a9314913887b529373c9cc505da20d0e7099e4da76df1c205f3e9352d2969f9528d24480a32628842a9e430a95aa678711f5d2294f61e4c5295ca37cda47879a94c524d0360a2d729f)))))))
(br 145
(br 111
(br 93
(k2 8 22 0xfd0769cd2a1ceb653886a54e23f5a23f5f23b523094950520a8d18e94c4c1dd22ad1d248a428694e689f2988e65f122c51661fc424ae7cacc7b17d2d27c84a9c0d0c48b7e92982853bb5258d87322d5a4a58a22c7363a94106ed17c95265051eca528dd21dce93b53e8d9f2c3086a5545495170e72b76a729098ab90963589f1dce95fd254a4b9398fd5bd661dd062be7f2390d4fa4a731ed611944b01c470b5a713d292e4b319859a7c8324ea28eaa19214e57250e2e2e58a77106398ccae05522cfe3c95c3f1fac32870d264be0af0d42529538b92cc6b15c7117d7f49459a9e36172b15949f57d9ef5)
(br 86
(k2 6 13 0x17c8327c4f94a63b2c41a1c2f9cc29516609dc8715d963298a469a2398e13b98ea316228d06cf1c24f9ea679ac2159a708ee3d53e2154a48932b3)
(br 79
(k2 8 18 0x42cf761a36a5434c3336e27a87339b2f4515dfa0e6fd768aca3771bf8cd8682054b7124696b3354c70f5668cd638ea6a99667a12b10e9529da6a92298986c118e61aa47aa5a92a3276a12cb8423ca1ab9084d7cf74ece6c99860e73735439e4c0ace69dd150d54cc7aba972b19a828b3768ed588598f2b96a8cd7a866ac5a23e58e3458a1aab91e58242cf7618c320d5207f3b505668ed48acc6aa9d2d31c63aa4c57e95307f5ca0cb31ec5c945599f6778a2a14ee15cfa639cc1ce0a1f5fb371671b26296abed552d8c166579b8f5ad8cb3f8b3a9a361ce1616281678b33354e3e4ed8691b6291b1e47d245aa294ed50cd5245821cd5b42d86236adb0c7d24552334a93158f55)
(k2 8 24 0x59b0c15d86279a2b3264d5418c352830d66834b88325d823a4bf551fa15d6652b2c20d667f09161a1c54b1441ae4b108b21ca532d225ca9c0aeb341b3c4890229d8a6899a5897261a8c74882a347548b1c3a4c7549825c875598fd3f89d928b94388d5383facd4a10ec328c8d29ccd33ca57a87aa9ccb3f43a972a331d8a3dd2d274cd29cb1122a520ac14b8398594bb0c8b2648728c66b448d12e59a94a7102cf25ac71c294ae4c141ce4153398f6538969db34d15987b62982c993b20d9661f16314972e4864ed9e1cca7638a72f95764e2625c731dd8629cb317e972b))))
(br 99
(br 103
(k2 5 10 0x1728b9ef0542466bec519eead122849367ba0252b942e5d252a9c5d9ca84c34e1)
(br 143
(k2 7 17 0x832f8ae17e067ba5e9b106bb0bc3f29c41a069f4244b49cc74bb7291d8290a52d036a87ca764556de43f91a5d946731caa2a027da7281d34a6a4a40e1a669aa828a94c5092eccd969c4235064d89b1f9869d1f70b)
(br 151
(k2 7 17 0x869cafd1d5214246f3bb547322d86899721fb45848d54e95a1234d1f5132e5ca5bd015e4c329e3ae91314c94e8e8ea4896f84be4b797680c0c57d2b7e95a2659a72a5a8ebdc92a12a299a9ca4e81895c05fae11094b9165193e27ca6505c63148492cd544ca6c9d5568446a754e50672f3)
(br 79
(k2 8 17 0x1412a53753682aba945294ca0ae46f14aa7282912643de76fb1765061653c9c53b34829d23dd4e719f6989057ca4e4cb0ca989e93c2441827bdd36238de2fa8a0e2b9538fb4c8fb48a4e2c4bb22c9b849095359a3e45f20c8b2ec719cd875f0e5808c33a94e819f61d5d24253246e764b60a425e61833abe5013ec4da65050fef31e6a73a4cd19ae314e265c67996e3aaeeca49ce924f091d31b58c38ac6fd0d574a0b0d1c7371d3211e653c0cc1beea2294e92eca5c04b1bece33ceb74f)
(br 167
(k2 8 20 0x1b45d04aed39068bdbcadb0c4f0ae91163831fa7c9e611986198e629adc5bd4648ba428c8b2b9dc3992e432263a58619aee5b8e9519e639906bb1fac19c2ad9ca9b186749225d92779a9c259f4a726425c5c4f3cc259c425ba5762ec3620d2e21996298bb2651614e8d138b94d8bb214a514cd51d48125cc12429b274a92b82f0e7013ccf90563981c399dc418cc6590cbb0a6e94ed6e7f0be2b65f38cad4588b1996e3f8489fab708d5b44cc313d57418832388b3b8b91cc832b4961ca832989720cf338c471dc4bc19192de57384431c2fd2de7eb954612ca3404f3314f920c49e36e332d4e6f)
(k2 8 22 0xa6b9561294b9315033cd21242e9282f928272c0498b54cd127a1c35052a27294193a12a2a06c3c74a2a83292ae14eb64d9f65d863a19172d1162f94e41a26938e650536505761bd6f392b6a2c5c539f274d2c458b97bb068b9097dade1ddc61dce36188338cc35b8f730cfb2f9961c6c34b85551a913e4fd1fa8135461c052b3cc99146b153846a9c9b2e492a12bb11a7cadc6a94f1701e259d24b96e2e57639ac4ff5f))))))
(br 123
(br 103
(k2 7 18 0xb107f9290a608fa5696251a6c3b5728b0ed60a7c136ed475730916299162d1212949c27795a7293268a0ab71624fa0645bec3fa6c6b14eae0787e238a354d0e5b93e26cee46c9e418ed10e4f4958303fa6dda650ed43aae1b8e443b452b3ec5621f1646c464264eb3)
(br 79
(k2 8 21 0x18705495193e4e5404ef38ca70a740b1461b5466ab4b110561adc39936619aac12a70907f415aa62a5a8499a304d5415dab90b94d916718d6418b9798e2618cd538f6598b3428b95b95a2b4ed609e4669625c8fe419255b8fb608b32be8325c9b618cd314f63144f53839b045721cc32cc9b1ecee214c322ccd19ab12e4be25c7f2dd413ec7b2444f334b32b42787ea71868b35a94316366a9f6408c57a85f21d4e7195a598ed668cd4ed6215fb8d1553141a9dfc7cd849c9d4afc6c80b54ab92253c152f61bf4618b8b0c877191b2b8434b861b8d1625afd42519415022048b9287eadccd3cc9930cac99a589da8512d5bb14c12b462aa4e6d1)
(br 119
(k2 6 21 0x43adc971f4994947f1ec4b9cca2a0c43a2c53a8c6aaa4469f252b447eac46a9eab926c2ddfac124acd0a35c922ed16ead2028e972b3)
(k2 8 23 0x106c35b8870120c632dc5953916152a72e4cd3f85ba45012e47f0a73fb16720fe41adcea1aab74d8086a761a447f20d462dca7344b97983fb15ca3555a2dc7f2b56210e831fca33ec5b8fe9b0de970fe6b0c326553519dd820b9314fea725c3f9ecb1b0c3597c3f9cc61a2c7e29c8317ce5278cd2c52559d7cb19f230d592bf2542541808b72655a8e8992ccb77287b1824b8d52c56f5f3a8cd18b1d3b4ad394f5186fd49453ae5c212280a9c8b26c49ea6b7484b3cd85b9fca717c97958c51bc972cde72f101619a26694a418870a380b0cd133553538a39d89cb0ce628d6256876a1d09475825dc66a1cc3344a759821d86504de73272a725ad12a325139adeac24a7f30ce62b1ab7aa4a82d143f8bf7b1ea1658a72a8c8ec2420ebea9c0cc58e69d8734e9ab4b5b80e69d62adc62a1c432cc42b34d530c4393d371f))))
(br 147
(br 75
(k2 8 25 0xe74f58d666f3143f0573d4e65f0fd0ba79c61786b3d8c6619669da0641adc41b2c62a123c93a58a9c0fcf221a1abb0b3122a752cde4185672a06b793c246b621a6f0dead0bf370de912ee9e40a8c2cd826598a6a93220576565a742c573054a2135f2954f5896f53c991e6cb40d6e7f0a770abe3aa7230ce61cc7e206c230c75554590e6ad3953a2ed32314cb204b129cc329abb869e61accb2ccc36acbc2b8b7408966194b59b06334813f8b3358b7294f52cccd30daa0a55bd650b1cac542459b0c258be6f3986b5da7c32cd128d5a345522b59a304cd59860b2dda4e8c5538d127562ef)
(br 63
(k2 8 19 0x43572fb295823e99a30612305da2e4fb629522e5621f5769f0fb4fa12799dacb176991761c4e94761270a0a818de5c9de425e6425962edda424ed608b14cb3c212f53cced678f64093243a827da72a30e335513212c1264713b99e62867ba4f5212bb2131322641d04a7b544cb147e4257257ccf3a67642606394385cb0935505265961c5ab38c8353c3969e678cf419323f40cdeb754c913cc37c0ca99e67b13aef1aa9f628cd1e5625c8cd3191d519063356625ee16597618c3297240aec319646abcc2dcc659a74a193a7b1465318a799764b13a5ca0c4357679a3aa1c26de1fb0964d7b2ccb93350d32dc60c6bb2e44b0d6c527c5dc0c5da8c5dacc6a94cbc9eb3932e36a7)
(br 81
(k2 7 19 0x77b1ebfb062ba1c16f5b6897243876d6d824bd86770875f0879725e21c4dc536198a7d9bd221e897be4b2244c63d98f778ef13cb34189d79a9cf5378f58ea0a2b9221bd09668f52f9523186f3455a76909608cd3d50e818916588343505384a73a56ecf0837a96e438ea3b8b748a72979970b05741ab639966bb)
(k2 8 23 0xf5418ee798a65990f4f16e6a8fa35861adcb91ea61b46b660ca917d8a15c6b3e4e5608b92b638b045e18a688d6f90d6f32a4adbecad952f51aa2f2a8a921476d443cacc7a954b1236c5394b920ac14b486cbe169f38c48a5e3b87f6f0bead906bfa16b7b45091ec48b156e719660fd0ec7909608d51e572134c1978add3d2f63cb321d8627ebe6f0c189e769ad3e3d9962454e27d9e304b11cd07030ae1f85e35ab68da5e3d94e678dc2b88d90c244c12b8cd4c9acb91727b0f68156d3e0d69f46d6e0929fafb4e1ecb7b78c60af0d57cf313eb969e5e0af1b598576787a95c252f52e4c6bb4ae72902cf0dc678bca71dd5f4182f986268915b94556cee1ad0253f46526365989138a7c831fb292e47b399c6bb1da629a2ef))))
(br 129
(k2 8 21 0x26c39a0e3e279976f60ccb17d2fb7a3ec590e04cf6b9883af8990588651a76398ee7f2e6bb0a361827dbc8b2f84fab89128e9e22de6418b7cbd1f5d94f18ba7a965f25fa755d1b21d534ecfea71463590620eae2ee366593b5baa6196a3c5953438f33b4f501d4e3945bbd4bb3b49ecf21239c7d0a7280e47d8209e609ccd61cd22555521196093cb72a7021831f1783993c4d2191f545192dcf253830d5732d19cb98a6b4051613d9e2beb9172cb234cf136a914ac5554a70e6b73f8b1304b730c5449f7967cc1e1c61bb44ca9c3e95b5727aa90ff017e91b0e5a89da80a3e6b18677237a32e47f5da7c60c65b552f344d64d946588fe1fd6e61897c349f5d87f42652244a525ec31fcb12ed4e97)
(br 141
(br 63
(k2 8 21 0x3d8dc4c98c3e9adc7013d5253994e38d5f9dadc18d4a4b12529cf95b97c101a7bd55f38d6ea9166a1a8cb1090a3a5dbd491538a7849c6399cac50967a92254a3a589677f1225bb2c17d967ab84729f2c111d2ece3539c217dcabf9013a676475da39ae41ca31b2d6e7a94a54972545828704f5d92c73265514150b1d5932a69e216bb54543604a9ab884b8cb3af95f3d4a56a853cd6599cd6e2cd0e0e6bb21ca51f2e3628f938cb93b5969f0b951a3a6a93e2e6960e6b9598b95889f60a72ef07d28c9974a4a848bb23ab3172a954ddacf)
(k2 8 22 0x19a33c37b78ef628b948a9ca967c6f02fdcd4e4595f0e958b3c2cd9f9f1b8373b8ef85a8c7799eb7035adc5f1b8ee4598673015cd6cf1cc771b8f6bb27c176718ed66853a58e319aa64b20ac32a45d966af9c61588585d9a2ed1a2ece22c6bb62a9610c6195d5273039aa60a53a96d0a1d3e57d462a6de23aa71da9f13ebb23b0b196e10a9a1d46b367d5c314b19ba4aa49ccc1038b8c5739b0c4597c29e0c4732ca7adc9da9d3e1c6732ccc132d9760c6f29d0eb791d2ddde22cef3b8b167853d6f0b10e618aaa44f5a7a9c573942cddacf06f67ab54610d92986a487171a7ca313ea75bc5b9dc76b3d764f))
(br 93
(br 183
(k2 7 20 0x204529fe3a669ea4762661a163f09d8f14f171cc3d4e6141265eb5b3fa021fd4e29d0220c378492d61adc8985fe524a9fa5fa79663ba022794e5710da29fa7cace79a432f1d2769eab90b769d435cd5712cabddcad9cd2f3fb8c3f92f89a52204be4a6c617d6e1fce65c9875f02bbd451bb65a45a7253e12544edb187f7990d72b3c96a528497214f094b68b1f)
(k2 8 17 0xfef53ccf90abbb5723a5d286a7ca7e3d2f2b86e3d49e3e52e53d6f2d172e50b17abf42c67344cb729cfe21b631b9634bc242e61233cb750d1955dd29c885a964221ae9395fa1db0d5049f7a8f51d27ebd4b3ab8fe9f0f55b9db094e47ac8427d093fb94748dce65c42cd3eaf89f3f9527329c654bdf3451daf57aa5d8f45c7755cb1b3e9e9c85733e12bd8b13e6be33c9e8f94f2929e0e2c3335212e4e54f92d8fb8c16e3fca54b28a730fe4ba04399dc5b93ca7a78974365e8f87aca509678b1b3d7247d2f33d0dbd9c7a7))
(k2 8 21 0xb12dc23a9f42ce6408b366d143b65e77d4c7798280ab662dbcc596eb7b442058aa713a5b9065298256966c194ecb18a68a0a70a424254e729d2769de5bcb13354d385fa53e170d0c552876acd21668cb4d9ca6091d1cd3b26d6ed50b79956151427536e917c916789d438ee275215381ba74075b85b9fd1f21ce6334c16accb4b8b70ee8f8cf6594e5b9619da745b9cc9e39472bf45ba447f29c97c74476131f1eb21122ef196ad8684758ab73bd722de9c9967099a54a424588760a12cf0aeb7cb5292c59e9d9864967233d0e8faa633e124856faf97218b219b8e66f1dc0dec584abe9c99ea70b3484e942553395396787695d96548b3538e63d58a5c9feaea3))))))))
(br 125
(br 114
(k2 8 25 0x3fc5f25c8b3f54e32d5a93a9e8fd2c9b27c3152f709f30324e659cc27d2eb30574f840d4ee13e49762936519fc146ed5c9c2f723c5ca9493966a90599fc8693ef73a54d51474c148b21b03465725692ed50fe11946a9c993dd8a4d8c5548e14b91e52925569673f03aa7d724d91a27dfe4b9f22cdaa4c84664e90a7d0326c8b13efd23d4ac109f8694eb121a282c1524ad3fd4a2b5065051e5181e641947174ad632d25b1f11b390bf0d283210be810be4aa9456c95ea15a7fd04f928cd53e8c13e5221fe733e61226490982f94d88594a8f3fc38a8c9b14a9f25a813cd7209f5065a4eaf6afae49b4660a2e50d14a8d4649d3f4911f54e1ea8d2b4b91d4812658ac7)
(br 121
(k2 7 18 0x13f49411a92cb4c550d317aa0ac727f2b4e463c651f13f28d9a2a254bd54d1532550d8e8cc84772b52f20c5f1bc972a4e63f87f598ff51851b154e1fe4a3b5621ea9766887414a75c84fbd5090ff0525aa338c466a284a9d8f27)
(br 149
(k2 8 21 0x166f719e5c966609ea7ca12b349c59d053b3fc8f0fe9f42d436f89b20c9f118ff27d2e12f3f31d8c5993c47dee5386e4b8977f8a76284bacd362cdbe3fc97bdd9f4b07a9fe7ba1290a4e11a0b6320a94b275347d1741ae615b1c14eff1bd2ebfb063babe3590b4f853a16c74251ec3066b7d2f57cd542d6627cdf5c91f3b866acd2e132b33fca552c071dc976087bc951e5cc6fa72909fa1fd1e45dd3632bf4b3dc4dc7d8e2cc0feff4154b524df0ff4db1a7cb39fe639be41a6f0b57c9dc7e4e24ec7a3ea9a7d5f4bcff23c976184b9823fa7d5352d2673)
(br 156
(br 86
(k2 6 17 0xa54f925709eec523ccf20c668916792eb31be4b99e68d6c4fc95ea27a9ea2a4e98b067489b7f92d488b16693a7bb1c92b043e47eb864a93a428ca1a435fecb)
(k2 8 22 0x97b84c53a5314b43a58662a9252a6f0519b1f1c329166f53e4829670d10b4652982ae427ec332cc77ea1a5c8f76298a5cca5174ed2f594811fa828c482d344b8f63fa9499152f914a61ace5a2e51a1ea7bae4fd12eb337c31b3c59b4447b1d3a2cc59b3ccb1cca31eaa929461bf448b14aa751f27e94ab1086c15229ea6297a2e8f87a258b290a5a629be74a3211b0d7c90592b04384d1334f7294669dd66548cd6390e3d51e2c5fe31d3631d4e2cd9e0ea46a74df484cd20a46a82a6a16f521b1920ae91eae12c47aa95720b11898e53aa24e91e7e8df6312e639cc3993c378e68fbdc7b955863e45c9226194a749bf0560a0c27f273de0a469c29e90d7ca5e49d37435fa3f6624150d968b97a8f92a65c98f0543452c2e4a24f2d4f4c13de3e9f))
(br 86
(k2 8 19 0x2cca35143ab447f907314a439cb441a6dea20e8a3d5221eb297e88366b1cc119490966a514a609344199aada4e269364fb5424ca338ce24d89ac51da7ea4e8699a22dc2cb062bfd254353e378c571892b153627d1e589aa242834949b49c85a4a9f19449eb6ff14a37a458e315a2384c74650b26d9a1befd40d2113f275bcf742d9637c9f3dd66106c74850367d8c4a6767aa824a5c27f925979f23f6161c32986840e526f4bccf8b87bd153f8f859c3498d8d410b34bca463c94630e69338c234576384f438f64992e31966a393863a4e4dbd54d21cc52950d336437f)
(k2 8 20 0x9fa52a4c5d433e53b4c494c653d4348c9eaa0a8aa1a769ea1b4b22efd252df1318ca0aa8a969da16f7233090ff61a9a9e94a848c5538c33161a30d821fd672715194a8a45d3f968c39e99e52cdc82a5aa5a324b9be415413153d90921a69194b5da20b218686aaccc525c35566c120a4b8ed414e62d67386b0c37e9661a434321a82b1e4e4c541415fa4ecf9819214154d52cfd4353b464e1242ff1ea84a6e86a5c5064af713b7cc0d31116ed12d9fa630b0ccc72b8d6549ee1f9864b8ee2f896158a54145f56ca93a4505730b1529dbfc9b9dc63ac4e620d4e3d8f935505598f981c9ec69f))))))
(br 155
(br 75
(br 97
(k2 8 20 0x44c4364e51bfc5f23c96b7c89cc493cfd034f60a7f9d289a6294a5a7c827e7585ca5037a8749d48f17cff37e1b3910389a337f21b2f21a21a8523cff1b4cd48afa3aa5ea2891969274b6ab6327275c5c1ff3d49d5341c84759263fe4e6fb0649d4e37cae49e169fcac9099a76a5a20b27858d186a069f2629099a758eb8c9aa7b90b9694537e9b0107109f41a14b1b1946458b1758856085e58cbe2965a20a9f7b895a265f49c862c539478f758c8597893acced3dc631cc8b1eea32175727e62c84adbac95cbcde4852d22d634bc8f3fd574d8e92d2b8bd4f949d8f1d)
(br 96
(k2 7 17 0x16e873e45d414c73e9662f906438d6910c67510e4198f2732c62a8c344ea3e90e73122931da89ab476a3a9f2642dcc789a429d92d8c9274f901988a2a7cd50eac70be4f9044fcac95cbcf723e3a196e52dc993b49527dfaa50a32f8ae35a162391e71936ff)
(br 98
(k2 7 19 0x32e0a8ea5ea09c265c5cd50e69f184505266ab7c8111249a642b5eac7146d10be1cce11ad134c8a09cca097ca0a8c4f37877c5d3f2645197c4f438f5505a23ae5618c6f3447338ccb48adc71a167b926658d6a516e6a8c23a98ea794a5195a9b0c72645d3e49321cd527d5a14aad8ea2c8e831b9421916931ac99132a32f8939585f28c962959a29522a7)
(br 99
(k2 7 18 0x2dc5b93e7d354a52c46f1156e1bcbeb73586f4093e45d461854a2de1606b4197ca342c733e835add0b27d52f50b737a5e52b2c3d6828b1d27aa2edf15252a4c65a6419aadac62e0d69f3e89f45cea2c5163349f6f8729ac63529323d5178588ea7dc6ad0b118c4b20dea4c926a7)
(k2 8 20 0x27cd53b51713ed10cd42d0e6acfc3f55a7507692c9f1dc83668e68113e68cbc32a4c20d9a4fb7c9911d7793eab8e2859be668fd70a261e6831ae4e77b34fd13f1d57c3f13d2f3dc95b7cbdc4c39a456627ce33de0619a811c28751b2c6308777966408de2cd46a09be3aa6c708b36a90e768ea2cda24d94e4faa41de76a7c59bf441bd4711cc42a8c76946650e2a713e51b847e9c2a51669b669cab1252718e3818e36593276a962873f52ccbb793f8b9274fc41b549b28eb652ca349c5e0df2735859dbdd623ab332ce31cca33ae16b7)))))
(br 55
(br 99
(br 83
(k2 7 18 0x2358aa320d03334a91f49384f41aa4fa7988d6698a0ccbe28c96f538c40dc2cb0aa418fa8199a8dc4c2599a4c8be408d6530fa2f9622c9ca2598c0aa3ea0c5912d1a5886d2c5ca4fae43d4c55acb924e831535512d134699a6aa446290d2a4aa2344a4a9aa7e8fa36a4c46ce92a60aa0a9a475ea81a5e949f240dc21d31d4364ec3)
(br 81
(k2 7 20 0x11d49c433dcfac3a164999e0bea92c4838b91656ca99288d6fbd4709fae323acb0be489c2c50f546962cd02fa835b37d7345d1a17d623b8e6479967199aad22ea0b047088a4986624cea50502bbaca476a6588b13ccfa3151656cf79290d3d4f73cebe24cb1479995049197941858b16fae43a50d3d52a3d51a216f54e99ac3)
(k2 8 21 0x1c64358ce55bc6b33ca2a7e8540c41a0cf338d72415861ea5385821a0d523a4b92384fec75b3a4be0e2b97b855244d6106731f435bcd0337ccd264e356a7c35a4ac51863cc835cb041cc85a147937c994f9d21cd7235a2661ac4b198c219dc1ea8197c9d3599a48a163d58642d7225ae9394f53f50339841ac4a90e6c554d03304a794c929acad265ee16309a0c630ad7b46c5354d1367a3c12ccd2453e078a63186e898e65cb2c4a8f311e9d152711f447c750d1eecb25254a3ae95c841a747d588f53a4da2e4f5434cb4890525517495414a58230daa2e4f5628a91c50132cc5305fa931ea2048ebdcf311b5f4a5723d6a27e95744d623f4b9748f52e51d4650524d22244b18591d2e50561846ae5828b)))
(br 81
(br 103
(k2 7 19 0x127475628ba5aa2bd493b0468ce4428554fb2741a7220d830d0f55ba0aa5a9c951eae51253456e2b1827a92a6120acb04f70acc58b7c599caa90b3709253d47d26d6249d259498255df24955b6f91d68ab4589ea7fa3a8ca0a809e6cd)
(k2 8 22 0x7fa4a42d723bcea828c5468ff8ba1c4aa3c812647f91e8da0a524588d4c9de3b8fd3aa3a7c88792b04274e94798a23dea8e8ee42a4e819fec30ef609d647b442b886cd08f11ead669723a906729967bac423d8a61a2e4695aa09a265aa431465b855a8098630e0a30d9a40932688915c8ad3e4cd3d562df162b7a16b3049da29d254f53348d9ef0158c80c0d8624c11a45ad8a2910b3011d64b202f92658a335627193f2e5063f566334e165831bdde6384cb3d4ff3aca92ccb972a9c48986474c30d1548b2f50b2fd43481468d13e8533a8a74e89d5c83a9d3053f47d6087d235ca1d68e936c104c85122f51cab912c9e0be8d1dc7926415a1c246b64f1cc8591a9b122e311b0309e71ab6758be31a158ab7))
(br 69
(k2 7 21 0x2b685b0c4fb156f24c170e9234c5619a2df1629b38c749220716261bdc4f962571be8db2c32d62ef33cc10614191f0b11cf7618c3b193630cae27c86319e6899c637d9638dde26d9e11a9f49ae4499863705cb7cf7619367720265a1c1cccd40ce33cd3e498ca26d0e7492227dfead)
(br 57
(k2 7 26 0xa7ac6a591eb738cad2e4cd3fcdf24d1b18641b070b3ce4e42c2e2f883b192717963ad88327927a58436f91e305268191b71a7c6fa6c81936499be47b1449d825b9beef0b949a165b9fe5488677936eb1066183eab9de4991e27a1c5be366fb2c9398642d3e6691b719d64d9beb315f20cf338cd13153eb7885a79de659be27c8d3bd364c860a7d5a1c29f5891ef7)
(br 111
(k2 7 15 0xcb0937599e33d721da9d7088366acc80a72b31d46e959620f8ee5cb0c154ea568ac275265c98a668c23c88d608c1418f724d869b06530d262799e629825ca4446d0354c8313d523c8c15987fa6ce11e47d498433dd0a172c348a7c0ad864999e419628f)
(k2 8 24 0x53adc9b1acc12c4933343567e4893660b2e09161a14c527e628916aa1a5502aa44ed1867e310c39f9671b17262b9427ec3489ca4187c619b49f9867909e6188313d6630c563cb354e2452b4048324cb31e70e13e5e2ddde7f91eeb27e61936024e4b61cfce53cc837590d4e16f0397891a79fe7791e67a74394832749153a16718ee49996679376f049b5522258a6819e64199a599a2215624a55f61913b7bac9dd3c9f539de7f91e67d5c1ac9375a96219366599e8d8dc5c81c486b932c79b149d1aa318a6659e6a9086eb10a799d62b538432a52d32d263b59e20d5a32c6e28a2aae49f6086a8b90e26a84aa292942a9c42a7d222449f3a89180885368a73c9626090c836191e33d0332d36f7))))))
(br 65
(br 99
(k2 8 22 0x3353c6b4688d7b8ea6a866319024c8f74d9be5f30c6fa9c5383c27a4c5bcbf8f056b7c8b359326094e4998614eb12350324d727ba3c5c9867711e618f517b1ebf8261567e0786b2380e45c860f8ee71adc23ab77a8753ea4a9494e499be415024c9277091d4b445485e6476023d5272ddf222dee29e4794ef53a51758b3c829632b298cec9352cf315b411e74d30cadd4d0392853a4b0537cc38c919459054b4f34344d90852caa939527d1fa729ef2514e8931ec307d828a2929e661cfc29d1a7ea2e3a9f)
(br 81
(k2 6 16 0xb72b4e2588ea49d6e15cc2cf0cf2b97c7790e7316e779dd3f0b167b3453bfc6799adf19a60a3c4388166962b91de67a4a8b9becb)
(br 91
(k2 5 14 0xc14f92217e1654ab6359c72732d5f30c0723cef)
(k2 8 21 0x304cd05990c93678794fb5610c13d724eb3e96305aa3d5a247821d724f53827ae60629c6a9e64ca7c27b3c8716691274a913e59ab48f66bdc1f30333c9ecb196669824d96637093acc9b6784db3d723053e2cda22e6f63051e52cb95ed4e3046e58c9f6a84327d9a8187f9729f65b7c2c53f234ff1b49d539225495a2f982439de499a24dbac23c8511faf37dd60990e3188e2b8be7b8ee4db0c03cae64e14ced30d4a415be80b047bb347d1eea940c4ad9ab14f99608593a7c4fa56b99beb191d57d2713cef3954fa9bdc4fcec93d2d6f598c37f9d6272eb4b54b40cf7479cc25aab94ac34f9fe4d89f26d6214eb9a58cd3dd1e61cfd5f404d52a4f73fc5f26c53ae5d613eb9818b93a45f3349b29dbe30d535a5a237cb96084db055a37cee778f727ca73059e37d4b15d968b))))
(br 15
(br 69
(k2 7 20 0xadae51ec713f85a7d7f2174f08f85a8c42d8e4fcbc42d8fab13e4f18e619dc529376f15c8713eff18a639727f98643a06518eee3216ef0c32e4ad31ca3ad8aedf11b4f98ecb1725198e58a3679b3c4893f44cf350cbe17da257d8e1f8a5479fe245be3153e3cd6222ea521cd17e943678cd3f596314713f49d2445d234d133ccd32d52a7)
(br 57
(k2 7 18 0x306b30fd4f4bd57619be5ba3681b0635a3c51a165f26c5b90c779be5716ee33fc3356660986f711e61a1cc18adb44adb0c5c94cf30f9c1ace4e24f5942eae3fd9a139335670b6ac95d8e364b5597191b4ec61c2c9956ce38089149c60e0e9610ac35486b3b49937cc3818ed314d130c564c359a0262a1468ab4528df3458a869fa7692b56b04609dae503966902b17ba7ccb)
(br 81
(k2 7 14 0x1867525866118ba14e8d26c99388c33197c53a34e142cf9389a2319863aa1c4399e47a0431c791d51e5b9223894c17d4e7f9be5b8c66795c77a658a688a6589022658e4790e2158621dfe0acff10d6f57c4f53886b0c992c5be77)
(k2 8 23 0xc109b43a8627e0668866718a60d69f14ccb067bb4d14396240932618a635a5eb32189f779032f835accc314d4ef725eb7066922b30f2c31ac4890a214f85e2790c635bc5f7b903a79fe1b9de5b9dc30d3f2c54e5993610e4f26d6e21dee77bac18a619ac2f42cc1759367b8563196e8f103066986852193a48936b323c2f5bceead896678c32f99611b0133cad2c4991d44d91ec32441b586219225395a589829f3584e90c4f9ac3593c53c0c358cc53dbc4b0dc4fb2c59b3c5897caedf1be1ad364fa4a27de637ca615b173186126d7226d6e1be9b3b89b4c846d1ead8ee7b96ef56189f718708c54693e29a06384aa66885588c552901619ace32e477538df29c4f14cb726d96c7))))
(br 35
(k2 8 21 0xb130ca52b4c10fc235de5c9861fa1c3dd869b186573fc46a728d9be5958460a950326c9cc2d867b88d568935488b37d6215cc366a3c21d3f6091b6688775842b7d363bd2651a5eb302cd734b5ec1724359d8cee548be2e50e37c878d982938cd518c128cb910d262c43747b3c1dea3438e697936459fe6fb2c4951b2374f21462c0c628e2a9182ed2aecb196b134481b0d162ae8d9c67fa2c8f17c771b54b668268f2459ac90d6c29bfc35b3dbe0d6df334a993a7c04f60c2dd618b3f3ad2f46ccf51ac627e06b719e12b4dcbe4a33c934c89318cb75e546a087aa4e2e1329b2f85f618a356dbe37d2f4582f9ad0b0fcf738c530bc939f874d6c61030cbce6f71327ba4c729ee8b22f0b2164bdef410a6519171b2bec32030319e7cb7d1e42c9b116c313ccf32c932065b95a3d552475c638dca49de69593f749ad3ec7)
(br 79
(k2 8 18 0x4360a4c358f2772187e10d22b30ae21aa4166f721a144984c15886c70ee63b8c3598e8f0c754c4e3b91e2bc0c10c917b8c781a968d97c4298e2f91e0992c7091e2fa064f1263b8578d89e531439f9364951d9da9eb18861ae0640c962a457618c38da2caf845b14c737cd64ac6b778df4783582e17846c13bc8f31cb12e52616f2b40d862bec11c254ebe4cbdc7bc0c95b7cee126df1f46103c5f1ee7718e3f15c8b52d534d86fa736354c60c9c93b0cb72c74bad91b30ca94ed194750331dc673)
(br 71
(k2 7 19 0x18a8b619ac77116531164b32e631cc1cdbf5b42c9b226cf286f70c681d2c2bc6c18d8a4f0e667a4c3a98aa591a30d824890a7289356936688c358856ac59a37c79678b940a8cb72363a526678df19f2522cc35bdea236f5858df24c9922dfa1ae0614c9b18c7344dca15a990fc537b8e5315012e46312cc3202a90f32b2454ec7)
(k2 8 22 0xc73059e37d465f09e730a32fac463a7eb78e65185eb7146570b763b0c63a2c5196eb318e4cb1ca1bb536898b939a3693a06758cf4589322cc7294c52c69e31cbe2585e4bd4624d86166769f22b9179b126c715394b3c54e52a30915999e60c14cdabf171ea48c35393f65270891828918d929749058c857a08b3809433a62f631165c95a6798e2f11367cadbe24ccf7f8b12e4c1778a594672a564f33cb35b9dc298864885c98a3ca4448b0cb1146489eec74987928c710ee8d0ee6114681154519665ba14b22346199a375ec61b1c6fc0c2145f2c8aa3098e4890cd63ac9113ca32583bb1d033dca372848b1ca349d034fcff3184098e6b1c47d548df1467b9d6c514a6fb1c62b9448cfc5caa4ff18ecf1ca67ac516a7))))))))
(br 150
(br 75
(br 147
(k2 8 18 0x55692959f3091a722982ef0fe5ba5ed10d12de52b0a82639aa5f19663a646896b8e8ed65a823cede4c8ed89895554ed294c5848c53b4f9435df5922675b0c9da1a4bd0d3bce64bcef27897c355ba78d11cc7d13d024bccb2b886d86de17d8e3bd1d71a8c8496386b0e6a9de5669ea290d61a7c14abb304c5848fa61ad6ff25289a82c34254b3fd4944d7bc88fd315134a8d12f8f78c8c344dda176234edde38cedad8a5c755b4651366e9e4a51d30d5b17ed73f25625ea7ac65f4248eb8eb638cd61cab731de618e5f504778987761860a8dde25495b0d0944cd13bd666f0de958e358d865253e30ef230ed6524f54c93f898d576894c4d49978c3ad872cbd970b)
(br 137
(k2 8 18 0x5a6f66f93b45a5e0dedf3b8b17290b7fb1c94acc669879316530d16bda5f6f29eb72d2b08c3599eb69346f630d8262810deb692a4a56389d30f2630e7a0eda2da57d5853d38d6e23cc23ccad4749ea94a91851631dcb3f2aeac98a7f8ff7793b7e933572dcacc5e9e95a869795785959af9291fcfd414ff315171173169f5923ab2bbca1c2ede18ef51c4ed18f1d1ea72d1438ba48123b211eb3d0e2e32ce7ebb19a12fafca5764d95a6296eeb1ca6f9e6cb)
(br 139
(k2 7 20 0x162832cc7aadc930b34aaecc8b0c9f986959670b15a4aa1638966a312ae312af31e657d513b519126eb2ec74bf6963595195a1671d2479a1695966474d5769c694bbc24d6fa5a566fa1661b2c8e8f552a16c7296d1304c5b18f55d91dc59639d8a531c91498a7c75963d50e176a531cb1848c76685bbcdd618ef5435292648133466ac487424f321aa2bac58a3d461df4f718e32c6eb4ad875b)
(br 142
(k2 8 23 0x31d4f13bb3a86a58fe47d6c356b6594f5354a9b4841cee8a2dd437aa128295a628de799db5b3a519949413b5ca0c730c932f8f62786f718fe2391e1c50241d6c5751cfc858e9a1a82aba9e79a976f1ca9f8e990a772f1433ac8fc7ade3b47d614a3515951aaad335050ea610bea529ee59f94d3ce5f492c630e92a7a963ea1297bfc528ad29461a78ad379414e8a584909668eb6294342d4f26c6f2869f4bd870103ebb4a55d9c67e93a6a9093b59a1d5521bd09628d156bbc4bcf79d9de9494f7192f4faae95a16cb)
(br 81
(k2 6 15 0x42dea6f99b432173f4c4a1bfc4897690a02c312f90a034f1fe66b8c33495a1c2430e8685a9a40c641f5ea56a32f310b2c4f927f05909a284a1b4b109588ea6f932a09f33b09dca632ed)
(k2 8 23 0x48541a1bd4cd2170d3aca1bfca1cc477aae86cac86a7e94ab6b7d6486d9c82a1a7fd7c3d642ada1a4859a7fcbc16390aed5b97abe2be97d0d8e5255bbd92fb39297b90b6f9210fd050850d57d73ab90d1bf0b3fe567703b905c6a5321256874f0eb33497bd5050ef2b17697bfccac2c82cfe434b29e68cec9085da549d242cda18b34d9297e8f5529215b98b091ea4a61a7c9fe79a569d92baca96a0a5f3d0b19eb0b94eac28a9953c9b3ac8b1eb434c6429d9dae52161599fc2cff1ff6353d2f42461aecb9ab485b8c86bae52a0962769e69dda425f0152ae258cdf4eceb4fe523f4d55254d589e637e1614ad523d0b3cdda3b5294fe7a3b5cb19))))))
(br 65
(br 165
(br 99
(k2 7 21 0x7d1be928fb17504df0bebb2a48b93d4355c2fcac8ec9eb62dd171e458a3ca92b429aec8b3982fac4a94abd43fd5a98a3a9b11f7cb2c1418ba9ef546a3a659aa49a4479b3428258c5c8b475ea51a86b911dc19e6f7099569055cc047a87fd049f2c4fa2e47dbb91d48824dff173791d4d91d4ad1f26eb2459056fa8a9d94193880bfd32e9)
(k2 8 19 0xcd7bcfdbe529ca809ea4fb7d5f47cf726dd627d16b919e3fa7493afa9fadc1bc5d3359e6f972298bea310b205665c9629da2f0d07f4f9164d9ee6596ed50ed37d725baec24eb337d3a4f9165d95a5b9822174553d412ec46b7ca0e6453e3b3b2167aa776145d72514b121cb951965868df2e4b745c8b6a95c599451771f1775f3dd7d204cb29eb95b945344f72e4cd4f90d514a3cf9174352b49dde32d3a2dd1f2cdaa7316e3ae2ef51eaf911f7ac147aab51d245761768d3951d415722ecb1868cf5293a4f856d1541294829fb612650d3e5824951d668cd3047f6aa3c1fe2e2dcbe3b8de279363985dbd4734785c9eb434590e4254142dde1728f2dcbb9f9173b63e2ed053b5be28de647d1d7bdbc23c7f518cf1fb092045f095849638ba1651a3c7a8be00b7c3d59eb98e65185d761fd963b90e32d361fd3e37daaff))
(br 175
(k2 8 20 0x49e4ea0ded6f94c4c75dac7bbcc89a828f2b67331c93d3489a4ee312789d3cadbe422e26ff17b89d5c465ff6327eb1ab65b90e6f98eabc5c4a4f33deb71f0c3759575d861badfe55d8e37d523ae7217698d94c727d399f88bbfec63ae1a18f6107da73fd0d93cad2190ae490a7490b549b23e0a589f263a128696553d0d173632c739948f94a69a3ade61fdfe4865637cf33b48f31e32326eb31c9caed4f8fd0c93929464ed589aa4f9277ca72594d592892c9d7561d934a682505521776555e273b)
(br 185
(k2 8 18 0x13f1474344d6331c609165196e7b8a36799627e8b244f76185ca8cc36389db1ceb5ed2b45c9da8c63d8d6f39ce4a18b16388d4f94a6195a5456622cc64fd3b3fe3228dde30cb385b34bd9869f9960735b9aabda35291aa1328c7a986f96391618eb70e69f13c8b32c8ea8d7228c7f59aa42cf633ac8f95860a3e3e13e7e2a58e31d4650d16a7a26df2bac6859de50e1233f1e6f90b30cdf8f809d1f7775858d1f2b7f8cf3bc67c2cdf38ede29b4363ab61febbd5cdf3ae2650cef53d6ebd817ec6cf53cff9d88ea3f4338cc74ec4ed6f7b2879711e5bc644796eef37c8cbfe7ebb)
(br 195
(br 157
(k2 7 20 0x425764f95467d5da767c5dc9467e3c67a2c67bdcb39775924e6f05da44e967952cfadcb39cc3fd67938cfabb1e8e9ee92a8c66bac59ed692b1ec71769ec5c8ca5692a8aaba533f23a94af2ba9f27ba1a3f6cb4f)
(k2 8 21 0x2ce506c6ac95989c2cf90b3c4d4d9f9d6bca931d0c1d9d5785dac10b7fd8d0d9394d3e50943513b38a6b7eae2c72731d3f44cb3e0cd58ecacaab3cc1ac7290b18ff59ea2bb95ab2cdb06b5a269c92babaf71721659e4e8caf651c7ca2bbd2724eff45cc7b1af65199eb5966619be8fa277729a93a528bb8c60e7e89dbc5acb79fa56f30176ef3d6524c99f8318ef33fc8b89a9a8fd3c54467d15833556f53d395063a29e9f8bb1d27c8eb345dbe490b7ca29f32723eeda6921504c74c85d8bb2b9be8f1eab70baa79dc5bc2c5bbbc557065bb1cb59d27cb3cf71837a94b392167be6c4e563678bb5b91e7593915dbe37e1a638bb59cdf60e9f8f948eb31de743))
(br 149
(k2 6 14 0xf750d971d78328686acf775ac6aac36310d6f99ebb16e398ae6fc9c6f9d79b05dd8e822ee4e58dbe9d8eba18dfb5b36ff24f459fac68e8e6b59be7baae21b369da2e79b56c7)
(br 205
(k2 8 23 0x8f0bbbdc4cf953577504ff55cb1b0ec761464b1cc67e5ad63c2893d8d6baaaf24a56146555478df49d7b595795ac8fb38ffbb82bdac43498b1cfd67b7a270b2c67fe8c89a4f93226b3093dae7ec9b1ebbadeabbcc5261694b2eb7a26a79e71718ee31575da4f1f06191e51c2d1944d275d67ebb99e4fedec98bba798e53e2e49d0b8f9e671d6c1fe7aa3a9c99ac7b18c745831caa61ca494be4cf534ed117054fdbe58d3f8588b42dee09e7aa3c773bccf1fc40c9c47ddc9fa4eb90ed2bb7c506c70b11e85d5c67a9e6f9f263e7ec72ae589f22bc357642cdf31cb1aec7fe4cf71ff2714f8e9a2a0a169f9296f91d9c8df86e3d4743)
(k2 8 23 0x9fa4e23c3fded3f49ccf3bcc1add764fdbe5edd64fd1637ed71305ca8f06b5976b59864faab3f4e4df4c48ebb6c62c761929631fd2660d6f5ad6660e2e28dc616fa4cfe270b16337cff5bce353d7b93e8c08f58a12bb49e26b5e4c89a4e6396ef324a29f257b99a23d762ee1286aae33cf758d3f4f5559482eef73f8993f28c7322e2e1debb75884ca50d3dc58ca355cae29b3c731765bb8c86bfe4f3b30675aeea7c7c47dd61db1da49de526125262658df21fd63b38c74594f30cd137d098685c99e7f2a4ad1eeb730c5322c1fca937ec6c707f9498e29a264a5722e63ebb094d05764f9296198e47e9a952a92711ec71fd1310c27e3aeb23a5dade82a43633cc75bfc94a2e7e11eeb1eabb37c45bfd312cb771d71f19a23d763fc74f78594105da08ea9d282c74345cbfc424eb654ed4743)))))))
(br 55
(br 165
(br 89
(k2 6 18 0x2e43a9cc7d394d55b8734f8eb4c87f498734db043faa439b2cd133493b3c33dca33e3a8099a779e6568cf4aa8c1fcd55b9de27546b7cfc3e5179593e829058099a1f55adf)
(k2 8 22 0x2fa7c7a9cab949c776399e6fa4c24d3e6fab42e4e6b12dc58c3cae5967f126871265c99e5b9ec2e4cb49cf74999e279d64398cad92cad865ae4ad499de3b89f4799e8b18b4fcdf4ad26678c65b90c27cf731d726f94c6f9d665a6c46a0a24b059c9da7caaa395620f572922532e55562c72bb472ac7061f2912e6b6394b1d18f91f2cf334c531d5a2e60223cb924c6397c5cadc5c85cc591e7111f0105e771727f136cf8e8a48f592b94915549cbbc2327297d6c63983011dab92c4588ff46ab447972979fe2e63e3ba023f99f1db98ef3b4f9474e560d9632c48996c71fe872e4ef141779fc2b62e65a4e77b7cb71be639dc56d6282a3a50572c19228f0ae42e7e67a6ec6a32b6b99de4799a56d6e67a5623ccd3fd5227eb7298cd314b74f856b1daa2b596f3))
(br 175
(k2 8 20 0x31dca569fe31dea959e7390b99d9c6639e695d8c39b144e57251d5c89a56c30b982bac496768dbdc1cd8e95b264e59e4fac48d88d274fd256c51fead24af59ca264f10571a265894679986cd2de335d643a7eb30e6276b93d56f1473f0fe6126c61bac7ccc6721c73b3cdeeb709296e7f598936389f618be2cf463b8cf5192524ca3c58e53cdc625672acc234e53b58ce35c89cb8d553ad2bad88789c9c5693639982258599d493658936392b618f9809054ed3e2b546df12724ccf23ca3799365c8f35b8939ce5624e7f59986898a34589f4adbe276f356dee09582d055949c814c482ce44abe482a02a8d1482cec7a9f32911b17464a09ca4fbb636a9)
(br 185
(k2 8 17 0x65d3d465b9671b59c8b31ce356c3dc7f22c4f136172f4fc51bcd13182629625b9295c8eb728954895a43a8cb946c9330c7ba2c5bb2c5ca7c61a5248a8253e36465463fb1ca7a76a09f32515851ae53f3dceb27c4a572c72c44890e4fb0cb3122ad278f53ad571a2f732c7ab1c95b0c7b9eb2f39ce42c546658f5639e67589d27d662e48d6288f27dee61b348d9de4591e49aae2e59e28d5a668f7628f74f98611e2fa8e7e1869f24ce93cc46a8ccf1eaf96388f9cca359aa44955a8c9d64fa020e717959864aeae4ae3e4ad6345ceb85a264ee36df)
(br 205
(k2 8 22 0x13f5ecf30c38e9a28ca4b3931c9faf74f5ac5ecfd4e5294669f1b1397196679c5c2f68f24d8e75c4c8d8eb619c71f146ad986719e6898ef2ce362b58acd09ccfd463f89e2c6a32193f45b163cef659ad653c43accc78d90b53dee12263cfd2921c94d3d8646e261fe3ea92727ba372b2b6b1a52c9a2e89966186eb8fa36df27cb9618d662b26799823b95a30dee758fe588f63ad6e53d2f3ccdf89893318c72ddc62dc359fcdf43963678aba3b0b164ad58c4fe1697aaf5b62ceb3cd4727)
(k2 8 20 0x2f74f61b46b7b071b24d6709b51b16458fe49cfc46d471f226a7c9c8da7e899beb338c37eaeeb23e93dac30d4f8d8cd71a3e53ce630e4e29f1b59927759329f09fbdcbc5acc79fb26c5ade8ba3e97bccaa8fd51a263f566cb89f93aa2147672cccf8c8b333d13bd8df25955719554fde62824fd9c80cfc54a2d9313ecd2d31b5969e1829f33c9132c4b404cd9ecec30dbe59cb339a7e45dd63cdee1be4363aee8dcac9592b12695b7ece7799e719e685a366693b3fcef42c7345cf318f2b2168bb7eae0fe63aa4cf28ccd37d17bb87ca5279accb73fcef38e4e33ede236e32367f55cc7a7865a3649d5d4f5bce342d164edd63356f38c71bcceb2a65f63)))))
(br 165
(br 35
(br 89
(k2 6 16 0x10e5c9de97bdc7743414cfe49a7c7badc3fb3c3f99ea312676a16d50fe4f99edf05cc264e2594a519364395c13e9515ccf5c932bb1ee3fabe5d8ee730bb1fd9e5196e2953e7a87f6f8871fce71b)
(k2 8 21 0x36a7cf723c4789950d36c72868733ccb1cd094794a638734c8ef19847bfee60fe733d9be6788f098ef5b8b94f839ae68f118c6bb0e6414735c8735d8c67b9968b1274f90e4d99e50cbb5b996430e9b18306ff399d65ca3d764af26172c7294a67b90e2c61fddab92b4d1314a931c8b4f8bb46cc7679273e4f76582f9fe9f1dc875dca0b1c8db3c7faa32b1ff1732c639ef2f18e7fc2ee63ad36504769d26798ebb23c63b543a5da5298ec12645dab45dc24d1a1a4c828cb7c89518f252e4b7132c5345ea3d4fe4959e4761231d9a1768ea3c771fd057584b768c533c8f4387aac50d2e5be2168baec814bc59554f97788da353b4bd1d1ec8120ab92369980a8c11eff4ed4349c775d9a2409aa3bd8243893659ee24d9e116a545c80893adbd4cf19a9f202ff638b131ccf21cef2054623d6ef3))
(br 25
(k2 8 25 0xb907733d7247a4ccd2a4ad126b114cc5049dccbe0d139a3c6e178ae17dbe23cff0d4e52e4a6265de132479ccef07c5c9fc0764d3ebb2b649a2c498ff29916c709f9599e432b66312b1fadc459266fa6c2c51e3b97239b161728f2b88f24cbe26c775ba3637f4617c4609329a3cb102da326dfe638f531d9e0b997add1737c233fc24cb18ba5e3f5f240a3c478a66fcec31deacfb98769f3731dc3ba649b77a8c27c7b22c631cee6cb19e498cd4f8a35b9737583da7d761fa769ea951d4529f43ec3440bac9b13ecd12a5299b01172869da911be75b54feb30fe6387731ca67f0bc270fe8f18e5701c133dc4f498931b8c72f8963d8c75b92f758c74155f2651649cf731ceb22cc60c6b9678b12dc5ba6c860e586adccd204b9126c70ea5709ba7b3c6f9a28f51851bb5413ac8142499434d135482b7d6743)
(br 89
(k2 7 15 0x913acef3dc2ed3e689cc632744fa6c4db3c3a9023b8e6a32641cd762b8e231a54505ee678cf519aa75a7e870f7829d67aa122de2e2763a435f232da20c27b3454a45daa5dc94cf28cf74250b5bd1f45c2e52a5286f1b0b97b93a8d94cd5769fc3d93edf)
(k2 8 24 0x7a98ceb1cc4798a53a1a360e677779435c84aa3c962dc73b99fe2dc26bb0a6f737c29a2c23cee230178bf435b90c39a1c1ecc5299166895a265de50c5e1cd1e9f11ecf11631b1c2dcdf3ac6fb1cada199e9b0c55b9fe26d9e37d8e5d86f9f28b9ea4b4784fe165f4bc9b4ec572dec626dde17831c5c372b64313c570bd1f62c2314d1b3b8139768f1dcc70fe6391e2f1f287132ff07fad972279de17adc5d88c3b95c2dce6489723b98e669d67f9be530912f9163f90eadb3ee61feafce5a74248dbb48ed3d2f11db8d951929e82c847cc3686a30ef3f9f25cd0e729ee6f98e4f8a6cb08caecf5479de27dfe4393a3156f3bd6e2ed9e6588b28292aec7727ca32642fc5d8ef3))))
(br 175
(br 35
(k2 8 20 0x7cc955911b52a627bd3d171caff3d4d11a2eb0c74e9625298ac31622b5168d98a27d72598ed7589f61b341cc8d23d8e7b9d6b719a335e6729398ba3e4e6363ccc233686a3236c367cb343aae46cfe39546494d16791bb188745a563dde64787f2de7e38d3e1f49b30cb928d8ea90b33fac639996798b371887618e927cf53cc99638f333d4689c9c1727f1cd015998e7b91b4ad8622eb6568f95191b6787ac0626df052a2d8e3d8996788b2798626546194a53b8ff1dd1a17d26718c29dc8b77861b04c71c463bcc993b53e38ca31e4775b87324c990c27711a66994669e41660a7b11a7119a5d1da6d12a750ed3ab7cad10546a12c50b15c9d6e511b95ae68b972259467597379a3e27f7b53e26a1bd51ebb)
(br 59
(k2 7 19 0x518ff3924ec75ad7b13c2b1267305f6f2328b28645946df24e6fadf5b2866fb34a199ae31bf132534f9cab2a6a827bb26669c64e63e30e5653df2768c337cffb792b30ce64ae2e334efab92550461bb4f71232931ca33fe4f1b)
(k2 8 19 0xc71cc7b0935da862dd3658ce628d8e2dd868997c4d96e3f02fa8d6e619262f1c67589e25926a18bb3acf646d632c6959ac35a4cef4bc05e368fb8c9b39a7c50dee27926b79761b99e65a2c4f89e5d99e51acc2567330d4312c4f4f86e89946779965999e3db7c8dadce3359d67f86b7b8bb6f98e37d36318b72f863a191631c4317d2616e2de9e95922bd9166b26e260c12fa4cbb264b718d9e1494f9ac359ec4f3dc3db3c6323eb75984db3cb750ce3519fc45ec6176ed3e4ff8d8bb9f99a3e58e31cb90e34a972629cabb176399728b06ecd11627388713b5524ac61d5d3f18c5bc4d3b50ced7a83746d0922cf509c6351818f3b46ec67328d5b01c9589c51d0c5dc4c1bb0c1b9edbe50d632dd3f38d2b46c5e8f)))
(br 93
(k2 8 24 0x13eaaa9ec7d0eee4ed77679fe53cff638c7ac905b09bf1b59c49cac50d4d1438d97286e1eee33e7663d3e948cf639be256ef61d1946dfe4a5433b4cf4769f633cc77a76eb2c67f98675a370b0a0d8d0b95eac9d96559e9e5baee75c4c5863675c7c3a4a7bfe763d89e85a3f7b2ef5b23e03d1f42d43bb8732b929a79e66396323cc37f83fe52a4af74f42e262b276dde56535bf57057a6a822cb434faf6496768c96527dfe11f193fe523fc7b23dde27c75a3d6f3f)
(k2 8 17 0xb950ca52b50b2ccef2c475a7ec53dc75b0ccb1ee8bac6cf173257bae5133a44fbd5161b87a1169f61872a948a14c9e315328bb1c4f98e51863a8d6245dd628d9e23dee4fd0e5289f6188713c7733c9f59b3431ce67b9461cda258d864fdd6b709f33e3647946568a35b9e628d6650c594a52f4fd5b2373b286174ad1f334f37b8a36189328c8f1cc4f9f58ea90cb95a868998e23d86438b38085330d3e42d162cd5a40546df)))))))
(br 130
(br 75
(br 147
(k2 7 15 0xc50bb89d042ee82f530c61932ff639fe3f9523293a6a99a2eca33fc9362a9c61945379824185e4a8feb30599cc83618deada7c57cfe4cb2c8e8798699a515ee1e5fe609197eb44475a2668e53dd966398a2dd13528d1549862bec5538a723a74d4c5f5fc9558cadc2c599ac4e9231318ee53795b42d534fd3ca2a528686f6193e29ea6ed)
(k2 8 25 0x7eaa6ada16c35acc518a7f8e8fd6a9a24a5833f23b57252c72ec7bb7c8ccf4a1b940ba9c9e76f8ebac4a4c13de730d1d717038d6662bf54558ce530472b1e3aaba2e315d63f5766fcec4e47f9f982c99ca45a7a5d9d6948eb6fc4c06162966432ed3d58ce59f97f7593f7fa2eafa1b2b09daa73f5acff4acd145e3a3de1a4add66f95b85d2c3ea7e3d4b33acff23a72aed7d3f83f9e73f0c49d6687fcad4f0a96196e66cfcbb23b4114f80d344ece54ba28e33d62e295016086fbad2b3d4ff86866cfd434363321))
(br 65
(br 165
(k2 8 24 0x1274954123427515ea4ea722ddee748e17eb1c16ee165b94ed1ea54a4265b5492b3449a549cc046396ec10b747a9431c817a93a8099e66a9c2de4e9299ea494e54996d10b1d6d0d50e4e9c95b95a2ea4a3e49d3f909273ae4a37c8131ce980aec3992753dee6099e9f9466fade334a71fcc14e89394edf5bc371ccf72a502434a7758cf5d8cd6aacc3ccb75ec5bc749b24b014ac8fb85394348fa4b1942c8cd0dee5d91975875cae2e1d73f45d4150c8b304e53cc92cae42495213cce13fcbcba4a2bb40d51f63a3a5d98276d064eb9)
(br 15
(br 175
(k2 7 15 0xa99cc94df434e553c92bf5434ac95c5c336564ad3a9487f274b33d41fdeacd9f89d4e49cb36fa4ae1aa7a2f21257135bd293de86a0a7a9ca9e9da327ea1a8bd14a2a76abc7c95861d4d521cde64ed7654ede2ee2630cbb2cdd727)
(br 185
(k2 7 16 0x25690bdd4309f95bacb7aecc714394bf490c94b3a3f3b14f6394375a265fe565d99f3923ea1b7d165c99a9d8c3928df3dd662cd46688b9608a35b9215458e495fa474fd958a93ad43335193f48b948c72dd76276a321e3f3f)
(k2 8 23 0x13f48543395274f69e8eaf68ba7a92a26a9a564e6e2639fa1164e535444fec6638d1a4a9e344a75994f5c9fc7c9faa8b8447e4ea8a1aa19c28b9257ea54a8a86ed176139a290a4e6792a548f5639962d6bb5e5255b8c737d273ad864f53f76d549faee86ab93fbd9293fa7a929438f943939c650ed630dd650de624b3f53d6b8983dc2c7f9fec62ccc7a994353cf74fd6b45cfd47c93d4d2a29d534744f3fe7649c93a533f3f53b76df4b1865d8cd150deeab986459466f895d8d8e2e5d62e4b723c9531d77410b94a6fa9da72a0939658b99e97d808a56898ec10df90a3a8ba7a719e6759fa89943a9a4a5163e2c64fc2c61d4c42dac58e17610c385d6cc71729b47cb73ccbdc4c949eeb5a3a8fd0c6fbf67e086b92ec5dc344f37cff274a9b1c61bae4e226b92ce579b)))
(br 60
(k2 8 21 0x42c76433f28727694ed3f43fa533b12993c34938c239976899be859da3f6528b87d3d64249dd62e53a485ef4109fc76a6b1a929d86fc9ce72525250e4214e63a8261d4d0b3ccff3ac51d0e4e8b90a66ae4a50e44737ca3232bb18e6324e7f3049b3f4a9acd0b14663ade7f9b1764fd8e21b367b9fa758e64feea31eae31ceba2cac16f2b7b946a1a769f8f7bd8fe485162dd764fcbb21473758a19d72945ede335fa485bf731ee9d99a94921519216f9257e9ca4a5d61ce563ad761458cd4d3f3ad134854d277254ac54cfa929e69d84a495faac9d689d064f5f)
(k2 8 19 0x2c6a9a9e85c9c9cbdc8ecec9ca3b1345c2ee871f2732b2529cbf458cf79c9faba927a8a9b2527695a724593972977492a6a1c847e9761eac72e59d0fe9d939279092731cfd609274952a2ed393f5be2df274ad437b9635bddb41146938a1d5c67946c7c9d6f272df14f13a98c7c9d3d5dcf359d575ad0bbd9575d8df458b91fe7bd0d25b19398b8abd4e579b11e2e5fe5d9276f92766ede59bac2c72ba2a72a992b7ea269d88e94ef7a78bfced4f928abcae424ad438b9454ee3f732769ca8672a428b9d64e4eb959177e8fd8989ebcd534ad2924b3948453ea74513b92a8a9ed6c4e6a6a0a7679bdc5cc4ca9d8e4f5f))))
(br 55
(br 165
(k2 8 21 0xcb092adc712550129c93bcdea38596c715b9ea76929e69c9fa49dee4e6168f8b1aa4f3958a3146eb809227ba9c754ad6327cf3146b726e7ec51e651ba47a893add466590e7f9e6d108bade7295a7acf0c611aa3628e64f8c779a8acd039c9ceb5ccf3ad9fe92a0265b0456d5f1fd1f3994e2031b1ff2b47463b94c542c495ef1948429e56eb0ee53c9c1cd1e539da65937534981fd3e95ae67ba4ceb10c732988eadc1ca9322902c723b0116f0b1265bd8c8da3c85a1c5b9ed4623a39bdceb22c29a9c93c84c124aa6a3b192828cbb5e6b9093ae53e1cc39a4eeb5bc39c6d6e3ad0e2e5966887f3ad9a49d9e13c8749cd132c67b354619b0127cc132dbeb3)
(br 195
(br 91
(k2 7 15 0x85ad65492179a2e8ca4b3f2776344c1fdd72b2767328b3f519827694f12cfe29e4b9d851ae5ca57c7fb193b4f93f30dd62be7f9594f58d6f27d3b39c6c30e9e4eec679a169599eb7bdc61b1659a561cd3e42d3b758b3678c33597f29c3f3f83fa9e2727)
(k2 8 23 0x31c48c9d8b534ed46368f26384663625b0e72335277b8cd3f80a71b61a8cc75acf344ede5347112d2b42a9c73030a8d4e8f22c9b11b4ad863f8f635a7c60986cb33cdf053186938d9fa37d8a30e4230e4e29c752449b27cc57b8a73149f758c34589f31c8f398a705363c6cd158ccb42d3b1223ab15467295131d394fde667aa44ae7e63863cad195ed4f90895c7519485ee486164fe2e31ceb89a3e4e4cf29d6f072a9d0a278eab1c644291a7f14673232cd18f0b0c23999a9f13948a02b18ea728534f996a90c74994f2b8d84ad4eeb0a6f708c7f046a30ff1314ecf93ae4506a6516363ae7649dfa9093b80866a7c8529e7254d1b4ee9e24e3ad9a368856fa023ca7c374e67e2054649dca6791b37c8d9bf391be6528ceb3a8a33ade60854f8e7272a656b3))
(br 175
(br 60
(k2 6 17 0x95a771b31a6da0aa25053a3b6765351948afa4659b2729ae52374911b27525c0af666aeab7aaf1f24e4ed149389d3e972a2c845992295bf43b4e52468aa4a570d1f2a0a567ea429fa8b29)
(k2 8 21 0x125276a9a327293d79a9a92c9c3ae7a9dc4d173f49ecac1ce8aa7a927b9fb290a7c9e8a5c6525569280a4a95a9b1b127a2c84aaa9a3ce4a496364953aa494d9596b469fa495daaca769e8df4ae26465214068a4ae528bcfc4364e90b46bc90d336365664a5e69a959279e9259f9fa8bce4a728d2b629364f996639ca30cdf31e0231cc3318c53ade632ce6678a32a4f76883954e9ca8d634acf31ec7314f271dc39a6ccb44d6e12329718913accb6088db0ce31c75b0c72b49c95c4c8da26e527e9393ef310e40986a35c87f0aa43aa4c11b49f4e45ca148da3e731d6cd24f6f0e64f28ccf19edf5987c9293b4952b3f55b54cd193a2649dbe7592786951a4a2e1c2ac972b89ca8fa77412930d24b2724ec18d927a291b948a4cae424349dc95675255b53d214a492a1b2b2574d24f3d283173f673a5))
(br 210
(k2 6 14 0x1574ef0247652bbb1ea7c6c7f952eb27695bdc51657212aec0c948d8c7a799e7bac64aeae61a2e2374f45d4675ce446e76b1a4acd5bc4e6a6df)
(br 60
(k2 6 13 0x59b348b28c8d9cc66b1c66c7c8ddbc92a3aa4a8a668cd9dbdc9fb9466bf4232859fa4b212161cdc32b13b59a7edf)
(br 15
(k2 7 19 0x5263ab19e689ca45189e28d9a1865cb35d64585cb358e21582335673f29e47e4a669cc9f9818d9fa7ba5246e3f3b16f2b13f27a9d215bc7f42d1345dd645a767e921638a728cb74ac80b1c9f8d92b7289da8c5c9cd594ac9faa2f313ec37baa461966df0e6c78fe6399eabade15259c6d6355d17a78b36f8a91d6929e6b918a61bd461dbc61853b154753186e30816393e5bc04b7c5cb32fa8eb067f39)
(k2 8 22 0x1d67f3156b2e59a689da309fa728a345cfc63d3c668c286a32aba42a2aa685bdc66c5c3dd9b1f4ac4fd214a50a60a571b3025b9cc1d69d13ca39f89f9fc9f93c9fcad6327f571729d14667b1e364fd167293f7baa42454f344ed9fa928ba276f13b5993edf236475535fd0d3f57759d579293b37ef23ae5623b5142e2e2533f61866c6d4d475631fd3f43494a4afd3055723ae516e639cc8e91a7ea5279bde9f39)))))))
(br 165
(br 35
(k2 8 20 0x9b5b926c73344b1965bb145b8f363a8cada948e96ec1394929969f16e6399ee916e65a3a54b4428d6e32d4aa18b7799a24d0ff6399a679a34918a63946950a94990e528cb4f99f0123646cdf7a91f3991e4959a7591f27e1a1bf0156cc545dfe3d5a234692bb1393950d2733d8d8a0a2ee53863a4e5ea79a32759ee3d54122eeb3ce426051d93860d05da3dd395d5411e7273b4b19e78d236a31e72111eeb20275d4e4ab910e28cf66f93e758df5d8ed3dc8d93e3ddda67c9493b7d173f87b1dcc657ce6b3)
(br 25
(k2 8 16 0x18a73629eea758c5ca6cd1172c733c2f9364591e4c99ec1172430c72993e116cf31d722e4a747854ae4be314b94d9a22e49b14cd117c8f31cc560a4c4fdd64dadc4f8a62fb2c33e36938ee8fa44eb3956e4598e659366304fcec5f4999e639734788617f265b94e31aec2e4ee3f8e6318a75d8a72f8b91cabb314cd3f51e0bb539fcc726c5f32d1a2e4bb3d93211e8d608bb4e4c16791d2ec53dcc773956ea347c9b3043f3b89e1dd721de361dd9e258a7318a35b9d65d824a7ccf2946a8cd80a0475dbc408656f93ebb3f8770ca4a9aa5c9823899e7f29d26b3)
(k2 8 23 0x15f2ed6e62a2ebba9e7f9ee2ecd13184618c86438bb2dcff23c635c9be23d9f4331c1fe86479a2b9a7c286bb18ca9304cf31e7253a7692a2c2de865c99e7598e9b16ecb183531254754190a7a39676475f246dc23d5da2edbe4851d2edd65ce8a495fa202a73847fb951922e53bac2de7f253f44cbe45db7e72a312732cfe49ce64594614d762dcbb75893cf5258c85cc9e8624ea77294149d2b264cb34642f31254e5274fd0e4d87b4f8a62dc9f3997610e3993ef728cbb13cee0e69f758b71a24390c31bb440a9c36a7c439ec29cb24f8da3a8ed318633b8f646da25d8fc9b16eaf93e730cd40a4e3a94a3d8e64f93627e9e3ae2e53eee533f87b334a528c9b09c4b13cd533dbeb3)))
(br 175
(br 25
(br 60
(k2 7 16 0x214bb95a771b51522868ea42945b8976536563b64a3b67f270bb8da4f2909f86bdc1f5d686c848ca923ea42e51be2ecc32ce4ea1a5286afa9d9b44953e5da3e94a56a48917ba02cd24e9da36506564ae52fd)
(br 15
(k2 7 16 0x47cac63a8c7f0eac122c3aacca7524b98da7a95ab69da4e2354e4ae2e46d273053f898abcae3e911ee23cb722e3633642758a6c6efa9ec046a98e6090d5c94176916e51274fe267f946b1a363b59e6f92b4798e8f9c65053d3f676bb08ba1a563f8f68d8f73b9633992b50eb60e7639d8b333ca732cc7314a9a99c69f)
(br 195
(k2 8 20 0x28a939fb5552466d0d4d4fc9fcf49dc351724f1f0cb5254f8da829da524c94e8ba4292ce40b3a9d353f3367292a7a9da3f012a690ac689a8649e768f8b39eb951b49cf7a9955b191ba49274e69eab93ba89275968a9e859c6e7e46c73909277591b61a3e47d21a191f71a7c8da4aa4a7aa89279f929c9aae4ee72519867193b8f92775aec7e8b31dc3fa3c43186c78da3e31e42186b197659a7cff4fe4e16f1b7593f3ad4f2b)
(k2 8 17 0x4a586e589a7e4fea72727f1b53494d2493a7f632769f15594d0c2ed9b2123647d1b5da2e8c8bb3aa1a49d714f8bb90831acd8f485ca17291b1d149db1b2513b92a3f01149908c79fa4a7ea764fe7a24b3f93cac6293d3d50d244ba5d4553a88127c555d49a23695a29177e93d45dca24afd24b3d528429ecc31cc711fc8913e81096996698d29b21435a322f2b10d90e551b3924a9f4a53d246c6b890d3f68a2ee3e46dd64a4ea2ee420862a8437e983412374924f3d3ac60c8656515254a51f7b93d4860246d0d484a0a34ed50cfd7288ddf48dc5d3b50d2b4f49eca43de1b253f673a5))))
(br 195
(k2 7 15 0x63c0527015c9015b98659c6c3fa2c3f98e9ca7f2b28c95bac4fe4a75bcc9cc9c0eeb38098a6089663b7c46e3e2e6429596693b944aced23cdf5f4cd33e36758b393aec1fd1b3b5662e5763b5d63ad8663925458bb3b48d4e4a91db7d1f53d498c38f91b22dc69f)
(k2 8 21 0x2e9f33d3d4c51f43ea64a7a4a8ba7a8fa43010bb61b3461a9a90a7b2b1f292bcc5c96e59b544852580a7449d25a68ba9caa6275f2752565cc348b8faa9932e528a7ba4eed24a9fa3e49636336327687f86a7c8f9da5dd05494653b234cd43466ca6369e929a288fbcdee3347ac957d2750d50cdf4a64247c59cadca256c3494df13fa699b1b236719ef4f19a86cec729d7179c8cf2ec2e5763f9e69f17cc79387c9292b5d54d5951f23f3b5c4c18d9417b9499093b8691fa290da19633967a2a6a0c9d6344d174ed49a8925176ed9489d534c345d43434bacac6fc9c95aed2924f3d13d7a98670c9673a515b4669a46ddac991b8691b668e53cdee55d2b484e64868a4853b6f8cb28cbb2ccdf1bf3f2832b1455db0e4e3b476aee5279)))
(k2 8 19 0x3dc7f23c9f929173f1871f2534531c9fd5c3ad52668e6ab98f2b11d33e4a4953e668a38fa8a336862dcc7336563fd1f398594aced3fe531b11e124b94f84ebb89fb18ee5deae27cfe4958e7f94367aec4767e4fe56a7aaea29dae513e9f89f9d976df0eb30cff95a9e92845aa4c0c9492aecff26492b3492b448ec5e7e4fd436fc84406aa8c9165ca934d8d8f592a8661a2630e528b94d30e5630cdf1d7178686fa4a9d3ad4d484c313b29be8b330c4fcacbb24af333d1766875a372513fa7a4a75a7c47c5ccf30e3b39))))))
(br 75
(br 142
(k2 8 16 0x11354c272eb47a068b93e7fd0cf70b1ce6e24e5c2818e154e7a3962e186f750d03949498594340e9b3f1459ca7ea9a9a4e6167fd2d091674f4fe06a593f355da2f98e4fec67091e294fd809e64fca5355de3bd0923d1775cec1099fceddab19ca749c2425e6214fda6949395d6524f37bcbc58cf7ad9ca419fe7796754d0d63d798494d3bc754ee7e2c6e3344efa492f3bd3d28d9627ea51d58d354a6bf4a6d1453b1460ae270b945e3b4e532d293ac6abcd4d0a584bfc3cbbc8a1deb1204b720ccb10d41a7d66166d5186ed2b4e51aacb3047fb34e327)
(k2 7 16 0x1319fb5486c9c6aa546ab344264ee115b411c27bb14709e6e513f5367a48527405aaa51625064ea6a72fd13b4fe628990279a168ba1aed32cb730cbb23d3f768ed7e8fd7f94d3b59a2958a63839c348f31dca3b4c73f4ffa08e93cc52c84ed162cd26c80b0c459caeb6acbc28e4e49dda8198a669aa3de7a3b67e334ada29272ed034fc9137dfa1d66a9e48b4f57530545aa876c9de729))
(br 65
(br 165
(k2 7 15 0x384cd3546ac5ca29aaa522e9dc9431dc285b949395a92d946abcc3cdaa709feced0493acafd0bb93ac27e9eea1a7e4ec3e4edaa798a6cc6de859258bbb5765191e7b8b9538bb2cd024353e3adaa4348f354e14ed53b191753d1f4ee8a3cdfe27cb7858eb334b7384f34fe9a51474bfd6f678e53a58f1d)
(br 195
(k2 8 24 0x81ac68ba76e52a325166a9a9ebca9a38bf407ea7a2bacdf2067e8e26fca443686f7125545494f63aa7a862a33b5363e599be89c248fa9f211d694a3e2ed03479ca0f8be2295c72a7c3f13e8b07147bac23d4675a066f1d329176ef206b78e838bf58e18f1f3a62e4a5be7fa163a4ff90cfcb18e27f9fa72a4aa29291fb3b394edb293b3b6f2595e61daa72dcfd2b6823b4954f58529452b34755141917325146fda685da9c5d91563176ef30c9327cb7146f70452ed0a92a52408ed5c8ea8190c2ec8aeb0c14f9cc7296eb294e61a4a718e8e13a4eb3cd66908eb50dbf27)
(k2 8 18 0x2b76f5ad631ca84a43432caf72f689d4c9cbac8fa3a94c0c29e3a729ee7198e385fe43863b959e604a35a58d516526094379c9ca6822dab715163a29cb737d7b53e2e50d8e0eb1d7f83be3a5121c75a98599df1d3a4ad31cbb94cfca7894bf494c0ceb28b1fa1a1642cf35dd4d595539c8ff849439094f3f62e4e50bad90389917928c74249ca8aeb9d9555154d3f4cd4c5293dd393fd213945388b618a35c9de28d660ae8f5d9fe18dee2f9175b8b75ecea22c754fc767f7358ceb40d514fd459da9e595537f8ff6a854ddb4156e9a4fe8649ced79927334e150d0d494f39c8d5908ff354f33b4f78f85f5cb214e4ed3f50d28b258b8bb176babb565514b2ba4b2ab4a8d5476b347ec9493b84a8aeab2c3481b56535f)))
(br 55
(br 165
(k2 7 16 0x16284bf525314cd204569d2d51fa911ab011aaf31179e9fae5394c549d25518b94f96e31525434e6435623959e63856a8cc56693b818cd59b845b8e55c9aa4f8b97995a2de4e3ada266962ed0d52ddd68685154f0d54d465c8eb7f94d4bd6f3fc8fa8ceb0bce61825ca8c734789f45847a8d9e2b6e963875cfe1631c7354ccf3cdef1d)
(br 195
(k2 8 17 0x55563094d4e36ed40c4a5db1327aa9bfd212a739038a53532a74d60d6b58ce393c748ea531f039d04a393ad68fbcc46e8294a3f0b141799d6394fd3dd094e6a624f531cceba6875d3642486172f1516396f172364891b4e546638d546e02405d6406d642e3a1d447c74ea76abea30862d0fcb8ca438a2c56b1ea618ea346dca5cd7b2dd5338cef26d6b3ad1b071a9a9efe46ceb57d0b1d53e1d517534e14a6073f19e3956e7691b6591d608ed27cfd1d4ad58a261a229d8a5cac623a8c6b32c51a6c27a7c67a2c46aa240962c7228cf2b4cb31c56ac4ed1dacd3ace23accd2dc73598ad3352949456bb449a7dbf3b)
(br 175
(k2 8 19 0x56b85253f470bb48125276dc476b544fd228dd3470ce44a562709aaff2769f12f709ff0109f3b676a9b94709aa63bcc7592f79ac681a9f1713f58e5e86a8a49dfe4be9a3fe369294d79975594d54949f16665b95da3b4ad5451b5c4fd516536950423517a099a3f5aa92858d361a4bdca27f173f6e21ab3d7992f394cd2b50d21a66bfdc219ae13f571596761c2c32c4fd49481356521cab932c65a44e1424b133c54b0c4fb35da1f145435aa66a4a7eae22b65232ccd28cc32b5da3356279)
(br 205
(k2 8 20 0xa7bb4ff514e147d033ad09484a79ff13495393cca7c747bd6c5398e49a06759beb19537f856ca50e4752933ce15dd4658e9a58d297693e18f6379c9c8da72a6a52b3ac70b2b6b1c5c394e19c9fa7b8eb31cf35364e172c73dd16534c72c6432f0ed386822054d23ceb5f4ef29d45186e10ead531e3a3b4eb2cce144e5e3dc8f31cc6385fe504c342d4d43848bacfd53ce90eaf710e599be63ab6522e70344d5b42cdf31e2f3f)
(k2 8 18 0x16f4e5210dc4f47c94cc5294ecad5493f7f3949e53c6e42eee4c6de386731b273671d75b2f72f12f3ccff53d8e75d8c949da8eab69792fb1bdc4c69e79a53032ce8fa36df0a9c749e9da26458fd6388b7b88531c8b38ec63b5298d8ed215254e4e514e48c7546494e14a606236a3394c1184913348ec24a990ef70a92786eb7a7266bac9294694c0c639266d1864f98e31e2e43a768bb4939485256f8a33f4e538d0127cc73fc66bbc334e55386e458c2eb0a35396e459ca4f12551a5245c0c94a06b1bdc30dda7fb7c3e1beed604cd3fc76cec8115ab140c56ca4518c5539866693e59c74f33f)))))
(br 165
(br 35
(k2 7 14 0xad385173142cb3b4bf1aa6c94a52eb854a7fae284a1a7b91acd29a9ed042b64af3031636ad70a1ae51ca8b9de799d26fb548f9d697a7e2ddee3de02638f76786ad3cc779901425fe3ad0974c74435de6790d6faa650c8b3ad614353e3bce60eabb9f90d5b89f6a89f276bb3bccb1770b1d452ab636ed)
(br 15
(k2 8 21 0x86a8b1d3bcfd23aff2049c92a92a3b410737fa9503062bfe3af31ded52824594f0342491294eb42cb38e9033acda296ca5691a474758687545cd57eb9458b7c2cccf8eacab89411288d54a86f70a6c954a1ef5325f6f514ff8e8cd778f36a8ef7e8fd729bf0115a16ea3244ad37d8a314e6434e54587b4a8e521cb74349f235725896637d9e29d253954a3fc9f3dcef33c8f668f33958ee10df599022dd961eeb3318b3a18d556865c354617695394d547c7bc945dc9d724ec8fd049fc94a92a72728293d0e3649cd53bccf3dde6ed)
(k2 7 17 0xeb3a52f52b1a62a03411de759d2d529a6a97680a7a86a046ac2c7f9d424e766aac466b3c24ee6a98a637e8650cc651a1646dc4849d27ec5c4f68286a16e5051bfd8a5896639a067596e3fd8e7bb841d6b76a8e558d725895a435762dccb4ecb337c7742e36ed11f4f94e70ade29e06354b39fa02514d57e8713f51e304d52edd22e48f7b8e9638eb3de16394ed31d9e14eeb33dff1d)))
(br 175
(k2 8 22 0x1451daed31682589c2868bba28ea4f9cb2744d431138d9ee7f94193a8b311c298a9a9ecfc49dfa70a1b391ca93b5427f439ea26adc5c66a2ea09aa72c84a093f28353769aaa6a2e3d9ef251ee93972719aaa0a76504e1638ed3dd633bd46282e35d876aee263543f17dd72f163938ad3f54d8d8e98198e758ad295ee2b4fd494f79f9553f68a23d253b4b71daa71bec5335761a28f3b4eb290e34369a4098ab88a2b349f708e1a08ef92856c95e613e8b45d094347d72863c9d3f46c8bbac63bfcc337daa27ebb47d514bd093345db7c75262ad09fa0c9c84c5c93bcc97aa6f776829ebb76c6cf749d0d40d453a65247)
(k2 7 19 0xff4a636a4a834f25367475032ee8dce480c7c98a8a9c9ef5329e7fc84a7a9b17282a9a532506fce63f5b27266a631308fd15d63adbe458df9c8eb728e563892bb51f4a4e93fe373b0f79090d9ccbc2dcbb27dda335c24ed8e4ed0e3b62ea28c57f8b1c9652424eb13f030dc4fa2cb324c23ce22ba8c5bbde3b3f))))))))))))
(br 75
(br 150
(br 89
(br 78
(br 57
(k2 7 17 0xe9254d13ec3d4ae3ab2c7ab547aadc5ba6c848cb7ab1422ef5a5a136d21ee3080bd517a09c73b2ae9db3438ec6c328280bac5b8c10eab73f85e3dd323dd8635861c3dc66513997a827793e80c2c2c3732dd0d3fa4e3acacc9cc53f53e1827f37a96478df7b8f787a172b)
(k2 8 21 0xeafd25ed125c368a3f8889d4faaa87d76a02cd1173ac742d0f9669da5e932371fa0facd404eb0914537ced66bac66a1b050fa23acd409261f53e4ca125eb1488b544446aa04f91bc6542c9f668cd629523898258a543bd3786a7a80832ba5015e8ad6a85ea052a4060a1d582499a42c49f3eced49d9a0eafd3e9d62058a1a5260b4ed688c53453212c992c4815bbd427e83588b1338b11d82e1d4eb31831bdd6f38c8120e12306df27ce312ec61d6834992b42c932185742c8f38c933784fcce75c2c474af6f0bc21b8c3785c37a3cf70de9320cfac318218281354678486f5b91e61909444c33c888c24ea07cc36f8f53a5da44481304753e86ac24c323c889d461b7c7d1eaed1a83788ca598cbd7d82b9aa669867542c5b9ac7d304950ae81258cd3d505354bd17b01314ee9b))
(br 106
(k2 8 19 0x32adc812a432bd69220ce27687520d522a66e195decd0733a95243ba47a9494859a54976869d2439743890e1bd0241b0c54906619b45bd86438da10e6e778e699106588814ddd23a532132e977af426e1a61b045e9622dacd7d8cd6f8c25ba824c976ad11d9b9d6399365689921ddec50a9265ea84a1e61b2c305111bd413ed3145d0e46562a7909628eb399314d8c13ac87939967a8a483d38a044d1a440924b6cc4bd2a4409e43890495d4440a7d9a5bce327d0b26d8695)
(br 113
(k2 7 17 0xad1622c6228bb3484b150b0c584a7c6299ac31116291166a0284d34163293152a8595afd3f4c5618c31f59a5da2e6887d444b1608c34d8b144676444b1304fd454d184952811297ea128895b41171618d2a2976689fa9d92b050c184be47ca4ee522e9b9a2a499a7793e8498640a031d)
(br 134
(k2 8 17 0xcb4895a3ee22445be858df4f8915bb3440b1488c5c94c244a8c57b9be748913e9fa7a926c31869495a7c9ea349ca9912f266127295a88a6261b047c9ea62a22d113e3e9864c9ca2452a858de60c142447d4de5ea4909418fb858d24c90b758836187514877cbcfb5bd0b30cf73ac61b7d2a4bd5abd18639a8a5b9a27a9eeb796e38b2e9ba16f92b43aae2f710715668f5425762edfa30dd23a4c35e91723c9f759cab1)
(br 148
(br 50
(k2 7 19 0xfe8162a82b88fa5b986a91eb451c440952d10d13ea427ca2a829fa84a6489ba44c99a690bab116240c64265a2ed102309a23a5322060a3a4f2464fa1de811f58abd0df8998676a12c124e4899a8e9a26f9f67b84dd55f27eab4619fa82936549d68a95a7a99a2f61230dda95)
(k2 8 18 0x12d7a588ee0daec3f1d70b0589d47e7f0feb71ee7598c6f30c555d24884385d48c54cd0eab10ea9b11545569fa334bd7685ba9243922cd24cc332cd17a85e9e4931447f1f4872a58a162f53acfb1ea6698b091e448a3c7797a7d0fd5ebb49791e58c646f0dec34a95c162cd7a98261a7a8c9a21f60a2b6827487acee2a276ef3ed0b6292330ccd5ad3b42cb14a868cedd6732f4c11e5494652aaaa3a8a9197688a3a4eb829ea2a596244f5524b12aa752a4bd1f59a20a953883f8af3943d2f30c931eb0b1bf551363ec744caed8a18abd264c1145192c5a281))
(br 155
(k2 8 22 0x49c8f28c4911eb72048353ca3668cd12cfa1be4e13f277b89f4395c52cfb2b9be76a6c3e59a8ea2a829dacb936431da589ee8ba767ccc4939f70b08685c4c58ede859eec31865ea4e931a26fa2e7699a61a16eb0ed3e460e96a18fb1d42d272b90b4396f0d94b4d94b42d3b26c8642e2624526619d63b1da3a46945571162ed8e8d17c81e6cd316ca5712658cf4c33b622126c582862baccd65e5e4752f17b4f264f33acc3296874158f57dee23d6b3ecc34bd1722eef859943dcef4bc97dbd17a5a4e262ed8596b7d87bdad8642cf79590b759cc136b16f8e6b5b1e5ba5e3089e3790e488fa3b53e2d6c52f5320e6eb8b91349e9e6b)
(k2 8 22 0x849d6b73b5133d4a925476952b2a0a4ab345d8bbb2a9ec1ade44e8222a5744d3626dee44c7d85af43d5da2f52a729d25b98268ac48bb0685b0c4a99a43a4e758b16f87f3ad6e244c13e8c16192f7b9323bc56adcc31bc99658cd2b5a22164d1e49962848b34bd1a25eab4308bd48aec20d62951ee4a9cc30c2c15a575b98a4a9362f4fe399f45896e6f22e89a6445edec34780c4435b90ecd32c953149930c6b24d5244d1920cb73bccab686520a7a194d1828ef3eaf4cb1343511465bd43e5ea0e8cab68ea9e8fa54b342459b0110188a265e8f28c8cb328bd779132f63ac51767e9ee829d23f5f25bcf7596123e59a336027aa550345)))))))
(br 86
(br 99
(br 111
(k2 6 13 0x15b48d8350c1a6f2209e54652d0632ce64fe56919f6571fa219d2c191b1323a47439a34d53aa821d5f21cc362362e94846d8cc6226ff5e9aca19fa91a270b)
(k2 8 18 0x44dd27a97a728bd97abe4c87d3d6529d8e988d3c88bcc9494a72bf4276f515cbb11ae344491b9499a79e68b1133d4e552d3ba79e685bfc0ea91982306524cd3cfa53c419a576264deb8a5e85916f90d2116bcbf54a1f513748e522c457f8e94c913379223fd2744de64c4d5295017c87d1e48b1173b5cc3798c3ea0c3ed0c899a43ea8c244cb468c67c962f32528ea16457ad045bcae1e6b7d8d3b047130ccd608b799acc60d71365857918f54fc8f44c8cbfd061ce161bccb20d0b5186b3cc830cd2328c635d848ba5c7170c6b789f5bd837f89e570bd1741a465bc9f9ade60384fbfc36858837189b2c6799ad231cda31fe51c2c66b8d2a2946b27d0b38c7ab3483ad9171c66f1ad3b14a9f1c70b9b89f43d96fb))
(br 93
(k2 8 18 0x7f8efa79f56b1329129f0d29ef51ea7fb542665e0ec505264307dfe3fcae3b8ff7785745883265ab4b21a4be96d108746a227c9aae323d17129458c29182f8fa438eb8d2f5111c6f9a78e3b58bd52e1a0e3a0bfd452f50d52d0b4a52f8b88b38d1e3ad4b44da2b69165711671bbc4599445116612827729e3b1ff791176b1ded11de2fc3471c5c51a3f465906abacff44c3b335322945f2b88b4785f3fd0d23c577a88f3fcfd59d0d4bccd8b9173f5c63ada2b1095688623e88b34465476ca346d62528f4c8997f8996a83299ad13fc5dbd8b74bd4b3fe2e38e46f3)
(br 101
(k2 8 19 0xfd38d4a889f2593346f1ef1d059b1bd438cde93b1a4c93ba78937d85c3351d87e0c3d45993c8c7aa0ca0a027ac4c778d15061e458d6aa9277d8d17ba2ef31267aa2e9590e9186f66a3a4189d89b7c37837d5d273de763d6c61be460ae59515277d88645d3b719273d61aa307d234752b9be4387637a165193b7b9413d96e6aa6c29545444e6a08cd7c8cd8690d988a2bcd0d3e5ea4453a2774f45cdf8e848a4cf30e6ef1e6a51ec9f1172326c77a0dab4b)
(br 91
(k2 7 18 0x3150fa0a1ea58f643d372314b398de9918b6b16339b3439dcc2c6d691916a09368308b26507430d51be823599a6318a31653130f794a6e2c91e48cde6aaf45ebcc4d9aae3032a0c94bbcf7488917191338d0e478f952879c44f96686586b441068f58c4f38d2f1bcd6334e652c5f17)
(k2 8 22 0x7321ca510c4edfe7ca3ac11834314a1f1266095c60a74b10e6f30d24ec8c52b450d162cd20c56cbe933ece6164ff1d8ca378ff21a1621c295de7d9646f0a537c6f2fbfc164e67f9dc2f90d8a5051d2346520cfb2b9377c86f8dec5634f3948e545d1d58862c44fb3461a1f6b11bd5b3dd1e4351d16f3490e498ee3ea167dbfc7f8ae3fd06911fe3fdde8eca423a9315dfe94892a507d95dfe52a3d7a1be7dc2c3a962573cca790d9aa317a12a9bbecae1f6bd7b941ad90b6f8df2186f23cdf58837ac59a9b1fe529110fb2c8de7cbfca54741f6827da6c52b448ea2af3136b1518fb668c5458ff4750b8ba1ee3162218de4c9e6d5)))))
(br 98
(br 84
(k2 8 19 0xa33f4f722c19546df146e90c31ccbe165966705f39a6411ccb398ec859ee7b0fd52a0a40b8c4c8cb399d25e9bc1bd46c70cb27d3217d86238c371899439160e6cb4097a31ce31cdd2226815b501184f6431d652cb978f6438a21fd3e252cb409c632daa5846f3dd863552f638809cb114a485c1448b54220ff3a88a1f58ea311c7b354518753db0c354be630be51075619aae31e9c42c2c33a94a2c83ab0cbe5850ea58d5378a563a544987d4f9c60fae3518a20e33ea8cbe0914997a52a8cca1323a9467d344e61c64c9274f45cdf0991f54665147411647a32c4fda44fcf511458a34abbc24d29275433fcc718ec689963718cbbd8939f84ea7ce3c984fb7d1618e68a7ce638d437b9ac3f4f5529fe748a571a5228d0e1d622274e95e85ea8ca57d8a563865b7c7b3a502256c3475aa5054f72a6c898e64c8de8f)
(br 91
(k2 8 19 0x6144c57057b1a94e6899767d11f430a547b0c431969f0fa3993ee30e631d1e219967199413e7b0b2730f53a710919c67d30ce68b8de32886659764797c1c43bcbf0b3989e3f90e458c242cc34785f5d88ba1a2611f6332d1337a6423c33195325298c5d8b0d8c593ace6b982c9ccbb38e461c58e1c68d2968638cde1c73f31c9d8989927ccd44c86264a5319ac48dea74a2644cd644dd6a1909318f52190b6194348dee71a6c3e8711ee7190977c448ed351a186823c88ea4582948ad91aa19c65f3060a17cc3405374d8236c23ea961f462378cd6389a5f4c9375e83c8c277932609f54aa3)
(br 78
(k2 4 9 0x1decb1dc608f29b27cd1264c72f471)
(k2 8 20 0x6a98f235b44ab8c71bf44abfc71b950124c38926ef01d4fabb4e4c23be1247a827d8fabd21c5eb0c5ec144da3522095245fe47af4df1e6020fabd0de8f1dda22f417a753ba0a910be9b0c31bd228f11ed10915e9fa792888d1221fe7d4699b111452921c94b0cd1388c70c72fa02bd124fb3bc710a190e9ebdbfc732523bc3532a332c4741caff3e90e4da0226df63fce28d0ff88a5446a7d290ee48a648ec15466a902c10ef3f47eca515345214744fbfd1941501609091e4771831d0ef0117a651827d27d463f5090677e9296094f3dbbc3ea047fc04eb1fed51de990fa84bd43bb1d76424c7478e328c754d83de8238e12614044a8f2809eedf1eebd1ab2112130bec27280d855b30bd43d6c226e022b976585c619e2a81051bdcc2d10f73b99647a444bdea4ddee9901693447a5447426c23ebad86a5))))
(br 101
(k2 8 20 0x234951de18e505c6b89f662328956fa5ea512a712167e9368491b012029d11552a3a8293ad10ef4c54a990d152a1238a029f13152c6484c340817eb7cf7424989be9b0957e9ee35212fb5288637b0c4887d5547d388be3d18f3118694d14799fd2f7a8f52c86f8dec32353b49d2a0fac3898459f4fb1ad4a1869555632146c7099639c4591ad45808205ea7d1eac3244a50453d4649541891a1671b0c594d8f768aa40d54a3d5023a9aa8c91a0d538cc459548ca4c452d5471405361c4a5358714c84dd2cc73dd0f4e82ca95a23dc4f9ee97a94b1a74b1b350f13a71c048b1c68990639b1c879c6639ee68a44274c339873419029b87f63a64b78f33f906689ef4b3e848d9a8498699394d526c9d38e1ab7)
(br 104
(br 91
(k2 8 18 0x3ca2a829ea76a0c9912734896478fe18cc21a4d6a508f528be34986489ea409b461a345548f14693933450d4615291a9b9cc5891a710cd3dcf53291b0d08ea0d273dd0552b8ce379b045922d4d3dd4b1c7095286520532295373d4c12351ea552d3b4c48744ca6c244cc9c76b0418bd4bba29053d5221fc731346b15c94bdc52b8d523d4c1414ed7e8f5868f31bc811eea9164469945da8d096685da048f15d0d4557a7d)
(k2 8 19 0x28a42527618736f8c366873798b2a504abf4473a5430ce8d49d8630cee6fac4589ac41a6423ceb2048d11446bd4cd1e56248881255824caecbb3b432b351d1b4fd38c7ac351527d624ca0a48982710e3265764799a238fe389825e9f45d8bb1c47f479f63c9c630cbe29423c71329eacd11515135622c5061dc8f3bc7120d224c84688f769ea32a0a4c89986aecfa1453fa32a53f452a3452a3c1bdf6c323ae30fa870f952c250d60847a6e14a02653ec9b91e5f08f154341e9027706577a0c328ae378fe3351e6fa541dcca418ae7e91a779143f8ef1fe529b8ae41a3247a957aa309549cf5514a51fcfd2f5623ea744f89f0f787ac47b9f42f8b416962e313e431bd863d51ea9))
(br 77
(k2 8 25 0x1daa29df09504ed114915e90b3a62a829ca669627a8cd7d82f48685bbd2a2f58ea317a3edeaa08ed778de195624590ea91093d4ed40546459627da941292b9e619a8d0f60a0a3a8f64399a3356245b8c89962df0a59f8a5718a57b8952961e43ca57d8e34791a48871435623ddbe474b1608ad9624338c8d305d215d7a1eb4348cf756d461463e98ea54650d1c5013e4ed33491254c12f4b13dcdf3ee16c309e9f658a5ef543c3da9458a3cdf61a1a3d5d25e9de60a7404374b0d5260a3a729e671962d50e55e94a4fc2f612ef35909b596f52e9e0d637ba48b6a8eb44eb643cd521a1648dee0d584a9f3f718e9465da3a49d1f4e53e48b3b4a5638ed4bc9122dea1222cbd5190fabd294b11df0d6694f0719ccfca357ced1eaf73a52f43d86b7)
(br 74
(br 113
(k2 7 18 0x30cc74fe722c61e29582fd58cf318f0515288b3463c0458b9421f2748d867fa2f0d152f702b8fea514a8d11b0d11a6f608f666a8c84a7c9fa1e7b99a58b544348b42463588d28b99a3e869468916a8cd4f87d3cc591ac359de7eb0491ac6a7b1e619ed4a0faa5164c143aec435869d)
(k2 8 20 0xbd435092eced0572f458b0c30586bb1629f2f8fee90fa749761c443305863a4e62ee262f4e97f8c13bd3e771fe58a124890e609864f8c68317a4c5762ee863053e4a6ceaa9daa50c3609fe5ebec3f58e60a2a76a0a5e8b194a6e27e1a6b2521fc5f1c447638bb318c34694a51bd4489763893e98b345e98638c4cff3ac911fd624690b778bda18c3318b1398c1528bd798bb66a3c669825e9863be6e639eb011093d47f18c913ad62669826197ad50b163a74618662f8ae1ecc37a87b1683ab0c72244ba1d4fa318de4690e519dea9))
(k2 7 15 0x2dd19528e2c12c5054348cb341f58ea935452a0287b0c35491234f51fc46b0461bf475b956231d524fc5722f4b31ce31fca951ba41f4e363986614da7c9aa5499a5e9f69d1095b97aef0669d2750e971a1ad55897a618e9518a33e8e380a167791abb))))))))
(br 140
(br 86
(br 106
(k2 7 14 0x484f2938839f9f68a9de6fbfc4dc744dd44a59e676a946fa2acd0ed2ed2149cc53c99a6f94eeb8a9e63cd8e9d9f66fa1e779da81a3a0bab1758eb37d9a8b2623b4c279aa23ce42808c74d8a5439662dd0f57c9f22ca77597ae5)
(br 99
(k2 7 20 0x8ec9ce528b13283151cafd23a1a5fa3e93edf1fe72bec454b8acaa097ae52548593a2eed0e525eed988ed9d8fd8e9f67f9be9b282731e47d28c637694e819fe3b5e61da617da2e506a243c8f6c5033fc1f5453f1caf348941a18f3909493cd623ed173cd8239602a5162cd)
(br 127
(k2 7 16 0x3053f7e8fd6291d60a16a3183391bf151832722afb0e162a1a7ea2a2f46958dbe386eaa71be8aa3a8b1468a9be9b0f253bac3f54e60a1a8a962799d6d1146514652957528d155890ecd14f519d27e9d61d36356e4e52e2e455e64fe26bb)
(br 134
(k2 7 17 0x16319a97d2c4dd4d4519a8726f4f48c37c9c9329b1d468bb7696e438d224e525880ee4f6f4757a1e59a9109176cec3964eb1a8aa58fb878e5819dae11364a59a7087db85ca445a28e9d34317a4d9da5da8a3b4f78e8ea43911668c17094f2edca7d45c5da4e519667b98a6f9165b9caeb)
(br 148
(k2 8 19 0x938cb89c544dbf4939cc1d62a8890acd08576b8476b44e93b4735c62ac9abe7b8da5e860a1cbd7ea943f4cda49a2aa97a451620be87a464e305363f68649d7a50e7643e262f5c23459a54a2e950b17e9825ea2670a9a769768f1277e9c25d5da6097b3d14577842a3dee54e4e39937528fd818a5ba9e65d5da3b6aa43d2774c7430491345d2c51277ea1e8ea7e2e91d3a8c15e96212345115651b495315c249eaa4f622555da26258a949b197131becd2a62a65)
(k2 8 17 0xcb3164e6899a6f91e5ed15153b4668a79da9e75a272f08fa9a96a188f3f4df3b676316463dca7979533dd3f3f50f48d27b7c7470a2f2105f5e8b389a3a759365d8835b9456899a0e593a2a66d14713987e99a8fbe8a7629973108d7298a7e89f32d4a28dd2588b1598a0916c55b89168a2a23acb295413a4b12cddb1d26c89b948ea44eb1cae12c49508568a7aed1a2a517ac11db15166939c272b2c7e97a9e9ee88a06809c2758e15150b72a2ac53286f9ef453f51566862b84be9be4d9da45af462ceca29367516234a9c29d7b133ac60a947594ad114acd1ca2f6967599a68a1e81add1f37))))))
(br 88
(br 104
(k2 6 14 0xff2f5132c681a7e76a1e7baea23d2a3f4ff718e98ab0c61bac469372ddda8490a36a95faefa6a8a228ca75a12868779c675d550d8e842bad1d534df889397d89cc8dee52955455dacd)
(br 116
(k2 7 17 0xbb1667523d455e8e2c3186a724442bb48e97a8d1db1514ed51aa73176eb12261b8c354c31e8bda2aeaaa96e369da8a9829b1fa3f5864d8c38a859539da369aa849525da94868434890da2a62528c31768b2f5177e92f2f4d51fb4527f274361212285b0e2a2f4ed339293f58295)
(k2 8 19 0xa73b4a52aa29cd51648d21a8516e751ff1577829dde651d485478f74254acd0a55da1a769aa63986954a5271cce14a9aa5193e4d96e4688f6394e28aa7554d5668650f7869aa7fb348d11efd8e83f586953351d19a6545c88a1a7e986a72c8d53f54d4754ae30798cb3b22ccd4351d539222457661af4354214dacd2a481174336127b9d477aece26097a354ed424bb515152dc779631ee9170939aa915388f7888f7868c342955848ef6a8793ddf619e7a76b346ab04ca21e66936369762ea2a7112c73244bd7e90930cdf3ec61b8d153cc86b842a58670bb45e91e768ce690e287a6c86bac30dfa869ccd501fc248f48aed2ab3)))
(br 84
(k2 8 20 0x3cd0537ce3334ed1277492a7daaa6aa8a779c62d7633a44f1d259bb459d2d01344a5bbc76d046a9da618a93d818416aa9cba5413bd291d2bd354489fa669aa9ca071d1c666a7c4098e4fa3a68bb47ec048623a433f48ecc50329eb1ca5216fcfc194a35e9a24f893a8ce32cc6f166df0faa762853af4c5355363a60682a8a52ba4cd404ed1c437b5459b7c3fe72719be4fa8697a4639bf4539f6a312703618c338cbd878c3658d540de66711d629e620536689d63456e669da779c6335961d6c538c9b3f50343c74b7c62a4ced32d868b059c1495619964093d26efd334e34c57519a4ddfb1d5858a3151e23ac343e5234461acd0523dda414cb5b8c323aa73bd7af711332d0239a4e518c5479c66a93e439665b8b33b5d63554ae5)
(br 82
(br 96
(k2 7 14 0x22a71cf42dcfa80b5472b2c65c143eb1451515719d26598a26f3d82884c54e5415c28d21274af4749ca4da1e7791e658e9628e5bc85180bf42f60a94b44719a30932cf351501b18e34da6e7e8cb7b9093a4d1628e372a171d)
(br 94
(k2 7 22 0x83319b9eebc9f68585e7792a8f1249b202654a4539e474c844a8874dcc32dd0b7486729d764d8a77da423bcfd39602810e553a0232b8429cf728cb29fa963dde63dc8e206123dd6e29d1629d093dcd2d10d184976619f6910f77e8f2908a287a026891e7fa127d9c248b142c98a3e9223c92a4d9f6c7)
(k2 8 22 0x2dc8ec258a97a6e8f18a458f68112631d843dda2359cc3de7e9b18aa30f731439a6d6e51b34d190a4d9467b8f3291c2ff0674258a66a027d9da759de729463b10241a1e769e67da02778f266b544256e7b8c5479fe8794666b8c314fa84a7c62b1c14e7b18dc6355d21150a1d32f33853b8d1a0c6a79f88e5b8e9354792dd010f2eb19d8a1eca74fcd54187b19cf338dde22aef314e9394ed51aec4d8c55d9de3151e8b9f67198f0b18a5ce1e7b98e9793e7db2c314a72c90a658ed3c9212423c8b2a8a8aeb07953c9c42c0dd23b4d114e40a4285ba4749e45a18b0b2ed163a5fa3a4797d9391168f3f4c51e4953467e0cf3f1e50f4d88b43d6149cfb2ed017188b6388535515335173f47fa5f3d08b3124f23102ed27b21848d11eca6884b099ccb4dc9fca50b0b268996a310271a15eec3)))
(br 94
(br 89
(k2 8 19 0x10a7d1e45130c4a8fa70b043a586d506942a6c0d30926d0a61924989c2808fa7bb342227987880a14d2871821a4334968998679354194a8461de954393615c593e9d4889dec3444889f51316e873366e3950f222f72093730e021cb11406c209b98a3a41404cd444c36a8798690d26c7d30e4221c7bb0d1311f094358212f729118ea3cc137c8ec35c21f5768921a4794e9ba26d125e8b986498c61696e4388f3dd4f4bc7e6f89f9ca8f3bcf711f4b49c77a7ea5cdc479eecd12a1d5de8088f8983ed2e6f2f0ed4067e77adc1f6763ab7cae23e1e910ed48aca9793f3e8ceb19ee4d83b4fb2f50585516124fe1621daa26cdf1363ec249fc4ce98e92f20279a9c53d958324c9cc750b3dc7bb15c227ea737c933dd8681)
(br 83
(k2 8 17 0x8518a394bebe8ca349e4328454289aef08d28a22e907d42c0480a127b8f20df9d88a9ba157d70a620ce22384925904570a02178924066e6f8f288a543e8f3404ff3a4fd18cd262a2c2aa4a8a2ef3f4f7349f6cd06730cc6234fa1459a1116a86536428f39090d7088abfcc73560222ccd12c31b0cbb47a245e889da5f5237091654c2f9d88aa9a2f978e1898ef315366fa521ca37d0ae126ce98e90937d4d385fe444e51098ac5509386fac98be45516819ee0c5ca2f1366d37cfa3a46326ce51cb010fa72b144bdcae1908673dce13943ea2c42a0251a6ced9ba04335de8e8e937d37335fa335da798c3405eed1)
(k2 7 19 0xe940cf3424e1212ef2066f3dced10a4a91e8f6f9c272b152223c6f15e02314920de9560879638f71f4433483ea6d02334c5238811248f1026f18aff31cee33442a6c813293926c9511e3eaece5262c57482bab6c57d85da550b15c40bb501244fb41876b0d0d4ec48c74f728a86a2b0927e77b35a2a3)))
(br 96
(k2 8 20 0xc50c5475054dadc40a545d384889d4244e923d1749ce15bb94194d13153d4344dc1461b2c829c51a314bae11749f6357d103054549ed0486db42061a7d0c570b9482bf52a24e3ea7a953f652414235f6951f4fd11a82a82c54244ab0d12176fd395113a862b94e91c50532c72996619d446b4472c2e3aa318a8ea1a82a1471b544d91d1f612728ba1f6263ed86395c207a3e8cb86b14e10fa5d5b5221ca40c74d526cc3195297e86ab0d09385152526a9f47db1443b9494bf43dd8670c14439866a9d52ab3)
(br 98
(br 83
(k2 8 20 0x21433a3470a14e52c9a2134511661a23467344e16187fa1a8d36a441dd226301bd468d48914259ec411249517413b8e9cb3731d050cc491ee47cf5931cb0d23a809762fbfc2fa2d1a6112621a5f3949b1f4491cac72ec9146a527913f3ddc2748917f8c7898478edd6585863951d2453611a80b846d25ee5b9833b0c9126c7b37891475454a5fa0f7a8a76913ac48bfc7b922c314d469cae11226f1c29523b2942a0420576d5)
(k2 8 17 0x28d22669168b98681a26708a344dd67badc519fe7e9d671a542fadd21519026a8e92dca33353e3ddc205f7b9c672adc2dd4d3e8d69f1eee14880c4be269aa40adcf21ee3a9fab72044d3550a3f6260f78ea4eb73fcfb3ad134689f4ad6c858e127c81475057b87637c9b9e55143c61bdd09759274ddc6385ca075205231d0a45d21c48a55d2252950eb1d1744ac15fa1d674c74e5444e14a626b30f74350526efd1f7291ee853556646936819c651b2c4088123a66acc9f48895519fe23adf7e8f74697628dcb01))
(k2 8 22 0x28ddabb0a793c144a895254e2c327c4fd143dce30d0c338b8d6612a76acd4638d1a3d83ad4e71b0ced225054747b28d1e1da4ab0d1d1ec8d688a76a849dfee30eab31c7015d84c453c9d2251b0c7521d0f354d17d89ca54ed4a4d577882a22e312a59aecd51224b22c6b20c8f0e2a7122599bc539ec4a986a32350acd0c33b45910d0d45c2bb4566b707badd0b599467191a0919fa354e2dcf643d0e6aa6c16e43a16b315c7ba9c9f28c8d38cd566b2c38d764d96ec7))))))))
(br 130
(br 147
(br 104
(k2 7 21 0x13f5b0f74f96649a9ec1124874fccd2f4be2194f3709bd3d3b39a7eb707357cbf6f0f348cc3398fc295827f43c59dda61aca7c8738eca44debec790e1fa529fa1f530b72ce6e7da263892a3b8d64fd4e6f043598ce3154e6593e528794fd6e4fc9f5d874c75293ec51bb4f9609ee8114554dda53df27a87ca7e7627df64ecf53f89f7b84face5626f4fa589fa1a1f0d1868e9e65d97aff)
(br 98
(k2 8 18 0x1f69f19c3b30c4717a77122a7a9d6b4ad0f2ec1f54e7b8f77d8b33dc6f6193dcc8c326efbb1894d84f21c4a94e6a212361a0838ec4fb1e563505d24347d1ccff4484fcf53dcded1a9c9f43cff0bea893a9f9d22646fb18e94fa1f4f0f639926fbad86f5fd3e3a67eb30e2fb0e2470b31c53e7709f9ba7e5f13e3f1ef5f1f6ff23a2cae2338ff9592baf865276723fd76a707e1bd3a94c4c27df6cbc38f45069e9f9f61f976879fe3853e354f7274ff61a5432c5f4ca82505464a94e10e262f52653ca3378b727c871bd661fea31ccc227c9124df67f27a86922245fa4f4995054a8ea2ac1)
(k2 8 19 0x990de1fa895fe9ea0a2643499658bd4a84cc34e2b30cd5e98e5da9c29e87aaa7e9c26f5853f27cf759b0c86bb421b4f5fd6f4fd665295253bec4a886d3c86b0d4125486a7ca7cfc4f5d75512a7f17aa759886b04cb334c72f4a929df64109530c37b047d4a5667f8e25da1a658cb7696431c8d3554e5b87d708feb33348d28c45254a95ac613b4fb31ca7658cd5d8b752bd4549512057d2a2c353810d8ea941861a9d4a30d8230d3e3b4a7305760be2eca9a8a9c9f505aa31d3a63c60a3a7a9bc5e9fc4cc3c9f2ed6630d6ee9)))
(br 144
(br 98
(k2 8 18 0x4fd4f3ed2345d4b345292ec80d0c3ee7e9f4ac1b6daa6a2b4127e9bd86da5e9ee869859c9392b29fd6d296556d8e93a26f5b37d4f4aeca444d5265391e6aa0b25d1b47d16e9d1d6bda085da564fd649d2b7555073216db8cdcbb43d295049fc752326f0d596a22024fe5755544ac846c059a4ea57374a495c3427edb412b230d9a869ee6fa9f39202bd2829ca529f8a96aa56b6c770e3d0e280838b8c939fa824fcbe4fd4e1667127ea717d01a892b4fdee4ad961f763919fc86a3a7b94a385febaa2ac1)
(k2 7 19 0x10d234b72cce10deb77a8c386a1e7f8fe3d50d658f51eacb4053e9d28c53b1c27e33acd9a539aa63863bd4b34e8f72cd6ea907ab0c7d658ff5399aa508d7f966bb13a80861c05ee3cdfe6f8a7729f6bd0f7619c27f8e252b042a4a7152c7808c7519015b9965db8c7a952619c62a4a77f9f64fd6622d4a3fd7a609be3d4e3435eed1))
(br 148
(k2 8 28 0xc31fa53d417e8c33f2af43273598eba53b1d3630c59cc8c3fdd3510df8ea47450c3749767d0e9505518ea8ab0db49c9769523a7ecf5552869ca16eb1718ea7b4928691a8af50b730ccb7abdca886fb14cb30cbd4f4952ee72639831318a74c44d109cd0d0b5997a639d69d96e91a56ab9770d14375a7676a7e7e9f6798b3295393f4d16fa562ca9bc754523b4328aed4e430586fd7489127ed138cfd3ccff1d2eba4c54608c34a8ea4990e4c8c5548c3a4a1a315a230dd63159a0feb326cf73457a2bec33154a314bd6393b4fd7629e689fc599d28f11ef70ff831664326ccb06f3fb156f2ed6f0f)
(br 149
(k2 7 16 0x3468aaba729f0e93cc54e544dd660859d85764ea1b5f13975bfcbfb1cbfabe7fbf462afe8ea96f71daed2cec65dad2ca9f672a7a1865d90d3d4e62642e8214176c4f26a58d529dee3a6233f1132ed372dca532e82668eb35586638953a4fd768cd68a1b0f)
(br 139
(k2 6 12 0x101acba5414ecf526eeb22b3d55d5113d31ccb9ba1ae548c61a3a719ca225feb0a1a7586fc74eb9ba03391cabb)
(br 145
(k2 7 16 0x1ef5139454501475635bdee7d8fd58dbe5569e3f5ca5dcf45e54f4756337d3b44e7a63c3c6fd5c65a75535993227553538e93b5fa37cb329e6e274c53353e18adf398e9638b3728e9878df10c62bdd0b29cbb43d862ae8eab27bb0ea2b0c7f71854dbec530cc7524e93d5f7391f30d)
(k2 8 17 0xc51bcf927ccba9a8a7f9c73d0a526d1644dbe37efe17b434fd4e2174150d86204e24fcc148ba474a7f4918e7fbd46fc34598f74fca0c056e4fc7f539163f5a22dcd122e1e1a2b3348d1608638fe71b14b31a4bd1fad130453c34de314c71666f234a52f4c16f8599bcb729d3fa28cb1be3e966c51a50d5146fb0452a2ca0b8c40b4462aed3f3b0cb5494e6387eaa4386728ab0cde3d4d207ea7344c55e82a5154e491b88f49d2f56653e96a71f459b44df18acb14ec72829cb0c9fa941e1d27ecfce55b80dec5b893aad8f434a94adade1e29c69404c57f85b952c518ab3344694f880acd0d3a453af4e3186b71d34132c6fb468a224e93f4e51a2f94e50d4058337)))))))
(br 145
(br 70
(br 134
(k2 7 18 0xbd7e8eae118af51db1d4ac9f2968198ee5122bb15a7aa3adf2066fac64eb0c989f2a49c261c3c1e4ada78c6385be719f63d6063d5d23a5863d5a23edca5dc843068a4889aacd450a344c627d7630e3a30c60ab50e0c6c17091121448d14873c8ef9091d36870cc5fa21ce14e8bb2b4b12ddea31cbb2dd1d3d4fb72c9c346b61c5c6a48b14a8b74d9465151d2c4bd64d5f0dec32bf2b37d4f09)
(br 142
(k2 8 15 0x53a74ef404f53a4344b71c4c12f53a52b145bab42b96ecb709f281853de5ee72912514655e553688d1a4837d4cef809ea30cb729d7d74a042058a4e952275865d95a9f06f4849f6f982399ca16fa2cbd634e4df27dee1ac7732ca714f5b97ca296e6593cdc43cdea49965b83ab1474ab54d2f4e11f30315aeda7879a9d5b5254d3151332caab865e28a9da6e44d54c56f856b2d3ec70a8c3dfa84a427b8a0c3efe3de8a7787ed3d3d344e93be4e29e6f43edee3)
(br 158
(k2 7 18 0x3544aaecad3d47aaa4c13a4ed21f112f5aa81cc43be627ece45158a6a9ea74a044d9d29c94e628c54fa7414f5181ac6939ef37111879eee321e6698660ac69c8fd7ba2e8197a7ac0429d4a1eacb295033dd6e18ab74c8c5518cb54962608cd5e8cb29c9a44dc6314cd318e35d9453552744d5b21)
(br 162
(k2 8 20 0xc517d7a94e6598af5bcac2668cb315f20792eef2f53e8c584c846595a6358a66a9a5e9643153a5697a6aac289112b09cb111ea7b9024ea82d12127b97acea86729f27dd247a99b3919a951a2729eeb0a129cbb46887b8eed15567271955659364e5123452a13aaace52bb08d17d8fafd14e14ead3787a9bd6f3de6e14e569bc5714ec72749e53e927d94f52cf768a262be7e9bd9649d63cf83945e56d3cf32edc614eaf9befe2ed6f314f52543db2c314c77f28c733f8bd30cf5314ad0dea32dcbb15a5db1c539ea7f0de6ab2c7b9aa659865f15a5b9ce5e0d6b7304d138ca4aec770d57aab53e146c12f4cb2dddf31)
(br 166
(k2 6 13 0x4449d809c28892331123271ca93a06e91eec31867496e5e9f668c24529c33914ecd1093a6827099a9d8e52547518f2f1cac28f44acdc779cad52a30398bf43dce66aac693a96f5)
(k2 8 23 0x12b4ea92769628095a2c59a3b67240bd4e51373d672a19d2a8bf4205fa4ea6290d4c4e5fac738c988e5bc8a5438caa58e239ac23a92a6aa163953b313d5fa4269276a069ca43751d2a8826d5743cc35469e689517dcc49caa3130bd394ed27662bcb3274987271db097e909628425db3138cd566815f72ab58e779c6849f668cc495315017c84e937939ca7e9aa4061331205eaa18849ea9ca07313bd2f43e92109b1c3ca9544a3212bb37cf5213030a930eded0b1ab19ea1fb93b2af2a8c9c545fa729eb39a087dab465bd4e938c7aa74a7334539323d55a798ead50cd7aa2474af466b44a09eab89c26ab144e9626297a56e7643550e1425ca0953958eed274c5356624c59a3b6ea5057b11))))))
(br 60
(br 170
(br 132
(k2 6 15 0x2df4f5be4ea293eb755d0328c2658aa713e53b0ca08fe4fa7651acc29ce92ccfe68a065b8cd62aec4c69e9dd2c52d662b9c6619625d93b8ea1a76c3c4a99a6398a53962df)
(k2 8 23 0xc73b4b7ab4f9314e9639515a66e808b8c74a3a093140e9aa99c6fd1377ebd454e3b632a311206a5b548ed248ec342a6639476f2637b2a30356dfa5da2253e1a40df7451f64c5daa0a22e51be3fca4506de749027199aa59ca978bd506223f602a4953768fd6a9119da564ece99491d86c3c949dab18a2d3d8253df6445d24469a72ab24bceda4911619a23947293a94982ed31476b3476b0c7abec7ab4662091b1bb4f525345222e5a097144476c34d138cf315b6721b49334c54c6a2514e144541bc872839dbd3a689f69b9c731595797e82eddb63304f55a4c353cb7d15593f476d463b2718a5293a6f8fa23ac57a8c543532435821eaad5159d26d7d475aa6891d3d5861be79c757a1de6fc769a3d5637d82b54b274c4e1728cebd51d23b4d664c12f5113e47ab947ab843863a8923b513468321))
(br 190
(k2 8 19 0xb2c2465977291770993bd494dd47abdcbd15ac513156bf5754a5274bd097e99a9daf268a930f15198933014447ea9aa4b5488b943a69a56c84262ad27ced5e64e4c5fa3f6e258d363361e728bd2c531544c54ed298490f70c344853729f59546e2b2875a493793a5e5049b29d09345e616ec54c5c22b4c126ce329cd11fac7102a8b1487a9eb79dc745058a948f55692a9b9a288877ab6424851d44d293d4fd2b7092130374893c75213d4f7394f92a309a48ed03af52ec76c24f94845c54f56bf47eaf4e13166345)
(br 160
(k2 8 18 0x98aaea8aca5965268965b09eafd2ca98a52ed262b2b9476b543f47eb950998b3a6a8fdb09a27a84c5fb4f4bc9f56d145698a6a93b010f3515db11062bd52b2f4e5345ada2a93210e9769a25ea523b5aa2b4bd62a02515ea52eea2b643855297a3a5fab0912728e5809325890a688ed56861ca4bb4ddea213272dd51404fd6a89d1ccbd204e1354e562927424c32f62217b0930e434d0aee90af85529aa43e9229602689ca2edea43cdf3058a3850f5bc3f5b8d563d49344c5278b7314a53f829eb77497e8a1a2b777874b546aab4f513a708ba5150260b1459936e5378ad534e33453f1d)
(br 180
(k2 8 20 0x93bd663651eb4d29b6129ae13a449ecac6be462a62769aaa6d449d8fd98a9b751fae5262f72a30f4044364ea6aa287c443861aa8a4f4b0f5a19be252f598a1e72895a63297ea9697a230914d214e5356cabad2421349616028690f7494dba9ca7a93b628fd37ced3d6621bf31ac94f5264e24f4f4c54d9bc745d8bb66ac65e9274355a3e58a4c5e66a8e13cdea2b5fa95903728345db11354e1394f93f5ee29ced2937924ee930e3a2c73157d8744cf7585492bf3b50d4b56c97dbc97cae12164669eab7cc47a904ef3165345)
(br 210
(br 162
(k2 8 17 0xb1cc43dcb2bccbb98ab69b8ed56a8616309355879dd7c1a331afc9c9095a435da818bb7a931b18bb849fb4f153485033f69ec7a869dc752b2e72b0faf353d1d19d5950eca858f7b19653ccb2bb4e1bc8b2bdc7bb55731ef631eea72cb7914493bb46766efe5e6a23cc9bc757f54c84d8edf2f2223de3a948d19088ec9e9e7e8f795a2eef23aa69da4c5fa4c50eaf92757e1a42ce923a062de422dde64ae122cc953f9093f6769f)
(k2 8 19 0x1826164e97ac6525ee426a25d6071d1ab0d12f8ea629ba926a9ca5ec848eab2f53b443663612b2c6c442135148527c2a927a9db2913156929296f937cfb4ec9b1f6e3394e91ab03868425eb275454b3ecf76697a1d54f60ca7ced2f50d6f2a2df1e684d64acaf63a5bd374ed4b769297ed94fd475636666295ac240a1a3dea26a91d4466ea1a5ea495794898c050d3ece934549849092130d3ecd13b4fd1e72912a599a2568e57e94f62cc64e5bc84a0272a1b2f2874b2f7494ac86cc462a1b034a6434d))
(k2 8 19 0x4a486a52baa02d5255312a2a521ac510b710d58ea13592ea94aaebcae2fd292e5296babd452d318ea6e7aa539d29290d8417b538eaa2719514766e21f598693788867546423d54943d4f94884c34ad4aced4bd116a91d544ad808a7c9d4ba19514ed0f49d4b7ed94809fabaa9630afd3dd0f43487d94f53966252e2237d4f43eae52e865466e58e92222ed63486bd472bf498963a7ca4a5d0c255db511fa86b564e294e918f315850d21ae14a52b90d364eed4f9e695a5288a3a27e423f92757dca57ec627e1257e062129f40d275d85c4a327252d542428cc490a536340caba071724f43a79655e6962bf31345493d4c51667d98acf8ff5950cd57b8bcc9d735855f45d637791d3dce53d4fd4450b4c4b2c34b2bb65f45))))))
(br 50
(br 170
(br 132
(k2 6 14 0x276c13798662d7d2b52d41127379c21bd8b4f2af430fe515828714a6691d628c32cd3a3f0b386a568e9dadf14b59982b796f5d945afbf459a924da52a58fd9894b0f)
(br 114
(k2 5 10 0x18a90d055a5056632df6e10e1809f69e9ab3117d505c27da6470a4e65bb422b2af517663a1f13)
(k2 8 21 0x24e61d8cb1b2d571870f23a6facc5997b2117a61ac47d9dacd1aabb1215ba06538ad2f952314ad6f921778ad26ca987879c740d3d4ed3354a8b21e54e9643e568694b5ce0657e9240f02516f63f6ae2530d4451d51486dbcfd1e761939278ecbc7f1650125f0325f4509680bf4a299c90d7c68bbc49d628311d7ead2df1bf2b0fdad8868e9da3f4ae2ccb73fc3f321bebd32ca7a1eb721ea2b0c7ea9c81beeea0c35398b035bc6faaf975ed0b2435f07fb7abe41a9e3355b2724e4869eef1de8692976c3ec69d076946c6809525e9fa186d11fb311fae93150f445011fb3d5d5214e89d356f53f59a1da53d8cfd40d0f22c61a94a32c6cb19a61bd4a2ab4b1ac5752eccf39272709fa24efd30c9b1fb835953d988fd7ca02908489f674c9c9b55cdf52d033f4a7c853b868fd898e13f4996289b6a8c6bb4c55154ac1)))
(br 190
(br 162
(k2 7 13 0xf3669da7f3145f15f31a12e52b457e62fd171395fa84a074f084bf4e53f98ebb29e53d8a5bc74fd3e4f398a428498a728f37a8f9444f79e9438ecbc504ed7ba4e889e690a3aef0ad315fa8e9a223b3d8893d76a1230cb3748d14c47ca94ad4a509b19eadf)
(k2 8 17 0x16198c350142486b56b286a02849ab535d45961a80a633b12798bd443662849c293a7680d2c98a1aed0ed5d93187ae279a027ba52aba73492726aac2aca531114b4e56f35484d5d277e8fd7a898bf5f25965288d04435ea56b0e339ee60b0a3694a4eaeb2114fa4a829ca1e979eae526ea7959a1aea4ded24deca1cb71a4862dc72a5d43abdc9d98a5e26f2750de61def3296823cc8b1d54f5b931315494e5c2405492930f37d654c5399dc748e8a0986f93a477bb61e5194f8190f7990f8090f5d90f315036f9137288ebd561605311eeed3050d1eae5938c53b4f91f33118b1d22476af4e91ef01396721eedf22c7f3bcc143c87b94fb45e433d))
(br 160
(k2 8 19 0x2727ba628092b4e92b6096581898dbce354cd53a61e4a64efd24eed1e711484104c34adfa938fd769c309262639aae5263856544a4a795a5d9be95cc5397e94fc6a5e17b313e5da3954fc2931779314acc52eec2272fd37da230cc57ad145a652baac6a59d2809017289d7a9297695b384e552d5344e4252e233d0df5298ab78d21be40ced7f5bc7e37cf6618a97090f58852bf4e1a78e1798f718ae13cd6e2ccb7384b13f8ad9ef0f37c7f5e8b719d45778bd27545344a2b0c7b9d2689fac526ef51de7eb54df1d)
(br 180
(k2 8 20 0x93a130d989bf65564f740d0f19b3909cd66cafd2727ea87752ca98962c2cec54d4f98bb45d6634b063b29da7aa734930231a53112eae51da7e94e81a4e9b9534ddbe43e765bd2fa58fd43e9e262b8d3eb2526131d0c14bdf6afa063edee526f277929768ed436968b8b7d2d2940dbe274b1ca51337d0322ce5a789947513354cd166df18ac31aa8e932e387cf4ada5256aca79a9e0fe8b9f22fce4e51cb4f3cc72c24ada9f1db78639ee79a3a72a126fc78609ef5f4dd3b56efe4a509b194f3de060c17e9fd3940d275d8e1444f93b53932b314748e9fb652de86c243863a629da7ede65e1eeed3f4b728d7530493d3c8b58d1777870a1662d8d2b3f495aa462c0cad17a949da9da627c8ed889828ece5bf45)
(k2 8 19 0xacb02a5a625261e90c7486a6e98b546ad4c8ea6267b1a02a1ab252f0365292c2a6290deca1ab32915386a1e8edd494a4361296b2bf48e9beb1abeb09daa49eaacce458d492524c5fb537b976316061875f939275e66e315be37e429d939a1a2e58d0349d293f69e43c86c9cfd62cf750eb653ced43cdf3949d0fdafd4e973d13153cdf484edb2a1e9ca93570e91448b39543a794353d2984943bc8b133858d7d52426b24e58657cc32f8849fa9ed65112b2e12b35f1870b222a99794f3ddde2a7853346764c66d7c5f5948b21b3b4bdda4e49ce147b122a90ae588d254ab47ecac58a53432569cb0c3a6af0b139b1c7484a3b656f8b129f7956e2f45)))))
(br 160
(br 20
(k2 8 18 0x1827f2b4c54f4ef1fb0f094bd4a5628c5304b12a4ad7e89593e9cbf49b2b68a3d5a24dcc1769ccbd09f52c743153e5b9464db942ed8a7b8c54f87fab8fd5687eb157587884a94b12b63a294cb3149b72b8c8518a14b31475091c301186e97e87eba5da304e93150a18a954c45f20d49404cb2b5cac72124fa1e957ea727ca7a42a4214ae98e87eaf51d448a514b1d6160226d5a295a23e43e53f314e4ad4850117b1d23ae162854b2ce92ccad264b1315ca0b770b2cb31fcdf2427291236b1465964b11fad17aa74909767ea128e8ad3097a1f5823d562548c529c992f494ab43163aa91ea3598a6348862a9c378e63d93263aa4bb0df2911c54add176186b0c59d94e7d1cc7b1dc830c29512a6321317262991df292b54a0bda5cbcc717d033bd36d5)
(br 30
(br 142
(k2 7 16 0x529be62a16a7ab2409123f20cdf528be618df3d9c243d6f5b8a53d5025714d2261ecaae69d9c24f1625b98a3d8b7529fc2de1ef30be5b98a6faf484a027e98a315c276ae6728d57a9be37d219b9bc5e96eef18a7a966778f7719d24eda21bde69f)
(k2 8 22 0x74bf449e12f52c3391aa7cab4529eb0115b211e71118a991ea4eca458a55fa4ea92449a23f58a3f4d5808413b6c6545f255c20c9dea3f50f568ed9489dbb6220e1569d26adf6420fd70b94ed3d59d306723050948539214c51fb5110c9dc6d5456aaa4e856d55da449a24a9aa62af49487c9aa62a637d37d8d1eb294e8d55e8e542531888e931531d69033dc93c4474ce498b950976854dca7aac36f56d2b3dd8719c396df391c30b4a5517ed14949293d5397b8e93d5ca3956380859bdce5c39394eaa21c6c32ec80af474d6c71d148b9faa71ca591aa7d1facb202f71aa7ba8749186ed2246196ef58485ec24c3344e190874b96234d2625a5313147bbf4e56064e32e0658e0232d01a5a2239429602d53b4c5a889d13a58bd47abe5111eae538470ab48944e433d))
(br 40
(br 162
(k2 7 13 0x3f5aa2c8fa76a73793ecc5709de889e6849f2528d57685972d544a5fa90a9a4a5a23155a9c8d55d9daf51218590b7ea22a8a123d65224337b78ef3d4e54ad53ad91d23abd394f53f50923a354a452bb6aae91aa81a4e2e8d15297a3dd8a5be123ddcb31)
(k2 8 20 0x709ab314a4f50816289d13a9bbd456a447aeb45a2b44c8d6c6a7456a44890a844bd5aa3947eb147ebd58d3689d3f4c73550a10a34df54b550d59897472a12605577e8ad908fda892742521c687e93aa9a94c73d57dba9f4989ca70a1274a2290af40ff7d729aa5eab681e14272f5355114246aa24ba9f6aa68bb43dc9d3fc255b40daa729a25690a0ff0162884b0e42425c23f6723f6520fe6a9b5753f5373952f7a909889313a5093f4d14e51176d343f662529c27b8ad768d5448fd7492781a963f60252e2219701314e93e6a2384fd49cf9729014a5ea30ce126e6a98a1be52f51eb1390cf47695a5998aad84095d822946f95d8617d7a18ebd15d3738c7b3d4d2304c5294fe2cdde274a52156218ed52cccb3d4c31aac13946a9824e8f661b14de1aac52ecc738cc140d3f1d))
(br 142
(k2 7 21 0xc16298c9dc3c2f37d4a4d8fa18d7aa78da294e62e86fa94be37d864edda43cf63f15b5ea9a9d93ce11c231a06b707d38d6e769be355ea7f0fe6a96ef31167bbbc53daa629de315c63168ab99eab79736f8cb728df3dd6f53d279b92153c4ec9c8b2436318b091ab0318e6ac3c93bbeaa6f0a91f9067a9e630d126887d5295a9f)
(k2 8 19 0x12118650d51316122f622569119eb546aa8a619a25ebdc6abbc8492b293841ab314a5212167af92925e92a61a7a81c047ca024d8e92dd01316122744eb14c770b949e86fb0cd127ac512f209f490ab493986569a53a5148115b75a684a56e5dd349d29cb32b4daf51de1f3311ab292234d1833d2a64e4a5863bd362b6162967249e124a4ad4c53d1cdc215acb30deaed2aaa89ca3a68a3a6c2556ca3149a515ea3a471aaa95354cb3146abd456dd262d1427dd252e0295d84809f28ba9e122ccb7164bb304e93e88110295275a238c9d5687ad850f4acad9493b49cc3644595a67a13b39214e53d4e1356f2556debaaf2a6993b895576b1a5bdf28197594d5cb7df42958e6ad2d2b2deaba966fd4c71ac2a9a1e94b026acf455d29ba9aaa9afaa5da431ce3b8a166fa967ba0652e5694d1662fd)))))
(br 170
(br 40
(br 132
(k2 7 16 0x1bf2b2bef994945a897f37e3b3b2af6718e81d3c4355b6fa3b4328b6f0df4ae87212774d13f4929f4b2be4fade37c9c3b61a94c3c4a5ea49ddac6b06a28eda88d57e8cb728f52949d6687cbf58a1faa6b560331)
(k2 8 22 0x1aafd0d57ca024299a7ecf47e9d474c347c8fa6fc74245aa3ebb41eaa961aa238a022a5124c8cb3b55a355621aaa75e881688c35d826c6b3aacce643dc66726cdf53ab65d8c6a78be4f8e240d6ebd921859de56e1e294bd53ce929f0f1d2c3334fb3d53910370a1eedba8ad2f557355fa21f573b4e93ecdf40c52a9c66ce42b5624cbf6a2102a73bce332cb114ad114aa9cca2c49dea434f5a7aae29e5249e22564e17e8ef71a0232de63ccfd639863d5213f5f61d4ad294f51fcef768d12f4c3484c7336720c57aa9c53dcd9760c7da7d670ff5f818ef27ae33455b2647f3cced1dac38785698aacbf5113ec7ece4658f695bd4a76fa7412952d25da3e51d6291d688815e9aa1a31d808ad9c9012b4c57e8e1244d526d033f61ac11f2162fb3d64e1fab72c5c23ecf53e50e3851632ce12cdda2ecb12f499656264054ae5))
(br 30
(br 132
(k2 6 11 0x4ae9e589be1beb1539635983729d4f5dcec939bf4314f6fd2c4a6876f2aea4a9e939625da96a6a530f12a4c9623f59a728fda68fd2cd517689b3154a3d529314e53f4ed5464f31)
(k2 8 20 0x20487b84d526d0b3bc731ded1262409a29bc9c61c8437bec3e4df49dda9ea2262833cc4c338513205454f5fa3f602355013a4313ed4f908d538ced8e89bd3cfd3b61b5168a1b99346d24c96976931538edbd8e96394b8192761876a2327c08c33a4f543481d3e8a1f4c5264c349e4224e7331d4f7d94b5bd4555dbe0ea6abb5213a4c5406a21ea80c0ce93ed274c5214467249d4e809df4f3cdb151474c0ca7a644fbecc743c819eadf27b391eac31037a9aa93a3a878bd888f586bb6c69d0fdca9aa61a1a71839b146b3f47eab4692ecbd1f277c341bdc6778d6d5a7897c9cfd40cdf7d898a9452d6d03262fd10d832ecd576b047e8fd708ed52a4240df63f4fb938e17a9314f8ed4f61e18ee11cc6718c874ecfb4c8e331d951be26e5))
(br 132
(k2 7 19 0x3b50d949aa4f9fa37e3ab3951a7a233b2ae94d0ca1c849dd34afa074923a3b652a7c9c6fd2c49e876f14986a530f0692c5aa3391268922608d55297d62895668274eab1304a8a9436b1494b34765c60331)
(br 114
(k2 6 13 0x1367697b3126470c05791f7391c3211c27d9963855b0d21a4ebd4379c28793e8b13a63c4c40596a5)
(br 78
(k2 8 17 0x14f2cc96768fa12e423b55a691866d0da349c43b4d64904c9ac6940434b04b130e9e4d18659a066704b1fcd2339de19c692b4f32146d404279c65e06920c849aa70a527986d10de1ce5e4fa06545213692733bec135fa81982589123884d36a1a87b7c434e9588fa769a20b458bcce11627f1665b96275388e11f4ed2c48a3f4e1448d12a54a3b4b138472294716088926861adcb1294a734929344ed08489404da570b17a9863b47e30cf5948c35b8ed438d12c57a4a54a29e0259)
(k2 8 17 0x15a99669863db5461a6c37a8c56a5e751fc4cc3c2ed5a8709956b7c8595a51a7c669a2b71be53986355da68ac41d63a7692aa909b6186aa7d66538c34c8599cda23356230d7a27d76545c6670d14fa063f5036f8a77d9de52cbcb1d03978ab8fd34ac7512e34b25503a795730d4f2ecbd879211bebd4bc6f9ec53c0c53e4281aec53dfa6fd2c9e8f661c3c94a63571f67ace6ea2ae87cc50329f01515295e4b11630d206fb16e58c844294ad1cca2c23ae951511404f940e9e1bf1d30f622f5a2356f249df6254bd7e93d4748562945355dac1))))))
(br 40
(br 190
(br 162
(k2 7 16 0x13720d662fa264f18a4d11268834fb15727cd127b8ca4ab494a9ea4a6ef523aef083688ad779f63bd8a5e6b62b4ee2b4859e8f5a48ad4d8c52ecfa7b0fa68a7a6295aa4af42058a989762b5e6a48c32f512315a22edea38672a72fe81a22939829ca4224ef337cfd654638e91d729312a34931612e9)
(k2 8 20 0x2f4d53d53143ea2a497a56916ac8c543d0a356425d5094c5ea355830d2a311262a50e1a4ab2e5292baa12889ea98bb429e76b8aaeada865c6b24c5e6939439783ac9d3b3ce6e545757084dcbd3b53ce5176f5344c3386931d1cabace44de526a8fd1fb011fb0f1facd1014bdab515c4ed4a4b1c342758b039889793666a86ada4ed54a642888fd9c8e12b4c5728d514f0d3a52955deb4d0f63025b9ec2118daa9487b7a87b43d8a60c7b8986a93ced665763d54a60c7b485ca294f531431c75d22cd113150d5e89098aad40c853dc8ea948ea4e6723a831ab01242f515a5ebcc93aec76ce54f3d))
(k2 8 16 0x5d51d4ad2f21a6aa76425ca296d5544e58e94b476a6434d5a19db3123a94ade95a86f524e8ea627a9ca7baaf3720284a62ba9eb492eb3910d2b63a39622c08bb7a9397e9115450d628f568937436534d949fab19766fb0aa88c5818bb718c57b927292bb40480bf4f74a5316a8bb1aafd4a6ea38486c0dca1f30d3351d5e46acc46aba46ac0486bb4e58793738d299ccf4889a23b4fd428fd5e856c7692274bd2b503344b8bf47ecae1a49c86a2cf7669116a886c75593f5293e67a2df115c46aca6622b50938d137285995acd4acbb3a4a7262c3384334e64eb45ea23afd4c5114a460aec31d8c539ef030fa7db9486c258b45))
(br 162
(k2 7 21 0x434e51cb1142d5b5bc72aec72ded2931c72c7493a52b798e311ca8e93e6723a9d1cb39217115956f66c3119d3d4a488ce4f53ce4e8e98e31dfb8710d7ea3a9cb7c729faa7d2c346227a9762ee3a3b4e586d8c58931599224c54e30e524456e3f57a8ebdc8e962599763167623ab36f8b7aee865b8d14f84fdfe562a3633dd4b5be5f09)
(k2 8 20 0x5f66250d3138cef3e58d629314a927889ea3d69a97c3486b945461a72d2435662a69866fa12a894f4ed8a674c55f585396b23de6f1d23a949da62ce42ecc16a8d58e9da356624e8f94a8d5808c1948ed404ce18dea3d51d9c860a02d53d53738d297e870bf489c3d3972895314632ccb7304e57bcf4609be0ed60c9c86c0c93b8cc75d9114753a3ecedc0831c9cce136ed7293d4c62698aed6355d5353d516054b5651147497d346acec98c4e123553d4dce37b901476723a4f54253d435fa33450ea281c3486bf4fb1770953511162f51097acc65365))))))))
(br 135
(br 160
(br 142
(k2 7 18 0x37b144e9bc8162a921be624889354acc454ded1067304c5498f6ad0b3524ef379a256af462a9415ae3c79dac71a237986b109b3acdee918a638c7304fd3b55a2b5d2295aa2b4f6408cb61962162a56891326d7a5713b44caebb1665da9a68996709e6638a53855a535c69f15b9f8edbfd6cef3ae7656e962b97f7b89dd6f3e27763cb953cd87f7993fc794f5d97f939633cede0e7533ce6eb7)
(k2 8 24 0x12924f0912984902425824fbe4bb2a58a7997a4dcd53ae233d524d122688ab4e11099eba425309354c33ad811a4e93ccad2f5119ec848497a6aa944ae7b011113164e4bd5532cc584893c267a1c2ad54ce326eb315acb15b491e73d9092b4de02e51762aaa69ab293049f31d5a2b50959927bc884cf5122a709253134bd755b53d595d24a4a568bb431662c2656939c2988aac26de4bd316a9c60b38493f5290995b14ad2af27384c19579da9ea6cc49fd2452a4ee99491380bf41d729484c3afa6e58d2f1d73b567124bdfa778aaaa64ee92912c6c352ceb2f25dc4c79cf64e4dd297085ebccc54bd5f24e569c677e745eb844ee52fd1c688cf66315))
(br 70
(k2 7 15 0x4fcd57d97e76778ee79997271319dc543073b3996e63cacc324ee30f995a43530cd629ca2134d93a724ae622b4b715e2a2ed152dcad4f92b2b55176c449dc4c14aad638e3618e227cee38d76778c315d1e2b53653cc126c9d3148b2a4c36593639bb4d144c7b22d4d2f50932d031eec35bc7423cadb1ce679a264f8fb6189f49870ab4d144ca52dcc3658ad345772f)
(br 60
(br 170
(k2 7 17 0x14f52d115bc88c9d53355155252b434ed2a7290fb3b4d543652435213b6a63edc629b2722b31386222a6b30fca9a7d5b2a6b73cca9e3e3b374756e5698a4d99647566475264365620c932b8ad63b0620c934547f988c5435764750d6a859c34ad15abb21aef15b1d1765760c8a9dec51de62a4c8ecc6533b047bb55a628ed2f88e4492a688d14f9363459627df619afb598eb2ed872f)
(k2 8 21 0x16d4ed112b6b694a8e9d3292a3792537111da8884ab70d4fc954bd4f9491d74a0288d9484a5688ace89a9ea5a5f7507da130d9d9759fa9630e3a47565a78f94bd2b312caacb9494bb4ab9da88a3aa5c542dd518ea4e4755a769caba929908e54be621fae9529314352a3b53738e2b49276958c7476624c65e4aca8cdcdf1fd3f2a74f4be522b5da385293ad3126d1d37e1b4d0c22b64e70c3499252c537ca8b46768e9fb65394c53a4d13848ec4e6e1a31d79929435f2808186533b5255349e1288a2a4a4c55269a4dcd143642213492131d445152d684ca65e52c4754a62a9f7f23a772552710d94d3515446637d29a97ab28aa024748edc55f4254d4ad2fa494d2cb499f854c933de6e5dc353f9490d2f515474c322abb17a1d51594929b8915ac8bd4a9ca79acc4cb84569ca9f1158e9cb111378aac66369))
(br 50
(br 170
(k2 8 19 0x1db1554ceb394f93f50143495a63092768ad249caa688b8513262f32228a91172c844eced60a42276ad116ed4ae2a22aad3390d276e1344e94853a4ed8a2759a294b130e622a6eda788aceeea6a886ace12183093332131486dc5313a484c44ed9e90d274ad454e94f575314cd9cca4a9ac69f93b424ae2744e95e6227657949090af3f30f1e163099385730cce3b53f15e6e163093f93a33acc5f3a47738c8f1669b31c63ab484b2cde2ecc34595b08645bb47f5bc76a74c35bc74ad99659b2e344c13f88b49893618a522d6b30d7622eea355539f849b0cce484ed728e149c9b30df72f)
(br 180
(k2 7 15 0x12f1f30d17b3d27b3b2c4d538470c549ea2a7e9633122af32729ebb418b31255fa569c24895a712044113ae1165312b32f869318a939455316898576ca44c53952e2abac442dd3663966769aa668b3166c56188b5d8c51f4ad22d7a186b8b147d548ad30c4eacdbe2f6122b49b37d631d)
(br 190
(k2 8 18 0x13f27f4f4353152c98cbd535c52112926df676a2693a424253f8eaa644c94c7527a7d649f9574fd753de3a5e8d176895182c54561a315653dd2949d157ece449d094bcfd44d31b290972965476424c52a21b6549ced9490dca90dbad2494a22872a4c518a93598f6425322cd3a3557a167836191d4a54a4a53b474cd2a56218b2930d3b3b576486a6153b79ee4998ab3212bb9792f4759529ead4a5315e462b0c76ba480b2d6f3d)
(k2 8 20 0x86927533f56d4ad5b4fc74d3c58b549fcbc86cc6ca76ca49fc544356d94aae7e93793a2253e627291d76a2b5916560d2f8eaa69da568ad2c4755352cd5b2a1b2115b53edacaabebaa2a456ae344c5a9915ac91576ce43b6527ea1abaa12a9a729090d989e63f65e72874b449fae2c6a425da124fdde58e4f6522b953963b4918a8ea5218ab326d864a83b5674f77a023b445add5a2cd7653e622ecc3186b3868c36585fe1a7e87f6296397acca584953264c344d793cdc617ab324cc329e5756dbf3d))))
(br 170
(br 40
(k2 8 17 0x4dc53d0972a7ac4c4490a2af3276b130c88a76d527a42656888ea72921a9a02f913b54e2a7ea7a3da12888757c9866abb427af9a9c4ca7d2d5356c8b9b953a48ed30e7e4c5377993754f1e0dea8ace764ecc3938599d277936569bcf32f4ed15e7a2a4ef2b4e33cca5658316765749d76166ef3f4e91df5b1d75127af929ae327ee13cd3f1d2deb3aae6fab69c93dca98376ad64e6a6a8862c4e9e2af2ba48c1d8cc72ccb7093b4ab6b7a72908c5cca069d22ae324eb69225290d709c653ced8e8adac8b7c6b0486d466e15b1d4f4c51daa523ab115ad51624996ead89356c3456966acaec6acc476963159dca44dcc34ed49b588e59874dbcad15b5b24cbb15a5f76859dbd5b2eda22cd365ad96136b33cd030bc9330df72f)
(br 30
(k2 8 18 0x37d370d59da5e8e9c694a1b51276669aafb2a25995aed9098e6aa5670a6e988438e91e339864dda24c5c73f0cb30d4d33862a1b513bcd13ee761ab5197dac3acef37d4f3ed2f8694a6291d889116a9293851176a029d1da88a62629aa809fa7c876a4c43354bb9790d2b42ee5eed3e4c312ab121a56a7461cf49eb1462b565213a68bb46f30cdf2f4e138cf38eb04908f37daa69d9fa4be1a3edf24869e1332188893c35dae523a27b1d44642476e64769eb593da99c2769f249e62a4a26446562c4a594868ac5832ec930d58eaa6b344c94cac94cc67709)
(k2 8 18 0x1772786a6e9893e639aa79cec84c842b58e769216a8d59e89bcad534792771c4484a429d98ea9a1af9262a9c4c31d6f4fe964c5e618f3f898e15c4e33ac70d4cbd1db5b53476bce6e4dc693b531c796b53d5130d494264e32cc131c8f2eca9b449b0d2b31a3031f2c508586a127f9dc7493a628eac715608a99871576937a88c19caea2ce9a3069e30d4f58ced9e8709d276969a9cdd2b355311d33d4e86295b5b9df3743516434c58490d3498e6591d59aca752a69531443526d5166f915c5ba9434612b1196b4cf4768ce7d9171518a7795a6897abb9dca44788f2eed6238ee638cd59859bad862deb32b4932ed0d24ee915ac730dda3b4e94d96b658cd32c9f15c9330df72f)))
(br 40
(k2 8 19 0x23a9ea24e36153a6a9325e9de3a9c70d26c595242ddaa59ba46ac04d111d386ea74a6280a227eab44c63a88ab2a4a72c6adac288ea1ad5949daa6e5459a6295a1a88b9498ca53b3f4819e93d476daba9ca3556b8690d4f5319590d476a64753d9784267af9655313558d4c88ecc57a708a8c350138571a693b5353f4dd2b4bd2988b1430ec64c886ba9ca6397a5d8e9394d1588c33b56f1513b8694a0e18ea43755692f2959a476da2172a14aada692f5e88e9d297a02a51350d49dfa43497a3b3d2633b5b5092a2ed21afd13d599967995b4d25f016a87ca5f212430d44474c75ca15b94a5e98cf427a5e88a769b9d3511317eb549db9427a6f0d27a74a1b2724e949fb572f4939c280a1a9da2297d358a4c4fb434c3262c54053d13b52b7c74bb460b462b7d)
(k2 7 14 0x404979ca70c549ebe49ec24a6c449ba22ed256979aaa6aa270a628ac3551274c730cbb86a228486ad3d092c67a26c9d2b4a9b68eb689da8aca4598912a58a1bec544a92849099e90974862a74912a4fa4f50d3a531728b33a5da3b62b1d)))))))
(br 147
(k2 8 20 0x2cdeacb38cad3a494b14c79ea49cfcbd1397eb347abe4d52632b1aa65d8c62b9497b8596589827c98670adf2f4f48730ca5628f5314c37f8ad858adac9554f57d0f562ab6523d44cb15d23fc7cb869a11b4d3fd9a17ce94f57b21196419fa61bb4535ca535ea6291a5e9c214d59bd6527e8c6d94bd3f65e1cb4d7f94d6685ea547cb14c12decb1fec31ff2b0ff585cb2f12f6596260a7e7b0913b4f86aa7ec60b379d8c79bb43cec77b1e69f52c28dc661966a59270b9f879af4a0ab4b11d4c1334d1182e3122c37fc5442df24a50b244a313f8f2f69e1f90b304be13f0b768b33f8f99d8a30ad53a9a6293b4fa17630ad60b8c29e9ac37f8a59cab32b472d0c6894f031c2bd15acb0f79cb0e5f0d)
(br 144
(k2 8 23 0xa9cfc305fe1f2c5a79fe9fb855a3fd3632d4a1c2cb9896227ee15992f7bb944f5c2438ff4d94aad9974d12962ba42b682a6b1c46b0c282e54bd8b0907f9367097c7fa2cad2cdca24af4069c7cfe7a468ff84b3413f3fd5a959525987fa0b14b10bec1296cb9e8ea5ec4414162bfce52f4f33367e818a9cfdbe42e9658e565be864e5864c5d31506fb368a619d298a12d11372b8dfc78e14f94f8590e37a9a53cfe9589bd2dfe2b4692c4991f4bd4c49b335033dd0997c3446861a9d524c9d27099637d2b27d3f0e72f26cff5692b31d621872f598b330da230e8625672a9ca906f3998e505fe29d364a50ead036a75c38d252a09f495cf42355a97c5c56c358a13f7ccbd9af5)
(k2 8 24 0x10d0bd53a5615dbe3153e4e5ee43c4495c2c70c5c97bf44be2ea521a88d3c13981cbe228b9fa86b0c63bfc4550b45e56a0bd42ce56f928a88a969fa2b092768b9e65ea8288cfcdf137032f74b2da609fe2a44656769f284a1a27654c465e1118acfd4f4bcf75be86186c12c4b3334d59f8fe5e99630d8e4fd3e459fe28dbf1553d2f3de164fd0da88f52f4cd3e50d394f7708b8aa6a5a870b283374ed7f3854f4bd4d425fb311ee61a727fa8a9794f50d2b4be1642d8e1739caa32f21adf818f74ecff40cdf5152b4be1223c4dd5526e7684953958fd98a164ee864ed0edf14e63bfe2a2077b5bd638b85ec5442cf5a0ab4f93dcfd42456afb1122a1d2c33d5177e9a2b491576a7a88ce48acac4dbce7f29))))))))
(br 70
(br 145
(br 83
(br 141
(br 79
(k2 6 18 0x143339c6378fe2ed32438b94595a629964b1ac9d98a7d2dcd62f93b458c5439c618abb3b95a638bb5c8b765871aec776190c37c8b2f2a5134d13dc5f6295261a927e94c29b3c32c8703)
(k2 8 23 0x66c6474c14f50966fb14bd3fafe778bda78632b96e5dd052f58b165161fcce18cb93788b166762a46767c741f4c53a53131d8c33531338fa62b2c6697a16467334a92f63a5b9ac6687aac47d338b243a12a308b3a57252952719467a9aa22da23d4d6076f546539474cf659053d4d14349dc747ab35513dd8a0468b5ba446294f15d5f2dd166597a378ef51a064c4d5425413f53d2f51d262cb3f8a69deb91fcce3351d67c0410e529eadf55c4f458df17c8753d220c6df339c63d8e37b818ddadf1ed8e0b96398cde22c5f3597753c7b8186331d9e1972753c58a9e1dbd48ed0d46ad0f53f8460dc4b769014edc638d5f1ac239387ab7ce307c2f43837cd73b21ce3278f551825bf4ed3e4233d69e818f51f486bb11d404a321cde2984b48976c3))
(br 123
(k2 8 21 0x4449ec15193d57d20ac52b45e9523553727501629374a8b94de0a355c665ce3669626398c3198e58bb4a69c331424f5319da4455a18d8e5896e619095e931668c57c85c98a91485393cc6e18e0a316334510a22ede318c5818bcc855198a9627dbf1d18e243055157298a024a9025b840a329b98f1d33531172f5629057191d5685a6f2a4c757a790851fd7208b2e9aa6315a9b6282fb1cf61ed9a359c61ed6213d6e2dccd4186a99d86a518a2c931222654659a18cd62763e2e69a18b394092b4de0a415c6d1066b457a6a8fa989864c58e2bec72b5f6fd)
(br 129
(k2 8 18 0x4649f628fe809d28693d6fc447098a2709b8e95af91f2cd22242aa2ed2229ea1a9500d3850daabf47ea94458c52aa274ea4e485728e89d7e870d8e1a40bd47aaaa5c9fa4e8855e8f58f832d8cc7669daa88c74aaa4749fa769468e89f7a867384e980976c30fd7099a8e87f22dea205f23d4ce3c93d3d4f94753a3d4f9c68f58488bcf50979854d8d97634fd7689125ef320c8cab46729f0913b3129f27213571e7372ecb8a6297a82246c237e6e4c69e5b8c5437128cd8ede5d50d3d5094c5198f88ebe4f34c4a5425193f49534479ae4ad1f70d17286b22b0a926890d9890d42bb6a345)
(br 147
(br 177
(k2 7 17 0x6363c749f2446714aaaa0c418ec48906fb10d10dbecb3cc7d85ca0cb10dc910d6c5106c76f8cca6b146724483334d6588c6355722aa83638d5798f61aa6b18d0d659fc868d50cd3e798c63290d3f906408f55c863b78df63aecc3076a76650fe77a0eaa4edea4e98aab8764ed0dad95b4a8ad19d96a3)
(k2 8 21 0x1e68ea967f2b41bd066199e3183e20c534cb359064338c7b23a633f92131cef7985caa6725954b5ef0e037a3a3dcca447f4e4593cc83518a333a743188331462a8cc72449f146f318ea92dd3a28d863393c52d3a56a72bd93d51ab633b7c359be3faedd23f8eda98e99094f868979fcbe5571e678749fccb20e9602fa5bb4f33c8315e6769fccf20c6e15a831ac63278465da8ea0b711d3534e5216f8df52cad7087f719f60a66f30ccd37ce13ec590edaa99e68a0c82bcc79c74769e65690a8e9e54607951b14b12dcdf7c8b928cce232ed4146fc35214bd4918af91be670ce7f38d7751292aaa9a4ee3a476422a355c9851c754da1943619655554d888bb3b45dbd5933f4a32e30d52e623b68309))
(br 132
(k2 7 18 0x11d6393e95b3429f4baa9e695a42339164f10da59841db547aae4874eec61ab631ad7b4f963d38b187e1a5f63e1aaf527811a7cae3b4f96395f71aec2799a98a864fa56a087b5718a67a3e5d8bbaf87fa193e52d9a33d1695a5e33a146394f31d5f50d2f01c8752cfe10f4b5463e336ae334de67dbc3152b2c55bb19415e9635d963a5abe18ad5a794fc592b8990ea18ed514fd3d49d0d6d53e676df)
(k2 8 18 0x4f4cd19b1d2e27ca943b68ab910574c4c4ea1c7da3a769f36323a5cbd4b89dac7b0a9bc642ed6355e8a5c5c69b8bb4c56f8693a1d2b12b4e318456be5171870d1d261a048692ae1639193445eab4cd33cbb2c2aa9d2c7354a2c349d6fbf4545c6545e6979ea0c34eb0ea88f586d5d4610e799eabb0fe854e44364d875eeea19a5dd5c3761c5dc754d0ff3d436c64742ec9d3fa5e67bd551414e93be9614ad52a4b92c4ad2f5053385e58af918ae938d6553462b348cc14fb29f0d6391374a267a91370913d5a2c49334c3bec373e415d5a2c8ce5f26ea09e412c9f2eeef990f53bd16669f29bd3c7dd441728b9ea1dbf21))))))
(br 79
(br 93
(k2 7 20 0xc52558a66bccdf3f44ab94398eeed1244a98a570ed68c6c619c43e58b010a57cb541328d92a6b398776abd421c9130cf9628713ea930d0d54a8e2ad8d5808924731c0c51d9cd097998681a1a808ed6a8e24b4757a8ed258ed6fae41a281354d6a4a02639728905ba968246c9e43cc548af6292cdab84ab35323151642501415722830124586e3)
(br 82
(k2 8 19 0x6aae4d12a4c73e4a09aac11a23eadc7ab7c338e635c261262a5a7b9aaafa42475419e91d8c93b474f53352d80941a286aab5ca26c65b1cc130dfa4ecfd3a5092b4c53352115f56b949ec051dacbd50337ca91731d1a2ad3ec80b14e32066fb2c849a2cd0f56599a44bf47eb1c56b969a5113d3b4fd608c54e9ee818d14191b519c666952870c13168aa695a9b9aa2b5da6598e718d15486718e3b5c8c11fca60ff277dbcc568c7769367d9de65874c752d2b5723964223b4f808b9a691d1f4c18489d37c814ddea2e55266b3c939d2769f6215a2638ed22e963a4731fd7211868bde5630d012259a30c956f88938cb713cc7548315865b9dd2305)
(br 104
(k2 7 20 0xa5922a322cc324e62c6cf533441952f732c4091651877859eb2758c1f47c6b22c1ad19a2bdc27c6ce6091adc9d0b0d71b47c571d8f771adc09ce66090662a12304c34399a45997570e38d9ee80946659824a99c5ba1b0f37c76a1a7a8cf8d851522f748460d2245c6c238292d8787bc16563d5be3d49db7e8219d2ab90ed4768a4a98aad)
(k2 8 22 0x296b72a4873d4136736290a6099e659c66390ead0b762c24548a961a96659be062df0945564ca940d16127299ccc322c5540c916082f9cd8e1da7319d360fa7310c551bc4b22cfe4153ab9122274505eac520c89103a0a6d6e282f51cc8731c4218e3991687a6ca321c7a8847d5684058ab78484da45096695b6188b30cdf3b4fb3bce931d52063a2586a971884b052b551dac7214df1f5272dd5a849f677996519ea6a93a669863b4e9504be4aa061f4ee1dc8a459cd093ec470c1a59f645a6c2f93684b3481b2c93b0c3989661b7d72335c6359e4306c74055a71a1232d2243a0a4759e335aa1f4b76193a136ad608c351863ab52afd))))
(br 91
(br 104
(k2 7 15 0xbb3d69a3e986669ccb7a2c5db8c71bdc39c6c314e645976898ea42972ad13186c3c8e9ec415455c9fa172f541a6e1968b17e364b5c64755aa9077d14e6414f55c8be1cd0e1cc9e414f69b8f7718b1bbd0f8da94106cf408be33e6e33e1a49e9e17c9e979033de3e5cdde0ee36a3)
(br 132
(k2 6 14 0xef010fea51ece6b944c2957223a2c27602899ac1d4f67118a899ea80a6421e7333d4a83045a74e291067c754ab10c5379e67488629280c3d9e279ea6391f819c69b0e24d8e967912a3)
(k2 8 18 0x1cd225c94a833144c98ecb0e66b13c399ec49dc6568ae278eebb1273f8dea5a1e870c53f8f6778ee5c9971b19a7ca3a418ef56a260dd724b5e6295ca5bcbb7a8f35e94b74a2c3a4fd639133e9de3790a66a6c62ae68f9dea321e7795a638c7529524384f5d8a5314913f8f35885f3a4ef5183f88777a94f3244bd2de9d13ca315b87ab4569727a98a0da272f1de8797aa790e9b458fd16f7ba069b18b2718ab918f131e651bd4de0ada2bf53d1e4e518af52ec8797662c4d33411277491217c9b2035f225ee49e9e7e862bdcbb3a5ea3dd062069b38ca55c89b87996c30c733d1341afeafa9e20cde5d89e4388b8d871c6cf3394e93f87f5186b28ddf17)))
(br 81
(k2 8 21 0x21c9c4e9fc810bd20ccd409866290d56a163f86f4e89d43976df19c4393726cad2c5533289d618fe40bdc3f95a43976570874198a298c1778ce1d87f2f936730953f98a4495a219eeafc6c3a51d93962e5344e93f50545cdf1d2ed528c1474e22c557244cb3bd01708c1448653852a2c5525e886cb4fd3dd392f536344345625eaa698a0d01226120f317d1d689168b8e24355a6f8f3849274b5d24dac489255ea2f59a3b42b5eb0d254815db3c136296b65f56856a6e3e1d2cf53cbb4184dab55b11c5f388ad1d25f4aa5e17dbe10605ab4de23aad57c6f4bcce2b51226cad7d86f906a0a2ead26cfb9b856e9e5f37c9b62838582419bcdf18cad0be8b2951f1da9b05fb799d96c7)
(br 119
(k2 2 2 0x5cbdd41)
(br 77
(k2 7 19 0x21e17c9dc3d4d47c309f42f9d498a82993ed5a66815e1ea797c0f3ece33a52f425723dce93ed7a13d3ac72c46f0e57e9f62447956982ed7b8f7428f7669ea2b5d265962242b9244b1458ed4c8f75e96f304c7848b3a127bae460ac4bd32c9987b3c10ab963b0c15b1f15cc123f0f2f58e588df03)
(k2 8 24 0x22e4e88990f37d3b488a598a2eafab4c32f471a9eb906f1f6df295729d15a2b5c72f226719fc1dd82619065ea558e43a2c99043b7ce91ace331d86a9172399f64c97a9db3c20c0eeed3f4f519c87418e24a8c789b7d2f10f1f041a44f5a298ecf0956fc6c419ed5a33cf550c81679ea90ace98a0a8198ea54bd1f1eaa919f0f19e6fa5456c0421d4af35c8c721d8a3f5c61be7aa02b91e6c51ac87244993faec718b915a5c9064e9f67e8fd718e9868ed48b1c7f45898ab4e9728b97a83a495459f68e9fa72b1cf73857a20d9a15a8bbd4e9424fb678f537c832e5a20952e4ed4589e849f68f9be3fb1cf5334d13d8719d2c73d4f734586b1052a9e87886c71ac58a546fa744e9fc56a647aaa4874599ecb)))))))
(br 135
(br 79
(br 93
(k2 6 13 0x3888f75ae5013bc9d8e67cb143b445c59aa438e27d22d72172734798e5adc6f31c682a36d11d67e9c6c31c703)
(k2 8 21 0xcb2a50322c7338cd10fd3eccb71a3e4792a62982c31a24799683126629064d9aa63ba468996cf182ef026e6760a3d1b236cb49840d968b719e622ce668871a2cc1418cb6a8c16789b3c88b38ca53cc529cd273558e32d52ad07d32d524d9de62b342971f2b48f0cd62936f760ca99dd0319af3399961828b265090e6a51fd0618af761adc226125c63a4d4650923c874fc9fcf426bcc84a9490b8501628c537d9a5687bc753b8689e93d4392aa5ab23aa63112434d3cc21e7b1929b01435aa19f1d354e1155414452d2544a9d50d7681c5c243bb4e33ecf31de1bde65690e75986529f63cddb411f63e8e6229d645cec8888e61b7e2a24cf325a9ea3a11f12276f73ceda4f64f4110679b44e13ac5253da593d9392a969e6ed1e61ccc531c8b26c83a09c275d34a9a5623b0c549d28ab8c459c663b2e0ab9))
(br 91
(br 77
(k2 6 13 0x33eb751679321d2cf84827d6e9e959ccadbae5679a76c591e8688629bdc3b4b92659e65876916cfad88b778f37ba0c3a59e45c4c9da7a7c9e71f1daaf91f031eec3)
(k2 8 23 0xa541a3a45aa60a819d622de637a1223e83768a947ae443a0a79b1441952378fa62a244791629a2641bbc0a6b93b552779ec54c8b418863d852a0cef1dc8f5947f214c5398a9898a58187bcdb4425ad152883778f6b11debb1eec30a52e5063ba823d87d3fa062962661b2c9887f1ecfa8c9deaaa021f5a253dd2529593b8f3628a5438a5588e29104e5731340d16162b93986f448733151e47d8611c7765a7446d9a628c5848737789165a264251622cef7590d5d8c561a6423e63a3c7739996489165d88b2ec8f8984f11c8b798731d8570ae399ee68916910ec990e68f44c4721c45a946aa1abb418264ed154bd33cee0e727474f31ed1337883688f344cb17788365a4486ad))
(br 93
(k2 7 15 0x47aa5dab9152e31de71a427f0c35489c769dedf3141ddde2e4ae419c6a68b96a8e363a943557261a02489265298b2f047aa5c6990ef3f8a947972d10f35ca1c37d72cf23a1beb95351e37dde11eed3e6361334d3d9c6172ed638a59dd13458768be5e23d1144d0e21d1d24d9ead)
(br 67
(k2 5 16 0x2e5532760ab19da5e9f6479bec33ccf92953b264ad)
(br 63
(k2 4 14 0x13aed4348f49962b937cef38cd5344cd314bd)
(br 77
(k2 7 21 0x3b4df40d53172e31e456c4c723ecedb895f3ec573687d97a1238ced0f838ae537478a0ab4b1bb4e3424fb5295f6f8419c649ae41f4e85ccbd2b40cbd3f4fb61b1c6fabe2b9eecb15a6f196b1076a0d315694a31926798e114b1d1bd091dadf415721bead3a6261f2df65b3c1be6e5c9c6ef)
(k2 8 20 0x20ab9384e34e98a2c52a8f19c433dc5ca268b5688b798f6818ad718ed2b4e1334e61eeb91ee8b0f6e347c7195c71b054a02f56a3c9138cc612f52b8d8611d29516ad424fb6282e63e8f106e3294893153ac708f639a2568de9911918cfb1bd1f2b4e9638aea91f6cf3bc2e4e1294a7b8d132649d639527799ecb056bec76a95723b9be8489bb7d0d2e5966a97a1827db3d3a3f5624783ad727da75867188f62837aa46fc25271a51312ae117243562cb3042e552911055ca74465c26d1c676b0c11eed5ca6e89aaa44996a5109529d25e9be4ab14d56387d1bcb92953b2a5de93)))))))
(br 125
(br 81
(br 99
(k2 8 19 0x11f42d21594ed3fc4e643050b18ccec9c9ff1124ef3056c5d1996856cfca523e2a4563e4b5f22b5fa232f38288ccb4ad888f39085399cad2449b22cf72c49d11ec115aa532c7ab1672391625ea9a7ca423e63eac8f38893f0914b7fa7627ef522aa594aff56c90d3d432833b243374145290b7fa3e7acb44c4733d6428fa0a429e4fd4647284b949690b465053cc96c467e4c66e6f8379373f62d9b60d4b50d0b5dc9f30e4228a7aa5a988df3f4ed7f8b89dc556345ce53d4e91c4832b49b06e7f2127cdf14f370a790d6c9db8ebe22f2141498b8d3ba790b15c9f32c2ba0c48b8c4fe0a7c9e6a714e4fc264e3d53b4455969d4d4158342c9d90652c5cc3105529ea61a7e3f71)
(br 96
(k2 6 17 0x3fe724d9a2709f230cea3a5ca2b5ee2b5c68f0e33f62a2ab1a065295a4193f4a8fe23f3b4c5a27b98652d969f071b851e489367f9876f0533447317c62bfc62c3468a0c52ab470a1acb4f9c727)
(k2 8 30 0x37d968738c1be87628c5315ff3b4bd51274c6458ad3792149df2419123fcf6a7049cdea71cd394b52f40d8a6714e950de56bdc32dfe6f8f67b9c71f0a7438ce379fe4f0ff53ac418a913954e399c60ba9e4a97c027c85ca49de6c520d4e9904eb154e71996319fa438ea79b34278ff37aa458b443fcdf659a266962a508a98acb7fa1a408e64e93268a7c27e7fa9ca533a3e4e5ee1cee227e0619cde3a90ec30f36694e8f07fa121be1b2706a4f15a2740c56cfd1f07f95d06df538fd1be8abfc8ac2456a6cc31e6cd4783855a74a3cea06679a3cbe1c27fa3c5f314671bc9b728833cd0d19cf6106538ea6f97d0e395ee31522bd090b95276292a339963a93e529a2419527f)))
(br 99
(br 69
(k2 7 16 0x8aa234354ce342d17286669ea839f9633194b79b4a3354bbb8f37f8cd8493fc5c844867e71d3c989cc173053d4a8a865cd04415eb531e78b90a168689f17d5518c9188cdc7994f39a2ad18f3b9841bfc31c44f3a18cd50dc61ce162e3175351127c71c54df9bcb44553f41a5aa196339ab6849be86a6e889ef3b)
(br 77
(k2 7 20 0x279be47ab5093fccd27420c734aec6b90e667286c50e6485f2859ccff5692b478b958cce4e94ea1d4c2c6572e4b1b7cf739a8653a7c2c72b4ece68ca86a508327af41fead2e5078308f9cea77b12d39a76e325671a6e9da7e96a96c1a862b09f3fe7e8fa6e95b0c3e63e456229da3303)
(k2 8 20 0x1da8aa1a82ae509554e53cc73455622a4d63193a25a1285a1a54e3ef5212c1172c3172bd152e30e695915799c672a94425d2990961722e52b713984ace7713d8076b12e6e230ada4a9cdea1c886ae4a919c39215064c5aaad03cab4c130cd640d722e45f4189fae4953144b294fe028bd452986e2255aa3886b7f9c6ad03ac7d0b4799e3f9c6b909ba94951c4d6c510390a3e7198695a4e5f398b90d7033cd969f14307fc35072710719232ed10993bcd371ff2b0f59099c90c4441a8695c5ec60577fa0c20c77a1a764ecff7986ad8f062c6836698c799bc07731d45e666b26c19969d8ac3cc2b62cc67b9965f07f7986e4b031a775f798664f0635053b12ccb98dce9658d113fd2b415175ed862569fa0c6b4ed155ecbd8ad1f50ea64dd637188ba6e8cd8d8b30d3b49e06a7)))
(br 111
(k2 7 22 0x24d6349d4313d1f418fe52c56b998a49d2624d62a70bd5cc6753eac1fe83a599e95e4c53dec2b53926d439088396a2c2232b53a3e8f1165315a499cc41aa6cb1fe43439ab493254a5609ea748ad688959375324d631dcad0bc471ad8a678936591953829ae5529f2424fa2a9da3f03)
(br 123
(k2 7 19 0xe6a903318e06458b971a9c53a0c538e7632729306753b2c4e54e939fc2e5219cb3c9cac68f19662936e528641cac344e642873568c527a1a2b5aa345ea2755230dc613625b0c9320ca92b54e2959e314fe09e733052b399864187213d3a3120b4129c304626d107830ce39a6c608ce2489e3692cc1896790388bcd53983349a44419aa499fd724e462ab4d533d169f)
(br 101
(k2 3 5 0x4851f49cff24ccf)
(br 57
(k2 6 19 0x49ccf2b5631fc8b52c93986f32b4570b927c0c81972671e7152b685d8c8fa4e4b01dbcc5793d2c172658205ec12e47123c674e82b64ec13150a4dcb94592730d52172c114c7d314773f8b967a7cb1)
(k2 8 23 0x9c919454e32a53e37a5e27e42455e63cd0eb925449c93255727fb04d529c4b1aca94f9276690e7f22a539a243ab445ac470af44f88762d3b1fcff58cf338e7ec51c60f990a229793d4e27cbe38cde2e4a67f9e643a6c8f30ccf0ce13c3965ec529461c7ca92e48f122cf116ad2c402a7a8497261af44fe76832aacd5382453953ced7711ec325e27c9c5eb9467a2d4f49830d2245b06678c5569ca172ad5e97b66a9c5619a4f30ce519d0e10d4858a5c9869f99aa7455194d84bd8a408915ca9ce31d4a921c8f20cfe314359c6539da618b94ea767c93c88b5462a6e61a623064e3d6428a8c12e63e671727f33d3f03)))))))
(br 140
(br 65
(br 165
(br 92
(k2 7 17 0x42ca745976678a94f96363bb476a4427dd7051171d20b011175321475976733843b5a29f94a50e0a4751e57e3e15ad14761af72630317642ac696a129389e4898e45bfc7b94e8193e4851627dd62151e23d8ef3)
(k2 8 23 0x77a6ccf5051d2dcef424cf3b4df7490e5da8c4db34930e95e9765296e2f66e116bd86a9c74b544da243054a77a7c7f93b4db1c29d76669464f96e63aa419b1f475375392a60c0431ca3769524dd16206a58b9becb08eb3d0b19eb151926538b128d9a2f61a28d96549373bd533b5033dc8f4356e22dfe14eff434b13aced24d76d10cb0cabd305454d976938650f78ed1486b948ee545161b7511186d5515489413049223ea727dd61828fa6eeb478d13f4e53b54a434df2f4a733cf722dc211ea96a8ed2eaaac75450c6679d32719ebb2f5173ccd56388f0efa79d72d50493354a726c9f5d4d122c6fb2c539be68c9c45ac45d9bf3f0d574b1ca7b3dfead))
(br 195
(br 155
(k2 6 18 0x49cc7534e95456f5cceb3cca6c0d4528b0b1d281a4f3b1bea6daca9cfc223635b565bca7eb7ad74120749226a9a768192a6aa8b4f28a51a3a9daa6456065a571218a7758ebb58df476c743)
(k2 8 19 0x11f4fd2d5150b47e5aa7d344fe5aa0c4d6523e8ecf485a86a0c8444d4f88d7c75bcc8fc0c9fa9a9cdec42c45b7e5aa08e67997681a26afdaca1a3e81c5c4f9be85abea7a7a90d8c40d674f881b1e9e5dabe7f91d555019f92d27dd654545454bb67838a8ca6b1c75aee3f3b11e7f87fc867e5fec6678e638d1181903709ef531537f8ff539da75ac49f32c939d93b5d9ee29dde3b8715b8ed3952d798a527e4508aa2a14a2d44bcacaa1d3c68994229a2751451569a86e547788aa7d8c7188a7faa63bdd2a2d5442a1a3a9c65c9c453b963a3fca2c75be176a72f57914f8521b654b44fadcdf2546facaed165429c4539be4fb344fb962254e4327))
(br 155
(br 150
(k2 5 14 0x23ad1394b7c5c93d8cc31caed146549d47b946a527267a2c74a873f18ed545445a86df186eb)
(k2 8 17 0xefce922df186eb28268a8c279467d163a1b1ca1a0a76bdc56b94731c28e9fa76aca28e2a27f1548cc44c543a0a02a89bea79a2c108f3050a638c672922519fa515a30d09129565c18e5258e56a8ed8a8c131cc32a8c328ca533ba45ecf74788f399163f58e23dbe2b6061eeb1a0660a7e8f32ce31a8df2e653cfca2bdcb1c9c53c0e861bf3f49d0332cff206f3196e53bc4661962d13bc9f26ce333ccb22cc72dcb228653aa266af28f1accb0d48b26cb7b7888b9485c553b4fcbdd4cb7d3c76d44cd534fd2cb1d989ee75a8c9122c9c98ca2c9c6d1ee851d76b223034847fc5447b94fd8687c21b514e6ca7ea7e9e9aab68fd3de9a21a9ca14e58e9a344c89a87173cd794747bc2cb2d6ca1cecb1a7e93dae8a2f276cee2b69))
(br 175
(k2 8 19 0x11f414ff24282cfc9fa3f112871713fa1dac98b8ca1d3cf328290a7e8bd6c10e90aee7f13115b18eba8a8a5b5559fcec90c0c82a82b19c6505c2609ee7293b84884b954d798f3a78d188871139a9a1b550e2a9d249dd8d314f463aa74121ddb2711393a2edf121a19eebdad6b1a2e47de671a2647ea64e69e8bbad413fcef38d4d1475331d4f27ef71eef32f71f98875c55093f5454fe764e606bd3359b304b12b49521c75b0cc72dc1cdd69f38ca0a2276a0a5caa46794e7b96e86dbc54b2e4e1f29a3460ab59e6bca267691124e864c5435e6763b6124e69e5162e2f33b44d3f45d3950e7a6fda4a19a279a9e7fa4e7190949c63a7eed13eeb53e768ba3e45d4f4ee272d)
(br 185
(k2 8 18 0x7bb0dd6b1a268b91f9daa7390a3669825c9264e58628dbe28cc14f96e7bcfc90ac6c711d9fa26a19e703090d356747e7ebb2deb1a9a7f9438e8f785af653e2e898bdd45639d8bb28d2158c7fc55459fcc429d72638eb5d8f75b85ca72a7488b94ed3e555de23d1f5194f4ed3f2e553435a22ed2a23f3b7193b658889da85a1a8b98f393fd1356a87035bd214e57b17363172d12870b44d171d653cec9db8cb79ca759eea2a2b3f32e621f2769faaaa89534ed512776529f792a3139889dcfd11b193fa69be50e164c62f691d66fa3a4ed76b5a9e53ef68ba26ad97b8fb567b8d55f5615ad434754523ae33fc75a8688d367e173434fedf2d)
(k2 8 17 0x11f23e5c876b798e7fa233f20690d4ca2c74a79829f9d6729ee3ae3e4fef623b3f58d13a9ce4a194642d76b7a3ea99434fe061473f259d731141768a78e91da297231cb9829c6798a9d8dfe58cb938cf7668b1d4d555955b37d133cd6b2ee9f271439f921a993f3fec6143a7ab68fc74a1c84b1d349fdec8ea8313594a1a7f539c8a1cfcf747cf322b0b177132aaeb988a2d0ca2af7531775b2eec7aa681d8c4fe076f29aeb9387c4c63aa7a86b2a7aa6bbcc141463cfc671d74521af723ab938d77286ff2a7093ce4e2633f859392e33f8bda4899138eaca7993f8b9fe71a3e4fcd13b51744e16474d1534f342c7bae6872d))))))
(br 55
(br 165
(k2 8 22 0x5b9730ec8f3853e58916678ad658ad439cc7b26c2b5225c85f32cc74f8b96a84fab495608b93b8ad628b94d8b932d9e5e870b2d629304f18e9f498963d936b19d621a9c47536b9a2e7e9d6689d265c0c3dcb1a9952538c65300fb1d4e4789e818e6679165b91540c8f2548b23aa99d863a4e4e07c4f0e6c73dc8b4f8a775bcc314a0ab4be849be389da23da2384c5238e15397cb71dacd11ed118aeb0c75399a2f18a353044791c6294e1b0c5539be4795c688c575c7c75ba46f9e6cfb9973778ef11d4be4e1954e3a67e6f97c951de810df4fd7a60a3c7999a70b1eb60bebd0bd2f92c5390c628bca914e62adc5ea549f1a24a98a7790e5bb04a62dca758ceb3b4ff3bc8714ecd14f9b16f0b37ccf4d8869368e98ead344cd1c2c12a51f1cac53bd96a3)
(br 195
(br 81
(k2 7 18 0x54c7fa822333d6f3ac4746ea66f8bf7313fb9c0c8ebcc77a376342c37d268f8ad678a953cec608e15e8ea4a9e67f9ca4893e29d6e2f58ae311b33553539823e8c14f96e2561654d8a13f537b8c5758bd6f875cdd3b4794c7f9864ddbe818a766b2c4ee0666ade7bac685897dbd0b58ccfa99d69b)
(k2 8 18 0xa92e424d1d3dc45add2224dfe33dc2ad16e2a4ad639d638a3c2aacb314bd49972df196126b1638ad3b8c75ea54474a92552645a0248b0c0e6eb3dd6e30dbe19d1e67a6c18a750eab98e8b95683aab5fe4fe1630cb924dda58cc73ad037999a5c95a2ac74c721515254c32a45bbf69a15af338ebe2b479ae4c12dced205aa2a4c724e759e6b9152e91e6c5236e3828b931503172f31e49131ce330c60bac7d335c29f0cd2190531e3681836a063c8c2c7404cd9d89790d374851f01c1f9f81acba3d95ac723d1f54810cd6f79384b27c53404f3758359e66189e4332c4fcf661b1c27a4d0a2aaa90facd02e98ce921a443ed8c63a367b19aeb122c516262a066d18a61a1418d8e618a68f47ccea7))
(br 155
(br 180
(k2 7 18 0x5acbd207134d27cc30840914e690ff9dd947fe846ad4c7b8d596cbc9ca5eb125aa6dc44362e9d9ca8a986e11626ac2c4eeca6aaa68abb44fe4e24ef7b59457eb0abc8c566952385459c853dbdca31e2e49dda535bf1d)
(br 150
(k2 6 14 0x1655eab55ba69ca53eca619bea307d5193634a54d51aab929a8eaa48e95a7997b7116e5cbb486a2a76ac4b19e68d9da71a169f)
(br 60
(k2 7 17 0x11b0ed569fa729d73f31cf7203514844fa3a9d9e62b4f3a8c9ca691356a3adf22f0315f4fd538a8b2d064e7b927ad91d48545a7905a889f2c4a76691b2a33b4fdbe456936338cd123ca718aeb32d4639875a9d2a304f34d91781a26314b7668e33cd72172f32f4c14986326c8b58ca322f033555a1fb1d455636f)
(k2 8 21 0x8593982a7680c6d1d1458de648dc850376e360a9898a6aa427e9174e67a31b4d54efe57d6dd58adbad398e90547732a2862a8cb780cfc2dcc5829aa4e5635123a37e0a56a2a0e602c12a27ba06f30852a54e51b324db947b9318d9c693a3ab593f46e2644dd6146ebad8eb28de6504ad81dbc5e9828694e63986808c73dce356d72434ed659a223b7d5955361482d847b87345282489833d1ab5162d8c4f972619363ddde1477b6786731d4e0c75395b79304b135835a9ccb26cb7b79453948abb476d44a0bf4a9dc472c747ed366246d634ec93d4d03868e53dcb72f4ad10c8bc0c7338c519a2f315a6327ea8c4c53a54539d66fae48091e1d9ca7f9e66aa7d8a1f))))
(br 175
(br 150
(k2 5 11 0x76bb5633b30cff534e3354adc5cb2c4c5264e8b9daf313b245db71)
(br 180
(k2 6 12 0x2a7273b4a9cc4e124f4924e79cf4a6cfc9eb54a9c4ca897a989aa70a7ea485ed4d8b38cf3a6cbc5454d3ce4eada9249e8a899370518f17)
(k2 8 26 0x4e6369321d4d262ff1db050a38da0a632a6c3236499cc70dbc63d3c33c7c9db7cf72369ca3f2138c35a6276a3eeb40c8fbcc8dc4cb1c5c9ca3e89a775b0933cc53b44871529f35912628a74eced3fcadad83b27c6b4a853d6d7229c3b39563d187bd4d033b875a9e263cdc72727e9093f8aa12a68e67b9097296553555a88c738cf33acf72a70db1cbc236a79f941988e68f905a7854a8ceb37e763193b71a063ac8b8993f8b9397996f4fd5344eb608633a9cc738d3b0f6b718c73938c75ecf72a51f5bc8fbac4fc9e5e1f05c96e51c14b14c64e808ff49d5aa490553642505215150379828e4f415155b40d498f8673aca99c612de72733476cc4456eb6340cdf9d9318b951555495047ed34eb1d71528276a9a80cfcb191579c865e79)))
(br 185
(k2 8 19 0x31cf79cd3d6f2dc87504bd33c47c16368e98f535ad6729f034b44e5418dc4c40e731729b2182d3ea6cdb068494170ab681a269883ad1f532e4e340d8337e3a2a7213adfe1d721b59318b91396cfc5051790a0679aeeb2a5a85d8c1c5794b43747e365edd60e37f338c746e9a2b467438c78b975cb917b18cfb38a2a8ccd2a46b07151ac671a3c28e2a273558d90a27a4c4799aeb18e8b11e75a1c3ad52b79f870a27394756747dbf3b27229c47d6c3ac04f79f8a7bd8c5a8ede548e127ced22a76bcc51b9476ab49fa72b7ba58e13e8b28d6f2781a98e3e98aa32a4531ec3ccf67ba9cad1229322c519869f33849cec75384e72f)
(k2 7 17 0xb394659dfec5af675c9d6b1538e9e75b1e6a99acf762c5356e4e7f9174f1fee324f0344cb18ff4e6a6a2a4296a3eb5a9b1b29f0b29e96c5c8591d272aaa2b0b18cb7c6e823aed62e4ea474e1a6887a99fe5bd5b5057137ce146d6b58d7a0a7b0c4e2e54e073f2c63ce8258e1686a7a2c75b42ecea4b16bd8f724e9e38ed624f4d31cd53b4eba99952f5939f89b29c4324cb742e272f))))))
(br 155
(br 15
(br 71
(k2 6 15 0x3cb14cf37dc2669d6a3146c10f2568c6c72e439bb4b71be67a6c314333dd1b3acb1538c64d8a6399de6b0a375a16c3)
(k2 8 20 0x65b0cad26ccf37c2c62661a9cef14e67a9cbd38cc12e4ed4d8b711c9f21c2c89e6fa6c5f4587722d8614e8b21c9f258d12e4a629cc322cdf146d121c30cb29f2e4ce56ccf30cd138cc60bec737c4db3c3b9c69f09f719a256946671a82f606a73cc6338c53b0ccf224d74304dae45ca94bd2a4a309aa70df8db0c5188e4fb443b5365196e688d4539ae86778a76588c1da734f9462de2e358c23dd363b58e10b5bae4d133c7132cd5394952b5163b4f73fd861c45e9a24d1dab90ce95116518f2ad1166d122459dc0cd5a7f9ac3595a6553cc461996319a2518ed56a06709637f8ad7591d778ad7e8d13b4eb3f6722caed29dcb0d028dbe81936eb0bf4f539963b9864f8a713ec337dee3dd8e71840c8ba7946a7798c797870a9c9f30cf37f82fbad2f30cd138d6ec5))
(br 35
(k2 8 20 0x8db3cf730c8dbb4e53dcc53a58e3a586688a68f18a6b1e68b32cef186df0a65498e568e6b704f5ba1c7b9be7f916759e661941719152dccb37ceb76a6c2b4fa1f58a229ee2b58e23e7218aeb3de3a17d170bcf36790129882a94c5335a20fac73dccf72868a168f38cef3dcce31d1638cd11c48945cc71cd6e1268f6185733dbea31468d9965b8a360833c6ef21174181a4e22dda49ce940d861da7d30d033a58e30ca31adbe9f)
(br 25
(br 79
(k2 6 18 0xe75376ae4d122d3b32c459a2c51ee93b0449982df2c676a9a9dc6c609465c98e45d0c8d9eea994c56e0ab71266398aa714e68b8c3dd4382a2297a9a8e8a971a027fb0c1d5ee709c703)
(br 177
(k2 7 18 0x15f21adf2bf5f31dbe51847c46ee23e3a37e0b7117aaf9473d105afb0c5198e53cfc23e0b4f2be6198ed511eb88a32e2c740ceb2f8df17851a3cae6a8df31d033acce23e9e3b917171d2276eb30cbd3f517539c271bfc1cd1eb70bd4f5ee639ab2f11e5b9be4d9b45b91eef)
(k2 8 21 0xad1be1033f1ef2f9c8f2079fea71bec73bc49b3c5397d4e55a5f08b15a9b9c8d6b719e45926519fe279de750a3154c12144f9ca061d5ee2b63663a3c6695ba19d689965a596552f3a596921d6da5958732913a787ee1ea71d0a7459462c8c63599a4d8a322d8a37d8223d861de8b5bc04678be478a75194f459dae50be0eb539ac8eb0d0a40ce637cda1be9b489de42c532dcdf10ce329cef518df29c5745853d8753a5e77a2ce531d0338c7314e39a3c9e4b0df236cf0eec7498a6318d62b8ed3a4cf15ce53dcef30cc7458c730cdf29d1e31d6e23c8eac4f737d4b33c53a2c479cc1710c3989ec72dc3997d462f1265757cd52f4b931c458bc6fdbc6f98d4e718a7518df7b8e63b8e93dced126df14c9d98c73479391d28f37d8629cf728cc317ceb97822ceb9f8f293a9c8f1cc7591ea37f939474ff659de67)))
(br 81
(k2 7 20 0xff1f4c5498cf459de6689323d822e2636397c18d1e4f04e31b0c1b11e23d2667afe532dc23cc3345272f89e9f26c23cbe1d8c6859e64d8861948f2988f8d9737f8ff71a1c314874788f9f99a6393f31a5e7780e4f9366192c588c52c54e439263fd825051763887778c14f99c26c932f8cea09e631c0c2b50e6294ecb)
(k2 8 18 0x13cc39cbac13d4f23d4f0309f151ee61b345389f2709f4b06b24c6ea9136759826186e3ccc37f85e7799652d9e49c9e4fd4f818eb26d6e4306b8b936b1a064f90340d4e899524a96e4d9ae9e719031f49ba08637699629d861dc6b49b1c1da8f24d8e3e90e4f9a21ee8f3ac2fa273f3fc9f38c5318e6311e4fadf035399c33d3f23d4e6193e27dc229cce27e1627d971b2367799e5cd3e46caa1b8b91c4ad2c4cb13ec37b8f74bd7a46ec629c93a58b997c673cc07154bd0dccf0be6319e7763879a7e061d2a738c9b444f731ca09da96d7c63a031713eff0b93153ec313eb73be7e8b)))))
(br 165
(br 25
(k2 8 22 0x8f9ee6791e6391658d367332ca70a745b7c0bd8e1dd9e3d873478a60ac536f8f72f8df1b8c7286df4c52f49c770ec7b17cf753a4c3986e5b8a6eb14e4d85f29c9f3149b498a74ec9f63849853539728fd0c73c987326cc74796e33cf62593c4783bd1f6339aec0bd53b7cf71cc3be2d53499965d90c31c93a9c1dd4e67b7d1b3ac2f22e865d996631d2e523c4b40453b8474b7d7a42582778cf29da2344ef668a73a4ff62826d4ee93b58e326a765863b3cff37c6394e5f3bf4611ea7b997347d6e22ccf3143cb1c549ccc11a26298e8f14eb717837c8fa18f666a9c76d24479bf010a72be8c5391e3182c4791c4785f24c2fa3c63538ec2fd6c47b442fa6c53adcefb1839bbcdf3fc5733cc72dc635d88f3445358c8b2e6ef116cb4fa8c47a8623ec66793ea69319f94d8f9436f9968da4303)
(br 35
(k2 8 18 0x1cd5a47b1c4dc0ca902f39b2c4d90c6fa06cf08f77aec8fa7c2e53e2e5764d94c638e66589e4f96e4588f61d2d9d89f979ee3b4d193bcc5b91621d4c18ec13c9964789f428b94d97a31cb9588eb22ecf27d5a33cc727d521fe9f17d169318a8f93d871cae93451e23e365b87495f75a3ced8690d979454bdde1dacfa98348e24f4f8ef32cd133c779cc572050993860a1256a3ced344ef2a4b133443aecb79f90d2eced3bc816f876b2cc53a58ea3)
(k2 8 16 0x1de479cc4f27e863bac65ba2ceb13ef714e39a6ccf31c2c69b22e866316339b2c4f53f8e8e59da2e7ec0c7694a5694e809fe219d66f8737288731aec5399e77ace979dc871ec8b0d4cf5d9963bc8b5b8bb2e4eb47893d15ee2a2a763bccdf32d0e4d887458ad67a1215a5f21dda22ecf314c727887688a65b9312ddde0a6734f86f97684bace510ef3176ef23e6304e6f94cc7478b9bfd3b21c7fd0c8ea7745204a7abf0d0f3171ff1b1da75c7c4385f7599a29a3d4ea3)))
(br 175
(br 35
(k2 8 19 0x32c8a9dc8b32c8f52896c7126bd08f37e729b1970109331e72c30d1479be67aec3054a618b28718e7ba06589165dadc2dd9a6796242982799767509b609da5d9164ab94478f617a3c875d887618ce218c6359be2e48745839a3d2a23dd223d8e05e8f1dacf30d2624d96a91d254a0611e719c8c579a921da8f688f347c8f71823ccf39778ada3c9547d1b3bcdf33cc75d86765a8c8197639903659035b903a99172dc9b33de62ed1722d4149847b94c74552d33d0d22cdf518ff6891f4bd270772c4d1288c2a52769b08751a86b1cc493bcc67b85daad0c5799727792f4ee122c76d7684f828f33b5a2424ed34706304b72a5d21da79cbd3b414e18a8a36f876cbd1b50cbb40d0138d8649c454452f58d0505f6d39424ec679bb48d91b9ca4f790f36aa0b210d6df13b8d9aa71a1e829f)
(br 144
(k2 6 13 0x15aa71fec71c29f40cdf3bc9cc5c4554ebb5c477c04f70a7a9a82e52823ae7e3a9be5d9017f9cb05)
(br 111
(k2 5 12 0x5d9269fc6ceb30c9dc9d5b0679da371311ea340c9da5a7fd0d17)
(br 56
(k2 7 13 0x33cc723cd126d012e4b71465e9729139426d8e338ee4589b5bab4254a34796e568d6bb2da5c922829d2818ed8aa7c5198e7ea12555763f6a21db159c8bb7292f395ee545398f8a330dd656ce358cc344e4ea7)
(k2 8 19 0x272eb31d3f0a39cc9c9fe356b0c39cc6c75aed0329d8e74a06758a75d8a77b85f5ba925c93b7785dceceb9692d3b84798eed54d4d416364b4bb7f85f0bea7938ef1df3b524b90c333a9c3de5e772765397ca0bb435c153f6304f1473b3fc33a2d6f3de3697a5a28d393dc9f1ce4e46e7e49d1b5d917818359ee39a7c8f11e670848ed46a711e5b93f430a75196e5d9deb1b18bc7789ea7a3e4fca9c9c9ddcd0338ced4f877c6d0d4544fb8d6f23677147271dea7236bbbc9793bd277f979384b14ed9e19ccb27c93a9d092ec5dae58e2135353ca347cc345cb7d0c7fcfc53b1c7fc6ca9a7eef146639eee31d6bb40e9a4bd3f3dc671dcc33fcbb0727fb1c386768886b5392f3dcee144be444ea7692782a7ec645)))))
(k2 8 19 0xce39aec76976c71267b1b46795a7918ecb11e5db0c609ee75adc9fa5e779268b0f36391b498bb9f8c7619d645c543fcb71cd4a47a1c2b5762b49331d179c8bb31e424e596851625d90ecd075aed5b030c756b7c7195a8b8a66890e359862f9d2778bb50d033ccc33a43e91ee31c66b5b9962ec8db3cff22ceb30d261768f6faa4a18eb46e7690a5ab1953ad83990e8f13cf723f7715d4314e9e3ad6340e2e77896a3a769cab1a3c6722ec73be7e3b4cf394ef3de5e14ae3314cf3a45322d6e3ad1f40d436fa8c5188dae4eb25adf2cf0125b494868623668dfd6753cc72836337e76283438197753d1f2730361d21a9ab64e65e214e93b45dd84c7202e30a5749d65dc7c51b7c8ec0e7e9f))))))
(br 65
(br 150
(k2 7 16 0x4dde6a532cc32a4ff35474a7468b34e331c23d9e71986639324e936bd43434586f526e28d454fc40d0cf71ef67689aa3dd9628dc62658e3461a31ca947adc264cf164df2a5a28f98e52aec61888b1d4976849d3a54b1dd22c6c7339417f8a91da9f33cff45893bb48f30ce631dc68087f2448b294b9a74a190c54b8c689ccc37b87f23dd631c76a3d76b9)
(br 147
(k2 7 18 0x1cd86d131c3a582a327461a9c60d8460cf44f98f0d19e7f98ebb0cb4dce617e1a1cc9217d028a873b198eb719a759e67faf4e931e7e7b90e6893f278ce29d26618f71fd3e758a9398a94a8a75d8d1214bb528732953d608ed27c31a9ccd21d3ab9)
(k2 8 25 0xa1d64e92df3926c9bd95515e5fa448c19e9397599631c9d7a93f809725053972a3f1d11f4fe829b982405c24f6e25052ab4ac2ac8b99c8b8c74c174c549f85c94180ceccb276f38f93b718a93f66e2e68668bdc51a7272a2a6f9ef0b11d7b9d70d282a6a8a6f97672c449f9014e53b2e545384ff3d4689bebcbf51f8e9d7170379da53bdd72808a6a9cc12f5d62e6d629d3231e2e11eeb6194b454a94e5d23dcb96589fae4992548f5d8f768cac539725d8c73acf75ae562e59671a2e6887bae4df554c71fe6396e5ca9c79b441e96ee39f94b50d1f868a1a9cd11a2b731cc1054b1eaacb1d67ba7eb91ea5e9ac6f9d67bc366f21)))
(br 55
(br 83
(k2 8 17 0xb957d7a66aa63d9271b32c8dadcafb145ccdca89da71b0c3a57271dcc5cea6319c69d91b4991d7993f959732bef38f838c86c324cf3c3bdc3cd7a3faa74b07faa5863c90a186435c8c530cce316262dcff4e880bfc7d3d4b966895b15e619d7a534fe405caeb24e2e4f390af6319c610e268692149e2a0cea5c757b9d8938b8e92550d23abd27c9ca3ab9396362264990cc395b1c61a3e409c66591e748f563a1a4c92a335a21f4e90bcf33fc17ce480b957a05393c755b52c913dc23e3aaace493bcd174558aa3)
(br 84
(k2 6 12 0x34512b721c8b24c68a8c68b3c6fa548f1eac70c74787b5b8b7439d63f99617c8f3453e4b4e945ae4478fabd)
(k2 8 25 0x47b154627dd6c13d4e3116cb08f7fc5c182b931682f70cb304c54f9fc47a1c49cf27d14132c9f60a6c7097245b3c3dc7f22d3ed55ac3048132d726792aed37c658734548b2148932cdf4f9aa2e5367a9c63dd8ac313e76b3411e73a59464599a659be4399e62b440be9f8ea505c64fca6b94f8fe439be6789f668d63ba4407767a4c9b23d724f99a5058a18eb98b9be719121c28f3049b404e361a74314e930d464d89da08a34a862a8cc37b9a2344e96f93949d9ebd0bd1f491384cd629ea7193a6899699043172c314cf34e9a2658c53a4d132ce62e47b4892d4dd3f31d15718b18f7479c68d8a6731ee639c6c33accb0d68b4f937256f74d84e93e8f10c8b32c9ba5831eb64db1453ce274cdc7ac354927f010fa2fb4462b8d46b7)))
(br 155
(br 15
(k2 8 16 0xc34f986718e3548d64a97aeb28c9b22c6b254f553853bd58e60d54b908b1aaf54e4f89f3fdc633d6e14f014d861a9c9f3584daddea1dd8226d1b3ac6330cff5cd0c7a9826898e5b972cb14e29d86518a330d6e3457a31c34319a2618c38d97a548d651880a3a95b0ce553a3c23d8610d6e638b7458b75188b28c9e56c8f3cc4f27d4e146a77f93f11ec331c4918c75bfca3348f729cff6f8eb3dc8b38d7a26ca323c9f2e4b760875ce51549cb945cf34ad2ac5)
(br 35
(k2 7 13 0xdf314df52b0c3154ac70c352a6c32d4af71964aaa4a598654b446198e7bb8c528a368a02669367a996cf11e6798e66af431d2654996618219c66714c4f4f9d6439362429f42c8730c4fc6c2f89e7fa4c773dd16b928d0e4f89b2f85e8d8c7718e6a591b678cf038cf479d6b7)
(br 25
(k2 8 18 0x4db1cf72548b18ecf3fc3dd86df18622d6e910b919cc7244c509cff52996931d6bd11e5c96e45aa423cbe9905f638bd2a4c3394754785f5b85f23c965dc5931ccea318e9c93f75a4280939485464062e4051649dca11648e1c2f1be5b9869398e45cfc2de7f010df4592c7fbac3acf2639166717ae58e8eb30e5609f5f7ba9c28d6e1ccdf14cf722cc728d4a7194e23c8929d5219cc714ccb22c868fa47a96719cd731b57d433855b236ed22d3f31cadb7c49e5c959ad773fc63b8c50686f729d869f)
(k2 8 23 0x22c1b2f8963b89e31b1c33d8f5f55c63a4c3bd2ca949c29d1667c6c22ce330e9e8711331cbd2e4f72f9324e9864d90f3f17253856a5a3ca5a36b718a5c89e7b8ee5b886318a74588f4dbac4994e459964d99c30d8e298ce7987d31ca94989e1e649ae51b19ae3172c313f3eaa51622d1b5ba7c2a67e3190e608a727d276199667bfc26cc538c9e7f9964f8b729ca614c6e27c964981950ec5344c325443b041da7c1dadc6292462b8c5398ac5b1c62a6cbe29d1712a9f2a4ce3442fa9c493e4611d485454cd236a52a51ea3))))
(br 165
(br 35
(k2 7 17 0x16e51b1451b44ada4c99274316b69f18a9b1a274af45293e9513e5193701051bad8a3fcd1799325baec519765e9fe4d98f490adb1451b45435b8a5808e27492a4ebd44b51e63aa4499464f90e4d96ecb0c679863a3ccb33cd18e8f732e020a6a95d87f94c2edfe3b4fe639d62fa4d3e14d36b9)
(br 169
(k2 6 12 0x939ca426397b1b42c13ec5908ff8e91d9ecfc9eae49da727309f9d93690a7e2994f1f1726594653c9c2e4d13b4e66599e538a72b)
(br 25
(k2 8 21 0xdf518934f89f45a3e5b94c7b146730a6b91265b97c314be5b973211dc29a729da9c5391e9d98cb3a2f2b0a91a2a32f98a9597628c7617d8e11b47a56735b95b24d3e2649f56c933dceb37c7b22ccf31cee2b649a7c862e647a8cc76312611ebb27cf50bb8fa4ea717ae917b452a468b048fadc53b1d465c87395e4c8f92695a6c62b151f544994852b33c8b538bd4a8ff6a982688c133d4a0a6c128d3e7a8d166857d4ef727c8b5c8b923c63548a30967b26c8f10c9f1dd6f430c1518e663b46cb)
(k2 7 17 0x23cc551a7a28e5b1b14e23af329d8a4d91b4788f03a8ca731c4322c9b27c531197331cfc18b7329d46c5c5c2e58aadc9c939e68aa5b6714628e3a538a385a2228e4293c343cd1e4dae62994e31cac1fe4594cbb08cbd538a72ed3e6793f3cd6e046bb4ad1e29d36318c5484f518b73254a751d0c28e025da3a708c6959fe769ee29dcb1f))))
(br 175
(br 35
(k2 8 22 0x11ec35ccf733cb728c49a86e918a6b10152b2cbb9c9cb1b44431ca330cb71d49b9c976689cb210ed8da3e8a8bb619be75a229f242f344c4e4ed55e366f9ee8ba3e9f939456764e6b613eb9759c68988daa4b92dd5b58cdf26ceb1f33b2871f16f3f80854adcc74e515798b74e5ca236c547c62b8d431da71ae44a8a95ca3c5ba647198aa35dcb459c89cfd3b4351f96a2f3d04fbb5725498613f53519d61fe7627c93798b1a7d0e728c53cd7689c9c6791e4f96e294a927d7630dd6295372b)
(k2 8 21 0x24cb79cc6cc7242c1273452370d286bd17b3b242bb44513243151771f0a59c9368fae490a828a9d27191e88a268ba7ea90b72f8ce528776f9ca2dd1f3f854b7d1e39491638b938cb75d89b44c734c85f4e4bb56ce31d2e532d464858b524e959d0d4555b4ecadc4461c7c4885f518fe2e5d6459be37d83434fcb4b8a2a75a765da2eaaa733d15b1874318ca353d1f90a2e71a269ea9c358c38da76314c12f47314eb9a98a789889a9d761ad1bb19cb27066bad4e8f99e3baa64789f8d8f658d3619c3accea71dc4f17ccf23c63cfd1b498931ac8f3f8c61d6c324e862c6735b8eb2de26315131fc30dfeb19da7c9ac4fae46324d772b))
(k2 8 20 0x1774121453d52669a23e4f53ccc53fc62b1e427690a4862e88cfc385179f9db1527ee53ac66a3a8d9caf71ea62b7c2374f37d8a4aa1abda2285a2e27ec53d4892ec8f45e3a2e4f5898c15ed0b7489dc6d9605976916618c6b921687391764f85d952d18d8bb639d223dd72b0bb30d8aa4a1a4a982719da9f1fc9d33cc7186b71cd1f16e90b35722e5d233d96334952e4931ccf7688bb3453218abb32dbe264935e8315eabb474cd294c11a2b71bee9176e332d4611e399c666986d12f49531c95b2c46cbb63686ada7623ebb9f8bb63ae5532d))))))))))
(br 65
(br 140
(br 86
(br 99
(k2 7 17 0x14ebd1d25ea26911624a8bd48bfc5ec442f9225e9ec435625ebb4479fed5145454e52f5229290a44add9e5e85fa0941288eda6a521eea67f8a96a8ff33e762dcbd8e869899be9b05d1bc8b2a48f5b9cc3fe6293a3a9d9277999e76a7c16295768b17b96e96a3a2c50a5e84ed16ed2ed213fc698a8bd454cf6f93b282bd45d23404f717af327dcab92f2929f6cd)
(br 106
(k2 6 16 0x7352a2c4fa7d1f3fc8f7590f5b88f398f2b90b175a9e92b3475acc5c99c14e8b5cb7c5bc0c81af41126d19d4e498ee1d672c7d1e3096e52d1652dda3b51f10dbe3b4673a4ff1dd62bb116cb)
(br 92
(k2 8 25 0x75a7cb3a223b62a7994e81a3c47b3c3aeceff11edf14642982e124e92a3a4467e85a6e91bdc45d1e4fb94535dab29d6bea7acaaeaa29c2818ed478ed8e8ed88a027f8d17b8f7668eb96847af5cb4312791aa69dbb4ebb29ee79b2abaa2a456163968a8b9fe3b65215539a6a5a66a3a1ee96d1623310bd9ea9a8ea2a394f71e56e6093e3059e5d911668df96c7c2c62aa2a9e7b90a3b54ebaa463b485948914a888a9e068b9be2163a5957a3adc245d3b72893b85ff0d13e7b9be478f2539523dcdf40c9b15d161cd0e40d2633c8b23c9b3399a1b8df6589f3dc330ae8f0ea6f1847bac443a6d0310e6708b5ea9d46fb)
(br 71
(k2 8 20 0x3accd2456279a3eb30a359b3c59c3c67c0c4fb7c6d0ef67868ac59a79a3e2a9227324c48a9c43deeb70752dca32959a8b07559a6e7f9c2488b352a26859be8523a76aa41f4a5244472a496c74245fedf14b0321d46898792a4852954e40dc22a5265b8b387af4528e14fa228ba528e8b12950a3857a31875438a367885498e12cc9f1d48737b042c63a3bd25888b1748ef5e92d4754f7f9be44cff948eb1a63e2f5ca3addabb)
(br 127
(k2 6 17 0xcf37e5a3399610e6faf6c658e2aba90b9fa8c42a4c9f9be8b1be7314ed114ecd05e804df21e9644d0a85a3e58aec21d76688ee6fbac659be45a7e9f)
(br 134
(k2 7 13 0x7b9be6899e652c54e6f9a27db3428dcae11beeb162c10ca6683e4896e53aec0ca6f5ba2c37d826799a40dc2146bd304b3b18df8782dd231d5d8d1162cd2edd63b599d65b90e5399a60aa23cc9d0f3de3a334854f8eb4d91d26ceb4583064edf43ceb70876b84eb1d71f0876fa4467a6d465707d3b56e6890e7d8876f8cd4f8d137dd63ae2e73)
(k2 8 18 0xe119f111a277c748b48c5b93f4113efb2234f24aa0a76871ef0b1f667a831f246df19e779bf170918e8b3768b3668911a88e2ce821f5ca2cd0f5b872d1472bb495988a0acc9135852c74e57498333cb12de4a126b321cc14c46faf459b9472a9c5993145adc679c298ac4a2966a528a8ed0c8eba4598cf6097a7796e2f5166f8914987d538b33f4ed65d94ca5e475c2d3b33cbd8acdc2ed0e11593bb4e94748ebf5110babd48876a1c92b1304d12f52d4951521c32a9c42bdc42bb4429251f528b740c8ebdd363bc8b1ded1125036692728af73048b40dc217a9121d1f1d4cd17ae126dbf29)))))))
(br 82
(br 93
(k2 6 16 0x8933a8aa719473404b31d2cf129599dea338c38dfe3fd027b14eb919ec11012a9de338ae8510e74a3ed51de53916b7)
(br 81
(k2 7 22 0x304ff1825eba4952a82bb8dfa1d2c1239c254a9e8081c8aa753b47d5c8bd68a3c47b34609dc23d7aef224749de5c9eeb11722f962cb0373b50b1f4eb344b1478ee7b996b31965c83e6884f859d6818c19f8d17b952718d166a7c27d053b5a24d99a345668f8ef214750bd7ab70194ae4fa5afab091db799a1d2d145c279f4ed304f73993b495093b64e1161f3dd1e49cb13ce523460649dfecf)
(br 69
(k2 7 19 0x11e4b74cfd7a6a93e58a9ca927ec11c70f2a681972cf182ef11e33bdc42b34770fb5cb2c27e7ebb94f335ee52e76898b9398b94d865749964ed130dc737789bb3d292e474d6cf787adc6a982749de66bac56c9f9f96e27e162ddee659533f5c6a788f7f8ce3ba1ec3)
(k2 8 17 0x2a54b0c33549f4290e2c427ae42ab0ce527d1e13ec33cbac3ac59b450f1dd4b2799e6597a5bac6910b92797a6793e5b9530311e13948b44cd1e4892e5031728527ac61f0cf27c4fbac9e5bb0487a156315cf721cef1e566658ee4d8b367a0617285354cd3dc5e9e4cf1d627922c35387ba3d526719a5ba06748b77790f65843d0ab74d82461eb719d9e5c88f27d8221f1f618345224493eb73844713e5513e853fc59bbe4e27c8f2dce540c67548cf344cb2c54127cb711e679964f96eed05bc752266c247d1fa82a3ac111d609ca76ae45c96e59912488ce3bb0dee73))))
(br 84
(br 94
(k2 7 19 0x1da435b8ea449e649ae51316e47b345c96e37a2c47972fb27e9b136e921c47bfc749c6c30ceef0e947aec9fb7c26c65204ce1887d24a71272651b48622c45a6c67334c321d126a8619034d99c6922cb94287b1552067e5c8cab1963a2ce43de64aa22d3f3b4b9a781bd469b2ec8b23dca2268b3be46a7)
(k2 8 20 0x5898e6710593bdc61a2c75067939057b9d31d0f7828f66591e5c8b9414a3474cb4f81b60a6963882bdd6e1d46921f11948a2c451d58b3494875c153f2c59a96a831507b4391e6399a0fb051d4c388905a690559cb331ccd9287531e2a31d62950fa5ba7e92a7d1524c3ea1c4f9b459b7c1f51651add7213eb921d29398bb2e4c34a8951f48b154bb4782ed2a8f5888f3445bcdd0a172b737c94acca723c85252bb288951149b3a53b1b4b1162cd14474a151d63bb43a93e5398e478bb368c782936811024393e7696e3ab94136e9639c629d76478ea4a9de21cc3598c7588c76596e21e96bb4bb38d1d3cd3d39485195720eb4f9be598435dae45d99d811773114e690ed5cc749b136c72c4cb2dcda4fcdf2229f31c8743c2a8da8f0a245b420aac210a2488a559ad5))
(br 88
(br 74
(k2 7 22 0x30c4b45dc2541455d25dae46f49d1330dda45dd6471fe7717afd0c723bec63b8422c72d117663b8c47a16ef11e63172f7176cf06f769fa868ce77b2c84873244c2428ed339fa3f5ee5e99e21acc3dd9e9b1c2638867f9724d9d69f)
(br 106
(k2 6 15 0x334dac72dd4e75a2c7932c27dd6b92129318e8799c4999b030eb45a063397a5ba6c59b044d972759666598e731d2bb)
(k2 8 21 0x8f27cb3344bb24c28d8e5c9a2778a30e88a5b91630cc7538ed3453e90a1418f4929cbb214b332cd176c94499da2e4854f8b93c8b91a8ca6d08522aa7768a7aaa4471967451da13e514a47b96ea72e50a488539f5c21f4ed3862a0853989e63a7cf20e175a9cc71450b1deb733cca244c609dc253f51a15151e4e21a24f9c67f8e229d724dd1e854545c90a35172539a2389e43ea4516cd0f73ac8f38c59b8463669d41ee3eadccf0faa722a76a459a619829b03ca1233a9d034287d8a9fa215c2a31c46524c4ede7034785cb1cc38783a5468f30d7631cda15c3fc714291e12a9c5c8d442b44479bd1623d3f43dde08553b1cef3b829de7151959e146650f29312651c546d408ef33c8b4546d4d81c51e5c9f674936a333cea22a7d2e522bd)))
(br 92
(br 79
(k2 7 17 0x38422b6976a7f1540ccb33d39184da8b1aa731c23d1747b9e670a22c10eb434eb051da8ea1aa320290b34888799f68b38daa05f9f8868b1e5da3350568834622cd5190f728610b78e8e2e51da813358e3b5c2116cd31c3902c4f5ac613948f1cc66b3cda7d06923c45174390ed1c8ba730ab3f6398231c5d394c1454d51e8c1858ed4559a0f4734d8cd184c14fcda95)
(br 83
(k2 7 25 0x23c6915cd5174a30db014e51d26d25394459b57a1f48a37daa0715ea8c7a28cba2f4f217a8b32a04272a3394d5409bc3e9ecc311e6aadc870fa9303e9c51e438ca3c8c6bb07d8da8b5e91fb686d86881308ca8288b355da2f4ce0daa6a7a812a87a2f4ba51a241b46544a025d91e4d8bd2ab3424daa31d4f4fd7a2f5be1ee3e166bd478f722d6e2f586851da829ca91)
(k2 8 20 0x1da3b4cebb334c32f4871cc5d91c43b046f3840f69133cb740d7a398c71dadf3348b4a905608813c8cd19e9521cbd204ea9b076aed2a63a4c3edc6759be7f9ee5ba14494fb0b72043f0f0fc5e93c751bd364990e47976e50bb114fa10cde9513d1d0df0d1ca750c1479ca70a3a5711e5d06f769ca6718e7718e650e53ea1c63bfd0238d9a2447d1d56e1bd0a23c798af4f3fd1f38c22a9176cfd031024887281a3adf0c779a16fb11e8f98e414ed9f88f3c94b2788f8188f43b957aa300e57685accc31cd2a458ee6596ed5)))
(br 94
(br 83
(k2 8 25 0x4dbfc4d91627a0622dbe810fabb136a32434108b474bb19cfa4dc2490cc4459371109b0bb72a2a7d2250301116d1154d55be1289a72638da1ea2a939fe6f976448d2339444782aa6c675196426cff0c51626d463fec6939121f4ce7130c619e4388ca72862639121eb840ae3d51a06448a3279be3ea1c6aa4282a02989c23cb340d22b90cb30de7b23c219f4e5518ce4d9124fcc781851cfce527828e0279a4e698482aa4d1d6f8479466930c7d5d814dfe368866937d1685)
(k2 7 29 0x37d1ea32b8de28cbb3499a3ca3c7d1b86f218da23d0ab3048b3c5f335774ed46d11a24793c28ccd5d9fe709226f99c5d8df3ccef519ff2713b37cd151bec255de599dcc30d12badc0cd3b522d1394e11d47d3fd468717689176930ce779bf0f0cd688f393a2e4a9fe7db8cb799a70a3e5b99f031e6719be8b12270b1c3fc9508f25502728eb0921471519126196e49ba43ed1f10d8e5ba063799e77a1e9b))
(k2 7 20 0x414ce429be39b542eb845112a7512aa0b943a9f5664d9222cc9127c6d4b51d1f50221e7bacc9b475fa21a4353e72a54750eb1d2dc873f546081599aa61a54ef244cf2dd76c10f6ed29c1a20fe3a69414e10a29b5ba163d9c66598e3acb76192a30c30c7b768f76587b6fa54709bc89174b719e769c2a30a332865229443d94e855987b6a8c33a93ecd)))))))
(br 130
(br 92
(br 147
(k2 8 21 0xf75997a5baf648886659fc870ff0f16673166a98f6a0a541fcf749a745bb0c2747d152e949a3e869f661b1ceb16e21abeb190e7b90b3dd1d2f91d3f9e62de3e4a49ea319ebb146499f661bfc758f6115ca33a7e2f59a31c66335ee28234af4fe23a7f5b8ff5d8273253796f3f3dcbb51a9c3a4d13d65a0bac13cd4a2561a0fe7d31d592a475304a0a95397685d615212a4531553a1f4a54349d3b5ca1eed14953966876c94218fe51bdca1bd43fba43b63e7d83ec71833d3ae7e9f)
(br 112
(k2 7 16 0x4ae964ea4647dcaf73b463275ee5294675a2289a2f391ea2769ab6c84909254858e9ea02759f47598f0d1da3b6562e93a91a424863e506765261a23e7275c3c31e571507bc853a31dcaa2a2a87a031d)
(br 133
(k2 7 14 0x55e5a9fa8ce33a42de7eab97a45b94cf2864e59e8ea5a33e565fd5233e964a4c3475379f892ca4d1668cf4dd2316f3f476def713f4fbac8ea729cbaced3948b2dc8aa7ccf9691d505ee3de4a1ce563963e8f0a947946bb)
(br 91
(k2 7 15 0xb7c7c798ed748e945a433f2b70f33c43dda1d8ed9fa4243dca479fc768f23f98272916749cc53e1e7999b0138c9694b51bd4518f25e952668a94787d23c914588fa8d0a404ed4db1d16549ea66936489665194a10c9593ecd538cd8686ad043ea94cd296a78e84fa94cd1d47d6883327ccd1d5da22c919cd86f7)
(br 84
(k2 8 18 0x125cabb414c543ea448aa1f1d1d687a96bd51450453211959f922cd7bace8ab3692a52ce9d6bca8a1f6429b8875991f7490c7ba22479ea389ca3d9d21f5863a63a6a94f5ecb45d90ea98fe6a9163954e29e4229dd62ecd58784ec3d3f2832d4858e1468724d2d294d57b83eaecf729d86334ed0fa8f1da3ea94e519ad50a252a74434fd7c539ee43926598ce3f89f758cd4d9215e9153d4e53ac4fbdd463ad863b5774306f638f62f8f7439aa658e661881459d65d91f3de1e29cfe3347d294cb0ea7114b1f1f6d514ae914a3da753e1bc8743d677b)
(k2 8 26 0x1ee9f13e5d51a9634916598d5538ea5e9fc12d3f4fb1ea78f64090c1fdef1f17c389d696bfc518eb3f8be9f89f8f87f3383c1a2713ad3e3b8d25397a27d023d954538e41d67f4f9fe5991c458f73fa2a729e61fccd758bd42a3c930ce48a1c75b0c759ee6314ebb1eecf1da3b54ac09f68692242869354a35e90f4e46394f0d272ed1cc76c5463cb47697acf0f252a7caa1ec8566867a14a70f53910ac31cccd4e8bd214691cc8b1fcc11e45ea4432cb422bb4429d49d38842c355347c29daacd27d414f48692b2d2829d11fa0aa68693e60bb47ba1ea0a2aa28fb9f87bc8e9675d9c45b0c3a063cfdcabd3dc90c3486bac75a3a74c3c869aacd0d5668a32457a0f52a7198652cb46793e529cc5299b1524a95a3e39a2a519d6edb68cd4fc9319c7721c4fd4e769fd4f47c43a8c519d6ff13ecf30e869b))))))
(br 89
(br 71
(k2 7 17 0x14b3dd9aa56796e4a9524c9aa60986731133dcff3f0e67b99c06e85b1896399f661a3e89b7c3390f399bc294fe53a3e54a16345ea7b860c95c2a33cc30461cfe165399a529aa304fe549e6eb12a768fa4890a689824c99abb)
(br 57
(k2 7 15 0x2059e9d3b90e5b8893f87f859daa51a29914a3f99a6919e52a545154abb16e8f8ee43b0cd51d6384ce519224396ec104ec9c953842aa64df608993d5a22759e1e59a37ced384b71e4fb1f4c32754a9f28a878de6aaa69b93aa9)
(k2 8 19 0x334428cd37d230d3941470d24cca4fd0d53922bd21a4919aa90f3a294634a944c8295a3371f4a9214e53282166e653957a2250d1a4e5214923d2dc711b4751f4853f434aa4bd32852a44cf4354614568994a93f4a54cca41d29137c94a650d3297654bb428c66aa4ca529fc2f4ca67a540cedf1dd323f83b4f96e51b04294ce219523794e4f8254b26747c4311c52922a714e6d0f29f2a46f6f833b7ca71bc9f758a9334a533c9f1e4679a42a96ebd30467a5421c96910de6751a0407adf549fa3f8fa2557a27d9a4396ed509389ecf518ee3344964ecf0faf7244373f87f33927334f7539aa43d7a3349f759861d6553dcc3608cd27c6728a7ca1a38b3c48d9a3719a679fc66af47a9c23d93ea7996950436799b1323a66bacd509f75842a190d7ca266ab041d66750cd609a3e4fb0dbe9d)))
(br 91
(k2 7 18 0x3a444dc652af4e517aed4f4cf176c3152d5434f51eecd11e7aade72881519c62a4c37b8651768193a9c93a8a459c6878a9638c3869aacb13652b0442e6e52a5274a6e4dca54f9cc7910c5e66ea291da18f590a8e4e45881102205d2a31fc3b9f8731d27f27e1e1454c9cca743c812a57607fa1994a29cd797b894a3a92a2a8b43c879cd452ed1e2963ddeaa8a64c13a4ed2f61a3ddc6d1)
(br 93
(k2 7 14 0x344f51a3393449530dfe399026aaa47ab3c1d586479463fa4e6ab1c4ed574fc7f7f8a963b8c23edf4aa94cd93a96a224ecd68aea265fa132fd21836a2523548a54586738d2149cd15e87ac9cd12f4f23f4749fca9406861fceb2952772a9c33d4a6891e345530b)
(br 122
(k2 6 28 0x6f84faaa4da9ea6c19e6431374b2ab63136fb14e9130c4da4d8ea91eea51367f1cc8b3ac53a243dd86939f686932cb186e918e9511796a3c4d94ea333cd1)
(k2 8 18 0x3ac45ba4df25419d529193e27b2cfb1eed109f529cc6f932689dc4f9d68707dc2d4a8f101555964daaa9d2b6fb20285136e9186ed07da0bf430dd2d51d27f986519f6951d28f54a1ac733c759254749f3b4c393b44651a267a4a4a9863fa3c74cf468a1701528a332c9f2553a13ea370852b2d32274a33dcc33ec9f4d8e963b048590f1364ea02c75489330d2a6a9462029f43c8b28d96216a5688734384353b8c74b44f3334fb122fd3acff4048726c7e9fee319a7e9fec75184d9fe66b1c8b37c89549633452637ca931d861c7212a44e64a1d3418e91d68a56fd1123ce03150657f902949aa3353a4067a92a1aeb1da74a3a799d727242939418e92171b954ebd))))))
(br 135
(br 150
(br 145
(k2 7 18 0x10c21ae4cd3553e5b9093b6f62e5362dc9bb79fc1beb3b19de43b264d8dce3127669225c9634d9c6c709f2dc86f7163679ee6f98e672c6c30a93353e67a125ca4e689862e4cf30d4a2e50e2e4cf37d27599de244e5494b92945cb556e731961cb6f3a5295b8a93553e27dc638cb7619be37e1a2dc9b63a2c5694a5993215afd63889a648b21d5215ac7355223e4d12a56ebb)
(k2 8 17 0x31ccd1ab092b6fb3ad4f1115cc9d6f434e30ad63902479aaad9c6f314d7c9e6219c6ad9d6bdae71f2924accd5ad4f19afb2c6c3888b59cde62d6f35ee6275cdc3b69e63c4c899e66aaeeab9d24fed62daf3226e91fae33be6e44d375c95b8fa4eb193775c74c1a6e71aaeb1a7e939d6d389b5253f49d6330ce33aed656ebe1e677d3d5b4dceb3a627296667e598d5758b94fdda22ae9b185cc75ca5c53f8993f3b74e354e5798a94e8e91d2d5274b358e56335de1ab314f5013449d7c8931da68b3cf73ed5b2e627ec6bd8aea923b151267bd3e6ebdbbc932b58f33d7344d375c4595a27c8ef56d54b8bece91d33f0fbb8ae6521763e64e6ac248b15a7e9d674dacb1bec5bb461b3b))
(br 160
(br 91
(k2 8 19 0x5490aed1164d9d268af4b31dab117242a6e9f10a24eed3f58e1e62a1b67e22b5b49443458b7a4576ad15b1cd727b849d22ad22ce126c99172cb6387322e6e2ccfee5074ae5161d27f5bd1e1feaa4a47f399317b83fa52730bd661727340c8f8f89122d021f57622e6ea51d272ab51e144feb94f8a53197a4090a4386d548e923d663a4a5448e5225223a6022b5f2295036583fa02b37e88b7792527c4322cc1244b114b3114b013bdeed5)
(br 79
(k2 7 16 0x2b49e4a9f665b04ef182b3116d52a4d11967f30c7b9cc40d9691b8cafa3a93a7aca8fe296ea295c22969a24aed4a91d718ad8a88eb04ed2947f728891518ea22b8abe769fc876aae4296b97290a4da2a619825489b2655a03eb864ab93f49b3ecad769aac7)
(k2 8 20 0x49c71bbc8f186529defd24e47ab46f9de719729311e9d3dc3f55a77a1c2b4e337d76338de4997a38dd237d72a90ef2e4fe6fb2c3f9fd4b126dfaf88fb78273987f77b1e1fcde126a93bdd6254df2186fd463e1293f93f54a975f5f447dbd8f3bd7627ebb304fd43847bf47f394ef7b8a9d7cad264873b837a2a7e8eedf1ccbb5bd5f09c8793acc7e93a6595ae10a56f937779c6438df5c97a9b0394ed3a4e11a57a9b12a8f136935c8957e8c62749b355963853215d5f2e55122d5a1beed40495215553f4cb3a492c7489ab4d5455522a4ad2e4955d858bb4fd204bd264c33ec8938ce92b64ec7)))
(br 60
(br 170
(k2 8 17 0x474fd4fd25384ed262f31aaf927f491699fb8c63cad0d2b6ab9c2a7ca44c58e94c9c84a3a7ca4e94d4ca69272dcc338622434ef2b477bb5313a4d51deadc965227dc627cc723d6d3bc67adce119e71a6e3b3712518e7190e7296f4f524d137d2998af276c8c8aa22be9373a49d768ed63951a7a024dc9922d1534662455f654e12292b15c55123b27304d13852b4561a445aa2dd0d53c86bbc591db4932c76ba476c547cbec4ccc6533b)
(br 180
(k2 7 16 0x2a3291fd66a8d345cd24fb9fa272548ca68e9a4a533b56494c54615d292c9c4a64a88a3a2cd1e4955a546f274a02688e523b15a4cdc3e4646ca59a4b2929b155266e91c342f4cd92962b8b0a1ecad2c6522c5fa2c5ca435c28a9293f6761fb25274e526c92b7cc34563b31)
(k2 8 18 0x1994752b38d51434e13b5593e456966389497d925a79155ca3e2e6da4fdd286ca4636b2475f28aa92565fa79925abaa290892b2ca523ce92544761a74ab45bace533724b230adc3493455252cce919e6e75c9c7e8ad8e8a8c24ed213495b61a2dd1d49ce15b5715c94968a0216f652ccad3b549aca9a525298a91d88cec728cd2b4e3929377c8e37e8e34951d918e3528e55ca2a4767615b253a4b92ca9524a56b36525353b3ec4abe44fbac6fc761b312a2207513ce7e40d5ba489fd6eb25453fb190349e9a26f517589b4a55189965485514954da98889da92af286cdc4de234da58b2d250d7ca46474a4c24ed476a30d212b323b7923aa4acb6d15186c7c94a64a4a9f59405112a74d0b976c548eb4676056a561a52d9452a52fd1fabd2eb4d2468eac6b2ab2a4a429fa53252b29dc56637d)))
(br 50
(br 170
(k2 8 21 0x152d59e9bf2327b112631f424989f2fd243271fb3927a939d27ca12ed1234e5f30d27af3273152229caa66ac94b2aa73f2227096e7ea1a89a4e8a9119c99e9e870c4642385e7370c74e64698d242dcedb8b06478b7798d13f9836f9314fc8f2ecb777845adca52759e52c9153d494fd717e85bab5c21da4eb0f374864e52e131d1666f9265ea623bd8243a926191e3bd761367f49d9e0ff635b93d4589d24ce33ed034ad5b19ef30e7832a661b065b917639b8a7bbe13291762126f3b4cf3ec73598b3688b39b8bb344ef3f4932f51e3bdaa166cf65884b2d3633c8b475831151f15c949fcb11a2bb1dad55b8ad264f3384e9136ed4258f3b)
(br 180
(k2 8 17 0x24a939fb5940509435494553b4f42ee6ad2d5753e227097a9e9fa8698731929aa71a7286adeadaa693aca95a9276a763b4cd30c9d2e4e39ec8c54926669965c909488d5769be679862a57624d122b48f45856cdc8933463aa4df2ceb91c46fba448c349bac536495115d4e5244e124b311dac34ec748a96727e9c9fab32e49c9649f9f4fb928a99833753cb786a763f53755d114ecabc566221b6535459bf49b2dca92b4b1213752627d1aa711dab94967b29)
(br 190
(k2 8 18 0x57e228acc4b6a633b5d49fd6c4c4fd3e5015e523446cabaae34f2632154c4c61a7994f8e9f2476224758684a4227f1da99ca252d149d3b769754855747d534a64a4353b4a52591d6494a4b3f3f4e9664e5425278e9275ee1a4ddf224eeda994bba929b7925ab88ea96422973b4852591d244e8fd528a55691d7b90a525da4a982ba9294761aca89fc757544529434ed3062a4a4f344cabc8c91d248ed4e4b3913609b3fca44da9452a4d1316663678bd3facccd3049b15cad1ddde26d0e265163bc952cd7617252a6c7f7b8df32d5257ca9619114753b4a4c3478f71ee8f9caadd3c1f116ed40c7b90ca79fcc32ed6f3d)
(k2 8 20 0x14f2b68ea6e9293f7e959938d1a790d8a93fbaca49fa774b29eac9fa6aae2ba9ca15b4b2ceda52e2a4567630dc652e1b312e21a2c0a7e74d94a5355753b65280a4a4956588925a5d4c68a62ada9f21115949297e9599b915869834a64a47525a9af25b50d496eb390fd163159db2a72a4aba90d4951522ad122aed9492579892c34ed918c37587492624e938693facd944fda24d95a47a6e8fe1449e779539461cc49fc94adce63a3f553493b56e929323f9526f9fa2c92a67a3e4c5363ddde2e5268091f618c37192537d7930d962c71d2749bcec952c70d21b5f2b32316eb922357157b2986a4abe295beba87f6a9119294f76a7f291de549ee3b90e5b8e62de3e67d4d673d))))
(br 170
(br 20
(k2 8 17 0xad47daaf95bce349d393850d27aed121435f3370ed31e6e4dcad478c75ea6230cad718eb424e149dca3b537248ed9e931425ab1113f47daa71ab68993f92a9244c496634b6391f8698f93921a989f5bd1324d4b13acf27f8356c9398e4f96e7e91e619c2c11fa6f98ec19c25e9c6779d7639bc7413ea96aaa6a493d30dc64394b54d9e2ce4e5b872a3ea89ab312b58e2f4e31fb253b672475275454b5352586c8c9c9c2b1ab6a8a268f915a492b77923a793944ea64e50d4754d5264e23aad33486a54ed3567a2b4cf3bc39adc67a2c2a6ed40d5a799f6779c69b9bca498a3b372cd03678ce479762ccfe54d0e475de3b4f9344528a568c7456a7468b343ee2b311f676a54256133d9485299b1d4f866ac4911668f3ace10e556adca49c29f1c2759a276c761a32cb33a4fd3bdaa23ae926ccb15acd44ce11d293c258f3b)
(br 40
(k2 8 18 0x1625b9aa6389b4f9c6e90bd38d8e891f47db0c71c042dd36ef4c5aa9b912548b14e8b79c91da48a59e8b76187e99b3138838a14d5849de63916928b2b130e1a808b160b2c71aec355323b54a5e99a608fd4e9d624dde1da893a552434d55d89d23c47aa50d2121fbbc23ebe3b17a6f24ecf14a679cc48adc4e9826694a9f3facc4a64e7e9da479862a56e27e2a5d982334ed30d321629d30c8a48c9d4457a49cef24eb71be4b253953ec8ab3c8e9dd4ad10e188962748e1869fa21b2948cfd2a711ad8729223d335f256ccd3bdaa27cc733e3a38cc72f44fb3c9323abb18ef9176d5818a9214910cec71f43394ad118f3f3ac68aecd249492c747524abd3a54922d955e437dc2439234f1c2fb34438e2a47a9582274d12f486aecd531ddaad)
(k2 8 20 0x29a90a7ef944c9ec9d15384ed52454df33926325256b59daaccdc5e95b253b5514f4d54566e4892b75a3e3ae7e35612495373954f4fcd54f6623b6731129e929a2a9a3e52d964fe922133f74863d8d253a4673ac739b84dd4ae9495499393727d253561b1d14f6a93a88a3a7691d86986688fd8494f6393d3b54f5454b938ef31e4a31dc64f50d54e56424eda489d3b6732318e5895258c9b6590e6191e4dcc74f5395b84db2cc331cb760893b04ef5d93d256132910d94a4e8fa22989aa32cb72ec4cb1e9ea7a528aab591524594f4893a48f95a9529e534070e1f2994789347cbb598cf334cb31ce123c74adc74a6c6aa9459aed0121aef0ef86ca6122ccbb3549d15aa916456976a515a5b9de7d15a67a4c59a249b16ec776893244b31228f19c56c0df60e6b719a9f26ea53bc39ca459a3d033ac8eaeda33b)))
(br 40
(br 180
(k2 8 20 0x13747b950d2fa8ebf48ebb49bd35531cb3f3e4475caada7a9bcec98a3b13123202d59ea6e851f29dcac48ca972a1a989fa95d2480ce48e95ab6a5676c441f33d3f4996a85cb561a68ca44a66e98a7630dc2769e64dcdf8e898a3b63a58ed72c54339872717b9bace81a9e9391d9e94da49597694d29b834458963d7d9f89fc46be296d55654d524c79184dc7537869594fd51a991153553356562c4919d55321d5f264f3404ed9c888cfca8d4c9fa0488d34a8c3486963391da77b4460cf65325)
(k2 8 18 0x3a49495277ba63a70a02a5052c755b571da7b14a9d13d42b3442a1abd2436d0a52edda6199b4d23ababf4889f25355274a124f61a769318e931536da15a759f33d48531404e913e3fc3537a885ed35fad516d4f6a245ae5093a63a9095a7e9f28089f8694d8891d4f50d91b944e6969ea22b1a7e9085896656c742b63b0d23aa53543567b1153480c8eae1c3593ad2944d27475092a694ab2c1ce49ca7f492af232787ba3f1d355234a6622749cb1d292153d39463cfc8199c63d8c9eb7ceb0ad5c89d589323090a5b90cf627e4deb298c445cc2498b8549262b1c8c76ce57b2523aa9a7a5ea62475aa709537693179ab69293b9493f475574955349d3d1633bac93b4fd374052524292cf69b15))
(k2 7 15 0x2632927a4aa551d3855b291830916f5112b498691d7491d3aa0217b0d98d94c3808ad948c37c9d689a768e9d284a2243529424f3445652a662d548e7a70a7ea8a9a889574266247626549324f6567db94948ed4a676729e626e3b1517a0e55c9c467b04812f63a355322e5da688c12b53126f5127ebb1faa94f6524dce5a689b80854cfcef1df3726f6d1de98d649fadca7c8d2b49c6ad462325)))))))
(br 150
(br 81
(k2 7 16 0xc142c07294fe3893f859523055a3d4b952d629f296bd27ea5c7c93887a5bfc276a9478fecd1fecb31f6f0355e99a3daaa2f54a54a3e295961730b4f82a9fb6352d6632cfedf1a29fa3e6f93e59bdc4f8552b69f5bc15d7a58ab64e3d5fa3fd3652e3e50dee1d4cb334e3254ad2f552c7)
(k2 8 27 0x7f0df5c95a49d271fcea1b672548ff59cb967e76c70fc31d96992ca88cfcd5172d115a3fb3c3fb04a54f84fc9d6638d8617c7f4889b3383fa94bd31c6e03754e3c9f30c3f42d431fd1e43d8c7b93c6f8df5986f8feb3938b3d18df4387fa18df7f8859ff27b187eacd1e305363dc7f6787c8cf60e229b1fcbd4ec4dbfcfd49cb1a76a924eb123d176387f79d2c1ef3b3f49dc5d1f4ad8e13ef75bd7b918b96f92b47d374ed660cf569627eb1d932cca9a5a16658a961885986a68c368a7679a7c91bdc9118687166cb5bcff939cc13660b3d7247a7e50d5a286b92b4e333c91bf49fc2c6fbdd3e2e57a4ed5231d968b))
(br 60
(br 170
(k2 7 22 0x609ea52996939c29f2049313660a7e939469927456b547f3348723cd127d8e7f8ee399168aa7e499aa71982668c74793618ecd49d7b28d4e27da2b11824d99658b3c1de4e8f91e23dc2528ff438c767926bd0ad7f922539367098e8499a6a9ea7eb7c27c939389f3986e58d273387f0784e37c73af8df47891b85fa438a3538fd679119f92385acc7f8e64f966c3)
(br 160
(k2 7 17 0x2e9367094af52da63982e50fe4de74452da4d95ad521670af45197a6f937151279298e42dca1fe864557a1eaada88ad2f5152a8b96a829d5ac74d8f5708f52cda21eaf761d3423f279491f3dd5123e4a49df23dd364961688a2a0fe439c3253e5154fbb42964a5959a92719d23854e588b1568e142915688b345d297a936638c73dd864a4c32f612fd)
(br 180
(k2 7 15 0x953f4d524ea8a7e0ab2753517446e28a89b7e8f549531454fd38ab5039ba53038aa9e858ad40c7f4264622b311ccdf50d3ea59494a50b2453b1ff4d939279f91148d3b4fc91bf49dc9d2942e4a2b62f6324e6394694a2af31ee63a2e8aa969fb946f8c7212df495275254db1963a29273de96253254467e49cb333e2b2b)
(br 200
(k2 8 21 0x3f4ed434d55d42535186ae238a164a5368ba225164a8aab484a627ea2a88a2e48d2c17b314a4c756cfcb8a9a429825293a9297b2124ea6a93273554b50cf7869fa4c62a21b27859159f83dd0391cc68a4c62e19f0337d0919f154fc2b62abd15b27122d530e524a54548d0d8890d2b44fbd53f2f642144ad30c8715ac722a8f24e7b4fca72f64b631da909ea849168a8e139936f314593a2aa59fe47a9e8f923a1a1224f4d495099f8b13f4e1304a52f51598b9429d7224e9f2c4fd26d8e338c75e94b37d9e61893b7d6648cdf42dee0b360c9cf73546723c7eb1d4b26ce72b)
(k2 8 17 0x5254550d2948449e5285bdc9dc547ba2d7b24f6f24e92c0dca84a62496c64ee224460649e2a4c64249de6a1858e7727959038b90349d4550e535f127a6ae2df15fb1b02c296593aa3632a2f32b486b96624c551ba95195951888f524f0d9084c6a35f9289b2b50b384b8c9cb19fc93bccb1cae8a0b993dc4ad4acf3a1c8c918a2c9ee27e89b8aa2e9488acc5233dc8a9eac2c9c8aab4919fb45b1827ea3635148f9284f9f2ad9084f98f277288ad8d275165649de7371099d83fe1b3b93a6e3fe2a4dd498592588a2e4c68639472d0d259091f454ad445174dd214968a0ff2731d1145c7322de63fcf931d1f3b51145c733de574b)))))
(br 160
(k2 8 23 0xc13f62a3988f689c2a316687172a91254791643d2c68ab43fc9c3456677183034ebf582439623054a238555c8733dc4f70952294e12e4fe30429458e1818ad384b93d5033dca29f07f40e4e4391e1ba4cff09f609267a9fadf13e569be9b29c0ed4dbdca940d4337c81ab572599fad504ea94b950d091bee11be9fc9d4e52c9fae4e140d271c25cb7d090be378ee439c29111ef351af42e4df9389e2cdee16393a7c43bdd5f56d3b52d462e5fe3dcdf338f721cfd2a4c1264b13989f458e11fca322c873de06cb0a293f8aaa4e55c8b98484fd346f1a4ed355ea22aad27525162f54a44fbb454af4255da4e95a5ea4684a8e4e12993c25fa2a456c5509304b910352e3e9faf484a2afd1aaf54db1c26e8fa4ef721c7739ade7fa7e538734891e1daa73f49b2f48f6392531e56c3)
(br 50
(br 170
(k2 7 23 0x29dfe275c237d12bd244952b49917a870ed5ea947fc2c7f166d10e15e95a5194a68aa45ea4c59b549096684b3c3fa4ec11034fd7a3b8fe43a6c2b4a54dcc149ca36fa0654b2c72a12b113688a862b5da26df22b5aa2658207153c9d6219af94449d548b13f891cc5fac724e399fac3)
(k2 8 20 0x137254ecf3242e13f479d0c9dc7c90c2c88dc463a7f151ef2713da5a42a2bfc79a071713128b214f4de26d9e3f69e8f9e684c8c2966363916818c7938633b8c77b9fa31cfe4391ee529eac931a2a7e9e9da929e661ca4478cd304df528cd708b3569161bea35c8b15393219aa3439fe498730e2a33f4a922c7f24d96304a74d8f761876ac565444f91ec4d95299136c323cfd63ce4919ea8a915939156a9231fa49e533145491d0c3f6533b24eff3e498c455a45454e52b0ab649e9e4f6b363129a7dfc70d271a24eada596352e2e4c4a93f52722ab992893ca5179f83fe4e91c25297984ee96a9a92a2c953f4f5434dd237290b495db2354d592c4e526476bd4e93cd1722f0d3fc93be498c54919bf1115a4d986479823f94f299c847b1cf70736f8feb324cc349c5c97a63a763f9eea718e7bcfe5769))
(br 170
(br 30
(k2 8 22 0x56a8c6fb443713a7f26c659bea53fc5999c65aa440b3433966871be8f14aa73550314e9f9fe4788f1659fbfc771ec4e99a7f94a48b7d46bd047d02b3265be4f91e73056bd4cd2949b2f5be53b3c6f92759a7e8199e40d26339363854647b04146cb938e69f9826699e47ac440e627aa2a2764229e7e40d635e8a77f9234fdfa27c9d4fc919386917a9193a7b3e49f518a723ca358858bd4ff49dca28d8258ccd84b1c09d86a9cf53a4b11cd8e608cec3)
(br 20
(k2 8 18 0xa51a2a338473939529f35459a1c70af48fb34519625ebfc5e99c27e7e8b2524f9270310315c429a57a3d9f24f885588b33f9aaa717acf1fe599292f59e3fd4a7c9823053e2a6226a8f9668c149ca51c27cab4fd2a59628a5e9a266a86a385b7c93a4219b273d4e51cd15588cd3fcaa2c4c607f58a9d2249d7a2b4ed334f93549f4d8bd3351549cf52755226cd57e89b60927304cd33c7b3e4d584b1cb19fa9389d39a7e608cec3)
(k2 8 20 0xb19dc8690d27cee748a776c9c51b94938eefd0ce609463f84d1518e7fcfc678ad27cbd17b11ca9970311e81a9ca926c5f23d11638a73b92740cfe7f88f39903438f567a44b1922a1a769fa2c91892cc509445156384a6075356e3e1472327e4e49e9e49de63ce7e85dec1fb5359a52639fe4a4d53855a4a58248cd54f8bd888bd85b7c56866cfd037a9a23864a40daa1eaad76a1a84be4272df919039492398a22a7937a894fa19458492958e2a858b3d8d294567626edf426569f885d35593fd093cc4e95b291233b3b64f692065393f5192730ce649dfe49ec627cee459037c929478b8c85154eca947d3f1532b213253f58e4a51f4251117ca526ccd49cff42dbf871119091198a169f9e654dfe3b62aa1911958c74952b18f1f1c2cba68ff93893a451f4949f54cf940e774b)))
(br 40
(br 180
(k2 8 23 0x454a1be52945531444a9386c6384e6df5ec50e2aa342c3d652fd4ec7e9bea1d2c94cfc639fb1722a262f55697a8899a42a1217343868ad6a93f030ad3d50b4e5452c72b94a76f70c78ab94849ca7ba9a3f509428e59c9393f5ea1bea75bd0331c63d3c8713685b3c7f27cd1a2c8ca5a069ca7ea29532c5fa859316691540e224c586408b9608b1444f33961212bb1ca4e542d4b45d112ff3f1caed3cea3250b17a8f94a53a252f55697a4359a4e5da14e42c8e7a19c94bfe2a27cf3848769f33b37d5142e4b27)
(br 165
(k2 6 13 0x12156c45595350b43450de715216e505d92cec27cff9d8f64eeb2535f22ce172724272c5c5698e72a4e39606c19471f11f88a4272a6e42e4a4868647d259da2f39)
(k2 8 18 0x8a9fc7328cc12a46aa946aa1484a7491bf43de22949ea3e64e3e6a290a1a48e4a384cd2967a58daaad27e4964e8abcca693786a4aa2a120bb279d8a6c862a4fccb9eb94769967e9d28a8ad608b12b4e230da215a875c9454559a49515868b931dcb390b93f982939ee58d8e48dfa2794648d3a3d52949cf95347ac84854450d4f481b5481a7e93ada32e7a565832556856a4afd3049d485113e4e91830d3342957260c567217a5ce5463b54c118e772c6b332c91bdc51a4663dec63be5ca28ce54fde63d171425ea425fa58ea2515aa90a53714348548d275d53d294d515993c955a15b2128d034967ea48a345527798b31726598e9f3fca71febd26e8f729451db293352125315293752530d2469da7b2514a669728693a5324e9d9c27fb967387)))
(k2 8 18 0xff2753d5330d170b92cccb53cfe6790e4781ba9ccb33c7f23c9b1a29f6f856a6e527ea1293a4a7ba9c9c8fda2aa4539ef8d24693a4b5b24e7ea8a9c91e9f63d8c1fc672c4bd336c62a98e72c5425293c9492c4488a6c95bf50b45ec627cfc4adf292a767baa69892588a1626d278aa2f4b1726392724ed13f43ebdcd54f89f478b1618b9439963dc4f9fc7bb3c3723d0b52d66730a95e871ab4f729d8e31e7223d9e33d26609ca6591148d3f030a2c34fd2a8bd4a90d429397c9397a9234353e798b18b891cc5ca4a62229ccd27ec717a8f1fcdf27e4a19ce53f48f4a62aa3))))))))))
(br 60
(br 135
(br 79
(br 89
(br 51
(k2 6 16 0x355533f83e39c9d19172932a63fb3c1fea38b1d71b173373dc8cb8c9b9be4e9aa718f78d99efd1c67b996ef2a65c9868a8c3a09f624dbe9b)
(k2 8 19 0x24438bf4bb21c5da3c5dbbc9b1193bac49d1622c822270e469184e63d9193bc7b5d8cf2ed0e1cdc64b176331fc53d195d893ba49b3e4f31beef21afb344fe1367f8087b438bb4785da4cee49c2b04c961fdc647023926b93347b19a9b3f96e3b896719bc3b8cd19a777e9225c986254777583baeccf939193f41e12a3b982553786a9dd2620af72ed19438e33dc4b77877304df4d87737cbb238f75b824ae4952c4b716ecb0d56fb04334ba3a8fad13f90c26ceb2a7270ecfe3ce325c9fc9b4656d12d4946cbb3d84d7e91e7b87e89c9b398732449b2e48f1bc7f38873214472249b23c933de6e18285225372446aae45ca950e13273355ab65d371c49b23c6f5b8939fd964f))
(br 92
(k2 8 22 0x24e4310e8cb8c71b84b73ec799c6ef1aa3ce4e779dc23d4c32cf63b9c7030be5d8f377ac6a988e1302c9146137c713d8de3b8cc19c96c3079aecf68f08cb55c611dda5b915778d54795a0bee3ad8e323cea354e365a0a40dca8b1191f4ee31c8b2ecef2381dd77271d8829f4fe22b37709053949138871478cb3bd4b4ea4c388e29ba3ca515c2710d6e1c4262dcf62969da3b191192b396622edde1552a23c6a9c4ef33c7635471076ef254b79387ba3c56504ef7189d31dc20e248847197d88b2b495244812f9cc304934b54a3a95a4dd2a2962a65915798a0c55c6424fb679866f81da951f94a5689ec724515404e61b5051d50925476b7d9a9b)
(k2 7 18 0x7737d2a38daabb186cb14a66922659f4c7196b71c6991a2710c368a3c5b9de61a6c5ba741f5960facd23c9d3ada212765c9519435261c47d29536b110d38d361c69b1f606798f366a4e439d61633740d3691e2d57354d123b210acef0eeb71de9d49c5bbac7121ce6ad)))
(br 89
(br 71
(k2 8 20 0x119163498f9399d60dde61cc366f1d62b066cfcdee31264f3dc20a94b14d5758ce6695a60ce671a1c22331bbb0eb1ade52e3ecd9d69fa6e5bea613de6b723e0dd1f37a561be96df04ca1e824aa528c9debb22a848eb8f976a79a2399f66fcec4e96e23936299fc8aa4c333384f0d8eb1d85e258eb66a963adbe19cee4a6de21d762ecf6415113992d4ed414c5f2718408cc3acfa7da4cb72264d9ecff5f0354a6eb08d1330d263ac9b315ee58dc63dccd3989d8e6c51dc7f5d8a69cd6f2f)
(br 91
(k2 7 18 0x7cc7c8487b279a2618fa26d02778734389d21c9b4885e218b79cd4b4cbdc3e5366f1018f9dc5cd4b7bbac9399a8998c750c6a524e669bc431a4669ed3a43852a24ca404eb224f75c86929502112a51f522689fc4c54d525274acf714b530ff3b8495a39532cf)
(br 103
(k2 7 16 0x2443ec73b6abe7ba6c4bd4984a768abf43f6128eb03511ca8e9f637af34b122d110998a2696a76bc9f699212345f2728a5265d3271367b90f379d8de98a36a6a567d91d86a5a888fd918fda58e982a023f5554347ed450549d097c849ced2b46ccedf)
(br 151
(k2 1 0 0x9b)
(br 123
(k2 7 13 0x1fc2b3189605e434c84c90c9b12cee29a1c070319cc4b4389515887428a6270ef42c6c874950d4fd37a5887214c210a87b7843ab48527491a6c954ad3f668dc20b25475232152b4de963989b464ef6691c264732449b2950e21c9b668fd41509172eb43413c76964f07ea1285294eb4387f0fe9b464ef668ee67)
(k2 8 24 0x2a6b9a767f2642e49b6f8ef668dc2049b6f9544a904691f48912ad53f89ba9626e3775a768d8ce4db7cb94989d26d6f07cee56831526eb44c6726d32439bc49cfee30355be930feb92a6c31dccd1d71f21cde7190c2152613a42526409726194b3d838a4d62568551a5324ed36df378ee0f04293a93224ad254671ed835bc9b3785e54dc78f04ebf46f3a49b3acfe0671be6ea0c7444e3b314452624ef98f86f5bc4f7781bc7f49cc61fd7a4ca0a19d361bc7f219538fb7c1e1fd0f7713b4a49499d4b0953af568999a4894a7f12c9da4e6327649a6c504fe7b0ff97048ca495294fe4dcc4499dc21e0ca5a836f6f96f43a3e71d7c528ce378f648d0e219cc0ee9d89c473ac736f8f643932bb))))))
(br 91
(br 77
(k2 7 18 0x91953a993a693cca9c8571464ed398ed8190e2e51e61c7c31516b5a26278cd47d8e798de2a6733a57b52cfa4064a23eb976d6c76bbca9a46659161e6ed2957289b3c0a623a74e64589ec598e4388fd052f23f491734b4a4a0cee46172f3478b961a1af70cda9a96d5b2e5cb260dac679a0660adeeb)
(k2 8 22 0x759228f0dc6311ccd29509122b9122cb11e6f112c30a67d20452a140f3629d2bb2e42e4a65732d4a1dc862e59e2ed1e7ba2c44cee2250e489fc4c57244ca5484732153756a1a328fe38ac4668c645b442ec45a2681a3c7d628bb688861dc629fcc623d8623c1c51e9b8eec50e27d398628ee8b6586323d1331cbb11d5a991162b8e614a8722dee15cee0e68b21894c4d761f477245622b51eef062a3c4cab4650543950eb91c443a245cac47d398479ccc33d87b6388f3f8d51f47b3adde384f73cd961ca79b2d0121c471bcad1ec713a4733bcc69d))
(br 93
(k2 6 14 0x1f4172459e6ef33cee3d98cef1be932246f94c5ca374d18ad533cfe314f93b58e31dc6a51aa71a3c14b1937d1677886938e23199e3dab44a491b7d0d569a2718fe4997287)
(k2 8 21 0x37ce3056b7d0d5898276a027d9d22961bdf6a99cc79bdd234149dc4d72cf03b646cf5ca06719de7b9fc6f8fe7b99c03fa6dda45ae5092659e2c5de1fdc62c5aa3edbe930fe6fb145caf48f0628ae898c671876ae4e6315be37dfaa5458b94ea6265a95795550d23c710e2465961c5fa435c22e5c62e45c9f51eb117289404144a55cb1450453385729518a4792a990c51fa952e4ed484485965c8a6459210bcae7d37d4a2957ac1498c574805ef738d6f52a2656dbe11d728b1aacd1ec7149d5a1d482a5a1859a3aa04891829b9be1c99e44a9462a6439a064ddc648646484f6ad15a2b59a334f619cea60a06431727689e628c58199e6f91e9314a4998a298ce9d4db1c54d723d912689166697a98a1c22d8e3f4a531ce3499038f8df5e84e936b93f4c5344952651e3b50e2c4a5275eec3)))))
(br 125
(br 86
(br 81
(k2 7 18 0x571a46f23c63314c122cde3babe9f8c61de3e4b5fe2c4764d8b947b1c529167191947966bd08f5c8de399d43fd4a671ec116a52893b34927608cb7a8b93a8513e927798c73991568a7c7f962939367c86a3da9c27e6f95d4a2f4f64f8d217b213aaa2389224fd277c89f76915889a287)
(k2 8 21 0x8a9c68b3164e5eac63053e1ac962399e1b8e629cee478b943aaa1f262a9d3629dcb030f547e064399e45b2cb309b678cd26ecf1c5661369f1ee4627ccf2f4b923c9b43a8626e0623dc627cd6314bd5389f48ce3459294bd96f70f55994a93866a4eb37ca86438b34f94e4a51626c8723c9f8192929d9649c3bacd5129c8740e4626e161cc9b7fb7c3e4911ee06799c61ad3e40cc62063593e17a9c4764c5713c4b938f329c63a588f27ef613e58c2cf5354852249949c91334a548ce61e6a77f84c9cc633b8b1a5a67b16734fd4329439c84a58e67b60d7b0734fc8c4f94ae323e24b313d53e494ea27d4a47dbe52f4f034d8a70d66aa2e85b1642e4654cae7309f91bdc66b8c66cfc71d0c539fe6306a62bcd16c7))
(br 114
(k2 8 21 0x8b4ed4e4d91f0330423d031b93613f428fabd2f89f9bd2f62890a151f305fe06e8f8a88f454ce40cbd3b93f2642faf48f11f9facc6740d0e17ce94fa8c12f45af49d26cb1306064f29a1ed7a6090f2738491504f924c9926ca558c7740ced3fd82459627312581a2a1c2b95991e529627f04f8f639c9c9b5c97ad501d9fd725394a5198a2dea3a5903458e6cb14e20aa746470a4aa35e92a488e14c8b9588e14d851ae5823f90d4f89b49daa0deb965882ae4c132c89529212ccb97a8b927e62f71621cced26c1cd46a51bc7b2167514a76a04a1ac430af5722c5fa1cc616285f07d2f9fea50e66f1fc8f09539a7cbd2c5822e541277193b4f93d50d494fd4285ca7c9b2784ede6929f2a732d935ec5c9cc3314d2338e4ec7)
(br 121
(k2 7 18 0xbd31d053d53f0c5294b1a58c227cb44b67f1518a3989e42a748abb445b34ed46525638ce3fa2a68a0a2e5aa27d82304d1968a7628a330473498a34394d344c521d660f6a717c4b24ce31acb35e99b27)
(br 149
(k2 7 19 0x2cc3184f99e4b15c159fc631ed6619e8f2989f47e4e4bd26f70cea723c9f2a2f742c59b3c9ba6cc1057599fec660d11a58b319e9b64c4ba9831a9cd6296b31189d83e7f98e862cca6df0cf91a4ea58a747b26c71623dcc747d7230460c2d2f13c2f15d1f354cd1bc77315662eef7a5885a3eb331e4e305262cd8673)
(br 79
(k2 8 20 0x3d53a7d254a551aa6cb33cc34fcc71cc52ba49b38c60a4e305c29f99e68893b2dea28d4a6a986b31be37d9663a2c14af75c9d2599be2e5968a898a54e92e5824c8f76892732c7330cc16a8a51454157b93a5ab924f371275ccfcfd455da4547fb5563710b976986748c14a9367a9c70318630e06a58f652d66458c7678a55ca9c34467295ee3fa961c2fd434ed295826a8b36793604ed85672730d9628d160ae679a2435828aacca33fcd56f8c3818a5638b3718cb40cc7538d132c2750d65a6ef50faa51eaff1a28f29c29e06c709963bb4d526ce3305624140ff054a8fa4e8e67fc9c3e92b0b13a859ab110d5414ab191aa7b9be8a9ea7110d4b5aa9b0df868fae110b969ea4d9c24e90b3e92d919aaa51ee8190393a2a45a869f90d50d4551bb57363)
(k2 8 20 0xc551b1ce93447f274cb24c659be7aac49b18ec31be8733c51a3e9ba5ea2a5a53e7e212df3b90e3fa4eb30c523d1f81a9640cfe52d662cd416f8814599e40d8e22a7d58a9c4b4224ff9f94f15232071cd46338fe6681ce166299a588fe33d372d639154649b81941465be515ee8aa86ada62a9a9e9baa2869eedf1be5994e709ef3f0e7451bec74b439c5c5399667a2e61a7f03948c71fc81d3d3b3f5812a67ba7681b7ca299e43a9e7e9be63b347ba073719b2d918599fc43652aab7c6f94f3f0c56f94e6f082af8e63f9971517a43996ff4b435871cfcdf08c3b18d5f0dea73fc4e95d463fb1c28cde43b0e4f63))))))
(br 145
(br 150
(k2 7 18 0xb37b99d66b7ac6678fe62aae4c8b963b344eaf4af99ea7c9ca2a4ea8a9266a941fc39c7ede4fa9e49d9ea4a8c7b95f93a9f3b1272e53e639d27189f5996e62aec2ee868eb7c92a029d93665a4e869013452a475d22cccf7a8ed524f7405253d5734b)
(k2 8 24 0x4a4fd09bc45614369a294b92ed1d8cafeb194d7991d436b23b53754eaa58cbb3b4c394a86c4b4250ec24098329445593f4aac656927c9bd369f2726ee51278eaa694aeab49294dd1daa827d638cdc4e1565014369a4a5375450db0c6c0dfaa90b1d2f5852ab2724f612ab7d9ba52a8a1aa6c8468af28b99aa7a87491217bcac37d4f486874b2a27b9faa79bea6a52a5c94668afda6363f4e622d0a27f1e2bf1b519ca57d494a51d67dee26c8cc6d51474e5c089f28efe57d7623ad13b64e4963e475bf3b086d45da799ea27df23f8ed7b987909ca7e8a8bb6368f91d27d512649d23ae1344ed47ef211d9b9d29f58d552ed4317d294ad6f3b51f6188d916cd5bd43394a9876a7ee28e9c27e91d7c8a31fde65c5cb274869e46e2f45))
(br 55
(br 155
(k2 8 24 0x438bd748bd72a022f5a2314fa118d142986a3224f5274e332c9b11e4fc348caf47d518a64e8e227d860a393a7d0b2169d498a331c9dbc88f24c51964c1435c228c9f7482ae8f49a8cf730d8a474c642c9f315161ee9f4d861a744ea44e526d0e28d9667ae46298e990734f8c5244b9394bd518774e90b4799e3593f315c61cd12658eb52d36b70eb5c98a4c97a07d5ca96c5254bd214e5518618f362c9c8533d3a314852784eb0d1366893b1461204952f45ca1493b0c35b34fd63851cfd4b49cc35ba9c5388ed8c9f6faf629c9f13e7591e6fa757b42ce33384fa74992e48513acf2dc871d6a72187749ccf2e6963acdf4062a16e47c2ccf3989390a80ae5153847333c9b2beeb13a9f37d4613aeb2f4df26d9ab3)
(br 165
(k2 8 18 0x3cc4989d39aa6458be658734dae4255265b90c5319e6316e4db1462a645baf427e6284d8ea2a760f8c79585624c8631cfe1e6b975a9ca793a36315278ea3e2e56e67853315a214d274958223a53245275e85cc9492c7c29a9c9fd241649d17456b647d3627e62ae499172d126cb730549908538a72756c9ba28b9658eb304e9344ed2dd1d274a0af45c936e5316f332e5aa324e9d2549b454fe6aca7af84e9fc854993f8587fb786e3987f8f8a74396f478b967847a7e9d8f48503d9fc9479c9c49d4e3fd7d1f1330123e731729f33d4649c93a4d1b48492cb53f60d6f33c80c7dbeb3)
(br 185
(k2 7 17 0x3355394c6d5b23f57236850cd8dc2c4b6371323f2514196ab68fc5c96c5429c9d42a9cb92448f6688da749e2152a28d321a3553164262c873ccc38f866add3e2e49f28e5a4862a12566baca3455631fcf359cfc3067e6197adf23a2cca76691d3088eae4e647602475ca7e89d9691b245be214cd2e4df4f8b32f4e131459b7ccb0da9f8acec75a367ba2a4c91b5994f2b)
(br 175
(k2 8 20 0xfd3dc44c5449d629a2a70ed4aecab3ae64e4aec6aac9d933cca3545019291b7b88dcad9358d1356d4f96859c9dbf41125a09fa5ca5a51d5ca9a564d94e6f9471506ad3459af4e52576d4b493b16828ba9f21072c6c8de2d671cb532377f1cb1314e6193ea9d564e46e02b191fada2f45242b1925a9a5ac9ae2495e63cede4891b7288b44d1b54e2a16e859582e3535ca276162d552266b56caaaa672a56b5ab64ae4aa71676793854e02b36fcfc5396eb1a7e5065659ca418b53334bd539be29d1e14e69638b34c953658b34d8e32a6e53cd465b9151cb534fca9c9c93d9d0124b2b37e8209962a9c59b05f214f5732c5cb354f19adf2ae5bb453f3b)
(k2 8 23 0x53ae4b727c7329eb319f6b93adeb196363d148b2c6eb37c95d5c3de571f15364e9ea345c456561c32b42cb74b4a9953b8aaa95ad727a2c6c8d96f4f29d613cc4ad8ca7d5479c4d7f3fe4e8b82ff27b39fe9f958859ef4f58ede2c72753e5a167673dca38f9678a9536f91babd0453c6a93a42a7d1f13edf404f3a099b2511521616bd99a60e4e21783c9a2e7f9e62dc99b585b9fc9b898cd64cf3478b36f849e3a7e9cb1b4057f63c9f53848c9c9f255852ff4f0e593ae472c4d2517259c04c2ca6a62d659c6ceb59e573f04ea4c9b479fe218c52f48f55ccd13d4f236c7538c7358a78f8bd454b328cfe53dee14f1d26c8ea8c4ea3d6e2cc916f89519ab929d573947d1b45ca753f3b)))))
(br 155
(br 35
(k2 7 16 0xa30c5638cb4fa94873fccf1468f17ae33d4d110249a8d1e6190e7994f7b8f75289b2789b678cf3953a7f8f53a48b4544999c4593cc73349b4fae43cd9aa599e23ce63ce424fe2a75adc4f946678cf6f9264ad1d7b9c6729e630cdf7593f19ceb37c9eb3)
(br 15
(k2 8 15 0x10b3dce330c62a2d0d3449f216f518a51b2c5ea3c42d362991e3b85e6789f659c6b708130d4627827cfd6e1868f26e8623d2a7f99e26c7328c8b4f8c527c8b33d4ab917a6b0bd6fa96a32dcee3387f9dd861dd9619d3e3ac2fa8cc3438409863321c4f478b70bc48b14133cc9f2f5161e6c530cd6a70a73ad0e28cb794eeb3dc39b3d1e33ca719c771ce4e19b1b49c8523693b448dc5433a9d4b28d3e0d63bbe44313ecf19e8f09fb199a54e3a58e8667936a5bdc35badbeb3)
(br 25
(k2 8 18 0x16e5f23cb31dacf1ee933fc49b7c4798e9511e5baf4499362f89e33d721dd965988b5ba7e136cf7f8b331ccea50b9474c12f51e23abd6f88f3388f728df7b96e3459ea322a6f916cc98a912f59913c670e95eb7ccd1fa8b3acb38e8ff9598f4adee4fd1522c47bdcc718a7ba2adf55d2180833a94c5a8875af51d294cb33c9972a9c608b3304da719466894e334c7344c15b8df30cb730461ba45bb444a9c6e22cc6d30532304e1ab8b36a8c72325b936730be3ba8cd522c7099d729f)
(k2 8 22 0x2e536f705ca7d9a6a88f62acc27b3c59b2c2cdee4cb042fb0c29ccebd11b3399ea79fea52dc23ca77bac6678dc23d4e218ee2f8e14d89b318674993f618c37f84fbd8b38688f29deeeb0d64d99e4f9865b91e33c8f49b1c5b94e7e8a5629861eea1ae4c53054b4d8a74a853d2c855e88f295328b11e2151742d0e5f24d8f9f8c6ab88f0382990a61a3c6e33852d268f3b94f22e8f6388523ebe21e4e31f3f5b8870bf4f1787138470ae459a14b74f8a8a9c9f30ce37f8d12151729c9394c689859e394e33f44fba470bae2aa3))))
(br 165
(br 35
(k2 8 19 0x2945197c7752b1462a3cadadc4d18a519c451b44479a29f147490f7529e64ca564fc9412aa55d9a30110128d8a68932f516e52a745b9d29b14acb0ff52a7e2f91e7b89d5b8c74d8ff658738f876a959e16749a9e8fa367731c8723c3fb2c9b1ecd122d3e45ce52ec9f13e929dc76a1cf309f47aee92c744f9e7210e58fadc3b9769fa3f270cb4f9767f51ae45b9d623d328babe5d8b96892d3b88f3f8d16793e1013fd7d8323c8d9dd1724ecf3ddbeb3)
(br 25
(k2 8 16 0x29c7f2c6c71534db04cb0e68b14ebd22d531ed4e1dd363984d9dd821d4fe31d3229d1e930732a69b5c99a4796e2f996a19a29f0933b94e43093adceb22cc1a197a6598e6313e49b263194ebb053cfd8a609a25057aa48ff47d173049f9d8c529cd132e4226d6e2e2a9c9d1b455720bf2729e8a3fd3fa185ea44c123ab9172a1b94a1c043f8a65b98ebb0cf48936478b972a023053e23d5b5dd8e5aa3025ddd1e3d89eafa3e678a73187b5b8f74f83bb7c9f12c8612ca75d84f9ddd62545ca1aa706e8f1d61bc044890c48a4c3e9be9b0ee538e29f04e939d4feb3)
(k2 8 17 0x539727b90e479360a6b949c9b5b99f4314ed11a29f12b53c045cbd43d4c5928c57ea1a4963e72a2aa2a861c2ff394f52f50d516423acb93fce53b4d10be47bd65aa31464fb2c3b8478e29f5c8a62e4be8092a50d4e346aa2e5ea49d9627f25545415bd193fd1562bcc10ea7629966397b5308f2ee3e3fa2eb7847a667e23a22cfd0b5bd1f5b8a36893f53d3e264b721c7727cd1278d16784ea7d1f0fe8733c3b13c9da3c5d9ed4e2be7728d1704e4303c4b1eca713ccf27dbeb3)))
(br 175
(br 35
(k2 8 19 0xb34b566f7485be4397226d0a67861a958f01202c12f446ce695b029f916aa9d6b71d68da569fc5496a5659b94968e6a313a5998651c9c638c77b99e7c8f95b9aaf30df6094a30d962cd9e7a8c36698e719a229b534ed3f4852d4944f334eb0e993b0c93b1c96a2d72334eb5b8b338d0a9f0e321d4a4c9a2428f62951633d72294d628d2a2952612aa350c7f1cc89478df294995989da4e8f8aaa1ae4b354476b043fa6471add3ebb)
(k2 8 19 0xb71fc8f31c51b7c96a2b3f22b1f252a70a9acd1333cb756d1f31eaa5cc9c1aab3608c1659a2668e35b93b5398e3dd634fce36185c64f41277454557255521ad8cd46cdfa1896dc5258fa7e7e4c9864fad68d8a7519275991ba6927ab927b191ba491b7197b8ba3e55563465493e4aac9e76bb117504bb96a428c85ca9cfd4b4cb434ed93b941673fa6a76668cda18a1accb73149b37ce516e5c8b2679366f98ea59687d4954f010b1d04a6c7d5b93aae8a84dcb6923e4eb4b64229dfa2ccb1d04bb18ca4c4c5bb0d538d8c31aa9f1768f26c61b1e7e3accf24d574fc7f29e872b))
(k2 7 19 0x23ccd146853fccb33c4e91e6793251adc5b91e679463facc3356e6197275a7c344c34f9da40516799fe75c542ce7ea19868fa765eb7c4c9f58a769caa19d27a9aa6092627d2a256322dd0a2657a232a321ced1ecc324c63315720b949a7e16494df59892cfc7750ce94ac6fcec629ac80b8c6facd4abb))))))))
(br 55
(br 130
(br 84
(br 89
(k2 7 13 0x28ca70fed50b28f28ca76697247baca0b946899a670863f946338e649b146a8e6668ff0f0fe5bb2c4ad2133a02a747475256368790ec3236769c2959e62561e23e3a22495938b921d0a2e4e143d3a1c2ed29dcacf0697a99e23dc223d3623d9a1c265618cf30ce1404cd4e87130d216a880d4c80a1e7b05c7519af9504334cf1d19ad532d02df)
(br 98
(k2 8 22 0xd522daa389462493a3e8f630d3613693a98d54392965b7c519fc732042447126d0eb9101519d693a5648bfc5e90e339228f0eb479fef30f6282b9544914999a24ce6122a3404fa23daa23cc224e421ad02c7146758146934541f0ac7fa9cfc318093f4058e2a2551fc598e89128eea146f9226c73d4ce1fcc795867243014e84ea56bdae3277988cd4c8eced230cf1f1f2f34adeea706d6a94e5c89ed446197248d04a22448f8c8b99c86d08810a4448a3c6217293bcc73409551548110c8b4b4f72087e8db41244c2505f224f51244fd389255054f30cff2e6023d4c79087a9fe8f1d5a212631dfef33d43da448b11e5ca8c10d1235b0c28ca6618d6c5a6e7f91e7d29c4891e3d856878d603886459865f0936f9eea58fe45a6e7e9f)
(br 92
(k2 8 25 0x7f46d4ec1ade85b3a7b8762396e08721a9c751ec4751853a3a72a8c7b2f99eb38cf398a73f9f48b0be9326c878fa63b2c08abd204f51eccd518a3618a7798e6658f367c7c2f96e5390e29daa47541618a74d89167843af47d2549d80ba4505463f9966198e28cc73d99efb076bece93a85d6aa3e668fb68a7a0435194c7b1cc893ea7c19f01155264e99a5e8cf1ecfa15459488d138867a54c27585d4489d289412ddaa0aa7d184854085d255c28f)
(k2 8 23 0x319f465538e280a047514e7b0c6b714e8718e9f34431d1e731a28b254489c280a4c348fa4f8be39916cb048ba4cb3ec4a9d453a3d8e1f5a272a8c6587129cc2938fa29ea66783eb2d467db341f4710eb5ba3a7fafb011d7251eecd539227daf40875e99a63344eb538e62f93e46d963599e458b7479264aa2427f015392233916879ee7d99e9b0a324d96748d63fccb4a89f2f89bb7d3627e3e7d8cb1cdee3550e32c8b5b8936383ec04913ec46d4633bfc758ec19dd2d51ee4893c808f733a743e9f68090148b1d4ec3))))
(br 89
(br 81
(k2 7 20 0x75a14aa439369692a8daf4cb344673149f08dc750a3e93f439362151e628c54aae44050a439c275b946696e6790a75070a7ceb4a97ac10713f99a409c24d8eb2a90ab91d4231dc66a045cb84218dc1827f2c9cc669ec4b19a9b5b8bd6f82e4cd388d27f26d8a33471404fa2f4c142d1e1e68119ce53351d67a741c30b4e47b1a47a279277aa2a1f4e61a50a4d8a7439be99)
(br 63
(k2 8 21 0x1729f96e6899a8943cc5304113275c8899da36758b9608d13990a9f17acf1368710a930fa66926df1d6591553e1c8823d9262e51280a267a8fa18281514e32e5c23049f388df6594e37d7a4390f49d9e95060c9d410cee154466b54fd4f8f609ab924cd54746743ccd204eb6281164eeb5e81ccb9a5adeeb46c8da144f1d6f53841c5aa5c8e67d21f3908ba4b3f4edd6cd2f29288a3ead6a08e1038e6b1c9c5cb956e11b95b84814850f6787128281334bd103611d49f1d24db044aa3ae1405be9d)
(k2 8 21 0x14b54c1c3011649cb14fd4e90a27532274ea3153edf13a09f4e8ea36b7ccf29c86b7e1c8e8862e481264c5538da8592a4990c9b21cc110a49a3c80886df75cfc6f89d2be6a986668da439826fbac6f90a9304eb0c95264b9335d69f21c9c3e89b27512538e26897229d7a37c42add322759a4f09b0851d46d9398a275363ea4ca5e5c30dfb830c54edbd1f6f90e5b93e66c3c112255aa42a4c42a1c8160a362e54e4657a216eb215322544fb0442b0c24dd6b933c87938a766986df33c632375104d930bd1f186e113f7b314e313970a3c6fbad0b0eb47a6c14c8938902099fa70a9c389fa7099a85a3e499be6790d3a670fa4a89f43c4fb14cd2e45be3e85a968f23edf1c290b3d3a385325bc5bae48910c9960860a550e19a71c3d3626f0b27dd673)))
(br 83
(br 81
(k2 7 14 0x2a9863e96e68b0cc51f59a9118a3e90b013cc2e4fa671012458a4e4b919b0147438a15863d89167a74811a27c8ce638f679a644058a6892667996638ce79932951195cb945c9e619ee23cc8a2e642618712053f164671029d8e85c89b3da049d26451728f36888fc552146cf71ee8ccfc62a3e02bd)
(k2 8 22 0x24632c3232b932c630629a25b90c2184c21974629f462d2d2230d7a12c5618a9133861a452a0c621a436a90a9118a531121f26c2b19ccd5c830d7b629a249a44cb0ac89264bd36bdc5e98613d270cec307c8084c8dce5ee30c8618e969d12212233b14669c58630c9e194d5498934c8c33d89d5c85cb0ccd428c54d97310d3721461a749b1ed6e1ab5f27c7b2e5e6038a4cc521987273357aeb24e44cf6298572713c614554b628f35b8bd8d927318c5689132dd9a7b8c553cf72f45ec6e4618cb75c88daf4b9718c538ceb4d91b659fc232bd0d29d428668cac3274551ac85488cd24c8f318bd4089d4a84e9c4817e893a74da49cfe4c83cd024318c8f2649f132cb52c57cc72313a799ec48a4d8ac7))
(br 91
(br 78
(k2 8 19 0x91bdd4130d2d19ea37a93f75a1e9b0863d13c38a8c8b3ac48902cd102491641ea66b60c76694cf7c38c728c9b23ca213d874491d28ce110f27608c12028f13537398939ad130a64b07ca33fb14b1839bdc45a8c874dae63cd0b4793926d2789880c96461cd3e3dc8f61885cfd2331c48deec3246e51caeb43d2b0ff1329e9fd2c0e645a0bcca6b90c7708f761a264e5361ccc75c89fae51d51b8c404713b8b9479824c902288d685)
(k2 8 19 0x488cd31516a5a6d2746c2444db34e61ccea3151626e1a35848a6ce2f711224a9b7b9d2719963b9b442cf74d8738dade8786e8f0f74d8e6eb08b7b982bd0915c98a45b1c22572489fc3dd8e136629ca73044250bd22245121b8893f97a7d10d1c68b9a286a6e3987532a02c53a52220682628fa3a85e504ee768436885361a44494913aa7c4fa8a7b1029fa3e9b5c8873f89b2e4e9458c526c7560a8c2031f1a2771f45cb8d555191e609123599645a14314fa1f4c531d3e798e2448c535862a7d3627d1e27d962dacd3d527194a31467ad049118a9b305f23e46b89862a7dd209f6885362a92f53f46898af932d1340489bac68bb4e53a4c18587bb85c699))
(br 92
(br 103
(k2 5 11 0xf79093670a75771371d4650b22ccb136951268f)
(br 79
(k2 8 22 0x7d982298f676a54519c40e6c7409f44aa74891f676a6d4f24ec3296c0a2cc14a9ea3d8e2448ea45851a558630cfa728c56a9da147152447d255f61fce14e862d3525674615f56d4f49b3b702093c39f6619ee6394c29bcd5f0ee4e07f28d267494f629e6488f65322c9b3544dbde96115254fa1d5223da8ceb22cd52fcfc22ca39f922cd1d20bdc2309377b87bb14ce48a3e7a8e138936225163ad5b45449c6c49cec38c7e320e661b85894e91b3ed535cd2b53c9fd2d1f85a3c0aa30a55462059a6091644895488a49f4e2d1)
(k2 8 20 0x854e501618ea48a3c8698e4a98ac111e713ece311f479ec70a1c63af4499dc499fc053219146942c27144c3639f64397a398f7271c29391eff14f63a4e46454ceef78695bbc95b7487b9e6c724d8a10cf79f8928f362b1c775e4e9718c71dcc57087998ac7394e149df6122fb858c38f8a0a4c4338cc37f8473f93f29e8ea32c721701232ff202e11014767ec50c7a7b94869dc8e9fca624c729e675c646908ca82699bbdc17a027b93a7290e40b843dc666198c43c7c618d2fb18b8c98a465864763e30df67126ea98879fb1e2af5b61901c5a9e0be3a14dca7dac68fc2d1ea31ee62a1642cfe61a3acb1ee034a1c7f4e9223ace49551a9621d96669633988f879d69b)))
(k2 7 22 0x7f89d2554160a4e29c9cff1fc7fa1cbd1235b0936fbac2457b1d13e4715b4953a4aa3d8a244fa1d62f5fec542ce1808489d2315fe4ca7cbd21c7d7d8c5132c1454df3eccf4d8489ff1d7191d2f4cf688fb66860a54d12149b619ea254813fd96a3))))))
(br 140
(br 88
(k2 7 12 0x5ca7ca91f4951294352a911ab2545453522cd12abd0c78a9ee3993e45bb4669724d9228192740dc2334b926d252454627eff3a65a10aed385257b89fa3cc73552d4ed1724d16ad13e94a5e31d86499964d9be37d664ed9f0f)
(k2 8 23 0x56c350f659c65993653922e1454fd31cc30a72e50d15a8b30cb370ac2a8902146e14898ec515ad114653986cd1720c551cec8b43d2f7099e385862b5a263d944f4b92b58a72a2a7ed04538cb10b51b1c750951d53e8ab0ccf29c4f9b47ba6ccd5c8a359bb415a499469f2ccf71dc56b7c5cc94b69d4c333dc296a2a1d5fa13e3aab4b9629412eb0431ccd2c628b0c5cab447acc5ca056d2aa63d3dda629caa90df4787fa2cf332d092153e2b58e3e90e4254e4d87543d86668b930cc760b540af4128250572e5594751732f0c771d54c31ca871cab18fa40b0463bcc629ed462a61e2a59e28d6628cff48c9333cb36f85ca5ee54246731c6d49c4f22f033dd4e05147ae47124447b7c498ec6b1dc67a6d270715ca824da9c51a1c29c8f519fe6fb846facd5abd))
(br 150
(k2 8 18 0x5cac51e73b18ad62891ab53279952c7126cb1968709d63952c349c4599e439e6719a23e98a7f0b1a52df246f767af6a5a7e9b03a9a3235c99648d8a2c532265821cd5a314b932c8b1ad739d927c187f1cd2618b274fccb43cd13048b798b9718a6ae2753e5869f277275c499399278a8939fd1f6f9263b837ec69b1fd9e37ede1726f9fccf336960fedf0ec7352d524ed0e0ff639f84fc3c9926c87bd87358d4b3f4a947acc9f8912b4cd30c56af51e10f397b93f3f8ad18b399384fe165eaa27ba3cff49c7f3a838d0b3d67e038fd9d8ce8fb1847af49b1fccb3d5ca49cee798b92547105e813148b23cf73f427eb14a5730b0915cb0c48a6462a16ff63866936ad21c812649515aa93442c55ab915ac52f5be162c7274c1254289da9fa829dae43a9f2ad166c505fa6b0d3ea3)
(br 160
(br 30
(k2 8 26 0x4fb0d0f1accb1fc63bcc91b0c135ac631fc3354c61c8cb9638561124fb0d231fcce30dc618cc3478c3878c76590e13b3fc9d661fcc34dd8c61856599363707f59826238be3b98e4d90e47846358a631926df13c5989f354cb3fcb13f8c63b86e4790e2cd4e158a718d8e54def4b14e4f8a95691e27d82589be49cfd638ff0313e27d72589c2689225685f498df2cd962e586438df7f8fd3451e2e4b32453627cad639cc172f548a4a8a92a30dfa245822458a3d4c53e5153b53e4557a4546398a4394e5ec9de62c493304589829121460cf44fa7463c8c4293a1f10a3daf47ca1c438fa67568f513f90b849b4dc90c7c5cc5cf9454ff31c7bc8cfd1c24ecc5caa3)
(br 20
(k2 8 18 0x2e56343d36708e67b9a243d862f4c3386068f1472711e56bfc7b93c479dccb0ad314b9518f5598962ccce58e562b52b4d89b87b7c568b142ce33dc9321d467fa2c4e88ab94f5519f2769fa549aa4c91e38d86c70c11cab92c5462c566639fc3f8f330c1318d2352d8e3dcf32447f25727394ce394c7818671fcc740e721fe93b1c4b26d5a3e49d2b5153f448b1cb32e4ed1ca8a9fabd0cec351a9c535f2314f34e8a92c4c1494e59e879bd4e55687ab149126d321cab14967613b2798931132f5425fa315453f4c33d5613fce31eab91becb70931494c131dda4949b3156d3b53d24f3124aa926493bf5aa9f)
(br 40
(br 165
(k2 6 13 0x1ff3d166f52434527b272c5310e584af449e1272a2ea2b54ed24efd4e42e662a49ea29dda65c545c9aa7990e51982599365e98a215c325)
(k2 8 22 0xc75c9cc39b0c93ab48724c5c876b313631d873f18e8b32c2579348cc72e4e6df1eea71da2b5fa4f98a49e7a27f2754521929159c9ee455093fcf772a8c494ad7e952769239c8fd729f2494f53dd23909254a6623d4c5848fd3d62e37c9f8a82f54663a9cb921c273046b146b315a5993e7316662a4a5c9da7f93d8c639524e9aa5e982688e132d273d55b030df394fd455393dcd15193f2e58e939fec34fb1ce323c6321c2b0dc539fc9b2cc42a7e56a8c3f98e7294628d5b3918662c545ca2c4895a31b7ec61be93a7c8b28c8723d6f1eecb30ce613ec32b4c1394bd8187c849fa1eb293f55ba2ada4a67a29df23d62e24f634f55b4dd6f40d178a927256c32e463a4f1515a7ace47abcc2e5eee592da44e9525c89f6295a47e4e27cfe4389f4d8c313eb926c8723d670f))
(k2 8 18 0x2e4b951a2a989ea8790f61a3c7f1cac5186ff07343c9c43d870314643b2c24cc156972479664da562ccce2b5aa4261e2457adf062bfd5a4e9aa489023155261856be4fd265823f5a2384ad5c8929fae1455da384c158a7c1e6c53f899518a3338d5489275495a588f749c852a57a2e4a3598a3618c3246061fcf765a9c1ed722e5167ea127f895618629f4ad32c2fbf47ea543e94c8ba3ca9518b12e4fe2e515424f52443197cfd256c30fa4292c6190a93e4c799fc49ec6319ad0353b1c21cd1519962b4fd27456b14b9304bd26cd56f8bd23dee2c4a3618a3548255e656a1662a8ca9638b32e4d5204c721cfe2f45ec0cad2ccb92c6d552ccb1967f31418e4e7e866a9a46a5a0661b1c3b57a799ca619964858a31cc548a8d4e65))))
(br 50
(br 170
(k2 7 20 0x37df2b330460ca460a64ed3848b1bed531459b2c3351e51ab44ed96931294d9c2bd15a59a1c6597a6090eff21e569522cc2c5370f4e90f338b3478ad6090e5e90f6594b4991681b3c9fa1ec308f5899e409aa4597a618fec71314a5863e521628c5409aa599035e8a34ee96204fe49c91588ed3ccff31462be4fd6392f0ff274ed4b4fdc2a7)
(k2 8 21 0xa3274a92cc61b844eb0493be4439c2769723ab34b14347eb144a4e17ea963f64e49df274925908aca43635fcf786849b2c992c48f26c66acc58b1e72ad0a793a127fa2e3da5249e5ef317a90962709aa3dd9659925479824952763b94ac91ea99da939c24a5964ede69798663c3ca2d6cf59c9ca95a9e84a969f939a49099d9e6436a6435fe4e53d8790d8590d8b9278a86aa7a859da7ecbc515fa86a129d8fd9ca7aa7927acc8c97c3d172a68ba77159892707ca5e91a6d45afe05895ed6b19f0b21698a1e8f24e60cfc4bcf9263534da7f6d1eaa915998bf45497a609625c8f995d864a4fd09139b0a62fd24af924aed1670d2729fa1e98cf4182a330e7a59c9c3dd467fa1279a1e67d3c9ba7698a0693a13150ad8a9fa7a96d9c9319ea569292779d165369))
(br 170
(br 30
(k2 8 17 0x1cd276295a30da2488b3608c1589529f206cb1dc819664db3c2b59e873fc588f93349d598e16091e4ed362b61638466be552628c56a83d5629b316522cd7adf0e55e93e675866799a48996314b33f89b1fcad2f4f352c56a70e92a4f32b4c535a4613e6b719293fd2330c8f3d8a765879d8c8f30d0331863a5861a7ca642c7f39b1c4893f2447320417d22571396f9d4aa29cc52f4ce314fe29de6272553452930d1e314ff30cb32c53e2ccc3314bd4e8ad56d6332ce327ea71319f9eab19861f63870a7c911dcff3148f26d823fc7faf4b140c8f32cc131dcaa3)
(br 40
(br 135
(k2 5 8 0x31526cb31c8f11ec326cbd15a4db3c9d8f9a9a5e4c65293986b3)
(k2 8 21 0x92a8cff21c8f4ad1f0cd9f9ea6aa4661a124fd239c937949639da56c72b656a724967e86a2a4fe1648529495154fe6e4e63e2136395b7c146c54f94e338c62b58e27cd51dde658cb344853a8d2214ea3718b3438c549851a9d860b2b331c8917ce727070af4c733856b14bd2a916848ad4e8c532dca9c93928d862b4c3608f947c993553f039f9c2849ea6690e3f8ad6f99e688a30ac8b6585f23cffb78a34d86398aa353879b1e4e146a7618a721c9f26ccd38456b044fb0c4fcbcbd8196328d2149cf530c8759826acccd3141727c3b17d0330ccb3987c31e52272df5be4648e1a30ccd92a9e4e65e4dcfd496a2515318489bb7e564e4599865ec34aca733d3a4674c4ed13f15252c149458966539ab09938fd4967f692169fa4e42e6e8a95347d277f8ff959da799253fd3147cdf3e6761469f434ff22d2723e5f4b))
(k2 8 22 0x1c27ca52499223ab14ed152d521ce33fd3e0e29f6590e47936488a3538ff638a329e4e31dda32daaad18a2b532639da31daacd1eb3118ad115acf053a460647a564f8a9518e687b0c518cb314f34fa12949366a9864cb04548d260a964a48a519322664e21adf424fd1bf27146a77083fb84df38e7e19d63182731bf3f1bf4b6a90f335dab30df87952538c3639034d9161caff384ad31cdf21ccd25e9130d46bd14b49491454e55199e2a50b30cff1fb096389f4252b2cc7ac84d12427aa7e7eab5be14ec718e9f3449338cc3938ed4bd2949d09384e330e1eb1)))
(br 40
(br 180
(k2 8 16 0x4f43f662ada9ea49393d67a4269b2314ef91fb175b442d71a6a62ad27d2b346462b5da4ac9f2b5534c5fe4ae5e3b4f99c92b72a2f0d0d53161a7ec3c5690d1c2ad5b486c3d453f58a7686ac35722b4a7c353d5d662515a23dcb94acdf2cd3f49c53b1c9ca2c70a4e91a6258ab4f37aca422d299d9279ea724a6eaa9a56858b1ca66e4a52b8b91772c546aa1621ad54a5313f6a24a58224f51334c130d0b3f4b3768ca9db515f55245d2f42d4d42529c08bccc5154257a2a2a4cac7ec3cbd172e53b5391294daa293ab5623d527425f325)
(br 135
(k2 5 14 0x3564a6a9ed6d394e13b47cd4d833a497af493cecc5277151fa7695a8a98b29)
(br 165
(k2 6 13 0x85c9485c9c9bbfc92ce44f64b3b13f15216a9a767fc7c38673174954690a4eb58c61ba06479162e58ee512172a4e479ef2f14d9f9aa28eb2399169b92f9da2ef3)
(k2 8 17 0xf948d714f652ad5654924e1eb511eb4528afd56cc456a8b210a2ab66293a43252424858e76a4af31e6628b1a7daa27cea436e23ce8b0929b1507f539726596624ea7639164847f30885519524862ae51fa8a9d286870a164a72866c550d15573392424e9aa62a2a1a25c9d4cd224854f45cc349f9c9034e4b31cc879393f24f314bc86cf5451eaa2c8498a8aada6e9e9374f61a2764f63262a2a4270a532524a76aea86ce55a31c63c9d154bcd51cc63a2d6f7985194e819c73f32c3718c53a1c4fbf47324eb322c70a3e8f7287c929516a90aa29fa4f58a4967e978f58f8f59087b9214293af549cfd2a2c531b3d354b1a7ac6a5325568ff8a8e1354ea24b032b50d24afd6143ac548ab367231c91923639feaca529dc9c51cbde618aa32e47321cb31727f1eecb16290b1dca3d))))
(k2 8 20 0x13b28a425ab232132f24f59212bd24f4d1c272ce418f3191bb498c3c7ec5c5994ef92a34d3b42cd3af92b5093064e818d12b52b9194d4adfa9789f3e61e4bdee4bdca3b4f99ca2f0d2129ea62a9a1687a729ba568b9cb150b976a4e7aa1212f38c2473524a96a85c936ed5f565208c22e5821dac1536b2424c15e8979e691bb497b55172730b98838a74c13d5f32510b6395224e063b8c3439963f873274c15ec2b4fc6740c7f2a5360c781ac6911396399cb1a7e852729d1227f24ef32c72b538434f5b190d56c9d033053f12a70bdcbd0f79cbb49cc94569c27abf5153cd4729))))))))
(br 99
(br 81
(k2 7 16 0x22b3148cb1c9d2d14e3191eb1594c30ed52d06be0be753d848a04a51d60a3fd3130d33391fe5397258b9472abe9ba9e6fddc3196247863398633a98223d77528ce3dab48f94e72a16458ce61c5c538f671bcc5289b5c98a26d8622d5a37cf67287b588b17988b8b8ad3fc953957a57)
(br 83
(k2 7 13 0x27247b0d4b1228bc0c4dc8ccb1c68b136e51ca719167b0f619936459c6ad0ed61cac2f9fe2b99667896f30a990b95214566250d2292a3e1e6e59387f3ccdf9192358cff45ef60adc66189d23d1f33e0663)
(k2 8 21 0x966356a3c8914ab914ac5066a127b18d3b47a3ee308b799227497c17d4acb0be4f0c548d4a5699c15aa512c912a4f53a51e7f88e2b89e6b1624595a3d97a798ad11996319dc1345e85a922f9be9ba94f51ece9478a5659726290a449cc479527a9626598a5c9fc9891e84a1654a4e7fa64242a52f46743d77264cf244ff549ca0c2a50e338a4a31871a1871818734a8cf68e47310e539bfd5a0f73aaa49140876a950b3e451414d533c812649d3a509314ff60895a0414ceaed18c3a9ec769a46d19c76c3c76b9476d049d2b4719ca91a0631af41ecce56a1ea55ca6c4e4ce2951e1da9b8788f9589b3b8e6c3)))
(br 83
(br 81
(k2 6 11 0x7f9f24259698b94314c6912c431b34bd7f996314b14899a4450e24d723fcf6ad0c548aaa3d97a2e5313fcf9728e5588876697c4c8cd489274ea122c9eec324e62a5e9491ef3)
(k2 8 18 0x58c7f0fe62b949d1ca4f0359fc632cec615a0a18cf772a4449ab42b53f48ae224c9d728fe2c6c65cb9485274ad2a69158c56b3ccd0f6cb12297b0ccf032063f84dc0c9309896b1a4e49d674b2f4e1339966199ab18e53f862c0d221fcad30d3a40e122f52f314f925ecd4ec7f9f91f1fef62f47fa5d54a58b33fa4661cac162569ad2b198aac0d5f13b40cf94887f2f4b933657632c74b31831a44cd04ccb2149b13c960ccce40cf61fc3b99a3fa4442922670ec25a4e7b5994b19d26df3945f3fcdf5ea463394a3fce54993f6a8b92c8d540d226785ca1d9a24272af491aa85cb7d4b4fd039c84b2062798c132065f27e9362a2c59962f3))
(br 97
(k2 5 13 0x8f4b61eb1a06734fc8791e9799c0e9246733f478ce97a8c43d1e5f1ee519dd273fd2b)
(br 103
(k2 7 22 0x2b44ad4b4bdeeaa89db7e5a1ee7333acd431ee4dc8c599364890a84d15211372d3b89b2b8b1358df2f8b33d856a56df4252d4787b338445beb3a5d8c39a1c7bb2c2fef756a569322cf3172a989b09ba9a963f66e7712f7ecec26cfe7b1fa8708748c649499c3faa65caa56619c7f798a91fd314988aae5166589370c3c43d7303)
(br 127
(k2 6 14 0x455822b6962b59a549be8f22456b1496b2c3b997270ae9b24f3732ca5519ca6a9a25e8fe479164da7e871392b54b1fcf339546b9)
(br 69
(k2 5 12 0x8756d4c673f95a2f8ee669526097a2725726d1e42487729e6a3)
(br 129
(k2 5 9 0x1393b91e5297a8faa85f338b93f8dfbf88f72a8d0f)
(k2 8 19 0x1fca59ff2609a6c3fb94a5ddc9cc9c72a9687296ad11e273718fa564ac66a3e5e21dca245327310e4d8e63d873978ee672e243a977b1223aa7e2b9ca47b1eb7a9f637b91f0919ba3e3e9374291f9280e7706c8fa3c2c51e5e8ce449024a95c4891e2f0674adee7b1392752b3a9521cc9152895d7d3649cce0e67569cf615d2b2a49b354b27f6facc21d270dfa59fc72cbd964793693296c1183633448747a4e7b963658ce23d52629722c41d47759b34870f73fae45299c66aa437c875c91e58b443b49d4792ac10ea3fb167205719662a16877b8f9669525898339bf83982ab7cee7b8914398aa513c47a6c3e51ecd1eeb9126675683fae4c1729192a5e6a30c137cd534488911223537b97a6f8a9c7df279b3423dfa3990e8c98b090676f90eb949c57d1e3188e438cf3b59849dbecb23d270f)))))))))))))))))))

end OMA.W315FirstRed


theorem oma_aux_b30db1cc0b : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [131] [] (by decide) OMA.W315FirstRed.r_bits109 OMA.W315FirstRed.b_bits109
      OMA.W315FirstRed.closed109 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by simp at hq) h3 h15

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2]
  intros
  have aux2 := oma_aux_b30db1cc0b
  dsimp only [OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1] at aux2
  apply aux2
  all_goals assumption
