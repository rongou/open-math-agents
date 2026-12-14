import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term progression,
under the prescribed cells, has two red cells `217 - 2d`, `217 - d`.  We add a red cell
`217` and refute the colouring of `{0, ..., 217}` by a branching certificate.
The lane-parallel propagation checker (`step`, `advance`, `collect`, `reject0`) and the
bridge lemma `closed_to` are copied from the merged sibling proofs (sources below, originally
by Michael Siebert and contributors); the search tree and packets below are new.
-/

namespace OMAW_W315_H2R1H1R1H1R1H4R1H2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def Bit (m i : Nat) : Prop := m.testBit i = true
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def reject0 (N g r0 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let clashes := Nat.land (Nat.land s0.1 s0.2) M0
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active0) active0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma reject0_sound {N : Nat} (hN : N ≤ 218) {g r0 height code : Nat}
    {s : Nat × Nat} (hchk : reject0 N g r0 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject0 at hchk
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
  let clashes := Nat.land (Nat.land s0.1 s0.2) M0
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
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


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma packet (g rounds height code : Nat) {s : Nat × Nat}
    (ok : reject0 218 g rounds height code s = true := by decide +kernel) : ClosedState 218 s :=
  reject0_sound (by decide) ok

lemma via {s : Nat × Nat} (r b : Nat) (h : ClosedState 218 (r, b))
    (e : s = (r, b) := by decide +kernel) : ClosedState 218 s := by
  rw [e]
  exact h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck0 : ClosedState 218 (0x200000000000000000000000000b020000000000000000000000000, 0x824d20000000000000000000000000000) :=
(br 126
(br 104
(packet 9 8 25 0x91204a907d4f9d4cb1343e3aaf94e3da62b7ab69e90aa6aa6929ee509e2a0a74329132052e2242e8e31755a7a479ee5081da724f91955c447b84b9e27d18cab95be5431ff054aabc3aa568792214421d2e48c938e9d53a20d0abf0be1949d26e3a29c15917238991ead9f28d04bc4e4633c25c049961b133fe6a03735a0c97454652bc7d1264d832906cf24d2e25d5685855cc5232bde275063565220ca4dc65133fd6355d9e8d8e8752ac57a3b2502192c355f2146523419ca70a69f2ae56ff7cab43386744e6e21e89a6d1a1bc879cc7cabd1322c7b1645f234932b43aa329b28ca7509521cc0e93aaf26d0307d26cdb1317d2724ca75f840abc19d5e4d90f95a74ad235561f45303319e1f1303134839a35165794242c650b54dfeb1156195190e61a62eab4a8ab205423b94e8688f21eab1513aa6a7c81aab6f93c9ee9110f27e0aa14f566454194ab4993e7f9d43c90b918753fc3399b87aae56f9568393fc8f26c0266a0d662a6a46a10ce15c514bf1740d1e4f9fe298e693926a989a56a46ab5882bc3c7b48c156471944d1acd)
(br 128
(packet 9 9 26 0x30c92c745681d66215d539da56a2a5cbf4cd555ce3b1312e476822048317408a869d52e63a2656cad3333e5a2740953595abcad78af666c2c0faa6a8a4a8c8434742d80f87257a5662c4424e76a2c75594257b40d434f4a14bda440b3e26164a922699a7467b2451aae0092bd353aa74c92b52e89bc56f56ccd0daa54e4c585d3c1ed5e4d898cb4ab8ea4a316325083991b0d0ea0c41faac13a153bb3aae324969cd3b15b4f55ea71d95bdc3482b1a5114e810a251a81a2a5682eacca12b59a11b5b022abd3a56942974542f88d4752f4b5f8489434b9574531c7344cbf5dd734cc63a8b11039a191e8d1c4a18c88325d335a5157088f2cca12353d5bc10a8647ccc2367497565032b54a3e88713b0942d25315152a42291d54854a3cad285560d4b22a9123ba951110a5482a806cd53a86d6ccf2955ae10aa04c6f2aeb6035d066aa6ccd2e0348d0851a47ada8eabeab88a92952b99163c95a44d054a4ecab8a82da9626c586b6788d86abc1591a2758a0740e91a75316b6b488321220c10d3b4ba28dc1cc8f9adbdab1445b2848b52a2ac364c5c226ce11a52a3e2e05399cb42a6671761d632b49f166335098baaede244c315661a26c986846cd5e22855510aad0cf2866b0d0e256aadc2117b78a953d274b2fea7cad5b42d8f0f)
(br 134
(br 100
(packet 8 8 23 0xf3131f2a130c788f14e448c545d5ecbf204a14ce264dcf71651148e6eaba72acac28c8be750b225d6f2fa2b170ae87a2896be5157f91548d0b9393e14c6513f273fca726d1544d37679274aca150c16623173fdc2af20c5380929c00e409e259284e14e52950d3357956754b82f0c618c85a66159d5253b942b1abc218435794215aa6b1a16319064591a92ab2bf0c657a9ca340c3486542d5e61b86460cd2349d37212813c443b849f4e487a22ab67a749384b0fb554d4ea32897216ff49d13508430fa4e9d48743c0055956d15b8c2cf97888d22e94da4a714620d354b8be878d68b95636c8c54e6a15c0855e4ed5ca7acb3c693fdc2ad1fe246229c92e84ab23fe52bd9464984ba855ac5)
(packet 9 10 22 0x22d2d087122ad29e267f9560215649138a76f35112785bc5034543c95624d8a26c2bcab38da43286548d9485494ff4e89b544085ef531370b45cbf43caf56b121ec9192e48a728715eab15f2b45c0de4e14d6657b0d37508850823ca747b9fe93a84874252d4644b85953b150329075156f75983b26655ce49f4acff44d0b5653d4a83ac4c565992e48e2e859ee1b55651a5267abc4b84959b0c8b27d0331c208a2bf15eff4e89105e61922970aea762c44216128588d4e44dcddee5388d43d377f929252f742c9883bc3d434ae521be1624aeeaead26794e8aac243aa6ff5687fa56f710212b313ca130f09663c8c8742d9af90a62148d8788701b2725aff579868b815a175511a85a2f2b11a1fe463d92e98c3d7e10a55255061d517598ff0ea46a842bdfe8bcb45787b2352241957230eaf112f0b22c1f85795c3d3a3fc2c8ff4fa844184b0769120d4255c8c08d2ba5c3d9a1cc690a12fd0f9aa166d1564b50f40d1342eae329e24893e9722eb321e42c0ba2681d5d17439452b29d035cc8358ca30aa916bc310bec4995a15f4ab43d1a59c8c1950b236468783a957469572303999c3cd21448d308a2a5c8d96966cf0774288306e570434ba6d779aa461c529858a16247721dfe5994e92be55ae1))
(br 140
(packet 9 9 22 0xfd34b348c5fa2c194c359bdd6f44d3d0ba30c5587812e2ec31ecf73a8431fe9f82a840d70a3692312f093dc8111436a855611723548eec90f21162a9187b0dec31b542b11463ddee5fcac62a19231727c6f578a641a1e9690a35ae21d412c740d431a3c1ad552714c8b1bc915798e61995521d5621942bdff450961030504a7b2683148d340850553a4e4398e0daab204c78ba0723156f71c52d508f28d06924c1755741236224460a92a5a2098600c9d6724f9ff05509030ba508da424c32be9b170aa1ad5e4d83b5f91b11454c719e11a31a0bfc918b395bc562950ab1a435a4e57886467f9124a8453a815d5da28aab8abc9b2ba67bfd0f4559259a621143c9ee1153689a449485f01b3b4a62a01794a459eff4956224428923371221d566aa9cc5159e91936ab0e43895c9f0572369e87bc4c701f55522ff4c63aad246152650228caaaacd2298c74ea2440d4a214c8f4a9234146848a2eb314f1eef29889f5983a4da56220bc7b096652154284a4a14433a3c9f0a214441d6ccb411fe3fe72187034fa860a1b41b50a48aaa7faa28aaac598aa42a842c9c5112a562cd1520c433aa5229887b2cc28a850f25d021cc61152811a45d40ca348c4a662b8aa2184f703e45dee91224734b53340a5e3a0847328c24502094d22592a949469e9268ea467baa41081f5153643d51488e67b85145c5d61a7a43a5e228a881142a71264da524ddfe89aea9ea7699ab6aa98ea91cc871e60a194456267b9fe910aea08c2ad09a8991d56d23195227faa40862e9386749e527fb0d92c5)
(br 146
(br 112
(packet 8 7 20 0xf4a514ab387702695a56af514cd154ed3d33c8708f5fb243390a45ab435821166935088906e94a8220c862ccaea195a3a1a59e8a9390a154d0494c752d49d131e55930d15205931715e56840d3e4619c1a91eaf30e0a0c45910a8f4a48148d928a88345433906952b5235fc2c2c9313e9421ce52a884395a664da14a94b505504a127e6e28467a14a94ad1530c8b48de28490203658d2639ac441a5aa913c5b424634d51363c3c2591d6388510a7922de29d99e998cea70674acc22253193a12a882367866c5aac3f83fd9cad438a9083a9a86aef9)
(packet 9 7 21 0x1ec741eaac3398e2b43e95a3bca4cf1bc3d0928cf74ec30e1e0ce9b83f57cf255c3d4a2fc94b1c674de3a938ab43c34a3b579a84f7c9469d9ee1bcc302b9a4149670541aa4598351954a7ca24085360842ccd410966ab529f257ab6825122a19cc725285d9e1e5f8a57c946939ee62a761a4a50634141183d5995a24cf79daad4a95262f94a682610226184130cb356e82282b33c8350d3173e4056d3a962e84a1e895588915eb31647d0b23dc839ca1e2bc83448faa533453d66a90de27c045eea544d6653b160a810224281fcb32931cfa0d6850524266a8ba4695558290a29d052a08554de1e950daad5fac421c2798e8bc8cb33dd3715687843c2d0345e46819488f4dc1caad5b4ecf745cc31ec2886556956042adab58e21dee448c25990b578f653d045583342d8e7ba6e5062e309669d94f2952aaa0a791c4d0b3dcab4dc0555a4a4ab172621bc7324d8e93a16598f63fa2f0f2129b5880ad5ea52068ba0c1782f85a7cbf04b2958e94c3c1985185bdca78285297e5698f0b20a84bdd3b4ddf2a10a38ba4e15d3554c43c0c408854a4be28a7655c5c3ec3c82c2c28cde461662a1442b80ce8a1f8b64154abab094f29424fab16650520c650628581cc5d1e43a26818c24d926538fa4f956a14554a1568113b1656154509204fab119535678730fb1d085414ef0b7cb242accf8e8672858618e5390f230d2a982ac9c7759c14bf26d334c626f1))
(packet 9 10 23 0x91414195c209c04b852f692ca1ec1da6f355c54554d6f4e8531170f1d48763967235ed033fd3306354815ce49d2455e5992699916a8a2a52971504159161ad1791a669380899a5b4ce5612eb32c5278790e6711e21e22bc5624381d52aa6ab9fe8b99e914a85757c09ca54b8ae4b22e0110ad3b3591a45421bca70220fa70a76460565895e6d52a6644a8a37a85933d1123c48e90d665f8e10a970a5586438530ea24d7f0f4ad4267a2a09d3a89b4ae6aa2a842a8fa0543ab1c7b4aafc6b50d1133d154756206ae1166952242b88f43d869705363916488f64ba16a121d4b3104ba4e620251d12214515578515858e7fd040554143d45591f51a0eeb0d043c88750bfc10821a6c8b5088b1169ba5d0f98b1d4a10c932843481522d7e50a743189cc8d150233ed553145b1d6222cdb371bc874d49740d2b17d0f5651d225150da4adfe4e90e37a3ab69524492f410a28e82c944cf9ad445b6480d28724d2e084474facf48d929592244962539669d08667a620ad0f4994eff5745b2fdc21d43242c8fe86598b1042a7d0cb39ec8c2b99207d268594f1d284ff4cd3106d2cd3108b754a85f056b325c7fa1cc92c6aa42b85e2ad04bb86d221c29a832b575712c266a130521229ea285b8646bda067fa668127609d5a08ca121c3fc1fa5662bc9e4691ec81a083f02da2a04aa91e63a1e56a6e489d5178e8b3056968fe99d04498a1529029390e538d33916653c0fe9f534dd2f1d14b0982881414b8a2e9bd456f5ed0342d0957d3d4cd3121c918884ba85515041053a5092293a22438b69e9fe1565649a9c0b29db8b0aad12210c07a6c7d296d21f440a5e46105413790a7faa592c5))))))
(br 120
(br 86
(packet 9 10 26 0x548754d9727ba03252320f3270b2b6a4f298781f23501071369a289d0c1d54358c6490a53277fa4619c94c649488706a3265a33d9e8216e8ac796a8c9febbc4d1b85c54078752d65e18d5e087150520b4558aa464e5992e16c3a9375f05b432fd2d52d2b1943314c9d28c5756d1f1b40f4b296a8a8be8d0872743d252549d89c8c05ba2c8d15b889d07789a4eaf26d330b2acf764c348a92e1171525da20a614d197fcc51519c6b2fc4f494892a527499192322fa2a9b0da3393eb92fc97558210a2b3a1b133dc145fe268434cd0f0844d1acd150d2f4d0faa74dcd10a23ac4c13c3c5d6554b47c831bca34ad198684d021899727585a5a4fc8c19e0228713908b3154687d42ca1a168fc556217c49913c391397c3cf707eab9ee3dc54bfc9ba6c0437d552324f0d00d3fd36ab22b0b64836c65671d04c84f92bde1a2561e57848c342463f0f3de3a15dfef924697a328f9234c61619df25994e8d8211132723a91a148b3e64a44cb34c5255452747c458be27a98c4d2f2f04b49c878d895496272328d45119535330b7134ba630b03e21e3685a568f91a51a464292253a9a9ea4af9869fee1)
(br 90
(br 100
(packet 8 7 20 0x1aa4e8ea243ea2b3120a8a9154a929456631323a8983eb0c3d8fa44a6cab8791d7cab641946a2aaa9ac941c43aa1605d0e9d898f903f3112e13ca22ca753622ae22ba2a67946a29ee7738a649b5346b15c9d4e54b1bcab28c873dd3723a0351506a7d166267ba5c2c8319f68af90b2c092e0741a9f4a7938630cb0ba295692b3d5e154af0713fc9c1ed5e775d45f2160d49b4ea5c32a1d1520c27ac21049d056633e8e25193232bdd870d)
(packet 9 8 25 0x3dcd5153fc49d25828c349c82c4c1cc6d1f33d450664babcab00f2357261a0e1a589ff3904b8cf0b8a8f905f30d5e75055b383a732e6ae2fe4e8ca42c19a22990a8fc2c4bc4cb386952a0a9e9da7a7fcac345238987702b9fd3361c9c3ba53134851b0bf312c523928990ae49a6611c2bcae4ec58c2c1ade8db0c3dae46547c1ea471348519868952359e859fe16719495318ac3c264298533aabcb986bdc24e262344167b134485f12640acc1fcd2045622e8ca5788241a3e91a8640d7489d4d2b0c6b6a36f916ccf10651833a0af74d8348a791c1626899285d06e94cc47bacc8d0ce0d2aed0d557fb3d3b05a3aaba9591a9d94f4d2c5238c85fa7b050f93484b8c2591c51a5581254d469bd777b810d463e1665e5faaa9b044d1a4bc8ce225c06ef7c0a268d2acb214a7a598caaf0a608463b89f22bc4d98cfa3286310a0aca33195c6f25d020fd6d60ce29aa62c30e618d0bc092ecf8687b9124e8109ee7fa174d45536752461d486d35368d0ce4551a519127faac3a8331fe7baad1aaab3c2193abf5c8355d4a92743393355933a688d7c97ea2a42518e253a2a9b06755ae4146710e285a749740abc248f61244a5f23dd353195a268abfc19d1a1a519066a77f89d57892948de10d268aa66859464bb3da31d))
(packet 9 9 22 0x9890a08f2325c0e80ecac7704611d9ed15c94e55c9c1c4690375997e91938b3166652fd86458a2999a82792261966928750870b9597f2716691c4e220ca1d432a4a53b3d5f2708a1ed5f1360d5d03a3d97ec34e50f6486d4dc428115456610c158630ad73233adc43f8516497e186814280f48a2151ab92fc973aa729ed34289c4878ea1b53657aac1ee8d9dc731ed5e0ba39d8c228e222b466a0d6cacaada1889a1e8d2aea9a8d5c92653b3e3a0e232823cd636af0779a8958718dcd6629195e45ace8f8755cc1ca571b086399070f57523679469eae49312232acca77083700704b39a2ae432a64959661d52248cb3898911ec31acc208f61ee8acf07a9b31ca34f4bf5cc445f91af91118985327c9b55b241c66a20d660cc48acc39c2d1343c3a90f98afca35084464f2b04720e8a91a2a98c2d1304a5591a4fc3ca35c88b1220de1eab648bf11aa190f1b43df2e14ac34898991124ba26c38090113e29c29b3e028fa26af31d42688a2811c353eaf00cc557e5995f1356c8307d8782d0a657d5c650470f2645d1ec4bafca75088b2a41b61eab648c2518eee13fd2a0dc8344c5783343d9e918873244ba7287a3a89286273d10e43d6601f649571d0ce0a71b649f49506e9f0852d2855e03d7e45ab61ac3599cf703e1ec6933a24a121cbf26d3356d3561c944383fc3d663dc0e8f7298cacf2cc25d93131274e4e240c755ead87b04749d7387a3a4facd86458275a57e29c6491fc1c6d0b43dc30d3fca88ab9ef1d09b1b43e9a14c61bdd0f4ed6632ab6236897fc053b05)))
(br 124
(br 134
(packet 9 9 23 0x13c37abeb50e60c666b9cad2d03e13c9284997cdd2d56bdc5ac2c3a885a7c910c18d82f2fe16a14a839881558371f481234eb2b11a0e6633eb24b35aa02af03a8d95613c1b89118d0a8d0ea194f74d90f3dd2280cd420d0c2928d5a04431a375125c9484f4d666b99051bc0fa6a49195ee9b5ac742995e2fe1664857bdd82349362157718225a6f0f42d5b28d5358545222aca6209d738ebdd155ab0c6184729d921cd8243906a8a1e13c2bcdc1cc919bcac11c959ca2a96aac36863578558aa3ac911a15c1067749d2e6b0f21d5a26d2f0de14e572d1324dc3c8521f5719e49a8611d11126164ab95d45154686f04356d0fa59dd3650a3b3706354672a725e95aaf0b23a18c8eadaa8cde96a1819d0caf29cab958ad4ae16f721d6aff0c625d5e3dd2343c1857e599fd4218c198874d4e24daacc330592a8c2495a4621c11d0697a53634c55a12b114adee12e910ea4f841a643ccc4919aab61e26c1092e7bacc0bec64ac9b57a540dc9b27d5e994044894e47cff03e07e1e4b5ee1dae6a181f7f8328a8eb353880f25c25a3a8fa56f74d93ead28d61558d109b4e55f638280f61e3aa4c9ca1ca74dc973dd1d2143c895a883aa575185a04005354dc873dd06990f2099439e4a2ad454978fe858f74b87710ef743d362da461648351b456acd096b9825578af0471b43d4209448afcb310a27c852b91b4392e519fe9ea852a23e9592b7faac971330f6684bd2e51aa21dc29957297fcb43993e498ee46857234c643c6c1cd33a8873ab89546c47b19363b91a8504126c93429cc5b2fc99022915fd314be6e1954b4bb168fa470f5694ee1)
(br 102
(packet 8 8 25 0x4dc4566e5ac6c33847cd66e8d9ff0f48d0b216f711a0237b95eab2352a0d42bcb463a0c338878dad484a1e1152d5aaad29988bba6c2391b43ad4a99554f49b3394f314754b53c5f50cc70f2388eaa1a1d9f4560601e2b98f350af3d87ab62d5ee18d46ab4bd5a408670ca19e1e8d023a6e6e408fe949464395ab5424039119b833a451d8186787a96518294550ead95eab15af768823c3e0b1f0a28884d445ee0851145481c7c9f25d312348504209a53126652951f26d520ea71568a2a68b26891a51cb55625c0b2ab2b47747c8f20e5ac730cb355c852361e46c19616c331ca7474f74ec8d2cc218f746d661c441d3d8e2395608ec4c3d574751f3291651a8661aa60b01)
(packet 9 7 21 0xab350739b809cfe8f8495e70cf4d113e0b422abc54a85860c1a1a774d4f4f74b6126785d1f43ec6dc3251060c31d43e7a688af11f57bdc0e4508a17b9cd5e5fc6c59215613455b4554343e028d067878ab42e4a26d0f6898eb092e46855c3d1b808ab25a87c05257092d04d4db250f7f807aa2326628903a3ec942149712f55558630ae8db065b010678789b92a567f92e8095ed18e83ea1ca704e18d1d7ba1f3d00f87b44c70271831d4253654a82b1863aa63646d1d7bab60db430ce3bb0e161f42394241c2dc3251020395e6ef518e80f23403e3aab5863e47c6560952f7152c762c9f0cb43324d1214c32cca78d8ab0cf3b30e1e5151b54cc785c060aa510e1850b0f74dd131d98829d93050da58d360052a4fac961c0c084c340a521242bcc436ce50e33a370b3dc60881a6dee8d91b0cf1144c764a0678fa340b63a8f9150631f87a6c2aa1caf10f0b214f7689feb51ee18c9a8730af3587c554a2ac438ab3185584b096f78fc0c63c2c9333ca94ec8b57d3725988c910a2a48da7c6d150c94d85f0ce5384e4d86737aac31b1ec71ce3e26cbf80a4267c0d3716609d8eabc3e3a0e20d4a564843cb426e5ac943e2b017f8510cf0f17f0110a2851b85c95c2ad)))
(br 112
(packet 9 9 21 0x4bd570b9a95728d02d53b251108253aaa9ec152b2b42185527d562ad424eca12bc39b052a4548709a9f01a43a144fa8c3f4a48104d0a68d1e62a98a9c2232d46b058a28c18cc4c1568af042c4921a2a0a4141082162cf56f31c8f1ed2f4ad0b43e9a891274ec16886af5581a8e27958a5e46a424498a8289294c559b1908755a1e8ba5e53912aa8fa46906a9909534548ab5795aa51c5111b457c555d2159a10c9f0922961e8ccb41ce5a06a96a7662ad29c978878c85b53c558a086a533c8da34855547d1ec8956cc554d1329e0b0124e959055797287849a542890e0bb0f4ac879ed2ab906d2753e1a440d3a8c9ed4ec504f15d1604e871dc4aa2c49c4cdaad988692548519aac8da1a1663a5e2fa5a45c6455c3d0144c0b78762b244ad4c7d45e2a254298530f66523592af21e4795657824cb495c3d3ab9484931f501085aa6751f65a08e870ea4db24ab4e88710e80a532d4855e2750a15c2ba761ead16d9e08cc527c4be421365f43d3751412db6328d4141e811252714e90f0a69f2355a1f95e2d9323ca2a47aac1ac2d0954c066b7a55454855a2b5562da2e898fa276523d8fe85a5a8ab25830d)
(br 130
(br 104
(packet 3 9 4 0x136a5075539da3483)
(packet 9 10 24 0xab0f63495eb32248f2165085525b411ee4e9da943788941b34a733c1a433936c105aa6abc771c4a7164c5468da236194ea419fea698a3daa41ba847742d451359b1907b33566519fe0648d3022bd664b91e408a29d00d25ce24cb35570c6ff5344ab150322c593ac34368ab4de9ab593d113376291b0c60b3174de8202717a88f684a247d928152cd5102d61a34075022148138ad42ce6ec542449134731fe3fd455049bcceba81afa85a52c18ca420f41aa6625c9224d7340a42b50ee628b29d11a1269b274975a84b5995ec186a5b1d0caa783d94ac3426c218403ac388d345589538b04459e9370d220dff4b14f4322c5aaa4a14d52946d3342c4b8495a982c306b082c138abe320d25588f608f6ff10e4b8fa05d4d25d3aaf24c4b87118a93c45214656a51b0e1ac908202739d4e360fd4b8f8eab1aae45afa44a7a92a2e03a9b2940e8ea075214d51f528532954237a322493245d6311e44ddd652845360a346b05e0be3609d4e10c1aacea511752a8b4da0acb3b578c104dc348f999524eabc2c810ced3355c5d1f53c5f2348b1ed57548054da4247c03d1b1b62a95651ae3a3f8732662653d072304caa55363625ca1868d6b9a3459a1ac555c9b02fa5a8a8e91106f4543487998672be478d8fe4d843847a1d2e3e51a75863055b4444e83981f6195223a94a7a983996cab4664224cdebdc6c4481308ac11531b4855b4698a021a1cf5614ec9ec6d2152992cbad6428fa55ae68ec5c7b7f841a947b02c98d4a4ba9c2187d086a9a68069121aa354a0db1eb2af6c59162489a298de50a1aaf29a25c3d5c4329fe6d5284ed34a525c8349552b28fe86b0c2184152aac8503e0dd56042c558e4a96a3a41b4ebd8f64bacd9b01))
(br 134
(packet 9 10 21 0x4ac146d271254349291d55a03c48a5729446b36501ba74ad9aa4e5395e479031d03a7fa6a2bd3a4aa34254c146a622042752e7529735494c194a844b846d14b325e6a12e1c59b350753dc9c5cbfd731573118e720fecf08a972ac5692e8d958fa92a132d02783f5dd56b330d22508c100e4384d20cab025a295646ae4c19cc452a06e9b28c5191747a5c8894e51a341a9e44f46d092858a1bc36aaccf25c33c6e25c4ba6365214b93fe52750a3016a4da23cb05fe06c6f1173b99e378ea351b56a431924e305fe0852126e137312ce6a794c83ccbd0b15e2f92e7594a4a5397226caf18c16983192629b896d14cd01e97cc66a991661c6a61d6168fa4a9e94ec18bec4a432995866da53106eb9936752052b2349705227b11545660842c9648d31a5240d440ec454516c6d60aaeb680ccab28834a74ad2aceb81988394bd2c0866625e960752922e164859bd2d0b49c65218ead44d9fe18e3e2bc2baae23010caa283521c919a811e167318d4328d275789761822a85824582b84133c6eab3052a2528e829464c1a2916af12a5598211d454dd4b26e559836b1b84f254f245a52ff144935681984921cab28e620ccafa6e43a8d9e27a164c982ff0362687d29a86304c61c48751abc930be0827d98823012999ed2ec1a3e0a27b24c9d14d1f4450b3fc636093210ec125d2a17e360b4af32b0d6a1a418c178a631a3b4b4de6212d2e15a428f886a702d43ab5830be1dd2e519fec31958ac9)
(packet 9 10 20 0x12505923eab25e5a8c85cc65258eb344b8618c88e87b8ca9d9260b140392a07e630c666936671d56a2242489121d3a47a1232b15926893101d20d668fa1681a667fc744b906a88ea1728d11b2d4d4a92067207593a3e85a664bdc5038eac22443d8a723d525acc48925d1d64b142588d23cab9aa0641a4e9786b059b9acc41926559d41cc6b4ba3403a6a46ac426946724dd1f12e2accd0342d734be3a7fb363224e55c64328fa49c4987d47d074b40cc6b592c442356b12e0eac18f966b1a5e7fc641ba361adfec9565310516195a17407e8b514d40f8672be6a0ac82959128f2c6b32bd52c88673fd364994e4bd05560b20228531cd4268039f4ba42aa45122592a58e89b2a48d1021cd5ea529d6524c79584ff40c285fe13a9788a128f826a5c40a963a688ab2d049ddd6624c1cd14ea1ec91888b9468f250a87191f59a23d31007a9e99a5f4d8e8394ce2235a72508f243a869711f11e978889728cb94695a17426a0423d828d0d68ba5c651a63a90a13190a70d25694f317f89784a0699840a5d31618ca21d090ef2f0ca6186516e3e9095b350311847da695a9a8cb1d52b258b01)))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck1 : ClosedState 218 (0x200000000000000000000000000b020000000000000000000000000, 0x820820000000000000000000000000000) :=
(br 122
(br 123
(br 120
(packet 8 8 20 0xaf01f4e64e9582aa140e92e619669d9aa645796605f41a6297a6e635a80f1364e944b35c95b1d0de2574d4d5324482e87b3aca63221428ad4038455c95256a2402426ab4eb3108a49a4e2d656a9946cf8eab6ff0fe4688997a32075860855a062515c872a0d3454cc5211a535081b3acc6511a96a7697b3e3ab0a8aadc049299e16440ca47f93bb3a6e4d98d874856a10b670848f02109e4eb325c714dd5218c16c751b9c899152b34ed3380c141ce3ab1)
(br 130
(packet 8 8 20 0x872146c1ee329ba9c9091b52b0c4350629e36b333c4baa240abc3da53670c2074975592d0b2435194dcc74d4085249e4224851092408eeb5072909f48f2cd3d52819acc436ee814e81f2329b88d4b5332334da8a05215489d82285b4d28d04528a725a999469a9da6e815b57d1f44928d1b1c52162c745489724cb323caf2ae6a29457d1521496862940768aaf23ac53447126d5717c85496662bc53a2d175c55f52a341e9667906575125651c485465254846f8d86f12ea79dc0509)
(packet 9 8 21 0x3cad04595c251d4dc0765656c34ed12e4a6ce0f294ab42b84cab49d949fe8eb3e1a07a1b6a70d1fb1d484a39896212b2b404486128695c1adfa8da1a80a3403972164029c4a93a8b91c51a1fa4e1147fd3d37408ff679daacc75251fe8488bc2566b1969010c68f1ac9980d478069368f52ae48092b8b99a76a52a7a42b32028bcc5394dc42c0c3386556612b1a0aac308da2a729b88ed4bd1b485519b85796a4a14c41c5c4ca523fc8d4be9696c365619d5340c4be629e8ab153314ac3ea62832b5fe18434cc54d2349786d2c16531126cf3726e95895d44fa62a632d0b154c953b8ead43197215d5101d949fb4b039d452244aad5a18d0a4591e6282f9c52f12e914ac5995208556cc9feb2ac7314055a1bc97628ca57c74ea03a12363a6a1422f0d10b2b53e964952f0873707323dfe86a6f2b40e9b1d40a424aab61ad6d21a9b8219a8732acfd436b69715286ae29b87fad4ab2bd6f4be820866a314ad2a5715f48762d0380833a04a1c05734d0d69ba960a23cd0d0d9ab3d1b46a120a27b0332352223e3a95a1229a5e57b3c8507352dfab322d621d52b09e458752ad662345aea31d5a8a8b3c9889797ca43084350d2f28a9a949e5892e51b4e55a32a423dc35db19)))
(br 127
(br 120
(packet 8 7 23 0x1f40c6a2b52bcb91acc323c8b14e9387529e571903e9da0a1fc93c14a69c8e92f916428519bb5a39922ab8ba5688504da8944813a9fb1d2569b8814ae4e7ea7208a26ab48d70c6545a6a2422dc2287278d894ad43e8459067731d26758e91e68cc4b10ab4982ad35414c6a68d8272533b4d81ad8d0116a5688343a640c475a6b071d1c410da32946e8624ea0a52ad7ea3223c1a82ba4ca321cdd3d12a10d3daed0d1b0b28ed4cb51ed6220d5508a3d859aa842a4d3eb170c545a82fd0d294c53748a0208b41a3446ac4b54a63282811d060c54657d0c1d415d95720af5750d623588a98a7a8c96b370fe578533ba6e9496253cac0b6869ba4d018eb3c238933f5199ba364ca7a97a8204dc23da8713)
(br 130
(packet 7 7 23 0x20c1d98b5324e1ac4d02ea8ce632114352156a62c9c53c6d6d1345d5cd032ae3aab8f2aa93232f518b8af80ade16b2713e45c8517ada2420c03c9c458615a9dc3bb1d9126c991ecd121c9f44c3383e07c83b88672d4a6559c2629a24aa734d49903112afa769ac6d2949d4e24aaead80710646d45754e642a51394751a0ab1d51b394e9a29092717ca199c0ac31a9727346a290c756acf)
(br 90
(packet 8 8 20 0x871651745415ab61050640a6444a5689a42344108314b51aad0773940c7b4f5318a81899a29d17a6a251540e33410ee4d8352745583d4ac76a53383d1870d4550681a2e1152f56ca42991390a369687f137292cac437a6e22451c9c6754d4f44d1b274fe26e6f106a54c696a0a6e9693a588fe40a267709b8a5328ff63a1a3637a426703328d4d2650d5e10d151128d226a999d4e1640e8fe8ccc44ea6e19d2657a62d129cad21521018e24e234672baa42176aeb9843a6ad2bf8e686a9e4294f5167c749792110257cdc4094b55ea32d40e3a8d90e9d821ab6590ce43a37438a846cdc3f8a6caea2552bc186532d4561af9)
(packet 9 8 23 0x3305d70a249105d4e5c2952143d87509a98c75351b58a4aaa4438cf9681756ec6b7a2a3c98e45ab4cd0629a89b29e568196303e289c28b9264394f4105745d725395a3a92654d35120cf4d0a6b1c352121d2d46d5b4ee2a01c91045ce686af035a181d1e48bdbd015183548b567ea2a35ab435aaa0dea326c6ab123d9e8d0fd04e56c66820a217dc3190b9a895f1d4042fc6d6f1fc99a680d8e1a0a7434aca1a5414c86746e521e92a4390d28dc2ad14649ac4d123d3d988270658cdcc1fe829bc75290fe4287f3390e8da02e123a3c82731e5a8c810a424aa3499a0ab422891499463f443818430c585a1b5657a360849f4aac44cb462a22b630a6b92bc1e5268ecb43550c3b3386733a631749d8e68aae5c9064550e1cc8e4c8b6a791e81a5615a9353d054a40d7116406ca5571e49513258b45a745d0d1c5214059a21a8ed8d1911e10d0639cdc2f84f8ea32670435fe6a50d6211b194b5312163a36aee90c5d6f404158cea716d4f1230311b576782890d456c69681ac551d14c734ad515895e51cdca082d146ad31e5a90cec11a9363c6df2ab))))
(br 139
(br 128
(packet 7 7 18 0x40c10c2c91eaf1e49d99a2a8d00851aad35820a9566518411751e37aba66bf53102f4ba36669d9c2c189684906619028997216696bf11a02f1da6a8a0cf1d47823535606b68eccc568c78ebf58b4bd2e0d6ad3f59e59856b3e4284c651b0ab30eb6046af0e22bd3a47406d355b54a768c86d628a297069075524690a70a76908b63ba86a59984708e55d0c8ea6647566391956157d45486362359f05)
(packet 9 8 22 0x5d29498944b54640854a13a94a5e2625e065aa9a8aa63410d68a926245132f82705a3abf556b10426781b2fc3e94ac789943465fa6286ba6919ad96a8da2a1232717e1ccb5ad2d5855349911c695d4734dd1b4561a8d266ac8a54c5139b886954e18c99ab3a2a01b2110d48cdc9a8e14d522b6a9b194551a02739cdd1904f0344c9304f3157ca546cb3588c546446b0e4e8842c94a59a4713a0dfc17a824cc2ba76c54642b9523ba07123149d264a24292352912c3a2ac34bccf4b84b33c2c89961c356a29a4e15e99bf556232b30decf02759a66fd03ab5589c25140535155e8b2d1a223dc203d1325e6693c3421a66ada4ea59861461a29933578fa319a2549c2fd4bd1b4551b2b2ae908a511959ca5157ea068da1a17210c77598ab8aa0690a6f4346d6944c25e869b8b341e0cd60eb371bc7684b51ad447afd2b4653143414dfa1cc39822df51afda09438ca428da76a5a5a828af40cfd06a3595a8195cc744aac368730ca819faa0a32892144723d5618a75049549fa7d244851cd4a1b5c20894ea5a57d049a810d52c7436ae9e8ef5148519468571b47480fabd3502979996950c5756630c8bb4a5ec38922a9128dd2ca18bf7ea0a9e95639a3686903590e6638675a5fa86a374d10259ad205c5305959c65fa46e1a769c29aa5a89833cf417632fd03f2d1f52e44c922b54d5fa5f510d2b5a521f5fa969c442c84b4a37310cf154980f3442e50d4a55a16563190e252c151521441537b387115b194dd1548557a190581848a525f2be962be560bb519daac1c434a4f0d4860a9b90d8c871988594de9692962106068aad59f1d))
(br 129
(br 130
(packet 7 7 20 0x9709e102a92ad2e3b94e12af92a9254e8f333025d561b235ec27eae23c5f96b452ad1d4b88327d0e2941c93a25c955597f3346d8e16cc753a834f06f02391a34d62a4436a33329e7218440a420d55ce963986a90b654936a72544f43561504791f2ab4face68a265acdc4e906cf)
(packet 9 7 25 0x2722a8ed0c23ec690931435219a90d05754e2b632765224b63131556a321047c1ade53c6ca3096573453d20c8f7ccdc5287ea530d5680f0764eab43ab0c6f1fc8304aa92245295ae162a3a688553845f071a79c22374f56a1c1a85895c973709227cf29709746cd699b16675589730c4cc975700f5c8ed3ca3611654a9c978e92a689fb4f4e44b897109f29f20c9d3f4912c54d2580f2a56f618979c866cd8c65189153aa699cdc066b94f92e27d156199d1b230976781f1e6661545c8ab53dbe4627a9a03e360ea46a5c1f93e04da2d8d71505315752166d39494a325987231238aca40fd45339bc643c8ee1be6e1fe7209c2191a770e208d23aba1c33495132a5195683fa6e3a33c52a6cc548c8d30c7f4b8c5464a94bd4eb50510ae09d57a9aac3587f535228194819d045395229ca9aaa444de361061abba82ad237010bf6761c2dc4c4195b154c88a91991d04a6820e435515b0d254473f5454cc9d91cd47d23d1a0d7370419185f48e4289855a362abca9a92ab5da1bc8b29c3384b918273b52f09723569456211aa96182717c1f82355a9c4ea5d6720cb90be8a89750d51a6cbc918332532f1bd1618c2ae67314e85704394d56a35719e3a04ea7026c4ac4a94a54d504164099a2549af2e1f446aa5235504e0bf9729e5e23646b58de418e63391f1d11b54c0446d2f12e22a8dd54973712e438772ad0c6f0ef31494d617c21e3691d3d2522d3753a02a5ab5f2bf))
(br 141
(packet 9 9 20 0x708ad9dc54218965790e93b2e1173753aeaa59a3230794ee324760229ea1c8c0974391a3b0d938258471233136a2a75335519b952ab202125374c9c249cbe0cd3358e6e0fc4297d964ec7a5abaaf2a5ae66190f0d9190d13258d5497a1aad475594062a406a2bf0d68ea5e2b66e9c99a59aa22642fe4f294753b48626b50794f891c9d43166468754ecd53250d310c62450291c9d2f8ea42096959fc850a2a8a7435a5e9bab57d22dc2baada1c32f4a53b24eb3898a91172f26602f11279194a5991944d430ca10c96a954db8cdcce03ca987ea7065234fe4994a53c9c23459565398a63a4ebd91e89a76a58e661927378e8178ceaf0fe8749c528475998a5595ea9ba4232792ae4e0ad2362a9c2d89ec74f88714e1995690ae2a580c149198e0acad049c049f82a12a700f956a98297e10d5a44a5e2d962c73b4c3086b54ac73a7842922ab1cc2391aaf15abf52cc323a56ad4c7122e10aba683b2c2cfe168715027c1803d9aa733807ad4af082b69be3a03c23abc52a9d3e5fc166ef9)
(br 103
(packet 7 9 11 0x652e43a66e40abc118920847d10cee19c1461a5b53c8d4a4e93240a5211aa51ae468c82b2525b1158693b2d4655a970de10c22ce42d99d0157c152508e9b94e0d2970ff290b64352e9ba331d2c91d2a2492e49d56845247394acceb5)
(br 120
(packet 8 9 21 0x4ad4102e4882bab52b468a72832b58c8c19cfa4bb63394e97e63ace99936bea2a0b65a2ea3204f5308a990139689d59a4653aa2b12d55a97ca5010b69b8ea80c150d0513786d55c5ac8d0210d266393697a2a5c812cb315594b54953d465214cd51588592449d2155a24c25d642b90591d3c8a8635dd3a15d5ed19a2a9ae663af75720b514bd1a061576cafd4cc1fe732327622d870873725e87154347ed4525204ea0ca9329dab13b3333c744893a21c3ca9c97918670ff1d08a1e51d969164aac62a1fc25e3a48aa43ca729525612d2e91a75591251918c931bd6601f46c7433a5b234ac9349d2914cbf4cc9d4bd5ae1)
(packet 9 9 25 0x49d2f0439b90e0caab895164871d52bc195d5e1943e84333abc28896c5224429c2ad53c8c59a661a52923a56cdd2f498fd4ad3525f1546b268492f408c74385927448a9c15cae9ce1cb6244d61383e3c8ba4490e0476f45b4ebe9da8eabc2daaa3fb0c0f8692753216d4a448ce54a3a3b4e1469228cab423a12a7a52b3918612036948c81096b78711c31d4ad01266d25846120523504ed255214ad4ac30619490e14491cd51d46828a52591d5012754a35827405327696f40abc1a8574e8de65425a75021d56f4ca7a3392a9d926b3014a36d2c70260d499a0a3a4985930a421861a3392a8c8712550d4686107a9d4348d70ab65a970d28ca8211d533f95f49c94a6f3933890c348d0a24e86738aa259a42ed3356d4947d1b4a9568b94dc195521c52d8aca63ab52324761aac88f565412644dd43abdc50d9692d7e811cb66acda12688870fe2755a33a9c2b0765389d5690cd130c2995d5f918654bc1d55b29286b88ad3ac7455424950e20c68695cb956bb453b0e1d4853f63a29c9356a124aac44288d8e88b25e96c7562e18aa4abf1579488d4640fd3734a96660be52a5d232cd370b648ca5aba6e5915220422abe4621d4a44a8a9aa1aa992659a4e750872d80854a0f1be6e675d6724b410e5a0f432b4f674651d4bda44b83faceb8aa72db4d5e0276a1305))))))))
(br 116
(br 118
(packet 9 9 24 0x418835aa6c0ed0e08a1053e75295560fe294eb395a8fa21d1a63ae438843a34979196a528c644a4a8f936c30cb1313abf45c19a424450e1233116b131bc5f19d1f4944b9465894ac360c46823a9f5747d0e93a2698a56b99182890d2bd0f778cab22640aeb54ba4f2b5f84b88328ee3234663a19d0d8bc2c4d820d830b4d64625d17021868973890e519aa82a6a06519123e93258a42969068fa2f235081969f1b043a1865546068bc8d2d5581d31c28c5c399865888507685a7c8345c8e4da86324752b102418594d5158ec5d035fc24578651a48d8ba068582c9c57e45840abc226754a58723528368972cd03230eb3711f1952d3d4b4ab4a446c5d420c64ec8c424af8baac1fa2e42e3abf27c1fa84c758bf4818671832726c5a94a25d2733906c322e93a32af31e7211ec3086a28135c50e24caf93ae65398f1b0a56182511d82498d63d8fe38a2a338de479364ba330b4f97e8fa2705)
(br 130
(br 97
(packet 8 8 20 0x1da7c218431d4834aacc16afc9b4a5033fd1f28c9c83756c2269aff46d1a7e8821266731ae61f52e1b88e9ea229aab22fa368d7889e18aa44a88923c47c5d2e4441bd12ff46d52c51a4194b2548694b8f241a160c652848115344356dfe4c8c68f88509a2353f3d53d2347c952249b195421ff17474a94940f6871b18d1f80a942682f21a972369f5ad1518c8b254ff468211b45d59819a4c4a8679992719c974989a135068fa3a8d096a2a3694a3b0b033998ce4ba6c6352b04868873990b6080a69a5506d208494348d2a9828da5254d640ed15150f4a53a91346cf114a0b4f63169a9ea352d4a54526cceb5)
(br 82
(packet 9 7 27 0x9c29dde6e94ab6b79368f8beb494e4399c4b8189a48933abc419e43b27c41c245796a2be3b1b0f243d6a6295242936ada5241bfc8b40c17855348f653a2e4fa3a1dd4f21694a4e034ca999128f99c9f2cd251e54b578832263b8f2a7022a92643b104972547321d0b6287fa9d364a606810aa21d6a0ad5e45a3e8b91e5395646a85150964f51d4986906a8ea4cc602e6523c4d25409e4e7fa7c8306b1d05f1f1e43babe93a3e9ea768ec3d1a06789a4e41ce432c3d031cd1f4761621d4f40cff09633c4d614f51f2268fa769ea670f4d840a34a78ee9293694a7b0f03387a0c3b0b2208ee29a128aa76a5a4645a36499fe8ba7b1d076092834ea363990f270a681a1eb7a2a9aa7610c538d8214ddfe1d8829f62b0431887a0d525189700255c755e1cc368e647a6e8325d133fd1b47c33aac654d58214d230871d20d0b44d1f25c9b22d0308116e3a9e91f0f21c654682f0e69b2ac975ab445495e16c8eccd398982384757a9e3659823d3469099a36371d2671357e2ead91b10b3b8790608da367317475ff01)
(packet 9 8 23 0x43a7425cffa7895102974daa44ea1615629e3a41a761243a02bf0a6b987d9181ec8d4dc4d2e25cf2ada82a6a6e7f87b0814bc4c4eaa609cc70deffa6ab69b54b1416c7b7f8335162694a6e55a368aa460554b69aff44d232ae1eb513626cff5440684ec6d192731d5a422cb58f0dca17fa355613a4a536ff02d0769b4ea4e0d44d434957fa2a1ea469e907395a916c103a19c9ba18931cc9b46b3c8b8ab47676a9acc3484311229c6c2dc2d3e0668bcb51d2160fc7b25c5d264e62993e518c74d00e90c794093eb309639889558f288a3e4d8cacf0aaa14e8011bc2d3b91299a7b5913a695a51b1c46526c29a7c3a6f78a828f93e23cbe24a768d84d1253b4e90b6a55346c0952e559fe6727d8245a971d5ac79265112844e8fa2871742e9a07704209ee31d86ccd2d60885c5e364f94609b2a4c74328c7367c0489821cd6024fa3b154687318d13274f14a52546cb326d6aaf)))
(br 126
(packet 9 8 21 0x36156551e4eb2904d2fc55a043aa2e3aa90e23fe1a156af49d2325d020e6b30a61fd2e811a429ae222492c3eca80a6691aac8b42c49afe3a9d18653839c3c12d0b87aa4042c7548910fe22e2685a2ea929d02978eb15152541680f2bd4d48e3a22ca255afca744c8f224039f4612753b31c9554822e47355082566aa9678f20ca4e9371d68a2a8d11a1d62616f33d043fd1d0864f421808ce4ad062eaf558330828b122a70ae8b8175154f4a51740b0c3d8425394ba0586a1234ab9193613aff4dc1953a9711e0bc17cacce3b917475560cc8953c7b27cf219e0204a2650ace1ea50fa8b8732961e4fa0649a5253a320e53722dfe61946859365787f8ff5363b1901ea982f4e98f2359d6342c93817cde3a40d1d7f89a42a5a05d9e05da2c1a1691c3d1a1224dc744687111b1557a1263ac2208d250a8292c5c04ea350d9eff40c43e132354d561868ec552331c2298615cab91a149d4c57e55c2d87b3bcac1aa2a0ad2753d534ae4685936afc4c44c3f87367d9e3a9196655aea2baba4aa1663aa2a0c3ca311a58d278ea1687bfde2b1)
(packet 9 8 21 0x6546a1619d3668a52a1a9a8491253a022c56344c67a168306a17c47cdd9e53aac425338b94f018ea944690f44d034b846a031d60a368590991857aaca16794643d6621649627114795e919663d93e49a16539564ba72998755f9471d285e2021155fe285e2b8a262c8e23487b195333509babde2558368b344e564dbc4ff5cc450f4ac343aa1a4de62217311363062a1548d8691251952a79d67215c1b53654cc5132261f51360c550d8791924e1ec4cc4e1e9ca57310fa5952923632c121e0553ba4e4e439830d7f86720c1d6265c89b8ac3c454ea21d1548c972be1687a270d3fde253ad46183a93ab9468a30c617553114a6322341c51b395a91508d3293a97529020ea27422ca54a4c96b310fb138783509a0149b3aa0c4091d14a8340d1142d722949ea171d4b55239c3c1b4ea46821d5c208579881a48331a267a938787b9594eb57f95f4c4b312513aa59887926c3cd3d3b4855d4acc75ca2617cc17f8e242a12b8c3e02c5))))
(br 118
(br 134
(br 112
(packet 8 7 19 0x4b226418a7469572315646d3f050658d8835994e55bc48b0478d9669f1090d3f0b57812abd563f91651a524190a53a2e1254d48d7e81a848a841afd2b91a329793e2743bc8e061dc3b8334d9d43e93b1d08e97a4e1e48749e369f28a8fa0c8b11a1d4f22ab1de28bae52113608a41cdd09559665793e0b29f82b04378a14a52e12c485374698d2925e462fc28a27234c4c18582f966631514b96691a429290e45c4c0bab698a470b78a2ead)
(br 86
(packet 8 7 22 0xbf18c5ace40de16af14608eab8189127e1692a8ab48cf318fa2ad6f4ccb29034ae5e7c8b555b16908fa45a72a2bdc97c2d373101e97a1625d22244049f263136755955329d2f4851a0fc03eeef71f203cf79ba32912e4bf2cd2115d563dd234659e4653f1d0ae55a3221d6a3ea4a4aaa69594e24298aab2385c9c16d2e43aaa18c3492146cde071306f8a84ccbcbe598ae14d0eba92a92ac24f886c1ade8f8974aca24ba6ea18be45a5e8d24c50ee31d0a725c8b9195d8d1052523e45a1cb38987925c17c6f1d7b97e638518919897c14423a7e4e63c54952749581bd165e7ba5c91c74aace51f858259253cbdc48c75f2f1)
(packet 9 8 23 0xaf40c158a781a168da2e9ba4a93c8c2988d2055e89a4f0522c5383a8111d4ab91a05318e9063990e9ba0abf122052cf0ea912051349d5e42d7e45a663887b0caa8accbf61bc43a84b5441b93e9104248c66120725d07249d1a25e169f5782392e7b9c41c85742d3eaf61a060842883f85b0c7310b78a4e755fa84328f75986524e0de9149bdd03558970faaf2ad1742d279189b15e1de4e9f8290308381964af2857ec10590518187752cab95cc47b81f3787e1d65ed394616ab31d415362051749c3d917124c12cc755e0cb2921642d2e26c7cca63a5900d408850a2b392f0b40d1b4c4b20fe9d5451b49ce212f3749d42750ca94a1d11254228933064e831361d49496526acbdd86b508610d5623451252a17b850c243ea3a2449d27e16774f64622f3108e558958bc240952bb2bdd298c9110369d5369d1e481254a133c3da5621e330b1364691d4c51949d1795bdd6a0394e94408d0b4eb05154c4c317c7b11ea12229b5bc0de16874dd7e11c7749c47a3a8d21c4f84127e4e1fd0eb695e9c91e8f837aa89159b2abac6c0928dab8418774fd364e1dc5fc9d0eb6a328fc2c8c8b9c74ee1cc9f9390e8faa6cf10e21d1e21cbe46d66634aa34b50a2ab0a26f6046b16d5f1248717c71594b32847950d9e8fbdc1b5234f91a8ab1de2b9)))
(br 140
(packet 8 8 19 0x9503b30d412cca750a7c4ac5d1325a9893323614672aadc55da78a126654662b98b81f4b84dafd63474499465cb844f11a9f4158f0b03303342a6a914ac42c5d5610e48aee93c6d0b25cbf20c42c5c9b508ab2c51701d82d70a84b18da7d1d20d9a2450b11f8dc9cc723e8322c4ac5d1d12ab311393a2ecf26d730907b48d31a79130d29cd3c04dc24ce9f774b9431c32f63926f14a448891a2b2b9b8910eaaaa840c63a9ba2a99a4ead6b5811a5e245a0a6789124aad10aa14453b4b5395348110a4a84292aab59ac5058bbf4112a1578332854d5890625d0b4ad6a0e51d12e98bf55a16b1f23c51909a191f4d0255a5055661a3a8fa6e1c8aa94a5e9c8a258cc572156cd45c39ac68ea5f091064bc4457ab57d46cf10eab54853559841a55090ea8ba52ad284b567a0af7)
(br 146
(packet 8 7 18 0x3fbdc668408eab93fa3c86f7274675147913e20ebe3e49cc7eef374d86690c0d1749c538cd8a8954762e7bbf4e10871fe3e898fd95ac620c2dc9cf715a4d6af23858e142e2ea11564c44494f0342d3a2168e99d624382ba1c8126a2058291c743b825a6d0258a2e43c2d720dc40c2cf95088b2bc0aa3e8908322cbe60d550e5892a429273510ef948444a2685b854556a76bf2062042be174138567444178c1086af859274de36ad94688967634f86f48c17eb721102558554ea56725fa27050aab1a727c82dc74a0cad5324c8b4cca14ec8741626275057b98e1b572f1)
(packet 9 9 22 0xf908758653031560ca24d052d4394f092c5334ecb3234bf0454860616691022aae825fcae129aa46137091069aa73037c82d4da7caad375163a26de33d10310e84a16910e149e5a78cad4213a7ba6d270c64d6061fd1195a3b41047234b433a3ae13c55634844a7485a3ab12853330d2721d4b3c4a75f84ea6b0310e26d3a8dc2d3b33cb34f4f13dc7ba171d5acc4078835fa4645c98afd238e8332843d89baea8a8319f390e2385234191b4d5a99cc54136bf63a2f1d81828c8c8bcac918673f93693aac31e16a190e55a7650a4ebf84843c8d3178843a6c81ad43fa847d1e46f45cf12cdeeb90c28a91509b8acd6622fc109233526cb545e3a4d6420b9320ceab0b329484857092a4c42c8c14694b1d8591d0e7377b85aa4616a9b98c0d0b7cab44394285c14235fa0ac1c4fd4394e46a6ea125e461c459a2afd789025293223c47ae4a101e3f31cc53a0af372d856afa2e99a4e4d9028abf4c186f00f5395f2659c9e973872d85693c2491a628a8570869b25e16f125e8bad437a4e4bb3d1b9588f137968755f9e2124a523d1b3c51331049aba2e504b581ae63a25d45017256af150ce98c84a54bd1706e23446d056a2e49d4a45f1bd1757c974cd7e489c25299f030ee0a2af4692602b43c8c49c74498553e90f314cd0349c8959d2b2449b29ccf4e93724e99d542a87507d271d13a4592743cc5652854f78bf51b56a0b13))))
(via 0x200000000000000000000000000b020000000000000000000000000 0x824d20000000000000000000000000000 ck0))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck2 : ClosedState 218 (0x2000000000000000000000008003020000000000000000000000000, 0x4924828000000000000000000000000000) :=
(br 140
(br 103
(br 118
(packet 7 7 17 0x1ec10cd612a108924859195fa82a9aa184710282a846b1cd5e22efd28caf5986968a951113d72a2e0963a3d8eabaa92929a24380329193b952588ab43c847b080b8925518d27534f325d12425424755a4692a38ad4256ca13c939a51d4beba8ba4d2b45d1d5454d60d6d1448723c918485522c1c83957865939a60a24caf2455a4f53946ae48e83ac748ed7572f1)
(packet 9 7 22 0x19c6d0432bc6da6cac0e84d3467a1acf6f328d5108a45b245910e0b51b3cd435783950c8f0ce6f0a157c5d82348189028b0aa0873379906a10b68f1cd721a421a6ca111ea68b74d942f3688b28d02e32a3a0dcb106e8f1ae8a0c4f30d2a982a3687a620e41ba9a9b0d646962af60c9319d1b23d530a65888f22de68792651956ff4abf430889a686b115066492e23c15f0aae95e4b945174b551515420ca8f2843696c6720d1a1663a5192a498ea4ba6ab0a2c3386905a22de68dae85d02144a369a0087e2086a949721822ca863a610dab30674695e5492e17c2aaee0532ba6a6a8d79b460a2448ec5c02922649848b2bc79234f30c23068da6a52246a64dade8da5430a5208b0945c2fa8a94a459224f718ea1e657ea941aca30a6ab9289102add54594a233112a6f029ace3b25045528d6a1c5ca5bfd6f041a2f4588b45faad3c407e7a09b4d93a5e9b8f195a1e2ccc93cc5888179a1e64c265a13c3d90699a6e4bd0cb3284294da05a4720cb725e9a1149514a6d599432b08e7f84d1fe849c4959ea9ac9828508892ce2eaf1422ae12a507e05f27d2d261150552a523886945a065791ab98e84aabc1e57243cb51d56ad41840fa9695ad497a180c652b559936558de4682b08d40c2d423d869af8930caa11560d74546c5c3d8658894ab54bd1b003254864e0dc48c446f08a069819154b1722c1a942b52ce62042b70e62a5fa6f1337ec5c8b0c25996a2dcab50a945486b458f69492246a2e99abc3292654a6e3ae5))
(br 82
(br 127
(packet 9 8 19 0x102870370baab478229065ad351206a96a7aa8bcd4234992092f332a171d11e1a55664986a8a42539123c90648ac2c53444491750a1e629164790643956b0b3484821a4d4e4789323655a3cc747cce1a4ea0bcd14185557a521242ca344395e8b29c53b0d5b31d639c855296a9a3ca124c8358c2066e0e4b219a6129d560456a0dd0636d363a1b5274f4a2a7a23c698b984a722cb50b51b15253b0d296486d49c9ea566108e07d5e42a9c0eaa29080f475425cad4a926a0848dc4aeea6a6e508e654b4446a2de7050b1799264380b00f95ab6f355b3e13ad65694605c7328ca0a1c8a15f5b00a50d475d15e56c6c31c5c7b17d0f0478b7172abcc83458871b8d64492aab19aaf625832155122d4f20cb107306a554795e43a4e16400f39e151f733091644902a1051478510e698d051d49d56c58487924411ae6af0c6046ad559422ca0a43a9a930ce01689a89422f8c63d916f3538a1a2e8d96d0f11a1a481488f242a9d86fd)
(br 118
(packet 8 8 22 0xd42a85593a668bbf4124b721cb619c6c51ae435a568da0ac71429712e25e2e2e4be28497102205424b93e132f112baa9a9084717d5b14e79d364e10a63d752d0931d84c7c4892e96b0cb34dea63960a0af3785a4a21a2e0d472cb51799962518355741fa6f273368645d163365e18461b96962ce3e266fd8491d4a463d0cb347d2f79abc2c80d28d065092e143178e869394558ab57adea6cdd177e92b82a3e21d2b50caf23b1f5bd6308e0d5e63ccb74bcbcc784826a556522f1d0aea9a528b86d98bf44aaa620ca129b53bac251f0919eaca99aac79c156d1222bd094a91250962cd0897e8b398b941a85566b441cae443a2e9b8b982b1e9e8f)
(br 114
(packet 8 9 23 0x574b481c7c55abeb792957c2060b694d56f8bb1203b5f8fabca19667e84b0e62cd6a53c163e97c9c94a2e043654d65e8da822e44db0479c7e0626e87ca5fa90a7296cc40d30522e1a60b43122bbbcd214e4c99e8432bb050ab274c4b543c8546ac20bf032bc12a1729568ea15e5a0d41991745a4eaf4c42b8f32920c4559498ab4852cdfa97d3c0171603a2b9cc6303a933048d1ec752048349cb35080852696a85310168b80edb4a70b649a17174dca320e9e8f0c21852d45d42af1ecb3052a2c7e7243c45dcc5480524c00c5c4529d5641a2451a78515388a4d92641982a891608d5e939663aa563da84977988b948892e56a2e44dd425a92ef34a65f1d092124735781d02f39a5ca746d2a07c8b5c89ec3)
(packet 9 8 19 0xab45d414bca983785a4a1e6ab9e9b40d4ab64cb455224b730d272e42bd0fa68ab2e65ab518ea092553434aae1ecd15659a4aa692d1e6ccccd4b878b314e16cb98ba84c925e5e25cce81a8216c108ab20d7144d363e2e402cb3a7aad7d2162eaea569798e9abcc0bea2a5dc4c942d1f54c409134d5051f1d0e6458ea16430ae5298e88ea66814d5e621e428d8494a47364875368b9688372cd1b95ab616cf34ad8e18430b24235021a48d30d09b9d0c1b85d4492ab331ccd0aa4b90e4484a9b4ea0db1d1ede666a8444967410f6d1578249a48b0a12e91aaf09a999e645e5681a830905950b349583757909514124c249ccc25840a9d835750b9ca8295c5e9e12e3ceb6a6e3e6f1d0aa9b81a8aa0e5734f4254595b451e184309ecc3194c1154b52545166a1d413a35564196ea5945236a9a369a1746720e8294cac608392e6ee17cb50160847b5aa269a0966a94bcc1b67aaea8a10c07e8a5f31d371d46da6c763f051863982a90371574a99483363b16b9819a57058dab646ede0de5a49c0fd342c87329c8b5092f290514752b3a99254a6ea091ab198f051160852ef32ad5e0bca725628d2f7f0164ba9a155930b3251928b29cb3948c9254592dca9204b325e0a2844b4b69bc754d7985541b174f5bd1e18f1d131a7a67294b5410a129f330579ba2cc38e830cdd314ce5207e82caa135d03292cad6f878226ba4ba041a8a72971d30ed2a6ca466b1c5585f2dcc7325420fd663bc3c0e9163986b4b8370b7434ad339492b43d8e0dede0bd56af06e538892574f66895112a7d054d4b6125481955160e974f1562bc35a068ac5d6d9961ca38ea3e2efd))))
(br 102
(br 89
(packet 8 7 21 0x51444828c95e21cc3152317424eb1d03a20d5a164ca1e64a24aa2b887925d6a7e98a17c8f42d174ad15271571d2b5250bf634bc3181ba1cab56ad4084514bb442456e579264ba170f093af90f1b34834ae54312eb505f0ae514bb446123ceb115bca1083549720445ad84e221c5f10e835085963622948149d42fa4da3050fd4bd1f2bc479272b4a834a5e950bf356151f19522828910be972bc87509110be55cad6aed05f53824e1e7924402556338ee27a14119d5311cd1e85a5e56942b1)
(packet 9 8 23 0x379a33342c1f96a858f116a57a5f11414cb4302f2456e8f30c48b142c922a107542de21346311afd4bcb52a5258e8210a25bbf50930cf17688d143394955f42c8349c71584b51a47547d4321e0a1a55a09a8291a6f06b55b14a150c5f1ed2f11e43a0c12aaf23ef250a0a1447523511629cc2885182816cdd8aa1a5e8bb0d2f5b15a23cab8e91a0e44d55dbaca48e8a28d7881c4e69729cab47cb923cc50554a95d4d84799d4e1156ece83a18d6a81a3a23c0b98e1851e6d55a168d09b469562883f23d162a52f8bac6418219ccb72e5a21569721c439ed6a7588a120145690f5b4aa3acd438ad50350497c2402bf4912e5621732b0e28ead53576cc444842c2cd1536855b88555895a1eaf11a4baad2f114673fc831ed2a1d4b6a7a062971ec754aa4b110222d544d11aa4a41af6afa069aa4e8898e55c152f54a1206aed17c0845123536235523b8b63890a895c90500a15cab3892a44ade819068d07b25ce25d12e559d5252e4875a85f50d1d0ae538450e2b5344a74950e55a1e8ba3e24c970f30f1e25cd0d1f3ac455a224a908923a449743d9125494683050458e8631d5225c9521050f25d56b0a4b110f6ad2152f6289b1228786e76cd4b500a09655638c60d56a6d0e23a96a0c438b1e861552547916489ed634d))
(br 118
(packet 8 8 17 0x24405b277ea12af0c6b1b0c5f3c4349224d428abe3aad15e18e3a84956b0a9eb515a1a8210cb090455ad05398f837956849d48d47ae629ae48fa4e8498e4795e569092b4488b52bc6a13d751e7054263eb95ec14a4a8f3f5134d15e194af8ea1247847c24fd45d292b47883ac74b54090f5b508510757ec75869711b4266a13711424a130d1b2242851e21c8f2aeca44ae52918647bf4f14a96e0951d2b447d3711728c30ce84aad1b06272ae4b13c56b310fd50819aac55a84b584841c2c28a0b1f12285cbc72d7cfd424676184aa3cc6b282d72b0a289263b8aa78a2e97a443963eb52c5720e535568439221ec28922c3204ea72a841c9e60dd09438ee3d912b54e48f122d12b55eb3)
(br 114
(packet 9 8 21 0x368ba354103f40d4f1f4bc154f6948614dc41875a1a834f47d2d2d539468fd47c88c0d43b7a429b15611a7ed6c2987b27a656096694957020a73d48b465b892908b6b0a5a1040ebcc1982aa34b52b6228588b11ef34bd6c175259687564accc705a26eaf90d2510246ad6862b40e9e6a18eeada3441494814f56f8badac1a2abc1353746952134c76088908ac14282554d294dc4287562a5c8932425a22988655b98e93aac37a06044a123d56c106d64acd0b4888b142f32f202430a1f1f5e4b544d6cc28e20759d47c8f8bb0436acc9b57c748181d3a88f20c20cd294a733108e4988f206ab40b0494a169bacd2d54c3aa6f2f102a5ad46349e3a304409825d0af60966504892ce731d82a4256ae413497ada623491a8d8650f51d59a0a022a70af48a5c2f8074e2514b94f3161c9b214108d221efd94a36b35488729c811cc7ea5c0a2972b8e73105a06e95214e62bcca00b12908cebba3653acd920722fa1e5b9d496a3e872075f4bc35c5d8a17c1ea0a875c83788d8fa8cb33a8a20fe6e1968a81a7288aee338f643ac24da4e42aa637a5c39816bf6862880e68647468deaf2e582c3)
(br 98
(packet 9 8 20 0x7e8ad0a20d47f0247a34754b433ad55f4bcfd4d8832d42f98e5b9171740d5358ca923d7223e5f43c9754d2f6182782f21cc2ab28c1a4be3da9c3488923e13e9693bcd0eb542d2f1ccc37fc447f89b2ccd20665d0f4b51cc81bfd27468bac111eb32dca322cc35c8da4bc148518e938730ceab0e619d56fd95c2433834a2485558229d4128250a945e9e87bf52e8106731cbe87a34554885f07b82a1e96a34349528501e1851a09c2b89253a066e06f9bafefd5582642a5e8494536204672ac2349b2447347b05312cc0df0547aa426a8c1ca15272d572102829bc3296f1f43d2f45c2f942b96186f0de16434bf512ab26c0484f549461448d2058298a2241922398f68f0853da9c34ad4164f6c349dff1d11d0028b84154c59c5e3afd4883d83d8ea9159a3c50aad031152743c8b8496a5681d05944a8c4287b54a3c4750998a9d0b7f85f0be2ccca39a1c974850b2152f4247b205170beff43d86c9)
(packet 9 10 19 0xd447936973047b0455c9fe578ab0dec33fd920e6c306b539bc8325c8f424a32bd0b2ae9a5d0a71a6da29caf2ae1245a6e9c9b41949711e01d8ea269aaf2dd5221cb75088f0a6af5c98e23c7fa86508eb3905e21e2eab0de0a422c7d432f8450d68723d4211556b91ec2881d0c26d1dc8f194952e46f5bcea1bde690abd828d0daa4aeeb48c1328af06f619ac3985957c9d12af1bade969165b9631706f1b08a98a6d7323a535921ba8cab285823c906588b1688d24dbfc2f98257cae8a194a0c74a10c61ac8a1841ad0d023698668b060a12c48adcc714e0e592970e22255258d340794e2871761861193094784bb0d098789c89187d3ebeb7a6e0ab4d93acd0a1bd6f0693a9227996259abc1bcaf95807534399831758c251b0eab18de10a9787a1282b0c244ea14de636a4a8da12a6a5658957270614441a58e0dcf6b19880541512319468b9860dc93abca360bfd2afd20625d452625c89745a4a752c4b38e81f8371997945cd5452cc2c9669795e87c96220d26526c6f24a31d2922ea15e4b34dcd1a2abcab43c49a8a25d36145baa84b3578ce98c743d88303ac12a694cc579474a1182d161d2d26c85a2acaff7eab45889b2e5031361123dd0d5ef343e2284a6a285863241b92f0f0f664972af000cc50eff4bc43815842c9409fe989a24da1e5cc265a175294243795eab16626ca12ce9e0946957ae57316407d4e578098314399d4313c8316c952a4698f942ff0ba3488babc698f96603d175cb0294a6e849432b0214085d424135ff5b3488a85a52c905ac38282d23444a845350a9704f2de3e17c7b0f198adc6e9b01195a3734bfc3588125e123fc798117fc262eaf1123fe0a96ae63ab5)))))))
(br 146
(br 120
(packet 9 9 21 0x12f2e437c6c33a63391722b52f4ccf98fbcc6533c16c26d3d122dc3388926d571f53e620849b7c86d2d59f1d1661556b4bd5e5c9367c805c7d37146af0d6c32e4309f28f3342a556b35cc44cbc930fa4e893ae56acf1373516a61b563a49c57a4e16d9f33c43cdcc67d10e15d2767ae4990b602e6e21d9eafa24b71342790e11c154f327578d6589265cab44d83f2bc0ea434d448af0c681ae59e1fd6696bb45c86d19e9bb3a3d290639388f5442fa6b274dd66cd5cde7111721666799e360b299d3ccf4a53513657c865623caf14609d47d769e12c2dd1f4fa6a240984b30c7d144692069e57acc9315e13c57c9d3acf31c14ebab4be63a8889d2dc8723e07d1f9d81f03d3ec452147cd550cab9398e45ae6af34413b4d476823483f23c9d24d660e5274844e91f1d6798e50ae40c95e13b1f15f4d4484b4b49a85d50c9d2b4dd669498e49932cd79c141a4b55987915661c143c92a5aacd72113690ee0be5bca55a9b2e662224508a15a8af2866a7f15a03d354ea6c4509b6392f25f1115e26937775ac7544d9d354c46911eb9a587f2b4d52d47d799628d89d67aa4a6966988d24096a67936b78ea5606419aee9907b2e69a144894ed7c55834a4d66a681face561de3625a5e9bb2e88a928fad699963350a205159a62534e9324789ba4add9b0f)
(br 130
(br 103
(packet 7 7 14 0xecac0ebcc9c92b85a940b23dd9696558128ce524eb5900fd9e7a3ea97299581b8d3270f626cd23f94b297988f818d651c2484aa20f60dc4daacea2ea743284f42551368b2a51bcf950c7440a222432bb28952d4ab9381d13c5b1f69ea6a92b9cac39c3c6b50d0321e16004451663ab9)
(br 135
(packet 8 8 21 0x4442dd66608a116e3f839c5d5f58c7ab38d85d9ba234106f4de9abe84194e730b0fad52ae535694f4a2428b51129b12631d37b3a96820b2a52524a5e73d50b2a6a8b70738bc6cc71bcd54dd5b5cafa20493252614e48509e5298e57c5d831d1128e8d1296a7acc0eb047726c6f47d5f216524a51d5c83dd3452d758e16f4b6ac248898268a16999424f42ca9a52cb78ba434f8d883016479446969d2556660a167f5c9216a83d4f66ec312d4d5660cebeb18ceb329437cdc47b55654d4c3445691fc9b4a4c71ec449669b8fd5a69e7da082ca943fae5422dc2c86941a941591eb3115115947f285a2cd)
(packet 9 8 24 0x206830d20851b6199a6f0d26185b1726f8582fa96363d82f294c33549b9728b9aa9a93abb89d47a930b485074f0c608c52c9c612e542194de0eb12459363daceaf212293094ef1e1fa968fd66cab94c253b1a216d37859aab96744a6969389d16e228ab34a16b35c94d0d2b0d2d372ad9a10a5b0335c85b55a3d4a592ad566f3f8a0d8d6eaea6abbb5607cee198a6abb367ca762e49d87d37c26529b98e830275982755a6e37a9a7c936cea768ba86afa7cac2e58222f034ed0625aee6a966a882f01340f2e9ebe429607411420d2f95058ac13541694351335365249bd0484b05a905f40ab7514485f31d5b2cd291bc42ed21bc52b145285b1fd5637966369bd0440e1693830a3d121021158e3fa6f5d3e4b562b04548ab1bd465c985306829b8a3948c23d9aa7c8a50de4da8d2746d370668f1ac16ae45d3e47b354a930cea0de932a4b31f4852d55149c59952b722d171161f56ea50a6c30a67b35506a1a78b306f8da6e89061508c12856a6a93a5c9d55f1d4441fca72bd3a1844094d8e4251f4cd7d444874d53b4e5210de7b5cd6307d4de820e641a74f74d4481f05bca6134f08a5ca3b1f03a3db1611c8e87d7208acd47d563e9a210e6f2759810c242bd1f43863c26ee7b18e4a459ab74f2bd431d4ed4a26c53b1495087399338fabe3f85105a84a666f20d4b49c5b2ae9a896a852c841de9e354c72ae662848f81b1696abb0905e0731f30c75f2f3)))
(br 135
(br 106
(packet 7 8 17 0x1f4e50e618411952b988a823969a8903753e6a949fcc52de9699a169781c96b330375b8752f729a7ae661d2d418887f0514a63ab972cc43eabc218832d6621e447d2d4f3b8b15465661a3e0e46332a9444a8539)
(packet 9 9 21 0x29b1cb923ca09358e972ab0691950600153e675d52d7724cc12c52f2a66213c609952d112589e4ab5c95ead05e1195e03a09e7f4dcc6529b99e22c0c81b30d67c59568e9fc32abd2142d72b50379482ea834b4dd352b495021588215b6ba9a93a2dd5a4a9e4028ba5cad40ae6e0e541a5a66ab45e620d206e792d4f632d2d0b07e4bd1f3703e4a8f296a82b92629eddd66cd0899a96e8589eb42a6ca4ab47c31e4c0434d987672ac4dae4f33f8230fe7d57902c196e95d2d6a4d5b10c288ae44194fb6b1c5ca852109f2b62a5a15636c442ba3e97883c5b1c0fb4f9894f534a257423c9d9aa165bda54d5292b0b247adc10cd56d1956642ca59b0903e03a9bbce82a882dca53546c338295895a770292dcad564ea13c4a9527b31d1b4dd620feb1565415598a370fe26c1a95b294d4ab3a88f04f0f2024fe7b94afa68d2d1b4dd62514b6624ac1ab0caf0c298c743f85966a121fcab8ea043b9563e81dcfa8f2859a61ac5660bc06f2b196d29ea2e8f02cda68258ab69b88b2de620bd0696926790479463a1cd2b45e82a8aac2048b0b65b95e47ac63c8dc6a03cab0e4b14a49507b412ccc24267a968f661a854a0fe511943486998cdc5281d113852b662ab67814a74c707e619e4ab13623c1e8cf419429b17e3a6194582fd0ea22430a145a804a846e42952750f6811fe3a26c0e91eab2855e0fe20a14af1fca9558b35bb0e2da5e4e81fd265a9433110ac147d893a84d90ac1408cb1d5ca5a1ecb30798d9fcaf6195a3044ea6f114ca56e5))
(packet 9 9 22 0x8352d042880fb1de70914a8b8af85bb452b54ad484a930d1f1ca186af4be1684be42180fb06af21c94a56f923ae52e42cbb56749c2b5f2cf8586130ce51ca6390e069dcdc3186f218270f2a57c9ca2242cd1e5708f21e3ef300b11e4aabe66e510e0fe3aad24c578393951d99b3d7340e221bc52c74e57ea5645c2b5f21fc9b2bde7112e51f9686713b575152752e3e8dc7436bcd651e54d484f90a38fa060656e10e7f4d64ea2c7d3d52c07abcc724d734b5213e5e71102f1b59b174ac0def3afbf44aa3a4da568d96630572e5a08c55352b84aac668ab2572779866ca5353549326c08e52ab03f07eb752858d342d81096ed6c09fcaf4ad352b8b32071f2bd5618d452ad9e0d55194c741a85509e8393a0611d51142b749cb9355352b95662bcc5b8fed14c6962bc49cbcab0436795e4dcdc08cb32b4ae0eb359ba820824ecd45387ba5a836b1b8b34ec9acbd030ff2729c67544c71d0d60fe8fd853a9486962d370f617c5b2ad3740d35122bc06aab3f8bea2b1a8e95a548cf270835cac2a2c7d29087375cd6607ca90575c8579ba5a32e9d3dc9d0367bce2210caf12d84cac54817ac2b6a5a6894309a5a829bbcca330d1f129185110a29b1b4852b53124c775b53546d3715ecfa5c75f216406f27a087b29ccf07b40a9f4181c741a48fc75360571ed6f4b0aa1e76131c9c08c759f4d43fa24a32ad5e584034872bd3a4081b9a4812bd2d2d0a20cb2757cdc6761c4443851042812acaf99a5e01354b0e162ac2887f2a4fa3693694b0d1d33d2f50e0695a42f90f60874b07dae95a94cc6228185183d61a6297c4426cfb03485f29eb55cab5))))
(br 143
(br 130
(br 104
(packet 7 8 13 0x14b610273fd5e752a6ad9f284866a84a51f49bb085bca4eb4b1bc6087923e361e409f271b5986f03a5292a234ff1b2e49b3053761c3cb52de9a1b5825999a968b508966abb5b0e603d1e5390f773489ab34148875c96f4d08616d0f2fa9409b051abe8b511a11aa52656e59b35f215f5390eb53dbcca3)
(br 98
(packet 9 7 21 0xe1047d53bfc5493a2763ac3186525411bcb723559444a290a6c7989d525354787f5ba2ea1a4e4388f64986518590e25f0ca95d263a0cc87d7438c75352a4c36684daaca316c04d46630de791ec3d9861d49b79a1c399324e9561149b30ccd3cadc108d52ad523f93a4c8ea17d46a59928fa6a241e9560e690d865687a3a1f4b72ac4513c5f484a321d729a849037a5c3d1d4dc7b21d8623cb708f559a43ea042910cb51447521d9ab30ba0951b01159a9b2b476820b687b1ca790afa3a90e798510bd415483d4ea5ab5a6e3dade819e68f21cc930ca72867a07a9d05e18d4e03d8f2b3cec2a5067559361653d8e815a6de688a1e0443790941d04095031d43d6f28d1e3fc84c750f00f616384f157274cd0ec10a34394e0bc2554ed546c6ac3d8643c4a93d95a1e61a067f2d4a38498e074c10815469a9b4247130e3a3cd5112b1092b6350228a6e43a662f8faac98e53953414759af9)
(br 92
(packet 8 8 22 0x90bcce5a0a428b9da5a90e4aa123ea96a1a225198672db44d9ca87a3a42427d3e6695d244d89b72807aac8d21c6f57d4b43cfe11430bcca301db08be074469374917c6b1fd0f10dac55823439e57d5d55e1843cd0d1e10cab033669564e98c12e8288a421e906455b82726cab16e6305d378fa8f28d2720c29395534d2126185b4250607d56bda369d9da3e8319460748d2fd051e0bb4d06761638ea5a9e643a94348fe02672a1c7f2bea69465594b3d938349fc8f54b2a4e8890268f0864e91479c756e0fc3a80f3c9064a9fc8761acd034a4174b249c9b4083c82f47a6d4a908114e89d136e543a2e2150f0827513687618673787f4a86f50cc7010ad46fa081398637d052b3d4685d0694ea6c8ac1)
(packet 9 8 25 0x2ad0f3251d3cc8499a8e8d45b9868e9943a9f5673941a8596695e0cdca87986649e60d63ab301213546db446c755e2d58664a8684be4136a8a9a7d7ca8a0967cd0d0f848217f9922cc2a9517ca9b6d0c3450f6ff4258663a5440a1e0d2815280700ec943c10a22c329472a96af21ef1599aa9d852aac30b0c3f94b095f537235033c4f37c8f31929d8def91ec19686c30ff0f0ba7c87100784d0c6726f2e2b6089d24e61ad4c92acf14748db5a479e293abeb5aa6729568eddc28a223fcaf15640b541620a1c7d3189a9a9328795e61ad420a56a20871d729daa7a5630a922742893b1d84d343187d2363a9d93264be416655a1c40a86338be4dcb86d475091bd1ebd906c1043067ae9842da86a684f3097e82134478d42a8113e56e990f35bd846921c9b40992a54481929c8703da6561a8a82af082b89566490e4da8a8554c158453cca646cba0872bcb7a0c9cc31cd3206c22b244eb951714c552a47330d0f08af33c51dbbacc8d93a1c6c2218fe00545424c346ce5476ee06646abd0921cc31586502419c6c8f5151d234bec10252f8f15855e3c63a21c656185ba9612f911a4a90e152c961b55433d))))
(br 120
(packet 8 9 24 0x750fa568699ea6b111fe04a8d15aa1dd52a0a25596a59c3cff54d032c66af92842886f9a9511f55a07c3ea53035050fabcc43fa9ef91ad374ed3517298a961fc7cc0eea8961c814cd115a962c4a4ea2c742ad6d5c9851e67f15ab759856a55f23ca523aa4e15b1d106485e68e83f3ce6ea0a969ccc606ed0ad66cb48883fbcc3a8638dbfe623fc7fcc42689543d5e3cc3e84d88932ad2259a23e6295cf427a7281bb44ccb5f2d5)
(br 124
(packet 9 8 17 0x1030270cb1d308c381a12b50418ea06e54e43eb5453bfc46d036185543e12468af7f9e629a9ab030f40cff669829510620daa2a4ed35556094e52948d64a8681813acc1bdaa8d15209c9dc3d0957aac3fa2272b252f40cc14a8851031f54b1d11e81b94ff133618ab81b55433d0674b6ea4d42ba3cc72dc53aad9a26419d0952a6aab7699216e5094b0f14a12586c921e8d48430b1d3b3b5ca17c29a1d2d0b78199a21d4a16c81a1e7f21e525719226ca78ebfc3090e06b1d44aad6a0a28323c43c39952b744aac3998618dfea14bc72c3c82a5449427fa6e4ca5a5190eb514ec094a425565a8fa46b24f36acc443826cd49e3cca90867295e8ed2d6a11ad564a8605e6684f43ad421d3666afeb3ade51cdd5f8195b008994d555a37332cc8da5211ad54a67aaf09ea489b2dd32c73261e1f4818a953d92d53342166a3546aa1e62b5305fead06326c7f9a91b468491fc9b21c1861f2d5a9dad109b136438196b63c98c0c47bfc26a1cb315d1b2b2989fe84d05564c4469fe13cff236879bcd43184dbfd533fa6f1d5a82726c0f93d47556b713254a3cb546c1f59a84a3ab30c2c78ab9fc856694a23ede15e6e6abcc41935354fec3878852851d10ea52a54d2620c2a70c655c267a23d378e8ea3cbfce50c6505462cd0e0c629a554e1a8668794ac33cd92c5)
(packet 9 9 21 0x1851363264e0ce8783d50cf4408ab10a813fae58345cc92c63ab50ff418ff968a5878396141bd263a43abecd03dbfc9106a3fd56a5a0834804d256b574b63a0acab10e97acca50c2508455f6621b54b4bd6614a42428e29dcf42cc750364a1ec506d96814d34a58e8109fc96cc56a18b338790ea1abe4b42282161a6651cc592d528a0dc2ceb8d36a202144967514cd533d5a83c986b5021106ad9aa7a5babe6d12a2b495558695aacd9a2441f6dab90519982891f335584517c02f4b5681187ac2668fb815aa2e21c2f8dc3ea3c5a98d954bd2945d0f00ed2e4e54b0d9284cc5aa262c33cd3b4d4478512e6e2909aa66a6a8d09a7989ad05fe848a74263a8d863262c485328acd9a5caac349e666804281a8a671d43c1b986a5accc121cf33367a0dc13cff0f2b662b52c22acc647810a3b3d1545695628cab3191e89a68a90072825f9e91255e044e54e54a3d1757cad9888711248c6c8f474ab59b258a2cc4aa6a1e5670f68c444c98659ab69696a3da564c4af02f85d46dc69b3331eb362c7f15b3e8d50ff4f505422e53d5a8da9a982a491af38e8a753426d425cd04448fec98187126c3483eadc8f46a8228ca0a6ac34756a1ec49d86871fd0f57c8f64a2f3126e2b51a065171f49b05e93cc56a23a4ea44084fe43b0c7543d5123d9263b1622e506d0860fc43999674525410e530312a15d458ea7229416d8298c7521818510b6b92844a93326ec32b84d055610c0f6cdd2d5aaf043a5ae4a330ccd47456c9cb115ae59bc9d4545d835ad7f5d535354cd194a356652305310a34b8ec0c4a4aba089b50e8a354a4a6cb78ec256a07c076c2ab45d1d969a2ed))))
(packet 8 8 18 0x9728ab0c242266a052b4d5e1e54e5a42c4da37632ce6a18d379690297c3cf3584a7515f202ca366b0f26a24e168dca52d78b342062e42c1682ac5d1ba7cb54258caf0eb371121f28f41bfd6d2de1e53bf5210c60bf2785a2eed08f43c0ccbf275290f085d854547aa696a9447a552710b3ead61278a3623ca103e10d4d115216783da954e4da6eaea1eb57f88122eff43d1b10a01ca725c7fa78fd87827938a6b305942c3cacc83a791b879fa29a4eb73cd9a24c2f94354887a86594db3c0d51a669523fadc5b0de2dc42a354a06317a348342d52b2aba798f28f05b0d285a150620c1980732a4c752dd3d54acd7205b1b12a172b38daae9d8f40e94a25c12f293e9fb615b49b1bed246c319bdf25c9826790b45e9a369d55f05))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck3 : ClosedState 218 (0x2000000000000000000000008003020000000000000000000000000, 0x824828000000000000000000000000000) :=
(br 128
(br 106
(br 120
(packet 7 6 12 0xf34d40e4815b862ad12d6f212747f1f5371d0de0de1c5e71d4babd0f10e46e864da3a43d5eff11b4488d98e624b87b578630c71d4144b94f82a3a4da756e41b0c31a6217c898f80c55a9b8e8c387ac24288923f490be25e6681a5e8fc74235124bc156d2ad6ecd)
(br 100
(packet 8 8 20 0x1a48f0da7f0f64750945946610fa9701e53a970b287848a708a50bf43092e878e6c55cc6540d4a7caac1f8f32428ba3ac54b90e14dfe8fa0651ab403a3e308ff2887d1ce42c58eaa4af635a3a7e8b2b781f11afd07746884a3b7959d114347e91a86d3569999cc3881d2b68a90bcd054b8072beb19cc1e8112b94e3523e2e87ac610cfab2a36ca93a14ad28d0429a8455bc6a47a368ea56fd5285951820d04074fa4b8a6378e33328d0529cf347c617cabc022773f47e2f82f0f67f1124bcfe610be45dfa971ad4e2347352d1d03e444e200511484fa86a128e942970c6a19dd3d8b8638eaca25ad2b99fe35a3e30a5ea528c50be55e0743f81906c3)
(packet 9 7 21 0x134a55793ba7c74529254c5f288a671b58430c2439a129886d2de9e146c52dc09ccc994951e1ac2ca66a557c5c208454251d2ba45c9b4e93246d353144836abdf210ca340c26cb72c8db1d27281cd59546cb93e48552846a94f966c7c1e517398734c43198b355580e64ac51163e53345d2ead0173e51739906b762d1f3f44bcab23d8a4cc2181f41c5d6e49cec3183bd8d8a20420e9b175bc254a7f96b2234100e1fd4b4d5333b12ea791f14a8dd3d3d9dccd5e1cc8d1427f11e10a07d071752add8b47caf5c82102f9eabc3086f7ca5e0dc05a254f1e437b3b3d4950d1ed2b998f941b365cadc84a22fd62cff6683fadcaf14a45a84794949302f5792e4240bd5ef9444a21b97297ccc848cd14a1fca34f5cd1f579734b61c3c1f4438270569b469564bcecc34f52b5787121a4ee666191b451fd39494f61c52e1549bb982351abc0caac8321489a6ab60cc87a3e2cadcff0fa0528d04e87a2e97a6abd2547444aad5324c8531ca320d3a05e09a9761adc5b846d7c0be374530d5ef9508970c21348b4b9f20def925d4ec33fd8a1ec87a5c2ca3455585111c51d20cab2859a26c308bc1194655a1c45031c489ba1adaafa1e3ed357305)))
(br 130
(br 102
(packet 9 7 23 0x1765696a7443c6b3ce668ea5653a3cd1029c3ca95b823d3a54ccd2b584f3284d14752f5b0a29981f1c49b2355e2cc5d0f4ed1b47c8d5b98e49aa69ca56b8a3a4195603a3ea349703a0bc618dadc4e9394492ec3475251268cb1c9b2ad524441b87d41cac46a2e8c80b11a7347a5d8b4d0b621e3e4786d5355e1ac408d71f23c6321556a988f2355223dfeb78af3fc8f2851b1dd53458c72ac2e8b263538a94981b886beccc938790619411a3e25caf54a7446a5aff6549b515861cc3991942adcaf58423d6f1b604f324d2568a94468321f53a438d23b9161743501e40c740e91e4d93a8d5f48554c7716c9321e9ab90d2a1aa614e3c517a0d2c349a241ac7435eca192811bc51d968f610b170fe1cd8720eef1f0665ba1b0f5cc1b81f14502af01ef124e56b30f34ad6e06347912b78d8598783d05a855863e4acd1598d2a9a764ac38ad6aba720bca58dae23d9e64ba874f0491943b1d1573b30d521bc2e8ab46d356122c9726c55a1f3908f9bd0217c07d4d1a52c74c362a1af9)
(br 127
(packet 8 9 19 0x3301219c7d0f03e619562ac4c9867d2e69a8908a28d3261b051d0fe0cc712a55e23d114e4c302d2754e0849d5784511ea924c9b2ad7238d351205e54c5c2f46672a1ab63ca5a3ea3a478fe438b655ae59e0846d28c0fac608e18eef5d579466909da1946b9a4250c5c4994346d1f57b0c21b451d60a34349214752d458fa29d710037303e4cbcd6328c7d5792b0073cd8ea72655b20d2d58d560fa8da988d136996085d2569e91621c07a9a8f24d828d68833019d0e6a68a42af6188909d41855579564c8f62fa3c0bcaf46956cf31d52a50114655f20c9b548a31f44195699284335c56946418d8e30a9cc3528a30f24d477114e630a6582c5)
(br 97
(packet 8 7 18 0x1f2dc7311a16d8b4e81e837218ef45474a1a3a928be96af10e1e2973987b5142e5193cd3cde1bc2396e1bd155f3306e688473054a5194208aa6a34a18684503946b04b3295721127f549925386507f4f4749b14d8124aaf1fc652d866239065296ec09cc41883a7aa4a34e87f7cc7c8f8b99980f3c4b917333a7c3d6506d6081ca7a9cb051a0f4b3628ce6487f539e20f47929c3c96eb33046528d2d4748b14cc54e9520bd3d305a20020daa11f5212cce60d4ee0d9a251a3aaf29c9319d4b1b)
(packet 9 8 21 0x9d5311a2f81663e8745d1e4bb042f8179a417c5d1e18d4eb98c1438ea648aa79aa24d88b0be7d7c88fbeb14891061ce3e87a36218610871bc4adc3982d3e4ea6083d23645d1f999e6a1add4a4d48da5647d1b3586ea5b1eb8ad6b784d8b943774e8358c82fa941582d035f252a848f5bc068fa990212a81d1848b1f54b4d66432c45651461d2498cc21dc0ea84e6bdaa20752e128994ce96c591eb79e606f331563e52b051a788710794e8972dd4a274a51169b4113a2754a0cc23a7412d4a0bcbe368c637d056526d0d1c69a29e5508a156578960a34c90d6a28258a78fccd7358d6723d3d08b2b3cd1a23443cb53d52b0668be57d9dabc3c42f82f274c52ad1f33a78c114683017a34c2538deab04f4b0b2f18fae66784b87b085537b19e0a63691e22ccd824e9528d5788dadcc714599825cce2eab91b236b70b6ab29c931b417b1c511de9e8f09a1ae8a242971a836aae4aaf0b20228d496960fc1cd3b54a9642985563daae515071f66492a5a55a8a4b9e6a9b3c3684d9ea9aa2b054b1d0fa07c3cadd3a1143f89d47aa49b2ad1ab98b71522d81aabc9d22819c6a47aa49326c9d95a34e5a68610fa69116a101947536194fa45adc518692d94220d163e91a8f0fa8721e0bcd203a23c87484b234a142ea42a91446524d1ad152819a33413440e4458f95f1d5988527449c7401a6f62d4c555bd0f2bc4981aabc8a142af23e2e8d0212ca956500d24c43a6d1ad16084d1f42c9531d07a48539a784506e3383754b4656232bb95e17cad218b93687a359eb9))))
(br 98
(packet 9 8 20 0x30c4410e568ba5c3fa2e95acc2531d6b4e453284f91095192ea513952e4a15292a963a8dade84c7c36a568f8732a63aff0da23488acca525d334784311eb31666d2154918d1b20d098fae61cdfe378ff445f2cd11a2b63a47479adcb9494c34bd2152847945484df4f08f888814863a0d8aea48f2598408f753a6a8272a732f28ac6a432b4b86f0ea08a47ccd2e4751b5295ab9ad629d3d6f03e3780763a46985e69ac7c3789952bfd572d19a23f4508d2a51ea2b34a2ae4c746cc188a6a12c10d064b62e99bf5114b847a3582d1b174f0a75169a9aa5a99c7d731a44084d236a663cbe3a1e431a0cad08746b05fe082509825c9fe7584a4215c66a6a872dc20e9aa0a6a6196e25e5e3f19a9a8838e8c34853511a5bae42aa82c75969e9797c979469a81f0517ea053556cb347d533063a05ea71072528c554d69a8f46c08a1161253cae3a0866a5cabe36a3690a5a08586ff52c644685723cbe1bccd4252e13292cd54a1b5fec290a7e82bbfc92a77112621bca514b094ee6a7fd8d061e44ca229acbc2f8a6264de8d3f44bd06661e447d2d2b45c4b2150d1fc3ea04e55988886f9aa1a52cc401e6aff2cc7d335f203ea505f1b08d5c8798d9fc0f50da5a5cff61c3c264871fa98aac2290e3eacc65464698486110e01f274e697978fc7e8ae3997d572670f1e625d56598e60222084151d3d2b465528f52a22408730faa70a73f8ab39822a647d29d533121af945c0469a5389d0fa36a3e5aa543dfe194a30824ea5c2f87f0174f989f24b9faa70391e4534cacc0e9210fa9d4ba9586c9)
(br 114
(packet 7 8 17 0x610ee88a76af26c8881ea851f5290d0c29d90d446974557cb48691b62d1f52822b161f6df114d44ea66b72a6360f34d63b228fb16969667ea96630f2220e456c46eeb2a82b9a424b96692c65030f21bc2cc6c1ce2211b3552d16324bc118a93fc6d0d87b0c5b8b75081e92f30d6f0f4662eb9)
(br 102
(packet 8 8 21 0xf39cd6c0cd2e8510a2156611eb34091a010a3d2e759692f0d22cd1441c95495c4a92863286aae4bd251124688506a8d5088b56a36a0987514ba7697a1a8d87598afac9892338598faa2419561a57f598654cd5ab778c740355999a5e2b333ad81b9172d26617d3396d14ea081c5c3c4eaac65929ff110294785708aa7329423b88f4db064baa6194af7eaa20bc6584aca41ac2a68ff12e10c7422ee692d34552b4d196945157254bc23d56b0aa68d91d7f92e1a68ad287e81a668fd042aa8a234234b2ab8ba5e0ce36c1b12b082c952af10e830b2ab1e5fe01d8f9658f4d8c81948f8badc2cd6e29f1b92a5b411020b5252c95b4d11208ab3aca9ea68b2b392e9dbf51f26c8387a941768a5295a1bc3791147ccb415583730d0d0f29ea142ce5aa55e4894461ef9)
(br 126
(packet 8 8 19 0x6904557a341dca157a742d8295983b9155ea526c205662bd564ac95a8a146234f57d2ec685583728a97a7c754a31b169ca4ab799f2d11a515af8e95399911af85906f41534a2a9b0904babd4f528a52c982b4d14ab2d88aa696667c753d00ed0d5ec31c62eb78758dc644ac57adec34ed4a0c386abd3103d164a1097b798e458491661a966a0c38bcd6230f045d6f46cd51d11a4e81d25699bccea0e51b23aa0cec51dbc7b39d14b35781725c3f8f6134559d52e42a76124acf311a8ca820e6650673294295d06121b6763e99e54c5c95c6d530e625cab00e8cd3d1e0dc07b034546d5e1269dc5d9f1d5287301f35ccd0f46c0829757a1e9d0e60e69757a1e3e952a52cc835cd86c9)
(packet 9 9 24 0xb9ff751667fa14546eaa2a1201c039531f2bd6f4d0b65796e15d458fc9430854a5cab328ee28497c4805aa45169eb3a5e9b2d06d1f34503a42cd51a134599565d2155228a1232b242aa56a2a6a4ae4aa689584592a9b4f95b1ea7969c7c9542158eeceb0e4692ea8ae6b5d2c6728c1795f333262e23432a9e10aa9a6d4c08902c710d6b2be5e15d2f1e73525f5118caf19479d15418f840a3eb8a568ba7b4d14ea89160812dd2d2d5081d23e9ac5ca7558ca41ac6f37fc644ce1e2dd195957257a5e5089b9a90a9da364453b7c94e819037891b19ea53fc3d916a282ae6af9b5812a346495697529724996667cb414a92ccd4208a63a8aa108eb328cc95cd338b8255e54d5247528cb32bca13252d8f83754b1eb2835978e201295d741162e8fd2d2d7f945295731908362cfa24b1f4492598b0e3284de052e48966f18eab43c8af7882a92f2d262f121c8b1951740ca34f53b3043c497579828d9a8532e697889722bcb72152b2e4b346cab47e3a0aaaf0fe8192f4308a5585500e972c94281a3e3298251cd5921bc3692eaf3fc45dac39b451b47c7c9339a88d42ad24ea4a30a422da3e8d926b5c3c14d5ef140d532ccb90ea1d40ca3f511bc744c8374766a28d3506a3a8ee7902298473a2bfd1d46b255b0d)))))))
(br 134
(br 103
(br 100
(packet 8 7 18 0x298ca60962438fa40d2700e7d5ac251a43a34698b85949e127ca0a1bc73458f68ea162885120610743a2a429e8fe4652750d0ea35a8953ea1eff46cf13941692e0ee551328b9cc6328d3a0e33b2641c62e8ecd41b92e1e47ed7d1928d3788943454855a05e970c628e2e99a8410e4e994448ba74b3485ca0ca3b947534ce1214c0b90ea30194c80ca648d1c4c35d06516ebe55a6ea1c9d0522c4096649d325593af106a299f42490b94a5d6aaf)
(br 114
(packet 7 7 17 0x94a221147d01e41ade3a9b1bd33468452353a5692e45a5a2348b4cc518c71d509661d421a761fe4e952ad33274a325d6a235270df370652aa3b194949d0de9b2cc7f768209a47d02db0c9d32af5ad1b14503)
(br 86
(packet 8 7 17 0x234418278de9399a6cff0ea28a8ea4f65998579628ea6c57a3b29928f946ad67fa849284149420d155e0e7177fa36ae8373ea5e5ccb40e51a1f21bd463a9d8ca9accc994d89906e9dccd5e20c4aa652b7f9670f12e9496246a3a2c529474de1a4a6d15355bca1474978bc64288515152b4753608a57a6d1d508970eb1d49cb98cbb5030e6042734e803843959d52e03546b09321271943dfe1f40fa6e8794c2c80f6bc7b4b9cc3bd0d0b032a35355e8da061d492c3d722532759b4406e5508e4290c22afe438289bc42a1c7d9ba5aa30deab56dfe23425cb5370b343853233454ecc35d01eb18533d8d7273e51d04685a5d5e10c10e32932351d2750342d72b5)
(packet 9 8 23 0x59c3c0b966969f44270a10d0f4cc734991d518854142991ea1a740ca656e9b08d41a1c95086424b251bfc37a28351b334a88392b36858a25085127a422f9329a946284ab08d8c9428307f0b69d41cac4dc3d7b7f83e823ced4d87a761226cab0e699c3e3a819251f5e2b146c8b87a03339305fa03c29a843181d4d42cce4eb2d2662ce724ba430f0539ca1e8ea4246c1443d1d06ea1e064af121d3a4ec3b8a13f686968530fea14ee56752667fc3d7f4a8d645c078fa0a41cab2a178a331d7683fa1e1152e3b8f616de2ae946b7a42b0a7a88a9a7690e3ea8a9d68abc15a7214c2b8fa45ac48d21e6e1dc3e91c369072587803cb78ea2325595274f55942c8d345e220d0f25a22e324cd2587af2348960bd175590f42a0678ac48bc45694a8af0628ea4ea10eb190754a91a0ad2f9587726c5baa231c963a38a32b2bc5da0d2ff0d218c79578ff2b43c8b829bc4ea348ff0774991f2b2c834a2d3657a742867245dfe1363a35a0655a329385b4191e43ce6438fe8d08d2767206a6093b2b93bb43fd1ad109f1182ae40860b49d34a4dfe0c641a34274fe8ca4e930d23aa4eb3345094b45f5c9629a9325b92e14c6323214de2938f64b9d55e0835b87f7f9f44692eaf155353c51b2e5058793d4643ea4cb343d032564ce1e9ba4e76a2e0f6332920608c0e829926755091a4ecad035c83aa8d5e5b96284a1e638e90eb5))))
(br 124
(br 127
(packet 7 7 20 0x187392b428986122a7b5cdc288ad5395d4265aab03ecae8a13c3fcae5a18c26d0aa6b56932855161c7d16caf4b58f959fc3b98ab1a1d6b57e96b50911855d499360ee49c255624d6a6a9169e963568d15787fb5b169c81096a7f61c3c1e9165388f14e18e963d08d5a9868630c53cadfa5582714e88c7d2b1ccad55d4943d8a2d61623e3ac9)
(br 135
(packet 8 8 18 0x4cd2f3f49503e68a667e92a9dcad2d4e45ab141c95b60e66af1166088309b3e927335681f50649a6d6a2d58a59c74498175bd35508930372a9fc972bc7d5452a25d2b0974d95f4b3241f2851f5bd2d4ed6a63859e6d6f628478e72b2d4b72bdab091226284310a995b881578d50867887b3ba7a6f0ea25e7998a655a4ac6d2caca7e9d438a158b06aad47c652dd620663611e854d6b24e60a06e1352b4b59856c6c3f98a1341b9367f2bcef4b0962c48a8fced6a214fd0a22652f58cd5990f56d19484adc9dc1425936b568b34389fa2dd3668828c75292121471e4dd3459bf57924d6b136b13c42b98ab55de9633636c3)
(packet 9 8 22 0x4ac3f93324d8b97843af9a2b7a6c8e89350c632ce5e17ede45ae258ebecd55d1b0459596631abc57a3eb1a1c4db0c2b99a57827b349b2bc1e1231d18a1c44cb163ecd0dca325d2b28898906cd2bc6328daa498ad10eb8a7207c51a3c978ea6c1d51b47d1d37b0cb33f403d5a01a4ee568e9d4fab792247956b8a72186436aabd424ec1659a47e3a958434ba6c10c6b3e843598c651abc4bb0c8323e9da628da1d6b3712e1963697a3e6887542c4aaad9a94ace0b25986f534ec1d50966c7e561cc08a37714ac3887357a5e22cb5acb344dcc55b2d006e052d5787166ab62891a4184cc7c55e8a235534ccdeaf9585aa041853657a8440986c122c938ec140656a1bd39928a101eb72b45b88fcd66e9b8e80791a18c6f2b4e41a32b3985693668a4546058e2ae89e47cec2595a1c44a0595a95b513ec74b75780dd8548a3aed618af09e4cd1d5ba443a893076bea7328393e84555ae685932c4adab125447d7948acc45a0c37a5a8eb0c95c144d895042af4bc9995ad44aaca57966419265aab418cc32dd45488815a86f47d3d2d55ab2906d166bc4072ad0f18fa5a95cd446e66fd1850523d2f04a25cfa2c84b9f56b454755e0c31f23b3507350b148b4c4fd5fca7849110da84865314959ec7d0b01e1a54532c6c935cd86c9)))
(br 96
(br 100
(packet 8 7 26 0x36a161153a254871fe4e911fa08422d7d0f9a87f0ab274654d1bd0f00e1ba76878ab35095831ac5340c8747d2a49c9da1d6a30c25052b4126c6145561a48d4651d2c457185033f50b4bc5f4dcad08d43ad443518f687bfc2aaee509119a82d21c7f91aa125c3ca3ea1cd55a1114e6671710c631cd4251ae288a9a3b81d48b423fa1e4ba428d0c61166649c9125e5288a427d13c592cdca2660a58a120b4038d643a2e3ba640744d4b90e710c24bab43094c17d667d2c4595aabc5a8a317e3e0a31907d254e3293f54549d0b50ca12752e25424c6b4aacc46897a1aa68da4eb526412686a342cfe7f83710e05f290752e1ec1a9dd3258a66908b235ad4368433b81d49c913882ac9d1d444fac48b243a1ee54141ba855ec3)
(packet 9 8 20 0x31cd4ed2e42acaf31c7406e3a830de16c13c6f5c9ff71438532355ead26401ec316e3e4bd2e0e32918d6f1bc534449b4cd2b2ad3b57b942b83f939fe23f1d49cffc284d9bcff4984530c61c7494a6437a5210eaf56a561f447a163a0261681887989724c8872bc47d45494c5caed3f54204961cbc0bc05bfd1a858270b662c7dca8724e256863e91a069599468756a5658869234372c63a49d294c956af5acdc1e5510bf635681858b390be7fca50230c798b90e4892628ab417a0d6d1248f0913455a344c32be8a3fe629ead647cd51a20a121069503ab530d092b56211b1721220440a462ec506e4bad56d5963a156552529c9564bcab46c74107512a96522e8fd468a07e6228a3a5584947a0711484b35854972c6416b2fa58834ed6fb1a664b91f5789b13a1fd36a695e3ea642156a7e93ab1644d1164c747e1217d721dc34935848fa9b04f5595e4bab48caa20728d464a155d631ecb3a592ee506e2070a31c4791a918bb15210be11431a0e9618d5e5352e50a36b58e8a112a47c5c2290ab54dcad7f830814ac51d4191b4b085c5a6e06fa6ca56a9700e25cfaaf61c3c5184f4985180ad26695a9a2597f841aca93136c2c7449a349542c8e80f12a46c5d259ca52768594ea3c85a3a1bd1ac706f43d2645445724b95711d46c3d5e1bc8f95f1d07a1fd3d8ec3d03444d1585436186323d0e21c085421256a19401e6147cce2e26c21a9a4dcc645d1f455b68687abc791440b53651887aad0a4a94276ae441a3e08d4624e5cd19a5a3e8d1bd5e2c93613c4aabd6a878955cb0dcb05))
(br 89
(br 100
(packet 8 8 20 0x29d8a0a4870fa46ce52f82f9fd2f57ed6a70ef1793a441ba4e13c7f438aa3fcbd1f2d4ab11c2ac3c2321f2b5fc9928d2a4bc03d2f45d1e538fe91056875fcb54851d629fb09414ad0634c95a0f243d4d2f2427b42d1b4447f1f56a07e97a16990ae11c18c2cd612502751328ba868a45d2f1fd194d6128e91e0cd22af0c6328e24b8750aa0b4873aa1e654887521e1c4d67f25d2a01d0d67b21ccaaf09295145210fa136da975a80eabd0f7e9430927f21c5f43c368249032f26a5d0b6288725d42c3)
(br 104
(packet 7 7 17 0x8b351020850b2455a0fa408fa733a922af29c972166ea11112455a76c64b9102066264c3a5a73354e95b0f0fe1060a30f4ca766af141415e4e01f0524e5687ad42d44e92e04a9723c9d24539b49d6521d401a514b93aad889421030f0f249a3cb7589e224c8312f0f8294ecd)
(packet 9 8 20 0x28a6e78837b5897106c5062dce970f8b80f01ef12dc0852947e971928c815ec7d545da858e510f1f09d8fa5e12a55c7d2fb5a9c8cc5ca193a442790647d1d3143a8ca2154262a4632968a8cd44787702558a543dada9a8ea4ca757d132c547ce74b8790f094142a8394960a7892b12e1ea9abe22a6e06b2904743c5c1bc947d4dcf14a881445050feab1e58a11cbe2631d7288321c1d5468284f55a3d2f0d27f083a2a3af17684f0812f8819387e51aae8590e7f5aae43e829375a9e24b8f242ced56b1eab91e3d9fa25d2b12e914093522e21cace54e450922634c8b5035ab4ca4894f1114e9cc14074f47b25625d228108a21d6a2b43db26a9d647d4ae5a18d2b14294b960a51922245e24be96999381bcd61206c4ba661e2d425a169d244b923e3aaf09750876a855e3f82fd8519414209fa971198fa0c0cde24b9275086a28a467203c3f0a220d8b190718fc151b0f6f18e8970a697823a5e327520d6a4dc45d2e3f8755b8972658a17dfa929e20f73d828b7acb26afa6b4b878412e51943c1749a1d50f4ea5c1952e0cb113b52a1249ec7d3a02d32abc971c532c4ad5cac304ac3c912d487a3293afe2895a9b96a254438a2612e491989d6520d4834649a8454e63317042a742527495512bd8942c3f92eb515e2ba03d726955bc441a863a18c10f1f5e4d28b9869120d251568bab4491d462cbc108af25d5ab58884b4f22567f49c3c28aee24e4e1ba2e3993a9aaac5342d430ca1963a85a6af103d87a843dab5620fa94a5c258fab0823ac2f161a2e88a741c8f68f5448706e8ca8438a9e0acd)))
(br 152
(br 100
(packet 7 8 17 0x5f2c47f0594e9aa0cc0ca549d4b8371d4d51b56203a7100f270da3fa1d6a11f170661e4da911cd8b090de1c55658c75492b40b8be0326aad41a56197a4f0314d4e0de96ced2742d034bd461e50355a1eff0a60de4d234fe5f0ee24a52971ac0dc5317a75491f417a44b14ccf15382793d3d9fc389191dcf69742d3710f49cfe1dd6d4652e8e83ea4a169bca56a968dac3)
(packet 9 9 22 0x349b23ca7063379fe93a6646a3aab0de0e69129d42971aa4b83caac6faf8790538bb5488aadfe99cb4254921ca63cbc8f3fc6d334fd1e58a11e53a3ac5122b2a528ea856e19b113b51d06f62a5d568483f1bd1107515dda8e9fe628d29791a8f34411162a35361452f072ed4a5429697d7290838b1c639160dcda9511a0cc8311a5f479d5214756246d170c58e8a324d434d8932859a909ca5ccbc438250429a944ab5382f4a62eb9887245a290a16ff56c641f445922ad157354c8254d44ea772f8e92a47492a3ab731c7d4ac9523ab292a9582aa451d4acbeb95242289506a378b72f92e4a9269b2e65ead76a5af105f6a91a3d85f4cec60bf2945dca3f8a6d2cf12349709325d9a4d9d49aa323d86f52c7b31822c650394c742482ba5d262980d40c1466f53d8d2b14c994dab414e968cb943c81f1264f2fae65e03788ab51d09e93a1c159628e94340c8b568130a20425915c23a75265c91a14d4ead9572b3f90e6ad2c4c9a33730d2d7fad493b985f5c92299836a764ace828ca55ac58c27fa329c98a1ec932ac0feb52b5272f2663680b4feb52e4712b5265fc36a0d6f1d3a80786699a6c38a5c34adc16a9a94ad43c92eab62d327e83accc2f96e4b839479322d66a29a6c1ea3a266e6ff62d1b3f4b946a5a034fd4d55b11ebb81128ccd2f4ac388ea929253fdfa1d53525f2546d3b4b4fe5ba668e9b44d8499de9646827569725f4842787d17c0f55fa599aa8a4cfeb525e7ecdd6203eb72ee3697725cbe073690f692ad4f12448d25ecf4b04f1b4dd860bc0c2a195ac439a56ab25c3da561b506b70be4b8373b9352de52b526a106b794ab40452e5bb0dab0f))
(br 75
(br 166
(packet 8 8 15 0x324028ad789932f07a4596a09af19784bd4ec52b5231d0ae6a8995b84305738b2443d3643ca56a768c268c248292b082d51aa2b9f4952b4de0f499c3c2c84a8ba669d0821dc37c26a699b248746430a4e1640ea2e4ccacf2ad0fa8ca0ad139abc2be964d8478c86102299c3c0de7ba5a6e8cca56a53817b544249a949dd190b212c6f6284d0fa3345ece2f9ddaaa71023e802271b0b549ab505e9d14e9520d920de8eb540764f21445198284109e07c8d3bb250f245e2275a2c3)
(packet 9 8 23 0xc93c410c56bc6fe64cbc56a1e0b2a13151e14407d3d50cbd371d25e2d652314b51f4fd4d4a164a928c9da075949c63a1221e58aab2dc0d4fab53b4fd6ac2452c8ec2e5243d333249903a7686184a3a82ab2390969b9a21be66274e5a984ec9b16389fab7a12879947b5fd171e287a2e0d1c7c9d094bd2947517c4cace6af25eb08734786f01d408755696e7320d5d1fc9329d61466521a5894a63a314af00d97ab56329d331f51d88803d851106bb0a5699828732bde21330b0a256a4c835a8750a21fe4e87ca421c4439c5c08f1956cbc8b1b4a73c53311e87c15a203a389427313222eb222e52ad21e43d5ab71fd2729c9305228ad5aacd0eaa9abe87927288a30d359072488712d4953b882c93950f1aa7283d0e2a1cf49b4654e1f4e54749b5ab362b9064261e510af8ea7248bb6521e33543c48bb451415a2c3079848fd8791e06c229bc206670f23c26a5e0eec92649b51a9d8a13c7f25e394c54886f54c8347c74379320cc2884b37ccce608d06cd4856e07d394bc55a6afd0de478e5475da05f093b41fa3c098f68b1bd675fc871dc4b42ea60666aa8499326667357810e66af43c4c9e2938591da3b9164a8d2aca2eaf43c1a8cb2f394e641946795681f5150933487bc44da8c3fa0d6a1bd270af95d4c47a0d3315b2f28d094150f688750fee54746acbc99016be866b987c3af1415114867a01e32bc9ca398ea0267b96b36c28be85a3ac90324765e99c5c39b120270b45ede378fefd14e234ed44672d120d875b))
(packet 8 9 17 0x16e56c7cff23c2466a8e8512aa1637a3420d2f5895a92a6a7f95e08410944499e6662b656a4a430f0811e53a1bcaa818ea571f0aaff5bc8f22d4e5641e9f43ca755e49a32419a30506a4681f1868e96c7908eb729d3a0d447a756263a322c8214bd270a6af5253d4e4473448742c8324d5af108d6183ba3c7f3c51d4ad6221d5a1e2829cb5d07349caa07e87334e4165ca4ea4e8cb0d090da154733e8b2a5a520cd5a09e72438ea2b91e8eb555ec90111dc6f4254e0be56bfd0e1fc1c8b207c0fc0ce23090a78ab63b8c641c742fa5e1656ba1bfced4d9450bec90e20bc2f90e719e8184b23ad2d434d8c6359fc469023eac210ce543d36b71dd8618623eae9c46150cd1464b78707718d3303e6f6495b5f0662981791a9d389a20bd2f46419b96de7695a99d2c0946f0f42d5eb5)))))))
(via 0x2000000000000000000000008003020000000000000000000000000 0x4924828000000000000000000000000000 ck2)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck4 : ClosedState 218 (0x2000000000000000000000000003028000000000000000000000000, 0x82cc28000000000000000000000000000) :=
(br 114
(br 121
(packet 9 8 24 0x37dbc47bf4ab0362840daacfe5be5e9ba2e98c8c4792748e9e2bcab88cb4b90b647832a34b993c14425724b832a4c1c82f30d3d674c449cbc673552142516c995608cb6d595e47a6f0f09d5c95a215261d4731f4e1264f20f41592a9d07384b1521214a74dc1452d4fa82e13e4ad558234dc5052b0c63e9063a4cc8d310651121066f1d8787348c214835b7eb840f2b43eb5484be5432511d245421129106d84922a1212c511d5622c8b829cce1e91568f6978974254e9c81911b4304a2c94e1a686ad1028286d8ea5a568a64894ea116c8f57844a1281415722dc9f11efd055c24a7a7c9c1da6a26ea14a5fb17454ad1ec57cbc0e726478434ce6a1248f08120a84b98ec3c9396d4a0048c2892861ea523a0843986187a854aaf04555411a846152ab5aa4752301b17d56c10ba124daaec2424c25650db6f664811e45b555374b52f23c8b24d25508419b572888b92ac08d1b55608a524cba27c258be44aacb75752d09a8d18d092458b0f70c642240ea2243a341ce12c511d5f1fd561324e81d00e8aa4f3387a444e9194ba628e8918aacea2acb094e56e0a71d608f6978a1099a351360912a6c3c608b687c143dc45392dd5e1843a8778ec3c8785f24caf27e4e9ac1572e9)
(br 124
(packet 8 7 17 0x4d85b1c3370738fa6d5e60a848d25cad23e04e6f5694e14d5e4882799a16978257082ba2c15916a125c2b80104a80abf276f91809e3e10d1f57a860a4988d2de4863e97a3692a84118c615d0ead5f86d31413afcaf55c4c14532284af0a170a647d2951b505099987726210e6e02657594e290a84434b956909aac7a52ad204af45422cfac516d1f09e9b8982d98c568111869a9b13212e9956abb1303d0e6ab1ec6e9a6d5085d52ab247aaa8991b3e892348f641b86030f)
(br 126
(packet 8 9 19 0x25c86cdc3eaee109918bfbd8aede85a4a11e37d3cbb870da6caa70729d8fb6f13cab46d2342e6f1310e10d461a55a53a322b42181ac6646a150ca71ad4a198e62850908621d465395b4f3781f21c07a02a505eb729d1e5583a51951dbc02e3280946a184391a9a869d33905e35c9c52a2c2b9cd2957834a1a931420ac9389a1c3589eaf0cd251cd4b03a24d1d23542e15fc5c14ca15b88d2b6260bc2ba3aa1399291f43a82f2aca102f92c8e3b5b11b6f4354d4051142c4ea1615c506de2f5597f094d90b29a735788b127490550f32945a2f1915a1174d52d35504ad57e4601d358ba3642ada8cc0457c2d4a0bc7705eab2bc6544d1a10d3e20893a0b22c3a3642a0205b0949448ca63eafc80b06b72bc8b2b87308689d3cb682a16a10f6a090b3992689a943295e52b05c30f)
(packet 9 9 29 0xd32306150ada25c1ee3eb72ae130f12f135147f28c9506a4eabd151024744f88b1fca2a191a2ab9079235365091e5589b458de1a5195b4879728b89847cad3799a265588ab48b68ab060de6a1a89ebeb1620abeb0ae631abc2895e9aae4978ba8aa98fec11461be5e1b497466120b70548d2d4550924684884c8d432f898af2fc11623191647d46c6f4542e6332f09722a6351532164b6a9aa125d4a49a5e4797e88d0422a830b5ac31a824cc2d92f458596e41a2a91a330505f2bd6e0d210d6f4f57d3347cbf91a0a858a1c4e32b58aba5a4ad58b9054cd354952d14a0874d06aa50ae10d6e97918335248b9ce66b497e8da33090859aa0b1314a9ad2d151265b86152d335069a8dcc445a12898af424e218439a5cab0334ec256e8cb543189d3ac443e9424b835256b739a668ba32629264ec2e1e2fc4094e5fcbc26ca55080e8731ea1aaba646f57c2c4795e5f8975744b94b052fe822be1697a33172ac0f52e10b235581689742c3409c39c24ae218ea8b9b41f5544d5fb0e8c95e448973ea160cd9721533132ab0c6af44d3a05da68d297c8d1b1cd2b23c0fc1906fc195d35a08d28885f4fb3633a3230a1a89aad8a2751b1028da144087b4d93e49a16c0a6b2541410828a861a15ca10668aa7cda8293b4d06e5d5c84b52c3b87995cbc174f2508791857216556b2a1657d351952c3dc301))))
(br 116
(br 106
(packet 8 10 17 0x919431321b0f58d5157ca3514274a70e287898ab4d9530508b49ca98e843cb47916d2729c8b2c47d89bc428d3278a228b90f46e270316201d4b666a931455c052216d0eafaa281a32f308614d192a4146669cc9e1e414f14954527cab4749b1362fc38c164ea194637a6a9911979ac5534362aaf0c25784b0fb231e6af095629be0a1f49b0662260687a74a74b889418ca1b50f5882ea3b4f2bc26410d324ec8e0282c7c39837264914ba470f4ed564040cd32245630343d191cc9726d7f090321e487a655e26d5200eaf5f90e3a9161444da329aa844ea32a93148d03c752754203b1d5498a9da064c893848fe4a8f246d351218cb10c2015528d02f1cd530f059a094e4dbc40c75527cda14d3a25a7146562bf21e62ff)
(br 98
(packet 9 8 18 0x41a44a71370322694a0245c1374d9ac0cfd05f1d91a5c539064391526e0621dfa84c642da1227c8ea124393b018f86f9baac22e22b908b25c06299a0c24fa4241e666f340d220f5110f28ac0cfd02f1d1b48d4d818a6425c74910994ea5d5218d11264808534263a9493246a6d5601b1d235821d449c4422d1b1503b3bc752d5cc3c378691b47b5386f4191d01d4f937310de26662a98784f5dd4145c8729c6140cfd236a692143d6547e3a4c5fa388f2890958f682698e83d3a8a2388ca90a5a1151a26a024db0556ff08d0beab0ca8e8410a281406468a9f6265048a89713246adca987c4d36afac211f4fa644fa9c01c9f4baaca3495194761214c1bd523c94622d1722e831e48d2f8f64ea0723021468e280953150a7415957214ca90ab273f51940dfe1151309e29a6cff0051368130a342885192846c763e27acab1916b7ab6388f280a6ea301d1fe560b48d4d9462353a20a02b91b58305)
(packet 9 8 28 0x2a461278aac6260c29b0f60ff23b1a1eb12ac9711ac152e0611ac17f88d8b9110e31743c07bc297e919387b2c612a5a724f95689c0c0c8851162aafd2d194a160bfcaf4ec3401e9b5484f9367b5c84357810aa5fe3ba2e11406e50c24baaf2e4551ec22a6c9745d82154d24243aa6c38807a6d52832061162620536438710a6b9152833dc8c508698987f4383709e3d8d3334da969728c1ec2e98c711a5721550e4093e11481545363f9e69ba2655b053a1169b0e2af097a7a5602c16e56075e31557aa426ca98785b1368b1373345e461e2a927c9b8a879a093ab90191461a184da51952458435553eb9809c7cfe4a93a4194ea113a43c3d5f8ee81a32ff0c244d3628d13664ce87936afa4e43ccd6f1dc7f27c8b21ef35cd5318d5e3a8d6499415b48cc74329549547d2d26dfe3d88dd05371ff3508557e6e869062f89239a2c0f69e114832be6b1747443a1f2740d1f5cb051b0522a48c4ba2b1d4ae6e23c44abc074ab4a95e89cad0108aa8c9d57a271d8b87524b2703a9507e4bade49c4c509cc194732babd014e529878ab2027d81a960fa8d02ebb86148c5e14c7d49c74715cd0902f8e8951429f49c1417abc46c0d0d4053607b40c75290121d51a4292a89a36289568baa42a8192bc852763a14475a6a84256528ea6a55ac41a92a4ec150d1428ba122c8ce4f9161cca32c52a1d5351a49b465551446328c4c4eb1d1fc2a95b95a270505522aac8746b05fefd)))
(br 120
(br 106
(packet 9 8 22 0x458618fc7423e9985a6cf91e4a704e4894e244fd072919232d0b298a2c9529d4249515245628884c89548cb55204699c2d192dc1f82b91a6cab495273cc612a41fa9d0f17e0fd0f5ba324d8be8b40d5b13116808433e4e649d433f409c644d23e8797c21e97ab6028ca4b1501396f15568fa38a42879faf98984c94489be43e8a182c9c8cc3d837994616d1547d012020461d501b796e275d8592aaf2a21546125e8b122a72652d49d420ea1ee0299578890ce57ac626e9a1c8427ca0aa7265528886f40433c752143d270594889de24e290c54891e4455374d58c329155783da628ba7c6503444908674b63ef90171ed5e4d8211ec8726ebb0b5685546562ff0b3194c4974a93294a428ea5a828550fe48c8d42b99467e83e88b20e32a4c8d620a287a3e915b8990294c8409952b5091a8ca164ac8d5e3f5014c54e7f9f20329f4491f3cc02d194484323b1f4dd6349e4703444388184aa9f246c6ba92e3e93216d5e4ac3d2d2261dc1f95f1fae9230ab0f99c2ca70198e8710aa53c669aff06289be55acd)
(br 102
(packet 9 9 28 0x35adc0fc9956a2c5b8e197a4e8fa524ccc47e9274167295a028ea4b2308e57a02384af11291c7d013e85326c30c9ca6a472f9983ca5b2f2bc17d31919131f15a4cd3791a629a94617d5e8fc348123493535330b23a10c28cbe1a086b8cde32a5a4251a82144678f8f694805a7c910762334fb18994763eab2e47d9881d2c44d8fa44c969a21a1563b63328454748687d4669e9f087af90b09628ac5114fcdc86a62a6a3a94a22398b185ad6c6922328e251cbc94a3a1d6471f568a70ab2f80c0c318278a69f939334be4620512709564aa6223ca795f274be2680bcc238e12651215cb726e469b956136b92b4b12ace6264a22487b22c9428c64751a45b1956f4dd0b225052dc8f2e559405113691a11489abe9dd0404e379b439a4e4b633388d2f23888a3aa6a8590d49535a589912a1f533254650b236c73124a1841d22b1e1ecab38ae2b98ca4491a898fa4cd1f4da4e85c8c694041ec1d1dc5b928458ca7656a6e48912468eb4d3c9013cc1ee4b4d01ad8e4a16e3ec1a0285c8d1923d5e10c86a647d0952655656d8d2f0f0f21bc533cd5e5693207475414429122147b53c669aff0fa4c41491298c748ec7d5a0e32f25f2347c58855578ad4e53b3851d24e5e07925d563eccada82c4c21a721e6670f20e1af9)
(br 86
(packet 9 8 19 0x2d4c42b93187a1635c551f0860f70f44d3651a5e509524ba167526206f0b0fb013cd5521d3b48682a688748491a5ea0c3c2aa02af25247e1f134b53b92840c7142d373cad69b0e685abc9721e1a994642e95e81a1e29e4608b8cc8c757e8b90652bd330b1162be471360c8352d3b8690b4963e2bd0f47e2b1107b3ce5a3f5250ca9108d21a9145c56261070f42c910ae516660aab792c8c898132330f44516ba8c651c544d5cac40664a968454b5221bc5fc4d0b9b846a67033ce5e0647d04a29952b926cea8896291ccc1cec61944d9d48d21d6d0342e1e22c29c3d2f8a87d1d48996d0b17285d452d8f9251cc1d51546c4c3a8ae53bccbf54ca31ad0b4a55e3cc3ea4b1f80c7444a262343a901a2a2531555132c63a22c43a1621e3f410ce85ac4751c54d4041aa028f84347e5a45a643a94f118abfc10f71555fe13626d4f558e81956e58d54138b750cbf458aaa64a75055e1c55625c543e835cde3a98bf626076a8c741e50f4bc99aaaca8a87557c4c3ea670b2fcfd57c87cc4a34b61a3cc8a91399cbc3c84530e5fd55391f6271f2c52d56e4af9)
(packet 8 8 19 0x2e422d7248848c4c89a2e2ab108b5cc44710b607d7e0357209487c964626c45ac4f62c62a38a22e103343c19c9562af28d390ba9700944c258652f83799c3432a260e46586be54208c3b8f7331264d8931f4a31322a19ccb1f40d7225c37aa21b5c29391a7faa44590d47d153dae42e8355cabc811dd2b0506b92817233634b526064974c40dc651a04b70c950a15c550fa8d2541cbfd4d22caf434890f253a4a44d1af93ca4e79a4c97251f61e3f8a77f946a2a9a8196e54a5296b850b5082291343c87a85c243c2da1e9bc552b251238983ec961eb78fe96a770d0aa4ac6450bfd0b58a02fd))))
(br 112
(br 126
(packet 9 8 22 0x2a535504478bf7fa4e22e1e43cead3a2235a3696adf3110a21e6abaa5a0ccab529097c91695812e6ea75066210c4ec752b1d40d539b797f27316225261f6deb2c3c2fbfc1e50af9aaa841dd5e5fa367989f142f344c3aa26bf4ed4b57e4e11419a1695032198a358a168ea843a88558a3abf4562e0daa7a720cc8cf32dcaf2852708a0b20451758d052a50a4e2f14a5583515ec7414a84f50a7296808a0cfa828ea4fa2aba9163da4c0fca530531b1a469c9422593ec3a2e8da6f0b44e1f2511608d57c8c1643dc8d155894298afd4d2ae562132724f4b4b4299430b4faf61cc228651a4714e85792aacb71f417c974f9f246a2ea126ab9a6e17d2726aa5c8d154c54d959090d2185179ba4d6f5fac61e81c3417c43866a1a08875f91b0aa0d5414e70617616a10ca0c55622433cc5495353954b341d4ca428859f552579569d45417a2e16d5205f412bcf25582be9eb3a97415093e1e52385a961f01)
(br 124
(packet 8 7 22 0x4ada55c041183b32811abc43952655085b90f8fa4a85a840378dc3e5b0152c1415489a1ea94488b136ab12214cba3a83bc3cfa991fe0bd1b87ac4558686d4cc1252e7d0ca615fd852bc5546ca711e1263e0ca5d3ec14858228c29b106a987830c0c30c3cff4b51b559e645a441e4615592e8781aa9c8b4b4ca26912a580b34818992848d4354e60946858670c260c74f3435250da51c2e6e4754148c5086694dad55a469b2241c69e4d810a3b4d4d60a4166e948eaa1c0d0b8f831c7d137f88d086bba268fa668e93e81d35494e4670fb8565c51285095cc574d92344d334769e79ac6b716e178794c85104f8ee6644d372ec2a12798850461869a6d3347702649a64ff2369eab1d50b87b141cd42bf)
(packet 9 9 24 0x11911689a068d2ac9d0de45a2e9391796a6e42484c4c37cdd564751a3d88322c80a84449094b542b70a65ca5e46a947713c8185330242a7e4eab1162966e93a5e84a9e323e88d2ac1594b094552f2dc8f0178e9271171d4269eb9a2a3e8b652a5e3cc941c83d22a8d2846156d3e1a41cd12a15b83ba340393e46ae4b75291524aaea2a6d025b050a50c74654b433a34a555c661ec5262144972ae120a29da6b094552f23e1e42a421432726f11152195113c8368574452b4f5590a045628b86512d42898b6afa5f0f4ec8b9289712e918354b55f2f80b344494e1b52d2282ac6455a9d171f51a0d527172294a12e4ab5305b555492867295c4c3886f0b222c19a851f4a9b69a03e45d551f284a72ad1b1904d9691b4b4af05e4fa84ab52c060a2e49a8753d8794bd2740c0ca1e819ed2b310e22152f878819270f0725781b0876393a1e89afc6b2747f28d2a18403a645943e0a85b0406b090b18494f19aa899878823fa168bc561a4151307b2e88306a9f284df4108607ca128c9d49c5d1f26c2e91a27449cad0182a9c4d8691332b1466f82831127172651a358fea2a86328fa84b042f84316cda9691140c95a1f0d44c2dbcc3f28d6307a07d1b8ac0444a95320bcf31fd152149d4054e43aab152c93ec10ad7b5b4530d4a7544f343d1b21ca11e50109d4987322a94a344612ab6295114f150a613f054554a44c7c1e47782819d0f489962a07c7729c1894e22aac7542c7b28d532a4812154a24913012c44695e1550f234a74488d06f8d837b7a1eaaa5e93a968fd040d55709104494150b4a52d8aa2e29c39916a10ce1ac8b398a6af03349d033cb14a32140e8054061208435a9c8a46aad4b1913229c9955c359aff)))
(br 124
(br 98
(packet 9 9 18 0x2708a16ca6871fc4749a9e4c11f5578187f89abe284834761254a772309684a162364dc4e025363a949069dc155b01342d13569513351322d1b435634272a336be0328d7988d8ecbc26422ea655c9407e3e85a6e628e843c6cc122c1bd1e670271d69e97a3e37c744392f1be6a8e9fa8a98233916ad2aef38981ce071f066ad474de1c51d47a063ec4d5b57d2f20c47bcc7758d9b3720211390a666a05b134062a3bac6849faff10d3984b89897ccc2661b3106745c750b2268fc253679ac61bc1f506550ab6346d5243480a26404e6ff2268e84309e9cc35324351184a6cf3455562347122644d32849fa9b6088b08a4684f3e84f00d13e6b314c8071e5569b1060bd564fa068dbfcf3569031333946c2a6aa09e7d04f3e99c218ce8b25e6e04f555464209cb613c32a6b21a7c4c3c80d25d1556c054a46d1d0e246d3284aaca911f4d92e3f4409c55654c4c8d94b011dd0d0aa4b87944d0d4c8faad4559b0f)
(br 86
(packet 9 8 18 0x10122af32a60d63a12c269bd0d4b91a10d6f89947230631c50b8a86f25c9181ab6af93e3da9690a5a39afc2659a27c27a6d3b4764a09d2f25e0b69da83154e55e8d08b21cde1164357962a1b06a10e2ab1355791a6f1dc971e5035454e859fa5590ebf89cdc8d8271322721c9ba0aacabc8c09a6abf2c50b89813aac3eafd6b544b70fa1f54a0aa4bbacc40ca2610c7d91c742f8185fc7499a586b04e54d7f4cc0d9aad9253365aafc7c2887d8fa1a8588e9d94610c21a2246c17a9c6f8a9fa98d055622645d3c21a640ecfd32a9d0b14f4125e20c44c7d012529dc4c73ae8512aa85a0291a08ab1528240407e3f554b4e202544c7d134551a0bd4e14e16d55fbfc1dc9da2d310d545dbcae2a454cdc54c553599b360ab330393569a8da343d91a20d1166a2a89a663e1bc3ec548a80d4b742ca27798a3e88b541ead2a1305518084347c218d5a896e8a843011b188691d6c89cbc0d0acbf25ca157d175d0693b87d03f794681f64d314756eb7a5aaf8b70eb4d4e50125d5f2ac7b4c5364dc265563d92f4952caf27d3b66cce1b0f)
(packet 9 10 21 0x23194b69330470b5782a9f4194de751648758626afa4279a8410f8d916a189a4a1548907db7a8457a6253c351afd0735547d24820c3c8d26e919f5fa0da46e1e57cdc0ea362d8299160245360d3eaa98c742da361d50b98bf481a1e29d090228490b554c63b1f50885a0a8ea84ab0a609a82c0e3b1f0eb2f92a2a41482cb4143034b5058fa5f1d5855f80a945fa76104913ce261f43ea5aff10aa291f2bc8b2fc3d4687d7e84313aa91b146549434d1572d444a702a4690b0c27da2853dbdfa88b2294a67139884caac136af4c9f481a1689a85119289143c87aac2f822146a29881129ccabf4948525d3909627333898bf8792eb09faaf9464193ea594e14ca77fa861a2ac693fd310432bdff4d2ae267fa2a308aa51c347f9f4f32149740d254854351423687c3626a282eafdfe7992e81a84a580b543cdfa124d58f82bc3c52c7c16c30c7d1a47e1ea94483f95e41a1e710ca0bd330de438790f5cd569115e195fe08aad8cb7387ac61a4143baac4ba2ca713606430a6c3798e1e40c612461fcde3094a26d3d7355a44b18a79e72d4b88fccd562a94e14d1b4e57348441c7e0a52aa602cd)))
(br 128
(packet 8 8 21 0x20ca515a17d357e94e48a664b8af6688e498fa8a91f411fa5dc4585b9aa574f01255abc6744e331d48403d5e5392e07c5b2251320c978c86b0f257a84a725c992b49144c9d55b556b07e274cd2955260a2e0fdaa4fa120d40d8c6814d49944ca710211ed32d464179951d2b48e9194e0041fce47323efa18edebfb323ea568199a2d92ea505118c7f8ea26205138cb55432f03e529170c54b54a0d5aa42a829ca86323154106f96cac15c4d5555ace3d8faff05a1e43ec865705)
(br 140
(packet 9 10 24 0x4783b23e9a5d06f5c88708ea79392b0636f0f6a722d4f7f92e47a342a4a17f86d0ce57aa42bb053110602aff2bc8b369823d91eb14dd2a23c1bede1de4e87abc183171bce657ade8aa4e18d4e19cd2ff4dc9746bf441a0650c81ccc2dd052729d714686b18417cca9aa348325c20e860e56325888a71071d1a95e399529691687855988365b8a2a890a8aa3453916b1494974ddfa194b150ab4014d636839a4eff4ac65245424b810a5c2488b46bfd0323c11e670f4962a14c6b2068f0be58521306aa0d68d27c8724d4212ea32724e9d84724eab5391689952ff25e0a1940781bada66a125e2e035c288d11e814ad343080e91b5144c7513414829945d455650a222c46a5465a1a62c102311445a1e9546ac44585f938391961e81ae29195eb781ba3c1851e57c748d22c9325c878b81f1ac0bc8b2f90f1703a5790f0940dfe0be35a4e1f48c6303e49aacaf53a85faa51824791311629d7546c452253d2b2b4a90d21a429c45571704505f1534a9d2f7fa4a174305ff058485d07a830ba0bb4d4750619d0500d15a2d1a0087e20a8a81a7c2888b60a84851e5174257248d0306b4fbf41460a234914fc9c4585b2462b0f08610267ae82eaa305114f248bfc34cbc8ec5c0da5150a6248c24828732ae1221e2e98aa294a9a0d53945516c1102a952b141ba4e1e4ab5886d1fa82a9c8b0da8a867549cdfe17d0e4f8249948f25455ac42aa0aa121d5e9b87e81189e891dd4f5592e96917311161528d25e2e84a045d0ef21214b10d610cab1848b8b86b5390a0ea064ba854a3fcaf22d5ad5)
(packet 9 10 21 0x55dbc9881590eab62c9cff02bc3c50a1f274e8ab0272da57279690f14ac55253124e5294355973356682daadab0911257a5e7f84d05e25d273b878a7154dc2ba4eb7aa29881b109b796d564b91e26c8cb10cb415fcc524c8f4ed371bc8125c2d83ed46af1d25429a6e2735591b5447cc5420d28b0ee1056254a4d9312cb72bc8f2ae1efd14a6a8530960a2a546ce551505090c21fe4749508813051549caf1bd2b48d7209c13cdc3fc8c47cac46835c76ee0a6431fe461269922d2947461609ab4f0fd8b050b10ff236695e27c22d7dfa296128a848d9a8eabe57c5d2706318aa74ae461964f095084eae43690c339fa5ca135b1529ba9e22515b387527c3a94b6d504d52c515989092b55b11252db449d04854558a33aac5b93318cb7668228c67b848b10f62c47b66a135b7e9e51309b2f0633286d0caa50ca0c41e185635b7ea845b8788343c379dc30a3a1bcb9474a20cb4f56ca187c8c1734f5082dcac118a793a1ea14f8472a3273d952a51fe0b25))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck5 : ClosedState 218 (0x20000000000000000000000000030a0000000000000000000000000, 0x828c28008000000000000000000000000) :=
(br 114
(br 112
(packet 9 8 24 0x28428e6f250ce99c4c3995a8d819a651b89c3c9358d4522ca74f44aa7a9b89399e6603b675391e84a2e0d31725a2b4b68da52bf3ec3d391648729cb328caf4ed5342c0e95e3e92914f852cd52c9424f99290945c8488d87956af10a898a325e4655892a928522e9d91a732bc978783596ac2ad0de093494695609e7316c46a5c6b4f4ab5691e3c946b6b04b30d21dd5e3e8af14e85d251ac986bf42d833abeae1f484a5e5e464828a186abc4692ebf264791f5314d48f2de2e899092134d52d4912e48d6e578974951756c345b82f61e76a5a6291aad0b87c0403b2905b56cbcfd4e5434b8af2347e84bb0e8d2fc832147386a5289a6aad1274b88d03a4cc355ec94849d8b84894697123194949d12251acc918734b835c5c99528434dc115fb0d5555117c05acd851047f1aca54a5929293aaf23e16f502d9ea621954306587a4e854251f14e91808d0f6b32a861a19497c8e0209eb09094ba863249d17465ea084a321b2747d1713a4042d86a2219c7b27e668bc3c3d8de5181f4a62f1911a4ba9d5a23c8287d4b93e45a5447a1aa321a4352e4fab5630659390f4caac7b6080ea5c86a8c4c836a5c8342535524791cc7f21423932f52a53193aad9303)
(br 122
(packet 9 8 24 0x264b706a948a63e85303d4083d8ea5c8d5bc8c3f80752284d2d238b83147443902a72ae064dafcb304698a6e40c2285f244a7c4c5d5621a4050d96a5c3980ec0d2280aac951ec9329cb34949b4cab4938af9b88b4e88b002ad11e23e6a8d8c83324e01c8e46a04992447e8911fa8595e52ad10620d238590979a8621c0ec660690936b724d014b966066970d2584a74889789a1280a76aba471708a17e4611425a6b1956c0cb326d56a504b5f8f344e6ef92321448ec652d48e1a205197982cc752f1ec3d8211ec039fc974094b278982dca44684100f4d06f95a5a8cca503518592f13d5364ef3a585b2132703e8ca08abf5bebe8194d848b97e91a96272a520af2a2cc48bc2e064251342c4b46185cddf2b509ba8ea219d5159811a5c4c666ab80ea8e1684859a591292a462fad411822bf5462a2918eaae2e27aa2ad5e607440aacbf898d60d404e5f610ca2b8572052e00e2cd55934d4f695a2a52a4a55c9c0764e11a818686f235facbaea2fa4a8a93284ae6558d691c5c10d574b81d434663f8e63d9f4894d5252ce4e4362ec2b06bfad28a9368c823a5755434994bc9f45d2550c6b9bc2d4b12f247554084f2132f94bcd5e2052f49c6321d350ae0829391b2f868970a27b236620932709207d4e4b9f292d8502b4b063794ab508aae89152e3a15d670aab3c8d174d5134764eab42e06c9)
(br 116
(packet 9 8 27 0xaa0766d84a84469025587322eab87a953523d452fc4d88f3ec44a712e48e4e12241891548ab66d4a8d0da27519b886906aa5245715a5571f4bf60c750d8b8612dc3ea5e169eac64d87d2749884dafc0127d48a355212eab6090a59a131d0fa44d222528b424ab45d0b2356e48c93ccd8245e02498418d90a1e4ab59a955587bf42bd5225d27848372944691d5bd29459328a8fe90a4ab730438916af57d0987a72f310b2856e08b333cc0be8199a8610d435092e25c8d7994fa9967271568583b0ce163da5d5f93877878a288aca4cc85abeb2a6a8d9b966b9aa68aa023fc4d5e4790a8d97e4588b2acb713db087d8d91e8ba6a55a843885d5852b79a2e88a8a85a761226c0e89b2952e3fadcb30324e9134cd5329a323f956528a2af8e89389b89a52af2fc06f1d579bc87a2c3481d44d2706e89cdd1a075135587e2788233a7a16c234ee41c750b04923e6e8b52c5c6b1fd8305)
(br 128
(packet 6 8 12 0x7d12f450b784c0c81c4d5b24d3b05f99e2657a96266129dc7c1a434cad2182d155e2667697a065fa6289c5c36ace16477598b30be26509adacf4d44513b789d87ea9ab784a95138d8af86a0b0f)
(br 124
(packet 7 8 13 0x16e7d08e1dde6af06f518e679cdc518a343c51a6e3a0a15bc0d0f8491d14679a0b2954d5e07d50ade371f0fa2350e23c5a8bf61eaaa705a5fcbe06959bc94d85113f4ad0272f47d5e3252e498fe0ef2f009a5cb62673d408af37212ab46e1f13)
(packet 9 8 24 0x235270de8e90993c948ca3a4b87104f918a79aa944648153a1299c442f87b4cd098cc152509e16d4e3e815f262896cf60cd3d4352e29d258d8f2c993c4c4b848eaeaf92848dac5784d64a341c582a8ae31d494ad4ed298ca3605606d3946b261a5ad25435139e87515a57c6623170fa988890b71d4d6663053103d4a662609f4952b64a424aea3a94cc55545e32a68851ec45d1ac986c3c828892840dd4f5fa46918e902c3abe87932b08130d28eafc0bcbf67d42b728e1256803a859f45bc7d275a8408831fcae8d91e7d21d7e9e93e55c264a2228122216d0e632ac3b92f0f11e04c2dafd4e114c1069b2cf64e87c14990e215c0eaa4b54e91a8ea1e43d561f5fac90e31789897102bbaa6948972c8a184a1c2051a8784aaa55d22ead28411a34893047b57d1f93a129e8c15141a56e651c4a14f5298ea444682f46eee65d8748d5f20e3e0ac7755d452942c892dd3d5bc8f47c44d2c3f61d238ba2ab28498484587a963203a10e7a4c82d0b6bf05b5fc154e4785697729d7e4b9332743c4c8c839c653d5a92313ac94757eb48c245ae63b9470942cab86c0c3281a4899e94305578830ae195315b9cc3dca61e28494c76069791e8a85f4c43d83dd7e7aaf0422da529761c408432360aa11d549069264b7374554305b9ba528a92a829fa338aeafa630f898ad26ea110e0b6a2c9e9696a2687a6eb54548f0215151fbb831c9e127ea0687a6ec9928710f213c5753ab43393637916c144d253241cd4ab524e8e88d40a849f4248fa3cb30735281d11c3283291efa819382547393d951d22c912052f94abe32f3))))))
(br 122
(br 129
(br 100
(packet 8 7 17 0x2872710a1e402ea51ccaf1719d06a329e9381f3fd1651a9d1300d3fc2394e0e71733dd551519170435509608e2e93ca40ea5e3983b98c352e9293ead0479381d19c33a2c9f4352a06698a2c7f891939f4869fe93a3501538730428aa520ee1a9756afc3b994d2a72649f20c7f49423d0c4f164fd4764e11d36333159c7966d154044752cfd0d2014b1476eb432662ec19f2ab14e3fd1684863213290fe939746d4cd251f43fa35834e499c5d63426524ce32ce8d2b8b06378923fe7271b0828c2c0b94f234648b60d253e54352c87216ff9881281d0233895c478ba8c7fa4ea73cc7b144f944c7d5885b29c4ba2de2b5)
(packet 9 9 26 0x8ccb270e2066c196d3aad07da781d28cad2de4e8ba023449f5c8de8d1624c424c851747486a3b6793aad25046848454b9161147fa2d720c3270b946c5d1511c4b44d0958844e4ea723a148278c3433392950cf2c1ada90a6b170a77fb85154055f4955b191564b87d4e8098b81745c8ba3c2348aab27c2c9fe9d12d755cc142a812eb2730e253c9d3a12cff2dc93a7c3faad355c87d0461f64e9f13e0a29d27cfa4596e1a49f2447d53c7562c1ada37bc4f92120247f6893e15445adcab4c9090673e8218cf230faf10bd5f5446f1647348d8c1d538b32778a4686a321dae6858929096e5c8c6258e6688ff1d3e5135890b44c2b8969f16e1dd164b88d538421d819ae4a768c744890e20c48adcfa19c9f5385e1cd290cea72c5a221d73270752535526686a78e623a9690916ff60c94aee1452182c5d3a3f43ec2c33a7d2a04553a349f4a42ca869991709e52cdeaba8ac6859723086691a5e910879480ee6a949e61a970b2ae9620fb1d4d64606791d8cf21d44a5323a9443d18c73aa85e5cada4aa755abf0591552993882c9e721642c5291f5318b8028e68ba5ca32ca2c0b52e0fa730468b494b20bb491e2b152d4f908164ffba9a6aa035729d184a78e80cc2fd8e623fd174bc7b94a6407d4e145211ed3b1d2142590b7fbe5954655a849430b64b883a1a9f273fde6b5))
(br 147
(br 100
(packet 9 7 29 0x106438f61ecfd3991761c9887b4c65b0b8693ea6912971c29280d48d878b8837f85eafb1627aaa4f92643aa2a32661663a08c109a6267fac6a1aa64c93e3faac7f91304b1d8e6ad4b8febf1093f8e60c292a8cbf33819441c351a42a8e2e50dfe2454e79a26b10fe2387dc3833c26460ce910beab085a549996a1242aa2a38b9e64990e8994eb31e68584954c8d42e5a4ee12c5b0e448f369c1a62ea30ec7b2351944c7d0479791a425e61fd897f90ea9aca1ee2681b086912abba130b286ff24d1957d4b21c892366225d191ec03686002408c632ff10214485398fa59c2c108f696c4c31a9509a89498e8570f206240bfd0b46a8ca75890b12a8e8478599de2b5033b851243a2697a5a928be589564b8fd5540770db7a86339022f9e2a88f63188e7122e2048ea71fd2d468490aeff45c8d42c438415383b0ca5f1247b38d8401c8d4484b9654338d44334544084716616f10b32d29418833a8ce2b15a81d8253a8be24aa6858f61cea27102e9b8732262e11c0ea9d177fa562da9aa8a9e9ab85154955a0744b93281065265030d10e0cc38d84f327aa62c88ea58fe31ca48992f45cf31da17092252547406d4f4b96d027f8e6abab6a1872568b29b81b31aee199663f91292d4400a1644c14532945286548ac412e732ce16f13e85b0cea32cd3eaf)
(br 121
(packet 7 7 19 0x994241fd155791d13aad2bc09a12894bc8c08eaf53a1319494b33fc3082b2bd1a4f83e4f8214b91aaf2dd63154935ad3920d254e842adda2228d214c9d0ba46abd73050e611d235794e2cf4f3fc0ae272320d3731a9750d339492907352bfe9a61c2a8ce9329e3a073b3a860ec0c55e4bd9d43a89c403a9da1a6f214b40c523b8a4249539584b7a134dbba040f9261cd2b4b96653b460ab5)
(packet 9 9 22 0x6b2c459ced431461ce528cbf457a0b2b03a50ea20aba1dc403ad1a8c358b4ae0a1144654aa6ad3297ea2b1d4bd090f208ab35592a49af69792b5ab2e908935f835a64a50f695ad4bf0e2488231c6524b55125e91a5253d543dce441465c25aa2a95ab52e17d230ca55a444cab50d45d4511c5d10d56922598b284a2e99a5674a4a3dcd46880ba87614d67208b393ac143d9561ee56b157c4c338610ca7da785f688764a8d6569720ccaf0fa07a835ba949481b28dc20c62a48ab44895e1c2398da9956a3a9c92a51a6f2d4b8611ccb1a741f506b311d3e9a2af114114b74191a8bae60a1ccad05a98a940aaa29bca408a958cf3940c152f253230b71d4546502d27442a524752a0a0e63a20d674687e137a99cd6ec28f297b441891d4e87f0e26751856a787e359328bade89a5e4aac56a11423ccd4f10698a3a9980d21c094427520d329d2e43391d08a9be35a35f5492c94d5890e2559742a5e98932b51068e84717c2fc8d661556e5c92a0d72312b3756c672cd2b57b45e214c0f826a7a0d1310656819ad4ad1ed133e90e70922975fc2c96822a8d561198b94ea358873033a9a9c139229914ead57a165c8fe00e9d05b14b1d39a8643922af2c4a768854ce6994740ea5a08a2fd2c85498ae3987321c2781aac51d234a52bd0d463d8c68301b41a860078e9fd5e0270625f4195d461795a3d80fc5d4e9fd26b7964238ad2b50e3206e0a43af6abafa4e8fab3a2e5681d24c20c7f21686ab8e8ae85b0e675a85519c1540cd3b695ad4d7eff0be5697216d3300d91ab52e1f43e9675113b0959469384674752b4e60a58823a641fc435780ec8d6634ab633a9246b457d4c53325de21fe4a0ed7e9f)))
(br 87
(packet 9 8 20 0x5b03eab81f2dd579190c4970ea7957999cc3f65d8b4aca32cc1d47923478a5a3ea1d4608c5686f3ad4ce628d0d8e8769592ea191921a1aa8ce4acb0f55174f92c4d13a5252d4868e950e331d0ea3f5620e686aaab2c908e465772dcae673714664d464395a028d91b16c1ad6bdaa297a16399663a404a86ab14c56b461fb372897214652cc88a97a4237c76664cd2b14a0d62b01424b50e6ad254b14a69628c9e3883546c8d054d40ea5d8b5ec89405511cd2f3122ad372885b14e573320a22ce15295a3e91b4b64c5c398511c494b24b584a3a8c972f31fa9692a07d6ba1a1695820ac614c578ea5290cdd17ab85aabb2d00ead687194848c84722ceb1d023a1c5c78cac7f1ee9629de6ff22a4762e2951d07a29ad40980f26ca6ab4f4a79b85f29ea50be3d87b5ad0d558c939829434acce05e7125255d449111a2d92e0f46129866770073e6aab78fa95a1a8b9bc00e8115d2e538a27b0de8703a6764a4b13)
(packet 9 9 23 0x2ac4608f7349e2403a9ba7683406e71d4bd095dd43073212b597bcc04e2a1435a8232b50e4f9b84e88ccb49d7e86380ab48a8974645583eb17ea0a80a7a4796690c74992052f42404c44accae50c4682faccaf6f0f94323d2e9289ec965e2e2d48a8570aa56a1d4f5a963370ab4356a48d0b56a0259a1248c4eecea7cb431a170922593170412b95a50c4861a8aa1c671154766f0b0657703c335a956234568ad9ad2d438ba02ffaba8c378736490d1cc22a1c47569624f91e978258e6b530ea880d9ca3a4e81f9597ead3a48f0960e30d275295697f2f4b81caacbac8d370e6948675ddfa9708b588fd162a4aa33b5dd438ca0a85a6ec90d103efd5588f09b198697f9484ba766e97a431d4ae2e3f43bcbc918f9978f956a5de6102215370da4762ea78cd56c90620f8ce08696a050d64aba8aa5694a12258338592a10d1d3d93243ad41a83b1bd17869568c9c28ed448bc844d45438be4951153919c2cc648564cb51852b294da07d0ead3a62733))))
(br 112
(br 126
(packet 9 8 27 0xb62aa07b2d32ab4954c44eaad159b8494c4950c93a8c985a46aea7a9aa2ead0b6bf1755393a5c4487d04a7fd55930314cb31127f15682a769ac3c794249c8449670b418732c639c9d375f87f55abe1643282a8b2859ba0c4a92d0432a4e7374a4fabf44c5292aab2be1e9d83505385a2e87845575272ccfaa513e93a5210c34a1e93398b6419565982345c94a36595194e0a55d57ab51521c7f205922a4590d21145958a55e32515685a0649d2540d3e48cab042a6b09b2884dccea4193e9d2461ccb727ee62bc20a26919dcb74d88b4cd231fd35425175fac61e5391b3fcab156a32bc4dc12eab0b998bf14e1865b718bae6419f294a5d031564e968b64991a91b06bba36ae96e3493e5793a98a6e1dc854d62e086589ccaf92b2a7fc3cb35685387f5798287a924599445885ccca745d451a553579828d00ed4e169aa364393a1ec7d88a5209737985358b87fabc9d53966b9aba28c499f64a4f4d2ad64c342c846d5b1d235924eca59188b22f1b2ad09244a562caf1dd0359d1314b234447b42d554e61f01)
(packet 9 9 20 0xca5fc2c428215352b99c3c8328ca70c287850c3d5e22d3d1958247c1de1f2b57ccd4f1fc8528c8b514974f51529d034ac141ce5a8d83b28cbf92821d5626227552a257837a1421a5e97072af17d2b4c53b99c361e9e94e2ae06ad0ca10ea742632174650a6af649562848b00b93a065f956c94acaf1620ded645a2f0f44c24d060e32b55e1e4594e51a060aa45d4332abcab4ec8f1fc8322d2d1f5929d8687715ea722d0f0e65c95e51839d44af28ed7170538f8ce0462e16c8b45d7260a743b92b53916878675bd134ad0f8ba34ab07b50c2563077a78af8baa65594653c0416e9e19d5d579820c52b4050f09e2eb1956a5828930279dc5c46a9d0b4ac23805d75176494287abcb944cbf56bfc4dc43dac3992f33077aa99303136558773f9164b95e389930f15d0b651cccfa45887a2d6e0e30f1261d517335c9925595e1954e59a761a27a4461f3329c33abc832ccb7085216bf4f52b2de661954e96c34368192acee93a6e57c960af1))
(br 139
(packet 9 8 21 0x106969279aa54518a3938339729387a6ea515291c04808a725c548918acdd2544d014663a216529190209c19d5eab4643ba5a20d435fa331d10a2564e4555e849fe92c3d621028d157594d52953d0b00a2ad294dd334e6331d4044683529a94c65374885f2329eccd7320d0b60a024de76918af0e601f1959a0d630f52bf47ea4e275665f92a458715c9590bf3924f0f57810bfd461454ec8a3e3cada89a0249caf05f5794a41ce459a130f5b4a30fb0147e160dc732bc4996e25d0f57887a4caf5c97e68a332706b5b92757c4c2968609f369589387b0e4794eb6a9e8092b8d85f5453934a3e89bfd1a15e0ccb93a84d0b20dd56691d5829d0e61a5821ce9a0ce631268f5ca26454398455192eacb04a157a344b95e4583128c418c68b4253d2bc93235822ac50a571b809094b89a46d651507b49644831ac2dc9ca747c591f54d3fc0f4a144abda289a963b05)
(br 116
(br 130
(packet 9 8 24 0x22a8a3e84b27d02af02f4596e0def31f48b4dd0f44d335791e0ad4641a344b829a2d0f7f90e4f8e626c3d82d52c975089b409f4a722d6e5982261ef128422ade4f84510e4496c04e66971e545349f42c313474ce79a9d5e46c5793f1f03a26cb788ae250c3c50956971e60015093e811a4bf46e7a99aa689a16b8c9cacc76129d0a20fa737f8134dd6e5981bc942296f27cfa81254448fa13af35089d27ea219c1ebfe027ea2a1e6531952b789568d1ad5e49946a915e3fc44bcc9f538fa94a56858299ff3d466124d86929c1b4694e4585b4f966258d655abc898670fb27bbadc7526c8728d29b886509f408d6898f23ea16af0374f94eb326c8f2ac85508ff43e0249a2aa501d4083726c5599cf34690a5f8ea1741e8374355e42c74de10a93a3651a944aabd651ed012fc7326c429846f92824c3d16b084650f4f7f820d4655a7a79a264fa74438372161e7fa6a0814194e4e25e96bfa956d1846f84b041097fd5d372868b6159317d232cc9f8d88707a3ce668d2744fcdcff4255ead9061027301d338610e73720ca632a540e5e220d373a8d216ca1052b09a4fa25a5984a5252a747fafc578374f52da7a364e22c7f81eccc8ea90ef0b445090b63fcce1742aa967a1a44d5fad624d1a94c9cab2521bc8b99a46958fe428c296a72077234aeae9b1021bc86abc8b4683b86e3e8372fd164d9d45d2353a808c2b787ae44d9661d4046a63eaa43e952b710e285fe87a5a898d29e9e6c11651a23ca12a4a3056898974dc8b12945a1233a4693c3d1347e3a85adc3383991e13e368ac766e0931d44e1e35804d463992e8393b0487a4eff5284589240a952a8888109685c3c9f28ca71b54f4d48712e0ec1e9428922e3a4fa1643a955ed1)
(packet 9 9 22 0x998785b116b7d3432a9b290e7094048f798b9045904ca0b64badce605baea6603ca9aaa4a50adc2aacd1311c933066e0369b0ca4693ab760d1347cb313ca95c95f0f1469383994241c9e321cc45a4cab1dd0b26e1eff1168fc063aa5075688475597e07f49d0b295351d8791e538b749c4589a1dc31add3657a371d26432a662664f0b7883707f22cb941d74a724e26c4dcce16f14ac340fec0d351b4a6461d5e286a4a27220ca325e3a91082a50e6af2cd259b8ab2ba85a5c468974d67327898ab0af9cc650b1f454afd830e606f2978a5a0739aac6ab1b1161a43ba32a1ac5e24c5275f906558a92c4328fe8da35a24da131d10f137fa020ee92a74069fe8a8910fa913c6661f5a210ad24f8f649a727f90a2fa355244d37136164d3251222441acc525304ead1534b34253b1d11a0ae59a148249c8d8c8752bd132acff13e55c24ee20d7f082929e28ca1a7fa529ea26774d86d4c5273fc86c252d0a239c945918c1491a9b4657e1060be730359ca3365469d439a143f2cc39124694b51505289a544aabda2b14041888d44f0a9e82752c9d9076324c0c6528da77334585b09e8b27c4da5291aae4a42a025991d4943ccc4631073d27d1384a961efd))
(br 120
(br 90
(packet 9 8 25 0x2187113a50c763e0353294357166b9c7527102d121c9528e1a8c86702eb38971dc4a1dd273ec352b47c8d877042688bf3b869cc3f92547439a54ce49e6e3bacd6b878f4f91130f194752c47b16d4f144c90843756d2f50d392651111f01f4ec451d4564e97819cbb2787c9418a4a25d8587c656f79abc1ca3e08e274af938ef0f42c87868772acf30fe16e0624e1a8fa328581c53a0429d4995e508ca02632c5c3c085070b1b46308703032ab454eb5507142d0349c85abd3a01b0f469e659926d18e8832ac0868fc753b0b13a23e9d8ea2a559170f23a4e8ee676556107321d260aa8ea755ecaaeab9b0aadade9c886358be268daaea0699a56f3888593cc3987b0b611eef1f79abcbf2ac9322c1b82165e7a5f91241c3d9901d578772ae071d0f624f0f469264595e43b460ab9095578f312728d1bb0a5288942c3a96418e681cf60a02b29a2422b0ea31cd3140d3953e3a0dc7324eaf22d0f072a103b391850b5fd312c5295d54f40c1c83558a53158c87506704947e7b274dd0f95c1405c20cab3fcad1f938ee16d4ebea163daae14c9d5790f45a2b1d5bda2ff)
(packet 9 8 26 0x23a621fcaf938ee222af4ce1608c308eeb14d606389464b8a36494e08b1d2549382b8fe1cd5e5f9d63ad10ea992dc2dc239a3274c5355cc0c648730e697a775518cd18e839b2f250258eb459b4e549174952dc8d1ed5e0fa9aac42fd931156e93a6a752c521aac75ad47caf154954c45d48c79564129369ba4e3f96d4c49b1cc8546b45730f29d3b0d05bc947d47c8fbcd0b4e90e4752308e19401a1fa5a764b270d22371d047939f53a45c3c46a530b54c38a16d15787543c8d0672854e1ec530355fb252a0d51a88a5a419e71f03a50c05fe40c87885938c23ca928891e95ccc2d81316d0e2344393e9d46e671f23e2070d9393923f4f0ea0dd3e3d8ca8eaa60d36b06e95ad6f329c9d494ec952d3fc7f8ffa7c041ec2eac227e6e439a67a9687f24e23f1b58d01338aab68a691a6e45aa4068354051f7faac9b23a9a8859ea930f0ff2d46b4573050f63a875468a72bd6221c27c8c0fa9d8e8a91f5272555f0f40e4a116af86a1615e164814e90b25435a22be022c40554e1942aabab188a55fefd))
(br 121
(br 90
(packet 8 8 18 0x7b21e5a234958569d828530fe4387c4c3ea060a94bc9c1185d4518c9d1ce4e8d26e8ca3e1f53b1d1e5152cca182a945724e4149692b0d3054ec9e2603e5996e53c9d0f92a330909aa1290a0a9596c23a668ad164e155230deb0a8a4ac15158f9050e617c7382c9c8f87382ca6321ec4b87b03b05a2a044b83b02e8725cb69d06c2762d4950d15898954f45bc65134bd092cc7f5cd6352c8b4961eaf0d2398670a12dc9c9584703f2b50e4f19578a187ac6a7a0689bfc0553da2a7393a5e19d3721e3295a2604d6355d6609e9d0ca2052a15c8d284f72708e8281d5de3e0768fc9e32adadeb990289a9e38a1c1b17c8b57a06b9)
(packet 9 8 21 0x2b650c3e4a16c93bfc2464e8325e32ab89f4641d8e6af25e021168d03e89c3d2d23cff4942e9fe14c7322c974ab248f88b47d1e2dd03948a291a7a1e48d5c86908ea722d0f7fc662aa51065c805515cb69d57c9c83889f29b89b1368387809cca9712e0fa775c9ff013e52927415e4a4b88d4cdf30f0912d8e62452f270cb138e927203190fa939038ca4ab190eabca447e1e92ae44388d0873b53bfe2aad0d62b43d92e7d4e82116e6ebba2a59a86a4a6202607a8e96e6e7fb461e2545ad3693cdc4085387a6ec9928b3035a9ede998611ace606c4ba9e532712956966125510ca14529988d46b2cd25326bb374248f22d4e24da2c3afe89a5a448b641936848d68191ea7bfe32aba02fd0d292814e6f258785b11208250a6c7d8ea74a906129e4e01e97545218ea95114056e1950100e45bfc9502ba592a94a84093334091307e99c664e11c29a9c8b7f87d94ac692a9425b251108a8787d8f8a12350f14253c7e7a03a8fd841ee52a192ac63ca755e1cc9f02f939fe8d1424fa3a1961245a02a560832a940395220cba174420ba25d4593a95131fc9b22d0f469fab70b639811ccb374a4734bae61dac6a791680a06c1688690c237974549f55b0f49b1e42c8ba22d423c8fa54a94878312064fc4443a864a154898faae349529d0b690adc0cb4f3e87fa2e3289a343b8de0dc3e7fcac4d93e11c8522d4a0e4428f34904a22d0360952a6c642dc4d5b46845c7612b196695b443ec057305))
(packet 9 10 19 0x1cc42e66a11427fcb429e267fb24832fc8987b05357c4d3b99c3c0a146e1b0f8e8af0273eaa457a850b1dc591fd15899060fa878ab0670f4b90d0428dc3d1f579263fa4b134ac148788d1fc1c94ebaaa662a48352c42c458cc61e95214b72cda22790264837abc46d931307212f1589a620043eac52a429665bc3c429a253bfe1a2be4afd0fa23655c0e2601da5e270d10e29caf8d9571f10d21b2f89d7d9204f0a7159991b508d3294c4fd15f1d4856103355c548921d2f139b83996a9602e8a8af09eaca5e6b1309386aee899fa8da631d52d3b11a5ba3e3b4a51d454fd8980694e6281a9688a767d0059f55e12e86abe2a990235b9150ee11a3955a4626474229fa1163a0cc1a6a30d2ae26974d93e1d51d0978eccc2a30d4ba2b1317cb32455e58b450b87877122670fa0f289a457f030c64cabcc126c3bc3c46c1d55f3719d2b87b440cd0daaa6ea37fab44899309099c6cb7081819035fcbc60cdc60aa219e370f09e33a6e8789833c7c4b9330d1268986725e1612d0f21a9729d135b9f41ce16878491f192968494b4c986d144684321b0b2366e9794e4a81d0ed5ac9a129d8be3383b08da7ce46119c7f57e37131429b9661f4a12b62647c508c63fc4cb368916b193316244d2e9ccac4a89750ab48b46c44d2ed11861b0f578674842be6eaac7c87a3ed111a9885fc6e2640d4b4dda2ada1f1d0f28d8485475752d515c4c1aacb48158c8b0d209e96a62ad5850e2ba106732d25a0172d3250e3bd5d5e2143989aa9b5146cde1e53c35feb5))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck6 : ClosedState 218 (0x2000000000000000000008000003020000000000000000000000000, 0x828928088000000000000000000000000) :=
(br 114
(br 91
(br 128
(packet 9 8 22 0x14d0096ac542b8e6975ec3b2a45955a3645b16488aa3a95e9788eb9a3295a2a62d555cd634cd1f6a8191f566a50523e9568681d6041789ea9a9d2ae46978078bb028aaaab99076f02f0a68b276de8aa5ea092ed52cd4b3115d91806a769a164750669701f12cef1b0b2ab644af4654a15d514c54d0532fc774ae4685a5e92a75ab092824248ba68218fa8b212850c441205731ecb340d2b3c88f55a325085145419cba9f09a27d4152d3e0a0871706e06f5d2890a8ac8c0b62b2f5c50b09b4f1a51b4642d9421e4ad45a9450810a3d0ab340daa62ae4299361954f3c97e07645c8d2e5980c4e6792352318cc68aa8b49467564434bd3d1be361c505869068a8790f25d0432483ca969f055c820d3d2b25d3d10cb30825f8412ceba08c95c252e81a74408fa0bd4ab9195aac30e60dca52b69e0f4a52b45e56c045154b6827c95a98d3511b78c30462a58621d3d738d828d3c0b6462ecb43e94aad1059d14a2e95b4d5c8215363eaba3bc8d2f4cc99c1499c44228511ecf25592e45cc53a0bb054b447a96561ec41a473b07f15f2f91d258523d1f49403f2f91a06b5aee828430e695936852b49d9991e27586559034d46e1ae1)
(packet 9 8 19 0x45497a6f0d0f64a425cc348d361a92a332727a25e322532fb985c8fe9ed5d6b4663f1d07b8680ae531f8ea469387588a2e4de320dee64ba5f3106233aae5693302547ede3eab425dcd81614c325e1a25e328bb844dd5620c3ca7428b16522351621a44c34cc7b2bd098c83b26c0a47b3ca761aaa8b32840455f0d6a95a5bd5b0d222d5b312ce221e46d0150da9b56943230b2276ca14b99dde469d93e8b9870d708a10c37352a0afd1298e831475360e49b1f4ad52b0614436c851d7095e0274103d1b4de3e95eadc75215c8429bc7d2b62a1cc55abc23c2dace3ab94b43487f48cda8ab843e88b98a46b9a5a40a9e9b928fd4748b0eb15136b9a5d5f485255bcb30690b6b38eae58342402542b9a52a52de36a2a96a92a7ab652ae692b8632f30915494a26c42c75095091b0f23e96ac30454253139a6c21a358a0629b56a2a10a8da842e9428eb147b5f4bf48caf065a089194a36ad455c2f9))
(br 75
(packet 9 10 20 0x454059325a9567f26e0676f00aede8b30caf3704d60932549f4e1628218ae7d568c2b994a2a43895b314f4d282ca6aef90261f526219329a91e50a6e2b82b305c205e990e215cab4ddf35d5695e4dbcc0aede5be1245986fd1294985656dcd4a476123d80f9391aaaa224d8d529415d1794a4d862d88b8995e0ae47c5c528ca408579891e59cdc4788d23e2e5a96689aac4796c93c247b12a10c56dcd4a425175cd5e2d89e8a912d5798d54dce1296071910601cab0b67f5be4627d66b5a9248caf61aaa56a6e898930d317424c370927284ab3849b1422d4c39ee5e070d2230b1fab384352d1784a269d8e11520361289a64812fc5fa6c1799459234049068591144d2f3f916398ce8b87f59b0c1b84d9a4aea52ce59a4689aaede2bd091421fe9b0515e568774c92f84a2e8a93e81986e14861a1f43ea2f3122e1ccaeaf046388ee1d4af1cc012739aa65665fc25054450312b8590b48d4b4d455e16995988d00142c827d528de5f8ca8cb0dab01)
(br 95
(packet 9 8 20 0x11a70a37234ec10c8f9173591a7c0f66a205c260a0a4693e48c8d07a22edf3506e9888522c455cb86ce7702f4d57215e36388c6848af11a2366735465aa868c309a59d173356c50a4c714d5c2cdc5c13807d5d1620c2266eab95a671dd22037324e6898cf374d832a265dd3733559018b8459571d04726e3a0271d91a049d01e218ff052b5010e2939138ab55735c8b784b1529b2bcdc4ec5c8c9368f0867f5cd6b17d0d49d87030ab8e86940513918ce9b857509d5290be19c9b494c2ab42662c38ea45559264fa440d4ce9b0e45d156af6088da6a7a3da1a26f1721aa8a52a0c8c1ed434d16c4485708d8ba449b508690565157b051164844aac1cd569d0918dd22578f645a84836a8a13060a1ec2f80f466524eaa5862853548c3486746d379883e95391b3ca646c9a26aaafb251178dc05650cf4d61c5354b91a52b29864fa6f0d4148b93ead857a5ade3f91e3e92645b05c2fd00d2bd0102b4aa068998602cad4f99eae23c2710c5a8318e657b0c2dc4d2d1e4814ecad2bc7e6e44d4219d562fac6f9)
(packet 9 9 19 0x67106a93049389b1367933ae49bab57548c19d360dc47aa49d5cae696a2a3f845ae4558859bd355b455c325152a788b087352da85829895293a3eaedad2f49492d6d739bc64a784dc7cce2e421c64338a94c84f3ea6a9298698c7e4e144b92b48291998a24558815ca4e4cab261b04d520aa50da8886155c5410d578290586a32e19bc0c10e6e2673170a1259986292283338e8ab22e228da4a59cde323242bb861a82bf430c0d4c362aa4ad4ecb39bbe4b992d4da7a5681f9d98a26c1e4c2599fc2b84896e9f673bc0415881224fe02d339b8ee1844ab54152a5b853ba6aae47a1688cde3e14c2064b3745c8680ec663a849869dd743bc35224ea9a2ca4652a2613ed1c35374681d255560d4848353f909504fa575086782a172705699df22aca19288b9175b8ca9aa97e85051ad511a10d48ebae142513b39dc3bb165594f1dcae2e53b0e3093050b4655923e6635587178080751325464074268f06f8fa4aa092770a5e599824895a4ea3249d353849d2b5134bf16b915215e3e0af1f5c84322b1792a66528b545e321ed5b290ce284fe07144d3b9ea9f278f8811031f56c20847509fd9f2553392845667278cb55e6af))))
(br 120
(br 91
(br 106
(packet 7 9 14 0x1843fcc51f3793a808230434595733569023b9431349c37a029285942c3dc9501398715548f16aa10a29d2c51989abc4c52e0ce81c05225888c8347cce9125d194ed1b484b52bd5a8287f2253acd08f0df3111e1953123ebb254493112e59a62a98cab2b785908a08c85cc4b32180123cb34c4b21bada9d8086d7c82d25c24b4d3d92e8ca633305690a6297821c76330b18c4bdbc27be542c3)
(br 102
(packet 8 7 19 0x23c3391e5c9fd334148e80c63b41266aa26e999be0b1f0f242cb161c648114123690a829d82c043c84a0ea714c85b2664156691a74af60d8641a025cc344ee1a2671daacc4308458c919cdab20638ea24651c511534b12067a82803e461dabe1a81ad42c83aaaae5121e5068c9868890203d48d4d28d6d3615c59863a0a72aaa7aa4a26534e845436661ec8947a5e43539506020649d94a620118fa2533251fa0f3254c823a64b54965224a226ea670862ae46af134c362c4f61d2f46d334ee3a8083cbccadd0480ccd731b58742d1b4dc088fe42acd033f465828328852269982c7c4c838e263b0d0cf3120d3d58df2d1)
(br 90
(packet 8 8 20 0x2246503e7cccc3389992a1a065f2b9afe20a3285cc4238753290b10b1fcd9a286c8cf94dc8b06f314a44bd55111a261595154bd4d58eb220c15e76949a433805889d5055fc741da4a8987b25d852c8552db415dc22ae31d52c22d64475ed374a444be418b44b146d0b8f8078f98fd65420ea0b42ba3e2591d661aaf22a2c84f5093108f158c8071fc99cf64ab781a85525eb29893293d34bfbe59b494691951548e1a1c622c3)
(packet 9 9 23 0x8f15e448372be467cab6898fea10b6898431449f8688326e3e88a4e558ca50ae49707130ea22163693b0e9b916145f2408c2c2ac6d10861d61a8995e858d23c92e338ee45a8298a0210c8ec6c25d2550a1a7c85922817598ceb791ec324a86a46aca529ca9aa0b84279a29b1dd0b4050afd0ca9282993392b0d428080d1c49385ca152591ac44b821e5d514f4fe8fab71d3f56d076ad877a6a62196768ea46e186804e6701435394ec4742d3727c452fd5b1dc0213fc043da4e75619042d47c5087f0ef5d9288b2fe1a1db1626e3e9da171d05148d133f82da467b225160f686a42aea925d1ed66919fc196e33362c3b4449b40cbf6192185a3eb912e1fd3386a3ee182a748c8913454259a6208591ac442be4d14c61a22c8687319c45abceb650ca3cc2188b3dccd0b47cea022a6ccd62b6a4e44a22a0d54190ecb38e82d81d2665331003e5e8b265630d2ac2bbe4892cd1d0b6ab8d133c7c23a7a02e8fc8eb6c3a6e7e8821d8b68ca5297ac6af0c71142e2a1541f87b8ea267526494a224cabc4761a0446f8fae61e8762dac623a0698a368cada9e9a255ae5012ce4a2853108b466aaad8f98fb0e208762eae693a369da46a693a909431d0364c857b7b36c2a4e41ab2adae6ab95e8fa470d152435319980706f032bf4590cafadada328995463e1d95620c9950c95c2ad))))
(br 75
(packet 9 10 25 0x23412c9b94a747c83b27877512a6620cb4e228c2cba465587d07598aab3360d5a1bd9a47922b8c743e96abac541f5329c88d5bd330853ecf52a1327f24d3350b165fc14142a96184324cc34c56630a2a469561a5920b25563a9dccd6f24c7d56bf45084499cad9eabc4695e0ea855086754400aaad763a8aa2d5a0ba914cd9a262c32ad395443387561974ad24e936546d2341c91b15005d348d4a51133b35034856a012b599c45966af2e2549219896685a6a2352f15f3749e9a8ab0cf36ac640a213ac39aa34478c30e685a3cd23eb24835b461554a17e8372bc0780ea9ab32a58603d5ebd9161f8baaa956ada760a97a32264a78474d616115717eaf64591236a2a82aaaa0a063fa668c91ac36a82e84b15ec34ec1408a5795817284b36181f92256c8d193790a9db559b0112a12a7eccc995084311a0cc869b113475674d99a958ca9ba329d923330c993a642188b3d8ca195fa24eaecdb2a8ca0602e9a2e91a91b0a48b858b569663564ed448b11d4e8711bd1a0dd136480ec5b36b8a325fade919423290630a6ccd5a8fd0271fd3ab308698824c4c25aaa999783a9c41b87532451389429b2fd1920499a699a7cad461244e1618469f4458752cd233ed755f0d021a64f95688d0fa1f51657ad44895f35868654e41ecaf137553aab43f84322499a35362055e228ca93ad44d23c83245158e8194758610c0b35156c875782935025aaa271d5b461214bf435152cc2585f2ac7d244af569663f97e61be4578bf2bcb389c15fa0863f91a7c95a4ccf4aa95e19e331d1b4911e4349195a98657cd50141486a0a9a8573380ca6a8e95d5efd25e10cb34ebcd9ad1)
(br 87
(packet 9 8 26 0x2262b134343eb0c33204ab4451d42d1918680927508f35caeabd956b1a9e1bcee45c14114228eef92ce269291233be41bacc892e57b5dd2b52d4f48e3e2e616d0842459fe70ac611cb30fb2586870c94d102dac4ce3b9a27f01be5e269181dbe4710160ea9d9cc8644cdf06570e70b4a519445fa950532b8c39383b9fd1f5983d04799d867f0a20fa168fc8c2981f65e4e14d278fa1680accab3fe0a0cf232cc2b94f4dd3d20b2b5264a80a1a949f4404ce91b06c33fc8d42c1ecead12fd11385fa9d12a15d16688fa232469d63a08e7d47c57132d186a420dc67504164d1abada57046bcc9993c7d2f42d198a8430ee4494c951e6918f348ca60ea9f4ac7c33a4e07a9b13670a7c992fc875b09b3ecbd194064aad09a798670ae619e7270c324e4d92a269a1643380795c7f3b8469d2ae9b22c992550b1a255c7d65286462392b4ec68cd50b06f0b3832198689cdc4c92a25447a589dc7c2bd8cc3398f7278a91d151aba6f131ccc32654d23e0227344c86544ef0d444f37c810cce7f24a3fa1a04755c773fd7d3a09759508be1fa04c908685b369958cb959ad409cee85877798771872706a0a2e11d40a91e6761927798663895a7e93289a6856a3eb1d9c3e84786c9e462d43f67a56c4c3993261c350b0774d86715d0b39986d123f234454d7c8339e402c33ae60a7ca247ca556317c392841f53a27c22bf50b4a83b42d422f91e810428c9273fb0c3f40566cd02e3b87f4664e02e7b2ac2891356ece7749e46133274dcc348d2f475413f5352447f15b014150b8aa360678fcf461a85f22849b905a0cf52a2ae3b93e812643ba030b01067a8ca048f33c7c1e6020b3414aa7664a3a5a8275087e8a9fd66d5)
(br 95
(packet 8 8 18 0x11d2c407a2b251430d112d162d590f31340d0b46d011a42c8a14f5f28a9169283fae4c94ec2a8014964f153e61a2bbfc63589f4592850d0ae55cc42c6829a916e10f729195194450b7ea541dcea649322a4a11a5fa2ac20477928ab10267adc15129d0868080d927133e80da2c3ba4cab21a99285012a5224f85314f928005532544d0d47c9d42e3a75061938754650b8aac5720538ea1a8507a4cbe421d6c16d3f314bc1fa2cff70ab44e9160a19bc651355c997f83f07e9340c3d8433e66e674d84722c2fa849b275155c833c94339ec037378e933310cef9195035d54f17d1b4550b22d86b51429382b4fa670f209cab7ec4d014886714313465277fa4a0dc4c64a9d03793a8586d5)
(packet 9 8 24 0x30d014ec067055c9627713a618b912af958992488c682cdc5f1ec159221dc22a64fe0dcb30b6599fc80844c6c1b94d48d15aba4e7f5ca360a4341164a7f2cc0ee8cac666a0a4a4d9a2852342892754b0dfa1dc3fb0c29871688d21451ab903a48ac485324ab0ee1c4ab98b85010fa13e1a809521449320c0e85b404ce23b0c086b31ecb6535c9560cf4d7fc143a9a206e82c9c1b64ea96187b709fefd4e81be6e4701f4ac2164b272a8e146c0d9a29d5c96c15c750f20f68cda63a854d8430048ba8f9d63a8aaa57224a13b313e46f1d3f5c2672cd5a1629104593a028c8890a244c6552c32b5aa1843b83b48e4a7d03aa14dd190514e86e0860d69b27b19e40dd329d0643308d1b48cb61bc91c94ce7fa7680926ad16203a869e49d828454ce6a4aa221547f03e2d8fe145134d0572340d1b2ac954c64ab907707637a171fa0811c6f49a3e670f20445361e4e7f4064ab30721751a91846cdd2723e93c8cce3f83bbe51d1f26756843096671fd2758d3b27566d106e1f886c9d0b3453a50b0d9a0ea7f972ad106988ad86a4b1510a5689d53c9b92a24810fd56be58b245169f)))))
(br 112
(br 126
(packet 9 7 18 0xff0b24e9fe7d07f4b8f99b9fea108d529563fd671fe8e9f55a13c24f6f4b96f69234ff22d43492824cc1bd56ad30d2e1f4ff4dd335f99a2a88b08b150758ea77335bcc4294f255821a948badb06caa2e3f8b72631b266ab1ec8b30d154f86749c15cce4fa54036aa3c8d41ba2a06e9524cae0449b24e6e3041bcc6364f9f57e1dc3b853aa9e55e0e7172620e73329c9d4219c8b9f41b52a224a55b8374c48ba572a61019aad4a588f6609dc4092ac34b43da845f47c941bd4b47829667312840d4fe0455a011dfc6a3bc8d111cd3b5b93e55a76de22caf23c932156549449cad81444ab44d4b8dc043b9828aa6255841cdc0d526939fd034ec8b30d3e1bc2b62e96ccc8b8ef2323c0ea4ec33fd5e898354c62a8d0a285074490fc4f1052d09e1f4ae8ba8450b2422e467cab432846ac52a15d6f49d5ab69f2c115e9b5f837234c903b40666af0f612d42bf20d03262304609840f723bba62aaa6e6f9989310a8d8b99a50ab52e0ee4f87948b34194d2135174ccf255a74bf05b25cf999a4a9893ebcaeea5ad28bab494832ad32949c7b5550a56a628ba4a91a856f0d)
(packet 9 9 25 0x12cc505711a55a5c32add5a2ac224feb762c7425cb75091d0fa46cfeb7628f6548ef0511a225562827922d6f1512a2fc9fa084b06faaabc13c4c25c0d850631542d294d48330e6e28433a244ba793652ab639a56afa6294b15792fc912bcad5b8be3da771f06ec787763d2e2b4c53892d47cada68059c52d2063b92f4db78a50c31de5a1fc4caacbf1bca15bc16370110630d33578bf17f7f15f332b82b9cc0dc8e144933fa7c4de6691abd1313cee26ca12bd37265735bc831f4b7926a6936acae6418e60871346ab425b0d2e0baaf1cc8325d131fd851551d4c55930c22e660de1a8ef3342ab43f8251fce6116176af495350a2659a48d29a58654b87f8ea2ac52fd6f0d0b614557466c64041be126749821c36065491624c33c051902649815a267745cab80c141560cd175d424ee8bc348a83906b5786942cd42c3e82b424339fd5616c27c2c932ac9b4347f5c99248ab639b151e21421a2c1dce645d352f0863061a2143ba2c6746c141dd16ad5f86710186a648b57bfc021ca682971062de529ba6a4f8092dd56c89222ea22818f6938c31905b112b72beaa9ac7c068554291622cab4f8a157927255682e89f5cc94308b95b92f1955c0f4fb1f264ab3e62a274158feb709d568ab5784b1071d5b8da4091e9c9428ac7c0c8458b87d5b8554466f253fd9a45d13018a6d72569562ba7215e9e15ca6ba8671fe4a1551509e12b419bb063248ab645a7c16a6e10b194464a19ca12ae3a81ade9488503b3f90aab4a49127e2a20d4a0531f0fa8fc75f2b73258af3))
(br 124
(br 91
(br 106
(packet 8 8 24 0x250354896b1f09e33b1433e143cd3cbf4ac7757e829495a5496a90a624ce7a86850cf40f60a55a3438a3d1b0bc6d3f4594342cad55e0623cca55f53d3d2fd0545863b9c4c1f54a0fb1362a1a48c25630ae3c8159482ac7d525aa1a1849704194a958a5fa5a15cb5504268414b91f050a69589f1307a044406577114d5e96d3c10a24c50fa850573124295d8c31c6d4224622c301f4696a55831a7a890e64493ead40c85204792be3e01689986912d61a82ac60642b8551e49737ab45294d3c98c1080d55a9ea44deab41602cd)
(packet 9 7 20 0x2bc32ada05ea92866f13186224a111b50a7aa8a1626fd20218d2f9ba52ac8a10c204e5d0f29ea15431f02761c057329e4b90b0b71f8491f89b02599068ab455b8294f1560319babd42234ab25aababda220a131f8e9337ea94075a24f6529b95208d5e1b93e41ada88a2a0ce1c54f99c7415a668fc55734052f57e26ad03991e54c7e3b31156115973fa0a8a87d30c228fa8d0ca2bcad79a9691a22998f71d15f154143fa05038f91b4c44d8a51963a84a223d90a8ac7c8d9e655abe98a52958f6b6c4da2b523a46c59956509cc9b848354f5370f31b42c9b61a2a528fd0c65747d2f47447a731b0624b8691f55a0927f4f53252ca40337eccd36ab247730fea18983d44cab456023bb144787b4b91a5583ca3b3746d29999030ce98ca4fecd88a89944612c50d25a8f204695a0e5aad27c812bc4ca251b0674251ba0c163e0854d266a6816ab53948ede6f11e1854a09d2d53cc31f46f2cc8527e0b1b808771cc4315d0b47c2e88552846e0a8ad05114c91379a5f371222463e988170eeaf424b120c61195312451b3e8b5b78b596ca403b1f489324796f8281f2048302f8f90c5723c6123477528a244c0751b1f5a838a348323c04d032ce3e959fc2c82346c992349b8f90d8b3f477aaaada2cd0414582acad235a83d26c2aa0b332cd733163a4bc97056c06aeafabc2295e4b9164d91e989f4b3080ccc869166cfd89a5a032bfa8499883a6aa2a583b4ca3eb523e958a14db152d8480ba844ac89a677f25ad421a128d93645a0aa485132a2a8eb14d14b58644c41b0d0906a0751358a6458abc1fd3d28cc5050453c8512b5324bad63683428215aadab29fa2eae6c193e988f291a0a4ca269e8798ab459b0d))
(br 75
(packet 9 8 24 0x4bc30d5c1c91a7e8c399cdc1067a13b042caad2956b2a5fafabc92f688f6618feab832b44a10960567f68a62b509394811a349b5591257ab63a26c17887370a96196a5595e6f8283daf82bc8d330ae99dbcabca416f07376680dc8b3e99a8494a11cb325d5c37905a883d63415c76479f49b4cd8298a6a66cdc1594a4d83b6082babaad8a0cc03896c548d5711e91aae9ddbc3aaa201449cecf32b83bc75314586515e55ccd6f37857475593080710c271025595c6f68cddfb1320a53d139c841234ad314a5b3807a9f135342a59a52d9edf011862951a0fa55a958a4490a3f99ad5005a4e6a0ec7d2467f0fa37ccd5a5a916b691e5f906b994296a77314d88509bccc86ad25423403ad4ab57e6615c7f21a6c169362ccad12afda881feaeb5265336091e7d899aa4f86f2cc0deab629667710212e6b2d668c1076b7acc38842ad59a489aac291e24a5aa698289817ad495a89fc608218fe89a4625d5d665fbf44a96a26b2b20ce6c50495aa6c5d84893096598b3185272b116305665a84f0c1bbace7b4b0ff2309665537336182b81b97abe84d9c21a561a489ce6ce9b86944dfa9d9bd5f0d15e20b3934a063f8ca6297e42a2252a5f0b)
(packet 9 8 20 0xde84a7c3341aab6929eabc8d82d6560dd294267a950aead474c35783e91a6a95a575fa061fd8a49c4c44e8223422683058d86f02d2bd5a9e97f411128aa6a9eb0d056a983010fe558c34f8610b530ca410a931b6047b57a062bd017f9e6d105b0ff31256239c6520dd5647ae6c5a1291ab2649666aabe263146513f6f11a1bd8aff1320a57f9e4af95a46988ced540e0248d6b5cc21a46d106e3c8011857e47c24c90377f832b5057131bcb1ccc95b063981db3437a033919b2f01e9118666b9a46a5a9aaf869e61fc2c90d5594a9340c6881f4cdb19ff0d404fe9f1350c239bf52a1cd5607d39a4c5756a0a4fafc084ff9aad4f308da52559aa7f89831a3489a648f1649f2455d52d234d6022c72b46c5ad6d8352c84c8c6186abeae7705a508674ad4a17867499aa24d52c586381922a6a1623cff03730d9a7f99c03eb252843ad8cd2ee0871d3cd035599d362ce7685823cf586abc7c03cc5669fe618124834dab5170d0574f4f847927130b74f05613e26b7a2c33856a35137f881d3536a7ad421a65112ad5b42c2b8915586782821c4c07c152a2229b2856aa5a76d108619ca92bb0d7e1dca48fd0ee0aa8baa943832195c47666898392cc21c4cbf3384304339b0c1cccd514ecae18d1f1f0ae2d4e626e66b9a364faee8ea9a598579a88b61d1f6187330c352f11266c2c1cea21dd1516689c7e6a294ff858751fe1f626957e84300b9a82f3fd3282a9eb29129da264f9e42c88f99a26ab4bcb30ab4dad4a566b455f37)))
(br 106
(packet 7 8 18 0x8f3702f8bc642259a1e5578a81bcdc13e9e6728479b3a069aa429bc9d235cc5f22e4a47d378c95a9f0ce08ea13f81ec56a43159ec9e3e0ee1fd661de128ac9e4a47a2e0bcfd4cc50a3f278cabc5cd33b88a50716496b098b8a14c64e44a6e97)
(br 104
(packet 8 9 15 0x842ad6c45c9494817c4d2eb50ae4ba6a15d2992b342ab369685b8f88322c36936b792873424975a83b254b70269b88348cb347c7f5bc959b110fe1e4435c92723a5285fada46671fe3e0b39ba524cd371120f1069f5296b252a2506de2251b519b80f94b2688abe11242ddd731f5cd6e1576f4b9ff0511327c4286d22f5b8ea0ab70cac119ab1122b34466e2242ba7c2f818ccc1ba466f3123c21acc28ac45985789b3409d5d563d860a7dfefd)
(br 140
(packet 8 8 20 0x27c9da52b725d734d51f3fc2d84f2bd5624d277fb164bc240df1fb784749e5281a96b9af259a6a7f8b926e11d255c922579ff1d88ab40bc8e2963e1a509137292cd2e4545b92588ca55e509feb512e26ea12529bcc66649ade2349f11a27d2b3110ab310a8f18d8b48840c76669da9a8bcdc50ca55f44c655c57308a24ee697089b2a9a9f52aaa08b52a7693ca55e14b332b696a4f6f848f628527049c5d628f2bdfefd04e24d5b8b884ae51f0675263a0273302e41a2e23374f8854c420825236222ce52910a21128b88ae45d2d5090c29483cccd16a544d6ec5)
(packet 9 10 19 0x54ab49b2bcb760d854e53515eb9026ab16cff0feb794f32eab9567f24d6f6694162c242d8259f450a4c4326d2e1561152b3d2855e628a7ca56ec5c145585b08610d3549abb370576f17d151ec9b4b95e15d672bdfefd08e9e89b5b832883629f42256eb55d5854d63a2745aadd3766992948f23d9314f448d5eb5112992cc5f1bc75325132c42ba4e0cecd4fdbc3cade1e42d9f46f2bd6e2bc34856abcfb2700a2d8250decd3386957add3909d5ba091d12b275aae62a0c2b91039ba6c40a660c2c15c93a8960d7548d4f1720e2a6cf41586f9ed5cceaf13613652a06a257a2a01f2d54a731fcaf509130ce1ce8294a229d1fd8a10d75575116684085b88ccc2be2a59d058d09ca520d294dd214ed72b782c7c23c278ce890ce9991d82a9499882a233347cb61bd8347cce4cab6cd6bd2f9b81ca4f670299381756c3e95a899bb1659a3f110a6286668f84dcdeb64aa06a4ad30548d155c8fe13f270b28b8ee89111454a9939360bc7749f16b90ae48dfa9a822a3afd152578bca44e9fd5e0ea8bc750506714536c52b4992947ea3a19d1723b0552881d8c10c7d90c1445d671166cdcb281e8cb5b8e962a50feb30ed757e84b4dc2182a9a84865504ae8aca55f0c215d164a4458530a68b3c95711568795e4b311f294dd212148966a2e0f43299b114e9424848fa666293a9f475035cd6944d094a48b829134c450c150952ae56f25))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck7 : ClosedState 218 (0x2000000000000000000000000003020000000000000000000000000, 0x888a8828088000000000000000000000000) :=
(br 147
(br 95
(br 157
(packet 0 1 0 0x0)
(br 165
(packet 0 1 0 0x0)
(br 129
(br 114
(packet 8 7 17 0x2ac6487f89a829ba368f92547cc9235122f92f3504e18d35b8830a45561287a41a121d52e124bf110a74bca43a9414bcbc99a12a0837424c32792e16413cd6c342418ccd9b86884ca51d12f41092ab4bcad7aa6a04fa7afe5fec6bb83a89e9f21ede6b21261809a0a6ba7ace139fc334cdd221c9710f114bc9f76c8c1068925c508896a93e5594e878483f945111ad3a40956a71aa4a4d586a3f0920c75475414885b2aca92b4b54742ae13411d5257a81d22491c35da15153a2419c10d5598a9d5f44c9425d4e0432325cb30d06705a8154ba5874d0634388500d0071aeae5576a7c33a557297a9a9492221d2ec1)
(packet 9 8 22 0x24427a2630c875114e01a1acfe53b0e4a13c87245194bd34568912b61a2449d2b59294cc4652c4b947c4686d424b9516fe234085722dcb94ea7e0a21421a53a366a94a45fa21cf14242293a4cd5419c8d2749735a3e9f6a85cc356ae90448334fae34d05521e470d0e619c2ddbd3ee90ee121d5230e94b8039134d48c33add3a9f618be5683fba41c5232253a3f82117e5255cc572031046872ac11a5d3b31898630d28300d86c7553535053a49927c0cf1f4d51d0d621a3a9d469420dc06c318fa4a235564399d3e0de1697ae582ed00d9a90b0764d4874e96a548c623a665b1fd321d49921c9f2ad92a1849282aaa7dda8c90b01f64a537d4d406c3ebc6169093e55aee999db55505192f8249ac83087b383b10c6b59d564199c41883989fc0996e1248385d059b4bc19ec68498c20cd427abe10c2b556a78c6a7b197c2182784f21e35373584319207e6b18ccea7b187d092ab18c834d5312d61227c8305947556319067f0aa3463684aba7ea82674e944afd164614e234249f4a7206a2a903491868217889eafa428ca464f94ead02392cd653a6509216b53f43e93706924c854111d773f4d123567474d60ec1527d4c96e43c2c7f29c8d98a743387942d5a53b240758e9c48d48541464b756b541dc4d2e0926b18c8314e12cc9248ea5b9fc2486b8da124e9daa0a9a672d562f5))
(packet 9 9 22 0x1e8b609c4295a3b86a5c508765589327b0d2ae567f18c2193a1fc3fc461a21a95cf60a6896e509223840fe57058a87f9896294bc454e520ec2c94e439185b4bb4ea885f09215c8c2530d1d93a4a62a91a5d1b568870be15c8c4892903f6978a5c33c6c0fd45a76490268a4af525e1ec2b919822dc1153a1c4f62daa6fd22af5465234b83dccc60aa67d043af96e7f95bb44265212443918a1e4c750864b8be9bcd4187933fc8c2cb05254cdfa1427f45421c8d192be918236bf0d88a869992628533b587fa9a6a2d94f050861d4539427f988ab608393db0e99bf438a472f495dae510a05c3598325328870f256a5c95abd8b14e1a38a3aad89311d4e942b74bc8707682a2216c2da755a10c18932195235555a5ac441baa20edc34d0872f86a5c10dc20022da1c034954c91a4356abc97a2a13e6e95a7dda04c8ac4d1d01f2b3252f5340375389abc0fc870f2e1325fa9796a88a0a971ac9f46d631678aa629584f08609cc39592296a3aa108610d228e9c296a5ead08e95ad52e08d3712e9bb0d5e8fc35e24dc25883138919784c90c468f14ca0d6e04d4f89879439fc06c08a4d134dc9f20c0e96e278ca9d4c8830ce8aa82ad769fa266128e8695a821a5e8eccc97a124eaa31311d9321c8356c1592d41507633e81dc8c4b1ec833ca5c9b923109a7ad72f2181596c8acbe263c85948d0e8da4aadabdea26ea9aa48706e8e827358ed5b59d3716e16477332189d41a422398243875245263b8874ad6a042f1204d51dd2f24529474fd1330965c09c3586972c643435bd42a8f2a8a364394288a528493b554883b5de3a23a3e959fc2300d1d88d4ad1d61abdd30b))))
(br 87
(br 121
(br 122
(packet 8 6 19 0x14d232ac25d4f19010e243eb2541918a7056b52de979487f2ba42d594f230cf410ed394952f4e84e08e7f5584303e954ab3f8f723102b36a8595c96f131434b53a0021dd056124611c77290c6b912ea6a47336352d5a8210277eaaa3e93d92a4a320ec8929406cfe470ce224fe11d0d5600e48c8cb308aa52c59115c5946541026a184352aac178ae29f1a972e5aa5065709021ae545a6a4652932908ee1dc908feab4a5412e42d92e3fd0c8e10c236df23534fa14c9513aa7031144f6b5324972a51d2e56610c2da829d08a276d3134651d04f29495d207c0391990c8c145213cacd1d1cc2181bd3a5dab0514ee1)
(br 140
(packet 8 8 22 0x8953c398ab11c4a8529cd56a13a6670905618daa00ac1134a5076296bea788123a8a5290e861cc1cae54228c141b2c52f3a41083b9e91a84b55290e6ad52666015054564a7898482850a3f8550e6648c2fa94b127c6725d43b787b1055295a4b92b3347e521541ac451f78a5e25423a872302f8f74d2d83591abf5d06b4952d7b3c5251dd7225c32942fd6abb4535d2124a125e1225c0980e4a5d250c15092ad5548c594ad254743891d82b5423d841aab66630476a54a789553c22682ab438673db0227a52319669dc163e89ad47e8792d47b25c8daea9272850d3cb1ade038871ecab2307b40a5d499491511a970a8d2e86156571178a4284a5e3681f3f4952563da5c0591c1513d2503ea7a1cb12b5636aa3ea7)
(packet 9 9 20 0x4e9927896c3283b22405aac9d5a84ad571578ae41394a08ed503ebd87b5dc9fb0ae40eca096652cf4ce23d7cb608ec15348ea1e2a893046726811529ab3d29e044cf419e84111ec20583624af6b90aca955a529d94f050c60aecb96f09c57c2acd152d80fc86a74b80e5b8574542b55823dee5e3548fae40b8578f8ff55524ab25d67a1c4c6a8a75992d324fd42496873649fb452e4d509f5994b054bc2f8478f8471666d8887f84a929796e96ac6769fa89d7cb61f4c92843188e4ab54b903e01b2b59895102471fd2b4ccb9c7a9f1103e0691fc8e3da9d6652c1696174b91722cc8fd14feb50573f80b1ccfda2b242069aa13b4a929eafa3ef14bd120d454d0427a828ec150916a82a3ea507f889338fc55572500f57c17d120fd2d8a9665b05f44a56971258b5a859809d2f4d8aad5e225c1fc977285b4b6de5c89921c976a982b58483f27c31d7c1ed6a23234a12dc7d1a51d1ed3a28438c54b35c83b9483b24a4a0ec1da9b5f78867076b34554b65d6b1ddaa2596c3d82b01344ccd13b78433984e2380f5fe569693e9782ba427a298ce59c0b9fa11406e6b652c6aa9ed3d2f2b96ede06509026576ad4f23)))
(br 133
(br 120
(packet 8 7 20 0x15ca0823284b34cab490a2a1d5fa969db4904e15ef61daa4a5ed20334b96e2a2a9623fb275503607d6689b0f1f02b2441693215c1cd1469254b5a7ab68acad2e0674d47419e0a175058eb0d1325421bf432c54b19ba363fa3ee94bc598add1813cac9bd5513c38b5032de6b76112f2b46ca32c5131fd496189f01710e26518e6b1a72ad76a3f0d09e9ba465c48609d628e8870ad46d849793eb132682971cd230a6528a9f4388bee946d63254895dcc90ee24acc22962c291c6526f2d4bd0d4c89911a19cc9949643b85b3dac4b910495c1433a1d6af5075186430ea8aa9a3a58689a24014d241469409325690e48ace6e0ea4cdc44cce48984394a6a82a3a9bbd40669921d37a6aa28e90296c34a9918fed1)
(packet 9 9 22 0x63c0369f4d454d15bc21c344905c275ad1f02b53dca00b1dc79cc6765c5b455131dc7b5353510d6b9580f5851386a5c4d69a8f8b68a820939584e74d1432b61953998338980b25c77142256fb4d1f5154a46944ed73746c50a9216c4b8753bb0e1a92812afe95c35c253422a74074e6051a0a9b2b3ea5dd250448a84748e982b966e09295c15a2fd0fa4bd37728ad009d3d6f4bcb6c9c8d69aa809561a26899bd563e28c04fbbd4cc39ba864a03c219628da3421c14b504204b333980108e992448761c45274953849791ab61a245714748682551a73052d5d29685b112c31120768e9ce6e17e4636a263fa85a2ed22a16dda2b5392c8574752d01640d04fa4dc409aaed8687344c1fa2a0362b1cd66b1dbc0525bb9716b7a72b0a5e5be66abb26bbab607e84884b1f714d6aabcd3c8ed8c674b5935dd5b21967234b80f0be919669f1020fb4f4369a1f43e96ea59b81b91a3410c75768fa84932b0835a474f4f90e2a566970be9bc949ba46d182825a244bacc3326426481a0a57091460cc8d25ca20b69187184a06525907e4c807a966e91ac56a2d410d4619e66c3aa647082ad810a66992d69294c342180f0922b9d45f918b895d77109a7afea0a5f232d4894751b1fd252d830a829707f5b399f44ca362f80f4bc1dc4d2b53d051b4734bacd92f5))
(packet 9 10 22 0xd6c11421653518edf234ac5f2b55f4cc3acdd492ad2529c28a6e0b78f1fa3fcad3725d8204d428ca8a34aa23ba127ea223e94a4493a40b960ae91821147f5592e28420632a09124ea6eb3c8d153a4b7445fa2442baa6ab9094d6df230b24453582b052572891cdc4ba744106d576245f11585494b75647b56bb42daaa57c17cd69981195d2eab2ce6a09c54d56570574ba5a7b4240e67256a13410a2d52c6520865aa665e5b85114c6b042848990b37112ed14866a0af7176859234556ab223d8339fe820e43aa132901748e9ec25b2ae11c8907d2b6aa9ca354e4302153ade55ac646051a0da43f86d5bca7b0a6b390fe2dc389167275828299650d2cc3085353a66a296a58ca430c141c4b194c54389090420861a6a96d4f230774109e64d4e8164bd4318192461a08a81948274ae0a10d510869590f051eb292e55709d49154a10660e9da2ba5e3580ea9d6f4bc04c0ec154e43b08158d653c452f4a4b21396e97b49550b72f0663a87b58ca51f4152b8a82b0566ad840990e236c202606cae8d21a9c5384703f22c14d548553b088716af52c8aa8c8675896613a225ba5ea8a9339066c988961857625ab0be298f54f69e6193a6aa82a8a5e5b53b2646f1)))
(br 91
(br 121
(packet 8 8 19 0xc292ccc830c60c2e54193e4dc1d88d7489913ae9a8a94b71f06a44a2a207314e82b29515112838e9623e94206298842955ca96c7c2da067a881c7d22ab2f9cc0e2f5334b6264118214ddea9d35818867788d71999a5d132be42542424c529f130362f8a740d1af5475159196f47c43a3e1131f819fa9589984a5341069af96fa7a872344d56c78870a791a2a4badf1114e0b6de09d134ad5694c2458851a0dbca72c5211f52d5261225e26928a78aa568ebd56a21c0f82fd45ea95a3e74a0421e3eb785f0764851b6f7a9fa339ca3ba2a89aac0b65310e46315250f27d5989603ce67681f4ba748fca60a2647ea3e9d13b3116641626a110e1e470aad13252c49705648ba448843c0d135592e4f906b7a765aa9690b45e27f)
(br 165
(packet 0 1 0 0x0)
(br 157
(packet 0 1 0 0x0)
(br 129
(packet 9 9 21 0xda4fc8c0fc759188d3fbf44f87f0fe8ccf646c55ac434839cad44f84fc35379191f8cad6398555ab541cede08d510da3da749721aa19fc274f841d363e89a525aa6668c143fa26e10e68e95a44c0b90605841a734d3f8bf1f5583990c2d8bc215069f9b84b9fc41a9a1ec492e5121267a9f4e60a97bb416cee53819d540ca275158ce92d51b354be2242da742752e1d4e948ebf3912f1d514833f8538d52d9fb2320ced25c3a44627533504b64185b76a4a10a989b54ed589f374f87327c94aac838fbc43d92e1f4237232da9c972f88d0f68357c1da06de241dbd5f2dcdd4325d3e29c1d94e5b18c469576f57c8492e9127d2f25d5f4a4b13548d51646788d5a8dfc1233141d0cb91cd1b44cfef50433a51a107313f83cc2505b087348c12ca58288591a6212d3748c5ea120a1ed318fad46721a06e46974967a048a66465ac35255690b0fa8d04fa08110f691d05313fad5ea1d4a548c20e631f8c87b05b6183ddbece7f32897026a0dbd56e5)
(packet 9 9 29 0x21c03ef197a5c9184bf572307691ce4861e28f98e36a9af6359fd370fe9286127c23662869fd370a98f9130fa61a7d2e09d4b9cc2cdbc795dd153452344d1f3f84699c15d21a21341d9ce6ea111f2568fd36829b95a86ad49287b86a2a8d842a5e6e19a5abba121d47f8fb1689c15da27c1de829946c098e64188ac4e5e21298a538b58c874f0cc3e97c8d25f2d4548719d7961d3944d935dcb34750d91a5c219524b826d149d4f84196691d552b434ed4751b3452d3fafabb8ce92a27050670b29c8f65b0f60e3294b9cc3b83f2a69e32a0d2546cd144cfeb50434bcddea13296a0c1234f4bc4c4688d356a24e9322362a8eba51b1064f80b9fd2f30e9192e99b0c343993e20e3e0ed2f899525aab43c82db0e7f86a3e89a46d103f4552f630ce41a5e06b4b97c16d39489067f095932cc828fe9f4dd3204e17d2d3fa0d3748da26abd5e30b)))))
(packet 7 9 24 0x414788b372a727f0b57681053382992a7a3a9d43519a684312256bb456863193590ee505a65334d111d214f53955d67434a33266e017534a444a4a5896a8ed05055586d0b59aa52ab78c0c0f8c60d2989ad5618c35aacce04c1b55181a0aab3fbcd3b56d4b))))
(br 143
(br 87
(br 165
(packet 0 1 0 0x0)
(br 121
(packet 8 8 15 0x2ac4499ae14753b03b2ac0d48f55adca7a0810a341f57207cc92ac9f254f9929e64606f2330633110beaa43985923d5691c554a08a7323a50adca756891b84308131851a38ddc16d720865c94aa09846f55add9a0774146437a468ea9dab011721ed23469231191e5491151b45566ee0c2b7c8c3d81303a8e9bc876a93b875dc8f5387327c8911a13a87b7c8c4490110acf458e8b91097244d151a20a4aa1aa29091eab0c2b7be56f052525253d9c8b6ab409ca59eaac43b54c98a85c9aa968b7535354752d46c8c0c3456ab243b1cc2656d8a87d6693a9a8491668aa9c876a876f150e021daab226b7b047b3e5230269e8892e491b563b330868ea8a0e69b182abb69239a84353a871522b2107e463782909ce6895c93556542c5a26a1af64ca527cb349a89590d564ad9391889a84957c93aa1bc60b57)
(packet 9 9 18 0x1851517ea722a48e0b57182033d5f2661529bd36ab982b0a36a9b36848f65a9a31582ba4919420872372909305334560aed0365387565cb78a8378b7b5aa7054352f033a0a5116e6a8138695f2723abbc4272a51a929ca02e72848756694a13e0aa7a3a0e4b75058357c5b8133b525396422ce72b387f82a9e8edec5619c91a048ac3491abe9096a4c97ed5224448b78aa72a88ea4cbc4c10813391b372195604c5089b02e6eb50338082f224d114eaf0553d254bc57136a0a6e3086a914ad47552848b23c8478aa5ec90d209d1e40537122aba77514d4a6ab998911498aa0a8d12a21c09a357f0d34437956cd4854f0a6ed4a4b549402eae29cb704609d1af143ab5398dbe45b83297762eb2c30cd51ade0ea1da1ce961d0e6e5f98702b708419ca1323092c260ae916612ac35a81f15a7315a8299f0e1cc02e369cd366e2344a9a32d424143094e546874de46ed324219c22848da1d86144874150dc38b5112a4a728107b56b55014150d4d54f9188901633466ab65b5944e6ef904b439137c84093e67cd8672cc10d13c1aa69abe66e1a211334529384ce9bc990c44835224f2475a258a5e7ca9e94a8e4674bc6af0b)))
(br 81
(packet 7 10 15 0x1453113b010875a986ed23a10f313355af11779ba3cbe8720426144ce4ab2680a1a3f95aa7a52e51d2052f13a646b10ce488790fa3cac499424812353603c0ad294141654264944de478be3fdfd8610484c8d0ef9)
(br 129
(br 91
(packet 9 9 20 0x1b428833a53399eb143083f85f404aa4068b5161a26d53451505b61c14b503394f51275568c8c28ec8c91d05214e4ad5bd578092574af65a8813343095791a9b1d3a4512648ed05294860a1067d0de29d335048a54aac3090a16c1b59a9891556479e62af31325c9c23385b3848d2e6a224a80b350d4150e17d054944ccbe8527536749225a86f0ce54c9443ad417c99c74ea5aa4acd98bc4988438615f9432380c24218f321246e62089468ca68ae4ad2162a9488306133c75391e4ad2154b41559311075307e66a6c98cf45f1846546c8eab5835fd135a93e1066192147441c2662890fe8e8b984c54e9194d1435295f833a249b4f4b90891bdc25090941d5450444a759af32d5134a60a1fc188b2b680d5aa2494a731b78bb436880c559a0b682b35c28995a9887102329d9aa90f2344892f93e41a941e485558e123acd2a5317897ead0fec5338892b43f8131378aa44a555c4c5fb0c4c5370caf1aab34c50b6b53842dc16364c490b142faa60a45b7897f1d04b5287305e449fd8a475a21cc151b17e66b56a22fc19c0994341559254f49e93666a0e0a2d87d5f81bd4d6a68d5405f7726d435585b2fc08d0d2f9493f1d84be44e8554945fa0a7d9185b02f3fc8d4d2fd8610e1cd3648d4b410f28c94b293147108f0269b97f6f3988f3f93e79a5e33a46f90f62d8ce3f80b5233746d254549db6bb6620c5232943298a5ca4a98a524f94e4e99c46d5c37a467f4bc455310974d414da7c8719491a86a8abf8e826be4b9274b513a5aa962f06133a6c8aa6291c643182d05a7f3688798816e36a17ca028683927e2aa2afe12065569bc0ad19b788548cb63fa843693a17c3093a8730c82096674d83ea7af948ccad086243633054a5c2e5)
(br 83
(packet 9 8 28 0x2953903d9885b46942688cf2300f374a513224872fd41187052d480a4a8a827a754a4546123433a2a82d15298e889026278198c992c502722b0f15254a10dd2121d3770bcc3c9622257e2b56a869e63d8813ce0a4389d64d1a23466d349ba3a3351d46c557f414f34a686244cd13607e7f23c9f19c87448f6235418dcc42f84933553a0a6f154e66a30d8711d5099a9d19d2517d39918618409e49d46c8c508b3a755aab1130570bb45885f10a2b56754cce3fa6c918e89512a0cf4531a52ad2c54f7096a0694da7413c870246192ab47096acd020a6ce15fc8d4ebb4e923e62f112219c2bd4536234a50c211ad3dde2a628ae789528088697a52b8817d1aad76c6c378494d6ee874bd931062a3264ad3b06588f64091e78820808a865b46ab5da2b9e42bcf464d45058983511f7506a4dd532dc6c62d44d14a53d6185716c8d04f42bc52907f2a53616cf1414c92fea2678e88083510a10d7f54cdf554055a58aac13e6ab547419e3b0510e1952f265365896af1668570be66bc5414141fd567887f46855ab437c74c5414cf5106a2e832b162a829e487708a5089c38a548d54408593160a5fc740cad52f0094a87f26d7f5a922c984be426c278274c51a3d8faa7902195f28d8bac9082a14bd8a076870ae2f8dc328529443b1c50e0c4fa62a9e2f88740b0619a1a79a5ea18d64f5a89d08a2054a7c93e0a0562f93e3713a18d513e452a75924f6188cc55313e40ac5f27c6e0bec927b0cad70843065449360169ba0b24fe80801d3b353b42dae20fe4f91a339229da6a24126371511a98c7443936810b65755746c8189a6235ad697a128ebe40984561903294357ee5)
(packet 8 9 18 0x4b04b5c93c0d81b236621d412d724f4fd549182189e9b2e52998a2647b9418e26c93440e9ca4e848be5333b4ad8984c53ee524603a9b44d82ed3c572859a21144681323e26f921280ba4258a20ea1c63a9b5595aed07c18e2604e3a948a241a8a56b941b861808308d69f729e20271d0da9193e9d11e4f93644a0a848fac107d9159cf176ae6ae6706e2d8d58088d11ab90b91367533a7c2d95a01cda4099c734e8372121d6626716d821d9a2a59aa61a523fd55da09b768ed36c95e2234c92543985d46daa76a842dad4318b6ad7c93521206e6330cff2314216a035db319a87f918caa593e8a92264a24469360823aabeed20572569b46195b290421363aa26b9338b6c104604608e4a8addd578986784a9639986a8be5ca87)))
(packet 8 8 21 0xf91bcab438215dae50de80bc5353a4d14e4b12b40f9011f49137861113314048f1c4b12a4f1494edb0835ce5a214d9208e8353235374ec5d13c41404e5494c904607c9e6b56be4c55384514f012ae5592113b2621be4b75f876acc3387d4350159bc425c14b509619e6a94a7ae51c2cb84b0856ac06be19c539722e6ae9d98d56b7053b9531808491525330c2348729d5cb72adf2bf5fcc13f83faae2ae599ce6e5fade171b))))
(br 95
(br 155
(br 173
(packet 0 2 0 0x0)
(br 129
(br 122
(packet 9 7 22 0x50c4d81b26dfa8cc8ca1c2d133947303f2f52c13f3ebfa26b89a25a9daa1a5e41a172904d5070e0e74d978459d42ba5f6309e279482c89e2648d21ab5da9e8439ac770ba1f02f439864dd5c42cfd1064ba79364f036194134384096e9f2a586058c64194e1653621da26791944a78b529a67859da90a5e13edeb3803a1c03a9c1a83f192dc118773a9865b9fa99a83570694969e4d93c0c5ca0c48b90a16a68818dace67918072912b6829904b48a6297b25132e4731164fbb62a07c21ae207eaa9f3260ab69b44a8912470526529548571052de469f4e8ba3b90e22d6a899aa3c933154a40f8e73366c9552cfd53d215fd23275130b6a70760ed6139d044f0b6b7568912548d1293e92a4caa485a1a39a82ad0e2d52159201b310274d4c935c8d2f103294f54357dca972364551e2a46880eb45418aa46c61f48307a0f498a354da7aa6aa4381342d6a31a266a8870873582744d1b55a440b4d6972a4b50868aa36b79cd4b5684d0e6ad9290b46d4304e85cc461a831520461414318ad54c95924a413c6c0e6ada08e31520d2357dcaf9)
(packet 9 8 17 0x2d47ec4c33a324652f4d0c65689b06d64a6b0d4ca53312c4b911622c45b25860d6da489568d96a1151b7ea9c6a95d5f3448f41626f91456a93a21d6a97aa231a5255a6686897237590ba2190a4bb548a8f1509329161ba422d3e13a8d0d7254349186b10d1613c1b64a86cc5825892a97a7c3582198d0b2dd4586ab4f15c8a10a1b89e6168692e88b0eab936378e35509a21c54773e58611a8b1320ea33459f40ba1c4598c3b12e2647bb42787d07c159828adb5355ee2203e734a4a2aba358c8056949ccaec11b497869f21196a8d0864bca42291615d2f114f54f4bd5f4145581199c9746b36a9a5ec1087446629788115d2e445154bc86a791eed04e55b5409c21abb2946d4eb7a5eafbe626204a9a5f1320a1de9f23117152dc218fa4ecc42185710e2613c870dab78691ea0bb5721ac0346ba6abe670dc389151da7ccf4fa1f2a74cd6f989026ac4c1251b1912e48c974e9930d0ae8f01c9531589a3286a3697ae42c8888c68d4f47d1d432c14490c7155483f07136a2a9f5cba586e5))
(packet 8 9 20 0x1904f17a2af93d4970637e813063050fdafa2d4e430263792f7b0ed2b2ac8f0338a9150ca8e86572bf4475fa5fd6f8abc4c1bd48153d163043291595a3a435c2fd08b8e8170f3157e88b82a9e94bc4bb929476d2f54b957330ee04d4e99b062be29a0a7ce0cce09ea71f37f04cc914d4f07c2ae0ca130404651af99c871b033918e93d4c208c1ca2667046878a81ca46f55491e434219e5554a62a04e62408d6a7886a763a26d1d6aa0a5be9aa0aa6f11133a8d521d864c40cedeb5c4d1926ca9ad71d07541b88794744dd5545455c21f60a10f9fa6bb421577c7a9ea689b07511e04a362a91a536f53eaaf50575780996d8617aa691af6b796e0250e47ad6e94b842ade51152918e9b7b0c19abe370b)))
(packet 9 10 24 0x9513ac321aed0da03e1369a9490d5af51e2e93044e8ee142e176826d8c2faa5ea90ad7550d63569a70c051123cb50a95de9e13a35686bbccc23eba1dc0e4eef1c39da465155dcb6c3b1abd1b0f14554e9582b8f10269d9c2a745c545691d5fd0102676a3a9d544324e186c55e2264d123c3c6ab0d7aa5e66434b73941f4fe0b7aaa1af54054f1509904e3b817d533b4a4fe530268b24d4e026cb9fd6e3abe48f306371315a1951d44d1622525434ab8ad808ad14e45c352f1da689112a25d5a5aa9cbbdbd0b989625c85926c9745425c8b5be26ad13e2de26d57c89951411417a169750847ac6121fc7745572b5b54b5748b102e4b9d43ea655f2e44342756f4d3a93355009a52a74ceaa01d234a572ad1860bd0d4c4219d4ad4593a60a6622a42849aa8ac75da0b4ad09d45d5c04c468e954b0d1d44cfe970238486303b92a750d619510be4ba0652a713a063431d34148e124242c92e91a74a94451d52d156185f0bf295c95ab77280b2868b0c3458e7570498e92a429da8696a5693a1f50d06aa0be51548e9a12217cc99a9fd322ba9cab9418aa4607c22da23b682a5c565224a2a97e2a0ee468eadaa188e769376708e01dd2a5a83870bc2cddc1fd16815444596af1a69aaaf87303656a4439a350111d0b15cd512c590969f3450923c5dc0f97cb645a64b148c39a6df2b706b15b0d62e462b4f93a915116075338ea046481b2ddaa13421bc4d58ea2a769f2bd91e5100a1cd163caae729d69a01b729220132bd9e9a8104b3f9d4d52b430f2e12e16b71ae5208e4b01f99a2d092d49084b30e469d021afa9605c658aa277701a38a16d54ca5deb03))
(packet 9 10 19 0xb47f01309ea7458115867aa9ef14b4ff1b0aa5a813ce26f04c4496709e5723c0f8f21d6a37f264b5389014ea5de28ca13332cd231ea0e586a267aa2a68abd1b968c30338dbd5453a5130fa8da1aa1b2eb396c9b91857d140d55f133d55b45563405e292a62599210be869d34301f9bae63c478bd42ddccff1b0979692d0a23365a2e632c0d8ce639486848c652528bb58625d092364646e3695a1b2324636c5523b1a5c39a361cd32b5334f92e4d17a9572c6430ea1464273082a16a9da4e99a5aa1ac3123433e5e2af0e6b359e9a04ba92c37a81f89a4a84a1a95d5c8689cc4d1978ccd1b2ce5229c2c0fa6294ade539c24b9f2898329fc38a130d202145aa8693ae93e4084b613486b9616f50ff1d5dc16cfee10b73727a2664a295d211c85aba99a4a5f7293a9b85143586a122280a62445154344ccc5d27c99a53421a9a024ead52642069b410aa45b44b12b4b97a87f8ea354b919372da0de86226ad9bc341fe5247422c4d5af9197a58430e627adf290874d5dd5f25d5af52528aba4278969e9291c43f9dc610dd1b18d6d47437cc4ed235865281ecad1f61741287311554b474a77ab956a1bca713a754a43f88b25d3194c4c1bd377c880c3427c95775fe6202604e524f04a4e89794cce3a9b09622caaa74b54761a1fd52b7925809d20a3230feb091b318a34d4a5aa4356f68b0c988309a244d363ab195f8680dc8118e3a205236ab5e53d3602b5a260caad475f2cd0fe88ae4458454f5f29889b097aa9449191d48d0a32a751b1e61ae1216b3a1a8e85f47417d4e10cdee14054125c8d9888b0a7b9c6c2681d012e153c7543041b3ca42f816c4bb9c6d328e96a4bb4418d4f255069a89bd5e303))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck8 : ClosedState 218 (0x2000000000000000000000000003020000000000000000000000000, 0x8828828088000000000000000000000000) :=
(br 127
(br 87
(br 124
(packet 8 9 18 0x17ec30c688a97370ce8a96a6894a4deaa1bd3752e3a958a311c9d04b54b50942c42c87c9831cd437a36a5d556aad2c52f26ca75184308f4b29d871f03e91c6bafa5e2b5153f44563e5a91b6891e61ae68599c770d611c5745cdd2fabc4c5588d8e92d0d619d93155686194f214545062a46c7346a16bf6a86f669370107354e5a426961cd13ab89f016949fb631a28fa2644cf6ada1651d5d0e28c21b0b3542cd51354af061aeba61a172d1a2fd3866e4ae3a1bd2903ea9c554f0d10d9590d1ad0b9b8ce43ade25f559084782f4d8673261670957378a8534552f898733254b4b52b4e636f5)
(br 138
(packet 9 9 23 0x8b06252893d06a686d343794610c1d5173388e63a1a268da32ab0638e833051b38314599b411c51a04739d6d0b4c962b512255a2ea18fd49c8ba082b50c30e2e9496b1d58853404914c891858530fa7ec74ad25b01464618ad8bca4eabf0668b84490d4a0cc8cbf43aa34b5624ab54d2f588674be021875d2d48d08628e8629e4ea5d9c89a1917a5b46c8b2a29b26bcb0a3d96a80a72968fe23a268ba0b24908c98ba5e16c31936ada6a0742c55b4a9cd57578f8435ccab8984312a47d0455817a1c7b1fe86b503eaa817c5cea14d16c2a26558de3f96a9c9fa1be82c927c9b7a811d1f31917875dc8fa772726d138cbcc30c21ad4fd112874dd0b1ac7b346ae066b90b979a54585112651203b6144446c757268ad63e2342b90e53ad6320d432aa602084ab0425ad040e85d24652b10660748746b244f90e9924f0b344a189107294c75719ba4e4381d64956aaac227d274c9d5ea0cea9087a5d0c086bf4deaf130893f454a347521c999ba360c65e4fa42f511a3ac9d1111152d1a37a3a0c4ea969a21d5320ccf6c393e979e71f02e7ac2c28c655a29c9f06b2a94346e260c49915393cee3e8e91150513b3ab48ea6a97a4206e33012c5aaf10664f81acba892e3012451750ca91e4754e4fd5741888b29d1e448b28bbd4c127d92225562941a429a7e0b1903a1149f78bd421c351142d2f45cbf4a90112154d4f1911b47e028ca6e53a4f053f40cd55539324581d2fe2e85a36f50217a895aea2f0d24eab46935035a188729e73190da18cab54c0421c359ae1)
(br 96
(packet 7 8 16 0x4ac0b46f33a04a111d06661c9dfa3bc6cc2938e67f1728da4f1f08b371ec9b828fa90a349591f0868d4f88d4dd05465278e8a7271cd2b2ac371145944d0b7ea023ea948694d4e48f88d9ccb4ceb5061235d288a2614a5ad5c77465271fe3a24e89a567f226cb839aac9993c7e0a49d137ebcc14c29cacc98c84325409a87174261a14717425fa9c9e6e1)
(br 82
(packet 9 9 26 0x23b2714f4d14e84a2f0103e438861547b010ddd21a5a4e4753a5a2d8658fc651326e0ae53cdd0b9c845cdcabab93745c07763a19acbbdbc7b64c6705acdeaf0b3ce5a21cb502f6f12b61a9c299ac9f3450b2ae360d6ad84715c6ba99cc21adf4345ca307a9bc2ca703eb7bce4e08b96a3655d5e262ac93c641a9f46b90bd4299168b9464f823c7c1dae6298e7194dd173cd42405564c92b0338dc0426b2567574750861aea67314ca38286322c5181d0d65b93c5c2bc6d0b484ab7a85b42d1b2adfae105e4f85306e91ad8fd0891de3a1cd6f47ccf415595b4842880b4e4f30ce95d3642d55a89128327484892a48122ca34a46b42c97836a84f593c742e8928108ea13d4295b49f22ca342d1a21c8d5a828a34f2134d6d295247a128eb544594e084950a69f509561262e51bf415a4ed144e320ce021dc548f31f5bc7b58c6b14f5109d6d5f4870a16182e86284d363e21a7c218a70865b93bcc5a51b014a60ae9)
(packet 9 8 22 0x80828c666af114221c538ca02e105161a86444adb89560b31947cab799d31d1374ec8749c40a1353399e6fd152b1a4e398e958d435591724e0851b1d5a972808d61955f03e07ea626586a19dca7788166328ea2e7350cf364bd42a9e624f19038b4656f15a8a13c4d109546ba48b384c97e837a54f306b4e435234fd174ad29e3a9a9c24cbc5176680ff674853b21d39285351d46b789c3010862356f14c7370c6419e6e474339ba969f086f3645a35ec27939365fb064c87795a02e90ce02c2eafa6793853708af95727799871f0f280c5e0a2821ce17270fa5581dea32b0a6fd4e5e223403952649f5432ac0f9fd39244713a46b2b64f1d384668b237801e573d4bd394d696afa8a4a9c24fa164595635c6c199d2438539ba828b814eb6539e68d27cab204751ae4e14d37197a9391e72159c5143e97e7ab0d4f2b42c798bf97d5c4da560e5873cc7992f07a50ddde32b47d4e0bd0e39d2c0e961d4cf303fa24f3b3a3e53987872d8e156c789dc7a92b00ef382aa66693a56a9c17a871f4b42b87719ba696358245d2c31cca18cc7a9d446ab4004c9318a6384c953a850b5fc9cf74d)))))
(br 129
(br 124
(packet 8 8 30 0xb611e6f8307d3f5828710e8eafcc52d4ad10c3f5e22951d5888d5f8ab5aac2438075bc0cd561e66ea999d5a6281f54c8d3f51d4c592a727a0da73434d57f5bd2f1c442946a759cb10f37105d6b0cea90d33d1555abe84394e4ca6da2478fe708a50cea881299de2a78e81e4e156d0456a3af115b3723d5130d9a859424bc3e88f608792bb559acdc47d2d4f57d3d6284f0a2572435108d46d39aba6e9ea1c7897e6717c75425ab1f09e1bc2195a9ca9aa79b88b07653906875a8a915219d0b46d23634743ed548701f41ad418c13f2f3746cd607c8d9526753906a5a16ad22690b557e0b55152c1465f1504297a971d354830ef0b57d92f5)
(br 122
(packet 9 8 17 0x2162ad4d4c6ae771a2b1827ac51633986d7cdc5f055e5cd7172632f2743795646cce08e17e62999388b29f4d09e90811d164f8a92129f4dc19ac0d8751e63264c2e6e9f0be19c33aac4a4994e6628cc2d5a23c2cc14ab08a8cc55728702e08d925680dc2d3655a9679a2e9bad44390b8ea428d89d938e68b88b21d2746d172f90d4c41c4d698d0c9b2a51942c8b82755c4fe0cd685cdc0fcbe2abf09a4e7f29562629464491e4090e8ba72319315bc23e1c9897f2f0ef2704308ec58c93958e4f3723d3e1dc0f8f25f07b2381f59c2a962bfb7a2d5a07ca79fde608982ddc8c842cf57f4669aa9c9c54d7d8ca42224a544d2145ea20edaf94ac210c1e58b194a4a3514894c5178a8a559e7b373387d26e9399d6f4bc82a7294da42d9564596a49cf641512b087d8697e51d34219168c81c992ad278db06799c2a08078b9363195d5a5279ba1b312de8983f1326d979e631956ae9fa8b8ce00b94a62679bb2644c5592a7)
(packet 9 9 17 0x870652b6ea60ace97d0449c18a92a09a343a68b961e2a11aab4dc37a7d82d5a52afc141184e60cb7c9d3e08e6e45f2e6b47b36319923d9365a8488f652b14b100b4166e8b538a88472d4a713e4355907435ed5f8f8878ac6453a160369cc75350f2a890e93b5521449130ee06eab2fd6a7eaa250aa685a9b1d98bc413a1a53c58843294cea70de2462a17266c563f415588729c3a9165388b56c348b85511a9111a6728d31538e68da16c5052a454e00b1506a9f588a701f1bd1ba09174d56a2ecd8c8a70aacd788274dc87233391823785cd054f10962973558fa1a45a7ca345c3d9273fa9e0a2540fa8c35ab42faad1718a22c84c7e0a28c7d1570922d3786a827ea7c0cd4a3f4a54e8fe17cfd5687b07f46c5416e3e2463282a6f0d2b54f62952a764b845389512a9f608a50129468d20e9a94c64b52221994655a9c47c5d0b1cc7b215458c96b356287b1530b26a1b56294cc4178a72c43a85161a84838c956a54340d6329b887aa843c6d274fb0415987177e84500bd557e6296b270be114c579c7d3945c7988729e4e7b2128c8672a421ad43ab189f8da2f699e88516af38f86723693a3e215429fa894662a264ea52a50274dd56067c1a4e46ede6b141b8c7d6528d3e9cb060a2a433a2e17c874dd458c8bf84aca4ab0297922890c300d61a7c8726e3220e12ae93a48a95aae9)))
(br 147
(packet 9 9 25 0x2f9e647052d2ece4dc3846f53ad9cc6720c22447498733cda2849c211a6e419821fcf30fe7308c6b20c3fac604e490d67f79816c5abebe97250916820d6799cd1b4681d29aac20ca1568938b8ab8485e3f8a10be8ac7c0ba16415214d50d9cba4648c9988311f54a44bd5095a874a16834c91f1f4ab60a8c7b15610d094643562a02e32f1106225e217a323390e3b902a505646b04d5214f14450d2660a1385f85a92e905f10d32f522a20deaad5181062a8313b79a865191299424c3037418a1106c984c3430d82244b92d90698a1643946e900d952c52c482963414cbd414e0a225e204d82619d25096286b44fe9f126c3834aad539891211d537a89174b1640829ad53122a29c7c236d50f70561ba4e13d420b4b95a86688c6b7af69d912b1bccfe1aa50ba40b9ea74ad4ad47d7f2153b174993f4e11e200ec95a95a2454346cbf3108a5a86602cb5028d4c163f9bc547f5184e9235f2a6f552a9c225d2298833d4508609429570c2450a5608ef58a80e51a7560b44ad06e07c3d8651d5d27aa76471dc894dc874253d49ad45b32411dea0dd0619432a0c0fa4c0ca5091c7705e8395ba4328ad49bd56a0671526bada0c2893a9316c3b0765ab051b47da264d4c0dcb18c90606ea111a8374b0c44c5ce6bf)
(br 141
(packet 9 8 23 0x14f0e14ee6558ab50e3e19505244c9b08fe85d041d4c6d127cc315d3b22c9d3144f8fe3d40ad1f37ae649cd5e2152631cc8b64b1e3586498ce944cf555ddd1e0cc6f0de58bc43faac8b0fe0cd312c5e20ea89a4d562baa645ddc19c8e37853558932e61bc159d662893e5e29f3b8470e601780a8f2e7f0ab338e71f22c80e0c61cdf0b03e518a356ad50e53c3980730e968b0a614d56675f9435701f455725f95a668573541ad92558210be11d4b0533aae8f1261cd2d8aafdea0cf050d69ec04146ab0a360c158b4447d498ae8f05680a8624e62bf74c5d191624056f101a1c5cce042428855599eee0dcb51569d23b179898752c11a02a308e5187c0573501ea6d4c1869da354a8ae1e32672652945c7f16a4782d8b59da6a9599d4b050c66188a4080d4c4989873fd2c7a1f40f8cea53093e4ad5353c33c5d525f803ced395c5494a53145e2a55b25217a804b2ed506aa8b443455505b31b5586568f30127af54448f3f4ab2821265e23d1f9ab3e7e80558e531504ad0e7a1164cd36a611a5ab466a8fa3208b2669b534d5aab2cc5e23f429428b0e529272b3388fa26675694240ac64386f24c084fd95ddc629fd562a42a6268b5f93216d4661d0431809b0f8155501a692f47c8f91f62d562a31428a735f7a9fa8eb249482db0f358f8a92731d3f6264d4339faab266624f929b1929a6bc5f2a7)
(packet 8 10 16 0x474b523a8bc143156a9bc843293e4142089d0e3ba2e588ae3e8275acb411e5ac2d2145cab9684301f42d772b87f15c8644a5ec92d62a86bd4092c58a8a9087052ad377a9174ed37157158686f4050d85942e126e25b090ce86ced560cf374bdea8fc550d474ab0ee254878fc25ad1870b1159257c3fbd47a8453f89d6af910623e3a23d1f988434dc80963219bc9bb0c992d62a23c877cabef100da6e8ba1ac60ca8bb0c1697917a8a522fa2a30d2f45ceb1d1578bc052620c5f8f9223f8c51e20bc78d3c4287178b0caf374f87a97c8a8451924195deb1730f370be02c4c9e62b1f0269bb05092de7aa020ac7f17e3e0a211ab541c7eae02b288de6ef909d0e1fc0fd8c038fe04c09d9cbf31117b381f3f88ba5ec9414b17085378a426a8e19ba228fc554f4b)))))
(br 139
(br 87
(br 122
(br 100
(br 106
(packet 8 8 25 0x412647d002354f56f4a5228081d46b22c28ba82a569b8ae92a32a2a82770279c56280919368bea2a2c5906793a8cab00b82a161e48fa586d0431dd0d0b464258da01b01b7a3482aa52322e664142142e4e42d294d4084869184a820946d0561f475219e65591e9124e1347d4346a8d7ea5c23cb6164025412c8fb6f4681e89f4b0364cc9d192356d2ad372446b3181bae82b0b68b2448f0e73342d434dc0e88293a5d874640394e8d7e85f22d52a51320111f56da5c25131bc4348c08a046b318517ea3a86a0a97a164b8410cb1954552b3)
(packet 9 9 21 0x104ab46c2c56a46a02a895b8905aa5a36510f21452351537459121b4c37084e31a968090e1fb3746807a24ad03e246fd4495a57a085f08aab46c088ca08cab4ba4656e24118ea52a02588c63695a8d90e51a196448d2e2963646c6d1fa9ba5f1204d4352c0fd2f408a525d4b27ca499a1653c6ca215c22d628096c30827b0d5b408e6970877e83322d6246c8c1a9fa89b79092920e49f294de827d12350e5255af697a1637a023981cb9421aad2920403ca28e87d2e03d0e3ca86218ea40a465883ea44ad03a70952a55acb51d4b133d9c3e9ca4085555de46f998530a21f5fab142d2f57c738d9ac06e520660ea3666a5a0a849228e8d646c7109efd4140742603a8d618e635a5e9a2653700fb38ea2fa960ea362a24a320745b04e0d6326306a0ea3587494144c679aa430a824922415d4679b842887d113199987d8dab270a16fd266b8c4d4a55a3c45919468469dc11b273b8af6f1acbe0b413a129103a2cb3e0d4861c41d70a34938f2b52acad8a82dc2cacc8c29cb6c34dc6f454ad1cd334746182b05ec3b78d699b84ab4bc342440ec764e0eb1903647c748ca034148c6b037155acc616c158e693d04c37e83985813a4e244811a9f52e1cc059fa8d9019785f85b0637a3a29a527d0c2ad3cd5223d2f42c17a8a43ab5c2b3))
(br 114
(packet 8 8 17 0x890fd53556911560854b0faa5d5c9d4ba4729156a68ab4852e22c7ed044597c5f8152de820b20c61a859c56a1955248a6e8991e9794a0417a8204d0b076ad968409c42f80088635a172938a5c895a83327556990819e85b89a169ba66448112d442d4b47d84858119ac85a3cad25477aba972901ca74dd2e0c54f0728e9324a91f4155a940d9351851ea54565a15d67919163794e3e85912223e3296a2b6f48682115138e852a9b6f4566e024026de8f1f6965689986a340dab61950d276462346b08f25b0c479cc9116d835ad5124ef329d374b81d11afd08791ab440ae4495ed6b5fa42e1)
(br 121
(packet 7 8 16 0x713f51349d2b0ae24efd94a8b192520a2812bc8ca081a9c6127e91e76a2643aac1a8739383126439ac4e25b91910e26b505791b1608699c044ea267ed040ed1999a4f432c81abb4fd56d4d16a733e85112e55c051e2e4229c315919648f46438c854f1ccad474a71f6960872d74a340681b10cb60d4a71dd27918434b437c8d5615d3311984ae68f052b99f527132e93b4874b821a4e43bf56692962d5)
(packet 9 8 24 0x44c2cad455e268dcb4199fa227494854146c8c16a5aa0a9b192173716646d2c9191e1bc48a468a9325f65d2f55c8f86a365a94a2350b8288124601f8f2a6661c69693a5c61c15150dee114c205514ba2a8d122adaac465022aea2d50b52362ab1c48750538cbf5135a50b384cd5251552c14e665395a4c9c2379aab996648a9e97c6c12d4155a326695a3e8a7ab8634f6968dca5272882aa46950ae849127723c3c96a449cd8d4bd1320ab30fd732b0fa14a8accc82d3d5602c4f56c2c80f24e77a196637a248b4354b5aa6a7095a4787d4dd0b5f83e957330ba52ca2c34bce129ced484ad1bc559fa99c4c4eacc10ce22fd524643e9bc94a33372ad4b289da90a26810c2a1a66d39450247a6a459569b95a1c52203b5ac89daa5a1a97a42d54b8a50df1b13782a3296c2c99c4cbf4bd4b03a70a4f0d48496a82adaaf150a99b88dcdc6a4e986fd46c741bc995f81ab840a335b793355d04a0815d054bb3afd0b4bc8f4e80882147d841dc10cce82ab52808a94fa2ad2b0973e82ac8743358a2b7ccd2123699c8c19ae513828189448cc2d416681d14b1b2e40ae7e9e6822ae865913a5585581789ccd2fb79728f2b46f132529f42b8096041ac554d52c9a8af432c8533ea2695a3253c8d1a1dc4688d08f46ccd4b19055a666705154b72451b09947afcb90979a93590a369988b4ce321641a8fb2146c532dd835a51929d414682b03e46cd5194f4cd7ea263aa5692c8dab01))))
(br 118
(packet 8 8 15 0x1cc37a368aa330b12e157278ca4a2952d4661646474a3327335454ec34847cce32869668a9d60a10e9694a3f392160d61bdfb57898a1273331a28dbf66e0bca1ab7338c8492fc1bd66a198cb725e4e7096e1863ebda42bba6a58a369e8be971d16e2e60a85897415330395c8fd9eb05238986901f0b928b914a479428d0656a972479130915b91a26a1a95234f5091bd6f99bf5252870b5ce320c64ce0b23123155ed974742a821ce4a146a16c112e91ca5252b61ae514221c09d5c4311a4f64f2389884cf489821ade132d74811aacb50b63511218e12e915616c1ac9dfaa161c2da3c0bcd584ace324663ef3)
(br 121
(packet 8 9 18 0x2dc4394f2714218cb58e815e9655dd4714bd6172c642ac1782f58cb56a08c6946541728ab8eba43e8975381a88947b943e298e607c77218ae53a3270a4f25a588b23e66848b7add432c296c9d134a4b97480799a2ae471539447c64a710ce98fc440b956cce32928ab48c39ab62a89abea7a7211f1506a116b98aa4b23669d3010862aed29182750f6f9387327421c8c0768a46824dbc47942aba08532ae47338089714c1b84394d56c390293abe5385f378ae91cce3292bf4438a7749723e99225420a562c65ae91164b92b195ed29334e20ec18e122841a51aa599c641a957231f513232184e22cc069dc0ea2a4e9640452e7d68445494ab17e8a89b2455d3ce98082b12750a473d0de9582f07a9ac254f9183b141a2b252399c044b8a60841b96253a952399c65fad5)
(br 116
(packet 9 9 23 0x6511355a94b3224b14553712e8ca6e910b225c699a902255620e689ccd5749d4a076528acac329661654f17f15469291431b49d5752c748c8c313b274b8512ac47a34694dd820e8825b812a40d048d558010b65f8cccd2752a1a85b9446527608274ce369b81ba5d3a4cd1b49d4a0b4816a9720c62a2246d5b5a25984b50c3561289a4e5c982a1a6b331ab1f18cb35cd3b017b08867e82896c975be4e06f0b5bd334d53789a2a2cdb15867618d3b44dab3912e378d65c93a04452c6e8208b376081baada31d3388d267375f56123a558ab42c7350933288baaf882a50e3151952d25c21a663291ec3267272160051ea18718ab541b91f0d10b40a67132e408a963a0ae8220afaafa2ab08ba939723292e4a8970c289a1ca58584306f0d4dd432664661b1d0c2abc4d5f06639c9d1a434198861a432cde668d25c4ac9c4f55cfd61ae631b05cb0508623512234e54241ae371d57d2523a84a36fd52a22c58de5ca262244253272d2c1e9868e817c54e2548d522683335f821a5c3cc6c06cb62ae3a14e7653916438a289a949582330e668aa76e510d61817d862a14aa78d8925ca26147431722ae6a8fa82bba96a6dbc06b1d4ec34985830d10b04f134ed824399a345b96625d158ea26a7b560b01)
(packet 9 9 22 0x359bc9383749e568ea6e9ea845895abf5651506b44a1613c7349d1b2a55ac911a28a8d9181d186a103f2350d15958690822852e9d2460272d48ee295a356d61471003152cd930d14256887294a123425ade0d686a7c6c0cd2e2758646c35119184330c8d0ca8aa3659a4a114970bea889d4b8854b41022b08a98d91586b4288b0a959032364ad7010ca25c37b567a48c37912a94e4adc9e4a48c53ab7435e47357c08400a842863a46a26b60f409c0fc15427360a5ab8a721d4952b48923c733045f2a48116d5f30d3b52cce32a6896a7a074bf2703a91a8613a85d6cca56c22c4eae9703a03b1193aae0362d948699d8b6519429bb056d868469462361a5ca262434f50c0e3094d5175b61d0d4952b28d1f6ab47230c34b94d48c218c148eba650d404cf5411267225c26ae4d58a82b86b33054bc2692b4253b5283d1573d2b437a72fd9182f1cc7e95b392a55d1d46d1521d4d57e8daab036b483b692da94c130e8a02676538e237a46295c297a428d8ca1a53452aa4398755c9bc468996094b5f02f23d1aa0a7689aac7125636c34d513b238290508ac14548f1dc16c34c30429d69521424713552344d7f33014983052fc31d052fa2827533358492e204e218e76c6a4242452aa440afd868681f5642c83747d850d09a1369a1652e039c169a4d03aad1154a48892868214e4245862f4ad820f4faaeb274523e1354199ced1a2945594248843ab6326313a0d52e14542b58ea379c5854347d0c614e5094ca31dc8f5292e0261a3eaba828de8aa3445925aa23c1b51e971bc4e86f07a6da0a845914a20aa5a293a4ba468d13a99a2b0d70d2e02e5)))))
(br 95
(br 129
(packet 9 7 21 0x25e277111f5cc746481454e9120c8f27aae4643e9164c93cbe2136146c3b96e9a94417e5204c08d62a7bf8c317c3eccd924f918270d68b2ac8323c1188a18d86504e75702748a1609e86bfa6e3991e4f8aa0a8986b047cd51aa9029998331a4874eab440c7495414408214a44a8fa8b549335690e4c90ac902d0478335a16d50be97a6eb74bbd4244b91235ba6b096a88f7ea62e9031076a1d0632464ab1932f89b26631f0db1920d7965d73564654440dd05b0ba51b406128a92944c22a63193f52746d258e82063aa908e8ead5614bc95454a702f378974c4955383aa5d234555241b255f404b72b5ea2a419a2b054bc409427d1b49d4c48f8914255640c74388814754255bb497ab5015c8ad25c458793049748c6445c054d3a5234563269988fab3a2aa1b2e379024191e8e9565ba26afbd51f4684f25c8f86b25d4e9d0263982f1ad164bad4e90d291ae4550dd1501f0bd1603ca74bb3615abe8faa5864d52710617d172321315324fd2351909e44b0c84871284ae9744daae5)
(packet 9 9 21 0x2795a0ae2a9321a126c9e1e02e506eb9a66266ab23e2a98ba41e9a22f823dcd578abd45366c4b21c449fa325150350770d60b946881a60ac186bb44e81d5157ea0a72b048949ba4a94c44393a17cbec54aaf599c9c54a2a2b51549819a3b250139fb7349c05ca2864d00dc563afd02629c93abc04992d52f74850c7093e2a9309e13c2790d4f234152f7a8b613c07c3758c5489395864788d44c0fd62ab83b93cdef51c20aa7e84c489378a93d577482f86a7a56a269884f0a7157ac7419a264540868a9449e10c6d37dfdeac905509905564892c22f5fd3148d4dab83710b1556dc201f454d69891e54d5deb0120a4e82793b23465fa1355704f9ba862f0898e986fd7495a3f62697a6210e1f0f20fdfd5b44c8f06e0dd52c30a15c98689b56023aafe4f55d1b2d469205435dc8f02636a757b5ad137ab96668b11e08a1148d24d8245ab61a0dc8d10a56c348f80849c642da4f130768c9137ea1606ae13a9066aa7a259a298c7419a3248d197eab54d76847825bb49d86c2446b0c832a45390a915ec3582fa44879982588180a858688a528aa8641b54498fa61ad5d21ac1d8b7359861ac4ea24358ef26431837b61c275fa734bd3b16c24e1a20d23252116331d21c5096f0914e24e1a74b0c3294ee17e88101d54b0c24e8ae1454c123e034b729232269314ea1926898e78d1263b42c8981f07608479569536744c26062acddc7e8434bc76acab694a26138e8106a22da9c1849d39ab48148d133a48f386ff330fd0269bc359280843474459440e91f01548815a90e1a51d0514ed0d6723438434bf52699c35015680ea1a9306a84ad4505fa4351aad1d4064516191aa94850123dca0740eb1a435bd2dea9718d1f))
(br 83
(br 114
(packet 8 8 17 0x13a214c32fa4a8f01f4985f1e69da272f99a2c80ad4f54050916c67244852648f3251223c21986c98a9faa349c13c19aae6208e229b4479c28d4391900723d4610f154c49e33a52f511e0cf7398b85832f88d466267e88703e02cb74654f27aaeb52b427aacfd19c43a3d4a1d30508e16c179de969b8cec94f5862253193c0c97a8623d831fa9780cab5c2157732b6bba8cf37a97d3ba58fd3ce4e0af318988144c7d00bea28d5597c205136484d0de9e9f4a55a95b2f0fa8ca3e0605764ca50303b40d932f0aea198a8f2744b49d8697)
(br 122
(packet 9 8 22 0x237033f412d46819bc34a0606f86a065f4680f17d564ea2a33dfc0bf1b2074f5a8409bc964882fa364793d566191b4ed154dccf1d05e4f505204d5469560bc3ba8cdeab859a8d57166674c48b4786fafa2a1565f0110e17c2f88ba785f23a1e4be47d3d564f19e06f30892cc6f82cac204be5a857022a4c8d2fc655a3383f06681a3d3a19d1501590c8f5588f0df45504a54ed1d8c83780a8ea3e0a8a84b91ccc23291c069e97c0c0096a08d4f568130da04d2ba797d3b3c93a61a0b4bbaa4e4bc47aac8685f55bb4479297ea2681a028105615c1688f4bc9f196296aa5334085569783b204de40d19479d24ea3410ee2c309686855cce030508606d051c58a4a9524ea6e569e693843979da74922d5202e1a8823a94ab08eb51f49948d4f24418632a589106a8ca3d2f80b150508f2784a5c9981f544225876f22a1bd15b7e6e9623e6e096124ab30c3347cce1a676186d2f8ae44956569e63592a8994a82a9e7925e44c51851619568f086a6cbc33384f349d5b4a66602b2951f3311e949e40e90d137ed442b84d4cc254db3549ce21bca51c5fa8a84d4f44989a911f46a91ea50a4b52ad8b094b80991204cf34bd2c4790189ccc874581f4cc08e2fdcd3b59a624de2ac1a4ea30421a42fa62a94551e674ae360bc08e622b069155568da962466a70b065f09e4080712e4f6191b1b4be92a2693cbe061030300213d017eabf1b49e46c9)
(packet 8 9 17 0x2f2c4102972ac8547a9413e2a0ef1330c9d7ea449b84bca69e0569746cb316d371fa46c974f47d1549e0b1d0774ba06438b60f618ab4b97c409aa6f444672a513276460ef1d44c43acc3191e05f334b952c32de0a97c04b505f52a66234ad8684793b354cc2fc8e022b64a29a5693b848e804c9748d3e96ab9c293893a5c4648b246971d849270de5986f2dd1a678288b43932898e105f4bd3d5a17c91a443790e2752591a96ad47606ed11e2b51d09e47ccc8cc9d2e0765597c8cc9c870ab21e9e93c252511e13c11a971d2f90e9392e97a9443cdc3388ab1592509628ea4e4bb860629a26f3)))
(packet 9 9 22 0x870d610c5f23d2fcdacd334554b4ac09cab3a56697c9c0be46b781f05e23439a26be6f0de8f48e668b0be2181f5be5e22c19987930c32784f406de97c2d1e10e4631a4a93c0c99a028680e6fda296b4105e89a3de608603f0997ccc833cc078234ae268f0ec0bcd54beb6b315b037698a4cc1890397c9c3b4098b5afa5f6999a4ea7c4c8310ba7a5f1d0423c86e0b3340d1e97a4298a029190e1d90693b0c2d49d9784584f61ccc6b47b1ac196643a46a1a9e93c242851e465da80a063787323d8342d4f49d6f84b55d20334590617cc34bcf321d6c42c4769f2d2fc9d037a810b5b50e9e5f04e93c4197d2f05eaca5e43add2c7ac0d0172a5c1f4873cce53f401ce689b54b148e66ad99c33a6242e7222a19c33c55574106f192d5373a4c557de64553776962405868288d5bc2162a989cc1384520c8d338833988e870328f0c75742dca0586f89a5f1f))))
(via 0x2000000000000000000000000003020000000000000000000000000 0x888a8828088000000000000000000000000 ck7)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck9 : ClosedState 218 (0x2000000000000000000000000003020000000000000000000000000, 0x820828000000000000000000000000000) :=
(br 123
(br 122
(br 103
(br 100
(packet 9 7 20 0xa51018e8d7670ae31891021218c68d389134313d5f01d46c3426ad6f142446a6e0730b0a2b094b534cce61ccc64381329a0a7d0da13c6d3488a1c436a4f174a8198498b98cfd52ab2788fe213274caac2392a4c87d4b822b4926b690e348f60df1742c2be2d43a881d05520c5c4c8230e69945ce246a6e9d8fa979888525caf1f4259d41119d691ecc20fa50e331726602ad11628e0607c8ebf40e8517fa068b8c84aa3c0e8252154647cce16b88c69d81350c2d92203aff4aa3c065063fd1aa311c98c0c4f046ab08aad12a55a162eaf82499431a547d2b47f869311027d104651c4ab4650d84ac404e1607541c2d3212497ca4ab25e85a967d29e856150160d6d5fd058485116c73072c1861a1a8c40a142b2bc05c465fb295295a4992a559322bd2e2eb30ad0d31747632afc5d271952b5b4992c4a5145591355721e121641085193a5296a562f95e3f9469ba060a46820a041e52940d45931bd794c5632656749e162350b4741054a2df2751cc402cb892a40a5a43aba8357d47436b5871ec7d7f8259bc511c4278aa2648238aae5190e4924eff2ac3d91a056528100ea52813f82124f534bd3b3880e124c6c1ac63dd841251a4aac61a49c36c740ea661ed0b4bd3b93a3b0d21de2b5)
(br 120
(packet 8 7 20 0x1848b4944343dacd3216f0b948b749438a4b2b82afaa5a769d0b6a182090a7d275270ea166670d4652595ac40e9458682b086972be1690a5e9da4ab50bca8d2542aea96a32a6a760ac92865859f4928855ba2c1f085714ec932ad3a594360a81a2c49984651ac4549c535c4af3fd534ed0b2cd724844987f92a5e81946ab96e9098d6b1d0424da0a46c0442e1a3a8af4e92a46807c1429abc17d3282acc9b2365615e59a640cd665bca522bda020ba4991b2b5ca96d1)
(packet 9 8 21 0x11cd11cc09c9941adc4a62e86a6a4da669593a90a02ad3b423a51086ac9e56b2b2b12e4af3f61a25c22aae990a61466290aa24c54b1ff2b58c5c8bc25011467ea671d08b39494ed96aac23d1a184971ac398454191ab70e646ae40e90948acc11b4f52e2eab5290d4a424e1a949bc0c5072504d1fa698e81ca450108e6152b1a92a9290a8a5c95e1148a95d3543184ff40422d2ce51a4fd4856d5151b175686350c7fa443f54d46c741c9361840e91a5c9571748ab47f82340cb348dbc2f81d40d1a8b425621068100fccd2e51ab50976c642ac21a1696a97294c846a4e1ec46dc6330d768da3e88126e45c42c2e9aa50439ba320f74b4dd063395a90a132929a07caf85a52a59322fa5e7fac43f89797927143bbc661aed9585bd2d37465275347f847116ba3686b909dac492e97966a50414991986919818a63d8d6579665198d3b8e87126e05ac49ed2f4dd028ea62abca54d232084038971c6528ca06a30b1028ec0c2a8572f90f4b72ad4578d21a45599c83584520ad250b749e1a20e4b39474a6458fa0c2750c246a3ab70fab32ac2921c933fc794d54a3b484a14af1173909350e6684a2e92c848ca17615a5891e5720d2492dc5f2bd2d42459a86a9c8418d21a8c756a0b24688542c8d4dae418d2607d2eb511eb34d42ea12af68821a6c24e2e8d27a9a82350aff95a960305)))
(br 100
(br 127
(packet 8 7 21 0x7923c912646b214245564c95a80a5e9d863538f24288349c6188d80a731b0ab4895a5194f1d1d40cc87519224292a6195a53c6479a6a241b401d513ecf43506a3dac552016dce369ba82a7a528ba4f035382d0873b05e40d1753d06af85905a690621bd5f1aa9ede20d5f436768ea725f51ab601c8723c7f06a28279819b5560c6a92c4a307e18ede289328ba523da9d87310625580083a7d264e6354189e4a8eea98ea9ba3210b12b18f68590ab12ad1e45c126820b541266a67306a9c845ace59b7a8c7b5784656a1b51a62c0d4e14645d1a4ca1644abd86a5)
(br 87
(packet 9 8 24 0x1ac55ca43e8d60f54107a51999cc0ac4f858730b37128b0c2995f519328e9565a94e1d41a9e4124d62d5569b8229f419a826b39ccc389fa08d0d258e63d9e2c34bd6c18d564794e4ca7282986999524595a3ea6e8591903a47a8c4330eee42c1e48935aaeb63d90903ccdfa46ade278be8d8faa0ae695c5c1652d7ec7436cbcad4dd392a44cc2c7b6a828aae52a52369992b54d371aece0e42c96b29010a5e120751a81a1952539091131b03a9b81e8f6fd618c68121225dfa10c1cdbd520e51a3f9ccfa3f67206b191ec8085f8da3284a2e7308b45cb60ea8cab47846c7402a409f63b057890100e4695f2adfa03b434cc8f4bc5c4d53201c2cbf54a104471647d93c25393c5370fb1b1fdaa0a33350c0ea8d5d56828d0d337283304f62586999229786d3445c8b9f65e04747a94b528d5d4ac97266121ec1f4f68182b06145019a821043018e87d2e8a956a72087266c2b500e3fa461a728288654896c47922975b5574e4532b4c321dfa23c268da0acfa5a95a978580f4a414c7f2d92e859f41550b4c92e3e912b54d5e2b3)
(br 71
(packet 8 8 21 0x13d4b0de3989f0b2369da97174cd594ac9154c85425fa11c83858579b8419a94ea511629daa7b3c431819a9532378b643a664294603d334b962ab26e13c1187d25d318ba164caa506134134dea92ac7523485225461a4368fb4d4c50b2654955c711948554c7b39b1403aae4669e4247384a02a4a6a3d9269ea8abfa72b7a9e54d34999789797c01e3a16ca77ed3e36338570364bce651a5c478585f25c2c82b0b67d2652f890ee1f4ab46e9ebfa02328b2318ce439440fae651a5e2ae376f07a62a1682834d155718c8730a14b382328afd4151d2ad194d499a7a5f4b24e2eb3)
(packet 9 8 21 0x2962f2904f2dc6d3b234d53c49105b8b8813c43e14c0f82108a78cc54d2cc5a5896e36c98f66aa9c4882b3581f04295a5a5ac5d054082b15c98c6545948690eabbc2de20750342c1c60285ab47e8a39aa0685a3ac55cd69204856aa5c218a9a59312484915b2945c9bd355ba880b45896b5a569da6608c3696c474dcc34eca92049e04c78a965b07940ee6244b9a2cb71b2f8510da96c5c86a524092b190be21245b0ca340d6a49c736ac5d1d4d51901f94c34891ad374eca3569c4028f645d2985a02a9244399039b80d0ea0ca9b614c48b83697e969ba5a7986a7a8094a0223ca8c858448a7951a0635a67174754b5653d224854dd2b6ab140f96a296824ed4e3a9228ca352f2f00e999224d52922e1552251d7e6217c039ac46a2424abe45d2f46c860ad0d4ed4633a6e2795644a0230d1731cc41d5387e86b4c6333305e59e67175bcf15cd3b03e4d6c21e43db0c69988fa1ec95b540fad6b530d1a1ec8bc2d01549232f0799885f85a3214e5ac5d194c51a0055b04ab384f40c9b6b0ad85ca48b245520bcb3ab5fb4f024cd66603f338b825c5d194dd4142d5d0da8ee5c29ee6795ad2b978355acfd03a9b9571d1571722c4f1ac2c87981a5699d340fda531a7b152e6f1294f431a6a9481d31410ca5052d4a29dc364e03e93a5ab31fa53cd5298d8f103a29e3640a1a0751b2d5e34d14e29e375f194914e54142c5a86d4b6128095281abea0e5c8483ec9c98857264a29dd2d2d86ada85a02a09aa789867904b01da1c9c858a5d0e1b3184ca65e4b51d0b3011030957ca940c475695985152d438481d25d315b616b8ca4204ab11b0b03a204aa859464e203314a50b8db0632ada7903e448814d612809164698685bf69e7f))))
(br 120
(packet 9 8 21 0x4f25293a665e9acc42fa721be531948415eae1a40a2a592ea9626e74d9788f162b5d3531a7a42339071d2e42456335535988971fd2f12d505329a9ab31938af166b18c98eab8b7345414cc2c51e7b102378595a9319ca56b8d3d5ac98ce9a95e9754d574b4c312bcd840dc5394bae6bd9868dace524cc0864e9babc2b86f23d6e40ca203b274e5332a53146d734de5213c2fab47f23cb12dcaf3ad3e3b0b0289ec3f95e1ed625a95a990af48a5646d5a5a842ab52b58cbe9a2bcd11061d55e61a642450a4ad66b19a9729084babd2f0518ca6659ac43d8af25ad6b5096b920cad8ec3404a060de44829cc7316ac6d199787d0c661cc49715e0a6ab1d69eab8c60050354c972365e04d259dacaa903ba5d3126ab46707547ae41a6ceb38ec049386f5ad5e61a6668a765aac2af83f9f5430bf0b47419d1d6196aa1a5697ad91b20d2b4041652e405a21ec37aad1ebeb32a5926338c6b7abea9216578af8ead43f8af3583d1dd1ebea8aae956b95869a29c428a953c0496c74b52641f803a3b77a7cac57c09a5609d067fa795f2721a8ea869c986b0a370b59c14098c313231de4fa2534ba1833478ce68abe0ea3e87f31c751950c93c157b5cd0129d2f05b3b0158faa1cac97a73018da320128516397a6e5591aa90b2b520cad8ed35120e31d0c646ccea7132144698ead48e8fac75853b07594a3a55abe5183a96a729d92a36a4e90926ad23aa0809a36c331b548f98962ff)
(br 130
(br 128
(packet 8 8 17 0x23c46a947b25c2354a4bc6444a9f2134545054d3edacc80f1bd458c8c590a4ad38ce689672b03e146563c9564ac2dcb6265568f04218e56af6c5a7064675283fd7cab598922568f37a431b17207d718da8aa0ac290ade9a98e2dc99a5cde0b459a14b95851b55c20c2dadca9a1b074f1476f664c74780f8ccb70920b46f8dc740fc974cd3a8db0c3080b6671b5bd451a8e24ca342ad32d531d2157c5c4c90a0d4c3093958847f23d524c9aa4d94e3e8af8eafa3d8b34d448a08d230d855466b4b0959a6a68ba86b8c6c0672b4d69b1926c4f52d95c747b10611d8f2152acaff)
(packet 9 9 28 0x9ba3e8319484b311b1b14c8b1ed270de61bfd3d49446462a1a25527add44e223c2a4ca972ad02aba52087af599d42f8a7a5ed2ad966167290e242e827f93a6e37a76294c37f98e830be23d3349e3201c8d5cd378d96e226764daae92a9c3086354430c369ab4966af24f6702bab8be4d91945e820fd09465291bc2fa4e1cd8f85a4a9b98a3795696a2f410f209ea60cd672104d4a56e66c2d534dd4524c109bc534ec792ad593552d45e821f5532ce4263a0c218fe478de275aa754d53329e9e0f7494e4a195b8cd0444c85654d5291d5fe1bd5f2b0b60fd064ba52868ea3893a8c9365c9565ba6e0442684d11f172d447a6f41a6a24378269f5860be1ed1ea92ad8a3b9263490a5aa5c3912e1f42056f293f88147b16b31664e88d0de8f6286a29af65a96eb98da8da9c53b1c545218da5206630964165028325d374ccb329cab47a969e112478492cca34101e47830a3d0da69664b9aa81624869c5a94853708906f359734d2cd0275579194b4539272724e5384d22c3795255a3c3ea9c38abe9a8909a4d88b9b8a923cb21f506205563da4e5a95ea5595ff1d096a6966ca90954d29494a946d4948423d6e3f8694ba42b34dca7a782ea3c3d94eb57f8038df0b1ed5ed1))
(br 140
(packet 9 7 23 0x1314952f435034e43387eca52e6397247a4c146897f88f1fe6f9ca4a5996aab61c47833a3caf55848cdd0d1228f10465625014b845966911514b8714adfa81a4e7fa66a9079379fe4f2bc5f1ece22629730a92b6ac6a2ab430ae51b4bd25949d49585a8b329cae9a22c6b15686a5c3d84d0e68925d3722d032e52f628590554498d295ad344b90a12c10c2d6a29b0a33956b38ea052112e8d83cb1e9e46c3281b1cd5a54a4521404de404a94795611f014355e1842896a1569780b14289015396a5595ecd18a11f01a6ae527122fd486821357d262becbc9885d808391125cc5e9e6f2bc18d4e1952f4ad3354d5226d7255a3c56cd63a19c37b1caf29c45a8218d1b54d4e43a729791f310511885d448399886106181a56891ec8754c51a0a6a0d55aa4ad2144a0cac3c95a54a26028dd35fe8d4242e8472dd5a06a7923d1d2a41663afd30d1a15d6a0ae5688f3fd2f469442b95a17d0d23d1a13c6f0bf4342d34f608c21440a3a8fa7a0d669bac41cc28839bf58e8daca90a6a5b0cc934681f056b9bf52e929664242894e8d09e974dcb331e5e394970c27ea023d92903e434b8094ad095aa4b4310eb3578852248714b49d2b7eca506339560674292c8715e42a340fa5d250e628605c575dcbf1741a2c1662e99849a9a36b28c69b81316e0fcb728ade7328d2e6147854ada610af369fa42a72a715ec303a98a2c2f88d43a0c28817d3c912141583356a4d4eab42c53a3ab57fa9437a5e4be560b237a1c44abd2f03956ad41e4be83425936152b07e971ec6710e9882886d174ad374181b2bd2e92a3c478ad50e2ec78591d0be17d2f95a3a4695eb10f229b291e65e1855ec4b065890655ab4c34e455906b94861aed)
(packet 9 8 21 0x479534b03b2b2b42b545ada660ac99505674be8698a570b4252125f012171d1434cd5e97cdc236729582709d85a676994c349da9220e5624f394ae1a11a8b873b7abd2f49d674c6161d4b784b5423c05bfe3a23c37c8606a9ab64b8769bcff20615c388d2ad94a3a9da5e1a5885314a296524512e12eaf23e2e8d12e14aff8bc741088bd3e56246725ca763f8458e8a6d50feb14941bdaaed968ff5386f628d67f9bd7294807ddc44bfd4a72862909da58a6e59c7413a959fe4f0958495334518a393822bfc359725791f4d469010df035b9330de8f7ea4210c1794abda0c1bd2ea308d273358a0b74b5996317a0aac09aff13a25f4b98a43294c8610f61be1b7121613d0d4bcddda23490cbc96c2c166ed3f9274de1616c2183e9729a8baa74b4de5e0c6a5059ca4870b4340ad674d2e55e62a36590ed3f87f85a0d3d19c14d62a087b14d5e18c076827f3395a4c85f22506ff9582112e25cfe2cd5f0b057988a5a78632b49895b2f86d2c40a6225e17370b32d19c18e569b8894ad0d0c6449fcb2569062a4ad0421525f949fe62ff8e82fa37312040633197a9e92a3b414dc1a40883d94a3a81a884a4c2b6965491e53321cb9046b35e52549e8256a370b045484288f6819493703f98cbe3aa2972268ff0d19dcab5))))))
(via 0x2000000000000000000000008003020000000000000000000000000 0x824828000000000000000000000000000 ck3))
(br 99
(br 118
(br 121
(packet 8 8 22 0x11210e06b73f51d11ee116d6b354e54b4988ad15e8915f1513a336628aaae2220d2182a929a9aa7ea3b270b7a795f171732f033bf54391843a94a72469138593495493547b4aa2aa6a462dade5880d569fa969aa4b86d0770525d4a0d50a9f212a58a72382352d2316e86af93858e1498b952506f5592f0921235a86a5bf5358ba5f19097938998b8de9788b5c91e9295e275254de0a2441cd07098cba458823b54b18c895a9e1e489a0aac3d94b19484631a47545c7d2e53b59e4e9783b4848bcde064643da562aaa58ca432782a3af51095581be6f055c95ec1)
(br 129
(packet 9 8 27 0xfacd1072745c2a8304cd4dcdd3e378c65b962828feab1125ca624c64ef11ec4daaa8ecbd1542c4381bc140cf0521d3e418ff5547572a6a4258a2e4c94ebf0794fb2e9c8890869c875475391234754a5145d12ab3c66202166aacc10fa05eab66a0c4dce44d98278c745d4bd0b928178fb1d182274389c2a28a2aca6eab0508947479babc51b50d72093051365ccc43a88d4e81b0970955955054251550c36d65ab644171354b4bd0b1a545254f104b84aaca74fd541f64a10c39195295c8d247a16c1a5e8b9aa78c757e0c71d4c40aac152810a6c2890c4e89b33d054b48e6219c9f07f238e815b0aac24a870298ea2a9f25572bf1ec0ceb9babc55b1f08eb392e0aae12c5e20b6b90ca2ab239791e9127c839b84b4241ec21c752970a8a90ab28aa72849e29b8f9439389112e938772365e2c63e8aac294c8c9b89f01a5ca4e7997a3ef11bd5a08d2325cad474145733724643828d5d7292a0a42c9d1f1071503617d15468fa214655580f53ab95692e8293258b057f0d08d1461d51f4ea6e6214ebf00aab416128ba6e17c9f137a785f49d4f91a2a8496e3ec140d93611419e0a3ab0523495154fafd727eba41d93e90a3a5541188699d7c19c0da9e6b5be6aa0a2a9f9b85f0fa9f4e42e48f52cdd178284313ef9072468e60847121a90a16794b85392e4f90f2142df28aab433ae42394e08433a9cda9d4157ef5)
(packet 9 9 22 0x11f11e4fa2227d9a2be5e8fb8411e5e4382d90c1855e1d5c32f8691d1f32d8f81b0f651ab64e7ec8c3d40bce737b7823c64288798cab4c19793270926970f54b80b037456de7302e3585b9189b49a7c2593e4a8c1464f5468f2af14e6e213194ad2714691a363f05039a69c207ebf91f6315ee19783ca442c8338ab854d2151d08d4ad3624e434fa3a9c873579265180b8aadac98beb924e299464dd5e086af4c43b83d9d4853caab4d97ac27cab61a06e56afa2fa728ec8cf9247315fd054848f4ad278f9faf106e9590a3e8d61b418b85272703b3719c9d3044b48d1f4f91e14d634ac25cdc07a3a3a9114143594c2247b1d4f29348d3f2747d7247c9d579f24b90e0663bc8c6b05f48cf20fc537aa7c0fa5c1a537072b999a1cfd568b6bf017cacf515b234b838872c24fd1ea17dfab1af9bc235ca1cd1d44abc5bc7d565ca162bc9111241ae4858633690991ac448a5c49a664b816e3aab84832c752b7ea522097292a96a50fd2112f4b8af859271adfab9a3e90ab419c8f4ac447e893bf44bc252148d1d47d3152d4a5cb942fa46e98c829c351948ca549409252a3d72335569296e93cac25745868109565ca9632c2a9a29a5a90ab28ab953b8281195c5b1ccab13a7520d4b25c1790a172731b4b216439b0556424f52bd3a2754e2d8964bc7443829cdc2fd0c837aa16ad1721a42751b0586a4aa5a321a55a97b957f17)))
(br 122
(br 127
(packet 9 8 22 0x1f6307623abca324cb14c50305e4ed4b44cde2943d94aad2e543a7a2c24aa2b78a5458ad51b02c499a8195f1726c1f52a147ba9a7257ad2b6a929099a51a26868470a28eaa2a90a266b150d1c4da1446315f4145c31946ad27c56823abe72b6916f36a857d062a70a9c10c44a2e828b88b5348b917311ed1549d5a08e4697c37c556217c8954a0c1080f8f2a79390349c35a36af2e480c5c53c8473034cd52708eaf539528b8b23d9219590e429728d52c14448678aa0a01cad0ef3195a268184f4ac17a9e0bcbe33bcd1321ca30be19e2a449024aa2681a566f05e2532da7a7695a4e451fa24ccf4303f1b12b052bc24d3b3391596b0e8da5657a0a8d8b83911aad01f9aaee0e41c9a53946a3a21a9436a24e91c48aac4cd0de4881ecc5e61ad278199a7c813899620ae2a80d04798f3a5a569d90ab38219384f0553aac3786353a9e4583353ca722c556e65f031cb4fa4aaa42f901969fa93a360214a6365f8185385ab49b988378938bc744b62e1455506aa486118ab6828d10a8089f54b84338fd00e22da5164b4fd8b9134ed4342d2f49e822aac62a0d41a90648b850b0663e94e8d07196aa43191621c8ba195241a1aafa3603f0311b415391585ab49b7c88e8c6a71f48724c7522d3a82afc26c55a34754a48b11a06d2949d2b53aa40e516b98e84083398cec70d7456e9670a521ece193a56a78c91d00b10d1d29d1aad0cea960d018a8ad206959be160d49b23a3aab4a9899278284fb8489a921fe764a91a5587d708e64fd0404e2693a9c70ae27515562f1)
(br 139
(packet 9 9 22 0x1c479a942181b478dab88e142d135bcde22835a3d2fb080a90a62a90714694a1bcbea2b1223a2a6aa620fe164ea9a90ae241ab4468a512ea7a89ca08e5a12b2f83e51b54812c46280f5060680823899634f378e9043d0d4b412c4a1a2686a34633554b4055eab25684a9e216a947a5e5bc41a3c5469f0342cbe2625708aab2dc8b29c8188d2f94e1340d51a7910d1d22ce52a69e6f1463794e8f4bd13448a908920c8ed358a8123d515496e48a26388c23c9161ad0344c1c50e185fa899bd5a1e5568d4242588d1617ecb55266a0222c1b4bea7a5e93a5a909e55ad504f53b852e1d214527a6a355e4ac8f42d6221c4586bb796c348e530a3c308059851eaf18a98ab615a792049e29c81946c54c5432f86b036a72a52d47a5c798f362a62a1a9a9695eab52c64998086b74f8ea022353a43ac28588f11f0b05b016af47a9e53d2e558a6c597292c741168f99c05614855b52c1496884d0d0329cc63c9c28591e49846d0d2d0863cc0d0142d1b394be10c4e90323d1a80aa43a90346ab50924d2e21ce11161c298aa4918e9ca8d4ec93116489712f88f141a1bf5034b63ab14262a0b6ad2a626bf)
(br 147
(packet 8 8 17 0x7f03f9784696f41859e67d13e4a62620e13094b91a6126e2a52ea718caf79a1a29a968dab7190f24189f08e92c6509335e6858691095b94e71504611e4548a9859e74d56d2e1e41396e7d14ca70c23e8549f52e3ca7c0f4fa3581e9f51aaf52a43051314d5e61b413a941994a89a0a328288708eb7a7c35a2b1310579927252988195c0980f013afbcd13a09fc17cd641408cbe8a9ade69f24d4e51a76adaac2b52f8a8a8a660434fab52e7d858ab4a427d4e92d3417d564350ba69e40949f218448c74d4c5295696217c095569f53d46065ba76a5ab6f125e00d546fe9f2bcf60c443a124ed551d2987b0d602c490f296aab673dac52601aa0a34549b41e49b9530b3e94e40a1297818298663ac540992ead898b154eb62b5caa5a76bf)
(packet 9 8 20 0x7956c90a9411bf4449335be0a29d334b80f184af2ac4690e00f94dad3b37811aa51e1d54a23a8a5b9e697b482357ac666a098a4d9c249a7296ca409d4e25cbf574ab99af71d514b746e2a47429a368eccc498d608d8a57aac8e96f90a36bf7cc4c34a2652a620cc56931999be322964a1f636cda422a63304289d44cd5351b49447ca416d3f0501654bcd4e5886727c208fa0852999a4aa904628c3184b62ab51346cdeab04d4972e1e43eaa4ad53adebf52d677c9725ba2b0302b2bf024563a98a567287912e57ca5314ad1d39513378438f982a34f125cbf00f058435680b3e55e589262981d11b8a94c6b2bc935f8e67d2265686b57aae10caf589026299a829467c92e4153e8d9bc30b96661bcbf92c2c288e114ea0c5626868734cd0900a3955d8ac4c3784b44d5af34354f146998a30e7331b4fa2a44ee66a0c562612d1544c23aa5e690926a7a132d4b8430a68aae40428d3dabc4b0a68488d25c475632915247562e1425254062b1312546e9a94823236afa355a096b1cdd6232ade42a2a849724ec0d7e10d2909607406ca754d44aa86d3456840d8c0e99a569f65225d1599c2c1a90a22cb72355a4a63a92a0295c4de32f))))
(via 0x2000000000000000000000000003028000000000000000000000000 0x82cc28000000000000000000000000000 ck4)))
(br 103
(br 118
(br 129
(packet 9 8 24 0xbd5757d432e429c1b83753d8e1a10f3506753b848354d294263e1544bd0aad4f64e8bc8c4752f0e2509068e91d93c7e1208b5b8ff1d16e43c7c4f83b338fe93c8c3180f2b56e0a2ab4464e01a77514a1c9e1a24f1d4a55349443adc55205234be3ec2d55727eafc47d0e0a2fd1c4b956a3a47c2d8ff273187f55afe37c4c1a43d93388ae42793e9c9c30d939211060211ee7aa193c24278e20ab296096a5bae44d58220c84b06aa2ddca91a2a9092a53b8442b45178fae6458ee4b88f02616d7ea708a86a7a3d92e88c9d1789c142fa2a94a12910b28e83759c16adc13c7ba1c9c3186d22d6e21c9f0435f96eb38caa4a6a9d93c940a444a7c9f3390ebf6c57f3452f17eb752d234e93548892a2c7d724c92e194890820963ea10729e80cd854f8fae5c27c9fa51bc45ba864762e08c8d2e4b529a16521b78fa20453a3aad2e539b3c9c3cc5c6f60d15345259181f45c4593a08ca79792f1d011d3d1a43490c749f93a2f2322a0e7574546d194f929ce212da2a2a1a408ad0e2849558d4d5132d53193d557e4250d2a290a734f07ba881b58cfe54e43430d72544ca345e0af5)
(packet 9 10 21 0x3e51d252978671ea82cdeba6110e21e6e97c553d495514d4242f94ae2294a2a9691a0267cabafd3d63a2b51d3e5094365e9706f2c3374be2a414ce3fc6c2c9561953a46c94a5cab8491925cab7aa8a8f92a17e88c242da22575453f8474f545338b3054854995855c8c438ab2f9114d5993a80ec796e92a668aa8a3dd54aa80ec8d2ef55683e96d1946d11022aacb53f8c10d311578335152e96a2b050fea4a7a3d902b2a36a2a228cbf408d2e8d8f6ad4852572c9c72a320d42ad5b133a53b3851a08d4d5833714a5fc9474c4c6728c4e55152c663aa68478d31923297cac249c22ad2d748289737d8c84349e1a90c754d46e120e44ba32a8c752b13b2b52b4bc4d090e18ea5628e5b2755c11d2dea184249a2a8954248a75767295a042a87149e727285502e5cce4e5258b90c2fd52d64068af2866720e4ea29c217c3e89568982b0a5e560fb514e450a26939215bd0d586d69ac65ca8d82919172ad13aa290d1d339829ea9b916212652b4c57d07144dea464fd72a728fa6e8d9d295e2647170420444e85bccd7244d160a0fa4d8f50deb1937234bcce6e25c4ec25112648d13b0529c4186b23b114bab439846a5d4ac10d27a89d84a2256acea4a86b513b294ec25234e5218294f88a2a56824c4632a49fa92abc48937498148958c9d311304b293ab51053d93ea106c176328d57ae64eb996648c5456af506f1923d2b9781b57c7b4bc3dca42ca5e29c0ea63654be8a94a752b5dcb70ae4ac0e84521ab4b737454918f6b94954389bcc5c891a86af8fa564b8419260e41752b1905b92d9d2157c9c23a5d2b1fc8b888957ea6259a5ef1))
(via 0x20000000000000000000000000030a0000000000000000000000000 0x828c28008000000000000000000000000 ck5))
(br 135
(br 116
(br 106
(packet 9 7 21 0x2e42a854a333d4191aa51ed051e50d17c890de24441aa405c652d1c5095885b599561e54f0830a63ed44ee1047d12da79e64e46a2a379fc338959d46d92aa4a505154a2d729f2821fcc5809e68c8f33e9010e6084a179ad54a48a5ca78970aa50bc64e1ec992ad0184869224990e6a12e6b11948545c82c0d0146dfe0f6a121245a7c6945c29aad72bf11a52c4c3388d2b85701d2ba95fe19d3b80a365ca5a82a162349704e1f51d04ebd9564ad352e49d018a892a0a3694a4b05998ff065abc56264f85353c671dc0d8272354f3993e3d91684a523ba948fa6654c5446a5c236661554f8b86f0b545c8699d6d2eb99feb2a263bc65e607b8cbcc308619390c23e2e528f610c99102f19ba5f0b08a4a8612a49d2853b53d023d9fd66af2465090d3c41b62b1305d4dd134587300d90d1637ccebb1d4ad2242c0b8e247bc5010cb71398a69d956228de45a03332af1327c77579060fc9122d2325c10a728fced1302e0b4975aa2e4a62703528795989f2622273991944229564fc54695c439b1aa50deb316c2d94a1de27031254f9524954f0fa728ab4d3d89f8a86fa08ba94a6e558204de7f59c15721e52344d2b4949708918452a5c833e90b47d3155485d7439aaa485314ce9a974e87b86a2701848975043992e8aabc4f96fa0b229cafa2ea52abada3b95641a1257a6e8aa7686ae65ab7)
(br 91
(br 82
(packet 9 8 23 0x1cd363bd353d11516c979185912e62a2b23b7aac175063c8736284d5662a50ae513224af08a45e421a58304555a764a03327dcd1349d6a2e468cdd1f253138a9150871748d1f2d52f49dcb0306d46a5249d6a09729262b961d8b2cc6327ca952c8944e2a1a50911a236df4d0832945c774dd197292768bcc1595e4b81b93a579cc0ba0c972185325ca10aa3e8534e9ca45a2f3799865106509f4d18fa131d4ac2195208f134ac23d6d4d40e6e0ce529c9668484685b20d165303d476667d0ab295ccb31e50911642cb3948235b2ac53635255c48b45ca940e6e10ed2848111dc7d4e92f332cd5b2e5575d48f22d03b7a734140827d6cb304e4c96a57cdcb92ac6350a2a45d230b28fa6639cec1ec4c632ccaf25d254ae020cc2cab31d1f50b2bc0888b58e3a93ade4ed1d22eb610d298a8c659cdc2be3a4692e478ea3badeab5cd5f425a3050824b9278b840d744081d4ce3a8b21641a06c18a8a8333828d231a767d46417a3b179b885a3a93a5caf2c447a0d15052631dc3c8358ea6258a06a08ee8b03f3e8963ba4e0bc8b419425794c3bace521cc0ea7620c0ecdc779294d560809e4ab4edbe12fd)
(packet 9 8 20 0x26d6503226cfb151e2136f13a82ab45562e8663ba5a8bc75411a422c4ba6e7d8988908a14e2b3707b999e6a15797e2c8ee41adead88b05f174cc3e8552a6664183e9174f919ec10a3a0849b99a2f152ad73050352e31d4a4788ab84d54ea18d1d4a4b392a028b87715f2516644d0949e46b10ea44e07295a5170fe03d171d868272ac7f4256f0feb78114342a9559babc3d8674f4e64bc255f406660434f91b7179a074d21242d3344d094dc8c14c9646d6cb7acc2e93616c791748d99800a2c7d4cd099181e4ea7f59ae60a9d00e48d3a508f3848890f255c15313988ac7c458414464a455e33112e82c248ad6d3600f28ccc3ea7655c548f85742ce6f120a1c49b8a92e10c2ba5e5255a1236bcd5e54ad414d3210505444b53981752d1f1e688dbd560da9d25e2644c1e53a4ca2af30838ebf5835d52b405094881707a4ec7c1e8334b884c453b6f0faae8438ea264eca47705a6d27d361dc136df0540c208868b2452b22204a819b5169b102ab45d0b06ea0a744dc74378454e956b35cb1417a2e4c861274994a5e67e86d25d230da4bbce3a2ef1107d3aca421931235214ed3a50c75361ec3da2b053cc7e8f34ba2b1d4ed5ec196605e919fc289fa25cfe99a3e73244295942f2847515c9b4bd3b6f0734cc352b4c61249cf31671d04d4253e4cc81405413d86f59aaa8b95e95a525593681a6e8ac1445875509b572e5))
(br 75
(packet 8 8 17 0x510ea1fc3abf4f1b3aee79aac3393e3cd66509e24682cc2c46bf4f357c9c469fa122ab0270cb15aba6ef33c6531303faadca869e62ae23091361d40d97ea909b3aa742ca15097e841afd0b44cb348c2ac575796684936f3728a90e6ab27c1855659a058b1d0661c56a48d3343403886056ab3fc4d362cd1d182959151a31539ddc6f44e6e44d270764b86915a4916809e7335792644c3f5514e98a284fa89dbe13050ae4a494cc5278a84142c57c043ba7a8cbcdca688ab01a2391a2da12c18ea562bcc54a40bf1a2a55e810b225484b149b458595a8f2c11570104db782dc9ca99ba52d128403d4f4766e94c2e0a23b312260468f28465609524a9069ecdc4590b44d2957885a3a93ca42d90649a2699a7b376b501609f44c4b240c2495aac85245faa5)
(br 87
(packet 9 9 20 0x2f10229571558bf42650b27e2a0ec09e9f0b599fe869363b8b328226d4b37a058245c141380e9e69985333a2f05045828ee7ba680514c219940b64e0cf17399e268a22298f67908aa13cd2f599629d18222404912950a99b88b42d1758c547962d0127d1b7e93a0ce99c9c17c5d274ce8ba2422de222d335cc5408a951841e81919e6e5590d1326d15999e6c5ae685b060a90a3415a0a9389b47e2a0ae1452544d343f85742de3151248b46ce6145150f68a9828d03aab04ea11f403a6d093448b9987f0ca4eac444a65832e48b07b3064e034b98aa5a3ea348fa6d6579884c2d66b50ab434ee8b85704e0b28d939533344cb37e8470f73326e5cc543f90d455271ec8f26e66c162d0927c4ca4e3face0a19437c54c14746d1cc91274812248f4bc7b49ca1235e6e51560522ba16737f80f00142c822587f279ba53330871362c2b23ab35cd093fc9f18e0a42e3205eb30430871d11ab19ba53330664e8229cd1a50c2c0bd666308695a16045a695693cdd29998674ccff89b36c595c7b27dfa23447e4f2905eff44c9f22de6a5)
(packet 9 9 18 0x6e4982f26d0b8ea950d0be06ca12343391620e162ba2649a131d52ac43f8194241594a08672674986342e063db05112642b88d36837aa5121043eaa4915290a1843a86f40aac1ba94914bc952752d60b144d89b418430333ba6d5610c1691a3ba6c3aa129117d3b20d82156419fc2385b49cfe954544186d3047d7f87b2ad222fa2a01a339dd36fd3cd620ec3c99c77344995988fa07271168d1e41e4cf1b0ce2a4a7a4b1945833a4cf3299224496647c219e659c15a33717c9b14121601de71d5883504e68a3582448f2ff0ba2391b155288b06b4d07f1d454339279280742c419d42d916f38ea94ab5042d9163386760c9356e3ae54442d8c23382da0dfe1047722c54817183414699d2f7987d81b1413ce214d665291a0f695274b395a7a72a3e4dc246f1f48d3f8590f67f42d1f3cd0326c714b5520823f99d160ce065371dcdf4106f1e47a4ec9471083938ee9ec244ac358226e2b055ca7c3a91a285caaa93201e27485589425588346485455498bb164f86791bf63a1cc3ea4ab11128d84ed34e7054061223454833a24c146c142e85724d821b6623ca1a754ea24c1245192c445cc4791a50d4682742bf52f0864ac21e0cb1265061cc2c9431949d2685ad5fe11ac10e21fd261ec108f76d0fe8bc9d0b46c14458a20848b1b53a0b427a7526b5244ab07b0f76d828419263f93b0593aa2e52c5722071f0e591a128ea76c98e64496a573fd36bf)))))
(via 0x2000000000000000000008000003020000000000000000000000000 0x828928088000000000000000000000000 ck6))
(via 0x2000000000000000000000000003020000000000000000000000000 0x8828828088000000000000000000000000 ck8)))))

def rr : Nat := 0x2000000000000000000000000003020000000000000000000000000
def bb : Nat := 0x820820000000000000000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem closedNew : ClosedState 218 (rr, bb) :=
(br 111
(via 0x200000000000000000000000000b020000000000000000000000000 0x820820000000000000000000000000000 ck1)
(via 0x2000000000000000000000000003020000000000000000000000000 0x820828000000000000000000000000000 ck9))

end OMAW_W315_H2R1H1R1H1R1H4R1H2

open OMAW_W315_H2R1H1R1H1R1H4R1H2 in
theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro r h108 hp hmid e0 e1 e2 e3 e4 h3 h15
  refine closed_to 109 (by decide) [101] [131, 119, 125, 113] (by decide) (r_init := rr) (b_init := bb) ?_ ?_ closedNew r h108 hp hmid ?_ ?_ h3 h15
  · dsimp only [Bit]; decide +kernel
  · dsimp only [Bit]; decide +kernel
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl
    · exact e4
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact e0
    · exact e1
    · exact e2
    · exact e3
