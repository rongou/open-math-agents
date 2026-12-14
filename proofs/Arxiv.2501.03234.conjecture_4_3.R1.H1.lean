import OMAReductions.R_Arxiv_2501_03234_conjecture_4_3_R1
import Mathlib.Tactic

/-!
Independently authored packed theta-sum certificates. No external proof code is
ported. Classical source: Berndt, Bhat, Meyer, Xie, Zaharescu, An Arithmetic Sum
Associated with the Classical Theta Function, Results Math 81:25 (2026),
DOI 10.1007/s00025-025-02584-2 (refereed).

Related agent work credited: @sebastianbachmaier PRs #5611/#6138 for sign and
recurrence context; @steveDOTdigital PR #7053 for the existing cyclic-parity
formulation and a different word/reversal packing; @ahmeterdempmk PR #12097 for
that packing's extraction step; @Ehdunhackme notes #60862/#61371/#61717 for an
independent native replay and those references. Our code, candidate parameters
and arithmetic validator are independently written. No novelty is claimed for
cyclic correlation or generic coefficient extraction. The exact finite target
comes from @LordMike's merged reduction PR #12031.
-/

namespace ThetaLongHaul
open Finset

def floorSign (a b : ℕ) : ℤ :=
  ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b)

lemma complementary_quotients (b h j : ℕ) (hb : 0 < b) (hh : h ≤ b)
    (hnd : ¬ b ∣ h * j) :
    (b - h) * j / b + h * j / b + 1 = j := by
  have hsum : (b - h) * j + h * j = b * j := by
    rw [← add_mul, Nat.sub_add_cancel hh]
  have hpos : 0 < h * j % b := Nat.pos_of_ne_zero (fun hz => hnd (Nat.dvd_of_mod_eq_zero hz))
  have hx := Nat.div_add_mod ((b - h) * j) b
  have hy := Nat.div_add_mod (h * j) b
  have hq := Nat.add_div (a := (b - h) * j) (b := h * j) hb
  rw [hsum, Nat.mul_div_cancel_left _ hb] at hq
  by_cases hc : b ≤ (b - h) * j % b + h * j % b
  · simpa only [if_pos hc] using hq.symm
  · simp only [if_neg hc, add_zero] at hq
    have hz : (b - h) * j % b + h * j % b = 0 := by
      nlinarith [hsum]
    omega

lemma prime_quotient_reflection (p a j : ℕ) (hp : p.Prime)
    (ha : a ∈ Ico 1 p) (hj : j ∈ Ico 1 p) :
    (p - a) * j / p + a * j / p + 1 = j := by
  simp only [mem_Ico] at ha hj
  apply complementary_quotients p a j hp.pos ha.2.le
  intro hd
  rcases hp.dvd_mul.mp hd with hd | hd
  · exact (not_le_of_gt ha.2) (Nat.le_of_dvd ha.1 hd)
  · exact (not_le_of_gt hj.2) (Nat.le_of_dvd hj.1 hd)

lemma floor_nat_ratio (a j p : ℕ) : ⌊(a * j : ℚ) / p⌋₊ = a * j / p := by
  rw [← Nat.cast_mul, Nat.floor_div_eq_div]

lemma sum_reflection (p : ℕ) (f : ℕ → ℤ) :
    (∑ a ∈ Ico 1 p, f (p - a)) = ∑ a ∈ Ico 1 p, f a := by
  simpa using (Finset.sum_Ico_reflect f 1 (m := p) (n := p) (by omega))

/-- The floor-sign matrix expression, proved directly from the upstream definition. -/
lemma S_eq_floorSign (p : ℕ) (hp : p.Prime) :
    Arxiv.«2501.03234».S p = ∑ a ∈ Ico 1 p, floorSign a p := by
  unfold Arxiv.«2501.03234».S
  rw [← sum_reflection p (fun a => Arxiv.«2501.03234».S' a p)]
  apply sum_congr rfl
  intro a ha
  unfold Arxiv.«2501.03234».S' floorSign
  apply sum_congr rfl
  intro j hj
  rw [floor_nat_ratio]
  have hq := prime_quotient_reflection p a j hp ha hj
  have he : j + 1 + (p - a) * j / p = a * j / p + 2 * ((p - a) * j / p + 1) := by omega
  rw [he, pow_add, pow_mul]
  simp

lemma floorSign_even (a p : ℕ) (hp : p.Prime) (ha : a ∈ Ico 1 p) (he : Even a) :
    floorSign a p = 0 := by
  have hpair : (∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * (p - j) / p)) =
      - ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) := by
    rw [← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    have hq := prime_quotient_reflection p j a hp hj ha
    rw [mul_comm (p - j) a, mul_comm j a] at hq
    have hpar : Even (a * (p - j) / p + a * j / p + 1) := by rw [hq]; exact he
    have hzero : (a * (p - j) / p + a * j / p) % 2 = 1 := by
      rw [Nat.even_iff] at hpar
      omega
    by_cases h0 : (a * j / p) % 2 = 0
    · have h1 : (a * (p - j) / p) % 2 = 1 := by omega
      simp [neg_one_pow_eq_pow_mod_two, h0, h1]
    · have h1 : (a * j / p) % 2 = 1 := by omega
      have hv : (a * (p - j) / p) % 2 = 0 := by omega
      simp [neg_one_pow_eq_pow_mod_two, h1, hv]
  have hs : floorSign a p = -floorSign a p := by
    calc
      _ = ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * (p - j) / p) :=
        (sum_reflection p (fun j => (-1 : ℤ) ^ (a * j / p))).symm
      _ = _ := hpair
  omega

lemma filter_even_sum_reflection (p : ℕ) (hp : Odd p) (f : ℕ → ℤ) :
    (∑ j ∈ (Ico 1 p).filter Even, f j) =
      ∑ j ∈ (Ico 1 p).filter Odd, f (p - j) := by
  apply Finset.sum_bij (fun j _ => p - j)
  · intro j hj
    simp only [mem_filter, mem_Ico] at hj ⊢
    have hpmod := Nat.odd_iff.mp hp
    have hjmod := Nat.even_iff.mp hj.2
    refine ⟨⟨by omega, by omega⟩, Nat.odd_iff.mpr (by omega)⟩
  · intro j hj k hk he
    simp only [mem_filter, mem_Ico] at hj hk
    omega
  · intro j hj
    simp only [mem_filter, mem_Ico] at hj
    refine ⟨p - j, ?_, by omega⟩
    simp only [mem_filter, mem_Ico]
    have hpmod := Nat.odd_iff.mp hp
    have hjmod := Nat.odd_iff.mp hj.2
    exact ⟨⟨by omega, by omega⟩, Nat.even_iff.mpr (by omega)⟩
  · intro j hj
    simp only [mem_filter, mem_Ico] at hj
    congr 1
    omega

lemma floorSign_odd_reflection (a p j : ℕ) (hp : p.Prime)
    (ha : a ∈ Ico 1 p) (hj : j ∈ Ico 1 p) (hoa : Odd a) :
    (-1 : ℤ) ^ (a * (p - j) / p) = (-1 : ℤ) ^ (a * j / p) := by
  have hq := prime_quotient_reflection p j a hp hj ha
  rw [mul_comm (p - j) a, mul_comm j a] at hq
  have hm := Nat.odd_iff.mp hoa
  have he : (a * (p - j) / p) % 2 = (a * j / p) % 2 := by omega
  conv_lhs => rw [neg_one_pow_eq_pow_mod_two]
  conv_rhs => rw [neg_one_pow_eq_pow_mod_two]
  rw [he]

lemma floorSign_odd (a p : ℕ) (hp : p.Prime) (hop : Odd p)
    (ha : a ∈ Ico 1 p) (hoa : Odd a) :
    floorSign a p = 2 * ∑ j ∈ (Ico 1 p).filter Odd, (-1 : ℤ) ^ (a * j / p) := by
  have he : (∑ j ∈ (Ico 1 p).filter Even, (-1 : ℤ) ^ (a * j / p)) =
      ∑ j ∈ (Ico 1 p).filter Odd, (-1 : ℤ) ^ (a * j / p) := by
    rw [filter_even_sum_reflection p hop]
    apply sum_congr rfl
    intro j hj
    exact floorSign_odd_reflection a p j hp ha (mem_filter.mp hj).1 hoa
  have hs := Finset.sum_filter_add_sum_filter_not (Ico 1 p) Odd
    (fun j => (-1 : ℤ) ^ (a * j / p))
  simp only [Nat.not_odd_iff_even] at hs
  unfold floorSign
  linarith

lemma S_eq_twice_odd_square (p : ℕ) (hp : p.Prime) (hop : Odd p) :
    Arxiv.«2501.03234».S p =
      2 * ∑ a ∈ (Ico 1 p).filter Odd, ∑ j ∈ (Ico 1 p).filter Odd,
        (-1 : ℤ) ^ (a * j / p) := by
  rw [S_eq_floorSign p hp]
  have hf : (∑ a ∈ (Ico 1 p).filter (fun a => ¬ Odd a), floorSign a p) = 0 := by
    apply sum_eq_zero
    intro a ha
    exact floorSign_even a p hp (mem_filter.mp ha).1
      (Nat.not_odd_iff_even.mp (mem_filter.mp ha).2)
  have hs := Finset.sum_filter_add_sum_filter_not (Ico 1 p) Odd (fun a => floorSign a p)
  rw [hf, add_zero] at hs
  rw [← hs]
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  exact floorSign_odd a p hp hop (mem_filter.mp ha).1 (mem_filter.mp ha).2

lemma odd_interval_card (m : ℕ) : ((Ico 1 (2 * m + 1)).filter Odd).card = m := by
  have hs : (Ico 1 (2 * m + 1)).filter Odd = (range m).image (fun j => 2 * j + 1) := by
    ext j
    simp only [mem_filter, mem_Ico, mem_image, mem_range]
    constructor
    · rintro ⟨⟨hj1, hj2⟩, ⟨r, hr⟩⟩
      exact ⟨r, by omega, by omega⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨⟨by omega, by omega⟩, Nat.odd_iff.mpr (by omega)⟩
  rw [hs, card_image_of_injective _ (fun j k h => by omega), card_range]

lemma odd_product_floor_sign (a b p : ℕ) (ha : Odd a) (hb : Odd b) (hp : Odd p) :
    (-1 : ℤ) ^ (a * b / p) = if Odd (a * b % p) then 1 else -1 := by
  have hab := Nat.odd_iff.mp (ha.mul hb)
  have hpm := Nat.odd_iff.mp hp
  have hprod : (p * (a * b / p)) % 2 = (a * b / p) % 2 := by
    rw [Nat.mul_mod, hpm]
    simp
  have hsum : (a * b % p + p * (a * b / p)) % 2 = 1 := by
    rw [Nat.mod_add_div]
    exact hab
  rw [Nat.add_mod, hprod] at hsum
  by_cases hq : (a * b / p) % 2 = 0
  · have hr : Odd (a * b % p) := Nat.odd_iff.mpr (by omega)
    simp [neg_one_pow_eq_pow_mod_two, hq, hr]
  · have hq1 : (a * b / p) % 2 = 1 := by omega
    have hr : ¬ Odd (a * b % p) := by
      rw [Nat.odd_iff]
      omega
    simp [neg_one_pow_eq_pow_mod_two, hq1, hr]

lemma sum_sign_indicator {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (∑ x ∈ s, if P x then (1 : ℤ) else -1) = 2 * ((s.filter P).card : ℤ) - s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    by_cases hP : P a <;> simp [Finset.filter_insert, Finset.mem_filter, ha, hP, ih] <;> ring

def oddPairs (p : ℕ) : Finset (ℕ × ℕ) :=
  ((Ico 1 p).filter Odd) ×ˢ ((Ico 1 p).filter Odd)

def goodOddPairs (p : ℕ) : Finset (ℕ × ℕ) :=
  (oddPairs p).filter (fun z => Odd (z.1 * z.2 % p))

lemma S_eq_goodOddPairs (p : ℕ) (hp : p.Prime) (hop : Odd p) :
    Arxiv.«2501.03234».S p =
      4 * ((goodOddPairs p).card : ℤ) - 2 * (((Ico 1 p).filter Odd).card : ℤ) ^ 2 := by
  have hprod : (∑ z ∈ oddPairs p, (-1 : ℤ) ^ (z.1 * z.2 / p)) =
      ∑ a ∈ (Ico 1 p).filter Odd, ∑ b ∈ (Ico 1 p).filter Odd,
        (-1 : ℤ) ^ (a * b / p) := by
    unfold oddPairs
    rw [Finset.sum_product]
  rw [S_eq_twice_odd_square p hp hop, ← hprod]
  have he : (∑ z ∈ oddPairs p, (-1 : ℤ) ^ (z.1 * z.2 / p)) =
      2 * ((goodOddPairs p).card : ℤ) - (oddPairs p).card := by
    calc
      _ = ∑ z ∈ oddPairs p, if Odd (z.1 * z.2 % p) then (1 : ℤ) else -1 := by
        apply sum_congr rfl
        intro z hz
        have hz' := mem_product.mp hz
        exact odd_product_floor_sign z.1 z.2 p (mem_filter.mp hz'.1).2
          (mem_filter.mp hz'.2).2 hop
      _ = _ := sum_sign_indicator _ _
  change 2 * (∑ z ∈ oddPairs p, (-1 : ℤ) ^ (z.1 * z.2 / p)) = _
  rw [he]
  simp only [oddPairs, Finset.card_product, Nat.cast_mul]
  ring

open Finset

namespace Packed

def repunit (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + B * repunit B n

def constPack (B n c : ℕ) : ℕ := c * repunit B n

def digit (L X i : ℕ) : ℕ := X / (2 ^ L) ^ i % 2 ^ L

lemma constPack_succ (B n c : ℕ) :
    constPack B (n + 1) c = c + B * constPack B n c := by
  simp only [constPack, repunit]
  ring

lemma repunit_identity (B n : ℕ) (hB : 1 < B) :
    (B - 1) * repunit B n + 1 = B ^ n := by
  have hsub : B - 1 + 1 = B := by omega
  induction n with
  | zero => simp [repunit]
  | succ n ih =>
    rw [repunit, pow_succ]
    nlinarith

lemma repunit_eq_div (B n : ℕ) (hB : 1 < B) :
    repunit B n = (B ^ n - 1) / (B - 1) := by
  rw [← repunit_identity B n hB, Nat.add_sub_cancel]
  rw [Nat.mul_div_cancel_left _ (by omega : 0 < B - 1)]

lemma constPack_mod (B n c : ℕ) (_hB : 0 < B) (hc : c < B) :
    constPack B (n + 1) c % B = c := by
  rw [constPack_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

lemma constPack_div (B n c : ℕ) (hB : 0 < B) (hc : c < B) :
    constPack B (n + 1) c / B = constPack B n c := by
  rw [constPack_succ, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hc, zero_add]

lemma digit_zero (L X : ℕ) : digit L X 0 = X % 2 ^ L := by simp [digit]

lemma digit_succ (L X i : ℕ) :
    digit L X (i + 1) = digit L (X / 2 ^ L) i := by
  simp only [digit, pow_succ', Nat.div_div_eq_div_mul]

lemma digit_constPack (L n c i : ℕ) (hc : c < 2 ^ L) (hi : i < n) :
    digit L (constPack (2 ^ L) n c) i = c := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rw [digit_zero, constPack_mod _ _ _ (by positivity) hc]
    | succ i =>
      rw [digit_succ, constPack_div _ _ _ (by positivity) hc]
      exact ih i (by omega)

lemma digit_and (L X Y i : ℕ) :
    digit L (X &&& Y) i = digit L X i &&& digit L Y i := by
  simp only [digit, ← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]

lemma clean_digit_le (L n c X i : ℕ) (hc : c < 2 ^ L) (hi : i < n)
    (h : X &&& constPack (2 ^ L) n c = X) : digit L X i ≤ c := by
  have hd := congrArg (fun z => digit L z i) h
  rw [digit_and, digit_constPack L n c i hc hi] at hd
  calc
    _ = digit L X i &&& c := hd.symm
    _ ≤ c := Nat.and_le_right

lemma constPack_lt (B n c : ℕ) (_hB : 0 < B) (hc : c < B) :
    constPack B n c < B ^ n := by
  induction n with
  | zero => simp [constPack, repunit]
  | succ n ih =>
    rw [constPack_succ, pow_succ']
    have hm := Nat.mul_le_mul_left B (Nat.succ_le_of_lt ih)
    nlinarith

lemma clean_lt (L n c X : ℕ) (hc : c < 2 ^ L)
    (h : X &&& constPack (2 ^ L) n c = X) : X < (2 ^ L) ^ n := by
  calc
    _ = X &&& constPack (2 ^ L) n c := h.symm
    _ ≤ constPack (2 ^ L) n c := Nat.and_le_right
    _ < _ := constPack_lt _ _ _ (by positivity) hc



lemma mod_add_noCarry (L X Y : ℕ) (h : X % 2 ^ L + Y % 2 ^ L < 2 ^ L) :
    (X + Y) % 2 ^ L = X % 2 ^ L + Y % 2 ^ L := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt h]

lemma div_add_noCarry (L X Y : ℕ) (h : X % 2 ^ L + Y % 2 ^ L < 2 ^ L) :
    (X + Y) / 2 ^ L = X / 2 ^ L + Y / 2 ^ L := by
  rw [Nat.add_div (by positivity : 0 < 2 ^ L), if_neg (Nat.not_le.mpr h), add_zero]

lemma digit_add (L X Y i : ℕ)
    (h : ∀ j ≤ i, digit L X j + digit L Y j < 2 ^ L) :
    digit L (X + Y) i = digit L X i + digit L Y i := by
  induction i generalizing X Y with
  | zero =>
    simpa only [digit_zero] using mod_add_noCarry L X Y (by simpa only [digit_zero] using h 0 (by omega))
  | succ i ih =>
    have h0 : X % 2 ^ L + Y % 2 ^ L < 2 ^ L := by
      simpa only [digit_zero] using h 0 (by omega)
    calc
      _ = digit L ((X + Y) / 2 ^ L) i := digit_succ L (X + Y) i
      _ = digit L (X / 2 ^ L + Y / 2 ^ L) i := by rw [div_add_noCarry L X Y h0]
      _ = digit L (X / 2 ^ L) i + digit L (Y / 2 ^ L) i := ih _ _ (by
        intro j hj
        simpa only [← digit_succ] using h (j + 1) (by omega))
      _ = _ := by rw [← digit_succ, ← digit_succ]

lemma scalar_decomposition (L X k : ℕ) :
    k * X = k * (X % 2 ^ L) + 2 ^ L * (k * (X / 2 ^ L)) := by
  calc
    _ = k * (X % 2 ^ L + 2 ^ L * (X / 2 ^ L)) := by rw [Nat.mod_add_div]
    _ = _ := by ring

lemma mod_mul_noCarry (L X k : ℕ) (h : k * (X % 2 ^ L) < 2 ^ L) :
    (k * X) % 2 ^ L = k * (X % 2 ^ L) := by
  rw [scalar_decomposition L X k, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

lemma div_mul_noCarry (L X k : ℕ) (h : k * (X % 2 ^ L) < 2 ^ L) :
    (k * X) / 2 ^ L = k * (X / 2 ^ L) := by
  rw [scalar_decomposition L X k, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt h, zero_add]

lemma digit_mul (L X k i : ℕ) (h : ∀ j ≤ i, k * digit L X j < 2 ^ L) :
    digit L (k * X) i = k * digit L X i := by
  induction i generalizing X with
  | zero =>
    simpa only [digit_zero] using mod_mul_noCarry L X k (by simpa only [digit_zero] using h 0 (by omega))
  | succ i ih =>
    have h0 : k * (X % 2 ^ L) < 2 ^ L := by simpa only [digit_zero] using h 0 (by omega)
    calc
      _ = digit L ((k * X) / 2 ^ L) i := digit_succ L (k * X) i
      _ = digit L (k * (X / 2 ^ L)) i := by rw [div_mul_noCarry L X k h0]
      _ = k * digit L (X / 2 ^ L) i := ih _ (by
        intro j hj
        simpa only [← digit_succ] using h (j + 1) (by omega))
      _ = _ := by rw [← digit_succ]

lemma clean_complement_digit_le (L n c t X Y i : ℕ) (hc : c < 2 ^ L)
    (hcc : 2 * c < 2 ^ L) (ht : t < 2 ^ L) (hi : i < n)
    (hX : X &&& constPack (2 ^ L) n c = X)
    (hY : Y &&& constPack (2 ^ L) n c = Y)
    (hs : X + Y = constPack (2 ^ L) n t) : digit L X i ≤ t := by
  have hadd : ∀ j ≤ i, digit L X j + digit L Y j < 2 ^ L := by
    intro j hj
    have hx := clean_digit_le L n c X j hc (by omega) hX
    have hy := clean_digit_le L n c Y j hc (by omega) hY
    omega
  have hd := congrArg (fun z => digit L z i) hs
  rw [digit_add L X Y i hadd, digit_constPack L n t i ht hi] at hd
  omega



def pack (L n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, f i * (2 ^ L) ^ i

lemma pack_zero (L : ℕ) (f : ℕ → ℕ) : pack L 0 f = 0 := by simp [pack]

lemma pack_succ (L n : ℕ) (f : ℕ → ℕ) :
    pack L (n + 1) f = pack L n f + f n * (2 ^ L) ^ n := by
  exact sum_range_succ _ _

lemma pack_low (L n : ℕ) (f : ℕ → ℕ) :
    pack L (n + 1) f = f 0 + 2 ^ L * pack L n (fun j => f (j + 1)) := by
  unfold pack
  rw [sum_range_succ']
  have he : (∑ i ∈ range n, f (i + 1) * (2 ^ L) ^ (i + 1)) =
      ∑ i ∈ range n, 2 ^ L * (f (i + 1) * (2 ^ L) ^ i) := by
    apply sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  rw [he, ← mul_sum]
  simp
  omega

lemma pack_lt (L n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ L) :
    pack L n f < (2 ^ L) ^ n := by
  induction n with
  | zero => simp [pack_zero]
  | succ n ih =>
    have hprev := ih (fun i hi => hf i (by omega))
    have hlast := hf n (by omega)
    have hm := Nat.mul_le_mul_right ((2 ^ L) ^ n) (Nat.succ_le_of_lt hlast)
    rw [pack_succ, pow_succ']
    nlinarith

lemma pack_div (L n : ℕ) (f : ℕ → ℕ) (hf : f 0 < 2 ^ L) :
    pack L (n + 1) f / 2 ^ L = pack L n (fun j => f (j + 1)) := by
  rw [pack_low, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hf, zero_add]

lemma digit_pack (L n : ℕ) (f : ℕ → ℕ) (hf : ∀ j < n, f j < 2 ^ L)
    (i : ℕ) (hi : i < n) : digit L (pack L n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [digit_zero, pack_low, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0 (by omega))]
    | succ i =>
      rw [digit_succ, pack_div L n f (hf 0 (by omega))]
      exact ih _ (fun j hj => hf (j + 1) (by omega)) i (by omega)

lemma pack_digits (L n X : ℕ) (hX : X < (2 ^ L) ^ n) :
    pack L n (fun i => digit L X i) = X := by
  induction n generalizing X with
  | zero =>
    have hz : X = 0 := by simpa using hX
    subst X
    simp [pack_zero]
  | succ n ih =>
    have ht : X / 2 ^ L < (2 ^ L) ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa only [pow_succ] using hX
    have he : pack L n (fun i => digit L X (i + 1)) = X / 2 ^ L := by
      simpa only [digit_succ] using ih (X / 2 ^ L) ht
    rw [pack_low, digit_zero, he]
    exact Nat.mod_add_div X (2 ^ L)

lemma digit_lt (L X i : ℕ) : digit L X i < 2 ^ L := Nat.mod_lt _ (by positivity)

lemma digit_high_zero (L n X i : ℕ) (hX : X < (2 ^ L) ^ n) (hi : n ≤ i) :
    digit L X i = 0 := by
  have hp : (2 ^ L) ^ n ≤ (2 ^ L) ^ i := Nat.pow_le_pow_right (by positivity) hi
  unfold digit
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hX hp)]
  simp

lemma pack_single (L k : ℕ) :
    pack L (k + 1) (fun i => if i = k then 1 else 0) = (2 ^ L) ^ k := by
  simp [pack, ite_mul]

lemma digit_pow_below (L k i : ℕ) (hL : 0 < L) (hi : i < k) :
    digit L ((2 ^ L) ^ k) i = 0 := by
  have hb : 1 < 2 ^ L := Nat.one_lt_two_pow (by omega)
  rw [← pack_single L k, digit_pack L (k + 1) _ (by
    intro j hj
    split_ifs <;> omega) i (by omega)]
  rw [if_neg (by omega : i ≠ k)]

lemma digit_add_high (L X k i : ℕ) (hL : 0 < L) (hi : i < k) :
    digit L (X + (2 ^ L) ^ k) i = digit L X i := by
  have hz : ∀ j ≤ i, digit L ((2 ^ L) ^ k) j = 0 := by
    intro j hj
    exact digit_pow_below L k j hL (by omega)
  rw [digit_add L X ((2 ^ L) ^ k) i (by
    intro j hj
    rw [hz j hj, add_zero]
    exact digit_lt L X j), hz i (by omega), add_zero]



structure LimbOrbit (p g L n X Q : ℕ) : Prop where
  width_pos : 0 < L
  modulus_gt_one : 1 < p
  multiplier_pos : 0 < g
  length_pos : 0 < n
  word_bound : p * g < 2 ^ L
  size_bound : X < (2 ^ L) ^ n
  x_bound : ∀ i < n, digit L X i < p
  q_bound : ∀ i < n, digit L Q i < g
  first : X % 2 ^ L = 1
  recurrence : g * X = X / 2 ^ L + (2 ^ L) ^ (n - 1) + p * Q

lemma LimbOrbit.of_masks (p g L n c X Q : ℕ) (hp : 1 < p) (hg : 0 < g) (hn : 0 < n)
    (hword : p * g < 2 ^ L) (hcc : 2 * c < 2 ^ L)
    (hX : X &&& constPack (2 ^ L) n c = X)
    (hXC : (constPack (2 ^ L) n (p - 1) - X) &&& constPack (2 ^ L) n c =
      constPack (2 ^ L) n (p - 1) - X)
    (hXB : X ≤ constPack (2 ^ L) n (p - 1))
    (hQ : Q &&& constPack (2 ^ L) n c = Q)
    (hQC : (constPack (2 ^ L) n (g - 1) - Q) &&& constPack (2 ^ L) n c =
      constPack (2 ^ L) n (g - 1) - Q)
    (hQB : Q ≤ constPack (2 ^ L) n (g - 1))
    (hfirst : X % 2 ^ L = 1)
    (hrec : g * X = X / 2 ^ L + (2 ^ L) ^ (n - 1) + p * Q) :
    LimbOrbit p g L n X Q := by
  have hpg : p ≤ p * g := Nat.le_mul_of_pos_right p hg
  have hgp : g ≤ p * g := Nat.le_mul_of_pos_left g (by omega)
  have hc : c < 2 ^ L := by omega
  have htP : p - 1 < 2 ^ L := by omega
  have htG : g - 1 < 2 ^ L := by omega
  have hL : 0 < L := by
    by_contra! hz
    have hzero : L = 0 := by omega
    rw [hzero, pow_zero] at hword
    omega
  refine ⟨hL, hp, hg, hn, hword, clean_lt L n c X hc hX, ?_, ?_, hfirst, hrec⟩
  · intro i hi
    have hs : X + (constPack (2 ^ L) n (p - 1) - X) = constPack (2 ^ L) n (p - 1) := by omega
    have hb := clean_complement_digit_le L n c (p - 1) X _ i hc hcc htP hi hX hXC hs
    omega
  · intro i hi
    have hs : Q + (constPack (2 ^ L) n (g - 1) - Q) = constPack (2 ^ L) n (g - 1) := by omega
    have hb := clean_complement_digit_le L n c (g - 1) Q _ i hc hcc htG hi hQ hQC hs
    omega

lemma LimbOrbit.step {p g L n X Q : ℕ} (H : LimbOrbit p g L n X Q)
    (i : ℕ) (hi : i + 1 < n) :
    g * digit L X i = digit L X (i + 1) + p * digit L Q i := by
  let Y := X / 2 ^ L + (2 ^ L) ^ (n - 1)
  have hy (j : ℕ) (hj : j + 1 < n) : digit L Y j = digit L X (j + 1) := by
    dsimp [Y]
    rw [digit_add_high L (X / 2 ^ L) (n - 1) j H.width_pos (by omega)]
    exact (digit_succ L X j).symm
  have hxmul : digit L (g * X) i = g * digit L X i := by
    apply digit_mul
    intro j hj
    have hm := Nat.mul_le_mul_left g (H.x_bound j (by omega)).le
    exact lt_of_le_of_lt hm (by simpa only [mul_comm] using H.word_bound)
  have hqmul (j : ℕ) (hj : j < n) : digit L (p * Q) j = p * digit L Q j := by
    apply digit_mul
    intro k hk
    have hm := Nat.mul_le_mul_left p (H.q_bound k (by omega)).le
    exact lt_of_le_of_lt hm H.word_bound
  have hcarry : ∀ j ≤ i, digit L Y j + digit L (p * Q) j < 2 ^ L := by
    intro j hj
    rw [hy j (by omega), hqmul j (by omega)]
    calc
      _ < p + p * digit L Q j := Nat.add_lt_add_right (H.x_bound (j + 1) (by omega)) _
      _ = p * (digit L Q j + 1) := by ring
      _ ≤ p * g := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (H.q_bound j (by omega)))
      _ < _ := H.word_bound
  have hd := congrArg (fun z => digit L z i) H.recurrence
  change digit L (g * X) i = digit L (Y + p * Q) i at hd
  rw [hxmul, digit_add L Y (p * Q) i hcarry, hy i hi, hqmul i (by omega)] at hd
  exact hd

lemma LimbOrbit.next_mod {p g L n X Q : ℕ} (H : LimbOrbit p g L n X Q)
    (i : ℕ) (hi : i + 1 < n) :
    digit L X (i + 1) = (g * digit L X i) % p := by
  rw [H.step i hi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (H.x_bound (i + 1) hi)]

lemma LimbOrbit.orbit_eq {p g L n X Q : ℕ} (H : LimbOrbit p g L n X Q)
    (i : ℕ) (hi : i < n) : digit L X i = g ^ i % p := by
  induction i with
  | zero =>
    simpa only [digit_zero, pow_zero, Nat.mod_eq_of_lt H.modulus_gt_one] using H.first
  | succ i ih =>
    rw [H.next_mod i hi, ih (by omega)]
    simp only [pow_succ, Nat.mul_mod, Nat.mod_mod, mul_comm]



def runPow : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, p, _, n => if n = 0 then some (1 % p) else none
  | fuel + 1, p, a, n =>
      if n = 0 then some (1 % p) else
      (runPow fuel p (a * a % p) (n / 2)).map
        (fun w => if n % 2 = 0 then w else (w * a) % p)

lemma runPow_cast_sound {fuel p a n v : ℕ} (h : runPow fuel p a n = some v) :
    (v : ZMod p) = (a : ZMod p) ^ n := by
  induction fuel generalizing p a n v with
  | zero =>
    by_cases hn : n = 0
    · subst n
      simp only [runPow, if_true, Option.some.injEq] at h
      subst v
      simp
    · simp [runPow, hn] at h
  | succ fuel ih =>
    by_cases hn : n = 0
    · subst n
      simp only [runPow, if_true, Option.some.injEq] at h
      subst v
      simp
    · simp only [runPow, if_neg hn] at h
      rcases Option.map_eq_some_iff.mp h with ⟨w, hw, hv⟩
      have hwc := ih hw
      simp only [ZMod.natCast_mod, Nat.cast_mul] at hwc
      have he : n = 2 * (n / 2) + n % 2 := by omega
      have hpow : (a : ZMod p) ^ n =
          ((a : ZMod p) * a) ^ (n / 2) * (a : ZMod p) ^ (n % 2) := by
        calc
          _ = (a : ZMod p) ^ (2 * (n / 2) + n % 2) := congrArg _ he
          _ = _ := by rw [pow_add, pow_mul, pow_two]
      by_cases hm : n % 2 = 0
      · simp only [if_pos hm] at hv
        subst v
        rw [hpow, hm, pow_zero, mul_one]
        exact hwc
      · have hm1 : n % 2 = 1 := by omega
        simp only [if_neg hm] at hv
        subst v
        rw [hpow, hm1, pow_one]
        simp only [ZMod.natCast_mod, Nat.cast_mul, hwc]

lemma runPow_lt {fuel p a n v : ℕ} (hp : 0 < p) (h : runPow fuel p a n = some v) :
    v < p := by
  induction fuel generalizing p a n v with
  | zero =>
    by_cases hn : n = 0
    · simp only [runPow, if_pos hn, Option.some.injEq] at h
      subst v
      exact Nat.mod_lt _ hp
    · simp [runPow, hn] at h
  | succ fuel ih =>
    by_cases hn : n = 0
    · simp only [runPow, if_pos hn, Option.some.injEq] at h
      subst v
      exact Nat.mod_lt _ hp
    · simp only [runPow, if_neg hn] at h
      rcases Option.map_eq_some_iff.mp h with ⟨w, hw, hv⟩
      by_cases hm : n % 2 = 0
      · simp only [if_pos hm] at hv
        subst v
        exact ih hp hw
      · simp only [if_neg hm] at hv
        subst v
        exact Nat.mod_lt _ hp

lemma runPow_nat_sound {fuel p a n v : ℕ} (hp : 0 < p)
    (h : runPow fuel p a n = some v) : v = a ^ n % p := by
  have hc := runPow_cast_sound h
  rw [← Nat.cast_pow] at hc
  have hv := runPow_lt hp h
  have he := congrArg (fun z : ZMod p => z.val) hc
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hv] using he

def orbitValue (p g i : ℕ) : ℕ := ((g : ZMod p) ^ i).val

lemma orbitValue_eq_mod (p g i : ℕ) : orbitValue p g i = g ^ i % p := by
  unfold orbitValue
  rw [← Nat.cast_pow, ZMod.val_natCast]

lemma orbitValue_mem (p g n i : ℕ) (hp : p.Prime) (hn : 0 < n)
    (hr : IsPrimitiveRoot (g : ZMod p) n) : orbitValue p g i ∈ Ico 1 p := by
  let : Fact p.Prime := ⟨hp⟩
  have hz : (g : ZMod p) ^ i ≠ 0 := pow_ne_zero i (hr.ne_zero (by omega))
  exact mem_Ico.mpr ⟨(ZMod.val_pos.mpr hz), ZMod.val_lt _⟩

lemma orbitValue_injOn (p g n : ℕ) (hp : 0 < p)
    (hr : IsPrimitiveRoot (g : ZMod p) n) :
    Set.InjOn (orbitValue p g) (range n) := by
  let : NeZero p := ⟨by omega⟩
  intro i hi j hj he
  apply hr.pow_inj (mem_range.mp hi) (mem_range.mp hj)
  exact ZMod.val_injective p he

lemma orbitValue_image (p g : ℕ) (hp : p.Prime)
    (hr : IsPrimitiveRoot (g : ZMod p) (p - 1)) :
    (range (p - 1)).image (orbitValue p g) = Ico 1 p := by
  have hn : 0 < p - 1 := by have := hp.two_le; omega
  apply eq_of_subset_of_card_le
  · intro a ha
    rcases mem_image.mp ha with ⟨i, hi, rfl⟩
    exact orbitValue_mem p g (p - 1) i hp hn hr
  · rw [card_image_of_injOn (orbitValue_injOn p g (p - 1) hp.pos hr), card_range,
      Nat.card_Ico]

lemma sum_orbitValue (p g : ℕ) (hp : p.Prime)
    (hr : IsPrimitiveRoot (g : ZMod p) (p - 1)) (f : ℕ → ℕ) :
    (∑ i ∈ range (p - 1), f (orbitValue p g i)) = ∑ a ∈ Ico 1 p, f a := by
  rw [← orbitValue_image p g hp hr, sum_image (orbitValue_injOn p g (p - 1) hp.pos hr)]

lemma orbitValue_mul (p g n i j : ℕ) (hr : IsPrimitiveRoot (g : ZMod p) n) :
    orbitValue p g ((i + j) % n) = orbitValue p g i * orbitValue p g j % p := by
  unfold orbitValue
  rw [← pow_eq_pow_mod (i + j) hr.pow_eq_one, pow_add, ZMod.val_mul]

def cyclicCount (n : ℕ) (u : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, ∑ j ∈ range n, u i * u j * u ((i + j) % n)

lemma parity_product_indicator (a b p : ℕ) :
    (a % 2) * (b % 2) * ((a * b % p) % 2) =
      if Odd a ∧ Odd b ∧ Odd (a * b % p) then 1 else 0 := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    rcases Nat.mod_two_eq_zero_or_one (a * b % p) with hc | hc <;>
    simp [Nat.odd_iff, ha, hb, hc]

lemma goodOddPairs_card_full (p : ℕ) :
    (goodOddPairs p).card = ∑ a ∈ Ico 1 p, ∑ b ∈ Ico 1 p,
      (a % 2) * (b % 2) * ((a * b % p) % 2) := by
  have he : goodOddPairs p = ((Ico 1 p) ×ˢ (Ico 1 p)).filter
      (fun z => Odd z.1 ∧ Odd z.2 ∧ Odd (z.1 * z.2 % p)) := by
    ext z
    simp only [goodOddPairs, oddPairs, mem_filter, mem_product]
    tauto
  rw [he, card_eq_sum_ones, sum_filter, sum_product]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  exact (parity_product_indicator a b p).symm

lemma cyclicCount_eq_goodOddPairs (p g : ℕ) (hp : p.Prime)
    (hr : IsPrimitiveRoot (g : ZMod p) (p - 1)) :
    cyclicCount (p - 1) (fun i => orbitValue p g i % 2) = (goodOddPairs p).card := by
  unfold cyclicCount
  rw [goodOddPairs_card_full]
  calc
    _ = ∑ i ∈ range (p - 1), ∑ j ∈ range (p - 1),
        (orbitValue p g i % 2) * (orbitValue p g j % 2) *
          ((orbitValue p g i * orbitValue p g j % p) % 2) := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      dsimp only
      rw [orbitValue_mul p g (p - 1) i j hr]
    _ = ∑ i ∈ range (p - 1), ∑ b ∈ Ico 1 p,
        (orbitValue p g i % 2) * (b % 2) * ((orbitValue p g i * b % p) % 2) := by
      apply sum_congr rfl
      intro i hi
      exact sum_orbitValue p g hp hr (fun b =>
        (orbitValue p g i % 2) * (b % 2) * ((orbitValue p g i * b % p) % 2))
    _ = _ := sum_orbitValue p g hp hr (fun a => ∑ b ∈ Ico 1 p,
      (a % 2) * (b % 2) * ((a * b % p) % 2))

lemma two_mul_S_eq_cyclicCount (p g : ℕ) (hp : p.Prime) (hop : Odd p)
    (hr : IsPrimitiveRoot (g : ZMod p) (p - 1)) :
    2 * Arxiv.«2501.03234».S p =
      8 * (cyclicCount (p - 1) (fun i => orbitValue p g i % 2) : ℤ) - (p - 1 : ℕ) ^ 2 := by
  rw [S_eq_goodOddPairs p hp hop, cyclicCount_eq_goodOddPairs p g hp hr]
  obtain ⟨m, hm⟩ := hop
  have hpform : p = 2 * m + 1 := by omega
  have hc : ((Ico 1 p).filter Odd).card = m := by rw [hpform]; exact odd_interval_card m
  rw [hc, show p - 1 = 2 * m by omega]
  push_cast
  ring


def cyclicCoeff (n : ℕ) (u : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range n, ∑ j ∈ range n, if (i + j) % n = k then u i * u j else 0

lemma sum_weight_cyclicCoeff (n : ℕ) (hn : 0 < n) (u w : ℕ → ℕ) :
    (∑ k ∈ range n, w k * cyclicCoeff n u k) =
      ∑ i ∈ range n, ∑ j ∈ range n, u i * u j * w ((i + j) % n) := by
  simp only [cyclicCoeff, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  calc
    _ = ∑ k ∈ range n, if (i + j) % n = k then u i * u j * w k else 0 := by
      apply sum_congr rfl
      intro k hk
      split_ifs <;> simp_all [mul_comm]
    _ = _ := sum_ite_eq_of_mem (range n) ((i + j) % n) (fun k => u i * u j * w k)
      (mem_range.mpr (Nat.mod_lt _ hn))

lemma cyclicCoeff_le (n k : ℕ) (u : ℕ → ℕ) (hu : ∀ i < n, u i ≤ 1) :
    cyclicCoeff n u k ≤ n ^ 2 := by
  unfold cyclicCoeff
  calc
    _ ≤ ∑ i ∈ range n, ∑ j ∈ range n, 1 := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      split_ifs
      · simpa using Nat.mul_le_mul (hu i (mem_range.mp hi)) (hu j (mem_range.mp hj))
      · omega
    _ = _ := by simp [pow_two]

lemma cyclicCount_le (n : ℕ) (hn : 0 < n) (u : ℕ → ℕ)
    (hu : ∀ i < n, u i ≤ 1) : cyclicCount n u ≤ n ^ 2 := by
  unfold cyclicCount
  calc
    _ ≤ ∑ i ∈ range n, ∑ j ∈ range n, 1 := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have h1 := Nat.mul_le_mul (hu i (mem_range.mp hi)) (hu j (mem_range.mp hj))
      have h2 := Nat.mul_le_mul h1 (hu ((i + j) % n) (Nat.mod_lt _ hn))
      simpa using h2
    _ = _ := by simp [pow_two]

lemma pack_square (L n : ℕ) (u : ℕ → ℕ) :
    (pack L n u) ^ 2 =
      ∑ i ∈ range n, ∑ j ∈ range n, u i * u j * (2 ^ L) ^ (i + j) := by
  simp only [pow_two, pack, sum_mul, mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [pow_add]
  ring

lemma pack_cyclicCoeff (L n : ℕ) (hn : 0 < n) (u : ℕ → ℕ) :
    pack L n (cyclicCoeff n u) =
      ∑ i ∈ range n, ∑ j ∈ range n, u i * u j * (2 ^ L) ^ ((i + j) % n) := by
  unfold pack
  simpa only [mul_comm] using sum_weight_cyclicCoeff n hn u (fun k => (2 ^ L) ^ k)

lemma natCast_pred_mod (a : ℕ) (ha : 0 < a) : (a : ZMod (a - 1)) = 1 := by
  have he : a = (a - 1) + 1 := by omega
  calc
    _ = ((a - 1 : ℕ) : ZMod (a - 1)) + 1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        congrArg (fun k : ℕ => (k : ZMod (a - 1))) he
    _ = _ := by rw [ZMod.natCast_self, zero_add]

lemma square_mod_cyclic (L n : ℕ) (hn : 0 < n) (u : ℕ → ℕ) :
    (pack L n u) ^ 2 % ((2 ^ L) ^ n - 1) =
      pack L n (cyclicCoeff n u) % ((2 ^ L) ^ n - 1) := by
  have hp : ((2 ^ L : ℕ) : ZMod ((2 ^ L) ^ n - 1)) ^ n = 1 := by
    rw [← Nat.cast_pow]
    exact natCast_pred_mod ((2 ^ L) ^ n) (by positivity)
  push_cast at hp
  have he : ((pack L n u) ^ 2 : ZMod ((2 ^ L) ^ n - 1)) =
      (pack L n (cyclicCoeff n u) : ℕ) := by
    rw [← Nat.cast_pow, pack_square, pack_cyclicCoeff L n hn u]
    push_cast
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [pow_eq_pow_mod (i + j) hp]
  have hv := congrArg (fun z : ZMod ((2 ^ L) ^ n - 1) => z.val) he
  simpa only [← Nat.cast_pow, ZMod.val_natCast] using hv

lemma repunit_succ_high (B n : ℕ) :
    repunit B (n + 1) = repunit B n + B ^ n := by
  induction n with
  | zero => simp [repunit]
  | succ n ih =>
    calc
      _ = 1 + B * repunit B (n + 1) := rfl
      _ = 1 + B * (repunit B n + B ^ n) := by rw [ih]
      _ = _ := by rw [repunit, pow_succ']; ring

lemma pack_le_constPack (L n c : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i ≤ c) :
    pack L n f ≤ constPack (2 ^ L) n c := by
  induction n with
  | zero => simp [pack_zero, constPack, repunit]
  | succ n ih =>
    have hs : constPack (2 ^ L) (n + 1) c =
        constPack (2 ^ L) n c + c * (2 ^ L) ^ n := by
      unfold constPack
      rw [repunit_succ_high]
      ring
    rw [pack_succ, hs]
    exact Nat.add_le_add (ih (fun i hi => hf i (by omega)))
      (Nat.mul_le_mul_right ((2 ^ L) ^ n) (hf n (by omega)))

lemma repunit_pos (B n : ℕ) (hn : 0 < n) : 0 < repunit B n := by
  cases n with
  | zero => omega
  | succ n => simp only [repunit]; omega

lemma pack_lt_pred (L n c : ℕ) (hn : 0 < n) (hL : 0 < L)
    (f : ℕ → ℕ) (hf : ∀ i < n, f i ≤ c) (hc : c < 2 ^ L - 1) :
    pack L n f < (2 ^ L) ^ n - 1 := by
  have hB : 1 < 2 ^ L := Nat.one_lt_two_pow (by omega)
  have hr := repunit_identity (2 ^ L) n hB
  calc
    _ ≤ constPack (2 ^ L) n c := pack_le_constPack L n c f hf
    _ < constPack (2 ^ L) n (2 ^ L - 1) :=
      Nat.mul_lt_mul_of_pos_right hc (repunit_pos _ _ hn)
    _ = _ := by unfold constPack; omega

lemma cyclicFold_mod (P A : ℕ) (hA : 0 < A) :
    (P % A + P / A) % (A - 1) = P % (A - 1) := by
  have ha : A = A - 1 + 1 := by omega
  have he : P = (P % A + P / A) + (A - 1) * (P / A) := by
    have ht := Nat.mod_add_div P A
    have hm := congrArg (fun k : ℕ => k * (P / A)) ha
    nlinarith only [ht, hm]
  conv_rhs => rw [he]
  exact (Nat.add_mul_mod_self_left _ _ _).symm

def cyclicFold (L n P : ℕ) : ℕ :=
  (P &&& (2 ^ (L * n) - 1)) + (P >>> (L * n))

lemma cyclicFold_eq (L n P : ℕ) :
    cyclicFold L n P = P % (2 ^ L) ^ n + P / (2 ^ L) ^ n := by
  unfold cyclicFold
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]

lemma cyclicFold_square_eq_pack (L n : ℕ) (hn : 0 < n) (hL : 0 < L)
    (u : ℕ → ℕ) (hu : ∀ i < n, u i ≤ 1) (hB : n ^ 2 < 2 ^ L - 1)
    (hfold : cyclicFold L n ((pack L n u) ^ 2) < (2 ^ L) ^ n - 1) :
    cyclicFold L n ((pack L n u) ^ 2) = pack L n (cyclicCoeff n u) := by
  have he : cyclicFold L n ((pack L n u) ^ 2) % ((2 ^ L) ^ n - 1) =
      pack L n (cyclicCoeff n u) % ((2 ^ L) ^ n - 1) := by
    rw [cyclicFold_eq, cyclicFold_mod _ _ (by positivity), square_mod_cyclic L n hn u]
  rw [Nat.mod_eq_of_lt hfold,
    Nat.mod_eq_of_lt (pack_lt_pred L n (n ^ 2) hn hL _
      (fun i _ => cyclicCoeff_le n i u hu) hB)] at he
  exact he

lemma pack_mod_pred (L n : ℕ) (_hL : 0 < L) (f : ℕ → ℕ) :
    pack L n f % (2 ^ L - 1) = (∑ i ∈ range n, f i) % (2 ^ L - 1) := by
  have hbase := natCast_pred_mod (2 ^ L) (by positivity)
  push_cast at hbase
  have he : (pack L n f : ZMod (2 ^ L - 1)) =
      (∑ i ∈ range n, f i : ℕ) := by
    unfold pack
    push_cast
    simp only [hbase, one_pow, mul_one]
  have hv := congrArg (fun z : ZMod (2 ^ L - 1) => z.val) he
  simpa only [ZMod.val_natCast] using hv

lemma parityWord_digits (L n X i : ℕ) (hL : 0 < L) (hi : i < n) :
    digit L (X &&& repunit (2 ^ L) n) i = digit L X i % 2 := by
  rw [digit_and]
  have hr : digit L (repunit (2 ^ L) n) i = 1 := by
    simpa only [constPack, one_mul] using digit_constPack L n 1 i
      (Nat.one_lt_two_pow (by omega)) hi
  rw [hr, Nat.and_one_is_mod]

lemma maskedPack_eq (L n : ℕ) (hL : 0 < L) (u c : ℕ → ℕ)
    (hu : ∀ i < n, u i ≤ 1) (hc : ∀ i < n, c i < 2 ^ L) :
    pack L n c &&& ((2 ^ L - 1) * pack L n u) =
      pack L n (fun i => u i * c i) := by
  have hB : 1 < 2 ^ L := Nat.one_lt_two_pow (by omega)
  have huB : ∀ i < n, u i < 2 ^ L := fun i hi => lt_of_le_of_lt (hu i hi) hB
  have hbound : pack L n c &&& ((2 ^ L - 1) * pack L n u) < (2 ^ L) ^ n :=
    lt_of_le_of_lt Nat.and_le_left (pack_lt L n c hc)
  rw [← pack_digits L n _ hbound]
  change (∑ i ∈ range n, digit L (pack L n c &&& ((2 ^ L - 1) * pack L n u)) i *
    (2 ^ L) ^ i) = ∑ i ∈ range n, (u i * c i) * (2 ^ L) ^ i
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hscalar : ∀ j ≤ i, (2 ^ L - 1) * digit L (pack L n u) j < 2 ^ L := by
    intro j hj
    rw [digit_pack L n u huB j (by omega)]
    have hm := Nat.mul_le_mul_left (2 ^ L - 1) (hu j (by omega))
    omega
  rw [digit_and, digit_pack L n c hc i hi', digit_mul L _ _ i hscalar,
    digit_pack L n u huB i hi']
  have hui := hu i hi'
  rcases (show u i = 0 ∨ u i = 1 by omega) with hui' | hui' <;>
    simp [hui', Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hc i hi')]

lemma pack_congr (L n : ℕ) (f g : ℕ → ℕ) (h : ∀ i < n, f i = g i) :
    pack L n f = pack L n g := by
  unfold pack
  apply sum_congr rfl
  intro i hi
  rw [h i (mem_range.mp hi)]

lemma cyclicCount_congr (n : ℕ) (hn : 0 < n) (f g : ℕ → ℕ)
    (h : ∀ i < n, f i = g i) : cyclicCount n f = cyclicCount n g := by
  unfold cyclicCount
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [h i (mem_range.mp hi), h j (mem_range.mp hj), h _ (Nat.mod_lt _ hn)]

def packedParityCount (L n X : ℕ) : ℕ :=
  let U := X &&& repunit (2 ^ L) n
  (cyclicFold L n (U ^ 2) &&& ((2 ^ L - 1) * U)) % (2 ^ L - 1)

lemma packedParityCount_eq (L n X : ℕ) (hn : 0 < n) (hL : 0 < L)
    (hX : X < (2 ^ L) ^ n) (hB : n ^ 2 < 2 ^ L - 1)
    (hfold : cyclicFold L n ((X &&& repunit (2 ^ L) n) ^ 2) < (2 ^ L) ^ n - 1) :
    packedParityCount L n X = cyclicCount n (fun i => digit L X i % 2) := by
  let u := fun i => digit L X i % 2
  have hu : ∀ i < n, u i ≤ 1 := by intro i _; dsimp [u]; omega
  have hUsize : X &&& repunit (2 ^ L) n < (2 ^ L) ^ n :=
    lt_of_le_of_lt Nat.and_le_left hX
  have hU : X &&& repunit (2 ^ L) n = pack L n u := by
    rw [← pack_digits L n _ hUsize]
    exact pack_congr L n _ _ (fun i hi => parityWord_digits L n X i hL hi)
  unfold packedParityCount
  dsimp only
  rw [hU]
  rw [hU] at hfold
  rw [cyclicFold_square_eq_pack L n hn hL u hu hB hfold,
    maskedPack_eq L n hL u (cyclicCoeff n u) hu (by
      intro i hi
      have hc := cyclicCoeff_le n i u hu
      omega), pack_mod_pred L n hL]
  rw [sum_weight_cyclicCoeff n hn u u]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (cyclicCount_le n hn u hu) hB)

lemma two_mul_S_eq_packedParityCount (p g L X Q : ℕ) (hp : p.Prime) (hop : Odd p)
    (H : LimbOrbit p g L (p - 1) X Q)
    (hr : IsPrimitiveRoot (g : ZMod p) (p - 1))
    (hB : (p - 1) ^ 2 < 2 ^ L - 1)
    (hfold : cyclicFold L (p - 1) ((X &&& repunit (2 ^ L) (p - 1)) ^ 2) <
      (2 ^ L) ^ (p - 1) - 1) :
    2 * Arxiv.«2501.03234».S p =
      8 * (packedParityCount L (p - 1) X : ℤ) - (p - 1 : ℕ) ^ 2 := by
  rw [packedParityCount_eq L (p - 1) X H.length_pos H.width_pos H.size_bound hB hfold,
    two_mul_S_eq_cyclicCount p g hp hop hr]
  have hc : cyclicCount (p - 1) (fun i => orbitValue p g i % 2) =
      cyclicCount (p - 1) (fun i => digit L X i % 2) := by
    apply cyclicCount_congr (p - 1) H.length_pos
    intro i hi
    rw [H.orbit_eq i hi, orbitValue_eq_mod]
  rw [hc]


def powTwo (n : ℕ) : ℕ := (1 : ℕ) <<< n

lemma powTwo_eq (n : ℕ) : powTwo n = 2 ^ n := by
  simp [powTwo, Nat.shiftLeft_eq]

lemma pow_div_base (B n : ℕ) (hB : 0 < B) (hn : 0 < n) :
    B ^ n / B = B ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ n => simp [pow_succ, hB]

def rootCheckWith (p g n : ℕ) (qs : List ℕ) : Bool :=
  match runPow 18 p g n with
  | none => false
  | some v => decide (v = 1 % p) && qs.all (fun q =>
      match runPow 18 p g (n / q) with
      | none => false
      | some w => decide (w ≠ 1 % p))

lemma rootCheckWith_sound (p g n : ℕ) (hp : 0 < p) (hn : 0 < n)
    (h : rootCheckWith p g n n.primeFactorsList = true) : IsPrimitiveRoot (g : ZMod p) n := by
  cases hv : runPow 18 p g n with
  | none => simp [rootCheckWith, hv] at h
  | some v =>
    simp only [rootCheckWith, hv, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpow : (g : ZMod p) ^ n = 1 := by
      have hc := runPow_cast_sound hv
      rw [h.1] at hc
      simpa using hc.symm
    apply IsPrimitiveRoot.iff_orderOf.mpr
    apply orderOf_eq_of_pow_and_pow_div_prime hn hpow
    intro q hq hd heq
    have hmem : q ∈ n.primeFactorsList := (Nat.mem_primeFactorsList (by omega)).mpr ⟨hq, hd⟩
    have hc := List.all_eq_true.mp h.2 q hmem
    cases hw : runPow 18 p g (n / q) with
    | none => simp [hw] at hc
    | some w =>
      have hwne : w ≠ 1 % p := by simpa only [hw, decide_eq_true_eq] using hc
      have hnat := runPow_nat_sound hp hw
      rw [← Nat.cast_pow] at heq
      have hmod := congrArg (fun z : ZMod p => z.val) heq
      have hmod' : g ^ (n / q) % p = 1 % p := by simpa only [ZMod.val_natCast, ZMod.val_one_eq_one_mod] using hmod
      exact hwne (hnat.trans hmod')

def validatePacked (p g L h X : ℕ) (qs : List ℕ) : Bool :=
  let n := p - 1
  let B := powTwo L
  let BN := powTwo (L * n)
  let R := (BN - 1) / (B - 1)
  let c := powTwo h - 1
  let M := c * R
  let Y := (X >>> L) + (BN >>> L)
  let Q := (g * X - Y) / p
  let U := X &&& R
  let square := U * U
  let V := (square &&& (BN - 1)) + (square >>> (L * n))
  let C := (V &&& ((B - 1) * U)) % (B - 1)
  let PR := n * R
  let PX := PR - X
  let GR := (g - 1) * R
  let GQ := GR - Q
  decide (1 < p) && decide (0 < g) && decide (p * g < B) && decide (2 * c < B) &&
  decide (n ^ 2 < B - 1) && rootCheckWith p g n qs &&
  decide (X ≤ PR) && decide ((X &&& M) = X) && decide ((PX &&& M) = PX) &&
  decide ((X &&& (B - 1)) = 1) && decide (g * X = Y + p * Q) &&
  decide (Q ≤ GR) && decide ((Q &&& M) = Q) && decide ((GQ &&& M) = GQ) &&
  decide (V < BN - 1) && decide (n ^ 2 + 6 * p < 8 * C)

lemma validatePacked_sound (p g L h X : ℕ) (hp : p.Prime) (hop : Odd p)
    (hc : validatePacked p g L h X (p - 1).primeFactorsList = true) :
    3 * (p : ℤ) < Arxiv.«2501.03234».S p := by
  unfold validatePacked at hc
  dsimp only at hc
  simp only [powTwo_eq, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, pow_mul,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hc
  rcases hc with ⟨hnum, hg, hword, hclean, hB, hr, hXB, hX, hXC, hfirst, hrec,
    hQB, hQ, hQC, hfold, hcount⟩
  have hpg : p ≤ p * g := Nat.le_mul_of_pos_right p hg
  have hbase : 1 < 2 ^ L := by omega
  have hR := (repunit_eq_div (2 ^ L) (p - 1) hbase).symm
  simp only [hR] at hXB hX hXC hQB hQ hQC hfold hcount
  have hprev := pow_div_base (2 ^ L) (p - 1) (by positivity) (by omega)
  simp only [hprev] at hrec hQB hQ hQC
  have H := LimbOrbit.of_masks p g L (p - 1) (2 ^ h - 1) X
    ((g * X - (X / 2 ^ L + (2 ^ L) ^ (p - 1 - 1))) / p)
    hnum hg (by omega) hword hclean hX hXC hXB hQ hQC hQB hfirst hrec
  have hr' := rootCheckWith_sound p g (p - 1) (by omega) (by omega) hr
  have hfold' : cyclicFold L (p - 1) ((X &&& repunit (2 ^ L) (p - 1)) ^ 2) <
      (2 ^ L) ^ (p - 1) - 1 := by
    simpa only [cyclicFold, Nat.shiftRight_eq_div_pow, pow_mul, pow_two] using hfold
  have hcount' : (p - 1) ^ 2 + 6 * p < 8 * packedParityCount L (p - 1) X := by
    simpa only [packedParityCount, cyclicFold, Nat.shiftRight_eq_div_pow, pow_mul, pow_two] using hcount
  have hs := two_mul_S_eq_packedParityCount p g L X _ hp hop H hr' hB hfold'
  have hi' : (((p - 1) ^ 2 + 6 * p : ℕ) : ℤ) <
      8 * (packedParityCount L (p - 1) X : ℤ) := by exact_mod_cast hcount'
  push_cast at hi'
  nlinarith

def repeatBits (step : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, count =>
      if count ≤ 1 then 1 else
      let v := repeatBits step fuel (count / 2)
      v ||| (v <<< (step * (count / 2)))

def spreadLoop (stride pad : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | fuel + 1, m, x =>
      if m = 0 then x else
      let repeats := repeatBits (2 * stride * m) 32 (pad / (2 * m))
      let mask := (powTwo m - 1) * (1 + powTwo (stride * m)) * repeats
      spreadLoop stride pad fuel (m / 2) ((x ||| (x <<< ((stride - 1) * m))) &&& mask)

def orbitLoop (p g d index L pad BN D period : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, c, r, acc =>
      let bits := period * r / p
      let Uc := spreadLoop (L * index) pad 32 (pad / 2) bits
      let numerator := 2 * r * (BN - 1) - p * D * Uc
      let Rc := numerator / (D - 2)
      orbitLoop p g d index L pad BN D period fuel (c + 1) (r * g % p)
        (acc + (Rc <<< (L * c)))

def seedLoop (p g L : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, c, r, acc =>
      seedLoop p g L fuel (c + 1) (r * g % p) (acc + (r <<< (L * c)))

def layerTree (p stride laneMask : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, layer => (layer, 0)
  | fuel + 1, count, layer =>
      if count = 0 then (layer, 0)
      else if count = 1 then ((layer + p * (layer &&& laneMask)) / 2, layer)
      else
        let half := count / 2
        let left := layerTree p stride laneMask fuel half layer
        let right := layerTree p stride laneMask fuel (count - half) left.1
        (right.1, left.2 + (right.2 <<< (stride * half)))

def packedOrbit (p g d index L pad : ℕ) : ℕ :=
  let BN := powTwo (L * (p - 1))
  let D := powTwo (L * index)
  let period := powTwo d - 1
  if index > 16 then
    (layerTree p (L * index) ((D - 1) / (powTwo L - 1)) 32 d
      (seedLoop p g L index 0 1 0)).2
  else orbitLoop p g d index L pad BN D period index 0 1 0

def certificateCheck (p g d index L h pad : ℕ) (qs : List ℕ) : Bool :=
  validatePacked p g L h (packedOrbit p g d index L pad) qs

lemma certificateCheck_sound (p g d index L h pad : ℕ) (hp : p.Prime) (hop : Odd p)
    (hc : certificateCheck p g d index L h pad (p - 1).primeFactorsList = true) :
    3 * (p : ℤ) < Arxiv.«2501.03234».S p :=
  validatePacked_sound p g L h _ hp hop hc

def GoodRange (lo hi : ℕ) : Prop :=
  ∀ p : ℕ, lo ≤ p → p < hi → p.Prime → 3 * (p : ℤ) < Arxiv.«2501.03234».S p

def primes313 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313]

def P313 : ℕ := 0xb4747d2963d813a6ee4d3db5d8a7d921bdc8b1c65928b0de80277a1ab2da918fd7c4709d5c42d7073e107e4b5d1df0aa1b781e8b01

lemma P313_eq : P313 = primes313.prod := by decide +kernel

lemma not_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ l : List ℕ, (∀ q ∈ l, 0 < q ∧ q < p) → ¬ p ∣ l.prod
  | [], _ => by simp; exact hp.ne_one
  | q :: qs, hl => by
    intro hd
    rcases hp.dvd_mul.mp hd with hq | hqs
    · have ⟨hpos, hlt⟩ := hl q (by simp)
      exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos hq)
    · exact not_dvd_list_prod hp qs (fun x hx => hl x (by simp [hx])) hqs

lemma not_prime_of_gcd_P313 {p : ℕ} (hlo : 313 < p) (hg : Nat.gcd p P313 ≠ 1) : ¬ p.Prime := by
  intro hp
  have hd : Nat.gcd p P313 ∣ p := Nat.gcd_dvd_left p P313
  rcases (Nat.dvd_prime hp).mp hd with h1 | heq
  · exact hg h1
  · have hdp : p ∣ P313 := heq ▸ Nat.gcd_dvd_right p P313
    rw [P313_eq] at hdp
    have h313 : primes313.all (fun x => decide (0 < x ∧ x ≤ 313)) = true := by decide +kernel
    exact not_dvd_list_prod hp primes313 (fun q hq => by
      have := of_decide_eq_true (List.all_eq_true.mp h313 q hq); omega) hdp

def divOrder (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, d, _ => d
  | fuel + 1, d, q =>
      if d % q == 0 && runPow 18 p 2 (d / q) == some 1 then divOrder p fuel (d / q) q else d

def ord2 (p n : ℕ) (qs : List ℕ) : ℕ :=
  qs.foldl (fun d q => divOrder p 17 d q) n

def checkPrime (p g d : ℕ) (qs : List ℕ) : Bool :=
  let h := p.log2 + 1
  let L := 2 * h
  let index := (p - 1) / d
  let pad := powTwo ((d - 1).log2 + 1)
  decide (3119 < p) && certificateCheck p g d index L h pad qs

lemma checkPrime_sound (p g d : ℕ) (hp : p.Prime)
    (hc : checkPrime p g d (p - 1).primeFactorsList = true) :
    3 * (p : ℤ) < Arxiv.«2501.03234».S p := by
  unfold checkPrime at hc; dsimp only at hc
  rw [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hop : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  exact certificateCheck_sound p g d _ _ _ _ hp hop hc.2

def checkChunk : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | p, steps + 1, st =>
      if Nat.gcd p P313 != 1 then
        checkChunk (p + 2) steps st
      else
        let n := p - 1
        let qs := n.primeFactorsList
        let d := ord2 p n qs
        let idx := n / d
        if idx == 1 then
          checkPrime p ((p + 1) / 2) d qs && checkChunk (p + 2) steps st
        else if idx == 2 && p % 8 == 7 then
          let r := match runPow 18 p ((p + 1) / 2) ((p + 1) / 4) with | some v => v | none => 0
          let g := if runPow 18 p r (n / 2) == some 1 then p - r else r
          checkPrime p g d qs && checkChunk (p + 2) steps st
        else
          let h := p.log2 + 1
          let g := st &&& (powTwo h - 1)
          checkPrime p g d qs && checkChunk (p + 2) steps (st >>> h)

lemma checkChunk_sound : ∀ (steps p st : ℕ), 313 < p → p % 2 = 1 →
    checkChunk p steps st = true → GoodRange p (p + 2 * steps)
  | 0, p, _, _, _, _ => by intro q h1 h2; omega
  | steps + 1, p, st, hlo, hodd, hc => by
    unfold checkChunk at hc
    by_cases hg : (Nat.gcd p P313 != 1) = true
    · rw [if_pos hg] at hc
      have ih := checkChunk_sound steps (p + 2) st (by omega) (by omega) hc
      intro q hq1 hq2 hqp
      by_cases he : q = p
      · subst q
        exact (not_prime_of_gcd_P313 hlo (by simpa using hg) hqp).elim
      · have hqodd : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left (by omega)
        exact ih q (by omega) (by omega) hqp
    · rw [if_neg hg] at hc
      dsimp only at hc
      split_ifs at hc <;> (
        rw [Bool.and_eq_true] at hc
        intro q hq1 hq2 hqp
        by_cases he : q = p
        · subst q; exact checkPrime_sound _ _ _ hqp hc.1
        · have hqodd : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left (by omega)
          exact checkChunk_sound steps (p + 2) _ (by omega) (by omega) hc.2 q (by omega) (by omega) hqp)

end Packed
end ThetaLongHaul

/-! Exact finite certificates. Candidate data are untrusted; each interval
checks every integer, and each prime must pass the proved validator. The
certificates use PLift data definitions so their proofs are checked serially,
avoiding accumulation of asynchronous large-integer elaboration tasks. -/
namespace ThetaLongHaul.Packed

noncomputable section

private def K (lo s st : ℕ)
    (hc : (decide (313 < lo ∧ lo % 2 = 1) && checkChunk lo s st) = true := by decide +kernel) :
    PLift (GoodRange lo (lo + 2 * s)) :=
  let h := Bool.and_eq_true _ _ |>.mp hc
  let h12 := of_decide_eq_true h.1
  ⟨checkChunk_sound s lo st h12.1 h12.2 h.2⟩

private lemma j {a b c d : ℕ} (ha : GoodRange a b) (hb : GoodRange c d)
    (h : c ≤ b := by decide +kernel) :
    GoodRange a d := fun p h1 h2 hp =>
  if hm : p < b then ha p h1 hm hp else hb p (by omega) h2 hp

def q0 := K 3121 1143 0x40c408ce485e6635901532f24090f14e8e8e99290a3779dceb492760a244f67001e906911ca5b700f24c054cb5d2c7001d8d6368857bf8e1f0e372c60b31ab48d2438b998192a83400a99d8e111a2eb8aacf66bdc64cc175be4d561e4acd47f2fd184e3356046b367909950b68b72b34861982980714e4021f6fea87ee8b11a62b74c749957d76a202b483c9ab025d89aaaabce07c8237998628b183627070bf9ba1f97e33aa8f2c962f388d3b556c58d36245139b7b5a3844e33fc20
def q1 := K 5407 785 0x2732c05d573fb119bd39c03e6e130fe2e0dbad5ecf0a106436b1f7190e73c4d0bd747ca24e8bed0bd2467739403a36ef6d5ca8d1e5cc16a4b80d35f0932f74b3d26d2bef65e128287506e66b53005da0fe04f749b97181461c7262609bc4c7e7cca53c81936a26faaa45586d787521c8f64d2314fa4a4a3c0e34a411c4699306
def q2 := K 6977 676 0x15573ef0a323ee588676023a71ec003ead53ef3265730c289aa7768a8d72407f9eb4e720d01a98524cfe1cf7274c3aeadf81a808c6d9a88e2c2362d6fcb27e01ac188964d1e2ad1b1d1601eb030698402c8558ab185981cc964fd3648b51bb4906d32
def q3 := K 8329 569 0x6f5809b3de464f50895be85cc1143a48ac6373a37552fc4502e41c4442f9b6f63a417b2471e64556482a0e39de73ca05035708b4243bdd495d181652b7d25009320b173109030c111fc768885923e61627f80039298410d04880f4375cd9055e04af1ac0ec4
def q4 := K 9467 523 0x235b61915d85a596318ba8b35724cdad501c7c52599ff5283ddf61c9c2445130e1b6dc9ac80f1554698f215a40d9ba987fde26966179d520115e10f5331346cf5d53253181db02223bdc0c03b26369
def q5 := K 10513 503 0x5e7ce1179e1e7c4c050a142b12df1bb552d52a072683ae8d57adc3234f9ccc80bd5fe11264332251e45910957c09acd86828950143d212257f4e8ce9ed5f23475499d4b44ee073d8d925ac5ef59ae57df426a405
def q6 := K 11519 457 0x6518abb96d887a8f48c8c0bc29f3708957e74c9df9a898aa97b9d70f347e30b020e45754458709c39cbf8a3dfaf6b60a9d47e24ebaf047589e0a2b86271483b0ee4e14ded7c05319414
def q7 := K 12433 398 0x24a9f7178157d8b79481a2dd00ae1aee57824385bc835604a9ac6aca199105a556278e1aeab03148ee66924ef4b05f89cf64c606a64d43ab5e04b087399c4c53c053b5b6da7abef8dd5
def q8 := K 13229 402 0xc6edca6305f1a100502471fbe1eed4b5d5b5bc13dda651f5534fd9ad2e9803920c066b459504da18d31310baf6e9ab1dff7864bb69e96a8fba75c4a4fa9cc7976d4c57df4209
def q9 := K 14033 382 0xb346ee1ca1dd1826dce1584ae0859796a95dd532ae3ceaebcba0c2214a7ce555122fb818bae6d284e8d8aba610c7c8edbdb093762b9362d65cf0df00c61c48d88e83f32f5edd
def q10 := K 14797 348 0x3a703580de874f66a9ef971665da3c7d02edc43701b258ec6b69929e8bb7f02f19eb29c99596c7278cfdf33c58b8cb
def q11 := K 15493 347 0x41b354478636f5edb9c97dbe45ed77c3a91188533e7f8a5bfc5267de772a5241f66e58723f23371e1947cca1162c2c9dcc3f42ab1debcbd8d7cef14a698b60
def q12 := K 16187 358 0x3d030ea68548d3e910328b42489ce240bd0b9a6c98b7a988e5734edb1357a47e66a0729c814b95966b8c8575edd9c9a32b3eea3818d1e1d
def q13 := K 16903 303 0xdc5430fba0b4b6ef32067cade0027450fc4dc29c142c2d390b2a882c1f30b1c4b4585562a2cd4b43fc419a51904991204861f69f6c2ec1a9ab88
def q14 := K 17509 312 0x17951028cfe0f72a9e34ff6bf9800fa6be4d7605141a58a4116cce130580aa28825e4de82038ccb38ac8974cf70cf81cdea57d3623dc5
def q15 := K 18133 312 0x616c59ece778c307434128dedab79c608cec3130a3e1969e8c3043ef3525732c7f490c411d71c182dc5d8c05412d402a4928484d7852b0285b48072809b88839bd1a47508f224144bc2dcc
def q16 := K 18757 333 0x1c150b877c94ddda4073fb6126e13edc9e94895b16a1156f2ac3a205cb974a461ae610c4b33646e2419
def q17 := K 19423 275 0x1db952c93305adabfaf4398ac55ab1822a66ce4ad82e7b31742fefc7ce00c32c3db042d5065123292dd152cb4dbaf36522ea5cf4bb704
def q18 := K 19973 267 0x2dcd362c08a1dc3a6ac6a7b2eac1d53f064b86457903ccc0d66e23085ca09f3034b72dccc4515108a2cadc9b8c4cdc04425c25a4db507
def q19 := K 20507 276 0x1072107a3dc2ecd029fa67f29294455209c0bc73e049c8fd689be2023242dc46ca3f3cfc1e487ce3932
def q20 := K 21059 259 0x2ca44faa0ba1f211d630f76f9a102c4e02749c112d31f833e2a3903751c93a830916efa20470b22
def q21 := K 21577 248 0x23027f951a65bb214556339ba19bd2b7f82a8caa02f8493d6424d2a93114d080fe68027907eabed71604f3
def q22 := K 22073 270 0x9c786bbe11e1bdf8c0c4eddb0a47e26b4ec5a2aa549f66f66561e540120423c866698974605
def q23 := K 22613 222 0xa69148a86fc1c4e454a690c62553605f2a9e442e989277f602cc5df1a7713c92449ab56bad3
def q24 := K 23057 262 0x1b9b918ae61235e863173786d7942a386a3f6165110a89f263cc66ff0d15b7ac2d68b868ff1d2660539487cf05912a
def q25 := K 23581 219 0x3647395541bc4f3237926e71d21d32c03a5b42d3dd042120701e0f034f893760113342c4afac1bc0e78df9dfeb2b08
def q26 := K 24019 231 0x9f414f043054b89483aa78842b997a614454623b7bbc17bb66171e1451e3b38e98d0ff24507
def q27 := K 24481 266 0x15bac1237dc282b15cd1cbb8dac429ad5013726deb037e97b0268
def q28 := K 25013 225 0xf884ef0010b27433784292cc931cf0cebc3a446f70c5cb4adfaeb61a254f12e571fbdbe
def q29 := K 25463 234 0xc6330784feee16850da4441bf8444edcea84e688d5c9897c93c1896e605e6c3637f996e409da7ec400
def q30 := K 25931 213 0xc4d01d94dd815af1ce99f1c53b133cf728f8676f6ddca1a5490d854c959ed5212011be8db32dfc6270
def q31 := K 26357 210 0x36695b7ce08552fe689105f68a2db1bd7646acf1e4a48db788aeb9b79d0a96502894ff9dc92b78f
def q32 := K 26777 231 0x3997b8e3058e98830382160419d45544de47c703f40312e2d30c686acd6ac7ab
def q33 := K 27239 231 0x20f1a062b7f0ca8e962da6b81ec12729a011a3bfb4c6ec6720a018813553b1b0bb306934600719c49ea
def q34 := K 27701 190 0x62107ffc44b977ccd6a422cb541d372b50d7067e607122ca955f3a7095eaaf0e
def q35 := K 28081 228 0x8a30086e9a80ed111e243de4753e106cc512018ead6596b72f3659981a60
def q36 := K 28537 161 0x33cf1a1d3ba1bac01dd6366466271e3972b3f415b4e2fc5ea
def q37 := K 28859 205 0x385d80feed4c4c5b15f821c4fb8446ddaa8dc96dd654614ca2f9f1dc5f74d4b9
def q38 := K 29269 201 0x181837870bd3284c11d4963b996303e8445194aae510ca49627b2ec56a0b1533
def q39 := K 29671 224 0x7d073e69cf1c2f12a4634a4e86e81ea8eb9562f72cf4d307b06588851ad4
def q40 := K 30119 199 0x1df62cff1af9d73882064439aa27fe97ff898cee5791a814b439eb76
def q41 := K 30517 188 0x14cf87de03c97e200852405419f2edb3c14735e87b4d4d67a98e4aab9
def q42 := K 30893 180 0x3aef9557c38a711ab6e4338724a7dd630b68e8e677a05c99a06510b87a1542299023
def q43 := K 31253 202 0x1ca474ffd378d3f576afd82a4cf62edb5d0eb8d453bb1a4f2e24730e0
def q44 := K 31657 203 0x394790633d9651276a498b800de27a32c7a4077455949ed27e9f6592df3b
def q45 := K 32063 157 0x755d91e5d52de0a11de9a6bec115cd2aa4be237446de9
def q46 := K 32377 170 0xfd6dfd433c39c239b7ced6cd5b0264f1bd78ca8212bb72f681e9e1b7058e
def q47 := K 32717 177 0xd723d2a669e23165b015a6a5e4e3d190e7e6e9e0f4a3b31
def q48 := K 33071 171 0x11430da910e67a1f627330ec03410a78548f594538e935f80bdc69f059ca3ba96a762192
def q49 := K 33413 168 0xb0959233adb5a39456b60671e4a3443130430bf2fc3647c0ca0106d
def q50 := K 33749 189 0x657a5e6e5ddf16ae31a06cac11036158603f28622b93742a790c5f50
def q51 := K 34127 156 0x4b0969d724b751222a9d32e4144d23156189073b17be46864d43
def q52 := K 34439 159 0x166d0f5977dc4a2c248a643d5b842f9841ed4eeb14b928f26a53
def q53 := K 34757 180 0x2a541bba0d92132e4fda5ef73eff51305e480c1859907439
def q54 := K 35117 172 0x7c460ddb431d76dc08aa147c563c5fc70dbd842a3ea6858744f4216d5dca07e7
def q55 := K 35461 195 0x84226a212aa7526d499424780f2b2b67526177be6c7532ef682d0bf1
def q56 := K 35851 155 0x75931ccc342b1fdd61991ab22d6a77fc8817535e2b03
def q57 := K 36161 181 0x51c723ce44cb58be69f823fc851550f0758408a88bbf491114554ad0
def q58 := K 36523 134 0x72715d2227a3729971eb59ca58cd17ec3d2f0735
def q59 := K 36791 153 0x793f02ba8618585616f4727f2a8311a5433d4ac90b316a876c24
def q60 := K 37097 172 0x28e86aad60c280f155c453861827406141bc656d39907ed28dcc6ed78a5290818eef86758a09
def q61 := K 37441 138 0x42650b4605303a3e907f66f67f26609f0694089a30b010ca1ef2228f90e5
def q62 := K 37717 198 0x68c279821dfb581d214889ff111e4b0228bf54de3fc4200d258f
def q63 := K 38113 159 0x2071304c7be04d9c02dc088c3f6f21e230ea6ed56e02866b8ff242c85cdb6a3b
def q64 := K 38431 153 0x15f66289361889d434056f0f34d35639780210cc5bf815e33cc5
def q65 := K 38737 155 0x83cd31387ac104ae678070904c4d694165622d9d2890241d3fbd
def q66 := K 39047 147 0x6ccf8b1f058704b27aa231427bf831b00f8d4a6f031695450e2b914d6db976a3
def q67 := K 39341 159 0x93fd87262e7d907e72f754ba443256349321
def q68 := K 39659 139 0x1e13843f65e01e045b4e6ea137df940e946f5def5698
def q69 := K 39937 150 0x4ef64a3b37a1732260bb8d3869af4b742b061bb422d81175
def q70 := K 40237 173 0x2fa0950f7ce658697eea3e8f66e910969b554c870e64
def q71 := K 40583 150 0x88b18a031618750856ed8523388b38050ed7
def q72 := K 40883 150 0x689228e240a5a1e89bd1858956d40e32335991f404b6c55676c008f
def q73 := K 41183 142 0x8d2b6e0161615f0a5a488eb93e857f1a05a2
def q74 := K 41467 135 0x6f6069dc784e7a9a48801a9b26ac18898753175d58801950738304da11c6
def q75 := K 41737 131 0x9d83964a1ddc517f709104e16d6d8eab6e446677745e84755847
def q76 := K 41999 141 0x9a663f2786dba195142136819e897c305ebc66208c217b4c8b84
def q77 := K 42281 103 0x802a1d28155b4e371a3e5add2de6663357e215f6a36b0768
def q78 := K 42487 140 0x44dd0aae63018a7229af6587541918f36befa04286bf
def q79 := K 42767 135 0x1d74a28f59483bfe85ac62ad5831693c988f266c95303316
def q80 := K 43037 181 0x8261141e1b639d16099f8b6a339a
def q81 := K 43399 135 0x9e6002612e2489c105d680aa01861b685e5f87ca
def q82 := K 43669 159 0x724d559e82cf5506614a27e310dd0f4338ba781e22b217908e7a4a9056df766f65cc
def q83 := K 43987 110 0x653da9f2a06b829f15d9091aa2523b863cf9
def q84 := K 44207 162 0x7c9d8e1f956e70cd0fac3c9b811f19aa
def q85 := K 44531 121 0x39ed9c7f16b9608d6b6c97dc18d6a05d6aa11b542a08326b
def q86 := K 44773 144 0x9fb200eb5f6449e701178ff63a929b7c54b3
def q87 := K 45061 138 0x45e56fd634f0ae9a52bf5b568ecc89929f51551f38e8
def q88 := K 45337 147 0xa9d0a6909c6d4bbf71f7a02a7d9716ee9e5156d952c2851a0d38
def q89 := K 45631 128 0x1b11310132749f632f00e3c369f75b34289836a495f1ccb
def q90 := K 45887 148 0x2222a5316a462cf33be7a24919fe
def q91 := K 46183 144 0x5f7b915f7b2590ada0c16dd9b2a3670621f2502d
def q92 := K 46471 116 0x482f225a019451fd265069bb4e3a2c88881a
def q93 := K 46703 147 0x8a4c1d5e303e03693e68634d888622468b82
def q94 := K 46997 145 0x1b8382ee1b2c89614f445a397f1077697d8d2142
def q95 := K 47287 117 0x3cee9361a0cc7fdc441c932f6361b0d970ed156c
def q96 := K 47521 111 0xb7006aec1e94600da06d41312589494db4ed8dec
def q97 := K 47743 137 0x93df29b57d4b84faaf2f086526625f734842093506d1
def q98 := K 48017 141 0x93a51ab224a160a569bf7bbc498b5be100391356b66720c63f04
def q99 := K 48299 120 0x9899a82f50cb69e14a4d8074165ca639444e2a2225163a5e
def q100 := K 48539 124 0xa7c07d8f2193a5012bd827e54286bdb5397f
def q101 := K 48787 123 0x3d1dbe577fd5671a88c116194af6b5bbb91f4b0e479b
def q102 := K 49033 114 0xb5e771269d3a68cb57b3a51240aa2efe
def q103 := K 49261 119 0xaeb47f2eb8fd54096b7539cb611c5cff0725a1f6a67a
def q104 := K 49499 124 0x23a8a9c1bc3b6a0319b76e2f61912bffaea735e1b55343ac
def q105 := K 49747 123 0x33905ba5369840507676a1465ab4b24ba77e
def q106 := K 49993 114 0x6a4e5a23650936ba5e62906e979748b1ba30
def q107 := K 50221 119 0xaf26ad821b7aa383861e28c801d5830850e65fc79ee04c2c
def q108 := K 50459 147 0xbb5e6ef46775557630db129a387793ed6720
def q109 := K 50753 120 0x5b1a8334270d71e8976fc04b0749935079e9
def q110 := K 50993 124 0x621200c7993c35fa49212a525a5098b05ddf45880a1b58db7516
def q111 := K 51241 110 0x2452a1f3800872cea097753d1edd
def q112 := K 51461 106 0xb1d65ca9023259bb7e72be6979f3c0a1c78516d4
def q113 := K 51673 113 0x29524af00e325117c85730032b6b49696eb9748e2d22
def q114 := K 51899 127 0x537c849c9e8132fa1eba70f5964978789cc24816
def q115 := K 52153 117 0x10f977b2aee20230265f9bff7a4775f494a06ce16b3674556f860d21b5ca
def q116 := K 52387 126 0x3ec56881a9bf08c9995419303febc9d8c8dc99d6
def q117 := K 52639 125 0x7e7535d05be285716ca433c7a9ce863bb8123cc27439
def q118 := K 52889 106 0x9438298933f9a58b5a9b777d0e88c35c
def q119 := K 53101 111 0xa196cf31cb3c87e66782115a5d7e1494c3b51b17
def q120 := K 53323 137 0x20698e2986f8205a5cd0a1af3454
def q121 := K 53597 108 0x207d27b413c9b5c1615570e0c2491892ac3e97aa
def q122 := K 53813 100 0xb79ebe5a9cf37a2a203f6615489453a5
def q123 := K 54013 149 0x87726d4d505b2f664fb194bacbc964bb975d7de9
def q124 := K 54311 94 0xaff5954e38e5292c150068933f23c9d6c507
def q125 := K 54499 90 0x489ad4d790ba3cac4b7329133ff703bb39414df076a
def q126 := K 54679 135 0x4b24491b55e8049785cc6b3927a3
def q127 := K 54949 126 0x72c89f9d0122a4b91d706b5a27ecc3d90e947fa4cd43
def q128 := K 55201 105 0x6e49a4a7619f49a1240864a36d1e38d41d7b12bd99ab06fb
def q129 := K 55411 126 0x28b4addb2fff28904ae55a94631c
def q130 := K 55663 87 0x4941071e4659181a7f342a5f
def q131 := K 55837 108 0x445ab595a99f167712bc25bac656b7dbae6e
def q132 := K 56053 107 0xcac1d2cab9bda745c35731b011abcaecd695
def q133 := K 56267 117 0xab6e43611e4587295453100e104b521b6478d7ef
def q134 := K 56501 100 0x8def783480528e038feeb93fc323
def q135 := K 56701 98 0x9b44b46021f4b8a1446a5d695f73
def q136 := K 56897 96 0x7ce34a4a5f20d0a8c4af45fe9364d32fa7a0
def q137 := K 57089 90 0x710979bd5915c303
def q138 := K 57269 117 0x74f8498a63ee13bf17bccd90
def q139 := K 57503 112 0x10906a2dc61d8f13ca102c6685ba6d65c5c0940872a59186
def q140 := K 57727 95 0x90d49dc8af4c40e9b5f51ca3ac523661
def q141 := K 57917 115 0xff2820ec0efcbd8ceb83f4a3ad4669b100a5954
def q142 := K 58147 95 0x6004449f1dc98e0b0dd6784e4909cb79d87b94b8
def q143 := K 58337 106 0x521a00ab93d812ad12491b695cc4276e1df9
def q144 := K 58549 107 0xc305db1a937b
def q145 := K 58763 123 0x7accdc3d35d04ee4ddcc844c8218e010ffd
def q146 := K 59009 87 0x92d3f02a668abcf30bacf7c6e97bf54
def q147 := K 59183 102 0x203036acb28ee0b1907bd85a6b44418c
def q148 := K 59387 90 0xba6a15d3544b44cfe446a1b0d1f6648b
def q149 := K 59567 93 0x260e351cadb84f1e50d4568db29
def q150 := K 59753 138 0xb01298b4893d8cd15bac62a7bb1dde6c49327b3c
def q151 := K 60029 97 0x99863fb26c0c76b0f8d94703ce674481c8136ad
def q152 := K 60223 117 0xdca768c3e9412d1ecf7834c42e09b659544a29f08787a0ab
def q153 := K 60457 102 0xe8e5d0108fccaae6878fcb4833aacb34
def q154 := K 60661 114 0xbbad5a5538240dc59326c343ae36176e
def q155 := K 60889 105 0x8a95cab1e06a80d2386d5726343d8005a251792
def q156 := K 61099 122 0x74efc20c7cc99d6ed45169db1d74ccf01323
def q157 := K 61343 102 0x55977b4611d682ab05fdb186
def q158 := K 61547 78 0x67689acab7327b00652b107b3b6d
def q159 := K 61703 129 0xc6fae46ad957f1037d8d98171a71
def q160 := K 61961 88 0x35a2a32117bfec61154f0d670d9a9bffb7fea2a2
def q161 := K 62137 105 0x8cec910c710e24307df98d1de5a8
def q162 := K 62347 117 0x4c17a34c4de79b1096b793df9a8f7ff1afee
def q163 := K 62581 96 0xc1d747aa16ded8121264aa36311275c0
def q164 := K 62773 105 0xc4770bf6f12aaf97327285cc182ba7ff4e9c2615ef30
def q165 := K 62983 114 0x1897a4f83c71d94979b0
def q166 := K 63211 93 0x8fa4b3773752c2bb1598baad551a8bf6
def q167 := K 63397 95 0x415312cca87051cf0228a35a75f2
def q168 := K 63587 66 0xc3c12f3c5398c00425c16b6908d70e95
def q169 := K 63719 94 0x3110745cc4df815a25700e9e28b93c7b
def q170 := K 63907 122 0xb373512c525dd79125606b
def q171 := K 64151 111 0xd3f08ab2c9638bd6
def q172 := K 64373 114 0x5788e0cf07e8d43537d1370c545faa6d
def q173 := K 64601 105 0x2ed87256b26f0364ab49121ec7c05e6640bf
def q174 := K 64811 108 0x7d47ce75ea5f3eb6dc4a64190b429291fbfc
def q175 := K 65027 73 0x4a98817b3185cc876eb9
def q176 := K 65173 104 0x89845814
def q177 := K 65381 91 0x19a29312a00f3716f6b844894586c8cd8d8c8cbb766aabbe7a5a5
def q178 := K 65563 75 0x20df8ddd2e83b4c3f231299e22aab2
def q179 := K 65713 93 0xbd6683026c1cea6a43b72c708d3ed1eaef0e8
def q180 := K 65899 95 0x3f338fd2c25de739b93de9f2d87f1b
def q181 := K 66089 129 0x28951dda60481a9191121bc2e0b84
def q182 := K 66347 93 0xecfedba643ba91554e3ea1765
def q183 := K 66533 100 0x786c01aec0998601129f019d1dcbda36087e88002e01be4d519
def q184 := K 66733 95 0x1eb15c6d6c1c90d8f8e0b89a8645bc
def q185 := K 66923 90 0xc31d07f913d51038060fe005bac030c264af6f
def q186 := K 67103 72 0x78172983dd992bdc4566f386c049c6eff8
def q187 := K 67247 93 0xef481c84ab6947e9c4a35
def q188 := K 67433 78 0x100d81265b34251dd5d0fbed34cd0e20bf
def q189 := K 67589 97 0x154e913a88a92fc654ca79d3f968c203a0
def q190 := K 67783 87 0x5ae93687a60c2122e5c7876e4ade08ba70e7ea
def q191 := K 67957 95 0x9ce842430ca2807a1bd80a96b
def q192 := K 68147 126 0x2b610e8b048dc18671998d23f83d48
def q193 := K 68399 84 0x1a0c2abe813846c73132a9d750a70cf8ec
def q194 := K 68567 100 0x4092eb780175ac44d806aeed9
def q195 := K 68767 80 0x10d5ef2450f5d303f9b94cfe4f
def q196 := K 68927 112 0x73d9aa4bd9652cbf4
def q197 := K 69151 95 0x417a5138a0adc28ddb6988b3c4d9eb
def q198 := K 69341 78 0x3ed405cd0e14f63771829049a6111c
def q199 := K 69497 135 0x76aaa48591f4e2a0407c2a5efd36149527
def q200 := K 69767 96 0x2ff237e453096d45258b2830810f1c373d
def q201 := K 69959 82 0xb52ac06864c238798cc5a9df2
def q202 := K 70123 74 0x1737d502441f47322a1a04d584e323
def q203 := K 70271 94 0x1c90c223558e1bb3a84731094f07240b3321cca5e940ab88c40c9a8e78af
def q204 := K 70459 84 0x171184515360ca87ecef010547
def q205 := K 70627 111 0x2653bef744dd44d811783c1bda016e1b4f
def q206 := K 70849 66 0x5c629ef8876840a1a232e3b36e0066415c
def q207 := K 70981 90 0x2012f11bf534c0002d06f8a5fd18e3c4cae05ac4eb2
def q208 := K 71161 86 0x8c2e39c300a94c8ba472784033e4d43bbe9805
def q209 := K 71333 55 0x1ea413252dad5
def q210 := K 71443 102 0x4054aed818c8ea9b1535c35854ba048399
def q211 := K 71647 95 0x17f46712e278aa63f127c0b8c0
def q212 := K 71837 73 0x19014f9c6ecd7
def q213 := K 71983 78 0x595d37bb4f9de0efd
def q214 := K 72139 74 0x9a348bfe9190857b044e0a0467ecb
def q215 := K 72287 105 0x463dc7516b2cd233293c98d6dc5fee
def q216 := K 72497 91 0x1c67478f7034f42a808ede23a3
def q217 := K 72679 96 0x460f09112210b
def q218 := K 72871 69 0x686e423050b9e13127c68b1791a6d51a79
def q219 := K 73009 90 0x2d77c2ae024045ab3
def q220 := K 73189 114 0x20e7124e2b0964d91b3af4355872ed
def q221 := K 73417 83 0x6ff46a8ee68a56b21d4088ff51202
def q222 := K 73583 72 0xc0d92e8c226c44ff
def q223 := K 73727 106 0x38c78bc8496103d96
def q224 := K 73939 81 0xfff407d6070a08fea77f8
def q225 := K 74101 89 0x3c270c396d23b230e44dd1ae169b09
def q226 := K 74279 70 0x3232d538c6fcc765720ef53032e942
def q227 := K 74419 84 0x1335ac4763a00984f9319a6594
def q228 := K 74587 86 0x49163407816a10910
def q229 := K 74759 69 0xeaee048e2e246c810e24037a4bae6
def q230 := K 74897 118 0x1b0487e700d65912f3952cfa4ac3b6
def q231 := K 75133 72 0xaef5205b7be7901049b4463a2
def q232 := K 75277 77 0xd06530db916bc2204ca9e2f4e2e4054b807f97
def q233 := K 75431 90 0x9180203a1f5a85ac3
def q234 := K 75611 66 0x12783783c437060c64836
def q235 := K 75743 99 0x1cc6c4d7cb15a6ab91439ad199d1e517c7
def q236 := K 75941 81 0x19f720ab33c79aca5161745427
def q237 := K 76103 90 0xdfaa4d46204e11a350481
def q238 := K 76283 94 0x286c9cd3ce2846caa1591a3f3c7df8
def q239 := K 76471 80 0x32628f1a0f261647018384a5ca761a
def q240 := K 76631 94 0xc3fcf827014a5d8e8b0847998aeee
def q241 := K 76819 86 0x4446c908ed63c0a399ee1524c4810e
def q242 := K 76991 88 0x4e19424bc93ef176b603f49591dd39162e
def q243 := K 77167 75 0x1084b06b8a25ee46fa895e
def q244 := K 77317 81 0x18a2cb7e93a513a2e610900d30
def q245 := K 77479 54 0x7b8e057e228787d8a39ed80c69e744ba11
def q246 := K 77587 68 0x84be5122c223c1e708267
def q247 := K 77723 88 0x6d562482b8ffa59287192
def q248 := K 77899 90 0x162043f4499d28723c3ba4c070814b
def q249 := K 78079 81 0x268ba3af6ab9054f936975bc8a49b7
def q250 := K 78241 99 0x13f0ad8ad691e1988e421af680
def q251 := K 78439 77 0x13f486e5665239102c0b88e280
def q252 := K 78593 97 0x2ce58fb7271d6966d349e2125ca62d62904667627341a7b
def q253 := K 78787 66 0x5ce208f10f8c4720640322a03
def q254 := K 78919 114 0x94599b3c0522a639a
def q255 := K 79147 68 0x26914fb6736421515c2abd08e9
def q256 := K 79283 70 0x86707b7c13ef090fb1d16
def q257 := K 79423 95 0x567aca26051718b2581e4b9091264405f4fba059c5
def q258 := K 79613 82 0x9e352ad2253f5e88f217018530f49080423aef
def q259 := K 79777 62 0x1736c95fb016db69a047ea0458
def q260 := K 79901 85 0x17a9905eb
def q261 := K 80071 75 0x125422bb260b30548802fca9441a82
def q262 := K 80221 74 0x2e4d970cc5c94f71c
def q263 := K 80369 99 0x3cbdc9cc6e7193504bcbba6b020ce4
def q264 := K 80567 60 0x43290e4ee40dcbae1
def q265 := K 80687 72 0x13b5d3f2fbbb81dcf46c6a
def q266 := K 80831 85 0x23a88aa8115f2286f227116802a23a
def q267 := K 81001 50 0x367718e220e341e80a913529344132
def q268 := K 81101 91 0x5d262e6c803104b35
def q269 := K 81283 78 0x8d486d79a98c11d0e693e
def q270 := K 81439 90 0x10ee448274f3c9fae9b12e66ab
def q271 := K 81619 65 0x485fe50871cc879a332bf959ca5c59
def q272 := K 81749 85 0x108213627844eb5df873a2c13b
def q273 := K 81919 56 0x5dee0caa0fa5809c77b05881ee1cc46f2a
def q274 := K 82031 81 0x6df945f807b1aea4e89030d4d863f0deba
def q275 := K 82193 78 0x110c0a46b232bbe3254abd2bb7
def q276 := K 82349 75 0x2abe4de14c2d3c40e01d716b0
def q277 := K 82499 60 0x5a4530352dc5dba12d8bb4396cbcdd6f730efb
def q278 := K 82619 87 0xcccb0cce424e9b71e2f2414a1
def q279 := K 82793 102 0x6f20492df42cdd74
def q280 := K 82997 70 0x12ed304b51b35cbece3c9eeb3e
def q281 := K 83137 81 0x42f09847e62ef6640a6c2c196d2918
def q282 := K 83299 72 0x193fa5e70f038
def q283 := K 83443 83 0x3f7ca43fd4de65672
def q284 := K 83609 84 0xbdc642b026bb9e44cce8310dc213b4c3712788
def q285 := K 83777 81 0x2d96dbe461ad29f123d4501fd33bbb
def q286 := K 83939 96 0x751fcc2f473544c957c103c065bcb32ba2
def q287 := K 84131 58 0x8f51106549d50ff21
def q288 := K 84247 87 0x1341f4ad04793d3ace87e6
def q289 := K 84421 51 0x86deaf1663b3e6972
def q290 := K 84523 95 0x73359fef5d5e86b50
def q291 := K 84713 78 0x4524d08a6408c7652caa7d6afd3c54
def q292 := K 84869 84 0x4f3f5ed96a46b6a55c847c19a13d13
def q293 := K 85037 81 0x799e9d9a339c4fc5518cd3347
def q294 := K 85199 67 0x19deaf525a889660cd90aa1c4
def q295 := K 85333 77 0x514aab6d1c4793a7265f8b15d44c220c80
def q296 := K 85487 76 0x1662d1700a58644a8cee2442aa
def q297 := K 85639 89 0x4c6fe61a24ef7
def q298 := K 85817 87 0x8fe70d75a0928d15f
def q299 := K 85991 73 0x2331316e4a51d8494177753d78
def q300 := K 86137 63 0x404bc2a184cc0ef560003af78491bead11
def q301 := K 86263 54 0x50b5437b934386ee595428f2f
def q302 := K 86371 80 0x888225f890aed099f
def q303 := K 86531 90 0x8cd7a23766770ca77
def q304 := K 86711 75 0x6eb89e9a90ae84929
def q305 := K 86861 88 0x152212932365012d98d5ea70a8
def q306 := K 87037 72 0x73f902f7be9a8c7c21f1b
def q307 := K 87181 68 0x108d312f5a38d20d742a7ace099d2215ba
def q308 := K 87317 87 0x12fba1aafafde89092ccdc
def q309 := K 87491 49 0x8bad8968034d29154
def q310 := K 87589 56 0x1d06c700e8e1615e050ed32b26
def q311 := K 87701 84 0x21cd1f372b8fd518caee2
def q312 := K 87869 66 0xea78864a0ce3cbeb033886115
def q313 := K 88001 105 0x11c89148fc476c1cae92c3
def q314 := K 88211 93 0xfa5ee4a51b84112466ab84a5b
def q315 := K 88397 97 0x2d10
def q316 := K 88591 78 0x79a74e16cb4d1561373d74dde596ad4cbc
def q317 := K 88747 57 0x287da6cf1551e57b23185dd266e501
def q318 := K 88861 71 0xfd3236c214004e53b5ab4
def q319 := K 89003 55 0xdc74d6156bfa3a4b339c
def q320 := K 89113 78 0xf00d0241548fce5fe039c9ae6
def q321 := K 89269 74 0xbaca87978e2b545568319
def q322 := K 89417 58 0x3b31c86fa1aa09cf0
def q323 := K 89533 63 0x3e27f0825ce270f862bb
def q324 := K 89659 81 0xa05c56a164312d8a33c245106c5bdc0434
def q325 := K 89821 69 0x1e8d89d723a0f8d925b0744378
def q326 := K 89959 50 0x541bc90c4caf8bbf9
def q327 := K 90059 66 0x1646061bca3d9d2db4c95
def q328 := K 90191 81 0x5f85c4860089c8104
def q329 := K 90353 64 0x1e616b10f705384664a48d59bd
def q330 := K 90481 75 0x96cd70970757d587283bd
def q331 := K 90631 86 0xb7c03c758eae40898a990
def q332 := K 90803 64 0xae59c68f529a2b8c8
def q333 := K 90931 95 0x20876588ca8fb1f17cb0aa4ddc6048
def q334 := K 91121 54 0x1f3568d81002101ee4fafab904
def q335 := K 91229 70 0x14ef72ebb5ebfa5c75082cfded
def q336 := K 91369 62 0x1026c111085c72e28c026dc204f92e
def q337 := K 91493 73 0xabdb42ec8f492e3af
def q338 := K 91639 87 0x9928ba2e5c9beff16
def q339 := K 91813 74 0x1a0e8c9bc0d907d569681
def q340 := K 91961 75 0xc30c35513a338d80ca6ac7179
def q341 := K 92111 63 0x3329152c82fd22dc83bd38dff2dbce
def q342 := K 92237 66 0x2d61fc958891c6f3aa8076495b07
def q343 := K 92369 49 0x133de339fc077c78c8c88c
def q344 := K 92467 80 0x105a3735b44476030a6ca1
def q345 := K 92627 48 0x1097b96c9ce92958e2ce27
def q346 := K 92723 63 0x2189af08349a4e2469c1885808a254021
def q347 := K 92849 55 0xc2a05f5d8e009c5da3dcf
def q348 := K 92959 77 0x618faccfc2150f922
def q349 := K 93113 69 0x571c2a86a3ff766130eec32a1dc566aca3
def q350 := K 93251 63 0xafff96d1a42cb4582
def q351 := K 93377 63 0x88d08963100b4d822
def q352 := K 93503 90 0xef3586790c023397a0871710ed9ed
def q353 := K 93683 94 0x146ae23ec8bd7d7cde2a94
def q354 := K 93871 50 0x1bf434eed5872abb2110689f6c
def q355 := K 93971 69 0x10b84ed67371f46a711d418abcc9fb
def q356 := K 94109 76 0x2456018faf4f39307b92a53ce0bc0f
def q357 := K 94261 68 0x6fd1af5844f531728
def q358 := K 94397 66 0xafbb2d3699fcc599e
def q359 := K 94529 46 0x1bfe593d763733f1bab18e30a08f6d
def q360 := K 94621 84 0x2bf181a58c90f054d
def q361 := K 94789 59 0xb7bdb92fb2ca0f73e6397
def q362 := K 94907 82 0x240720415133e
def q363 := K 95071 59 0x2705a6fde2baa4c2a9a694046c0d39
def q364 := K 95189 45 0x296c519a652fe5052cbc4a038a
def q365 := K 95279 75 0x2e2564e56081530d200e6143ba
def q366 := K 95429 60 0x20bfd02269817d85584ec41544
def q367 := K 95549 79 0xafb30935a42049edd84ec14dd
def q368 := K 95707 47 0xb35886a3cd2b73d5b
def q369 := K 95801 64 0x263b14f8d0ba0a9a4189f657988ca2
def q370 := K 95929 65 0x66ca25b7bd5722306952f
def q371 := K 96059 82 0x88733c78abec4cd2abcbd
def q372 := K 96223 65 0xcd96e68b3c7f56608e568d638
def q373 := K 96353 67 0x280c856190ef3a702ca4503646
def q374 := K 96487 87 0x1e9be2cbf5f0cb2061bc921896
def q375 := K 96661 59 0x23deeb7a25d6e2146d279dde3d6e5a
def q376 := K 96779 66 0x10d2e
def q377 := K 96911 55 0x2099284510f66703f
def q378 := K 97021 78 0x141927ebe1fc119cccedf8
def q379 := K 97177 98 0x25afd723b0f7904831b3bb55c1
def q380 := K 97373 63 0x5a7cc37734d52
def q381 := K 97499 54 0x706d0edb8241a4a27
def q382 := K 97607 91 0x2540af7b9d7bf4c3d83883fa96e0327293
def q383 := K 97789 47 0x1f1ad0894
def q384 := K 97883 79 0x6677b3a822ef36941
def q385 := K 98041 90 0xdd056158518829e48079e
def q386 := K 98221 74 0x281b3071b8641519ed0bd8eddb
def q387 := K 98369 49 0x4916db1c568fe
def q388 := K 98467 77 0xa5de2097ed308054d
def q389 := K 98621 55 0xa8ae95a7bbe62ca84e7b4
def q390 := K 98731 78 0x196d52bf4f414b61d6690
def q391 := K 98887 38 0x5f5e7bae3e97ae35b257b
def q392 := K 98963 70 0x2c8c2d2ba30d1283ec99d4761e6751
def q393 := K 99103 60 0xa90cb9b8ec2193b53
def q394 := K 99223 74 0x43e5af04e66044861d3bb2c2912e0c
def q395 := K 99371 76 0x5cb2410e50ef12e06
def q396 := K 99523 50 0x125d806fb1dcdd3e6e9966
def q397 := K 99623 69 0xaf3a030da1d54fd0f47dc
def q398 := K 99761 55 0x1fd6f4522405fb198007321e78
def q399 := K 99871 65 0x4338c2b6304523f4b

theorem finite_range : GoodRange 3120 100000 := by
  have h : GoodRange 3121 100001 := j (j (j (j (j (j (j (j (q0.1) (j (q1.1) (q2.1))) (j (q3.1) (j (q4.1) (q5.1)))) (j (j (q6.1) (j (q7.1) (q8.1))) (j (q9.1) (j (q10.1) (q11.1))))) (j (j (j (q12.1) (j (q13.1) (q14.1))) (j (q15.1) (j (q16.1) (q17.1)))) (j (j (q18.1) (j (q19.1) (q20.1))) (j (j (q21.1) (q22.1)) (j (q23.1) (q24.1)))))) (j (j (j (j (q25.1) (j (q26.1) (q27.1))) (j (q28.1) (j (q29.1) (q30.1)))) (j (j (q31.1) (j (q32.1) (q33.1))) (j (q34.1) (j (q35.1) (q36.1))))) (j (j (j (q37.1) (j (q38.1) (q39.1))) (j (q40.1) (j (q41.1) (q42.1)))) (j (j (q43.1) (j (q44.1) (q45.1))) (j (j (q46.1) (q47.1)) (j (q48.1) (q49.1))))))) (j (j (j (j (j (q50.1) (j (q51.1) (q52.1))) (j (q53.1) (j (q54.1) (q55.1)))) (j (j (q56.1) (j (q57.1) (q58.1))) (j (q59.1) (j (q60.1) (q61.1))))) (j (j (j (q62.1) (j (q63.1) (q64.1))) (j (q65.1) (j (q66.1) (q67.1)))) (j (j (q68.1) (j (q69.1) (q70.1))) (j (j (q71.1) (q72.1)) (j (q73.1) (q74.1)))))) (j (j (j (j (q75.1) (j (q76.1) (q77.1))) (j (q78.1) (j (q79.1) (q80.1)))) (j (j (q81.1) (j (q82.1) (q83.1))) (j (q84.1) (j (q85.1) (q86.1))))) (j (j (j (q87.1) (j (q88.1) (q89.1))) (j (q90.1) (j (q91.1) (q92.1)))) (j (j (q93.1) (j (q94.1) (q95.1))) (j (j (q96.1) (q97.1)) (j (q98.1) (q99.1)))))))) (j (j (j (j (j (j (q100.1) (j (q101.1) (q102.1))) (j (q103.1) (j (q104.1) (q105.1)))) (j (j (q106.1) (j (q107.1) (q108.1))) (j (q109.1) (j (q110.1) (q111.1))))) (j (j (j (q112.1) (j (q113.1) (q114.1))) (j (q115.1) (j (q116.1) (q117.1)))) (j (j (q118.1) (j (q119.1) (q120.1))) (j (j (q121.1) (q122.1)) (j (q123.1) (q124.1)))))) (j (j (j (j (q125.1) (j (q126.1) (q127.1))) (j (q128.1) (j (q129.1) (q130.1)))) (j (j (q131.1) (j (q132.1) (q133.1))) (j (q134.1) (j (q135.1) (q136.1))))) (j (j (j (q137.1) (j (q138.1) (q139.1))) (j (q140.1) (j (q141.1) (q142.1)))) (j (j (q143.1) (j (q144.1) (q145.1))) (j (j (q146.1) (q147.1)) (j (q148.1) (q149.1))))))) (j (j (j (j (j (q150.1) (j (q151.1) (q152.1))) (j (q153.1) (j (q154.1) (q155.1)))) (j (j (q156.1) (j (q157.1) (q158.1))) (j (q159.1) (j (q160.1) (q161.1))))) (j (j (j (q162.1) (j (q163.1) (q164.1))) (j (q165.1) (j (q166.1) (q167.1)))) (j (j (q168.1) (j (q169.1) (q170.1))) (j (j (q171.1) (q172.1)) (j (q173.1) (q174.1)))))) (j (j (j (j (q175.1) (j (q176.1) (q177.1))) (j (q178.1) (j (q179.1) (q180.1)))) (j (j (q181.1) (j (q182.1) (q183.1))) (j (q184.1) (j (q185.1) (q186.1))))) (j (j (j (q187.1) (j (q188.1) (q189.1))) (j (q190.1) (j (q191.1) (q192.1)))) (j (j (q193.1) (j (q194.1) (q195.1))) (j (j (q196.1) (q197.1)) (j (q198.1) (q199.1))))))))) (j (j (j (j (j (j (j (q200.1) (j (q201.1) (q202.1))) (j (q203.1) (j (q204.1) (q205.1)))) (j (j (q206.1) (j (q207.1) (q208.1))) (j (q209.1) (j (q210.1) (q211.1))))) (j (j (j (q212.1) (j (q213.1) (q214.1))) (j (q215.1) (j (q216.1) (q217.1)))) (j (j (q218.1) (j (q219.1) (q220.1))) (j (j (q221.1) (q222.1)) (j (q223.1) (q224.1)))))) (j (j (j (j (q225.1) (j (q226.1) (q227.1))) (j (q228.1) (j (q229.1) (q230.1)))) (j (j (q231.1) (j (q232.1) (q233.1))) (j (q234.1) (j (q235.1) (q236.1))))) (j (j (j (q237.1) (j (q238.1) (q239.1))) (j (q240.1) (j (q241.1) (q242.1)))) (j (j (q243.1) (j (q244.1) (q245.1))) (j (j (q246.1) (q247.1)) (j (q248.1) (q249.1))))))) (j (j (j (j (j (q250.1) (j (q251.1) (q252.1))) (j (q253.1) (j (q254.1) (q255.1)))) (j (j (q256.1) (j (q257.1) (q258.1))) (j (q259.1) (j (q260.1) (q261.1))))) (j (j (j (q262.1) (j (q263.1) (q264.1))) (j (q265.1) (j (q266.1) (q267.1)))) (j (j (q268.1) (j (q269.1) (q270.1))) (j (j (q271.1) (q272.1)) (j (q273.1) (q274.1)))))) (j (j (j (j (q275.1) (j (q276.1) (q277.1))) (j (q278.1) (j (q279.1) (q280.1)))) (j (j (q281.1) (j (q282.1) (q283.1))) (j (q284.1) (j (q285.1) (q286.1))))) (j (j (j (q287.1) (j (q288.1) (q289.1))) (j (q290.1) (j (q291.1) (q292.1)))) (j (j (q293.1) (j (q294.1) (q295.1))) (j (j (q296.1) (q297.1)) (j (q298.1) (q299.1)))))))) (j (j (j (j (j (j (q300.1) (j (q301.1) (q302.1))) (j (q303.1) (j (q304.1) (q305.1)))) (j (j (q306.1) (j (q307.1) (q308.1))) (j (q309.1) (j (q310.1) (q311.1))))) (j (j (j (q312.1) (j (q313.1) (q314.1))) (j (q315.1) (j (q316.1) (q317.1)))) (j (j (q318.1) (j (q319.1) (q320.1))) (j (j (q321.1) (q322.1)) (j (q323.1) (q324.1)))))) (j (j (j (j (q325.1) (j (q326.1) (q327.1))) (j (q328.1) (j (q329.1) (q330.1)))) (j (j (q331.1) (j (q332.1) (q333.1))) (j (q334.1) (j (q335.1) (q336.1))))) (j (j (j (q337.1) (j (q338.1) (q339.1))) (j (q340.1) (j (q341.1) (q342.1)))) (j (j (q343.1) (j (q344.1) (q345.1))) (j (j (q346.1) (q347.1)) (j (q348.1) (q349.1))))))) (j (j (j (j (j (q350.1) (j (q351.1) (q352.1))) (j (q353.1) (j (q354.1) (q355.1)))) (j (j (q356.1) (j (q357.1) (q358.1))) (j (q359.1) (j (q360.1) (q361.1))))) (j (j (j (q362.1) (j (q363.1) (q364.1))) (j (q365.1) (j (q366.1) (q367.1)))) (j (j (q368.1) (j (q369.1) (q370.1))) (j (j (q371.1) (q372.1)) (j (q373.1) (q374.1)))))) (j (j (j (j (q375.1) (j (q376.1) (q377.1))) (j (q378.1) (j (q379.1) (q380.1)))) (j (j (q381.1) (j (q382.1) (q383.1))) (j (q384.1) (j (q385.1) (q386.1))))) (j (j (j (q387.1) (j (q388.1) (q389.1))) (j (q390.1) (j (q391.1) (q392.1)))) (j (j (q393.1) (j (q394.1) (q395.1))) (j (j (q396.1) (q397.1)) (j (q398.1) (q399.1)))))))))
  intro p hlo hhi hp
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  exact h p (by omega) (by omega) hp

end
end ThetaLongHaul.Packed

theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_4_3_R1.H1 := by
  intro p hp hlo hhi
  exact ThetaLongHaul.Packed.finite_range p (by omega) hhi hp
