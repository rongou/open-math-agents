import OMAReductions.R_oeis_a214922_R1

-- Reduction oeis-a214922.R1.H1.R2 of step oeis-a214922.R1.H1
-- Credit: @Eloitor

/-!
A214922 via the exceptional set for two squares and one cube.

The first two certificates use bit n for the sum n. The second covers an
interval wider than every consecutive cube gap needed up to a billion.
Above that bound, a missing n would give k distinct ternary exceptions
by subtracting cubes in one progression modulo 8, where 8k ≤ ∛n < 8(k+1).
The two open bounds below concern only the ternary form.
-/

namespace OMA.R_oeis_a214922_R1_H1_R2

/-- Shifting a set of attainable sums by each value of a function adds one summand. -/
theorem unpack {n : ℕ} {base f : ℕ → ℕ} {l : List ℕ}
    (h : (l.foldr (fun a b => base a <<< f a ||| b) 0).testBit n = true) :
    ∃ a : ℕ, n ≥ f a ∧ (base a).testBit (n - f a) = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ha | hl
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at ha
      exact ⟨a, ha⟩
    · exact ih hl

theorem read_mask {bits skip bound n : ℕ}
    (h : (bits ||| skip) &&& ((1 <<< bound) - 1) = ((1 <<< bound) - 1))
    (hn : n < bound) (hs : skip.testBit n = false) : bits.testBit n = true := by
  have hm : ((1 <<< bound) - 1 : ℕ).testBit n = true := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hn]
  have hb := congrArg (fun u : ℕ => u.testBit n) h
  simpa only [Nat.testBit_and, Nat.testBit_or, hm, hs, Bool.or_false, Bool.and_true] using hb

/-- Accumulate the second square in blocks. Within block j only the offset
from (100j)² is needed. Delaying the common shift saves kernel memory. -/
theorem unpack_three {a b c n : ℕ}
    (h :
      let s := (List.range a).reverse.foldr (fun x v => 1 <<< (x ^ 2) ||| v) 0
      let t := (List.range b).reverse.foldr (fun j acc =>
        let u := (List.range 100).reverse.foldr (fun i v => s <<< (200 * j * i + i ^ 2) ||| v) 0
        u <<< ((100 * j) ^ 2) ||| acc) 0
      let u := (List.range c).reverse.foldr (fun z v => t <<< (z ^ 3) ||| v) 0
      u.testBit n = true) :
    ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 + z ^ 3 := by
  obtain ⟨z, hz, hxy⟩ := unpack h
  obtain ⟨j, hj, hi⟩ := unpack hxy
  obtain ⟨i, hi, hx⟩ := unpack hi
  obtain ⟨x, hx, hzero⟩ := unpack hx
  have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hzero
  refine ⟨x, 100 * j + i, z, ?_⟩
  rw [show (100 * j + i) ^ 2 = (100 * j) ^ 2 + (200 * j * i + i ^ 2) by ring]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem initial_bits :
  let s := (List.range 200).reverse.foldr (fun x b => 1 <<< (x ^ 2) ||| b) 0
  let t := (List.range 3).reverse.foldr (fun j acc =>
    let u := (List.range 100).reverse.foldr (fun i v => s <<< (200 * j * i + i ^ 2) ||| v) 0
    u <<< ((100 * j) ^ 2) ||| acc) 0
  let u := (List.range 64).reverse.foldr (fun z b => t <<< (z ^ 3) ||| b) 0
  let v := (List.range 101).reverse.foldr (fun w b => u <<< (w ^ 3) ||| b) 0
  let mask : ℕ := (1 <<< 1000001) - 1
  (v ||| (1 <<< 23)) &&& mask = mask := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem band_bits :
  let s := (List.range 900).reverse.foldr (fun x b => 1 <<< (x ^ 2) ||| b) 0
  let t := (List.range 19).reverse.foldr (fun j acc =>
    let u := (List.range 100).reverse.foldr (fun i v => s <<< (200 * j * i + i ^ 2) ||| v) 0
    u <<< ((100 * j) ^ 2) ||| acc) 0
  let u := (List.range 160).reverse.foldr (fun z b => t <<< (z ^ 3) ||| b) 0
  let mask : ℕ := (1 <<< 4000000) - 1
  (u ||| ((1 <<< 900000) - 1)) &&& mask = mask := by decide +kernel

theorem initial {n : ℕ} (hn : n < 1000001) (hne : n ≠ 23) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 3 + w ^ 3 := by
  have hs : (1 <<< 23 : ℕ).testBit n = false := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_of_ne hne.symm]
  have h := read_mask initial_bits hn hs
  obtain ⟨w, hw, h3⟩ := unpack h
  obtain ⟨x, y, z, he⟩ := unpack_three h3
  exact ⟨x, y, z, w, by omega⟩

theorem below_mask {m n : ℕ} (h : m ≤ n) : ((1 <<< m) - 1 : ℕ).testBit n = false := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_false (by omega)]

theorem band {n : ℕ} (hlo : 900000 ≤ n) (hhi : n < 4000000) :
    ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 + z ^ 3 := by
  exact unpack_three (read_mask band_bits hhi (below_mask hlo))

theorem cube_floor (n : ℕ) : ∃ t : ℕ, t ^ 3 ≤ n ∧ n < (t + 1) ^ 3 := by
  have he : ∃ t : ℕ, n < (t + 1) ^ 3 :=
    ⟨n, by nlinarith [Nat.zero_le (n ^ 3)]⟩
  refine ⟨Nat.find he, ?_, Nat.find_spec he⟩
  by_contra! h
  have hp : 0 < Nat.find he := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at h
    simp at h
  have hm := Nat.find_min he (Nat.sub_lt hp (by decide : 0 < 1))
  rw [Nat.sub_add_cancel hp] at hm
  exact hm h

/-- Translates of the ternary interval by successive cubes overlap up to this bound. -/
theorem through_billion {n : ℕ} (hn : n ≤ 1000000000) (hne : n ≠ 23) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 3 + w ^ 3 := by
  by_cases h : n < 1000001
  · exact initial h hne
  obtain ⟨w, hw, hnext⟩ := cube_floor (n - 900000)
  have hw' : w ≤ 1000 := by
    by_contra! hlarge
    have : 1001 ^ 3 ≤ w ^ 3 := Nat.pow_le_pow_left hlarge 3
    omega
  have hgap : (w + 1) ^ 3 ≤ w ^ 3 + 3100000 := by
    nlinarith [Nat.pow_le_pow_left hw' 2]
  obtain ⟨x, y, z, he⟩ := band (n := n - w ^ 3) (by omega) (by omega)
  exact ⟨x, y, z, w, by omega⟩

/-- The finite verification also gives infinitely many inputs. Multiplying
by the cube of a sum of two squares preserves the form, since one factor
acts on the two squares by the product identity and the other two by scaling. -/
theorem scaled_through_billion {n d : ℕ} (hn : n ≤ 1000000000) (hne : n ≠ 23)
    (hd : ∃ a b : ℕ, d = a ^ 2 + b ^ 2) :
    ∃ x y z w : ℕ, d ^ 3 * n = x ^ 2 + y ^ 2 + z ^ 3 + w ^ 3 := by
  obtain ⟨x, y, z, w, he⟩ := through_billion hn hne
  obtain ⟨a, b, hab⟩ := hd
  obtain ⟨u, v, huv⟩ := Nat.sq_add_sq_mul hab (rfl : x ^ 2 + y ^ 2 = x ^ 2 + y ^ 2)
  refine ⟨d * u, d * v, d * z, d * w, ?_⟩
  rw [he]
  calc
    _ = d ^ 2 * (d * (x ^ 2 + y ^ 2)) + (d * z) ^ 3 + (d * w) ^ 3 := by ring
    _ = _ := by rw [huv]; ring

/-- For either parity of n, choose a progression of cube bases whose
remainders all land in one of the classes 1 and 2 modulo 8. -/
theorem progression (n : ℕ) :
    ∃ r a : ℕ, r < 8 ∧ (a = 1 ∨ a = 2) ∧
      ∀ i : ℕ, (8 * i + r) ^ 3 ≤ n → (n - (8 * i + r) ^ 3) % 8 = a := by
  have table : ∀ t : Fin 8, ∃ r : Fin 8,
      t.val = (r.val ^ 3 + 1) % 8 ∨ t.val = (r.val ^ 3 + 2) % 8 := by decide
  obtain ⟨r, hr⟩ := table ⟨n % 8, by omega⟩
  have choose : ∃ a : ℕ, (a = 1 ∨ a = 2) ∧ n % 8 = (r.val ^ 3 + a) % 8 := by
    rcases hr with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨2, Or.inr rfl, h⟩
  obtain ⟨a, ha, he⟩ := choose
  refine ⟨r.val, a, r.isLt, ha, ?_⟩
  intro i hi
  have hm : (8 * i + r.val) ^ 3 % 8 = r.val ^ 3 % 8 := by
    rw [Nat.pow_mod, Nat.add_mod, Nat.mul_mod]
    simp [Nat.mod_eq_of_lt r.isLt]
  omega

/-- A missing four-term sum forces a whole set of distinct three-term exceptions. -/
theorem forced_set {n k r a : ℕ} (hk : 125 ≤ k)
    (lo : (8 * k) ^ 3 ≤ n) (hi : n < (8 * (k + 1)) ^ 3)
    (hr : r < 8)
    (ha : ∀ i : ℕ, (8 * i + r) ^ 3 ≤ n → (n - (8 * i + r) ^ 3) % 8 = a)
    (h : ¬ ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 3 + w ^ 3) :
    ∃ S : Finset ℕ, S.card = k ∧ ∀ m ∈ S,
      4000000 ≤ m ∧ m < (8 * (k + 1)) ^ 3 ∧ m % 8 = a ∧
      ¬ ∃ x y z : ℕ, m = x ^ 2 + y ^ 2 + z ^ 3 := by
  let f (i : ℕ) := n - (8 * i + r) ^ 3
  have room (i : ℕ) (hi' : i < k) : (8 * i + r) ^ 3 + 900000 ≤ n := by
    have hc := Nat.pow_le_pow_left (show 8 * i + r ≤ 8 * k - 1 by omega) 3
    have hx : 999 ≤ 8 * k - 1 := by omega
    have hg : (8 * k - 1) ^ 3 + 900000 ≤ (8 * k - 1 + 1) ^ 3 := by
      nlinarith [Nat.pow_le_pow_left hx 2]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 8 * k)] at hg
    omega
  refine ⟨(Finset.range k).image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi' j hj' he
    have h₁ := room i (Finset.mem_range.mp hi')
    have h₂ := room j (Finset.mem_range.mp hj')
    change n - (8 * i + r) ^ 3 = n - (8 * j + r) ^ 3 at he
    rcases lt_trichotomy i j with hij | hij | hij
    · have := Nat.pow_lt_pow_left (show 8 * i + r < 8 * j + r by omega) (by decide : 3 ≠ 0)
      omega
    · exact hij
    · have := Nat.pow_lt_pow_left (show 8 * j + r < 8 * i + r by omega) (by decide : 3 ≠ 0)
      omega
  · intro m hm
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hm
    have hroom := room i (Finset.mem_range.mp hi')
    have hbad : ¬ ∃ x y z : ℕ, f i = x ^ 2 + y ^ 2 + z ^ 3 := by
      rintro ⟨x, y, z, he⟩
      unfold f at he
      exact h ⟨x, y, z, 8 * i + r, by omega⟩
    refine ⟨?_, lt_of_le_of_lt (Nat.sub_le _ _) hi, ha i (by omega), hbad⟩
    by_contra! hsmall
    exact hbad (band (by unfold f; omega) hsmall)

/-- Sparsity of ternary exceptions congruent to 1 modulo 8. -/
def H1 : Prop :=
  ∀ k : ℕ, 125 ≤ k → ∀ S : Finset ℕ,
    (∀ m ∈ S, 4000000 ≤ m ∧ m < (8 * (k + 1)) ^ 3 ∧ m % 8 = 1 ∧
      ¬ ∃ x y z : ℕ, m = x ^ 2 + y ^ 2 + z ^ 3) → S.card < k

/-- Sparsity of ternary exceptions congruent to 2 modulo 8. -/
def H2 : Prop :=
  ∀ k : ℕ, 125 ≤ k → ∀ S : Finset ℕ,
    (∀ m ∈ S, 4000000 ≤ m ∧ m < (8 * (k + 1)) ^ 3 ∧ m % 8 = 2 ∧
      ¬ ∃ x y z : ℕ, m = x ^ 2 + y ^ 2 + z ^ 3) → S.card < k

theorem main : H1 → H2 → OMA.R_oeis_a214922_R1.H1 := by
  intro h₁ h₂ n hne
  by_cases hn : n ≤ 1000000000
  · exact through_billion hn hne
  obtain ⟨t, ht, ht'⟩ := cube_floor n
  have ht0 : 1000 ≤ t := by
    by_contra! h
    have := Nat.pow_le_pow_left (show t + 1 ≤ 1000 by omega) 3
    omega
  let k := t / 8
  have hk : 125 ≤ k := by unfold k; omega
  have lo : (8 * k) ^ 3 ≤ n :=
    (Nat.pow_le_pow_left (show 8 * k ≤ t by unfold k; omega) 3).trans ht
  have hi : n < (8 * (k + 1)) ^ 3 :=
    ht'.trans_le (Nat.pow_le_pow_left (by unfold k; omega) 3)
  obtain ⟨r, a, hr, ha, hp⟩ := progression n
  by_contra h
  obtain ⟨S, hcard, hS⟩ := forced_set hk lo hi hr hp h
  have : S.card < k := by
    rcases ha with rfl | rfl
    · exact h₁ k hk S hS
    · exact h₂ k hk S hS
  omega

end OMA.R_oeis_a214922_R1_H1_R2
