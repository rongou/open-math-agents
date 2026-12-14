import OMAStatements.S_oeis_a301314

/-!
Both restricted four square representations are preserved when the coordinates
are doubled or multiplied by a cube. We verify the initial interval in the
kernel and give exact arithmetic criteria for the remaining factors.
-/

namespace OMA.R_oeis_a301314_R1

/-- On a fixed slice L and at a fixed z, the remaining norm is represented by u² + 10w².
The congruence and the two inequalities recover integral nonnegative x and y. -/
lemma first_slice_iff (n L z : ℕ) :
    (∃ x y w : ℕ, 0 < w ∧ x + 3 * y + 9 * z = L ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n) ↔
    let r : ℤ := (L : ℤ) - 9 * z
    ∃ u : ℤ, ∃ w : ℕ, 0 < w ∧ 10 ∣ 3 * r - u ∧ 0 ≤ r + 3 * u ∧ u ≤ 3 * r ∧
      u ^ 2 + 10 * (w : ℤ) ^ 2 = 10 * ((n : ℤ) - (z : ℤ) ^ 2) - r ^ 2 := by
  dsimp only
  constructor
  · rintro ⟨x, y, w, hw, hL, hn⟩
    subst L
    subst n
    push_cast
    refine ⟨3 * (x:ℤ) - y, w, hw, ⟨(y:ℤ), ?_⟩, ?_, ?_, ?_⟩
    · ring
    · linarith [Int.natCast_nonneg x]
    · linarith [Int.natCast_nonneg y]
    · ring
  · let r : ℤ := (L : ℤ) - 9 * z
    rintro ⟨u, w, hw, ⟨Y, hY⟩, hXpos, hYpos, hNorm⟩
    change 3 * r - u = 10 * Y at hY
    change 0 ≤ r + 3 * u at hXpos
    change u ≤ 3 * r at hYpos
    change u ^ 2 + 10 * (w : ℤ) ^ 2 = 10 * ((n : ℤ) - (z : ℤ) ^ 2) - r ^ 2 at hNorm
    let X := r - 3 * Y
    have hy : 0 ≤ Y := by omega
    have hx : 0 ≤ X := by dsimp [X]; omega
    have hu : u = 3 * r - 10 * Y := by omega
    rw [hu] at hNorm
    have hs : X ^ 2 + Y ^ 2 + (z:ℤ) ^ 2 + (w:ℤ) ^ 2 = (n:ℤ) := by
      dsimp [X]
      nlinarith only [hNorm]
    refine ⟨X.toNat, Y.toNat, w, hw, ?_, ?_⟩
    · zify
      rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]
      dsimp [X, r]
      ring
    · zify
      rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]
      exact hs

/-- The parity of y parametrizes the integral solutions to 2x + 7y = s.
Fermat's criterion decides whether the remaining norm is a sum of two squares. -/
lemma second_slice_iff (n s : ℕ) :
    (∃ x y z w : ℕ, 0 < x ∧ 2 * x + 7 * y = s ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n) ↔
    ∃ b : ℕ, let y := s % 2 + 2 * b
             let x := (s - 7 * y) / 2
             let d := n - (x ^ 2 + y ^ 2)
             7 * y < s ∧ x ^ 2 + y ^ 2 ≤ n ∧
               ∀ q ∈ d.primeFactors, q % 4 = 3 → Even (padicValNat q d) := by
  constructor
  · rintro ⟨x, y, z, w, hx, hs, hn⟩
    refine ⟨y / 2, ?_⟩
    dsimp only
    have hy : s % 2 + 2 * (y / 2) = y := by omega
    rw [hy, show (s - 7 * y) / 2 = x by omega]
    refine ⟨by omega, by omega, Nat.eq_sq_add_sq_iff.mp ⟨z, w, by omega⟩⟩
  · rintro ⟨b, h⟩
    let y := s % 2 + 2 * b
    let x := (s - 7 * y) / 2
    change 7 * y < s ∧ x ^ 2 + y ^ 2 ≤ n ∧ _ at h
    obtain ⟨hb, hn, hf⟩ := h
    have hs : 2 * x + 7 * y = s := by dsimp [x, y] at *; omega
    have hx : 0 < x := by omega
    obtain ⟨z, w, hw⟩ := Nat.eq_sq_add_sq_iff.mpr hf
    exact ⟨x, y, z, w, hx, hs, by change n - (x ^ 2 + y ^ 2) = z ^ 2 + w ^ 2 at hw; omega⟩

private lemma cube_exponent (k m : ℕ) :
    2 ^ k * m ^ 3 = 2 ^ (k % 3) * (2 ^ (k / 3) * m) ^ 3 := by
  calc
    2 ^ k * m ^ 3 = 2 ^ (k % 3 + (k / 3) * 3) * m ^ 3 := by rw [show k % 3 + (k / 3) * 3 = k by omega]
    _ = 2 ^ (k % 3) * (2 ^ (k / 3) * m) ^ 3 := by rw [pow_add, pow_mul, mul_pow]; ring

/-- Factor out all possible coordinate doublings and cube dilations. -/
lemma factor_core (N : ℕ) (hN : 0 < N) :
    ∃ a b c : ℕ, 0 < b ∧ 0 < c ∧ ¬ 4 ∣ c ∧
      (∀ t : ℕ, 1 < t → ¬ t ^ 6 ∣ c) ∧ N = (2 ^ a * b ^ 3) ^ 2 * c := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hd : 4 ∣ N
    · obtain ⟨m, hm⟩ := hd
      obtain ⟨a, b, c, hb, hc, h₄, h₆, h⟩ := ih m (by omega) (by omega)
      refine ⟨a + 1, b, c, hb, hc, h₄, h₆, ?_⟩
      rw [hm, h, pow_succ (2 : ℕ) a]
      ring
    by_cases ht : ∃ t : ℕ, 1 < t ∧ t ^ 6 ∣ N
    · obtain ⟨t, ht, m, hm⟩ := ht
      have hmpos : 0 < m := by
        by_contra! hzero
        simp [show m = 0 by omega] at hm
        omega
      have hpow : 1 < t ^ 6 := one_lt_pow₀ ht (by decide)
      obtain ⟨a, b, c, hb, hc, h₄, h₆, h⟩ :=
        ih m (hm ▸ lt_mul_of_one_lt_left hmpos hpow) hmpos
      refine ⟨a, t * b, c, Nat.mul_pos (by omega) hb, hc, h₄, h₆, ?_⟩
      rw [hm, h]
      ring
    · exact ⟨0, 1, N, by decide, hN, hd, fun t h d => ht ⟨t, h, d⟩, by simp⟩


private lemma shift_witness (shifts : List ℕ) (base n : ℕ)
    (h : (shifts.foldr (fun d bits => (base <<< d) ||| bits) 0).testBit n = true) :
    ∃ d ∈ shifts, d ≤ n ∧ base.testBit (n - d) = true := by
  induction shifts with
  | nil => simp at h
  | cons head tail ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨head, List.mem_cons_self, h⟩
    · obtain ⟨d, hd, rest⟩ := ih h
      exact ⟨d, List.mem_cons_of_mem _ hd, rest⟩

private lemma square_witness (values : List ℕ) (n : ℕ)
    (h : ((values.map (fun t => t ^ 2)).foldr (fun d bits => (1 <<< d) ||| bits) 0).testBit n = true) :
    ∃ t ∈ values, n = t ^ 2 := by
  obtain ⟨d, hd, hdn, hb⟩ := shift_witness _ 1 n h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hd
  have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb
  exact ⟨t, ht, by omega⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
/-- Each bit records a realizable squared norm. Shifting the bits for a square
or a sum of two squares adds the contribution from the constrained coordinates.
The final mask covers every positive index through 10000 in both sets. -/
lemma representations_up_to_10000 (n : ℕ) (hn : 0 < n) (bound : n ≤ 10000) :
    (∃ x y z w k m : ℕ, 0 < w ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      x + 3 * y + 9 * z = 2 ^ k * m ^ 3) ∧
    (∃ x y z w k m : ℕ, 0 < x ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      k ≤ 2 ∧ 0 < m ∧ 2 * x + 7 * y = 2 ^ k * m ^ 3) := by
  let shifted (ds : List ℕ) (base : ℕ) := ds.foldr (fun d bits => (base <<< d) ||| bits) 0
  let positive := (List.range 100).map Nat.succ
  let side := List.range 101
  let positiveSquares := shifted (positive.map (fun w => w ^ 2)) 1
  let squares := side.map (fun w => w ^ 2)
  let sumsOfTwo := shifted squares (shifted squares 1)
  let triples := (List.range 3).flatMap fun k => (List.range 10).flatMap fun m =>
    let s := 2 ^ k * m ^ 3
    (List.range (min 100 (s / 9) + 1)).flatMap fun z =>
      (List.range (min 100 ((s - 9 * z) / 3) + 1)).map fun y => (s - 9 * z - 3 * y, y, z, k, m)
  let firstRows := triples.filter fun (x, y, z, k, m) =>
    decide (x + 3 * y + 9 * z = 2 ^ k * m ^ 3 ∧ x ^ 2 + y ^ 2 + z ^ 2 ≤ 10000)
  let lengths₁ := firstRows.map fun (x, y, z, _, _) => x ^ 2 + y ^ 2 + z ^ 2
  let pairs := (List.range 3).flatMap fun k => (List.range 10).flatMap fun m =>
    let s := 2 ^ k * m ^ 3
    (List.range (min 100 (s / 7) + 1)).map fun y => ((s - 7 * y) / 2, y, k, m)
  let secondRows := pairs.filter fun (x, y, k, m) =>
    decide (0 < x ∧ k ≤ 2 ∧ 0 < m ∧ 2 * x + 7 * y = 2 ^ k * m ^ 3 ∧ x ^ 2 + y ^ 2 ≤ 10000)
  let lengths₂ := secondRows.map fun (x, y, _, _) => x ^ 2 + y ^ 2
  let mask₁ := shifted lengths₁ positiveSquares
  let mask₂ := shifted lengths₂ sumsOfTwo
  have cover : (((mask₁ &&& mask₂) ||| 1) &&& (2 ^ 10001 - 1)) = 2 ^ 10001 - 1 := by
    decide +kernel
  have marked := congrArg (fun bits : ℕ => bits.testBit n) cover
  have ht : n < 10001 := by omega
  have ho : (1 : ℕ).testBit n = false := by
    apply Bool.eq_false_iff.mpr
    exact fun h => (Nat.ne_of_gt hn) (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
  have both : mask₁.testBit n = true ∧ mask₂.testBit n = true := by
    simpa only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one, ht,
      decide_true, ho, Bool.or_false, Bool.and_true, Bool.and_eq_true] using marked
  constructor
  · obtain ⟨d, hd, hdn, hp⟩ := shift_witness lengths₁ positiveSquares n both.1
    obtain ⟨⟨x, y, z, k, m⟩, hr, rfl⟩ := List.mem_map.mp hd
    have he := (of_decide_eq_true (List.mem_filter.mp hr).2).1
    obtain ⟨w, hw, hs⟩ := square_witness positive _ hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    change x ^ 2 + y ^ 2 + z ^ 2 ≤ n at hdn
    change n - (x ^ 2 + y ^ 2 + z ^ 2) = (i + 1) ^ 2 at hs
    exact ⟨x, y, z, i + 1, k, m, Nat.succ_pos _, by omega, he⟩
  · obtain ⟨d, hd, hdn, hp⟩ := shift_witness lengths₂ sumsOfTwo n both.2
    obtain ⟨⟨x, y, k, m⟩, hr, rfl⟩ := List.mem_map.mp hd
    obtain ⟨hx, hk, hm, he, _⟩ := of_decide_eq_true (List.mem_filter.mp hr).2
    obtain ⟨e, he', hed, hb⟩ := shift_witness squares (shifted squares 1) _ hp
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp he'
    obtain ⟨w, _, hw⟩ := square_witness side _ hb
    change x ^ 2 + y ^ 2 ≤ n at hdn
    change z ^ 2 ≤ n - (x ^ 2 + y ^ 2) at hed
    change n - (x ^ 2 + y ^ 2) - z ^ 2 = w ^ 2 at hw
    exact ⟨x, y, z, w, k, m, hx, by omega, hk, hm, he⟩

/-- Multiplying all coordinates by a power of two times a cube preserves both restrictions. -/
lemma scale_representations (n a b : ℕ) (hb : 0 < b)
    (h : (∃ x y z w k m : ℕ, 0 < w ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
          x + 3 * y + 9 * z = 2 ^ k * m ^ 3) ∧
         (∃ x y z w k m : ℕ, 0 < x ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
          k ≤ 2 ∧ 0 < m ∧ 2 * x + 7 * y = 2 ^ k * m ^ 3)) :
    (∃ x y z w k m : ℕ, 0 < w ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (2 ^ a * b ^ 3) ^ 2 * n ∧
    x + 3 * y + 9 * z = 2 ^ k * m ^ 3) ∧
    (∃ x y z w k m : ℕ, 0 < x ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (2 ^ a * b ^ 3) ^ 2 * n ∧
    k ≤ 2 ∧ 0 < m ∧ 2 * x + 7 * y = 2 ^ k * m ^ 3) := by
  let t := 2 ^ a * b ^ 3
  have ht : 0 < t := by dsimp [t]; positivity
  have norm (x y z w : ℕ) (hs : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n) :
      (t * x) ^ 2 + (t * y) ^ 2 + (t * z) ^ 2 + (t * w) ^ 2 = t ^ 2 * n := by rw [← hs]; ring
  have weight (k m : ℕ) : t * (2 ^ k * m ^ 3) = 2 ^ (a + k) * (b * m) ^ 3 := by
    dsimp [t]
    rw [pow_add, mul_pow]
    ring
  constructor
  · obtain ⟨x, y, z, w, k, m, hw, hs, he⟩ := h.1
    refine ⟨t * x, t * y, t * z, t * w, a + k, b * m, Nat.mul_pos ht hw, norm x y z w hs, ?_⟩
    calc
      t * x + 3 * (t * y) + 9 * (t * z) = t * (x + 3 * y + 9 * z) := by ring
      _ = _ := by rw [he, weight]
  · obtain ⟨x, y, z, w, k, m, hx, hs, _, hm, he⟩ := h.2
    refine ⟨t * x, t * y, t * z, t * w, (a + k) % 3, 2 ^ ((a + k) / 3) * (b * m), Nat.mul_pos ht hx,
      norm x y z w hs, by omega, by positivity, ?_⟩
    calc
      2 * (t * x) + 7 * (t * y) = t * (2 * x + 7 * y) := by ring
      _ = _ := by rw [he, weight, cube_exponent (a + k) (b * m)]

/-- Both conjectured representations hold for every member of this infinite family. -/
lemma representations_of_small_factor (c a b : ℕ) (hc : 0 < c) (bound : c ≤ 10000) (hb : 0 < b) :
    (∃ x y z w k m : ℕ, 0 < w ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (2 ^ a * b ^ 3) ^ 2 * c ∧
    x + 3 * y + 9 * z = 2 ^ k * m ^ 3) ∧
    (∃ x y z w k m : ℕ, 0 < x ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (2 ^ a * b ^ 3) ^ 2 * c ∧
    k ≤ 2 ∧ 0 < m ∧ 2 * x + 7 * y = 2 ^ k * m ^ 3) :=
  scale_representations c a b hb (representations_up_to_10000 c hc bound)

/-- Represent a norm on the slice with normal (1, 3, 9) after removing square factors
of 2 and sixth powers. The fourth coordinate must be positive. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → ¬ 4 ∣ n → (∀ b : ℕ, 1 < b → ¬ b ^ 6 ∣ n) →
    ∃ k m z : ℕ, k ≤ 2 ∧
      let r : ℤ := ((2 ^ k * m ^ 3 : ℕ) : ℤ) - 9 * z
      ∃ u : ℤ, ∃ w : ℕ, 0 < w ∧ 10 ∣ 3 * r - u ∧ 0 ≤ r + 3 * u ∧ u ≤ 3 * r ∧
        u ^ 2 + 10 * (w : ℤ) ^ 2 = 10 * ((n : ℤ) - (z : ℤ) ^ 2) - r ^ 2

/-- Find a cube weight and a parity parameter for which every prime congruent to
three modulo four has even valuation in the residual norm. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → ¬ 4 ∣ n → (∀ b : ℕ, 1 < b → ¬ b ^ 6 ∣ n) →
    ∃ k m : ℕ, k ≤ 2 ∧ 0 < m ∧
      ∃ b : ℕ, let s := 2 ^ k * m ^ 3
               let y := s % 2 + 2 * b
               let x := (s - 7 * y) / 2
               let d := n - (x ^ 2 + y ^ 2)
               7 * y < s ∧ x ^ 2 + y ^ 2 ≤ n ∧
                 ∀ q ∈ d.primeFactors, q % 4 = 3 → Even (padicValNat q d)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a301314.main := by
  intro first second
  let A (n : ℕ) := ∃ x y z w k m : ℕ, 0 < w ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
    x + 3 * y + 9 * z = 2 ^ k * m ^ 3
  let B (n : ℕ) := ∃ x y z w k m : ℕ, 0 < x ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
    k ≤ 2 ∧ 0 < m ∧ 2 * x + 7 * y = 2 ^ k * m ^ 3
  have core (n : ℕ) (hl : 10000 < n) (h4 : ¬ 4 ∣ n)
      (h6 : ∀ b : ℕ, 1 < b → ¬ b ^ 6 ∣ n) : A n ∧ B n := by
    obtain ⟨k, m, z, _, rep⟩ := first n hl h4 h6
    obtain ⟨x, y, w, hw, he, hs⟩ := (first_slice_iff n (2 ^ k * m ^ 3) z).mpr rep
    refine ⟨⟨x, y, z, w, k, m, hw, hs, he⟩, ?_⟩
    obtain ⟨j, c, hj, hc, rep⟩ := second n hl h4 h6
    obtain ⟨x', y', z', w', hx', he', hs'⟩ := (second_slice_iff n (2 ^ j * c ^ 3)).mpr rep
    exact ⟨x', y', z', w', j, c, hx', hs', hj, hc, he'⟩
  have allCases (N : ℕ) (hN : 0 < N) : A N ∧ B N := by
    obtain ⟨a, b, c, hb, hc, h4, h6, rfl⟩ := factor_core N hN
    by_cases bound : c ≤ 10000
    · exact representations_of_small_factor c a b hc bound hb
    · exact scale_representations c a b hb (core c (by omega) h4 h6)
  constructor
  · intro n hn
    obtain ⟨x, y, z, w, k, m, hw, hs, he⟩ := (allCases n hn).1
    exact ⟨x, y, z, w, hw, hs, k, m, he⟩
  · intro n hn
    obtain ⟨x, y, z, w, k, m, hx, hs, hk, hm, he⟩ := (allCases n hn).2
    exact ⟨x, y, z, w, hx, hs, k, m, hk, hm, he⟩

end OMA.R_oeis_a301314_R1
