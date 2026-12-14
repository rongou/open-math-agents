import OMAStatements.S_mo_373692

namespace OMA.P_mo_373692

open OMA.S_mo_373692

/-! ### Section 1: Elementary `fact`, `prodFin`, and `sumFin` lemmas -/

private theorem fact_pos : ∀ n : ℕ, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

private theorem fact_cast_ne_zero (n : ℕ) : (fact n : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (fact_pos n))

private theorem prodFin_congr :
    ∀ (N : ℕ) (F G : ℕ → ℚ), (∀ j, j < N → F j = G j) → prodFin N F = prodFin N G
  | 0, _, _, _ => rfl
  | n + 1, F, G, h => by
    simp only [prodFin]
    rw [prodFin_congr n F G (fun j hj => h j (Nat.lt_succ_of_lt hj)),
      h n (Nat.lt_succ_self n)]

private theorem prodFin_split (a : ℕ) :
    ∀ (b : ℕ) (F : ℕ → ℚ),
      prodFin (a + b) F = prodFin a F * prodFin b (fun j => F (a + j))
  | 0, F => by
    simp only [Nat.add_zero, prodFin, mul_one]
  | b + 1, F => by
    rw [show a + (b + 1) = (a + b) + 1 from rfl]
    simp only [prodFin]
    rw [prodFin_split a b F, mul_assoc]

private theorem prodFin_succ_shift :
    ∀ (N : ℕ) (F : ℕ → ℚ),
      prodFin (N + 1) F = F 0 * prodFin N (fun j => F (j + 1))
  | 0, F => by
    simp only [prodFin, one_mul, mul_one]
  | n + 1, F => by
    rw [show prodFin (n + 2) F = prodFin (n + 1) F * F (n + 1) from rfl,
      prodFin_succ_shift n F, mul_assoc]
    rfl

private theorem prodFin_mul_const (c : ℚ) :
    ∀ (N : ℕ) (F : ℕ → ℚ),
      prodFin N (fun j => c * F j) = c ^ N * prodFin N F
  | 0, _ => by simp only [prodFin, pow_zero, one_mul]
  | n + 1, F => by
    simp only [prodFin, pow_succ]
    rw [prodFin_mul_const c n F]
    ring

private theorem sumFin_congr :
    ∀ (N : ℕ) (F G : ℕ → ℚ), (∀ j, j < N → F j = G j) → sumFin N F = sumFin N G
  | 0, _, _, _ => rfl
  | n + 1, F, G, h => by
    simp only [sumFin]
    rw [sumFin_congr n F G (fun j hj => h j (Nat.lt_succ_of_lt hj)),
      h n (Nat.lt_succ_self n)]

private theorem sumFin_mul_left (c : ℚ) :
    ∀ (N : ℕ) (F : ℕ → ℚ), c * sumFin N F = sumFin N (fun j => c * F j)
  | 0, _ => by simp only [sumFin, mul_zero]
  | n + 1, F => by
    simp only [sumFin]
    rw [mul_add, sumFin_mul_left c n F]

private theorem sumFin_neg :
    ∀ (N : ℕ) (F : ℕ → ℚ), sumFin N (fun j => -F j) = -sumFin N F
  | 0, _ => by simp only [sumFin, neg_zero]
  | n + 1, F => by
    simp only [sumFin]
    rw [sumFin_neg n F, neg_add]

private theorem sumFin_succ_shift :
    ∀ (N : ℕ) (F : ℕ → ℚ), sumFin (N + 1) F = F 0 + sumFin N (fun j => F (j + 1))
  | 0, F => by simp only [sumFin, zero_add, add_zero]
  | n + 1, F => by
    rw [show sumFin (n + 2) F = sumFin (n + 1) F + F (n + 1) from rfl,
      sumFin_succ_shift n F, add_assoc]
    rfl

private theorem sumFin_rev :
    ∀ (n : ℕ) (F : ℕ → ℚ), sumFin (n + 1) (fun j => F (n - j)) = sumFin (n + 1) F
  | 0, F => by simp only [sumFin, Nat.sub_self]
  | n + 1, F => by
    rw [sumFin_succ_shift (n + 1) (fun j => F (n + 1 - j))]
    have hshift : sumFin (n + 1) (fun j => F (n + 1 - (j + 1))) =
        sumFin (n + 1) (fun j => F (n - j)) := by
      apply sumFin_congr
      intro j _
      rw [Nat.succ_sub_succ]
    rw [hshift, sumFin_rev n F, Nat.sub_zero, add_comm]
    rfl

private theorem neg_one_pow_even (k : ℕ) : (-1 : ℚ) ^ (2 * k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 from by omega, pow_add, ih]
    norm_num

private theorem neg_one_pow_sub_eq (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    (-1 : ℚ) ^ (2 * m + 1 - k) = (-1 : ℚ) ^ (k + 1) := by
  have h1 : (-1 : ℚ) ^ (2 * m + 1 - k) * (-1 : ℚ) ^ (k + 1) = 1 := by
    rw [← pow_add, show (2 * m + 1 - k) + (k + 1) = 2 * (m + 1) from by omega]
    exact neg_one_pow_even (m + 1)
  have h2 : (-1 : ℚ) ^ (k + 1) * (-1 : ℚ) ^ (k + 1) = 1 := by
    rw [← pow_add, show (k + 1) + (k + 1) = 2 * (k + 1) from by omega]
    exact neg_one_pow_even (k + 1)
  calc
    (-1 : ℚ) ^ (2 * m + 1 - k)
        = (-1 : ℚ) ^ (2 * m + 1 - k) * ((-1 : ℚ) ^ (k + 1) * (-1 : ℚ) ^ (k + 1)) := by
      rw [h2, mul_one]
    _ = ((-1 : ℚ) ^ (2 * m + 1 - k) * (-1 : ℚ) ^ (k + 1)) * (-1 : ℚ) ^ (k + 1) := by ring
    _ = (-1 : ℚ) ^ (k + 1) := by rw [h1, one_mul]

private theorem prodFin_desc_fact :
    ∀ k : ℕ, prodFin k (fun j => (k : ℚ) - (j : ℚ)) = (fact k : ℚ)
  | 0 => rfl
  | k + 1 => by
    rw [prodFin_succ_shift]
    have hshift : prodFin k (fun j => ((k + 1 : ℕ) : ℚ) - ((j + 1 : ℕ) : ℚ)) =
        prodFin k (fun j => (k : ℚ) - (j : ℚ)) := by
      apply prodFin_congr
      intro j _
      push_cast
      ring
    rw [hshift, prodFin_desc_fact k]
    simp only [fact]
    push_cast
    ring

private theorem prodFin_asc_fact :
    ∀ r : ℕ, prodFin r (fun t => (t : ℚ) + 1) = (fact r : ℚ)
  | 0 => rfl
  | r + 1 => by
    simp only [prodFin, fact]
    rw [prodFin_asc_fact r]
    push_cast
    ring

/-! ### Section 2: `Part1` (Tangent Euler class & global residue cancellation) -/

private theorem sl2Weight_sub (m j k : ℕ) :
    sl2Weight m j - sl2Weight m k = 2 * ((k : ℚ) - (j : ℚ)) := by
  unfold sl2Weight
  ring

private theorem tangentEuler_eq (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    tangentEuler m k =
      (-1 : ℚ) ^ (k + 1) * (2 : ℚ) ^ (2 * m + 1) * (fact k : ℚ) * (fact (2 * m + 1 - k) : ℚ) := by
  unfold tangentEuler
  have hlen : 2 * m + 2 = k + (1 + (2 * m + 1 - k)) := by omega
  rw [hlen, prodFin_split k (1 + (2 * m + 1 - k)), prodFin_split 1 (2 * m + 1 - k)]
  have hleft : prodFin k (fun j => if j = k then 1 else sl2Weight m j - sl2Weight m k) =
      (2 : ℚ) ^ k * (fact k : ℚ) := by
    calc
      prodFin k (fun j => if j = k then 1 else sl2Weight m j - sl2Weight m k)
          = prodFin k (fun j => 2 * ((k : ℚ) - (j : ℚ))) := by
        apply prodFin_congr
        intro j hj
        have hne : j ≠ k := Nat.ne_of_lt hj
        simp only [hne, ↓reduceIte]
        exact sl2Weight_sub m j k
      _ = (2 : ℚ) ^ k * prodFin k (fun j => (k : ℚ) - (j : ℚ)) := prodFin_mul_const 2 k _
      _ = (2 : ℚ) ^ k * (fact k : ℚ) := by rw [prodFin_desc_fact]
  have hmid : prodFin 1 (fun j =>
      if k + j = k then 1 else sl2Weight m (k + j) - sl2Weight m k) = 1 := by
    simp only [prodFin, Nat.add_zero, ↓reduceIte, one_mul]
  have hright : prodFin (2 * m + 1 - k) (fun t =>
      if k + (1 + t) = k then 1 else sl2Weight m (k + (1 + t)) - sl2Weight m k) =
      (-2 : ℚ) ^ (2 * m + 1 - k) * (fact (2 * m + 1 - k) : ℚ) := by
    calc
      prodFin (2 * m + 1 - k) (fun t =>
          if k + (1 + t) = k then 1 else sl2Weight m (k + (1 + t)) - sl2Weight m k)
          = prodFin (2 * m + 1 - k) (fun t => (-2 : ℚ) * ((t : ℚ) + 1)) := by
        apply prodFin_congr
        intro t _
        have hne : k + (1 + t) ≠ k := by omega
        simp only [hne, ↓reduceIte]
        rw [sl2Weight_sub]
        push_cast
        ring
      _ = (-2 : ℚ) ^ (2 * m + 1 - k) * prodFin (2 * m + 1 - k) (fun t => (t : ℚ) + 1) :=
        prodFin_mul_const (-2) _ _
      _ = (-2 : ℚ) ^ (2 * m + 1 - k) * (fact (2 * m + 1 - k) : ℚ) := by
        rw [prodFin_asc_fact]
  rw [hleft, hmid, hright]
  have hpow2 : (-2 : ℚ) ^ (2 * m + 1 - k) =
      (-1 : ℚ) ^ (2 * m + 1 - k) * (2 : ℚ) ^ (2 * m + 1 - k) := by
    rw [← mul_pow]
    ring_nf
  have hpow_add : (2 : ℚ) ^ k * (2 : ℚ) ^ (2 * m + 1 - k) = (2 : ℚ) ^ (2 * m + 1) := by
    rw [← pow_add, show k + (2 * m + 1 - k) = 2 * m + 1 from by omega]
  rw [hpow2, neg_one_pow_sub_eq m k hk]
  calc
    (2 : ℚ) ^ k * (fact k : ℚ) * (1 * ((-1 : ℚ) ^ (k + 1) * (2 : ℚ) ^ (2 * m + 1 - k) *
        (fact (2 * m + 1 - k) : ℚ)))
        = (-1 : ℚ) ^ (k + 1) * ((2 : ℚ) ^ k * (2 : ℚ) ^ (2 * m + 1 - k)) *
          (fact k : ℚ) * (fact (2 * m + 1 - k) : ℚ) := by ring
    _ = (-1 : ℚ) ^ (k + 1) * (2 : ℚ) ^ (2 * m + 1) *
          (fact k : ℚ) * (fact (2 * m + 1 - k) : ℚ) := by rw [hpow_add]

private theorem tangentEuler_ne_zero (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    tangentEuler m k ≠ 0 := by
  rw [tangentEuler_eq m k hk]
  have h1 : (-1 : ℚ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (2 : ℚ) ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) (fact_cast_ne_zero k))
    (fact_cast_ne_zero (2 * m + 1 - k))

private theorem sl2Weight_reflect (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    sl2Weight m (2 * m + 1 - k) = -sl2Weight m k := by
  unfold sl2Weight
  rw [Nat.cast_sub hk]
  push_cast
  ring

private theorem tangentEuler_reflect (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    tangentEuler m (2 * m + 1 - k) = -tangentEuler m k := by
  have hk' : 2 * m + 1 - k ≤ 2 * m + 1 := Nat.sub_le _ _
  rw [tangentEuler_eq m (2 * m + 1 - k) hk', tangentEuler_eq m k hk]
  rw [show 2 * m + 1 - (2 * m + 1 - k) = k from by omega]
  rw [pow_succ, neg_one_pow_sub_eq m k hk]
  ring

private theorem fixedPointResidue_reflect (m k : ℕ) (hm : 1 ≤ m) (hk : k ≤ 2 * m + 1) :
    fixedPointResidue m (2 * m + 1 - k) = -fixedPointResidue m k := by
  unfold fixedPointResidue
  rw [sl2Weight_reflect m k hk, tangentEuler_reflect m k hk]
  have heven : (-sl2Weight m k) ^ (2 * m - 2) = (sl2Weight m k) ^ (2 * m - 2) := by
    have hpow : 2 * m - 2 = 2 * (m - 1) := by omega
    rw [hpow, show -sl2Weight m k = (-1 : ℚ) * sl2Weight m k from by ring, mul_pow,
      neg_one_pow_even (m - 1), one_mul]
  rw [heven, div_neg]

private theorem part1_proof : Part1 := by
  intro m hm
  refine ⟨fun k hk => ⟨tangentEuler_eq m k hk, tangentEuler_ne_zero m k hk⟩,
    fun k hk => ⟨sl2Weight_reflect m k hk, tangentEuler_reflect m k hk⟩, ?_⟩
  unfold jkPositiveSum jkNegativeSum
  rw [← sumFin_rev m (fun k => fixedPointResidue m (m + 1 + k))]
  have hneg : sumFin (m + 1) (fun j => fixedPointResidue m (m + 1 + (m - j))) =
      sumFin (m + 1) (fun j => -fixedPointResidue m j) := by
    apply sumFin_congr
    intro j hj
    have hidx : m + 1 + (m - j) = 2 * m + 1 - j := by omega
    rw [hidx]
    exact fixedPointResidue_reflect m j hm (by omega)
  rw [hneg, sumFin_neg, add_neg_cancel]

/-! ### Section 3: `Part2` (Kirwan–Thaddeus closed formula & `SL_2` / `PSL_2` invariance) -/

private theorem psl2_den_eq (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    prodFin (2 * m + 2) (fun j =>
        if j = k then 1 else sl2Weight m j / 2 - sl2Weight m k / 2) =
      (1 / 2 : ℚ) ^ (2 * m + 1) * tangentEuler m k := by
  unfold tangentEuler
  have hlen : 2 * m + 2 = k + (1 + (2 * m + 1 - k)) := by omega
  rw [hlen, prodFin_split k (1 + (2 * m + 1 - k)), prodFin_split 1 (2 * m + 1 - k)]
  rw [prodFin_split k (1 + (2 * m + 1 - k)), prodFin_split 1 (2 * m + 1 - k)]
  have hleft :
      prodFin k (fun j => if j = k then 1 else sl2Weight m j / 2 - sl2Weight m k / 2) =
      (1 / 2 : ℚ) ^ k * prodFin k (fun j => if j = k then 1 else sl2Weight m j - sl2Weight m k) := by
    rw [← prodFin_mul_const (1 / 2 : ℚ) k]
    apply prodFin_congr
    intro j hj
    have hne : j ≠ k := Nat.ne_of_lt hj
    simp only [hne, ↓reduceIte]
    ring
  have hmid1 :
      prodFin 1 (fun j => if k + j = k then 1 else sl2Weight m (k + j) / 2 - sl2Weight m k / 2) = 1 := by
    simp only [prodFin, Nat.add_zero, ↓reduceIte, one_mul]
  have hmid2 :
      prodFin 1 (fun j => if k + j = k then 1 else sl2Weight m (k + j) - sl2Weight m k) = 1 := by
    simp only [prodFin, Nat.add_zero, ↓reduceIte, one_mul]
  have hright :
      prodFin (2 * m + 1 - k) (fun t =>
        if k + (1 + t) = k then 1 else sl2Weight m (k + (1 + t)) / 2 - sl2Weight m k / 2) =
      (1 / 2 : ℚ) ^ (2 * m + 1 - k) *
        prodFin (2 * m + 1 - k) (fun t =>
          if k + (1 + t) = k then 1 else sl2Weight m (k + (1 + t)) - sl2Weight m k) := by
    rw [← prodFin_mul_const (1 / 2 : ℚ) (2 * m + 1 - k)]
    apply prodFin_congr
    intro t _
    have hne : k + (1 + t) ≠ k := by omega
    simp only [hne, ↓reduceIte]
    ring
  rw [hleft, hmid1, hmid2, hright]
  have hpow : (1 / 2 : ℚ) ^ k * (1 / 2 : ℚ) ^ (2 * m + 1 - k) = (1 / 2 : ℚ) ^ (2 * m + 1) := by
    rw [← pow_add, show k + (2 * m + 1 - k) = 2 * m + 1 from by omega]
  calc
    (1 / 2 : ℚ) ^ k * prodFin k (fun j => if j = k then 1 else sl2Weight m j - sl2Weight m k) *
        (1 * ((1 / 2 : ℚ) ^ (2 * m + 1 - k) *
          prodFin (2 * m + 1 - k) (fun t =>
            if k + (1 + t) = k then 1 else sl2Weight m (k + (1 + t)) - sl2Weight m k)))
        = ((1 / 2 : ℚ) ^ k * (1 / 2 : ℚ) ^ (2 * m + 1 - k)) *
          (prodFin k (fun j => if j = k then 1 else sl2Weight m j - sl2Weight m k) *
            (1 * prodFin (2 * m + 1 - k) (fun t =>
              if k + (1 + t) = k then 1 else sl2Weight m (k + (1 + t)) - sl2Weight m k))) := by
      ring
    _ = (1 / 2 : ℚ) ^ (2 * m + 1) *
          (prodFin k (fun j => if j = k then 1 else sl2Weight m j - sl2Weight m k) *
            (1 * prodFin (2 * m + 1 - k) (fun t =>
              if k + (1 + t) = k then 1 else sl2Weight m (k + (1 + t)) - sl2Weight m k))) := by
      rw [hpow]

private theorem part2_proof : Part2 := by
  intro m hm
  constructor
  · unfold sl2IntersectionNumber jkPositiveSum kirwanBinomialFormula
    rw [sumFin_mul_left]
    apply sumFin_congr
    intro k hk
    have hk' : k ≤ 2 * m + 1 := by omega
    unfold fixedPointResidue
    rw [tangentEuler_eq m k hk']
    have hpow2 : (2 : ℚ) ^ (2 * m + 1) = 4 * (2 : ℚ) ^ (2 * m - 1) := by
      rw [show 2 * m + 1 = (2 * m - 1) + 2 from by omega, pow_add]
      ring
    have hsign_sq : (-1 : ℚ) ^ (k + 1) * (-1 : ℚ) ^ (k + 1) = 1 := by
      rw [← pow_add, show (k + 1) + (k + 1) = 2 * (k + 1) from by omega]
      exact neg_one_pow_even (k + 1)
    have hden1 : (-1 : ℚ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hden2 : (2 : ℚ) ^ (2 * m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hden3 : (fact k : ℚ) ≠ 0 := fact_cast_ne_zero k
    have hden4 : (fact (2 * m + 1 - k) : ℚ) ≠ 0 := fact_cast_ne_zero (2 * m + 1 - k)
    rw [hpow2, ← mul_div_assoc]
    have hLden : (-1 : ℚ) ^ (k + 1) * (4 * (2 : ℚ) ^ (2 * m - 1)) * (fact k : ℚ) *
        (fact (2 * m + 1 - k) : ℚ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hden1 (mul_ne_zero (by norm_num) hden2)) hden3) hden4
    have hRden : (2 : ℚ) ^ (2 * m - 1) * (fact k : ℚ) * (fact (2 * m + 1 - k) : ℚ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hden2 hden3) hden4
    rw [div_eq_div_iff hLden hRden]
    calc
      4 * (sl2Weight m k) ^ (2 * m - 2) *
          ((2 : ℚ) ^ (2 * m - 1) * (fact k : ℚ) * (fact (2 * m + 1 - k) : ℚ))
          = 4 * (sl2Weight m k) ^ (2 * m - 2) *
            ((2 : ℚ) ^ (2 * m - 1) * (fact k : ℚ) * (fact (2 * m + 1 - k) : ℚ)) *
            ((-1 : ℚ) ^ (k + 1) * (-1 : ℚ) ^ (k + 1)) := by
        rw [hsign_sq, mul_one]
      _ = (-1 : ℚ) ^ (k + 1) * (sl2Weight m k) ^ (2 * m - 2) *
            ((-1 : ℚ) ^ (k + 1) * (4 * (2 : ℚ) ^ (2 * m - 1)) * (fact k : ℚ) *
              (fact (2 * m + 1 - k) : ℚ)) := by ring
  · unfold psl2IntersectionNumber sl2IntersectionNumber jkPositiveSum
    rw [sumFin_mul_left, sumFin_mul_left]
    apply sumFin_congr
    intro k hk
    have hk' : k ≤ 2 * m + 1 := by omega
    rw [psl2_den_eq m k hk']
    unfold fixedPointResidue
    have hnum : (sl2Weight m k / 2) ^ (2 * m - 2) =
        (1 / 2 : ℚ) ^ (2 * m - 2) * (sl2Weight m k) ^ (2 * m - 2) := by
      rw [show sl2Weight m k / 2 = (1 / 2 : ℚ) * sl2Weight m k from by ring, mul_pow]
    have hpow : (1 / 2 : ℚ) ^ (2 * m + 1) = (1 / 2 : ℚ) ^ (2 * m - 2) * (1 / 8 : ℚ) := by
      rw [show 2 * m + 1 = (2 * m - 2) + 3 from by omega, pow_add]
      norm_num
    have hne1 : (1 / 2 : ℚ) ^ (2 * m - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hne2 : tangentEuler m k ≠ 0 := tangentEuler_ne_zero m k hk'
    have hLden : (1 / 2 : ℚ) ^ (2 * m - 2) * (1 / 8 : ℚ) * tangentEuler m k ≠ 0 :=
      mul_ne_zero (mul_ne_zero hne1 (by norm_num)) hne2
    rw [hnum, hpow, ← mul_div_assoc (1 / 2 : ℚ), ← mul_div_assoc (4 : ℚ), div_eq_div_iff hLden hne2]
    ring

/-! ### Section 4: `Part3` and `Part4` (Explicit evaluations for `n = 3, 5, 7, 9`) -/

private theorem part3_proof : Part3 := by
  have h0 : fixedPointResidue 2 0 = -(5 / 768 : ℚ) := by
    unfold fixedPointResidue
    rw [tangentEuler_eq 2 0 (by omega)]
    simp only [sl2Weight, fact]
    norm_num
  have h1 : fixedPointResidue 2 1 = (9 / 768 : ℚ) := by
    unfold fixedPointResidue
    rw [tangentEuler_eq 2 1 (by omega)]
    simp only [sl2Weight, fact]
    norm_num
  have h2 : fixedPointResidue 2 2 = -(2 / 768 : ℚ) := by
    unfold fixedPointResidue
    rw [tangentEuler_eq 2 2 (by omega)]
    simp only [sl2Weight, fact]
    norm_num
  have hval : sl2IntersectionNumber 2 = (1 / 96 : ℚ) := by
    unfold sl2IntersectionNumber jkPositiveSum
    simp only [sumFin]
    rw [h0, h1, h2]
    norm_num
  refine ⟨h0, h1, h2, hval, ?_, ?_⟩
  · rw [hval]
    unfold weightedProjSelfIntersection
    norm_num
  · rw [hval]
    norm_num

private theorem part4_proof : Part4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(part2_proof 1 (by omega)).1]
    unfold kirwanBinomialFormula
    simp only [sumFin, sl2Weight, fact]
    norm_num
  · rw [(part2_proof 3 (by omega)).1]
    unfold kirwanBinomialFormula
    simp only [sumFin, sl2Weight, fact]
    norm_num
  · rw [(part2_proof 4 (by omega)).1]
    unfold kirwanBinomialFormula
    simp only [sumFin, sl2Weight, fact]
    norm_num

end OMA.P_mo_373692

theorem OMA.solution : type_of% @OMA.S_mo_373692.main :=
  ⟨OMA.P_mo_373692.part1_proof,
   OMA.P_mo_373692.part2_proof,
   OMA.P_mo_373692.part3_proof,
   OMA.P_mo_373692.part4_proof⟩
