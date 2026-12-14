import OMAReductions.R_oeis_a386885_R1_H3_R1
import Mathlib

open OMA.S_oeis_a386885

private def nextSlope (u v : ℤ) : ℤ := if u % 2 = 0 then -(v / 2) else 3 * v

private theorem step_affine (u v q : ℤ) (hv : v % 2 = 0) :
    step (u + v * q) = step u + nextSlope u v * q := by
  have hv' : 2 * (v / 2) = v := by omega
  have hvq : v * q = 2 * ((v / 2) * q) := by rw [← mul_assoc, hv']
  have hmod : (u + v * q) % 2 = u % 2 := by rw [hvq]; omega
  have hdiv : (u + v * q) / 2 = u / 2 + (v / 2) * q := by rw [hvq]; omega
  by_cases hu : u % 2 = 0
  · simp only [step, hmod, hu, if_pos, hdiv, nextSlope]
    ring
  · simp only [step, hmod, hu, if_false, nextSlope]
    ring

private structure AffineState where
  offset : ℤ
  slope : ℤ
  valid : Bool

private def affineRun (r : ℤ) : ℕ → AffineState
  | 0 => ⟨r, 8192, true⟩
  | k + 1 =>
    let s := affineRun r k
    ⟨step s.offset, nextSlope s.offset s.slope, s.valid && decide (s.slope % 2 = 0)⟩

private theorem affineRun_sound (r q : ℤ) (k : ℕ) (hv : (affineRun r k).valid = true) :
    step^[k] (r + 8192 * q) = (affineRun r k).offset + (affineRun r k).slope * q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs := hv
    simp only [affineRun, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [Function.iterate_succ_apply', ih hs.1]
    exact step_affine _ _ _ hs.2

-- The endpoints q = 0 and q = -1 control the two rays of integer quotients.
private theorem descend (r u v q : ℤ)
    (hv₁ : -8192 ≤ v) (hv₂ : v ≤ 8192)
    (hu₁ : -r < u) (hu₂ : u < r)
    (hw₁ : r - 8192 < u - v) (hw₂ : u - v < 8192 - r) :
    (u + v * q).natAbs < (r + 8192 * q).natAbs := by
  apply (Nat.cast_lt (α := ℤ)).mp
  simp only [Int.natCast_natAbs]
  by_cases hq : 0 ≤ q
  · rw [abs_of_nonneg (show 0 ≤ r + 8192 * q by omega)]
    apply abs_lt.mpr
    constructor
    · have h := mul_nonneg (show 0 ≤ v + 8192 by omega) hq
      nlinarith only [h, hu₁]
    · have h := mul_nonneg (show 0 ≤ 8192 - v by omega) hq
      nlinarith only [h, hu₂]
  · have ht : 0 ≤ -q - 1 := by omega
    rw [abs_of_neg (show r + 8192 * q < 0 by omega)]
    apply abs_lt.mpr
    constructor
    · have h := mul_nonneg (show 0 ≤ 8192 - v by omega) ht
      nlinarith only [h, hw₁]
    · have h := mul_nonneg (show 0 ≤ v + 8192 by omega) ht
      nlinarith only [h, hw₂]

private def settles (r : ℤ) (k : ℕ) : Bool :=
  let s := affineRun r k
  s.valid && decide (-8192 ≤ s.slope ∧ s.slope ≤ 8192 ∧
    -r < s.offset ∧ s.offset < r ∧
    r - 8192 < s.offset - s.slope ∧ s.offset - s.slope < 8192 - r)

private def residues : List ℤ := [
  47, 79, 111, 143, 175, 207, 271, 303, 335, 367, 399, 431,
  463, 527, 591, 655, 687, 719, 783, 815, 847, 879, 911, 943,
  975, 1103, 1135, 1167, 1199, 1231, 1295, 1359, 1423, 1455, 1487, 1519,
  1615, 1647, 1679, 1711, 1743, 1839, 1871, 1935, 1967, 1999, 2127, 2159,
  2191, 2223, 2255, 2319, 2351, 2383, 2415, 2447, 2479, 2511, 2575, 2639,
  2671, 2703, 2735, 2767, 2831, 2863, 2895, 2959, 2991, 3023, 3119, 3151,
  3183, 3215, 3247, 3279, 3343, 3407, 3471, 3503, 3535, 3663, 3727, 3759,
  3791, 3887, 3919, 3983, 4015, 4047, 4143, 4175, 4207, 4239, 4271, 4303,
  4367, 4431, 4463, 4495, 4527, 4559, 4591, 4655, 4687, 4719, 4751, 4783,
  4815, 4879, 4911, 4943, 5007, 5039, 5071, 5199, 5231, 5263, 5295, 5327,
  5359, 5391, 5423, 5455, 5519, 5551, 5583, 5615, 5647, 5711, 5775, 5807,
  5839, 5935, 5967, 6031, 6063, 6095, 6127, 6191, 6223, 6255, 6287, 6319,
  6351, 6415, 6447, 6479, 6543, 6575, 6607, 6671, 6735, 6767, 6799, 6831,
  6863, 6959, 6991, 7055, 7087, 7119, 7183, 7247, 7279, 7311, 7343, 7375,
  7439, 7503, 7535, 7567, 7599, 7631, 7663, 7759, 7823, 7855, 7887, 7951,
  7983, 8015, 8079, 8111, 8143
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked :
    residues.all (fun r => (List.range 22).any (settles r)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a386885_R1_H3_R1.H1 := by
  intro x _ hmem
  let r := x % 8192
  let q := x / 8192
  have hlisted : r ∈ residues := hmem
  obtain ⟨k, -, hk⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked r hlisted)
  simp only [settles, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨hvalid, hv₁, hv₂, hu₁, hu₂, hw₁, hw₂⟩ := hk
  have hx : x = r + 8192 * q := (Int.emod_add_mul_ediv x 8192).symm
  refine ⟨k, ?_⟩
  rw [hx, affineRun_sound r q k hvalid]
  exact descend r _ _ q hv₁ hv₂ hu₁ hu₂ hw₁ hw₂
