import OMAReductions.R_oeis_a066023_R3_H1_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a066023_R3_H1_R1_H1_R1_H1_R1

set_option maxHeartbeats 0 in
private theorem unit_spacing (x : ℤ) (i j : Fin 7) (hij : i < j) :
    ∃ P Q : ℤ, P * (1 + x + x^2 + x^3 + x^4 + x^5 + x^6) + Q * (((fun (i : Fin 7) (x : ℤ) => match i.val with
      | 0 => 0
      | 1 => 1
      | 2 => 1+x
      | 3 => 1+x+x^2
      | 4 => 1+x+x^2+x^3
      | 5 => 1+x+x^2+x^3+x^4
      | _ => 1+x+x^2+x^3+x^4+x^5) i x) - ((fun (i : Fin 7) (x : ℤ) => match i.val with
      | 0 => 0
      | 1 => 1
      | 2 => 1+x
      | 3 => 1+x+x^2
      | 4 => 1+x+x^2+x^3
      | 5 => 1+x+x^2+x^3+x^4
      | _ => 1+x+x^2+x^3+x^4+x^5) j x)) = 1 := by
  fin_cases i <;> fin_cases j <;> try (exfalso; exact (by decide : ¬ _ ) hij)
  · refine ⟨0, (-1), ?_⟩
    change (0) * ((1) + x + x^2 + x^3 + x^4 + x^5 + x^6) + ((-1)) * ((0) - ((1))) = 1
    ring
  · refine ⟨(1), x + x^3 + x^5, ?_⟩
    change ((1)) * ((1) + x + x^2 + x^3 + x^4 + x^5 + x^6) + (x + x^3 + x^5) * ((0) - ((1) + x)) = 1
    ring
  · refine ⟨(1), x + x^4, ?_⟩
    change ((1)) * ((1) + x + x^2 + x^3 + x^4 + x^5 + x^6) + (x + x^4) * ((0) - ((1) + x + x^2)) = 1
    ring
  · refine ⟨(-1) * x, (-1) + (-1) * x^4, ?_⟩
    change ((-1) * x) * ((1) + x + x^2 + x^3 + x^4 + x^5 + x^6) + ((-1) + (-1) * x^4) * ((0) - ((1) + x + x^2 + x^3)) = 1
    ring
  · refine ⟨(-1) * x + (-1) * x^3, (-1) + (-1) * x^3 + (-1) * x^5, ?_⟩
    change ((-1) * x + (-1) * x^3) * ((1) + x + x^2 + x^3 + x^4 + x^5 + x^6) + ((-1) + (-1) * x^3 + (-1) * x^5) * ((0) - ((1) + x + x^2 + x^3 + x^4)) = 1
    ring
  · refine ⟨(1), x, ?_⟩
    change ((1)) * ((1) + x + x^2 + x^3 + x^4 + x^5 + x^6) + (x) * ((0) - ((1) + x + x^2 + x^3 + x^4 + x^5)) = 1
    ring
  · refine ⟨(1), (1) + x + x^2 + x^3 + x^4 + x^5, ?_⟩
    change ((1)) * ((1) + x + x^2 + x^3 + x^4 + x^5 + x^6) + ((1) + x + x^2 + x^3 + x^4 + x^5) * (((1)) - ((1) + x)) = 1
    ring
  · refine ⟨(1), (1) + x^2 + x^4, ?_⟩
    change ((1)) * ((1) + x + x^2 + x^3 + x^4 + x^5 + x^6) + ((1) + x^2 + x^4) * (((1)) - ((1) + x + x^2)) = 1
    ring
  · refine ⟨(1), (1) + x^3, ?_⟩
    change ((1)) * ((1) + x + x^2 + x^3 + x^4 + x^5 + x^6) + ((1) + x^3) * (((1)) - ((1) + x + x^2 + x^3)) = 1
    ring
  · refine ⟨(1) + x^2 + x^3, (1) + x + x^2 + x^4 + x^5, ?_⟩
    change ((1) + x^2 + x^3) * ((1) + x + x^2 + x^3 + x^4 + x^5 + x^6) + ((1) + x + x^2 + x^4 + x^5) * (((1)) - ((1) + x + x^2 + x^3 + x^4)) = 1
    ring
  · refine ⟨(1) + x^2 + x^4, (1) + x + x^3 + x^5, ?_⟩
    change ((1) + x^2 + x^4) * ((1) + x + x^2 + x^3 + x^4 + x^5 + x^6) + ((1) + x + x^3 + x^5) * (((1)) - ((1) + x + x^2 + x^3 + x^4 + x^5)) = 1
    ring
  · refine ⟨(1) + (-1) * x, (-1) * x^5, ?_⟩
    change ((1) + (-1) * x) * ((1) + x + x^2 + x^3 + x^4 + x^5 + x^6) + ((-1) * x^5) * (((1) + x) - ((1) + x + x^2)) = 1
    ring
  · refine ⟨(1) + (-1) * x + (-1) * x^2, (-1) + (-1) * x^2 + (-1) * x^4 + (-1) * x^5, ?_⟩
    change ((1) + (-1) * x + (-1) * x^2) * ((1) + x + x^2 + x^3 + x^4 + x^5 + x^6) + ((-1) + (-1) * x^2 + (-1) * x^4 + (-1) * x^5) * (((1) + x) - ((1) + x + x^2 + x^3)) = 1
    ring
  · refine ⟨(1) + (-1) * x + (-1) * x^2 + (-1) * x^3, (-1) + (-1) * x + (-1) * x^3 + (-1) * x^4 + (-1) * x^5, ?_⟩
    change ((1) + (-1) * x + (-1) * x^2 + (-1) * x^3) * ((1) + x + x^2 + x^3 + x^4 + x^5 + x^6) + ((-1) + (-1) * x + (-1) * x^3 + (-1) * x^4 + (-1) * x^5) * (((1) + x) - ((1) + x + x^2 + x^3 + x^4)) = 1
    ring
  · refine ⟨(1) + (-1) * x + (-1) * x^4, (-1) * x^2 + (-1) * x^5, ?_⟩
    change ((1) + (-1) * x + (-1) * x^4) * ((1) + x + x^2 + x^3 + x^4 + x^5 + x^6) + ((-1) * x^2 + (-1) * x^5) * (((1) + x) - ((1) + x + x^2 + x^3 + x^4 + x^5)) = 1
    ring
  · refine ⟨(1) + (-1) * x, (-1) * x^4, ?_⟩
    change ((1) + (-1) * x) * ((1) + x + x^2 + x^3 + x^4 + x^5 + x^6) + ((-1) * x^4) * (((1) + x + x^2) - ((1) + x + x^2 + x^3)) = 1
    ring
  · refine ⟨(1) + (-1) * x + x^3, (1) + x^2 + x^5, ?_⟩
    change ((1) + (-1) * x + x^3) * ((1) + x + x^2 + x^3 + x^4 + x^5 + x^6) + ((1) + x^2 + x^5) * (((1) + x + x^2) - ((1) + x + x^2 + x^3 + x^4)) = 1
    ring
  · refine ⟨(1) + (-1) * x + x^4, x + x^5, ?_⟩
    change ((1) + (-1) * x + x^4) * ((1) + x + x^2 + x^3 + x^4 + x^5 + x^6) + (x + x^5) * (((1) + x + x^2) - ((1) + x + x^2 + x^3 + x^4 + x^5)) = 1
    ring
  · refine ⟨(1) + (-1) * x, (-1) * x^3, ?_⟩
    change ((1) + (-1) * x) * ((1) + x + x^2 + x^3 + x^4 + x^5 + x^6) + ((-1) * x^3) * (((1) + x + x^2 + x^3) - ((1) + x + x^2 + x^3 + x^4)) = 1
    ring
  · refine ⟨(1) + (-1) * x + (-1) * x^4, (-1) + (-1) * x^2 + (-1) * x^3 + (-1) * x^5, ?_⟩
    change ((1) + (-1) * x + (-1) * x^4) * ((1) + x + x^2 + x^3 + x^4 + x^5 + x^6) + ((-1) + (-1) * x^2 + (-1) * x^3 + (-1) * x^5) * (((1) + x + x^2 + x^3) - ((1) + x + x^2 + x^3 + x^4 + x^5)) = 1
    ring
  · refine ⟨(1) + (-1) * x, (-1) * x^2, ?_⟩
    change ((1) + (-1) * x) * ((1) + x + x^2 + x^3 + x^4 + x^5 + x^6) + ((-1) * x^2) * (((1) + x + x^2 + x^3 + x^4) - ((1) + x + x^2 + x^3 + x^4 + x^5)) = 1
    ring

set_option maxHeartbeats 1000000 in
private theorem common_dvd {d A B P Q C : ℤ} (hA : d ∣ A) (hB : d ∣ B)
    (h : P * A + Q * B = C) : d ∣ C := by
  rcases hA with ⟨u, hu⟩
  rcases hB with ⟨v, hv⟩
  refine ⟨P * u + Q * v, ?_⟩
  rw [← h, hu, hv]
  ring

/- Any divisor of the cyclotomic value and a nonzero label spacing is a unit. -/
set_option maxHeartbeats 1000000 in
private theorem spacing_common_dvd {x d : ℤ} {i j : Fin 7} (hij : i ≠ j)
    (hF : d ∣ (1 + x + x^2 + x^3 + x^4 + x^5 + x^6)) (hS : d ∣ ((fun (i : Fin 7) (x : ℤ) => match i.val with
      | 0 => 0
      | 1 => 1
      | 2 => 1+x
      | 3 => 1+x+x^2
      | 4 => 1+x+x^2+x^3
      | 5 => 1+x+x^2+x^3+x^4
      | _ => 1+x+x^2+x^3+x^4+x^5) i x) - ((fun (i : Fin 7) (x : ℤ) => match i.val with
      | 0 => 0
      | 1 => 1
      | 2 => 1+x
      | 3 => 1+x+x^2
      | 4 => 1+x+x^2+x^3
      | 5 => 1+x+x^2+x^3+x^4
      | _ => 1+x+x^2+x^3+x^4+x^5) j x)) : d ∣ 1 := by
  rcases lt_or_gt_of_ne hij with h | h
  · obtain ⟨P, Q, hPQ⟩ := unit_spacing x i j h
    exact common_dvd hF hS hPQ
  · have hS' : d ∣ ((fun (i : Fin 7) (x : ℤ) => match i.val with
      | 0 => 0
      | 1 => 1
      | 2 => 1+x
      | 3 => 1+x+x^2
      | 4 => 1+x+x^2+x^3
      | 5 => 1+x+x^2+x^3+x^4
      | _ => 1+x+x^2+x^3+x^4+x^5) j x) - ((fun (i : Fin 7) (x : ℤ) => match i.val with
      | 0 => 0
      | 1 => 1
      | 2 => 1+x
      | 3 => 1+x+x^2
      | 4 => 1+x+x^2+x^3
      | 5 => 1+x+x^2+x^3+x^4
      | _ => 1+x+x^2+x^3+x^4+x^5) i x) := by
      rw [← neg_sub]
      exact dvd_neg.mpr hS
    obtain ⟨P, Q, hPQ⟩ := unit_spacing x j i h
    exact common_dvd hF hS' hPQ

set_option maxHeartbeats 1000000 in
private lemma approximation_bound {n u v : ℚ} (hn : 8 ≤ n) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : n^4-n^3+n^2-n+1 ≤ v)
    (hvSq : v^2 = (n^4-n^3+n^2-n+1)^2 +
       4*u*n*(n^6-n^5+n^4-n^3+n^2-n+1)) :
    |v - (n^4+(2*u-1)*n^3+(1-2*u^2)*n^2+(1-2*u)*n-1)| < 4*n := by
  let y := n^4+(2*u-1)*n^3+(1-2*u^2)*n^2+(1-2*u)*n-1
  change |v - y| < 4*n
  have hn0 : 0 < n := by linarith
  have hu2 : u^2 ≤ 1 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')]
  have hu3 : u^3 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu')]
  have hu4 : u^4 ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ u^3 by positivity) (sub_nonneg.mpr hu')]
  let b5 := 8*u^3-4*u^2+4*u-4
  let b4 := -4*u^4+12*u^2-12*u+8
  let b3 := -8*u^3+4*u^2+12*u-8
  let b2 := -8*u^2+4
  have hb5 : |b5| ≤ 4 := by
    apply abs_le.mpr
    have h1 : 0 ≤ 2*u^2-u+1 := by nlinarith [sq_nonneg (u-1/4)]
    have h2 : 0 ≤ 2*u^2+u+2 := by positivity
    constructor <;> dsimp [b5]
    · nlinarith [mul_nonneg hu h1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu') h2]
  have hb4 : |b4| ≤ 8 := by
    apply abs_le.mpr
    have h1 : u*(1-u) ≤ 1/4 := by nlinarith [sq_nonneg (u-1/2)]
    constructor <;> dsimp [b4]
    · nlinarith
    · nlinarith [mul_nonneg hu (sub_nonneg.mpr hu'), show 0 ≤ u^4 by positivity]
  have hb3 : |b3| ≤ 16 := by
    apply abs_le.mpr
    constructor <;> dsimp [b3] <;> linarith only [hu, hu', hu2, hu3, sq_nonneg u,
      show 0 ≤ u^3 by positivity]
  have hb2 : |b2| ≤ 4 := by
    apply abs_le.mpr
    constructor <;> dsimp [b2] <;> linarith only [hu2, sq_nonneg u]
  have heq : v^2 - y^2 = b5*n^5 + b4*n^4 + b3*n^3 + b2*n^2 := by
    rw [hvSq]
    dsimp [y, b5, b4, b3, b2]
    ring
  have herr : |v^2-y^2| ≤ 4*n^5+8*n^4+16*n^3+4*n^2 := by
    rw [heq]
    have hb5' := mul_le_mul_of_nonneg_right hb5 (show 0 ≤ n^5 by positivity)
    have hb4' := mul_le_mul_of_nonneg_right hb4 (show 0 ≤ n^4 by positivity)
    have hb3' := mul_le_mul_of_nonneg_right hb3 (show 0 ≤ n^3 by positivity)
    have hb2' := mul_le_mul_of_nonneg_right hb2 (show 0 ≤ n^2 by positivity)
    have h := abs_add_le (b5*n^5+b4*n^4+b3*n^3) (b2*n^2)
    have h' := abs_add_le (b5*n^5+b4*n^4) (b3*n^3)
    have h'' := abs_add_le (b5*n^5) (b4*n^4)
    simp only [abs_mul, abs_of_nonneg (show 0 ≤ n^5 by positivity),
      abs_of_nonneg (show 0 ≤ n^4 by positivity), abs_of_nonneg (show 0 ≤ n^3 by positivity),
      abs_of_nonneg (show 0 ≤ n^2 by positivity)] at h h' h''
    linarith
  have hn3 : 8*n^3 ≤ n^4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ n^3 by positivity)]
  have hn4 : 8*n^4 ≤ n^5 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ n^4 by positivity)]
  have hn2 : 4*n^2 ≤ n^4 := by
    nlinarith [mul_nonneg (show 0 ≤ n^2-4 by nlinarith) (sq_nonneg n)]
  have hsmall : |v^2-y^2| < 6*n^5 := by linarith only [herr, hn3, hn4, hn2, show 0 < n^4 by positivity]
  have hsum : 3/2*n^4 < v+y := by
    have hbase : 2*n^4-2*n^3-2*n ≤ v+y := by
      dsimp [y]
      nlinarith [mul_nonneg hu (show 0 ≤ n^3 by positivity),
        mul_nonneg (sub_nonneg.mpr hu2) (sq_nonneg n), mul_nonneg (sub_nonneg.mpr hu') hn0.le]
    have hl : 8*n < n^4 := by
      nlinarith [mul_pos (show 0 < n^3-8 by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg n)]) hn0]
    linarith
  have hsum0 : 0 ≤ v+y := by linarith [show 0 < n^4 by positivity]
  have hfactor : |v-y| * (v+y) = |v^2-y^2| := by
    rw [← abs_of_nonneg hsum0, ← abs_mul]
    congr 1
    ring
  by_contra! hlarge
  have h := mul_le_mul_of_nonneg_right hlarge hsum0
  have h' := mul_lt_mul_of_pos_left hsum (show 0 < 4*n by positivity)
  nlinarith [hfactor]

set_option maxHeartbeats 1000000 in
private theorem finite_witness_to_root {n t d : ℤ} (i : Fin 7)
    (hF : d ∣ (1 + (-n) + (-n)^2 + (-n)^3 + (-n)^4 + (-n)^5 + (-n)^6)) (hw : d ∣ ((fun i : Fin 7 => match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1) i)) : d ∣ t-((fun (i : Fin 7) (x : ℤ) => match i.val with
      | 0 => 0
      | 1 => 1
      | 2 => 1+x
      | 3 => 1+x+x^2
      | 4 => 1+x+x^2+x^3
      | 5 => 1+x+x^2+x^3+x^4
      | _ => 1+x+x^2+x^3+x^4+x^5) i (-n)) := by
  have hn : IsCoprime d n := by
    obtain ⟨a, ha⟩ := hF
    refine ⟨a, -(n^5-n^4+n^3-n^2+n-1), ?_⟩
    rw [mul_comm a d, ← ha]
    ring
  fin_cases i
  · change d ∣ t-0
    simpa only [sub_zero] using (show d ∣ t from hw)
  · exact hw
  · change d ∣ t-(1 + -n)
    change d ∣ t+n-1 at hw
    rw [show t-(1 + -n) = t+n-1 by ring]
    exact hw
  · change d ∣ t-(1 + -n + (-n)^2)
    change d ∣ n^2-n+1-t at hw
    rw [show t-(1 + -n + (-n)^2) = -(n^2-n+1-t) by ring]
    exact dvd_neg.mpr hw
  · change d ∣ t-(1 + -n + (-n)^2 + (-n)^3)
    change d ∣ n^3-n^2+n-1+t at hw
    rw [show t-(1 + -n + (-n)^2 + (-n)^3) = n^3-n^2+n-1+t by ring]
    exact hw
  · apply (hn.pow_right (n := 2)).dvd_of_dvd_mul_left
    change d ∣ n^2*t-n+1 at hw
    change d ∣ n^2*(t-(1 + -n + (-n)^2 + (-n)^3 + (-n)^4))
    rw [show n^2*(t-(1 + -n + (-n)^2 + (-n)^3 + (-n)^4)) =
          (n^2*t-n+1)-(1 + (-n) + (-n)^2 + (-n)^3 + (-n)^4 + (-n)^5 + (-n)^6) by ring]
    exact dvd_sub hw hF
  · apply hn.dvd_of_dvd_mul_left
    change d ∣ n*t-1 at hw
    change d ∣ n*(t-(1 + -n + (-n)^2 + (-n)^3 + (-n)^4 + (-n)^5))
    rw [show n*(t-(1 + -n + (-n)^2 + (-n)^3 + (-n)^4 + (-n)^5)) =
          (n*t-1)+(1 + (-n) + (-n)^2 + (-n)^3 + (-n)^4 + (-n)^5 + (-n)^6) by ring]
    exact dvd_add hw hF

set_option maxHeartbeats 1000000 in
private theorem block_coprime_to_other_witness {n t d : ℤ} {i j : Fin 7}
    (hij : i ≠ j) (hF : d ∣ (1 + (-n) + (-n)^2 + (-n)^3 + (-n)^4 + (-n)^5 + (-n)^6)) (hi : d ∣ ((fun i : Fin 7 => match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1) i)) :
    IsCoprime d (((fun i : Fin 7 => match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1) j)) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  let g := Int.gcd d (((fun i : Fin 7 => match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1) j))
  have hgd : (g : ℤ) ∣ d := Int.gcd_dvd_left _ _
  have hgF := hgd.trans hF
  have hgi := finite_witness_to_root i hgF (hgd.trans hi)
  have hgj := finite_witness_to_root j hgF (Int.gcd_dvd_right _ _)
  have hS : (g : ℤ) ∣ ((fun (i : Fin 7) (x : ℤ) => match i.val with
      | 0 => 0
      | 1 => 1
      | 2 => 1+x
      | 3 => 1+x+x^2
      | 4 => 1+x+x^2+x^3
      | 5 => 1+x+x^2+x^3+x^4
      | _ => 1+x+x^2+x^3+x^4+x^5) i (-n))-((fun (i : Fin 7) (x : ℤ) => match i.val with
      | 0 => 0
      | 1 => 1
      | 2 => 1+x
      | 3 => 1+x+x^2
      | 4 => 1+x+x^2+x^3
      | 5 => 1+x+x^2+x^3+x^4
      | _ => 1+x+x^2+x^3+x^4+x^5) j (-n)) := by
    rw [show ((fun (i : Fin 7) (x : ℤ) => match i.val with
      | 0 => 0
      | 1 => 1
      | 2 => 1+x
      | 3 => 1+x+x^2
      | 4 => 1+x+x^2+x^3
      | 5 => 1+x+x^2+x^3+x^4
      | _ => 1+x+x^2+x^3+x^4+x^5) i (-n))-((fun (i : Fin 7) (x : ℤ) => match i.val with
      | 0 => 0
      | 1 => 1
      | 2 => 1+x
      | 3 => 1+x+x^2
      | 4 => 1+x+x^2+x^3
      | 5 => 1+x+x^2+x^3+x^4
      | _ => 1+x+x^2+x^3+x^4+x^5) j (-n)) = (t-((fun (i : Fin 7) (x : ℤ) => match i.val with
      | 0 => 0
      | 1 => 1
      | 2 => 1+x
      | 3 => 1+x+x^2
      | 4 => 1+x+x^2+x^3
      | 5 => 1+x+x^2+x^3+x^4
      | _ => 1+x+x^2+x^3+x^4+x^5) j (-n)))-(t-((fun (i : Fin 7) (x : ℤ) => match i.val with
      | 0 => 0
      | 1 => 1
      | 2 => 1+x
      | 3 => 1+x+x^2
      | 4 => 1+x+x^2+x^3
      | 5 => 1+x+x^2+x^3+x^4
      | _ => 1+x+x^2+x^3+x^4+x^5) i (-n))) by ring]
    exact dvd_sub hgj hgi
  have hg := spacing_common_dvd hij hgF hS
  exact Nat.dvd_one.mp (by exact_mod_cast hg : g ∣ 1)

/- The square approximation has a second exact carry, obtained from the
constant coefficient after the squared trace is divided by 4n². -/
set_option maxHeartbeats 1000000 in
private theorem residual_second_carry {n t d a z : ℤ} (hn : n≠0)
    (hD : d∣(n^6-n^5+n^4-n^3+n^2-n+1))
    (hProd : d*(t+n^3-n^2+n-1)*(n*t-1)=a*(n^6-n^5+n^4-n^3+n^2-n+1))
    (hZ : d*t+a-d=n*z) :
    let b := d*(z-a*n)+a^2
    n∣d^2-2*a^2+b ∧ d∣b-a^2 ∧
      d^2*t=a*d*n^2+(b-a^2)*n+d*(d-a) := by
  intro b
  let v := n^4-n^3+n^2-n+1+2*(n*t-1)
  let Y := d^2*n^4+(2*a*d-d^2)*n^3+(d^2-2*a^2)*n^2+(d^2-2*a*d)*n-d^2
  let U := 2*a^3*d-a^2*d^2+a*d^3-d^4
  let V := -a^4+3*a^2*d^2-3*a*d^3+2*d^4
  let W := -2*a^3*d+a^2*d^2+3*a*d^3-2*d^4
  have hInter : d^2*v=Y+2*n^2*b := by
    dsimp [v,Y,b]
    linear_combination 2*d*n*hZ
  have hSq : d^4*v^2=d^4*(n^4-n^3+n^2-n+1)^2+4*a*d^3*n*(n^6-n^5+n^4-n^3+n^2-n+1) := by
    unfold v at *
    linear_combination 4*d^3*n*hProd
  have hInterSq := congrArg (fun y : ℤ => y^2) hInter
  have hCancel : 4*n^2≠0 := mul_ne_zero (by decide) (pow_ne_zero _ hn)
  have hPoly : b*Y+b^2*n^2=U*n^3+V*n^2+W*n+d^2*(d^2-2*a^2) := by
    apply mul_left_cancel₀ hCancel
    unfold U V W
    unfold Y at hInterSq ⊢
    linear_combination hSq-hInterSq
  have hScaled : n∣d^2*(d^2-2*a^2+b) := by
    refine ⟨b*(d^2*n^3+(2*a*d-d^2)*n^2+(d^2-2*a^2)*n+(d^2-2*a*d))
      +b^2*n-U*n^2-V*n-W,?_⟩
    unfold Y at hPoly
    linear_combination -hPoly
  have hCoprime : IsCoprime n d := by
    obtain ⟨k,hk⟩ := hD
    refine ⟨-(n^5-n^4+n^3-n^2+n-1),k,?_⟩
    linear_combination -hk
  refine ⟨(hCoprime.pow_right (n:=2)).dvd_of_dvd_mul_left hScaled,⟨z-a*n,?_⟩,?_⟩
  · dsimp [b]
    ring
  · dsimp [b]
    linear_combination d*hZ

set_option maxHeartbeats 1000000 in
private theorem carry_phase {n d a b c : ℤ} (hB : d∣b-a^2)
    (hC : c*n=d^2-2*a^2+b) : d∣c*n+b := by
  rw [show c*n+b=d^2+2*(b-a^2) by linear_combination hC]
  exact dvd_add (dvd_pow_self _ (by decide : 2≠0)) (dvd_mul_of_dvd_right hB _)

/- The two small carry integers themselves support the full third block. -/
set_option maxHeartbeats 1000000 in
private theorem carry_norm_dvd {n a b c : ℤ} {d : ℕ} (hD : (d:ℤ)∣(n^6-n^5+n^4-n^3+n^2-n+1))
    (hB : (d:ℤ)∣b-a^2) (hC : c*n=(d:ℤ)^2-2*a^2+b) :
    (d:ℤ)∣(b^6+b^5*c+b^4*c^2+b^3*c^3+b^2*c^4+b*c^5+c^6) := by
  have hPhase := carry_phase hB hC
  have hFz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hD
  have hPz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hPhase
  push_cast at hFz hPz
  have hBz : (b:ZMod d)=-(c:ZMod d)*(n:ZMod d) := by
    linear_combination hPz
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  rw [hBz]
  linear_combination (c:ZMod d)^6*hFz

set_option maxHeartbeats 1000000 in
private theorem carry_window_of_approx {n d b : ℤ} {v y : ℚ} (hn : 0<n) (hd : 0<d)
    (hDiff : (d:ℚ)^2*(v-y)=2*(n:ℚ)^2*b) (hApprox : |v-y|<4*(n:ℚ)) :
    |b| * n<2*d^2 := by
  have hnQ : 0<(n:ℚ) := by exact_mod_cast hn
  have hdQ : 0<(d:ℚ)^2 := pow_pos (by exact_mod_cast hd) 2
  have h := mul_lt_mul_of_pos_left hApprox hdQ
  rw [←abs_of_pos hdQ,←abs_mul,hDiff,abs_mul,abs_of_nonneg (by positivity : 0≤2*(n:ℚ)^2)] at h
  have hN : 0≤2*(n:ℚ) := by positivity
  have hCut : |(b:ℚ)| * (n:ℚ) < 2*(d:ℚ)^2 := by
    apply lt_of_mul_lt_mul_left (a:=2*(n:ℚ)) _ hN
    rw [abs_of_pos hdQ] at h
    nlinarith only [h]
  exact_mod_cast hCut

set_option maxHeartbeats 1000000 in
private theorem carries_nonzero {n d a b c : ℤ} (hd : 2≤d) (hCo : IsCoprime d a)
    (hB : d∣b-a^2) (hC : c*n=d^2-2*a^2+b) : b≠0 ∧ c≠0 := by
  have bad (h : d∣a^2) : False := by
    have hu := (hCo.pow_right (n:=2)).isUnit_of_dvd h
    have hm := Int.isUnit_iff.mp hu
    omega
  constructor
  · intro hb
    rw [hb,zero_sub] at hB
    exact bad (dvd_neg.mp hB)
  · intro hc
    rw [hc,zero_mul] at hC
    have h := dvd_add hB (dvd_pow_self d (by decide : 2≠0))
    rw [show b-a^2+d^2=a^2 by linear_combination -hC] at h
    exact bad h

set_option maxHeartbeats 1000000 in
private theorem mixed_norm_ne_zero {b c : ℤ} (hb : b≠0) : (b^6+b^5*c+b^4*c^2+b^3*c^3+b^2*c^4+b*c^5+c^6)≠0 := by
  intro h
  have hSame : b^7=c^7 := by
    linear_combination (b-c)*h
  have hbc : b=c := (Odd.pow_injective (by decide : Odd 7)) hSame
  rw [←hbc,show (b^6+b^5*b+b^4*b^2+b^3*b^3+b^2*b^4+b*b^5+b^6)=7*b^6 by ring] at h
  exact mul_ne_zero (by decide : (7:ℤ)≠0) (pow_ne_zero 6 hb) h

set_option maxHeartbeats 1000000 in
private theorem mixed_abs_lt {x y R : ℤ} (hx : |x|<R) (hy : |y|<R) :
    |(x^6+x^5*y+x^4*y^2+x^3*y^3+x^2*y^4+x*y^5+y^6)|<7*R^6 := by
  have hxL := hx.le
  have hyL := hy.le
  have hR : 0≤R := (abs_nonneg x).trans hxL
  have hTri : |(x^6+x^5*y+x^4*y^2+x^3*y^3+x^2*y^4+x*y^5+y^6)|≤
      |x^6|+(|x^5*y|+|x^4*y^2|+|x^3*y^3|+|x^2*y^4|+|x*y^5|+|y^6|) := by
    have h1 := abs_add_le (x^6+x^5*y+x^4*y^2+x^3*y^3+x^2*y^4+x*y^5) (y^6)
    have h2 := abs_add_le (x^6+x^5*y+x^4*y^2+x^3*y^3+x^2*y^4) (x*y^5)
    have h3 := abs_add_le (x^6+x^5*y+x^4*y^2+x^3*y^3) (x^2*y^4)
    have h4 := abs_add_le (x^6+x^5*y+x^4*y^2) (x^3*y^3)
    have h5 := abs_add_le (x^6+x^5*y) (x^4*y^2)
    have h6 := abs_add_le (x^6) (x^5*y)
    linarith only [h1,h2,h3,h4,h5,h6]
  simp only [abs_mul,abs_pow] at hTri
  have hX : |x|^6<R^6 := pow_lt_pow_left₀ hx (abs_nonneg x) (by decide)
  have hRest : |x| ^ 5 * |y| + |x| ^ 4 * |y| ^ 2 + |x| ^ 3 * |y| ^ 3 +
      |x| ^ 2 * |y| ^ 4 + |x| * |y| ^ 5 + |y| ^ 6 ≤
      R^5*R+R^4*R^2+R^3*R^3+R^2*R^4+R*R^5+R^6 := by
    gcongr
  nlinarith only [hTri,hX,hRest]

set_option maxHeartbeats 1000000 in
private theorem dvd_int_abs {a x : ℤ} (h : a∣x) : a∣|x| := by
  by_cases hx : 0≤x
  · rwa [abs_of_nonneg hx]
  · rw [abs_of_neg (lt_of_not_ge hx)]
    exact dvd_neg.mpr h

/- The second carry alone eliminates the height interval from d² upward. -/
set_option maxHeartbeats 1000000 in
private theorem carry_below_square {n d a b c : ℤ} (hd : 2≤d) (ha : 0<a) (had : a<d)
    (hCo : IsCoprime d a) (hB : d∣b-a^2)
    (hWindow : |b| * n<2*d^2) (hC : c*n=d^2-2*a^2+b) : n<d^2 := by
  obtain ⟨_,hc⟩ := carries_nonzero hd hCo hB hC
  by_contra! hn
  have hn0 : 0<n := by nlinarith only [hn,hd,sq_nonneg (d-2)]
  have hb : |b|<2 := by
    by_contra! hb
    have h := mul_le_mul_of_nonneg_right hb hn0.le
    linarith only [h,hWindow,hn]
  obtain ⟨hbL,hbU⟩ := abs_lt.mp hb
  have hA2 := pow_le_pow_left₀ ha.le (show a≤d-1 by omega) 2
  have hAmin := pow_le_pow_left₀ (by decide : 0≤(1:ℤ)) (show 1≤a by omega) 2
  have hShort : |d^2-2*a^2+b|<d^2 := by
    apply abs_lt.mpr
    constructor
    · nlinarith only [hA2,hd,show -1≤b by omega]
    · nlinarith only [hAmin,show b≤1 by omega]
  have hD : n∣d^2-2*a^2+b := ⟨c, by rw [←hC,mul_comm]⟩
  have hN0 : d^2-2*a^2+b≠0 := by rw [←hC]; exact mul_ne_zero hc hn0.ne'
  have hLong := Int.le_of_dvd (abs_pos.mpr hN0) (dvd_int_abs hD)
  linarith only [hShort,hLong,hn]

/- The homogeneous carry norm upgrades the quadratic height exponent to 11/6. -/
set_option maxHeartbeats 1000000 in
private theorem carry_weighted_height {n d a b c : ℤ} (hn : 8≤n) (hd : 2≤d)
    (ha : 0<a) (had : a<d) (hb : b≠0)
    (hWindow : |b| * n<2*d^2) (hC : c*n=d^2-2*a^2+b)
    (hD : d∣(b^6+b^5*c+b^4*c^2+b^3*c^3+b^2*c^4+b*c^5+c^6)) : n^6<448*d^11 := by
  have hd0 : 0<d := by omega
  have hn0 : 0<n := by omega
  have hU : |d^2-2*a^2|≤d^2 := by
    have hA2 := pow_le_pow_left₀ ha.le had.le 2
    exact abs_le.mpr ⟨by nlinarith only [hA2],by nlinarith only [sq_nonneg a]⟩
  have hB : |b|<d^2 := by
    have := mul_le_mul_of_nonneg_left (show 2≤n by omega) (abs_nonneg b)
    linarith only [this,hWindow]
  have hCN : |c*n|<2*d^2 := by
    rw [hC]
    have hTriangle := abs_add_le (d^2-2*a^2) b
    linarith only [hTriangle,hU,hB]
  have hBN : |b*n|<2*d^2 := by rwa [abs_mul,abs_of_pos hn0]
  have hSize := mixed_abs_lt hBN hCN
  have hScale : ((b*n)^6+(b*n)^5*(c*n)+(b*n)^4*(c*n)^2+(b*n)^3*(c*n)^3+(b*n)^2*(c*n)^4+(b*n)*(c*n)^5+(c*n)^6)=n^6*(b^6+b^5*c+b^4*c^2+b^3*c^3+b^2*c^4+b*c^5+c^6) := by ring
  rw [hScale,abs_mul,abs_of_nonneg (by positivity : 0≤n^6)] at hSize
  have hAbs : d∣|(b^6+b^5*c+b^4*c^2+b^3*c^3+b^2*c^4+b*c^5+c^6)| := dvd_int_abs hD
  have hLB := Int.le_of_dvd (abs_pos.mpr (mixed_norm_ne_zero hb)) hAbs
  have hMul := mul_le_mul_of_nonneg_left hLB (show 0≤n^6 by positivity)
  have hBound : n^6*d<(448*d^11)*d := by nlinarith only [hMul,hSize]
  exact lt_of_mul_lt_mul_right hBound hd0.le

set_option maxHeartbeats 1000000 in
private theorem weighted_pair_product {n t d a : ℤ} (hn : 8≤n) (hd : 2≤d)
    (ht : 2≤t) (ha : 0<a) (ha' : a<d) (hD : d∣(n^6-n^5+n^4-n^3+n^2-n+1))
    (hProd : d*(t+n^3-n^2+n-1)*(n*t-1)=a*(n^6-n^5+n^4-n^3+n^2-n+1))
    (hCo : IsCoprime d a) : n<d^2 ∧ n^6<448*d^11 := by
  let z : ℤ := d*(t-1)*t+d*(n^2-n+1)*(n*t-1)-a*(n^5-n^4+n^3-n^2+n-1)
  have hZ : d*t+a-d=n*z := by
    unfold z
    linear_combination -hProd
  let b : ℤ := d*(z-a*n)+a^2
  have hn0 : 0<n := by omega
  have hd0 : 0<d := by omega
  have ⟨hDiv,hB,_⟩ := residual_second_carry hn0.ne' hD hProd hZ
  obtain ⟨c,hC'⟩ := hDiv
  have hC : c*n=d^2-2*a^2+b := by
    change d^2-2*a^2+b=n*c at hC'
    linear_combination -hC'
  change d∣b-a^2 at hB
  have ⟨hb,_⟩ := carries_nonzero hd hCo hB hC
  let D : ℕ := d.toNat
  have hDcast : (D:ℤ)=d := Int.toNat_of_nonneg hd0.le
  have hNorm : d∣(b^6+b^5*c+b^4*c^2+b^3*c^3+b^2*c^4+b*c^5+c^6) := by
    have hD' : (D:ℤ)∣(n^6-n^5+n^4-n^3+n^2-n+1) := by rwa [hDcast]
    have hB' : (D:ℤ)∣b-a^2 := by rwa [hDcast]
    have hC'' : c*n=(D:ℤ)^2-2*a^2+b := by rwa [hDcast]
    simpa only [hDcast] using carry_norm_dvd hD' hB' hC''
  let N : ℚ := n
  let T : ℚ := t
  let u : ℚ := (a:ℚ)/d
  let v := N^4-N^3+N^2-N+1+2*(N*T-1)
  let y := N^4+(2*u-1)*N^3+(1-2*u^2)*N^2+(1-2*u)*N-1
  have hdQ : 0<(d:ℚ) := by exact_mod_cast hd0
  have hN : 8≤N := by dsimp [N]; exact_mod_cast hn
  have hT : 2≤T := by dsimp [T]; exact_mod_cast ht
  have hu : 0≤u := div_nonneg (by exact_mod_cast ha.le) hdQ.le
  have hu' : u≤1 := (div_le_one hdQ).mpr (by exact_mod_cast ha'.le)
  have hV : N^4-N^3+N^2-N+1≤v := by
    unfold v
    nlinarith [mul_nonneg (show 0≤N-8 by linarith) (show 0≤T-2 by linarith)]
  have hProdQ : (d:ℚ)*(T+N^3-N^2+N-1)*(N*T-1) =
      (a:ℚ)*(N^6-N^5+N^4-N^3+N^2-N+1) := by
    dsimp [N,T]
    exact_mod_cast hProd
  have hW : (T+N^3-N^2+N-1)*(N*T-1)=u*(N^6-N^5+N^4-N^3+N^2-N+1) := by
    unfold u
    field_simp
    linear_combination hProdQ
  have hSquare : v^2=(N^4-N^3+N^2-N+1)^2+
      4*u*N*(N^6-N^5+N^4-N^3+N^2-N+1) := by
    unfold v
    linear_combination 4*N*hW
  have hApprox : |v-y|<4*N := approximation_bound hN hu hu' hV hSquare
  have hZQ : (d:ℚ)*T+a-d=N*z := by dsimp [N,T]; exact_mod_cast hZ
  have hDiff : (d:ℚ)^2*(v-y)=2*N^2*b := by
    dsimp [v,y,u,b]
    push_cast
    field_simp
    linear_combination 2*(d:ℚ)*N*hZQ
  have hWindow := carry_window_of_approx hn0 hd0 hDiff hApprox
  exact ⟨carry_below_square hd ha ha' hCo hB hWindow hC,
    carry_weighted_height hn hd ha ha' hb hWindow hC hNorm⟩




/- The exact three-block integral cover containing labels 4 and 6
satisfies the weighted height bound with the full third block. -/
set_option maxHeartbeats 1000000 in
private theorem pair46_weighted_third {n t d q4 q6 : ℤ} {k : Fin 7}
    (hk4 : k≠4) (hk6 : k≠6) (hn : 8≤n) (hd : 2≤d)
    (ht : 2≤t) (ht' : t≤n^2-n) (hprod : (1 + (-n) + (-n)^2 + (-n)^3 + (-n)^4 + (-n)^5 + (-n)^6)=d*q4*q6)
    (h4 : q4∣((fun i : Fin 7 => match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1) 4)) (h6 : q6∣((fun i : Fin 7 => match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1) 6)) (hk : d∣((fun i : Fin 7 => match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1) k)) :
    n<d^2 ∧ n^6<448*d^11 := by
  have hD : d∣(1 + (-n) + (-n)^2 + (-n)^3 + (-n)^4 + (-n)^5 + (-n)^6) := ⟨q4*q6, by rw [hprod]; ring⟩
  have hEq : (n^6-n^5+n^4-n^3+n^2-n+1)=(1 + (-n) + (-n)^2 + (-n)^3 + (-n)^4 + (-n)^5 + (-n)^6) := by ring
  have hCoP := (block_coprime_to_other_witness hk4 hD hk).mul_right
    (block_coprime_to_other_witness hk6 hD hk)
  have hW4 : ((fun i : Fin 7 => match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1) 4)=t+n^3-n^2+n-1 := by
    change n^3-n^2+n-1+t=t+n^3-n^2+n-1
    ring
  have hW6 : ((fun i : Fin 7 => match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1) 6)=n*t-1 := rfl
  rw [hW4,hW6] at hCoP
  let P := (t+n^3-n^2+n-1)*(n*t-1)
  obtain ⟨a4,ha4⟩ := h4
  obtain ⟨a6,ha6⟩ := h6
  let a := a4*a6
  have hPair : P=a*(q4*q6) := by
    unfold P a
    rw [←hW4,ha4,←hW6,ha6]
    ring
  have hProdP : d*P=a*(n^6-n^5+n^4-n^3+n^2-n+1) := by
    rw [hPair,hEq,hprod]
    ring
  have hn0 : 0<n := by omega
  have hd0 : 0<d := by omega
  have h4pos : 0<t+n^3-n^2+n-1 := by
    have hMul := mul_nonneg (show 0≤n-1 by omega) (sq_nonneg n)
    nlinarith only [hMul,hn,ht]
  have h6pos : 0<n*t-1 := by
    have hMul := mul_le_mul_of_nonneg_left ht hn0.le
    nlinarith only [hMul,hn]
  have hP : 0<P := mul_pos h4pos h6pos
  have h4up : t+n^3-n^2+n-1≤n^3-1 := by linarith only [ht']
  have h6up : n*t-1≤n^3-n^2-1 := by
    nlinarith only [mul_le_mul_of_nonneg_left ht' hn0.le]
  have hUpper := mul_le_mul h4up h6up h6pos.le (by linarith only [h4pos,h4up])
  have hGap : 0<n^4+n^3-n := by
    have h1 := mul_nonneg (show 0≤n-1 by omega) (show 0≤n^3 by positivity)
    have h2 := mul_nonneg (show 0≤n-1 by omega) (sq_nonneg n)
    have h3 := mul_nonneg (show 0≤n-1 by omega) hn0.le
    nlinarith only [h1,h2,h3,hn]
  have hPF : P<(n^6-n^5+n^4-n^3+n^2-n+1) := by
    unfold P
    nlinarith only [hUpper,hGap]
  have hF : 0<(n^6-n^5+n^4-n^3+n^2-n+1) := hP.trans hPF
  have ha : 0<a := by
    have h := mul_pos hd0 hP
    rw [hProdP] at h
    exact pos_of_mul_pos_left h hF.le
  have ha' : a<d := by
    have h := mul_lt_mul_of_pos_left hPF hd0
    rw [hProdP] at h
    exact lt_of_mul_lt_mul_right h hF.le
  have hCo : IsCoprime d a := hCoP.of_isCoprime_of_dvd_right ⟨q4*q6,hPair⟩
  have hD' : d∣(n^6-n^5+n^4-n^3+n^2-n+1) := by rwa [hEq]
  have hProd : d*(t+n^3-n^2+n-1)*(n*t-1)=a*(n^6-n^5+n^4-n^3+n^2-n+1) := by
    unfold P at hProdP
    linear_combination hProdP
  exact weighted_pair_product hn hd ht ha ha' hD' hProd hCo

private theorem root_to_witness {n t d : ℤ} (i : Fin 7)
    (hF : d ∣ 1+(-n)+(-n)^2+(-n)^3+(-n)^4+(-n)^5+(-n)^6)
    (hR : d ∣ t-((fun (i : Fin 7) (x : ℤ) => match i.val with
      | 0 => 0
      | 1 => 1
      | 2 => 1+x
      | 3 => 1+x+x^2
      | 4 => 1+x+x^2+x^3
      | 5 => 1+x+x^2+x^3+x^4
      | _ => 1+x+x^2+x^3+x^4+x^5) i (-n))) :
    d ∣ ((fun i : Fin 7 => match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1) i) := by
  fin_cases i
  · simpa only [sub_zero] using hR
  · exact hR
  · change d ∣ t-(1 + -n) at hR
    change d ∣ t+n-1
    rwa [show t+n-1=t-(1 + -n) by ring]
  · change d ∣ t-(1 + -n + (-n)^2) at hR
    change d ∣ n^2-n+1-t
    rw [show n^2-n+1-t = -(t-(1 + -n + (-n)^2)) by ring]
    exact dvd_neg.mpr hR
  · change d ∣ t-(1 + -n + (-n)^2 + (-n)^3) at hR
    change d ∣ n^3-n^2+n-1+t
    rwa [show n^3-n^2+n-1+t=t-(1 + -n + (-n)^2 + (-n)^3) by ring]
  · change d ∣ t-(1 + -n + (-n)^2 + (-n)^3 + (-n)^4) at hR
    change d ∣ n^2*t-n+1
    rw [show n^2*t-n+1 = n^2*(t-(1 + -n + (-n)^2 + (-n)^3 + (-n)^4)) +
          (1+(-n)+(-n)^2+(-n)^3+(-n)^4+(-n)^5+(-n)^6) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hR (n^2)) hF
  · change d ∣ t-(1 + -n + (-n)^2 + (-n)^3 + (-n)^4 + (-n)^5) at hR
    change d ∣ n*t-1
    rw [show n*t-1 = n*(t-(1 + -n + (-n)^2 + (-n)^3 + (-n)^4 + (-n)^5)) -
          (1+(-n)+(-n)^2+(-n)^3+(-n)^4+(-n)^5+(-n)^6) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hR n) hF

def H1 : Prop :=
  ∀ n m : ℕ, 1 < n → n < m → m < n^3 →
    let F := n*(n-1)*(n^4+n^2+1)+1
    Nat.gcd (n^5-m) (n^2*m+1) ≤ (n+1)*n^3 →
    (∀ p e : ℕ, p.Prime → p^e ∣ F → p^e ≤ n^3) →
    (n+1)^5*(n-1)^2 < (m+1)^5 →
    (n : ℤ)^4 < 4 * (((m : ℚ) / (n : ℚ)^2).den : ℤ)^10 →
    ∀ (t : ℤ) (k : Fin 7) (d q4 q6 : ℤ),
      (m:ℤ)+1=((n:ℤ)+1)*t → 2 ≤ t → t ≤ (n:ℤ)^2-n →
      k ≠ 4 → k ≠ 6 → 1 < d → 1 < q4 → 1 < q6 → (F:ℤ)=d*q4*q6 →
      let R := fun i : Fin 7 => t-((fun (i : Fin 7) (x : ℤ) => match i.val with
      | 0 => 0
      | 1 => 1
      | 2 => 1+x
      | 3 => 1+x+x^2
      | 4 => 1+x+x^2+x^3
      | 5 => 1+x+x^2+x^3+x^4
      | _ => 1+x+x^2+x^3+x^4+x^5) i (-(n:ℤ)))
      let B := fun i j k : Fin 7 =>
    if (2*k.val)%7 = (i.val+j.val)%7 then (7 : ℤ)
    else if (2*i.val)%7 = (j.val+k.val)%7 ∨ (2*j.val)%7 = (i.val+k.val)%7 then 43 else 29
      d ∣ R k → q4 ∣ R 4 → q6 ∣ R 6 → (n:ℤ) < 2*d^2 →
      (Int.gcd d (R 4+R 6) : ℤ) ∣ B 4 6 k →
      (n:ℤ) < d^2 → (n:ℤ)^6 < 448*d^11 → d ≤ 43 → ¬ (n^7+1 ∣ m^7+1)

def H2 : Prop :=
  ∀ n m : ℕ, 1 < n → n < m → m < n^3 →
    let F := n*(n-1)*(n^4+n^2+1)+1
    Nat.gcd (n^5-m) (n^2*m+1) ≤ (n+1)*n^3 →
    (∀ p e : ℕ, p.Prime → p^e ∣ F → p^e ≤ n^3) →
    (n+1)^5*(n-1)^2 < (m+1)^5 →
    (n : ℤ)^4 < 4 * (((m : ℚ) / (n : ℚ)^2).den : ℤ)^10 →
    ∀ (t : ℤ) (k : Fin 7) (d q4 q6 : ℤ),
      (m:ℤ)+1=((n:ℤ)+1)*t → 2 ≤ t → t ≤ (n:ℤ)^2-n →
      k ≠ 4 → k ≠ 6 → 1 < d → 1 < q4 → 1 < q6 → (F:ℤ)=d*q4*q6 →
      let R := fun i : Fin 7 => t-((fun (i : Fin 7) (x : ℤ) => match i.val with
      | 0 => 0
      | 1 => 1
      | 2 => 1+x
      | 3 => 1+x+x^2
      | 4 => 1+x+x^2+x^3
      | 5 => 1+x+x^2+x^3+x^4
      | _ => 1+x+x^2+x^3+x^4+x^5) i (-(n:ℤ)))
      let B := fun i j k : Fin 7 =>
    if (2*k.val)%7 = (i.val+j.val)%7 then (7 : ℤ)
    else if (2*i.val)%7 = (j.val+k.val)%7 ∨ (2*j.val)%7 = (i.val+k.val)%7 then 43 else 29
      d ∣ R k → q4 ∣ R 4 → q6 ∣ R 6 → (n:ℤ) < 2*d^2 →
      (Int.gcd d (R 4+R 6) : ℤ) ∣ B 4 6 k →
      (n:ℤ) < d^2 → (n:ℤ)^6 < 448*d^11 → 43 < d → ¬ (n^7+1 ∣ m^7+1)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a066023_R3_H1_R1_H1_R1.H1 := by
  intro hsmall hlarge n m hn hm htop
  dsimp only
  intro hD hCap hSize hHeight t k d q4 q6 hmt ht htu hk4 hk6 hd hq4 hq6 hprod hk h4 h6 hOld hMid
  let F := n*(n-1)*(n^4+n^2+1)+1
  have hFCast : (F:ℤ) = 1+(-(n:ℤ))+(-(n:ℤ))^2+(-(n:ℤ))^3+
      (-(n:ℤ))^4+(-(n:ℤ))^5+(-(n:ℤ))^6 := by
    change ((n*(n-1)*(n^4+n^2+1)+1 : ℕ):ℤ) = _
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ n by omega)]
    push_cast
    ring
  have hprod' := hFCast ▸ hprod
  have hfd : d ∣ (F:ℤ) := ⟨q4*q6, by rw [hprod]; ring⟩
  have hf4 : q4 ∣ (F:ℤ) := ⟨d*q6, by rw [hprod]; ring⟩
  have hf6 : q6 ∣ (F:ℤ) := ⟨d*q4, by rw [hprod]; ring⟩
  have hBounds : (n:ℤ) < d^2 ∧ (n:ℤ)^6 < 448*d^11 := by
    by_cases hEight : 8 ≤ n
    · exact pair46_weighted_third hk4 hk6 (by exact_mod_cast hEight) (by omega)
        ht htu hprod' (root_to_witness 4 (hFCast ▸ hf4) h4)
        (root_to_witness 6 (hFCast ▸ hf6) h6) (root_to_witness k (hFCast ▸ hfd) hk)
    · have hOdd : ¬ (2 : ℤ) ∣ (F:ℤ) := by
        have hLo : 2 ≤ n := by omega
        have hHi : n ≤ 7 := by omega
        rw [hFCast]
        interval_cases n <;> norm_num
      have hd3 : 3 ≤ d := by
        by_contra! h
        have hd2 : d = 2 := by omega
        exact hOdd (hd2 ▸ hfd)
      have hn7 : (n:ℤ) ≤ 7 := by omega
      have hPow : (3:ℤ)^11 ≤ d^11 := pow_le_pow_left₀ (by norm_num) hd3 11
      have hNpow : (n:ℤ)^6 ≤ (7:ℤ)^6 := pow_le_pow_left₀ (by positivity) hn7 6
      have hMul := mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℤ) ≤ 448)
      exact ⟨by nlinarith only [hn7, hd3, sq_nonneg (d-3)],
        hNpow.trans_lt ((by norm_num : (7:ℤ)^6 < 448*(3:ℤ)^11).trans_le hMul)⟩
  by_cases hd43 : d ≤ 43
  · exact hsmall n m hn hm htop hD hCap hSize hHeight t k d q4 q6
      hmt ht htu hk4 hk6 hd hq4 hq6 hprod hk h4 h6 hOld hMid hBounds.1 hBounds.2 hd43
  · exact hlarge n m hn hm htop hD hCap hSize hHeight t k d q4 q6
      hmt ht htu hk4 hk6 hd hq4 hq6 hprod hk h4 h6 hOld hMid hBounds.1 hBounds.2 (lt_of_not_ge hd43)

end OMA.R_oeis_a066023_R3_H1_R1_H1_R1_H1_R1
