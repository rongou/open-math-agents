import OMAReductions.R_oeis_a088508_R1
import Mathlib

open Filter Finset Real

namespace OMA.PiTruncation

private noncomputable def terms (x : ℝ) (n : ℕ) := (-1)^n * x^(2*n+1) / ((2*n+1 : ℕ) : ℝ)

private def approx (q : ℚ) (n : ℕ) : ℚ :=
  ((List.range n).map (fun i => (-1 : ℚ)^i*q^(2*i+1)/((2*i+1 : ℕ) : ℚ))).sum

private lemma approx_succ (q : ℚ) (n : ℕ) :
    approx q (n+1) = approx q n + (-1 : ℚ)^n*q^(2*n+1)/((2*n+1 : ℕ) : ℚ) := by
  simp [approx, List.range_succ, List.map_append, List.sum_append]

private lemma cast_approx (q : ℚ) (n : ℕ) :
    (approx q n : ℝ) = ∑ i ∈ range n, terms (q : ℝ) i := by
  induction n with
  | zero => simp [approx]
  | succ n ih =>
    rw [approx_succ, Rat.cast_add, ih, sum_range_succ]
    simp [terms]

/-- Absolute arctangent truncation error, bounded by a geometric tail. -/
private lemma approx_bound (q : ℚ) (n : ℕ) (hq : 0 ≤ q) (hq' : q < 1) :
    |arctan (q : ℝ) - approx q n| ≤
      ((q^(2*n+1) / (1-q^2) : ℚ) : ℝ) := by
  let x := (q : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; exact_mod_cast hq
  have hlt : x < 1 := by dsimp [x]; exact_mod_cast hq'
  have hf : HasSum (terms x) (arctan x) := Real.hasSum_arctan (by simpa [Real.norm_eq_abs, abs_of_nonneg hx])
  have hg : Summable (fun i : ℕ => (x^2)^i) :=
    summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith)
  have hg' : Summable (fun i : ℕ => x^(2*n+1)*(x^2)^i) := hg.mul_left _
  have hnorm (i : ℕ) : ‖terms x (i+n)‖ ≤ x^(2*n+1)*(x^2)^i := by
    have hpow : x^(2*(i+n)+1) = x^(2*n+1)*(x^2)^i := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    norm_num [terms, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg hx,
      abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ ((2*(i+n)+1 : ℕ) : ℝ))]
    rw [← hpow]
    exact div_le_self (pow_nonneg hx _) (by exact_mod_cast (show 1 ≤ 2*(i+n)+1 by omega))
  have hs := hg'.of_nonneg_of_le (fun i => norm_nonneg (terms x (i+n))) hnorm
  rw [cast_approx]
  change |arctan x - ∑ i ∈ range n, terms x i| ≤ _
  rw [← hf.tsum_eq, ← hf.summable.sum_add_tsum_nat_add n, add_sub_cancel_left]
  calc
    |∑' i, terms x (i+n)| ≤ ∑' i, ‖terms x (i+n)‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' i : ℕ, x^(2*n+1)*(x^2)^i := hs.tsum_le_tsum hnorm hg'
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg _) (by nlinarith)]
      simp [x, div_eq_mul_inv]

private def piQ : ℚ := 16*approx (1/5) 370 - 4*approx (1/239) 110

private def piErr : ℚ := 16*((1/5)^(2*370+1)/(1-(1/5)^2)) +
  4*((1/239)^(2*110+1)/(1-(1/239)^2))

private lemma pi_approx : |π - (piQ : ℝ)| ≤ (piErr : ℝ) := by
  have h5 := approx_bound (1/5) 370 (by norm_num) (by norm_num)
  have h239 := approx_bound (1/239) 110 (by norm_num) (by norm_num)
  have hr := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have he : π = 16*arctan ((1/5:ℚ) : ℝ) - 4*arctan ((1/239:ℚ) : ℝ) := by
    push_cast
    simp only [one_div]
    linarith
  rw [he]
  have hlin : 16*arctan ((1/5:ℚ) : ℝ) - 4*arctan ((1/239:ℚ) : ℝ) - (piQ : ℝ) =
      16*(arctan ((1/5:ℚ) : ℝ) - (approx (1/5) 370 : ℝ)) -
      4*(arctan ((1/239:ℚ) : ℝ) - (approx (1/239) 110 : ℝ)) := by
    simp only [piQ, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
    ring
  rw [hlin]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<16), abs_of_pos (by norm_num : (0:ℝ)<4)]
  simp only [piErr, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
  exact add_le_add (mul_le_mul_of_nonneg_left h5 (by norm_num))
    (mul_le_mul_of_nonneg_left h239 (by norm_num))

end OMA.PiTruncation

namespace OMA.PiTruncation

private def plate : ℕ := 314159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808651328230664709384460955058223172535940812848111745028410270193852110555964462294895493038196442881097566593344612847564823378678316527120190914564856692346034861045432664821339360726024914127372458700660631558817488152092096282925409171536436789259036001133053054882046652138414695194151160943305727036575959195309218611738193261179310511854807446237996274956735188575272489122793818301194912

private def witnesses : List ℕ := [0, 0, 2, 0, 6, 4, 18, 8, 6, 3, 32, 18, 34, 12, 16, 8, 19, 26, 63, 36,
  54, 8, 18, 26, 63, 32, 23, 94, 16, 55, 65, 1, 19, 18, 26, 8, 63, 58, 36, 26,
  71, 25, 26, 14, 54, 8, 26, 215, 63, 16, 32, 26, 23, 26, 134, 48, 78, 36, 73, 22,
  245, 4, 23, 8, 78, 121, 18, 123, 70, 26, 32, 127, 63, 22, 132, 48, 36, 78, 26, 83,
  245, 179, 72, 24, 34, 71, 63, 489, 78, 150, 164, 26, 204, 67, 229, 90, 500, 25, 16, 193,
  308, 225, 26, 4, 23, 8, 26, 9, 254, 151, 54, 58, 78, 72, 36, 143, 173, 179, 22, 26,
  245, 322, 400, 210, 23, 48, 164, 8, 78, 63, 121, 171, 147, 36, 204, 179, 71, 56, 26, 325,
  308, 229, 127, 219, 63, 213, 22, 100, 318, 126, 159]

end OMA.PiTruncation

namespace OMA.PiTruncation

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private lemma rational_aperture :
    (plate : ℚ) ≤ (piQ-piErr)*10^500 ∧ (piQ+piErr)*10^500 < (plate : ℚ)+1 := by
  decide +kernel

private theorem certified_digits : ⌊π * 10^500⌋₊ = plate := by
  have hlow : (plate : ℝ) ≤ ((piQ : ℝ)-(piErr : ℝ))*10^500 := by
    exact_mod_cast rational_aperture.1
  have hhig : ((piQ : ℝ)+(piErr : ℝ))*10^500 < (plate : ℝ)+1 := by
    exact_mod_cast rational_aperture.2
  obtain ⟨h₁,h₂⟩ := abs_le.mp pi_approx
  apply (Nat.floor_eq_iff (by positivity)).mpr
  exact ⟨hlow.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_lt hhig⟩

private lemma shorter_prefix (m : ℕ) (hm : m ≤ 500) :
    ⌊π * 10^m⌋₊ = plate / 10^(500-m) := by
  have he : π * (10:ℝ)^m = (π*10^500)/((10^(500-m) : ℕ) : ℝ) := by
    push_cast
    apply (eq_div_iff (by positivity)).mpr
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hm]
  rw [he, Nat.floor_div_natCast, certified_digits]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private lemma table_check : ∀ i : Fin 151,
    witnesses[i.val]! ≤ 500 ∧ i.val ∣ plate / 10^(500-witnesses[i.val]!) ∨ i.val=0 := by
  decide +kernel

/-- Certified witnesses for every divisor up to 150, using one exact
Machin-series enclosure for the first 500 fractional digits. -/
theorem finite_cover (n : ℕ) (hn : n ≤ 150) (hpos : 1 ≤ n) :
    ∃ m : ℕ, m ≤ 500 ∧ n ∣ ⌊π * 10^m⌋₊ := by
  let i : Fin 151 := ⟨n, by omega⟩
  have ht := (table_check i).resolve_right (by change n ≠ 0; omega)
  refine ⟨witnesses[i.val]!,ht.1,?_⟩
  rw [shorter_prefix _ ht.1]
  exact ht.2


end OMA.PiTruncation

theorem OMA.solution : OMA.R_oeis_a088508_R1.H1 := by
  intro n hn hpos
  obtain ⟨m, hm, hd⟩ := OMA.PiTruncation.finite_cover n (by omega) hpos
  exact ⟨m, hd⟩
