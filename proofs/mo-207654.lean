import OMAStatements.S_mo_207654
import Mathlib

open OMA.S_mo_207654

private lemma fpos (n : ℕ) : 0 < fac n := by
  change 0 < (n.factorial : ℝ)
  exact_mod_cast Nat.factorial_pos n

private lemma fsucc (n : ℕ) : fac (n+1) = (n+1 : ℝ) * fac n := by
  simp [fac, Nat.factorial_succ]

private lemma rsucc (x : ℝ) (n : ℕ) : rising x (n+1) = rising x n * (x+n) := by
  simp [rising, Finset.prod_range_succ]

private lemma rshift (x : ℝ) (n : ℕ) : rising x (n+1) = x * rising (x+1) n := by
  induction n with
  | zero => simp [rising]
  | succ n ih => rw [rsucc, ih, rsucc]; push_cast; ring

private lemma rpos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < rising x n := by
  apply Finset.prod_pos
  intros
  positivity

private lemma crecur (r s t : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    coeff r s t b c (n+1) = coeff r s t b c n * ((r+n)*(s+n)*(t+n) / ((b+n)*(c+n)*(n+1))) := by
  simp only [coeff, rsucc, fsucc]
  field_simp [ne_of_gt hb, ne_of_gt hc]

private lemma cshift (r : ℝ) (n : ℕ) :
    coeff r (1-r) (1/2) 1 1 (n+1) * (n+1) = r*(1-r)*(1/2)* coeff (r+1) (2-r) (3/2) 2 2 n := by
  simp only [coeff, rshift, fsucc]
  norm_num
  rw [show 1-r+1 = 2-r by ring]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp
  <;> ring

set_option maxHeartbeats 2000000 in
private lemma frecur (i : Fin 4) (n : ℕ) :
    factorialRatio i (n+1) = factorialRatio i n * (scale i * ((alpha i+n)*((1-alpha i)+n)*((1/2:ℝ)+n) / ((1+n)*(1+n)*(n+1)))) := by
  fin_cases i <;> norm_num [factorialRatio, alpha, scale, Nat.mul_add]
  all_goals
    simp only [fsucc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp [ne_of_gt (fpos _)] <;> ring

private lemma fid (i : Fin 4) (n : ℕ) : factorialRatio i n = coeff (alpha i) (1-alpha i) (1/2) 1 1 n * scale i ^ n := by
  induction n with
  | zero => fin_cases i <;> norm_num [factorialRatio, coeff, rising, fac]
  | succ n ih => rw [frecur, ih, crecur _ _ _ (by norm_num) (by norm_num), pow_succ]; ring

private lemma csum {r s t b c z : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hrb : r ≤ b) (hsc : s ≤ c) (ht2 : t ≤ 2) (hz : 2 * |z| < 1) :
    HasSum (fun n => coeff r s t b c n * z^n) (hypergeom r s t b c z) := by
  have hb := lt_of_lt_of_le hr hrb
  have hc := lt_of_lt_of_le hs hsc
  have bound (n : ℕ) : |coeff r s t b c n| ≤ (2:ℝ)^n := by
    induction n with
    | zero => norm_num [coeff, rising, fac]
    | succ n ih =>
      rw [crecur _ _ _ hb hc, abs_mul, abs_of_pos (by positivity : 0 < (r+n)*(s+n)*(t+n)/((b+n)*(c+n)*(n+1))), pow_succ]
      apply mul_le_mul ih _ (by positivity) (by positivity)
      apply (div_le_iff₀ (by positivity)).2
      calc
        _ ≤ (b+n)*(c+n)*(2*(n+1)) := by gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) n]
        _ = _ := by ring
  apply Summable.hasSum
  apply Summable.of_norm_bounded (g := fun n : ℕ => (2 * |z|)^n)
  · apply summable_geometric_of_norm_lt_one
    rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  · intro n
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
    gcongr
    exact bound n

theorem OMA.solution : type_of% @OMA.S_mo_207654.main := by
  intro i
  dsimp only
  let r := alpha i
  let z := scale i / C i
  have hr : 0 < r := by fin_cases i <;> norm_num [r, alpha]
  have hr1 : r < 1 := by fin_cases i <;> norm_num [r, alpha]
  have hz : 2*|z| < 1 := by fin_cases i <;> norm_num [z, scale, C]
  have h := csum (r := r) (s := 1-r) (t := 1/2) (b := 1) (c := 1) hr (by linarith) (by norm_num) hr1.le (by linarith) (by norm_num) hz
  have k := csum (r := r+1) (s := 2-r) (t := 3/2) (b := 2) (c := 2) (by linarith) (by linarith) (by norm_num) (by linarith) (by linarith) (by norm_num) hz
  let d := A i * (scale i*r*(1-r)*(1/2)) / C i
  let g := fun n : ℕ => A i * (coeff r (1-r) (1/2) 1 1 n * (n:ℝ)) * z^n
  have kg : HasSum (fun n => g (n+1)) (d * hypergeom (r+1) (2-r) (3/2) 2 2 z) := by
    convert k.mul_left d using 1 <;> try rfl
    funext n
    simp only [g, Nat.cast_add, Nat.cast_one, cshift, pow_succ, d, z]
    ring
  have kg' := (hasSum_nat_add_iff 1).mp kg
  simp [g] at kg'
  have total := ((h.mul_left (B i)).add kg').mul_right (Real.sqrt (-C i))⁻¹
  convert total using 1 <;> try rfl
  · funext n
    rw [fid]
    simp only [g, z, div_pow, div_eq_mul_inv]
    ring
    ring
