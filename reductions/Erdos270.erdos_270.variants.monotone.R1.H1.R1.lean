import OMAReductions.R_Erdos270_erdos_270_variants_monotone_R1

/-!
# Diagonal returns and forced plateaus in Erdős 270

For an eventually subdiagonal order, the partial sum through n has
denominator dividing D_n = (2n)!/n! at all sufficiently large n.
Rationality then forces the tail, multiplied by D_n, to be an integer.
A return to the diagonal gives a tail strictly between zero and one.
At a lag-one return f(n+1)=n the only possible integer is one.
If f jumps within the next L indices, freezing its length before and
after the jump gives a tail strictly below one whenever 3*2^L ≤ n.

H1 is the remaining obstruction at lag-one returns, expressed directly
in terms of tail mass and plateau length. H2 concerns orders eventually
staying at least two below the diagonal.

For the fixed diagonal case, see V. Kovač's comment of 12 July 2026,
https://www.erdosproblems.com/forum/thread/270#post-7469.
-/

namespace OMA.R_Erdos270_erdos_270_variants_monotone_R1_H1_R1

open Finset Filter

/-- Can the exact mass-one tail and a logarithmically long plateau persist
at infinitely many lag-one returns of a nondecreasing unbounded order? -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ, Monotone f → Tendsto f atTop atTop →
    (∀ᶠ n in atTop, f (n+1) ≤ n) →
    (∀ᶠ n in atTop, f (n+1) = n →
      (∑' j : ℕ, ((n+1).ascFactorial n : ℝ) *
        (((n+j+2).ascFactorial (f (n+j+1)) : ℝ)⁻¹)) = 1 ∧
      ∀ L : ℕ, 3 * 2^L ≤ n → f (n+L+1) = n) →
    ∀ᶠ n in atTop, f (n+1) ≠ n

/-- Orders which eventually stay at least two below the diagonal. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ, Monotone f → Tendsto f atTop atTop →
    (∀ᶠ n in atTop, f n + 2 ≤ n) → Irrational (Erdos270.series f)

lemma denom_pos (m k : ℕ) : 0 < ((m+1).ascFactorial k) := Nat.ascFactorial_pos _ _

lemma denom_prod (m k : ℕ) : ((m+1).ascFactorial k) = ∏ i ∈ Icc (m+1) (m+k), i := by
  induction k with
  | zero => simp
  | succ k ih =>
    change (m+1+k)*((m+1).ascFactorial k) = _
    rw [ih]
    rw [show m + (k+1) = m+k+1 by omega, prod_Icc_succ_top (by omega)]
    ring

lemma denom_mono_base {u v : ℕ} (h : u ≤ v) (k : ℕ) : ((u+1).ascFactorial k) ≤ ((v+1).ascFactorial k) := by
  induction k with
  | zero => simp
  | succ k ih => exact Nat.mul_le_mul (by omega : u+1+k ≤ v+1+k) ih

lemma denom_length_dvd (m : ℕ) {k t : ℕ} (h : k ≤ t) : ((m+1).ascFactorial k) ∣ ((m+1).ascFactorial t) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_, (Nat.ascFactorial_mul_ascFactorial _ _ _).symm⟩

lemma diagonal_dvd {m n : ℕ} (h : m ≤ n) : ((m+1).ascFactorial m) ∣ ((n+1).ascFactorial n) := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    apply ih.trans
    have eq : ((n+2).ascFactorial (n+1)) = ((n+1).ascFactorial n) * (4*n+2) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (n+1))
      rw [show (n+1).factorial * ((n+2).ascFactorial (n+1)) = _ from Nat.factorial_mul_ascFactorial _ _,
        show n+1+(n+1) = (n+n+1)+1 by omega, Nat.factorial_succ (n+n+1),
        Nat.factorial_succ (n+n), Nat.factorial_succ n,
        ← show n.factorial * ((n+1).ascFactorial n) = _ from Nat.factorial_mul_ascFactorial _ _]
      ring
    exact ⟨_,eq⟩

lemma le_dvd_diagonal {a n : ℕ} (ha : 0 < a) (hn : a ≤ n) : a ∣ ((n+1).ascFactorial n) :=
  (Nat.dvd_factorial ha hn).trans (Nat.factorial_dvd_ascFactorial _ _)

lemma prefix_clears (f : ℕ → ℕ) (bound : ∀ᶠ i in atTop, f i ≤ i) :
    ∃ N, ∀ n ≥ N, ∀ i < n, ((i+2).ascFactorial (f (i+1))) ∣ ((n+1).ascFactorial n) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp bound
  let N := ∑ i ∈ range K, ((i+2).ascFactorial (f (i+1)))
  refine ⟨N, fun n hn i hi => ?_⟩
  by_cases h : K ≤ i+1
  · exact (denom_length_dvd _ (hK _ h)).trans (diagonal_dvd (by omega))
  · apply le_dvd_diagonal (denom_pos _ _)
    apply le_trans _ hn
    exact single_le_sum (f := fun j => ((j+2).ascFactorial (f (j+1)))) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : i<K))

lemma series_eq (f : ℕ → ℕ) : Erdos270.series f = ∑' i, (((i+2).ascFactorial (f (i+1)) : ℝ)⁻¹) := by
  unfold Erdos270.series
  apply tsum_congr
  intro i
  simp [denom_prod,Nat.cast_prod,Nat.add_assoc]

private lemma denom_first (m k : ℕ) : ((m+1).ascFactorial (k+1)) = (m+1)*((m+1+1).ascFactorial k) :=
  (Nat.succ_ascFactorial (m+1) k).symm

/-- Difference of consecutive reciprocal products of fixed length. -/
lemma frozen_difference (m k : ℕ) :
    (((m+1).ascFactorial k) : ℝ)⁻¹ - (((m+1+1).ascFactorial k) : ℝ)⁻¹ = (k : ℝ)/(((m+1).ascFactorial (k+1)) : ℝ) := by
  have last : (((m+1).ascFactorial (k+1)) : ℝ) = ((m:ℝ)+1+k) * ((m+1).ascFactorial k) := by
    exact_mod_cast (show ((m+1).ascFactorial (k+1)) = (m+1+k)*((m+1).ascFactorial k) by rfl)
  have first : (((m+1).ascFactorial (k+1)) : ℝ) = ((m:ℝ)+1) * ((m+1+1).ascFactorial k) := by
    exact_mod_cast denom_first m k
  apply (eq_div_iff (by exact_mod_cast (denom_pos m (k+1)).ne')).mpr
  rw [sub_mul]
  have left : (((m+1).ascFactorial k) : ℝ)⁻¹ * ((m+1).ascFactorial (k+1)) = m+1+k := by
    rw [last]
    field_simp [show (((m+1).ascFactorial k) : ℝ) ≠ 0 by exact_mod_cast (denom_pos m k).ne']
  have right : (((m+1+1).ascFactorial k) : ℝ)⁻¹ * ((m+1).ascFactorial (k+1)) = m+1 := by
    rw [first]
    field_simp [show (((m+1+1).ascFactorial k) : ℝ) ≠ 0 by exact_mod_cast (denom_pos (m+1) k).ne']
  rw [left,right]
  ring

/-- Retain the final boundary contribution in the finite telescoping sum. -/
lemma frozen_partial_bound {f : ℕ → ℕ} (hm : Monotone f) (d s k N : ℕ) (hk : 0 < k)
    (bl : k+1 ≤ f (s+1)) :
    ∑ j ∈ range N, (d:ℝ)*(((s+j+2).ascFactorial (f (s+j+1)) : ℝ)⁻¹) ≤ (d:ℝ)/k *
      ((((s+2).ascFactorial k) : ℝ)⁻¹ - (((s+N+2).ascFactorial k) : ℝ)⁻¹) := by
  let w (j : ℕ) : ℝ := (d:ℝ)/k*(((s+j+2).ascFactorial k) : ℝ)⁻¹
  have step (j : ℕ) : (d:ℝ)*(((s+j+2).ascFactorial (f (s+j+1)) : ℝ)⁻¹) ≤ w j - w (j+1) := by
    let m := s+j+1
    have len : k+1 ≤ f m := bl.trans (hm (by dsimp [m]; omega))
    have low : ((m+1).ascFactorial (k+1)) ≤ ((m+1).ascFactorial (f m)) :=
      Nat.le_of_dvd (denom_pos _ _) (denom_length_dvd _ len)
    have cmp : (((m+1).ascFactorial (f m)) : ℝ)⁻¹ ≤ (((m+1).ascFactorial (k+1)) : ℝ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast denom_pos m (k+1)) (by exact_mod_cast low)
    calc
      _ ≤ (d:ℝ)*(((m+1).ascFactorial (k+1)) : ℝ)⁻¹ := mul_le_mul_of_nonneg_left cmp (by positivity)
      _ = (d:ℝ)/k * ((((m+1).ascFactorial k) : ℝ)⁻¹ - (((m+1+1).ascFactorial k) : ℝ)⁻¹) := by
        rw [frozen_difference]
        field_simp [show (k:ℝ)≠0 by exact_mod_cast hk.ne']
      _ = _ := by
        dsimp [w,m]
        rw [mul_sub]
        congr 3
  calc
    _ ≤ ∑ j ∈ range N, (w j - w (j+1)) := sum_le_sum fun j _ => step j
    _ = w 0 - w N := by
      induction N with
      | zero => simp
      | succ N ih => rw [sum_range_succ,ih]; ring
    _ = _ := by simp only [w,Nat.add_zero,mul_sub]

/-- Freeze the monotone length at k+1 from index s+1 onward. -/
lemma frozen_tail_bound {f : ℕ → ℕ} (hm : Monotone f) (d s k : ℕ) (hk : 0<k)
    (bl : k+1 ≤ f (s+1)) :
    Summable (fun j => (d:ℝ)*(((s+j+2).ascFactorial (f (s+j+1)) : ℝ)⁻¹)) ∧
    (∑' j, (d:ℝ)*(((s+j+2).ascFactorial (f (s+j+1)) : ℝ)⁻¹)) ≤ (d:ℝ)/k*(((s+2).ascFactorial k) : ℝ)⁻¹ := by
  have nn (j : ℕ) : 0 ≤ (d:ℝ)*(((s+j+2).ascFactorial (f (s+j+1)) : ℝ)⁻¹) := by positivity
  have bd (N : ℕ) : ∑ j ∈ range N, (d:ℝ)*(((s+j+2).ascFactorial (f (s+j+1)) : ℝ)⁻¹) ≤ (d:ℝ)/k*(((s+2).ascFactorial k) : ℝ)⁻¹ := by
    apply (frozen_partial_bound hm d s k N hk bl).trans
    rw [mul_sub]
    have nn' : 0 ≤ (d:ℝ)/k*(((s+N+2).ascFactorial k) : ℝ)⁻¹ := by positivity
    linarith
  have sm := summable_of_sum_range_le nn bd
  exact ⟨sm, sm.tsum_le_of_sum_range_le bd⟩

/-- At lag-one returns the scaled tail lies in the interval (0,(n+1)/(n-1)]. -/
lemma lag_one_bounds {f : ℕ → ℕ} (hm : Monotone f) {n : ℕ} (hn : 4 ≤ n)
    (ret : f (n+1)=n) : Summable (fun j => (((n+1).ascFactorial n) : ℝ)*(((n+j+2).ascFactorial (f (n+j+1)) : ℝ)⁻¹)) ∧
    0 < (∑' j, (((n+1).ascFactorial n) : ℝ)*(((n+j+2).ascFactorial (f (n+j+1)) : ℝ)⁻¹)) ∧
    (∑' j, (((n+1).ascFactorial n) : ℝ)*(((n+j+2).ascFactorial (f (n+j+1)) : ℝ)⁻¹)) ≤ ((n:ℝ)+1)/((n:ℝ)-1) := by
  let k := n-1
  have hk : 0 < k := by dsimp [k]; omega
  have kl : k+1=n := by dsimp [k]; omega
  obtain ⟨sm,le⟩ := frozen_tail_bound hm (((n+1).ascFactorial n)) n k hk (by omega)
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have dg : (((n+1).ascFactorial n) : ℝ) = ((n:ℝ)+1)*((n+2).ascFactorial k) := by
    have h := denom_first n k
    rw [kl] at h
    exact_mod_cast h
  have val : (k:ℝ) = (n:ℝ)-1 := by exact_mod_cast (show (k:ℤ) = (n:ℤ)-1 by omega)
  have hden : (((n+2).ascFactorial k) : ℝ) ≠ 0 := by exact_mod_cast (denom_pos (n+1) k).ne'
  refine ⟨sm, sm.tsum_pos (fun j => by positivity) 0 ?_, le.trans_eq ?_⟩
  · exact mul_pos (by exact_mod_cast denom_pos n n) (inv_pos.mpr (by exact_mod_cast denom_pos _ _))
  · rw [dg,←val]; field_simp [kp.ne',hden]

/-- If the total sum is rational and all prefix denominators eventually divide the
chosen diagonal denominator, each summable scaled tail is an integer. -/
lemma eventually_tail_integer {f : ℕ → ℕ} (slow : ∀ᶠ i in atTop, f i ≤ i)
    (a : ℚ) (ha : (a:ℝ) = Erdos270.series f) :
    ∀ᶠ n in atTop, Summable (fun j => (((n+1).ascFactorial n) : ℝ)*(((n+j+2).ascFactorial (f (n+j+1)) : ℝ)⁻¹)) →
      ∃ z : ℤ, (∑' j, (((n+1).ascFactorial n) : ℝ)*(((n+j+2).ascFactorial (f (n+j+1)) : ℝ)⁻¹)) = (z:ℝ) := by
  obtain ⟨K,hK⟩ := prefix_clears f slow
  refine eventually_atTop.mpr ⟨K+a.den, fun n hn sm => ?_⟩
  obtain ⟨u,hu⟩ := le_dvd_diagonal a.den_pos (by omega : a.den ≤ n)
  have full : Summable (fun i => (((n+1).ascFactorial n) : ℝ)*(((i+2).ascFactorial (f (i+1)) : ℝ)⁻¹)) := by
    apply (summable_nat_add_iff n).mp
    simpa only [add_comm n] using sm
  obtain ⟨M,hM⟩ : ∑ i ∈ range n, (((n+1).ascFactorial n) : ℝ)*(((i+2).ascFactorial (f (i+1)) : ℝ)⁻¹) ∈ (Int.castRingHom ℝ).range :=
    sum_mem fun i hi => ⟨(((n+1).ascFactorial n) / ((i+2).ascFactorial (f (i+1))) : ℕ), by
      rw [eq_intCast, Int.cast_natCast, Nat.cast_div (hK n (by omega) i (mem_range.mp hi))
        (by exact_mod_cast (denom_pos (i+1) (f (i+1))).ne')]
      rfl⟩
  have parts := full.sum_add_tsum_nat_add n
  have total : (∑' j, (((n+1).ascFactorial n) : ℝ)*(((j+2).ascFactorial (f (j+1)) : ℝ)⁻¹)) = (((n+1).ascFactorial n) : ℝ) * a := by
    rw [tsum_mul_left, ← series_eq, ← ha]
  rw [total] at parts
  have hM' : (M : ℝ) = ∑ i ∈ range n, (((n+1).ascFactorial n) : ℝ)*(((i+2).ascFactorial (f (i+1)) : ℝ)⁻¹) := hM
  have h := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num a)
  have hD' : (((n+1).ascFactorial n) : ℝ) = a.den * u := by exact_mod_cast hu
  push_cast at h
  refine ⟨u*a.num-M, ?_⟩
  simp only [add_comm _ n] at parts
  push_cast
  linear_combination parts + hM' + (a : ℝ)*hD' + (u : ℝ)*h

/-- Every sufficiently late lag-one return in a rational example has exact tail one,
under the common diagonal denominator. -/
theorem lag_one_tail_one {f : ℕ → ℕ} (hm : Monotone f) (slow : ∀ᶠ i in atTop, f i ≤ i)
    (a : ℚ) (ha : (a:ℝ) = Erdos270.series f) :
    ∀ᶠ n in atTop, f (n+1)=n →
      (∑' j, (((n+1).ascFactorial n) : ℝ)*(((n+j+2).ascFactorial (f (n+j+1)) : ℝ)⁻¹)) = 1 := by
  filter_upwards [eventually_tail_integer slow a ha, eventually_ge_atTop 4] with n integral hn
  intro ret
  obtain ⟨sm,pos,le⟩ := lag_one_bounds hm hn ret
  obtain ⟨z,eq⟩ := integral sm
  rw [eq] at pos le
  have hreal : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hi : ((n:ℝ)+1)/((n:ℝ)-1) < 2 := by
    apply (div_lt_iff₀ (by linarith)).mpr; linarith
  have zpos : 0 < z := by exact_mod_cast pos
  have zlt : z < 2 := by exact_mod_cast le.trans_lt hi
  have z1 : z=1 := by omega
  have tail1 := eq.trans (show (z:ℝ)=1 by simp [z1])
  exact tail1

private lemma denom_double_base {m k : ℕ} (hk : k ≤ m+1) :
    ((m+1+1).ascFactorial k) ≤ 2*((m+1).ascFactorial k) := by
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < m+1)
  rw [← denom_first]
  change (m+1+k)*((m+1).ascFactorial k) ≤ _
  calc
    _ ≤ (2*(m+1))*((m+1).ascFactorial k) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

private lemma denom_shift_pow {s k : ℕ} (hk : k ≤ s+1) (L : ℕ) :
    ((s+L+1+1).ascFactorial k) ≤ 2^L*((s+2).ascFactorial k) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have step := denom_double_base (m:=s+L+1) (k:=k) (by omega)
    rw [show s+(L+1)+1 = s+L+1+1 by omega]
    calc
      _ ≤ 2*((s+L+1+1).ascFactorial k) := step
      _ ≤ 2*(2^L*((s+2).ascFactorial k)) := Nat.mul_le_mul_left 2 ih
      _ = _ := by rw [pow_succ]; ring

/-- A lag-one return followed by a jump within L steps has scaled tail below one
whenever 3*2^L ≤ n. This gives a logarithmically growing forced plateau. -/
lemma early_jump_tail_lt_one {f : ℕ → ℕ} (hm : Monotone f) {n L : ℕ} (hn : 4 ≤ n)
    (size : 3*2^L ≤ n) (ret : f (n+1)=n) (jump : n < f (n+L+1)) :
    (∑' j, (((n+1).ascFactorial n) : ℝ)*(((n+j+2).ascFactorial (f (n+j+1)) : ℝ)⁻¹)) < 1 := by
  let k := n-1
  have hk : 0 < k := by dsimp [k]; omega
  have kl : k+1=n := by dsimp [k]; omega
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have kn : (k:ℝ)+1=n := by exact_mod_cast kl
  have np : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have first := denom_first n k
  rw [kl] at first
  have start : (((n+1).ascFactorial n) : ℝ)/k*(((n+2).ascFactorial k) : ℝ)⁻¹ = ((n:ℝ)+1)/k := by
    have h : (((n+1).ascFactorial n) : ℝ)=((n:ℝ)+1)*((n+2).ascFactorial k) := by exact_mod_cast first
    rw [h]; field_simp [kp.ne',show (((n+2).ascFactorial k) : ℝ) ≠ 0 by exact_mod_cast (denom_pos _ _).ne']
  have stop : 3*((n+L+2).ascFactorial k) ≤ ((n+1).ascFactorial n) := by
    rw [first]
    calc
      _ ≤ 3*(2^L*((n+2).ascFactorial k)) := Nat.mul_le_mul_left _ (denom_shift_pow (by omega) L)
      _ = (3*2^L)*((n+2).ascFactorial k) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have radius : (3:ℝ)/k ≤ (((n+1).ascFactorial n) : ℝ)/k*(((n+L+2).ascFactorial k) : ℝ)⁻¹ := by
    have dpos : (0:ℝ)<((n+L+2).ascFactorial k) := by exact_mod_cast denom_pos _ _
    calc
      _ ≤ ((((n+1).ascFactorial n) : ℝ)/((n+L+2).ascFactorial k))/k := div_le_div_of_nonneg_right
        ((le_div_iff₀ dpos).mpr (by exact_mod_cast stop)) kp.le
      _ = _ := by ring
  have prefSum := frozen_partial_bound hm (((n+1).ascFactorial n)) n k L hk (by omega)
  rw [mul_sub,start] at prefSum
  obtain ⟨_,rem⟩ := frozen_tail_bound hm (((n+1).ascFactorial n)) (n+L) n (by omega) jump
  have bound : (((n+1).ascFactorial n) : ℝ)/n*(((n+L+2).ascFactorial n) : ℝ)⁻¹ ≤ 1/n := by
    have h : (((n+1).ascFactorial n) : ℝ) ≤ ((n+L+2).ascFactorial n) := by exact_mod_cast denom_mono_base (show n ≤ n+L+1 by omega) n
    have dpos : (0:ℝ) < ((n+L+2).ascFactorial n) := by exact_mod_cast denom_pos _ _
    calc
      _ = ((((n+1).ascFactorial n) : ℝ)/((n+L+2).ascFactorial n))/n := by ring
      _ ≤ 1/n := div_le_div_of_nonneg_right ((div_le_one dpos).mpr h) np.le
  have eqOne : ((n:ℝ)+1)/k - 3/k + 1/k = 1 := by
    field_simp [kp.ne']; linarith
  have gap : (1:ℝ)/n < 1/k := one_div_lt_one_div_of_lt kp (by linarith)
  have sm := (lag_one_bounds hm hn ret).1
  have parts := sm.sum_add_tsum_nat_add L
  have shift : (∑' j, (((n+1).ascFactorial n) : ℝ)*(((n+(j+L)+1+1).ascFactorial (f (n+(j+L)+1)) : ℝ)⁻¹)) =
      ∑' j, (((n+1).ascFactorial n) : ℝ)*((((n+L)+j+2).ascFactorial (f ((n+L)+j+1)) : ℝ)⁻¹) := tsum_congr fun j => by
    rw [show n+(j+L)=n+L+j by omega]
  rw [shift] at parts
  linarith [rem.trans bound]

/-- Under rationality the forced plateau after a lag-one return has at least every
length L satisfying 3·2^L ≤ n, uniformly in L. -/
theorem lag_one_long_plateau {f : ℕ → ℕ} (hm : Monotone f) (slow : ∀ᶠ i in atTop, f i ≤ i)
    (a : ℚ) (ha : (a:ℝ)=Erdos270.series f) :
    ∀ᶠ n in atTop, f (n+1)=n → ∀ L : ℕ, 3*2^L ≤ n → f (n+L+1)=n := by
  filter_upwards [lag_one_tail_one hm slow a ha, eventually_ge_atTop 4] with n h hn
  intro ret L size
  have tail := h ret
  apply le_antisymm _ (ret.symm.le.trans (hm (show n+1 ≤ n+L+1 by omega)))
  by_contra! jump
  have := early_jump_tail_lt_one hm hn size ret jump
  linarith

/-- Past a finite prefix, a rational sum cannot return to the diagonal. -/
theorem eventually_below_diagonal {f : ℕ → ℕ} (hm : Monotone f)
    (slow : ∀ᶠ i in atTop, f i ≤ i) (a : ℚ) (ha : (a:ℝ) = Erdos270.series f) :
    ∀ᶠ n in atTop, f (n+1) ≤ n := by
  filter_upwards [eventually_tail_integer slow a ha, eventually_ge_atTop 2] with n integral hn
  by_contra! jump
  obtain ⟨sm,bound⟩ := frozen_tail_bound hm (((n+1).ascFactorial n)) n n (by omega) (by omega)
  have pos : 0 < (∑' j : ℕ, (((n+1).ascFactorial n) : ℝ) * (((n+j+2).ascFactorial (f (n+j+1)) : ℝ)⁻¹)) :=
    sm.tsum_pos (fun j => by positivity) 0
      (mul_pos (by exact_mod_cast denom_pos n n)
        (inv_pos.mpr (by exact_mod_cast denom_pos (n+0+1) (f (n+0+1)))))
  have dn : (0:ℝ)<((n+2).ascFactorial n) := by exact_mod_cast denom_pos _ _
  have cmp : (((n+1).ascFactorial n) : ℝ) ≤ ((n+2).ascFactorial n) :=
    by exact_mod_cast denom_mono_base (show n ≤ n+1 by omega) n
  have small : (((n+1).ascFactorial n) : ℝ)/n*(((n+2).ascFactorial n) : ℝ)⁻¹ < 1 := by
    calc
      _ = ((((n+1).ascFactorial n) : ℝ)/((n+2).ascFactorial n))/n := by ring
      _ ≤ 1/n := div_le_div_of_nonneg_right ((div_le_one dn).mpr cmp) (by positivity)
      _ < 1 := (div_lt_one (by exact_mod_cast (show 0 < n by omega))).mpr
        (by exact_mod_cast (show 1 < n by omega))
  obtain ⟨z,hz⟩ := integral sm
  rw [hz] at pos bound
  have hnz : 0 < z := by exact_mod_cast pos
  have hlz : z < 1 := by exact_mod_cast bound.trans_lt small
  omega

theorem main : H1 → H2 → OMA.R_Erdos270_erdos_270_variants_monotone_R1.H1 := by
  intro lag permanent f hm unbounded slow
  rintro ⟨a,ha⟩
  have strict := eventually_below_diagonal hm slow a ha
  have necessary := (lag_one_tail_one hm slow a ha).and (lag_one_long_plateau hm slow a ha)
  have avoids := lag f hm unbounded strict (necessary.mono (fun _ h ret =>
    ⟨h.1 ret,h.2 ret⟩))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (strict.and avoids)
  apply permanent f hm unbounded _ ⟨a,ha⟩
  apply eventually_atTop.mpr
  refine ⟨N+1,?_⟩
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := hN m (by omega)
  change f (m+1) + 2 ≤ m+1
  omega

end OMA.R_Erdos270_erdos_270_variants_monotone_R1_H1_R1
