import OMAStatements.S_oeis_a001156

-- Problem: Asymptotics of the number of partitions into squares (A001156)
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a001156.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A001156

open Finset
open OMA.S_oeis_a001156 (a)

def q0 {J : ℕ} (i : Fin J) : ℕ := (i.val + 1)^2

theorem q1 (J : ℕ) : Function.Injective (@q0 J) := by
  intro i j h
  apply Fin.ext
  change (i.val+1)^2 = (j.val+1)^2 at h
  nlinarith

def q2 {J D : ℕ} (v : Fin J → Fin (D+1)) : ℕ :=
  ∑ i, (v i).val * q0 i

def q3 {J D : ℕ} (v : Fin J → Fin (D+1)) : Multiset ℕ :=
  (univ : Finset (Fin J)).val.bind fun i => Multiset.replicate (v i).val (q0 i)

theorem q4 {J D : ℕ} (v : Fin J → Fin (D+1)) :
    (q3 v).sum = q2 v := by
  unfold q3
  rw [Multiset.sum_bind]
  simp only [Multiset.sum_replicate, nsmul_eq_mul]
  rfl

theorem q5 {J D : ℕ} (v : Fin J → Fin (D+1)) {n : ℕ}
    (h : n ∈ q3 v) : ∃ i : Fin J, n = q0 i := by
  obtain ⟨i, _, hm⟩ := Multiset.mem_bind.mp h
  exact ⟨i, Multiset.eq_of_mem_replicate hm⟩

theorem q6 {J D : ℕ} (v : Fin J → Fin (D+1)) (i : Fin J) :
    (q3 v).count (q0 i) = (v i).val := by
  unfold q3
  rw [Multiset.count_bind]
  change (∑ j : Fin J, (Multiset.replicate (v j).val (q0 j)).count (q0 i)) = _
  simp [Multiset.count_replicate, (q1 J).eq_iff]

def q7 {J D : ℕ} (v : Fin J → Fin (D+1)) {n : ℕ}
    (h : q2 v = n) : Nat.Partition n where
  parts := q3 v
  parts_pos := by
    intro n hn
    obtain ⟨j, rfl⟩ := q5 v hn
    unfold q0
    positivity
  parts_sum := (q4 v).trans h

theorem q8 (J D n : ℕ) :
    ((univ : Finset (Fin J → Fin (D+1))).filter (fun v => q2 v = n)).card ≤ a n := by
  classical
  let s := (univ : Finset (Fin J → Fin (D+1))).filter (fun v => q2 v = n)
  let q := (univ : Finset (Nat.Partition n)).filter fun p => ∀ k ∈ p.parts, IsSquare k
  change s.card ≤ q.card
  let f (v : s) : q := by
    have hv : q2 v.val = n := (mem_filter.mp v.property).2
    refine ⟨q7 v.val hv, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro k hk
    obtain ⟨i, rfl⟩ := q5 v.val hk
    exact ⟨i.val+1, by simp [q0, pow_two]⟩
  apply card_le_card_of_injective (f := f)
  intro v w h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hp := congrArg (fun z : q => z.val.parts.count (q0 i)) h
  change (q3 v.val).count (q0 i) = (q3 w.val).count (q0 i) at hp
  simpa only [q6] using hp

theorem q9 (J D : ℕ) (t : ℝ) :
    (∏ i : Fin J, ∑ d : Fin (D+1), Real.exp (-t * (q0 i : ℝ)) ^ d.val) ≤
      ∑ n ∈ range ((∑ i : Fin J, D * q0 i) + 1),
        (a n : ℝ) * Real.exp (-t * n) := by
  classical
  let s := (univ : Finset (Fin J → Fin (D+1)))
  let q := range ((∑ i : Fin J, D * q0 i) + 1)
  have hq (v : Fin J → Fin (D+1)) (_ : v ∈ s) : q2 v ∈ q := by
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Finset.sum_le_sum
    intro i _
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (v i).isLt)
  rw [Fintype.prod_sum]
  calc
    _ = ∑ v ∈ s, Real.exp (-t * (q2 v : ℝ)) := by
      apply Finset.sum_congr rfl
      intro v _
      simp only [← Real.exp_nat_mul, ← Real.exp_sum, q2, Nat.cast_sum, Nat.cast_mul,
        Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ n ∈ q, ∑ v ∈ s with q2 v = n, Real.exp (-t * (n : ℝ)) :=
      (Finset.sum_fiberwise_of_maps_to' hq (fun n : ℕ => Real.exp (-t * n))).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n _
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast q8 J D n)
        (Real.exp_nonneg _)

open Filter Topology

theorem q10 {t B : ℝ} (ht : 0 < t)
    (hB : ∀ N : ℕ, ∑ n ∈ range N, (a n : ℝ) * Real.exp (-t * n) ≤ B)
    (J M : ℕ) :
    ∑ m ∈ range M, (∑ k ∈ range J,
      Real.exp (-(t * ((m : ℝ) + 1)) * ((k : ℝ) + 1)^2)) / ((m : ℝ) + 1) ≤ Real.log B := by
  classical
  let q (i : Fin J) := Real.exp (-t * (q0 i : ℝ))
  have hpos (i : Fin J) : 0 < q i := Real.exp_pos _
  have hlt (i : Fin J) : q i < 1 := by
    apply Real.exp_lt_one_iff.mpr
    have hs : 0 < q0 i := by unfold q0; positivity
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (Nat.cast_pos.mpr hs)
  have hp : (∏ i, (1 - q i)⁻¹) ≤ B := by
    apply le_of_tendsto' (x := atTop) (f := fun D : ℕ =>
      ∏ i : Fin J, ∑ d ∈ range (D+1), (q i) ^ d)
    · apply tendsto_finsetProd
      intro i _
      exact (hasSum_geometric_of_lt_one (hpos i).le (hlt i)).tendsto_sum_nat.comp
        (tendsto_add_atTop_nat 1)
    · intro D
      simpa only [Fin.sum_univ_eq_sum_range, q] using (q9 J D t).trans (hB _)
  have hi (i : Fin J) : 0 < (1 - q i)⁻¹ := inv_pos.mpr (sub_pos.mpr (hlt i))
  have hlog := Real.log_le_log (Finset.prod_pos fun i _ => hi i) hp
  rw [Real.log_prod (fun i _ => (hi i).ne')] at hlog
  apply le_trans _ hlog
  calc
    _ = ∑ m ∈ range M, ∑ i : Fin J, q i ^ (m+1) / ((m : ℝ)+1) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [← Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← Real.exp_nat_mul]
      congr 1
      simp [q0]
      ring
    _ = ∑ i : Fin J, ∑ m ∈ range M, q i ^ (m+1) / ((m : ℝ)+1) := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.log_inv]
      have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := q i)
        (by rw [abs_of_pos (hpos i)]; exact hlt i)
      rw [← h.tsum_eq]
      exact h.summable.sum_le_tsum _ (fun n _ => by positivity)

end A001156

namespace A001156

open Finset

def q11 (n : ℕ) : ℕ := Nat.sqrt (10^20 / (n+1)^3)

def q12 : ℕ → ℕ
  | 0 => 0
  | n+1 => q12 n + q11 n

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem q13 : 25498599000 ≤ q12 1023 := by decide +kernel

noncomputable def q14 (n : ℕ) : ℝ := 1 / (((n : ℝ)+1) * Real.sqrt ((n : ℝ)+1))
noncomputable def q15 (n : ℕ) : ℝ := 2 / Real.sqrt ((n : ℝ)+1)

theorem q16 (n : ℕ) : (q11 n : ℝ) / 10^10 ≤ q14 n := by
  have hnat : q11 n ^ 2 * (n+1)^3 ≤ 10^20 :=
    (Nat.mul_le_mul_right _ (Nat.sqrt_le' _)).trans (Nat.div_mul_le_self _ _)
  have hr : (q11 n : ℝ)^2 * ((n:ℝ)+1)^3 ≤ 10^20 := by exact_mod_cast hnat
  have hs := Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)
  have hpow : ((q11 n : ℝ) * (((n:ℝ)+1) * Real.sqrt ((n:ℝ)+1)))^2 ≤ (10^10:ℝ)^2 := by
    rw [mul_pow, mul_pow, hs]
    convert hr using 1 <;> ring
  have h := le_of_sq_le_sq hpow (by positivity)
  unfold q14
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa using h

theorem q17 (N : ℕ) :
    (q12 N : ℝ) / 10^10 ≤ ∑ n ∈ range N, q14 n := by
  induction N with
  | zero => simp [q12]
  | succ N ih =>
    rw [q12, Nat.cast_add, add_div, sum_range_succ]
    exact add_le_add ih (q16 N)

theorem q18 (n : ℕ) : q15 n - q15 (n+1) ≤ q14 n := by
  let x : ℝ := n+1
  let s := Real.sqrt x
  let r := Real.sqrt (x+1)
  have hx : 0 < x := by dsimp [x]; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hx
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hss : s^2 = x := Real.sq_sqrt hx.le
  have hrr : r^2 = x+1 := Real.sq_sqrt (by positivity)
  have hsr : s ≤ r := Real.sqrt_le_sqrt (by linarith)
  have hid : (r-s)*(r+s) = 1 := by nlinarith [hrr,hss]
  change 2 / s - 2 / Real.sqrt (((n+1 : ℕ):ℝ)+1) ≤ 1 / (x*s)
  push_cast
  change 2 / s - 2 / r ≤ 1 / (x*s)
  field_simp
  apply (le_of_mul_le_mul_right _ (show 0 < r+s by positivity))
  nlinarith only [congrArg (fun a : ℝ => a*x) hid, hss, hrr,
    mul_nonneg hs.le (sub_nonneg.mpr hsr), mul_nonneg hr.le (sub_nonneg.mpr hsr)]

theorem q19 (N R : ℕ) :
    q15 N - q15 (N+R) ≤ ∑ n ∈ range R, q14 (N+n) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    have h := q18 (N+R)
    change q15 N - q15 (N+R+1) ≤ _
    linarith

theorem q20 : ∃ M : ℕ, (2.3151 : ℝ) <
    ∑ m ∈ range M, (Real.sqrt Real.pi / (2*Real.sqrt ((m:ℝ)+1)))/((m:ℝ)+1) := by
  let R : ℕ := 999999998976
  refine ⟨1023+R, ?_⟩
  have hhead := q17 1023
  have hu : (25498599000:ℝ) ≤ (q12 1023 : ℝ) := by exact_mod_cast q13
  have htail := q19 1023 R
  have ha : q15 1023 = 2 / 32 := by norm_num [q15, Real.sqrt_eq_iff_mul_self_eq]
  have hb : q15 (1023+R) = 2 / 1000000 := by
    norm_num [R,q15, Real.sqrt_eq_iff_mul_self_eq]
  rw [ha,hb] at htail
  have htotal : (2.61235:ℝ) ≤ ∑ n ∈ range (1023+R), q14 n := by
    rw [sum_range_add]
    linarith
  have hpi : (1.77245:ℝ) ≤ Real.sqrt Real.pi := by
    apply Real.le_sqrt_of_sq_le
    linarith only [Real.pi_gt_d6]
  have heq : (∑ m ∈ range (1023+R),
      (Real.sqrt Real.pi / (2*Real.sqrt ((m:ℝ)+1)))/((m:ℝ)+1)) =
      (Real.sqrt Real.pi / 2) * ∑ m ∈ range (1023+R), q14 m := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro m _
    unfold q14
    rw [div_eq_mul_inv (1 : ℝ), mul_inv_rev]
    ring
  rw [heq]
  calc
    (2.3151:ℝ) < (1.77245 / 2) * 2.61235 := by norm_num
    _ ≤ _ := mul_le_mul (by linarith) htotal (by norm_num) (by positivity)

end A001156

namespace A001156

open Filter Finset Real MeasureTheory
open OMA.S_oeis_a001156 (a)

theorem q21 {c α β : ℝ} (hc : 0 < c)
    (ha : |α - 1.16022| ≤ 5e-6) (hb : |β - 3.30716| ≤ 5e-6)
    (h : Tendsto (fun n : ℕ => (a n : ℝ) /
        (c * (n : ℝ)^(-α) * exp (β * (n : ℝ)^((1 : ℝ)/3)))) atTop (nhds 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (a n : ℝ) ≤ C * exp (3.307165 * (n : ℝ)^((1 : ℝ)/3)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_lt_const (show (1:ℝ) < 2 by norm_num))
  let A : ℝ := ∑ n ∈ range (N+1), (a n : ℝ)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨A+2*c, by linarith, fun n => ?_⟩
  have hx : 0 ≤ (n : ℝ)^((1:ℝ)/3) := Real.rpow_nonneg (by positivity) _
  have hx' : 1 ≤ exp (3.307165 * (n : ℝ)^((1:ℝ)/3)) := Real.one_le_exp (by positivity)
  by_cases hn : n ≤ N
  · have hnA : (a n : ℝ) ≤ A := Finset.single_le_sum (f := fun i : ℕ => (a i : ℝ))
        (fun i _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega : n < N+1))
    exact hnA.trans ((by linarith : A ≤ A+2*c).trans (le_mul_of_one_le_right (by linarith) hx'))
  · have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hα := (abs_le.mp ha).1
    have hβ := (abs_le.mp hb).2
    have hp := Real.rpow_le_one_of_one_le_of_nonpos hn' (by linarith : -α ≤ 0)
    have he : exp (β * (n : ℝ)^((1:ℝ)/3)) ≤ exp (3.307165 * (n : ℝ)^((1:ℝ)/3)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx)
    have hd : 0 < c * (n : ℝ)^(-α) * exp (β * (n : ℝ)^((1:ℝ)/3)) :=
      mul_pos (mul_pos hc (Real.rpow_pos_of_pos (by linarith) _)) (Real.exp_pos _)
    have ht := (div_lt_iff₀ hd).mp (hN n (by omega))
    calc
      _ ≤ (2*c*((n:ℝ)^(-α))) * exp (β * (n:ℝ)^((1:ℝ)/3)) := by linarith
      _ ≤ (A+2*c) * exp (3.307165 * (n:ℝ)^((1:ℝ)/3)) :=
        mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ 2*c)])
          he (Real.exp_nonneg _) (by linarith)

theorem q22 {n L : ℝ} (hn : 0 ≤ n) (hL : 0 < L) :
    3.307165*n^((1:ℝ)/3) - n/L^2 ≤ 2.315*L - (1/(100000*L^2))*n := by
  let x := n^((1:ℝ)/3)/L
  have hx : 0 ≤ x := div_nonneg (Real.rpow_nonneg hn _) hL.le
  have hc : (n^((1:ℝ)/3))^3 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn]
    norm_num
  have hpoly : 3.307165*x - 0.99999*x^3 ≤ 2.315 := by
    nlinarith [mul_nonneg (sq_nonneg (x-1.049956)) (show 0 ≤ x+2*1.049956 by linarith)]
  have hs := mul_le_mul_of_nonneg_right hpoly hL.le
  dsimp [x] at hs
  field_simp [ne_of_gt hL] at hs ⊢
  nlinarith [mul_pos (sq_pos_of_pos hL) hL]

theorem q23 {C L : ℝ} (hC : 0 < C) (hL : 0 < L)
    (h : ∀ n : ℕ, (a n : ℝ) ≤ C * exp (3.307165*(n:ℝ)^((1:ℝ)/3))) (N : ℕ) :
    ∑ n ∈ range N, (a n : ℝ)*exp (-(1/L^2)*n) ≤
      C * exp (2.315*L) * (1+100000*L^2) := by
  let y := 1/(100000*L^2)
  have hy : 0 < y := by dsimp [y]; positivity
  have hq : exp (-y) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy)
  have hsgeom := hasSum_geometric_of_lt_one (Real.exp_nonneg (-y)) hq
  have hsum := hsgeom.summable.sum_le_tsum (range N) (fun n _ => pow_nonneg (Real.exp_nonneg _) n)
  rw [hsgeom.tsum_eq] at hsum
  have hg : (1-exp (-y))⁻¹ ≤ 1+100000*L^2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    rw [Real.exp_neg]
    have hmul : 100000*L^2 * y = 1 := by dsimp [y]; field_simp
    have he := Real.add_one_le_exp y
    have h1 : 1 + 100000*L^2 ≤ (100000*L^2)*exp y := by
      nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ 100000*L^2 by positivity)]
    field_simp [ne_of_gt (Real.exp_pos y)]
    nlinarith
  calc
    _ ≤ ∑ n ∈ range N, (C * exp (2.315*L)) * exp (-y)^n := by
      apply sum_le_sum
      intro n _
      calc
        _ ≤ (C * exp (3.307165*(n:ℝ)^((1:ℝ)/3))) * exp (-(1/L^2)*n) :=
          mul_le_mul_of_nonneg_right (h n) (Real.exp_nonneg _)
        _ ≤ _ := by
          rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
          apply mul_le_mul_of_nonneg_left _ hC.le
          apply Real.exp_le_exp.mpr
          convert q22 (Nat.cast_nonneg n) hL using 1 <;> ring
    _ = (C*exp (2.315*L)) * ∑ n ∈ range N, exp (-y)^n := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum.trans hg) (by positivity)

theorem q24 {u : ℝ} (hu : 0 < u) :
    Summable (fun k : ℕ => exp (-u * ((k:ℝ)+1)^2)) ∧
    sqrt (π / u)/2-1 ≤ ∑' k : ℕ, exp (-u * ((k:ℝ)+1)^2) := by
  let f := fun x : ℝ => exp (-u*x^2)
  have hanti : AntitoneOn f (Set.Ici 0) := by
    intro x hx y hy hxy
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx hxy 2) (neg_nonpos.mpr hu.le)
  have hs := hanti.summable_of_integrableOn_Ioi_zero (integrable_exp_neg_mul_sq hu).integrableOn
    (fun x _ => Real.exp_nonneg _)
  have hi := hanti.integral_le_tsum hs (fun x _ => Real.exp_nonneg _)
  change (∫ x in Set.Ioi (0:ℝ), exp (-u*x^2)) ≤ _ at hi
  rw [integral_gaussian_Ioi, hs.tsum_eq_zero_add] at hi
  have hs' := (summable_nat_add_iff 1).mpr hs
  simp only [f, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero, Nat.cast_add, Nat.cast_one] at hi hs'
  exact ⟨hs', by linarith⟩

theorem q25 (L : ℝ) (hL : 0 < L) (B : ℝ) (M : ℕ)
    (h : ∀ J : ℕ, ∑ m ∈ range M, (∑ k ∈ range J,
        exp (-((1/L^2)*((m:ℝ)+1))*((k:ℝ)+1)^2)) / ((m:ℝ)+1) ≤ log B) :
    L * (∑ m ∈ range M, (sqrt π / (2*sqrt ((m:ℝ)+1))) / ((m:ℝ)+1)) -
      (∑ m ∈ range M, 1/((m:ℝ)+1)) ≤ log B := by
  let u (m : ℕ) := (1/L^2)*((m:ℝ)+1)
  have hu (m : ℕ) : 0 < u m := by dsimp [u]; positivity
  have hG := fun m => q24 (hu m)
  have hlim : (∑ m ∈ range M, (∑' k : ℕ, exp (-u m * ((k:ℝ)+1)^2))/((m:ℝ)+1)) ≤ log B := by
    apply le_of_tendsto' (f := fun J : ℕ => ∑ m ∈ range M, (∑ k ∈ range J,
      exp (-u m*((k:ℝ)+1)^2)) / ((m:ℝ)+1)) (x := atTop)
    · exact tendsto_finsetSum _ fun m _ => (hG m).1.hasSum.tendsto_sum_nat.div_const _
    · exact h
  apply le_trans _ hlim
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro m _
  have hs : sqrt (π/u m)/2 = L * (sqrt π/(2*sqrt ((m:ℝ)+1))) := by
    dsimp [u]
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by positivity : 0 ≤ 1/L^2),
      Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one, Real.sqrt_sq hL.le]
    field_simp
  have hg := (hG m).2
  rw [hs] at hg
  calc
    _ = (L*(sqrt π/(2*sqrt ((m:ℝ)+1))) - 1)/((m:ℝ)+1) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hg (by positivity)

theorem q26 {C K H : ℝ} (hC : 0 < C) (hK : 2.315 < K)
    (h : ∀ L : ℝ, 0 < L → L*K - H ≤ log (C*exp (2.315*L)*(1+100000*L^2))) : False := by
  let d := K - 2.315
  have hd : 0 < d := sub_pos.mpr hK
  have ht := tendsto_exp_mul_div_rpow_atTop 2 d hd
  obtain ⟨L,hL,hB⟩ := ((eventually_gt_atTop (1:ℝ)).and
    (ht.eventually (eventually_gt_atTop (100001 * C * exp H)))).exists
  simp only [Real.rpow_two] at hB
  have hL' : 0 < L := by linarith
  have hlog := h L hL'
  have hpos : 0 < 1+100000*L^2 := by positivity
  rw [Real.log_mul (mul_pos hC (Real.exp_pos _)).ne' hpos.ne',
      Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hsmall : d*L ≤ log C + H + log (1+100000*L^2) := by dsimp [d]; linarith
  have he := Real.exp_le_exp.mpr hsmall
  rw [Real.exp_add, Real.exp_add, Real.exp_log hC, Real.exp_log hpos] at he
  have hb := (lt_div_iff₀ (sq_pos_of_pos hL')).mp hB
  nlinarith [mul_nonneg (mul_pos hC (Real.exp_pos H)).le
    (show 0 ≤ L^2-1 by nlinarith [sq_nonneg (L-1)])]

end A001156

open A001156 Finset Real
open OMA.S_oeis_a001156 (a)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a001156.main) := by
  rintro ⟨c, α, β, hc, _, hβ, hα, h⟩
  obtain ⟨C, hC, henv⟩ := q21 hc hα hβ h
  obtain ⟨M, hM⟩ := q20
  apply q26 hC (lt_trans (by norm_num : (2.315:ℝ) < 2.3151) hM)
    (H := ∑ m ∈ range M, 1 / ((m:ℝ)+1))
  intro L hL
  apply q25 L hL
  intro J
  exact q10 (by positivity) (q23 hC hL henv) J M
