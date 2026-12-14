import OMAReductions.R_Erdos686_erdos_686_variants_four_R3
import Mathlib.Analysis.Complex.ExponentialBounds

/-! An exact finite crossing test for consecutive products of ratio four. -/
namespace OMA.Erdos686Crossing

private def B (k n : ℕ) := (n+1).ascFactorial k

private def C (k d : ℕ) :=
  Nat.findGreatest (fun n => 4*B k n ≤ B k (n+d)) (k*d)

private theorem Bpos (k n : ℕ) : 0 < B k n := Nat.ascFactorial_pos _ _

private theorem scale (k a b u v : ℕ)
    (h : ∀ i < k, u*(a+i) ≤ v*(b+i)) :
    u^k * a.ascFactorial k ≤ v^k * b.ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hi := ih (fun i hi => h i (by omega))
    have hj := h k (by omega)
    simpa only [pow_succ, Nat.ascFactorial_succ, mul_assoc, mul_left_comm, mul_comm] using
      Nat.mul_le_mul hi hj

private theorem lower (k d : ℕ) (hk : 5 ≤ k) (hd : k ≤ d) :
    4*B k (d+k) ≤ B k (d+k+d) := by
  have hs := scale k (d+k+1) (d+k+d+1) 4 3 (by intro i hi; omega)
  have hp : 4*3^k ≤ 4^k := by
    clear hs hd
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ, pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_le_mul ih (by decide)
  apply Nat.le_of_mul_le_mul_left (c := 3^k) _ (by positivity)
  calc
      3^k * (4 * B k (d+k)) = (4*3^k) * B k (d+k) := by ring
      _ ≤ 4^k * B k (d+k) := Nat.mul_le_mul_right _ hp
      _ ≤ _ := hs

private theorem upper (k d n : ℕ) (hk : 0 < k) (hn : k*d ≤ n) :
    B k (n+d) < 4*B k n := by
  have hs := scale k (n+d+1) (n+1) k (k+1) (by intro i hi; nlinarith)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hpow : (1 / (k:ℝ) + 1)^k ≤ Real.exp 1 := by
    calc
      (1 / (k:ℝ) + 1)^k ≤ (Real.exp (1/k))^k := by
        gcongr
        exact Real.add_one_le_exp _
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; field_simp
  have hh : ((k:ℝ)+1)^k < 4*(k:ℝ)^k := by
    have hid : (k:ℝ)+1 = (1/k+1)*k := by field_simp; ring
    rw [hid, mul_pow]
    gcongr
    linarith [Real.exp_one_lt_three]
  have hhn : (k+1)^k < 4*k^k := by exact_mod_cast hh
  exact (Nat.mul_lt_mul_left (pow_pos hk k)).mp (by
    calc
      k^k * B k (n+d) ≤ (k+1)^k * B k n := hs
      _ < (4*k^k) * B k n := Nat.mul_lt_mul_of_pos_right hhn (Bpos ..)
      _ = _ := by ring)

private theorem step (k n : ℕ) :
    (n+1)*B k (n+1) = (n+1+k)*B k n := Nat.succ_ascFactorial _ _

private def Q (k d n : ℕ) : ℚ := (B k (n+d) : ℚ) / B k n

private theorem Qpos (k d n : ℕ) : 0 < Q k d n := by
  unfold Q
  exact div_pos (by exact_mod_cast Bpos ..) (by exact_mod_cast Bpos ..)

private theorem Qstep (k d n : ℕ) :
    Q k d n * ((n:ℚ)+1) * (n+d+k+1) =
    Q k d (n+1) * (n+d+1) * (n+k+1) := by
  have hx := step k n
  have hy := step k (n+d)
  have hx' : ((n:ℚ)+1)*B k (n+1) = (n+1+k)*B k n := by exact_mod_cast hx
  have hy' : ((n:ℚ)+d+1)*B k (n+1+d) = (n+d+1+k)*B k (n+d) := by
    rw [show n+1+d = n+d+1 by omega]
    exact_mod_cast hy
  unfold Q
  have hpos (t : ℕ) : (B k t : ℚ) ≠ 0 := by exact_mod_cast (Bpos k t).ne'
  field_simp [hpos]
  linear_combination (B k (n+d):ℚ) * ((n:ℚ)+d+k+1) * hx' -
    (B k n:ℚ) * ((n:ℚ)+k+1) * hy'

private theorem Qanti (k d : ℕ) (hk : 0 < k) (hd : 0 < d) :
    StrictAnti (Q k d) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  have hid := Qstep k d n
  have hp := Qpos k d (n+1)
  have hkd : 0 < (k:ℚ)*d := by positivity
  by_contra! h
  have hle := mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ ((n:ℚ)+1)*(n+d+k+1))
  nlinarith only [hid, hle, mul_pos hp hkd]

private theorem crossing (k d : ℕ) (hk : 5 ≤ k) (hd : k ≤ d) :
    4*B k (C k d) ≤ B k (C k d+d) ∧ B k (C k d+d) < 5*B k (C k d) := by
  let n := C k d
  have hb : d+k ≤ k*d := by nlinarith
  have hlo := lower k d hk hd
  have hge : d+k ≤ n := Nat.le_findGreatest hb hlo
  have htrue : 4*B k n ≤ B k (n+d) := Nat.findGreatest_spec (P := fun t => 4*B k t ≤ B k (t+d)) hb hlo
  have hub : n < k*d := by
    by_contra! h
    exact (upper k d n (by omega) h).not_ge htrue
  have hnext : B k (n+1+d) < 4*B k (n+1) := by
    exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun t => 4*B k t ≤ B k (t+d))
      (show n < n+1 by omega) (by omega : n+1 ≤ k*d))
  have hQ : Q k d (n+1) < 4 := by
    apply (div_lt_iff₀ (by exact_mod_cast Bpos k (n+1))).2
    exact_mod_cast hnext
  have hstep := Qstep k d n
  have hg : (d:ℚ)+k ≤ n := by exact_mod_cast hge
  have hc : 4*((n:ℚ)+d+1)*(n+k+1) ≤ 5*((n:ℚ)+1)*(n+d+k+1) := by
    nlinarith only [mul_self_nonneg ((d:ℚ)-k),
      mul_nonneg (show 0 ≤ (n:ℚ)-d-k by linarith) (show 0 ≤ (n:ℚ)+d+k by positivity),
      mul_nonneg (show 0 ≤ (n:ℚ)-d-k by linarith) (show 0 ≤ (d:ℚ)+k by positivity),
      (show 0 ≤ (d:ℚ)*k by positivity), (show 0 ≤ (n:ℚ) by positivity),
      (show 0 ≤ (d:ℚ) by positivity), (show 0 ≤ (k:ℚ) by positivity)]
  have hQn : Q k d n < 5 := by
    have hlt := mul_lt_mul_of_pos_right hQ
      (by positivity : 0 < ((n:ℚ)+d+1)*(n+k+1))
    exact (lt_of_mul_lt_mul_right (a := ((n:ℚ)+1)*(n+d+k+1)) (by
      nlinarith only [hstep, hc, hlt]) (by positivity))
  exact ⟨htrue, by exact_mod_cast (div_lt_iff₀ (by exact_mod_cast Bpos k n)).mp hQn⟩

private theorem unique (k d : ℕ) (hk : 5 ≤ k) (hd : k ≤ d)
    (t : ℕ) (he : 4*B k t = B k (t+d)) : t = C k d := by
  have hub : t < k*d := by
    by_contra! h
    exact (upper k d t (by omega) h).not_ge he.le
  have hle : t ≤ C k d := Nat.le_findGreatest hub.le he.le
  by_contra! hne
  have hlt := Qanti k d (by omega) (by omega) (lt_of_le_of_ne hle hne)
  have ht : Q k d t = 4 := by
    apply (div_eq_iff (by exact_mod_cast (Bpos k t).ne')).2
    exact_mod_cast he.symm
  have hn : 4 ≤ Q k d (C k d) := by
    apply (le_div_iff₀ (by exact_mod_cast Bpos k (C k d))).2
    exact_mod_cast (crossing k d hk hd).1
  linarith

namespace Six


private def P (t : ℕ) := (t+1)*(t+2)*(t+3)*(t+4)*(t+5)*(t+6)
private def A (t : ℕ) := 16*t^3+168*t^2+518*t+441
private def R (t : ℕ) := 756*t^2+5292*t+10161

private theorem identity (t : ℕ) : (A t)^2 = 256 * P t + R t := by
  unfold A P R
  ring

private theorem small : ∀ n : Fin 100, ∀ m : Fin 204, 4 * P n.val = P m.val → (n.val = 1 ∧ m.val = 2) := by
  decide +kernel

private theorem obstruction (n m : ℕ) (hdis : n+6 ≤ m) (he : 4 * P n = P m) : False := by
  have hmn : m < 2*n+3 := by
    by_contra! hc
    have hu : P (2*n+3) ≤ P m := by unfold P; gcongr
    have hl : 4 * P n < P (2*n+3) := by
      unfold P
      ring_nf
      omega
    omega
  by_cases hn : n < 100
  · obtain ⟨h1,h2⟩ := small ⟨n, hn⟩ ⟨m, by omega⟩ he
    simp at h1 h2
    omega
  have hr : R m < 4 * R n := by
    have hu : R m ≤ R (2*n+2) := by
      unfold R
      gcongr <;> omega
    have hl : R (2*n+2) < 4 * R n := by unfold R; ring_nf; omega
    omega
  have hsq : (A m)^2 < (2*A n)^2 := by
    rw [mul_pow, identity, identity, ← he]
    omega
  have ha : A m < 2*A n := by
    by_contra! hc
    exact hsq.not_ge (Nat.pow_le_pow_left hc 2)
  have hdiff : (A m)^2 + 2*A n ≤ (2*A n)^2 := by
    nlinarith only [Nat.mul_le_mul_left (A m) (show A m+1 ≤ 2*A n by omega),
      Nat.mul_le_mul_left (2*A n) (show A m+1 ≤ 2*A n by omega)]
  have hg : 4 * R n < 2 * A n := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 100 ≤ n by omega)
    unfold R A
    ring_nf
    omega
  rw [mul_pow, identity, identity, ← he] at hdiff
  omega

private theorem block (n : ℕ) : B 6 n = P n := by
  norm_num [B, P, Nat.ascFactorial]; ring

end Six

namespace Eight


private def P (t : ℕ) := (t+1)*(t+2)*(t+3)*(t+4)*(t+5)*(t+6)*(t+7)*(t+8)
private def A (t : ℕ) := t^4+18*t^3+111*t^2+270*t+204
private def R (t : ℕ) := 16*(2*t+9)^2

private theorem identity (t : ℕ) : (A t)^2 = P t + R t := by
  unfold A P R
  ring

private theorem small : ∀ n : Fin 8, ∀ m : Fin 18, 4 * P n.val ≠ P m.val := by
  decide +kernel

private theorem obstruction (n m : ℕ) (he : 4 * P n = P m) : False := by
  have hmn : m < 2*n+3 := by
    by_contra! hc
    have hu : P (2*n+3) ≤ P m := by unfold P; gcongr
    have hl : 4 * P n < P (2*n+3) := by
      unfold P
      ring_nf
      omega
    omega
  by_cases hn : n < 8
  · exact small ⟨n, hn⟩ ⟨m, by omega⟩ he
  have hr : R m < 4 * R n := by
    have hu : R m ≤ R (2*n+2) := by
      unfold R
      gcongr; omega
    have hl : R (2*n+2) < 4 * R n := by unfold R; ring_nf; omega
    omega
  have hsq : (A m)^2 < (2*A n)^2 := by
    rw [mul_pow, identity, identity, ← he]
    omega
  have ha : A m < 2*A n := by
    by_contra! hc
    exact hsq.not_ge (Nat.pow_le_pow_left hc 2)
  have hdiff : (A m)^2 + 2*A n ≤ (2*A n)^2 := by
    nlinarith only [Nat.mul_le_mul_left (A m) (show A m+1 ≤ 2*A n by omega),
      Nat.mul_le_mul_left (2*A n) (show A m+1 ≤ 2*A n by omega)]
  have hg : 4 * R n < 2 * A n := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ n by omega)
    unfold R A
    ring_nf
    omega
  rw [mul_pow, identity, identity, ← he] at hdiff
  omega

private theorem block (n : ℕ) : B 8 n = P n := by
  norm_num [B, P, Nat.ascFactorial]; ring

end Eight

namespace Twelve


private def P (t : ℕ) := (t+1)*(t+2)*(t+3)*(t+4)*(t+5)*(t+6)*(t+7)*(t+8)*(t+9)*(t+10)*(t+11)*(t+12)
private def A (t : ℕ) := 2*t^6+78*t^5+1196*t^4+9126*t^3+35945*t^2+67431*t+44343
private def R (t : ℕ) := 81*(429*t^4+11154*t^3+105183*t^2+424866*t+620929)

private theorem identity (t : ℕ) : (A t)^2 = 4 * P t + R t := by
  unfold A P R
  ring

private theorem small : ∀ n : Fin 200, ∀ m : Fin 260, 4 * P n.val = P m.val → (n.val = 3 ∧ m.val = 4) := by
  decide +kernel

private theorem obstruction (n m : ℕ) (hdis : n+12 ≤ m) (he : 4 * P n = P m) : False := by
  let q := n / 4
  have hnu : n ≤ 4*q+3 := by dsimp [q]; omega
  have hnl : 4*q ≤ n := by dsimp [q]; omega
  have hmn : m < 5*q+9 := by
    by_contra! hc
    have hu : P (5*q+9) ≤ P m := by unfold P; gcongr
    have hv : P n ≤ P (4*q+3) := by unfold P; gcongr
    have hl : 4 * P (4*q+3) < P (5*q+9) := by
      unfold P
      ring_nf
      omega
    omega
  by_cases hn : n < 200
  · obtain ⟨h1,h2⟩ := small ⟨n, hn⟩ ⟨m, by omega⟩ he
    simp at h1 h2
    omega
  have hr : R m < 4 * R n := by
    have hu : R m ≤ R (5*q+8) := by unfold R; gcongr <;> omega
    have hv : R (4*q) ≤ R n := by unfold R; gcongr
    have hl : R (5*q+8) < 4 * R (4*q) := by
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 50 ≤ q by omega)
      rw [hu]
      unfold R
      ring_nf
      omega
    omega
  have hsq : (A m)^2 < (2*A n)^2 := by
    rw [mul_pow, identity, identity, ← he]
    omega
  have ha : A m < 2*A n := by
    by_contra! hc
    exact hsq.not_ge (Nat.pow_le_pow_left hc 2)
  have hdiff : (A m)^2 + 2*A n ≤ (2*A n)^2 := by
    nlinarith only [Nat.mul_le_mul_left (A m) (show A m+1 ≤ 2*A n by omega),
      Nat.mul_le_mul_left (2*A n) (show A m+1 ≤ 2*A n by omega)]
  have hg : 4 * R n < 2 * A n := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 200 ≤ n by omega)
    unfold R A
    ring_nf
    omega
  rw [mul_pow, identity, identity, ← he] at hdiff
  omega

private theorem block (n : ℕ) : B 12 n = P n := by
  norm_num [B, P, Nat.ascFactorial]; ring

end Twelve

end OMA.Erdos686Crossing

open OMA.Erdos686Crossing

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_four_R3.H1 := by
  intro k d hk hd
  refine ⟨(crossing k d hk hd).1, (crossing k d hk hd).2, ?_⟩
  intro t he
  change 4*B k t = B k (t+d) at he
  refine ⟨unique k d hk hd t he, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Six.block, Six.block] at he
    exact Six.obstruction t (t+d) (by omega) he
  · rintro rfl
    rw [Eight.block, Eight.block] at he
    exact Eight.obstruction t (t+d) he
  · rintro rfl
    rw [Twelve.block, Twelve.block] at he
    exact Twelve.obstruction t (t+d) (by omega) he
