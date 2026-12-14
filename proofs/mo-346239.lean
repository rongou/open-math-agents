import OMAStatements.S_mo_346239
import Mathlib

open Matrix Finset

def Q {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := ∑ i, ∑ j, x i * M i j * x j

def G (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := of fun i j => (Nat.gcd (i.val + 1) (j.val + 1) : ℝ)

def ind {n : ℕ} (e : ℕ) (i : Fin n) : ℝ := if e ∣ i.val + 1 then 1 else 0

lemma Qg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Q (G n ⊙ M) x = ∑ e ∈ range (n + 1), (e.totient : ℝ) * Q M (fun i => ind e i * x i) := by
  have hg (i j : Fin n) : G n i j = ∑ e ∈ range (n + 1), (e.totient : ℝ) * ind e i * ind e j := by
    have h := Nat.sum_totient (Nat.gcd (i.val + 1) (j.val + 1))
    rw [show (Nat.gcd (i.val + 1) (j.val + 1)).divisors = (range (n + 1)).filter
      (fun e => e ∣ i.val + 1 ∧ e ∣ j.val + 1) by
        ext e; simp [Nat.dvd_gcd_iff]
        exact fun h _ => by have := Nat.le_of_dvd (Nat.succ_pos _) h; omega, sum_filter] at h
    simp only [G, of_apply, ← h]
    push_cast
    exact sum_congr rfl fun e _ => by simp only [ind]; split_ifs <;> simp_all
  simp only [Q, hadamard_apply, hg, mul_sum, sum_mul]
  symm
  rw [sum_comm (s := range (n + 1))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := range (n + 1))]
  exact sum_congr rfl fun j _ => sum_congr rfl fun e _ => by simp only [ind]; split_ifs <;> ring

lemma Gs {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ x, 0 ≤ Q M x) (x : Fin n → ℝ) :
    0 ≤ Q (G n ⊙ M) x := by
  rw [Qg]; exact sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (hM _)

lemma Gp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ x, 0 ≤ Q M x) (hd : ∀ i, 0 < M i i)
    (x : Fin n → ℝ) (hx : x ≠ 0) : 0 < Q (G n ⊙ M) x := by
  rw [Qg]
  refine sum_pos' (fun e _ => mul_nonneg (Nat.cast_nonneg _) (hM _)) ?_
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hx
  obtain ⟨L, hL, hmax⟩ := (univ.filter fun i => x i ≠ 0).exists_max_image id ⟨i0, by simpa⟩
  have hy : (fun i => ind (L.val + 1) i * x i) = Pi.single L (x L) := funext fun i => by
    rcases eq_or_ne i L with rfl | hi
    · simp [ind]
    by_cases hxi : x i = 0
    · simp [hxi, hi]
    have h1 : i.val ≤ L.val := hmax i (by simpa)
    have h2 := Fin.val_ne_of_ne hi
    have : ¬ L.val + 1 ∣ i.val + 1 := fun h => by have := Nat.le_of_dvd i.val.succ_pos h; omega
    simp [ind, this, hi]
  refine ⟨L.val + 1, by simp, ?_⟩
  rw [hy]
  simp [Q, Pi.single_apply]
  nlinarith [hd L, mul_self_pos.2 (show x L ≠ 0 by simpa using hL)]

noncomputable def H (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => 2 / ((i + 1 : ℝ) * (j + 1) * ((i + 1) + (j + 1)))

lemma Hs {n : ℕ} (x : Fin n → ℝ) : 0 ≤ Q (H n) x := by
  have : ∫ t in (0 : ℝ)..1, 2 * t * (∑ i : Fin n, x i / (i + 1) * t ^ (i : ℕ)) ^ 2 = Q (H n) x := by
    simp_rw [sq, sum_mul_sum, mul_sum]
    rw [intervalIntegral.integral_finsetSum fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    refine sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    refine sum_congr rfl fun j _ => ?_
    simp only [H, of_apply, show ∀ t : ℝ, 2 * t * (x i / (i + 1) * t ^ (i : ℕ) * (x j / (j + 1) * t ^ (j : ℕ))) =
      2 * x i * x j / (i + 1) / (j + 1) * t ^ ((i : ℕ) + (j : ℕ) + 1) from fun t => by ring,
      intervalIntegral.integral_const_mul, integral_pow]
    field_simp
    push_cast
    ring
  rw [← this]
  exact intervalIntegral.integral_nonneg zero_le_one fun t ht => by have := ht.1; positivity

noncomputable def K (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := G n ⊙ (G n ⊙ (G n ⊙ H n))

lemma Kh (n : ℕ) : (K n).IsHermitian := by
  have hG : (G n).IsHermitian := IsHermitian.ext fun i j => by simp [G, Nat.gcd_comm]
  exact hG.hadamard (hG.hadamard (hG.hadamard (IsHermitian.ext fun i j => by simp only [H, of_apply, star_trivial]; ring)))

lemma Kpow {n : ℕ} (m : ℕ) : (of fun i j => K n i j ^ m).PosSemidef := by
  induction m with
  | zero =>
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨IsHermitian.ext fun i j => by simp, fun x => ?_⟩
    simp [dotProduct, mulVec, ← sum_mul]; nlinarith [sq_nonneg (∑ i, x i)]
  | succ m ih =>
    rw [show (of fun i j => K n i j ^ (m + 1)) = K n ⊙ (of fun i j => K n i j ^ m) by
      ext i j; simp [pow_succ, mul_comm]]
    refine PosSemidef.hadamard (posSemidef_iff_dotProduct_mulVec.2 ⟨Kh n, fun x => ?_⟩) ih
    simpa [Q, K, dotProduct, mulVec, mul_sum, mul_assoc] using Gs _ (Gs _ (Gs _ Hs)) x

theorem OMA.solution : type_of% @OMA.S_mo_346239.main := by
  intro n
  have e (i j : Fin n) : OMA.S_mo_346239.Z n i j = Real.exp (-1) * Real.exp (K n i j) := by
    rw [← Real.exp_add]
    simp only [OMA.S_mo_346239.Z, OMA.S_mo_346239.d, K, G, H, hadamard_apply, of_apply]
    congr 1
    push_cast
    field_simp
    ring
  have hpd : (OMA.S_mo_346239.Z n).PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨IsHermitian.ext fun i j => ?_, fun x hx => ?_⟩
    · rw [star_trivial, e, e]
      congr 2
      simpa using ((Kh n).apply j i).symm
    have hs : HasSum (fun m => ∑ i, ∑ j, x i * (K n i j ^ m / m.factorial) * x j)
        (∑ i, ∑ j, x i * Real.exp (K n i j) * x j) :=
      hasSum_sum fun i _ => hasSum_sum fun j _ => ((Real.exp_eq_exp_ℝ ▸
        NormedSpace.expSeries_div_hasSum_exp (K n i j)).mul_left _).mul_right _
    have h1 := le_hasSum hs 1 fun m _ => by
      have := (Kpow (n := n) m).dotProduct_mulVec_nonneg x
      simp only [dotProduct, mulVec, of_apply, star_trivial, mul_sum] at this
      rw [show (∑ i, ∑ j, x i * (K n i j ^ m / m.factorial) * x j) =
        (∑ i, ∑ j, x i * (K n i j ^ m * x j)) / m.factorial by simp only [sum_div]; congr! 2; ring]
      exact div_nonneg this (by positivity)
    have h2 := Gp _ (Gs _ (Gs _ Hs)) (fun i => by simp [G, H]; positivity) x hx
    simp only [dotProduct, mulVec, e, star_trivial, mul_sum] 
    rw [show ∑ i, ∑ j, x i * (Real.exp (-1) * Real.exp (K n i j) * x j) =
      Real.exp (-1) * ∑ i, ∑ j, x i * Real.exp (K n i j) * x j by simp only [mul_sum]; congr! 2; ring]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
    exact mul_pos (Real.exp_pos _) (h2.trans_le h1)
  exact ⟨hpd, hpd.isUnit⟩
