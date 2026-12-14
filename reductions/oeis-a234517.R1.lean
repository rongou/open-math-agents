import OMAStatements.S_oeis_a234517
import Mathlib

/-!
The alpha records form a subset of the exponent records after removing 2, 4
and 6. The correction separating the two ratios is decreasing. A discrepancy
can be certified by finitely many comparisons: the harmonic series bounds
the divisor sum, giving the explicit upper envelope 1+2/sqrt(log n).
-/

namespace OMA.R_oeis_a234517_R1

open OMA.S_oeis_a234517 ArithmeticFunction Finset

private theorem lower_sigma {n : ℕ} (hn : 1 < n) : n+1 ≤ sigma 1 n := by
  rw [sigma_one_apply]
  have sub : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩
  have upper := Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) sub
  simpa [Nat.ne_of_gt hn, Ne.symm (Nat.ne_of_gt hn), Nat.add_comm] using upper

private theorem prime_alpha {p : ℕ} (hp : p.Prime) : alpha p=0 := by
  have hs : sigma 1 p=p+1 := by
    simp [sigma_one_apply,hp.divisors,Ne.symm hp.ne_one,add_comm]
  simp [alpha,hs]

private theorem nonnegative_alpha {k : ℕ} (hk : 1 < k) : 0 ≤ alpha k := by
  have hs : (k:ℝ)+1 ≤ (sigma 1 k:ℕ) := by exact_mod_cast lower_sigma hk
  have den : 0 < (k:ℝ)+1 := by positivity
  exact div_nonneg (Real.log_nonneg ((one_le_div den).mpr hs))
    (Real.log_nonneg (by exact_mod_cast hk.le))

private theorem decompose {n : ℕ} (hn : 1 < n) : exponent n =
    1 + alpha n + Real.log (1+1/(n:ℝ)) / Real.log n := by
  have h : (1:ℝ) < n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have hs : (0:ℝ) < (sigma 1 n:ℕ) := by exact_mod_cast (show 0 < sigma 1 n from lt_of_lt_of_le (by omega) (lower_sigma hn))
  have hlog := Real.log_pos h
  have algebra : 1+1/(n:ℝ) = ((n:ℝ)+1)/n := by field_simp
  rw [exponent,alpha,algebra,Real.log_div hs.ne' (by positivity),Real.log_div (by positivity) hn0]
  field_simp
  ring

private theorem correction_decreases {k m : ℕ} (hk : 1 < k) (hm : k ≤ m) :
    Real.log (1+1/(m:ℝ))/Real.log m ≤ Real.log (1+1/(k:ℝ))/Real.log k := by
  have hk0 : (1:ℝ) < k := by exact_mod_cast hk
  have hkm : (k:ℝ) ≤ m := by exact_mod_cast hm
  have reciprocal : 1/(m:ℝ) ≤ 1/(k:ℝ) := one_div_le_one_div_of_le (by linarith) hkm
  have num : Real.log (1+1/(m:ℝ)) ≤ Real.log (1+1/(k:ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have low : 0 ≤ Real.log (1+1/(m:ℝ)) :=
    Real.log_nonneg (by linarith [show (0:ℝ) ≤ 1/m by positivity])
  have den := Real.log_le_log (by linarith : (0:ℝ) < k) hkm
  exact (div_le_div_of_nonneg_left low (Real.log_pos hk0) den).trans
    (div_le_div_of_nonneg_right num (Real.log_pos hk0).le)

theorem nested_above_six {k : ℕ} (hk : 6 < k)
    (record : ∀ m > k, composite m → alpha m ≤ alpha k) :
    ∀ m ≥ k, exponent m ≤ exponent k := by
  intro m hm
  have hsmall : alpha m ≤ alpha k := by
    rcases eq_or_lt_of_le hm with rfl | lt
    · exact le_rfl
    by_cases hp : m.Prime
    · rw [prime_alpha hp]
      exact nonnegative_alpha (by omega)
    · exact record m lt ⟨by omega,hp⟩
  rw [decompose (by omega : 1 < m),decompose (by omega : 1 < k)]
  linarith [correction_decreases (by omega : 1 < k) hm]

def H1 : Prop := ∀ n : ℕ, 1 < n →
  ((sigma 1 n : ℕ):ℝ) ≤ n*(1+Real.log n)

/-- A finite certificate of a missed exponent record. The last inequality
on B certifies all comparisons beyond B. -/
def H2 : Prop := ∃ k m B : ℕ, 6 < k ∧ k < m ∧ composite m ∧ alpha k < alpha m ∧
  k ≤ B ∧ (∀ n, k ≤ n → n ≤ B → exponent n ≤ exponent k) ∧
  1+2/Real.sqrt (Real.log B) ≤ exponent k

theorem harmonic_bound : H1 := by
  intro n hn
  have hn0 : n≠0 := by omega
  have subset : n.divisors ⊆ Finset.Icc 1 n := fun d hd =>
    Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1⟩
  have eq : ((sigma 1 n : ℕ):ℝ) = (n:ℝ)*∑ d ∈ n.divisors, ((d:ℝ)⁻¹) := by
    rw [sigma_one_apply,Nat.cast_sum,Finset.mul_sum]
    rw [← Nat.sum_div_divisors n (fun d : ℕ => (d:ℝ))]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Nat.cast_div (Nat.mem_divisors.mp hd).1 (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne' : (d:ℝ)≠0),div_eq_mul_inv]
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Finset.sum_le_sum_of_subset_of_nonneg subset (fun i _ _ => by positivity)).trans
  simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log n

private theorem envelope (bound : H1) {n : ℕ} (hn : 1 < n) :
    exponent n ≤ 1 + 2 / Real.sqrt (Real.log n) := by
  let L := Real.log n
  have hp : (1:ℝ) < n := by exact_mod_cast hn
  have pos : 0 < L := Real.log_pos hp
  have sqpos : 0 < Real.sqrt L := Real.sqrt_pos.mpr pos
  have square := Real.sq_sqrt pos.le
  have estimate : Real.log (1+L) ≤ 2*Real.sqrt L := by
    apply (Real.log_le_iff_le_exp (by linarith)).mpr
    rw [two_mul,Real.exp_add]
    have approx := Real.add_one_le_exp (Real.sqrt L)
    have pow := mul_self_le_mul_self (by positivity : 0 ≤ Real.sqrt L+1) approx
    nlinarith only [pow,square,sqpos]
  have hs : 0 < ((sigma 1 n : ℕ):ℝ) := by
    exact_mod_cast (show 0 < sigma 1 n from lt_of_lt_of_le (by omega) (lower_sigma hn))
  have top := Real.log_le_log hs (bound n hn)
  change Real.log ((sigma 1 n : ℕ):ℝ) ≤ Real.log ((n:ℝ)*(1+L)) at top
  rw [Real.log_mul (by linarith) (by linarith)] at top
  change Real.log ((sigma 1 n : ℕ):ℝ)/L ≤ 1+2/Real.sqrt L
  apply (div_le_iff₀ pos).mpr
  have scaled : (1+2/Real.sqrt L)*L = L+2*Real.sqrt L := by
    field_simp
    nlinarith only [square]
  rw [scaled]
  exact top.trans (add_le_add_right estimate L)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234517.main := by
  rintro bound ⟨k,m,B,hk,hm,cm,cross,kB,finite,cut⟩ eq
  have lhs : k ∈ {k : ℕ | 6 < k ∧ ∀ n ≥ k, exponent n ≤ exponent k} := by
    refine ⟨hk,?_⟩
    intro n hn
    by_cases small : n ≤ B
    · exact finite n hn small
    have blog : 0 < Real.log B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
    have lb := Real.log_le_log (by exact_mod_cast (show 0 < B by omega) : (0:ℝ) < B)
      (by exact_mod_cast (show B ≤ n by omega) : (B:ℝ) ≤ n)
    exact (envelope bound (by omega : 1 < n)).trans ((add_le_add_right
      (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (Real.sqrt_pos.mpr blog)
        (Real.sqrt_le_sqrt lb)) 1).trans cut)
  rw [eq] at lhs
  exact (not_lt_of_ge (lhs.2 m hm cm)) cross

end OMA.R_oeis_a234517_R1
