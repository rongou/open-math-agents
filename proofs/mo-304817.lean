import OMAStatements.S_mo_304817
import Mathlib
open OMA.S_mo_304817

set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304817.main) := by
  intro h
  let d := Real.sqrt 33
  have hd : 0 < d := Real.sqrt_pos.2 (by norm_num)
  have hd2 : d^2 = 33 := Real.sq_sqrt (by norm_num)
  let x : Fin 3 → ℝ := ![5/d,2/d,2/d]
  let z : Fin 3 → ℤ := ![2,1,0]
  have hz : normSq z = 5 := by decide
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have ha : admissible (Real.sqrt 5) z := by simp [admissible,hz,hr]
  obtain ⟨y,hy,hm,t,ht,hty⟩ := h 3 x (Real.sqrt 5) (by simp [x, Fin.sum_univ_three]; field_simp; nlinarith) hp ⟨z,ha⟩
  let a := y 0
  let b := y 1
  let c := y 2
  have hn : normSq y = a^2+b^2+c^2 := by simp [normSq,Fin.sum_univ_three,a,b,c,add_assoc]
  have hN := hy.2
  rw [hr] at hN
  have hI : a^2+b^2+c^2 ≤ 5 := by exact_mod_cast hn ▸ hN
  have he := hm z ha
  have hP : 0 < Real.sqrt (normSq y : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hy.1)
  have hS := Real.sq_sqrt (show 0 ≤ (normSq y : ℝ) from by exact_mod_cast hy.1.le)
  simp [score,hz,Fin.sum_univ_three,x,z] at he
  field_simp [hd.ne', hp.ne', hP.ne'] at he
  change _ ≤ _ at he
  have hsq : (12*Real.sqrt (normSq y : ℝ))^2 ≤ (((5*a+2*b+2*c : ℤ):ℝ)*Real.sqrt 5)^2 := by
    apply pow_le_pow_left₀ (by positivity) _ 2
    push_cast
    dsimp [a,b,c]
    nlinarith
  rw [mul_pow,mul_pow,hS,hr,hn] at hsq
  have hi : 144*(a^2+b^2+c^2) ≤ (5*a+2*b+2*c)^2*5 := by exact_mod_cast hsq
  have v0 := abs_le.mp (hty 0)
  have v1 := abs_le.mp (hty 1)
  have v2 := abs_le.mp (hty 2)
  change -_ ≤ t*(5/d)-(a:ℝ) ∧ _ ≤ _ at v0
  change -_ ≤ t*(2/d)-(b:ℝ) ∧ _ ≤ _ at v1
  change -_ ≤ t*(2/d)-(c:ℝ) ∧ _ ≤ _ at v2
  have bd (k : ℤ) (hk : k^2 ≤ 5) : -2 ≤ k ∧ k ≤ 2 := by
    constructor <;> by_contra! hh
    · have hh' : k ≤ -3 := by omega
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show k+3 ≤ 0 by omega) (show k-3 ≤ 0 by omega)]
    · have hh' : 3 ≤ k := by omega
      nlinarith [mul_nonneg (show 0 ≤ k-3 by omega) (show 0 ≤ k+3 by omega)]
  obtain ⟨a₁,a₂⟩ := bd a (by nlinarith [sq_nonneg b,sq_nonneg c])
  obtain ⟨b₁,b₂⟩ := bd b (by nlinarith [sq_nonneg a,sq_nonneg c])
  obtain ⟨c₁,c₂⟩ := bd c (by nlinarith [sq_nonneg b,sq_nonneg a])
  have hnon := hy.1
  rw [hn] at hnon
  change -_ ≤ t*(5/d)-(a:ℝ) ∧ t*(5/d)-(a:ℝ) ≤ 1/2 at v0
  change -_ ≤ t*(2/d)-(b:ℝ) ∧ t*(2/d)-(b:ℝ) ≤ 1/2 at v1
  change -_ ≤ t*(2/d)-(c:ℝ) ∧ t*(2/d)-(c:ℝ) ≤ 1/2 at v2
  have hs := div_nonneg ht hd.le
  clear_value a b c
  clear * - a₁ a₂ b₁ b₂ c₁ c₂ hi hI hnon v0 v1 v2 hs
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at * <;> simp only [div_eq_mul_inv] at * <;> linarith
