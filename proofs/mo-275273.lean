import OMAStatements.S_mo_275273
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

open OMA.S_mo_275273

theorem OMA.solution : type_of% @OMA.S_mo_275273.main := by
  intro n R g hn hR
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn0 := ne_of_gt hnpos
  have hR0 := ne_of_gt hR
  have first (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
      deriv (fun s => radialSol n R g (Function.update x i s)) t = t / (n : ℝ) := by
    let C : ℝ := ∑ j ∈ Finset.univ.erase i, (x j)^2
    have hs (s : ℝ) :
        (∑ j : Fin n, (Function.update x i s j)^2) = C + s^2 := by
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      · simp
    simp only [radialSol, hs]
    have hpow := HasDerivAt.pow (hasDerivAt_id' (x := t)) 2
    have hnum := HasDerivAt.sub_const (R^2) (HasDerivAt.const_add C hpow)
    have hquot := HasDerivAt.div_const hnum (2 * (n : ℝ))
    have h := HasDerivAt.sub_const (R / (n : ℝ)) (HasDerivAt.add_const g hquot)
    have hderiv : deriv (fun s : ℝ => (C + s^2 - R^2) / (2 * (n : ℝ)) + g - R / (n : ℝ))
        t = (↑(2 : ℕ) * t ^ (2 - 1) * 1) / (2 * (n : ℝ)) := HasDerivAt.deriv h
    rw [hderiv]
    norm_num
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have second (i : Fin n) :
        deriv (fun t => deriv (fun s => radialSol n R g (Function.update x i s)) t)
          (x i) = 1 / (n : ℝ) := by
      simp only [first]
      exact HasDerivAt.deriv (HasDerivAt.div_const (hasDerivAt_id' (x := x i)) (n : ℝ))
    simp only [second, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro x hx
    simp only [first]
    simp only [radialSol, hx, sub_self, zero_div, zero_add]
    have hsum :
        (∑ i : Fin n, (x i / (n : ℝ)) * (x i / R)) = R / (n : ℝ) := by
      calc
        _ = (∑ i : Fin n, (x i)^2) / ((n : ℝ) * R) := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [hx]; field_simp
    rw [hsum]
    ring
  · intro x hx
    simp only [radialSol, radialVel, hx, sub_self, zero_div, zero_add]
    ring
  · intro hn2 hg r hr
    let a : ℝ := ((n : ℝ) - 1) / (n : ℝ)
    have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have ha : 0 ≤ a := div_nonneg (by linarith) hnpos.le
    let q : ℝ := r / (n : ℝ)
    have hq : 0 < q := div_pos hr hnpos
    have hvel : radialVel n g r * q = g * q - q^2 - a := by
      dsimp [radialVel, q, a]
      field_simp
      <;> ring
    change g < 2 * Real.sqrt a at hg
    have hprod := mul_lt_mul_of_pos_right hg hq
    have hs := Real.sq_sqrt ha
    have hsq := sq_nonneg (q - Real.sqrt a)
    have hneg : radialVel n g r * q < 0 := by nlinarith
    exact neg_of_mul_neg_left hneg hq.le
  · intro hn2 hg
    let a : ℝ := ((n : ℝ) - 1) / (n : ℝ)
    have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have ha : 0 < a := div_pos (by linarith) hnpos
    change 2 * Real.sqrt a ≤ g at hg
    have hs := Real.sq_sqrt ha.le
    have hspos := Real.sqrt_pos.2 ha
    have hgpos : 0 < g := by linarith
    have hd : 0 ≤ (g / 2)^2 - a := by
      nlinarith [mul_nonneg (show 0 ≤ g / 2 - Real.sqrt a by linarith)
        (show 0 ≤ g / 2 + Real.sqrt a by linarith)]
    let d := Real.sqrt ((g / 2)^2 - a)
    have hd2 : d^2 = (g / 2)^2 - a := Real.sq_sqrt hd
    let q := g / 2 + d
    have hq : 0 < q := by
      dsimp [q, d]
      linarith [Real.sqrt_nonneg ((g / 2)^2 - a)]
    have hpoly : g * q - q^2 - a = 0 := by
      dsimp [q]
      nlinarith only [hd2]
    refine ⟨(n : ℝ) * q, mul_pos hnpos hq, ?_⟩
    have hvel : radialVel n g ((n : ℝ) * q) * q = g * q - q^2 - a := by
      dsimp only [radialVel, a]
      field_simp
      <;> ring
    exact (mul_eq_zero.mp (hvel.trans hpoly)).resolve_right (ne_of_gt hq)
