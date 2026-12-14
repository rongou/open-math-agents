import OMAStatements.S_mo_396391
import Mathlib
open scoped ContDiff
open OMA.S_mo_396391
private theorem nz {n} {z : V n} (h : z ≠ 0) : normSq z ≠ 0 := by
  intro he
  apply h
  funext i
  have hr := congrArg Complex.re he
  have hr' : ∑ j, ((z j).re ^ 2 + (z j).im ^ 2) = 0 := by
    simpa [normSq, Complex.re_sum, Complex.mul_re, Complex.star_def, pow_two] using hr
  have hi := Finset.single_le_sum (f := fun j : I n => (z j).re ^ 2 + (z j).im ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  apply Complex.ext <;> simp <;> nlinarith [sq_nonneg (z i).re, sq_nonneg (z i).im]
private theorem scaleN {n} (z : V n) (c : ℂ) : normSq (c • z) = (star c * c) * normSq z := by
  simp only [normSq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, star_mul]
  apply Finset.sum_congr rfl
  intros; ring
private theorem sconj {n} (i : I n) : ContDiff ℝ ∞ (fun z : V n => star (z i)) := by
  change ContDiff ℝ ∞ (fun z : V n => Complex.conjCLE (z i))
  exact Complex.conjCLE.contDiff.comp (by fun_prop)
private theorem smoothN {n} : ContDiff ℝ ∞ (normSq (n := n)) := by
  unfold normSq
  have H := @sconj n
  fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_396391.main := by
  intro n hn
  classical
  refine ⟨?_, ?_, by intros; rfl⟩
  · intro k i
    refine ⟨?_, ?_, ?_⟩
    · intro j
      unfold form
      have Hk := (sconj k).contDiffOn (s := {z | z ≠ 0})
      have Hj := (sconj j).contDiffOn (s := {z | z ≠ 0})
      have hs := (smoothN (n := n)).contDiffOn (s := {z | z ≠ 0})
      have H0 : ∀ z ∈ ({z : V n | z ≠ 0}), normSq z ≠ 0 := fun _ hz => nz hz
      have Hi : ContDiff ℝ ∞ (fun z : V n => z i) := by fun_prop
      have hd : ContDiffOn ℝ ∞ (fun z : V n => (normSq z)⁻¹) {z | z ≠ 0} := by
        have hc : ContDiffOn ℂ ∞ (fun w : ℂ => w⁻¹) {w | w ≠ 0} := contDiffOn_id.inv (fun _ hw => hw)
        fun_prop
      simp only [div_eq_mul_inv]
      exact (Hk.mul hd).mul (contDiffOn_const.sub (Hi.contDiffOn.mul (Hj.mul hd)))
    · intro z hz
      simp only [form, mul_assoc, ← Finset.mul_sum]
      have he : ∑ j, ((if i = j then (1:ℂ) else 0) - z i * (star (z j) / normSq z)) * z j = 0 := by
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        have hh (j : I n) : z i * (star (z j) / normSq z) * z j = z i / normSq z * (star (z j) * z j) := by ring
        simp only [hh, ← Finset.mul_sum]
        change z i - z i / normSq z * normSq z = 0
        field_simp [nz hz] <;> ring
      rw [he, mul_zero]
    · intro c hc z hz j
      simp only [form, scaleN, Pi.smul_apply, smul_eq_mul, star_mul]
      have hs : star c ≠ 0 := by simpa using hc
      field_simp [hc, hs, nz hz] <;> ring
  · intro a ha
    refine ⟨?_, ?_⟩
    · intro k i
      refine ⟨(by unfold coeff; exact (by fun_prop : ContDiff ℝ ∞ (fun z : V n => z k)).contDiffOn.mul (ha.1 i)), ?_⟩
      intro c hc z hz
      simp [coeff, ha.2.2 c hc z hz] <;> field_simp <;> ring
    · intro z hz j
      have hinner (k : I n) : ∑ i, coeff k i a z * form k i z j = (z k * star (z k) / normSq z) * a z j := by
        have he (i : I n) : coeff k i a z * form k i z j = (z k * star (z k) / normSq z) * (a z i * (if i = j then 1 else 0) - (a z i * z i) * (star (z j) / normSq z)) := by unfold coeff form; ring
        simp [he, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ha.2.1 z hz, mul_ite]
      simp only [hinner, ← Finset.sum_mul, ← Finset.sum_div]
      have hh : ∑ k, z k * star (z k) = normSq z := by simp [normSq, mul_comm]
      rw [hh, div_self (nz hz), one_mul]
