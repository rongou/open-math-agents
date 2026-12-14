import OMAStatements.S_mo_126017

open OMA.S_mo_126017

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_126017.main := by
  intro X _ μ α t c q v acc p dp R hα hq hp hqi hvi hq1 hacc hrel
  intro b w hR hR''
  have hb1 : b - 1 = (α - 1) / 2 := by simp only [b]; ring
  have hα1 : 1 + α ≠ 0 := by
    intro h
    apply hα
    have : α = -1 := by linarith
    subst this
    norm_num
  have hacc2 : ∫ x, (c * q x - ((α - 1) / 2) * (v x ^ 2 / q x)) ∂μ = 0 := by
    rw [← hacc]
    congr 1
    funext x
    linarith [hrel x]
  have hc : c = ((α - 1) / 2) * ∫ x, v x ^ 2 / q x ∂μ := by
    rw [integral_sub (hqi.const_mul c) (hvi.const_mul _), integral_const_mul,
      integral_const_mul, hq1] at hacc2
    linarith
  have hpt : ∀ x, w x * (q x ^ (b - 1) * acc x + (b - 1) * q x ^ (b - 2) * v x ^ 2)
      = c * (w x * q x ^ b) := by
    intro x
    have hqx := hq x
    have hax : acc x = c * q x - ((α - 1) / 2) * (v x ^ 2 / q x) := by linarith [hrel x]
    rw [Real.rpow_sub hqx, Real.rpow_sub hqx, Real.rpow_one, Real.rpow_two, hax, hb1]
    field_simp
    ring
  have hfun : (fun x => w x * (q x ^ (b - 1) * acc x + (b - 1) * q x ^ (b - 2) * v x ^ 2))
      = fun x => c * (w x * q x ^ b) := funext hpt
  rw [hR'', hfun, integral_const_mul, hR, hc]
  field_simp
  ring
