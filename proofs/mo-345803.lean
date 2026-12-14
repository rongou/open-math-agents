import OMAStatements.S_mo_345803
import Mathlib
open OMA.S_mo_345803

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345803.main) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let L (n : ℕ) (t : ℝ) := 1 / (1 + n * (t * (4 - t)) ^ 2)
  have hs n : ContDiff ℝ ⊤ (L n) := by fun_prop (disch := intro x; positivity)
  have hp n t : 0 < L n t := by positivity
  have bad r (hr : 0 < r) : ∃ n, ¬ ballInj (L n 1) r := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
    refine ⟨n, fun h => (hp n 1).ne (h 0 ⟨neg_lt_zero.2 hr, hr⟩ ⟨by linarith [hp n 1], (div_lt_iff₀ (by positivity)).2 ?_⟩ (by simp [expAt, (hp n 1).ne', AddCircle.coe_period]))⟩
    nlinarith [(div_lt_iff₀ hr).1 hn]
  rintro (⟨r, hr, h⟩ | h)
  · obtain ⟨n, hn⟩ := bad r hr
    exact hn (h _ (hs n) (hp n) (fun t => by simp only [L]; ring_nf) (by simp [L]))
  · have := h L hs hp ⟨1 / 2, by norm_num, fun n p x hx y hy e => ?_⟩ 1 one_pos
    · obtain ⟨r, hr, h⟩ := this; obtain ⟨m, hm⟩ := bad r hr; exact hm (h m)
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := -(1 / 2)) ⟨hx.1.le, by linarith [hx.2]⟩ ⟨hy.1.le, by linarith [hy.2]⟩).1 (by simpa [expAt, L] using e)
