import OMAStatements.S_mo_515092
import Mathlib

-- Disproof: the pentagon (0,0), (8,0), (6,8), (4,1), (2,8) is simple and counterclockwise, its only
-- reflex vertex is (4,1), every convex vertex has an acute triangle, and the angle at (6,8) is not right.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_515092
open OMA.S_mo_515092

/-- The pentagon (0,0), (8,0), (6,8), (4,1), (2,8), indices mod 5. -/
def W (i : ℕ) : ℝ × ℝ :=
  match i % 5 with
  | 0 => (0, 0)
  | 1 => (8, 0)
  | 2 => (6, 8)
  | 3 => (4, 1)
  | _ => (2, 8)

lemma W_periodic (i : ℕ) : W (i + 5) = W i := by
  simp only [W, Nat.add_mod_right]

lemma W_simple : SimplePolygon 5 W := by
  refine ⟨W_periodic, ?_, ?_, ?_, ?_⟩
  · intro i j hij hj h0
    rw [Set.disjoint_left]
    rintro z ⟨a, b, ha, hb, hab, rfl⟩ ⟨c, d, hc, hd, hcd, h⟩
    have hi : i < j := by omega
    interval_cases j <;> interval_cases i <;> simp_all [W, Prod.ext_iff] <;> nlinarith
  · intro i hi
    rintro z ⟨⟨a, b, ha, hb, hab, rfl⟩, ⟨c, d, hc, hd, hcd, h⟩⟩
    rw [Set.mem_singleton_iff]
    interval_cases i <;> simp_all [W, Prod.ext_iff] <;> constructor <;> nlinarith
  · intro i hi
    interval_cases i <;> norm_num [W, cross]
  · norm_num [Finset.sum_range_succ, W]

lemma W_ears : ∀ i < 5, Ear 5 W i → ¬ Obtuse (W i) (W (i + 1)) (W (i + 2)) := by
  intro i hi hE
  interval_cases i
  · norm_num [Obtuse, dot, W]
  · norm_num [Obtuse, dot, W]
  · have := hE.1
    norm_num [cross, W] at this
  · norm_num [Obtuse, dot, W]
  · norm_num [Obtuse, dot, W]

end OMA.P_mo_515092

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_515092.main) := by
  intro h
  have := h 5 OMA.P_mo_515092.W (by norm_num) OMA.P_mo_515092.W_simple OMA.P_mo_515092.W_ears 1
    (by norm_num)
  norm_num [OMA.S_mo_515092.dot, OMA.P_mo_515092.W] at this
