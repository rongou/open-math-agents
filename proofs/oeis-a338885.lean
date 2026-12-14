import OMAStatements.S_oeis_a338885
import Mathlib

-- Disproof of the A338885 conjecture "the smallest number in row n is A228286(n)".
-- Credit: @journeyseeker29-dotcom
-- Counterexample n = 655 = 21 * 31 + 2 * 2. The lattice rectangle with corner (0, 42) and edges
-- u = (651, -42), v = (4, 62) (u . v = 2604 - 2604 = 0) has vertices (0,42), (651,0), (655,62), (4,104):
-- it touches all four sides of the 655 x 104 rectangle, so 104 is in row 655. But A228286(655) = 115:
-- x + y*z < 105 with x*y + z = 655 forces x, y < 105, and a finite check excludes all of those.
-- In general row n = { pr + qt : pq + rt = n } (p, q, r, t >= 1) while A228286(n) is the case t = 1;
-- the first n where they differ is 655 (found by computer search; next 845, 909, 1019, ...).

namespace OMA.JsA338885Disproof

open OMA.S_oeis_a338885

lemma mem104 : (104 : ℕ) ∈ row 655 := by
  show Touches 655 104
  refine ⟨((0 : ℤ), (42 : ℤ)), ((651 : ℤ), (-42 : ℤ)), ((4 : ℤ), (62 : ℤ)), ?_⟩
  decide

set_option maxRecDepth 100000 in
lemma key : ∀ x < 105, ∀ y < 105, 0 < x → 0 < y → x * y < 655 →
    105 ≤ x + y * (655 - x * y) := by
  decide +kernel

lemma b655 : 105 ≤ b 655 := by
  have hne : (sums 655).Nonempty := ⟨655, 1, 1, 654, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  obtain ⟨x, y, z, hx, hy, hz, he, hs⟩ := Nat.sInf_mem hne
  unfold b
  rw [hs]
  by_contra hlt
  push Not at hlt
  have hyz : y ≤ y * z := Nat.le_mul_of_pos_right y hz
  have hx' : x < 105 := by omega
  have hy' : y < 105 := by omega
  have hxy : x * y < 655 := by omega
  have hz' : z = 655 - x * y := by omega
  have := key x hx' y hy' hx hy hxy
  rw [← hz'] at this
  omega

end OMA.JsA338885Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a338885.main) := by
  intro h
  have h1 := (h 655 (by norm_num)).1
  have hle : OMA.S_oeis_a338885.b 655 ≤ 104 := h1.2 OMA.JsA338885Disproof.mem104
  have := OMA.JsA338885Disproof.b655
  omega
