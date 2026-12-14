import OMAStatements.S_mo_444875
import Mathlib

open OMA.S_mo_444875 in
theorem OMA.solution : type_of% @OMA.S_mo_444875.main := by
  intro n W y x
  let f z i := bit (y i) * W.mulVec (bit ∘ z) i
  let S z i := decide (0 < f z i)
  let T z i := decide (0 ≤ f z i)
  have hf z : feasible W y z (S z) (T z) := fun _ => ⟨of_decide_eq_true, of_decide_eq_true⟩
  have hs z : score (S z) (T z) + loss W y z = 4 * n := by
    rw [score, loss, ← Finset.sum_add_distrib]
    trans ∑ _ : Fin n, (4 : ℝ)
    · refine Finset.sum_congr rfl fun i _ => ?_
      cases hy : y i <;> simp [S, T, f, bit, sign0, hy] <;> split_ifs <;> linarith
    · simp [mul_comm]
  have hb z U V (h : feasible W y z U V) : score U V ≤ score (S z) (T z) :=
    Finset.sum_le_sum fun i _ => by
      have ⟨h1, h2⟩ := h i
      cases hU : U i <;> cases hV : V i <;> simp [S, T, f, hU, hV, h1, h2] <;>
        split_ifs <;> linarith
  exact ⟨fun hm => ⟨S x, T x, hf x, fun z U V h => by linarith [hb z U V h, hs x, hs z, hm z]⟩,
    fun ⟨U, V, h, hm⟩ z => by linarith [hm z (S z) (T z) (hf z), hb x U V h, hs x, hs z]⟩
