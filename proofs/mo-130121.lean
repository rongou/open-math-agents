import OMAStatements.S_mo_130121
import Mathlib

/-! At fixed radius one, the proposed center covers at most sixteen vertices in every
 dimension at least four, while the origin covers every unit vector. Thus the ratio is
 unbounded with dimension. The original disproof by @ivillar uses a different center
 and gives a nine-versus-eight example in dimension eight.
 Source: https://mathoverflow.net/questions/130121 -/

namespace CubeGap
open OMA.S_mo_130121 Finset

/-- A unit ball centered at a vertex contains every adjacent vertex. -/
theorem origin (n : ℕ) : n ≤ covered n 0 1 := by
  let e (i j : Fin n) := decide (i=j)
  have good (i : Fin n) : sqDist (e i) 0 = 1 := by
    simp [sqDist,e,ite_pow]
  change n ≤ (univ.filter _).card
  calc
    n = (univ : Finset (Fin n)).card := by simp
    _ ≤ _ := card_le_card_of_injOn e ?_ ?_
  · intro i _; exact mem_filter.mpr ⟨mem_univ _,by simp [good]⟩
  · intro i _ j _ eq
    simpa [e,eq_comm] using congrFun eq i

/-- A vertex in the proposed ball must vanish outside the first four coordinates. -/
theorem proposed {n : ℕ} (hn : 4 ≤ n) : covered n (halfCenter n 4) 1 ≤ 16 := by
  let o : Fin n := ⟨0,by omega⟩
  have zero {v : Fin n → Bool} (hv : sqDist v (halfCenter n 4) ≤ 1^2) (i : Fin n) (hi : 4 ≤ i.val) : v i=false := by
    by_contra! H
    have pair := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({o,i} : Finset (Fin n))) (f:=fun j => ((if v j then (1:ℝ) else 0)-halfCenter n 4 j)^2)
      (fun j _ _ => sq_nonneg _)
    have ho : o ≠ i := fun eq => by have eq' := congrArg Fin.val eq; dsimp [o] at eq'; omega
    have bound := pair.trans hv
    have eo : o.val<4 := by change 0<4; decide
    have ei : v i=true := by simpa using H
    simp only [sum_pair ho,halfCenter,if_neg (not_lt.mpr hi),if_pos eo,ei] at bound
    cases e : v o <;> norm_num [e] at bound
  change (univ.filter _).card ≤ 16
  calc
    _ ≤ (univ : Finset (Fin 4 → Bool)).card := by
      apply card_le_card_of_injOn (fun v (i:Fin 4) => v (Fin.castLE hn i)) (by simp)
      intro v hv w hw h
      funext i
      by_cases hi : i.val < 4
      · exact congrFun h ⟨_,hi⟩
      · rw [zero (mem_filter.mp hv).2 i (by omega),zero (mem_filter.mp hw).2 i (by omega)]
    _ = 16 := by simp

end CubeGap

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130121.main) := by
  intro claimed
  have h := claimed 17 1 (by norm_num) (by norm_num) 0
  norm_num at h
  have lo := CubeGap.origin 17
  have hi := CubeGap.proposed (n:=17) (by decide)
  omega
