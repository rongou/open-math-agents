import OMAStatements.S_arxiv_1910_04459
import Mathlib

namespace OMA.S_arxiv_1910_04459

lemma cnt_up (S : Multiset ℤ) (x : ℤ) : (S.map (fun y => y + 1)).count x = S.count (x - 1) := by
  have h : x = (x - 1) + 1 := by ring
  conv_lhs => rw [h]
  exact Multiset.count_map_eq_count' _ _ (add_left_injective 1) _

lemma cnt_down (S : Multiset ℤ) (x : ℤ) : (S.map (fun y => y - 1)).count x = S.count (x + 1) := by
  have h : x = (x + 1) - 1 := by ring
  conv_lhs => rw [h]
  exact Multiset.count_map_eq_count' _ _ (sub_left_injective) _

lemma cup (A B : Multiset ℤ) (x : ℤ) :
    (up A B).count x = (A.count x - B.count x) + min (A.count (x - 1)) (B.count (x - 1)) := by
  simp only [up, Multiset.count_add, Multiset.count_sub, cnt_up, Multiset.count_inter]

lemma cdown (A B : Multiset ℤ) (x : ℤ) :
    (down A B).count x = (A.count x - B.count x) + min (A.count (x + 1)) (B.count (x + 1)) := by
  simp only [down, Multiset.count_add, Multiset.count_sub, cnt_down, Multiset.count_inter]

theorem sol : type_of% @OMA.S_arxiv_1910_04459.main := by
  intro A B C D
  constructor
  · rintro ⟨rfl, rfl⟩
    constructor <;> ext x <;> rw [cdown, cup, cup, cup, cup] <;>
      simp only [add_sub_cancel_right] <;> omega
  · rintro ⟨rfl, rfl⟩
    constructor <;> ext x <;> rw [cup, cdown, cdown, cdown, cdown] <;>
      simp only [sub_add_cancel] <;> omega

end OMA.S_arxiv_1910_04459

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_04459.main := OMA.S_arxiv_1910_04459.sol
