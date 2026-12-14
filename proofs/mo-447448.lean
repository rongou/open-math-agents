import OMAStatements.S_mo_447448

/-
Crux: For every universe u, every type M : Type u with a topology, every
cochain a : Cochain M (ZMod 2) 1 with coboundary a = 0, and every singular
triangle s : Simplex M 2, we have bockstein a s = cup a a s.
The three edge values of s have even signed sum. Lifting the values to
ZMod 4, taking the signed sum, and dividing its representative by two
gives the product of the front and back edge values in ZMod 2.
-/

open OMA.S_mo_447448

universe u

private theorem triangle_arithmetic (x y z : ZMod 2) (h : z - y + x = 0) :
    (((z.val : ZMod 4) - (y.val : ZMod 4) + (x.val : ZMod 4)).val / 2 : ℕ) =
      (x * z).val := by
  revert x y z
  decide

private theorem bockstein_eq_square {M : Type u} [TopologicalSpace M]
    (a : Cochain M (ZMod 2) 1) (ha : coboundary a = 0) : bockstein a = cup a a := by
  funext s
  have hs : a (face s 0) - a (face s 1) + a (face s 2) = 0 := by
    simpa [coboundary, Fin.sum_univ_three, sub_eq_add_neg] using congrFun ha s
  have hf : face s 2 = front 1 1 s := by
    unfold face front
    apply congrArg (fun f => restrictSimplex f s)
    funext i
    fin_cases i <;> decide
  have hb : face s 0 = back 1 1 s := by
    unfold face back
    apply congrArg (fun f => restrictSimplex f s)
    funext i
    fin_cases i <;> decide
  have h := congrArg (fun k : ℕ => (k : ZMod 2)) (triangle_arithmetic _ _ _ hs)
  simpa [bockstein, cup, coboundary, Fin.sum_univ_three, sub_eq_add_neg, hf, hb] using h

theorem OMA.solution : type_of% @OMA.S_mo_447448.main := by
  intro M _ _ _ _ c _ surface a ha
  rw [bockstein_eq_square a ha.1]
