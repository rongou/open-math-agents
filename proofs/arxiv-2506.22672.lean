import OMAStatements.S_arxiv_2506_22672
import Mathlib

namespace OMA.Aux2506

open OMA.S_arxiv_2506_22672

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma noPair (F : Flag (V := V)) (hQ : QuasiKahler F) (hG : GriffithsSemipositive F)
    (x y : V) (hx : x ∈ F.positive) (hy : y ∈ F.positive) (hs : x + y ∈ F.roots)
    (hc : F.centralWeight (x + y) ≠ 0) : x - y ∈ F.roots := by
  classical
  by_contra hd
  have hcurv := F.curvature_eq x hx y hy hs hc hd
  have hbs := F.bracket_pos x hx y hy hs hc
  have hmy : 0 < F.metric y :=
    F.metric_pos y (F.positive_roots y hy).1 (F.positive_roots y hy).2
  have hmx : 0 < F.metric x :=
    F.metric_pos x (F.positive_roots x hx).1 (F.positive_roots x hx).2
  have hdf : diagonalFactor F.positive F.metric x y < 1 := by
    unfold diagonalFactor
    split_ifs with hp
    · rw [hQ x hx y hy hp, div_lt_one (by linarith)]
      linarith
    · norm_num
  have hneg : (F.curvature x x y y).re < 0 := by
    rw [hcurv]
    have h1 : (diagonalFactor F.positive F.metric x y - 1) * F.bracketSquare x y < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hbs
    exact mul_neg_of_neg_of_pos h1 hmy
  have hG' := hG (fun v => if v = x then 1 else 0) (fun v => if v = y then 1 else 0)
  have hstar : ∀ (w z : V), star (if w = z then (1 : ℂ) else 0) = if w = z then 1 else 0 := by
    intro w z
    split_ifs <;> simp
  simp only [hstar, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hx, hy, if_true] at hG'
  linarith

lemma noDiff (F : Flag (V := V)) (hQ : QuasiKahler F) (hG : GriffithsSemipositive F)
    (x y : V) (hx : x ∈ F.positive) (hy : y ∈ F.positive) (hd : x - y ∈ F.roots)
    (hcd : F.centralWeight (x - y) ≠ 0)
    (hxx : inner ℝ x x = F.shortLengthSquared) (hyy : inner ℝ y y = F.shortLengthSquared)
    (hxy : inner ℝ x y = -F.shortLengthSquared / 2) : False := by
  have hs := F.short_pos
  have hxr := F.positive_roots x hx
  have hyr := F.positive_roots y hy
  have hyx : inner ℝ y x = inner ℝ x y := real_inner_comm _ _
  rcases F.orientation (x - y) hd hcd with h | h
  · have e0 : y + (x - y) = x := by abel
    have hr : y - (x - y) ∈ F.roots :=
      noPair F hQ hG y (x - y) hy h (by rw [e0]; exact hxr.1) (by rw [e0]; exact hxr.2)
    have hb := (F.root_bounds _ hr).2
    have e : lengthSquared (y - (x - y))
        = 4 * inner ℝ y y - 4 * inner ℝ x y + inner ℝ x x := by
      simp only [lengthSquared, inner_sub_left, inner_sub_right, hyx]
      ring
    rw [e] at hb
    linarith
  · have e0 : x + -(x - y) = y := by abel
    have hr : x - -(x - y) ∈ F.roots :=
      noPair F hQ hG x (-(x - y)) hx h (by rw [e0]; exact hyr.1) (by rw [e0]; exact hyr.2)
    have hb := (F.root_bounds _ hr).2
    have e : lengthSquared (x - -(x - y))
        = 4 * inner ℝ x x - 4 * inner ℝ x y + inner ℝ y y := by
      simp only [lengthSquared, inner_sub_left, inner_sub_right, inner_neg_left,
        inner_neg_right, hyx]
      ring
    rw [e] at hb
    linarith

end OMA.Aux2506

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_22672.main := by
  intro V _ _ F hQ hG a ha b hb hab hcw
  by_contra hnp
  have hc : -(a + b) ∈ F.positive := by
    rcases F.orientation (a + b) hab hcw with h | h
    · exact absurd h hnp
    · exact h
  have har := F.positive_roots a ha
  have hbr := F.positive_roots b hb
  have ea : a + -(a + b) = -b := by abel
  have eb : b + -(a + b) = -a := by abel
  have h1 : a - b ∈ F.roots := OMA.Aux2506.noPair F hQ hG a b ha hb hab hcw
  have h2 : a - -(a + b) ∈ F.roots :=
    OMA.Aux2506.noPair F hQ hG a (-(a + b)) ha hc (by rw [ea]; exact F.roots_neg b hbr.1)
      (by rw [ea, map_neg]; exact neg_ne_zero.mpr hbr.2)
  have h3 : b - -(a + b) ∈ F.roots :=
    OMA.Aux2506.noPair F hQ hG b (-(a + b)) hb hc (by rw [eb]; exact F.roots_neg a har.1)
      (by rw [eb, map_neg]; exact neg_ne_zero.mpr har.2)
  have hba : inner ℝ b a = inner ℝ a b := real_inner_comm _ _
  have ba := (F.root_bounds a har.1).1
  have bb := (F.root_bounds b hbr.1).1
  have bab := (F.root_bounds (a + b) hab).1
  have b1 := (F.root_bounds _ h1).2
  have b2 := (F.root_bounds _ h2).2
  have b3 := (F.root_bounds _ h3).2
  simp only [OMA.S_arxiv_2506_22672.lengthSquared, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, hba]
    at ba bb bab b1 b2 b3
  have hs := F.short_pos
  have hA : inner ℝ a a = F.shortLengthSquared := by linarith
  have hB : inner ℝ b b = F.shortLengthSquared := by linarith
  have hT : inner ℝ a b = -F.shortLengthSquared / 2 := by linarith
  by_cases hc1 : F.centralWeight (a - b) = 0
  · have hc2 : F.centralWeight (a - -(a + b)) ≠ 0 := by
      intro h0
      apply har.2
      rw [map_sub] at hc1
      rw [map_sub, map_neg, map_add] at h0
      linarith
    have hcc : inner ℝ (-(a + b)) (-(a + b)) = F.shortLengthSquared := by
      simp only [inner_neg_left, inner_neg_right, inner_add_left, inner_add_right, hba]
      linarith
    have hac : inner ℝ a (-(a + b)) = -F.shortLengthSquared / 2 := by
      simp only [inner_neg_right, inner_add_right]
      linarith
    exact OMA.Aux2506.noDiff F hQ hG a (-(a + b)) ha hc h2 hc2 hA hcc hac
  · exact OMA.Aux2506.noDiff F hQ hG a b ha hb h1 hc1 hA hB hT
