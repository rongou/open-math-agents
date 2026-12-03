import FormalConjectures.OEIS.«105751»

/-! Pair the factors indexed by `k` and `p - k` in the Gaussian integer product. -/

-- Original proof by eitanteperman. Gaussian integer pairing by B221393.
-- Floor/cast simplification adapted from @science-prince.
open Finset OeisA105751

theorem OMA.solution : type_of% @OeisA105751.prime_divides_some_term := by
  intro p hp
  rcases hp.eq_two_or_odd' with rfl | ⟨m, hm⟩
  · exact ⟨4, by norm_num [a_4]⟩
  let g (k : ℕ) : GaussianInt := ⟨1, k⟩
  have ha n : a n = (∏ k ∈ range (n + 1), g k).im := by
    unfold a
    convert Int.floor_intCast (R := ℝ) (∏ k ∈ range (n + 1), g k).im using 1
    rw [GaussianInt.intCast_im, map_prod]
    simp [g, GaussianInt.toComplex_def]
  set z := ∏ k ∈ range p, g k with hz
  have hdiv : (p : ℤ) ∣ z.im := by
    conv_rhs =>
      rw [hz, hm, prod_range_succ', two_mul, prod_range_add,
        ← prod_range_reflect (fun k => g (m + k + 1)) m, ← prod_mul_distrib,
        show g 0 = 1 by rfl, mul_one]
    refine prod_induction _ (fun x : GaussianInt => (p : ℤ) ∣ x.im)
      (fun x y hx hy => dvd_add (hy.mul_left _) (hx.mul_right _))
      (dvd_zero _) fun i hi => ?_
    simp only [mem_range] at hi
    exact ⟨1, by simp [Zsqrtd.im_mul, g]; omega⟩
  by_cases h : z.im = 0
  · have hr : z.re ≠ 0 := fun e => prod_ne_zero_iff.2
      (fun k _ f => one_ne_zero (congrArg Zsqrtd.re f)) (Zsqrtd.ext e h)
    have ht : a p = z.re * p := by simp [ha, prod_range_succ, ← hz, Zsqrtd.im_mul, h, g]
    exact ⟨p, by simp [ht, hr, hp.ne_zero], by simp [ht]⟩
  · exact ⟨2 * m, by rw [ha, ← hm, ← hz]; exact ⟨h, hdiv⟩⟩
