import FormalConjectures.Wikipedia.SquarePacking

/-!
# A packing of 21 unit circles

Use the integer coordinates from @Genbox's proof and interpret the translated
circles as metric balls.
-/

open SquarePacking

namespace OMA.CirclePacking

def coords (i : Fin 21) (k : Fin 2) : ℚ :=
  (![![100009, 300028, 662222, 481125, 835881, 117015, 317034, 663100, 489857,
      835881, 100009, 316241, 662638, 835881, 467945, 207563, 662638, 828522,
      100009, 315116, 515135] i,
    ![100009, 100009, 100009, 184930, 199258, 299304, 299304, 300026, 399999,
      400795, 498599, 499321, 500768, 600814, 637195, 667240, 700787, 828522,
      835881, 835881, 835881] i] k : ℚ) / 100000

noncomputable def center (i : Fin 21) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun k => (coords i k : ℝ)

lemma image_ball (i : Fin 21) :
    IsometryEquiv.addRight (center i) '' UnitCircle = Metric.ball (center i) 1 := by
  have h : UnitCircle = Metric.ball 0 1 := by
    ext p
    simp [UnitCircle, SquarePacking.Circle, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.norm_eq_abs, sq_abs, Real.sqrt_lt' zero_lt_one]
  rw [h, IsometryEquiv.image_ball]
  simp

lemma margin : ∀ i k, 1 ≤ coords i k ∧ 1000 * coords i k ≤ 8359 := by decide +kernel

end OMA.CirclePacking

open OMA.CirclePacking in
theorem OMA.solution : type_of% @SquarePacking.twenty_one_circle_packing_in_square_bound := by
  refine ⟨⟨fun i => IsometryEquiv.addRight (center i), ?_, ?_⟩⟩
  · intro i j h
    simp only [image_ball]
    apply Metric.ball_disjoint_ball
    rw [one_add_one_eq_two, EuclideanSpace.dist_eq, Real.le_sqrt' (by norm_num)]
    simp only [center, PiLp.toLp_apply, Real.dist_eq, sq_abs]
    have cert : ∀ a b : Fin 21, a ≠ b →
        (2 : ℚ) ^ 2 ≤ ∑ k : Fin 2, (coords a k - coords b k) ^ 2 := by decide +kernel
    exact_mod_cast cert i j h
  · intro i
    rw [image_ball]
    intro p hp
    have strip (k : Fin 2) : 0 < p k ∧ p k < 9.359 := by
      have h := (PiLp.dist_apply_le p (center i) k).trans_lt hp
      rw [Real.dist_eq, abs_lt] at h
      obtain ⟨lo, hi⟩ : 1 ≤ center i k ∧ 1000 * center i k ≤ 8359 := by
        simp only [center, PiLp.toLp_apply]
        exact_mod_cast margin i k
      constructor <;> linarith [h.1, h.2]
    exact ⟨(strip 0).1, (strip 0).2, strip 1⟩
