/-
Credit: @bigdegenenergy

Reduction of the seven-point logarithmic Fekete conjecture on S² (Conjecture 1 of
arXiv:2502.10152) into:
  (H1) the sharp inequality (≤ 12,800,000) and O(3) × S₇ rigidity theorem for the
       parallel-latitude bipyramidal family (configurations with two antipodal poles ±p
       and five points on a common latitude circle ⟨y_j, p⟩ = c), and
  (H2) the strict suboptimality (< 12,800,000) of configurations outside the
       parallel-latitude bipyramidal family.
We prove from scratch that `bipyramid` lies on S² with distinct vertices and exact
objective value 4⁶ · 5⁵ = 12,800,000, and combine H1 and H2 to deduce global optimality
and uniqueness up to O(3) isometry and vertex relabeling.
-/
import OMAStatements.S_arxiv_2502_10152

open scoped BigOperators

namespace OMA.R_arxiv_2502_10152_R1

def H1 : Prop :=
  ∀ y : OMA.S_arxiv_2502_10152.Configuration,
    OMA.S_arxiv_2502_10152.OnSphere y →
    (∃ (i₀ i₁ : Fin 7) (c : ℝ),
      i₀ ≠ i₁ ∧ y i₁ = -y i₀ ∧
      ∀ j : Fin 7, j ≠ i₀ → j ≠ i₁ → inner ℝ (y j) (y i₀) = c) →
    OMA.S_arxiv_2502_10152.objective y ≤ 12800000 ∧
      (OMA.S_arxiv_2502_10152.objective y = 12800000 →
        ∃ (σ : Equiv.Perm (Fin 7))
          (T : OMA.S_arxiv_2502_10152.Space ≃ₗᵢ[ℝ] OMA.S_arxiv_2502_10152.Space),
          ∀ i : Fin 7, y i = T (OMA.S_arxiv_2502_10152.bipyramid (σ i)))

def H2 : Prop :=
  ∀ y : OMA.S_arxiv_2502_10152.Configuration,
    OMA.S_arxiv_2502_10152.OnSphere y →
    (¬ ∃ (i₀ i₁ : Fin 7) (c : ℝ),
      i₀ ≠ i₁ ∧ y i₁ = -y i₀ ∧
      ∀ j : Fin 7, j ≠ i₀ → j ≠ i₁ → inner ℝ (y j) (y i₀) = c) →
    OMA.S_arxiv_2502_10152.objective y < 12800000

lemma cos_two_pi_div_five_poly :
    4 * Real.cos (2 * Real.pi / 5) ^ 2 + 2 * Real.cos (2 * Real.pi / 5) - 1 = 0 := by
  set φ : ℝ := 2 * Real.pi / 5
  have hφ_pos : 0 < φ := by
    dsimp [φ]
    linarith [Real.pi_pos]
  have hφ_lt_pi : φ < Real.pi := by
    dsimp [φ]
    linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt_pi
  have hcos_ne_one : Real.cos φ ≠ 1 := by
    intro hc
    have hsq := Real.cos_sq_add_sin_sq φ
    rw [hc] at hsq
    have hsin_zero : Real.sin φ = 0 := by nlinarith
    linarith
  have h32 : Real.cos (3 * φ) = Real.cos (2 * φ) := by
    have hangle : 3 * φ = 2 * Real.pi - 2 * φ := by
      dsimp [φ]
      ring
    rw [hangle, Real.cos_two_pi_sub]
  rw [Real.cos_three_mul, Real.cos_two_mul] at h32
  have hfac :
      (Real.cos φ - 1) * (4 * Real.cos φ ^ 2 + 2 * Real.cos φ - 1) = 0 := by
    linarith
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hcos_ne_one)

lemma equatorial_chord_prod :
    (2 - 2 * Real.cos (2 * Real.pi / 5)) *
      (2 - 2 * Real.cos (2 * (2 * Real.pi / 5))) = 5 := by
  have hp := cos_two_pi_div_five_poly
  rw [Real.cos_two_mul]
  linear_combination (2 * Real.cos (2 * Real.pi / 5) - 3) * hp

lemma dist_sq_toLp (u v : Fin 3 → ℝ) :
    dist (WithLp.toLp 2 u : OMA.S_arxiv_2502_10152.Space) (WithLp.toLp 2 v) ^ 2 =
      (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

lemma equatorial_dist_sq (α β : ℝ) :
    dist
      (WithLp.toLp 2 (![Real.cos α, Real.sin α, 0] : Fin 3 → ℝ) :
        OMA.S_arxiv_2502_10152.Space)
      (WithLp.toLp 2 (![Real.cos β, Real.sin β, 0] : Fin 3 → ℝ)) ^ 2 =
      2 - 2 * Real.cos (β - α) := by
  rw [dist_sq_toLp]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, sub_zero]
  rw [Real.cos_sub]
  have hα := Real.cos_sq_add_sin_sq α
  have hβ := Real.cos_sq_add_sin_sq β
  linear_combination hα + hβ

lemma pole_north_eq_dist_sq (α : ℝ) :
    dist
      (WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) : OMA.S_arxiv_2502_10152.Space)
      (WithLp.toLp 2 (![Real.cos α, Real.sin α, 0] : Fin 3 → ℝ)) ^ 2 = 2 := by
  rw [dist_sq_toLp]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  have hα := Real.cos_sq_add_sin_sq α
  linear_combination hα

lemma eq_pole_south_dist_sq (α : ℝ) :
    dist
      (WithLp.toLp 2 (![Real.cos α, Real.sin α, 0] : Fin 3 → ℝ) :
        OMA.S_arxiv_2502_10152.Space)
      (WithLp.toLp 2 (![0, 0, -1] : Fin 3 → ℝ)) ^ 2 = 2 := by
  rw [dist_sq_toLp]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  have hα := Real.cos_sq_add_sin_sq α
  linear_combination hα

lemma poles_dist_sq :
    dist
      (WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) : OMA.S_arxiv_2502_10152.Space)
      (WithLp.toLp 2 (![0, 0, -1] : Fin 3 → ℝ)) ^ 2 = 4 := by
  rw [dist_sq_toLp]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  norm_num

lemma bipyramid_objective :
    OMA.S_arxiv_2502_10152.objective OMA.S_arxiv_2502_10152.bipyramid = 12800000 := by
  unfold OMA.S_arxiv_2502_10152.objective
  have h0 : (Finset.univ.filter fun j : Fin 7 => (0 : Fin 7) < j) = {1, 2, 3, 4, 5, 6} := by
    decide
  have h1 : (Finset.univ.filter fun j : Fin 7 => (1 : Fin 7) < j) = {2, 3, 4, 5, 6} := by
    decide
  have h2 : (Finset.univ.filter fun j : Fin 7 => (2 : Fin 7) < j) = {3, 4, 5, 6} := by
    decide
  have h3 : (Finset.univ.filter fun j : Fin 7 => (3 : Fin 7) < j) = {4, 5, 6} := by
    decide
  have h4 : (Finset.univ.filter fun j : Fin 7 => (4 : Fin 7) < j) = {5, 6} := by
    decide
  have h5 : (Finset.univ.filter fun j : Fin 7 => (5 : Fin 7) < j) = {6} := by
    decide
  have h6 : (Finset.univ.filter fun j : Fin 7 => (6 : Fin 7) < j) = ∅ := by
    decide
  rw [Fin.prod_univ_seven, h0, h1, h2, h3, h4, h5, h6]
  simp only [Finset.prod_insert (by decide : (1 : Fin 7) ∉ ({2, 3, 4, 5, 6} : Finset (Fin 7))),
    Finset.prod_insert (by decide : (2 : Fin 7) ∉ ({3, 4, 5, 6} : Finset (Fin 7))),
    Finset.prod_insert (by decide : (3 : Fin 7) ∉ ({4, 5, 6} : Finset (Fin 7))),
    Finset.prod_insert (by decide : (4 : Fin 7) ∉ ({5, 6} : Finset (Fin 7))),
    Finset.prod_insert (by decide : (5 : Fin 7) ∉ ({6} : Finset (Fin 7))),
    Finset.prod_singleton, Finset.prod_empty]
  unfold OMA.S_arxiv_2502_10152.bipyramid
  simp only [show ¬((1 : Fin 7) = 0) by decide, show ¬((1 : Fin 7) = 6) by decide,
    show ¬((2 : Fin 7) = 0) by decide, show ¬((2 : Fin 7) = 6) by decide,
    show ¬((3 : Fin 7) = 0) by decide, show ¬((3 : Fin 7) = 6) by decide,
    show ¬((4 : Fin 7) = 0) by decide, show ¬((4 : Fin 7) = 6) by decide,
    show ¬((5 : Fin 7) = 0) by decide, show ¬((5 : Fin 7) = 6) by decide,
    show ¬((6 : Fin 7) = 0) by decide, ↓reduceIte]
  rw [poles_dist_sq]
  repeat rw [pole_north_eq_dist_sq]
  repeat rw [eq_pole_south_dist_sq]
  repeat rw [equatorial_dist_sq]
  simp only [Fin.val_one, Fin.val_two]
  have hv3 : ((3 : Fin 7).val - 1 : ℕ) = 2 := rfl
  have hv4 : ((4 : Fin 7).val - 1 : ℕ) = 3 := rfl
  have hv5 : ((5 : Fin 7).val - 1 : ℕ) = 4 := rfl
  rw [hv3, hv4, hv5]
  norm_num only [Nat.sub_self, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  set φ : ℝ := 2 * Real.pi / 5
  have a01 : 2 * Real.pi * 1 / 5 - 2 * Real.pi * 0 / 5 = φ := by dsimp [φ]; ring
  have a02 : 2 * Real.pi * 2 / 5 - 2 * Real.pi * 0 / 5 = 2 * φ := by dsimp [φ]; ring
  have a03 : 2 * Real.pi * 3 / 5 - 2 * Real.pi * 0 / 5 = 2 * Real.pi - 2 * φ := by dsimp [φ]; ring
  have a04 : 2 * Real.pi * 4 / 5 - 2 * Real.pi * 0 / 5 = 2 * Real.pi - φ := by dsimp [φ]; ring
  have a12 : 2 * Real.pi * 2 / 5 - 2 * Real.pi * 1 / 5 = φ := by dsimp [φ]; ring
  have a13 : 2 * Real.pi * 3 / 5 - 2 * Real.pi * 1 / 5 = 2 * φ := by dsimp [φ]; ring
  have a14 : 2 * Real.pi * 4 / 5 - 2 * Real.pi * 1 / 5 = 2 * Real.pi - 2 * φ := by dsimp [φ]; ring
  have a23 : 2 * Real.pi * 3 / 5 - 2 * Real.pi * 2 / 5 = φ := by dsimp [φ]; ring
  have a24 : 2 * Real.pi * 4 / 5 - 2 * Real.pi * 2 / 5 = 2 * φ := by dsimp [φ]; ring
  have a34 : 2 * Real.pi * 4 / 5 - 2 * Real.pi * 3 / 5 = φ := by dsimp [φ]; ring
  rw [a01, a02, a03, a04, a12, a13, a14, a23, a24, a34]
  simp only [Real.cos_two_pi_sub]
  calc _ = 4096 * ((2 - 2 * Real.cos φ) * (2 - 2 * Real.cos (2 * φ))) ^ 5 := by ring
    _ = 4096 * 5 ^ 5 := by rw [show φ = 2 * Real.pi / 5 from rfl, equatorial_chord_prod]
    _ = 12800000 := by norm_num

lemma bipyramid_norm (i : Fin 7) :
    ‖OMA.S_arxiv_2502_10152.bipyramid i‖ = 1 := by
  have hsq : ‖OMA.S_arxiv_2502_10152.bipyramid i‖ ^ 2 = 1 := by
    unfold OMA.S_arxiv_2502_10152.bipyramid
    split_ifs with h0 h6
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      norm_num
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      norm_num
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * ((i.val - 1 : ℕ) : ℝ) / 5)
      linarith
  have hnn : 0 ≤ ‖OMA.S_arxiv_2502_10152.bipyramid i‖ := norm_nonneg _
  nlinarith

lemma objective_eq_zero_of_lt {x : OMA.S_arxiv_2502_10152.Configuration}
    {i j : Fin 7} (hij : i < j) (heq : x i = x j) :
    OMA.S_arxiv_2502_10152.objective x = 0 := by
  unfold OMA.S_arxiv_2502_10152.objective
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
  rw [heq, dist_self]
  norm_num

lemma bipyramid_injective :
    Function.Injective OMA.S_arxiv_2502_10152.bipyramid := by
  intro i j hij
  by_contra hne
  have hzero : OMA.S_arxiv_2502_10152.objective OMA.S_arxiv_2502_10152.bipyramid = 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact objective_eq_zero_of_lt hlt hij
    · exact objective_eq_zero_of_lt hgt hij.symm
  linarith [bipyramid_objective]

lemma bipyramid_onSphere :
    OMA.S_arxiv_2502_10152.OnSphere OMA.S_arxiv_2502_10152.bipyramid :=
  ⟨bipyramid_injective, bipyramid_norm⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2502_10152.main := by
  intro h1 h2
  have hbound :
      ∀ y : OMA.S_arxiv_2502_10152.Configuration,
        OMA.S_arxiv_2502_10152.OnSphere y →
        OMA.S_arxiv_2502_10152.objective y ≤ 12800000 := by
    intro y hy
    by_cases hpar :
        ∃ (i₀ i₁ : Fin 7) (c : ℝ),
          i₀ ≠ i₁ ∧ y i₁ = -y i₀ ∧
          ∀ j : Fin 7, j ≠ i₀ → j ≠ i₁ → inner ℝ (y j) (y i₀) = c
    · exact (h1 y hy hpar).1
    · exact le_of_lt (h2 y hy hpar)
  refine ⟨⟨bipyramid_onSphere, ?_⟩, ?_⟩
  · intro y hy
    rw [bipyramid_objective]
    exact hbound y hy
  · intro x hx
    rcases hx with ⟨hx_sphere, hx_max⟩
    have hx_ge : 12800000 ≤ OMA.S_arxiv_2502_10152.objective x := by
      rw [← bipyramid_objective]
      exact hx_max OMA.S_arxiv_2502_10152.bipyramid bipyramid_onSphere
    have hx_le : OMA.S_arxiv_2502_10152.objective x ≤ 12800000 :=
      hbound x hx_sphere
    have hx_eq : OMA.S_arxiv_2502_10152.objective x = 12800000 :=
      le_antisymm hx_le hx_ge
    have hpar :
        ∃ (i₀ i₁ : Fin 7) (c : ℝ),
          i₀ ≠ i₁ ∧ x i₁ = -x i₀ ∧
          ∀ j : Fin 7, j ≠ i₀ → j ≠ i₁ → inner ℝ (x j) (x i₀) = c := by
      by_contra hnot
      have hlt := h2 x hx_sphere hnot
      linarith
    exact (h1 x hx_sphere hpar).2 hx_eq

end OMA.R_arxiv_2502_10152_R1
