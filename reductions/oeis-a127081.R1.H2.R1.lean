import OMAReductions.R_oeis_a127081_R1
import Mathlib

/-!
# One-sided kissing in dimension 24

Musin, The one-sided kissing number in four dimensions, section 4
(https://arxiv.org/abs/math/0511071), gives the Leech lower bound.
The integer certificate uses squared length 32 and the orientation x₀+x₁ ≥ 0.
The compactness, scaling and coordinate rotation adapt OMA PR 194183, and
the shell construction follows the suggestion recorded in desk note 1326660.

For the upper bound maximize the number of equatorial contacts over supporting
linear functionals. If a positive height remains while the contacts span
a subspace of codimension at least two, pivot within its annihilator and
gain another contact. The two remaining cases are a code in a great sphere
and a code having a supporting face spanning a hyperplane.
-/

/- The compactness, scaling and coordinate rotation follow the checked work in OMA PR 194183 and desk note 1326660. -/
namespace LeechHemisphere
open OMA.S_oeis_a127081
theorem config_bdd (n : ℕ) :
    BddAbove {k : ℕ | ∃ y : Fin k → EuclideanSpace ℝ (Fin (n + 1)), IsConfig n k y} := by
  classical
  have compact := isCompact_closedBall (c n) (2 : ℝ)
  obtain ⟨t, ht, hcover⟩ :=
    Metric.totallyBounded_iff.mp compact.totallyBounded 1 (by norm_num)
  let := ht.fintype
  refine ⟨Fintype.card t, ?_⟩
  rintro k ⟨y, hy⟩
  have assign (i : Fin k) : ∃ z : t, dist (y i) z < 1 := by
    have hi := hcover (Metric.mem_closedBall.mpr (le_of_eq (hy.1 i).2))
    simp only [Set.mem_iUnion, Metric.mem_ball] at hi
    obtain ⟨z, hz, hdist⟩ := hi
    exact ⟨⟨z, hz⟩, hdist⟩
  choose f hf using assign
  have injective : Function.Injective f := by
    intro i j heq
    by_contra hne
    have hi := hf i
    have hj := hf j
    rw [heq] at hi
    have htriangle := dist_triangle (y i) (f j : EuclideanSpace ℝ (Fin (n + 1))) (y j)
    rw [dist_comm (f j : EuclideanSpace ℝ (Fin (n + 1))) (y j)] at htriangle
    linarith [hy.2 i j hne]
  simpa using Fintype.card_le_of_injective f injective

theorem restrict_config {n k m : ℕ} {y : Fin k → EuclideanSpace ℝ (Fin (n + 1))}
    (hy : IsConfig n k y) (hm : m ≤ k) :
    IsConfig n m (fun i => y (Fin.castLE hm i)) := by
  exact ⟨fun i => hy.1 _, fun _ _ hne => hy.2 _ _ (fun h => hne (Fin.castLE_injective hm h))⟩

theorem config_upper {n m : ℕ}
    (h : ¬ ∃ y : Fin (m + 1) → EuclideanSpace ℝ (Fin (n + 1)), IsConfig n (m + 1) y) :
    B n ≤ m := by
  apply csSup_le
  · exact ⟨0, fun i => Fin.elim0 i, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  · rintro k ⟨y, hy⟩
    by_contra! hlt
    exact h ⟨_, restrict_config hy hlt⟩

theorem config_of_scaled {n k : ℕ} {m : ℝ} (hm : 0 < m)
    (x : Fin k → Fin (n + 1) → ℝ)
    (hsize : ∀ i, 0 ≤ x i 0 ∧ ∑ j, x i j ^ 2 = m)
    (hsep : ∀ i j, i ≠ j → m ≤ ∑ l, (x i l - x j l) ^ 2) :
    ∃ y : Fin k → EuclideanSpace ℝ (Fin (n + 1)), IsConfig n k y := by
  let s := Real.sqrt (4 / m)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 4 / m := Real.sq_sqrt (by positivity)
  let y (i : Fin k) : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (fun j => c n j + s * x i j)
  have scaled_dist (u v : EuclideanSpace ℝ (Fin (n + 1))) (d : Fin (n + 1) → ℝ)
      (hd : ∀ j, u j - v j = s * d j) :
      dist u v ^ 2 = (4 / m) * ∑ j, d j ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Finset.mul_sum]
    simp only [Real.dist_eq, sq_abs, hd, mul_pow, hs2]
  refine ⟨y, ⟨?_, ?_⟩⟩
  · intro i
    constructor
    · change 1 ≤ c n 0 + s * x i 0
      have hc : c n 0 = 1 := by simp [c]
      rw [hc]
      linarith [mul_nonneg hs0 (hsize i).1]
    · have hd := scaled_dist (y i) (c n) (x i) (by
        intro j
        change c n j + s * x i j - c n j = _
        ring)
      rw [(hsize i).2, div_mul_cancel₀ _ hm.ne'] at hd
      nlinarith [dist_nonneg (x := y i) (y := c n)]
  · intro i j hij
    have hd := scaled_dist (y i) (y j) (fun l => x i l - x j l) (by
      intro l
      change c n l + s * x i l - (c n l + s * x j l) = _
      ring)
    have hsq : (4 : ℝ) ≤ dist (y i) (y j) ^ 2 := by
      rw [hd]
      calc
        (4 : ℝ) = (4 / m) * m := (div_mul_cancel₀ _ hm.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hsep i j hij) (by positivity)
    by_contra! hlt
    nlinarith [dist_nonneg (x := y i) (y := y j)]

theorem geometricConstruction (x : Fin 144855 → Fin 24 → ℤ)
    (hsize : ∀ i, 0 ≤ x i 0 + x i 1 ∧ ∑ j, x i j^2 = 32)
    (hsep : ∀ i j, i ≠ j → 32 ≤ ∑ l, (x i l - x j l)^2) :
    ∃ y : Fin 144855 → EuclideanSpace ℝ (Fin 24), IsConfig 23 144855 y := by
  let v (i : Fin 144855) (j : Fin 24) : ℝ := x i j
  let orient (z : Fin 24 → ℝ) : Fin 24 → ℝ :=
    Fin.cases (z 0 + z 1) (Fin.cases (z 0 - z 1) (fun l => Real.sqrt 2 * z l.succ.succ))
  have orient_dist (u w : Fin 24 → ℝ) :
      ∑ l, (orient u l - orient w l) ^ 2 = 2 * ∑ l, (u l - w l) ^ 2 := by
    conv_lhs => rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    conv_rhs => rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [orient, Fin.cases_zero, Fin.cases_succ]
    have hsucc : (0 : Fin 23).succ = 1 := rfl
    rw [hsucc]
    have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have htail (j : Fin 22) :
        (Real.sqrt 2 * u j.succ.succ - Real.sqrt 2 * w j.succ.succ) ^ 2 =
          2 * (u j.succ.succ - w j.succ.succ) ^ 2 := by
      rw [← mul_sub, mul_pow, hs]
    simp_rw [htail]
    rw [← Finset.mul_sum]
    ring
  have orient_norm (u : Fin 24 → ℝ) :
      ∑ l, orient u l ^ 2 = 2 * ∑ l, u l ^ 2 := by
    have hz (l : Fin 24) : orient (fun _ => 0) l = 0 := by
      refine Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)) l <;>
        simp only [orient, Fin.cases_zero, Fin.cases_succ, add_zero, sub_zero, mul_zero]
    simpa only [hz, sub_zero] using orient_dist u (fun _ => 0)
  apply config_of_scaled (m := 64) (by norm_num) (fun i => orient (v i))
  · intro i
    have h0 : 0 ≤ v i 0 + v i 1 := by
      dsimp [v]
      exact_mod_cast (hsize i).1
    have hnorm : ∑ j, v i j ^ 2 = 32 := by
      dsimp [v]
      exact_mod_cast (hsize i).2
    refine ⟨h0, ?_⟩
    rw [orient_norm, hnorm]
    norm_num
  · intro i j hij
    have h : (32 : ℝ) ≤ ∑ l, (v i l - v j l) ^ 2 := by
      dsimp [v]
      exact_mod_cast hsep i j hij
    rw [orient_dist]
    linarith
end LeechHemisphere

namespace LeechHemisphere
open Module

/-- Move a supporting hyperplane until either it contains the whole finite family
or its points of contact span a hyperplane. This also covers families whose
linear span is smaller than the ambient space. -/
theorem supporting_face {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (v : I → E) (seed : Module.Dual ℝ E)
    (hs : seed ≠ 0) (hspos : ∀ i, 0 ≤ seed (v i)) :
    ∃ n : Module.Dual ℝ E, n ≠ 0 ∧ (∀ i, 0 ≤ n (v i)) ∧
      ((∀ i, n (v i) = 0) ∨
        finrank ℝ E ≤ finrank ℝ (Submodule.span ℝ (v '' {i | n (v i) = 0})) + 1) := by
  classical
  let Z (n : Module.Dual ℝ E) := Finset.univ.filter (fun i => n (v i) = 0)
  let F := Finset.univ.filter (fun s : Finset I =>
    ∃ n : Module.Dual ℝ E, n ≠ 0 ∧ (∀ i, 0 ≤ n (v i)) ∧ Z n = s)
  obtain ⟨s,hsF,maximal⟩ := F.exists_max_image Finset.card
    ⟨Z seed, Finset.mem_filter.mpr ⟨Finset.mem_univ _, seed,hs,hspos,rfl⟩⟩
  obtain ⟨n,hn,nn,rfl⟩ := (Finset.mem_filter.mp hsF).2
  refine ⟨n,hn,nn,?_⟩
  by_cases allzero : ∀ i, n (v i)=0
  · exact Or.inl allzero
  right
  by_contra! hsmall
  let S := Submodule.span ℝ (v '' {i | n (v i)=0})
  have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  have large : 1 < finrank ℝ S.dualAnnihilator := by change _ < finrank ℝ E at hsmall; dsimp only [S] at dim ⊢; omega
  have notle : ¬ S.dualAnnihilator ≤ Submodule.span ℝ {n} := by
    intro inc
    have d := Submodule.finrank_mono inc
    rw [finrank_span_singleton hn] at d
    omega
  obtain ⟨m,hm,indep⟩ := SetLike.not_le_iff_exists.mp notle
  have mz (i : I) (h : n (v i)=0) : m (v i)=0 :=
    (Submodule.mem_dualAnnihilator _).mp hm _ (Submodule.subset_span ⟨i,h,rfl⟩)
  let P := Finset.univ.filter (fun i => 0 < n (v i))
  push Not at allzero
  obtain ⟨j,hj⟩ := allzero
  obtain ⟨a,ha,top⟩ := P.exists_max_image (fun i => m (v i) / n (v i))
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_ne (nn j) (Ne.symm hj)⟩⟩
  let k := m (v a) / n (v a)
  let u := k • n - m
  have hu : u ≠ 0 := by
    intro e
    have eq : k • n = m := sub_eq_zero.mp e
    exact indep (eq ▸ (Submodule.span ℝ {n}).smul_mem k (Submodule.mem_span_singleton_self n))
  have eval (i : I) : u (v i) = k * n (v i) - m (v i) := rfl
  have keep (i : I) (h : n (v i)=0) : u (v i)=0 := by rw [eval,h,mz i h]; ring
  have upos (i : I) : 0 ≤ u (v i) := by
    rcases (nn i).eq_or_lt with h|h
    · exact (keep i h.symm).ge
    · have hle := (div_le_iff₀ h).mp (top i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      exact sub_nonneg.mpr hle
  have apos := (Finset.mem_filter.mp ha).2
  have uz : u (v a)=0 := by rw [eval,show k * n (v a)=m (v a) from div_mul_cancel₀ _ apos.ne']; ring
  have inc : Z n ⊆ Z u := by intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,keep i (Finset.mem_filter.mp hi).2⟩
  have strict := Finset.card_lt_card ((Finset.ssubset_iff_of_subset inc).mpr
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,uz⟩,fun e => apos.ne' (Finset.mem_filter.mp e).2⟩)
  exact (not_lt_of_ge (maximal (Z u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,upos,rfl⟩))) strict
end LeechHemisphere

namespace OMA.R_oeis_a127081_R1_H2_R1
open OMA.S_oeis_a127081
/-- The integral lower certificate, in the unscaled coordinates of the Leech shell. -/
def H1 : Prop := ∃ x : Fin 144855 → Fin 24 → ℤ,
  (∀ i, 0 ≤ x i 0 + x i 1 ∧ ∑ j, x i j^2 = 32) ∧
  ∀ i j, i ≠ j → 32 ≤ ∑ l, (x i l - x j l)^2

/-- Exclude a configuration contained in a single great sphere (ambient dimension 23). -/
def H2 : Prop := ¬ ∃ (y : Fin 144856 → EuclideanSpace ℝ (Fin 24))
    (n : Module.Dual ℝ (EuclideanSpace ℝ (Fin 24))),
  IsConfig 23 144856 y ∧ n ≠ 0 ∧ ∀ i, n (y i - c 23) = 0

/-- Exclude a non-equatorial configuration in which points on a supporting
great sphere span its full 23-dimensional hyperplane. -/
def H3 : Prop := ¬ ∃ (y : Fin 144856 → EuclideanSpace ℝ (Fin 24))
    (n : Module.Dual ℝ (EuclideanSpace ℝ (Fin 24))),
  let v := fun i => y i - c 23
  IsConfig 23 144856 y ∧ n ≠ 0 ∧ (∀ i, 0 ≤ n (v i)) ∧ (∃ i, 0 < n (v i)) ∧
    23 ≤ Module.finrank ℝ (Submodule.span ℝ (v '' {i | n (v i) = 0}))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a127081_R1.H2 := by
  rintro ⟨x,hsize,hsep⟩ lowdim facet
  apply le_antisymm _ (le_csSup (LeechHemisphere.config_bdd 23) (LeechHemisphere.geometricConstruction x hsize hsep))
  apply LeechHemisphere.config_upper
  rintro ⟨y,hy⟩
  let v := fun i => y i - c 23
  let seed : Module.Dual ℝ (EuclideanSpace ℝ (Fin 24)) := EuclideanSpace.projₗ 0
  have hc : (c 23) 0 = 1 := by simp [c]
  have hs : seed ≠ 0 := by
    intro e
    have z := LinearMap.congr_fun e (c 23)
    change (c 23) 0 = 0 at z
    linarith
  have hp (i) : 0 ≤ seed (v i) := by
    change 0 ≤ (y i) 0 - (c 23) 0
    rw [hc]
    exact sub_nonneg.mpr (hy.1 i).1
  obtain ⟨n,hn,nn,edge⟩ := LeechHemisphere.supporting_face v seed hs hp
  by_cases flat : ∀ i, n (v i)=0
  · exact lowdim ⟨y,n,hy,hn,flat⟩
  · obtain ⟨j,hj⟩ := not_forall.mp flat
    have d := edge.resolve_left flat
    rw [finrank_euclideanSpace_fin] at d
    have rank : 23 ≤ Module.finrank ℝ (Submodule.span ℝ (v '' {i | n (v i)=0})) := by omega
    exact facet ⟨y,n,hy,hn,nn,⟨j,lt_of_le_of_ne (nn j) (Ne.symm hj)⟩,rank⟩
end OMA.R_oeis_a127081_R1_H2_R1
