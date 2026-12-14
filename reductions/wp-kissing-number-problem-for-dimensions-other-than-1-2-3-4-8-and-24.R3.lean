import OMAStatements.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24

/-!
# Geometrically constrained counterexamples to three kissing bounds

We retain the explicit lower configurations of R1. On the upper side we
maximize the least distance r by compactness, then maximize contact count.
The resulting contact graph stays connected on deletion of any one vertex.
More generally, moving one component while fixing at most d−2 separating
centers cannot close any gap, even at the end of the full orbit. At the
same time, we can discard locally movable vertices until the remaining
centers block all individual displacements. Their induced graph has
minimum degree at least d, and each component has a contact edge in
any prescribed open hemisphere. Every closed cap of chord radius r
misses a two-edge path in this set, which forces at least d+4 vertices.
A tangent separation argument gives a nonzero equilibrium stress
supported on this same set.

Harmonic estimates further restrict these configurations. An auxiliary
polynomial of degree five or six bounds r from above. Completing
squares against an arbitrary unit pole gives a quantitative obstruction
to a configuration contained in a hemisphere. Projecting once and twice
bounds degrees and triangle counts in the contact graph. At integral LP
bounds we also exclude equality by row counts. All polynomial coefficients
and sign tests are exact. The three remaining exclusion problems are H1–H3.

Author: Ethan
-/
-- Credit: @Ethant35

namespace OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R3
open OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24
open scoped InnerProductSpace
open Module Filter Topology

/-- Rule out 41 separated centers in dimension 5 satisfying the
contact, equilibrium, separation and directional constraints. -/
def H1 : Prop :=
  ¬ ∃ (r : ℝ) (y : Fin 41 → EuclideanSpace ℝ (Fin 5)),
    2 ≤ r ∧ r^2 < 107/25 ∧
    (∀ x : EuclideanSpace ℝ (Fin 5), ‖x‖ = 1 → ∃ i, ⟪y i,x⟫_ℝ < -2/9) ∧
    (∀ i, ∀ S : Finset (Fin 41), (∀ j ∈ S, dist (y i) (y j) = r) → S.card ≤ 15) ∧
    (∀ i j, dist (y i) (y j) = r → ∀ S : Finset (Fin 41),
      (∀ a ∈ S, dist (y i) (y a) = r ∧ dist (y j) (y a) = r) → S.card ≤ 8) ∧
    (∀ i, ‖y i‖ = 2) ∧ (∀ i j, i ≠ j → r ≤ dist (y i) (y j)) ∧
    (∀ p : Fin 41, ∀ A : Finset (Fin 41), p ∉ A → A.Nonempty →
      (∃ j, j ∉ A ∧ j ≠ p) →
      ∃ a ∈ A, ∃ b ∉ A, b ≠ p ∧ dist (y a) (y b) = r) ∧
    (∀ P A : Finset (Fin 41), P.card + 1 < 5 →
      (∀ a ∈ A, ∀ b ∉ A, b ∉ P → r < dist (y a) (y b)) →
      ∀ a ∈ A, ∀ b ∉ A, b ∉ P → ∀ v : EuclideanSpace ℝ (Fin 5),
        ‖v‖ = 2 → (∀ p ∈ P, dist (y a) (y p) = dist v (y p)) → r < dist v (y b)) ∧
    ∃ S : Finset (Fin 41), S.Nonempty ∧ 5+4 ≤ S.card ∧
      (∀ i ∈ S, ∀ v : EuclideanSpace ℝ (Fin 5), v ≠ 0 → 0 ≤ ⟪v,y i⟫_ℝ →
        ∃ j ∈ S, dist (y i) (y j) = r ∧ 0 < ⟪v,y j⟫_ℝ) ∧
      (∀ i ∈ S, ∀ T : Finset (Fin 41), (∀ j ∈ S, dist (y i) (y j) = r → j ∈ T) →
        5 ≤ T.card) ∧
      (∀ A : Finset (Fin 41), A ⊆ S → A.Nonempty →
        (∀ i ∈ A, ∀ j ∈ S, dist (y i) (y j) = r → j ∈ A) →
        ∀ v : EuclideanSpace ℝ (Fin 5), v ≠ 0 →
        ∃ i ∈ A, ∃ j ∈ A, dist (y i) (y j) = r ∧ 0 < ⟪v,y i⟫_ℝ ∧ 0 < ⟪v,y j⟫_ℝ) ∧
      (∀ x : EuclideanSpace ℝ (Fin 5), ‖x‖ = 2 →
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, b ≠ c ∧
          dist (y a) (y b) = r ∧ dist (y a) (y c) = r ∧
          r < dist x (y a) ∧ r < dist x (y b) ∧ r < dist x (y c)) ∧
      ∃ w : Fin 41 → Fin 41 → ℝ,
        (∀ i j, 0 ≤ w i j) ∧ (∀ i j, w i j = w j i) ∧
        (∀ i j, i ∉ S → w i j = 0) ∧ (∀ i j, dist (y i) (y j) ≠ r → w i j = 0) ∧
        (∑ i, ∑ j, w i j) = 2 ∧
        ∀ i, (∑ j, w i j • (y j - (1-r^2/8) • y i)) = 0

/-- Rule out 73 separated centers in dimension 6 satisfying the
contact, equilibrium, separation and directional constraints. -/
def H2 : Prop :=
  ¬ ∃ (r : ℝ) (y : Fin 73 → EuclideanSpace ℝ (Fin 6)),
    2 ≤ r ∧ r^2 < 526/125 ∧
    (∀ x : EuclideanSpace ℝ (Fin 6), ‖x‖ = 1 → ∃ i, ⟪y i,x⟫_ℝ < -2/11) ∧
    (∀ i, ∀ S : Finset (Fin 73), (∀ j ∈ S, dist (y i) (y j) = r) → S.card ≤ 24) ∧
    (∀ i j, dist (y i) (y j) = r → ∀ S : Finset (Fin 73),
      (∀ a ∈ S, dist (y i) (y a) = r ∧ dist (y j) (y a) = r) → S.card ≤ 12) ∧
    (∀ i, ‖y i‖ = 2) ∧ (∀ i j, i ≠ j → r ≤ dist (y i) (y j)) ∧
    (∀ p : Fin 73, ∀ A : Finset (Fin 73), p ∉ A → A.Nonempty →
      (∃ j, j ∉ A ∧ j ≠ p) →
      ∃ a ∈ A, ∃ b ∉ A, b ≠ p ∧ dist (y a) (y b) = r) ∧
    (∀ P A : Finset (Fin 73), P.card + 1 < 6 →
      (∀ a ∈ A, ∀ b ∉ A, b ∉ P → r < dist (y a) (y b)) →
      ∀ a ∈ A, ∀ b ∉ A, b ∉ P → ∀ v : EuclideanSpace ℝ (Fin 6),
        ‖v‖ = 2 → (∀ p ∈ P, dist (y a) (y p) = dist v (y p)) → r < dist v (y b)) ∧
    ∃ S : Finset (Fin 73), S.Nonempty ∧ 6+4 ≤ S.card ∧
      (∀ i ∈ S, ∀ v : EuclideanSpace ℝ (Fin 6), v ≠ 0 → 0 ≤ ⟪v,y i⟫_ℝ →
        ∃ j ∈ S, dist (y i) (y j) = r ∧ 0 < ⟪v,y j⟫_ℝ) ∧
      (∀ i ∈ S, ∀ T : Finset (Fin 73), (∀ j ∈ S, dist (y i) (y j) = r → j ∈ T) →
        6 ≤ T.card) ∧
      (∀ A : Finset (Fin 73), A ⊆ S → A.Nonempty →
        (∀ i ∈ A, ∀ j ∈ S, dist (y i) (y j) = r → j ∈ A) →
        ∀ v : EuclideanSpace ℝ (Fin 6), v ≠ 0 →
        ∃ i ∈ A, ∃ j ∈ A, dist (y i) (y j) = r ∧ 0 < ⟪v,y i⟫_ℝ ∧ 0 < ⟪v,y j⟫_ℝ) ∧
      (∀ x : EuclideanSpace ℝ (Fin 6), ‖x‖ = 2 →
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, b ≠ c ∧
          dist (y a) (y b) = r ∧ dist (y a) (y c) = r ∧
          r < dist x (y a) ∧ r < dist x (y b) ∧ r < dist x (y c)) ∧
      ∃ w : Fin 73 → Fin 73 → ℝ,
        (∀ i j, 0 ≤ w i j) ∧ (∀ i j, w i j = w j i) ∧
        (∀ i j, i ∉ S → w i j = 0) ∧ (∀ i j, dist (y i) (y j) ≠ r → w i j = 0) ∧
        (∑ i, ∑ j, w i j) = 2 ∧
        ∀ i, (∑ j, w i j • (y j - (1-r^2/8) • y i)) = 0

/-- Rule out 127 separated centers in dimension 7 satisfying the
contact, equilibrium, separation and directional constraints. -/
def H3 : Prop :=
  ¬ ∃ (r : ℝ) (y : Fin 127 → EuclideanSpace ℝ (Fin 7)),
    2 ≤ r ∧ r^2 < 518/125 ∧
    (∀ x : EuclideanSpace ℝ (Fin 7), ‖x‖ = 1 → ∃ i, ⟪y i,x⟫_ℝ < -6/25) ∧
    (∀ i, ∀ S : Finset (Fin 127), (∀ j ∈ S, dist (y i) (y j) = r) → S.card ≤ 37) ∧
    (∀ i j, dist (y i) (y j) = r → ∀ S : Finset (Fin 127),
      (∀ a ∈ S, dist (y i) (y a) = r ∧ dist (y j) (y a) = r) → S.card ≤ 19) ∧
    (∀ i, ‖y i‖ = 2) ∧ (∀ i j, i ≠ j → r ≤ dist (y i) (y j)) ∧
    (∀ p : Fin 127, ∀ A : Finset (Fin 127), p ∉ A → A.Nonempty →
      (∃ j, j ∉ A ∧ j ≠ p) →
      ∃ a ∈ A, ∃ b ∉ A, b ≠ p ∧ dist (y a) (y b) = r) ∧
    (∀ P A : Finset (Fin 127), P.card + 1 < 7 →
      (∀ a ∈ A, ∀ b ∉ A, b ∉ P → r < dist (y a) (y b)) →
      ∀ a ∈ A, ∀ b ∉ A, b ∉ P → ∀ v : EuclideanSpace ℝ (Fin 7),
        ‖v‖ = 2 → (∀ p ∈ P, dist (y a) (y p) = dist v (y p)) → r < dist v (y b)) ∧
    ∃ S : Finset (Fin 127), S.Nonempty ∧ 7+4 ≤ S.card ∧
      (∀ i ∈ S, ∀ v : EuclideanSpace ℝ (Fin 7), v ≠ 0 → 0 ≤ ⟪v,y i⟫_ℝ →
        ∃ j ∈ S, dist (y i) (y j) = r ∧ 0 < ⟪v,y j⟫_ℝ) ∧
      (∀ i ∈ S, ∀ T : Finset (Fin 127), (∀ j ∈ S, dist (y i) (y j) = r → j ∈ T) →
        7 ≤ T.card) ∧
      (∀ A : Finset (Fin 127), A ⊆ S → A.Nonempty →
        (∀ i ∈ A, ∀ j ∈ S, dist (y i) (y j) = r → j ∈ A) →
        ∀ v : EuclideanSpace ℝ (Fin 7), v ≠ 0 →
        ∃ i ∈ A, ∃ j ∈ A, dist (y i) (y j) = r ∧ 0 < ⟪v,y i⟫_ℝ ∧ 0 < ⟪v,y j⟫_ℝ) ∧
      (∀ x : EuclideanSpace ℝ (Fin 7), ‖x‖ = 2 →
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, b ≠ c ∧
          dist (y a) (y b) = r ∧ dist (y a) (y c) = r ∧
          r < dist x (y a) ∧ r < dist x (y b) ∧ r < dist x (y c)) ∧
      ∃ w : Fin 127 → Fin 127 → ℝ,
        (∀ i j, 0 ≤ w i j) ∧ (∀ i j, w i j = w j i) ∧
        (∀ i j, i ∉ S → w i j = 0) ∧ (∀ i j, dist (y i) (y j) ≠ r → w i j = 0) ∧
        (∑ i, ∑ j, w i j) = 2 ∧
        ∀ i, (∑ j, w i j • (y j - (1-r^2/8) • y i)) = 0

/-- Maximize the number of contacts. A continuous motion from this position
that retains every old contact can never bring a previously loose pair to
the separation threshold, even if the motion is allowed to cross it later. -/
lemma maximal_contacts {d m : ℕ} {r : ℝ} (hr : 0 < r)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (hx : ∀ i, ‖x i‖ = 2)
    (hg : ∀ i j, i ≠ j → r ≤ dist (x i) (x j)) :
    ∃ y : Fin m → EuclideanSpace ℝ (Fin d), (∀ i, ‖y i‖ = 2) ∧
      (∀ i j, i ≠ j → r ≤ dist (y i) (y j)) ∧
      ∀ z : ℝ → Fin m → EuclideanSpace ℝ (Fin d),
        (∀ i, Continuous (fun t => z t i)) →
        (∀ i, z 0 i = y i) → (∀ t i, ‖z t i‖ = 2) →
        (∀ t i j, dist (y i) (y j) = r → dist (z t i) (z t j) = r) →
        ∀ i j, r < dist (y i) (y j) → r < dist (z 1 i) (z 1 j) := by
  classical
  let gaps (c : Fin m → EuclideanSpace ℝ (Fin d)) :=
    Finset.univ.filter (fun p : Fin m × Fin m => r < dist (c p.1) (c p.2))
  have mem (c : Fin m → EuclideanSpace ℝ (Fin d)) (p : Fin m × Fin m) :
      p ∈ gaps c ↔ r < dist (c p.1) (c p.2) := by simp [gaps]
  let family : Set (Finset (Fin m × Fin m)) := {s | ∃ c : Fin m → EuclideanSpace ℝ (Fin d),
    (∀ i, ‖c i‖ = 2) ∧ (∀ i j, i ≠ j → r ≤ dist (c i) (c j)) ∧ gaps c = s}
  obtain ⟨s, ⟨y, hy, hsep, rfl⟩, hmin⟩ :=
    Set.exists_min_image family Finset.card (Set.toFinite family) ⟨gaps x,x,hx,hg,rfl⟩
  refine ⟨y,hy,hsep,?_⟩
  intro z hc hz hn fix i j hij
  by_contra! hbad
  have hmem : (i,j) ∈ gaps y := (mem y (i,j)).mpr hij
  have ne : (gaps y).Nonempty := ⟨_,hmem⟩
  let f (p : Fin m × Fin m) (t : ℝ) := dist (z t p.1) (z t p.2)
  let F (t : ℝ) := (gaps y).inf' ne (fun p => f p t)
  have cont : Continuous F := Continuous.finset_inf'_apply (f := f) ne
    (fun p _ => (hc p.1).dist (hc p.2))
  have hzero : r < F 0 := by
    apply (Finset.lt_inf'_iff _).mpr
    intro p hp
    simpa only [f,hz] using (mem y p).mp hp
  have hone : F 1 ≤ r := (Finset.inf'_le (fun p => f p 1) hmem).trans hbad
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
    cont.continuousOn (show r ∈ Set.Icc (F 1) (F 0) from ⟨hone,hzero.le⟩)
  have hsep' (a b : Fin m) (hab : a ≠ b) : r ≤ dist (z t a) (z t b) := by
    rcases (hsep a b hab).eq_or_lt with h|h
    · exact (fix t a b h.symm).symm.le
    · rw [← ht]
      exact Finset.inf'_le (fun p => f p t) ((mem y (a,b)).mpr h)
  have hsub : gaps (z t) ⊂ gaps y := by
    constructor
    · rintro ⟨a,b⟩ hp
      have hb : r < dist (z t a) (z t b) := (mem (z t) (a,b)).mp hp
      have hne : a ≠ b := by intro e; rw [e,dist_self] at hb; exact (hr.not_ge hb.le)
      apply (mem y (a,b)).mpr
      exact (hsep a b hne).lt_of_ne (fun e => hb.ne (fix t a b e.symm).symm)
    · intro hrev
      obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_inf' ne (fun p => f p t)
      exact ((mem (z t) p).mp (hrev hp)).ne (ht.symm.trans he)
  exact (Finset.card_lt_card hsub).not_ge (hmin _ ⟨z t,hn t,hsep',rfl⟩)

set_option maxHeartbeats 800000 in
/-- Move x to v by a continuous family of isometries fixing all the pivots.
The second reflection makes the initial isometry the identity. -/
lemma hinge {d m : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin d)) (P : Finset (Fin m))
    (hp : P.card + 1 < d) (x v : EuclideanSpace ℝ (Fin d))
    (he : ‖x‖ = ‖v‖) (hne : x ≠ v) (hfix : ∀ p ∈ P, dist x (c p) = dist v (c p)) :
    ∃ g : ℝ → (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)),
      (∀ z, Continuous (fun t => g t z)) ∧ (∀ z, g 0 z = z) ∧
      (∀ t p, p ∈ P → g t (c p) = c p) ∧ g 1 x = v := by
  classical
  let B := insert x (P.image c)
  let K := Submodule.span ℝ (B : Set (EuclideanSpace ℝ (Fin d)))
  have hk : finrank ℝ K < d := by
    have h1 : finrank ℝ K ≤ B.card := finrank_span_finset_le_card B
    have h2 : B.card ≤ (P.image c).card + 1 := Finset.card_insert_le _ _
    exact lt_of_le_of_lt (h1.trans (h2.trans (Nat.add_le_add_right Finset.card_image_le 1))) hp
  have hb : Kᗮ ≠ ⊥ := by
    intro h
    have ht := K.finrank_add_finrank_orthogonal
    rw [h,finrank_bot, finrank_euclideanSpace_fin] at ht
    omega
  obtain ⟨u,hu,hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have hu' : ∀ z ∈ B, ⟪u,z⟫_ℝ = 0 :=
    fun z hz => (K.mem_orthogonal' _).mp hu z (Submodule.subset_span hz)
  have hux := hu' x (by simp [B])
  have huP (p : Fin m) (h : p ∈ P) : ⟪u,c p⟫_ℝ = 0 :=
    hu' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c h))
  have hxv : ⟪x-v,x⟫_ℝ ≠ 0 := by
    have hpos : 0 < ‖x-v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    rw [norm_sub_sq_real,he] at hpos
    rw [inner_sub_left,real_inner_self_eq_norm_sq, real_inner_comm x v,he]
    linarith
  let w : ℝ → EuclideanSpace ℝ (Fin d) := fun t => (1-t) • u + t • (x-v)
  have cont : Continuous w := by unfold w; fun_prop
  have wn (t : ℝ) : w t ≠ 0 := by
    intro h
    have ht : t = 0 := by
      have ht : ⟪w t,x⟫_ℝ = 0 := by rw [h,inner_zero_left]
      unfold w at ht
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
        hux,mul_zero,zero_add] at ht
      exact (mul_eq_zero.mp ht).resolve_right hxv
    exact hu0 (by simpa [w,ht] using h)
  have wp (t : ℝ) (p : Fin m) (h : p ∈ P) : ⟪w t,c p⟫_ℝ = 0 := by
    have hd := congrArg (fun z : ℝ => z^2) (hfix p h)
    rw [dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real,he] at hd
    have hh : ⟪x-v,c p⟫_ℝ = 0 := by rw [inner_sub_left]; linarith
    simp only [w,inner_add_left,real_inner_smul_left,huP p h,hh,mul_zero,add_zero]
  let R (t : ℝ) := Submodule.reflection (ℝ ∙ w t)ᗮ
  refine ⟨fun t => (R 0).trans (R t), ?_, ?_, ?_, ?_⟩
  · intro z
    change Continuous (fun t => R t (R 0 z))
    generalize R 0 z = z₀
    have hd : Continuous (fun t => ⟪w t,z₀⟫_ℝ / ‖w t‖ ^ 2) :=
      (cont.inner continuous_const).div (cont.norm.pow 2)
        (fun t => pow_ne_zero _ (norm_ne_zero_iff.mpr (wn t)))
    have hvec := hd.smul cont
    simp only [R,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,two_smul]
    have hconst : Continuous (fun _ : ℝ => z₀) := continuous_const
    exact ((hvec.add hvec).sub hconst).neg
  · intro z
    exact Submodule.reflection_reflection (ℝ ∙ w 0)ᗮ z
  · intro t p h
    have fixed (s : ℝ) : R s (c p) = c p :=
      Submodule.reflection_mem_subspace_eq_self
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (wp s p h))
    exact (congrArg (R t) (fixed 0)).trans (fixed t)
  · have fixed : R 0 x = x :=
      Submodule.reflection_mem_subspace_eq_self
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by simpa [w] using hux))
    change R 1 (R 0 x) = v
    rw [fixed]
    simpa [R,w] using Submodule.reflection_sub he

/-- If contacts across a cut are confined to at most d-2 pivot vertices,
every point in the moving part stays strictly separated from every outside
nonpivot for its entire orbit with the pivot distances fixed. -/
lemma blocked_cuts {d m : ℕ} {r : ℝ} (hr : 0 < r)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (hx : ∀ i, ‖x i‖ = 2)
    (hg : ∀ i j, i ≠ j → r ≤ dist (x i) (x j)) :
    ∃ y : Fin m → EuclideanSpace ℝ (Fin d), (∀ i, ‖y i‖ = 2) ∧
      (∀ i j, i ≠ j → r ≤ dist (y i) (y j)) ∧
      ∀ P A : Finset (Fin m), P.card + 1 < d →
      (∀ a ∈ A, ∀ b ∉ A, b ∉ P → r < dist (y a) (y b)) →
      ∀ a ∈ A, ∀ b ∉ A, b ∉ P → ∀ v : EuclideanSpace ℝ (Fin d),
        ‖v‖ = 2 → (∀ p ∈ P, dist (y a) (y p) = dist v (y p)) → r < dist v (y b) := by
  classical
  obtain ⟨y,hy,hsep,hmax⟩ := maximal_contacts hr x hx hg
  refine ⟨y,hy,hsep,?_⟩
  intro P A hp hab a ha b hb hbp v hv he
  by_cases hav : y a = v
  · rw [← hav]; exact hab a ha b hb hbp
  obtain ⟨g,hc,h0,hpiv,hv'⟩ := hinge y P hp (y a) v ((hy a).trans hv.symm) hav he
  let z (t : ℝ) (i : Fin m) := if i ∈ A then g t (y i) else y i
  have cross (t : ℝ) (i j : Fin m) (hi : i ∈ A) (hj : j ∉ A)
      (h : dist (y i) (y j) = r) : dist (z t i) (z t j) = r := by
    have hjp : j ∈ P := by
      by_contra hn
      exact (hab i hi j hj hn).ne h.symm
    simp only [z, if_pos hi,if_neg hj]
    rw [← hpiv t j hjp, (g t).dist_map, h]
  have fix (t : ℝ) (i j : Fin m) (h : dist (y i) (y j) = r) :
      dist (z t i) (z t j) = r := by
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · simpa only [z,if_pos hi,if_pos hj, (g t).dist_map] using h
    · exact cross t i j hi hj h
    · rw [dist_comm]; exact cross t j i hj hi (by rw [dist_comm,h])
    · simpa only [z,if_neg hi,if_neg hj] using h
  have hc' (i : Fin m) : Continuous (fun t => z t i) := by
    by_cases hi : i ∈ A
    · simpa only [z,if_pos hi] using hc (y i)
    · simp only [z,if_neg hi]; exact continuous_const
  have hz (i : Fin m) : z 0 i = y i := by simp [z,h0]
  have hn (t : ℝ) (i : Fin m) : ‖z t i‖ = 2 := by
    by_cases hi : i ∈ A <;> simp [z,hi,hy]
  simpa only [z,if_pos ha,if_neg hb,hv'] using hmax z hc' hz hn fix a b (hab a ha b hb hbp)

/-- The graph of pairs at distance r stays connected on deleting any vertex.
We state connectedness by the existence of an edge across every cut. -/
lemma no_separator {d m : ℕ} (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) (hy : ∀ i, ‖y i‖ = 2)
    (hsep : ∀ i j, i ≠ j → r ≤ dist (y i) (y j))
    (block : ∀ P A : Finset (Fin m), P.card + 1 < d →
      (∀ a ∈ A, ∀ b ∉ A, b ∉ P → r < dist (y a) (y b)) →
      ∀ a ∈ A, ∀ b ∉ A, b ∉ P → ∀ v : EuclideanSpace ℝ (Fin d),
        ‖v‖ = 2 → (∀ p ∈ P, dist (y a) (y p) = dist v (y p)) → r < dist v (y b)) :
    ∀ p : Fin m, ∀ A : Finset (Fin m), p ∉ A → A.Nonempty →
      (∃ j, j ∉ A ∧ j ≠ p) →
      ∃ a ∈ A, ∃ b ∉ A, b ≠ p ∧ dist (y a) (y b) = r := by
  classical
  have edge (A : Finset (Fin m)) (i j : Fin m) (hi : i ∈ A) (hj : j ∉ A) :
      ∃ a ∈ A, ∃ b ∉ A, dist (y a) (y b) = r := by
    by_contra! h
    have strict : ∀ a ∈ A, ∀ b ∉ A, b ∉ (∅ : Finset (Fin m)) → r < dist (y a) (y b) := by
      intro a ha b hb _
      exact (hsep a b (by rintro rfl; contradiction)).lt_of_ne (h a ha b hb).symm
    have hbad := block ∅ A (by simp; omega) strict i hi j hj (by simp) (y j)
      (hy j) (by simp)
    rw [dist_self] at hbad
    exact hr.not_ge hbad.le
  rintro p A hp ⟨i,hi⟩ ⟨j,hj,hjp⟩
  by_contra! h
  have strict : ∀ a ∈ A, ∀ b ∉ A, b ∉ ({p} : Finset (Fin m)) →
      r < dist (y a) (y b) := by
    intro a ha b hb hbp
    have ne : b ≠ p := by simpa using hbp
    exact (hsep a b (by rintro rfl; contradiction)).lt_of_ne (h a ha b hb ne).symm
  obtain ⟨a,ha,b,hb,h₁⟩ := edge A i p hi hp
  have eb : b = p := by
    by_contra ne; exact h a ha b hb ne h₁
  subst b
  obtain ⟨u,hu,v,hv,h₂⟩ := edge (insert p A) p j (by simp) (by simp [hj,hjp])
  simp only [Finset.mem_insert,not_or] at hv
  have eu : u = p := by
    rcases Finset.mem_insert.mp hu with e|e
    · exact e
    · exact (h u e v hv.2 hv.1 h₂).elim
  subst u
  have equal (q : Fin m) (hq : q ∈ ({p} : Finset (Fin m))) :
      dist (y a) (y q) = dist (y v) (y q) := by
    rw [Finset.mem_singleton.mp hq,h₁,dist_comm,h₂]
  have hbad := block {p} A (by simp; omega) strict a ha v hv.2
    (by simpa using hv.1) (y v) (hy v) equal
  rw [dist_self] at hbad
  exact hr.not_ge hbad.le

/-- Compactness supplies the greatest minimum chord distance. -/
lemma best_distance {d m : ℕ} (hm : 1 < m)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (hx : ∀ i, ‖x i‖ = 2)
    (hg : ∀ i j, i ≠ j → 2 ≤ dist (x i) (x j)) :
    ∃ r : ℝ, 2 ≤ r ∧
      (∃ y : Fin m → EuclideanSpace ℝ (Fin d), (∀ i, ‖y i‖ = 2) ∧
        ∀ i j, i ≠ j → r ≤ dist (y i) (y j)) ∧
      ∀ z : Fin m → EuclideanSpace ℝ (Fin d), (∀ i, ‖z i‖ = 2) →
        ∃ i j, i ≠ j ∧ dist (z i) (z j) ≤ r := by
  classical
  let A : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have ne : A.Nonempty := by
    refine ⟨(⟨0,by omega⟩,⟨1,by omega⟩), ?_⟩
    simp [A]
  let S : Set (Fin m → EuclideanSpace ℝ (Fin d)) := {y | ∀ i, ‖y i‖ = 2}
  have comp : IsCompact S := by
    have h := isCompact_univ_pi (fun _ : Fin m =>
      isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 2)
    simpa [Set.pi,S,Metric.mem_sphere] using h
  let f (p : Fin m × Fin m) (z : Fin m → EuclideanSpace ℝ (Fin d)) := dist (z p.1) (z p.2)
  let D (z : Fin m → EuclideanSpace ℝ (Fin d)) := A.inf' ne (fun p => f p z)
  have cont : Continuous D := Continuous.finset_inf'_apply (f := f) ne
    fun p _ => (continuous_apply p.1).dist (continuous_apply p.2)
  obtain ⟨y,hy,hmax⟩ := comp.exists_isMaxOn (show S.Nonempty from ⟨x,hx⟩) cont.continuousOn
  refine ⟨D y, le_trans ?_ (hmax hx), ⟨y,hy,?_⟩,?_⟩
  · exact Finset.le_inf' ne _ (fun p hp => hg p.1 p.2 (Finset.mem_filter.mp hp).2)
  · intro i j hij
    exact Finset.inf'_le (fun p => f p y) (show (i,j) ∈ A by simp [A,hij])
  · intro z hz
    obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_inf' ne (fun p => f p z)
    exact ⟨p.1,p.2,(Finset.mem_filter.mp hp).2,he.ge.trans (hmax hz)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-429112.lean#L896-L924 (via LTS Wiki)
theorem gordan {ι : Type} [Fintype ι] {n : ℕ} (w : ι → Fin n → ℝ) :
    (∃ d : Fin n → ℝ, ∀ j, ∑ k, w j k * d k < 0) ∨
    (∃ l : ι → ℝ, (∀ j, 0 ≤ l j) ∧ ∑ j, l j = 1 ∧ ∀ k, ∑ j, l j * w j k = 0) := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun l => ∑ j, l j • w j
      map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro c x; simp [Finset.smul_sum, smul_smul] }
  let K : Set (Fin n → ℝ) := L '' stdSimplex ℝ ι
  by_cases h0 : (0 : Fin n → ℝ) ∈ K
  · right
    obtain ⟨l, ⟨hl0, hl1⟩, hl⟩ := h0
    refine ⟨l, hl0, hl1, fun k => ?_⟩
    have := congrFun hl k
    simpa [L, Finset.sum_apply] using this
  · left
    have hKc : IsCompact K := (isCompact_stdSimplex ℝ ι).image L.continuous_of_finiteDimensional
    have hKv : Convex ℝ K := (convex_stdSimplex ℝ ι).linear_image L
    obtain ⟨f, u, hfK, hu⟩ := geometric_hahn_banach_closed_point hKv hKc.isClosed h0
    refine ⟨fun k => f (fun j => if k = j then 1 else 0), fun j => ?_⟩
    have hwj : w j ∈ K := by
      refine ⟨fun i => if i = j then 1 else 0, ⟨fun x => by positivity, by simp⟩, ?_⟩
      simp [L]
    have h1 := hfK _ hwj
    rw [map_zero] at hu
    have e := LinearMap.pi_apply_eq_sum_univ (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (w j)
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at e
    rw [e] at h1
    linarith

/-- The finite-dimensional theorem of alternatives in a form suitable for
the differential of a list of active constraints. -/
lemma linear_alternative {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (L : V →ₗ[ℝ] (ι → ℝ)) (hn : ¬ ∃ v, ∀ i, L v i < 0) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ v, ∑ i, w i * L v i = 0 := by
  classical
  let b := Module.finBasis ℝ V
  rcases gordan (fun i j => L (b j) i) with ⟨v,hv⟩|⟨w,hw,h1,hz⟩
  · exfalso; apply hn
    refine ⟨∑ j, v j • b j, fun i => ?_⟩
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [mul_comm] using hv i
  · refine ⟨w,hw,h1,?_⟩
    intro v
    rw [← b.sum_repr v]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    simp_rw [mul_left_comm (w _) (b.repr v j), ← Finset.mul_sum]
    rw [hz,mul_zero]

/-- Normalizing x + t v to the sphere projects its initial velocity onto
the tangent space at x. -/
lemma normalize_velocity {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 2) :
    HasDerivAt (fun t : ℝ => (2 / ‖x + t • v‖) • (x + t • v))
      (v - (⟪v,x⟫_ℝ / 4) • x) 0 := by
  let f : ℝ → EuclideanSpace ℝ (Fin d) := fun t => x + t • v
  have h0 : f 0 = x := by simp [f]
  have hf : HasDerivAt f v 0 := by
    simpa only [f,one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hg : HasDerivAt (fun t => ‖f t‖) (⟪v,x⟫_ℝ / 2) 0 := by
    have h := hf.norm_sq.sqrt (by rw [h0,hx]; norm_num)
    simp only [Real.sqrt_sq (norm_nonneg _), h0, hx, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2), real_inner_comm v x] at h
    convert h using 1
    ring
  have h := ((hasDerivAt_const (0:ℝ) (2:ℝ)).fun_div hg (by rw [h0,hx]; norm_num)).fun_smul hf
  simp only [h0,hx] at h
  rw [show (2:ℝ)/2 = 1 by norm_num,one_smul,
    show ((0:ℝ)*2-2*(⟪v,x⟫_ℝ/2))/2^2 = -(⟪v,x⟫_ℝ/4) by ring,neg_smul,
    ← sub_eq_add_neg] at h
  exact h

lemma decreases {f : ℝ → ℝ} {s : ℝ} (hd : HasDerivAt f s 0) (hs : s < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t < f 0 := by
  filter_upwards [hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hs),
    self_mem_nhdsWithin] with t ht hp
  have hpos : 0 < t := hp
  change t⁻¹ * (f (0+t) - f 0) < 0 at ht
  rw [zero_add,inv_mul_lt_iff₀ hpos,mul_zero,sub_neg] at ht
  exact ht

/-- A simultaneous strict first-order decrease at every contact would
raise the minimum distance, contradicting global optimality. -/
lemma no_descent {d m : ℕ} {r : ℝ}
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (hx : ∀ i, ‖x i‖ = 2)
    (hg : ∀ i j, i ≠ j → r ≤ dist (x i) (x j))
    (best : ∀ z : Fin m → EuclideanSpace ℝ (Fin d), (∀ i, ‖z i‖ = 2) →
        ∃ i j, i ≠ j ∧ dist (z i) (z j) ≤ r)
    (v : Fin m → EuclideanSpace ℝ (Fin d))
    (hneg : ∀ i j, dist (x i) (x j) = r →
      ⟪v i, x j - (1-r^2/8) • x i⟫_ℝ + ⟪v j, x i - (1-r^2/8) • x j⟫_ℝ < 0) :
    False := by
  let z (i : Fin m) (t : ℝ) := (2 / ‖x i + t • v i‖) • (x i + t • v i)
  have hzero (i : Fin m) : z i 0 = x i := by
    simp [z,hx]
  have hd (i : Fin m) : HasDerivAt (z i) (v i - (⟪v i,x i⟫_ℝ/4) • x i) 0 :=
    normalize_velocity _ _ (hx i)
  have normed : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, ‖z i t‖ = 2 := by
    apply Filter.eventually_all.mpr
    intro i
    have cont : Continuous (fun t : ℝ => ‖x i + t • v i‖) := by fun_prop
    have h0 : (0:ℝ) < ‖x i + (0:ℝ) • v i‖ := by simp [hx]
    filter_upwards [(cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds h0)] with t ht
    have hp : 0 < ‖x i + t • v i‖ := ht
    rw [show z i t = (2 / ‖x i + t • v i‖) • (x i + t • v i) from rfl, norm_smul,
      Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']
  have stretch : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → r < dist (z i t) (z j t) := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    rcases (hg i j hij).eq_or_lt with he|he
    · have hprod : ⟪x i,x j⟫_ℝ = 4-r^2/2 := by
        have h : dist (x i) (x j) ^ 2 = r^2 := by rw [← he]
        rw [dist_eq_norm,norm_sub_sq_real,hx,hx] at h
        linarith
      have hder := HasDerivAt.inner ℝ (hd i) (hd j)
      have hlt : ⟪z i 0, v j - (⟪v j,x j⟫_ℝ/4) • x j⟫_ℝ +
          ⟪v i - (⟪v i,x i⟫_ℝ/4) • x i, z j 0⟫_ℝ < 0 := by
        have neg := hneg i j he.symm
        rw [hzero,hzero,inner_sub_right,inner_sub_left,real_inner_smul_left,real_inner_smul_right,
          real_inner_comm (v j) (x i),hprod]
        simp only [inner_sub_right,real_inner_smul_right] at neg
        linarith
      filter_upwards [decreases hder hlt,normed] with t ht hn _
      simp only [hzero,hprod] at ht
      have hsq : r^2 < dist (z i t) (z j t)^2 := by
        rw [dist_eq_norm,norm_sub_sq_real,hn,hn]
        linarith
      nlinarith [dist_nonneg (x := z i t) (y := z j t)]
    · have hc : ContinuousAt (fun t => dist (z i t) (z j t)) 0 :=
        (hd i).continuousAt.dist (hd j).continuousAt
      have h0 : r < dist (z i 0) (z j 0) := by simpa [hzero] using he
      filter_upwards [(hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds h0)]
        with t ht _
      exact ht
  obtain ⟨t,ht,hsep⟩ := (normed.and stretch).exists
  obtain ⟨i,j,hne,hh⟩ := best (fun i => z i t) ht
  exact (hsep i j hne).not_ge hh

set_option maxHeartbeats 800000 in
/-- The active pairs of an optimal code carry a nonnegative equilibrium
stress. Each undirected edge is counted twice in the normalization. -/
lemma contact_equilibrium {d m : ℕ} {r : ℝ}
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (hx : ∀ i, ‖x i‖ = 2)
    (hg : ∀ i j, i ≠ j → r ≤ dist (x i) (x j))
    (best : ∀ z : Fin m → EuclideanSpace ℝ (Fin d), (∀ i, ‖z i‖ = 2) →
        ∃ i j, i ≠ j ∧ dist (z i) (z j) ≤ r) :
    ∃ w : Fin m → Fin m → ℝ,
      (∀ i j, 0 ≤ w i j) ∧ (∀ i j, w i j = w j i) ∧
      (∀ i j, dist (x i) (x j) ≠ r → w i j = 0) ∧
      (∑ i, ∑ j, w i j) = 2 ∧
      ∀ i, (∑ j, w i j • (x j - (1-r^2/8) • x i)) = 0 := by
  classical
  let G (i j : Fin m) := x j - (1-r^2/8) • x i
  let L : ((Fin m → EuclideanSpace ℝ (Fin d)) × ℝ) →ₗ[ℝ] (Fin m × Fin m → ℝ) :=
    { toFun := fun v p =>
        if dist (x p.1) (x p.2) = r then
          ⟪v.1 p.1,G p.1 p.2⟫_ℝ + ⟪v.1 p.2,G p.2 p.1⟫_ℝ else v.2
      map_add' := by
        intro u v
        funext p
        by_cases h : dist (x p.1) (x p.2) = r
        · simp only [h,if_true, Prod.fst_add,Pi.add_apply,inner_add_left]; ring
        · simp [h]
      map_smul' := by
        intro c v
        funext p
        by_cases h : dist (x p.1) (x p.2) = r
        · simp [h,real_inner_smul_left,mul_add]
        · simp [h] }
  have hnot : ¬ ∃ v, ∀ p, L v p < 0 := by
    rintro ⟨v,hv⟩
    apply no_descent x hx hg best v.1
    intro i j hij
    simpa [L,hij,G] using hv (i,j)
  obtain ⟨u,hu,h1,hz⟩ := linear_alternative L hnot
  let W (i j : Fin m) := if dist (x i) (x j) = r then u (i,j) else 0
  have hW (i j : Fin m) : 0 ≤ W i j := by
    unfold W; split
    · exact hu _
    · exact le_rfl
  have hsum : (∑ i, ∑ j, W i j) = 1 := by
    calc
      _ = ∑ p, (u p - u p * L (0,1) p) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        by_cases h : dist (x i) (x j) = r <;> simp [L,h,W]
      _ = 1 := by rw [Finset.sum_sub_distrib,h1,hz,sub_zero]
  have hbal (v : Fin m → EuclideanSpace ℝ (Fin d)) :
      (∑ i, ∑ j, (W i j + W j i) * ⟪v i,G i j⟫_ℝ) = 0 := by
    rw [← hz (v,0), Fintype.sum_prod_type]
    simp only [add_mul,Finset.sum_add_distrib]
    rw [show (∑ i, ∑ j, W j i * ⟪v i,G i j⟫_ℝ) =
        ∑ j, ∑ i, W j i * ⟪v i,G i j⟫_ℝ from Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    by_cases h : dist (x i) (x j) = r <;> simp [L,h,W,mul_add]
  refine ⟨fun i j => W i j + W j i,fun i j => add_nonneg (hW i j) (hW j i),
    fun i j => add_comm _ _,?_,?_,?_⟩
  · intro i j h
    have h' : dist (x j) (x i) ≠ r := by rwa [dist_comm]
    simp [W,h,h']
  · simp only [Finset.sum_add_distrib]
    rw [show (∑ i, ∑ j, W j i) = ∑ j, ∑ i, W j i from Finset.sum_comm,hsum]
    norm_num
  · intro i
    apply ext_inner_left ℝ
    intro v
    have h := hbal (fun a => if a=i then v else 0)
    rw [Finset.sum_eq_single i] at h
    · simp only [if_true] at h
      rw [inner_zero_right,inner_sum]
      simp only [real_inner_smul_right]
      exact h
    · intro b _ hbi
      simp [hbi]
    · simp

/-- If all neighbors lie on the weakly negative side of v, whereas
the center is on the other side or on the separating plane, it can
break all contacts at once. Normalization supplies a strict improvement
even when every first derivative vanishes. -/
lemma loosen {d m : ℕ} {r : ℝ} (hr : 0 < r) (hr' : r^2 < 8)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (hz : ∀ i, ‖z i‖ = 2)
    (hg : ∀ i j, i ≠ j → r ≤ dist (z i) (z j))
    (i : Fin m) (v : EuclideanSpace ℝ (Fin d)) (hv : v ≠ 0)
    (hi : 0 ≤ ⟪v,z i⟫_ℝ)
    (hn : ∀ j, dist (z i) (z j) = r → ⟪v,z j⟫_ℝ ≤ 0) :
    ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 2 ∧ ∀ j, i ≠ j → r < dist x (z j) := by
  let y (t : ℝ) := z i + t • v
  let x (t : ℝ) := (2 / ‖y t‖) • y t
  have grow (t : ℝ) (ht : 0 < t) : 2 < ‖y t‖ := by
    have hp : 0 < ‖t • v‖ := norm_pos_iff.mpr (smul_ne_zero ht.ne' hv)
    have h : 4 < ‖y t‖^2 := by
      unfold y
      rw [norm_add_sq_real,hz,real_inner_smul_right,real_inner_comm v (z i)]
      nlinarith [mul_nonneg ht.le hi]
    nlinarith [norm_nonneg (y t)]
  have unit (t : ℝ) (ht : 0 < t) : ‖x t‖ = 2 := by
    have pos : 0 < ‖y t‖ := by linarith [grow t ht]
    unfold x
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ pos.ne']
  have hc : ContinuousAt x 0 := (normalize_velocity (z i) v (hz i)).continuousAt
  have h0 : x 0 = z i := by simp [x,y,hz]
  have stretch : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, i ≠ j → r < dist (x t) (z j) := by
    refine Filter.eventually_all.mpr fun j => ?_
    by_cases hj : i = j
    · exact Eventually.of_forall fun _ h => (h hj).elim
    rcases (hg i j hj).eq_or_lt with he|he
    · have base : ⟪z i,z j⟫_ℝ = 4-r^2/2 := by
        have eq : dist (z i) (z j)^2 = r^2 := by rw [← he]
        rw [dist_eq_norm,norm_sub_sq_real,hz,hz] at eq
        linarith
      filter_upwards [self_mem_nhdsWithin] with t ht _
      have pos : 0 < t := ht
      have inc := grow t pos
      have drop : ⟪x t,z j⟫_ℝ < 4-r^2/2 := by
        have py : 0 < ‖y t‖ := by linarith
        unfold x
        rw [real_inner_smul_left,div_mul_eq_mul_div,div_lt_iff₀ py]
        unfold y
        rw [inner_add_left,real_inner_smul_left,base]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos pos.le (hn j he.symm),
          mul_lt_mul_of_pos_left inc (show 0 < 4-r^2/2 by linarith)]
      have sq : r^2 < dist (x t) (z j)^2 := by
        rw [dist_eq_norm,norm_sub_sq_real,unit t pos,hz]
        linarith
      nlinarith [dist_nonneg (x:=x t) (y:=z j)]
    · have ct : ContinuousAt (fun t => dist (x t) (z j)) 0 := hc.dist continuousAt_const
      have he' : r < dist (x 0) (z j) := by rwa [h0]
      filter_upwards [(ct.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds he')] with t ht _
      exact ht
  obtain ⟨t,ht,ht'⟩ := (stretch.and self_mem_nhdsWithin).exists
  exact ⟨x t,unit t ht',ht⟩

set_option maxHeartbeats 900000 in
/-- Displace vertices until there are no contacts outside a minimal set S
of unchanged centers. Each center in S is then locally blocked by S. -/
lemma stable_set {d m : ℕ} {r : ℝ} (hr : 0 < r) (hr' : r^2 < 8)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) (hy : ∀ i, ‖y i‖ = 2)
    (hg : ∀ i j, i ≠ j → r ≤ dist (y i) (y j))
    (best : ∀ z : Fin m → EuclideanSpace ℝ (Fin d), (∀ i, ‖z i‖ = 2) →
        ∃ i j, i ≠ j ∧ dist (z i) (z j) ≤ r) :
    ∃ (S : Finset (Fin m)) (z : Fin m → EuclideanSpace ℝ (Fin d)),
      S.Nonempty ∧ (∀ i, ‖z i‖ = 2) ∧ (∀ i ∈ S, z i = y i) ∧
      (∀ i j, i ≠ j → r ≤ dist (z i) (z j)) ∧
      (∀ i j, dist (z i) (z j) = r → i ∈ S ∧ j ∈ S) ∧
      ∀ i ∈ S, ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 ≤ ⟪v,y i⟫_ℝ →
        ∃ j ∈ S, dist (y i) (y j) = r ∧ 0 < ⟪v,y j⟫_ℝ := by
  classical
  let family : Set (Finset (Fin m)) := {S | ∃ z : Fin m → EuclideanSpace ℝ (Fin d),
    (∀ i, ‖z i‖ = 2) ∧ (∀ i ∈ S, z i = y i) ∧
    (∀ i j, i ≠ j → r ≤ dist (z i) (z j)) ∧
    ∀ i j, dist (z i) (z j) = r → i ∈ S ∧ j ∈ S}
  obtain ⟨S,⟨z,hz,fix,sep,act⟩,hmin⟩ :=
    Set.exists_min_image family Finset.card (Set.toFinite family)
      ⟨Finset.univ,y,hy,fun _ _ => rfl,hg,fun _ _ _ => by simp⟩
  obtain ⟨a,b,ne,le⟩ := best z hz
  refine ⟨S,z,⟨a,(act a b (le.antisymm (sep a b ne))).1⟩,hz,fix,sep,act,?_⟩
  intro i hi v hv hvi
  by_contra! bad
  have neg (j : Fin m) (he : dist (z i) (z j) = r) : ⟪v,z j⟫_ℝ ≤ 0 := by
    have hj := (act i j he).2
    rw [fix i hi,fix j hj] at he
    rw [fix j hj]
    exact bad j hj he
  obtain ⟨x,hx,loose⟩ := loosen hr hr' z hz sep i v hv (by rwa [fix i hi]) neg
  let u (j : Fin m) := if j = i then x else z j
  have red : S.erase i ∈ family := by
    refine ⟨u,?_,?_,?_,?_⟩
    · intro j
      by_cases h : j = i <;> simp [u,h,hx,hz]
    · intro j hj
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
      simp [u,ne,fix j mem]
    · intro j k ne
      by_cases h : j = i
      · subst j
        simpa [u,ne.symm] using (loose k ne).le
      by_cases e : k = i
      · subst k
        rw [dist_comm]
        simpa [u,h] using (loose j (Ne.symm h)).le
      simpa [u,h,e] using sep j k ne
    · intro j k he
      have ne : j ≠ k := by
        rintro rfl
        rw [dist_self] at he
        exact hr.ne he
      by_cases h : j = i
      · subst j
        simp only [u,if_pos rfl,if_neg ne.symm] at he
        exact ((loose k ne).ne he.symm).elim
      by_cases e : k = i
      · subst k
        rw [dist_comm] at he
        simp only [u,if_pos rfl,if_neg h] at he
        exact ((loose j (Ne.symm h)).ne he.symm).elim
      simp only [u,if_neg h,if_neg e] at he
      exact ⟨Finset.mem_erase.mpr ⟨h,(act j k he).1⟩,
        Finset.mem_erase.mpr ⟨e,(act j k he).2⟩⟩
  exact (Finset.card_erase_lt_of_mem hi).not_ge (hmin _ red)

/-- A set of neighbors blocking all directions has rank at least d. -/
lemma degree_floor {d m : ℕ} {r : ℝ}
    (y : Fin m → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m))
    (stable : ∀ i ∈ S, ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 ≤ ⟪v,y i⟫_ℝ →
        ∃ j ∈ S, dist (y i) (y j) = r ∧ 0 < ⟪v,y j⟫_ℝ)
    (i : Fin m) (hi : i ∈ S) (T : Finset (Fin m))
    (cover : ∀ j ∈ S, dist (y i) (y j) = r → j ∈ T) : d ≤ T.card := by
  classical
  by_contra! ht
  let K := Submodule.span ℝ ((T.image y : Finset _) : Set (EuclideanSpace ℝ (Fin d)))
  have hk : finrank ℝ K < d :=
    lt_of_le_of_lt ((finrank_span_finset_le_card (T.image y)).trans Finset.card_image_le) ht
  have hb : Kᗮ ≠ ⊥ := by
    intro h
    have hdim := K.finrank_add_finrank_orthogonal
    rw [h,finrank_bot,finrank_euclideanSpace_fin] at hdim
    omega
  obtain ⟨u,hu,hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have orth (j : Fin m) (hj : j ∈ S) (e : dist (y i) (y j) = r) : ⟪u,y j⟫_ℝ = 0 :=
    (K.mem_orthogonal' _).mp hu _ (Submodule.subset_span
      (Finset.mem_image_of_mem y (cover j hj e)))
  rcases le_total 0 ⟪u,y i⟫_ℝ with pos|neg
  · obtain ⟨j,hj,e,h⟩ := stable i hi u hu0 pos
    exact h.ne (orth j hj e).symm
  · obtain ⟨j,hj,e,h⟩ := stable i hi (-u) (neg_ne_zero.mpr hu0)
      (by rw [inner_neg_left]; linarith)
    rw [inner_neg_left,orth j hj e] at h
    linarith

/-- Each nonempty union of components of the stable set contains an
entire contact edge in every open hemisphere. At a maximizing vertex,
the tangent projection of the pole tests local blocking. -/
lemma hemisphere_edge {d m : ℕ} {r : ℝ} (hr : 0 < r)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) (hy : ∀ i, ‖y i‖ = 2) (S : Finset (Fin m))
    (stable : ∀ i ∈ S, ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 ≤ ⟪v,y i⟫_ℝ →
        ∃ j ∈ S, dist (y i) (y j) = r ∧ 0 < ⟪v,y j⟫_ℝ) :
    (∀ A : Finset (Fin m), A ⊆ S → A.Nonempty →
        (∀ i ∈ A, ∀ j ∈ S, dist (y i) (y j) = r → j ∈ A) →
        ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 →
        ∃ i ∈ A, ∃ j ∈ A, dist (y i) (y j) = r ∧ 0 < ⟪v,y i⟫_ℝ ∧ 0 < ⟪v,y j⟫_ℝ) := by
  intro A sub ne closed v hv
  obtain ⟨i,hi,maximal⟩ := Finset.exists_max_image A (fun j => ⟪v,y j⟫_ℝ) ne
  have below (j : Fin m) (e : dist (y i) (y j) = r) : ⟪y i,y j⟫_ℝ < 4 := by
    have eq : dist (y i) (y j)^2 = r^2 := by rw [e]
    rw [dist_eq_norm,norm_sub_sq_real,hy,hy] at eq
    nlinarith
  have self : ⟪y i,y i⟫_ℝ = 4 := by rw [real_inner_self_eq_norm_sq,hy]; norm_num
  have pos : 0 < ⟪v,y i⟫_ℝ := by
    by_contra! h
    let t := ⟪v,y i⟫_ℝ / 4
    have nt : t ≤ 0 := by unfold t; linarith
    have hn : v - t • y i ≠ 0 := by
      intro eq
      have he := sub_eq_zero.mp eq
      have nz : t ≠ 0 := by
        intro e
        rw [e,zero_smul] at he
        exact hv he
      obtain ⟨j,hj,e,_⟩ := stable i (sub hi) (y i) (by
        intro hz
        have hnorm := hy i
        rw [hz,norm_zero] at hnorm
        norm_num at hnorm) (by linarith)
      have hmax := maximal j (closed i hi j hj e)
      rw [he,real_inner_smul_left,real_inner_smul_left,self] at hmax
      exact (mul_lt_mul_of_neg_left (below j e) (lt_of_le_of_ne nt nz)).not_ge hmax
    have tangent : 0 ≤ ⟪v-t • y i,y i⟫_ℝ := by
      rw [inner_sub_left,real_inner_smul_left,self]
      unfold t
      linarith
    obtain ⟨j,hj,e,hjv⟩ := stable i (sub hi) _ hn tangent
    rw [inner_sub_left,real_inner_smul_left] at hjv
    have hmax := maximal j (closed i hi j hj e)
    have mul := mul_le_mul_of_nonpos_left (below j e).le nt
    unfold t at mul hjv
    linarith
  obtain ⟨j,hj,e,hjv⟩ := stable i (sub hi) v hv pos.le
  exact ⟨i,hi,j,closed i hi j hj e,e,pos,hjv⟩

set_option maxHeartbeats 1100000 in
/-- The complement of any closed cap of chord radius r contains a path
of length two in the stable set. Perturb the tangent direction at the
lowest center to avoid choosing the same neighbor twice. -/
lemma outside_path {d m : ℕ} {r : ℝ} (hr : 2 ≤ r) (hr' : r^2 < 22/5)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) (hy : ∀ i, ‖y i‖ = 2)
    (S : Finset (Fin m)) (ne : S.Nonempty)
    (stable : ∀ i ∈ S, ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 ≤ ⟪v,y i⟫_ℝ →
        ∃ j ∈ S, dist (y i) (y j) = r ∧ 0 < ⟪v,y j⟫_ℝ) :
    (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 2 →
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, b ≠ c ∧
          dist (y a) (y b) = r ∧ dist (y a) (y c) = r ∧
          r < dist x (y a) ∧ r < dist x (y b) ∧ r < dist x (y c)) := by
  intro x hx
  let s := 1-r^2/8
  have slo : 9/20 < s := by unfold s; linarith
  have shi : s ≤ 1/2 := by unfold s; nlinarith
  have self (j) : ⟪y j,y j⟫_ℝ = 4 := by rw [real_inner_self_eq_norm_sq,hy]; norm_num
  have adjacent (i j) (e : dist (y i) (y j) = r) : ⟪y i,y j⟫_ℝ = 4*s := by
    have h : dist (y i) (y j)^2 = r^2 := by rw [e]
    rw [dist_eq_norm,norm_sub_sq_real,hy,hy] at h
    unfold s
    linarith
  have lower (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 2) (j : Fin m) :
      -4 ≤ ⟪u,y j⟫_ℝ := by
    have h := sq_nonneg ‖u+y j‖
    rw [norm_add_sq_real,hu,hy] at h
    linarith
  have far (j : Fin m) (h : ⟪x,y j⟫_ℝ < 4*s) : r < dist x (y j) := by
    have e : r^2 < dist x (y j)^2 := by
      rw [dist_eq_norm,norm_sub_sq_real,hx,hy]
      unfold s at h
      linarith
    nlinarith [dist_nonneg (x:=x) (y:=y j)]
  have nx : -x ≠ 0 := neg_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [hx]; norm_num))
  obtain ⟨i,hi,_,_,_,lt,_⟩ := hemisphere_edge (by linarith : 0 < r) y hy S stable S
    (fun _ h => h) ne (fun _ _ _ h _ => h) (-x) nx
  rw [inner_neg_left] at lt
  obtain ⟨a,ha,lowest⟩ := Finset.exists_min_image S (fun j => ⟪x,y j⟫_ℝ) ne
  let h := ⟪x,y a⟫_ℝ / 4
  have ax : ⟪x,y a⟫_ℝ = 4*h := by unfold h; ring
  have hn : h < 0 := by linarith [lowest i hi]
  have hl : -1 ≤ h := by linarith [lower x hx a]
  obtain ⟨b,hb,e,neg⟩ := stable a ha (-x) nx (by rw [inner_neg_left]; linarith)
  rw [inner_neg_left] at neg
  let v := -(1+s) • x + h • (y b + y a) - (1/20:ℝ) • (y b - s • y a)
  have atA : ⟪v,y a⟫_ℝ = 0 := by
    unfold v
    simp only [inner_sub_left,inner_add_left,real_inner_smul_left,
      real_inner_comm (y a) (y b),adjacent a b e,self,ax]
    ring
  have atB : ⟪v,y b⟫_ℝ < 0 := by
    unfold v
    simp only [inner_sub_left,inner_add_left,real_inner_smul_left,adjacent a b e,self]
    have comp := mul_le_mul_of_nonneg_left (lowest b hb) (by linarith : 0 ≤ 1+s)
    rw [ax] at comp
    nlinarith
  have nv : v ≠ 0 := by intro he; rw [he,inner_zero_left] at atB; exact lt_irrefl _ atB
  obtain ⟨c,hc,f,pos⟩ := stable a ha v nv atA.ge
  have bc : b ≠ c := by rintro rfl; linarith
  refine ⟨a,ha,b,hb,c,hc,bc,e,f,far a (by linarith),far b (by linarith),far c ?_⟩
  by_contra! close
  unfold v at pos
  simp only [inner_sub_left,inner_add_left,real_inner_smul_left,adjacent a c f] at pos
  have hlow := lower (y b) (hy b) c
  have h1 := mul_le_mul_of_nonpos_left (add_le_add_left hlow (4*s)) hn.le
  have h2 := mul_le_mul_of_nonpos_right hl (show 4*s + -4 ≤ 0 by linarith)
  have h3 := mul_le_mul_of_nonneg_left close (by linarith : 0 ≤ 1+s)
  nlinarith

/-- A vertex and the three centers strictly outside its contact cap
are all excluded from its set of at least d neighbors. -/
lemma stable_size {d m : ℕ} {r : ℝ} (hr : 0 < r)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) (hy : ∀ i, ‖y i‖ = 2)
    (S : Finset (Fin m)) (ne : S.Nonempty)
    (deg : ∀ i ∈ S, ∀ T : Finset (Fin m), (∀ j ∈ S, dist (y i) (y j) = r → j ∈ T) →
        d ≤ T.card)
    (path : (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 2 →
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, b ≠ c ∧
          dist (y a) (y b) = r ∧ dist (y a) (y c) = r ∧
          r < dist x (y a) ∧ r < dist x (y b) ∧ r < dist x (y c))) : d+4 ≤ S.card := by
  obtain ⟨i,hi⟩ := ne
  obtain ⟨a,ha,b,hb,c,hc,bc,ab,ac,ia,ib,ic⟩ := path (y i) (hy i)
  have na : i ≠ a := by rintro rfl; rw [dist_self] at ia; linarith
  have nb : i ≠ b := by rintro rfl; rw [dist_self] at ib; linarith
  have nc : i ≠ c := by rintro rfl; rw [dist_self] at ic; linarith
  have nab : a ≠ b := by rintro rfl; rw [dist_self] at ab; linarith
  have nac : a ≠ c := by rintro rfl; rw [dist_self] at ac; linarith
  let P : Finset (Fin m) := {i,a,b,c}
  have sub : P ⊆ S := by
    intro j hj
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with e|e|e|e <;> subst j <;> assumption
  have card : P.card = 4 := by simp [P,na,nb,nc,nab,nac,bc]
  have lower : d ≤ (S \ P).card := by
    apply deg i hi
    intro j hj e
    refine Finset.mem_sdiff.mpr ⟨hj,?_⟩
    simp only [P,Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl|rfl|rfl)
    · rw [dist_self] at e
      linarith
    · linarith
    · linarith
    · linarith
  have sum := Finset.card_sdiff_add_card_eq_card sub
  omega

/-- The same subset that blocks every one-center escape carries a
normalized nonnegative equilibrium stress for the original code. -/
lemma stable_equilibrium {d m : ℕ} {r : ℝ} (hr : 2 ≤ r) (hr' : r^2 < 22/5)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) (hy : ∀ i, ‖y i‖ = 2)
    (hg : ∀ i j, i ≠ j → r ≤ dist (y i) (y j))
    (best : ∀ z : Fin m → EuclideanSpace ℝ (Fin d), (∀ i, ‖z i‖ = 2) →
        ∃ i j, i ≠ j ∧ dist (z i) (z j) ≤ r) :
    ∃ S : Finset (Fin m), S.Nonempty ∧ d+4 ≤ S.card ∧
      (∀ i ∈ S, ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 ≤ ⟪v,y i⟫_ℝ →
        ∃ j ∈ S, dist (y i) (y j) = r ∧ 0 < ⟪v,y j⟫_ℝ) ∧
      (∀ i ∈ S, ∀ T : Finset (Fin m), (∀ j ∈ S, dist (y i) (y j) = r → j ∈ T) →
        d ≤ T.card) ∧
      (∀ A : Finset (Fin m), A ⊆ S → A.Nonempty →
        (∀ i ∈ A, ∀ j ∈ S, dist (y i) (y j) = r → j ∈ A) →
        ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 →
        ∃ i ∈ A, ∃ j ∈ A, dist (y i) (y j) = r ∧ 0 < ⟪v,y i⟫_ℝ ∧ 0 < ⟪v,y j⟫_ℝ) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 2 →
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, b ≠ c ∧
          dist (y a) (y b) = r ∧ dist (y a) (y c) = r ∧
          r < dist x (y a) ∧ r < dist x (y b) ∧ r < dist x (y c)) ∧
      ∃ w : Fin m → Fin m → ℝ,
        (∀ i j, 0 ≤ w i j) ∧ (∀ i j, w i j = w j i) ∧
        (∀ i j, i ∉ S → w i j = 0) ∧ (∀ i j, dist (y i) (y j) ≠ r → w i j = 0) ∧
        (∑ i, ∑ j, w i j) = 2 ∧
        ∀ i, (∑ j, w i j • (y j - (1-r^2/8) • y i)) = 0 := by
  obtain ⟨S,z,hS,hz,fix,sep,act,block⟩ := stable_set (by linarith) (by linarith) y hy hg best
  obtain ⟨w,pos,symm,supp,tot,bal⟩ := contact_equilibrium z hz sep best
  have deg := degree_floor y S block
  have path := outside_path hr hr' y hy S hS block
  have hpos : 0 < r := by linarith
  refine ⟨S,hS,stable_size hpos y hy S hS deg path,block,deg,
    hemisphere_edge hpos y hy S block,path,w,pos,symm,?_,?_,tot,?_⟩
  · intro i j hi
    exact supp i j (fun h => hi (act i j h).1)
  · intro i j hd
    apply supp
    intro h
    obtain ⟨hi,hj⟩ := act i j h
    rw [fix i hi,fix j hj] at h
    exact hd h
  · intro i
    rw [← bal i]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : dist (z i) (z j) = r
    · obtain ⟨hi,hj⟩ := act i j h
      rw [fix i hi,fix j hj]
    · rw [supp i j h,zero_smul,zero_smul]

namespace Spherical
open Finset

/-- Extend differentiation at zero linearly off its natural domain.
Only identities on differentiable polynomials will be used. -/
lemma derivative_extension :
    ∃ D : (ℝ → ℝ) →ₗ[ℝ] ℝ, ∀ (f : ℝ → ℝ) (r : ℝ), HasDerivAt f r 0 → D f = r := by
  let W : Submodule ℝ (ℝ → ℝ) :=
    { carrier := {f | DifferentiableAt ℝ f 0}
      add_mem' := fun h g => DifferentiableAt.add h g
      zero_mem' := differentiableAt_const _
      smul_mem' := fun c _ h => DifferentiableAt.const_smul h c }
  let L : W →ₗ[ℝ] ℝ :=
    { toFun := fun f => deriv f.1 0
      map_add' := by
        intro f g
        exact ((DifferentiableAt.hasDerivAt f.2).add
          (DifferentiableAt.hasDerivAt g.2)).deriv
      map_smul' := by
        intro c f
        exact ((DifferentiableAt.hasDerivAt f.2).const_smul c).deriv }
  obtain ⟨D,hD⟩ := L.exists_extend
  refine ⟨D, fun f r h => ?_⟩
  exact (LinearMap.congr_fun hD (⟨f,h.differentiableAt⟩ : W)).trans h.deriv

/-- Apply a single linear functional to a vector of functions before
taking a dot product against a fixed vector. -/
lemma map_dot {n : ℕ} (D : (ℝ → ℝ) →ₗ[ℝ] ℝ)
    (f : ℝ → Fin n → ℝ) (v : Fin n → ℝ) (a b : ℝ) :
    (fun k => a*f 0 k - b*D (fun t => f t k)) ⬝ᵥ v =
      a*(f 0 ⬝ᵥ v) - b*D (fun t => f t ⬝ᵥ v) := by
  have e : (fun t => f t ⬝ᵥ v) = ∑ k, v k • (fun t => f t k) := by
    funext t
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [e,map_sum]
  simp only [map_smul,smul_eq_mul,dotProduct,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma shift_dot {d : ℕ} (x y : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    ((x + t • Pi.single i 1) ⬝ᵥ (x + t • Pi.single i 1) =
      x ⬝ᵥ x + 2*x i*t + t^2) ∧
    ((x + t • Pi.single i 1) ⬝ᵥ y = x ⬝ᵥ y + y i*t) := by
  simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,
    dotProduct_single,single_dotProduct, Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul]
  constructor <;> ring

set_option maxHeartbeats 1200000 in
/-- Gram matrices stay positive under the harmonic raising operation in
each variable. The two one-variable derivative identities are scalar
polynomial calculations. -/
lemma gram_raise {d : ℕ} (a b : ℝ) (hb : 0 < b)
    (p A B C D E F q : ℝ → ℝ → ℝ)
    (hp : ∃ (n : ℕ) (f : (Fin d → ℝ) → Fin n → ℝ) (c : ℝ), 0 < c ∧
      ∀ x y, f x ⬝ᵥ f y = c * p ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y))
    (left : ∀ X Y z s t : ℝ, ∃ h : ℝ,
      HasDerivAt (fun r : ℝ => p ((X+2*s*r+r^2)*Y) (z+t*r)) h 0 ∧
      a*s*p (X*Y) z - X*h = s*A (X*Y) z + X*t*B (X*Y) z)
    (right : ∀ X Y z s t : ℝ, ∃ h : ℝ,
      HasDerivAt (fun r : ℝ => s*A (X*(Y+2*t*r+r^2)) (z+s*r) +
        X*(t+r)*B (X*(Y+2*t*r+r^2)) (z+s*r)) h 0 ∧
      a*t*(s*A (X*Y) z + X*t*B (X*Y) z) - Y*h =
        s*t*C (X*Y) z + X*t^2*D (X*Y) z + Y*s^2*E (X*Y) z + F (X*Y) z)
    (sum : ∀ u z : ℝ, z*C u z + u*(D u z + E u z) + d*F u z = b*q u z) :
    ∃ (n : ℕ) (f : (Fin d → ℝ) → Fin n → ℝ) (c : ℝ), 0 < c ∧
      ∀ x y, f x ⬝ᵥ f y = c * q ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y) := by
  obtain ⟨n,f,c,hc,hp⟩ := hp
  obtain ⟨L,hL⟩ := derivative_extension
  let g (x : Fin d → ℝ) (i : Fin d) (k : Fin n) :=
    a*x i*f x k - (x ⬝ᵥ x)*L (fun t => f (x + t • Pi.single i 1) k)
  have gdot (x : Fin d → ℝ) (i : Fin d) (v : Fin n → ℝ) :
      g x i ⬝ᵥ v = a*x i*(f x ⬝ᵥ v) -
        (x ⬝ᵥ x)*L (fun t => f (x + t • Pi.single i 1) ⬝ᵥ v) := by
    let l (t : ℝ) := f (x + t • Pi.single i 1)
    have h0 : l 0 = f x := by simp [l]
    have h := map_dot L l v (a*x i) (x ⬝ᵥ x)
    rw [h0] at h
    exact h
  have gf (x y : Fin d → ℝ) (i : Fin d) :
      g x i ⬝ᵥ f y = c * (x i*A ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y) +
        (x ⬝ᵥ x)*y i*B ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y)) := by
    obtain ⟨h,hder,he⟩ := left (x ⬝ᵥ x) (y ⬝ᵥ y) (x ⬝ᵥ y) (x i) (y i)
    rw [gdot x]
    simp only [hp,(shift_dot x y i _).1,(shift_dot x y i _).2]
    rw [hL _ _ (hder.const_mul c)]
    linear_combination c * he
  have gg (x y : Fin d → ℝ) (i : Fin d) :
      g x i ⬝ᵥ g y i = c * (x i*y i*C ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y) +
        (x ⬝ᵥ x)*(y i)^2*D ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y) +
        (y ⬝ᵥ y)*(x i)^2*E ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y) +
        F ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y)) := by
    obtain ⟨h,hder,he⟩ := right (x ⬝ᵥ x) (y ⬝ᵥ y) (x ⬝ᵥ y) (x i) (y i)
    rw [dotProduct_comm,gdot y]
    simp only [dotProduct_comm _ (g x i),gf,(shift_dot y x i _).1,dotProduct_add,
      dotProduct_smul,dotProduct_single,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,
      smul_eq_mul,mul_one]
    simp_rw [mul_comm _ (x i)]
    rw [hL _ _ (hder.const_mul c)]
    linear_combination c * he
  let G (x : Fin d → ℝ) (j : Fin (d*n)) :=
    g x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  refine ⟨d*n,G,c*b,mul_pos hc hb,?_⟩
  intro x y
  have hg : G x ⬝ᵥ G y = ∑ i, g x i ⬝ᵥ g y i := by
    unfold dotProduct
    rw [← Equiv.sum_comp (finProdFinEquiv (m:=d) (n:=n)), Fintype.sum_prod_type]
    simp only [G,Equiv.symm_apply_apply]
  rw [hg]
  simp only [gg,← Finset.mul_sum,Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul, sq]
  have e := sum ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y)
  unfold dotProduct at *
  linear_combination c * e

/- Write u = (x · x)(y · y), z = x · y. Start with H₁ = z. The
successive Hₗ on the unit sphere are positive multiples of the usual
Gegenbauer kernels. No general positivity theorem is needed here.

For degree l put a = d+2l−2. On each component of the feature map the
raising operator is a xᵢ − ‖x‖² ∂ᵢ. In the first variable this sends the
kernel p to xᵢ A + ‖x‖² yᵢ B, with A = a p − 2u ∂ᵤ p and B = −∂z p.
Repeating in y gives the C,D,E,F terms of gram_raise. Every use below
has only scalar derivative identities and a polynomial identity left. -/
lemma kernel1 {d : ℕ} (_hd : 0 < d) :
    ∃ (n : ℕ) (f : (Fin d → ℝ) → Fin n → ℝ) (c : ℝ), 0 < c ∧
      ∀ x y, f x ⬝ᵥ f y = c *
        (fun _ z => z)
          ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y) := by
  exact ⟨d,id,1,by norm_num,fun x y => by simp⟩

set_option maxHeartbeats 1800000 in
lemma kernel2 {d : ℕ} (hd : 0 < d) :
    ∃ (n : ℕ) (f : (Fin d → ℝ) → Fin n → ℝ) (c : ℝ), 0 < c ∧
      ∀ x y, f x ⬝ᵥ f y = c *
        (fun u z => (d:ℝ)*z^2 - u)
          ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y) := by
  refine gram_raise (d:ℝ) (d:ℝ) (by positivity)
    (fun _ z => z)
    (fun _ z => (d:ℝ)*z)
    (fun _ _ => -1)
    (fun _ z => (d:ℝ)^2*z)
    (fun _ _ => -(d:ℝ))
    (fun _ _ => -(d:ℝ))
    (fun u _ => u)
    (fun u z => (d:ℝ)*z^2 - u)
    (kernel1 hd) ?_ ?_ ?_
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hz := (hr.const_mul t).const_add z
    have hp := hz
    refine ⟨_, hp, ?_⟩
    norm_num
    ring
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hz := (hr.const_mul s).const_add z
    have ht := hr.const_add t
    have hA := (hz.const_mul ((d:ℝ)))
    have hB := (hasDerivAt_const (0:ℝ) (-1:ℝ))
    refine ⟨_, (hA.const_mul s).fun_add ((ht.const_mul X).fun_mul hB), ?_⟩
    norm_num
    ring
  · intro u z
    ring

set_option maxHeartbeats 1800000 in
lemma kernel3 {d : ℕ} (hd : 0 < d) :
    ∃ (n : ℕ) (f : (Fin d → ℝ) → Fin n → ℝ) (c : ℝ), 0 < c ∧
      ∀ x y, f x ⬝ᵥ f y = c *
        (fun u z => (d+2:ℝ)*z^3 - 3*(u*z))
          ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y) := by
  refine gram_raise (d+2:ℝ) ((d+2:ℝ)*(d:ℝ)) (by positivity)
    (fun u z => (d:ℝ)*z^2 - u)
    (fun u z => (d:ℝ)*(d+2:ℝ)*z^2 - (d:ℝ)*u)
    (fun _ z => -2*(d:ℝ)*z)
    (fun u z => (d:ℝ)*(d+2:ℝ)^2*z^2 - (d:ℝ)^2*u + 2*(d:ℝ)*u)
    (fun _ z => -2*(d:ℝ)*(d+2:ℝ)*z)
    (fun _ z => -2*(d:ℝ)*(d+2:ℝ)*z)
    (fun u z => 2*(d:ℝ)*(u*z))
    (fun u z => (d+2:ℝ)*z^3 - 3*(u*z))
    (kernel2 hd) ?_ ?_ ?_
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*s)).const_add X).fun_add (hr.fun_pow 2)).mul_const Y
    have hz := (hr.const_mul t).const_add z
    have hp := (((hz.fun_pow 2).const_mul ((d:ℝ))).fun_sub
      hu)
    refine ⟨_, hp, ?_⟩
    norm_num
    ring
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*t)).const_add Y).fun_add (hr.fun_pow 2)).const_mul X
    have hz := (hr.const_mul s).const_add z
    have ht := hr.const_add t
    have hA := (((hz.fun_pow 2).const_mul ((d:ℝ)*(d+2:ℝ))).fun_sub
      (hu.const_mul ((d:ℝ))))
    have hB := (hz.const_mul (-2*(d:ℝ)))
    refine ⟨_, (hA.const_mul s).fun_add ((ht.const_mul X).fun_mul hB), ?_⟩
    norm_num
    ring
  · intro u z
    ring

set_option maxHeartbeats 1800000 in
lemma kernel4 {d : ℕ} (hd : 0 < d) :
    ∃ (n : ℕ) (f : (Fin d → ℝ) → Fin n → ℝ) (c : ℝ), 0 < c ∧
      ∀ x y, f x ⬝ᵥ f y = c *
        (fun u z => (d+2:ℝ)*(d+4:ℝ)*z^4 - 6*(d+2:ℝ)*(u*z^2) + 3*u^2)
          ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y) := by
  refine gram_raise (d+4:ℝ) (d+4:ℝ) (by positivity)
    (fun u z => (d+2:ℝ)*z^3 - 3*(u*z))
    (fun u z => (d+2:ℝ)*(d+4:ℝ)*z^3 - 3*(d+2:ℝ)*(u*z))
    (fun u z => -3*(d+2:ℝ)*z^2 + 3*u)
    (fun u z => (d+2:ℝ)*(d+4:ℝ)^2*z^3 - 3*(d+2:ℝ)^2*(u*z) + 6*(d+2:ℝ)*(u*z))
    (fun u z => -3*(d+2:ℝ)*(d+4:ℝ)*z^2 + 3*(d+2:ℝ)*u)
    (fun u z => -3*(d+2:ℝ)*(d+4:ℝ)*z^2 + 3*(d+2:ℝ)*u)
    (fun u z => 3*(d+2:ℝ)*(u*z^2) - 3*u^2)
    (fun u z => (d+2:ℝ)*(d+4:ℝ)*z^4 - 6*(d+2:ℝ)*(u*z^2) + 3*u^2)
    (kernel3 hd) ?_ ?_ ?_
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*s)).const_add X).fun_add (hr.fun_pow 2)).mul_const Y
    have hz := (hr.const_mul t).const_add z
    have hp := (((hz.fun_pow 3).const_mul ((d+2:ℝ))).fun_sub
      ((hu.fun_mul hz).const_mul (3)))
    refine ⟨_, hp, ?_⟩
    norm_num
    ring
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*t)).const_add Y).fun_add (hr.fun_pow 2)).const_mul X
    have hz := (hr.const_mul s).const_add z
    have ht := hr.const_add t
    have hA := (((hz.fun_pow 3).const_mul ((d+2:ℝ)*(d+4:ℝ))).fun_sub
      ((hu.fun_mul hz).const_mul (3*(d+2:ℝ))))
    have hB := (((hz.fun_pow 2).const_mul (-3*(d+2:ℝ))).fun_add
      (hu.const_mul (3)))
    refine ⟨_, (hA.const_mul s).fun_add ((ht.const_mul X).fun_mul hB), ?_⟩
    norm_num
    ring
  · intro u z
    ring

set_option maxHeartbeats 1800000 in
lemma kernel5 {d : ℕ} (hd : 0 < d) :
    ∃ (n : ℕ) (f : (Fin d → ℝ) → Fin n → ℝ) (c : ℝ), 0 < c ∧
      ∀ x y, f x ⬝ᵥ f y = c *
        (fun u z => (d+4:ℝ)*(d+6:ℝ)*z^5 - 10*(d+4:ℝ)*(u*z^3) + 15*(u^2*z))
          ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y) := by
  refine gram_raise (d+6:ℝ) ((d+6:ℝ)*(d+2:ℝ)) (by positivity)
    (fun u z => (d+2:ℝ)*(d+4:ℝ)*z^4 - 6*(d+2:ℝ)*(u*z^2) + 3*u^2)
    (fun u z => (d+2:ℝ)*(d+4:ℝ)*(d+6:ℝ)*z^4 - 6*(d+2:ℝ)*(d+4:ℝ)*(u*z^2) + 3*(d+2:ℝ)*u^2)
    (fun u z => -4*(d+2:ℝ)*(d+4:ℝ)*z^3 + 12*(d+2:ℝ)*(u*z))
    (fun u z => (d+2:ℝ)*(d+4:ℝ)*(d+6:ℝ)^2*z^4 - 6*(d+2:ℝ)*(d+4:ℝ)^2*(u*z^2) + 3*(d+2:ℝ)^2*u^2 + 12*(d+2:ℝ)*(d+4:ℝ)*(u*z^2) - 12*(d+2:ℝ)*u^2)
    (fun u z => -4*(d+2:ℝ)*(d+4:ℝ)*(d+6:ℝ)*z^3 + 12*(d+2:ℝ)*(d+4:ℝ)*(u*z))
    (fun u z => -4*(d+2:ℝ)*(d+4:ℝ)*(d+6:ℝ)*z^3 + 12*(d+2:ℝ)*(d+4:ℝ)*(u*z))
    (fun u z => 4*(d+2:ℝ)*(d+4:ℝ)*(u*z^3) - 12*(d+2:ℝ)*(u^2*z))
    (fun u z => (d+4:ℝ)*(d+6:ℝ)*z^5 - 10*(d+4:ℝ)*(u*z^3) + 15*(u^2*z))
    (kernel4 hd) ?_ ?_ ?_
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*s)).const_add X).fun_add (hr.fun_pow 2)).mul_const Y
    have hz := (hr.const_mul t).const_add z
    have hp := ((((hz.fun_pow 4).const_mul ((d+2:ℝ)*(d+4:ℝ))).fun_sub
      ((hu.fun_mul (hz.fun_pow 2)).const_mul (6*(d+2:ℝ)))).fun_add
      ((hu.fun_pow 2).const_mul (3)))
    refine ⟨_, hp, ?_⟩
    norm_num
    ring
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*t)).const_add Y).fun_add (hr.fun_pow 2)).const_mul X
    have hz := (hr.const_mul s).const_add z
    have ht := hr.const_add t
    have hA := ((((hz.fun_pow 4).const_mul ((d+2:ℝ)*(d+4:ℝ)*(d+6:ℝ))).fun_sub
      ((hu.fun_mul (hz.fun_pow 2)).const_mul (6*(d+2:ℝ)*(d+4:ℝ)))).fun_add
      ((hu.fun_pow 2).const_mul (3*(d+2:ℝ))))
    have hB := (((hz.fun_pow 3).const_mul (-4*(d+2:ℝ)*(d+4:ℝ))).fun_add
      ((hu.fun_mul hz).const_mul (12*(d+2:ℝ))))
    refine ⟨_, (hA.const_mul s).fun_add ((ht.const_mul X).fun_mul hB), ?_⟩
    norm_num
    ring
  · intro u z
    ring

set_option maxHeartbeats 1800000 in
lemma kernel6 {d : ℕ} (hd : 0 < d) :
    ∃ (n : ℕ) (f : (Fin d → ℝ) → Fin n → ℝ) (c : ℝ), 0 < c ∧
      ∀ x y, f x ⬝ᵥ f y = c *
        (fun u z => (d+4:ℝ)*(d+6:ℝ)*(d+8:ℝ)*z^6 - 15*(d+4:ℝ)*(d+6:ℝ)*(u*z^4) + 45*(d+4:ℝ)*(u^2*z^2) - 15*u^3)
          ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y) := by
  refine gram_raise (d+8:ℝ) (d+8:ℝ) (by positivity)
    (fun u z => (d+4:ℝ)*(d+6:ℝ)*z^5 - 10*(d+4:ℝ)*(u*z^3) + 15*(u^2*z))
    (fun u z => (d+4:ℝ)*(d+6:ℝ)*(d+8:ℝ)*z^5 - 10*(d+4:ℝ)*(d+6:ℝ)*(u*z^3) + 15*(d+4:ℝ)*(u^2*z))
    (fun u z => -5*(d+4:ℝ)*(d+6:ℝ)*z^4 + 30*(d+4:ℝ)*(u*z^2) - 15*u^2)
    (fun u z => (d+4:ℝ)*(d+6:ℝ)*(d+8:ℝ)^2*z^5 - 10*(d+4:ℝ)*(d+6:ℝ)^2*(u*z^3) + 15*(d+4:ℝ)^2*(u^2*z) + 20*(d+4:ℝ)*(d+6:ℝ)*(u*z^3) - 60*(d+4:ℝ)*(u^2*z))
    (fun u z => -5*(d+4:ℝ)*(d+6:ℝ)*(d+8:ℝ)*z^4 + 30*(d+4:ℝ)*(d+6:ℝ)*(u*z^2) - 15*(d+4:ℝ)*u^2)
    (fun u z => -5*(d+4:ℝ)*(d+6:ℝ)*(d+8:ℝ)*z^4 + 30*(d+4:ℝ)*(d+6:ℝ)*(u*z^2) - 15*(d+4:ℝ)*u^2)
    (fun u z => 5*(d+4:ℝ)*(d+6:ℝ)*(u*z^4) - 30*(d+4:ℝ)*(u^2*z^2) + 15*u^3)
    (fun u z => (d+4:ℝ)*(d+6:ℝ)*(d+8:ℝ)*z^6 - 15*(d+4:ℝ)*(d+6:ℝ)*(u*z^4) + 45*(d+4:ℝ)*(u^2*z^2) - 15*u^3)
    (kernel5 hd) ?_ ?_ ?_
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*s)).const_add X).fun_add (hr.fun_pow 2)).mul_const Y
    have hz := (hr.const_mul t).const_add z
    have hp := ((((hz.fun_pow 5).const_mul ((d+4:ℝ)*(d+6:ℝ))).fun_sub
      ((hu.fun_mul (hz.fun_pow 3)).const_mul (10*(d+4:ℝ)))).fun_add
      (((hu.fun_pow 2).fun_mul hz).const_mul (15)))
    refine ⟨_, hp, ?_⟩
    norm_num
    ring
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*t)).const_add Y).fun_add (hr.fun_pow 2)).const_mul X
    have hz := (hr.const_mul s).const_add z
    have ht := hr.const_add t
    have hA := ((((hz.fun_pow 5).const_mul ((d+4:ℝ)*(d+6:ℝ)*(d+8:ℝ))).fun_sub
      ((hu.fun_mul (hz.fun_pow 3)).const_mul (10*(d+4:ℝ)*(d+6:ℝ)))).fun_add
      (((hu.fun_pow 2).fun_mul hz).const_mul (15*(d+4:ℝ))))
    have hB := ((((hz.fun_pow 4).const_mul (-5*(d+4:ℝ)*(d+6:ℝ))).fun_add
      ((hu.fun_mul (hz.fun_pow 2)).const_mul (30*(d+4:ℝ)))).fun_sub
      ((hu.fun_pow 2).const_mul (15)))
    refine ⟨_, (hA.const_mul s).fun_add ((ht.const_mul X).fun_mul hB), ?_⟩
    norm_num
    ring
  · intro u z
    ring

/-- Each kernel has nonnegative total mass on every finite unit code. -/
lemma gram_sum {d m : ℕ} (p : ℝ → ℝ → ℝ)
    (hp : ∃ (n : ℕ) (f : (Fin d → ℝ) → Fin n → ℝ) (c : ℝ), 0 < c ∧
      ∀ x y, f x ⬝ᵥ f y = c * p ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y))
    (u : Fin m → Fin d → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1) :
    0 ≤ ∑ i, ∑ j, p 1 (u i ⬝ᵥ u j) := by
  obtain ⟨n,f,c,hc,hf⟩ := hp
  let v := ∑ i, f (u i)
  have h : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  unfold v at h
  simp only [sum_dotProduct,dotProduct_sum,hf,hu,one_mul,← Finset.mul_sum] at h
  rw [Finset.sum_comm]
  exact nonneg_of_mul_nonneg_right h hc

/-- Complete a square in the feature space against the tag at a unit pole v.
The coefficient t may have either sign. -/
lemma gram_pole {d m : ℕ} (p : ℝ → ℝ → ℝ)
    (hp : ∃ (n : ℕ) (f : (Fin d → ℝ) → Fin n → ℝ) (c : ℝ), 0 < c ∧
      ∀ x y, f x ⬝ᵥ f y = c * p ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y))
    (u : Fin m → Fin d → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (v : Fin d → ℝ) (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    2*t*(∑ i, p 1 (u i ⬝ᵥ v)) - t^2*p 1 1 ≤ ∑ i, ∑ j, p 1 (u i ⬝ᵥ u j) := by
  obtain ⟨n,f,c,hc,hf⟩ := hp
  let z := ∑ i, f (u i)
  have a : z ⬝ᵥ z = c * ∑ i, ∑ j, p 1 (u i ⬝ᵥ u j) := by
    unfold z
    rw [sum_dotProduct]
    simp only [dotProduct_sum,hf,hu,one_mul,← Finset.mul_sum]
  have b : z ⬝ᵥ f v = c * ∑ i, p 1 (u i ⬝ᵥ v) := by
    simp only [z,sum_dotProduct,hf,hu,hv,one_mul,← Finset.mul_sum]
  have s : 0 ≤ (z - t • f v) ⬝ᵥ (z - t • f v) :=
    Finset.sum_nonneg fun k _ => mul_self_nonneg _
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (f v) z,a,b,hf,hv,one_mul] at s
  apply le_of_mul_le_mul_left _ hc
  linear_combination s

/-- Off the diagonal the auxiliary polynomial is nonpositive. -/
lemma code_sum_upper {d m : ℕ} (u : Fin m → Fin d → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (f : ℝ → ℝ) (hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0) :
    (∑ i, ∑ j, f (u i ⬝ᵥ u j)) ≤ m * f 1 := by
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, if i = j then f 1 else 0 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hij : i = j
      · subst j
        simp [hu]
      · simpa [hij] using hf i j hij
    _ = _ := by simp

/- The auxiliary polynomial f uses the basis H₀,…,H₆ with H₀ = 1.
The first three nonconstant terms allow a correction at an arbitrary
unit pole. The lower bound on the pole polynomial is J. Taking p=q=r=J=0
recovers the ordinary bound. Keeping the double sum in pole_lower lets
us handle equality in a projected code later. -/
set_option maxHeartbeats 1600000 in
/-- Delsarte bound with a correction from the first three harmonics at one pole. -/
lemma pole_lower {d m : ℕ} (hd : 0 < d)
    (u : Fin m → Fin d → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (f : ℝ → ℝ)
    (a b c e g h k : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (hg : 0 ≤ g) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (heq : ∀ z : ℝ, f z = a + b*z + c*(d*z^2 - 1) +
      e*((d+2:ℝ)*z^3 - 3*z) + g*((d+2:ℝ)*(d+4)*z^4 - 6*(d+2)*z^2 + 3) +
      h*((d+4:ℝ)*(d+6)*z^5 - 10*(d+4)*z^3 + 15*z) +
      k*((d+4:ℝ)*(d+6)*(d+8)*z^6 - 15*(d+4)*(d+6)*z^4 + 45*(d+4)*z^2 - 15))
    (v : Fin d → ℝ) (hv : v ⬝ᵥ v = 1) (p q r J : ℝ)
    (hp : ∀ i, let z := u i ⬝ᵥ v
      J ≤ b*p*z + c*q*(d*z^2 - 1) + e*r*((d+2:ℝ)*z^3 - 3*z)) :
    (m:ℝ)*(m*a + 2*J) ≤ (∑ i, ∑ j, f (u i ⬝ᵥ u j)) + b*p^2 + c*q^2*((d:ℝ)-1) + e*r^2*((d:ℝ)-1) := by
  let L : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun F => ∑ i, ∑ j, F (u i ⬝ᵥ u j)
      map_add' := fun F G => by simp only [Pi.add_apply,Finset.sum_add_distrib]
      map_smul' := fun r F => by simp [Finset.mul_sum] }
  let K1 : ℝ → ℝ := (fun _ z => z) 1
  have h1 : 2*p*(∑ i, K1 (u i ⬝ᵥ v)) - p^2*K1 1 ≤ L K1 :=
    gram_pole (fun _ z => z) (kernel1 hd) u hu v hv p
  let K2 : ℝ → ℝ := (fun u z => (d:ℝ)*z^2 - u) 1
  have h2 : 2*q*(∑ i, K2 (u i ⬝ᵥ v)) - q^2*K2 1 ≤ L K2 :=
    gram_pole (fun u z => (d:ℝ)*z^2 - u) (kernel2 hd) u hu v hv q
  let K3 : ℝ → ℝ := (fun u z => (d+2:ℝ)*z^3 - 3*(u*z)) 1
  have h3 : 2*r*(∑ i, K3 (u i ⬝ᵥ v)) - r^2*K3 1 ≤ L K3 :=
    gram_pole (fun u z => (d+2:ℝ)*z^3 - 3*(u*z)) (kernel3 hd) u hu v hv r
  let K4 : ℝ → ℝ := (fun u z => (d+2:ℝ)*(d+4:ℝ)*z^4 - 6*(d+2:ℝ)*(u*z^2) + 3*u^2) 1
  have h4 : 0 ≤ L K4 := gram_sum
    (fun u z => (d+2:ℝ)*(d+4:ℝ)*z^4 - 6*(d+2:ℝ)*(u*z^2) + 3*u^2) (kernel4 hd) u hu
  let K5 : ℝ → ℝ := (fun u z => (d+4:ℝ)*(d+6:ℝ)*z^5 - 10*(d+4:ℝ)*(u*z^3) + 15*(u^2*z)) 1
  have h5 : 0 ≤ L K5 := gram_sum
    (fun u z => (d+4:ℝ)*(d+6:ℝ)*z^5 - 10*(d+4:ℝ)*(u*z^3) + 15*(u^2*z)) (kernel5 hd) u hu
  let K6 : ℝ → ℝ := (fun u z => (d+4:ℝ)*(d+6:ℝ)*(d+8:ℝ)*z^6 - 15*(d+4:ℝ)*(d+6:ℝ)*(u*z^4) + 45*(d+4:ℝ)*(u^2*z^2) - 15*u^3) 1
  have h6 : 0 ≤ L K6 := gram_sum
    (fun u z => (d+4:ℝ)*(d+6:ℝ)*(d+8:ℝ)*z^6 - 15*(d+4:ℝ)*(d+6:ℝ)*(u*z^4) + 45*(d+4:ℝ)*(u^2*z^2) - 15*u^3) (kernel6 hd) u hu
  have ident : f = (fun _ => a) + b • K1 + c • K2 + e • K3 + g • K4 + h • K5 + k • K6 := by
    funext z
    rw [heq]
    simp only [K1,K2,K3,K4,K5,K6,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hK1 : K1 1 = 1 := rfl
  have hK2 : K2 1 = (d:ℝ)-1 := by dsimp [K2]; ring
  have hK3 : K3 1 = (d:ℝ)-1 := by dsimp [K3]; ring
  rw [hK1] at h1
  rw [hK2] at h2
  rw [hK3] at h3
  have polar : (m:ℝ)*J ≤ b*p*(∑ i, K1 (u i ⬝ᵥ v)) +
      c*q*(∑ i, K2 (u i ⬝ᵥ v)) + e*r*(∑ i, K3 (u i ⬝ᵥ v)) := by
    calc
      _ = ∑ _ : Fin m, J := by simp
      _ ≤ ∑ i, (b*p*K1 (u i ⬝ᵥ v) + c*q*K2 (u i ⬝ᵥ v) + e*r*K3 (u i ⬝ᵥ v)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        apply le_trans (hp i)
        apply le_of_eq
        dsimp [K1,K2,K3]
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have ha : L (fun _ => a) = (m:ℝ)*(m*a) := by simp [L]
  have htop := congrArg L ident.symm
  simp only [map_add,map_smul,smul_eq_mul,ha] at htop
  linear_combination htop + 2 * polar + b * h1 + c * h2 + e * h3 + g * h4 + h * h5 + k * h6

set_option maxHeartbeats 1000000 in
/-- Delsarte bound with a correction from the first three harmonics at one pole. -/
lemma pole_bound {d m : ℕ} (hd : 0 < d)
    (u : Fin m → Fin d → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (f : ℝ → ℝ) (hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0)
    (a b c e g h k : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (hg : 0 ≤ g) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (heq : ∀ z : ℝ, f z = a + b*z + c*(d*z^2 - 1) +
      e*((d+2:ℝ)*z^3 - 3*z) + g*((d+2:ℝ)*(d+4)*z^4 - 6*(d+2)*z^2 + 3) +
      h*((d+4:ℝ)*(d+6)*z^5 - 10*(d+4)*z^3 + 15*z) +
      k*((d+4:ℝ)*(d+6)*(d+8)*z^6 - 15*(d+4)*(d+6)*z^4 + 45*(d+4)*z^2 - 15))
    (v : Fin d → ℝ) (hv : v ⬝ᵥ v = 1) (p q r J : ℝ)
    (hp : ∀ i, let z := u i ⬝ᵥ v
      J ≤ b*p*z + c*q*(d*z^2 - 1) + e*r*((d+2:ℝ)*z^3 - 3*z)) :
    (m:ℝ)*(m*a + 2*J) ≤ m*f 1 + b*p^2 + c*q^2*((d:ℝ)-1) + e*r^2*((d:ℝ)-1) := by
  have lower := pole_lower hd u hu f a b c e g h k hb hc he hg hh hk heq v hv p q r J hp
  exact lower.trans (by gcongr; exact code_sum_upper u hu f hf)

set_option maxHeartbeats 800000 in
/-- Delsarte bound in the unnormalized harmonic basis, through degree six. -/
lemma code_bound {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (u : Fin m → Fin d → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (f : ℝ → ℝ) (hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0)
    (a b c e g h k : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (hg : 0 ≤ g) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (heq : ∀ z : ℝ, f z = a + b*z + c*(d*z^2 - 1) +
      e*((d+2:ℝ)*z^3 - 3*z) + g*((d+2:ℝ)*(d+4)*z^4 - 6*(d+2)*z^2 + 3) +
      h*((d+4:ℝ)*(d+6)*z^5 - 10*(d+4)*z^3 + 15*z) +
      k*((d+4:ℝ)*(d+6)*(d+8)*z^6 - 15*(d+4)*(d+6)*z^4 + 45*(d+4)*z^2 - 15)) :
    (m:ℝ)*a ≤ f 1 := by
  let i : Fin m := ⟨0,hm⟩
  have h0 := pole_bound hd u hu f hf a b c e g h k hb hc he hg hh hk heq
    (u i) (hu i) 0 0 0 0 (by intro j; simp)
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) from by exact_mod_cast hm)
  simpa using h0

/-- Move from a radius-two kissing configuration to its unit Gram matrix. -/
lemma unit_gram {d m : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) (hy : ∀ i, ‖y i‖ = 2)
    (hs : ∀ i j, i ≠ j → r ≤ dist (y i) (y j)) :
    ∃ u : Fin m → Fin d → ℝ, (∀ i, u i ⬝ᵥ u i = 1) ∧
      (∀ i j, i ≠ j → -1 ≤ u i ⬝ᵥ u j ∧ u i ⬝ᵥ u j ≤ 1 - r^2/8) ∧
      ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → ∃ v : Fin d → ℝ, v ⬝ᵥ v = 1 ∧
        ∀ i, u i ⬝ᵥ v = ⟪y i,x⟫_ℝ / 2 := by
  let u (i : Fin m) : Fin d → ℝ := (1/2 : ℝ) • (y i).ofLp
  have pair (i j : Fin m) : u i ⬝ᵥ u j = 1 - dist (y i) (y j)^2/8 := by
    rw [dist_eq_norm,norm_sub_sq_real,hy,hy,EuclideanSpace.inner_eq_star_dotProduct]
    simp only [u,smul_dotProduct,dotProduct_smul,smul_eq_mul,star_trivial]
    rw [dotProduct_comm (y j).ofLp]
    ring
  refine ⟨u,fun i => by simp [pair],?_,?_⟩
  case refine_2 =>
    intro x hx
    refine ⟨x.ofLp,?_,fun i => ?_⟩
    · have hh := real_inner_self_eq_norm_sq x
      rw [EuclideanSpace.inner_eq_star_dotProduct,hx] at hh
      simpa only [star_trivial,one_pow] using hh
    · rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [u,smul_dotProduct,smul_eq_mul,star_trivial]
      rw [dotProduct_comm x.ofLp]
      ring
  intro i j hij
  rw [pair]
  have ht := dist_le_norm_add_norm (y i) (y j)
  rw [hy,hy] at ht
  constructor
  · linarith [pow_le_pow_left₀ dist_nonneg ht 2]
  · linarith [pow_le_pow_left₀ hr (hs i j hij) 2]

set_option maxHeartbeats 800000 in
/-- Exact polynomial certificate for 41 points in dimension 5. -/
lemma separation5 {r : ℝ} (hr : 0 ≤ r)
    (y : Fin 41 → EuclideanSpace ℝ (Fin 5)) (hy : ∀ i, ‖y i‖ = 2)
    (hs : ∀ i j, i ≠ j → r ≤ dist (y i) (y j)) : r^2 < 107/25 := by
  by_contra! h
  obtain ⟨u,hu,hg,_⟩ := unit_gram hr y hy hs
  let f (z : ℝ) := (200*z-93) * (3465*(4*z+3)^2*(5*z+1)^2)
  have hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0 := by
    intro i j hij
    obtain ⟨hl,hh⟩ := hg i j hij
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hc := code_bound (by decide) (by decide) u hu f hf
    15995826 73398270 37838031 48632400 6314000 2800000 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro z; unfold f; push_cast; ring)
  norm_num [f] at hc

set_option maxHeartbeats 800000 in
/-- Exact polynomial certificate for 73 points in dimension 6. -/
lemma separation6 {r : ℝ} (hr : 0 ≤ r)
    (y : Fin 73 → EuclideanSpace ℝ (Fin 6)) (hy : ∀ i, ‖y i‖ = 2)
    (hs : ∀ i j, i ≠ j → r ≤ dist (y i) (y j)) : r^2 < 526/125 := by
  by_contra! h
  obtain ⟨u,hu,hg,_⟩ := unit_gram hr y hy hs
  let f (z : ℝ) := (500*z-237) * (30*(3*z+2)^2*(8*z+1)^2)
  have hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0 := by
    intro i j hij
    obtain ⟨hl,hh⟩ := hg i j hij
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hc := code_bound (by decide) (by decide) u hu f hf
    219055 1278645 606919 946335 119808 72000 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro z; unfold f; push_cast; ring)
  norm_num [f] at hc

set_option maxHeartbeats 800000 in
/-- Exact polynomial certificate for 127 points in dimension 7. -/
lemma separation7 {r : ℝ} (hr : 0 ≤ r)
    (y : Fin 127 → EuclideanSpace ℝ (Fin 7)) (hy : ∀ i, ‖y i‖ = 2)
    (hs : ∀ i j, i ≠ j → r ≤ dist (y i) (y j)) : r^2 < 518/125 := by
  by_contra! h
  obtain ⟨u,hu,hg,_⟩ := unit_gram hr y hy hs
  let f (z : ℝ) := (500*z-241) * (9009*(z+1)*(12*z+7)^2*(16*z+1)^2)
  have hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0 := by
    intro i j hij
    obtain ⟨hl,hh⟩ := hg i j hij
    have h0 : 0 ≤ u i ⬝ᵥ u j + 1 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hc := code_bound (by decide) (by decide) u hu f hf
    3849250899 24071391435 11233485540 19749138640 2813021120 2101413888 77414400
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro z; unfold f; push_cast; ring)
  norm_num [f] at hc

/- For the pole certificates we assume the entire normalized code lies
in z ≥ −δ. The correction minus its lower bound factors as a positive
constant times (z+δ) times a square. The exact coefficients below also
give a strict contradiction after summing over all ordered pairs. -/
set_option maxHeartbeats 1200000 in
/-- Each unit pole sees a center strictly beyond the opposite parallel
at signed distance 2/9 from the origin. -/
lemma pole5 (y : Fin 41 → EuclideanSpace ℝ (Fin 5)) (hy : ∀ i, ‖y i‖ = 2)
    (hs : ∀ i j, i ≠ j → 2 ≤ dist (y i) (y j)) :
    ∀ x : EuclideanSpace ℝ (Fin 5), ‖x‖ = 1 → ∃ i, ⟪y i,x⟫_ℝ < -2/9 := by
  intro x hx
  by_contra! h
  obtain ⟨u,hu,hg,coord⟩ := unit_gram (by norm_num) y hy hs
  obtain ⟨v,hv,hv'⟩ := coord x hx
  let f (z : ℝ) := (2*z-1) * (385*(18*z+13)^2*(13*z+2)^2)
  have hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0 := by
    intro i j hij
    obtain ⟨hl,hh⟩ := hg i j hij
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hc := pole_bound (by decide) u hu f hf
    1733611 8508610 4507811 6160130 837980 425880 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro z; unfold f; push_cast; ring)
    v hv (428340/77351) (-204360/58543) (1003860/616013) 12778920 (by
      intro i
      dsimp only
      push_cast
      have h0 : 0 ≤ 9*(u i ⬝ᵥ v)+1 := by rw [hv']; linarith [h i]
      have h1 := mul_nonneg h0 (sq_nonneg (13*(u i ⬝ᵥ v)-8))
      linear_combination 46200 * h1)
  norm_num [f] at hc

set_option maxHeartbeats 1200000 in
/-- Each unit pole sees a center strictly beyond the opposite parallel
at signed distance 2/11 from the origin. -/
lemma pole6 (y : Fin 73 → EuclideanSpace ℝ (Fin 6)) (hy : ∀ i, ‖y i‖ = 2)
    (hs : ∀ i j, i ≠ j → 2 ≤ dist (y i) (y j)) :
    ∀ x : EuclideanSpace ℝ (Fin 6), ‖x‖ = 1 → ∃ i, ⟪y i,x⟫_ℝ < -2/11 := by
  intro x hx
  by_contra! h
  obtain ⟨u,hu,hg,coord⟩ := unit_gram (by norm_num) y hy hs
  obtain ⟨v,hv,hv'⟩ := coord x hx
  let f (z : ℝ) := (2*z-1) * (120*(z+1)*(14*z+9)^2*(21*z+2)^2)
  have hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0 := by
    intro i j hij
    obtain ⟨hl,hh⟩ := hg i j hij
    have h0 : 0 ≤ u i ⬝ᵥ u j + 1 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hc := pole_bound (by decide) u hu f hf
    798925 4344615 2190352 3455865 512589 341628 12348
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro z; unfold f; push_cast; ring)
    v hv (780850/96547) (-1294125/273794) (158950/76797) 8553000 (by
      intro i
      dsimp only
      push_cast
      have h0 : 0 ≤ 11*(u i ⬝ᵥ v)+1 := by rw [hv']; linarith [h i]
      have h1 := mul_nonneg h0 (sq_nonneg (17*(u i ⬝ᵥ v)-10))
      linear_combination 18000 * h1)
  norm_num [f] at hc

set_option maxHeartbeats 1200000 in
/-- Each unit pole sees a center strictly beyond the opposite parallel
at signed distance 6/25 from the origin. -/
lemma pole7 (y : Fin 127 → EuclideanSpace ℝ (Fin 7)) (hy : ∀ i, ‖y i‖ = 2)
    (hs : ∀ i j, i ≠ j → 2 ≤ dist (y i) (y j)) :
    ∀ x : EuclideanSpace ℝ (Fin 7), ‖x‖ = 1 → ∃ i, ⟪y i,x⟫_ℝ < -6/25 := by
  intro x hx
  by_contra! h
  obtain ⟨u,hu,hg,coord⟩ := unit_gram (by norm_num) y hy hs
  obtain ⟨v,hv,hv'⟩ := coord x hx
  let f (z : ℝ) := (2*z-1) * (9009*(z+1)*(9*z+5)^2*(25*z+1)^2)
  have hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0 := by
    intro i j hij
    obtain ⟨hl,hh⟩ := hg i j hij
    have h0 : 0 ≤ u i ⬝ᵥ u j + 1 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hc := pole_bound (by decide) u hu f hf
    16789656 109521048 51951132 94391836 13771667 10787175 425250
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro z; unfold f; push_cast; ring)
    v hv (2192025/200588) (-12187175/1924116) (511875/175124) 247297050 (by
      intro i
      dsimp only
      push_cast
      have h0 : 0 ≤ 25*(u i ⬝ᵥ v)+3 := by rw [hv']; linarith [h i]
      have h1 := mul_nonneg h0 (sq_nonneg (21*(u i ⬝ᵥ v)-11))
      linear_combination 225225 * h1)
  norm_num [f] at hc

lemma zero_of_dot_self {d : ℕ} (x : Fin d → ℝ) (h : x ⬝ᵥ x = 0) : x = 0 := by
  funext i
  have hz : x i * x i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (x j))).mp h i
      (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hz

/-- Equality with a strictly positive first harmonic forces all rows to sum
to zero. Every off-diagonal inner product is a root. -/
lemma tight_code {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (u : Fin m → Fin d → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (f : ℝ → ℝ) (hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0)
    (a b c e g : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (he : 0 ≤ e) (hg : 0 ≤ g)
    (heq : ∀ z : ℝ, f z = a + b*z + c*(d*z^2 - 1) +
      e*((d+2:ℝ)*z^3 - 3*z) + g*((d+2:ℝ)*(d+4)*z^4 - 6*(d+2)*z^2 + 3))
    (ht : f 1 = m*a) :
    (∀ i, ∑ j, u i ⬝ᵥ u j = 0) ∧ ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) = 0 := by
  let i : Fin m := ⟨0,hm⟩
  have lower := pole_lower hd u hu (fun z => f z - b*z) a 0 c e g 0 0
    le_rfl hc he hg le_rfl le_rfl (by intro z; rw [heq]; ring)
    (u i) (hu i) 0 0 0 0 (by intro j; simp)
  simp only [show (0:ℝ)^2 = 0 by norm_num,zero_mul,mul_zero,add_zero,Finset.sum_sub_distrib,← Finset.mul_sum] at lower
  have upper := code_sum_upper u hu f hf
  let v := ∑ i, u i
  have pos : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have vert : v ⬝ᵥ v = ∑ i, ∑ j, u i ⬝ᵥ u j := by
    unfold v
    rw [sum_dotProduct]
    simp only [dotProduct_sum]
  rw [← vert] at lower
  have eq : v ⬝ᵥ v = 0 := by
    apply le_antisymm _ pos
    apply nonpos_of_mul_nonpos_right _ hb
    rw [ht] at upper
    linarith only [lower,upper]
  have hz := zero_of_dot_self v eq
  constructor
  · intro j
    rw [← dotProduct_sum]
    change u j ⬝ᵥ v = 0
    rw [hz,dotProduct_zero]
  have bd (j k : Fin m) : f (u j ⬝ᵥ u k) ≤ if j = k then f 1 else 0 := by
    by_cases h : j = k
    · subst k
      simp [hu]
    · simpa [h] using hf j k h
  have total : (∑ j, ∑ k, f (u j ⬝ᵥ u k)) =
      ∑ j : Fin m, ∑ k : Fin m, if j = k then f 1 else 0 := by
    simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [eq,mul_zero,sub_zero] at lower
    apply le_antisymm upper
    rw [ht]
    exact lower
  have rows := (Finset.sum_eq_sum_iff_of_le
    (fun j _ => Finset.sum_le_sum (fun k _ => bd j k))).mp total
  intro j k hjk
  have same := (Finset.sum_eq_sum_iff_of_le (fun k _ => bd j k)).mp
    (rows j (Finset.mem_univ j)) k (Finset.mem_univ k)
  simpa [hjk] using same

/-- A row of a tight two-distance code has integral multiplicities. The
optional root −1 cannot occur since a third point would need two
opposite permitted inner products. -/
lemma row_integrality {d m : ℕ} (hm : 3 ≤ m)
    (u : Fin m → Fin d → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (row : ∀ i, ∑ j, u i ⬝ᵥ u j = 0)
    (a b : ℝ) (hb : 0 < b) (ha : b < a) (h1 : b < 1)
    (roots : ∀ i j, i ≠ j → u i ⬝ᵥ u j = -1 ∨ u i ⬝ᵥ u j = -a ∨ u i ⬝ᵥ u j = b) :
    ∃ n : ℕ, (n:ℝ)*(a+b) = 1 + ((m:ℝ)-1)*b := by
  classical
  let i : Fin m := ⟨0,by omega⟩
  have ordinary (j : Fin m) (hij : i ≠ j) : u i ⬝ᵥ u j = -a ∨ u i ⬝ᵥ u j = b := by
    rcases roots i j hij with eq | h
    · obtain ⟨k,hi,hj⟩ : ∃ k : Fin m, i ≠ k ∧ j ≠ k := by
        by_cases e : j.val = 1
        · exact ⟨⟨2,by omega⟩,by simp [i],by
          intro h
          have val : j.val = 2 := congrArg Fin.val h
          omega⟩
        · exact ⟨⟨1,by omega⟩,by simp [i],fun h => e (congrArg Fin.val h)⟩
      have hz : u i + u j = 0 := by
        apply zero_of_dot_self
        rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm (u j) (u i),hu,hu,eq]
        norm_num
      have he : u i ⬝ᵥ u k + u j ⬝ᵥ u k = 0 := by
        rw [← add_dotProduct,hz,zero_dotProduct]
      rcases roots i k hi with h|h|h <;> rcases roots j k hj with e|e|e <;> linarith
    · exact h
  have entry (j : Fin m) : u i ⬝ᵥ u j =
      b + (if i = j then 1-b else 0) - (if u i ⬝ᵥ u j = -a then 1 else 0)*(a+b) := by
    by_cases h : i = j
    · subst j
      simp [hu,show (1:ℝ) ≠ -a by linarith]
    rcases ordinary j h with e|e
    · rw [e,if_neg h,if_pos rfl]
      ring
    · rw [e,if_neg h,if_neg (show b ≠ -a by linarith)]
      ring
  refine ⟨(Finset.univ.filter (fun j => u i ⬝ᵥ u j = -a)).card,?_⟩
  have hh := row i
  rw [Finset.sum_congr rfl (fun j _ => entry j)] at hh
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
    Finset.sum_boole,Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  linarith

set_option maxHeartbeats 800000 in
lemma no_link_4_16 (u : Fin 16 → Fin 4 → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (hs : ∀ i j, i ≠ j → -1 ≤ u i ⬝ᵥ u j ∧ u i ⬝ᵥ u j ≤ 1/3) : False := by
  let f (z : ℝ) := (3*z-1) * (12*(z+1)*(2*z+1)^2)
  have hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0 := by
    intro i j hij
    obtain ⟨hl,hh⟩ := hs i j hij
    have h0 : 0 ≤ u i ⬝ᵥ u j + 1 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  obtain ⟨rows,roots⟩ := tight_code (by decide) (by decide) u hu f hf
    27 96 48 40 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro z; unfold f; push_cast; ring) (by norm_num [f])
  obtain ⟨k,hk⟩ := row_integrality (by decide) u hu rows (1/2) (1/3)
    (by norm_num) (by norm_num) (by norm_num) (by
      intro i j hij
      have h := roots i j hij
      simp [f] at h
      rcases h with h|h|h <;> first | left; linarith | right; left; linarith | right; right; linarith)
  have impossible : 5 * (k:ℝ) = 36 := by push_cast at hk; linarith
  have integer : 5 * k = 36 := by exact_mod_cast impossible
  omega

set_option maxHeartbeats 800000 in
lemma no_link_5_25 (u : Fin 25 → Fin 5 → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (hs : ∀ i j, i ≠ j → -1 ≤ u i ⬝ᵥ u j ∧ u i ⬝ᵥ u j ≤ 1/3) : False := by
  let f (z : ℝ) := (3*z-1) * (3*(z+1)*(7*z+3)^2)
  have hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0 := by
    intro i j hij
    obtain ⟨hl,hh⟩ := hs i j hij
    have h0 : 0 ≤ u i ⬝ᵥ u j + 1 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  obtain ⟨rows,roots⟩ := tight_code (by decide) (by decide) u hu f hf
    48 216 96 96 7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro z; unfold f; push_cast; ring) (by norm_num [f])
  obtain ⟨k,hk⟩ := row_integrality (by decide) u hu rows (3/7) (1/3)
    (by norm_num) (by norm_num) (by norm_num) (by
      intro i j hij
      have h := roots i j hij
      simp [f] at h
      rcases h with h|h|h <;> first | left; linarith | right; left; linarith | right; right; linarith)
  have impossible : 16 * (k:ℝ) = 189 := by push_cast at hk; linarith
  have integer : 16 * k = 189 := by exact_mod_cast impossible
  omega

set_option maxHeartbeats 800000 in
lemma no_link_6_38 (u : Fin 38 → Fin 6 → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (hs : ∀ i j, i ≠ j → -1 ≤ u i ⬝ᵥ u j ∧ u i ⬝ᵥ u j ≤ 1/3) : False := by
  let f (z : ℝ) := (3*z-1) * (30*(z+1)*(8*z+3)^2)
  have hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0 := by
    intro i j hij
    obtain ⟨hl,hh⟩ := hs i j hij
    have h0 : 0 ≤ u i ⬝ᵥ u j + 1 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have limit := code_bound (by decide) (by decide) u hu f hf
    385 2160 871 1020 72 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro z; unfold f; push_cast; ring)
  norm_num [f] at limit

set_option maxHeartbeats 800000 in
lemma no_link_3_9 (u : Fin 9 → Fin 3 → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (hs : ∀ i j, i ≠ j → -1 ≤ u i ⬝ᵥ u j ∧ u i ⬝ᵥ u j ≤ 1/4) : False := by
  let f (z : ℝ) := (4*z-1) * (5*(7*z+5)^2)
  have hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0 := by
    intro i j hij
    obtain ⟨hl,hh⟩ := hs i j hij
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have limit := code_bound (by decide) (by decide) u hu f hf
    260 738 385 196 0 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro z; unfold f; push_cast; ring)
  norm_num [f] at limit

set_option maxHeartbeats 800000 in
lemma no_link_4_13 (u : Fin 13 → Fin 4 → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (hs : ∀ i j, i ≠ j → -1 ≤ u i ⬝ᵥ u j ∧ u i ⬝ᵥ u j ≤ 1/4) : False := by
  let f (z : ℝ) := (4*z-1) * (3*(8*z+5)^2)
  have hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0 := by
    intro i j hij
    obtain ⟨hl,hh⟩ := hs i j hij
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  obtain ⟨rows,roots⟩ := tight_code (by decide) (by decide) u hu f hf
    117 444 192 128 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro z; unfold f; push_cast; ring) (by norm_num [f])
  obtain ⟨k,hk⟩ := row_integrality (by decide) u hu rows (5/8) (1/4)
    (by norm_num) (by norm_num) (by norm_num) (by
      intro i j hij
      have h := roots i j hij
      simp [f] at h
      rcases h with h|h <;> first | right; left; linarith | right; right; linarith)
  have impossible : 7 * (k:ℝ) = 32 := by push_cast at hk; linarith
  have integer : 7 * k = 32 := by exact_mod_cast impossible
  omega

set_option maxHeartbeats 800000 in
lemma no_link_5_20 (u : Fin 20 → Fin 5 → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (hs : ∀ i j, i ≠ j → -1 ≤ u i ⬝ᵥ u j ∧ u i ⬝ᵥ u j ≤ 1/4) : False := by
  let f (z : ℝ) := (4*z-1) * (35*(9*z+5)^2)
  have hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0 := by
    intro i j hij
    obtain ⟨hl,hh⟩ := hs i j hij
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have limit := code_bound (by decide) (by decide) u hu f hf
    1078 5210 1953 1620 0 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro z; unfold f; push_cast; ring)
  norm_num [f] at limit

/-- Project the neighbors of a unit vector to its equator and normalize. -/
lemma project_link {d : ℕ} (x : EuclideanSpace ℝ (Fin (d+1))) (hx : ⟪x,x⟫_ℝ = 1)
    (s : ℝ) (hs : 0 < 1-s^2) :
    ∃ P : EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin d),
    ∀ y z, ⟪x,y⟫_ℝ = s → ⟪x,z⟫_ℝ = s →
      ⟪P y,P z⟫_ℝ = (⟪y,z⟫_ℝ-s^2)/(1-s^2) := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  let V := (ℝ ∙ x)ᗮ
  let _fact : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d+1))) = d+1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hv : finrank ℝ V = d :=
    Submodule.finrank_orthogonal_span_singleton (n:=d) hx0
  let T := ((stdOrthonormalBasis ℝ V).reindex (finCongr hv)).repr
  let G (y : EuclideanSpace ℝ (Fin (d+1))) : V :=
    ⟨y - ⟪x,y⟫_ℝ • x, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right,
        real_inner_smul_right,hx,mul_one,sub_self]⟩
  refine ⟨fun y => (Real.sqrt (1-s^2))⁻¹ • T (G y),?_⟩
  intro y z hy hz
  rw [real_inner_smul_left,real_inner_smul_right,T.inner_map_map]
  change _ * (_ * ⟪y - ⟪x,y⟫_ℝ • x,z - ⟪x,z⟫_ℝ • x⟫_ℝ) = _
  rw [hy,hz,inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_comm x y,
    hy,hz,hx,← mul_assoc,← sq,inv_pow,Real.sq_sqrt hs.le]
  ring

/-- At a contact clique, the normalized link has parameter s/(1+s).
Each further projection reduces the dimension by one. -/
lemma project_step {d m : ℕ} {s : ℝ} (hs : 0 ≤ s) (hlt : s < 1)
    (y : Fin m → EuclideanSpace ℝ (Fin (d+1))) (A : Fin m → Prop)
    (hy : ∀ i, A i → ⟪y i,y i⟫_ℝ = 1)
    (hg : ∀ i j, A i → A j → i ≠ j → ⟪y i,y j⟫_ℝ ≤ s)
    (i : Fin m) (hi : A i) :
    ∃ z : Fin m → EuclideanSpace ℝ (Fin d),
      (∀ j, A j → ⟪y i,y j⟫_ℝ = s → ⟪z j,z j⟫_ℝ = 1) ∧
      (∀ j k, A j → A k → ⟪y i,y j⟫_ℝ = s → ⟪y i,y k⟫_ℝ = s → j ≠ k →
        ⟪z j,z k⟫_ℝ ≤ s/(1+s)) ∧
      ∀ j k, ⟪y i,y j⟫_ℝ = s → ⟪y i,y k⟫_ℝ = s → ⟪y j,y k⟫_ℝ = s →
        ⟪z j,z k⟫_ℝ = s/(1+s) := by
  have hp : 0 < 1-s^2 := by nlinarith
  obtain ⟨P,hP⟩ := project_link (y i) (hy i hi) s hp
  have eq : (s-s^2)/(1-s^2) = s/(1+s) := by
    rw [div_eq_div_iff hp.ne' (by positivity : (1+s) ≠ 0)]
    ring
  refine ⟨fun j => P (y j),?_,?_,?_⟩
  · intro j hj hij
    rw [hP _ _ hij hij,hy j hj,div_self hp.ne']
  · intro j k hj hk hij hik hjk
    rw [hP _ _ hij hik,← eq]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hg j k hj hk hjk) _) hp.le
  · intro j k hij hik hjk
    rw [hP _ _ hij hik,hjk,eq]

lemma link_size {d m n : ℕ} {t : ℝ}
    (forbid : ∀ u : Fin (n+1) → Fin d → ℝ, (∀ i, u i ⬝ᵥ u i = 1) →
      (∀ i j, i ≠ j → -1 ≤ u i ⬝ᵥ u j ∧ u i ⬝ᵥ u j ≤ t) → False)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m))
    (hn : ∀ i ∈ S, ⟪z i,z i⟫_ℝ = 1)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪z i,z j⟫_ℝ ≤ t) : S.card ≤ n := by
  by_contra! h
  let e (i : Fin (n+1)) := S.equivFin.symm (Fin.castLE h i)
  have he (i j : Fin (n+1)) (ne : i ≠ j) : (e i).val ≠ (e j).val := by
    intro eq
    exact ne (Fin.castLE_injective h (S.equivFin.symm.injective (Subtype.ext eq)))
  let u (i : Fin (n+1)) := (z (e i)).ofLp
  have dot (i j : Fin (n+1)) : u i ⬝ᵥ u j = ⟪z (e i),z (e j)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial,u]
    exact dotProduct_comm _ _
  apply forbid u
  · intro i
    rw [dot,hn _ (e i).property]
  · intro i j ne
    rw [dot]
    refine ⟨?_,hs _ (e i).property _ (e j).property (he i j ne)⟩
    have pos := sq_nonneg ‖z (e i) + z (e j)‖
    rw [norm_add_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
      hn _ (e i).property,hn _ (e j).property] at pos
    linarith

set_option maxHeartbeats 800000 in
/-- Bounds on degrees and on the number of triangles through any edge. -/
lemma link_limits {d m n k : ℕ} {r : ℝ} (hr : 2 ≤ r) (hr' : r^2 < 8)
    (y : Fin m → EuclideanSpace ℝ (Fin (d+2))) (hy : ∀ i, ‖y i‖ = 2)
    (hs : ∀ i j, i ≠ j → r ≤ dist (y i) (y j))
    (single : ∀ u : Fin (n+1) → Fin (d+1) → ℝ, (∀ i, u i ⬝ᵥ u i = 1) →
      (∀ i j, i ≠ j → -1 ≤ u i ⬝ᵥ u j ∧ u i ⬝ᵥ u j ≤ 1/3) → False)
    (pair : ∀ u : Fin (k+1) → Fin d → ℝ, (∀ i, u i ⬝ᵥ u i = 1) →
      (∀ i j, i ≠ j → -1 ≤ u i ⬝ᵥ u j ∧ u i ⬝ᵥ u j ≤ 1/4) → False) :
    (∀ i, ∀ S : Finset (Fin m), (∀ j ∈ S, dist (y i) (y j) = r) → S.card ≤ n) ∧
    (∀ i j, dist (y i) (y j) = r → ∀ S : Finset (Fin m),
      (∀ a ∈ S, dist (y i) (y a) = r ∧ dist (y j) (y a) = r) → S.card ≤ k) := by
  let s := 1-r^2/8
  have sp : 0 ≤ s := by unfold s; linarith
  have sb : s ≤ 1/2 := by unfold s; nlinarith
  have lt : s < 1 := by linarith
  let t := s/(1+s)
  have tp : 0 ≤ t := by unfold t; positivity
  have tb : t ≤ 1/3 := by unfold t; rw [div_le_iff₀ (by positivity : 0 < 1+s)]; linarith
  have tc : t/(1+t) ≤ 1/4 := by rw [div_le_iff₀ (by positivity : 0 < 1+t)]; linarith
  let x (i : Fin m) := (1/2 : ℝ) • y i
  have eq (i j : Fin m) : ⟪x i,x j⟫_ℝ = 1 - dist (y i) (y j)^2/8 := by
    unfold x
    rw [real_inner_smul_left,real_inner_smul_right,dist_eq_norm,norm_sub_sq_real,hy,hy]
    ring
  have levels (i j : Fin m) (h : dist (y i) (y j) = r) : ⟪x i,x j⟫_ℝ = s := by
    rw [eq,h]
  have unit (i : Fin m) (_ : True) : ⟪x i,x i⟫_ℝ = 1 := by rw [eq]; simp
  have sep (i j : Fin m) (_ _ : True) (hij : i ≠ j) : ⟪x i,x j⟫_ℝ ≤ s := by
    rw [eq]
    unfold s
    nlinarith [hs i j hij]
  constructor
  · intro i S hS
    obtain ⟨z,hz,hg,_⟩ := project_step sp lt x (fun _ => True) unit sep i trivial
    exact link_size single z S (fun j hj => hz j trivial (levels i j (hS j hj)))
      (fun j hj a ha ne => (hg j a trivial trivial (levels i j (hS j hj))
        (levels i a (hS a ha)) ne).trans tb)
  · intro i j hij S hS
    obtain ⟨z,hz,hg,he⟩ := project_step sp lt x (fun _ => True) unit sep i trivial
    let A (a : Fin m) := ⟪x i,x a⟫_ℝ = s
    have ej := levels i j hij
    obtain ⟨w,hw,hg',_⟩ := project_step tp (by linarith) z A (fun a => hz a trivial)
      (fun a b => hg a b trivial trivial) j ej
    have member (a : Fin m) (ha : a ∈ S) : A a ∧ ⟪z j,z a⟫_ℝ = t := by
      have ea := levels i a (hS a ha).1
      exact ⟨ea,he j a ej ea (levels j a (hS a ha).2)⟩
    exact link_size pair w S (fun a ha => hw a (member a ha).1 (member a ha).2)
      (fun a ha b hb ne => (hg' a b (member a ha).1 (member b hb).1
        (member a ha).2 (member b hb).2 ne).trans tc)

end Spherical

/-- A code with m points leads to one maximizing separation and then
contact count. Its graph restrictions and equilibrium hold simultaneously. -/
lemma reduce_config {d m : ℕ} (hd : 3 ≤ d) (hm : 1 < m)
    (c : Fin m → EuclideanSpace ℝ (Fin d)) (h : IsKissingConfig d m c) :
    ∃ (r : ℝ) (y : Fin m → EuclideanSpace ℝ (Fin d)),
    2 ≤ r ∧ (∀ i, ‖y i‖ = 2) ∧ (∀ i j, i ≠ j → r ≤ dist (y i) (y j)) ∧
    (∀ p : Fin m, ∀ A : Finset (Fin m), p ∉ A → A.Nonempty →
      (∃ j, j ∉ A ∧ j ≠ p) →
      ∃ a ∈ A, ∃ b ∉ A, b ≠ p ∧ dist (y a) (y b) = r) ∧
    (∀ P A : Finset (Fin m), P.card + 1 < d →
      (∀ a ∈ A, ∀ b ∉ A, b ∉ P → r < dist (y a) (y b)) →
      ∀ a ∈ A, ∀ b ∉ A, b ∉ P → ∀ v : EuclideanSpace ℝ (Fin d),
        ‖v‖ = 2 → (∀ p ∈ P, dist (y a) (y p) = dist v (y p)) → r < dist v (y b)) ∧
    (r^2 < 22/5 → ∃ S : Finset (Fin m), S.Nonempty ∧ d+4 ≤ S.card ∧
      (∀ i ∈ S, ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 ≤ ⟪v,y i⟫_ℝ →
        ∃ j ∈ S, dist (y i) (y j) = r ∧ 0 < ⟪v,y j⟫_ℝ) ∧
      (∀ i ∈ S, ∀ T : Finset (Fin m), (∀ j ∈ S, dist (y i) (y j) = r → j ∈ T) →
        d ≤ T.card) ∧
      (∀ A : Finset (Fin m), A ⊆ S → A.Nonempty →
        (∀ i ∈ A, ∀ j ∈ S, dist (y i) (y j) = r → j ∈ A) →
        ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 →
        ∃ i ∈ A, ∃ j ∈ A, dist (y i) (y j) = r ∧ 0 < ⟪v,y i⟫_ℝ ∧ 0 < ⟪v,y j⟫_ℝ) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 2 →
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, b ≠ c ∧
          dist (y a) (y b) = r ∧ dist (y a) (y c) = r ∧
          r < dist x (y a) ∧ r < dist x (y b) ∧ r < dist x (y c)) ∧
      ∃ w : Fin m → Fin m → ℝ,
        (∀ i j, 0 ≤ w i j) ∧ (∀ i j, w i j = w j i) ∧
        (∀ i j, i ∉ S → w i j = 0) ∧ (∀ i j, dist (y i) (y j) ≠ r → w i j = 0) ∧
        (∑ i, ∑ j, w i j) = 2 ∧
        ∀ i, (∑ j, w i j • (y j - (1-r^2/8) • y i)) = 0) := by
  obtain ⟨r,hr,⟨x,hx,hg⟩,best⟩ := best_distance hm c h.1 h.2
  have hr' : 0 < r := by linarith
  obtain ⟨y,hy,hs,hb⟩ := blocked_cuts hr' x hx hg
  exact ⟨r,y,hr,hy,hs,no_separator hd hr' y hy hs hb,hb,fun h22 =>
    stable_equilibrium hr h22 y hy hs best⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R1.lean#L76-L78 (via LTS Wiki)
lemma restrict_config {d m k : ℕ} (h : k ≤ m) {c : Fin m → EuclideanSpace ℝ (Fin d)}
    (hc : IsKissingConfig d m c) : IsKissingConfig d k (fun i => c (Fin.castLE h i)) :=
  ⟨fun _ => hc.1 _, fun _ _ hij => hc.2 _ _ fun e => hij (Fin.castLE_injective h e)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R1.lean#L82-L90 (via LTS Wiki)
lemma kissingNumber_eq {d n : ℕ}
    (hlow : ∃ c : Fin n → EuclideanSpace ℝ (Fin d), IsKissingConfig d n c)
    (hup : ¬ ∃ c : Fin (n + 1) → EuclideanSpace ℝ (Fin d), IsKissingConfig d (n + 1) c) :
    kissingNumber d = n := by
  unfold kissingNumber
  refine IsGreatest.csSup_eq ⟨hlow, ?_⟩
  rintro m ⟨c, hc⟩
  by_contra hlt
  exact hup ⟨_, restrict_config (Nat.succ_le_of_lt (not_le.1 hlt)) hc⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R1.lean#L95-L148 (via LTS Wiki)
lemma config_of_list {d : ℕ} (w : Fin d → ℕ) (s : ℕ) (hs : 0 < s) (L : List (Fin d → ℤ))
    (n : ℕ) (hn : L.length = n)
    (ha : ∀ x ∈ L, ∑ k, (w k : ℤ) * x k ^ 2 = 4 * (s : ℤ))
    (hb : L.Pairwise fun x y => 4 * (s : ℤ) ≤ ∑ k, (w k : ℤ) * (x k - y k) ^ 2) :
    ∃ c : Fin n → EuclideanSpace ℝ (Fin d), IsKissingConfig d n c := by
  subst hn
  have hs' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  -- the rescaled square sum is the integer weighted square sum divided by `s`
  have key : ∀ a : Fin d → ℤ,
      ∑ k, ((a k : ℝ) * Real.sqrt (w k) / Real.sqrt s) ^ 2
        = ((∑ k, (w k : ℤ) * a k ^ 2 : ℤ) : ℝ) / (s : ℝ) := by
    intro a
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg (w k)), Real.sq_sqrt hs'.le]
    ring
  -- the pairwise bound for indices in increasing order, then for all distinct indices
  have hlt : ∀ i j : Fin L.length, i.1 < j.1 →
      4 * (s : ℤ) ≤ ∑ k, (w k : ℤ) * (L.get i k - L.get j k) ^ 2 := fun i j hij =>
    List.pairwise_iff_getElem.1 hb i.1 j.1 i.2 j.2 hij
  have hne : ∀ i j : Fin L.length, i ≠ j →
      4 * (s : ℤ) ≤ ∑ k, (w k : ℤ) * (L.get i k - L.get j k) ^ 2 := by
    intro i j hij
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
    · exact hlt i j h
    · have e : ∑ k, (w k : ℤ) * (L.get i k - L.get j k) ^ 2
          = ∑ k, (w k : ℤ) * (L.get j k - L.get i k) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [e]
      exact hlt j i h
  refine ⟨fun i => WithLp.toLp 2 fun k => (L.get i k : ℝ) * Real.sqrt (w k) / Real.sqrt s,
    ?_, ?_⟩
  · intro i
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [key, ha _ (List.get_mem L i)]
    push_cast
    rw [mul_div_assoc, div_self hs'.ne', mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · intro i j hij
    rw [EuclideanSpace.dist_eq, Real.le_sqrt' (by norm_num)]
    simp only [Real.dist_eq, sq_abs]
    have e : ∀ k, (L.get i k : ℝ) * Real.sqrt (w k) / Real.sqrt s
        - (L.get j k : ℝ) * Real.sqrt (w k) / Real.sqrt s
        = ((L.get i k - L.get j k : ℤ) : ℝ) * Real.sqrt (w k) / Real.sqrt s := by
      intro k
      push_cast
      ring
    simp only [e]
    rw [key fun k => L.get i k - L.get j k, le_div_iff₀ hs']
    have h := hne i j hij
    exact_mod_cast (by linarith : (2 : ℤ) ^ 2 * (s : ℤ)
      ≤ ∑ k, (w k : ℤ) * (L.get i k - L.get j k) ^ 2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R1.lean#L152-L173 (via LTS Wiki)
lemma config5_of_list (T : List (ℤ × ℤ × ℤ × ℤ × ℤ)) (n : ℕ) (hn : T.length = n)
    (ha : ∀ u ∈ T, u.1 * u.1 + u.2.1 * u.2.1 + u.2.2.1 * u.2.2.1 + u.2.2.2.1 * u.2.2.2.1 +
      u.2.2.2.2 * u.2.2.2.2 = 8)
    (hb : T.Pairwise fun u v => 8 ≤
      (u.1 - v.1) * (u.1 - v.1) + (u.2.1 - v.2.1) * (u.2.1 - v.2.1) +
      (u.2.2.1 - v.2.2.1) * (u.2.2.1 - v.2.2.1) +
      (u.2.2.2.1 - v.2.2.2.1) * (u.2.2.2.1 - v.2.2.2.1) +
      (u.2.2.2.2 - v.2.2.2.2) * (u.2.2.2.2 - v.2.2.2.2)) :
    ∃ c : Fin n → EuclideanSpace ℝ (Fin 5), IsKissingConfig 5 n c := by
  refine config_of_list (fun _ => 1) 2 (by norm_num)
    (T.map fun u => ![u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2])
    n (by simpa using hn) ?_ ?_
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    have h := ha u hu
    simp [Fin.sum_univ_five]
    linarith
  · rw [List.pairwise_map]
    refine hb.imp ?_
    intro u v h
    simp [Fin.sum_univ_five]
    linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R1.lean#L176-L186 (via LTS Wiki)
lemma config5 : ∃ c : Fin 40 → EuclideanSpace ℝ (Fin 5), IsKissingConfig 5 40 c :=
  config5_of_list
    [(2, 2, 0, 0, 0), (2, -2, 0, 0, 0), (-2, 2, 0, 0, 0), (-2, -2, 0, 0, 0), (2, 0, 2, 0, 0),
     (2, 0, -2, 0, 0), (-2, 0, 2, 0, 0), (-2, 0, -2, 0, 0), (2, 0, 0, 2, 0), (2, 0, 0, -2, 0),
     (-2, 0, 0, 2, 0), (-2, 0, 0, -2, 0), (2, 0, 0, 0, 2), (2, 0, 0, 0, -2), (-2, 0, 0, 0, 2),
     (-2, 0, 0, 0, -2), (0, 2, 2, 0, 0), (0, 2, -2, 0, 0), (0, -2, 2, 0, 0), (0, -2, -2, 0, 0),
     (0, 2, 0, 2, 0), (0, 2, 0, -2, 0), (0, -2, 0, 2, 0), (0, -2, 0, -2, 0), (0, 2, 0, 0, 2),
     (0, 2, 0, 0, -2), (0, -2, 0, 0, 2), (0, -2, 0, 0, -2), (0, 0, 2, 2, 0), (0, 0, 2, -2, 0),
     (0, 0, -2, 2, 0), (0, 0, -2, -2, 0), (0, 0, 2, 0, 2), (0, 0, 2, 0, -2), (0, 0, -2, 0, 2),
     (0, 0, -2, 0, -2), (0, 0, 0, 2, 2), (0, 0, 0, 2, -2), (0, 0, 0, -2, 2), (0, 0, 0, -2, -2)]
    40 (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R1.lean#L190-L212 (via LTS Wiki)
lemma config6_of_list (T : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) (n : ℕ) (hn : T.length = n)
    (ha : ∀ u ∈ T, u.1 * u.1 + u.2.1 * u.2.1 + u.2.2.1 * u.2.2.1 + u.2.2.2.1 * u.2.2.2.1 +
      u.2.2.2.2.1 * u.2.2.2.2.1 + 3 * (u.2.2.2.2.2 * u.2.2.2.2.2) = 8)
    (hb : T.Pairwise fun u v => 8 ≤
      (u.1 - v.1) * (u.1 - v.1) + (u.2.1 - v.2.1) * (u.2.1 - v.2.1) +
      (u.2.2.1 - v.2.2.1) * (u.2.2.1 - v.2.2.1) +
      (u.2.2.2.1 - v.2.2.2.1) * (u.2.2.2.1 - v.2.2.2.1) +
      (u.2.2.2.2.1 - v.2.2.2.2.1) * (u.2.2.2.2.1 - v.2.2.2.2.1) +
      3 * ((u.2.2.2.2.2 - v.2.2.2.2.2) * (u.2.2.2.2.2 - v.2.2.2.2.2))) :
    ∃ c : Fin n → EuclideanSpace ℝ (Fin 6), IsKissingConfig 6 n c := by
  refine config_of_list (![1, 1, 1, 1, 1, 3]) 2 (by norm_num)
    (T.map fun u => ![u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2])
    n (by simpa using hn) ?_ ?_
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    have h := ha u hu
    simp [Fin.sum_univ_six]
    linarith
  · rw [List.pairwise_map]
    refine hb.imp ?_
    intro u v h
    simp [Fin.sum_univ_six]
    linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R1.lean#L215-L243 (via LTS Wiki)
lemma config6 : ∃ c : Fin 72 → EuclideanSpace ℝ (Fin 6), IsKissingConfig 6 72 c :=
  config6_of_list
    (List.flatten [
    [(2, 2, 0, 0, 0, 0), (2, -2, 0, 0, 0, 0), (-2, 2, 0, 0, 0, 0),
     (-2, -2, 0, 0, 0, 0), (2, 0, 2, 0, 0, 0), (2, 0, -2, 0, 0, 0),
     (-2, 0, 2, 0, 0, 0), (-2, 0, -2, 0, 0, 0), (2, 0, 0, 2, 0, 0),
     (2, 0, 0, -2, 0, 0), (-2, 0, 0, 2, 0, 0), (-2, 0, 0, -2, 0, 0),
     (2, 0, 0, 0, 2, 0), (2, 0, 0, 0, -2, 0), (-2, 0, 0, 0, 2, 0),
     (-2, 0, 0, 0, -2, 0), (0, 2, 2, 0, 0, 0), (0, 2, -2, 0, 0, 0),
     (0, -2, 2, 0, 0, 0), (0, -2, -2, 0, 0, 0), (0, 2, 0, 2, 0, 0),
     (0, 2, 0, -2, 0, 0), (0, -2, 0, 2, 0, 0), (0, -2, 0, -2, 0, 0),
     (0, 2, 0, 0, 2, 0), (0, 2, 0, 0, -2, 0), (0, -2, 0, 0, 2, 0),
     (0, -2, 0, 0, -2, 0), (0, 0, 2, 2, 0, 0), (0, 0, 2, -2, 0, 0),
     (0, 0, -2, 2, 0, 0), (0, 0, -2, -2, 0, 0), (0, 0, 2, 0, 2, 0),
     (0, 0, 2, 0, -2, 0), (0, 0, -2, 0, 2, 0), (0, 0, -2, 0, -2, 0),
     (0, 0, 0, 2, 2, 0), (0, 0, 0, 2, -2, 0), (0, 0, 0, -2, 2, 0),
     (0, 0, 0, -2, -2, 0)],
    [(1, 1, 1, 1, 1, 1), (1, 1, 1, 1, -1, -1), (1, 1, 1, -1, 1, -1),
     (1, 1, 1, -1, -1, 1), (1, 1, -1, 1, 1, -1), (1, 1, -1, 1, -1, 1),
     (1, 1, -1, -1, 1, 1), (1, 1, -1, -1, -1, -1), (1, -1, 1, 1, 1, -1),
     (1, -1, 1, 1, -1, 1), (1, -1, 1, -1, 1, 1), (1, -1, 1, -1, -1, -1),
     (1, -1, -1, 1, 1, 1), (1, -1, -1, 1, -1, -1), (1, -1, -1, -1, 1, -1),
     (1, -1, -1, -1, -1, 1), (-1, 1, 1, 1, 1, -1), (-1, 1, 1, 1, -1, 1),
     (-1, 1, 1, -1, 1, 1), (-1, 1, 1, -1, -1, -1), (-1, 1, -1, 1, 1, 1),
     (-1, 1, -1, 1, -1, -1), (-1, 1, -1, -1, 1, -1), (-1, 1, -1, -1, -1, 1),
     (-1, -1, 1, 1, 1, 1), (-1, -1, 1, 1, -1, -1), (-1, -1, 1, -1, 1, -1),
     (-1, -1, 1, -1, -1, 1), (-1, -1, -1, 1, 1, -1), (-1, -1, -1, 1, -1, 1),
     (-1, -1, -1, -1, 1, 1), (-1, -1, -1, -1, -1, -1)]])
    72 (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R1.lean#L247-L271 (via LTS Wiki)
lemma config7_of_list (T : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) (n : ℕ) (hn : T.length = n)
    (ha : ∀ u ∈ T, u.1 * u.1 + u.2.1 * u.2.1 + u.2.2.1 * u.2.2.1 + u.2.2.2.1 * u.2.2.2.1 +
      u.2.2.2.2.1 * u.2.2.2.2.1 + u.2.2.2.2.2.1 * u.2.2.2.2.2.1 +
      u.2.2.2.2.2.2 * u.2.2.2.2.2.2 = 4)
    (hb : T.Pairwise fun u v => 4 ≤
      (u.1 - v.1) * (u.1 - v.1) + (u.2.1 - v.2.1) * (u.2.1 - v.2.1) +
      (u.2.2.1 - v.2.2.1) * (u.2.2.1 - v.2.2.1) +
      (u.2.2.2.1 - v.2.2.2.1) * (u.2.2.2.1 - v.2.2.2.1) +
      (u.2.2.2.2.1 - v.2.2.2.2.1) * (u.2.2.2.2.1 - v.2.2.2.2.1) +
      (u.2.2.2.2.2.1 - v.2.2.2.2.2.1) * (u.2.2.2.2.2.1 - v.2.2.2.2.2.1) +
      (u.2.2.2.2.2.2 - v.2.2.2.2.2.2) * (u.2.2.2.2.2.2 - v.2.2.2.2.2.2)) :
    ∃ c : Fin n → EuclideanSpace ℝ (Fin 7), IsKissingConfig 7 n c := by
  refine config_of_list (fun _ => 1) 1 (by norm_num)
    (T.map fun u => ![u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1, u.2.2.2.2.2.2])
    n (by simpa using hn) ?_ ?_
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    have h := ha u hu
    simp [Fin.sum_univ_seven]
    linarith
  · rw [List.pairwise_map]
    refine hb.imp ?_
    intro u v h
    simp [Fin.sum_univ_seven]
    linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R1.lean#L274-L324 (via LTS Wiki)
lemma config7 : ∃ c : Fin 126 → EuclideanSpace ℝ (Fin 7), IsKissingConfig 7 126 c :=
  config7_of_list
    (List.flatten [
    [(2, 0, 0, 0, 0, 0, 0), (-2, 0, 0, 0, 0, 0, 0), (0, 2, 0, 0, 0, 0, 0),
     (0, -2, 0, 0, 0, 0, 0), (0, 0, 2, 0, 0, 0, 0), (0, 0, -2, 0, 0, 0, 0),
     (0, 0, 0, 2, 0, 0, 0), (0, 0, 0, -2, 0, 0, 0), (0, 0, 0, 0, 2, 0, 0),
     (0, 0, 0, 0, -2, 0, 0), (0, 0, 0, 0, 0, 2, 0), (0, 0, 0, 0, 0, -2, 0),
     (0, 0, 0, 0, 0, 0, 2), (0, 0, 0, 0, 0, 0, -2)],
    [(1, 0, 0, 1, 0, 1, 1), (1, 0, 0, 1, 0, 1, -1), (1, 0, 0, 1, 0, -1, 1),
     (1, 0, 0, 1, 0, -1, -1), (1, 0, 0, -1, 0, 1, 1), (1, 0, 0, -1, 0, 1, -1),
     (1, 0, 0, -1, 0, -1, 1), (1, 0, 0, -1, 0, -1, -1), (-1, 0, 0, 1, 0, 1, 1),
     (-1, 0, 0, 1, 0, 1, -1), (-1, 0, 0, 1, 0, -1, 1), (-1, 0, 0, 1, 0, -1, -1),
     (-1, 0, 0, -1, 0, 1, 1), (-1, 0, 0, -1, 0, 1, -1), (-1, 0, 0, -1, 0, -1, 1),
     (-1, 0, 0, -1, 0, -1, -1)],
    [(1, 1, 0, 0, 1, 0, 1), (1, 1, 0, 0, 1, 0, -1), (1, 1, 0, 0, -1, 0, 1),
     (1, 1, 0, 0, -1, 0, -1), (1, -1, 0, 0, 1, 0, 1), (1, -1, 0, 0, 1, 0, -1),
     (1, -1, 0, 0, -1, 0, 1), (1, -1, 0, 0, -1, 0, -1), (-1, 1, 0, 0, 1, 0, 1),
     (-1, 1, 0, 0, 1, 0, -1), (-1, 1, 0, 0, -1, 0, 1), (-1, 1, 0, 0, -1, 0, -1),
     (-1, -1, 0, 0, 1, 0, 1), (-1, -1, 0, 0, 1, 0, -1), (-1, -1, 0, 0, -1, 0, 1),
     (-1, -1, 0, 0, -1, 0, -1)],
    [(1, 1, 1, 0, 0, 1, 0), (1, 1, 1, 0, 0, -1, 0), (1, 1, -1, 0, 0, 1, 0),
     (1, 1, -1, 0, 0, -1, 0), (1, -1, 1, 0, 0, 1, 0), (1, -1, 1, 0, 0, -1, 0),
     (1, -1, -1, 0, 0, 1, 0), (1, -1, -1, 0, 0, -1, 0), (-1, 1, 1, 0, 0, 1, 0),
     (-1, 1, 1, 0, 0, -1, 0), (-1, 1, -1, 0, 0, 1, 0), (-1, 1, -1, 0, 0, -1, 0),
     (-1, -1, 1, 0, 0, 1, 0), (-1, -1, 1, 0, 0, -1, 0), (-1, -1, -1, 0, 0, 1, 0),
     (-1, -1, -1, 0, 0, -1, 0)],
    [(0, 1, 1, 1, 0, 0, 1), (0, 1, 1, 1, 0, 0, -1), (0, 1, 1, -1, 0, 0, 1),
     (0, 1, 1, -1, 0, 0, -1), (0, 1, -1, 1, 0, 0, 1), (0, 1, -1, 1, 0, 0, -1),
     (0, 1, -1, -1, 0, 0, 1), (0, 1, -1, -1, 0, 0, -1), (0, -1, 1, 1, 0, 0, 1),
     (0, -1, 1, 1, 0, 0, -1), (0, -1, 1, -1, 0, 0, 1), (0, -1, 1, -1, 0, 0, -1),
     (0, -1, -1, 1, 0, 0, 1), (0, -1, -1, 1, 0, 0, -1), (0, -1, -1, -1, 0, 0, 1),
     (0, -1, -1, -1, 0, 0, -1)],
    [(1, 0, 1, 1, 1, 0, 0), (1, 0, 1, 1, -1, 0, 0), (1, 0, 1, -1, 1, 0, 0),
     (1, 0, 1, -1, -1, 0, 0), (1, 0, -1, 1, 1, 0, 0), (1, 0, -1, 1, -1, 0, 0),
     (1, 0, -1, -1, 1, 0, 0), (1, 0, -1, -1, -1, 0, 0), (-1, 0, 1, 1, 1, 0, 0),
     (-1, 0, 1, 1, -1, 0, 0), (-1, 0, 1, -1, 1, 0, 0), (-1, 0, 1, -1, -1, 0, 0),
     (-1, 0, -1, 1, 1, 0, 0), (-1, 0, -1, 1, -1, 0, 0), (-1, 0, -1, -1, 1, 0, 0),
     (-1, 0, -1, -1, -1, 0, 0)],
    [(0, 1, 0, 1, 1, 1, 0), (0, 1, 0, 1, 1, -1, 0), (0, 1, 0, 1, -1, 1, 0),
     (0, 1, 0, 1, -1, -1, 0), (0, 1, 0, -1, 1, 1, 0), (0, 1, 0, -1, 1, -1, 0),
     (0, 1, 0, -1, -1, 1, 0), (0, 1, 0, -1, -1, -1, 0), (0, -1, 0, 1, 1, 1, 0),
     (0, -1, 0, 1, 1, -1, 0), (0, -1, 0, 1, -1, 1, 0), (0, -1, 0, 1, -1, -1, 0),
     (0, -1, 0, -1, 1, 1, 0), (0, -1, 0, -1, 1, -1, 0), (0, -1, 0, -1, -1, 1, 0),
     (0, -1, 0, -1, -1, -1, 0)],
    [(0, 0, 1, 0, 1, 1, 1), (0, 0, 1, 0, 1, 1, -1), (0, 0, 1, 0, 1, -1, 1),
     (0, 0, 1, 0, 1, -1, -1), (0, 0, 1, 0, -1, 1, 1), (0, 0, 1, 0, -1, 1, -1),
     (0, 0, 1, 0, -1, -1, 1), (0, 0, 1, 0, -1, -1, -1), (0, 0, -1, 0, 1, 1, 1),
     (0, 0, -1, 0, 1, 1, -1), (0, 0, -1, 0, 1, -1, 1), (0, 0, -1, 0, 1, -1, -1),
     (0, 0, -1, 0, -1, 1, 1), (0, 0, -1, 0, -1, 1, -1), (0, 0, -1, 0, -1, -1, 1),
     (0, 0, -1, 0, -1, -1, -1)]])
    126 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24.main := by
  intro h₅ h₆ h₇
  refine ⟨kissingNumber_eq config5 ?_, kissingNumber_eq config6 ?_, kissingNumber_eq config7 ?_⟩
  · rintro ⟨c,h⟩
    obtain ⟨r,y,hr,hy,hs,conn,cut,core⟩ := reduce_config (by decide) (by decide) c h
    have bound := Spherical.separation5 (by linarith) y hy hs
    obtain ⟨deg,tri⟩ := Spherical.link_limits (d:=3) (n:=15) (k:=8) hr (by linarith)
      y hy hs Spherical.no_link_4_16 Spherical.no_link_3_9
    exact h₅ ⟨r,y,hr,bound,Spherical.pole5 y hy (fun i j hij => hr.trans (hs i j hij)),
      deg,tri,hy,hs,conn,cut,core (by linarith)⟩
  · rintro ⟨c,h⟩
    obtain ⟨r,y,hr,hy,hs,conn,cut,core⟩ := reduce_config (by decide) (by decide) c h
    have bound := Spherical.separation6 (by linarith) y hy hs
    obtain ⟨deg,tri⟩ := Spherical.link_limits (d:=4) (n:=24) (k:=12) hr (by linarith)
      y hy hs Spherical.no_link_5_25 Spherical.no_link_4_13
    exact h₆ ⟨r,y,hr,bound,Spherical.pole6 y hy (fun i j hij => hr.trans (hs i j hij)),
      deg,tri,hy,hs,conn,cut,core (by linarith)⟩
  · rintro ⟨c,h⟩
    obtain ⟨r,y,hr,hy,hs,conn,cut,core⟩ := reduce_config (by decide) (by decide) c h
    have bound := Spherical.separation7 (by linarith) y hy hs
    obtain ⟨deg,tri⟩ := Spherical.link_limits (d:=5) (n:=37) (k:=19) hr (by linarith)
      y hy hs Spherical.no_link_6_38 Spherical.no_link_5_20
    exact h₇ ⟨r,y,hr,bound,Spherical.pole7 y hy (fun i j hij => hr.trans (hs i j hij)),
      deg,tri,hy,hs,conn,cut,core (by linarith)⟩

end OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R3
