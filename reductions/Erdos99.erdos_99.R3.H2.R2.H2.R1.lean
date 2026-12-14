import OMAReductions.R_Erdos99_erdos_99_R3_H2_R2

-- Reduction Erdos99.erdos_99.R3.H2.R2.H2.R1 of step Erdos99.erdos_99.R3.H2.R2.H2
-- Credit: @pRizz

/-! Split the matching of diameters according to unit-contact connectivity.
With two disjoint diameter pairs, first-order stability forces one diameter
to be internal to a unit-contact component. -/

open Finset Filter Metric MeasureTheory Relation
open scoped InnerProductSpace

namespace OMA.R_Erdos99_erdos_99_R3_H2_R2_H2_R1

def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let contact (A : Finset E) (p q : E) : Prop :=
    p ∈ A ∧ q ∈ A ∧ dist p q = 1
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset E, A.card = n →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → (∃ p ∈ A, ∃ q ∈ A, dist p q = 1) →
    Real.sqrt (n : ℝ) - 1 ≤ diam (A : Set E) →
    diam (A : Set E) ≤ Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) + 3 →
    (∑ p ∈ A, (volume (Metric.ball p (1 / Real.sqrt 3) ∩
        ⋂ q ∈ A.erase p, {x : E | dist x p < dist x q})).toReal ≤
      Real.pi / 4 * (diam (A : Set E) + 2 / Real.sqrt 3) ^ 2) →
    (∀ p ∈ A, (∀ q ∈ A, q ≠ p → 2 / Real.sqrt 3 ≤ dist p q) →
        (volume (Metric.ball p (1 / Real.sqrt 3) ∩
          ⋂ q ∈ A.erase p, {x : E | dist x p < dist x q})).toReal = Real.pi / 3) →
    (∀ p ∈ A, (A.filter (fun q => dist p q = 1)).card ≤ 5) →
    (∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, ∀ s ∈ A, dist p q = 1 → dist r s = 1 →
      p ≠ r → p ≠ s → q ≠ r → q ≠ s → Disjoint (segment ℝ p q) (segment ℝ r s)) →
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set E))).card ≤ 2 * n →
    (∀ v : E → E,
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set E) ∧ 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
    (∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set E) ∧
      (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1)) →
    (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).card < 3 * n →
    (¬ (∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, q ≠ r ∧
      dist p q = diam (A : Set E) ∧ dist p r = diam (A : Set E))) →
    (∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set E) ∧
      ∃ a ∈ A, ∃ b ∈ A, dist a b = diam (A : Set E) ∧
        ¬ ((a=p ∧ b=q) ∨ (a=q ∧ b=p))) →
    (∃ a ∈ A, ∃ b ∈ A, dist a b = diam (A : Set E) ∧
      ReflTransGen (contact A) a b) →
    ∃ B : Finset E, B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set E) < diam (A : Set E)

def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let contact (A : Finset E) (p q : E) : Prop :=
    p ∈ A ∧ q ∈ A ∧ dist p q = 1
  let samePair (p q r s : E) : Prop :=
    (p=r ∧ q=s) ∨ (p=s ∧ q=r)
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset E, let D := diam (A : Set E)
    A.card = n →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → (∃ p ∈ A, ∃ q ∈ A, dist p q = 1) →
    Real.sqrt (n : ℝ) - 1 ≤ D →
    D ≤ Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) + 3 →
    (∑ p ∈ A, (volume (Metric.ball p (1 / Real.sqrt 3) ∩
        ⋂ q ∈ A.erase p, {x : E | dist x p < dist x q})).toReal ≤
      Real.pi / 4 * (D + 2 / Real.sqrt 3) ^ 2) →
    (∀ p ∈ A, (∀ q ∈ A, q ≠ p → 2 / Real.sqrt 3 ≤ dist p q) →
        (volume (Metric.ball p (1 / Real.sqrt 3) ∩
          ⋂ q ∈ A.erase p, {x : E | dist x p < dist x q})).toReal = Real.pi / 3) →
    (∀ p ∈ A, (A.filter (fun q => dist p q = 1)).card ≤ 5) →
    (∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, ∀ s ∈ A, dist p q = 1 → dist r s = 1 →
      p ≠ r → p ≠ s → q ≠ r → q ≠ s → Disjoint (segment ℝ p q) (segment ℝ r s)) →
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = D)).card ≤ 2 * n →
    (∀ v : E → E,
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, dist p q = D ∧ 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
    (∃ p ∈ A, ∃ q ∈ A, dist p q = D ∧
      (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1)) →
    (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).card < 3 * n →
    (¬ (∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, q ≠ r ∧
      dist p q = D ∧ dist p r = D)) →
    (∀ a ∈ A, ∀ b ∈ A, dist a b = D → ¬ ReflTransGen (contact A) a b) →
    (∃ p ∈ A, ∃ q ∈ A, dist p q = D ∧
      ∃ r ∈ A, ∃ s ∈ A, dist r s = D ∧ ¬ samePair r s p q ∧
      ∃ a ∈ A, ∃ b ∈ A, dist a b = D ∧
        ¬ samePair a b p q ∧ ¬ samePair a b r s) →
    ∃ B : Finset E, B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set E) < D

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R3_H2_R2.H2 := by
  intro internalCase externalCase
  classical

  let contact (A : Finset (EuclideanSpace ℝ (Fin 2))) (p q : (EuclideanSpace ℝ (Fin 2))) : Prop :=
    p ∈ A ∧ q ∈ A ∧ dist p q = 1

  let stable (A : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ) : Prop :=
    ∀ v : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)),
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p-q, v p-v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, dist p q=d ∧ 0 ≤ ⟪p-q,v p-v q⟫_ℝ

  let samePair (p q r s : (EuclideanSpace ℝ (Fin 2))) : Prop :=
    (p=r ∧ q=s) ∨ (p=s ∧ q=r)

  have contact_reverse {A : Finset (EuclideanSpace ℝ (Fin 2))} {p q : (EuclideanSpace ℝ (Fin 2))}
      (h : ReflTransGen (contact A) p q) : ReflTransGen (contact A) q p := by
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ hxy ih =>
        exact ih.head ⟨hxy.2.1,hxy.1,by rw [dist_comm]; exact hxy.2.2⟩

  have common_projection (A : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ) {p q r s : (EuclideanSpace ℝ (Fin 2))}
      (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A) (hs : s ∈ A)
      (hpq : dist p q=d) (hrs : dist r s=d) (hqr : q≠r)
      (bound : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ d) :
      ∃ u : (EuclideanSpace ℝ (Fin 2)), ⟪p,u⟫_ℝ < ⟪q,u⟫_ℝ ∧ ⟪r,u⟫_ℝ < ⟪s,u⟫_ℝ := by
    let w := q-p
    let z := s-r
    have hw : ‖w‖=d := by simpa [w,dist_eq_norm, norm_sub_rev] using hpq
    have hz : ‖z‖=d := by simpa [z,dist_eq_norm, norm_sub_rev] using hrs
    have hne : w+z ≠ 0 := by
      intro hzero
      have hneg : z = -w := eq_neg_of_add_eq_zero_right hzero
      let t := r-q
      have ht : 0 < ‖t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqr.symm)
      have h1 : w+t = r-p := by dsimp [w,t]; abel
      have h2 : w-t = q-s := by
        change ((q-p)-(r-q)) = q-s
        have hs' : s-r = -(q-p) := hneg
        rw [sub_eq_iff_eq_add] at hs'
        rw [hs']
        abel
      have h1b : ‖w+t‖ ≤ d := by rw [h1, ← dist_eq_norm]; exact bound r hr p hp
      have h2b : ‖w-t‖ ≤ d := by rw [h2, ← dist_eq_norm]; exact bound q hq s hs
      have hb1 := pow_le_pow_left₀ (norm_nonneg _) h1b 2
      have hb2 := pow_le_pow_left₀ (norm_nonneg _) h2b 2
      rw [norm_add_sq_real,hw] at hb1
      rw [norm_sub_sq_real,hw] at hb2
      nlinarith only [hb1,hb2,sq_pos_of_pos ht]
    let u := w+z
    have hu : 0 < ‖u‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hvw : ⟪w,u⟫_ℝ = ‖u‖^2/2 := by
      dsimp only [u]
      rw [norm_add_sq_real, inner_add_right, real_inner_self_eq_norm_sq, hw, hz]
      ring
    have hvz : ⟪z,u⟫_ℝ = ‖u‖^2/2 := by
      dsimp only [u]
      rw [norm_add_sq_real, inner_add_right, real_inner_comm z w,
        real_inner_self_eq_norm_sq, hw, hz]
      ring
    change ⟪q-p,u⟫_ℝ = _ at hvw
    change ⟪s-r,u⟫_ℝ = _ at hvz
    rw [inner_sub_left] at hvw hvz
    exact ⟨u,by linarith,by linarith⟩

  have forbid_two_oriented (A : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ) (first : stable A d)
      {p q r s : (EuclideanSpace ℝ (Fin 2))} (qu : ¬ ReflTransGen (contact A) q r)
      (hpq : ¬ ReflTransGen (contact A) p q) (hrs : ¬ ReflTransGen (contact A) r s)
      (cover : ∀ a ∈ A, ∀ b ∈ A, dist a b=d → samePair a b p q ∨ samePair a b r s)
      {u : (EuclideanSpace ℝ (Fin 2))} (up : ⟪p,u⟫_ℝ < ⟪q,u⟫_ℝ) (ur : ⟪r,u⟫_ℝ < ⟪s,u⟫_ℝ) :
      False := by
    classical
    let score (x : (EuclideanSpace ℝ (Fin 2))) : ℝ :=
      (if ReflTransGen (contact A) p x then 1 else 0) +
      (if ReflTransGen (contact A) r x then 2 else 0)
    let v (x : (EuclideanSpace ℝ (Fin 2))) := score x • u
    have formula (a b : (EuclideanSpace ℝ (Fin 2))) :
        ⟪a-b,v a-v b⟫_ℝ = (score a-score b)*(⟪a,u⟫_ℝ-⟪b,u⟫_ℝ) := by
      dsimp only [v]
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_sub_left]
      ring
    have hq : score q=0 := by
      simp [score,hpq,show ¬ ReflTransGen (contact A) r q from fun h => qu (contact_reverse h)]
    have hp : 0 < score p := by
      simp only [score,show ReflTransGen (contact A) p p from ReflTransGen.refl,if_true]
      split <;> norm_num
    have hrs' : score s < score r := by
      simp only [score,hrs,if_false,show ReflTransGen (contact A) r r from ReflTransGen.refl,if_true]
      split <;> split <;> norm_num
    obtain ⟨a,ha,b,hb,hab,hw⟩ := first v (by
      intro x hx y hy hxy
      let step : contact A x y := ⟨hx,hy,hxy⟩
      have hm (t : (EuclideanSpace ℝ (Fin 2))) : ReflTransGen (contact A) t x ↔ ReflTransGen (contact A) t y :=
        ⟨fun h => h.tail step, fun h => h.trans (contact_reverse (ReflTransGen.single step))⟩
      rw [formula,show score x=score y by simp only [score,hm p,hm r],sub_self,zero_mul])
    rcases cover a ha b hb hab with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rw [formula,hq,sub_zero] at hw
      exact (mul_neg_of_pos_of_neg hp (sub_neg.mpr up)).not_ge hw
    · rw [formula,hq,zero_sub] at hw
      exact (mul_neg_of_neg_of_pos (neg_neg_of_pos hp) (sub_pos.mpr up)).not_ge hw
    · rw [formula] at hw
      exact (mul_neg_of_pos_of_neg (sub_pos.mpr hrs') (sub_neg.mpr ur)).not_ge hw
    · rw [formula] at hw
      exact (mul_neg_of_neg_of_pos (sub_neg.mpr hrs') (sub_pos.mpr ur)).not_ge hw

  have two_diameters_force_contact_path (A : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ) (first : stable A d)
      {p q r s : (EuclideanSpace ℝ (Fin 2))} (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A) (hs : s ∈ A)
      (hpq : dist p q=d) (hrs : dist r s=d) (hqr : q≠r) (hqs : q≠s)
      (bound : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ d)
      (cover : ∀ a ∈ A, ∀ b ∈ A, dist a b=d → samePair a b p q ∨ samePair a b r s) :
      ∃ a ∈ A, ∃ b ∈ A, dist a b=d ∧ ReflTransGen (contact A) a b := by
    by_contra! ext
    by_cases h : ReflTransGen (contact A) q r
    · have nqs : ¬ ReflTransGen (contact A) q s :=
        fun hqs' => ext r hr s hs hrs ((contact_reverse h).trans hqs')
      have hsr : dist s r=d := by rwa [dist_comm]
      obtain ⟨u,up,ur⟩ := common_projection A d hp hq hs hr hpq hsr hqs bound
      have cover' : ∀ a ∈ A, ∀ b ∈ A, dist a b=d → samePair a b p q ∨ samePair a b s r := by
        intro a ha b hb hab
        exact (cover a ha b hb hab).imp_right (fun h => Or.symm h)
      exact forbid_two_oriented A d first nqs (ext p hp q hq hpq) (ext s hs r hr hsr) cover' up ur
    · obtain ⟨u,up,ur⟩ := common_projection A d hp hq hr hs hpq hrs hqr bound
      exact forbid_two_oriented A d first h (ext p hp q hq hpq) (ext r hr s hs hrs) cover up ur

  filter_upwards [internalCase, externalCase] with n hInternal hExternal
  intro A card sep min1 diaLower diaUpper volumeBound isolated degree planar
    diamCount firstOrder contactDiam triangle sparse matching pairs
  let D := diam (A : Set (EuclideanSpace ℝ (Fin 2)))
  by_cases internal : ∃ a ∈ A, ∃ b ∈ A, dist a b=D ∧ ReflTransGen (contact A) a b
  · exact hInternal A card sep min1 diaLower diaUpper volumeBound isolated degree planar
      diamCount firstOrder contactDiam triangle sparse matching pairs internal
  have extPath : ∀ a ∈ A, ∀ b ∈ A, dist a b=D → ¬ ReflTransGen (contact A) a b :=
    fun a ha b hb hd h => internal ⟨a,ha,b,hb,hd,h⟩
  obtain ⟨p,hp,q,hq,hpq,r,hr,s,hs,hrs,distinct⟩ := pairs
  have single (a : EuclideanSpace ℝ (Fin 2)) (ha : a ∈ A) (b : EuclideanSpace ℝ (Fin 2))
      (hb : b ∈ A) (c : EuclideanSpace ℝ (Fin 2)) (hc : c ∈ A)
      (hab : dist a b=D) (hac : dist a c=D) : b=c := by
    by_contra hne
    exact matching ⟨a,ha,b,hb,c,hc,hne,hab,hac⟩
  have hqp : dist q p=D := by rwa [dist_comm]
  have hqr : q≠r := by
    intro he
    subst r
    exact distinct (Or.inr ⟨rfl,(single q hq p hp s hs hqp hrs).symm⟩)
  have hqs : q≠s := by
    intro he
    subst s
    have hqr' : dist q r=D := by rwa [dist_comm]
    exact distinct (Or.inl ⟨(single q hq p hp r hr hqp hqr').symm,rfl⟩)
  have bound : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D :=
    fun _ hx _ hy => dist_le_diam_of_mem A.finite_toSet.isBounded hx hy
  have third : ∃ a ∈ A, ∃ b ∈ A, dist a b=D ∧
      ¬ samePair a b p q ∧ ¬ samePair a b r s := by
    by_contra no
    have cover : ∀ a ∈ A, ∀ b ∈ A, dist a b=D → samePair a b p q ∨ samePair a b r s := by
      intro a ha b hb hd
      by_contra none
      exact no ⟨a,ha,b,hb,hd,fun h => none (Or.inl h),fun h => none (Or.inr h)⟩
    exact internal (two_diameters_force_contact_path A D firstOrder hp hq hr hs
      hpq hrs hqr hqs bound cover)
  obtain ⟨a,ha,b,hb,hab,hap,har⟩ := third
  have three : ∃ p ∈ A, ∃ q ∈ A, dist p q=D ∧
      ∃ r ∈ A, ∃ s ∈ A, dist r s=D ∧ ¬ samePair r s p q ∧
      ∃ a ∈ A, ∃ b ∈ A, dist a b=D ∧ ¬ samePair a b p q ∧ ¬ samePair a b r s :=
    ⟨p,hp,q,hq,hpq,r,hr,s,hs,hrs,distinct,a,ha,b,hb,hab,hap,har⟩
  exact hExternal A card sep min1 diaLower diaUpper volumeBound isolated degree planar
    diamCount firstOrder contactDiam triangle sparse matching extPath three

end OMA.R_Erdos99_erdos_99_R3_H2_R2_H2_R1
