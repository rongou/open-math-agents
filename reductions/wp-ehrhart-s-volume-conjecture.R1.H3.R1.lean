import OMAReductions.R_wp_ehrhart_s_volume_conjecture_R1

namespace OMA.R_wp_ehrhart_s_volume_conjecture_R1_H3_R1

open Set MeasureTheory OMA.S_wp_ehrhart_s_volume_conjecture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Shrinking an inscribed set leaves room to translate it by its small center error. -/
private theorem recentered_image_subset_interior {K P : Set E} (hK : Convex ℝ K)
    (hP : P ⊆ K) {r t : ℝ} {c : E}
    (hb : Metric.ball (0 : E) r ⊆ interior K)
    (ht0 : 0 < t) (ht1 : t < 1) (hc : t * ‖c‖ < (1 - t) * r) :
    (fun x => t • (x - c)) '' P ⊆ interior K := by
  rintro _ ⟨x, hx, rfl⟩
  let y : E := (-(t / (1 - t))) • c
  have hden : 0 < 1 - t := sub_pos.mpr ht1
  have hy : y ∈ interior K := by
    apply hb
    rw [Metric.mem_ball, dist_zero_right, show ‖y‖ = (t * ‖c‖) / (1-t) by
      dsimp [y]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos ht0 hden)]
      ring]
    exact (div_lt_iff₀ hden).mpr (by simpa [mul_comm] using hc)
  have hmem := hK.add_smul_sub_mem_interior (hP hx) hy
    (t := 1 - t) ⟨hden, by linarith⟩
  convert hmem using 1
  dsimp [y]
  rw [smul_sub, smul_sub, smul_smul]
  have hscale : (1 - t) * -(t / (1 - t)) = -t := by
    field_simp
  rw [hscale, neg_smul, sub_smul, one_smul]
  abel


/-- The center of the original polytope maps to an interior point of its affine image. -/
private theorem zero_mem_interior_recentered {P : Set E} {c : E} (hc : c ∈ interior P)
    {t : ℝ} (ht : t ≠ 0) : 0 ∈ interior ((fun x : E => t • (x - c)) '' P) := by
  let shift : E ≃ₜ E := Homeomorph.addRight (-c)
  let scale : E ≃ₜ E := Homeomorph.smulOfNeZero t ht
  let e := shift.trans scale
  have he : ∀ x, e x = t • (x - c) := by
    intro x
    change t • (x + -c) = _
    rw [sub_eq_add_neg]
  have heq : (⇑e) = (fun x : E => t • (x - c)) := funext he
  rw [← heq, ← e.image_interior]
  exact ⟨c, hc, by simp [he]⟩

/-- Recentring and shrinking commute with taking the convex hull of the vertices. -/
private theorem recentered_convexHull (s : Set E) (t : ℝ) (c : E) :
    (fun x : E => t • (x - c)) '' convexHull ℝ s =
      convexHull ℝ ((fun x : E => t • (x - c)) '' s) := by
  let f : E →ᵃ[ℝ] E := t • (AffineMap.id ℝ E - AffineMap.const ℝ E c)
  have hf : (⇑f) = (fun x : E => t • (x - c)) := by
    funext x
    simp [f]
  rw [← hf, f.image_convexHull]


/-- An inscribed polytope with an interior center close enough to allow correction. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) (ε r : ℝ),
    3 ≤ n → 0 < ε → 0 < r → Convex ℝ K → IsCompact K →
    Metric.ball 0 r ⊆ interior K → centerOfMass K = 0 →
    ∃ (S : Finset (EuclideanSpace ℝ (Fin n))) (t : ℝ),
      let P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
      0 < t ∧ t < 1 ∧ P ⊆ K ∧ centerOfMass P ∈ interior P ∧
        t * ‖centerOfMass P‖ < (1 - t) * r ∧
        volume K ≤ ENNReal.ofReal (t^n) * volume P + ENNReal.ofReal ε

/-- The affine volume formula and the effect of recentering on the center of mass. -/
def H2 : Prop :=
  ∀ (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ),
    IsCompact P → (interior P).Nonempty → 0 < t →
    let Q := (fun x => t • (x - centerOfMass P)) '' P
    centerOfMass Q = 0 ∧ volume Q = ENNReal.ofReal (t^n) * volume P

theorem main : H1 → H2 → OMA.R_wp_ehrhart_s_volume_conjecture_R1.H3 := by
  classical
  intro happ hscale n K ε hn hε hconv hcompact hne hlattice hcenter
  have hz : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K ∩ integerLattice n := by
    rw [hlattice]
    simp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hz.1
  obtain ⟨S, t, ht, ht1, hsub, hc, herr, hvol⟩ :=
    happ n K ε r hn hε hr hconv hcompact hball hcenter
  let P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => t • (x - centerOfMass P)
  let Q := f '' P
  have hPcomp : IsCompact P := Set.Finite.isCompact_convexHull ℝ S.finite_toSet
  have hQsub : Q ⊆ interior K :=
    recentered_image_subset_interior hconv hsub hball ht ht1 herr
  have hQzero : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior Q :=
    zero_mem_interior_recentered hc ht.ne'
  have hQlat : interior Q ∩ integerLattice n = {0} := by
    apply Subset.antisymm
    · rw [← hlattice]
      exact Set.inter_subset_inter_left _ (interior_subset.trans hQsub)
    · rw [Set.singleton_subset_iff]
      exact ⟨hQzero, hz.2⟩
  obtain ⟨hQcenter, hQvol⟩ := hscale n P t hPcomp ⟨_, hc⟩ ht
  have hQhull : Q = convexHull ℝ (↑(S.image f) : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [Finset.coe_image]
    exact recentered_convexHull _ _ _
  refine ⟨S.image f, ?_⟩
  rw [← hQhull]
  refine ⟨⟨0, hQzero⟩, hQlat, hQcenter, ?_⟩
  rwa [hQvol]

end OMA.R_wp_ehrhart_s_volume_conjecture_R1_H3_R1
