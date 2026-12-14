import OMAStatements.S_mo_196467

/- Crux. For every finite-dimensional real normed vector space E and every convex
cone C ⊆ E containing zero, if for every x ∈ C the cone
{y : E | ∃ c ∈ C, ∃ t : ℝ, c + t • x = y} is closed, then there exists
a finite set S ⊆ E such that C is the conic hull of S. -/

open Set Filter
open scoped Topology BigOperators NNReal

namespace OMA.Mo196467

open OMA.S_mo_196467

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def radial (C : PointedCone ℝ E) (x : E) : PointedCone ℝ E :=
  C ⊔ PointedCone.ofSubmodule (ℝ ∙ x)

private lemma mem_radial {C : PointedCone ℝ E} {x y : E} :
    y ∈ radial C x ↔ ∃ c ∈ C, ∃ t : ℝ, c + t • x = y := by
  simp only [radial, Submodule.mem_sup, PointedCone.mem_ofSubmodule_iff,
    Submodule.mem_span_singleton]
  aesop

private lemma le_radial (C : PointedCone ℝ E) (x : E) : C ≤ radial C x := le_sup_left

private lemma radial_zero (C : PointedCone ℝ E) : radial C 0 = C := by
  ext y
  simp [mem_radial]

private lemma mem_radial_of_step {C : PointedCone ℝ E} {x v : E} {t : ℝ}
    (ht : 0 < t) (h : x + t • v ∈ C) : v ∈ radial C x := by
  refine mem_radial.mpr ⟨t⁻¹ • (x + t • v), C.smul_mem (inv_nonneg.mpr ht.le) h, -t⁻¹, ?_⟩
  rw [smul_add, inv_smul_smul₀ ht.ne', neg_smul]
  abel

private lemma step_of_mem_radial {C : PointedCone ℝ E} {x v : E}
    (hx : x ∈ C) (hv : v ∈ radial C x) : ∃ t : ℝ, 0 < t ∧ x + t • v ∈ C := by
  obtain ⟨c, hc, a, rfl⟩ := mem_radial.mp hv
  let t : ℝ := (1 + |a|)⁻¹
  have ht : 0 < t := inv_pos.mpr (by positivity)
  have hta : 0 ≤ 1 + t * a := by
    have h : -(1 + |a|) ≤ a := by linarith [neg_abs_le a]
    have hpos : 0 < 1 + |a| := by positivity
    dsimp [t]
    rw [← div_eq_inv_mul]
    linarith [(le_div_iff₀ hpos).2 (show -1 * (1 + |a|) ≤ a by linarith)]
  refine ⟨t, ht, ?_⟩
  convert C.add_mem (C.smul_mem ht.le hc) (C.smul_mem hta hx) using 1
  simp only [smul_add, smul_smul, add_smul, one_smul]
  abel

private lemma radial_radial {C : PointedCone ℝ E} {x y c : E}
    (hx : x ∈ C) (hc : c ∈ C) (a : ℝ) (hy : y = c + a • x) :
    radial (radial C x) y = radial C (x + c) := by
  apply le_antisymm
  · have hX : x ∈ (radial C (x + c)).lineal := by
      refine ⟨le_radial _ _ hx, mem_radial.mpr ⟨c, hc, -1, ?_⟩⟩
      simp [neg_add, add_comm]
    have hC : c ∈ (radial C (x + c)).lineal := by
      refine ⟨le_radial _ _ hc, mem_radial.mpr ⟨x, hx, -1, ?_⟩⟩
      simp
    rintro z hz
    obtain ⟨w, hw, b, rfl⟩ := mem_radial.mp hz
    obtain ⟨d, hd, k, rfl⟩ := mem_radial.mp hw
    exact (radial C (x + c)).add_mem
      ((radial C (x + c)).add_mem (le_radial _ _ hd)
        (PointedCone.mem_lineal.mp ((radial C (x + c)).lineal.smul_mem k hX)).1)
      (PointedCone.mem_lineal.mp ((radial C (x + c)).lineal.smul_mem b
        (hy ▸ (radial C (x + c)).lineal.add_mem hC
          ((radial C (x + c)).lineal.smul_mem a hX)))).1
  · rintro z hz
    obtain ⟨d, hd, b, rfl⟩ := mem_radial.mp hz
    refine mem_radial.mpr ⟨d + (b - b * a) • x, mem_radial.mpr ⟨d, hd, _, rfl⟩, b, ?_⟩
    rw [hy]
    module

private lemma finite_step {ι : Type*} [Finite ι] (f : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    {x v : E} (hx : ∀ i, f i x ≤ b i) (hv : ∀ i, f i x = b i → f i v ≤ 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, f i (x + t • v) ≤ b i := by
  have hstep : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, f i (x + t • v) ≤ b i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : f i x = b i
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      have h := mul_nonpos_of_nonneg_of_nonpos ht'.le (hv i hi)
      simpa [map_add, map_smul, hi] using add_le_add_left h (b i)
    · have hlt : f i x < b i := lt_of_le_of_ne (hx i) hi
      have hc : Continuous (fun t : ℝ => f i x + t * f i v) := by fun_prop
      have he := (hc.continuousAt (x := (0 : ℝ))).eventually_lt
        (continuousAt_const (y := b i)) (by simpa using hlt)
      filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
      simpa using ht.le
  obtain ⟨t, ht, hm⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0 from self_mem_nhdsWithin).and hstep).exists
  exact ⟨t, ht, hm⟩

private lemma radial_closed_of_inequalities [FiniteDimensional ℝ E] {ι : Type*} [Finite ι]
    (C : PointedCone ℝ E) (f : ι → E →ₗ[ℝ] ℝ)
    (hC : ∀ y, y ∈ C ↔ ∀ i, f i y ≤ 0)
    {x : E} (hx : x ∈ C) : IsClosed (radial C x : Set E) := by
  have he (v : E) : v ∈ radial C x ↔ ∀ i, f i x = 0 → f i v ≤ 0 := by
    constructor
    · rintro hv i hi
      obtain ⟨c, hc, t, rfl⟩ := mem_radial.mp hv
      simpa [hi] using (hC c).mp hc i
    · intro hv
      obtain ⟨t, ht, hm⟩ := finite_step f 0 ((hC x).mp hx) hv
      exact mem_radial_of_step ht ((hC _).mpr hm)
  have hs : (radial C x : Set E) = ⋂ i, ⋂ (_ : f i x = 0), {v | f i v ≤ 0} := by
    ext v
    simpa using he v
  rw [hs]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le (f i).continuous_of_finiteDimensional continuous_const

private lemma hull_finset {s : Finset E} {y : E} :
    y ∈ PointedCone.hull ℝ (s : Set E) ↔
      ∃ a : E → ℝ, (∀ v ∈ s, 0 ≤ a v) ∧ ∑ v ∈ s, a v • v = y := by
  classical
  constructor
  · intro hy
    obtain ⟨a, ha, hpos, hs⟩ := PointedCone.mem_hull_set.mp hy
    refine ⟨a, fun v _ => hpos v, ?_⟩
    rw [← hs]
    symm
    apply Finset.sum_subset ha
    intro v _ hv
    simp [Finsupp.notMem_support_iff.mp hv]
  · rintro ⟨a, ha, rfl⟩
    exact Submodule.sum_mem _ fun v hv =>
      (PointedCone.hull ℝ (s : Set E)).smul_mem (ha v hv) (PointedCone.subset_hull hv)

private lemma bounded_weights (s : Finset E) :
    ∃ K : ℝ, 0 < K ∧ ∀ y ∈ PointedCone.hull ℝ (s : Set E),
      ∃ a : E → ℝ, (∀ v ∈ s, 0 ≤ a v) ∧
        (∑ v ∈ s, a v • v = y) ∧ ∑ v ∈ s, a v ≤ K * ‖y‖ := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hempty : s = ∅
    · subst s
      refine ⟨1, zero_lt_one, ?_⟩
      intro y hy
      obtain ⟨a, ha, hay⟩ := hull_finset.mp hy
      exact ⟨0, by simp, by simpa using hay, by positivity⟩
    by_cases hz : (0 : E) ∈ convexHull ℝ (s : Set E)
    · obtain ⟨p, hp, hp1, hp0⟩ := Finset.mem_convexHull'.mp hz
      have hpos : (s.filter (fun i => 0 < p i)).Nonempty := by
        by_contra h
        apply (by norm_num : ¬ (1 : ℝ) ≤ 0)
        rw [← hp1]
        exact Finset.sum_nonpos fun i hi => le_of_not_gt fun hi' =>
          h ⟨i, Finset.mem_filter.mpr ⟨hi, hi'⟩⟩
      choose K hK hrep using fun i : s => ih (s.erase i.1) (Finset.erase_ssubset i.2)
      let B := 1 + ∑ i ∈ s.attach, K i
      have hB : 0 < B := by
        dsimp [B]
        linarith [Finset.sum_nonneg (s := s.attach) (fun i _ => (hK i).le)]
      refine ⟨B, hB, ?_⟩
      intro y hy
      obtain ⟨a, ha, hay⟩ := hull_finset.mp hy
      obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ (fun i => a i / p i) hpos
      have hi' := Finset.mem_filter.mp hi
      let r := a i / p i
      let b := fun v => a v - r * p v
      have hb (v : E) (hv : v ∈ s) : 0 ≤ b v := by
        by_cases h : 0 < p v
        · exact sub_nonneg.mpr ((le_div_iff₀ h).mp (hmin v (Finset.mem_filter.mpr ⟨hv, h⟩)))
        · simp only [b, le_antisymm (le_of_not_gt h) (hp v hv), mul_zero, sub_zero]
          exact ha v hv
      have hbi : b i = 0 := by simp [b, r, div_mul_cancel₀ _ hi'.2.ne']
      have hby : ∑ v ∈ s, b v • v = y := by
        simp only [b, sub_smul, ← smul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
          hp0, smul_zero, sub_zero, hay]
      have hre : y ∈ PointedCone.hull ℝ ((s.erase i : Finset E) : Set E) := by
        refine hull_finset.mpr ⟨b, fun v hv => hb v (Finset.mem_of_mem_erase hv), ?_⟩
        simpa [hbi] using (Finset.sum_erase_add s (fun v => b v • v) hi'.1).trans hby
      let j : s := ⟨i, hi'.1⟩
      obtain ⟨c, hc, hcy, hcb⟩ := hrep j y hre
      let d := fun v => if v = i then 0 else c v
      have hd (v : E) (hv : v ∈ s) : 0 ≤ d v := by
        by_cases he : v = i
        · simp [d, he]
        · simpa [d, he] using hc v (Finset.mem_erase.mpr ⟨he, hv⟩)
      have hds : ∑ v ∈ s, d v • v = y := by
        rw [← Finset.sum_erase_add s (fun v => d v • v) hi'.1]
        simpa only [d, if_pos, zero_smul, add_zero] using
          (Finset.sum_congr rfl fun v hv => by simp [d, (Finset.mem_erase.mp hv).1] :
            (∑ v ∈ s.erase i, d v • v) = ∑ v ∈ s.erase i, c v • v).trans hcy
      have hdc : ∑ v ∈ s, d v = ∑ v ∈ s.erase i, c v := by
        rw [← Finset.sum_erase_add s d hi'.1]
        simp only [d, if_pos, add_zero]
        exact Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_erase.mp hv).1]
      have hKB : K j ≤ B := by
        dsimp [B]
        linarith [Finset.single_le_sum (f := K) (s := s.attach)
          (fun i _ => (hK i).le) (Finset.mem_attach s j)]
      exact ⟨d, hd, hds, hdc ▸ hcb.trans (mul_le_mul_of_nonneg_right hKB (norm_nonneg _))⟩
    · have hsne : (convexHull ℝ (s : Set E)).Nonempty :=
        (Finset.nonempty_iff_ne_empty.mpr hempty).to_set.mono (subset_convexHull ℝ _)
      obtain ⟨q, hq, hmin⟩ := (s.finite_toSet.isCompact_convexHull ℝ).exists_isMinOn hsne continuous_norm.continuousOn
      have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr fun h => hz (h ▸ hq)
      refine ⟨‖q‖⁻¹, inv_pos.mpr hqpos, ?_⟩
      intro y hy
      obtain ⟨a, ha, hay⟩ := hull_finset.mp hy
      let r := ∑ v ∈ s, a v
      have hr : 0 ≤ r := Finset.sum_nonneg ha
      refine ⟨a, ha, hay, ?_⟩
      change r ≤ _
      rcases hr.eq_or_lt with hr | hr
      · rw [← hr]
        positivity
      · have hnorm : r⁻¹ • y ∈ convexHull ℝ (s : Set E) := by
          refine Finset.mem_convexHull'.mpr ⟨fun v => r⁻¹ * a v,
            fun v hv => mul_nonneg (inv_nonneg.mpr hr.le) (ha v hv), ?_, ?_⟩
          · rw [← Finset.mul_sum]
            exact inv_mul_cancel₀ hr.ne'
          · simp_rw [← smul_smul]
            rw [← Finset.smul_sum, hay]
        have h : ‖q‖ ≤ ‖r⁻¹ • y‖ := hmin hnorm
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul] at h
        rw [← div_eq_inv_mul, le_div_iff₀ hqpos]
        simpa [mul_comm] using (le_div_iff₀ hr).mp h

variable [FiniteDimensional ℝ E]

private lemma submodule_cone_fg (L : Submodule ℝ E) :
    (PointedCone.ofSubmodule L).FG := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.iff_fg.mp (inferInstance : Module.Finite ℝ L))
  let T := PointedCone.hull ℝ ((s ∪ s.image Neg.neg : Finset E) : Set E)
  refine ⟨s ∪ s.image Neg.neg, le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact hs ▸ Submodule.subset_span hv
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact L.neg_mem (hs ▸ Submodule.subset_span hw)
  · apply (PointedCone.gc_ofSubmodule_lineal L T).mpr
    rw [← hs]
    apply Submodule.span_le.mpr
    intro v hv
    exact ⟨PointedCone.subset_hull (Finset.mem_union_left _ hv),
      PointedCone.subset_hull (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))⟩

private lemma local_hull {C : PointedCone ℝ E} {x : E} (hx : x ∈ C)
    (hfg : (radial C x).FG) :
    ∃ s : Finset E, (s : Set E) ⊆ C ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ C, y ∈ Metric.ball x ε → y ∈ PointedCone.hull ℝ (s : Set E) := by
  classical
  obtain ⟨s, hs⟩ := hfg
  have hm (v : s) : v.1 ∈ radial C x := hs ▸ PointedCone.subset_hull v.2
  choose t ht hp using fun v : s => step_of_mem_radial hx (hm v)
  let points : Finset E := insert x (s.attach.image (fun v => x + t v • v.1))
  have hpts : (points : Set E) ⊆ C := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
      exact hp v
  obtain ⟨K, hK, hbound⟩ := bounded_weights s
  let B : ℝ := 1 + ∑ v ∈ s.attach, (t v)⁻¹
  have hB : 0 < B := by
    dsimp [B]
    have := Finset.sum_nonneg (s := s.attach) (f := fun v => (t v)⁻¹)
      fun v _ => inv_nonneg.mpr (ht v).le
    linarith
  refine ⟨points, hpts, (K * B)⁻¹, inv_pos.mpr (mul_pos hK hB), ?_⟩
  intro y hy hyball
  have hy' : y - x ∈ PointedCone.hull ℝ (s : Set E) := by
    have he : PointedCone.hull ℝ (s : Set E) = radial C x := hs
    rw [he]
    exact mem_radial.mpr ⟨y, hy, -1, by simp [sub_eq_add_neg]⟩
  obtain ⟨a, ha, haeq, hab⟩ := hbound (y - x) hy'
  let w (v : s) := a v.1 * (t v)⁻¹
  have hw (v : s) : 0 ≤ w v := mul_nonneg (ha _ v.2) (inv_nonneg.mpr (ht v).le)
  have hwB (v : s) : (t v)⁻¹ ≤ B := by
    dsimp [B]
    have h := Finset.single_le_sum (f := fun v : s => (t v)⁻¹)
      (fun v _ => inv_nonneg.mpr (ht v).le) (Finset.mem_attach s v)
    linarith
  have hybound : (K * B) * ‖y - x‖ < 1 := by
    rw [Metric.mem_ball, dist_eq_norm, ← one_div, lt_div_iff₀ (mul_pos hK hB)] at hyball
    simpa [mul_comm] using hyball
  have hwle : ∑ v ∈ s.attach, w v ≤ 1 := by
    calc
      _ ≤ ∑ v ∈ s.attach, a v.1 * B :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hwB v) (ha _ v.2)
      _ = (∑ v ∈ s, a v) * B := by rw [← Finset.sum_mul, Finset.sum_attach]
      _ ≤ (K * ‖y - x‖) * B := mul_le_mul_of_nonneg_right hab hB.le
      _ ≤ 1 := by nlinarith only [hybound]
  let H := PointedCone.hull ℝ (points : Set E)
  have hmem : (1 - ∑ v ∈ s.attach, w v) • x +
      ∑ v ∈ s.attach, w v • (x + t v • v.1) ∈ H :=
    H.add_mem (H.smul_mem (sub_nonneg.mpr hwle) (PointedCone.subset_hull (Finset.mem_insert_self ..)))
      (Submodule.sum_mem _ fun v hv =>
        H.smul_mem (hw v) (PointedCone.subset_hull
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv))))
  have heq : (1 - ∑ v ∈ s.attach, w v) • x +
      ∑ v ∈ s.attach, w v • (x + t v • v.1) = y := by
    simp only [smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
    have hwt (v : s) : w v * t v = a v.1 := by
      dsimp [w]
      rw [mul_assoc, inv_mul_cancel₀ (ht v).ne', mul_one]
    simp_rw [hwt]
    rw [Finset.sum_attach s (fun g => a g • g), haeq, sub_smul, one_smul]
    abel
  exact heq ▸ hmem

private lemma fg_of_closed_radial (C : PointedCone ℝ E)
    (hC : ∀ x ∈ C, IsClosed (radial C x : Set E)) : C.FG := by
  classical
  let N := Module.finrank ℝ E
  suffices ∀ k : ℕ, ∀ D : PointedCone ℝ E,
      N - Module.finrank ℝ D.lineal = k →
      (∀ x ∈ D, IsClosed (radial D x : Set E)) → D.FG by
    exact this _ C rfl hC
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro D hk hD
    by_cases heq : ∀ x ∈ D, x ∈ D.lineal
    · have he : D = PointedCone.ofSubmodule D.lineal :=
        le_antisymm heq (PointedCone.lineal_le D)
      rw [he]
      exact submodule_cone_fg D.lineal
    push_neg at heq
    have hlocal (x : E) (hx : x ∈ D) (hnx : x ∉ D.lineal) :=
      local_hull hx (show (radial D x).FG from by
        have hle : D.lineal ≤ (radial D x).lineal :=
          PointedCone.gc_ofSubmodule_lineal.monotone_u (le_radial D x)
        have hlt : D.lineal < (radial D x).lineal := by
          apply lt_of_le_of_ne hle
          intro h
          apply hnx
          rw [h]
          exact ⟨le_radial _ _ hx, mem_radial.mpr ⟨0, D.zero_mem, -1, by simp⟩⟩
        have hrank := Submodule.finrank_lt_finrank_of_lt hlt
        have htop : Module.finrank ℝ (radial D x).lineal ≤ N :=
          Submodule.finrank_le _
        apply ih (N - Module.finrank ℝ (radial D x).lineal) (by omega) _ rfl
        intro y hy
        obtain ⟨c, hc, a, h⟩ := mem_radial.mp hy
        rw [radial_radial hx hc a h.symm]
        exact hD _ (D.add_mem hx hc))
    obtain ⟨L, hL⟩ := D.lineal.exists_isCompl
    obtain ⟨l, hl⟩ := submodule_cone_fg D.lineal
    have hclosed : IsClosed (D : Set E) := by simpa only [radial_zero] using hD 0 D.zero_mem
    let A := ((D : Set E) ∩ (L : Set E)) ∩ Metric.sphere 0 1
    have hA : IsCompact A :=
      (isCompact_sphere 0 1).of_isClosed_subset
        ((hclosed.inter L.closed_of_finiteDimensional).inter Metric.isClosed_sphere) inter_subset_right
    have hnot (x : A) : x.1 ∉ D.lineal := by
      intro hx
      have hz : x.1 = 0 := (Submodule.mem_bot ℝ).mp
        ((disjoint_iff.mp hL.disjoint) ▸ (show x.1 ∈ D.lineal ⊓ L from ⟨hx, x.2.1.2⟩))
      have hxnorm : ‖x.1‖ = 1 := by simpa [Metric.mem_sphere] using x.2.2
      simp [hz] at hxnorm
    choose s hs ε hε hcover using fun x : A => hlocal x.1 x.2.1.1 (hnot x)
    obtain ⟨u, hu⟩ := hA.elim_finite_subcover (fun x : A => Metric.ball x.1 (ε x))
      (fun _ => Metric.isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hε _)⟩)
    let g := l ∪ u.biUnion s
    have hgen : PointedCone.hull ℝ (l : Set E) ≤ PointedCone.hull ℝ (g : Set E) :=
      Submodule.span_mono fun _ hv => Finset.mem_union_left _ hv
    refine ⟨g, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
    · intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact D.lineal_le (hl ▸ PointedCone.subset_hull hv)
      · obtain ⟨x, _, hv⟩ := Finset.mem_biUnion.mp hv
        exact hs x hv
    · intro y hy
      have hy' : y ∈ D.lineal ⊔ L := by rw [hL.sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy'
      have ha' : a ∈ PointedCone.hull ℝ (g : Set E) := by
        apply hgen
        have he : PointedCone.hull ℝ (l : Set E) = PointedCone.ofSubmodule D.lineal := hl
        rw [he]
        exact ha
      apply (PointedCone.hull ℝ (g : Set E)).add_mem ha'
      have hbD : b ∈ D := by
        simpa using D.add_mem (D.lineal_le (D.lineal.neg_mem ha)) hy
      by_cases hb0 : b = 0
      · simp [hb0]
      have hnorm : 0 < ‖b‖ := norm_pos_iff.mpr hb0
      let v : E := ‖b‖⁻¹ • b
      have hv : v ∈ D := D.smul_mem (inv_nonneg.mpr hnorm.le) hbD
      have hvA : v ∈ A := ⟨⟨hv, L.smul_mem _ hb⟩, by simp [v, Metric.mem_sphere, dist_zero_right,
        norm_smul, abs_of_nonneg (inv_nonneg.mpr hnorm.le), hnorm.ne']⟩
      obtain ⟨x, hx⟩ := mem_iUnion.mp (hu hvA)
      obtain ⟨hxu, hxb⟩ := mem_iUnion.mp hx
      have hv' := hcover x v hv hxb
      have hsub : (s x : Set E) ⊆ (g : Set E) :=
        fun _ hg => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hxu, hg⟩)
      simpa [v, smul_inv_smul₀ hnorm.ne'] using
        (PointedCone.hull ℝ (g : Set E)).smul_mem hnorm.le
          (Submodule.span_mono hsub hv')

end

private lemma closed_radial_section {n : ℕ} {C : PointedCone ℝ (Space n)} {x : Space n}
    (hx : x ∈ C) (L : Submodule ℝ (Space n))
    (h : IsPolyhedralSet ((C : Set (Space n)) ∩ (AffineSubspace.mk' x L : Set (Space n)))) :
    IsClosed ((radial C x : Set (Space n)) ∩ (L : Set (Space n))) := by
  obtain ⟨m, f, b, he⟩ := h
  have hp (v : Space n) : v ∈ C ∧ v - x ∈ L ↔ ∀ i, f i v ≤ b i := by
    change v ∈ ((C : Set (Space n)) ∩ (AffineSubspace.mk' x L : Set (Space n))) ↔ _
    rw [he]
    simp
  have hxe := (hp x).mp ⟨hx, by simp⟩
  have hh (v : Space n) : v ∈ radial C x ∧ v ∈ L ↔
      v ∈ L ∧ ∀ i, f i x = b i → f i v ≤ 0 := by
    constructor
    · rintro ⟨hv, hL⟩
      refine ⟨hL, fun i hi => ?_⟩
      obtain ⟨t, ht, hxt⟩ := step_of_mem_radial hx hv
      have hxtL : (x + t • v) - x ∈ L := by simpa using L.smul_mem t hL
      have hh := (hp _).mp ⟨hxt, hxtL⟩ i
      simp only [map_add, map_smul, smul_eq_mul, hi] at hh
      exact nonpos_of_mul_nonpos_right (by linarith) ht
    · rintro ⟨hL, hv⟩
      obtain ⟨t, ht, h⟩ := finite_step f b hxe hv
      exact ⟨mem_radial_of_step ht ((hp _).mpr h).1, hL⟩
  have heq : (radial C x : Set (Space n)) ∩ (L : Set (Space n)) =
      (L : Set (Space n)) ∩ ⋂ i, ⋂ (_ : f i x = b i), {v | f i v ≤ 0} := by
    ext v
    simpa using hh v
  rw [heq]
  exact L.closed_of_finiteDimensional.inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le (f i).continuous_of_finiteDimensional continuous_const)

private lemma exists_segment_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS : Convex ℝ S) (h0 : (0 : E) ∈ S)
    {y : E} (hy : y ∈ closure S) :
    ∃ z : E, ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) • y + t • z ∈ S := by
  let L := Submodule.span ℝ S
  have hL : affineSpan ℝ S = L.toAffineSubspace := by
    apply SetLike.coe_injective
    change (affineSpan ℝ S : Set E) = (L : Set E)
    simpa only [insert_eq_of_mem h0] using (affineSpan_insert_zero (k := ℝ) S)
  let Q : Set L := L.subtype ⁻¹' S
  obtain ⟨z, hz⟩ := (show S.Nonempty from ⟨0, h0⟩).intrinsicInterior hS
  rw [intrinsicInterior, hL] at hz
  obtain ⟨z', hz', _⟩ : ∃ z' : L, z' ∈ interior Q ∧ (z' : E) = z := hz
  have hy' : y ∈ intrinsicClosure ℝ S := by simpa using hy
  rw [intrinsicClosure, hL] at hy'
  obtain ⟨y', hy', rfl⟩ : ∃ y' : L, y' ∈ closure Q ∧ (y' : E) = y := hy'
  refine ⟨z', fun t ht => ?_⟩
  have hm : (1 - t) • y' + t • z' ∈ openSegment ℝ y' z' := by
    rw [openSegment_eq_image]
    exact ⟨t, ht, rfl⟩
  have hh := (hS.linear_preimage L.subtype).openSegment_closure_interior_subset_interior hy' hz' hm
  have hm' : (1 - t) • y' + t • z' ∈ Q := interior_subset hh
  change L.subtype ((1 - t) • y' + t • z') ∈ S at hm'
  simpa only [map_add, map_smul, Submodule.subtype_apply] using hm'

private lemma closed_radial_of_sections {n : ℕ} (C : PointedCone ℝ (Space n))
    (h : ∀ P : AffineSubspace ℝ (Space n), Module.finrank ℝ P.direction = 2 →
      IsPolyhedralSet ((C : Set (Space n)) ∩ (P : Set (Space n))))
    (x : Space n) (hx : x ∈ C) : IsClosed (radial C x : Set (Space n)) := by
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨z, hz⟩ := exists_segment_subset (radial C x).convex (radial C x).zero_mem hy
  by_cases hy0 : y = 0
  · simpa [hy0] using (radial C x).zero_mem
  by_cases hd : ∃ a : ℝ, a • y = z
  · obtain ⟨a, rfl⟩ := hd
    let F := 𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)
    haveI : F.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩)
    have hc : Continuous (fun t : ℝ => 1 - t + t * a) := by fun_prop
    have he : ∀ᶠ t : ℝ in F, 0 < 1 - t + t * a :=
      ((continuousAt_const (y := (0 : ℝ))).eventually_lt
        (hc.continuousAt (x := (0 : ℝ))) (by norm_num)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht, htp⟩ := ((show ∀ᶠ t in F, t ∈ Ioo (0 : ℝ) 1 from self_mem_nhdsWithin).and he).exists
    apply ((radial C x).smul_mem_iff htp).mp
    simpa [add_smul, smul_smul] using hz t ht
  · let L := Submodule.span ℝ (range (![y,z] : Fin 2 → Space n))
    have hLI : LinearIndependent ℝ (![y,z] : Fin 2 → Space n) :=
      (LinearIndependent.pair_iff' hy0).mpr (not_exists.mp hd)
    have hL : Module.finrank ℝ (AffineSubspace.mk' x L).direction = 2 := by
      rw [AffineSubspace.direction_mk', finrank_span_eq_card hLI]
      simp
    have hyL : y ∈ L := Submodule.subset_span ⟨0, rfl⟩
    have hzL : z ∈ L := Submodule.subset_span ⟨1, rfl⟩
    have hc := closed_radial_section hx L (h _ hL)
    have hs : openSegment ℝ y z ⊆ (radial C x : Set (Space n)) ∩ (L : Set (Space n)) := by
      rw [openSegment_eq_image]
      rintro v ⟨t, ht, rfl⟩
      exact ⟨hz t ht, L.add_mem (L.smul_mem _ hyL) (L.smul_mem _ hzL)⟩
    exact (closure_minimal hs hc (segment_subset_closure_openSegment (left_mem_segment ℝ y z))).1

private lemma poly_set_family {n : ℕ} {S : Set (Space n)} {ι : Type*} [Fintype ι]
    (f : ι → Space n →ₗ[ℝ] ℝ) (b : ι → ℝ) (h : ∀ y, y ∈ S ↔ ∀ i, f i y ≤ b i) :
    IsPolyhedralSet S := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨_, f ∘ e.symm, b ∘ e.symm, ?_⟩
  ext y
  simp only [mem_iInter, mem_setOf_eq, Function.comp_apply, h]
  exact e.symm.forall_congr_right.symm

private lemma poly_inter {n : ℕ} {S T : Set (Space n)}
    (hS : IsPolyhedralSet S) (hT : IsPolyhedralSet T) : IsPolyhedralSet (S ∩ T) := by
  obtain ⟨m, f, a, hf⟩ := hS
  obtain ⟨k, g, b, hg⟩ := hT
  apply poly_set_family (Sum.elim f g) (Sum.elim a b)
  intro y
  simp [hf, hg, Sum.forall]

private lemma poly_affine {n : ℕ} (P : AffineSubspace ℝ (Space n)) {q : Space n}
    (hq : q ∈ P) : IsPolyhedralSet (P : Set (Space n)) := by
  let L := P.direction
  let B := Module.finBasis ℝ (Space n ⧸ L)
  let f := fun i => (B.coord i).comp L.mkQ
  have he (y : Space n) : y ∈ P ↔ ∀ i, f i y = f i q := by
    rw [← AffineSubspace.mk'_eq hq, AffineSubspace.mem_mk']
    change y - q ∈ L ↔ _
    have hker : y - q ∈ L ↔ L.mkQ (y - q) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    rw [hker, map_sub, sub_eq_zero, B.ext_elem_iff]
    rfl
  apply poly_set_family (Sum.elim f (fun i => -f i))
    (Sum.elim (fun i => f i q) (fun i => -f i q))
  intro y
  change y ∈ P ↔ _
  rw [he]
  simpa only [Sum.forall, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply, neg_le_neg_iff] using
    (show (∀ i, f i y = f i q) ↔ (∀ i, f i y ≤ f i q) ∧ (∀ i, f i q ≤ f i y) from
      ⟨fun h => ⟨fun i => (h i).le, fun i => (h i).ge⟩, fun h i => le_antisymm (h.1 i) (h.2 i)⟩)

private lemma poly_of_closed_radial {n : ℕ} (C : PointedCone ℝ (Space n))
    (h : ∀ x ∈ C, IsClosed (radial C x : Set (Space n))) :
    IsPolyhedralCone (C : Set (Space n)) := by
  classical
  let p := innerₗ (Space n)
  let D := PointedCone.dual p (C : Set (Space n))
  obtain ⟨g, hg⟩ := PointedCone.DualFG.dual_of_fg p (fg_of_closed_radial C h)
  have hD (y : Space n) : y ∈ D ↔ ∀ i : g, (-p i.1) y ≤ 0 := by
    change y ∈ PointedCone.dual p (C : Set (Space n)) ↔ _
    rw [← hg]
    simp [PointedCone.mem_dual, Subtype.forall]
  obtain ⟨s, hs⟩ := fg_of_closed_radial D (fun x hx =>
    radial_closed_of_inequalities D (fun i : g => -p i.1) hD hx)
  have hclosed : IsClosed (C : Set (Space n)) := by
    simpa only [radial_zero] using h 0 C.zero_mem
  let K : ProperCone ℝ (Space n) := ⟨C, hclosed⟩
  have hK : PointedCone.dual p.flip (D : Set (Space n)) = C :=
    congrArg ProperCone.toPointedCone (ProperCone.dual_flip_dual p K)
  have hdual : PointedCone.dual p.flip (s : Set (Space n)) = C := by
    rw [← PointedCone.dual_hull]
    have he : PointedCone.hull ℝ (s : Set (Space n)) = D := hs
    rw [he]
    exact hK
  let e := Fintype.equivFin s
  refine ⟨_, fun i => -p.flip (e.symm i).1, ?_⟩
  ext y
  change y ∈ C ↔ _
  rw [← hdual]
  simp only [PointedCone.mem_dual, mem_iInter, mem_setOf_eq, LinearMap.neg_apply, neg_nonpos]
  exact ⟨fun hy i => hy (e.symm i).2, fun hy z hz => by simpa using hy (e ⟨z, hz⟩)⟩

end OMA.Mo196467

open OMA.Mo196467 OMA.S_mo_196467 in
theorem OMA.solution : type_of% @OMA.S_mo_196467.main := by
  intro n C hC
  constructor
  · rintro ⟨m, f, hf⟩ P hP
    have hn : (P : Set (Space n)).Nonempty := by
      by_contra h
      have hbot : P = ⊥ := P.coe_eq_bot_iff.mp (Set.not_nonempty_iff_eq_empty.mp h)
      have hz : Module.finrank ℝ P.direction = 0 := by
        rw [hbot, AffineSubspace.direction_bot, finrank_bot]
      omega
    obtain ⟨q, hq⟩ := hn
    exact poly_inter ⟨m, f, 0, hf⟩ (poly_affine P hq)
  · intro h
    let D : PointedCone ℝ (Space n) :=
      { carrier := C
        zero_mem' := hC.1
        add_mem' := fun hx hy => hC.2.1 _ hx _ hy
        smul_mem' := fun a v hv => hC.2.2 a.1 a.2 v hv }
    exact poly_of_closed_radial D (closed_radial_of_sections D h)
