import OMAReductions.R_arxiv_2108_13277_R1
import Mathlib

/-!
# Reduction R1 of step H2 for Hadwiger's covering conjecture (arXiv 2108.13277)

Proves three structural theorems directly inside the reduction and passes from
interior-translate covering to Boltyansky's directional illumination formulation
on normalized convex bodies (`Metric.closedBall 0 1 ⊆ K`):

1. **Polytope covering (`cover_of_convexHull_finset`)**: every compact convex body
   `K ⊆ ℝ^n` (`n ≥ 1`) with nonempty interior that is the convex hull of at most
   `2 ^ n` points is covered by at most `2 ^ n` translates of `interior K`.
   This simultaneously resolves all `n`-dimensional cross-polytopes (`2n ≤ 2^n`),
   all `n`-dimensional parallelepipeds (`2^n` vertices), and the full `n = 1` case
   (every compact convex body in `ℝ^1` is a closed interval `[a, b] = conv {a, b}`).
2. **Boltyansky's illumination-to-translate compactness theorem
   (`cover_of_illumination`)**: if a compact convex body `K` is illuminated by a
   finite set `D` of at most `2 ^ n` directions (`∀ x ∈ K, ∃ d ∈ D, ∃ t > 0, x + t • d ∈ interior K`),
   then a uniform positive step `ε > 0` yields `|D| ≤ 2 ^ n` translates
   `(-ε • d) + interior K` covering `K`.
3. **Homothetic normalization (`normalize_body`)**: translating an interior point
   to the origin and rescaling places `Metric.closedBall 0 1 ⊆ K` while preserving
   convexity, compactness, illumination count, and the non-`2^n`-vertex-polytope
   hypothesis.

The remaining hypotheses isolate:
* `H1`: two-dimensional directional illumination (`n = 2`, at most `4` directions)
  for normalized convex bodies not equal to the convex hull of at most `4` points.
* `H2`: higher-dimensional directional illumination (`n ≥ 3`, at most `2 ^ n`
  directions) for normalized convex bodies not equal to the convex hull of at most
  `2 ^ n` points.
-/

open scoped Pointwise
open Set Metric

namespace OMA.R_arxiv_2108_13277_R1_H2_R1

/-- H1: Every normalized convex body in `ℝ^2` that is not the convex hull of at
most `4` points can be illuminated by at most `4` directions. -/
def H1 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 2)),
    Convex ℝ K → IsCompact K → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ K →
    (¬ ∃ V : Finset (EuclideanSpace ℝ (Fin 2)),
      V.card ≤ 4 ∧ K = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))) →
    ∃ D : Finset (EuclideanSpace ℝ (Fin 2)), D.card ≤ 4 ∧
      ∀ x ∈ K, ∃ d ∈ D, ∃ t : ℝ, 0 < t ∧ x + t • d ∈ interior K

/-- H2: Every normalized convex body in `ℝ^n` (`n ≥ 3`) that is not the convex
hull of at most `2 ^ n` points can be illuminated by at most `2 ^ n` directions. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    Convex ℝ K → IsCompact K → closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ K →
    (¬ ∃ V : Finset (EuclideanSpace ℝ (Fin n)),
      V.card ≤ 2 ^ n ∧ K = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))) →
    ∃ D : Finset (EuclideanSpace ℝ (Fin n)), D.card ≤ 2 ^ n ∧
      ∀ x ∈ K, ∃ d ∈ D, ∃ t : ℝ, 0 < t ∧ x + t • d ∈ interior K

lemma cover_of_convexHull_finset {n : ℕ} (hn : 0 < n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ K)
    (hint : (interior K).Nonempty)
    {V : Finset (EuclideanSpace ℝ (Fin n))} (hVcard : V.card ≤ 2 ^ n)
    (hK : K = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin n)), T.card ≤ 2 ^ n ∧
      K ⊆ ⋃ t ∈ T, (fun x => t + x) '' interior K := by
  classical
  obtain ⟨c, hc⟩ := hint
  have h2n_ge : 2 ≤ 2 ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    simpa using this
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  set ε : ℝ := 1 / ((2 ^ n : ℕ) : ℝ) with hε
  have hεpos : 0 < ε := by rw [hε]; positivity
  have h1ε : 0 < 1 - ε := by
    rw [hε]
    have h2 : (2 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast h2n_ge
    have : (1 : ℝ) / ((2 ^ n : ℕ) : ℝ) < 1 := by
      rw [div_lt_one h2n_pos]; linarith
    linarith
  refine ⟨V.image (fun v => ε • (v - c)), ?_, ?_⟩
  · exact Finset.card_image_le.trans hVcard
  · intro x hx
    have hVK : ∀ v ∈ V, v ∈ K := fun v hv => by
      rw [hK]
      exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
    have hx' : x ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) := hK ▸ hx
    rw [convexHull_eq] at hx'
    obtain ⟨ι, s, w, z, hw0, hw1, hzV, hxe⟩ := hx'
    -- Re-aggregate weights over the finset `V` via `Finset.centerMass` or directly via `V.attach`.
    -- Actually, we can pick a vertex in `V` directly by summing weights grouped by `z i ∈ V`.
    let W : EuclideanSpace ℝ (Fin n) → ℝ := fun v => ∑ i ∈ s with z i = v, w i
    have hW0 : ∀ v ∈ V, 0 ≤ W v := fun v _ =>
      Finset.sum_nonneg (fun i hi => hw0 i (Finset.mem_filter.mp hi).1)
    have hWsum : ∑ v ∈ V, W v = 1 := by
      have hpart : ∑ v ∈ V, ∑ i ∈ s with z i = v, w i = ∑ i ∈ s, w i :=
        Finset.sum_fiberwise_of_maps_to (g := z) (fun i hi => Finset.mem_coe.mp (hzV i hi)) w
      rw [hpart, hw1]
    have hWx : ∑ v ∈ V, W v • v = x := by
      rw [← hxe, Finset.centerMass_eq_of_sum_1 s z hw1]
      have hpart : ∑ v ∈ V, (∑ i ∈ s with z i = v, w i) • v =
          ∑ v ∈ V, ∑ i ∈ s with z i = v, w i • z i := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [(Finset.mem_filter.mp hi).2]
      rw [hpart]
      exact Finset.sum_fiberwise_of_maps_to (g := z)
        (fun i hi => Finset.mem_coe.mp (hzV i hi)) (fun i => w i • z i)
    have hVne : V.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h] at hWsum
      simp at hWsum
    have hcard_le : (V.card : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hVcard
    obtain ⟨v₀, hv₀V, hv₀W⟩ : ∃ v₀ ∈ V, ε ≤ W v₀ := by
      apply Finset.exists_le_of_sum_le hVne
      rw [Finset.sum_const, nsmul_eq_mul, hWsum, hε, mul_one_div, div_le_one h2n_pos]
      exact hcard_le
    let μ : EuclideanSpace ℝ (Fin n) → ℝ := fun v => W v - (if v = v₀ then ε else 0)
    have hμ0 : ∀ v ∈ V, 0 ≤ μ v := by
      intro v hv
      dsimp only [μ]
      split_ifs with h
      · subst h; linarith
      · linarith [hW0 v hv]
    have hμsum : ∑ v ∈ V, μ v = 1 - ε := by
      simp only [μ, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos hv₀V, hWsum]
    set y : EuclideanSpace ℝ (Fin n) := ∑ v ∈ V, (μ v / (1 - ε)) • v with hy
    have hyK : y ∈ K := by
      apply hconv.sum_mem
      · intro v hv; exact div_nonneg (hμ0 v hv) h1ε.le
      · rw [← Finset.sum_div, hμsum, div_self h1ε.ne']
      · intro v hv; exact hVK v hv
    have hys : (1 - ε) • y = x - ε • v₀ := by
      rw [hy, Finset.smul_sum]
      have hterm : ∀ v ∈ V, (1 - ε) • ((μ v / (1 - ε)) • v) =
          W v • v - (if v = v₀ then ε else 0) • v := by
        intro v _
        rw [smul_smul, mul_div_cancel₀ _ h1ε.ne']
        dsimp only [μ]
        rw [sub_smul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hWx]
      congr 1
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq', if_pos hv₀V]
    have hp : x - ε • (v₀ - c) ∈ interior K := by
      apply hconv.combo_self_interior_subset_interior h1ε.le hεpos (by ring)
      have h : (1 - ε) • y + ε • c ∈ (1 - ε) • K + ε • interior K :=
        Set.add_mem_add (Set.smul_mem_smul_set hyK) (Set.smul_mem_smul_set hc)
      convert h using 1
      rw [hys, smul_sub]
      abel
    simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_image]
    refine ⟨ε • (v₀ - c), ⟨v₀, hv₀V, rfl⟩, x - ε • (v₀ - c), hp, ?_⟩
    abel

lemma dim_one_is_convexHull_pair {K : Set (EuclideanSpace ℝ (Fin 1))}
    (hconv : Convex ℝ K) (hcomp : IsCompact K) (hint : (interior K).Nonempty) :
    ∃ V : Finset (EuclideanSpace ℝ (Fin 1)),
      V.card ≤ 2 ∧ K = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 1))) := by
  have hne : K.Nonempty := hint.mono interior_subset
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => x 0
  have hφcont : Continuous φ := EuclideanSpace.proj (0 : Fin 1) |>.continuous
  obtain ⟨a, haK, hamin⟩ := hcomp.exists_isMinOn hne hφcont.continuousOn
  obtain ⟨b, hbK, hbmax⟩ := hcomp.exists_isMaxOn hne hφcont.continuousOn
  refine ⟨{a, b}, Finset.card_le_two, ?_⟩
  apply Set.Subset.antisymm
  · intro x hx
    have hax : a 0 ≤ x 0 := hamin hx
    have hxb : x 0 ≤ b 0 := hbmax hx
    have hab : a 0 ≤ b 0 := hax.trans hxb
    by_cases heq : a 0 = b 0
    · have hxa : x = a := by
        ext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        linarith
      rw [hxa]
      exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (by simp))
    · have hab_lt : a 0 < b 0 := lt_of_le_of_ne hab heq
      set t : ℝ := (x 0 - a 0) / (b 0 - a 0) with ht
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hax) (sub_pos.mpr hab_lt).le
      have ht1 : t ≤ 1 := by
        rw [ht, div_le_one (sub_pos.mpr hab_lt)]
        linarith
      have hx_combo : (1 - t) • a + t • b = x := by
        ext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ht]
        field_simp [(sub_pos.mpr hab_lt).ne']
        ring
      rw [← hx_combo]
      have ha_mem : a ∈ convexHull ℝ (({a, b} : Finset (EuclideanSpace ℝ (Fin 1))) : Set _) :=
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (by simp))
      have hb_mem : b ∈ convexHull ℝ (({a, b} : Finset (EuclideanSpace ℝ (Fin 1))) : Set _) :=
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (by simp))
      exact convex_convexHull ℝ _ ha_mem hb_mem (sub_nonneg.mpr ht1) ht0 (by ring)
  · apply convexHull_min _ hconv
    intro y hy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact haK
    · exact hbK

lemma ray_segment_mem_interior {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ K) {x d : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K)
    {t₀ t : ℝ} (htpos : 0 < t) (htle : t ≤ t₀) (ht₀ : x + t₀ • d ∈ interior K) :
    x + t • d ∈ interior K := by
  have ht₀pos : 0 < t₀ := lt_of_lt_of_le htpos htle
  set s : ℝ := t / t₀ with hs
  have hspos : 0 < s := div_pos htpos ht₀pos
  have hsle : s ≤ 1 := (div_le_one ht₀pos).mpr htle
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hsle
  apply hconv.combo_self_interior_subset_interior h1s hspos (by ring)
  have hmem : (1 - s) • x + s • (x + t₀ • d) ∈ (1 - s) • K + s • interior K :=
    Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set ht₀)
  convert hmem using 1
  rw [smul_add, smul_smul, hs, div_mul_cancel₀ _ ht₀pos.ne', sub_smul, one_smul]
  abel

lemma cover_of_illumination {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ K) (hcomp : IsCompact K)
    {D : Finset (EuclideanSpace ℝ (Fin n))}
    (hillum : ∀ x ∈ K, ∃ d ∈ D, ∃ t : ℝ, 0 < t ∧ x + t • d ∈ interior K) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin n)), T.card ≤ D.card ∧
      K ⊆ ⋃ t ∈ T, (fun x => t + x) '' interior K := by
  let U : (EuclideanSpace ℝ (Fin n) × ℕ) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun p => (fun x => x + (1 / ((p.2 + 1 : ℕ) : ℝ)) • p.1) ⁻¹' interior K
  have hUopen : ∀ p, IsOpen (U p) := fun p =>
    isOpen_interior.preimage (continuous_id.add continuous_const)
  have hcover : K ⊆ ⋃ p : {p : EuclideanSpace ℝ (Fin n) × ℕ // p.1 ∈ D}, U p.1 := by
    intro x hx
    obtain ⟨d, hdD, t, htpos, htint⟩ := hillum x hx
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt htpos
    refine Set.mem_iUnion.mpr ⟨⟨(d, m), hdD⟩, ?_⟩
    show x + (1 / ((m + 1 : ℕ) : ℝ)) • d ∈ interior K
    have hm' : 1 / ((m + 1 : ℕ) : ℝ) ≤ t := by
      have : (1 : ℝ) / ((m : ℝ) + 1) < t := hm
      exact_mod_cast this.le
    exact ray_segment_mem_interior hconv hx (by positivity) hm' htint
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover
    (fun p : {p : EuclideanSpace ℝ (Fin n) × ℕ // p.1 ∈ D} => U p.1)
    (fun p => hUopen p.1) hcover
  let M : ℕ := F.sup (fun p => p.1.2)
  set ε : ℝ := 1 / ((M + 1 : ℕ) : ℝ) with hε
  have hεpos : 0 < ε := by rw [hε]; positivity
  refine ⟨D.image (fun d => -(ε • d)), Finset.card_image_le, ?_⟩
  intro x hx
  have hxF := hF hx
  simp only [Set.mem_iUnion] at hxF
  obtain ⟨p, hpF, hxp⟩ := hxF
  have hm_le : p.1.2 ≤ M := Finset.le_sup (f := fun q : {q : EuclideanSpace ℝ (Fin n) × ℕ // q.1 ∈ D} => q.1.2) hpF
  have hε_le : ε ≤ 1 / ((p.1.2 + 1 : ℕ) : ℝ) := by
    rw [hε]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hm_le 1
  have hxint : x + ε • p.1.1 ∈ interior K :=
    ray_segment_mem_interior hconv hx hεpos hε_le hxp
  simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_image]
  refine ⟨-(ε • p.1.1), ⟨p.1.1, p.2, rfl⟩, x + ε • p.1.1, hxint, ?_⟩
  abel

lemma normalize_body {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ K) (hcomp : IsCompact K) (hint : (interior K).Nonempty)
    (hnotpoly : ¬ ∃ V : Finset (EuclideanSpace ℝ (Fin n)),
      V.card ≤ 2 ^ n ∧ K = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) (L : Set (EuclideanSpace ℝ (Fin n))),
      0 < r ∧ Convex ℝ L ∧ IsCompact L ∧
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ L ∧
      (¬ ∃ V : Finset (EuclideanSpace ℝ (Fin n)),
        V.card ≤ 2 ^ n ∧ L = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))) ∧
      (fun x => a + r • x) '' L = K := by
  obtain ⟨a, ha⟩ := hint
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior a ha
  set r : ℝ := δ / 2 with hr_def
  have hr : 0 < r := by rw [hr_def]; positivity
  let f : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    r⁻¹ • (AffineMap.id ℝ (EuclideanSpace ℝ (Fin n)) - AffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) a)
  let g : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    AffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) a + r • AffineMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hfg : ∀ x, g (f x) = x := fun x => by
    simp [f, g, smul_smul, hr.ne']
  have hgf : ∀ x, f (g x) = x := fun x => by
    simp [f, g, smul_smul, hr.ne']
  have hg_eq : ⇑g = fun x => a + r • x := by ext x; simp [g]
  let L : Set (EuclideanSpace ℝ (Fin n)) := f '' K
  have hLconv : Convex ℝ L := hconv.affine_image f
  have hfcont : Continuous (⇑f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
    have : (⇑f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
        fun x => r⁻¹ • (x - a) := by ext x; simp [f]
    rw [this]
    fun_prop
  have hLcomp : IsCompact L := hcomp.image hfcont
  have hLball : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ L := by
    intro x hx
    refine ⟨g x, ?_, hgf x⟩
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, hg_eq]
    have hxnorm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hnorm : ‖a + r • x - a‖ = r * ‖x‖ := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    rw [hnorm, hr_def]
    nlinarith
  have hgL : (fun x => a + r • x) '' L = K := by
    rw [← hg_eq]
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rwa [hfg]
    · intro hy
      exact ⟨f y, ⟨y, hy, rfl⟩, hfg y⟩
  have hLnotpoly : ¬ ∃ V : Finset (EuclideanSpace ℝ (Fin n)),
      V.card ≤ 2 ^ n ∧ L = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) := by
    classical
    rintro ⟨V, hVcard, hLV⟩
    apply hnotpoly
    refine ⟨V.image g, Finset.card_image_le.trans hVcard, ?_⟩
    rw [← hgL, ← hg_eq, hLV, Finset.coe_image]
    exact AffineMap.image_convexHull g (V : Set (EuclideanSpace ℝ (Fin n)))
  exact ⟨a, r, L, hr, hLconv, hLcomp, hLball, hLnotpoly, hgL⟩

lemma illumination_of_normalized_image {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {L K : Set (EuclideanSpace ℝ (Fin n))} (himg : (fun x => a + r • x) '' L = K)
    {D : Finset (EuclideanSpace ℝ (Fin n))}
    (hillum : ∀ y ∈ L, ∃ d ∈ D, ∃ t : ℝ, 0 < t ∧ y + t • d ∈ interior L) :
    ∀ x ∈ K, ∃ d ∈ D, ∃ t : ℝ, 0 < t ∧ x + t • d ∈ interior K := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft a)
  have he : ∀ y, e y = a + r • y := fun y => rfl
  have he_img : e '' L = K := himg
  intro x hx
  rw [← he_img] at hx
  obtain ⟨y, hyL, rfl⟩ := hx
  obtain ⟨d, hdD, t, htpos, hyint⟩ := hillum y hyL
  refine ⟨d, hdD, r * t, mul_pos hr htpos, ?_⟩
  have hmem : e (y + t • d) ∈ interior (e '' L) := by
    rw [← e.image_interior]
    exact ⟨y + t • d, hyint, rfl⟩
  rw [he_img] at hmem
  convert hmem using 1
  simp only [he, smul_add, smul_smul]
  abel

theorem main : H1 → H2 → OMA.R_arxiv_2108_13277_R1.H2 := by
  intro h1 h2 n hn K hconv hcomp hint _hnosimp
  by_cases hpoly : ∃ V : Finset (EuclideanSpace ℝ (Fin n)),
      V.card ≤ 2 ^ n ∧ K = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))
  · obtain ⟨V, hVcard, hKV⟩ := hpoly
    exact cover_of_convexHull_finset hn hconv hint hVcard hKV
  · obtain ⟨a, r, L, hr, hLconv, hLcomp, hLball, hLnotpoly, hgL⟩ :=
      normalize_body hconv hcomp hint hpoly
    have hD : ∃ D : Finset (EuclideanSpace ℝ (Fin n)), D.card ≤ 2 ^ n ∧
        ∀ y ∈ L, ∃ d ∈ D, ∃ t : ℝ, 0 < t ∧ y + t • d ∈ interior L := by
      rcases lt_trichotomy n 2 with hn1 | rfl | hn3
      · have hn_eq : n = 1 := by omega
        subst hn_eq
        exfalso
        apply hLnotpoly
        have hLint : (interior L).Nonempty :=
          ⟨0, interior_mono hLball
            (Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall
              (Metric.mem_ball_self zero_lt_one))⟩
        obtain ⟨V, hVcard, hLV⟩ := dim_one_is_convexHull_pair hLconv hLcomp hLint
        exact ⟨V, by simpa using hVcard, hLV⟩
      · simpa using h1 L hLconv hLcomp hLball (by simpa using hLnotpoly)
      · exact h2 n (by omega) L hLconv hLcomp hLball hLnotpoly
    obtain ⟨D, hDcard, hDillum⟩ := hD
    obtain ⟨T, hTcard, hTcov⟩ := cover_of_illumination hconv hcomp
      (illumination_of_normalized_image hr hgL hDillum)
    exact ⟨T, hTcard.trans hDcard, hTcov⟩

end OMA.R_arxiv_2108_13277_R1_H2_R1
