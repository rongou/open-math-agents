import OMAReductions.R_wp_voronoi_diagram_R1
import Mathlib

/-!
Voronoi's Conjecture on Parallelohedra — R1.H1.R1 Sub-Reduction:
McMullen's Lattice-Tiling Theorem Split into Parallelotope, Planar, and Higher-Dimensional Regimes

This sub-reduction of `wp-voronoi-diagram.R1.H1` (McMullen's 1980 theorem that every convex
polytope in `ℝ^d`, `2 ≤ d`, with nonempty interior that tiles `ℝ^d` by a normalized translation
set `0 ∈ T` also tiles `ℝ^d` by a lattice `Submodule.span ℤ (Set.range b₀)`) establishes
unconditional geometric, topological, and Delone-set foundations for polytopal translation tilings
and splits McMullen's theorem into three clean regimes:

1. Unconditional parallelotope realization and translation-tiling certification
   (`unitHypercube_realized_and_translation_tiles`, `parallelotope_realized_and_translation_tiles`):
   proves that the unit hypercube `[-1, 1]^d` equals the convex hull of its `2^d` sign corners
   via multilinear product weights, has nonempty interior around `0`, and admits a normalized
   translation tiling `0 ∈ T` with pairwise disjoint open translates; affine equivariance then
   certifies every `d`-dimensional parallelotope `A₀ '' [-1, 1]^d` across every dimension `d`.
2. Unconditional Delone-set properties of arbitrary polytopal translation tilings
   (`tiling_uniformly_discrete`, `tiling_relatively_dense`) and origin-centering normalization
   (`origin_center_nonparallelotope`) preserving the exact translation set `T` (`0 ∈ T`) and
   transferring any lattice tiling `b₀` back to the unshifted polytope.
3. Three-regime decomposition across all dimensions `2 ≤ d`:
   - `H1`: all `d`-dimensional parallelotopes across EVERY dimension `2 ≤ d` (including shifted
     non-face-to-face and Keller / Lagarias-Shor cube tilings in `10 ≤ d`).
   - `H2`: origin-centered planar non-parallelogram translation-tiling convex polygons (`d = 2`,
     Minkowski / Venkov planar hexagon theorem).
   - `H3`: origin-centered higher-dimensional non-parallelotope translation-tiling convex
     polytopes (`3 ≤ d`, Venkov 1954 and McMullen 1980 theorem).
-/

namespace OMA.R_wp_voronoi_diagram_R1_H1_R1

open Set OMA.S_wp_voronoi_diagram

/-- Decomposition of an affine equivalence `T` into its linear part plus translation at `0`. -/
lemma affine_apply_decomp {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    T x = T.linear x + T 0 := by
  simpa only [vadd_eq_add, add_zero] using T.map_vadd (0 : EuclideanSpace ℝ (Fin d)) x

/-- Every affine automorphism of `ℝ^d` commutes with topological interior. -/
lemma affine_interior_image {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (P : Set (EuclideanSpace ℝ (Fin d))) :
    T '' interior P = interior (T '' P) := by
  let L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    T.linear.toContinuousLinearEquiv
  let h : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    L.toHomeomorph.trans (Homeomorph.addRight (T 0))
  have hcoe : (⇑h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = ⇑T := by
    funext x
    change T.linear x + T 0 = T x
    exact (affine_apply_decomp T x).symm
  simpa only [hcoe] using h.image_interior P

/-- Left translation by `t` commutes with topological interior in `ℝ^d`. -/
lemma translate_interior_image {d : ℕ}
    (t : EuclideanSpace ℝ (Fin d))
    (P : Set (EuclideanSpace ℝ (Fin d))) :
    (fun x => t + x) '' interior P = interior ((fun x => t + x) '' P) := by
  simpa only [Homeomorph.coe_addLeft] using (Homeomorph.addLeft t).image_interior P

/-- Affine-automorphism equivariance of arbitrary translation tilings in `ℝ^d`. -/
lemma affineEquiv_tiling {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    {P T : Set (EuclideanSpace ℝ (Fin d))}
    (hcov : (⋃ t ∈ T, (fun x => t + x) '' P) = univ)
    (hdisj : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
      Disjoint (interior ((fun x => t + x) '' P)) (interior ((fun x => t' + x) '' P))) :
    (⋃ s ∈ L.linear '' T, (fun y => s + y) '' (L '' P)) = univ ∧
      ∀ s ∈ L.linear '' T, ∀ s' ∈ L.linear '' T, s ≠ s' →
        Disjoint (interior ((fun y => s + y) '' (L '' P)))
          (interior ((fun y => s' + y) '' (L '' P))) := by
  have hcomm : ∀ t : EuclideanSpace ℝ (Fin d),
      (fun y => L.linear t + y) '' (L '' P) = L '' ((fun x => t + x) '' P) := by
    intro t
    ext z
    simp only [mem_image]
    have hvadd : ∀ x : EuclideanSpace ℝ (Fin d), L (t + x) = L.linear t + L x := by
      intro x
      simpa [vadd_eq_add] using L.map_vadd x t
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨t + x, ⟨x, hx, rfl⟩, hvadd x⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨L x, ⟨x, hx, rfl⟩, (hvadd x).symm⟩
  refine ⟨?_, ?_⟩
  · ext z
    simp only [mem_iUnion, mem_image, mem_univ, iff_true]
    have hz : L.symm z ∈ ⋃ t ∈ T, (fun x => t + x) '' P := by
      rw [hcov]
      trivial
    rcases mem_iUnion₂.mp hz with ⟨t, ht, x, hx, htx⟩
    dsimp only at htx
    refine ⟨L.linear t, ⟨t, ht, rfl⟩, L x, ⟨x, hx, rfl⟩, ?_⟩
    have hvadd : L (t + x) = L.linear t + L x := by
      simpa [vadd_eq_add] using L.map_vadd x t
    rw [← hvadd, htx, L.apply_symm_apply]
  · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hne
    have ht12 : t₁ ≠ t₂ := fun heq => hne (congrArg L.linear heq)
    rw [hcomm t₁, hcomm t₂, ← affine_interior_image L, ← affine_interior_image L]
    exact disjoint_image_of_injective L.injective (hdisj t₁ ht₁ t₂ ht₂ ht12)

private lemma convex_unitHypercube (d : ℕ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1} := by
  intro x hx y hy a c ha hc hac i
  have hxi := abs_le.mp (hx i)
  have hyi := abs_le.mp (hy i)
  have happly : (a • x + c • y).ofLp i = a * x.ofLp i + c * y.ofLp i := by simp
  change |(a • x + c • y).ofLp i| ≤ 1
  rw [happly]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma unitHypercube_eq_convexHull (d : ℕ) :
    ∃ F : Finset (EuclideanSpace ℝ (Fin d)),
      convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
        {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1} := by
  let corner : (Fin d → Bool) → EuclideanSpace ℝ (Fin d) :=
    fun s => WithLp.toLp 2 (fun i => if s i then (1 : ℝ) else -1)
  let F : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image corner
  refine ⟨F, Subset.antisymm ?_ ?_⟩
  · refine convexHull_min ?_ (convex_unitHypercube d)
    intro y hy
    rw [Finset.mem_coe] at hy
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy
    intro i
    dsimp [corner]
    split_ifs <;> norm_num
  · intro x hx
    let f : Fin d → Bool → ℝ :=
      fun i b => if b then (1 + x i) / 2 else (1 - x i) / 2
    let w : (Fin d → Bool) → ℝ := fun s => ∏ i : Fin d, f i (s i)
    have hw_nonneg : ∀ s ∈ (Finset.univ : Finset (Fin d → Bool)), 0 ≤ w s := by
      intro s _
      refine Finset.prod_nonneg (fun i _ => ?_)
      have hxi := abs_le.mp (hx i)
      dsimp [f]
      split_ifs <;> linarith
    have hw_sum : ∑ s : Fin d → Bool, w s = 1 := by
      dsimp [w]
      rw [← Fintype.prod_sum]
      have h1 : ∀ i : Fin d, (∑ b : Bool, f i b) = 1 := by
        intro i
        rw [Fintype.sum_bool]
        dsimp [f]
        ring
      simp_rw [h1]
      exact Finset.prod_const_one
    have hw_mem : ∀ s ∈ (Finset.univ : Finset (Fin d → Bool)),
        corner s ∈ convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) := by
      intro s _
      have hsF : corner s ∈ F := Finset.mem_image_of_mem corner (Finset.mem_univ s)
      exact subset_convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) (Finset.mem_coe.mpr hsF)
    have hsum_mem : (∑ s : Fin d → Bool, w s • corner s) ∈
        convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) :=
      (convex_convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))).sum_mem hw_nonneg hw_sum hw_mem
    have hcomb : (∑ s : Fin d → Bool, w s • corner s) = x := by
      ext j
      have hlhs : (∑ s : Fin d → Bool, w s • corner s).ofLp j =
          ∑ s : Fin d → Bool, w s * (if s j then (1 : ℝ) else -1) := by
        simp [corner]
      rw [hlhs]
      let g : Fin d → Bool → ℝ :=
        fun i b => if i = j then f i b * (if b then (1 : ℝ) else -1) else f i b
      have hterm : ∀ s : Fin d → Bool,
          w s * (if s j then (1 : ℝ) else -1) = ∏ i : Fin d, g i (s i) := by
        intro s
        dsimp [w]
        rw [← Finset.mul_prod_erase Finset.univ (fun i => f i (s i)) (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun i => g i (s i)) (Finset.mem_univ j)]
        have hgj : g j (s j) = f j (s j) * (if s j then (1 : ℝ) else -1) := by
          simp [g]
        have hgi : ∏ i ∈ Finset.univ.erase j, g i (s i) =
            ∏ i ∈ Finset.univ.erase j, f i (s i) := by
          refine Finset.prod_congr rfl (fun i hi => ?_)
          have hij : i ≠ j := Finset.ne_of_mem_erase hi
          simp [g, hij]
        rw [hgj, hgi]
        ring
      simp_rw [hterm]
      rw [← Fintype.prod_sum]
      have hg_sum : ∀ i : Fin d, (∑ b : Bool, g i b) = if i = j then x.ofLp j else 1 := by
        intro i
        rw [Fintype.sum_bool]
        by_cases hij : i = j
        · subst hij
          simp only [g, ↓reduceIte]
          dsimp [f]
          change ((1 + x.ofLp i) / 2) * 1 + ((1 - x.ofLp i) / 2) * (-1) = x.ofLp i
          ring
        · simp only [g, hij, ↓reduceIte]
          dsimp [f]
          ring
      simp_rw [hg_sum]
      simp
    rwa [← hcomb]

/-- The origin `0` lies in the topological interior of the `d`-dimensional unit hypercube. -/
lemma zero_mem_interior_unitHypercube (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1} := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro x hx i
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hle : ‖x.ofLp i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs] at hle
  change |x.ofLp i| ≤ 1
  linarith

/-- Every point in the interior of the unit hypercube `[-1, 1]^d` has strict coordinate bounds
`|x i| < 1`. -/
lemma mem_interior_unitHypercube_abs_lt {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ interior {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |y i| ≤ 1})
    (i : Fin d) :
    |x i| < 1 := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨ε, hε, hball⟩ := hx
  let e : EuclideanSpace ℝ (Fin d) := PiLp.single 2 i (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by
    dsimp [e]
    rw [PiLp.norm_single, norm_one]
  have hpos : x + (ε / 2) • e ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he_norm,
      mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hneg : x - (ε / 2) • e ∈ Metric.ball x ε := by
    have hsub : x - (ε / 2) • e - x = -((ε / 2) • e) := by abel
    rw [Metric.mem_ball, dist_eq_norm, hsub, norm_neg, norm_smul, he_norm,
      mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have h1 := abs_le.mp (hball hpos i)
  have h2 := abs_le.mp (hball hneg i)
  have hp_i : (x + (ε / 2) • e).ofLp i = x.ofLp i + ε / 2 := by
    simp [e]
  have hn_i : (x - (ε / 2) • e).ofLp i = x.ofLp i - ε / 2 := by
    simp [e]
  change -1 ≤ (x + (ε / 2) • e).ofLp i ∧ (x + (ε / 2) • e).ofLp i ≤ 1 at h1
  change -1 ≤ (x - (ε / 2) • e).ofLp i ∧ (x - (ε / 2) • e).ofLp i ≤ 1 at h2
  rw [hp_i] at h1
  rw [hn_i] at h2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The `d`-dimensional unit hypercube `[-1, 1]^d` is unconditionally realized as the convex hull
of a finite set `F` with nonempty interior and admits a normalized translation tiling `T`
(`0 ∈ T`). -/
lemma unitHypercube_realized_and_translation_tiles (d : ℕ) :
    ∃ (F : Finset (EuclideanSpace ℝ (Fin d)))
      (T : Set (EuclideanSpace ℝ (Fin d))),
      convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
        {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1} ∧
      (interior (convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))))).Nonempty ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∈ T ∧
      (⋃ t ∈ T, (fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) = univ ∧
      ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
        Disjoint
          (interior ((fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))
          (interior ((fun x => t' + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))))) := by
  obtain ⟨F, hF⟩ := unitHypercube_eq_convexHull d
  let T : Set (EuclideanSpace ℝ (Fin d)) :=
    {v | ∃ m : Fin d → ℤ, ∀ i : Fin d, v.ofLp i = 2 * (m i : ℝ)}
  refine ⟨F, T, hF, ?_, ?_, ?_, ?_⟩
  · rw [hF]
    exact ⟨0, zero_mem_interior_unitHypercube d⟩
  · exact ⟨fun _ => 0, fun i => by simp⟩
  · rw [hF]
    ext x
    simp only [mem_iUnion, mem_image, mem_univ, iff_true]
    let m : Fin d → ℤ := fun i => ⌊(x i + 1) / 2⌋
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => 2 * (m i : ℝ))
    have hv_mem : v ∈ T := ⟨m, fun _ => rfl⟩
    refine ⟨v, hv_mem, x - v, ?_, add_sub_cancel v x⟩
    intro i
    have hsub : (x - v).ofLp i = x.ofLp i - 2 * (m i : ℝ) := by
      simp [v]
    have hfl_le : (m i : ℝ) ≤ (x.ofLp i + 1) / 2 := Int.floor_le ((x i + 1) / 2)
    have hlt_fl : (x.ofLp i + 1) / 2 < (m i : ℝ) + 1 := Int.lt_floor_add_one ((x i + 1) / 2)
    change |(x - v).ofLp i| ≤ 1
    rw [hsub]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro v hv w hw hvw
    rw [hF, ← translate_interior_image v, ← translate_interior_image w, disjoint_left]
    rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    obtain ⟨mv, hmv⟩ := hv
    obtain ⟨mw, hmw⟩ := hw
    have hex_ne : ∃ i : Fin d, v.ofLp i ≠ w.ofLp i := by
      by_contra hall
      apply hvw
      ext i
      exact not_not.mp (fun hni => hall ⟨i, hni⟩)
    obtain ⟨i, hne_i⟩ := hex_ne
    have hm_ne : mv i ≠ mw i := by
      intro hmeq
      apply hne_i
      rw [hmv i, hmw i, hmeq]
    have h1_le : (1 : ℤ) ≤ |mv i - mw i| := Int.one_le_abs (sub_ne_zero.mpr hm_ne)
    have h1_real : (1 : ℝ) ≤ |(mv i : ℝ) - (mw i : ℝ)| := by
      have hcast : ((|mv i - mw i| : ℤ) : ℝ) = |(mv i : ℝ) - (mw i : ℝ)| := by
        rw [Int.cast_abs, Int.cast_sub]
      rw [← hcast]
      exact_mod_cast h1_le
    have hvw_ge : 2 ≤ |v.ofLp i - w.ofLp i| := by
      have hdiff : v.ofLp i - w.ofLp i = 2 * ((mv i : ℝ) - (mw i : ℝ)) := by
        rw [hmv i, hmw i]
        ring
      rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hx1_lt := abs_lt.mp (mem_interior_unitHypercube_abs_lt hx₁ i)
    have hx2_lt := abs_lt.mp (mem_interior_unitHypercube_abs_lt hx₂ i)
    have heq_i : w.ofLp i + x₂.ofLp i = v.ofLp i + x₁.ofLp i := by
      simpa using congrArg (fun u : EuclideanSpace ℝ (Fin d) => u.ofLp i) heq
    have hvw_lt : |v.ofLp i - w.ofLp i| < 2 := by
      have hrel : v.ofLp i - w.ofLp i = x₂.ofLp i - x₁.ofLp i := by linarith
      rw [hrel]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith

/-- Every `d`-dimensional parallelotope `A₀ '' [-1, 1]^d` is unconditionally realized as the convex
hull of a finite set `F` with nonempty interior and admits a normalized translation tiling `T`
(`0 ∈ T`). -/
lemma parallelotope_realized_and_translation_tiles {d : ℕ}
    (A₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ (F : Finset (EuclideanSpace ℝ (Fin d)))
      (T : Set (EuclideanSpace ℝ (Fin d))),
      convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
        A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1} ∧
      (interior (convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))))).Nonempty ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∈ T ∧
      (⋃ t ∈ T, (fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) = univ ∧
      ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
        Disjoint
          (interior ((fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))
          (interior ((fun x => t' + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))))) := by
  obtain ⟨F₀, T₀, hF₀, hint₀, h0T₀, hcov₀, hdisj₀⟩ :=
    unitHypercube_realized_and_translation_tiles d
  let F : Finset (EuclideanSpace ℝ (Fin d)) := F₀.image (⇑A₀)
  let T : Set (EuclideanSpace ℝ (Fin d)) := A₀.linear '' T₀
  have hconv : convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
      A₀ '' convexHull ℝ (F₀ : Set (EuclideanSpace ℝ (Fin d))) := by
    dsimp [F]
    rw [Finset.coe_image]
    exact ((A₀.toAffineMap).image_convexHull (F₀ : Set (EuclideanSpace ℝ (Fin d)))).symm
  have hF_cube : convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
      A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1} := by
    rw [hconv, hF₀]
  have htile := affineEquiv_tiling A₀ hcov₀ hdisj₀
  refine ⟨F, T, hF_cube, ?_, ?_, ?_, ?_⟩
  · rw [hconv, ← affine_interior_image A₀]
    exact hint₀.image _
  · exact ⟨0, h0T₀, map_zero A₀.linear⟩
  · rw [hconv]
    exact htile.1
  · intro t ht t' ht' htt'
    rw [hconv]
    exact htile.2 t ht t' ht' htt'

/-- Every translation-tiling set `T` of a set `P ⊆ ℝ^d` whose interior contains `Metric.ball p₀ r`
is uniformly discrete with minimum separation `2 * r`. -/
lemma tiling_uniformly_discrete {d : ℕ}
    {P T : Set (EuclideanSpace ℝ (Fin d))}
    {p₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hball : Metric.ball p₀ r ⊆ interior P)
    (hdisj : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
      Disjoint (interior ((fun x => t + x) '' P)) (interior ((fun x => t' + x) '' P))) :
    ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → 2 * r ≤ ‖t - t'‖ := by
  intro t ht t' ht' hne
  by_contra hnot
  have hlt : ‖t - t'‖ < 2 * r := lt_of_not_ge hnot
  let z : EuclideanSpace ℝ (Fin d) := p₀ + (1 / 2 : ℝ) • (t + t')
  have hz1 : z - t ∈ Metric.ball p₀ r := by
    have hdiff : (z - t) - p₀ = (1 / 2 : ℝ) • (t' - t) := by
      dsimp [z]
      module
    rw [Metric.mem_ball, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by norm_num),
      norm_sub_rev]
    linarith
  have hz2 : z - t' ∈ Metric.ball p₀ r := by
    have hdiff : (z - t') - p₀ = (1 / 2 : ℝ) • (t - t') := by
      dsimp [z]
      module
    rw [Metric.mem_ball, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hmem1 : z ∈ interior ((fun x => t + x) '' P) := by
    rw [← translate_interior_image t P]
    exact ⟨z - t, hball hz1, add_sub_cancel t z⟩
  have hmem2 : z ∈ interior ((fun x => t' + x) '' P) := by
    rw [← translate_interior_image t' P]
    exact ⟨z - t', hball hz2, add_sub_cancel t' z⟩
  exact Set.disjoint_left.mp (hdisj t ht t' ht' hne) hmem1 hmem2

/-- Every translation-tiling set `T` covering `ℝ^d` by translates of `convexHull ℝ F` is
relatively dense (syndetic) in `ℝ^d`. -/
lemma tiling_relatively_dense {d : ℕ}
    {F : Finset (EuclideanSpace ℝ (Fin d))}
    {T : Set (EuclideanSpace ℝ (Fin d))}
    (hcov : (⋃ t ∈ T, (fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) =
      univ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y : EuclideanSpace ℝ (Fin d), ∃ t ∈ T, ‖y - t‖ ≤ R := by
  obtain ⟨R₀, hR₀⟩ := F.finite_toSet.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₀ 0
  have hsub_ball : convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
    convexHull_min
      (hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0)))
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
  refine ⟨R, le_max_right R₀ 0, fun y => ?_⟩
  have hy : y ∈ ⋃ t ∈ T, (fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hcov]
    exact mem_univ y
  rcases mem_iUnion₂.mp hy with ⟨t, ht, x, hx, rfl⟩
  refine ⟨t, ht, ?_⟩
  have hx_norm : ‖x‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub_ball hx
  have hsub : t + x - t = x := add_sub_cancel_left t x
  rwa [hsub]

/-- Origin-centering normalization for non-parallelotope translation-tiling polytopes: shifting `F`
by `-p₀` for `p₀ ∈ interior (convexHull ℝ F)` centers `0` in the interior while preserving the
exact normalized translation tiling `T` (`0 ∈ T`), non-parallelotope status, and lattice tilings
`b₀`. -/
lemma origin_center_nonparallelotope {d : ℕ}
    (F : Finset (EuclideanSpace ℝ (Fin d)))
    (hint : (interior (convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))))).Nonempty)
    (htile : ∃ T : Set (EuclideanSpace ℝ (Fin d)),
      (0 : EuclideanSpace ℝ (Fin d)) ∈ T ∧
      (⋃ t ∈ T, (fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) = univ ∧
      ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
        Disjoint
          (interior ((fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))
          (interior ((fun x => t' + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))))))
    (hpara : ¬ (∃ A₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
      convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
        A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1})) :
    ∃ F' : Finset (EuclideanSpace ℝ (Fin d)),
      (0 : EuclideanSpace ℝ (Fin d)) ∈
        interior (convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (∃ T : Set (EuclideanSpace ℝ (Fin d)),
        (0 : EuclideanSpace ℝ (Fin d)) ∈ T ∧
        (⋃ t ∈ T, (fun x => t + x) '' convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d)))) = univ ∧
        ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
          Disjoint
            (interior ((fun x => t + x) '' convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d)))))
            (interior ((fun x => t' + x) '' convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d)))))) ∧
      ¬ (∃ A₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
        convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d))) =
          A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1}) ∧
      ((∃ b₀ : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
          (⋃ t ∈ (Submodule.span ℤ (range b₀) : Set (EuclideanSpace ℝ (Fin d))),
              (fun x => t + x) '' convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d)))) = univ ∧
          ∀ t ∈ Submodule.span ℤ (range b₀),
            ∀ t' ∈ Submodule.span ℤ (range b₀), t ≠ t' →
              Disjoint
                (interior ((fun x => t + x) '' convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d)))))
                (interior ((fun x => t' + x) '' convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d)))))) →
        ∃ b₀ : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
          (⋃ t ∈ (Submodule.span ℤ (range b₀) : Set (EuclideanSpace ℝ (Fin d))),
              (fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) = univ ∧
          ∀ t ∈ Submodule.span ℤ (range b₀),
            ∀ t' ∈ Submodule.span ℤ (range b₀), t ≠ t' →
              Disjoint
                (interior ((fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))
                (interior ((fun x => t' + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))) := by
  obtain ⟨p₀, hp₀⟩ := hint
  obtain ⟨T, h0T, hcov, hdisj⟩ := htile
  let T₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-p₀)
  let F' : Finset (EuclideanSpace ℝ (Fin d)) := F.image (⇑T₀)
  have hconv' : convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d))) =
      T₀ '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) := by
    dsimp [F']
    rw [Finset.coe_image]
    exact ((T₀.toAffineMap).image_convexHull (F : Set (EuclideanSpace ℝ (Fin d)))).symm
  have hlin_id : (⇑T₀.linear : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = id := by
    funext v
    calc T₀.linear v = (T₀.linear v + T₀ 0) - T₀ 0 := by abel
      _ = T₀ v - T₀ 0 := by rw [← affine_apply_decomp T₀ v]
      _ = (-p₀ + v) - (-p₀ + (0 : EuclideanSpace ℝ (Fin d))) := rfl
      _ = v := by abel
  have hsymmlin_id :
      (⇑T₀.symm.linear : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = id := by
    funext v
    have h1 : T₀.linear (T₀.symm.linear v) = v := by
      change (T₀.symm.trans T₀).linear v = v
      simp
    have h2 : T₀.linear (T₀.symm.linear v) = T₀.symm.linear v :=
      congrFun hlin_id (T₀.symm.linear v)
    exact h2.symm.trans h1
  have hback_set : T₀.symm '' (T₀ '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) =
      convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
      have hzx : z = x := by simpa using congrArg T₀ h
      rwa [← hzx]
    · intro hx
      exact ⟨T₀ x, ⟨x, hx, rfl⟩, T₀.symm_apply_apply x⟩
  refine ⟨F', ?_, ?_, ?_, ?_⟩
  · rw [hconv', ← affine_interior_image T₀]
    refine ⟨p₀, hp₀, ?_⟩
    change -p₀ + p₀ = 0
    exact neg_add_cancel p₀
  · have htile_img := affineEquiv_tiling T₀ hcov hdisj
    rw [hlin_id, image_id] at htile_img
    refine ⟨T, h0T, ?_, ?_⟩
    · rw [hconv']
      exact htile_img.1
    · intro t ht t' ht' htt'
      rw [hconv']
      exact htile_img.2 t ht t' ht' htt'
  · rintro ⟨A₀, hA₀⟩
    apply hpara
    refine ⟨A₀.trans T₀.symm, ?_⟩
    rw [← hback_set, ← hconv', hA₀]
    simp only [AffineEquiv.coe_trans, image_comp]
  · rintro ⟨b₀, hcov', hdisj'⟩
    rw [hconv'] at hcov' hdisj'
    have htile_back := affineEquiv_tiling T₀.symm hcov' hdisj'
    rw [hsymmlin_id, image_id, hback_set] at htile_back
    exact ⟨b₀, htile_back.1, htile_back.2⟩

/-- McMullen's lattice-tiling theorem for all `d`-dimensional parallelotopes across every dimension
`2 ≤ d` (including shifted non-face-to-face and Keller / Lagarias-Shor cube tilings in `10 ≤ d`). -/
def H1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (F : Finset (EuclideanSpace ℝ (Fin d))),
    (∃ A₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
      convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
        A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1}) →
    ∃ b₀ : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      (⋃ t ∈ (Submodule.span ℤ (range b₀) : Set (EuclideanSpace ℝ (Fin d))),
          (fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) = univ ∧
      ∀ t ∈ Submodule.span ℤ (range b₀),
        ∀ t' ∈ Submodule.span ℤ (range b₀), t ≠ t' →
          Disjoint (interior ((fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))
            (interior ((fun x => t' + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))

/-- Planar lattice-tiling theorem for origin-centered non-parallelogram translation-tiling convex
polygons (`d = 2`, Minkowski / Venkov planar hexagon theorem). -/
def H2 : Prop :=
  ∀ (F : Finset (EuclideanSpace ℝ (Fin 2))),
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      interior (convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin 2)))) →
    (∃ T : Set (EuclideanSpace ℝ (Fin 2)),
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ T ∧
        (⋃ t ∈ T, (fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin 2)))) = univ ∧
        ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
          Disjoint
            (interior ((fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin 2)))))
            (interior ((fun x => t' + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin 2)))))) →
    ¬ (∃ A₀ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
        convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin 2))) =
          A₀ '' {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, |x i| ≤ 1}) →
    ∃ b₀ : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      (⋃ t ∈ (Submodule.span ℤ (range b₀) : Set (EuclideanSpace ℝ (Fin 2))),
          (fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin 2)))) = univ ∧
      ∀ t ∈ Submodule.span ℤ (range b₀),
        ∀ t' ∈ Submodule.span ℤ (range b₀), t ≠ t' →
          Disjoint
            (interior ((fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin 2)))))
            (interior ((fun x => t' + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin 2)))))

/-- Venkov-McMullen lattice-tiling theorem for origin-centered non-parallelotope translation-tiling
convex polytopes in dimensions `3 ≤ d` (Venkov 1954, McMullen 1980). -/
def H3 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (F : Finset (EuclideanSpace ℝ (Fin d))),
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) →
    (∃ T : Set (EuclideanSpace ℝ (Fin d)),
        (0 : EuclideanSpace ℝ (Fin d)) ∈ T ∧
        (⋃ t ∈ T, (fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) = univ ∧
        ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
          Disjoint
            (interior ((fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))
            (interior ((fun x => t' + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))) →
    ¬ (∃ A₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
        convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
          A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1}) →
    ∃ b₀ : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      (⋃ t ∈ (Submodule.span ℤ (range b₀) : Set (EuclideanSpace ℝ (Fin d))),
          (fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) = univ ∧
      ∀ t ∈ Submodule.span ℤ (range b₀),
        ∀ t' ∈ Submodule.span ℤ (range b₀), t ≠ t' →
          Disjoint
            (interior ((fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))
            (interior ((fun x => t' + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))

theorem main : H1 → H2 → H3 → OMA.R_wp_voronoi_diagram_R1.H1 := by
  intro h1 h2 h3 d hd2 F hint htile
  by_cases hpara : ∃ A₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
      convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
        A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1}
  · exact h1 d hd2 F hpara
  · by_cases hd3 : 3 ≤ d
    · obtain ⟨F', hzero', htile', hpara', hback⟩ :=
        origin_center_nonparallelotope F hint htile hpara
      exact hback (h3 d hd3 F' hzero' htile' hpara')
    · have hd_eq : d = 2 := by omega
      subst hd_eq
      obtain ⟨F', hzero', htile', hpara', hback⟩ :=
        origin_center_nonparallelotope F hint htile hpara
      exact hback (h2 F' hzero' htile' hpara')

end OMA.R_wp_voronoi_diagram_R1_H1_R1
