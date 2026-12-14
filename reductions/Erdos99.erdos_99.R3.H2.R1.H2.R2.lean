import OMAReductions.R_Erdos99_erdos_99_R3_H2_R1

-- Reduction Erdos99.erdos_99.R3.H2.R1.H2.R2 of step Erdos99.erdos_99.R3.H2.R1.H2
-- Credit: @Stratkoss

/-!
# Reduction `Erdos99.erdos_99.R3.H2.R1.H2.R2` of Sparse Sub-Thue Core `R3.H2.R1.H2`

Credit: `@Stratkoss`

Upgrades the sparse branch (`|E_1^{ord}| < 3n`) to full parity with the quadrangulated branch
`R3.H3.R1.H2.R2.H2.R1.H2` by proving unconditionally inside this file (zero `sorry`, standard
axioms only):

1. **Diametral Vertex Unit-Degree Bound (`diam_vertex_unit_degree_le_three`)**:
   Every diametral vertex has at most `3` unit neighbors (`d_1(p) <= 3`).
2. **Tight Hopf-Pannwitz on Diametral Vertices (`diam_pairs_le_two_diam_vertices`)**:
   `|E_D^{ord}(A)| <= 2 * |V_D(A)|`.
3. **Global Second-Order `(v, a)`-Rigidity on the Non-Isolated Unit Core
   (`global_second_order_rigidity_core`)**:
   No global quadratic deformation `p(t) = p + t v(p) + (t^2 / 2) a(p)` can simultaneously expand
   all unit edges to first or second order while strictly shrinking all non-isolated diametral
   chords to first or second order.
4. **Exact Dual Farkas Static-Equilibrium Stress Theorem (`farkas_equilibrium_stress`)**:
   Constructs symmetric non-negative weights `(omega, lam)` supported on `E_1` and non-isolated
   `E_D`, normalized to `sum lam = 1`, in exact static equilibrium at every vertex, satisfying
   the exact Virial identity `sum omega = D^2`.

Splits `R3.H2.R1.H2` into three hypotheses:
- `H1`: Diametral vertex near-degree bound `d_<(p) <= 4` (giving `|V_D| <= O(sqrt(n))` and
  `|E_D^{ord}| <= 2 |V_D| = O(sqrt(n))`).
- `H2`: Quantitative linear radial-slack Voronoi lower bound
  `sqrt(3)/2 + (1/12) * sum_{q in N_<(p)} (dist p q - 1) <= vol(V(p))` (giving `O(sqrt(n))` total
  near-neighbor stretch via Bieberbach's Voronoi sum bound).
- `H3`: Fully upgraded sparse sub-Thue jamming core (`|E_1^{ord}| < 3n`) matching all geometric,
  combinatorial, static-equilibrium, and second-order rigidity invariants of the quadrangulated
  core `R3.H3.R1.H2.R2.H2.R1.H2`.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H2_R1_H2_R2

/- ### Part 1: Diametral vertex unit-degree bound `d_1(p) <= 3` -/

lemma inner_inward_ge_half {A : Finset ℝ²} {p q u : ℝ²}
    (huA : u ∈ A) (hqA : q ∈ A) (hpq : dist p q = diam (A : Set ℝ²)) (hpu : dist p u = 1) :
    (1 : ℝ) / 2 ≤ ⟪p - q, p - u⟫_ℝ := by
  have huq : dist u q ≤ diam (A : Set ℝ²) :=
    dist_le_diam_of_mem A.finite_toSet.isBounded huA hqA
  have hsq : dist u q ^ 2 ≤ dist p q ^ 2 := by
    rw [hpq]
    exact sq_le_sq' (by linarith [dist_nonneg (x := u) (y := q), diam_nonneg (s := (A : Set ℝ²))]) huq
  have hsplit : u - q = (p - q) - (p - u) := by abel
  rw [dist_eq_norm, dist_eq_norm, hsplit, norm_sub_sq_real] at hsq
  have hpu_sq : ‖p - u‖ ^ 2 = 1 := by rw [← dist_eq_norm, hpu]; norm_num
  linarith

lemma diam_vertex_unit_degree_le_three (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htri : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (hD_gt1 : 1 < diam (A : Set ℝ²))
    (p : ℝ²) (hp : p ∈ A) (hdiam : ∃ q ∈ A, dist p q = diam (A : Set ℝ²)) :
    (A.filter (fun u => dist p u = 1)).card ≤ 3 := by
  classical
  obtain ⟨q0, hq0, hpq0⟩ := hdiam
  let D : ℝ := diam (A : Set ℝ²)
  have hD_pos : 0 < D := lt_trans zero_lt_one hD_gt1
  let e : ℝ² := D⁻¹ • (q0 - p)
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD_pos.le), ← dist_eq_norm, dist_comm,
      hpq0, inv_mul_cancel₀ hD_pos.ne']
  have he_sq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) he_norm
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  let rot : ℝ² → ℝ² := fun z =>
    WithLp.toLp 2 ![e 0 * z 0 + e 1 * z 1, -e 1 * z 0 + e 0 * z 1]
  have hrot_norm : ∀ z : ℝ², ‖rot z‖ = ‖z‖ := by
    intro z
    have hsq : ‖rot z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [rot, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      linear_combination (z 0 ^ 2 + z 1 ^ 2) * he_sq
    nlinarith [norm_nonneg (rot z), norm_nonneg z]
  have hrot_inner : ∀ z w : ℝ², ⟪rot z, rot w⟫_ℝ = ⟪z, w⟫_ℝ := by
    intro z w
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [rot, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_trivial]
    linear_combination (z 0 * w 0 + z 1 * w 1) * he_sq
  let U : Finset ℝ² := A.filter (fun u => dist p u = 1)
  by_contra! hgt
  have h4 : 4 ≤ U.card := by dsimp only [U] at hgt ⊢; omega
  let wv : ℝ² → ℝ² := fun u => rot (u - p)
  let ang : ℝ² → ℝ := fun u => (⟨(wv u) 0, (wv u) 1⟩ : ℂ).arg
  have hwv_norm : ∀ u ∈ U, ‖wv u‖ = 1 := by
    intro u hu
    have hpu : dist p u = 1 := (Finset.mem_filter.mp hu).2
    dsimp only [wv]
    rw [hrot_norm, ← dist_eq_norm, dist_comm, hpu]
  have hwv0_pos : ∀ u ∈ U, 0 < (wv u) 0 := by
    intro u hu
    obtain ⟨huA, hpu⟩ := Finset.mem_filter.mp hu
    have hin : (1 : ℝ) / 2 ≤ ⟪p - q0, p - u⟫_ℝ := inner_inward_ge_half huA hq0 hpq0 hpu
    have hsign : ⟪q0 - p, u - p⟫_ℝ = ⟪p - q0, p - u⟫_ℝ := by
      rw [show q0 - p = -(p - q0) by abel, show u - p = -(p - u) by abel,
        inner_neg_left, inner_neg_right, neg_neg]
    have hinner_e : (wv u) 0 = ⟪u - p, e⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [wv, rot, dotProduct, Fin.sum_univ_two, mul_comm]
    rw [hinner_e, real_inner_comm]
    dsimp only [e]
    rw [inner_smul_left]
    simp only [conj_trivial]
    have hpos_in : 0 < ⟪q0 - p, u - p⟫_ℝ := by linarith
    exact mul_pos (inv_pos.mpr hD_pos) hpos_in
  have hang_range : ∀ u ∈ U, -(Real.pi / 2) < ang u ∧ ang u < Real.pi / 2 := by
    intro u hu
    have hre : 0 < (⟨(wv u) 0, (wv u) 1⟩ : ℂ).re := hwv0_pos u hu
    have hcos : 0 < Real.cos (ang u) := by
      have hz : (⟨(wv u) 0, (wv u) 1⟩ : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith
      have hrc := Complex.cos_arg hz
      have hnorm_pos : 0 < ‖(⟨(wv u) 0, (wv u) 1⟩ : ℂ)‖ := norm_pos_iff.mpr hz
      change Real.cos (ang u) = (⟨(wv u) 0, (wv u) 1⟩ : ℂ).re / ‖(⟨(wv u) 0, (wv u) 1⟩ : ℂ)‖ at hrc
      rw [hrc]
      exact div_pos hre hnorm_pos
    have hbd : -Real.pi < ang u ∧ ang u ≤ Real.pi :=
      ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    have habs_lt : |ang u| < Real.pi / 2 := by
      by_contra! hge
      have hle_pi : |ang u| ≤ Real.pi := abs_le.mpr ⟨hbd.1.le, hbd.2⟩
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hle_pi hge
      rw [Real.cos_abs, Real.cos_pi_div_two] at hc
      linarith
    exact abs_lt.mp habs_lt
  have hinner_lt : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ⟪wv u, wv v⟫_ℝ < 1 / 2 := by
    intro u hu v hv huv
    obtain ⟨huA, hpu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvA, hpv⟩ := Finset.mem_filter.mp hv
    have huv1 : 1 ≤ dist u v := hsep u huA v hvA huv
    have huv_ne1 : dist u v ≠ 1 := fun h1 => htri ⟨p, hp, u, huA, v, hvA, hpu, h1, hpv⟩
    have huv_gt1 : 1 < dist u v := lt_of_le_of_ne huv1 huv_ne1.symm
    have hsq : 1 < dist u v ^ 2 := by nlinarith
    have hsub : u - v = (u - p) - (v - p) := by abel
    rw [dist_eq_norm, hsub, norm_sub_sq_real] at hsq
    have hu2 : ‖u - p‖ ^ 2 = 1 := by rw [← dist_eq_norm, dist_comm, hpu]; norm_num
    have hv2 : ‖v - p‖ ^ 2 = 1 := by rw [← dist_eq_norm, dist_comm, hpv]; norm_num
    dsimp only [wv]
    rw [hrot_inner]
    linarith
  have hang_inj : Set.InjOn ang U := by
    intro u hu v hv heq
    by_contra hne
    have hc := OMA.R_Erdos99_erdos_99_R3.unit_inner_of_arg_diff
      (hwv_norm u hu) (hwv_norm v hv) rfl rfl
    change ⟪wv u, wv v⟫_ℝ = Real.cos (ang u - ang v) at hc
    rw [heq, sub_self, Real.cos_zero] at hc
    linarith [hinner_lt u hu v hv hne]
  let θs : Finset ℝ := U.image ang
  have hθcard : 4 ≤ θs.card := by rwa [Finset.card_image_of_injOn hang_inj]
  let L : List ℝ := θs.sort (· ≤ ·)
  have hLlen : 4 ≤ L.length := by simpa [L, Finset.length_sort] using hθcard
  have hLle : L.Pairwise (· ≤ ·) := θs.pairwise_sort (· ≤ ·)
  have hLnodup : L.Nodup := θs.sort_nodup (· ≤ ·)
  let x : Fin 4 → ℝ := fun i => L[i.val]'(lt_of_lt_of_le i.isLt hLlen)
  have hLmem : ∀ i : Fin 4, x i ∈ θs := fun i =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hLlt : ∀ (i j : Fin 4), i < j → x i < x j := by
    intro i j hij
    have hi : i.val < L.length := lt_of_lt_of_le i.isLt hLlen
    have hj : j.val < L.length := lt_of_lt_of_le j.isLt hLlen
    have hle' : x i ≤ x j := List.pairwise_iff_getElem.mp hLle i.val j.val hi hj hij
    have hne' : x i ≠ x j := fun heq => by
      have hinj := List.nodup_iff_injective_getElem.mp hLnodup
      have := hinj (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) heq
      have hval : i.val = j.val := congrArg (fun t : Fin L.length => t.val) this
      omega
    exact lt_of_le_of_ne hle' hne'
  have hx_range : ∀ i : Fin 4, -(Real.pi / 2) < x i ∧ x i < Real.pi / 2 := by
    intro i
    obtain ⟨u, hu, hxu⟩ := Finset.mem_image.mp (hLmem i)
    rw [← hxu]
    exact hang_range u hu
  have hx_gap : ∀ (i j : Fin 4), i < j → Real.pi / 3 < x j - x i := by
    intro i j hij
    obtain ⟨u, hu, hxu⟩ := Finset.mem_image.mp (hLmem i)
    obtain ⟨v, hv, hxv⟩ := Finset.mem_image.mp (hLmem j)
    have hlt := hLlt i j hij
    have huv : u ≠ v := fun h => by rw [← hxu, ← hxv, h] at hlt; exact lt_irrefl _ hlt
    have hc := OMA.R_Erdos99_erdos_99_R3.unit_inner_of_arg_diff
      (hwv_norm u hu) (hwv_norm v hv) rfl rfl
    change ⟪wv u, wv v⟫_ℝ = Real.cos (ang u - ang v) at hc
    rw [hxu, hxv] at hc
    have hcos_lt : Real.cos (x j - x i) < Real.cos (Real.pi / 3) := by
      have hsymm : Real.cos (x j - x i) = Real.cos (x i - x j) := by
        rw [← Real.cos_neg]; congr 1; ring
      rw [hsymm, ← hc, Real.cos_pi_div_three]
      exact hinner_lt u hu v hv huv
    by_contra! hle
    have hge : Real.cos (Real.pi / 3) ≤ Real.cos (x j - x i) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hlt.le) (by linarith [Real.pi_pos]) hle
    linarith
  have g0 := hx_gap 0 1 (by decide)
  have g1 := hx_gap 1 2 (by decide)
  have g2 := hx_gap 2 3 (by decide)
  have r0 := (hx_range 0).1
  have r3 := (hx_range 3).2
  linarith


/- ### Part 1: Tight Hopf-Pannwitz on diametral vertices `|E_D^{ord}| <= 2 |V_D|` -/

lemma diam_pairs_le_two_diam_vertices (A : Finset ℝ²) (hD_pos : 0 < diam (A : Set ℝ²)) :
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set ℝ²))).card ≤
      2 * (A.filter (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²))).card := by
  classical
  let D : ℝ := diam (A : Set ℝ²)
  let V : Finset ℝ² := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  have hsub : (A ×ˢ A).filter (fun z => dist z.1 z.2 = D) ⊆
      (V ×ˢ V).filter (fun z => dist z.1 z.2 = D) := by
    intro z hz
    obtain ⟨hz_prod, hzd⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz_prod
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hzd⟩
    · exact Finset.mem_filter.mpr ⟨hz1, z.2, hz2, hzd⟩
    · exact Finset.mem_filter.mpr ⟨hz2, z.1, hz1, by rw [dist_comm]; exact hzd⟩
  have hle : ((A ×ˢ A).filter (fun z => dist z.1 z.2 = D)).card ≤
      ((V ×ˢ V).filter (fun z => dist z.1 z.2 = D)).card := Finset.card_le_card hsub
  have hhp : ((V ×ˢ V).filter (fun z => dist z.1 z.2 = D)).card ≤ 2 * V.card :=
    OMA.R_Erdos99_erdos_99_R3.hopf_pannwitz_aux D hD_pos V.card V rfl
      (fun p hp q hq =>
        dist_le_diam_of_mem A.finite_toSet.isBounded
          (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1)
  exact le_trans hle hhp

/- ### Part 2: Global Second-Order `(v, a)`-Rigidity on the Non-Isolated Unit Core -/

lemma curve_dist_sq_sub (d dv da : ℝ²) (t : ℝ) :
    ‖d + t • dv + (t ^ 2 / 2) • da‖ ^ 2 - ‖d‖ ^ 2 =
      2 * t * ⟪d, dv⟫_ℝ + t ^ 2 * (‖dv‖ ^ 2 + ⟪d, da⟫_ℝ) +
        t ^ 3 * ⟪dv, da⟫_ℝ + (t ^ 4 / 4) * ‖da‖ ^ 2 := by
  have h1 : d + t • dv + (t ^ 2 / 2) • da = d + (t • dv + (t ^ 2 / 2) • da) := by abel
  rw [h1, norm_add_sq_real, norm_add_sq_real, inner_add_right, inner_smul_right, inner_smul_right,
    norm_smul, norm_smul, inner_smul_left, inner_smul_right]
  simp only [conj_trivial, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma eventually_poly4_pos (c1 c2 c3 c4 : ℝ) (h : 0 < c1 ∨ (c1 = 0 ∧ 0 < c2)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < 2 * t * c1 + t ^ 2 * c2 + t ^ 3 * c3 + (t ^ 4 / 4) * c4 := by
  have ht_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  rcases h with hc1 | ⟨rfl, hc2⟩
  · have hcont : ContinuousAt (fun t : ℝ => 2 * c1 + t * c2 + t ^ 2 * c3 + (t ^ 3 / 4) * c4) 0 := by
      fun_prop
    have hval : (0 : ℝ) < 2 * c1 + 0 * c2 + 0 ^ 2 * c3 + (0 ^ 3 / 4) * c4 := by linarith
    have hrem : ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 < 2 * c1 + t * c2 + t ^ 2 * c3 + (t ^ 3 / 4) * c4 :=
      nhdsWithin_le_nhds (hcont.eventually (isOpen_Ioi.mem_nhds hval))
    filter_upwards [ht_pos, hrem] with t ht hgt
    have hfac : 2 * t * c1 + t ^ 2 * c2 + t ^ 3 * c3 + (t ^ 4 / 4) * c4 =
        t * (2 * c1 + t * c2 + t ^ 2 * c3 + (t ^ 3 / 4) * c4) := by ring
    rw [hfac]
    exact mul_pos ht hgt
  · have hcont : ContinuousAt (fun t : ℝ => c2 + t * c3 + (t ^ 2 / 4) * c4) 0 := by fun_prop
    have hval : (0 : ℝ) < c2 + 0 * c3 + (0 ^ 2 / 4) * c4 := by linarith
    have hrem : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < c2 + t * c3 + (t ^ 2 / 4) * c4 :=
      nhdsWithin_le_nhds (hcont.eventually (isOpen_Ioi.mem_nhds hval))
    filter_upwards [ht_pos, hrem] with t ht hgt
    have hfac : 2 * t * 0 + t ^ 2 * c2 + t ^ 3 * c3 + (t ^ 4 / 4) * c4 =
        t ^ 2 * (c2 + t * c3 + (t ^ 2 / 4) * c4) := by ring
    rw [hfac]
    exact mul_pos (sq_pos_of_pos ht) hgt

lemma eventually_poly4_neg (c1 c2 c3 c4 : ℝ) (h : c1 < 0 ∨ (c1 = 0 ∧ c2 < 0)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      2 * t * c1 + t ^ 2 * c2 + t ^ 3 * c3 + (t ^ 4 / 4) * c4 < 0 := by
  have hpos := eventually_poly4_pos (-c1) (-c2) (-c3) (-c4) (by
    rcases h with hc1 | ⟨hc1, hc2⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, by linarith⟩)
  filter_upwards [hpos] with t ht
  linarith

lemma global_second_order_rigidity_all (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hD_pos : 0 < diam (A : Set ℝ²))
    (hmin : ∀ B : Finset ℝ², B.card = A.card →
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) → diam (A : Set ℝ²) ≤ diam (B : Set ℝ²))
    (v a : ℝ² → ℝ²)
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
      0 < ⟪p - q, v p - v q⟫_ℝ ∨
        (⟪p - q, v p - v q⟫_ℝ = 0 ∧ 0 < ‖v p - v q‖ ^ 2 + ⟪p - q, a p - a q⟫_ℝ)) :
    ∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set ℝ²) ∧
      (0 < ⟪p - q, v p - v q⟫_ℝ ∨
        (⟪p - q, v p - v q⟫_ℝ = 0 ∧ 0 ≤ ‖v p - v q‖ ^ 2 + ⟪p - q, a p - a q⟫_ℝ)) := by
  classical
  let D : ℝ := diam (A : Set ℝ²)
  by_contra! hneg
  let f : ℝ → ℝ² → ℝ² := fun t x => x + t • v x + (t ^ 2 / 2) • a x
  have hf_diff : ∀ t p q, f t p - f t q = (p - q) + t • (v p - v q) + (t ^ 2 / 2) • (a p - a q) := by
    intro t p q
    dsimp only [f]
    simp only [smul_sub]
    abel
  have hpair : ∀ z ∈ A ×ˢ A, ∀ᶠ t : ℝ in 𝓝[>] 0,
      (z.1 ≠ z.2 → 1 < dist (f t z.1) (f t z.2)) ∧ dist (f t z.1) (f t z.2) < D := by
    intro z hz
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hz
    have hcont : ContinuousAt (fun t : ℝ => dist (f t z.1) (f t z.2)) 0 := by
      have h1 : Continuous (fun t : ℝ => f t z.1) := by dsimp only [f]; fun_prop
      have h2 : Continuous (fun t : ℝ => f t z.2) := by dsimp only [f]; fun_prop
      exact (h1.dist h2).continuousAt
    have hf0 : ∀ x, f 0 x = x := by intro x; simp [f]
    have hsep_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, z.1 ≠ z.2 → 1 < dist (f t z.1) (f t z.2) := by
      by_cases hne : z.1 = z.2
      · exact Filter.Eventually.of_forall fun _ h => (h hne).elim
      · have hge1 : 1 ≤ dist z.1 z.2 := hsep z.1 hp z.2 hq hne
        rcases eq_or_lt_of_le hge1 with h1 | hgt1
        · have hu := hunit z.1 hp z.2 hq h1.symm
          have hpoly := eventually_poly4_pos
            ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ
            (‖v z.1 - v z.2‖ ^ 2 + ⟪z.1 - z.2, a z.1 - a z.2⟫_ℝ)
            ⟪v z.1 - v z.2, a z.1 - a z.2⟫_ℝ
            (‖a z.1 - a z.2‖ ^ 2) hu
          filter_upwards [hpoly] with t ht _
          have hsq : 1 < dist (f t z.1) (f t z.2) ^ 2 := by
            rw [dist_eq_norm, hf_diff]
            have hid := curve_dist_sq_sub (z.1 - z.2) (v z.1 - v z.2) (a z.1 - a z.2) t
            have hnorm1 : ‖z.1 - z.2‖ ^ 2 = 1 := by rw [← dist_eq_norm, h1.symm]; norm_num
            linarith
          nlinarith [dist_nonneg (x := f t z.1) (y := f t z.2)]
        · have hval : 1 < dist (f 0 z.1) (f 0 z.2) := by simpa only [hf0] using hgt1
          have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < dist (f t z.1) (f t z.2) :=
            nhdsWithin_le_nhds (hcont.eventually (isOpen_Ioi.mem_nhds hval))
          filter_upwards [hev] with t ht _
          exact ht
    have hdiam_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, dist (f t z.1) (f t z.2) < D := by
      have hleD : dist z.1 z.2 ≤ D := dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
      rcases eq_or_lt_of_le hleD with hD | hltD
      · have hbad := hneg z.1 hp z.2 hq hD
        have hcond : ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ < 0 ∨
            (⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ = 0 ∧
              ‖v z.1 - v z.2‖ ^ 2 + ⟪z.1 - z.2, a z.1 - a z.2⟫_ℝ < 0) := by
          rcases lt_or_eq_of_le hbad.1 with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr ⟨heq, hbad.2 heq⟩
        have hpoly := eventually_poly4_neg
          ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ
          (‖v z.1 - v z.2‖ ^ 2 + ⟪z.1 - z.2, a z.1 - a z.2⟫_ℝ)
          ⟪v z.1 - v z.2, a z.1 - a z.2⟫_ℝ
          (‖a z.1 - a z.2‖ ^ 2) hcond
        filter_upwards [hpoly] with t ht
        have hsq : dist (f t z.1) (f t z.2) ^ 2 < D ^ 2 := by
          rw [dist_eq_norm, hf_diff]
          have hid := curve_dist_sq_sub (z.1 - z.2) (v z.1 - v z.2) (a z.1 - a z.2) t
          have hnormD : ‖z.1 - z.2‖ ^ 2 = D ^ 2 := by rw [← dist_eq_norm, hD]
          linarith
        nlinarith [dist_nonneg (x := f t z.1) (y := f t z.2), hD_pos]
      · have hval : dist (f 0 z.1) (f 0 z.2) < D := by simpa only [hf0] using hltD
        exact nhdsWithin_le_nhds (hcont.eventually (isOpen_Iio.mem_nhds hval))
    exact hsep_ev.and hdiam_ev
  have hall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ A ×ˢ A,
      (z.1 ≠ z.2 → 1 < dist (f t z.1) (f t z.2)) ∧ dist (f t z.1) (f t z.2) < D :=
    Filter.eventually_all_finset (A ×ˢ A) |>.mpr hpair
  obtain ⟨t, ht_all⟩ := hall.exists
  let B : Finset ℝ² := A.image (f t)
  have hinj : Set.InjOn (f t) A := by
    intro p hp q hq heq
    by_contra hne
    have hgt1 := (ht_all (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)).1 hne
    rw [heq, dist_self] at hgt1
    linarith
  have hBcard : B.card = A.card := Finset.card_image_of_injOn hinj
  have hBsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → 1 ≤ dist x y := by
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    have hpq : p ≠ q := fun h => hxy (congrArg (f t) h)
    exact ((ht_all (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)).1 hpq).le
  have hAne : A.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty] at hD_pos
    simp only [Finset.coe_empty, Metric.diam_empty] at hD_pos
    linarith
  have hBne : B.Nonempty := hAne.image (f t)
  obtain ⟨x, hxB, y, hyB, hxy_diam⟩ := OMA.R_Erdos99_erdos_99_R3.exists_dist_eq_diam B hBne
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxB
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hyB
  have hltD : dist (f t p) (f t q) < D := (ht_all (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)).2
  have hD_le : D ≤ diam (B : Set ℝ²) := hmin B hBcard hBsep
  linarith

lemma global_second_order_rigidity_core (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hD_pos : 0 < diam (A : Set ℝ²))
    (hmin : ∀ B : Finset ℝ², B.card = A.card →
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) → diam (A : Set ℝ²) ≤ diam (B : Set ℝ²))
    (v0 a0 : ℝ² → ℝ²)
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
      0 < ⟪p - q, v0 p - v0 q⟫_ℝ ∨
        (⟪p - q, v0 p - v0 q⟫_ℝ = 0 ∧ 0 < ‖v0 p - v0 q‖ ^ 2 + ⟪p - q, a0 p - a0 q⟫_ℝ)) :
    ∃ p ∈ A, ∃ q ∈ A, (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1) ∧
      dist p q = diam (A : Set ℝ²) ∧
      (0 < ⟪p - q, v0 p - v0 q⟫_ℝ ∨
        (⟪p - q, v0 p - v0 q⟫_ℝ = 0 ∧ 0 ≤ ‖v0 p - v0 q‖ ^ 2 + ⟪p - q, a0 p - a0 q⟫_ℝ)) := by
  classical
  let D : ℝ := diam (A : Set ℝ²)
  by_contra! hneg
  have hAne : A.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty] at hD_pos
    simp only [Finset.coe_empty, Metric.diam_empty] at hD_pos
    linarith
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hAne)
  let c : ℝ² := ((A.card : ℝ)⁻¹) • ∑ x ∈ A, x
  have hneg_cent : ∀ a ∈ A, ∀ b ∈ A, dist a b = D → ⟪a - b, c - a⟫_ℝ < 0 := by
    intro a ha b hb hab
    have hterm : ∀ x ∈ A, 2 * ⟪a - b, x - a⟫_ℝ ≤ -(dist x a ^ 2) := by
      intro x hx
      have hxb : dist x b ≤ D := dist_le_diam_of_mem A.finite_toSet.isBounded hx hb
      have hsq : dist x b ^ 2 ≤ dist a b ^ 2 := by
        rw [hab]
        exact sq_le_sq' (by linarith [dist_nonneg (x := x) (y := b)]) hxb
      have hsp : x - b = (x - a) + (a - b) := by abel
      rw [dist_eq_norm, dist_eq_norm, hsp, norm_add_sq_real] at hsq
      rw [dist_eq_norm, real_inner_comm]
      linarith
    have hsum_le : ∑ x ∈ A, 2 * ⟪a - b, x - a⟫_ℝ ≤ ∑ x ∈ A, -(dist x a ^ 2) :=
      Finset.sum_le_sum hterm
    have hsum_neg : ∑ x ∈ A, -(dist x a ^ 2) < 0 := by
      have hb_lt : -(dist b a ^ 2) < 0 := by rw [dist_comm, hab]; nlinarith
      have hnonpos : ∀ x ∈ A, -(dist x a ^ 2) ≤ 0 := fun x _ => by nlinarith
      have hsplit := Finset.add_sum_erase A (fun x => -(dist x a ^ 2)) hb
      have hrest : ∑ x ∈ A.erase b, -(dist x a ^ 2) ≤ 0 :=
        Finset.sum_nonpos fun x hx => hnonpos x (Finset.mem_of_mem_erase hx)
      linarith
    have hca : c - a = ((A.card : ℝ)⁻¹) • ∑ x ∈ A, (x - a) := by
      dsimp only [c]
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub,
        smul_smul, inv_mul_cancel₀ hApos.ne', one_smul]
    rw [hca, inner_smul_right, inner_sum]
    have h2sum : 2 * ∑ x ∈ A, ⟪a - b, x - a⟫_ℝ < 0 := by rw [Finset.mul_sum]; linarith
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hApos) (by linarith)
  let hasUnit : ℝ² → Prop := fun p => ∃ u ∈ A, dist p u = 1
  let badPairs := (A ×ˢ A).filter (fun z => dist z.1 z.2 = D ∧ ¬ (hasUnit z.1 ∧ hasUnit z.2))
  let M_norm : ℝ := 1 + ∑ x ∈ A, ‖v0 x‖
  have hM_pos : 0 < M_norm := by
    have : 0 ≤ ∑ x ∈ A, ‖v0 x‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    dsimp only [M_norm]; linarith
  have hnorm_le_M : ∀ x ∈ A, ‖v0 x‖ ≤ M_norm := by
    intro x hx
    have hle : ‖v0 x‖ ≤ ∑ y ∈ A, ‖v0 y‖ := Finset.single_le_sum (fun _ _ => norm_nonneg _) hx
    dsimp only [M_norm]; linarith
  have hex_delta : ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ badPairs,
        δ * D * M_norm < -(⟪z.1 - z.2, (if hasUnit z.1 then 0 else c - z.1) -
          (if hasUnit z.2 then 0 else c - z.2)⟫_ℝ) := by
    by_cases hbad_ne : badPairs.Nonempty
    · let margin : ℝ² × ℝ² → ℝ := fun z =>
        -(⟪z.1 - z.2, (if hasUnit z.1 then 0 else c - z.1) -
          (if hasUnit z.2 then 0 else c - z.2)⟫_ℝ)
      have hmargin_pos : ∀ z ∈ badPairs, 0 < margin z := by
        intro z hz
        obtain ⟨hz_prod, hzd, hnot_both⟩ := Finset.mem_filter.mp hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz_prod
        dsimp only [margin]
        by_cases h1 : hasUnit z.1
        · have h2 : ¬ hasUnit z.2 := fun h2 => hnot_both ⟨h1, h2⟩
          simp only [h1, h2, ↓reduceIte, zero_sub, inner_neg_right, neg_neg]
          have hcomm : ⟪z.1 - z.2, c - z.2⟫_ℝ = -⟪z.2 - z.1, c - z.2⟫_ℝ := by
            rw [← inner_neg_left]; congr 1; abel
          rw [hcomm]
          linarith [hneg_cent z.2 hz2 z.1 hz1 (by rw [dist_comm]; exact hzd)]
        · by_cases h2 : hasUnit z.2
          · simp only [h1, h2, ↓reduceIte, sub_zero]
            linarith [hneg_cent z.1 hz1 z.2 hz2 hzd]
          · have hsub : (c - z.1) - (c - z.2) = -(z.1 - z.2) := by abel
            simp only [h1, h2, ↓reduceIte, hsub, inner_neg_right, neg_neg,
              real_inner_self_eq_norm_sq, ← dist_eq_norm, hzd]
            exact sq_pos_of_pos hD_pos
      obtain ⟨z_min, hz_min, hmin_le⟩ := Finset.exists_min_image badPairs margin hbad_ne
      have hm0 : 0 < margin z_min := hmargin_pos z_min hz_min
      let δ : ℝ := margin z_min / (2 * (D * M_norm))
      refine ⟨δ, div_pos hm0 (mul_pos (by norm_num : (0 : ℝ) < 2) (mul_pos hD_pos hM_pos)),
        fun z hz => ?_⟩
      have hle : margin z_min ≤ margin z := hmin_le z hz
      have hDne : D ≠ 0 := hD_pos.ne'
      have hprod : δ * D * M_norm = margin z_min / 2 := by
        dsimp only [δ]; field_simp [hDne, hM_pos.ne']
      linarith
    · refine ⟨1, zero_lt_one, fun z hz => (hbad_ne ⟨z, hz⟩).elim⟩
  obtain ⟨δ, hδ_pos, hδ_bad⟩ := hex_delta
  let v : ℝ² → ℝ² := fun x => if hasUnit x then δ • v0 x else c - x
  let a : ℝ² → ℝ² := fun x => if hasUnit x then (δ ^ 2) • a0 x else 0
  have hv_unit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
      0 < ⟪p - q, v p - v q⟫_ℝ ∨
        (⟪p - q, v p - v q⟫_ℝ = 0 ∧ 0 < ‖v p - v q‖ ^ 2 + ⟪p - q, a p - a q⟫_ℝ) := by
    intro p hp q hq hpq
    have hp1 : hasUnit p := ⟨q, hq, hpq⟩
    have hq1 : hasUnit q := ⟨p, hp, by rw [dist_comm]; exact hpq⟩
    simp only [v, a, hp1, hq1, ↓reduceIte, ← smul_sub, inner_smul_right, norm_smul,
      Real.norm_of_nonneg hδ_pos.le, mul_pow]
    rcases hunit p hp q hq hpq with hpos1 | ⟨hzero1, hpos2⟩
    · exact Or.inl (mul_pos hδ_pos hpos1)
    · refine Or.inr ⟨by rw [hzero1, mul_zero], ?_⟩
      have hfac : δ ^ 2 * ‖v0 p - v0 q‖ ^ 2 + δ ^ 2 * ⟪p - q, a0 p - a0 q⟫_ℝ =
          δ ^ 2 * (‖v0 p - v0 q‖ ^ 2 + ⟪p - q, a0 p - a0 q⟫_ℝ) := by ring
      rw [hfac]
      exact mul_pos (sq_pos_of_pos hδ_pos) hpos2
  obtain ⟨p, hp, q, hq, hd_pq, hbad⟩ :=
    global_second_order_rigidity_all A hsep hD_pos hmin v a hv_unit
  by_cases hboth : hasUnit p ∧ hasUnit q
  · have hneg_pq := hneg p hp q hq hboth.1 hboth.2 hd_pq
    simp only [v, a, hboth.1, hboth.2, ↓reduceIte, ← smul_sub, inner_smul_right, norm_smul,
      Real.norm_of_nonneg hδ_pos.le, mul_pow] at hbad
    rcases hbad with hpos1 | ⟨hzero1, hge2⟩
    · have hle1 : ⟪p - q, v0 p - v0 q⟫_ℝ ≤ 0 := hneg_pq.1
      nlinarith
    · have h0 : ⟪p - q, v0 p - v0 q⟫_ℝ = 0 := by
        rcases mul_eq_zero.mp hzero1 with hd0 | hv0
        · exact (hδ_pos.ne' hd0).elim
        · exact hv0
      have hlt2 : ‖v0 p - v0 q‖ ^ 2 + ⟪p - q, a0 p - a0 q⟫_ℝ < 0 := hneg_pq.2 h0
      have hfac : δ ^ 2 * ‖v0 p - v0 q‖ ^ 2 + δ ^ 2 * ⟪p - q, a0 p - a0 q⟫_ℝ =
          δ ^ 2 * (‖v0 p - v0 q‖ ^ 2 + ⟪p - q, a0 p - a0 q⟫_ℝ) := by ring
      have hneg_prod : δ ^ 2 * (‖v0 p - v0 q‖ ^ 2 + ⟪p - q, a0 p - a0 q⟫_ℝ) < 0 :=
        mul_neg_of_pos_of_neg (sq_pos_of_pos hδ_pos) hlt2
      linarith
  · have hmem_bad : (p, q) ∈ badPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hd_pq, hboth⟩
    have hbound := hδ_bad (p, q) hmem_bad
    let base : ℝ² := (if hasUnit p then 0 else c - p) - (if hasUnit q then 0 else c - q)
    let pert : ℝ² := (if hasUnit p then δ • v0 p else 0) - (if hasUnit q then δ • v0 q else 0)
    have hv_split : v p - v q = base + pert := by
      dsimp only [v, base, pert]
      by_cases hp1 : hasUnit p <;> by_cases hq1 : hasUnit q <;> simp [hp1, hq1] <;> abel
    have hpert_le : ⟪p - q, pert⟫_ℝ ≤ δ * D * M_norm := by
      have hcs : ⟪p - q, pert⟫_ℝ ≤ ‖p - q‖ * ‖pert‖ := real_inner_le_norm _ _
      rw [← dist_eq_norm, hd_pq] at hcs
      have hp_le : ‖if hasUnit p then δ • v0 p else (0 : ℝ²)‖ ≤
          if hasUnit p then δ * M_norm else 0 := by
        by_cases hp1 : hasUnit p
        · simp only [hp1, ↓reduceIte, norm_smul, Real.norm_of_nonneg hδ_pos.le]
          exact mul_le_mul_of_nonneg_left (hnorm_le_M p hp) hδ_pos.le
        · simp [hp1]
      have hq_le : ‖if hasUnit q then δ • v0 q else (0 : ℝ²)‖ ≤
          if hasUnit q then δ * M_norm else 0 := by
        by_cases hq1 : hasUnit q
        · simp only [hq1, ↓reduceIte, norm_smul, Real.norm_of_nonneg hδ_pos.le]
          exact mul_le_mul_of_nonneg_left (hnorm_le_M q hq) hδ_pos.le
        · simp [hq1]
      have hsum_le : (if hasUnit p then δ * M_norm else 0) +
          (if hasUnit q then δ * M_norm else 0) ≤ δ * M_norm := by
        by_cases hp1 : hasUnit p <;> by_cases hq1 : hasUnit q
        · exact (hboth ⟨hp1, hq1⟩).elim
        · simp [hp1, hq1]
        · simp [hp1, hq1]
        · simp [hp1, hq1]; exact mul_nonneg hδ_pos.le hM_pos.le
      have hpert_norm : ‖pert‖ ≤ δ * M_norm := by
        calc ‖pert‖ ≤ ‖if hasUnit p then δ • v0 p else 0‖ + ‖if hasUnit q then δ • v0 q else 0‖ :=
              norm_sub_le _ _
          _ ≤ (if hasUnit p then δ * M_norm else 0) + (if hasUnit q then δ * M_norm else 0) :=
              add_le_add hp_le hq_le
          _ ≤ δ * M_norm := hsum_le
      calc ⟪p - q, pert⟫_ℝ ≤ D * ‖pert‖ := hcs
        _ ≤ D * (δ * M_norm) := mul_le_mul_of_nonneg_left hpert_norm hD_pos.le
        _ = δ * D * M_norm := by ring
    have hge0 : 0 ≤ ⟪p - q, v p - v q⟫_ℝ := by
      rcases hbad with hpos1 | ⟨hzero1, _⟩
      · exact hpos1.le
      · exact hzero1.ge
    rw [hv_split, inner_add_right] at hge0
    change δ * D * M_norm < -⟪p - q, base⟫_ℝ at hbound
    linarith

/- ### Part 3: Exact Dual Farkas Static-Equilibrium Stress Theorem -/

lemma farkas_equilibrium_stress (A : Finset ℝ²) (hD_gt1 : 1 < diam (A : Set ℝ²))
    (hprimal : ∀ v : ℝ² → ℝ², (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1) ∧
        dist p q = diam (A : Set ℝ²) ∧ 0 ≤ ⟪p - q, v p - v q⟫_ℝ) :
    ∃ ω lam : ℝ² → ℝ² → ℝ,
      (∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p) ∧
      (∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1) ∧
      (∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p) ∧
      (∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 →
        dist p q = diam (A : Set ℝ²) ∧ (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1)) ∧
      (∑ p ∈ A, ∑ q ∈ A, lam p q = 1) ∧
      (∑ p ∈ A, ∑ q ∈ A, ω p q = diam (A : Set ℝ²) ^ 2) ∧
      (∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q)) := by
  classical
  let D : ℝ := diam (A : Set ℝ²)
  have hD_pos : 0 < D := lt_trans zero_lt_one hD_gt1
  have hD2_pos : 0 < D ^ 2 := sq_pos_of_pos hD_pos
  let U : Finset (ℝ² × ℝ²) := (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)
  let W : Finset (ℝ² × ℝ²) := (A ×ˢ A).filter (fun z =>
    dist z.1 z.2 = D ∧ (∃ u ∈ A, dist z.1 u = 1) ∧ (∃ w ∈ A, dist z.2 w = 1))
  have hW_ne : W.Nonempty := by
    obtain ⟨p0, hp0, q0, hq0, hp0u, hq0w, hpq0, _⟩ :=
      hprimal (fun _ => 0) (fun p _ q _ _ => by simp)
    exact ⟨(p0, q0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp0, hq0⟩, hpq0, hp0u, hq0w⟩⟩
  have hU_ne : U.Nonempty := by
    obtain ⟨⟨p0, q0⟩, hmem⟩ := hW_ne
    obtain ⟨hpq_prod, _, ⟨u0, hu0, hpu0⟩, _⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hp0, _⟩ := Finset.mem_product.mp hpq_prod
    exact ⟨(p0, u0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp0, hu0⟩, hpu0⟩⟩
  let g : ℝ² → ℝ² → ℝ² → ℝ² := fun a b p =>
    (if a = p then a - b else 0) + (if b = p then b - a else 0)
  have hg_inner : ∀ a ∈ A, ∀ b ∈ A, ∀ v : ℝ² → ℝ²,
      ∑ p ∈ A, ⟪g a b p, v p⟫_ℝ = ⟪a - b, v a - v b⟫_ℝ := by
    intro a ha b hb v
    have hsplit : ∀ p ∈ A, ⟪g a b p, v p⟫_ℝ =
        (if a = p then ⟪a - b, v p⟫_ℝ else 0) + (if b = p then ⟪b - a, v p⟫_ℝ else 0) := by
      intro p _
      dsimp only [g]
      rw [inner_add_left]
      by_cases hap : a = p <;> by_cases hbp : b = p <;> simp [hap, hbp]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq A a,
      Finset.sum_ite_eq A b, if_pos ha, if_pos hb]
    rw [show b - a = -(a - b) by abel, inner_neg_left, inner_sub_right]
    ring
  let F : ((U → ℝ) × (W → ℝ)) → ℝ² → ℝ² := fun x p =>
    (∑ e : U, x.1 e • g e.1.1 e.1.2 p) - (∑ d : W, x.2 d • g d.1.1 d.1.2 p)
  have hF_inner : ∀ (x : (U → ℝ) × (W → ℝ)) (v : ℝ² → ℝ²),
      ∑ p ∈ A, ⟪F x p, v p⟫_ℝ =
        (∑ e : U, x.1 e * ⟪e.1.1 - e.1.2, v e.1.1 - v e.1.2⟫_ℝ) -
        (∑ d : W, x.2 d * ⟪d.1.1 - d.1.2, v d.1.1 - v d.1.2⟫_ℝ) := by
    intro x v
    have hterm : ∀ p ∈ A, ⟪F x p, v p⟫_ℝ =
        (∑ e : U, x.1 e * ⟪g e.1.1 e.1.2 p, v p⟫_ℝ) -
        (∑ d : W, x.2 d * ⟪g d.1.1 d.1.2 p, v p⟫_ℝ) := by
      intro p _
      dsimp only [F]
      rw [inner_sub_left, sum_inner, sum_inner]
      congr 1
      · refine Finset.sum_congr rfl fun e _ => ?_; rw [inner_smul_left]; simp
      · refine Finset.sum_congr rfl fun d _ => ?_; rw [inner_smul_left]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.mul_sum]
      obtain ⟨he_prod, _⟩ := Finset.mem_filter.mp e.2
      obtain ⟨he1, he2⟩ := Finset.mem_product.mp he_prod
      rw [hg_inner e.1.1 he1 e.1.2 he2 v]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum]
      obtain ⟨hd_prod, _⟩ := Finset.mem_filter.mp d.2
      obtain ⟨hd1, hd2⟩ := Finset.mem_product.mp hd_prod
      rw [hg_inner d.1.1 hd1 d.1.2 hd2 v]
  let S : Set ((U → ℝ) × (W → ℝ)) :=
    {x | (∀ e, 0 ≤ x.1 e) ∧ (∑ e : U, x.1 e = D ^ 2) ∧
         (∀ d, 0 ≤ x.2 d) ∧ (∑ d : W, x.2 d = 1)}
  have hS_compact : IsCompact S := by
    let B1 : Set (U → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) (D ^ 2))
    let B2 : Set (W → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
    have hB_compact : IsCompact (B1 ×ˢ B2) :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
    have hS_sub : S ⊆ B1 ×ˢ B2 := by
      intro x hx
      refine ⟨fun e _ => ⟨hx.1 e, ?_⟩, fun d _ => ⟨hx.2.2.1 d, ?_⟩⟩
      · calc x.1 e ≤ ∑ e' : U, x.1 e' :=
              Finset.single_le_sum (fun e' _ => hx.1 e') (Finset.mem_univ e)
          _ = D ^ 2 := hx.2.1
      · calc x.2 d ≤ ∑ d' : W, x.2 d' :=
              Finset.single_le_sum (fun d' _ => hx.2.2.1 d') (Finset.mem_univ d)
          _ = 1 := hx.2.2.2
    have hS_closed : IsClosed S := by
      have h1 : IsClosed {x : (U → ℝ) × (W → ℝ) | ∀ e, 0 ≤ x.1 e} := by
        simpa only [Set.setOf_forall] using isClosed_iInter fun e : U =>
          isClosed_le continuous_const (show Continuous (fun x : (U → ℝ) × (W → ℝ) => x.1 e) by fun_prop)
      have h2 : IsClosed {x : (U → ℝ) × (W → ℝ) | ∑ e : U, x.1 e = D ^ 2} :=
        isClosed_eq (continuous_finset_sum _ fun e _ =>
          show Continuous (fun x : (U → ℝ) × (W → ℝ) => x.1 e) by fun_prop) continuous_const
      have h3 : IsClosed {x : (U → ℝ) × (W → ℝ) | ∀ d, 0 ≤ x.2 d} := by
        simpa only [Set.setOf_forall] using isClosed_iInter fun d : W =>
          isClosed_le continuous_const (show Continuous (fun x : (U → ℝ) × (W → ℝ) => x.2 d) by fun_prop)
      have h4 : IsClosed {x : (U → ℝ) × (W → ℝ) | ∑ d : W, x.2 d = 1} :=
        isClosed_eq (continuous_finset_sum _ fun d _ =>
          show Continuous (fun x : (U → ℝ) × (W → ℝ) => x.2 d) by fun_prop) continuous_const
      exact h1.inter (h2.inter (h3.inter h4))
    exact hB_compact.of_isClosed_subset hS_closed hS_sub
  have hS_ne : S.Nonempty := by
    obtain ⟨e0, he0⟩ := hU_ne
    obtain ⟨d0, hd0⟩ := hW_ne
    let x1 : U → ℝ := fun e => if e = ⟨e0, he0⟩ then D ^ 2 else 0
    let x2 : W → ℝ := fun d => if d = ⟨d0, hd0⟩ then 1 else 0
    refine ⟨(x1, x2), ?_, ?_, ?_, ?_⟩
    · intro e; dsimp only [x1]; split_ifs <;> linarith
    · dsimp only [x1]; simp
    · intro d; dsimp only [x2]; split_ifs <;> norm_num
    · dsimp only [x2]; simp
  let Φ : ((U → ℝ) × (W → ℝ)) → ℝ := fun x => ∑ p ∈ A, ‖F x p‖ ^ 2
  have hΦ_cont : Continuous Φ := by
    refine continuous_finset_sum _ fun p _ => ?_
    refine Continuous.pow (Continuous.norm ?_) 2
    dsimp only [F]
    refine Continuous.sub ?_ ?_
    · exact continuous_finset_sum _ fun e _ =>
        ((continuous_apply e).comp continuous_fst).smul continuous_const
    · exact continuous_finset_sum _ fun d _ =>
        ((continuous_apply d).comp continuous_snd).smul continuous_const
  obtain ⟨x0, hx0S, hx0_min⟩ := hS_compact.exists_isMinOn hS_ne hΦ_cont.continuousOn
  have hΦ0_nonneg : 0 ≤ Φ x0 := Finset.sum_nonneg fun p _ => sq_nonneg _
  have hΦ0_eq_zero : Φ x0 = 0 := by
    by_contra hne0
    have hΦ0_pos : 0 < Φ x0 := lt_of_le_of_ne hΦ0_nonneg (Ne.symm hne0)
    have hproj : ∀ x ∈ S, Φ x0 ≤ ∑ p ∈ A, ⟪F x0 p, F x p⟫_ℝ := by
      intro x hxS
      by_contra! hlt
      let B_val : ℝ := ∑ p ∈ A, ⟪F x0 p, F x p - F x0 p⟫_ℝ
      let A_val : ℝ := ∑ p ∈ A, ‖F x p - F x0 p‖ ^ 2
      have hB_neg : B_val < 0 := by
        have hrew : B_val = (∑ p ∈ A, ⟪F x0 p, F x p⟫_ℝ) - Φ x0 := by
          dsimp only [B_val, Φ]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [inner_sub_right, real_inner_self_eq_norm_sq]
        linarith
      have hA_nonneg : 0 ≤ A_val := Finset.sum_nonneg fun p _ => sq_nonneg _
      let t : ℝ := min 1 ((-B_val) / (A_val + 1))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_le_frac : t ≤ (-B_val) / (A_val + 1) := min_le_right _ _
      let xt : (U → ℝ) × (W → ℝ) :=
        (fun e => (1 - t) * x0.1 e + t * x.1 e, fun d => (1 - t) * x0.2 d + t * x.2 d)
      have hxt_mem : xt ∈ S := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro e; exact add_nonneg (mul_nonneg (by linarith) (hx0S.1 e)) (mul_nonneg ht_pos.le (hxS.1 e))
        · dsimp only [xt]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx0S.2.1, hxS.2.1]
          ring
        · intro d; exact add_nonneg (mul_nonneg (by linarith) (hx0S.2.2.1 d)) (mul_nonneg ht_pos.le (hxS.2.2.1 d))
        · dsimp only [xt]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx0S.2.2.2, hxS.2.2.2]
          ring
      have hF_lin : ∀ p, F xt p = F x0 p + t • (F x p - F x0 p) := by
        intro p
        dsimp only [F, xt]
        have hs1 : ∑ e : U, ((1 - t) * x0.1 e + t * x.1 e) • g e.1.1 e.1.2 p =
            (1 - t) • (∑ e : U, x0.1 e • g e.1.1 e.1.2 p) +
            t • (∑ e : U, x.1 e • g e.1.1 e.1.2 p) := by
          rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [add_smul, mul_smul, mul_smul]
        have hs2 : ∑ d : W, ((1 - t) * x0.2 d + t * x.2 d) • g d.1.1 d.1.2 p =
            (1 - t) • (∑ d : W, x0.2 d • g d.1.1 d.1.2 p) +
            t • (∑ d : W, x.2 d • g d.1.1 d.1.2 p) := by
          rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [add_smul, mul_smul, mul_smul]
        simp only [hs1, hs2, sub_smul, one_smul, smul_sub]
        abel
      have hΦ_exp : Φ xt = Φ x0 + 2 * t * B_val + t ^ 2 * A_val := by
        dsimp only [Φ, B_val, A_val]
        have hterm : ∀ p ∈ A, ‖F xt p‖ ^ 2 =
            ‖F x0 p‖ ^ 2 + 2 * t * ⟪F x0 p, F x p - F x0 p⟫_ℝ + t ^ 2 * ‖F x p - F x0 p‖ ^ 2 := by
          intro p _
          rw [hF_lin p, norm_add_sq_real, inner_smul_right, norm_smul,
            Real.norm_of_nonneg ht_pos.le, mul_pow]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
      have hmin_le : Φ x0 ≤ Φ xt := hx0_min hxt_mem
      have htA : t * A_val ≤ -B_val := by
        have h1 : t * (A_val + 1) ≤ -B_val := (le_div_iff₀ (by linarith)).mp ht_le_frac
        nlinarith
      nlinarith
    have hpair_bd : ∀ e : U, ∀ d : W,
        Φ x0 ≤ D ^ 2 * ⟪e.1.1 - e.1.2, F x0 e.1.1 - F x0 e.1.2⟫_ℝ -
          ⟪d.1.1 - d.1.2, F x0 d.1.1 - F x0 d.1.2⟫_ℝ := by
      intro e d
      let xed : (U → ℝ) × (W → ℝ) :=
        (fun e' => if e' = e then D ^ 2 else 0, fun d' => if d' = d then 1 else 0)
      have hxed_mem : xed ∈ S := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro e'; dsimp only [xed]; split_ifs <;> linarith
        · dsimp only [xed]; simp
        · intro d'; dsimp only [xed]; split_ifs <;> norm_num
        · dsimp only [xed]; simp
      have hp := hproj xed hxed_mem
      have hcomm : ∑ p ∈ A, ⟪F x0 p, F xed p⟫_ℝ = ∑ p ∈ A, ⟪F xed p, F x0 p⟫_ℝ :=
        Finset.sum_congr rfl fun p _ => real_inner_comm _ _
      rw [hcomm, hF_inner xed (F x0)] at hp
      have hs1 : ∑ e' : U, xed.1 e' * ⟪e'.1.1 - e'.1.2, F x0 e'.1.1 - F x0 e'.1.2⟫_ℝ =
          D ^ 2 * ⟪e.1.1 - e.1.2, F x0 e.1.1 - F x0 e.1.2⟫_ℝ := by
        dsimp only [xed]
        simp
      have hs2 : ∑ d' : W, xed.2 d' * ⟪d'.1.1 - d'.1.2, F x0 d'.1.1 - F x0 d'.1.2⟫_ℝ =
          ⟪d.1.1 - d.1.2, F x0 d.1.1 - F x0 d.1.2⟫_ℝ := by
        dsimp only [xed]
        simp
      rw [hs1, hs2] at hp
      exact hp
    let valU : ℝ² × ℝ² → ℝ := fun z => ⟪z.1 - z.2, F x0 z.1 - F x0 z.2⟫_ℝ
    obtain ⟨e_min, he_min, hminU⟩ := Finset.exists_min_image U valU hU_ne
    let m : ℝ := valU e_min
    let v : ℝ² → ℝ² := fun p => F x0 p - m • p
    have hv_unit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ := by
      intro p hp q hq hpq
      have hmem : (p, q) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩
      have hle : m ≤ valU (p, q) := hminU (p, q) hmem
      have hdiff : v p - v q = (F x0 p - F x0 q) - m • (p - q) := by
        dsimp only [v]; rw [smul_sub]; abel
      rw [hdiff, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, ← dist_eq_norm, hpq]
      change m ≤ ⟪p - q, F x0 p - F x0 q⟫_ℝ at hle
      nlinarith
    obtain ⟨p, hp, q, hq, hpu, hqw, hpqD, hge⟩ := hprimal v hv_unit
    have hd_mem : (p, q) ∈ W :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpqD, hpu, hqw⟩
    have hbd := hpair_bd ⟨e_min, he_min⟩ ⟨(p, q), hd_mem⟩
    have hdiff : v p - v q = (F x0 p - F x0 q) - m • (p - q) := by
      dsimp only [v]; rw [smul_sub]; abel
    rw [hdiff, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      ← dist_eq_norm, hpqD] at hge
    change Φ x0 ≤ D ^ 2 * m - ⟪p - q, F x0 p - F x0 q⟫_ℝ at hbd
    linarith
  have hF0_zero : ∀ p ∈ A, F x0 p = 0 := by
    intro p hp
    have hsq0 : ‖F x0 p‖ ^ 2 = 0 := by
      have hle := Finset.single_le_sum (f := fun q => ‖F x0 q‖ ^ 2)
        (fun q _ => sq_nonneg _) hp
      have hge : 0 ≤ ‖F x0 p‖ ^ 2 := sq_nonneg _
      change ∑ q ∈ A, ‖F x0 q‖ ^ 2 = 0 at hΦ0_eq_zero
      linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  let ω : ℝ² → ℝ² → ℝ := fun p q =>
    ((if h : (p, q) ∈ U then x0.1 ⟨(p, q), h⟩ else 0) +
     (if h : (q, p) ∈ U then x0.1 ⟨(q, p), h⟩ else 0)) / 2
  let lam : ℝ² → ℝ² → ℝ := fun p q =>
    ((if h : (p, q) ∈ W then x0.2 ⟨(p, q), h⟩ else 0) +
     (if h : (q, p) ∈ W then x0.2 ⟨(q, p), h⟩ else 0)) / 2
  have hω_nonneg_symm : ∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p := by
    intro p q
    refine ⟨?_, ?_⟩
    · dsimp only [ω]
      have h1 : 0 ≤ if h : (p, q) ∈ U then x0.1 ⟨(p, q), h⟩ else 0 := by
        split_ifs with h
        · exact hx0S.1 ⟨(p, q), h⟩
        · exact le_rfl
      have h2 : 0 ≤ if h : (q, p) ∈ U then x0.1 ⟨(q, p), h⟩ else 0 := by
        split_ifs with h
        · exact hx0S.1 ⟨(q, p), h⟩
        · exact le_rfl
      linarith
    · dsimp only [ω]; ring
  have hlam_nonneg_symm : ∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p := by
    intro p q
    refine ⟨?_, ?_⟩
    · dsimp only [lam]
      have h1 : 0 ≤ if h : (p, q) ∈ W then x0.2 ⟨(p, q), h⟩ else 0 := by
        split_ifs with h
        · exact hx0S.2.2.1 ⟨(p, q), h⟩
        · exact le_rfl
      have h2 : 0 ≤ if h : (q, p) ∈ W then x0.2 ⟨(q, p), h⟩ else 0 := by
        split_ifs with h
        · exact hx0S.2.2.1 ⟨(q, p), h⟩
        · exact le_rfl
      linarith
    · dsimp only [lam]; ring
  have hω_supp : ∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1 := by
    intro p _ q _ hne
    by_contra hne1
    have hnot1 : (p, q) ∉ U := fun h => hne1 (Finset.mem_filter.mp h).2
    have hnot2 : (q, p) ∉ U := fun h => hne1 (by rw [dist_comm]; exact (Finset.mem_filter.mp h).2)
    apply hne
    simp [ω, hnot1, hnot2]
  have hlam_supp : ∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 →
      dist p q = D ∧ (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1) := by
    intro p _ q _ hne
    by_cases h1 : (p, q) ∈ W
    · exact (Finset.mem_filter.mp h1).2
    · by_cases h2 : (q, p) ∈ W
      · obtain ⟨hqpD, hqu, hpw⟩ := (Finset.mem_filter.mp h2).2
        exact ⟨by rw [dist_comm]; exact hqpD, hpw, hqu⟩
      · exfalso; apply hne; simp [lam, h1, h2]
  have hsum_dir : ∀ (T : Finset (ℝ² × ℝ²)) (hT : T ⊆ A ×ˢ A) (f : T → ℝ),
      ∑ p ∈ A, ∑ q ∈ A, (if h : (p, q) ∈ T then f ⟨(p, q), h⟩ else 0) = ∑ e : T, f e := by
    intro T hT f
    rw [← Finset.sum_product']
    have hsub : ∑ z ∈ A ×ˢ A, (if h : z ∈ T then f ⟨z, h⟩ else 0) =
        ∑ z ∈ T, (if h : z ∈ T then f ⟨z, h⟩ else 0) := by
      refine (Finset.sum_subset hT ?_).symm
      intro z _ hzT
      simp [hzT]
    change (∑ z ∈ A ×ˢ A, if h : z ∈ T then f ⟨z, h⟩ else 0) = ∑ e : T, f e
    rw [hsub, ← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [e.2]
  have hsum_rev : ∀ (T : Finset (ℝ² × ℝ²)) (hT : T ⊆ A ×ˢ A) (f : T → ℝ),
      ∑ p ∈ A, ∑ q ∈ A, (if h : (q, p) ∈ T then f ⟨(q, p), h⟩ else 0) = ∑ e : T, f e := by
    intro T hT f
    rw [Finset.sum_comm]
    exact hsum_dir T hT f
  have hlam_sum : ∑ p ∈ A, ∑ q ∈ A, lam p q = 1 := by
    dsimp only [lam]
    have hdiv : ∀ p ∈ A, ∑ q ∈ A,
        ((if h : (p, q) ∈ W then x0.2 ⟨(p, q), h⟩ else 0) +
         (if h : (q, p) ∈ W then x0.2 ⟨(q, p), h⟩ else 0)) / 2 =
        ((∑ q ∈ A, (if h : (p, q) ∈ W then x0.2 ⟨(p, q), h⟩ else 0)) +
         (∑ q ∈ A, (if h : (q, p) ∈ W then x0.2 ⟨(q, p), h⟩ else 0))) / 2 := by
      intro p _; rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl hdiv, ← Finset.sum_div, Finset.sum_add_distrib,
      hsum_dir W (Finset.filter_subset _ _) x0.2,
      hsum_rev W (Finset.filter_subset _ _) x0.2, hx0S.2.2.2]
    norm_num
  have hω_sum : ∑ p ∈ A, ∑ q ∈ A, ω p q = D ^ 2 := by
    dsimp only [ω]
    have hdiv : ∀ p ∈ A, ∑ q ∈ A,
        ((if h : (p, q) ∈ U then x0.1 ⟨(p, q), h⟩ else 0) +
         (if h : (q, p) ∈ U then x0.1 ⟨(q, p), h⟩ else 0)) / 2 =
        ((∑ q ∈ A, (if h : (p, q) ∈ U then x0.1 ⟨(p, q), h⟩ else 0)) +
         (∑ q ∈ A, (if h : (q, p) ∈ U then x0.1 ⟨(q, p), h⟩ else 0))) / 2 := by
      intro p _; rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl hdiv, ← Finset.sum_div, Finset.sum_add_distrib,
      hsum_dir U (Finset.filter_subset _ _) x0.1,
      hsum_rev U (Finset.filter_subset _ _) x0.1, hx0S.2.1]
    ring
  have hvec_id : ∀ (T : Finset (ℝ² × ℝ²)) (hT : T ⊆ A ×ˢ A) (f : T → ℝ) (p : ℝ²), p ∈ A →
      ∑ q ∈ A, (((if h : (p, q) ∈ T then f ⟨(p, q), h⟩ else 0) +
        (if h : (q, p) ∈ T then f ⟨(q, p), h⟩ else 0)) / 2) • (p - q) =
      ((1 : ℝ) / 2) • ∑ e : T, f e • g e.1.1 e.1.2 p := by
    intro T hT f p hp
    have hsplit : ∀ q ∈ A,
        (((if h : (p, q) ∈ T then f ⟨(p, q), h⟩ else 0) +
          (if h : (q, p) ∈ T then f ⟨(q, p), h⟩ else 0)) / 2) • (p - q) =
        ((1 : ℝ) / 2) • ((if h : (p, q) ∈ T then f ⟨(p, q), h⟩ else 0) • (p - q) +
          (if h : (q, p) ∈ T then f ⟨(q, p), h⟩ else 0) • (p - q)) := by
      intro q _
      rw [div_eq_mul_inv, mul_comm, mul_smul, add_smul]
      congr 1; ring
    rw [Finset.sum_congr rfl hsplit, ← Finset.smul_sum, Finset.sum_add_distrib]
    congr 1
    have h1 : ∑ q ∈ A, (if h : (p, q) ∈ T then f ⟨(p, q), h⟩ else 0) • (p - q) =
        ∑ e : T, f e • (if e.1.1 = p then e.1.1 - e.1.2 else 0) := by
      have hlhs : ∑ q ∈ A, (if h : (p, q) ∈ T then f ⟨(p, q), h⟩ else 0) • (p - q) =
          ∑ x ∈ A, ∑ q ∈ A,
            if x = p then (if h : (x, q) ∈ T then f ⟨(x, q), h⟩ • (x - q) else 0) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_ite_eq' A p, if_pos hp]
        split_ifs <;> simp
      rw [hlhs, ← Finset.sum_product']
      have hsub : ∑ z ∈ A ×ˢ A,
            (if z.1 = p then (if h : z ∈ T then f ⟨z, h⟩ • (z.1 - z.2) else 0) else 0) =
          ∑ z ∈ T,
            (if z.1 = p then (if h : z ∈ T then f ⟨z, h⟩ • (z.1 - z.2) else 0) else 0) := by
        refine (Finset.sum_subset hT ?_).symm
        intro z _ hzT
        simp [hzT]
      rw [hsub, ← Finset.sum_coe_sort T]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : e.1.1 = p <;> simp [h, e.2]
    have h2 : ∑ q ∈ A, (if h : (q, p) ∈ T then f ⟨(q, p), h⟩ else 0) • (p - q) =
        ∑ e : T, f e • (if e.1.2 = p then e.1.2 - e.1.1 else 0) := by
      have hlhs : ∑ q ∈ A, (if h : (q, p) ∈ T then f ⟨(q, p), h⟩ else 0) • (p - q) =
          ∑ q ∈ A, ∑ y ∈ A,
            if y = p then (if h : (q, y) ∈ T then f ⟨(q, y), h⟩ • (y - q) else 0) else 0 := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_ite_eq' A p, if_pos hp]
        split_ifs <;> simp
      rw [hlhs, ← Finset.sum_product']
      have hsub : ∑ z ∈ A ×ˢ A,
            (if z.2 = p then (if h : z ∈ T then f ⟨z, h⟩ • (z.2 - z.1) else 0) else 0) =
          ∑ z ∈ T,
            (if z.2 = p then (if h : z ∈ T then f ⟨z, h⟩ • (z.2 - z.1) else 0) else 0) := by
        refine (Finset.sum_subset hT ?_).symm
        intro z _ hzT
        simp [hzT]
      rw [hsub, ← Finset.sum_coe_sort T]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : e.1.2 = p <;> simp [h, e.2]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [g]
    rw [smul_add]
  have hequil : ∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q) := by
    intro p hp
    dsimp only [ω, lam]
    rw [hvec_id U (Finset.filter_subset _ _) x0.1 p hp,
      hvec_id W (Finset.filter_subset _ _) x0.2 p hp]
    have h0 := hF0_zero p hp
    dsimp only [F] at h0
    have heq : ∑ e : U, x0.1 e • g e.1.1 e.1.2 p = ∑ d : W, x0.2 d • g d.1.1 d.1.2 p :=
      sub_eq_zero.mp h0
    rw [heq]
  exact ⟨ω, lam, hω_nonneg_symm, hω_supp, hlam_nonneg_symm, hlam_supp, hlam_sum, hω_sum, hequil⟩

/- ### Part 4: Reduction hypotheses H1, H2, H3 and main theorem -/

/-- Diametral vertex near-degree bound: in any 1-separated planar point set of diameter `> 1`,
every diametral vertex has at most `4` near-neighbors at distance `< 2 / sqrt(3)`. -/
def H1 : Prop :=
  ∀ A : Finset ℝ², (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
    1 < diam (A : Set ℝ²) →
    ∀ p ∈ A, (∃ q ∈ A, dist p q = diam (A : Set ℝ²)) →
      ((A.erase p).filter (fun r => dist p r < 2 / Real.sqrt 3)).card ≤ 4

/-- Quantitative linear radial-slack stability of Fejes Toth truncated Voronoi cells. -/
def H2 : Prop :=
  ∀ A : Finset ℝ², (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
    ∀ p ∈ A, Real.sqrt 3 / 2 +
      (1 / 12 : ℝ) * ∑ q ∈ (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3), (dist p q - 1) ≤
        (volume (Metric.ball p (1 / Real.sqrt 3) ∩
          ⋂ q ∈ A.erase p, {x : ℝ² | dist x p < dist x q})).toReal

/-- Fully upgraded sparse sub-Thue jamming core (`|E_1^{ord}| < 3n`) matching all invariants of the
upgraded quadrangulated core `R3.H3.R1.H2.R2.H2.R1.H2`. -/
def H3 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    let D0 := Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ))
    let E := Real.pi / Real.sqrt 3 * D0 + Real.pi / 3
    let C := E / (Real.pi / 18 - Real.sqrt 3 / 12)
    ∀ A : Finset ℝ², A.card = n →
      let D := diam (A : Set ℝ²)
      let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
      let E1 := (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → (∃ p ∈ A, ∃ q ∈ A, dist p q = 1) →
      D0 - 2 / Real.sqrt 3 ≤ D → D < D0 →
      ((n : ℝ) - C ≤ ((A.filter (fun p => 6 ≤ ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card : ℝ)) →
      ((V.card : ℝ) ≤ C) → ((A ×ˢ A).filter (fun z => dist z.1 z.2 = D)).card ≤ 2 * V.card →
      (∑ p ∈ A, ∑ q ∈ (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3), (dist p q - 1) ≤ 12 * E) →
      (∀ p ∈ V, (A.filter (fun u => dist p u = 1)).card ≤ 3) →
      (∃ ω lam : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p) ∧
        (∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1) ∧
        (∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p) ∧
        (∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → dist p q = D ∧ (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1)) ∧
        (∑ p ∈ A, ∑ q ∈ A, lam p q = 1) ∧ (∑ p ∈ A, ∑ q ∈ A, ω p q = D ^ 2) ∧
        (∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q))) →
      (∀ v a : ℝ² → ℝ²,
        (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 < ⟪p - q, v p - v q⟫_ℝ ∨
          (⟪p - q, v p - v q⟫_ℝ = 0 ∧ 0 < ‖v p - v q‖ ^ 2 + ⟪p - q, a p - a q⟫_ℝ)) →
        ∃ p ∈ A, ∃ q ∈ A, (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1) ∧ dist p q = D ∧
          (0 < ⟪p - q, v p - v q⟫_ℝ ∨ (⟪p - q, v p - v q⟫_ℝ = 0 ∧ 0 ≤ ‖v p - v q‖ ^ 2 + ⟪p - q, a p - a q⟫_ℝ))) →
      (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
      E1.card < 3 * n →
      ∃ B : Finset ℝ², B.card = n ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D

theorem main : H1 → H2 → H3 → OMA.R_Erdos99_erdos_99_R3_H2_R1.H2 := by
  intro h1 h2 h3
  filter_upwards [(eventually_ge_atTop 10).and h3] with n ⟨hn10, hn_h3⟩
  intro A hcard hsep hex1 hd_lb hd_ub hlow_bd _hdeg5 _hplanar _hhp hfarkas_core htri hsparse
  classical
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  let D0 : ℝ := Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ))
  let E : ℝ := Real.pi / Real.sqrt 3 * D0 + Real.pi / 3
  let δcap : ℝ := Real.pi / 18 - Real.sqrt 3 / 12
  have hδcap_pos : 0 < δcap := by
    have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hs3_lt : Real.sqrt 3 < 174 / 100 := by
      have : (174 / 100 : ℝ) ^ 2 > 3 := by norm_num
      nlinarith
    dsimp only [δcap]; linarith
  have hD_gt1 : 1 < diam (A : Set ℝ²) := by
    have hs3_gt : (173 : ℝ) / 100 < Real.sqrt 3 := by
      have : ((173 : ℝ) / 100) ^ 2 < 3 := by norm_num
      nlinarith
    have hpi_lt : Real.pi < 3.15 := lt_trans Real.pi_lt_d4 (by norm_num)
    have hn_ge : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
    have hrad : (3 : ℝ) ^ 2 < 2 * Real.sqrt 3 / Real.pi * (n : ℝ) := by
      have hfrac : (1 : ℝ) < 2 * Real.sqrt 3 / Real.pi := by
        rw [one_lt_div hpi_pos]; linarith
      nlinarith
    have hD0_gt3 : (3 : ℝ) < D0 := by
      have h := Real.sqrt_lt_sqrt (by norm_num) hrad
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] at h
    have h2s3_lt : 2 / Real.sqrt 3 < 2 / ((173 : ℝ) / 100) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hs3_gt
    linarith
  have hD_pos : 0 < diam (A : Set ℝ²) := lt_trans zero_lt_one hD_gt1
  have hAne : A.Nonempty := by
    obtain ⟨p0, hp0, _⟩ := hex1
    exact ⟨p0, hp0⟩
  by_cases hbetter : ∃ B : Finset ℝ², B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < diam (A : Set ℝ²)
  · exact hbetter
  · have hmin : ∀ B : Finset ℝ², B.card = A.card →
        (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) → diam (A : Set ℝ²) ≤ diam (B : Set ℝ²) := by
      intro B hBc hBsep
      by_contra! hlt
      exact hbetter ⟨B, hBc.trans hcard, hBsep, hlt⟩
    let lowSet : Finset ℝ² :=
      A.filter (fun p => ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card ≤ 5)
    let highSet : Finset ℝ² :=
      A.filter (fun p => 6 ≤ ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)
    have hpart_card : highSet.card + lowSet.card = n := by
      have hdisj : Disjoint highSet lowSet := by
        rw [Finset.disjoint_left]
        intro p hpH hpL
        have h6 := (Finset.mem_filter.mp hpH).2
        have h5 := (Finset.mem_filter.mp hpL).2
        omega
      have hunion : highSet ∪ lowSet = A := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, highSet, lowSet]
        constructor
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
        · intro hp
          by_cases h6 : 6 ≤ ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card
          · exact Or.inl ⟨hp, h6⟩
          · exact Or.inr ⟨hp, by omega⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard]
    have hlow_div : (lowSet.card : ℝ) ≤ E / δcap :=
      (le_div_iff₀ hδcap_pos).mpr hlow_bd
    have hhigh_lb : (n : ℝ) - E / δcap ≤ (highSet.card : ℝ) := by
      have hsum : (highSet.card : ℝ) + (lowSet.card : ℝ) = (n : ℝ) := by
        exact_mod_cast hpart_card
      linarith
    let diamSet : Finset ℝ² := A.filter (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²))
    have hdiam_count : (diamSet.card : ℝ) ≤ E / δcap := by
      have hdisj : Disjoint diamSet highSet := by
        rw [Finset.disjoint_left]
        intro p hpD hpH
        obtain ⟨hpA, hd⟩ := Finset.mem_filter.mp hpD
        have hle4 := h1 A hsep hD_gt1 p hpA hd
        have hge6 := (Finset.mem_filter.mp hpH).2
        omega
      have hsub : diamSet ∪ highSet ⊆ A :=
        Finset.union_subset (Finset.filter_subset _ A) (Finset.filter_subset _ A)
      have hcard_le : diamSet.card + highSet.card ≤ n := by
        rw [← Finset.card_union_of_disjoint hdisj, ← hcard]
        exact Finset.card_le_card hsub
      have hcard_real : (diamSet.card : ℝ) + (highSet.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hcard_le
      linarith
    have hhp_tight := diam_pairs_le_two_diam_vertices A hD_pos
    have hstretch : ∑ p ∈ A, ∑ q ∈ (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3),
        (dist p q - 1) ≤ 12 * E := by
      have hvor_sum := (OMA.R_Erdos99_erdos_99_R3.voronoi_packing_bounds A hAne hsep).1
      have hsum_lb : ∑ p ∈ A, (Real.sqrt 3 / 2 +
          (1 / 12 : ℝ) * ∑ q ∈ (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3), (dist p q - 1)) ≤
          ∑ p ∈ A, (volume (Metric.ball p (1 / Real.sqrt 3) ∩
            ⋂ q ∈ A.erase p, {x : ℝ² | dist x p < dist x q})).toReal :=
        Finset.sum_le_sum fun p hp => h2 A hsep p hp
      have hsum_split : ∑ p ∈ A, (Real.sqrt 3 / 2 +
          (1 / 12 : ℝ) * ∑ q ∈ (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3), (dist p q - 1)) =
          (n : ℝ) * (Real.sqrt 3 / 2) +
          (1 / 12 : ℝ) * ∑ p ∈ A, ∑ q ∈ (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3), (dist p q - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
      have hD0_sq : D0 ^ 2 = 2 * Real.sqrt 3 / Real.pi * (n : ℝ) := Real.sq_sqrt (by positivity)
      have hpi_D0_sq : Real.pi / 4 * D0 ^ 2 = (n : ℝ) * (Real.sqrt 3 / 2) := by
        rw [hD0_sq]; field_simp [hpi_pos.ne']; ring
      have hupper : Real.pi / 4 * (diam (A : Set ℝ²) + 2 / Real.sqrt 3) ^ 2 ≤
          (n : ℝ) * (Real.sqrt 3 / 2) + E := by
        have hsq_le : (diam (A : Set ℝ²) + 2 / Real.sqrt 3) ^ 2 ≤ (D0 + 2 / Real.sqrt 3) ^ 2 := by
          have hnn1 : 0 ≤ diam (A : Set ℝ²) + 2 / Real.sqrt 3 := by positivity
          nlinarith [hd_ub]
        have hmul := mul_le_mul_of_nonneg_left hsq_le (show (0 : ℝ) ≤ Real.pi / 4 by positivity)
        have hexp : Real.pi / 4 * (D0 + 2 / Real.sqrt 3) ^ 2 =
            Real.pi / 4 * D0 ^ 2 + (Real.pi / Real.sqrt 3 * D0 + Real.pi / 3) := by
          have hsq3 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
            rw [div_pow, hs3_sq]; norm_num
          calc Real.pi / 4 * (D0 + 2 / Real.sqrt 3) ^ 2
              = Real.pi / 4 * D0 ^ 2 + Real.pi / 4 * (4 / Real.sqrt 3 * D0) +
                  Real.pi / 4 * (2 / Real.sqrt 3) ^ 2 := by ring
            _ = Real.pi / 4 * D0 ^ 2 + (Real.pi / Real.sqrt 3 * D0 + Real.pi / 3) := by
                rw [hsq3]; ring
        rw [hexp, hpi_D0_sq] at hmul
        exact hmul
      linarith
    have hdiam_deg3 : ∀ p ∈ diamSet, (A.filter (fun u => dist p u = 1)).card ≤ 3 := fun p hp =>
      diam_vertex_unit_degree_le_three A hsep htri hD_gt1 p
        (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    have hstress := farkas_equilibrium_stress A hD_gt1 hfarkas_core
    have hrigid2 := global_second_order_rigidity_core A hsep hD_pos hmin
    exact hn_h3 A hcard hsep hex1 hd_lb hd_ub hhigh_lb hdiam_count hhp_tight hstretch
      hdiam_deg3 hstress hrigid2 htri hsparse

end OMA.R_Erdos99_erdos_99_R3_H2_R1_H2_R2
