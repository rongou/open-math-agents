import OMAStatements.S_mo_195070

open InnerProductSpace

namespace OMA.S_mo_195070

lemma mem_closedBall_midpoint_iff_inner_le_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x p q : E) :
    x ∈ Metric.closedBall (midpoint ℝ p q) (dist p q / 2) ↔ ⟪x - p, x - q⟫_ℝ ≤ 0 := by
  have hmid : midpoint ℝ p q = (2⁻¹ : ℝ) • (p + q) := by
    rw [midpoint_eq_smul_add]
    norm_num
  have key : ∀ a b : E, 4 * ‖(2⁻¹ : ℝ) • (a + b)‖ ^ 2 - ‖b - a‖ ^ 2 = 4 * ⟪a, b⟫_ℝ := by
    intro a b
    have hnorm1 : ‖(2⁻¹ : ℝ) • (a + b)‖ ^ 2 = (2⁻¹ : ℝ) ^ 2 * ‖a + b‖ ^ 2 := by
      rw [norm_smul, mul_pow]
      simp
    rw [hnorm1, norm_add_sq_real, norm_sub_sq_real]
    rw [real_inner_comm b a]
    ring
  have h4 : 4 * dist x (midpoint ℝ p q) ^ 2 - dist p q ^ 2 = 4 * ⟪x - p, x - q⟫_ℝ := by
    have ha : x - midpoint ℝ p q = (2⁻¹ : ℝ) • ((x - p) + (x - q)) := by
      rw [hmid]
      module
    have hpq : p - q = (x - q) - (x - p) := by
      module
    rw [dist_eq_norm, dist_eq_norm, ha, hpq]
    exact key (x - p) (x - q)
  rw [Metric.mem_closedBall]
  have hdx : 0 ≤ dist x (midpoint ℝ p q) := dist_nonneg
  have hdpq : 0 ≤ dist p q := dist_nonneg
  have hr : 0 ≤ dist p q / 2 := by positivity
  constructor
  · intro hle
    have hsq : dist x (midpoint ℝ p q) ^ 2 ≤ (dist p q / 2) ^ 2 :=
      (sq_le_sq₀ hdx hr).2 hle
    nlinarith [h4]
  · intro hinner
    have hsq : dist x (midpoint ℝ p q) ^ 2 ≤ (dist p q / 2) ^ 2 := by
      nlinarith [h4]
    exact (sq_le_sq₀ hdx hr).1 hsq

lemma diameterDiskCount_symm (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (p q : EuclideanSpace ℝ (Fin 2)) :
    diameterDiskCount S p q = diameterDiskCount S q p := by
  classical
  unfold diameterDiskCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro x hx
  rw [midpoint_comm, dist_comm]

lemma tendsto_nhdsWithin_zero {f : ℝ → ℝ} (hf : Continuous f) :
    Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0)) :=
  hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

lemma eventually_forall_fintype {α : Type*} [Fintype α] {β : Type*} {l : Filter β} {p : α → β → Prop}
    (hp : ∀ a, ∀ᶠ x in l, p a x) : ∀ᶠ x in l, ∀ a, p a x := by
  have h := (Finset.eventually_all (Finset.univ : Finset α)).2 (fun a _ => hp a)
  simpa using h


lemma weighted_sum_inner_self_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : Finset E) (x : E) (w : E → ℝ)
    (hw : ∀ y ∈ t, 0 ≤ w y) (hxt : x ∉ t)
    (hpair : ∀ y ∈ t, ∀ z ∈ t, y ≠ z → 0 < ⟪x - y, x - z⟫_ℝ)
    (hexists : ∃ y ∈ t, 0 < w y) :
    0 < ⟪∑ y ∈ t, w y • (y - x), ∑ y ∈ t, w y • (y - x)⟫_ℝ := by
  have hexpand : ⟪∑ y ∈ t, w y • (y - x), ∑ z ∈ t, w z • (z - x)⟫_ℝ =
      ∑ y ∈ t, ∑ z ∈ t, (w y * w z) * ⟪y - x, z - x⟫_ℝ := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro y hy
    rw [real_inner_smul_left, inner_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    rw [real_inner_smul_right]
    ring
  have hterm_nonneg : ∀ y ∈ t, ∀ z ∈ t, 0 ≤ (w y * w z) * ⟪y - x, z - x⟫_ℝ := by
    intro y hy z hz
    by_cases hyz : y = z
    · subst z
      exact mul_nonneg (mul_nonneg (hw y hy) (hw y hy)) real_inner_self_nonneg
    · have hpairpos := hpair y hy z hz hyz
      have hinner : ⟪y - x, z - x⟫_ℝ = ⟪x - y, x - z⟫_ℝ := by
        rw [← neg_sub x y, ← neg_sub x z, inner_neg_neg]
      rw [hinner]
      exact mul_nonneg (mul_nonneg (hw y hy) (hw z hz)) (le_of_lt hpairpos)
  rw [hexpand]
  apply Finset.sum_pos'
  · intro y hy
    exact Finset.sum_nonneg (fun z hz => hterm_nonneg y hy z hz)
  · obtain ⟨y0, hy0t, hy0pos⟩ := hexists
    refine ⟨y0, hy0t, ?_⟩
    apply Finset.sum_pos'
    · intro z hz
      exact hterm_nonneg y0 hy0t z hz
    · refine ⟨y0, hy0t, ?_⟩
      have hy0x : y0 ≠ x := by
        intro h
        apply hxt
        rwa [← h]
      have hnorm : 0 < ‖y0 - x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy0x))
      have hinner : ⟪y0 - x, y0 - x⟫_ℝ = ‖y0 - x‖ ^ 2 := real_inner_self_eq_norm_sq _
      rw [hinner]
      exact mul_pos (mul_pos hy0pos hy0pos) hnorm

lemma affineIndependent_card_le_three (t : Finset (EuclideanSpace ℝ (Fin 2)))
    (hai : AffineIndependent ℝ ((↑) : t → EuclideanSpace ℝ (Fin 2))) : t.card ≤ 3 := by
  have h := hai.card_le_finrank_succ
  have hle := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → EuclideanSpace ℝ (Fin 2))))
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  rw [Fintype.card_coe] at h
  omega

lemma affineIndependent_no_relation (t : Finset (EuclideanSpace ℝ (Fin 2)))
    (hai : AffineIndependent ℝ ((↑) : t → EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hgsum : ∑ y ∈ t, g y = 0)
    (hgcombo : ∑ y ∈ t, g y • y = 0) : ∀ y ∈ t, g y = 0 := by
  intro y hy
  let w : t → ℝ := fun i => g i
  have hwsum : ∑ i : t, w i = 0 := by
    simpa [w, Finset.sum_attach] using hgsum
  have hweighted : (Finset.univ : Finset t).weightedVSub ((↑) : t → EuclideanSpace ℝ (Fin 2)) w = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hwsum (0 : EuclideanSpace ℝ (Fin 2)),
      Finset.weightedVSubOfPoint_apply]
    have hgcombo' : ∑ i : t, g i • (i : EuclideanSpace ℝ (Fin 2)) = 0 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach t (fun y => g y • y)]
      exact hgcombo
    simpa [w, vsub_eq_sub] using hgcombo'
  exact hai Finset.univ w hwsum hweighted ⟨y, hy⟩ (Finset.mem_univ _)

lemma sum_triple {α M : Type*} [DecidableEq α] [AddCommMonoid M] {t : Finset α} {a b r : α}
    (ht : t = {a, b, r}) (hab : a ≠ b) (har : a ≠ r) (hbr : b ≠ r) (F : α → M) :
    ∑ y ∈ t, F y = F a + (F b + F r) := by
  have ha_not : a ∉ ({b, r} : Finset α) := by
    simp [hab, har]
  rw [ht, Finset.sum_insert ha_not, Finset.sum_pair hbr]

lemma inner_midpoint_self_of_norm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U V : E) (h : ‖U‖ = ‖V‖) :
    ⟪U, (2⁻¹ : ℝ) • (U + V)⟫_ℝ = ‖(2⁻¹ : ℝ) • (U + V)‖ ^ 2 := by
  have hsub : U - (2⁻¹ : ℝ) • (U + V) = (2⁻¹ : ℝ) • (U - V) := by
    module
  have hdiff : ⟪U, (2⁻¹ : ℝ) • (U + V)⟫_ℝ - ‖(2⁻¹ : ℝ) • (U + V)‖ ^ 2 =
      ⟪U - (2⁻¹ : ℝ) • (U + V), (2⁻¹ : ℝ) • (U + V)⟫_ℝ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
  have hexpand : ⟪U - V, U + V⟫_ℝ = ‖U‖ ^ 2 - ‖V‖ ^ 2 := by
    rw [inner_sub_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm V U]
    ring
  have hdot : ⟪(2⁻¹ : ℝ) • (U - V), (2⁻¹ : ℝ) • (U + V)⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, hexpand, h, sub_self, mul_zero, mul_zero]
  have hzero : ⟪U - (2⁻¹ : ℝ) • (U + V), (2⁻¹ : ℝ) • (U + V)⟫_ℝ = 0 := by
    rw [hsub]
    exact hdot
  exact sub_eq_zero.mp (hdiff.trans hzero)

lemma covering_triple_outside (t : Finset (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (htcard : t.card = 3) (hAI : AffineIndependent ℝ ((↑) : t → EuclideanSpace ℝ (Fin 2)))
    (hbdry : ∀ y ∈ t, dist y c = R)
    (hcHull : c ∈ convexHull ℝ (↑t : Set (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) (hxR : dist x c ≤ R)
    (hxhull : x ∉ convexHull ℝ (↑t : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ p ∈ t, ∃ q ∈ t, p ≠ q ∧ ⟪x - p, x - q⟫_ℝ ≤ 0 := by
  classical
  have hxnt : x ∉ t := fun h => hxhull (subset_convexHull ℝ _ (Finset.mem_coe.mpr h))
  -- Nontrivial affine relation among x and the triple.
  have hcard_insert : (insert x t).card = 4 := by
    rw [Finset.card_insert_of_notMem hxnt, htcard]
  have hnotAI : ¬ AffineIndependent ℝ ((↑) : ↥(insert x t) → EuclideanSpace ℝ (Fin 2)) := by
    intro h
    have := affineIndependent_card_le_three _ h
    omega
  obtain ⟨f, hfcombo, hfsum, hftriv⟩ := exists_nontrivial_relation_sum_zero_of_not_affine_ind hnotAI
  have hfx : f x ≠ 0 := by
    intro hfx0
    have hfsum_t : ∑ y ∈ t, f y = 0 := by
      have h := hfsum
      rw [Finset.sum_insert hxnt] at h
      simpa [hfx0] using h
    have hfcombo_t : ∑ y ∈ t, f y • y = 0 := by
      have h := hfcombo
      rw [Finset.sum_insert hxnt] at h
      simpa [hfx0] using h
    have hall := affineIndependent_no_relation t hAI f hfsum_t hfcombo_t
    obtain ⟨y0, hy0, hy0ne⟩ := hftriv
    rcases Finset.mem_insert.mp hy0 with hy0x | hy0t
    · subst y0
      exact hy0ne hfx0
    · exact hy0ne (hall y0 hy0t)
  -- Normalize the relation to weights expressing x as an affine combination of t.
  set w : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => - f y / f x with hwdef
  have hfsum' : f x + ∑ y ∈ t, f y = 0 := by
    have h := hfsum
    rwa [Finset.sum_insert hxnt] at h
  have hsumf : ∑ y ∈ t, f y = - f x := eq_neg_of_add_eq_zero_right hfsum'
  have hwsum : ∑ y ∈ t, w y = 1 := by
    have h1 : ∑ y ∈ t, w y = (∑ y ∈ t, - f y) / f x := by
      rw [Finset.sum_div]
    rw [h1, Finset.sum_neg_distrib, hsumf, neg_neg, div_self hfx]
  have hfcombo' : f x • x + ∑ y ∈ t, f y • y = 0 := by
    have h := hfcombo
    rwa [Finset.sum_insert hxnt] at h
  have hcombof : ∑ y ∈ t, f y • y = - (f x • x) := eq_neg_of_add_eq_zero_right hfcombo'
  have h2 : ∑ y ∈ t, (- f y) • y = f x • x := by
    have h3 : ∑ y ∈ t, (- f y) • y = - ∑ y ∈ t, f y • y := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro y hy
      rw [neg_smul]
    rw [h3, hcombof, neg_neg]
  have hwx : ∑ y ∈ t, w y • y = x := by
    calc
      ∑ y ∈ t, w y • y = ∑ y ∈ t, ((f x)⁻¹ * (- f y)) • y := by
        apply Finset.sum_congr rfl
        intro y hy
        have hwy : w y = (f x)⁻¹ * (- f y) := by
          simp [hwdef, div_eq_mul_inv, mul_comm]
        rw [hwy]
      _ = ∑ y ∈ t, (f x)⁻¹ • ((- f y) • y) := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [smul_smul]
      _ = (f x)⁻¹ • ∑ y ∈ t, (- f y) • y := by
        rw [Finset.smul_sum]
      _ = (f x)⁻¹ • (f x • x) := by
        rw [h2]
      _ = x := inv_smul_smul₀ hfx x
  -- Some weight is negative, otherwise x would lie in the hull.
  have hneg : ∃ a ∈ t, w a < 0 := by
    by_contra hall
    apply hxhull
    apply Finset.mem_convexHull'.2
    refine ⟨w, ?_, hwsum, hwx⟩
    intro y hy
    by_contra hlt
    exact hall ⟨y, hy, lt_of_not_ge hlt⟩
  obtain ⟨a, ha_t, ha_neg⟩ := hneg
  -- The other two vertices.
  have hcard_erase : (t.erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ha_t, htcard]
  obtain ⟨b, r, hbr, herase⟩ := Finset.card_eq_two.1 hcard_erase
  have hb_erase : b ∈ t.erase a := by
    rw [herase]
    simp
  have hr_erase : r ∈ t.erase a := by
    rw [herase]
    simp
  have hb_t := Finset.mem_of_mem_erase hb_erase
  have hr_t := Finset.mem_of_mem_erase hr_erase
  have hab : a ≠ b := by
    have h := (Finset.mem_erase.mp hb_erase).1
    exact fun hh => h hh.symm
  have har : a ≠ r := by
    have h := (Finset.mem_erase.mp hr_erase).1
    exact fun hh => h hh.symm
  have ht_eq : t = {a, b, r} := by
    rw [← Finset.insert_erase ha_t, herase]
  -- Centered geometry.
  set A := a - c with hAdef
  set B := b - c with hBdef
  set C := r - c with hCdef
  set X := x - c with hXdef
  set m := (2⁻¹ : ℝ) • (B + C) with hmdef
  have hnorm : ∀ y ∈ t, ‖y - c‖ = R := by
    intro y hy
    rw [← dist_eq_norm]
    exact hbdry y hy
  have hRnonneg : 0 ≤ R := by
    have htne : t.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y, hy⟩ := htne
    rw [← hnorm y hy]
    exact norm_nonneg _
  have hAn : ‖A‖ = R := hnorm a ha_t
  have hBn : ‖B‖ = R := hnorm b hb_t
  have hCn : ‖C‖ = R := hnorm r hr_t
  -- Generic centering of affine combinations.
  have hcenter : ∀ (w' : EuclideanSpace ℝ (Fin 2) → ℝ), ∑ y ∈ t, w' y = 1 →
      ∀ z, ∑ y ∈ t, w' y • y = z → ∑ y ∈ t, w' y • (y - c) = z - c := by
    intro w' hw'sum z hw'z
    have hstep : ∑ y ∈ t, w' y • (y - c) = (∑ y ∈ t, w' y • y) - (∑ y ∈ t, w' y) • c := by
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro y hy
      rw [smul_sub]
    rw [hstep, hw'z, hw'sum, one_smul]
  -- Origin in the triangle, via the hull hypothesis.
  obtain ⟨α, hα0, hαsum, hαc⟩ := Finset.mem_convexHull'.1 hcHull
  have hαcenter := hcenter α hαsum c hαc
  have hαorigin : α a • A + (α b • B + α r • C) = 0 := by
    have h := hαcenter
    rw [sum_triple ht_eq hab har hbr (fun y => α y • (y - c))] at h
    simpa using h
  have hαsum3 : α a + (α b + α r) = 1 := by
    have h := hαsum
    rw [sum_triple ht_eq hab har hbr α] at h
    exact h
  have hXcenter := hcenter w hwsum x hwx
  have hX3 : w a • A + (w b • B + w r • C) = X := by
    have h := hXcenter
    rw [sum_triple ht_eq hab har hbr (fun y => w y • (y - c))] at h
    exact h
  have hwsum3 : w a + (w b + w r) = 1 := by
    have h := hwsum
    rw [sum_triple ht_eq hab har hbr w] at h
    exact h
  -- Key midpoint identities.
  have hmB : ⟪B, m⟫_ℝ = ‖m‖ ^ 2 := by
    have := inner_midpoint_self_of_norm_eq B C (hBn.trans hCn.symm)
    rw [hmdef]
    exact this
  have hmC : ⟪C, m⟫_ℝ = ‖m‖ ^ 2 := by
    have hCBc : ‖C‖ = ‖B‖ := hCn.trans hBn.symm
    have := inner_midpoint_self_of_norm_eq C B hCBc
    rw [hmdef]
    simpa [add_comm] using this
  -- Relation among the boundary weights dotted with m.
  have hαdot : α a * ⟪A, m⟫_ℝ + (α b * ⟪B, m⟫_ℝ + α r * ⟪C, m⟫_ℝ) = 0 := by
    have h := congrArg (fun v => ⟪v, m⟫_ℝ) hαorigin
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h
    exact h
  rw [hmB, hmC] at hαdot
  have hαbr : α b + α r = 1 - α a := by
    linarith
  have hαdot' : α a * ⟪A, m⟫_ℝ + (α b + α r) * ‖m‖ ^ 2 = 0 := by
    calc
      α a * ⟪A, m⟫_ℝ + (α b + α r) * ‖m‖ ^ 2 =
          α a * ⟪A, m⟫_ℝ + (α b * ‖m‖ ^ 2 + α r * ‖m‖ ^ 2) := by ring
      _ = 0 := hαdot
  rw [hαbr] at hαdot'
  have hform : α a * (‖m‖ ^ 2 - ⟪A, m⟫_ℝ) = ‖m‖ ^ 2 := by
    nlinarith [hαdot']
  -- Nonnegativity of the key quantity K.
  have hαa : 0 ≤ α a := hα0 a ha_t
  have hMnonneg : 0 ≤ ‖m‖ ^ 2 := sq_nonneg _
  have hK : 0 ≤ ‖m‖ ^ 2 - ⟪A, m⟫_ℝ := by
    by_cases hαa0 : α a = 0
    · have hM0 : ‖m‖ ^ 2 = 0 := by
        simpa [hαa0] using hform.symm
      have hm0 : m = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hM0)
      rw [hm0]
      simp
    · have hpos : 0 < α a := lt_of_le_of_ne hαa (fun h => hαa0 h.symm)
      have hKdiv : ‖m‖ ^ 2 - ⟪A, m⟫_ℝ = ‖m‖ ^ 2 / α a := by
        rw [eq_div_iff hαa0]
        rw [mul_comm]
        exact hform
      rw [hKdiv]
      exact div_nonneg hMnonneg hpos.le
  -- x's weighted expression dotted with m.
  have hXdot : w a * ⟪A, m⟫_ℝ + (w b * ⟪B, m⟫_ℝ + w r * ⟪C, m⟫_ℝ) = ⟪X, m⟫_ℝ := by
    have h := congrArg (fun v => ⟪v, m⟫_ℝ) hX3
    simp only [inner_add_left, real_inner_smul_left] at h
    exact h
  rw [hmB, hmC] at hXdot
  have hwbr : w b + w r = 1 - w a := by
    linarith
  have hXdot' : w a * ⟪A, m⟫_ℝ + (w b + w r) * ‖m‖ ^ 2 = ⟪X, m⟫_ℝ := by
    calc
      w a * ⟪A, m⟫_ℝ + (w b + w r) * ‖m‖ ^ 2 =
          w a * ⟪A, m⟫_ℝ + (w b * ‖m‖ ^ 2 + w r * ‖m‖ ^ 2) := by ring
      _ = ⟪X, m⟫_ℝ := hXdot
  rw [hwbr] at hXdot'
  have hXform : ⟪X, m⟫_ℝ = ‖m‖ ^ 2 - w a * (‖m‖ ^ 2 - ⟪A, m⟫_ℝ) := by
    calc
      ⟪X, m⟫_ℝ = w a * ⟪A, m⟫_ℝ + (1 - w a) * ‖m‖ ^ 2 := hXdot'.symm
      _ = ‖m‖ ^ 2 - w a * (‖m‖ ^ 2 - ⟪A, m⟫_ℝ) := by ring
  have hprod : w a * (‖m‖ ^ 2 - ⟪A, m⟫_ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha_neg) hK
  have hXge : ‖m‖ ^ 2 ≤ ⟪X, m⟫_ℝ := by
    rw [hXform]
    linarith
  -- Final inner product identity.
  have hMnorm : ‖m‖ ^ 2 = (R ^ 2 + ⟪B, C⟫_ℝ) / 2 := by
    have hnormsmul : ‖m‖ ^ 2 = (2⁻¹ : ℝ) ^ 2 * ‖B + C‖ ^ 2 := by
      rw [hmdef, norm_smul, mul_pow]
      congr 1
      exact sq_abs _
    have hnormadd : ‖B + C‖ ^ 2 = ‖B‖ ^ 2 + 2 * ⟪B, C⟫_ℝ + ‖C‖ ^ 2 := norm_add_sq_real _ _
    rw [hnormsmul, hnormadd, hBn, hCn]
    ring
  have hBC : ⟪B, C⟫_ℝ = 2 * ‖m‖ ^ 2 - R ^ 2 := by
    linarith
  have hm2 : (2 : ℝ) • m = B + C := by
    rw [hmdef, smul_smul]
    module
  have hXC : ⟪X, B + C⟫_ℝ = 2 * ⟪X, m⟫_ℝ := by
    rw [← hm2, real_inner_smul_right]
  have hexpand : ⟪X - B, X - C⟫_ℝ = ‖X‖ ^ 2 - ⟪X, B + C⟫_ℝ + ⟪B, C⟫_ℝ := by
    have h1 : ⟪X - B, X - C⟫_ℝ = ⟪X, X - C⟫_ℝ - ⟪B, X - C⟫_ℝ := inner_sub_left X B (X - C)
    have h2 : ⟪X, X - C⟫_ℝ = ⟪X, X⟫_ℝ - ⟪X, C⟫_ℝ := inner_sub_right X X C
    have h3 : ⟪B, X - C⟫_ℝ = ⟪B, X⟫_ℝ - ⟪B, C⟫_ℝ := inner_sub_right B X C
    have hself := real_inner_self_eq_norm_sq X
    have hcomm := (real_inner_comm B X).symm
    have hadd : ⟪X, B + C⟫_ℝ = ⟪X, B⟫_ℝ + ⟪X, C⟫_ℝ := inner_add_right X B C
    rw [h1, h2, h3, hself, hcomm, hadd]
    ring
  have hfinal : ⟪X - B, X - C⟫_ℝ = (‖X‖ ^ 2 - R ^ 2) - 2 * (⟪X, m⟫_ℝ - ‖m‖ ^ 2) := by
    rw [hexpand, hXC, hBC]
    ring
  have hXn : ‖X‖ ≤ R := by
    have h := hxR
    rwa [dist_eq_norm] at h
  have hXsq : ‖X‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg X) hRnonneg).2 hXn
  have hdotfinal : ⟪X - B, X - C⟫_ℝ ≤ 0 := by
    rw [hfinal]
    linarith
  refine ⟨b, hb_t, r, hr_t, hbr, ?_⟩
  have hxb : x - b = X - B := by
    rw [hXdef, hBdef]
    exact (sub_sub_sub_cancel_right x b c).symm
  have hxr : x - r = X - C := by
    rw [hXdef, hCdef]
    exact (sub_sub_sub_cancel_right x r c).symm
  rw [hxb, hxr]
  exact hdotfinal

lemma covering_triple (t : Finset (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (htcard : t.card = 3) (hAI : AffineIndependent ℝ ((↑) : t → EuclideanSpace ℝ (Fin 2)))
    (hbdry : ∀ y ∈ t, dist y c = R)
    (hcHull : c ∈ convexHull ℝ (↑t : Set (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) (hxR : dist x c ≤ R) :
    ∃ p ∈ t, ∃ q ∈ t, p ≠ q ∧ ⟪x - p, x - q⟫_ℝ ≤ 0 := by
  classical
  by_cases hxhull : x ∈ convexHull ℝ (↑t : Set (EuclideanSpace ℝ (Fin 2)))
  · by_cases hxt : x ∈ t
    · have htcard1 : 1 < t.card := by omega
      obtain ⟨y, hyt, hyx⟩ := Finset.exists_mem_ne htcard1 x
      refine ⟨x, hxt, y, hyt, fun h => hyx h.symm, ?_⟩
      simp
    · by_contra hcon
      have hpos : ∀ y ∈ t, ∀ z ∈ t, y ≠ z → 0 < ⟪x - y, x - z⟫_ℝ := by
        intro y hy z hz hyz
        by_contra hnot
        exact hcon ⟨y, hy, z, hz, hyz, le_of_not_gt hnot⟩
      obtain ⟨w, hw0, hwsum, hwx⟩ := Finset.mem_convexHull'.1 hxhull
      have hexists : ∃ y ∈ t, 0 < w y := by
        by_contra hall
        have hwzero : ∀ y ∈ t, w y = 0 := by
          intro y hy
          exact le_antisymm (le_of_not_gt (fun hlt => hall ⟨y, hy, hlt⟩)) (hw0 y hy)
        have hsum0 : ∑ y ∈ t, w y = 0 := Finset.sum_eq_zero hwzero
        linarith
      have hself := weighted_sum_inner_self_pos t x w hw0 hxt hpos hexists
      have hsum0 : ∑ y ∈ t, w y • (y - x) = 0 := by
        have hstep : ∑ y ∈ t, w y • (y - x) = (∑ y ∈ t, w y • y) - (∑ y ∈ t, w y) • x := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro y hy
          rw [smul_sub]
        rw [hstep, hwx, hwsum, one_smul, sub_self]
      rw [hsum0] at hself
      simp at hself
  · exact covering_triple_outside t c R htcard hAI hbdry hcHull x hxR hxhull

lemma triple_disk_cover (t : Finset (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (htcard : t.card = 3) (hAI : AffineIndependent ℝ ((↑) : t → EuclideanSpace ℝ (Fin 2)))
    (hbdry : ∀ y ∈ t, dist y c = R)
    (hcHull : c ∈ convexHull ℝ (↑t : Set (EuclideanSpace ℝ (Fin 2))))
    (a b r : EuclideanSpace ℝ (Fin 2)) (ht_eq : t = {a, b, r})
    (x : EuclideanSpace ℝ (Fin 2)) (hxR : dist x c ≤ R) :
    x ∈ Metric.closedBall (midpoint ℝ a b) (dist a b / 2) ∨
      x ∈ Metric.closedBall (midpoint ℝ b r) (dist b r / 2) ∨
        x ∈ Metric.closedBall (midpoint ℝ r a) (dist r a / 2) := by
  obtain ⟨p, hp_t, q, hq_t, hpq, hdot⟩ := covering_triple t c R htcard hAI hbdry hcHull x hxR
  have hxdisk : x ∈ Metric.closedBall (midpoint ℝ p q) (dist p q / 2) :=
    (mem_closedBall_midpoint_iff_inner_le_zero x p q).2 hdot
  have hsymm : ∀ p q : EuclideanSpace ℝ (Fin 2),
      x ∈ Metric.closedBall (midpoint ℝ p q) (dist p q / 2) →
        x ∈ Metric.closedBall (midpoint ℝ q p) (dist q p / 2) := by
    intro p q h
    rwa [midpoint_comm, dist_comm]
  rw [ht_eq] at hp_t hq_t
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp_t hq_t
  rcases hp_t with hpa | hpb | hpr
  · subst p
    rcases hq_t with hqa | hqb | hqr
    · subst q
      exact absurd rfl hpq
    · subst q
      exact Or.inl hxdisk
    · subst q
      exact Or.inr (Or.inr (hsymm a r hxdisk))
  · subst p
    rcases hq_t with hqa | hqb | hqr
    · subst q
      exact Or.inl (hsymm b a hxdisk)
    · subst q
      exact absurd rfl hpq
    · subst q
      exact Or.inr (Or.inl hxdisk)
  · subst p
    rcases hq_t with hqa | hqb | hqr
    · subst q
      exact Or.inr (Or.inr hxdisk)
    · subst q
      exact Or.inr (Or.inl (hsymm r b hxdisk))
    · subst q
      exact absurd rfl hpq

lemma seb_boundary_hull (S : Finset (EuclideanSpace ℝ (Fin 2))) (hS : S.Nonempty)
    (c : EuclideanSpace ℝ (Fin 2))
    (hc : ∀ c', S.sup' hS (fun x => dist x c) ≤ S.sup' hS (fun x => dist x c')) :
    c ∈ convexHull ℝ (↑(S.filter (fun x => dist x c = S.sup' hS (fun x => dist x c))) :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  by_contra hcT
  set R := S.sup' hS (fun x => dist x c) with hR
  set T := S.filter (fun x => dist x c = R) with hT
  have hRnonneg : 0 ≤ R := by
    obtain ⟨x, hx⟩ := hS
    exact dist_nonneg.trans (Finset.le_sup' (fun x => dist x c) hx)
  have hsep := geometric_hahn_banach_closed_point (convex_convexHull ℝ (↑T : Set (EuclideanSpace ℝ (Fin 2))))
    (Set.Finite.isClosed_convexHull ℝ (Finset.finite_toSet T)) hcT
  obtain ⟨f, u, hf, hu⟩ := hsep
  let v : EuclideanSpace ℝ (Fin 2) := - (InnerProductSpace.toDual ℝ _).symm f
  have hpos : ∀ w ∈ T, 0 < ⟪v, w - c⟫_ℝ := by
    intro w hwT
    have hwHull : w ∈ convexHull ℝ (↑T : Set (EuclideanSpace ℝ (Fin 2))) := subset_convexHull ℝ _ (Finset.mem_coe.mpr hwT)
    have hfc : f (w - c) < 0 := by
      rw [map_sub]
      linarith [hf w hwHull, hu]
    have hinner : ⟪(InnerProductSpace.toDual ℝ _).symm f, w - c⟫_ℝ = f (w - c) :=
      InnerProductSpace.toDual_symm_apply
    dsimp [v]
    rw [inner_neg_left, hinner]
    linarith
  have hx_ev : ∀ x ∈ S, ∀ᶠ (t : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi 0), dist x (c + t • v) ^ 2 < R ^ 2 := by
    intro x hxS
    by_cases hxT : x ∈ T
    · have hdist : dist x c = R := (Finset.mem_filter.mp hxT).2
      let H : ℝ → ℝ := fun t => -2 * ⟪x - c, v⟫_ℝ + t * ‖v‖ ^ 2
      have hg_eq : ∀ t : ℝ, dist x (c + t • v) ^ 2 = R ^ 2 + t * H t := by
        intro t
        have hvec : x - (c + t • v) = (x - c) - t • v := by abel
        have hdc : ‖x - c‖ = R := by
          rwa [← dist_eq_norm]
        have hnorm : ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
          rw [norm_smul, mul_pow]
          congr 1
          exact sq_abs t
        rw [dist_eq_norm, hvec, norm_sub_sq_real, inner_smul_right, hdc, hnorm]
        dsimp [H]
        ring
      have hHcont : Continuous H := by
        apply Continuous.add continuous_const
        exact continuous_id.mul continuous_const
      have hH0 : H 0 < 0 := by
        dsimp [H]
        have hp := hpos x hxT
        have hic : ⟪x - c, v⟫_ℝ = ⟪v, x - c⟫_ℝ := real_inner_comm _ _
        linarith
      have hHev := (tendsto_nhdsWithin_zero hHcont).eventually_lt_const hH0
      have hboth := hHev.and self_mem_nhdsWithin
      exact hboth.mono (fun t ht => by
        obtain ⟨htH, htmem⟩ := ht
        have htpos : 0 < t := htmem
        have hgt := hg_eq t
        have hneg : t * H t < 0 := mul_neg_of_pos_of_neg htpos htH
        linarith)
    · have hdist_le : dist x c ≤ R := Finset.le_sup' (fun y => dist y c) hxS
      have hdist_ne : dist x c ≠ R := by
        intro heq
        exact hxT (Finset.mem_filter.mpr ⟨hxS, heq⟩)
      have hdist_lt : dist x c < R := lt_of_le_of_ne hdist_le hdist_ne
      have hg0 : dist x c ^ 2 < R ^ 2 := (sq_lt_sq₀ dist_nonneg hRnonneg).2 hdist_lt
      have hcont : Continuous (fun t : ℝ => dist x (c + t • v) ^ 2) :=
        (continuous_const.dist (continuous_const.add (continuous_id.smul continuous_const))).pow 2
      have hev := (tendsto_nhdsWithin_zero hcont).eventually_lt_const (by simpa using hg0)
      exact hev
  have ht_exists : ∃ t : ℝ, 0 < t ∧ ∀ x ∈ S, dist x (c + t • v) ^ 2 < R ^ 2 := by
    have hall : ∀ᶠ (t : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ x ∈ S, dist x (c + t • v) ^ 2 < R ^ 2 :=
      (Finset.eventually_all S).2 hx_ev
    have h := (hall.and self_mem_nhdsWithin).exists
    obtain ⟨t, ht, htmem⟩ := h
    exact ⟨t, htmem, ht⟩
  obtain ⟨t, htpos, ht⟩ := ht_exists
  have hlt : S.sup' hS (fun x => dist x (c + t • v)) < R := by
    rw [Finset.sup'_lt_iff]
    intro x hx
    have hsq := ht x hx
    exact (sq_lt_sq₀ dist_nonneg hRnonneg).1 hsq
  have := hc (c + t • v)
  linarith

lemma exists_seb (S : Finset (EuclideanSpace ℝ (Fin 2))) (hS : S.Nonempty) :
    ∃ c, ∀ c', S.sup' hS (fun x => dist x c) ≤ S.sup' hS (fun x => dist x c') := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun c => S.sup' hS (fun x => dist x c)
  have hSne := hS
  obtain ⟨x0, hx0⟩ := hSne
  let R0 := F x0
  have hR0 : 0 ≤ R0 := by
    exact (dist_nonneg : 0 ≤ dist x0 x0).trans (Finset.le_sup' (fun x => dist x x0) hx0)
  have hx0B : x0 ∈ Metric.closedBall x0 R0 := Metric.mem_closedBall_self hR0
  have hcomp : IsCompact (Metric.closedBall x0 R0) := isCompact_closedBall x0 R0
  have hcont : Continuous F := by
    apply Continuous.finset_sup'_apply hS
    intro x hx
    exact continuous_const.dist continuous_id
  obtain ⟨c, hcB, hcmin⟩ := hcomp.exists_isMinOn ⟨x0, hx0B⟩ hcont.continuousOn
  refine ⟨c, fun c' => ?_⟩
  by_cases hmem : c' ∈ Metric.closedBall x0 R0
  · exact hcmin hmem
  · have hdist : R0 < dist x0 c' := by
      rw [Metric.mem_closedBall, dist_comm] at hmem
      exact lt_of_not_ge hmem
    have hFc : F c ≤ F x0 := hcmin hx0B
    have hle : dist x0 c' ≤ F c' := Finset.le_sup' (fun x => dist x c') hx0
    exact hFc.trans (lt_of_lt_of_le (lt_of_le_of_lt (le_refl R0) hdist) hle).le

lemma lower_bound (n : ℕ) (hn : 2 ≤ n) (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hcard : S.card = n) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ (n + 2) / 3 + 1 ≤ diameterDiskCount S p q := by
  classical
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c, hc⟩ := exists_seb S hS
  have hcHull := seb_boundary_hull S hS c hc
  set R := S.sup' hS (fun x => dist x c) with hRdef
  set T := S.filter (fun x => dist x c = R) with hTdef
  have hTsub : T ⊆ S := Finset.filter_subset _ _
  have hleR : ∀ x ∈ S, dist x c ≤ R := by
    intro x hx
    rw [hRdef]
    exact Finset.le_sup' (fun y => dist y c) hx
  have hboundary_exists : ∃ x ∈ S, dist x c = R := by
    obtain ⟨x, hxS, hxeq⟩ := Finset.exists_mem_eq_sup' hS (fun x => dist x c)
    exact ⟨x, hxS, hxeq.symm⟩
  have hTne : T.Nonempty := by
    obtain ⟨x, hxS, hxeq⟩ := hboundary_exists
    exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hxeq⟩⟩
  have hcHullT : c ∈ convexHull ℝ (↑T : Set (EuclideanSpace ℝ (Fin 2))) := hcHull
  rw [convexHull_eq_union] at hcHullT
  simp only [Set.mem_iUnion, exists_prop] at hcHullT
  obtain ⟨t, htsubT, hAI, htmem⟩ := hcHullT
  have htsub : t ⊆ T := Finset.coe_subset.mp htsubT
  have htS : t ⊆ S := fun y hy => hTsub (htsub hy)
  have htne : t.Nonempty := by
    have hne := convexHull_nonempty_iff.mp ⟨c, htmem⟩
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, Finset.mem_coe.mp hy⟩
  have hcardpos : 0 < t.card := Finset.card_pos.mpr htne
  have hcardle : t.card ≤ 3 := affineIndependent_card_le_three t hAI
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  have hbdry : ∀ y ∈ t, dist y c = R := by
    intro y hy
    exact (Finset.mem_filter.mp (htsub hy)).2
  rcases hcases with h1 | h2 | h3
  · -- One boundary point: all points coincide, contradiction.
    obtain ⟨a, hta⟩ := Finset.card_eq_one.mp h1
    have hca : c = a := by
      have hmem := htmem
      rw [hta, Finset.coe_singleton, convexHull_singleton] at hmem
      exact Set.mem_singleton_iff.mp hmem
    have hR0 : R = 0 := by
      have h := hbdry a (by rw [hta]; exact Finset.mem_singleton_self a)
      have hd : dist a c = 0 := by
        rw [← hca, dist_self]
      rw [hd] at h
      exact h.symm
    have hall : ∀ x ∈ S, x = c := by
      intro x hx
      have hle := hleR x hx
      rw [hR0] at hle
      have hdz : dist x c = 0 := le_antisymm hle dist_nonneg
      exact dist_eq_zero.mp hdz
    have hle1 : S.card ≤ 1 := Finset.card_le_one.mpr
      (fun x hx y hy => (hall x hx).trans (hall y hy).symm)
    omega
  · -- Two boundary points: they are diametrically opposite.
    obtain ⟨a, b, hab, htab⟩ := Finset.card_eq_two.mp h2
    have ha_t : a ∈ t := by rw [htab]; simp
    have hb_t : b ∈ t := by rw [htab]; simp
    have hmem := htmem
    rw [htab, Finset.coe_pair, convexHull_pair] at hmem
    have hwbtw := mem_segment_iff_wbtw.mp hmem
    have hdistadd := Wbtw.dist_add_dist hwbtw
    have hac := hbdry a ha_t
    have hbc := hbdry b hb_t
    have hcb : dist c b = R := by rw [dist_comm]; exact hbc
    have h2R : 2 * R = dist a b := by linarith
    have hRhalf : R = dist a b / 2 := by linarith
    have hcmid : c = midpoint ℝ a b :=
      eq_midpoint_of_dist_eq_half (hac.trans hRhalf) (hcb.trans hRhalf)
    have hxdisk : ∀ x ∈ S, x ∈ Metric.closedBall (midpoint ℝ a b) (dist a b / 2) := by
      intro x hx
      have hle := hleR x hx
      rw [← hcmid, Metric.mem_closedBall, ← hRhalf]
      exact hle
    have hfilter : S.filter (fun x => x ∈ Metric.closedBall (midpoint ℝ a b) (dist a b / 2)) = S :=
      Finset.filter_true_of_mem hxdisk
    have hcount : diameterDiskCount S a b = n := by
      classical
      unfold diameterDiskCount
      rw [hfilter, hcard]
    refine ⟨a, htS ha_t, b, htS hb_t, hab, ?_⟩
    rw [hcount]
    omega
  · -- Three boundary points: covering plus pigeonhole.
    obtain ⟨a, b, r, hab, har, hbr, htab⟩ := Finset.card_eq_three.mp h3
    have ha_t : a ∈ t := by rw [htab]; simp
    have hb_t : b ∈ t := by rw [htab]; simp
    have hr_t : r ∈ t := by rw [htab]; simp
    have haS := htS ha_t
    have hbS := htS hb_t
    have hrS := htS hr_t
    set F1 := S.filter (fun x => x ∈ Metric.closedBall (midpoint ℝ a b) (dist a b / 2)) with hF1def
    set F2 := S.filter (fun x => x ∈ Metric.closedBall (midpoint ℝ b r) (dist b r / 2)) with hF2def
    set F3 := S.filter (fun x => x ∈ Metric.closedBall (midpoint ℝ r a) (dist r a / 2)) with hF3def
    have hcount1 : diameterDiskCount S a b = F1.card := by
      classical
      unfold diameterDiskCount
      rw [← hF1def]
    have hcount2 : diameterDiskCount S b r = F2.card := by
      classical
      unfold diameterDiskCount
      rw [← hF2def]
    have hcount3 : diameterDiskCount S r a = F3.card := by
      classical
      unfold diameterDiskCount
      rw [← hF3def]
    -- Endpoint memberships.
    have hmem_disk : ∀ p q : EuclideanSpace ℝ (Fin 2),
        p ∈ Metric.closedBall (midpoint ℝ p q) (dist p q / 2) := by
      intro p q
      rw [mem_closedBall_midpoint_iff_inner_le_zero]
      simp
    have hmem_disk' : ∀ p q : EuclideanSpace ℝ (Fin 2),
        q ∈ Metric.closedBall (midpoint ℝ p q) (dist p q / 2) := by
      intro p q
      rw [mem_closedBall_midpoint_iff_inner_le_zero]
      simp
    have haF1 : a ∈ F1 := Finset.mem_filter.mpr ⟨haS, hmem_disk a b⟩
    have hbF1 : b ∈ F1 := Finset.mem_filter.mpr ⟨hbS, hmem_disk' a b⟩
    have hbF2 : b ∈ F2 := Finset.mem_filter.mpr ⟨hbS, hmem_disk b r⟩
    have hrF2 : r ∈ F2 := Finset.mem_filter.mpr ⟨hrS, hmem_disk' b r⟩
    have hrF3 : r ∈ F3 := Finset.mem_filter.mpr ⟨hrS, hmem_disk r a⟩
    have haF3 : a ∈ F3 := Finset.mem_filter.mpr ⟨haS, hmem_disk' r a⟩
    -- Each disk contains its two endpoints among the triple.
    have hpair_sub : ∀ {F : Finset (EuclideanSpace ℝ (Fin 2))} {p q : EuclideanSpace ℝ (Fin 2)},
        p ∈ F → q ∈ F → p ∈ t → q ∈ t → p ≠ q → 2 ≤ (F ∩ t).card := by
      intro F p q hpF hqF hp_t hq_t hpq
      have hsub : {p, q} ⊆ F ∩ t := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hpF, hp_t⟩
        · exact Finset.mem_inter.mpr ⟨hqF, hq_t⟩
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_pair hpq] at hle
    have hF1int : 2 ≤ (F1 ∩ t).card := hpair_sub haF1 hbF1 ha_t hb_t hab
    have hF2int : 2 ≤ (F2 ∩ t).card := hpair_sub hbF2 hrF2 hb_t hr_t hbr
    have hF3int : 2 ≤ (F3 ∩ t).card := hpair_sub hrF3 haF3 hr_t ha_t (fun h => har h.symm)
    -- Decompose disk filters into triple part and rest.
    have hdecomp : ∀ F : Finset (EuclideanSpace ℝ (Fin 2)),
        F.card = (F \ t).card + (F ∩ t).card := by
      intro F
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter F t),
        Finset.sdiff_union_inter]
    have hF1decomp := hdecomp F1
    have hF2decomp := hdecomp F2
    have hF3decomp := hdecomp F3
    -- Every point outside the triple lies in one of the three disks.
    have hcover : S \ t ⊆ (F1 \ t) ∪ (F2 \ t) ∪ (F3 \ t) := by
      intro x hx
      have hxS := (Finset.mem_sdiff.mp hx).1
      have hxt := (Finset.mem_sdiff.mp hx).2
      have hxR : dist x c ≤ R := hleR x hxS
      have h := triple_disk_cover t c R h3 hAI hbdry htmem a b r htab x hxR
      rcases h with h1disk | h2disk | h3disk
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
          (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hxS, h1disk⟩, hxt⟩))))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
          (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hxS, h2disk⟩, hxt⟩))))
      · exact Finset.mem_union.mpr (Or.inr
          (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hxS, h3disk⟩, hxt⟩))
    have hunion : (S \ t).card ≤ ((F1 \ t) ∪ (F2 \ t) ∪ (F3 \ t)).card :=
      Finset.card_le_card hcover
    have hunionle : ((F1 \ t) ∪ (F2 \ t) ∪ (F3 \ t)).card ≤
        (F1 \ t).card + (F2 \ t).card + (F3 \ t).card := by
      have h12 := Finset.card_union_le (F1 \ t) (F2 \ t)
      have h123 := Finset.card_union_le ((F1 \ t) ∪ (F2 \ t)) (F3 \ t)
      omega
    have hsdiff : (S \ t).card = n - 3 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr htS, h3, hcard]
    have h3le : 3 ≤ n := by
      have := Finset.card_le_card htS
      rw [h3, hcard] at this
      exact this
    have hsum_ge : n + 3 ≤ F1.card + F2.card + F3.card := by
      omega
    -- Pigeonhole: one disk contains at least (n+2)/3+1 points.
    have hpigeon : (n + 2) / 3 + 1 ≤ F1.card ∨ (n + 2) / 3 + 1 ≤ F2.card ∨
        (n + 2) / 3 + 1 ≤ F3.card := by
      by_contra hall
      have hnot1 : ¬ (n + 2) / 3 + 1 ≤ F1.card := fun h => hall (Or.inl h)
      have hnot2 : ¬ (n + 2) / 3 + 1 ≤ F2.card := fun h => hall (Or.inr (Or.inl h))
      have hnot3 : ¬ (n + 2) / 3 + 1 ≤ F3.card := fun h => hall (Or.inr (Or.inr h))
      have hdiv := Nat.mul_div_le (n + 2) 3
      omega
    rcases hpigeon with hp1 | hp2 | hp3
    · refine ⟨a, haS, b, hbS, hab, ?_⟩
      rw [hcount1]
      exact hp1
    · refine ⟨b, hbS, r, hrS, hbr, ?_⟩
      rw [hcount2]
      exact hp2
    · refine ⟨r, hrS, a, haS, fun h => har h.symm, ?_⟩
      rw [hcount3]
      exact hp3

namespace Upper

abbrev E := EuclideanSpace ℝ (Fin 2)

noncomputable def us : ℝ := Real.sqrt 3

lemma us_sq : us ^ 2 = 3 := by
  unfold us
  exact Real.sq_sqrt (by norm_num)

lemma us_pos : 0 < us := by
  unfold us
  exact Real.sqrt_pos.mpr (by norm_num)

noncomputable def uV : E := !₂[us / 2, -1 / 2]
noncomputable def uU : E := !₂[-1 / 2, -us / 2]

noncomputable def ud (k : ℕ) (h : ℝ) : ℝ := ((k : ℝ) + 1 / 2) * h / 2

lemma two_ud (k : ℕ) (h : ℝ) : 2 * ud k h = ((k : ℝ) + 1 / 2) * h := by
  unfold ud
  ring

noncomputable def uW : E := !₂[0, -1]

noncomputable def uG (k : ℕ) (h : ℝ) : E :=
  !₂[(3 - us * ud k h) / 6, (us + 3 * ud k h) / 6]

noncomputable def uR (u : E) : E :=
  !₂[-u 0 / 2 - us * u 1 / 2, us * u 0 / 2 - u 1 / 2]

noncomputable def uT (k : ℕ) (h : ℝ) (p : E) : E :=
  uG k h + uR (p - uG k h)

noncomputable def uA (t : ℝ) : E :=
  !₂[-us * t / 2 + t ^ 2 / 4, t / 2 + us * t ^ 2 / 4]

noncomputable def uB (k : ℕ) (h x : ℝ) : E :=
  !₂[1 - x ^ 2 / 2, ud k h - x]

noncomputable def uC (k : ℕ) (h x : ℝ) : E :=
  uT k h (uB k h x)

noncomputable def uDot (p q x : E) : ℝ := ⟪x - p, x - q⟫_ℝ

lemma mem_disk_iff_uDot (x p q : E) :
    x ∈ Metric.closedBall (midpoint ℝ p q) (dist p q / 2) ↔ uDot p q x ≤ 0 := by
  exact mem_closedBall_midpoint_iff_inner_le_zero x p q

noncomputable def uM (x q : ℝ) : E := !₂[(x + q) / 2, 1]

noncomputable def uL (k : ℕ) (h : ℝ) (t p q : ℝ) : ℝ :=
  ⟪uV + ((t + p) / 2) • uU, uA p - uB k h q⟫_ℝ

noncomputable def uH (k : ℕ) (h : ℝ) (i j l : Fin k) : ℝ :=
  ((((j : ℕ) : ℝ) + 1) + ((k : ℝ) + 1 / 2) - (((i : ℕ) : ℝ) + 1) - (((l : ℕ) : ℝ) + 1)) / 2 +
    h * (((((j : ℕ) : ℝ) + 1) + (((l : ℕ) : ℝ) + 1)) * us * (((i : ℕ) : ℝ) + 1) / 4 +
      h * ((((j : ℕ) : ℝ) + 1) + (((l : ℕ) : ℝ) + 1)) / 2 *
          (-(((l : ℕ) : ℝ) + 1) ^ 2 / 2 - (((i : ℕ) : ℝ) + 1) ^ 2 / 4) -
        us * (((i : ℕ) : ℝ) + 1) ^ 2 / 4)

noncomputable def uτ {k : ℕ} (i : Fin k) (h : ℝ) : ℝ :=
  (((i : ℕ) : ℝ) + 1) * h

lemma uR_sub (p q : E) : uR (p - q) = uR p - uR q := by
  ext i
  fin_cases i <;> simp [uR] <;> ring

lemma uR_inner (u v : E) : ⟪uR u, uR v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp [Fin.sum_univ_two, uR]
  linear_combination ((u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1) / 4) * us_sq

lemma uR_cubed (u : E) : uR (uR (uR u)) = u := by
  have hs3 : us ^ 3 = 3 * us := by
    rw [pow_succ, us_sq]
  ext i
  fin_cases i <;> simp [uR] <;> ring_nf <;> rw [us_sq, hs3] <;> ring

lemma uT_sub_G (k : ℕ) (h : ℝ) (p : E) : uT k h p - uG k h = uR (p - uG k h) := by
  unfold uT
  simp

lemma uT_triple (k : ℕ) (h : ℝ) (p : E) : uT k h (uT k h (uT k h p)) = p := by
  have h1 := uT_sub_G k h p
  have h2 := uT_sub_G k h (uT k h p)
  have h3 := uT_sub_G k h (uT k h (uT k h p))
  rw [h1] at h2
  rw [h2] at h3
  have h4 : uT k h (uT k h (uT k h p)) = uG k h + (uT k h (uT k h (uT k h p)) - uG k h) := by
    simp
  rw [h4, h3, uR_cubed]
  simp

lemma uT_A (k : ℕ) (h t : ℝ) : uT k h (uA t) = uB k h t := by
  ext i
  fin_cases i <;> simp [uT, uG, uR, uA, uB] <;> ring_nf <;> rw [us_sq] <;> ring

lemma uT_inner_diff (k : ℕ) (h : ℝ) (x y z : E) :
    ⟪uT k h x - uT k h y, uT k h x - uT k h z⟫_ℝ = ⟪x - y, x - z⟫_ℝ := by
  have hsub : ∀ a b : E, uT k h a - uT k h b = uR (a - b) := by
    intro a b
    calc
      uT k h a - uT k h b = uR (a - uG k h) - uR (b - uG k h) := by
        unfold uT
        simp
      _ = uR ((a - uG k h) - (b - uG k h)) := (uR_sub _ _).symm
      _ = uR (a - b) := by
        congr 1
        abel
  rw [hsub x y, hsub x z, uR_inner]

lemma uT_dist (k : ℕ) (h : ℝ) (x y : E) : dist (uT k h x) (uT k h y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  congr 1
  exact uT_inner_diff k h x y y

lemma mem_disk_T_iff (k : ℕ) (h : ℝ) (x p q : E) :
    x ∈ Metric.closedBall (midpoint ℝ p q) (dist p q / 2) ↔
      uT k h x ∈ Metric.closedBall (midpoint ℝ (uT k h p) (uT k h q)) (dist (uT k h p) (uT k h q) / 2) := by
  rw [mem_closedBall_midpoint_iff_inner_le_zero, mem_closedBall_midpoint_iff_inner_le_zero,
    uT_inner_diff]

lemma uT_C (k : ℕ) (h x : ℝ) : uT k h (uC k h x) = uA x := by
  unfold uC
  rw [← uT_A k h x]
  exact uT_triple k h (uA x)

lemma inner_A_negV (t : ℝ) : ⟪uA t, -uV⟫_ℝ = t := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_two, uA, uV]
  ring_nf
  rw [us_sq]
  ring

lemma inner_B_W (k : ℕ) (h x : ℝ) : ⟪uB k h x, uW⟫_ℝ = x - ud k h := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_two, uB, uW]

lemma uA_injective : Function.Injective uA := by
  intro t t' htt'
  rw [← inner_A_negV t, ← inner_A_negV t']
  exact congrArg (fun p => ⟪p, -uV⟫_ℝ) htt'

lemma uB_injective (k : ℕ) (h : ℝ) : Function.Injective (uB k h) := by
  intro x x' hxx'
  have h1 := inner_B_W k h x
  have h2 := inner_B_W k h x'
  have := congrArg (fun p => ⟪p, uW⟫_ℝ) hxx'
  rw [h1, h2] at this
  exact sub_left_injective this

lemma uC_injective (k : ℕ) (h : ℝ) : Function.Injective (uC k h) := by
  intro x x' hxx'
  have := congrArg (uT k h) hxx'
  simp [uT_C] at this
  exact uA_injective this

lemma uA_sub (t p : ℝ) : uA p - uA t = (t - p) • (uV + ((t + p) / 2) • uU) := by
  ext i
  fin_cases i <;> simp [uA, uV, uU] <;> ring

lemma uB_sub (k : ℕ) (h x q : ℝ) : uB k h x - uB k h q = -(x - q) • uM x q := by
  ext i
  fin_cases i <;> simp [uB, uM] <;> ring

lemma uK_eq (k : ℕ) (h : ℝ) (i j l : Fin k) :
    ⟪uB k h (uτ l h) - uA (uτ i h), uM (uτ l h) (uτ j h)⟫_ℝ = h * uH k h i j l := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_two, uB, uA, uM, uH, uτ, ud]
  ring

def Good (k : ℕ) (h : ℝ) : Prop :=
  (∀ i j l : Fin k, uL k h (uτ i h) (uτ l h) (uτ j h) < 0) ∧
  (∀ i j l : Fin k, (l : ℕ) < (j : ℕ) → 0 < uH k h i j l) ∧
  (∀ i j l : Fin k, (j : ℕ) + ((k : ℕ) - (i : ℕ)) ≤ (l : ℕ) → uH k h i j l < 0) ∧
  (∀ i j l : Fin k, 0 < uDot (uA (uτ i h)) (uB k h (uτ j h)) (uC k h (uτ l h))) ∧
  (∀ i j l : Fin k, 0 < uDot (uA (uτ i h)) (uA (uτ j h)) (uB k h (uτ l h))) ∧
  (∀ i j l : Fin k, 0 < uDot (uA (uτ i h)) (uA (uτ j h)) (uC k h (uτ l h))) ∧
  (∀ i j : Fin k, 1 / 2 < dist (uA (uτ i h)) (uB k h (uτ j h))) ∧
  (∀ i j : Fin k, 1 / 2 < dist (uA (uτ i h)) (uC k h (uτ j h))) ∧
  (∀ i j : Fin k, 1 / 2 < dist (uB k h (uτ i h)) (uC k h (uτ j h)))

lemma ev_L (k : ℕ) (i j l : Fin k) :
    ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), uL k h (uτ i h) (uτ l h) (uτ j h) < 0 := by
  have hcont : Continuous (fun h => uL k h (uτ i h) (uτ l h) (uτ j h)) := by
    unfold uL uA uB uτ ud
    fun_prop
  have ht := tendsto_nhdsWithin_zero hcont
  have hlt : uL k 0 (uτ i 0) (uτ l 0) (uτ j 0) < 0 := by
    have hs := us_pos
    simp [uL, uA, uB, uτ, ud, uV, PiLp.inner_apply, Fin.sum_univ_two]
    nlinarith
  exact ht.eventually_lt_const hlt


lemma ev_H_pos (k : ℕ) (i j l : Fin k) (hlj : (l : ℕ) < (j : ℕ)) :
    ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), 0 < uH k h i j l := by
  have hcont : Continuous (fun h => uH k h i j l) := by
    unfold uH
    fun_prop
  have ht := tendsto_nhdsWithin_zero hcont
  have hik : ((i : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast i.isLt
  have hlj' : ((l : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlj
  have hN : 0 < (((j : ℕ) : ℝ) + 1 + ((k : ℝ) + 1 / 2) - (((i : ℕ) : ℝ) + 1) - (((l : ℕ) : ℝ) + 1)) / 2 := by
    nlinarith [hik, hlj']
  have hlt : 0 < uH k 0 i j l := by
    simpa [uH] using hN
  exact ht.eventually_const_lt hlt

lemma ev_H_neg (k : ℕ) (i j l : Fin k) (hcond : (j : ℕ) + ((k : ℕ) - (i : ℕ)) ≤ (l : ℕ)) :
    ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), uH k h i j l < 0 := by
  have hcont : Continuous (fun h => uH k h i j l) := by
    unfold uH
    fun_prop
  have ht := tendsto_nhdsWithin_zero hcont
  have hik : ((i : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt i.isLt
  have hcond' : ((j : ℕ) : ℝ) + ((k : ℝ) - (i : ℕ)) ≤ (l : ℕ) := by
    have := hcond
    have hsub : ((k - i : ℕ) : ℝ) = (k : ℝ) - (i : ℕ) := by
      exact Nat.cast_sub (le_of_lt i.isLt)
    have hcast : (((j : ℕ) + (k - i : ℕ) : ℕ) : ℝ) ≤ ((l : ℕ) : ℝ) := by exact_mod_cast hcond
    rw [Nat.cast_add, hsub] at hcast
    exact hcast
  have hN : (((j : ℕ) : ℝ) + 1 + ((k : ℝ) + 1 / 2) - (((i : ℕ) : ℝ) + 1) - (((l : ℕ) : ℝ) + 1)) / 2 < 0 := by
    nlinarith [hik, hcond']
  have hlt : uH k 0 i j l < 0 := by
    simpa [uH] using hN
  exact ht.eventually_lt_const hlt

lemma uA_zero : uA 0 = !₂[0, 0] := by
  ext i
  fin_cases i <;> simp [uA]

lemma uB_zero (k : ℕ) : uB k 0 0 = !₂[1, 0] := by
  ext i
  fin_cases i <;> simp [uB, ud]

lemma uC_zero (k : ℕ) : uC k 0 0 = !₂[1 / 2, us / 2] := by
  ext i
  fin_cases i <;> simp [uC, uT, uG, uR, uB, ud] <;> ring_nf <;> rw [us_sq] <;> ring

lemma uτ_zero {k : ℕ} (i : Fin k) : uτ i 0 = 0 := by
  simp [uτ]

lemma cont_uA : Continuous uA := by
  unfold uA
  fun_prop

lemma cont_uB (k : ℕ) : Continuous (fun p : ℝ × ℝ => uB k p.1 p.2) := by
  unfold uB ud
  fun_prop

set_option maxHeartbeats 800000 in
lemma cont_uT (k : ℕ) : Continuous (fun p : ℝ × E => uT k p.1 p.2) := by
  unfold uT uG uR ud
  fun_prop

set_option maxHeartbeats 800000 in
lemma cont_uC (k : ℕ) : Continuous (fun p : ℝ × ℝ => uC k p.1 p.2) := by
  unfold uC
  exact (cont_uT k).comp (continuous_fst.prodMk (cont_uB k))

lemma cont_uτ {k : ℕ} (i : Fin k) : Continuous (uτ i) := by
  unfold uτ
  fun_prop

lemma cont_path_A {k : ℕ} (i : Fin k) : Continuous (fun h => uA (uτ i h)) := by
  exact cont_uA.comp (cont_uτ i)

set_option maxHeartbeats 800000 in
lemma cont_path_B (k : ℕ) (i : Fin k) : Continuous (fun h => uB k h (uτ i h)) := by
  exact (cont_uB k).comp (continuous_id.prodMk (cont_uτ i))

set_option maxHeartbeats 800000 in
lemma cont_path_C (k : ℕ) (i : Fin k) : Continuous (fun h => uC k h (uτ i h)) := by
  unfold uC
  exact (cont_uT k).comp (continuous_id.prodMk (cont_path_B k i))

lemma cont_uDot {f g p : ℝ → E} (hf : Continuous f) (hg : Continuous g) (hp : Continuous p) :
    Continuous (fun h => uDot (f h) (g h) (p h)) := by
  unfold uDot
  exact (hp.sub hf).inner (hp.sub hg)

lemma ev_Cdot (k : ℕ) (i j l : Fin k) :
    ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      0 < uDot (uA (uτ i h)) (uB k h (uτ j h)) (uC k h (uτ l h)) := by
  have hcont : Continuous (fun h => uDot (uA (uτ i h)) (uB k h (uτ j h)) (uC k h (uτ l h))) :=
    cont_uDot (cont_path_A i) (cont_path_B k j) (cont_path_C k l)
  have ht := tendsto_nhdsWithin_zero hcont
  have hlt : 0 < uDot (uA (uτ i 0)) (uB k 0 (uτ j 0)) (uC k 0 (uτ l 0)) := by
    rw [uτ_zero, uτ_zero, uτ_zero, uA_zero, uB_zero, uC_zero]
    simp [uDot, PiLp.inner_apply, Fin.sum_univ_two]
    ring_nf
    rw [us_sq]
    norm_num
  exact ht.eventually_const_lt hlt

lemma ev_within_A_B (k : ℕ) (i j l : Fin k) :
    ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      0 < uDot (uA (uτ i h)) (uA (uτ j h)) (uB k h (uτ l h)) := by
  have hcont : Continuous (fun h => uDot (uA (uτ i h)) (uA (uτ j h)) (uB k h (uτ l h))) :=
    cont_uDot (cont_path_A i) (cont_path_A j) (cont_path_B k l)
  have ht := tendsto_nhdsWithin_zero hcont
  have hlt : 0 < uDot (uA (uτ i 0)) (uA (uτ j 0)) (uB k 0 (uτ l 0)) := by
    rw [uτ_zero, uτ_zero, uτ_zero, uA_zero, uB_zero]
    simp only [uDot]
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  exact ht.eventually_const_lt hlt

lemma ev_within_A_C (k : ℕ) (i j l : Fin k) :
    ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      0 < uDot (uA (uτ i h)) (uA (uτ j h)) (uC k h (uτ l h)) := by
  have hcont : Continuous (fun h => uDot (uA (uτ i h)) (uA (uτ j h)) (uC k h (uτ l h))) :=
    cont_uDot (cont_path_A i) (cont_path_A j) (cont_path_C k l)
  have ht := tendsto_nhdsWithin_zero hcont
  have hlt : 0 < uDot (uA (uτ i 0)) (uA (uτ j 0)) (uC k 0 (uτ l 0)) := by
    rw [uτ_zero, uτ_zero, uτ_zero, uA_zero, uC_zero]
    simp only [uDot]
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    ring_nf
    rw [us_sq]
    norm_num
  exact ht.eventually_const_lt hlt

lemma dist_A0_B0 (k : ℕ) : dist (uA 0) (uB k 0 0) = 1 := by
  rw [uA_zero, uB_zero, dist_eq_norm]
  have hsq : ‖(!₂[0, 0] : E) - !₂[1, 0]‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 hsq

lemma dist_A0_C0 (k : ℕ) : dist (uA 0) (uC k 0 0) = 1 := by
  rw [uA_zero, uC_zero, dist_eq_norm]
  have hsq : ‖(!₂[0, 0] : E) - !₂[1 / 2, us / 2]‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    ring_nf
    rw [us_sq]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 hsq

lemma dist_B0_C0 (k : ℕ) : dist (uB k 0 0) (uC k 0 0) = 1 := by
  rw [uB_zero, uC_zero, dist_eq_norm]
  have hsq : ‖(!₂[1, 0] : E) - !₂[1 / 2, us / 2]‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    ring_nf
    rw [us_sq]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 hsq

lemma ev_dist_gt {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g)
    (hlim : dist (f 0) (g 0) = 1) :
    ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), 1 / 2 < dist (f h) (g h) := by
  have hcont : Continuous (fun h => dist (f h) (g h)) := hf.dist hg
  have ht := tendsto_nhdsWithin_zero hcont
  have hlt : 1 / 2 < dist (f 0) (g 0) := by rw [hlim]; norm_num
  exact ht.eventually_const_lt hlt

lemma eventually_Good (k : ℕ) : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), Good k h := by
  have hL : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ i j l : Fin k, uL k h (uτ i h) (uτ l h) (uτ j h) < 0 :=
    eventually_forall_fintype (fun i => eventually_forall_fintype (fun j =>
      eventually_forall_fintype (fun l => ev_L k i j l)))
  have hHp : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ i j l : Fin k, (l : ℕ) < (j : ℕ) → 0 < uH k h i j l :=
    eventually_forall_fintype (fun i => eventually_forall_fintype (fun j =>
      eventually_forall_fintype (fun l => by
        by_cases hlj : (l : ℕ) < (j : ℕ)
        · exact (ev_H_pos k i j l hlj).mono (fun h hh _ => hh)
        · exact Filter.Eventually.of_forall (fun h hh => False.elim (hlj hh)))))
  have hHn : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ i j l : Fin k,
      (j : ℕ) + ((k : ℕ) - (i : ℕ)) ≤ (l : ℕ) → uH k h i j l < 0 :=
    eventually_forall_fintype (fun i => eventually_forall_fintype (fun j =>
      eventually_forall_fintype (fun l => by
        by_cases hcond : (j : ℕ) + ((k : ℕ) - (i : ℕ)) ≤ (l : ℕ)
        · exact (ev_H_neg k i j l hcond).mono (fun h hh _ => hh)
        · exact Filter.Eventually.of_forall (fun h hh => False.elim (hcond hh)))))
  have hC : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ i j l : Fin k,
      0 < uDot (uA (uτ i h)) (uB k h (uτ j h)) (uC k h (uτ l h)) :=
    eventually_forall_fintype (fun i => eventually_forall_fintype (fun j =>
      eventually_forall_fintype (fun l => ev_Cdot k i j l)))
  have hwB : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ i j l : Fin k,
      0 < uDot (uA (uτ i h)) (uA (uτ j h)) (uB k h (uτ l h)) :=
    eventually_forall_fintype (fun i => eventually_forall_fintype (fun j =>
      eventually_forall_fintype (fun l => ev_within_A_B k i j l)))
  have hwC : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ i j l : Fin k,
      0 < uDot (uA (uτ i h)) (uA (uτ j h)) (uC k h (uτ l h)) :=
    eventually_forall_fintype (fun i => eventually_forall_fintype (fun j =>
      eventually_forall_fintype (fun l => ev_within_A_C k i j l)))
  have hdAB : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ i j : Fin k,
      1 / 2 < dist (uA (uτ i h)) (uB k h (uτ j h)) :=
    eventually_forall_fintype (fun i => eventually_forall_fintype (fun j =>
      ev_dist_gt (cont_path_A i) (cont_path_B k j) (by simpa [uτ_zero] using dist_A0_B0 k)))
  have hdAC : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ i j : Fin k,
      1 / 2 < dist (uA (uτ i h)) (uC k h (uτ j h)) :=
    eventually_forall_fintype (fun i => eventually_forall_fintype (fun j =>
      ev_dist_gt (cont_path_A i) (cont_path_C k j) (by simpa [uτ_zero] using dist_A0_C0 k)))
  have hdBC : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ i j : Fin k,
      1 / 2 < dist (uB k h (uτ i h)) (uC k h (uτ j h)) :=
    eventually_forall_fintype (fun i => eventually_forall_fintype (fun j =>
      ev_dist_gt (cont_path_B k i) (cont_path_C k j) (by simpa [uτ_zero] using dist_B0_C0 k)))
  exact hL.and (hHp.and (hHn.and (hC.and (hwB.and (hwC.and (hdAB.and (hdAC.and hdBC)))))))

noncomputable def Acl (k : ℕ) (h : ℝ) : Finset E :=
  Finset.univ.image (fun i : Fin k => uA (uτ i h))

noncomputable def Bcl (k : ℕ) (h : ℝ) : Finset E :=
  Finset.univ.image (fun i : Fin k => uB k h (uτ i h))

noncomputable def Ccl (k : ℕ) (h : ℝ) : Finset E :=
  Finset.univ.image (fun i : Fin k => uC k h (uτ i h))

noncomputable def Uset (k : ℕ) (h : ℝ) : Finset E :=
  Acl k h ∪ Bcl k h ∪ Ccl k h

lemma τ_injective {k : ℕ} {h : ℝ} (hh : h ≠ 0) : Function.Injective (fun i : Fin k => uτ i h) := by
  intro i i' hii'
  apply Fin.ext
  have h1 : ((i : ℕ) : ℝ) + 1 = ((i' : ℕ) : ℝ) + 1 := mul_right_cancel₀ hh hii'
  have h2 : ((i : ℕ) : ℝ) = (i' : ℕ) := add_right_cancel h1
  exact_mod_cast h2

lemma card_Acl (k : ℕ) {h : ℝ} (hh : h ≠ 0) : (Acl k h).card = k := by
  unfold Acl
  rw [Finset.card_image_of_injective _ (fun i i' hii' => τ_injective hh (uA_injective hii'))]
  simp

lemma card_Bcl (k : ℕ) {h : ℝ} (hh : h ≠ 0) : (Bcl k h).card = k := by
  unfold Bcl
  rw [Finset.card_image_of_injective _ (fun i i' hii' => τ_injective hh (uB_injective k h hii'))]
  simp

lemma card_Ccl (k : ℕ) {h : ℝ} (hh : h ≠ 0) : (Ccl k h).card = k := by
  unfold Ccl
  rw [Finset.card_image_of_injective _ (fun i i' hii' => τ_injective hh (uC_injective k h hii'))]
  simp

lemma disjoint_AB (k : ℕ) (h : ℝ) (hg : Good k h) : Disjoint (Acl k h) (Bcl k h) := by
  rcases hg with ⟨-, -, -, -, -, -, hdAB, -, -⟩
  apply Finset.disjoint_left.mpr
  intro x hxA hxB
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hxA
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hxB
  have heq : uA (uτ i h) = uB k h (uτ j h) := hi.trans hj.symm
  have hd := hdAB i j
  rw [heq] at hd
  norm_num at hd

lemma disjoint_AC (k : ℕ) (h : ℝ) (hg : Good k h) : Disjoint (Acl k h) (Ccl k h) := by
  rcases hg with ⟨-, -, -, -, -, -, -, hdAC, -⟩
  apply Finset.disjoint_left.mpr
  intro x hxA hxC
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hxA
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hxC
  have heq : uA (uτ i h) = uC k h (uτ j h) := hi.trans hj.symm
  have hd := hdAC i j
  rw [heq] at hd
  norm_num at hd

lemma disjoint_BC (k : ℕ) (h : ℝ) (hg : Good k h) : Disjoint (Bcl k h) (Ccl k h) := by
  rcases hg with ⟨-, -, -, -, -, -, -, -, hdBC⟩
  apply Finset.disjoint_left.mpr
  intro x hxB hxC
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hxB
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hxC
  have heq : uB k h (uτ i h) = uC k h (uτ j h) := hi.trans hj.symm
  have hd := hdBC i j
  rw [heq] at hd
  norm_num at hd

lemma card_Uset (k : ℕ) {h : ℝ} (hh : h ≠ 0) (hg : Good k h) : (Uset k h).card = 3 * k := by
  have hAB := disjoint_AB k h hg
  have hAC := disjoint_AC k h hg
  have hBC := disjoint_BC k h hg
  have hdisj : Disjoint (Acl k h ∪ Bcl k h) (Ccl k h) := by
    rw [Finset.disjoint_union_left]
    exact ⟨hAC, hBC⟩
  unfold Uset
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hAB,
    card_Acl k hh, card_Bcl k hh, card_Ccl k hh]
  omega

lemma mem_T_Uset (k : ℕ) (h : ℝ) {x : E} (hx : x ∈ Uset k h) : uT k h x ∈ Uset k h := by
  unfold Uset Acl Bcl Ccl at hx ⊢
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
  rcases hx with (⟨i, hi⟩ | ⟨i, hi⟩) | ⟨i, hi⟩
  · refine Or.inl (Or.inr ⟨i, ?_⟩)
    rw [← hi, uT_A]
  · refine Or.inr ⟨i, ?_⟩
    rw [← hi]
    rfl
  · refine Or.inl (Or.inl ⟨i, ?_⟩)
    rw [← hi, uT_C]

lemma mem_T2_Uset (k : ℕ) (h : ℝ) {x : E} (hx : x ∈ Uset k h) :
    uT k h (uT k h x) ∈ Uset k h :=
  mem_T_Uset k h (mem_T_Uset k h hx)

lemma uT_injective (k : ℕ) (h : ℝ) : Function.Injective (uT k h) := by
  intro x y hxy
  have h2 := congrArg (fun p => uT k h (uT k h p)) hxy
  simpa [uT_triple] using h2

lemma count_T (k : ℕ) (h : ℝ) (p q : E) :
    diameterDiskCount (Uset k h) p q = diameterDiskCount (Uset k h) (uT k h p) (uT k h q) := by
  classical
  unfold diameterDiskCount
  apply Finset.card_bij' (fun x _ => uT k h x) (fun x _ => uT k h (uT k h x))
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨mem_T_Uset k h hx.1, (mem_disk_T_iff k h x p q).1 hx.2⟩
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨mem_T2_Uset k h hx.1, ?_⟩
    apply (mem_disk_T_iff k h (uT k h (uT k h x)) p q).2
    simpa [uT_triple] using hx.2
  · intro x hx
    exact uT_triple k h x
  · intro x hx
    exact uT_triple k h x

lemma uDot_A_eq (k : ℕ) (h t p q : ℝ) :
    uDot (uA t) (uB k h q) (uA p) = (t - p) * uL k h t p q := by
  unfold uDot uL
  rw [uA_sub t p, inner_smul_left]
  simp

lemma τ_le_iff {k : ℕ} {h : ℝ} (hh : 0 < h) (i l : Fin k) :
    uτ l h ≤ uτ i h ↔ (l : ℕ) ≤ (i : ℕ) := by
  unfold uτ
  constructor
  · intro hle
    have h1 := (mul_le_mul_iff_left₀ hh).1 hle
    have h2 : ((l : ℕ) : ℝ) ≤ (i : ℕ) := by linarith
    exact_mod_cast h2
  · intro hle
    apply mul_le_mul_of_nonneg_right _ (le_of_lt hh)
    have h2 : ((l : ℕ) : ℝ) ≤ (i : ℕ) := by exact_mod_cast hle
    linarith

lemma τ_lt_iff {k : ℕ} {h : ℝ} (hh : 0 < h) (i l : Fin k) :
    uτ l h < uτ i h ↔ (l : ℕ) < (i : ℕ) := by
  unfold uτ
  constructor
  · intro hlt
    have h1 := (mul_lt_mul_iff_left₀ hh).1 hlt
    have h2 : ((l : ℕ) : ℝ) < (i : ℕ) := by linarith
    exact_mod_cast h2
  · intro hlt
    apply mul_lt_mul_of_pos_right _ hh
    have h2 : ((l : ℕ) : ℝ) < (i : ℕ) := by exact_mod_cast hlt
    linarith

lemma uDot_B_eq (k : ℕ) (h t q x : ℝ) :
    uDot (uA t) (uB k h q) (uB k h x) =
      -(x - q) * ⟪uB k h x - uA t, uM x q⟫_ℝ := by
  unfold uDot
  rw [uB_sub k h x q, inner_smul_right]

lemma mem_B_bounds (k : ℕ) {h : ℝ} (hh : 0 < h) (hg : Good k h) (i j l : Fin k)
    (hmem : uB k h (uτ l h) ∈ Metric.closedBall (midpoint ℝ (uA (uτ i h)) (uB k h (uτ j h)))
        (dist (uA (uτ i h)) (uB k h (uτ j h)) / 2)) :
    (j : ℕ) ≤ (l : ℕ) ∧ (l : ℕ) < (j : ℕ) + ((k : ℕ) - (i : ℕ)) := by
  rcases hg with ⟨-, hHp, hHn, -, -, -, -, -, -⟩
  have hD : uDot (uA (uτ i h)) (uB k h (uτ j h)) (uB k h (uτ l h)) ≤ 0 :=
    (mem_disk_iff_uDot _ _ _).1 hmem
  have hDeq : uDot (uA (uτ i h)) (uB k h (uτ j h)) (uB k h (uτ l h)) =
      (-(uτ l h - uτ j h) * h) * uH k h i j l := by
    rw [uDot_B_eq, uK_eq]
    ring
  constructor
  · by_contra hlt
    have hlj : (l : ℕ) < (j : ℕ) := lt_of_not_ge hlt
    have hH := hHp i j l hlj
    have hA : uτ l h - uτ j h < 0 := by
      have := (τ_lt_iff hh j l).2 hlj
      linarith
    have h1 : 0 < -(uτ l h - uτ j h) * h := by
      have := mul_neg_of_neg_of_pos hA hh
      linarith
    have hpos := mul_pos h1 hH
    rw [hDeq] at hD
    linarith
  · by_contra hlt
    have hcond : (j : ℕ) + ((k : ℕ) - (i : ℕ)) ≤ (l : ℕ) := le_of_not_gt hlt
    have hH := hHn i j l hcond
    have hik : ((i : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast i.isLt
    have hsub : ((k - i : ℕ) : ℝ) = (k : ℝ) - (i : ℕ) := Nat.cast_sub (le_of_lt i.isLt)
    have hcond' : ((j : ℕ) : ℝ) + ((k : ℝ) - (i : ℕ)) ≤ (l : ℕ) := by
      have hcast : (((j : ℕ) + (k - i : ℕ) : ℕ) : ℝ) ≤ (l : ℕ) := by exact_mod_cast hcond
      rw [Nat.cast_add, hsub] at hcast
      exact hcast
    have hld : 0 < ((l : ℕ) : ℝ) - (j : ℕ) := by nlinarith [hcond', hik]
    have hA : 0 < uτ l h - uτ j h := by
      have hprod := mul_pos hld hh
      have hsubτ : uτ l h - uτ j h = (((l : ℕ) : ℝ) - (j : ℕ)) * h := by
        unfold uτ
        ring
      rw [hsubτ]
      exact hprod
    have h1 : -(uτ l h - uτ j h) * h < 0 := by
      have := mul_pos hA hh
      linarith
    have hpos := mul_pos_of_neg_of_neg h1 hH
    rw [hDeq] at hD
    linarith

lemma not_mem_C_AB (k : ℕ) (h : ℝ) (hg : Good k h) (i j l : Fin k) :
    uC k h (uτ l h) ∉ Metric.closedBall (midpoint ℝ (uA (uτ i h)) (uB k h (uτ j h)))
        (dist (uA (uτ i h)) (uB k h (uτ j h)) / 2) := by
  rcases hg with ⟨-, -, -, hC, -, -, -, -, -⟩
  intro hmem
  have := (mem_disk_iff_uDot _ _ _).1 hmem
  linarith [hC i j l]

lemma not_mem_B_within_A (k : ℕ) (h : ℝ) (hg : Good k h) (i j l : Fin k) :
    uB k h (uτ l h) ∉ Metric.closedBall (midpoint ℝ (uA (uτ i h)) (uA (uτ j h)))
        (dist (uA (uτ i h)) (uA (uτ j h)) / 2) := by
  rcases hg with ⟨-, -, -, -, hwB, -, -, -, -⟩
  intro hmem
  have := (mem_disk_iff_uDot _ _ _).1 hmem
  linarith [hwB i j l]

lemma not_mem_C_within_A (k : ℕ) (h : ℝ) (hg : Good k h) (i j l : Fin k) :
    uC k h (uτ l h) ∉ Metric.closedBall (midpoint ℝ (uA (uτ i h)) (uA (uτ j h)))
        (dist (uA (uτ i h)) (uA (uτ j h)) / 2) := by
  rcases hg with ⟨-, -, -, -, -, hwC, -, -, -⟩
  intro hmem
  have := (mem_disk_iff_uDot _ _ _).1 hmem
  linarith [hwC i j l]

lemma mem_A_iff (k : ℕ) {h : ℝ} (hh : 0 < h) (hg : Good k h) (i j l : Fin k) :
    uA (uτ l h) ∈ Metric.closedBall (midpoint ℝ (uA (uτ i h)) (uB k h (uτ j h)))
        (dist (uA (uτ i h)) (uB k h (uτ j h)) / 2) ↔ (l : ℕ) ≤ (i : ℕ) := by
  rcases hg with ⟨hL, -, -, -, -, -, -, -, -⟩
  have hLi := hL i j l
  rw [mem_disk_iff_uDot, uDot_A_eq]
  have hsub : uτ i h - uτ l h = (((i : ℕ) : ℝ) - (l : ℕ)) * h := by
    unfold uτ
    ring
  constructor
  · intro hle
    have htp : 0 ≤ uτ i h - uτ l h := by
      by_contra hneg
      have hneg' : uτ i h - uτ l h < 0 := lt_of_not_ge hneg
      have hpos := mul_pos_of_neg_of_neg hneg' hLi
      linarith
    have := (τ_le_iff hh i l).1 (by linarith [htp])
    exact this
  · intro hli
    have hle := (τ_le_iff hh i l).2 hli
    have htp : 0 ≤ uτ i h - uτ l h := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos htp (le_of_lt hLi)

lemma count_AB_le (k : ℕ) {h : ℝ} (hh : 0 < h) (hg : Good k h) (i j : Fin k) :
    diameterDiskCount (Uset k h) (uA (uτ i h)) (uB k h (uτ j h)) ≤ k + 1 := by
  classical
  unfold diameterDiskCount
  let AI : Finset E := (Finset.univ.filter (fun l : Fin k => l ≤ i)).image (fun l : Fin k => uA (uτ l h))
  let BI : Finset E := (Finset.univ.filter (fun l : Fin k => j ≤ l ∧ l < j + (k - i))).image
    (fun l : Fin k => uB k h (uτ l h))
  have hfilter_sub : (Uset k h).filter (fun x => x ∈ Metric.closedBall
      (midpoint ℝ (uA (uτ i h)) (uB k h (uτ j h)))
        (dist (uA (uτ i h)) (uB k h (uτ j h)) / 2)) ⊆ AI ∪ BI := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxS, hdisk⟩ := hx
    unfold Uset Acl Bcl Ccl at hxS
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hxS
    rcases hxS with (⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩
    · apply Finset.mem_union.mpr
      left
      exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_A_iff k hh hg i j l).1 hdisk⟩, rfl⟩
    · apply Finset.mem_union.mpr
      right
      exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_B_bounds k hh hg i j l hdisk⟩, rfl⟩
    · exact False.elim (not_mem_C_AB k h hg i j l hdisk)
  have hcard := Finset.card_le_card hfilter_sub
  have hinjA : Function.Injective (fun l : Fin k => uA (uτ l h)) :=
    fun a b hab => τ_injective (ne_of_gt hh) (uA_injective hab)
  have hinjB : Function.Injective (fun l : Fin k => uB k h (uτ l h)) :=
    fun a b hab => τ_injective (ne_of_gt hh) (uB_injective k h hab)
  have hAI : AI.card ≤ (i : ℕ) + 1 := by
    unfold AI
    rw [Finset.card_image_of_injective _ hinjA]
    have hsub : Finset.univ.filter (fun l : Fin k => l ≤ i) ⊆ Finset.Iic i := by
      intro l hl
      exact Finset.mem_Iic.mpr (Finset.mem_filter.mp hl).2
    have := Finset.card_le_card hsub
    rwa [Fin.card_Iic] at this
  have hBI : BI.card ≤ k - (i : ℕ) := by
    unfold BI
    rw [Finset.card_image_of_injective _ hinjB]
    have hcard_le : (Finset.univ.filter (fun l : Fin k => j ≤ l ∧ l < j + (k - i))).card ≤
        (Finset.range (k - (i : ℕ))).card := by
      apply Finset.card_le_card_of_injOn (fun l : Fin k => (l : ℕ) - (j : ℕ))
      · intro l hl
        have hcond := (Finset.mem_filter.mp hl).2
        apply Finset.mem_range.mpr
        dsimp
        omega
      · intro l1 h1 l2 h2 heq
        apply Fin.ext
        have h1c := (Finset.mem_filter.mp h1).2
        have h2c := (Finset.mem_filter.mp h2).2
        dsimp at heq
        omega
    rwa [Finset.card_range] at hcard_le
  have hunion : (AI ∪ BI).card ≤ AI.card + BI.card := Finset.card_union_le _ _
  have hi : (i : ℕ) < k := i.isLt
  have hsum : AI.card + BI.card ≤ k + 1 := by omega
  exact hcard.trans (hunion.trans hsum)

lemma count_AA_le (k : ℕ) {h : ℝ} (hh : h ≠ 0) (hg : Good k h) (i j : Fin k) :
    diameterDiskCount (Uset k h) (uA (uτ i h)) (uA (uτ j h)) ≤ k + 1 := by
  classical
  unfold diameterDiskCount
  have hsub : (Uset k h).filter (fun x => x ∈ Metric.closedBall
      (midpoint ℝ (uA (uτ i h)) (uA (uτ j h))) (dist (uA (uτ i h)) (uA (uτ j h)) / 2)) ⊆ Acl k h := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxS, hdisk⟩ := hx
    unfold Uset Acl Bcl Ccl at hxS
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hxS
    rcases hxS with (⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩
    · exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
    · exact False.elim (not_mem_B_within_A k h hg i j l hdisk)
    · exact False.elim (not_mem_C_within_A k h hg i j l hdisk)
  have hcard := Finset.card_le_card hsub
  rw [card_Acl k hh] at hcard
  exact hcard.trans (Nat.le_succ k)

lemma count_symm (S : Finset E) (p q : E) :
    diameterDiskCount S p q = diameterDiskCount S q p := by
  classical
  unfold diameterDiskCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro x hx
  rw [midpoint_comm, dist_comm]

lemma count_BC (k : ℕ) (h : ℝ) (i j : Fin k) :
    diameterDiskCount (Uset k h) (uB k h (uτ i h)) (uC k h (uτ j h)) =
      diameterDiskCount (Uset k h) (uA (uτ i h)) (uB k h (uτ j h)) := by
  have ht := count_T k h (uA (uτ i h)) (uB k h (uτ j h))
  rw [uT_A] at ht
  exact ht.symm

lemma count_BB (k : ℕ) (h : ℝ) (i j : Fin k) :
    diameterDiskCount (Uset k h) (uB k h (uτ i h)) (uB k h (uτ j h)) =
      diameterDiskCount (Uset k h) (uA (uτ i h)) (uA (uτ j h)) := by
  have ht := count_T k h (uA (uτ i h)) (uA (uτ j h))
  rw [uT_A, uT_A] at ht
  exact ht.symm

lemma count_CC (k : ℕ) (h : ℝ) (i j : Fin k) :
    diameterDiskCount (Uset k h) (uC k h (uτ i h)) (uC k h (uτ j h)) =
      diameterDiskCount (Uset k h) (uA (uτ i h)) (uA (uτ j h)) := by
  have ht := count_T k h (uB k h (uτ i h)) (uB k h (uτ j h))
  have hb := count_BB k h i j
  exact ht.symm.trans hb

lemma count_CA (k : ℕ) (h : ℝ) (i j : Fin k) :
    diameterDiskCount (Uset k h) (uC k h (uτ i h)) (uA (uτ j h)) =
      diameterDiskCount (Uset k h) (uA (uτ i h)) (uB k h (uτ j h)) := by
  have ht := count_T k h (uB k h (uτ i h)) (uC k h (uτ j h))
  rw [uT_C] at ht
  have hbc := count_BC k h i j
  exact ht.symm.trans hbc

lemma count_le_of_mem (k : ℕ) {h : ℝ} (hh : 0 < h) (hg : Good k h) {p q : E}
    (hp : p ∈ Uset k h) (hq : q ∈ Uset k h) :
    diameterDiskCount (Uset k h) p q ≤ k + 1 := by
  unfold Uset Acl Bcl Ccl at hp hq
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
  rcases hp with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · rcases hq with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · exact count_AA_le k (ne_of_gt hh) hg i j
    · exact count_AB_le k hh hg i j
    · rw [count_symm, count_CA k h j i]
      exact count_AB_le k hh hg j i
  · rcases hq with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [count_symm]
      exact count_AB_le k hh hg j i
    · rw [count_BB k h i j]
      exact count_AA_le k (ne_of_gt hh) hg i j
    · rw [count_BC k h i j]
      exact count_AB_le k hh hg i j
  · rcases hq with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [count_CA k h i j]
      exact count_AB_le k hh hg i j
    · rw [count_symm, count_BC k h j i]
      exact count_AB_le k hh hg j i
    · rw [count_CC k h i j]
      exact count_AA_le k (ne_of_gt hh) hg i j

lemma exists_subset_count_le (k : ℕ) {h : ℝ} (hh : 0 < h) (hg : Good k h)
    {n : ℕ} (hn : n ≤ 3 * k) :
    ∃ S : Finset E, S.card = n ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      diameterDiskCount S p q ≤ k + 1 := by
  classical
  have hcard := card_Uset k (ne_of_gt hh) hg
  obtain ⟨S, hS, hSn⟩ := Finset.exists_subset_card_eq (hcard ▸ hn)
  refine ⟨S, hSn, ?_⟩
  intro p hp q hq hpq
  unfold diameterDiskCount
  exact (Finset.card_le_card (Finset.filter_subset_filter _ hS)).trans
    (count_le_of_mem k hh hg (hS hp) (hS hq))

lemma exists_good (k : ℕ) : ∃ h : ℝ, 0 < h ∧ Good k h := by
  have h := ((eventually_Good k).and self_mem_nhdsWithin).exists
  obtain ⟨x, hx, hmem⟩ := h
  exact ⟨x, hmem, hx⟩

end Upper

end OMA.S_mo_195070

theorem Task.claim_holds : OMA.S_mo_195070.Claim := by
  intro n hn
  refine ⟨?_, ?_⟩
  · intro S hcard
    exact OMA.S_mo_195070.lower_bound n hn S hcard
  · let k := (n + 2) / 3
    have hnk : n ≤ 3 * k := by
      dsimp [k]
      have hdiv := Nat.div_add_mod (n + 2) 3
      have hmod := Nat.mod_lt (n + 2) (by norm_num : 0 < 3)
      omega
    obtain ⟨h, hh, hg⟩ := OMA.S_mo_195070.Upper.exists_good k
    obtain ⟨S, hcardS, hcount⟩ := OMA.S_mo_195070.Upper.exists_subset_count_le k hh hg hnk
    exact ⟨S, hcardS, fun p hp q hq hpq => hcount p hp q hq hpq⟩

theorem OMA.solution : type_of% @OMA.S_mo_195070.main := Task.claim_holds
