import OMAStatements.S_arxiv_2103_10004
import Mathlib

open Set Metric

namespace OMA.R_arxiv_2103_10004_R2

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def gridPoint {n : ℕ} (M : ℕ) (u : Fin n → ℤ) : Space n :=
  WithLp.toLp 2 (fun i ↦ (u i : ℝ) / (M : ℝ))

private def inGrid {n : ℕ} (R M : ℕ) (S : Finset (Fin n → ℤ)) : Prop :=
  ∀ u ∈ S, ∀ i, |u i| ≤ (((R + 1) * M : ℕ) : ℤ)

private noncomputable def hull {n : ℕ} (M : ℕ) (S : Finset (Fin n → ℤ)) : Set (Space n) :=
  convexHull ℝ (gridPoint M '' (S : Set (Fin n → ℤ)))

private noncomputable def pad (n M : ℕ) : ℝ := 1 + (n : ℝ) / M

/-- At most `2^n` smaller positive homothets suffice for compact convex bodies. -/
private abbrev Covering (n : ℕ) : Prop :=
  ∀ K : Set (Space n), Convex ℝ K → IsCompact K → (interior K).Nonempty →
    ∃ T : Finset (Space n × ℝ), T.card ≤ 2 ^ n ∧
      (∀ p ∈ T, 0 < p.2 ∧ p.2 < 1) ∧
        K ⊆ ⋃ p ∈ T, (fun x ↦ p.1 + p.2 • x) '' K

/-- The three-dimensional case of Aiger, Har-Peled and Žužić. -/
def H1 : Prop := Covering 3

/-- A normalized convex body is sandwiched by a bounded integer-grid polytope. -/
def H2 : Prop :=
  ∀ (n R M : ℕ), 0 < n → 0 < M → ∀ K : Set (Space n), Convex ℝ K →
    closedBall 0 1 ⊆ K → K ⊆ closedBall 0 (R : ℝ) →
    ∃ S : Finset (Fin n → ℤ), inGrid R M S ∧ K ⊆ hull M S ∧
      hull M S ⊆ (fun x ↦ pad n M • x) '' K

/-- A certificate at one finite mesh, with a common contraction allowing for rounding. -/
def H3 : Prop :=
  ∀ (n R : ℕ), 4 ≤ n → ∃ (M : ℕ) (c : ℝ), 0 < M ∧ 0 < c ∧ c * pad n M < 1 ∧
    ∀ S : Finset (Fin n → ℤ), inGrid R M S → closedBall 0 1 ⊆ hull M S →
      ∃ V : Finset (Space n), V.card ≤ 2 ^ n ∧
        hull M S ⊆ ⋃ v ∈ V, (fun x ↦ v + c • x) '' hull M S

theorem normalize_convex_body (n : ℕ) (K : Set (Space n))
    (hc : Convex ℝ K) (hk : IsCompact K) (hi : (interior K).Nonempty) :
    ∃ (a : Space n) (r : ℝ) (R : ℕ) (L : Set (Space n)),
      0 < r ∧ Convex ℝ L ∧ IsCompact L ∧ closedBall 0 1 ⊆ L ∧
      L ⊆ closedBall 0 (R : ℝ) ∧ (fun x ↦ a + r • x) '' L = K := by
  obtain ⟨a, ha⟩ := hi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior a ha
  let r : ℝ := ε / 2
  have hr : 0 < r := by dsimp [r]; positivity
  let g : Space n → Space n := fun x ↦ r⁻¹ • (x-a)
  let L : Set (Space n) := g '' K
  have hgc : Continuous g := continuous_const_smul _ |>.comp (continuous_id.sub continuous_const)
  have hcompact : IsCompact L := hk.image hgc
  have hconv : Convex ℝ L := by
    let f : Space n →ᵃ[ℝ] Space n :=
      r⁻¹ • (AffineMap.id ℝ (Space n) - AffineMap.const ℝ (Space n) a)
    have hf : ⇑f = g := by ext x; simp [f, g]
    rw [← hf] at *
    exact hc.affine_image f
  have hinv (x : Space n) : a + r • g x = x := by
    simp [g, smul_smul, hr.ne', add_sub_cancel]
  have hinv' (x : Space n) : g (a + r • x) = x := by
    simp [g, smul_smul, hr.ne']
  have hinner : closedBall (0 : Space n) 1 ⊆ L := by
    intro x hx
    refine ⟨a+r • x, ?_, hinv' x⟩
    apply interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm]
    have hxnorm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hnorm : ‖a + r • x - a‖ = r * ‖x‖ := by simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    rw [hnorm]
    dsimp [r]
    nlinarith [mul_le_mul_of_nonneg_left hxnorm hr.le]
  obtain ⟨M, hM⟩ := hcompact.isBounded.subset_closedBall 0
  obtain ⟨R, hR⟩ := exists_nat_gt M
  have houter : L ⊆ closedBall 0 (R : ℝ) := fun x hx ↦
    (Metric.mem_closedBall.mp (hM hx)).trans hR.le
  refine ⟨a, r, R, L, hr, hconv, hcompact, hinner, houter, ?_⟩
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa [hinv] using hz
  · intro hx
    exact ⟨g x, ⟨x, hx, rfl⟩, hinv x⟩


private noncomputable def faceIndices {E : Type*} (T : Finset ((E × ℝ) × ℝ)) (a : ℝ) :
    Finset ((E × ℝ) × ℝ) := by
  classical
  exact T.filter fun p ↦ ∃ t ∈ Icc (0 : ℝ) 1, p.1.2 + p.2 * t = a

/-- A homothet of a unit-height prism meets at most one base face. -/
private theorem ends_disjoint {E : Type*} (T : Finset ((E × ℝ) × ℝ))
    (hT : ∀ p ∈ T, 0 < p.2 ∧ p.2 < 1) :
    Disjoint (faceIndices T 0) (faceIndices T 1) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro p hp hq
  obtain ⟨hpT, s, hs, hps⟩ := Finset.mem_filter.mp hp
  obtain ⟨_, t, ht, hpt⟩ := Finset.mem_filter.mp hq
  obtain ⟨hc, hc'⟩ := hT p hpT
  have hstart : p.1.2 ≤ 0 := by linarith [mul_nonneg hc.le hs.1]
  have hfinish : p.1.2 + p.2 * t < 1 := by
    linarith [mul_le_mul_of_nonneg_left ht.2 hc.le]
  exact (ne_of_lt hfinish) hpt

/-- Slicing a cover of a prism at the end with fewer copies halves the bound. -/
private theorem covering_of_succ (n : ℕ) (h : Covering (n + 1)) : Covering n := by
  classical
  intro K hK hcompact hinside
  let e : (Space n × ℝ) ≃L[ℝ] Space (n + 1) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  let P : Set (Space n × ℝ) := K ×ˢ Icc 0 1
  have hP : Convex ℝ P := hK.prod (convex_Icc 0 1)
  have hcP : IsCompact P := hcompact.prod isCompact_Icc
  have hiP : (interior P).Nonempty := by
    change (interior (K ×ˢ Icc (0 : ℝ) 1)).Nonempty
    rw [interior_prod_eq, interior_Icc]
    exact hinside.prod ⟨1 / 2, by norm_num⟩
  have hce : Convex ℝ (e '' P) := hP.linear_image e.toLinearEquiv.toLinearMap
  have hie : (interior (e '' P)).Nonempty := by
    change (interior (e.toHomeomorph '' P)).Nonempty
    rw [← e.toHomeomorph.image_interior]
    exact hiP.image _
  obtain ⟨T, hT, hfactors, hcov⟩ := h (e '' P) hce (hcP.image e.continuous) hie
  let pull (p : Space (n + 1) × ℝ) : (Space n × ℝ) × ℝ := (e.symm p.1, p.2)
  let U := T.image pull
  have hU : U.card ≤ 2 ^ n * 2 := by
    rw [← pow_succ]
    exact Finset.card_image_le.trans hT
  have hUscale : ∀ p ∈ U, 0 < p.2 ∧ p.2 < 1 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact hfactors q hq
  have hUcover : P ⊆ ⋃ p ∈ U, (fun x ↦ p.1 + p.2 • x) '' P := by
    intro x hx
    have hex := hcov (mem_image_of_mem e hx)
    simp only [mem_iUnion, mem_image] at hex ⊢
    obtain ⟨p, hp, _, ⟨y, hy, rfl⟩, heq⟩ := hex
    refine ⟨pull p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, y, hy, ?_⟩
    simpa [pull] using congrArg e.symm heq
  let face := faceIndices U
  have hd : Disjoint (face 0) (face 1) := ends_disjoint U hUscale
  have hs : (face 0).card + (face 1).card ≤ 2 ^ n * 2 := by
    rw [← Finset.card_union_of_disjoint hd]
    exact (Finset.card_le_card (Finset.union_subset
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans hU
  have hsmall : ∃ a ∈ Icc (0 : ℝ) 1, (face a).card ≤ 2 ^ n := by
    by_cases h0 : (face 0).card ≤ 2 ^ n
    · exact ⟨0, by norm_num, h0⟩
    · exact ⟨1, by norm_num, by omega⟩
  obtain ⟨a, ha, hac⟩ := hsmall
  let project (p : (Space n × ℝ) × ℝ) : Space n × ℝ := (p.1.1, p.2)
  refine ⟨(face a).image project, Finset.card_image_le.trans hac, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact hUscale q (Finset.mem_filter.mp hq).1
  · intro x hx
    have hx' := hUcover (show (x, a) ∈ P from ⟨hx, ha⟩)
    simp only [mem_iUnion, mem_image] at hx' ⊢
    obtain ⟨p, hp, y, hy, heq⟩ := hx'
    have hpa : p ∈ face a :=
      Finset.mem_filter.mpr ⟨hp, y.2, hy.2, congrArg Prod.snd heq⟩
    exact ⟨project p, Finset.mem_image.mpr ⟨p, hpa, rfl⟩, y.1, hy.1,
      congrArg Prod.fst heq⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2103_10004.main := by
  classical
  intro h1 h2 h3 n hn K hKc hKk hKi
  by_cases hn' : 4 ≤ n
  swap
  · have hcover : Covering n := by
      interval_cases n
      · exact covering_of_succ 1 (covering_of_succ 2 h1)
      · exact covering_of_succ 2 h1
      · exact h1
    exact hcover K hKc hKk hKi
  obtain ⟨a, r, R, L, hr, hLc, _, hLi, hLb, hLK⟩ := normalize_convex_body n K hKc hKk hKi
  obtain ⟨M, c, hM, hc, hsmall, hgrid⟩ := h3 n R hn'
  obtain ⟨S, hS, hLP, hPL⟩ := h2 n R M hn hM L hLc hLi hLb
  obtain ⟨V, hV, hcover⟩ := hgrid S hS (hLi.trans hLP)
  let μ := c * pad n M
  have hpad : 0 < pad n M := by unfold pad; positivity
  have hμ : 0 < μ := mul_pos hc hpad
  let shift (v : Space n) : Space n × ℝ := (a + r • v - μ • a, μ)
  refine ⟨V.image shift, Finset.card_image_le.trans hV, ?_, ?_⟩
  · intro p hp
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hμ, hsmall⟩
  · intro x hx
    rw [← hLK] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hy' := hcover (hLP hy)
    simp only [Set.mem_iUnion, Set.mem_image] at hy'
    obtain ⟨v, hv, p, hp, rfl⟩ := hy'
    obtain ⟨w, hw, rfl⟩ := hPL hp
    apply Set.mem_iUnion.mpr
    refine ⟨shift v, Set.mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨v, hv, rfl⟩, ?_⟩⟩
    refine ⟨a + r • w, ?_, ?_⟩
    · rw [← hLK]
      exact ⟨w, hw, rfl⟩
    · dsimp [shift, μ]
      simp only [smul_add, smul_smul]
      rw [mul_comm (c * pad n M) r]
      abel

end OMA.R_arxiv_2103_10004_R2
