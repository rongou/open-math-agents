import OMAStatements.S_mo_3307

/-!
# Reduction of MathOverflow 3307 to the periodic empty-strip lemma and the aperiodic case

We split MO 3307 (whether every planar set `S` of uniform density `1` misses triangles of
arbitrarily large area) into two substantive, complementary hypotheses:

* `H1` (**Periodic Empty-Strip Lemma**, provable special case): every planar set `S` of uniform
  density `1` admitting a nonzero translation period `v ≠ 0` (`∀ x, x ∈ S ↔ x + v ∈ S`) is
  disjoint from an infinite closed strip `{y | inner ℝ y u ∈ Set.Icc (c - δ) (c + δ)}` for some
  unit vector `u` (`‖u‖ = 1`) and half-width `δ > 0`.
* `H2` (**Aperiodic Remainder**, open case): every aperiodic planar set `S` of uniform density `1`
  (`∀ v ≠ 0, ¬ ∀ x, x ∈ S ↔ x + v ∈ S`) misses triangles of arbitrarily large area.

To combine `H1` and `H2` into `main`, we prove `large_empty_triangle_of_disjoint_strip`: whenever
a planar set `S` avoids a positive-width closed strip `{y | inner ℝ y u ∈ Set.Icc (c - δ) (c + δ)}`
with `‖u‖ = 1` and `δ > 0`, we extend `u` to an orthonormal basis `b` of `EuclideanSpace ℝ (Fin 2)`,
place three vertices `a, b_pt, c_pt` of base `L` and height `2δ` inside the strip, show their
convex hull stays in the strip (hence misses `S`), embed an isometric coordinate box of dimensions
`(L / 2) × δ` into `convexHull ℝ {a, b_pt, c_pt}` via explicit barycentric weights, and compute its
Lebesgue measure via `LinearIsometryEquiv.measurePreserving` and `Real.volume_Icc_pi`.

-- Credit: @bigdegenenergy
-/

namespace OMA.R_mo_3307_R1

open Metric MeasureTheory

/-- **Periodic Empty-Strip Lemma**: every planar set `S` of uniform density `1` that is invariant
under translation by some nonzero vector `v` misses an infinite closed strip of positive width. -/
def H1 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)),
    (∀ ε > 0, ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), ∀ r ≥ R,
        (S ∩ ball x r).Finite ∧
        |((S ∩ ball x r).ncard : ℝ) - Real.pi * r ^ 2| ≤ ε * (Real.pi * r ^ 2)) →
    (∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ S ↔ x + v ∈ S) →
    ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧
      ∃ c δ : ℝ, 0 < δ ∧
        Disjoint {y : EuclideanSpace ℝ (Fin 2) | inner ℝ y u ∈ Set.Icc (c - δ) (c + δ)} S

/-- **Aperiodic Remainder**: every planar set `S` of uniform density `1` with no nonzero
translation period misses triangles of arbitrarily large area. -/
def H2 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)),
    (∀ ε > 0, ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), ∀ r ≥ R,
        (S ∩ ball x r).Finite ∧
        |((S ∩ ball x r).ncard : ℝ) - Real.pi * r ^ 2| ≤ ε * (Real.pi * r ^ 2)) →
    (∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → ¬ ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ S ↔ x + v ∈ S) →
    ∀ A : ℝ, ∃ a b c : EuclideanSpace ℝ (Fin 2),
      Disjoint (convexHull ℝ {a, b, c}) S ∧
      ENNReal.ofReal A ≤ volume (convexHull ℝ {a, b, c})

lemma convex_combo_three {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) {x y z : E} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    {γ α β : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : γ + α + β = 1) :
    γ • x + α • y + β • z ∈ s := by
  by_cases hαβ : α + β = 0
  · have hα0 : α = 0 := by linarith
    have hβ0 : β = 0 := by linarith
    have hγ1 : γ = 1 := by linarith
    simpa [hα0, hβ0, hγ1] using hx
  · have hαβ_pos : 0 < α + β := lt_of_le_of_ne (by linarith) (Ne.symm hαβ)
    have hyz : (α / (α + β)) • y + (β / (α + β)) • z ∈ s :=
      hs hy hz (div_nonneg hα hαβ_pos.le) (div_nonneg hβ hαβ_pos.le) (by field_simp)
    have hfull := hs hx hyz hγ hαβ_pos.le (by linarith)
    have hmul1 : (α + β) * (α / (α + β)) = α := mul_div_cancel₀ α hαβ
    have hmul2 : (α + β) * (β / (α + β)) = β := mul_div_cancel₀ β hαβ
    simpa [smul_add, smul_smul, hmul1, hmul2, add_assoc] using hfull

lemma convex_closed_strip (u : EuclideanSpace ℝ (Fin 2)) (lo hi : ℝ) :
    Convex ℝ {y : EuclideanSpace ℝ (Fin 2) | inner ℝ y u ∈ Set.Icc lo hi} := by
  intro x hx y hy α β hα hβ hsum
  simp only [Set.mem_ofPred, Set.mem_Icc] at hx hy ⊢
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  constructor
  · calc
      lo = (α + β) * lo := by rw [hsum, one_mul]
      _ = α * lo + β * lo := by ring
      _ ≤ α * inner ℝ x u + β * inner ℝ y u :=
        add_le_add (mul_le_mul_of_nonneg_left hx.1 hα) (mul_le_mul_of_nonneg_left hy.1 hβ)
  · calc
      α * inner ℝ x u + β * inner ℝ y u ≤ α * hi + β * hi :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 hα) (mul_le_mul_of_nonneg_left hy.2 hβ)
      _ = (α + β) * hi := by ring
      _ = hi := by rw [hsum, one_mul]

lemma exists_orthonormalBasis_with_second
    (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)), b 1 = u := by
  have hon : Orthonormal ℝ (({1} : Set (Fin 2)).domRestrict (fun _ : Fin 2 => u)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (i.2.trans j.2.symm)
    simp only [hij, ↓reduceIte, Set.domRestrict_apply, real_inner_self_eq_norm_sq, hu, one_pow]
  obtain ⟨b, hb⟩ :=
    Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin 2)) hon
  exact ⟨b, hb 1 rfl⟩

lemma large_empty_triangle_of_disjoint_strip
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {c δ : ℝ} (hδ : 0 < δ)
    (hdisj : Disjoint {y : EuclideanSpace ℝ (Fin 2) | inner ℝ y u ∈ Set.Icc (c - δ) (c + δ)} S)
    (A : ℝ) :
    ∃ a b_pt c_pt : EuclideanSpace ℝ (Fin 2),
      Disjoint (convexHull ℝ {a, b_pt, c_pt}) S ∧
      ENNReal.ofReal A ≤ volume (convexHull ℝ {a, b_pt, c_pt}) := by
  obtain ⟨b, hb1⟩ := exists_orthonormalBasis_with_second u hu
  let L : ℝ := max (2 * max A 0 / δ) 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let wa : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, c - δ]
  let wb : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![L, c - δ]
  let wc : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, c + δ]
  let a : EuclideanSpace ℝ (Fin 2) := b.repr.symm wa
  let b_pt : EuclideanSpace ℝ (Fin 2) := b.repr.symm wb
  let c_pt : EuclideanSpace ℝ (Fin 2) := b.repr.symm wc
  refine ⟨a, b_pt, c_pt, ?_, ?_⟩
  · have hinner_symm : ∀ w : EuclideanSpace ℝ (Fin 2), inner ℝ (b.repr.symm w) u = w 1 := by
      intro w
      rw [← hb1, real_inner_comm, ← b.repr_apply_apply (b.repr.symm w) 1, b.repr.apply_symm_apply]
    have hsub :
        ({a, b_pt, c_pt} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          {y : EuclideanSpace ℝ (Fin 2) | inner ℝ y u ∈ Set.Icc (c - δ) (c + δ)} := by
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · simp only [Set.mem_ofPred, a, hinner_symm, wa, Set.mem_Icc]
        change c - δ ≤ c - δ ∧ c - δ ≤ c + δ
        exact ⟨le_rfl, by linarith⟩
      · simp only [Set.mem_ofPred, b_pt, hinner_symm, wb, Set.mem_Icc]
        change c - δ ≤ c - δ ∧ c - δ ≤ c + δ
        exact ⟨le_rfl, by linarith⟩
      · simp only [Set.mem_ofPred, c_pt, hinner_symm, wc, Set.mem_Icc]
        change c - δ ≤ c + δ ∧ c + δ ≤ c + δ
        exact ⟨by linarith, le_rfl⟩
    have hhull :
        convexHull ℝ ({a, b_pt, c_pt} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          {y : EuclideanSpace ℝ (Fin 2) | inner ℝ y u ∈ Set.Icc (c - δ) (c + δ)} :=
      convexHull_min hsub (convex_closed_strip u (c - δ) (c + δ))
    exact hdisj.mono_left hhull
  · let lo : Fin 2 → ℝ := ![0, c - δ]
    let hi : Fin 2 → ℝ := ![L / 2, c]
    let box : Set (Fin 2 → ℝ) := Set.Icc lo hi
    let f : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ) := fun x => WithLp.ofLp (b.repr x)
    have hf_mp : MeasurePreserving f volume volume :=
      (PiLp.volume_preserving_ofLp (ι := Fin 2)).comp b.repr.measurePreserving
    have hpre_sub : f ⁻¹' box ⊆ convexHull ℝ ({a, b_pt, c_pt} : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro x hx
      simp only [Set.mem_preimage, box, Set.mem_Icc] at hx
      have hx0_lo : 0 ≤ f x 0 := by simpa [lo] using hx.1 0
      have hx0_hi : f x 0 ≤ L / 2 := by simpa [hi] using hx.2 0
      have hx1_lo : c - δ ≤ f x 1 := by simpa [lo] using hx.1 1
      have hx1_hi : f x 1 ≤ c := by simpa [hi] using hx.2 1
      let α : ℝ := f x 0 / L
      let β : ℝ := (f x 1 - (c - δ)) / (2 * δ)
      let γ : ℝ := 1 - α - β
      have hα_nonneg : 0 ≤ α := div_nonneg hx0_lo hL_pos.le
      have hβ_nonneg : 0 ≤ β := div_nonneg (by linarith) (by linarith)
      have hα_le : α ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hβ_le : β ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 2 * δ) (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hγ_nonneg : 0 ≤ γ := by dsimp [γ]; linarith
      have hsum : γ + α + β = 1 := by dsimp [γ]; ring
      have hw_eq : b.repr x = γ • wa + α • wb + β • wc := by
        ext i
        fin_cases i
        · change f x 0 = γ * 0 + α * L + β * 0
          have hαL : α * L = f x 0 := div_mul_cancel₀ (f x 0) (ne_of_gt hL_pos)
          linarith
        · change f x 1 = γ * (c - δ) + α * (c - δ) + β * (c + δ)
          have hβδ : β * (2 * δ) = f x 1 - (c - δ) :=
            div_mul_cancel₀ (f x 1 - (c - δ)) (by linarith)
          calc
            f x 1 = (c - δ) + β * (2 * δ) := by linarith
            _ = (1 - β) * (c - δ) + β * (c + δ) := by ring
            _ = (γ + α) * (c - δ) + β * (c + δ) := by
              have hγα : 1 - β = γ + α := by linarith
              rw [hγα]
            _ = γ * (c - δ) + α * (c - δ) + β * (c + δ) := by ring
      have hx_eq : x = γ • a + α • b_pt + β • c_pt := by
        calc
          x = b.repr.symm (b.repr x) := (b.repr.symm_apply_apply x).symm
          _ = b.repr.symm (γ • wa + α • wb + β • wc) := by rw [hw_eq]
          _ = γ • a + α • b_pt + β • c_pt := by simp [map_add, map_smul, a, b_pt, c_pt]
      rw [hx_eq]
      exact convex_combo_three (convex_convexHull ℝ {a, b_pt, c_pt})
        (subset_convexHull ℝ {a, b_pt, c_pt} (by simp))
        (subset_convexHull ℝ {a, b_pt, c_pt} (by simp))
        (subset_convexHull ℝ {a, b_pt, c_pt} (by simp))
        hγ_nonneg hα_nonneg hβ_nonneg hsum
    have hvol_box : volume box = ENNReal.ofReal (L / 2 * δ) := by
      rw [show box = Set.Icc lo hi from rfl, Real.volume_Icc_pi, Fin.prod_univ_two]
      have h0 : hi 0 - lo 0 = L / 2 := by simp [hi, lo]
      have h1 : hi 1 - lo 1 = δ := by simp [hi, lo]
      rw [h0, h1, ← ENNReal.ofReal_mul (by positivity)]
    have hvol_pre : volume (f ⁻¹' box) = volume box :=
      hf_mp.measure_preimage measurableSet_Icc.nullMeasurableSet
    have hA_le : A ≤ L / 2 * δ := by
      have h1 : 2 * max A 0 / δ ≤ L := le_max_left _ _
      have h2 : 2 * max A 0 ≤ L * δ := (div_le_iff₀ hδ).mp h1
      have h3 : A ≤ max A 0 := le_max_left _ _
      linarith
    calc
      ENNReal.ofReal A ≤ ENNReal.ofReal (L / 2 * δ) := ENNReal.ofReal_le_ofReal hA_le
      _ = volume box := hvol_box.symm
      _ = volume (f ⁻¹' box) := hvol_pre.symm
      _ ≤ volume (convexHull ℝ {a, b_pt, c_pt}) := measure_mono hpre_sub

theorem main : H1 → H2 → type_of% @OMA.S_mo_3307.main := by
  intro h1 h2 S hdens A
  by_cases hper : ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ S ↔ x + v ∈ S
  · obtain ⟨u, hu, c, δ, hδ, hdisj⟩ := h1 S hdens hper
    exact large_empty_triangle_of_disjoint_strip hu hδ hdisj A
  · refine h2 S hdens ?_ A
    intro v hv hall
    exact hper ⟨v, hv, hall⟩

end OMA.R_mo_3307_R1
