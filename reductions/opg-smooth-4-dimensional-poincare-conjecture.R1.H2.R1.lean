import OMAReductions.R_opg_smooth_4_dimensional_poincare_conjecture_R1

/-!
# Two-chart gluing for the smooth four-sphere

Reduction opg-smooth-4-dimensional-poincare-conjecture.R1.H2.R1 of the step
`opg-smooth-4-dimensional-poincare-conjecture.R1.H2`: there is no exotic smooth `S⁴`.

Proved here:
1. An explicit smooth stereographic atlas of `S⁴ ⊂ ℝ⁵`: the inverse stereographic projections
   `invN, invS : ℝ⁴ → S⁴` from the poles `(0, 1)` and `(0, -1)`, the projections `stN, stS`
   inverse to them, smoothness of all four maps, and the inversion identity
   `invS (‖x‖⁻² • x) = invN x` for `x ≠ 0`.
2. For two global charts `c₁ : M \ {p₂} → ℝ⁴`, `c₂ : M \ {p₁} → ℝ⁴` of a Hausdorff space with
   `c₁ p₁ = 0`, the transition map `g = c₂ ∘ c₁⁻¹` on `ℝ⁴ \ {0}` swaps the two ends:
   `‖g x‖ → ∞` as `x → 0`.
3. Gluing: if `g x = h₂ (‖h₁ x‖⁻² • h₁ x)` on `ℝ⁴ \ {0}` for diffeomorphisms `h₁, h₂` of `ℝ⁴`
   fixing `0`, then `invN ∘ h₁ ∘ c₁`, extended by the north pole at `p₂`, is a smooth bijection
   `M → S⁴` with smooth inverse, i.e. a diffeomorphism.

The step is thereby split into:
* `H1` (punctured standardness): a compact smooth 4-manifold homeomorphic to `S⁴` has two distinct
  points whose complements are diffeomorphic to the standard `ℝ⁴`, by global charts sending the
  other point to `0`. This is open; it says a homotopy 4-sphere minus a point is standard `ℝ⁴`.
* `H2` (clutching factorization): every diffeomorphism `g` of `ℝ⁴ \ {0}` with `‖g x‖ → ∞` as
  `x → 0` factors through the inversion `x ↦ ‖x‖⁻² • x` by two diffeomorphisms of `ℝ⁴` fixing `0`.
  By item 3 this says that the double `ℝ⁴ ∪_g ℝ⁴` is diffeomorphic to `S⁴`. For `g` the radial
  extension of a diffeomorphism of `S³` this follows from the theorem `Γ₄ = 0` of Cerf; in general
  it is open.

Conversely both hypotheses follow from the step itself: stereographic projection from the two
poles gives `H1` for `S⁴`, and `ℝ⁴ ∪_g ℝ⁴` is the one-point compactification of `ℝ⁴`, hence
homeomorphic to `S⁴`, so a diffeomorphism to `S⁴` moving the two centres to the poles yields the
factorization in `H2`. So the split loses nothing.
-/

open Set Metric Filter
open scoped Manifold ContDiff Topology

namespace OMA.R_opg_smooth_4_dimensional_poincare_conjecture_R1_H2_R1

noncomputable section

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev E5 := EuclideanSpace ℝ (Fin 5)
private abbrev S4 := sphere (0 : E5) 1

/-- The vector of `ℝ⁵` with first four coordinates `x` and last coordinate `t`. -/
private def mk5 (x : E4) (t : ℝ) : E5 := WithLp.toLp 2 (Fin.snoc (fun i : Fin 4 => x i) t)

/-- The first four coordinates of a vector of `ℝ⁵`. -/
private def hd (v : E5) : E4 := WithLp.toLp 2 (fun i : Fin 4 => v i.castSucc)

/-- The last coordinate of a vector of `ℝ⁵`. -/
private def tl (v : E5) : ℝ := v (Fin.last 4)

private lemma mk5_last (x : E4) (t : ℝ) : mk5 x t (Fin.last 4) = t := by
  show Fin.snoc (α := fun _ => ℝ) (fun i : Fin 4 => x i) t (Fin.last 4) = t
  exact Fin.snoc_last (α := fun _ => ℝ) t (fun i : Fin 4 => x i)

private lemma mk5_castSucc (x : E4) (t : ℝ) (i : Fin 4) : mk5 x t i.castSucc = x i :=
  Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _

private lemma tl_mk5 (x : E4) (t : ℝ) : tl (mk5 x t) = t := mk5_last x t

private lemma hd_mk5 (x : E4) (t : ℝ) : hd (mk5 x t) = x := by
  ext i
  exact mk5_castSucc x t i

private lemma mk5_hd_tl (v : E5) : mk5 (hd v) (tl v) = v := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · exact mk5_last _ _
  · exact mk5_castSucc _ _ i

private lemma norm_sq_mk5 (x : E4) (t : ℝ) : ‖mk5 x t‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [mk5_castSucc, mk5_last, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_smul4 (c : ℝ) (x : E4) : ‖c • x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private lemma norm_eq_one_of_sq {v : E5} (h : ‖v‖ ^ 2 = 1) : ‖v‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).1 h

private lemma contDiff_tl : ContDiff ℝ ∞ tl := (contDiff_piLp 2).1 contDiff_id (Fin.last 4)

private lemma contDiff_hd : ContDiff ℝ ∞ hd :=
  (contDiff_piLp 2).2 fun i => (contDiff_piLp 2).1 contDiff_id i.castSucc

private lemma contDiff_mk5 {f : E4 → E4} {g : E4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fun x => mk5 (f x) (g x)) := by
  refine (contDiff_piLp 2).2 fun j => ?_
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have h : (fun x => (mk5 (f x) (g x)) (Fin.last 4)) = g := funext fun x => mk5_last _ _
    rw [h]
    exact hg
  · have h : (fun x => (mk5 (f x) (g x)) i.castSucc) = fun x => f x i :=
      funext fun x => mk5_castSucc _ _ i
    rw [h]
    exact (contDiff_piLp 2).1 hf i

private def nVec : E5 := mk5 0 1
private def sVec : E5 := mk5 0 (-1)

private lemma norm_nVec : ‖nVec‖ = 1 :=
  norm_eq_one_of_sq (by rw [nVec, norm_sq_mk5]; norm_num)

private lemma norm_sVec : ‖sVec‖ = 1 :=
  norm_eq_one_of_sq (by rw [sVec, norm_sq_mk5]; norm_num)

private def nPole : S4 := ⟨nVec, mem_sphere_zero_iff_norm.2 norm_nVec⟩
private def sPole : S4 := ⟨sVec, mem_sphere_zero_iff_norm.2 norm_sVec⟩

private lemma sphere_sq (p : S4) : ‖hd p.1‖ ^ 2 + tl p.1 ^ 2 = 1 := by
  have h1 : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  have h2 := norm_sq_mk5 (hd p.1) (tl p.1)
  rw [mk5_hd_tl, h1] at h2
  linarith

private lemma tl_ne_one {p : S4} (hp : p ≠ nPole) : tl p.1 ≠ 1 := by
  intro h
  apply hp
  have hsq := sphere_sq p
  rw [h] at hsq
  have hn : ‖hd p.1‖ = 0 := by nlinarith [norm_nonneg (hd p.1)]
  have h0 : hd p.1 = 0 := norm_eq_zero.1 hn
  apply Subtype.ext
  show p.1 = mk5 0 1
  rw [← mk5_hd_tl p.1, h0, h]

private lemma tl_ne_neg_one {p : S4} (hp : p ≠ sPole) : tl p.1 ≠ -1 := by
  intro h
  apply hp
  have hsq := sphere_sq p
  rw [h] at hsq
  have hn : ‖hd p.1‖ = 0 := by nlinarith [norm_nonneg (hd p.1)]
  have h0 : hd p.1 = 0 := norm_eq_zero.1 hn
  apply Subtype.ext
  show p.1 = mk5 0 (-1)
  rw [← mk5_hd_tl p.1, h0, h]

private lemma nPole_ne_sPole : nPole ≠ sPole := by
  intro h
  have hh := congrArg (fun q : S4 => tl q.1) h
  simp only [nPole, sPole, nVec, sVec, tl_mk5] at hh
  norm_num at hh

/-- Inverse stereographic projection from the north pole `(0, 1)`. -/
private def invNVec (x : E4) : E5 :=
  mk5 ((2 / (‖x‖ ^ 2 + 1)) • x) ((‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1))

/-- Inverse stereographic projection from the south pole `(0, -1)`. -/
private def invSVec (y : E4) : E5 :=
  mk5 ((2 / (‖y‖ ^ 2 + 1)) • y) ((1 - ‖y‖ ^ 2) / (‖y‖ ^ 2 + 1))

private lemma norm_invNVec (x : E4) : ‖invNVec x‖ = 1 := by
  refine norm_eq_one_of_sq ?_
  have hd : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
  rw [invNVec, norm_sq_mk5, norm_sq_smul4]
  field_simp
  ring

private lemma norm_invSVec (y : E4) : ‖invSVec y‖ = 1 := by
  refine norm_eq_one_of_sq ?_
  have hd : ‖y‖ ^ 2 + 1 ≠ 0 := by positivity
  rw [invSVec, norm_sq_mk5, norm_sq_smul4]
  field_simp
  ring

private def invN (x : E4) : S4 := ⟨invNVec x, mem_sphere_zero_iff_norm.2 (norm_invNVec x)⟩
private def invS (y : E4) : S4 := ⟨invSVec y, mem_sphere_zero_iff_norm.2 (norm_invSVec y)⟩

/-- Stereographic projection from the north pole. -/
private def stN (p : S4) : E4 := (1 - tl p.1)⁻¹ • hd p.1

/-- Stereographic projection from the south pole. -/
private def stS (p : S4) : E4 := (1 + tl p.1)⁻¹ • hd p.1

private lemma invN_ne_nPole (x : E4) : invN x ≠ nPole := by
  intro h
  have hh := congrArg (fun q : S4 => tl q.1) h
  simp only [invN, invNVec, nPole, nVec, tl_mk5] at hh
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  rw [div_eq_one_iff_eq (ne_of_gt hpos)] at hh
  linarith

private lemma invS_zero : invS 0 = nPole := by
  apply Subtype.ext
  show invSVec 0 = nVec
  simp [invSVec, nVec]

private lemma invN_zero : invN 0 = sPole := by
  apply Subtype.ext
  show invNVec 0 = sVec
  simp [invNVec, sVec]

private lemma stS_nPole : stS nPole = 0 := by
  simp [stS, nPole, nVec, hd_mk5]

private lemma stN_invN (x : E4) : stN (invN x) = x := by
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  have h1 : 1 - (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) = 2 / (‖x‖ ^ 2 + 1) := by
    field_simp
    ring
  show (1 - tl (invNVec x))⁻¹ • hd (invNVec x) = x
  rw [invNVec, tl_mk5, hd_mk5, h1, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

private lemma stS_invS (y : E4) : stS (invS y) = y := by
  have hpos : (0 : ℝ) < ‖y‖ ^ 2 + 1 := by positivity
  have h1 : 1 + (1 - ‖y‖ ^ 2) / (‖y‖ ^ 2 + 1) = 2 / (‖y‖ ^ 2 + 1) := by
    field_simp
    ring
  show (1 + tl (invSVec y))⁻¹ • hd (invSVec y) = y
  rw [invSVec, tl_mk5, hd_mk5, h1, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

private lemma invN_stN {p : S4} (hp : p ≠ nPole) : invN (stN p) = p := by
  have ht : tl p.1 ≠ 1 := tl_ne_one hp
  have h1 : 1 - tl p.1 ≠ 0 := sub_ne_zero.2 ht.symm
  have hsq := sphere_sq p
  have hu : ‖stN p‖ ^ 2 = (1 + tl p.1) / (1 - tl p.1) := by
    rw [stN, norm_sq_smul4]
    field_simp
    nlinarith [hsq]
  have hden : (1 + tl p.1) / (1 - tl p.1) + 1 = 2 / (1 - tl p.1) := by
    field_simp
    ring
  apply Subtype.ext
  show invNVec (stN p) = p.1
  conv_rhs => rw [← mk5_hd_tl p.1]
  rw [invNVec, hu, hden]
  congr 1
  · rw [stN, smul_smul]
    conv_rhs => rw [← one_smul ℝ (hd p.1)]
    congr 1
    field_simp
  · field_simp
    ring

private lemma invS_inversion {x : E4} (hx : x ≠ 0) :
    invS ((‖x‖ ^ 2)⁻¹ • x) = invN x := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hr : 0 < ‖x‖ ^ 2 := by positivity
  have hnorm : ‖(‖x‖ ^ 2)⁻¹ • x‖ ^ 2 = (‖x‖ ^ 2)⁻¹ := by
    rw [norm_sq_smul4]
    field_simp
  apply Subtype.ext
  show invSVec ((‖x‖ ^ 2)⁻¹ • x) = invNVec x
  rw [invSVec, invNVec, hnorm]
  congr 1
  · rw [smul_smul]
    congr 1
    field_simp
    ring
  · field_simp
    ring

private lemma contDiff_normsq : ContDiff ℝ ∞ (fun x : E4 => ‖x‖ ^ 2) := contDiff_norm_sq ℝ

private lemma contMDiff_invN : ContMDiff (𝓡 4) (𝓡 4) ∞ invN := by
  have : Fact (Module.finrank ℝ E5 = 4 + 1) := ⟨by simp⟩
  have hd : ∀ x : E4, ‖x‖ ^ 2 + 1 ≠ 0 := fun x => by positivity
  have hden : ContDiff ℝ ∞ (fun x : E4 => ‖x‖ ^ 2 + 1) := contDiff_normsq.add contDiff_const
  have hvec : ContDiff ℝ ∞ invNVec :=
    contDiff_mk5 ((contDiff_const.div hden hd).smul contDiff_id)
      ((contDiff_normsq.sub contDiff_const).div hden hd)
  exact hvec.contMDiff.codRestrict_sphere (fun x => (invN x).2)

private lemma contMDiff_invS : ContMDiff (𝓡 4) (𝓡 4) ∞ invS := by
  have : Fact (Module.finrank ℝ E5 = 4 + 1) := ⟨by simp⟩
  have hd : ∀ x : E4, ‖x‖ ^ 2 + 1 ≠ 0 := fun x => by positivity
  have hden : ContDiff ℝ ∞ (fun x : E4 => ‖x‖ ^ 2 + 1) := contDiff_normsq.add contDiff_const
  have hvec : ContDiff ℝ ∞ invSVec :=
    contDiff_mk5 ((contDiff_const.div hden hd).smul contDiff_id)
      ((contDiff_const.sub contDiff_normsq).div hden hd)
  exact hvec.contMDiff.codRestrict_sphere (fun x => (invS x).2)

private lemma contMDiffAt_stN {p : S4} (hp : p ≠ nPole) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ stN p := by
  have : Fact (Module.finrank ℝ E5 = 4 + 1) := ⟨by simp⟩
  have h1 : 1 - tl p.1 ≠ 0 := sub_ne_zero.2 (tl_ne_one hp).symm
  have hG : ContDiffAt ℝ ∞ (fun v : E5 => (1 - tl v)⁻¹ • hd v) p.1 :=
    ((contDiffAt_const.sub contDiff_tl.contDiffAt).inv h1).smul contDiff_hd.contDiffAt
  exact hG.contMDiffAt.comp p (contMDiff_coe_sphere (n := 4) (E := E5)).contMDiffAt

private lemma contMDiffAt_stS {p : S4} (hp : p ≠ sPole) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ stS p := by
  have : Fact (Module.finrank ℝ E5 = 4 + 1) := ⟨by simp⟩
  have h1 : 1 + tl p.1 ≠ 0 := fun h => tl_ne_neg_one hp (by linarith)
  have hG : ContDiffAt ℝ ∞ (fun v : E5 => (1 + tl v)⁻¹ • hd v) p.1 :=
    ((contDiffAt_const.add contDiff_tl.contDiffAt).inv h1).smul contDiff_hd.contDiffAt
  exact hG.contMDiffAt.comp p (contMDiff_coe_sphere (n := 4) (E := E5)).contMDiffAt

/-- For global charts `c₁ : M \ {p₂} ≅ ℝ⁴` and `c₂ : M \ {p₁} ≅ ℝ⁴` with `c₁ p₁ = 0`, the
transition map `c₂ ∘ c₁⁻¹` tends to infinity at `0`. -/
private lemma transition_tendsto_atTop {M : Type} [TopologicalSpace M] [T2Space M]
    (p₁ p₂ : M) (c₁ c₂ : OpenPartialHomeomorph M E4)
    (hs₁ : c₁.source = {p₂}ᶜ) (hs₂ : c₂.source = {p₁}ᶜ)
    (ht₁ : c₁.target = univ) (ht₂ : c₂.target = univ)
    (hp₁₂ : p₁ ≠ p₂) (hc₁p₁ : c₁ p₁ = 0) :
    Tendsto (fun x : E4 => ‖c₂ (c₁.symm x)‖) (𝓝[≠] (0 : E4)) atTop := by
  rw [Filter.tendsto_atTop]
  intro R
  let K : Set M := c₂.symm '' closedBall (0 : E4) R
  have hK : IsClosed K :=
    ((isCompact_closedBall (0 : E4) R).image_of_continuousOn
      (c₂.continuousOn_symm.mono (by rw [ht₂]; exact subset_univ _))).isClosed
  have hc₁s0 : c₁.symm 0 = p₁ := by
    rw [← hc₁p₁]
    exact c₁.left_inv (by rw [hs₁]; exact hp₁₂)
  have h0K : c₁.symm 0 ∉ K := by
    rintro ⟨y, _, hy⟩
    have hy2 : c₂.symm y ∈ c₂.source := c₂.map_target (by rw [ht₂]; trivial)
    rw [hy, hc₁s0, hs₂] at hy2
    exact hy2 rfl
  have hcont : ContinuousAt c₁.symm 0 :=
    c₁.continuousOn_symm.continuousAt (by rw [ht₁]; exact univ_mem)
  have hev : ∀ᶠ x in 𝓝 (0 : E4), c₁.symm x ∈ Kᶜ :=
    hcont.eventually (hK.isOpen_compl.mem_nhds h0K)
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with x hxK hx0
  have hx₁ : c₁.symm x ≠ p₁ := by
    intro h
    have hx : x = 0 :=
      calc x = c₁ (c₁.symm x) := (c₁.right_inv (by rw [ht₁]; trivial)).symm
        _ = c₁ p₁ := by rw [h]
        _ = 0 := hc₁p₁
    exact hx0 hx
  have hsrc : c₁.symm x ∈ c₂.source := by rw [hs₂]; exact hx₁
  have hball : c₂ (c₁.symm x) ∉ closedBall (0 : E4) R := fun hmem =>
    hxK ⟨c₂ (c₁.symm x), hmem, c₂.left_inv hsrc⟩
  rw [mem_closedBall, dist_zero_right, not_le] at hball
  exact hball.le

end

/-- Punctured standardness: every compact connected Hausdorff second-countable smooth 4-manifold
homeomorphic to `S⁴` has two distinct points `p₁ ≠ p₂` and global charts `c₁ : M \ {p₂} ≅ ℝ⁴`,
`c₂ : M \ {p₁} ≅ ℝ⁴`, smooth with smooth inverses, with `c₁ p₁ = 0` and `c₂ p₂ = 0`. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [ConnectedSpace M]
    [CompactSpace M],
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    ∃ (p₁ p₂ : M) (c₁ c₂ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))),
      p₁ ≠ p₂ ∧
      c₁.source = {p₂}ᶜ ∧ c₂.source = {p₁}ᶜ ∧
      c₁.target = Set.univ ∧ c₂.target = Set.univ ∧
      c₁ p₁ = 0 ∧ c₂ p₂ = 0 ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ c₁ c₁.source ∧ ContMDiff (𝓡 4) (𝓡 4) ∞ c₁.symm ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ c₂ c₂.source ∧ ContMDiff (𝓡 4) (𝓡 4) ∞ c₂.symm

/-- Clutching factorization on `ℝ⁴ \ {0}`: every diffeomorphism `g` of `ℝ⁴ \ {0}` (with smooth
inverse `gInv` on `ℝ⁴ \ {0}`) such that `‖g x‖ → ∞` as `x → 0` factors through the inversion
`x ↦ ‖x‖⁻² • x` by two diffeomorphisms of `ℝ⁴` fixing `0`. -/
def H2 : Prop :=
  ∀ (g gInv : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)),
    (∀ x : EuclideanSpace ℝ (Fin 4), x ≠ 0 → g x ≠ 0 ∧ gInv (g x) = x) →
    (∀ y : EuclideanSpace ℝ (Fin 4), y ≠ 0 → gInv y ≠ 0 ∧ g (gInv y) = y) →
    ContDiffOn ℝ ∞ g ({0}ᶜ) → ContDiffOn ℝ ∞ gInv ({0}ᶜ) →
    Tendsto (fun x : EuclideanSpace ℝ (Fin 4) => ‖g x‖) (𝓝[≠] 0) atTop →
    ∃ h₁ h₂ : Diffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) ∞,
      h₁ 0 = 0 ∧ h₂ 0 = 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin 4), x ≠ 0 → g x = h₂ ((‖h₁ x‖ ^ 2)⁻¹ • h₁ x)

theorem main : H1 → H2 → OMA.R_opg_smooth_4_dimensional_poincare_conjecture_R1.H2 := by
  intro htwo hcerf M _ _ _ _ _ _ _ hhomeo
  classical
  obtain ⟨p₁, p₂, c₁, c₂, hp₁₂, hs₁, hs₂, ht₁, ht₂, hc₁p₁, hc₂p₂,
    hc₁_md, hc₁s_md, hc₂_md, hc₂s_md⟩ := htwo M hhomeo
  -- elementary facts about the two charts
  have hsrc₁ : ∀ x : E4, c₁.symm x ∈ c₁.source := fun x => c₁.map_target (by rw [ht₁]; trivial)
  have hsrc₂ : ∀ y : E4, c₂.symm y ∈ c₂.source := fun y => c₂.map_target (by rw [ht₂]; trivial)
  have hr₁ : ∀ x : E4, c₁ (c₁.symm x) = x := fun x => c₁.right_inv (by rw [ht₁]; trivial)
  have hr₂ : ∀ y : E4, c₂ (c₂.symm y) = y := fun y => c₂.right_inv (by rw [ht₂]; trivial)
  have hl₁ : ∀ p : M, p ≠ p₂ → c₁.symm (c₁ p) = p := fun p hp =>
    c₁.left_inv (by rw [hs₁]; exact hp)
  have hl₂ : ∀ p : M, p ≠ p₁ → c₂.symm (c₂ p) = p := fun p hp =>
    c₂.left_inv (by rw [hs₂]; exact hp)
  have hc₁s0 : c₁.symm 0 = p₁ := by rw [← hc₁p₁]; exact hl₁ p₁ hp₁₂
  have hc₂s0 : c₂.symm 0 = p₂ := by rw [← hc₂p₂]; exact hl₂ p₂ hp₁₂.symm
  have hne₁ : ∀ x : E4, c₁.symm x ≠ p₂ := fun x => by
    have h := hsrc₁ x
    rw [hs₁] at h
    exact h
  have hne₂ : ∀ y : E4, c₂.symm y ≠ p₁ := fun y => by
    have h := hsrc₂ y
    rw [hs₂] at h
    exact h
  have hne₁z : ∀ x : E4, x ≠ 0 → c₁.symm x ≠ p₁ := fun x hx h =>
    hx (by rw [← hr₁ x, h, hc₁p₁])
  have hne₂z : ∀ y : E4, y ≠ 0 → c₂.symm y ≠ p₂ := fun y hy h =>
    hy (by rw [← hr₂ y, h, hc₂p₂])
  have hc₁ne : ∀ p : M, p ≠ p₂ → p ≠ p₁ → c₁ p ≠ 0 := fun p h2 h1 h =>
    h1 (by rw [← hl₁ p h2, h, hc₁s0])
  have hc₂ne : ∀ p : M, p ≠ p₁ → p ≠ p₂ → c₂ p ≠ 0 := fun p h1 h2 h =>
    h2 (by rw [← hl₂ p h1, h, hc₂s0])
  -- the transition map `x ↦ c₂ (c₁.symm x)` satisfies the assumptions of `H2`
  have hg : ∀ x : E4, x ≠ 0 →
      c₂ (c₁.symm x) ≠ 0 ∧ c₁ (c₂.symm (c₂ (c₁.symm x))) = x := by
    intro x hx
    refine ⟨hc₂ne _ (hne₁z x hx) (hne₁ x), ?_⟩
    rw [hl₂ _ (hne₁z x hx), hr₁]
  have hgi : ∀ y : E4, y ≠ 0 →
      c₁ (c₂.symm y) ≠ 0 ∧ c₂ (c₁.symm (c₁ (c₂.symm y))) = y := by
    intro y hy
    refine ⟨hc₁ne _ (hne₂z y hy) (hne₂ y), ?_⟩
    rw [hl₁ _ (hne₂z y hy), hr₂]
  have hgs : ContDiffOn ℝ ∞ (fun x : E4 => c₂ (c₁.symm x)) {0}ᶜ := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hc₂_md.comp hc₁s_md.contMDiffOn fun x hx => by
      rw [hs₂]
      exact hne₁z x hx
  have hgis : ContDiffOn ℝ ∞ (fun y : E4 => c₁ (c₂.symm y)) {0}ᶜ := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hc₁_md.comp hc₂s_md.contMDiffOn fun y hy => by
      rw [hs₁]
      exact hne₂z y hy
  have htend := transition_tendsto_atTop p₁ p₂ c₁ c₂ hs₁ hs₂ ht₁ ht₂ hp₁₂ hc₁p₁
  obtain ⟨h₁, h₂, hh₁0, hh₂0, hfac⟩ :=
    hcerf (fun x => c₂ (c₁.symm x)) (fun y => c₁ (c₂.symm y)) hg hgi hgs hgis htend
  have hfac2 : ∀ x : E4, x ≠ 0 → c₂ (c₁.symm x) = h₂ ((‖h₁ x‖ ^ 2)⁻¹ • h₁ x) := hfac
  have hh₂s0 : h₂.symm 0 = 0 :=
    calc h₂.symm 0 = h₂.symm (h₂ 0) := by rw [hh₂0]
      _ = 0 := h₂.symm_apply_apply 0
  have hh₁ne : ∀ x : E4, x ≠ 0 → h₁ x ≠ 0 := fun x hx h =>
    hx (h₁.injective (h.trans hh₁0.symm))
  -- the glued map and its inverse
  let F : M → S4 := fun p => if p = p₂ then nPole else invN (h₁ (c₁ p))
  let G : S4 → M := fun q => if q = nPole then p₂ else c₁.symm (h₁.symm (stN q))
  have hF₂ : ∀ p : M, p ≠ p₁ → F p = invS (h₂.symm (c₂ p)) := by
    intro p hp1
    show (if p = p₂ then nPole else invN (h₁ (c₁ p))) = invS (h₂.symm (c₂ p))
    by_cases hp2 : p = p₂
    · rw [if_pos hp2, hp2, hc₂p₂, hh₂s0, invS_zero]
    · have hx : c₁ p ≠ 0 := hc₁ne p hp2 hp1
      have hc₂p := hfac2 (c₁ p) hx
      rw [hl₁ p hp2] at hc₂p
      rw [if_neg hp2, hc₂p, h₂.symm_apply_apply, invS_inversion (hh₁ne _ hx)]
  have hG₂ : ∀ q : S4, q ≠ sPole → G q = c₂.symm (h₂ (stS q)) := by
    intro q hqs
    show (if q = nPole then p₂ else c₁.symm (h₁.symm (stN q))) = c₂.symm (h₂ (stS q))
    by_cases hqn : q = nPole
    · rw [if_pos hqn, hqn, stS_nPole, hh₂0, hc₂s0]
    · rw [if_neg hqn]
      have hu : stN q ≠ 0 := by
        intro h
        apply hqs
        rw [← invN_stN hqn, h, invN_zero]
      have hx : h₁.symm (stN q) ≠ 0 := fun h =>
        hu (by rw [← h₁.apply_symm_apply (stN q), h, hh₁0])
      have hfx := hfac2 _ hx
      rw [h₁.apply_symm_apply] at hfx
      have hst : stS q = (‖stN q‖ ^ 2)⁻¹ • stN q := by
        rw [← stS_invS ((‖stN q‖ ^ 2)⁻¹ • stN q), invS_inversion hu, invN_stN hqn]
      rw [hst, ← hfx, hl₂ _ (hne₁z _ hx)]
  have hleft : Function.LeftInverse G F := by
    intro p
    by_cases hp2 : p = p₂
    · show G (if p = p₂ then nPole else invN (h₁ (c₁ p))) = p
      rw [if_pos hp2]
      show (if nPole = nPole then p₂ else c₁.symm (h₁.symm (stN nPole))) = p
      rw [if_pos rfl, hp2]
    · show G (if p = p₂ then nPole else invN (h₁ (c₁ p))) = p
      rw [if_neg hp2]
      show (if invN (h₁ (c₁ p)) = nPole then p₂
        else c₁.symm (h₁.symm (stN (invN (h₁ (c₁ p)))))) = p
      rw [if_neg (invN_ne_nPole _), stN_invN, h₁.symm_apply_apply, hl₁ p hp2]
  have hright : Function.RightInverse G F := by
    intro q
    by_cases hqn : q = nPole
    · show F (if q = nPole then p₂ else c₁.symm (h₁.symm (stN q))) = q
      rw [if_pos hqn]
      show (if p₂ = p₂ then nPole else invN (h₁ (c₁ p₂))) = q
      rw [if_pos rfl, hqn]
    · show F (if q = nPole then p₂ else c₁.symm (h₁.symm (stN q))) = q
      rw [if_neg hqn]
      show (if c₁.symm (h₁.symm (stN q)) = p₂ then nPole
        else invN (h₁ (c₁ (c₁.symm (h₁.symm (stN q)))))) = q
      rw [if_neg (hne₁ _), hr₁, h₁.apply_symm_apply, invN_stN hqn]
  have hF_md : ContMDiff (𝓡 4) (𝓡 4) ∞ F := by
    intro p
    by_cases hp2 : p = p₂
    · have hp1 : p ≠ p₁ := by rw [hp2]; exact hp₁₂.symm
      have hsrc : c₂.source ∈ 𝓝 p := c₂.open_source.mem_nhds (by rw [hs₂]; exact hp1)
      have hA : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (invS ∘ h₂.symm ∘ c₂) p :=
        contMDiff_invS.contMDiffAt.comp p
          (h₂.symm.contMDiff.contMDiffAt.comp p (hc₂_md.contMDiffAt hsrc))
      refine hA.congr_of_eventuallyEq ?_
      filter_upwards [hsrc] with z hz
      exact hF₂ z (by rw [hs₂] at hz; exact hz)
    · have hsrc : c₁.source ∈ 𝓝 p := c₁.open_source.mem_nhds (by rw [hs₁]; exact hp2)
      have hA : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (invN ∘ h₁ ∘ c₁) p :=
        contMDiff_invN.contMDiffAt.comp p
          (h₁.contMDiff.contMDiffAt.comp p (hc₁_md.contMDiffAt hsrc))
      refine hA.congr_of_eventuallyEq ?_
      filter_upwards [hsrc] with z hz
      have hz2 : z ≠ p₂ := by rw [hs₁] at hz; exact hz
      show (if z = p₂ then nPole else invN (h₁ (c₁ z))) = invN (h₁ (c₁ z))
      rw [if_neg hz2]
  have hG_md : ContMDiff (𝓡 4) (𝓡 4) ∞ G := by
    intro q
    by_cases hqn : q = nPole
    · have hqs : q ≠ sPole := by rw [hqn]; exact nPole_ne_sPole
      have hnhds : ({sPole}ᶜ : Set S4) ∈ 𝓝 q := isOpen_compl_singleton.mem_nhds hqs
      have hA : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (c₂.symm ∘ h₂ ∘ stS) q :=
        hc₂s_md.contMDiffAt.comp q (h₂.contMDiff.contMDiffAt.comp q (contMDiffAt_stS hqs))
      refine hA.congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with z hz
      exact hG₂ z hz
    · have hnhds : ({nPole}ᶜ : Set S4) ∈ 𝓝 q := isOpen_compl_singleton.mem_nhds hqn
      have hA : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (c₁.symm ∘ h₁.symm ∘ stN) q :=
        hc₁s_md.contMDiffAt.comp q
          (h₁.symm.contMDiff.contMDiffAt.comp q (contMDiffAt_stN hqn))
      refine hA.congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with z hz
      show (if z = nPole then p₂ else c₁.symm (h₁.symm (stN z))) = c₁.symm (h₁.symm (stN z))
      rw [if_neg (show z ≠ nPole from hz)]
  let e : M ≃ S4 := ⟨F, G, hleft, hright⟩
  exact ⟨{ toEquiv := e, contMDiff_toFun := hF_md, contMDiff_invFun := hG_md }⟩

end OMA.R_opg_smooth_4_dimensional_poincare_conjecture_R1_H2_R1
