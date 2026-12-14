import OMAStatements.S_mo_203584

-- Problem: mo-203584 (statement written in this run, statements/mo-203584.lean)
-- Credit: @julianibarz

namespace OMA.Mo203584

open ContinuousLinearMap
open scoped InnerProductSpace

-- The Hilbert norm gives the same topology as the ordinary product.
abbrev Pair (H : Type*) := WithLp 2 (H × H)

section Pair

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable instance : SMul ℂ (Pair H) :=
  ⟨fun z x => WithLp.toLp 2
    (z.re • x.fst - z.im • x.snd, z.im • x.fst + z.re • x.snd)⟩

lemma pair_smul (z : ℂ) (x : Pair H) :
    z • x = WithLp.toLp 2
      (z.re • x.fst - z.im • x.snd, z.im • x.fst + z.re • x.snd) := rfl

noncomputable instance : Module ℂ (Pair H) where
  one_smul x := by
    rw [pair_smul]
    simp only [Complex.one_re, Complex.one_im, one_smul, zero_smul, sub_zero, zero_add]
    exact WithLp.toLp_ofLp 2 x
  mul_smul z w x := by
    apply WithLp.ofLp_injective
    simp only [pair_smul, WithLp.ofLp_toLp, WithLp.toLp_fst, WithLp.toLp_snd,
      Complex.mul_re, Complex.mul_im]
    apply Prod.ext <;> dsimp <;> module
  smul_zero z := by simp [pair_smul]
  smul_add z x y := by
    apply WithLp.ofLp_injective
    simp only [pair_smul, WithLp.ofLp_toLp, WithLp.add_fst, WithLp.add_snd]
    apply Prod.ext <;> dsimp <;> module
  add_smul z w x := by
    apply WithLp.ofLp_injective
    simp only [pair_smul, WithLp.ofLp_toLp, Complex.add_re, Complex.add_im]
    apply Prod.ext <;> dsimp <;> module
  zero_smul x := by simp [pair_smul]

noncomputable def pairInner (x y : Pair H) : ℂ :=
  ⟨⟪x.fst, y.fst⟫_ℝ + ⟪x.snd, y.snd⟫_ℝ, ⟪x.fst, y.snd⟫_ℝ - ⟪x.snd, y.fst⟫_ℝ⟩

noncomputable instance : InnerProductSpace ℂ (Pair H) where
  inner := pairInner
  norm_sq_eq_re_inner x := by
    change ‖x‖ ^ 2 = (pairInner x x).re
    simp [pairInner, WithLp.prod_norm_sq_eq_of_L2]
  conj_inner_symm x y := by
    apply Complex.ext <;> simp only [pairInner, Complex.conj_re,
      Complex.conj_im]
    · rw [real_inner_comm y.fst x.fst, real_inner_comm y.snd x.snd]
    · rw [real_inner_comm y.fst x.snd, real_inner_comm y.snd x.fst]
      ring
  add_left x y z := by
    apply Complex.ext <;> simp only [pairInner, WithLp.add_fst, WithLp.add_snd,
      inner_add_left, Complex.add_re, Complex.add_im] <;> ring
  smul_left x y z := by
    apply Complex.ext <;> simp only [pairInner, pair_smul, WithLp.toLp_fst, WithLp.toLp_snd,
      inner_add_left, inner_sub_left, real_inner_smul_left, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring
  norm_smul_le z x := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    rw [mul_pow, Complex.sq_norm]
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [pair_smul, WithLp.toLp_fst, WithLp.toLp_snd,
      ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, Complex.normSq_apply]
    rw [real_inner_comm x.snd x.fst]
    ring_nf
    rfl

lemma pair_ofReal (a : ℝ) (x : Pair H) :
    (a : ℂ) • x = WithLp.toLp 2 (a • x.fst, a • x.snd) := by
  rw [pair_smul]
  simp

lemma pair_I (x : Pair H) :
    Complex.I • x = WithLp.toLp 2 (-x.snd, x.fst) := by
  simp [pair_smul]

end Pair

section Model

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable abbrev pairEquiv : Pair H ≃L[ℝ] (H × H) :=
  WithLp.prodContinuousLinearEquiv 2 ℝ H H

noncomputable instance : IsScalarTower ℝ ℂ (Pair H) where
  smul_assoc a z x := by
    rw [Complex.real_smul, mul_smul, pair_ofReal]
    rfl

noncomputable def pairLift (T : H →L[ℝ] H) : Pair H →L[ℂ] Pair H where
  toFun x := WithLp.toLp 2 (T x.fst, T x.snd)
  map_add' x y := by
    apply WithLp.ofLp_injective
    simp
  map_smul' z x := by
    rw [pair_smul, pair_smul]
    simp
  cont := by
    let e : Pair H ≃L[ℝ] (H × H) := pairEquiv
    exact e.symm.continuous.comp ((T.prodMap T).continuous.comp e.continuous)

@[simp] lemma pairLift_apply (T : H →L[ℝ] H) (x : Pair H) :
    pairLift T x = WithLp.toLp 2 (T x.fst, T x.snd) := rfl

noncomputable def pairIso (u : H ≃ₗᵢ[ℝ] H) : Pair H ≃ₗᵢ[ℂ] Pair H where
  toLinearEquiv := {
    (pairLift (u : H →L[ℝ] H)).toLinearMap with
    invFun := pairLift (u.symm : H →L[ℝ] H)
    left_inv := by
      intro x
      apply WithLp.ofLp_injective
      simpa using (Prod.eta (WithLp.ofLp x))
    right_inv := by
      intro x
      apply WithLp.ofLp_injective
      simpa using (Prod.eta (WithLp.ofLp x)) }
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖pairLift (u : H →L[ℝ] H) x‖ ^ 2 = ‖x‖ ^ 2
    simp [WithLp.prod_norm_sq_eq_of_L2]

@[simp] lemma pairIso_apply (u : H ≃ₗᵢ[ℝ] H) (x : Pair H) :
    pairIso u x = WithLp.toLp 2 (u x.fst, u x.snd) := rfl

lemma pairIso_symm (u : H ≃ₗᵢ[ℝ] H) : pairIso u.symm = (pairIso u).symm := by
  ext x
  rfl

noncomputable def realView (W : Submodule ℂ (Pair H)) : Submodule ℝ (H × H) :=
  (W.restrictScalars ℝ).comap (pairEquiv (H := H)).symm.toLinearEquiv.toLinearMap

def complexView (W : Submodule ℝ (H × H))
    (hJ : ∀ p ∈ W, (-p.2, p.1) ∈ W) : Submodule ℂ (Pair H) where
  carrier := {x | WithLp.ofLp x ∈ W}
  zero_mem' := W.zero_mem
  add_mem' := W.add_mem
  smul_mem' z x hx := by
    change WithLp.ofLp x ∈ W at hx
    change WithLp.ofLp (z • x) ∈ W
    rw [pair_smul, WithLp.ofLp_toLp]
    have h := W.add_mem (W.smul_mem z.re hx)
      (W.smul_mem z.im (hJ _ hx))
    change z.re • (x.fst, x.snd) + z.im • (-x.snd, x.fst) ∈ W at h
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_neg, sub_eq_add_neg, add_comm] using h

variable {G : Type*} [Group G]

lemma pairIso_inv (ρ : G →* (H ≃ₗᵢ[ℝ] H)) (g : G) :
    pairIso (ρ g⁻¹) = (pairIso (ρ g)).symm := by
  rw [map_inv]
  exact pairIso_symm (ρ g)

lemma irreducible_pair (ρ : G →* (H ≃ₗᵢ[ℝ] H)) :
    (∀ W : Submodule ℝ (H × H), IsClosed (W : Set (H × H)) →
      (∀ p ∈ W, (-p.2, p.1) ∈ W) →
      (∀ g : G, ∀ p ∈ W, (ρ g p.1, ρ g p.2) ∈ W) → W = ⊥ ∨ W = ⊤) ↔
    (∀ W : Submodule ℂ (Pair H), IsClosed (W : Set (Pair H)) →
      (∀ g p, p ∈ W → pairIso (ρ g) p ∈ W) → W = ⊥ ∨ W = ⊤) := by
  constructor
  · intro h W hc hW
    have hc' : IsClosed (realView W : Set (H × H)) :=
      hc.preimage (pairEquiv (H := H)).symm.continuous
    have hJ' (p : H × H) (hp : p ∈ realView W) : (-p.2, p.1) ∈ realView W := by
      change WithLp.toLp 2 p ∈ W at hp
      change WithLp.toLp 2 (-p.2, p.1) ∈ W
      simpa only [pair_I, WithLp.toLp_fst, WithLp.toLp_snd] using W.smul_mem Complex.I hp
    have hG' (g : G) (p : H × H) (hp : p ∈ realView W) :
        (ρ g p.1, ρ g p.2) ∈ realView W := hW g (WithLp.toLp 2 p) hp
    rcases h (realView W) hc' hJ' hG' with hbot | htop
    · left
      apply le_antisymm _ bot_le
      intro x hx
      have hmem : WithLp.ofLp x ∈ realView W := by
        change WithLp.toLp 2 (WithLp.ofLp x) ∈ W
        rwa [WithLp.toLp_ofLp]
      have hz : WithLp.ofLp x = 0 := by simpa [hbot] using hmem
      exact WithLp.ofLp_injective 2 hz
    · right
      apply top_unique
      intro x _
      have hx : WithLp.ofLp x ∈ realView W := by simp [htop]
      exact hx
  · intro h W hc hJ hG
    let V := complexView W hJ
    have hc' : IsClosed (V : Set (Pair H)) := hc.preimage (pairEquiv (H := H)).continuous
    have hG' (g : G) (x : Pair H) (hx : x ∈ V) : pairIso (ρ g) x ∈ V := hG g _ hx
    rcases h V hc' hG' with hbot | htop
    · left
      apply le_antisymm _ bot_le
      intro p hp
      have hm : WithLp.toLp 2 p ∈ V := hp
      have hz : (WithLp.toLp 2 p : Pair H) = 0 := by simpa [hbot] using hm
      exact WithLp.toLp_injective 2 hz
    · right
      apply top_unique
      intro p _
      have hp : WithLp.toLp 2 p ∈ V := by simp [htop]
      exact hp

end Model

lemma selfAdjoint_scalar {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : I → E →L[ℂ] E)
    (hirr : ∀ W : Submodule ℂ E, IsClosed (W : Set E) →
      (∀ i x, x ∈ W → U i x ∈ W) → W = ⊥ ∨ W = ⊤)
    (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) (hcomm : ∀ i, Commute T (U i)) :
    ∃ a : ℝ, T = a • ContinuousLinearMap.id ℂ E := by
  classical
  by_cases hex : (spectrum ℝ T).Nonempty
  · obtain ⟨a, ha⟩ := hex
    have hsub : spectrum ℝ T ⊆ {a} := by
      intro b hb
      by_contra hn
      have hne : b ≠ a := hn
      -- Opposite spectral cutoffs give nonzero operators whose product vanishes.
      let f : ℝ → ℝ := fun x => max 0 (x - (min a b + max a b) / 2)
      let g : ℝ → ℝ := fun x => max 0 ((min a b + max a b) / 2 - x)
      have hf : Continuous f := by dsimp [f]; fun_prop
      have hg : Continuous g := by dsimp [g]; fun_prop
      have hs : min a b ∈ spectrum ℝ T := by
        rcases le_total a b with hab | hba
        · simpa only [min_eq_left hab] using ha
        · simpa only [min_eq_right hba] using hb
      have ht : max a b ∈ spectrum ℝ T := by
        rcases le_total a b with hab | hba
        · simpa only [max_eq_right hab] using hb
        · simpa only [max_eq_left hba] using ha
      have hlt : min a b < max a b := by
        rcases lt_or_gt_of_ne hne with h | h
        · simpa only [min_eq_right h.le, max_eq_left h.le]
        · simpa only [min_eq_left h.le, max_eq_right h.le]
      have hnon (k : ℝ → ℝ) (hk : Continuous k) (x : ℝ)
          (hx : x ∈ spectrum ℝ T) (hkx : k x ≠ 0) : cfc k T ≠ 0 := by
        intro hz
        have heq : cfc k T = cfc (fun _ : ℝ => 0) T := by simpa using hz
        exact hkx ((cfc_eq_cfc_iff_eqOn hT hk.continuousOn continuous_const.continuousOn).mp heq hx)
      have hF : cfc f T ≠ 0 := hnon f hf _ ht (by
        dsimp [f]
        have hp : 0 < max a b - (min a b + max a b) / 2 := by linarith
        rw [max_eq_right hp.le]
        exact hp.ne')
      have hG : cfc g T ≠ 0 := hnon g hg _ hs (by
        dsimp [g]
        have hp : 0 < (min a b + max a b) / 2 - min a b := by linarith
        rw [max_eq_right hp.le]
        exact hp.ne')
      have hFG : cfc f T * cfc g T = 0 := by
        rw [← cfc_mul f g T hf.continuousOn hg.continuousOn, ← cfc_const_zero ℝ T]
        apply cfc_congr
        intro x _
        rcases le_total x ((min a b + max a b) / 2) with h | h
        · simp only [f, max_eq_left (sub_nonpos.mpr h), zero_mul]
        · simp only [g, max_eq_left (sub_nonpos.mpr h), mul_zero]
      let W := (cfc f T).ker
      have hw : ∀ i x, x ∈ W → U i x ∈ W := by
        intro i x hx
        change cfc f T x = 0 at hx
        change cfc f T (U i x) = 0
        have he := DFunLike.congr_fun ((hcomm i).cfc_real f).eq x
        simpa only [mul_apply_eq_comp, hx, map_zero] using he
      rcases hirr W (cfc f T).isClosed_ker hw with h | h
      · apply hG
        ext x
        have hm : cfc g T x ∈ W := by
          change cfc f T (cfc g T x) = 0
          simpa only [mul_apply_eq_comp, zero_apply] using DFunLike.congr_fun hFG x
        simpa [h] using hm
      · apply hF
        ext x
        have hm : x ∈ W := by simp [h]
        exact hm
    exact ⟨a, by simpa [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def] using
      CFC.eq_algebraMap_of_spectrum_subset_singleton T a hsub hT⟩
  · have hz : spectrum ℝ T ⊆ {0} := fun _ hx => (hex ⟨_, hx⟩).elim
    exact ⟨0, by simpa using CFC.eq_zero_of_spectrum_subset_zero T hz hT⟩

section Schur

variable {G E : Type*} [Group G] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]
  (U : G → E ≃ₗᵢ[ℂ] E)

lemma complex_schur (hinv : ∀ g, U g⁻¹ = (U g).symm) :
    (∀ W : Submodule ℂ E, IsClosed (W : Set E) →
      (∀ g x, x ∈ W → U g x ∈ W) → W = ⊥ ∨ W = ⊤) ↔
    (∀ T : E →L[ℂ] E, (∀ g x, T (U g x) = U g (T x)) →
      ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ E) := by
  constructor
  · intro hirr T hT
    let A (g : G) : E →L[ℂ] E := U g
    have hcomm (g : G) : Commute T (A g) :=
      show T * A g = A g * T from ContinuousLinearMap.ext (hT g)
    have hadj (g : G) : Commute (star T) (A g) := by
      have h := (hcomm g⁻¹).star_star
      have he : star (A g⁻¹) = A g := by
        change ContinuousLinearMap.adjoint (↑(U g⁻¹) : E →L[ℂ] E) = ↑(U g)
        rw [hinv g, LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.symm_symm]
      exact he ▸ h
    obtain ⟨a, ha⟩ := selfAdjoint_scalar A hirr (T + star T)
      (by simp [isSelfAdjoint_iff, add_comm]) (fun g => (hcomm g).add_left (hadj g))
    obtain ⟨b, hb⟩ := selfAdjoint_scalar A hirr (Complex.I • (T - star T))
      (by simp [isSelfAdjoint_iff, Complex.conj_I, neg_smul, sub_eq_add_neg, add_comm])
      (fun g => ((hcomm g).sub_left (hadj g)).smul_left Complex.I)
    have hi : (-(1 / 2 : ℂ) * Complex.I) * Complex.I = 1 / 2 := by
      rw [mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg]
    have ha' : T + star T = (a : ℂ) • ContinuousLinearMap.id ℂ E := by
      simpa using ha
    have hb' : Complex.I • (T - star T) = (b : ℂ) • ContinuousLinearMap.id ℂ E := by
      simpa using hb
    refine ⟨(1 / 2 : ℂ) * a + (-(1 / 2 : ℂ) * Complex.I) * b, ?_⟩
    calc
      T = (1 / 2 : ℂ) • (T + star T) +
          (-(1 / 2 : ℂ) * Complex.I) • (Complex.I • (T - star T)) := by
        rw [smul_smul, hi]
        module
      _ = _ := by rw [ha', hb', smul_smul, smul_smul, add_smul]
  · intro hscalar W hc hW
    let : CompleteSpace W := hc.completeSpace_coe
    have hmap (g : G) : W.map (U g).toLinearEquiv.toLinearMap = W := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hW g y hy
      · intro hx
        refine ⟨(U g).symm x, ?_, (U g).apply_symm_apply x⟩
        have hm := hW g⁻¹ x hx
        rw [hinv g] at hm
        exact hm
    have hP (g : G) (x : E) :
        W.starProjection (U g x) = U g (W.starProjection x) := by
      have h := Submodule.starProjection_map_apply (U g) W (U g x)
      simpa only [hmap, LinearIsometryEquiv.symm_apply_apply] using h
    obtain ⟨c, hp⟩ := hscalar W.starProjection hP
    by_cases hz : c = 0
    · left
      simpa [hp, hz] using W.range_starProjection.symm
    · right
      apply top_unique
      intro x _
      have hx : W.starProjection x ∈ W := W.starProjection_apply_mem x
      rw [hp, smul_apply, id_apply] at hx
      simpa [smul_smul, inv_mul_cancel₀ hz] using W.smul_mem c⁻¹ hx

end Schur

lemma commutant_pair {G H : Type*} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ρ : G →* (H ≃ₗᵢ[ℝ] H)) :
    (∀ T : Pair H →L[ℂ] Pair H, (∀ g x, T (pairIso (ρ g) x) = pairIso (ρ g) (T x)) →
      ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ (Pair H)) ↔
    (∀ T : H →L[ℝ] H, (∀ g x, T (ρ g x) = ρ g (T x)) →
      ∃ c : ℝ, T = c • ContinuousLinearMap.id ℝ H) := by
  constructor
  · intro h T hT
    have he (g : G) (x : Pair H) :
        pairLift T (pairIso (ρ g) x) = pairIso (ρ g) (pairLift T x) := by
      simp [hT]
    obtain ⟨c, hc⟩ := h (pairLift T) he
    refine ⟨c.re, ContinuousLinearMap.ext fun x => ?_⟩
    have hx := congrArg WithLp.fst (DFunLike.congr_fun hc (WithLp.toLp 2 (x, 0)))
    simpa only [pairLift_apply, WithLp.toLp_fst, WithLp.toLp_snd, smul_apply, id_apply, pair_smul,
      smul_zero, sub_zero] using hx
  · intro h T hT
    -- Complex linearity determines the operator from its first column.
    let e : Pair H ≃L[ℝ] (H × H) := pairEquiv
    let C : H →L[ℝ] H × H :=
      (e : Pair H →L[ℝ] H × H).comp
        ((T.restrictScalars ℝ).comp ((e.symm : (H × H) →L[ℝ] Pair H).comp (inl ℝ H H)))
    let A := (fst ℝ H H).comp C
    let B := (snd ℝ H H).comp C
    have hA (x : H) : A x = (T (WithLp.toLp 2 (x, 0))).fst := rfl
    have hB (x : H) : B x = (T (WithLp.toLp 2 (x, 0))).snd := rfl
    have hcol (g : G) (x : H) :
        T (WithLp.toLp 2 (ρ g x, 0)) = pairIso (ρ g) (T (WithLp.toLp 2 (x, 0))) := by
      simpa only [pairIso_apply, WithLp.toLp_fst, WithLp.toLp_snd, map_zero] using
        hT g (WithLp.toLp 2 (x, 0))
    have ha (g : G) (x : H) : A (ρ g x) = ρ g (A x) :=
      by simpa only [hA, pairIso_apply, WithLp.toLp_fst] using congrArg WithLp.fst (hcol g x)
    have hb (g : G) (x : H) : B (ρ g x) = ρ g (B x) :=
      by simpa only [hB, pairIso_apply, WithLp.toLp_snd] using congrArg WithLp.snd (hcol g x)
    obtain ⟨a, ha'⟩ := h A ha
    obtain ⟨b, hb'⟩ := h B hb
    have hfirst (x : H) :
        T (WithLp.toLp 2 (x, 0)) = WithLp.toLp 2 (a • x, b • x) := by
      apply WithLp.ofLp_injective
      exact Prod.ext (DFunLike.congr_fun ha' x) (DFunLike.congr_fun hb' x)
    refine ⟨⟨a, b⟩, ContinuousLinearMap.ext fun p => ?_⟩
    change T p = (⟨a, b⟩ : ℂ) • p
    have hp : p = WithLp.toLp 2 (p.fst, 0) + Complex.I • WithLp.toLp 2 (p.snd, 0) := by
      rw [pair_I]
      apply WithLp.ofLp_injective
      simpa using (Prod.eta (WithLp.ofLp p)).symm
    calc
      T p = T (WithLp.toLp 2 (p.fst, 0) + Complex.I • WithLp.toLp 2 (p.snd, 0)) :=
        congrArg T hp
      _ = _ := by
        rw [map_add, map_smul, hfirst, hfirst, pair_I, pair_smul]
        apply WithLp.ofLp_injective
        simp [sub_eq_add_neg]

end OMA.Mo203584

theorem OMA.solution : type_of% @OMA.S_mo_203584.main := by
  intro G H _ _ _ _ ρ _
  exact (OMA.Mo203584.irreducible_pair ρ).trans
    ((OMA.Mo203584.complex_schur (fun g => OMA.Mo203584.pairIso (ρ g))
      (OMA.Mo203584.pairIso_inv ρ)).trans (OMA.Mo203584.commutant_pair ρ))
