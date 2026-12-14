import OMAStatements.S_mo_407493
import Mathlib

-- Problem: mo-407493
-- Upstream: https://mathoverflow.net/questions/407493
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux407493
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma orth_tg (g : Matrix.orthogonalGroup n ℝ) : g.1.transpose * g.1 = 1 := by
  have := Unitary.star_mul_self_of_mem g.2
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this

lemma orth_gt (g : Matrix.orthogonalGroup n ℝ) : g.1 * g.1.transpose = 1 := by
  have := Unitary.mul_star_self_of_mem g.2
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this

lemma inv_val (g : Matrix.orthogonalGroup n ℝ) : (g⁻¹).1 = g.1.transpose := by
  show star g.1 = _
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

lemma comm_of_conj (g : Matrix.orthogonalGroup n ℝ) (J : Matrix n n ℝ)
    (h : g.1 * J * g.1.transpose = J) : g.1 * J = J * g.1 := by
  calc g.1 * J = g.1 * J * (g.1.transpose * g.1) := by rw [orth_tg, Matrix.mul_one]
  _ = (g.1 * J * g.1.transpose) * g.1 := by simp only [Matrix.mul_assoc]
  _ = J * g.1 := by rw [h]

lemma conj_of_comm (g : Matrix.orthogonalGroup n ℝ) (J : Matrix n n ℝ)
    (h : g.1 * J = J * g.1) : g.1 * J * g.1.transpose = J := by
  rw [h, Matrix.mul_assoc, orth_gt, Matrix.mul_one]

lemma mat_ext {A B : Matrix n n ℝ} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simpa using h y)

theorem rev [Nonempty n] (G : Subgroup (Matrix.orthogonalGroup n ℝ))
    (hirr : ∀ W : Submodule ℝ (n → ℝ), (∀ g ∈ G, ∀ v ∈ W, g.1.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (J : Matrix n n ℝ) (hJ : J.PosSemidef) (hinv : ∀ g ∈ G, g.1 * J * g.1.transpose = J) :
    ∃ c : ℝ, J = c • (1 : Matrix n n ℝ) := by
  obtain ⟨i⟩ := ‹Nonempty n›
  set v := hJ.1.eigenvectorBasis i
  set μ := hJ.1.eigenvalues i
  have hv : J *ᵥ ⇑v = μ • ⇑v := hJ.1.mulVec_eigenvectorBasis i
  have hv0 : (⇑v : n → ℝ) ≠ 0 := by
    intro h0
    have h1 : ‖v‖ = 1 := hJ.1.eigenvectorBasis.orthonormal.1 i
    have : v = 0 := by
      have : WithLp.ofLp v = WithLp.ofLp (0 : EuclideanSpace ℝ n) := h0
      exact WithLp.ofLp_injective 2 this
    rw [this, norm_zero] at h1
    exact zero_ne_one h1
  let W := LinearMap.ker (Matrix.toLin' (J - μ • (1 : Matrix n n ℝ)))
  have hmem : ∀ x, x ∈ W ↔ J *ᵥ x = μ • x := by
    intro x
    simp [W, sub_eq_zero]
  have hWinv : ∀ g ∈ G, ∀ x ∈ W, g.1.mulVec x ∈ W := by
    intro g hg x hx
    rw [hmem] at hx ⊢
    rw [Matrix.mulVec_mulVec, ← comm_of_conj g J (hinv g hg), ← Matrix.mulVec_mulVec, hx,
      Matrix.mulVec_smul]
  rcases hirr W hWinv with h | h
  · exfalso
    have : (⇑v : n → ℝ) ∈ W := (hmem _).2 hv
    rw [h] at this
    exact hv0 (by simpa using this)
  · refine ⟨μ, mat_ext fun y => ?_⟩
    have : y ∈ W := h ▸ Submodule.mem_top
    rw [(hmem y).1 this, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem fwd (G : Subgroup (Matrix.orthogonalGroup n ℝ))
    (hF : ∀ J : Matrix n n ℝ, J.PosSemidef → (∀ g ∈ G, g.1 * J * g.1.transpose = J) →
      ∃ c : ℝ, J = c • (1 : Matrix n n ℝ))
    (W : Submodule ℝ (n → ℝ)) (hW : ∀ g ∈ G, ∀ v ∈ W, g.1.mulVec v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  let K : Submodule ℝ (EuclideanSpace ℝ n) := W.comap (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap
  have hK : ∀ x : EuclideanSpace ℝ n, x ∈ K ↔ WithLp.ofLp x ∈ W := fun x => Iff.rfl
  let P : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n := K.starProjection.toLinearMap
  let J : Matrix n n ℝ := Matrix.toEuclideanLin.symm P
  have hJP0 : Matrix.toEuclideanLin J = P := Matrix.toEuclideanLin.apply_symm_apply P
  have hJP : ∀ y : n → ℝ, J *ᵥ y = WithLp.ofLp (K.starProjection (WithLp.toLp 2 y)) := by
    intro y
    have := congrArg (fun f => WithLp.ofLp (f (WithLp.toLp 2 y))) hJP0
    simpa [P] using this
  have hPSD : J.PosSemidef := by
    rw [← Matrix.isPositive_toEuclideanLin_iff, hJP0]
    exact (Submodule.isSymmetricProjection_starProjection K).isPositive
  -- action of g on Euclidean space
  have hKg : ∀ g ∈ G, ∀ x ∈ K, WithLp.toLp 2 (g.1 *ᵥ WithLp.ofLp x) ∈ K := by
    intro g hg x hx
    exact hW g hg _ hx
  have hKo : ∀ g ∈ G, ∀ y ∈ Kᗮ, WithLp.toLp 2 (g.1 *ᵥ WithLp.ofLp y) ∈ Kᗮ := by
    intro g hg y hy
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hu' : WithLp.toLp 2 ((g⁻¹).1 *ᵥ WithLp.ofLp u) ∈ K := hKg _ (G.inv_mem hg) u hu
    have h0 := (Submodule.mem_orthogonal _ _).1 hy _ hu'
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h0 ⊢
    simp only [star_trivial, inv_val] at h0 ⊢
    rw [Matrix.mulVec_transpose] at h0
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
    exact h0
  have hcomm : ∀ g ∈ G, g.1 * J = J * g.1 := by
    intro g hg
    refine mat_ext fun y => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hJP, hJP]
    set x : EuclideanSpace ℝ n := WithLp.toLp 2 y
    have hx : y = WithLp.ofLp x := rfl
    have key : K.starProjection (WithLp.toLp 2 (g.1 *ᵥ WithLp.ofLp x)) =
        WithLp.toLp 2 (g.1 *ᵥ WithLp.ofLp (K.starProjection x)) := by
      apply Submodule.eq_starProjection_of_mem_orthogonal'
        (hKg g hg _ (K.starProjection_apply_mem x))
        (hKo g hg _ (K.sub_starProjection_mem_orthogonal x))
      ext1
      simp [Matrix.mulVec_sub]
    rw [hx, key]
  obtain ⟨c, hc⟩ := hF J hPSD (fun g hg => conj_of_comm g J (hcomm g hg))
  have hJc : ∀ y, J *ᵥ y = c • y := fun y => by rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec]
  by_cases h1 : c = 1
  · right
    rw [eq_top_iff]
    intro y _
    have h := hJc y
    rw [hJP, h1, one_smul] at h
    rw [← h]
    exact (hK _).1 (K.starProjection_apply_mem _)
  · left
    rw [eq_bot_iff]
    intro y hy
    have h := hJc y
    rw [hJP, (K.starProjection_eq_self_iff).2 ((hK (WithLp.toLp 2 y)).2 hy)] at h
    have : (1 - c) • y = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact h
    rw [Submodule.mem_bot]
    exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm h1))

end OMA.Aux407493

theorem OMA.solution : type_of% @OMA.S_mo_407493.main := by
  intro G
  exact ⟨fun h => OMA.Aux407493.fwd G h, fun h => OMA.Aux407493.rev G h⟩
