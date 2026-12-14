import OMAStatements.S_mo_387378
import Mathlib

namespace OMA.S_mo_387378.Aux

open OMA.S_mo_387378

theorem hodge_aux {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
    (d : F →ₗ[ℂ] G) (p : E →ₗ[ℂ] F) (hdp : d ∘ₗ p = 0) (x : F) (hx : d x = 0) :
    ∃! y : F, (d.adjoint ∘ₗ d + p ∘ₗ p.adjoint) y = 0 ∧ x - y ∈ LinearMap.range p := by
  have key : ∀ y : F, (d.adjoint ∘ₗ d + p ∘ₗ p.adjoint) y = 0 → p.adjoint y = 0 := by
    intro y h
    have h1 : inner ℂ ((d.adjoint ∘ₗ d + p ∘ₗ p.adjoint) y) y = 0 := by
      rw [h, inner_zero_left]
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, inner_add_left,
      LinearMap.adjoint_inner_left d y (d y),
      ← LinearMap.adjoint_inner_right p (p.adjoint y) y] at h1
    have h2 : ‖d y‖ ^ 2 + ‖p.adjoint y‖ ^ 2 = 0 := by
      have h := congrArg RCLike.re h1
      rw [map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq, map_zero] at h
      exact h
    have h3 : ‖p.adjoint y‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖d y‖, sq_nonneg ‖p.adjoint y‖]
    simpa using h3
  have hpd : ∀ e : E, d (p e) = 0 := fun e => by
    have := LinearMap.congr_fun hdp e
    simpa using this
  obtain ⟨z, hz, y, hy, hxy⟩ := (LinearMap.range p).exists_add_mem_mem_orthogonal x
  obtain ⟨e, rfl⟩ := LinearMap.mem_range.mp hz
  have hpy : p.adjoint y = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [LinearMap.adjoint_inner_left]
    exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self p _) hy
  have hdy : d y = 0 := by
    have : y = x - p e := by rw [hxy]; abel
    rw [this, map_sub, hx, hpd, sub_zero]
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · simp [hpy, hdy]
  · rw [hxy]
    simp
  · rintro y' ⟨h1, h2⟩
    have hpy' := key y' h1
    obtain ⟨e', he'⟩ := LinearMap.mem_range.mp h2
    have hsub : y' - y = p (e - e') := by
      rw [map_sub, he', hxy]; abel
    rw [← sub_eq_zero]
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    nth_rewrite 2 [hsub]
    rw [← LinearMap.adjoint_inner_left, map_sub, hpy, hpy', sub_zero, inner_zero_left]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem sub_proj_mem (W : Submodule ℂ E) (v : E) :
    v - (Wᗮ.orthogonalProjectionOnto v : E) ∈ W := by
  have h := Submodule.sub_starProjection_mem_orthogonal (K := Wᗮ) v
  rw [Submodule.orthogonal_orthogonal] at h
  exact h

noncomputable def phi (W : Submodule ℂ E) : (E ⧸ W) ≃ₗ[ℂ] Wᗮ :=
  LinearEquiv.ofBijective (W.liftQ (Wᗮ.orthogonalProjectionOnto.toLinearMap) (by
    intro w hw
    rw [LinearMap.mem_ker]
    exact Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hw)) (by
    constructor
    · rw [← LinearMap.ker_eq_bot]
      apply Submodule.ker_liftQ_eq_bot
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have h := sub_proj_mem W v
      have hv' : Wᗮ.orthogonalProjectionOnto v = 0 := hv
      rw [hv'] at h
      simpa using h
    · rw [← LinearMap.range_eq_top, Submodule.range_liftQ, LinearMap.range_eq_top]
      intro y
      exact ⟨y, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y⟩)

theorem phi_mk (W : Submodule ℂ E) (v : E) :
    phi W (W.mkQ v) = Wᗮ.orthogonalProjectionOnto v := rfl

theorem comp_proj {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (W : Submodule ℂ E) (W' : Submodule ℂ F) (Q : E →ₗ[ℂ] F)
    (hW : W ≤ W'.comap Q) (v : E) :
    W'ᗮ.orthogonalProjectionOnto (Q (Wᗮ.orthogonalProjectionOnto v : E)) =
      W'ᗮ.orthogonalProjectionOnto (Q v) := by
  have h := hW (sub_proj_mem W v)
  rw [Submodule.mem_comap, map_sub] at h
  have h2 := Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero h
  rw [map_sub, sub_eq_zero] at h2
  exact h2.symm

end OMA.S_mo_387378.Aux

open OMA.S_mo_387378

theorem OMA.solution : type_of% @OMA.S_mo_387378.main := by
  intro V _ _ _ Q W hQ hW
  have h4 : ∀ i, compressedDiff Q W i ∘ₗ incomingDiff Q W i = 0 := by
    intro i
    cases i with
    | zero => exact LinearMap.comp_zero _
    | succ j =>
      show compressedDiff Q W (j + 1) ∘ₗ compressedDiff Q W j = 0
      apply LinearMap.ext
      intro x
      show (W (j + 1 + 1))ᗮ.orthogonalProjectionOnto
        (Q (j + 1) ((W (j + 1))ᗮ.orthogonalProjectionOnto (Q j (x : V j)) : V (j + 1))) = 0
      rw [Aux.comp_proj (W (j + 1)) (W (j + 1 + 1)) (Q (j + 1)) (hW (j + 1)) (Q j x)]
      have h := LinearMap.congr_fun (hQ j) (x : V j)
      rw [LinearMap.comp_apply] at h
      rw [h]
      simp
  refine ⟨fun i => Aux.phi (W i), ?_, ?_, ?_, h4, ?_⟩
  · intro i x
    rfl
  · intro i x
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
    show (W (i + 1))ᗮ.orthogonalProjectionOnto (Q i v) =
      (W (i + 1))ᗮ.orthogonalProjectionOnto (Q i ((W i)ᗮ.orthogonalProjectionOnto v : V i))
    exact (Aux.comp_proj (W i) (W (i + 1)) (Q i) (hW i) v).symm
  · intro i y
    have hz : (Q i).adjoint (y : V (i + 1)) ∈ (W i)ᗮ := by
      intro w hw
      rw [LinearMap.adjoint_inner_right]
      exact y.2 _ (hW i hw)
    have h : (compressedDiff Q W i).adjoint y = ⟨_, hz⟩ := by
      apply ext_inner_right ℂ
      intro u
      rw [LinearMap.adjoint_inner_left]
      show inner ℂ y ((W (i + 1))ᗮ.orthogonalProjectionOnto (Q i (u : V i))) =
        inner ℂ ((Q i).adjoint (y : V (i + 1))) (u : V i)
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, LinearMap.adjoint_inner_left]
    rw [h]
  · intro i x hx
    exact Aux.hodge_aux (compressedDiff Q W i) (incomingDiff Q W i) (h4 i) x hx
