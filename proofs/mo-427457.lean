import OMAStatements.S_mo_427457

-- Problem: From time-dependent Hamiltonians to time-dependent symplectic/Poisson structures
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_427457.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped ContDiff Manifold
open OMA.S_mo_427457

namespace Mo427457

abbrev E : Type := EuclideanSpace ℝ (Fin 2)
abbrev SF : Type := SmoothFun 2 E

theorem sf_contDiff (f : SF) : ContDiff ℝ ∞ (f : E → ℝ) :=
  contMDiff_iff_contDiff.mp f.contMDiff

theorem sf_diff (f : SF) : Differentiable ℝ (f : E → ℝ) :=
  (sf_contDiff f).differentiable (by simp)

theorem add_ev (f g : SF) (p : E) : (f + g) p = f p + g p := rfl
theorem sub_ev (f g : SF) (p : E) : (f - g) p = f p - g p := rfl
theorem mul_ev (f g : SF) (p : E) : (f * g) p = f p * g p := rfl
theorem neg_ev (f : SF) (p : E) : (-f) p = -(f p) := rfl
theorem smul_ev (c : ℝ) (f : SF) (p : E) : (c • f) p = c * f p := rfl
theorem zero_ev (p : E) : (0 : SF) p = 0 := rfl
theorem one_ev (p : E) : (1 : SF) p = 1 := rfl

/-- The coordinate vector field `∂ᵢ` acting on smooth functions. -/
noncomputable def D (i : Fin 2) : SF →ₗ[ℝ] SF where
  toFun f := ⟨fun p => fderiv ℝ (f : E → ℝ) p (EuclideanSpace.single i 1),
    contMDiff_iff_contDiff.mpr
      (((sf_contDiff f).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const)⟩
  map_add' f g := by
    apply ContMDiffMap.ext
    intro p
    show fderiv ℝ (⇑(f + g)) p _ = fderiv ℝ ⇑f p _ + fderiv ℝ ⇑g p _
    have h : (⇑(f + g) : E → ℝ) = fun q => f q + g q := rfl
    rw [h, fderiv_fun_add (sf_diff f p) (sf_diff g p)]
    rfl
  map_smul' c f := by
    apply ContMDiffMap.ext
    intro p
    show fderiv ℝ (⇑(c • f)) p _ = c * fderiv ℝ ⇑f p _
    have h : (⇑(c • f) : E → ℝ) = fun q => c • f q := rfl
    rw [h, fderiv_fun_const_smul (sf_diff f p)]
    rfl

theorem D_ev (i : Fin 2) (f : SF) (p : E) :
    D i f p = fderiv ℝ (f : E → ℝ) p (EuclideanSpace.single i 1) := rfl

theorem D_mul (i : Fin 2) (g h : SF) : D i (g * h) = D i g * h + g * D i h := by
  apply ContMDiffMap.ext
  intro p
  show fderiv ℝ (⇑(g * h)) p _ = fderiv ℝ ⇑g p _ * h p + g p * fderiv ℝ ⇑h p _
  have e : (⇑(g * h) : E → ℝ) = fun q => g q * h q := rfl
  rw [e, fderiv_fun_mul (sf_diff g p) (sf_diff h p)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem D_comm (f : SF) : D 1 (D 0 f) = D 0 (D 1 f) := by
  apply ContMDiffMap.ext
  intro p
  have hd : DifferentiableAt ℝ (fderiv ℝ (f : E → ℝ)) p :=
    (((sf_contDiff f).fderiv_right (m := ∞) le_rfl).differentiable (by simp)) p
  have key : ∀ i j : Fin 2, D i (D j f) p
      = fderiv ℝ (fderiv ℝ (f : E → ℝ)) p (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) := by
    intro i j
    show fderiv ℝ (fun q => fderiv ℝ (f : E → ℝ) q (EuclideanSpace.single j 1)) p _ = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact ((sf_contDiff f).contDiffAt.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)) _ _

/-- The standard Poisson bracket on the plane. -/
noncomputable def B0 : SF →ₗ[ℝ] SF →ₗ[ℝ] SF :=
  LinearMap.mk₂ ℝ (fun f g => D 0 f * D 1 g - D 1 f * D 0 g)
    (by intro f f' g; simp only [map_add]; ring)
    (by intro c f g; simp only [map_smul, smul_mul_assoc, smul_sub])
    (by intro f g g'; simp only [map_add]; ring)
    (by intro c f g; simp only [map_smul, mul_smul_comm, smul_sub])

theorem B0_apply (f g : SF) : B0 f g = D 0 f * D 1 g - D 1 f * D 0 g := rfl

theorem B0_poisson : IsPoissonBracket 2 E B0 where
  antisymm f g := by simp only [B0_apply]; ring
  leibniz f g h := by simp only [B0_apply, D_mul]; ring
  jacobi f g h := by
    simp only [B0_apply, map_sub, LinearMap.sub_apply, D_mul, D_comm]
    ring

/-- Coordinate functions. -/
noncomputable def xc (i : Fin 2) : SF :=
  ⟨fun p => EuclideanSpace.proj i p,
    contMDiff_iff_contDiff.mpr (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff⟩

theorem xc_coe (i : Fin 2) : (⇑(xc i) : E → ℝ) = ⇑(EuclideanSpace.proj i : E →L[ℝ] ℝ) := rfl

theorem xc_ev (i : Fin 2) (p : E) : xc i p = p i := by
  rw [xc_coe]; simp

theorem D_xc (i j : Fin 2) (p : E) : D j (xc i) p = if i = j then 1 else 0 := by
  rw [D_ev, xc_coe, ContinuousLinearMap.fderiv]
  simp [PiLp.single_apply]

theorem poisson_self {B' : SF →ₗ[ℝ] SF →ₗ[ℝ] SF} (hP : IsPoissonBracket 2 E B')
    (f : SF) : B' f f = 0 := by
  apply ContMDiffMap.ext
  intro p
  have h := congrArg (fun F : SF => F p) (hP.antisymm f f)
  have h' : B' f f p = -(B' f f p) := h
  show B' f f p = 0
  linarith

theorem poisson_one {B' : SF →ₗ[ℝ] SF →ₗ[ℝ] SF} (hP : IsPoissonBracket 2 E B')
    (f : SF) : B' f 1 = 0 := by
  have h := hP.leibniz f 1 1
  rw [mul_one, mul_one, one_mul] at h
  have h2 : B' f 1 + 0 = B' f 1 + B' f 1 := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

theorem poisson_const {B' : SF →ₗ[ℝ] SF →ₗ[ℝ] SF} (hP : IsPoissonBracket 2 E B')
    (c : ℝ) (f : SF) : B' (c • (1 : SF)) f = 0 := by
  rw [hP.antisymm, map_smul, poisson_one hP, smul_zero, neg_zero]

/-- The time-dependent Hamiltonian `(1 - t) x₁ + t x₂`. -/
def Hfun : E × ℝ → ℝ := fun p => (1 - p.2) * p.1 0 + p.2 * p.1 1

theorem H_smooth : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ Hfun := by
  have h2 : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : E × ℝ => p.2) := contMDiff_snd
  have hx : ∀ i : Fin 2,
      ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : E × ℝ => p.1 i) := fun i =>
    ((EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.contMDiff).comp contMDiff_fst
  exact ((contMDiff_const.sub h2).mul (hx 0)).add (h2.mul (hx 1))

end Mo427457

open Mo427457 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427457.main) := by
  intro h
  obtain ⟨H0, B, hP, -, hEq⟩ := h 2 E B0 B0_poisson Hfun H_smooth
  have e0 := hEq 0 (xc 0) (by intro x; simp [Hfun, xc_ev])
  have e1 := hEq 1 (xc 1) (by intro x; simp [Hfun, xc_ev])
  -- both partial derivatives of `H0` vanish
  have hA : ∀ p, fderiv ℝ (H0 : E → ℝ) p (EuclideanSpace.single 1 1) = 0 := by
    intro p
    have t := congrArg (fun F : SF => F p) (e0 H0)
    rw [poisson_self (hP 0)] at t
    have t' : D 0 (xc 0) p * D 1 H0 p - D 1 (xc 0) p * D 0 H0 p = 0 := t
    rw [D_xc, D_xc] at t'
    simpa [D_ev] using t'
  have hB : ∀ p, fderiv ℝ (H0 : E → ℝ) p (EuclideanSpace.single 0 1) = 0 := by
    intro p
    have t := congrArg (fun F : SF => F p) (e1 H0)
    rw [poisson_self (hP 1)] at t
    have t' : D 0 (xc 1) p * D 1 H0 p - D 1 (xc 1) p * D 0 H0 p = 0 := t
    rw [D_xc, D_xc] at t'
    simpa [D_ev] using t'
  have hF : ∀ p, fderiv ℝ (H0 : E → ℝ) p = 0 := by
    intro p
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
        + v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp
    rw [hv, map_add, map_smul, map_smul, hA p, hB p]
    simp
  have hc := is_const_of_fderiv_eq_zero (sf_diff H0) hF
  have hH0 : H0 = (H0 0) • (1 : SF) := by
    apply ContMDiffMap.ext
    intro p
    show H0 p = H0 0 * 1
    rw [mul_one]
    exact hc p 0
  have t := congrArg (fun F : SF => F (0 : E)) (e0 (xc 1))
  rw [hH0, poisson_const (hP 0)] at t
  have t' : D 0 (xc 0) 0 * D 1 (xc 1) 0 - D 1 (xc 0) 0 * D 0 (xc 1) 0 = 0 := t
  rw [D_xc, D_xc, D_xc, D_xc] at t'
  simp at t'
