import OMAStatements.S_mo_389338

/-!
Crux. For every natural n, every compact Hausdorff complex manifold M modeled
on Coordinates n, every HermitianMetric g, and every sequence f : ℕ → ℂ → M,
assume that for each i : ℕ, f i is holomorphic on the open disk of radius
(i : ℝ) + 2 about zero, its energy at zero is one, and for every t in that
disk its energy at t is at most (((i : ℝ) + 2) / ((i : ℝ) + 2 − ‖t‖)) ^ 2.
Here the energy of a germ at t is the real part of the Hermitian squared
length of its derivative applied to 1. Then there exist a real r > 0 and a
map F : ℂ → M, holomorphic on the open disk of radius r about zero, with
energy one at zero and energy at most one at every t in that disk.
-/

open scoped Manifold ContDiff
open OMA.S_mo_389338
open Filter Topology

namespace OMA

private abbrev FiberForm (n : ℕ) :=
  Coordinates n →ₗ⋆[ℂ] Coordinates n →ₗ[ℂ] ℂ

private theorem sum_basisVector {n : ℕ} (v : Coordinates n) :
    (∑ i, v i • basisVector i) = v := by
  classical
  ext j
  simp [basisVector, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, eq_comm]

private theorem gram_mulVec {n : ℕ} (h : FiberForm n) (v : Coordinates n) :
    Matrix.mulVec (fun i j => h (basisVector i) (basisVector j) : Matrix (Fin n) (Fin n) ℂ) v =
      fun i => h (basisVector i) v := by
  classical
  ext i
  change (∑ j, h (basisVector i) (basisVector j) * v j) = h (basisVector i) v
  conv_rhs => rw [← sum_basisVector v]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

private theorem form_ext_first {n : ℕ} (h k : FiberForm n) (v : Coordinates n)
    (eq : ∀ i, h (basisVector i) v = k (basisVector i) v) (u : Coordinates n) :
    h u v = k u v := by
  classical
  rw [← sum_basisVector u]
  simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, eq]

private theorem gram_solve {n : ℕ} (h : FiberForm n)
    (hp : ∀ v, v ≠ 0 → 0 < (h v v).re) (b : Coordinates n) :
    ∀ i, h (basisVector i)
      (Matrix.mulVec (fun j k => h (basisVector j) (basisVector k) : Matrix (Fin n) (Fin n) ℂ)⁻¹ b)
      = b i := by
  classical
  let H : Matrix (Fin n) (Fin n) ℂ := fun j k => h (basisVector j) (basisVector k)
  have hH : IsUnit H := Matrix.mulVec_injective_iff_isUnit.mp (by
    intro u v huv
    have hzero : (fun i => h (basisVector i) (u - v)) = 0 := by
      rw [gram_mulVec, gram_mulVec] at huv
      funext i
      simpa only [Pi.zero_apply, map_sub] using sub_eq_zero.mpr (congrFun huv i)
    have hdiag : h (u - v) (u - v) = 0 := by
      apply form_ext_first h 0
      intro i
      simpa using congrFun hzero i
    by_contra hne
    have := hp (u - v) (sub_ne_zero.mpr hne)
    rw [hdiag, Complex.zero_re] at this
    exact (lt_irrefl 0) this)
  have heq : H.mulVec (H⁻¹.mulVec b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det H).mp hH),
      Matrix.one_mulVec]
  change ∀ i, h (basisVector i) (H⁻¹.mulVec b) = b i
  rw [gram_mulVec] at heq
  exact congrFun heq

private theorem form_cauchy_schwarz {n : ℕ} (h : FiberForm n)
    (hh : ∀ u v, star (h u v) = h v u)
    (hp : ∀ v, v ≠ 0 → 0 < (h v v).re) (u v : Coordinates n) :
    ‖h u v‖ ^ 2 ≤ (h u u).re * (h v v).re := by
  letI : PreInnerProductSpace.Core ℂ (Coordinates n) :=
    { inner := fun x y => h x y
      conj_inner_symm := fun x y => hh y x
      re_inner_nonneg := fun x => by
        change 0 ≤ (h x x).re
        by_cases hx : x = 0
        · simp [hx]
        · exact (hp x hx).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp [map_smulₛₗ, smul_eq_mul] }
  have hc := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℂ) u v
  change ‖h u v‖ * ‖h v u‖ ≤ (h u u).re * (h v v).re at hc
  rw [← hh u v, Complex.star_def, Complex.norm_conj, ← pow_two] at hc
  exact hc

private theorem form_matrix_sum {n : ℕ} (h : FiberForm n) (u v : Coordinates n) :
    h u v =
      ∑ i, ∑ j, star (u i) * (h (basisVector i) (basisVector j) * v j) := by
  classical
  conv_lhs => rw [← sum_basisVector u]
  simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_sum]
  congr 1
  exact (congrFun (gram_mulVec h v) i).symm

private theorem del_mul_rule {f g : ℂ → ℂ} {t : ℂ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    del (fun s => f s * g s) t = del f t * g t + f t * del g t := by
  rw [del, fderiv_fun_mul hf hg, del, del]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, op_smul_eq_mul]
  ring

private theorem delBar_mul_rule {f g : ℂ → ℂ} {t : ℂ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    delBar (fun s => f s * g s) t = delBar f t * g t + f t * delBar g t := by
  rw [delBar, fderiv_fun_mul hf hg, delBar, delBar]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, op_smul_eq_mul]
  ring

private theorem delBar_holo {f : ℂ → ℂ} {t : ℂ}
    (hf : DifferentiableAt ℂ f t) : delBar f t = 0 := by
  rw [delBar, hf.fderiv_restrictScalars ℝ]
  have hI : fderiv ℂ f t Complex.I = Complex.I * fderiv ℂ f t 1 := by
    simpa only [smul_eq_mul, mul_one] using (fderiv ℂ f t).map_smul Complex.I (1 : ℂ)
  change (fderiv ℂ f t 1 + Complex.I * fderiv ℂ f t Complex.I) / 2 = _
  rw [hI]
  linear_combination (fderiv ℂ f t 1 / 2) * Complex.I_mul_I

private theorem del_holo {f : ℂ → ℂ} {t : ℂ}
    (hf : DifferentiableAt ℂ f t) : del f t = deriv f t := by
  rw [del, hf.fderiv_restrictScalars ℝ, deriv]
  have hI : fderiv ℂ f t Complex.I = Complex.I * fderiv ℂ f t 1 := by
    simpa only [smul_eq_mul, mul_one] using (fderiv ℂ f t).map_smul Complex.I (1 : ℂ)
  change (fderiv ℂ f t 1 - Complex.I * fderiv ℂ f t Complex.I) / 2 = _
  rw [hI]
  linear_combination -(fderiv ℂ f t 1 / 2) * Complex.I_mul_I

private theorem contDiffAt_del {f : ℂ → ℂ} {t : ℂ}
    (hf : ContDiffAt ℝ ∞ f t) : ContDiffAt ℝ ∞ (del f) t := by
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ f) t := hf.fderiv_right (by simp)
  unfold del
  fun_prop

private theorem del_congr {f g : ℂ → ℂ} {t : ℂ} (h : f =ᶠ[𝓝 t] g) :
    del f t = del g t := by
  unfold del
  rw [h.fderiv_eq]

private theorem delBar_congr {f g : ℂ → ℂ} {t : ℂ} (h : f =ᶠ[𝓝 t] g) :
    delBar f t = delBar g t := by
  unfold delBar
  rw [h.fderiv_eq]

private theorem del_star_rule {f : ℂ → ℂ} {t : ℂ}
    (hf : DifferentiableAt ℝ f t) :
    del (fun s => star (f s)) t = star (delBar f t) := by
  rw [del, hf.hasFDerivAt.star.fderiv, delBar]
  simp [Complex.star_def, map_div₀, map_add, map_mul, Complex.conj_I]
  ring

private theorem delBar_star_rule {f : ℂ → ℂ} {t : ℂ}
    (hf : DifferentiableAt ℝ f t) :
    delBar (fun s => star (f s)) t = star (del f t) := by
  rw [delBar, hf.hasFDerivAt.star.fderiv, del]
  simp [Complex.star_def, map_div₀, map_sub, map_mul, Complex.conj_I]

private theorem del_add_rule {f g : ℂ → ℂ} {t : ℂ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    del (fun s => f s + g s) t = del f t + del g t := by
  rw [del, fderiv_fun_add hf hg, del, del]
  simp only [ContinuousLinearMap.add_apply]
  ring

private theorem delBar_add_rule {f g : ℂ → ℂ} {t : ℂ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    delBar (fun s => f s + g s) t = delBar f t + delBar g t := by
  rw [delBar, fderiv_fun_add hf hg, delBar, delBar]
  simp only [ContinuousLinearMap.add_apply]
  ring

private theorem contDiffAt_deriv_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {t : ℂ} (hf : ContDiffAt ℂ ∞ f t) : ContDiffAt ℂ ∞ (deriv f) t := by
  have hdf : ContDiffAt ℂ ∞ (fderiv ℂ f) t := hf.fderiv_right (by simp)
  unfold deriv
  fun_prop


private theorem eventually_differentiable {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}
    (hf : ContDiffAt 𝕜 ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y := by
  filter_upwards [(hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with y hy
  exact hy.differentiableAt (by simp)

private theorem contDiffAt_conj_complex {f : ℂ → ℂ} {t : ℂ}
    (hf : ContDiffAt ℝ ∞ f t) : ContDiffAt ℝ ∞ (fun s => star (f s)) t :=
  Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp t hf

private theorem del_three {u h v : ℂ → ℂ} {t : ℂ}
    (hu : DifferentiableAt ℂ u t) (hh : DifferentiableAt ℝ h t)
    (hv : DifferentiableAt ℂ v t) :
    del (fun s => star (u s) * (h s * v s)) t =
      star (u t) * (del h t * v t + h t * deriv v t) := by
  have huR := hu.restrictScalars ℝ
  have hvR := hv.restrictScalars ℝ
  have hprod : DifferentiableAt ℝ (fun s => h s * v s) t := hh.mul hvR
  rw [del_mul_rule (huR.hasFDerivAt.star.differentiableAt) hprod,
    del_star_rule huR, delBar_holo hu, star_zero, zero_mul, zero_add,
    del_mul_rule hh hvR, del_holo hv]

private theorem mixed_three {u h v : ℂ → ℂ} {t : ℂ}
    (hu : ContDiffAt ℂ ∞ u t) (hh : ContDiffAt ℝ ∞ h t)
    (hv : ContDiffAt ℂ ∞ v t) :
    delBar (del (fun s => star (u s) * (h s * v s))) t =
      star (deriv u t) * (del h t * v t + h t * deriv v t) +
        star (u t) * (delBar (del h) t * v t + delBar h t * deriv v t) := by
  have hv' := contDiffAt_deriv_complex hv
  have huR := (hu.restrict_scalars ℝ).differentiableAt (by simp)
  have hvR := (hv.restrict_scalars ℝ).differentiableAt (by simp)
  have hv'R := (hv'.restrict_scalars ℝ).differentiableAt (by simp)
  have hhD := hh.differentiableAt (by simp)
  have hh' := (contDiffAt_del hh).differentiableAt (by simp)
  have heq : del (fun s => star (u s) * (h s * v s)) =ᶠ[𝓝 t]
      fun s => star (u s) * (del h s * v s + h s * deriv v s) := by
    filter_upwards [eventually_differentiable hu, eventually_differentiable hh,
      eventually_differentiable hv] with s hs₁ hs₂ hs₃
    exact del_three hs₁ hs₂ hs₃
  have hp₁ : DifferentiableAt ℝ (fun s => del h s * v s) t := hh'.mul hvR
  have hp₂ : DifferentiableAt ℝ (fun s => h s * deriv v s) t := hhD.mul hv'R
  have hp : DifferentiableAt ℝ (fun s => del h s * v s + h s * deriv v s) t := hp₁.add hp₂
  rw [delBar_congr heq, delBar_mul_rule (huR.hasFDerivAt.star.differentiableAt) hp, delBar_star_rule huR,
    del_holo (hu.differentiableAt (by simp)),
    delBar_add_rule hp₁ hp₂,
    delBar_mul_rule hh' hvR, delBar_mul_rule hhD hv'R,
    delBar_holo (hv.differentiableAt (by simp)),
    delBar_holo (hv'.differentiableAt (by simp))]
  simp

private theorem del_sum_rule {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ} {t : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) t) :
    del (fun a => ∑ i ∈ s, f i a) t = ∑ i ∈ s, del (f i) t := by
  rw [del, fderiv_fun_sum hf]
  simp only [ContinuousLinearMap.sum_apply, del, div_eq_mul_inv]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]

private theorem delBar_sum_rule {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ} {t : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) t) :
    delBar (fun a => ∑ i ∈ s, f i a) t = ∑ i ∈ s, delBar (f i) t := by
  rw [delBar, fderiv_fun_sum hf]
  simp only [ContinuousLinearMap.sum_apply, delBar, div_eq_mul_inv]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]

private theorem contDiffAt_sum_rule {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ} {t : ℂ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) t) :
    ContDiffAt ℝ ∞ (fun a => ∑ i ∈ s, f i a) t := by
  simpa only [Finset.sum_apply] using ContDiffAt.sum hf

private theorem mixed_sum_rule {ι : Type*} [Fintype ι] {f : ι → ℂ → ℂ} {t : ℂ}
    (hf : ∀ i, ContDiffAt ℝ ∞ (f i) t) :
    delBar (del (fun a => ∑ i, f i a)) t = ∑ i, delBar (del (f i)) t := by
  have hp : ∀ᶠ a in 𝓝 t, ∀ i, DifferentiableAt ℝ (f i) a := by
    rw [Filter.eventually_all]
    exact fun i => eventually_differentiable (hf i)
  have heq : del (fun a => ∑ i, f i a) =ᶠ[𝓝 t] fun a => ∑ i, del (f i) a := by
    filter_upwards [hp] with a ha
    exact del_sum_rule (fun i _ => ha i)
  rw [delBar_congr heq, delBar_sum_rule]
  exact fun i _ => (contDiffAt_del (hf i)).differentiableAt (by simp)

private theorem deriv_apply_coordinate {n : ℕ} {f : ℂ → Coordinates n} {t : ℂ}
    (hf : DifferentiableAt ℂ f t) (i : Fin n) :
    deriv (fun a => f a i) t = deriv f t i := by
  have h := (ContinuousLinearMap.proj (R := ℂ) i).hasFDerivAt.comp t hf.hasFDerivAt
  exact h.hasDerivAt.deriv

private theorem contDiffAt_apply_coordinate {n : ℕ} {f : ℂ → Coordinates n} {t : ℂ}
    (hf : ContDiffAt ℂ ∞ f t) (i : Fin n) : ContDiffAt ℂ ∞ (fun a => f a i) t := by
  let p : Coordinates n →L[ℂ] ℂ := ContinuousLinearMap.proj i
  exact p.contDiff.contDiffAt.comp t hf

private theorem delBar_three {u h v : ℂ → ℂ} {t : ℂ}
    (hu : DifferentiableAt ℂ u t) (hh : DifferentiableAt ℝ h t)
    (hv : DifferentiableAt ℂ v t) :
    delBar (fun s => star (u s) * (h s * v s)) t =
      star (deriv u t) * (h t * v t) + star (u t) * (delBar h t * v t) := by
  have huR := hu.restrictScalars ℝ
  have hvR := hv.restrictScalars ℝ
  have hprod : DifferentiableAt ℝ (fun s => h s * v s) t := hh.mul hvR
  rw [delBar_mul_rule (huR.hasFDerivAt.star.differentiableAt) hprod,
    delBar_star_rule huR, del_holo hu, delBar_mul_rule hh hvR, delBar_holo hv,
    mul_zero, add_zero]

private theorem form_pairing_rules {n : ℕ} {H : ℂ → FiberForm n}
    {u v : ℂ → Coordinates n} {t : ℂ}
    (hH : ∀ a b, ContDiffAt ℝ ∞ (fun s => H s a b) t)
    (hu : ContDiffAt ℂ ∞ u t) (hv : ContDiffAt ℂ ∞ v t) :
    (del (fun s => H s (u s) (v s)) t =
        del (fun s => H s (u t) (v t)) t + H t (u t) (deriv v t)) ∧
    (delBar (fun s => H s (u s) (v s)) t =
        H t (deriv u t) (v t) + delBar (fun s => H s (u t) (v t)) t) ∧
    (delBar (del (fun s => H s (u s) (v s))) t =
      delBar (del (fun s => H s (u t) (v t))) t +
        del (fun s => H s (deriv u t) (v t)) t +
        delBar (fun s => H s (u t) (deriv v t)) t +
        H t (deriv u t) (deriv v t)) := by
  classical
  let K := fun (i j : Fin n) s => H s (basisVector i) (basisVector j)
  let T := fun (U V : ℂ → Coordinates n) (i j : Fin n) (s : ℂ) =>
    star (U s i) * (K i j s * V s j)
  have hK (i j : Fin n) : ContDiffAt ℝ ∞ (K i j) t := hH _ _
  have TEq (U V : ℂ → Coordinates n) :
      (fun s => H s (U s) (V s)) = fun s => ∑ i, ∑ j, T U V i j s :=
    funext (fun s => form_matrix_sum (H s) (U s) (V s))
  have hT (U V : ℂ → Coordinates n) (hU : ContDiffAt ℂ ∞ U t)
      (hV : ContDiffAt ℂ ∞ V t) (i j : Fin n) : ContDiffAt ℝ ∞ (T U V i j) t :=
    (contDiffAt_conj_complex ((contDiffAt_apply_coordinate hU i).restrict_scalars ℝ)).mul
      ((hK i j).mul ((contDiffAt_apply_coordinate hV j).restrict_scalars ℝ))
  have sT {U V : ℂ → Coordinates n} (hU : ContDiffAt ℂ ∞ U t)
      (hV : ContDiffAt ℂ ∞ V t) (i : Fin n) :
      ContDiffAt ℝ ∞ (fun s => ∑ j, T U V i j s) t :=
    contDiffAt_sum_rule (fun j _ => hT U V hU hV i j)
  have D (U V : ℂ → Coordinates n) (hU : ContDiffAt ℂ ∞ U t)
      (hV : ContDiffAt ℂ ∞ V t) :
      del (fun s => H s (U s) (V s)) t = ∑ i, ∑ j,
        star (U t i) * (del (K i j) t * V t j + K i j t * deriv V t j) := by
    rw [TEq, del_sum_rule (fun i _ => (sT hU hV i).differentiableAt (by simp))]
    apply Finset.sum_congr rfl
    intro i _
    rw [del_sum_rule (fun j _ => (hT U V hU hV i j).differentiableAt (by simp))]
    apply Finset.sum_congr rfl
    intro j _
    have hVi := (contDiffAt_apply_coordinate hV j).differentiableAt (by simp)
    rw [← deriv_apply_coordinate (hV.differentiableAt (by simp)) j]
    exact del_three ((contDiffAt_apply_coordinate hU i).differentiableAt (by simp))
      ((hK i j).differentiableAt (by simp)) hVi
  have Dbar (U V : ℂ → Coordinates n) (hU : ContDiffAt ℂ ∞ U t)
      (hV : ContDiffAt ℂ ∞ V t) :
      delBar (fun s => H s (U s) (V s)) t = ∑ i, ∑ j,
        (star (deriv U t i) * (K i j t * V t j) +
          star (U t i) * (delBar (K i j) t * V t j)) := by
    rw [TEq, delBar_sum_rule (fun i _ => (sT hU hV i).differentiableAt (by simp))]
    apply Finset.sum_congr rfl
    intro i _
    rw [delBar_sum_rule (fun j _ => (hT U V hU hV i j).differentiableAt (by simp))]
    apply Finset.sum_congr rfl
    intro j _
    rw [← deriv_apply_coordinate (hU.differentiableAt (by simp)) i]
    exact delBar_three ((contDiffAt_apply_coordinate hU i).differentiableAt (by simp))
      ((hK i j).differentiableAt (by simp))
      ((contDiffAt_apply_coordinate hV j).differentiableAt (by simp))
  have DD (U V : ℂ → Coordinates n) (hU : ContDiffAt ℂ ∞ U t)
      (hV : ContDiffAt ℂ ∞ V t) :
      delBar (del (fun s => H s (U s) (V s))) t = ∑ i, ∑ j,
        (star (deriv U t i) * (del (K i j) t * V t j + K i j t * deriv V t j) +
          star (U t i) * (delBar (del (K i j)) t * V t j +
            delBar (K i j) t * deriv V t j)) := by
    rw [TEq, mixed_sum_rule (sT hU hV)]
    apply Finset.sum_congr rfl
    intro i _
    rw [mixed_sum_rule (hT U V hU hV i)]
    apply Finset.sum_congr rfl
    intro j _
    rw [← deriv_apply_coordinate (hU.differentiableAt (by simp)) i,
      ← deriv_apply_coordinate (hV.differentiableAt (by simp)) j]
    exact mixed_three (contDiffAt_apply_coordinate hU i) (hK i j)
      (contDiffAt_apply_coordinate hV j)
  constructor
  · rw [D u v hu hv, D (fun _ => u t) (fun _ => v t) contDiffAt_const contDiffAt_const,
      form_matrix_sum (H t) (u t) (deriv v t)]
    simp [K, mul_add, Finset.sum_add_distrib]
  constructor
  · rw [Dbar u v hu hv, Dbar (fun _ => u t) (fun _ => v t) contDiffAt_const contDiffAt_const,
      form_matrix_sum (H t) (deriv u t) (v t)]
    simp [K, Finset.sum_add_distrib]
  · rw [DD u v hu hv, DD (fun _ => u t) (fun _ => v t) contDiffAt_const contDiffAt_const,
      D (fun _ => deriv u t) (fun _ => v t) contDiffAt_const contDiffAt_const,
      Dbar (fun _ => u t) (fun _ => deriv v t) contDiffAt_const contDiffAt_const,
      form_matrix_sum (H t) (deriv u t) (deriv v t)]
    simp only [deriv_const, Pi.zero_apply, mul_zero, add_zero, star_zero, zero_mul, zero_add,
      mul_add, Finset.sum_add_distrib, K]
    abel

private theorem del_chain_rule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {f : ℂ → E} {h : E → ℂ} {t : ℂ}
    (hf : DifferentiableAt ℂ f t) (hh : DifferentiableAt ℝ h (f t)) :
    del (h ∘ f) t =
      (fderiv ℝ h (f t) (deriv f t) -
        Complex.I * fderiv ℝ h (f t) (Complex.I • deriv f t)) / 2 := by
  rw [del, (hh.hasFDerivAt.comp t (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).fderiv]
  simp

private theorem delBar_chain_rule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {f : ℂ → E} {h : E → ℂ} {t : ℂ}
    (hf : DifferentiableAt ℂ f t) (hh : DifferentiableAt ℝ h (f t)) :
    delBar (h ∘ f) t =
      (fderiv ℝ h (f t) (deriv f t) +
        Complex.I * fderiv ℝ h (f t) (Complex.I • deriv f t)) / 2 := by
  rw [delBar, (hh.hasFDerivAt.comp t (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).fderiv]
  simp

private theorem hasDerivAt_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (z v : E) (t : ℂ) : HasDerivAt (fun a : ℂ => z + a • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add z

private theorem mixed_chain_step {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {L : E → E →L[ℝ] ℂ} {f g : ℂ → E} {t : ℂ} {p q : E}
    {A : E →L[ℝ] E →L[ℝ] ℂ}
    (hL : HasFDerivAt L A (f t))
    (hf : HasDerivAt f p t) (hg : HasDerivAt g q t) :
    delBar (fun s => (L (f s) (g s) -
      Complex.I * L (f s) (Complex.I • g s)) / 2) t =
      (A p (g t) - Complex.I * A p (Complex.I • g t) +
        Complex.I * (A (Complex.I • p) (g t) -
          Complex.I * A (Complex.I • p) (Complex.I • g t))) / 4 := by
  have hLf := hL.comp t (hf.hasFDerivAt.restrictScalars ℝ)
  have h₁ := hLf.clm_apply (hg.hasFDerivAt.restrictScalars ℝ)
  have h₂ := hLf.clm_apply ((hg.const_smul Complex.I).hasFDerivAt.restrictScalars ℝ)
  have hd := (h₁.sub (h₂.const_smul Complex.I)).const_smul (2 : ℂ)⁻¹
  have heq : (fun s => (L (f s) (g s) - Complex.I * L (f s) (Complex.I • g s)) / 2) =
      (fun s => (2 : ℂ)⁻¹ • ((L ∘ f) s (g s) - Complex.I • (L ∘ f) s (Complex.I • g s))) := by
    funext s
    simp [div_eq_mul_inv, mul_comm]
  change HasFDerivAt (fun s => (2 : ℂ)⁻¹ •
    ((L ∘ f) s (g s) - Complex.I • (L ∘ f) s (Complex.I • g s))) _ t at hd
  rw [heq, delBar, hd.fderiv]
  simp [smul_eq_mul, smul_smul, Complex.I_mul_I]
  linear_combination (L (f t) q / 4) * Complex.I_mul_I

private theorem mixed_chain_rule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {f : ℂ → E} {h : E → ℂ} {t : ℂ}
    (hf : ContDiffAt ℂ ∞ f t) (hh : ContDiffAt ℝ ∞ h (f t)) :
    delBar (del (h ∘ f)) t =
      delBar (del (fun s : ℂ => h (f t + s • deriv f t))) 0 := by
  let L := fderiv ℝ h
  let v := deriv f t
  let F := fun s : ℂ => f t + s • v
  have hfD := hf.differentiableAt (by simp)
  have hhD : ∀ᶠ x in 𝓝 (f t), DifferentiableAt ℝ h x := eventually_differentiable hh
  have hL : DifferentiableAt ℝ L (f t) :=
    (hh.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have df : ∀ᶠ s in 𝓝 t, DifferentiableAt ℂ f s := eventually_differentiable hf
  have df' : DifferentiableAt ℂ (deriv f) t :=
    (contDiffAt_deriv_complex hf).differentiableAt (by simp)
  have hF : ∀ s, HasDerivAt F v s := hasDerivAt_affine (f t) v
  have hF0 : F 0 = f t := by simp [F]
  have hFF : Tendsto F (𝓝 0) (𝓝 (f t)) := by
    rw [← hF0]
    exact (hF 0).continuousAt
  have e₁ : del (h ∘ f) =ᶠ[𝓝 t] fun s =>
      (L (f s) (deriv f s) - Complex.I * L (f s) (Complex.I • deriv f s)) / 2 := by
    filter_upwards [df, hf.continuousAt.eventually hhD] with s hs hs'
    exact del_chain_rule hs hs'
  have e₂ : del (h ∘ F) =ᶠ[𝓝 0] fun s =>
      (L (F s) v - Complex.I * L (F s) (Complex.I • v)) / 2 := by
    filter_upwards [hFF.eventually hhD] with s hs
    rw [del_chain_rule (hF s).differentiableAt hs, (hF s).deriv]
  rw [delBar_congr e₁, show (fun s : ℂ => h (f t + s • deriv f t)) = h ∘ F from rfl,
    delBar_congr e₂]
  rw [mixed_chain_step hL.hasFDerivAt hfD.hasDerivAt df'.hasDerivAt,
    mixed_chain_step (by simpa only [hF0] using hL.hasFDerivAt) (hF 0) (hasDerivAt_const 0 v)]

private theorem del_along_tangent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {f : ℂ → E} {h : E → ℂ} {t : ℂ}
    (hf : DifferentiableAt ℂ f t) (hh : DifferentiableAt ℝ h (f t)) :
    del (h ∘ f) t = del (fun s : ℂ => h (f t + s • deriv f t)) 0 := by
  let P := fun s : ℂ => f t + s • deriv f t
  have hP : HasDerivAt P (deriv f t) 0 := hasDerivAt_affine _ _ _
  have hP0 : P 0 = f t := by simp [P]
  change del (h ∘ f) t = del (h ∘ P) 0
  have hhP : DifferentiableAt ℝ h (P 0) := by simpa only [hP0] using hh
  rw [del_chain_rule hf hh, del_chain_rule hP.differentiableAt hhP, hP.deriv, hP0]

private theorem del_fixed_first_basis {n : ℕ} {H : ℂ → FiberForm n} {t : ℂ}
    (hH : ∀ u v, ContDiffAt ℝ ∞ (fun s => H s u v) t) (u v : Coordinates n) :
    del (fun s => H s u v) t =
      ∑ i, star (u i) * del (fun s => H s (basisVector i) v) t := by
  classical
  have heq : (fun s => H s u v) = fun s =>
      ∑ i, star (u i) * H s (basisVector i) v := by
    funext s
    conv_lhs => rw [← sum_basisVector u]
    simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, Complex.star_def]
  have hterm (i : Fin n) :
      DifferentiableAt ℝ (fun s => star (u i) * H s (basisVector i) v) t :=
    (differentiableAt_const _).mul ((hH _ _).differentiableAt (by simp))
  rw [heq, del_sum_rule (fun i _ => hterm i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [del_mul_rule (differentiableAt_const _) ((hH _ _).differentiableAt (by simp))]
  simp [del]

set_option maxHeartbeats 1000000 in
private theorem disk_pullback_curvature {n : ℕ} (h : Coordinates n → FiberForm n)
    (F : ℂ → Coordinates n) (t : ℂ)
    (hF : ContDiffAt ℂ ∞ F t)
    (hsmooth : ∀ u v, ContDiffAt ℝ ∞ (fun x => h x u v) (F t))
    (hHerm : ∀ᶠ x in 𝓝 (F t), ∀ u v, star (h x u v) = h x v u)
    (hpos : ∀ v, v ≠ 0 → 0 < (h (F t) v v).re) :
    let z := F t
    let v := deriv F t
    let H : Matrix (Fin n) (Fin n) ℂ := fun i j => h z (basisVector i) (basisVector j)
    let b := fun i => del (fun s => h (z + s • v) (basisVector i) v) 0
    let w := Matrix.mulVec H⁻¹ b
    let m := delBar (del (fun s => h (z + s • v) v v)) 0
    let e := fun s => h (F s) (deriv F s) (deriv F s)
    ‖del e t‖ ^ 2 ≤ (e t).re * ((delBar (del e) t - m).re + (h z w w).re) := by
  classical
  dsimp only
  let z := F t
  let v := deriv F t
  let a := deriv (deriv F) t
  let P := fun s : ℂ => z + s • v
  let H : Matrix (Fin n) (Fin n) ℂ := fun i j => h z (basisVector i) (basisVector j)
  let b : Coordinates n := fun i => del (fun s => h (P s) (basisVector i) v) 0
  let w := Matrix.mulVec H⁻¹ b
  let m := delBar (del (fun s => h (P s) v v)) 0
  let e := fun s => h (F s) (deriv F s) (deriv F s)
  change ‖del e t‖ ^ 2 ≤ (e t).re * ((delBar (del e) t - m).re + (h z w w).re)
  have hP0 : P 0 = z := by simp [P]
  have hP : ContDiffAt ℂ ∞ P 0 := by
    change ContDiffAt ℂ ∞ (fun s : ℂ => z + s • v) 0
    fun_prop
  have hSmoothP (u v : Coordinates n) : ContDiffAt ℝ ∞ (fun s => h (P s) u v) 0 := by
    have hh : ContDiffAt ℝ ∞ (fun x => h x u v) (P 0) := by
      simpa only [hP0] using hsmooth u v
    exact hh.comp 0 (hP.restrict_scalars ℝ)
  have hSmoothF (u v : Coordinates n) : ContDiffAt ℝ ∞ (fun s => h (F s) u v) t :=
    (hsmooth u v).comp t (hF.restrict_scalars ℝ)
  have hD := contDiffAt_deriv_complex hF
  have hw (i : Fin n) : h z (basisVector i) w = b i := gram_solve (h z) hpos b i
  have hΓ (u : Coordinates n) : del (fun s => h (P s) u v) 0 = h z u w := by
    rw [del_fixed_first_basis hSmoothP u v]
    conv_rhs => rw [← sum_basisVector u]
    simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    change star (u i) * b i = (starRingEnd ℂ) (u i) * (h z (basisVector i) w)
    rw [hw]
    rfl
  have hΓF (u : Coordinates n) : del (fun s => h (F s) u v) t = h z u w := by
    calc
      _ = del (fun s => h (P s) u v) 0 :=
        del_along_tangent (hF.differentiableAt (by simp))
          ((hsmooth u v).differentiableAt (by simp))
      _ = _ := hΓ u
  have hcross : delBar (fun s => h (F s) v a) t = h z w a := by
    have heq : (fun s => h (F s) v a) =ᶠ[𝓝 t] fun s => star (h (F s) a v) :=
      (hF.continuousAt.eventually hHerm).mono (fun s hs => (hs a v).symm)
    rw [delBar_congr heq, delBar_star_rule ((hSmoothF a v).differentiableAt (by simp)),
      hΓF, hHerm.self_of_nhds]
  obtain ⟨hpair, _, hpair₂⟩ := form_pairing_rules hSmoothF hD hD
  have hfirst : del e t = h z v (w + a) := by
    change del e t = del (fun s => h (F s) v v) t + h z v a at hpair
    rw [hpair, hΓF, map_add]
  have hsecond : delBar (del e) t = m + h z a w + h z w a + h z a a := by
    change delBar (del e) t = delBar (del (fun s => h (F s) v v)) t +
      del (fun s => h (F s) a v) t + delBar (fun s => h (F s) v a) t + h z a a at hpair₂
    have hm : delBar (del (fun s => h (F s) v v)) t = m :=
      mixed_chain_rule (E := Coordinates n) (f := F) (h := fun x => h x v v)
        (t := t) hF (hsmooth v v)
    rw [hpair₂, hm, hΓF a, hcross]
  have hcalc : (h z (w + a) (w + a)).re =
      (delBar (del e) t - m).re + (h z w w).re := by
    rw [hsecond]
    simp only [map_add, LinearMap.add_apply, Complex.add_re, Complex.sub_re]
    ring
  rw [hfirst, ← hcalc]
  exact form_cauchy_schwarz (h z) hHerm.self_of_nhds hpos v (w + a)


private theorem disk_norm_lt_one {a : ℂ} (ha : a ∈ unitDisk) : ‖a‖ < 1 := by
  simpa [unitDisk, Metric.mem_ball, dist_zero_right] using ha

private theorem disk_ratio_lt_one {a b : ℂ} (ha : a ∈ unitDisk) (hb : b ∈ unitDisk) :
    ‖(a - b) / (1 - star a * b)‖ < 1 := by
  have ha' := disk_norm_lt_one ha
  have hb' := disk_norm_lt_one hb
  have hsq : ‖a - b‖ ^ 2 + (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) =
      ‖1 - star a * b‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im,
      Complex.mul_re, Complex.mul_im]
    ring
  have ha₂ : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hb₂ : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have hlt : ‖a - b‖ < ‖1 - star a * b‖ := by
    by_contra! h
    exact (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) h 2))
      (by linarith [mul_pos ha₂ hb₂])
  rw [norm_div, div_lt_one (lt_of_le_of_lt (norm_nonneg _) hlt)]
  exact hlt

private theorem disk_ratio_le_twice_poincare {a b : ℂ}
    (ha : a ∈ unitDisk) (hb : b ∈ unitDisk) :
    ‖(a - b) / (1 - star a * b)‖ ≤ 2 * poincareDistance a b := by
  let r := ‖(a - b) / (1 - star a * b)‖
  have hr₀ : 0 ≤ r := norm_nonneg _
  have hr₁ : r < 1 := disk_ratio_lt_one ha hb
  have hrp : 0 < 1 + r := by linarith
  have hrm : 0 < 1 - r := by linarith
  have hlogp : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
  have hlogm := Real.log_le_sub_one_of_pos hrm
  change r ≤ 2 * (Real.log ((1 + r) / (1 - r)) / 2)
  rw [Real.log_div hrp.ne' hrm.ne']
  linarith

private theorem diskChain_bound_of_real_potential {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    (φ : M → ℝ) (C : ℝ)
    (hφ : ∀ (f : ℂ → M) (a b : ℂ), a ∈ unitDisk → b ∈ unitDisk →
      ContMDiffOn (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) ∞ f unitDisk →
        |φ (f a) - φ (f b)| ≤ C * poincareDistance a b)
    {x y : M} {length : ℝ} (h : DiskChain n M x y length) :
    |φ x - φ y| ≤ C * length := by
  induction h with
  | nil => simp
  | cons f a b ha hb hf tail ih =>
    rw [mul_add]
    exact (abs_sub_le (φ (f a)) (φ (f b)) _).trans (add_le_add (hφ f a b ha hb hf) ih)

private theorem disk_den_norm_bound (a b : ℂ) (ha : ‖a‖ < 1) :
    ‖1 - star a * b‖ ≤ 1 - ‖a‖ ^ 2 + ‖a‖ * ‖a - b‖ := by
  have ha₂ : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h₁ : ‖1 - star a * a‖ = 1 - ‖a‖ ^ 2 := by
    rw [mul_comm (star a) a, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ha₂]
  calc
    ‖1 - star a * b‖ = ‖(1 - star a * a) + star a * (a - b)‖ := by ring_nf
    _ ≤ ‖1 - star a * a‖ + ‖star a * (a - b)‖ := norm_add_le _ _
    _ = _ := by rw [h₁, norm_mul, norm_star]

private theorem disk_den_norm_symm (a b : ℂ) :
    ‖1 - star b * a‖ = ‖1 - star a * b‖ := by
  rw [← norm_star (1 - star b * a)]
  simp [star_sub, star_mul, mul_comm]

private theorem disk_small_chord_bound {a b : ℂ}
    (ha : a ∈ unitDisk) (hb : b ∈ unitDisk)
    (hr : ‖(a - b) / (1 - star a * b)‖ < 1 / 2) :
    ‖a - b‖ ≤ 4 * ‖(a - b) / (1 - star a * b)‖ * (1 - max ‖a‖ ‖b‖) := by
  let r := ‖(a - b) / (1 - star a * b)‖
  let m := max ‖a‖ ‖b‖
  let d := ‖a - b‖
  have ha' := disk_norm_lt_one ha
  have hb' := disk_norm_lt_one hb
  have hm₀ : 0 ≤ m := (norm_nonneg a).trans (le_max_left _ _)
  have hm : m < 1 := max_lt ha' hb'
  have hr₀ : 0 ≤ r := norm_nonneg _
  have hd₀ : 0 ≤ d := norm_nonneg _
  have hdne : ‖1 - star a * b‖ ≠ 0 := by
    intro he
    have h := disk_ratio_lt_one ha hb
    have h' : ‖star a * b‖ = 1 := by
      have e := sub_eq_zero.mp (norm_eq_zero.mp he)
      calc
        ‖star a * b‖ = ‖(1 : ℂ)‖ := congrArg norm e.symm
        _ = 1 := norm_one
    rw [norm_mul, norm_star] at h'
    have he' := mul_le_mul_of_nonneg_left hb'.le (norm_nonneg a)
    linarith
  have hh : ‖1 - star a * b‖ ≤ 1 - m ^ 2 + m * d := by
    rcases le_total ‖a‖ ‖b‖ with h | h
    · rw [← disk_den_norm_symm a b]
      simpa only [m, d, max_eq_right h, norm_sub_rev b a] using disk_den_norm_bound b a hb'
    · simpa [m, d, max_eq_left h] using disk_den_norm_bound a b ha'
  have hEq : r * ‖1 - star a * b‖ = d := by
    dsimp [r, d]
    rw [norm_div]
    exact div_mul_cancel₀ _ (show ‖1 - (starRingEnd ℂ) a * b‖ ≠ 0 from hdne)
  have h₁ : d ≤ r * (1 - m ^ 2 + m * d) :=
    hEq.symm.le.trans (mul_le_mul_of_nonneg_left hh hr₀)
  have h₂ : r * m * d ≤ d / 2 := by
    have hm' := mul_le_mul_of_nonneg_left hm.le hr₀
    have hhalf : r * m ≤ 1 / 2 := by linarith
    linarith [mul_le_mul_of_nonneg_right hhalf hd₀]
  have h₃ : r * (1 - m ^ 2) ≤ 2 * r * (1 - m) := by
    have hm' : 1 - m ^ 2 ≤ 2 * (1 - m) := by nlinarith [sq_nonneg (1 - m)]
    nlinarith [mul_le_mul_of_nonneg_left hm' hr₀]
  change d ≤ 4 * r * (1 - m)
  nlinarith


private theorem real_disk_distance_bound {u : ℂ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ∀ z ∈ unitDisk, DifferentiableAt ℝ u z)
    (hfd : ∀ z ∈ unitDisk, ‖fderiv ℝ u z‖ ≤ A / (1 - ‖z‖))
    (hval : ∀ z ∈ unitDisk, |u z| ≤ B)
    {a b : ℂ} (ha : a ∈ unitDisk) (hb : b ∈ unitDisk) :
    |u a - u b| ≤ 8 * (A + B) * poincareDistance a b := by
  let r := ‖(a - b) / (1 - star a * b)‖
  let m := max ‖a‖ ‖b‖
  have hm : m < 1 := max_lt (disk_norm_lt_one ha) (disk_norm_lt_one hb)
  have hm₀ : 0 < 1 - m := sub_pos.mpr hm
  have hrd : r ≤ 2 * poincareDistance a b := disk_ratio_le_twice_poincare ha hb
  have hd₀ : 0 ≤ poincareDistance a b := by
    have hr₀ : 0 ≤ r := norm_nonneg _
    linarith
  by_cases hr : r < 1 / 2
  · have hin {x : ℂ} (hx : x ∈ Metric.closedBall 0 m) : x ∈ unitDisk := by
      have hx' : ‖x‖ ≤ m := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      simpa [unitDisk, Metric.mem_ball, dist_zero_right] using hx'.trans_lt hm
    have hh {x : ℂ} (hx : x ∈ Metric.closedBall 0 m) : ‖fderiv ℝ u x‖ ≤ A / (1 - m) := by
      have hx' : ‖x‖ ≤ m := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      exact (hfd x (hin hx)).trans (div_le_div_of_nonneg_left hA hm₀ (by linarith))
    have hb' : b ∈ Metric.closedBall 0 m := by
      simpa [Metric.mem_closedBall, dist_zero_right, m] using le_max_right ‖a‖ ‖b‖
    have ha' : a ∈ Metric.closedBall 0 m := by
      simpa [Metric.mem_closedBall, dist_zero_right, m] using le_max_left ‖a‖ ‖b‖
    have hdist := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => hu x (hin hx)) (fun x hx => hh hx) (convex_closedBall 0 m) hb' ha'
    rw [Real.norm_eq_abs] at hdist
    have hc := disk_small_chord_bound ha hb hr
    calc
      |u a - u b| ≤ (A / (1 - m)) * ‖a - b‖ := hdist
      _ ≤ (A / (1 - m)) * (4 * r * (1 - m)) :=
        mul_le_mul_of_nonneg_left hc (div_nonneg hA hm₀.le)
      _ = (4 * A) * r := by field_simp
      _ ≤ (4 * A) * (2 * poincareDistance a b) :=
        mul_le_mul_of_nonneg_left hrd (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hB hd₀]
  · have hr' : 1 / 2 ≤ r := le_of_not_gt hr
    have hd : 1 / 4 ≤ poincareDistance a b := by linarith
    calc
      |u a - u b| ≤ |u a| + |u b| := abs_sub _ _
      _ ≤ 2 * B := by linarith [hval a ha, hval b hb]
      _ ≤ _ := by nlinarith [mul_nonneg hA hd₀, mul_nonneg hB (sub_nonneg.mpr hd)]

private noncomputable def metric_in_chart {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    (g : HermitianMetric n M) (x : M) (z : Coordinates n) : FiberForm n :=
  let inv := (chartAt (Coordinates n) x).symm
  let d : Coordinates n →L[ℂ] Coordinates n := mfderiv (𝓘(ℂ, Coordinates n)) (𝓘(ℂ, Coordinates n)) inv z
  { toFun := fun u => (g.form (inv z) (d u)).comp d.toLinearMap
    map_add' := fun u v => by
      apply LinearMap.ext
      intro a
      change g.form (inv z) (d (u + v)) (d a) =
        g.form (inv z) (d u) (d a) + g.form (inv z) (d v) (d a)
      rw [d.map_add]
      exact congrArg (fun L : Coordinates n →ₗ[ℂ] ℂ => L (d a))
        ((g.form (inv z)).map_add (d u) (d v))
    map_smul' := fun c u => by
      apply LinearMap.ext
      intro a
      change g.form (inv z) (d (c • u)) (d a) = (starRingEnd ℂ) c • g.form (inv z) (d u) (d a)
      rw [d.map_smul]
      exact congrArg (fun L : Coordinates n →ₗ[ℂ] ℂ => L (d a))
        ((g.form (inv z)).map_smulₛₗ c (d u)) }

private theorem metric_in_chart_pos {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
    (g : HermitianMetric n M) (x : M) {z : Coordinates n}
    (hz : z ∈ (chartAt (Coordinates n) x).target)
    {v : Coordinates n} (hv : v ≠ 0) :
    0 < (metric_in_chart g x z v v).re := by
  let I := 𝓘(ℂ, Coordinates n)
  let inv := (chartAt (Coordinates n) x).symm
  have htarget : z ∈ (extChartAt I x).target := by
    simpa [I, extChartAt_target, ModelWithCorners.range_eq_univ] using hz
  have hinv : (↑(extChartAt I x).symm : Coordinates n → M) = inv := rfl
  have hinvertible := isInvertible_mfderivWithin_extChartAt_symm htarget
  rw [hinv, ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hinvertible
  change 0 < (g.form (inv z) (mfderiv I I inv z v) (mfderiv I I inv z v)).re
  exact g.positive _ _ (fun heq => hv (hinvertible.injective (heq.trans (map_zero _).symm)))

private theorem coordinate_disk_mixed_pos {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
    (g : HermitianMetric n M) (x : M) (F : ℂ → Coordinates n) (t : ℂ)
    (hF : ContDiffAt ℂ ∞ F t) (hz : F t = chartAt (Coordinates n) x x)
    (hv : deriv F t ≠ 0) (hneg : holomorphicSectionalCurvature g x (deriv F t) < 0) :
    0 < (delBar (del (fun s => coordinateForm g.form x (F s) (deriv F s) (deriv F s))) t).re := by
  let h := metric_in_chart g x
  let z := F t
  let v := deriv F t
  let H : Matrix (Fin n) (Fin n) ℂ := fun i j => h z (basisVector i) (basisVector j)
  let b : Coordinates n := fun i => del (fun s => h (z + s • v) (basisVector i) v) 0
  let w := Matrix.mulVec H⁻¹ b
  let m := delBar (del (fun s => h (z + s • v) v v)) 0
  let e := fun s => h (F s) (deriv F s) (deriv F s)
  have ht : F t ∈ (chartAt (Coordinates n) x).target := by
    rw [hz]
    exact (chartAt (Coordinates n) x).map_source (mem_chart_source _ x)
  have hsmooth (u v : Coordinates n) : ContDiffAt ℝ ∞ (fun a => h a u v) (F t) :=
    (g.smooth x u v).contDiffAt ((chartAt (Coordinates n) x).open_target.mem_nhds ht)
  have hHerm : ∀ᶠ a in 𝓝 (F t), ∀ u v, star (h a u v) = h a v u :=
    Eventually.of_forall (fun a u v => g.hermitian _ _ _)
  have hp (u : Coordinates n) (hu : u ≠ 0) : 0 < (h (F t) u u).re :=
    metric_in_chart_pos g x ht hu
  have hineq : ‖del e t‖ ^ 2 ≤ (e t).re * ((delBar (del e) t - m).re + (h z w w).re) :=
    disk_pullback_curvature h F t hF hsmooth hHerm hp
  have he : 0 < (e t).re := hp v hv
  have hK : ((h z w w).re - m.re) / (e t).re ^ 2 < 0 := by
    dsimp only [holomorphicSectionalCurvature] at hneg
    rw [← hz] at hneg
    exact hneg
  have hnum : (h z w w).re - m.re < 0 := by
    have hden := sq_pos_of_pos he
    have hn := mul_neg_of_neg_of_pos hK hden
    rwa [div_mul_cancel₀ _ hden.ne'] at hn
  change 0 < (delBar (del e) t).re
  by_contra! hbad
  have hsum : (delBar (del e) t - m).re + (h z w w).re < 0 := by
    rw [Complex.sub_re]
    linarith
  exact (not_lt_of_ge ((sq_nonneg ‖del e t‖).trans hineq)) (mul_neg_of_pos_of_neg he hsum)

section ChartEnergy

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]

private noncomputable def diskEnergy (g : HermitianMetric n M) (f : ℂ → M) (t : ℂ) : ℂ :=
  g.form (f t) (mfderiv (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) f t (1 : ℂ))
    (mfderiv (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) f t (1 : ℂ))

private theorem chart_comp_contDiffAt {f : ℂ → M} {t : ℂ} (x : M)
    (hf : ContMDiffAt (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) ∞ f t)
    (ht : f t ∈ (chartAt (Coordinates n) x).source) :
    ContDiffAt ℂ ∞ (chartAt (Coordinates n) x ∘ f) t := by
  let I := 𝓘(ℂ, Coordinates n)
  have hchart : ContMDiffAt I I ∞ (chartAt (Coordinates n) x) (f t) := by
    exact contMDiffAt_extChartAt' (I := I) ht
  exact (hchart.comp t hf).contDiffAt

private theorem inverse_chart_contMDiffAt (x : M) {z : Coordinates n}
    (hz : z ∈ (chartAt (Coordinates n) x).target) :
    ContMDiffAt (𝓘(ℂ, Coordinates n)) (𝓘(ℂ, Coordinates n)) ∞
      (chartAt (Coordinates n) x).symm z := by
  let I := 𝓘(ℂ, Coordinates n)
  apply (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).contMDiffAt
  simpa [I, extChartAt_target, ModelWithCorners.range_eq_univ] using
    (chartAt (Coordinates n) x).open_target.mem_nhds hz

private theorem diskEnergy_chart_eventually (g : HermitianMetric n M) {f : ℂ → M}
    {t : ℂ} (x : M) (hf : ContMDiffAt (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) ∞ f t)
    (ht : f t ∈ (chartAt (Coordinates n) x).source) :
    diskEnergy g f =ᶠ[𝓝 t] fun s => metric_in_chart g x
      (chartAt (Coordinates n) x (f s))
      (deriv (chartAt (Coordinates n) x ∘ f) s)
      (deriv (chartAt (Coordinates n) x ∘ f) s) := by
  let I := 𝓘(ℂ, Coordinates n)
  let J := 𝓘(ℂ, ℂ)
  let c := chartAt (Coordinates n) x
  let F := c ∘ f
  have he : ∀ᶠ s in 𝓝 t, f s ∈ c.source :=
    hf.continuousAt.eventually (c.open_source.mem_nhds ht)
  have hcomp : c.symm ∘ F =ᶠ[𝓝 t] f := he.mono fun s hs => c.left_inv hs
  have hdiff : ∀ᶠ s in 𝓝 t, DifferentiableAt ℂ F s :=
    eventually_differentiable (chart_comp_contDiffAt x hf ht)
  have hgood : ∀ᶠ s in 𝓝 t, c.symm ∘ F =ᶠ[𝓝 s] f :=
    eventually_eventually_nhds.mpr hcomp
  filter_upwards [he, hdiff, hgood] with s hs hFs hs'
  have hinv : MDifferentiableAt I I c.symm (F s) :=
    (inverse_chart_contMDiffAt x (c.map_source hs)).mdifferentiableAt (by simp)
  have heq : mfderiv J I f s (1 : ℂ) = mfderiv I I c.symm (F s) (deriv F s) := by
    have hd := (hs'.mfderiv_eq (I := J) (I' := I)).symm.trans
      (mfderiv_comp s hinv hFs.mdifferentiableAt)
    change (mfderiv J I f s : ℂ →L[ℂ] Coordinates n) =
      (mfderiv I I c.symm (F s) : Coordinates n →L[ℂ] Coordinates n).comp
        (mfderiv J I F s : ℂ →L[ℂ] Coordinates n) at hd
    have hflat : (mfderiv J I F s : ℂ →L[ℂ] Coordinates n) = fderiv ℂ F s :=
      mfderiv_eq_fderiv
    rw [hflat] at hd
    exact congrArg (fun L : ℂ →L[ℂ] Coordinates n => L 1) hd
  change g.form (f s) (mfderiv J I f s (1 : ℂ)) (mfderiv J I f s (1 : ℂ)) =
    g.form (c.symm (F s)) (mfderiv I I c.symm (F s) (deriv F s))
      (mfderiv I I c.symm (F s) (deriv F s))
  rw [heq, show c.symm (F s) = f s from c.left_inv hs]

private theorem diskEnergy_smooth (g : HermitianMetric n M) {f : ℂ → M} {t : ℂ}
    (hf : ContMDiffAt (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) ∞ f t) :
    ContDiffAt ℝ ∞ (diskEnergy g f) t := by
  let x := f t
  let c := chartAt (Coordinates n) x
  let F := c ∘ f
  have hs : f t ∈ c.source := mem_chart_source _ _
  have hF : ContDiffAt ℂ ∞ F t := chart_comp_contDiffAt x hf hs
  have hz : F t ∈ c.target := c.map_source hs
  have hD : ContDiffAt ℂ ∞ (deriv F) t := contDiffAt_deriv_complex hF
  apply ContDiffAt.congr_of_eventuallyEq _ (diskEnergy_chart_eventually g x hf hs)
  have hm (i j : Fin n) :
      ContDiffAt ℝ ∞ (fun s => metric_in_chart g x (F s) (basisVector i) (basisVector j)) t :=
    ((g.smooth x _ _).contDiffAt (c.open_target.mem_nhds hz)).comp t (hF.restrict_scalars ℝ)
  have he : (fun s => metric_in_chart g x (F s) (deriv F s) (deriv F s)) =
      fun s => ∑ i, ∑ j, star (deriv F s i) *
        (metric_in_chart g x (F s) (basisVector i) (basisVector j) * deriv F s j) :=
    funext fun s => form_matrix_sum _ _ _
  change ContDiffAt ℝ ∞ (fun s => metric_in_chart g x (F s) (deriv F s) (deriv F s)) t
  rw [he]
  apply contDiffAt_sum_rule
  intro i _
  apply contDiffAt_sum_rule
  intro j _
  exact (contDiffAt_conj_complex (((contDiffAt_pi.mp hD) i).restrict_scalars ℝ)).mul
    ((hm i j).mul ((contDiffAt_pi.mp hD) j |>.restrict_scalars ℝ))

private theorem diskEnergy_ofReal_re (g : HermitianMetric n M) (f : ℂ → M) (t : ℂ) :
    ((diskEnergy g f t).re : ℂ) = diskEnergy g f t := by
  apply Complex.ext
  · rfl
  let v := mfderiv (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) f t (1 : ℂ)
  have h := congrArg Complex.im (g.hermitian (f t) v v)
  change -(diskEnergy g f t).im = (diskEnergy g f t).im at h
  simp
  linarith

private theorem diskEnergy_mixed_pos (g : HermitianMetric n M) {f : ℂ → M} {t : ℂ}
    (hf : ContMDiffAt (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) ∞ f t)
    (hp : 0 < (diskEnergy g f t).re)
    (hK : ∀ v : Coordinates n, v ≠ 0 → holomorphicSectionalCurvature g (f t) v < 0) :
    0 < (delBar (del (diskEnergy g f)) t).re := by
  let x := f t
  let c := chartAt (Coordinates n) x
  let F := c ∘ f
  have hs : f t ∈ c.source := mem_chart_source _ _
  have heq := diskEnergy_chart_eventually g x hf hs
  have hv : deriv F t ≠ 0 := by
    intro h
    rw [heq.self_of_nhds] at hp
    change 0 < (metric_in_chart g x (F t) (deriv F t) (deriv F t)).re at hp
    simp [h] at hp
  rw [delBar_congr ((eventually_eventually_nhds.mpr heq).mono fun _ h => del_congr h)]
  exact coordinate_disk_mixed_pos g x F t (chart_comp_contDiffAt x hf hs) rfl hv (hK _ hv)

end ChartEnergy

private theorem mixed_ofReal_trace {u : ℂ → ℝ} {t : ℂ}
    (hu : ContDiffAt ℝ ∞ u t) :
    (delBar (del (fun s => (u s : ℂ))) t).re =
      (fderiv ℝ (fderiv ℝ u) t 1 1 +
        fderiv ℝ (fderiv ℝ u) t Complex.I Complex.I) / 4 := by
  let L := fderiv ℝ u
  let A := fderiv ℝ L t
  have hL : DifferentiableAt ℝ L t :=
    (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have heq : del (fun s => (u s : ℂ)) =ᶠ[𝓝 t] fun s =>
      (↑(L s 1) - Complex.I * ↑(L s Complex.I)) / 2 := by
    filter_upwards [eventually_differentiable hu] with s hs
    have hc := Complex.ofRealCLM.hasFDerivAt.comp s hs.hasFDerivAt
    change HasFDerivAt (fun s => (u s : ℂ)) _ s at hc
    rw [del, hc.fderiv]
    rfl
  have hL' : HasFDerivAt L A t := hL.hasFDerivAt
  have h₁ := hL'.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (1 : ℂ) t)
  have h₂ := hL'.clm_apply (hasFDerivAt_const (𝕜 := ℝ) Complex.I t)
  have h₁c := Complex.ofRealCLM.hasFDerivAt.comp t h₁
  have h₂c := Complex.ofRealCLM.hasFDerivAt.comp t h₂
  change HasFDerivAt (fun s => (L s 1 : ℂ)) _ t at h₁c
  change HasFDerivAt (fun s => (L s Complex.I : ℂ)) _ t at h₂c
  have hd := (h₁c.sub (h₂c.const_smul Complex.I)).const_smul (2 : ℂ)⁻¹
  have hd' : HasFDerivAt (𝕜 := ℝ) (fun s => (↑(L s 1) - Complex.I * ↑(L s Complex.I)) / 2)
      ((2 : ℂ)⁻¹ • (Complex.ofRealCLM.comp (L t ∘SL (0 : ℂ →L[ℝ] ℂ) + A.flip 1) -
        Complex.I • Complex.ofRealCLM.comp (L t ∘SL (0 : ℂ →L[ℝ] ℂ) + A.flip Complex.I))) t := by
    have he (s : ℂ) : (↑(L s 1) - Complex.I * ↑(L s Complex.I)) / 2 =
        (2 : ℂ)⁻¹ * (↑(L s 1) - Complex.I * ↑(L s Complex.I)) := by
      rw [div_eq_mul_inv, mul_comm]
    simp only [he]
    exact hd
  rw [delBar_congr heq, delBar, hd'.fderiv]
  norm_num [smul_eq_mul, div_eq_mul_inv, Complex.mul_re, Complex.mul_im] <;> ring

private theorem contDiffAt_deriv_real {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (deriv f) x := by
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  unfold deriv
  fun_prop

private theorem second_deriv_nonpos_of_local_max {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ ∞ f t) (hm : IsLocalMax f t) :
    deriv (deriv f) t ≤ 0 := by
  by_contra! hp
  have hf₁ := contDiffAt_deriv_real hf
  have hf₂ := contDiffAt_deriv_real hf₁
  have hloc : ∀ᶠ s in 𝓝 t, ContinuousAt f s ∧ ContinuousAt (deriv f) s ∧
      0 < deriv (deriv f) s ∧ f s ≤ f t := by
    filter_upwards [eventually_differentiable hf, eventually_differentiable hf₁,
      hf₂.continuousAt.eventually (Ioi_mem_nhds hp), hm] with s hs₀ hs₁ hs₂ hs₃
    exact ⟨hs₀.continuousAt, hs₁.continuousAt, hs₂, hs₃⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hloc
  have hmono₁ : StrictMonoOn (deriv f) (Metric.ball t ε) := by
    apply strictMonoOn_of_deriv_pos (convex_ball t ε)
    · exact fun s hs => (hball hs).2.1.continuousWithinAt
    · intro s hs
      have hs' : s ∈ Metric.ball t ε := interior_subset hs
      exact (hball hs').2.2.1
  let y := t + ε / 2
  have hy : t < y := by dsimp [y]; linarith
  have hr : Set.Icc t y ⊆ Metric.ball t ε := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    have hsy := hs.2
    dsimp [y] at hsy
    linarith
  have ht : t ∈ Metric.ball t ε := Metric.mem_ball_self hε
  have hy' : y ∈ Set.Icc t y := ⟨hy.le, le_rfl⟩
  have hmono : StrictMonoOn f (Set.Icc t y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc t y)
    · exact fun s hs => (hball (hr hs)).1.continuousWithinAt
    · intro s hs
      have hs' : s ∈ Set.Ioo t y := by simpa only [interior_Icc] using hs
      have hd := hmono₁ ht (hr (interior_subset hs)) hs'.1
      rwa [hm.deriv_eq_zero] at hd
  exact (not_lt_of_ge (hball (hr hy')).2.2.2) (hmono ⟨le_rfl, hy.le⟩ hy' hy)
private noncomputable def diskTrace (u : ℂ → ℝ) (t : ℂ) : ℝ :=
  fderiv ℝ (fderiv ℝ u) t 1 1 + fderiv ℝ (fderiv ℝ u) t Complex.I Complex.I

private theorem line_second_eq {u : ℂ → ℝ} {t : ℂ} (hu : ContDiffAt ℝ ∞ u t) (v : ℂ) :
    deriv (deriv (fun s : ℝ => u (t + s • v))) 0 = fderiv ℝ (fderiv ℝ u) t v v := by
  let A := fun s : ℝ => t + s • v
  have hA : ∀ s, HasDerivAt A v s := by
    intro s
    simpa [A] using ((hasDerivAt_id s).smul_const v).const_add t
  have hA0 : A 0 = t := by simp [A]
  have hcont : ContinuousAt A 0 := (hA 0).continuousAt
  have he : deriv (u ∘ A) =ᶠ[𝓝 0] fun s => (fderiv ℝ u (A s)) v := by
    have hcd : ∀ᶠ z in 𝓝 (A 0), DifferentiableAt ℝ u z := by
      rw [hA0]
      exact eventually_differentiable hu
    filter_upwards [hcont.eventually hcd] with s hs
    exact (hs.hasFDerivAt.comp_hasDerivAt s (hA s)).deriv
  have hL : DifferentiableAt ℝ (fderiv ℝ u) (A 0) := by
    rw [hA0]
    exact (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hD := (hL.hasFDerivAt.comp_hasDerivAt 0 (hA 0)).clm_apply (hasDerivAt_const 0 v)
  change deriv (deriv (u ∘ A)) 0 = _
  rw [he.deriv_eq]
  simpa [Function.comp_def, hA0] using hD.deriv

private theorem diskTrace_nonpos_of_local_max {u : ℂ → ℝ} {t : ℂ}
    (hu : ContDiffAt ℝ ∞ u t) (hm : IsLocalMax u t) : diskTrace u t ≤ 0 := by
  have hx (v : ℂ) : fderiv ℝ (fderiv ℝ u) t v v ≤ 0 := by
    rw [← line_second_eq hu v]
    let A := fun s : ℝ => t + s • v
    have hA : ContDiffAt ℝ ∞ A 0 := by
      change ContDiffAt ℝ ∞ (fun s : ℝ => t + s • v) 0
      fun_prop
    have hA0 : A 0 = t := by simp [A]
    have hu' : ContDiffAt ℝ ∞ u (A 0) := by rwa [hA0]
    have hm' : IsLocalMax u (A 0) := by rwa [hA0]
    have hc : IsLocalMax (u ∘ A) 0 := hA.continuousAt.eventually hm'
    exact second_deriv_nonpos_of_local_max (hu'.comp 0 hA) hc
  exact add_nonpos (hx 1) (hx Complex.I)

private theorem diskTrace_continuousAt {u : ℂ → ℝ} {t : ℂ}
    (hu : ContDiffAt ℝ ∞ u t) : ContinuousAt (diskTrace u) t := by
  have h := ((hu.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuousAt
  unfold diskTrace
  fun_prop

private theorem diskTrace_add_re_sq {u : ℂ → ℝ} {t : ℂ} (c : ℝ)
    (hu : ContDiffAt ℝ ∞ u t) :
    diskTrace (fun z => u z + c * z.re ^ 2) t = diskTrace u t + 2 * c := by
  let p : ℂ → ℝ := fun z => c * z.re ^ 2
  have hp (z : ℂ) : HasFDerivAt p ((2 * c * z.re) • Complex.reCLM) z := by
    have h := ((Complex.reCLM.hasFDerivAt (x := z)).pow 2).const_smul c
    have he : (2 * c * z.re) • Complex.reCLM =
        c • (2 • Complex.reCLM z ^ (2 - 1)) • Complex.reCLM := by
      simp [smul_smul, mul_comm, mul_left_comm]
    rw [he]
    exact h
  have he : fderiv ℝ (fun z => u z + c * z.re ^ 2) =ᶠ[𝓝 t]
      fun z => fderiv ℝ u z + (2 * c * z.re) • Complex.reCLM := by
    filter_upwards [eventually_differentiable hu] with z hz
    exact (hz.hasFDerivAt.add (hp z)).fderiv
  have h1 : HasFDerivAt (fun z : ℂ => 2 * c * z.re) ((2 * c) • Complex.reCLM) t :=
    Complex.reCLM.hasFDerivAt.const_smul (2 * c)
  have h := ((hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hsum : HasFDerivAt (fun z => fderiv ℝ u z + (2 * c * z.re) • Complex.reCLM) _ t :=
    h.add (h1.smul_const Complex.reCLM)
  unfold diskTrace
  rw [he.fderiv_eq, hsum.fderiv]
  simp
  ring

private theorem diskTrace_punctured_max {u : ℂ → ℝ}
    (H : ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ u z ∧ u z ≤ u 0 ∧
      (z ≠ 0 → 0 < diskTrace u z)) : False := by
  have h0 := H.self_of_nhds
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.mp H
  have hall {z : ℂ} (hz : z ∈ Metric.ball 0 R) : u z ≤ u 0 := (hball hz).2.1
  have hlt {z : ℂ} (hz : z ∈ Metric.ball 0 R) (hn : z ≠ 0) : u z < u 0 := by
    refine lt_of_le_of_ne (hall hz) fun he => ?_
    have hz' : ∀ᶠ y in 𝓝 z, y ∈ Metric.ball (0 : ℂ) R := Metric.isOpen_ball.mem_nhds hz
    have hl : IsLocalMax u z := hz'.mono fun y hy => he ▸ hall hy
    exact not_lt_of_ge (diskTrace_nonpos_of_local_max (hball hz).1 hl) ((hball hz).2.2 hn)
  have hnn : 0 ≤ diskTrace u 0 := by
    haveI : (𝓝[({0} : Set ℂ)ᶜ] (0 : ℂ)).NeBot := by infer_instance
    apply ge_of_tendsto ((diskTrace_continuousAt h0.1).continuousWithinAt (s := ({0} : Set ℂ)ᶜ))
    exact eventually_nhdsWithin_iff.2 (H.mono fun z hs hz => (hs.2.2 hz).le)
  let r := R / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball 0 R :=
    fun z hz => (Metric.mem_closedBall.mp hz).trans_lt (by dsimp [r]; linarith)
  have hss : Metric.sphere (0 : ℂ) r ⊆ Metric.closedBall 0 r := Metric.sphere_subset_closedBall
  have hne : (Metric.sphere (0 : ℂ) r).Nonempty := by
    refine ⟨(r : ℂ), ?_⟩
    simp [Metric.mem_sphere, dist_zero_right, Complex.norm_real, abs_of_pos hr]
  obtain ⟨a, ha, ham⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn hne
    (fun z hz => (hball (hsub (hss hz))).1.continuousAt.continuousWithinAt)
  have ha0 : a ≠ 0 := by
    intro he
    subst a
    exact hr.ne' (by simpa using (Metric.mem_sphere.mp ha).symm)
  have ha' := hlt (hsub (hss ha)) ha0
  let c := (u 0 - u a) / (2 * r ^ 2)
  have hc : 0 < c := div_pos (sub_pos.mpr ha') (by positivity)
  let w := fun z : ℂ => u z + c * z.re ^ 2
  have hw (z : ℂ) (hz : z ∈ Metric.closedBall 0 r) : ContDiffAt ℝ ∞ w z := by
    have hp : ContDiffAt ℝ ∞ (fun z : ℂ => c * z.re ^ 2) z :=
      contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.pow 2)
    exact (hball (hsub hz)).1.add hp
  have hzero : (0 : ℂ) ∈ Metric.closedBall 0 r := Metric.mem_closedBall_self hr.le
  obtain ⟨b, hb, hbm⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn ⟨0, hzero⟩
    (fun z hz => (hw z hz).continuousAt.continuousWithinAt)
  have hbi : b ∈ Metric.ball 0 r := by
    by_contra! h
    have hbs : b ∈ Metric.sphere 0 r :=
      le_antisymm (Metric.mem_closedBall.mp hb) (le_of_not_gt h)
    have hb_re : |b.re| ≤ r := (Complex.abs_re_le_norm b).trans
      (by simpa [dist_zero_right] using Metric.mem_closedBall.mp hb)
    have hbr : b.re ^ 2 ≤ r ^ 2 := by nlinarith [sq_abs b.re, pow_le_pow_left₀ (abs_nonneg b.re) hb_re 2]
    have he : c * r ^ 2 = (u 0 - u a) / 2 := by
      dsimp [c]
      field_simp [hr.ne']
    have hb0 := hbm hzero
    change u 0 + c * (0 : ℂ).re ^ 2 ≤ u b + c * b.re ^ 2 at hb0
    simp at hb0
    have hba : u b ≤ u a := ham hbs
    linarith [mul_le_mul_of_nonneg_left hbr hc.le]
  have hm := hbm.localize.isLocalMax (Metric.closedBall_mem_nhds_of_mem hbi)
  have htr := diskTrace_nonpos_of_local_max (hw b hb) hm
  change diskTrace (fun z => u z + c * z.re ^ 2) b ≤ 0 at htr
  rw [diskTrace_add_re_sq c (hball (hsub hb)).1] at htr
  by_cases hb0 : b = 0
  · subst b
    linarith
  · linarith [(hball (hsub hb)).2.2 hb0]

section ChartCutoff

open Set

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]

private theorem chartEnergy_continuousAt (g : HermitianMetric n M) (x : M)
    (z v : Coordinates n) (hz : z ∈ (chartAt (Coordinates n) x).target) :
    ContinuousAt (fun p : Coordinates n × Coordinates n =>
      (metric_in_chart g x p.1 p.2 p.2).re) (z, v) := by
  have he : (fun p : Coordinates n × Coordinates n => metric_in_chart g x p.1 p.2 p.2) =
      fun p => ∑ i, ∑ j, star (p.2 i) *
        (metric_in_chart g x p.1 (basisVector i) (basisVector j) * p.2 j) :=
    funext fun _ => form_matrix_sum _ _ _
  apply Complex.continuous_re.continuousAt.comp
  rw [he]
  have hsum (s : Finset (Fin n)) (k : Fin n → Coordinates n × Coordinates n → ℂ)
      (hk : ∀ i ∈ s, ContinuousAt (k i) (z, v)) :
      ContinuousAt (fun p => ∑ i ∈ s, k i p) (z, v) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact continuousAt_const
    | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact (hk i (Finset.mem_insert_self _ _)).add
          (ih fun j hj => hk j (Finset.mem_insert_of_mem hj))
  refine hsum (Finset.univ : Finset (Fin n)) _ ?_
  intro i _
  refine hsum (Finset.univ : Finset (Fin n)) _ ?_
  intro j _
  have hc := ((g.smooth x (basisVector i) (basisVector j)).continuousOn.continuousAt
    ((chartAt (Coordinates n) x).open_target.mem_nhds hz)).comp
      (continuous_fst.continuousAt (x := (z, v)))
  apply ContinuousAt.mul ((continuous_apply i).continuousAt.comp continuous_snd.continuousAt).star
  exact hc.mul ((continuous_apply j).continuousAt.comp continuous_snd.continuousAt)

private theorem form_real_smul_sq {n : ℕ} (h : FiberForm n) (r : ℝ) (v : Coordinates n) :
    (h ((r : ℂ) • v) ((r : ℂ) • v)).re = r ^ 2 * (h v v).re := by
  have he := congrArg (fun L : Coordinates n →ₗ[ℂ] ℂ => L ((r : ℂ) • v))
    (h.map_smulₛₗ (r : ℂ) v)
  change h ((r : ℂ) • v) ((r : ℂ) • v) =
    (starRingEnd ℂ) (r : ℂ) • h v ((r : ℂ) • v) at he
  rw [he, map_smul]
  simp [smul_eq_mul, Complex.star_def, Complex.mul_re, pow_two, mul_assoc]

private theorem chartEnergy_uniform (g : HermitianMetric n M) (x : M)
    (K : Set (Coordinates n)) (hK : IsCompact K) (hsub : K ⊆ (chartAt (Coordinates n) x).target) :
    ∃ L : ℝ, 0 < L ∧ ∀ z ∈ K, ∀ v : Coordinates n,
      ‖v‖ ≤ L * Real.sqrt (metric_in_chart g x z v v).re := by
  classical
  let U : Set (Coordinates n) := Metric.sphere 0 1
  let E := fun (p : Coordinates n × Coordinates n) => (metric_in_chart g x p.1 p.2 p.2).re
  have hU : IsCompact U := isCompact_sphere _ _
  by_cases he : (K ×ˢ U).Nonempty
  · obtain ⟨p, hp, hm⟩ := (hK.prod hU).exists_isMinOn he
      (fun q hq => (chartEnergy_continuousAt g x q.1 q.2 (hsub hq.1)).continuousWithinAt)
    have hn (v : Coordinates n) (hv : v ∈ U) : ‖v‖ = 1 := by
      simpa [U, Metric.mem_sphere, dist_zero_right] using hv
    have hpos : 0 < E p := metric_in_chart_pos g x (hsub hp.1) (by
      intro h
      simpa [h] using hn p.2 hp.2)
    have hc : 0 < Real.sqrt (E p) := Real.sqrt_pos.2 hpos
    refine ⟨(Real.sqrt (E p))⁻¹, inv_pos.mpr hc, ?_⟩
    intro z hz v
    by_cases hv : v = 0
    · simp [hv]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hunit : ((↑(‖v‖⁻¹) : ℂ) • v) ∈ U := by
      simp [U, Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hvn.le), hvn.ne']
    have hh := hm (show (z, (↑(‖v‖⁻¹) : ℂ) • v) ∈ K ×ˢ U from ⟨hz, hunit⟩)
    change E p ≤ (metric_in_chart g x z ((↑(‖v‖⁻¹) : ℂ) • v)
      ((↑(‖v‖⁻¹) : ℂ) • v)).re at hh
    rw [form_real_smul_sq, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hvn)] at hh
    have hh' := Real.sqrt_le_sqrt hh
    rw [Real.sqrt_mul hpos.le, Real.sqrt_sq hvn.le] at hh'
    rwa [inv_mul_eq_div, le_div_iff₀ hc, mul_comm ‖v‖]
  · refine ⟨1, by positivity, ?_⟩
    intro z hz v
    by_cases hv : v = 0
    · simp [hv]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    apply False.elim
    apply he
    refine ⟨(z, (↑(‖v‖⁻¹) : ℂ) • v), hz, ?_⟩
    simp [U, Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hvn.le), hvn.ne']

private theorem chart_deriv_bound (g : HermitianMetric n M) (x : M)
    (K : Set (Coordinates n)) (hK : IsCompact K) (hsub : K ⊆ (chartAt (Coordinates n) x).target) :
    ∃ L : ℝ, 0 < L ∧ ∀ (f : ℂ → M) (t : ℂ),
      ContMDiffAt (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) ∞ f t →
      f t ∈ (chartAt (Coordinates n) x).source →
      chartAt (Coordinates n) x (f t) ∈ K →
      ‖deriv (chartAt (Coordinates n) x ∘ f) t‖ ≤ L * Real.sqrt (diskEnergy g f t).re := by
  obtain ⟨L, hL, hcomp⟩ := chartEnergy_uniform g x K hK hsub
  refine ⟨L, hL, ?_⟩
  intro f t hf ht hk
  rw [(diskEnergy_chart_eventually g x hf ht).self_of_nhds]
  exact hcomp _ hk _

private theorem chart_cutoff [T2Space M] (g : HermitianMetric n M) (x : M)
    (r : ℝ) (hr : 0 < r)
    (hrc : Metric.closedBall (chartAt (Coordinates n) x x) r ⊆
      (chartAt (Coordinates n) x).target) :
    ∃ (φ : M → ℝ) (C : ℝ), 0 < C ∧ Continuous φ ∧ φ x = 1 ∧ (∀ y, |φ y| ≤ 1) ∧
      (∀ y, φ y ≠ 0 → y ∈ (chartAt (Coordinates n) x).source ∧
        chartAt (Coordinates n) x y ∈ Metric.closedBall (chartAt (Coordinates n) x x) r) ∧
      ∀ (f : ℂ → M) (t : ℂ),
        ContMDiffAt (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) ∞ f t →
        DifferentiableAt ℝ (φ ∘ f) t ∧
        ‖fderiv ℝ (φ ∘ f) t‖ ≤ C * Real.sqrt (diskEnergy g f t).re := by
  classical
  let c := chartAt (Coordinates n) x
  let K := Metric.closedBall (c x) r
  let W := c.symm '' K
  let b : ContDiffBump (c x) := ⟨r / 2, r, by linarith, by linarith⟩
  let φ : M → ℝ := fun y => if y ∈ c.source then b (c y) else 0
  have hK : IsCompact K := isCompact_closedBall _ _
  have hW : IsClosed W := (hK.image_of_continuousOn
    (c.symm.continuousOn.mono hrc)).isClosed
  have hin {y : M} (hy : y ∈ W) : y ∈ c.source ∧ c y ∈ K := by
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨c.map_target (hrc hz), by rwa [c.right_inv (hrc hz)]⟩
  have hzero {y : M} (hy : y ∉ W) : φ y = 0 := by
    by_cases hs : y ∈ c.source
    · rw [show φ y = b (c y) from if_pos hs]
      by_contra h
      have hb : c y ∈ Metric.ball (c x) r := by
        change c y ∈ Metric.ball (c x) b.rOut
        rw [← b.support_eq]
        exact h
      exact hy ⟨c y, Metric.ball_subset_closedBall hb, c.left_inv hs⟩
    · exact if_neg hs
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have hbound : Continuous (fun z => ‖fderiv ℝ b z‖) :=
    (hb.continuous_fderiv (by simp)).norm
  obtain ⟨D, hD⟩ := hK.bddAbove_image hbound.continuousOn
  obtain ⟨L, hL, hcomp⟩ := chart_deriv_bound g x K hK hrc
  refine ⟨φ, (|D| + 1) * L, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ W
    · have hs := (hin hy).1
      apply (hb.continuous.continuousAt.comp
        (c.continuousOn.continuousAt (c.open_source.mem_nhds hs))).congr
      filter_upwards [c.open_source.mem_nhds hs] with z hz
      exact (if_pos hz).symm
    · have he : ∀ᶠ z in 𝓝 y, z ∈ Wᶜ := hW.isOpen_compl.mem_nhds hy
      exact continuousAt_const.congr (he.mono fun _ hz => (hzero hz).symm)
  · rw [show φ x = b (c x) from if_pos (mem_chart_source _ x)]
    exact b.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [b]; linarith))
  · intro y
    by_cases hs : y ∈ c.source
    · rw [show φ y = b (c y) from if_pos hs, abs_of_nonneg b.nonneg]
      exact b.le_one
    · simp [φ, hs]
  · intro y hy
    exact hin (by contrapose! hy; exact hzero hy)
  · intro f t hf
    by_cases ht : f t ∈ W
    · obtain ⟨hs, hk⟩ := hin ht
      let F := c ∘ f
      have hF := (chart_comp_contDiffAt x hf hs).differentiableAt (by simp)
      have heq : (φ ∘ f) =ᶠ[𝓝 t] b ∘ F :=
        (hf.continuousAt.eventually (c.open_source.mem_nhds hs)).mono fun _ hu => if_pos hu
      have hdiff := (hb.differentiable (by simp) (F t)).hasFDerivAt.comp t
        (hF.hasFDerivAt.restrictScalars ℝ)
      refine ⟨hdiff.differentiableAt.congr_of_eventuallyEq heq, ?_⟩
      rw [heq.fderiv_eq, hdiff.fderiv]
      calc
        _ ≤ ‖fderiv ℝ b (F t)‖ * ‖fderiv ℂ F t‖ := by
          simpa only [ContinuousLinearMap.norm_restrictScalars] using
            ContinuousLinearMap.opNorm_comp_le (fderiv ℝ b (F t))
              ((fderiv ℂ F t).restrictScalars ℝ)
        _ ≤ (|D| + 1) * (L * Real.sqrt (diskEnergy g f t).re) := by
          apply mul_le_mul
          · exact (hD ⟨F t, hk, rfl⟩).trans (by linarith [le_abs_self D])
          · rw [← norm_deriv_eq_norm_fderiv]
            exact hcomp f t hf hs hk
          · positivity
          · positivity
        _ = _ := by ring
    · have heq : (φ ∘ f) =ᶠ[𝓝 t] fun _ => 0 :=
        (hf.continuousAt.eventually (hW.isOpen_compl.mem_nhds ht)).mono fun _ hu => hzero hu
      refine ⟨(differentiableAt_const _).congr_of_eventuallyEq heq, ?_⟩
      rw [heq.fderiv_eq, fderiv_const_apply, norm_zero]
      positivity

end ChartCutoff

section DiskRescaling

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]

private theorem affine_disk_energy (g : HermitianMetric n M) {f : ℂ → M}
    (a : ℂ) (c : ℝ) (t : ℂ)
    (hf : ContMDiffAt (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) ∞ f (a + (c : ℂ) * t)) :
    (diskEnergy g (fun s => f (a + (c : ℂ) * s)) t).re =
      c ^ 2 * (diskEnergy g f (a + (c : ℂ) * t)).re := by
  let A := fun s : ℂ => a + (c : ℂ) * s
  have hA : HasDerivAt A (c : ℂ) t := by
    simpa [A] using ((hasDerivAt_id t).const_mul (c : ℂ)).const_add a
  let I := 𝓘(ℂ, Coordinates n)
  let J := 𝓘(ℂ, ℂ)
  let L : ℂ →L[ℂ] Coordinates n := mfderiv J I f (A t)
  have hd : mfderiv J I (f ∘ A) t (1 : ℂ) = (c : ℂ) • L (1 : ℂ) := by
    have hc := mfderiv_comp t (hf.mdifferentiableAt (by simp)) hA.differentiableAt.mdifferentiableAt
    change (mfderiv J I (f ∘ A) t : ℂ →L[ℂ] Coordinates n) =
      (L : ℂ →L[ℂ] Coordinates n).comp (mfderiv J J A t : ℂ →L[ℂ] ℂ) at hc
    have hflat : (mfderiv J J A t : ℂ →L[ℂ] ℂ) = fderiv ℂ A t := mfderiv_eq_fderiv
    rw [hflat] at hc
    calc
      _ = L (deriv A t) := congrArg (fun D : ℂ →L[ℂ] Coordinates n => D 1) hc
      _ = _ := by rw [hA.deriv, ← map_smul]; simp
  change (g.form (f (A t)) (mfderiv J I (f ∘ A) t (1 : ℂ))
    (mfderiv J I (f ∘ A) t (1 : ℂ))).re = c ^ 2 * (g.form (f (A t)) (L (1 : ℂ)) (L (1 : ℂ))).re
  rw [hd]
  exact form_real_smul_sq (g.form (f (A t))) c (L 1)

private theorem large_disk_normalization (g : HermitianMetric n M)
    (H : ¬ ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → M),
      ContMDiffOn (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) ∞ f unitDisk →
      ∀ t ∈ unitDisk, (1 - ‖t‖) ^ 2 * (diskEnergy g f t).re ≤ C)
    (N : ℝ) (hN : 0 < N) :
    ∃ (F : ℂ → M), ContMDiffOn (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) ∞ F (Metric.ball 0 N) ∧
      (diskEnergy g F 0).re = 1 ∧
      ∀ t ∈ Metric.ball (0 : ℂ) N, (diskEnergy g F t).re ≤ (N / (N - ‖t‖)) ^ 2 := by
  push_neg at H
  obtain ⟨f, hf, p, hp, hbig⟩ := H (4 * N ^ 2) (by positivity)
  have hpn : ‖p‖ < 1 := by simpa [unitDisk, dist_zero_right] using hp
  let R := (1 + ‖p‖) / 2
  have hpR : ‖p‖ < R := by dsimp [R]; linarith
  have hR : R < 1 := by dsimp [R]; linarith
  have hin {s : ℂ} (hs : s ∈ Metric.closedBall (0 : ℂ) R) : s ∈ unitDisk := by
    have hs' : ‖s‖ ≤ R := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hs
    simpa [unitDisk, dist_zero_right] using hs'.trans_lt hR
  -- Maximizing this weighted energy controls both the rescaling radius and the new energy.
  let w := fun s => (R - ‖s‖) ^ 2 * (diskEnergy g f s).re
  have hw : ContinuousOn w (Metric.closedBall 0 R) := by
    apply (continuous_const.sub continuous_norm |>.pow 2).continuousOn.mul
    intro s hs
    exact (Complex.continuous_re.continuousAt.comp
      (diskEnergy_smooth g (hf.contMDiffAt (Metric.isOpen_ball.mem_nhds (hin hs)))).continuousAt).continuousWithinAt
  have hp' : p ∈ Metric.closedBall (0 : ℂ) R := by
    simpa [dist_zero_right] using hpR.le
  obtain ⟨a, ha, hmax⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn ⟨p, hp'⟩ hw
  have hwa : N ^ 2 < w a := by
    have eq : (1 - ‖p‖) ^ 2 * (diskEnergy g f p).re = 4 * w p := by
      dsimp [w, R]
      ring
    rw [eq] at hbig
    have hh : w p ≤ w a := hmax hp'
    linarith
  have haR₀ : ‖a‖ ≤ R := by simpa [dist_zero_right] using ha
  have haR : 0 < R - ‖a‖ := by
    refine sub_pos.mpr (lt_of_le_of_ne haR₀ fun he => ?_)
    simp [w, he, not_lt_of_ge (sq_nonneg N)] at hwa
  let E := (diskEnergy g f a).re
  have hE : 0 < E := by
    by_contra! h
    have hh : w a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h
    linarith [sq_nonneg N]
  let q := Real.sqrt E
  have hq : 0 < q := Real.sqrt_pos.2 hE
  have hqsq : q ^ 2 = E := Real.sq_sqrt hE.le
  have hL : N < (R - ‖a‖) * q := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, hqsq]
    exact hwa
  let A := fun s : ℂ => a + (↑(q⁻¹) : ℂ) * s
  have hAr {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) N) : ‖A t‖ < R := by
    have ht' : ‖t‖ < N := by simpa [dist_zero_right] using ht
    have hb : ‖t‖ / q < R - ‖a‖ := (div_lt_iff₀ hq).2 (ht'.trans hL)
    have hc : ‖A t‖ ≤ ‖a‖ + ‖t‖ / q := by
      calc
        _ ≤ ‖a‖ + ‖(↑(q⁻¹) : ℂ) * t‖ := norm_add_le _ _
        _ = _ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hq.le), div_eq_mul_inv, mul_comm (q⁻¹)]
    linarith
  have hAc {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) N) : A t ∈ Metric.closedBall (0 : ℂ) R := by
    simpa [dist_zero_right] using (hAr ht).le
  have hA : ContDiff ℂ ∞ A := by
    change ContDiff ℂ ∞ (fun s : ℂ => a + (↑(q⁻¹) : ℂ) * s)
    fun_prop
  have hF : ContMDiffOn (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) ∞ (f ∘ A) (Metric.ball 0 N) :=
    hf.comp hA.contMDiff.contMDiffOn (fun _ ht => hin (hAc ht))
  have henergy {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) N) :
      (diskEnergy g (f ∘ A) t).re = (diskEnergy g f (A t)).re / E := by
    change (diskEnergy g (fun s => f (a + (↑(q⁻¹) : ℂ) * s)) t).re =
      (diskEnergy g f (A t)).re / E
    rw [affine_disk_energy g a (q⁻¹) t (hf.contMDiffAt (Metric.isOpen_ball.mem_nhds (hin (hAc ht)))),
      inv_pow, hqsq, div_eq_inv_mul]
  refine ⟨f ∘ A, hF, ?_, ?_⟩
  · rw [henergy (Metric.mem_ball_self hN), show A 0 = a by simp [A], div_self hE.ne']
  · intro t ht
    have ht' : ‖t‖ < N := by simpa [dist_zero_right] using ht
    have hdiff : 0 < N - ‖t‖ := sub_pos.mpr ht'
    have hgap : 0 < R - ‖A t‖ := sub_pos.mpr (hAr ht)
    have hc : ‖A t‖ ≤ ‖a‖ + ‖t‖ / q := by
      calc
        _ ≤ ‖a‖ + ‖(↑(q⁻¹) : ℂ) * t‖ := norm_add_le _ _
        _ = _ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hq.le), div_eq_mul_inv, mul_comm (q⁻¹)]
    have hq' : (R - ‖a‖) * (N - ‖t‖) ≤ N * (R - ‖A t‖) := by
      have h₁ : N / q ≤ R - ‖a‖ := (div_le_iff₀ hq).2 hL.le
      have h₂ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg t)
      have h₃ := mul_le_mul_of_nonneg_left hc hN.le
      simp only [div_eq_mul_inv] at h₂ h₃
      nlinarith
    have hratio : (R - ‖a‖) / (R - ‖A t‖) ≤ N / (N - ‖t‖) :=
      (div_le_div_iff₀ hgap hdiff).2 hq'
    have hval := hmax (hAc ht)
    change (R - ‖A t‖) ^ 2 * (diskEnergy g f (A t)).re ≤ (R - ‖a‖) ^ 2 * E at hval
    rw [henergy ht]
    calc
      _ ≤ ((R - ‖a‖) / (R - ‖A t‖)) ^ 2 := by
        rw [div_pow]
        apply (div_le_iff₀ hE).2
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀ (sq_pos_of_pos hgap)).2 (by simpa [mul_comm] using hval)
      _ ≤ _ := pow_le_pow_left₀ (div_nonneg haR.le hgap.le) hratio 2

end DiskRescaling

section LocalDiskLimit

open Set

private theorem compact_lipschitz_limit {X Y ι : Type*} [MetricSpace X] [MetricSpace Y]
    [Inhabited Y] (U : Ultrafilter ι) (s : Set X) (K : Set Y) (hs : IsCompact s)
    (hK : IsCompact K) (F : ι → X → Y) (L : ℝ) (hL : 0 ≤ L)
    (hF : ∀ᶠ i in (U : Filter ι), MapsTo (F i) s K ∧
      ∀ a ∈ s, ∀ b ∈ s, dist (F i a) (F i b) ≤ L * dist a b) :
    ∃ G : X → Y, MapsTo G s K ∧ TendstoUniformlyOn F G (U : Filter ι) s := by
  classical
  have hpoint (x : s) : ∃ y ∈ K, Tendsto (fun i => F i x) (U : Filter ι) (𝓝 y) := by
    have hm : K ∈ U.map (fun i => F i x) := hF.mono fun _ hi => hi.1 x.2
    obtain ⟨y, hy, ht⟩ := hK.ultrafilter_le_nhds' _ hm
    exact ⟨y, hy, ht⟩
  choose G₀ hG₀ hlim₀ using hpoint
  let G := fun x => if hx : x ∈ s then G₀ ⟨x, hx⟩ else default
  have hG : MapsTo G s K := fun x hx => by simpa [G, hx] using hG₀ ⟨x, hx⟩
  have hlim (x : X) (hx : x ∈ s) : Tendsto (fun i => F i x) (U : Filter ι) (𝓝 (G x)) := by
    simpa [G, hx] using hlim₀ ⟨x, hx⟩
  have hGlip (a : X) (ha : a ∈ s) (b : X) (hb : b ∈ s) : dist (G a) (G b) ≤ L * dist a b :=
    le_of_tendsto ((hlim a ha).dist (hlim b hb)) (hF.mono fun _ hi => hi.2 a ha b hb)
  refine ⟨G, hG, Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  let δ := ε / (4 * (L + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδL : L * δ ≤ ε / 4 := by
    dsimp [δ]
    have hp : 0 < 4 * (L + 1) := by positivity
    rw [← mul_div_assoc, div_le_iff₀ hp]
    nlinarith
  obtain ⟨t, hts, ht, hcover⟩ := hs.finite_cover_balls hδ
  have hclose : ∀ᶠ i in (U : Filter ι), ∀ x ∈ t, dist (G x) (F i x) < ε / 2 :=
    ht.eventually_all.2 fun x hx => (Metric.tendsto_nhds.1 (hlim x (hts hx)) (ε / 2)
      (by positivity)).mono fun _ hi => by rwa [dist_comm]
  filter_upwards [hF, hclose] with i hi hic z hz
  obtain ⟨x, hxt, hzx⟩ := Set.mem_iUnion₂.1 (hcover hz)
  have hzx' : dist z x ≤ δ := (Metric.mem_ball.mp hzx).le
  have h₁ := (hGlip z hz x (hts hxt)).trans
    ((mul_le_mul_of_nonneg_left hzx' hL).trans hδL)
  have h₂ := (hi.2 z hz x (hts hxt)).trans
    ((mul_le_mul_of_nonneg_left hzx' hL).trans hδL)
  have h₃ := dist_triangle (G z) (G x) (F i z)
  have h₄ := dist_triangle (G x) (F i x) (F i z)
  rw [dist_comm (F i x) (F i z)] at h₄
  linarith [hic x hxt]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [T2Space M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]

private theorem chart_radius (x : M) (V : Set M) (hV : IsOpen V) (hx : x ∈ V) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (chartAt (Coordinates n) x x) r ⊆
      (chartAt (Coordinates n) x).target ∩ (chartAt (Coordinates n) x).symm ⁻¹' V := by
  let c := chartAt (Coordinates n) x
  have hs : x ∈ c.source := mem_chart_source _ _
  have ht : c x ∈ c.target := c.map_source hs
  have hc := c.symm.continuousAt ht
  have hn : c.target ∈ 𝓝 (c x) := c.open_target.mem_nhds ht
  have hv : c.symm ⁻¹' V ∈ 𝓝 (c x) := hc (hV.mem_nhds (by simpa [c.left_inv hs] using hx))
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hn hv)
  exact ⟨R / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hsub⟩

private theorem local_normalized_disk_limit [CompactSpace M] (g : HermitianMetric n M)
    (f : ℕ → ℂ → M)
    (hf : ∀ i : ℕ, ContMDiffOn (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) ∞ (f i)
      (Metric.ball 0 ((i : ℝ) + 2)))
    (hzero : ∀ i, (diskEnergy g (f i) 0).re = 1)
    (hbound : ∀ (i : ℕ) t, t ∈ Metric.ball (0 : ℂ) ((i : ℝ) + 2) →
      (diskEnergy g (f i) t).re ≤ (((i : ℝ) + 2) / ((i : ℝ) + 2 - ‖t‖)) ^ 2) :
    ∃ (r : ℝ) (F : ℂ → M), 0 < r ∧
      ContMDiffOn (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) ∞ F (Metric.ball 0 r) ∧
      (diskEnergy g F 0).re = 1 ∧ ∀ t ∈ Metric.ball (0 : ℂ) r, (diskEnergy g F t).re ≤ 1 := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let l : Filter ℕ := U
  have hl : l ≤ atTop := Ultrafilter.of_le _
  haveI : l.NeBot := Ultrafilter.neBot U
  obtain ⟨x, _, hx⟩ := isCompact_univ.ultrafilter_le_nhds'
    (U.map fun i => f i 0) (by
      change univ ∈ ((U.map fun i => f i 0) : Filter M)
      exact Filter.univ_mem)
  have hlim : Tendsto (fun i => f i 0) l (𝓝 x) := hx
  let c := chartAt (Coordinates n) x
  obtain ⟨R, hR, hRsub⟩ := chart_radius (n := n) x univ isOpen_univ trivial
  let K := Metric.closedBall (c x) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hc : K ⊆ c.target := fun z hz => (hRsub hz).1
  obtain ⟨φ, C, hC, hφ, hφx, _, hφrange, hφder⟩ := chart_cutoff g x R hR hc
  obtain ⟨L, hL, hLder⟩ := chart_deriv_bound g x K hK hc
  let r := min (1 / 2 : ℝ) (1 / (8 * C))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  let B := Metric.closedBall (0 : ℂ) r
  let D := Metric.ball (0 : ℂ) r
  have hD : D ⊆ B := Metric.ball_subset_closedBall
  have hr₁ : r ≤ 1 / 2 := min_le_left _ _
  have hr₂ : 2 * C * r ≤ 1 / 4 := by
    have h := min_le_right (1 / 2 : ℝ) (1 / (8 * C))
    have hp : 0 < 8 * C := by positivity
    have hh := (le_div_iff₀ hp).1 h
    change r * (8 * C) ≤ 1 at hh
    linarith
  have hN (i : ℕ) (t : ℂ) (ht : t ∈ B) :
      t ∈ Metric.ball (0 : ℂ) ((i : ℝ) + 2) := by
    have hnorm : ‖t‖ ≤ r := by simpa [B, dist_zero_right] using ht
    rw [Metric.mem_ball, dist_zero_right]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hF_at (i : ℕ) (t : ℂ) (ht : t ∈ B) :
      ContMDiffAt (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) ∞ (f i) t :=
    (hf i).contMDiffAt (Metric.isOpen_ball.mem_nhds (hN i t ht))
  have hsqrt (i : ℕ) (t : ℂ) (ht : t ∈ B) : Real.sqrt (diskEnergy g (f i) t).re ≤ 2 := by
    have hnorm : ‖t‖ ≤ r := by simpa [B, dist_zero_right] using ht
    have hd : 0 < (i : ℝ) + 2 - ‖t‖ := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hh : ((i : ℝ) + 2) / ((i : ℝ) + 2 - ‖t‖) ≤ 2 := by
      apply (div_le_iff₀ hd).2
      linarith [Nat.cast_nonneg (α := ℝ) i]
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num, (hbound i t (hN i t ht)).trans
      (pow_le_pow_left₀ (by positivity) hh 2)⟩
  have hcenter : ∀ᶠ i in l, 1 / 2 < φ (f i 0) := by
    have h := hφ.continuousAt.tendsto.comp hlim
    rw [hφx] at h
    exact h.eventually (Ioi_mem_nhds (by norm_num))
  have h0 : (0 : ℂ) ∈ B := Metric.mem_closedBall_self hr.le
  -- The cutoff stays positive on the small disk by its derivative bound.
  have hconfinement : ∀ᶠ i in l, ∀ t ∈ B, f i t ∈ c.source ∧ c (f i t) ∈ K := by
    filter_upwards [hcenter] with i hi t ht
    have hm := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hφder (f i) z (hF_at i z hz)).1)
      (fun z hz => ((hφder (f i) z (hF_at i z hz)).2).trans
        (mul_le_mul_of_nonneg_left (hsqrt i z hz) hC.le))
      (convex_closedBall (0 : ℂ) r) h0 ht
    have ht' : ‖t - 0‖ ≤ r := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp ht
    have hm' := hm.trans (mul_le_mul_of_nonneg_left ht' (by positivity))
    have hnum : C * 2 * r ≤ (1 : ℝ) / 4 := by
      simpa only [mul_comm C 2] using hr₂
    have habs : |φ (f i t) - φ (f i 0)| ≤ 1 / 4 := by
      simpa only [Function.comp_apply, Real.norm_eq_abs] using hm'.trans hnum
    exact hφrange _ (ne_of_gt (by linarith [(abs_le.1 habs).1]))
  let Fchart := fun i : ℕ => c ∘ f i
  have hmaps : ∀ᶠ i in l, MapsTo (Fchart i) B K ∧
      ∀ a ∈ B, ∀ b ∈ B, dist (Fchart i a) (Fchart i b) ≤ (L * 2) * dist a b := by
    filter_upwards [hconfinement] with i hi
    have hd (z : ℂ) (hz : z ∈ B) : DifferentiableAt ℂ (Fchart i) z :=
      (chart_comp_contDiffAt x (hF_at i z hz) (hi z hz).1).differentiableAt (by simp)
    refine ⟨fun z hz => (hi z hz).2, ?_⟩
    intro a ha b hb
    rw [dist_eq_norm, dist_eq_norm a b]
    have hnorm (z : ℂ) (hz : z ∈ B) : ‖fderiv ℂ (Fchart i) z‖ ≤ L * 2 := by
      rw [← norm_deriv_eq_norm_fderiv]
      exact (hLder (f i) z (hF_at i z hz) (hi z hz).1 (hi z hz).2).trans
        (mul_le_mul_of_nonneg_left (hsqrt i z hz) hL.le)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le hd hnorm
      (convex_closedBall (0 : ℂ) r) hb ha
  obtain ⟨G, hG, hconv⟩ := compact_lipschitz_limit U B K (isCompact_closedBall _ _) hK
    Fchart (L * 2) (by positivity) hmaps
  have hdiff : ∀ᶠ i in l, DifferentiableOn ℂ (Fchart i) D := by
    filter_upwards [hconfinement] with i hi z hz
    exact ((chart_comp_contDiffAt x (hF_at i z (hD hz)) (hi z (hD hz)).1).differentiableAt
      (by simp)).differentiableWithinAt
  have hconv' := (hconv.mono hD).tendstoLocallyUniformlyOn
  have hGdiff := hconv'.differentiableOn hdiff Metric.isOpen_ball
  have hGder := hconv'.deriv hdiff Metric.isOpen_ball
  let F := c.symm ∘ G
  have hsmooth (t : ℂ) (ht : t ∈ D) : ContDiffAt ℂ ∞ G t :=
    (hGdiff.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds ht)
  have htarget (t : ℂ) (ht : t ∈ D) : G t ∈ c.target := hc (hG (hD ht))
  have hFat (t : ℂ) (ht : t ∈ D) :
      ContMDiffAt (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) ∞ F t :=
    (inverse_chart_contMDiffAt x (htarget t ht)).comp t (hsmooth t ht).contMDiffAt
  have hFE (t : ℂ) (ht : t ∈ D) :
      (diskEnergy g F t).re = (metric_in_chart g x (G t) (deriv G t) (deriv G t)).re := by
    have he : c ∘ F =ᶠ[𝓝 t] G :=
      (hsmooth t ht).continuousAt.eventually (c.open_target.mem_nhds (htarget t ht)) |>.mono
        fun s hs => c.right_inv hs
    rw [(diskEnergy_chart_eventually g x (hFat t ht) (c.map_target (htarget t ht))).self_of_nhds]
    change (metric_in_chart g x ((c ∘ F) t) (deriv (c ∘ F) t) (deriv (c ∘ F) t)).re = _
    rw [he.self_of_nhds, he.deriv_eq]
  -- Local uniform convergence of the chart maps also gives convergence of their derivatives.
  have hElim (t : ℂ) (ht : t ∈ D) :
      Tendsto (fun i => (diskEnergy g (f i) t).re) l (𝓝 (diskEnergy g F t).re) := by
    rw [hFE t ht]
    have h := (chartEnergy_continuousAt g x (G t) (deriv G t) (htarget t ht)).tendsto.comp
      ((hconv'.tendsto_at ht).prodMk_nhds (hGder.tendsto_at ht))
    apply h.congr'
    filter_upwards [hconfinement] with i hi
    exact congrArg Complex.re ((diskEnergy_chart_eventually g x (hF_at i t (hD ht))
      (hi t (hD ht)).1).self_of_nhds.symm)
  have hFzero : (diskEnergy g F 0).re = 1 :=
    tendsto_nhds_unique (hElim 0 (Metric.mem_ball_self hr))
      (tendsto_const_nhds.congr fun i => (hzero i).symm)
  refine ⟨r, F, hr, fun t ht => (hFat t ht).contMDiffWithinAt, hFzero, ?_⟩
  intro t ht
  have hinf : Tendsto (fun i : ℕ => (i : ℝ) + 2 - ‖t‖) l atTop := by
    apply Tendsto.mono_left _ hl
    simpa [sub_eq_add_neg, add_assoc] using
      (tendsto_atTop_add_const_right _ (2 - ‖t‖) tendsto_natCast_atTop_atTop)
  have hq : Tendsto (fun i : ℕ => 1 + ‖t‖ / ((i : ℝ) + 2 - ‖t‖)) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := ‖t‖)).div_atTop hinf)
  have hqs : Tendsto (fun i : ℕ => (1 + ‖t‖ / ((i : ℝ) + 2 - ‖t‖)) ^ 2) l (𝓝 1) := by
    simpa using hq.pow 2
  apply le_of_tendsto_of_tendsto (hElim t ht) hqs
  filter_upwards with i
  have hmem := hN i t (hD ht)
  have hden : (i : ℝ) + 2 - ‖t‖ ≠ 0 := (sub_pos.mpr (by simpa [dist_zero_right] using hmem)).ne'
  have he : ((i : ℝ) + 2) / ((i : ℝ) + 2 - ‖t‖) =
      1 + ‖t‖ / ((i : ℝ) + 2 - ‖t‖) := by
    field_simp [hden] <;> ring
  rw [← he]
  exact hbound i t hmem

end LocalDiskLimit

section CurvatureObstruction

open Set

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [T2Space M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]

private theorem normalized_germ_impossible (g : HermitianMetric n M)
    (S : Set M) (hS : S.Finite)
    (hK : ∀ x : M, x ∉ S → ∀ v : Coordinates n, v ≠ 0 →
      holomorphicSectionalCurvature g x v < 0)
    (r : ℝ) (hr : 0 < r) (f : ℂ → M)
    (hf : ContMDiffOn (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) ∞ f (Metric.ball 0 r))
    (hz : (diskEnergy g f 0).re = 1)
    (hm : ∀ t ∈ Metric.ball (0 : ℂ) r, (diskEnergy g f t).re ≤ 1) : False := by
  let x := f 0
  let c := chartAt (Coordinates n) x
  let F := c ∘ f
  let u := fun z => (diskEnergy g f z).re
  have hball : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.ball 0 r :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)
  have hfAt {s : ℂ} (hs : s ∈ Metric.ball (0 : ℂ) r) :
      ContMDiffAt (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) ∞ f s :=
    hf.contMDiffAt (Metric.isOpen_ball.mem_nhds hs)
  have h0 := hfAt (s := 0) (Metric.mem_ball_self hr)
  have hs : f 0 ∈ c.source := mem_chart_source _ _
  have hF := chart_comp_contDiffAt x h0 hs
  have hv : deriv F 0 ≠ 0 := by
    intro he
    rw [(diskEnergy_chart_eventually g x h0 hs).self_of_nhds] at hz
    change (metric_in_chart g x (F 0) (deriv F 0) (deriv F 0)).re = 1 at hz
    simp [he] at hz
  -- A nonzero derivative isolates the fiber of the central point.
  have hpunctured : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → f z ≠ x := by
    have hnorm := norm_pos_iff.mpr hv
    have h := (hF.differentiableAt (by simp)).hasDerivAt.isLittleO.bound
      (show 0 < ‖deriv F 0‖ / 2 by positivity)
    filter_upwards [h] with z hdz hz0 he
    have he' : F z = F 0 := congrArg c he
    change ‖F z - F 0 - (z - 0) • deriv F 0‖ ≤ ‖deriv F 0‖ / 2 * ‖z - 0‖ at hdz
    rw [he', sub_self, zero_sub, sub_zero, norm_neg, norm_smul] at hdz
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hh : ‖z‖ * ‖deriv F 0‖ ≤ ‖z‖ * (‖deriv F 0‖ / 2) := by
      simpa [mul_comm] using hdz
    have hlt : ‖z‖ * (‖deriv F 0‖ / 2) < ‖z‖ * ‖deriv F 0‖ :=
      mul_lt_mul_of_pos_left (by linarith) hzpos
    exact (not_lt_of_ge hh) hlt
  have hS' : IsClosed (S \ {x}) := hS.sdiff.isClosed
  have hSavoid : ∀ᶠ z in 𝓝 (0 : ℂ), f z ∉ S \ {x} :=
    h0.continuousAt.eventually (hS'.isOpen_compl.mem_nhds (by simp [x]))
  have hu {s : ℂ} (hs : s ∈ Metric.ball (0 : ℂ) r) : ContDiffAt ℝ ∞ u s :=
    Complex.reCLM.contDiff.contDiffAt.comp s (diskEnergy_smooth g (hfAt hs))
  have hup : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < u z :=
    (hu (Metric.mem_ball_self hr)).continuousAt.eventually (Ioi_mem_nhds (by simpa [u, hz]))
  apply diskTrace_punctured_max (u := u)
  filter_upwards [hball, hpunctured, hSavoid, hup] with z hzb hpz haz hp
  refine ⟨hu hzb, by simpa only [u, hz] using hm z hzb, ?_⟩
  intro hn
  have hSoff : f z ∉ S := fun h => haz ⟨h, hpz hn⟩
  have htr := diskEnergy_mixed_pos g (hfAt hzb) hp (hK _ hSoff)
  have he : (fun s => (u s : ℂ)) = diskEnergy g f := funext (diskEnergy_ofReal_re g f)
  have heq := mixed_ofReal_trace (hu hzb)
  rw [he] at heq
  change _ = diskTrace u z / 4 at heq
  linarith

private theorem disk_energy_bound [CompactSpace M] (g : HermitianMetric n M)
    (S : Set M) (hS : S.Finite)
    (hK : ∀ x : M, x ∉ S → ∀ v : Coordinates n, v ≠ 0 →
      holomorphicSectionalCurvature g x v < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → M),
      ContMDiffOn (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) ∞ f unitDisk →
      ∀ t ∈ unitDisk, (1 - ‖t‖) ^ 2 * (diskEnergy g f t).re ≤ C := by
  by_contra H
  have h (i : ℕ) := large_disk_normalization g H ((i : ℝ) + 2) (by positivity)
  choose f hf h0 hB using h
  obtain ⟨r, F, hr, hF, hF0, hFB⟩ := local_normalized_disk_limit g f hf h0 hB
  exact normalized_germ_impossible g S hS hK r hr F hF hF0 hFB

private theorem separating_disk_potential [CompactSpace M] (g : HermitianMetric n M)
    (S : Set M) (hS : S.Finite)
    (hK : ∀ x : M, x ∉ S → ∀ v : Coordinates n, v ≠ 0 →
      holomorphicSectionalCurvature g x v < 0) {x y : M} (hxy : x ≠ y) :
    ∃ (φ : M → ℝ) (A B : ℝ), 0 < A ∧ 0 ≤ B ∧ φ x ≠ φ y ∧
      (∀ p, |φ p| ≤ B) ∧
      (∀ (f : ℂ → M),
        ContMDiffOn (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) ∞ f unitDisk →
        ∀ t ∈ unitDisk, DifferentiableAt ℝ (φ ∘ f) t ∧
          ‖fderiv ℝ (φ ∘ f) t‖ ≤ A / (1 - ‖t‖)) := by
  obtain ⟨C, hC, hbound⟩ := disk_energy_bound g S hS hK
  obtain ⟨r, hr, hrc⟩ := chart_radius (n := n) x ({y} : Set M)ᶜ isClosed_singleton.isOpen_compl hxy
  obtain ⟨φ, L, hL, _, hφx, hφB, hrange, hder⟩ :=
    chart_cutoff g x r hr (fun z hz => (hrc hz).1)
  have hφy : φ y = 0 := by
    by_contra h
    obtain ⟨hys, hyc⟩ := hrange y h
    have hp := (hrc hyc).2
    exact hp ((chartAt (Coordinates n) x).left_inv hys)
  refine ⟨φ, L * Real.sqrt C, 1, by positivity, by norm_num, by simp [hφx, hφy], hφB, ?_⟩
  intro f hf t ht
  obtain ⟨hd, hnorm⟩ := hder f t (hf.contMDiffAt (Metric.isOpen_ball.mem_nhds ht))
  refine ⟨hd, hnorm.trans ?_⟩
  have htN : ‖t‖ < 1 := by simpa [unitDisk, dist_zero_right] using ht
  have ht' : 0 < 1 - ‖t‖ := sub_pos.mpr htN
  have h := Real.sqrt_le_sqrt (hbound f hf t ht)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht'.le] at h
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hL.le
  exact (le_div_iff₀ ht').2 (by simpa [mul_comm] using h)

end CurvatureObstruction

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_389338.main := by
  intro n M _ _ _ _ _ _ g S hS hcurv x y hxy
  obtain ⟨φ, A, B, hA, hB, hsep, hbdd, hspeed⟩ :
      ∃ (φ : M → ℝ) (A B : ℝ), 0 < A ∧ 0 ≤ B ∧ φ x ≠ φ y ∧
        (∀ p, |φ p| ≤ B) ∧
        (∀ (f : ℂ → M),
          ContMDiffOn (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) ∞ f unitDisk →
          ∀ t ∈ unitDisk, DifferentiableAt ℝ (φ ∘ f) t ∧
            ‖fderiv ℝ (φ ∘ f) t‖ ≤ A / (1 - ‖t‖)) := by
    exact OMA.separating_disk_potential g S hS hcurv hxy
  let C := 8 * (A + B)
  have hC : 0 < C := by dsimp [C]; positivity
  have hφ (f : ℂ → M) (a b : ℂ) (ha : a ∈ unitDisk) (hb : b ∈ unitDisk)
      (hf : ContMDiffOn (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) ∞ f unitDisk) :
      |φ (f a) - φ (f b)| ≤ C * poincareDistance a b :=
    OMA.real_disk_distance_bound hA.le hB (fun t ht => (hspeed f hf t ht).1)
      (fun t ht => (hspeed f hf t ht).2) (fun t _ => hbdd (f t)) ha hb
  refine ⟨|φ x - φ y| / C, div_pos (abs_pos.mpr (sub_ne_zero.mpr hsep)) hC, ?_⟩
  intro length hchain
  apply (div_le_iff₀ hC).2
  simpa only [mul_comm length C] using OMA.diskChain_bound_of_real_potential φ C hφ hchain
