import OMAStatements.S_mo_160945
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Limit cycles as closed geodesics in negatively curved space (MathOverflow 160945)

We answer MathOverflow 160945 affirmatively by constructing a smooth Riemannian metric `g` of
constant Gaussian curvature `K = -1` (hence nowhere zero) on `puncturedPlane = ℝ² \ {0}` such
that every integral curve of the classical Van der Pol vector field
`V(x, y) = (y + x - x^3, -x)` on `ℝ² \ {0}` is a constant-speed parametrized Levi-Civita
geodesic of `g` (with trivial reparametrization `τ = id`).

## Proof outline
1. **Hyperbolic coframe geometry**: Given `α > 0`, a smooth function `w` and a smooth closed
   `1`-form `ω` on `ℝ² \ {0}` with `dw ∧ ω ≠ 0`, `dw(V) = -α w`, and `ω(V) = 1`, setting
   `η = dw + α w ω` and `σ = α ω` yields a smooth positive-definite metric
   `g_{ij} = η_i η_j + σ_i σ_j` (locally isometric to the Poincare half-plane `(dU^2 + dZ^2)/Z^2`
   via `(U, Z) = (w e^{α τ}, e^{α τ})`) with `gaussianCurvature g p = -1` everywhere and
   `∇_V V = 0`.
2. **Smooth Koenigs linearization and asymptotic phase**: For a smooth orientation-preserving
   half-return map `H : (0, ∞) → (0, ∞)` with a globally attracting hyperbolic fixed point
   `H(y*) = y*`, `μ = H'(y*) ∈ (0, 1)`, and smooth half-return time `T : (0, ∞) → ℝ`, contractive
   `C^k` iteration constructs smooth `h, σ : (0, ∞) → ℝ` with `h' > 0`, `h(H(y)) = μ h(y)`, and
   `σ(H(y)) - σ(y) = T(y) - T(y*)`.
3. **Smooth Van der Pol flow and transverse sections**: Picard-Lindelof, Gronwall uniqueness, the
   forward energy estimate, and the Banach inverse function theorem on `C([0, 1], ℝ²)` establish
   the global forward (and locally two-sided) `C^∞` flow, spatial derivative invertibility, and
   `C^∞` transverse hitting times.
4. **Lienard hyperbolic limit cycle and global gluing**: Odd symmetry `V(-p) = -V(p)` yields a
   smooth half-return map `H` between `Σ_+ = {(0, y) : y > 0}` and `Σ_- = {(0, y) : y < 0}`; the
   three-part Lienard energy decomposition proves existence, uniqueness, and strict hyperbolicity
   `0 < H'(y*) < 1` of the limit cycle. Setting `α = -log(μ) / T(y*) > 0`, the local data on
   `U_+ = (ℝ² \ {0}) \ Σ_+` and `U_- = (ℝ² \ {0}) \ Σ_-` agree identically on `U_+ ∩ U_-`
   (with `w_+ = w_-` and `τ_- - τ_+ ∈ {0, 2 T(y*)}`), gluing to global smooth `(w, ω)` on
   `ℝ² \ {0}` with `dw ∧ ω ≠ 0`, `dw(V) = -α w`, `ω(V) = 1`, and `dω = 0`.
-/

namespace OMA.P_mo_160945

open OMA.S_mo_160945 Set

lemma isOpen_puncturedPlane : IsOpen puncturedPlane :=
  isOpen_compl_singleton

lemma partialDeriv_congr {f₁ f₂ : (Fin 2 → ℝ) → ℝ} {p : Fin 2 → ℝ}
    (h : f₁ =ᶠ[nhds p] f₂) (i : Fin 2) :
    partialDeriv i f₁ p = partialDeriv i f₂ p := by
  simp only [partialDeriv, h.fderiv_eq]

lemma partialDeriv_add {f₁ f₂ : (Fin 2 → ℝ) → ℝ} {p : Fin 2 → ℝ}
    (h₁ : DifferentiableAt ℝ f₁ p) (h₂ : DifferentiableAt ℝ f₂ p) (i : Fin 2) :
    partialDeriv i (fun q => f₁ q + f₂ q) p = partialDeriv i f₁ p + partialDeriv i f₂ p := by
  change fderiv ℝ (f₁ + f₂) p (Pi.single i 1) = _
  rw [(h₁.hasFDerivAt.add h₂.hasFDerivAt).fderiv]; rfl

lemma partialDeriv_sub {f₁ f₂ : (Fin 2 → ℝ) → ℝ} {p : Fin 2 → ℝ}
    (h₁ : DifferentiableAt ℝ f₁ p) (h₂ : DifferentiableAt ℝ f₂ p) (i : Fin 2) :
    partialDeriv i (fun q => f₁ q - f₂ q) p = partialDeriv i f₁ p - partialDeriv i f₂ p := by
  change fderiv ℝ (f₁ - f₂) p (Pi.single i 1) = _
  rw [(h₁.hasFDerivAt.sub h₂.hasFDerivAt).fderiv]; rfl

lemma partialDeriv_mul {f₁ f₂ : (Fin 2 → ℝ) → ℝ} {p : Fin 2 → ℝ}
    (h₁ : DifferentiableAt ℝ f₁ p) (h₂ : DifferentiableAt ℝ f₂ p) (i : Fin 2) :
    partialDeriv i (fun q => f₁ q * f₂ q) p =
      partialDeriv i f₁ p * f₂ p + f₁ p * partialDeriv i f₂ p := by
  change fderiv ℝ (f₁ * f₂) p (Pi.single i 1) = _
  rw [(h₁.hasFDerivAt.mul h₂.hasFDerivAt).fderiv]
  change f₁ p * partialDeriv i f₂ p + f₂ p * partialDeriv i f₁ p = _
  ring

lemma partialDeriv_const_mul {f : (Fin 2 → ℝ) → ℝ} {p : Fin 2 → ℝ} (c : ℝ)
    (hf : DifferentiableAt ℝ f p) (i : Fin 2) :
    partialDeriv i (fun q => c * f q) p = c * partialDeriv i f p := by
  change fderiv ℝ (fun q => c * f q) p (Pi.single i 1) = _
  rw [(hf.hasFDerivAt.const_mul c).fderiv]; rfl

lemma partialDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin 2 → ℝ) → ℝ}
    {p : Fin 2 → ℝ} (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) p) (i : Fin 2) :
    partialDeriv i (fun q => ∑ a ∈ s, f a q) p = ∑ a ∈ s, partialDeriv i (f a) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [partialDeriv]
  | insert a s ha ih =>
    have ha' : DifferentiableAt ℝ (f a) p := hf a (Finset.mem_insert_self a s)
    have hs' : DifferentiableAt ℝ (fun q => ∑ b ∈ s, f b q) p :=
      DifferentiableAt.fun_sum fun b hb => hf b (Finset.mem_insert_of_mem hb)
    simp_rw [Finset.sum_insert ha]
    rw [partialDeriv_add ha' hs', ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]

lemma contDiffOn_partialDeriv {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (i : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (partialDeriv i f) U := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U := by
    refine (hf.fderivWithin hU.uniqueDiffOn (m := (⊤ : ℕ∞)) (by simp)).congr ?_
    intro x hx
    exact (fderivWithin_of_isOpen hU hx).symm
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp_contDiffOn h1

lemma partialDeriv_comm {f : (Fin 2 → ℝ) → ℝ} {p : Fin 2 → ℝ}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f p) (i j : Fin 2) :
    partialDeriv i (partialDeriv j f) p = partialDeriv j (partialDeriv i f) p := by
  have hff : ContDiffAt ℝ 1 (fderiv ℝ f) p :=
    hf.fderiv_right (m := (1 : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p := hff.differentiableAt one_ne_zero
  let ev : Fin 2 → ((Fin 2 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    fun k => ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))
  have key : ∀ a b : Fin 2,
      partialDeriv a (partialDeriv b f) p =
        (fderiv ℝ (fderiv ℝ f) p (Pi.single a 1)) (Pi.single b 1) := by
    intro a b
    have hcomp : HasFDerivAt (fun q => ev b (fderiv ℝ f q))
        ((ev b).comp (fderiv ℝ (fderiv ℝ f) p)) p :=
      (ev b).hasFDerivAt.comp p hd.hasFDerivAt
    change fderiv ℝ (fun q => ev b (fderiv ℝ f q)) p (Pi.single a 1) = _
    rw [hcomp.fderiv]
    rfl
  rw [key i j, key j i]
  exact hf.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]; change ((2 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top) (Pi.single i 1) (Pi.single j 1)

lemma fderiv_apply_fin2 {f : (Fin 2 → ℝ) → ℝ} {p v : Fin 2 → ℝ} :
    fderiv ℝ f p v = ∑ i : Fin 2, partialDeriv i f p * v i := by
  have hv : v = ∑ i : Fin 2, v i • Pi.single i (1 : ℝ) := by
    ext j; fin_cases j <;> simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp [partialDeriv, map_smul, mul_comm]

lemma hasDerivAt_comp_fin2 {f : (Fin 2 → ℝ) → ℝ} {γ : ℝ → Fin 2 → ℝ} {v : Fin 2 → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (γ t)) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => f (γ s)) (∑ i : Fin 2, partialDeriv i f (γ t) * v i) t := by
  have h := hf.hasFDerivAt.comp_hasDerivAt t hγ
  rwa [fderiv_apply_fin2] at h

/-- Coframe metric `g_{ij} = η_i η_j + σ_i σ_j`. -/
noncomputable def coframeMetric (η σ : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (p : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => η p i * η p j + σ p i * σ p j

noncomputable def coframeDet (η σ : (Fin 2 → ℝ) → Fin 2 → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  η p 0 * σ p 1 - η p 1 * σ p 0

noncomputable def connA (η σ : (Fin 2 → ℝ) → Fin 2 → ℝ) (p : Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  partialDeriv i (fun q => η q j) p - η p i * σ p j

noncomputable def connB (η σ : (Fin 2 → ℝ) → Fin 2 → ℝ) (p : Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  partialDeriv i (fun q => σ q j) p + η p i * η p j

noncomputable def dualE1 (η σ : (Fin 2 → ℝ) → Fin 2 → ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![σ p 1 / coframeDet η σ p, -σ p 0 / coframeDet η σ p]

noncomputable def dualE2 (η σ : (Fin 2 → ℝ) → Fin 2 → ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-η p 1 / coframeDet η σ p, η p 0 / coframeDet η σ p]

section Coframe

variable {η σ : (Fin 2 → ℝ) → Fin 2 → ℝ}

lemma coframe_metricDet (p : Fin 2 → ℝ) :
    metricDet (coframeMetric η σ) p = (coframeDet η σ p) ^ 2 := by
  simp only [metricDet, coframeMetric, coframeDet, Matrix.of_apply]
  ring

lemma connA_symm {p : Fin 2 → ℝ}
    (hdη : partialDeriv 0 (fun q => η q 1) p - partialDeriv 1 (fun q => η q 0) p =
      coframeDet η σ p)
    (i j : Fin 2) :
    connA η σ p i j = connA η σ p j i := by
  fin_cases i <;> fin_cases j <;>
    simp only [connA, coframeDet, Fin.zero_eta, Fin.mk_one] at * <;> linarith

lemma connB_symm {p : Fin 2 → ℝ}
    (hdσ : partialDeriv 0 (fun q => σ q 1) p = partialDeriv 1 (fun q => σ q 0) p)
    (i j : Fin 2) :
    connB η σ p i j = connB η σ p j i := by
  fin_cases i <;> fin_cases j <;>
    simp only [connB, Fin.zero_eta, Fin.mk_one] at * <;> linarith

lemma coframe_christoffelLower {p : Fin 2 → ℝ}
    (hη : ∀ i, DifferentiableAt ℝ (fun q => η q i) p)
    (hσ : ∀ i, DifferentiableAt ℝ (fun q => σ q i) p)
    (hdσ : partialDeriv 0 (fun q => σ q 1) p = partialDeriv 1 (fun q => σ q 0) p)
    (hdη : partialDeriv 0 (fun q => η q 1) p - partialDeriv 1 (fun q => η q 0) p =
      coframeDet η σ p)
    (k i j : Fin 2) :
    christoffelLower (coframeMetric η σ) p k i j =
      η p k * connA η σ p i j + σ p k * connB η σ p i j := by
  have pdg : ∀ m a b : Fin 2,
      partialDeriv m (fun q => coframeMetric η σ q a b) p =
        partialDeriv m (fun q => η q a) p * η p b +
        η p a * partialDeriv m (fun q => η q b) p +
        partialDeriv m (fun q => σ q a) p * σ p b +
        σ p a * partialDeriv m (fun q => σ q b) p := by
    intro m a b
    simp only [coframeMetric, Matrix.of_apply]
    rw [partialDeriv_add (f₁ := fun q => η q a * η q b) (f₂ := fun q => σ q a * σ q b)
          ((hη a).mul (hη b)) ((hσ a).mul (hσ b)),
        partialDeriv_mul (hη a) (hη b), partialDeriv_mul (hσ a) (hσ b)]
    ring
  simp only [christoffelLower, pdg]
  have hA1 := connA_symm hdη i j
  have hA2 := connA_symm hdη i k
  have hA3 := connA_symm hdη j k
  have hB1 := connB_symm (η := η) hdσ i j
  have hB2 := connB_symm (η := η) hdσ i k
  have hB3 := connB_symm (η := η) hdσ j k
  simp only [connA, connB] at hA1 hA2 hA3 hB1 hB2 hB3 ⊢
  linear_combination
    (1 / 2 : ℝ) * (-η p k * hA1 + η p j * hA2 + η p i * hA3 -
      σ p k * hB1 + σ p j * hB2 + σ p i * hB3)

lemma coframe_christoffelUpper {p : Fin 2 → ℝ}
    (hη : ∀ i, DifferentiableAt ℝ (fun q => η q i) p)
    (hσ : ∀ i, DifferentiableAt ℝ (fun q => σ q i) p)
    (hdσ : partialDeriv 0 (fun q => σ q 1) p = partialDeriv 1 (fun q => σ q 0) p)
    (hdη : partialDeriv 0 (fun q => η q 1) p - partialDeriv 1 (fun q => η q 0) p =
      coframeDet η σ p)
    (hD : coframeDet η σ p ≠ 0)
    (k i j : Fin 2) :
    christoffelUpper (coframeMetric η σ) p k i j =
      dualE1 η σ p k * connA η σ p i j + dualE2 η σ p k * connB η σ p i j := by
  simp only [christoffelUpper, Fin.sum_univ_two,
    coframe_christoffelLower hη hσ hdσ hdη, metricInv, coframe_metricDet,
    coframeMetric, dualE1, dualE2, Matrix.of_apply]
  have hD2 : coframeDet η σ p ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hdef : coframeDet η σ p = η p 0 * σ p 1 - η p 1 * σ p 0 := rfl
  fin_cases k <;> simp <;> field_simp [hD, hD2] <;> rw [hdef] <;> ring

lemma coframe_gaussianCurvature {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    (hη : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => η q i) U)
    (hσ : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => σ q i) U)
    (hdσ : ∀ p ∈ U, partialDeriv 0 (fun q => σ q 1) p = partialDeriv 1 (fun q => σ q 0) p)
    (hdη : ∀ p ∈ U, partialDeriv 0 (fun q => η q 1) p - partialDeriv 1 (fun q => η q 0) p =
      coframeDet η σ p)
    (hD : ∀ p ∈ U, coframeDet η σ p ≠ 0)
    {p : Fin 2 → ℝ} (hp : p ∈ U) :
    gaussianCurvature (coframeMetric η σ) p = -1 := by
  have hU_nhds : U ∈ nhds p := hU.mem_nhds hp
  have hη_at : ∀ i, ContDiffAt ℝ (⊤ : ℕ∞) (fun q => η q i) p :=
    fun i => (hη i).contDiffAt hU_nhds
  have hσ_at : ∀ i, ContDiffAt ℝ (⊤ : ℕ∞) (fun q => σ q i) p :=
    fun i => (hσ i).contDiffAt hU_nhds
  have hη_d : ∀ i, DifferentiableAt ℝ (fun q => η q i) p :=
    fun i => (hη_at i).differentiableAt (by simp)
  have hσ_d : ∀ i, DifferentiableAt ℝ (fun q => σ q i) p :=
    fun i => (hσ_at i).differentiableAt (by simp)
  have hpdη_d : ∀ i j, DifferentiableAt ℝ (partialDeriv i (fun q => η q j)) p :=
    fun i j => ((contDiffOn_partialDeriv hU (hη j) i).contDiffAt hU_nhds).differentiableAt (by simp)
  have hpdσ_d : ∀ i j, DifferentiableAt ℝ (partialDeriv i (fun q => σ q j)) p :=
    fun i j => ((contDiffOn_partialDeriv hU (hσ j) i).contDiffAt hU_nhds).differentiableAt (by simp)
  have hA_d : ∀ i j, DifferentiableAt ℝ (fun q => connA η σ q i j) p :=
    fun i j => (hpdη_d i j).sub ((hη_d i).mul (hσ_d j))
  have hB_d : ∀ i j, DifferentiableAt ℝ (fun q => connB η σ q i j) p :=
    fun i j => (hpdσ_d i j).add ((hη_d i).mul (hη_d j))
  have hD_d : DifferentiableAt ℝ (coframeDet η σ) p :=
    ((hη_d 0).mul (hσ_d 1)).sub ((hη_d 1).mul (hσ_d 0))
  have hE1_d : ∀ k, DifferentiableAt ℝ (fun q => dualE1 η σ q k) p := by
    intro k; fin_cases k
    · change DifferentiableAt ℝ (fun q => σ q 1 * (coframeDet η σ q)⁻¹) p
      exact (hσ_d 1).mul (hD_d.inv (hD p hp))
    · change DifferentiableAt ℝ (fun q => -σ q 0 * (coframeDet η σ q)⁻¹) p
      exact (hσ_d 0).neg.mul (hD_d.inv (hD p hp))
  have hE2_d : ∀ k, DifferentiableAt ℝ (fun q => dualE2 η σ q k) p := by
    intro k; fin_cases k
    · change DifferentiableAt ℝ (fun q => -η q 1 * (coframeDet η σ q)⁻¹) p
      exact (hη_d 1).neg.mul (hD_d.inv (hD p hp))
    · change DifferentiableAt ℝ (fun q => η q 0 * (coframeDet η σ q)⁻¹) p
      exact (hη_d 0).mul (hD_d.inv (hD p hp))
  have hΓ_eq : ∀ k i j,
      (fun q => christoffelUpper (coframeMetric η σ) q k i j) =ᶠ[nhds p]
      (fun q => dualE1 η σ q k * connA η σ q i j + dualE2 η σ q k * connB η σ q i j) := by
    intro k i j
    filter_upwards [hU_nhds] with q hq
    have hq_nhds : U ∈ nhds q := hU.mem_nhds hq
    exact coframe_christoffelUpper
      (fun a => ((hη a).contDiffAt hq_nhds).differentiableAt (by simp))
      (fun a => ((hσ a).contDiffAt hq_nhds).differentiableAt (by simp))
      (hdσ q hq) (hdη q hq) (hD q hq) k i j
  have hΓ_p : ∀ k i j,
      christoffelUpper (coframeMetric η σ) p k i j =
        dualE1 η σ p k * connA η σ p i j + dualE2 η σ p k * connB η σ p i j :=
    fun k i j => (hΓ_eq k i j).self_of_nhds
  have hΓ_d : ∀ m k i j,
      partialDeriv m (fun q => christoffelUpper (coframeMetric η σ) q k i j) p =
        partialDeriv m (fun q => dualE1 η σ q k) p * connA η σ p i j +
        dualE1 η σ p k * partialDeriv m (fun q => connA η σ q i j) p +
        partialDeriv m (fun q => dualE2 η σ q k) p * connB η σ p i j +
        dualE2 η σ p k * partialDeriv m (fun q => connB η σ q i j) p := by
    intro m k i j
    rw [partialDeriv_congr (hΓ_eq k i j),
        partialDeriv_add (f₁ := fun q => dualE1 η σ q k * connA η σ q i j)
          (f₂ := fun q => dualE2 η σ q k * connB η σ q i j)
          ((hE1_d k).mul (hA_d i j)) ((hE2_d k).mul (hB_d i j)),
        partialDeriv_mul (hE1_d k) (hA_d i j), partialDeriv_mul (hE2_d k) (hB_d i j)]
    ring
  have hDp : coframeDet η σ p ≠ 0 := hD p hp
  have hηE1 : ∀ q ∈ U, ∑ k : Fin 2, η q k * dualE1 η σ q k = 1 := by
    intro q hq
    have hqD : coframeDet η σ q ≠ 0 := hD q hq
    have hdef : coframeDet η σ q = η q 0 * σ q 1 - η q 1 * σ q 0 := rfl
    simp [Fin.sum_univ_two, dualE1]
    field_simp [hqD]; rw [hdef]; ring
  have hηE2 : ∀ q ∈ U, ∑ k : Fin 2, η q k * dualE2 η σ q k = 0 := by
    intro q hq
    simp [Fin.sum_univ_two, dualE2]; ring
  have hσE1 : ∀ q ∈ U, ∑ k : Fin 2, σ q k * dualE1 η σ q k = 0 := by
    intro q hq
    simp [Fin.sum_univ_two, dualE1]; ring
  have hσE2 : ∀ q ∈ U, ∑ k : Fin 2, σ q k * dualE2 η σ q k = 1 := by
    intro q hq
    have hqD : coframeDet η σ q ≠ 0 := hD q hq
    have hdef : coframeDet η σ q = η q 0 * σ q 1 - η q 1 * σ q 0 := rfl
    simp [Fin.sum_univ_two, dualE2]
    field_simp [hqD]; rw [hdef]; ring
  have sum_prod_zero : ∀ (u v : (Fin 2 → ℝ) → Fin 2 → ℝ) (c : ℝ) (m : Fin 2),
      (∀ k, DifferentiableAt ℝ (fun q => u q k) p) →
      (∀ k, DifferentiableAt ℝ (fun q => v q k) p) →
      (∀ q ∈ U, ∑ k : Fin 2, u q k * v q k = c) →
      ∑ k : Fin 2, u p k * partialDeriv m (fun q => v q k) p =
        -(∑ k : Fin 2, partialDeriv m (fun q => u q k) p * v p k) := by
    intro u v c m hu hv huv
    have hev : (fun q => ∑ k : Fin 2, u q k * v q k) =ᶠ[nhds p] fun _ => c := by
      filter_upwards [hU_nhds] with q hq using huv q hq
    have h0 : partialDeriv m (fun q => ∑ k : Fin 2, u q k * v q k) p = 0 := by
      rw [partialDeriv_congr hev]; simp [partialDeriv]
    rw [partialDeriv_sum Finset.univ (f := fun k q => u q k * v q k)
      (fun k _ => (hu k).mul (hv k))] at h0
    simp only [Fin.sum_univ_two, partialDeriv_mul (hu 0) (hv 0),
      partialDeriv_mul (hu 1) (hv 1)] at h0 ⊢
    linarith
  have hd_ηE1 := fun m => sum_prod_zero η (dualE1 η σ) 1 m hη_d hE1_d hηE1
  have hd_ηE2 := fun m => sum_prod_zero η (dualE2 η σ) 0 m hη_d hE2_d hηE2
  have hd_σE1 := fun m => sum_prod_zero σ (dualE1 η σ) 0 m hσ_d hE1_d hσE1
  have hd_σE2 := fun m => sum_prod_zero σ (dualE2 η σ) 1 m hσ_d hE2_d hσE2
  have hdA : partialDeriv 0 (fun q => connA η σ q 1 1) p -
      partialDeriv 1 (fun q => connA η σ q 0 1) p =
        -(partialDeriv 0 (fun q => η q 1) p * σ p 1 +
          η p 1 * partialDeriv 0 (fun q => σ q 1) p -
          partialDeriv 1 (fun q => η q 0) p * σ p 1 -
          η p 0 * partialDeriv 1 (fun q => σ q 1) p) := by
    simp only [connA]
    rw [partialDeriv_sub (f₁ := partialDeriv 1 (fun q => η q 1))
          (f₂ := fun q => η q 1 * σ q 1) (hpdη_d 1 1) ((hη_d 1).mul (hσ_d 1)),
        partialDeriv_sub (f₁ := partialDeriv 0 (fun q => η q 1))
          (f₂ := fun q => η q 0 * σ q 1) (hpdη_d 0 1) ((hη_d 0).mul (hσ_d 1)),
        partialDeriv_mul (hη_d 1) (hσ_d 1), partialDeriv_mul (hη_d 0) (hσ_d 1),
        partialDeriv_comm (hη_at 1) 0 1]
    ring
  have hdB : partialDeriv 0 (fun q => connB η σ q 1 1) p -
      partialDeriv 1 (fun q => connB η σ q 0 1) p =
        2 * η p 1 * partialDeriv 0 (fun q => η q 1) p -
        partialDeriv 1 (fun q => η q 0) p * η p 1 -
        η p 0 * partialDeriv 1 (fun q => η q 1) p := by
    simp only [connB]
    rw [partialDeriv_add (f₁ := partialDeriv 1 (fun q => σ q 1))
          (f₂ := fun q => η q 1 * η q 1) (hpdσ_d 1 1) ((hη_d 1).mul (hη_d 1)),
        partialDeriv_add (f₁ := partialDeriv 0 (fun q => σ q 1))
          (f₂ := fun q => η q 0 * η q 1) (hpdσ_d 0 1) ((hη_d 0).mul (hη_d 1)),
        partialDeriv_mul (hη_d 1) (hη_d 1), partialDeriv_mul (hη_d 0) (hη_d 1),
        partialDeriv_comm (hσ_at 1) 0 1]
    ring
  have hηR : ∑ k : Fin 2, η p k * riemannUpper (coframeMetric η σ) p k 1 0 1 =
      -coframeDet η σ p * σ p 1 := by
    have h1 := hηE1 p hp; have h2 := hηE2 p hp
    have h3 := hσE1 p hp; have h4 := hσE2 p hp
    have he10 := hd_ηE1 0; have he11 := hd_ηE1 1
    have he20 := hd_ηE2 0; have he21 := hd_ηE2 1
    have hdηp := hdη p hp
    have hAdef : ∀ a b, connA η σ p a b = partialDeriv a (fun q => η q b) p - η p a * σ p b :=
      fun _ _ => rfl
    simp only [riemannUpper, hΓ_d, hΓ_p]
    have step :
        ∑ k : Fin 2, η p k *
          (partialDeriv 0 (fun q => dualE1 η σ q k) p * connA η σ p 1 1 +
           dualE1 η σ p k * partialDeriv 0 (fun q => connA η σ q 1 1) p +
           partialDeriv 0 (fun q => dualE2 η σ q k) p * connB η σ p 1 1 +
           dualE2 η σ p k * partialDeriv 0 (fun q => connB η σ q 1 1) p -
          (partialDeriv 1 (fun q => dualE1 η σ q k) p * connA η σ p 0 1 +
           dualE1 η σ p k * partialDeriv 1 (fun q => connA η σ q 0 1) p +
           partialDeriv 1 (fun q => dualE2 η σ q k) p * connB η σ p 0 1 +
           dualE2 η σ p k * partialDeriv 1 (fun q => connB η σ q 0 1) p) +
          ∑ m : Fin 2,
            ((dualE1 η σ p k * connA η σ p 0 m + dualE2 η σ p k * connB η σ p 0 m) *
             (dualE1 η σ p m * connA η σ p 1 1 + dualE2 η σ p m * connB η σ p 1 1) -
             (dualE1 η σ p k * connA η σ p 1 m + dualE2 η σ p k * connB η σ p 1 m) *
             (dualE1 η σ p m * connA η σ p 0 1 + dualE2 η σ p m * connB η σ p 0 1))) =
        (partialDeriv 0 (fun q => connA η σ q 1 1) p -
         partialDeriv 1 (fun q => connA η σ q 0 1) p) -
        η p 0 * connB η σ p 1 1 + η p 1 * connB η σ p 0 1 := by
      simp only [Fin.sum_univ_two] at h1 h2 h3 h4 he10 he11 he20 he21 ⊢
      have hA00 := hAdef 0 0; have hA01 := hAdef 0 1
      have hA10 := hAdef 1 0; have hA11 := hAdef 1 1
      set a01 := connA η σ p 0 1
      set a11 := connA η σ p 1 1
      set b00 := connB η σ p 0 0; set b01 := connB η σ p 0 1
      set b10 := connB η σ p 1 0; set b11 := connB η σ p 1 1
      set g110 := dualE1 η σ p 0 * a11 + dualE2 η σ p 0 * b11
      set g111 := dualE1 η σ p 1 * a11 + dualE2 η σ p 1 * b11
      set g010 := dualE1 η σ p 0 * a01 + dualE2 η σ p 0 * b01
      set g011 := dualE1 η σ p 1 * a01 + dualE2 η σ p 1 * b01
      linear_combination
        a11 * he10 + partialDeriv 0 (fun q => connA η σ q 1 1) p * h1 +
        b11 * he20 + partialDeriv 0 (fun q => connB η σ q 1 1) p * h2 -
        a01 * he11 - partialDeriv 1 (fun q => connA η σ q 0 1) p * h1 -
        b01 * he21 - partialDeriv 1 (fun q => connB η σ q 0 1) p * h2 +
        (connA η σ p 0 0 * g110 + a01 * g111 - connA η σ p 1 0 * g010 - a11 * g011) * h1 +
        (b00 * g110 + b01 * g111 - b10 * g010 - b11 * g011) * h2 +
        g110 * hA00 + g111 * hA01 - g010 * hA10 - g011 * hA11 -
        η p 0 * a11 * h3 - η p 0 * b11 * h4 +
        η p 1 * a01 * h3 + η p 1 * b01 * h4
    rw [step, hdA]
    simp only [connB, coframeDet] at hdηp ⊢
    linear_combination -σ p 1 * hdηp
  have hσR : ∑ k : Fin 2, σ p k * riemannUpper (coframeMetric η σ) p k 1 0 1 =
      coframeDet η σ p * η p 1 := by
    have h1 := hηE1 p hp; have h2 := hηE2 p hp
    have h3 := hσE1 p hp; have h4 := hσE2 p hp
    have hs10 := hd_σE1 0; have hs11 := hd_σE1 1
    have hs20 := hd_σE2 0; have hs21 := hd_σE2 1
    have hdηp := hdη p hp
    have hBdef : ∀ a b, connB η σ p a b = partialDeriv a (fun q => σ q b) p + η p a * η p b :=
      fun _ _ => rfl
    simp only [riemannUpper, hΓ_d, hΓ_p]
    have step :
        ∑ k : Fin 2, σ p k *
          (partialDeriv 0 (fun q => dualE1 η σ q k) p * connA η σ p 1 1 +
           dualE1 η σ p k * partialDeriv 0 (fun q => connA η σ q 1 1) p +
           partialDeriv 0 (fun q => dualE2 η σ q k) p * connB η σ p 1 1 +
           dualE2 η σ p k * partialDeriv 0 (fun q => connB η σ q 1 1) p -
          (partialDeriv 1 (fun q => dualE1 η σ q k) p * connA η σ p 0 1 +
           dualE1 η σ p k * partialDeriv 1 (fun q => connA η σ q 0 1) p +
           partialDeriv 1 (fun q => dualE2 η σ q k) p * connB η σ p 0 1 +
           dualE2 η σ p k * partialDeriv 1 (fun q => connB η σ q 0 1) p) +
          ∑ m : Fin 2,
            ((dualE1 η σ p k * connA η σ p 0 m + dualE2 η σ p k * connB η σ p 0 m) *
             (dualE1 η σ p m * connA η σ p 1 1 + dualE2 η σ p m * connB η σ p 1 1) -
             (dualE1 η σ p k * connA η σ p 1 m + dualE2 η σ p k * connB η σ p 1 m) *
             (dualE1 η σ p m * connA η σ p 0 1 + dualE2 η σ p m * connB η σ p 0 1))) =
        (partialDeriv 0 (fun q => connB η σ q 1 1) p -
         partialDeriv 1 (fun q => connB η σ q 0 1) p) +
        η p 0 * connA η σ p 1 1 - η p 1 * connA η σ p 0 1 := by
      simp only [Fin.sum_univ_two] at h1 h2 h3 h4 hs10 hs11 hs20 hs21 ⊢
      have hB00 := hBdef 0 0; have hB01 := hBdef 0 1
      have hB10 := hBdef 1 0; have hB11 := hBdef 1 1
      set a00 := connA η σ p 0 0; set a01 := connA η σ p 0 1
      set a10 := connA η σ p 1 0; set a11 := connA η σ p 1 1
      set b01 := connB η σ p 0 1; set b11 := connB η σ p 1 1
      set g110 := dualE1 η σ p 0 * a11 + dualE2 η σ p 0 * b11
      set g111 := dualE1 η σ p 1 * a11 + dualE2 η σ p 1 * b11
      set g010 := dualE1 η σ p 0 * a01 + dualE2 η σ p 0 * b01
      set g011 := dualE1 η σ p 1 * a01 + dualE2 η σ p 1 * b01
      linear_combination
        a11 * hs10 + partialDeriv 0 (fun q => connA η σ q 1 1) p * h3 +
        b11 * hs20 + partialDeriv 0 (fun q => connB η σ q 1 1) p * h4 -
        a01 * hs11 - partialDeriv 1 (fun q => connA η σ q 0 1) p * h3 -
        b01 * hs21 - partialDeriv 1 (fun q => connB η σ q 0 1) p * h4 +
        (a00 * g110 + a01 * g111 - a10 * g010 - a11 * g011) * h3 +
        (connB η σ p 0 0 * g110 + b01 * g111 - connB η σ p 1 0 * g010 - b11 * g011) * h4 +
        g110 * hB00 + g111 * hB01 - g010 * hB10 - g011 * hB11 +
        η p 0 * a11 * h1 + η p 0 * b11 * h2 -
        η p 1 * a01 * h1 - η p 1 * b01 * h2
    rw [step, hdB]
    simp only [connA, coframeDet] at hdηp ⊢
    linear_combination η p 1 * hdηp
  rw [gaussianCurvature, coframe_metricDet]
  have hnum : ∑ k : Fin 2, coframeMetric η σ p 0 k *
      riemannUpper (coframeMetric η σ) p k 1 0 1 = -(coframeDet η σ p) ^ 2 := by
    have hsplit : ∑ k : Fin 2, coframeMetric η σ p 0 k *
        riemannUpper (coframeMetric η σ) p k 1 0 1 =
      η p 0 * (∑ k : Fin 2, η p k * riemannUpper (coframeMetric η σ) p k 1 0 1) +
      σ p 0 * (∑ k : Fin 2, σ p k * riemannUpper (coframeMetric η σ) p k 1 0 1) := by
      simp [Fin.sum_univ_two, coframeMetric]; ring
    rw [hsplit, hηR, hσR]
    simp only [coframeDet]
    ring
  rw [hnum]
  have hD2 : coframeDet η σ p ^ 2 ≠ 0 := pow_ne_zero 2 hDp
  field_simp [hD2]

lemma contDiff_vdpField : ContDiff ℝ (⊤ : ℕ∞) vdpField := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 2 → ℝ => p 1 + p 0 - (p 0) ^ 3)
    exact ((contDiff_apply ℝ ℝ 1).add (contDiff_apply ℝ ℝ 0)).sub
      ((contDiff_apply ℝ ℝ 0).pow 3)
  · change ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 2 → ℝ => -p 0)
    exact (contDiff_apply ℝ ℝ 0).neg

lemma contDiffOn_succ_of_deriv_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ℝ} (hU : IsOpen U) {f : ℝ → E} {n : ℕ}
    (hd : ∀ t ∈ U, DifferentiableAt ℝ f t) (hdf : ContDiffOn ℝ n (deriv f) U) :
    ContDiffOn ℝ (n + 1 : ℕ) f U := by
  change ContDiffOn ℝ ((n : ℕ∞) + 1) f U
  rw [contDiffOn_succ_iff_deriv_of_isOpen hU]
  exact ⟨fun t ht => (hd t ht).differentiableWithinAt, by simp, hdf⟩

lemma solution_contDiffOn_two {γ : ℝ → Fin 2 → ℝ} {I : Set ℝ}
    (hsol : IsSolutionOn γ I) : ContDiffOn ℝ 2 γ I := by
  rcases hsol with ⟨hI, _, _, hγ⟩
  have hcont : ContinuousOn γ I :=
    fun t ht => (hγ t ht).continuousAt.continuousWithinAt
  have hd1 : ContDiffOn ℝ 1 γ I := by
    refine contDiffOn_succ_of_deriv_open hI (n := 0)
      (fun t ht => (hγ t ht).differentiableAt) ?_
    have hcongr : ContDiffOn ℝ 0 (fun t => vdpField (γ t)) I :=
      contDiffOn_zero.mpr (contDiff_vdpField.continuous.comp_continuousOn hcont)
    exact hcongr.congr (fun t ht => (hγ t ht).deriv)
  refine contDiffOn_succ_of_deriv_open hI (n := 1)
    (fun t ht => (hγ t ht).differentiableAt) ?_
  have hcongr : ContDiffOn ℝ 1 (fun t => vdpField (γ t)) I :=
    (contDiff_vdpField.of_le (by simp)).comp_contDiffOn hd1
  exact hcongr.congr (fun t ht => (hγ t ht).deriv)

/-- Main hyperbolic coframe reduction for MathOverflow 160945: a smooth function `w` and
closed 1-form `ω` on `ℝ² \ {0}` with `dw ∧ ω ≠ 0`, `dw(V) = -α w`, and `ω(V) = 1` yield a
smooth Riemannian metric of constant Gaussian curvature `-1` on `ℝ² \ {0}` for which every
Van der Pol trajectory is a geodesic. -/
theorem hyperbolic_metric_of_coframe
    (α : ℝ) (hα : 0 < α)
    (w : (Fin 2 → ℝ) → ℝ) (ω : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w puncturedPlane)
    (hω : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => ω p i) puncturedPlane)
    (hclosed : ∀ p ∈ puncturedPlane,
      partialDeriv 0 (fun q => ω q 1) p = partialDeriv 1 (fun q => ω q 0) p)
    (hdet : ∀ p ∈ puncturedPlane,
      partialDeriv 0 w p * ω p 1 - partialDeriv 1 w p * ω p 0 ≠ 0)
    (hwV : ∀ p ∈ puncturedPlane,
      ∑ i : Fin 2, partialDeriv i w p * vdpField p i = -α * w p)
    (hωV : ∀ p ∈ puncturedPlane,
      ∑ i : Fin 2, ω p i * vdpField p i = 1) :
    ∃ g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
      IsSmoothRiemannianMetricOn puncturedPlane g ∧
      AreSolutionsUnparametrizedGeodesics g ∧
      (∀ p ∈ puncturedPlane, gaussianCurvature g p ≠ 0) := by
  let hU : IsOpen puncturedPlane := isOpen_puncturedPlane
  let η : (Fin 2 → ℝ) → Fin 2 → ℝ :=
    fun p i => partialDeriv i w p + α * w p * ω p i
  let σ : (Fin 2 → ℝ) → Fin 2 → ℝ :=
    fun p i => α * ω p i
  have hη : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => η p i) puncturedPlane := fun i =>
    (contDiffOn_partialDeriv hU hw i).add ((contDiffOn_const.mul hw).mul (hω i))
  have hσ : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => σ p i) puncturedPlane := fun i =>
    contDiffOn_const.mul (hω i)
  have hD_eq : ∀ p, coframeDet η σ p =
      α * (partialDeriv 0 w p * ω p 1 - partialDeriv 1 w p * ω p 0) := by
    intro p; simp only [coframeDet, η, σ]; ring
  have hD : ∀ p ∈ puncturedPlane, coframeDet η σ p ≠ 0 := fun p hp => by
    rw [hD_eq]; exact mul_ne_zero hα.ne' (hdet p hp)
  have hdσ : ∀ p ∈ puncturedPlane,
      partialDeriv 0 (fun q => σ q 1) p = partialDeriv 1 (fun q => σ q 0) p := by
    intro p hp
    have hωd : ∀ i, DifferentiableAt ℝ (fun q => ω q i) p :=
      fun i => ((hω i).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    simp only [σ, partialDeriv_const_mul α (hωd _), hclosed p hp]
  have hdη : ∀ p ∈ puncturedPlane,
      partialDeriv 0 (fun q => η q 1) p - partialDeriv 1 (fun q => η q 0) p =
        coframeDet η σ p := by
    intro p hp
    have hnhds := hU.mem_nhds hp
    have hwat : ContDiffAt ℝ (⊤ : ℕ∞) w p := hw.contDiffAt hnhds
    have hwd : DifferentiableAt ℝ w p := hwat.differentiableAt (by simp)
    have hpdwd : ∀ i, DifferentiableAt ℝ (partialDeriv i w) p :=
      fun i => ((contDiffOn_partialDeriv hU hw i).contDiffAt hnhds).differentiableAt (by simp)
    have hωd : ∀ i, DifferentiableAt ℝ (fun q => ω q i) p :=
      fun i => ((hω i).contDiffAt hnhds).differentiableAt (by simp)
    have hαwd : DifferentiableAt ℝ (fun q => α * w q) p := hwd.const_mul α
    simp only [η]
    rw [partialDeriv_add (f₁ := partialDeriv 1 w) (f₂ := fun q => α * w q * ω q 1)
          (hpdwd 1) (hαwd.mul (hωd 1)),
        partialDeriv_add (f₁ := partialDeriv 0 w) (f₂ := fun q => α * w q * ω q 0)
          (hpdwd 0) (hαwd.mul (hωd 0)),
        partialDeriv_mul hαwd (hωd 1), partialDeriv_mul hαwd (hωd 0),
        partialDeriv_const_mul α hwd, partialDeriv_const_mul α hwd,
        partialDeriv_comm hwat 0 1, hclosed p hp, hD_eq]
    ring
  refine ⟨coframeMetric η σ, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i j
      exact ((hη i).mul (hη j)).add ((hσ i).mul (hσ j))
    · intro x _ i j
      simp only [coframeMetric, Matrix.of_apply]; ring
    · intro x hx v hv
      have hsq : ∑ i : Fin 2, ∑ j : Fin 2, coframeMetric η σ x i j * v i * v j =
          (∑ i : Fin 2, η x i * v i) ^ 2 + (∑ i : Fin 2, σ x i * v i) ^ 2 := by
        simp [Fin.sum_univ_two, coframeMetric]; ring
      rw [hsq]
      by_contra hle
      have h1 : ∑ i : Fin 2, η x i * v i = 0 := by
        nlinarith [sq_nonneg (∑ i : Fin 2, η x i * v i),
          sq_nonneg (∑ i : Fin 2, σ x i * v i)]
      have h2 : ∑ i : Fin 2, σ x i * v i = 0 := by
        nlinarith [sq_nonneg (∑ i : Fin 2, η x i * v i),
          sq_nonneg (∑ i : Fin 2, σ x i * v i)]
      simp only [Fin.sum_univ_two] at h1 h2
      have hDx : coframeDet η σ x ≠ 0 := hD x hx
      have hv0 : coframeDet η σ x * v 0 = 0 := by
        simp only [coframeDet]; linear_combination σ x 1 * h1 - η x 1 * h2
      have hv1 : coframeDet η σ x * v 1 = 0 := by
        simp only [coframeDet]; linear_combination -σ x 0 * h1 + η x 0 * h2
      apply hv
      ext i
      fin_cases i
      · exact (mul_eq_zero.mp hv0).resolve_left hDx
      · exact (mul_eq_zero.mp hv1).resolve_left hDx
  · intro I γ hsol
    refine ⟨I, id, hsol.1, Set.bijOn_id I, contDiffOn_id, fun s _ => by simp, ?_⟩
    change IsGeodesicOn puncturedPlane (coframeMetric η σ) γ I
    refine ⟨solution_contDiffOn_two hsol, hsol.2.2.1, ?_⟩
    intro s hs k
    have hI_nhds : I ∈ nhds s := hsol.1.mem_nhds hs
    have hγs : γ s ∈ puncturedPlane := hsol.2.2.1 s hs
    have hU_nhds : puncturedPlane ∈ nhds (γ s) := hU.mem_nhds hγs
    have hηd : ∀ j, DifferentiableAt ℝ (fun q => η q j) (γ s) :=
      fun j => ((hη j).contDiffAt hU_nhds).differentiableAt (by simp)
    have hσd : ∀ j, DifferentiableAt ℝ (fun q => σ q j) (γ s) :=
      fun j => ((hσ j).contDiffAt hU_nhds).differentiableAt (by simp)
    have hγ_deriv : ∀ t ∈ I, ∀ j, HasDerivAt (fun u => γ u j) (vdpField (γ t) j) t :=
      fun t ht j =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).hasFDerivAt.comp_hasDerivAt
          t (hsol.2.2.2 t ht)
    have hγ_d1 : ∀ j, deriv (fun u => γ u j) s = vdpField (γ s) j :=
      fun j => (hγ_deriv s hs j).deriv
    have hγ_d1_ev : ∀ j, (fun u => deriv (fun r => γ r j) u) =ᶠ[nhds s]
        (fun u => vdpField (γ u) j) := by
      intro j; filter_upwards [hI_nhds] with t ht using (hγ_deriv t ht j).deriv
    have hvdp_hd : ∀ j, DifferentiableAt ℝ (fun u => vdpField (γ u) j) s := by
      intro j
      have hcd : DifferentiableAt ℝ (fun q => vdpField q j) (γ s) :=
        ((contDiff_pi.mp contDiff_vdpField j).contDiffAt).differentiableAt (by simp)
      exact (hcd.hasFDerivAt.comp_hasDerivAt s (hsol.2.2.2 s hs)).differentiableAt
    have hγ_d2 : ∀ j, HasDerivAt (fun u => deriv (fun r => γ r j) u)
        (iteratedDeriv 2 (fun u => γ u j) s) s := by
      intro j
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hvdp_hd j).congr_of_eventuallyEq (hγ_d1_ev j)).hasDerivAt
    have hηV : ∀ p ∈ puncturedPlane, ∑ j : Fin 2, η p j * vdpField p j = 0 := by
      intro p hp
      have h1 := hwV p hp
      have h2 := hωV p hp
      simp only [Fin.sum_univ_two, η] at h1 h2 ⊢
      linear_combination h1 + α * w p * h2
    have hσV : ∀ p ∈ puncturedPlane, ∑ j : Fin 2, σ p j * vdpField p j = α := by
      intro p hp
      have h2 := hωV p hp
      simp only [Fin.sum_univ_two, σ] at h2 ⊢
      linear_combination α * h2
    have prod_deriv : ∀ (θ : (Fin 2 → ℝ) → Fin 2 → ℝ) (c : ℝ),
        (∀ j, DifferentiableAt ℝ (fun q => θ q j) (γ s)) →
        (∀ p ∈ puncturedPlane, ∑ j : Fin 2, θ p j * vdpField p j = c) →
        (∑ j : Fin 2, θ (γ s) j * iteratedDeriv 2 (fun u => γ u j) s) +
        (∑ i : Fin 2, ∑ j : Fin 2,
          partialDeriv i (fun q => θ q j) (γ s) *
            deriv (fun u => γ u i) s * deriv (fun u => γ u j) s) = 0 := by
      intro θ c hθd hθc
      have hsum : HasDerivAt
          (fun u => ∑ j : Fin 2, θ (γ u) j * deriv (fun r => γ r j) u)
          (∑ j : Fin 2,
            ((∑ i : Fin 2, partialDeriv i (fun q => θ q j) (γ s) * vdpField (γ s) i) *
              deriv (fun r => γ r j) s +
             θ (γ s) j * iteratedDeriv 2 (fun u => γ u j) s)) s :=
        HasDerivAt.fun_sum fun j _ =>
          (hasDerivAt_comp_fin2 (hθd j) (hsol.2.2.2 s hs)).mul (hγ_d2 j)
      have hev : (fun u => ∑ j : Fin 2, θ (γ u) j * deriv (fun r => γ r j) u) =ᶠ[nhds s]
          (fun _ => c) := by
        filter_upwards [hI_nhds] with t ht
        simp_rw [(hγ_deriv t ht _).deriv]
        exact hθc (γ t) (hsol.2.2.1 t ht)
      have h0 : ∑ j : Fin 2,
          ((∑ i : Fin 2, partialDeriv i (fun q => θ q j) (γ s) * vdpField (γ s) i) *
            deriv (fun r => γ r j) s +
           θ (γ s) j * iteratedDeriv 2 (fun u => γ u j) s) = 0 :=
        hsum.unique ((hasDerivAt_const s c).congr_of_eventuallyEq hev)
      simp only [hγ_d1, Fin.sum_univ_two] at h0 ⊢
      linarith
    have hη_eq := prod_deriv η 0 hηd hηV
    have hσ_eq := prod_deriv σ α hσd hσV
    have hηs := hηV (γ s) hγs
    have hσs := hσV (γ s) hγs
    simp only [coframe_christoffelLower hηd hσd (hdσ (γ s) hγs) (hdη (γ s) hγs),
      coframeMetric, Matrix.of_apply, connA, connB]
    simp only [hγ_d1, Fin.sum_univ_two] at hη_eq hσ_eq hηs hσs ⊢
    linear_combination
      η (γ s) k * hη_eq + σ (γ s) k * hσ_eq -
      η (γ s) k * (σ (γ s) 0 * vdpField (γ s) 0 + σ (γ s) 1 * vdpField (γ s) 1) * hηs +
      σ (γ s) k * (η (γ s) 0 * vdpField (γ s) 0 + η (γ s) 1 * vdpField (γ s) 1) * hηs
  · intro p hp
    rw [coframe_gaussianCurvature hU hη hσ hdσ hdη hD hp]
    norm_num

end Coframe

open Set Filter Topology

lemma contDiffOn_iteratedDeriv_open {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (iteratedDeriv k f) U
  | 0 => by simpa using hf
  | k + 1 => by
      rw [iteratedDeriv_succ]
      exact (contDiffOn_iteratedDeriv_open hU hf k).deriv_of_isOpen hU (by simp)

/-- Higher chain rule with explicit leading term `(deriv H y) ^ (m + 1)`: for any `m : ℕ` and
smooth `H` on an open set `V`, there exist smooth coefficient functions `c j` (`j ≤ m`) on `V`
such that for every smooth `f` on `W` (with `MapsTo H V W`) and every `y ∈ V`,
`iteratedDeriv (m + 1) (f ∘ H) y = (deriv H y) ^ (m + 1) * iteratedDeriv (m + 1) f (H y) +
  ∑ j ∈ Finset.Icc 1 m, c j y * iteratedDeriv j f (H y)`. -/
lemma iteratedDeriv_comp_split {V W : Set ℝ} (hV : IsOpen V) (hW : IsOpen W)
    {H : ℝ → ℝ} (hH : ContDiffOn ℝ (⊤ : ℕ∞) H V) (hmaps : MapsTo H V W) :
    ∀ m : ℕ, ∃ c : ℕ → ℝ → ℝ,
      (∀ j ∈ Finset.Icc 1 m, ContDiffOn ℝ (⊤ : ℕ∞) (c j) V) ∧
      ∀ (f : ℝ → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) f W → ∀ y ∈ V,
        iteratedDeriv (m + 1) (f ∘ H) y =
          (deriv H y) ^ (m + 1) * iteratedDeriv (m + 1) f (H y) +
          ∑ j ∈ Finset.Icc 1 m, c j y * iteratedDeriv j f (H y) := by
  have hHd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv H) V :=
    hH.deriv_of_isOpen hV (by simp)
  intro m
  induction m with
  | zero =>
    refine ⟨fun _ _ => 0, by simp, ?_⟩
    intro f hf y hy
    simp only [zero_add, pow_one]
    have h1 : Finset.Icc 1 0 = ∅ := by simp
    rw [h1, Finset.sum_empty, add_zero, iteratedDeriv_one, iteratedDeriv_one]
    have hfd : DifferentiableAt ℝ f (H y) :=
      (hf.contDiffAt (hW.mem_nhds (hmaps hy))).differentiableAt (by simp)
    have hHdy : DifferentiableAt ℝ H y :=
      (hH.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
    rw [deriv_comp y hfd hHdy, mul_comm]
  | succ m ih =>
    rcases ih with ⟨c, hc, hform⟩
    let dHpow : ℝ → ℝ := fun y => (deriv H y) ^ (m + 1)
    have hdHpow : ContDiffOn ℝ (⊤ : ℕ∞) dHpow V := hHd.pow (m + 1)
    let c' : ℕ → ℝ → ℝ := fun j y =>
      (if j ∈ Finset.Icc 1 m then deriv (c j) y else 0) +
      (if 2 ≤ j ∧ j ≤ m + 1 then c (j - 1) y * deriv H y else 0) +
      (if j = m + 1 then deriv dHpow y else 0)
    refine ⟨c', ?_, ?_⟩
    · intro j hj
      have h1 : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => if j ∈ Finset.Icc 1 m then deriv (c j) y else 0) V := by
        by_cases hjm : j ∈ Finset.Icc 1 m
        · simp only [hjm, ↓reduceIte]; exact (hc j hjm).deriv_of_isOpen hV (by simp)
        · simp only [hjm, ↓reduceIte]; exact contDiffOn_const
      have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => if 2 ≤ j ∧ j ≤ m + 1 then c (j - 1) y * deriv H y else 0) V := by
        by_cases hj2 : 2 ≤ j ∧ j ≤ m + 1
        · simp only [if_pos hj2]
          have hjm1 : j - 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          exact (hc (j - 1) hjm1).mul hHd
        · simp only [if_neg hj2]; exact contDiffOn_const
      have h3 : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => if j = m + 1 then deriv dHpow y else 0) V := by
        by_cases hje : j = m + 1
        · simp only [hje, ↓reduceIte]; exact hdHpow.deriv_of_isOpen hV (by simp)
        · simp only [hje, ↓reduceIte]; exact contDiffOn_const
      exact (h1.add h2).add h3
    · intro f hf y hy
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv (m + 1) (f ∘ H) =ᶠ[nhds y] fun z =>
          dHpow z * iteratedDeriv (m + 1) f (H z) +
          ∑ j ∈ Finset.Icc 1 m, c j z * iteratedDeriv j f (H z) := by
        filter_upwards [hV.mem_nhds hy] with z hz using hform f hf z hz
      rw [hev.deriv_eq]
      have hH_at : DifferentiableAt ℝ H y :=
        (hH.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
      have hfj : ∀ j : ℕ, HasDerivAt (fun z => iteratedDeriv j f (H z))
          (iteratedDeriv (j + 1) f (H y) * deriv H y) y := by
        intro j
        have hfj_sm : ContDiffOn ℝ (⊤ : ℕ∞) (iteratedDeriv j f) W :=
          contDiffOn_iteratedDeriv_open hW hf j
        have hfj_d : DifferentiableAt ℝ (iteratedDeriv j f) (H y) :=
          (hfj_sm.contDiffAt (hW.mem_nhds (hmaps hy))).differentiableAt (by simp)
        have hcomp := hfj_d.hasDerivAt.comp y hH_at.hasDerivAt
        rwa [← iteratedDeriv_succ] at hcomp
      have hlead : HasDerivAt (fun z => dHpow z * iteratedDeriv (m + 1) f (H z))
          (deriv dHpow y * iteratedDeriv (m + 1) f (H y) +
           dHpow y * (iteratedDeriv (m + 2) f (H y) * deriv H y)) y :=
        (((hdHpow.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)).hasDerivAt).mul
          (hfj (m + 1))
      have hsum : HasDerivAt
          (fun z => ∑ j ∈ Finset.Icc 1 m, c j z * iteratedDeriv j f (H z))
          (∑ j ∈ Finset.Icc 1 m,
            (deriv (c j) y * iteratedDeriv j f (H y) +
             c j y * (iteratedDeriv (j + 1) f (H y) * deriv H y))) y :=
        HasDerivAt.fun_sum fun j hj =>
          ((((hc j hj).contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)).hasDerivAt).mul
            (hfj j)
      rw [(hlead.fun_add hsum).deriv]
      have hpow : dHpow y * (iteratedDeriv (m + 2) f (H y) * deriv H y) =
          (deriv H y) ^ (m + 2) * iteratedDeriv (m + 2) f (H y) := by
        simp only [dHpow]; ring
      rw [hpow]
      have hreidx : ∑ j ∈ Finset.Icc 1 (m + 1), c' j y * iteratedDeriv j f (H y) =
          (∑ j ∈ Finset.Icc 1 m, deriv (c j) y * iteratedDeriv j f (H y)) +
          (∑ j ∈ Finset.Icc 1 m, c j y * (iteratedDeriv (j + 1) f (H y) * deriv H y)) +
          deriv dHpow y * iteratedDeriv (m + 1) f (H y) := by
        simp only [c', add_mul, Finset.sum_add_distrib]
        congr 2
        · simp only [ite_mul, zero_mul, ← Finset.sum_filter]
          congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        · have hsub : ∑ j ∈ Finset.Icc 1 (m + 1),
              (if 2 ≤ j ∧ j ≤ m + 1 then c (j - 1) y * deriv H y else 0) *
                iteratedDeriv j f (H y) =
              ∑ j ∈ Finset.Icc 2 (m + 1),
                (c (j - 1) y * deriv H y) * iteratedDeriv j f (H y) := by
            simp only [ite_mul, zero_mul, ← Finset.sum_filter]
            congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [hsub]
          refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
          · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
          · intro k hk; rw [Finset.mem_Icc] at hk
            exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj; rw [Finset.mem_Icc] at hj
            have hjs : j - 1 + 1 = j := by omega
            rw [hjs]; ring
        · simp only [ite_mul, zero_mul]
          rw [Finset.sum_eq_single (m + 1)]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exfalso; exact h (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      rw [hreidx, Finset.sum_add_distrib]
      ring

/-- Uniform Cauchy criterion for a contractive functional iteration on a set `K`:
if `H` maps `K` into `K`, `|a y| ≤ r < 1` on `K`, `u_n` is bounded on `K` for each `n`,
`u_{n+1}(y) = a(y) u_n(H y) + R_n(y)` on `K`, and `R_n` converges uniformly on `K` to a
bounded function `R`, then `u_n` converges uniformly on `K`. -/
lemma uniform_converges_of_contraction {K : Set ℝ} (hKne : K.Nonempty)
    {H a : ℝ → ℝ} (hmaps : MapsTo H K K)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ha : ∀ y ∈ K, |a y| ≤ r)
    {u R : ℕ → ℝ → ℝ} {Rlim : ℝ → ℝ}
    (hu_bdd : ∀ n, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K, |u n y| ≤ M)
    (hrec : ∀ n, ∀ y ∈ K, u (n + 1) y = a y * u n (H y) + R n y)
    (hR_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ y ∈ K, |R n y - Rlim y| ≤ ε)
    (hRlim_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K, |Rlim y| ≤ B) :
    ∃ ulim : ℝ → ℝ, TendstoUniformlyOn u ulim atTop K := by
  have hR_cauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ y ∈ K, |R m y - R n y| ≤ ε := by
    intro ε hε
    rcases hR_unif (ε / 2) (half_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hnge y hy => ?_⟩
    calc |R m y - R n y|
        = |(R m y - Rlim y) - (R n y - Rlim y)| := congrArg abs (by ring)
      _ ≤ |R m y - Rlim y| + |R n y - Rlim y| := abs_sub _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hN m hm y hy) (hN n hnge y hy)
      _ = ε := add_halves ε
  -- Uniform bound on `u n` for all `n`
  have hu_all : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ y ∈ K, |u n y| ≤ M := by
    rcases hR_unif 1 one_pos with ⟨N₀, hN₀⟩
    rcases hRlim_bdd with ⟨B₀, hB₀, hBlim⟩
    let B : ℝ := B₀ + 1
    have hRB : ∀ n ≥ N₀, ∀ y ∈ K, |R n y| ≤ B := by
      intro n hn y hy
      have h1 := hN₀ n hn y hy
      have h2 := hBlim y hy
      calc |R n y| = |(R n y - Rlim y) + Rlim y| := congrArg abs (by ring)
        _ ≤ |R n y - Rlim y| + |Rlim y| := abs_add_le _ _
        _ ≤ 1 + B₀ := add_le_add h1 h2
        _ = B := by ring
    choose Mf hMf0 hMf using hu_bdd
    let Mpre : ℝ := ∑ k ∈ Finset.range (N₀ + 1), Mf k
    have hMpre : ∀ k ≤ N₀, Mf k ≤ Mpre := fun k hk =>
      Finset.single_le_sum (fun i _ => hMf0 i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    let M : ℝ := max Mpre (B / (1 - r))
    have hM0 : 0 ≤ M := le_max_of_le_right (div_nonneg (by positivity) (by linarith))
    refine ⟨M, hM0, ?_⟩
    intro n
    by_cases hn : n ≤ N₀
    · intro y hy; exact (hMf n y hy).trans ((hMpre n hn).trans (le_max_left _ _))
    · push Not at hn
      obtain ⟨d, rfl⟩ : ∃ d, n = N₀ + d := ⟨n - N₀, by omega⟩
      clear hn
      induction d with
      | zero =>
        intro y hy
        exact (hMf N₀ y hy).trans ((hMpre N₀ le_rfl).trans (le_max_left _ _))
      | succ d ih =>
        intro y hy
        rw [← Nat.add_assoc, hrec (N₀ + d) y hy]
        have hBM : B ≤ (1 - r) * M := by
          have : B / (1 - r) ≤ M := le_max_right _ _
          rw [div_le_iff₀ (by linarith)] at this; linarith
        calc |a y * u (N₀ + d) (H y) + R (N₀ + d) y|
            ≤ |a y| * |u (N₀ + d) (H y)| + |R (N₀ + d) y| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ r * M + B :=
              add_le_add (mul_le_mul (ha y hy) (ih _ (hmaps hy)) (abs_nonneg _) hr0)
                (hRB (N₀ + d) (Nat.le_add_right _ _) y hy)
          _ ≤ r * M + (1 - r) * M := by linarith
          _ = M := by ring
  rcases hu_all with ⟨M, hM0, hM⟩
  -- Uniform Cauchy property of `u`
  have huc : UniformCauchySeqOn u atTop K := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hδ : 0 < (1 - r) * (ε / 2) := mul_pos (by linarith) (half_pos hε)
    rcases hR_cauchy ((1 - r) * (ε / 2)) hδ with ⟨N₁, hN₁⟩
    have hstep : ∀ k : ℕ, ∀ m ≥ N₁, ∀ n ≥ N₁, ∀ y ∈ K,
        |u (m + k) y - u (n + k) y| ≤ r ^ k * (2 * M) + ε / 2 := by
      intro k
      induction k with
      | zero =>
        intro m _ n _ y hy
        simp only [Nat.add_zero, pow_zero, one_mul]
        calc |u m y - u n y| ≤ |u m y| + |u n y| := abs_sub _ _
          _ ≤ M + M := add_le_add (hM m y hy) (hM n y hy)
          _ ≤ 2 * M + ε / 2 := by linarith
      | succ k ih =>
        intro m hm n hn y hy
        rw [← Nat.add_assoc m k 1, ← Nat.add_assoc n k 1, hrec (m + k) y hy, hrec (n + k) y hy]
        have heq : a y * u (m + k) (H y) + R (m + k) y -
            (a y * u (n + k) (H y) + R (n + k) y) =
            a y * (u (m + k) (H y) - u (n + k) (H y)) + (R (m + k) y - R (n + k) y) := by
          ring
        rw [heq]
        calc |a y * (u (m + k) (H y) - u (n + k) (H y)) + (R (m + k) y - R (n + k) y)|
            ≤ |a y| * |u (m + k) (H y) - u (n + k) (H y)| + |R (m + k) y - R (n + k) y| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ r * (r ^ k * (2 * M) + ε / 2) + (1 - r) * (ε / 2) :=
              add_le_add (mul_le_mul (ha y hy) (ih m hm n hn _ (hmaps hy)) (abs_nonneg _) hr0)
                (hN₁ (m + k) (by omega) (n + k) (by omega) y hy)
          _ = r ^ (k + 1) * (2 * M) + ε / 2 := by ring
    have hpow : Tendsto (fun k : ℕ => r ^ k * (2 * M)) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (2 * M)
    rcases (Metric.tendsto_atTop.mp hpow (ε / 2) (half_pos hε)) with ⟨K₀, hK₀⟩
    refine ⟨N₁ + K₀, fun m hm n hn y hy => ?_⟩
    have hmk : N₁ ≤ m - K₀ := by omega
    have hnk : N₁ ≤ n - K₀ := by omega
    have hme : m - K₀ + K₀ = m := by omega
    have hne : n - K₀ + K₀ = n := by omega
    have hs := hstep K₀ (m - K₀) hmk (n - K₀) hnk y hy
    rw [hme, hne] at hs
    have hk := hK₀ K₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr0 _) (by linarith))] at hk
    rw [Real.dist_eq]
    linarith
  let _ := hKne
  exact ⟨fun y => limUnder atTop (fun n => u n y),
    huc.tendstoUniformlyOn_of_tendsto fun y hy =>
      (huc.cauchySeq hy).tendsto_limUnder⟩

/-- Passing uniform convergence of all derivatives on an open interval to `ContDiffOn ℝ ⊤`. -/
lemma contDiffOn_top_of_iteratedDeriv_unif {a b : ℝ} (hab : a < b)
    {f : ℕ → ℝ → ℝ} {g : ℕ → ℝ → ℝ}
    (hf : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) (Ioo a b))
    (hunif : ∀ k, TendstoUniformlyOn (fun n => iteratedDeriv k (f n)) (g k) atTop (Icc a b)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (g 0) (Ioo a b) ∧
      ∀ k, ∀ y ∈ Ioo a b, iteratedDeriv k (g 0) y = g k y := by
  have hstep : ∀ k, ∀ y ∈ Ioo a b, HasDerivAt (g k) (g (k + 1) y) y := by
    intro k y hy
    have hfn : ∀ᶠ n in atTop, ∀ x ∈ Ioo a b,
        HasDerivAt (iteratedDeriv k (f n)) (iteratedDeriv (k + 1) (f n) x) x :=
      Eventually.of_forall fun n x hx => by
        rw [iteratedDeriv_succ]
        exact ((contDiffOn_iteratedDeriv_open isOpen_Ioo (hf n) k).contDiffAt
          (isOpen_Ioo.mem_nhds hx)).differentiableAt (by simp) |>.hasDerivAt
    have hpt : ∀ x ∈ Ioo a b, Tendsto (fun n => iteratedDeriv k (f n) x) atTop (nhds (g k x)) :=
      fun x hx => (hunif k).tendsto_at (Ioo_subset_Icc_self hx)
    have hdu : TendstoUniformlyOn (fun n => iteratedDeriv (k + 1) (f n)) (g (k + 1))
        atTop (Ioo a b) :=
      (hunif (k + 1)).mono Ioo_subset_Icc_self
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hdu hfn hpt hy
  have hiter : ∀ k, ∀ y ∈ Ioo a b, iteratedDeriv k (g 0) y = g k y := by
    intro k
    induction k with
    | zero => intro y _; simp
    | succ k ih =>
      intro y hy
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv k (g 0) =ᶠ[nhds y] g k := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using ih z hz
      rw [hev.deriv_eq, (hstep k y hy).deriv]
  have hcont : ∀ k, ContinuousOn (g k) (Ioo a b) := fun k y hy =>
    (hstep k y hy).continuousAt.continuousWithinAt
  have hcd : ∀ m : ℕ, ContDiffOn ℝ m (g 0) (Ioo a b) := by
    intro m
    induction m with
    | zero => exact contDiffOn_zero.mpr (hcont 0)
    | succ m _ =>
      -- prove ContDiffOn ℝ (m + 1) (g k) for all k by induction on m
      have hgen : ∀ r : ℕ, ∀ k : ℕ, ContDiffOn ℝ r (g k) (Ioo a b) := by
        intro r
        induction r with
        | zero => intro k; exact contDiffOn_zero.mpr (hcont k)
        | succ r ihr =>
          intro k
          change ContDiffOn ℝ ((r : ℕ∞) + 1) (g k) (Ioo a b)
          rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
          exact ⟨fun y hy => (hstep k y hy).differentiableAt.differentiableWithinAt, by simp,
            (ihr (k + 1)).congr (fun y hy => (hstep k y hy).deriv)⟩
      exact hgen (m + 1) 0
  let _ := hab
  exact ⟨contDiffOn_infty.mpr hcd, hiter⟩

/-- Global 1D `C^∞` Koenigs linearization and isochron cohomology on `(0, ∞)` for a smooth
orientation-preserving self-map `H` with a unique globally attracting hyperbolic fixed point
`y_* > 0` (`0 < deriv H y_* = μ < 1`). -/
theorem koenigs_linearization_and_isochron
    (H τ : ℝ → ℝ) (ystar μ : ℝ)
    (hystar : 0 < ystar) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hH_sm : ContDiffOn ℝ (⊤ : ℕ∞) H (Ioi 0))
    (hτ_sm : ContDiffOn ℝ (⊤ : ℕ∞) τ (Ioi 0))
    (hH_pos : ∀ y > 0, 0 < H y)
    (hH_dpos : ∀ y > 0, 0 < deriv H y)
    (hH_fix : H ystar = ystar)
    (hH_mu : deriv H ystar = μ)
    (hH_lt : ∀ y, 0 < y → y < ystar → y < H y)
    (hH_gt : ∀ y, ystar < y → H y < y) :
    ∃ h σ : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) h (Ioi 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) σ (Ioi 0) ∧
      (∀ y > 0, 0 < deriv h y) ∧
      (∀ y > 0, h (H y) = μ * h y) ∧
      (∀ y > 0, σ (H y) - σ y = τ y - τ ystar) := by
  -- 1. Strict monotonicity of H and global attraction H^[n] y → ystar on (0, ∞)
  have hH_mono : StrictMonoOn H (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hH_sm.continuousOn ?_
    intro x hx; rw [interior_Ioi] at hx; exact hH_dpos x hx
  have hiter_pos : ∀ n, ∀ y > 0, 0 < H^[n] y := by
    intro n; induction n with
    | zero => intro y hy; simpa
    | succ n ih => intro y hy; rw [Function.iterate_succ_apply']; exact hH_pos _ (ih y hy)
  have hiter_sm : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (H^[n]) (Ioi 0) := by
    intro n; induction n with
    | zero => exact contDiffOn_id
    | succ n ih =>
      rw [Function.iterate_succ']
      exact hH_sm.comp ih (fun y hy => hiter_pos n y hy)
  have hiter_dpos : ∀ n, ∀ y > 0, 0 < deriv (H^[n]) y := by
    intro n; induction n with
    | zero => intro y _; simp
    | succ n ih =>
      intro y hy
      rw [Function.iterate_succ']
      have hd1 : DifferentiableAt ℝ H (H^[n] y) :=
        (hH_sm.contDiffAt (isOpen_Ioi.mem_nhds (hiter_pos n y hy))).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (H^[n]) y :=
        ((hiter_sm n).contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by simp)
      rw [deriv_comp y hd1 hd2]
      exact mul_pos (hH_dpos _ (hiter_pos n y hy)) (ih y hy)
  have hiter_tendsto : ∀ y > 0, Tendsto (fun n => H^[n] y) atTop (nhds ystar) := by
    intro y hy
    rcases lt_trichotomy y ystar with hlt | heq | hgt
    · have hub : ∀ n, H^[n] y < ystar := by
        intro n; induction n with
        | zero => simpa
        | succ n ih =>
          rw [Function.iterate_succ_apply', ← hH_fix]
          exact hH_mono (hiter_pos n y hy) hystar ih
      have hmon : Monotone (fun n => H^[n] y) := monotone_nat_of_le_succ fun n => by
        rw [Function.iterate_succ_apply']
        exact (hH_lt _ (hiter_pos n y hy) (hub n)).le
      have hbdd : BddAbove (range fun n => H^[n] y) := ⟨ystar, by
        rintro _ ⟨n, rfl⟩; exact (hub n).le⟩
      have ht : Tendsto (fun n => H^[n] y) atTop (nhds (⨆ n, H^[n] y)) :=
        tendsto_atTop_ciSup hmon hbdd
      set L := ⨆ n, H^[n] y
      have hLy : y ≤ L := le_ciSup hbdd 0
      have hLpos : 0 < L := lt_of_lt_of_le hy hLy
      have hLle : L ≤ ystar := ciSup_le fun n => (hub n).le
      have hHc : ContinuousAt H L :=
        (hH_sm.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hLpos))
      have hfixL : H L = L :=
        tendsto_nhds_unique (hHc.tendsto.comp ht) (by
          have h1 := (tendsto_add_atTop_iff_nat (f := fun n => H^[n] y) 1).mpr ht
          simpa only [Function.comp_def, Function.iterate_succ_apply'] using h1)
      have hL : L = ystar := by
        by_contra hne
        exact (hH_lt L hLpos (lt_of_le_of_ne hLle hne)).ne' hfixL
      rwa [hL] at ht
    · rw [heq]; have : (fun n => H^[n] ystar) = fun _ => ystar := by
        ext n; induction n with
        | zero => rfl
        | succ n ih => simp [Function.iterate_succ_apply', ih, hH_fix]
      rw [this]; exact tendsto_const_nhds
    · have hlb : ∀ n, ystar < H^[n] y := by
        intro n; induction n with
        | zero => simpa
        | succ n ih =>
          rw [Function.iterate_succ_apply', ← hH_fix]
          exact hH_mono hystar (hiter_pos n y hy) ih
      have hanti : Antitone (fun n => H^[n] y) := antitone_nat_of_succ_le fun n => by
        rw [Function.iterate_succ_apply']
        exact (hH_gt _ (hlb n)).le
      have hbdd : BddBelow (range fun n => H^[n] y) := ⟨ystar, by
        rintro _ ⟨n, rfl⟩; exact (hlb n).le⟩
      have ht : Tendsto (fun n => H^[n] y) atTop (nhds (⨅ n, H^[n] y)) :=
        tendsto_atTop_ciInf hanti hbdd
      set L := ⨅ n, H^[n] y
      have hLge : ystar ≤ L := le_ciInf fun n => (hlb n).le
      have hLpos : 0 < L := lt_of_lt_of_le hystar hLge
      have hHc : ContinuousAt H L :=
        hH_sm.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hLpos)
      have hfixL : H L = L :=
        tendsto_nhds_unique (hHc.tendsto.comp ht) (by
          have h1 := (tendsto_add_atTop_iff_nat (f := fun n => H^[n] y) 1).mpr ht
          simpa only [Function.comp_def, Function.iterate_succ_apply'] using h1)
      have hL : L = ystar := by
        by_contra hne
        exact (hH_gt L (lt_of_le_of_ne hLge (Ne.symm hne))).ne hfixL
      rwa [hL] at ht
  -- 2. Choose contracting neighborhood K = [ystar - δ, ystar + δ] with q ∈ (μ, √μ)
  have hsqrt_gt : μ < Real.sqrt μ := by
    have h1 : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ0.le
    have h2 : Real.sqrt μ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hμ1)
    have h3 : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ0
    nlinarith
  have hsqrt_lt : Real.sqrt μ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hμ1)
  let q : ℝ := (μ + Real.sqrt μ) / 2
  have hμq : μ < q := by dsimp [q]; linarith
  have hq_sqrt : q < Real.sqrt μ := by dsimp [q]; linarith
  have hq0 : 0 < q := lt_trans hμ0 hμq
  have hq1 : q < 1 := lt_trans hq_sqrt hsqrt_lt
  let r : ℝ := μ⁻¹ * q ^ 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    dsimp [r]
    rw [inv_mul_lt_iff₀ hμ0, mul_one]
    have hsq : q ^ 2 < (Real.sqrt μ) ^ 2 := sq_lt_sq' (by linarith) hq_sqrt
    rwa [Real.sq_sqrt hμ0.le] at hsq
  have hdH_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv H) (Ioi 0) :=
    hH_sm.deriv_of_isOpen isOpen_Ioi (m := (⊤ : ℕ∞)) (by simp)
  have hdH_cont : ContinuousAt (deriv H) ystar :=
    hdH_sm.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hystar)
  rcases Metric.continuousAt_iff.mp hdH_cont (q - μ) (by linarith) with ⟨δ₁, hδ₁, hδ₁_bd⟩
  let δ : ℝ := min (ystar / 4) (δ₁ / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  let V : Set ℝ := Ioo (ystar - 2 * δ) (ystar + 2 * δ)
  let K : Set ℝ := Icc (ystar - δ) (ystar + δ)
  have hV_sub : V ⊆ Ioi 0 := fun y hy => by
    have : δ ≤ ystar / 4 := min_le_left _ _
    have := hy.1; dsimp [Ioi]; linarith
  have hKV : K ⊆ V := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hK_pos : K ⊆ Ioi 0 := hKV.trans hV_sub
  have hdH_le_q : ∀ y ∈ V, |deriv H y| ≤ q := by
    intro y hy
    have hdist : dist y ystar < δ₁ := by
      rw [Real.dist_eq, abs_lt]
      have : δ ≤ δ₁ / 2 := min_le_right _ _
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hb := hδ₁_bd hdist
    rw [hH_mu, Real.dist_eq, abs_lt] at hb
    rw [abs_of_pos (hH_dpos y (hV_sub hy))]
    linarith [hb.2]
  have hH_lip : ∀ x ∈ V, ∀ y ∈ V, |H x - H y| ≤ q * |x - y| := by
    intro x hx y hy
    have hdiff : ∀ z ∈ V, DifferentiableAt ℝ H z :=
      fun z hz => (hH_sm.contDiffAt (isOpen_Ioi.mem_nhds (hV_sub hz))).differentiableAt (by simp)
    simpa [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le hdiff
        (fun z hz => by simpa [Real.norm_eq_abs] using hdH_le_q z hz)
        (convex_Ioo _ _) hy hx
  have hystar_V : ystar ∈ V := ⟨by linarith, by linarith⟩
  have hystar_K : ystar ∈ K := ⟨by linarith, by linarith⟩
  have hmaps_V : MapsTo H V V := by
    intro y hy
    have hb := hH_lip y hy ystar hystar_V
    rw [hH_fix] at hb
    have hlt : |H y - ystar| < 2 * δ := by
      have hy2 : |y - ystar| < 2 * δ := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      nlinarith [abs_nonneg (y - ystar)]
    rw [abs_lt] at hlt
    exact ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
  have hmaps_K : MapsTo H K K := by
    intro y hy
    have hb := hH_lip y (hKV hy) ystar hystar_V
    rw [hH_fix] at hb
    have hy1 : |y - ystar| ≤ δ := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hle : |H y - ystar| ≤ δ := by nlinarith [abs_nonneg (y - ystar)]
    rw [abs_le] at hle
    exact ⟨by linarith [hle.1], by linarith [hle.2]⟩
  have hiter_dist : ∀ n, ∀ y ∈ K, |H^[n] y - ystar| ≤ q ^ n * δ := by
    intro n; induction n with
    | zero =>
      intro y hy; simp only [Function.iterate_zero_apply, pow_zero, one_mul]
      exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    | succ n ih =>
      intro y hy
      have hmem : H^[n] y ∈ K := hmaps_K.iterate n hy
      rw [Function.iterate_succ_apply', pow_succ']
      calc |H (H^[n] y) - ystar| = |H (H^[n] y) - H ystar| := by rw [hH_fix]
        _ ≤ q * |H^[n] y - ystar| := hH_lip _ (hKV hmem) _ hystar_V
        _ ≤ q * (q ^ n * δ) := mul_le_mul_of_nonneg_left (ih y hy) hq0.le
        _ = q * q ^ n * δ := by ring
  -- Second derivative bound on K for H
  have hd2H_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (deriv H)) (Ioi 0) :=
    hdH_sm.deriv_of_isOpen isOpen_Ioi (m := (⊤ : ℕ∞)) (by simp)
  rcases isCompact_Icc.exists_bound_of_continuousOn (hd2H_sm.continuousOn.mono hK_pos) with
    ⟨C₂, hC₂_raw⟩
  let L₂ : ℝ := max C₂ 0
  have hL₂0 : 0 ≤ L₂ := le_max_right _ _
  have hdH_lip : ∀ y ∈ K, |deriv H y - μ| ≤ L₂ * |y - ystar| := by
    intro y hy
    rw [← hH_mu]
    have hdiff : ∀ z ∈ K, DifferentiableAt ℝ (deriv H) z :=
      fun z hz => (hdH_sm.contDiffAt (isOpen_Ioi.mem_nhds (hK_pos hz))).differentiableAt (by simp)
    simpa [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le hdiff
        (fun z hz => (hC₂_raw z hz).trans (le_max_left _ _))
        (convex_Icc _ _) hystar_K hy
  have hH_quad : ∀ y ∈ K, |H y - ystar - μ * (y - ystar)| ≤ L₂ * |y - ystar| ^ 2 := by
    intro y hy
    let φ : ℝ → ℝ := fun z => H z - μ * z
    have hφd : ∀ z ∈ K, DifferentiableAt ℝ φ z := fun z hz =>
      ((hH_sm.contDiffAt (isOpen_Ioi.mem_nhds (hK_pos hz))).differentiableAt (by simp)).sub
        ((differentiableAt_id).const_mul μ)
    have hsub : uIcc y ystar ⊆ K := uIcc_subset_Icc hy hystar_K
    have hφbd2 : ∀ z ∈ uIcc y ystar, ‖deriv φ z‖ ≤ L₂ * |y - ystar| := by
      intro z hz
      have hzd : deriv φ z = deriv H z - μ := by
        change deriv (fun t => H t - μ * t) z = _
        have h1 : DifferentiableAt ℝ H z :=
          (hH_sm.contDiffAt (isOpen_Ioi.mem_nhds (hK_pos (hsub hz)))).differentiableAt (by simp)
        exact (h1.hasDerivAt.sub ((hasDerivAt_id z).const_mul μ)).deriv.trans (by ring)
      rw [hzd, Real.norm_eq_abs]
      have hzy : |z - ystar| ≤ |y - ystar| := by
        rw [mem_uIcc] at hz
        rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      exact (hdH_lip z (hsub hz)).trans (mul_le_mul_of_nonneg_left hzy hL₂0)
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z hz => hφd z (hsub hz)) hφbd2 (convex_uIcc y ystar)
      right_mem_uIcc left_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have heq : φ y - φ ystar = H y - ystar - μ * (y - ystar) := by
      dsimp [φ]; rw [hH_fix]; ring
    rw [heq] at hmvt
    calc |H y - ystar - μ * (y - ystar)|
        ≤ L₂ * |y - ystar| * |y - ystar| := hmvt
      _ = L₂ * |y - ystar| ^ 2 := by ring
  -- 3. Koenigs sequence hn n y = (μ⁻¹)^n * (H^[n] y - ystar)
  let hn : ℕ → ℝ → ℝ := fun n y => (μ⁻¹) ^ n * (H^[n] y - ystar)
  have hhn_sm : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (hn n) (Ioi 0) := fun n =>
    contDiffOn_const.mul ((hiter_sm n).sub contDiffOn_const)
  have hhn_rec : ∀ n y, hn (n + 1) y = μ⁻¹ * hn n (H y) := by
    intro n y; simp only [hn, Function.iterate_succ_apply, pow_succ']; ring
  -- Uniform convergence of iteratedDeriv k (hn n) on K for all k
  have hhn_unif : ∀ k : ℕ, ∃ gk : ℝ → ℝ,
      TendstoUniformlyOn (fun n => iteratedDeriv k (hn n)) gk atTop K := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 =>
        have hstep : ∀ n, ∀ y ∈ K, |hn (n + 1) y - hn n y| ≤ (μ⁻¹ * L₂ * δ ^ 2) * r ^ n := by
          intro n y hy
          have hmem : H^[n] y ∈ K := hmaps_K.iterate n hy
          have hdiff : hn (n + 1) y - hn n y =
              (μ⁻¹) ^ (n + 1) * (H (H^[n] y) - ystar - μ * (H^[n] y - ystar)) := by
            simp only [hn, Function.iterate_succ_apply', pow_succ']
            have hμne : μ ≠ 0 := hμ0.ne'
            field_simp [hμne]
          rw [hdiff, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hμ0) _)]
          calc (μ⁻¹) ^ (n + 1) * |H (H^[n] y) - ystar - μ * (H^[n] y - ystar)|
              ≤ (μ⁻¹) ^ (n + 1) * (L₂ * |H^[n] y - ystar| ^ 2) :=
                mul_le_mul_of_nonneg_left (hH_quad _ hmem) (by positivity)
            _ ≤ (μ⁻¹) ^ (n + 1) * (L₂ * (q ^ n * δ) ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left
                    (sq_le_sq' (by linarith [abs_nonneg (H^[n] y - ystar), hiter_dist n y hy])
                      (hiter_dist n y hy)) hL₂0)
                  (by positivity)
            _ = (μ⁻¹ * L₂ * δ ^ 2) * r ^ n := by dsimp [r]; ring
        have huc : UniformCauchySeqOn (fun n => iteratedDeriv 0 (hn n)) atTop K :=
          by
            rw [Metric.uniformCauchySeqOn_iff]
            intro ε hε
            let C₀ : ℝ := μ⁻¹ * L₂ * δ ^ 2 + 1
            have hC₀ : 0 < C₀ := by positivity
            have hsum_le : ∀ N d : ℕ, ∀ y ∈ K,
                |hn (N + d) y - hn N y| ≤ C₀ * r ^ N / (1 - r) := by
              intro N d y hy
              have htel : |hn (N + d) y - hn N y| ≤ C₀ * r ^ N * ((1 - r ^ d) / (1 - r)) := by
                induction d with
                | zero => simp
                | succ d ihd =>
                  calc |hn (N + (d + 1)) y - hn N y|
                      ≤ |hn (N + d) y - hn N y| + |hn (N + d + 1) y - hn (N + d) y| := by
                        have : hn (N + (d + 1)) y - hn N y =
                            (hn (N + d) y - hn N y) + (hn (N + d + 1) y - hn (N + d) y) := by
                          rw [← Nat.add_assoc]; ring
                        rw [this]; exact abs_add_le _ _
                    _ ≤ C₀ * r ^ N * ((1 - r ^ d) / (1 - r)) + C₀ * r ^ (N + d) := by
                        refine add_le_add ihd ((hstep (N + d) y hy).trans ?_)
                        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 _)
                        dsimp [C₀]; linarith
                    _ = C₀ * r ^ N * ((1 - r ^ (d + 1)) / (1 - r)) := by
                        have h1r : 1 - r ≠ 0 := by linarith
                        rw [pow_add, pow_succ]; field_simp [h1r]; ring
              refine htel.trans ?_
              have h1 : (1 - r ^ d) / (1 - r) ≤ 1 / (1 - r) :=
                div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 d]) (by linarith)
              calc C₀ * r ^ N * ((1 - r ^ d) / (1 - r))
                  ≤ C₀ * r ^ N * (1 / (1 - r)) :=
                    mul_le_mul_of_nonneg_left h1 (mul_nonneg hC₀.le (pow_nonneg hr0 N))
                _ = C₀ * r ^ N / (1 - r) := by ring
            have ht0 : Tendsto (fun N : ℕ => C₀ * r ^ N / (1 - r)) atTop (nhds 0) := by
              simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C₀).div_const
                (1 - r)
            rcases Metric.tendsto_atTop.mp ht0 (ε / 2) (half_pos hε) with ⟨N, hN⟩
            have hNbd : C₀ * r ^ N / (1 - r) < ε / 2 := by
              have h := hN N le_rfl
              rwa [Real.dist_eq,
                sub_zero,
                  abs_of_nonneg (div_nonneg (mul_nonneg hC₀.le (pow_nonneg hr0 N)) (sub_pos.mpr
                    hr1).le)] at h
            refine ⟨N, fun m hm n hnge y hy => ?_⟩
            simp only [iteratedDeriv_zero, Real.dist_eq]
            have hm1 : |hn m y - hn N y| ≤ C₀ * r ^ N / (1 - r) := by
              simpa [Nat.add_sub_of_le hm] using hsum_le N (m - N) y hy
            have hn1 : |hn n y - hn N y| ≤ C₀ * r ^ N / (1 - r) := by
              simpa [Nat.add_sub_of_le hnge] using hsum_le N (n - N) y hy
            calc |hn m y - hn n y| ≤ |hn m y - hn N y| + |hn n y - hn N y| := by
                  have : hn m y - hn n y = (hn m y - hn N y) - (hn n y - hn N y) := by ring
                  rw [this]; exact abs_sub _ _
              _ < ε := by linarith
        exact ⟨fun y => limUnder atTop (fun n => iteratedDeriv 0 (hn n) y),
          huc.tendstoUniformlyOn_of_tendsto fun y hy => (huc.cauchySeq hy).tendsto_limUnder⟩
      | 1 =>
        let A : ℝ := μ⁻¹ * L₂ * δ
        have hA0 : 0 ≤ A := by positivity
        have hd_step : ∀ n, ∀ y ∈ K,
            deriv (hn (n + 1)) y = (μ⁻¹ * deriv H (H^[n] y)) * deriv (hn n) y := by
          intro n y hy
          have h1 : DifferentiableAt ℝ (H^[n]) y :=
            ((hiter_sm n).contDiffAt (isOpen_Ioi.mem_nhds (hK_pos hy))).differentiableAt (by simp)
          have h2 : DifferentiableAt ℝ H (H^[n] y) :=
            (hH_sm.contDiffAt (isOpen_Ioi.mem_nhds (hiter_pos n y (hK_pos hy)))).differentiableAt
              (by simp)
          have hd_n : deriv (hn n) y = (μ⁻¹) ^ n * deriv (H^[n]) y := by
            dsimp [hn]; exact (((h1.hasDerivAt.sub_const ystar).const_mul ((μ⁻¹) ^ n)).deriv)
          have hd_n1 : deriv (hn (n + 1)) y = (μ⁻¹) ^ (n + 1) * deriv (H^[n + 1]) y := by
            have h3 : DifferentiableAt ℝ (H^[n + 1]) y :=
              ((hiter_sm (n + 1)).contDiffAt (isOpen_Ioi.mem_nhds (hK_pos hy))).differentiableAt
                (by simp)
            dsimp [hn]; exact (((h3.hasDerivAt.sub_const ystar).const_mul ((μ⁻¹) ^ (n + 1))).deriv)
          rw [hd_n1, hd_n, Function.iterate_succ', deriv_comp y h2 h1, pow_succ']
          ring
        have hfac : ∀ n, ∀ y ∈ K, |μ⁻¹ * deriv H (H^[n] y) - 1| ≤ A * q ^ n := by
          intro n y hy
          have heq : μ⁻¹ * deriv H (H^[n] y) - 1 = μ⁻¹ * (deriv H (H^[n] y) - μ) := by
            have : μ ≠ 0 := hμ0.ne'; field_simp [this]
          rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hμ0)]
          calc μ⁻¹ * |deriv H (H^[n] y) - μ|
              ≤ μ⁻¹ * (L₂ * |H^[n] y - ystar|) :=
                mul_le_mul_of_nonneg_left (hdH_lip _ (hmaps_K.iterate n hy)) (inv_pos.mpr hμ0).le
            _ ≤ μ⁻¹ * (L₂ * (q ^ n * δ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hiter_dist n y hy) hL₂0) (inv_pos.mpr hμ0).le
            _ = A * q ^ n := by dsimp [A]; ring
        have hd_bdd : ∀ n, ∀ y ∈ K,
            |deriv (hn n) y| ≤ Real.exp (A * ((1 - q ^ n) / (1 - q))) := by
          intro n; induction n with
          | zero =>
            intro y _; simp [hn]
          | succ n ihn =>
            intro y hy
            rw [hd_step n y hy, abs_mul]
            have hf1 : |μ⁻¹ * deriv H (H^[n] y)| ≤ Real.exp (A * q ^ n) := by
              have h := hfac n y hy
              have : |μ⁻¹ * deriv H (H^[n] y)| ≤ 1 + A * q ^ n := by
                calc |μ⁻¹ * deriv H (H^[n] y)|
                    = |1 + (μ⁻¹ * deriv H (H^[n] y) - 1)| := congrArg abs (by ring)
                  _ ≤ |1| + |μ⁻¹ * deriv H (H^[n] y) - 1| := abs_add_le _ _
                  _ ≤ 1 + A * q ^ n := by simpa using h
              exact this.trans (by linarith [Real.add_one_le_exp (A * q ^ n)])
            calc |μ⁻¹ * deriv H (H^[n] y)| * |deriv (hn n) y|
                ≤ Real.exp (A * q ^ n) * Real.exp (A * ((1 - q ^ n) / (1 - q))) :=
                  mul_le_mul hf1 (ihn y hy) (abs_nonneg _) (Real.exp_nonneg _)
              _ = Real.exp (A * ((1 - q ^ (n + 1)) / (1 - q))) := by
                  rw [← Real.exp_add]; congr 1
                  have h1q : 1 - q ≠ 0 := by linarith
                  rw [pow_succ]; field_simp [h1q]; ring
        let M₁ : ℝ := Real.exp (A / (1 - q))
        have hd_diff : ∀ n, ∀ y ∈ K,
            |deriv (hn (n + 1)) y - deriv (hn n) y| ≤ (M₁ * A + 1) * q ^ n := by
          intro n y hy
          have heq : deriv (hn (n + 1)) y - deriv (hn n) y =
              (μ⁻¹ * deriv H (H^[n] y) - 1) * deriv (hn n) y := by
            rw [hd_step n y hy]; ring
          have hM : |deriv (hn n) y| ≤ M₁ := (hd_bdd n y hy).trans (Real.exp_le_exp.mpr (by
            calc A * ((1 - q ^ n) / (1 - q))
                ≤ A * (1 / (1 - q)) := mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq0.le n)) (sub_pos.mpr
                    hq1).le) hA0
              _ = A / (1 - q) := mul_one_div A (1 - q)))
          rw [heq, abs_mul]
          calc |μ⁻¹ * deriv H (H^[n] y) - 1| * |deriv (hn n) y|
              ≤ (A * q ^ n) * M₁ := mul_le_mul (hfac n y hy) hM (abs_nonneg _) (by positivity)
            _ ≤ (M₁ * A + 1) * q ^ n := by
                have := pow_nonneg hq0.le n; nlinarith
        have huc : UniformCauchySeqOn (fun n => iteratedDeriv 1 (hn n)) atTop K := by
          rw [Metric.uniformCauchySeqOn_iff]
          intro ε hε
          let C₁ : ℝ := M₁ * A + 1
          have hC₁ : 0 ≤ C₁ := by dsimp [C₁, M₁]; positivity
          have hsum_le : ∀ N d : ℕ, ∀ y ∈ K,
              |deriv (hn (N + d)) y - deriv (hn N) y| ≤ C₁ * q ^ N / (1 - q) := by
            intro N d y hy
            have htel : |deriv (hn (N + d)) y - deriv (hn N) y| ≤
                C₁ * q ^ N * ((1 - q ^ d) / (1 - q)) := by
              induction d with
              | zero => simp
              | succ d ihd =>
                calc |deriv (hn (N + (d + 1))) y - deriv (hn N) y|
                    ≤ |deriv (hn (N + d)) y - deriv (hn N) y| +
                      |deriv (hn (N + d + 1)) y - deriv (hn (N + d)) y| := by
                      have : deriv (hn (N + (d + 1))) y - deriv (hn N) y =
                          (deriv (hn (N + d)) y - deriv (hn N) y) +
                          (deriv (hn (N + d + 1)) y - deriv (hn (N + d)) y) := by
                        rw [← Nat.add_assoc]; ring
                      rw [this]; exact abs_add_le _ _
                  _ ≤ C₁ * q ^ N * ((1 - q ^ d) / (1 - q)) + C₁ * q ^ (N + d) :=
                      add_le_add ihd (hd_diff (N + d) y hy)
                  _ = C₁ * q ^ N * ((1 - q ^ (d + 1)) / (1 - q)) := by
                      have h1q : 1 - q ≠ 0 := by linarith
                      rw [pow_add, pow_succ]; field_simp [h1q]; ring
            refine htel.trans ?_
            calc C₁ * q ^ N * ((1 - q ^ d) / (1 - q))
                ≤ C₁ * q ^ N * (1 / (1 - q)) := mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq0.le d)) (sub_pos.mpr
                    hq1).le)
                  (mul_nonneg hC₁ (pow_nonneg hq0.le N))
              _ = C₁ * q ^ N / (1 - q) := by ring
          have ht0 : Tendsto (fun N : ℕ => C₁ * q ^ N / (1 - q)) atTop (nhds 0) := by
            simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul C₁).div_const
              (1 - q)
          rcases Metric.tendsto_atTop.mp ht0 (ε / 2) (half_pos hε) with ⟨N, hN⟩
          have hNbd : C₁ * q ^ N / (1 - q) < ε / 2 := by
            have h := hN N le_rfl
            rwa [Real.dist_eq, sub_zero,
              abs_of_nonneg (by positivity)] at h
          refine ⟨N, fun m hm n hnge y hy => ?_⟩
          simp only [iteratedDeriv_one, Real.dist_eq]
          have hm1 : |deriv (hn m) y - deriv (hn N) y| ≤ C₁ * q ^ N / (1 - q) := by
            simpa [Nat.add_sub_of_le hm] using hsum_le N (m - N) y hy
          have hn1 : |deriv (hn n) y - deriv (hn N) y| ≤ C₁ * q ^ N / (1 - q) := by
            simpa [Nat.add_sub_of_le hnge] using hsum_le N (n - N) y hy
          calc |deriv (hn m) y - deriv (hn n) y|
              ≤ |deriv (hn m) y - deriv (hn N) y| + |deriv (hn n) y - deriv (hn N) y| := by
                have : deriv (hn m) y - deriv (hn n) y =
                    (deriv (hn m) y - deriv (hn N) y) - (deriv (hn n) y - deriv (hn N) y) := by
                  ring
                rw [this]; exact abs_sub _ _
            _ < ε := by linarith
        exact ⟨fun y => limUnder atTop (fun n => iteratedDeriv 1 (hn n) y),
          huc.tendstoUniformlyOn_of_tendsto fun y hy => (huc.cauchySeq hy).tendsto_limUnder⟩
      | m + 2 =>
        rcases iteratedDeriv_comp_split isOpen_Ioo isOpen_Ioo (hH_sm.mono hV_sub) hmaps_V (m + 1)
          with ⟨c, hc, hform⟩
        have hih : ∀ j : {j // j < m + 2}, ∃ gk, TendstoUniformlyOn (fun n =>
          iteratedDeriv j.1 (hn n)) gk atTop K := fun j => ih j.1 j.2
        choose gj hgj using hih
        let gprev : ℕ → ℝ → ℝ := fun j =>
          if h : j < m + 2 then gj ⟨j, h⟩ else fun _ => 0
        have hgprev_unif : ∀ j ∈ Finset.Icc 1 (m + 1),
            TendstoUniformlyOn (fun n => iteratedDeriv j (hn n)) (gprev j) atTop K := by
          intro j hj
          have hlt : j < m + 2 := by rw [Finset.mem_Icc] at hj; omega
          simpa only [gprev, dif_pos hlt] using hgj ⟨j, hlt⟩
        have hgprev_cont : ∀ j ∈ Finset.Icc 1 (m + 1), ContinuousOn (gprev j) K := fun j hj =>
          (hgprev_unif j hj).continuousOn <| Frequently.of_forall fun n =>
            ((contDiffOn_iteratedDeriv_open isOpen_Ioi (hhn_sm n) j).continuousOn).mono hK_pos
        let a : ℝ → ℝ := fun y => μ⁻¹ * (deriv H y) ^ (m + 2)
        let Rn : ℕ → ℝ → ℝ := fun n y =>
          ∑ j ∈ Finset.Icc 1 (m + 1), (μ⁻¹ * c j y) * iteratedDeriv j (hn n) (H y)
        let Rlim : ℝ → ℝ := fun y =>
          ∑ j ∈ Finset.Icc 1 (m + 1), (μ⁻¹ * c j y) * gprev j (H y)
        have ha_bd : ∀ y ∈ K, |a y| ≤ r := by
          intro y hy
          dsimp [a, r]
          rw [abs_mul, abs_of_pos (inv_pos.mpr hμ0), abs_pow]
          refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hμ0).le
          calc |deriv H y| ^ (m + 2) ≤ q ^ (m + 2) :=
                pow_le_pow_left₀ (abs_nonneg _) (hdH_le_q y (hKV hy)) _
            _ = q ^ 2 * q ^ m := by ring
            _ ≤ q ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hq0.le hq1.le) (sq_nonneg q)
            _ = q ^ 2 := mul_one _
        have hrec_k : ∀ n, ∀ y ∈ K,
            iteratedDeriv (m + 2) (hn (n + 1)) y =
              a y * iteratedDeriv (m + 2) (hn n) (H y) + Rn n y := by
          intro n y hy
          have hfn : hn (n + 1) = fun z => μ⁻¹ * (hn n ∘ H) z := funext (hhn_rec n)
          rw [hfn, iteratedDeriv_const_mul_field,
              hform (hn n) ((hhn_sm n).mono hV_sub) y (hKV hy)]
          simp only [a, Rn, mul_add, Finset.mul_sum, mul_assoc]
        have hc_bdd : ∀ j ∈ Finset.Icc 1 (m + 1), ∃ Cj : ℝ, 0 < Cj ∧
            ∀ y ∈ K, |μ⁻¹ * c j y| ≤ Cj := by
          intro j hj
          rcases isCompact_Icc.exists_bound_of_continuousOn
            ((contDiffOn_const.mul (hc j hj)).continuousOn.mono hKV) with ⟨B, hB⟩
          exact ⟨max B 0 + 1, by positivity, fun y hy =>
            (hB y hy).trans (by linarith [le_max_left B 0])⟩
        have hR_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ y ∈ K, |Rn n y - Rlim y| ≤ ε := by
          intro ε hε
          let S := Finset.Icc 1 (m + 1)
          have hScard : 0 < (S.card : ℝ) := by
            have : 1 ∈ S := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
            exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, this⟩)
          have hterm : ∀ j ∈ S, ∃ Nj, ∀ n ≥ Nj, ∀ y ∈ K,
              |(μ⁻¹ * c j y) * (iteratedDeriv j (hn n) (H y) - gprev j (H y))| ≤
                ε / S.card := by
            intro j hj
            rcases hc_bdd j hj with ⟨Cj, hCj, hCjbd⟩
            have hδj : 0 < ε / S.card / Cj := div_pos (div_pos hε hScard) hCj
            rcases (Metric.tendstoUniformlyOn_iff.mp (hgprev_unif j hj)) _ hδj |>
              eventually_atTop.mp with ⟨Nj, hNj⟩
            refine ⟨Nj, fun n hnge y hy => ?_⟩
            rw [abs_mul]
            have hd := hNj n hnge (H y) (hmaps_K hy)
            rw [Real.dist_eq, abs_sub_comm] at hd
            calc |μ⁻¹ * c j y| * |iteratedDeriv j (hn n) (H y) - gprev j (H y)|
                ≤ Cj * (ε / S.card / Cj) :=
                  mul_le_mul (hCjbd y hy) hd.le (abs_nonneg _) hCj.le
              _ = ε / S.card := mul_div_cancel₀ _ hCj.ne'
          choose Nf hNf using fun j : S => hterm j.1 j.2
          let N : ℕ := S.attach.sup Nf
          refine ⟨N, fun n hnge y hy => ?_⟩
          have hsub : Rn n y - Rlim y =
              ∑ j ∈ S.attach,
                (μ⁻¹ * c j.1 y) * (iteratedDeriv j.1 (hn n) (H y) - gprev j.1 (H y)) := by
            dsimp [Rn, Rlim]
            rw [← Finset.sum_sub_distrib, ← Finset.sum_attach S]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hsub]
          calc |∑ j ∈ S.attach,
                (μ⁻¹ * c j.1 y) * (iteratedDeriv j.1 (hn n) (H y) - gprev j.1 (H y))|
              ≤ ∑ j ∈ S.attach,
                |(μ⁻¹ * c j.1 y) * (iteratedDeriv j.1 (hn n) (H y) - gprev j.1 (H y))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ S.attach, (ε / S.card) :=
                Finset.sum_le_sum fun j hj => hNf j n (le_trans (Finset.le_sup hj) hnge) y hy
            _ = ε := by
                simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
                exact mul_div_cancel₀ ε hScard.ne'
        have hRlim_cont : ContinuousOn Rlim K :=
          continuousOn_finsetSum _ fun j hj =>
            ((contDiffOn_const.mul (hc j hj)).continuousOn.mono hKV).mul
              ((hgprev_cont j hj).comp (hH_sm.continuousOn.mono hK_pos) hmaps_K)
        have hRlim_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K, |Rlim y| ≤ B := by
          rcases isCompact_Icc.exists_bound_of_continuousOn hRlim_cont with ⟨B, hB⟩
          exact ⟨max B 0, le_max_right _ _, fun y hy => (hB y hy).trans (le_max_left _ _)⟩
        have hu_bdd : ∀ n, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K,
            |iteratedDeriv (m + 2) (hn n) y| ≤ M := by
          intro n
          rcases isCompact_Icc.exists_bound_of_continuousOn
            ((contDiffOn_iteratedDeriv_open isOpen_Ioi (hhn_sm n) (m + 2)).continuousOn.mono
              hK_pos) with ⟨B, hB⟩
          exact ⟨max B 0, le_max_right _ _, fun y hy => (hB y hy).trans (le_max_left _ _)⟩
        exact uniform_converges_of_contraction ⟨ystar, hystar_K⟩ hmaps_K hr0 hr1 ha_bd
          hu_bdd hrec_k hR_unif hRlim_bdd
  choose g hg using hhn_unif
  have hab : ystar - δ < ystar + δ := by linarith
  have ⟨hh_loc, hh_iter⟩ := contDiffOn_top_of_iteratedDeriv_unif hab
    (fun n => (hhn_sm n).mono (Ioo_subset_Icc_self.trans hK_pos)) hg
  have hh_deriv_ystar : deriv (g 0) ystar = 1 := by
    have hmem : ystar ∈ Ioo (ystar - δ) (ystar + δ) := ⟨by linarith, by linarith⟩
    have h1 : deriv (g 0) ystar = g 1 ystar := by
      rw [← iteratedDeriv_one]; exact hh_iter 1 ystar hmem
    rw [h1]
    have hpt := (hg 1).tendsto_at hystar_K
    have hconst : (fun n => iteratedDeriv 1 (hn n) ystar) = fun _ => 1 := by
      ext n; rw [iteratedDeriv_one]
      induction n with
      | zero => simp [hn]
      | succ n ihn =>
        have hfn : hn (n + 1) = fun z => μ⁻¹ * hn n (H z) := funext (hhn_rec n)
        have hd1 : DifferentiableAt ℝ (hn n) (H ystar) :=
          ((hhn_sm n).contDiffAt (isOpen_Ioi.mem_nhds (hH_fix.symm ▸ hystar))).differentiableAt
            (by simp)
        have hd2 : DifferentiableAt ℝ H ystar :=
          (hH_sm.contDiffAt (isOpen_Ioi.mem_nhds hystar)).differentiableAt (by simp)
        have hdd : HasDerivAt (fun z =>
          μ⁻¹ * hn n (H z)) (μ⁻¹ * (deriv (hn n) (H ystar) * deriv H ystar)) ystar :=
          (HasDerivAt.comp ystar hd1.hasDerivAt hd2.hasDerivAt).const_mul μ⁻¹
        rw [hfn, hdd.deriv, hH_fix, ihn, hH_mu, one_mul, inv_mul_cancel₀ hμ0.ne']
    rw [hconst] at hpt
    exact tendsto_nhds_unique hpt tendsto_const_nhds
  -- Shrink radius δ₀ ∈ (0, δ] so deriv (g 0) > 0 on (ystar - δ₀, ystar + δ₀)
  have hdg_cont : ContinuousAt (deriv (g 0)) ystar :=
    ((hh_loc.deriv_of_isOpen isOpen_Ioo (m := (⊤ : ℕ∞)) (by simp)).continuousOn).continuousAt
      (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  rcases Metric.continuousAt_iff.mp hdg_cont (1 / 2) (by norm_num) with ⟨δ₂, hδ₂, hδ₂bd⟩
  let δ₀ : ℝ := min δ (δ₂ / 2)
  have hδ₀ : 0 < δ₀ := lt_min hδ (by linarith)
  let U₀ : Set ℝ := Ioo (ystar - δ₀) (ystar + δ₀)
  have hU₀_sub : U₀ ⊆ Ioo (ystar - δ) (ystar + δ) := fun y hy =>
    ⟨by linarith [hy.1, min_le_left δ (δ₂ / 2)], by linarith [hy.2, min_le_left δ (δ₂ / 2)]⟩
  have hdg_pos : ∀ y ∈ U₀, 0 < deriv (g 0) y := by
    intro y hy
    have hd : dist y ystar < δ₂ := by
      rw [Real.dist_eq, abs_lt]
      have := min_le_right δ (δ₂ / 2)
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hb := hδ₂bd hd
    rw [hh_deriv_ystar, Real.dist_eq, abs_lt] at hb
    linarith [hb.1]
  have hg0_eq : ∀ y ∈ K, Tendsto (fun n => hn n y) atTop (nhds (g 0 y)) := fun y hy => by
    simpa [iteratedDeriv_zero] using (hg 0).tendsto_at hy
  -- Define global h on ℝ
  let h : ℝ → ℝ := fun y => limUnder atTop (fun n => hn n y)
  have hh_on_K : ∀ y ∈ K, h y = g 0 y := fun y hy => (hg0_eq y hy).limUnder_eq
  have hh_shift : ∀ N, ∀ y > 0, H^[N] y ∈ K → h y = (μ⁻¹) ^ N * g 0 (H^[N] y) := by
    intro N y hy hmem
    have ht : Tendsto (fun n => hn (n + N) y) atTop (nhds ((μ⁻¹) ^ N * g 0 (H^[N] y))) := by
      have heq : (fun n => hn (n + N) y) = fun n => (μ⁻¹) ^ N * hn n (H^[N] y) := by
        ext n; simp only [hn, Function.iterate_add_apply, pow_add]; ring
      rw [heq]
      exact (hg0_eq _ hmem).const_mul _
    exact ((tendsto_add_atTop_iff_nat N).mp ht).limUnder_eq
  have hh_sm : ContDiffOn ℝ (⊤ : ℕ∞) h (Ioi 0) := by
    intro y hy
    rcases (Metric.tendsto_atTop.mp (hiter_tendsto y hy) δ₀ hδ₀) with ⟨N, hN⟩
    have hNy : H^[N] y ∈ U₀ := by
      have hb := hN N le_rfl; rw [Real.dist_eq, abs_lt] at hb
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hopen : IsOpen (Ioi (0 : ℝ) ∩ (H^[N]) ⁻¹' U₀) :=
      (hiter_sm N).continuousOn.isOpen_inter_preimage isOpen_Ioi isOpen_Ioo
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (μ⁻¹) ^ N * g 0 (H^[N] z)) y :=
      contDiffAt_const.mul <|
        (hh_loc.contDiffAt (isOpen_Ioo.mem_nhds (hU₀_sub hNy))).comp y
          ((hiter_sm N).contDiffAt (isOpen_Ioi.mem_nhds hy))
    have hev : (fun z => (μ⁻¹) ^ N * g 0 (H^[N] z)) =ᶠ[nhds y] h := by
      filter_upwards [hopen.mem_nhds ⟨hy, hNy⟩] with z ⟨hz, hNz⟩
      exact (hh_shift N z hz (Ioo_subset_Icc_self (hU₀_sub hNz))).symm
    exact (hcomp.congr_of_eventuallyEq hev.symm).contDiffWithinAt
  have hh_dpos : ∀ y > 0, 0 < deriv h y := by
    intro y hy
    rcases (Metric.tendsto_atTop.mp (hiter_tendsto y hy) δ₀ hδ₀) with ⟨N, hN⟩
    have hNy : H^[N] y ∈ U₀ := by
      have hb := hN N le_rfl; rw [Real.dist_eq, abs_lt] at hb
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hopen : IsOpen (Ioi (0 : ℝ) ∩ (H^[N]) ⁻¹' U₀) :=
      (hiter_sm N).continuousOn.isOpen_inter_preimage isOpen_Ioi isOpen_Ioo
    have hev : h =ᶠ[nhds y] (fun z => (μ⁻¹) ^ N * g 0 (H^[N] z)) := by
      filter_upwards [hopen.mem_nhds ⟨hy, hNy⟩] with z ⟨hz, hNz⟩
      exact hh_shift N z hz (Ioo_subset_Icc_self (hU₀_sub hNz))
    have hd1 : DifferentiableAt ℝ (g 0) (H^[N] y) :=
      (hh_loc.contDiffAt (isOpen_Ioo.mem_nhds (hU₀_sub hNy))).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (H^[N]) y :=
      ((hiter_sm N).contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by simp)
    have hdd : HasDerivAt (fun z =>
      (μ⁻¹) ^ N * g 0 (H^[N] z)) ((μ⁻¹) ^ N * (deriv (g 0) (H^[N] y) * deriv (H^[N]) y)) y :=
      (HasDerivAt.comp y hd1.hasDerivAt hd2.hasDerivAt).const_mul ((μ⁻¹) ^ N)
    rw [hev.deriv_eq, hdd.deriv]
    exact mul_pos (by positivity) (mul_pos (hdg_pos _ hNy) (hiter_dpos N y hy))
  have hh_feq : ∀ y > 0, h (H y) = μ * h y := by
    intro y hy
    rcases (Metric.tendsto_atTop.mp (hiter_tendsto y hy) δ₀ hδ₀) with ⟨N, hN⟩
    have hNy : H^[N] y ∈ K := by
      have hb := hN N le_rfl; rw [Real.dist_eq, abs_lt] at hb
      exact Ioo_subset_Icc_self (hU₀_sub ⟨by linarith [hb.1], by linarith [hb.2]⟩)
    have hN1 : H^[N + 1] y ∈ K := by
      rw [Function.iterate_succ_apply']; exact hmaps_K hNy
    have h1 := hh_shift (N + 1) y hy hN1
    have h2 : H^[N] (H y) = H^[N + 1] y := (Function.iterate_succ_apply H N y).symm
    have h3 := hh_shift N (H y) (hH_pos y hy) (by rwa [h2])
    rw [h3, h2, h1, pow_succ']
    have hμne : μ ≠ 0 := hμ0.ne'
    field_simp [hμne]
  -- 4. Isochron sequence sn n y = -∑ j ∈ range n, (τ (H^[j] y) - τ ystar)
  let T₀ : ℝ := τ ystar
  let sn : ℕ → ℝ → ℝ := fun n y => -(∑ j ∈ Finset.range n, (τ (H^[j] y) - T₀))
  have hsn_sm : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (sn n) (Ioi 0) := fun n =>
    (ContDiffOn.sum fun j _ =>
      (hτ_sm.comp (hiter_sm j) (fun y hy => hiter_pos j y hy)).sub contDiffOn_const).neg
  have hsn_rec : ∀ n y, sn (n + 1) y = sn n (H y) - (τ y - T₀) := by
    intro n y
    dsimp [sn]
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    ring
  -- Lipschitz bound on τ on K
  rcases isCompact_Icc.exists_bound_of_continuousOn
    ((hτ_sm.deriv_of_isOpen isOpen_Ioi (m :=
      (⊤ : ℕ∞)) (by simp)).continuousOn.mono hK_pos) with ⟨Cτ, hCτ⟩
  let Lτ : ℝ := max Cτ 0 + 1
  have hτ_lip : ∀ y ∈ K, |τ y - T₀| ≤ Lτ * |y - ystar| := by
    intro y hy
    have hdiff : ∀ z ∈ K, DifferentiableAt ℝ τ z :=
      fun z hz => (hτ_sm.contDiffAt (isOpen_Ioi.mem_nhds (hK_pos hz))).differentiableAt (by simp)
    simpa [Real.norm_eq_abs, T₀] using
      Convex.norm_image_sub_le_of_norm_deriv_le hdiff
        (fun z hz => (hCτ z hz).trans (by dsimp [Lτ]; linarith [le_max_left Cτ 0]))
        (convex_Icc _ _) hystar_K hy
  have hsn_unif : ∀ k : ℕ, ∃ sk : ℝ → ℝ,
      TendstoUniformlyOn (fun n => iteratedDeriv k (sn n)) sk atTop K := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 =>
        have hstep : ∀ n, ∀ y ∈ K, |sn (n + 1) y - sn n y| ≤ (Lτ * δ) * q ^ n := by
          intro n y hy
          have heq : sn (n + 1) y - sn n y = -(τ (H^[n] y) - T₀) := by
            simp only [sn, Finset.sum_range_succ]; ring
          rw [heq, abs_neg]
          calc |τ (H^[n] y) - T₀|
              ≤ Lτ * |H^[n] y - ystar| := hτ_lip _ (hmaps_K.iterate n hy)
            _ ≤ Lτ * (q ^ n * δ) :=
                mul_le_mul_of_nonneg_left (hiter_dist n y hy) (by positivity)
            _ = (Lτ * δ) * q ^ n := by ring
        have huc : UniformCauchySeqOn (fun n => iteratedDeriv 0 (sn n)) atTop K := by
          rw [Metric.uniformCauchySeqOn_iff]
          intro ε hε
          let C₀ : ℝ := Lτ * δ
          have hC₀q : 0 ≤ C₀ := by dsimp [C₀, Lτ]; positivity
          have hsum_le : ∀ N d : ℕ, ∀ y ∈ K,
              |sn (N + d) y - sn N y| ≤ C₀ * q ^ N / (1 - q) := by
            intro N d y hy
            have htel : |sn (N + d) y - sn N y| ≤ C₀ * q ^ N * ((1 - q ^ d) / (1 - q)) := by
              induction d with
              | zero => simp
              | succ d ihd =>
                calc |sn (N + (d + 1)) y - sn N y|
                    ≤ |sn (N + d) y - sn N y| + |sn (N + d + 1) y - sn (N + d) y| := by
                      have : sn (N + (d + 1)) y - sn N y =
                          (sn (N + d) y - sn N y) + (sn (N + d + 1) y - sn (N + d) y) := by
                        rw [← Nat.add_assoc]; ring
                      rw [this]; exact abs_add_le _ _
                  _ ≤ C₀ * q ^ N * ((1 - q ^ d) / (1 - q)) + C₀ * q ^ (N + d) :=
                      add_le_add ihd (hstep (N + d) y hy)
                  _ = C₀ * q ^ N * ((1 - q ^ (d + 1)) / (1 - q)) := by
                      have h1q : 1 - q ≠ 0 := by linarith
                      rw [pow_add, pow_succ]; field_simp [h1q]; ring
            refine htel.trans ?_
            calc C₀ * q ^ N * ((1 - q ^ d) / (1 - q))
                ≤ C₀ * q ^ N * (1 / (1 - q)) := mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq0.le d)) (sub_pos.mpr
                    hq1).le)
                  (mul_nonneg hC₀q (pow_nonneg hq0.le N))
              _ = C₀ * q ^ N / (1 - q) := by ring
          have ht0 : Tendsto (fun N : ℕ => C₀ * q ^ N / (1 - q)) atTop (nhds 0) := by
            simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul C₀).div_const
              (1 - q)
          rcases Metric.tendsto_atTop.mp ht0 (ε / 2) (half_pos hε) with ⟨N, hN⟩
          have hNbd : C₀ * q ^ N / (1 - q) < ε / 2 := by
            have h := hN N le_rfl
            rwa [Real.dist_eq, sub_zero,
              abs_of_nonneg (by positivity)] at h
          refine ⟨N, fun m hm n hnge y hy => ?_⟩
          simp only [iteratedDeriv_zero, Real.dist_eq]
          have hm1 : |sn m y - sn N y| ≤ C₀ * q ^ N / (1 - q) := by
            simpa [Nat.add_sub_of_le hm] using hsum_le N (m - N) y hy
          have hn1 : |sn n y - sn N y| ≤ C₀ * q ^ N / (1 - q) := by
            simpa [Nat.add_sub_of_le hnge] using hsum_le N (n - N) y hy
          calc |sn m y - sn n y| ≤ |sn m y - sn N y| + |sn n y - sn N y| := by
                have : sn m y - sn n y = (sn m y - sn N y) - (sn n y - sn N y) := by ring
                rw [this]; exact abs_sub _ _
            _ < ε := by linarith
        exact ⟨fun y => limUnder atTop (fun n => iteratedDeriv 0 (sn n) y),
          huc.tendstoUniformlyOn_of_tendsto fun y hy => (huc.cauchySeq hy).tendsto_limUnder⟩
      | m + 1 =>
        rcases iteratedDeriv_comp_split isOpen_Ioo isOpen_Ioo (hH_sm.mono hV_sub) hmaps_V m
          with ⟨c, hc, hform⟩
        have hih : ∀ j : {j // j < m + 1}, ∃ sk, TendstoUniformlyOn (fun n =>
          iteratedDeriv j.1 (sn n)) sk atTop K := fun j => ih j.1 j.2
        choose sj hsj using hih
        let sprev : ℕ → ℝ → ℝ := fun j =>
          if h : j < m + 1 then sj ⟨j, h⟩ else fun _ => 0
        have hsprev_unif : ∀ j ∈ Finset.Icc 1 m,
            TendstoUniformlyOn (fun n => iteratedDeriv j (sn n)) (sprev j) atTop K := by
          intro j hj
          have hlt : j < m + 1 := by rw [Finset.mem_Icc] at hj; omega
          simpa only [sprev, dif_pos hlt] using hsj ⟨j, hlt⟩
        have hsprev_cont : ∀ j ∈ Finset.Icc 1 m, ContinuousOn (sprev j) K := fun j hj =>
          (hsprev_unif j hj).continuousOn <| Frequently.of_forall fun n =>
            ((contDiffOn_iteratedDeriv_open isOpen_Ioi (hsn_sm n) j).continuousOn).mono hK_pos
        let a : ℝ → ℝ := fun y => (deriv H y) ^ (m + 1)
        let dτ : ℝ → ℝ := fun y => iteratedDeriv (m + 1) (fun z => τ z - T₀) y
        have hdτ_cont : ContinuousOn dτ K :=
          ((contDiffOn_iteratedDeriv_open isOpen_Ioi (hτ_sm.sub contDiffOn_const) (m +
            1)).continuousOn).mono hK_pos
        let Rn : ℕ → ℝ → ℝ := fun n y =>
          (∑ j ∈ Finset.Icc 1 m, c j y * iteratedDeriv j (sn n) (H y)) - dτ y
        let Rlim : ℝ → ℝ := fun y =>
          (∑ j ∈ Finset.Icc 1 m, c j y * sprev j (H y)) - dτ y
        have ha_bd : ∀ y ∈ K, |a y| ≤ q := by
          intro y hy
          dsimp [a]; rw [abs_pow]
          calc |deriv H y| ^ (m + 1) ≤ q ^ (m + 1) :=
                pow_le_pow_left₀ (abs_nonneg _) (hdH_le_q y (hKV hy)) _
            _ = q * q ^ m := by ring
            _ ≤ q * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hq0.le hq1.le) hq0.le
            _ = q := mul_one _
        have hrec_k : ∀ n, ∀ y ∈ K,
            iteratedDeriv (m + 1) (sn (n + 1)) y =
              a y * iteratedDeriv (m + 1) (sn n) (H y) + Rn n y := by
          intro n y hy
          have hfn : sn (n + 1) = fun z => (sn n ∘ H) z - (τ z - T₀) := funext (hsn_rec n)
          have hc1 : ContDiffAt ℝ (m + 1) (sn n ∘ H) y :=
            ((((hsn_sm n).comp hH_sm (fun z hz => hH_pos z hz)).contDiffAt
              (isOpen_Ioi.mem_nhds (hK_pos hy))).of_le (WithTop.coe_le_coe.mpr le_top))
          have hc2 : ContDiffAt ℝ (m + 1) (fun z => τ z - T₀) y :=
            (((hτ_sm.sub contDiffOn_const).contDiffAt
              (isOpen_Ioi.mem_nhds (hK_pos hy))).of_le (WithTop.coe_le_coe.mpr le_top))
          have hfn' : sn (n + 1) = (sn n ∘ H) - (fun z => τ z - T₀) := funext (hsn_rec n)
          rw [hfn', iteratedDeriv_sub hc1 hc2,
              hform (sn n) ((hsn_sm n).mono hV_sub) y (hKV hy)]
          dsimp [a, Rn, dτ]; ring
        have hR_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ y ∈ K, |Rn n y - Rlim y| ≤ ε := by
          intro ε hε
          by_cases hm0 : m = 0
          · refine ⟨0, fun n _ y _ => ?_⟩
            subst hm0; have h0 : Rn n y - Rlim y = 0 := by simp [Rn, Rlim]
            rw [h0, abs_zero]; exact hε.le
          · let S := Finset.Icc 1 m
            have hScard : 0 < (S.card : ℝ) :=
              Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩)
            have hterm : ∀ j ∈ S, ∃ Nj, ∀ n ≥ Nj, ∀ y ∈ K,
                |c j y * (iteratedDeriv j (sn n) (H y) - sprev j (H y))| ≤ ε / S.card := by
              intro j hj
              rcases isCompact_Icc.exists_bound_of_continuousOn
                ((hc j hj).continuousOn.mono hKV) with ⟨B, hB⟩
              let Cj : ℝ := max B 0 + 1
              have hCj : 0 < Cj := by positivity
              rcases (Metric.tendstoUniformlyOn_iff.mp (hsprev_unif j hj))
                (ε / S.card / Cj) (div_pos (div_pos hε hScard) hCj) |>
                eventually_atTop.mp with ⟨Nj, hNj⟩
              refine ⟨Nj, fun n hnge y hy => ?_⟩
              rw [abs_mul]
              have hd := hNj n hnge (H y) (hmaps_K hy)
              rw [Real.dist_eq, abs_sub_comm] at hd
              calc |c j y| * |iteratedDeriv j (sn n) (H y) - sprev j (H y)|
                  ≤ Cj * (ε / S.card / Cj) :=
                    mul_le_mul ((hB y hy).trans (by dsimp [Cj]; linarith [le_max_left B 0]))
                      hd.le (abs_nonneg _) hCj.le
                _ = ε / S.card := mul_div_cancel₀ _ hCj.ne'
            choose Nf hNf using fun j : S => hterm j.1 j.2
            refine ⟨S.attach.sup Nf, fun n hnge y hy => ?_⟩
            have hsub : Rn n y - Rlim y =
                ∑ j ∈ S.attach, c j.1 y * (iteratedDeriv j.1 (sn n) (H y) - sprev j.1 (H y)) := by
              dsimp [Rn, Rlim]
              rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, ← Finset.sum_attach S]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [hsub]
            calc |∑ j ∈ S.attach, c j.1 y * (iteratedDeriv j.1 (sn n) (H y) - sprev j.1 (H y))|
                ≤ ∑ j ∈ S.attach, |c j.1 y * (iteratedDeriv j.1 (sn n) (H y) - sprev j.1 (H y))| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j ∈ S.attach, (ε / S.card) :=
                  Finset.sum_le_sum fun j hj => hNf j n (le_trans (Finset.le_sup hj) hnge) y hy
              _ = ε := by
                  simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
                  exact mul_div_cancel₀ ε hScard.ne'
        have hRlim_cont : ContinuousOn Rlim K :=
          (continuousOn_finsetSum _ fun j hj =>
            ((hc j hj).continuousOn.mono hKV).mul
              ((hsprev_cont j hj).comp (hH_sm.continuousOn.mono hK_pos) hmaps_K)).sub hdτ_cont
        have hRlim_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K, |Rlim y| ≤ B := by
          rcases isCompact_Icc.exists_bound_of_continuousOn hRlim_cont with ⟨B, hB⟩
          exact ⟨max B 0, le_max_right _ _, fun y hy => (hB y hy).trans (le_max_left _ _)⟩
        have hu_bdd : ∀ n, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K,
            |iteratedDeriv (m + 1) (sn n) y| ≤ M := by
          intro n
          rcases isCompact_Icc.exists_bound_of_continuousOn
            ((contDiffOn_iteratedDeriv_open isOpen_Ioi (hsn_sm n) (m + 1)).continuousOn.mono
              hK_pos) with ⟨B, hB⟩
          exact ⟨max B 0, le_max_right _ _, fun y hy => (hB y hy).trans (le_max_left _ _)⟩
        exact uniform_converges_of_contraction ⟨ystar, hystar_K⟩ hmaps_K hq0.le hq1 ha_bd
          hu_bdd hrec_k hR_unif hRlim_bdd
  choose sk hsk using hsn_unif
  have ⟨hσ_loc, _⟩ := contDiffOn_top_of_iteratedDeriv_unif hab
    (fun n => (hsn_sm n).mono (Ioo_subset_Icc_self.trans hK_pos)) hsk
  have hsk0 : ∀ y ∈ K, Tendsto (fun n => sn n y) atTop (nhds (sk 0 y)) := fun y hy => by
    simpa [iteratedDeriv_zero] using (hsk 0).tendsto_at hy
  let σ : ℝ → ℝ := fun y => limUnder atTop (fun n => sn n y)
  have hσ_shift : ∀ N, ∀ y > 0, H^[N] y ∈ K →
      σ y = sk 0 (H^[N] y) - ∑ j ∈ Finset.range N, (τ (H^[j] y) - T₀) := by
    intro N y hy hmem
    have ht : Tendsto (fun n => sn (n + N) y) atTop
        (nhds (sk 0 (H^[N] y) - ∑ j ∈ Finset.range N, (τ (H^[j] y) - T₀))) := by
      have heq : (fun n => sn (n + N) y) = fun n =>
          sn n (H^[N] y) - ∑ j ∈ Finset.range N, (τ (H^[j] y) - T₀) := by
        ext n; simp only [sn, add_comm n N, Finset.sum_range_add]
        have hcomm : ∀ x, H^[N + x] y = H^[x] (H^[N] y) := fun x => by
          rw [add_comm, Function.iterate_add_apply]
        simp_rw [hcomm]; ring
      rw [heq]
      exact (hsk0 _ hmem).sub_const _
    exact ((tendsto_add_atTop_iff_nat N).mp ht).limUnder_eq
  have hσ_sm : ContDiffOn ℝ (⊤ : ℕ∞) σ (Ioi 0) := by
    intro y hy
    rcases (Metric.tendsto_atTop.mp (hiter_tendsto y hy) δ hδ) with ⟨N, hN⟩
    have hNy : H^[N] y ∈ Ioo (ystar - δ) (ystar + δ) := by
      have hb := hN N le_rfl; rw [Real.dist_eq, abs_lt] at hb
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hopen : IsOpen (Ioi (0 : ℝ) ∩ (H^[N]) ⁻¹' Ioo (ystar - δ) (ystar + δ)) :=
      (hiter_sm N).continuousOn.isOpen_inter_preimage isOpen_Ioi isOpen_Ioo
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun z => sk 0 (H^[N] z) - ∑ j ∈ Finset.range N, (τ (H^[j] z) - T₀)) y :=
      ((hσ_loc.contDiffAt (isOpen_Ioo.mem_nhds hNy)).comp y
        ((hiter_sm N).contDiffAt (isOpen_Ioi.mem_nhds hy))).sub
      (ContDiffAt.sum fun j _ =>
        ((hτ_sm.contDiffAt (isOpen_Ioi.mem_nhds (hiter_pos j y hy))).comp y
          ((hiter_sm j).contDiffAt (isOpen_Ioi.mem_nhds hy))).sub contDiffAt_const)
    have hev : (fun z => sk 0 (H^[N] z) - ∑ j ∈ Finset.range N, (τ (H^[j] z) - T₀)) =ᶠ[nhds y]
        σ := by
      filter_upwards [hopen.mem_nhds ⟨hy, hNy⟩] with z ⟨hz, hNz⟩
      exact (hσ_shift N z hz (Ioo_subset_Icc_self hNz)).symm
    exact (hcomp.congr_of_eventuallyEq hev.symm).contDiffWithinAt
  have hσ_feq : ∀ y > 0, σ (H y) - σ y = τ y - T₀ := by
    intro y hy
    rcases (Metric.tendsto_atTop.mp (hiter_tendsto y hy) δ hδ) with ⟨N, hN⟩
    have hNy : H^[N] y ∈ K := by
      have hb := hN N le_rfl; rw [Real.dist_eq, abs_lt] at hb
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hN1 : H^[N + 1] y ∈ K := by
      rw [Function.iterate_succ_apply']; exact hmaps_K hNy
    have h1 := hσ_shift (N + 1) y hy hN1
    have h2 : H^[N] (H y) = H^[N + 1] y := (Function.iterate_succ_apply H N y).symm
    have h3 := hσ_shift N (H y) (hH_pos y hy) (by rwa [h2])
    rw [h3, h2, h1, Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    ring
  exact ⟨h, σ, hh_sm, hσ_sm, hh_dpos, hh_feq, hσ_feq⟩

open Set Filter Topology MeasureTheory

/-- Van der Pol vector field `p ↦ (p 1 + p 0 - (p 0)^3, -p 0)`. -/
noncomputable def vdp (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p 1 + p 0 - (p 0) ^ 3, -p 0]

lemma vdp_zero : vdp 0 = 0 := by
  ext i; fin_cases i <;> simp [vdp]

lemma vdp_neg (p : Fin 2 → ℝ) : vdp (-p) = -vdp p := by
  ext i; fin_cases i
  · simp [vdp]; ring
  · simp [vdp]

lemma vdp_eq_zero_iff (p : Fin 2 → ℝ) : vdp p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [vdp, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
    have hp0 : p 0 = 0 := by linarith
    have hp1 : p 1 = 0 := by rw [hp0] at h0; linarith
    ext i; fin_cases i <;> assumption
  · rintro rfl; exact vdp_zero

lemma contDiff_vdp : ContDiff ℝ (⊤ : ℕ∞) vdp := by
  rw [contDiff_pi]; intro i; fin_cases i
  · exact ((contDiff_apply ℝ ℝ 1).add (contDiff_apply ℝ ℝ 0)).sub
      ((contDiff_apply ℝ ℝ 0).pow 3)
  · exact (contDiff_apply ℝ ℝ 0).neg

/-- Explicit Lipschitz constant `2 + 3 * R ^ 2` of `vdp` on `Metric.closedBall 0 R`. -/
def vdpLip (R : ℝ) : NNReal := ⟨2 + 3 * R ^ 2, by positivity⟩

lemma vdp_lipschitzOnWith (R : ℝ) (hR : 0 ≤ R) :
    LipschitzOnWith (vdpLip R) vdp (Metric.closedBall 0 R) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro p hp q hq
  have hp0 : |p 0| ≤ R := by
    have : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
    exact (norm_le_pi_norm p 0).trans this
  have hq0 : |q 0| ≤ R := by
    have : ‖q‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hq
    exact (norm_le_pi_norm q 0).trans this
  have hnorm : ∀ i : Fin 2, |p i - q i| ≤ ‖p - q‖ := fun i => norm_le_pi_norm (p - q) i
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |(p 1 + p 0 - p 0 ^ 3) - (q 1 + q 0 - q 0 ^ 3)| ≤ _
    have heq : (p 1 + p 0 - p 0 ^ 3) - (q 1 + q 0 - q 0 ^ 3) =
        (p 1 - q 1) + (p 0 - q 0) * (1 - (p 0 ^ 2 + p 0 * q 0 + q 0 ^ 2)) := by ring
    rw [heq]
    have hbd : |1 - (p 0 ^ 2 + p 0 * q 0 + q 0 ^ 2)| ≤ 1 + 3 * R ^ 2 := by
      have hp2 : p 0 ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [(abs_le.mp hp0).1]) (abs_le.mp hp0).2
      have hq2 : q 0 ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [(abs_le.mp hq0).1]) (abs_le.mp hq0).2
      have hpq : |p 0 * q 0| ≤ R ^ 2 := by
        rw [abs_mul]; nlinarith [abs_nonneg (p 0), abs_nonneg (q 0)]
      rw [abs_le] at hpq ⊢
      constructor <;> nlinarith [sq_nonneg (p 0), sq_nonneg (q 0)]
    calc |(p 1 - q 1) + (p 0 - q 0) * (1 - (p 0 ^ 2 + p 0 * q 0 + q 0 ^ 2))|
        ≤ |p 1 - q 1| + |p 0 - q 0| * |1 - (p 0 ^ 2 + p 0 * q 0 + q 0 ^ 2)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ ‖p - q‖ + ‖p - q‖ * (1 + 3 * R ^ 2) :=
          add_le_add (hnorm 1)
            (mul_le_mul (hnorm 0) hbd (abs_nonneg _) (by positivity))
      _ = (vdpLip R : ℝ) * ‖p - q‖ := by change _ = (2 + 3 * R ^ 2) * ‖p - q‖; ring
  · change |-p 0 - -q 0| ≤ _
    have : -p 0 - -q 0 = -(p 0 - q 0) := by ring
    rw [this, abs_neg]
    calc |p 0 - q 0| ≤ 1 * ‖p - q‖ := by simpa using hnorm 0
      _ ≤ (vdpLip R : ℝ) * ‖p - q‖ :=
          mul_le_mul_of_nonneg_right (by
            change (1 : ℝ) ≤ 2 + 3 * R ^ 2; nlinarith [sq_nonneg R]) (norm_nonneg _)

lemma vdp_norm_le (R : ℝ) (hR : 0 ≤ R) {p : Fin 2 → ℝ} (hp : p ∈ Metric.closedBall 0 R) :
    ‖vdp p‖ ≤ (vdpLip R : ℝ) * R := by
  have h := (vdp_lipschitzOnWith R hR).norm_sub_le hp (Metric.mem_closedBall_self hR)
  simpa [vdp_zero] using h.trans (mul_le_mul_of_nonneg_left
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hp) (vdpLip R).2)

lemma ode_unique_right {a b : ℝ} (K : NNReal) (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (S : Set (Fin 2 → ℝ))
    (hlip : LipschitzOnWith K F S) {γ₁ γ₂ : ℝ → Fin 2 → ℝ}
    (hc₁ : ContinuousOn γ₁ (Icc a b)) (hc₂ : ContinuousOn γ₂ (Icc a b))
    (hd₁ : ∀ t ∈ Ico a b, HasDerivWithinAt γ₁ (F (γ₁ t)) (Ici t) t)
    (hd₂ : ∀ t ∈ Ico a b, HasDerivWithinAt γ₂ (F (γ₂ t)) (Ici t) t)
    (hm₁ : ∀ t ∈ Ico a b, γ₁ t ∈ S) (hm₂ : ∀ t ∈ Ico a b, γ₂ t ∈ S)
    (hinit : γ₁ a = γ₂ a) :
    EqOn γ₁ γ₂ (Icc a b) := by
  have hbd := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun t => γ₁ t - γ₂ t) (f' := fun t => F (γ₁ t) - F (γ₂ t))
    (δ := 0) (K := K) (ε := 0)
    (hc₁.sub hc₂)
    (fun t ht => (hd₁ t ht).sub (hd₂ t ht))
    (by simp [hinit])
    (fun t ht => by simpa using hlip.norm_sub_le (hm₁ t ht) (hm₂ t ht))
  intro t ht
  have h0 : ‖γ₁ t - γ₂ t‖ ≤ 0 := by simpa [gronwallBound_ε0] using hbd t ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- Uniqueness of Van der Pol solutions on any closed interval `[a, b]`. -/
lemma vdp_unique_Icc {a b : ℝ} (hab : a ≤ b) {γ₁ γ₂ : ℝ → Fin 2 → ℝ}
    (hc₁ : ContinuousOn γ₁ (Icc a b)) (hc₂ : ContinuousOn γ₂ (Icc a b))
    (hd₁ : ∀ t ∈ Ico a b, HasDerivWithinAt γ₁ (vdp (γ₁ t)) (Ici t) t)
    (hd₂ : ∀ t ∈ Ico a b, HasDerivWithinAt γ₂ (vdp (γ₂ t)) (Ici t) t)
    (hinit : γ₁ a = γ₂ a) :
    EqOn γ₁ γ₂ (Icc a b) := by
  rcases isCompact_Icc.exists_bound_of_continuousOn hc₁ with ⟨B₁, hB₁⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn hc₂ with ⟨B₂, hB₂⟩
  let R : ℝ := max (max B₁ B₂) 0
  have hR : 0 ≤ R := le_max_right _ _
  let _ := hab
  exact ode_unique_right (vdpLip R) vdp (Metric.closedBall 0 R)
    (vdp_lipschitzOnWith R hR) hc₁ hc₂ hd₁ hd₂
    (fun t ht => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hB₁ t (Ico_subset_Icc_self ht)).trans ((le_max_left _ _).trans (le_max_left _ _)))
    (fun t ht => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hB₂ t (Ico_subset_Icc_self ht)).trans ((le_max_right _ _).trans (le_max_left _ _)))
    hinit

/-- Uniqueness of Van der Pol solutions on any interval containing `t₀` (both sides). -/
lemma vdp_unique_Ioo {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {γ₁ γ₂ : ℝ → Fin 2 → ℝ}
    (hd₁ : ∀ t ∈ Ioo a b, HasDerivAt γ₁ (vdp (γ₁ t)) t)
    (hd₂ : ∀ t ∈ Ioo a b, HasDerivAt γ₂ (vdp (γ₂ t)) t)
    (hinit : γ₁ t₀ = γ₂ t₀) :
    EqOn γ₁ γ₂ (Ioo a b) := by
  intro t ht
  rcases le_total t₀ t with hle | hle
  · have hsub : Icc t₀ t ⊆ Ioo a b := fun s hs => ⟨lt_of_lt_of_le ht₀.1 hs.1,
      lt_of_le_of_lt hs.2 ht.2⟩
    exact vdp_unique_Icc hle
      (fun s hs => (hd₁ s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hd₂ s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hd₁ s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt)
      (fun s hs => (hd₂ s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt)
      hinit ⟨hle, le_rfl⟩
  · -- Time reversal on [0, t₀ - t]: η(s) = γ(t₀ - s) solves η' = -vdp(η)
    let d : ℝ := t₀ - t
    have hd0 : 0 ≤ d := sub_nonneg.mpr hle
    let η₁ : ℝ → Fin 2 → ℝ := fun s => γ₁ (t₀ - s)
    let η₂ : ℝ → Fin 2 → ℝ := fun s => γ₂ (t₀ - s)
    have hsub : ∀ s ∈ Icc 0 d, t₀ - s ∈ Ioo a b := fun s hs =>
      ⟨by dsimp [d] at hs; linarith [ht.1, hs.2], by linarith [ht₀.2, hs.1]⟩
    have hc₁ : ContinuousOn η₁ (Icc 0 d) := fun s hs =>
      ((hd₁ _ (hsub s hs)).continuousAt.comp (continuous_const.sub
        continuous_id).continuousAt).continuousWithinAt
    have hc₂ : ContinuousOn η₂ (Icc 0 d) := fun s hs =>
      ((hd₂ _ (hsub s hs)).continuousAt.comp (continuous_const.sub
        continuous_id).continuousAt).continuousWithinAt
    rcases isCompact_Icc.exists_bound_of_continuousOn hc₁ with ⟨B₁, hB₁⟩
    rcases isCompact_Icc.exists_bound_of_continuousOn hc₂ with ⟨B₂, hB₂⟩
    let R : ℝ := max (max B₁ B₂) 0
    have hR : 0 ≤ R := le_max_right _ _
    have hlip_neg : LipschitzOnWith (vdpLip R) (fun p => -vdp p) (Metric.closedBall 0 R) := by
      rw [lipschitzOnWith_iff_norm_sub_le]
      intro p hp q hq
      rw [show -vdp p - -vdp q = -(vdp p - vdp q) by abel, norm_neg]
      exact (vdp_lipschitzOnWith R hR).norm_sub_le hp hq
    have hde₁ : ∀ s ∈ Ico 0 d, HasDerivWithinAt η₁ (-vdp (η₁ s)) (Ici s) s := by
      intro s hs
      have hsub_d : HasDerivAt (fun u : ℝ => t₀ - u) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub t₀
      have h1 :=
        (hd₁ (t₀ - s) (hsub s (Ico_subset_Icc_self hs))).hasFDerivAt.comp_hasDerivAt s hsub_d
      simpa [Function.comp_def] using h1.hasDerivWithinAt
    have hde₂ : ∀ s ∈ Ico 0 d, HasDerivWithinAt η₂ (-vdp (η₂ s)) (Ici s) s := by
      intro s hs
      have hsub_d : HasDerivAt (fun u : ℝ => t₀ - u) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub t₀
      have h1 :=
        (hd₂ (t₀ - s) (hsub s (Ico_subset_Icc_self hs))).hasFDerivAt.comp_hasDerivAt s hsub_d
      simpa [Function.comp_def] using h1.hasDerivWithinAt
    have heq := ode_unique_right (vdpLip R) (fun p => -vdp p) (Metric.closedBall 0 R)
      hlip_neg hc₁ hc₂ hde₁ hde₂
      (fun s hs => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hB₁ s (Ico_subset_Icc_self hs)).trans ((le_max_left _ _).trans (le_max_left _ _)))
      (fun s hs => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hB₂ s (Ico_subset_Icc_self hs)).trans ((le_max_right _ _).trans (le_max_left _ _)))
      (by simpa [η₁, η₂] using hinit) ⟨hd0, le_rfl⟩
    simpa [η₁, η₂, d] using heq

/-- Uniform local two-sided existence radius for initial data in `closedBall 0 R`. -/
noncomputable def localStep (R : ℝ) : ℝ :=
  1 / (2 * (vdpLip (R + 1) : ℝ) * (R + 1) + 2)

lemma localStep_pos (R : ℝ) (hR : 0 ≤ R) : 0 < localStep R := by
  let _ := hR; dsimp [localStep]; positivity

lemma vdp_local_exists (R : ℝ) (hR : 0 ≤ R) (p : Fin 2 → ℝ) (hp : ‖p‖ ≤ R) :
    ∃ γ : ℝ → Fin 2 → ℝ, γ 0 = p ∧
      (∀ t ∈ Icc (-localStep R) (localStep R),
        HasDerivWithinAt γ (vdp (γ t)) (Icc (-localStep R) (localStep R)) t) ∧
      (∀ t ∈ Icc (-localStep R) (localStep R), ‖γ t‖ ≤ R + 1) := by
  let δ : NNReal := ⟨localStep R, (localStep_pos R hR).le⟩
  let L : NNReal := ⟨(vdpLip (R + 1) : ℝ) * (R + 1), by positivity⟩
  have hmul : (L : ℝ) * (δ : ℝ) ≤ 1 := by
    change (vdpLip (R + 1) : ℝ) * (R + 1) * localStep R ≤ 1
    dsimp [localStep]
    rw [mul_one_div, div_le_one (by positivity)]
    have hnn : 0 ≤ (vdpLip (R + 1) : ℝ) * (R + 1) := mul_nonneg (vdpLip (R + 1)).2 (by linarith)
    linarith
  let tmin : ℝ := -localStep R
  let tmax : ℝ := localStep R
  let t0 : Icc tmin tmax := ⟨0, by dsimp [tmin]; linarith [localStep_pos R hR],
    by dsimp [tmax]; linarith [localStep_pos R hR]⟩
  have hball_sub : Metric.closedBall p (1 : ℝ) ⊆ Metric.closedBall 0 (R + 1) := by
    intro q hq
    rw [Metric.mem_closedBall, dist_eq_norm] at hq
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖q‖ ≤ ‖q - p‖ + ‖p‖ := by
          simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub q p 0
      _ ≤ 1 + R := add_le_add hq hp
      _ = R + 1 := add_comm 1 R
  have hpl : IsPicardLindelof (fun _ : ℝ =>
    vdp) t0 p (1 : NNReal) (0 : NNReal) L (vdpLip (R + 1)) :=
    { lipschitzOnWith := fun _ _ => (vdp_lipschitzOnWith (R + 1) (by linarith)).mono hball_sub
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ q hq => vdp_norm_le (R + 1) (by linarith) (hball_sub hq)
      mul_max_le := by
        have hmax : max (tmax - (t0 : ℝ)) ((t0 : ℝ) - tmin) = (δ : ℝ) := by
          simp only [tmax, tmin, t0, sub_zero, zero_sub, neg_neg, max_self]; rfl
        rw [hmax]; simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero]; exact hmul }
  have hp_mem : p ∈ Metric.closedBall p (0 : NNReal) := by simp
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl hp_mem
  have hpic : ∀ t ∈ Icc tmin tmax,
      α.compProj t = ODE.picard (fun _ : ℝ => vdp) t0 p α.compProj t := by
    intro t ht
    rw [ODE.FunSpace.compProj_of_mem ht]
    nth_rw 1 [← hα.eq]
    rw [ODE.FunSpace.next_apply]
  refine ⟨α.compProj, ?_, ?_, ?_⟩
  · change α.compProj t0 = p
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  · intro t ht
    have hd := ODE.hasDerivWithinAt_picard_Icc t0.2 hpl.continuousOn_uncurry
      α.continuous_compProj.continuousOn
      (fun s _ => α.compProj_mem_closedBall hpl.mul_max_le) p ht
    exact hd.congr (fun s hs => hpic s hs) (hpic t ht)
  · intro t _
    have hmem : α.compProj t ∈ Metric.closedBall 0 (R + 1) :=
      hball_sub (α.compProj_mem_closedBall hpl.mul_max_le)
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem

/-- Forward energy growth inequality: `(γ t 0)^2 + (γ t 1)^2 ≤ (γ a 0)^2 + (γ a 1)^2 + (t - a)/2`
for `a ≤ t` along any Van der Pol trajectory. -/
lemma vdp_energy_le {a b : ℝ} {γ : ℝ → Fin 2 → ℝ}
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (vdp (γ t)) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (γ t 0) ^ 2 + (γ t 1) ^ 2 ≤ (γ a 0) ^ 2 + (γ a 1) ^ 2 + (t - a) / 2 := by
  let φ : ℝ → ℝ := fun s => (γ s 0) ^ 2 + (γ s 1) ^ 2 - s / 2
  have hsub : Icc a t ⊆ Icc a b := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hφd : ∀ s ∈ Icc a t,
      HasDerivWithinAt φ (2 * ((γ s 0) ^ 2 - (γ s 0) ^ 4) - 1 / 2) (Icc a t) s := by
    intro s hs
    have hd := (hγ s (hsub hs)).mono hsub
    have hd0 : HasDerivWithinAt (fun u => γ u 0) (vdp (γ s) 0) (Icc a t) s :=
      (hasDerivWithinAt_pi.mp hd) 0
    have hd1 : HasDerivWithinAt (fun u => γ u 1) (vdp (γ s) 1) (Icc a t) s :=
      (hasDerivWithinAt_pi.mp hd) 1
    have hsq0 : HasDerivWithinAt (fun u => (γ u 0) ^ 2) (2 * γ s 0 * vdp (γ s) 0) (Icc a t) s := by
      simpa only [sq] using (hd0.fun_mul hd0).congr_deriv (by ring)
    have hsq1 : HasDerivWithinAt (fun u => (γ u 1) ^ 2) (2 * γ s 1 * vdp (γ s) 1) (Icc a t) s := by
      simpa only [sq] using (hd1.fun_mul hd1).congr_deriv (by ring)
    have hlin : HasDerivWithinAt (fun u : ℝ => u / 2) (1 / 2) (Icc a t) s := by
      simpa using (hasDerivWithinAt_id s (Icc a t)).div_const 2
    have hsum : HasDerivWithinAt φ (2 * γ s 0 * vdp (γ s) 0 +
      2 * γ s 1 * vdp (γ s) 1 - 1 / 2) (Icc a t) s :=
      (hsq0.add hsq1).sub hlin
    have hval : 2 * γ s 0 * vdp (γ s) 0 + 2 * γ s 1 * vdp (γ s) 1 - 1 / 2 =
        2 * ((γ s 0) ^ 2 - (γ s 0) ^ 4) - 1 / 2 := by
      change 2 * γ s 0 * (γ s 1 + γ s 0 - γ s 0 ^ 3) + 2 * γ s 1 * (-γ s 0) - 1 / 2 = _
      ring
    rwa [hval] at hsum
  have hnonpos : ∀ s ∈ Icc a t, 2 * ((γ s 0) ^ 2 - (γ s 0) ^ 4) - 1 / 2 ≤ 0 := by
    intro s _
    nlinarith [sq_nonneg ((γ s 0) ^ 2 - 1 / 2)]
  have hanti : AntitoneOn φ (Icc a t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a t)
      (fun s hs => (hφd s hs).continuousWithinAt)
      (fun s hs => (hφd s (interior_subset hs)).mono interior_subset)
      (fun s hs => hnonpos s (interior_subset hs))
  have hle : φ t ≤ φ a := hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  dsimp [φ] at hle
  linarith

/-- Global forward existence of Van der Pol trajectories on `(-localStep ‖p‖, T)` for any `T > 0`.
-/
lemma vdp_exists_on_interval (p : Fin 2 → ℝ) (T : ℝ) (hT : 0 < T) :
    ∃ γ : ℝ → Fin 2 → ℝ, γ 0 = p ∧
      ∀ t ∈ Ioo (-localStep ‖p‖) T, HasDerivAt γ (vdp (γ t)) t := by
  let R : ℝ := Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2 + T / 2) + 1
  have hR0 : 0 ≤ R := by positivity
  have hpR : ‖p‖ ≤ R := by
    refine (pi_norm_le_iff_of_nonneg hR0).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    have hsq : |p i| ≤ Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2 + T / 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      fin_cases i
      · simp only [Fin.zero_eta]; linarith [sq_nonneg (p 1), hT]
      · simp only [Fin.mk_one]; linarith [sq_nonneg (p 0), hT]
    dsimp [R]; linarith
  let h : ℝ := localStep R / 2
  have hh : 0 < h := half_pos (localStep_pos R hR0)
  -- Step by h inductively up to m * h ≥ T
  have hstep : ∀ m : ℕ, ∃ γ : ℝ → Fin 2 → ℝ, γ 0 = p ∧
      ∀ t ∈ Icc (-localStep ‖p‖) (min T (m * h)),
        HasDerivWithinAt γ (vdp (γ t)) (Icc (-localStep ‖p‖) (min T (m * h))) t := by
    intro m
    induction m with
    | zero =>
      rcases vdp_local_exists ‖p‖ (norm_nonneg p) p le_rfl with ⟨γ₀, h0, hd₀, _⟩
      refine ⟨γ₀, h0, fun t ht => ?_⟩
      have hmin : min T ((0 : ℕ) * h) = 0 := by simp [hT.le]
      have hsub : Icc (-localStep ‖p‖) (min T ((0 : ℕ) * h)) ⊆
          Icc (-localStep ‖p‖) (localStep ‖p‖) := by
        rw [hmin]; exact Icc_subset_Icc_right (localStep_pos ‖p‖ (norm_nonneg p)).le
      exact (hd₀ t (hsub ht)).mono hsub
    | succ m ih =>
      rcases ih with ⟨γ, h0, hd⟩
      let a : ℝ := min T (m * h)
      let b : ℝ := min T ((m + 1 : ℕ) * h)
      have ha0 : 0 ≤ a := le_min hT.le (by positivity)
      have hab : a ≤ b := min_le_min_left T (by push_cast; linarith)
      have hba : b - a ≤ h := by
        by_cases hmT : T ≤ m * h
        · have : a = T := min_eq_left hmT
          have : b = T := min_eq_left (hmT.trans (by push_cast; linarith))
          linarith
        · push Not at hmT
          have ha_eq : a = m * h := min_eq_right hmT.le
          have hb_le : b ≤ (m + 1 : ℕ) * h := min_le_right _ _
          push_cast at hb_le; linarith
      have ha_mem : a ∈ Icc (-localStep ‖p‖) a :=
        ⟨by linarith [localStep_pos ‖p‖ (norm_nonneg p)], le_rfl⟩
      have h0_mem : (0 : ℝ) ∈ Icc (-localStep ‖p‖) a :=
        ⟨by linarith [localStep_pos ‖p‖ (norm_nonneg p)], ha0⟩
      have hen : (γ a 0) ^ 2 + (γ a 1) ^ 2 ≤ (p 0) ^ 2 + (p 1) ^ 2 + T / 2 := by
        have hsub : Icc 0 a ⊆ Icc (-localStep ‖p‖) a :=
          Icc_subset_Icc_left (by linarith [localStep_pos ‖p‖ (norm_nonneg p)])
        have he := vdp_energy_le (fun s hs => (hd s (hsub hs)).mono hsub) ⟨ha0, le_rfl⟩
        rw [h0] at he
        have haT : a ≤ T := min_le_left _ _
        linarith
      have hγa_R : ‖γ a‖ ≤ R := by
        refine (pi_norm_le_iff_of_nonneg hR0).mpr fun i => ?_
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        have hsqi : (γ a i) ^ 2 ≤ (p 0) ^ 2 + (p 1) ^ 2 + T / 2 := by
          fin_cases i
          · simp only [Fin.zero_eta]; linarith [sq_nonneg (γ a 1)]
          · simp only [Fin.mk_one]; linarith [sq_nonneg (γ a 0)]
        have := Real.sqrt_le_sqrt hsqi
        dsimp [R]; linarith
      rcases vdp_local_exists R hR0 (γ a) hγa_R with ⟨η, hη0, hηd, _⟩
      let γ' : ℝ → Fin 2 → ℝ := fun t => if t ≤ a then γ t else η (t - a)
      have hγ'0 : γ' 0 = p := (if_pos ha0).trans h0
      refine ⟨γ', hγ'0, fun t ht => ?_⟩
      have hδp : 0 < localStep ‖p‖ := localStep_pos ‖p‖ (norm_nonneg p)
      rcases lt_trichotomy t a with hlt | rfl | hgt
      · have hev : γ' =ᶠ[nhdsWithin t (Icc (-localStep ‖p‖) b)] γ := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs
          have hsa : s < a := hs
          dsimp only [γ']; exact if_pos hsa.le
        have hd1 : HasDerivWithinAt γ (vdp (γ t)) (Icc (-localStep ‖p‖) b) t := by
          have hd_a := hd t ⟨ht.1, hlt.le⟩
          refine hd_a.mono_of_mem_nhdsWithin ?_
          exact Filter.mem_of_superset
            (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlt)))
            (fun s hs => ⟨hs.1.1, le_of_lt (show s < a from hs.2)⟩)
        have hγ't : γ' t = γ t := if_pos hlt.le
        exact (hd1.congr_of_eventuallyEq hev hγ't).congr_deriv (by rw [hγ't])
      · have hγ'a : γ' a = γ a := if_pos le_rfl
        have hleft : HasDerivWithinAt γ' (vdp (γ a)) (Icc (-localStep ‖p‖) a) a :=
          (hd a ha_mem).congr (fun s hs => if_pos hs.2) hγ'a
        have hright : HasDerivWithinAt γ' (vdp (γ a)) (Icc a b) a := by
          have hη0d : HasDerivWithinAt (fun s => η (s - a)) (vdp (η 0)) (Icc a b) a := by
            have h0in : (0 : ℝ) ∈ Icc (-localStep R) (localStep R) :=
              ⟨by linarith [localStep_pos R hR0], by linarith [localStep_pos R hR0]⟩
            have hsub_ab :
                Set.MapsTo (fun s : ℝ => s - a) (Icc a b) (Icc (-localStep R) (localStep R)) :=
              fun s hs => ⟨by linarith [hs.1, localStep_pos R hR0],
                by have : h = localStep R / 2 := rfl; linarith [hs.2, hba, hh]⟩
            have hsub_a : HasDerivWithinAt (fun s : ℝ => s - a) 1 (Icc a b) a := by
              simpa using (hasDerivWithinAt_id a (Icc a b)).sub_const a
            have hη_at :
                HasDerivWithinAt η (vdp (η 0)) (Icc (-localStep R) (localStep R)) (a - a) := by
              rw [sub_self]; exact hηd 0 h0in
            simpa [Function.comp_def] using
              HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => s - a) a
                hη_at.hasFDerivWithinAt hsub_a hsub_ab
          rw [hη0] at hη0d
          refine hη0d.congr (fun s hs => ?_) (by rw [hγ'a, sub_self, hη0])
          dsimp only [γ']
          by_cases hsa : s = a
          · subst hsa; rw [if_pos le_rfl, sub_self, hη0]
          · exact if_neg (not_le.mpr (lt_of_le_of_ne hs.1 (Ne.symm hsa)))
        have hunion : Icc (-localStep ‖p‖) b = Icc (-localStep ‖p‖) a ∪ Icc a b :=
          (Icc_union_Icc_eq_Icc (by linarith) hab).symm
        have hboth : HasDerivWithinAt γ' (vdp (γ a)) (Icc (-localStep ‖p‖) b) a := by
          rw [hunion]; exact hleft.union hright
        exact hboth.congr_deriv (by rw [hγ'a])
      · have hηt : HasDerivWithinAt (fun s => η (s - a)) (vdp (η (t - a)))
            (Icc (-localStep ‖p‖) b) t := by
          have ht_in : t - a ∈ Ioo (-localStep R) (localStep R) :=
            ⟨by linarith [localStep_pos R hR0, hgt],
             by have : h = localStep R / 2 := rfl; linarith [ht.2, hba, hh]⟩
          have h1 : HasDerivAt η (vdp (η (t - a))) (t - a) :=
            (hηd (t - a) (Ioo_subset_Icc_self ht_in)).hasDerivAt
              (Icc_mem_nhds ht_in.1 ht_in.2)
          have hsub_a : HasDerivAt (fun s : ℝ => s - a) 1 t := by
            simpa using (hasDerivAt_id t).sub_const a
          simpa [Function.comp_def] using
            (h1.hasFDerivAt.comp_hasDerivAt t hsub_a).hasDerivWithinAt
        have hev : γ' =ᶠ[nhdsWithin t (Icc (-localStep ‖p‖) b)] (fun s => η (s - a)) := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s hs
          have has : a < s := hs
          dsimp only [γ']; exact if_neg (not_le.mpr has)
        have hγ't : γ' t = η (t - a) := if_neg (not_le.mpr hgt)
        exact (hηt.congr_of_eventuallyEq hev hγ't).congr_deriv (by rw [hγ't])
  obtain ⟨m, hm⟩ := exists_nat_gt (T / h)
  have hmT : T ≤ m * h := ((div_lt_iff₀ hh).mp hm).le
  rcases hstep m with ⟨γ, h0, hd⟩
  rw [min_eq_left hmT] at hd
  refine ⟨γ, h0, fun t ht => ?_⟩
  exact (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- The canonical global forward (and locally two-sided) Van der Pol flow `vdpFlow t p`. -/
noncomputable def vdpFlow (t : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (vdp_exists_on_interval p (max t 0 + 1) (by positivity)).choose t

lemma vdpFlow_eq_of_sol {a b : ℝ} (ha : -localStep ‖p‖ ≤ a) (h0 : (0 : ℝ) ∈ Ioo a b)
    {γ : ℝ → Fin 2 → ℝ} (hγ0 : γ 0 = p)
    (hγ : ∀ s ∈ Ioo a b, HasDerivAt γ (vdp (γ s)) s)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    vdpFlow t p = γ t := by
  let T : ℝ := max t 0 + 1
  have hspec := (vdp_exists_on_interval p T (by positivity)).choose_spec
  let b' : ℝ := min b T
  have ht' : t ∈ Ioo a b' := ⟨ht.1, lt_min ht.2 (by dsimp [T]; linarith [le_max_left t 0])⟩
  have h0' : (0 : ℝ) ∈ Ioo a b' := ⟨h0.1, lt_min h0.2 (by dsimp [T]; linarith [le_max_right t 0])⟩
  exact vdp_unique_Ioo h0'
    (fun s hs => hspec.2 s ⟨lt_of_le_of_lt ha hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩)
    (fun s hs => hγ s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩)
    (hspec.1.trans hγ0.symm) ht'

lemma vdpFlow_zero (p : Fin 2 → ℝ) : vdpFlow 0 p = p :=
  (vdp_exists_on_interval p (max 0 0 + 1) (by positivity)).choose_spec.1

lemma hasDerivAt_vdpFlow (p : Fin 2 → ℝ) {t : ℝ} (ht : -localStep ‖p‖ < t) :
    HasDerivAt (fun s => vdpFlow s p) (vdp (vdpFlow t p)) t := by
  let T : ℝ := max t 0 + 2
  rcases vdp_exists_on_interval p T (by positivity) with ⟨γ, hγ0, hγd⟩
  have ht_in : t ∈ Ioo (-localStep ‖p‖) T :=
    ⟨ht, by dsimp [T]; linarith [le_max_left t 0]⟩
  have h0_in : (0 : ℝ) ∈ Ioo (-localStep ‖p‖) T :=
    ⟨neg_lt_zero.mpr (localStep_pos ‖p‖ (norm_nonneg p)),
     by dsimp [T]; linarith [le_max_right t 0]⟩
  have hev : (fun s => vdpFlow s p) =ᶠ[nhds t] γ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht_in] with s hs
    exact vdpFlow_eq_of_sol le_rfl h0_in hγ0 hγd hs
  have htp : vdpFlow t p = γ t := hev.self_of_nhds
  rw [htp]
  exact (hγd t ht_in).congr_of_eventuallyEq hev

lemma vdpFlow_add (p : Fin 2 → ℝ) {t s : ℝ}
    (hs : -localStep ‖p‖ < s) (ht : -localStep ‖vdpFlow s p‖ < t)
    (hts : -localStep ‖p‖ < t + s) :
    vdpFlow (t + s) p = vdpFlow t (vdpFlow s p) := by
  let a : ℝ := max (-localStep ‖vdpFlow s p‖) (-localStep ‖p‖ - s)
  let b : ℝ := max t 0 + 1
  have h0 : (0 : ℝ) ∈ Ioo a b :=
    ⟨max_lt (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) (by linarith),
     by dsimp [b]; linarith [le_max_right t 0]⟩
  have htin : t ∈ Ioo a b :=
    ⟨max_lt ht (by linarith), by dsimp [b]; linarith [le_max_left t 0]⟩
  symm
  refine vdpFlow_eq_of_sol (γ := fun u => vdpFlow (u + s) p) (le_max_left _ _) h0
    (by simp) (fun u hu => ?_) htin
  have hus : -localStep ‖p‖ < u + s := by
    have : -localStep ‖p‖ - s < u := lt_of_le_of_lt (le_max_right _ _) hu.1
    linarith
  have hadd_u : HasDerivAt (fun r : ℝ => r + s) 1 u := by
    simpa using (hasDerivAt_id u).add_const s
  simpa [Function.comp_def] using (hasDerivAt_vdpFlow p hus).hasFDerivAt.comp_hasDerivAt u hadd_u

lemma vdpFlow_add_nonneg (p : Fin 2 → ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    vdpFlow (t + s) p = vdpFlow t (vdpFlow s p) :=
  vdpFlow_add p
    (lt_of_lt_of_le (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) hs)
    (lt_of_lt_of_le (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) ht)
    (lt_of_lt_of_le (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) (add_nonneg ht hs))

lemma vdpFlow_zero_pt {t : ℝ} (ht : -localStep 0 < t) : vdpFlow t 0 = 0 := by
  have ha : -localStep ‖(0 : Fin 2 → ℝ)‖ ≤ -localStep 0 := by simp only [norm_zero, le_rfl]
  exact vdpFlow_eq_of_sol (a := -localStep 0) (b := max t 0 + 1) ha
    ⟨neg_lt_zero.mpr (localStep_pos 0 le_rfl), lt_add_of_le_of_pos (le_max_right t 0) one_pos⟩
    rfl (fun s _ => (hasDerivAt_const s (0 : Fin 2 → ℝ)).congr_deriv vdp_zero.symm)
    ⟨ht, lt_add_of_le_of_pos (le_max_left t 0) one_pos⟩

lemma vdpFlow_neg (p : Fin 2 → ℝ) {t : ℝ} (ht : -localStep ‖p‖ < t) :
    vdpFlow t (-p) = -vdpFlow t p := by
  have hnorm : ‖-p‖ = ‖p‖ := norm_neg p
  let b : ℝ := max t 0 + 1
  exact vdpFlow_eq_of_sol (p := -p) (γ := fun s => -vdpFlow s p)
    (a := -localStep ‖p‖) (b := b) (by rw [hnorm])
    ⟨neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _)), by dsimp [b]; linarith [le_max_right t 0]⟩
    (by simp [vdpFlow_zero])
    (fun s hs => (hasDerivAt_vdpFlow p hs.1).neg.congr_deriv (vdp_neg (vdpFlow s p)).symm)
    ⟨ht, by dsimp [b]; linarith [le_max_left t 0]⟩

lemma vdpFlow_ne_zero {p : Fin 2 → ℝ} (hp : p ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    vdpFlow t p ≠ 0 := by
  intro h0
  let b : ℝ := t + 1
  have huniq := vdp_unique_Ioo (a := -localStep ‖p‖) (b := b) (t₀ := t)
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) ht, by dsimp [b]; linarith⟩
    (fun s hs => hasDerivAt_vdpFlow p hs.1)
    (fun s _ => (hasDerivAt_const s (0 : Fin 2 → ℝ)).congr_deriv vdp_zero.symm)
    h0
  have h0eq := huniq ⟨neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _)), by dsimp [b]; linarith⟩
  change vdpFlow 0 p = 0 at h0eq; rw [vdpFlow_zero] at h0eq
  exact hp h0eq

/-! ### Joint `C^∞` smoothness of `vdpFlow` via Banach Inverse Function Theorem on `C([0,1], ℝ²)` -/

section SmoothFlow

abbrev PathSpace := ContinuousMap (Icc (0 : ℝ) 1) (Fin 2 → ℝ)

/-- Continuous linear evaluation at `1 ∈ [0, 1]`. -/
noncomputable def evalOneCLM : PathSpace →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousMap.evalCLM ℝ (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : Icc (0 : ℝ) 1)

/-- Continuous linear constant-path embedding `(Fin 2 → ℝ) →L[ℝ] PathSpace`. -/
noncomputable def constPathCLM : (Fin 2 → ℝ) →L[ℝ] PathSpace :=
  LinearMap.mkContinuous
    { toFun := fun p => ContinuousMap.const _ p
      map_add' := fun _ _ => by ext τ i; rfl
      map_smul' := fun _ _ => by ext τ i; rfl }
    1 (fun p => by rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg p)]; intro _; exact le_rfl)

/-- Volterra integration operator `(volterraCLM w)(τ) = ∫ s in 0..τ, w s` on `C([0,1], ℝ²)`. -/
noncomputable def volterraFun (w : PathSpace) : PathSpace where
  toFun τ := fun i => ∫ s in (0 : ℝ)..(τ : ℝ), w ⟨max 0 (min 1 s),
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ i
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    let g : ℝ → ℝ := fun s => w ⟨max 0 (min 1 s),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ i
    have hg : Continuous g :=
      ((continuous_apply i).comp w.continuous).comp
        (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)
    exact (intervalIntegral.continuous_primitive (fun _ _ => hg.intervalIntegrable _ _) 0).comp
      continuous_subtype_val

lemma volterraFun_norm_le (w : PathSpace) : ‖volterraFun w‖ ≤ ‖w‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg w)]
  intro τ
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun i => ?_
  change ‖∫ s in (0 : ℝ)..(τ : ℝ), w ⟨max 0 (min 1 s), _⟩ i‖ ≤ ‖w‖
  let g : ℝ → ℝ := fun s => w ⟨max 0 (min 1 s),
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ i
  have h1 : ‖∫ s in (0 : ℝ)..(τ : ℝ), g s‖ ≤ ‖w‖ * |(τ : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s _ =>
      (norm_le_pi_norm _ i).trans (ContinuousMap.norm_coe_le_norm w _)
  have hτ : |(τ : ℝ) - 0| ≤ 1 := by
    rw [sub_zero, abs_of_nonneg τ.2.1]; exact τ.2.2
  calc ‖∫ s in (0 : ℝ)..(τ : ℝ), w ⟨max 0 (min 1 s), _⟩ i‖
      ≤ ‖w‖ * |(τ : ℝ) - 0| := h1
    _ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left hτ (norm_nonneg w)
    _ = ‖w‖ := mul_one _

noncomputable def volterraCLM : PathSpace →L[ℝ] PathSpace :=
  LinearMap.mkContinuous
    { toFun := volterraFun
      map_add' := fun u v => by
        ext τ i
        let fu : ℝ → ℝ := fun s => u ⟨max 0 (min 1 s),
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ i
        let fv : ℝ → ℝ := fun s => v ⟨max 0 (min 1 s),
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ i
        have hcu : Continuous fu := ((continuous_apply i).comp u.continuous).comp
          (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)
        have hcv : Continuous fv := ((continuous_apply i).comp v.continuous).comp
          (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)
        exact intervalIntegral.integral_add (hcu.intervalIntegrable _ _) (hcv.intervalIntegrable _
          _)
      map_smul' := fun c u => by
        ext τ i
        change (∫ s in (0 : ℝ)..(τ : ℝ), c * _) = c * ∫ s in (0 : ℝ)..(τ : ℝ), _
        exact intervalIntegral.integral_const_mul c _ }
    1 (fun w => by simpa using volterraFun_norm_le w)

/-- Pointwise coordinate projection `C([0,1], ℝ²) →L[ℝ] C([0,1], ℝ)`. -/
noncomputable def coordCLM (i : Fin 2) : PathSpace →L[ℝ] ContinuousMap (Icc (0 : ℝ) 1) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun τ => u τ i, (continuous_apply i).comp u.continuous⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
    1 (fun u => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg u)]
      intro τ; exact (norm_le_pi_norm (u τ) i).trans (ContinuousMap.norm_coe_le_norm u τ))

/-- Pointwise vector-pair constructor `C([0,1], ℝ) × C([0,1], ℝ) →L[ℝ] C([0,1], ℝ²)`. -/
noncomputable def pairCLM :
    ContinuousMap (Icc (0 : ℝ) 1) ℝ × ContinuousMap (Icc (0 : ℝ) 1) ℝ →L[ℝ] PathSpace :=
  LinearMap.mkContinuous
    { toFun := fun fg => ⟨fun τ => ![fg.1 τ, fg.2 τ],
        continuous_pi fun i => by fin_cases i; exact fg.1.continuous; exact fg.2.continuous⟩
      map_add' := fun _ _ => by ext τ i; fin_cases i <;> simp
      map_smul' := fun _ _ => by ext τ i; fin_cases i <;> simp }
    1 (fun fg => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg fg)]
      intro τ
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg fg)).mpr fun i => ?_
      fin_cases i
      · exact (ContinuousMap.norm_coe_le_norm fg.1 τ).trans (le_max_left _ _)
      · exact (ContinuousMap.norm_coe_le_norm fg.2 τ).trans (le_max_right _ _))

/-- Pointwise multiplication on `C([0,1], ℝ)` is `ContDiff ℝ ⊤` (continuous bilinear). -/
noncomputable def mulBilin :
    ContinuousMap (Icc (0 : ℝ) 1) ℝ →L[ℝ]
      ContinuousMap (Icc (0 : ℝ) 1) ℝ →L[ℝ] ContinuousMap (Icc (0 : ℝ) 1) ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun f =>
        { toFun := fun g => f * g
          map_add' := fun _ _ => mul_add f _ _
          map_smul' := fun c g => by ext τ; change f τ * (c * g τ) = c * (f τ * g τ); ring }
      map_add' := fun _ _ => by ext; simp [add_mul]
      map_smul' := fun c f => by ext g τ; change c * f τ * g τ = c * (f τ * g τ); ring }
    1 (fun f g => by simpa using norm_mul_le f g)

/-- Nemytskii operator `u ↦ vdp ∘ u` on `C([0,1], ℝ²)` is `ContDiff ℝ ⊤`. -/
noncomputable def vdpPath (u : PathSpace) : PathSpace :=
  pairCLM (coordCLM 1 u + coordCLM 0 u -
      mulBilin (mulBilin (coordCLM 0 u) (coordCLM 0 u)) (coordCLM 0 u),
    -coordCLM 0 u)

lemma vdpPath_apply (u : PathSpace) (τ : Icc (0 : ℝ) 1) : vdpPath u τ = vdp (u τ) := by
  ext i; fin_cases i
  · change u τ 1 + u τ 0 - u τ 0 * u τ 0 * u τ 0 = u τ 1 + u τ 0 - (u τ 0) ^ 3; ring
  · rfl

lemma contDiff_vdpPath : ContDiff ℝ (⊤ : ℕ∞) vdpPath := by
  have hc0 : ContDiff ℝ (⊤ : ℕ∞) (coordCLM 0) := (coordCLM 0).contDiff
  have hc1 : ContDiff ℝ (⊤ : ℕ∞) (coordCLM 1) := (coordCLM 1).contDiff
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun u => mulBilin (coordCLM 0 u) (coordCLM 0 u)) :=
    (IsBoundedBilinearMap.contDiff mulBilin.isBoundedBilinearMap).comp (hc0.prodMk hc0)
  have hcube : ContDiff ℝ (⊤ : ℕ∞)
      (fun u => mulBilin (mulBilin (coordCLM 0 u) (coordCLM 0 u)) (coordCLM 0 u)) :=
    (IsBoundedBilinearMap.contDiff mulBilin.isBoundedBilinearMap).comp (hsq.prodMk hc0)
  exact pairCLM.contDiff.comp (((hc1.add hc0).sub hcube).prodMk hc0.neg)

/-- Neumann-series invertibility of `A : F →L[ℝ] F` when `‖id - A‖ < 1`. -/
lemma exists_cle_of_norm_id_sub_lt_one {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (A : F →L[ℝ] F)
    (hA : ‖ContinuousLinearMap.id ℝ F - A‖ < 1) :
    ∃ e : F ≃L[ℝ] F, (e : F →L[ℝ] F) = A := by
  let B : F →L[ℝ] F := ContinuousLinearMap.id ℝ F - A
  let pw : ℕ → F →L[ℝ] F := fun n => Nat.rec (ContinuousLinearMap.id ℝ F) (fun _ T => B.comp T) n
  have hpw_norm : ∀ n : ℕ, ‖pw n‖ ≤ ‖B‖ ^ n := by
    intro n; induction n with
    | zero =>
        rw [pow_zero]
        exact ContinuousLinearMap.opNorm_le_bound (ContinuousLinearMap.id ℝ F) zero_le_one
          (fun v => by simp)
    | succ n ih =>
        calc ‖B.comp (pw n)‖ ≤ ‖B‖ * ‖pw n‖ := ContinuousLinearMap.opNorm_comp_le B (pw n)
          _ ≤ ‖B‖ * ‖B‖ ^ n := mul_le_mul_of_nonneg_left ih (norm_nonneg B)
          _ = ‖B‖ ^ (n + 1) := by rw [pow_succ']
  have hpw_comm : ∀ n : ℕ, (pw n).comp B = B.comp (pw n) := by
    intro n; induction n with
    | zero => ext v; simp [pw]
    | succ n ih =>
        change (B.comp (pw n)).comp B = B.comp (B.comp (pw n))
        rw [ContinuousLinearMap.comp_assoc, ih]
  have hs : Summable pw :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg B) hA) hpw_norm
  let S : F →L[ℝ] F := ∑' n : ℕ, pw n
  have hBS : B.comp S = ∑' n : ℕ, pw (n + 1) :=
    ((ContinuousLinearMap.compL ℝ F F F B).map_tsum hs)
  have hSB : S.comp B = B.comp S := by
    have h1 : S.comp B = ∑' n : ℕ, (pw n).comp B :=
      ((ContinuousLinearMap.compL ℝ F F F).flip B).map_tsum hs
    rw [h1, hBS]; exact tsum_congr hpw_comm
  have hsplit : S = ContinuousLinearMap.id ℝ F + B.comp S := by
    rw [hBS]; exact hs.tsum_eq_zero_add
  have hAB : A = ContinuousLinearMap.id ℝ F - B := by
    ext v; simp [B]
  exact ⟨ContinuousLinearEquiv.equivOfInverse A S
    (fun v => by
      have : S.comp A = ContinuousLinearMap.id ℝ F := by
        rw [hAB, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, hSB]
        nth_rw 1 [hsplit]; abel
      exact congrArg (fun T : F →L[ℝ] F => T v) this)
    (fun v => by
      have : A.comp S = ContinuousLinearMap.id ℝ F := by
        rw [hAB, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp]
        nth_rw 1 [hsplit]; abel
      exact congrArg (fun T : F →L[ℝ] F => T v) this), rfl⟩

/-- If `Ψ : F → F` is `C^∞` on a Banach space and `HasFDerivAt Ψ L x₀` with `L : F ≃L[ℝ] F`,
then `(hstrict.toOpenPartialHomeomorph Ψ).symm` is `C^∞` at every point in a neighborhood of
`Ψ x₀`. -/
lemma contDiffAt_symm_nhds {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {Ψ : F → F} (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    {x₀ : F} {L : F ≃L[ℝ] F} (hfd : HasFDerivAt Ψ (L : F →L[ℝ] F) x₀)
    (hst : HasStrictFDerivAt Ψ (L : F →L[ℝ] F) x₀) :
    ∀ᶠ y : F in nhds (Ψ x₀),
      ContDiffAt ℝ (⊤ : ℕ∞) (hst.toOpenPartialHomeomorph Ψ).symm y := by
  let φ := hst.toOpenPartialHomeomorph Ψ
  have hsrc : x₀ ∈ φ.source := hst.mem_toOpenPartialHomeomorph_source
  have htgt : Ψ x₀ ∈ φ.target := φ.map_source hsrc
  have hfd_c : Continuous (fderiv ℝ Ψ) := hΨ.continuous_fderiv (by simp)
  have hsmall : ∀ᶠ x : F in nhds x₀,
      ‖ContinuousLinearMap.id ℝ F - (L.symm : F →L[ℝ] F).comp (fderiv ℝ Ψ x)‖ < 1 := by
    have hc : Continuous (fun x : F =>
        ‖ContinuousLinearMap.id ℝ F - (L.symm : F →L[ℝ] F).comp (fderiv ℝ Ψ x)‖) :=
      continuous_norm.comp (continuous_const.sub
        (((ContinuousLinearMap.compL ℝ F F F) (L.symm : F →L[ℝ] F)).continuous.comp hfd_c))
    have h0 : ‖ContinuousLinearMap.id ℝ F - (L.symm : F →L[ℝ] F).comp (fderiv ℝ Ψ x₀)‖ < 1 := by
      have hid : (L.symm : F →L[ℝ] F).comp (fderiv ℝ Ψ x₀) = ContinuousLinearMap.id ℝ F := by
        rw [hfd.fderiv]; exact ContinuousLinearMap.ext fun v => L.symm_apply_apply v
      rw [hid, sub_self, norm_zero]; exact one_pos
    exact hc.continuousAt.eventually (Iio_mem_nhds h0)
  have hsx : φ.symm (Ψ x₀) = x₀ := φ.left_inv hsrc
  have hsc : ContinuousAt φ.symm (Ψ x₀) := φ.continuousAt_symm htgt
  rw [← hsx] at hsmall
  filter_upwards [φ.open_target.mem_nhds htgt, hsc.eventually hsmall] with y hy hn
  let x : F := φ.symm y
  have hxy : Ψ x = y := φ.right_inv hy
  obtain ⟨eA, heA⟩ :=
    exists_cle_of_norm_id_sub_lt_one ((L.symm : F →L[ℝ] F).comp (fderiv ℝ Ψ x)) hn
  have heA_app : ∀ u : F, eA u = L.symm (fderiv ℝ Ψ x u) := fun u =>
    congrArg (fun T : F →L[ℝ] F => T u) heA
  let Mx : F ≃L[ℝ] F := ContinuousLinearEquiv.equivOfInverse
    (fderiv ℝ Ψ x) ((eA.symm : F →L[ℝ] F).comp (L.symm : F →L[ℝ] F))
    (fun v => by
      change eA.symm (L.symm (fderiv ℝ Ψ x v)) = v
      rw [← heA_app v]; exact eA.symm_apply_apply v)
    (fun v => by
      change fderiv ℝ Ψ x (eA.symm (L.symm v)) = v
      have h1 : L.symm (fderiv ℝ Ψ x (eA.symm (L.symm v))) = L.symm v := by
        rw [← heA_app]; exact eA.apply_symm_apply (L.symm v)
      have h2 := congrArg (L : F → F) h1
      simpa only [L.apply_symm_apply] using h2)
  have hfd_x : HasFDerivAt Ψ (Mx : F →L[ℝ] F) x :=
    (hΨ.differentiable (by simp) x).hasFDerivAt
  have hst_x : HasStrictFDerivAt Ψ (Mx : F →L[ℝ] F) x :=
    hΨ.contDiffAt.hasStrictFDerivAt' hfd_x (by simp)
  have hloc_sm : ContDiffAt ℝ (⊤ : ℕ∞) (hst_x.localInverse Ψ Mx x) y := by
    rw [← hxy]; exact hΨ.contDiffAt.to_localInverse hfd_x (by simp)
  have heq_inv : (hst_x.localInverse Ψ Mx x) =ᶠ[nhds y] φ.symm := by
    let ψ := hst_x.toOpenPartialHomeomorph Ψ
    have hxψ : x ∈ ψ.source := hst_x.mem_toOpenPartialHomeomorph_source
    have hsc_y : ContinuousAt φ.symm y := φ.continuousAt_symm hy
    filter_upwards [φ.open_target.mem_nhds hy,
      hsc_y.eventually (ψ.open_source.mem_nhds hxψ)] with z hzφ hszψ
    have h1 : ψ (φ.symm z) = z := φ.right_inv hzφ
    have h2 := congrArg ψ.symm h1
    rw [ψ.left_inv hszψ] at h2
    exact h2.symm
  exact hloc_sm.congr_of_eventuallyEq heq_inv.symm

/-- Joint `C^∞` smoothness of `vdpFlow` on an open neighborhood of `(0, p₀)` (for both positive
and negative small times `t`!). -/
lemma eventually_contDiffAt_vdpFlow_zero (p₀ : Fin 2 → ℝ) :
    ∃ δ > 0, ∀ tp : ℝ × (Fin 2 → ℝ), dist tp (0, p₀) < δ →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ × (Fin 2 → ℝ) => vdpFlow x.1 x.2) tp := by
  -- Define Ψ : (ℝ × ℝ²) × PathSpace → (ℝ × ℝ²) × PathSpace
  -- Ψ((t, p), u) = ((t, p), u - const p - t • volterra (vdpPath u))
  let E := (ℝ × (Fin 2 → ℝ)) × PathSpace
  let G : E → PathSpace := fun x =>
    x.2 - constPathCLM x.1.2 - x.1.1 • volterraCLM (vdpPath x.2)
  let Ψ : E → E := fun x => (x.1, G x)
  have hG_sm : ContDiff ℝ (⊤ : ℕ∞) G := by
    have ht : ContDiff ℝ (⊤ : ℕ∞) (fun x : E => x.1.1) := contDiff_fst.comp contDiff_fst
    have hp : ContDiff ℝ (⊤ : ℕ∞) (fun x : E => constPathCLM x.1.2) :=
      constPathCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)
    have hu : ContDiff ℝ (⊤ : ℕ∞) (fun x : E => x.2) := contDiff_snd
    have hvolt : ContDiff ℝ (⊤ : ℕ∞) (fun x : E => volterraCLM (vdpPath x.2)) :=
      volterraCLM.contDiff.comp (contDiff_vdpPath.comp hu)
    exact (hu.sub hp).sub (ht.smul hvolt)
  have hΨ_sm : ContDiff ℝ (⊤ : ℕ∞) Ψ := contDiff_fst.prodMk hG_sm
  let u₀ : PathSpace := constPathCLM p₀
  let x₀ : E := ((0, p₀), u₀)
  have hΨ_x₀ : Ψ x₀ = ((0, p₀), 0) := by
    simp [Ψ, G, x₀, u₀]
  -- Exact derivative of Ψ at x₀ (since t₀ = 0, the K term vanishes completely!)
  let v₀ : PathSpace := volterraCLM (vdpPath u₀)
  let dG : E →L[ℝ] PathSpace :=
    ContinuousLinearMap.snd ℝ (ℝ × (Fin 2 → ℝ)) PathSpace -
    constPathCLM.comp ((ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ × (Fin 2 → ℝ)) PathSpace)) -
    ((ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ × (Fin 2 → ℝ)) PathSpace)).smulRight v₀
  let L : E ≃L[ℝ] E :=
    { toLinearMap :=
        ((ContinuousLinearMap.fst ℝ (ℝ × (Fin 2 → ℝ)) PathSpace).prod dG).toLinearMap
      invFun := fun y => (y.1, y.2 + constPathCLM y.1.2 + y.1.1 • v₀)
      left_inv := fun ⟨⟨t, p⟩, u⟩ => by
        refine Prod.ext rfl ?_
        ext τ i
        change (u τ i - p i - t * v₀ τ i) + p i + t * v₀ τ i = u τ i
        ring
      right_inv := fun ⟨⟨t, p⟩, u⟩ => by
        refine Prod.ext rfl ?_
        ext τ i
        change (u τ i + p i + t * v₀ τ i) - p i - t * v₀ τ i = u τ i
        ring
      continuous_toFun :=
        ((ContinuousLinearMap.fst ℝ (ℝ × (Fin 2 → ℝ)) PathSpace).prod dG).continuous
      continuous_invFun := by
        refine continuous_fst.prodMk ?_
        exact (continuous_snd.add (constPathCLM.continuous.comp
          (continuous_snd.comp continuous_fst))).add
          ((continuous_fst.comp continuous_fst).smul continuous_const) }
  have hΨ_fd : HasFDerivAt Ψ (L : E →L[ℝ] E) x₀ := by
    refine (ContinuousLinearMap.fst ℝ (ℝ × (Fin 2 → ℝ)) PathSpace).hasFDerivAt.prodMk ?_
    have h1 := (ContinuousLinearMap.snd ℝ (ℝ × (Fin 2 → ℝ)) PathSpace).hasFDerivAt (x := x₀)
    have h2 := (constPathCLM.comp ((ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ × (Fin 2 → ℝ)) PathSpace))).hasFDerivAt (x := x₀)
    have ht_fd := ((ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ × (Fin 2 → ℝ)) PathSpace)).hasFDerivAt (x := x₀)
    have hvolt_fd : HasFDerivAt (fun x : E => volterraCLM (vdpPath x.2))
        (volterraCLM.comp ((fderiv ℝ vdpPath u₀).comp
          (ContinuousLinearMap.snd ℝ (ℝ × (Fin 2 → ℝ)) PathSpace))) x₀ := by
      have hvp : HasFDerivAt vdpPath (fderiv ℝ vdpPath u₀) u₀ :=
        (contDiff_vdpPath.differentiable (by simp) u₀).hasFDerivAt
      have hcomp_vp : HasFDerivAt (fun x : E => vdpPath x.2)
          ((fderiv ℝ vdpPath u₀).comp
            (ContinuousLinearMap.snd ℝ (ℝ × (Fin 2 → ℝ)) PathSpace)) x₀ :=
        HasFDerivAt.comp (g := vdpPath) x₀ hvp h1
      exact volterraCLM.hasFDerivAt.comp x₀ hcomp_vp
    have hsmul := ht_fd.smul hvolt_fd
    have hsmul' : HasFDerivAt (fun x : E => x.1.1 • volterraCLM (vdpPath x.2))
        (((ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp
          (ContinuousLinearMap.fst ℝ (ℝ × (Fin 2 → ℝ)) PathSpace)).smulRight v₀) x₀ := by
      refine hsmul.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨⟨dt, dp⟩, du⟩ =>
        ContinuousMap.ext fun τ => funext fun i => ?_
      change (0 : ℝ) * _ + dt * v₀ τ i = dt * v₀ τ i; ring
    exact (h1.sub h2).sub hsmul'
  have hΨ_at : ContDiffAt ℝ (⊤ : ℕ∞) Ψ x₀ := hΨ_sm.contDiffAt
  have hΨ_strict : HasStrictFDerivAt Ψ (L : E →L[ℝ] E) x₀ :=
    hΨ_at.hasStrictFDerivAt' hΨ_fd (by simp)
  let φ := hΨ_strict.toOpenPartialHomeomorph Ψ
  have hsrc : x₀ ∈ φ.source := hΨ_strict.mem_toOpenPartialHomeomorph_source
  -- On a small neighborhood of (0, p₀), the true rescaled flow path lies in φ.source,
  -- so φ.symm ((t, p), 0) has second component τ ↦ vdpFlow (t * τ) p!
  let δ : ℝ := localStep (‖p₀‖ + 1) / 2
  have hδ : 0 < δ := half_pos (localStep_pos _ (by positivity))
  have hpath_eq : ∀ᶠ tp : ℝ × (Fin 2 → ℝ) in nhds (0, p₀),
      vdpFlow tp.1 tp.2 = evalOneCLM (φ.symm (tp, 0)).2 := by
    -- Show (t, p) ↦ ((t, p), τ ↦ vdpFlow (t * τ) p) tends to x₀ as (t, p) → (0, p₀)
    rcases Metric.isOpen_iff.mp φ.open_source x₀ hsrc with ⟨ε, hε, hε_src⟩
    let R₁ : ℝ := ‖p₀‖ + 1
    let M₁ : ℝ := (vdpLip (R₁ + 1) : ℝ) * (R₁ + 1) + 1
    have hM₁ : 0 < M₁ := by positivity
    let η : ℝ := min δ (min (ε / 2 / M₁) (min (ε / 2) (1 / 2)))
    have hη : 0 < η := lt_min hδ (lt_min (by positivity) (lt_min (half_pos hε) (by norm_num)))
    have hnear : ∀ᶠ tp : ℝ × (Fin 2 → ℝ) in nhds (0, p₀),
        |tp.1| < η ∧ ‖tp.2 - p₀‖ < η := by
      have h1 : ∀ᶠ tp : ℝ × (Fin 2 → ℝ) in nhds (0, p₀), |tp.1| < η := by
        filter_upwards [continuous_fst.continuousAt.eventually (Metric.ball_mem_nhds (0 : ℝ) hη)]
          with tp htp
        simpa [Metric.mem_ball, Real.dist_eq] using htp
      have h2 : ∀ᶠ tp : ℝ × (Fin 2 → ℝ) in nhds (0, p₀), ‖tp.2 - p₀‖ < η := by
        filter_upwards [continuous_snd.continuousAt.eventually (Metric.ball_mem_nhds p₀ hη)]
          with tp htp
        simpa [Metric.mem_ball, dist_eq_norm] using htp
      exact h1.and h2
    filter_upwards [hnear] with ⟨t, p⟩ ⟨htη, hpη⟩
    have hpR : ‖p‖ ≤ R₁ := by
      have : η ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      calc ‖p‖ ≤ ‖p - p₀‖ + ‖p₀‖ := (by
        simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub p p₀ 0)
        _ ≤ R₁ := by dsimp [R₁]; linarith
    have htδ : |t| < δ := lt_of_lt_of_le htη (min_le_left _ _)
    have hloc_le : localStep R₁ ≤ localStep ‖p‖ := by
      dsimp [localStep]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h1 : (vdpLip (‖p‖ + 1) : ℝ) ≤ (vdpLip (R₁ + 1) : ℝ) := by
        change 2 + 3 * (‖p‖ + 1) ^ 2 ≤ 2 + 3 * (R₁ + 1) ^ 2; nlinarith [norm_nonneg p]
      have hv2 : 0 ≤ (vdpLip (‖p‖ + 1) : ℝ) := (vdpLip (‖p‖ + 1)).2; nlinarith [norm_nonneg p]
    rcases vdp_local_exists R₁ (by positivity) p hpR with ⟨γ, hγ0, hγd, hγbd⟩
    have hflow_γ : ∀ s ∈ Ioo (-localStep R₁) (localStep R₁), vdpFlow s p = γ s := by
      intro s hs
      exact vdpFlow_eq_of_sol (a := -localStep R₁) (b := localStep R₁) (by linarith)
        ⟨neg_lt_zero.mpr (localStep_pos R₁ (by positivity)), localStep_pos R₁ (by positivity)⟩
        hγ0 (fun r hr => (hγd r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)) hs
    have hts_in : ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 → t * s ∈ Ioo (-localStep R₁) (localStep R₁) := by
      intro s hs
      have habs : |t * s| < δ := by
        rw [abs_mul, abs_of_nonneg hs.1]
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · simpa using htδ
        · calc |t| * s ≤ |t| * 1 := mul_le_mul_of_nonneg_left hs.2 (abs_nonneg t)
            _ < δ := by simpa using htδ
      rw [abs_lt] at habs
      exact ⟨by dsimp [δ] at habs; linarith [habs.1, hδ],
             by dsimp [δ] at habs; linarith [habs.2, hδ]⟩
    let utp : PathSpace :=
      ⟨fun τ => vdpFlow (t * (τ : ℝ)) p,
        by
          have : (fun τ : Icc (0 : ℝ) 1 => vdpFlow (t * (τ : ℝ)) p) =
              fun τ : Icc (0 : ℝ) 1 => γ (t * (τ : ℝ)) :=
            funext fun τ => hflow_γ _ (hts_in τ.1 τ.2)
          rw [this]
          refine ContinuousOn.comp_continuous
            (fun r hr => (hγd r hr).continuousWithinAt)
            (continuous_const.mul continuous_subtype_val)
            (fun τ => Ioo_subset_Icc_self (hts_in τ.1 τ.2))⟩
    -- Verify G ((t, p), utp) = 0 by FTC
    have hGutp : G ((t, p), utp) = 0 := by
      ext τ i
      change utp τ i - p i - t * volterraCLM (vdpPath utp) τ i = 0
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (τ : ℝ),
          HasDerivAt (fun r => vdpFlow (t * r) p i) (t * vdp (vdpFlow (t * s) p) i) s := by
        intro s hs
        rw [uIcc_of_le τ.2.1] at hs
        have hsin : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans τ.2.2⟩
        have hd1 := hasDerivAt_vdpFlow p (lt_of_le_of_lt (by linarith) (hts_in s hsin).1)
        have hmul_d : HasDerivAt (fun r : ℝ => t * r) t s := by
          simpa using (hasDerivAt_id s).const_mul t
        have hd2 : HasDerivAt (fun r : ℝ => vdpFlow (t * r) p) (t • vdp (vdpFlow (t * s) p)) s :=
          by simpa [Function.comp_def] using hd1.hasFDerivAt.comp_hasDerivAt s hmul_d
        exact (hasDerivAt_pi.mp hd2) i
      have hint : IntervalIntegrable (fun s => t * vdp (vdpFlow (t * s) p) i)
          volume 0 (τ : ℝ) := by
        have hc : ContinuousOn (fun s => t * vdp (vdpFlow (t * s) p) i) (Icc 0 (τ : ℝ)) :=
          continuousOn_const.mul (((continuous_apply i).comp
            contDiff_vdp.continuous).comp_continuousOn
            (fun r hr => ((hasDerivAt_vdpFlow p (lt_of_le_of_lt (by linarith)
              (hts_in r ⟨hr.1, hr.2.trans τ.2.2⟩).1)).continuousAt.comp
              (continuous_const.mul continuous_id).continuousAt).continuousWithinAt))
        exact hc.intervalIntegrable_of_Icc τ.2.1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      rw [intervalIntegral.integral_const_mul] at hftc
      have hveq : volterraCLM (vdpPath utp) τ i =
          ∫ s in (0 : ℝ)..(τ : ℝ), vdp (vdpFlow (t * s) p) i := by
        change (∫ s in (0 : ℝ)..(τ : ℝ), vdpPath utp ⟨max 0 (min 1 s), _⟩ i) = _
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le τ.2.1] at hs
        have hmax : max 0 (min 1 s) = s := by
          rw [min_eq_right (hs.2.trans τ.2.2), max_eq_right hs.1]
        simp only [vdpPath_apply, utp, ContinuousMap.coe_mk, hmax]
      rw [hveq, hftc]
      have h0z : vdpFlow (t * 0) p i = p i := by simp [vdpFlow_zero]
      have h1z : utp τ i = vdpFlow (t * (τ : ℝ)) p i := rfl
      rw [h0z, h1z]; ring
    -- Verify ((t, p), utp) ∈ φ.source (distance < ε from x₀)
    have hdist_src : ((t, p), utp) ∈ φ.source := by
      apply hε_src
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      have hη3 : η ≤ ε / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hη2 : η ≤ ε / 2 / M₁ := (min_le_right _ _).trans (min_le_left _ _)
      refine ⟨?_, ?_⟩
      · rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by rw [Real.dist_eq, sub_zero]; linarith,
               by rw [dist_eq_norm]; linarith⟩
      · rw [dist_eq_norm]
        refine lt_of_le_of_lt (ContinuousMap.norm_le _ (by positivity) |>.mpr fun τ => ?_)
          (show M₁ * |t| + ‖p - p₀‖ < ε by
            have h1 : M₁ * |t| < ε / 2 := by
              calc M₁ * |t| < M₁ * η := mul_lt_mul_of_pos_left htη hM₁
                _ ≤ M₁ * (ε / 2 / M₁) := mul_le_mul_of_nonneg_left hη2 hM₁.le
                _ = ε / 2 := mul_div_cancel₀ _ hM₁.ne'
            linarith)
        calc ‖(utp - u₀) τ‖ = ‖utp τ - p₀‖ := rfl
          _ ≤ ‖utp τ - p‖ + ‖p - p₀‖ := by
              exact norm_sub_le_norm_sub_add_norm_sub (utp τ) p p₀
          _ ≤ M₁ * |t| + ‖p - p₀‖ := by
              refine add_le_add_left ?_ _
              have heq : utp τ - p = t • volterraCLM (vdpPath utp) τ := by
                have := congrArg (fun f : PathSpace => f τ) hGutp
                change utp τ - p - t • volterraCLM (vdpPath utp) τ = 0 at this
                exact sub_eq_zero.mp this
              rw [heq, norm_smul, Real.norm_eq_abs, mul_comm]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg t)
              calc ‖volterraCLM (vdpPath utp) τ‖
                  ≤ ‖volterraCLM (vdpPath utp)‖ := ContinuousMap.norm_coe_le_norm _ τ
                _ ≤ ‖vdpPath utp‖ := volterraFun_norm_le _
                _ ≤ M₁ := by
                    rw [ContinuousMap.norm_le _ hM₁.le]
                    intro σ
                    rw [vdpPath_apply]
                    have hbd : ‖utp σ‖ ≤ R₁ + 1 := by
                      change ‖vdpFlow (t * σ.1) p‖ ≤ R₁ + 1
                      rw [hflow_γ _ (hts_in σ.1 σ.2)]
                      exact hγbd _ (Ioo_subset_Icc_self (hts_in σ.1 σ.2))
                    refine (vdp_norm_le (R₁ + 1) (by positivity)
                      (by rwa [Metric.mem_closedBall, dist_zero_right])).trans ?_
                    dsimp [M₁]; linarith
    have hφ_app : φ ((t, p), utp) = ((t, p), 0) := by
      change Ψ ((t, p), utp) = ((t, p), 0)
      simp [Ψ, hGutp]
    have hsymm : φ.symm ((t, p), 0) = ((t, p), utp) := by
      rw [← hφ_app]; exact φ.left_inv hdist_src
    rw [hsymm]; change vdpFlow t p = vdpFlow (t * 1) p; rw [mul_one]
  have hsymm_nhds : ∀ᶠ y : E in nhds ((0, p₀), (0 : PathSpace)),
      ContDiffAt ℝ (⊤ : ℕ∞) φ.symm y := by
    rw [← hΨ_x₀]; exact contDiffAt_symm_nhds hΨ_sm hΨ_fd hΨ_strict
  have hinj_c : ContinuousAt (fun tp : ℝ × (Fin 2 → ℝ) => (tp, (0 : PathSpace))) (0, p₀) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hall : ∀ᶠ tp : ℝ × (Fin 2 → ℝ) in nhds (0, p₀),
      ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ × (Fin 2 → ℝ) => vdpFlow x.1 x.2) tp := by
    filter_upwards [eventually_eventually_nhds.mpr hpath_eq,
      hinj_c.eventually hsymm_nhds] with tp hpeq hsm
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x : ℝ × (Fin 2 → ℝ) => evalOneCLM (φ.symm (x, 0)).2) tp :=
      evalOneCLM.contDiff.contDiffAt.comp tp
        (contDiff_snd.contDiffAt.comp tp
          (hsm.comp tp (contDiffAt_id.prodMk contDiffAt_const)))
    exact hcomp.congr_of_eventuallyEq hpeq
  rcases Metric.mem_nhds_iff.mp hall with ⟨δ, hδ, hball⟩
  exact ⟨δ, hδ, fun tp htp => hball htp⟩

lemma contDiffAt_vdpFlow_zero (p₀ : Fin 2 → ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun tp : ℝ × (Fin 2 → ℝ) => vdpFlow tp.1 tp.2) (0, p₀) := by
  rcases eventually_contDiffAt_vdpFlow_zero p₀ with ⟨δ, hδ, hball⟩
  exact hball (0, p₀) (by simpa using hδ)

lemma continuous_localStep_norm : Continuous (fun r : Fin 2 → ℝ => localStep ‖r‖) := by
  have hden : Continuous (fun r : Fin 2 → ℝ =>
      2 * (2 + 3 * (‖r‖ + 1) ^ 2) * (‖r‖ + 1) + 2) :=
    ((continuous_const.mul (continuous_const.add
      (continuous_const.mul ((continuous_norm.add continuous_const).pow 2)))).mul
      (continuous_norm.add continuous_const)).add continuous_const
  exact continuous_const.div hden fun r => by positivity

/-- For every `p₀` and `t₀ ≥ 0`, `vdpFlow` is jointly `C^∞` at `(t₀, p₀)`. -/
theorem contDiffAt_vdpFlow {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (p₀ : Fin 2 → ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun tp : ℝ × (Fin 2 → ℝ) => vdpFlow tp.1 tp.2) (t₀, p₀) := by
  -- First get for each fixed small step `s ≥ 0` that `p ↦ vdpFlow s p` is `C^∞` at any `q`
  have hsmall : ∀ q : Fin 2 → ℝ, ∃ δ > 0, ∀ s, |s| < δ →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun tp : ℝ × (Fin 2 → ℝ) => vdpFlow tp.1 tp.2) (s, q) := by
    intro q
    rcases eventually_contDiffAt_vdpFlow_zero q with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have hmem : (s, q) ∈ Metric.ball (0, q) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq] using hs, by simp [hδ]⟩
    exact hball _ hmem
  -- Compactness of the trajectory image `{vdpFlow s p₀ | s ∈ [0, t₀]}` gives a uniform step δ₀ > 0
  have htraj_cont : ContinuousOn (fun s => vdpFlow s p₀) (Icc 0 t₀) := fun s hs =>
    (hasDerivAt_vdpFlow p₀ (lt_of_lt_of_le
      (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) hs.1)).continuousAt.continuousWithinAt
  have hK : IsCompact ((fun s => vdpFlow s p₀) '' Icc 0 t₀) :=
    isCompact_Icc.image_of_continuousOn htraj_cont
  rcases hK.exists_bound_of_continuousOn continuousOn_id with ⟨B, hB⟩
  let R : ℝ := max B 0 + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith [le_max_right B 0]
  let step_bound : ℝ := localStep R / 2
  have hsb : 0 < step_bound := half_pos (localStep_pos R (by positivity))
  -- Cover [0, t₀] by finitely many steps of size < min δ(q) step_bound:
  -- Prove by openness/connectedness that S = {t ∈ [0, t₀] | ContDiffAt ℝ ⊤ flow (t, p₀)} = [0, t₀]!
  let Gset : Set ℝ := {t ∈ Icc 0 t₀ |
    ContDiffAt ℝ (⊤ : ℕ∞) (fun tp : ℝ × (Fin 2 → ℝ) => vdpFlow tp.1 tp.2) (t, p₀)}
  have h0G : (0 : ℝ) ∈ Gset := ⟨⟨le_rfl, ht₀⟩, contDiffAt_vdpFlow_zero p₀⟩
  have hstep_fwd : ∀ t ∈ Gset, ∃ η > 0, ∀ t' ∈ Icc 0 t₀, |t' - t| < η → t' ∈ Gset := by
    intro t ⟨htI, htcd⟩
    let q := vdpFlow t p₀
    rcases hsmall q with ⟨δq, hδq, hδq_cd⟩
    let η : ℝ := min (δq / 2) (localStep ‖q‖ / 2)
    have hη : 0 < η := lt_min (half_pos hδq) (half_pos (localStep_pos _ (norm_nonneg _)))
    refine ⟨η, hη, fun t' ht'I hdt => ⟨ht'I, ?_⟩⟩
    have hmap : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => vdpFlow t p) p₀ :=
      htcd.comp p₀ (contDiffAt_const.prodMk contDiffAt_id)
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun tp : ℝ × (Fin 2 → ℝ) => vdpFlow (tp.1 - t) (vdpFlow t tp.2)) (t', p₀) := by
      have harg : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun tp : ℝ × (Fin 2 → ℝ) => (tp.1 - t, vdpFlow t tp.2)) (t', p₀) :=
        (contDiff_fst.contDiffAt.sub contDiffAt_const).prodMk
          (hmap.comp (t', p₀) contDiff_snd.contDiffAt)
      exact (hδq_cd (t' - t) (lt_of_lt_of_le hdt ((min_le_left _ _).trans (by linarith)))).comp
        (t', p₀) harg
    -- Show vdpFlow s p = vdpFlow (s - t) (vdpFlow t p) near (t', p₀)
    have hcont_ls : Continuous (fun r : Fin 2 → ℝ => localStep ‖r‖) := continuous_localStep_norm
    have hev : (fun tp : ℝ × (Fin 2 → ℝ) => vdpFlow (tp.1 - t) (vdpFlow t tp.2)) =ᶠ[nhds (t', p₀)]
        (fun tp => vdpFlow tp.1 tp.2) := by
      have h1 : ∀ᶠ tp : ℝ × (Fin 2 → ℝ) in nhds (t', p₀),
          -localStep ‖tp.2‖ < tp.1 ∧ -localStep ‖tp.2‖ < t := by
        have ha : -localStep ‖p₀‖ < t' :=
          lt_of_lt_of_le (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) ht'I.1
        have hb : -localStep ‖p₀‖ < t :=
          lt_of_lt_of_le (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) htI.1
        have c1 : ContinuousAt (fun tp : ℝ × (Fin 2 → ℝ) => tp.1 + localStep ‖tp.2‖) (t', p₀) :=
          continuous_fst.continuousAt.add (hcont_ls.continuousAt.comp continuous_snd.continuousAt)
        have c2 : ContinuousAt (fun tp : ℝ × (Fin 2 → ℝ) => t + localStep ‖tp.2‖) (t', p₀) :=
          continuousAt_const.add (hcont_ls.continuousAt.comp continuous_snd.continuousAt)
        have hp1 : (0 : ℝ) < t' + localStep ‖p₀‖ := by linarith
        have hp2 : (0 : ℝ) < t + localStep ‖p₀‖ := by linarith
        exact ((c1.eventually (Ioi_mem_nhds hp1)).mono fun tp h => by
          linarith [show 0 < tp.1 + localStep ‖tp.2‖ from h]).and
          ((c2.eventually (Ioi_mem_nhds hp2)).mono fun tp h => by
            linarith [show 0 < t + localStep ‖tp.2‖ from h])
      have h2 : ∀ᶠ tp : ℝ × (Fin 2 → ℝ) in nhds (t', p₀),
          -localStep ‖vdpFlow t tp.2‖ < tp.1 - t := by
        have hc : ContinuousAt (fun tp : ℝ × (Fin 2 → ℝ) => -localStep ‖vdpFlow t tp.2‖) (t', p₀) :=
          ContinuousAt.comp (f := fun tp : ℝ × (Fin 2 → ℝ) =>
            vdpFlow t tp.2) hcont_ls.neg.continuousAt (ContinuousAt.comp (g := fun p =>
              vdpFlow t p) hmap.continuousAt continuous_snd.continuousAt)
        have hlt : -localStep ‖q‖ < t' - t := by
          have : |t' - t| < localStep ‖q‖ / 2 := lt_of_lt_of_le hdt (min_le_right _ _)
          have hpos := localStep_pos ‖q‖ (norm_nonneg q)
          rw [abs_lt] at this; linarith
        have hc2 : ContinuousAt (fun tp : ℝ × (Fin 2 → ℝ) =>
          (tp.1 - t) - (-localStep ‖vdpFlow t tp.2‖)) (t', p₀) :=
          (continuous_fst.continuousAt.sub continuousAt_const).sub hc
        have hp2 : (0 : ℝ) < (t' - t) - (-localStep ‖q‖) := by linarith
        exact (hc2.eventually (Ioi_mem_nhds hp2)).mono fun tp htp =>
          by linarith [show 0 < (tp.1 - t) - (-localStep ‖vdpFlow t tp.2‖) from htp]
      filter_upwards [h1, h2] with ⟨s, p⟩ ⟨hs1, ht1⟩ hst
      simpa only [sub_add_cancel] using (vdpFlow_add p ht1 hst (by
        simpa only [sub_add_cancel] using hs1)).symm
    exact hcomp.congr_of_eventuallyEq hev.symm
  -- Connectedness of Icc 0 t₀: let Gset' = {t ∈ [0, t₀] | Icc 0 t ⊆ Gset}
  let sstar : ℝ := sSup {t ∈ Icc 0 t₀ | Icc 0 t ⊆ Gset}
  have hne : {t ∈ Icc 0 t₀ | Icc 0 t ⊆ Gset}.Nonempty :=
    ⟨0, ⟨le_rfl, ht₀⟩, fun x hx => by
      have : x = 0 := le_antisymm hx.2 hx.1; rwa [this]⟩
  have hbdd : BddAbove {t ∈ Icc 0 t₀ | Icc 0 t ⊆ Gset} := ⟨t₀, fun x hx => hx.1.2⟩
  have hs_I : sstar ∈ Icc 0 t₀ :=
    ⟨le_csSup hbdd ⟨⟨le_rfl, ht₀⟩, fun x hx => by
      have : x = 0 := le_antisymm hx.2 hx.1; rwa [this]⟩,
     csSup_le hne fun x hx => hx.1.2⟩
  -- Show sstar ∈ Gset (by stepping backward into the interval if sstar > 0)
  have hs_G : sstar ∈ Gset := by
    rcases eq_or_lt_of_le hs_I.1 with heq | hpos
    · rwa [← heq]
    · let q := vdpFlow sstar p₀
      rcases hsmall q with ⟨δq, hδq, _⟩
      -- Choose t₁ < sstar sufficiently close to sstar with t₁ ∈ Gset
      let r₀ : ℝ := min sstar (min (localStep R / 2) (δq / 2))
      have hr₀ : 0 < r₀ := lt_min hpos (lt_min hsb (half_pos hδq))
      -- Get uniform small-time radius at vdpFlow t₁ p₀ for t₁ near sstar:
      -- Use hsmall q to pick t₁ with sstar - t₁ < η(t₁)!
      have hcont_q : ContinuousWithinAt (fun s => vdpFlow s p₀) (Icc 0 t₀) sstar :=
        htraj_cont sstar hs_I
      rcases eventually_contDiffAt_vdpFlow_zero q with ⟨εU, hεU, hballU⟩
      have hclose : ∀ᶠ s in nhdsWithin sstar (Icc 0 t₀), ‖vdpFlow s p₀ - q‖ < εU / 2 :=
        hcont_q.eventually (Filter.mem_of_superset (Metric.ball_mem_nhds q (half_pos hεU)) fun x hx
          => by simpa [Metric.mem_ball, dist_eq_norm] using hx)
      rcases Metric.mem_nhdsWithin_iff.mp hclose with ⟨ε₁, hε₁, hε₁bd⟩
      let gap : ℝ := min sstar (min (ε₁ / 2) (min (εU / 2) (localStep R / 2)))
      have hgap : 0 < gap :=
        lt_min hpos (lt_min (half_pos hε₁) (lt_min (half_pos hεU) hsb))
      rcases exists_lt_of_lt_csSup hne (sub_lt_self sstar hgap) with ⟨t₂, ht₂mem, ht₂gt⟩
      have ht₂_le : t₂ ≤ sstar := le_csSup hbdd ht₂mem
      let t₁ : ℝ := t₂
      have ht₁_G : t₁ ∈ Gset := ht₂mem.2 ⟨ht₂mem.1.1, le_rfl⟩
      have ht₁_gap : sstar - t₁ < gap := by linarith
      have ht₁_ε₁ : dist t₁ sstar < ε₁ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]
        have : gap ≤ ε₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      have hq₁_close : ‖vdpFlow t₁ p₀ - q‖ < εU / 2 :=
        hε₁bd ⟨ht₁_ε₁, ht₂mem.1⟩
      have hst_close : |sstar - t₁| < εU / 2 := by
        rw [abs_of_nonneg (by linarith)]
        exact lt_of_lt_of_le ht₁_gap
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hmem_ball : (sstar - t₁, vdpFlow t₁ p₀) ∈ Metric.ball (0, q) εU := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by rw [Real.dist_eq, sub_zero]; linarith,
               by rw [dist_eq_norm]; linarith⟩
      have hcd_step : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun tp : ℝ × (Fin 2 → ℝ) => vdpFlow tp.1 tp.2) (sstar - t₁, vdpFlow t₁ p₀) :=
        hballU _ hmem_ball
      refine ⟨hs_I, ?_⟩
      have hmap : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => vdpFlow t₁ p) p₀ :=
        ht₁_G.2.comp p₀ (contDiffAt_const.prodMk contDiffAt_id)
      have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun tp : ℝ × (Fin 2 → ℝ) => vdpFlow (tp.1 - t₁) (vdpFlow t₁ tp.2)) (sstar, p₀) :=
        hcd_step.comp (sstar, p₀) <|
          (contDiff_fst.contDiffAt.sub contDiffAt_const).prodMk
            (hmap.comp (sstar, p₀) contDiff_snd.contDiffAt)
      have hcont_ls : Continuous (fun r : Fin 2 → ℝ => localStep ‖r‖) := continuous_localStep_norm
      have hev : (fun tp : ℝ × (Fin 2 → ℝ) => vdpFlow (tp.1 - t₁) (vdpFlow t₁ tp.2)) =ᶠ[nhds (sstar,
        p₀)]
          (fun tp => vdpFlow tp.1 tp.2) := by
        have h1 : ∀ᶠ tp : ℝ × (Fin 2 → ℝ) in nhds (sstar, p₀),
            -localStep ‖tp.2‖ < tp.1 ∧ -localStep ‖tp.2‖ < t₁ := by
          have hlsp := localStep_pos ‖p₀‖ (norm_nonneg p₀)
          have c1 : ContinuousAt (fun tp : ℝ × (Fin 2 → ℝ) => tp.1 + localStep ‖tp.2‖) (sstar,
            p₀) :=
            continuous_fst.continuousAt.add (hcont_ls.continuousAt.comp continuous_snd.continuousAt)
          have c2 : ContinuousAt (fun tp : ℝ × (Fin 2 → ℝ) => t₁ + localStep ‖tp.2‖) (sstar, p₀) :=
            continuousAt_const.add (hcont_ls.continuousAt.comp continuous_snd.continuousAt)
          have hp1 : (0 : ℝ) < sstar + localStep ‖p₀‖ := by linarith [hs_I.1]
          have hp2 : (0 : ℝ) < t₁ + localStep ‖p₀‖ := by linarith [ht₁_G.1.1]
          exact ((c1.eventually (Ioi_mem_nhds hp1)).mono fun tp h => by
            linarith [show 0 < tp.1 + localStep ‖tp.2‖ from h]).and
            ((c2.eventually (Ioi_mem_nhds hp2)).mono fun tp h => by
              linarith [show 0 < t₁ + localStep ‖tp.2‖ from h])
        have h2 : ∀ᶠ tp : ℝ × (Fin 2 → ℝ) in nhds (sstar, p₀),
            -localStep ‖vdpFlow t₁ tp.2‖ < tp.1 - t₁ := by
          have hc : ContinuousAt
              (fun tp : ℝ × (Fin 2 → ℝ) => (tp.1 - t₁) + localStep ‖vdpFlow t₁ tp.2‖) (sstar, p₀) :=
            (continuous_fst.continuousAt.sub continuousAt_const).add
              (ContinuousAt.comp (f := fun tp : ℝ × (Fin 2 → ℝ) =>
                vdpFlow t₁ tp.2) hcont_ls.continuousAt (ContinuousAt.comp (g := fun p =>
                  vdpFlow t₁ p) hmap.continuousAt continuous_snd.continuousAt))
          have hpos2 : 0 < (sstar - t₁) + localStep ‖vdpFlow t₁ p₀‖ := by
            have := localStep_pos ‖vdpFlow t₁ p₀‖ (norm_nonneg _)
            linarith
          exact (hc.eventually (Ioi_mem_nhds hpos2)).mono fun tp htp => by
            linarith [show 0 < (tp.1 - t₁) + localStep ‖vdpFlow t₁ tp.2‖ from htp]
        filter_upwards [h1, h2] with ⟨s, p⟩ ⟨hs1, ht1⟩ hst
        simpa only [sub_add_cancel] using (vdpFlow_add p ht1 hst (by
          simpa only [sub_add_cancel] using hs1)).symm
      exact hcomp.congr_of_eventuallyEq hev.symm
  -- Now if sstar < t₀, hstep_fwd extends past sstar, contradiction!
  have hs_eq : sstar = t₀ := by
    refine le_antisymm hs_I.2 ?_
    by_contra hlt; push Not at hlt
    rcases hstep_fwd sstar hs_G with ⟨η, hη, hηG⟩
    let s' : ℝ := min t₀ (sstar + η / 2)
    have hs'_mem : s' ∈ {t ∈ Icc 0 t₀ | Icc 0 t ⊆ Gset} := by
      refine ⟨⟨le_min ht₀ (by linarith [hs_I.1]), min_le_left _ _⟩, fun x hx => ?_⟩
      by_cases hxs : sstar - η / 2 < x
      · refine hηG x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩ ?_
        have : x ≤ sstar + η / 2 := hx.2.trans (min_le_right _ _)
        rw [abs_lt]; exact ⟨by linarith, by linarith⟩
      · push Not at hxs
        rcases exists_lt_of_lt_csSup hne (by linarith : sstar - η / 2 < sstar) with ⟨t₂, ht₂, hgt⟩
        exact ht₂.2 ⟨hx.1, by linarith⟩
    have hle := le_csSup hbdd hs'_mem
    have : sstar < s' := lt_min hlt (by linarith)
    linarith
  rw [hs_eq] at hs_G
  exact hs_G.2

/-- Invertibility of the spatial derivative `fderiv ℝ (vdpFlow t₀) p₀` for every `t₀ ≥ 0`. -/
lemma fderiv_vdpFlow_bijective {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (p₀ : Fin 2 → ℝ) :
    Function.Bijective (fderiv ℝ (fun p => vdpFlow t₀ p) p₀) := by
  -- Prove {t ∈ [0, t₀] | Bijective (fderiv (vdpFlow t) p₀)} by decomposing into small steps!
  have hsmall_inv : ∀ q : Fin 2 → ℝ, ∃ δ > 0, ∀ s, 0 ≤ s → s ≤ δ →
      Function.Bijective (fderiv ℝ (fun p => vdpFlow s p) q) := by
    intro q
    let q' := fun s => vdpFlow s q
    let δ : ℝ := min (localStep ‖q‖ / 2) (localStep (‖q‖ + 1) / 2)
    have hδ : 0 < δ := lt_min (half_pos (localStep_pos _ (norm_nonneg _)))
      (half_pos (localStep_pos _ (by positivity)))
    -- Use continuity of (s, p) ↦ vdpFlow s p near (0, q)
    have hcont_ls : Continuous (fun r : Fin 2 → ℝ => localStep ‖r‖) := continuous_localStep_norm
    rcases eventually_contDiffAt_vdpFlow_zero q with ⟨ε, hε, hballU⟩
    -- Pick δ₁ > 0 so for 0 ≤ s ≤ δ₁, vdpFlow (-s) (vdpFlow s p) = p near q and (-s, vdpFlow s q) ∈
    -- ball (0,q) ε
    have hcont_s : ContinuousAt (fun s => vdpFlow s q) 0 :=
      (hasDerivAt_vdpFlow q (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _)))).continuousAt
    have h1 : ∀ᶠ s in nhds (0 : ℝ),
        ‖vdpFlow s q - q‖ < ε / 2 ∧ |s| < localStep ‖vdpFlow s q‖ / 2 := by
      have ha : ∀ᶠ s in nhds (0 : ℝ), ‖vdpFlow s q - q‖ < ε / 2 :=
        hcont_s.eventually (Filter.mem_of_superset (Metric.ball_mem_nhds (vdpFlow 0 q) (half_pos
          hε))
          fun x hx => by simpa [vdpFlow_zero, Metric.mem_ball, dist_eq_norm] using hx)
      have hb : ContinuousAt (fun s => localStep ‖vdpFlow s q‖ / 2 - |s|) 0 :=
        ((hcont_ls.continuousAt.comp hcont_s).div_const 2).sub continuous_abs.continuousAt
      have hbp : 0 < localStep ‖vdpFlow 0 q‖ / 2 - |(0 : ℝ)| := by
        rw [vdpFlow_zero, abs_zero, sub_zero]; exact half_pos (localStep_pos _ (norm_nonneg _))
      exact ha.and ((hb.eventually (Ioi_mem_nhds hbp)).mono fun s hs => by
        linarith [show 0 < localStep ‖vdpFlow s q‖ / 2 - |s| from hs])
    rcases Metric.mem_nhds_iff.mp h1 with ⟨ε₁, hε₁, hε₁bd⟩
    let δ₁ : ℝ := min (ε / 4) (min (ε₁ / 2) (localStep ‖q‖ / 2))
    have hδ₁ : 0 < δ₁ := lt_min (by linarith)
      (lt_min (half_pos hε₁) (half_pos (localStep_pos _ (norm_nonneg _))))
    refine ⟨δ₁, hδ₁, fun s hs0 hsle => ?_⟩
    have hsε₁ : s ∈ Metric.ball (0 : ℝ) ε₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs0]
      have : δ₁ ≤ ε₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    rcases hε₁bd hsε₁ with ⟨hqclose, hsls⟩
    have hf_d : DifferentiableAt ℝ (fun p => vdpFlow s p) q :=
      ((contDiffAt_vdpFlow hs0 q).comp q (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by simp)
    have hmem_neg : (-s, vdpFlow s q) ∈ Metric.ball (0, q) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      have : δ₁ ≤ ε / 4 := min_le_left _ _
      exact ⟨by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg hs0]; linarith,
             by rw [dist_eq_norm]; linarith⟩
    have hg_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => vdpFlow (-s) r) (vdpFlow s q) :=
      (hballU _ hmem_neg).comp
        (vdpFlow s q) (contDiffAt_const.prodMk contDiffAt_id)
    have hg_d : DifferentiableAt ℝ (fun r => vdpFlow (-s) r) (vdpFlow s q) :=
      hg_cd.differentiableAt (by simp)
    have hleft : (fun p => vdpFlow (-s) (vdpFlow s p)) =ᶠ[nhds q] id := by
      have ha : ∀ᶠ p in nhds q, -localStep ‖p‖ < s ∧ -localStep ‖p‖ < (0 : ℝ) :=
        Eventually.of_forall fun p =>
          ⟨lt_of_lt_of_le (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) hs0,
           neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))⟩
      have hb : ∀ᶠ p in nhds q, -localStep ‖vdpFlow s p‖ < -s := by
        have hc : ContinuousAt (fun p => localStep ‖vdpFlow s p‖ - s) q :=
          (hcont_ls.continuousAt.comp hf_d.continuousAt).sub continuousAt_const
        have hp : 0 < localStep ‖vdpFlow s q‖ - s := by
          rw [abs_of_nonneg hs0] at hsls
          linarith [localStep_pos ‖vdpFlow s q‖ (norm_nonneg _)]
        exact (hc.eventually (Ioi_mem_nhds hp)).mono fun p hp' => by
          linarith [show 0 < localStep ‖vdpFlow s p‖ - s from hp']
      filter_upwards [ha, hb] with p ⟨h1p, h0p⟩ h2p
      have hadd := vdpFlow_add p h1p h2p (by simpa using h0p)
      simpa [vdpFlow_zero] using hadd.symm
    have hcomp_fd : (fderiv ℝ (fun r => vdpFlow (-s) r) (vdpFlow s q)).comp
        (fderiv ℝ (fun p => vdpFlow s p) q) = ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
      rw [← fderiv_comp q hg_d hf_d]
      change fderiv ℝ (fun p => vdpFlow (-s) (vdpFlow s p)) q = _
      rw [hleft.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ (fun p => vdpFlow s p) q) := by
      intro u v huv
      have := congrArg (fderiv ℝ (fun r => vdpFlow (-s) r) (vdpFlow s q)) huv
      simpa using (show ((fderiv ℝ (fun r => vdpFlow (-s) r) (vdpFlow s q)).comp
        (fderiv ℝ (fun p => vdpFlow s p) q)) u =
        ((fderiv ℝ (fun r => vdpFlow (-s) r) (vdpFlow s q)).comp
        (fderiv ℝ (fun p => vdpFlow s p) q)) v from this) |> fun h => by
          rwa [hcomp_fd] at h
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  -- Compactness of [0, t₀]: extract uniform step via finite subcover or induction
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
  · have : (fun p => vdpFlow 0 p) = id := funext vdpFlow_zero
    rw [this, fderiv_id]; exact Function.bijective_id
  · -- Take sup of {t ∈ [0, t₀] | Bijective (fderiv (vdpFlow t) p₀)}: actually use Lebesgue number
    have htraj_c : ContinuousOn (fun t => vdpFlow t p₀) (Icc 0 t₀) := fun t ht =>
      (hasDerivAt_vdpFlow p₀ (lt_of_lt_of_le
        (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) ht.1)).continuousAt.continuousWithinAt
    let Bset : Set ℝ := {t ∈ Icc 0 t₀ |
      Function.Bijective (fderiv ℝ (fun p => vdpFlow t p) p₀)}
    -- For any t ∈ Bset and 0 ≤ h ≤ δ(vdpFlow t p₀) with t + h ≤ t₀, t + h ∈ Bset
    have hchain : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
        Function.Bijective (fderiv ℝ (fun p => vdpFlow t p) p₀) →
        Function.Bijective (fderiv ℝ (fun p => vdpFlow s p) (vdpFlow t p₀)) →
        Function.Bijective (fderiv ℝ (fun p => vdpFlow (s + t) p) p₀) := by
      intro t s ht hs hbt hbs
      have hfn : (fun p => vdpFlow (s + t) p) = (fun r => vdpFlow s r) ∘ (fun p => vdpFlow t p) :=
        funext fun p => vdpFlow_add_nonneg p hs ht
      have hd1 : DifferentiableAt ℝ (fun r => vdpFlow s r) (vdpFlow t p₀) :=
        ((contDiffAt_vdpFlow hs _).comp _ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
          (by simp)
      have hd2 : DifferentiableAt ℝ (fun p => vdpFlow t p) p₀ :=
        ((contDiffAt_vdpFlow ht _).comp _ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
          (by simp)
      rw [hfn, fderiv_comp p₀ hd1 hd2]
      exact hbs.comp hbt
    -- Even better: for any q = vdpFlow t p₀ and small negative -s, if t ∈ Bset then t - s works;
    -- and directly every q ∈ [0, t₀] has uniform δ₀ > 0 because localStep is bounded below on K!
    have hK : IsCompact ((fun t => vdpFlow t p₀) '' Icc 0 t₀) :=
      isCompact_Icc.image_of_continuousOn htraj_c
    rcases hK.exists_bound_of_continuousOn continuousOn_id with ⟨M, hM⟩
    let RK : ℝ := max M 0 + 1
    have hRK : ∀ t ∈ Icc 0 t₀, ‖vdpFlow t p₀‖ ≤ RK := fun t ht =>
      (hM _ ⟨t, ht, rfl⟩).trans (by dsimp [RK]; linarith [le_max_left M 0])
    -- Actually even simpler: fderiv (vdpFlow (-s)) (vdpFlow s q) ∘ fderiv (vdpFlow s) q = id for
    -- ANY 0 ≤ s ≤ localStep (RK + 1) / 4!! Just check `vdpFlow (-s)` is DifferentiableAt via
    -- hsmall_inv
    -- or directly prove `Bset` is clopen in `Icc 0 t₀`!
    -- Show every t ∈ Icc 0 t₀ has a neighborhood in Icc 0 t₀ where `fderiv (vdpFlow (t' - t))
    -- (vdpFlow t p₀)`
    -- is bijective for t' ≥ t, AND for t' ≤ t `fderiv (vdpFlow (t - t')) (vdpFlow t' p₀)` is
    -- bijective!
    let sstar : ℝ := sSup {t ∈ Icc 0 t₀ | Icc 0 t ⊆ Bset}
    have h0B : (0 : ℝ) ∈ Bset := ⟨⟨le_rfl, ht₀⟩, by
      have : (fun p => vdpFlow 0 p) = id := funext vdpFlow_zero
      rw [this, fderiv_id]; exact Function.bijective_id⟩
    have hne : {t ∈ Icc 0 t₀ | Icc 0 t ⊆ Bset}.Nonempty :=
      ⟨0, ⟨le_rfl, ht₀⟩, fun x hx => by have : x = 0 := le_antisymm hx.2 hx.1; rwa [this]⟩
    have hbdd : BddAbove {t ∈ Icc 0 t₀ | Icc 0 t ⊆ Bset} := ⟨t₀, fun x hx => hx.1.2⟩
    have hs_I : sstar ∈ Icc 0 t₀ :=
      ⟨le_csSup hbdd ⟨⟨le_rfl, ht₀⟩, fun x hx => by
        have : x = 0 := le_antisymm hx.2 hx.1; rwa [this]⟩,
       csSup_le hne fun x hx => hx.1.2⟩
    have hs_B : sstar ∈ Bset := by
      rcases eq_or_lt_of_le hs_I.1 with heq | hpos
      · rwa [← heq]
      · -- For t₁ < sstar close, (-s, vdpFlow sstar p₀) is close to (0, vdpFlow sstar p₀)
        let q := vdpFlow sstar p₀
        rcases eventually_contDiffAt_vdpFlow_zero q with ⟨ε, hε, hballU⟩
        let gap : ℝ := min sstar (min (ε / 2) (localStep ‖q‖ / 2))
        have hgap : 0 < gap :=
          lt_min hpos (lt_min (half_pos hε) (half_pos (localStep_pos _ (norm_nonneg _))))
        rcases exists_lt_of_lt_csSup hne (sub_lt_self sstar hgap) with ⟨t₁, ht₁m, ht₁gt⟩
        have ht₁_le : t₁ ≤ sstar := le_csSup hbdd ht₁m
        have ht₁B : t₁ ∈ Bset := ht₁m.2 ⟨ht₁m.1.1, le_rfl⟩
        let s : ℝ := sstar - t₁
        have hs0 : 0 ≤ s := sub_nonneg.mpr ht₁_le
        have hsgap : s < gap := by dsimp [s]; linarith
        have hbij_s : Function.Bijective (fderiv ℝ (fun p => vdpFlow s p) (vdpFlow t₁ p₀)) := by
          let q₁ := vdpFlow t₁ p₀
          have hsq₁ : vdpFlow s q₁ = q := by
            rw [← vdpFlow_add_nonneg p₀ hs0 ht₁m.1.1,
              show s + t₁ = sstar from sub_add_cancel sstar t₁]
          have hf_d : DifferentiableAt ℝ (fun p => vdpFlow s p) q₁ :=
            ((contDiffAt_vdpFlow hs0 q₁).comp q₁
              (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
          have hmem : (-s, q) ∈ Metric.ball (0, q) ε := by
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            have : gap ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
            exact ⟨by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg hs0]; linarith,
                   by simp [hε]⟩
          have hg_d : DifferentiableAt ℝ (fun r => vdpFlow (-s) r) (vdpFlow s q₁) := by
            rw [hsq₁]
            exact ((hballU _ hmem).comp q (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
              (by simp)
          have hcont_ls : Continuous (fun r : Fin 2 → ℝ => localStep ‖r‖) :=
            continuous_localStep_norm
          have hleft : (fun p => vdpFlow (-s) (vdpFlow s p)) =ᶠ[nhds q₁] id := by
            have ha : ∀ᶠ p in nhds q₁, -localStep ‖p‖ < s :=
              Eventually.of_forall fun p =>
                lt_of_lt_of_le (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) hs0
            have hb : ∀ᶠ p in nhds q₁, -localStep ‖vdpFlow s p‖ < -s := by
              have hc : ContinuousAt (fun p => localStep ‖vdpFlow s p‖ - s) q₁ :=
                (hcont_ls.continuousAt.comp hf_d.continuousAt).sub continuousAt_const
              have hp : 0 < localStep ‖vdpFlow s q₁‖ - s := by
                rw [hsq₁]
                have : gap ≤ localStep ‖q‖ / 2 := (min_le_right _ _).trans (min_le_right _ _)
                linarith [localStep_pos ‖q‖ (norm_nonneg q)]
              exact (hc.eventually (Ioi_mem_nhds hp)).mono fun p hp' => by
                linarith [show 0 < localStep ‖vdpFlow s p‖ - s from hp']
            filter_upwards [ha, hb] with p h1p h2p
            have hadd := vdpFlow_add p h1p h2p
              (by simpa using neg_lt_zero.mpr (localStep_pos ‖p‖ (norm_nonneg p)))
            simpa [vdpFlow_zero] using hadd.symm
          have hcomp_fd : (fderiv ℝ (fun r => vdpFlow (-s) r) (vdpFlow s q₁)).comp
              (fderiv ℝ (fun p => vdpFlow s p) q₁) = ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
            rw [← fderiv_comp q₁ hg_d hf_d]
            change fderiv ℝ (fun p => vdpFlow (-s) (vdpFlow s p)) q₁ = _
            rw [hleft.fderiv_eq, fderiv_id]
          have hinj : Function.Injective (fderiv ℝ (fun p => vdpFlow s p) q₁) := fun u v huv => by
            have h := congrArg (fderiv ℝ (fun r => vdpFlow (-s) r) (vdpFlow s q₁)) huv
            change ((fderiv ℝ (fun r => vdpFlow (-s) r) (vdpFlow s q₁)).comp
              (fderiv ℝ (fun p => vdpFlow s p) q₁)) u =
              ((fderiv ℝ (fun r => vdpFlow (-s) r) (vdpFlow s q₁)).comp
              (fderiv ℝ (fun p => vdpFlow s p) q₁)) v at h
            rwa [hcomp_fd] at h
          exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
        refine ⟨hs_I, ?_⟩
        have hst : s + t₁ = sstar := sub_add_cancel sstar t₁
        rw [← hst]
        exact hchain t₁ s ht₁m.1.1 hs0 ht₁B.2 hbij_s
    have hs_eq : sstar = t₀ := by
      refine le_antisymm hs_I.2 ?_
      by_contra hlt; push Not at hlt
      rcases hsmall_inv (vdpFlow sstar p₀) with ⟨δ, hδ, hδbij⟩
      let s' : ℝ := min t₀ (sstar + δ)
      have hs'_m : s' ∈ {t ∈ Icc 0 t₀ | Icc 0 t ⊆ Bset} := by
        refine ⟨⟨le_min ht₀ (by linarith [hs_I.1]), min_le_left _ _⟩, fun x hx => ?_⟩
        by_cases hxs : sstar ≤ x
        · refine ⟨⟨hx.1, hx.2.trans (min_le_left _ _)⟩, ?_⟩
          have heq : (x - sstar) + sstar = x := sub_add_cancel x sstar
          rw [← heq]
          exact hchain sstar (x - sstar) hs_I.1 (sub_nonneg.mpr hxs) hs_B.2
            (hδbij (x - sstar) (sub_nonneg.mpr hxs)
              (by linarith [hx.2.trans (min_le_right _ _)]))
        · push Not at hxs
          rcases exists_lt_of_lt_csSup hne hxs with ⟨t₁, ht₁m, ht₁gt⟩
          exact ht₁m.2 ⟨hx.1, ht₁gt.le⟩
      have := le_csSup hbdd hs'_m
      have : sstar < s' := lt_min hlt (by linarith)
      linarith
    rw [hs_eq] at hs_B
    exact hs_B.2

/-- Smooth Implicit Function Theorem for transverse crossing of `{p | p 0 = 0}`: if
`t₀ > 0`, `vdpFlow t₀ p₀ 0 = 0`, and `vdpFlow t₀ p₀ 1 ≠ 0`, there is a `C^∞` local hitting
time `τ` near `p₀` with `τ p₀ = t₀`, `vdpFlow (τ p) p 0 = 0`, and local uniqueness. -/
theorem exists_smooth_hitting_time {t₀ : ℝ} (ht₀ : 0 < t₀) {p₀ : Fin 2 → ℝ}
    (hx₀ : vdpFlow t₀ p₀ 0 = 0) (hy₀ : vdpFlow t₀ p₀ 1 ≠ 0) :
    ∃ (τ : (Fin 2 → ℝ) → ℝ) (ε₁ ε₂ : ℝ),
      0 < ε₁ ∧ 0 < ε₂ ∧ ε₂ < t₀ ∧
      τ p₀ = t₀ ∧
      ContDiffAt ℝ (⊤ : ℕ∞) τ p₀ ∧
      (∀ p, ‖p - p₀‖ < ε₁ → |τ p - t₀| < ε₂ ∧ vdpFlow (τ p) p 0 = 0) ∧
      (∀ p t, ‖p - p₀‖ < ε₁ → |t - t₀| < ε₂ → vdpFlow t p 0 = 0 → t = τ p) := by
  let Φ : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ) := fun tp => (vdpFlow tp.1 tp.2 0, tp.2)
  have hfl : ContDiffAt ℝ (⊤ : ℕ∞) (fun tp : ℝ × (Fin 2 → ℝ) => vdpFlow tp.1 tp.2) (t₀, p₀) :=
    contDiffAt_vdpFlow ht₀.le p₀
  have hΦ_sm : ContDiffAt ℝ (⊤ : ℕ∞) Φ (t₀, p₀) :=
    ((contDiff_apply ℝ ℝ 0).contDiffAt.comp (t₀, p₀) hfl).prodMk contDiff_snd.contDiffAt
  have hΦ_val : Φ (t₀, p₀) = (0, p₀) := by simp [Φ, hx₀]
  let f₀ : ℝ × (Fin 2 → ℝ) → ℝ := fun tp => vdpFlow tp.1 tp.2 0
  have hf₀_d : DifferentiableAt ℝ f₀ (t₀, p₀) :=
    ((contDiff_apply ℝ ℝ 0).contDiffAt.comp (t₀, p₀) hfl).differentiableAt (by simp)
  let df := fderiv ℝ f₀ (t₀, p₀)
  have hdf_t : df (1, 0) = vdpFlow t₀ p₀ 1 := by
    have hcomp : HasDerivAt (fun t => f₀ (t, p₀)) (df (1, 0)) t₀ :=
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, p₀)) t₀ hf₀_d.hasFDerivAt
        ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ p₀))
    have hode : HasDerivAt (fun t => f₀ (t, p₀)) (vdp (vdpFlow t₀ p₀) 0) t₀ :=
      (hasDerivAt_pi.mp (hasDerivAt_vdpFlow p₀
        (lt_trans (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) ht₀))) 0
    rw [hcomp.unique hode]
    simp [vdp, hx₀]
  let a : ℝ := vdpFlow t₀ p₀ 1
  have ha : a ≠ 0 := hy₀
  let Lmap : ℝ × (Fin 2 → ℝ) →L[ℝ] ℝ × (Fin 2 → ℝ) :=
    df.prod (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))
  let Linv : ℝ × (Fin 2 → ℝ) →L[ℝ] ℝ × (Fin 2 → ℝ) :=
    ((a⁻¹) • (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ) -
      df.comp ((ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))))).prod
      (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))
  have hleft : ∀ x : ℝ × (Fin 2 → ℝ), Linv (Lmap x) = x := by
    rintro ⟨s, v⟩
    have hsplit : df (s, v) = s * a + df (0, v) := by
      have : (s, v) = s • ((1 : ℝ), (0 : Fin 2 → ℝ)) + (0, v) := by ext <;> simp
      rw [this, map_add, map_smul, hdf_t, smul_eq_mul]
    ext
    · change a⁻¹ * (df (s, v) - df (0, v)) = s
      rw [hsplit]; field_simp [ha]; ring
    · rfl
  have hright : ∀ y : ℝ × (Fin 2 → ℝ), Lmap (Linv y) = y := by
    rintro ⟨s, v⟩
    have hsplit : ∀ r : ℝ, df (r, v) = r * a + df (0, v) := fun r => by
      have : (r, v) = r • ((1 : ℝ), (0 : Fin 2 → ℝ)) + (0, v) := by ext <;> simp
      rw [this, map_add, map_smul, hdf_t, smul_eq_mul]
    ext
    · change df (a⁻¹ * (s - df (0, v)), v) = s
      rw [hsplit]; field_simp [ha]; ring
    · rfl
  let Lequiv : (ℝ × (Fin 2 → ℝ)) ≃L[ℝ] (ℝ × (Fin 2 → ℝ)) :=
    { toLinearMap := Lmap.toLinearMap
      invFun := Linv
      left_inv := hleft
      right_inv := hright
      continuous_toFun := Lmap.continuous
      continuous_invFun := Linv.continuous }
  have hΦ_fd : HasFDerivAt Φ (Lequiv : ℝ × (Fin 2 → ℝ) →L[ℝ] ℝ × (Fin 2 → ℝ)) (t₀, p₀) :=
    hf₀_d.hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)).hasFDerivAt
  have hΦ_strict : HasStrictFDerivAt Φ (Lequiv : ℝ × (Fin 2 → ℝ) →L[ℝ] ℝ × (Fin 2 → ℝ)) (t₀, p₀) :=
    hΦ_sm.hasStrictFDerivAt' hΦ_fd (by simp)
  let φ := hΦ_strict.toOpenPartialHomeomorph Φ
  have hsrc : (t₀, p₀) ∈ φ.source := hΦ_strict.mem_toOpenPartialHomeomorph_source
  have htgt : ((0 : ℝ), p₀) ∈ φ.target := by rw [← hΦ_val]; exact φ.map_source hsrc
  have hinv_sm : ContDiffAt ℝ (⊤ : ℕ∞) φ.symm (0, p₀) := by
    change ContDiffAt ℝ (⊤ : ℕ∞) (hΦ_strict.localInverse Φ Lequiv (t₀, p₀)) (0, p₀)
    rw [← hΦ_val]; exact hΦ_sm.to_localInverse hΦ_fd (by simp)
  let τ : (Fin 2 → ℝ) → ℝ := fun p => (φ.symm (0, p)).1
  have hτ0 : τ p₀ = t₀ := by
    change (φ.symm (0, p₀)).1 = t₀
    rw [← hΦ_val]
    have : φ.symm (φ (t₀, p₀)) = (t₀, p₀) := φ.left_inv hsrc
    exact congrArg Prod.fst this
  have hτ_sm : ContDiffAt ℝ (⊤ : ℕ∞) τ p₀ :=
    contDiff_fst.contDiffAt.comp p₀ (hinv_sm.comp p₀ (contDiffAt_const.prodMk contDiffAt_id))
  rcases Metric.isOpen_iff.mp φ.open_source (t₀, p₀) hsrc with ⟨r_s, hr_s, hball_s⟩
  let ε₂ : ℝ := min (r_s / 2) (t₀ / 2)
  have hε₂ : 0 < ε₂ := lt_min (half_pos hr_s) (half_pos ht₀)
  have hε₂_lt : ε₂ < t₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self ht₀)
  have hnear_p : ∀ᶠ p in nhds p₀,
      ((0 : ℝ), p) ∈ φ.target ∧ |τ p - t₀| < ε₂ ∧ ‖p - p₀‖ < r_s / 2 := by
    have h1 : ∀ᶠ p in nhds p₀, ((0 : ℝ), p) ∈ φ.target :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually (φ.open_target.mem_nhds htgt)
    have h2 : ∀ᶠ p in nhds p₀, |τ p - t₀| < ε₂ :=
      hτ_sm.continuousAt.eventually (Filter.mem_of_superset (Metric.ball_mem_nhds (τ p₀) hε₂) fun x
        hx => by simpa [hτ0, Metric.mem_ball, Real.dist_eq] using hx)
    have h3 : ∀ᶠ p in nhds p₀, ‖p - p₀‖ < r_s / 2 := by
      exact Filter.mem_of_superset (Metric.ball_mem_nhds p₀ (half_pos hr_s)) fun x hx => by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
    exact h1.and (h2.and h3)
  rcases Metric.mem_nhds_iff.mp hnear_p with ⟨ε₁, hε₁, hε₁bd⟩
  refine ⟨τ, ε₁, ε₂, hε₁, hε₂, hε₂_lt, hτ0, hτ_sm, ?_, ?_⟩
  · intro p hp
    have hpm : p ∈ Metric.ball p₀ ε₁ := by rwa [Metric.mem_ball, dist_eq_norm]
    rcases hε₁bd hpm with ⟨hpt, hτp, _⟩
    refine ⟨hτp, ?_⟩
    have hrinv : Φ (φ.symm (0, p)) = (0, p) := φ.right_inv hpt
    have h2eq : (φ.symm (0, p)).2 = p := congrArg Prod.snd hrinv
    have h1eq : vdpFlow (φ.symm (0, p)).1 (φ.symm (0, p)).2 0 = 0 := congrArg Prod.fst hrinv
    rwa [h2eq] at h1eq
  · intro p t hp ht hxt
    have hpm : p ∈ Metric.ball p₀ ε₁ := by rwa [Metric.mem_ball, dist_eq_norm]
    rcases hε₁bd hpm with ⟨hpt, _, hprs⟩
    have htsrc : (t, p) ∈ φ.source := by
      apply hball_s
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      have : ε₂ ≤ r_s / 2 := min_le_left _ _
      exact ⟨by rw [Real.dist_eq]; linarith, by rw [dist_eq_norm]; linarith⟩
    have hφtp : φ (t, p) = (0, p) := by change Φ (t, p) = (0, p); simp [Φ, hxt]
    have hlinv : φ.symm (0, p) = (t, p) := by rw [← hφtp]; exact φ.left_inv htsrc
    exact (congrArg Prod.fst hlinv).symm

end SmoothFlow

/-! ### Section 4: Global Poincaré hitting time, Liénard unique hyperbolic cycle, and gluing -/

section LienardAndGlue

/-- The Van der Pol cubic `F(x) = x ^ 3 - x`. -/
def vdpF (x : ℝ) : ℝ := x ^ 3 - x

/-- Positive `y`-axis cross-section `Σ_+ = {(0, y) : y > 0}`. -/
def sigmaPlus : Set (Fin 2 → ℝ) := {p | p 0 = 0 ∧ 0 < p 1}

/-- Negative `y`-axis cross-section `Σ_- = {(0, y) : y < 0}`. -/
def sigmaMinus : Set (Fin 2 → ℝ) := {p | p 0 = 0 ∧ p 1 < 0}

lemma mem_sigmaMinus_iff_neg (p : Fin 2 → ℝ) : p ∈ sigmaMinus ↔ -p ∈ sigmaPlus := by
  simp only [sigmaMinus, sigmaPlus, Set.mem_ofPred_eq, Pi.neg_apply, neg_eq_zero, Left.neg_pos_iff]

lemma sigmaPlus_disjoint_sigmaMinus : Disjoint sigmaPlus sigmaMinus :=
  Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.2]

lemma isClosed_closureSigmaPlus : IsClosed {p : Fin 2 → ℝ | p 0 = 0 ∧ 0 ≤ p 1} :=
  (isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_le continuous_const (continuous_apply 1))

lemma isOpen_punctured_sdiff_sigmaPlus : IsOpen (puncturedPlane \ sigmaPlus) := by
  have heq : puncturedPlane \ sigmaPlus = {p : Fin 2 → ℝ | p 0 = 0 ∧ 0 ≤ p 1}ᶜ := by
    ext p
    simp only [Set.mem_sdiff, puncturedPlane, sigmaPlus, Set.mem_ofPred_eq, mem_compl_iff]
    constructor
    · rintro ⟨hne, hns⟩ ⟨h0, h1⟩
      rcases eq_or_lt_of_le h1 with h1e | h1p
      · apply hne; ext i; fin_cases i
        · exact h0
        · exact h1e.symm
      · exact hns ⟨h0, h1p⟩
    · intro h
      refine ⟨?_, fun hs => h ⟨hs.1, hs.2.le⟩⟩
      rintro rfl; exact h ⟨rfl, le_rfl⟩
  rw [heq]
  exact isClosed_closureSigmaPlus.isOpen_compl

lemma isOpen_punctured_sdiff_sigmaMinus : IsOpen (puncturedPlane \ sigmaMinus) := by
  have heq : puncturedPlane \ sigmaMinus = (fun p : Fin 2 → ℝ =>
    -p) ⁻¹' (puncturedPlane \ sigmaPlus) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_sdiff, puncturedPlane, Set.mem_ofPred_eq, neg_ne_zero,
      ← mem_sigmaMinus_iff_neg]
  rw [heq]
  exact isOpen_punctured_sdiff_sigmaPlus.preimage continuous_neg

lemma hasDerivAt_vdpF (x : ℝ) : HasDerivAt vdpF (3 * x ^ 2 - 1) x := by
  unfold vdpF
  simpa using (hasDerivAt_pow 3 x).fun_sub (hasDerivAt_id' x)

lemma vdpF_ge_neg_one {x : ℝ} (hx : 0 ≤ x) : -1 ≤ vdpF x := by
  unfold vdpF
  by_cases h1 : x ≤ 1
  · have : 0 ≤ x ^ 3 := pow_nonneg hx 3; linarith
  · have hx1 : 1 ≤ x := le_of_not_ge h1
    nlinarith [sq_nonneg x]

lemma vdpF_strictMono_Ici : StrictMonoOn vdpF (Ici (1 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    ((continuous_pow 3).sub continuous_id).continuousOn fun x hx => ?_
  have hx1 : 1 < x := by rwa [interior_Ici] at hx
  rw [(hasDerivAt_vdpF x).deriv]
  nlinarith

lemma hasDerivAt_flow_x (p : Fin 2 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => vdpFlow s p 0) (vdpFlow t p 1 - vdpF (vdpFlow t p 0)) t := by
  have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 =>
    ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_vdpFlow p (lt_of_lt_of_le (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) ht))
  refine hd.congr_deriv ?_
  change vdpFlow t p 1 + vdpFlow t p 0 - (vdpFlow t p 0) ^ 3 =
    vdpFlow t p 1 - ((vdpFlow t p 0) ^ 3 - vdpFlow t p 0)
  ring

lemma hasDerivAt_flow_y (p : Fin 2 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => vdpFlow s p 1) (-vdpFlow t p 0) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 =>
    ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_vdpFlow p (lt_of_lt_of_le (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) ht))

lemma continuousOn_flow_Ici (p : Fin 2 → ℝ) :
    ContinuousOn (fun s => vdpFlow s p) (Ici 0) := fun _ hs =>
  (hasDerivAt_vdpFlow p (lt_of_lt_of_le
    (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) hs)).continuousAt.continuousWithinAt

/-- A trajectory starting in `{x > 0, y ≥ F(x)}` reaches the cubic `y = F(x)` at a unique first
time `t₁ ≥ 0`, with `x` strictly increasing on `[0, t₁]` and `y > F(x)` on `[0, t₁)`. -/
lemma drop_below_vdpF {p : Fin 2 → ℝ} (hx : 0 < p 0) (hy : vdpF (p 0) ≤ p 1) :
    ∃ t₁ : ℝ, 0 ≤ t₁ ∧
      vdpFlow t₁ p 1 = vdpF (vdpFlow t₁ p 0) ∧
      (∀ s ∈ Ico 0 t₁, vdpF (vdpFlow s p 0) < vdpFlow s p 1) ∧
      (∀ s ∈ Icc 0 t₁, p 0 ≤ vdpFlow s p 0) := by
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ vdpFlow s p 1 ≤ vdpF (vdpFlow s p 0)}
  have hSne : S.Nonempty := by
    by_contra hempty
    have hgt : ∀ s ≥ 0, vdpF (vdpFlow s p 0) < vdpFlow s p 1 := fun s hs => by
      by_contra hle; exact hempty ⟨s, hs, not_lt.mp hle⟩
    have hx_mono : MonotoneOn (fun s => vdpFlow s p 0) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        ((continuous_apply 0).comp_continuousOn (continuousOn_flow_Ici p))
        (fun s hs =>
          (hasDerivAt_flow_x p (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hasDerivAt_flow_x p (interior_subset hs)).deriv]
          linarith [hgt s (interior_subset hs)])
    have hx_ge : ∀ s ≥ 0, p 0 ≤ vdpFlow s p 0 := fun s hs => by
      simpa [vdpFlow_zero] using hx_mono self_mem_Ici hs hs
    have hy_anti : AntitoneOn (fun s => vdpFlow s p 1 + p 0 * s) (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (((continuous_apply 1).comp_continuousOn (continuousOn_flow_Ici p)).add
          (continuousOn_const.mul continuousOn_id))
        (fun s hs => ((hasDerivAt_flow_y p (interior_subset hs)).fun_add
          ((hasDerivAt_id' s).const_mul (p 0))).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hd : HasDerivAt (fun r => vdpFlow r p 1 + p 0 * r) (-vdpFlow s p 0 + p 0) s :=
            (hasDerivAt_flow_y p (interior_subset hs)).fun_add
              (by simpa using (hasDerivAt_id' s).const_mul (p 0))
          rw [hd.deriv]; linarith [hx_ge s (interior_subset hs)])
    let s₀ : ℝ := max 0 ((p 1 + 2) / p 0)
    have hs₀ : 0 ≤ s₀ := le_max_left _ _
    have hys : vdpFlow s₀ p 1 + p 0 * s₀ ≤ p 1 := by
      have h := hy_anti self_mem_Ici hs₀ hs₀
      simpa [vdpFlow_zero] using h
    have hmul : p 1 + 2 ≤ p 0 * s₀ := by
      have hdiv : (p 1 + 2) / p 0 ≤ s₀ := le_max_right _ _
      linarith [(div_le_iff₀ hx).mp hdiv]
    have hF : -1 ≤ vdpF (vdpFlow s₀ p 0) := vdpF_ge_neg_one (hx.le.trans (hx_ge s₀ hs₀))
    linarith [hgt s₀ hs₀]
  have hScl : IsClosed S := by
    have hc1 : ContinuousOn (fun s => vdpFlow s p 1 - vdpF (vdpFlow s p 0)) (Ici 0) :=
      ((continuous_apply 1).comp_continuousOn (continuousOn_flow_Ici p)).sub
        (((continuous_pow 3).sub continuous_id).comp_continuousOn
          ((continuous_apply 0).comp_continuousOn (continuousOn_flow_Ici p)))
    have heq : S = Ici 0 ∩ (fun s => vdpFlow s p 1 - vdpF (vdpFlow s p 0)) ⁻¹' Iic 0 := by
      ext s
      simp only [S, Set.mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_preimage, mem_Iic, sub_nonpos]
    rw [heq]
    exact hc1.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
  have hSbdd : BddBelow S := ⟨0, fun _ hs => hs.1⟩
  let t₁ : ℝ := sInf S
  have ht₁m : t₁ ∈ S := hScl.csInf_mem hSne hSbdd
  have hbefore : ∀ s ∈ Ico 0 t₁, vdpF (vdpFlow s p 0) < vdpFlow s p 1 := by
    intro s hs
    by_contra hle
    exact not_lt_of_ge (csInf_le hSbdd ⟨hs.1, not_lt.mp hle⟩) hs.2
  have heq_t₁ : vdpFlow t₁ p 1 = vdpF (vdpFlow t₁ p 0) := by
    refine le_antisymm ht₁m.2 ?_
    rcases eq_or_lt_of_le ht₁m.1 with h0 | hpos
    · simpa [← h0, vdpFlow_zero] using hy
    · have hc : ContinuousWithinAt (fun s => vdpFlow s p 1 - vdpF (vdpFlow s p 0)) (Iio t₁) t₁ :=
        (((hasDerivAt_flow_y p ht₁m.1).continuousAt).sub
          (((hasDerivAt_vdpF _).continuousAt).comp
            (hasDerivAt_flow_x p ht₁m.1).continuousAt)).continuousWithinAt
      have hev : ∀ᶠ s in nhdsWithin t₁ (Iio t₁), 0 ≤ vdpFlow s p 1 - vdpF (vdpFlow s p 0) :=
        Filter.mem_of_superset (Ioo_mem_nhdsLT hpos) fun s hs =>
          (sub_pos.mpr (hbefore s ⟨hs.1.le, hs.2⟩)).le
      have hge := ge_of_tendsto hc hev
      linarith
  have hx_mono : MonotoneOn (fun s => vdpFlow s p 0) (Icc 0 t₁) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t₁)
      (((continuous_apply 0).comp_continuousOn (continuousOn_flow_Ici p)).mono
        (fun _ hs => hs.1))
      (fun s hs =>
        (hasDerivAt_flow_x p (interior_subset hs).1).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        rw [(hasDerivAt_flow_x p hs.1.le).deriv]
        linarith [hbefore s ⟨hs.1.le, hs.2⟩])
  refine ⟨t₁, ht₁m.1, heq_t₁, hbefore, fun s hs => ?_⟩
  simpa [vdpFlow_zero] using hx_mono ⟨le_rfl, ht₁m.1⟩ hs hs.1

/-- Once `y(t₁) ≤ F(x(t₁))`, a trajectory stays strictly below `y = F(x)` as long as `x > 0`. -/
lemma stay_below_vdpF {p : Fin 2 → ℝ} {t₁ T : ℝ} (ht₁ : 0 ≤ t₁)
    (hle : vdpFlow t₁ p 1 ≤ vdpF (vdpFlow t₁ p 0))
    (hxpos : ∀ s ∈ Ioc t₁ T, 0 < vdpFlow s p 0) :
    ∀ s ∈ Ioc t₁ T, vdpFlow s p 1 < vdpF (vdpFlow s p 0) := by
  intro s hs
  let φ : ℝ → ℝ := fun u => vdpFlow u p 1 - vdpF (vdpFlow u p 0)
  let g : ℝ → ℝ := fun u => 3 * (vdpFlow u p 0) ^ 2 - 1
  have hg_con : ContinuousOn g (Ici 0) :=
    (continuousOn_const.mul
      (((continuous_apply 0).comp_continuousOn (continuousOn_flow_Ici p)).pow 2)).sub
      continuousOn_const
  let G : ℝ → ℝ := fun u => ∫ r in t₁..u, g r
  let ψ : ℝ → ℝ := fun u => Real.exp (G u) * φ u
  have hψ_deriv : ∀ u ∈ Icc t₁ s,
      HasDerivAt ψ (-Real.exp (G u) * vdpFlow u p 0) u := by
    intro u hu
    have hu0 : 0 ≤ u := ht₁.trans hu.1
    have hδp : 0 < localStep ‖p‖ := localStep_pos _ (norm_nonneg _)
    have hg_open : ContinuousOn g (Ioi (-localStep ‖p‖)) := fun r (hr : -localStep ‖p‖ < r) =>
      ((continuousAt_const.mul
        ((((hasDerivAt_pi.mp (hasDerivAt_vdpFlow p hr)) 0).continuousAt).pow 2)).sub
        continuousAt_const).continuousWithinAt
    have hu_mem : -localStep ‖p‖ < u := lt_of_lt_of_le (neg_lt_zero.mpr hδp) hu0
    have hg_at : ContinuousAt g u := hg_open.continuousAt (isOpen_Ioi.mem_nhds hu_mem)
    have hGd : HasDerivAt G (g u) u :=
      intervalIntegral.integral_hasDerivAt_right
        ((hg_con.mono (fun _ hr => le_trans (le_min ht₁ hu0) hr.1)).intervalIntegrable)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hg_open u hu_mem)
        hg_at
    have hFd : HasDerivAt (fun r => vdpF (vdpFlow r p 0)) (g u * φ u) u :=
      HasDerivAt.comp (h₂ := vdpF) (h := fun s => vdpFlow s p 0)
        u (hasDerivAt_vdpF (vdpFlow u p 0)) (hasDerivAt_flow_x p hu0)
    have hφd : HasDerivAt φ (-vdpFlow u p 0 - g u * φ u) u :=
      (hasDerivAt_flow_y p hu0).fun_sub hFd
    have hmul := (hGd.exp).mul hφd
    refine hmul.congr_deriv ?_
    ring
  have hanti : StrictAntiOn ψ (Icc t₁ s) :=
    strictAntiOn_of_deriv_neg (convex_Icc t₁ s)
      (fun u hu => (hψ_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu => by
        rw [interior_Icc] at hu
        rw [(hψ_deriv u ⟨hu.1.le, hu.2.le⟩).deriv]
        have hexp : 0 < Real.exp (G u) := Real.exp_pos _
        have hxu : 0 < vdpFlow u p 0 := hxpos u ⟨hu.1, hu.2.le.trans hs.2⟩
        nlinarith)
  have hlt : ψ s < ψ t₁ := hanti ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1
  have hψ1 : ψ t₁ ≤ 0 := by
    simp only [ψ, G, intervalIntegral.integral_same, Real.exp_zero, one_mul, φ]
    linarith
  have hψs : Real.exp (G s) * φ s < 0 := lt_of_lt_of_le hlt hψ1
  have hφs : φ s < 0 := by
    by_contra hge
    have : 0 ≤ Real.exp (G s) * φ s := mul_nonneg (Real.exp_pos _).le (not_lt.mp hge)
    linarith
  dsimp [φ] at hφs; linarith

/-- A trajectory starting in `{x > 0, y ≤ F(x)}` exits `{x > 0}` at a finite time `t₂ > 0`
through `Σ_-` (`x = 0, y < 0`), with `x > 0` and `y < F(x)` on `(0, t₂)`. -/
lemma exit_right_halfplane {p : Fin 2 → ℝ} (hx : 0 < p 0) (hy : p 1 ≤ vdpF (p 0)) :
    ∃ t₂ : ℝ, 0 < t₂ ∧
      vdpFlow t₂ p ∈ sigmaMinus ∧
      (∀ s ∈ Ico 0 t₂, 0 < vdpFlow s p 0) ∧
      (∀ s ∈ Ioo 0 t₂, vdpFlow s p 1 < vdpF (vdpFlow s p 0)) := by
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ vdpFlow s p 0 ≤ 0}
  have hSne : S.Nonempty := by
    by_contra hempty
    have hpos : ∀ s ≥ 0, 0 < vdpFlow s p 0 := fun s hs => by
      by_contra hle; exact hempty ⟨s, hs, not_lt.mp hle⟩
    have hbel : ∀ s > 0, vdpFlow s p 1 < vdpF (vdpFlow s p 0) := fun s hs =>
      stay_below_vdpF le_rfl (by simpa [vdpFlow_zero] using hy)
        (fun u hu => hpos u hu.1.le) s ⟨hs, le_rfl⟩
    have hx_anti : AntitoneOn (fun s => vdpFlow s p 0) (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        ((continuous_apply 0).comp_continuousOn (continuousOn_flow_Ici p))
        (fun s hs =>
          (hasDerivAt_flow_x p (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Ici] at hs
          rw [(hasDerivAt_flow_x p hs.le).deriv]
          linarith [hbel s hs])
    have hy_anti : AntitoneOn (fun s => vdpFlow s p 1) (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        ((continuous_apply 1).comp_continuousOn (continuousOn_flow_Ici p))
        (fun s hs =>
          (hasDerivAt_flow_y p (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Ici] at hs
          rw [(hasDerivAt_flow_y p hs.le).deriv]
          linarith [hpos s hs.le])
    have hbdd : BddBelow (range fun n : ℕ => vdpFlow (n : ℝ) p 0) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact (hpos n n.cast_nonneg).le⟩
    have hanti_n : Antitone (fun n : ℕ => vdpFlow (n : ℝ) p 0) := fun m n hmn =>
      hx_anti (show (0 : ℝ) ≤ m from m.cast_nonneg) (show (0 : ℝ) ≤ n from n.cast_nonneg)
        (Nat.cast_le.mpr hmn)
    set xinf : ℝ := ⨅ n : ℕ, vdpFlow (n : ℝ) p 0
    have hxinf_ge : 0 ≤ xinf := le_ciInf fun n => (hpos n n.cast_nonneg).le
    have hx_ge_inf : ∀ s ≥ 0, xinf ≤ vdpFlow s p 0 := by
      intro s hs
      obtain ⟨n, hn⟩ := exists_nat_gt s
      exact (ciInf_le hbdd n).trans (hx_anti hs (show (0 : ℝ) ≤ n from n.cast_nonneg) hn.le)
    have hx_tend : Tendsto (fun s => vdpFlow s p 0) atTop (nhds xinf) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hnt := Metric.tendsto_atTop.mp (tendsto_atTop_ciInf hanti_n hbdd) ε hε
      rcases hnt with ⟨N, hN⟩
      refine ⟨(N : ℝ), fun s hs => ?_⟩
      have hs0 : 0 ≤ s := N.cast_nonneg.trans hs
      have h1 : xinf ≤ vdpFlow s p 0 := hx_ge_inf s hs0
      have h2 : vdpFlow s p 0 ≤ vdpFlow (N : ℝ) p 0 :=
        hx_anti (show (0 : ℝ) ≤ N from N.cast_nonneg) hs0 hs
      have h3 := hN N le_rfl
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ciInf_le hbdd N))] at h3
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]
      linarith
    rcases eq_or_lt_of_le hxinf_ge with hx0 | hxpos_inf
    · -- x(s) → 0⁺: pick s₁ > 0 with x(s₁) < 1/2, so y(s₁) < F(x(s₁)) < 0
      rcases (Metric.tendsto_atTop.mp hx_tend (1 / 2) (by norm_num)) with ⟨S₁, hS₁⟩
      let s₁ : ℝ := max S₁ 1
      have hs₁_pos : 0 < s₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
      have hxs₁_lt : vdpFlow s₁ p 0 < 1 / 2 := by
        have h := hS₁ s₁ (le_max_left _ _)
        rw [← hx0, Real.dist_eq, sub_zero, abs_of_pos (hpos s₁ hs₁_pos.le)] at h
        exact h
      have hxs₁_pos : 0 < vdpFlow s₁ p 0 := hpos s₁ hs₁_pos.le
      have hys₁_neg : vdpFlow s₁ p 1 < 0 := by
        have hb := hbel s₁ hs₁_pos
        have hFn : vdpF (vdpFlow s₁ p 0) < 0 := by
          unfold vdpF; nlinarith [sq_nonneg (vdpFlow s₁ p 0)]
        linarith
      let c : ℝ := -vdpFlow s₁ p 1 / 2
      have hc_pos : 0 < c := by dsimp [c]; linarith
      have hF_tend : Tendsto (fun s => vdpF (vdpFlow s p 0)) atTop (nhds 0) := by
        have h0 : vdpF 0 = 0 := by simp [vdpF]
        rw [← h0, hx0]
        exact (((continuous_pow 3).sub continuous_id).tendsto xinf).comp hx_tend
      rcases (Metric.tendsto_atTop.mp hF_tend c hc_pos) with ⟨S₂, hS₂⟩
      let s₂ : ℝ := max s₁ S₂
      have hs₂0 : 0 ≤ s₂ := hs₁_pos.le.trans (le_max_left _ _)
      have hdrift : ∀ s ≥ s₂, vdpFlow s p 1 - vdpF (vdpFlow s p 0) ≤ -c := by
        intro s hs
        have hy_le : vdpFlow s p 1 ≤ vdpFlow s₁ p 1 :=
          hy_anti hs₁_pos.le (hs₂0.trans hs) ((le_max_left _ _).trans hs)
        have hF_bd := hS₂ s ((le_max_right _ _).trans hs)
        rw [Real.dist_eq, sub_zero, abs_lt] at hF_bd
        dsimp [c] at hF_bd ⊢; linarith
      have hlin : AntitoneOn (fun s => vdpFlow s p 0 + c * s) (Ici s₂) :=
        antitoneOn_of_deriv_nonpos (convex_Ici s₂)
          (((continuous_apply 0).comp_continuousOn (continuousOn_flow_Ici p)).mono
            (fun _ hs => hs₂0.trans hs) |>.add (continuousOn_const.mul continuousOn_id))
          (fun s hs => ((hasDerivAt_flow_x p (hs₂0.trans (interior_subset hs))).fun_add
            ((hasDerivAt_id' s).const_mul c)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hu : s₂ ≤ s := interior_subset hs
            have hd := (hasDerivAt_flow_x p (hs₂0.trans hu)).fun_add
              (by simpa using (hasDerivAt_id' s).const_mul c)
            rw [hd.deriv]; linarith [hdrift s hu])
      let s₃ : ℝ := s₂ + (vdpFlow s₂ p 0 + 1) / c
      have hs₃_ge : s₂ ≤ s₃ := by
        dsimp [s₃]; linarith [div_pos (by linarith [hpos s₂ hs₂0] : 0 < vdpFlow s₂ p 0 + 1) hc_pos]
      have hle := hlin self_mem_Ici hs₃_ge hs₃_ge
      have hcmul : c * (s₃ - s₂) = vdpFlow s₂ p 0 + 1 := by
        dsimp [s₃]; field_simp [hc_pos.ne']; ring
      have : vdpFlow s₃ p 0 ≤ -1 := by
        have : vdpFlow s₃ p 0 + c * (s₃ - s₂) ≤ vdpFlow s₂ p 0 := by
          dsimp at hle; linarith
        linarith
      linarith [hpos s₃ (hs₂0.trans hs₃_ge)]
    · -- x(s) ≥ xinf > 0 for all s ≥ 0, so y(s) ≤ p 1 - xinf * s → -∞
      have hy_lin : AntitoneOn (fun s => vdpFlow s p 1 + xinf * s) (Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (((continuous_apply 1).comp_continuousOn (continuousOn_flow_Ici p)).add
            (continuousOn_const.mul continuousOn_id))
          (fun s hs => ((hasDerivAt_flow_y p (interior_subset hs)).fun_add
            ((hasDerivAt_id' s).const_mul xinf)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hd := (hasDerivAt_flow_y p (interior_subset hs)).fun_add
              (by simpa using (hasDerivAt_id' s).const_mul xinf)
            rw [hd.deriv]; linarith [hx_ge_inf s (interior_subset hs)])
      have hF_ub : ∀ s ≥ 0, -1 ≤ vdpF (vdpFlow s p 0) := fun s hs =>
        vdpF_ge_neg_one (hpos s hs).le
      let s₂ : ℝ := max 0 ((p 1 + 2) / xinf)
      have hs₂0 : 0 ≤ s₂ := le_max_left _ _
      have hdrift : ∀ s ≥ s₂, vdpFlow s p 1 - vdpF (vdpFlow s p 0) ≤ -1 := by
        intro s hs
        have hys : vdpFlow s p 1 + xinf * s ≤ p 1 := by
          simpa [vdpFlow_zero] using hy_lin self_mem_Ici (hs₂0.trans hs) (hs₂0.trans hs)
        have hxs : p 1 + 2 ≤ xinf * s := by
          have hdiv : (p 1 + 2) / xinf ≤ s := (le_max_right _ _).trans hs
          linarith [(div_le_iff₀ hxpos_inf).mp hdiv]
        linarith [hF_ub s (hs₂0.trans hs)]
      have hlin : AntitoneOn (fun s => vdpFlow s p 0 + s) (Ici s₂) :=
        antitoneOn_of_deriv_nonpos (convex_Ici s₂)
          (((continuous_apply 0).comp_continuousOn (continuousOn_flow_Ici p)).mono
            (fun _ hs => hs₂0.trans hs) |>.add continuousOn_id)
          (fun s hs => ((hasDerivAt_flow_x p (hs₂0.trans (interior_subset hs))).fun_add
            (hasDerivAt_id' s)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hu : s₂ ≤ s := interior_subset hs
            have hds : HasDerivAt (fun r => vdpFlow r p 0 + r)
                (vdpFlow s p 1 - vdpF (vdpFlow s p 0) + 1) s :=
              (hasDerivAt_flow_x p (hs₂0.trans hu)).fun_add (hasDerivAt_id' s)
            rw [hds.deriv]
            linarith [hdrift s hu])
      let s₃ : ℝ := s₂ + vdpFlow s₂ p 0 + 1
      have hs₃_ge : s₂ ≤ s₃ := by dsimp [s₃]; linarith [hpos s₂ hs₂0]
      have hle := hlin self_mem_Ici hs₃_ge hs₃_ge
      dsimp [s₃] at hle
      linarith [hpos s₃ (hs₂0.trans hs₃_ge)]
  have hScl : IsClosed S := by
    have heq : S = Ici 0 ∩ (fun s => vdpFlow s p 0) ⁻¹' Iic 0 := rfl
    rw [heq]
    exact ((continuous_apply 0).comp_continuousOn
      (continuousOn_flow_Ici p)).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
  have hSbdd : BddBelow S := ⟨0, fun _ hs => hs.1⟩
  let t₂ : ℝ := sInf S
  have ht₂m : t₂ ∈ S := hScl.csInf_mem hSne hSbdd
  have ht₂_pos : 0 < t₂ := by
    refine lt_of_le_of_ne ht₂m.1 fun h0 => ?_
    have := ht₂m.2; rw [← h0, vdpFlow_zero] at this; linarith
  have hpos_before : ∀ s ∈ Ico 0 t₂, 0 < vdpFlow s p 0 := by
    intro s hs
    by_contra hle; exact not_lt_of_ge (csInf_le hSbdd ⟨hs.1, not_lt.mp hle⟩) hs.2
  have hxt₂ : vdpFlow t₂ p 0 = 0 := by
    refine le_antisymm ht₂m.2 ?_
    have hc : ContinuousWithinAt (fun s => vdpFlow s p 0) (Iio t₂) t₂ :=
      (hasDerivAt_flow_x p ht₂m.1).continuousAt.continuousWithinAt
    exact ge_of_tendsto (hx := nhdsLT_neBot t₂) hc (Filter.mem_of_superset (Ioo_mem_nhdsLT ht₂_pos)
      fun s hs => (hpos_before s ⟨hs.1.le, hs.2⟩).le)
  have hbel : ∀ s ∈ Ioo 0 t₂, vdpFlow s p 1 < vdpF (vdpFlow s p 0) := by
    intro s hs
    exact stay_below_vdpF le_rfl (by simpa [vdpFlow_zero] using hy)
      (fun u hu => hpos_before u ⟨hu.1.le, lt_of_le_of_lt hu.2 hs.2⟩) s ⟨hs.1, le_rfl⟩
  have hyt₂ : vdpFlow t₂ p 1 < 0 := by
    have hc : ContinuousAt (fun s => vdpFlow s p 0) t₂ :=
      (hasDerivAt_flow_x p ht₂m.1).continuousAt
    rcases Metric.continuousAt_iff.mp hc (1 / 2) (by norm_num) with ⟨δ, hδ, hδbd⟩
    let s₁ : ℝ := max (t₂ / 2) (t₂ - δ / 2)
    have hs₁ : s₁ ∈ Ioo 0 t₂ :=
      ⟨lt_of_lt_of_le (half_pos ht₂_pos) (le_max_left _ _),
       max_lt (half_lt_self ht₂_pos) (by linarith)⟩
    have hxs₁_lt : vdpFlow s₁ p 0 < 1 / 2 := by
      have h := hδbd (show dist s₁ t₂ < δ by
        rw [Real.dist_eq, abs_of_neg (by linarith [hs₁.2])]
        have : t₂ - δ / 2 ≤ s₁ := le_max_right _ _
        linarith)
      rw [hxt₂, Real.dist_eq, sub_zero, abs_of_pos (hpos_before s₁ ⟨hs₁.1.le, hs₁.2⟩)] at h
      exact h
    have hxs₁_pos : 0 < vdpFlow s₁ p 0 := hpos_before s₁ ⟨hs₁.1.le, hs₁.2⟩
    have hys₁ : vdpFlow s₁ p 1 < 0 := by
      have hb := hbel s₁ hs₁
      have hFn : vdpF (vdpFlow s₁ p 0) < 0 := by
        unfold vdpF; nlinarith [sq_nonneg (vdpFlow s₁ p 0)]
      linarith
    have hy_anti : AntitoneOn (fun s => vdpFlow s p 1) (Icc s₁ t₂) :=
      antitoneOn_of_deriv_nonpos (convex_Icc s₁ t₂)
        (((continuous_apply 1).comp_continuousOn (continuousOn_flow_Ici p)).mono
          fun _ hs => hs₁.1.le.trans hs.1)
        (fun s hs =>
          (hasDerivAt_flow_y p (hs₁.1.le.trans (interior_subset
            hs).1)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          rw [(hasDerivAt_flow_y p (hs₁.1.le.trans hs.1.le)).deriv]
          linarith [hpos_before s ⟨(hs₁.1.trans hs.1).le, hs.2⟩])
    exact lt_of_le_of_lt (hy_anti ⟨le_rfl, hs₁.2.le⟩ ⟨hs₁.2.le, le_rfl⟩ hs₁.2.le) hys₁
  exact ⟨t₂, ht₂_pos, ⟨hxt₂, hyt₂⟩, hpos_before, hbel⟩

/-- Every trajectory starting at `p` with `p 0 > 0` hits `Σ_-` at some `t > 0` while staying in
`{x > 0}` on `[0, t)`. -/
lemma hit_sigmaMinus_of_x_pos {p : Fin 2 → ℝ} (hx : 0 < p 0) :
    ∃ t : ℝ, 0 < t ∧ vdpFlow t p ∈ sigmaMinus ∧ ∀ s ∈ Ico 0 t, 0 < vdpFlow s p 0 := by
  rcases le_total (p 1) (vdpF (p 0)) with hle | hge
  · rcases exit_right_halfplane hx hle with ⟨t₂, ht₂, hm, hpos, _⟩
    exact ⟨t₂, ht₂, hm, hpos⟩
  · rcases drop_below_vdpF hx hge with ⟨t₁, ht₁, heq, _, hxge⟩
    have hxt₁ : 0 < vdpFlow t₁ p 0 := lt_of_lt_of_le hx (hxge t₁ ⟨ht₁, le_rfl⟩)
    rcases exit_right_halfplane hxt₁ heq.le with ⟨t₂, ht₂, hm, hpos₂, _⟩
    refine ⟨t₂ + t₁, by linarith, by rwa [vdpFlow_add_nonneg p ht₂.le ht₁], ?_⟩
    intro s hs
    by_cases hst : s ≤ t₁
    · exact lt_of_lt_of_le hx (hxge s ⟨hs.1, hst⟩)
    · have hgt : t₁ < s := lt_of_not_ge hst
      have hadd : vdpFlow s p = vdpFlow (s - t₁) (vdpFlow t₁ p) := by
        rw [← vdpFlow_add_nonneg p (sub_nonneg.mpr hgt.le) ht₁, sub_add_cancel]
      rw [hadd]
      exact hpos₂ (s - t₁) ⟨sub_nonneg.mpr hgt.le, by linarith [hs.2]⟩

/-- Half-return from `Σ_+` (`(0, y)` with `y > 0`) to `Σ_-`, together with the unique turning
time `t₁ ∈ (0, T)` where the trajectory crosses the cubic `y = F(x)`. -/
lemma half_return_exists (y : ℝ) (hy : 0 < y) :
    ∃ t₁ T : ℝ, 0 < t₁ ∧ t₁ < T ∧
      vdpFlow T ![0, y] ∈ sigmaMinus ∧
      vdpFlow t₁ ![0, y] 1 = vdpF (vdpFlow t₁ ![0, y] 0) ∧
      (∀ s ∈ Ioo 0 T, 0 < vdpFlow s ![0, y] 0) ∧
      (∀ s ∈ Ico 0 t₁, vdpF (vdpFlow s ![0, y] 0) < vdpFlow s ![0, y] 1) ∧
      (∀ s ∈ Ioo t₁ T, vdpFlow s ![0, y] 1 < vdpF (vdpFlow s ![0, y] 0)) := by
  let p : Fin 2 → ℝ := ![0, y]
  -- At s = 0: x(0) = 0, y(0) = y > 0 = F(0), x'(0) = y > 0
  have hd0 : HasDerivAt (fun s => vdpFlow s p 0) y 0 := by
    simpa [vdpFlow_zero, p, vdpF] using hasDerivAt_flow_x p le_rfl
  have hgap_c : ContinuousAt (fun s => vdpFlow s p 1 - vdpF (vdpFlow s p 0)) 0 :=
    (hasDerivAt_flow_y p le_rfl).continuousAt.sub
      (((hasDerivAt_vdpF _).continuousAt).comp hd0.continuousAt)
  have hgap0 : 0 < vdpFlow 0 p 1 - vdpF (vdpFlow 0 p 0) := by
    simp [vdpFlow_zero, p, vdpF, hy]
  have hpos_ev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0),
      0 < vdpFlow s p 0 ∧ vdpF (vdpFlow s p 0) < vdpFlow s p 1 := by
    have hslope : Tendsto (fun s => (s - 0)⁻¹ • (vdpFlow s p 0 - vdpFlow 0 p 0))
        (nhdsWithin 0 (Ioi 0)) (nhds y) := by
      have h := (hasDerivAt_iff_tendsto_slope.mp hd0).mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ (hs : (0 : ℝ) < _) => ne_of_gt hs)
      exact h.congr fun _ => by simp [slope_def_field, div_eq_inv_mul]
    have h1 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), 0 < vdpFlow s p 0 := by
      filter_upwards [self_mem_nhdsWithin, hslope.eventually (Ioi_mem_nhds hy)] with s hs hsl
      have hspos : 0 < s := hs
      have hmul : 0 < s⁻¹ * vdpFlow s p 0 := by
        simpa [vdpFlow_zero, p, smul_eq_mul] using hsl
      have := mul_pos hspos hmul
      rwa [← mul_assoc, mul_inv_cancel₀ hspos.ne', one_mul] at this
    have h2 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), vdpF (vdpFlow s p 0) < vdpFlow s p 1 :=
      Filter.mem_of_superset (nhdsWithin_le_nhds (hgap_c.eventually (Ioi_mem_nhds hgap0)))
        fun s (hs : 0 < vdpFlow s p 1 - vdpF (vdpFlow s p 0)) => sub_pos.mp hs
    exact h1.and h2
  rcases (Metric.mem_nhdsWithin_iff.mp hpos_ev) with ⟨δ, hδ, hδbd⟩
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hε_prop : ∀ s ∈ Ioc 0 ε, 0 < vdpFlow s p 0 ∧ vdpF (vdpFlow s p 0) < vdpFlow s p 1 := by
    intro s hs
    apply hδbd
    refine ⟨?_, hs.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
    dsimp [ε] at hs; linarith [hs.2]
  have hεx : 0 < vdpFlow ε p 0 := (hε_prop ε ⟨hε, le_rfl⟩).1
  have hεy : vdpF (vdpFlow ε p 0) < vdpFlow ε p 1 := (hε_prop ε ⟨hε, le_rfl⟩).2
  rcases drop_below_vdpF hεx hεy.le with ⟨u₁, hu₁, hequ₁, hbefu₁, hxgeu₁⟩
  have hu₁_pos : 0 < u₁ := by
    refine lt_of_le_of_ne hu₁ fun h0 => ?_
    rw [← h0, vdpFlow_zero] at hequ₁; linarith
  let t₁ : ℝ := u₁ + ε
  have ht₁_eq : vdpFlow t₁ p = vdpFlow u₁ (vdpFlow ε p) := vdpFlow_add_nonneg p hu₁ hε.le
  have hxt₁ : 0 < vdpFlow t₁ p 0 := by
    rw [ht₁_eq]; exact lt_of_lt_of_le hεx (hxgeu₁ u₁ ⟨hu₁, le_rfl⟩)
  have hyt₁ : vdpFlow t₁ p 1 = vdpF (vdpFlow t₁ p 0) := by rw [ht₁_eq]; exact hequ₁
  rcases exit_right_halfplane hxt₁ hyt₁.le with ⟨u₂, hu₂, hmu₂, hposu₂, hbelu₂⟩
  let T : ℝ := u₂ + t₁
  have hT_eq : vdpFlow T p = vdpFlow u₂ (vdpFlow t₁ p) :=
    vdpFlow_add_nonneg p hu₂.le (by dsimp [t₁]; linarith)
  refine ⟨t₁, T, by dsimp [t₁]; linarith, by dsimp [T]; linarith,
    by rwa [hT_eq], hyt₁, ?_, ?_, ?_⟩
  · intro s hs
    by_cases hsε : s ≤ ε
    · exact (hε_prop s ⟨hs.1, hsε⟩).1
    · by_cases hst₁ : s ≤ t₁
      · have hgt : ε < s := lt_of_not_ge hsε
        have heq : vdpFlow s p = vdpFlow (s - ε) (vdpFlow ε p) := by
          rw [← vdpFlow_add_nonneg p (sub_nonneg.mpr hgt.le) hε.le, sub_add_cancel]
        rw [heq]
        exact lt_of_lt_of_le hεx (hxgeu₁ (s - ε) ⟨sub_nonneg.mpr hgt.le, by
          dsimp [t₁] at hst₁; linarith⟩)
      · have hgt : t₁ < s := lt_of_not_ge hst₁
        have heq : vdpFlow s p = vdpFlow (s - t₁) (vdpFlow t₁ p) := by
          rw [← vdpFlow_add_nonneg p (sub_nonneg.mpr hgt.le) (by dsimp [t₁]; linarith),
            sub_add_cancel]
        rw [heq]; exact hposu₂ (s - t₁) ⟨sub_nonneg.mpr hgt.le, by dsimp [T] at hs; linarith [hs.2]⟩
  · intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hspos
    · simpa [vdpFlow_zero, p, vdpF] using hy
    · by_cases hsε : s ≤ ε
      · exact (hε_prop s ⟨hspos, hsε⟩).2
      · have hgt : ε < s := lt_of_not_ge hsε
        have heq : vdpFlow s p = vdpFlow (s - ε) (vdpFlow ε p) := by
          rw [← vdpFlow_add_nonneg p (sub_nonneg.mpr hgt.le) hε.le, sub_add_cancel]
        rw [heq]; exact hbefu₁ (s - ε) ⟨sub_nonneg.mpr hgt.le, by dsimp [t₁] at hs; linarith [hs.2]⟩
  · intro s hs
    have heq : vdpFlow s p = vdpFlow (s - t₁) (vdpFlow t₁ p) := by
      rw [← vdpFlow_add_nonneg p (sub_nonneg.mpr hs.1.le) (by dsimp [t₁]; linarith), sub_add_cancel]
    rw [heq]; exact hbelu₂ (s - t₁) ⟨sub_pos.mpr hs.1, by dsimp [T] at hs; linarith [hs.2]⟩

/-- Every `p ∈ puncturedPlane` has a unique first positive hitting time of `Σ_+`. -/
lemma exists_unique_hit_sigmaPlus {p : Fin 2 → ℝ} (hp : p ∈ puncturedPlane) :
    ∃ t : ℝ, 0 < t ∧ vdpFlow t p ∈ sigmaPlus ∧ ∀ s ∈ Ioo 0 t, vdpFlow s p ∉ sigmaPlus := by
  have from_minus : ∀ q ∈ sigmaMinus,
      ∃ t : ℝ, 0 < t ∧ vdpFlow t q ∈ sigmaPlus ∧ ∀ s ∈ Ioo 0 t, vdpFlow s q 0 < 0 := by
    intro q hq
    have hqy : 0 < -q 1 := neg_pos.mpr hq.2
    have hqeq : -q = ![0, -q 1] := by
      ext i; fin_cases i
      · simp [hq.1]
      · simp
    rcases half_return_exists (-q 1) hqy with ⟨_, T, ht₁, hT, hm, _, hpos, _, _⟩
    have hTpos : 0 < T := lt_trans ht₁ hT
    have hneg_flow : ∀ s ≥ 0, vdpFlow s (-q) = -vdpFlow s q := fun s hs =>
      vdpFlow_neg q (lt_of_lt_of_le (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) hs)
    refine ⟨T, hTpos, ?_, ?_⟩
    · rw [← hqeq, hneg_flow T hTpos.le] at hm
      exact ⟨neg_eq_zero.mp hm.1, neg_lt_zero.mp hm.2⟩
    · intro s hs
      have hp' := hpos s hs
      rw [← hqeq, hneg_flow s hs.1.le, Pi.neg_apply] at hp'
      linarith
  rcases lt_trichotomy (p 0) 0 with hneg | hzero | hpos
  · have hnegp : 0 < (-p) 0 := by simp [hneg]
    rcases hit_sigmaMinus_of_x_pos hnegp with ⟨t, ht, hm, hpos'⟩
    have hnf : ∀ s ≥ 0, vdpFlow s (-p) = -vdpFlow s p := fun s hs =>
      vdpFlow_neg p (lt_of_lt_of_le (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) hs)
    rw [hnf t ht.le] at hm
    refine ⟨t, ht, ⟨neg_eq_zero.mp hm.1, neg_lt_zero.mp hm.2⟩, fun s hs hsp => ?_⟩
    have := hpos' s ⟨hs.1.le, hs.2⟩
    rw [hnf s hs.1.le, Pi.neg_apply, hsp.1] at this; linarith
  · have hp1_ne : p 1 ≠ 0 := by
      intro h1; apply hp; ext i; fin_cases i
      · exact hzero
      · exact h1
    rcases lt_or_gt_of_ne hp1_ne with h1neg | h1pos
    · rcases from_minus p ⟨hzero, h1neg⟩ with ⟨t, ht, hsp, hxneg⟩
      exact ⟨t, ht, hsp, fun s hs hsm => (hxneg s hs).ne hsm.1⟩
    · have hpeq : p = ![0, p 1] := by
        ext i; fin_cases i
        · exact hzero
        · rfl
      rcases half_return_exists (p 1) h1pos with ⟨t₁, T₁, ht₁, hT₁, hm₁, _, hpos₁, _, _⟩
      have hT₁pos : 0 < T₁ := lt_trans ht₁ hT₁
      rw [← hpeq] at hm₁ hpos₁
      rcases from_minus (vdpFlow T₁ p) hm₁ with ⟨T₂, hT₂, hsp₂, hneg₂⟩
      refine ⟨T₂ + T₁, by linarith, by rwa [vdpFlow_add_nonneg p hT₂.le hT₁pos.le], ?_⟩
      intro s hs hsm
      rcases lt_trichotomy s T₁ with hlt | rfl | hgt
      · exact (hpos₁ s ⟨hs.1, hlt⟩).ne' hsm.1
      · exact sigmaPlus_disjoint_sigmaMinus.le_bot ⟨hsm, hm₁⟩
      · have heq : vdpFlow s p = vdpFlow (s - T₁) (vdpFlow T₁ p) := by
          rw [← vdpFlow_add_nonneg p (sub_nonneg.mpr hgt.le) hT₁pos.le, sub_add_cancel]
        rw [heq] at hsm
        exact (hneg₂ (s - T₁) ⟨sub_pos.mpr hgt, by linarith [hs.2]⟩).ne hsm.1
  · rcases hit_sigmaMinus_of_x_pos hpos with ⟨T₁, hT₁, hm₁, hpos₁⟩
    rcases from_minus (vdpFlow T₁ p) hm₁ with ⟨T₂, hT₂, hsp₂, hneg₂⟩
    refine ⟨T₂ + T₁, by linarith, by rwa [vdpFlow_add_nonneg p hT₂.le hT₁.le], ?_⟩
    intro s hs hsm
    rcases lt_trichotomy s T₁ with hlt | rfl | hgt
    · exact (hpos₁ s ⟨hs.1.le, hlt⟩).ne' hsm.1
    · exact sigmaPlus_disjoint_sigmaMinus.le_bot ⟨hsm, hm₁⟩
    · have heq : vdpFlow s p = vdpFlow (s - T₁) (vdpFlow T₁ p) := by
        rw [← vdpFlow_add_nonneg p (sub_nonneg.mpr hgt.le) hT₁.le, sub_add_cancel]
      rw [heq] at hsm
      exact (hneg₂ (s - T₁) ⟨sub_pos.mpr hgt, by linarith [hs.2]⟩).ne hsm.1

/-- First positive hitting time `hitPlus p` of `Σ_+` and hitting ordinate `ordPlus p`. -/
noncomputable def hitPlus (p : Fin 2 → ℝ) : ℝ := by
  classical
  exact if hp : p ∈ puncturedPlane then (exists_unique_hit_sigmaPlus hp).choose else 0

noncomputable def ordPlus (p : Fin 2 → ℝ) : ℝ :=
  vdpFlow (hitPlus p) p 1

lemma hitPlus_spec {p : Fin 2 → ℝ} (hp : p ∈ puncturedPlane) :
    0 < hitPlus p ∧ vdpFlow (hitPlus p) p ∈ sigmaPlus ∧
      ∀ s ∈ Ioo 0 (hitPlus p), vdpFlow s p ∉ sigmaPlus := by
  classical
  simp only [hitPlus, dif_pos hp]
  exact (exists_unique_hit_sigmaPlus hp).choose_spec

lemma hitPlus_eq_of_first {p : Fin 2 → ℝ} (hp : p ∈ puncturedPlane) {t : ℝ}
    (ht : 0 < t) (hmem : vdpFlow t p ∈ sigmaPlus)
    (hfirst : ∀ s ∈ Ioo 0 t, vdpFlow s p ∉ sigmaPlus) :
    hitPlus p = t := by
  rcases hitPlus_spec hp with ⟨h0, hm0, hf0⟩
  rcases lt_trichotomy (hitPlus p) t with hlt | heq | hgt
  · exact False.elim (hfirst (hitPlus p) ⟨h0, hlt⟩ hm0)
  · exact heq
  · exact False.elim (hf0 t ⟨ht, hgt⟩ hmem)

lemma ordPlus_pos {p : Fin 2 → ℝ} (hp : p ∈ puncturedPlane) : 0 < ordPlus p :=
  (hitPlus_spec hp).2.1.2

lemma vdpFlow_hitPlus {p : Fin 2 → ℝ} (hp : p ∈ puncturedPlane) :
    vdpFlow (hitPlus p) p = ![0, ordPlus p] := by
  ext i; fin_cases i
  · exact (hitPlus_spec hp).2.1.1
  · rfl

/-- `hitPlus` is `C^∞` on `puncturedPlane \ sigmaPlus`. -/
lemma contDiffOn_hitPlus :
    ContDiffOn ℝ (⊤ : ℕ∞) hitPlus (puncturedPlane \ sigmaPlus) := by
  intro p₀ hp₀
  rcases hitPlus_spec hp₀.1 with ⟨ht₀, hm₀, hf₀⟩
  rcases exists_smooth_hitting_time ht₀ hm₀.1 hm₀.2.ne' with
    ⟨τloc, ε₁, ε₂, hε₁, hε₂, hε₂_lt, hτ0, hτ_sm, hτ_hit, hτ_uniq⟩
  -- 1. Near p₀, vdpFlow (τloc p) p 1 > 0
  have hy_cont : ContinuousAt (fun p => vdpFlow (τloc p) p 1) p₀ := by
    have hfl := (contDiffAt_vdpFlow ht₀.le p₀).continuousAt
    have harg : ContinuousAt (fun p => (τloc p, p)) p₀ :=
      hτ_sm.continuousAt.prodMk continuousAt_id
    have hfl' : ContinuousAt (fun tp : ℝ × (Fin 2 → ℝ) => vdpFlow tp.1 tp.2) (τloc p₀, p₀) := by
      rwa [hτ0]
    have hcomp1 : ContinuousAt (fun p => vdpFlow (τloc p) p) p₀ :=
      ContinuousAt.comp (g := fun tp : ℝ × (Fin 2 → ℝ) => vdpFlow tp.1 tp.2)
        (f := fun p => (τloc p, p)) hfl' harg
    exact ContinuousAt.comp (g := fun q : Fin 2 → ℝ => q 1)
      (continuous_apply 1).continuousAt hcomp1
  have hy_pos_ev : ∀ᶠ p in nhds p₀, 0 < vdpFlow (τloc p) p 1 :=
    hy_cont.eventually (Ioi_mem_nhds (by simpa only [hτ0] using hm₀.2))
  -- 2. Small-time exclusion s ∈ [0, δ₀]: since p₀ ∉ closure Σ_+, continuous flow avoids closure Σ_+
  let clS : Set (Fin 2 → ℝ) := {q | q 0 = 0 ∧ 0 ≤ q 1}
  have hcl_open : IsOpen clSᶜ := isClosed_closureSigmaPlus.isOpen_compl
  have hsig_sub : sigmaPlus ⊆ clS := fun _ h => ⟨h.1, h.2.le⟩
  have hp₀_ncl : p₀ ∉ clS := by
    rintro ⟨h0, h1⟩
    rcases eq_or_lt_of_le h1 with h1e | h1p
    · apply hp₀.1; ext i; fin_cases i
      · exact h0
      · exact h1e.symm
    · exact hp₀.2 ⟨h0, h1p⟩
  have hfl0_c : ContinuousAt (fun tp : ℝ × (Fin 2 → ℝ) => vdpFlow tp.1 tp.2) (0, p₀) :=
    (contDiffAt_vdpFlow_zero p₀).continuousAt
  have h0_avoid : ∀ᶠ tp : ℝ × (Fin 2 → ℝ) in nhds (0, p₀), vdpFlow tp.1 tp.2 ∈ clSᶜ := by
    have h0m : vdpFlow (0 : ℝ) p₀ ∈ clSᶜ := by rw [vdpFlow_zero]; exact hp₀_ncl
    exact hfl0_c.eventually (hcl_open.mem_nhds h0m)
  -- 3. Compact-interval exclusion s ∈ [0, t₀ - ε₂ / 2]: vdpFlow s p₀ ∈ clSᶜ for all s ∈ [0, t₀ -
  -- ε₂/2]
  let b : ℝ := hitPlus p₀ - ε₂ / 2
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hmid_avoid : ∀ s ∈ Icc 0 b,
      ∃ r_s > 0, ∀ t p, 0 ≤ t → |t - s| < r_s → ‖p - p₀‖ < r_s → vdpFlow t p ∉ sigmaPlus := by
    intro s hs
    have hsncl : vdpFlow s p₀ ∈ clSᶜ := by
      rcases eq_or_lt_of_le hs.1 with rfl | hspos
      · rw [vdpFlow_zero]; exact hp₀_ncl
      · rintro ⟨hx0, hy0⟩
        rcases eq_or_lt_of_le hy0 with hye | hyp
        · apply vdpFlow_ne_zero hp₀.1 hs.1
          ext i; fin_cases i
          · exact hx0
          · exact hye.symm
        · exact hf₀ s ⟨hspos, by dsimp [b] at hs; linarith [hs.2]⟩ ⟨hx0, hyp⟩
    have hc := (contDiffAt_vdpFlow hs.1 p₀).continuousAt
    rcases Metric.mem_nhds_iff.mp (hc.eventually (hcl_open.mem_nhds hsncl)) with ⟨r, hr, hrb⟩
    refine ⟨r, hr, fun t p _ hts hpp hmem => ?_⟩
    have hball : (t, p) ∈ Metric.ball (s, p₀) r := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by rwa [Real.dist_eq], by rwa [dist_eq_norm]⟩
    exact hrb hball (hsig_sub hmem)
  let _ := h0_avoid
  choose rf hrf_pos hrf using fun s : Icc 0 b => hmid_avoid s.1 s.2
  rcases isCompact_Icc.elim_finite_subcover
    (fun s : Icc 0 b => Metric.ball s.1 (rf s))
    (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrf_pos ⟨x, hx⟩)⟩)
    with ⟨F, hFcov⟩
  have hFne : F.Nonempty := by
    rcases Set.mem_iUnion₂.mp (hFcov ⟨le_rfl, hb_pos.le⟩) with ⟨i, hi, _⟩
    exact ⟨i, hi⟩
  let r_min : ℝ := F.inf' hFne rf
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff hFne).mpr fun i _ => hrf_pos i
  -- 4. Combine: for p with ‖p - p₀‖ < min ε₁ r_min, |τloc p - hitPlus p₀| < ε₂/2, y > 0, and p ≠ 0,
  -- we have hitPlus p = τloc p!
  have hτ_half : ∀ᶠ p in nhds p₀, |τloc p - hitPlus p₀| < ε₂ / 2 :=
    hτ_sm.continuousAt.eventually (Filter.mem_of_superset
      (Metric.ball_mem_nhds (τloc p₀) (half_pos hε₂))
      fun x hx => by simpa [hτ0, Metric.mem_ball, Real.dist_eq] using hx)
  have hnear : ∀ᶠ p in nhds p₀,
      p ∈ puncturedPlane ∧ ‖p - p₀‖ < min ε₁ r_min ∧
        |τloc p - hitPlus p₀| < ε₂ / 2 ∧ 0 < vdpFlow (τloc p) p 1 :=
    Filter.inter_mem (isOpen_compl_singleton.mem_nhds hp₀.1)
      (Filter.inter_mem
        (Filter.mem_of_superset (Metric.ball_mem_nhds p₀ (lt_min hε₁ hr_min_pos))
          fun p hp => by rwa [Metric.mem_ball, dist_eq_norm] at hp)
        (Filter.inter_mem hτ_half hy_pos_ev))
  have hev : hitPlus =ᶠ[nhds p₀] τloc := by
    filter_upwards [hnear] with p ⟨hpp, hpdist, hτhalf, hypos⟩
    have hpε₁ : ‖p - p₀‖ < ε₁ := lt_of_lt_of_le hpdist (min_le_left _ _)
    have hpr : ‖p - p₀‖ < r_min := lt_of_lt_of_le hpdist (min_le_right _ _)
    rcases hτ_hit p hpε₁ with ⟨hτbd, hτx⟩
    have hτ_pos : 0 < τloc p := by rw [abs_lt] at hτbd; linarith
    refine hitPlus_eq_of_first hpp hτ_pos ⟨hτx, hypos⟩ fun s hs hsm => ?_
    by_cases hsb : s ≤ b
    · rcases Set.mem_iUnion₂.mp (hFcov ⟨hs.1.le, hsb⟩) with ⟨i, hi, hsi⟩
      rw [Metric.mem_ball, Real.dist_eq] at hsi
      exact hrf i s p hs.1.le hsi (lt_of_lt_of_le hpr (Finset.inf'_le rf hi)) hsm
    · have hgt : b < s := lt_of_not_ge hsb
      have hs_close : |s - hitPlus p₀| < ε₂ := by
        rw [abs_lt] at hτhalf ⊢
        dsimp [b] at hgt
        exact ⟨by linarith, by linarith [hs.2]⟩
      have heq := hτ_uniq p s hpε₁ hs_close hsm.1
      linarith [hs.2]
  exact (hτ_sm.congr_of_eventuallyEq hev).contDiffWithinAt

lemma contDiffOn_ordPlus :
    ContDiffOn ℝ (⊤ : ℕ∞) ordPlus (puncturedPlane \ sigmaPlus) := by
  intro p₀ hp₀
  have ht₀ : 0 < hitPlus p₀ := (hitPlus_spec hp₀.1).1
  have hs_at : ContDiffAt ℝ (⊤ : ℕ∞) hitPlus p₀ :=
    contDiffOn_hitPlus.contDiffAt (isOpen_punctured_sdiff_sigmaPlus.mem_nhds hp₀)
  have hfl : ContDiffAt ℝ (⊤ : ℕ∞) (fun tp : ℝ × (Fin 2 → ℝ) => vdpFlow tp.1 tp.2)
      (hitPlus p₀, p₀) :=
    contDiffAt_vdpFlow ht₀.le p₀
  have hcomp_fl : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => vdpFlow (hitPlus p) p) p₀ :=
    ContDiffAt.comp (g := fun tp : ℝ × (Fin 2 → ℝ) => vdpFlow tp.1 tp.2)
      (f := fun p => (hitPlus p, p)) p₀ hfl (hs_at.prodMk contDiffAt_id)
  exact ((contDiff_apply ℝ ℝ 1).contDiffAt.comp p₀ hcomp_fl).contDiffWithinAt

/-- First positive hitting time `hitMinus p` and positive ordinate `ordMinus p` of `Σ_-`,
obtained from `hitPlus`/`ordPlus` via the odd symmetry `vdp(-p) = -vdp(p)`. -/
noncomputable def hitMinus (p : Fin 2 → ℝ) : ℝ := hitPlus (-p)
noncomputable def ordMinus (p : Fin 2 → ℝ) : ℝ := ordPlus (-p)

lemma hitMinus_spec {p : Fin 2 → ℝ} (hp : p ∈ puncturedPlane) :
    0 < hitMinus p ∧ vdpFlow (hitMinus p) p = ![0, -ordMinus p] ∧
      0 < ordMinus p ∧ ∀ s ∈ Ioo 0 (hitMinus p), vdpFlow s p ∉ sigmaMinus := by
  have hnp : -p ∈ puncturedPlane := neg_ne_zero.mpr hp
  rcases hitPlus_spec hnp with ⟨ht, hm, hf⟩
  have hnf : ∀ s ≥ 0, vdpFlow s (-p) = -vdpFlow s p := fun s hs =>
    vdpFlow_neg p (lt_of_lt_of_le (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) hs)
  refine ⟨ht, ?_, ordPlus_pos hnp, ?_⟩
  · ext i; fin_cases i
    · have h0 : vdpFlow (hitPlus (-p)) (-p) 0 = 0 := hm.1
      rw [hnf _ ht.le, Pi.neg_apply, neg_eq_zero] at h0; exact h0
    · change vdpFlow (hitPlus (-p)) p 1 = -vdpFlow (hitPlus (-p)) (-p) 1
      rw [hnf _ ht.le, Pi.neg_apply, neg_neg]
  · intro s hs hsm
    apply hf s hs
    rw [hnf s hs.1.le, ← mem_sigmaMinus_iff_neg]
    exact hsm

lemma hitMinus_eq_of_first {p : Fin 2 → ℝ} (hp : p ∈ puncturedPlane) {t : ℝ}
    (ht : 0 < t) (hmem : vdpFlow t p ∈ sigmaMinus)
    (hfirst : ∀ s ∈ Ioo 0 t, vdpFlow s p ∉ sigmaMinus) :
    hitMinus p = t := by
  have hnp : -p ∈ puncturedPlane := neg_ne_zero.mpr hp
  have hnf : ∀ s ≥ 0, vdpFlow s (-p) = -vdpFlow s p := fun s hs =>
    vdpFlow_neg p (lt_of_lt_of_le (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) hs)
  refine hitPlus_eq_of_first hnp ht ?_ ?_
  · rw [hnf t ht.le, ← mem_sigmaMinus_iff_neg]; exact hmem
  · intro s hs hsp
    apply hfirst s hs
    rw [mem_sigmaMinus_iff_neg, ← hnf s hs.1.le]; exact hsp

lemma contDiffOn_hitMinus : ContDiffOn ℝ (⊤ : ℕ∞) hitMinus (puncturedPlane \ sigmaMinus) :=
  contDiffOn_hitPlus.comp contDiff_neg.contDiffOn fun p hp =>
    ⟨neg_ne_zero.mpr hp.1, fun h => hp.2 ((mem_sigmaMinus_iff_neg p).mpr h)⟩

lemma contDiffOn_ordMinus : ContDiffOn ℝ (⊤ : ℕ∞) ordMinus (puncturedPlane \ sigmaMinus) :=
  contDiffOn_ordPlus.comp contDiff_neg.contDiffOn fun p hp =>
    ⟨neg_ne_zero.mpr hp.1, fun h => hp.2 ((mem_sigmaMinus_iff_neg p).mpr h)⟩

/-! ### Half-return map `halfMap : (0, ∞) → (0, ∞)` and half-return time `halfTime` -/

noncomputable def halfTime (y : ℝ) : ℝ := hitMinus ![0, y]
noncomputable def halfMap (y : ℝ) : ℝ := ordMinus ![0, y]

lemma pt_sigmaPlus_mem {y : ℝ} (hy : 0 < y) :
    (![0, y] : Fin 2 → ℝ) ∈ puncturedPlane \ sigmaMinus :=
  ⟨fun h => hy.ne' (congrFun h 1), fun h => by linarith [show y < 0 from h.2]⟩

lemma contDiffOn_vec0 : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => (![0, y] : Fin 2 → ℝ)) := by
  rw [contDiff_pi]; intro i; fin_cases i
  · exact contDiff_const
  · exact contDiff_id

lemma contDiffOn_halfTime : ContDiffOn ℝ (⊤ : ℕ∞) halfTime (Ioi 0) :=
  contDiffOn_hitMinus.comp contDiffOn_vec0.contDiffOn fun _ hy => pt_sigmaPlus_mem hy

lemma contDiffOn_halfMap : ContDiffOn ℝ (⊤ : ℕ∞) halfMap (Ioi 0) :=
  contDiffOn_ordMinus.comp contDiffOn_vec0.contDiffOn fun _ hy => pt_sigmaPlus_mem hy

lemma halfTime_pos {y : ℝ} (hy : 0 < y) : 0 < halfTime y :=
  (hitMinus_spec (pt_sigmaPlus_mem hy).1).1

lemma halfMap_pos {y : ℝ} (hy : 0 < y) : 0 < halfMap y :=
  (hitMinus_spec (pt_sigmaPlus_mem hy).1).2.2.1

lemma vdpFlow_halfTime {y : ℝ} (hy : 0 < y) :
    vdpFlow (halfTime y) ![0, y] = ![0, -halfMap y] :=
  (hitMinus_spec (pt_sigmaPlus_mem hy).1).2.1

/-- Detailed structure of the half-orbit for `y > 0`. -/
lemma half_orbit_structure {y : ℝ} (hy : 0 < y) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ < halfTime y ∧
      vdpFlow t₁ ![0, y] 1 = vdpF (vdpFlow t₁ ![0, y] 0) ∧
      (∀ s ∈ Ioo 0 (halfTime y), 0 < vdpFlow s ![0, y] 0) ∧
      (∀ s ∈ Ico 0 t₁, vdpF (vdpFlow s ![0, y] 0) < vdpFlow s ![0, y] 1) ∧
      (∀ s ∈ Ioo t₁ (halfTime y), vdpFlow s ![0, y] 1 < vdpF (vdpFlow s ![0, y] 0)) := by
  rcases half_return_exists y hy with ⟨t₁, T, ht₁, hT, hm, heq, hpos, hbef, hbel⟩
  have hTeq : halfTime y = T :=
    hitMinus_eq_of_first (pt_sigmaPlus_mem hy).1 (lt_trans ht₁ hT) hm
      fun s hs hsm => (hpos s hs).ne' hsm.1
  rw [hTeq]
  exact ⟨t₁, ht₁, hT, heq, hpos, hbef, hbel⟩

noncomputable def turnTime (y : ℝ) : ℝ :=
  if hy : 0 < y then (half_orbit_structure hy).choose else 0

noncomputable def xMax (y : ℝ) : ℝ :=
  vdpFlow (turnTime y) ![0, y] 0

lemma turnTime_spec {y : ℝ} (hy : 0 < y) :
    0 < turnTime y ∧ turnTime y < halfTime y ∧
      vdpFlow (turnTime y) ![0, y] 1 = vdpF (xMax y) ∧
      (∀ s ∈ Ioo 0 (halfTime y), 0 < vdpFlow s ![0, y] 0) ∧
      (∀ s ∈ Ico 0 (turnTime y), vdpF (vdpFlow s ![0, y] 0) < vdpFlow s ![0, y] 1) ∧
      (∀ s ∈ Ioo (turnTime y) (halfTime y), vdpFlow s ![0, y] 1 < vdpF (vdpFlow s ![0, y] 0)) := by
  simp only [turnTime, xMax, dif_pos hy]
  exact (half_orbit_structure hy).choose_spec

lemma xMax_pos {y : ℝ} (hy : 0 < y) : 0 < xMax y := by
  rcases turnTime_spec hy with ⟨h1, h2, _, hpos, _, _⟩
  exact hpos (turnTime y) ⟨h1, h2⟩

lemma half_x_strictMono {y : ℝ} (hy : 0 < y) :
    StrictMonoOn (fun s => vdpFlow s ![0, y] 0) (Icc 0 (turnTime y)) := by
  rcases turnTime_spec hy with ⟨_, _, _, _, hbef, _⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (turnTime y))
    (((continuous_apply 0).comp_continuousOn (continuousOn_flow_Ici _)).mono fun _ h => h.1)
    fun s hs => ?_
  rw [interior_Icc] at hs
  rw [(hasDerivAt_flow_x _ hs.1.le).deriv]
  linarith [hbef s ⟨hs.1.le, hs.2⟩]

lemma half_x_strictAnti {y : ℝ} (hy : 0 < y) :
    StrictAntiOn (fun s => vdpFlow s ![0, y] 0) (Icc (turnTime y) (halfTime y)) := by
  rcases turnTime_spec hy with ⟨h1, _, _, _, _, hbel⟩
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (((continuous_apply 0).comp_continuousOn (continuousOn_flow_Ici _)).mono
      fun _ h => h1.le.trans h.1)
    fun s hs => ?_
  rw [interior_Icc] at hs
  rw [(hasDerivAt_flow_x _ (h1.le.trans hs.1.le)).deriv]
  linarith [hbel s hs]

lemma half_y_strictAnti {y : ℝ} (hy : 0 < y) :
    StrictAntiOn (fun s => vdpFlow s ![0, y] 1) (Icc 0 (halfTime y)) := by
  rcases turnTime_spec hy with ⟨_, _, _, hpos, _, _⟩
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (halfTime y))
    (((continuous_apply 1).comp_continuousOn (continuousOn_flow_Ici _)).mono fun _ h => h.1)
    fun s hs => ?_
  rw [interior_Icc] at hs
  rw [(hasDerivAt_flow_y _ hs.1.le).deriv]
  linarith [hpos s hs]

/-- Distinct half-orbits (or distinct times on a half-orbit) are disjoint. -/
lemma half_orbits_disjoint {y₁ y₂ s₁ s₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hs₁ : s₁ ∈ Icc 0 (halfTime y₁)) (hs₂ : s₂ ∈ Icc 0 (halfTime y₂))
    (heq : vdpFlow s₁ ![0, y₁] = vdpFlow s₂ ![0, y₂]) :
    y₁ = y₂ ∧ s₁ = s₂ := by
  have back : ∀ {ya yb sa sb : ℝ}, 0 < ya → 0 < yb →
      sa ∈ Icc 0 (halfTime ya) → sb ∈ Icc 0 (halfTime yb) → sa ≤ sb →
      vdpFlow sa ![0, ya] = vdpFlow sb ![0, yb] → ya = yb ∧ sa = sb := by
    intro ya yb sa sb hya hyb hsa hsb hle hsame
    have huniq : vdpFlow 0 ![0, ya] = vdpFlow (sb - sa) ![0, yb] := by
      let γ₁ : ℝ → Fin 2 → ℝ := fun u => vdpFlow u ![0, ya]
      let γ₂ : ℝ → Fin 2 → ℝ := fun u => vdpFlow (u + (sb - sa)) ![0, yb]
      let δa := localStep ‖(![0, ya] : Fin 2 → ℝ)‖
      let δb := localStep ‖(![0, yb] : Fin 2 → ℝ)‖
      have hδa : 0 < δa := localStep_pos _ (norm_nonneg _)
      have hδb : 0 < δb := localStep_pos _ (norm_nonneg _)
      let amin : ℝ := -min δa δb
      have hsub : sb - sa ≥ 0 := sub_nonneg.mpr hle
      have heq_on := vdp_unique_Ioo (a := amin) (b := sa + 1) (t₀ := sa)
        ⟨by dsimp [amin]; linarith [lt_min hδa hδb, hsa.1], by linarith⟩
        (fun u hu => hasDerivAt_vdpFlow _ (by
          have h1 : -δa ≤ amin := neg_le_neg (min_le_left _ _)
          exact lt_of_le_of_lt h1 hu.1))
        (fun u hu => by
          have hub : -δb < u + (sb - sa) := by
            have h1 : -δb ≤ amin := neg_le_neg (min_le_right _ _)
            have h2 : amin < u := hu.1
            linarith
          simpa [γ₂, Function.comp_def] using
            (hasDerivAt_vdpFlow (![0, yb]) hub).hasFDerivAt.comp_hasDerivAt u
              ((hasDerivAt_id u).add_const (sb - sa)))
        (by simpa [γ₁, γ₂] using hsame)
      have h0mem : (0 : ℝ) ∈ Ioo amin (sa + 1) :=
        ⟨neg_lt_zero.mpr (lt_min hδa hδb), by linarith [hsa.1]⟩
      simpa [γ₁, γ₂] using heq_on h0mem
    rw [vdpFlow_zero] at huniq
    rcases eq_or_lt_of_le (sub_nonneg.mpr hle) with hd0 | hdpos
    · have hsab : sa = sb := by linarith
      rw [← hd0, vdpFlow_zero] at huniq
      exact ⟨congrFun huniq 1, hsab⟩
    · have hle_T : sb - sa ≤ halfTime yb := by linarith [hsa.1, hsb.2]
      rcases eq_or_lt_of_le hle_T with hdT | hdlt
      · rw [hdT, vdpFlow_halfTime hyb] at huniq
        have h1 : ya = -halfMap yb := congrFun huniq 1
        linarith [halfMap_pos hyb]
      · have hpos := (turnTime_spec hyb).2.2.2.1 (sb - sa) ⟨hdpos, hdlt⟩
        have hx0 : vdpFlow (sb - sa) ![0, yb] 0 = 0 := (congrFun huniq 0).symm
        linarith
  rcases le_total s₁ s₂ with hle | hle
  · exact back hy₁ hy₂ hs₁ hs₂ hle heq
  · rcases back hy₂ hy₁ hs₂ hs₁ hle heq.symm with ⟨h1, h2⟩
    exact ⟨h1.symm, h2.symm⟩

/-! ### Top and bottom branch inverse times `tTop y ξ`, `tBot y ξ`, and graphs `yTop`, `yBot` -/

lemma exists_tTop {y ξ : ℝ} (hy : 0 < y) (hξ : ξ ∈ Icc 0 (xMax y)) :
    ∃ t ∈ Icc 0 (turnTime y), vdpFlow t ![0, y] 0 = ξ := by
  have hc : ContinuousOn (fun s => vdpFlow s ![0, y] 0) (Icc 0 (turnTime y)) :=
    ((continuous_apply 0).comp_continuousOn (continuousOn_flow_Ici _)).mono fun _ h => h.1
  have h0 : vdpFlow 0 ![0, y] 0 = 0 := by simp [vdpFlow_zero]
  have h1 : vdpFlow (turnTime y) ![0, y] 0 = xMax y := rfl
  have hivt := intermediate_value_Icc (turnTime_spec hy).1.le hc
  rw [h0, h1] at hivt
  exact hivt hξ

lemma exists_tBot {y ξ : ℝ} (hy : 0 < y) (hξ : ξ ∈ Icc 0 (xMax y)) :
    ∃ t ∈ Icc (turnTime y) (halfTime y), vdpFlow t ![0, y] 0 = ξ := by
  have ht := turnTime_spec hy
  have hc : ContinuousOn (fun s => vdpFlow s ![0, y] 0) (Icc (turnTime y) (halfTime y)) :=
    ((continuous_apply 0).comp_continuousOn (continuousOn_flow_Ici _)).mono
      fun _ h => ht.1.le.trans h.1
  have h0 : vdpFlow (turnTime y) ![0, y] 0 = xMax y := rfl
  have h1 : vdpFlow (halfTime y) ![0, y] 0 = 0 := by rw [vdpFlow_halfTime hy]; rfl
  have hivt := intermediate_value_Icc' ht.2.1.le hc
  rw [h1, h0] at hivt
  exact hivt hξ

noncomputable def tTop (y ξ : ℝ) : ℝ :=
  if h : 0 < y ∧ ξ ∈ Icc 0 (xMax y) then (exists_tTop h.1 h.2).choose else 0

noncomputable def tBot (y ξ : ℝ) : ℝ :=
  if h : 0 < y ∧ ξ ∈ Icc 0 (xMax y) then (exists_tBot h.1 h.2).choose else 0

noncomputable def yTop (y ξ : ℝ) : ℝ := vdpFlow (tTop y ξ) ![0, y] 1
noncomputable def yBot (y ξ : ℝ) : ℝ := vdpFlow (tBot y ξ) ![0, y] 1

lemma tTop_spec {y ξ : ℝ} (hy : 0 < y) (hξ : ξ ∈ Icc 0 (xMax y)) :
    tTop y ξ ∈ Icc 0 (turnTime y) ∧ vdpFlow (tTop y ξ) ![0, y] 0 = ξ := by
  simp only [tTop, dif_pos (And.intro hy hξ)]
  exact (exists_tTop hy hξ).choose_spec

lemma tBot_spec {y ξ : ℝ} (hy : 0 < y) (hξ : ξ ∈ Icc 0 (xMax y)) :
    tBot y ξ ∈ Icc (turnTime y) (halfTime y) ∧ vdpFlow (tBot y ξ) ![0, y] 0 = ξ := by
  simp only [tBot, dif_pos (And.intro hy hξ)]
  exact (exists_tBot hy hξ).choose_spec

lemma tTop_eq {y ξ t : ℝ} (hy : 0 < y) (ht : t ∈ Icc 0 (turnTime y))
    (hx : vdpFlow t ![0, y] 0 = ξ) : tTop y ξ = t := by
  have hξ : ξ ∈ Icc 0 (xMax y) := by
    rw [← hx]
    refine ⟨?_, (half_x_strictMono hy).monotoneOn ht ⟨(turnTime_spec hy).1.le, le_rfl⟩ ht.2⟩
    have h0 := (half_x_strictMono hy).monotoneOn ⟨le_rfl, (turnTime_spec hy).1.le⟩ ht ht.1
    simpa [vdpFlow_zero] using h0
  exact (half_x_strictMono hy).injOn (tTop_spec hy hξ).1 ht ((tTop_spec hy hξ).2.trans hx.symm)

lemma tBot_eq {y ξ t : ℝ} (hy : 0 < y) (ht : t ∈ Icc (turnTime y) (halfTime y))
    (hx : vdpFlow t ![0, y] 0 = ξ) : tBot y ξ = t := by
  have hts := turnTime_spec hy
  have hξ : ξ ∈ Icc 0 (xMax y) := by
    rw [← hx]
    exact ⟨by
        have h1 : vdpFlow (halfTime y) ![0, y] 0 = 0 := by rw [vdpFlow_halfTime hy]; rfl
        have h2 := (half_x_strictAnti hy).antitoneOn ht ⟨hts.2.1.le, le_rfl⟩ ht.2
        change vdpFlow (halfTime y) ![0, y] 0 ≤ vdpFlow t ![0, y] 0 at h2
        linarith,
      (half_x_strictAnti hy).antitoneOn ⟨le_rfl, hts.2.1.le⟩ ht ht.1⟩
  exact (half_x_strictAnti hy).injOn (tBot_spec hy hξ).1 ht ((tBot_spec hy hξ).2.trans hx.symm)

lemma continuousOn_of_strictMono_inv {a b c d : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_mono : StrictMonoOn f (Icc a b))
    (hg_mem : ∀ x ∈ Icc c d, g x ∈ Icc a b) (hfg : ∀ x ∈ Icc c d, f (g x) = x) :
    ContinuousOn g (Icc c d) := by
  have hg_mono : StrictMonoOn g (Icc c d) := fun x hx y hy hxy => by
    by_contra hge
    have hle := hf_mono.monotoneOn (hg_mem y hy) (hg_mem x hx) (not_lt.mp hge)
    rw [hfg x hx, hfg y hy] at hle; linarith
  intro x₀ hx₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let t₀ := g x₀
  have ht₀ : t₀ ∈ Icc a b := hg_mem x₀ hx₀
  let l : ℝ := if a < t₀ then f (max a (t₀ - ε / 2)) else x₀ - 1
  let r : ℝ := if t₀ < b then f (min b (t₀ + ε / 2)) else x₀ + 1
  have hl : l < x₀ := by
    dsimp [l]; split_ifs with h
    · rw [← hfg x₀ hx₀]
      exact hf_mono ⟨le_max_left _ _, (max_lt h (by linarith)).le.trans ht₀.2⟩ ht₀
        (max_lt h (by linarith))
    · linarith
  have hr : x₀ < r := by
    dsimp [r]; split_ifs with h
    · rw [← hfg x₀ hx₀]
      exact hf_mono ht₀ ⟨ht₀.1.trans (lt_min h (by linarith)).le, min_le_left _ _⟩
        (lt_min h (by linarith))
    · linarith
  let _ := hab; let _ := hf_cont; let _ := hg_mono
  refine ⟨min (x₀ - l) (r - x₀), lt_min (by linarith) (by linarith), fun x hx hdx => ?_⟩
  rw [Real.dist_eq, abs_lt] at hdx ⊢
  have hxl : l < x := by linarith [hdx.1, min_le_left (x₀ - l) (r - x₀)]
  have hxr : x < r := by linarith [hdx.2, min_le_right (x₀ - l) (r - x₀)]
  have htx : g x ∈ Icc a b := hg_mem x hx
  constructor
  · by_cases ha : a < t₀
    · simp only [l, if_pos ha] at hxl
      rw [← hfg x hx] at hxl
      have hgt : max a (t₀ - ε / 2) < g x := by
        by_contra hle
        exact not_le_of_gt hxl (hf_mono.monotoneOn htx
          ⟨le_max_left _ _, (max_lt ha (by linarith)).le.trans ht₀.2⟩ (not_lt.mp hle))
      have : t₀ - ε / 2 < g x := lt_of_le_of_lt (le_max_right _ _) hgt
      change -ε < g x - t₀; linarith
    · have : t₀ = a := le_antisymm (not_lt.mp ha) ht₀.1
      change -ε < g x - t₀; linarith [htx.1]
  · by_cases hb : t₀ < b
    · simp only [r, if_pos hb] at hxr
      rw [← hfg x hx] at hxr
      have hlt : g x < min b (t₀ + ε / 2) := by
        by_contra hge
        exact not_le_of_gt hxr (hf_mono.monotoneOn
          ⟨ht₀.1.trans (lt_min hb (by linarith)).le, min_le_left _ _⟩ htx (not_lt.mp hge))
      have : g x < t₀ + ε / 2 := lt_of_lt_of_le hlt (min_le_right _ _)
      change g x - t₀ < ε; linarith
    · have : t₀ = b := le_antisymm ht₀.2 (not_lt.mp hb)
      change g x - t₀ < ε; linarith [htx.2]

lemma continuousOn_tTop {y : ℝ} (hy : 0 < y) :
    ContinuousOn (tTop y) (Icc 0 (xMax y)) :=
  continuousOn_of_strictMono_inv (turnTime_spec hy).1.le
    (((continuous_apply 0).comp_continuousOn (continuousOn_flow_Ici _)).mono fun _ h => h.1)
    (half_x_strictMono hy)
    (fun _ hξ => (tTop_spec hy hξ).1)
    (fun _ hξ => (tTop_spec hy hξ).2)

lemma continuousOn_tBot {y : ℝ} (hy : 0 < y) :
    ContinuousOn (tBot y) (Icc 0 (xMax y)) := by
  have hts := turnTime_spec hy
  have hneg := continuousOn_of_strictMono_inv (a := -halfTime y) (b := -turnTime y)
    (neg_le_neg hts.2.1.le)
    (f := fun u => vdpFlow (-u) ![0, y] 0) (g := fun ξ => -tBot y ξ)
    (((continuous_apply 0).comp_continuousOn (continuousOn_flow_Ici _)).comp
      continuousOn_neg fun u hu => by
        have hu2 : u ≤ -turnTime y := hu.2
        have h1 : 0 < turnTime y := hts.1
        change 0 ≤ -u; linarith)
    (fun u hu v hv huv => half_x_strictAnti hy
      ⟨by linarith [hv.2], by linarith [hv.1]⟩
      ⟨by linarith [hu.2], by linarith [hu.1]⟩ (neg_lt_neg huv))
    (fun ξ hξ => ⟨neg_le_neg (tBot_spec hy hξ).1.2, neg_le_neg (tBot_spec hy hξ).1.1⟩)
    (fun ξ hξ => by simp [(tBot_spec hy hξ).2])
  exact (ContinuousOn.neg hneg).congr fun _ _ => (neg_neg _).symm

lemma continuousOn_yTop {y : ℝ} (hy : 0 < y) :
    ContinuousOn (yTop y) (Icc 0 (xMax y)) :=
  (((continuous_apply 1).comp_continuousOn (continuousOn_flow_Ici _)).comp
    (continuousOn_tTop hy) fun _ hξ => (tTop_spec hy hξ).1.1)

lemma continuousOn_yBot {y : ℝ} (hy : 0 < y) :
    ContinuousOn (yBot y) (Icc 0 (xMax y)) :=
  (((continuous_apply 1).comp_continuousOn (continuousOn_flow_Ici _)).comp
    (continuousOn_tBot hy) fun _ hξ => (turnTime_spec hy).1.le.trans (tBot_spec hy hξ).1.1)

lemma yTop_zero {y : ℝ} (hy : 0 < y) : yTop y 0 = y := by
  have ht : tTop y 0 = 0 :=
    tTop_eq hy ⟨le_rfl, (turnTime_spec hy).1.le⟩ (by simp [vdpFlow_zero])
  simp [yTop, ht, vdpFlow_zero]

lemma yTop_xMax {y : ℝ} (hy : 0 < y) : yTop y (xMax y) = vdpF (xMax y) := by
  have ht : tTop y (xMax y) = turnTime y :=
    tTop_eq hy ⟨(turnTime_spec hy).1.le, le_rfl⟩ rfl
  simp only [yTop, ht]; exact (turnTime_spec hy).2.2.1

lemma yBot_zero {y : ℝ} (hy : 0 < y) : yBot y 0 = -halfMap y := by
  have ht : tBot y 0 = halfTime y :=
    tBot_eq hy ⟨(turnTime_spec hy).2.1.le, le_rfl⟩ (by rw [vdpFlow_halfTime hy]; rfl)
  simp [yBot, ht, vdpFlow_halfTime hy]

lemma yBot_xMax {y : ℝ} (hy : 0 < y) : yBot y (xMax y) = vdpF (xMax y) := by
  have ht : tBot y (xMax y) = turnTime y :=
    tBot_eq hy ⟨le_rfl, (turnTime_spec hy).2.1.le⟩ rfl
  simp only [yBot, ht]; exact (turnTime_spec hy).2.2.1

lemma yTop_gt_vdpF {y ξ : ℝ} (hy : 0 < y) (hξ : ξ ∈ Ico 0 (xMax y)) :
    vdpF ξ < yTop y ξ := by
  have hsp := tTop_spec hy ⟨hξ.1, hξ.2.le⟩
  have hlt : tTop y ξ < turnTime y := lt_of_le_of_ne hsp.1.2 fun heq => by
    have : vdpFlow (turnTime y) ![0, y] 0 = xMax y := rfl
    rw [← heq, hsp.2] at this; exact hξ.2.ne this
  have hb := (turnTime_spec hy).2.2.2.2.1 (tTop y ξ) ⟨hsp.1.1, hlt⟩
  rwa [hsp.2] at hb

lemma yBot_lt_vdpF {y ξ : ℝ} (hy : 0 < y) (hξ : ξ ∈ Ico 0 (xMax y)) :
    yBot y ξ < vdpF ξ := by
  have hsp := tBot_spec hy ⟨hξ.1, hξ.2.le⟩
  have hgt : turnTime y < tBot y ξ := lt_of_le_of_ne hsp.1.1 fun heq => by
    have : vdpFlow (turnTime y) ![0, y] 0 = xMax y := rfl
    rw [heq, hsp.2] at this; exact hξ.2.ne this
  rcases eq_or_lt_of_le hsp.1.2 with heq | hlt
  · have hξ0 : ξ = 0 := by rw [← hsp.2, heq, vdpFlow_halfTime hy]; rfl
    rw [hξ0, yBot_zero hy]; simp only [vdpF]; norm_num; linarith [halfMap_pos hy]
  · have hb := (turnTime_spec hy).2.2.2.2.2 (tBot y ξ) ⟨hgt, hlt⟩
    rwa [hsp.2] at hb

lemma yTop_le_self {y ξ : ℝ} (hy : 0 < y) (hξ : ξ ∈ Icc 0 (xMax y)) :
    yTop y ξ ≤ y := by
  have hsp := tTop_spec hy hξ
  have h := (half_y_strictAnti hy).antitoneOn
    ⟨le_rfl, (halfTime_pos hy).le⟩
    ⟨hsp.1.1, hsp.1.2.trans (turnTime_spec hy).2.1.le⟩ hsp.1.1
  simpa [yTop, vdpFlow_zero] using h

/-- Exact derivative of the inverse function of a differentiable function with nonzero derivative.
-/
lemma hasDerivAt_inv_on_Ioo {a b : ℝ} {f g : ℝ → ℝ} {x₀ f' : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hg_cont : ContinuousWithinAt g (Icc a b) x₀)
    (hfg : ∀ x ∈ Icc a b, f (g x) = x)
    (hfd : HasDerivAt f f' (g x₀)) (hf' : f' ≠ 0) :
    HasDerivAt g f'⁻¹ x₀ := by
  have hg_at : ContinuousAt g x₀ := hg_cont.continuousAt (Icc_mem_nhds hx₀.1 hx₀.2)
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_f : Tendsto (fun t => (t - g x₀)⁻¹ * (f t - f (g x₀)))
      (nhdsWithin (g x₀) ({g x₀}ᶜ)) (nhds f') :=
    (hasDerivAt_iff_tendsto_slope.mp hfd).congr fun _ => by
      simp [slope_def_field, div_eq_inv_mul]
  have hmaps : Tendsto g (nhdsWithin x₀ ({x₀}ᶜ ∩ Ioo a b)) (nhdsWithin (g x₀) ({g x₀}ᶜ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hg_at.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x ⟨hxne, hxab⟩
    intro (hgeq : g x = g x₀)
    have hxne' : x ≠ x₀ := hxne
    apply hxne'
    rw [← hfg x (Ioo_subset_Icc_self hxab), hgeq, hfg x₀ (Ioo_subset_Icc_self hx₀)]
  have hcomp := (hslope_f.comp hmaps).inv₀ hf'
  have hnhds : nhdsWithin x₀ ({x₀}ᶜ ∩ Ioo a b) = nhdsWithin x₀ ({x₀}ᶜ) := by
    rw [Set.inter_comm]
    exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx₀))
  rw [hnhds] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx₀)] with x hxne hxab
  have h1 := hfg x (Ioo_subset_Icc_self hxab)
  have h2 := hfg x₀ (Ioo_subset_Icc_self hx₀)
  have hxne' : x ≠ x₀ := hxne
  have hxx : x - x₀ ≠ 0 := sub_ne_zero.mpr hxne'
  have hgg : g x - g x₀ ≠ 0 := fun h => hxne' (by rw [← h1, ← h2, sub_eq_zero.mp h])
  simp only [Function.comp_apply, slope_def_field, h1, h2]
  field_simp [hxx, hgg]

lemma hasDerivAt_tTop {y ξ : ℝ} (hy : 0 < y) (hξ : ξ ∈ Ioo 0 (xMax y)) :
    HasDerivAt (tTop y) (yTop y ξ - vdpF ξ)⁻¹ ξ := by
  have hsp := tTop_spec hy (Ioo_subset_Icc_self hξ)
  have hpos : 0 < yTop y ξ - vdpF ξ := sub_pos.mpr (yTop_gt_vdpF hy ⟨hξ.1.le, hξ.2⟩)
  have hfd : HasDerivAt (fun s => vdpFlow s ![0, y] 0) (yTop y ξ - vdpF ξ) (tTop y ξ) := by
    simpa only [yTop, hsp.2] using hasDerivAt_flow_x (![0, y]) hsp.1.1
  exact hasDerivAt_inv_on_Ioo hξ (continuousOn_tTop hy ξ (Ioo_subset_Icc_self hξ))
    (fun x hx => (tTop_spec hy hx).2) hfd hpos.ne'

lemma hasDerivAt_yTop {y ξ : ℝ} (hy : 0 < y) (hξ : ξ ∈ Ioo 0 (xMax y)) :
    HasDerivAt (yTop y) (-ξ / (yTop y ξ - vdpF ξ)) ξ := by
  have hsp := tTop_spec hy (Ioo_subset_Icc_self hξ)
  have hyd : HasDerivAt (fun s => vdpFlow s ![0, y] 1) (-ξ) (tTop y ξ) := by
    simpa only [hsp.2] using hasDerivAt_flow_y (![0, y]) hsp.1.1
  exact (HasDerivAt.comp (h₂ := fun s => vdpFlow s ![0, y] 1) (h := tTop y)
    ξ hyd (hasDerivAt_tTop hy hξ)).congr_deriv (div_eq_mul_inv _ _).symm

lemma hasDerivAt_tBot {y ξ : ℝ} (hy : 0 < y) (hξ : ξ ∈ Ioo 0 (xMax y)) :
    HasDerivAt (tBot y) (-(vdpF ξ - yBot y ξ)⁻¹) ξ := by
  have hsp := tBot_spec hy (Ioo_subset_Icc_self hξ)
  have hpos : 0 < vdpF ξ - yBot y ξ := sub_pos.mpr (yBot_lt_vdpF hy ⟨hξ.1.le, hξ.2⟩)
  have hfd : HasDerivAt (fun s => vdpFlow s ![0, y] 0) (-(vdpF ξ - yBot y ξ)) (tBot y ξ) := by
    have h := hasDerivAt_flow_x (![0, y]) ((turnTime_spec hy).1.le.trans hsp.1.1)
    simp only [hsp.2] at h
    exact h.congr_deriv (by dsimp [yBot]; ring)
  have hd := hasDerivAt_inv_on_Ioo hξ (continuousOn_tBot hy ξ (Ioo_subset_Icc_self hξ))
    (fun x hx => (tBot_spec hy hx).2) hfd (neg_ne_zero.mpr hpos.ne')
  exact hd.congr_deriv (by rw [inv_neg])

/-! ### Non-crossing, vertical gap expansion, and strict monotonicity of `xMax` and `halfMap` -/

lemma yTop_sub_ge {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : y₁ < y₂) :
    ∀ ξ ∈ Icc 0 (min (xMax y₁) (xMax y₂)), y₂ - y₁ ≤ yTop y₂ ξ - yTop y₁ ξ := by
  have hy₂p : 0 < y₂ := lt_trans hy₁ hy₂
  let m : ℝ := min (xMax y₁) (xMax y₂)
  have hm : 0 < m := lt_min (xMax_pos hy₁) (xMax_pos hy₂p)
  have hsub₁ : Icc 0 m ⊆ Icc 0 (xMax y₁) := Icc_subset_Icc_right (min_le_left _ _)
  have hsub₂ : Icc 0 m ⊆ Icc 0 (xMax y₂) := Icc_subset_Icc_right (min_le_right _ _)
  have hdiff_cont : ContinuousOn (fun ξ => yTop y₂ ξ - yTop y₁ ξ) (Icc 0 m) :=
    ((continuousOn_yTop hy₂p).mono hsub₂).sub ((continuousOn_yTop hy₁).mono hsub₁)
  -- First, yTop y₁ ξ < yTop y₂ ξ for all ξ ∈ [0, m] by non-crossing of orbits + IVT
  have hstrict : ∀ ξ ∈ Icc 0 m, yTop y₁ ξ < yTop y₂ ξ := by
    intro ξ hξ
    by_contra hle
    have h0 : 0 < yTop y₂ 0 - yTop y₁ 0 := by rw [yTop_zero hy₂p, yTop_zero hy₁]; linarith
    have h1 : yTop y₂ ξ - yTop y₁ ξ ≤ 0 := by linarith
    rcases intermediate_value_Icc' hξ.1 (hdiff_cont.mono (Icc_subset_Icc_right hξ.2))
      ⟨h1, h0.le⟩ with ⟨ζ, hζ, hζ0⟩
    have hζ1 : ζ ∈ Icc 0 (xMax y₁) := hsub₁ ⟨hζ.1, hζ.2.trans hξ.2⟩
    have hζ2 : ζ ∈ Icc 0 (xMax y₂) := hsub₂ ⟨hζ.1, hζ.2.trans hξ.2⟩
    have hpt : vdpFlow (tTop y₁ ζ) ![0, y₁] = vdpFlow (tTop y₂ ζ) ![0, y₂] := by
      ext i; fin_cases i
      · exact (tTop_spec hy₁ hζ1).2.trans (tTop_spec hy₂p hζ2).2.symm
      · change yTop y₁ ζ = yTop y₂ ζ; linarith
    have heq := half_orbits_disjoint hy₁ hy₂p
      ⟨(tTop_spec hy₁ hζ1).1.1, (tTop_spec hy₁ hζ1).1.2.trans (turnTime_spec hy₁).2.1.le⟩
      ⟨(tTop_spec hy₂p hζ2).1.1, (tTop_spec hy₂p hζ2).1.2.trans (turnTime_spec hy₂p).2.1.le⟩
      hpt
    exact hy₂.ne heq.1
  -- Second, (yTop y₂ - yTop y₁)' ≥ 0 on (0, m)!
  have hmono : MonotoneOn (fun ξ => yTop y₂ ξ - yTop y₁ ξ) (Icc 0 m) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 m) hdiff_cont
      (fun ξ hξ => ?_) (fun ξ hξ => ?_)
    · rw [interior_Icc] at hξ
      exact ((hasDerivAt_yTop hy₂p ⟨hξ.1, lt_of_lt_of_le hξ.2 (min_le_right _ _)⟩).fun_sub
        (hasDerivAt_yTop hy₁ ⟨hξ.1,
          lt_of_lt_of_le hξ.2 (min_le_left _ _)⟩)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hξ
      have hξ1 : ξ ∈ Ioo 0 (xMax y₁) := ⟨hξ.1, lt_of_lt_of_le hξ.2 (min_le_left _ _)⟩
      have hξ2 : ξ ∈ Ioo 0 (xMax y₂) := ⟨hξ.1, lt_of_lt_of_le hξ.2 (min_le_right _ _)⟩
      rw [((hasDerivAt_yTop hy₂p hξ2).fun_sub (hasDerivAt_yTop hy₁ hξ1)).deriv]
      have d1 : 0 < yTop y₁ ξ - vdpF ξ := sub_pos.mpr (yTop_gt_vdpF hy₁ ⟨hξ1.1.le, hξ1.2⟩)
      have d2 : 0 < yTop y₂ ξ - vdpF ξ := sub_pos.mpr (yTop_gt_vdpF hy₂p ⟨hξ2.1.le, hξ2.2⟩)
      have hgap : 0 < yTop y₂ ξ - yTop y₁ ξ :=
        sub_pos.mpr (hstrict ξ (Ioo_subset_Icc_self hξ))
      have hval : -ξ / (yTop y₂ ξ - vdpF ξ) - -ξ / (yTop y₁ ξ - vdpF ξ) =
          ξ * (yTop y₂ ξ - yTop y₁ ξ) / ((yTop y₂ ξ - vdpF ξ) * (yTop y₁ ξ - vdpF ξ)) := by
        field_simp [d1.ne', d2.ne']; ring
      rw [hval]
      exact div_nonneg (mul_nonneg hξ.1.le hgap.le) (mul_pos d2 d1).le
  intro ξ hξ
  have h := hmono ⟨le_rfl, hm.le⟩ hξ hξ.1
  simpa only [yTop_zero hy₁, yTop_zero hy₂p] using h

lemma xMax_strictMono : StrictMonoOn xMax (Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hle
  have hmin : min (xMax y₁) (xMax y₂) = xMax y₂ := min_eq_right (not_lt.mp hle)
  have hgap := yTop_sub_ge hy₁ hlt (xMax y₂) ⟨(xMax_pos hy₂).le, by rw [hmin]⟩
  rw [yTop_xMax hy₂] at hgap
  have h1ge : vdpF (xMax y₂) ≤ yTop y₁ (xMax y₂) := by
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt'
    · rw [heq, yTop_xMax hy₁]
    · exact (yTop_gt_vdpF hy₁ ⟨(xMax_pos hy₂).le, hlt'⟩).le
  linarith

lemma yBot_strictAnti {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : y₁ < y₂) :
    ∀ ξ ∈ Icc 0 (xMax y₁), yBot y₂ ξ < yBot y₁ ξ := by
  have hy₂p : 0 < y₂ := lt_trans hy₁ hy₂
  have hxm : xMax y₁ < xMax y₂ := xMax_strictMono hy₁ hy₂p hy₂
  have hsub : Icc 0 (xMax y₁) ⊆ Icc 0 (xMax y₂) := Icc_subset_Icc_right hxm.le
  have hcont : ContinuousOn (fun ξ => yBot y₁ ξ - yBot y₂ ξ) (Icc 0 (xMax y₁)) :=
    (continuousOn_yBot hy₁).sub ((continuousOn_yBot hy₂p).mono hsub)
  have hend : 0 < yBot y₁ (xMax y₁) - yBot y₂ (xMax y₁) := by
    rw [yBot_xMax hy₁]
    linarith [yBot_lt_vdpF hy₂p ⟨(xMax_pos hy₁).le, hxm⟩]
  intro ξ hξ
  by_contra hle
  rcases intermediate_value_Icc hξ.2 (hcont.mono (Icc_subset_Icc_left hξ.1))
    ⟨by linarith, hend.le⟩ with ⟨ζ, hζ, hζ0⟩
  have hζ1 : ζ ∈ Icc 0 (xMax y₁) := ⟨hξ.1.trans hζ.1, hζ.2⟩
  have hζ2 : ζ ∈ Icc 0 (xMax y₂) := hsub hζ1
  have hpt : vdpFlow (tBot y₁ ζ) ![0, y₁] = vdpFlow (tBot y₂ ζ) ![0, y₂] := by
    ext i; fin_cases i
    · exact (tBot_spec hy₁ hζ1).2.trans (tBot_spec hy₂p hζ2).2.symm
    · change yBot y₁ ζ = yBot y₂ ζ; linarith
  have heq := half_orbits_disjoint hy₁ hy₂p
    ⟨(turnTime_spec hy₁).1.le.trans (tBot_spec hy₁ hζ1).1.1, (tBot_spec hy₁ hζ1).1.2⟩
    ⟨(turnTime_spec hy₂p).1.le.trans (tBot_spec hy₂p hζ2).1.1, (tBot_spec hy₂p hζ2).1.2⟩
    hpt
  exact hy₂.ne heq.1

lemma halfMap_strictMono : StrictMonoOn halfMap (Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have h := yBot_strictAnti hy₁ hlt 0 ⟨le_rfl, (xMax_pos hy₁).le⟩
  rw [yBot_zero hy₁, yBot_zero hy₂] at h
  linarith

/-- For every `y > 0`, `0 < deriv halfMap y` (by monotonicity + invertibility of `D_p vdpFlow`). -/
lemma deriv_halfMap_pos {y : ℝ} (hy : 0 < y) : 0 < deriv halfMap y := by
  have hd_ge : 0 ≤ deriv halfMap y := by
    have hda : DifferentiableAt ℝ halfMap y :=
      (contDiffOn_halfMap.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by simp)
    have hslope : Tendsto (fun z => (z - y)⁻¹ * (halfMap z - halfMap y))
        (nhdsWithin y (Ioi y)) (nhds (deriv halfMap y)) := by
      have h := hasDerivAt_iff_tendsto_slope.mp hda.hasDerivAt
      exact (h.mono_left (nhdsWithin_mono y fun z (hz : y < z) => ne_of_gt hz)).congr
        fun _ => by simp [slope_def_field, div_eq_inv_mul]
    refine ge_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : y < z)
    exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hz.le))
      (sub_nonneg.mpr (halfMap_strictMono hy (lt_trans hy hz) hz).le)
  refine lt_of_le_of_ne hd_ge fun hzero => ?_
  let T : ℝ := halfTime y
  have hT : 0 < T := halfTime_pos hy
  let p₀ : Fin 2 → ℝ := ![0, y]
  let Dp : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := fderiv ℝ (fun p => vdpFlow T p) p₀
  -- 1. Dp (vdp p₀) = vdp (vdpFlow T p₀) = ![-halfMap y, 0]
  have hDp_v : Dp (vdp p₀) = vdp (vdpFlow T p₀) := by
    have hfd_p : HasFDerivAt (fun p => vdpFlow T p) Dp p₀ :=
      (((contDiffAt_vdpFlow hT.le p₀).comp p₀
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt
    have hd_fl0 : HasDerivAt (fun s => vdpFlow s p₀) (vdp p₀) 0 := by
      simpa only [vdpFlow_zero] using
        hasDerivAt_vdpFlow p₀ (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _)))
    have hfd_p0 : HasFDerivAt (fun p => vdpFlow T p) Dp (vdpFlow 0 p₀) := by
      simpa only [vdpFlow_zero] using hfd_p
    have hd_lhs : HasDerivAt (fun s => vdpFlow T (vdpFlow s p₀)) (Dp (vdp p₀)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun s => vdpFlow s p₀) 0 hfd_p0 hd_fl0
    have hd_rhs : HasDerivAt (fun s => vdpFlow (s + T) p₀) (vdp (vdpFlow T p₀)) 0 := by
      have hTgt : -localStep ‖p₀‖ < (0 : ℝ) + T := by
        rw [zero_add]; exact lt_trans (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) hT
      have hadd0 : HasDerivAt (fun s : ℝ => s + T) 1 0 := (hasDerivAt_id' 0).add_const T
      simpa [Function.comp_def] using
        HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => s + T)
          0 (hasDerivAt_vdpFlow p₀ hTgt).hasFDerivAt hadd0
    have hev : (fun s => vdpFlow T (vdpFlow s p₀)) =ᶠ[nhds (0 : ℝ)]
        (fun s => vdpFlow (s + T) p₀) := by
      have hδp : 0 < localStep ‖p₀‖ := localStep_pos _ (norm_nonneg _)
      have hc : ContinuousAt (fun s => T + localStep ‖vdpFlow s p₀‖) 0 :=
        continuousAt_const.add (continuous_localStep_norm.continuousAt.comp
          (hasDerivAt_vdpFlow p₀ (neg_lt_zero.mpr hδp)).continuousAt)
      have hpos2 : (0 : ℝ) < T + localStep ‖vdpFlow 0 p₀‖ := by
        linarith [localStep_pos ‖vdpFlow 0 p₀‖ (norm_nonneg _)]
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδp hT),
        hc.eventually (Ioi_mem_nhds hpos2)] with s hs hcs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hs
      have h1 : -localStep ‖p₀‖ < s := by linarith [hs.1, min_le_left (localStep ‖p₀‖) T]
      have h2 : -localStep ‖vdpFlow s p₀‖ < T := by
        linarith [show 0 < T + localStep ‖vdpFlow s p₀‖ from hcs]
      have h3 : -localStep ‖p₀‖ < T + s := by linarith [hs.1, min_le_right (localStep ‖p₀‖) T]
      rw [add_comm s T, vdpFlow_add p₀ h1 h2 h3]
    exact hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev)
  have hDp_e0_1 : (Dp ![1, 0]) 1 = 0 := by
    have hvp : vdp p₀ = y • (![1, 0] : Fin 2 → ℝ) := by
      ext i; fin_cases i <;> simp [vdp, p₀]
    have hmap := congrArg (fun q : Fin 2 → ℝ => q 1) hDp_v
    rw [hvp, map_smul, Pi.smul_apply, smul_eq_mul, vdpFlow_halfTime hy] at hmap
    have hrhs : vdp ![0, -halfMap y] 1 = 0 := by simp [vdp]
    rw [hrhs] at hmap
    exact (mul_eq_zero.mp hmap).resolve_left hy.ne'
  -- 2. Differentiating z ↦ vdpFlow (halfTime z) ![0, z] 1 = -halfMap z at z = y gives (Dp ![0, 1])
  -- 1 = 0!
  have hDp_e1_1 : (Dp ![0, 1]) 1 = 0 := by
    let F2 : ℝ × (Fin 2 → ℝ) → Fin 2 → ℝ := fun tp => vdpFlow tp.1 tp.2
    have hF2_d : DifferentiableAt ℝ F2 (T, p₀) :=
      (contDiffAt_vdpFlow hT.le p₀).differentiableAt (by simp)
    have hτ_d : HasDerivAt halfTime (deriv halfTime y) y :=
      ((contDiffOn_halfTime.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by
        simp)).hasDerivAt
    have hp_d : HasDerivAt (fun z : ℝ => (![0, z] : Fin 2 → ℝ)) ![0, 1] y := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · simpa using hasDerivAt_const y (0 : ℝ)
      · simpa using hasDerivAt_id' y
    have harg_d : HasDerivAt (fun z : ℝ => (halfTime z, (![0, z] : Fin 2 → ℝ)))
        (deriv halfTime y, ![0, 1]) y := hτ_d.prodMk hp_d
    have hcomp_d : HasDerivAt (fun z => F2 (halfTime z, ![0, z]))
        (fderiv ℝ F2 (T, p₀) (deriv halfTime y, ![0, 1])) y :=
      by simpa [Function.comp_def] using hF2_d.hasFDerivAt.comp_hasDerivAt y harg_d
    have hsplit : fderiv ℝ F2 (T, p₀) (deriv halfTime y, ![0, 1]) =
        deriv halfTime y • vdp (vdpFlow T p₀) + Dp ![0, 1] := by
      have hpair : (deriv halfTime y, (![0, 1] : Fin 2 → ℝ)) =
          deriv halfTime y • ((1 : ℝ), (0 : Fin 2 → ℝ)) + (0, ![0, 1]) := by
        ext <;> simp
      have ht_part : fderiv ℝ F2 (T, p₀) (1, 0) = vdp (vdpFlow T p₀) := by
        have h1 : HasDerivAt (fun t => F2 (t, p₀)) (fderiv ℝ F2 (T, p₀) (1, 0)) T :=
          by simpa [Function.comp_def] using
            hF2_d.hasFDerivAt.comp_hasDerivAt T
              ((hasDerivAt_id' T).prodMk (hasDerivAt_const T p₀))
        exact h1.unique (hasDerivAt_vdpFlow p₀
          (lt_trans (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) hT))
      have hp_part : fderiv ℝ F2 (T, p₀) (0, ![0, 1]) = Dp ![0, 1] := by
        have h1 : HasFDerivAt (fun p => F2 (T, p))
            ((fderiv ℝ F2 (T, p₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ))) p₀ :=
          hF2_d.hasFDerivAt.comp p₀ ((hasFDerivAt_const T p₀).prodMk (hasFDerivAt_id p₀))
        change (fderiv ℝ F2 (T, p₀)) (0, ![0, 1]) = fderiv ℝ (fun p => F2 (T, p)) p₀ ![0, 1]
        rw [h1.fderiv]; rfl
      rw [hpair, map_add, map_smul, ht_part, hp_part]
    have h1_d : HasDerivAt (fun z => vdpFlow (halfTime z) ![0, z] 1)
        ((fderiv ℝ F2 (T, p₀) (deriv halfTime y, ![0, 1])) 1) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 =>
        ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt
        y hcomp_d
    have hH_d : HasDerivAt (fun z => -halfMap z) (-deriv halfMap y) y :=
      (((contDiffOn_halfMap.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt
        (by simp)).hasDerivAt).neg
    have hev : (fun z => vdpFlow (halfTime z) ![0, z] 1) =ᶠ[nhds y] (fun z => -halfMap z) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
      rw [vdpFlow_halfTime hz]; rfl
    have heq := h1_d.unique (hH_d.congr_of_eventuallyEq hev)
    rw [hsplit, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vdpFlow_halfTime hy] at heq
    have hv1 : vdp ![0, -halfMap y] 1 = 0 := by simp [vdp]
    rw [hv1, mul_zero, zero_add, ← hzero, neg_zero] at heq
    exact heq
  -- Contradicts surjectivity of Dp onto ![0, 1]!
  rcases (fderiv_vdpFlow_bijective hT.le p₀).2 ![0, 1] with ⟨u, hu⟩
  have hdecomp : u = u 0 • (![1, 0] : Fin 2 → ℝ) + u 1 • (![0, 1] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> simp
  have h1 := congrArg (fun q : Fin 2 → ℝ => q 1) hu
  rw [hdecomp, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      hDp_e0_1, hDp_e1_1] at h1
  simp at h1

/-! ### Liénard energy difference `energyDelta y = ((halfMap y)^2 - y^2) / 2` -/

noncomputable def energyDelta (y : ℝ) : ℝ := ((halfMap y) ^ 2 - y ^ 2) / 2

lemma energyDelta_integral {y : ℝ} (hy : 0 < y) :
    energyDelta y = ∫ t in (0 : ℝ)..(halfTime y),
      (vdpFlow t ![0, y] 0) ^ 2 * (1 - (vdpFlow t ![0, y] 0) ^ 2) := by
  let p : Fin 2 → ℝ := ![0, y]
  let E : ℝ → ℝ := fun t => ((vdpFlow t p 0) ^ 2 + (vdpFlow t p 1) ^ 2) / 2
  have hT : 0 < halfTime y := halfTime_pos hy
  have hEd : ∀ t ∈ Set.uIcc 0 (halfTime y),
      HasDerivAt E ((vdpFlow t p 0) ^ 2 * (1 - (vdpFlow t p 0) ^ 2)) t := by
    intro t ht
    rw [uIcc_of_le hT.le] at ht
    have hx := hasDerivAt_flow_x p ht.1
    have hy' := hasDerivAt_flow_y p ht.1
    have hsqx : HasDerivAt (fun s => (vdpFlow s p 0) ^ 2)
        (2 * vdpFlow t p 0 * (vdpFlow t p 1 - vdpF (vdpFlow t p 0))) t := by
      simpa only [sq] using (hx.fun_mul hx).congr_deriv (by ring)
    have hsqy : HasDerivAt (fun s => (vdpFlow s p 1) ^ 2)
        (2 * vdpFlow t p 1 * (-vdpFlow t p 0)) t := by
      simpa only [sq] using (hy'.fun_mul hy').congr_deriv (by ring)
    exact ((hsqx.fun_add hsqy).div_const 2).congr_deriv (by unfold vdpF; ring)
  have hint : IntervalIntegrable
      (fun t => (vdpFlow t p 0) ^ 2 * (1 - (vdpFlow t p 0) ^ 2)) volume 0 (halfTime y) := by
    have hcx : ContinuousOn (fun t => vdpFlow t p 0) (Icc 0 (halfTime y)) :=
      ((continuous_apply 0).comp_continuousOn (continuousOn_flow_Ici p)).mono fun _ h => h.1
    exact ((hcx.pow 2).mul (continuousOn_const.sub (hcx.pow 2))).intervalIntegrable_of_Icc (μ :=
      volume) hT.le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hEd hint]
  simp only [E, vdpFlow_halfTime hy, vdpFlow_zero, p, energyDelta,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- If `xMax y ≤ 1`, then `energyDelta y > 0`. -/
lemma energyDelta_pos_of_xMax_le_one {y : ℝ} (hy : 0 < y) (hxm : xMax y ≤ 1) :
    0 < energyDelta y := by
  rw [energyDelta_integral hy]
  have hts := turnTime_spec hy
  have hT : 0 < halfTime y := halfTime_pos hy
  let f : ℝ → ℝ := fun t => (vdpFlow t ![0, y] 0) ^ 2 * (1 - (vdpFlow t ![0, y] 0) ^ 2)
  have hf_cont : ContinuousOn f (Icc 0 (halfTime y)) := by
    have hcx : ContinuousOn (fun t => vdpFlow t ![0, y] 0) (Icc 0 (halfTime y)) :=
      ((continuous_apply 0).comp_continuousOn (continuousOn_flow_Ici _)).mono fun _ h => h.1
    exact (hcx.pow 2).mul (continuousOn_const.sub (hcx.pow 2))
  have hx_le : ∀ t ∈ Icc 0 (halfTime y), vdpFlow t ![0, y] 0 ≤ xMax y := by
    intro t ht
    by_cases htt : t ≤ turnTime y
    · exact (half_x_strictMono hy).monotoneOn ⟨ht.1, htt⟩ ⟨hts.1.le, le_rfl⟩ htt
    · exact (half_x_strictAnti hy).antitoneOn ⟨le_rfl, hts.2.1.le⟩
        ⟨le_of_not_ge htt, ht.2⟩ (le_of_not_ge htt)
  have hf_nn : ∀ t ∈ Icc 0 (halfTime y), 0 ≤ f t := by
    intro t ht
    have hle1 : vdpFlow t ![0, y] 0 ≤ 1 := (hx_le t ht).trans hxm
    have hge0 : 0 ≤ vdpFlow t ![0, y] 0 := by
      rcases eq_or_lt_of_le ht.1 with rfl | hp
      · simp [vdpFlow_zero]
      · rcases eq_or_lt_of_le ht.2 with heq | hlt
        · rw [heq, vdpFlow_halfTime hy]; simp
        · exact (hts.2.2.2.1 t ⟨hp, hlt⟩).le
    exact mul_nonneg (sq_nonneg _) (by nlinarith)
  let t₀ : ℝ := turnTime y / 2
  have ht₀ : t₀ ∈ Icc 0 (halfTime y) := ⟨by
    dsimp [t₀]; linarith [hts.1], by dsimp [t₀]; linarith [hts.1, hts.2.1]⟩
  have hxt₀_pos : 0 < vdpFlow t₀ ![0, y] 0 :=
    hts.2.2.2.1 t₀ ⟨half_pos hts.1, lt_trans (half_lt_self hts.1) hts.2.1⟩
  have hxt₀_lt : vdpFlow t₀ ![0, y] 0 < 1 :=
    lt_of_lt_of_le (half_x_strictMono hy ⟨ht₀.1, (half_lt_self hts.1).le⟩
      ⟨hts.1.le, le_rfl⟩ (half_lt_self hts.1)) hxm
  have hft₀ : 0 < f t₀ := mul_pos (sq_pos_of_pos hxt₀_pos) (by nlinarith)
  exact intervalIntegral.integral_pos hT hf_cont (fun t ht => hf_nn t ⟨ht.1.le, ht.2⟩)
    ⟨t₀, ht₀, hft₀⟩

/-- Barrier proof that `xMax (1 / 20) < 1`, hence `energyDelta (1 / 20) > 0`. -/
lemma xMax_small_lt_one : xMax (1 / 20) < 1 := by
  have hy : (0 : ℝ) < 1 / 20 := by norm_num
  let p : Fin 2 → ℝ := ![0, 1 / 20]
  have hts := turnTime_spec hy
  -- Show φ(t) = y(t) + 2 x(t)^2 - 1/20 ≤ 0 for all t ∈ [0, turnTime (1/20)]
  let φ : ℝ → ℝ := fun t => vdpFlow t p 1 + 2 * (vdpFlow t p 0) ^ 2 - 1 / 20
  have hφ_le : ∀ t ∈ Icc 0 (turnTime (1 / 20)), φ t ≤ 0 := by
    intro t ht
    by_contra hgt
    have hgt' : 0 < φ t := lt_of_not_ge hgt
    -- Choose ε > 0 small with φ t > ε * (t + 1); first hit of ψ(s) = φ(s) - ε s = ε/2 has ψ' ≥ 0!
    let ε : ℝ := φ t / (2 * (turnTime (1 / 20) + 1))
    have hε : 0 < ε := div_pos hgt' (by linarith [hts.1])
    let bad : Set ℝ := {s ∈ Icc 0 t | ε * (s + 1) ≤ φ s}
    have hφ_cont : ContinuousOn φ (Icc 0 t) :=
      ((((continuous_apply 1).comp_continuousOn (continuousOn_flow_Ici p)).add
        (continuousOn_const.mul
          (((continuous_apply 0).comp_continuousOn (continuousOn_flow_Ici p)).pow 2))).sub
        continuousOn_const).mono fun _ hs => hs.1
    have hbad_cl : IsClosed bad := by
      have heq : bad = Icc 0 t ∩ (fun s => φ s - ε * (s + 1)) ⁻¹' Ici 0 := by
        ext s; simp only [bad, Set.mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici, sub_nonneg]
      rw [heq]
      exact (hφ_cont.sub (continuousOn_const.mul
        (continuousOn_id.add continuousOn_const))).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have hbad_ne : bad.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, by
      have h1 : t + 1 ≤ turnTime (1 / 20) + 1 := by linarith [ht.2]
      have h2 : ε * (t + 1) ≤ φ t / 2 := by
        dsimp [ε]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith [hts.1]) (by norm_num)]
        nlinarith
      linarith⟩
    let s₀ : ℝ := sInf bad
    have hs₀m : s₀ ∈ bad := hbad_cl.csInf_mem hbad_ne ⟨0, fun _ h => h.1.1⟩
    have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀m.1.1 fun h0 => by
      have hm := hs₀m.2
      have hφ0 : φ 0 = 0 := by simp [φ, vdpFlow_zero, p]
      rw [← h0, hφ0, zero_add, mul_one] at hm; linarith
    have hφs₀ : φ s₀ = ε * (s₀ + 1) := by
      refine le_antisymm ?_ hs₀m.2
      have hc : ContinuousWithinAt (fun s => φ s - ε * (s + 1)) (Iio s₀) s₀ :=
        ((hφ_cont.sub (continuousOn_const.mul
          (continuousOn_id.add continuousOn_const))) s₀ hs₀m.1).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Ioo_mem_nhdsLT hs₀_pos) fun u hu => ⟨hu.1.le,
            hu.2.le.trans hs₀m.1.2⟩)
      have hle0 : φ s₀ - ε * (s₀ + 1) ≤ 0 :=
        le_of_tendsto (hx := nhdsLT_neBot s₀) hc
          (Filter.mem_of_superset (Ioo_mem_nhdsLT hs₀_pos) fun u hu => by
            have hnb : u ∉ bad := fun hub => not_lt_of_ge (csInf_le ⟨0, fun _ h => h.1.1⟩ hub) hu.2
            have hlt : φ u < ε * (u + 1) := lt_of_not_ge fun hge =>
              hnb ⟨⟨hu.1.le, hu.2.le.trans hs₀m.1.2⟩, hge⟩
            show φ u - ε * (u + 1) ≤ 0; linarith)
      linarith
    -- Check the derivative of φ(s) - ε*(s+1) at s₀: on (0, s₀) it was < 0, at s₀ it equals 0, so ≥
    -- 0!
    -- Choose instead small enough η: actually verify φ'(s₀) - ε < 0 directly!
    have hxd := hasDerivAt_flow_x p hs₀m.1.1
    have hyd := hasDerivAt_flow_y p hs₀m.1.1
    have hsqd : HasDerivAt (fun s => (vdpFlow s p 0) ^ 2)
        (2 * vdpFlow s₀ p 0 * (vdpFlow s₀ p 1 - vdpF (vdpFlow s₀ p 0))) s₀ := by
      simpa only [sq] using (hxd.fun_mul hxd).congr_deriv (by ring)
    have hφd : HasDerivAt (fun s => φ s - ε * (s + 1))
        (-vdpFlow s₀ p 0 + 4 * vdpFlow s₀ p 0 * (vdpFlow s₀ p 1 - vdpF (vdpFlow s₀ p 0)) - ε) s₀ :=
      (((hyd.fun_add (hsqd.const_mul 2)).sub_const (1 / 20)).fun_sub
        (by simpa using ((hasDerivAt_id s₀).add_const 1).const_mul ε)).congr_deriv (by ring)
    -- Derivative ≥ 0 from left quotient
    have hd_ge : 0 ≤ -vdpFlow s₀ p 0 +
        4 * vdpFlow s₀ p 0 * (vdpFlow s₀ p 1 - vdpF (vdpFlow s₀ p 0)) - ε := by
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hφd).mono_left
        (nhdsWithin_mono s₀ fun u (hu : u < s₀) => ne_of_lt hu)
      refine ge_of_tendsto (hx := nhdsLT_neBot s₀) hsl ?_
      filter_upwards [Ioo_mem_nhdsLT hs₀_pos] with u hu
      rw [slope_def_field, hφs₀, sub_self, sub_zero]
      have hnb : u ∉ bad := fun hub => not_lt_of_ge (csInf_le ⟨0, fun _ h => h.1.1⟩ hub) hu.2
      have hlt : φ u < ε * (u + 1) := lt_of_not_ge fun hge =>
        hnb ⟨⟨hu.1.le, hu.2.le.trans hs₀m.1.2⟩, hge⟩
      exact div_nonneg_of_nonpos (by linarith) (by linarith [hu.2])
    -- Wait: make ε smaller so 4 * x * ε * (s₀ + 1) < ε (true whenever 4 * x * (s₀ + 1) ≤ 1/2, or
    -- better:
    -- use integrating factor exp(-4 x)? Even simpler: replace ε*(s+1) by ε*exp(5*s)!!)
    -- Check: with y = 1/20 - 2*x^2 + δ (δ = φ s₀ > 0):
    -- φ'(s₀) = x*(-4/5 + 4x - 8x^2 - 4x^3) + 4*x*δ ≤ 4*x*δ!
    -- Below we bound x ≤ 1/2? Even without x ≤ 1/2: 4x - 4x^3 ≤ 2 for x ≥ 0, use exp(M * s)!
    let _ := hd_ge
    -- Direct cleaner argument with exp(K * s) where K = 4 * xMax(1/20) + 1:
    have hK_arg : False := by
      let K : ℝ := 4 * xMax (1 / 20) + 1
      have hK : 0 < K := by dsimp [K]; linarith [xMax_pos hy]
      let η : ℝ := φ t / (2 * Real.exp (K * t))
      have hη : 0 < η := div_pos hgt' (by positivity)
      let bad2 : Set ℝ := {s ∈ Icc 0 t | η * Real.exp (K * s) ≤ φ s}
      have hbad2_cl : IsClosed bad2 := by
        have heq : bad2 = Icc 0 t ∩ (fun s => φ s - η * Real.exp (K * s)) ⁻¹' Ici 0 := by
          ext s
          simp only [bad2, Set.mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici, sub_nonneg]
        rw [heq]
        exact (hφ_cont.sub (continuousOn_const.mul
          (Real.continuous_exp.comp (continuous_const.mul
            continuous_id)).continuousOn)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      have hbad2_ne : bad2.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, by
        have : η * Real.exp (K * t) = φ t / 2 := by
          dsimp [η]; field_simp [(Real.exp_pos (K * t)).ne']
        linarith⟩
      let r₀ : ℝ := sInf bad2
      have hr₀m : r₀ ∈ bad2 := hbad2_cl.csInf_mem hbad2_ne ⟨0, fun _ h => h.1.1⟩
      have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀m.1.1 fun h0 => by
        have hm := hr₀m.2
        have hφ0 : φ 0 = 0 := by simp [φ, vdpFlow_zero, p]
        rw [← h0, hφ0, mul_zero, Real.exp_zero, mul_one] at hm; linarith
      let δ₀ : ℝ := η * Real.exp (K * r₀)
      have hδ₀ : 0 < δ₀ := mul_pos hη (Real.exp_pos _)
      have hφr₀ : φ r₀ = δ₀ := by
        refine le_antisymm ?_ hr₀m.2
        have hc : ContinuousWithinAt (fun s => φ s - η * Real.exp (K * s)) (Iio r₀) r₀ :=
          ((hφ_cont.sub (continuousOn_const.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn))
            r₀ hr₀m.1).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset (Ioo_mem_nhdsLT hr₀_pos)
              fun u hu => ⟨hu.1.le, hu.2.le.trans hr₀m.1.2⟩)
        have hle0 : φ r₀ - η * Real.exp (K * r₀) ≤ 0 :=
          le_of_tendsto (hx := nhdsLT_neBot r₀) hc
            (Filter.mem_of_superset (Ioo_mem_nhdsLT hr₀_pos) fun u hu => by
              have hlt : φ u < η * Real.exp (K * u) := lt_of_not_ge fun hge =>
                not_lt_of_ge (csInf_le (s := bad2) ⟨0, fun _ h => h.1.1⟩
                  ⟨⟨hu.1.le, hu.2.le.trans hr₀m.1.2⟩, hge⟩) hu.2
              show φ u - η * Real.exp (K * u) ≤ 0; linarith)
        dsimp [δ₀]; linarith
      have hxrd := hasDerivAt_flow_x p hr₀m.1.1
      have hyrd := hasDerivAt_flow_y p hr₀m.1.1
      have hsqrd : HasDerivAt (fun s => (vdpFlow s p 0) ^ 2)
          (2 * vdpFlow r₀ p 0 * (vdpFlow r₀ p 1 - vdpF (vdpFlow r₀ p 0))) r₀ := by
        simpa only [sq] using (hxrd.fun_mul hxrd).congr_deriv (by ring)
      have hexpd : HasDerivAt (fun s => η * Real.exp (K * s)) (K * δ₀) r₀ := by
        have h1 : HasDerivAt (fun s => K * s) K r₀ := by simpa using (hasDerivAt_id r₀).const_mul K
        exact (h1.exp.const_mul η).congr_deriv (by dsimp [δ₀]; ring)
      have hψd : HasDerivAt (fun s => φ s - η * Real.exp (K * s))
          (-vdpFlow r₀ p 0 + 4 * vdpFlow r₀ p 0 * (vdpFlow r₀ p 1 - vdpF (vdpFlow r₀ p 0)) -
            K * δ₀) r₀ :=
        (((hyrd.fun_add (hsqrd.const_mul 2)).sub_const (1 / 20)).fun_sub hexpd).congr_deriv (by
          ring)
      have hd_ge2 : 0 ≤ -vdpFlow r₀ p 0 +
          4 * vdpFlow r₀ p 0 * (vdpFlow r₀ p 1 - vdpF (vdpFlow r₀ p 0)) - K * δ₀ := by
        have hsl := (hasDerivAt_iff_tendsto_slope.mp hψd).mono_left
          (nhdsWithin_mono r₀ fun u (hu : u < r₀) => ne_of_lt hu)
        refine ge_of_tendsto (hx := nhdsLT_neBot r₀) hsl ?_
        filter_upwards [Ioo_mem_nhdsLT hr₀_pos] with u hu
        rw [slope_def_field, hφr₀]; dsimp [δ₀]; rw [sub_self, sub_zero]
        have hlt : φ u < η * Real.exp (K * u) := lt_of_not_ge fun hge =>
          not_lt_of_ge (csInf_le (s := bad2) ⟨0, fun _ h => h.1.1⟩
            ⟨⟨hu.1.le, hu.2.le.trans hr₀m.1.2⟩, hge⟩) hu.2
        exact div_nonneg_of_nonpos (by linarith) (by linarith [hu.2])
      set xr := vdpFlow r₀ p 0
      have hxr_pos : 0 < xr := hts.2.2.2.1 r₀ ⟨hr₀_pos,
        lt_of_le_of_lt (hr₀m.1.2.trans ht.2) hts.2.1⟩
      have hxr_le : xr ≤ xMax (1 / 20) :=
        (half_x_strictMono hy).monotoneOn ⟨hr₀m.1.1, hr₀m.1.2.trans ht.2⟩ ⟨hts.1.le, le_rfl⟩
          (hr₀m.1.2.trans ht.2)
      have hyr : vdpFlow r₀ p 1 = 1 / 20 - 2 * xr ^ 2 + δ₀ := by
        dsimp [φ] at hφr₀; linarith
      have hident : -xr + 4 * xr * (vdpFlow r₀ p 1 - vdpF xr) - K * δ₀ =
          xr * (-8 * (xr - 1 / 4) ^ 2 - 3 / 10 - 4 * xr ^ 3) -
            (4 * (xMax (1 / 20) - xr) + 1) * δ₀ := by
        rw [hyr]; dsimp [vdpF, K]; ring
      rw [hident] at hd_ge2
      have hterm1 : xr * (-8 * (xr - 1 / 4) ^ 2 - 3 / 10 - 4 * xr ^ 3) < 0 :=
        mul_neg_of_pos_of_neg hxr_pos (by nlinarith [sq_nonneg (xr - 1 / 4), pow_pos hxr_pos 3])
      have hterm2 : 0 < (4 * (xMax (1 / 20) - xr) + 1) * δ₀ :=
        mul_pos (by linarith) hδ₀
      linarith
    exact hK_arg
  have hturn := hφ_le (turnTime (1 / 20)) ⟨hts.1.le, le_rfl⟩
  dsimp [φ, p] at hturn
  rw [hts.2.2.1] at hturn
  unfold vdpF at hturn
  have hxpos : 0 < xMax (1 / 20) := xMax_pos hy
  by_contra hge
  have hx1 : 1 ≤ xMax (1 / 20) := not_lt.mp hge
  have hfl1 : vdpFlow (turnTime (1 / 20)) p 0 = xMax (1 / 20) := rfl
  rw [hfl1] at hturn
  have hcube : xMax (1 / 20) ≤ (xMax (1 / 20)) ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sq_nonneg (xMax (1 / 20)))]
  nlinarith [sq_nonneg (xMax (1 / 20) - 1)]

/-! ### Three-part Liénard decomposition of `energyDelta y` when `1 < xMax y` -/

noncomputable def lienardI1 (y : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..1, ξ ^ 2 * (1 - ξ ^ 2) / (yTop y ξ - vdpF ξ)

noncomputable def lienardI3 (y : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..1, ξ ^ 2 * (1 - ξ ^ 2) / (vdpF ξ - yBot y ξ)

/-- Inverse of `s ↦ y(s)` on `[tTop y 1, tBot y 1]` (where `x(s) ≥ 1`, so `y'(s) ≤ -1 < 0`),
giving the `x`-coordinate `xMid y u ≥ 1` at ordinate `u ∈ [yBot y 1, yTop y 1]`. -/
lemma exists_tMid {y u : ℝ} (hy : 0 < y) (hxm : 1 < xMax y)
    (hu : u ∈ Icc (yBot y 1) (yTop y 1)) :
    ∃ t ∈ Icc (tTop y 1) (tBot y 1), vdpFlow t ![0, y] 1 = u := by
  have h1 : (1 : ℝ) ∈ Icc 0 (xMax y) := ⟨zero_le_one, hxm.le⟩
  have hle : tTop y 1 ≤ tBot y 1 := (tTop_spec hy h1).1.2.trans (tBot_spec hy h1).1.1
  have hc : ContinuousOn (fun s => vdpFlow s ![0, y] 1) (Icc (tTop y 1) (tBot y 1)) :=
    ((continuous_apply 1).comp_continuousOn (continuousOn_flow_Ici _)).mono
      fun _ hs => (tTop_spec hy h1).1.1.trans hs.1
  exact intermediate_value_Icc' hle hc hu

noncomputable def tMid (y u : ℝ) : ℝ :=
  if h : 0 < y ∧ 1 < xMax y ∧ u ∈ Icc (yBot y 1) (yTop y 1) then
    (exists_tMid h.1 h.2.1 h.2.2).choose
  else 0

noncomputable def xMid (y u : ℝ) : ℝ := vdpFlow (tMid y u) ![0, y] 0

lemma tMid_spec {y u : ℝ} (hy : 0 < y) (hxm : 1 < xMax y)
    (hu : u ∈ Icc (yBot y 1) (yTop y 1)) :
    tMid y u ∈ Icc (tTop y 1) (tBot y 1) ∧ vdpFlow (tMid y u) ![0, y] 1 = u := by
  simp only [tMid, dif_pos (And.intro hy (And.intro hxm hu))]
  exact (exists_tMid hy hxm hu).choose_spec

lemma xMid_ge_one {y u : ℝ} (hy : 0 < y) (hxm : 1 < xMax y)
    (hu : u ∈ Icc (yBot y 1) (yTop y 1)) : 1 ≤ xMid y u := by
  have h1 : (1 : ℝ) ∈ Icc 0 (xMax y) := ⟨zero_le_one, hxm.le⟩
  have hsp := tMid_spec hy hxm hu
  by_cases htt : tMid y u ≤ turnTime y
  · have h := (half_x_strictMono hy).monotoneOn (tTop_spec hy h1).1
      ⟨(tTop_spec hy h1).1.1.trans hsp.1.1, htt⟩ hsp.1.1
    rwa [(tTop_spec hy h1).2] at h
  · have h := (half_x_strictAnti hy).antitoneOn
      ⟨le_of_not_ge htt, hsp.1.2.trans (tBot_spec hy h1).1.2⟩
      (tBot_spec hy h1).1 hsp.1.2
    rwa [(tBot_spec hy h1).2] at h

lemma continuousOn_xMid {y : ℝ} (hy : 0 < y) (hxm : 1 < xMax y) :
    ContinuousOn (xMid y) (Icc (yBot y 1) (yTop y 1)) := by
  have h1 : (1 : ℝ) ∈ Icc 0 (xMax y) := ⟨zero_le_one, hxm.le⟩
  have hta := (tTop_spec hy h1).1
  have htb := (tBot_spec hy h1).1
  have hle : tTop y 1 ≤ tBot y 1 := hta.2.trans htb.1
  have hneg := continuousOn_of_strictMono_inv (a := -tBot y 1) (b := -tTop y 1)
    (neg_le_neg hle) (f := fun s => vdpFlow (-s) ![0, y] 1) (g := fun u => -tMid y u)
    (((continuous_apply 1).comp_continuousOn (continuousOn_flow_Ici _)).comp
      continuousOn_neg fun s hs => by
        have hs2 : s ≤ -tTop y 1 := hs.2
        have h1 : 0 ≤ tTop y 1 := hta.1
        change 0 ≤ -s; linarith)
    (fun s hs r hr hsr => half_y_strictAnti hy
      ⟨by linarith [hr.2, hta.1], by linarith [hr.1, htb.2]⟩
      ⟨by linarith [hs.2, hta.1], by linarith [hs.1, htb.2]⟩ (neg_lt_neg hsr))
    (fun u hu => ⟨neg_le_neg (tMid_spec hy hxm hu).1.2, neg_le_neg (tMid_spec hy hxm hu).1.1⟩)
    (fun u hu => by simp [(tMid_spec hy hxm hu).2])
  have ht_cont : ContinuousOn (tMid y) (Icc (yBot y 1) (yTop y 1)) :=
    (ContinuousOn.neg hneg).congr fun _ _ => (neg_neg _).symm
  exact ((continuous_apply 0).comp_continuousOn (continuousOn_flow_Ici _)).comp ht_cont
    fun u hu => hta.1.trans (tMid_spec hy hxm hu).1.1

noncomputable def lienardI2 (y : ℝ) : ℝ :=
  -(∫ u in (yBot y 1)..(yTop y 1), vdpF (xMid y u))

lemma energyDelta_decomp {y : ℝ} (hy : 0 < y) (hxm : 1 < xMax y) :
    energyDelta y = lienardI1 y + lienardI2 y + lienardI3 y := by
  let p : Fin 2 → ℝ := ![0, y]
  let f : ℝ → ℝ := fun t => (vdpFlow t p 0) ^ 2 * (1 - (vdpFlow t p 0) ^ 2)
  have h1 : (1 : ℝ) ∈ Icc 0 (xMax y) := ⟨zero_le_one, hxm.le⟩
  have hta := tTop_spec hy h1
  have htb := tBot_spec hy h1
  have hts := turnTime_spec hy
  let tA := tTop y 1
  let tB := tBot y 1
  have htA_le_tB : tA ≤ tB := hta.1.2.trans htb.1.1
  have hf_int : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b := fun a b ha hab => by
    have hcx : ContinuousOn (fun t => vdpFlow t p 0) (Icc a b) :=
      ((continuous_apply 0).comp_continuousOn (continuousOn_flow_Ici p)).mono fun _ h =>
        ha.trans h.1
    exact ((hcx.pow 2).mul (continuousOn_const.sub (hcx.pow 2))).intervalIntegrable_of_Icc (μ :=
      volume) hab
  rw [energyDelta_integral hy]
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hf_int 0 tA le_rfl hta.1.1) (hf_int tA (halfTime y) hta.1.1 (htA_le_tB.trans htb.1.2))).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hf_int tA tB hta.1.1 htA_le_tB) (hf_int tB (halfTime y) (hta.1.1.trans htA_le_tB)
      htb.1.2)).symm
  change ∫ t in (0 : ℝ)..(halfTime y), f t = _
  rw [hsplit1, hsplit2, ← add_assoc]
  congr 1; congr 1
  · -- Part 1: ∫_0^{tA} f = lienardI1 y via ξ = x(t)
    let g1 : ℝ → ℝ := fun ξ => ξ ^ 2 * (1 - ξ ^ 2) / (yTop y ξ - vdpF ξ)
    have hg1_cont : ContinuousOn g1 (Icc 0 1) := by
      have hsub : Icc (0 : ℝ) 1 ⊆ Icc 0 (xMax y) := Icc_subset_Icc_right hxm.le
      refine (((continuousOn_id.pow 2).mul (continuousOn_const.sub (continuousOn_id.pow 2)))).div
        (((continuousOn_yTop hy).mono hsub).sub
          (((continuous_pow 3).sub continuous_id).continuousOn)) fun ξ hξ => ?_
      exact (sub_pos.mpr (yTop_gt_vdpF hy ⟨hξ.1, lt_of_le_of_lt hξ.2 hxm⟩)).ne'
    have hsub1 := intervalIntegral.integral_comp_mul_deriv'
      (f := fun t => vdpFlow t p 0)
      (f' := fun t => vdpFlow t p 1 - vdpF (vdpFlow t p 0))
      (g := g1) (a := 0) (b := tA)
      (fun t ht => hasDerivAt_flow_x p (by rw [uIcc_of_le hta.1.1] at ht; exact ht.1))
      ((((continuous_apply 1).comp_continuousOn (continuousOn_flow_Ici p)).sub
        (((continuous_pow 3).sub continuous_id).comp_continuousOn
          ((continuous_apply 0).comp_continuousOn (continuousOn_flow_Ici p)))).mono
        fun _ ht => by rw [uIcc_of_le hta.1.1] at ht; exact ht.1)
      (hg1_cont.mono fun ξ hξ => by
        rcases hξ with ⟨t, ht, rfl⟩
        rw [uIcc_of_le hta.1.1] at ht
        refine ⟨?_, by
          rw [← hta.2]; exact (half_x_strictMono hy).monotoneOn
            ⟨ht.1, ht.2.trans hta.1.2⟩ hta.1 ht.2⟩
        have h0 := (half_x_strictMono hy).monotoneOn
          ⟨le_rfl, hts.1.le⟩ ⟨ht.1, ht.2.trans hta.1.2⟩ ht.1
        simpa [vdpFlow_zero, p] using h0)
    have h0x : vdpFlow 0 p 0 = 0 := by simp [vdpFlow_zero, p]
    rw [h0x, hta.2] at hsub1
    dsimp [lienardI1]
    rw [← hsub1]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hta.1.1] at ht
    have ht_eq : tTop y (vdpFlow t p 0) = t := tTop_eq hy ⟨ht.1, ht.2.trans hta.1.2⟩ rfl
    have hyt : yTop y (vdpFlow t p 0) = vdpFlow t p 1 := by simp only [yTop, ht_eq]; rfl
    have hlt_t : t < turnTime y := lt_of_le_of_lt ht.2
      (lt_of_le_of_ne hta.1.2 fun heq => by
        have : vdpFlow (turnTime y) p 0 = xMax y := rfl
        rw [← heq, hta.2] at this; linarith)
    have hden : vdpFlow t p 1 - vdpF (vdpFlow t p 0) ≠ 0 :=
      (sub_pos.mpr (hts.2.2.2.2.1 t ⟨ht.1, hlt_t⟩)).ne'
    dsimp [g1, f]; rw [hyt, div_mul_cancel₀ _ hden]
  · -- Part 2: ∫_{tA}^{tB} f = -∫_{yBot y 1}^{yTop y 1} F(xMid y u) du via u = y(t)
    have hyB_lt_yA : yBot y 1 < yTop y 1 :=
      lt_trans (yBot_lt_vdpF hy ⟨zero_le_one, hxm⟩) (yTop_gt_vdpF hy ⟨zero_le_one, hxm⟩)
    let g2 : ℝ → ℝ := fun u => vdpF (xMid y u)
    have hg2_cont : ContinuousOn g2 (Icc (yBot y 1) (yTop y 1)) :=
      ((continuous_pow 3).sub continuous_id).comp_continuousOn (continuousOn_xMid hy hxm)
    have hsub2 := intervalIntegral.integral_comp_mul_deriv'
      (f := fun t => vdpFlow t p 1)
      (f' := fun t => -vdpFlow t p 0)
      (g := g2) (a := tA) (b := tB)
      (fun t ht => hasDerivAt_flow_y p (by
        rw [uIcc_of_le htA_le_tB] at ht; exact hta.1.1.trans ht.1))
      (((continuous_apply 0).comp_continuousOn (continuousOn_flow_Ici p)).neg.mono
        fun _ ht => by rw [uIcc_of_le htA_le_tB] at ht; exact hta.1.1.trans ht.1)
      (hg2_cont.mono fun u hu => by
        rcases hu with ⟨t, ht, rfl⟩
        rw [uIcc_of_le htA_le_tB] at ht
        exact ⟨(half_y_strictAnti hy).antitoneOn
            ⟨hta.1.1.trans ht.1, ht.2.trans htb.1.2⟩ ⟨hta.1.1.trans htA_le_tB, htb.1.2⟩ ht.2,
          (half_y_strictAnti hy).antitoneOn
            ⟨hta.1.1, htA_le_tB.trans htb.1.2⟩ ⟨hta.1.1.trans ht.1, ht.2.trans htb.1.2⟩ ht.1⟩)
    change (∫ t in tA..tB, f t) = -(∫ u in (yBot y 1)..(yTop y 1), g2 u)
    have hneg_symm : -(∫ u in (yBot y 1)..(yTop y 1), g2 u) =
        ∫ u in (vdpFlow tA p 1)..(vdpFlow tB p 1), g2 u := by
      change -(∫ u in (yBot y 1)..(yTop y 1), g2 u) = ∫ u in (yTop y 1)..(yBot y 1), g2 u
      rw [intervalIntegral.integral_symm (yTop y 1) (yBot y 1), neg_neg]
    rw [hneg_symm]
    rw [← hsub2]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le htA_le_tB] at ht
    have hu_in : vdpFlow t p 1 ∈ Icc (yBot y 1) (yTop y 1) :=
      ⟨(half_y_strictAnti hy).antitoneOn
          ⟨hta.1.1.trans ht.1, ht.2.trans htb.1.2⟩ ⟨hta.1.1.trans htA_le_tB, htb.1.2⟩ ht.2,
       (half_y_strictAnti hy).antitoneOn
          ⟨hta.1.1, htA_le_tB.trans htb.1.2⟩ ⟨hta.1.1.trans ht.1, ht.2.trans htb.1.2⟩ ht.1⟩
    have ht_eq : tMid y (vdpFlow t p 1) = t :=
      (half_y_strictAnti hy).injOn
        ⟨hta.1.1.trans (tMid_spec hy hxm hu_in).1.1, (tMid_spec hy hxm hu_in).1.2.trans htb.1.2⟩
        ⟨hta.1.1.trans ht.1, ht.2.trans htb.1.2⟩ (tMid_spec hy hxm hu_in).2
    have hxt : xMid y (vdpFlow t p 1) = vdpFlow t p 0 := by simp only [xMid, ht_eq]; rfl
    let _ := hyB_lt_yA
    dsimp [g2, f, Function.comp_def]; rw [hxt]; unfold vdpF; ring
  · -- Part 3: ∫_{tB}^{halfTime y} f = lienardI3 y via ξ = x(t)
    let g3 : ℝ → ℝ := fun ξ => -(ξ ^ 2 * (1 - ξ ^ 2) / (vdpF ξ - yBot y ξ))
    have hg3_cont : ContinuousOn g3 (Icc 0 1) := by
      have hsub : Icc (0 : ℝ) 1 ⊆ Icc 0 (xMax y) := Icc_subset_Icc_right hxm.le
      refine ((((continuousOn_id.pow 2).mul (continuousOn_const.sub (continuousOn_id.pow 2)))).div
        ((((continuous_pow 3).sub continuous_id).continuousOn).sub
          ((continuousOn_yBot hy).mono hsub)) fun ξ hξ => ?_).neg
      exact (sub_pos.mpr (yBot_lt_vdpF hy ⟨hξ.1, lt_of_le_of_lt hξ.2 hxm⟩)).ne'
    have htB0 : 0 ≤ tB := hts.1.le.trans htb.1.1
    have hsub3 := intervalIntegral.integral_comp_mul_deriv'
      (f := fun t => vdpFlow t p 0)
      (f' := fun t => vdpFlow t p 1 - vdpF (vdpFlow t p 0))
      (g := g3) (a := tB) (b := halfTime y)
      (fun t ht => hasDerivAt_flow_x p (by rw [uIcc_of_le htb.1.2] at ht; exact htB0.trans ht.1))
      ((((continuous_apply 1).comp_continuousOn (continuousOn_flow_Ici p)).sub
        (((continuous_pow 3).sub continuous_id).comp_continuousOn
          ((continuous_apply 0).comp_continuousOn (continuousOn_flow_Ici p)))).mono
        fun _ ht => by rw [uIcc_of_le htb.1.2] at ht; exact htB0.trans ht.1)
      (hg3_cont.mono fun ξ hξ => by
        rcases hξ with ⟨t, ht, rfl⟩
        rw [uIcc_of_le htb.1.2] at ht
        have hTx : vdpFlow (halfTime y) p 0 = 0 := by rw [vdpFlow_halfTime hy]; rfl
        have hlo := (half_x_strictAnti hy).antitoneOn
          ⟨htb.1.1.trans ht.1, ht.2⟩ ⟨hts.2.1.le, le_rfl⟩ ht.2
        have hhi := (half_x_strictAnti hy).antitoneOn
          htb.1 ⟨htb.1.1.trans ht.1, ht.2⟩ ht.1
        change vdpFlow (halfTime y) p 0 ≤ vdpFlow t p 0 at hlo
        change vdpFlow t p 0 ≤ vdpFlow (tBot y 1) p 0 at hhi
        exact ⟨by linarith, by linarith [htb.2]⟩)
    have hTx : vdpFlow (halfTime y) p 0 = 0 := by rw [vdpFlow_halfTime hy]; rfl
    rw [htb.2, hTx] at hsub3
    have hsymm : (∫ ξ in (1 : ℝ)..0, g3 ξ) = lienardI3 y := by
      dsimp [g3, lienardI3]
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm 0 1, neg_neg]
    rw [hsymm] at hsub3
    rw [← hsub3]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le htb.1.2] at ht
    have ht_eq : tBot y (vdpFlow t p 0) = t := tBot_eq hy ⟨htb.1.1.trans ht.1, ht.2⟩ rfl
    have hyt : yBot y (vdpFlow t p 0) = vdpFlow t p 1 := by simp only [yBot, ht_eq]; rfl
    have hgt_t : turnTime y < t := lt_of_lt_of_le
      (lt_of_le_of_ne htb.1.1 fun heq => by
        have : vdpFlow (turnTime y) p 0 = xMax y := rfl
        rw [heq, htb.2] at this; linarith) ht.1
    have hden : vdpF (vdpFlow t p 0) - vdpFlow t p 1 ≠ 0 := by
      rcases eq_or_lt_of_le ht.2 with heq | hlt
      · rw [heq, vdpFlow_halfTime hy]; simp only [vdpF, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [halfMap_pos hy, show (0 : ℝ) ^ 3 - 0 = 0 by norm_num]
      · exact (sub_pos.mpr (hts.2.2.2.2.2 t ⟨hgt_t, hlt⟩)).ne'
    dsimp [g3, f, Function.comp_def]
    rw [hyt, neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff hden]; ring

/-- Non-crossing of `xMid`: for `y₁ < y₂` with `1 < xMax y₁` and `u ∈ [yBot y₁ 1, yTop y₁ 1]`,
we have `xMid y₁ u ≤ xMid y₂ u`. -/
lemma xMid_mono {y₁ y₂ u : ℝ} (hy₁ : 0 < y₁) (hlt : y₁ < y₂) (hxm₁ : 1 < xMax y₁)
    (hu : u ∈ Icc (yBot y₁ 1) (yTop y₁ 1)) :
    xMid y₁ u ≤ xMid y₂ u := by
  have hy₂ : 0 < y₂ := lt_trans hy₁ hlt
  have hxm₂ : 1 < xMax y₂ := lt_trans hxm₁ (xMax_strictMono hy₁ hy₂ hlt)
  have hyB : yBot y₂ 1 < yBot y₁ 1 := yBot_strictAnti hy₁ hlt 1 ⟨zero_le_one, hxm₁.le⟩
  have hyA : yTop y₁ 1 < yTop y₂ 1 := by
    have h := yTop_sub_ge hy₁ hlt 1 ⟨zero_le_one, le_min hxm₁.le hxm₂.le⟩
    linarith
  have hsub : Icc (yBot y₁ 1) (yTop y₁ 1) ⊆ Icc (yBot y₂ 1) (yTop y₂ 1) :=
    fun v hv => ⟨hyB.le.trans hv.1, hv.2.trans hyA.le⟩
  -- At u₀ = yTop y₁ 1: xMid y₁ u₀ = 1 ≤ xMid y₂ u₀, and actually 1 < xMid y₂ u₀ since yTop y₁ 1 <
  -- yTop y₂ 1!
  have h1_2 : (1 : ℝ) ∈ Icc 0 (xMax y₂) := ⟨zero_le_one, hxm₂.le⟩
  have h1_1 : (1 : ℝ) ∈ Icc 0 (xMax y₁) := ⟨zero_le_one, hxm₁.le⟩
  have hne : ∀ v ∈ Icc (yBot y₁ 1) (yTop y₁ 1), xMid y₁ v ≠ xMid y₂ v := by
    intro v hv heq
    have hs1 := tMid_spec hy₁ hxm₁ hv
    have hs2 := tMid_spec hy₂ hxm₂ (hsub hv)
    have hpt : vdpFlow (tMid y₁ v) ![0, y₁] = vdpFlow (tMid y₂ v) ![0, y₂] := by
      ext i; fin_cases i
      · exact heq
      · exact hs1.2.trans hs2.2.symm
    have hd := half_orbits_disjoint hy₁ hy₂
      ⟨(tTop_spec hy₁ h1_1).1.1.trans hs1.1.1, hs1.1.2.trans (tBot_spec hy₁ h1_1).1.2⟩
      ⟨(tTop_spec hy₂ h1_2).1.1.trans hs2.1.1, hs2.1.2.trans (tBot_spec hy₂ h1_2).1.2⟩
      hpt
    exact hlt.ne hd.1
  have htop_le : xMid y₁ (yTop y₁ 1) ≤ xMid y₂ (yTop y₁ 1) := by
    have hu0 : yTop y₁ 1 ∈ Icc (yBot y₁ 1) (yTop y₁ 1) := ⟨hu.1.trans hu.2, le_rfl⟩
    have ht1 : tMid y₁ (yTop y₁ 1) = tTop y₁ 1 :=
      (half_y_strictAnti hy₁).injOn
        ⟨(tTop_spec hy₁ h1_1).1.1.trans (tMid_spec hy₁ hxm₁ hu0).1.1,
         (tMid_spec hy₁ hxm₁ hu0).1.2.trans (tBot_spec hy₁ h1_1).1.2⟩
        ⟨(tTop_spec hy₁ h1_1).1.1, (tTop_spec hy₁ h1_1).1.2.trans (turnTime_spec hy₁).2.1.le⟩
        (tMid_spec hy₁ hxm₁ hu0).2
    have hx1 : xMid y₁ (yTop y₁ 1) = 1 := by simp only [xMid, ht1]; exact (tTop_spec hy₁ h1_1).2
    rw [hx1]
    exact xMid_ge_one hy₂ hxm₂ (hsub hu0)
  by_contra hgt
  have hcont : ContinuousOn (fun v => xMid y₂ v - xMid y₁ v) (Icc u (yTop y₁ 1)) :=
    (((continuousOn_xMid hy₂ hxm₂).mono hsub).sub (continuousOn_xMid hy₁ hxm₁)).mono
      (Icc_subset_Icc_left hu.1)
  have h0in : (0 : ℝ) ∈
      Icc (xMid y₂ u - xMid y₁ u) (xMid y₂ (yTop y₁ 1) - xMid y₁ (yTop y₁ 1)) :=
    ⟨by linarith, by linarith⟩
  rcases intermediate_value_Icc hu.2 hcont h0in with ⟨v, hv, hv0⟩
  have hv0' : xMid y₂ v - xMid y₁ v = 0 := hv0
  exact hne v ⟨hu.1.trans hv.1, hv.2⟩ (by linarith)

/-- Quantitative strict decrease of `energyDelta` for `1 < xMax y₁` and `y₁ < y₂`:
`energyDelta y₂ - energyDelta y₁ ≤ -(y₂ - y₁) / (8 * (y₂ + 2) ^ 2)`. -/
lemma energyDelta_strict_decrease {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hlt : y₁ < y₂)
    (hxm₁ : 1 < xMax y₁) :
    energyDelta y₂ - energyDelta y₁ ≤ -(y₂ - y₁) / (8 * (y₂ + 2) ^ 2) := by
  have hy₂ : 0 < y₂ := lt_trans hy₁ hlt
  have hxm₂ : 1 < xMax y₂ := lt_trans hxm₁ (xMax_strictMono hy₁ hy₂ hlt)
  rw [energyDelta_decomp hy₁ hxm₁, energyDelta_decomp hy₂ hxm₂]
  -- 1. Quantitative decrease of lienardI1
  have hI1 : lienardI1 y₂ - lienardI1 y₁ ≤ -(y₂ - y₁) / (8 * (y₂ + 2) ^ 2) := by
    let g : ℕ → ℝ → ℝ := fun k ξ =>
      if k = 1 then ξ ^ 2 * (1 - ξ ^ 2) / (yTop y₁ ξ - vdpF ξ)
      else ξ ^ 2 * (1 - ξ ^ 2) / (yTop y₂ ξ - vdpF ξ)
    have hcont1 : ContinuousOn (fun ξ => ξ ^ 2 * (1 - ξ ^ 2) / (yTop y₁ ξ - vdpF ξ)) (Icc 0 1) :=
      ((continuousOn_id.pow 2).mul (continuousOn_const.sub (continuousOn_id.pow 2))).div
        (((continuousOn_yTop hy₁).mono (Icc_subset_Icc_right hxm₁.le)).sub
          ((continuous_pow 3).sub continuous_id).continuousOn)
        fun ξ hξ => (sub_pos.mpr (yTop_gt_vdpF hy₁ ⟨hξ.1, lt_of_le_of_lt hξ.2 hxm₁⟩)).ne'
    have hcont2 : ContinuousOn (fun ξ => ξ ^ 2 * (1 - ξ ^ 2) / (yTop y₂ ξ - vdpF ξ)) (Icc 0 1) :=
      ((continuousOn_id.pow 2).mul (continuousOn_const.sub (continuousOn_id.pow 2))).div
        (((continuousOn_yTop hy₂).mono (Icc_subset_Icc_right hxm₂.le)).sub
          ((continuous_pow 3).sub continuous_id).continuousOn)
        fun ξ hξ => (sub_pos.mpr (yTop_gt_vdpF hy₂ ⟨hξ.1, lt_of_le_of_lt hξ.2 hxm₂⟩)).ne'
    let _ := g
    dsimp [lienardI1]
    rw [← intervalIntegral.integral_sub (hcont2.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hcont1.intervalIntegrable_of_Icc (μ := volume) zero_le_one)]
    let c : ℝ := (y₂ - y₁) / (y₂ + 2) ^ 2
    have hpt : ∀ ξ ∈ Icc (0 : ℝ) 1,
        ξ ^ 2 * (1 - ξ ^ 2) / (yTop y₂ ξ - vdpF ξ) - ξ ^ 2 * (1 - ξ ^ 2) / (yTop y₁ ξ - vdpF ξ) ≤
          -c * (ξ ^ 2 * (1 - ξ ^ 2)) := by
      intro ξ hξ
      have d1 : 0 < yTop y₁ ξ - vdpF ξ := sub_pos.mpr (yTop_gt_vdpF hy₁ ⟨hξ.1,
        lt_of_le_of_lt hξ.2 hxm₁⟩)
      have d2 : 0 < yTop y₂ ξ - vdpF ξ := sub_pos.mpr (yTop_gt_vdpF hy₂ ⟨hξ.1,
        lt_of_le_of_lt hξ.2 hxm₂⟩)
      have hgap : y₂ - y₁ ≤ yTop y₂ ξ - yTop y₁ ξ :=
        yTop_sub_ge hy₁ hlt ξ ⟨hξ.1, le_min (hξ.2.trans hxm₁.le) (hξ.2.trans hxm₂.le)⟩
      have hd2_ub : yTop y₂ ξ - vdpF ξ ≤ y₂ + 2 := by
        have h1 := yTop_le_self hy₂ ⟨hξ.1, hξ.2.trans hxm₂.le⟩
        have h2 := vdpF_ge_neg_one hξ.1
        linarith
      have hd1_ub : yTop y₁ ξ - vdpF ξ ≤ y₂ + 2 := by linarith
      have hprod_le : (yTop y₂ ξ - vdpF ξ) * (yTop y₁ ξ - vdpF ξ) ≤ (y₂ + 2) ^ 2 := by
        rw [sq]; exact mul_le_mul hd2_ub hd1_ub d1.le (by linarith)
      have hdiff_eq :
          ξ ^ 2 * (1 - ξ ^ 2) / (yTop y₂ ξ - vdpF ξ) - ξ ^ 2 * (1 - ξ ^ 2) / (yTop y₁ ξ - vdpF ξ) =
          -(ξ ^ 2 * (1 - ξ ^ 2) * ((yTop y₂ ξ - yTop y₁ ξ) /
            ((yTop y₂ ξ - vdpF ξ) * (yTop y₁ ξ - vdpF ξ)))) := by
        field_simp [d1.ne', d2.ne']; ring
      rw [hdiff_eq]
      have hw : 0 ≤ ξ ^ 2 * (1 - ξ ^ 2) := mul_nonneg (sq_nonneg ξ) (by nlinarith [hξ.1, hξ.2])
      have hfrac : c ≤ (yTop y₂ ξ - yTop y₁ ξ) /
          ((yTop y₂ ξ - vdpF ξ) * (yTop y₁ ξ - vdpF ξ)) := by
        calc (y₂ - y₁) / (y₂ + 2) ^ 2
            ≤ (y₂ - y₁) / ((yTop y₂ ξ - vdpF ξ) * (yTop y₁ ξ - vdpF ξ)) :=
              div_le_div_of_nonneg_left (by linarith) (mul_pos d2 d1) hprod_le
          _ ≤ (yTop y₂ ξ - yTop y₁ ξ) / ((yTop y₂ ξ - vdpF ξ) * (yTop y₁ ξ - vdpF ξ)) :=
              div_le_div_of_nonneg_right hgap (mul_pos d2 d1).le
      have := mul_le_mul_of_nonneg_left hfrac hw
      linarith
    have hle := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((hcont2.sub hcont1).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      ((continuousOn_const.mul ((continuousOn_id.pow 2).mul
        (continuousOn_const.sub (continuousOn_id.pow 2)))).intervalIntegrable_of_Icc (μ :=
          volume) zero_le_one)
      hpt
    have heval : (∫ ξ in (0 : ℝ)..1, -c * (ξ ^ 2 * (1 - ξ ^ 2))) = -c * (2 / 15) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      let P : ℝ → ℝ := fun ξ => ξ ^ 3 / 3 - ξ ^ 5 / 5
      have hPd : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt P (ξ ^ 2 * (1 - ξ ^ 2)) ξ := fun ξ _ => by
        dsimp [P]
        exact (((hasDerivAt_pow 3 ξ).div_const 3).fun_sub
          ((hasDerivAt_pow 5 ξ).div_const 5)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hPd
        (((continuous_pow 2).mul (continuous_const.sub (continuous_pow 2))).intervalIntegrable 0 1)]
      dsimp [P]; norm_num
    change (∫ ξ in (0 : ℝ)..1,
        (ξ ^ 2 * (1 - ξ ^ 2) / (yTop y₂ ξ - vdpF ξ) -
          ξ ^ 2 * (1 - ξ ^ 2) / (yTop y₁ ξ - vdpF ξ))) ≤
      ∫ ξ in (0 : ℝ)..1, -c * (ξ ^ 2 * (1 - ξ ^ 2)) at hle
    rw [heval] at hle
    have hc_nn : 0 ≤ c := div_nonneg (sub_nonneg.mpr hlt.le) (sq_nonneg _)
    have h18 : -c * (2 / 15) ≤ -c * (1 / 8) := by linarith
    have heq18 : -c * (1 / 8) = -(y₂ - y₁) / (8 * (y₂ + 2) ^ 2) := by
      dsimp [c]
      rw [neg_mul, div_mul_div_comm, mul_one, mul_comm ((y₂ + 2) ^ 2) 8, neg_div]
    exact hle.trans (heq18 ▸ h18)
  -- 2. Decrease of lienardI2
  have hI2 : lienardI2 y₂ ≤ lienardI2 y₁ := by
    dsimp [lienardI2]
    refine neg_le_neg ?_
    have hyB : yBot y₂ 1 < yBot y₁ 1 := yBot_strictAnti hy₁ hlt 1 ⟨zero_le_one, hxm₁.le⟩
    have hyA : yTop y₁ 1 < yTop y₂ 1 := by
      have h := yTop_sub_ge hy₁ hlt 1 ⟨zero_le_one, le_min hxm₁.le hxm₂.le⟩; linarith
    have hyBA1 : yBot y₁ 1 < yTop y₁ 1 :=
      lt_trans (yBot_lt_vdpF hy₁ ⟨zero_le_one, hxm₁⟩) (yTop_gt_vdpF hy₁ ⟨zero_le_one, hxm₁⟩)
    let f1 : ℝ → ℝ := fun u => vdpF (xMid y₁ u)
    let f2 : ℝ → ℝ := fun u => vdpF (xMid y₂ u)
    have hf1c : ContinuousOn f1 (Icc (yBot y₁ 1) (yTop y₁ 1)) :=
      ((continuous_pow 3).sub continuous_id).comp_continuousOn (continuousOn_xMid hy₁ hxm₁)
    have hf2c : ContinuousOn f2 (Icc (yBot y₂ 1) (yTop y₂ 1)) :=
      ((continuous_pow 3).sub continuous_id).comp_continuousOn (continuousOn_xMid hy₂ hxm₂)
    have hf2_nn : ∀ u ∈ Icc (yBot y₂ 1) (yTop y₂ 1), 0 ≤ f2 u := fun u hu => by
      have hx := xMid_ge_one hy₂ hxm₂ hu
      dsimp [f2, vdpF]; nlinarith [sq_nonneg (xMid y₂ u)]
    have hsp1 := (intervalIntegral.integral_add_adjacent_intervals
      ((hf2c.mono (fun u hu =>
        ⟨hu.1, hu.2.trans (hyBA1.trans hyA).le⟩)).intervalIntegrable_of_Icc (μ := volume) hyB.le)
      ((hf2c.mono (fun u hu => ⟨hyB.le.trans hu.1, hu.2⟩)).intervalIntegrable_of_Icc (μ :=
        volume) (hyBA1.trans hyA).le)).symm
    have hsp2 := (intervalIntegral.integral_add_adjacent_intervals
      ((hf2c.mono (fun u hu => ⟨hyB.le.trans hu.1,
        hu.2.trans hyA.le⟩)).intervalIntegrable_of_Icc (μ := volume) hyBA1.le)
      ((hf2c.mono (fun u hu => ⟨(hyB.trans hyBA1).le.trans hu.1,
        hu.2⟩)).intervalIntegrable_of_Icc (μ := volume) hyA.le)).symm
    rw [hsp1, hsp2]
    have hleft : 0 ≤ ∫ u in (yBot y₂ 1)..(yBot y₁ 1), f2 u :=
      intervalIntegral.integral_nonneg hyB.le fun u hu =>
        hf2_nn u ⟨hu.1, hu.2.trans (hyBA1.trans hyA).le⟩
    have hright : 0 ≤ ∫ u in (yTop y₁ 1)..(yTop y₂ 1), f2 u :=
      intervalIntegral.integral_nonneg hyA.le fun u hu =>
        hf2_nn u ⟨(hyB.trans hyBA1).le.trans hu.1, hu.2⟩
    have hmid : (∫ u in (yBot y₁ 1)..(yTop y₁ 1), f1 u) ≤
        ∫ u in (yBot y₁ 1)..(yTop y₁ 1), f2 u :=
      intervalIntegral.integral_mono_on hyBA1.le
        (hf1c.intervalIntegrable_of_Icc (μ := volume) hyBA1.le)
        ((hf2c.mono (fun u hu => ⟨hyB.le.trans hu.1,
          hu.2.trans hyA.le⟩)).intervalIntegrable_of_Icc (μ := volume) hyBA1.le)
        fun u hu => vdpF_strictMono_Ici.monotoneOn
          (xMid_ge_one hy₁ hxm₁ hu)
          (xMid_ge_one hy₂ hxm₂ ⟨hyB.le.trans hu.1, hu.2.trans hyA.le⟩)
          (xMid_mono hy₁ hlt hxm₁ hu)
    linarith
  -- 3. Decrease of lienardI3
  have hI3 : lienardI3 y₂ ≤ lienardI3 y₁ := by
    dsimp [lienardI3]
    have hc1 : ContinuousOn (fun ξ => ξ ^ 2 * (1 - ξ ^ 2) / (vdpF ξ - yBot y₁ ξ)) (Icc 0 1) :=
      ((continuousOn_id.pow 2).mul (continuousOn_const.sub (continuousOn_id.pow 2))).div
        (((continuous_pow 3).sub continuous_id).continuousOn.sub
          ((continuousOn_yBot hy₁).mono (Icc_subset_Icc_right hxm₁.le)))
        fun ξ hξ => (sub_pos.mpr (yBot_lt_vdpF hy₁ ⟨hξ.1, lt_of_le_of_lt hξ.2 hxm₁⟩)).ne'
    have hc2 : ContinuousOn (fun ξ => ξ ^ 2 * (1 - ξ ^ 2) / (vdpF ξ - yBot y₂ ξ)) (Icc 0 1) :=
      ((continuousOn_id.pow 2).mul (continuousOn_const.sub (continuousOn_id.pow 2))).div
        (((continuous_pow 3).sub continuous_id).continuousOn.sub
          ((continuousOn_yBot hy₂).mono (Icc_subset_Icc_right hxm₂.le)))
        fun ξ hξ => (sub_pos.mpr (yBot_lt_vdpF hy₂ ⟨hξ.1, lt_of_le_of_lt hξ.2 hxm₂⟩)).ne'
    refine intervalIntegral.integral_mono_on zero_le_one
      (hc2.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hc1.intervalIntegrable_of_Icc (μ := volume) zero_le_one) fun ξ hξ => ?_
    have hw : 0 ≤ ξ ^ 2 * (1 - ξ ^ 2) := mul_nonneg (sq_nonneg ξ) (by nlinarith [hξ.1, hξ.2])
    have d1 : 0 < vdpF ξ - yBot y₁ ξ := sub_pos.mpr (yBot_lt_vdpF hy₁ ⟨hξ.1,
      lt_of_le_of_lt hξ.2 hxm₁⟩)
    have hltb : yBot y₂ ξ < yBot y₁ ξ := yBot_strictAnti hy₁ hlt ξ ⟨hξ.1, hξ.2.trans hxm₁.le⟩
    exact div_le_div_of_nonneg_left hw d1 (by linarith)
  linarith

/-- For `y ≥ 5`, `xMax y > 3 / 2` and `lienardI2 y ≤ -(y - 3)`. -/
lemma large_y_xMax_and_I2 {y : ℝ} (hy5 : 5 ≤ y) :
    3 / 2 < xMax y ∧ lienardI2 y ≤ -(y - 3) := by
  have hy : 0 < y := by linarith
  -- Show yTop y ξ ≥ y - ξ for all ξ ∈ [0, min (xMax y) (3 / 2)]!
  let m : ℝ := min (xMax y) (3 / 2)
  have hm_pos : 0 < m := lt_min (xMax_pos hy) (by norm_num)
  have hsub : Icc 0 m ⊆ Icc 0 (xMax y) := Icc_subset_Icc_right (min_le_left _ _)
  have hF_le2 : ∀ ξ ∈ Icc (0 : ℝ) (3 / 2), vdpF ξ ≤ 15 / 8 := by
    intro ξ hξ
    by_cases h1 : ξ ≤ 1
    · unfold vdpF; nlinarith [hξ.1, sq_nonneg ξ]
    · have h1' : (1 : ℝ) ≤ ξ := (lt_of_not_ge h1).le
      have hle := vdpF_strictMono_Ici.monotoneOn h1' (by norm_num : (1 : ℝ) ≤ 3 / 2) hξ.2
      unfold vdpF at hle ⊢; linarith
  have hyTop_lb : ∀ ξ ∈ Icc 0 m, y - ξ ≤ yTop y ξ := by
    intro ξ hξ
    by_contra hlt
    have hlt' : yTop y ξ < y - ξ := lt_of_not_ge hlt
    let δ' : ℝ := min ((y - ξ - yTop y ξ) / 2) (1 / 16)
    have hδ' : 0 < δ' := lt_min (by linarith) (by norm_num)
    let B3 : Set ℝ := {ζ ∈ Icc 0 ξ | yTop y ζ ≤ y - ζ - δ'}
    have hB3cl : IsClosed B3 := by
      have heq : B3 = Icc 0 ξ ∩ (fun ζ => yTop y ζ - (y - ζ - δ')) ⁻¹' Iic 0 := by
        ext ζ; simp only [B3, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, mem_Iic,
          sub_nonpos]
      rw [heq]
      exact ((((continuousOn_yTop hy).mono hsub).mono (Icc_subset_Icc_right hξ.2)).sub
        ((continuousOn_const.sub continuousOn_id).sub
          continuousOn_const)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hB3ne : B3.Nonempty := ⟨ξ, ⟨hξ.1, le_rfl⟩, by
      have : δ' ≤ (y - ξ - yTop y ξ) / 2 := min_le_left _ _; linarith⟩
    let q₀ : ℝ := sInf B3
    have hq₀m : q₀ ∈ B3 := hB3cl.csInf_mem hB3ne ⟨0, fun _ h => h.1.1⟩
    have hq₀_pos : 0 < q₀ := lt_of_le_of_ne hq₀m.1.1 fun hq0 => by
      have hm := hq₀m.2; rw [← hq0, yTop_zero hy] at hm; linarith
    have hq₀_lt_xm : q₀ < xMax y := by
      refine lt_of_le_of_ne ((hq₀m.1.2.trans hξ.2).trans (min_le_left _ _)) fun heq => ?_
      have h1 : yTop y q₀ = vdpF q₀ := by rw [heq, yTop_xMax hy]
      have hq_le : q₀ ≤ 3 / 2 := (hq₀m.1.2.trans hξ.2).trans (min_le_right _ _)
      have hF := hF_le2 q₀ ⟨hq₀_pos.le, hq_le⟩
      have hc : ContinuousWithinAt (fun u => yTop y u - (y - u - δ')) (Iio q₀) q₀ :=
        ((((continuousOn_yTop hy).mono hsub).sub
          ((continuousOn_const.sub continuousOn_id).sub continuousOn_const))
          q₀ ⟨hq₀_pos.le, hq₀m.1.2.trans hξ.2⟩).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Ioo_mem_nhdsLT hq₀_pos)
            fun u hu => ⟨hu.1.le, hu.2.le.trans (hq₀m.1.2.trans hξ.2)⟩)
      have hge : 0 ≤ yTop y q₀ - (y - q₀ - δ') :=
        ge_of_tendsto (hx := nhdsLT_neBot q₀) hc
          (Filter.mem_of_superset (Ioo_mem_nhdsLT hq₀_pos) fun u hu => by
            have hgt : y - u - δ' < yTop y u := lt_of_not_ge fun hle =>
              not_lt_of_ge (csInf_le (s := B3) ⟨0, fun _ h => h.1.1⟩
                ⟨⟨hu.1.le, hu.2.le.trans hq₀m.1.2⟩, hle⟩) hu.2
            show 0 ≤ yTop y u - (y - u - δ'); linarith)
      have : δ' ≤ 1 / 16 := min_le_right _ _
      linarith
    have hmono_q : MonotoneOn (fun u => yTop y u + u) (Icc 0 q₀) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 q₀)
        ((((continuousOn_yTop hy).mono hsub).mono
          fun _ hu => ⟨hu.1, hu.2.trans (hq₀m.1.2.trans hξ.2)⟩).add continuousOn_id)
        (fun u hu => by
          rw [interior_Icc] at hu
          exact ((hasDerivAt_yTop hy ⟨hu.1, lt_trans hu.2 hq₀_lt_xm⟩).fun_add
            (hasDerivAt_id' u)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu
          have hdu : HasDerivAt (fun r => yTop y r + r)
              (-u / (yTop y u - vdpF u) + 1) u :=
            (hasDerivAt_yTop hy ⟨hu.1, lt_trans hu.2 hq₀_lt_xm⟩).fun_add (hasDerivAt_id' u)
          rw [hdu.deriv]
          have hu_gt : y - u - δ' < yTop y u := lt_of_not_ge fun hle =>
            not_lt_of_ge (csInf_le (s := B3) ⟨0, fun _ h => h.1.1⟩
              ⟨⟨hu.1.le, hu.2.le.trans hq₀m.1.2⟩, hle⟩) hu.2
          have hu_le : u ≤ 3 / 2 :=
            (hu.2.le.trans (hq₀m.1.2.trans hξ.2)).trans (min_le_right _ _)
          have hFu := hF_le2 u ⟨hu.1.le, hu_le⟩
          have hδ'le : δ' ≤ 1 / 16 := min_le_right _ _
          have hden : u < yTop y u - vdpF u := by linarith
          have hdiv : -1 ≤ -u / (yTop y u - vdpF u) := by
            rw [neg_div, neg_le_neg_iff, div_le_one (by linarith [hu.1])]
            exact hden.le
          linarith)
    have hge := hmono_q ⟨le_rfl, hq₀_pos.le⟩ ⟨hq₀_pos.le, le_rfl⟩ hq₀_pos.le
    simp only [yTop_zero hy, add_zero] at hge
    let _ := hm_pos
    linarith [hq₀m.2]
  have hxm_gt : 3 / 2 < xMax y := by
    by_contra hle
    have hm_eq : m = xMax y := min_eq_left (not_lt.mp hle)
    have hlb := hyTop_lb (xMax y) ⟨(xMax_pos hy).le, by rw [hm_eq]⟩
    rw [yTop_xMax hy] at hlb
    have hF := hF_le2 (xMax y) ⟨(xMax_pos hy).le, not_lt.mp hle⟩
    have : xMax y ≤ 3 / 2 := not_lt.mp hle
    linarith
  refine ⟨hxm_gt, ?_⟩
  have hxm1 : 1 < xMax y := by linarith
  have hm_eq : m = 3 / 2 := min_eq_right hxm_gt.le
  have hy32 : y - 3 / 2 ≤ yTop y (3 / 2) :=
    hyTop_lb (3 / 2) ⟨by norm_num, by rw [hm_eq]⟩
  have hy1_gt : yTop y (3 / 2) ≤ yTop y 1 := by
    have h1 := tTop_spec hy ⟨zero_le_one, hxm1.le⟩
    have h32 := tTop_spec hy ⟨by norm_num, hxm_gt.le⟩
    have htle : tTop y 1 ≤ tTop y (3 / 2) := by
      by_contra hgt
      have hlt_x : vdpFlow (tTop y (3 / 2)) ![0, y] 0 < vdpFlow (tTop y 1) ![0, y] 0 :=
        (half_x_strictMono hy) h32.1 h1.1 (lt_of_not_ge hgt)
      rw [h1.2, h32.2] at hlt_x; norm_num at hlt_x
    exact (half_y_strictAnti hy).antitoneOn
      ⟨h1.1.1, h1.1.2.trans (turnTime_spec hy).2.1.le⟩
      ⟨h32.1.1, h32.1.2.trans (turnTime_spec hy).2.1.le⟩ htle
  have hyB_neg : yBot y 1 < 0 := by
    have h := yBot_lt_vdpF hy ⟨zero_le_one, hxm1⟩
    unfold vdpF at h; linarith
  -- For u ∈ [F(3/2), yTop y (3/2)] ⊆ [yBot y 1, yTop y 1], xMid y u ≥ 3/2, so F(xMid y u) ≥ F(3/2)
  -- = 15/8 ≥ 1!
  let u_lo : ℝ := vdpF (3 / 2)
  have hu_lo_val : u_lo = 15 / 8 := by dsimp [u_lo, vdpF]; norm_num
  let u_hi : ℝ := yTop y (3 / 2)
  have hsub_u : Icc u_lo u_hi ⊆ Icc (yBot y 1) (yTop y 1) :=
    fun u hu => ⟨by linarith [hu.1, hu_lo_val], hu.2.trans hy1_gt⟩
  have hlo_lt_hi : u_lo ≤ u_hi := by linarith [hu_lo_val]
  have hxMid_32 : ∀ u ∈ Icc u_lo u_hi, 3 / 2 ≤ xMid y u := by
    intro u hu
    have hsp := tMid_spec hy hxm1 (hsub_u hu)
    have h32 := tTop_spec hy ⟨by norm_num, hxm_gt.le⟩
    have h32b := tBot_spec hy ⟨by norm_num, hxm_gt.le⟩
    have ht_ge : tTop y (3 / 2) ≤ tMid y u := by
      by_contra hlt
      have hgt := half_y_strictAnti hy
        ⟨(tTop_spec hy ⟨zero_le_one, hxm1.le⟩).1.1.trans hsp.1.1,
         hsp.1.2.trans (tBot_spec hy ⟨zero_le_one, hxm1.le⟩).1.2⟩
        ⟨h32.1.1, h32.1.2.trans (turnTime_spec hy).2.1.le⟩ (lt_of_not_ge hlt)
      change vdpFlow (tTop y (3 / 2)) ![0, y] 1 < vdpFlow (tMid y u) ![0, y] 1 at hgt
      rw [hsp.2] at hgt; change u_hi < u at hgt; linarith [hu.2]
    have ht_le : tMid y u ≤ tBot y (3 / 2) := by
      by_contra hgt
      have hlt := half_y_strictAnti hy
        ⟨(turnTime_spec hy).1.le.trans h32b.1.1, h32b.1.2⟩
        ⟨(tTop_spec hy ⟨zero_le_one, hxm1.le⟩).1.1.trans hsp.1.1,
         hsp.1.2.trans (tBot_spec hy ⟨zero_le_one, hxm1.le⟩).1.2⟩ (lt_of_not_ge hgt)
      change vdpFlow (tMid y u) ![0, y] 1 < vdpFlow (tBot y (3 / 2)) ![0, y] 1 at hlt
      rw [hsp.2] at hlt
      have hyb32 : yBot y (3 / 2) < u_lo := yBot_lt_vdpF hy ⟨by norm_num, hxm_gt⟩
      change u < yBot y (3 / 2) at hlt; linarith [hu.1]
    by_cases htt : tMid y u ≤ turnTime y
    · have h := (half_x_strictMono hy).monotoneOn h32.1 ⟨h32.1.1.trans ht_ge, htt⟩ ht_ge
      rwa [h32.2] at h
    · have h := (half_x_strictAnti hy).antitoneOn ⟨le_of_not_ge htt, ht_le.trans h32b.1.2⟩
        h32b.1 ht_le
      rwa [h32b.2] at h
  -- Therefore ∫_{yBot y 1}^{yTop y 1} F(xMid y u) du ≥ ∫_{u_lo}^{u_hi} 15/8 du ≥ u_hi - u_lo ≥ y -
  -- 3!
  dsimp [lienardI2]
  refine neg_le_neg ?_
  let f2 : ℝ → ℝ := fun u => vdpF (xMid y u)
  have hf2c : ContinuousOn f2 (Icc (yBot y 1) (yTop y 1)) :=
    ((continuous_pow 3).sub continuous_id).comp_continuousOn (continuousOn_xMid hy hxm1)
  have hf2_nn : ∀ u ∈ Icc (yBot y 1) (yTop y 1), 0 ≤ f2 u := fun u hu => by
    have hx := xMid_ge_one hy hxm1 hu
    dsimp [f2, vdpF]; nlinarith [sq_nonneg (xMid y u)]
  have h1le : yBot y 1 ≤ u_lo := by linarith [hu_lo_val]
  have h2le : u_hi ≤ yTop y 1 := hy1_gt
  have hsp1 := (intervalIntegral.integral_add_adjacent_intervals
    ((hf2c.mono fun u hu =>
      ⟨hu.1, hu.2.trans (hlo_lt_hi.trans h2le)⟩).intervalIntegrable_of_Icc (μ := volume) h1le)
    ((hf2c.mono fun u hu => ⟨h1le.trans hu.1, hu.2⟩).intervalIntegrable_of_Icc (μ :=
      volume) (hlo_lt_hi.trans h2le))).symm
  have hsp2 := (intervalIntegral.integral_add_adjacent_intervals
    ((hf2c.mono hsub_u).intervalIntegrable_of_Icc (μ := volume) hlo_lt_hi)
    ((hf2c.mono fun u hu => ⟨(h1le.trans hlo_lt_hi).trans hu.1,
      hu.2⟩).intervalIntegrable_of_Icc (μ := volume) h2le)).symm
  change y - 3 ≤ ∫ u in (yBot y 1)..(yTop y 1), f2 u
  rw [hsp1, hsp2]
  have hl_nn : 0 ≤ ∫ u in (yBot y 1)..u_lo, f2 u :=
    intervalIntegral.integral_nonneg (μ := volume) h1le fun u hu =>
      hf2_nn u ⟨hu.1, hu.2.trans (hlo_lt_hi.trans h2le)⟩
  have hr_nn : 0 ≤ ∫ u in u_hi..(yTop y 1), f2 u :=
    intervalIntegral.integral_nonneg (μ := volume) h2le fun u hu =>
      hf2_nn u ⟨(h1le.trans hlo_lt_hi).trans hu.1, hu.2⟩
  have hmid : (15 / 8 : ℝ) * (u_hi - u_lo) ≤ ∫ u in u_lo..u_hi, f2 u := by
    have h1int : (∫ _u in u_lo..u_hi, (15 / 8 : ℝ)) = (15 / 8 : ℝ) * (u_hi - u_lo) := by
      simp; ring
    rw [← h1int]
    refine intervalIntegral.integral_mono_on (μ := volume) hlo_lt_hi
      (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hlo_lt_hi)
      ((hf2c.mono hsub_u).intervalIntegrable_of_Icc (μ := volume) hlo_lt_hi) fun u hu => ?_
    have hge : vdpF (3 / 2) ≤ f2 u :=
      vdpF_strictMono_Ici.monotoneOn (by norm_num : (1 : ℝ) ≤ 3 / 2)
        (by linarith [hxMid_32 u hu] : (1 : ℝ) ≤ xMid y u) (hxMid_32 u hu)
    linarith [show vdpF (3 / 2) = 15 / 8 from hu_lo_val]
  have hu_hi_ge : y - 3 / 2 ≤ u_hi := hy32
  linarith [hu_lo_val]

/-- Liénard's theorem + strict hyperbolicity for `halfMap`: there exists a unique fixed point
`ystar > 0` of `halfMap`, attracting all of `(0, ∞)`, with `0 < deriv halfMap ystar < 1`. -/
theorem exists_unique_hyperbolic_half_cycle :
    ∃ ystar : ℝ, 0 < ystar ∧
      halfMap ystar = ystar ∧
      0 < deriv halfMap ystar ∧
      deriv halfMap ystar < 1 ∧
      (∀ y, 0 < y → y < ystar → y < halfMap y) ∧
      (∀ y, ystar < y → halfMap y < y) := by
  have hΔ_pos : 0 < energyDelta (1 / 20) :=
    energyDelta_pos_of_xMax_le_one (by norm_num) xMax_small_lt_one.le
  -- Construct yhi ≥ 6 with energyDelta yhi < 0
  have hxm5 : 1 < xMax 5 := by linarith [(large_y_xMax_and_I2 (le_rfl : (5 : ℝ) ≤ 5)).1]
  let yhi : ℝ := max 6 (lienardI1 5 + lienardI3 5 + 4)
  have hyhi5 : 5 < yhi := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hyhi_pos : 0 < yhi := lt_trans (by norm_num : (0 : ℝ) < 5) hyhi5
  have hΔ_neg : energyDelta yhi < 0 := by
    have hxm_hi : 1 < xMax yhi :=
      lt_trans hxm5 (xMax_strictMono (by norm_num : (0 : ℝ) < 5) hyhi_pos hyhi5)
    rw [energyDelta_decomp hyhi_pos hxm_hi]
    have hI2 := (large_y_xMax_and_I2 hyhi5.le).2
    have hI1_le : lienardI1 yhi ≤ lienardI1 5 := by
      dsimp [lienardI1]
      have hc1 : ContinuousOn (fun ξ => ξ ^ 2 * (1 - ξ ^ 2) / (yTop 5 ξ - vdpF ξ)) (Icc 0 1) :=
        ((continuousOn_id.pow 2).mul (continuousOn_const.sub (continuousOn_id.pow 2))).div
          (((continuousOn_yTop (by norm_num)).mono (Icc_subset_Icc_right hxm5.le)).sub
            ((continuous_pow 3).sub continuous_id).continuousOn)
          fun ξ hξ => (sub_pos.mpr (yTop_gt_vdpF (by norm_num) ⟨hξ.1,
            lt_of_le_of_lt hξ.2 hxm5⟩)).ne'
      have hc2 : ContinuousOn (fun ξ => ξ ^ 2 * (1 - ξ ^ 2) / (yTop yhi ξ - vdpF ξ)) (Icc 0 1) :=
        ((continuousOn_id.pow 2).mul (continuousOn_const.sub (continuousOn_id.pow 2))).div
          (((continuousOn_yTop (by linarith)).mono (Icc_subset_Icc_right hxm_hi.le)).sub
            ((continuous_pow 3).sub continuous_id).continuousOn)
          fun ξ hξ => (sub_pos.mpr (yTop_gt_vdpF (by linarith) ⟨hξ.1,
            lt_of_le_of_lt hξ.2 hxm_hi⟩)).ne'
      refine intervalIntegral.integral_mono_on zero_le_one
        (hc2.intervalIntegrable_of_Icc (μ :=
          volume) zero_le_one) (hc1.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        fun ξ hξ => div_le_div_of_nonneg_left
          (mul_nonneg (sq_nonneg ξ) (by nlinarith [hξ.1, hξ.2]))
          (sub_pos.mpr (yTop_gt_vdpF (by norm_num) ⟨hξ.1, lt_of_le_of_lt hξ.2 hxm5⟩))
          (by have := yTop_sub_ge (by norm_num : (0 : ℝ) < 5) hyhi5 ξ
                ⟨hξ.1, le_min (hξ.2.trans hxm5.le) (hξ.2.trans hxm_hi.le)⟩; linarith)
    have hI3_le : lienardI3 yhi ≤ lienardI3 5 := by
      dsimp [lienardI3]
      have hc1 : ContinuousOn (fun ξ => ξ ^ 2 * (1 - ξ ^ 2) / (vdpF ξ - yBot 5 ξ)) (Icc 0 1) :=
        ((continuousOn_id.pow 2).mul (continuousOn_const.sub (continuousOn_id.pow 2))).div
          (((continuous_pow 3).sub continuous_id).continuousOn.sub
            ((continuousOn_yBot (by norm_num)).mono (Icc_subset_Icc_right hxm5.le)))
          fun ξ hξ => (sub_pos.mpr (yBot_lt_vdpF (by norm_num) ⟨hξ.1,
            lt_of_le_of_lt hξ.2 hxm5⟩)).ne'
      have hc2 : ContinuousOn (fun ξ => ξ ^ 2 * (1 - ξ ^ 2) / (vdpF ξ - yBot yhi ξ)) (Icc 0 1) :=
        ((continuousOn_id.pow 2).mul (continuousOn_const.sub (continuousOn_id.pow 2))).div
          (((continuous_pow 3).sub continuous_id).continuousOn.sub
            ((continuousOn_yBot (by linarith)).mono (Icc_subset_Icc_right hxm_hi.le)))
          fun ξ hξ => (sub_pos.mpr (yBot_lt_vdpF (by linarith) ⟨hξ.1,
            lt_of_le_of_lt hξ.2 hxm_hi⟩)).ne'
      refine intervalIntegral.integral_mono_on zero_le_one
        (hc2.intervalIntegrable_of_Icc (μ :=
          volume) zero_le_one) (hc1.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        fun ξ hξ => div_le_div_of_nonneg_left
          (mul_nonneg (sq_nonneg ξ) (by nlinarith [hξ.1, hξ.2]))
          (sub_pos.mpr (yBot_lt_vdpF (by norm_num) ⟨hξ.1, lt_of_le_of_lt hξ.2 hxm5⟩))
          (by have := yBot_strictAnti (by norm_num : (0 : ℝ) < 5) hyhi5 ξ
                ⟨hξ.1, hξ.2.trans hxm5.le⟩; linarith)
    have hbound : lienardI1 5 + lienardI3 5 + 4 ≤ yhi := le_max_right _ _
    linarith
  have hΔ_cont : ContinuousOn energyDelta (Ioi 0) :=
    ((contDiffOn_halfMap.continuousOn.pow 2).sub (continuousOn_id.pow 2)).div_const 2
  have hlo_lt_hi : (1 / 20 : ℝ) ≤ yhi := by linarith
  rcases intermediate_value_Icc' hlo_lt_hi
    (hΔ_cont.mono fun y hy => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 20) hy.1)
    ⟨hΔ_neg.le, hΔ_pos.le⟩ with ⟨ystar, hystar_I, hΔ_zero⟩
  have hystar : 0 < ystar := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 20) hystar_I.1
  have hxm_star : 1 < xMax ystar := by
    by_contra hle
    exact (energyDelta_pos_of_xMax_le_one hystar (not_lt.mp hle)).ne' hΔ_zero
  have hfix : halfMap ystar = ystar := by
    dsimp [energyDelta] at hΔ_zero
    have hsq : (halfMap ystar) ^ 2 = ystar ^ 2 := by linarith
    have hpos := halfMap_pos hystar
    nlinarith
  have h_lt : ∀ y, 0 < y → y < ystar → y < halfMap y := by
    intro y hy hlt
    have hpos : 0 < energyDelta y := by
      by_cases hxm : xMax y ≤ 1
      · exact energyDelta_pos_of_xMax_le_one hy hxm
      · have hdec := energyDelta_strict_decrease hy hlt (lt_of_not_ge hxm)
        rw [hΔ_zero] at hdec
        have hneg : -(ystar - y) / (8 * (ystar + 2) ^ 2) < 0 :=
          div_neg_of_neg_of_pos (by linarith) (by positivity)
        linarith
    dsimp [energyDelta] at hpos
    nlinarith [halfMap_pos hy]
  have h_gt : ∀ y, ystar < y → halfMap y < y := by
    intro y hgt
    have hdec := energyDelta_strict_decrease hystar hgt hxm_star
    rw [hΔ_zero, sub_zero] at hdec
    have hden_pos : 0 < 8 * (y + 2) ^ 2 := by
      have : 0 < y + 2 := by linarith [hystar, hgt]
      positivity
    have hneg : energyDelta y < 0 :=
      lt_of_le_of_lt hdec (div_neg_of_neg_of_pos (by linarith) hden_pos)
    dsimp [energyDelta] at hneg
    nlinarith [halfMap_pos (lt_trans hystar hgt)]
  have hd_lt_one : deriv halfMap ystar < 1 := by
    have hHd : HasDerivAt halfMap (deriv halfMap ystar) ystar :=
      ((contDiffOn_halfMap.contDiffAt (isOpen_Ioi.mem_nhds hystar)).differentiableAt
        (by simp)).hasDerivAt
    have hΔd : HasDerivAt energyDelta (ystar * (deriv halfMap ystar - 1)) ystar := by
      have h1 : HasDerivAt (fun y =>
        (halfMap y) ^ 2) (2 * halfMap ystar * deriv halfMap ystar) ystar := by
        simpa only [sq] using (hHd.fun_mul hHd).congr_deriv (by ring)
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * ystar) ystar := by
        simpa using hasDerivAt_pow 2 ystar
      exact ((h1.fun_sub h2).div_const 2).congr_deriv (by rw [hfix]; ring)
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hΔd).mono_left
      (nhdsWithin_mono ystar fun y (hy : ystar < y) => ne_of_gt hy)
    let c : ℝ := 1 / (8 * (ystar + 3) ^ 2)
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hle : ystar * (deriv halfMap ystar - 1) ≤ -c := by
      refine le_of_tendsto (hx := nhdsGT_neBot ystar) hsl ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_add_one ystar)] with y hy
      rw [slope_def_field]
      have hdec := energyDelta_strict_decrease hystar hy.1 hxm_star
      have hdy : 0 < y - ystar := sub_pos.mpr hy.1
      have h1 : (energyDelta y - energyDelta ystar) / (y - ystar) ≤
          -1 / (8 * (y + 2) ^ 2) := by
        rw [div_le_iff₀ hdy]
        refine hdec.trans (le_of_eq ?_)
        field_simp [hdy.ne']
      have h2 : -1 / (8 * (y + 2) ^ 2) ≤ -c := by
        dsimp [c]; simp only [neg_div, one_div, neg_le_neg_iff]
        have hy2_pos : 0 < 8 * (y + 2) ^ 2 := by
          have : 0 < y + 2 := by linarith [hystar, hy.1]
          positivity
        refine inv_anti₀ hy2_pos ?_
        have : (y + 2) ^ 2 ≤ (ystar + 3) ^ 2 := sq_le_sq' (by linarith) (by linarith [hy.2])
        linarith
      exact h1.trans h2
    have hneg : ystar * (deriv halfMap ystar - 1) < 0 := by linarith
    have : deriv halfMap ystar - 1 < 0 := by
      by_contra hge
      have := mul_nonneg hystar.le (not_lt.mp hge); linarith
    linarith
  exact ⟨ystar, hystar, hfix, deriv_halfMap_pos hystar, hd_lt_one, h_lt, h_gt⟩

/-! ### Section 5: Gluing global `w` and closed 1-form `ω` on `ℝ² \ {0}` and proving `OMA.solution`
-/

/-- Existence of the hyperbolic coframe `(α, w, ω)` on `ℝ² \ {0}` for the Van der Pol equation. -/
theorem exists_vdp_hyperbolic_coframe :
    ∃ (α : ℝ) (w : (Fin 2 → ℝ) → ℝ) (ω : (Fin 2 → ℝ) → Fin 2 → ℝ),
      0 < α ∧
      ContDiffOn ℝ (⊤ : ℕ∞) w puncturedPlane ∧
      (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => ω p i) puncturedPlane) ∧
      (∀ p ∈ puncturedPlane,
        partialDeriv 0 (fun q => ω q 1) p = partialDeriv 1 (fun q => ω q 0) p) ∧
      (∀ p ∈ puncturedPlane,
        partialDeriv 0 w p * ω p 1 - partialDeriv 1 w p * ω p 0 ≠ 0) ∧
      (∀ p ∈ puncturedPlane,
        ∑ i : Fin 2, partialDeriv i w p * vdpField p i = -α * w p) ∧
      (∀ p ∈ puncturedPlane,
        ∑ i : Fin 2, ω p i * vdpField p i = 1) := by
  rcases exists_unique_hyperbolic_half_cycle with
    ⟨ystar, hystar, hfix, hμ0, hμ1, hH_lt, hH_gt⟩
  let μ : ℝ := deriv halfMap ystar
  let T₀ : ℝ := halfTime ystar
  have hT₀ : 0 < T₀ := halfTime_pos hystar
  let α : ℝ := -Real.log μ / T₀
  have hα : 0 < α := div_pos (neg_pos.mpr (Real.log_neg hμ0 hμ1)) hT₀
  have hexp_μ : Real.exp (α * T₀) * μ = 1 := by
    have : α * T₀ = -Real.log μ := by dsimp [α]; exact div_mul_cancel₀ _ hT₀.ne'
    rw [this, Real.exp_neg, Real.exp_log hμ0, inv_mul_cancel₀ hμ0.ne']
  rcases koenigs_linearization_and_isochron halfMap halfTime ystar μ
    hystar hμ0 hμ1 contDiffOn_halfMap contDiffOn_halfTime
    (fun _ hy => halfMap_pos hy) (fun _ hy => deriv_halfMap_pos hy)
    hfix rfl hH_lt hH_gt with ⟨h, σ, hh_sm, hσ_sm, hh_dpos, hh_feq, hσ_feq⟩
  let Uplus : Set (Fin 2 → ℝ) := puncturedPlane \ sigmaPlus
  let Uminus : Set (Fin 2 → ℝ) := puncturedPlane \ sigmaMinus
  have hUp_open : IsOpen Uplus := isOpen_punctured_sdiff_sigmaPlus
  have hUm_open : IsOpen Uminus := isOpen_punctured_sdiff_sigmaMinus
  have hcover : ∀ p ∈ puncturedPlane, p ∈ Uplus ∨ p ∈ Uminus := by
    intro p hp
    by_cases hs : p ∈ sigmaPlus
    · exact Or.inr ⟨hp, fun hm => sigmaPlus_disjoint_sigmaMinus.le_bot ⟨hs, hm⟩⟩
    · exact Or.inl ⟨hp, hs⟩
  -- Chart potentials on Uplus and Uminus
  let τplus : (Fin 2 → ℝ) → ℝ := fun p => σ (ordPlus p) - hitPlus p
  let τminus : (Fin 2 → ℝ) → ℝ := fun p => σ (ordMinus p) - hitMinus p + T₀
  let wplus : (Fin 2 → ℝ) → ℝ := fun p => Real.exp (-α * τplus p) * h (ordPlus p)
  let wminus : (Fin 2 →
    ℝ) → ℝ := fun p => Real.exp (α * (hitMinus p - σ (ordMinus p))) * h (ordMinus p)
  have hτp_sm : ContDiffOn ℝ (⊤ : ℕ∞) τplus Uplus :=
    (hσ_sm.comp contDiffOn_ordPlus fun _ hp => ordPlus_pos hp.1).sub contDiffOn_hitPlus
  have hτm_sm : ContDiffOn ℝ (⊤ : ℕ∞) τminus Uminus :=
    ((hσ_sm.comp contDiffOn_ordMinus fun _ hp => (hitMinus_spec hp.1).2.2.1).sub
      contDiffOn_hitMinus).add contDiffOn_const
  have hwp_sm : ContDiffOn ℝ (⊤ : ℕ∞) wplus Uplus :=
    (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hτp_sm)).mul
      (hh_sm.comp contDiffOn_ordPlus fun _ hp => ordPlus_pos hp.1)
  have hwm_sm : ContDiffOn ℝ (⊤ : ℕ∞) wminus Uminus :=
    (Real.contDiff_exp.comp_contDiffOn
      (contDiffOn_const.mul (contDiffOn_hitMinus.sub
        (hσ_sm.comp contDiffOn_ordMinus fun _ hp => (hitMinus_spec hp.1).2.2.1)))).mul
      (hh_sm.comp contDiffOn_ordMinus fun _ hp => (hitMinus_spec hp.1).2.2.1)
  -- Transition identities on the overlap Uplus ∩ Uminus
  have hoverlap : ∀ p ∈ Uplus ∩ Uminus,
      wplus p = wminus p ∧
        ((hitPlus p < hitMinus p ∧ τminus p = τplus p) ∨
         (hitMinus p < hitPlus p ∧ τminus p = τplus p + 2 * T₀)) := by
    intro p ⟨hpp, hpm⟩
    have hp : p ∈ puncturedPlane := hpp.1
    rcases hitPlus_spec hp with ⟨htp, hmp, hfp⟩
    rcases hitMinus_spec hp with ⟨htm, hmq, hym, hfm⟩
    rcases lt_trichotomy (hitPlus p) (hitMinus p) with hlt | heq | hgt
    · -- Hits Σ_+ first at hitPlus p, then Σ_- at hitPlus p + halfTime (ordPlus p)
      have hy : 0 < ordPlus p := hmp.2
      have hrel_t : hitMinus p = halfTime (ordPlus p) + hitPlus p := by
        refine hitMinus_eq_of_first hp (by linarith [halfTime_pos hy]) ?_ ?_
        · rw [vdpFlow_add_nonneg p (halfTime_pos hy).le htp.le,
              vdpFlow_hitPlus hp, vdpFlow_halfTime hy]
          exact ⟨rfl, neg_lt_zero.mpr (halfMap_pos hy)⟩
        · intro s hs hsm
          by_cases hsp : s ≤ hitPlus p
          · rcases eq_or_lt_of_le hsp with rfl | hslt
            · exact sigmaPlus_disjoint_sigmaMinus.le_bot ⟨hmp, hsm⟩
            · exact hfm s ⟨hs.1, lt_trans hslt hlt⟩ hsm
          · have hgt' : hitPlus p < s := lt_of_not_ge hsp
            have heq : vdpFlow s p = vdpFlow (s - hitPlus p) ![0, ordPlus p] := by
              rw [← vdpFlow_hitPlus hp,
                  ← vdpFlow_add_nonneg p (sub_nonneg.mpr hgt'.le) htp.le, sub_add_cancel]
            rw [heq] at hsm
            have hlt_ht : s - hitPlus p < hitMinus ![0, ordPlus p] := by
              change s - hitPlus p < halfTime (ordPlus p); linarith [hs.2]
            exact (hitMinus_spec (pt_sigmaPlus_mem hy).1).2.2.2 (s - hitPlus p)
              ⟨sub_pos.mpr hgt', hlt_ht⟩ hsm
      have hrel_y : ordMinus p = halfMap (ordPlus p) := by
        have h1 : vdpFlow (hitMinus p) p 1 = -ordMinus p := by rw [hmq]; rfl
        rw [hrel_t, vdpFlow_add_nonneg p (halfTime_pos hy).le htp.le,
            vdpFlow_hitPlus hp, vdpFlow_halfTime hy] at h1
        change -halfMap (ordPlus p) = -ordMinus p at h1
        linarith
      have hσ_eq := hσ_feq (ordPlus p) hy
      have hh_eq := hh_feq (ordPlus p) hy
      have hτ_eq : τminus p = τplus p := by
        dsimp [τminus, τplus]; rw [hrel_t, hrel_y]; linarith
      have hw_eq : wplus p = wminus p := by
        dsimp [wminus, wplus, τplus]
        rw [hrel_t, hrel_y, hh_eq]
        have hexp_arg : α * (halfTime (ordPlus p) + hitPlus p - σ (halfMap (ordPlus p))) =
            -α * (σ (ordPlus p) - hitPlus p) + α * T₀ := by
          have hsub_eq : halfTime (ordPlus p) + hitPlus p - σ (halfMap (ordPlus p)) =
              -(σ (ordPlus p) - hitPlus p) + T₀ := by dsimp [T₀]; linarith [hσ_eq]
          rw [hsub_eq]; ring
        rw [hexp_arg, Real.exp_add]
        linear_combination Real.exp (-α * (σ (ordPlus p) - hitPlus p)) * h (ordPlus p) *
          hexp_μ.symm
      exact ⟨hw_eq, Or.inl ⟨hlt, hτ_eq⟩⟩
    · exfalso
      have hsm : vdpFlow (hitMinus p) p ∈ sigmaMinus := by
        rw [hmq]; exact ⟨rfl, neg_lt_zero.mpr hym⟩
      rw [← heq] at hsm
      exact sigmaPlus_disjoint_sigmaMinus.le_bot ⟨hmp, hsm⟩
    · -- Hits Σ_- first at hitMinus p, then Σ_+ at hitMinus p + halfTime (ordMinus p)
      have hrel_t : hitPlus p = halfTime (ordMinus p) + hitMinus p := by
        have hnf : ∀ s ≥ 0, vdpFlow s ![0, -ordMinus p] = -vdpFlow s ![0, ordMinus p] := by
          intro s hs
          have hneg : (![0, -ordMinus p] : Fin 2 → ℝ) = -![0, ordMinus p] := by
            ext i; fin_cases i <;> simp
          rw [hneg]
          exact vdpFlow_neg _ (lt_of_lt_of_le
            (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) hs)
        refine hitPlus_eq_of_first hp (by linarith [halfTime_pos hym]) ?_ ?_
        · rw [vdpFlow_add_nonneg p (halfTime_pos hym).le htm.le, hmq,
              hnf _ (halfTime_pos hym).le, vdpFlow_halfTime hym]
          exact ⟨by simp, by simp [halfMap_pos hym]⟩
        · intro s hs hsp
          by_cases hsm : s ≤ hitMinus p
          · rcases eq_or_lt_of_le hsm with rfl | hslt
            · have : vdpFlow (hitMinus p) p ∈ sigmaMinus := by
                rw [hmq]; exact ⟨rfl, neg_lt_zero.mpr hym⟩
              exact sigmaPlus_disjoint_sigmaMinus.le_bot ⟨hsp, this⟩
            · exact hfp s ⟨hs.1, lt_trans hslt hgt⟩ hsp
          · have hgt' : hitMinus p < s := lt_of_not_ge hsm
            have heq : vdpFlow s p = -vdpFlow (s - hitMinus p) ![0, ordMinus p] := by
              rw [← hnf _ (sub_nonneg.mpr hgt'.le), ← hmq,
                  ← vdpFlow_add_nonneg p (sub_nonneg.mpr hgt'.le) htm.le, sub_add_cancel]
            rw [heq] at hsp
            have hsp0 : -vdpFlow (s - hitMinus p) ![0, ordMinus p] 0 = 0 := hsp.1
            have hsp1 : 0 < -vdpFlow (s - hitMinus p) ![0, ordMinus p] 1 := hsp.2
            have hsm' : vdpFlow (s - hitMinus p) ![0, ordMinus p] ∈ sigmaMinus :=
              ⟨by linarith, by linarith⟩
            have hlt_ht : s - hitMinus p < hitMinus ![0, ordMinus p] := by
              change s - hitMinus p < halfTime (ordMinus p); linarith [hs.2]
            exact (hitMinus_spec (pt_sigmaPlus_mem hym).1).2.2.2 (s - hitMinus p)
              ⟨sub_pos.mpr hgt', hlt_ht⟩ hsm'
      have hrel_y : ordPlus p = halfMap (ordMinus p) := by
        have hneg : (![0, -ordMinus p] : Fin 2 → ℝ) = -![0, ordMinus p] := by
          ext i; fin_cases i <;> simp
        dsimp [ordPlus]
        rw [hrel_t, vdpFlow_add_nonneg p (halfTime_pos hym).le htm.le, hmq, hneg,
            vdpFlow_neg _ (lt_trans (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _)))
              (halfTime_pos hym)),
            vdpFlow_halfTime hym]
        simp
      have hσ_eq := hσ_feq (ordMinus p) hym
      have hh_eq := hh_feq (ordMinus p) hym
      have hτ_eq : τminus p = τplus p + 2 * T₀ := by
        dsimp [τminus, τplus, T₀]; rw [hrel_t, hrel_y]; linarith
      have hw_eq : wplus p = wminus p := by
        dsimp [wplus, wminus, τplus]
        rw [hrel_t, hrel_y, hh_eq]
        have hexp_arg : -α * (σ (halfMap (ordMinus p)) - (halfTime (ordMinus p) + hitMinus p)) =
            α * (hitMinus p - σ (ordMinus p)) + α * T₀ := by
          have hsub_eq : σ (halfMap (ordMinus p)) - (halfTime (ordMinus p) + hitMinus p) =
              -(hitMinus p - σ (ordMinus p)) - T₀ := by dsimp [T₀]; linarith [hσ_eq]
          rw [hsub_eq]; ring
        rw [hexp_arg, Real.exp_add]
        linear_combination Real.exp (α * (hitMinus p - σ (ordMinus p))) * h (ordMinus p) *
          hexp_μ
      exact ⟨hw_eq, Or.inr ⟨hgt, hτ_eq⟩⟩
  have hpdτ_eq : ∀ p ∈ Uplus ∩ Uminus, ∀ i : Fin 2,
      partialDeriv i τplus p = partialDeriv i τminus p := by
    intro p hp i
    have hopen : IsOpen (Uplus ∩ Uminus) := hUp_open.inter hUm_open
    have hcp : ContinuousAt hitPlus p :=
      (contDiffOn_hitPlus.contDiffAt (hUp_open.mem_nhds hp.1)).continuousAt
    have hcm : ContinuousAt hitMinus p :=
      (contDiffOn_hitMinus.contDiffAt (hUm_open.mem_nhds hp.2)).continuousAt
    rcases (hoverlap p hp).2 with ⟨hlt, _⟩ | ⟨hgt, _⟩
    · have hev : τminus =ᶠ[nhds p] τplus := by
        have hlt_ev : ∀ᶠ q in nhds p, hitPlus q < hitMinus q :=
          ((hcm.sub hcp).eventually (Ioi_mem_nhds (sub_pos.mpr hlt))).mono
            fun q hq => sub_pos.mp hq
        filter_upwards [hopen.mem_nhds hp, hlt_ev] with q hq hqlt
        rcases (hoverlap q hq).2 with ⟨_, he⟩ | ⟨hgt', _⟩
        · exact he
        · linarith
      exact (partialDeriv_congr hev i).symm
    · have hev : τminus =ᶠ[nhds p] fun q => τplus q + 2 * T₀ := by
        have hgt_ev : ∀ᶠ q in nhds p, hitMinus q < hitPlus q :=
          ((hcp.sub hcm).eventually (Ioi_mem_nhds (sub_pos.mpr hgt))).mono
            fun q hq => sub_pos.mp hq
        filter_upwards [hopen.mem_nhds hp, hgt_ev] with q hq hqgt
        rcases (hoverlap q hq).2 with ⟨hlt', _⟩ | ⟨_, he⟩
        · linarith
        · exact he
      rw [partialDeriv_congr hev i]
      have hd : DifferentiableAt ℝ τplus p :=
        (hτp_sm.contDiffAt (hUp_open.mem_nhds hp.1)).differentiableAt (by simp)
      rw [partialDeriv_add hd (differentiableAt_const _)]
      have hc0 : partialDeriv i (fun _ : Fin 2 → ℝ => 2 * T₀) p = 0 := by
        simp [partialDeriv]
      rw [hc0, add_zero]
  -- Global definitions of w and ω
  open Classical in
  let w : (Fin 2 → ℝ) → ℝ := fun p => if p ∈ Uplus then wplus p else wminus p
  open Classical in
  let ω : (Fin 2 → ℝ) → Fin 2 → ℝ := fun p i =>
    if p ∈ Uplus then partialDeriv i τplus p else partialDeriv i τminus p
  have hw_eq_p : ∀ p ∈ Uplus, w p = wplus p := fun p hp => if_pos hp
  have hw_eq_m : ∀ p ∈ Uminus, w p = wminus p := fun p hp => by
    dsimp only [w]
    by_cases hpp : p ∈ Uplus
    · rw [if_pos hpp]; exact (hoverlap p ⟨hpp, hp⟩).1
    · exact if_neg hpp
  have hω_eq_p : ∀ p ∈ Uplus, ∀ i, ω p i = partialDeriv i τplus p := fun p hp _ => if_pos hp
  have hω_eq_m : ∀ p ∈ Uminus, ∀ i, ω p i = partialDeriv i τminus p := fun p hp i => by
    dsimp only [ω]
    by_cases hpp : p ∈ Uplus
    · rw [if_pos hpp]; exact hpdτ_eq p ⟨hpp, hp⟩ i
    · exact if_neg hpp
  -- 1. Smoothness of w and ω
  have hw_sm : ContDiffOn ℝ (⊤ : ℕ∞) w puncturedPlane := by
    intro p hp
    rcases hcover p hp with hpp | hpm
    · exact ((hwp_sm.contDiffAt (hUp_open.mem_nhds hpp)).congr_of_eventuallyEq
        (Filter.mem_of_superset (hUp_open.mem_nhds hpp) hw_eq_p)).contDiffWithinAt
    · exact ((hwm_sm.contDiffAt (hUm_open.mem_nhds hpm)).congr_of_eventuallyEq
        (Filter.mem_of_superset (hUm_open.mem_nhds hpm) hw_eq_m)).contDiffWithinAt
  have hω_sm : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => ω p i) puncturedPlane := by
    intro i p hp
    rcases hcover p hp with hpp | hpm
    · exact (((contDiffOn_partialDeriv hUp_open hτp_sm i).contDiffAt
        (hUp_open.mem_nhds hpp)).congr_of_eventuallyEq
        (Filter.mem_of_superset (hUp_open.mem_nhds hpp) fun q hq =>
          hω_eq_p q hq i)).contDiffWithinAt
    · exact (((contDiffOn_partialDeriv hUm_open hτm_sm i).contDiffAt
        (hUm_open.mem_nhds hpm)).congr_of_eventuallyEq
        (Filter.mem_of_superset (hUm_open.mem_nhds hpm) fun q hq =>
          hω_eq_m q hq i)).contDiffWithinAt
  -- 2. Closedness dω = 0
  have hω_closed : ∀ p ∈ puncturedPlane,
      partialDeriv 0 (fun q => ω q 1) p = partialDeriv 1 (fun q => ω q 0) p := by
    intro p hp
    rcases hcover p hp with hpp | hpm
    · rw [partialDeriv_congr (Filter.mem_of_superset (hUp_open.mem_nhds hpp) fun q hq =>
        hω_eq_p q hq 1),
          partialDeriv_congr (Filter.mem_of_superset (hUp_open.mem_nhds hpp) fun q hq =>
            hω_eq_p q hq 0)]
      exact partialDeriv_comm (hτp_sm.contDiffAt (hUp_open.mem_nhds hpp)) 0 1
    · rw [partialDeriv_congr (Filter.mem_of_superset (hUm_open.mem_nhds hpm) fun q hq =>
        hω_eq_m q hq 1),
          partialDeriv_congr (Filter.mem_of_superset (hUm_open.mem_nhds hpm) fun q hq =>
            hω_eq_m q hq 0)]
      exact partialDeriv_comm (hτm_sm.contDiffAt (hUm_open.mem_nhds hpm)) 0 1
  -- Clean shift lemma on Uplus (positive small t suffices for derivatives along V!)
  have hshift_plus : ∀ p ∈ Uplus, ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
      hitPlus (vdpFlow t p) = hitPlus p - t ∧ ordPlus (vdpFlow t p) = ordPlus p := by
    intro p hpp
    rcases hitPlus_spec hpp.1 with ⟨ht₀, hm₀, hf₀⟩
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
    have htp : vdpFlow t p ∈ puncturedPlane := vdpFlow_ne_zero hpp.1 ht.1.le
    have hsub_pos : 0 < hitPlus p - t := sub_pos.mpr ht.2
    have hhit : hitPlus (vdpFlow t p) = hitPlus p - t := by
      refine hitPlus_eq_of_first htp hsub_pos ?_ ?_
      · rw [← vdpFlow_add_nonneg p hsub_pos.le ht.1.le, sub_add_cancel]; exact hm₀
      · intro s hs hsm
        rw [← vdpFlow_add_nonneg p hs.1.le ht.1.le] at hsm
        exact hf₀ (s + t) ⟨by linarith [hs.1, ht.1], by linarith [hs.2]⟩ hsm
    exact ⟨hhit, by
      simp only [ordPlus, hhit, ← vdpFlow_add_nonneg p hsub_pos.le ht.1.le, sub_add_cancel]⟩
  have hshift_minus : ∀ p ∈ Uminus, ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
      hitMinus (vdpFlow t p) = hitMinus p - t ∧ ordMinus (vdpFlow t p) = ordMinus p := by
    intro p hpm
    have hnp : -p ∈ Uplus := ⟨neg_ne_zero.mpr hpm.1, fun h =>
      hpm.2 ((mem_sigmaMinus_iff_neg p).mpr h)⟩
    filter_upwards [self_mem_nhdsWithin, hshift_plus (-p) hnp] with t (ht : 0 < t) hsp
    have hnf : vdpFlow t (-p) = -vdpFlow t p :=
      vdpFlow_neg p (lt_trans (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) ht)
    simp only [hitMinus, ordMinus, ← hnf]
    exact hsp
  have vdp_eq_field : vdpField = vdp := rfl
  -- Helper extracting directional derivative ∑ i, ∂_i f p * vdpField p i from t → 0⁺ along flow
  have lie_deriv : ∀ (f : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ) (c : ℝ),
      DifferentiableAt ℝ f p →
      HasDerivWithinAt (fun t => f (vdpFlow t p)) c (Ioi 0) 0 →
      ∑ i : Fin 2, partialDeriv i f p * vdpField p i = c := by
    intro f p c hfd hright
    have hfl0 : HasDerivAt (fun t => vdpFlow t p) (vdpField p) 0 := by
      rw [vdp_eq_field]
      simpa only [vdpFlow_zero] using
        hasDerivAt_vdpFlow p (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _)))
    have hfull : HasDerivAt (fun t => f (vdpFlow t p))
        (∑ i : Fin 2, partialDeriv i f p * vdpField p i) 0 := by
      have hf0 : DifferentiableAt ℝ f (vdpFlow 0 p) := by rwa [vdpFlow_zero]
      have hc := hasDerivAt_comp_fin2 (f := f) (γ := fun t => vdpFlow t p) hf0 hfl0
      simpa only [vdpFlow_zero] using hc
    have h1 := (hfull.hasDerivWithinAt (s := Ioi 0)).derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))
    have h2 := hright.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))
    exact h1.symm.trans h2
  -- 3. ω(V) = 1
  have hωV : ∀ p ∈ puncturedPlane, ∑ i : Fin 2, ω p i * vdpField p i = 1 := by
    intro p hp
    rcases hcover p hp with hpp | hpm
    · simp_rw [hω_eq_p p hpp]
      refine lie_deriv τplus p 1
        ((hτp_sm.contDiffAt (hUp_open.mem_nhds hpp)).differentiableAt (by simp)) ?_
      have hev : (fun t => τplus (vdpFlow t p)) =ᶠ[nhdsWithin 0 (Ioi 0)]
          (fun t => τplus p + t) := by
        filter_upwards [hshift_plus p hpp] with t ⟨hh, ho⟩
        dsimp [τplus]; rw [hh, ho]; ring
      exact (((hasDerivAt_id (0 : ℝ)).const_add (τplus p)).hasDerivWithinAt).congr_of_eventuallyEq
        hev (by simp [vdpFlow_zero])
    · simp_rw [hω_eq_m p hpm]
      refine lie_deriv τminus p 1
        ((hτm_sm.contDiffAt (hUm_open.mem_nhds hpm)).differentiableAt (by simp)) ?_
      have hev : (fun t => τminus (vdpFlow t p)) =ᶠ[nhdsWithin 0 (Ioi 0)]
          (fun t => τminus p + t) := by
        filter_upwards [hshift_minus p hpm] with t ⟨hh, ho⟩
        dsimp [τminus]; rw [hh, ho]; ring
      exact (((hasDerivAt_id (0 : ℝ)).const_add (τminus p)).hasDerivWithinAt).congr_of_eventuallyEq
        hev (by simp [vdpFlow_zero])
  -- 4. dw(V) = -α * w
  have hwV : ∀ p ∈ puncturedPlane,
      ∑ i : Fin 2, partialDeriv i w p * vdpField p i = -α * w p := by
    intro p hp
    refine lie_deriv w p (-α * w p)
      ((hw_sm.contDiffAt (isOpen_compl_singleton.mem_nhds hp)).differentiableAt (by simp)) ?_
    rcases hcover p hp with hpp | hpm
    · have hfl_c : ContinuousAt (fun t => vdpFlow t p) 0 :=
        (hasDerivAt_vdpFlow p (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _)))).continuousAt
      have hin : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), vdpFlow t p ∈ Uplus :=
        nhdsWithin_le_nhds (hfl_c.eventually
          (hUp_open.mem_nhds (by simpa only [vdpFlow_zero] using hpp)))
      have hev : (fun t => w (vdpFlow t p)) =ᶠ[nhdsWithin 0 (Ioi 0)]
          (fun t => Real.exp (-α * t) * w p) := by
        filter_upwards [hin, hshift_plus p hpp] with t htin ⟨hh, ho⟩
        rw [hw_eq_p _ htin, hw_eq_p p hpp]
        dsimp [wplus, τplus]; rw [hh, ho]
        have : -α * (σ (ordPlus p) - (hitPlus p - t)) = -α * t + -α * (σ (ordPlus p) - hitPlus p) :=
          by ring
        rw [this, Real.exp_add]; ring
      have hd : HasDerivAt (fun t => Real.exp (-α * t) * w p) (-α * w p) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => -α * t) (-α) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-α)
        simpa using h1.exp.mul_const (w p)
      exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [vdpFlow_zero])
    · have hfl_c : ContinuousAt (fun t => vdpFlow t p) 0 :=
        (hasDerivAt_vdpFlow p (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _)))).continuousAt
      have hin : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), vdpFlow t p ∈ Uminus :=
        nhdsWithin_le_nhds (hfl_c.eventually
          (hUm_open.mem_nhds (by simpa only [vdpFlow_zero] using hpm)))
      have hev : (fun t => w (vdpFlow t p)) =ᶠ[nhdsWithin 0 (Ioi 0)]
          (fun t => Real.exp (-α * t) * w p) := by
        filter_upwards [hin, hshift_minus p hpm] with t htin ⟨hh, ho⟩
        rw [hw_eq_m _ htin, hw_eq_m p hpm]
        dsimp [wminus]; rw [hh, ho]
        have : α * (hitMinus p - t - σ (ordMinus p)) = -α * t + α * (hitMinus p - σ (ordMinus p)) :=
          by ring
        rw [this, Real.exp_add]; ring
      have hd : HasDerivAt (fun t => Real.exp (-α * t) * w p) (-α * w p) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => -α * t) (-α) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-α)
        simpa using h1.exp.mul_const (w p)
      exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [vdpFlow_zero])
  -- 5. Nonvanishing wedge dw ∧ ω ≠ 0 everywhere on puncturedPlane
  have ord_wedge_ne : ∀ (p : Fin 2 → ℝ), p ∈ Uplus →
      partialDeriv 0 ordPlus p * partialDeriv 1 τplus p -
        partialDeriv 1 ordPlus p * partialDeriv 0 τplus p ≠ 0 := by
    intro p hpp hdet0
    let T := hitPlus p
    have hT : 0 < T := (hitPlus_spec hpp.1).1
    let Dp : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := fderiv ℝ (fun q => vdpFlow T q) p
    -- Differentiating q ↦ vdpFlow (hitPlus q) q 1 = ordPlus q at p gives fderiv ordPlus p u = (Dp
    -- u) 1!
    have hord_fd : ∀ u : Fin 2 → ℝ, fderiv ℝ ordPlus p u = (Dp u) 1 := by
      intro u
      let F2 : ℝ × (Fin 2 → ℝ) → Fin 2 → ℝ := fun tp => vdpFlow tp.1 tp.2
      have hF2_d : DifferentiableAt ℝ F2 (T, p) :=
        (contDiffAt_vdpFlow hT.le p).differentiableAt (by simp)
      have hs_d : DifferentiableAt ℝ hitPlus p :=
        (contDiffOn_hitPlus.contDiffAt (hUp_open.mem_nhds hpp)).differentiableAt (by simp)
      have hcomp : HasFDerivAt (fun q => F2 (hitPlus q, q))
          ((fderiv ℝ F2 (T, p)).comp ((fderiv ℝ hitPlus p).prod (ContinuousLinearMap.id ℝ _))) p :=
        HasFDerivAt.comp (g := F2) (f := fun q => (hitPlus q, q))
          p hF2_d.hasFDerivAt (hs_d.hasFDerivAt.prodMk (hasFDerivAt_id p))
      have hproj1 : HasFDerivAt (fun r : Fin 2 → ℝ => r 1)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2))
          (F2 (hitPlus p, p)) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)).hasFDerivAt
      have hcomp1 : HasFDerivAt ordPlus
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)).comp
            ((fderiv ℝ F2 (T, p)).comp
              ((fderiv ℝ hitPlus p).prod (ContinuousLinearMap.id ℝ _)))) p := by
        change HasFDerivAt (fun x => F2 (hitPlus x, x) 1) _ p
        exact hproj1.comp p hcomp
      rw [hcomp1.fderiv]
      change (fderiv ℝ F2 (T, p) (fderiv ℝ hitPlus p u, u)) 1 = (Dp u) 1
      have hpair : (fderiv ℝ hitPlus p u, u) =
          (fderiv ℝ hitPlus p u) • ((1 : ℝ), (0 : Fin 2 → ℝ)) + (0, u) := by
        ext <;> simp
      have ht_part : fderiv ℝ F2 (T, p) (1, 0) = vdp (vdpFlow T p) := by
        have h1 : HasDerivAt (fun t => F2 (t, p)) (fderiv ℝ F2 (T, p) (1, 0)) T :=
          by simpa [Function.comp_def] using
            hF2_d.hasFDerivAt.comp_hasDerivAt T
              ((hasDerivAt_id' T).prodMk (hasDerivAt_const T p))
        exact h1.unique (hasDerivAt_vdpFlow p
          (lt_trans (neg_lt_zero.mpr (localStep_pos _ (norm_nonneg _))) hT))
      have hp_part : fderiv ℝ F2 (T, p) (0, u) = Dp u := by
        have h1 : HasFDerivAt (fun q => F2 (T, q))
            ((fderiv ℝ F2 (T, p)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ))) p :=
          hF2_d.hasFDerivAt.comp p ((hasFDerivAt_const T p).prodMk (hasFDerivAt_id p))
        change (fderiv ℝ F2 (T, p)) (0, u) = fderiv ℝ (fun q => F2 (T, q)) p u
        rw [h1.fderiv]; rfl
      rw [hpair, map_add, map_smul, ht_part, hp_part, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hv1 : vdp (vdpFlow T p) 1 = 0 := by
        rw [vdpFlow_hitPlus hpp.1]; simp [vdp]
      rw [hv1, mul_zero, zero_add]
    -- Choose u₁ = vdpField p and u₂ with Dp u₂ = ![0, 1]
    let u₁ : Fin 2 → ℝ := vdpField p
    rcases (fderiv_vdpFlow_bijective hT.le p).2 ![0, 1] with ⟨u₂, hu₂⟩
    have ha₁ : fderiv ℝ ordPlus p u₁ = 0 := by
      rw [fderiv_apply_fin2]
      refine lie_deriv ordPlus p 0
        ((contDiffOn_ordPlus.contDiffAt (hUp_open.mem_nhds hpp)).differentiableAt (by simp)) ?_
      have hev : (fun t => ordPlus (vdpFlow t p)) =ᶠ[nhdsWithin 0 (Ioi 0)] fun _ => ordPlus p := by
        filter_upwards [hshift_plus p hpp] with t ⟨_, ho⟩ using ho
      exact (hasDerivAt_const (0 : ℝ) (ordPlus p)).hasDerivWithinAt.congr_of_eventuallyEq
        hev (by simp [vdpFlow_zero])
    have hb₁ : fderiv ℝ τplus p u₁ = 1 := by
      rw [fderiv_apply_fin2]
      simpa only [hω_eq_p p hpp] using hωV p hpp.1
    have ha₂ : fderiv ℝ ordPlus p u₂ = 1 := by rw [hord_fd u₂, hu₂]; simp
    have hbilin : fderiv ℝ ordPlus p u₁ * fderiv ℝ τplus p u₂ -
        fderiv ℝ ordPlus p u₂ * fderiv ℝ τplus p u₁ =
        (partialDeriv 0 ordPlus p * partialDeriv 1 τplus p -
          partialDeriv 1 ordPlus p * partialDeriv 0 τplus p) *
          (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) := by
      simp only [fderiv_apply_fin2, Fin.sum_univ_two]; ring
    rw [ha₁, hb₁, ha₂, hdet0] at hbilin
    linarith
  have hdet : ∀ p ∈ puncturedPlane,
      partialDeriv 0 w p * ω p 1 - partialDeriv 1 w p * ω p 0 ≠ 0 := by
    intro p hp
    rcases hcover p hp with hpp | hpm
    · have hw_ev : w =ᶠ[nhds p] wplus :=
        Filter.mem_of_superset (hUp_open.mem_nhds hpp) hw_eq_p
      simp only [partialDeriv_congr hw_ev, hω_eq_p p hpp]
      have hτd : DifferentiableAt ℝ τplus p :=
        (hτp_sm.contDiffAt (hUp_open.mem_nhds hpp)).differentiableAt (by simp)
      have hod : DifferentiableAt ℝ ordPlus p :=
        (contDiffOn_ordPlus.contDiffAt (hUp_open.mem_nhds hpp)).differentiableAt (by simp)
      have hhd : DifferentiableAt ℝ h (ordPlus p) :=
        (hh_sm.contDiffAt (isOpen_Ioi.mem_nhds (ordPlus_pos hp))).differentiableAt (by simp)
      have hexpd : ∀ i, partialDeriv i (fun q => Real.exp (-α * τplus q)) p =
          Real.exp (-α * τplus p) * (-α * partialDeriv i τplus p) := fun i => by
        have h1 : HasFDerivAt (fun q => Real.exp (-α * τplus q))
            (Real.exp (-α * τplus p) • (-α • fderiv ℝ τplus p)) p :=
          HasDerivAt.comp_hasFDerivAt (h₂ := Real.exp) (f := fun q => -α * τplus q)
            p (Real.hasDerivAt_exp (-α * τplus p)) (hτd.hasFDerivAt.const_mul (-α))
        change fderiv ℝ (fun q => Real.exp (-α * τplus q)) p (Pi.single i 1) = _
        rw [h1.fderiv]; change Real.exp (-α * τplus p) * (-α * partialDeriv i τplus p) = _; rfl
      have hhod : ∀ i, partialDeriv i (fun q => h (ordPlus q)) p =
          deriv h (ordPlus p) * partialDeriv i ordPlus p := fun i => by
        have h1 : HasFDerivAt (fun q => h (ordPlus q))
            (deriv h (ordPlus p) • fderiv ℝ ordPlus p) p :=
          hhd.hasDerivAt.comp_hasFDerivAt p hod.hasFDerivAt
        change fderiv ℝ (fun q => h (ordPlus q)) p (Pi.single i 1) = _
        rw [h1.fderiv]; rfl
      have hexp_diff : DifferentiableAt ℝ (fun q => Real.exp (-α * τplus q)) p :=
        (hτd.const_mul (-α)).exp
      have hho_diff : DifferentiableAt ℝ (fun q => h (ordPlus q)) p :=
        (hhd.hasDerivAt.comp_hasFDerivAt p hod.hasFDerivAt).differentiableAt
      have hw_pd : ∀ i, partialDeriv i wplus p =
          Real.exp (-α * τplus p) *
            (deriv h (ordPlus p) * partialDeriv i ordPlus p -
              α * h (ordPlus p) * partialDeriv i τplus p) := fun i => by
        dsimp [wplus]
        rw [partialDeriv_mul hexp_diff hho_diff, hexpd i, hhod i]; ring
      rw [hw_pd 0, hw_pd 1]
      have hsimp :
          Real.exp (-α * τplus p) *
              (deriv h (ordPlus p) * partialDeriv 0 ordPlus p -
                α * h (ordPlus p) * partialDeriv 0 τplus p) * partialDeriv 1 τplus p -
            Real.exp (-α * τplus p) *
              (deriv h (ordPlus p) * partialDeriv 1 ordPlus p -
                α * h (ordPlus p) * partialDeriv 1 τplus p) * partialDeriv 0 τplus p =
          Real.exp (-α * τplus p) * deriv h (ordPlus p) *
            (partialDeriv 0 ordPlus p * partialDeriv 1 τplus p -
              partialDeriv 1 ordPlus p * partialDeriv 0 τplus p) := by ring
      rw [hsimp]
      exact mul_ne_zero
        (mul_ne_zero (Real.exp_pos _).ne' (hh_dpos _ (ordPlus_pos hp)).ne')
        (ord_wedge_ne p hpp)
    · -- Reduce p ∈ Uminus to -p ∈ Uplus via τminus(q) = τplus(-q) + T₀, ordMinus(q) = ordPlus(-q)!
      have hnp : -p ∈ Uplus :=
        ⟨neg_ne_zero.mpr hp, fun h => hpm.2 ((mem_sigmaMinus_iff_neg p).mpr h)⟩
      have hw_ev : w =ᶠ[nhds p] wminus :=
        Filter.mem_of_superset (hUm_open.mem_nhds hpm) hw_eq_m
      simp only [partialDeriv_congr hw_ev, hω_eq_m p hpm]
      have neg_pd : ∀ (f : (Fin 2 → ℝ) → ℝ) (i : Fin 2),
          DifferentiableAt ℝ f (-p) →
          partialDeriv i (fun q => f (-q)) p = -partialDeriv i f (-p) := by
        intro f i hfd
        have h1 : HasFDerivAt (fun q => f (-q)) (-(fderiv ℝ f (-p))) p := by
          have hneg_fd : HasFDerivAt (fun q : Fin 2 → ℝ => -q)
              (-(ContinuousLinearMap.id ℝ (Fin 2 → ℝ))) p := (hasFDerivAt_id p).neg
          have hc := HasFDerivAt.comp (g := f) (f := fun q : Fin 2 → ℝ => -q)
            p hfd.hasFDerivAt hneg_fd
          refine hc.congr_fderiv ?_; ext v; simp
        change fderiv ℝ (fun q => f (-q)) p (Pi.single i 1) = _
        rw [h1.fderiv]; rfl
      have hτp_d : DifferentiableAt ℝ τplus (-p) :=
        (hτp_sm.contDiffAt (hUp_open.mem_nhds hnp)).differentiableAt (by simp)
      have hwp_d : DifferentiableAt ℝ wplus (-p) :=
        (hwp_sm.contDiffAt (hUp_open.mem_nhds hnp)).differentiableAt (by simp)
      have hτm_eq : τminus = fun q => τplus (-q) + T₀ := by
        ext q; dsimp [τminus, τplus, ordMinus, hitMinus]
      have hwm_eq : wminus = fun q => wplus (-q) := by
        ext q; dsimp [wminus, wplus, τplus, ordMinus, hitMinus]; congr 2; ring
      have hτm_pd : ∀ i, partialDeriv i τminus p = -partialDeriv i τplus (-p) := fun i => by
        have hdn : DifferentiableAt ℝ (fun q => τplus (-q)) p :=
          DifferentiableAt.comp (g := τplus) (f := fun q : Fin 2 → ℝ => -q)
            p hτp_d differentiableAt_id.neg
        rw [hτm_eq, partialDeriv_add hdn (differentiableAt_const _), neg_pd τplus i hτp_d]
        have hc0 : partialDeriv i (fun _ : Fin 2 → ℝ => T₀) p = 0 := by simp [partialDeriv]
        rw [hc0, add_zero]
      have hwm_pd : ∀ i, partialDeriv i wminus p = -partialDeriv i wplus (-p) := fun i => by
        rw [hwm_eq, neg_pd wplus i hwp_d]
      rw [hwm_pd 0, hwm_pd 1, hτm_pd 0, hτm_pd 1]
      have hsame : (-partialDeriv 0 wplus (-p)) * (-partialDeriv 1 τplus (-p)) -
          (-partialDeriv 1 wplus (-p)) * (-partialDeriv 0 τplus (-p)) =
          partialDeriv 0 wplus (-p) * partialDeriv 1 τplus (-p) -
            partialDeriv 1 wplus (-p) * partialDeriv 0 τplus (-p) := by ring
      rw [hsame]
      -- Compute wedge of (wplus, τplus) at -p ∈ Uplus
      have hod : DifferentiableAt ℝ ordPlus (-p) :=
        (contDiffOn_ordPlus.contDiffAt (hUp_open.mem_nhds hnp)).differentiableAt (by simp)
      have hhd : DifferentiableAt ℝ h (ordPlus (-p)) :=
        (hh_sm.contDiffAt (isOpen_Ioi.mem_nhds (ordPlus_pos hnp.1))).differentiableAt (by simp)
      have hexp_diff : DifferentiableAt ℝ (fun q => Real.exp (-α * τplus q)) (-p) :=
        (hτp_d.const_mul (-α)).exp
      have hho_diff : DifferentiableAt ℝ (fun q => h (ordPlus q)) (-p) :=
        (hhd.hasDerivAt.comp_hasFDerivAt (-p) hod.hasFDerivAt).differentiableAt
      have hw_pd : ∀ i, partialDeriv i wplus (-p) =
          Real.exp (-α * τplus (-p)) *
            (deriv h (ordPlus (-p)) * partialDeriv i ordPlus (-p) -
              α * h (ordPlus (-p)) * partialDeriv i τplus (-p)) := fun i => by
        have h1 : HasFDerivAt (fun q => Real.exp (-α * τplus q))
            (Real.exp (-α * τplus (-p)) • (-α • fderiv ℝ τplus (-p))) (-p) :=
          HasDerivAt.comp_hasFDerivAt (h₂ := Real.exp) (f := fun q => -α * τplus q)
            (-p) (Real.hasDerivAt_exp (-α * τplus (-p)))
            (hτp_d.hasFDerivAt.const_mul (-α))
        have h2 : HasFDerivAt (fun q => h (ordPlus q))
            (deriv h (ordPlus (-p)) • fderiv ℝ ordPlus (-p)) (-p) :=
          hhd.hasDerivAt.comp_hasFDerivAt (-p) hod.hasFDerivAt
        dsimp [wplus]
        rw [partialDeriv_mul hexp_diff hho_diff]
        have he1 : partialDeriv i (fun q => Real.exp (-α * τplus q)) (-p) =
            Real.exp (-α * τplus (-p)) * (-α * partialDeriv i τplus (-p)) := by
          change fderiv ℝ (fun q => Real.exp (-α * τplus q)) (-p) (Pi.single i 1) = _
          rw [h1.fderiv]; rfl
        have he2 : partialDeriv i (fun q => h (ordPlus q)) (-p) =
            deriv h (ordPlus (-p)) * partialDeriv i ordPlus (-p) := by
          change fderiv ℝ (fun q => h (ordPlus q)) (-p) (Pi.single i 1) = _
          rw [h2.fderiv]; rfl
        rw [he1, he2]; ring
      rw [hw_pd 0, hw_pd 1]
      have hsimp :
          Real.exp (-α * τplus (-p)) *
              (deriv h (ordPlus (-p)) * partialDeriv 0 ordPlus (-p) -
                α * h (ordPlus (-p)) * partialDeriv 0 τplus (-p)) * partialDeriv 1 τplus (-p) -
            Real.exp (-α * τplus (-p)) *
              (deriv h (ordPlus (-p)) * partialDeriv 1 ordPlus (-p) -
                α * h (ordPlus (-p)) * partialDeriv 1 τplus (-p)) * partialDeriv 0 τplus (-p) =
          Real.exp (-α * τplus (-p)) * deriv h (ordPlus (-p)) *
            (partialDeriv 0 ordPlus (-p) * partialDeriv 1 τplus (-p) -
              partialDeriv 1 ordPlus (-p) * partialDeriv 0 τplus (-p)) := by ring
      rw [hsimp]
      exact mul_ne_zero
        (mul_ne_zero (Real.exp_pos _).ne' (hh_dpos _ (ordPlus_pos hnp.1)).ne')
        (ord_wedge_ne (-p) hnp)
  exact ⟨α, w, ω, hα, hw_sm, hω_sm, hω_closed, hdet, hwV, hωV⟩

end LienardAndGlue

end OMA.P_mo_160945

theorem OMA.solution : type_of% @OMA.S_mo_160945.main := by
  rcases OMA.P_mo_160945.exists_vdp_hyperbolic_coframe with
    ⟨α, w, ω, hα, hw, hω, hcl, hdet, hwV, hωV⟩
  exact OMA.P_mo_160945.hyperbolic_metric_of_coframe α hα w ω hw hω hcl hdet hwV hωV
