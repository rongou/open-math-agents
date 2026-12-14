import OMAStatements.S_mo_421532

/-
Crux (Ricci covariance in coordinates). For every n : ℕ, every open U V ⊆
Coordinates n, every G : Coordinates n → Matrix (Fin n) (Fin n) ℝ smooth on V
with G(y) symmetric and invertible for every y ∈ V, and every
F : Coordinates n → Coordinates n smooth on U with F(U) ⊆ V and DF(w)
invertible for every w ∈ U, let J(w) be the matrix of DF(w) in the basis
eᵢ = Pi.single i 1, and let H(w) = J(w)ᵀ * G(F(w)) * J(w).
Then for all z ∈ U and i j : Fin n,
  ricci H z i j = ∑ a, ∑ b, ricci G (F z) a b * J z a i * J z b j.
-/

open scoped Manifold ContDiff BigOperators Matrix
open Set
open OMA.S_mo_421532

namespace OMA.MO421532

-- The two connection coefficients are related by a change of frame J.
-- Differentiating the two frame equations and subtracting gives curvature covariance.
private theorem curvature_change_frame {R : Type*} [Ring R]
    (J Bi Bj Ci Cj Ji Jj dBi dBj dCi dCj : R)
    (hi : J * Bi = Ji + Ci * J) (hj : J * Bj = Jj + Cj * J)
    (hdj : Ji * Bj + J * dBj = dCj * J + Cj * Ji +
        (Jj * Bi + J * dBi - (dCi * J + Ci * Jj))) :
    J * (dBj - dBi + Bi * Bj - Bj * Bi) =
      (dCj - dCi + Ci * Cj - Cj * Ci) * J := by
  calc
    _ = (Ji * Bj + J * dBj - (Jj * Bi + J * dBi)) +
        (J * Bi - Ji) * Bj - (J * Bj - Jj) * Bi := by noncomm_ring
    _ = (dCj * J + Cj * Ji - (dCi * J + Ci * Jj)) +
        (Ci * J) * Bj - (Cj * J) * Bi := by
      rw [hdj]
      conv_lhs =>
        congr
        · congr
          · skip
          · rw [hi, add_sub_cancel_left]
        · rw [hj, add_sub_cancel_left]
      noncomm_ring
    _ = (dCj * J + Cj * Ji - (dCi * J + Ci * Jj)) +
        Ci * (Ji * 0 + (Jj + Cj * J)) - Cj * (Ji + Ci * J) := by
      rw [mul_assoc Ci J Bj, mul_assoc Cj J Bi, hi, hj, mul_zero, zero_add]
    _ = _ := by noncomm_ring

open scoped Matrix.Norms.Operator

private abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private noncomputable def md {n : ℕ} (A : Coordinates n → Sq n)
    (z : Coordinates n) (i : Fin n) : Sq n :=
  fderiv ℝ A z (Pi.single i 1)

private noncomputable def matEntry {n : ℕ} (i j : Fin n) : Sq n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (Matrix.entryLinearMap ℝ ℝ i j)

private theorem matEntry_apply {n : ℕ} (i j : Fin n) (A : Sq n) :
    matEntry i j A = A i j := rfl

private theorem md_entry {n : ℕ} {A : Coordinates n → Sq n}
    {z : Coordinates n} (hA : DifferentiableAt ℝ A z) (i k l : Fin n) :
    md A z i k l = coordinateDerivative i (fun w ↦ A w k l) z := by
  have hd := (matEntry k l).hasFDerivAt.comp z hA.hasFDerivAt
  simp only [Function.comp_def, matEntry_apply] at hd
  rw [coordinateDerivative, hd.fderiv]
  rfl

private theorem md_mul {n : ℕ} {A B : Coordinates n → Sq n} {z : Coordinates n}
    (hA : DifferentiableAt ℝ A z) (hB : DifferentiableAt ℝ B z) (i : Fin n) :
    md (fun w ↦ A w * B w) z i = md A z i * B z + A z * md B z i := by
  have h := congrArg (fun L : Coordinates n →L[ℝ] Sq n ↦ L (Pi.single i 1))
    (fderiv_fun_mul' hA hB)
  change md (fun w ↦ A w * B w) z i = A z * md B z i + md A z i * B z at h
  exact h.trans (add_comm _ _)

private theorem md_add {n : ℕ} {A B : Coordinates n → Sq n} {z : Coordinates n}
    (hA : DifferentiableAt ℝ A z) (hB : DifferentiableAt ℝ B z) (i : Fin n) :
    md (fun w ↦ A w + B w) z i = md A z i + md B z i := by
  exact congrArg (fun L : Coordinates n →L[ℝ] Sq n ↦ L (Pi.single i 1))
    (fderiv_fun_add hA hB)

private theorem md_comp {n : ℕ} {A : Coordinates n → Sq n}
    {F : Coordinates n → Coordinates n} {z : Coordinates n}
    (hA : DifferentiableAt ℝ A (F z)) (hF : DifferentiableAt ℝ F z) (i : Fin n) :
    md (A ∘ F) z i = fderiv ℝ A (F z) (fderiv ℝ F z (Pi.single i 1)) := by
  exact congrArg (fun L : Coordinates n →L[ℝ] Sq n ↦ L (Pi.single i 1))
    (fderiv_comp z hA hF)

private noncomputable def matTranspose {n : ℕ} : Sq n →L[ℝ] Sq n :=
  LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap

private theorem md_transpose {n : ℕ} {A : Coordinates n → Sq n} {z : Coordinates n}
    (hA : DifferentiableAt ℝ A z) (i : Fin n) :
    md (fun w ↦ (A w)ᵀ) z i = (md A z i)ᵀ := by
  have hd := (matTranspose (n := n)).hasFDerivAt.comp z hA.hasFDerivAt
  change HasFDerivAt (fun w ↦ (A w)ᵀ)
    (matTranspose.comp (fderiv ℝ A z)) z at hd
  rw [md, hd.fderiv]
  rfl

private noncomputable def jacMap {n : ℕ} : (Coordinates n →L[ℝ] Coordinates n) →L[ℝ] Sq n :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toMatrix').toLinearMap.comp (ContinuousLinearMap.coeLM ℝ))

private noncomputable def jac {n : ℕ} (F : Coordinates n → Coordinates n)
    (z : Coordinates n) : Sq n := jacMap (fderiv ℝ F z)

private theorem jac_apply {n : ℕ} (F : Coordinates n → Coordinates n)
    (z : Coordinates n) (a i : Fin n) : jac F z a i = fderiv ℝ F z (Pi.single i 1) a := by
  change LinearMap.toMatrix' (fderiv ℝ F z).toLinearMap a i = _
  rw [LinearMap.toMatrix'_apply]
  rfl

private theorem jac_smooth {n : ℕ} {F : Coordinates n → Coordinates n} {z : Coordinates n}
    (hF : ContDiffAt ℝ ∞ F z) : ContDiffAt ℝ ∞ (jac F) z :=
  jacMap.contDiff.contDiffAt.comp z (hF.fderiv_right (by simp))

private theorem md_jac_symm {n : ℕ} {F : Coordinates n → Coordinates n} {z : Coordinates n}
    (hF : ContDiffAt ℝ ∞ F z) (a i j : Fin n) :
    md (jac F) z i a j = md (jac F) z j a i := by
  have hd := jacMap.hasFDerivAt.comp z
    (hF.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).differentiableAt_one.hasFDerivAt
  change HasFDerivAt (jac F) (jacMap.comp (fderiv ℝ (fderiv ℝ F) z)) z at hd
  simp only [md, hd.fderiv, ContinuousLinearMap.comp_apply]
  have hj (L : Coordinates n →L[ℝ] Coordinates n) (b k : Fin n) :
      jacMap L b k = L (Pi.single k 1) b := by
    change LinearMap.toMatrix' L.toLinearMap b k = _
    rw [LinearMap.toMatrix'_apply]
    rfl
  simp only [hj]
  exact congrFun ((hF.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).eq _ _) a

private theorem inverse_smooth {n : ℕ} {A : Coordinates n → Sq n} {z : Coordinates n}
    (hA : ContDiffAt ℝ ∞ A z) (h : IsUnit (A z).det) :
    ContDiffAt ℝ ∞ (fun w ↦ (A w)⁻¹) z := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (A z)).mpr h
  have hInv := contDiffAt_ringInverse (n := ∞) ℝ u
  rw [hu] at hInv
  simpa only [Matrix.nonsing_inv_eq_ringInverse, Function.comp_def] using hInv.comp z hA

private theorem contract_curvature {n : ℕ} (J : Sq n)
    (R S : Fin n → Fin n → Sq n) (hJ : IsUnit J.det)
    (hR : ∀ p q, J * S p q = (∑ a : Fin n, ∑ b : Fin n, (J a p * J b q) • R a b) * J)
    (i j : Fin n) :
    (∑ k : Fin n, S k j k i) =
      ∑ a : Fin n, ∑ b : Fin n, (∑ k : Fin n, R k b k a) * J a i * J b j := by
  let L : Sq n := fun k p ↦ S p j k i
  let K : Sq n := fun k a ↦ ∑ c : Fin n, ∑ b : Fin n, R a b k c * J b j * J c i
  have hLK : J * L = K * J := by
    ext k p
    have hp := congrArg (fun A : Sq n ↦ A k i) (hR p j)
    change (J * S p j) k i = _ at hp
    change (J * S p j) k i = (K * J) k p
    rw [hp]
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, K]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change (∑ c : Fin n, ∑ b : Fin n, J a p * J b j * R a b k c * J c i) =
      (∑ c : Fin n, ∑ b : Fin n, R a b k c * J b j * J c i) * J a p
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have htr : L.trace = K.trace := by
    calc
      L.trace = ((J⁻¹ * J) * L).trace := by rw [Matrix.nonsing_inv_mul J hJ, one_mul]
      _ = (J⁻¹ * (K * J)).trace := by rw [Matrix.mul_assoc, hLK]
      _ = K.trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (J⁻¹ * K) J,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv J hJ, one_mul]
  change L.trace = _
  rw [htr]
  simp only [Matrix.trace, Matrix.diag, K]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private noncomputable def koszul {n : ℕ} (d : Fin n → Sq n) (i : Fin n) : Sq n :=
  fun l j ↦ d i j l + d j i l - d l i j

private noncomputable def conn {n : ℕ} (G : Coordinates n → Sq n)
    (z : Coordinates n) (i : Fin n) : Sq n :=
  fun k j ↦ christoffel G z k i j

private theorem conn_torsion_of_symm {n : ℕ} {G : Coordinates n → Sq n}
    {z : Coordinates n} (hG : ∀ᶠ w in nhds z, (G w)ᵀ = G w)
    (k i j : Fin n) : conn G z i k j = conn G z j k i := by
  unfold conn christoffel
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have e : (fun w ↦ G w i j) =ᶠ[nhds z] (fun w ↦ G w j i) :=
    hG.mono fun w hw ↦ (congrArg (fun A : Sq n ↦ A i j) hw).symm
  rw [show coordinateDerivative l (fun w ↦ G w i j) z =
      coordinateDerivative l (fun w ↦ G w j i) z by
    exact congrArg (fun L : Coordinates n →L[ℝ] ℝ ↦ L (Pi.single l 1)) e.fderiv_eq]
  ring

private theorem conn_eq {n : ℕ} {G : Coordinates n → Sq n}
    {z : Coordinates n} (hG : DifferentiableAt ℝ G z) (i : Fin n) :
    conn G z i = (1 / 2 : ℝ) • ((G z)⁻¹ * koszul (md G z) i) := by
  ext k j
  simp only [conn, christoffel, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, koszul,
    md_entry hG]

private theorem conn_lower {n : ℕ} {G : Coordinates n → Sq n}
    {z : Coordinates n} (hG : DifferentiableAt ℝ G z) (hdet : IsUnit (G z).det)
    (i : Fin n) :
    G z * conn G z i = (1 / 2 : ℝ) • koszul (md G z) i := by
  rw [conn_eq hG, Matrix.mul_smul]
  exact congrArg ((1 / 2 : ℝ) • ·) (Matrix.mul_nonsing_inv_cancel_left (G z) _ hdet)

private theorem conn_smooth {n : ℕ} {G : Coordinates n → Sq n}
    {z : Coordinates n} (hG : ContDiffAt ℝ ∞ G z) (hdet : IsUnit (G z).det)
    (i : Fin n) : ContDiffAt ℝ ∞ (fun w ↦ conn G w i) z := by
  have hd : ∀ j, ContDiffAt ℝ ∞ (fun w ↦ md G w j) z := fun j ↦
    (hG.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hK : ContDiffAt ℝ ∞ (fun w ↦ koszul (md G w) i) z := by
    let assemble : (Fin n → Fin n → ℝ) →L[ℝ] Sq n :=
      LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
    have hk (a b c : Fin n) : ContDiffAt ℝ ∞ (fun w ↦ md G w a b c) z :=
      (matEntry b c).contDiff.contDiffAt.comp z (hd a)
    have h : ContDiffAt ℝ ∞
        (fun w (l : Fin n) (j : Fin n) ↦ md G w i j l + md G w j i l - md G w l i j) z :=
      contDiffAt_pi.mpr fun l ↦ contDiffAt_pi.mpr fun j ↦
        ((hk i j l).add (hk j i l)).sub (hk l i j)
    exact assemble.contDiff.contDiffAt.comp z h
  have h := contDiffAt_const (c := (1 / 2 : ℝ)) |>.smul ((inverse_smooth hG hdet).mul hK)
  apply h.congr_of_eventuallyEq
  filter_upwards [(hG.of_le (show (1 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).eventually (by simp)] with w hw
  exact conn_eq hw.differentiableAt_one i

private theorem metric_compat {n : ℕ} {G : Coordinates n → Sq n}
    {z : Coordinates n} (hG : DifferentiableAt ℝ G z) (hdet : IsUnit (G z).det)
    (hSymm : ∀ᶠ w in nhds z, (G w)ᵀ = G w) (i : Fin n) :
    md G z i = (conn G z i)ᵀ * G z + G z * conn G z i := by
  have heq : (fun w ↦ (G w)ᵀ) =ᶠ[nhds z] G := hSymm
  have hs : (G z)ᵀ = G z := heq.eq_of_nhds
  have hds (a : Fin n) : (md G z a)ᵀ = md G z a := by
    rw [← md_transpose hG, md, heq.fderiv_eq]
    rfl
  conv_rhs =>
    rw [← hs, ← Matrix.transpose_mul, hs, conn_lower hG hdet]
  ext a b
  have he (l p q : Fin n) : md G z l p q = md G z l q p :=
    (congrArg (fun A : Sq n ↦ A p q) (hds l)).symm
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, koszul]
  rw [he i b a]
  ring

private theorem conn_unique {n : ℕ} {G : Coordinates n → Sq n}
    {z : Coordinates n} (hG : DifferentiableAt ℝ G z) (hdet : IsUnit (G z).det)
    (hSymm : (G z)ᵀ = G z) (B : Fin n → Sq n)
    (hTorsion : ∀ k i j, B i k j = B j k i)
    (hCompat : ∀ i, md G z i = (B i)ᵀ * G z + G z * B i)
    (i : Fin n) : B i = conn G z i := by
  have hC (a b c : Fin n) :
      md G z a b c = (G z * B a) c b + (G z * B a) b c := by
    have h := hCompat a
    conv_rhs at h => rw [← hSymm, ← Matrix.transpose_mul, hSymm]
    exact congrArg (fun A : Sq n ↦ A b c) h
  have hT (a b c : Fin n) : (G z * B b) a c = (G z * B c) a b := by
    simp only [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg (G z a k * ·) (hTorsion k b c)
  have hEq : G z * B i = G z * conn G z i := by
    rw [conn_lower hG hdet]
    ext a b
    simp only [Matrix.smul_apply, smul_eq_mul, koszul]
    rw [hC i b a, hC b i a, hC a i b]
    rw [hT b i a, hT i b a, hT a b i]
    ring
  have h := congrArg (fun A : Sq n ↦ (G z)⁻¹ * A) hEq
  simpa only [Matrix.nonsing_inv_mul_cancel_left (G z) _ hdet] using h

private noncomputable def curvature {n : ℕ} (G : Coordinates n → Sq n)
    (z : Coordinates n) (i j : Fin n) : Sq n :=
  md (fun w ↦ conn G w j) z i - md (fun w ↦ conn G w i) z j +
    conn G z i * conn G z j - conn G z j * conn G z i

private theorem ricci_eq_contract {n : ℕ} {G : Coordinates n → Sq n}
    {z : Coordinates n} (hG : ContDiffAt ℝ ∞ G z) (hdet : IsUnit (G z).det)
    (hSymm : ∀ᶠ w in nhds z, (G w)ᵀ = G w) (i j : Fin n) :
    ricci G z i j = ∑ k : Fin n, curvature G z k j k i := by
  unfold ricci
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd (a : Fin n) := (conn_smooth hG hdet a).differentiableAt (by simp)
  simp only [curvature, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    md_entry (hd j), md_entry (hd k),
    conn, Finset.sum_sub_distrib]
  have h₁ :
      coordinateDerivative k (fun w ↦ christoffel G w k i j) z =
        coordinateDerivative k (fun w ↦ christoffel G w k j i) z := by
    apply congrArg (fun L : Coordinates n →L[ℝ] ℝ ↦ L (Pi.single k 1))
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hSymm.eventually_nhds] with w hw
    exact conn_torsion_of_symm hw k i j
  have h₂ :
      coordinateDerivative j (fun w ↦ christoffel G w k i k) z =
        coordinateDerivative j (fun w ↦ christoffel G w k k i) z := by
    apply congrArg (fun L : Coordinates n →L[ℝ] ℝ ↦ L (Pi.single j 1))
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hSymm.eventually_nhds] with w hw
    exact conn_torsion_of_symm hw k i k
  rw [h₁, h₂]
  have h₃ : (∑ l : Fin n, christoffel G z k k l * christoffel G z l i j) =
      ∑ l : Fin n, christoffel G z k k l * christoffel G z l j i :=
    Finset.sum_congr rfl fun l _ ↦ congrArg (christoffel G z k k l * ·)
      (conn_torsion_of_symm hSymm l i j)
  have h₄ : (∑ l : Fin n, christoffel G z k j l * christoffel G z l i k) =
      ∑ l : Fin n, christoffel G z k j l * christoffel G z l k i :=
    Finset.sum_congr rfl fun l _ ↦ congrArg (christoffel G z k j l * ·)
      (conn_torsion_of_symm hSymm l i k)
  rw [h₃, h₄]
  ring


private theorem smoothDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E → F} {z : E}
    (h : ContDiffAt ℝ ∞ A z) : DifferentiableAt ℝ A z :=
  h.differentiableAt (by simp)

private theorem smoothMD {n : ℕ} {A : Coordinates n → Sq n} {z : Coordinates n}
    (h : ContDiffAt ℝ ∞ A z) (i : Fin n) :
    ContDiffAt ℝ ∞ (fun w ↦ md A w i) z :=
  (h.fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem md_md_symm {n : ℕ} {A : Coordinates n → Sq n} {z : Coordinates n}
    (h : ContDiffAt ℝ ∞ A z) (i j : Fin n) :
    md (fun w ↦ md A w j) z i = md (fun w ↦ md A w i) z j := by
  have hd := smoothDiff (h.fderiv_right (m := ∞) (by simp))
  have he (a b : Fin n) :
      md (fun w ↦ md A w b) z a =
        fderiv ℝ (fderiv ℝ A) z (Pi.single a 1) (Pi.single b 1) := by
    exact congrArg (fun L : Coordinates n →L[ℝ] Sq n ↦ L (Pi.single a 1))
      (((ContinuousLinearMap.apply ℝ (Sq n)) (Pi.single b 1)).hasFDerivAt.comp z
        hd.hasFDerivAt).fderiv
  rw [he, he]
  exact (h.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)).eq _ _

private theorem apply_in_coordinates {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Coordinates n →L[ℝ] E) (v : Coordinates n) :
    L v = ∑ a : Fin n, v a • L (Pi.single a 1) := by
  have he (a : Fin n) : Pi.single a (v a) = v a • (Pi.single a 1 : Coordinates n) := by
    ext k
    by_cases h : k = a
    · subst k
      simp
    · simp [Pi.single_eq_of_ne h]
  calc
    _ = L (∑ a : Fin n, Pi.single a (v a)) := congrArg L (Finset.univ_sum_single v).symm
    _ = _ := by simp only [he, map_sum, map_smul]

private theorem md_comp_jac {n : ℕ} {A : Coordinates n → Sq n}
    {F : Coordinates n → Coordinates n} {z : Coordinates n}
    (hA : DifferentiableAt ℝ A (F z)) (hF : DifferentiableAt ℝ F z) (i : Fin n) :
    md (A ∘ F) z i = ∑ a : Fin n, jac F z a i • md A (F z) a := by
  rw [md_comp hA hF]
  simp only [jac_apply, md]
  exact apply_in_coordinates _ _

private theorem md_smul_sum {n : ℕ} {c : Fin n → Coordinates n → ℝ}
    {A : Fin n → Coordinates n → Sq n} {z : Coordinates n}
    (hc : ∀ a, DifferentiableAt ℝ (c a) z) (hA : ∀ a, DifferentiableAt ℝ (A a) z)
    (i : Fin n) :
    md (fun w ↦ ∑ a : Fin n, c a w • A a w) z i =
      ∑ a : Fin n, (coordinateDerivative i (c a) z • A a z + c a z • md (A a) z i) := by
  have hs := congrArg (fun L : Coordinates n →L[ℝ] Sq n ↦ L (Pi.single i 1))
    (fderiv_fun_sum (u := Finset.univ) fun a _ ↦ (hc a).smul (hA a))
  change md (fun w ↦ ∑ a : Fin n, c a w • A a w) z i =
    (∑ a : Fin n, fderiv ℝ (fun w ↦ c a w • A a w) z) (Pi.single i 1) at hs
  rw [hs, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have ht := congrArg (fun L : Coordinates n →L[ℝ] Sq n ↦ L (Pi.single i 1))
    (fderiv_fun_smul (hc a) (hA a))
  change _ = c a z • md (A a) z i + coordinateDerivative i (c a) z • A a z at ht
  exact ht.trans (add_comm _ _)

private noncomputable def pulledMetric {n : ℕ} (G : Coordinates n → Sq n)
    (F : Coordinates n → Coordinates n) (w : Coordinates n) : Sq n :=
  (jac F w)ᵀ * (G (F w) * jac F w)

private noncomputable def pulledConn {n : ℕ} (G : Coordinates n → Sq n)
    (F : Coordinates n → Coordinates n) (i : Fin n) (w : Coordinates n) : Sq n :=
  ∑ a : Fin n, jac F w a i • conn G (F w) a

private theorem pulledMetric_smooth {n : ℕ} {G : Coordinates n → Sq n}
    {F : Coordinates n → Coordinates n} {z : Coordinates n}
    (hG : ContDiffAt ℝ ∞ G (F z)) (hF : ContDiffAt ℝ ∞ F z) :
    ContDiffAt ℝ ∞ (pulledMetric G F) z :=
  (matTranspose.contDiff.contDiffAt.comp z (jac_smooth hF)).mul
    ((hG.comp z hF).mul (jac_smooth hF))

private theorem pulledMetric_det {n : ℕ} {G : Coordinates n → Sq n}
    {F : Coordinates n → Coordinates n} {z : Coordinates n}
    (hG : IsUnit (G (F z)).det) (hJ : IsUnit (jac F z).det) :
    IsUnit (pulledMetric G F z).det := by
  rw [pulledMetric, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact hJ.mul (hG.mul hJ)

private theorem pulledMetric_transpose {n : ℕ} {G : Coordinates n → Sq n}
    {F : Coordinates n → Coordinates n} {z : Coordinates n}
    (h : (G (F z))ᵀ = G (F z)) :
    (pulledMetric G F z)ᵀ = pulledMetric G F z := by
  simp only [pulledMetric, Matrix.transpose_mul, Matrix.transpose_transpose, h,
    Matrix.mul_assoc]

private theorem pulledConn_smooth {n : ℕ} {G : Coordinates n → Sq n}
    {F : Coordinates n → Coordinates n} {z : Coordinates n}
    (hG : ContDiffAt ℝ ∞ G (F z)) (hF : ContDiffAt ℝ ∞ F z)
    (hGdet : IsUnit (G (F z)).det) (i : Fin n) :
    ContDiffAt ℝ ∞ (pulledConn G F i) z := by
  apply ContDiffAt.sum
  intro a ha
  exact ((matEntry a i).contDiff.contDiffAt.comp z (jac_smooth hF)).smul
    ((conn_smooth hG hGdet a).comp z hF)

private theorem conn_transform {n : ℕ} {G : Coordinates n → Sq n}
    {F : Coordinates n → Coordinates n} {z : Coordinates n}
    (hG : ContDiffAt ℝ ∞ G (F z)) (hF : ContDiffAt ℝ ∞ F z)
    (hGdet : IsUnit (G (F z)).det) (hJdet : IsUnit (jac F z).det)
    (hSymG : ∀ᶠ w in nhds (F z), (G w)ᵀ = G w) (i : Fin n) :
    jac F z * conn (pulledMetric G F) z i =
      md (jac F) z i + pulledConn G F i z * jac F z := by
  let J := jac F
  let C := pulledConn G F
  let Q (a : Fin n) := md J z a + C a z * J z
  let P (a : Fin n) := (J z)⁻¹ * Q a
  have hFrame (a : Fin n) : J z * P a = Q a :=
    Matrix.mul_nonsing_inv_cancel_left (J z) (Q a) hJdet
  have hQ (k a b : Fin n) : Q a k b = Q b k a := by
    simp only [Q, C, J, pulledConn, Matrix.add_apply, md_jac_symm hF k a b]
    congr 1
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [conn_torsion_of_symm hSymG k l m]
    ring
  have hPT (k a b : Fin n) : P a k b = P b k a := by
    simp only [P, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ ↦ congrArg ((J z)⁻¹ k l * ·) (hQ l a b)
  have hGC (a : Fin n) :
      md (G ∘ F) z a = (C a z)ᵀ * G (F z) + G (F z) * C a z := by
    rw [md_comp_jac (smoothDiff hG) (smoothDiff hF)]
    simp only [C, pulledConn, Matrix.transpose_sum, Matrix.transpose_smul,
      Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [← smul_add, metric_compat (smoothDiff hG) hGdet hSymG]
  have hPC (a : Fin n) :
      md (pulledMetric G F) z a = (P a)ᵀ * pulledMetric G F z + pulledMetric G F z * P a := by
    have hJ := smoothDiff (jac_smooth hF)
    have hGF : DifferentiableAt ℝ (G ∘ F) z := (smoothDiff hG).comp z (smoothDiff hF)
    have hGFJ : DifferentiableAt ℝ (fun w ↦ (G ∘ F) w * J w) z := hGF.mul hJ
    have hJT := matTranspose.differentiableAt.comp z hJ
    change DifferentiableAt ℝ (fun w ↦ (J w)ᵀ) z at hJT
    calc
      _ = (md J z a)ᵀ * (G (F z) * J z) + (J z)ᵀ *
          (((C a z)ᵀ * G (F z) + G (F z) * C a z) * J z + G (F z) * md J z a) := by
        change md (fun w ↦ (J w)ᵀ * ((G ∘ F) w * J w)) z a = _
        rw [md_mul hJT hGFJ, md_mul hGF hJ, md_transpose hJ, hGC]
        rfl
      _ = (Q a)ᵀ * (G (F z) * J z) + (J z)ᵀ * (G (F z) * Q a) := by
        simp only [Q, Matrix.transpose_add, Matrix.transpose_mul]
        noncomm_ring
      _ = _ := by
        rw [← hFrame, Matrix.transpose_mul]
        unfold pulledMetric
        change _ = (P a)ᵀ * ((J z)ᵀ * (G (F z) * J z)) +
          ((J z)ᵀ * (G (F z) * J z)) * P a
        noncomm_ring
  have hsym : (G (F z))ᵀ = G (F z) :=
    Filter.Eventually.self_of_nhds (p := fun w ↦ (G w)ᵀ = G w) hSymG
  have hP := conn_unique (smoothDiff (pulledMetric_smooth hG hF))
    (pulledMetric_det hGdet hJdet) (pulledMetric_transpose hsym)
    P hPT hPC i
  rw [← hP]
  exact hFrame i


private theorem curvature_pulledConn {n : ℕ} {G : Coordinates n → Sq n}
    {F : Coordinates n → Coordinates n} {z : Coordinates n}
    (hG : ContDiffAt ℝ ∞ G (F z)) (hF : ContDiffAt ℝ ∞ F z)
    (hGdet : IsUnit (G (F z)).det) (i j : Fin n) :
    md (pulledConn G F j) z i - md (pulledConn G F i) z j +
      pulledConn G F i z * pulledConn G F j z - pulledConn G F j z * pulledConn G F i z =
        ∑ a : Fin n, ∑ b : Fin n,
          (jac F z a i * jac F z b j) • curvature G (F z) a b := by
  let J := jac F
  let C := pulledConn G F
  let Γ (a : Fin n) (w : Coordinates n) := conn G w a
  let E (p q : Fin n) := ∑ a : Fin n, md J z p a q • Γ a (F z)
  let S (X : Fin n → Fin n → Sq n) (p q : Fin n) :=
    ∑ a : Fin n, ∑ b : Fin n, (J z a p * J z b q) • X a b
  have hswap (X : Fin n → Fin n → Sq n) (p q : Fin n) :
      S X p q = S (fun a b ↦ X b a) q p := by
    unfold S
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_comm]
  have hΓ (a : Fin n) := smoothDiff (conn_smooth hG hGdet a)
  have hd (p q : Fin n) :
      md (C q) z p = E p q + S (fun a b ↦ md (Γ b) (F z) a) p q := by
    have hc (a : Fin n) :=
      smoothDiff ((matEntry a q).contDiff.contDiffAt.comp z (jac_smooth hF))
    have hcomp (a : Fin n) := (hΓ a).comp z (smoothDiff hF)
    change md (fun w ↦ ∑ a : Fin n, J w a q • (Γ a ∘ F) w) z p = _
    rw [md_smul_sum (c := fun a w ↦ J w a q) (A := fun a ↦ Γ a ∘ F) hc hcomp]
    rw [← hswap, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun a _ ↦ congrArg (· • Γ a (F z))
        (md_entry (A := J) (smoothDiff (jac_smooth hF)) p a q).symm
    · unfold S
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [md_comp_jac (A := Γ a) (F := F) (hΓ a) (smoothDiff hF)]
      simp only [J, Finset.smul_sum, smul_smul]
  have hE : E i j = E j i :=
    Finset.sum_congr rfl fun a _ ↦ congrArg (· • Γ a (F z)) (md_jac_symm hF a i j)
  have hp (p q : Fin n) : C p z * C q z = S (fun a b ↦ Γ a (F z) * Γ b (F z)) p q := by
    simp only [C, S, Γ, J, pulledConn, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_sum,
      Matrix.mul_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_comm]
  change md (C j) z i - md (C i) z j + C i z * C j z - C j z * C i z = _
  rw [hd i j, hd j i, hE, hp i j, hp j i, hswap _ j i, hswap _ j i]
  simp only [S, curvature, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Γ, J]
  abel

private theorem ricci_covariance {n : ℕ} {U V : Set (Coordinates n)}
    (hU : IsOpen U) (hV : IsOpen V) {G : Coordinates n → Sq n}
    {F : Coordinates n → Coordinates n}
    (hG : ContDiffOn ℝ ∞ G V) (hF : ContDiffOn ℝ ∞ F U) (hFV : MapsTo F U V)
    (hSym : ∀ y ∈ V, (G y)ᵀ = G y) (hGdet : ∀ y ∈ V, IsUnit (G y).det)
    (hJdet : ∀ w ∈ U, IsUnit (jac F w).det)
    {z : Coordinates n} (hz : z ∈ U) (i j : Fin n) :
    ricci (pulledMetric G F) z i j =
      ∑ a : Fin n, ∑ b : Fin n, ricci G (F z) a b * jac F z a i * jac F z b j := by
  let J := jac F
  let H := pulledMetric G F
  let C := pulledConn G F
  let B (a : Fin n) (w : Coordinates n) := conn H w a
  have hF' (w : Coordinates n) (hw : w ∈ U) := hF.contDiffAt (hU.mem_nhds hw)
  have hG' (w : Coordinates n) (hw : w ∈ U) := hG.contDiffAt (hV.mem_nhds (hFV hw))
  have hSymG (w : Coordinates n) (hw : w ∈ U) : ∀ᶠ y in nhds (F w), (G y)ᵀ = G y :=
    Filter.Eventually.mono (hV.mem_nhds (hFV hw)) (fun y hy ↦ hSym y hy)
  have hSz : ∀ᶠ w in nhds z, (H w)ᵀ = H w :=
    Filter.Eventually.mono (hU.mem_nhds hz) fun w hw ↦ pulledMetric_transpose (hSym _ (hFV hw))
  have hJs := jac_smooth (hF' z hz)
  have hHs := pulledMetric_smooth (hG' z hz) (hF' z hz)
  have hHd := pulledMetric_det (hGdet _ (hFV hz)) (hJdet _ hz)
  have hB (a : Fin n) : DifferentiableAt ℝ (B a) z := smoothDiff (conn_smooth hHs hHd a)
  have hC (a : Fin n) : DifferentiableAt ℝ (C a) z :=
    smoothDiff (pulledConn_smooth (hG' z hz) (hF' z hz) (hGdet _ (hFV hz)) a)
  have hJ := smoothDiff hJs
  have he (a : Fin n) :
      (fun w ↦ J w * B a w) =ᶠ[nhds z] (fun w ↦ md J w a + C a w * J w) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact conn_transform (hG' w hw) (hF' w hw) (hGdet _ (hFV hw)) (hJdet _ hw) (hSymG w hw) a
  have hd (p q : Fin n) :
      md J z p * B q z + J z * md (B q) z p =
        md (fun w ↦ md J w q) z p + (md (C q) z p * J z + C q z * md J z p) := by
    have h := congrArg (fun L : Coordinates n →L[ℝ] Sq n ↦ L (Pi.single p 1)) (he q).fderiv_eq
    change md (fun w ↦ J w * B q w) z p =
      md (fun w ↦ md J w q + C q w * J w) z p at h
    have hc : DifferentiableAt ℝ (fun w ↦ C q w * J w) z := (hC q).mul hJ
    rw [md_mul hJ (hB q), md_add (smoothDiff (smoothMD hJs q)) hc, md_mul (hC q) hJ] at h
    exact h
  have hc (p q : Fin n) : J z * curvature H z p q =
      (∑ a : Fin n, ∑ b : Fin n, (J z a p * J z b q) • curvature G (F z) a b) * J z := by
    have hh := curvature_change_frame (J z) (B p z) (B q z) (C p z) (C q z)
      (md J z p) (md J z q) (md (B p) z q) (md (B q) z p)
      (md (C p) z q) (md (C q) z p) (he p).eq_of_nhds (he q).eq_of_nhds (by
        rw [hd p q, hd q p, md_md_symm hJs p q]
        abel)
    change J z * (md (B q) z p - md (B p) z q + B p z * B q z - B q z * B p z) = _
    rw [hh]
    congr 1
    exact curvature_pulledConn (hG' z hz) (hF' z hz) (hGdet _ (hFV hz)) p q
  change ricci H z i j = _
  rw [ricci_eq_contract hHs hHd hSz]
  simpa only [← ricci_eq_contract (hG' z hz) (hGdet _ (hFV hz)) (hSymG z hz)] using
    contract_curvature (J z) (curvature G (F z)) (curvature H z) (hJdet _ hz) hc i j


private theorem christoffel_congr {n : ℕ} {G H : Coordinates n → Sq n}
    {z : Coordinates n} (h : G =ᶠ[nhds z] H) (k i j : Fin n) :
    christoffel G z k i j = christoffel H z k i j := by
  have hd (a b c : Fin n) :
      coordinateDerivative a (fun w ↦ G w b c) z =
        coordinateDerivative a (fun w ↦ H w b c) z := by
    have he : (fun w ↦ G w b c) =ᶠ[nhds z] (fun w ↦ H w b c) :=
      h.mono fun w hw ↦ congrArg (fun A : Sq n ↦ A b c) hw
    exact congrArg (fun L : Coordinates n →L[ℝ] ℝ ↦ L (Pi.single a 1)) he.fderiv_eq
  simp only [christoffel, h.eq_of_nhds, hd]

private theorem ricci_congr {n : ℕ} {G H : Coordinates n → Sq n}
    {z : Coordinates n} (h : G =ᶠ[nhds z] H) (i j : Fin n) :
    ricci G z i j = ricci H z i j := by
  have hd (a k b c : Fin n) :
      coordinateDerivative a (fun w ↦ christoffel G w k b c) z =
        coordinateDerivative a (fun w ↦ christoffel H w k b c) z := by
    have he : (fun w ↦ christoffel G w k b c) =ᶠ[nhds z]
        (fun w ↦ christoffel H w k b c) :=
      h.eventually_nhds.mono fun _ hw ↦ christoffel_congr hw k b c
    exact congrArg (fun L : Coordinates n →L[ℝ] ℝ ↦ L (Pi.single a 1)) he.fderiv_eq
  simp only [ricci, hd, christoffel_congr h]

private theorem scalar_mixed {n : ℕ} {f : Coordinates n → ℝ} {z : Coordinates n}
    (hf : ContDiffAt ℝ ∞ f z) (i j : Fin n) :
    coordinateDerivative i (coordinateDerivative j f) z =
      coordinateDerivative j (coordinateDerivative i f) z := by
  have hd := smoothDiff (hf.fderiv_right (m := ∞) (by simp))
  have he (a b : Fin n) :
      coordinateDerivative a (coordinateDerivative b f) z =
        fderiv ℝ (fderiv ℝ f) z (Pi.single a 1) (Pi.single b 1) := by
    exact congrArg (fun L : Coordinates n →L[ℝ] ℝ ↦ L (Pi.single a 1))
      (((ContinuousLinearMap.apply ℝ ℝ) (Pi.single b 1)).hasFDerivAt.comp z
        hd.hasFDerivAt).fderiv
  rw [he, he]
  exact (hf.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)).eq _ _

private theorem coord_vector {n : ℕ} {X : Coordinates n → Coordinates n} {z : Coordinates n}
    (hX : DifferentiableAt ℝ X z) (a i : Fin n) :
    coordinateDerivative i (fun w ↦ X w a) z = jac X z a i := by
  rw [jac_apply]
  exact congrArg (fun L : Coordinates n →L[ℝ] ℝ ↦ L (Pi.single i 1))
    ((ContinuousLinearMap.proj a).hasFDerivAt.comp z hX.hasFDerivAt).fderiv

private theorem lie_gradient {n : ℕ} {G : Coordinates n → Sq n}
    {f : Coordinates n → ℝ} {X : Coordinates n → Coordinates n} {z : Coordinates n}
    (hG : DifferentiableAt ℝ G z) (hf : ContDiffAt ℝ ∞ f z)
    (hX : DifferentiableAt ℝ X z) (hdet : IsUnit (G z).det)
    (hSym : ∀ᶠ w in nhds z, (G w)ᵀ = G w)
    (hGrad : ∀ᶠ w in nhds z, ∀ a, (G w *ᵥ X w) a = coordinateDerivative a f w)
    (i j : Fin n) :
    (fderiv ℝ G z (X z) + (jac X z)ᵀ * G z + G z * jac X z) i j =
      2 * hessian G f z i j := by
  let D := md G z
  let V := X z
  let J := jac X z
  have hS (a b : Fin n) : G z a b = G z b a :=
    (congrArg (fun A : Sq n ↦ A a b)
      (Filter.Eventually.self_of_nhds (p := fun w ↦ (G w)ᵀ = G w) hSym)).symm
  have hGrad' : ∀ a, (G z *ᵥ X z) a = coordinateDerivative a f z :=
    Filter.Eventually.self_of_nhds (p := fun w ↦ ∀ a, (G w *ᵥ X w) a = coordinateDerivative a f w) hGrad
  have hdf (a b : Fin n) :
      coordinateDerivative a (coordinateDerivative b f) z =
        ∑ k : Fin n, (D a b k * V k + G z b k * J k a) := by
    have he : coordinateDerivative b f =ᶠ[nhds z]
        (fun w ↦ ∑ k : Fin n, G w b k * X w k) :=
      hGrad.mono fun w hw ↦ (hw b).symm
    have hgd (k : Fin n) : DifferentiableAt ℝ (fun w ↦ G w b k) z :=
      (matEntry b k).differentiableAt.comp z hG
    have hxd (k : Fin n) : DifferentiableAt ℝ (fun w ↦ X w k) z :=
      by
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).differentiableAt.comp z hX
    unfold coordinateDerivative at *
    rw [he.fderiv_eq]
    have hd := congrArg (fun L : Coordinates n →L[ℝ] ℝ ↦ L (Pi.single a 1))
      (fderiv_fun_sum (u := Finset.univ) fun k _ ↦ (hgd k).mul (hxd k))
    erw [hd, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := congrArg (fun L : Coordinates n →L[ℝ] ℝ ↦ L (Pi.single a 1))
      (fderiv_fun_mul (hgd k) (hxd k))
    change _ = G z b k * coordinateDerivative a (fun w ↦ X w k) z +
      X z k * coordinateDerivative a (fun w ↦ G w b k) z at hk
    rw [← md_entry hG, coord_vector hX] at hk
    erw [hk]
    dsimp only [D, V, J]
    ring
  have hΓ :
      (∑ k : Fin n, christoffel G z k i j * coordinateDerivative k f z) =
        ∑ a : Fin n, (1 / 2 : ℝ) * (D i j a + D j i a - D a i j) * V a := by
    have hl (a : Fin n) :
        (∑ k : Fin n, G z a k * christoffel G z k i j) =
          (1 / 2 : ℝ) * (D i j a + D j i a - D a i j) :=
      congrArg (fun A : Sq n ↦ A a j) (conn_lower hG hdet i)
    simp_rw [← hGrad', Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← hl a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hS k a]
    dsimp only [V]
    ring
  have hL :
      (fderiv ℝ G z (X z) + Jᵀ * G z + G z * J) i j =
        ∑ a : Fin n, (D a i j * V a + G z j a * J a i + G z i a * J a j) := by
    erw [apply_in_coordinates (fderiv ℝ G z) (X z)]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hS a j]
    dsimp only [D, V, md]
    ring
    <;> rfl
  calc
    _ = ∑ a : Fin n, (D a i j * V a + G z j a * J a i + G z i a * J a j) := hL
    _ = coordinateDerivative i (coordinateDerivative j f) z +
        coordinateDerivative j (coordinateDerivative i f) z -
        2 * ∑ a : Fin n, (1 / 2 : ℝ) * (D i j a + D j i a - D a i j) * V a := by
      rw [hdf, hdf]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    _ = _ := by rw [← scalar_mixed hf i j, hessian, hΓ]; ring


section TimeCalculus

variable {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {S : Set ℝ} {U : Set E} {t : ℝ} {z : E} {A : ℝ × E → Q}

private theorem hasTimeDeriv (hA : DifferentiableWithinAt ℝ A (S ×ˢ U) (t, z))
    (hz : z ∈ U) :
    HasDerivWithinAt (fun s ↦ A (s, z))
      (fderivWithin ℝ A (S ×ˢ U) (t, z) (1, 0)) S t :=
  hA.hasFDerivWithinAt.comp_hasDerivWithinAt t
    ((hasDerivWithinAt_id t S).prodMk (hasDerivWithinAt_const t S z))
    (show MapsTo (fun s : ℝ ↦ (s, z)) S (S ×ˢ U) from fun _ hs ↦ ⟨hs, hz⟩)

private theorem hasSpaceDeriv (hA : DifferentiableWithinAt ℝ A (S ×ˢ U) (t, z))
    (ht : t ∈ S) (hU : IsOpen U) (hz : z ∈ U) :
    HasFDerivAt (fun w ↦ A (t, w))
      ((fderivWithin ℝ A (S ×ˢ U) (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ E)) z := by
  have hpair : HasFDerivAt (fun w : E ↦ (t, w)) (ContinuousLinearMap.inr ℝ ℝ E) z :=
    (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
  exact (hA.hasFDerivWithinAt.comp z hpair.hasFDerivWithinAt
    (show MapsTo (fun w : E ↦ (t, w)) U (S ×ˢ U) from
      fun _ hw ↦ ⟨ht, hw⟩)).hasFDerivAt (hU.mem_nhds hz)

private theorem hasTimeSpaceDeriv (hA : ContDiffOn ℝ ∞ A (S ×ˢ U))
    (hS : UniqueDiffOn ℝ S) (hU : IsOpen U) (ht : t ∈ S) (hz : z ∈ U)
    (hclose : t ∈ closure (interior S))
    {Y : E → Q} (hY : ∀ w ∈ U,
      HasDerivWithinAt (fun s ↦ A (s, w)) (Y w) S t)
    (hY' : DifferentiableAt ℝ Y z) :
    HasDerivWithinAt (fun s ↦ fderiv ℝ (fun w ↦ A (s, w)) z)
      (fderiv ℝ Y z) S t := by
  let p := (t, z)
  let B := fderivWithin ℝ A (S ×ˢ U)
  let L := fderivWithin ℝ B (S ×ˢ U) p
  let R := ContinuousLinearMap.inr ℝ ℝ E
  let restrict : ((ℝ × E) →L[ℝ] Q) →L[ℝ] (E →L[ℝ] Q) :=
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] Q) R).comp
      (ContinuousLinearMap.compL ℝ E (ℝ × E) Q)
  let ev := ContinuousLinearMap.apply ℝ Q ((1, 0) : ℝ × E)
  have hSU := hS.prod hU.uniqueDiffOn
  have hB : DifferentiableWithinAt ℝ B (S ×ˢ U) p :=
    (hA.fderivWithin hSU (m := ∞) (by simp)).differentiableOn (by simp) p ⟨ht, hz⟩
  have hsym : IsSymmSndFDerivWithinAt ℝ A (S ×ˢ U) p := by
    apply (hA p ⟨ht, hz⟩).isSymmSndFDerivWithinAt _ hSU _ ⟨ht, hz⟩
    · rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top
    · rwa [interior_prod_eq, closure_prod_eq, hU.interior_eq,
        Set.mem_prod, and_iff_left (subset_closure hz)]
  have htB : HasDerivWithinAt (fun s ↦ B (s, z)) (L (1, 0)) S t := hasTimeDeriv hB hz
  have hsB : HasFDerivAt (fun w ↦ B (t, w)) (L.comp R) z := hasSpaceDeriv hB ht hU hz
  have hsY : HasFDerivAt Y (ev.comp (L.comp R)) z := by
    apply (ev.hasFDerivAt.comp z hsB).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hz] with w hw
    exact ((hY w hw).derivWithin (hS t ht)).symm.trans
      ((hasTimeDeriv ((hA (t, w) ⟨ht, hw⟩).differentiableWithinAt (by simp))
        hw).derivWithin (hS t ht))
  have hEq : restrict (L (1, 0)) = fderiv ℝ Y z := by
    rw [hsY.fderiv]
    ext v
    exact hsym.eq _ _
  refine ((restrict.hasFDerivAt.comp_hasDerivWithinAt t htB).congr_deriv hEq).congr_of_mem ?_ ht
  intro s hs
  exact (hasSpaceDeriv ((hA (s, z) ⟨hs, hz⟩).differentiableWithinAt (by simp))
    hs hU hz).fderiv

end TimeCalculus

private theorem jacMap_comp {n : ℕ} (A B : Coordinates n →L[ℝ] Coordinates n) :
    jacMap (A.comp B) = jacMap A * jacMap B := by
  exact LinearMap.toMatrix'_mul A.toLinearMap B.toLinearMap

private theorem hasTimeJacDeriv {n : ℕ} {S : Set ℝ} {U : Set (Coordinates n)}
    {F : ℝ × Coordinates n → Coordinates n} {t : ℝ} {z : Coordinates n}
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ U)) (hS : UniqueDiffOn ℝ S) (hU : IsOpen U)
    (ht : t ∈ S) (hz : z ∈ U) (hclose : t ∈ closure (interior S))
    {X : Coordinates n → Coordinates n} (hX : DifferentiableAt ℝ X (F (t, z)))
    (hVel : ∀ w ∈ U, HasDerivWithinAt (fun s ↦ F (s, w)) (X (F (t, w))) S t) :
    HasDerivWithinAt (fun s ↦ jac (fun w ↦ F (s, w)) z)
      (jac X (F (t, z)) * jac (fun w ↦ F (t, w)) z) S t := by
  have hFs : DifferentiableAt ℝ (fun w ↦ F (t, w)) z :=
    (hasSpaceDeriv ((hF (t, z) ⟨ht, hz⟩).differentiableWithinAt (by simp)) ht hU hz).differentiableAt
  have h := hasTimeSpaceDeriv hF hS hU ht hz hclose hVel (hX.comp z hFs)
  have hJ := jacMap.hasFDerivAt.comp_hasDerivWithinAt t h
  change HasDerivWithinAt (fun s ↦ jac (fun w ↦ F (s, w)) z)
    (jacMap (fderiv ℝ (X ∘ (fun w ↦ F (t, w))) z)) S t at hJ
  rwa [fderiv_comp z hX hFs, jacMap_comp] at hJ


private theorem interval_closure_interior {S : Set ℝ} (hS : S.OrdConnected)
    (hu : UniqueDiffOn ℝ S) {t : ℝ} (ht : t ∈ S) : t ∈ closure (interior S) := by
  have hne : ∃ a ∈ S, a ≠ t := by
    by_contra! h
    have h0 : HasDerivWithinAt (fun a : ℝ ↦ a) 0 S t :=
      (hasDerivWithinAt_const t S t).congr_of_mem h ht
    have hh := (h0.derivWithin (hu t ht)).symm.trans
      ((hasDerivWithinAt_id t S).derivWithin (hu t ht))
    exact zero_ne_one hh
  obtain ⟨a, ha, hat⟩ := hne
  have hi : (interior S).Nonempty := by
    rcases lt_or_gt_of_ne hat with hl | hl
    · obtain ⟨c, hc⟩ := nonempty_Ioo.mpr hl
      exact ⟨c, isOpen_Ioo.subset_interior_iff.mpr
        (Ioo_subset_Icc_self.trans (hS.out ha ht)) hc⟩
    · obtain ⟨c, hc⟩ := nonempty_Ioo.mpr hl
      exact ⟨c, isOpen_Ioo.subset_interior_iff.mpr
        (Ioo_subset_Icc_self.trans (hS.out ht ha)) hc⟩
  have hconv : Convex ℝ S := hS.convex
  rw [hconv.closure_interior_eq_closure_of_nonempty_interior hi]
  exact subset_closure ht

private theorem smoothSlice {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {S : Set ℝ} {U : Set E}
    {A : ℝ × E → Q} {t : ℝ} (hA : ContDiffOn ℝ ∞ A (S ×ˢ U)) (ht : t ∈ S) :
    ContDiffOn ℝ ∞ (fun w ↦ A (t, w)) U :=
  hA.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hw ↦ ⟨ht, hw⟩)

private noncomputable def coordGradient {n : ℕ} (G : Coordinates n → Sq n)
    (f : Coordinates n → ℝ) (z : Coordinates n) : Coordinates n :=
  (G z)⁻¹ *ᵥ (fun a ↦ coordinateDerivative a f z)

private theorem coordGradient_smooth {n : ℕ} {G : Coordinates n → Sq n}
    {f : Coordinates n → ℝ} {z : Coordinates n} (hG : ContDiffAt ℝ ∞ G z)
    (hf : ContDiffAt ℝ ∞ f z) (hdet : IsUnit (G z).det) :
    ContDiffAt ℝ ∞ (coordGradient G f) z := by
  refine contDiffAt_pi.mpr fun i ↦ ?_
  change ContDiffAt ℝ ∞
    (fun w ↦ ∑ a : Fin n, (G w)⁻¹ i a * coordinateDerivative a f w) z
  exact ContDiffAt.sum fun a _ ↦
    ((matEntry i a).contDiff.contDiffAt.comp z (inverse_smooth hG hdet)).mul
      ((hf.fderiv_right (by simp)).clm_apply contDiffAt_const)

private theorem coordGradient_metric {n : ℕ} (G : Coordinates n → Sq n)
    (f : Coordinates n → ℝ) (z : Coordinates n) (hdet : IsUnit (G z).det) (a : Fin n) :
    (G z *ᵥ coordGradient G f z) a = coordinateDerivative a f z := by
  rw [coordGradient, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private theorem matrixTimeDeriv {n : ℕ} {S : Set ℝ}
    {G : ℝ → Sq n} {t : ℝ} {D : Sq n}
    (h : ∀ a b, HasDerivWithinAt (fun s ↦ G s a b) (D a b) S t) :
    HasDerivWithinAt G D S t := by
  let assemble : (Fin n → Fin n → ℝ) →L[ℝ] Sq n :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  have hd : HasDerivWithinAt (fun s a b ↦ G s a b) (fun a b ↦ D a b) S t :=
    hasDerivWithinAt_pi.mpr fun a ↦ hasDerivWithinAt_pi.mpr (h a)
  exact assemble.hasFDerivAt.comp_hasDerivWithinAt t hd

private theorem matrixSmoothOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {S : Set E} {G : E → Sq n}
    (h : ∀ a b, ContDiffOn ℝ ∞ (fun s ↦ G s a b) S) :
    ContDiffOn ℝ ∞ G S := by
  let assemble : (Fin n → Fin n → ℝ) →L[ℝ] Sq n :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  exact assemble.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun a ↦ contDiffOn_pi.mpr (h a))

private theorem evolve_pulled {n : ℕ} {S : Set ℝ} {U V : Set (Coordinates n)}
    {G : ℝ × Coordinates n → Sq n} {F : ℝ × Coordinates n → Coordinates n}
    {f : Coordinates n → ℝ} {t : ℝ} {z : Coordinates n}
    (hS : UniqueDiffOn ℝ S) (hU : IsOpen U) (hV : IsOpen V)
    (ht : t ∈ S) (hz : z ∈ U) (hclose : t ∈ closure (interior S))
    (hG : ContDiffOn ℝ ∞ G (S ×ˢ V)) (hF : ContDiffOn ℝ ∞ F (S ×ˢ U))
    (hf : ContDiffOn ℝ ∞ f V)
    (hMaps : ∀ s ∈ S, MapsTo (fun w ↦ F (s, w)) U V)
    (hSym : ∀ w ∈ V, (G (t, w))ᵀ = G (t, w))
    (hDet : ∀ w ∈ V, IsUnit (G (t, w)).det)
    (hJDet : ∀ w ∈ U, IsUnit (jac (fun w' ↦ F (t, w')) w).det)
    (hVel : ∀ w ∈ U, HasDerivWithinAt (fun s ↦ F (s, w))
      (coordGradient (fun v ↦ G (t, v)) f (F (t, w))) S t)
    (hMod : ∀ a b, HasDerivWithinAt (fun s ↦ G (s, F (t, z)) a b)
      (-2 * (ricci (fun w ↦ G (t, w)) (F (t, z)) a b +
        hessian (fun w ↦ G (t, w)) f (F (t, z)) a b)) S t)
    (i j : Fin n) :
    HasDerivWithinAt (fun s ↦ pulledMetric (fun w ↦ G (s, w)) (fun w ↦ F (s, w)) z i j)
      (-2 * ricci (pulledMetric (fun w ↦ G (t, w)) (fun w ↦ F (t, w))) z i j) S t := by
  let y := F (t, z)
  let G₀ (w : Coordinates n) := G (t, w)
  let F₀ (w : Coordinates n) := F (t, w)
  let J := jac F₀ z
  let X := coordGradient G₀ f
  let R : Sq n := fun a b ↦ ricci G₀ y a b
  let H : Sq n := fun a b ↦ hessian G₀ f y a b
  let D : Sq n := (-2 : ℝ) • (R + H)
  let B := fderiv ℝ G₀ y (X y)
  let K := jac X y
  have hy : y ∈ V := hMaps t ht hz
  have hG₀ := smoothSlice hG ht
  have hF₀ := smoothSlice hF ht
  have hG₁ := hG₀.contDiffAt (hV.mem_nhds hy)
  have hf₁ := hf.contDiffAt (hV.mem_nhds hy)
  have hX₁ := smoothDiff (coordGradient_smooth hG₁ hf₁ (hDet y hy))
  have hD : HasDerivWithinAt (fun s ↦ G (s, y)) D S t := matrixTimeDeriv hMod
  have hGd := (hG (t, y) ⟨ht, hy⟩).differentiableWithinAt (by simp)
  let L := fderivWithin ℝ G (S ×ˢ V) (t, y)
  have hd₀ : L (1, 0) = D :=
    ((hasTimeDeriv hGd hy).derivWithin (hS t ht)).symm.trans (hD.derivWithin (hS t ht))
  have hd₁ : L (0, X y) = B :=
    (congrArg (fun A : Coordinates n →L[ℝ] Sq n ↦ A (X y))
      (hasSpaceDeriv hGd ht hV hy).fderiv).symm
  have hGC := hGd.hasFDerivWithinAt.comp_hasDerivWithinAt t
    ((hasDerivWithinAt_id t S).prodMk (hVel z hz))
    (show MapsTo (fun s ↦ (s, F (s, z))) S (S ×ˢ V) from
      fun s hs ↦ ⟨hs, hMaps s hs hz⟩)
  change HasDerivWithinAt (fun s ↦ G (s, F (s, z))) (L (1, X y)) S t at hGC
  have hd : L (1, X y) = D + B := by
    calc
      L (1, X y) = L ((1, 0) + (0, X y)) := by simp
      _ = D + B := by rw [map_add, hd₀, hd₁]
  have hJ : HasDerivWithinAt (fun s ↦ jac (fun w ↦ F (s, w)) z) (K * J) S t :=
    hasTimeJacDeriv hF hS hU ht hz hclose hX₁ hVel
  have hJT := matTranspose.hasFDerivAt.comp_hasDerivWithinAt t hJ
  change HasDerivWithinAt (fun s ↦ (jac (fun w ↦ F (s, w)) z)ᵀ) ((K * J)ᵀ) S t at hJT
  have hP := hJT.mul ((hGC.congr_deriv hd).mul hJ)
  change HasDerivWithinAt (fun s ↦ pulledMetric (fun w ↦ G (s, w)) (fun w ↦ F (s, w)) z)
    ((K * J)ᵀ * (G₀ y * J) + Jᵀ * ((D + B) * J + G₀ y * (K * J))) S t at hP
  have hLie : B + Kᵀ * G₀ y + G₀ y * K = (2 : ℝ) • H := by
    ext a b
    exact lie_gradient (smoothDiff hG₁) hf₁ hX₁ (hDet y hy)
      (Filter.eventually_of_mem (hV.mem_nhds hy) hSym)
      (Filter.eventually_of_mem (hV.mem_nhds hy) fun v hv ↦
        coordGradient_metric G₀ f v (hDet v hv)) a b
  have hPE : (K * J)ᵀ * (G₀ y * J) + Jᵀ * ((D + B) * J + G₀ y * (K * J)) =
      (-2 : ℝ) • (Jᵀ * (R * J)) := by
    rw [Matrix.transpose_mul]
    calc
      _ = Jᵀ * ((D + (B + Kᵀ * G₀ y + G₀ y * K)) * J) := by noncomm_ring
      _ = _ := by
        rw [hLie]
        have he : D + (2 : ℝ) • H = (-2 : ℝ) • R := by
          dsimp only [D]
          module
        rw [he, Matrix.smul_mul, Matrix.mul_smul]
  refine ((matEntry i j).hasFDerivAt.comp_hasDerivWithinAt t
    (hP.congr_deriv hPE)).congr_deriv ?_
  rw [ricci_covariance hU hV hG₀ hF₀ (hMaps t ht) hSym hDet hJDet hz]
  change -2 * (Jᵀ * (R * J)) i j =
    -2 * ∑ a : Fin n, ∑ b : Fin n, R a b * J a i * J b j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring


section Charts

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]

private noncomputable abbrev model (n : ℕ) := 𝓘(ℝ, Coordinates n)

private theorem chart_diff (x : M) :
    (chartAt (Coordinates n) x).MDifferentiable (model n) (model n) :=
  mdifferentiable_chart x

private noncomputable def chartForm (g : MetricFamily n M) (t : ℝ) (x : M)
    (w : Coordinates n) : Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ :=
  let a := chartAt (Coordinates n) x
  let d : Coordinates n →L[ℝ] Coordinates n := mfderiv (model n) (model n) a.symm w
  let form : Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ := g t (a.symm w)
  form.bilinearComp d d

private theorem chartForm_entry (g : MetricFamily n M) (t : ℝ) (x : M)
    (w : Coordinates n) (i j : Fin n) :
    chartForm g t x w (Pi.single i 1) (Pi.single j 1) = metricInChart g t x w i j := rfl

private theorem matrix_bilinear (B : Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ)
    (u v : Coordinates n) :
    B u v = ∑ i : Fin n, ∑ j : Fin n,
      u i * B (Pi.single i 1) (Pi.single j 1) * v j := by
  conv_lhs => rw [apply_in_coordinates B u]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [apply_in_coordinates (B (Pi.single i 1)) v, Finset.mul_sum]
  simp only [smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem chartMetric_symm {T : Set ℝ} {g : MetricFamily n M}
    (hg : IsSmoothMetricFamily T g) {t : ℝ} (ht : t ∈ T) (x : M) (w : Coordinates n) :
    (metricInChart g t x w)ᵀ = metricInChart g t x w := by
  ext i j
  exact (hg.1 t ht _ _ _).1

private theorem chartMetric_det {T : Set ℝ} {g : MetricFamily n M}
    (hg : IsSmoothMetricFamily T g) {t : ℝ} (ht : t ∈ T) (x : M)
    {w : Coordinates n} (hw : w ∈ (chartAt (Coordinates n) x).target) :
    IsUnit (metricInChart g t x w).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.PosDef.isUnit
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · change (metricInChart g t x w)ᴴ = _
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial]
    exact congrArg (fun A : Sq n ↦ A i j) (chartMetric_symm hg ht x w)
  · intro u hu
    have hd := (chart_diff x).symm.mfderiv_injective hw
    have hn : mfderiv (model n) (model n) (chartAt (Coordinates n) x).symm w u ≠ 0 :=
      fun he ↦ hu (hd (he.trans (map_zero _).symm))
    have hp : 0 < chartForm g t x w u u := (hg.1 t ht _ _ 0).2 hn
    rw [matrix_bilinear] at hp
    simpa only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, ← mul_assoc,
      chartForm_entry] using hp

private noncomputable def chartMap (φ : Diffeomorphism n M) (x y : M)
    (w : Coordinates n) : Coordinates n :=
  chartAt (Coordinates n) y (φ ((chartAt (Coordinates n) x).symm w))

private theorem chartMap_deriv (φ : Diffeomorphism n M) (x y : M) {w : Coordinates n}
    (hw : w ∈ (chartAt (Coordinates n) x).target)
    (hy : φ ((chartAt (Coordinates n) x).symm w) ∈ (chartAt (Coordinates n) y).source) :
    fderiv ℝ (chartMap φ x y) w =
      (mfderiv (model n) (model n) (chartAt (Coordinates n) y)
        (φ ((chartAt (Coordinates n) x).symm w))).comp
        ((mfderiv (model n) (model n) φ ((chartAt (Coordinates n) x).symm w)).comp
          (mfderiv (model n) (model n) (chartAt (Coordinates n) x).symm w)) := by
  have h₁ := (chart_diff x).mdifferentiableAt_symm hw
  have h₂ := (φ.contMDiff.mdifferentiable (by simp)) ((chartAt (Coordinates n) x).symm w)
  have h₃ := (chart_diff y).mdifferentiableAt hy
  have h := h₃.hasMFDerivAt.comp w (h₂.hasMFDerivAt.comp w h₁.hasMFDerivAt)
  have hd : HasFDerivAt (chartMap φ x y) _ w :=
    (hasMFDerivAt_iff_hasFDerivAt (E := Coordinates n) (E' := Coordinates n)).mp h
  exact HasFDerivAt.fderiv (E := Coordinates n) (F := Coordinates n) hd

private theorem chartMap_det (φ : Diffeomorphism n M) (x y : M) {w : Coordinates n}
    (hw : w ∈ (chartAt (Coordinates n) x).target)
    (hy : φ ((chartAt (Coordinates n) x).symm w) ∈ (chartAt (Coordinates n) y).source) :
    IsUnit (jac (chartMap φ x y) w).det := by
  let a := (chartAt (Coordinates n) x).symm w
  let e₁ : Coordinates n ≃L[ℝ] Coordinates n := (chart_diff x).symm.mfderiv hw
  let e₂ : Coordinates n ≃L[ℝ] Coordinates n := φ.mfderivToContinuousLinearEquiv (by simp) a
  let e₃ : Coordinates n ≃L[ℝ] Coordinates n := (chart_diff y).mfderiv hy
  let e := (e₁.trans e₂).trans e₃
  have he : fderiv ℝ (chartMap φ x y) w = (e : Coordinates n →L[ℝ] Coordinates n) :=
    chartMap_deriv φ x y hw hy
  rw [jac, he, isUnit_iff_ne_zero]
  have hL : (e.symm : Coordinates n →L[ℝ] Coordinates n).comp
      (e : Coordinates n →L[ℝ] Coordinates n) =
      ContinuousLinearMap.id ℝ (Coordinates n) := by
    ext v i
    exact congrFun (e.symm_apply_apply v) i
  have hMat : jacMap (e.symm : Coordinates n →L[ℝ] Coordinates n) *
      jacMap (e : Coordinates n →L[ℝ] Coordinates n) = 1 := by
    rw [← jacMap_comp, hL]
    exact LinearMap.toMatrix'_id
  exact Matrix.det_ne_zero_of_left_inverse hMat

private theorem chartMetric_pullback {ψ : ℝ → Diffeomorphism n M} {g : MetricFamily n M}
    (s : ℝ) (x y : M) {w : Coordinates n}
    (hw : w ∈ (chartAt (Coordinates n) x).target)
    (hy : ψ s ((chartAt (Coordinates n) x).symm w) ∈ (chartAt (Coordinates n) y).source) :
    metricInChart (pullback ψ g) s x w =
      pulledMetric (metricInChart g s y) (chartMap (ψ s) x y) w := by
  let a := chartAt (Coordinates n) x
  let b := chartAt (Coordinates n) y
  let z := ψ s (a.symm w)
  let v := b z
  let d := fderiv ℝ (chartMap (ψ s) x y) w
  let A : Coordinates n →L[ℝ] Coordinates n := mfderiv (model n) (model n) a.symm w
  let B : Coordinates n →L[ℝ] Coordinates n := mfderiv (model n) (model n) b.symm v
  let C : Coordinates n →L[ℝ] Coordinates n := mfderiv (model n) (model n) (ψ s) (a.symm w)
  have hBA (u : Coordinates n) : B (d u) = C (A u) := by
    have he := congrArg (fun L : Coordinates n →L[ℝ] Coordinates n ↦ L (C (A u)))
      ((chart_diff y).symm_comp_deriv hy)
    change B (d u) = _
    rw [show d = _ from chartMap_deriv (ψ s) x y hw hy]
    exact he
  ext i j
  have hform : chartForm g s y v (d (Pi.single i 1)) (d (Pi.single j 1)) =
      metricInChart (pullback ψ g) s x w i j := by
    change g s (b.symm v) (B (d (Pi.single i 1))) (B (d (Pi.single j 1))) =
      g s z (C (A (Pi.single i 1))) (C (A (Pi.single j 1)))
    rw [show b.symm v = z from b.left_inv hy, hBA, hBA]
  rw [← hform, matrix_bilinear]
  simp only [pulledMetric, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [chartForm_entry, jac_apply, jac_apply, mul_assoc]
  rfl

private theorem chartGradient_velocity {T : Set ℝ} {ψ : ℝ → Diffeomorphism n M}
    {g : MetricFamily n M} {f : ℝ → M → ℝ}
    (hg : IsSmoothMetricFamily T g) (hGrad : MovesByGradient T ψ g f)
    {t : ℝ} (ht : t ∈ T)
    (hf : MDifferentiable (model n) 𝓘(ℝ, ℝ) (f t))
    (x y : M) {w : Coordinates n}
    (hw : ψ t ((chartAt (Coordinates n) x).symm w) ∈ (chartAt (Coordinates n) y).source) :
    HasDerivWithinAt (fun s ↦ chartMap (ψ s) x y w)
      (coordGradient (metricInChart g t y) (fun a ↦ f t ((chartAt (Coordinates n) y).symm a))
        (chartMap (ψ t) x y w)) T t := by
  let a := (chartAt (Coordinates n) x).symm w
  let b := chartAt (Coordinates n) y
  let z := ψ t a
  let p := b z
  let B : Coordinates n →L[ℝ] Coordinates n := mfderiv (model n) (model n) b z
  let A : Coordinates n →L[ℝ] Coordinates n := mfderiv (model n) (model n) b.symm p
  obtain ⟨v, hv, h⟩ := hGrad t ht a
  have hv' := ((chart_diff y).mdifferentiableAt hw).hasMFDerivAt.comp_hasMFDerivWithinAt t hv
  have hp : p ∈ b.target := b.map_source hw
  have hBA : A (B v) = v := congrArg (fun L : Coordinates n →L[ℝ] Coordinates n ↦ L v)
    ((chart_diff y).symm_comp_deriv hw)
  have hdf : fderiv ℝ (fun a ↦ f t (b.symm a)) p =
      (mfderiv (model n) 𝓘(ℝ, ℝ) (f t) (b.symm p) : Coordinates n →L[ℝ] ℝ).comp A := by
    have hd : HasFDerivAt (fun a : Coordinates n ↦ f t (b.symm a)) _ p :=
      (hasMFDerivAt_iff_hasFDerivAt (E := Coordinates n) (E' := ℝ)).mp
        ((hf (b.symm p)).hasMFDerivAt.comp p
          ((chart_diff y).mdifferentiableAt_symm hp).hasMFDerivAt)
    exact HasFDerivAt.fderiv (E := Coordinates n) (F := ℝ) hd
  have hEq : (metricInChart g t y p) *ᵥ (B v) =
      (fun i ↦ coordinateDerivative i (fun a ↦ f t (b.symm a)) p) := by
    ext i
    have h₁ := apply_in_coordinates
      ((chartForm g t y p (Pi.single i 1))) (B v)
    have h₂ : chartForm g t y p (Pi.single i 1) (B v) =
        g t z v (A (Pi.single i 1)) := by
      change g t (b.symm p) (A (Pi.single i 1)) (A (B v)) = _
      rw [show b.symm p = z from b.left_inv hw, hBA]
      exact (hg.1 t ht _ _ _).1
    rw [h₂] at h₁
    simp only [smul_eq_mul, chartForm_entry] at h₁
    rw [coordinateDerivative, hdf]
    change (∑ j : Fin n, metricInChart g t y p i j * B v j) =
      mfderiv (model n) 𝓘(ℝ, ℝ) (f t) (b.symm p) (A (Pi.single i 1))
    rw [show b.symm p = z from b.left_inv hw]
    have hgdf : g t z v (A (Pi.single i 1)) =
        mfderiv (model n) 𝓘(ℝ, ℝ) (f t) z (A (Pi.single i 1)) := h _
    rw [← hgdf, h₁]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hV : B v = coordGradient (metricInChart g t y) (fun a ↦ f t (b.symm a)) p := by
    unfold coordGradient
    change B v = (metricInChart g t y p)⁻¹ *ᵥ
      (fun i ↦ coordinateDerivative i (fun a ↦ f t (b.symm a)) p)
    rw [← hEq]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (chartMetric_det hg ht y hp),
      Matrix.one_mulVec]
  have htime : HasDerivWithinAt (fun s ↦ chartMap (ψ s) x y w) (B v) T t := by
    have hF : HasFDerivWithinAt (fun s : ℝ ↦ chartMap (ψ s) x y w)
        (B.comp ((ContinuousLinearMap.id ℝ ℝ).smulRight v)) T t :=
      (hasMFDerivWithinAt_iff_hasFDerivWithinAt (E := ℝ) (E' := Coordinates n)).mp hv'
    have hd := HasFDerivWithinAt.hasDerivWithinAt (F := Coordinates n) hF
    apply hd.congr_deriv
    change B ((1 : ℝ) • (show Coordinates n from v)) = B v
    rw [one_smul]
  exact htime.congr_deriv hV

end Charts

end OMA.MO421532

open OMA.MO421532
open scoped Matrix.Norms.Operator


set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_421532.main := by
  intro n M _ _ _ _ _ T hT hTime hZero g f ψ hg hf hψ hInit hGradient hModified
  intro t ht x i j
  let a := chartAt (Coordinates n) x
  let y := ψ t x
  let b := chartAt (Coordinates n) y
  let z := a x
  let V := b.target
  have hx : x ∈ a.source := mem_chart_source _ x
  have hy : y ∈ b.source := mem_chart_source _ y
  have hz : z ∈ a.target := a.map_source hx
  have hax : a.symm z = x := a.left_inv hx
  let P (p : ℝ × Coordinates n) := (p.1, a.symm p.2)
  have hP : ContMDiffOn (𝓘(ℝ, ℝ).prod (model n)) (𝓘(ℝ, ℝ).prod (model n)) ∞
      P (T ×ˢ a.target) := by
    apply contMDiffOn_fst.prodMk
    exact (contMDiffOn_chart_symm (I := model n) (x := x)).comp contMDiffOn_snd
      (fun _ hp ↦ (show _ ∧ _ from hp).2)
  have hΨ : ContMDiffOn (𝓘(ℝ, ℝ).prod (model n)) (model n) ∞
      (fun p : ℝ × Coordinates n ↦ ψ p.1 (a.symm p.2)) (T ×ˢ a.target) :=
    hψ.comp hP (fun _ hp ↦ ⟨(show _ ∧ _ from hp).1, mem_univ _⟩)
  have hn : (fun p : ℝ × Coordinates n ↦ ψ p.1 (a.symm p.2)) ⁻¹' b.source ∈
      nhdsWithin (t, z) (T ×ˢ a.target) :=
    (hΨ.continuousOn (t, z) ⟨ht, hz⟩) (b.open_source.mem_nhds (by
      change ψ t (a.symm z) ∈ b.source
      rw [hax]
      exact hy))
  obtain ⟨I₁, hI₁, U₁, hU₁, hpatch₁⟩ := mem_nhdsWithin_prod_iff.mp hn
  obtain ⟨I₂, hI₂, hI⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hI₁
  obtain ⟨U₂, hU₂, hU₂sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU₁
  obtain ⟨l, r, htr, hIoo⟩ := mem_nhds_iff_exists_Ioo_subset.mp hI₂
  obtain ⟨W, hWsub, hWo, hzW⟩ := mem_nhds_iff.mp hU₂
  let S := T ∩ Ioo l r
  let U := W ∩ a.target
  have hSsub : S ⊆ T := inter_subset_left
  have hUsub : U ⊆ a.target := inter_subset_right
  have hUo : IsOpen U := hWo.inter a.open_target
  have htS : t ∈ S := ⟨ht, htr⟩
  have hzU : z ∈ U := ⟨hzW, hz⟩
  have hPatch (s : ℝ) (hs : s ∈ S) (w : Coordinates n) (hw : w ∈ U) :
      ψ s (a.symm w) ∈ b.source :=
    hpatch₁ (show (s, w) ∈ I₁ ×ˢ U₁ from
      ⟨hI ⟨hIoo hs.2, hs.1⟩, hU₂sub ⟨hWsub hw.1, hw.2⟩⟩)
  have hS : UniqueDiffOn ℝ S := hTime.inter isOpen_Ioo
  have hclose := interval_closure_interior (hT.inter (inferInstance : (Ioo l r).OrdConnected)) hS htS
  let F (p : ℝ × Coordinates n) := chartMap (ψ p.1) x y p.2
  let G (p : ℝ × Coordinates n) := metricInChart g p.1 y p.2
  let f₀ (w : Coordinates n) := f t (b.symm w)
  have hFC : ContMDiffOn (𝓘(ℝ, ℝ).prod (model n)) (model n) ∞ F (S ×ˢ U) :=
    (contMDiffOn_chart (I := model n) (x := y)).comp
      (hΨ.mono (prod_mono hSsub hUsub)) (fun p hp ↦ hPatch p.1 hp.1 p.2 hp.2)
  have hF : ContDiffOn ℝ ∞ F (S ×ˢ U) := by
    rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hFC
  have hG : ContDiffOn ℝ ∞ G (S ×ˢ V) :=
    matrixSmoothOn fun k l ↦ (hg.2 y k l).mono (prod_mono hSsub subset_rfl)
  have hft : ContMDiff (model n) 𝓘(ℝ, ℝ) ∞ (f t) := by
    rw [← contMDiffOn_univ]
    exact hf.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (show MapsTo (fun w : M ↦ (t, w)) univ (T ×ˢ univ) from fun _ hw ↦ ⟨ht, hw⟩)
  have hf₀ : ContDiffOn ℝ ∞ f₀ V :=
    (hft.comp_contMDiffOn (contMDiffOn_chart_symm (I := model n) (x := y))).contDiffOn
  have hMap (s : ℝ) (hs : s ∈ S) : MapsTo (fun w ↦ F (s, w)) U V :=
    fun w hw ↦ b.map_source (hPatch s hs w hw)
  have hJ (w : Coordinates n) (hw : w ∈ U) :
      IsUnit (jac (fun w' ↦ F (t, w')) w).det :=
    chartMap_det (ψ t) x y (hUsub hw) (hPatch t htS w hw)
  have hVel (w : Coordinates n) (hw : w ∈ U) :
      HasDerivWithinAt (fun s ↦ F (s, w))
        (coordGradient (fun v ↦ G (t, v)) f₀ (F (t, w))) S t :=
    (chartGradient_velocity hg hGradient ht (hft.mdifferentiable (by simp)) x y
      (hPatch t htS w hw)).mono hSsub
  have hFz : F (t, z) = b y := by change b (ψ t (a.symm z)) = b y; rw [hax]
  have hMod (k l : Fin n) :
      HasDerivWithinAt (fun s ↦ G (s, F (t, z)) k l)
        (-2 * (ricci (fun w ↦ G (t, w)) (F (t, z)) k l +
          hessian (fun w ↦ G (t, w)) f₀ (F (t, z)) k l)) S t := by
    rw [hFz]
    exact (hModified t ht y k l).mono hSsub
  have hPull (s : ℝ) (hs : s ∈ S) (w : Coordinates n) (hw : w ∈ U) :
      metricInChart (pullback ψ g) s x w =
        pulledMetric (fun v ↦ G (s, v)) (fun v ↦ F (s, v)) w :=
    chartMetric_pullback s x y (hUsub hw) (hPatch s hs w hw)
  have hRic : ricci (metricInChart (pullback ψ g) t x) z i j =
      ricci (pulledMetric (fun v ↦ G (t, v)) (fun v ↦ F (t, v))) z i j :=
    ricci_congr (Filter.eventually_of_mem (hUo.mem_nhds hzU) (hPull t htS)) i j
  have h := evolve_pulled hS hUo b.open_target htS hzU hclose hG hF hf₀ hMap
    (fun w _ ↦ chartMetric_symm hg ht y w)
    (fun _ hw ↦ chartMetric_det hg ht y hw) hJ hVel hMod i j
  change HasDerivWithinAt (fun s ↦ metricInChart (pullback ψ g) s x z i j)
    (-2 * ricci (metricInChart (pullback ψ g) t x) z i j) T t
  have hST : S =ᶠ[nhds t] T := by
    filter_upwards [isOpen_Ioo.mem_nhds htr] with s hs
    exact propext ⟨fun h ↦ h.1, fun h ↦ ⟨h, hs⟩⟩
  rw [← hasDerivWithinAt_congr_set hST, hRic]
  exact h.congr_of_mem (fun s hs ↦ congrArg (fun A : Sq n ↦ A i j) (hPull s hs z hzU)) htS
