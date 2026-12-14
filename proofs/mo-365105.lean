import OMAStatements.S_mo_365105

/-!
# Disproof of MO 365105: Characterization of topological entropy?

We disprove `OMA.S_mo_365105.main` by constructing the suspension flow of Arnold's cat map
$A = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix} \in \mathrm{SL}(2, \mathbb{Z})$ on the
compact connected smooth $3$-manifold $M_A = \mathbb{R}^3 / (\mathbb{Z}^2 \rtimes_A \mathbb{Z})$
endowed with the left-invariant $\mathrm{Sol}^3$ Riemannian metric
$$g(\xi, \eta, s) = e^{2 \mu s} d\xi^2 + e^{-2 \mu s} d\eta^2 + ds^2, \qquad
\mu = \log \lambda = \log\!\left(\frac{3 + \sqrt{5}}{2}\right) > 0.$$

1. The vertical flow $\Phi_t([\xi, \eta, s]) = [\xi, \eta, s + t]$ is a smooth Anosov flow
   with $C = 1$, exponent $\mu = \log \lambda > 0$, $E^u = \mathbb{R} \partial_\xi$,
   $E^s = \mathbb{R} \partial_\eta$, $V = \partial_s$.
2. By covering the compact fundamental domain with an explicit dynamical grid of size
   $O(\lambda^m)$, its topological entropy satisfies $h_{\mathrm{top}}(\Phi_1) \le \mu$.
3. For every metric $d$ bi-Lipschitz equivalent to the Riemannian distance $d_0$ induced by $g$,
   evaluating $\Phi_1^k$ along the unstable leaf at the origin yields $L_d(\Phi_1) \ge \mu$,
   hence $3 L_d(\Phi_1) \ge 3 \mu$.
4. Therefore $\inf_{d \in D(M_A)} 3 L_d(\Phi_1) \ge 3 \mu > \mu \ge h_{\mathrm{top}}(\Phi_1)$.
-/

open scoped Manifold ContDiff Topology
open OMA.S_mo_365105

namespace OMA.P_mo_365105

/-! ## Section 1: Eigenbasis of Arnold's Cat Map and the Group `Γ = ℤ² ⋊_A ℤ` -/

abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def mkE3 (x y z : ℝ) : E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

@[simp] lemma mkE3_zero (x y z : ℝ) : mkE3 x y z 0 = x := rfl
@[simp] lemma mkE3_one (x y z : ℝ) : mkE3 x y z 1 = y := rfl
@[simp] lemma mkE3_two (x y z : ℝ) : mkE3 x y z 2 = z := rfl

lemma E3_ext {p q : E3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma mkE3_eta (p : E3) : mkE3 (p 0) (p 1) (p 2) = p :=
  E3_ext rfl rfl rfl

lemma norm_E3_sq (p : E3) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

lemma abs_coord_le_norm (p : E3) (i : Fin 3) : |p i| ≤ ‖p‖ := by
  have h := norm_E3_sq p
  have hsq : (p i) ^ 2 ≤ ‖p‖ ^ 2 := by
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  have h1 : |p i| ≤ |‖p‖| := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg p)] at h1

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- Leading eigenvalue `λ = (3 + √5) / 2 = φ²` of `A = [[2, 1], [1, 1]]`. -/
noncomputable def lam : ℝ := (3 + Real.sqrt 5) / 2

/-- Lyapunov exponent `μ = log λ > 0`. -/
noncomputable def mu : ℝ := Real.log lam

lemma sqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  have h1 : (2 : ℝ) ^ 2 < 5 := by norm_num
  have h2 : Real.sqrt ((2 : ℝ) ^ 2) < Real.sqrt 5 := Real.sqrt_lt_sqrt (by positivity) h1
  rwa [Real.sqrt_sq (by positivity)] at h2

lemma phi_pos : 0 < phi := by
  unfold phi; linarith [sqrt5_gt_two]

lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma lam_eq_phi_sq : lam = phi ^ 2 := by
  unfold lam phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma lam_gt_two : (2 : ℝ) < lam := by
  unfold lam; linarith [sqrt5_gt_two]

lemma lam_gt_one : (1 : ℝ) < lam := by linarith [lam_gt_two]

lemma lam_pos : 0 < lam := by linarith [lam_gt_one]

lemma mu_pos : 0 < mu := Real.log_pos lam_gt_one

lemma exp_mu : Real.exp mu = lam := Real.exp_log lam_pos

lemma exp_neg_mu : Real.exp (-mu) = lam⁻¹ := by
  rw [Real.exp_neg, exp_mu]

lemma lam_inv_eq : lam⁻¹ = (3 - Real.sqrt 5) / 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hprod : lam * ((3 - Real.sqrt 5) / 2) = 1 := by
    unfold lam; nlinarith
  exact inv_eq_of_mul_eq_one_right hprod

/-- Orthonormal eigenbasis coefficients `c = φ / √(1 + φ²)` and `s₀ = 1 / √(1 + φ²)`. -/
noncomputable def ec : ℝ := phi / Real.sqrt (1 + phi ^ 2)
noncomputable def es : ℝ := 1 / Real.sqrt (1 + phi ^ 2)

lemma ec_sq_add_es_sq : ec ^ 2 + es ^ 2 = 1 := by
  unfold ec es
  have hpos : (0 : ℝ) < 1 + phi ^ 2 := by positivity
  have hsq : Real.sqrt (1 + phi ^ 2) ^ 2 = 1 + phi ^ 2 := Real.sq_sqrt hpos.le
  have hne : Real.sqrt (1 + phi ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp
  linarith

lemma eig_u_rel1 : 2 * ec + es = lam * ec := by
  unfold ec es
  have h1 : 2 * phi + 1 = lam * phi := by
    rw [lam_eq_phi_sq]; nlinarith [phi_sq]
  have hne : Real.sqrt (1 + phi ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp; linarith

lemma eig_u_rel2 : ec + es = lam * es := by
  unfold ec es
  have h1 : phi + 1 = lam := by rw [lam_eq_phi_sq, phi_sq]
  have hne : Real.sqrt (1 + phi ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp; linarith

lemma eig_s_rel1 : -2 * es + ec = lam⁻¹ * (-es) := by
  unfold ec es
  have h1 : phi - 2 = -lam⁻¹ := by
    rw [lam_inv_eq]; unfold phi; ring
  have hne : Real.sqrt (1 + phi ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc -2 * (1 / Real.sqrt (1 + phi ^ 2)) + phi / Real.sqrt (1 + phi ^ 2)
      = (phi - 2) / Real.sqrt (1 + phi ^ 2) := by ring
    _ = (-lam⁻¹) / Real.sqrt (1 + phi ^ 2) := by rw [h1]
    _ = lam⁻¹ * -(1 / Real.sqrt (1 + phi ^ 2)) := by ring

lemma eig_s_rel2 : -es + ec = lam⁻¹ * ec := by
  unfold ec es
  have h1 : phi - 1 = lam⁻¹ * phi := by
    rw [lam_inv_eq]; unfold phi
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  calc -(1 / Real.sqrt (1 + phi ^ 2)) + phi / Real.sqrt (1 + phi ^ 2)
      = (phi - 1) / Real.sqrt (1 + phi ^ 2) := by ring
    _ = (lam⁻¹ * phi) / Real.sqrt (1 + phi ^ 2) := by rw [h1]
    _ = lam⁻¹ * (phi / Real.sqrt (1 + phi ^ 2)) := by ring

/-- Eigenbasis coordinates `(α(m), β(m))` of an integer vector `m = (m₁, m₂) ∈ ℤ²`. -/
noncomputable def alphaC (m1 m2 : ℤ) : ℝ := ec * (m1 : ℝ) + es * (m2 : ℝ)
noncomputable def betaC (m1 m2 : ℤ) : ℝ := -es * (m1 : ℝ) + ec * (m2 : ℝ)

lemma alphaC_sq_add_betaC_sq (m1 m2 : ℤ) :
    alphaC m1 m2 ^ 2 + betaC m1 m2 ^ 2 = (m1 : ℝ) ^ 2 + (m2 : ℝ) ^ 2 := by
  unfold alphaC betaC
  have h := ec_sq_add_es_sq
  nlinarith

lemma alphaC_add (a1 a2 b1 b2 : ℤ) :
    alphaC (a1 + b1) (a2 + b2) = alphaC a1 a2 + alphaC b1 b2 := by
  unfold alphaC; push_cast; ring

lemma betaC_add (a1 a2 b1 b2 : ℤ) :
    betaC (a1 + b1) (a2 + b2) = betaC a1 a2 + betaC b1 b2 := by
  unfold betaC; push_cast; ring

lemma alphaC_neg (a1 a2 : ℤ) : alphaC (-a1) (-a2) = -alphaC a1 a2 := by
  unfold alphaC; push_cast; ring

lemma betaC_neg (a1 a2 : ℤ) : betaC (-a1) (-a2) = -betaC a1 a2 := by
  unfold betaC; push_cast; ring

/-- Action of `A = [[2, 1], [1, 1]]` and `A⁻¹ = [[1, -1], [-1, 2]]` on `ℤ × ℤ`. -/
def matA (v : ℤ × ℤ) : ℤ × ℤ := (2 * v.1 + v.2, v.1 + v.2)
def matAInv (v : ℤ × ℤ) : ℤ × ℤ := (v.1 - v.2, -v.1 + 2 * v.2)

lemma matA_matAInv (v : ℤ × ℤ) : matA (matAInv v) = v := by
  rcases v with ⟨a, b⟩; ext <;> simp [matA, matAInv] <;> ring

lemma matAInv_matA (v : ℤ × ℤ) : matAInv (matA v) = v := by
  rcases v with ⟨a, b⟩; ext <;> simp [matA, matAInv] <;> ring

def matPow : ℤ → ℤ × ℤ → ℤ × ℤ
  | Int.ofNat n, v => matA^[n] v
  | Int.negSucc n, v => matAInv^[n + 1] v

lemma matPow_zero (v : ℤ × ℤ) : matPow 0 v = v := rfl

lemma matPow_one_add (k : ℤ) (v : ℤ × ℤ) : matPow (k + 1) v = matA (matPow k v) := by
  cases k with
  | ofNat n =>
    change matA^[n + 1] v = matA (matA^[n] v)
    rw [Function.iterate_succ_apply']
  | negSucc n =>
    cases n with
    | zero =>
      change matPow 0 v = matA (matAInv v)
      rw [matPow_zero, matA_matAInv]
    | succ m =>
      have hsub : (Int.negSucc (m + 1) + 1 : ℤ) = Int.negSucc m := by omega
      rw [hsub]
      change matAInv^[m + 1] v = matA (matAInv^[m + 2] v)
      rw [Function.iterate_succ_apply' matAInv (m + 1) v, matA_matAInv]

lemma matPow_sub_one (k : ℤ) (v : ℤ × ℤ) : matPow (k - 1) v = matAInv (matPow k v) := by
  have h := matPow_one_add (k - 1) v
  have hk : k - 1 + 1 = k := by omega
  rw [hk] at h
  rw [h, matAInv_matA]

lemma matPow_add (k₁ k₂ : ℤ) (v : ℤ × ℤ) : matPow (k₁ + k₂) v = matPow k₁ (matPow k₂ v) := by
  induction k₁ using Int.induction_on with
  | zero => simp [matPow_zero]
  | succ i ih =>
    have h1 : (i : ℤ) + 1 + k₂ = ((i : ℤ) + k₂) + 1 := by omega
    rw [h1, matPow_one_add, ih, ← matPow_one_add]
  | pred i ih =>
    have h1 : (-(i : ℤ) - 1) + k₂ = (-(i : ℤ) + k₂) - 1 := by omega
    rw [h1, matPow_sub_one, ih, ← matPow_sub_one]

lemma alphaC_matA (v : ℤ × ℤ) : alphaC (matA v).1 (matA v).2 = lam * alphaC v.1 v.2 := by
  rcases v with ⟨a, b⟩
  simp only [matA, alphaC]
  push_cast
  linear_combination (a : ℝ) * eig_u_rel1 + (b : ℝ) * eig_u_rel2

lemma betaC_matA (v : ℤ × ℤ) : betaC (matA v).1 (matA v).2 = lam⁻¹ * betaC v.1 v.2 := by
  rcases v with ⟨a, b⟩
  simp only [matA, betaC]
  push_cast
  linear_combination (a : ℝ) * eig_s_rel1 + (b : ℝ) * eig_s_rel2

lemma alphaC_matAInv (v : ℤ × ℤ) : alphaC (matAInv v).1 (matAInv v).2 = lam⁻¹ * alphaC v.1 v.2 := by
  have h := alphaC_matA (matAInv v)
  rw [matA_matAInv] at h
  have hne : lam ≠ 0 := lam_pos.ne'
  field_simp at h ⊢
  linarith

lemma betaC_matAInv (v : ℤ × ℤ) : betaC (matAInv v).1 (matAInv v).2 = lam * betaC v.1 v.2 := by
  have h := betaC_matA (matAInv v)
  rw [matA_matAInv] at h
  have hne : lam ≠ 0 := lam_pos.ne'
  field_simp at h ⊢
  linarith

lemma alphaC_matPow (k : ℤ) (v : ℤ × ℤ) :
    alphaC (matPow k v).1 (matPow k v).2 = Real.exp ((k : ℝ) * mu) * alphaC v.1 v.2 := by
  induction k using Int.induction_on with
  | zero => simp [matPow_zero]
  | succ i ih =>
    rw [matPow_one_add, alphaC_matA, ih]
    push_cast
    rw [add_mul, one_mul, Real.exp_add, exp_mu]
    ring
  | pred i ih =>
    rw [matPow_sub_one, alphaC_matAInv, ih]
    push_cast
    rw [sub_mul, one_mul, Real.exp_sub, exp_mu]
    ring

lemma betaC_matPow (k : ℤ) (v : ℤ × ℤ) :
    betaC (matPow k v).1 (matPow k v).2 = Real.exp (-(k : ℝ) * mu) * betaC v.1 v.2 := by
  induction k using Int.induction_on with
  | zero => simp [matPow_zero]
  | succ i ih =>
    rw [matPow_one_add, betaC_matA, ih]
    push_cast
    have hexp : -((i : ℝ) + 1) * mu = -(i : ℝ) * mu + (-mu) := by ring
    rw [hexp, Real.exp_add, exp_neg_mu]
    ring
  | pred i ih =>
    rw [matPow_sub_one, betaC_matAInv, ih]
    push_cast
    have hexp : -(-(i : ℝ) - 1) * mu = -(-(i : ℝ)) * mu + mu := by ring
    rw [hexp, Real.exp_add, exp_mu]
    ring

/-- The discrete cocompact lattice `Γ = ℤ² ⋊_A ℤ`. -/
structure Gamma where
  m1 : ℤ
  m2 : ℤ
  k : ℤ
  deriving DecidableEq

lemma Gamma.ext {g₁ g₂ : Gamma} (h1 : g₁.m1 = g₂.m1) (h2 : g₁.m2 = g₂.m2)
    (h3 : g₁.k = g₂.k) : g₁ = g₂ := by
  cases g₁; cases g₂; congr

def Gamma.one : Gamma := ⟨0, 0, 0⟩

def Gamma.mul (g₁ g₂ : Gamma) : Gamma :=
  let v := matPow g₁.k (g₂.m1, g₂.m2)
  ⟨g₁.m1 + v.1, g₁.m2 + v.2, g₁.k + g₂.k⟩

def Gamma.inv (g : Gamma) : Gamma :=
  let v := matPow (-g.k) (g.m1, g.m2)
  ⟨-v.1, -v.2, -g.k⟩

/-- The diagonal linear part `L_k(ξ, η, s) = (e^{kμ} ξ, e^{-kμ} η, s)` of `act g`. -/
noncomputable def actLin (k : ℤ) : E3 →L[ℝ] E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (LinearMap.toContinuousLinearMap
      { toFun := fun p => ![Real.exp ((k : ℝ) * mu) * p 0, Real.exp (-(k : ℝ) * mu) * p 1, p 2]
        map_add' := fun p q => by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun r p => by ext i; fin_cases i <;> simp [mul_left_comm] })

@[simp] lemma actLin_zero (k : ℤ) (p : E3) : actLin k p 0 = Real.exp ((k : ℝ) * mu) * p 0 := rfl
@[simp] lemma actLin_one (k : ℤ) (p : E3) : actLin k p 1 = Real.exp (-(k : ℝ) * mu) * p 1 := rfl
@[simp] lemma actLin_two (k : ℤ) (p : E3) : actLin k p 2 = p 2 := rfl

lemma actLin_zero_k (p : E3) : actLin 0 p = p := by
  apply E3_ext <;> simp

lemma actLin_add (k₁ k₂ : ℤ) (p : E3) : actLin (k₁ + k₂) p = actLin k₁ (actLin k₂ p) := by
  apply E3_ext
  · simp only [actLin_zero]; push_cast; rw [add_mul, Real.exp_add]; ring
  · simp only [actLin_one]; push_cast; rw [neg_add, add_mul, Real.exp_add]; ring
  · simp

/-- The affine action of `Γ` on `ℝ³`. -/
noncomputable def act (g : Gamma) (p : E3) : E3 :=
  actLin g.k p + mkE3 (alphaC g.m1 g.m2) (betaC g.m1 g.m2) (-(g.k : ℝ))

@[simp] lemma act_zero_coord (g : Gamma) (p : E3) :
    act g p 0 = Real.exp ((g.k : ℝ) * mu) * p 0 + alphaC g.m1 g.m2 := rfl
@[simp] lemma act_one_coord (g : Gamma) (p : E3) :
    act g p 1 = Real.exp (-(g.k : ℝ) * mu) * p 1 + betaC g.m1 g.m2 := rfl
@[simp] lemma act_two_coord (g : Gamma) (p : E3) :
    act g p 2 = p 2 - (g.k : ℝ) := by
  change p 2 + -(g.k : ℝ) = p 2 - (g.k : ℝ); ring

lemma act_one (p : E3) : act Gamma.one p = p := by
  apply E3_ext <;> simp [Gamma.one, alphaC, betaC]

lemma act_mul (g₁ g₂ : Gamma) (p : E3) : act (Gamma.mul g₁ g₂) p = act g₁ (act g₂ p) := by
  apply E3_ext
  · simp only [act_zero_coord, Gamma.mul, alphaC_add, alphaC_matPow]
    push_cast
    rw [add_mul, Real.exp_add]
    ring
  · simp only [act_one_coord, Gamma.mul, betaC_add, betaC_matPow]
    push_cast
    rw [neg_add, add_mul, Real.exp_add]
    ring
  · simp only [act_two_coord, Gamma.mul]
    push_cast
    ring

lemma act_inv_act (g : Gamma) (p : E3) : act (Gamma.inv g) (act g p) = p := by
  apply E3_ext
  · simp only [act_zero_coord, Gamma.inv, alphaC_neg, alphaC_matPow]
    push_cast
    rw [neg_mul, mul_add, ← mul_assoc, ← Real.exp_add]
    simp
  · simp only [act_one_coord, Gamma.inv, betaC_neg, betaC_matPow]
    push_cast
    rw [neg_neg, mul_add, ← mul_assoc, ← Real.exp_add]
    have h1 : (g.k : ℝ) * mu + -(g.k : ℝ) * mu = 0 := by ring
    rw [h1, Real.exp_zero, one_mul]
    ring
  · simp only [act_two_coord, Gamma.inv]
    push_cast; ring

lemma act_act_inv (g : Gamma) (p : E3) : act g (act (Gamma.inv g) p) = p := by
  have h1 := act_inv_act (Gamma.inv g) p
  have hinv : Gamma.inv (Gamma.inv g) = g := by
    rcases g with ⟨m1, m2, k⟩
    apply Gamma.ext <;> simp only [Gamma.inv, neg_neg]
    · have hm : matPow k (-((matPow (-k) (m1, m2)).1), -((matPow (-k) (m1, m2)).2)) =
          (-(matPow k (matPow (-k) (m1, m2))).1, -(matPow k (matPow (-k) (m1, m2))).2) := by
        have hlin : ∀ (j : ℤ) (v : ℤ × ℤ), matPow j (-v.1, -v.2) = (-(matPow j v).1, -(matPow j v).2) := by
          intro j v
          induction j using Int.induction_on with
          | zero => simp [matPow_zero]
          | succ n ih => rw [matPow_one_add, matPow_one_add, ih]; simp [matA]; omega
          | pred n ih => rw [matPow_sub_one, matPow_sub_one, ih]; simp [matAInv]; omega
        exact hlin k (matPow (-k) (m1, m2))
      rw [← matPow_add, add_neg_cancel, matPow_zero] at hm
      have h0 := congrArg Prod.fst hm
      dsimp at h0; omega
    · have hlin : ∀ (j : ℤ) (v : ℤ × ℤ), matPow j (-v.1, -v.2) = (-(matPow j v).1, -(matPow j v).2) := by
        intro j v
        induction j using Int.induction_on with
        | zero => simp [matPow_zero]
        | succ n ih => rw [matPow_one_add, matPow_one_add, ih]; simp [matA]; omega
        | pred n ih => rw [matPow_sub_one, matPow_sub_one, ih]; simp [matAInv]; omega
      have hm := hlin k (matPow (-k) (m1, m2))
      rw [← matPow_add, add_neg_cancel, matPow_zero] at hm
      have h0 := congrArg Prod.snd hm
      dsimp at h0; omega
  rwa [hinv] at h1

lemma act_contDiff (g : Gamma) : ContDiff ℝ ⊤ (act g) := by
  unfold act
  exact (actLin g.k).contDiff.add contDiff_const

lemma act_continuous (g : Gamma) : Continuous (act g) := (act_contDiff g).continuous

lemma act_hasFDerivAt (g : Gamma) (p : E3) : HasFDerivAt (act g) (actLin g.k) p := by
  unfold act
  simpa using (actLin g.k).hasFDerivAt.add_const
    (mkE3 (alphaC g.m1 g.m2) (betaC g.m1 g.m2) (-(g.k : ℝ)))

noncomputable def actHomeo (g : Gamma) : E3 ≃ₜ E3 where
  toFun := act g
  invFun := act (Gamma.inv g)
  left_inv := act_inv_act g
  right_inv := act_act_inv g
  continuous_toFun := act_continuous g
  continuous_invFun := act_continuous (Gamma.inv g)

/-! ## Section 2: The Compact Connected Smooth 3-Manifold `Sol3 = ℝ³ / Γ` -/

def solSetoid : Setoid E3 where
  r p q := ∃ g : Gamma, act g p = q
  iseqv :=
    { refl := fun p => ⟨Gamma.one, act_one p⟩
      symm := fun ⟨g, hg⟩ => ⟨Gamma.inv g, by rw [← hg, act_inv_act]⟩
      trans := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨Gamma.mul g₂ g₁, by rw [act_mul, h₁, h₂]⟩ }

def Sol3 : Type := Quotient solSetoid

instance : TopologicalSpace Sol3 := instTopologicalSpaceQuotient

def proj : E3 → Sol3 := Quotient.mk solSetoid

noncomputable def solOut (x : Sol3) : E3 := Quotient.out (s := solSetoid) x

lemma proj_solOut (x : Sol3) : proj (solOut x) = x := Quotient.out_eq x

lemma proj_surjective : Function.Surjective proj := Quotient.mk_surjective

lemma proj_continuous : Continuous proj := continuous_quot_mk

lemma proj_eq_iff (p q : E3) : proj p = proj q ↔ ∃ g : Gamma, act g p = q :=
  Quotient.eq (r := solSetoid)

lemma proj_act (g : Gamma) (p : E3) : proj (act g p) = proj p :=
  (proj_eq_iff _ _).mpr ⟨Gamma.inv g, act_inv_act g p⟩

lemma proj_isOpenMap : IsOpenMap proj := by
  intro U hU
  change IsOpen (proj ⁻¹' (proj '' U))
  have hpre : proj ⁻¹' (proj '' U) = ⋃ g : Gamma, actHomeo g '' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨g, hg⟩ := (proj_eq_iff y x).mp hyx
      exact ⟨g, y, hy, hg⟩
    · rintro ⟨g, y, hy, rfl⟩
      exact ⟨y, hy, (proj_act g y).symm⟩
  rw [hpre]
  exact isOpen_iUnion fun g => (actHomeo g).isOpenMap U hU

/-- Key uniform discreteness lemma: if `dist p q < 1` and `act g p = q`, then `g = 1`. -/
lemma eq_one_of_dist_lt_one {p q : E3} {g : Gamma} (hact : act g p = q) (hd : dist p q < 1) :
    g = Gamma.one := by
  rw [dist_eq_norm] at hd
  by_cases hk : g.k = 0
  · have hdiff : q - p = mkE3 (alphaC g.m1 g.m2) (betaC g.m1 g.m2) 0 := by
      rw [← hact]
      apply E3_ext <;> simp [hk]
    have hnorm_sq : ‖q - p‖ ^ 2 = (g.m1 : ℝ) ^ 2 + (g.m2 : ℝ) ^ 2 := by
      rw [norm_E3_sq, hdiff]
      simp only [mkE3_zero, mkE3_one, mkE3_two]
      have h := alphaC_sq_add_betaC_sq g.m1 g.m2
      linarith
    have hlt1 : (g.m1 : ℝ) ^ 2 + (g.m2 : ℝ) ^ 2 < 1 := by
      have hnp : ‖q - p‖ < 1 := by rwa [norm_sub_rev]
      nlinarith [norm_nonneg (q - p)]
    have hm1 : g.m1 = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ (g.m1 : ℝ) ^ 2 := by
        have habs : (1 : ℤ) ≤ |g.m1| := Int.one_le_abs hne
        have : (1 : ℤ) ≤ g.m1 ^ 2 := by nlinarith [sq_abs g.m1]
        exact_mod_cast this
      nlinarith [sq_nonneg (g.m2 : ℝ)]
    have hm2 : g.m2 = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ (g.m2 : ℝ) ^ 2 := by
        have habs : (1 : ℤ) ≤ |g.m2| := Int.one_le_abs hne
        have : (1 : ℤ) ≤ g.m2 ^ 2 := by nlinarith [sq_abs g.m2]
        exact_mod_cast this
      nlinarith [sq_nonneg (g.m1 : ℝ)]
    apply Gamma.ext <;> assumption
  · have h2 : |(p - q) 2| = |(g.k : ℝ)| := by
      rw [← hact]
      have : (p - act g p) 2 = (g.k : ℝ) := by
        change p 2 - (p 2 - (g.k : ℝ)) = (g.k : ℝ); ring
      rw [this]
    have hge1 : (1 : ℝ) ≤ |(g.k : ℝ)| := by
      have : (1 : ℤ) ≤ |g.k| := Int.one_le_abs hk
      exact_mod_cast this
    have hle : |(p - q) 2| ≤ ‖p - q‖ := abs_coord_le_norm (p - q) 2
    linarith

lemma proj_injOn_ball (p₀ : E3) : Set.InjOn proj (Metric.ball p₀ (1 / 2)) := by
  intro p hp q hq hpq
  obtain ⟨g, hg⟩ := (proj_eq_iff p q).mp hpq
  have hd : dist p q < 1 := by
    calc dist p q ≤ dist p p₀ + dist p₀ q := dist_triangle p p₀ q
      _ = dist p p₀ + dist q p₀ := by rw [dist_comm p₀ q]
      _ < 1 / 2 + 1 / 2 := add_lt_add hp hq
      _ = 1 := by norm_num
  have h1 := eq_one_of_dist_lt_one hg hd
  rw [h1, act_one] at hg
  exact hg

/-- Discreteness of every `Γ`-orbit: distinct points in `Sol3` have a positive separation in `ℝ³`. -/
lemma exists_pos_dist_orbit {p q : E3} (hne : proj p ≠ proj q) :
    ∃ r > 0, ∀ g : Gamma, r ≤ dist (act g p) q := by
  let k0 : ℤ := ⌊p 2 - q 2⌋
  let K : Finset ℤ := Finset.Icc (k0 - 2) (k0 + 2)
  have hM_exists : ∃ M : ℤ, 0 ≤ M ∧ ∀ k ∈ K,
      Real.sqrt ((Real.exp ((k : ℝ) * mu) * p 0 - q 0) ^ 2 +
        (Real.exp (-(k : ℝ) * mu) * p 1 - q 1) ^ 2) + 1 ≤ (M : ℝ) := by
    let val : ℤ → ℝ := fun k =>
      Real.sqrt ((Real.exp ((k : ℝ) * mu) * p 0 - q 0) ^ 2 +
        (Real.exp (-(k : ℝ) * mu) * p 1 - q 1) ^ 2) + 1
    let B : ℝ := Finset.sup' K ⟨k0, by simp [K]⟩ val
    refine ⟨max 0 (⌈B⌉ + 1), le_max_left _ _, fun k hk => ?_⟩
    have hle : val k ≤ B := Finset.le_sup' val hk
    have hceil : B ≤ (⌈B⌉ : ℝ) := Int.le_ceil B
    have hmax : (⌈B⌉ + 1 : ℤ) ≤ max 0 (⌈B⌉ + 1) := le_max_right _ _
    have hmaxR : ((⌈B⌉ : ℝ) + 1) ≤ (max 0 (⌈B⌉ + 1) : ℤ) := by exact_mod_cast hmax
    linarith
  rcases hM_exists with ⟨M, hM0, hM⟩
  let F : Finset Gamma :=
    ((Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M) ×ˢ K).image fun t => ⟨t.1.1, t.1.2, t.2⟩
  have hpos_F : ∀ g ∈ F, 0 < dist (act g p) q := by
    intro g _
    rw [dist_pos]
    intro heq
    exact hne ((proj_eq_iff p q).mpr ⟨g, heq⟩)
  by_cases hFne : F.Nonempty
  · let r0 : ℝ := Finset.inf' F hFne fun g => dist (act g p) q
    have hr0_pos : 0 < r0 := (Finset.lt_inf'_iff hFne).mpr hpos_F
    refine ⟨min (1 / 2) r0, lt_min (by norm_num) hr0_pos, fun g => ?_⟩
    by_cases hgF : g ∈ F
    · exact le_trans (min_le_right _ _) (Finset.inf'_le _ hgF)
    · apply le_trans (min_le_left _ _)
      by_cases hk : g.k ∈ K
      · have hnotM : ¬(g.m1 ∈ Finset.Icc (-M) M ∧ g.m2 ∈ Finset.Icc (-M) M) := by
          intro hm
          apply hgF
          exact Finset.mem_image.mpr ⟨((g.m1, g.m2), g.k),
            Finset.mem_product.mpr ⟨Finset.mem_product.mpr hm, hk⟩, rfl⟩
        have hMlt : (M : ℝ) < Real.sqrt ((g.m1 : ℝ) ^ 2 + (g.m2 : ℝ) ^ 2) := by
          have hor : M < |g.m1| ∨ M < |g.m2| := by
            simp only [Finset.mem_Icc, not_and_or, not_le] at hnotM
            rcases hnotM with (h | h) | (h | h)
            · left; exact lt_abs.mpr (Or.inr (by omega))
            · left; exact lt_abs.mpr (Or.inl h)
            · right; exact lt_abs.mpr (Or.inr (by omega))
            · right; exact lt_abs.mpr (Or.inl h)
          have hMR : (0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM0
          rcases hor with h | h
          · have hR : (M : ℝ) < |(g.m1 : ℝ)| := by exact_mod_cast h
            have hsq : (M : ℝ) ^ 2 < (g.m1 : ℝ) ^ 2 + (g.m2 : ℝ) ^ 2 := by
              have : (M : ℝ) ^ 2 < |(g.m1 : ℝ)| ^ 2 := by nlinarith
              rw [sq_abs] at this; nlinarith [sq_nonneg (g.m2 : ℝ)]
            rw [← Real.sqrt_sq hMR]
            exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
          · have hR : (M : ℝ) < |(g.m2 : ℝ)| := by exact_mod_cast h
            have hsq : (M : ℝ) ^ 2 < (g.m1 : ℝ) ^ 2 + (g.m2 : ℝ) ^ 2 := by
              have : (M : ℝ) ^ 2 < |(g.m2 : ℝ)| ^ 2 := by nlinarith
              rw [sq_abs] at this; nlinarith [sq_nonneg (g.m1 : ℝ)]
            rw [← Real.sqrt_sq hMR]
            exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
        let a : ℝ := Real.exp ((g.k : ℝ) * mu) * p 0 - q 0
        let b : ℝ := Real.exp (-(g.k : ℝ) * mu) * p 1 - q 1
        let u : ℝ := alphaC g.m1 g.m2
        let v : ℝ := betaC g.m1 g.m2
        have huv : Real.sqrt (u ^ 2 + v ^ 2) = Real.sqrt ((g.m1 : ℝ) ^ 2 + (g.m2 : ℝ) ^ 2) := by
          rw [alphaC_sq_add_betaC_sq]
        have htri : Real.sqrt (u ^ 2 + v ^ 2) ≤
            Real.sqrt ((a + u) ^ 2 + (b + v) ^ 2) + Real.sqrt (a ^ 2 + b ^ 2) := by
          have hcs : -(a * (a + u) + b * (b + v)) ≤
              Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt ((a + u) ^ 2 + (b + v) ^ 2) := by
            have hsq : (-(a * (a + u) + b * (b + v))) ^ 2 ≤
                (a ^ 2 + b ^ 2) * ((a + u) ^ 2 + (b + v) ^ 2) := by nlinarith [sq_nonneg (a * (b + v) - b * (a + u))]
            calc -(a * (a + u) + b * (b + v))
                ≤ |-(a * (a + u) + b * (b + v))| := le_abs_self _
              _ = Real.sqrt ((-(a * (a + u) + b * (b + v))) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ Real.sqrt ((a ^ 2 + b ^ 2) * ((a + u) ^ 2 + (b + v) ^ 2)) :=
                  Real.sqrt_le_sqrt hsq
              _ = Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt ((a + u) ^ 2 + (b + v) ^ 2) :=
                  Real.sqrt_mul (by positivity) _
          have hsq2 : u ^ 2 + v ^ 2 ≤
              (Real.sqrt ((a + u) ^ 2 + (b + v) ^ 2) + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
            have h1 : Real.sqrt ((a + u) ^ 2 + (b + v) ^ 2) ^ 2 = (a + u) ^ 2 + (b + v) ^ 2 :=
              Real.sq_sqrt (by positivity)
            have h2 : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 :=
              Real.sq_sqrt (by positivity)
            nlinarith
          have hrhs : 0 ≤ Real.sqrt ((a + u) ^ 2 + (b + v) ^ 2) + Real.sqrt (a ^ 2 + b ^ 2) := by
            positivity
          rw [← Real.sqrt_sq hrhs]
          exact Real.sqrt_le_sqrt hsq2
        have hM_bound := hM g.k hk
        have hge1 : 1 ≤ Real.sqrt ((a + u) ^ 2 + (b + v) ^ 2) := by
          dsimp only [a, b, u, v] at htri huv hM_bound ⊢; linarith
        have hdist_ge : Real.sqrt ((a + u) ^ 2 + (b + v) ^ 2) ≤ dist (act g p) q := by
          rw [dist_eq_norm]
          have hsq := norm_E3_sq (act g p - q)
          have h0 : (act g p - q) 0 = a + u := by
            change (Real.exp ((g.k : ℝ) * mu) * p 0 + alphaC g.m1 g.m2) - q 0 = _; dsimp [a, u]; ring
          have h1 : (act g p - q) 1 = b + v := by
            change (Real.exp (-(g.k : ℝ) * mu) * p 1 + betaC g.m1 g.m2) - q 1 = _; dsimp [b, v]; ring
          have hle : (a + u) ^ 2 + (b + v) ^ 2 ≤ ‖act g p - q‖ ^ 2 := by
            rw [hsq, h0, h1]; nlinarith [sq_nonneg ((act g p - q) 2)]
          rw [← Real.sqrt_sq (norm_nonneg (act g p - q))]
          exact Real.sqrt_le_sqrt hle
        linarith
      · have hnotK : g.k < k0 - 2 ∨ k0 + 2 < g.k := by
          simp only [K, Finset.mem_Icc, not_and_or, not_le] at hk; exact hk
        have hfl1 : (k0 : ℝ) ≤ p 2 - q 2 := Int.floor_le _
        have hfl2 : p 2 - q 2 < (k0 : ℝ) + 1 := Int.lt_floor_add_one _
        have habs : 1 ≤ |(act g p - q) 2| := by
          have h2 : (act g p - q) 2 = (p 2 - q 2) - (g.k : ℝ) := by
            change (p 2 - (g.k : ℝ)) - q 2 = _; ring
          rw [h2]
          rcases hnotK with hlt | hgt
          · have hR : (g.k : ℝ) ≤ (k0 : ℝ) - 2 := by exact_mod_cast (by omega : g.k ≤ k0 - 2)
            rw [abs_of_nonneg (by linarith)]; linarith
          · have hR : (k0 : ℝ) + 2 ≤ (g.k : ℝ) := by exact_mod_cast (by omega : k0 + 2 ≤ g.k)
            rw [abs_of_nonpos (by linarith)]; linarith
        have hle := abs_coord_le_norm (act g p - q) 2
        rw [dist_eq_norm]
        linarith
  · exfalso
    apply hFne
    exact ⟨⟨0, 0, k0⟩, Finset.mem_image.mpr ⟨((0, 0), k0),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨neg_nonpos.mpr hM0, hM0⟩, Finset.mem_Icc.mpr ⟨neg_nonpos.mpr hM0, hM0⟩⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, rfl⟩⟩

lemma norm_actLin_le (k : ℤ) (v : E3) :
    ‖actLin k v‖ ≤ Real.exp (|(k : ℝ)| * mu) * ‖v‖ := by
  have h1 : Real.exp ((k : ℝ) * mu) ≤ Real.exp (|(k : ℝ)| * mu) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) mu_pos.le)
  have h2 : Real.exp (-(k : ℝ) * mu) ≤ Real.exp (|(k : ℝ)| * mu) := by
    apply Real.exp_le_exp.mpr
    have : -(k : ℝ) ≤ |(k : ℝ)| := neg_le_abs _
    exact mul_le_mul_of_nonneg_right this mu_pos.le
  have h3 : (1 : ℝ) ≤ Real.exp (|(k : ℝ)| * mu) :=
    Real.one_le_exp (mul_nonneg (abs_nonneg _) mu_pos.le)
  have hsq : ‖actLin k v‖ ^ 2 ≤ (Real.exp (|(k : ℝ)| * mu) * ‖v‖) ^ 2 := by
    rw [norm_E3_sq, mul_pow, norm_E3_sq]
    simp only [actLin_zero, actLin_one, actLin_two]
    have e1 : Real.exp ((k : ℝ) * mu) ^ 2 ≤ Real.exp (|(k : ℝ)| * mu) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h1 2
    have e2 : Real.exp (-(k : ℝ) * mu) ^ 2 ≤ Real.exp (|(k : ℝ)| * mu) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h2 2
    have e3 : (1 : ℝ) ≤ Real.exp (|(k : ℝ)| * mu) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have hrhs : 0 ≤ Real.exp (|(k : ℝ)| * mu) * ‖v‖ := by positivity
  nlinarith [norm_nonneg (actLin k v)]

instance : T2Space Sol3 where
  t2 x y hxy := by
    rcases proj_surjective x with ⟨p, rfl⟩
    rcases proj_surjective y with ⟨q, rfl⟩
    obtain ⟨r, hr_pos, hr⟩ := exists_pos_dist_orbit hxy
    let Cmax : ℝ := Real.exp ((|p 2 - q 2| + 1) * mu)
    have hCmax_pos : 0 < Cmax := Real.exp_pos _
    let δ : ℝ := min (1 / 4) (r / (2 * (Cmax + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    refine ⟨proj '' Metric.ball p δ, proj '' Metric.ball q δ,
      proj_isOpenMap _ Metric.isOpen_ball, proj_isOpenMap _ Metric.isOpen_ball,
      ⟨p, Metric.mem_ball_self hδ_pos, rfl⟩,
      ⟨q, Metric.mem_ball_self hδ_pos, rfl⟩, ?_⟩
    rw [Set.disjoint_iff]
    rintro z ⟨⟨p', hp', rfl⟩, ⟨q', hq', hEq⟩⟩
    obtain ⟨g, hg⟩ := (proj_eq_iff p' q').mp hEq.symm
    have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
    have hδ2 : δ ≤ r / (2 * (Cmax + 1)) := min_le_right _ _
    have hp'_dist : ‖p' - p‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hp'
    have hq'_dist : ‖q' - q‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hq'
    have hgk_eq : (g.k : ℝ) = p' 2 - q' 2 := by
      have h2 := congrArg (fun v : E3 => v 2) hg
      simp only [act_two_coord] at h2; linarith
    have hgk_abs : |(g.k : ℝ)| ≤ |p 2 - q 2| + 1 := by
      have hp2 : |p' 2 - p 2| ≤ ‖p' - p‖ := abs_coord_le_norm (p' - p) 2
      have hq2 : |q' 2 - q 2| ≤ ‖q' - q‖ := abs_coord_le_norm (q' - q) 2
      have hdecomp : p' 2 - q' 2 = (p 2 - q 2) + (p' 2 - p 2) - (q' 2 - q 2) := by ring
      rw [hgk_eq, hdecomp]
      have h1 := abs_sub ((p 2 - q 2) + (p' 2 - p 2)) (q' 2 - q 2)
      have h2 := abs_add_le (p 2 - q 2) (p' 2 - p 2)
      linarith
    have hact_diff : act g p' - act g p = actLin g.k (p' - p) := by
      apply E3_ext <;> simp [act]
    have hlin_le : ‖act g p - act g p'‖ ≤ Cmax * δ := by
      rw [norm_sub_rev, hact_diff]
      calc ‖actLin g.k (p' - p)‖
          ≤ Real.exp (|(g.k : ℝ)| * mu) * ‖p' - p‖ := norm_actLin_le g.k (p' - p)
        _ ≤ Cmax * δ := by
            apply mul_le_mul
            · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hgk_abs mu_pos.le)
            · exact hp'_dist.le
            · exact norm_nonneg _
            · exact hCmax_pos.le
    have htri : dist (act g p) q < r := by
      have h1 : dist (act g p) q ≤ dist (act g p) (act g p') + dist q' q := by
        rw [← hg]; exact dist_triangle _ _ _
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at h1
      rw [dist_eq_norm]
      have hmul : (Cmax + 1) * δ ≤ r / 2 := by
        have hpos : 0 < Cmax + 1 := by linarith
        have hmul' := mul_le_mul_of_nonneg_left hδ2 hpos.le
        have hEqR : (Cmax + 1) * (r / (2 * (Cmax + 1))) = r / 2 := by field_simp
        linarith
      linarith [hr_pos]
    linarith [hr g]

/-- Fundamental domain parameterization `[0, 1]³ → ℝ³`. -/
noncomputable def fundMap (u : Fin 3 → ℝ) : E3 :=
  mkE3 (ec * u 0 + es * u 1) (-es * u 0 + ec * u 1) (u 2)

lemma fundMap_continuous : Continuous fundMap := by
  have h1 : Continuous (fun u : Fin 3 → ℝ => ![ec * u 0 + es * u 1, -es * u 0 + ec * u 1, u 2]) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · change Continuous (fun u : Fin 3 → ℝ => ec * u 0 + es * u 1); fun_prop
    · change Continuous (fun u : Fin 3 → ℝ => -es * u 0 + ec * u 1); fun_prop
    · change Continuous (fun u : Fin 3 → ℝ => u 2); fun_prop
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp h1

lemma fundMap_surj_Sol3 (x : Sol3) :
    ∃ u ∈ Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1), proj (fundMap u) = x := by
  rcases proj_surjective x with ⟨p, rfl⟩
  let k : ℤ := ⌊p 2⌋
  let p1 : E3 := act ⟨0, 0, k⟩ p
  have hp1_2 : p1 2 ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [p1, act_two_coord, Set.mem_Icc]
    exact ⟨sub_nonneg.mpr (Int.floor_le (p 2)), by linarith [Int.lt_floor_add_one (p 2)]⟩
  let x1 : ℝ := ec * p1 0 - es * p1 1
  let x2 : ℝ := es * p1 0 + ec * p1 1
  let m1 : ℤ := -⌊x1⌋
  let m2 : ℤ := -⌊x2⌋
  let u : Fin 3 → ℝ := ![x1 + (m1 : ℝ), x2 + (m2 : ℝ), p1 2]
  have hu0 : u 0 = x1 - (⌊x1⌋ : ℝ) := by simp [u, m1, sub_eq_add_neg]
  have hu1 : u 1 = x2 - (⌊x2⌋ : ℝ) := by simp [u, m2, sub_eq_add_neg]
  have hu2 : u 2 = p1 2 := rfl
  refine ⟨u, ?_, ?_⟩
  · intro i _
    fin_cases i
    · change u 0 ∈ Set.Icc (0 : ℝ) 1
      rw [hu0, Set.mem_Icc]
      exact ⟨by linarith [Int.floor_le x1], by linarith [Int.lt_floor_add_one x1]⟩
    · change u 1 ∈ Set.Icc (0 : ℝ) 1
      rw [hu1, Set.mem_Icc]
      exact ⟨by linarith [Int.floor_le x2], by linarith [Int.lt_floor_add_one x2]⟩
    · change u 2 ∈ Set.Icc (0 : ℝ) 1
      rw [hu2]; exact hp1_2
  · have hEq : fundMap u = act ⟨m1, m2, 0⟩ p1 := by
      have hcs := ec_sq_add_es_sq
      apply E3_ext
      · simp only [fundMap, mkE3_zero, act_zero_coord, alphaC, hu0, hu1, Int.cast_zero,
          zero_mul, Real.exp_zero, one_mul, x1, x2, m1, m2, Int.cast_neg]
        linear_combination p1 0 * hcs
      · simp only [fundMap, mkE3_one, act_one_coord, betaC, hu0, hu1, Int.cast_zero,
          neg_zero, zero_mul, Real.exp_zero, one_mul, x1, x2, m1, m2, Int.cast_neg]
        linear_combination p1 1 * hcs
      · simp only [fundMap, mkE3_two, act_two_coord, hu2, Int.cast_zero, sub_zero]
    rw [hEq, proj_act, proj_act]

lemma fundMap_coord_bounds {u : Fin 3 → ℝ}
    (hu : u ∈ Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1)) :
    |fundMap u 0| ≤ 2 ∧ |fundMap u 1| ≤ 2 ∧ 0 ≤ fundMap u 2 ∧ fundMap u 2 ≤ 1 := by
  have h0 : 0 ≤ u 0 ∧ u 0 ≤ 1 := hu 0 (Set.mem_univ _)
  have h1 : 0 ≤ u 1 ∧ u 1 ≤ 1 := hu 1 (Set.mem_univ _)
  have h2 : 0 ≤ u 2 ∧ u 2 ≤ 1 := hu 2 (Set.mem_univ _)
  have hcs := ec_sq_add_es_sq
  have hec : |ec| ≤ 1 := by
    have : ec ^ 2 ≤ 1 := by nlinarith [sq_nonneg es]
    nlinarith [sq_abs ec]
  have hes : |es| ≤ 1 := by
    have : es ^ 2 ≤ 1 := by nlinarith [sq_nonneg ec]
    nlinarith [sq_abs es]
  refine ⟨?_, ?_, h2.1, h2.2⟩
  · simp only [fundMap, mkE3_zero]
    calc |ec * u 0 + es * u 1|
        ≤ |ec * u 0| + |es * u 1| := abs_add_le _ _
      _ = |ec| * |u 0| + |es| * |u 1| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 + 1 * 1 := by
          have hu0 : |u 0| ≤ 1 := abs_le.mpr ⟨by linarith, h0.2⟩
          have hu1 : |u 1| ≤ 1 := abs_le.mpr ⟨by linarith, h1.2⟩
          nlinarith [abs_nonneg ec, abs_nonneg es, abs_nonneg (u 0), abs_nonneg (u 1)]
      _ = 2 := by norm_num
  · simp only [fundMap, mkE3_one]
    calc |-es * u 0 + ec * u 1|
        ≤ |-es * u 0| + |ec * u 1| := abs_add_le _ _
      _ = |es| * |u 0| + |ec| * |u 1| := by rw [abs_mul, abs_mul, abs_neg]
      _ ≤ 1 * 1 + 1 * 1 := by
          have hu0 : |u 0| ≤ 1 := abs_le.mpr ⟨by linarith, h0.2⟩
          have hu1 : |u 1| ≤ 1 := abs_le.mpr ⟨by linarith, h1.2⟩
          nlinarith [abs_nonneg ec, abs_nonneg es, abs_nonneg (u 0), abs_nonneg (u 1)]
      _ = 2 := by norm_num

instance : CompactSpace Sol3 where
  isCompact_univ := by
    have hK : IsCompact (Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have himg : (proj ∘ fundMap) '' (Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1)) = Set.univ := by
      ext x
      simp only [Set.mem_image, Set.mem_univ, iff_true]
      exact fundMap_surj_Sol3 x
    rw [← himg]
    exact hK.image (proj_continuous.comp fundMap_continuous)

instance : ConnectedSpace Sol3 := by
  have : Nonempty Sol3 := ⟨proj 0⟩
  have hc : IsConnected (Set.range proj) := isConnected_range proj_continuous
  rwa [proj_surjective.range_eq, ← connectedSpace_iff_univ] at hc

open Classical in
/-- Explicit local chart `chartOf p₀` on `Sol3` mapping `proj '' B(p₀, 1/2)` homeomorphically
onto `B(p₀, 1/2) ⊆ ℝ³` with `invFun = proj`. -/
noncomputable def chartOf (p₀ : E3) : OpenPartialHomeomorph Sol3 E3 where
  toFun := fun x =>
    if h : x ∈ proj '' Metric.ball p₀ (1 / 2) then Classical.choose h else p₀
  invFun := proj
  source := proj '' Metric.ball p₀ (1 / 2)
  target := Metric.ball p₀ (1 / 2)
  map_source' := by
    intro x hx
    simp only [dif_pos hx]
    exact (Classical.choose_spec hx).1
  map_target' := fun y hy => ⟨y, hy, rfl⟩
  left_inv' := by
    intro x hx
    simp only [dif_pos hx]
    exact (Classical.choose_spec hx).2
  right_inv' := by
    intro y hy
    have hx : proj y ∈ proj '' Metric.ball p₀ (1 / 2) := ⟨y, hy, rfl⟩
    simp only [dif_pos hx]
    exact proj_injOn_ball p₀ (Classical.choose_spec hx).1 hy (Classical.choose_spec hx).2
  open_source := proj_isOpenMap _ Metric.isOpen_ball
  open_target := Metric.isOpen_ball
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    rw [continuous_def]
    intro U hU
    have hpre : (proj '' Metric.ball p₀ (1 / 2)).domRestrict
        (fun x => if h : x ∈ proj '' Metric.ball p₀ (1 / 2) then Classical.choose h else p₀) ⁻¹' U =
        ((↑) : proj '' Metric.ball p₀ (1 / 2) → Sol3) ⁻¹'
          (proj '' (Metric.ball p₀ (1 / 2) ∩ U)) := by
      ext ⟨x, hx⟩
      simp only [Set.mem_preimage, Set.domRestrict_apply]
      rw [dif_pos hx]
      simp only [Set.mem_image, Set.mem_inter_iff]
      constructor
      · intro hmem
        exact ⟨Classical.choose hx, ⟨(Classical.choose_spec hx).1, hmem⟩, (Classical.choose_spec hx).2⟩
      · rintro ⟨y, ⟨hyB, hyU⟩, hyx⟩
        have heq : Classical.choose hx = y :=
          proj_injOn_ball p₀ (Classical.choose_spec hx).1 hyB ((Classical.choose_spec hx).2.trans hyx.symm)
        rwa [heq]
    rw [hpre]
    exact (proj_isOpenMap _ (Metric.isOpen_ball.inter hU)).preimage continuous_subtype_val
  continuousOn_invFun := proj_continuous.continuousOn

lemma chartOf_apply_proj {p₀ y : E3} (hy : y ∈ Metric.ball p₀ (1 / 2)) :
    chartOf p₀ (proj y) = y :=
  (chartOf p₀).right_inv hy

lemma chartOf_symm_apply (p₀ y : E3) : (chartOf p₀).symm y = proj y := rfl

lemma chartOf_self_mem (p₀ : E3) : proj p₀ ∈ (chartOf p₀).source :=
  ⟨p₀, Metric.mem_ball_self (by norm_num), rfl⟩

/-- Key local deck-transformation lemma: whenever `y ∈ E3` and `proj y ∈ (chartOf p₂).source`,
there exists `g ∈ Γ` such that `chartOf p₂ ∘ proj = act g` on an open neighborhood of `y`. -/
lemma chartOf_comp_proj_eventuallyEq {p₂ y : E3} (hy : proj y ∈ (chartOf p₂).source) :
    ∃ g : Gamma, act g y = chartOf p₂ (proj y) ∧
      (fun z => chartOf p₂ (proj z)) =ᶠ[𝓝 y] act g := by
  let w := chartOf p₂ (proj y)
  have hwB : w ∈ Metric.ball p₂ (1 / 2) := (chartOf p₂).map_source hy
  have hpw : proj w = proj y := by
    have h1 := (chartOf p₂).left_inv hy
    rwa [chartOf_symm_apply] at h1
  obtain ⟨g, hg⟩ := (proj_eq_iff y w).mp hpw.symm
  refine ⟨g, hg, ?_⟩
  have hopen : IsOpen ((act g) ⁻¹' Metric.ball p₂ (1 / 2)) :=
    Metric.isOpen_ball.preimage (act_continuous g)
  have hmem : y ∈ (act g) ⁻¹' Metric.ball p₂ (1 / 2) := by
    show act g y ∈ Metric.ball p₂ (1 / 2)
    rw [hg]; exact hwB
  exact Filter.eventually_of_mem (hopen.mem_nhds hmem) fun z hz => by
    dsimp only
    rw [← proj_act g z]
    exact chartOf_apply_proj hz

noncomputable instance : ChartedSpace E3 Sol3 where
  atlas := Set.range chartOf
  chartAt x := chartOf (solOut x)
  mem_chart_source x := by
    let p := solOut x
    have hp : proj p = x := proj_solOut x
    change x ∈ (chartOf p).source
    rw [← hp]
    exact chartOf_self_mem p
  chart_mem_atlas x := ⟨solOut x, rfl⟩

lemma chartAt_sol3_eq (x : Sol3) : chartAt E3 x = chartOf (solOut x) := rfl

lemma chartAt_sol3_self (x : Sol3) : chartAt E3 x x = solOut x := by
  let p := solOut x
  have hp : proj p = x := proj_solOut x
  change chartOf p x = p
  rw [← hp]
  exact chartOf_apply_proj (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))

instance : IsManifold (𝓘(ℝ, E3)) ⊤ Sol3 := by
  refine IsManifold.mk (toHasGroupoid := ⟨?_⟩)
  intro e₁ e₂ he₁ he₂
  rcases he₁ with ⟨p₁, rfl⟩
  rcases he₂ with ⟨p₂, rfl⟩
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
  dsimp only
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.preimage_id_eq, Set.range_id, Set.inter_univ, id_eq]
  constructor
  · rw [IsOpen.contDiffOn_iff ((chartOf p₁).symm.trans (chartOf p₂)).open_source]
    intro y hy
    have hy2 : proj y ∈ (chartOf p₂).source := hy.2
    obtain ⟨g, _, hEq⟩ := chartOf_comp_proj_eventuallyEq hy2
    exact (act_contDiff g).contDiffAt.congr_of_eventuallyEq hEq
  · rw [IsOpen.contDiffOn_iff ((chartOf p₁).symm.trans (chartOf p₂)).open_target]
    intro y hy
    have hy1 : proj y ∈ (chartOf p₁).source := hy.2
    obtain ⟨g, _, hEq⟩ := chartOf_comp_proj_eventuallyEq hy1
    exact (act_contDiff g).contDiffAt.congr_of_eventuallyEq hEq

/-! ## Section 3: The `Sol³` Riemannian Metric and Tangent Map Calculations -/

/-- The `Sol³` inner product at `p ∈ ℝ³`:
`⟨v, w⟩_p = e^{2 μ p₂} v₀ w₀ + e^{-2 μ p₂} v₁ w₁ + v₂ w₂`. -/
noncomputable def solInnerAt (p : E3) : E3 →ₗ[ℝ] E3 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun v w =>
      Real.exp (2 * mu * p 2) * v 0 * w 0 +
      Real.exp (-2 * mu * p 2) * v 1 * w 1 +
      v 2 * w 2)
    (fun v₁ v₂ w => by simp; ring)
    (fun c v w => by simp; ring)
    (fun v w₁ w₂ => by simp; ring)
    (fun c v w => by simp; ring)

@[simp] lemma solInnerAt_apply (p v w : E3) :
    solInnerAt p v w =
      Real.exp (2 * mu * p 2) * v 0 * w 0 +
      Real.exp (-2 * mu * p 2) * v 1 * w 1 +
      v 2 * w 2 := rfl

lemma solInnerAt_symm (p v w : E3) : solInnerAt p v w = solInnerAt p w v := by
  simp only [solInnerAt_apply]; ring

lemma solInnerAt_nonneg (p v : E3) : 0 ≤ solInnerAt p v v := by
  simp only [solInnerAt_apply]
  have e1 : 0 < Real.exp (2 * mu * p 2) := Real.exp_pos _
  have e2 : 0 < Real.exp (-2 * mu * p 2) := Real.exp_pos _
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

lemma solInnerAt_pos (p v : E3) (hv : v ≠ 0) : 0 < solInnerAt p v v := by
  simp only [solInnerAt_apply]
  have e1 : 0 < Real.exp (2 * mu * p 2) := Real.exp_pos _
  have e2 : 0 < Real.exp (-2 * mu * p 2) := Real.exp_pos _
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv; ext i; fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  rcases hne with h0 | h1 | h2
  · have : 0 < v 0 * v 0 := mul_self_pos.mpr h0
    nlinarith [mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  · have : 0 < v 1 * v 1 := mul_self_pos.mpr h1
    nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 2)]
  · have : 0 < v 2 * v 2 := mul_self_pos.mpr h2
    nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]

/-- `Γ`-invariance of the `Sol³` Riemannian inner product! -/
lemma solInnerAt_act (g : Gamma) (p v w : E3) :
    solInnerAt (act g p) (actLin g.k v) (actLin g.k w) = solInnerAt p v w := by
  simp only [solInnerAt_apply, act_two_coord, actLin_zero, actLin_one, actLin_two]
  have h1 : Real.exp (2 * mu * (p 2 - (g.k : ℝ))) * Real.exp ((g.k : ℝ) * mu) * Real.exp ((g.k : ℝ) * mu) =
      Real.exp (2 * mu * p 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-2 * mu * (p 2 - (g.k : ℝ))) * Real.exp (-(g.k : ℝ) * mu) * Real.exp (-(g.k : ℝ) * mu) =
      Real.exp (-2 * mu * p 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc Real.exp (2 * mu * (p 2 - (g.k : ℝ))) * (Real.exp ((g.k : ℝ) * mu) * v 0) *
          (Real.exp ((g.k : ℝ) * mu) * w 0) +
        Real.exp (-2 * mu * (p 2 - (g.k : ℝ))) * (Real.exp (-(g.k : ℝ) * mu) * v 1) *
          (Real.exp (-(g.k : ℝ) * mu) * w 1) + v 2 * w 2
      = (Real.exp (2 * mu * (p 2 - (g.k : ℝ))) * Real.exp ((g.k : ℝ) * mu) * Real.exp ((g.k : ℝ) * mu)) *
          v 0 * w 0 +
        (Real.exp (-2 * mu * (p 2 - (g.k : ℝ))) * Real.exp (-(g.k : ℝ) * mu) * Real.exp (-(g.k : ℝ) * mu)) *
          v 1 * w 1 + v 2 * w 2 := by ring
    _ = Real.exp (2 * mu * p 2) * v 0 * w 0 + Real.exp (-2 * mu * p 2) * v 1 * w 1 + v 2 * w 2 := by
        rw [h1, h2]

noncomputable def solNormAt (p v : E3) : ℝ := Real.sqrt (solInnerAt p v v)

lemma solNormAt_act (g : Gamma) (p v : E3) :
    solNormAt (act g p) (actLin g.k v) = solNormAt p v := by
  unfold solNormAt; rw [solInnerAt_act]

/-- `proj : ℝ³ → Sol3` is smooth everywhere, and its tangent map at `p` is `actLin g.k`
where `act g p = solOut (proj p)`. -/
lemma proj_contMDiff : ContMDiff (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) ⊤ proj := by
  rw [contMDiff_iff]
  refine ⟨proj_continuous, fun p x => ?_⟩
  have hdom_eq :
      ((extChartAt (𝓘(ℝ, E3)) p).target ∩
        (extChartAt (𝓘(ℝ, E3)) p).symm ⁻¹' (proj ⁻¹' (extChartAt (𝓘(ℝ, E3)) x).source)) =
      proj ⁻¹' (chartOf (solOut x)).source := by
    ext y; simp [extChartAt, chartAt_self_eq, chartAt_sol3_eq]
  rw [hdom_eq]
  have hdom : IsOpen (proj ⁻¹' (chartOf (solOut x)).source) :=
    (chartOf (solOut x)).open_source.preimage proj_continuous
  rw [IsOpen.contDiffOn_iff hdom]
  intro y hy
  have hy' : proj y ∈ (chartOf (solOut x)).source := hy
  obtain ⟨g, _, hEq⟩ := chartOf_comp_proj_eventuallyEq hy'
  have hfun : (↑(extChartAt (𝓘(ℝ, E3)) x) ∘ proj ∘ ↑(extChartAt (𝓘(ℝ, E3)) p).symm) =ᶠ[𝓝 y] act g := by
    filter_upwards [hEq] with z hz
    simpa [extChartAt, chartAt_self_eq, chartAt_sol3_eq] using hz
  exact (act_contDiff g).contDiffAt.congr_of_eventuallyEq hfun

lemma proj_mdifferentiableAt (p : E3) : MDifferentiableAt (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) proj p :=
  (proj_contMDiff.mdifferentiable (by simp)) p

lemma mfderiv_proj_eq (p : E3) :
    ∃ g : Gamma, act g p = solOut (proj p) ∧
      ∀ v : E3, mfderiv (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) proj p v = actLin g.k v := by
  have hy : proj p ∈ (chartOf (solOut (proj p))).source := by
    simpa [chartAt_sol3_eq] using mem_chart_source E3 (proj p)
  obtain ⟨g, hg, hEq⟩ := chartOf_comp_proj_eventuallyEq hy
  have hg' : act g p = solOut (proj p) := by
    rw [hg]
    exact chartAt_sol3_self (proj p)
  refine ⟨g, hg', fun v => ?_⟩
  rw [(proj_mdifferentiableAt p).mfderiv]
  have hwr : writtenInExtChartAt (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) p proj =ᶠ[𝓝 p] act g := by
    filter_upwards [hEq] with z hz
    simpa [writtenInExtChartAt, extChartAt, chartAt_self_eq, chartAt_sol3_eq] using hz
  have hrange : Set.range (𝓘(ℝ, E3)) = Set.univ := by simp
  have hp_eq : (extChartAt (𝓘(ℝ, E3)) p) p = p := by simp [extChartAt, chartAt_self_eq]
  have hfderiv : fderivWithin ℝ (writtenInExtChartAt (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) p proj)
      (Set.range (𝓘(ℝ, E3))) ((extChartAt (𝓘(ℝ, E3)) p) p) = actLin g.k := by
    rw [hrange, fderivWithin_univ, hp_eq, hwr.fderiv_eq]
    exact (act_hasFDerivAt g p).fderiv
  exact congrArg (fun L : E3 →L[ℝ] E3 => L v) hfderiv

/-- The `Sol³` smooth Riemannian metric on `Sol3`. -/
noncomputable def solRiem : RiemannianMetric 3 Sol3 where
  inner x := solInnerAt (solOut x)
  symm x v w := solInnerAt_symm (solOut x) v w
  pos x v hv := solInnerAt_pos (solOut x) v hv
  smooth_in_charts e he v w := by
    rcases he with ⟨p₀, rfl⟩
    have hfun : ∀ y ∈ (chartOf p₀).target,
        solInnerAt (solOut ((chartOf p₀).symm y))
          ((mfderiv (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) (chartOf p₀).symm y) v)
          ((mfderiv (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) (chartOf p₀).symm y) w) =
        solInnerAt y v w := by
      intro y _
      have hsymm : (chartOf p₀).symm = proj := rfl
      rw [hsymm]
      obtain ⟨g, hg, hmf⟩ := mfderiv_proj_eq y
      rw [hmf v, hmf w, ← hg, solInnerAt_act]
    have hcont : ContDiff ℝ ⊤ (fun y : E3 => solInnerAt y v w) := by
      simp only [solInnerAt_apply]
      have hcoord : ContDiff ℝ ⊤ (fun y : E3 => y 2) :=
        (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
      have he1 : ContDiff ℝ ⊤ (fun y : E3 => Real.exp (2 * mu * y 2)) :=
        Real.contDiff_exp.comp (contDiff_const.mul hcoord)
      have he2 : ContDiff ℝ ⊤ (fun y : E3 => Real.exp (-2 * mu * y 2)) :=
        Real.contDiff_exp.comp (contDiff_const.mul hcoord)
      exact ((he1.mul contDiff_const).mul contDiff_const).add
        ((he2.mul contDiff_const).mul contDiff_const) |>.add contDiff_const
    exact hcont.contDiffOn.congr hfun

lemma solRiem_norm_eq (x : Sol3) (v : TangentSpace (𝓘(ℝ, E3)) x) :
    solRiem.norm x v = solNormAt (solOut x) v := rfl

lemma solRiem_norm_mfderiv_proj (p v : E3) :
    solRiem.norm (proj p) (mfderiv (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) proj p v) = solNormAt p v := by
  obtain ⟨g, hg, hmf⟩ := mfderiv_proj_eq p
  rw [solRiem_norm_eq, hmf v, ← hg, solNormAt_act]

/-! ## Section 4: The Vertical Flow `Φ_t([ξ, η, s]) = [ξ, η, s + t]` as a Smooth Anosov Flow -/

noncomputable def solPhiLift (t : ℝ) (p : E3) : E3 := p + mkE3 0 0 t

lemma solPhiLift_act (t : ℝ) (g : Gamma) (p : E3) :
    solPhiLift t (act g p) = act g (solPhiLift t p) := by
  apply E3_ext
  · simp [solPhiLift]
  · simp [solPhiLift]
  · simp only [solPhiLift, PiLp.add_apply, mkE3_two, act_two_coord]; ring

noncomputable def solPhi (t : ℝ) : Sol3 → Sol3 :=
  Quotient.lift (fun p => proj (solPhiLift t p)) fun p q h => by
    rcases h with ⟨g, rfl⟩
    rw [solPhiLift_act, proj_act]

@[simp] lemma solPhi_proj (t : ℝ) (p : E3) : solPhi t (proj p) = proj (solPhiLift t p) := rfl

lemma solPhi_zero (x : Sol3) : solPhi 0 x = x := by
  rcases proj_surjective x with ⟨p, rfl⟩
  simp only [solPhi_proj]
  congr 1; apply E3_ext <;> simp [solPhiLift]

lemma solPhi_add (s t : ℝ) (x : Sol3) : solPhi (s + t) x = solPhi s (solPhi t x) := by
  rcases proj_surjective x with ⟨p, rfl⟩
  simp only [solPhi_proj]
  congr 1; apply E3_ext <;> simp [solPhiLift]
  ring

lemma solPhi_iterate_one (k : ℕ) (p : E3) :
    (solPhi 1)^[k] (proj p) = proj (solPhiLift (k : ℝ) p) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero]
    exact (solPhi_zero (proj p)).symm
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, solPhi_proj]
    congr 1; apply E3_ext <;> simp [solPhiLift]
    ring

lemma solPhi_continuous : Continuous (Function.uncurry solPhi) := by
  have hopen : IsOpenMap (Prod.map (id : ℝ → ℝ) proj) :=
    IsOpenMap.id.prodMap proj_isOpenMap
  have hsurj : Function.Surjective (Prod.map (id : ℝ → ℝ) proj) :=
    Function.surjective_id.prodMap proj_surjective
  have hquot : Topology.IsQuotientMap (Prod.map (id : ℝ → ℝ) proj) :=
    hopen.isQuotientMap (continuous_id.prodMap proj_continuous) hsurj
  rw [hquot.continuous_iff]
  have hcomp : Function.uncurry solPhi ∘ Prod.map (id : ℝ → ℝ) proj =
      fun tp : ℝ × E3 => proj (solPhiLift tp.1 tp.2) := by
    ext ⟨t, p⟩; rfl
  rw [hcomp]
  have hlift : Continuous (fun tp : ℝ × E3 => solPhiLift tp.1 tp.2) := by
    unfold solPhiLift
    have hmk : Continuous (fun t : ℝ => mkE3 0 0 t) := by
      have h1 : Continuous (fun t : ℝ => ![(0 : ℝ), 0, t]) := by
        rw [continuous_pi_iff]
        intro i; fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact continuous_id
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp h1
    exact continuous_snd.add (hmk.comp continuous_fst)
  exact proj_continuous.comp hlift

lemma solPhiLift_contDiff : ContDiff ℝ ⊤ (fun tp : ℝ × E3 => solPhiLift tp.1 tp.2) := by
  unfold solPhiLift
  have hmk : ContDiff ℝ ⊤ (fun t : ℝ => mkE3 0 0 t) := by
    have h1 : ContDiff ℝ ⊤ (fun t : ℝ => ![(0 : ℝ), 0, t]) := by
      rw [contDiff_pi]
      intro i; fin_cases i
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_id
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp h1
  exact contDiff_snd.add (hmk.comp contDiff_fst)

lemma solPhi_contMDiff :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E3))) (𝓘(ℝ, E3)) ⊤ (Function.uncurry solPhi) := by
  rw [contMDiff_iff]
  refine ⟨solPhi_continuous, fun ⟨t₀, x₀⟩ y₀ => ?_⟩
  let q₀ := solOut x₀
  let r₀ := solOut y₀
  have hsymm_eq : ∀ z : ℝ × E3,
      (extChartAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E3))) (t₀, x₀)).symm z = (z.1, proj z.2) := by
    intro z
    simp [extChartAt, chartAt_self_eq, chartAt_sol3_eq]
    rfl
  have hchart_y : ∀ w : Sol3,
      (extChartAt (𝓘(ℝ, E3)) y₀) w = chartOf r₀ w := by
    intro w; simp [extChartAt, chartAt_sol3_eq, r₀]
  have hsrc_y : (extChartAt (𝓘(ℝ, E3)) y₀).source = (chartOf r₀).source := by
    simp [extChartAt, chartAt_sol3_eq, r₀]
  have hdom : IsOpen
      ((extChartAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E3))) (t₀, x₀)).target ∩
        (extChartAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E3))) (t₀, x₀)).symm ⁻¹'
          (Function.uncurry solPhi ⁻¹' (extChartAt (𝓘(ℝ, E3)) y₀).source)) := by
    have h1 : IsOpen (extChartAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E3))) (t₀, x₀)).target :=
      isOpen_extChartAt_target (t₀, x₀)
    have h2 : ContinuousOn (Function.uncurry solPhi ∘
        (extChartAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E3))) (t₀, x₀)).symm)
        (extChartAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E3))) (t₀, x₀)).target := by
      have hsymm : Continuous (fun tp : ℝ × E3 =>
          (extChartAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E3))) (t₀, x₀)).symm tp) := by
        simp_rw [hsymm_eq]
        exact continuous_fst.prodMk (proj_continuous.comp continuous_snd)
      exact (solPhi_continuous.comp hsymm).continuousOn
    have h3 : IsOpen (extChartAt (𝓘(ℝ, E3)) y₀).source := isOpen_extChartAt_source y₀
    exact h2.isOpen_inter_preimage h1 h3
  rw [IsOpen.contDiffOn_iff hdom]
  intro tp htp
  have hmem : proj (solPhiLift tp.1 tp.2) ∈ (chartOf r₀).source := by
    have h2 : Function.uncurry solPhi ((extChartAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E3))) (t₀, x₀)).symm tp) ∈
        (extChartAt (𝓘(ℝ, E3)) y₀).source := htp.2
    rw [hsymm_eq, hsrc_y] at h2
    exact h2
  obtain ⟨g, _, hEq⟩ := chartOf_comp_proj_eventuallyEq hmem
  have hcomp_eq :
      (↑(extChartAt (𝓘(ℝ, E3)) y₀) ∘ Function.uncurry solPhi ∘
        ↑(extChartAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E3))) (t₀, x₀)).symm) =ᶠ[𝓝 tp]
      (fun z : ℝ × E3 => act g (solPhiLift z.1 z.2)) := by
    have hcont_at : ContinuousAt (fun z : ℝ × E3 => solPhiLift z.1 z.2) tp :=
      solPhiLift_contDiff.continuous.continuousAt
    filter_upwards [hcont_at.preimage_mem_nhds hEq] with z hz
    simp only [Function.comp_apply, hsymm_eq, hchart_y, Function.uncurry, solPhi_proj]
    exact hz
  exact ((act_contDiff g).comp solPhiLift_contDiff).contDiffAt.congr_of_eventuallyEq hcomp_eq

lemma solPhi_mdifferentiableAt_space (t : ℝ) (x : Sol3) :
    MDifferentiableAt (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) (solPhi t) x := by
  have hpair : ContMDiff (𝓘(ℝ, E3)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E3))) ⊤ (fun y : Sol3 => (t, y)) :=
    contMDiff_const.prodMk contMDiff_id
  exact ((solPhi_contMDiff.comp hpair).mdifferentiable (by simp)) x

lemma solPhi_mdifferentiableAt_time (t : ℝ) (x : Sol3) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) (fun s : ℝ => solPhi s x) t := by
  have hpair : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E3))) ⊤ (fun s : ℝ => (s, x)) :=
    contMDiff_id.prodMk contMDiff_const
  exact ((solPhi_contMDiff.comp hpair).mdifferentiable (by simp)) t

lemma mfderiv_solPhi_eq (t : ℝ) (x : Sol3) :
    ∃ g : Gamma, act g (solPhiLift t (solOut x)) = solOut (solPhi t x) ∧
      ∀ v : E3, mfderiv (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) (solPhi t) x v = actLin g.k v := by
  let q := solOut x
  have hq : proj q = x := proj_solOut x
  have hmem : proj (solPhiLift t q) ∈ (chartOf (solOut (solPhi t x))).source := by
    have : proj (solPhiLift t q) = solPhi t x := by rw [← solPhi_proj, hq]
    rw [this]
    simpa [chartAt_sol3_eq] using mem_chart_source E3 (solPhi t x)
  obtain ⟨g, hg, hEq⟩ := chartOf_comp_proj_eventuallyEq hmem
  have hg' : act g (solPhiLift t q) = solOut (solPhi t x) := by
    rw [hg]
    have : proj (solPhiLift t q) = solPhi t x := by rw [← solPhi_proj, hq]
    rw [this]; exact chartAt_sol3_self (solPhi t x)
  refine ⟨g, hg', fun v => ?_⟩
  rw [(solPhi_mdifferentiableAt_space t x).mfderiv]
  have hwr : writtenInExtChartAt (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) x (solPhi t) =ᶠ[𝓝 q]
      (fun y : E3 => act g (solPhiLift t y)) := by
    have hcont : ContinuousAt (solPhiLift t) q :=
      (continuous_id.add continuous_const).continuousAt
    filter_upwards [hcont.preimage_mem_nhds hEq] with y hy
    simpa [writtenInExtChartAt, extChartAt, chartAt_sol3_eq, chartOf_symm_apply] using hy
  have hrange : Set.range (𝓘(ℝ, E3)) = Set.univ := by simp
  have hxq : (extChartAt (𝓘(ℝ, E3)) x) x = q := by
    simpa [extChartAt] using chartAt_sol3_self x
  have hfderiv : fderivWithin ℝ (writtenInExtChartAt (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) x (solPhi t))
      (Set.range (𝓘(ℝ, E3))) ((extChartAt (𝓘(ℝ, E3)) x) x) = actLin g.k := by
    rw [hrange, fderivWithin_univ, hxq, hwr.fderiv_eq]
    have h1 : HasFDerivAt (solPhiLift t) (ContinuousLinearMap.id ℝ E3) q := by
      unfold solPhiLift
      simpa using (hasFDerivAt_id q).add_const (mkE3 0 0 t)
    have hcomp := (act_hasFDerivAt g (solPhiLift t q)).comp q h1
    have hfun : act g ∘ solPhiLift t = fun y : E3 => act g (solPhiLift t y) := rfl
    rw [hfun, ContinuousLinearMap.comp_id] at hcomp
    exact hcomp.fderiv
  exact congrArg (fun L : E3 →L[ℝ] E3 => L v) hfderiv

lemma mfderiv_solPhi_time_eq (t : ℝ) (x : Sol3) :
    mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) (fun s : ℝ => solPhi s x) t 1 = mkE3 0 0 1 := by
  rcases proj_surjective x with ⟨q, rfl⟩
  change (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) (proj ∘ fun s : ℝ => solPhiLift s q) t) 1 = mkE3 0 0 1
  have hlift_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) (fun s : ℝ => solPhiLift s q) t := by
    have hc : ContDiff ℝ ⊤ (fun s : ℝ => solPhiLift s q) :=
      solPhiLift_contDiff.comp (contDiff_id.prodMk contDiff_const)
    exact (hc.contMDiff.mdifferentiable (by simp)) t
  have hcomp := mfderiv_comp t (proj_mdifferentiableAt (solPhiLift t q)) hlift_mdiff
  have hcomp1 := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace (𝓘(ℝ, E3)) (proj (solPhiLift t q)) => L 1) hcomp
  change (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) (proj ∘ fun s => solPhiLift s q) t) 1 =
      (mfderiv (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) proj (solPhiLift t q))
        ((mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) (fun s => solPhiLift s q) t) 1) at hcomp1
  rw [hcomp1]
  have hderiv_lift : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) (fun s : ℝ => solPhiLift s q) t 1 = mkE3 0 0 1 := by
    rw [mfderiv_eq_fderiv]
    have hhd : HasDerivAt (fun s : ℝ => solPhiLift s q) (mkE3 0 0 1) t := by
      have hlin : (fun s : ℝ => solPhiLift s q) = fun s => q + s • mkE3 0 0 1 := by
        funext s; apply E3_ext <;> simp [solPhiLift]
      rw [hlin]
      simpa using ((hasDerivAt_id t).smul_const (mkE3 0 0 1)).const_add q
    change (fderiv ℝ (fun s : ℝ => solPhiLift s q) t) 1 = mkE3 0 0 1
    rw [hhd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [hderiv_lift]
  obtain ⟨g, _, hmf⟩ := mfderiv_proj_eq (solPhiLift t q)
  rw [hmf]
  apply E3_ext <;> simp

noncomputable def solEs : Submodule ℝ E3 where
  carrier := {v : E3 | v 0 = 0 ∧ v 2 = 0}
  add_mem' := fun ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun c _ ha => ⟨by simp [ha.1], by simp [ha.2]⟩

noncomputable def solEu : Submodule ℝ E3 where
  carrier := {v : E3 | v 1 = 0 ∧ v 2 = 0}
  add_mem' := fun ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun c _ ha => ⟨by simp [ha.1], by simp [ha.2]⟩

/-- The vertical suspension flow on `Sol3` is a smooth Anosov flow with `C = 1`, `μ = log λ`. -/
noncomputable def solFlow : SmoothAnosovFlow 3 Sol3 solRiem where
  V _ := mkE3 0 0 1
  V_ne_zero _ h := by
    have h2 : (mkE3 0 0 1 : E3) 2 = (0 : E3) 2 := congrArg (fun v : E3 => v 2) h
    have h02 : (0 : E3) 2 = 0 := rfl
    rw [mkE3_two, h02] at h2
    exact one_ne_zero h2
  Φ := solPhi
  smooth := solPhi_contMDiff
  map_zero := solPhi_zero
  map_add := solPhi_add
  deriv_eq := mfderiv_solPhi_time_eq
  E_s _ := solEs
  E_u _ := solEu
  nontrivial_s _ := ⟨mkE3 0 1 0, ⟨rfl, rfl⟩, fun h => by
    have h1 : (mkE3 0 1 0 : E3) 1 = (0 : E3) 1 := congrArg (fun v : E3 => v 1) h
    have h01 : (0 : E3) 1 = 0 := rfl
    rw [mkE3_one, h01] at h1
    exact one_ne_zero h1⟩
  nontrivial_u _ := ⟨mkE3 1 0 0, ⟨rfl, rfl⟩, fun h => by
    have h0 : (mkE3 1 0 0 : E3) 0 = (0 : E3) 0 := congrArg (fun v : E3 => v 0) h
    have h00 : (0 : E3) 0 = 0 := rfl
    rw [mkE3_zero, h00] at h0
    exact one_ne_zero h0⟩
  split x v := by
    let v' : E3 := v
    refine ⟨(v' 2, mkE3 0 (v' 1) 0, mkE3 (v' 0) 0 0), ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩, ?_⟩
    · change v' = v' 2 • mkE3 0 0 1 + mkE3 0 (v' 1) 0 + mkE3 (v' 0) 0 0
      apply E3_ext <;> simp
    · rintro ⟨a, vs, vu⟩ ⟨⟨hs0, hs2⟩, ⟨hu1, hu2⟩, hv⟩
      let vs' : E3 := vs
      let vu' : E3 := vu
      have hs0' : vs' 0 = 0 := hs0
      have hs2' : vs' 2 = 0 := hs2
      have hu1' : vu' 1 = 0 := hu1
      have hu2' : vu' 2 = 0 := hu2
      have hv' : v' = a • mkE3 0 0 1 + vs' + vu' := hv
      have h0 : v' 0 = vu' 0 := by
        have := congrArg (fun w : E3 => w 0) hv'
        simpa [hs0'] using this
      have h1 : v' 1 = vs' 1 := by
        have := congrArg (fun w : E3 => w 1) hv'
        simpa [hu1'] using this
      have h2 : v' 2 = a := by
        have := congrArg (fun w : E3 => w 2) hv'
        simpa [hs2', hu2'] using this
      refine Prod.ext h2.symm (Prod.ext ?_ ?_)
      · change vs' = mkE3 0 (v' 1) 0
        apply E3_ext <;> simp [hs0', hs2', h1]
      · change vu' = mkE3 (v' 0) 0 0
        apply E3_ext <;> simp [hu1', hu2', h0]
  inv_s t x v hv := by
    let v' : E3 := v
    obtain ⟨g, _, hmf⟩ := mfderiv_solPhi_eq t x
    have hEq := hmf v'
    change (mfderiv (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) (solPhi t) x v' : E3) ∈ solEs
    rw [hEq]
    have h0 : v' 0 = 0 := hv.1
    have h2 : v' 2 = 0 := hv.2
    exact ⟨by simp [h0], by simp [h2]⟩
  inv_u t x v hv := by
    let v' : E3 := v
    obtain ⟨g, _, hmf⟩ := mfderiv_solPhi_eq t x
    have hEq := hmf v'
    change (mfderiv (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) (solPhi t) x v' : E3) ∈ solEu
    rw [hEq]
    have h1 : v' 1 = 0 := hv.1
    have h2 : v' 2 = 0 := hv.2
    exact ⟨by simp [h1], by simp [h2]⟩
  C := 1
  μ := mu
  hC := le_rfl
  hμ := mu_pos
  contract_s t _ x v hv := by
    let v' : E3 := v
    obtain ⟨g, hg, hmf⟩ := mfderiv_solPhi_eq t x
    change solNormAt (solOut (solPhi t x)) (mfderiv (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) (solPhi t) x v') ≤
      1 * Real.exp (-mu * t) * solNormAt (solOut x) v'
    rw [hmf v', ← hg, solNormAt_act]
    unfold solNormAt
    have h0 : v' 0 = 0 := hv.1
    have h2 : v' 2 = 0 := hv.2
    simp only [solInnerAt_apply, solPhiLift, PiLp.add_apply, mkE3_two, h0, h2,
      mul_zero, zero_add, add_zero]
    have hsq : Real.exp (-2 * mu * (solOut x 2 + t)) * v' 1 * v' 1 =
        (Real.exp (-mu * t)) ^ 2 * (Real.exp (-2 * mu * solOut x 2) * v' 1 * v' 1) := by
      rw [sq, ← Real.exp_add, ← mul_assoc, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le, one_mul]
  contract_u t _ x v hv := by
    let v' : E3 := v
    obtain ⟨g, hg, hmf⟩ := mfderiv_solPhi_eq (-t) x
    change solNormAt (solOut (solPhi (-t) x)) (mfderiv (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) (solPhi (-t)) x v') ≤
      1 * Real.exp (-mu * t) * solNormAt (solOut x) v'
    rw [hmf v', ← hg, solNormAt_act]
    unfold solNormAt
    have h1 : v' 1 = 0 := hv.1
    have h2 : v' 2 = 0 := hv.2
    simp only [solInnerAt_apply, solPhiLift, PiLp.add_apply, mkE3_two, h1, h2,
      mul_zero, add_zero]
    have hsq : Real.exp (2 * mu * (solOut x 2 + -t)) * v' 0 * v' 0 =
        (Real.exp (-mu * t)) ^ 2 * (Real.exp (2 * mu * solOut x 2) * v' 0 * v' 0) := by
      rw [sq, ← Real.exp_add, ← mul_assoc, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le, one_mul]

/-! ## Section 5: Riemannian Distance `solDist` via Lifted `C¹` Chains -/

lemma solNormAt_nonneg (p v : E3) : 0 ≤ solNormAt p v := Real.sqrt_nonneg _

lemma abs_two_le_solNormAt (p v : E3) : |v 2| ≤ solNormAt p v := by
  unfold solNormAt
  simp only [solInnerAt_apply]
  have e1 : 0 < Real.exp (2 * mu * p 2) := Real.exp_pos _
  have e2 : 0 < Real.exp (-2 * mu * p 2) := Real.exp_pos _
  have hle : (v 2) ^ 2 ≤
      Real.exp (2 * mu * p 2) * v 0 * v 0 + Real.exp (-2 * mu * p 2) * v 1 * v 1 + v 2 * v 2 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hle

lemma solNormAt_ge_exp_norm {p v : E3} {B : ℝ} (hB : |p 2| ≤ B) :
    Real.exp (-B * mu) * ‖v‖ ≤ solNormAt p v := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hB
  have h1 : Real.exp (-2 * B * mu) ≤ Real.exp (2 * mu * p 2) := by
    apply Real.exp_le_exp.mpr
    have : -B ≤ p 2 := (abs_le.mp hB).1
    nlinarith [mu_pos]
  have h2 : Real.exp (-2 * B * mu) ≤ Real.exp (-2 * mu * p 2) := by
    apply Real.exp_le_exp.mpr
    have : p 2 ≤ B := (abs_le.mp hB).2
    nlinarith [mu_pos]
  have h3 : Real.exp (-2 * B * mu) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith [mu_pos, hB0]
  have hsq : (Real.exp (-B * mu) * ‖v‖) ^ 2 ≤ solInnerAt p v v := by
    rw [mul_pow, norm_E3_sq, solInnerAt_apply]
    have hexp : Real.exp (-B * mu) ^ 2 = Real.exp (-2 * B * mu) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hexp]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have hlhs : 0 ≤ Real.exp (-B * mu) * ‖v‖ := by positivity
  rw [← Real.sqrt_sq hlhs]
  exact Real.sqrt_le_sqrt hsq

lemma solNormAt_le_exp_norm {p v : E3} {B : ℝ} (hB : |p 2| ≤ B) :
    solNormAt p v ≤ Real.exp (B * mu) * ‖v‖ := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hB
  have h1 : Real.exp (2 * mu * p 2) ≤ Real.exp (2 * B * mu) := by
    apply Real.exp_le_exp.mpr
    have : p 2 ≤ B := (abs_le.mp hB).2
    nlinarith [mu_pos]
  have h2 : Real.exp (-2 * mu * p 2) ≤ Real.exp (2 * B * mu) := by
    apply Real.exp_le_exp.mpr
    have : -B ≤ p 2 := (abs_le.mp hB).1
    nlinarith [mu_pos]
  have h3 : 1 ≤ Real.exp (2 * B * mu) := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith [mu_pos, hB0]
  have hsq : solInnerAt p v v ≤ (Real.exp (B * mu) * ‖v‖) ^ 2 := by
    rw [mul_pow, norm_E3_sq, solInnerAt_apply]
    have hexp : Real.exp (B * mu) ^ 2 = Real.exp (2 * B * mu) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hexp]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have hrhs : 0 ≤ Real.exp (B * mu) * ‖v‖ := by positivity
  rw [← Real.sqrt_sq hrhs]
  exact Real.sqrt_le_sqrt hsq

/-- A lifted `C¹` curve piece on a closed interval `[a, b]` in `ℝ³`. -/
structure LiftedC1Piece where
  a : ℝ
  b : ℝ
  hab : a ≤ b
  f : ℝ → E3
  hdiff : ∀ t ∈ Set.Icc a b, HasDerivAt f (deriv f t) t
  hcont : ContinuousOn (deriv f) (Set.Icc a b)

noncomputable def LiftedC1Piece.length (P : LiftedC1Piece) : ℝ :=
  ∫ t in P.a..P.b, solNormAt (P.f t) (deriv P.f t)

lemma LiftedC1Piece.continuousOn_f (P : LiftedC1Piece) : ContinuousOn P.f (Set.Icc P.a P.b) :=
  fun t ht => (P.hdiff t ht).continuousAt.continuousWithinAt

lemma LiftedC1Piece.continuousOn_integrand (P : LiftedC1Piece) :
    ContinuousOn (fun t => solNormAt (P.f t) (deriv P.f t)) (Set.Icc P.a P.b) := by
  have hc0 : ContinuousOn (fun t => P.f t 2) (Set.Icc P.a P.b) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn P.continuousOn_f
  have hd0 : ContinuousOn (fun t => deriv P.f t 0) (Set.Icc P.a P.b) :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn P.hcont
  have hd1 : ContinuousOn (fun t => deriv P.f t 1) (Set.Icc P.a P.b) :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn P.hcont
  have hd2 : ContinuousOn (fun t => deriv P.f t 2) (Set.Icc P.a P.b) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn P.hcont
  have he1 : ContinuousOn (fun t => Real.exp (2 * mu * P.f t 2)) (Set.Icc P.a P.b) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hc0)
  have he2 : ContinuousOn (fun t => Real.exp (-2 * mu * P.f t 2)) (Set.Icc P.a P.b) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hc0)
  exact Real.continuous_sqrt.comp_continuousOn
    (((he1.mul hd0).mul hd0).add ((he2.mul hd1).mul hd1) |>.add (hd2.mul hd2))

lemma LiftedC1Piece.intervalIntegrable (P : LiftedC1Piece) :
    IntervalIntegrable (fun t => solNormAt (P.f t) (deriv P.f t)) MeasureTheory.volume P.a P.b :=
  P.continuousOn_integrand.intervalIntegrable_of_Icc P.hab

lemma LiftedC1Piece.length_nonneg (P : LiftedC1Piece) : 0 ≤ P.length :=
  intervalIntegral.integral_nonneg P.hab fun _ _ => solNormAt_nonneg _ _

lemma LiftedC1Piece.abs_two_sub_le (P : LiftedC1Piece) {t : ℝ} (ht : t ∈ Set.Icc P.a P.b) :
    |P.f t 2 - P.f P.a 2| ≤ P.length := by
  have hderiv2 : ∀ s ∈ Set.Icc P.a t,
      HasDerivAt (fun τ => P.f τ 2) (deriv P.f s 2) s := fun s hs => by
    exact (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (P.hdiff s ⟨hs.1, le_trans hs.2 ht.2⟩)
  have hcont2 : ContinuousOn (fun s => deriv P.f s 2) (Set.Icc P.a t) :=
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn P.hcont).mono
      (Set.Icc_subset_Icc_right ht.2)
  have hftc : ∫ s in P.a..t, deriv P.f s 2 = P.f t 2 - P.f P.a 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hderiv2 s (by rwa [Set.uIcc_of_le ht.1] at hs))
      (hcont2.intervalIntegrable_of_Icc ht.1)
  have h1 : |P.f t 2 - P.f P.a 2| ≤ ∫ s in P.a..t, |deriv P.f s 2| := by
    rw [← hftc]
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm ht.1 (f := fun s => deriv P.f s 2)
  have h2 : ∫ s in P.a..t, |deriv P.f s 2| ≤ ∫ s in P.a..t, solNormAt (P.f s) (deriv P.f s) := by
    apply intervalIntegral.integral_mono_on ht.1
      ((continuous_abs.comp_continuousOn hcont2).intervalIntegrable_of_Icc ht.1)
      ((P.continuousOn_integrand.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    intro s _; exact abs_two_le_solNormAt _ _
  have h3 : ∫ s in P.a..t, solNormAt (P.f s) (deriv P.f s) ≤ P.length := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      ((P.continuousOn_integrand.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      ((P.continuousOn_integrand.mono (Set.Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2)
    have hnonneg : 0 ≤ ∫ s in t..P.b, solNormAt (P.f s) (deriv P.f s) :=
      intervalIntegral.integral_nonneg ht.2 fun _ _ => solNormAt_nonneg _ _
    unfold LiftedC1Piece.length; linarith
  linarith

lemma LiftedC1Piece.exp_norm_sub_le (P : LiftedC1Piece) {B : ℝ}
    (hB : ∀ t ∈ Set.Icc P.a P.b, |P.f t 2| ≤ B) :
    Real.exp (-B * mu) * ‖P.f P.b - P.f P.a‖ ≤ P.length := by
  have hftc : ∫ s in P.a..P.b, deriv P.f s = P.f P.b - P.f P.a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => P.hdiff s (by rwa [Set.uIcc_of_le P.hab] at hs))
      (P.hcont.intervalIntegrable_of_Icc P.hab)
  have h1 : ‖P.f P.b - P.f P.a‖ ≤ ∫ s in P.a..P.b, ‖deriv P.f s‖ := by
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm P.hab
  have h2 : Real.exp (-B * mu) * ∫ s in P.a..P.b, ‖deriv P.f s‖ ≤ P.length := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on P.hab
      ((continuousOn_const.mul (continuous_norm.comp_continuousOn P.hcont)).intervalIntegrable_of_Icc P.hab)
      P.intervalIntegrable
    intro s hs
    exact solNormAt_ge_exp_norm (hB s hs)
  have hexp_pos : 0 ≤ Real.exp (-B * mu) := (Real.exp_pos _).le
  calc Real.exp (-B * mu) * ‖P.f P.b - P.f P.a‖
      ≤ Real.exp (-B * mu) * ∫ s in P.a..P.b, ‖deriv P.f s‖ :=
        mul_le_mul_of_nonneg_left h1 hexp_pos
    _ ≤ P.length := h2

/-- A valid chain of lifted `C¹` pieces connecting `p₀` to `p₁`. -/
def IsLiftedChain : List LiftedC1Piece → E3 → E3 → Prop
  | [], p₀, p₁ => p₀ = p₁
  | P :: rest, p₀, p₁ => P.f P.a = p₀ ∧ IsLiftedChain rest (P.f P.b) p₁

noncomputable def chainLength : List LiftedC1Piece → ℝ
  | [] => 0
  | P :: rest => P.length + chainLength rest

lemma chainLength_nonneg : ∀ L : List LiftedC1Piece, 0 ≤ chainLength L
  | [] => le_rfl
  | P :: rest => add_nonneg P.length_nonneg (chainLength_nonneg rest)

lemma chainLength_append (L₁ L₂ : List LiftedC1Piece) :
    chainLength (L₁ ++ L₂) = chainLength L₁ + chainLength L₂ := by
  induction L₁ with
  | nil => simp [chainLength]
  | cons P rest ih => simp [chainLength, ih, add_assoc]

lemma IsLiftedChain.append {L₁ L₂ : List LiftedC1Piece} {p₀ p₁ p₂ : E3}
    (h₁ : IsLiftedChain L₁ p₀ p₁) (h₂ : IsLiftedChain L₂ p₁ p₂) :
    IsLiftedChain (L₁ ++ L₂) p₀ p₂ := by
  induction L₁ generalizing p₀ with
  | nil => subst h₁; exact h₂
  | cons P rest ih => exact ⟨h₁.1, ih h₁.2⟩

/-- Two-case lower bound on any lifted `C¹` chain from `p₀` to `p₁`! -/
lemma sol_chain_lower_bound (L : List LiftedC1Piece) {p₀ p₁ : E3}
    (hL : IsLiftedChain L p₀ p₁) :
    1 / 4 ≤ chainLength L ∨ Real.exp (-(|p₀ 2| + 1 / 4) * mu) * ‖p₁ - p₀‖ ≤ chainLength L := by
  by_cases hstay : ∀ P ∈ L, ∀ t ∈ Set.Icc P.a P.b, |P.f t 2 - p₀ 2| ≤ 1 / 4
  · right
    have haux : ∀ (M : List LiftedC1Piece) (q₀ q₁ : E3),
        IsLiftedChain M q₀ q₁ →
        (∀ P ∈ M, ∀ t ∈ Set.Icc P.a P.b, |P.f t 2| ≤ |p₀ 2| + 1 / 4) →
        Real.exp (-(|p₀ 2| + 1 / 4) * mu) * ‖q₁ - q₀‖ ≤ chainLength M := by
      intro M
      induction M with
      | nil =>
        intro q₀ q₁ hM _
        subst hM; simp [chainLength]
      | cons P rest ih =>
        intro q₀ q₁ hM hbound
        have hP : Real.exp (-(|p₀ 2| + 1 / 4) * mu) * ‖P.f P.b - q₀‖ ≤ P.length := by
          rw [← hM.1]
          exact P.exp_norm_sub_le (hbound P (by simp))
        have hR : Real.exp (-(|p₀ 2| + 1 / 4) * mu) * ‖q₁ - P.f P.b‖ ≤ chainLength rest :=
          ih (P.f P.b) q₁ hM.2 fun Q hQ => hbound Q (by simp [hQ])
        have htri : ‖q₁ - q₀‖ ≤ ‖q₁ - P.f P.b‖ + ‖P.f P.b - q₀‖ := by
          have : q₁ - q₀ = (q₁ - P.f P.b) + (P.f P.b - q₀) := by abel
          rw [this]; exact norm_add_le _ _
        have hexp_pos : 0 ≤ Real.exp (-(|p₀ 2| + 1 / 4) * mu) := (Real.exp_pos _).le
        have hmul := mul_le_mul_of_nonneg_left htri hexp_pos
        simp only [chainLength]
        linarith
    apply haux L p₀ p₁ hL
    intro P hP t ht
    have h1 := hstay P hP t ht
    have h2 := abs_sub_abs_le_abs_sub (P.f t 2) (p₀ 2)
    linarith
  · left
    push Not at hstay
    rcases hstay with ⟨P, hPM, t, ht, hgt⟩
    have haux : ∀ (M : List LiftedC1Piece) (q₀ q₁ : E3),
        IsLiftedChain M q₀ q₁ → P ∈ M → |P.f t 2 - q₀ 2| ≤ chainLength M := by
      intro M
      induction M with
      | nil => intro _ _ _ hmem; simp at hmem
      | cons Q rest ih =>
        intro q₀ q₁ hM hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem_rest
        · rw [← hM.1]
          have h1 := P.abs_two_sub_le ht
          simp only [chainLength]
          linarith [chainLength_nonneg rest]
        · have h1 := ih (Q.f Q.b) q₁ hM.2 hmem_rest
          have h2 : |Q.f Q.b 2 - q₀ 2| ≤ Q.length := by
            rw [← hM.1]
            exact Q.abs_two_sub_le ⟨Q.hab, le_rfl⟩
          have htri : |P.f t 2 - q₀ 2| ≤ |P.f t 2 - Q.f Q.b 2| + |Q.f Q.b 2 - q₀ 2| := by
            have : P.f t 2 - q₀ 2 = (P.f t 2 - Q.f Q.b 2) + (Q.f Q.b 2 - q₀ 2) := by ring
            rw [this]; exact abs_add_le _ _
          simp only [chainLength]
          linarith
    linarith [haux L p₀ p₁ hL hPM]

/-- Lifting a `C¹` segment `γ : ℝ → Sol3` on `[a, b]` lying inside a single chart `chartOf q₀`. -/
lemma lift_C1Segment_in_chart (γ : C1Segment 3 Sol3) {a b : ℝ} (hab : a ≤ b)
    (q₀ : E3) (hchart : ∀ t ∈ Set.Icc a b, γ.toFun t ∈ (chartOf q₀).source)
    (p₀ : E3) (hp₀ : proj p₀ = γ.toFun a) :
    ∃ P : LiftedC1Piece, P.a = a ∧ P.b = b ∧ P.f a = p₀ ∧ proj (P.f b) = γ.toFun b ∧
      ∀ t ∈ Set.Icc a b, solNormAt (P.f t) (deriv P.f t) =
        solRiem.norm (γ.toFun t) (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) γ.toFun t 1) := by
  let w₀ := chartOf q₀ (γ.toFun a)
  have hw₀ : proj w₀ = γ.toFun a := by
    rw [← chartOf_symm_apply q₀ w₀]
    exact (chartOf q₀).left_inv (hchart a ⟨le_rfl, hab⟩)
  obtain ⟨g, hg⟩ := (proj_eq_iff w₀ p₀).mp (hw₀.trans hp₀.symm)
  let f : ℝ → E3 := fun t => act g (chartOf q₀ (γ.toFun t))
  have hf_proj : ∀ t ∈ Set.Icc a b, proj (f t) = γ.toFun t := by
    intro t ht
    simp only [f, proj_act]
    rw [← chartOf_symm_apply q₀ (chartOf q₀ (γ.toFun t))]
    exact (chartOf q₀).left_inv (hchart t ht)
  have hf_a : f a = p₀ := hg
  have hopen : IsOpen (γ.toFun ⁻¹' (chartOf q₀).source) :=
    (chartOf q₀).open_source.preimage (γ.contMDiff.continuous)
  have hf_contDiffOn : ContDiffOn ℝ 1 f (γ.toFun ⁻¹' (chartOf q₀).source) := by
    rw [IsOpen.contDiffOn_iff hopen]
    intro t ht
    have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) 1 γ.toFun t := γ.contMDiff t
    have hchart_at : ContMDiffAt (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) ⊤ (chartOf q₀) (γ.toFun t) := by
      have hmem_atl : chartOf q₀ ∈ atlas E3 Sol3 := ⟨q₀, rfl⟩
      exact contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hmem_atl) ht
    have hcomp_at : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) 1 (chartOf q₀ ∘ γ.toFun) t :=
      (hchart_at.of_le (by simp)).comp t hγ_at
    rw [contMDiffAt_iff_contDiffAt] at hcomp_at
    exact (act_contDiff g).contDiffAt.of_le (by simp) |>.comp t hcomp_at
  have hf_diff : ∀ t ∈ Set.Icc a b, HasDerivAt f (deriv f t) t := by
    intro t ht
    have hcd : ContDiffAt ℝ 1 f t := (IsOpen.contDiffOn_iff hopen).mp hf_contDiffOn (hchart t ht)
    exact (hcd.differentiableAt (by simp)).hasDerivAt
  have hf_cont_deriv : ContinuousOn (deriv f) (Set.Icc a b) := by
    have hcd : ContinuousOn (deriv f) (γ.toFun ⁻¹' (chartOf q₀).source) :=
      (hf_contDiffOn.continuousOn_derivWithin hopen.uniqueDiffOn le_rfl).congr fun t ht =>
        (derivWithin_of_isOpen hopen ht).symm
    exact hcd.mono hchart
  let P : LiftedC1Piece := ⟨a, b, hab, f, hf_diff, hf_cont_deriv⟩
  refine ⟨P, rfl, rfl, hf_a, hf_proj b ⟨hab, le_rfl⟩, ?_⟩
  intro t ht
  have hmem_t : t ∈ γ.toFun ⁻¹' (chartOf q₀).source := hchart t ht
  have hev : (proj ∘ f) =ᶠ[𝓝 t] γ.toFun := by
    filter_upwards [hopen.mem_nhds hmem_t] with s hs
    simp only [Function.comp_apply, f, proj_act]
    rw [← chartOf_symm_apply q₀ (chartOf q₀ (γ.toFun s))]
    exact (chartOf q₀).left_inv hs
  have hf_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) f t :=
    ((hf_diff t ht).differentiableAt).mdifferentiableAt
  have hmf_ev : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) γ.toFun t 1 =
      mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) (proj ∘ f) t 1 := by
    have he := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E3)) hev.symm
    exact congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace (𝓘(ℝ, E3)) (γ.toFun t) => L 1) he
  have hcomp_val : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) (proj ∘ f) t 1 =
      mfderiv (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) proj (f t) (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) f t 1) := by
    have h1 := mfderiv_comp t (proj_mdifferentiableAt (f t)) hf_mdiff
    exact congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace (𝓘(ℝ, E3)) (proj (f t)) => L 1) h1
  have hf_deriv1 : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) f t 1 = deriv f t := by
    rw [mfderiv_eq_fderiv]
    change (fderiv ℝ f t) 1 = deriv f t
    rw [(hf_diff t ht).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  have hpt : proj (f t) = γ.toFun t := hf_proj t ht
  rw [hmf_ev, hcomp_val, hf_deriv1, ← hpt, solRiem_norm_mfderiv_proj]

/-- Lifting any `C1Segment 3 Sol3` on `[0, 1]` to a finite `LiftedC1Piece` chain with equal length! -/
lemma lift_C1Segment (γ : C1Segment 3 Sol3) (p₀ : E3) (hp₀ : proj p₀ = γ.toFun 0) :
    ∃ (L : List LiftedC1Piece) (p₁ : E3),
      IsLiftedChain L p₀ p₁ ∧ proj p₁ = γ.toFun 1 ∧ chainLength L = γ.length solRiem := by
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ t : ℝ, γ.toFun ⁻¹' (chartAt E3 (γ.toFun t)).source := by
    intro t _
    exact Set.mem_iUnion.mpr ⟨t, mem_chart_source E3 (γ.toFun t)⟩
  have hopen_cov : ∀ t : ℝ, IsOpen (γ.toFun ⁻¹' (chartAt E3 (γ.toFun t)).source) := fun t =>
    (chartAt E3 (γ.toFun t)).open_source.preimage γ.contMDiff.continuous
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hopen_cov hcov
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  let M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hstep_lt : (1 : ℝ) / (M : ℝ) < δ := by
    have h1 : 1 / δ < (M : ℝ) := lt_trans hN_gt (by exact_mod_cast Nat.lt_succ_self N)
    exact (div_lt_iff₀ hM_pos).mpr (by rwa [div_lt_iff₀ hδ_pos, mul_comm] at h1)
  let integrand : ℝ → ℝ := fun t =>
    solRiem.norm (γ.toFun t) (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) γ.toFun t 1)
  have hrec : ∀ k : ℕ, k ≤ M →
      ∃ (L : List LiftedC1Piece) (pk : E3),
        IsLiftedChain L p₀ pk ∧ proj pk = γ.toFun ((k : ℝ) / (M : ℝ)) ∧
        chainLength L = ∫ t in (0 : ℝ)..((k : ℝ) / (M : ℝ)), integrand t ∧
        IntervalIntegrable integrand MeasureTheory.volume 0 ((k : ℝ) / (M : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], p₀, rfl, by simpa using hp₀, by simp [chainLength], ?_⟩
      simp [IntervalIntegrable.refl]
    | succ j ih =>
      intro hjk
      obtain ⟨L, pj, hL, hpj, hlen, hint⟩ := ih (Nat.le_of_succ_le hjk)
      let a : ℝ := (j : ℝ) / (M : ℝ)
      let b : ℝ := ((j + 1 : ℕ) : ℝ) / (M : ℝ)
      have hab : a ≤ b := by
        apply div_le_div_of_nonneg_right _ hM_pos.le
        exact_mod_cast Nat.le_succ j
      have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, (div_le_one hM_pos).mpr ?_⟩
        exact_mod_cast Nat.le_of_succ_le hjk
      obtain ⟨t0, ht0⟩ := hleb a ha_mem
      have hsub : ∀ t ∈ Set.Icc a b, γ.toFun t ∈ (chartOf (solOut (γ.toFun t0))).source := by
        intro t ht
        have hball : t ∈ Metric.ball a δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          have hba : b - a = 1 / (M : ℝ) := by
            simp only [a, b]; push_cast; ring
          linarith [ht.2]
        exact ht0 hball
      obtain ⟨P, hPa, hPb, hPfa, hPfb, hPeq⟩ :=
        lift_C1Segment_in_chart γ hab (solOut (γ.toFun t0)) hsub pj hpj
      have hPint : IntervalIntegrable integrand MeasureTheory.volume a b := by
        have h1 : IntervalIntegrable (fun t => solNormAt (P.f t) (deriv P.f t))
            MeasureTheory.volume a b := by
          rw [← hPa, ← hPb]; exact P.intervalIntegrable
        refine h1.congr fun t ht => ?_
        have ht' : t ∈ Set.Icc a b := Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hab] at ht)
        exact hPeq t ht'
      have hPlen : P.length = ∫ t in a..b, integrand t := by
        unfold LiftedC1Piece.length
        rw [hPa, hPb]
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hab] at ht
        exact hPeq t ht
      refine ⟨L ++ [P], P.f b, hL.append ⟨by rwa [hPa], by simp [IsLiftedChain, hPb]⟩, hPfb, ?_, ?_⟩
      · rw [chainLength_append, chainLength, chainLength, add_zero, hlen, hPlen]
        exact intervalIntegral.integral_add_adjacent_intervals hint hPint
      · exact hint.trans hPint
  obtain ⟨L, pM, hL, hpM, hlen, _⟩ := hrec M le_rfl
  have hMM : (M : ℝ) / (M : ℝ) = 1 := div_self hM_pos.ne'
  rw [hMM] at hpM hlen
  exact ⟨L, pM, hL, hpM, hlen⟩

/-- Lifting any `PiecewiseC1Path 3 Sol3` to a `LiftedC1Piece` chain with equal length! -/
lemma lift_PiecewiseC1Path {x y : Sol3} (path : PiecewiseC1Path 3 Sol3 x y)
    (p₀ : E3) (hp₀ : proj p₀ = x) :
    ∃ (L : List LiftedC1Piece) (p₁ : E3),
      IsLiftedChain L p₀ p₁ ∧ proj p₁ = y ∧ chainLength L = path.length solRiem := by
  induction path generalizing p₀ with
  | single γ => exact lift_C1Segment γ p₀ hp₀
  | cons γ h0 h1 rest ih =>
    obtain ⟨L₁, pmid, hL₁, hpmid, hlen₁⟩ := lift_C1Segment γ p₀ (hp₀.trans h0.symm)
    obtain ⟨L₂, p₁, hL₂, hp₁, hlen₂⟩ := ih pmid (hpmid.trans h1)
    refine ⟨L₁ ++ L₂, p₁, hL₁.append hL₂, hp₁, ?_⟩
    rw [chainLength_append, hlen₁, hlen₂]
    rfl

lemma piecewiseC1Path_length_nonneg {x y : Sol3} (path : PiecewiseC1Path 3 Sol3 x y) :
    0 ≤ path.length solRiem := by
  rcases proj_surjective x with ⟨p₀, rfl⟩
  obtain ⟨L, _, _, _, hlen⟩ := lift_PiecewiseC1Path path p₀ rfl
  rw [← hlen]
  exact chainLength_nonneg L

lemma path_length_cast {x x' y y' : Sol3} (hx : x = x') (hy : y = y')
    (p : PiecewiseC1Path 3 Sol3 x y) :
    (hx ▸ hy ▸ p : PiecewiseC1Path 3 Sol3 x' y').length solRiem = p.length solRiem := by
  subst hx; subst hy; rfl

/-- Concatenation of two `PiecewiseC1Path`s. -/
def pathAppend {x y z : Sol3} :
    PiecewiseC1Path 3 Sol3 x y → PiecewiseC1Path 3 Sol3 y z → PiecewiseC1Path 3 Sol3 x z
  | .single γ, q => .cons γ rfl rfl q
  | .cons γ h0 h1 rest, q => .cons γ h0 h1 (pathAppend rest q)

lemma pathAppend_length {x y z : Sol3}
    (p : PiecewiseC1Path 3 Sol3 x y) (q : PiecewiseC1Path 3 Sol3 y z) :
    (pathAppend p q).length solRiem = p.length solRiem + q.length solRiem := by
  induction p with
  | single γ => rfl
  | cons γ h0 h1 rest ih =>
    change γ.length solRiem + (pathAppend rest q).length solRiem =
      (γ.length solRiem + rest.length solRiem) + q.length solRiem
    rw [ih]; ring

/-- Reversal of a `C1Segment`. -/
noncomputable def segRev (γ : C1Segment 3 Sol3) : C1Segment 3 Sol3 where
  toFun := fun t => γ.toFun (1 - t)
  contMDiff := γ.contMDiff.comp (contDiff_const.sub contDiff_id).contMDiff

lemma segRev_length (γ : C1Segment 3 Sol3) : (segRev γ).length solRiem = γ.length solRiem := by
  unfold C1Segment.length segRev
  have hpoint : ∀ t : ℝ,
      solRiem.norm (γ.toFun (1 - t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) (fun s => γ.toFun (1 - s)) t 1) =
      solRiem.norm (γ.toFun (1 - t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) γ.toFun (1 - t) 1) := by
    intro t
    have haff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 1 - s) t := by
      have hc : ContDiff ℝ ⊤ (fun s : ℝ => 1 - s) := contDiff_const.sub contDiff_id
      exact (hc.contMDiff.mdifferentiable (by simp)) t
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) γ.toFun (1 - t) :=
      (γ.contMDiff.mdifferentiable (by simp)) (1 - t)
    have hcomp := mfderiv_comp t hγ_md haff
    have hcomp1 := congrArg
      (fun L : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace (𝓘(ℝ, E3)) (γ.toFun (1 - t)) => L 1) hcomp
    change (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) (fun s => γ.toFun (1 - s)) t) 1 =
      (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) γ.toFun (1 - t))
        ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => 1 - s) t) 1) at hcomp1
    rw [hcomp1]
    have hderiv_aff : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 1 - s) t 1 = -1 := by
      rw [mfderiv_eq_fderiv]
      have hd : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) t := by
        have h1 := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        have hsub : ((0 : ℝ) - 1) = -1 := by norm_num
        rwa [hsub] at h1
      change (fderiv ℝ (fun s : ℝ => 1 - s) t) 1 = -1
      rw [hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rw [hderiv_aff, map_neg]
    simp only [solRiem_norm_eq, solNormAt]
    congr 1
    let w : E3 := mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) γ.toFun (1 - t) 1
    change solInnerAt (solOut (γ.toFun (1 - t))) (-w) (-w) = solInnerAt (solOut (γ.toFun (1 - t))) w w
    simp only [solInnerAt_apply, PiLp.neg_apply]; ring
  simp_rw [hpoint]
  simpa using intervalIntegral.integral_comp_sub_left
    (fun s => solRiem.norm (γ.toFun s) (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) γ.toFun s 1)) (1 : ℝ) (a := 0) (b := 1)

/-- Reversal of a `PiecewiseC1Path`. -/
noncomputable def pathRev {x y : Sol3} :
    PiecewiseC1Path 3 Sol3 x y → PiecewiseC1Path 3 Sol3 y x
  | .single γ =>
    have h0 : (segRev γ).toFun 0 = γ.toFun 1 := by simp [segRev]
    have h1 : (segRev γ).toFun 1 = γ.toFun 0 := by simp [segRev]
    h0 ▸ h1 ▸ .single (segRev γ)
  | @PiecewiseC1Path.cons _ _ _ _ _ x y z γ h0 h1 rest =>
    have h0' : (segRev γ).toFun 0 = y := by simp [segRev, h1]
    have h1' : (segRev γ).toFun 1 = x := by simp [segRev, h0]
    pathAppend (pathRev rest) (h0' ▸ h1' ▸ .single (segRev γ))

lemma pathRev_length {x y : Sol3} (p : PiecewiseC1Path 3 Sol3 x y) :
    (pathRev p).length solRiem = p.length solRiem := by
  induction p with
  | single γ =>
    unfold pathRev
    rw [path_length_cast]
    exact segRev_length γ
  | cons γ h0 h1 rest ih =>
    unfold pathRev
    rw [pathAppend_length, ih, path_length_cast]
    change rest.length solRiem + (segRev γ).length solRiem = γ.length solRiem + rest.length solRiem
    rw [segRev_length γ, add_comm]

/-- Straight-line `C¹` segment in `ℝ³` projected to `Sol3`. -/
noncomputable def lineSeg (p q : E3) : C1Segment 3 Sol3 where
  toFun := fun t => proj (p + t • (q - p))
  contMDiff := by
    have hlin : ContDiff ℝ ⊤ (fun t : ℝ => p + t • (q - p)) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    exact (proj_contMDiff.comp hlin.contMDiff).of_le (by simp)

lemma lineSeg_zero (p q : E3) : (lineSeg p q).toFun 0 = proj p := by simp [lineSeg]
lemma lineSeg_one (p q : E3) : (lineSeg p q).toFun 1 = proj q := by simp [lineSeg]

lemma lineSeg_length (p q : E3) :
    (lineSeg p q).length solRiem = ∫ t in (0 : ℝ)..1, solNormAt (p + t • (q - p)) (q - p) := by
  unfold C1Segment.length
  apply intervalIntegral.integral_congr
  intro t _
  change solRiem.norm (proj (p + t • (q - p)))
      (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) (proj ∘ fun s : ℝ => p + s • (q - p)) t 1) =
    solNormAt (p + t • (q - p)) (q - p)
  have hlin : HasDerivAt (fun s : ℝ => p + s • (q - p)) (q - p) t := by
    simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p
  have hlin_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) (fun s : ℝ => p + s • (q - p)) t :=
    hlin.differentiableAt.mdifferentiableAt
  have hcomp := mfderiv_comp t (proj_mdifferentiableAt (p + t • (q - p))) hlin_md
  have hcomp1 := congrArg
    (fun L : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace (𝓘(ℝ, E3)) (proj (p + t • (q - p))) => L 1) hcomp
  change (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) (proj ∘ fun s : ℝ => p + s • (q - p)) t) 1 =
      (mfderiv (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) proj (p + t • (q - p)))
        ((mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) (fun s : ℝ => p + s • (q - p)) t) 1) at hcomp1
  rw [hcomp1]
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E3)) (fun s : ℝ => p + s • (q - p)) t 1 = q - p := by
    rw [mfderiv_eq_fderiv]
    change (fderiv ℝ (fun s : ℝ => p + s • (q - p)) t) 1 = q - p
    rw [hlin.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [h1, solRiem_norm_mfderiv_proj]

lemma linePath_exists (x y : Sol3) : Nonempty (PiecewiseC1Path 3 Sol3 x y) := by
  rcases proj_surjective x with ⟨p, rfl⟩
  rcases proj_surjective y with ⟨q, rfl⟩
  have h0 : (lineSeg p q).toFun 0 = proj p := lineSeg_zero p q
  have h1 : (lineSeg p q).toFun 1 = proj q := lineSeg_one p q
  exact ⟨h0 ▸ h1 ▸ .single (lineSeg p q)⟩

lemma riemannianDistVal_le_lineSeg (p q : E3) :
    riemannianDistVal solRiem (proj p) (proj q) ≤ (lineSeg p q).length solRiem := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro L ⟨path, rfl⟩
    exact piecewiseC1Path_length_nonneg path
  · have h0 : (lineSeg p q).toFun 0 = proj p := lineSeg_zero p q
    have h1 : (lineSeg p q).toFun 1 = proj q := lineSeg_one p q
    exact ⟨h0 ▸ h1 ▸ .single (lineSeg p q), path_length_cast h0 h1 (.single (lineSeg p q))⟩

lemma lineSeg_length_le_exp (p q : E3) :
    (lineSeg p q).length solRiem ≤ Real.exp (max |p 2| |q 2| * mu) * ‖q - p‖ := by
  rw [lineSeg_length]
  let B : ℝ := max |p 2| |q 2|
  have hcont : ContinuousOn (fun t : ℝ => solNormAt (p + t • (q - p)) (q - p)) (Set.Icc 0 1) := by
    have hlin : Continuous (fun t : ℝ => (p + t • (q - p)) 2) :=
      (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))
    unfold solNormAt
    simp only [solInnerAt_apply]
    exact (Real.continuous_sqrt.comp (
      ((Real.continuous_exp.comp (continuous_const.mul hlin)).mul continuous_const).mul continuous_const
      |>.add (((Real.continuous_exp.comp (continuous_const.mul hlin)).mul continuous_const).mul continuous_const)
      |>.add continuous_const)).continuousOn
  calc ∫ t in (0 : ℝ)..1, solNormAt (p + t • (q - p)) (q - p)
      ≤ ∫ _ in (0 : ℝ)..1, (Real.exp (B * mu) * ‖q - p‖) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          (hcont.intervalIntegrable_of_Icc (by norm_num))
          intervalIntegrable_const
        intro t ht
        apply solNormAt_le_exp_norm (B := B)
        have hcoord : (p + t • (q - p)) 2 = (1 - t) * p 2 + t * q 2 := by
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
        rw [hcoord]
        calc |(1 - t) * p 2 + t * q 2|
            ≤ |(1 - t) * p 2| + |t * q 2| := abs_add_le _ _
          _ = (1 - t) * |p 2| + t * |q 2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
          _ ≤ (1 - t) * B + t * B := by
              nlinarith [le_max_left |p 2| |q 2|, le_max_right |p 2| |q 2|, ht.1, ht.2]
          _ = B := by ring
    _ = Real.exp (B * mu) * ‖q - p‖ := by simp

/-- Key lower bound on `riemannianDistVal`: every path from `proj p` to `proj q` either has
length `≥ 1/4` or achieves `exp(-(|p 2| + 1/4) μ) * ‖act g q - p‖` for some `g ∈ Γ`. -/
lemma riemannianDistVal_lower_bound (p q : E3) {c : ℝ}
    (hc1 : c ≤ 1 / 4)
    (hc2 : ∀ g : Gamma, c ≤ Real.exp (-(|p 2| + 1 / 4) * mu) * ‖act g q - p‖) :
    c ≤ riemannianDistVal solRiem (proj p) (proj q) := by
  apply le_csInf
  · obtain ⟨path⟩ := linePath_exists (proj p) (proj q)
    exact ⟨path.length solRiem, path, rfl⟩
  · rintro L ⟨path, rfl⟩
    obtain ⟨M, p₁, hM, hp₁, hlen⟩ := lift_PiecewiseC1Path path p rfl
    rw [← hlen]
    obtain ⟨g, hg⟩ := (proj_eq_iff q p₁).mp hp₁.symm
    rcases sol_chain_lower_bound M hM with h1 | h2
    · linarith
    · rw [← hg] at h2
      linarith [hc2 g]

lemma riemannianDistVal_self (x : Sol3) : riemannianDistVal solRiem x x = 0 := by
  rcases proj_surjective x with ⟨p, rfl⟩
  apply le_antisymm
  · calc riemannianDistVal solRiem (proj p) (proj p)
        ≤ (lineSeg p p).length solRiem := riemannianDistVal_le_lineSeg p p
      _ ≤ Real.exp (max |p 2| |p 2| * mu) * ‖p - p‖ := lineSeg_length_le_exp p p
      _ = 0 := by simp
  · apply le_csInf
    · obtain ⟨path⟩ := linePath_exists (proj p) (proj p)
      exact ⟨path.length solRiem, path, rfl⟩
    · rintro L ⟨path, rfl⟩
      exact piecewiseC1Path_length_nonneg path

lemma riemannianDistVal_comm (x y : Sol3) :
    riemannianDistVal solRiem x y = riemannianDistVal solRiem y x := by
  have hle : ∀ a b : Sol3, riemannianDistVal solRiem a b ≤ riemannianDistVal solRiem b a := by
    intro a b
    apply le_csInf
    · obtain ⟨path⟩ := linePath_exists b a
      exact ⟨path.length solRiem, path, rfl⟩
    · rintro L ⟨path, rfl⟩
      apply csInf_le
      · refine ⟨0, ?_⟩; rintro L' ⟨p', rfl⟩; exact piecewiseC1Path_length_nonneg p'
      · exact ⟨pathRev path, pathRev_length path⟩
  exact le_antisymm (hle x y) (hle y x)

lemma riemannianDistVal_triangle (x y z : Sol3) :
    riemannianDistVal solRiem x z ≤
      riemannianDistVal solRiem x y + riemannianDistVal solRiem y z := by
  have hne1 : {L : ℝ | ∃ p : PiecewiseC1Path 3 Sol3 x y, p.length solRiem = L}.Nonempty := by
    obtain ⟨p⟩ := linePath_exists x y; exact ⟨_, p, rfl⟩
  have hne2 : {L : ℝ | ∃ p : PiecewiseC1Path 3 Sol3 y z, p.length solRiem = L}.Nonempty := by
    obtain ⟨p⟩ := linePath_exists y z; exact ⟨_, p, rfl⟩
  have hbdd : BddBelow {L : ℝ | ∃ p : PiecewiseC1Path 3 Sol3 x z, p.length solRiem = L} := by
    refine ⟨0, ?_⟩; rintro L ⟨p, rfl⟩; exact piecewiseC1Path_length_nonneg p
  suffices h : ∀ L₁ ∈ {L : ℝ | ∃ p : PiecewiseC1Path 3 Sol3 x y, p.length solRiem = L},
      ∀ L₂ ∈ {L : ℝ | ∃ p : PiecewiseC1Path 3 Sol3 y z, p.length solRiem = L},
        riemannianDistVal solRiem x z ≤ L₁ + L₂ by
    have h1 : ∀ L₂ ∈ {L : ℝ | ∃ p : PiecewiseC1Path 3 Sol3 y z, p.length solRiem = L},
        riemannianDistVal solRiem x z - L₂ ≤ riemannianDistVal solRiem x y := by
      intro L₂ hL₂
      apply le_csInf hne1
      intro L₁ hL₁
      linarith [h L₁ hL₁ L₂ hL₂]
    have h2 : riemannianDistVal solRiem x z - riemannianDistVal solRiem x y ≤
        riemannianDistVal solRiem y z := by
      apply le_csInf hne2
      intro L₂ hL₂
      linarith [h1 L₂ hL₂]
    linarith
  rintro L₁ ⟨p₁, rfl⟩ L₂ ⟨p₂, rfl⟩
  apply csInf_le hbdd
  exact ⟨pathAppend p₁ p₂, pathAppend_length p₁ p₂⟩

lemma eq_of_riemannianDistVal_eq_zero {x y : Sol3}
    (h0 : riemannianDistVal solRiem x y = 0) : x = y := by
  by_contra hne
  rcases proj_surjective x with ⟨p, rfl⟩
  rcases proj_surjective y with ⟨q, rfl⟩
  obtain ⟨r, hr_pos, hr⟩ := exists_pos_dist_orbit (Ne.symm hne)
  let c : ℝ := min (1 / 4) (Real.exp (-(|p 2| + 1 / 4) * mu) * r)
  have hc_pos : 0 < c := lt_min (by norm_num) (mul_pos (Real.exp_pos _) hr_pos)
  have hge : c ≤ riemannianDistVal solRiem (proj p) (proj q) := by
    apply riemannianDistVal_lower_bound p q (min_le_left _ _)
    intro g
    apply le_trans (min_le_right _ _)
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [← dist_eq_norm]
    exact hr g
  linarith

/-- The Riemannian metric `solDist` on `Sol3`. -/
noncomputable def solDist : MetricOn Sol3 where
  dist := riemannianDistVal solRiem
  dist_self := riemannianDistVal_self
  dist_comm := riemannianDistVal_comm
  dist_triangle := riemannianDistVal_triangle
  eq_of_dist_eq_zero := eq_of_riemannianDistVal_eq_zero

lemma solDist_isRiem : IsRiemannianDist solRiem solDist := by
  refine ⟨fun _ _ => rfl, fun s => ?_⟩
  constructor
  · intro hs x hx
    rcases proj_surjective x with ⟨p, rfl⟩
    have hpre : IsOpen (proj ⁻¹' s) := hs.preimage proj_continuous
    obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp hpre p hx
    let r' : ℝ := min r (1 / 4)
    have hr'_pos : 0 < r' := lt_min hr_pos (by norm_num)
    let ε : ℝ := Real.exp (-(|p 2| + 1 / 4) * mu) * r'
    have hε_pos : 0 < ε := mul_pos (Real.exp_pos _) hr'_pos
    refine ⟨ε, hε_pos, fun y hy => ?_⟩
    rcases proj_surjective y with ⟨q, rfl⟩
    have hexp_le1 : Real.exp (-(|p 2| + 1 / 4) * mu) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mu_pos, abs_nonneg (p 2)])
    have hnot_all : ¬ ∀ g : Gamma, ε ≤ Real.exp (-(|p 2| + 1 / 4) * mu) * ‖act g q - p‖ := by
      intro hall
      have hge := riemannianDistVal_lower_bound p q (by
        have hr'4 : r' ≤ 1 / 4 := min_le_right _ _
        nlinarith [Real.exp_pos (-(|p 2| + 1 / 4) * mu)]) hall
      change riemannianDistVal solRiem (proj p) (proj q) < ε at hy
      linarith
    push Not at hnot_all
    rcases hnot_all with ⟨g, hg⟩
    have hlt_r' : ‖act g q - p‖ < r' := by
      have hpos : 0 < Real.exp (-(|p 2| + 1 / 4) * mu) := Real.exp_pos _
      exact lt_of_mul_lt_mul_left hg hpos.le
    have hmem : act g q ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_lt_of_le hlt_r' (min_le_left _ _)
    have hs_mem : proj (act g q) ∈ s := hr hmem
    rwa [proj_act] at hs_mem
  · intro h
    change IsOpen (proj ⁻¹' s)
    rw [Metric.isOpen_iff]
    intro p hp
    obtain ⟨ε, hε_pos, hε⟩ := h (proj p) hp
    let C : ℝ := Real.exp ((|p 2| + 1) * mu)
    have hC_pos : 0 < C := Real.exp_pos _
    let δ : ℝ := min 1 (ε / (2 * C))
    have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
    refine ⟨δ, hδ_pos, fun q hq => ?_⟩
    have hq_norm : ‖q - p‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hq
    have hq2 : |q 2| ≤ |p 2| + 1 := by
      have h1 : |q 2 - p 2| ≤ ‖q - p‖ := abs_coord_le_norm (q - p) 2
      have h2 := abs_sub_abs_le_abs_sub (q 2) (p 2)
      have hδ1 : δ ≤ 1 := min_le_left _ _
      linarith
    have hmax : max |p 2| |q 2| ≤ |p 2| + 1 := max_le (by linarith) hq2
    have hdist_lt : solDist.dist (proj p) (proj q) < ε := by
      calc solDist.dist (proj p) (proj q)
          ≤ (lineSeg p q).length solRiem := riemannianDistVal_le_lineSeg p q
        _ ≤ Real.exp (max |p 2| |q 2| * mu) * ‖q - p‖ := lineSeg_length_le_exp p q
        _ ≤ C * ‖q - p‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hmax mu_pos.le)
        _ < C * δ := mul_lt_mul_of_pos_left hq_norm hC_pos
        _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
        _ = ε / 2 := by field_simp
        _ < ε := by linarith
    exact hε (proj q) hdist_lt

/-- Endow `Sol3` with the `MetricSpace` (hence `UniformSpace`) induced by `solDist`,
definitionally sharing the quotient manifold topology! -/
noncomputable abbrev solMetricSpace : MetricSpace Sol3 :=
  MetricSpace.ofDistTopology solDist.dist
    solDist.dist_self solDist.dist_comm solDist.dist_triangle
    solDist_isRiem.2 (fun _ _ h => solDist.eq_of_dist_eq_zero h)

/-! ## Section 6: Entropy Upper Bound, `logLip` Lower Bound, and Final Contradiction -/

/-- Upper bound on `solDist (Φ₁^k (proj p)) (Φ₁^k (proj q))` when `p, q` have `p 2, q 2 ∈ [0, 1]`
and `k < m`! -/
lemma solDist_iterate_le {p q : E3} {k m : ℕ} (hkm : k < m)
    (hp2 : p 2 ∈ Set.Icc (0 : ℝ) 1) (hq2 : q 2 ∈ Set.Icc (0 : ℝ) 1) :
    solDist.dist ((solPhi 1)^[k] (proj p)) ((solPhi 1)^[k] (proj q)) ≤
      Real.sqrt (Real.exp (2 * mu * (m : ℝ)) * (q 0 - p 0) ^ 2 +
        (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2) := by
  rw [solPhi_iterate_one, solPhi_iterate_one]
  let pk := solPhiLift (k : ℝ) p
  let qk := solPhiLift (k : ℝ) q
  have hdiff : qk - pk = q - p := by
    apply E3_ext <;> simp [pk, qk, solPhiLift]
  calc solDist.dist (proj pk) (proj qk)
      ≤ (lineSeg pk qk).length solRiem := riemannianDistVal_le_lineSeg pk qk
    _ = ∫ t in (0 : ℝ)..1, solNormAt (pk + t • (qk - pk)) (qk - pk) := lineSeg_length pk qk
    _ ≤ ∫ _ in (0 : ℝ)..1, Real.sqrt (Real.exp (2 * mu * (m : ℝ)) * (q 0 - p 0) ^ 2 +
          (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2) := by
        have hcont : ContinuousOn (fun t : ℝ => solNormAt (pk + t • (qk - pk)) (qk - pk)) (Set.Icc 0 1) := by
          have hlin : Continuous (fun t : ℝ => (pk + t • (qk - pk)) 2) :=
            (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous.comp
              (continuous_const.add (continuous_id.smul continuous_const))
          unfold solNormAt
          simp only [solInnerAt_apply]
          exact (Real.continuous_sqrt.comp (
            ((Real.continuous_exp.comp (continuous_const.mul hlin)).mul continuous_const).mul continuous_const
            |>.add (((Real.continuous_exp.comp (continuous_const.mul hlin)).mul continuous_const).mul continuous_const)
            |>.add continuous_const)).continuousOn
        apply intervalIntegral.integral_mono_on (by norm_num)
          (hcont.intervalIntegrable_of_Icc (by norm_num)) intervalIntegrable_const
        intro t ht
        unfold solNormAt
        apply Real.sqrt_le_sqrt
        rw [hdiff, solInnerAt_apply]
        have hcoord : (pk + t • (q - p)) 2 = (1 - t) * p 2 + t * q 2 + (k : ℝ) := by
          simp only [pk, solPhiLift, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
            mkE3_two, smul_eq_mul]; ring
        have hnonneg : 0 ≤ (pk + t • (q - p)) 2 := by
          rw [hcoord]; nlinarith [hp2.1, hq2.1, ht.1, ht.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        have hle_m : (pk + t • (q - p)) 2 ≤ (m : ℝ) := by
          rw [hcoord]
          have hkmR : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm
          nlinarith [hp2.2, hq2.2, ht.1, ht.2]
        have he1 : Real.exp (2 * mu * (pk + t • (q - p)) 2) ≤ Real.exp (2 * mu * (m : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith [mu_pos])
        have he2 : Real.exp (-2 * mu * (pk + t • (q - p)) 2) ≤ 1 := by
          rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [mu_pos])
        simp only [PiLp.sub_apply]
        nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1), sq_nonneg (q 2 - p 2)]
    _ = Real.sqrt (Real.exp (2 * mu * (m : ℝ)) * (q 0 - p 0) ^ 2 +
          (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2) := by simp

/-- Upper bound on topological entropy: `h_top(Φ₁) ≤ μ = log λ`. -/
lemma coverEntropy_solPhi_le :
    letI : MetricSpace Sol3 := solMetricSpace
    Dynamics.coverEntropy (solPhi 1) Set.univ ≤ (mu : EReal) := by
  classical
  let : MetricSpace Sol3 := solMetricSpace
  unfold Dynamics.coverEntropy
  rw [iSup₂_le_iff]
  intro U hU
  rw [Metric.mem_uniformity_dist] at hU
  rcases hU with ⟨ε, hε_pos, hε⟩
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := by positivity
  let Ny : ℕ := Nat.ceil (8 / δ) + 1
  let Nz : ℕ := Nat.ceil (2 / δ) + 1
  have hNy_pos : (0 : ℝ) < (Ny : ℝ) := by positivity
  have hNz_pos : (0 : ℝ) < (Nz : ℝ) := by positivity
  have hNy_ge : 8 / δ ≤ (Ny : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
  have hNz_ge : 2 / δ ≤ (Nz : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
  have hcover : ∀ m : ℕ, ∃ s : Finset Sol3,
      Dynamics.IsDynCoverOf (solPhi 1) Set.univ U m s ∧
      s.card ≤ (Nat.ceil (8 * lam ^ m / δ) + 1) * Ny * Nz := by
    intro m
    let Nx : ℕ := Nat.ceil (8 * lam ^ m / δ) + 1
    have hNx_pos : (0 : ℝ) < (Nx : ℝ) := by positivity
    have hNx_ge : 8 * lam ^ m / δ ≤ (Nx : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
    let gx : Fin Nx → ℝ := fun i => -2 + 4 * (((i : ℕ) : ℝ) + 1 / 2) / (Nx : ℝ)
    let gy : Fin Ny → ℝ := fun j => -2 + 4 * (((j : ℕ) : ℝ) + 1 / 2) / (Ny : ℝ)
    let gz : Fin Nz → ℝ := fun l => (((l : ℕ) : ℝ) + 1 / 2) / (Nz : ℝ)
    let gridPt : Fin Nx × Fin Ny × Fin Nz → Sol3 := fun t => proj (mkE3 (gx t.1) (gy t.2.1) (gz t.2.2))
    let s : Finset Sol3 := Finset.univ.image gridPt
    refine ⟨s, ?_, ?_⟩
    · intro x _
      obtain ⟨u, hu, hux⟩ := fundMap_surj_Sol3 x
      obtain ⟨hx0, hx1, hx2_lo, hx2_hi⟩ := fundMap_coord_bounds hu
      let p : E3 := fundMap u
      let ix_nat : ℕ := min (Nx - 1) (Nat.floor ((p 0 + 2) / 4 * (Nx : ℝ)))
      let iy_nat : ℕ := min (Ny - 1) (Nat.floor ((p 1 + 2) / 4 * (Ny : ℝ)))
      let iz_nat : ℕ := min (Nz - 1) (Nat.floor (p 2 * (Nz : ℝ)))
      have hix_lt : ix_nat < Nx := Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (by omega) one_pos)
      have hiy_lt : iy_nat < Ny := Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (by omega) one_pos)
      have hiz_lt : iz_nat < Nz := Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (by omega) one_pos)
      let ix : Fin Nx := ⟨ix_nat, hix_lt⟩
      let iy : Fin Ny := ⟨iy_nat, hiy_lt⟩
      let iz : Fin Nz := ⟨iz_nat, hiz_lt⟩
      let q : E3 := mkE3 (gx ix) (gy iy) (gz iz)
      have hmem_s : proj q ∈ (s : Set Sol3) := by
        simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
        exact ⟨(ix, iy, iz), rfl⟩
      refine ⟨proj q, hmem_s, ?_⟩
      have hcell : ∀ (M : ℕ) (hM : 0 < M) (v : ℝ), 0 ≤ v → v ≤ 1 →
          |v - (((min (M - 1) (Nat.floor (v * (M : ℝ))) : ℕ) : ℝ) + 1 / 2) / (M : ℝ)| ≤
            1 / (2 * (M : ℝ)) := by
        intro M hM v hv0 hv1
        have hMp : (0 : ℝ) < (M : ℝ) := by positivity
        by_cases hlt : Nat.floor (v * (M : ℝ)) < M
        · have hmin : min (M - 1) (Nat.floor (v * (M : ℝ))) = Nat.floor (v * (M : ℝ)) :=
            min_eq_right (by omega)
          rw [hmin]
          have hfl1 : (Nat.floor (v * (M : ℝ)) : ℝ) ≤ v * (M : ℝ) :=
            Nat.floor_le (mul_nonneg hv0 hMp.le)
          have hfl2 : v * (M : ℝ) < (Nat.floor (v * (M : ℝ)) : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          rw [abs_le]
          have h2M : (0 : ℝ) < 2 * (M : ℝ) := by positivity
          have hmul_eq : (v - ((Nat.floor (v * (M : ℝ)) : ℝ) + 1 / 2) / (M : ℝ)) * (2 * (M : ℝ)) =
              2 * (v * (M : ℝ)) - 2 * (Nat.floor (v * (M : ℝ)) : ℝ) - 1 := by
            field_simp; ring
          have h12 : (1 / (2 * (M : ℝ))) * (2 * (M : ℝ)) = 1 := by field_simp
          constructor
          · rw [← mul_le_mul_iff_of_pos_right h2M, neg_mul, h12, hmul_eq]; linarith
          · rw [← mul_le_mul_iff_of_pos_right h2M, h12, hmul_eq]; linarith
        · have hge : M ≤ Nat.floor (v * (M : ℝ)) := not_lt.mp hlt
          have hmin : min (M - 1) (Nat.floor (v * (M : ℝ))) = M - 1 := min_eq_left (by omega)
          rw [hmin]
          have hv_eq : v = 1 := by
            have hfl1 : (M : ℝ) ≤ v * (M : ℝ) := by
              have : (M : ℝ) ≤ (Nat.floor (v * (M : ℝ)) : ℝ) := by exact_mod_cast hge
              exact le_trans this (Nat.floor_le (mul_nonneg hv0 hMp.le))
            nlinarith
          rw [hv_eq]
          have hMsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hMsub]
          have hsimp : (1 : ℝ) - (((M : ℝ) - 1) + 1 / 2) / (M : ℝ) = 1 / (2 * (M : ℝ)) := by
            field_simp; ring
          rw [hsimp, abs_of_nonneg (by positivity)]
      have hdx : |p 0 - q 0| ≤ 2 / (Nx : ℝ) := by
        have hv0 : 0 ≤ (p 0 + 2) / 4 := by linarith [(abs_le.mp hx0).1]
        have hv1 : (p 0 + 2) / 4 ≤ 1 := by linarith [(abs_le.mp hx0).2]
        have hc := hcell Nx (by omega) ((p 0 + 2) / 4) hv0 hv1
        have hEq : p 0 - q 0 = 4 * ((p 0 + 2) / 4 - ((ix_nat : ℝ) + 1 / 2) / (Nx : ℝ)) := by
          simp only [q, mkE3_zero, gx, ix]; ring
        rw [hEq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        have h4 : 4 * (1 / (2 * (Nx : ℝ))) = 2 / (Nx : ℝ) := by ring
        linarith
      have hdy : |p 1 - q 1| ≤ 2 / (Ny : ℝ) := by
        have hv0 : 0 ≤ (p 1 + 2) / 4 := by linarith [(abs_le.mp hx1).1]
        have hv1 : (p 1 + 2) / 4 ≤ 1 := by linarith [(abs_le.mp hx1).2]
        have hc := hcell Ny (by omega) ((p 1 + 2) / 4) hv0 hv1
        have hEq : p 1 - q 1 = 4 * ((p 1 + 2) / 4 - ((iy_nat : ℝ) + 1 / 2) / (Ny : ℝ)) := by
          simp only [q, mkE3_one, gy, iy]; ring
        rw [hEq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        have h4 : 4 * (1 / (2 * (Ny : ℝ))) = 2 / (Ny : ℝ) := by ring
        linarith
      have hdz : |p 2 - q 2| ≤ 1 / (2 * (Nz : ℝ)) := by
        simpa only [q, mkE3_two, gz, iz] using hcell Nz (by omega) (p 2) hx2_lo hx2_hi
      have hq2_mem : q 2 ∈ Set.Icc (0 : ℝ) 1 := by
        simp only [q, mkE3_two, gz, iz, Set.mem_Icc]
        refine ⟨by positivity, (div_le_one hNz_pos).mpr ?_⟩
        have hlt : (iz_nat : ℝ) + 1 ≤ (Nz : ℝ) := by exact_mod_cast hiz_lt
        linarith
      have hdx_bound : lam ^ m * |p 0 - q 0| ≤ δ / 4 := by
        have h1 : 2 / (Nx : ℝ) ≤ δ / (4 * lam ^ m) := by
          have hlam_pos : 0 < lam ^ m := pow_pos lam_pos m
          rw [div_le_div_iff₀ hNx_pos (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left hNx_ge hδ_pos.le
          have hEq : δ * (8 * lam ^ m / δ) = 8 * lam ^ m := by field_simp
          nlinarith
        calc lam ^ m * |p 0 - q 0|
            ≤ lam ^ m * (2 / (Nx : ℝ)) := mul_le_mul_of_nonneg_left hdx (pow_nonneg lam_pos.le m)
          _ ≤ lam ^ m * (δ / (4 * lam ^ m)) := mul_le_mul_of_nonneg_left h1 (pow_nonneg lam_pos.le m)
          _ = δ / 4 := by have : lam ^ m ≠ 0 := (pow_pos lam_pos m).ne'; field_simp
      have hdy_bound : |p 1 - q 1| ≤ δ / 4 := by
        have h1 : 2 / (Ny : ℝ) ≤ δ / 4 := by
          rw [div_le_div_iff₀ hNy_pos (by norm_num)]
          have hmul := mul_le_mul_of_nonneg_left hNy_ge hδ_pos.le
          have hEq : δ * (8 / δ) = 8 := by field_simp
          nlinarith
        linarith
      have hdz_bound : |p 2 - q 2| ≤ δ / 4 := by
        have h1 : 1 / (2 * (Nz : ℝ)) ≤ δ / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hmul := mul_le_mul_of_nonneg_left hNz_ge hδ_pos.le
          have hEq : δ * (2 / δ) = 2 := by field_simp
          nlinarith
        linarith
      simp only [Dynamics.dynEntourage, Set.mem_preimage, Set.mem_iInter]
      intro k hk
      rw [Prod.map_iterate]
      change ((solPhi 1)^[k] x, (solPhi 1)^[k] (proj q)) ∈ U
      rw [← hux]
      apply hε
      change solDist.dist ((solPhi 1)^[k] (proj p)) ((solPhi 1)^[k] (proj q)) < ε
      rw [solDist.dist_comm]
      have hdist_le := solDist_iterate_le (p := q) (q := p) hk hq2_mem ⟨hx2_lo, hx2_hi⟩
      have hexp_lam : Real.exp (2 * mu * (m : ℝ)) = (lam ^ m) ^ 2 := by
        rw [← exp_mu, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1; ring
      have hsq_sum : Real.exp (2 * mu * (m : ℝ)) * (p 0 - q 0) ^ 2 +
          (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 ≤ (δ) ^ 2 := by
        rw [hexp_lam]
        have t1 : (lam ^ m) ^ 2 * (p 0 - q 0) ^ 2 ≤ (δ / 4) ^ 2 := by
          have : (lam ^ m * |p 0 - q 0|) ^ 2 ≤ (δ / 4) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (pow_nonneg lam_pos.le m) (abs_nonneg _)) hdx_bound 2
          rwa [mul_pow, sq_abs] at this
        have t2 : (p 1 - q 1) ^ 2 ≤ (δ / 4) ^ 2 := by
          have : |p 1 - q 1| ^ 2 ≤ (δ / 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdy_bound 2
          rwa [sq_abs] at this
        have t3 : (p 2 - q 2) ^ 2 ≤ (δ / 4) ^ 2 := by
          have : |p 2 - q 2| ^ 2 ≤ (δ / 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdz_bound 2
          rwa [sq_abs] at this
        nlinarith [sq_nonneg δ]
      have hsqrt_le : Real.sqrt (Real.exp (2 * mu * (m : ℝ)) * (p 0 - q 0) ^ 2 +
          (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2) ≤ δ := by
        rw [← Real.sqrt_sq hδ_pos.le]
        exact Real.sqrt_le_sqrt hsq_sum
      have hδ_lt_ε : δ < ε := by dsimp [δ]; linarith
      linarith
    · calc s.card ≤ (Finset.univ : Finset (Fin Nx × Fin Ny × Fin Nz)).card := Finset.card_image_le
        _ = Nx * (Ny * Nz) := by simp [Fintype.card_prod]
        _ = Nx * Ny * Nz := by ring
  unfold Dynamics.coverEntropyEntourage
  let Cconst : ENNReal := ENNReal.ofReal ((8 / δ + 2) * (Ny : ℝ) * (Nz : ℝ))
  have hC_ne_top : Cconst ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle_ev : ∀ᶠ m : ℕ in Filter.atTop,
      ((Dynamics.coverMincard (solPhi 1) Set.univ U m : ENat) : ENNReal) ≤
        Cconst * (ENNReal.ofReal lam) ^ m := by
    apply Filter.Eventually.of_forall
    intro m
    obtain ⟨s, hs_cov, hs_card⟩ := hcover m
    have hmin : Dynamics.coverMincard (solPhi 1) Set.univ U m ≤ s.card :=
      hs_cov.coverMincard_le_card
    have h1 : ((Dynamics.coverMincard (solPhi 1) Set.univ U m : ENat) : ENNReal) ≤ (s.card : ENNReal) := by
      exact_mod_cast hmin
    have hlam_ge1 : (1 : ℝ) ≤ lam ^ m := one_le_pow₀ lam_gt_one.le
    have hcard_R : (s.card : ℝ) ≤ ((8 / δ + 2) * (Ny : ℝ) * (Nz : ℝ)) * lam ^ m := by
      have h2 : (s.card : ℝ) ≤ ((Nat.ceil (8 * lam ^ m / δ) : ℝ) + 1) * (Ny : ℝ) * (Nz : ℝ) := by
        exact_mod_cast hs_card
      have hceil : (Nat.ceil (8 * lam ^ m / δ) : ℝ) < 8 * lam ^ m / δ + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hstep : ((Nat.ceil (8 * lam ^ m / δ) : ℝ) + 1) ≤ (8 / δ + 2) * lam ^ m := by
        have hEq : 8 * lam ^ m / δ = (8 / δ) * lam ^ m := by ring
        nlinarith
      have hNyNz : 0 ≤ (Ny : ℝ) * (Nz : ℝ) := by positivity
      calc (s.card : ℝ) ≤ ((Nat.ceil (8 * lam ^ m / δ) : ℝ) + 1) * ((Ny : ℝ) * (Nz : ℝ)) := by linarith
        _ ≤ ((8 / δ + 2) * lam ^ m) * ((Ny : ℝ) * (Nz : ℝ)) := mul_le_mul_of_nonneg_right hstep hNyNz
        _ = ((8 / δ + 2) * (Ny : ℝ) * (Nz : ℝ)) * lam ^ m := by ring
    calc ((Dynamics.coverMincard (solPhi 1) Set.univ U m : ENat) : ENNReal)
        ≤ (s.card : ENNReal) := h1
      _ = ENNReal.ofReal (s.card : ℝ) := by rw [ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (((8 / δ + 2) * (Ny : ℝ) * (Nz : ℝ)) * lam ^ m) :=
          ENNReal.ofReal_le_ofReal hcard_R
      _ = Cconst * (ENNReal.ofReal lam) ^ m := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow lam_pos.le]
  calc ExpGrowth.expGrowthSup (fun m => ((Dynamics.coverMincard (solPhi 1) Set.univ U m : ENat) : ENNReal))
      ≤ ExpGrowth.expGrowthSup (fun m => (ENNReal.ofReal lam) ^ m) :=
        ExpGrowth.expGrowthSup_le_of_eventually_le hC_ne_top hle_ev
    _ = (ENNReal.ofReal lam).log := ExpGrowth.expGrowthSup_pow
    _ = (mu : EReal) := by
        rw [ENNReal.log_ofReal_of_pos lam_pos]; rfl

/-- Unstable segment distance upper bound: `d₀([0], [Δ, 0, 0]) ≤ Δ` for `Δ ≥ 0`. -/
lemma solDist_origin_unstable_le {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    solDist.dist (proj 0) (proj (mkE3 Δ 0 0)) ≤ Δ := by
  calc solDist.dist (proj 0) (proj (mkE3 Δ 0 0))
      ≤ (lineSeg 0 (mkE3 Δ 0 0)).length solRiem := riemannianDistVal_le_lineSeg 0 (mkE3 Δ 0 0)
    _ ≤ Real.exp (max |(0 : E3) 2| |(mkE3 Δ 0 0) 2| * mu) * ‖mkE3 Δ 0 0 - 0‖ :=
        lineSeg_length_le_exp 0 (mkE3 Δ 0 0)
    _ = Δ := by
        have h02 : (0 : E3) 2 = 0 := rfl
        rw [h02, mkE3_two, abs_zero, max_self, zero_mul, Real.exp_zero, one_mul, sub_zero]
        have hsq : ‖mkE3 Δ 0 0‖ ^ 2 = Δ ^ 2 := by
          rw [norm_E3_sq]; simp
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hΔ]

/-- Unstable segment distance lower bound at `δ₀ = 1/20`: `e^{-μ/4} * (1/20) ≤ d₀([0], [1/20, 0, 0])`. -/
lemma solDist_origin_unstable_ge :
    Real.exp (-(1 / 4 : ℝ) * mu) * (1 / 20) ≤ solDist.dist (proj 0) (proj (mkE3 (1 / 20) 0 0)) := by
  let q : E3 := mkE3 (1 / 20) 0 0
  have h02 : |(0 : E3) 2| = 0 := by simp
  apply riemannianDistVal_lower_bound 0 q
  · have h1 : Real.exp (-(1 / 4 : ℝ) * mu) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mu_pos])
    nlinarith [Real.exp_pos (-(1 / 4 : ℝ) * mu)]
  · intro g
    rw [h02, zero_add, sub_zero]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    by_cases hk : g.k = 0
    · by_cases hm : g.m1 = 0 ∧ g.m2 = 0
      · have hg1 : g = Gamma.one := Gamma.ext hm.1 hm.2 hk
        rw [hg1, act_one]
        have hsq : ‖q‖ ^ 2 = (1 / 20 : ℝ) ^ 2 := by rw [norm_E3_sq]; simp [q]
        have hq_norm : ‖q‖ = 1 / 20 := by
          rw [← Real.sqrt_sq (norm_nonneg q), hsq, Real.sqrt_sq (by norm_num)]
        linarith
      · have hge1 : (1 : ℝ) ≤ Real.sqrt ((g.m1 : ℝ) ^ 2 + (g.m2 : ℝ) ^ 2) := by
          have h1 : (1 : ℝ) ≤ (g.m1 : ℝ) ^ 2 + (g.m2 : ℝ) ^ 2 := by
            by_cases hm1 : g.m1 = 0
            · have hm2 : g.m2 ≠ 0 := fun h => hm ⟨hm1, h⟩
              have habs : (1 : ℤ) ≤ |g.m2| := Int.one_le_abs hm2
              have : (1 : ℤ) ≤ g.m2 ^ 2 := by nlinarith [sq_abs g.m2]
              have hR : (1 : ℝ) ≤ (g.m2 : ℝ) ^ 2 := by exact_mod_cast this
              nlinarith [sq_nonneg (g.m1 : ℝ)]
            · have habs : (1 : ℤ) ≤ |g.m1| := Int.one_le_abs hm1
              have : (1 : ℤ) ≤ g.m1 ^ 2 := by nlinarith [sq_abs g.m1]
              have hR : (1 : ℝ) ≤ (g.m1 : ℝ) ^ 2 := by exact_mod_cast this
              nlinarith [sq_nonneg (g.m2 : ℝ)]
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
        have hdiff : act g q = q + mkE3 (alphaC g.m1 g.m2) (betaC g.m1 g.m2) 0 := by
          ext i; fin_cases i <;> simp [q, hk]
        have hnorm_m : ‖mkE3 (alphaC g.m1 g.m2) (betaC g.m1 g.m2) 0‖ =
            Real.sqrt ((g.m1 : ℝ) ^ 2 + (g.m2 : ℝ) ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg _), norm_E3_sq]
          simp only [mkE3_zero, mkE3_one, mkE3_two, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, add_zero, alphaC_sq_add_betaC_sq]
        have hnorm_q : ‖q‖ = 1 / 20 := by
          have hsq : ‖q‖ ^ 2 = (1 / 20 : ℝ) ^ 2 := by rw [norm_E3_sq]; simp [q]
          rw [← Real.sqrt_sq (norm_nonneg q), hsq, Real.sqrt_sq (by norm_num)]
        have htri : ‖mkE3 (alphaC g.m1 g.m2) (betaC g.m1 g.m2) 0‖ ≤ ‖act g q‖ + ‖q‖ := by
          have : mkE3 (alphaC g.m1 g.m2) (betaC g.m1 g.m2) 0 = act g q - q := by
            rw [hdiff]; abel
          rw [this]; exact norm_sub_le (act g q) q
        linarith
    · have h2 : |(act g q) 2| = |(g.k : ℝ)| := by
        simp [q, act_two_coord]
      have hge1 : (1 : ℝ) ≤ |(g.k : ℝ)| := by
        have : (1 : ℤ) ≤ |g.k| := Int.one_le_abs hk
        exact_mod_cast this
      have hle := abs_coord_le_norm (act g q) 2
      linarith

/-- Lower bound on `logLip d (solPhi 1)` for EVERY metric `d` bi-Lipschitz equivalent to `solDist`! -/
lemma mu_le_logLip_of_equivMetric (d : MetricOn Sol3) (hd : EquivMetric d solDist) :
    (mu : EReal) ≤ logLip d (solPhi 1) := by
  rcases hd with ⟨c₁, c₂, hc₁, hc₂, hbound⟩
  have hdist_nonneg : ∀ x y : Sol3, 0 ≤ d.dist x y := fun x y => by
    have h0 : 0 ≤ solDist.dist x y := by
      have h1 := solDist.dist_triangle x y x
      rw [solDist.dist_self, solDist.dist_comm y x] at h1
      linarith
    exact le_trans (mul_nonneg hc₁.le h0) (hbound x y).1
  cases hL : logLip d (solPhi 1) using EReal.rec with
  | top => exact le_top
  | bot =>
    exfalso
    have hne : proj 0 ≠ proj (mkE3 (1 / 20) 0 0) := by
      intro heq
      have h0 : solDist.dist (proj 0) (proj (mkE3 (1 / 20) 0 0)) = 0 := by
        rw [heq, solDist.dist_self]
      linarith [solDist_origin_unstable_ge, Real.exp_pos (-(1 / 4 : ℝ) * mu)]
    have hge : ((Real.log (d.dist (solPhi 1 (proj 0)) (solPhi 1 (proj (mkE3 (1 / 20) 0 0))) /
        d.dist (proj 0) (proj (mkE3 (1 / 20) 0 0))) : ℝ) : EReal) ≤ logLip d (solPhi 1) :=
      le_iSup_of_le (proj 0) (le_iSup_of_le (proj (mkE3 (1 / 20) 0 0)) (le_iSup_of_le hne le_rfl))
    rw [hL] at hge
    exact (EReal.bot_lt_coe _).not_ge hge
  | coe r =>
    have hlip : ∀ x y : Sol3, d.dist (solPhi 1 x) (solPhi 1 y) ≤ Real.exp r * d.dist x y := by
      intro x y
      by_cases hxy : x = y
      · subst hxy; simp [d.dist_self]
      · have hd_pos : 0 < d.dist x y :=
          lt_of_le_of_ne (hdist_nonneg x y) fun h => hxy (d.eq_of_dist_eq_zero h.symm)
        have hfx_ne : solPhi 1 x ≠ solPhi 1 y := by
          intro hfeq
          have hinv := congrArg (solPhi (-1)) hfeq
          rw [← solPhi_add, ← solPhi_add, neg_add_cancel, solPhi_zero, solPhi_zero] at hinv
          exact hxy hinv
        have hdf_pos : 0 < d.dist (solPhi 1 x) (solPhi 1 y) :=
          lt_of_le_of_ne (hdist_nonneg _ _) fun h => hfx_ne (d.eq_of_dist_eq_zero h.symm)
        have hlog_le : Real.log (d.dist (solPhi 1 x) (solPhi 1 y) / d.dist x y) ≤ r := by
          have h1 : ((Real.log (d.dist (solPhi 1 x) (solPhi 1 y) / d.dist x y) : ℝ) : EReal) ≤
              (r : EReal) := by
            rw [← hL]
            exact le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le hxy le_rfl))
          exact EReal.coe_le_coe_iff.mp h1
        have hexp := Real.exp_le_exp.mpr hlog_le
        rw [Real.exp_log (div_pos hdf_pos hd_pos), div_le_iff₀ hd_pos] at hexp
        exact hexp
    have hlip_iter : ∀ (k : ℕ) (x y : Sol3),
        d.dist ((solPhi 1)^[k] x) ((solPhi 1)^[k] y) ≤ Real.exp ((k : ℝ) * r) * d.dist x y := by
      intro k
      induction k with
      | zero => intro x y; simp
      | succ j ih =>
        intro x y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        calc d.dist (solPhi 1 ((solPhi 1)^[j] x)) (solPhi 1 ((solPhi 1)^[j] y))
            ≤ Real.exp r * d.dist ((solPhi 1)^[j] x) ((solPhi 1)^[j] y) := hlip _ _
          _ ≤ Real.exp r * (Real.exp ((j : ℝ) * r) * d.dist x y) :=
              mul_le_mul_of_nonneg_left (ih x y) (Real.exp_pos _).le
          _ = Real.exp (((j + 1 : ℕ) : ℝ) * r) * d.dist x y := by
              push_cast; rw [add_mul, one_mul, Real.exp_add]; ring
    have hkr : ∀ k : ℕ, 0 < k →
        c₁ * (Real.exp (-(1 / 4 : ℝ) * mu) * (1 / 20)) ≤
          Real.exp ((k : ℝ) * r) * (c₂ * ((1 / 20) * (lam ^ k)⁻¹)) := by
      intro k _
      let yk : Sol3 := proj (mkE3 ((1 / 20) * (lam ^ k)⁻¹) 0 0)
      have hiter_0 : (solPhi 1)^[k] (proj 0) = proj 0 := by
        rw [solPhi_iterate_one]
        have hEq : solPhiLift (k : ℝ) 0 = act ⟨0, 0, -(k : ℤ)⟩ 0 := by
          apply E3_ext <;> simp [solPhiLift, alphaC, betaC]
        rw [hEq, proj_act]
      have hiter_y : (solPhi 1)^[k] yk = proj (mkE3 (1 / 20) 0 0) := by
        rw [solPhi_iterate_one]
        have hEq : act ⟨0, 0, (k : ℤ)⟩ (solPhiLift (k : ℝ) (mkE3 ((1 / 20) * (lam ^ k)⁻¹) 0 0)) =
            mkE3 (1 / 20) 0 0 := by
          apply E3_ext
          · simp only [act_zero_coord, solPhiLift, PiLp.add_apply, mkE3_zero, alphaC,
              Int.cast_zero, mul_zero, add_zero, Int.cast_natCast]
            have hexp : Real.exp ((k : ℝ) * mu) = lam ^ k := by
              rw [Real.exp_nat_mul, exp_mu]
            rw [hexp]
            have hne : lam ^ k ≠ 0 := (pow_pos lam_pos k).ne'
            field_simp
          · simp [solPhiLift, betaC]
          · simp [solPhiLift]
        rw [← hEq, proj_act]
      have h1 : c₁ * (Real.exp (-(1 / 4 : ℝ) * mu) * (1 / 20)) ≤
          d.dist ((solPhi 1)^[k] (proj 0)) ((solPhi 1)^[k] yk) := by
        rw [hiter_0, hiter_y]
        exact le_trans (mul_le_mul_of_nonneg_left solDist_origin_unstable_ge hc₁.le) (hbound _ _).1
      have h2 : d.dist (proj 0) yk ≤ c₂ * ((1 / 20) * (lam ^ k)⁻¹) := by
        have hΔ0 : 0 ≤ (1 / 20 : ℝ) * (lam ^ k)⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.mpr (pow_nonneg lam_pos.le k))
        exact le_trans (hbound _ _).2
          (mul_le_mul_of_nonneg_left (solDist_origin_unstable_le hΔ0) hc₂.le)
      exact le_trans h1 (le_trans (hlip_iter k (proj 0) yk)
        (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le))
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    have hdiff_pos : 0 < mu - r := sub_pos.mpr hlt
    let K_const : ℝ := Real.log (c₂ / (c₁ * Real.exp (-(1 / 4 : ℝ) * mu)))
    obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (K_const / (mu - r)))
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have hk0' : (k : ℝ) = 0 := by exact_mod_cast hk0
      rw [hk0'] at hk
      have : (0 : ℝ) < (0 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
      linarith
    have hstep := hkr k hk_pos
    have hcancel : c₁ * Real.exp (-(1 / 4 : ℝ) * mu) ≤ Real.exp ((k : ℝ) * r) * (c₂ * (lam ^ k)⁻¹) := by
      linarith
    have hlam_exp : (lam ^ k)⁻¹ = Real.exp (-(k : ℝ) * mu) := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, exp_mu]
    rw [hlam_exp] at hcancel
    have hpos_lhs : 0 < c₁ * Real.exp (-(1 / 4 : ℝ) * mu) := mul_pos hc₁ (Real.exp_pos _)
    have hrearr : Real.exp ((k : ℝ) * (mu - r)) ≤ c₂ / (c₁ * Real.exp (-(1 / 4 : ℝ) * mu)) := by
      rw [le_div_iff₀ hpos_lhs]
      have hmul := mul_le_mul_of_nonneg_left hcancel (Real.exp_pos ((k : ℝ) * mu - (k : ℝ) * r)).le
      have hrhs : Real.exp ((k : ℝ) * mu - (k : ℝ) * r) *
          (Real.exp ((k : ℝ) * r) * (c₂ * Real.exp (-(k : ℝ) * mu))) = c₂ := by
        calc Real.exp ((k : ℝ) * mu - (k : ℝ) * r) *
              (Real.exp ((k : ℝ) * r) * (c₂ * Real.exp (-(k : ℝ) * mu)))
            = c₂ * (Real.exp ((k : ℝ) * mu - (k : ℝ) * r) * Real.exp ((k : ℝ) * r) *
                Real.exp (-(k : ℝ) * mu)) := by ring
          _ = c₂ * Real.exp (((k : ℝ) * mu - (k : ℝ) * r) + (k : ℝ) * r + -(k : ℝ) * mu) := by
              rw [← Real.exp_add, ← Real.exp_add]
          _ = c₂ := by
              have : ((k : ℝ) * mu - (k : ℝ) * r) + (k : ℝ) * r + -(k : ℝ) * mu = 0 := by ring
              rw [this, Real.exp_zero, mul_one]
      have hlhs : (k : ℝ) * (mu - r) = (k : ℝ) * mu - (k : ℝ) * r := by ring
      rw [hlhs]; linarith
    have hlog_ineq : (k : ℝ) * (mu - r) ≤ K_const := by
      have h := Real.log_le_log (Real.exp_pos _) hrearr
      rwa [Real.log_exp] at h
    have hk_gt : K_const / (mu - r) < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
    have hmul_gt := (div_lt_iff₀ hdiff_pos).mp hk_gt
    linarith

/-- Main disproof: the `Sol³` suspension flow of Arnold's cat map refutes `OMA.S_mo_365105.main`. -/
theorem disproof_main : ¬ type_of% @OMA.S_mo_365105.main := by
  intro hMain
  let : MetricSpace Sol3 := solMetricSpace
  have hEq := hMain 3 (by norm_num) Sol3 solRiem solDist solDist_isRiem solFlow
  have hLHS : Dynamics.coverEntropy (solFlow.Φ 1) Set.univ ≤ (mu : EReal) :=
    coverEntropy_solPhi_le
  have hRHS : ((3 * mu : ℝ) : EReal) ≤
      ⨅ (d : MetricOn Sol3) (_ : EquivMetric d solDist), (3 : EReal) * logLip d (solFlow.Φ 1) := by
    rw [le_iInf₂_iff]
    intro d hd
    have h1 : (mu : EReal) ≤ logLip d (solPhi 1) := mu_le_logLip_of_equivMetric d hd
    have h3pos : (0 : EReal) ≤ (3 : EReal) := by norm_cast
    have hmul : (3 : EReal) * (mu : EReal) ≤ (3 : EReal) * logLip d (solPhi 1) :=
      mul_le_mul_of_nonneg_left h1 h3pos
    have h3eq : ((3 * mu : ℝ) : EReal) = (3 : EReal) * (mu : EReal) := by
      rw [EReal.coe_mul]; rfl
    rwa [← h3eq] at hmul
  have hle : ((3 * mu : ℝ) : EReal) ≤ (mu : EReal) := le_trans hRHS (hEq ▸ hLHS)
  have hR : 3 * mu ≤ mu := EReal.coe_le_coe_iff.mp hle
  linarith [mu_pos]

end OMA.P_mo_365105

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365105.main) :=
  OMA.P_mo_365105.disproof_main


