import OMAStatements.S_mo_151684
import Mathlib

/-! Baker's theorem (qualitative) below is adapted from jcobosmeta/lean-matveev-theorem,
commit 13b58d99ccf01bd222c1fae1c7aa4c2cfae0b7cd, Apache License 2.0. Changes: inlined into one file and
adapted to Lean v4.33.1 / the Mathlib pinned by lefttosolve.com (updated lemma names and arguments, removed `@[fun_prop]` from `hasFiniteMulSupport_max_one`, and rewrote
the local matrix seminormed additive group instance); some docstrings were corrected to state hypotheses that
the declarations require. Blueprint paths and Matveev file or module names in the comments refer to the
original repository. -/

-- ============================================================================
-- Module: Matveev.Baker.AuxFunction
-- ============================================================================
section Mod_Matveev_Baker_AuxFunction

/-!
# Baker's auxiliary function, on the diagonal

Blueprint `docs/blueprint/baker-ch2.md`, design decision 1. Baker's auxiliary function

`Φ(z₀, z₁, …, z_N) = Σ_j p(j) z₀^{j₀} e^{c_j z₀} ∏_{r} exp(γ_{j,r} ℓ_r z_r)`

(with `c_j = jₙ β₀` and `γ_{j,r} = j_r + jₙ β_r`) is only ever differentiated and evaluated on the
diagonal `z₀ = ⋯ = z_N = z`. We therefore define the diagonal values of its partial derivatives
directly as one-variable functions:

`f_{m₀, m}(z) = Σ_j p(j) · Q_{c_j, j₀, m₀}(z) · ∏_r (γ_{j,r} ℓ_r)^{m_r} · exp(z W_j)`,

where `W_j = c_j + Σ_r γ_{j,r} ℓ_r`, and the polynomial `Q_{c,k,m}` is characterized by
`(d/dz)^m (z^k e^{cz}) = Q_{c,k,m}(z) e^{cz}`. We define it by the recursion
`Q_{m+1} = Q_m' + c Q_m`.

The only calculus fact needed is the **diagonal chain rule** (`hasDerivAt_f`):

`f_{m₀, m}' = f_{m₀+1, m} + Σ_r f_{m₀, m + e_r}`.

Indexing: Baker's `α₁, …, αₙ₋₁` correspond to `r : Fin N` (so `N = n − 1`); an index
`j : Idx N` is `(j₀, (j_r)_r, jₙ)`.
-/

open Polynomial

namespace Matveev.Baker

/-- Index of a term of the auxiliary function: `(j₀, (j_r)_{r < N}, jₙ)`. -/
abbrev Idx (N : ℕ) := ℕ × (Fin N → ℕ) × ℕ

/-- The transcendental data: logarithms `ℓ_r` and the coefficients `β_r`, `β₀` of the assumed
relation `log αₙ = β₀ + Σ_r β_r ℓ_r`. -/
structure Data (N : ℕ) where
  ℓ : Fin N → ℂ
  β : Fin N → ℂ
  β₀ : ℂ

variable {N : ℕ} (D : Data N)

namespace Data

/-- `γ_{j,r} = j_r + jₙ β_r`. -/
def γ (j : Idx N) (r : Fin N) : ℂ := j.2.1 r + j.2.2 * D.β r

/-- `c_j = jₙ β₀`. -/
def c (j : Idx N) : ℂ := j.2.2 * D.β₀

/-- The frequency `W_j = c_j + Σ_r γ_{j,r} ℓ_r` of the `j`-th term on the diagonal. -/
def W (j : Idx N) : ℂ := D.c j + ∑ r, D.γ j r * D.ℓ r

/-- The factor `∏_r (γ_{j,r} ℓ_r)^{m_r}` produced by differentiating in `z₁, …, z_N`. -/
noncomputable def P (j : Idx N) (m : Fin N → ℕ) : ℂ := ∏ r, (D.γ j r * D.ℓ r) ^ m r

end Data

/-- The polynomial `Q_{c,k,m}` with `(d/dz)^m (z^k e^{cz}) = Q_{c,k,m}(z) e^{cz}`. -/
noncomputable def Q {R : Type*} [CommRing R] (c : R) (k : ℕ) : ℕ → R[X]
  | 0 => X ^ k
  | m + 1 => derivative (Q c k m) + C c * Q c k m

namespace Data

/-- The `j`-th term of `f_{m₀, m}`. -/
noncomputable def term (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) : ℂ :=
  (Q (D.c j) j.1 m₀).eval z * D.P j m * Complex.exp (z * D.W j)

/-- `f_{m₀, m}(z) = Σ_{j ∈ S} p(j) · term_j(z)`: the partial derivative
`∂_{z₀}^{m₀} ∏_r ∂_{z_r}^{m_r} Φ` evaluated at `(z, …, z)`. -/
noncomputable def f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ S, p j * D.term j m₀ m z

lemma P_add_single (j : Idx N) (m : Fin N → ℕ) (r : Fin N) :
    D.P j (m + Pi.single r 1) = D.P j m * (D.γ j r * D.ℓ r) := by
  classical
  simp only [P, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single r (fun s _ hs ↦ by simp [hs]) (by simp)]
  simp

lemma sum_term_add_single (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    ∑ r, D.term j m₀ (m + Pi.single r 1) z =
      (Q (D.c j) j.1 m₀).eval z * D.P j m * Complex.exp (z * D.W j) *
        ∑ r, D.γ j r * D.ℓ r := by
  simp only [term, P_add_single]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Derivative of a single term. -/
theorem hasDerivAt_term (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    HasDerivAt (D.term j m₀ m)
      (D.term j (m₀ + 1) m z + ∑ r, D.term j m₀ (m + Pi.single r 1) z) z := by
  have h1 := (Q (D.c j) j.1 m₀).hasDerivAt z
  have h2 : HasDerivAt (fun z ↦ Complex.exp (z * D.W j))
      (Complex.exp (z * D.W j) * (1 * D.W j)) z :=
    ((hasDerivAt_id z).mul_const (D.W j)).cexp
  refine ((h1.mul_const (D.P j m)).mul h2).congr_deriv ?_
  rw [sum_term_add_single]
  simp only [term, Q, eval_add, eval_mul, eval_C, W]
  ring

/-- **The diagonal chain rule**: `f_{m₀, m}' = f_{m₀+1, m} + Σ_r f_{m₀, m + e_r}`. -/
theorem hasDerivAt_f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    HasDerivAt (D.f S p m₀ m)
      (D.f S p (m₀ + 1) m z + ∑ r, D.f S p m₀ (m + Pi.single r 1) z) z := by
  have h := HasDerivAt.fun_sum (u := S) fun j _ ↦ (D.hasDerivAt_term j m₀ m z).const_mul (p j)
  refine h.congr_deriv ?_
  simp only [f, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem differentiable_f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) :
    Differentiable ℂ (D.f S p m₀ m) :=
  fun z ↦ (D.hasDerivAt_f S p m₀ m z).differentiableAt

theorem deriv_f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) :
    deriv (D.f S p m₀ m) =
      fun z ↦ D.f S p (m₀ + 1) m z + ∑ r, D.f S p m₀ (m + Pi.single r 1) z :=
  funext fun z ↦ (D.hasDerivAt_f S p m₀ m z).deriv

lemma sum_add_single (m : Fin N → ℕ) (r : Fin N) :
    ∑ s, (m + Pi.single r 1 : Fin N → ℕ) s = ∑ s, m s + 1 := by
  simp [Finset.sum_add_distrib, Finset.sum_pi_single']

/-- **Iterated chain rule, vanishing form.** If every `f_{m₀', m'}` with total order
`m₀' + Σ m'_r ≤ T` vanishes at `z`, then the `k`-th derivative of `f_{m₀, m}` vanishes at `z`
whenever `k + m₀ + Σ m_r ≤ T`. This is how Baker's Lemma 4 turns vanishing of the partial
derivatives into zeros of high multiplicity of the one-variable functions. -/
theorem iteratedDeriv_f_eq_zero (S : Finset (Idx N)) (p : Idx N → ℂ) {z : ℂ} {T : ℕ}
    (h : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T → D.f S p m₀ m z = 0) :
    ∀ k m₀ (m : Fin N → ℕ), k + (m₀ + ∑ r, m r) ≤ T →
      iteratedDeriv k (D.f S p m₀ m) z = 0 := by
  intro k
  induction k with
  | zero =>
    intro m₀ m hk
    rw [iteratedDeriv_zero]
    exact h m₀ m (by omega)
  | succ k ih =>
    intro m₀ m hk
    have hcd : ∀ m₀' (m' : Fin N → ℕ), ContDiffAt ℂ k (D.f S p m₀' m') z := fun _ _ ↦
      (Differentiable.contDiff (D.differentiable_f S p _ _)).contDiffAt
    have hsumd : ContDiffAt ℂ k (fun z ↦ ∑ r, D.f S p m₀ (m + Pi.single r 1) z) z :=
      (Differentiable.contDiff
        (Differentiable.fun_sum fun r _ ↦ D.differentiable_f S p _ _)).contDiffAt
    rw [iteratedDeriv_succ', D.deriv_f]
    change iteratedDeriv k
      (D.f S p (m₀ + 1) m + fun z ↦ ∑ r, D.f S p m₀ (m + Pi.single r 1) z) z = 0
    rw [iteratedDeriv_add (hcd _ _) hsumd, iteratedDeriv_fun_sum fun r _ ↦ hcd _ _,
      ih (m₀ + 1) m (by omega), zero_add]
    refine Finset.sum_eq_zero fun r _ ↦ ih m₀ _ ?_
    rw [sum_add_single]
    omega

end Data

end Matveev.Baker

end Mod_Matveev_Baker_AuxFunction

-- ============================================================================
-- Module: Matveev.Baker.QFormula
-- ============================================================================
section Mod_Matveev_Baker_QFormula

/-!
# Explicit formula for the polynomials `Q_{c,k,m}`

The polynomial `Q c k m` (defined in `Matveev.Baker.AuxFunction` by `Q_0 = X^k` and
`Q_{m+1} = Q_m' + c Q_m`) satisfies `(d/dz)^m (z^k e^{cz}) = Q_{c,k,m}(z) e^{cz}`. By the
Leibniz rule it is given explicitly by

`Q_{c,k,m}(z) = Σ_{μ=0}^{m} C(m, μ) · k(k-1)⋯(k-μ+1) · c^{m-μ} · z^{k-μ}`.

We prove this (`Q_eq_sum`) by induction on `m`, and deduce the evaluated form `eval_Q`.
Note that when `μ > k` the descending factorial `k.descFactorial μ` vanishes, so the truncated
subtraction in the exponent `k - μ` is harmless.
-/

open Polynomial

namespace Matveev.Baker

variable {R : Type*} [CommRing R]

/-- Explicit formula: `Q_{c,k,m} = Σ_{μ ≤ m} C(m,μ) · k^{(μ)} · c^{m-μ} · X^{k-μ}`, where `k^{(μ)}`
is the descending factorial. -/
theorem Q_eq_sum (c : R) (k m : ℕ) :
    Q c k m = ∑ μ ∈ Finset.range (m + 1),
      C (((m.choose μ * k.descFactorial μ : ℕ) : R) * c ^ (m - μ)) * X ^ (k - μ) := by
  induction m with
  | zero => simp [Q]
  | succ m ih =>
    rw [Q, ih, derivative_sum, Finset.mul_sum]
    simp only [derivative_C_mul_X_pow]
    -- split each shifted term of the target via Pascal's rule
    have h1 : ∀ μ ∈ Finset.range (m + 1),
        C ((((m + 1).choose (μ + 1) * k.descFactorial (μ + 1) : ℕ) : R) * c ^ (m + 1 - (μ + 1)))
            * X ^ (k - (μ + 1)) =
          C ((((m.choose μ * k.descFactorial μ : ℕ) : R) * c ^ (m - μ)) * ((k - μ : ℕ) : R))
            * X ^ (k - μ - 1) +
          C (((m.choose (μ + 1) * k.descFactorial (μ + 1) : ℕ) : R) * c ^ (m - μ))
            * X ^ (k - (μ + 1)) := by
      intro μ _
      rw [show k - μ - 1 = k - (μ + 1) by omega, Nat.choose_succ_succ', Nat.add_sub_add_right,
        ← add_mul, ← C_add]
      congr 2
      rw [Nat.descFactorial_succ]
      push_cast
      ring
    rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_congr rfl h1, Finset.sum_add_distrib,
      add_assoc]
    congr 1
    -- the `c · Q_m` part
    conv_rhs => rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
    conv_lhs => rw [Finset.sum_range_succ']
    simp only [zero_mul, Nat.cast_zero, map_zero, Nat.choose_zero_right,
      Nat.descFactorial_zero, Nat.sub_zero, mul_one, Nat.cast_one, one_mul, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun μ hμ => ?_
      have hμ' : μ < m := Finset.mem_range.mp hμ
      rw [show m - μ = m - (μ + 1) + 1 by omega, pow_succ, ← mul_assoc, ← C_mul]
      congr 2
      ring
    · rw [← mul_assoc, ← C_mul, pow_succ, mul_comm c]

/-- Evaluated form of `Q_eq_sum`. -/
theorem eval_Q (c x : R) (k m : ℕ) : (Q c k m).eval x =
    ∑ μ ∈ Finset.range (m + 1),
      ((m.choose μ * k.descFactorial μ : ℕ) : R) * c ^ (m - μ) * x ^ (k - μ) := by
  simp [Q_eq_sum, eval_finsetSum]

end Matveev.Baker

end Mod_Matveev_Baker_QFormula

-- ============================================================================
-- Module: Matveev.Baker.UpperBound
-- ============================================================================
section Mod_Matveev_Baker_UpperBound

/-!
# Size of Baker's auxiliary function

Blueprint B3a (Baker, Ch. 2, Lemma 3, first assertion), explicit form. On the disc `|z| ≤ R`,

`|f_{m₀, m}(z)| ≤ Σ_{j ∈ S} |p(j)| · Q̄_j(R) · |P_j| · e^{R |W_j|}`,

where `Q̄_j(R) = Σ_{μ ≤ m₀} C(m₀, μ) j₀^{(μ)} |c_j|^{m₀−μ} R^{j₀−μ}` majorizes `|Q_{c_j, j₀, m₀}|`
on that disc (`norm_eval_Q_le`). This supplies the bound `M` in `vanishes_step`.
-/

open Polynomial

namespace Matveev.Baker

/-- `|Q_{c,k,m}(x)| ≤ Σ_{μ ≤ m} C(m,μ) k^{(μ)} |c|^{m−μ} R^{k−μ}` for `|x| ≤ R`. -/
theorem norm_eval_Q_le (c x : ℂ) (k m : ℕ) {R : ℝ} (hx : ‖x‖ ≤ R) :
    ‖(Q c k m).eval x‖ ≤ ∑ μ ∈ Finset.range (m + 1),
      ((m.choose μ * k.descFactorial μ : ℕ) : ℝ) * ‖c‖ ^ (m - μ) * R ^ (k - μ) := by
  rw [eval_Q]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
  gcongr

namespace Data

variable {N : ℕ} (D : Data N) (S : Finset (Idx N)) (p : Idx N → ℂ)

/-- **Baker's Lemma 3, size part, explicit form.** For `|z| ≤ R`,
`|f_{m₀, m}(z)| ≤ Σ_j |p(j)| · Q̄_j(R) · |P_j| · e^{R |W_j|}`. -/
theorem norm_f_le (m₀ : ℕ) (m : Fin N → ℕ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖D.f S p m₀ m z‖ ≤ ∑ j ∈ S, ‖p j‖ *
      (∑ μ ∈ Finset.range (m₀ + 1),
        ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ)) *
      ‖D.P j m‖ * Real.exp (R * ‖D.W j‖) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [term, norm_mul, norm_mul, norm_mul, ← mul_assoc, ← mul_assoc]
  have hexp : ‖Complex.exp (z * D.W j)‖ ≤ Real.exp (R * ‖D.W j‖) :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (by
      rw [norm_mul]; gcongr))
  have hQ := norm_eval_Q_le (D.c j) z j.1 m₀ hz
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hz
  gcongr

end Data

end Matveev.Baker

end Mod_Matveev_Baker_UpperBound

-- ============================================================================
-- Module: Matveev.Baker.SizeBox
-- ============================================================================
section Mod_Matveev_Baker_SizeBox

/-!
# Size of the auxiliary function on Baker's box, exponential form

Blueprint B3a in the form used by Lemma 4. Baker's auxiliary function is a sum over the box
`j ∈ [0, L]^{N+2}` (`box L`). If the data are bounded by `B ≥ 1` (`|β_r|, |β₀|, |ℓ_r| ≤ B`), the
coefficients by `P`, the total order by `T`, and `X` majorizes `L + 1`, `T + 1` and the radius
`R ≥ 1`, then on `|z| ≤ R`

`|f_{m₀, m}(z)| ≤ exp((N + 3 + 2T + L) · log(4B²X) + log P + 2(N+1)B²(L+1)R)`

(`norm_f_box_le_exp`). Only the last term grows like `L R`; for fixed `N` and `B`, the remainder is
`O((1 + T + L) log(2X)) + log P`.
-/

open Real

namespace Matveev.Baker

/-- Baker's box `[0, L]^{N+2}` of indices `(j₀, (j_r)_r, jₙ)`. -/
def box (N L : ℕ) : Finset (Idx N) :=
  Finset.range (L + 1) ×ˢ (Fintype.piFinset fun _ : Fin N ↦ Finset.range (L + 1)) ×ˢ
    Finset.range (L + 1)

lemma mem_box {N L : ℕ} {j : Idx N} :
    j ∈ box N L ↔ j.1 ≤ L ∧ (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L := by
  simp [box]

lemma card_box (N L : ℕ) : (box N L).card = (L + 1) ^ (N + 2) := by
  simp [box, Finset.card_product, Fintype.card_piFinset]
  ring

namespace Data

variable {N : ℕ} (D : Data N) {L : ℕ} {B : ℝ}

section Bounds

variable (hB : 1 ≤ B) (hβ : ∀ r, ‖D.β r‖ ≤ B) (hβ₀ : ‖D.β₀‖ ≤ B) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ B)
  {j : Idx N} (hj : j ∈ box N L)
include hB hj

omit hB in
include hβ₀ in
lemma norm_c_le : ‖D.c j‖ ≤ (L + 1) * B := by
  have h := (mem_box.mp hj).2.2
  rw [c, norm_mul, Complex.norm_natCast]
  gcongr
  · exact_mod_cast h.trans (Nat.le_succ L)

include hβ in
lemma norm_γ_le (r : Fin N) : ‖D.γ j r‖ ≤ 2 * (L + 1) * B := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have h1' : ((j.2.1 r : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast (h1 r).trans (Nat.le_succ L)
  have h2' : ((j.2.2 : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast h2.trans (Nat.le_succ L)
  calc ‖D.γ j r‖ ≤ ‖((j.2.1 r : ℕ) : ℂ)‖ + ‖((j.2.2 : ℕ) : ℂ) * D.β r‖ := norm_add_le _ _
    _ ≤ (L + 1) + (L + 1) * B := by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        gcongr
        exact hβ r
    _ ≤ 2 * (L + 1) * B := by nlinarith

include hβ hℓ in
lemma norm_P_le {T : ℕ} (m : Fin N → ℕ) (hm : ∑ r, m r ≤ T) :
    ‖D.P j m‖ ≤ (2 * (L + 1) * B ^ 2) ^ T := by
  have hbase : 1 ≤ 2 * ((L : ℝ) + 1) * B ^ 2 := by
    have : (1 : ℝ) ≤ B ^ 2 := one_le_pow₀ hB
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  rw [P, norm_prod]
  calc ∏ r, ‖(D.γ j r * D.ℓ r) ^ m r‖ ≤ ∏ r, (2 * (L + 1) * B ^ 2) ^ m r := by
        refine Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) fun r _ ↦ ?_
        rw [norm_pow, norm_mul]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        calc ‖D.γ j r‖ * ‖D.ℓ r‖ ≤ (2 * (L + 1) * B) * B :=
              mul_le_mul (norm_γ_le D hB hβ hj r) (hℓ r) (norm_nonneg _)
                (mul_nonneg (by positivity) (by linarith))
          _ = 2 * (L + 1) * B ^ 2 := by ring
    _ = (2 * (L + 1) * B ^ 2) ^ ∑ r, m r := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := pow_le_pow_right₀ hbase hm

include hβ hβ₀ hℓ in
lemma norm_W_le : ‖D.W j‖ ≤ 2 * (N + 1) * (L + 1) * B ^ 2 := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hc := norm_c_le D hβ₀ hj
  have hsum : ‖∑ r, D.γ j r * D.ℓ r‖ ≤ N * (2 * (L + 1) * B ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r, ‖D.γ j r * D.ℓ r‖ ≤ ∑ _r : Fin N, 2 * (L + 1) * B ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [norm_mul]
          have := norm_γ_le D hB hβ hj r
          calc ‖D.γ j r‖ * ‖D.ℓ r‖ ≤ (2 * (L + 1) * B) * B := by gcongr; exact hℓ r
            _ = 2 * (L + 1) * B ^ 2 := by ring
      _ = N * (2 * (L + 1) * B ^ 2) := by simp
  calc ‖D.W j‖ ≤ ‖D.c j‖ + ‖∑ r, D.γ j r * D.ℓ r‖ := norm_add_le _ _
    _ ≤ (L + 1) * B + N * (2 * (L + 1) * B ^ 2) := add_le_add hc hsum
    _ ≤ 2 * (N + 1) * (L + 1) * B ^ 2 := by
        have h1 : B ≤ 2 * B ^ 2 := by nlinarith
        have h2 : (L + 1) * B ≤ (L + 1) * (2 * B ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        nlinarith

include hβ₀ in
/-- The majorant `Q̄_j(R)` of `|Q_j|` on `|z| ≤ R` is at most `(T+1) (2(L+1)B)^T R^L`. -/
lemma Qbar_le {T m₀ : ℕ} (hm₀ : m₀ ≤ T) {R : ℝ} (hR : 1 ≤ R) :
    ∑ μ ∈ Finset.range (m₀ + 1),
        ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ) ≤
      (T + 1) * (2 * (L + 1) * B) ^ T * R ^ L := by
  have hj1 := (mem_box.mp hj).1
  have hc := norm_c_le D hβ₀ hj
  have hLB : 1 ≤ ((L : ℝ) + 1) * B := one_le_mul_of_one_le_of_one_le (by
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith) hB
  have hterm : ∀ μ ∈ Finset.range (m₀ + 1),
      ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ) ≤
        (2 * (L + 1) * B) ^ T * R ^ L := by
    intro μ hμ
    rw [Finset.mem_range] at hμ
    have hch : ((m₀.choose μ : ℕ) : ℝ) ≤ 2 ^ m₀ := by exact_mod_cast Nat.choose_le_two_pow m₀ μ
    have hdesc : ((j.1.descFactorial μ : ℕ) : ℝ) ≤ ((L + 1) * B) ^ μ := by
      calc ((j.1.descFactorial μ : ℕ) : ℝ) ≤ ((L : ℝ) + 1) ^ μ := by
            exact_mod_cast (Nat.descFactorial_le_pow _ _).trans
              (Nat.pow_le_pow_left (hj1.trans (Nat.le_succ L)) _)
        _ ≤ ((L + 1) * B) ^ μ := by
            gcongr
            exact le_mul_of_one_le_right (by positivity) hB
    have hX : (1 : ℝ) ≤ 2 * ((L + 1) * B) := by linarith
    calc ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ)
        ≤ 2 ^ m₀ * ((L + 1) * B) ^ μ * ((L + 1) * B) ^ (m₀ - μ) * R ^ L := by
          rw [Nat.cast_mul]
          gcongr
          omega
      _ = (2 * ((L + 1) * B)) ^ m₀ * R ^ L := by
          rw [mul_assoc (2 ^ m₀), ← pow_add, Nat.add_sub_cancel' (by omega), ← mul_pow]
      _ ≤ (2 * ((L + 1) * B)) ^ T * R ^ L := by
          gcongr
      _ = (2 * (L + 1) * B) ^ T * R ^ L := by ring
  calc _ ≤ ∑ _μ ∈ Finset.range (m₀ + 1), (2 * (L + 1) * B) ^ T * R ^ L := Finset.sum_le_sum hterm
    _ = ((m₀ : ℝ) + 1) * ((2 * (L + 1) * B) ^ T * R ^ L) := by simp
    _ ≤ ((T : ℝ) + 1) * ((2 * (L + 1) * B) ^ T * R ^ L) := by
        gcongr
    _ = _ := by ring

end Bounds

/-- **Size of `f` on Baker's box.** With data bounded by `B ≥ 1`, coefficients by `P > 0`, total
order `m₀ + Σ m ≤ T`, radius `1 ≤ R` and `X ≥ L + 1, T + 1, R`: for `|z| ≤ R`,
`|f_{m₀, m}(z)| ≤ exp((N + 3 + 2T + L) log(4B²X) + log P + 2(N+1)(L+1)B² R)`. -/
theorem norm_f_box_le_exp {B P X R : ℝ} (hB : 1 ≤ B) (hβ : ∀ r, ‖D.β r‖ ≤ B)
    (hβ₀ : ‖D.β₀‖ ≤ B) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ B) (p : Idx N → ℂ) (hP : 0 < P)
    (hp : ∀ j ∈ box N L, ‖p j‖ ≤ P) {T m₀ : ℕ} {m : Fin N → ℕ} (hm : m₀ + ∑ r, m r ≤ T)
    (hR : 1 ≤ R) (hLX : (L : ℝ) + 1 ≤ X) (hTX : (T : ℝ) + 1 ≤ X) (hRX : R ≤ X) {z : ℂ}
    (hz : ‖z‖ ≤ R) :
    ‖D.f (box N L) p m₀ m z‖ ≤
      exp ((N + 3 + 2 * T + L) * log (4 * B ^ 2 * X) + log P +
        2 * (N + 1) * (L + 1) * B ^ 2 * R) := by
  have hB0 : 0 ≤ B := by linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hX1 : 1 ≤ X := by linarith
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  set E := 4 * B ^ 2 * X with hE
  have hE0 : 0 < E := by positivity
  have hLE : (L : ℝ) + 1 ≤ E := by nlinarith
  have hTE : (T : ℝ) + 1 ≤ E := by nlinarith
  have hRE : R ≤ E := by nlinarith
  have h2E : 2 * ((L : ℝ) + 1) * B ≤ E := by nlinarith
  have h2E' : 2 * ((L : ℝ) + 1) * B ^ 2 ≤ E := by nlinarith
  set Wb := 2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 with hWb
  set Bd := P * ((T + 1) * (2 * (L + 1) * B) ^ T * R ^ L) * (2 * (L + 1) * B ^ 2) ^ T *
    exp (Wb * R) with hBd
  have hterm : ∀ j ∈ box N L, ‖p j‖ * (∑ μ ∈ Finset.range (m₀ + 1),
      ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ)) *
      ‖D.P j m‖ * exp (R * ‖D.W j‖) ≤ Bd := by
    intro j hj
    have h1 := hp j hj
    have h2 := Qbar_le D hB hβ₀ hj (T := T) (m₀ := m₀) (by omega) hR
    have h3 := norm_P_le D hB hβ hℓ hj m (T := T) (by omega)
    have h4 := norm_W_le D hB hβ hβ₀ hℓ hj
    have hQ0 : 0 ≤ ∑ μ ∈ Finset.range (m₀ + 1),
        ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ) :=
      Finset.sum_nonneg fun μ _ ↦ mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
    have hexp : exp (R * ‖D.W j‖) ≤ exp (Wb * R) := by
      rw [exp_le_exp, mul_comm]
      exact mul_le_mul_of_nonneg_right h4 (by linarith)
    rw [hBd]
    gcongr
  calc ‖D.f (box N L) p m₀ m z‖ ≤ _ := D.norm_f_le (box N L) p m₀ m hz
    _ ≤ ∑ _j ∈ box N L, Bd := Finset.sum_le_sum hterm
    _ = ((L : ℝ) + 1) ^ (N + 2) * Bd := by
        rw [Finset.sum_const, card_box, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ E ^ (N + 2) * (P * (E * E ^ T * E ^ L) * E ^ T * exp (Wb * R)) := by
        rw [hBd]
        gcongr
    _ = E ^ (N + 3 + 2 * T + L) * P * exp (Wb * R) := by ring
    _ = _ := by
        have hpow : E ^ (N + 3 + 2 * T + L) = exp (((N + 3 + 2 * T + L : ℕ) : ℝ) * log E) := by
          rw [exp_nat_mul, exp_log hE0]
        rw [exp_add, exp_add, exp_log hP, hpow]
        push_cast
        ring_nf

end Data

end Matveev.Baker

end Mod_Matveev_Baker_SizeBox

-- ============================================================================
-- Module: Matveev.Baker.Values
-- ============================================================================
section Mod_Matveev_Baker_Values

/-!
# Values of Baker's auxiliary function at integers

Blueprint B3b, first half (Baker, Ch. 2, proof of Lemma 3). We put the algebraic data in a
field `K` with an embedding `σ : K →+* ℂ`: numbers `α_r, αₙ, β_r, β₀ ∈ K`, and logarithms
`ℓ_r, ℓₙ` with `exp ℓ_r = σ α_r`, `exp ℓₙ = σ αₙ`, satisfying the assumed linear relation

`ℓₙ = σ β₀ + Σ_r σ β_r · ℓ_r`.

Then, at a natural number `l`, the value of `f_{m₀, m}` (with integer coefficients `p`) splits
as a transcendental factor that does not depend on the term, times an element of `K`:

`f_{m₀, m}(l) = (∏_r ℓ_r^{m_r}) · σ(ξ)`,
`ξ = Σ_j p(j) · Q_{jₙβ₀, j₀, m₀}(l) · ∏_r γ_{j,r}^{m_r} · ∏_r α_r^{l j_r} · αₙ^{l jₙ} ∈ K`.

All the arithmetic of Baker's Lemmas 2 and 3 is about `ξ`.
-/

open Polynomial

namespace Matveev.Baker

lemma Q_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : R) (k : ℕ) :
    ∀ m, (Q c k m).map φ = Q (φ c) k m
  | 0 => by simp [Q]
  | m + 1 => by
    simp only [Q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map,
      Q_map φ c k m]

/-- The algebraic data of Baker's argument in a field `K`. -/
structure AlgData (K : Type*) [Field K] (N : ℕ) where
  α : Fin N → K
  αn : K
  β : Fin N → K
  β₀ : K

variable {K : Type*} [Field K] {N : ℕ} (A : AlgData K N) (σ : K →+* ℂ)

namespace AlgData

/-- The transcendental data obtained from `A` via `σ` and chosen logarithms `ℓ_r`. -/
def toData (ℓ : Fin N → ℂ) : Data N := ⟨ℓ, fun r ↦ σ (A.β r), σ A.β₀⟩

/-- `γ_{j,r} = j_r + jₙ β_r ∈ K`. -/
def γ (j : Idx N) (r : Fin N) : K := j.2.1 r + j.2.2 * A.β r

/-- The algebraic part of the `j`-th term of `f_{m₀, m}` at `l ∈ ℕ`. -/
noncomputable def τ (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) : K :=
  (Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K) * (∏ r, A.γ j r ^ m r) *
    ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2))

/-- The algebraic number `ξ` with `f_{m₀, m}(l) = (∏_r ℓ_r^{m_r}) · σ(ξ)`. -/
noncomputable def ξ (S : Finset (Idx N)) (p : Idx N → ℤ) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) : K :=
  ∑ j ∈ S, (p j : K) * A.τ j m₀ m l

variable {A σ}
variable {ℓ : Fin N → ℂ} {ℓn : ℂ} (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
  (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
include hℓ hℓn hrel

omit hℓ hℓn in
/-- On the diagonal, the frequency of the `j`-th term is `Σ_r j_r ℓ_r + jₙ ℓₙ`. -/
lemma W_eq (j : Idx N) : (A.toData σ ℓ).W j = ∑ r, (j.2.1 r : ℂ) * ℓ r + j.2.2 * ℓn := by
  simp only [Data.W, Data.c, Data.γ, toData, hrel, add_mul, Finset.sum_add_distrib, mul_add,
    Finset.mul_sum]
  have : ∀ r, (j.2.2 : ℂ) * σ (A.β r) * ℓ r = j.2.2 * (σ (A.β r) * ℓ r) := fun r ↦ by ring
  simp only [this]
  ring

/-- `exp(l W_j) = σ(∏_r α_r^{l j_r} · αₙ^{l jₙ})`. -/
lemma exp_natCast_mul_W (j : Idx N) (l : ℕ) :
    Complex.exp ((l : ℂ) * (A.toData σ ℓ).W j) =
      σ ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2)) := by
  rw [W_eq hrel, mul_add, Complex.exp_add, Finset.mul_sum, Complex.exp_sum, map_mul,
    map_prod, map_pow]
  congr 1
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [map_pow, ← hℓ r, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  · rw [← hℓn, ← Complex.exp_nat_mul]
    push_cast
    ring_nf

omit hℓ hℓn hrel in
lemma γ_toData (j : Idx N) (r : Fin N) : (A.toData σ ℓ).γ j r = σ (A.γ j r) := by
  simp [Data.γ, γ, toData]

/-- **Structure of a term at an integer**: `term_j(l) = (∏_r ℓ_r^{m_r}) · σ(τ_j)`. -/
theorem term_natCast (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    (A.toData σ ℓ).term j m₀ m l = (∏ r, ℓ r ^ m r) * σ (A.τ j m₀ m l) := by
  have hc : (A.toData σ ℓ).c j = σ (j.2.2 * A.β₀) := by simp [Data.c, toData]
  have hQ : (Q ((A.toData σ ℓ).c j) j.1 m₀).eval (l : ℂ) =
      σ ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K)) := by
    rw [hc, ← Q_map, ← map_natCast σ l, eval_map_apply]
  have hP : (A.toData σ ℓ).P j m = σ (∏ r, A.γ j r ^ m r) * ∏ r, ℓ r ^ m r := by
    simp only [Data.P, γ_toData, mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
    rfl
  rw [Data.term, hQ, hP, exp_natCast_mul_W hℓ hℓn hrel, τ]
  simp only [map_mul]
  ring

/-- **Structure of `f_{m₀, m}` at an integer**: `f_{m₀, m}(l) = (∏_r ℓ_r^{m_r}) · σ(ξ)`. -/
theorem f_natCast (S : Finset (Idx N)) (p : Idx N → ℤ) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    (A.toData σ ℓ).f S (fun j ↦ (p j : ℂ)) m₀ m l =
      (∏ r, ℓ r ^ m r) * σ (A.ξ S p m₀ m l) := by
  simp only [Data.f, term_natCast hℓ hℓn hrel, ξ, map_sum, map_mul, map_intCast,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- If the logarithms `ℓ_r` are nonzero, `f_{m₀, m}(l) = 0` if and only if `ξ = 0`. -/
theorem f_natCast_eq_zero_iff (hℓ0 : ∀ r, ℓ r ≠ 0) (S : Finset (Idx N)) (p : Idx N → ℤ)
    (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    (A.toData σ ℓ).f S (fun j ↦ (p j : ℂ)) m₀ m l = 0 ↔ A.ξ S p m₀ m l = 0 := by
  rw [f_natCast hℓ hℓn hrel, mul_eq_zero, map_eq_zero]
  exact or_iff_right (Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (hℓ0 r))

end AlgData

end Matveev.Baker

end Mod_Matveev_Baker_Values

-- ============================================================================
-- Module: Matveev.Baker.IntegralTerms
-- ============================================================================
section Mod_Matveev_Baker_IntegralTerms

/-!
# Integral rescaling of the terms of the auxiliary function

Blueprint B2, arithmetic input (Baker, Ch. 2, proof of Lemma 2). Siegel's lemma needs coefficients
that are algebraic integers, but the terms
`τ_j = Q_j(l) · ∏_r γ_{j,r}^{m_r} · ∏_r α_r^{l j_r} · αₙ^{l jₙ}` of `ξ` only lie in `K`.
Let `δ ≥ 1` be a common denominator: `δα_r, δαₙ, δβ_r, δβ₀` are algebraic
integers. Multiplying the whole equation `(l, m₀, m)` by `δ^{m₀ + Σ m + (N+1) l L}`
(`scale`) makes every term with `j ∈ [0, L]^{N+2}` an explicit polynomial, with natural number
coefficients, in `δα_r, δαₙ, δβ_r, δβ₀` (`scale_mul_τ`). Hence (`isIntegral_scale_mul_τ`,
`house_scale_mul_τ_le`) it is an algebraic integer, and if the houses of `δα_r, δαₙ, δβ_r, δβ₀`
and `δ` itself are at most `G ≥ 1`, then

`house(δ^{…} τ_j) ≤ (m₀ + 1) (2(L+1)G)^{m₀} (l+1)^L · (2(L+1)G)^{Σ m} · G^{(N+1) l L}`.
-/

open NumberField Polynomial

namespace Matveev.Baker.AlgData

variable {K : Type*} [Field K] {N : ℕ} (A : AlgData K N)

/-- The common factor `δ^{m₀ + Σ m + (N+1) l L}` of the equation `(l, m₀, m)`. -/
def scale (δ L l m₀ : ℕ) (m : Fin N → ℕ) : ℕ := δ ^ (m₀ + ∑ r, m r + (N + 1) * (l * L))

/-- The rescaled polynomial factor: `δ^{m₀} Q_j(l)`. -/
noncomputable def Qd (δ l m₀ : ℕ) (j : Idx N) : K :=
  ∑ μ ∈ Finset.range (m₀ + 1),
    ((m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ) * δ ^ μ : ℕ) : K) *
      ((δ : K) * A.β₀) ^ (m₀ - μ)

/-- The rescaled `γ`-factor: `δ^{Σ m} ∏_r γ_{j,r}^{m_r}`. -/
noncomputable def Γd (δ : ℕ) (m : Fin N → ℕ) (j : Idx N) : K :=
  ∏ r, (((δ * j.2.1 r : ℕ) : K) + (j.2.2 : K) * ((δ : K) * A.β r)) ^ m r

/-- The rescaled exponential factor: `δ^{(N+1) l L} ∏_r α_r^{l j_r} · αₙ^{l jₙ}`, for `j ∈ box N L`
(outside the box, natural subtraction in `L - j` truncates). -/
noncomputable def Ad (δ L l : ℕ) (j : Idx N) : K :=
  (∏ r, ((δ ^ (l * (L - j.2.1 r)) : ℕ) : K) * ((δ : K) * A.α r) ^ (l * j.2.1 r)) *
    (((δ ^ (l * (L - j.2.2)) : ℕ) : K) * ((δ : K) * A.αn) ^ (l * j.2.2))

lemma pow_mul_pow_eq (δ : ℕ) (x : K) {L j : ℕ} (hj : j ≤ L) (l : ℕ) :
    (δ : K) ^ (l * L) * x ^ (l * j) = ((δ ^ (l * (L - j)) : ℕ) : K) * ((δ : K) * x) ^ (l * j) := by
  rw [mul_pow, ← mul_assoc, Nat.cast_pow, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hj]

lemma pow_mul_eval_Q (δ l m₀ : ℕ) (j : Idx N) :
    (δ : K) ^ m₀ * (Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K) = A.Qd δ l m₀ j := by
  rw [eval_Q, Finset.mul_sum, Qd]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  have hμ' : μ ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ)
  have hδ : (δ : K) ^ m₀ = (δ : K) ^ μ * (δ : K) ^ (m₀ - μ) := by
    rw [← pow_add, Nat.add_sub_cancel' hμ']
  rw [hδ]
  push_cast
  ring

lemma pow_mul_prod_γ (δ : ℕ) (m : Fin N → ℕ) (j : Idx N) :
    (δ : K) ^ (∑ r, m r) * ∏ r, A.γ j r ^ m r = A.Γd δ m j := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, Γd]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [← mul_pow, γ]
  push_cast
  ring

lemma pow_mul_prod_α {δ L : ℕ} (l : ℕ) {j : Idx N} (hj : j ∈ box N L) :
    (δ : K) ^ ((N + 1) * (l * L)) * ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2)) =
      A.Ad δ L l j := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have hsplit : (δ : K) ^ ((N + 1) * (l * L)) =
      (∏ _r : Fin N, (δ : K) ^ (l * L)) * (δ : K) ^ (l * L) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hsplit, Ad, ← pow_mul_pow_eq δ A.αn h2 l]
  rw [show ∀ a b c d : K, a * b * (c * d) = (a * c) * (b * d) from fun _ _ _ _ ↦ by ring,
    ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun r _ ↦ pow_mul_pow_eq δ (A.α r) (h1 r) l

/-- **The rescaled term.** For `j` in the box, `δ^{m₀ + Σ m + (N+1) l L} τ_j = Qd · Γd · Ad`. -/
theorem scale_mul_τ (δ : ℕ) {L : ℕ} (l m₀ : ℕ) (m : Fin N → ℕ) {j : Idx N}
    (hj : j ∈ box N L) :
    (scale δ L l m₀ m : K) * A.τ j m₀ m l = A.Qd δ l m₀ j * A.Γd δ m j * A.Ad δ L l j := by
  rw [← A.pow_mul_eval_Q, ← A.pow_mul_prod_γ, ← A.pow_mul_prod_α l hj, scale, τ, Nat.cast_pow,
    pow_add, pow_add]
  ring

section Integral

variable {δ : ℕ} (hα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (hαn : IsIntegral ℤ ((δ : K) * A.αn))
  (hβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (hβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
include hα hαn hβ hβ₀

/-- The rescaled terms are algebraic integers. -/
theorem isIntegral_scale_mul_τ {L : ℕ} (l m₀ : ℕ) (m : Fin N → ℕ) {j : Idx N}
    (hj : j ∈ box N L) : IsIntegral ℤ ((scale δ L l m₀ m : K) * A.τ j m₀ m l) := by
  rw [A.scale_mul_τ δ l m₀ m hj]
  refine ((IsIntegral.sum _ fun μ _ ↦ (isIntegral_natCast _).mul (hβ₀.pow _)).mul
    (IsIntegral.prod _ fun r _ ↦ ((isIntegral_natCast _).add
      ((isIntegral_natCast _).mul (hβ r))).pow _)).mul ?_
  exact (IsIntegral.prod _ fun r _ ↦ (isIntegral_natCast _).mul ((hα r).pow _)).mul
    ((isIntegral_natCast _).mul (hαn.pow _))

end Integral

section House

variable [NumberField K]

omit [NumberField K] in
lemma natCast_eq_intCast (n : ℕ) : (n : K) = ((n : ℤ) : K) := (Int.cast_natCast n).symm

lemma house_natCast (n : ℕ) : house (n : K) = n := by
  rw [natCast_eq_intCast, house_intCast]
  simp

lemma house_natCast_mul (n : ℕ) (x : K) : house ((n : K) * x) = n * house x := house_nat_mul x n

omit A in
/-- `house(∏_{i ∈ s} f i) ≤ ∏_{i ∈ s} house(f i)` for an indexed product. -/
lemma house_prod_le' {ι : Type*} (s : Finset ι) (f : ι → K) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  simpa [house, map_prod] using Finset.norm_prod_le s (fun i ↦ canonicalEmbedding K (f i))

variable {δ : ℕ} {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
  (hα : ∀ r, house ((δ : K) * A.α r) ≤ G) (hαn : house ((δ : K) * A.αn) ≤ G)
  (hβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (hβ₀ : house ((δ : K) * A.β₀) ≤ G)
  {L : ℕ} {j : Idx N} (hj : j ∈ box N L)
include hG hj

include hδG hβ₀ in
lemma house_Qd_le (l m₀ : ℕ) :
    house (A.Qd δ l m₀ j) ≤ (m₀ + 1) * ((2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L) := by
  obtain ⟨h0, -, h2⟩ := mem_box.mp hj
  have hG0 : 0 ≤ G := by linarith
  refine (house_sum_le_sum_house _ _).trans ?_
  have hterm : ∀ μ ∈ Finset.range (m₀ + 1),
      house (((m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ) * δ ^ μ : ℕ)
        : K) * ((δ : K) * A.β₀) ^ (m₀ - μ)) ≤ (2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L := by
    intro μ hμ
    have hμ' : μ ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ)
    rw [house_natCast_mul]
    refine (mul_le_mul_of_nonneg_left (house_pow_le _ _) (Nat.cast_nonneg _)).trans ?_
    push_cast
    have hL1 : ((j.1 : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast h0.trans (Nat.le_succ L)
    have hL2 : ((j.2.2 : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast h2.trans (Nat.le_succ L)
    have hch : ((m₀.choose μ : ℕ) : ℝ) ≤ 2 ^ m₀ := by exact_mod_cast Nat.choose_le_two_pow m₀ μ
    have hdesc : ((j.1.descFactorial μ : ℕ) : ℝ) ≤ ((L : ℝ) + 1) ^ μ := by
      calc ((j.1.descFactorial μ : ℕ) : ℝ) ≤ ((j.1 : ℕ) : ℝ) ^ μ := by
            exact_mod_cast Nat.descFactorial_le_pow _ _
        _ ≤ _ := by gcongr
    have hl : ((l : ℝ)) ^ (j.1 - μ) ≤ ((l : ℝ) + 1) ^ L := by
      calc ((l : ℝ)) ^ (j.1 - μ) ≤ ((l : ℝ) + 1) ^ (j.1 - μ) := by gcongr; linarith
        _ ≤ ((l : ℝ) + 1) ^ L := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
            (by omega)
    have hh := house_nonneg ((δ : K) * A.β₀)
    have hh' := pow_nonneg hh (m₀ - μ)
    have e1 : ((L : ℝ) + 1) ^ μ * ((L : ℝ) + 1) ^ (m₀ - μ) = ((L : ℝ) + 1) ^ m₀ := by
      rw [← pow_add, Nat.add_sub_cancel' hμ']
    have e2 : G ^ μ * G ^ (m₀ - μ) = G ^ m₀ := by rw [← pow_add, Nat.add_sub_cancel' hμ']
    calc (m₀.choose μ : ℝ) * (j.1.descFactorial μ : ℝ) * (j.2.2 : ℝ) ^ (m₀ - μ) *
          (l : ℝ) ^ (j.1 - μ) * (δ : ℝ) ^ μ * house ((δ : K) * A.β₀) ^ (m₀ - μ)
        ≤ 2 ^ m₀ * ((L : ℝ) + 1) ^ μ * ((L : ℝ) + 1) ^ (m₀ - μ) * ((l : ℝ) + 1) ^ L * G ^ μ *
            G ^ (m₀ - μ) := by
          gcongr
      _ = 2 ^ m₀ * (((L : ℝ) + 1) ^ μ * ((L : ℝ) + 1) ^ (m₀ - μ)) * ((l : ℝ) + 1) ^ L *
            (G ^ μ * G ^ (m₀ - μ)) := by ring
      _ = (2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L := by
          rw [e1, e2, mul_pow, mul_pow]
          ring
  calc ∑ μ ∈ Finset.range (m₀ + 1), house _ ≤
        ∑ _μ ∈ Finset.range (m₀ + 1), (2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L :=
        Finset.sum_le_sum hterm
    _ = _ := by simp

include hδG hβ in
lemma house_Γd_le (m : Fin N → ℕ) :
    house (A.Γd δ m j) ≤ (2 * (L + 1) * G) ^ (∑ r, m r) := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have hG0 : 0 ≤ G := by linarith
  rw [Γd, ← Finset.prod_pow_eq_pow_sum]
  refine (house_prod_le' _ _).trans (Finset.prod_le_prod (fun _ _ ↦ house_nonneg _)
    fun r _ ↦ ?_)
  refine (house_pow_le _ _).trans (pow_le_pow_left₀ (house_nonneg _) ?_ _)
  have hL1 : ((j.2.1 r : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast (h1 r).trans (Nat.le_succ L)
  have hL2 : ((j.2.2 : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast h2.trans (Nat.le_succ L)
  calc house (((δ * j.2.1 r : ℕ) : K) + (j.2.2 : K) * ((δ : K) * A.β r))
      ≤ house ((δ * j.2.1 r : ℕ) : K) + house ((j.2.2 : K) * ((δ : K) * A.β r)) :=
        house_add_le _ _
    _ = (δ : ℝ) * j.2.1 r + j.2.2 * house ((δ : K) * A.β r) := by
        rw [house_natCast, house_natCast_mul]; push_cast; ring
    _ ≤ G * (L + 1) + (L + 1) * G := by
        have hb := hβ r
        have hh := house_nonneg ((δ : K) * A.β r)
        gcongr
    _ = 2 * (L + 1) * G := by ring

include hδG hα hαn in
lemma house_Ad_le (l : ℕ) : house (A.Ad δ L l j) ≤ G ^ ((N + 1) * (l * L)) := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have hG0 : 0 ≤ G := by linarith
  have hfac : ∀ (x : K) (e : ℕ), e ≤ L → house ((δ : K) * x) ≤ G →
      house (((δ ^ (l * (L - e)) : ℕ) : K) * ((δ : K) * x) ^ (l * e)) ≤ G ^ (l * L) := by
    intro x e he hx
    rw [house_natCast_mul]
    refine (mul_le_mul_of_nonneg_left (house_pow_le _ _) (Nat.cast_nonneg _)).trans ?_
    push_cast
    have hh := house_nonneg ((δ : K) * x)
    have hh' := pow_nonneg hh (l * e)
    calc (δ : ℝ) ^ (l * (L - e)) * house ((δ : K) * x) ^ (l * e)
        ≤ G ^ (l * (L - e)) * G ^ (l * e) := by
          gcongr
      _ = G ^ (l * L) := by rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel he]
  rw [Ad]
  refine (house_mul_le _ _).trans ?_
  calc house (∏ r, ((δ ^ (l * (L - j.2.1 r)) : ℕ) : K) * ((δ : K) * A.α r) ^ (l * j.2.1 r)) *
        house (((δ ^ (l * (L - j.2.2)) : ℕ) : K) * ((δ : K) * A.αn) ^ (l * j.2.2))
      ≤ (∏ _r : Fin N, G ^ (l * L)) * G ^ (l * L) := by
        refine mul_le_mul ((house_prod_le' _ _).trans (Finset.prod_le_prod
          (fun _ _ ↦ house_nonneg _) fun r _ ↦ hfac _ _ (h1 r) (hα r))) (hfac _ _ h2 hαn)
          (house_nonneg _) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hG0 _)
    _ = G ^ ((N + 1) * (l * L)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add]
        congr 1
        ring

include hδG hα hαn hβ hβ₀ in
/-- **House of the rescaled terms.** -/
theorem house_scale_mul_τ_le (l m₀ : ℕ) (m : Fin N → ℕ) :
    house ((scale δ L l m₀ m : K) * A.τ j m₀ m l) ≤
      (m₀ + 1) * ((2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L) * (2 * (L + 1) * G) ^ (∑ r, m r) *
        G ^ ((N + 1) * (l * L)) := by
  rw [A.scale_mul_τ δ l m₀ m hj]
  refine (house_mul_le _ _).trans ?_
  refine mul_le_mul ((house_mul_le _ _).trans ?_) (A.house_Ad_le hG hδG hα hαn hj l)
    (house_nonneg _) (by positivity)
  exact mul_le_mul (A.house_Qd_le hG hδG hβ₀ hj l m₀) (A.house_Γd_le hG hδG hβ hj m)
    (house_nonneg _) (by positivity)

end House

end Matveev.Baker.AlgData

end Mod_Matveev_Baker_IntegralTerms

-- ============================================================================
-- Module: Matveev.OrderOfVanishing
-- ============================================================================
section Mod_Matveev_OrderOfVanishing

/-!
# Order of vanishing via iterated derivatives

Bridge between "all derivatives of `f` of orders strictly less than `n` vanish at `z`" and the analytic order of
vanishing `analyticOrderAt f z`, in the form consumed by the Schwarz lemma in
`Matveev/Schwarz.lean` (hypotheses `(m z : ℕ∞) ≤ analyticOrderAt f z`).

These are thin wrappers around Mathlib's
`natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero` (in `Mathlib.Analysis.Analytic.Order`),
specialised to `f : ℂ → ℂ`, together with corollaries for entire functions.
-/

namespace Matveev

/-- For `f` analytic at `z`, `n ≤ ord_z f` iff the iterated derivatives of order `< n` vanish
at `z`. -/
theorem natCast_le_analyticOrderAt_iff_iteratedDeriv {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (n : ℕ) :
    (n : ℕ∞) ≤ analyticOrderAt f z ↔ ∀ k < n, iteratedDeriv k f z = 0 :=
  natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf

/-- If `f` is analytic at `z` and `iteratedDeriv k f z = 0` for all `k < n`, then
`n ≤ ord_z f`. -/
theorem natCast_le_analyticOrderAt_of_iteratedDeriv {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) {n : ℕ} (h : ∀ k < n, iteratedDeriv k f z = 0) :
    (n : ℕ∞) ≤ analyticOrderAt f z :=
  (natCast_le_analyticOrderAt_iff_iteratedDeriv hf n).mpr h

/-- Version of `natCast_le_analyticOrderAt_iff_iteratedDeriv` for entire functions. -/
theorem natCast_le_analyticOrderAt_iff_iteratedDeriv' {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (z : ℂ) (n : ℕ) :
    (n : ℕ∞) ≤ analyticOrderAt f z ↔ ∀ k < n, iteratedDeriv k f z = 0 :=
  natCast_le_analyticOrderAt_iff_iteratedDeriv (hf.analyticAt z) n

/-- For an entire function `f`, if `iteratedDeriv k f z = 0` for all `k < n`, then
`n ≤ ord_z f`. -/
theorem natCast_le_analyticOrderAt_of_iteratedDeriv' {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {z : ℂ} {n : ℕ} (h : ∀ k < n, iteratedDeriv k f z = 0) :
    (n : ℕ∞) ≤ analyticOrderAt f z :=
  (natCast_le_analyticOrderAt_iff_iteratedDeriv' hf z n).mpr h

/-- Set-wise form tailored to the Schwarz lemma: if `f` is entire and, at every point `z ∈ s`,
all iterated derivatives of order `< m z` vanish, then `(m z : ℕ∞) ≤ ord_z f` on `s`. -/
theorem natCast_le_analyticOrderAt_on {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {s : Set ℂ} {m : ℂ → ℕ} (h : ∀ z ∈ s, ∀ k < m z, iteratedDeriv k f z = 0) :
    ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z := fun z hz ↦
  natCast_le_analyticOrderAt_of_iteratedDeriv' hf (h z hz)

end Matveev

end Mod_Matveev_OrderOfVanishing

-- ============================================================================
-- Module: Matveev.Schwarz
-- ============================================================================
section Mod_Matveev_Schwarz

/-!
# Schwarz lemma with multiplicities

The analytic input to Baker's extrapolation (blueprint items B4, B5; roadmap M2.1).

If `f` is analytic on `closedBall c R`, `|f| ≤ M` on the sphere of radius `R`, and `f` has zeros
of total multiplicity at least `N` in `closedBall c r` (`0 < r < R`, `M ≥ 1`), then

`|f c| ≤ M (r / R)^N`.

We derive this from Mathlib's Jensen inequality `AnalyticOnNhd.sum_divisor_le`, which bounds
the number of zeros. The recentered form `norm_le_of_zeros'` bounds `|f w|` at any point `w`
near the zeros.
-/

open Metric Real MeromorphicOn

namespace Matveev

/-- Zeros of prescribed multiplicities in a disc give a lower bound for the sum of the
divisor. -/
lemma sum_le_finsum_divisor {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hfc : f c ≠ 0)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c r) (m : ℂ → ℕ)
    (hm : ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z) :
    ∑ z ∈ s, (m z : ℤ) ≤ ∑ᶠ u, divisor f (closedBall c r) u := by
  classical
  have hc : c ∈ closedBall c r := mem_closedBall_self hr.le
  have hne : ∀ z ∈ closedBall c r, analyticOrderAt f z ≠ ⊤ := fun z hz ↦
    hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c r).isPreconnected hc hz
      (by rw [analyticOrderAt_eq_zero.mpr (Or.inr hfc)]; exact ENat.zero_ne_top)
  have hdiv : ∀ z ∈ s, (m z : ℤ) ≤ divisor f (closedBall c r) z := fun z hz ↦ by
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hne z (hs z hz))
    rw [hf.divisor_apply (hs z hz), ← hk]
    have hmk : m z ≤ k := by exact_mod_cast hk ▸ hm z hz
    simpa using (Nat.cast_le (α := ℤ)).mpr hmk
  have hfin := (divisor f (closedBall c r)).finiteSupport (isCompact_closedBall c r)
  rw [finsum_eq_sum_of_support_subset _ (s := s ∪ hfin.toFinset)
    (fun u hu ↦ by simp [hu])]
  calc ∑ z ∈ s, (m z : ℤ) ≤ ∑ z ∈ s, divisor f (closedBall c r) z := Finset.sum_le_sum hdiv
    _ ≤ ∑ z ∈ s ∪ hfin.toFinset, divisor f (closedBall c r) z :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun u _ _ ↦ by simpa using hf.divisor_nonneg u

/-- **Schwarz lemma with multiplicities.** If `f` is analytic on `closedBall c R`, bounded by
`M ≥ 1` on the sphere of radius `R`, and vanishes to order at least `m z` at each point `z` of
a finite set `s ⊆ closedBall c r` with `0 < r < R`, then `|f c| ≤ M (r/R)^(Σ m z)`. -/
theorem norm_le_of_zeros {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hbound : ∀ z ∈ sphere c R, ‖f z‖ ≤ M)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c r) (m : ℂ → ℕ)
    (hm : ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z) :
    ‖f c‖ ≤ M * (r / R) ^ (∑ z ∈ s, m z) := by
  have hR : 0 < R := hr.trans hrR
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  rcases eq_or_ne (f c) 0 with hfc | hfc
  · rw [hfc, norm_zero]
    positivity
  have hfr : AnalyticOnNhd ℂ f (closedBall c r) := hf.mono (closedBall_subset_closedBall hrR.le)
  have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (r := r) (R := R) (M := M) (f := f)
    (abs_pos.mpr hr.ne') (by rw [abs_of_pos hr, abs_of_pos hR]; exact hrR) hM
    (by rwa [abs_of_pos hR]) hfc (by rwa [abs_of_pos hR])
  rw [abs_of_pos hr] at hJ
  have hsub := sum_le_finsum_divisor hr hfr hfc s hs m hm
  have hcast : ((∑ z ∈ s, m z : ℕ) : ℝ) ≤ ((∑ᶠ u, divisor f (closedBall c r) u : ℤ) : ℝ) := by
    exact_mod_cast hsub
  have hpos : 0 < log (R / r) := log_pos ((one_lt_div hr).mpr hrR)
  have hfcpos : 0 < ‖f c‖ := norm_pos_iff.mpr hfc
  have hN : ((∑ z ∈ s, m z : ℕ) : ℝ) * log (R / r) ≤ log M - log ‖f c‖ := by
    rw [← log_div hM0.ne' hfcpos.ne']
    exact (le_div_iff₀ hpos).mp (hcast.trans hJ)
  have hrev : log (r / R) = -log (R / r) := by rw [← log_inv, inv_div]
  rw [← log_le_log_iff hfcpos (by positivity), log_mul hM0.ne' (by positivity), log_pow, hrev]
  linarith

/-- **Schwarz lemma with multiplicities, recentered.** If `f` is analytic on `closedBall c R`
and bounded by `M ≥ 1` there, and vanishes to order at least `m z` at each point `z` of a finite
set `s ⊆ closedBall c ρ`, then for every `w ∈ closedBall c ρ` with `3ρ < R`,
`|f w| ≤ M (2ρ / (R − ρ))^(Σ m z)`. -/
theorem norm_le_of_zeros' {f : ℂ → ℂ} {c w : ℂ} {ρ R M : ℝ} (hρ : 0 < ρ) (hρR : 3 * ρ < R)
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hbound : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M) (hw : w ∈ closedBall c ρ)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c ρ) (m : ℂ → ℕ)
    (hm : ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z) :
    ‖f w‖ ≤ M * (2 * ρ / (R - ρ)) ^ (∑ z ∈ s, m z) := by
  have hwc : dist w c ≤ ρ := mem_closedBall.mp hw
  -- The ball around `w` of radius `R - ρ` lies inside the ball around `c` of radius `R`.
  have hsubset : closedBall w (R - ρ) ⊆ closedBall c R := fun z hz ↦ by
    rw [mem_closedBall] at hz ⊢
    linarith [dist_triangle z w c]
  refine norm_le_of_zeros (c := w) (by linarith) (by linarith) hM (hf.mono hsubset)
    (fun z hz ↦ hbound z (hsubset (sphere_subset_closedBall hz))) s (fun z hz ↦ ?_) m hm
  have hzc : dist z c ≤ ρ := mem_closedBall.mp (hs z hz)
  rw [mem_closedBall]
  linarith [dist_triangle z c w, dist_comm w c]

end Matveev

end Mod_Matveev_Schwarz

-- ============================================================================
-- Module: Matveev.Baker.Extrapolation
-- ============================================================================
section Mod_Matveev_Baker_Extrapolation

/-!
# Extrapolation (Baker, Ch. 2, Lemma 4), explicit form

Blueprint B4. Write `Vanishes R T` for "`f_{m₀, m}(r) = 0` for every integer `1 ≤ r ≤ R` and
every `(m₀, m)` of total order `m₀ + Σ_r m_r ≤ T`".

* `norm_f_le_of_vanishing` (analytic half): if `Vanishes R₀ T` and `s + (m₀ + Σ m) ≤ T`, then
  `f_{m₀, m}` has a zero of order at least `s` at each of `1, …, R₀` (by the diagonal chain rule),
  so the Schwarz lemma with multiplicities bounds it on the disc of radius `ρ ≥ R₀` (with `0 < ρ`,
  `3ρ < R` and `M ≥ 1`):
  `|f_{m₀, m}(w)| ≤ M (2ρ / (R − ρ))^{R₀ s}` where `M` bounds `f_{m₀, m}` on the disc of radius `R`.
  This replaces Baker's maximum-modulus argument with `F(z) = ∏_k (z − k)^s`.
* `vanishes_step` (Lemma 4, inductive step): if moreover every nonzero value `f_{m₀, m}(l)` with
  `R₀ < l ≤ R₁` is larger than that bound (Baker's Liouville estimate, Lemma 3), then
  `Vanishes R₁ T'`.

Both are exact statements with explicit hypotheses. Checking that Baker's parameters
`R_J = ⌊h^{1 + J/(8n)}⌋`, `S_J = ⌊h²/2^J⌋` satisfy the hypotheses for large `h` is a separate,
purely numerical, step.
-/

open Metric

namespace Matveev.Baker.Data

variable {N : ℕ} (D : Data N) (S : Finset (Idx N)) (p : Idx N → ℂ)

/-- `f_{m₀, m}(r) = 0` for all integers `1 ≤ r ≤ R` and all `(m₀, m)` with `m₀ + Σ m ≤ T`. -/
def Vanishes (R T : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ R → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ i, m i ≤ T → D.f S p m₀ m r = 0

variable {D S p}

theorem Vanishes.mono {R T R' T' : ℕ} (h : D.Vanishes S p R T) (hR : R' ≤ R) (hT : T' ≤ T) :
    D.Vanishes S p R' T' :=
  fun r h1 h2 m₀ m hm ↦ h r h1 (h2.trans hR) m₀ m (hm.trans hT)

/-- **Analytic half of Baker's Lemma 4.** If `f_{m'}` vanishes at `1, …, R₀` for all orders
`|m'| ≤ T`, then `f_{m₀, m}` with `s + m₀ + Σ m ≤ T` has zeros of order `≥ s` there, hence for
`|w| ≤ ρ` (with `R₀ ≤ ρ`, `3ρ < R`) it satisfies `|f_{m₀, m}(w)| ≤ M (2ρ/(R − ρ))^{R₀ s}`,
where `M ≥ 1` bounds `|f_{m₀, m}|` on the closed disc of radius `R`. -/
theorem norm_f_le_of_vanishes {R₀ T s : ℕ} (hvan : D.Vanishes S p R₀ T) {m₀ : ℕ}
    {m : Fin N → ℕ} (hm : s + (m₀ + ∑ i, m i) ≤ T) {ρ R M : ℝ} (hρ0 : 0 < ρ)
    (hR₀ρ : (R₀ : ℝ) ≤ ρ) (hρR : 3 * ρ < R) (hM : 1 ≤ M)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) R, ‖D.f S p m₀ m z‖ ≤ M) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖D.f S p m₀ m w‖ ≤ M * (2 * ρ / (R - ρ)) ^ (R₀ * s) := by
  classical
  let Z : Finset ℂ := (Finset.Icc 1 R₀).image (fun r : ℕ ↦ (r : ℂ))
  have hsum : ∑ _z ∈ Z, s = R₀ * s := by
    rw [Finset.sum_const, Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc,
      smul_eq_mul, Nat.add_sub_cancel]
  rw [← hsum]
  have hdiff := D.differentiable_f S p m₀ m
  refine norm_le_of_zeros' hρ0 hρR hM (fun z _ ↦ hdiff.analyticAt z) hbound
    (by simpa using hw) Z ?_ (fun _ ↦ s) ?_
  · intro z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_Icc] at hr
    rw [mem_closedBall, dist_zero_right, Complex.norm_natCast]
    exact (Nat.cast_le.mpr hr.2).trans hR₀ρ
  · intro z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_Icc] at hr
    refine natCast_le_analyticOrderAt_of_iteratedDeriv' hdiff fun k hk ↦ ?_
    exact D.iteratedDeriv_f_eq_zero S p (hvan r hr.1 hr.2) k m₀ m (by omega)

/-- **Baker's Lemma 4, inductive step, explicit form.** Suppose `f_{m'}` vanishes at
`1, …, R₀` for all orders `|m'| ≤ T`, and `s + T' ≤ T`. Let `R₀, R₁ ≤ ρ`, `3ρ < R`, and let
`M ≥ 1` bound every `f_{m₀, m}` with `m₀ + Σ m ≤ T'` on the disc of radius `R`. If every nonzero
value `f_{m₀, m}(l)` with `R₀ < l ≤ R₁` and `m₀ + Σ m ≤ T'` exceeds `M (2ρ/(R − ρ))^{R₀ s}` in
absolute value (Baker's Liouville estimate), then `f_{m'}` vanishes at `1, …, R₁` for all orders
`|m'| ≤ T'`. -/
theorem vanishes_step {R₀ R₁ T T' s : ℕ} (hvan : D.Vanishes S p R₀ T) (hs : s + T' ≤ T)
    {ρ R M : ℝ} (hρ0 : 0 < ρ) (hR₀ρ : (R₀ : ℝ) ≤ ρ) (hR₁ρ : (R₁ : ℝ) ≤ ρ) (hρR : 3 * ρ < R)
    (hM : 1 ≤ M)
    (hbound : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ i, m i ≤ T' →
      ∀ z ∈ closedBall (0 : ℂ) R, ‖D.f S p m₀ m z‖ ≤ M)
    (hlower : ∀ l : ℕ, R₀ < l → l ≤ R₁ → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ i, m i ≤ T' →
      D.f S p m₀ m l ≠ 0 → M * (2 * ρ / (R - ρ)) ^ (R₀ * s) < ‖D.f S p m₀ m l‖) :
    D.Vanishes S p R₁ T' := by
  intro l hl1 hlR₁ m₀ m hm
  rcases le_or_gt l R₀ with hlR₀ | hlR₀
  · exact hvan l hl1 hlR₀ m₀ m (by omega)
  by_contra hne
  have hup := norm_f_le_of_vanishes hvan (s := s) (by omega) hρ0 hR₀ρ hρR hM
    (hbound m₀ m hm) (w := l)
    (by rw [Complex.norm_natCast]; exact (Nat.cast_le.mpr hlR₁).trans hR₁ρ)
  exact absurd (hlower l hlR₀ hlR₁ m₀ m hm hne) (not_lt.mpr hup)

/-- **Baker's Lemma 4, the induction.** If `Vanishes (R 0) (T 0)` and each step
`Vanishes (R K) (T K) → Vanishes (R (K+1)) (T (K+1))` holds for `K < J₀` (for instance by
`vanishes_step`), then `Vanishes (R J) (T J)` for every `J ≤ J₀`. -/
theorem vanishes_of_steps (R T : ℕ → ℕ) {J₀ : ℕ} (h0 : D.Vanishes S p (R 0) (T 0))
    (hstep : ∀ K < J₀, D.Vanishes S p (R K) (T K) → D.Vanishes S p (R (K + 1)) (T (K + 1))) :
    ∀ J ≤ J₀, D.Vanishes S p (R J) (T J) := by
  intro J
  induction J with
  | zero => exact fun _ ↦ h0
  | succ K ih => exact fun hK ↦ hstep K (by omega) (ih (by omega))

end Matveev.Baker.Data

end Mod_Matveev_Baker_Extrapolation

-- ============================================================================
-- Module: Matveev.HeightArith
-- ============================================================================
section Mod_Matveev_HeightArith

/-!
# Heights of integers

For a field `K` with admissible absolute values (in particular a number field, where
`totalWeight K = [K : ℚ]`), the logarithmic height of an integer `n` is at most
`totalWeight K · log |n|`. Each archimedean place contributes `log⁺ v(n) ≤ log n`, and the
nonarchimedean places contribute nothing, since `v(n) ≤ 1` there.
-/

open Height Real AdmissibleAbsValues

namespace Matveev

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

/-- `h(n) ≤ totalWeight K · log n` for `n : ℕ`. -/
theorem logHeight₁_natCast_le (n : ℕ) : logHeight₁ (n : K) ≤ totalWeight K * log n := by
  rw [Height.logHeight₁_eq]
  have hnonarch : ∑ᶠ v : nonarchAbsVal (K := K), log⁺ (v.val (n : K)) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun v ↦ by
      rw [posLog_eq_zero_iff, abs_of_nonneg (v.val.nonneg _)]
      exact IsNonarchimedean.apply_natCast_le_one
        (isNonarchimedean _ v.prop)
  rw [hnonarch, add_zero]
  calc (archAbsVal.map fun v ↦ log⁺ (v (n : K))).sum
      ≤ (archAbsVal.map fun _ ↦ log (n : ℝ)).sum :=
        Multiset.sum_map_le_sum_map _ _ fun v _ ↦ by
          rw [← log_of_nat_eq_posLog]
          exact posLog_le_posLog (by linarith [v.nonneg (n : K)]) (v.apply_nat_le_self n)
    _ = totalWeight K * log n := by
        rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
        rfl

/-- `h(z) ≤ totalWeight K · log |z|` for `z : ℤ`. -/
theorem logHeight₁_intCast_le (z : ℤ) :
    logHeight₁ (z : K) ≤ totalWeight K * log z.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using logHeight₁_natCast_le (K := K) n
  · simpa using logHeight₁_natCast_le (K := K) n

end Matveev

end Mod_Matveev_HeightArith

-- ============================================================================
-- Module: Matveev.Liouville
-- ============================================================================
section Mod_Matveev_Liouville

/-!
# Liouville's inequality and the trivial lower bound

For a nonzero `x` in a number field `K` and any complex embedding `σ`,
`log |σ x| ≥ − D h(x)` (`Height.logHeight₁ x = D h(x)`).

Applied to `Λ = α₁^b₁ ⋯ αₙ^bₙ − 1` this gives the *trivial* lower bound
`log |Λ| ≥ − D log 2 − Σ |bᵢ| D h(αᵢ)`, which is linear in `B = max |bᵢ|`.
Matveev's theorem improves the dependence on `B` to `log B`.
-/

open NumberField Height Real

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

/-- The logarithm of `|σ x|` is at most the (relative) logarithmic height of `x`. -/
theorem log_norm_le_logHeight₁ (σ : K →+* ℂ) (x : K) : log ‖σ x‖ ≤ logHeight₁ x := by
  set w := InfinitePlace.mk σ
  have hw : w x = ‖σ x‖ := InfinitePlace.apply σ x
  calc log ‖σ x‖ ≤ log⁺ (w x) := by rw [← hw]; exact le_max_right _ _
    _ ≤ w.mult * log⁺ (w x) := le_mul_of_one_le_left posLog_nonneg InfinitePlace.one_le_mult
    _ ≤ ∑ v : InfinitePlace K, v.mult * log⁺ (v x) :=
        Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * log⁺ (v x))
          (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
    _ ≤ (∑ v : InfinitePlace K, v.mult * log⁺ (v x)) + ∑ᶠ v : FinitePlace K, log⁺ (v x) :=
        le_add_of_nonneg_right (finsum_nonneg fun _ ↦ posLog_nonneg)
    _ = logHeight₁ x := (NumberField.logHeight₁_eq x).symm

/-- **Liouville's inequality.** For `x ∈ K` and a complex embedding `σ`,
`− D h(x) ≤ log |σ x|`. (Meaningful for `x ≠ 0`; for `x = 0` both sides are `0`
because of the junk value `log 0 = 0`.) -/
theorem neg_logHeight₁_le_log_norm (σ : K →+* ℂ) (x : K) :
    -logHeight₁ x ≤ log ‖σ x‖ := by
  have h := log_norm_le_logHeight₁ σ x⁻¹
  rw [map_inv₀, norm_inv, log_inv, logHeight₁_inv] at h
  linarith

/-- The height of `∏ αᵢ^bᵢ` is at most `Σ |bᵢ| D h(αᵢ)`. -/
theorem logHeight₁_prod_zpow_le {ι : Type*} (s : Finset ι) (α : ι → K) (b : ι → ℤ) :
    logHeight₁ (∏ i ∈ s, α i ^ b i) ≤ ∑ i ∈ s, (b i).natAbs * logHeight₁ (α i) := by
  refine (logHeight₁_prod_le s _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ ↦ logHeight₁_zpow (α i) (b i)

/-- **The trivial lower bound** for `Λ = ∏ αᵢ^bᵢ − 1`, obtained from Liouville's inequality:
`log |Λ| ≥ − D log 2 − Σ |bᵢ| D h(αᵢ)`.
(No hypothesis `Λ ≠ 0` is needed in Lean: for `Λ = 0` the left side is `log 0 = 0`.) -/
theorem trivial_lower_bound (σ : K →+* ℂ) {ι : Type*} (s : Finset ι) (α : ι → K) (b : ι → ℤ) :
    -(Module.finrank ℚ K * log 2 + ∑ i ∈ s, (b i).natAbs * logHeight₁ (α i))
      ≤ log ‖σ (∏ i ∈ s, α i ^ b i) - 1‖ := by
  set P := ∏ i ∈ s, α i ^ b i
  have hL := neg_logHeight₁_le_log_norm σ (P - 1)
  rw [map_sub, map_one] at hL
  have hadd : logHeight₁ (P - 1) ≤ totalWeight K * log 2 + logHeight₁ P := by
    have := logHeight₁_add_le P (-1)
    rwa [logHeight₁_neg, logHeight₁_one, add_zero, ← sub_eq_add_neg] at this
  rw [NumberField.totalWeight_eq_finrank] at hadd
  have hP := logHeight₁_prod_zpow_le s α b
  linarith

end Matveev

end Mod_Matveev_Liouville

-- ============================================================================
-- Module: Matveev.Baker.ValuesHeight
-- ============================================================================
section Mod_Matveev_Baker_ValuesHeight

/-!
# Heights of the values of Baker's auxiliary function

Blueprint B3b, second half (Baker, Ch. 2, Lemma 3). With `f_{m₀, m}(l) = (∏_r ℓ_r^{m_r}) · σ(ξ)`
(`Matveev/Baker/Values.lean`), we bound the height of `ξ` term by term:

* `h(γ_{j,r}) ≤ D log 2 + D log j_r + D log jₙ + h(β_r)`,
* `h(τ_j) ≤ h(Q_j(l)) + Σ_r m_r h(γ_{j,r}) + Σ_r l j_r h(α_r) + l jₙ h(αₙ)`,
* `h(ξ) ≤ D log #S + Σ_j (D log |p(j)| + h(τ_j))`,

and deduce the Liouville lower bound `log |f_{m₀, m}(l)| ≥ Σ_r m_r log |ℓ_r| − h(ξ)` whenever
`f_{m₀, m}(l) ≠ 0`. (Here `h` denotes `Height.logHeight₁`, which is `D` times the absolute
height.) The height of the polynomial value `Q_j(l)` is bounded separately, from the explicit
formula for `Q` (`logHeight₁_eval_Q_le`).

These bounds add the heights of all the terms of `ξ`, which is too weak for Baker's parameters
(it loses a factor `#S`). The sharp bound, proved place by place, is
`Matveev.Baker.AlgData.logHeight₁_ξ_le_places` in `Matveev/Baker/ValuesPlaces.lean`.
-/

open Height Real Polynomial NumberField

namespace Matveev.Baker.AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} (A : AlgData K N)

theorem logHeight₁_γ_le (j : Idx N) (r : Fin N) :
    logHeight₁ (A.γ j r) ≤ totalWeight K * log 2 + totalWeight K * log (j.2.1 r) +
      (totalWeight K * log j.2.2 + logHeight₁ (A.β r)) := by
  unfold γ
  refine (logHeight₁_add_le _ _).trans ?_
  gcongr
  · exact logHeight₁_natCast_le _
  · exact (logHeight₁_mul_le _ _).trans (add_le_add_left (logHeight₁_natCast_le _) _)

theorem logHeight₁_τ_le (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    logHeight₁ (A.τ j m₀ m l) ≤ logHeight₁ ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K)) +
      ∑ r, (m r : ℝ) * logHeight₁ (A.γ j r) +
      ∑ r, ((l * j.2.1 r : ℕ) : ℝ) * logHeight₁ (A.α r) +
      ((l * j.2.2 : ℕ) : ℝ) * logHeight₁ A.αn := by
  unfold τ
  have h1 := logHeight₁_mul_le ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K) * ∏ r, A.γ j r ^ m r)
    ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2))
  have h2 := logHeight₁_mul_le ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K)) (∏ r, A.γ j r ^ m r)
  have h3 := logHeight₁_mul_le (∏ r, A.α r ^ (l * j.2.1 r)) (A.αn ^ (l * j.2.2))
  have h4 : logHeight₁ (∏ r, A.γ j r ^ m r) ≤ ∑ r, (m r : ℝ) * logHeight₁ (A.γ j r) :=
    (logHeight₁_prod_le _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ logHeight₁_pow _ _)
  have h5 : logHeight₁ (∏ r, A.α r ^ (l * j.2.1 r)) ≤
      ∑ r, ((l * j.2.1 r : ℕ) : ℝ) * logHeight₁ (A.α r) :=
    (logHeight₁_prod_le _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ logHeight₁_pow _ _)
  have h6 := logHeight₁_pow A.αn (l * j.2.2)
  linarith

omit A in
/-- Height of the explicit form of `Q_{c,k,m}(x)`:
`h(Σ_{μ ≤ m} C(m,μ) k^{(μ)} c^{m−μ} x^{k−μ}) ≤ D log (m+1) + Σ_μ (D log(C(m,μ) k^{(μ)}) +
(m − μ) h(c) + (k − μ) h(x))`, where `k^{(μ)} = k(k−1)⋯(k−μ+1)`. -/
theorem logHeight₁_Qsum_le (c x : K) (k m : ℕ) :
    logHeight₁ (∑ μ ∈ Finset.range (m + 1),
        ((m.choose μ * k.descFactorial μ : ℕ) : K) * c ^ (m - μ) * x ^ (k - μ)) ≤
      totalWeight K * log (m + 1) + ∑ μ ∈ Finset.range (m + 1),
        (totalWeight K * log (m.choose μ * k.descFactorial μ : ℕ) +
          ((m - μ : ℕ) : ℝ) * logHeight₁ c + ((k - μ : ℕ) : ℝ) * logHeight₁ x) := by
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
  gcongr with μ hμ
  calc logHeight₁ (((m.choose μ * k.descFactorial μ : ℕ) : K) * c ^ (m - μ) * x ^ (k - μ))
      ≤ logHeight₁ (((m.choose μ * k.descFactorial μ : ℕ) : K) * c ^ (m - μ)) +
          logHeight₁ (x ^ (k - μ)) := logHeight₁_mul_le _ _
    _ ≤ logHeight₁ ((m.choose μ * k.descFactorial μ : ℕ) : K) + logHeight₁ (c ^ (m - μ)) +
          logHeight₁ (x ^ (k - μ)) := by gcongr; exact logHeight₁_mul_le _ _
    _ ≤ _ := by
        rw [logHeight₁_pow, logHeight₁_pow]
        gcongr
        exact logHeight₁_natCast_le _

omit A in
/-- Height of the polynomial value `Q_{c,k,m}(x)`, via the explicit formula `eval_Q`. -/
theorem logHeight₁_eval_Q_le (c x : K) (k m : ℕ) :
    logHeight₁ ((Q c k m).eval x) ≤
      totalWeight K * log (m + 1) + ∑ μ ∈ Finset.range (m + 1),
        (totalWeight K * log (m.choose μ * k.descFactorial μ : ℕ) +
          ((m - μ : ℕ) : ℝ) * logHeight₁ c + ((k - μ : ℕ) : ℝ) * logHeight₁ x) := by
  rw [eval_Q]
  exact logHeight₁_Qsum_le c x k m

theorem logHeight₁_ξ_le (S : Finset (Idx N)) (p : Idx N → ℤ) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    logHeight₁ (A.ξ S p m₀ m l) ≤ totalWeight K * log S.card +
      ∑ j ∈ S, (totalWeight K * log (p j).natAbs + logHeight₁ (A.τ j m₀ m l)) := by
  refine (logHeight₁_sum_le _ _).trans ?_
  gcongr with j hj
  exact (logHeight₁_mul_le _ _).trans (add_le_add_left (logHeight₁_intCast_le _) _)

variable {A} {σ : K →+* ℂ} {ℓ : Fin N → ℂ} {ℓn : ℂ}

/-- **Baker's Lemma 3, Liouville part.** If `f_{m₀, m}(l) ≠ 0`, then
`log |f_{m₀, m}(l)| ≥ Σ_r m_r log |ℓ_r| − h(ξ)`. -/
theorem log_norm_f_natCast_ge (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    (S : Finset (Idx N)) (p : Idx N → ℤ) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ)
    (hf : (A.toData σ ℓ).f S (fun j ↦ (p j : ℂ)) m₀ m l ≠ 0) :
    ∑ r, (m r : ℝ) * log ‖ℓ r‖ - logHeight₁ (A.ξ S p m₀ m l) ≤
      log ‖(A.toData σ ℓ).f S (fun j ↦ (p j : ℂ)) m₀ m l‖ := by
  rw [f_natCast hℓ hℓn hrel] at hf ⊢
  have hP : ∏ r, ℓ r ^ m r ≠ 0 := left_ne_zero_of_mul hf
  have hξ : σ (A.ξ S p m₀ m l) ≠ 0 := right_ne_zero_of_mul hf
  have hfac : ∀ r, ℓ r ^ m r ≠ 0 := fun r ↦ Finset.prod_ne_zero_iff.mp hP r (Finset.mem_univ r)
  rw [norm_mul, log_mul (norm_ne_zero_iff.mpr hP) (norm_ne_zero_iff.mpr hξ), norm_prod,
    log_prod (fun r _ ↦ norm_ne_zero_iff.mpr (hfac r))]
  simp only [norm_pow, log_pow]
  linarith [neg_logHeight₁_le_log_norm σ (A.ξ S p m₀ m l)]

end Matveev.Baker.AlgData

end Mod_Matveev_Baker_ValuesHeight

-- ============================================================================
-- Module: Matveev.PolynomialHeight
-- ============================================================================
section Mod_Matveev_PolynomialHeight

/-!
# Heights of values of integer polynomials

For `P ∈ ℤ[Xᵢ : i ∈ ι]` of degree `Lᵢ` in `Xᵢ`, length `L(P) = Σ |coefficients|`, and a
point `x` in a number field `K` of degree `D`,

`D h(P(x)) ≤ D log L(P) + Σᵢ Lᵢ · D h(xᵢ)`        (`logHeight₁_aeval_le`)

and hence, by Liouville's inequality, if `P(x) ≠ 0` then for every complex embedding `σ`,

`log |σ P(x)| ≥ − D log L(P) − Σᵢ Lᵢ · D h(xᵢ)`.   (`neg_le_log_norm_aeval`)

The point is that the degree is taken *per variable*; bounding by the total degree
(as Mathlib's `Height.logHeight_eval_le` does for homogeneous polynomials) would be far too
weak for Baker's method.

The proof is place-by-place: at an archimedean place `v`,
`v(P(x)) ≤ L(P) ∏ᵢ max(v xᵢ, 1)^Lᵢ`, and at a nonarchimedean one the factor `L(P)` disappears.
-/

open Height Real MvPolynomial Finset AdmissibleAbsValues NumberField

namespace Matveev

variable {ι : Type*} [Fintype ι]

/-- The length `L(P)` of an integer polynomial: the sum of the absolute values of its
coefficients. -/
def length (P : MvPolynomial ι ℤ) : ℕ := ∑ d ∈ P.support, (P.coeff d).natAbs

section Local

variable {K : Type*} [Field K]

lemma abv_intCast_le (v : AbsoluteValue K ℝ) (c : ℤ) : v (c : K) ≤ c.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg c <;> simpa using v.apply_nat_le_self n

lemma one_le_prod_max_pow (v : AbsoluteValue K ℝ) (x : ι → K) (e : ι → ℕ) :
    1 ≤ ∏ i, max (v (x i)) 1 ^ e i := by
  calc (1 : ℝ) = ∏ _i : ι, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ ↦ zero_le_one)
        (fun i _ ↦ one_le_pow₀ (le_max_right _ _))

/-- A monomial of `P`, evaluated at `x`, is bounded at `v` by `∏ᵢ max(v xᵢ, 1)^(deg_{Xᵢ} P)`. -/
lemma abv_monomial_le (v : AbsoluteValue K ℝ) (P : MvPolynomial ι ℤ) (x : ι → K)
    {d : ι →₀ ℕ} (hd : d ∈ P.support) :
    v (∏ i, x i ^ d i) ≤ ∏ i, max (v (x i)) 1 ^ P.degreeOf i := by
  rw [v.map_prod]
  refine Finset.prod_le_prod (fun _ _ ↦ v.nonneg _) fun i _ ↦ ?_
  rw [v.map_pow]
  calc v (x i) ^ d i ≤ max (v (x i)) 1 ^ d i :=
        pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _
    _ ≤ max (v (x i)) 1 ^ P.degreeOf i :=
        pow_le_pow_right₀ (le_max_right _ _) (monomial_le_degreeOf i hd)

/-- Local bound at an arbitrary (in practice: archimedean) absolute value. -/
lemma abv_aeval_le (v : AbsoluteValue K ℝ) (P : MvPolynomial ι ℤ) (x : ι → K) :
    v (aeval x P) ≤ length P * ∏ i, max (v (x i)) 1 ^ P.degreeOf i := by
  rw [aeval_def, eval₂_eq', length, Nat.cast_sum, Finset.sum_mul]
  grw [AbsoluteValue.sum_le]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  rw [v.map_mul, algebraMap_int_eq, eq_intCast]
  exact mul_le_mul (abv_intCast_le v _) (abv_monomial_le v P x hd) (v.nonneg _)
    (Nat.cast_nonneg _)

/-- Local bound at a nonarchimedean absolute value. -/
lemma abv_aeval_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (P : MvPolynomial ι ℤ) (x : ι → K) :
    v (aeval x P) ≤ ∏ i, max (v (x i)) 1 ^ P.degreeOf i := by
  rcases eq_or_ne P 0 with rfl | hP
  · rw [map_zero, v.map_zero]
    exact zero_le_one.trans (one_le_prod_max_pow v x _)
  rw [aeval_def, eval₂_eq']
  obtain ⟨d, hd, hle⟩ := hv.finset_image_add_of_nonempty
    (fun d ↦ algebraMap ℤ K (P.coeff d) * ∏ i, x i ^ d i)
    (support_nonempty.mpr hP)
  refine hle.trans ?_
  rw [v.map_mul, algebraMap_int_eq, eq_intCast]
  calc _ ≤ 1 * ∏ i, max (v (x i)) 1 ^ P.degreeOf i :=
        mul_le_mul (IsNonarchimedean.apply_intCast_le_one hv)
          (abv_monomial_le v P x hd) (v.nonneg _) zero_le_one
    _ = _ := one_mul _

end Local

section NumberField

variable {K : Type*} [Field K] [NumberField K]

lemma hasFiniteMulSupport_max_one (z : K) :
    (fun v : nonarchAbsVal (K := K) ↦ max (v.val z) 1).HasFiniteMulSupport := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Function.HasFiniteMulSupport]
  fun_prop (disch := assumption)

/-- **Height of a polynomial value** (multiplicative form):
`H(P(x)) ≤ max(L(P), 1)^D · ∏ᵢ H(xᵢ)^(deg_{Xᵢ} P)`. -/
theorem mulHeight₁_aeval_le (P : MvPolynomial ι ℤ) (x : ι → K) :
    mulHeight₁ (aeval x P) ≤
      max (length P : ℝ) 1 ^ Module.finrank ℚ K * ∏ i, mulHeight₁ (x i) ^ P.degreeOf i := by
  set L : ℝ := max (length P : ℝ) 1 with hL_def
  have hL : 1 ≤ L := le_max_right _ _
  set y := aeval x P
  set M : AbsoluteValue K ℝ → ℝ := fun v ↦ ∏ i, max (v (x i)) 1 ^ P.degreeOf i with hM_def
  have hM : ∀ v, 1 ≤ M v := fun v ↦ one_le_prod_max_pow v x _
  -- Unfold all heights into archimedean and nonarchimedean parts.
  simp only [Height.mulHeight₁_eq, NumberField.prod_archAbsVal_eq, mul_pow,
    Finset.prod_mul_distrib]
  rw [← mul_assoc]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ ↦ by positivity)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hL) _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
  · -- archimedean part
    have hloc : ∀ w : InfinitePlace K, max (w.val y) 1 ≤ L * M w.val := fun w ↦
      max_le ((abv_aeval_le w.val P x).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (hM _))))
        (one_le_mul_of_one_le_of_one_le hL (hM _))
    calc ∏ w : InfinitePlace K, max (w.val y) 1 ^ w.mult
        ≤ ∏ w : InfinitePlace K, (L * M w.val) ^ w.mult :=
          Finset.prod_le_prod (fun _ _ ↦ by positivity)
            fun w _ ↦ pow_le_pow_left₀ (by positivity) (hloc w) _
      _ = L ^ Module.finrank ℚ K *
            ∏ i, (∏ w : InfinitePlace K, max (w.val (x i)) 1 ^ w.mult) ^ P.degreeOf i := by
          simp only [mul_pow, Finset.prod_mul_distrib]
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
          congr 1
          simp only [hM_def, ← Finset.prod_pow]
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun w _ ↦ ?_
          rw [← pow_mul, ← pow_mul, mul_comm]
  · -- nonarchimedean part
    have hfin : ∀ i, (fun v : nonarchAbsVal (K := K) ↦
        max (v.val (x i)) 1 ^ P.degreeOf i).HasFiniteMulSupport := fun i ↦ by fun_prop
    calc ∏ᶠ v : nonarchAbsVal (K := K), max (v.val y) 1
        ≤ ∏ᶠ v : nonarchAbsVal (K := K), M v.val := by
          refine finprod_le_finprod (hasFiniteMulSupport_max_one y) (fun _ ↦ by positivity) ?_
            fun v ↦ ?_
          · simp only [hM_def]
            fun_prop
          · exact max_le (abv_aeval_le_of_isNonarchimedean (isNonarchimedean _ v.prop) P x)
              (hM _)
      _ = ∏ i, (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (x i)) 1) ^ P.degreeOf i := by
          simp only [hM_def]
          rw [finprod_prod_comm _ _ fun i _ ↦ hfin i]
          exact Finset.prod_congr rfl fun i _ ↦
            (finprod_pow (hasFiniteMulSupport_max_one (x i)) _).symm

/-- **Height of a polynomial value**: `D h(P(x)) ≤ D log L(P) + Σᵢ deg_{Xᵢ}(P) · D h(xᵢ)`. -/
theorem logHeight₁_aeval_le (P : MvPolynomial ι ℤ) (x : ι → K) :
    logHeight₁ (aeval x P) ≤
      Module.finrank ℚ K * log (length P) + ∑ i, P.degreeOf i * logHeight₁ (x i) := by
  have hlog : log (max (length P : ℝ) 1) = log (length P) := by
    rcases Nat.eq_zero_or_pos (length P) with h | h
    · simp [h]
    · rw [max_eq_left (by exact_mod_cast Nat.succ_le_of_lt h)]
  have h := log_le_log (by positivity) (mulHeight₁_aeval_le P x)
  rw [log_mul (by positivity) (by positivity), log_pow, hlog, log_prod (fun i _ ↦ by positivity)]
    at h
  simpa only [logHeight₁_eq_log_mulHeight₁, log_pow] using h

/-- **Liouville's inequality for polynomial values.** If `P(x) ≠ 0` then for every complex
embedding `σ`, `log |σ P(x)| ≥ − D log L(P) − Σᵢ deg_{Xᵢ}(P) · D h(xᵢ)`.
(As with `neg_logHeight₁_le_log_norm`, `P(x) ≠ 0` is not needed in Lean: `log 0 = 0`.) -/
theorem neg_le_log_norm_aeval (σ : K →+* ℂ) (P : MvPolynomial ι ℤ) (x : ι → K) :
    -(Module.finrank ℚ K * log (length P) + ∑ i, P.degreeOf i * logHeight₁ (x i))
      ≤ log ‖σ (aeval x P)‖ := by
  have h₁ := logHeight₁_aeval_le P x
  have h₂ := neg_logHeight₁_le_log_norm σ (aeval x P)
  linarith

end NumberField

end Matveev

end Mod_Matveev_PolynomialHeight

-- ============================================================================
-- Module: Matveev.Baker.ValuesPlaces
-- ============================================================================
section Mod_Matveev_Baker_ValuesPlaces

/-!
# Place-by-place height bound for the values of the auxiliary function

Blueprint B3b, sharp form. `logHeight₁_ξ_le` (in `ValuesHeight.lean`) bounds `h(ξ)` by the *sum*
of the heights of the `#S ≈ L^{n+1}` terms, which is far too weak for Baker's parameters. Here we
bound `ξ` at each place `v` of `K` instead, uniformly over the terms:

`v(ξ) ≤ C_v · ∏_r max(v α_r, 1)^{lL} · max(v αₙ, 1)^{lL} · ∏_r max(v β_r, 1)^{m_r}
  · max(v β₀, 1)^{m₀}`,

where `C_v = #S · P̄ · (m₀ + 1) · 2^{m₀} L^{m₀} (l+1)^L · (2L)^{Σ m_r}` at the archimedean places
and `C_v = 1` at the nonarchimedean ones. (`L` bounds the entries of the indices `j ∈ S`, and
`P̄` bounds the coefficients `|p(j)|`.) Then `mulHeight₁_le_of_abv_le` gives

`h(ξ) ≤ D log C + lL (Σ_r h(α_r) + h(αₙ)) + Σ_r m_r h(β_r) + m₀ h(β₀)`

(`logHeight₁_ξ_le_places`), which is Baker's bound `h(ξ) ≪ h³ + L l`.

The two kinds of places are handled at once by a function `κ : ℕ → ℝ` with `v(n) ≤ κ(n)` and
`v(Σ_{j ∈ s} y_j) ≤ κ(#s) · max_j v(y_j)`: `κ = id` works for every absolute value and `κ = 1` for
nonarchimedean ones (`IsSumBound`).
-/

open Height Real Polynomial NumberField AdmissibleAbsValues

namespace Matveev

variable {K : Type*} [Field K]

/-- `κ` majorizes `v` on the naturals and controls finite sums:
`v(Σ_{j ∈ s} y_j) ≤ κ(#s) · B` whenever every `v(y_j) ≤ B`. -/
structure IsSumBound (v : AbsoluteValue K ℝ) (κ : ℕ → ℝ) : Prop where
  mono : Monotone κ
  natCast_le : ∀ n : ℕ, v n ≤ κ n
  sum_le : ∀ {α : Type} (s : Finset α) (y : α → K) {B : ℝ}, 0 ≤ B →
    (∀ j ∈ s, v (y j) ≤ B) → v (∑ j ∈ s, y j) ≤ κ s.card * B

namespace IsSumBound

variable {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ}

lemma nonneg (h : IsSumBound v κ) (n : ℕ) : 0 ≤ κ n := (v.nonneg _).trans (h.natCast_le n)

/-- Every absolute value is controlled by `κ = id`. -/
lemma natCast (v : AbsoluteValue K ℝ) : IsSumBound v (fun n ↦ (n : ℝ)) where
  mono := fun _ _ h ↦ Nat.cast_le.mpr h
  natCast_le := v.apply_nat_le_self
  sum_le s y B _ hy := (v.sum_le s y).trans <| by
    simpa using Finset.sum_le_card_nsmul s (fun j ↦ v (y j)) B hy

/-- A nonarchimedean absolute value is controlled by `κ = 1`. -/
lemma one (hv : IsNonarchimedean v) : IsSumBound v (fun _ ↦ 1) where
  mono := fun _ _ _ ↦ le_rfl
  natCast_le n := IsNonarchimedean.apply_natCast_le_one hv
  sum_le s y B hB hy := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hB
    obtain ⟨d, hd, hle⟩ := hv.finset_image_add_of_nonempty y hs
    simpa using hle.trans (hy d hd)

end IsSumBound

section Places

variable {ι : Type*} [Fintype ι] [NumberField K]

/-- **Height from place-wise bounds.** If `v y ≤ C · ∏ᵢ max(v xᵢ, 1)^{eᵢ}` at every archimedean
place and `v y ≤ ∏ᵢ max(v xᵢ, 1)^{eᵢ}` at every nonarchimedean place, with `C ≥ 1`, then
`H(y) ≤ C^D · ∏ᵢ H(xᵢ)^{eᵢ}`. -/
theorem mulHeight₁_le_of_abv_le {y : K} (x : ι → K) (e : ι → ℕ) {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ w : InfinitePlace K, w.val y ≤ C * ∏ i, max (w.val (x i)) 1 ^ e i)
    (hnon : ∀ v : nonarchAbsVal (K := K), v.val y ≤ ∏ i, max (v.val (x i)) 1 ^ e i) :
    mulHeight₁ y ≤ C ^ Module.finrank ℚ K * ∏ i, mulHeight₁ (x i) ^ e i := by
  set M : AbsoluteValue K ℝ → ℝ := fun v ↦ ∏ i, max (v (x i)) 1 ^ e i with hM_def
  have hM : ∀ v, 1 ≤ M v := fun v ↦ one_le_prod_max_pow v x _
  simp only [Height.mulHeight₁_eq, NumberField.prod_archAbsVal_eq, mul_pow,
    Finset.prod_mul_distrib]
  rw [← mul_assoc]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ ↦ by positivity)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
  · -- archimedean part
    have hloc : ∀ w : InfinitePlace K, max (w.val y) 1 ≤ C * M w.val := fun w ↦
      max_le (harch w) (one_le_mul_of_one_le_of_one_le hC (hM _))
    calc ∏ w : InfinitePlace K, max (w.val y) 1 ^ w.mult
        ≤ ∏ w : InfinitePlace K, (C * M w.val) ^ w.mult :=
          Finset.prod_le_prod (fun _ _ ↦ by positivity)
            fun w _ ↦ pow_le_pow_left₀ (by positivity) (hloc w) _
      _ = C ^ Module.finrank ℚ K *
            ∏ i, (∏ w : InfinitePlace K, max (w.val (x i)) 1 ^ w.mult) ^ e i := by
          simp only [mul_pow, Finset.prod_mul_distrib]
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
          congr 1
          simp only [hM_def, ← Finset.prod_pow]
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun w _ ↦ ?_
          rw [← pow_mul, ← pow_mul, mul_comm]
  · -- nonarchimedean part
    have hfin : ∀ i, (fun v : nonarchAbsVal (K := K) ↦
        max (v.val (x i)) 1 ^ e i).HasFiniteMulSupport := fun i ↦ by fun_prop
    calc ∏ᶠ v : nonarchAbsVal (K := K), max (v.val y) 1
        ≤ ∏ᶠ v : nonarchAbsVal (K := K), M v.val := by
          refine finprod_le_finprod (hasFiniteMulSupport_max_one y) (fun _ ↦ by positivity) ?_
            fun v ↦ max_le (hnon v) (hM _)
          simp only [hM_def]
          fun_prop
      _ = ∏ i, (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (x i)) 1) ^ e i := by
          simp only [hM_def]
          rw [finprod_prod_comm _ _ fun i _ ↦ hfin i]
          exact Finset.prod_congr rfl fun i _ ↦
            (finprod_pow (hasFiniteMulSupport_max_one (x i)) _).symm

/-- Logarithmic form of `mulHeight₁_le_of_abv_le`:
`h(y) ≤ D log C + Σᵢ eᵢ h(xᵢ)` (with `h = logHeight₁`). -/
theorem logHeight₁_le_of_abv_le {y : K} (x : ι → K) (e : ι → ℕ) {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ w : InfinitePlace K, w.val y ≤ C * ∏ i, max (w.val (x i)) 1 ^ e i)
    (hnon : ∀ v : nonarchAbsVal (K := K), v.val y ≤ ∏ i, max (v.val (x i)) 1 ^ e i) :
    logHeight₁ y ≤ Module.finrank ℚ K * log C + ∑ i, (e i : ℝ) * logHeight₁ (x i) := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have h := log_le_log (by positivity) (mulHeight₁_le_of_abv_le x e hC harch hnon)
  rw [log_mul (pow_pos hC0 _).ne' (by positivity), log_pow, log_prod (fun i _ ↦ by positivity)]
    at h
  simpa only [logHeight₁_eq_log_mulHeight₁, log_pow] using h

end Places

namespace Baker.AlgData

variable {N : ℕ} (A : AlgData K N)

/-- The variables of `ξ`: `inl (some r) ↦ α_r`, `inl none ↦ αₙ`, `inr (some r) ↦ β_r`,
`inr none ↦ β₀`. -/
def vars : Option (Fin N) ⊕ Option (Fin N) → K
  | .inl (some r) => A.α r
  | .inl none => A.αn
  | .inr (some r) => A.β r
  | .inr none => A.β₀

/-- The exponents of the variables in the bound for `ξ`. -/
def expo (L l m₀ : ℕ) (m : Fin N → ℕ) : Option (Fin N) ⊕ Option (Fin N) → ℕ
  | .inl _ => l * L
  | .inr (some r) => m r
  | .inr none => m₀

/-- The integer bound `2^{m₀} L^{m₀} (l+1)^L` for the coefficients of `Q_j(l)` as a polynomial
in `β₀`. -/
def qBound (L l m₀ : ℕ) : ℕ := 2 ^ m₀ * L ^ m₀ * (l + 1) ^ L

variable {A} {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ} (hκ : IsSumBound v κ)
include hκ

lemma abv_γ_le {L : ℕ} {j : Idx N} (hj : (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L) (r : Fin N) :
    v (A.γ j r) ≤ κ 2 * (κ L * max (v (A.β r)) 1) := by
  have h := hκ.sum_le Finset.univ ![(j.2.1 r : K), j.2.2 * A.β r]
    (B := κ L * max (v (A.β r)) 1) (mul_nonneg (hκ.nonneg _) (by positivity)) ?_
  · simpa [Fin.sum_univ_two, γ] using h
  intro i _
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    calc v (j.2.1 r : K) ≤ κ L := (hκ.natCast_le _).trans (hκ.mono (hj.1 r))
      _ ≤ κ L * max (v (A.β r)) 1 := le_mul_of_one_le_right (hκ.nonneg _) (le_max_right _ _)
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, v.map_mul]
    exact mul_le_mul ((hκ.natCast_le _).trans (hκ.mono hj.2)) (le_max_left _ _) (v.nonneg _)
      (hκ.nonneg _)

lemma abv_eval_Q_le {L l m₀ : ℕ} {j : Idx N} (hj : j.1 ≤ L ∧ j.2.2 ≤ L) :
    v ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K)) ≤
      κ (m₀ + 1) * (κ (qBound L l m₀) * max (v A.β₀) 1 ^ m₀) := by
  rw [eval_Q]
  have h := hκ.sum_le (Finset.range (m₀ + 1))
    (fun μ ↦ ((m₀.choose μ * j.1.descFactorial μ : ℕ) : K) * (j.2.2 * A.β₀) ^ (m₀ - μ) *
      (l : K) ^ (j.1 - μ))
    (B := κ (qBound L l m₀) * max (v A.β₀) 1 ^ m₀) (mul_nonneg (hκ.nonneg _) (by positivity)) ?_
  · simpa using h
  intro μ hμ
  rw [Finset.mem_range] at hμ
  have hN : m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ) ≤
      qBound L l m₀ := by
    unfold qBound
    have h1 : m₀.choose μ ≤ 2 ^ m₀ := Nat.choose_le_two_pow m₀ μ
    have h2 : j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) ≤ L ^ m₀ := by
      calc j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) ≤ L ^ μ * L ^ (m₀ - μ) :=
            Nat.mul_le_mul ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hj.1 _))
              (Nat.pow_le_pow_left hj.2 _)
        _ = L ^ m₀ := by rw [← pow_add]; congr 1; omega
    have h3 : l ^ (j.1 - μ) ≤ (l + 1) ^ L :=
      (Nat.pow_le_pow_left (Nat.le_succ l) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos l) (by omega))
    calc m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ)
        = m₀.choose μ * (j.1.descFactorial μ * j.2.2 ^ (m₀ - μ)) * l ^ (j.1 - μ) := by ring
      _ ≤ 2 ^ m₀ * L ^ m₀ * (l + 1) ^ L := by gcongr
  have heq : ((m₀.choose μ * j.1.descFactorial μ : ℕ) : K) * (j.2.2 * A.β₀) ^ (m₀ - μ) *
      (l : K) ^ (j.1 - μ) =
      ((m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ) : ℕ) : K) *
        A.β₀ ^ (m₀ - μ) := by
    push_cast; ring
  rw [heq, v.map_mul, v.map_pow]
  refine mul_le_mul ((hκ.natCast_le _).trans (hκ.mono hN)) ?_ (by positivity) (hκ.nonneg _)
  calc v A.β₀ ^ (m₀ - μ) ≤ max (v A.β₀) 1 ^ (m₀ - μ) :=
        pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _
    _ ≤ max (v A.β₀) 1 ^ m₀ := pow_le_pow_right₀ (le_max_right _ _) (by omega)

omit hκ in
lemma _root_.Matveev.IsSumBound.abv_intCast_le (hκ : IsSumBound v κ) (z : ℤ) :
    v (z : K) ≤ κ z.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z <;> simpa using hκ.natCast_le n

omit hκ in
/-- The product `∏ᵢ max(v xᵢ, 1)^{eᵢ}` over the variables of `ξ`, split into its four parts. -/
lemma prod_vars_expo (L l m₀ : ℕ) (m : Fin N → ℕ) :
    ∏ i, max (v (A.vars i)) 1 ^ expo L l m₀ m i =
      (max (v A.αn) 1 ^ (l * L) * ∏ r, max (v (A.α r)) 1 ^ (l * L)) *
        (max (v A.β₀) 1 ^ m₀ * ∏ r, max (v (A.β r)) 1 ^ m r) := by
  simp [Fintype.prod_sum_type, Fintype.prod_option, vars, expo]

lemma abv_τ_le {L l m₀ : ℕ} (m : Fin N → ℕ) {j : Idx N}
    (hj : j.1 ≤ L ∧ (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L) :
    v (A.τ j m₀ m l) ≤ κ (m₀ + 1) * κ (qBound L l m₀) * (κ 2 * κ L) ^ (∑ r, m r) *
      ∏ i, max (v (A.vars i)) 1 ^ expo L l m₀ m i := by
  have hQ := abv_eval_Q_le (A := A) (l := l) (m₀ := m₀) hκ ⟨hj.1, hj.2.2⟩
  have hγ : v (∏ r, A.γ j r ^ m r) ≤ ∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r := by
    rw [v.map_prod]
    exact Finset.prod_le_prod (fun _ _ ↦ v.nonneg _) fun r _ ↦ by
      rw [v.map_pow]
      exact pow_le_pow_left₀ (v.nonneg _) (abv_γ_le hκ ⟨hj.2.1, hj.2.2⟩ r) _
  have hpow : ∀ (x : K) (e : ℕ), e ≤ L → v (x ^ (l * e)) ≤ max (v x) 1 ^ (l * L) := fun x e he ↦ by
    rw [v.map_pow]
    exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
      (pow_le_pow_right₀ (le_max_right _ _) (Nat.mul_le_mul_left l he))
  have hα : v ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2)) ≤
      (∏ r, max (v (A.α r)) 1 ^ (l * L)) * max (v A.αn) 1 ^ (l * L) := by
    rw [v.map_mul, v.map_prod]
    exact mul_le_mul (Finset.prod_le_prod (fun _ _ ↦ v.nonneg _) fun r _ ↦ hpow _ _ (hj.2.1 r))
      (hpow _ _ hj.2.2) (v.nonneg _) (by positivity)
  have h0 := hκ.nonneg
  have hmax : ∀ x : K, 0 ≤ max (v x) 1 := fun x ↦ zero_le_one.trans (le_max_right _ _)
  have hQnn : 0 ≤ κ (m₀ + 1) * (κ (qBound L l m₀) * max (v A.β₀) 1 ^ m₀) :=
    mul_nonneg (h0 _) (mul_nonneg (h0 _) (pow_nonneg (hmax _) _))
  have hΓnn : 0 ≤ ∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r :=
    Finset.prod_nonneg fun r _ ↦ pow_nonneg (mul_nonneg (h0 _) (mul_nonneg (h0 _) (hmax _))) _
  calc v (A.τ j m₀ m l)
      ≤ (κ (m₀ + 1) * (κ (qBound L l m₀) * max (v A.β₀) 1 ^ m₀)) *
          (∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r) *
          ((∏ r, max (v (A.α r)) 1 ^ (l * L)) * max (v A.αn) 1 ^ (l * L)) := by
        unfold τ
        rw [v.map_mul, v.map_mul]
        exact mul_le_mul (mul_le_mul hQ hγ (v.nonneg _) hQnn) hα (v.nonneg _)
          (mul_nonneg hQnn hΓnn)
    _ = _ := by
        rw [prod_vars_expo]
        simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        ring

/-- **Place-wise bound for `ξ`.** If the entries of every `j ∈ S` are at most `L` and
`|p(j)| ≤ P̄`, then
`v(ξ) ≤ κ(#S) κ(P̄) κ(m₀+1) κ(2^{m₀} L^{m₀} (l+1)^L) (κ(2) κ(L))^{Σ m_r} · ∏ᵢ max(v xᵢ, 1)^{eᵢ}`. -/
theorem abv_ξ_le (S : Finset (Idx N)) (p : Idx N → ℤ) {L l m₀ P : ℕ} (m : Fin N → ℕ)
    (hS : ∀ j ∈ S, j.1 ≤ L ∧ (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L)
    (hp : ∀ j ∈ S, (p j).natAbs ≤ P) :
    v (A.ξ S p m₀ m l) ≤ κ S.card * (κ P * (κ (m₀ + 1) * κ (qBound L l m₀) *
      (κ 2 * κ L) ^ (∑ r, m r) * ∏ i, max (v (A.vars i)) 1 ^ expo L l m₀ m i)) := by
  have h0 := hκ.nonneg
  have hmax : ∀ x : K, 0 ≤ max (v x) 1 := fun x ↦ zero_le_one.trans (le_max_right _ _)
  refine hκ.sum_le S _ (mul_nonneg (h0 _) (mul_nonneg (mul_nonneg (mul_nonneg (h0 _) (h0 _))
    (pow_nonneg (mul_nonneg (h0 _) (h0 _)) _))
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hmax _) _))) fun j hj ↦ ?_
  rw [v.map_mul]
  exact mul_le_mul ((hκ.abv_intCast_le _).trans (hκ.mono (hp j hj))) (abv_τ_le hκ m (hS j hj))
    (v.nonneg _) (h0 _)

omit hκ

variable [NumberField K]

/-- `Σᵢ eᵢ h(xᵢ)` over the variables of `ξ`, written out. -/
lemma sum_expo_logHeight₁ (L l m₀ : ℕ) (m : Fin N → ℕ) :
    ∑ i, (expo L l m₀ m i : ℝ) * logHeight₁ (A.vars i) =
      ((l * L : ℕ) : ℝ) * (logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r)) +
        ((m₀ : ℝ) * logHeight₁ A.β₀ + ∑ r, (m r : ℝ) * logHeight₁ (A.β r)) := by
  simp [Fintype.sum_sum_type, Fintype.sum_option, vars, expo, Finset.mul_sum, mul_add]

/-- **Height of `ξ`, sharp form** (Baker's Lemma 3, arithmetic part). If the entries of every
`j ∈ S` are at most `L` and `|p(j)| ≤ P̄`, then
`h(ξ) ≤ D log max(#S · P̄ · (m₀+1) · 2^{m₀} L^{m₀} (l+1)^L · (2L)^{Σ m_r}, 1)
  + lL (h(αₙ) + Σ_r h(α_r)) + m₀ h(β₀) + Σ_r m_r h(β_r)`. -/
theorem logHeight₁_ξ_le_places (S : Finset (Idx N)) (p : Idx N → ℤ) {L l m₀ P : ℕ}
    (m : Fin N → ℕ) (hS : ∀ j ∈ S, j.1 ≤ L ∧ (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L)
    (hp : ∀ j ∈ S, (p j).natAbs ≤ P) :
    logHeight₁ (A.ξ S p m₀ m l) ≤
      Module.finrank ℚ K * log (max ((S.card * P * (m₀ + 1) * qBound L l m₀ *
        (2 * L) ^ (∑ r, m r) : ℕ) : ℝ) 1) +
      (((l * L : ℕ) : ℝ) * (logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r)) +
        ((m₀ : ℝ) * logHeight₁ A.β₀ + ∑ r, (m r : ℝ) * logHeight₁ (A.β r))) := by
  rw [← sum_expo_logHeight₁]
  refine logHeight₁_le_of_abv_le A.vars (expo L l m₀ m) (le_max_right _ _) (fun w ↦ ?_)
    fun v ↦ ?_
  · refine (abv_ξ_le (IsSumBound.natCast w.val) S p m hS hp).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (le_max_left _ _))
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)
    push_cast
    ring
  · simpa using abv_ξ_le (IsSumBound.one (isNonarchimedean _ v.prop)) S p m hS hp (A := A)

end Baker.AlgData

end Matveev

end Mod_Matveev_Baker_ValuesPlaces

-- ============================================================================
-- Module: Matveev.Baker.LiouvilleBox
-- ============================================================================
section Mod_Matveev_Baker_LiouvilleBox

/-!
# Liouville lower bound for the values of the auxiliary function on Baker's box

Blueprint B3b in the form used by Lemma 4 (Baker, Ch. 2, Lemma 3, second assertion). With the
data bounded by `B ≥ 1` (`|log|ℓ_r|| ≤ B` and all the heights `≤ B`), coefficients `|p(j)| ≤ P`
on the box `[0, L]^{N+2}`, total order `m₀ + Σ m ≤ T`, and `X ≥ L + 1, T + 1, l + 1`: if
`f_{m₀, m}(l) ≠ 0` then

`log |f_{m₀, m}(l)| ≥ −(2TB + D((N + 3 + 2T + L) log(4B²X) + log P) + lL(N+1)B)`.

This combines `log_norm_f_natCast_ge` with the sharp place-wise height bound
`logHeight₁_ξ_le_places`.
-/

open Height Real NumberField

namespace Matveev.Baker.AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}

/-- **Baker's Lemma 3, Liouville part, on the box.** -/
theorem log_norm_f_box_ge (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {L T l : ℕ} {B X : ℝ} (hB : 1 ≤ B) (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, logHeight₁ (A.α r) ≤ B) (hαn : logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, logHeight₁ (A.β r) ≤ B) (hβ₀ : logHeight₁ A.β₀ ≤ B)
    (P : ℕ) (hP : 1 ≤ P) (p : Idx N → ℤ) (hp : ∀ j ∈ box N L, (p j).natAbs ≤ P)
    (hLX : (L : ℝ) + 1 ≤ X) (hTX : (T : ℝ) + 1 ≤ X) (hlX : (l : ℝ) + 1 ≤ X)
    {m₀ : ℕ} {m : Fin N → ℕ} (hm : m₀ + ∑ r, m r ≤ T)
    (hf : (A.toData σ ℓ).f (box N L) (fun j ↦ (p j : ℂ)) m₀ m l ≠ 0) :
    -(2 * T * B + Module.finrank ℚ K * ((N + 3 + 2 * T + L) * log (4 * B ^ 2 * X) + log P) +
        l * L * (N + 1) * B) ≤
      log ‖(A.toData σ ℓ).f (box N L) (fun j ↦ (p j : ℂ)) m₀ m l‖ := by
  have hB0 : 0 ≤ B := by linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hX1 : 1 ≤ X := by linarith
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  set E := 4 * B ^ 2 * X with hE
  have hE1 : 1 ≤ E := by nlinarith
  have hXE : X ≤ E := by nlinarith
  have hm₀T : (m₀ : ℝ) ≤ T := by exact_mod_cast (by omega : m₀ ≤ T)
  have h1 := log_norm_f_natCast_ge hℓ hℓn hrel (box N L) p m₀ m l hf
  have h2 := A.logHeight₁_ξ_le_places (box N L) p (l := l) (m₀ := m₀) m
    (fun j hj ↦ mem_box.mp hj) hp
  have hmT : ((m₀ : ℕ) : ℝ) + ∑ r, (m r : ℝ) ≤ T := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
  -- the transcendental factor
  have h3 : -(T * B) ≤ ∑ r, (m r : ℝ) * log ‖ℓ r‖ := by
    have : ∑ r, (m r : ℝ) * (-B) ≤ ∑ r, (m r : ℝ) * log ‖ℓ r‖ :=
      Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
        (by linarith [neg_abs_le (log ‖ℓ r‖), hlogℓ r]) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul] at this
    nlinarith
  -- the heights of the α's
  have h4 : ((l * L : ℕ) : ℝ) * (logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r)) ≤
      l * L * (N + 1) * B := by
    have hs : ∑ r, logHeight₁ (A.α r) ≤ N * B := by
      simpa using Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hα r
    push_cast
    have : (0 : ℝ) ≤ l * L := by positivity
    nlinarith
  -- the heights of the β's
  have h5 : (m₀ : ℝ) * logHeight₁ A.β₀ + ∑ r, (m r : ℝ) * logHeight₁ (A.β r) ≤ T * B := by
    have hs : ∑ r, (m r : ℝ) * logHeight₁ (A.β r) ≤ (∑ r, (m r : ℝ)) * B := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hβ r) (Nat.cast_nonneg _)
    nlinarith
  -- the integer factor
  have h6 : log (max ((((box N L).card * P * (m₀ + 1) * qBound L l m₀ *
      (2 * L) ^ (∑ r, m r) : ℕ)) : ℝ) 1) ≤ ((N : ℝ) + 3 + 2 * T + L) * log E + log P := by
    have hPE : (1 : ℝ) ≤ P * E ^ (N + 3 + 2 * T + L) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hP)
      (one_le_pow₀ hE1)
    have hLE : (L : ℝ) + 1 ≤ E := by nlinarith
    have h2LE : 2 * (L : ℝ) ≤ E := by nlinarith
    have h2LE' : 2 * (L : ℝ) ≤ E := h2LE
    have hx : ((((box N L).card * P * (m₀ + 1) * qBound L l m₀ *
        (2 * L) ^ (∑ r, m r) : ℕ)) : ℝ) ≤ P * E ^ (N + 3 + 2 * T + L) := by
      simp only [card_box, qBound]
      push_cast
      have e1 : ((L : ℝ) + 1) ^ (N + 2) ≤ E ^ (N + 2) := pow_le_pow_left₀ (by positivity) hLE _
      have e2 : (m₀ : ℝ) + 1 ≤ E := by linarith
      have e3 : (2 : ℝ) ^ m₀ * (L : ℝ) ^ m₀ ≤ E ^ T := by
        rw [← mul_pow]
        exact (pow_le_pow_left₀ (by positivity) h2LE _).trans (pow_le_pow_right₀ hE1 (by omega))
      have e4 : ((l : ℝ) + 1) ^ L ≤ E ^ L := pow_le_pow_left₀ (by positivity) (by nlinarith) _
      have e5 : (2 * (L : ℝ)) ^ (∑ r, m r) ≤ E ^ T :=
        (pow_le_pow_left₀ (by positivity) h2LE _).trans (pow_le_pow_right₀ hE1 (by omega))
      calc ((L : ℝ) + 1) ^ (N + 2) * P * (m₀ + 1) * (2 ^ m₀ * L ^ m₀ * (l + 1) ^ L) *
            (2 * L) ^ (∑ r, m r)
          ≤ E ^ (N + 2) * P * E * (E ^ T * E ^ L) * E ^ T := by gcongr
        _ = P * E ^ (N + 3 + 2 * T + L) := by ring
    have hP0 : (P : ℝ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
    calc log (max ((((box N L).card * P * (m₀ + 1) * qBound L l m₀ *
          (2 * L) ^ (∑ r, m r) : ℕ)) : ℝ) 1)
        ≤ log (P * E ^ (N + 3 + 2 * T + L)) :=
          log_le_log (lt_max_of_lt_right one_pos) (max_le hx hPE)
      _ = _ := by
          rw [log_mul hP0 (pow_pos (by linarith) _).ne', log_pow]
          push_cast
          ring
  have hD : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  have h7 := mul_le_mul_of_nonneg_left h6 hD
  linarith

end Matveev.Baker.AlgData

end Mod_Matveev_Baker_LiouvilleBox

-- ============================================================================
-- Module: Matveev.Baker.Lemma4
-- ============================================================================
section Mod_Matveev_Baker_Lemma4

/-!
# Baker's Lemma 4 (extrapolation) with Baker's parameters

Blueprint B4. Baker's parameters are real powers of `h`; we take `h = t^k` with `k = 8n`, so that
they become integer powers of `t` (Baker only needs one sufficiently large `h`):

* `L = h^{2 − 1/(4n)} = t^{2k−2}` (the box `[0, L]^{N+2}`, `N = n − 1`),
* `R_J = h^{1 + J/(8n)} = t^{k+J}` (the points `1, …, R_J`),
* `S_J = ⌊h²/2^J⌋ = ⌊t^{2k}/2^J⌋` (the total orders),
* coefficients `|p(j)| ≤ e^{h³} = exp(t^{3k})`.

**Lemma 4** (`lemma4`): for `t` large enough (depending only on the data), if `f_m` vanishes at
`1, …, t^k` for all orders `≤ t^{2k}`, then it vanishes at `1, …, t^{k+J}` for all orders
`≤ ⌊t^{2k}/2^J⌋`, for every `J ≤ k²`.

The induction step (`lemma4_step`) applies `vanishes_step` with `ρ = t^{k+J+1}`,
`R = t^{k+J+2}`, multiplicity `s = ⌊t^{2k}/2^{J+1}⌋`, the size bound `norm_f_box_le_exp` and the
Liouville bound `log_norm_f_box_ge`. The numerics (`lemma4_numerics`): both bounds are
`O(t^{3k+J})`, while the Schwarz gain is `R_J · s · log((t−1)/2) ≫ t^{3k+J} log t`.
-/

open Real Filter Height Metric

namespace Matveev.Baker

/-- **The numerical heart of Lemma 4.** With `x ≥ 1`, `L = x^{2k−2}`, `0 ≤ T ≤ x^{2k}`,
`l ≤ x^{k+J+1}`, `log P ≤ x^{3k}` and `Λ = log(4B² · 2x^{3k+J})`, the sum of the
logarithmic size bound and the Liouville bound is at most a constant times `x^{3k+J}`. -/
lemma lemma4_numerics {N k J : ℕ} (hk : 1 ≤ k) {x B Dd L T l P : ℝ} (hx : 1 ≤ x) (hB : 1 ≤ B)
    (hD : 0 ≤ Dd) (hL : L = x ^ (2 * k - 2)) (hT0 : 0 ≤ T) (hT : T ≤ x ^ (2 * k))
    (hl : l ≤ x ^ (k + J + 1)) (hP : log P ≤ x ^ (3 * k)) :
    ((N : ℝ) + 3 + 2 * T + L) * log (4 * B ^ 2 * (2 * x ^ (3 * k + J))) + log P +
        2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 * x ^ (k + J + 2) +
      (2 * T * B + Dd * (((N : ℝ) + 3 + 2 * T + L) * log (4 * B ^ 2 * (2 * x ^ (3 * k + J))) +
        log P) + l * L * ((N : ℝ) + 1) * B) ≤
      ((1 + Dd) * (((N : ℝ) + 6) * (8 * B ^ 2 + ((3 * k + J : ℕ) : ℝ)) + 1) +
        4 * ((N : ℝ) + 1) * B ^ 2 + 2 * B + ((N : ℝ) + 1) * B) * x ^ (3 * k + J) := by
  set e := 3 * k + J with he
  set Λ := log (4 * B ^ 2 * (2 * x ^ e)) with hΛ_def
  set A := (N : ℝ) + 3 + 2 * T + L with hA_def
  have hx0 : 0 ≤ x := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b h ↦ pow_le_pow_right₀ hx h
  have hpow1 : ∀ a : ℕ, 1 ≤ x ^ a := fun a ↦ one_le_pow₀ hx
  have hL0 : 0 ≤ L := hL ▸ pow_nonneg hx0 _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- `Λ ≤ (8B² + e) x`
  have hΛ0 : 0 ≤ Λ := log_nonneg (by nlinarith [hpow1 e, one_le_pow₀ hB (n := 2)])
  have hΛ : Λ ≤ (8 * B ^ 2 + e) * x := by
    rw [hΛ_def, show 4 * B ^ 2 * (2 * x ^ e) = (8 * B ^ 2) * x ^ e by ring,
      log_mul (by positivity) (by have := hpow1 e; positivity), log_pow]
    have h1 : log (8 * B ^ 2) ≤ 8 * B ^ 2 := log_le_self (by positivity)
    have h3 : (e : ℝ) * log x ≤ e * x :=
      mul_le_mul_of_nonneg_left (log_le_self hx0) (Nat.cast_nonneg _)
    have h4 : 8 * B ^ 2 ≤ 8 * B ^ 2 * x := le_mul_of_one_le_right (by positivity) hx
    nlinarith
  -- `A = N + 3 + 2T + L ≤ (N + 6) x^{2k}`
  have hA : A ≤ ((N : ℝ) + 6) * x ^ (2 * k) := by
    have h1 := hpow1 (2 * k)
    have h2 : L ≤ x ^ (2 * k) := hL ▸ hmono _ _ (by omega)
    nlinarith
  have hA0 : 0 ≤ A := by positivity
  have p1 : A * Λ ≤ ((N : ℝ) + 6) * (8 * B ^ 2 + e) * x ^ e := by
    calc A * Λ ≤ (((N : ℝ) + 6) * x ^ (2 * k)) * ((8 * B ^ 2 + e) * x) :=
          mul_le_mul hA hΛ hΛ0 (by positivity)
      _ = ((N : ℝ) + 6) * (8 * B ^ 2 + e) * x ^ (2 * k + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ _ (by omega)) (by positivity)
  have p2 : log P ≤ x ^ e := hP.trans (hmono _ _ (by omega))
  have p3 : (L + 1) * x ^ (k + J + 2) ≤ 2 * x ^ e := by
    have h1 : L + 1 ≤ 2 * x ^ (2 * k - 2) := by rw [hL]; linarith [hpow1 (2 * k - 2)]
    calc (L + 1) * x ^ (k + J + 2) ≤ 2 * x ^ (2 * k - 2) * x ^ (k + J + 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * x ^ e := by rw [mul_assoc, ← pow_add]; congr 2; omega
  have p4 : T ≤ x ^ e := hT.trans (hmono _ _ (by omega))
  have p5 : l * L ≤ x ^ e := by
    calc l * L ≤ x ^ (k + J + 1) * x ^ (2 * k - 2) := by
          rw [hL]; exact mul_le_mul_of_nonneg_right hl (pow_nonneg hx0 _)
      _ = x ^ (3 * k + J - 1) := by rw [← pow_add]; congr 1; omega
      _ ≤ x ^ e := hmono _ _ (by omega)
  have h1D : 0 ≤ 1 + Dd := by linarith
  calc A * Λ + log P + 2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 * x ^ (k + J + 2) +
        (2 * T * B + Dd * (A * Λ + log P) + l * L * ((N : ℝ) + 1) * B)
      = (1 + Dd) * (A * Λ) + (1 + Dd) * log P +
          2 * ((N : ℝ) + 1) * B ^ 2 * ((L + 1) * x ^ (k + J + 2)) + 2 * B * T +
          ((N : ℝ) + 1) * B * (l * L) := by ring
    _ ≤ (1 + Dd) * (((N : ℝ) + 6) * (8 * B ^ 2 + e) * x ^ e) + (1 + Dd) * x ^ e +
          2 * ((N : ℝ) + 1) * B ^ 2 * (2 * x ^ e) + 2 * B * x ^ e +
          ((N : ℝ) + 1) * B * x ^ e :=
        add_le_add (add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left p1 h1D) (mul_le_mul_of_nonneg_left p2 h1D))
          (mul_le_mul_of_nonneg_left p3 (by positivity)))
          (mul_le_mul_of_nonneg_left p4 (by positivity)))
          (mul_le_mul_of_nonneg_left p5 (by positivity))
    _ = _ := by ring

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}

/-- **Baker's Lemma 4, one step, with Baker's parameters.** For `t` large enough, if `f_m`
vanishes at `1, …, t^{k+J}` for all orders `≤ ⌊t^{2k}/2^J⌋`, then it vanishes at
`1, …, t^{k+J+1}` for all orders `≤ ⌊t^{2k}/2^{J+1}⌋`. -/
theorem lemma4_step (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {k : ℕ} (hk : 1 ≤ k) (J : ℕ) {B : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, logHeight₁ (A.α r) ≤ B) (hαn : logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, logHeight₁ (A.β r) ≤ B) (hβ₀ : logHeight₁ A.β₀ ≤ B) :
    ∀ᶠ t : ℕ in atTop, ∀ p : Idx N → ℤ,
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) →
      (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) (t ^ (k + J))
        (t ^ (2 * k) / 2 ^ J) →
      (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) (t ^ (k + J + 1))
        (t ^ (2 * k) / 2 ^ (J + 1)) := by
  set Dd : ℝ := ((Module.finrank ℚ K : ℕ) : ℝ) with hDd
  set C : ℝ := (1 + Dd) * (((N : ℝ) + 6) * (8 * B ^ 2 + ((3 * k + J : ℕ) : ℝ)) + 1) +
    4 * ((N : ℝ) + 1) * B ^ 2 + 2 * B + ((N : ℝ) + 1) * B with hC
  have hev1 : ∀ᶠ t : ℕ in atTop, 2 ^ (J + 2) ≤ t := eventually_ge_atTop _
  have hev2 : ∀ᶠ t : ℕ in atTop, 4 ≤ t := eventually_ge_atTop _
  have hev3 : ∀ᶠ t : ℕ in atTop, 2 * exp (2 ^ (J + 2) * C) + 1 < (t : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [hev1, hev2, hev3] with t ht1 ht2 ht3
  intro p hp hvan
  have hD : 0 ≤ Dd := Nat.cast_nonneg _
  have hB0 : 0 ≤ B := by linarith
  set x : ℝ := ((t : ℕ) : ℝ) with hx_def
  have hx4 : 4 ≤ x := by rw [hx_def]; exact_mod_cast ht2
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b h ↦ pow_le_pow_right₀ hx1 h
  have hpow1 : ∀ a : ℕ, 1 ≤ x ^ a := fun a ↦ one_le_pow₀ hx1
  -- the coefficient bound
  set Pn : ℕ := ⌊exp (x ^ (3 * k))⌋₊ with hPn
  have hPn1 : 1 ≤ Pn := Nat.le_floor (by simpa using one_le_exp (by positivity))
  have hPnle : (Pn : ℝ) ≤ exp (x ^ (3 * k)) := Nat.floor_le (exp_pos _).le
  have hPn0 : (0 : ℝ) < Pn := by exact_mod_cast hPn1
  have hlogP : log Pn ≤ x ^ (3 * k) := by
    simpa using log_le_log hPn0 hPnle
  have hpP : ∀ j ∈ box N (t ^ (2 * k - 2)), (p j).natAbs ≤ Pn :=
    fun j hj ↦ Nat.le_floor (hp j hj)
  -- the parameters
  set e := 3 * k + J with he
  set X : ℝ := 2 * x ^ e with hX
  have hLcast : ((t ^ (2 * k - 2) : ℕ) : ℝ) = x ^ (2 * k - 2) := by push_cast; rfl
  have hscast_le : ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) ≤ x ^ (2 * k) := by
    have : t ^ (2 * k) / 2 ^ (J + 1) ≤ t ^ (2 * k) := Nat.div_le_self _ _
    have h' : ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) ≤ ((t ^ (2 * k) : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [hx_def]; simpa using h'
  have hLX : ((t ^ (2 * k - 2) : ℕ) : ℝ) + 1 ≤ X := by
    rw [hLcast, hX]; linarith [hmono (2 * k - 2) e (by omega), hpow1 e]
  have hTX : ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) + 1 ≤ X := by
    rw [hX]; linarith [hmono (2 * k) e (by omega), hpow1 e]
  have hRX : x ^ (k + J + 2) ≤ X := by
    rw [hX]; linarith [hmono (k + J + 2) e (by omega), hpow1 e]
  -- the lower bound for `s = ⌊t^{2k}/2^{J+1}⌋`
  have hs_lower : x ^ (2 * k) / 2 ^ (J + 2) ≤ ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) := by
    have h1 := Nat.lt_mul_div_succ (b := 2 ^ (J + 1)) (t ^ (2 * k)) (by positivity)
    have h2 : 2 * 2 ^ (J + 1) ≤ t ^ (2 * k) := by
      calc 2 * 2 ^ (J + 1) = 2 ^ (J + 2) := by ring
        _ ≤ t := ht1
        _ ≤ t ^ (2 * k) := Nat.le_self_pow (by omega) t
    have h1' : (x ^ (2 * k)) < 2 ^ (J + 1) * (((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) + 1) := by
      rw [hx_def]; exact_mod_cast h1
    have h2' : 2 * 2 ^ (J + 1) ≤ x ^ (2 * k) := by rw [hx_def]; exact_mod_cast h2
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ (J + 2) = 2 * 2 ^ (J + 1) := by ring
    rw [this]
    nlinarith
  -- `Lg = log((x−1)/2) > 2^{J+2} C`
  set Lg := log ((x - 1) / 2) with hLg_def
  have hLg : 2 ^ (J + 2) * C < Lg := by
    rw [hLg_def, ← log_exp (2 ^ (J + 2) * C)]
    exact log_lt_log (exp_pos _) (by linarith)
  have hC0 : 0 ≤ C := by positivity
  have hLg0 : 0 ≤ Lg := (by positivity : (0 : ℝ) ≤ 2 ^ (J + 2) * C).trans hLg.le
  refine Data.vanishes_step hvan (s := t ^ (2 * k) / 2 ^ (J + 1)) ?_ (ρ := x ^ (k + J + 1))
    (R := x ^ (k + J + 2))
    (M := exp ((N + 3 + 2 * ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) +
      ((t ^ (2 * k - 2) : ℕ) : ℝ)) * log (4 * B ^ 2 * X) + log Pn +
        2 * (N + 1) * (((t ^ (2 * k - 2) : ℕ) : ℝ) + 1) * B ^ 2 * x ^ (k + J + 2)))
    (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [pow_succ, ← Nat.div_div_eq_div_mul]
    omega
  · push_cast; exact hmono _ _ (by omega)
  · push_cast; exact le_rfl
  · have h := pow_pos hx0 (k + J + 1)
    rw [show x ^ (k + J + 2) = x ^ (k + J + 1) * x from pow_succ _ _]
    nlinarith
  · refine one_le_exp (add_nonneg (add_nonneg (mul_nonneg (by positivity)
      (log_nonneg (by nlinarith [hpow1 e, one_le_pow₀ hB (n := 2)]))) (log_nonneg (by
        exact_mod_cast hPn1))) (by positivity))
  · intro m₀ m hm z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact (A.toData σ ℓ).norm_f_box_le_exp hB hβc hβ₀c hℓc _ hPn0
      (fun j hj ↦ by
        rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
        exact_mod_cast hpP j hj) hm (hpow1 _) hLX hTX hRX hz
  · intro l hl0 hl1 m₀ m hm hf
    have hlX : (l : ℝ) + 1 ≤ X := by
      have : (l : ℝ) ≤ x ^ (k + J + 1) := by rw [hx_def]; exact_mod_cast hl1
      rw [hX]; linarith [hmono (k + J + 1) e (by omega), hpow1 e]
    have hV := log_norm_f_box_ge hℓ hℓn hrel hB hlogℓ hα hαn hβ hβ₀ Pn hPn1 p hpP hLX hTX hlX
      hm hf
    have hnum := lemma4_numerics (N := N) (J := J) hk hx1 hB hD hLcast
      (Nat.cast_nonneg _) hscast_le (l := (l : ℝ)) (by rw [hx_def]; exact_mod_cast hl1) hlogP
    -- the gain
    have hgain : C * x ^ e < ((t ^ (k + J) * (t ^ (2 * k) / 2 ^ (J + 1)) : ℕ) : ℝ) * Lg := by
      have hxe : x ^ (k + J) * x ^ (2 * k) = x ^ e := by rw [← pow_add]; congr 1; omega
      calc C * x ^ e < x ^ e * Lg / 2 ^ (J + 2) := by
            rw [lt_div_iff₀ (by positivity)]
            have := mul_lt_mul_of_pos_left hLg (pow_pos hx0 e)
            calc C * x ^ e * 2 ^ (J + 2) = x ^ e * (2 ^ (J + 2) * C) := by ring
              _ < x ^ e * Lg := this
        _ = x ^ (k + J) * (x ^ (2 * k) / 2 ^ (J + 2)) * Lg := by rw [← hxe]; ring
        _ ≤ x ^ (k + J) * ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) * Lg := by gcongr
        _ = _ := by rw [hx_def]; push_cast; ring
    have hq : 2 * x ^ (k + J + 1) / (x ^ (k + J + 2) - x ^ (k + J + 1)) = exp (-Lg) := by
      rw [exp_neg, hLg_def, exp_log (by linarith)]
      have : x ^ (k + J + 2) - x ^ (k + J + 1) = x ^ (k + J + 1) * (x - 1) := by ring
      rw [this]
      field_simp
    rw [hq, ← exp_nat_mul, ← exp_add]
    refine lt_of_lt_of_eq (exp_lt_exp.mpr ?_) (exp_log (norm_pos_iff.mpr hf))
    simp only [hX, he, hDd] at hV hnum hgain ⊢
    linarith

/-- **Baker's Lemma 4** (with `h = t^k`, `k = 8n` in Baker's application). Let `B ≥ 1` bound
the data: `|σ β_r|, |σ β₀|, |ℓ_r|, |log|ℓ_r||` and the heights `h(α_r), h(αₙ), h(β_r), h(β₀)`.
Then for every large enough `t`: if `p` has `|p(j)| ≤ exp(t^{3k})` on the box `[0, t^{2k−2}]^{N+2}`
and `f_m` vanishes at `1, …, t^k` for all orders `≤ t^{2k}` (Baker's Lemma 2), then for every
`J ≤ k²`, `f_m` vanishes at `1, …, t^{k+J}` for all orders `≤ ⌊t^{2k}/2^J⌋`. -/
theorem lemma4 (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {k : ℕ} (hk : 1 ≤ k) {B : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, logHeight₁ (A.α r) ≤ B) (hαn : logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, logHeight₁ (A.β r) ≤ B) (hβ₀ : logHeight₁ A.β₀ ≤ B) :
    ∀ᶠ t : ℕ in atTop, ∀ p : Idx N → ℤ,
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) →
      (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) (t ^ k)
        (t ^ (2 * k)) →
      ∀ J ≤ k ^ 2, (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ))
        (t ^ (k + J)) (t ^ (2 * k) / 2 ^ J) := by
  have h := (eventually_all_finset (Finset.range (k ^ 2))).mpr fun J _ ↦
    lemma4_step hℓ hℓn hrel hk J hB hβc hβ₀c hℓc hlogℓ hα hαn hβ hβ₀
  filter_upwards [h] with t ht p hp h0
  exact Data.vanishes_of_steps (fun J ↦ t ^ (k + J)) (fun J ↦ t ^ (2 * k) / 2 ^ J)
    (by simpa using h0) (fun K hK ↦ ht K (Finset.mem_range.mpr hK) p hp)

end AlgData

end Matveev.Baker

end Mod_Matveev_Baker_Lemma4

-- ============================================================================
-- Module: Matveev.Siegel
-- ============================================================================
section Mod_Matveev_Siegel

/-!
# Siegel's lemma with rational integer unknowns over a number field

Let `K` be a number field of degree `D = [K : ℚ]`, and let `a : α → β → 𝓞 K` be a system
of `M = #α` linear equations in `N = #β` unknowns with algebraic integer coefficients
whose houses are bounded by `A`. If `M * D < N`, then there is a nonzero vector of
*rational integers* `x : β → ℤ` with `∑ j, a i j * x j = 0` for every `i` and
`|x j| ≤ (N * max 1 (C_K * A)) ^ (M * D / (N - M * D))`,
where `C_K = Matveev.siegelConst K` depends only on `K` (through the fixed integral basis
`NumberField.RingOfIntegers.basis K`).

This is the form needed in Baker's construction of the auxiliary function, where the
coefficients `p(λ)` must be rational integers.

The proof expands each coefficient in the integral basis: every equation over `𝓞 K`
becomes `D` equations over `ℤ`, whose coefficients are bounded by
`NumberField.house.basis_repr_norm_le_const_mul_house`, and then applies
`Int.Matrix.exists_ne_zero_int_vec_norm_le`.
-/

open NumberField Module Matrix Finset

namespace Matveev

variable (K : Type*) [Field K] [NumberField K]

local instance {m n α : Type*} [SeminormedAddCommGroup α] [Fintype m] [Fintype n] :
    SeminormedAddCommGroup (Matrix m n α) := Matrix.seminormedAddCommGroup

/-- There is a constant bounding the coordinates of an algebraic integer in the integral
basis `RingOfIntegers.basis K` by its house. -/
theorem exists_abs_basis_repr_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : 𝓞 K) (k : Free.ChooseBasisIndex ℤ (𝓞 K)),
      |((RingOfIntegers.basis K).repr x k : ℝ)| ≤ C * house (x : K) := by
  classical
  have remark := NumberField.house.basis_repr_norm_le_const_mul_house K
  simp only [Basis.repr_reindex, Finsupp.mapDomain_equiv_apply, Equiv.symm_symm,
    integralBasis_repr_apply, algebraMap_int_eq, eq_intCast, Rat.cast_intCast,
    Complex.norm_intCast] at remark
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ (x : 𝓞 K) i,
      |((RingOfIntegers.basis K).repr x (NumberField.equivReindex K i) : ℝ)| ≤
        C * house (algebraMap (𝓞 K) K x) := ⟨_, remark⟩
  refine ⟨max C 1, by positivity, fun x k => ?_⟩
  have := hC x ((NumberField.equivReindex K).symm k)
  simp only [Equiv.apply_symm_apply] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (house_nonneg _))

/-- A constant `C_K > 0`, depending only on `K` (and the integral basis
`RingOfIntegers.basis K`), such that every coordinate of `x : 𝓞 K` in that basis is at most
`C_K * house x` in absolute value. -/
noncomputable def siegelConst : ℝ := Classical.choose (exists_abs_basis_repr_le K)

theorem siegelConst_pos : 0 < siegelConst K :=
  (Classical.choose_spec (exists_abs_basis_repr_le K)).1

theorem abs_basis_repr_le (x : 𝓞 K) (k : Free.ChooseBasisIndex ℤ (𝓞 K)) :
    |((RingOfIntegers.basis K).repr x k : ℝ)| ≤ siegelConst K * house (x : K) :=
  (Classical.choose_spec (exists_abs_basis_repr_le K)).2 x k

/-- **Siegel's lemma** with rational integer unknowns and coefficients in `𝓞 K`.
With `M = #α` equations, `N = #β` unknowns, `D = [K : ℚ]` and `M * D < N`, assume every coefficient `a i j` has house
at most `A`; then there is a
nonzero `x : β → ℤ` with `∑ j, a i j * x j = 0` for all `i` and
`|x j| ≤ (N * max 1 (C_K * A)) ^ (M * D / (N - M * D))`. -/
theorem exists_ne_zero_int_vec_sum_eq_zero {α β : Type*} [Fintype α] [Fintype β]
    (a : α → β → 𝓞 K) {A : ℝ} (hA : ∀ i j, house (a i j : K) ≤ A)
    (hMN : Fintype.card α * finrank ℚ K < Fintype.card β) :
    ∃ x : β → ℤ, x ≠ 0 ∧ (∀ i, ∑ j, (a i j : K) * x j = 0) ∧
      ∀ j, (|x j| : ℝ) ≤ ((Fintype.card β : ℝ) * max 1 (siegelConst K * A)) ^
        (((Fintype.card α * finrank ℚ K : ℕ) : ℝ) /
          ((Fintype.card β : ℝ) - (Fintype.card α * finrank ℚ K : ℕ))) := by
  classical
  let b := RingOfIntegers.basis K
  have hN : 0 < Fintype.card β := lt_of_le_of_lt (Nat.zero_le _) hMN
  have hcard : Fintype.card (α × Free.ChooseBasisIndex ℤ (𝓞 K)) = Fintype.card α * finrank ℚ K := by
    rw [Fintype.card_prod, ← finrank_eq_card_basis b, RingOfIntegers.rank]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hM | hM
  · -- no equations: take a standard basis vector
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hM
    obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hN
    refine ⟨Pi.single j₀ 1, ?_, fun i => isEmptyElim i, fun j => ?_⟩
    · intro h
      have := congrFun h j₀
      simp at this
    · simp only [hM, zero_mul, Nat.cast_zero, zero_div, Real.rpow_zero]
      by_cases hj : j = j₀
      · subst hj; simp
      · simp [hj]
  · let B : Matrix (α × Free.ChooseBasisIndex ℤ (𝓞 K)) β ℤ := fun p j => b.repr (a p.1 j) p.2
    obtain ⟨t, ht0, htB, htn⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le B
      (by rw [hcard]; exact hMN) (by rw [hcard]; exact Nat.mul_pos hM finrank_pos)
    rw [hcard] at htn
    refine ⟨t, ht0, fun i => ?_, fun j => ?_⟩
    · have h1 : ∑ j, t j • a i j = 0 := by
        apply b.repr.injective
        ext k
        have := congrFun htB (i, k)
        simp only [mulVec, dotProduct, Pi.zero_apply, B] at this
        rw [map_sum, Finsupp.finsetSum_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply,
          ← this]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      have h2 := congrArg (algebraMap (𝓞 K) K) h1
      simp only [map_sum, map_zsmul, map_zero] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [zsmul_eq_mul, mul_comm]
    · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hM
      obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hN
      have hA0 : 0 ≤ A := (house_nonneg _).trans (hA i₀ j₀)
      have hCA : 0 ≤ siegelConst K * A := mul_nonneg (siegelConst_pos K).le hA0
      have hB : ‖B‖ ≤ siegelConst K * A := by
        rw [Matrix.norm_le_iff hCA]
        intro p j
        rw [Int.norm_eq_abs]
        change |((b.repr (a p.1 j) p.2 : ℤ) : ℝ)| ≤ _
        exact (abs_basis_repr_le K (a p.1 j) p.2).trans
          (mul_le_mul_of_nonneg_left (hA p.1 j) (siegelConst_pos K).le)
      have he : 0 ≤ (((Fintype.card α * finrank ℚ K : ℕ) : ℝ) /
          ((Fintype.card β : ℝ) - (Fintype.card α * finrank ℚ K : ℕ))) := by
        apply div_nonneg (Nat.cast_nonneg _)
        rw [sub_nonneg]
        exact_mod_cast hMN.le
      calc (|t j| : ℝ) = ‖t j‖ := (Int.norm_eq_abs _).symm
        _ ≤ ‖t‖ := norm_le_pi_norm t j
        _ ≤ _ := htn
        _ ≤ _ := by
          apply Real.rpow_le_rpow (by positivity) _ he
          gcongr

end Matveev

end Mod_Matveev_Siegel

-- ============================================================================
-- Module: Matveev.Baker.Lemma2
-- ============================================================================
section Mod_Matveev_Baker_Lemma2

/-!
# Baker's Lemma 2: construction of the auxiliary function

Blueprint B2. We look for integers `p(j)`, `j ∈ [0, L]^{N+2}` (`box N L`), not all zero, such
that `f_{m₀, m}(l) = 0` for all integers `1 ≤ l ≤ R` and all orders `m₀ + Σ m ≤ T`. Since
`f_{m₀, m}(l) = (∏ ℓ_r^{m_r}) σ(ξ)` with `ξ = Σ_j p(j) τ_j`, it suffices that `ξ = 0`, a linear
system over `K` with one equation per row `(l, (m₀, m)) ∈ rows N R T`. Multiplying row
`(l, m₀, m)` by `δ^{m₀ + Σ m + (N+1) l L}` makes the coefficients algebraic integers with
house at most `houseBound` (`Baker/IntegralTerms.lean`), and Siegel's lemma
(`Matveev.exists_ne_zero_int_vec_sum_eq_zero`) solves the system as soon as there are more than
twice as many unknowns as `[K:ℚ] · #rows`.

* `exists_p_vanishes`: the explicit form;
* `lemma2`: Baker's parameters `L = t^{2k−2}`, `R = t^k`, `T = t^{2k}` (with `h = t^k`), giving
  `|p(j)| ≤ exp(t^{3k})` for large `t`, provided `k ≥ 2N + 5` (Baker: `k = 8n = 8(N+1)`). The
  output is exactly the hypothesis of `lemma4`.
-/

open NumberField Real Filter

namespace Matveev.Baker

/-- The orders `(m₀, m)` with `m₀ + Σ m ≤ T`. -/
def orders (N T : ℕ) : Finset (ℕ × (Fin N → ℕ)) :=
  (Finset.range (T + 1) ×ˢ Fintype.piFinset fun _ : Fin N ↦ Finset.range (T + 1)).filter
    fun mm ↦ mm.1 + ∑ r, mm.2 r ≤ T

lemma mem_orders {N T : ℕ} {mm : ℕ × (Fin N → ℕ)} :
    mm ∈ orders N T ↔ mm.1 + ∑ r, mm.2 r ≤ T := by
  simp only [orders, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, fun r ↦ ?_⟩, h⟩⟩
  have := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (mm.2 i)) (Finset.mem_univ r)
  omega

lemma card_orders_le (N T : ℕ) : (orders N T).card ≤ (T + 1) ^ (N + 1) := by
  refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
  rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_range,
    Finset.card_univ, Fintype.card_fin, pow_succ, mul_comm]

/-- The equations `(l, (m₀, m))` with `1 ≤ l ≤ R` and `m₀ + Σ m ≤ T`. -/
def rows (N R T : ℕ) : Finset (ℕ × ℕ × (Fin N → ℕ)) := Finset.Icc 1 R ×ˢ orders N T

lemma card_rows_le (N R T : ℕ) : (rows N R T).card ≤ R * (T + 1) ^ (N + 1) := by
  rw [rows, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.mul_le_mul_left _ (card_orders_le N T)

/-- A bound for the houses of all the rescaled coefficients of the system. -/
noncomputable def houseBound (N : ℕ) (G : ℝ) (L R T : ℕ) : ℝ :=
  (T + 1) * ((2 * (L + 1) * G) ^ T * (R + 1) ^ L) * (2 * (L + 1) * G) ^ T *
    G ^ ((N + 1) * (R * L))

lemma one_le_houseBound {N : ℕ} {G : ℝ} (hG : 1 ≤ G) (L R T : ℕ) : 1 ≤ houseBound N G L R T := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h2 : 1 ≤ 2 * ((L : ℝ) + 1) * G := by nlinarith
  have hT : (1 : ℝ) ≤ T + 1 := by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  have hR : (1 : ℝ) ≤ R + 1 := by linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  unfold houseBound
  refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hT (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2)
      (one_le_pow₀ hR))) (one_le_pow₀ h2)) (one_le_pow₀ hG)

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}

/-- **Baker's Lemma 2, explicit form.** Let `δ ≥ 1` be a common denominator of the data, with
the houses of `δ, δα_r, δαₙ, δβ_r, δβ₀` at most `G`. If `2 [K:ℚ] R (T+1)^{N+1} ≤ (L+1)^{N+2}`,
there are integers `p(j)`, not all zero on the box `[0, L]^{N+2}`, with
`|p(j)| ≤ (L+1)^{N+2} max(1, C_K · houseBound)`, such that `f_{m₀, m}(l) = 0` for `1 ≤ l ≤ R`
and `m₀ + Σ m ≤ T`. -/
theorem exists_p_vanishes (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {δ : ℕ} (hδ : 0 < δ) {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
    (iα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (iαn : IsIntegral ℤ ((δ : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
    (gα : ∀ r, house ((δ : K) * A.α r) ≤ G) (gαn : house ((δ : K) * A.αn) ≤ G)
    (gβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (gβ₀ : house ((δ : K) * A.β₀) ≤ G)
    (L R T : ℕ)
    (hcount : 2 * (R * (T + 1) ^ (N + 1) * Module.finrank ℚ K) ≤ (L + 1) ^ (N + 2)) :
    ∃ p : Idx N → ℤ, (∃ j ∈ box N L, p j ≠ 0) ∧
      (∀ j, (|p j| : ℝ) ≤ ((L : ℝ) + 1) ^ (N + 2) *
        max 1 (siegelConst K * houseBound N G L R T)) ∧
      (A.toData σ ℓ).Vanishes (box N L) (fun j ↦ (p j : ℂ)) R T := by
  classical
  -- the linear system
  let a : rows N R T → box N L → 𝓞 K := fun i j ↦
    ⟨(scale δ L i.1.1 i.1.2.1 i.1.2.2 : K) * A.τ j.1 i.1.2.1 i.1.2.2 i.1.1,
      A.isIntegral_scale_mul_τ iα iαn iβ iβ₀ i.1.1 i.1.2.1 i.1.2.2 j.2⟩
  have hA : ∀ i j, house (a i j : K) ≤ houseBound N G L R T := by
    rintro ⟨⟨l, m₀, m⟩, hi⟩ ⟨j, hj⟩
    obtain ⟨hl, hm⟩ := Finset.mem_product.mp hi
    rw [Finset.mem_Icc] at hl
    have hm' := mem_orders.mp hm
    simp only at hm'
    have hG0 : 0 ≤ G := by linarith
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have h2 : 1 ≤ 2 * ((L : ℝ) + 1) * G := by nlinarith
    refine (A.house_scale_mul_τ_le hG hδG gα gαn gβ gβ₀ hj l m₀ m).trans ?_
    unfold houseBound
    have e1 : ((m₀ : ℝ) + 1) ≤ T + 1 := by exact_mod_cast (by omega : m₀ + 1 ≤ T + 1)
    have e2 : (2 * ((L : ℝ) + 1) * G) ^ m₀ ≤ (2 * ((L : ℝ) + 1) * G) ^ T :=
      pow_le_pow_right₀ h2 (by omega)
    have e3 : ((l : ℝ) + 1) ^ L ≤ ((R : ℝ) + 1) ^ L := by
      gcongr; exact_mod_cast hl.2
    have e4 : (2 * ((L : ℝ) + 1) * G) ^ (∑ r, m r) ≤ (2 * ((L : ℝ) + 1) * G) ^ T :=
      pow_le_pow_right₀ h2 (by omega)
    have e5 : G ^ ((N + 1) * (l * L)) ≤ G ^ ((N + 1) * (R * L)) :=
      pow_le_pow_right₀ hG (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl.2))
    gcongr
  -- counting
  set D := Module.finrank ℚ K
  have hcardα : Fintype.card (rows N R T) ≤ R * (T + 1) ^ (N + 1) := by
    rw [Fintype.card_coe]; exact card_rows_le N R T
  have hcardβ : Fintype.card (box N L) = (L + 1) ^ (N + 2) := by
    rw [Fintype.card_coe, card_box]
  have hMD : 2 * (Fintype.card (rows N R T) * D) ≤ Fintype.card (box N L) := by
    rw [hcardβ]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right D hcardα)).trans hcount
  have hNu : 1 ≤ Fintype.card (box N L) := by rw [hcardβ]; exact Nat.one_le_pow _ _ (by omega)
  have hlt : Fintype.card (rows N R T) * D < Fintype.card (box N L) := by
    generalize Fintype.card (rows N R T) * D = MD at hMD
    omega
  obtain ⟨x, hx0, hxsol, hxbd⟩ := exists_ne_zero_int_vec_sum_eq_zero K a hA hlt
  let p : Idx N → ℤ := fun j ↦ if h : j ∈ box N L then x ⟨j, h⟩ else 0
  have hpx : ∀ j : box N L, p j = x j := fun j ↦ by simp [p, j.2]
  refine ⟨p, ?_, ?_, ?_⟩
  · -- `p` is not zero on the box
    by_contra h
    push Not at h
    exact hx0 (funext fun j ↦ by rw [← hpx j]; exact h j j.2)
  · -- the bound
    intro j
    have hbase : 1 ≤ (Fintype.card (box N L) : ℝ) * max 1 (siegelConst K * houseBound N G L R T) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hNu) (le_max_left _ _)
    have hexp : ((Fintype.card (rows N R T) * D : ℕ) : ℝ) /
        ((Fintype.card (box N L) : ℝ) - (Fintype.card (rows N R T) * D : ℕ)) ≤ 1 := by
      have h1 : ((2 * (Fintype.card (rows N R T) * D) : ℕ) : ℝ) ≤ Fintype.card (box N L) := by
        exact_mod_cast hMD
      have h2 : ((Fintype.card (rows N R T) * D : ℕ) : ℝ) < Fintype.card (box N L) := by
        exact_mod_cast hlt
      rw [div_le_one (by linarith)]
      push_cast at h1 ⊢
      linarith
    have hbd : ((Fintype.card (box N L) : ℝ) * max 1 (siegelConst K * houseBound N G L R T)) ^
        (((Fintype.card (rows N R T) * D : ℕ) : ℝ) /
          ((Fintype.card (box N L) : ℝ) - (Fintype.card (rows N R T) * D : ℕ))) ≤
        (Fintype.card (box N L) : ℝ) * max 1 (siegelConst K * houseBound N G L R T) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hbase hexp
    rw [hcardβ] at hbd
    push_cast at hbd
    by_cases hj : j ∈ box N L
    · rw [hpx ⟨j, hj⟩]
      exact (hxbd ⟨j, hj⟩).trans (by rw [hcardβ] at *; push_cast at *; exact hbd)
    · simp only [p, hj, dite_false, Int.cast_zero, abs_zero]
      exact (by positivity : (0 : ℝ) ≤ 1).trans (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])) (le_max_left _ _))
  · -- the vanishing
    intro l hl1 hlR m₀ m hm
    have hi : (l, m₀, m) ∈ rows N R T :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hl1, hlR⟩, mem_orders.mpr hm⟩
    have hrow := hxsol ⟨(l, m₀, m), hi⟩
    have hscale : (scale δ L l m₀ m : K) ≠ 0 := by
      rw [scale, Nat.cast_pow]; exact pow_ne_zero _ (by exact_mod_cast hδ.ne')
    have hξ : A.ξ (box N L) p m₀ m l = 0 := by
      have : (scale δ L l m₀ m : K) * A.ξ (box N L) p m₀ m l = 0 := by
        rw [← hrow, ξ, Finset.mul_sum, ← Finset.sum_coe_sort (box N L)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [a, hpx j]
        change _ = ((scale δ L l m₀ m : K) * A.τ j m₀ m l) * (x j : K)
        ring
      exact (mul_eq_zero.mp this).resolve_left hscale
    rw [f_natCast hℓ hℓn hrel, hξ, map_zero, mul_zero]

end AlgData

/-- The exponent count behind Baker's choice `L = h^{2 − 1/(4n)}`: with `k ≥ 2N + 5`, the
`(t^{2k−2})^{N+2}` unknowns beat `t · t^k (t^{2k})^{N+1}`. -/
lemma lemma2_exponent {N k : ℕ} (hk : 2 * N + 5 ≤ k) :
    k + 2 * k * (N + 1) + 1 ≤ (2 * k - 2) * (N + 2) := by
  obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (k1 + 1) - 2 = 2 * k1 by omega]
  nlinarith

/-- **Counting for Lemma 2.** For `t ≥ 2^{N+2} D` and `k ≥ 2N + 5`:
`2 · t^k (t^{2k} + 1)^{N+1} D ≤ (t^{2k−2} + 1)^{N+2}`. -/
lemma lemma2_count {N k t D : ℕ} (hk : 2 * N + 5 ≤ k) (ht : 2 ^ (N + 2) * D ≤ t) (ht1 : 1 ≤ t) :
    2 * (t ^ k * (t ^ (2 * k) + 1) ^ (N + 1) * D) ≤ (t ^ (2 * k - 2) + 1) ^ (N + 2) := by
  have h1 : (t ^ (2 * k) + 1) ^ (N + 1) ≤ 2 ^ (N + 1) * t ^ (2 * k * (N + 1)) := by
    calc (t ^ (2 * k) + 1) ^ (N + 1) ≤ (2 * t ^ (2 * k)) ^ (N + 1) :=
          Nat.pow_le_pow_left (by have := Nat.one_le_pow (2 * k) t ht1; omega) _
      _ = 2 ^ (N + 1) * t ^ (2 * k * (N + 1)) := by rw [mul_pow, ← pow_mul]
  set E := k + 2 * k * (N + 1)
  calc 2 * (t ^ k * (t ^ (2 * k) + 1) ^ (N + 1) * D)
      ≤ 2 * (t ^ k * (2 ^ (N + 1) * t ^ (2 * k * (N + 1))) * D) := by gcongr
    _ = (2 ^ (N + 2) * D) * t ^ E := by rw [pow_add t k]; ring
    _ ≤ t * t ^ E := Nat.mul_le_mul_right _ ht
    _ = t ^ (E + 1) := by ring
    _ ≤ t ^ ((2 * k - 2) * (N + 2)) := Nat.pow_le_pow_right ht1 (lemma2_exponent hk)
    _ = (t ^ (2 * k - 2)) ^ (N + 2) := by rw [pow_mul]
    _ ≤ (t ^ (2 * k - 2) + 1) ^ (N + 2) := Nat.pow_le_pow_left (Nat.le_succ _) _

/-- The constant in `lemma2_numerics`. -/
noncomputable def lemma2Const (N k : ℕ) (G : ℝ) : ℝ :=
  ((N : ℝ) + 3) * (2 + 2 * k) + 2 * (4 * G + 2 * k) + (2 + k) + (N + 1) * G

/-- **Size of the coefficients for Lemma 2.** With `L = t^{2k−2}`, `R = t^k`, `T = t^{2k}` and
`k ≥ 2`: `(N+2) log(L+1) + log houseBound ≤ C t^{3k−1}`. -/
lemma lemma2_numerics {N k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) {G : ℝ} (hG : 1 ≤ G) :
    ((N : ℝ) + 2) * log (((t ^ (2 * k - 2) : ℕ) : ℝ) + 1) +
        log (houseBound N G (t ^ (2 * k - 2)) (t ^ k) (t ^ (2 * k))) ≤
      lemma2Const N k G * (t : ℝ) ^ (3 * k - 1) := by
  unfold lemma2Const
  set x : ℝ := (t : ℝ) with hx_def
  have hx : 1 ≤ x := by rw [hx_def]; exact_mod_cast ht
  have hx0 : 0 ≤ x := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b h ↦ pow_le_pow_right₀ hx h
  have hpow1 : ∀ a : ℕ, 1 ≤ x ^ a := fun a ↦ one_le_pow₀ hx
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlog : ∀ (c : ℝ) (a : ℕ), 1 ≤ c → log (c * x ^ a) ≤ c + a * x := fun c a hc ↦ by
    rw [log_mul (by positivity) (by have := hpow1 a; positivity), log_pow]
    have := mul_le_mul_of_nonneg_left (log_le_self hx0) (Nat.cast_nonneg a : (0 : ℝ) ≤ a)
    linarith [log_le_self (by linarith : (0 : ℝ) ≤ c)]
  have hcx : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d → c + d * x ≤ (c + d) * x := fun c d hc hd ↦ by nlinarith
  have hL : ((t ^ (2 * k - 2) : ℕ) : ℝ) = x ^ (2 * k - 2) := by push_cast; rfl
  have hR : ((t ^ k : ℕ) : ℝ) = x ^ k := by push_cast; rfl
  have hT : ((t ^ (2 * k) : ℕ) : ℝ) = x ^ (2 * k) := by push_cast; rfl
  have hLT : x ^ (2 * k - 2) ≤ x ^ (2 * k) := hmono _ _ (by omega)
  have hx3 : x ≤ x ^ (3 * k - 1) := by simpa using hmono 1 (3 * k - 1) (by omega)
  -- the logarithms of the bases
  have a1 : log (x ^ (2 * k - 2) + 1) ≤ (2 + 2 * k) * x := by
    refine (log_le_log (by positivity) (?_ : x ^ (2 * k - 2) + 1 ≤ 2 * x ^ (2 * k))).trans
      ((hlog 2 (2 * k) (by norm_num)).trans ?_)
    · linarith [hpow1 (2 * k)]
    · push_cast; exact hcx _ _ (by norm_num) (by positivity)
  have a2 : log (x ^ (2 * k) + 1) ≤ (2 + 2 * k) * x := by
    refine (log_le_log (by positivity) (?_ : x ^ (2 * k) + 1 ≤ 2 * x ^ (2 * k))).trans
      ((hlog 2 (2 * k) (by norm_num)).trans ?_)
    · linarith [hpow1 (2 * k)]
    · push_cast; exact hcx _ _ (by norm_num) (by positivity)
  have a3 : log (2 * (x ^ (2 * k - 2) + 1) * G) ≤ (4 * G + 2 * k) * x := by
    refine (log_le_log (by positivity) (?_ : 2 * (x ^ (2 * k - 2) + 1) * G ≤
      (4 * G) * x ^ (2 * k))).trans ((hlog (4 * G) (2 * k) (by linarith)).trans ?_)
    · nlinarith [hpow1 (2 * k)]
    · push_cast; exact hcx _ _ (by positivity) (by positivity)
  have a4 : log (x ^ k + 1) ≤ (2 + k) * x := by
    refine (log_le_log (by positivity) (?_ : x ^ k + 1 ≤ 2 * x ^ k)).trans
      ((hlog 2 k (by norm_num)).trans (hcx _ _ (by norm_num) hk0))
    linarith [hpow1 k]
  have a5 : log G ≤ G := log_le_self hG0
  -- the products
  have b1 : x ^ (2 * k) * log (2 * (x ^ (2 * k - 2) + 1) * G) ≤
      (4 * G + 2 * k) * x ^ (3 * k - 1) := by
    calc x ^ (2 * k) * log (2 * (x ^ (2 * k - 2) + 1) * G)
        ≤ x ^ (2 * k) * ((4 * G + 2 * k) * x) :=
          mul_le_mul_of_nonneg_left a3 (by positivity)
      _ = (4 * G + 2 * k) * x ^ (2 * k + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ _ (by omega)) (by positivity)
  have b2 : x ^ (2 * k - 2) * log (x ^ k + 1) ≤ (2 + k) * x ^ (3 * k - 1) := by
    calc x ^ (2 * k - 2) * log (x ^ k + 1) ≤ x ^ (2 * k - 2) * ((2 + k) * x) :=
          mul_le_mul_of_nonneg_left a4 (by positivity)
      _ = (2 + k) * x ^ (2 * k - 2 + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ _ (by omega)) (by positivity)
  have b3 : ((N : ℝ) + 1) * (x ^ k * x ^ (2 * k - 2)) * log G ≤
      (N + 1) * G * x ^ (3 * k - 1) := by
    have : x ^ k * x ^ (2 * k - 2) ≤ x ^ (3 * k - 1) := by
      rw [← pow_add]; exact hmono _ _ (by omega)
    calc ((N : ℝ) + 1) * (x ^ k * x ^ (2 * k - 2)) * log G
        ≤ ((N : ℝ) + 1) * x ^ (3 * k - 1) * G := by
          have := log_nonneg hG
          gcongr
      _ = _ := by ring
  have b4 : ((N : ℝ) + 2) * log (x ^ (2 * k - 2) + 1) + log (x ^ (2 * k) + 1) ≤
      ((N : ℝ) + 3) * (2 + 2 * k) * x ^ (3 * k - 1) := by
    have h1 : ((N : ℝ) + 2) * log (x ^ (2 * k - 2) + 1) ≤ ((N : ℝ) + 2) * ((2 + 2 * k) * x) :=
      mul_le_mul_of_nonneg_left a1 (by positivity)
    have h2 : (2 + 2 * (k : ℝ)) * x ≤ (2 + 2 * k) * x ^ (3 * k - 1) :=
      mul_le_mul_of_nonneg_left hx3 (by positivity)
    nlinarith
  -- the logarithm of the house bound
  have hH : log (houseBound N G (t ^ (2 * k - 2)) (t ^ k) (t ^ (2 * k))) =
      log (x ^ (2 * k) + 1) + (x ^ (2 * k) * log (2 * (x ^ (2 * k - 2) + 1) * G) +
        x ^ (2 * k - 2) * log (x ^ k + 1)) + x ^ (2 * k) * log (2 * (x ^ (2 * k - 2) + 1) * G) +
        ((N : ℝ) + 1) * (x ^ k * x ^ (2 * k - 2)) * log G := by
    have hb : 0 < 2 * (x ^ (2 * k - 2) + 1) * G := by positivity
    unfold houseBound
    rw [hL, hR, hT, log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow,
      log_pow, log_pow]
    push_cast
    ring
  rw [hH, hL]
  nlinarith

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}

/-- **Baker's Lemma 2** with Baker's parameters (`h = t^k`, `k ≥ 2N + 5`; Baker: `k = 8(N+1)`).
For every large enough `t` there are integers `p(j)`, not all zero on the box
`[0, t^{2k−2}]^{N+2}`, with `|p(j)| ≤ exp(t^{3k})`, such that `f_{m₀, m}(l) = 0` for
`1 ≤ l ≤ t^k` and `m₀ + Σ m ≤ t^{2k}`. This is exactly the hypothesis of `lemma4`. -/
theorem lemma2 (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {δ : ℕ} (hδ : 0 < δ) {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
    (iα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (iαn : IsIntegral ℤ ((δ : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
    (gα : ∀ r, house ((δ : K) * A.α r) ≤ G) (gαn : house ((δ : K) * A.αn) ≤ G)
    (gβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (gβ₀ : house ((δ : K) * A.β₀) ≤ G)
    {k : ℕ} (hk : 2 * N + 5 ≤ k) :
    ∀ᶠ t : ℕ in atTop, ∃ p : Idx N → ℤ, (∃ j ∈ box N (t ^ (2 * k - 2)), p j ≠ 0) ∧
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) ∧
      (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) (t ^ k)
        (t ^ (2 * k)) := by
  set D := Module.finrank ℚ K
  set c₀ := log (max 1 (siegelConst K)) with hc₀
  filter_upwards [eventually_ge_atTop (2 ^ (N + 2) * D), eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (lemma2Const N k G + c₀)] with t h1 h2 h3
  obtain ⟨p, hp0, hpb, hpv⟩ := exists_p_vanishes hℓ hℓn hrel hδ hG hδG iα iαn iβ iβ₀ gα gαn gβ
    gβ₀ (t ^ (2 * k - 2)) (t ^ k) (t ^ (2 * k)) (lemma2_count hk h1 h2)
  have hnum := lemma2_numerics (N := N) (by omega : 2 ≤ k) h2 hG
  refine ⟨p, hp0, fun j _ ↦ ?_, hpv⟩
  rw [Nat.cast_natAbs, Int.cast_abs]
  refine (hpb j).trans ?_
  have hH1 := one_le_houseBound (N := N) hG (t ^ (2 * k - 2)) (t ^ k) (t ^ (2 * k))
  generalize houseBound N G (t ^ (2 * k - 2)) (t ^ k) (t ^ (2 * k)) = H at hH1 hnum ⊢
  have hc₀0 : 0 ≤ c₀ := log_nonneg (le_max_left _ _)
  have hx : (1 : ℝ) ≤ t := by exact_mod_cast h2
  have hL1 : (1 : ℝ) ≤ ((t ^ (2 * k - 2) : ℕ) : ℝ) + 1 := by
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((t ^ (2 * k - 2) : ℕ) : ℝ))]
  have hmax : max 1 (siegelConst K * H) ≤ max 1 (siegelConst K) * H :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hH1)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  have hC₂0 : 0 ≤ lemma2Const N k G := by unfold lemma2Const; positivity
  have hpow : (1 : ℝ) ≤ (t : ℝ) ^ (3 * k - 1) := one_le_pow₀ hx
  have hfinal : lemma2Const N k G * (t : ℝ) ^ (3 * k - 1) + c₀ ≤ (t : ℝ) ^ (3 * k) := by
    have : (t : ℝ) ^ (3 * k) = (t : ℝ) * (t : ℝ) ^ (3 * k - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]
    nlinarith
  push_cast at hL1 ⊢
  rw [← exp_log (by positivity : (0 : ℝ) < ((t : ℝ) ^ (2 * k - 2) + 1) ^ (N + 2) *
    max 1 (siegelConst K * H))]
  refine exp_le_exp.mpr ?_
  rw [log_mul (by positivity) (by positivity), log_pow]
  have hlogmax : log (max 1 (siegelConst K * H)) ≤ c₀ + log H := by
    rw [hc₀, ← log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) hmax
  push_cast at hnum ⊢
  linarith

/-- **Lemmas 2 and 4 together** (Baker's parameters, `h = t^k`, `k ≥ 2N + 5`). For every large
enough `t` there are integers `p(j)`, not all zero on the box `[0, t^{2k−2}]^{N+2}`, with
`|p(j)| ≤ exp(t^{3k})`, such that for every `J ≤ k²`, `f_{m₀, m}(l) = 0` for `1 ≤ l ≤ t^{k+J}`
and `m₀ + Σ m ≤ ⌊t^{2k}/2^J⌋`. This is the input of Baker's Lemma 5. -/
theorem lemma2_lemma4 (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {δ : ℕ} (hδ : 0 < δ) {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
    (iα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (iαn : IsIntegral ℤ ((δ : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
    (gα : ∀ r, house ((δ : K) * A.α r) ≤ G) (gαn : house ((δ : K) * A.αn) ≤ G)
    (gβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (gβ₀ : house ((δ : K) * A.β₀) ≤ G)
    {B : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, Height.logHeight₁ (A.α r) ≤ B) (hαn : Height.logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, Height.logHeight₁ (A.β r) ≤ B) (hβ₀ : Height.logHeight₁ A.β₀ ≤ B)
    {k : ℕ} (hk : 2 * N + 5 ≤ k) :
    ∀ᶠ t : ℕ in atTop, ∃ p : Idx N → ℤ, (∃ j ∈ box N (t ^ (2 * k - 2)), p j ≠ 0) ∧
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) ∧
      ∀ J ≤ k ^ 2, (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ))
        (t ^ (k + J)) (t ^ (2 * k) / 2 ^ J) := by
  filter_upwards [lemma2 hℓ hℓn hrel hδ hG hδG iα iαn iβ iβ₀ gα gαn gβ gβ₀ hk,
    lemma4 hℓ hℓn hrel (by omega : 1 ≤ k) hB hβc hβ₀c hℓc hlogℓ hα hαn hβ hβ₀] with t h2 h4
  obtain ⟨p, hp0, hpb, hpv⟩ := h2
  exact ⟨p, hp0, hpb, h4 p hpb hpv⟩

end AlgData

end Matveev.Baker

end Mod_Matveev_Baker_Lemma2

-- ============================================================================
-- Module: Matveev.ExpPoly
-- ============================================================================
section Mod_Matveev_ExpPoly

/-!
# Exponential polynomials

Functions `z ↦ Σᵢ aᵢ z^{kᵢ} exp(wᵢ z)`, the shape of every auxiliary function in Baker's method
(roadmap M2.2; blueprint B3a). We record that they are entire, and give the trivial size bound
`|F(z)| ≤ Σ |aᵢ| |z|^{kᵢ} exp(|wᵢ| |z|)`. We also give the Cauchy estimate for derivatives of
entire functions in the form used by Baker's Lemma 5.
-/

open Metric

namespace Matveev

variable {ι : Type*}

/-- The exponential polynomial `z ↦ Σ_{i ∈ s} aᵢ z^{kᵢ} exp(wᵢ z)`. -/
noncomputable def expPoly (s : Finset ι) (a : ι → ℂ) (k : ι → ℕ) (w : ι → ℂ) : ℂ → ℂ :=
  fun z ↦ ∑ i ∈ s, a i * z ^ k i * Complex.exp (w i * z)

variable (s : Finset ι) (a : ι → ℂ) (k : ι → ℕ) (w : ι → ℂ)

lemma expPoly_apply (z : ℂ) :
    expPoly s a k w z = ∑ i ∈ s, a i * z ^ k i * Complex.exp (w i * z) := rfl

theorem differentiable_expPoly : Differentiable ℂ (expPoly s a k w) :=
  Differentiable.fun_sum fun _i _ ↦
    ((differentiable_const _).mul (differentiable_id.pow _)).mul
      ((differentiable_const _).mul differentiable_id).cexp

theorem analyticOnNhd_expPoly (U : Set ℂ) : AnalyticOnNhd ℂ (expPoly s a k w) U :=
  fun z _ ↦ (differentiable_expPoly s a k w).analyticAt z

/-- The trivial size bound for an exponential polynomial. -/
theorem norm_expPoly_le (z : ℂ) :
    ‖expPoly s a k w z‖ ≤ ∑ i ∈ s, ‖a i‖ * ‖z‖ ^ k i * Real.exp (‖w i‖ * ‖z‖) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp]
  gcongr
  exact (Complex.re_le_norm _).trans_eq (norm_mul _ _)

/-- The trivial size bound, uniformly on the disc `|z| ≤ R`. -/
theorem norm_expPoly_le_of_norm_le {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖expPoly s a k w z‖ ≤ ∑ i ∈ s, ‖a i‖ * R ^ k i * Real.exp (‖w i‖ * R) := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  refine (norm_expPoly_le s a k w z).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  gcongr

/-- **Cauchy's estimate** for an entire function: if `|f| ≤ C` on the circle `|z − c| = R`,
then `|f⁽ⁿ⁾(c)| ≤ n! C / Rⁿ`. -/
theorem norm_iteratedDeriv_le_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ)
    {c : ℂ} {R C : ℝ} (hR : 0 < R) (hC : ∀ z ∈ sphere c R, ‖f z‖ ≤ C) :
    ‖iteratedDeriv n f c‖ ≤ n.factorial * C / R ^ n :=
  Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hf.diffContOnCl hC

end Matveev

end Mod_Matveev_ExpPoly

-- ============================================================================
-- Module: Matveev.Baker.Lemma5
-- ============================================================================
section Mod_Matveev_Baker_Lemma5

/-!
# Baker's Lemma 5: the derivatives of `φ = f_0` at `0` are tiny

Blueprint B5 (Baker, Ch. 2, Lemma 5). Write `φ(z) = Φ(z, …, z) = f_{0, 0}(z)`. After Lemma 4 at
`J = k²` (`k = 8n`, `h = t^k`), `φ` vanishes to order `> S = ⌊t^{2k}/2^{k²}⌋` at each of
`1, …, X = t^{k+k²}`. The Schwarz lemma with multiplicities on the disc of radius `t X` gives
`|φ(w)| ≤ e^{U} (2/(t−1))^{X S}` for `|w| ≤ X`, and Cauchy's estimate on the unit circle gives,
for `0 ≤ j ≤ t^{k²} = h^{8n}`,

`|φ^{(j)}(0)| ≤ exp(−t^{k²}) = exp(−h^{8n})`

(`lemma5`). The gain `X S log((t−1)/2) ≥ t^{3k+k²} log((t−1)/2)/2^{k²+1}` beats the size bound,
`log j!` and `t^{k²}`, which are all `O(t^{3k+k²−1})` (`lemma5_numerics`).
-/

open Real Filter Metric NumberField

namespace Matveev.Baker

/-- The constant in `lemma5_numerics`. -/
noncomputable def lemma5Const (N k : ℕ) (B : ℝ) : ℝ :=
  k ^ 2 + (N + 4) * (8 * B ^ 2 + (k + k ^ 2 + 1)) + 1 + 4 * (N + 1) * B ^ 2 + 1

/-- **The numerical heart of Lemma 5.** For `x ≥ 1`, `k ≥ 1`, `B ≥ 1`, `L = x^{2k−2}` and
`log P ≤ x^{3k}`, the sum of `log j!` (bounded by `k² x^{k²+1}`), the logarithmic size bound of
`f_0` on the disc of radius `x^{k+k²+1}`, and `x^{k²}` is at most `C x^{3k+k²−1}`. -/
lemma lemma5_numerics {N k : ℕ} (hk : 1 ≤ k) {x B L P : ℝ} (hx : 1 ≤ x) (hB : 1 ≤ B)
    (hL : L = x ^ (2 * k - 2)) (hP : log P ≤ x ^ (3 * k)) :
    (k : ℝ) ^ 2 * x ^ (k ^ 2 + 1) +
        (((N : ℝ) + 3 + 2 * 0 + L) * log (4 * B ^ 2 * (2 * x ^ (k + k ^ 2 + 1))) + log P +
          2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 * x ^ (k + k ^ 2 + 1)) + x ^ (k ^ 2) ≤
      lemma5Const N k B * x ^ (3 * k + k ^ 2 - 1) := by
  unfold lemma5Const
  set e := 3 * k + k ^ 2 - 1 with he
  have hx0 : 0 ≤ x := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b h ↦ pow_le_pow_right₀ hx h
  have hpow1 : ∀ a : ℕ, 1 ≤ x ^ a := fun a ↦ one_le_pow₀ hx
  have hL0 : 0 ≤ L := hL ▸ pow_nonneg hx0 _
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hkk2 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have hkk : (k : ℝ) + (k : ℝ) ^ 2 + 1 = ((k + k ^ 2 + 1 : ℕ) : ℝ) := by push_cast; ring
  -- `Λ ≤ (8B² + k + k² + 1) x`
  have hΛ0 : 0 ≤ log (4 * B ^ 2 * (2 * x ^ (k + k ^ 2 + 1))) :=
    log_nonneg (by nlinarith [hpow1 (k + k ^ 2 + 1), one_le_pow₀ hB (n := 2)])
  have hΛ : log (4 * B ^ 2 * (2 * x ^ (k + k ^ 2 + 1))) ≤
      (8 * B ^ 2 + ((k : ℝ) + k ^ 2 + 1)) * x := by
    rw [show 4 * B ^ 2 * (2 * x ^ (k + k ^ 2 + 1)) = (8 * B ^ 2) * x ^ (k + k ^ 2 + 1) by ring,
      log_mul (by positivity) (by have := hpow1 (k + k ^ 2 + 1); positivity), log_pow, ← hkk]
    have h1 : log (8 * B ^ 2) ≤ 8 * B ^ 2 := log_le_self (by positivity)
    have h3 : ((k : ℝ) + k ^ 2 + 1) * log x ≤ ((k : ℝ) + k ^ 2 + 1) * x :=
      mul_le_mul_of_nonneg_left (log_le_self hx0) (by positivity)
    have h4 : 8 * B ^ 2 ≤ 8 * B ^ 2 * x := le_mul_of_one_le_right (by positivity) hx
    nlinarith
  -- the five terms
  have p1 : (k : ℝ) ^ 2 * x ^ (k ^ 2 + 1) ≤ (k : ℝ) ^ 2 * x ^ e :=
    mul_le_mul_of_nonneg_left (hmono _ _ (by omega)) (by positivity)
  have p2 : ((N : ℝ) + 3 + 2 * 0 + L) * log (4 * B ^ 2 * (2 * x ^ (k + k ^ 2 + 1))) ≤
      ((N : ℝ) + 4) * (8 * B ^ 2 + ((k : ℝ) + k ^ 2 + 1)) * x ^ e := by
    have hA : (N : ℝ) + 3 + 2 * 0 + L ≤ ((N : ℝ) + 4) * x ^ (2 * k - 2) := by
      have := hpow1 (2 * k - 2)
      rw [hL]; nlinarith
    calc ((N : ℝ) + 3 + 2 * 0 + L) * log (4 * B ^ 2 * (2 * x ^ (k + k ^ 2 + 1)))
        ≤ (((N : ℝ) + 4) * x ^ (2 * k - 2)) * ((8 * B ^ 2 + ((k : ℝ) + k ^ 2 + 1)) * x) :=
          mul_le_mul hA hΛ hΛ0 (by positivity)
      _ = ((N : ℝ) + 4) * (8 * B ^ 2 + ((k : ℝ) + k ^ 2 + 1)) * x ^ (2 * k - 2 + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ _ (by omega)) (by positivity)
  have p3 : log P ≤ x ^ e := hP.trans (hmono _ _ (by omega))
  have p4 : 2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 * x ^ (k + k ^ 2 + 1) ≤
      4 * ((N : ℝ) + 1) * B ^ 2 * x ^ e := by
    have h1 : L + 1 ≤ 2 * x ^ (2 * k - 2) := by rw [hL]; linarith [hpow1 (2 * k - 2)]
    have h2 : x ^ (2 * k - 2) * x ^ (k + k ^ 2 + 1) = x ^ e := by
      rw [← pow_add]; congr 1; omega
    calc 2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 * x ^ (k + k ^ 2 + 1)
        ≤ 2 * ((N : ℝ) + 1) * (2 * x ^ (2 * k - 2)) * B ^ 2 * x ^ (k + k ^ 2 + 1) := by gcongr
      _ = 4 * ((N : ℝ) + 1) * B ^ 2 * (x ^ (2 * k - 2) * x ^ (k + k ^ 2 + 1)) := by ring
      _ = _ := by rw [h2]
  have p5 : x ^ (k ^ 2) ≤ x ^ e := hmono _ _ (by omega)
  nlinarith

namespace Data

variable {N : ℕ} (D : Data N)

/-- **Baker's Lemma 5** (with `h = t^k`). Let `B ≥ 1` bound `|β_r|, |β₀|, |ℓ_r|`. For every
large enough `t`: if `|p(j)| ≤ exp(t^{3k})` on the box `[0, t^{2k−2}]^{N+2}` and `f_m` vanishes at
`1, …, t^{k+k²}` for all orders `≤ ⌊t^{2k}/2^{k²}⌋` (Lemma 4 at `J = k²`), then
`φ = f_{0,0}` satisfies `|φ^{(j)}(0)| ≤ exp(−t^{k²})` for all `0 ≤ j ≤ t^{k²}`. -/
theorem lemma5 {k : ℕ} (hk : 1 ≤ k) {B : ℝ} (hB : 1 ≤ B) (hβ : ∀ r, ‖D.β r‖ ≤ B)
    (hβ₀ : ‖D.β₀‖ ≤ B) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ B) :
    ∀ᶠ t : ℕ in atTop, ∀ p : Idx N → ℤ,
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) →
      D.Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) (t ^ (k + k ^ 2))
        (t ^ (2 * k) / 2 ^ (k ^ 2)) →
      ∀ j ≤ t ^ (k ^ 2), ‖iteratedDeriv j (D.f (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ))
        0 0) 0‖ ≤ exp (-(t : ℝ) ^ (k ^ 2)) := by
  have hev1 : ∀ᶠ t : ℕ in atTop, 2 ^ (k ^ 2 + 1) ≤ t := eventually_ge_atTop _
  have hev2 : ∀ᶠ t : ℕ in atTop, 7 ≤ t := eventually_ge_atTop _
  have hev3 : ∀ᶠ t : ℕ in atTop, 2 ^ (k ^ 2 + 1) * lemma5Const N k B ≤ (t : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hev4 : ∀ᶠ t : ℕ in atTop, 2 * exp 1 + 1 ≤ (t : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hev1, hev2, hev3, hev4] with t ht1 ht2 ht3 ht4
  intro p hp hvan j hj
  set x : ℝ := ((t : ℕ) : ℝ) with hx_def
  have hx7 : 7 ≤ x := by rw [hx_def]; exact_mod_cast ht2
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b h ↦ pow_le_pow_right₀ hx1 h
  have hpow1 : ∀ a : ℕ, 1 ≤ x ^ a := fun a ↦ one_le_pow₀ hx1
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hkk2 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  -- the coefficient bound
  set Pn : ℕ := ⌊exp (x ^ (3 * k))⌋₊ with hPn
  have hPn1 : 1 ≤ Pn := Nat.le_floor (by simpa using one_le_exp (by positivity))
  have hPnle : (Pn : ℝ) ≤ exp (x ^ (3 * k)) := Nat.floor_le (exp_pos _).le
  have hPn0 : (0 : ℝ) < Pn := by exact_mod_cast hPn1
  have hlogP : log Pn ≤ x ^ (3 * k) := by simpa using log_le_log hPn0 hPnle
  have hpP : ∀ j ∈ box N (t ^ (2 * k - 2)), ‖((p j : ℤ) : ℂ)‖ ≤ Pn := fun j hj' ↦ by
    rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast Nat.le_floor (hp j hj')
  -- the parameters: `ρ = X = t^{k+k²}`, radius `R = t^{k+k²+1}`, multiplicity `S`
  set X : ℝ := 2 * x ^ (k + k ^ 2 + 1) with hX
  have hLcast : ((t ^ (2 * k - 2) : ℕ) : ℝ) = x ^ (2 * k - 2) := by push_cast; rfl
  have hLX : ((t ^ (2 * k - 2) : ℕ) : ℝ) + 1 ≤ X := by
    rw [hLcast, hX]; linarith [hmono (2 * k - 2) (k + k ^ 2 + 1) (by omega), hpow1 (k + k ^ 2 + 1)]
  have hTX : ((0 : ℕ) : ℝ) + 1 ≤ X := by
    rw [hX]; push_cast; linarith [hpow1 (k + k ^ 2 + 1)]
  have hRX : x ^ (k + k ^ 2 + 1) ≤ X := by rw [hX]; linarith [hpow1 (k + k ^ 2 + 1)]
  set U : ℝ := ((N : ℝ) + 3 + 2 * ((0 : ℕ) : ℝ) + ((t ^ (2 * k - 2) : ℕ) : ℝ)) *
      log (4 * B ^ 2 * X) + log Pn +
    2 * ((N : ℝ) + 1) * (((t ^ (2 * k - 2) : ℕ) : ℝ) + 1) * B ^ 2 * x ^ (k + k ^ 2 + 1) with hU
  have hbound : ∀ z ∈ closedBall (0 : ℂ) (x ^ (k + k ^ 2 + 1)),
      ‖D.f (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) 0 0 z‖ ≤ exp U := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact D.norm_f_box_le_exp hB hβ hβ₀ hℓ _ hPn0 hpP (T := 0) (by simp) (hpow1 _) hLX hTX hRX hz
  have hX1 : 1 ≤ X := by simpa using hTX
  have hU0 : 0 ≤ U := by
    refine add_nonneg (add_nonneg (mul_nonneg (by positivity)
      (log_nonneg (one_le_mul_of_one_le_of_one_le (by nlinarith [one_le_pow₀ hB (n := 2)])
        hX1)))
      (log_nonneg (by exact_mod_cast hPn1))) (by positivity)
  -- the Schwarz step, then Cauchy on the unit circle
  have hsch : ∀ w : ℂ, ‖w‖ ≤ x ^ (k + k ^ 2) →
      ‖D.f (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) 0 0 w‖ ≤
        exp U * (2 * x ^ (k + k ^ 2) / (x ^ (k + k ^ 2 + 1) - x ^ (k + k ^ 2))) ^
          (t ^ (k + k ^ 2) * (t ^ (2 * k) / 2 ^ (k ^ 2))) := fun w hw ↦
    D.norm_f_le_of_vanishes hvan (s := t ^ (2 * k) / 2 ^ (k ^ 2)) (m₀ := 0) (m := 0) (by simp)
      (pow_pos hx0 _) (by push_cast; exact le_rfl)
      (by rw [show x ^ (k + k ^ 2 + 1) = x ^ (k + k ^ 2) * x from pow_succ _ _]
          nlinarith [pow_pos hx0 (k + k ^ 2)]) (one_le_exp hU0) hbound hw
  have hcauchy := norm_iteratedDeriv_le_of_differentiable
    (D.differentiable_f (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) 0 0) j (c := 0)
    zero_lt_one (fun z hz ↦ hsch z (by
      rw [mem_sphere, dist_zero_right] at hz; rw [hz]; exact hpow1 _))
  refine hcauchy.trans ?_
  rw [one_pow, div_one]
  -- `q = 2ρ/(R−ρ) = exp(−Lg)` with `Lg = log((x−1)/2) ≥ 1`
  set Lg := log ((x - 1) / 2) with hLg_def
  have hLg1 : 1 ≤ Lg := by
    have h := log_le_log (exp_pos 1) (by linarith : exp 1 ≤ (x - 1) / 2)
    rwa [log_exp] at h
  have hq : 2 * x ^ (k + k ^ 2) / (x ^ (k + k ^ 2 + 1) - x ^ (k + k ^ 2)) = exp (-Lg) := by
    rw [exp_neg, hLg_def, exp_log (by linarith)]
    have : x ^ (k + k ^ 2 + 1) - x ^ (k + k ^ 2) = x ^ (k + k ^ 2) * (x - 1) := by ring
    rw [this]
    field_simp
  -- `j! ≤ exp(k² x^{k²+1})`
  have hfact : (j.factorial : ℝ) ≤ exp ((k : ℝ) ^ 2 * x ^ (k ^ 2 + 1)) := by
    have h1 : j.factorial ≤ (t ^ (k ^ 2)) ^ (t ^ (k ^ 2)) :=
      (Nat.factorial_le_pow j).trans ((Nat.pow_le_pow_left hj _).trans
        (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hj))
    have h1' : (j.factorial : ℝ) ≤ (x ^ (k ^ 2)) ^ (t ^ (k ^ 2)) := by
      rw [hx_def]; exact_mod_cast h1
    refine h1'.trans ?_
    rw [← exp_log (by positivity : (0 : ℝ) < (x ^ (k ^ 2)) ^ (t ^ (k ^ 2))), exp_le_exp, log_pow,
      log_pow]
    have h2 : ((t ^ (k ^ 2) : ℕ) : ℝ) = x ^ (k ^ 2) := by push_cast; rfl
    rw [h2]
    have h3 : log x ≤ x := log_le_self hx0.le
    calc x ^ (k ^ 2) * (((k ^ 2 : ℕ) : ℝ) * log x) ≤ x ^ (k ^ 2) * (((k ^ 2 : ℕ) : ℝ) * x) := by
          gcongr
      _ = (k : ℝ) ^ 2 * x ^ (k ^ 2 + 1) := by push_cast; ring
  -- the gain `n Lg`, with `n = t^{k+k²} S ≥ x^{3k+k²}/2^{k²+1}`
  have hs_lower : x ^ (2 * k) / 2 ^ (k ^ 2 + 1) ≤ ((t ^ (2 * k) / 2 ^ (k ^ 2) : ℕ) : ℝ) := by
    have h1 := Nat.lt_mul_div_succ (b := 2 ^ (k ^ 2)) (t ^ (2 * k)) (by positivity)
    have h2 : 2 * 2 ^ (k ^ 2) ≤ t ^ (2 * k) := by
      calc 2 * 2 ^ (k ^ 2) = 2 ^ (k ^ 2 + 1) := by ring
        _ ≤ t := ht1
        _ ≤ t ^ (2 * k) := Nat.le_self_pow (by omega) t
    have h1' : (x ^ (2 * k)) < 2 ^ (k ^ 2) * (((t ^ (2 * k) / 2 ^ (k ^ 2) : ℕ) : ℝ) + 1) := by
      rw [hx_def]; exact_mod_cast h1
    have h2' : 2 * 2 ^ (k ^ 2) ≤ x ^ (2 * k) := by rw [hx_def]; exact_mod_cast h2
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ (k ^ 2 + 1) = 2 * 2 ^ (k ^ 2) := by ring
    rw [this]
    nlinarith
  have hnum := lemma5_numerics (N := N) hk hx1 hB hLcast hlogP
  have hC0 : 0 ≤ lemma5Const N k B := by unfold lemma5Const; positivity
  have hgain : lemma5Const N k B * x ^ (3 * k + k ^ 2 - 1) ≤
      ((t ^ (k + k ^ 2) * (t ^ (2 * k) / 2 ^ (k ^ 2)) : ℕ) : ℝ) * Lg := by
    have hxe : x ^ (k + k ^ 2) * x ^ (2 * k) = x * x ^ (3 * k + k ^ 2 - 1) := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    have hpe := pow_pos hx0 (3 * k + k ^ 2 - 1)
    calc lemma5Const N k B * x ^ (3 * k + k ^ 2 - 1)
        ≤ (x / 2 ^ (k ^ 2 + 1)) * x ^ (3 * k + k ^ 2 - 1) := by
          gcongr
          rw [le_div_iff₀ (by positivity)]; linarith
      _ = x ^ (k + k ^ 2) * (x ^ (2 * k) / 2 ^ (k ^ 2 + 1)) := by rw [mul_div_assoc', hxe]; ring
      _ ≤ x ^ (k + k ^ 2) * ((t ^ (2 * k) / 2 ^ (k ^ 2) : ℕ) : ℝ) := by gcongr
      _ = ((t ^ (k + k ^ 2) * (t ^ (2 * k) / 2 ^ (k ^ 2)) : ℕ) : ℝ) := by
          rw [hx_def]; push_cast; ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hLg1
  rw [hq, ← exp_nat_mul, ← exp_add]
  calc (j.factorial : ℝ) * exp (U + ↑(t ^ (k + k ^ 2) * (t ^ (2 * k) / 2 ^ (k ^ 2))) * -Lg)
      ≤ exp ((k : ℝ) ^ 2 * x ^ (k ^ 2 + 1)) *
          exp (U + ↑(t ^ (k + k ^ 2) * (t ^ (2 * k) / 2 ^ (k ^ 2))) * -Lg) := by gcongr
    _ ≤ exp (-x ^ (k ^ 2)) := by
        rw [← exp_add, exp_le_exp]
        rw [hU] at *
        push_cast at hnum hgain ⊢
        linarith

end Data

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}

/-- **Lemmas 2, 4 and 5 together** (Baker's parameters, `h = t^k`, `k ≥ 2N + 5`). For every large
enough `t` there are integers `p(j)`, not all zero on the box `[0, t^{2k−2}]^{N+2}`, with
`|p(j)| ≤ exp(t^{3k})`, such that `φ = f_{0,0}` satisfies `|φ^{(j)}(0)| ≤ exp(−t^{k²})` for
`0 ≤ j ≤ t^{k²}`. This is the analytic input of Baker's final step (§5). -/
theorem lemma2_to_lemma5 (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {δ : ℕ} (hδ : 0 < δ) {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
    (iα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (iαn : IsIntegral ℤ ((δ : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
    (gα : ∀ r, house ((δ : K) * A.α r) ≤ G) (gαn : house ((δ : K) * A.αn) ≤ G)
    (gβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (gβ₀ : house ((δ : K) * A.β₀) ≤ G)
    {B : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, Height.logHeight₁ (A.α r) ≤ B) (hαn : Height.logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, Height.logHeight₁ (A.β r) ≤ B) (hβ₀ : Height.logHeight₁ A.β₀ ≤ B)
    {k : ℕ} (hk : 2 * N + 5 ≤ k) :
    ∀ᶠ t : ℕ in atTop, ∃ p : Idx N → ℤ, (∃ j ∈ box N (t ^ (2 * k - 2)), p j ≠ 0) ∧
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) ∧
      ∀ j ≤ t ^ (k ^ 2), ‖iteratedDeriv j ((A.toData σ ℓ).f (box N (t ^ (2 * k - 2)))
        (fun j ↦ (p j : ℂ)) 0 0) 0‖ ≤ exp (-(t : ℝ) ^ (k ^ 2)) := by
  filter_upwards [lemma2_lemma4 hℓ hℓn hrel hδ hG hδG iα iαn iβ iβ₀ gα gαn gβ gβ₀ hB hβc hβ₀c
    hℓc hlogℓ hα hαn hβ hβ₀ hk,
    (A.toData σ ℓ).lemma5 (by omega : 1 ≤ k) hB hβc hβ₀c hℓc] with t h24 h5
  obtain ⟨p, hp0, hpb, hpv⟩ := h24
  exact ⟨p, hp0, hpb, h5 p hpb (hpv (k ^ 2) le_rfl)⟩

end AlgData

end Matveev.Baker

end Mod_Matveev_Baker_Lemma5

-- ============================================================================
-- Module: Matveev.Baker.Extraction
-- ============================================================================
section Mod_Matveev_Baker_Extraction

/-!
# Extracting a coefficient of an exponential polynomial from its derivatives at `0`

Blueprint B7, replacing Baker's Lemma 7 (Hermite interpolation with coefficient bounds, proved by
a contour integral) by a differential-operator argument with the same effect.

Let `F(z) = Σ_{i ∈ S} p_i z^{k_i} e^{c_i z}`. For any polynomial `W`,

`Σ_n W_n F^{(n)}(0) = Σ_{i ∈ S} p_i · W^{(k_i)}(c_i)`        (`sum_coeff_iteratedDeriv`),

because `(d/dz)^n (z^k e^{cz})|_{z=0} = n(n−1)⋯(n−k+1) c^{n−k} = (d/dx)^k x^n |_{x=c}`. Choose `i₀`
with the largest power `k₀ = k_{i₀}` among the nonzero terms, such that no other term has both the
frequency `c_{i₀}` and the power `k₀` (otherwise the operator extracts their sum), let `Ψ` be the other frequencies,
and let
`W = (X − c_{i₀})^{k₀} ∏_{ψ ∈ Ψ} (X − ψ)^{k₀+1}` (`extractPoly`).
Every other nonzero term sits at a root of `W` of multiplicity larger than its power of `z`, so

`Σ_n W_n F^{(n)}(0) = p_{i₀} · k₀! · (∏_{ψ ∈ Ψ} (c_{i₀} − ψ))^{k₀+1}`        (`extraction`),

while `|W_n| ≤ ∏ (1 + |root|)` (`norm_coeff_prod_X_sub_C_le`). Baker's final step (§5) compares
the two sides.
-/

open Polynomial

namespace Matveev.Baker

/-! ### Polynomial facts -/

/-- Each coefficient of `∏_{a ∈ s} (X − a)` is at most `∏_{a ∈ s} (1 + |a|)`. -/
theorem norm_coeff_prod_X_sub_C_le (s : Multiset ℂ) (n : ℕ) :
    ‖((s.map fun a ↦ X - C a).prod).coeff n‖ ≤ (s.map fun a ↦ 1 + ‖a‖).prod := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons a s ih =>
    have hprod : 0 ≤ (s.map fun a ↦ 1 + ‖a‖).prod :=
      Multiset.prod_nonneg fun x hx ↦ by
        obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp hx; positivity
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, sub_mul,
      coeff_sub, coeff_C_mul]
    cases n with
    | zero =>
      rw [coeff_X_mul_zero, zero_sub, norm_neg, norm_mul]
      nlinarith [ih 0, norm_nonneg a, norm_nonneg ((s.map fun a ↦ X - C a).prod.coeff 0)]
    | succ n =>
      rw [coeff_X_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      nlinarith [ih n, ih (n + 1), norm_nonneg a]

/-- If `a` occurs more than `m` times in `s`, the `m`-th derivative of `∏_{b ∈ s} (X − b)`
vanishes at `a`. -/
theorem eval_iterate_derivative_prod_X_sub_C_eq_zero (s : Multiset ℂ) {a : ℂ} {m : ℕ}
    (hm : m < s.count a) : (derivative^[m] ((s.map fun b ↦ X - C b).prod)).eval a = 0 := by
  classical
  refine isRoot_iterate_derivative_of_lt_rootMultiplicity ?_
  rwa [← count_roots, roots_multiset_prod_X_sub_C]

/-- `((X − a)^m g)^{(m)}(a) = m! g(a)`. -/
theorem eval_iterate_derivative_X_sub_C_pow_mul (a : ℂ) (m : ℕ) :
    ∀ g : ℂ[X], (derivative^[m] ((X - C a) ^ m * g)).eval a = m.factorial * g.eval a := by
  induction m with
  | zero => intro g; simp
  | succ m ih =>
    intro g
    have hd : derivative ((X - C a) ^ (m + 1) * g) =
        (X - C a) ^ m * (C ((m + 1 : ℕ) : ℂ) * g + (X - C a) * derivative g) := by
      rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
        mul_one, Nat.add_sub_cancel]
      ring
    rw [Function.iterate_succ_apply, hd, ih]
    simp [Nat.factorial_succ]
    ring

/-! ### Derivatives of `z^k e^{cz}` -/

/-- `(Q_{c,k,n})(0) = (d/dx)^k x^n |_{x = c}`. -/
theorem eval_Q_zero (c : ℂ) (k n : ℕ) :
    (Q c k n).eval 0 = (derivative^[k] (X ^ n : ℂ[X])).eval c := by
  rw [eval_Q, iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_pow, eval_X, eval_natCast]
  rcases le_or_gt k n with hkn | hkn
  · rw [Finset.sum_eq_single k]
    · rw [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self,
        Nat.descFactorial_eq_factorial_mul_choose]
      push_cast; ring
    · intro μ _ hμ
      rcases lt_or_gt_of_ne hμ with h | h
      · rw [zero_pow (by omega), mul_zero]
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hkn, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    have hμ' : μ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ)
    rw [zero_pow (by omega), mul_zero]

/-- The `n`-th derivative of `Σ_i p_i z^{k_i} e^{z c_i}` is
`Σ_i p_i Q_{c_i, k_i, n}(z) e^{z c_i}`. -/
theorem iteratedDeriv_sum_pow_mul_exp {ι : Type*} (S : Finset ι) (p : ι → ℂ) (k : ι → ℕ)
    (c : ι → ℂ) : ∀ n, iteratedDeriv n (fun z ↦ ∑ i ∈ S, p i * (z ^ k i * Complex.exp (z * c i))) =
      fun z ↦ ∑ i ∈ S, p i * ((Q (c i) (k i) n).eval z * Complex.exp (z * c i)) := by
  intro n
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    funext z
    simp [Q]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    have h : ∀ i ∈ S, HasDerivAt (fun z ↦ p i * ((Q (c i) (k i) n).eval z * Complex.exp (z * c i)))
        (p i * ((Q (c i) (k i) (n + 1)).eval z * Complex.exp (z * c i))) z := fun i _ ↦ by
      have h1 := (Q (c i) (k i) n).hasDerivAt z
      have h2 : HasDerivAt (fun z ↦ Complex.exp (z * c i))
          (Complex.exp (z * c i) * (1 * c i)) z := ((hasDerivAt_id z).mul_const (c i)).cexp
      refine ((h1.mul h2).const_mul (p i)).congr_deriv ?_
      simp only [Q, eval_add, eval_mul, eval_C]
      ring
    exact (HasDerivAt.fun_sum h).deriv

/-- **The basic identity.** For any polynomial `W`,
`Σ_n W_n F^{(n)}(0) = Σ_i p_i W^{(k_i)}(c_i)` where `F(z) = Σ_i p_i z^{k_i} e^{z c_i}`. -/
theorem sum_coeff_iteratedDeriv {ι : Type*} (S : Finset ι) (p : ι → ℂ) (k : ι → ℕ)
    (c : ι → ℂ) (W : ℂ[X]) :
    ∑ n ∈ Finset.range (W.natDegree + 1), W.coeff n *
        iteratedDeriv n (fun z ↦ ∑ i ∈ S, p i * (z ^ k i * Complex.exp (z * c i))) 0 =
      ∑ i ∈ S, p i * (derivative^[k i] W).eval (c i) := by
  simp only [iteratedDeriv_sum_pow_mul_exp, zero_mul, Complex.exp_zero, mul_one, eval_Q_zero,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [W.as_sum_range_C_mul_X_pow]
  rw [iterate_derivative_sum, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [iterate_derivative_C_mul, eval_mul, eval_C]
  ring

/-! ### The extraction -/

/-- The roots of the extracting polynomial: `c₀` with multiplicity `k₀`, and each `ψ ∈ Ψ` with
multiplicity `k₀ + 1`. -/
def extractRoots (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) : Multiset ℂ :=
  Multiset.replicate k₀ c₀ + (k₀ + 1) • Ψ.val

/-- The extracting polynomial `(X − c₀)^{k₀} ∏_{ψ ∈ Ψ} (X − ψ)^{k₀+1}`. -/
noncomputable def extractPoly (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) : ℂ[X] :=
  ((extractRoots c₀ k₀ Ψ).map fun a ↦ X - C a).prod

lemma card_extractRoots (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) :
    Multiset.card (extractRoots c₀ k₀ Ψ) = k₀ + (k₀ + 1) * Ψ.card := by
  simp [extractRoots]

lemma natDegree_extractPoly (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) :
    (extractPoly c₀ k₀ Ψ).natDegree = k₀ + (k₀ + 1) * Ψ.card := by
  rw [extractPoly, natDegree_multiset_prod_X_sub_C_eq_card, card_extractRoots]

lemma count_extractRoots_of_mem {c₀ : ℂ} {k₀ : ℕ} {Ψ : Finset ℂ} {ψ : ℂ} (hψ : ψ ∈ Ψ)
    (hne : ψ ≠ c₀) : (extractRoots c₀ k₀ Ψ).count ψ = k₀ + 1 := by
  classical
  simp [extractRoots, Multiset.count_replicate, Ne.symm hne, Multiset.count_nsmul,
    Multiset.count_eq_one_of_mem Ψ.nodup hψ]

lemma count_extractRoots_self (c₀ : ℂ) (k₀ : ℕ) {Ψ : Finset ℂ} (hc₀ : c₀ ∉ Ψ) :
    (extractRoots c₀ k₀ Ψ).count c₀ = k₀ := by
  classical
  rw [extractRoots, Multiset.count_add, Multiset.count_replicate_self, Multiset.count_nsmul,
    Multiset.count_eq_zero_of_notMem (by simpa using hc₀), mul_zero, add_zero]

lemma extractPoly_eq (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) :
    extractPoly c₀ k₀ Ψ = (X - C c₀) ^ k₀ * ((Ψ.val.map fun a ↦ X - C a).prod) ^ (k₀ + 1) := by
  simp [extractPoly, extractRoots, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, Multiset.map_nsmul, Multiset.prod_nsmul]

/-- **Extraction of a coefficient.** Let `F(z) = Σ_{i ∈ S} p_i z^{k_i} e^{z c_i}`, `i₀ ∈ S` with
`k_i ≤ k_{i₀}` whenever `p_i ≠ 0`, and such that no other `i` has both `c_i = c_{i₀}` and
`k_i = k_{i₀}`. With `Ψ` the frequencies other than `c_{i₀}` and `W = extractPoly`:
`Σ_n W_n F^{(n)}(0) = p_{i₀} k_{i₀}! (∏_{ψ ∈ Ψ} (c_{i₀} − ψ))^{k_{i₀}+1}`. -/
theorem extraction {ι : Type*} (S : Finset ι) (p : ι → ℂ) (k : ι → ℕ) (c : ι → ℂ) {i₀ : ι}
    (hi₀ : i₀ ∈ S) (hk : ∀ i ∈ S, p i ≠ 0 → k i ≤ k i₀)
    (hinj : ∀ i ∈ S, c i = c i₀ → k i = k i₀ → i = i₀) :
    let Ψ := (S.image c).erase (c i₀)
    ∑ n ∈ Finset.range ((extractPoly (c i₀) (k i₀) Ψ).natDegree + 1),
        (extractPoly (c i₀) (k i₀) Ψ).coeff n *
          iteratedDeriv n (fun z ↦ ∑ i ∈ S, p i * (z ^ k i * Complex.exp (z * c i))) 0 =
      p i₀ * (k i₀).factorial * (∏ ψ ∈ Ψ, (c i₀ - ψ)) ^ (k i₀ + 1) := by
  classical
  intro Ψ
  have hc₀ : c i₀ ∉ Ψ := Finset.notMem_erase _ _
  rw [sum_coeff_iteratedDeriv, ← Finset.add_sum_erase S _ hi₀]
  have hrest : ∑ i ∈ S.erase i₀, p i * (derivative^[k i] (extractPoly (c i₀) (k i₀) Ψ)).eval (c i) =
      0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi
    by_cases hp : p i = 0
    · rw [hp, zero_mul]
    have hki := hk i hiS hp
    rw [extractPoly, eval_iterate_derivative_prod_X_sub_C_eq_zero, mul_zero]
    by_cases hc : c i = c i₀
    · rw [hc, count_extractRoots_self _ _ hc₀]
      rcases lt_or_eq_of_le hki with h | h
      · exact h
      · exact absurd (hinj i hiS hc h) hne
    · rw [count_extractRoots_of_mem (Finset.mem_erase.mpr ⟨hc, Finset.mem_image_of_mem c hiS⟩) hc]
      omega
  rw [hrest, add_zero, extractPoly_eq, eval_iterate_derivative_X_sub_C_pow_mul, eval_pow,
    eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, eval_sub, eval_X, eval_C]
  rw [Finset.prod_eq_multiset_prod]
  ring

/-- The coefficients of the extracting polynomial are at most `(1 + A)^{k₀ + (k₀+1)|Ψ|}` when all
the roots have absolute value at most `A`. -/
theorem norm_coeff_extractPoly_le {c₀ : ℂ} {k₀ : ℕ} {Ψ : Finset ℂ} {A : ℝ} (hc₀ : ‖c₀‖ ≤ A)
    (hΨ : ∀ ψ ∈ Ψ, ‖ψ‖ ≤ A) (n : ℕ) :
    ‖(extractPoly c₀ k₀ Ψ).coeff n‖ ≤ (1 + A) ^ (k₀ + (k₀ + 1) * Ψ.card) := by
  refine (norm_coeff_prod_X_sub_C_le _ n).trans ?_
  rw [← card_extractRoots c₀ k₀ Ψ]
  have key : ∀ s : Multiset ℂ, (∀ a ∈ s, ‖a‖ ≤ A) →
      (s.map fun a ↦ 1 + ‖a‖).prod ≤ (1 + A) ^ Multiset.card s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro h
      have ha := h a (Multiset.mem_cons_self a s)
      have hs := ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb)
      have hA : 0 ≤ A := (norm_nonneg a).trans ha
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm]
      exact mul_le_mul hs (by linarith) (by positivity) (pow_nonneg (by linarith) _)
  refine key _ fun a ha ↦ ?_
  rw [extractRoots, Multiset.mem_add, Multiset.mem_nsmul] at ha
  rcases ha with ha | ⟨-, ha⟩
  · rw [Multiset.eq_of_mem_replicate ha]; exact hc₀
  · exact hΨ a ha

/-- Baker's `φ = f_{0,0}` is the exponential polynomial `Σ_j p(j) z^{j₀} e^{z W_j}`, so
`extraction` applies to it with `k_j = j₀` and `c_j = W_j`. -/
theorem Data.f_zero_zero {N : ℕ} (D : Data N) (S : Finset (Idx N)) (p : Idx N → ℂ) :
    D.f S p 0 0 = fun z ↦ ∑ j ∈ S, p j * (z ^ j.1 * Complex.exp (z * D.W j)) := by
  funext z
  simp [Data.f, Data.term, Data.P, Q]

end Matveev.Baker

end Mod_Matveev_Baker_Extraction

-- ============================================================================
-- Module: Matveev.IndependentLogs
-- ============================================================================
section Mod_Matveev_IndependentLogs

/-!
# A lower bound for integer combinations of independent logarithms

This is Baker, *Transcendental Number Theory*, Ch. 2, Lemma 6 (blueprint item B6), with an
explicit constant. Let `σ : K →+* ℂ` and let `ℓᵢ` be logarithms of `σ αᵢ`
(`exp ℓᵢ = σ αᵢ`), linearly independent over `ℚ`. For integers `t ≠ 0` with `|tᵢ| ≤ T`,

`|Σ tᵢ ℓᵢ| ≥ ½ · exp (−(D log 2 + T Σ D h(αᵢ)))`.

Proof: if `|Ω| ≥ 1` this is clear. Otherwise `Ω ≠ 0` by independence, and `Ω ∉ 2πiℤ` since
`|Ω| < 1 < 2π`, so `w = exp Ω − 1 = σ(∏ αᵢ^tᵢ) − 1 ≠ 0`. Liouville (the trivial lower bound)
gives `|w| ≥ exp(−(D log 2 + Σ |tᵢ| D h(αᵢ)))`, and `|exp Ω − 1| ≤ 2|Ω|` for `|Ω| ≤ 1`.
-/

open NumberField Height Real

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- `σ (∏ αᵢ^tᵢ) = exp (Σ tᵢ ℓᵢ)` when `exp ℓᵢ = σ αᵢ`. -/
lemma map_prod_zpow_eq_exp {n : ℕ} (σ : K →+* ℂ) (α : Fin n → K) (ℓ : Fin n → ℂ)
    (hℓ : ∀ i, Complex.exp (ℓ i) = σ (α i)) (t : Fin n → ℤ) :
    σ (∏ i, α i ^ t i) = Complex.exp (∑ i, (t i : ℂ) * ℓ i) := by
  rw [map_prod, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_zpow₀, ← hℓ i, Complex.exp_int_mul]

/-- An integer combination of `ℚ`-linearly independent numbers with not all coefficients zero
is nonzero. -/
lemma sum_intCast_mul_ne_zero {n : ℕ} {ℓ : Fin n → ℂ} (hind : LinearIndependent ℚ ℓ)
    {t : Fin n → ℤ} (ht : t ≠ 0) : ∑ i, (t i : ℂ) * ℓ i ≠ 0 := by
  intro h0
  have key := Fintype.linearIndependent_iff.mp hind (fun i ↦ (t i : ℚ))
    (by simpa only [Rat.smul_def, Rat.cast_intCast] using h0)
  exact ht (funext fun i ↦ by simpa using key i)

/-- **Baker's Lemma 6**, with an explicit constant: for integers `t ≠ 0` with `|tᵢ| ≤ T`,
`½ · exp (−(D log 2 + T Σ D h(αᵢ))) ≤ |Σ tᵢ ℓᵢ|`. -/
theorem half_mul_exp_le_norm_sum {n : ℕ} (σ : K →+* ℂ) (α : Fin n → K) (ℓ : Fin n → ℂ)
    (hℓ : ∀ i, Complex.exp (ℓ i) = σ (α i)) (hind : LinearIndependent ℚ ℓ)
    {t : Fin n → ℤ} (ht : t ≠ 0) {T : ℕ} (hT : ∀ i, (t i).natAbs ≤ T) :
    1 / 2 * exp (-(Module.finrank ℚ K * log 2 + T * ∑ i, logHeight₁ (α i)))
      ≤ ‖∑ i, (t i : ℂ) * ℓ i‖ := by
  have hΩ := sum_intCast_mul_ne_zero hind ht
  have hB : 0 ≤ (Module.finrank ℚ K : ℝ) * log 2 + T * ∑ i, logHeight₁ (α i) :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg one_le_two))
      (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ zero_le_logHeight₁ _))
  have hexp_le_one := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hB)
  rcases le_or_gt 1 ‖∑ i, (t i : ℂ) * ℓ i‖ with h1 | h1
  · linarith
  -- From now on `|Ω| < 1`.
  have hw : Complex.exp (∑ i, (t i : ℂ) * ℓ i) - 1 ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h)
    rcases eq_or_ne k 0 with rfl | hk0
    · exact hΩ (by simpa using hk)
    · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have hnorm : ‖(k : ℂ) * (2 * π * Complex.I)‖ = |(k : ℝ)| * (2 * π) := by
        simp [Complex.norm_I, abs_of_pos pi_pos]
      have : 2 * π ≤ ‖∑ i, (t i : ℂ) * ℓ i‖ := by
        rw [hk, hnorm]
        nlinarith [pi_pos]
      linarith [two_le_pi]
  -- Liouville: `|w| ≥ exp (−(D log 2 + Σ |tᵢ| D h(αᵢ)))`.
  have hL := trivial_lower_bound σ Finset.univ α t
  rw [map_prod_zpow_eq_exp σ α ℓ hℓ t] at hL
  have hsum : ∑ i, ((t i).natAbs : ℝ) * logHeight₁ (α i) ≤ T * ∑ i, logHeight₁ (α i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (by exact_mod_cast hT i) (zero_le_logHeight₁ _)
  have hlow : exp (-(Module.finrank ℚ K * log 2 + T * ∑ i, logHeight₁ (α i)))
      ≤ ‖Complex.exp (∑ i, (t i : ℂ) * ℓ i) - 1‖ :=
    (le_log_iff_exp_le (norm_pos_iff.mpr hw)).mp (by linarith)
  have hup := Complex.norm_exp_sub_one_le h1.le
  linarith

end Matveev

end Mod_Matveev_IndependentLogs

-- ============================================================================
-- Module: Matveev.Baker.Lemma8
-- ============================================================================
section Mod_Matveev_Baker_Lemma8

/-!
# Baker's final step (Ch. 2, §5): the contradiction

Blueprint B8. Suppose `log αₙ = β₀ + Σ_r β_r log α_r` with `α_r, αₙ, β_r, β₀` algebraic and the
logarithms `ℓ_0, …, ℓ_{N−1}, ℓₙ` linearly independent over `ℚ`. With Baker's parameters
(`h = t^k`, `k ≥ 2N + 8`; Baker: `k = 8(N+1)`) and `t` large, Lemmas 2, 4 and 5 give integers
`p(j)`, not all zero on the box `[0, L]^{N+2}` (`L = t^{2k−2}`), with
`φ(z) = Σ_j p(j) z^{j₀} e^{z W_j}` and `|φ^{(n)}(0)| ≤ exp(−t^{k²})` for `n ≤ t^{k²}`.

Pick a nonzero term `i₀` with the largest power `k₀ = (i₀)₀` of `z`. The frequencies
`W_j = Σ_r j_r ℓ_r + jₙ ℓₙ` depend only on `(j_r, jₙ)`, injectively (independence of the logs), and
two different ones are at least `sep = ½ exp(−(D log 2 + L Σ h(α)))` apart (Baker's Lemma 6). The
extraction (`Baker/Extraction.lean`) gives

`sep^{deg W} ≤ |p(i₀)| k₀! ∏ |c₀ − ψ|^{k₀+1} = |Σ_n W_n φ^{(n)}(0)|`
`  ≤ (deg W + 1)(1 + A)^{deg W} e^{−t^{k²}}`,

with `deg W ≤ 2(L+1)^{N+3}` and `A = (N+1) L B`. Taking logarithms, `t^{k²}` would be at most
`C t^{(2k−2)(N+4)}`, which is false for large `t` since `(2k−2)(N+4) < k²` (`lemma8_numerics`).
-/

open Real Filter Height NumberField Polynomial

namespace Matveev.Baker

/-- `(2k−2)(N+4) + 1 ≤ k²` for `k ≥ 2N + 8`. -/
lemma lemma8_exponent {N k : ℕ} (hk : 2 * N + 8 ≤ k) : (2 * k - 2) * (N + 4) + 1 ≤ k ^ 2 := by
  obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (k1 + 1) - 2 = 2 * k1 by omega]
  nlinarith

/-- The constant in `lemma8_numerics`. -/
noncomputable def lemma8Const (N : ℕ) (B D : ℝ) : ℝ := 2 ^ (N + 4) * (2 * (N + 1) * B + 2 + D)

/-- **The numerical heart of Lemma 8.** With `L = x^{2k−2} ≥ 1`, `0 ≤ Dg ≤ 2(L+1)^{N+3}`,
`B ≥ 1` and `D ≥ 0`:
`log(Dg + 1) + Dg (log(1 + (N+1)LB) + log 2 + D log 2 + L(N+1)B) ≤ C x^{(2k−2)(N+4)}`. -/
lemma lemma8_numerics {N k : ℕ} {x B D Dg : ℝ} (hx : 1 ≤ x) (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hDg0 : 0 ≤ Dg) (hDg : Dg ≤ 2 * (x ^ (2 * k - 2) + 1) ^ (N + 3)) :
    log (Dg + 1) + Dg * (log (1 + (N + 1) * x ^ (2 * k - 2) * B) +
        (log 2 + D * log 2 + x ^ (2 * k - 2) * ((N + 1) * B))) ≤
      lemma8Const N B D * x ^ ((2 * k - 2) * (N + 4)) := by
  unfold lemma8Const
  set L := x ^ (2 * k - 2) with hL_def
  have hL1 : 1 ≤ L := one_le_pow₀ hx
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hB0 : 0 ≤ B := by linarith
  have hlog2 : log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlog2' : 0 ≤ log 2 := log_nonneg (by norm_num)
  -- `Dg ≤ 2^{N+4} L^{N+3}`
  have hDg' : Dg ≤ 2 ^ (N + 4) * L ^ (N + 3) := by
    refine hDg.trans ?_
    calc 2 * (L + 1) ^ (N + 3) ≤ 2 * (2 * L) ^ (N + 3) := by gcongr; linarith
      _ = 2 ^ (N + 4) * L ^ (N + 3) := by rw [mul_pow, pow_succ 2 (N + 3)]; ring
  -- the bracket is at most `(2(N+1)B + 1 + D) L`
  have h1 : log (1 + (N + 1) * L * B) ≤ (N + 1) * L * B := by
    have := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (N + 1) * L * B); linarith
  have hDl : D * log 2 ≤ D := by nlinarith
  have hbr : log (1 + (N + 1) * L * B) + (log 2 + D * log 2 + L * ((N + 1) * B)) ≤
      (2 * (N + 1) * B + 1 + D) * L := by
    have hDL : D ≤ D * L := le_mul_of_one_le_right hD hL1
    have hNL : (N + 1) * L * B = L * ((N + 1) * B) := by ring
    nlinarith
  have hbr0 : 0 ≤ log (1 + (N + 1) * L * B) + (log 2 + D * log 2 + L * ((N + 1) * B)) := by
    have hnn : 0 ≤ ((N : ℝ) + 1) * L * B :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) hB0
    have h0 := log_nonneg (by linarith : (1 : ℝ) ≤ 1 + (N + 1) * L * B)
    have h3 : 0 ≤ L * ((N + 1) * B) := by nlinarith
    linarith [mul_nonneg hD hlog2']
  have hlogDg : log (Dg + 1) ≤ Dg := by
    have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Dg + 1); linarith
  have hLpow : L ^ (N + 3) * L = x ^ ((2 * k - 2) * (N + 4)) := by
    rw [← pow_succ, hL_def, ← pow_mul]
  calc log (Dg + 1) + Dg * (log (1 + (N + 1) * L * B) + (log 2 + D * log 2 + L * ((N + 1) * B)))
      ≤ Dg * L + Dg * ((2 * (N + 1) * B + 1 + D) * L) := by
        have : Dg ≤ Dg * L := le_mul_of_one_le_right hDg0 hL1
        nlinarith [mul_le_mul_of_nonneg_left hbr hDg0]
    _ = Dg * ((2 * (N + 1) * B + 2 + D) * L) := by ring
    _ ≤ (2 ^ (N + 4) * L ^ (N + 3)) * ((2 * (N + 1) * B + 2 + D) * L) :=
        mul_le_mul_of_nonneg_right hDg' (by positivity)
    _ = 2 ^ (N + 4) * (2 * (N + 1) * B + 2 + D) * (L ^ (N + 3) * L) := by ring
    _ = _ := by rw [hLpow]

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}

/-- The integer coefficients of `W_j − W_{j'}` on the logarithms `(ℓ_r)_r, ℓₙ`. -/
def freqDiff (j j' : Idx N) : Fin (N + 1) → ℤ :=
  Fin.snoc (fun r ↦ (j.2.1 r : ℤ) - j'.2.1 r) ((j.2.2 : ℤ) - j'.2.2)

omit [NumberField K] in
lemma W_sub_W (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) (j j' : Idx N) :
    (A.toData σ ℓ).W j - (A.toData σ ℓ).W j' =
      ∑ i, (freqDiff j j' i : ℂ) * (Fin.snoc ℓ ℓn : Fin (N + 1) → ℂ) i := by
  rw [W_eq hrel, W_eq hrel, Fin.sum_univ_castSucc]
  simp only [freqDiff, Fin.snoc_castSucc, Fin.snoc_last]
  push_cast
  rw [← sub_eq_zero]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

lemma freqDiff_ne_zero {j j' : Idx N} (h : j.2 ≠ j'.2) : freqDiff j j' ≠ 0 := by
  intro h0
  apply h
  refine Prod.ext (funext fun r ↦ ?_) ?_
  · have := congrFun h0 r.castSucc
    simp only [freqDiff, Fin.snoc_castSucc, Pi.zero_apply] at this
    omega
  · have := congrFun h0 (Fin.last N)
    simp only [freqDiff, Fin.snoc_last, Pi.zero_apply] at this
    omega

lemma natAbs_freqDiff_le {L : ℕ} {j j' : Idx N} (hj : j ∈ box N L) (hj' : j' ∈ box N L)
    (i : Fin (N + 1)) : (freqDiff j j' i).natAbs ≤ L := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  obtain ⟨-, h1', h2'⟩ := mem_box.mp hj'
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simp only [freqDiff, Fin.snoc_last]; omega
  · simp only [freqDiff, Fin.snoc_castSucc]; have := h1 r; have := h1' r; omega

/-- **Separation of the frequencies** (Baker's Lemma 6): two distinct frequencies `W_j ≠ W_{j'}` on
the box are at least `½ exp(−(D log 2 + L Σ_i h(α_i)))` apart. -/
lemma sep_le_norm_W_sub (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    (hind : LinearIndependent ℚ (Fin.snoc ℓ ℓn : Fin (N + 1) → ℂ)) {L : ℕ} {j j' : Idx N}
    (hj : j ∈ box N L) (hj' : j' ∈ box N L)
    (hne : (A.toData σ ℓ).W j ≠ (A.toData σ ℓ).W j') :
    1 / 2 * exp (-(Module.finrank ℚ K * log 2 +
        L * ∑ i, logHeight₁ ((Fin.snoc A.α A.αn : Fin (N + 1) → K) i))) ≤
      ‖(A.toData σ ℓ).W j - (A.toData σ ℓ).W j'‖ := by
  have h2 : j.2 ≠ j'.2 := by
    intro h; apply hne; rw [W_eq hrel, W_eq hrel, h]
  rw [W_sub_W hrel]
  refine half_mul_exp_le_norm_sum σ _ _ (fun i ↦ ?_) hind (freqDiff_ne_zero h2)
    (natAbs_freqDiff_le hj hj')
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simpa using hℓn
  · simpa using hℓ r

omit [NumberField K] in
/-- **Injectivity of the frequencies**: `W_j = W_{j'}` forces `(j_r, jₙ) = (j'_r, j'ₙ)`. -/
lemma eq_of_W_eq (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    (hind : LinearIndependent ℚ (Fin.snoc ℓ ℓn : Fin (N + 1) → ℂ)) {j j' : Idx N}
    (h : (A.toData σ ℓ).W j = (A.toData σ ℓ).W j') : j.2 = j'.2 := by
  by_contra h2
  exact sum_intCast_mul_ne_zero hind (freqDiff_ne_zero h2) (by rw [← W_sub_W hrel, h, sub_self])

omit [NumberField K] in
lemma norm_W_le {B : ℝ} (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) (hℓc : ∀ r, ‖ℓ r‖ ≤ B)
    (hℓnc : ‖ℓn‖ ≤ B) {L : ℕ} {j : Idx N} (hj : j ∈ box N L) :
    ‖(A.toData σ ℓ).W j‖ ≤ (N + 1) * L * B := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have hB : 0 ≤ B := (norm_nonneg _).trans hℓnc
  rw [W_eq hrel]
  refine (norm_add_le _ _).trans ?_
  have hs : ‖∑ r, (j.2.1 r : ℂ) * ℓ r‖ ≤ N * (L * B) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r, ‖(j.2.1 r : ℂ) * ℓ r‖ ≤ ∑ _r : Fin N, (L : ℝ) * B := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [norm_mul, Complex.norm_natCast]
          exact mul_le_mul (by exact_mod_cast h1 r) (hℓc r) (norm_nonneg _) (Nat.cast_nonneg _)
      _ = N * (L * B) := by simp
  have hn : ‖(j.2.2 : ℂ) * ℓn‖ ≤ L * B := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul (by exact_mod_cast h2) hℓnc (norm_nonneg _) (Nat.cast_nonneg _)
  nlinarith

set_option maxHeartbeats 1000000 in
-- The proof assembles Lemmas 2–6 and the extraction in one long argument.
/-- **Baker's theorem, the contradiction** (Ch. 2, §5). Suppose `log αₙ = β₀ + Σ_r β_r log α_r`
(`hrel`) with all the numbers in a number field `K`, the logarithms `ℓ_0, …, ℓ_{N−1}, ℓₙ` linearly
independent over `ℚ`, `δ` a common denominator with house bound `G`, and `B` a bound for the
sizes and heights of the data. This is impossible. -/
theorem lemma8 (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    (hind : LinearIndependent ℚ (Fin.snoc ℓ ℓn : Fin (N + 1) → ℂ))
    {δ : ℕ} (hδ : 0 < δ) {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
    (iα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (iαn : IsIntegral ℤ ((δ : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
    (gα : ∀ r, house ((δ : K) * A.α r) ≤ G) (gαn : house ((δ : K) * A.αn) ≤ G)
    (gβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (gβ₀ : house ((δ : K) * A.β₀) ≤ G)
    {B : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (hℓnc : ‖ℓn‖ ≤ B)
    (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, logHeight₁ (A.α r) ≤ B) (hαn : logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, logHeight₁ (A.β r) ≤ B) (hβ₀ : logHeight₁ A.β₀ ≤ B)
    {k : ℕ} (hk : 2 * N + 8 ≤ k) : False := by
  classical
  set D : ℝ := ((Module.finrank ℚ K : ℕ) : ℝ) with hD_def
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hev := lemma2_to_lemma5 hℓ hℓn hrel hδ hG hδG iα iαn iβ iβ₀ gα gαn gβ gβ₀ hB hβc hβ₀c hℓc
    hlogℓ hα hαn hβ hβ₀ (by omega : 2 * N + 5 ≤ k)
  have hev1 : ∀ᶠ t : ℕ in atTop, 2 ^ (N + 4) ≤ t := eventually_ge_atTop _
  have hev2 : ∀ᶠ t : ℕ in atTop, lemma8Const N B D < (t : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  obtain ⟨t, ⟨p, hp0, -, hder⟩, ht1, ht2⟩ := (hev.and (hev1.and hev2)).exists
  have ht0 : 1 ≤ t := le_trans (Nat.one_le_two_pow) ht1
  set L := t ^ (2 * k - 2) with hL_def
  set S := box N L
  set Wf := (A.toData σ ℓ).W
  -- `φ` as an exponential polynomial
  have hφ := (A.toData σ ℓ).f_zero_zero S (fun j ↦ (p j : ℂ))
  -- the extracted term: largest power of `z` among the nonzero terms
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (S.filter fun j ↦ p j ≠ 0) (fun j ↦ j.1)
    (by obtain ⟨j, hj, hpj⟩ := hp0; exact ⟨j, Finset.mem_filter.mpr ⟨hj, hpj⟩⟩)
  obtain ⟨hi₀S, hpi₀⟩ := Finset.mem_filter.mp hi₀
  have hk' : ∀ j ∈ S, (p j : ℂ) ≠ 0 → j.1 ≤ i₀.1 := fun j hj hpj ↦
    hmax j (Finset.mem_filter.mpr ⟨hj, by exact_mod_cast hpj⟩)
  have hinj : ∀ j ∈ S, Wf j = Wf i₀ → j.1 = i₀.1 → j = i₀ := fun j _ hW h1 ↦
    Prod.ext h1 (eq_of_W_eq hrel hind hW)
  have hext := extraction S (fun j ↦ (p j : ℂ)) (fun j ↦ j.1) Wf hi₀S hk' hinj
  simp only at hext
  set Ψ := (S.image Wf).erase (Wf i₀) with hΨ
  set Wp := extractPoly (Wf i₀) i₀.1 Ψ
  set Dg := Wp.natDegree with hDg_def
  -- sizes
  have hcardΨ : Ψ.card ≤ (L + 1) ^ (N + 2) :=
    (Finset.card_erase_le).trans (Finset.card_image_le.trans (card_box N L).le)
  have hk₀ : i₀.1 ≤ L := (mem_box.mp hi₀S).1
  have hDgle : Dg ≤ 2 * (L + 1) ^ (N + 3) := by
    rw [hDg_def, natDegree_extractPoly]
    calc i₀.1 + (i₀.1 + 1) * Ψ.card ≤ L + (L + 1) * (L + 1) ^ (N + 2) := by gcongr
      _ ≤ 2 * (L + 1) ^ (N + 3) := by
          have hM : 1 ≤ (L + 1) ^ (N + 2) := Nat.one_le_pow _ _ (by omega)
          rw [pow_succ (L + 1) (N + 2)]; nlinarith
  have hDgt : Dg ≤ t ^ (k ^ 2) := by
    refine hDgle.trans ?_
    have hL1 : L + 1 ≤ 2 * L := by have := Nat.one_le_pow (2 * k - 2) t ht0; omega
    calc 2 * (L + 1) ^ (N + 3) ≤ 2 * (2 * L) ^ (N + 3) := by gcongr
      _ = 2 ^ (N + 4) * L ^ (N + 3) := by rw [mul_pow, pow_succ 2 (N + 3)]; ring
      _ ≤ t * L ^ (N + 3) := Nat.mul_le_mul_right _ ht1
      _ = t ^ ((2 * k - 2) * (N + 3) + 1) := by rw [hL_def, ← pow_mul, pow_succ, mul_comm]
      _ ≤ t ^ (k ^ 2) := Nat.pow_le_pow_right ht0 (by
          have := lemma8_exponent hk; nlinarith)
  -- the bound `A` on the roots
  set Ar : ℝ := (N + 1) * L * B with hAr_def
  have hroots : ∀ ψ ∈ Ψ, ‖ψ‖ ≤ Ar := fun ψ hψ ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hψ)
    exact norm_W_le hrel hℓc hℓnc hj
  have hcoeff := fun n ↦ norm_coeff_extractPoly_le (k₀ := i₀.1)
    (norm_W_le hrel hℓc hℓnc hi₀S) hroots n
  rw [← natDegree_extractPoly] at hcoeff
  -- upper bound for the extracted quantity
  have hupper : ‖∑ n ∈ Finset.range (Dg + 1), Wp.coeff n *
      iteratedDeriv n (fun z ↦ ∑ j ∈ S, (p j : ℂ) * (z ^ j.1 * Complex.exp (z * Wf j))) 0‖ ≤
      (Dg + 1) * ((1 + Ar) ^ Dg * exp (-(t : ℝ) ^ (k ^ 2))) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.range (Dg + 1), ‖Wp.coeff n *
          iteratedDeriv n (fun z ↦ ∑ j ∈ S, (p j : ℂ) * (z ^ j.1 * Complex.exp (z * Wf j))) 0‖
        ≤ ∑ _n ∈ Finset.range (Dg + 1), (1 + Ar) ^ Dg * exp (-(t : ℝ) ^ (k ^ 2)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn' : n ≤ t ^ (k ^ 2) :=
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)).trans hDgt
          rw [norm_mul, ← hφ]
          exact mul_le_mul (hcoeff n) (hder n hn') (norm_nonneg _)
            (pow_nonneg (by positivity) _)
      _ = _ := by simp
  -- lower bound for the extracted quantity
  set sep : ℝ := 1 / 2 * exp (-(D * log 2 +
    L * ∑ i, logHeight₁ ((Fin.snoc A.α A.αn : Fin (N + 1) → K) i))) with hsep
  have hsep0 : 0 < sep := by positivity
  have hsep1 : sep ≤ 1 := by
    have : exp (-(D * log 2 + L * ∑ i, logHeight₁ ((Fin.snoc A.α A.αn : Fin (N + 1) → K) i)))
        ≤ 1 := exp_le_one_iff.mpr (by
          have := log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
          have : 0 ≤ ∑ i, logHeight₁ ((Fin.snoc A.α A.αn : Fin (N + 1) → K) i) :=
            Finset.sum_nonneg fun _ _ ↦ zero_le_logHeight₁ _
          have : (0 : ℝ) ≤ L := Nat.cast_nonneg _
          nlinarith)
    rw [hsep]; linarith
  have hlower : sep ^ Dg ≤ ‖(p i₀ : ℂ) * (i₀.1.factorial : ℂ) *
      (∏ ψ ∈ Ψ, (Wf i₀ - ψ)) ^ (i₀.1 + 1)‖ := by
    rw [norm_mul, norm_mul, norm_pow, norm_prod, Complex.norm_natCast, Complex.norm_intCast]
    have hp1 : (1 : ℝ) ≤ |(p i₀ : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hpi₀
    have hf1 : (1 : ℝ) ≤ i₀.1.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hprod : sep ^ Ψ.card ≤ ∏ ψ ∈ Ψ, ‖Wf i₀ - ψ‖ := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ ↦ hsep0.le) fun ψ hψ ↦ ?_
      obtain ⟨hne, hψS⟩ := Finset.mem_erase.mp hψ
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hψS
      have := sep_le_norm_W_sub hℓ hℓn hrel hind hi₀S hj (Ne.symm hne)
      simpa [hsep, hD_def] using this
    have hexp : Ψ.card * (i₀.1 + 1) ≤ Dg := by
      rw [hDg_def, natDegree_extractPoly]; nlinarith
    calc sep ^ Dg ≤ sep ^ (Ψ.card * (i₀.1 + 1)) := pow_le_pow_of_le_one hsep0.le hsep1 hexp
      _ = (sep ^ Ψ.card) ^ (i₀.1 + 1) := pow_mul _ _ _
      _ ≤ (∏ ψ ∈ Ψ, ‖Wf i₀ - ψ‖) ^ (i₀.1 + 1) := pow_le_pow_left₀ (by positivity) hprod _
      _ ≤ |(p i₀ : ℝ)| * i₀.1.factorial * (∏ ψ ∈ Ψ, ‖Wf i₀ - ψ‖) ^ (i₀.1 + 1) := by
          have h0 : 0 ≤ (∏ ψ ∈ Ψ, ‖Wf i₀ - ψ‖) ^ (i₀.1 + 1) := by positivity
          nlinarith [mul_le_mul hp1 hf1 zero_le_one (by positivity)]
  -- compare
  have hmain : sep ^ Dg ≤ (Dg + 1) * ((1 + Ar) ^ Dg * exp (-(t : ℝ) ^ (k ^ 2))) := by
    rw [← hext] at hlower
    exact hlower.trans hupper
  have hA0 : 0 ≤ Ar := by positivity
  -- take logarithms
  have hlog := log_le_log (by positivity) hmain
  have hR : log ((Dg + 1) * ((1 + Ar) ^ Dg * exp (-(t : ℝ) ^ (k ^ 2)))) =
      log (Dg + 1) + (Dg * log (1 + Ar) + -(t : ℝ) ^ (k ^ 2)) := by
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_exp]
  rw [log_pow, hR] at hlog
  have hlogsep : log sep = -(log 2 + (D * log 2 +
      L * ∑ i, logHeight₁ ((Fin.snoc A.α A.αn : Fin (N + 1) → K) i))) := by
    rw [hsep, log_mul (by norm_num) (exp_pos _).ne', log_exp, one_div, log_inv]
    ring
  have hsumh : ∑ i, logHeight₁ ((Fin.snoc A.α A.αn : Fin (N + 1) → K) i) ≤ (N + 1) * B := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have : ∑ r, logHeight₁ (A.α r) ≤ N * B := by
      simpa using Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hα r
    linarith
  have hx1 : (1 : ℝ) ≤ t := by exact_mod_cast ht0
  have hLcast : ((L : ℕ) : ℝ) = (t : ℝ) ^ (2 * k - 2) := by rw [hL_def]; push_cast; rfl
  have hDgR : (Dg : ℝ) ≤ 2 * ((t : ℝ) ^ (2 * k - 2) + 1) ^ (N + 3) := by
    rw [← hLcast]; exact_mod_cast hDgle
  have hnum := lemma8_numerics (N := N) (k := k) hx1 hB hD (Nat.cast_nonneg Dg) hDgR
  have hLB : (L : ℝ) * ∑ i, logHeight₁ ((Fin.snoc A.α A.αn : Fin (N + 1) → K) i) ≤
      (L : ℝ) * ((N + 1) * B) := mul_le_mul_of_nonneg_left hsumh (Nat.cast_nonneg _)
  -- `t^{k²} ≥ t · t^{(2k−2)(N+4)} > C t^{(2k−2)(N+4)}`
  have hpowE : (t : ℝ) * (t : ℝ) ^ ((2 * k - 2) * (N + 4)) ≤ (t : ℝ) ^ (k ^ 2) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (lemma8_exponent hk)
  have hE1 : (1 : ℝ) ≤ (t : ℝ) ^ ((2 * k - 2) * (N + 4)) := one_le_pow₀ hx1
  have hC : lemma8Const N B D * (t : ℝ) ^ ((2 * k - 2) * (N + 4)) <
      (t : ℝ) * (t : ℝ) ^ ((2 * k - 2) * (N + 4)) :=
    mul_lt_mul_of_pos_right ht2 (by positivity)
  rw [hLcast] at hLB hlogsep
  have hDg0 : (0 : ℝ) ≤ Dg := Nat.cast_nonneg _
  have hkey : (Dg : ℝ) * log sep ≥
      -((Dg : ℝ) * (log 2 + D * log 2 + (t : ℝ) ^ (2 * k - 2) * ((N + 1) * B))) := by
    rw [hlogsep]
    nlinarith [mul_le_mul_of_nonneg_left hLB hDg0]
  rw [hAr_def, hLcast] at hlog
  linarith only [hlog, hkey, hnum, hC, hpowE]

end AlgData

end Matveev.Baker

end Mod_Matveev_Baker_Lemma8

-- ============================================================================
-- Module: Matveev.Baker.Theorem21
-- ============================================================================
section Mod_Matveev_Baker_Theorem21

/-!
# Baker's theorem (Theorem 2.1 of *Transcendental Number Theory*)

Blueprint B0 and the target of milestone M5a.

> **Theorem 2.1.** If `α₁, …, αₙ` are nonzero algebraic numbers such that `log α₁, …, log αₙ`
> are linearly independent over `ℚ`, then `1, log α₁, …, log αₙ` are linearly independent over
> the field of algebraic numbers. (Any determinations of the logarithms may be used.)

* `AlgData.false_of_numberField`: inside a number field, the hypotheses of `lemma8` that are
  not "data" (the common denominator `δ`, the house bound `G`, the size and height bound `B`,
  the parameter `k`) are produced automatically.
* `baker`: the statement over `ℂ`. If `β₀ + Σ βᵢ ℓᵢ = 0` with not all `β` zero, normalize a
  nonzero `β_{i₁}` to `−1`, move `i₁` to the last position (`Fin.succAbove`), and work in the
  number field `ℚ(α, β)` with `σ` its inclusion into `ℂ`.
-/

open Real Height NumberField

namespace Matveev.Baker

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ}

/-- **Baker's contradiction in a number field.** If `ℓₙ = σ β₀ + Σ_r σ(β_r) ℓ_r` where
`exp ℓ_r = σ α_r`, `exp ℓₙ = σ αₙ`, and `ℓ_0, …, ℓ_{N−1}, ℓₙ` are linearly independent over `ℚ`,
we reach a contradiction. -/
theorem false_of_numberField (A : AlgData K N) (σ : K →+* ℂ) (ℓ : Fin N → ℂ) (ℓn : ℂ)
    (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r)) (hℓn : Complex.exp ℓn = σ A.αn)
    (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    (hind : LinearIndependent ℚ (Fin.snoc ℓ ℓn : Fin (N + 1) → ℂ)) : False := by
  classical
  -- a common denominator
  let s : Finset K :=
    Finset.univ.image A.α ∪ {A.αn} ∪ Finset.univ.image A.β ∪ {A.β₀}
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples ℤ ℚ s
  set δ := y.natAbs with hδ_def
  have hδ : 0 < δ := Int.natAbs_pos.mpr hy0
  have hint : ∀ x ∈ s, IsIntegral ℤ ((δ : K) * x) := fun x hx ↦ by
    have h := hy x hx
    rw [zsmul_eq_mul] at h
    rcases Int.natAbs_eq y with h' | h'
    · have e : ((δ : ℕ) : K) = (y : K) := by
        conv_rhs => rw [h']
        simp [hδ_def]
      rw [e]; exact h
    · have e : ((δ : ℕ) : K) = -(y : K) := by
        conv_rhs => rw [h']
        simp [hδ_def]
      rw [e, neg_mul]; exact h.neg
  have hmα : ∀ r, A.α r ∈ s := fun r ↦ by simp [s]
  have hmαn : A.αn ∈ s := by simp [s]
  have hmβ : ∀ r, A.β r ∈ s := fun r ↦ by simp [s]
  have hmβ₀ : A.β₀ ∈ s := by simp [s]
  -- the house bound
  set G : ℝ := 1 + δ + ∑ x ∈ s, house ((δ : K) * x) with hG_def
  have hsum0 : 0 ≤ ∑ x ∈ s, house ((δ : K) * x) := Finset.sum_nonneg fun _ _ ↦ house_nonneg _
  have hG : 1 ≤ G := by have := (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ); linarith
  have hδG : (δ : ℝ) ≤ G := by linarith
  have hhouse : ∀ x ∈ s, house ((δ : K) * x) ≤ G := fun x hx ↦ by
    have := Finset.single_le_sum (fun x _ ↦ house_nonneg ((δ : K) * x)) hx
    have := (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)
    linarith
  -- the size and height bound
  set s1 := ∑ r, ‖σ (A.β r)‖
  set s2 := ∑ r, ‖ℓ r‖
  set s3 := ∑ r, |log ‖ℓ r‖|
  set s4 := ∑ r, logHeight₁ (A.α r)
  set s5 := ∑ r, logHeight₁ (A.β r)
  have e1 : ∀ r, ‖σ (A.β r)‖ ≤ s1 := fun r ↦
    Finset.single_le_sum (fun i _ ↦ norm_nonneg (σ (A.β i))) (Finset.mem_univ r)
  have e2 : ∀ r, ‖ℓ r‖ ≤ s2 := fun r ↦
    Finset.single_le_sum (fun i _ ↦ norm_nonneg (ℓ i)) (Finset.mem_univ r)
  have e3 : ∀ r, |log ‖ℓ r‖| ≤ s3 := fun r ↦
    Finset.single_le_sum (fun i _ ↦ abs_nonneg (log ‖ℓ i‖)) (Finset.mem_univ r)
  have e4 : ∀ r, logHeight₁ (A.α r) ≤ s4 := fun r ↦
    Finset.single_le_sum (fun i _ ↦ zero_le_logHeight₁ (A.α i)) (Finset.mem_univ r)
  have e5 : ∀ r, logHeight₁ (A.β r) ≤ s5 := fun r ↦
    Finset.single_le_sum (fun i _ ↦ zero_le_logHeight₁ (A.β i)) (Finset.mem_univ r)
  have n1 : 0 ≤ s1 := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have n2 : 0 ≤ s2 := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have n3 : 0 ≤ s3 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have n4 : 0 ≤ s4 := Finset.sum_nonneg fun _ _ ↦ zero_le_logHeight₁ _
  have n5 : 0 ≤ s5 := Finset.sum_nonneg fun _ _ ↦ zero_le_logHeight₁ _
  have n6 := norm_nonneg (σ A.β₀)
  have n7 := norm_nonneg ℓn
  have n8 := zero_le_logHeight₁ A.αn
  have n9 := zero_le_logHeight₁ A.β₀
  set B : ℝ := 1 + (s1 + ‖σ A.β₀‖ + s2 + ‖ℓn‖ + s3 + s4 + logHeight₁ A.αn + s5 +
    logHeight₁ A.β₀) with hB_def
  exact lemma8 hℓ hℓn hrel hind hδ hG hδG (fun r ↦ hint _ (hmα r)) (hint _ hmαn)
    (fun r ↦ hint _ (hmβ r)) (hint _ hmβ₀) (fun r ↦ hhouse _ (hmα r)) (hhouse _ hmαn)
    (fun r ↦ hhouse _ (hmβ r)) (hhouse _ hmβ₀) (B := B) (by linarith)
    (fun r ↦ by linarith [e1 r]) (by linarith) (fun r ↦ by linarith [e2 r]) (by linarith)
    (fun r ↦ by linarith [e3 r]) (fun r ↦ by linarith [e4 r]) (by linarith)
    (fun r ↦ by linarith [e5 r]) (by linarith) (k := 2 * N + 8) le_rfl

end AlgData

/-- **Baker's theorem** (*Transcendental Number Theory*, Theorem 2.1). Let `ℓ₁, …, ℓₙ` be
logarithms of algebraic numbers `α₁, …, αₙ` (`exp ℓᵢ = αᵢ`), linearly independent over `ℚ`. If
`β₀ + Σᵢ βᵢ ℓᵢ = 0` with algebraic `β₀, β₁, …, βₙ`, then all the `β` are zero. -/
theorem baker {n : ℕ} (α ℓ : Fin n → ℂ) (hα : ∀ i, IsAlgebraic ℚ (α i))
    (hℓ : ∀ i, Complex.exp (ℓ i) = α i) (hind : LinearIndependent ℚ ℓ)
    (β₀ : ℂ) (β : Fin n → ℂ) (hβ₀ : IsAlgebraic ℚ β₀) (hβ : ∀ i, IsAlgebraic ℚ (β i))
    (h : β₀ + ∑ i, β i * ℓ i = 0) : β₀ = 0 ∧ β = 0 := by
  classical
  by_cases hb : β = 0
  · subst hb
    simpa using h
  exfalso
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hb
  simp only [Pi.zero_apply] at hi₁
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by have := i₁.pos; omega⟩
  -- the number field `ℚ(α, β)`
  let S : Set ℂ := Set.range α ∪ Set.range β ∪ {β₀}
  let K := IntermediateField.adjoin ℚ S
  have hSint : ∀ x ∈ S, IsIntegral ℚ x := by
    rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | hx)
    · exact (hα i).isIntegral
    · exact (hβ i).isIntegral
    · rw [Set.mem_singleton_iff.mp hx]; exact hβ₀.isIntegral
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hSint
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have : NumberField K := ⟨⟩
  let ofS : ∀ x ∈ S, K := fun x hx ↦ ⟨x, IntermediateField.subset_adjoin ℚ S hx⟩
  let a : Fin (N + 1) → K := fun i ↦ ofS (α i) (by simp [S])
  let b : Fin (N + 1) → K := fun i ↦ ofS (β i) (by simp [S])
  let b₀ : K := ofS β₀ (by simp [S])
  let σ : K →+* ℂ := (IntermediateField.val K).toRingHom
  have hσa : ∀ i, σ (a i) = α i := fun i ↦ rfl
  have hσb : ∀ i, σ (b i) = β i := fun i ↦ rfl
  have hσb₀ : σ b₀ = β₀ := rfl
  -- the normalized relation, with `i₁` moved to the end
  let A : AlgData K N := ⟨fun r ↦ a (i₁.succAbove r), a i₁,
    fun r ↦ -b (i₁.succAbove r) / b i₁, -b₀ / b i₁⟩
  have hrel : ℓ i₁ = σ A.β₀ + ∑ r, σ (A.β r) * ℓ (i₁.succAbove r) := by
    simp only [A, map_div₀, map_neg, hσb, hσb₀]
    rw [Fin.sum_univ_succAbove _ i₁] at h
    have e : ∑ r, -β (i₁.succAbove r) / β i₁ * ℓ (i₁.succAbove r) =
        -(∑ r, β (i₁.succAbove r) * ℓ (i₁.succAbove r)) / β i₁ := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [e, ← add_div, eq_div_iff hi₁]
    linear_combination h
  -- independence of the reindexed logarithms
  let f : Fin (N + 1) → Fin (N + 1) := Fin.snoc (fun r ↦ i₁.succAbove r) i₁
  have hf : Function.Injective f := by
    intro x y hxy
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => rfl
      | cast r =>
        simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at hxy
        exact absurd hxy.symm (Fin.succAbove_ne i₁ r)
    | cast r =>
      induction y using Fin.lastCases with
      | last =>
        simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at hxy
        exact absurd hxy (Fin.succAbove_ne i₁ r)
      | cast r' =>
        simp only [f, Fin.snoc_castSucc] at hxy
        rw [Fin.succAbove_right_inj.mp hxy]
  have hcomp : (Fin.snoc (fun r ↦ ℓ (i₁.succAbove r)) (ℓ i₁) : Fin (N + 1) → ℂ) = ℓ ∘ f := by
    funext x
    induction x using Fin.lastCases with
    | last => simp [f]
    | cast r => simp [f]
  have hind' : LinearIndependent ℚ
      (Fin.snoc (fun r ↦ ℓ (i₁.succAbove r)) (ℓ i₁) : Fin (N + 1) → ℂ) := by
    rw [hcomp]; exact hind.comp f hf
  exact AlgData.false_of_numberField A σ (fun r ↦ ℓ (i₁.succAbove r)) (ℓ i₁)
    (fun r ↦ by rw [hℓ]; rfl) (by rw [hℓ]; rfl) hrel hind'

end Matveev.Baker

end Mod_Matveev_Baker_Theorem21


-- ============================================================================
-- Application to MathOverflow 151684
-- ============================================================================
section MO151684

private def realAlgSubfield : Subfield ℝ where
  carrier := {x : ℝ | IsAlgebraic ℚ x}
  zero_mem' := isAlgebraic_zero
  one_mem' := isAlgebraic_one
  add_mem' hx hy :=
    ((isAlgebraic_iff_isIntegral.mp hx).add (isAlgebraic_iff_isIntegral.mp hy)).isAlgebraic
  mul_mem' hx hy :=
    ((isAlgebraic_iff_isIntegral.mp hx).mul (isAlgebraic_iff_isIntegral.mp hy)).isAlgebraic
  neg_mem' hx := (isAlgebraic_iff_isIntegral.mp hx).neg.isAlgebraic
  inv_mem' _ hx := IsAlgebraic.inv_iff.mpr hx

private lemma E_le_algebraic : ∀ x ∈ OMA.S_mo_151684.E, IsAlgebraic ℚ x := by
  have hle : OMA.S_mo_151684.E ≤ realAlgSubfield :=
    sInf_le fun x hx hxpos => by
      change IsAlgebraic ℚ (Real.sqrt x)
      refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
      rw [Real.sq_sqrt hxpos.le]
      exact hx
  exact fun x hx => hle hx

private lemma cos_algebraic_of_sin {t : ℝ} (h : IsAlgebraic ℚ (Real.sin t)) :
    IsAlgebraic ℚ (Real.cos t) := by
  refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
  rw [Real.cos_sq']
  exact ((isIntegral_one (R := ℚ)).sub ((isAlgebraic_iff_isIntegral.mp h).pow 2)).isAlgebraic

private lemma isAlgebraic_I : IsAlgebraic ℚ Complex.I := by
  refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
  rw [Complex.I_sq]
  exact (isIntegral_one (R := ℚ)).neg.isAlgebraic

private lemma exp_I_algebraic {t : ℝ} (h : IsAlgebraic ℚ (Real.sin t)) :
    IsAlgebraic ℚ (Complex.exp ((t : ℂ) * Complex.I)) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hc : IsAlgebraic ℚ ((Real.cos t : ℝ) : ℂ) := (cos_algebraic_of_sin h).algebraMap
  have hs : IsAlgebraic ℚ ((Real.sin t : ℝ) : ℂ) := h.algebraMap
  exact ((isAlgebraic_iff_isIntegral.mp hc).add
    ((isAlgebraic_iff_isIntegral.mp hs).mul (isAlgebraic_iff_isIntegral.mp isAlgebraic_I))).isAlgebraic

theorem OMA.solution : type_of% @OMA.S_mo_151684.main := by
  intro x α β hxE hxQ hsinα hsinβ hα hβ hyE
  set y : ℝ := α + x * β with hy_def
  have hxA : IsAlgebraic ℚ (x : ℂ) := (E_le_algebraic x hxE).algebraMap
  have hyA : IsAlgebraic ℚ (y : ℂ) := (E_le_algebraic y hyE).algebraMap
  have heα : IsAlgebraic ℚ (Complex.exp ((α : ℂ) * Complex.I)) :=
    exp_I_algebraic (E_le_algebraic _ hsinα)
  have heβ : IsAlgebraic ℚ (Complex.exp ((β : ℂ) * Complex.I)) :=
    exp_I_algebraic (E_le_algebraic _ hsinβ)
  have hyIA : IsAlgebraic ℚ (-((y : ℂ) * Complex.I)) :=
    ((isAlgebraic_iff_isIntegral.mp hyA).mul (isAlgebraic_iff_isIntegral.mp isAlgebraic_I)).neg.isAlgebraic
  by_cases hind : LinearIndependent ℚ ![((α : ℂ) * Complex.I), ((β : ℂ) * Complex.I)]
  · have hrel : -((y : ℂ) * Complex.I) +
        ∑ i : Fin 2, (![(1 : ℂ), (x : ℂ)] i) * (![((α : ℂ) * Complex.I), ((β : ℂ) * Complex.I)] i) = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hy_def]
      push_cast
      ring
    have hres := Matveev.Baker.baker (n := 2)
      (α := ![Complex.exp ((α : ℂ) * Complex.I), Complex.exp ((β : ℂ) * Complex.I)])
      (ℓ := ![((α : ℂ) * Complex.I), ((β : ℂ) * Complex.I)])
      (fun i => by fin_cases i <;> assumption)
      (fun i => by fin_cases i <;> rfl)
      hind
      (-((y : ℂ) * Complex.I))
      ![(1 : ℂ), (x : ℂ)]
      hyIA
      (fun i => by fin_cases i; exact isAlgebraic_one; exact hxA)
      hrel
    have := congrFun hres.2 0
    simp at this
  · rw [Fintype.linearIndependent_iff] at hind
    push Not at hind
    obtain ⟨g, hg, i, hi⟩ := hind
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Algebra.smul_def, eq_ratCast] at hg
    have hg' : (((g 0 : ℝ) * α + (g 1 : ℝ) * β : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast
      linear_combination hg
    have hlin : (g 0 : ℝ) * α + (g 1 : ℝ) * β = 0 := by
      rcases mul_eq_zero.mp hg' with h0 | hI
      · exact Complex.ofReal_eq_zero.mp h0
      · exact absurd hI Complex.I_ne_zero
    have hg0 : g 0 ≠ 0 := by
      intro hg0
      have hg1 : g 1 ≠ 0 := by
        fin_cases i
        · exact absurd hg0 hi
        · exact hi
      have h0 : (g 1 : ℝ) * β = 0 := by
        simpa [hg0] using hlin
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact hg1 (Rat.cast_eq_zero.mp h1)
      · exact hβ h2
    set q : ℚ := -(g 1 / g 0)
    have hg0R : (g 0 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg0
    have hαq : α = (q : ℝ) * β := by
      simp only [q, Rat.cast_neg, Rat.cast_div]
      field_simp
      linarith
    have hβI : ((β : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hβ) Complex.I_ne_zero
    have hind1 : LinearIndependent ℚ (fun (_ : Fin 1) => (β : ℂ) * Complex.I) := by
      rw [Fintype.linearIndependent_iff]
      intro f hf j
      have h0 : f 0 • ((β : ℂ) * Complex.I) = 0 := by simpa using hf
      rw [Algebra.smul_def, mul_eq_zero] at h0
      rcases h0 with hq | hβ0
      · fin_cases j
        simpa using hq
      · exact absurd hβ0 hβI
    have hqxA : IsAlgebraic ℚ ((q : ℂ) + (x : ℂ)) :=
      ((isAlgebraic_iff_isIntegral.mp (isAlgebraic_ratCast ℚ q)).add
        (isAlgebraic_iff_isIntegral.mp hxA)).isAlgebraic
    have hrel1 : -((y : ℂ) * Complex.I) +
        ∑ _j : Fin 1, ((q : ℂ) + (x : ℂ)) * ((β : ℂ) * Complex.I) = 0 := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hy_def, hαq]
      push_cast
      ring
    have hres1 := Matveev.Baker.baker (n := 1)
      (α := fun _ => Complex.exp ((β : ℂ) * Complex.I))
      (ℓ := fun _ => (β : ℂ) * Complex.I)
      (fun _ => heβ) (fun _ => rfl) hind1
      (-((y : ℂ) * Complex.I))
      (fun _ => (q : ℂ) + (x : ℂ))
      hyIA (fun _ => hqxA) hrel1
    have hqx0 : (q : ℂ) + (x : ℂ) = 0 := congrFun hres1.2 0
    have hqxR : (q : ℝ) + x = 0 := by
      apply Complex.ofReal_eq_zero.mp
      push_cast
      exact hqx0
    exact hxQ ⟨-q, by push_cast; linarith⟩

end MO151684

