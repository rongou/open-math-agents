import Mathlib

/-!
# Classicality theorems for Hilbert eigenforms of low weight

Source: https://mathoverflow.net/questions/362524
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:
* The source recalls Coleman's classicality criterion over `Q` (slope `< k-1`, with the boundary
  slope `= k-1` excluded exactly when the form is not in the image of `theta^(k-1)`,
  `theta = q d/dq`) and asks for the analogue for a normalized overconvergent cuspidal Hilbert
  eigenform `f` of finite slope, of weight `[k,1,w]` with `k >= 2`, over a totally real quadratic
  field `F`, at level divisible by `p`, with `theta` the Goren-Kassaei theta operator for the
  first embedding.
* Literature resolution encoded here: for overconvergent Hilbert modular forms the full
  classicality criteria are known with slope bounds at every prime above `p`. Bijakowski
  (arXiv:1504.07420) proved classicality under
  `val_p(a_p) < (1/e_p) inf_{tau in Sigma_p} k_tau - f_p` (ramification allowed), and Tian-Xiao
  improved this, for `p` unramified, to the optimal bound conjectured by Breuil:
  `val_p(a_p) < inf_{tau in Sigma_p} k_tau - 1`. For partial weights the meaningful conclusion is
  partial classicality in the sense of Breuil: Hsu (arXiv:2109.00470, Theorem 3.1) proved that
  if `val_p(a_p) < inf_{tau in I cap Sigma_p} k_tau - f_p` for a subset `I` of embeddings, then
  `f` is `I`-classical. The three conjuncts of `main` are respectively this optimal full
  classicality bound, this partial classicality bound for `I = {first embedding}` in weight
  `[k,1,w]`, and the boundary-slope clause, modelled on Coleman's boundary case with the
  Goren-Kassaei theta operator for the first embedding (the boundary form being Breuil's
  conjecture in this generality). Note that for the second embedding of weight `1` the full
  bound at its prime is `slope < 0`, so partial classicality is the substantive conclusion in
  the source's partial-weight situation.
* Encoding: Mathlib has no Hilbert modular forms, no overconvergent eigenforms and no
  Goren-Kassaei theta operators, so the overconvergent form space, its classical and
  `I`-classical subspaces, the `U_p` operators, a normalized cuspidal eigenform `f`, its
  eigenvalues at primes above `p` in `C_p`, their slopes, and the theta operator are taken as
  primitive algebraic data, following the pattern of the source setup. The field `F` is a
  totally real quadratic number field with its two embeddings recorded; `p` is assumed
  unramified in `F`, encoded by `P^2` not dividing `(p)` at primes above `p` (the hypothesis in
  Hsu and Tian-Xiao; Bijakowski's ramified bound is not encoded). Residue degrees in the
  quadratic unramified case are recorded directly: `1` at split primes and `2` at the inert
  prime. The slope of an eigenvalue `a` is `-log_p ||a||`.
-/

namespace OMA.S_mo_362524

/-- Data of the source setup: a totally real quadratic field `F`, an unramified prime `p`, level
divisible by `p`, the primes above `p`, an overconvergent form space over `C_p` with classical
and partially classical subspaces, a normalized cuspidal eigenform `f` of weight `[k,1,w]` and
finite slope, its `U_p` eigenvalues and slopes, and the theta operator for the first embedding. -/
structure HilbertClassicalityData
    (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (Over : Type) [AddCommGroup Over] [Module (PadicComplex p) Over] where
  /-- `F` is quadratic over `Q`. -/
  hFdeg : Module.finrank ℚ F = 2
  /-- The two embeddings of `F` into the complex numbers. -/
  emb1 : F →+* ℂ
  emb2 : F →+* ℂ
  emb1_ne : emb1 ≠ emb2
  emb_all : ∀ σ : F →+* ℂ, σ = emb1 ∨ σ = emb2
  /-- `F` is totally real: both embeddings are real-valued. -/
  totallyReal1 : ∀ x : F, (emb1 x).im = 0
  totallyReal2 : ∀ x : F, (emb2 x).im = 0
  /-- The prime of `F` induced by the first embedding (through a fixed identification
  of the complex numbers with the algebraic closure of `Q_p`, suppressed here). -/
  primeOfEmb1 : Ideal (NumberField.RingOfIntegers F)
  /-- The prime of `F` induced by the second embedding. -/
  primeOfEmb2 : Ideal (NumberField.RingOfIntegers F)
  /-- The level `n`, divisible by `p`. -/
  level : Ideal (NumberField.RingOfIntegers F)
  level_dvd : Ideal.span {(p : NumberField.RingOfIntegers F)} ∣ level
  /-- The finite set of primes of `F` above `p`. -/
  primesAbove : Finset (Ideal (NumberField.RingOfIntegers F))
  primesAbove_prime : ∀ P ∈ primesAbove, Ideal.IsPrime P ∧
    P ∣ Ideal.span {(p : NumberField.RingOfIntegers F)}
  primesAbove_maximal : ∀ P : Ideal (NumberField.RingOfIntegers F), Ideal.IsPrime P →
    P ∣ Ideal.span {(p : NumberField.RingOfIntegers F)} → P ∈ primesAbove
  primeOfEmb1_mem : primeOfEmb1 ∈ primesAbove
  primeOfEmb2_mem : primeOfEmb2 ∈ primesAbove
  /-- `p` is unramified in `F`: no prime above `p` has its square dividing `(p)`. -/
  unramified : ∀ P ∈ primesAbove, ¬ (P * P ∣ Ideal.span {(p : NumberField.RingOfIntegers F)})
  /-- Residue degrees: `1` at split primes, `2` at the inert prime. -/
  resDeg : Ideal (NumberField.RingOfIntegers F) → ℕ
  resDeg_split : primeOfEmb1 ≠ primeOfEmb2 → ∀ P ∈ primesAbove, resDeg P = 1
  resDeg_inert : primeOfEmb1 = primeOfEmb2 → resDeg primeOfEmb1 = 2
  /-- The first weight component `k >= 2` of `[k,1,w]`. -/
  k : ℕ
  hk : 2 ≤ k
  /-- The parallel weight component `w`. -/
  w : ℤ
  /-- The space of overconvergent Hilbert modular forms, the classical subspace, and the
  subspace of forms classical at the first embedding. -/
  classicalForms : Submodule (PadicComplex p) Over
  iClassicalForms : Submodule (PadicComplex p) Over
  classical_le_iClassical : classicalForms ≤ iClassicalForms
  /-- The cuspidal subspace, and the eigenform `f`. -/
  cuspidalForms : Submodule (PadicComplex p) Over
  f : Over
  hf_cuspidal : f ∈ cuspidalForms
  /-- Normalization: the first Fourier coefficient of `f` is `1`. -/
  coeff1 : Over →ₗ[PadicComplex p] PadicComplex p
  hf_norm : coeff1 f = 1
  /-- The `U_P` operators at primes of `F`. -/
  Uop : Ideal (NumberField.RingOfIntegers F) → Over →ₗ[PadicComplex p] Over
  /-- The eigenvalue of `f` for `U_P`, for `P` above `p`. -/
  eigenvalue : Ideal (NumberField.RingOfIntegers F) → PadicComplex p
  hf_eigen : ∀ P ∈ primesAbove, Uop P f = eigenvalue P • f
  /-- Finite slope: the eigenvalues at primes above `p` are nonzero. -/
  eigenvalue_ne : ∀ P ∈ primesAbove, eigenvalue P ≠ 0
  /-- The slope `val_p(a_P) = -log_p ||a_P||` at primes above `p`. -/
  slope : Ideal (NumberField.RingOfIntegers F) → ℚ
  slope_eq : ∀ P ∈ primesAbove,
    (slope P : ℝ) = -Real.logb (p : ℝ) ‖eigenvalue P‖
  /-- The Goren-Kassaei theta operator for the first embedding. -/
  theta1 : Over →ₗ[PadicComplex p] Over

theorem main :
    ∀ {F : Type} [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
      {Over : Type} [AddCommGroup Over] [Module (PadicComplex p) Over]
      (D : HilbertClassicalityData F p Over),
      ((∀ P ∈ D.primesAbove,
          (D.primeOfEmb1 = P → D.slope P < (D.k : ℚ) - 1) ∧
          (D.primeOfEmb2 = P → D.slope P < 1 - 1)) → D.f ∈ D.classicalForms) ∧
      ((∀ P ∈ D.primesAbove, D.primeOfEmb1 = P →
          D.slope P < (D.k : ℚ) - (D.resDeg P : ℚ)) → D.f ∈ D.iClassicalForms) ∧
      ((∀ P ∈ D.primesAbove, D.primeOfEmb1 = P →
          D.slope P = (D.k : ℚ) - (D.resDeg P : ℚ)) →
        (¬ ∃ g : Over, (⇑D.theta1)^[D.k - 1] g = D.f) →
        D.f ∈ D.iClassicalForms) := by
  sorry

end OMA.S_mo_362524
