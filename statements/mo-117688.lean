import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Module.Defs

namespace OMA.S_mo_117688

/-!
# Signs and Conventions in the Polarization of Hodge Structures (MO 117688)

Formalization of the complete resolution of all three sign/convention questions
in MathOverflow 117688 ("sign in the polarization of Hodge structures"):

1. **Deligne polarization vs. Hodge–Riemann bilinear relations**:
   For any real vector space V equipped with a pure weight-n R-Hodge structure
   (V_C = bigoplus_{p+q=n} V^{p,q} with conj(V^{p,q}) = V^{q,p}), any chosen
   square root r of -1 in C, and any Hodge morphism psi : V x V -> R(-n),
   the real form S(x, y) = ((2 pi r)^n psi(x, h(r) y)).re (with Deligne's
   Hodge II convention h(z)|_{V^{p,q}} = z^p conj(z)^q) is symmetric and
   positive definite on V if and only if:
   - psi(y, x) = (-1)^n psi(x, y), and
   - (2 pi r)^n r^{q} (-r)^{p} psi_C(z, conj(z)) is real and strictly positive
     for every nonzero z in V^{p,q} (where q = n - p; note r^q (-r)^p = r^{q-p}
     = (-1)^n r^{p-q}).

2. **Invariance under replacing the chosen root r by -r (Question 2)**:
   Replacing r by -r negates the Tate factor (2 pi r)^n by (-1)^n AND negates
   the Weil operator h(r) by (-1)^n (since h(-r) = h(-1) h(r) = (-1)^n h(r)).
   The two factors of (-1)^n cancel identically:
     (2 pi (-r))^n psi(x, h(-r) y) = (2 pi r)^n psi(x, h(r) y),
   so the exact same psi is a polarization for both roots r and -r without
   multiplying psi by (-1)^n.

3. **Hodge II (z^p conj(z)^q) vs. Corvallis/Shimura (z^{-p} conj(z)^{-q}) (Question 3)**:
   Under Deligne's later Corvallis convention h'(z)|_{V^{p,q}} = z^{-p} conj(z)^{-q},
   the Weil operator satisfies h'(r) = h(r)^{-1} = (-1)^n h(r) = h(-r).
   Unlike replacing r by -r, switching h to h' flips only h(r) and NOT (2 pi r)^n.
   Consequently:
   - Keeping the second slot (2 pi r)^n psi(x, h'(r) y) flips the polarization
     condition by (-1)^n (matching i^{p-q} instead of i^{q-p}).
   - Putting h'(r) in the first slot (equivalently h'(r)^{-1} in the second)
     preserves the exact same polarizations as Hodge II.

4. **Origin of the Griffiths–Harris sign (-1)^{n(n-1)/2} (Question 1)**:
   In the exterior algebra of C^n, reordering the 2n basis 1-forms of
   alpha wedge conj(alpha) (for a decomposable primitive (p,q)-form
   alpha = dz_1 wedge ... wedge dz_p wedge d conj(z)_{p+1} wedge ... wedge d conj(z)_n)
   into the canonical volume ordering (dz_1, d conj(z)_1, ..., dz_n, d conj(z)_n)
   gives a permutation ghPerm p q of Fin (2 * (p + q)) whose sign is
     sign(ghPerm p q) = (-1)^{n(n-1)/2 + q}.
   Multiplying by (-2i)^n (from dz_k wedge d conj(z)_k = -2i dx_k wedge dy_k) gives
   the volume coefficient wedgeCoeff p q satisfying:
   - (-1)^{n(n-1)/2} i^{p-q} wedgeCoeff p q = 2^n > 0 (Griffiths–Harris),
   - (-1)^{n(n+1)/2} i^{q-p} wedgeCoeff p q = 2^n > 0 (Deligne Hodge II),
   and for n = 2 (weight 2), omitting (-1)^{n(n-1)/2} = -1 yields -4 < 0 for
   every (p, q) with p + q = 2, showing the Koszul sign cannot be absorbed by
   any positive normalization.
-/

/-- Addition on the complexification V x V (representing x + i y). -/
def cAdd {V : Type} [AddCommGroup V] (z w : V × V) : V × V :=
  (z.1 + w.1, z.2 + w.2)

/-- Complex scalar multiplication on the complexification V x V. -/
def cSmul {V : Type} [AddCommGroup V] [Module ℝ V] (c : ℂ) (z : V × V) : V × V :=
  (c.re • z.1 - c.im • z.2, c.im • z.1 + c.re • z.2)

/-- Complex conjugation on V x V: conj(x + i y) = x - i y. -/
def cConj {V : Type} [AddCommGroup V] (z : V × V) : V × V :=
  (z.1, -z.2)

/-- Finite sum on V x V indexed by Fin m. -/
def cSum {V : Type} [AddCommGroup V] {m : ℕ} (f : Fin m → V × V) : V × V :=
  (Finset.univ.sum (fun i => (f i).1), Finset.univ.sum (fun i => (f i).2))

/-- A pure weight-n R-Hodge structure on a real vector space V, given by
    C-linear mutually orthogonal idempotent projections proj p onto V^{p, n-p}
    summing to the identity and satisfying Hodge symmetry conj(V^{p,q}) = V^{q,p}. -/
structure HodgeStructure (n : ℕ) (V : Type) [AddCommGroup V] [Module ℝ V] where
  proj : Fin (n + 1) → (V × V) → (V × V)
  proj_add : ∀ (p : Fin (n + 1)) (z w : V × V), proj p (cAdd z w) = cAdd (proj p z) (proj p w)
  proj_smul : ∀ (p : Fin (n + 1)) (c : ℂ) (z : V × V), proj p (cSmul c z) = cSmul c (proj p z)
  proj_idem : ∀ (p : Fin (n + 1)) (z : V × V), proj p (proj p z) = proj p z
  proj_orth : ∀ (p p' : Fin (n + 1)) (z : V × V), p ≠ p' → proj p (proj p' z) = (0, 0)
  proj_sum : ∀ (z : V × V), cSum (fun p => proj p z) = z
  proj_conj : ∀ (p : Fin (n + 1)) (z : V × V),
    cConj (proj p z) = proj ⟨n - p.val, by omega⟩ (cConj z)

/-- Deligne's Hodge II convention: h(z) acts on V^{p, n-p} by z^p conj(z)^{n-p}. -/
def deligneAction {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) (z : ℂ) (v : V × V) : V × V :=
  cSum (fun p => cSmul (z ^ p.val * (starRingEnd ℂ z) ^ (n - p.val)) (H.proj p v))

/-- Deligne's Corvallis/Shimura convention: h'(z) acts on V^{p, n-p} by z^{-p} conj(z)^{-(n-p)}. -/
noncomputable def corvallisAction {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) (z : ℂ) (v : V × V) : V × V :=
  cSum (fun p => cSmul (z⁻¹ ^ p.val * (starRingEnd ℂ z)⁻¹ ^ (n - p.val)) (H.proj p v))

/-- Real-space restriction of the Hodge II Weil operator h(r) for a chosen root r of -1. -/
def weilOp {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) (r : ℂ) (x : V) : V :=
  (deligneAction H r (x, 0)).1

/-- Real-space restriction of the Corvallis Weil operator h'(r) for a chosen root r of -1. -/
noncomputable def corvallisWeilOp {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) (r : ℂ) (x : V) : V :=
  (corvallisAction H r (x, 0)).1

/-- C-bilinear extension of an R-bilinear form psi : V -> V -> C to V x V. -/
def extendC {V : Type} (ψ : V → V → ℂ) (z w : V × V) : ℂ :=
  ψ z.1 w.1 - ψ z.2 w.2 + Complex.I * (ψ z.1 w.2 + ψ z.2 w.1)

/-- A Hodge morphism psi : V x V -> R(-n) = (2 pi i)^{-n} R of pure weight-n Hodge structures. -/
structure IsHodgeBilin (n : ℕ) (π_val : ℝ) {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) (ψ : V → V → ℂ) : Prop where
  add_left : ∀ x₁ x₂ y : V, ψ (x₁ + x₂) y = ψ x₁ y + ψ x₂ y
  smul_left : ∀ (a : ℝ) (x y : V), ψ (a • x) y = (a : ℂ) * ψ x y
  add_right : ∀ x y₁ y₂ : V, ψ x (y₁ + y₂) = ψ x y₁ + ψ x y₂
  smul_right : ∀ (a : ℝ) (x y : V), ψ x (a • y) = (a : ℂ) * ψ x y
  in_tate : ∀ x y : V, ((2 * (π_val : ℂ) * Complex.I) ^ n * ψ x y).im = 0
  hodge_orth : ∀ (p p' : Fin (n + 1)) (z w : V × V),
    p.val + p'.val ≠ n → extendC ψ (H.proj p z) (H.proj p' w) = 0

/-- Deligne's Hodge II polarization condition relative to a chosen square root r of -1:
    (2 pi r)^n psi(x, h(r) y) is real, symmetric, and positive definite on V. -/
def IsDelignePolarization (n : ℕ) (π_val : ℝ) {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) (r : ℂ) (ψ : V → V → ℂ) : Prop :=
  IsHodgeBilin n π_val H ψ ∧
    (∀ x y : V,
      ((2 * (π_val : ℂ) * r) ^ n * ψ x (weilOp H r y)).re =
      ((2 * (π_val : ℂ) * r) ^ n * ψ y (weilOp H r x)).re) ∧
    (∀ x : V, x ≠ 0 →
      0 < ((2 * (π_val : ℂ) * r) ^ n * ψ x (weilOp H r x)).re)

/-- Polarization condition using the Corvallis Weil operator h'(r) in the second slot:
    (2 pi r)^n psi(x, h'(r) y) is real, symmetric, and positive definite on V. -/
def IsCorvallisPolarization (n : ℕ) (π_val : ℝ) {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) (r : ℂ) (ψ : V → V → ℂ) : Prop :=
  IsHodgeBilin n π_val H ψ ∧
    (∀ x y : V,
      ((2 * (π_val : ℂ) * r) ^ n * ψ x (corvallisWeilOp H r y)).re =
      ((2 * (π_val : ℂ) * r) ^ n * ψ y (corvallisWeilOp H r x)).re) ∧
    (∀ x : V, x ≠ 0 →
      0 < ((2 * (π_val : ℂ) * r) ^ n * ψ x (corvallisWeilOp H r x)).re)

/-- The wedge-reordering permutation on Fin (2 * (p + q)) mapping the 2n basis 1-forms
    of (dz_1 ^ ... ^ dz_p ^ d conj(z)_{p+1} ^ ... ^ d conj(z)_n) ^
       (d conj(z)_1 ^ ... ^ d conj(z)_p ^ dz_{p+1} ^ ... ^ dz_n)
    to the canonical volume ordering (dz_1, d conj(z)_1, ..., dz_n, d conj(z)_n),
    where index 2k represents dz_k and index 2k + 1 represents d conj(z)_k. -/
def ghPerm (p q : ℕ) : Equiv.Perm (Fin (2 * (p + q))) where
  toFun j :=
    if h1 : j.val < p then ⟨2 * j.val, by omega⟩
    else if h2 : j.val < p + q then ⟨2 * j.val + 1, by omega⟩
    else if h3 : j.val < p + q + p then ⟨2 * (j.val - (p + q)) + 1, by omega⟩
    else ⟨2 * (j.val - (p + q)), by omega⟩
  invFun k :=
    if h1 : k.val % 2 = 0 then
      if h2 : k.val / 2 < p then ⟨k.val / 2, by omega⟩
      else ⟨(p + q) + k.val / 2, by omega⟩
    else
      if h2 : k.val / 2 < p then ⟨(p + q) + k.val / 2, by omega⟩
      else ⟨k.val / 2, by omega⟩
  left_inv j := by
    apply Fin.ext
    by_cases h1 : j.val < p
    · simp [h1]
    · by_cases h2 : j.val < p + q
      · have hsub : ¬ (2 * j.val + 1) / 2 < p := by omega
        simp [h1, h2, hsub]; omega
      · by_cases h3 : j.val < p + q + p
        · have hsub : (2 * (j.val - (p + q)) + 1) / 2 < p := by omega
          simp [h1, h2, h3, hsub]; omega
        · have hsub : ¬ (j.val - (p + q)) < p := by omega
          simp [h1, h2, h3, hsub]; omega
  right_inv k := by
    apply Fin.ext
    by_cases h1 : k.val % 2 = 0
    · by_cases h2 : k.val / 2 < p
      · simp [h1, h2]; omega
      · have h3 : ¬ (p + q + k.val / 2) < p := by omega
        have h4 : ¬ (p + q + k.val / 2) < p + q := by omega
        have h5 : ¬ (p + q + k.val / 2) < p + q + p := by omega
        simp [h1, h2, h3, h4, h5]; omega
    · by_cases h2 : k.val / 2 < p
      · have h3 : ¬ (p + q + k.val / 2) < p := by omega
        have h4 : ¬ (p + q + k.val / 2) < p + q := by omega
        have h5 : (p + q + k.val / 2) < p + q + p := by omega
        simp [h1, h2, h3, h4, h5]; omega
      · have h3 : k.val / 2 < p + q := by omega
        simp [h1, h2, h3]; omega

/-- Coefficient of the real volume form dx_1 ^ dy_1 ^ ... ^ dx_n ^ dy_n in
    alpha ^ conj(alpha) for the decomposable primitive (p,q)-form
    alpha = dz_1 ^ ... ^ dz_p ^ d conj(z)_{p+1} ^ ... ^ d conj(z)_{p+q},
    using dz_k ^ d conj(z)_k = (-2i) dx_k ^ dy_k. -/
def wedgeCoeff (p q : ℕ) : ℂ :=
  ((Equiv.Perm.sign (ghPerm p q) : ℤ) : ℂ) * (-2 * Complex.I) ^ (p + q)

/-- Complete resolution of MO 117688 (signs and conventions in polarizations of
    pure weight-n Hodge structures). -/
theorem main :
    -- Part 1: Equivalence of Deligne's polarization condition with (-1)^n-symmetry
    -- and Hodge–Riemann positivity on V^{p, n-p} (with exact sign r^{n-p} (-r)^p = r^{q-p}).
    (∀ (n : ℕ) (π_val : ℝ) (V : Type) [AddCommGroup V] [Module ℝ V]
      (H : HodgeStructure n V) (r : ℂ) (ψ : V → V → ℂ),
      0 < π_val → r ^ 2 = -1 → IsHodgeBilin n π_val H ψ →
      (IsDelignePolarization n π_val H r ψ ↔
        (∀ x y : V, ψ y x = (-1 : ℂ) ^ n * ψ x y) ∧
        (∀ (p : Fin (n + 1)) (z : V × V),
          H.proj p z = z → z ≠ (0, 0) →
          ((2 * (π_val : ℂ) * r) ^ n * r ^ (n - p.val) * (-r) ^ p.val *
            extendC ψ z (cConj z)).im = 0 ∧
          0 < ((2 * (π_val : ℂ) * r) ^ n * r ^ (n - p.val) * (-r) ^ p.val *
            extendC ψ z (cConj z)).re))) ∧
    -- Part 2: Invariance under replacing the chosen root r of -1 by -r.
    (∀ (n : ℕ) (π_val : ℝ) (V : Type) [AddCommGroup V] [Module ℝ V]
      (H : HodgeStructure n V) (r : ℂ) (ψ : V → V → ℂ),
      r ^ 2 = -1 → IsHodgeBilin n π_val H ψ →
      (∀ x : V, weilOp H (-r) x = (-1 : ℝ) ^ n • weilOp H r x) ∧
      (∀ x y : V,
        (2 * (π_val : ℂ) * (-r)) ^ n * ψ x (weilOp H (-r) y) =
        (2 * (π_val : ℂ) * r) ^ n * ψ x (weilOp H r y)) ∧
      (IsDelignePolarization n π_val H (-r) ψ ↔ IsDelignePolarization n π_val H r ψ)) ∧
    -- Part 3: Deligne's Hodge II (z^p conj(z)^q) vs. Corvallis/Shimura (z^{-p} conj(z)^{-q}).
    (∀ (n : ℕ) (π_val : ℝ) (V : Type) [AddCommGroup V] [Module ℝ V]
      (H : HodgeStructure n V) (r : ℂ) (ψ : V → V → ℂ),
      r ^ 2 = -1 → IsHodgeBilin n π_val H ψ →
      (∀ x : V, corvallisWeilOp H r x = (-1 : ℝ) ^ n • weilOp H r x) ∧
      (∀ x : V, corvallisWeilOp H r (weilOp H r x) = x) ∧
      (IsCorvallisPolarization n π_val H r ψ ↔
        IsDelignePolarization n π_val H r (fun x y => (-1 : ℂ) ^ n * ψ x y)) ∧
      (IsDelignePolarization n π_val H r ψ ↔
        (IsHodgeBilin n π_val H ψ ∧
          (∀ x y : V,
            ((2 * (π_val : ℂ) * r) ^ n * ψ (corvallisWeilOp H r x) y).re =
            ((2 * (π_val : ℂ) * r) ^ n * ψ (corvallisWeilOp H r y) x).re) ∧
          (∀ x : V, x ≠ 0 →
            0 < ((2 * (π_val : ℂ) * r) ^ n * ψ (corvallisWeilOp H r x) x).re)))) ∧
    -- Part 4: Exact Koszul/exterior-algebra origin of the Griffiths–Harris sign (-1)^{n(n-1)/2}.
    (∀ (p q : ℕ),
      Equiv.Perm.sign (ghPerm p q) = (-1 : ℤˣ) ^ ((p + q) * (p + q - 1) / 2 + q) ∧
      (-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2) * (Complex.I ^ p * (-Complex.I) ^ q) *
        wedgeCoeff p q = (2 : ℂ) ^ (p + q) ∧
      (-1 : ℂ) ^ ((p + q) * (p + q + 1) / 2) * (Complex.I ^ q * (-Complex.I) ^ p) *
        wedgeCoeff p q = (2 : ℂ) ^ (p + q)) ∧
    -- Necessity of (-1)^{n(n-1)/2} at weight n = 2: without it, every (p,q)-form gives -4 < 0.
    (∀ (p q : ℕ), p + q = 2 →
      (Complex.I ^ p * (-Complex.I) ^ q) * wedgeCoeff p q = -4 ∧
      (Complex.I ^ q * (-Complex.I) ^ p) * wedgeCoeff p q = -4) := by
  sorry

end OMA.S_mo_117688
