import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Converse to the Leray-Hirsch Theorem for Spectral Sequences (`mo-293911`)

Formalization of MathOverflow 293911 (*fibrations of classifying spaces - Leray Hirsch
Theorem converse*):

Let `k` be a field, `A` a connected `ℕ`-graded `k`-algebra (modeling `H^*(BG; k)`),
and `H` a `ℕ`-graded `A`-module (modeling `H^*(BH; k)`) equipped with a bounded
descending `A`-compatible filtration `F^p H^n` (`F^0 H^n = H^n`, `F^{n+1} H^n = 0`).
Suppose `SS` is a first-quadrant multiplicative cohomological spectral sequence
`{E_r^{p,q}, d_r}_{r ≥ 2}` converging to `(H, F)` with product structure
`E_2^{p,q} ≅ A^p ⊗_k B^q` (where `B^q` models `H^0(BG; H^q(G/H; k))`).

If `H` is a free graded `A`-module with a homogeneous `A`-basis `{b̄_i}`, then:
1. The spectral sequence collapses at the `E_2` page: `d_r = 0` for all `r ≥ 2`.
2. The edge restrictions `b_i ∈ B^{deg i}` of the homogeneous `A`-basis `{b̄_i}` form a
   homogeneous `k`-basis of `B^*`, yielding the graded `A`-module isomorphism
   `H^* ≅ A^* ⊗_k B^*`.
-/

namespace OMA.S_mo_293911

universe u

/-- A connected `ℕ`-grading on a `k`-algebra `A` (`A^0 = k · 1` with `1 ≠ 0`). -/
structure GradedAlgebra (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] where
  deg : ℕ → Submodule k A
  one_mem : (1 : A) ∈ deg 0
  mul_mem : ∀ {p q : ℕ} {x y : A}, x ∈ deg p → y ∈ deg q → x * y ∈ deg (p + q)
  connected : ∀ x ∈ deg 0, ∃ c : k, x = algebraMap k A c
  one_ne_zero : (1 : A) ≠ 0

/-- A `ℕ`-grading and first-quadrant bounded descending filtration on an `A`-module `H`,
    compatible with the graded `A`-action. -/
structure FilteredGradedModule {k A : Type u} [Field k] [Ring A] [Algebra k A]
    (gA : GradedAlgebra k A) (H : Type u) [AddCommGroup H] [Module k H] [Module A H]
    [IsScalarTower k A H] where
  deg : ℕ → Submodule k H
  smul_mem : ∀ {p q : ℕ} {a : A} {h : H}, a ∈ gA.deg p → h ∈ deg q → a • h ∈ deg (q + p)
  F : ℕ → ℕ → Submodule k H
  F_le_deg : ∀ p n, F p n ≤ deg n
  F_zero : ∀ n, F 0 n = deg n
  F_antitone : ∀ p n, F (p + 1) n ≤ F p n
  F_top_bot : ∀ n h, h ∈ F (n + 1) n → h = 0
  F_smul : ∀ {p p' n : ℕ} {a : A} {h : H},
    a ∈ gA.deg p → h ∈ F p' n → a • h ∈ F (p + p') (n + p)

/-- A homogeneous `A`-module basis of a filtered graded `A`-module `H`. -/
structure HomogeneousBasis {k A H : Type u} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup H] [Module k H] [Module A H] [IsScalarTower k A H]
    {gA : GradedAlgebra k A} (gH : FilteredGradedModule gA H) where
  ι : Type u
  bdeg : ι → ℕ
  elem : ι → H
  elem_mem : ∀ i, elem i ∈ gH.deg (bdeg i)
  span_deg : ∀ (n : ℕ) (h : H), h ∈ gH.deg n →
    ∃ (s : Finset ι) (a : ι → A),
      (∀ i ∈ s, bdeg i ≤ n ∧ a i ∈ gA.deg (n - bdeg i)) ∧
      h = ∑ i ∈ s, a i • elem i
  linIndep : ∀ (s : Finset ι) (a : ι → A),
    (∑ i ∈ s, a i • elem i) = 0 → ∀ i ∈ s, a i = 0

/-- The page-by-page algebraic data of a first-quadrant multiplicative cohomological
    spectral sequence `{E_r^{p,q}, d_r}_{r ≥ 2}` with product structure `A^p ⊗_k B^q → E_2^{p,q}`. -/
structure SerreSSBase {k A : Type u} [Field k] [Ring A] [Algebra k A]
    (gA : GradedAlgebra k A) (B : ℕ → Type u) [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    (E : ℕ → ℕ → ℕ → Type u) [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module k (E r p q)] where
  /-- Differentials `d_r : E_r^{p,q} → E_r^{r+p, q+1-r}` for `r ≥ 2` and `r ≤ q + 1`. -/
  d : ∀ (r p q : ℕ), 2 ≤ r → r ≤ q + 1 → E r p q →ₗ[k] E r (r + p) (q + 1 - r)
  /-- Product pairing `A^p × B^q → E_2^{p,q}`. -/
  prodE2 : ∀ p q, gA.deg p →ₗ[k] B q →ₗ[k] E 2 p q
  /-- `E_2^{p,q}` is spanned by pure tensors `a ⊗ b`. -/
  prodE2_span : ∀ p q (z : E 2 p q),
    ∃ (n : ℕ) (a : Fin n → gA.deg p) (b : Fin n → B q),
      z = ∑ j : Fin n, prodE2 p q (a j) (b j)
  /-- On column `p = 0`, `b ↦ 1 ⊗ b` identifies `B^q ≃ E_2^{0,q}`. -/
  prodE2_zero_bijective : ∀ q,
    Function.Bijective (fun b : B q => prodE2 0 q ⟨1, gA.one_mem⟩ b)
  /-- Multiplicative action of `A^p` on column `0` of page `r`: `A^p × E_r^{0,q} → E_r^{p,q}`. -/
  actE : ∀ r p q, gA.deg p →ₗ[k] E r 0 q →ₗ[k] E r p q
  /-- On page `E_2`, the `A^p`-action agrees with `prodE2`. -/
  actE_E2 : ∀ p q (a : gA.deg p) (b : B q),
    actE 2 p q a (prodE2 0 q ⟨1, gA.one_mem⟩ b) = prodE2 p q a b
  /-- Leibniz consequence for permanent cycles `a ∈ A^p`: if `d_r(y) = 0` then `d_r(a · y) = 0`. -/
  d_actE_eq_zero : ∀ (r p q : ℕ) (hr : 2 ≤ r) (hq : r ≤ q + 1) (a : gA.deg p) (y : E r 0 q),
    d r 0 q hr hq y = 0 → d r p q hr hq (actE r p q a y) = 0
  /-- Page transition map `ker(d_r^{p,q}) ↠ E_{r+1}^{p,q}` when `r ≤ q + 1`. -/
  step : ∀ (r p q : ℕ) (hr : 2 ≤ r) (hq : r ≤ q + 1),
    LinearMap.ker (d r p q hr hq) →ₗ[k] E (r + 1) p q
  /-- Page transition map `E_r^{p,q} ↠ E_{r+1}^{p,q}` when `r > q + 1`. -/
  step_hi : ∀ (r p q : ℕ) (_hr : 2 ≤ r) (_hq : q + 1 < r),
    E r p q →ₗ[k] E (r + 1) p q
  step_surj : ∀ r p q hr hq, Function.Surjective (step r p q hr hq)
  step_hi_surj : ∀ r p q hr hq, Function.Surjective (step_hi r p q hr hq)
  /-- In column `0`, no differentials enter, so the page transitions are injective. -/
  step_zero_inj : ∀ r q hr hq, Function.Injective (step r 0 q hr hq)
  step_hi_zero_inj : ∀ r q hr hq, Function.Injective (step_hi r 0 q hr hq)
  /-- Compatibility of page transitions with the `A^p`-action. -/
  step_actE : ∀ (r p q : ℕ) (hr : 2 ≤ r) (hq : r ≤ q + 1) (a : gA.deg p)
    (y : LinearMap.ker (d r 0 q hr hq)),
    step r p q hr hq ⟨actE r p q a y.1, d_actE_eq_zero r p q hr hq a y.1 y.2⟩ =
      actE (r + 1) p q a (step r 0 q hr hq y)
  step_hi_actE : ∀ (r p q : ℕ) (hr : 2 ≤ r) (hq : q + 1 < r) (a : gA.deg p) (y : E r 0 q),
    step_hi r p q hr hq (actE r p q a y) = actE (r + 1) p q a (step_hi r 0 q hr hq y)
  /-- Every `d_r`-boundary `d_r(y) ∈ E_r^{r, q+1-r}` vanishes on page `r + 1`. -/
  step_kill_im : ∀ (r q : ℕ) (hr : 2 ≤ r) (hq : r ≤ q + 1) (y : E r 0 q)
    (hnext : r ≤ q + 1 - r + 1)
    (hker : d r 0 q hr hq y ∈ LinearMap.ker (d r r (q + 1 - r) hr hnext)),
    step r r (q + 1 - r) hr hnext ⟨d r 0 q hr hq y, hker⟩ = 0
  step_hi_kill_im : ∀ (r q : ℕ) (hr : 2 ≤ r) (hq : r ≤ q + 1) (y : E r 0 q)
    (hnext : q + 1 - r + 1 < r),
    step_hi r r (q + 1 - r) hr hnext (d r 0 q hr hq y) = 0

/-- Canonical transition map `E_2^{p,q} → E_r^{p,q}` when all outgoing differentials
    `d_s^{p,q}` vanish for `2 ≤ s < r`. -/
def toPage {k A : Type u} [Field k] [Ring A] [Algebra k A]
    {gA : GradedAlgebra k A} {B : ℕ → Type u} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {E : ℕ → ℕ → ℕ → Type u} [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module k (E r p q)]
    (SS : SerreSSBase gA B E) (p q : ℕ) :
    ∀ (r : ℕ) (_hr : 2 ≤ r)
      (_hzero : ∀ s (hs2 : 2 ≤ s) (_hsr : s < r) (hsq : s ≤ q + 1), SS.d s p q hs2 hsq = 0),
      E 2 p q →ₗ[k] E r p q
  | 0, hr, _ => absurd hr (by omega)
  | 1, hr, _ => absurd hr (by omega)
  | 2, _, _ => LinearMap.id
  | r + 3, _, hzero =>
    let prev : E 2 p q →ₗ[k] E (r + 2) p q :=
      toPage SS p q (r + 2) (by omega) (fun s hs2 hsr hsq => hzero s hs2 (by omega) hsq)
    if hq : r + 2 ≤ q + 1 then
      let inc : E (r + 2) p q →ₗ[k] LinearMap.ker (SS.d (r + 2) p q (by omega) hq) :=
        { toFun := fun x =>
            ⟨x, by
              change SS.d (r + 2) p q (by omega) hq x = 0
              rw [hzero (r + 2) (by omega) (by omega) hq]
              rfl⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      (SS.step (r + 2) p q (by omega) hq).comp (inc.comp prev)
    else
      (SS.step_hi (r + 2) p q (by omega) (by omega)).comp prev

/-- A first-quadrant multiplicative cohomological spectral sequence converging to a
    filtered graded `A`-module `(H, F)` with product structure `E_2^{p,q} ≅ A^p ⊗_k B^q`. -/
structure ProductSerreSS {k A H : Type u} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup H] [Module k H] [Module A H] [IsScalarTower k A H]
    {gA : GradedAlgebra k A} (gH : FilteredGradedModule gA H)
    (B : ℕ → Type u) [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    (E : ℕ → ℕ → ℕ → Type u) [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module k (E r p q)] where
  base : SerreSSBase gA B E
  /-- Convergence projection `F^p H^{q+p} ↠ E_∞^{p,q} = E_{q+p+2}^{p,q}` with kernel `F^{p+1}`. -/
  grProj : ∀ p q, gH.F p (q + p) →ₗ[k] E (q + p + 2) p q
  grProj_surj : ∀ p q, Function.Surjective (grProj p q)
  grProj_ker : ∀ p q (h : gH.F p (q + p)),
    grProj p q h = 0 ↔ h.1 ∈ gH.F (p + 1) (q + p)
  /-- Multiplicative compatibility of convergence for permanent-cycle rows: if `h ∈ F^0 H^q`
      projects to `1 ⊗ b` in `E_∞^{0,q}`, then `a · h ∈ F^p H^{q+p}` projects to `a ⊗ b`
      in `E_∞^{p,q}`. -/
  grProj_prod : ∀ (p q : ℕ) (a : gA.deg p) (h : gH.F 0 q) (b : B q)
    (hz0 : ∀ s (hs2 : 2 ≤ s) (_hsr : s < q + 2) (hsq : s ≤ q + 1),
      base.d s 0 q hs2 hsq = 0)
    (hzp : ∀ s (hs2 : 2 ≤ s) (_hsr : s < q + p + 2) (hsq : s ≤ q + 1),
      base.d s p q hs2 hsq = 0),
    grProj 0 q h = toPage base 0 q (q + 2) (by omega) hz0 (base.prodE2 0 q ⟨1, gA.one_mem⟩ b) →
    grProj p q ⟨a.1 • h.1, gH.F_smul a.2 h.2⟩ =
      toPage base p q (q + p + 2) (by omega) hzp (base.prodE2 p q a b)

/-- Main theorem (`mo-293911`): If `H^*` is a free graded `A^*`-module (with homogeneous basis)
    and the first-quadrant multiplicative spectral sequence converging to `H^*` has product
    structure `E_2^{p,q} ≅ A^p ⊗_k B^q`, then the spectral sequence collapses at `E_2` and the
    edge images of the homogeneous `A`-basis form a homogeneous `k`-basis of `B^*`. -/
theorem main :
    ∀ {k A H : Type u} [Field k] [Ring A] [Algebra k A]
      [AddCommGroup H] [Module k H] [Module A H] [IsScalarTower k A H]
      {B : ℕ → Type u} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
      {E : ℕ → ℕ → ℕ → Type u} [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module k (E r p q)]
      (gA : GradedAlgebra k A) (gH : FilteredGradedModule gA H)
      (B_H : HomogeneousBasis gH) (SS : ProductSerreSS gH B E),
      (∀ (r p q : ℕ) (hr : 2 ≤ r) (hq : r ≤ q + 1), SS.base.d r p q hr hq = 0) ∧
      ∃ (b : ∀ q : ℕ, {i : B_H.ι // B_H.bdeg i = q} → B q),
        (∀ (q : ℕ) (y : B q),
          ∃ (s : Finset {i : B_H.ι // B_H.bdeg i = q})
            (c : {i : B_H.ι // B_H.bdeg i = q} → k),
            y = ∑ i ∈ s, c i • b q i) ∧
        (∀ (q : ℕ) (s : Finset {i : B_H.ι // B_H.bdeg i = q})
          (c : {i : B_H.ι // B_H.bdeg i = q} → k),
          (∑ i ∈ s, c i • b q i) = 0 → ∀ i ∈ s, c i = 0) := by
  sorry

end OMA.S_mo_293911
