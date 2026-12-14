import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension of Derived Artin Stacks and Amplitude of the Cotangent Complex

This file formalizes the homological properties of the cotangent complex `L_{F, x}` and
virtual dimension `RDim_x F = sum_i (-1)^i dim H^i(L_{F, x})` for derived `n`-Artin stacks
(Toen-Vezzosi, *From HAG to DAG*, Definition 4.10):

1. **Euler-Poincare theorem for bounded perfect complexes**: For any bounded finite-dimensional
   cochain complex `C^bullet` of `Q`-vector spaces, the alternating sum of cohomology dimensions
   equals the alternating sum of termwise dimensions.
2. **Upper cohomological amplitude bound for derived `n`-Artin stacks**: From the transitivity
   long exact sequence `... -> H^{i-1}(L_{U/F}) -> H^i(p^* L_F) -> H^i(L_U) -> H^i(L_{U/F}) -> ...`
   of a smooth atlas `p : U -> F` from a derived scheme `U` (`H^i(L_U) = 0` for `i > 0`) with
   `(n - 1)`-Artin fibers (`H^i(L_{U/F}) = 0` for `i > n - 1`), we deduce `H^i(p^* L_F) = 0`
   for all `i > n`. For `n = 1`, `L_F` is concentrated in `(-infty, 1]`.
3. **Additivity of virtual dimension**: On any bounded transitivity long exact sequence,
   `RDim(p^* L_F) = RDim(L_U) - RDim(L_{U/F})`. In particular, for a quotient stack `[U / G]`
   with smooth `U` of dimension `d` and smooth `G` of dimension `g`, `RDim([U / G]) = d - g`.
4. **Arbitrarily negative lower amplitude**: For every `p : N`, there exists a bounded perfect
   complex concentrated in degree `-p` (modeling the `p`-th iterated derived loop space of a
   point) with `H^{-p} != 0` and virtual dimension `(-1)^p`, showing the lower amplitude `-p`
   is not bounded by the classical dimension.
5. **Non-vacuous realization**: For all `d, g : N`, explicit finite-dimensional `Q`-vector
   spaces realize the transitivity long exact sequence of `[U / G]`.
-/

namespace OMA.S_mo_370314

/-- Sign `(-1)^i` for an integer cohomological degree `i : Z`. -/
def zSign (i : ℤ) : ℤ :=
  if i % 2 = 0 then 1 else -1

/-- A `Z`-graded finite-dimensional `Q`-vector space. -/
structure ZGradedSpace where
  space : ℤ → Type
  addCommGroup : ∀ i, AddCommGroup (space i)
  moduleRat : ∀ i, Module ℚ (space i)
  finiteDim : ∀ i, FiniteDimensional ℚ (space i)

instance (H : ZGradedSpace) (i : ℤ) : AddCommGroup (H.space i) := H.addCommGroup i
instance (H : ZGradedSpace) (i : ℤ) : Module ℚ (H.space i) := H.moduleRat i
instance (H : ZGradedSpace) (i : ℤ) : FiniteDimensional ℚ (H.space i) := H.finiteDim i

/-- Dimension `dim_Q H^i` at cohomological degree `i : Z`. -/
noncomputable def dimAt (H : ZGradedSpace) (i : ℤ) : ℕ :=
  Module.finrank ℚ (H.space i)

/-- Boundedness of a `Z`-graded space inside the half-open interval `[a, a + len)`. -/
def IsSupportedIn (H : ZGradedSpace) (a : ℤ) (len : ℕ) : Prop :=
  ∀ i : ℤ, (i < a ∨ a + (len : ℤ) ≤ i) → dimAt H i = 0

/-- Virtual dimension (alternating sum of dimensions) over `[a, a + len)`. -/
noncomputable def virtualDim (H : ZGradedSpace) (a : ℤ) (len : ℕ) : ℤ :=
  ∑ k ∈ Finset.range len, zSign (a + (k : ℤ)) * (dimAt H (a + (k : ℤ)) : ℤ)

/-- Exactness of two composable `Q`-linear maps: `range f = ker g`. -/
def IsExactAt {A B C : Type}
    [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B]
    [AddCommGroup C] [Module ℚ C]
    (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C) : Prop :=
  LinearMap.range f = LinearMap.ker g

/-- A cochain complex of finite-dimensional `Q`-vector spaces (`d^{i+1} o d^i = 0`). -/
structure CochainComplex extends ZGradedSpace where
  d : ∀ i : ℤ, space i →ₗ[ℚ] space (i + 1)
  d_comp_d : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0

/-- Dimension of the `i`-th cohomology `H^i(C) = ker(d^i) / im(d^{i-1})`. -/
noncomputable def cohomDim (C : CochainComplex) (i : ℤ) : ℕ :=
  Module.finrank ℚ (LinearMap.ker (C.d i)) - Module.finrank ℚ (LinearMap.range (C.d (i - 1)))

/-- Virtual dimension computed from cohomology dimensions over `[a, a + len)`. -/
noncomputable def cohomVirtualDim (C : CochainComplex) (a : ℤ) (len : ℕ) : ℤ :=
  ∑ k ∈ Finset.range len, zSign (a + (k : ℤ)) * (cohomDim C (a + (k : ℤ)) : ℤ)

/-- Transitivity long exact cohomology sequence associated to a morphism `p : U -> F`:
`... -> H^{i-1}(L_{U/F}) -> H^i(p^* L_F) -> H^i(L_U) -> H^i(L_{U/F}) -> ...`. -/
structure TransitivityLES (HF HU HRel : ZGradedSpace) where
  f : ∀ i : ℤ, HF.space i →ₗ[ℚ] HU.space i
  g : ∀ i : ℤ, HU.space i →ₗ[ℚ] HRel.space i
  delta : ∀ i : ℤ, HRel.space i →ₗ[ℚ] HF.space (i + 1)
  exact_at_U : ∀ i : ℤ, IsExactAt (f i) (g i)
  exact_at_Rel : ∀ i : ℤ, IsExactAt (g i) (delta i)
  exact_at_F : ∀ i : ℤ, IsExactAt (delta i) (f (i + 1))

/-- Main theorem establishing:
1. Euler-Poincare invariance: for any cochain complex `C` supported in `[a, a + len)`,
   `cohomVirtualDim C a len = virtualDim C.toZGradedSpace a len`.
2. Upper amplitude bound for derived `n`-Artin stacks (`n >= 1`): if `H^i(L_U) = 0` for
   `i > 0` and `H^i(L_{U/F}) = 0` for `i > n - 1`, then `H^i(p^* L_F) = 0` for all `i > n`
   (and for `n = 1`, `L_F` is concentrated in `(-infty, 1]`).
3. Additivity of virtual dimension on bounded transitivity long exact sequences:
   `virtualDim HF a len = virtualDim HU a len - virtualDim HRel a len`.
4. Unbounded negative lower amplitude: for every `p : N`, there exists a bounded cochain
   complex supported in `[-p, 2)` whose cohomology is `1`-dimensional in degree `-p`, `0`
   elsewhere, with virtual dimension `(-1)^p`.
5. Non-vacuous quotient-stack realization: for all `d, g : N`, explicit `Z`-graded spaces
   realize `TransitivityLES` for `U -> [U / G]` with `virtualDim HF 0 2 = d - g`. -/
theorem main :
    (∀ (C : CochainComplex) (a : ℤ) (len : ℕ),
      IsSupportedIn C.toZGradedSpace a len →
      cohomVirtualDim C a len = virtualDim C.toZGradedSpace a len) ∧
    (∀ (n : ℤ) (HF HU HRel : ZGradedSpace),
      1 ≤ n → Nonempty (TransitivityLES HF HU HRel) →
      (∀ i : ℤ, 0 < i → dimAt HU i = 0) →
      (∀ i : ℤ, n - 1 < i → dimAt HRel i = 0) →
      ∀ i : ℤ, n < i → dimAt HF i = 0) ∧
    (∀ (HF HU HRel : ZGradedSpace) (a : ℤ) (len : ℕ),
      Nonempty (TransitivityLES HF HU HRel) →
      IsSupportedIn HF a len → IsSupportedIn HU a len → IsSupportedIn HRel a len →
      virtualDim HF a len = virtualDim HU a len - virtualDim HRel a len) ∧
    (∀ p : ℕ, ∃ C : CochainComplex,
      IsSupportedIn C.toZGradedSpace (-(p : ℤ)) (p + 2) ∧
      cohomDim C (-(p : ℤ)) = 1 ∧
      (∀ i : ℤ, i ≠ -(p : ℤ) → cohomDim C i = 0) ∧
      cohomVirtualDim C (-(p : ℤ)) (p + 2) = (-1 : ℤ) ^ p) ∧
    (∀ d g : ℕ, ∃ (HF HU HRel : ZGradedSpace),
      Nonempty (TransitivityLES HF HU HRel) ∧
      IsSupportedIn HF 0 2 ∧ IsSupportedIn HU 0 2 ∧ IsSupportedIn HRel 0 2 ∧
      dimAt HU 0 = d ∧ dimAt HU 1 = 0 ∧
      dimAt HRel 0 = g ∧ dimAt HRel 1 = 0 ∧
      dimAt HF 0 = d ∧ dimAt HF 1 = g ∧
      virtualDim HF 0 2 = (d : ℤ) - (g : ℤ)) := by
  sorry

end OMA.S_mo_370314
