import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Global sections of the structure sheaf of a non-reduced projective scheme

Formalization of MathOverflow 150536:
For a non-reduced curve $C$ that is a local complete intersection on a smooth surface
$X \subset \mathbb{P}^3_k$ of degree $d \ge 1$ — specifically $C = 2\ell + C'$ where $\ell$
is a line and $C'$ is a reduced plane curve lying in the same plane as $\ell$ with
intersection number $r = \ell \cdot C'$ — we determine $h^0(\mathcal{O}_C)$ and the exact
criterion for $h^0(\mathcal{O}_C) \le 1$.

From the residual exact sequence
$$0 \to \mathcal{O}_\ell(-(\ell + C')) \to \mathcal{O}_{2\ell + C'} \to \mathcal{O}_{\ell + C'} \to 0$$
and the adjunction formula $\ell^2 = 2 - d$ on a smooth degree-$d$ surface in $\mathbb{P}^3$,
the kernel sheaf on $\ell \cong \mathbb{P}^1_k$ is $\mathcal{O}_{\mathbb{P}^1}(d - 2 - r)$.

We formalize:
1. Exact Čech cohomology dimensions of $\mathcal{O}_{\mathbb{P}^1_k}(m)$ on the standard
   two-chart cover $U_0 = \operatorname{Spec} k[t]$, $U_1 = \operatorname{Spec} k[s]$,
   $U_{01} = \operatorname{Spec} k[t, t^{-1}]$ (`LaurentPolynomial k`) for every field $k$ and
   every $m \in \mathbb{Z}$:
   `finrank k (H0P1 k m) = if m < 0 then 0 else (m + 1).toNat` and
   `finrank k (H1P1 k m) = if -1 ≤ m then 0 else (-m - 1).toNat`.
2. Concrete non-reduced ribbon / double-line global section $k$-algebra
   `RibbonGlobalSections k m` built from `DualNumber (Polynomial k)` glued along
   $(s, \varepsilon_1) \mapsto (t^{-1}, t^m \varepsilon_0)$:
   `finrank k (RibbonGlobalSections k m) = if m < 0 then 1 else (m + 2).toNat`,
   and the sharp dichotomy `finrank ≤ 1 ↔ m < 0` and `IsReduced ↔ m < 0`.
3. General long-exact-sequence criterion for $C = 2\ell + C'$ on a smooth surface of degree
   $d \ge 1$ with $r = \ell \cdot C'$:
   - Sufficient condition: $r \ge d - 1 \implies h^0(\mathcal{O}_C) \le h^0(\mathcal{O}_{C_{\mathrm{red}}})$
     (hence $h^0(\mathcal{O}_C) = 1$ when $C_{\mathrm{red}}$ is reduced and connected).
   - Exact formula for $r \le d - 1$: $h^0(\mathcal{O}_C) = h^0(\mathcal{O}_{C_{\mathrm{red}}}) + (d - 1 - r)$,
     giving the sharp threshold $h^0(\mathcal{O}_C) \le 1 \iff r = d - 1$ when $h^0(\mathcal{O}_{C_{\mathrm{red}}}) = 1$.
4. Concrete smooth degree-$d$ surface $X_d = V_+(x_2 x_0^{d-1} - x_3 x_1^{d-1}) \subset \mathbb{P}^3_k$
   containing $\ell = V_+(x_2, x_3)$: homogeneous of degree $d$, smooth at every point of $\ell$,
   with double-line global sections having dimension $1$ for $d = 1$ (plane $\mathbb{P}^2$),
   $2$ for $d = 2$ (smooth quadric), and $d$ (non-reduced) for all $d \ge 2$.
-/

namespace OMA.S_mo_150536

open Polynomial LaurentPolynomial

/-- The gluing map `k[s] →ₐ[k] k[t, t⁻¹]` sending `s ↦ t⁻¹`. -/
noncomputable def invChartMap (k : Type*) [Field k] :
    Polynomial k →ₐ[k] LaurentPolynomial k :=
  Polynomial.aeval (LaurentPolynomial.T (-1 : ℤ))

/-- The twisted chart map `g(s) ↦ t^m · g(t⁻¹)` from `U₁` to `U₀₁` for `𝒪_{ℙ¹}(m)`. -/
noncomputable def twistChartMap (k : Type*) [Field k] (m : ℤ) :
    Polynomial k →ₗ[k] LaurentPolynomial k :=
  (LinearMap.mulLeft k (LaurentPolynomial.T m)).comp (invChartMap k).toLinearMap

/-- The Čech differential `d : 𝒪(U₀) × 𝒪(U₁) → 𝒪(U₀₁)` for `𝒪_{ℙ¹_k}(m)`, sending
`(f, g) ↦ f(t) - t^m g(t⁻¹)`. -/
noncomputable def cechDiff (k : Type*) [Field k] (m : ℤ) :
    (Polynomial k × Polynomial k) →ₗ[k] LaurentPolynomial k :=
  (Polynomial.toLaurentAlg (R := k)).toLinearMap.comp (LinearMap.fst k _ _) -
    (twistChartMap k m).comp (LinearMap.snd k _ _)

/-- Concrete Čech `H⁰(ℙ¹_k, 𝒪(m)) = ker(cechDiff k m)`. -/
noncomputable abbrev H0P1 (k : Type*) [Field k] (m : ℤ) :
    Submodule k (Polynomial k × Polynomial k) :=
  LinearMap.ker (cechDiff k m)

/-- Concrete Čech `H¹(ℙ¹_k, 𝒪(m)) = coker(cechDiff k m)`. -/
noncomputable abbrev H1P1 (k : Type*) [Field k] (m : ℤ) : Type _ :=
  LaurentPolynomial k ⧸ LinearMap.range (cechDiff k m)

/-- The concrete global section `k`-algebra `H⁰(C_m, 𝒪_{C_m})` of a non-reduced ribbon (double
line with conormal bundle `𝒪_{ℙ¹}(m)`), glued from `DualNumber (Polynomial k)` on `U₀` and
`DualNumber (Polynomial k)` on `U₁` via `(s, ε₁) ↦ (t⁻¹, t^m ε₀)`. -/
noncomputable def RibbonGlobalSections (k : Type*) [Field k] (m : ℤ) :
    Subalgebra k (DualNumber (Polynomial k) × DualNumber (Polynomial k)) where
  carrier := {p |
    Polynomial.toLaurentAlg p.1.fst = invChartMap k p.2.fst ∧
    Polynomial.toLaurentAlg p.1.snd = twistChartMap k m p.2.snd}
  mul_mem' := by
    rintro ⟨a₀, a₁⟩ ⟨b₀, b₁⟩ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨?_, ?_⟩
    · change Polynomial.toLaurentAlg (a₀.fst * b₀.fst) = invChartMap k (a₁.fst * b₁.fst)
      rw [map_mul, map_mul, ha1, hb1]
    · change Polynomial.toLaurentAlg (a₀.fst * b₀.snd + a₀.snd * b₀.fst) =
        twistChartMap k m (a₁.fst * b₁.snd + a₁.snd * b₁.fst)
      simp only [twistChartMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        LinearMap.mulLeft_apply, map_add, map_mul] at ha2 hb2 ⊢
      rw [ha1, hb1, ha2, hb2]
      ring
  one_mem' := by
    refine ⟨?_, ?_⟩
    · change Polynomial.toLaurentAlg 1 = invChartMap k 1
      rw [map_one, map_one]
    · change Polynomial.toLaurentAlg 0 = twistChartMap k m 0
      rw [map_zero, map_zero]
  add_mem' := by
    rintro ⟨a₀, a₁⟩ ⟨b₀, b₁⟩ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨?_, ?_⟩
    · change Polynomial.toLaurentAlg (a₀.fst + b₀.fst) = invChartMap k (a₁.fst + b₁.fst)
      rw [map_add, map_add, ha1, hb1]
    · change Polynomial.toLaurentAlg (a₀.snd + b₀.snd) = twistChartMap k m (a₁.snd + b₁.snd)
      rw [map_add, map_add, ha2, hb2]
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · change Polynomial.toLaurentAlg 0 = invChartMap k 0
      rw [map_zero, map_zero]
    · change Polynomial.toLaurentAlg 0 = twistChartMap k m 0
      rw [map_zero, map_zero]
  algebraMap_mem' c := by
    refine ⟨?_, ?_⟩
    · change Polynomial.toLaurentAlg (Polynomial.C c) = invChartMap k (Polynomial.C c)
      rw [Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_C, invChartMap, Polynomial.aeval_C]
      rfl
    · change Polynomial.toLaurentAlg 0 = twistChartMap k m 0
      rw [map_zero, map_zero]

/-- The concrete degree-`d` homogeneous polynomial `F_d = x₂ x₀^(d-1) - x₃ x₁^(d-1)` defining
a surface `X_d ⊂ ℙ³_k` containing the line `ℓ = V₊(x₂, x₃)` and smooth along `ℓ`. -/
noncomputable def surfacePoly (k : Type*) [Field k] (d : ℕ) : MvPolynomial (Fin 4) k :=
  MvPolynomial.X 2 * MvPolynomial.X 0 ^ (d - 1) - MvPolynomial.X 3 * MvPolynomial.X 1 ^ (d - 1)

/-- Main theorem for MathOverflow 150536:
Exact cohomology of `𝒪_{ℙ¹}(m)`, concrete non-reduced ribbon global section algebras
`RibbonGlobalSections k m`, the general `h⁰(𝒪_{2ℓ+C'})` criterion and exact formula on a
smooth degree-`d` surface in `ℙ³`, and the concrete smooth surface family `X_d ⊂ ℙ³_k`. -/
theorem main :
    -- (1) Exact Čech cohomology dimensions of `𝒪_{ℙ¹_k}(m)` for every field `k` and `m : ℤ`
    (∀ (k : Type) [Field k] (m : ℤ),
      Module.finrank k (H0P1 k m) = (if m < 0 then 0 else (m + 1).toNat) ∧
      Module.finrank k (H1P1 k m) = (if -1 ≤ m then 0 else (-m - 1).toNat) ∧
      (m < 0 → Subsingleton (H0P1 k m)) ∧
      (-1 ≤ m → Subsingleton (H1P1 k m))) ∧
    -- (2) Concrete non-reduced ribbon global section algebra `H⁰(C_m, 𝒪_{C_m})`:
    -- exact dimension, sharp `h⁰ ≤ 1` threshold, and reducedness dichotomy
    (∀ (k : Type) [Field k] (m : ℤ),
      Module.finrank k (RibbonGlobalSections k m) = (if m < 0 then 1 else (m + 2).toNat) ∧
      (Module.finrank k (RibbonGlobalSections k m) ≤ 1 ↔ m < 0) ∧
      (IsReduced (RibbonGlobalSections k m) ↔ m < 0)) ∧
    -- (3) General exact-sequence criterion for `C = 2ℓ + C'` on a smooth surface of degree `d ≥ 1`
    -- with intersection number `r = ℓ · C'` (conormal twist `m = d - 2 - r`)
    (∀ (k : Type) [Field k] (d r : ℕ), 1 ≤ d →
      ∀ (V_C V_red : Type) [AddCommGroup V_C] [Module k V_C] [Module.Finite k V_C]
        [AddCommGroup V_red] [Module k V_red] [Module.Finite k V_red]
        (ι : H0P1 k ((d : ℤ) - 2 - (r : ℤ)) →ₗ[k] V_C)
        (ρ : V_C →ₗ[k] V_red)
        (δ : V_red →ₗ[k] H1P1 k ((d : ℤ) - 2 - (r : ℤ))),
        Function.Injective ι →
        LinearMap.ker ρ = LinearMap.range ι →
        LinearMap.ker δ = LinearMap.range ρ →
        (d - 1 ≤ r → Module.finrank k V_C ≤ Module.finrank k V_red) ∧
        (r ≤ d - 1 →
          Function.Surjective ρ ∧
          Module.finrank k V_C = Module.finrank k V_red + (d - 1 - r)) ∧
        (Module.finrank k V_red = 1 → r ≤ d - 1 →
          (Module.finrank k V_C ≤ 1 ↔ r = d - 1))) ∧
    -- (4) Concrete smooth degree-`d` surface `X_d = V₊(x₂ x₀^(d-1) - x₃ x₁^(d-1)) ⊂ ℙ³_k`
    -- containing `ℓ = V₊(x₂, x₃)`, smooth along `ℓ`, witnessing `h⁰(𝒪_{2ℓ}) = 1` for `d = 1`
    -- and `h⁰(𝒪_{2ℓ}) = d ≥ 2` (non-reduced) for all `d ≥ 2`
    (∀ (k : Type) [Field k] (d : ℕ), 1 ≤ d →
      MvPolynomial.IsHomogeneous (surfacePoly k d) d ∧
      (∀ a b : k, MvPolynomial.eval ![a, b, 0, 0] (surfacePoly k d) = 0) ∧
      (∀ a b : k, (a ≠ 0 ∨ b ≠ 0) →
        MvPolynomial.eval ![a, b, 0, 0] (MvPolynomial.pderiv 2 (surfacePoly k d)) ≠ 0 ∨
        MvPolynomial.eval ![a, b, 0, 0] (MvPolynomial.pderiv 3 (surfacePoly k d)) ≠ 0) ∧
      Module.finrank k (RibbonGlobalSections k ((1 : ℤ) - 2)) = 1 ∧
      Module.finrank k (RibbonGlobalSections k ((2 : ℤ) - 2)) = 2 ∧
      (2 ≤ d →
        Module.finrank k (RibbonGlobalSections k ((d : ℤ) - 2)) = d ∧
        ¬ IsReduced (RibbonGlobalSections k ((d : ℤ) - 2)))) := by
  sorry

end OMA.S_mo_150536
