import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# MathOverflow 69512: Normalization and Quotient of Structure Sheaves

For an integer `d ≥ 2` and a field `k`, consider the projective surface
`X_d = {x^d = y^(d-1) z} ⊂ P^3_k` with homogeneous coordinate ring
`R_d = k[x, y, z, w] / (x^d - y^(d-1) z)` and normalization coordinate ring
`R~_d = k[u^d, u^(d-1)v, ..., v^d, w] ⊂ k[u, v, w]` (the cone over the
degree-`d` rational normal curve, with `x ↦ u^(d-1)v, y ↦ u^d, z ↦ v^d, w ↦ w`).

We formalize the complete structure of the normalization `ν : R_d → R~_d`,
the quotient module `Q_d = R~_d / ν(R_d)`, its exact graded `k[z, w]`-module
splitting `Q_d ≃ ⊕_{1 ≤ t < r ≤ d - 1} k[z, w](-t)`, its exact Hilbert
function and Hilbert polynomial, the Čech cohomology and Euler characteristic
`χ(ν_* O_{X~_d} / O_{X_d}) = -Nat.choose (d - 1) 3`, and the conductor ideal.
-/

namespace OMA.S_mo_69512

/-- Homogeneous defining ideal `(x^d - y^(d-1) z)` of `X_d ⊂ P^3_k`. -/
noncomputable def surfaceIdeal (k : Type*) [Field k] (d : ℕ) : Ideal (MvPolynomial (Fin 4) k) :=
  Ideal.span {MvPolynomial.X (0 : Fin 4) ^ d -
    MvPolynomial.X (1 : Fin 4) ^ (d - 1) * MvPolynomial.X (2 : Fin 4)}

/-- Homogeneous coordinate ring `R_d = k[x, y, z, w] / (x^d - y^(d-1) z)` of `X_d`. -/
abbrev SurfaceCoordRing (k : Type*) [Field k] (d : ℕ) : Type _ :=
  MvPolynomial (Fin 4) k ⧸ surfaceIdeal k d

/-- Normalization coordinate ring `R~_d ⊂ k[u, v, w]`, spanned by monomials
`u^a v^b w^c` with `d ∣ (a + b)`. -/
def NormCoordRing (k : Type*) [Field k] (d : ℕ) : Subalgebra k (MvPolynomial (Fin 3) k) where
  carrier := {f | ∀ m ∈ f.support, d ∣ (m 0 + m 1)}
  mul_mem' {f g} hf hg m hm := by
    rcases Finset.mem_add.mp (MvPolynomial.support_mul f g hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    simpa [Finsupp.add_apply, add_left_comm, add_assoc] using dvd_add (hf m₁ hm₁) (hg m₂ hm₂)
  add_mem' {f g} hf hg m hm := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
    · exact hf m hm
    · exact hg m hm
  algebraMap_mem' c m hm := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C] at hm
    split_ifs at hm with h0
    · subst h0; simp
    · exact absurd rfl hm

/-- Normalization polynomial homomorphism `k[x, y, z, w] → k[u, v, w]` sending
`(x, y, z, w) ↦ (u^(d-1) v, u^d, v^d, w)`. -/
noncomputable def polyNormMap (k : Type*) [Field k] (d : ℕ) :
    MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 3) k :=
  MvPolynomial.aeval ![
    MvPolynomial.X (0 : Fin 3) ^ (d - 1) * MvPolynomial.X (1 : Fin 3),
    MvPolynomial.X (0 : Fin 3) ^ d,
    MvPolynomial.X (1 : Fin 3) ^ d,
    MvPolynomial.X (2 : Fin 3)]

/-- Induced normalization map `ν : R_d → R~_d` (for `d ≥ 2`). -/
noncomputable def normMap (k : Type*) [Field k] (d : ℕ) (hd : 2 ≤ d) :
    SurfaceCoordRing k d →ₐ[k] NormCoordRing k d :=
  Ideal.Quotient.liftₐ (surfaceIdeal k d)
    ((polyNormMap k d).codRestrict (NormCoordRing k d) (by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        exact (NormCoordRing k d).algebraMap_mem a
      | add p q hp hq =>
        simpa [map_add] using (NormCoordRing k d).add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul]
        refine (NormCoordRing k d).mul_mem hp ?_
        fin_cases i
        · intro m hm
          simp only [polyNormMap, Fin.zero_eta, MvPolynomial.aeval_X, Matrix.cons_val_zero] at hm
          rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.mem_support_iff,
            MvPolynomial.coeff_monomial] at hm₁
          have h1 : m₁ = Finsupp.single 0 (d - 1) := by
            by_contra hne
            exact hm₁ (if_neg (Ne.symm hne))
          have h2 : m₂ = Finsupp.single 1 1 := by
            rw [MvPolynomial.support_X] at hm₂
            exact Finset.mem_singleton.mp hm₂
          subst h1; subst h2
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
            Finsupp.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide), add_zero, zero_add]
          rw [Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) hd)]
        · intro m hm
          simp only [polyNormMap, Fin.mk_one, MvPolynomial.aeval_X, Matrix.cons_val_one,
            Matrix.cons_val_zero] at hm
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.mem_support_iff,
            MvPolynomial.coeff_monomial] at hm
          have h1 : m = Finsupp.single 0 d := by
            by_contra hne
            exact hm (if_neg (Ne.symm hne))
          subst h1; simp
        · intro m hm
          simp only [polyNormMap, Fin.reduceFinMk, MvPolynomial.aeval_X, Matrix.cons_val] at hm
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.mem_support_iff,
            MvPolynomial.coeff_monomial] at hm
          have h1 : m = Finsupp.single 1 d := by
            by_contra hne
            exact hm (if_neg (Ne.symm hne))
          subst h1; simp
        · intro m hm
          simp only [polyNormMap, Fin.reduceFinMk, MvPolynomial.aeval_X, Matrix.cons_val] at hm
          rw [MvPolynomial.support_X] at hm
          have h1 : m = Finsupp.single 2 1 := Finset.mem_singleton.mp hm
          subst h1; simp))
    (by
      intro a ha
      rw [surfaceIdeal, Ideal.mem_span_singleton] at ha
      rcases ha with ⟨q, rfl⟩
      apply Subtype.ext
      change polyNormMap k d ((MvPolynomial.X 0 ^ d -
        MvPolynomial.X 1 ^ (d - 1) * MvPolynomial.X 2) * q) = 0
      rw [map_mul, map_sub, map_pow, map_mul, map_pow]
      have hgen : polyNormMap k d (MvPolynomial.X 0) ^ d -
          polyNormMap k d (MvPolynomial.X 1) ^ (d - 1) * polyNormMap k d (MvPolynomial.X 2) = 0 := by
        simp only [polyNormMap, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (d - 1) d, sub_self]
      rw [hgen, zero_mul])

/-- Inclusion of `k[z, w]` (coordinate ring of the singular line `L = {x = y = 0} ≅ P^1_k`)
into `R~_d` via `z ↦ v^d`, `w ↦ w`. -/
noncomputable def lineInclusion (k : Type*) [Field k] (d : ℕ) :
    MvPolynomial (Fin 2) k →ₐ[k] NormCoordRing k d :=
  (MvPolynomial.aeval ![MvPolynomial.X (1 : Fin 3) ^ d, MvPolynomial.X (2 : Fin 3)]).codRestrict
    (NormCoordRing k d) (by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        exact (NormCoordRing k d).algebraMap_mem a
      | add p q hp hq => simpa [map_add] using (NormCoordRing k d).add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul]
        refine (NormCoordRing k d).mul_mem hp ?_
        fin_cases i
        · intro m hm
          simp only [Fin.zero_eta, MvPolynomial.aeval_X, Matrix.cons_val_zero] at hm
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.mem_support_iff,
            MvPolynomial.coeff_monomial] at hm
          have h1 : m = Finsupp.single 1 d := by
            by_contra hne
            exact hm (if_neg (Ne.symm hne))
          subst h1; simp
        · intro m hm
          simp only [Fin.mk_one, MvPolynomial.aeval_X, Matrix.cons_val_one,
            Matrix.cons_val_zero] at hm
          rw [MvPolynomial.support_X] at hm
          have h1 : m = Finsupp.single 2 1 := Finset.mem_singleton.mp hm
          subst h1; simp)

/-- Degree-`m` homogeneous piece of `R~_d`, where `deg(u^a v^b w^c) = (a + b) / d + c`. -/
def normDeg (k : Type*) [Field k] (d m : ℕ) : Submodule k (NormCoordRing k d) where
  carrier := {f | ∀ e ∈ f.val.support, (e 0 + e 1) / d + e 2 = m}
  add_mem' {f g} hf hg e he := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with he | he
    · exact hf e he
    · exact hg e he
  zero_mem' e he := by simp at he
  smul_mem' c f hf e he := hf e (MvPolynomial.support_smul he)

/-- Quotient `k`-vector space `Q_d = R~_d / ν(R_d)`. -/
abbrev NormQuotient (k : Type*) [Field k] (d : ℕ) (hd : 2 ≤ d) : Type _ :=
  NormCoordRing k d ⧸ LinearMap.range (normMap k d hd).toLinearMap

/-- Degree-`m` homogeneous piece `(Q_d)_m` of the quotient `Q_d = R~_d / ν(R_d)`,
as the image of `(R~_d)_m` inside `Q_d`. -/
noncomputable def normQuotientDeg (k : Type*) [Field k] (d : ℕ) (hd : 2 ≤ d) (m : ℕ) :
    Submodule k (NormQuotient k d hd) :=
  (normDeg k d m).map (Submodule.mkQ (LinearMap.range (normMap k d hd).toLinearMap))

/-- Index set `{(r, t) | 1 ≤ t < r ≤ d - 1}` of the `Nat.choose (d - 1) 2` summands
in `Q_d ≃ ⊕ k[z, w](-t)`. -/
def summandIndex (d : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range d).product (Finset.range d)).filter fun p => 1 ≤ p.2 ∧ p.2 < p.1

/-- Standard 2-chart Čech differential `δ_n : Γ(U_0, O(n)) × Γ(U_1, O(n)) → Γ(U_01, O(n))`
for the line bundle `O_{P^1}(n)` on `P^1_k = Proj k[z, w]`. -/
noncomputable def cechDiff (k : Type*) [Field k] (n : ℤ) :
    ((ℕ →₀ k) × (ℕ →₀ k)) →ₗ[k] (ℤ →₀ k) :=
  (Finsupp.lmapDomain k k (Int.ofNat : ℕ → ℤ)).comp (LinearMap.fst k (ℕ →₀ k) (ℕ →₀ k)) -
  (Finsupp.lmapDomain k k (fun i : ℕ => n - (i : ℤ))).comp (LinearMap.snd k (ℕ →₀ k) (ℕ →₀ k))

/-- Conductor ideal `c_d = {f ∈ R_d | ∀ g ∈ R~_d, ν(f) * g ∈ range(ν)}` of `ν : R_d → R~_d`. -/
def conductorIdeal (k : Type*) [Field k] (d : ℕ) (hd : 2 ≤ d) : Ideal (SurfaceCoordRing k d) where
  carrier := {f | ∀ g : NormCoordRing k d, normMap k d hd f * g ∈ Set.range (normMap k d hd)}
  add_mem' {f₁ f₂} h₁ h₂ g := by
    rw [map_add, add_mul]
    rcases h₁ g with ⟨a₁, ha₁⟩
    rcases h₂ g with ⟨a₂, ha₂⟩
    exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂]⟩
  zero_mem' g := ⟨0, by simp⟩
  smul_mem' r f hf g := by
    change normMap k d hd (r * f) * g ∈ Set.range (normMap k d hd)
    rw [map_mul, mul_assoc]
    rcases hf g with ⟨a, ha⟩
    exact ⟨r * a, by rw [map_mul, ha]⟩

/-- Ideal `(x, y)` of the singular line `L = {x = y = 0}` in `R_d`. -/
noncomputable def singularLineIdeal (k : Type*) [Field k] (d : ℕ) : Ideal (SurfaceCoordRing k d) :=
  Ideal.span {Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 0),
    Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 1)}

/-- Complete characterization of the normalization `ν : R_d → R~_d`, the quotient
`Q_d = R~_d / ν(R_d)`, its graded `k[z, w]`-module decomposition, exact Hilbert
function and Hilbert polynomial, Čech cohomology and Euler characteristic
`χ(ν_* O_{X~_d} / O_{X_d}) = -Nat.choose (d - 1) 3`, and conductor ideal
for `X_d = {x^d = y^(d-1) z} ⊂ P^3_k` (`d ≥ 2`). -/
theorem main :
    ∀ (k : Type*) [Field k] (d : ℕ) (hd : 2 ≤ d),
    -- 1. Normalization: `ν : R_d → R~_d` is an injective finite integral extension
    --    with `R~_d` integrally closed and `ν(y)^(d-2) * R~_d ⊆ ν(R_d)`.
    (Function.Injective (normMap k d hd) ∧
      IsIntegrallyClosed (NormCoordRing k d) ∧
      (∀ g : NormCoordRing k d, IsIntegral (normMap k d hd).range g) ∧
      (∀ g : NormCoordRing k d,
        normMap k d hd (Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 1)) ^ (d - 2) * g ∈
          Set.range (normMap k d hd))) ∧
    -- 2. Graded `k[z, w]`-module splitting `Q_d ≃ ⊕_{1 ≤ t < r ≤ d - 1} k[z, w](-t)`
    --    and exact Hilbert function / Hilbert polynomial for all `m ∈ ℕ`.
    ((∃ e : NormQuotient k d hd ≃ₗ[k] (summandIndex d → MvPolynomial (Fin 2) k),
        (∀ p : MvPolynomial (Fin 2) k, ∀ f : NormCoordRing k d,
          e (Submodule.Quotient.mk (lineInclusion k d p * f)) =
            fun i => p * e (Submodule.Quotient.mk f) i) ∧
        (∀ m : ℕ, ∀ q : NormQuotient k d hd,
          q ∈ normQuotientDeg k d hd m ↔
          ∀ i : summandIndex d, ∀ α ∈ (e q i).support,
            α 0 + α 1 + i.val.2 = m)) ∧
      (∀ m : ℕ, Module.finrank k (normQuotientDeg k d hd m) =
        ∑ p ∈ summandIndex d, if p.2 ≤ m then m - p.2 + 1 else 0) ∧
      (∀ m : ℕ, d - 2 ≤ m →
        (Module.finrank k (normQuotientDeg k d hd m) : ℤ) =
          (Nat.choose (d - 1) 2 : ℤ) * (m : ℤ) - (Nat.choose (d - 1) 3 : ℤ))) ∧
    -- 3. Čech cohomology and Euler characteristic of `Q~_d = ⊕ O_{P^1}(-t)`:
    --    `h^0 = 0`, `h^1 = Nat.choose (d - 1) 3`, `χ = -Nat.choose (d - 1) 3`.
    ((∑ p ∈ summandIndex d, Module.finrank k (LinearMap.ker (cechDiff k (-(p.2 : ℤ))))) = 0 ∧
      (∑ p ∈ summandIndex d,
        Module.finrank k ((ℤ →₀ k) ⧸ LinearMap.range (cechDiff k (-(p.2 : ℤ))))) =
        Nat.choose (d - 1) 3 ∧
      (((∑ p ∈ summandIndex d, Module.finrank k (LinearMap.ker (cechDiff k (-(p.2 : ℤ))))) : ℤ) -
        ((∑ p ∈ summandIndex d,
          Module.finrank k ((ℤ →₀ k) ⧸ LinearMap.range (cechDiff k (-(p.2 : ℤ))))) : ℤ)) =
        -(Nat.choose (d - 1) 3 : ℤ)) ∧
    -- 4. Conductor ideal and non-normal locus:
    --    `d = 2` is normal (`c_2 = ⊤`), `(x, y)^(d-2) ≤ c_d` for all `d ≥ 2`,
    --    and `c_d ≤ (x, y)` (hence `√c_d = (x, y)`) for all `d ≥ 3`.
    ((d = 2 → conductorIdeal k d hd = ⊤) ∧
      singularLineIdeal k d ^ (d - 2) ≤ conductorIdeal k d hd ∧
      (3 ≤ d → conductorIdeal k d hd ≤ singularLineIdeal k d)) := by
  sorry

end OMA.S_mo_69512
