import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# MathOverflow 181221: Small Changes in a Filtered Chain Complex and its Spectral Sequence

We formalize bounded ascending filtered chain complexes over a commutative ring `R`, their
standard spectral sequence pages `E^r_p = (Z^r_p + F_{p-1}) / (B^r_p + F_{p-1})` and
limiting `E^∞_p` page, and answer both questions of MathOverflow 181221:

1. **Modifying a single filtration level `q`**: If two filtrations `F` and `K` on `(C, d)`
   agree at all levels `p ≠ q`, then:
   - On page `r`, `Z^r_p`, `B^r_p`, and `E^r_p` are unchanged for all
     `p ∉ {q, q + 1, q + r, q - r + 1}`.
   - On `E^∞`, `Z^∞_p`, `B^∞_p`, and `E^∞_p` are unchanged for all `p ∉ {q, q + 1}`, while
     the two affected terms `E^∞_q` and `E^∞_{q+1}` form a short exact sequence with the
     same invariant two-step homology quotient `H_{q+1} / H_{q-1}`.
2. **Sharpness of the affected range**: On `ℤ × ℤ` with a non-zero differential, modifying
   only level `q = 1` turns `E^1_1` from non-trivial to zero.
3. **Forgetting a single filtration level `q` (`coarsenAt`) on `E^1`**: Outside the
   neighborhood of `q`, `E^1` is unchanged (with index shifted above `q`); at the merged
   level `q`, `E^1_q(K)` fits into a canonical short exact sequence whose subobject is
   `Z^1_q(F) / (B^2_q(F) + F_{q-1})` and whose quotient is
   `Z^2_{q+1}(F) / (Z^1_q(F) + B^1_{q+1}(F))` (reflecting the early execution of `d^1`).
4. **General coarsening monotonicity and `E^∞` behavior**: For any strictly increasing
   reindexing `K_k = F_{i(k)}` and `r ≥ 1`, we have `Z^r_k(K) ≤ Z^r_{i(k)}(F)` and
   `B^r_{i(k)}(F) ≤ B^r_k(K)`. For forgetting level `q`, `E^∞` is unchanged outside `q`
   and fits into the canonical short exact sequence `0 → E^∞_q(F) → E^∞_q(K) → E^∞_{q+1}(F) → 0`.
-/

namespace OMA.S_mo_181221

/-- A bounded ascending filtered chain complex `(C, d, F)` over a commutative ring `R`. -/
structure FilteredComplex (R : Type) [CommRing R] (C : Type) [AddCommGroup C] [Module R C] where
  d : C →ₗ[R] C
  d_comp_d : ∀ x : C, d (d x) = 0
  F : ℤ → Submodule R C
  mono : ∀ {p q : ℤ}, p ≤ q → F p ≤ F q
  d_maps : ∀ p : ℤ, ∀ x ∈ F p, d x ∈ F p
  bound_lo : ℤ
  bound_hi : ℤ
  eq_bot_of_le : ∀ p : ℤ, p ≤ bound_lo → F p = ⊥
  eq_top_of_ge : ∀ p : ℤ, bound_hi ≤ p → F p = ⊤

/-- The `r`-cycles submodule `Z^r_p = F_p ∩ d⁻¹(F_{p-r})`. -/
def ZPage {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (r : ℕ) (p : ℤ) : Submodule R C :=
  fc.F p ⊓ (fc.F (p - r)).comap fc.d

/-- The `r`-boundaries submodule `B^r_p = F_p ∩ d(F_{p+r-1})`. -/
def BPage {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (r : ℕ) (p : ℤ) : Submodule R C :=
  fc.F p ⊓ (fc.F (p + r - 1)).map fc.d

/-- The numerator `Z^r_p + F_{p-1}` of the `E^r_p` spectral sequence page. -/
def EPageNum {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (r : ℕ) (p : ℤ) : Submodule R C :=
  ZPage fc r p ⊔ fc.F (p - 1)

/-- The denominator `B^r_p + F_{p-1}` of the `E^r_p` spectral sequence page. -/
def EPageDen {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (r : ℕ) (p : ℤ) : Submodule R C :=
  BPage fc r p ⊔ fc.F (p - 1)

/-- The `E^r_p` page `(Z^r_p + F_{p-1}) / (B^r_p + F_{p-1})` of the spectral sequence. -/
abbrev EPage {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (r : ℕ) (p : ℤ) : Type :=
  (EPageNum fc r p) ⧸ (EPageDen fc r p).comap (EPageNum fc r p).subtype

/-- The limiting cycles `Z^∞_p = F_p ∩ ker(d)`. -/
def ZInf {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (p : ℤ) : Submodule R C :=
  fc.F p ⊓ LinearMap.ker fc.d

/-- The limiting boundaries `B^∞_p = F_p ∩ im(d)`. -/
def BInf {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (p : ℤ) : Submodule R C :=
  fc.F p ⊓ LinearMap.range fc.d

/-- The numerator `Z^∞_p + F_{p-1}` of the `E^∞_p` page. -/
def EInfNum {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (p : ℤ) : Submodule R C :=
  ZInf fc p ⊔ fc.F (p - 1)

/-- The denominator `B^∞_p + F_{p-1}` of the `E^∞_p` page. -/
def EInfDen {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (p : ℤ) : Submodule R C :=
  BInf fc p ⊔ fc.F (p - 1)

/-- The limiting `E^∞_p` page `(Z^∞_p + F_{p-1}) / (B^∞_p + F_{p-1})`. -/
abbrev EInf {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (p : ℤ) : Type :=
  (EInfNum fc p) ⧸ (EInfDen fc p).comap (EInfNum fc p).subtype

/-- The numerator `Z^∞_b + F_a` of the multi-step homology quotient. -/
def HStepNum {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (a b : ℤ) : Submodule R C :=
  ZInf fc b ⊔ fc.F a

/-- The multi-step homology quotient `(Z^∞_b + F_a) / (B^∞_b + F_a) ≅ H_b / H_a`. -/
abbrev HStep {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (a b : ℤ) : Type :=
  (HStepNum fc a b) ⧸ (BInf fc b ⊔ fc.F a).comap (HStepNum fc a b).subtype

/-- A short exact sequence `0 → A → B → C → 0` of `R`-modules. -/
def IsShortExact {R : Type} [CommRing R]
    {A B C : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (i : A →ₗ[R] B) (π : B →ₗ[R] C) : Prop :=
  Function.Injective i ∧ Function.Surjective π ∧ LinearMap.range i = LinearMap.ker π

/-- Reindexing map that omits level `q`. -/
def coarsenIndex (q k : ℤ) : ℤ :=
  if k < q then k else k + 1

/-- The coarsened filtered complex obtained by forgetting filtration level `q`. -/
def coarsenAt {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (q : ℤ) : FilteredComplex R C where
  d := fc.d
  d_comp_d := fc.d_comp_d
  F := fun k => fc.F (coarsenIndex q k)
  mono := fun {p₁ p₂} h => by
    apply fc.mono
    unfold coarsenIndex
    split_ifs <;> omega
  d_maps := fun k => fc.d_maps (coarsenIndex q k)
  bound_lo := fc.bound_lo - 1
  bound_hi := fc.bound_hi
  eq_bot_of_le := fun k hk => by
    apply fc.eq_bot_of_le
    unfold coarsenIndex
    split_ifs <;> omega
  eq_top_of_ge := fun k hk => by
    apply fc.eq_top_of_ge
    unfold coarsenIndex
    split_ifs <;> omega

/-- The numerator `Z^1_q(F) + F_{q-1}` of `CoarsenE1Sub`. -/
def CoarsenE1SubNum {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (q : ℤ) : Submodule R C :=
  ZPage fc 1 q ⊔ fc.F (q - 1)

/-- The subquotient `Z^1_q(F) / (B^2_q(F) + F_{q-1})` appearing in `E^1_q(coarsenAt F q)`. -/
abbrev CoarsenE1Sub {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (q : ℤ) : Type :=
  (CoarsenE1SubNum fc q) ⧸ (BPage fc 2 q ⊔ fc.F (q - 1)).comap (CoarsenE1SubNum fc q).subtype

/-- The subquotient `Z^2_{q+1}(F) / (Z^1_q(F) + B^1_{q+1}(F))` appearing in `E^1_q(coarsenAt F q)`. -/
abbrev CoarsenE1Quot {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (q : ℤ) : Type :=
  (ZPage fc 2 (q + 1)) ⧸
    (ZPage fc 1 q ⊔ BPage fc 1 (q + 1)).comap (ZPage fc 2 (q + 1)).subtype

theorem main :
    (∀ (R : Type) [CommRing R] (C : Type) [AddCommGroup C] [Module R C]
      (fc₁ fc₂ : FilteredComplex R C) (q : ℤ),
      fc₁.d = fc₂.d →
      (∀ p : ℤ, p ≠ q → fc₁.F p = fc₂.F p) →
      (∀ (r : ℕ) (p : ℤ),
        p ≠ q → p ≠ q + 1 → p ≠ q + r → p ≠ q - r + 1 →
        ZPage fc₁ r p = ZPage fc₂ r p ∧
        BPage fc₁ r p = BPage fc₂ r p ∧
        Nonempty (EPage fc₁ r p ≃ₗ[R] EPage fc₂ r p)) ∧
      (∀ p : ℤ, p ≠ q → p ≠ q + 1 →
        ZInf fc₁ p = ZInf fc₂ p ∧
        BInf fc₁ p = BInf fc₂ p ∧
        Nonempty (EInf fc₁ p ≃ₗ[R] EInf fc₂ p)) ∧
      Nonempty (HStep fc₁ (q - 1) (q + 1) ≃ₗ[R] HStep fc₂ (q - 1) (q + 1)) ∧
      (∃ (i₁ : EInf fc₁ q →ₗ[R] HStep fc₁ (q - 1) (q + 1))
         (π₁ : HStep fc₁ (q - 1) (q + 1) →ₗ[R] EInf fc₁ (q + 1)),
        IsShortExact i₁ π₁) ∧
      (∃ (i₂ : EInf fc₂ q →ₗ[R] HStep fc₂ (q - 1) (q + 1))
         (π₂ : HStep fc₂ (q - 1) (q + 1) →ₗ[R] EInf fc₂ (q + 1)),
        IsShortExact i₂ π₂)) ∧
    (∃ (fc₁ fc₂ : FilteredComplex ℤ (ℤ × ℤ)),
      fc₁.d = fc₂.d ∧
      (∀ p : ℤ, p ≠ 1 → fc₁.F p = fc₂.F p) ∧
      (∃ x : EPage fc₁ 1 1, x ≠ 0) ∧
      (∀ x : EPage fc₂ 1 1, x = 0)) ∧
    (∀ (R : Type) [CommRing R] (C : Type) [AddCommGroup C] [Module R C]
      (fc : FilteredComplex R C) (q : ℤ),
      (∀ k : ℤ, k < q - 1 → Nonempty (EPage (coarsenAt fc q) 1 k ≃ₗ[R] EPage fc 1 k)) ∧
      (∀ k : ℤ, q + 1 < k → Nonempty (EPage (coarsenAt fc q) 1 k ≃ₗ[R] EPage fc 1 (k + 1))) ∧
      ∃ (i : CoarsenE1Sub fc q →ₗ[R] EPage (coarsenAt fc q) 1 q)
        (π : EPage (coarsenAt fc q) 1 q →ₗ[R] CoarsenE1Quot fc q),
        IsShortExact i π) ∧
    (∀ (R : Type) [CommRing R] (C : Type) [AddCommGroup C] [Module R C]
      (fc K : FilteredComplex R C) (idx : ℤ → ℤ),
      K.d = fc.d →
      StrictMono idx →
      (∀ k : ℤ, K.F k = fc.F (idx k)) →
      ∀ (r : ℕ) (k : ℤ), 1 ≤ r →
        ZPage K r k ≤ ZPage fc r (idx k) ∧
        BPage fc r (idx k) ≤ BPage K r k) ∧
    (∀ (R : Type) [CommRing R] (C : Type) [AddCommGroup C] [Module R C]
      (fc : FilteredComplex R C) (q : ℤ),
      (∀ k : ℤ, k < q → Nonempty (EInf (coarsenAt fc q) k ≃ₗ[R] EInf fc k)) ∧
      (∀ k : ℤ, q < k → Nonempty (EInf (coarsenAt fc q) k ≃ₗ[R] EInf fc (k + 1))) ∧
      ∃ (i : EInf fc q →ₗ[R] EInf (coarsenAt fc q) q)
        (π : EInf (coarsenAt fc q) q →ₗ[R] EInf fc (q + 1)),
        IsShortExact i π) := by
  sorry

end OMA.S_mo_181221
