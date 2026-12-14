import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The character of a separable degree-p extension of a local field of residual characteristic p

Formalization of MathOverflow 70394:
For a prime p and a local field F of residue characteristic p (finite extension of Q_p or F_p((t))),
every separable degree-p extension E/F has solvable Galois closure whose Galois group embeds into
AGL_1(F_p) containing the translation subgroup T_p (Galois's Last Theorem). Adjoining all
(p-1)-th roots of F^x gives K = F(F^{x 1/(p-1)}) with G = Gal(K/F) and Hom(G, mu_{p-1}) <->
F^x / (F^x)^{p-1} of order (p-1)^2. The compositum EK/K is cyclic of degree p and corresponds to
a G-stable F_p-line D in K / wp(K) (char p) or K^x / (K^x)^p (char 0), giving a canonical
character chi : G -> F_p^x compatible with the conjugation action on Gal(EK/K) via Artin-Schreier
and Kummer duality.
-/

namespace OMA.S_mo_70394

/-- Concrete affine general linear group AGL_1(F_p) = F_p^x semidirect F_p,
acting on ZMod p by x |-> a * x + b. -/
structure AGL1 (p : ℕ) [Fact p.Prime] where
  a : (ZMod p)ˣ
  b : ZMod p

namespace AGL1

variable {p : ℕ} [Fact p.Prime]

instance : Group (AGL1 p) where
  one := ⟨1, 0⟩
  mul g h := ⟨g.a * h.a, (g.a : ZMod p) * h.b + g.b⟩
  inv g := ⟨g.a⁻¹, -((g.a⁻¹ : (ZMod p)ˣ) : ZMod p) * g.b⟩
  mul_assoc g h k := by
    apply congrArg₂ AGL1.mk (mul_assoc g.a h.a k.a)
    change ((g.a * h.a : (ZMod p)ˣ) : ZMod p) * k.b + ((g.a : ZMod p) * h.b + g.b) =
      (g.a : ZMod p) * ((h.a : ZMod p) * k.b + h.b) + g.b
    simp only [Units.val_mul]
    ring
  one_mul g := by
    apply congrArg₂ AGL1.mk (one_mul g.a)
    change (1 : ZMod p) * g.b + 0 = g.b
    ring
  mul_one g := by
    apply congrArg₂ AGL1.mk (mul_one g.a)
    change (g.a : ZMod p) * 0 + g.b = g.b
    ring
  inv_mul_cancel g := by
    apply congrArg₂ AGL1.mk (inv_mul_cancel g.a)
    change ((g.a⁻¹ : (ZMod p)ˣ) : ZMod p) * g.b + -((g.a⁻¹ : (ZMod p)ˣ) : ZMod p) * g.b = 0
    ring

/-- Action of AGL_1(F_p) as permutations of ZMod p: x |-> a * x + b. -/
def toPerm (p : ℕ) [Fact p.Prime] : AGL1 p →* Equiv.Perm (ZMod p) where
  toFun g :=
    { toFun := fun x => (g.a : ZMod p) * x + g.b
      invFun := fun y => ((g.a⁻¹ : (ZMod p)ˣ) : ZMod p) * (y - g.b)
      left_inv := fun x => by
        have h : ((g.a⁻¹ : (ZMod p)ˣ) : ZMod p) * (g.a : ZMod p) = 1 := Units.inv_mul g.a
        calc ((g.a⁻¹ : (ZMod p)ˣ) : ZMod p) * ((g.a : ZMod p) * x + g.b - g.b)
            = (((g.a⁻¹ : (ZMod p)ˣ) : ZMod p) * (g.a : ZMod p)) * x := by ring
          _ = x := by rw [h, one_mul]
      right_inv := fun y => by
        have h : (g.a : ZMod p) * ((g.a⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := Units.mul_inv g.a
        calc (g.a : ZMod p) * (((g.a⁻¹ : (ZMod p)ˣ) : ZMod p) * (y - g.b)) + g.b
            = ((g.a : ZMod p) * ((g.a⁻¹ : (ZMod p)ˣ) : ZMod p)) * (y - g.b) + g.b := by ring
          _ = y := by rw [h, one_mul]; ring }
  map_one' := by
    ext x
    change (1 : ZMod p) * x + 0 = x
    ring
  map_mul' g h := by
    ext x
    change (g.a * h.a : (ZMod p)ˣ).val * x + ((g.a : ZMod p) * h.b + g.b) =
      (g.a : ZMod p) * ((h.a : ZMod p) * x + h.b) + g.b
    simp only [Units.val_mul]
    ring

/-- The linear-part character AGL_1(F_p) -> F_p^x, (a, b) |-> a. -/
def linPart (p : ℕ) [Fact p.Prime] : AGL1 p →* (ZMod p)ˣ where
  toFun g := g.a
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The translation element x |-> x + b in AGL_1(F_p). -/
def transElem (p : ℕ) [Fact p.Prime] (b : ZMod p) : AGL1 p := ⟨1, b⟩

/-- The normal subgroup of translations T_p = { (1, b) : b in F_p } in AGL_1(F_p). -/
def transSubgroup (p : ℕ) [Fact p.Prime] : Subgroup (AGL1 p) where
  carrier := { g : AGL1 p | g.a = 1 }
  mul_mem' {g h} hg hh := by
    change g.a * h.a = 1
    rw [hg, hh, one_mul]
  one_mem' := rfl
  inv_mem' {g} hg := by
    change g.a⁻¹ = 1
    rw [hg, inv_one]

/-- Transitivity of a subgroup H <= AGL_1(F_p) on ZMod p. -/
def IsTransitive (H : Subgroup (AGL1 p)) : Prop :=
  ∀ x y : ZMod p, ∃ h ∈ H, toPerm p h x = y

end AGL1

/-- The subgroup of m-th powers in the unit group of a field F. -/
def powSubgroup (F : Type*) [Field F] (m : ℕ) : Subgroup Fˣ where
  carrier := { x : Fˣ | ∃ y : Fˣ, y ^ m = x }
  mul_mem' := by
    rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
    exact ⟨y₁ * y₂, mul_pow y₁ y₂ m⟩
  one_mem' := ⟨1, one_pow m⟩
  inv_mem' := by
    rintro _ ⟨y, rfl⟩
    exact ⟨y⁻¹, inv_pow y m⟩

/-- The subgroup of m-th roots of unity in K^x. -/
def muSubgroup (K : Type*) [Field K] (m : ℕ) : Subgroup Kˣ where
  carrier := { u : Kˣ | u ^ m = 1 }
  mul_mem' {u v} hu hv := by
    change (u * v) ^ m = 1
    rw [mul_pow, hu, hv, one_mul]
  one_mem' := one_pow m
  inv_mem' {u} hu := by
    change u⁻¹ ^ m = 1
    rw [inv_pow, hu, inv_one]

/-- The Kummer cocycle Gal(K/F) -> mu_m(K) attached to an m-th root alpha of an element of F^x. -/
def kummerCocycle {F K : Type*} [Field F] [Field K] [Algebra F K] {m : ℕ}
    (a : Fˣ) (α : Kˣ) (hα : α ^ m = Units.map (algebraMap F K).toMonoidHom a)
    (hfix : ∀ u : Kˣ, u ^ m = 1 → ∀ σ : K ≃ₐ[F] K, σ (u : K) = (u : K)) :
    (K ≃ₐ[F] K) →* muSubgroup K m where
  toFun σ :=
    ⟨Units.map σ.toMonoidHom α * α⁻¹, by
      change (Units.map σ.toMonoidHom α * α⁻¹) ^ m = 1
      rw [mul_pow, inv_pow, ← map_pow, hα]
      ext
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, Units.val_one]
      change σ (algebraMap F K (a : F)) * (algebraMap F K (a : F))⁻¹ = 1
      rw [AlgEquiv.commutes]
      have hne : (algebraMap F K (a : F)) ≠ 0 := by
        intro hz
        exact a.ne_zero ((algebraMap F K).injective (hz.trans (map_zero _).symm))
      exact mul_inv_cancel₀ hne⟩
  map_one' := by
    ext
    simp
  map_mul' σ τ := by
    have hτ : (Units.map τ.toMonoidHom α * α⁻¹) ^ m = 1 := by
      rw [mul_pow, inv_pow, ← map_pow, hα]
      ext
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, Units.val_one]
      change τ (algebraMap F K (a : F)) * (algebraMap F K (a : F))⁻¹ = 1
      rw [AlgEquiv.commutes]
      have hne : (algebraMap F K (a : F)) ≠ 0 := by
        intro hz
        exact a.ne_zero ((algebraMap F K).injective (hz.trans (map_zero _).symm))
      exact mul_inv_cancel₀ hne
    have hσfix := hfix (Units.map τ.toMonoidHom α * α⁻¹) hτ σ
    ext
    simp only [Subgroup.coe_mul, Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map]
    change σ (τ (α : K)) * (α : K)⁻¹ = (σ (α : K) * (α : K)⁻¹) * (τ (α : K) * (α : K)⁻¹)
    have hσfix' : σ (τ (α : K)) * (σ (α : K))⁻¹ = τ (α : K) * (α : K)⁻¹ := by
      have h1 : σ (τ (α : K) * (α : K)⁻¹) = τ (α : K) * (α : K)⁻¹ := by
        simpa [Units.val_mul, Units.val_inv_eq_inv_val] using hσfix
      rwa [map_mul, map_inv₀] at h1
    have hσα : σ (α : K) ≠ 0 := by
      intro hz
      exact α.ne_zero (σ.injective (hz.trans (map_zero σ).symm))
    calc σ (τ (α : K)) * (α : K)⁻¹
        = (σ (τ (α : K)) * (σ (α : K))⁻¹) * (σ (α : K) * (α : K)⁻¹) := by
            field_simp [hσα]
      _ = (τ (α : K) * (α : K)⁻¹) * (σ (α : K) * (α : K)⁻¹) := by rw [hσfix']
      _ = (σ (α : K) * (α : K)⁻¹) * (τ (α : K) * (α : K)⁻¹) := mul_comm _ _

/-- The Artin-Schreier image wp(K) = { x^p - x : x in K } as an additive subgroup of a field K
of characteristic p. -/
def artinSchreierIm (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    AddSubgroup K where
  carrier := { y : K | ∃ x : K, x ^ p - x = y }
  add_mem' := by
    rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
    refine ⟨x₁ + x₂, ?_⟩
    rw [add_pow_char]
    ring
  zero_mem' := ⟨0, by rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_self]⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    refine ⟨-x, ?_⟩
    by_cases hp2 : p = 2
    · subst hp2
      have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
      have hneg : ∀ z : K, -z = z := fun z => by
        have h : z + z = 0 := by
          calc z + z = (2 : K) * z := by ring
            _ = 0 := by rw [h2, zero_mul]
        exact eq_neg_of_add_eq_zero_left h |>.symm
      rw [hneg x, hneg (x ^ 2 - x)]
    · have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
      rw [hodd.neg_pow]
      ring

/-- Induced action of an F-automorphism sigma of K on the Artin-Schreier quotient K / wp(K). -/
def asQuotAct {F K : Type*} [Field F] [Field K] [Algebra F K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (σ : K ≃ₐ[F] K) : (K ⧸ artinSchreierIm K p) →+ (K ⧸ artinSchreierIm K p) :=
  QuotientAddGroup.map (artinSchreierIm K p) (artinSchreierIm K p) σ.toAddMonoidHom (by
    rintro _ ⟨x, rfl⟩
    refine ⟨σ x, ?_⟩
    change (σ x) ^ p - σ x = σ (x ^ p - x)
    rw [map_sub, map_pow])

/-- Induced action of an F-automorphism sigma of K on the Kummer quotient K^x / (K^x)^p. -/
def kummerQuotAct {F K : Type*} [Field F] [Field K] [Algebra F K] (p : ℕ)
    (σ : K ≃ₐ[F] K) : (Kˣ ⧸ powSubgroup K p) →* (Kˣ ⧸ powSubgroup K p) :=
  QuotientGroup.map (powSubgroup K p) (powSubgroup K p) (Units.map σ.toMonoidHom) (by
    rintro _ ⟨y, rfl⟩
    exact ⟨Units.map σ.toMonoidHom y, (map_pow (Units.map σ.toMonoidHom) y p).symm⟩)

/-- Main theorem for MO 70394:
1. Structure of AGL_1(F_p) and its transitive subgroups (Galois's Last Theorem).
2. Kummer character pairing F^x / (F^x)^{p-1} -> Hom(Gal(K/F), mu_{p-1}(K)), injectivity when
   K^G = F, and exact order |F^x / (F^x)^{p-1}| = (p-1)^2 for local fields of residue char p.
3. Existence, uniqueness, generator-independence, and triviality criterion for the character
   chi : Gal(K/F) -> F_p^x on G-stable F_p-lines in K / wp(K) (char p) and K^x / (K^x)^p (char 0).
4. Exact Artin-Schreier and Kummer pairing compatibility between the conjugation character on
   Gal(EK/K) and the character chi on the G-stable line D. -/
theorem main :
    -- Part 1: AGL_1(F_p) structure and transitive subgroups
    (∀ (p : ℕ) [Fact p.Prime],
      Function.Injective (AGL1.toPerm p) ∧
      Function.Surjective (AGL1.linPart p) ∧
      (AGL1.linPart p).ker = AGL1.transSubgroup p ∧
      (∀ (g : AGL1 p) (b : ZMod p),
        g * AGL1.transElem p b * g⁻¹ = AGL1.transElem p ((AGL1.linPart p g : ZMod p) * b)) ∧
      (∀ (H : Subgroup (AGL1 p)), AGL1.IsTransitive H →
        AGL1.transSubgroup p ≤ H ∧
        ((∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ * h₂ = h₂ * h₁) ↔ H = AGL1.transSubgroup p))) ∧
    -- Part 2: Kummer map on F^x / (F^x)^{p-1} and local field cardinality (p-1)^2
    (∀ (p : ℕ) [Fact p.Prime] (F K : Type*) [Field F] [Field K] [Algebra F K]
      (hfix : ∀ u : Kˣ, u ^ (p - 1) = 1 → ∀ σ : K ≃ₐ[F] K, σ (u : K) = (u : K))
      (hroot : ∀ a : Fˣ, ∃ α : Kˣ, α ^ (p - 1) = Units.map (algebraMap F K).toMonoidHom a),
      ∃ Φ : (Fˣ ⧸ powSubgroup F (p - 1)) →* ((K ≃ₐ[F] K) →* muSubgroup K (p - 1)),
        (∀ (a : Fˣ) (α : Kˣ) (hα : α ^ (p - 1) = Units.map (algebraMap F K).toMonoidHom a),
          Φ (QuotientGroup.mk a) = kummerCocycle a α hα hfix) ∧
        ((∀ x : K, (∀ σ : K ≃ₐ[F] K, σ x = x) → ∃ c : F, algebraMap F K c = x) →
          Function.Injective Φ)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (F k : Type*) [Field F] [Field k] [Fintype k] [CharP k p]
      (v : Fˣ →* Multiplicative ℤ) (hv : Function.Surjective v)
      (res : v.ker →* kˣ) (hres : Function.Surjective res)
      (hdiv : ∀ u ∈ res.ker, ∃ w ∈ res.ker, w ^ (p - 1) = u),
      Nat.card (Fˣ ⧸ powSubgroup F (p - 1)) = (p - 1) ^ 2) ∧
    -- Part 3: Canonical character chi : Gal(K/F) -> F_p^x on G-stable F_p-lines
    (∀ (p : ℕ) [Fact p.Prime] (F K : Type*) [Field F] [Field K] [Algebra F K] [CharP K p]
      (d : K ⧸ artinSchreierIm K p) (hd : d ≠ 0)
      (hstab : ∀ σ : K ≃ₐ[F] K, ∃ c : ZMod p, asQuotAct p σ d = c.val • d),
      ∃! χ : (K ≃ₐ[F] K) →* (ZMod p)ˣ,
        (∀ σ : K ≃ₐ[F] K, asQuotAct p σ d = (χ σ : ZMod p).val • d) ∧
        (∀ (u : (ZMod p)ˣ) (σ : K ≃ₐ[F] K),
          asQuotAct p σ (u.val.val • d) = (χ σ : ZMod p).val • (u.val.val • d)) ∧
        (χ = 1 ↔ ∀ σ : K ≃ₐ[F] K, asQuotAct p σ d = d)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (F K : Type*) [Field F] [Field K] [Algebra F K]
      (d : Kˣ ⧸ powSubgroup K p) (hd : d ≠ 1)
      (hstab : ∀ σ : K ≃ₐ[F] K, ∃ c : ZMod p, kummerQuotAct p σ d = d ^ c.val),
      ∃! χ : (K ≃ₐ[F] K) →* (ZMod p)ˣ,
        (∀ σ : K ≃ₐ[F] K, kummerQuotAct p σ d = d ^ (χ σ : ZMod p).val) ∧
        (∀ (u : (ZMod p)ˣ) (σ : K ≃ₐ[F] K),
          kummerQuotAct p σ (d ^ u.val.val) = (d ^ u.val.val) ^ (χ σ : ZMod p).val) ∧
        (χ = 1 ↔ ∀ σ : K ≃ₐ[F] K, kummerQuotAct p σ d = d)) ∧
    -- Part 4: Artin-Schreier and Kummer pairing compatibility with conjugation on Gal(EK/K)
    (∀ (p : ℕ) [Fact p.Prime] (F K L : Type*) [Field F] [Field K] [Field L]
      [Algebra K L] [Algebra F L] [CharP L p]
      (α y : L) (τ : L ≃ₐ[K] L) (σ : L ≃ₐ[F] L) (a b : (ZMod p)ˣ),
      τ α = α + 1 →
      τ y = y →
      (∀ x : L, σ (τ x) = (τ ^ (a : ZMod p).val) (σ x)) →
      σ α = ((b : ZMod p).val : L) * α + y →
      a * b = 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] (F K L : Type*) [Field F] [Field K] [Field L]
      [Algebra K L] [Algebra F L]
      (α y ζ : Lˣ) (τ : L ≃ₐ[K] L) (σ : L ≃ₐ[F] L) (a b e : (ZMod p)ˣ),
      ζ ^ p = 1 →
      ζ ≠ 1 →
      τ (ζ : L) = (ζ : L) →
      τ (α : L) = (ζ : L) * (α : L) →
      τ (y : L) = (y : L) →
      (∀ x : L, σ (τ x) = (τ ^ (a : ZMod p).val) (σ x)) →
      σ (ζ : L) = ((ζ ^ (e : ZMod p).val : Lˣ) : L) →
      σ (α : L) = ((α ^ (b : ZMod p).val * y : Lˣ) : L) →
      a * b = e) := by
  sorry

end OMA.S_mo_70394
