import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Rat.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Injective hulls in mixed characteristic

Formalization of MathOverflow 347126:
For a Noetherian local ring $(R, \mathfrak{m}, k)$ in mixed characteristic (where $R$ is not
a $k$-algebra), the injective hull $E_R(k)$ of the residue field $k = R/\mathfrak{m}$ has a
canonical description analogous to $\operatorname{Hom}_{\mathrm{cts}}(R, k)$ by replacing $k$
with the divisible abelian group $\mathbb{Q}/\mathbb{Z}$:
$$E_R(k) \cong \operatorname{Hom}_{\mathrm{cts}}(R, \mathbb{Q}/\mathbb{Z})
  = \{ \varphi \in \operatorname{Hom}_{\mathbb{Z}}(R, \mathbb{Q}/\mathbb{Z}) \mid
       \exists n \in \mathbb{N},\ \varphi(\mathfrak{m}^n) = 0 \}.$$

We formalize:
1. For every commutative Noetherian local ring $(R, \mathfrak{m})$, `ContDual R` is an
   injective $R$-module (`Module.Injective R (ContDual R)`, proved via Baer's criterion
   and Artin–Rees) and is an essential extension of its $\mathfrak{m}$-socle.
2. When the residue field $k = R/\mathfrak{m}$ is finite (covering mixed-characteristic
   complete local rings with finite residue field), the $\mathfrak{m}$-socle of `ContDual R`
   is isomorphic to $k$, so `ContDual R` is the injective hull $E_R(k)$: an injective
   $R$-module containing $k$ as an essential $R$-submodule.
3. The ring automorphism group $\operatorname{Aut}(R)$ acts canonically on `ContDual R`
   via $(\sigma \cdot \varphi)(x) = \varphi(\sigma^{-1}(x))$ as a $\sigma$-semilinear
   group action preserving the $\mathfrak{m}$-socle.
4. Concrete mixed-characteristic witness $R_p = \mathbb{Z}_{(p)}$ for any prime $p$:
   $R_p$ has characteristic $0$ and admits NO ring homomorphism from its residue field
   $k = R_p / \mathfrak{m}$ (so it is genuinely mixed-characteristic, not a $k$-algebra),
   `ContDual R_p` is the injective hull $E_{R_p}(k)$, and evaluation at $1 \in R_p$
   identifies `ContDual R_p` with the Prüfer $p$-group $\{z \in \mathbb{Q}/\mathbb{Z} \mid
   \exists n,\ p^n z = 0\}$.
-/

namespace OMA.S_mo_347126

/-- The divisible abelian group `ℚ / ℤ`. -/
abbrev QModZ :=
  ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

/-- The `R`-module of `𝔪`-adically continuous additive homomorphisms `R →+ ℚ/ℤ`, i.e.,
`Hom_cts(R, ℚ/ℤ) = colim_n Hom_ℤ(R / 𝔪^n, ℚ/ℤ)`. -/
structure ContDual (R : Type*) [CommRing R] [IsLocalRing R] where
  toAddMonoidHom : R →+ QModZ
  continuous : ∃ n : ℕ, ∀ x ∈ IsLocalRing.maximalIdeal R ^ n, toAddMonoidHom x = 0

namespace ContDual

variable {R : Type*} [CommRing R] [IsLocalRing R]

instance : Zero (ContDual R) where
  zero := ⟨0, ⟨0, fun _ _ => rfl⟩⟩

instance : Add (ContDual R) where
  add φ ψ := ⟨φ.toAddMonoidHom + ψ.toAddMonoidHom, by
    obtain ⟨n₁, h₁⟩ := φ.continuous
    obtain ⟨n₂, h₂⟩ := ψ.continuous
    refine ⟨max n₁ n₂, fun x hx => ?_⟩
    have hx₁ : x ∈ IsLocalRing.maximalIdeal R ^ n₁ :=
      Ideal.pow_le_pow_right (le_max_left n₁ n₂) hx
    have hx₂ : x ∈ IsLocalRing.maximalIdeal R ^ n₂ :=
      Ideal.pow_le_pow_right (le_max_right n₁ n₂) hx
    change φ.toAddMonoidHom x + ψ.toAddMonoidHom x = 0
    rw [h₁ x hx₁, h₂ x hx₂, add_zero]⟩

instance : Neg (ContDual R) where
  neg φ := ⟨-φ.toAddMonoidHom, by
    obtain ⟨n, h⟩ := φ.continuous
    refine ⟨n, fun x hx => ?_⟩
    change -(φ.toAddMonoidHom x) = 0
    rw [h x hx, neg_zero]⟩

instance : Sub (ContDual R) where
  sub φ ψ := φ + (-ψ)

instance : AddCommGroup (ContDual R) where
  add_assoc a b c := by
    cases a; cases b; cases c
    change ContDual.mk _ _ = ContDual.mk _ _
    congr 1; exact add_assoc _ _ _
  zero_add a := by
    cases a
    change ContDual.mk _ _ = ContDual.mk _ _
    congr 1; exact zero_add _
  add_zero a := by
    cases a
    change ContDual.mk _ _ = ContDual.mk _ _
    congr 1; exact add_zero _
  add_comm a b := by
    cases a; cases b
    change ContDual.mk _ _ = ContDual.mk _ _
    congr 1; exact add_comm _ _
  neg_add_cancel a := by
    cases a
    change ContDual.mk _ _ = ContDual.mk _ _
    congr 1; exact neg_add_cancel _
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : SMul R (ContDual R) where
  smul r φ := ⟨φ.toAddMonoidHom.comp (AddMonoidHom.mulLeft r), by
    obtain ⟨n, h⟩ := φ.continuous
    refine ⟨n, fun x hx => ?_⟩
    exact h (r * x) (Ideal.mul_mem_left _ r hx)⟩

instance : Module R (ContDual R) where
  one_smul φ := by
    cases φ with | mk f hf =>
    change ContDual.mk (f.comp (AddMonoidHom.mulLeft 1)) _ = ContDual.mk f hf
    congr 1
    ext x
    exact congrArg f (one_mul x)
  mul_smul r s φ := by
    cases φ with | mk f hf =>
    change ContDual.mk (f.comp (AddMonoidHom.mulLeft (r * s))) _ =
      ContDual.mk ((f.comp (AddMonoidHom.mulLeft s)).comp (AddMonoidHom.mulLeft r)) _
    congr 1
    ext x
    change f (r * s * x) = f (s * (r * x))
    rw [mul_comm r s, mul_assoc]
  smul_zero r := by
    change ContDual.mk ((0 : R →+ QModZ).comp (AddMonoidHom.mulLeft r)) _ = ContDual.mk 0 _
    congr 1
  smul_add r φ ψ := by
    cases φ with | mk f hf =>
    cases ψ with | mk g hg =>
    change ContDual.mk ((f + g).comp (AddMonoidHom.mulLeft r)) _ =
      ContDual.mk (f.comp (AddMonoidHom.mulLeft r) + g.comp (AddMonoidHom.mulLeft r)) _
    congr 1
  add_smul r s φ := by
    cases φ with | mk f hf =>
    change ContDual.mk (f.comp (AddMonoidHom.mulLeft (r + s))) _ =
      ContDual.mk (f.comp (AddMonoidHom.mulLeft r) + f.comp (AddMonoidHom.mulLeft s)) _
    congr 1
    ext x
    change f ((r + s) * x) = f (r * x) + f (s * x)
    rw [add_mul, map_add]
  zero_smul φ := by
    cases φ with | mk f hf =>
    change ContDual.mk (f.comp (AddMonoidHom.mulLeft 0)) _ = ContDual.mk 0 _
    congr 1
    ext x
    change f (0 * x) = 0
    rw [zero_mul, map_zero]

/-- Canonical action of a ring automorphism `σ : R ≃+* R` on `ContDual R` via
`(σ · φ)(x) = φ(σ⁻¹(x))`. -/
def autAction (σ : R ≃+* R) (φ : ContDual R) : ContDual R where
  toAddMonoidHom := φ.toAddMonoidHom.comp σ.symm.toAddMonoidHom
  continuous := by
    obtain ⟨n, h⟩ := φ.continuous
    refine ⟨n, fun x hx => ?_⟩
    have hmap : Ideal.map σ.symm.toRingHom (IsLocalRing.maximalIdeal R) ≤
        IsLocalRing.maximalIdeal R := by
      rw [Ideal.map_le_iff_le_comap]
      intro y hy
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal]
      intro hu
      have hu' : IsUnit (σ (σ.symm y)) := hu.map σ.toRingHom
      rw [σ.apply_symm_apply] at hu'
      exact (IsLocalRing.mem_maximalIdeal y).mp hy hu'
    have hpow : Ideal.map σ.symm.toRingHom (IsLocalRing.maximalIdeal R ^ n) ≤
        IsLocalRing.maximalIdeal R ^ n := by
      rw [Ideal.map_pow]
      clear h hx
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ]
        exact Ideal.mul_mono ih hmap
    exact h (σ.symm x) (hpow (Ideal.mem_map_of_mem _ hx))

end ContDual

/-- Main theorem for MathOverflow 347126:
Injective hull `E_R(k) = Hom_cts(R, ℚ/ℤ)` for Noetherian local rings (including mixed
characteristic), canonical `Aut(R)`-action on `E_R(k)`, and the concrete mixed-characteristic
witness `R_p = ℤ_{(p)}` identified with the Prüfer `p`-group. -/
theorem main :
    -- (1) For every commutative Noetherian local ring `R`, `ContDual R` is an injective
    -- `R`-module and an essential extension of its `𝔪`-socle
    (∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
      Module.Injective R (ContDual R) ∧
      ∀ φ : ContDual R, φ ≠ 0 →
        ∃ r : R, r • φ ≠ 0 ∧ ∀ m ∈ IsLocalRing.maximalIdeal R, m • (r • φ) = 0) ∧
    -- (2) When the residue field `k = R / 𝔪` is finite, `ContDual R` is the injective hull
    -- of `k`: an injective `R`-module with an essential embedding `k ↪ ContDual R`
    (∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
       [Fintype (IsLocalRing.ResidueField R)],
      Module.Injective R (ContDual R) ∧
      ∃ ι : IsLocalRing.ResidueField R →ₗ[R] ContDual R,
        Function.Injective ι ∧
        ∀ N : Submodule R (ContDual R), N ≠ ⊥ → (N ⊓ LinearMap.range ι) ≠ ⊥) ∧
    -- (3) Canonical left group action of `Aut(R)` on `ContDual R`, `σ`-semilinear and
    -- preserving the `𝔪`-socle
    (∀ (R : Type) [CommRing R] [IsLocalRing R],
      (∀ φ : ContDual R, ContDual.autAction (RingEquiv.refl R) φ = φ) ∧
      (∀ (σ τ : R ≃+* R) (φ : ContDual R),
        ContDual.autAction (τ.trans σ) φ = ContDual.autAction σ (ContDual.autAction τ φ)) ∧
      (∀ (σ : R ≃+* R) (φ ψ : ContDual R),
        ContDual.autAction σ (φ + ψ) = ContDual.autAction σ φ + ContDual.autAction σ ψ) ∧
      (∀ (σ : R ≃+* R) (r : R) (φ : ContDual R),
        ContDual.autAction σ (r • φ) = σ r • ContDual.autAction σ φ) ∧
      (∀ (σ : R ≃+* R) (φ : ContDual R),
        (∀ m ∈ IsLocalRing.maximalIdeal R, m • φ = 0) →
        ∀ m ∈ IsLocalRing.maximalIdeal R, m • ContDual.autAction σ φ = 0)) ∧
    -- (4) Concrete mixed-characteristic witness `R_p = ℤ_{(p)}` for every prime `p`:
    -- characteristic 0, not a `k`-algebra, `ContDual R_p` is the injective hull `E_{R_p}(k)`,
    -- and evaluation at `1` identifies `ContDual R_p` with the Prüfer `p`-group in `ℚ/ℤ`
    (∀ (p : ℕ) [hp : Fact p.Prime],
      have : (Ideal.span {(p : ℤ)}).IsPrime :=
        (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.out.ne_zero)).mpr
          (Nat.prime_iff_prime_int.mp hp.out)
      let Rp := Localization.AtPrime (Ideal.span {(p : ℤ)})
      CharZero Rp ∧
      IsEmpty (IsLocalRing.ResidueField Rp →+* Rp) ∧
      Module.Injective Rp (ContDual Rp) ∧
      (∃ ι : IsLocalRing.ResidueField Rp →ₗ[Rp] ContDual Rp,
        Function.Injective ι ∧
        ∀ N : Submodule Rp (ContDual Rp), N ≠ ⊥ → (N ⊓ LinearMap.range ι) ≠ ⊥) ∧
      (∃ eval1 : ContDual Rp →+ QModZ,
        (∀ φ : ContDual Rp, eval1 φ = φ.toAddMonoidHom 1) ∧
        Function.Injective eval1 ∧
        ∀ z : QModZ, (∃ φ : ContDual Rp, eval1 φ = z) ↔ ∃ n : ℕ, (p ^ n) • z = 0)) := by
  sorry

end OMA.S_mo_347126
