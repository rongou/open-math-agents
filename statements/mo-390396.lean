import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace OMA.S_mo_390396

/-!
# Automorphism Groups Aut, Inn, Out of U(N) and U(N)/Z_k (mo-390396)

We formalize the complete group-theoretic and structural answer to MathOverflow 390396:

1. **General exact sequences** for any group `G`:
   - `1 -> Z(G) -> G -> Inn(G) -> 1` (kernel of `MulAut.conj` is `Subgroup.center G`,
     and `G / Z(G) ≃* Inn(G)`).
   - `1 -> Inn(G) -> Aut(G) -> Out(G) -> 1` (`Inn(G)` is normal in `Aut(G)`, and
     `Out(G) = Aut(G) / Inn(G)`).
   - Combined exact sequence `1 -> Z(G) -> G -> Aut(G) -> Out(G) -> 1`.
2. **The unitary group `U(N)` (`N >= 1`)**:
   - `Z(U(N)) ≃* U(1)` (scalar unitary matrices).
   - `Inn(U(N)) ≃* U(N) / Z(U(N))` (and `Inn(U(1)) = ⊥`).
   - Entrywise complex conjugation `uConj N` is an order-2 automorphism of `U(N)`
     that is never inner (`uConj N ∉ Inn(U(N))`), so `Out(U(N))` contains an
     element of order 2.
3. **The quotient group `U(N) / Z_k` (`k >= 1`)**:
   - `zkSubgroup N k` is a central (hence normal) subgroup of `U(N)` of cardinality `k`;
     when `k ∣ N`, every element of `zkSubgroup N k` has determinant `1` (lies in `SU(N)`).
   - `Z(U(N) / Z_k) ≃* U(1)`.
   - `Inn(U(N) / Z_k) ≃* Inn(U(N))` (both isomorphic to `PU(N) = U(N) / Z(U(N))`).
   - Complex conjugation descends to an order-2 automorphism `uModZkConj N k` of
     `U(N) / Z_k` that is never inner (`uModZkConj N k ∉ Inn(U(N) / Z_k)`), so
     `Out(U(N) / Z_k)` also contains an element of order 2.
-/

/-- The inner automorphism subgroup `Inn(G)` inside `Aut(G) = MulAut G`. -/
def InnGroup (G : Type*) [Group G] : Subgroup (MulAut G) :=
  (MulAut.conj (G := G)).range

instance instNormalInnGroup (G : Type*) [Group G] : (InnGroup G).Normal where
  conj_mem f hf g := by
    rcases hf with ⟨x, rfl⟩
    refine ⟨g x, ?_⟩
    ext y
    simp

/-- The outer automorphism group `Out(G) = Aut(G) / Inn(G)`. -/
abbrev OutGroup (G : Type*) [Group G] : Type _ :=
  MulAut G ⧸ InnGroup G

/-- The unitary group `U(N)` of `N x N` complex unitary matrices. -/
abbrev UGroup (N : ℕ) : Type :=
  Matrix.unitaryGroup (Fin N) ℂ

/-- Entrywise complex conjugation as an automorphism of `U(N)`. -/
noncomputable def uConj (N : ℕ) : MulAut (UGroup N) where
  toFun U :=
    ⟨(U : Matrix (Fin N) (Fin N) ℂ).map (starRingEnd ℂ), by
      rw [Matrix.mem_unitaryGroup_iff]
      have hU : (U : Matrix (Fin N) (Fin N) ℂ) * star (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff.mp U.2
      have hstar : star ((U : Matrix (Fin N) (Fin N) ℂ).map (starRingEnd ℂ)) =
          (star (U : Matrix (Fin N) (Fin N) ℂ)).map (starRingEnd ℂ) := by
        ext i j
        simp [Matrix.star_apply]
      rw [hstar, ← Matrix.map_mul, hU]
      ext i j
      simp [Matrix.one_apply]⟩
  invFun U :=
    ⟨(U : Matrix (Fin N) (Fin N) ℂ).map (starRingEnd ℂ), by
      rw [Matrix.mem_unitaryGroup_iff]
      have hU : (U : Matrix (Fin N) (Fin N) ℂ) * star (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff.mp U.2
      have hstar : star ((U : Matrix (Fin N) (Fin N) ℂ).map (starRingEnd ℂ)) =
          (star (U : Matrix (Fin N) (Fin N) ℂ)).map (starRingEnd ℂ) := by
        ext i j
        simp [Matrix.star_apply]
      rw [hstar, ← Matrix.map_mul, hU]
      ext i j
      simp [Matrix.one_apply]⟩
  left_inv U := by
    apply Subtype.ext
    ext i j
    simp
  right_inv U := by
    apply Subtype.ext
    ext i j
    simp
  map_mul' U V := by
    apply Subtype.ext
    ext i j
    simp [Matrix.mul_apply, map_sum]

/-- The central cyclic subgroup `Z_k = { zeta * I_N : zeta^k = 1 }` inside `U(N)`. -/
def zkSubgroup (N k : ℕ) : Subgroup (UGroup N) where
  carrier := {U : UGroup N | ∃ ζ : ℂ, ζ ^ k = 1 ∧ (U : Matrix (Fin N) (Fin N) ℂ) = ζ • 1}
  mul_mem' := by
    rintro U V ⟨ζ₁, h₁, hU⟩ ⟨ζ₂, h₂, hV⟩
    refine ⟨ζ₁ * ζ₂, by rw [mul_pow, h₁, h₂, one_mul], ?_⟩
    change (U : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ) = (ζ₁ * ζ₂) • 1
    rw [hU, hV, smul_mul_smul_comm, mul_one]
  one_mem' := ⟨1, one_pow k, by change (1 : Matrix (Fin N) (Fin N) ℂ) = (1 : ℂ) • 1; simp⟩
  inv_mem' := by
    rintro U ⟨ζ, hζ, hU⟩
    by_cases hN : N = 0
    · subst hN
      refine ⟨1, one_pow k, ?_⟩
      ext i
      exact Fin.elim0 i
    · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
      have hUstar : (U : Matrix (Fin N) (Fin N) ℂ) * star (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff.mp U.2
      have h0 := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M ⟨0, hNpos⟩ ⟨0, hNpos⟩) hUstar
      rw [hU, Matrix.smul_mul, Matrix.one_mul, star_smul, star_one, Matrix.smul_apply,
          Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one] at h0
      have hne : ζ ≠ 0 := fun hz => by rw [hz, zero_mul] at h0; norm_num at h0
      have hstar : star ζ = ζ⁻¹ := mul_left_cancel₀ hne (by rw [h0, mul_inv_cancel₀ hne])
      refine ⟨ζ⁻¹, by rw [inv_pow, hζ, inv_one], ?_⟩
      have hinv : (U⁻¹ : UGroup N).1 = star (U : Matrix (Fin N) (Fin N) ℂ) := rfl
      rw [hinv, hU, star_smul, star_one, hstar]

instance instNormalZkSubgroup (N k : ℕ) : (zkSubgroup N k).Normal where
  conj_mem U hU g := by
    rcases hU with ⟨ζ, hζ, hUeq⟩
    refine ⟨ζ, hζ, ?_⟩
    change (g : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) *
        (g⁻¹ : UGroup N).1 = ζ • 1
    rw [hUeq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have hgg : (g : Matrix (Fin N) (Fin N) ℂ) * (g⁻¹ : UGroup N).1 = 1 :=
      Matrix.mem_unitaryGroup_iff.mp g.2
    rw [hgg]

/-- The quotient group `U(N) / Z_k`. -/
abbrev UModZk (N k : ℕ) : Type :=
  UGroup N ⧸ zkSubgroup N k

/-- Entrywise complex conjugation descended to `U(N) / Z_k`. -/
noncomputable def uModZkConj (N k : ℕ) : MulAut (UModZk N k) :=
  let toFunHom : UModZk N k →* UModZk N k :=
    QuotientGroup.lift (zkSubgroup N k)
      ((QuotientGroup.mk' (zkSubgroup N k)).comp (uConj N).toMonoidHom)
      (fun U hU => by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.coe_mk',
            QuotientGroup.eq_one_iff]
        rcases hU with ⟨ζ, hζ, hUeq⟩
        refine ⟨star ζ, by rw [← star_pow, hζ, star_one], ?_⟩
        change ((uConj N U : UGroup N) : Matrix (Fin N) (Fin N) ℂ) = star ζ • 1
        ext i j
        simp only [uConj, MulEquiv.coe_mk, Equiv.coe_fn_mk, Matrix.map_apply, hUeq,
          Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
        split_ifs <;> simp)
  { toFun := toFunHom
    invFun := toFunHom
    left_inv := fun x => QuotientGroup.induction_on x fun U => by
      simp only [toFunHom, QuotientGroup.lift_mk, MonoidHom.comp_apply,
        QuotientGroup.coe_mk', MulEquiv.coe_toMonoidHom]
      congr 1
      apply Subtype.ext
      ext i j
      simp [uConj]
    right_inv := fun x => QuotientGroup.induction_on x fun U => by
      simp only [toFunHom, QuotientGroup.lift_mk, MonoidHom.comp_apply,
        QuotientGroup.coe_mk', MulEquiv.coe_toMonoidHom]
      congr 1
      apply Subtype.ext
      ext i j
      simp [uConj]
    map_mul' := fun x y => toFunHom.map_mul x y }

theorem main :
    -- (1) General exact sequences: 1 -> Z(G) -> G -> Inn(G) -> 1 and 1 -> Inn(G) -> Aut(G) -> Out(G) -> 1
    (∀ (G : Type*) [Group G],
      Function.Injective (Subgroup.center G).subtype ∧
      (∀ g : G, MulAut.conj g = 1 ↔ g ∈ Subgroup.center G) ∧
      Nonempty (G ⧸ Subgroup.center G ≃* InnGroup G) ∧
      Function.Surjective (QuotientGroup.mk' (InnGroup G)) ∧
      MonoidHom.ker (QuotientGroup.mk' (InnGroup G)) = InnGroup G ∧
      (MulAut.conj (G := G)).range = MonoidHom.ker (QuotientGroup.mk' (InnGroup G))) ∧
    -- (2) For U(N) (N >= 1): Z(U(N)) ≃* U(1), Inn(U(N)) ≃* U(N)/Z(U(N)), and Inn(U(1)) = bot
    (∀ N : ℕ, 1 ≤ N →
      Nonempty (Subgroup.center (UGroup N) ≃* UGroup 1) ∧
      Nonempty (InnGroup (UGroup N) ≃* UGroup N ⧸ Subgroup.center (UGroup N))) ∧
    InnGroup (UGroup 1) = ⊥ ∧
    -- (3) Complex conjugation is an order-2 outer automorphism of U(N) for all N >= 1
    (∀ N : ℕ, 1 ≤ N →
      uConj N ≠ 1 ∧
      uConj N ^ 2 = 1 ∧
      uConj N ∉ InnGroup (UGroup N) ∧
      (QuotientGroup.mk (uConj N) : OutGroup (UGroup N)) ≠ 1 ∧
      (QuotientGroup.mk (uConj N) : OutGroup (UGroup N)) ^ 2 = 1) ∧
    -- (4) Structure of Z_k and U(N)/Z_k (k >= 1):
    (∀ N k : ℕ, 1 ≤ N → 1 ≤ k →
      zkSubgroup N k ≤ Subgroup.center (UGroup N) ∧
      Nat.card (zkSubgroup N k) = k ∧
      (k ∣ N → ∀ U ∈ zkSubgroup N k, (U : Matrix (Fin N) (Fin N) ℂ).det = 1) ∧
      Nonempty (Subgroup.center (UModZk N k) ≃* UGroup 1) ∧
      Nonempty (InnGroup (UModZk N k) ≃* InnGroup (UGroup N)) ∧
      uModZkConj N k ≠ 1 ∧
      uModZkConj N k ^ 2 = 1 ∧
      uModZkConj N k ∉ InnGroup (UModZk N k) ∧
      (QuotientGroup.mk (uModZkConj N k) : OutGroup (UModZk N k)) ≠ 1 ∧
      (QuotientGroup.mk (uModZkConj N k) : OutGroup (UModZk N k)) ^ 2 = 1) := by
  sorry

end OMA.S_mo_390396
