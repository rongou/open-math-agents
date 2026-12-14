import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic

namespace OMA.S_mo_200141

/-- A `K`-linear representation of `ℤ/pℤ` specified by the action of a generator `σ`
satisfying `σ ^ p = 1`. Two representations are equivalent if there is a `K`-linear
equivalence intertwining the actions. -/
def EquivRep (K : Type*) [Field K] {V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (σV : V →ₗ[K] V) (σW : W →ₗ[K] W) : Prop :=
  Nonempty { e : V ≃ₗ[K] W // ∀ v : V, e (σV v) = σW (e v) }

/-- The indecomposable `d`-dimensional Jordan-block representation `J_d` of `ℤ/pℤ`
over `K`, where the generator acts by `v ↦ v + N v` with lower-shift nilpotent `N`. -/
def jordanAction (K : Type*) [Field K] (d : ℕ) : (Fin d → K) →ₗ[K] (Fin d → K) where
  toFun v i := v i + if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0
  map_add' u v := by
    ext i
    by_cases h : 0 < i.1 <;> simp [h, add_assoc, add_left_comm]
  map_smul' c v := by
    ext i
    by_cases h : 0 < i.1 <;> simp [h, mul_add]

/-- The cyclic-shift action of `ℤ/pℤ` on its regular representation `ZMod p → K`. -/
def regAction (K : Type*) [Field K] (p : ℕ) [NeZero p] :
    (ZMod p → K) →ₗ[K] (ZMod p → K) where
  toFun v i := v (i + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The reduced regular representation `ρ̄ = ker(sum : (ZMod p → K) → K)` of `ℤ/pℤ`. -/
def ReducedRegRep (K : Type*) [Field K] (p : ℕ) [NeZero p] : Submodule K (ZMod p → K) :=
  LinearMap.ker (∑ i : ZMod p, LinearMap.proj i)

/-- The `ℤ/pℤ`-action restricted to `ReducedRegRep K p`. -/
def reducedRegAction (K : Type*) [Field K] (p : ℕ) [NeZero p] :
    ReducedRegRep K p →ₗ[K] ReducedRegRep K p :=
  (regAction K p).restrict fun v hv => by
    simp only [ReducedRegRep, LinearMap.mem_ker, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.proj_apply, regAction, LinearMap.coe_mk, AddHom.coe_mk] at hv ⊢
    exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) v).trans hv

/-- The invariant linear form `∑_{i ∈ ℤ/pℤ} X_i` in `K[X_0, ..., X_{p-1}]`. -/
noncomputable def sumLinearForm (K : Type*) [Field K] (p : ℕ) [NeZero p] :
    MvPolynomial (ZMod p) K :=
  ∑ i : ZMod p, MvPolynomial.X i

/-- The quotient symmetric algebra `Sym*(ρ̄) = K[X_0, ..., X_{p-1}] / (∑ X_i)` of the
reduced regular representation `ρ̄`. -/
abbrev ReducedSymAlg (K : Type*) [Field K] (p : ℕ) [NeZero p] :=
  MvPolynomial (ZMod p) K ⧸ Ideal.span {sumLinearForm K p}

/-- The `m`-th symmetric power `Sym^m(ρ̄)` as the degree-`m` homogeneous submodule of
`ReducedSymAlg K p`. -/
noncomputable def SymPowReducedReg (K : Type*) [Field K] (p : ℕ) [NeZero p] (m : ℕ) :
    Submodule K (ReducedSymAlg K p) :=
  (MvPolynomial.homogeneousSubmodule (ZMod p) K m).map
    (Ideal.Quotient.mkₐ K (Ideal.span {sumLinearForm K p})).toLinearMap

/-- The `ℤ/pℤ`-action on `ReducedSymAlg K p` induced by cyclic variable shift `X_i ↦ X_{i+1}`. -/
noncomputable def reducedSymAlgAction (K : Type*) [Field K] (p : ℕ) [NeZero p] :
    ReducedSymAlg K p →ₐ[K] ReducedSymAlg K p :=
  Ideal.Quotient.liftₐ (Ideal.span {sumLinearForm K p})
    ((Ideal.Quotient.mkₐ K (Ideal.span {sumLinearForm K p})).comp
      (MvPolynomial.rename (fun i : ZMod p => i + 1)))
    (fun f hf => by
      rw [Ideal.mem_span_singleton] at hf
      rcases hf with ⟨g, rfl⟩
      simp only [AlgHom.comp_apply, map_mul, Ideal.Quotient.mkₐ_eq_mk]
      have hfix : MvPolynomial.rename (fun i : ZMod p => i + 1) (sumLinearForm K p) =
          sumLinearForm K p := by
        simp only [sumLinearForm, map_sum, MvPolynomial.rename_X]
        exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) MvPolynomial.X
      rw [hfix, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), zero_mul])

/-- The `ℤ/pℤ`-action on `Sym^m(ρ̄)`. -/
noncomputable def symPowAction (K : Type*) [Field K] (p : ℕ) [NeZero p] (m : ℕ) :
    SymPowReducedReg K p m →ₗ[K] SymPowReducedReg K p m :=
  (reducedSymAlgAction K p).toLinearMap.restrict fun x hx => by
    rcases Submodule.mem_map.mp hx with ⟨f, hf, rfl⟩
    refine Submodule.mem_map.mpr ⟨MvPolynomial.rename (fun i : ZMod p => i + 1) f, ?_, ?_⟩
    · exact hf.rename_isHomogeneous
    · rfl

/-- Multiplicity of the free indecomposable summand `J_p` in `Sym^m(ρ̄)`. -/
def freeMultiplicity (p m : ℕ) : ℕ :=
  ((m + p - 2).choose m - if m % p = 0 then 1 else if m % p = 1 then p - 1 else 0) / p

/-- The action of `ℤ/pℤ` on `r` copies of `J_p`. -/
def freeAction (K : Type*) [Field K] (p r : ℕ) :
    (Fin r → Fin p → K) →ₗ[K] (Fin r → Fin p → K) where
  toFun f j := jordanAction K p (f j)
  map_add' u v := by ext j i; exact congrFun (map_add (jordanAction K p) (u j) (v j)) i
  map_smul' c v := by ext j i; exact congrFun (map_smul (jordanAction K p) c (v j)) i

/-- Decomposition of symmetric powers of the reduced regular representation `ρ̄` of
`ℤ/pℤ` over a field `K` of prime characteristic `p`:
1. Degree-1 anchoring: `Sym^1(ρ̄)` is `ℤ/pℤ`-equivariantly isomorphic to `ρ̄` and to `J_{p-1}`.
2. Exact Jordan-block decomposition for all `m : ℕ`:
   - If `m ≡ 0 (mod p)`: `Sym^m(ρ̄) ≃ J_1 ⊕ (freeMultiplicity p m) • J_p`,
     with `p ∣ ((m + p - 2).choose m - 1)`.
   - If `m ≡ 1 (mod p)`: `Sym^m(ρ̄) ≃ J_{p-1} ⊕ (freeMultiplicity p m) • J_p`,
     with `p ∣ ((m + p - 2).choose m - (p - 1))`.
   - If `2 ≤ m % p`: `Sym^m(ρ̄) ≃ (freeMultiplicity p m) • J_p` (free),
     with `p ∣ (m + p - 2).choose m`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharP K p],
      (EquivRep K (symPowAction K p 1) (reducedRegAction K p) ∧
        EquivRep K (reducedRegAction K p) (jordanAction K (p - 1))) ∧
      (∀ m : ℕ,
        (m % p = 0 →
          p ∣ ((m + p - 2).choose m - 1) ∧
          EquivRep K (symPowAction K p m)
            ((jordanAction K 1).prodMap (freeAction K p (freeMultiplicity p m)))) ∧
        (m % p = 1 →
          p ∣ ((m + p - 2).choose m - (p - 1)) ∧
          EquivRep K (symPowAction K p m)
            ((jordanAction K (p - 1)).prodMap (freeAction K p (freeMultiplicity p m)))) ∧
        (2 ≤ m % p →
          p ∣ (m + p - 2).choose m ∧
          EquivRep K (symPowAction K p m)
            (freeAction K p (freeMultiplicity p m)))) := by
  sorry

end OMA.S_mo_200141
