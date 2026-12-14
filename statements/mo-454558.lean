import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace OMA.S_mo_454558

open scoped BigOperators

/-- A smooth (nonsingular) fan in the lattice `ℤ^d` with `r` rays:
`rays` gives the primitive ray generators `v₁, …, vᵣ ∈ ℤ^d`,
`cones` is the downward-closed family of cones (subsets of rays), and
`smooth` asserts that the rays of every cone extend to a `ℤ`-basis of `ℤ^d`
(equivalently, admit dual lattice vectors `m_{σ,i} ∈ M = ℤ^d` with
`⟨m_{σ,i}, v_j⟩ = δ_{ij}` for `i, j ∈ σ`). -/
structure SmoothFan (d r : ℕ) where
  rays : Fin r → Fin d → ℤ
  cones : Finset (Finset (Fin r))
  down_closed : ∀ {σ τ : Finset (Fin r)}, σ ∈ cones → τ ⊆ σ → τ ∈ cones
  smooth : ∀ {σ : Finset (Fin r)}, σ ∈ cones →
    ∃ dual : σ → Fin d → ℤ,
      ∀ i j : σ, ∑ a : Fin d, dual i a * rays j.1 a = if i = j then 1 else 0

/-- The integral Laurent polynomial ring `ℤ[t₁^{±1}, …, tᵣ^{±1}]`. -/
abbrev LaurentRing (r : ℕ) := AddMonoidAlgebra ℤ (Fin r → ℤ)

/-- The `i`-th invertible generator `tᵢ ∈ ℤ[t₁^{±1}, …, tᵣ^{±1}]`. -/
noncomputable def laurentGen (r : ℕ) (i : Fin r) : LaurentRing r :=
  AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℤ)

/-- The character ring `R(T) = ℤ[M] = ℤ[ℤ^d]` of the `d`-dimensional algebraic torus `T`. -/
abbrev CharRing (d : ℕ) := AddMonoidAlgebra ℤ (Fin d → ℤ)

/-- The Laurent monomial `∏ᵢ tᵢ^{⟨m, vᵢ⟩}` associated to a character `m ∈ M = ℤ^d`. -/
noncomputable def charMonomial {d r : ℕ} (F : SmoothFan d r) (m : Fin d → ℤ) : LaurentRing r :=
  AddMonoidAlgebra.single (fun i : Fin r => ∑ a : Fin d, m a * F.rays i a) (1 : ℤ)

/-- The K-theoretic (multiplicative) Stanley–Reisner ideal
`⟨∏_{i ∈ S} (1 - tᵢ) : S ∉ Σ⟩ ⊆ ℤ[t₁^{±1}, …, tᵣ^{±1}]`. -/
noncomputable def kStanleyReisnerIdeal {d r : ℕ} (F : SmoothFan d r) : Ideal (LaurentRing r) :=
  Ideal.span { p : LaurentRing r |
    ∃ S : Finset (Fin r), S ∉ F.cones ∧ p = ∏ i ∈ S, (1 - laurentGen r i) }

/-- The K-theoretic Stanley–Reisner ring `ℤ[t₁^{±1}, …, tᵣ^{±1}] / I_K^{SR}(Σ)`. -/
abbrev KSR {d r : ℕ} (F : SmoothFan d r) := LaurentRing r ⧸ kStanleyReisnerIdeal F

/-- The multiplicative linear-relation ideal
`⟨∏ᵢ tᵢ^{⟨m, vᵢ⟩} - 1 : m ∈ M⟩ ⊆ ℤ[t₁^{±1}, …, tᵣ^{±1}]`,
the K-theoretic analogue of the Jurkiewicz–Danilov linear relations. -/
noncomputable def multLinearIdeal {d r : ℕ} (F : SmoothFan d r) : Ideal (LaurentRing r) :=
  Ideal.span { p : LaurentRing r | ∃ m : Fin d → ℤ, p = charMonomial F m - 1 }

/-- The integral K-theory presentation ring
`ℤ[t₁^{±1}, …, tᵣ^{±1}] / (I_K^{SR}(Σ) + J_K^{mult}(Σ))`. -/
abbrev KPres {d r : ℕ} (F : SmoothFan d r) :=
  LaurentRing r ⧸ (kStanleyReisnerIdeal F ⊔ multLinearIdeal F)

/-- The ideal `⟨e^m - 1 : m ∈ σ^⊥⟩ ⊆ R(T)` cutting out the stabilizer character ring
`K_T(U_σ) = R(T_σ) = ℤ[M / σ^⊥]` of the affine toric chart `U_σ`. -/
noncomputable def conePerpIdeal {d r : ℕ} (F : SmoothFan d r) (σ : Finset (Fin r)) :
    Ideal (CharRing d) :=
  Ideal.span { p : CharRing d |
    ∃ m : Fin d → ℤ,
      (∀ i ∈ σ, ∑ a : Fin d, m a * F.rays i a = 0) ∧
      p = AddMonoidAlgebra.single m (1 : ℤ) - 1 }

/-- Restriction homomorphism `K_T(U_σ) → K_T(U_τ)` for a face `τ ⊆ σ`. -/
noncomputable def coneRes {d r : ℕ} (F : SmoothFan d r) {σ τ : Finset (Fin r)} (h : τ ⊆ σ) :
    (CharRing d ⧸ conePerpIdeal F σ) →+* (CharRing d ⧸ conePerpIdeal F τ) :=
  Ideal.Quotient.factor (Ideal.span_mono fun _ ⟨m, hm, hp⟩ =>
    ⟨m, fun i hi => hm i (h hi), hp⟩)

/-- The ring `PE(Σ) = lim_{σ ∈ Σ} K_T(U_σ)` of piecewise exponential functions on `Σ`,
representing the `T`-equivariant K-theory ring `K_T(X_Σ)` of the smooth toric variety `X_Σ`. -/
noncomputable def PE {d r : ℕ} (F : SmoothFan d r) :
    Subring (∀ σ : { s : Finset (Fin r) // s ∈ F.cones }, CharRing d ⧸ conePerpIdeal F σ.1) where
  carrier := { f | ∀ (σ τ : { s : Finset (Fin r) // s ∈ F.cones }) (h : τ.1 ⊆ σ.1),
    coneRes F h (f σ) = f τ }
  mul_mem' {f g} hf hg σ τ h := by
    change coneRes F h (f σ * g σ) = f τ * g τ
    rw [map_mul, hf σ τ h, hg σ τ h]
  one_mem' σ τ h := by
    change coneRes F h 1 = 1
    exact map_one _
  add_mem' {f g} hf hg σ τ h := by
    change coneRes F h (f σ + g σ) = f τ + g τ
    rw [map_add, hf σ τ h, hg σ τ h]
  zero_mem' σ τ h := by
    change coneRes F h 0 = 0
    exact map_zero _
  neg_mem' {f} hf σ τ h := by
    change coneRes F h (-f σ) = -f τ
    rw [map_neg, hf σ τ h]

/-- The diagonal `R(T)`-algebra structure map `R(T) → PE(Σ)`. -/
noncomputable def rtMap {d r : ℕ} (F : SmoothFan d r) : CharRing d →+* PE F where
  toFun c := ⟨fun σ => Ideal.Quotient.mk (conePerpIdeal F σ.1) c, fun _ _ _ => rfl⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' x y := Subtype.ext (funext fun _ => map_mul _ x y)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' x y := Subtype.ext (funext fun _ => map_add _ x y)

/-- The augmentation ideal `I_T = ⟨e^m - 1 : m ∈ M⟩ ⊆ R(T)`. -/
noncomputable def augIdeal (d : ℕ) : Ideal (CharRing d) :=
  Ideal.span { p : CharRing d | ∃ m : Fin d → ℤ, p = AddMonoidAlgebra.single m (1 : ℤ) - 1 }

/-- The ordinary integral K-theory ring `K_0(X_Σ) ≅ K_T(X_Σ) / I_T · K_T(X_Σ)`. -/
abbrev K0Toric {d r : ℕ} (F : SmoothFan d r) :=
  PE F ⧸ Ideal.map (rtMap F) (augIdeal d)

/-- Integral K-theory presentation for smooth toric varieties (Vezzosi–Vistoli / Anderson–Payne):
1. `K_T(X_Σ) ≅ PE(Σ)` is canonically isomorphic (as an `R(T)`-algebra) to the K-theoretic
   Stanley–Reisner ring `ℤ[t₁^{±1}, …, tᵣ^{±1}] / ⟨∏_{i ∈ S} (1 - tᵢ) : S ∉ Σ⟩`.
2. Quotienting by the torus augmentation ideal `I_T` yields the integral presentation
   `K_0(X_Σ) ≅ ℤ[t₁^{±1}, …, tᵣ^{±1}] / (I_K^{SR}(Σ) + J_K^{mult}(Σ))`.
3. The multiplicative linear-relation ideal `J_K^{mult}(Σ)` is finitely generated by the `d`
   coordinate relations `∏ᵢ tᵢ^{(vᵢ)_a} - 1` (`a ∈ Fin d`). -/
theorem main :
    ∀ {d r : ℕ} (F : SmoothFan d r),
      (∃ e : KSR F ≃+* PE F,
        ∀ m : Fin d → ℤ,
          e (Ideal.Quotient.mk (kStanleyReisnerIdeal F) (charMonomial F m)) =
            rtMap F (AddMonoidAlgebra.single m (1 : ℤ))) ∧
      Nonempty (KPres F ≃+* K0Toric F) ∧
      multLinearIdeal F =
        Ideal.span { p : LaurentRing r |
          ∃ a : Fin d, p = charMonomial F (Pi.single a (1 : ℤ)) - 1 } := by
  sorry

end OMA.S_mo_454558
