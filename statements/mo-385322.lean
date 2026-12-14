import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace OMA.S_mo_385322

/-!
# Weil Restriction of Finite-Presentation Affine Schemes over Finite Free (Possibly Ramified) Extensions

We formalize a positive answer to MathOverflow 385322 ("Weil restriction over integers"):
following Bosch–Lütkebohmert–Raynaud (*Néron Models*, §7.6), for any finite free ring
extension `D → D'` of rank `d` (which covers all finite — possibly ramified — extensions
of PIDs such as `ℤ ↪ 𝒪_K`, and locally every finite extension of Dedekind domains), the
exact Weil restriction `Res_{D'/D}(X')` of any finite-presentation affine `D'`-scheme
`X' = Spec(D'[x_0, ..., x_{m-1}] / (f_0, ..., f_{r-1}))` exists as a finite-presentation
affine `D`-scheme `Spec(D[X_{i,k}] / (F_{j,l}))`, satisfies the exact Weil restriction
universal property naturally in all `D`-algebras `B`, and is functorial in `X'`.

We also instantiate the construction on the ramified Dedekind domain extension
`ℤ ↪ ℤ[i]` (ramified at `p = 2`, where `𝔽_2 ⊗_ℤ ℤ[i]` has a nonzero nilpotent element
`ε = 1 + i` with `ε^2 = 0`), explicitly computing the defining equations of
`Res_{ℤ[i]/ℤ}(𝔾_m)` and its exact sets of `ℤ`-points (4 points) and `(ℤ/(2))`-points
(2 points).
-/

universe u

/-- Explicit structure constants for a finite free commutative `D`-algebra of rank `d`,
    represented on `Fin d → D` with `D`-basis `{e_0, ..., e_{d-1}}`. -/
structure FreeAlgData (D : Type u) [CommRing D] (d : ℕ) where
  oneCoord : Fin d → D
  mulConst : Fin d → Fin d → Fin d → D
  mulConst_comm : ∀ a b l, mulConst a b l = mulConst b a l
  mulConst_assoc : ∀ a b c l,
    ∑ u : Fin d, mulConst a b u * mulConst u c l =
    ∑ u : Fin d, mulConst a u l * mulConst b c u
  mulConst_one : ∀ a l,
    ∑ u : Fin d, oneCoord u * mulConst u a l = if a = l then 1 else 0

/-- Wrapper type for the base-changed algebra `B ⊗_D D'` along `ψ : D →+* B`. -/
structure BaseChange {D B : Type u} [CommRing D] [CommRing B] {d : ℕ}
    (E : FreeAlgData D d) (ψ : D →+* B) where
  coord : Fin d → B

/-- Concrete `CommRing` instance on `BaseChange E ψ ≅ B ⊗_D D'`. -/
instance baseChangeCommRing {D B : Type u} [CommRing D] [CommRing B] {d : ℕ}
    (E : FreeAlgData D d) (ψ : D →+* B) : CommRing (BaseChange E ψ) where
  add x y := ⟨fun l => x.coord l + y.coord l⟩
  add_assoc x y z := congrArg BaseChange.mk (funext fun l => add_assoc (x.coord l) (y.coord l) (z.coord l))
  zero := ⟨fun _ => 0⟩
  zero_add x := by cases x; exact congrArg BaseChange.mk (funext fun l => zero_add _)
  add_zero x := by cases x; exact congrArg BaseChange.mk (funext fun l => add_zero _)
  nsmul n x := ⟨fun l => n • x.coord l⟩
  nsmul_zero x := congrArg BaseChange.mk (funext fun l => zero_nsmul (x.coord l))
  nsmul_succ n x := congrArg BaseChange.mk (funext fun l => succ_nsmul (x.coord l) n)
  neg x := ⟨fun l => -(x.coord l)⟩
  zsmul n x := ⟨fun l => n • x.coord l⟩
  zsmul_zero' x := congrArg BaseChange.mk (funext fun l => zero_zsmul (x.coord l))
  zsmul_succ' n x := congrArg BaseChange.mk (funext fun l => by
    change ((n + 1 : ℕ) : ℤ) • x.coord l = (n : ℤ) • x.coord l + x.coord l
    simp [add_mul])
  zsmul_neg' n x := congrArg BaseChange.mk (funext fun l => by
    change Int.negSucc n • x.coord l = -(((n + 1 : ℕ) : ℤ) • x.coord l)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel x := congrArg BaseChange.mk (funext fun l => neg_add_cancel (x.coord l))
  add_comm x y := congrArg BaseChange.mk (funext fun l => add_comm (x.coord l) (y.coord l))
  mul x y := ⟨fun l => ∑ a : Fin d, ∑ b : Fin d, x.coord a * y.coord b * ψ (E.mulConst a b l)⟩
  one := ⟨fun l => ψ (E.oneCoord l)⟩
  left_distrib x y z := congrArg BaseChange.mk (funext fun l => by
    change ∑ a : Fin d, ∑ b : Fin d, x.coord a * (y.coord b + z.coord b) * ψ (E.mulConst a b l) =
      (∑ a : Fin d, ∑ b : Fin d, x.coord a * y.coord b * ψ (E.mulConst a b l)) +
      (∑ a : Fin d, ∑ b : Fin d, x.coord a * z.coord b * ψ (E.mulConst a b l))
    simp only [mul_add, add_mul, Finset.sum_add_distrib])
  right_distrib x y z := congrArg BaseChange.mk (funext fun l => by
    change ∑ a : Fin d, ∑ b : Fin d, (x.coord a + y.coord a) * z.coord b * ψ (E.mulConst a b l) =
      (∑ a : Fin d, ∑ b : Fin d, x.coord a * z.coord b * ψ (E.mulConst a b l)) +
      (∑ a : Fin d, ∑ b : Fin d, y.coord a * z.coord b * ψ (E.mulConst a b l))
    simp only [add_mul, Finset.sum_add_distrib])
  zero_mul x := congrArg BaseChange.mk (funext fun l => by
    change ∑ a : Fin d, ∑ b : Fin d, (0 : B) * x.coord b * ψ (E.mulConst a b l) = 0
    simp only [zero_mul, Finset.sum_const_zero])
  mul_zero x := congrArg BaseChange.mk (funext fun l => by
    change ∑ a : Fin d, ∑ b : Fin d, x.coord a * (0 : B) * ψ (E.mulConst a b l) = 0
    simp only [mul_zero, zero_mul, Finset.sum_const_zero])
  mul_assoc x y z := congrArg BaseChange.mk (funext fun l => by
    change
      ∑ u : Fin d, ∑ c : Fin d,
        (∑ a : Fin d, ∑ b : Fin d, x.coord a * y.coord b * ψ (E.mulConst a b u)) * z.coord c *
          ψ (E.mulConst u c l) =
      ∑ a : Fin d, ∑ u : Fin d,
        x.coord a * (∑ b : Fin d, ∑ c : Fin d, y.coord b * z.coord c * ψ (E.mulConst b c u)) *
          ψ (E.mulConst a u l)
    have hL :
        ∑ u : Fin d, ∑ c : Fin d,
          (∑ a : Fin d, ∑ b : Fin d, x.coord a * y.coord b * ψ (E.mulConst a b u)) * z.coord c *
            ψ (E.mulConst u c l) =
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          x.coord a * y.coord b * z.coord c *
            ∑ u : Fin d, ψ (E.mulConst a b u) * ψ (E.mulConst u c l) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc ∑ u : Fin d, ∑ c : Fin d, ∑ a : Fin d, ∑ b : Fin d,
              x.coord a * y.coord b * ψ (E.mulConst a b u) * z.coord c * ψ (E.mulConst u c l)
          = ∑ c : Fin d, ∑ u : Fin d, ∑ a : Fin d, ∑ b : Fin d,
              x.coord a * y.coord b * ψ (E.mulConst a b u) * z.coord c * ψ (E.mulConst u c l) :=
            Finset.sum_comm
        _ = ∑ c : Fin d, ∑ a : Fin d, ∑ u : Fin d, ∑ b : Fin d,
              x.coord a * y.coord b * ψ (E.mulConst a b u) * z.coord c * ψ (E.mulConst u c l) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : Fin d, ∑ c : Fin d, ∑ u : Fin d, ∑ b : Fin d,
              x.coord a * y.coord b * ψ (E.mulConst a b u) * z.coord c * ψ (E.mulConst u c l) :=
            Finset.sum_comm
        _ = ∑ a : Fin d, ∑ c : Fin d, ∑ b : Fin d, ∑ u : Fin d,
              x.coord a * y.coord b * ψ (E.mulConst a b u) * z.coord c * ψ (E.mulConst u c l) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ u : Fin d,
              x.coord a * y.coord b * ψ (E.mulConst a b u) * z.coord c * ψ (E.mulConst u c l) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ u : Fin d,
              x.coord a * y.coord b * z.coord c *
                (ψ (E.mulConst a b u) * ψ (E.mulConst u c l)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun u _ => ?_
            rw [mul_assoc (x.coord a * y.coord b), mul_comm (ψ (E.mulConst a b u)) (z.coord c),
              ← mul_assoc (x.coord a * y.coord b), mul_assoc (x.coord a * y.coord b * z.coord c)]
    have hR :
        ∑ a : Fin d, ∑ u : Fin d,
          x.coord a * (∑ b : Fin d, ∑ c : Fin d, y.coord b * z.coord c * ψ (E.mulConst b c u)) *
            ψ (E.mulConst a u l) =
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          x.coord a * y.coord b * z.coord c *
            ∑ u : Fin d, ψ (E.mulConst a u l) * ψ (E.mulConst b c u) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [mul_assoc, mul_left_comm, mul_comm]
    rw [hL, hR]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    congr 1
    simp_rw [← map_mul, ← map_sum]
    exact congrArg ψ (E.mulConst_assoc a b c l))
  one_mul x := by
    cases x with | mk xc =>
    refine congrArg BaseChange.mk (funext fun l => ?_)
    change ∑ a : Fin d, ∑ b : Fin d, ψ (E.oneCoord a) * xc b * ψ (E.mulConst a b l) = xc l
    rw [Finset.sum_comm]
    have hterm : ∀ b : Fin d,
        ∑ a : Fin d, ψ (E.oneCoord a) * xc b * ψ (E.mulConst a b l) =
        xc b * ψ (if b = l then 1 else 0) := by
      intro b
      rw [← E.mulConst_one b l, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, mul_right_comm, mul_comm (xc b)]
    simp_rw [hterm]
    rw [Finset.sum_eq_single l]
    · simp
    · intro b _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ l)).elim
  mul_one x := by
    cases x with | mk xc =>
    refine congrArg BaseChange.mk (funext fun l => ?_)
    change ∑ a : Fin d, ∑ b : Fin d, xc a * ψ (E.oneCoord b) * ψ (E.mulConst a b l) = xc l
    have hterm : ∀ a : Fin d,
        ∑ b : Fin d, xc a * ψ (E.oneCoord b) * ψ (E.mulConst a b l) =
        xc a * ψ (if a = l then 1 else 0) := by
      intro a
      rw [← E.mulConst_one a l, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [E.mulConst_comm a b l, map_mul, mul_assoc]
    simp_rw [hterm]
    rw [Finset.sum_eq_single l]
    · simp
    · intro a _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ l)).elim
  mul_comm x y := congrArg BaseChange.mk (funext fun l => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm (x.coord a) (y.coord b), E.mulConst_comm a b l])

/-- Canonical ring homomorphism `D' →+* B ⊗_D D'` induced by `ψ : D →+* B`. -/
def baseChangeMap {D B : Type u} [CommRing D] [CommRing B] {d : ℕ}
    (E : FreeAlgData D d) (ψ : D →+* B) :
    BaseChange E (RingHom.id D) →+* BaseChange E ψ where
  toFun x := ⟨fun l => ψ (x.coord l)⟩
  map_one' := congrArg BaseChange.mk (funext fun _ => rfl)
  map_mul' x y := by
    apply congrArg BaseChange.mk; funext l
    change ψ (∑ a : Fin d, ∑ b : Fin d, x.coord a * y.coord b * E.mulConst a b l) =
      ∑ a : Fin d, ∑ b : Fin d, ψ (x.coord a) * ψ (y.coord b) * ψ (E.mulConst a b l)
    simp only [map_sum, map_mul]
  map_zero' := congrArg BaseChange.mk (funext fun _ => map_zero ψ)
  map_add' x y := by congr 1; funext l; exact map_add ψ (x.coord l) (y.coord l)

/-- Functorial map `B₁ ⊗_D D' →+* B₂ ⊗_D D'` induced by a `D`-algebra homomorphism `h : B₁ →+* B₂`. -/
def baseChangeFunctorMap {D B₁ B₂ : Type u} [CommRing D] [CommRing B₁] [CommRing B₂] {d : ℕ}
    (E : FreeAlgData D d) (ψ₁ : D →+* B₁) (ψ₂ : D →+* B₂)
    (h : B₁ →+* B₂) (hcomm : h.comp ψ₁ = ψ₂) :
    BaseChange E ψ₁ →+* BaseChange E ψ₂ where
  toFun x := ⟨fun l => h (x.coord l)⟩
  map_one' := by
    apply congrArg BaseChange.mk; funext l
    change h (ψ₁ (E.oneCoord l)) = ψ₂ (E.oneCoord l)
    exact congrArg (fun f => f (E.oneCoord l)) hcomm
  map_mul' x y := by
    apply congrArg BaseChange.mk; funext l
    change h (∑ a : Fin d, ∑ b : Fin d, x.coord a * y.coord b * ψ₁ (E.mulConst a b l)) =
      ∑ a : Fin d, ∑ b : Fin d, h (x.coord a) * h (y.coord b) * ψ₂ (E.mulConst a b l)
    simp only [map_sum, map_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hc : h (ψ₁ (E.mulConst a b l)) = ψ₂ (E.mulConst a b l) :=
      congrArg (fun f => f (E.mulConst a b l)) hcomm
    rw [hc]
  map_zero' := congrArg BaseChange.mk (funext fun _ => map_zero h)
  map_add' x y := by congr 1; funext l; exact map_add h (x.coord l) (y.coord l)

/-- A finite-presentation affine `A`-scheme `Spec(A[x_0, ..., x_{m-1}] / (f_0, ..., f_{r-1}))`. -/
structure AffinePres (A : Type u) [CommRing A] (m r : ℕ) where
  rels : Fin r → MvPolynomial (Fin m) A

/-- Ideal of defining relations of an affine presentation `P`. -/
noncomputable def presIdeal {A : Type u} [CommRing A] {m r : ℕ} (P : AffinePres A m r) :
    Ideal (MvPolynomial (Fin m) A) :=
  Ideal.span (Set.range P.rels)

/-- Coordinate ring `A[x_0, ..., x_{m-1}] / (f_0, ..., f_{r-1})` of `P`. -/
abbrev CoordRing {A : Type u} [CommRing A] {m r : ℕ} (P : AffinePres A m r) : Type u :=
  MvPolynomial (Fin m) A ⧸ presIdeal P

/-- Canonical structure map `A →+* CoordRing P`. -/
noncomputable def coordStructMap {A : Type u} [CommRing A] {m r : ℕ} (P : AffinePres A m r) :
    A →+* CoordRing P :=
  (Ideal.Quotient.mk (presIdeal P)).comp MvPolynomial.C

/-- The `r * d` explicit defining equations in `D[X_{i,k}]` of the Weil restriction
    `Res_{D'/D}(Spec(CoordRing P))`, obtained by evaluating each relation `P.rels j`
    on the universal tuple `y_i = ∑_k X_{i,k} ⊗ e_k` and extracting the `l`-th basis coordinate. -/
noncomputable def weilRel {D : Type u} [CommRing D] {d m r : ℕ}
    (E : FreeAlgData D d)
    (P : AffinePres (BaseChange E (RingHom.id D)) m r)
    (j : Fin r) (l : Fin d) : MvPolynomial (Fin m × Fin d) D :=
  let yUniv : Fin m → BaseChange E (MvPolynomial.C (σ := Fin m × Fin d) (R := D)) :=
    fun i => ⟨fun k => MvPolynomial.X (i, k)⟩
  (MvPolynomial.eval₂ (baseChangeMap E MvPolynomial.C) yUniv (P.rels j)).coord l

/-- Ideal in `D[X_{i,k}]` generated by the `r * d` Weil restriction equations. -/
noncomputable def weilIdeal {D : Type u} [CommRing D] {d m r : ℕ}
    (E : FreeAlgData D d)
    (P : AffinePres (BaseChange E (RingHom.id D)) m r) :
    Ideal (MvPolynomial (Fin m × Fin d) D) :=
  Ideal.span { p | ∃ (j : Fin r) (l : Fin d), p = weilRel E P j l }

/-- Coordinate ring of the Weil restriction `Res_{D'/D}(X')`, explicitly finitely presented
    over `D` with `m * d` generators and `r * d` relations. -/
abbrev WeilCoordRing {D : Type u} [CommRing D] {d m r : ℕ}
    (E : FreeAlgData D d)
    (P : AffinePres (BaseChange E (RingHom.id D)) m r) : Type u :=
  MvPolynomial (Fin m × Fin d) D ⧸ weilIdeal E P

/-- Canonical `D`-algebra structure map `D →+* WeilCoordRing E P`. -/
noncomputable def weilStructMap {D : Type u} [CommRing D] {d m r : ℕ}
    (E : FreeAlgData D d)
    (P : AffinePres (BaseChange E (RingHom.id D)) m r) :
    D →+* WeilCoordRing E P :=
  (Ideal.Quotient.mk (weilIdeal E P)).comp MvPolynomial.C

/-- Structure constants for the Gaussian integers `ℤ[i] = ℤ·1 ⊕ ℤ·i` (ramified at `p = 2`). -/
def gaussianAlgData : FreeAlgData ℤ 2 where
  oneCoord
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 0
  mulConst
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => -1
    | _, _, _ => 0
  mulConst_comm := by decide
  mulConst_assoc := by decide
  mulConst_one := by decide

/-- Affine presentation of `𝔾_{m, ℤ[i]} = Spec(ℤ[i][x, y] / (x * y - 1))`. -/
noncomputable def gmGaussianPres :
    AffinePres (BaseChange gaussianAlgData (RingHom.id ℤ)) 2 1 :=
  ⟨fun _ => MvPolynomial.X (⟨0, by omega⟩ : Fin 2) * MvPolynomial.X (⟨1, by omega⟩ : Fin 2) - 1⟩

/-- Main theorem answering MathOverflow 385322:
    1. **Exact Weil restriction & naturality**: For any finite free (possibly ramified) ring
       extension `D → D'` of rank `d` and any finite-presentation affine `D'`-scheme
       `X' = Spec(CoordRing P)`, the explicit finite-presentation affine `D`-scheme
       `Spec(WeilCoordRing E P)` represents the Weil restriction functor
       `B ↦ Hom_{D'-Alg}(CoordRing P, B ⊗_D D')` naturally in all `D`-algebras `B`.
    2. **Functoriality in `X'`**: Every morphism of finite-presentation affine `D'`-schemes
       (i.e. `D'`-algebra homomorphism `φ : CoordRing P₁ →+* CoordRing P₂`) induces a unique
       `D`-algebra homomorphism `Res(φ) : WeilCoordRing E P₁ →+* WeilCoordRing E P₂`
       compatible with the adjunction bijection, preserving identities and composition.
    3. **Ramified Dedekind domain instance (`ℤ ↪ ℤ[i]`, ramified at `p = 2`)**:
       (a) `𝔽₂ ⊗_ℤ ℤ[i]` is non-reduced: `ε = 1 + i` is nonzero in `BaseChange gaussianAlgData mod2`
           yet satisfies `ε * ε = 0`, witnessing ramification at `p = 2`.
       (b) The defining equations of `Res_{ℤ[i]/ℤ}(𝔾_m)` are explicitly
           `X_{0,0} X_{1,0} - X_{0,1} X_{1,1} - 1` and `X_{0,0} X_{1,1} + X_{0,1} X_{1,0}`.
       (c) `Res_{ℤ[i]/ℤ}(𝔾_m)` has exactly 4 `ℤ`-points (corresponding to `{±1, ±i} = ℤ[i]ˣ`)
           and exactly 2 `(ℤ/(2))`-points (corresponding to `{1, 1 + ε} = (𝔽₂[ε]/(ε²))ˣ`). -/
theorem main :
    -- Part 1: Universal property and naturality of Weil restriction for any finite free extension
    (∀ (D : Type u) [CommRing D] (d m r : ℕ)
      (E : FreeAlgData D d)
      (P : AffinePres (BaseChange E (RingHom.id D)) m r),
      ∃ (adj : ∀ (B : Type u) [CommRing B] (ψ : D →+* B),
        { α : WeilCoordRing E P →+* B // α.comp (weilStructMap E P) = ψ } ≃
        { β : CoordRing P →+* BaseChange E ψ // β.comp (coordStructMap P) = baseChangeMap E ψ }),
      ∀ (B₁ B₂ : Type u) [CommRing B₁] [CommRing B₂]
        (ψ₁ : D →+* B₁) (ψ₂ : D →+* B₂) (h : B₁ →+* B₂) (hcomm : h.comp ψ₁ = ψ₂)
        (α : { α : WeilCoordRing E P →+* B₁ // α.comp (weilStructMap E P) = ψ₁ }),
        (adj B₂ ψ₂ ⟨h.comp α.1, by rw [RingHom.comp_assoc, α.2, hcomm]⟩).1 =
        (baseChangeFunctorMap E ψ₁ ψ₂ h hcomm).comp (adj B₁ ψ₁ α).1) ∧
    -- Part 2: Functoriality in the affine D'-scheme X'
    (∀ (D : Type u) [CommRing D] (d : ℕ) (E : FreeAlgData D d)
      (m₁ r₁ m₂ r₂ : ℕ)
      (P₁ : AffinePres (BaseChange E (RingHom.id D)) m₁ r₁)
      (P₂ : AffinePres (BaseChange E (RingHom.id D)) m₂ r₂)
      (φ : CoordRing P₁ →+* CoordRing P₂),
      φ.comp (coordStructMap P₁) = coordStructMap P₂ →
      ∃! (resφ : WeilCoordRing E P₁ →+* WeilCoordRing E P₂),
        resφ.comp (weilStructMap E P₁) = weilStructMap E P₂ ∧
        ∀ (B : Type u) [CommRing B] (ψ : D →+* B)
          (α : WeilCoordRing E P₂ →+* B),
          α.comp (weilStructMap E P₂) = ψ →
          ∀ (β₂ : CoordRing P₂ →+* BaseChange E ψ),
            β₂.comp (coordStructMap P₂) = baseChangeMap E ψ →
            (∀ i k, (β₂ (Ideal.Quotient.mk (presIdeal P₂) (MvPolynomial.X i))).coord k =
              α (Ideal.Quotient.mk (weilIdeal E P₂) (MvPolynomial.X (i, k)))) →
            ∀ i k,
              ((β₂.comp φ) (Ideal.Quotient.mk (presIdeal P₁) (MvPolynomial.X i))).coord k =
              (α.comp resφ) (Ideal.Quotient.mk (weilIdeal E P₁) (MvPolynomial.X (i, k)))) ∧
    -- Part 3: Concrete ramified Dedekind domain example ℤ ↪ ℤ[i] and Res_{ℤ[i]/ℤ}(𝔾_m)
    (let F2 := ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)
     let mod2 : ℤ →+* F2 := Ideal.Quotient.mk (Ideal.span ({(2 : ℤ)} : Set ℤ))
     -- (a) Ramification at p = 2: ε = 1 + i is nonzero in 𝔽₂ ⊗_ℤ ℤ[i] with ε * ε = 0
     (let eps : BaseChange gaussianAlgData mod2 := ⟨fun _ => (1 : F2)⟩
      eps ≠ 0 ∧ eps * eps = 0) ∧
     -- (b) Explicit defining equations of Res_{ℤ[i]/ℤ}(𝔾_m)
     (weilRel gaussianAlgData gmGaussianPres ⟨0, by omega⟩ ⟨0, by omega⟩ =
        MvPolynomial.X (⟨0, by omega⟩, ⟨0, by omega⟩) *
          MvPolynomial.X (⟨1, by omega⟩, ⟨0, by omega⟩) -
        MvPolynomial.X (⟨0, by omega⟩, ⟨1, by omega⟩) *
          MvPolynomial.X (⟨1, by omega⟩, ⟨1, by omega⟩) - 1 ∧
      weilRel gaussianAlgData gmGaussianPres ⟨0, by omega⟩ ⟨1, by omega⟩ =
        MvPolynomial.X (⟨0, by omega⟩, ⟨0, by omega⟩) *
          MvPolynomial.X (⟨1, by omega⟩, ⟨1, by omega⟩) +
        MvPolynomial.X (⟨0, by omega⟩, ⟨1, by omega⟩) *
          MvPolynomial.X (⟨1, by omega⟩, ⟨0, by omega⟩)) ∧
     -- (c) Exact point counts: 4 ℤ-points and 2 (ℤ/(2))-points
     (Nonempty ({ α : WeilCoordRing gaussianAlgData gmGaussianPres →+* ℤ //
         α.comp (weilStructMap gaussianAlgData gmGaussianPres) = RingHom.id ℤ } ≃ Fin 4) ∧
      Nonempty ({ α : WeilCoordRing gaussianAlgData gmGaussianPres →+* F2 //
         α.comp (weilStructMap gaussianAlgData gmGaussianPres) = mod2 } ≃ Fin 2))) := by
  sorry

end OMA.S_mo_385322
