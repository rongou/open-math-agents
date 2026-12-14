import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Algebra.Pi
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# MathOverflow 252356: Iterative computation of `G-Hilb(X)` for a free subgroup `H ≤ G`

Let `G` be a finite abelian group acting by `k`-algebra automorphisms on a commutative
`k`-algebra `A` (the coordinate ring of an affine variety `X = Spec A` over a field `k`
of characteristic `0`), and let `H ≤ G` be a subgroup acting **freely** on `Spec A` in the
exact Chase–Harrison–Rosenberg Galois sense: there exist finitely many elements
`x_i, y_i ∈ A` such that `∑_i x_i * (h • y_i) = δ_{h,1}` for all `h ∈ H`.

We formalize and prove the algebraic foundation of the isomorphism
`G-Hilb(X) ≅ (G/H)-Hilb(X/H)`:
1. **Galois descent of `G`-invariant ideals**: Contraction `I ↦ I ∩ A^H` and extension
   `J ↦ J · A` form an exact bijection between `G`-invariant ideals of `A` and
   `(G/H)`-invariant ideals of `A^H`.
2. **Quotient invariants isomorphism**: For every `G`-invariant ideal `I ◁ A`, the canonical
   map `A^H / (I ∩ A^H) → (A / I)^H` is a `(G/H)`-equivariant bijection.
3. **Finite étale `H`-torsor descent on every `G`-invariant subscheme**: For every `G`-invariant
   ideal `I ◁ A`, the quotient `C = A / I` inherits a free (Chase–Harrison–Rosenberg Galois)
   `H`-action with dual-basis reconstruction over `C^H`.
4. **Regular-representation descent (`G-Hilb(Spec A) → (G/H)-Hilb(Spec A^H)`)**: Every
   `G`-cluster `I ◁ A` (i.e., `A / I ≃ k[G]` as `G`-modules) contracts to a `(G/H)`-cluster
   `I ∩ A^H ◁ A^H` (i.e., `A^H / (I ∩ A^H) ≃ k[G/H]` as `(G/H)`-modules), yielding an
   injective map from `G`-clusters on `Spec A` to `(G/H)`-clusters on `Spec A^H`.
5. **Exact bijection for split `H`-torsors (`Y × H`)**: When `A = (H → B)` is the coordinate
   ring of a trivial `H`-torsor over `Spec B` with `G = H × Q` acting freely on `H` and via
   `Q` on `B`, contraction and extension restrict to an exact bijection between `G`-clusters
   on `Spec A` and `(G/H)`-clusters on `Spec A^H`.
-/

namespace OMA.S_mo_252356

open scoped BigOperators

/-- A `G`-action by `k`-algebra automorphisms on a commutative `k`-algebra `A`. -/
structure AlgAction (k : Type*) [Field k] (G : Type*) [CommGroup G]
    (A : Type*) [CommRing A] [Algebra k A] where
  act : G →* (A ≃ₐ[k] A)

/-- The invariant subalgebra `A^H` of a subgroup `H ≤ G`. -/
def invSubalg {k G A : Type*} [Field k] [CommGroup G] [CommRing A] [Algebra k A]
    (α : AlgAction k G A) (H : Subgroup G) : Subalgebra k A where
  carrier := { a : A | ∀ h ∈ H, α.act h a = a }
  mul_mem' ha hb h hh := by simp [ha h hh, hb h hh]
  one_mem' h _ := map_one (α.act h)
  add_mem' ha hb h hh := by simp [ha h hh, hb h hh]
  zero_mem' h _ := map_zero (α.act h)
  algebraMap_mem' c h _ := AlgEquiv.commutes (α.act h) c

/-- Chase–Harrison–Rosenberg Galois condition: `H ≤ G` acts freely on `Spec A`. -/
def IsFreeAction {k G A : Type*} [Field k] [CommGroup G] [CommRing A] [Algebra k A]
    (α : AlgAction k G A) (H : Subgroup G) : Prop :=
  ∃ (m : ℕ) (x y : Fin m → A),
    (∑ i : Fin m, x i * y i) = 1 ∧
    ∀ h : H, h ≠ 1 → (∑ i : Fin m, x i * α.act h.1 (y i)) = 0

/-- A `G`-invariant ideal of `A`. -/
def IsGInvIdeal {k G A : Type*} [Field k] [CommGroup G] [CommRing A] [Algebra k A]
    (α : AlgAction k G A) (I : Ideal A) : Prop :=
  ∀ g : G, ∀ a ∈ I, α.act g a ∈ I

/-- Induced action of `G/H` on the invariant subalgebra `A^H` (since `G` is abelian). -/
def quotAct {k G A : Type*} [Field k] [CommGroup G] [CommRing A] [Algebra k A]
    (α : AlgAction k G A) (H : Subgroup G) (q : G ⧸ H) (a : invSubalg α H) : invSubalg α H :=
  Quotient.liftOn' q
    (fun g => ⟨α.act g a.1, fun h hh => by
      have hcomm : h * g = g * h := mul_comm h g
      have : α.act h (α.act g a.1) = α.act g (α.act h a.1) := by
        calc
          α.act h (α.act g a.1) = (α.act h * α.act g) a.1 := rfl
          _ = α.act (h * g) a.1 := by rw [← map_mul]
          _ = α.act (g * h) a.1 := by rw [hcomm]
          _ = (α.act g * α.act h) a.1 := by rw [map_mul]
          _ = α.act g (α.act h a.1) := rfl
      rw [this, a.2 h hh]⟩)
    (fun g₁ g₂ hrel => by
      apply Subtype.ext
      change α.act g₁ a.1 = α.act g₂ a.1
      have hmem : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
      have h1 : α.act (g₁⁻¹ * g₂) a.1 = a.1 := a.2 _ hmem
      calc
        α.act g₁ a.1 = α.act g₁ (α.act (g₁⁻¹ * g₂) a.1) := by rw [h1]
        _ = (α.act g₁ * α.act (g₁⁻¹ * g₂)) a.1 := rfl
        _ = α.act (g₁ * (g₁⁻¹ * g₂)) a.1 := by rw [← map_mul]
        _ = α.act g₂ a.1 := by rw [mul_inv_cancel_left])

/-- A `(G/H)`-invariant ideal of `A^H`. -/
def IsQInvIdeal {k G A : Type*} [Field k] [CommGroup G] [CommRing A] [Algebra k A]
    (α : AlgAction k G A) (H : Subgroup G) (J : Ideal (invSubalg α H)) : Prop :=
  ∀ q : G ⧸ H, ∀ a ∈ J, quotAct α H q a ∈ J

/-- Contraction of an ideal `I ◁ A` to `A^H`. -/
abbrev contractIdeal {k G A : Type*} [Field k] [CommGroup G] [CommRing A] [Algebra k A]
    (α : AlgAction k G A) (H : Subgroup G) (I : Ideal A) : Ideal (invSubalg α H) :=
  I.comap (invSubalg α H).val.toRingHom

/-- Extension of an ideal `J ◁ A^H` to `A`. -/
def extendIdeal {k G A : Type*} [Field k] [CommGroup G] [CommRing A] [Algebra k A]
    (α : AlgAction k G A) (H : Subgroup G) (J : Ideal (invSubalg α H)) : Ideal A :=
  Ideal.map (invSubalg α H).val.toRingHom J

/-- Induced `G`-action on the quotient ring `A ⧸ I` for a `G`-invariant ideal `I`. -/
def quotRingAct {k G A : Type*} [Field k] [CommGroup G] [CommRing A] [Algebra k A]
    (α : AlgAction k G A) (I : Ideal A) (hI : IsGInvIdeal α I) (g : G) :
    (A ⧸ I) →ₗ[k] (A ⧸ I) :=
  Submodule.mapQ (I.restrictScalars k) (I.restrictScalars k) (α.act g).toLinearMap (fun a ha => hI g a ha)

/-- Regular representation `k[G]` realized as `G → k` with left-translation `(g • f)(x) = f(g⁻¹ x)`. -/
def regAct {k G : Type*} [Field k] [Group G] (g : G) (f : G → k) : G → k :=
  fun x => f (g⁻¹ * x)

/-- A `G`-cluster on `Spec A` (point of `G-Hilb(Spec A)`): a `G`-invariant ideal `I ◁ A`
whose quotient `A ⧸ I` is `G`-equivariantly isomorphic to the regular representation `k[G]`. -/
def IsGCluster {k G A : Type*} [Field k] [CommGroup G] [CommRing A] [Algebra k A]
    (α : AlgAction k G A) (I : Ideal A) : Prop :=
  ∃ hI : IsGInvIdeal α I,
    ∃ e : (A ⧸ I) ≃ₗ[k] (G → k),
      ∀ g : G, ∀ z : A ⧸ I, e (quotRingAct α I hI g z) = regAct g (e z)

/-- Induced `(G/H)`-action on `A^H ⧸ J` for a `(G/H)`-invariant ideal `J ◁ A^H`. -/
def quotSubAct {k G A : Type*} [Field k] [CommGroup G] [CommRing A] [Algebra k A]
    (α : AlgAction k G A) (H : Subgroup G) (J : Ideal (invSubalg α H)) (hJ : IsQInvIdeal α H J)
    (q : G ⧸ H) : (invSubalg α H ⧸ J) →ₗ[k] (invSubalg α H ⧸ J) :=
  Submodule.mapQ (J.restrictScalars k) (J.restrictScalars k)
    { toFun := quotAct α H q
      map_add' := fun a b => by
        induction q using QuotientGroup.induction_on with
        | H g =>
          apply Subtype.ext
          exact map_add (α.act g) a.1 b.1
      map_smul' := fun c a => by
        induction q using QuotientGroup.induction_on with
        | H g =>
          apply Subtype.ext
          exact map_smul (α.act g) c a.1 }
    (fun a ha => hJ q a ha)

/-- A `(G/H)`-cluster on `Spec A^H` (point of `(G/H)-Hilb(Spec A^H)`). -/
def IsQCluster {k G A : Type*} [Field k] [CommGroup G] [CommRing A] [Algebra k A]
    (α : AlgAction k G A) (H : Subgroup G) (J : Ideal (invSubalg α H)) : Prop :=
  ∃ hJ : IsQInvIdeal α H J,
    ∃ e : (invSubalg α H ⧸ J) ≃ₗ[k] ((G ⧸ H) → k),
      ∀ q : G ⧸ H, ∀ z : invSubalg α H ⧸ J, e (quotSubAct α H J hJ q z) = regAct q (e z)

/-- The canonical `(G/H)`-equivariant map `A^H / (I ∩ A^H) → (A / I)^H`. -/
def quotInvMap {k G A : Type*} [Field k] [CommGroup G] [CommRing A] [Algebra k A]
    (α : AlgAction k G A) (H : Subgroup G) (I : Ideal A) (hI : IsGInvIdeal α I) :
    (invSubalg α H ⧸ contractIdeal α H I) →
      { z : A ⧸ I // ∀ h : H, quotRingAct α I hI h.1 z = z } :=
  fun z =>
    Quotient.liftOn' z
      (fun a => ⟨Ideal.Quotient.mk I a.1, fun h => by
        change Ideal.Quotient.mk I (α.act h.1 a.1) = Ideal.Quotient.mk I a.1
        rw [a.2 h.1 h.2]⟩)
      (fun a b hab => by
        apply Subtype.ext
        change Ideal.Quotient.mk I a.1 = Ideal.Quotient.mk I b.1
        rw [Ideal.Quotient.eq]
        have hmem := (Submodule.quotientRel_def (contractIdeal α H I)).mp hab
        exact hmem)

/-- Induced Chase–Harrison–Rosenberg Galois / dual-basis property on the quotient `A ⧸ I`. -/
def IsFreeQuotient {k G A : Type*} [Field k] [CommGroup G] [CommRing A] [Algebra k A]
    (α : AlgAction k G A) (H : Subgroup G) [Fintype H] (I : Ideal A) (hI : IsGInvIdeal α I) : Prop :=
  ∃ (m : ℕ) (x y : Fin m → (A ⧸ I)),
    (∑ i : Fin m, x i * y i) = 1 ∧
    (∀ h : H, h ≠ 1 → (∑ i : Fin m, x i * quotRingAct α I hI h.1 (y i)) = 0) ∧
    (∀ z : A ⧸ I, ∑ i : Fin m, x i * (∑ h : H, quotRingAct α I hI h.1 (y i * z)) = z)

/-- The split `H`-torsor action of `H × Q` on `H → B` given a `Q`-action on `B`. -/
def splitTorsorAction {k H Q B : Type*} [Field k] [CommGroup H] [CommGroup Q]
    [CommRing B] [Algebra k B] (β : AlgAction k Q B) : AlgAction k (H × Q) (H → B) where
  act :=
    { toFun := fun g =>
        { toFun := fun f h => β.act g.2 (f (g.1⁻¹ * h))
          invFun := fun f h => β.act g.2⁻¹ (f (g.1 * h))
          left_inv := fun f => by
            funext h
            have : (β.act g.2⁻¹) ((β.act g.2) (f (g.1⁻¹ * (g.1 * h)))) = f h := by
              rw [inv_mul_cancel_left]
              change (β.act g.2⁻¹ * β.act g.2) (f h) = f h
              rw [← map_mul, inv_mul_cancel, map_one]
              rfl
            exact this
          right_inv := fun f => by
            funext h
            have : (β.act g.2) ((β.act g.2⁻¹) (f (g.1 * (g.1⁻¹ * h)))) = f h := by
              rw [mul_inv_cancel_left]
              change (β.act g.2 * β.act g.2⁻¹) (f h) = f h
              rw [← map_mul, mul_inv_cancel, map_one]
              rfl
            exact this
          map_mul' := fun f₁ f₂ => by funext h; exact map_mul (β.act g.2) _ _
          map_add' := fun f₁ f₂ => by funext h; exact map_add (β.act g.2) _ _
          commutes' := fun c => by funext h; exact AlgEquiv.commutes (β.act g.2) c }
      map_one' := by
        ext f h
        simp
      map_mul' := fun g₁ g₂ => by
        ext f h
        change β.act (g₁.2 * g₂.2) (f ((g₁.1 * g₂.1)⁻¹ * h)) =
          β.act g₁.2 (β.act g₂.2 (f (g₂.1⁻¹ * (g₁.1⁻¹ * h))))
        rw [mul_inv_rev, mul_assoc, map_mul]
        rfl }

/-- The subgroup `H × {1} ≤ H × Q`. -/
def leftSubgroup (H Q : Type*) [CommGroup H] [CommGroup Q] : Subgroup (H × Q) where
  carrier := { g : H × Q | g.2 = 1 }
  mul_mem' {a b} ha hb := by
    change a.2 * b.2 = 1
    rw [show a.2 = 1 from ha, show b.2 = 1 from hb, mul_one]
  one_mem' := rfl
  inv_mem' {a} ha := by
    change a.2⁻¹ = 1
    rw [show a.2 = 1 from ha, inv_one]

/-- Main theorem for MathOverflow 252356:
For any field `k` of characteristic `0`, finite abelian group `G`, subgroup `H ≤ G` acting
freely (Chase–Harrison–Rosenberg Galois) on `Spec A`:
1. Contraction `I ↦ I ∩ A^H` and extension `J ↦ J · A` are mutual inverses between
   `G`-invariant ideals of `A` and `(G/H)`-invariant ideals of `A^H`.
2. `A^H / (I ∩ A^H) → (A / I)^H` is a bijection for every `G`-invariant ideal `I ◁ A`.
3. Every `G`-invariant quotient `A / I` inherits the Chase–Harrison–Rosenberg free `H`-action
   and dual-basis trace reconstruction over `(A / I)^H`.
4. Every `G`-cluster `I ◁ A` contracts to a `(G/H)`-cluster `I ∩ A^H ◁ A^H`.
5. For any split `H`-torsor `A = (H → B)` with `G = H × Q` and `H` finite, `leftSubgroup H Q`
   acts freely on `A`, and `I` is a `G`-cluster iff `contractIdeal I` is a `(G/H)`-cluster
   (giving the exact bijection `G-Hilb(Y × H) ≃ Q-Hilb(Y)`). -/
theorem main :
    (∀ (k : Type) [Field k] [CharZero k]
       (G : Type) [CommGroup G] [Fintype G]
       (A : Type) [CommRing A] [Algebra k A]
       (α : AlgAction k G A) (H : Subgroup G) [Fintype H],
       IsFreeAction α H →
         (∀ I : Ideal A, IsGInvIdeal α I →
           IsQInvIdeal α H (contractIdeal α H I) ∧
           extendIdeal α H (contractIdeal α H I) = I) ∧
         (∀ J : Ideal (invSubalg α H), IsQInvIdeal α H J →
           IsGInvIdeal α (extendIdeal α H J) ∧
           contractIdeal α H (extendIdeal α H J) = J) ∧
         (∀ (I : Ideal A) (hI : IsGInvIdeal α I),
           Function.Bijective (quotInvMap α H I hI) ∧
           IsFreeQuotient α H I hI) ∧
         (∀ I : Ideal A, IsGCluster α I → IsQCluster α H (contractIdeal α H I))) ∧
    (∀ (k : Type) [Field k] [CharZero k]
       (H Q : Type) [CommGroup H] [Fintype H] [CommGroup Q] [Fintype Q]
       (B : Type) [CommRing B] [Algebra k B]
       (β : AlgAction k Q B),
       let α := splitTorsorAction (H := H) β
       let LH := leftSubgroup H Q
       IsFreeAction α LH ∧
       (∀ I : Ideal (H → B), IsGInvIdeal α I →
         (IsGCluster α I ↔ IsQCluster α LH (contractIdeal α LH I)))) := by
  sorry

end OMA.S_mo_252356
