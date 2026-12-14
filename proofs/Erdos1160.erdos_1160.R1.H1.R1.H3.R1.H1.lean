import OMAReductions.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Setoid.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Abel
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Module.ZMod
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Order.WellFounded
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finite.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

-- Step Erdos1160.erdos_1160.R1.H1.R1.H3.R1.H1 (Pantelidakis solvable odd-order bound, 300 <= m < 1700)
-- Credit: @wojcik-kacper

/-!
A direct proof of the Higman-type lower bound for the number of groups of
order 2^m, by counting class-two central extensions over the binary field.
The lower bound and its infinite-subsequence corollary use only this count.
-/

/-! Relating the canonical count of group isomorphism classes to finite
multiplication tables modulo simultaneous relabeling of their entries. -/

namespace Erdos1160.Tables

open CategoryTheory

/-- The group isomorphism classes counted by the upstream function. -/
def orderClasses (n : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  Quotient.mk _ '' {G : FiniteGrp.{0} | Nat.card G = n}

/-- A labeled multiplication table which is realized by a group law. -/
def GroupTable (n : ℕ) :=
  { t : Fin n → Fin n → Fin n // ∃ s : Group (Fin n), s.mul = t }

instance {n : ℕ} : Finite (GroupTable n) := by
  unfold GroupTable
  infer_instance

/-- Bundle a labeled table as a finite group. -/
noncomputable abbrev model {n : ℕ} (t : GroupTable n) : FiniteGrp.{0} :=
  @FiniteGrp.of (Fin n) t.property.choose inferInstance

/-- Evaluate a product using the multiplication of the specified bundled group. -/
def product (G : FiniteGrp) (a b : G) : G := a * b

theorem model_mul {n : ℕ} (t : GroupTable n) (a b : Fin n) :
    product (model t) a b = t.val a b :=
  congrFun (congrFun t.property.choose_spec a) b

/-- The isomorphism class of a labeled table. -/
noncomputable def groupClass {n : ℕ} (t : GroupTable n) :
    Quotient (isIsomorphicSetoid FiniteGrp.{0}) :=
  Quotient.mk _ (model t)

/-- A multiplication-preserving bijection gives an isomorphism in the category
of finite groups. -/
theorem iso_of_mul_equiv {G H : FiniteGrp} (e : G ≃ H)
    (h : ∀ a b, e (product G a b) = product H (e a) (e b)) : Nonempty (G ≅ H) := by
  let f : G ≃* H := { e with map_mul' := h }
  exact ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) f.toGrpIso⟩

/-- Every group of order n can be labeled with the elements of Fin n. -/
theorem range_groupClass (n : ℕ) : Set.range (@groupClass n) = orderClasses n := by
  ext c
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨model t, Nat.card_fin n, rfl⟩
  · rintro ⟨G, hG, rfl⟩
    let e : Fin n ≃ G := ((Nat.equivFinOfCardPos (α := G) Nat.card_pos.ne').trans
      (finCongr hG)).symm
    let law : Group (Fin n) := e.group
    let t : GroupTable n := ⟨law.mul, law, rfl⟩
    refine ⟨t, Quotient.sound ?_⟩
    apply iso_of_mul_equiv e
    intro a b
    exact (congrArg (fun z => e z) (model_mul t a b)).trans (e.apply_symm_apply (e a * e b))

theorem orderClasses_finite (n : ℕ) : (orderClasses n).Finite := by
  rw [← range_groupClass]
  exact Set.finite_range _

end Erdos1160.Tables

/-!
Counting abstract groups using marked presentations. A finite family may
contain several isomorphic groups. If an isomorphism preserving all marks
determines the parameter, each class has at most as many parameters as
there are ordered tuples of marks in one representative.
-/

namespace Erdos1160.PresentationCount

open CategoryTheory

/-- Count by the fibers of a map between finite types. -/
theorem card_le_of_fiber_bound {A B : Type*} [Finite A] [Finite B] (f : A → B)
    (M : ℕ) (h : ∀ b : B, Nat.card {a : A // f a = b} ≤ M) :
    Nat.card A ≤ Nat.card B * M := by
  classical
  let : Fintype B := Fintype.ofFinite B
  calc
    Nat.card A = ∑ b : B, Nat.card {a : A // f a = b} := by
      rw [← Nat.card_sigma]
      exact (Nat.card_congr (Equiv.sigmaFiberEquiv f)).symm
    _ ≤ ∑ _b : B, M := Finset.sum_le_sum (fun b _ => h b)
    _ = Nat.card B * M := by simp [Nat.card_eq_fintype_card]

end Erdos1160.PresentationCount

namespace Erdos1160.PresentationCount

open CategoryTheory

/-- If comparisons with one fixed representative have finite codes, and a
code determines the source parameter, the number of isomorphic parameters
in each class is at most the size of the code space. -/
theorem card_le_of_relative_codes {A C : Type*} [Finite A] [Finite C] {n : ℕ}
    (X : A → FiniteGrp.{0}) (hN : ∀ a, Nat.card (X a) = n)
    (code : ∀ a b : A, (X a ≃* X b) → C)
    (sep : ∀ (a b r : A) (e : X a ≃* X r) (f : X b ≃* X r),
      code a r e = code b r f → a = b) :
    Nat.card A ≤ Erdos1160.g n * Nat.card C := by
  classical
  let classOf (a : A) : Tables.orderClasses n := ⟨Quotient.mk _ (X a), X a, hN a, rfl⟩
  let : Finite (Tables.orderClasses n) := (Tables.orderClasses_finite n).to_subtype
  apply card_le_of_fiber_bound classOf (Nat.card C)
  intro c
  let F := {a : A // classOf a = c}
  by_cases hn : Nonempty F
  · let r := Classical.choice hn
    have sameClass (a : F) : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (X a.val)
        = Quotient.mk _ (X r.val) :=
      congrArg Subtype.val (a.property.trans r.property.symm)
    let transport (a : F) : X a.val ≃* X r.val :=
      ((inducedFunctor FiniteGrp.toGrp).mapIso
        (Classical.choice (Quotient.exact (sameClass a)))).groupIsoToMulEquiv
    let encode (a : F) : C := code a.val r.val (transport a)
    exact Nat.card_le_card_of_injective encode (fun {a b} h =>
      Subtype.ext (sep a.val b.val r.val (transport a) (transport b) h))
  · have empty : IsEmpty F := not_nonempty_iff.mp hn
    change Nat.card F ≤ Nat.card C
    simp

end Erdos1160.PresentationCount

namespace Erdos1160Growth

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- The central extension built from an arbitrary biadditive map, with two visible coordinates. -/
structure BilinearExtension (B : V →+ V →+ W) where
  base : V
  fiber : W

namespace BilinearExtension

variable {B : V →+ V →+ W}

theorem ext {x y : BilinearExtension B} (hb : x.base = y.base) (hf : x.fiber = y.fiber) : x = y := by
  cases x
  cases y
  simp_all

instance : Mul (BilinearExtension B) :=
  ⟨fun x y => ⟨x.base + y.base, x.fiber + y.fiber + B x.base y.base⟩⟩

instance : One (BilinearExtension B) := ⟨⟨0,0⟩⟩

instance : Inv (BilinearExtension B) :=
  ⟨fun x => ⟨-x.base, -x.fiber + B x.base x.base⟩⟩

@[simp] theorem mul_base (x y : BilinearExtension B) :
    (x*y).base = x.base + y.base := rfl
@[simp] theorem mul_fiber (x y : BilinearExtension B) :
    (x*y).fiber = x.fiber + y.fiber + B x.base y.base := rfl
@[simp] theorem inv_base (x : BilinearExtension B) : (x⁻¹).base = -x.base := rfl
@[simp] theorem inv_fiber (x : BilinearExtension B) :
    (x⁻¹).fiber = -x.fiber + B x.base x.base := rfl
@[simp] theorem one_base : (1 : BilinearExtension B).base = 0 := rfl
@[simp] theorem one_fiber : (1 : BilinearExtension B).fiber = 0 := rfl

instance : Group (BilinearExtension B) where
  mul_assoc x y z := by
    apply BilinearExtension.ext <;> simp [map_add] <;> abel
  one_mul x := by
    apply BilinearExtension.ext <;> simp
  mul_one x := by
    apply BilinearExtension.ext <;> simp
  inv_mul_cancel x := by
    apply BilinearExtension.ext <;> simp

def coordinateEquiv (B : V →+ V →+ W) : BilinearExtension B ≃ V × W where
  toFun x := (x.base, x.fiber)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card (B : V →+ V →+ W) :
    Nat.card (BilinearExtension B) = Nat.card V * Nat.card W := by
  rw [Nat.card_congr (coordinateEquiv B), Nat.card_prod]

open scoped commutatorElement

theorem commutator_formula (x y : BilinearExtension B) :
    ⁅x, y⁆ = ⟨0, B x.base y.base - B y.base x.base⟩ := by
  rw [commutatorElement_def]
  apply BilinearExtension.ext <;> simp [map_add, map_neg]
  abel

end BilinearExtension

end Erdos1160Growth

namespace Erdos1160Growth.BilinearExtension

open scoped commutatorElement

private theorem double_zero {s : ℕ} (w : Fin s → ZMod 2) : w+w = 0 := by
  funext i
  have h : ∀ z : ZMod 2, z+z = 0 := by decide
  exact h (w i)

theorem lift_square_eq_of_base_eq {V : Type*} [AddCommGroup V] {s : ℕ}
    {B : V →+ V →+ (Fin s → ZMod 2)} {a b : BilinearExtension B} (h : a.base = b.base) :
    a * a = b * b := by
  apply BilinearExtension.ext
  · simp only [mul_base, h]
  · simp only [mul_fiber, double_zero, zero_add, h]

theorem lift_commutator_eq_of_base_eq {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    {B : V →+ V →+ W} {a b c d : BilinearExtension B}
    (hac : a.base = c.base) (hbd : b.base = d.base) :
    ⁅a,b⁆ = ⁅c,d⁆ := by
  rw [commutator_formula, commutator_formula, hac, hbd]

end Erdos1160Growth.BilinearExtension

open scoped BigOperators commutatorElement

namespace Erdos1160Growth.SharpFamily

abbrev V (d : ℕ) := Fin d → ZMod 2
abbrev Slot (d s : ℕ) := (Σ i : Fin d, Fin i.val) ⊕ Fin (d-s)
abbrev Param (d s : ℕ) := Slot d s → V s

variable {d s : ℕ}

def basis {k : ℕ} (i : Fin k) : V k := Pi.single i 1

def entry (t : Param d s) (i j : Fin d) : V s :=
  if h : j < i then t (.inl ⟨i, ⟨j.val,h⟩⟩)
  else if i = j then
    if hl : i.val < s then basis ⟨i.val, hl⟩
    else t (.inr ⟨i.val - s, by have := i.isLt; omega⟩)
  else 0

theorem entry_fixed {t : Param d s} (i : Fin s) (hs : s ≤ d) :
    entry t (Fin.castLE hs i) (Fin.castLE hs i) = basis i := by
  simp [entry, i.isLt]

theorem entry_upper {t : Param d s} {i j : Fin d} (h : i < j) : entry t i j = 0 := by
  simp [entry, not_lt_of_ge (le_of_lt h), ne_of_lt h]

theorem entry_injective {t u : Param d s} (h : ∀ i j, entry t i j = entry u i j) : t = u := by
  funext k
  rcases k with ⟨i,j⟩ | k
  · let j' : Fin d := ⟨j.val, j.isLt.trans i.isLt⟩
    have hj : j' < i := j.isLt
    simpa [entry,hj,j'] using h i j'
  · have hk : s + k.val < d := by have := k.isLt; omega
    let i : Fin d := ⟨s + k.val, hk⟩
    have hi : ¬ i.val < s := by simp [i]
    simpa [entry,hi,i] using h i i

def form (t : Param d s) : V d →+ V d →+ V s where
  toFun a :=
    { toFun := fun b k => ∑ i, ∑ j, a i * b j * entry t i j k
      map_zero' := by funext k; simp
      map_add' := by
        intro b c
        funext k
        simp [mul_add, add_mul, Finset.sum_add_distrib] }
  map_zero' := by ext b k; simp
  map_add' := by
    intro a b
    ext c k
    simp [add_mul, Finset.sum_add_distrib]

abbrev G (t : Param d s) := BilinearExtension (form t)

def gen (t : Param d s) (i : Fin d) : G t := ⟨basis i, 0⟩
def Z (t : Param d s) (z : V s) : G t := ⟨0, z⟩

lemma eval_basis (t : Param d s) (i j : Fin d) :
    form t (basis i) (basis j) = entry t i j := by
  funext k
  change (∑ a, ∑ b, basis i a * basis j b * entry t a b k) = _
  simp [basis, Pi.single_apply, ite_mul, mul_ite, Finset.sum_ite_eq']

theorem double_zero {k : ℕ} (v : V k) : v + v = 0 := by
  funext j
  exact (show ∀ x : ZMod 2, x + x = 0 by decide) (v j)

theorem gen_sq (t : Param d s) (i : Fin d) : gen t i * gen t i = Z t (entry t i i) := by
  apply BilinearExtension.ext
  · exact double_zero (basis i)
  · change 0 + 0 + form t (basis i) (basis i) = entry t i i
    rw [zero_add, zero_add, eval_basis]

theorem gen_comm (t : Param d s) (i j : Fin d) (h : j < i) :
    ⁅gen t i, gen t j⁆ = Z t (entry t i j) := by
  rw [BilinearExtension.commutator_formula]
  apply BilinearExtension.ext
  · rfl
  · change form t (basis i) (basis j) - form t (basis j) (basis i) = _
    rw [eval_basis, eval_basis, entry_upper h, sub_zero]
    rfl

theorem Z_injective (t : Param d s) : Function.Injective (Z t) :=
  fun _ _ h => congrArg BilinearExtension.fiber h

theorem Z_add (t : Param d s) (u v : V s) : Z t (u + v) = Z t u * Z t v := by
  apply BilinearExtension.ext <;> simp [Z]

end Erdos1160Growth.SharpFamily

namespace Erdos1160Growth.SharpFamily

open scoped commutatorElement

variable {d s : ℕ}

/-- Two homomorphisms from different presentations that agree on all coordinate fibers
agree on every element of the common central vector space. -/
theorem map_Z_agree {R : Type*} [Group R] {t u : Param d s}
    (e : G t →* R) (f : G u →* R)
    (h : ∀ i : Fin s, e (Z t (basis i)) = f (Z u (basis i))) (w : V s) :
    e (Z t w) = f (Z u w) := by
  have hz : e (Z t 0) = f (Z u 0) := e.map_one.trans f.map_one.symm
  induction w using Pi.single_induction with
  | zero => exact hz
  | add a b ha hb => rw [Z_add, Z_add, map_mul, map_mul, ha, hb]
  | single i x =>
    have bit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases bit x with rfl | rfl
    · simpa only [Pi.single_zero] using hz
    · exact h i

/-- Projecting the images of the d generators into the elementary abelian quotient
gives a complete code for presentations mapping isomorphically into one fixed target. -/
theorem recover_of_equal_base (hs : s ≤ d) (t u r : Param d s)
    (e : G t ≃* G r) (f : G u ≃* G r)
    (h : ∀ i : Fin d, (e (gen t i)).base = (f (gen u i)).base) : t = u := by
  have hsquare (i : Fin d) : e (Z t (entry t i i)) = f (Z u (entry u i i)) := by
    rw [← gen_sq, ← gen_sq, map_mul, map_mul]
    exact BilinearExtension.lift_square_eq_of_base_eq (h i)
  have hfix (i : Fin s) : e (Z t (basis i)) = f (Z u (basis i)) := by
    simpa only [entry_fixed i hs] using hsquare (Fin.castLE hs i)
  have recover {v w : V s} (hv : e (Z t v) = f (Z u w)) : v = w := by
    have hsame := map_Z_agree e.toMonoidHom f.toMonoidHom hfix v
    exact Z_injective u (f.injective (hsame.symm.trans hv))
  apply entry_injective
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [entry_upper hij, entry_upper hij]
  · exact recover (hsquare i)
  · apply recover
    rw [← gen_comm t i j hji, ← gen_comm u i j hji, map_commutatorElement, map_commutatorElement]
    exact BilinearExtension.lift_commutator_eq_of_base_eq (h i) (h j)

end Erdos1160Growth.SharpFamily

namespace Erdos1160Growth.SharpFamily

theorem triangular_card (d : ℕ) :
    Nat.card ((i : Fin d) × Fin i.val) = d * (d - 1) / 2 := by
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) d).trans (Finset.sum_range_id d)

end Erdos1160Growth.SharpFamily

namespace Erdos1160Growth.SharpFamily

private instance {d s : ℕ} (t : Param d s) : Finite (G t) :=
  Finite.of_equiv _ (BilinearExtension.coordinateEquiv (form t)).symm

private def bundled {d s : ℕ} (t : Param d s) : FiniteGrp.{0} := FiniteGrp.of (G t)

private theorem bundled_order {d s : ℕ} (t : Param d s) : Nat.card (bundled t) = 2 ^ (d+s) := by
  change Nat.card (BilinearExtension (form t)) = _
  rw [BilinearExtension.card]
  simp only [V, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_add]

theorem parameter_card {d s : ℕ} (hs : s ≤ d) :
    Nat.card (Param d s) = 2 ^ (s * (d * (d - 1) / 2 + d - s)) := by
  change Nat.card (Slot d s → Fin s → ZMod 2) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul]
  unfold Slot
  rw [Nat.card_sum, triangular_card, Nat.card_fin]
  have h : d * (d - 1) / 2 + (d - s) = d * (d - 1) / 2 + d - s := by omega
  rw [h]

/-- Lower bound from the explicit family with s diagonal squares fixed to a
fiber basis. A comparison with a representative needs only d base vectors
of d bits each. -/
theorem sharp_parameter_lower {d s : ℕ} (hs : s ≤ d) :
    2 ^ (s * (d * (d - 1) / 2 + d - s)) ≤
      Erdos1160.g (2 ^ (d+s)) * 2 ^ (d*d) := by
  let code (a r : Param d s) (e : bundled a ≃* bundled r) (i : Fin d) : V d :=
    (e (gen a i) : G r).base
  have sep (a b r : Param d s) (e : bundled a ≃* bundled r) (f : bundled b ≃* bundled r)
      (h : code a r e = code b r f) : a = b :=
    recover_of_equal_base hs a b r e f (congrFun h)
  have h := Erdos1160.PresentationCount.card_le_of_relative_codes bundled bundled_order code sep
  rw [parameter_card hs] at h
  change _ ≤ _ * Nat.card (Fin d → Fin d → ZMod 2) at h
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul] using h

end Erdos1160Growth.SharpFamily

namespace Erdos1160Growth.SharpFamily

private theorem converted_bound (m d s : ℕ) (hs : s ≤ d) (horder : d+s=m)
    (hexp : 2*m^3 + (d*d)*27 ≤ (s*(d*(d-1)/2+d-s))*27 + 12*m^2) :
    2^(2*m^3) ≤ Erdos1160.g (2^m)^27 * 2^(12*m^2) := by
  have count := Nat.pow_le_pow_left (sharp_parameter_lower hs) 27
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, horder] at count
  apply Nat.le_of_mul_le_mul_right (c := 2^((d*d)*27)) _ (Nat.pow_pos (by decide))
  calc
    2^(2*m^3) * 2^((d*d)*27) = 2^(2*m^3+(d*d)*27) := (pow_add _ _ _).symm
    _ ≤ 2^((s*(d*(d-1)/2+d-s))*27+12*m^2) := Nat.pow_le_pow_right (by decide) hexp
    _ = _ := pow_add _ _ _
    _ ≤ (Erdos1160.g (2^m)^27 * 2^((d*d)*27)) * 2^(12*m^2) :=
      Nat.mul_le_mul_right _ count
    _ = _ := Nat.mul_right_comm _ _ _

private theorem triangle_even (u : ℕ) :
    (2*u)*(2*u-1)/2 = u*(2*u-1) := by
  rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]

private theorem triangle_odd (u : ℕ) :
    (2*u+1)*(2*u+1-1)/2 = (2*u+1)*u := by
  have h : 2*u+1-1 = 2*u := by omega
  rw [h, show (2*u+1)*(2*u) = (2*u+1)*u*2 by ring, Nat.mul_div_cancel _ (by decide)]

/-- The sharp cubic and quadratic terms of Higman's lower bound, with all denominators
cleared and a single estimate valid in each of the three residue classes. -/
theorem higman_lower_all (m : ℕ) (hm : 3 ≤ m) :
    2^(2*m^3) ≤ Erdos1160.g (2^m)^27 * 2^(12*m^2) := by
  let k := m/3-1
  have cases_m : m=3*(k+1) ∨ m=3*(k+1)+1 ∨ m=3*(k+1)+2 := by
    dsimp [k]
    omega
  have even_pred : 2*(k+1)-1 = 2*k+1 := by omega
  rcases cases_m with h | h | h
  · apply converted_bound m (2*(k+1)) (k+1) (by omega) (by omega)
    rw [h, triangle_even, even_pred]
    have sub_id : (k+1)*(2*k+1)+2*(k+1)-(k+1) = (k+1)*(2*k+1)+(k+1) := by omega
    rw [sub_id]
    exact le_of_eq (by ring)
  · apply converted_bound m (2*(k+1)) (k+2) (by omega) (by omega)
    rw [h, triangle_even, even_pred]
    have sub_id : (k+1)*(2*k+1)+2*(k+1)-(k+2) = (k+1)*(2*k+1)+k := by omega
    rw [sub_id]
    apply Nat.le.intro (k := 27*k+10)
    ring
  · apply converted_bound m (2*(k+1)+1) (k+2) (by omega) (by omega)
    rw [h, triangle_odd]
    have sub_id : (2*(k+1)+1)*(k+1)+(2*(k+1)+1)-(k+2) =
        (2*(k+1)+1)*(k+1)+(k+1) := by omega
    rw [sub_id]
    apply Nat.le.intro (k := 18*k+23)
    ring

end Erdos1160Growth.SharpFamily

-- Step Erdos1160.erdos_1160.variants.sum.R3.H1.R1.H2.R1.H1: g(p^a)^6 * p^a <= p^(a^3)
-- Credit: @gertjanvdgoot

/-!
# The pc-presentation bound g(p^n) <= p^(C(n,2)+C(n,3)) = p^((n^3-n)/6)

* `exists_pcData`: every group of order p^n has a central series with factors of order p,
  with chosen elements a k in S k but not in S (k+1).
* `nf_bijective`, `mem_S_iff`, `nf_split`: every element is a unique normal-form product
  a 0 ^ e 0 * ... * a (n-1) ^ e (n-1).
* `rigid`: the codes (coordinates of a k ^ p and of the commutator-type elements) determine
  the group up to isomorphism.
* `T_ncard`, `code_mem_T`: there are p^(C(n,2)+C(n,3)) possible codes.
* `g_le`, `OMA.solution`: injecting isomorphism classes into codes gives the bound.
-/

namespace OMA.PC

instance instNeZeroOfFactPrime (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩

/-- A central series `G = S 0 ≥ S 1 ≥ ... ≥ S n = ⊥` with `|S k| = p^(n-k)`, together with
chosen elements `a k ∈ S k \ S (k+1)` whose `p`-th power lies in `S (k+1)`. -/
structure PCData (p n : ℕ) (G : Type*) [Group G] where
  S : ℕ → Subgroup G
  a : ℕ → G
  S_zero : S 0 = ⊤
  S_anti : ∀ k, S (k + 1) ≤ S k
  card_S : ∀ k ≤ n, Nat.card (S k) = p ^ (n - k)
  a_mem : ∀ k, a k ∈ S k
  a_not_mem : ∀ k < n, a k ∉ S (k + 1)
  pow_mem : ∀ k, a k ^ p ∈ S (k + 1)
  central : ∀ k, ∀ g : G, ∀ x ∈ S k, g * x * g⁻¹ * x⁻¹ ∈ S (k + 1)

variable {p n : ℕ} {G : Type*} [Group G] {H : Type*} [Group H]

/-! ## M1: existence -/

/-- Every group of order `p^n` carries pc data. -/
theorem exists_pcData [Fact p.Prime] [Finite G] (hG : Nat.card G = p ^ n) :
    Nonempty (PCData p n G) := by
  have hp : p.Prime := Fact.out
  induction n generalizing G with
  | zero =>
    exact ⟨{
      S := fun _ => ⊤
      a := fun _ => 1
      S_zero := rfl
      S_anti := fun _ => le_rfl
      card_S := fun k hk => by simp [hG]
      a_mem := fun _ => Subgroup.mem_top _
      a_not_mem := fun k hk => absurd hk (by omega)
      pow_mem := fun _ => Subgroup.mem_top _
      central := fun _ _ _ _ => Subgroup.mem_top _ }⟩
  | succ n ih =>
    -- a central element of order p
    obtain ⟨k, hk0, hk⟩ := IsPGroup.card_center_eq_prime_pow hG (Nat.succ_pos n)
    have hdvd : p ∣ Nat.card (Subgroup.center G) := by
      rw [hk]; exact dvd_pow_self p hk0.ne'
    obtain ⟨⟨z, hzc⟩, hz⟩ := exists_prime_orderOf_dvd_card' p hdvd
    rw [Subgroup.orderOf_mk] at hz
    set Z : Subgroup G := Subgroup.zpowers z with hZdef
    have hZc : Z ≤ Subgroup.center G := (Subgroup.zpowers_le).2 hzc
    have : Z.Normal := ⟨fun x hx g => by
      rw [Subgroup.mem_center_iff.1 (hZc hx) g, mul_inv_cancel_right]; exact hx⟩
    have hZcard : Nat.card Z = p := by rw [hZdef, Nat.card_zpowers, hz]
    have hQ : Nat.card (G ⧸ Z) = p ^ n := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
      rw [hG, hZcard, pow_succ] at h
      exact (Nat.eq_of_mul_eq_mul_right hp.pos h).symm
    obtain ⟨dQ⟩ := ih hQ
    have hz1 : z ≠ 1 := by
      intro h; rw [h, orderOf_one] at hz; exact hp.one_lt.ne hz
    have hzZ : z ∈ Z := Subgroup.mem_zpowers z
    have hmk : ∀ x : G, (QuotientGroup.mk' Z x) = (x : G ⧸ Z) := fun _ => rfl
    have cardC : ∀ H : Subgroup (G ⧸ Z),
        Nat.card (H.comap (QuotientGroup.mk' Z)) = p * Nat.card H := by
      intro H
      rw [← hZcard]
      exact QuotientGroup.card_preimage_mk Z (H : Set (G ⧸ Z))
    have hSn : dQ.S n = ⊥ := by
      rw [← Subgroup.card_eq_one, dQ.card_S n le_rfl, Nat.sub_self, pow_zero]
    classical
    refine ⟨{
      S := fun k => if k ≤ n then (dQ.S k).comap (QuotientGroup.mk' Z) else ⊥
      a := fun k => if k < n then (dQ.a k).out else if k = n then z else 1
      S_zero := ?_, S_anti := ?_, card_S := ?_, a_mem := ?_, a_not_mem := ?_,
      pow_mem := ?_, central := ?_ }⟩
    · simp [dQ.S_zero]
    · intro k
      by_cases h1 : k + 1 ≤ n
      · simp only [h1, if_true, show k ≤ n by omega]
        exact Subgroup.comap_mono (dQ.S_anti k)
      · simp only [h1, if_false]; exact bot_le
    · intro k hk
      by_cases h1 : k ≤ n
      · simp only [h1, if_true]
        rw [cardC, dQ.card_S k h1, ← pow_succ']
        congr 1; omega
      · simp only [h1, if_false, Subgroup.card_bot]
        rw [show n + 1 - k = 0 by omega, pow_zero]
    · intro k
      by_cases h1 : k < n
      · simp only [h1, if_true, show k ≤ n by omega, Subgroup.mem_comap, hmk,
          QuotientGroup.out_eq']
        exact dQ.a_mem k
      · by_cases h2 : k = n
        · subst h2
          simp only [lt_irrefl, if_false, if_true, le_rfl, Subgroup.mem_comap, hSn]
          exact (QuotientGroup.eq_one_iff z).2 hzZ
        · simp only [h1, h2, if_false, show ¬ k ≤ n by omega]
          exact Subgroup.one_mem _
    · intro k hk
      by_cases h1 : k < n
      · simp only [h1, if_true, show k + 1 ≤ n by omega, Subgroup.mem_comap, hmk,
          QuotientGroup.out_eq']
        exact dQ.a_not_mem k h1
      · have h2 : k = n := by omega
        subst h2
        simp only [lt_irrefl, if_false, if_true, show ¬ k + 1 ≤ k by omega,
          Subgroup.mem_bot]
        exact hz1
    · intro k
      by_cases h1 : k < n
      · simp only [h1, if_true, show k + 1 ≤ n by omega, Subgroup.mem_comap, hmk]
        rw [QuotientGroup.mk_pow, QuotientGroup.out_eq']
        exact dQ.pow_mem k
      · by_cases h2 : k = n
        · subst h2
          simp only [lt_irrefl, if_false, if_true, show ¬ k + 1 ≤ k by omega,
            Subgroup.mem_bot]
          rw [← hz]; exact pow_orderOf_eq_one z
        · simp only [h1, h2, if_false, show ¬ k + 1 ≤ n by omega, one_pow]
          exact Subgroup.one_mem _
    · intro k g x hx
      by_cases h1 : k + 1 ≤ n
      · simp only [h1, if_true, show k ≤ n by omega, Subgroup.mem_comap] at hx ⊢
        simpa only [map_mul, map_inv] using dQ.central k _ _ hx
      · simp only [h1, if_false, Subgroup.mem_bot]
        have hxZ : x ∈ Z := by
          by_cases h2 : k ≤ n
          · have h3 : k = n := by omega
            subst h3
            simp only [h2, if_true, Subgroup.mem_comap, hSn, Subgroup.mem_bot, hmk] at hx
            exact (QuotientGroup.eq_one_iff x).1 hx
          · simp only [h2, if_false, Subgroup.mem_bot] at hx
            rw [hx]; exact Subgroup.one_mem _
        have hxc : x ∈ Subgroup.center G := hZc hxZ
        rw [Subgroup.mem_center_iff.1 hxc g]
        group

/-! ## M2: normal forms -/

/-- The normal-form product `a 0 ^ e 0 * a 1 ^ e 1 * ... * a (n-1) ^ e (n-1)`. -/
def nf (d : PCData p n G) (e : Fin n → Fin p) : G :=
  (List.ofFn fun i : Fin n => d.a i ^ (e i : ℕ)).prod

lemma S_le (d : PCData p n G) {i j : ℕ} (h : i ≤ j) : d.S j ≤ d.S i :=
  antitone_nat_of_succ_le d.S_anti h

lemma nf_mem_of_zero [Fact p.Prime] (d : PCData p n G) {k : ℕ} (e : Fin n → Fin p)
    (he : ∀ i : Fin n, i.val < k → e i = 0) : nf d e ∈ d.S k := by
  unfold nf
  apply Subgroup.list_prod_mem
  intro x hx
  rw [List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  by_cases hi : i.val < k
  · simp [he i hi]
  · exact Subgroup.pow_mem _ (S_le d (not_lt.mp hi) (d.a_mem i)) _

lemma dvd_of_pow_mem [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) {m : ℕ}
    (hm : d.a k ^ m ∈ d.S (k + 1)) : p ∣ m := by
  have hp : p.Prime := Fact.out
  by_contra h
  have hc : Nat.Coprime m p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
  apply d.a_not_mem k hk
  have hg := Nat.gcd_eq_gcd_ab m p
  rw [hc.gcd_eq_one, Nat.cast_one] at hg
  have : d.a k = (d.a k ^ m) ^ (Nat.gcdA m p) * (d.a k ^ p) ^ (Nat.gcdB m p) := by
    rw [← zpow_natCast, ← zpow_natCast (d.a k) p, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hg,
      zpow_one]
  rw [this]
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hm _) (Subgroup.zpow_mem _ (d.pow_mem k) _)

lemma pow_mul_inj_aux [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) {e₁ e₂ : ℕ}
    (h12 : e₁ ≤ e₂) (h2 : e₂ < p) {y₁ y₂ : G} (hy₁ : y₁ ∈ d.S (k + 1)) (hy₂ : y₂ ∈ d.S (k + 1))
    (h : d.a k ^ e₁ * y₁ = d.a k ^ e₂ * y₂) : e₁ = e₂ := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h12
  rw [pow_add, mul_assoc, mul_right_inj] at h
  have hmem : d.a k ^ c ∈ d.S (k + 1) := by
    have : d.a k ^ c = y₁ * y₂⁻¹ := by rw [h]; group
    rw [this]; exact Subgroup.mul_mem _ hy₁ (Subgroup.inv_mem _ hy₂)
  have := dvd_of_pow_mem d hk hmem
  have hc : c = 0 := Nat.eq_zero_of_dvd_of_lt this (by omega)
  omega

lemma pow_mul_inj [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) {e₁ e₂ : ℕ}
    (h1 : e₁ < p) (h2 : e₂ < p) {y₁ y₂ : G} (hy₁ : y₁ ∈ d.S (k + 1)) (hy₂ : y₂ ∈ d.S (k + 1))
    (h : d.a k ^ e₁ * y₁ = d.a k ^ e₂ * y₂) : e₁ = e₂ := by
  rcases le_total e₁ e₂ with h12 | h12
  · exact pow_mul_inj_aux d hk h12 h2 hy₁ hy₂ h
  · exact (pow_mul_inj_aux d hk h12 h1 hy₂ hy₁ h.symm).symm

lemma update_zero_below [Fact p.Prime] {k : ℕ} (hk : k < n) (f : Fin n → Fin p)
    (hf : ∀ i : Fin n, i.val < k → f i = 0) :
    ∀ i : Fin n, i.val < k + 1 → Function.update f ⟨k, hk⟩ 0 i = 0 := by
  intro i hi
  by_cases hik : i = ⟨k, hk⟩
  · subst hik; simp
  · rw [Function.update_of_ne hik]
    exact hf i (by
      have : i.val ≠ k := fun h' => hik (Fin.ext h')
      omega)

lemma nf_split' [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) (e : Fin n → Fin p)
    (he : ∀ i : Fin n, i.val < k → e i = 0) :
    nf d e = d.a k ^ (e ⟨k, hk⟩ : ℕ) * nf d (Function.update e ⟨k, hk⟩ 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + (m + 1) := ⟨n - k - 1, by omega⟩
  have hnat : (Fin.natAdd k (0 : Fin (m + 1))) = ⟨k, hk⟩ := Fin.ext (by simp)
  have h1 : ∀ f : Fin (k + (m + 1)) → Fin p, (∀ i : Fin (k + (m + 1)), i.val < k → f i = 0) →
      (List.ofFn fun i : Fin k =>
        d.a ↑(i.castLE (Nat.le_add_right k (m + 1))) ^
          (f (i.castLE (Nat.le_add_right k (m + 1))) : ℕ)).prod = 1 := by
    intro f hf
    apply List.prod_eq_one
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    simp [hf (i.castLE (Nat.le_add_right k (m + 1))) i.isLt]
  unfold nf
  rw [List.ofFn_add (n := k) (m := m + 1), List.ofFn_add (n := k) (m := m + 1), List.prod_append, List.prod_append, h1 e he,
    h1 _ (fun i hi => update_zero_below hk e he i (by omega)), one_mul, one_mul,
    List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, hnat]
  simp only [Function.update_self, Fin.val_zero, pow_zero, one_mul]
  congr 2
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [Function.update_of_ne]
  intro h
  have := congrArg Fin.val h
  simp at this

lemma nf_injective_aux [Fact p.Prime] (d : PCData p n G) :
    ∀ j k : ℕ, j + k = n → ∀ e e' : Fin n → Fin p, (∀ i : Fin n, i.val < k → e i = 0) →
      (∀ i : Fin n, i.val < k → e' i = 0) → nf d e = nf d e' → e = e' := by
  intro j
  induction j with
  | zero =>
    intro k hk e e' he he' _
    funext i
    rw [he i (by omega), he' i (by omega)]
  | succ j ih =>
    intro k hjk e e' he he' h
    have hk : k < n := by omega
    rw [nf_split' d hk e he, nf_split' d hk e' he'] at h
    have hu := fun f hf => update_zero_below (p := p) hk f hf
    have hek := pow_mul_inj d hk (e ⟨k, hk⟩).isLt (e' ⟨k, hk⟩).isLt
      (nf_mem_of_zero d _ (hu e he)) (nf_mem_of_zero d _ (hu e' he')) h
    rw [hek, mul_right_inj] at h
    have hupd := ih (k + 1) (by omega) _ _ (hu e he) (hu e' he') h
    funext i
    by_cases hik : i = ⟨k, hk⟩
    · subst hik; exact Fin.ext hek
    · have := congrFun hupd i
      rwa [Function.update_of_ne hik, Function.update_of_ne hik] at this

theorem nf_bijective [Fact p.Prime] [Finite G] (d : PCData p n G) :
    Function.Bijective (nf d) := by
  refine Function.Injective.bijective_of_nat_card_le
    (fun e e' h => nf_injective_aux d n 0 (by omega) e e' (by simp) (by simp) h) ?_
  have := d.card_S 0 (Nat.zero_le _)
  rw [d.S_zero, Subgroup.card_top] at this
  rw [this]
  simp

theorem mem_S_iff [Fact p.Prime] [Finite G] (d : PCData p n G) {k : ℕ} (hk : k ≤ n)
    (e : Fin n → Fin p) : nf d e ∈ d.S k ↔ ∀ i : Fin n, i.val < k → e i = 0 := by
  constructor
  · intro h
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      have hk' : k < n := by omega
      have hz := ih (by omega) (S_le d (Nat.le_succ k) h)
      have hsplit := nf_split' d hk' e hz
      have hy := nf_mem_of_zero d _ (update_zero_below hk' e hz)
      have hmem : d.a k ^ (e ⟨k, hk'⟩ : ℕ) ∈ d.S (k + 1) := by
        have : d.a k ^ (e ⟨k, hk'⟩ : ℕ) =
            nf d e * (nf d (Function.update e ⟨k, hk'⟩ 0))⁻¹ := by
          rw [hsplit]; group
        rw [this]; exact Subgroup.mul_mem _ h (Subgroup.inv_mem _ hy)
      have hek : e ⟨k, hk'⟩ = 0 :=
        Fin.ext (Nat.eq_zero_of_dvd_of_lt (dvd_of_pow_mem d hk' hmem) (e _).isLt)
      intro i hi
      by_cases hik : i.val < k
      · exact hz i hik
      · have : i = ⟨k, hk'⟩ := Fin.ext (by simp; omega)
        rw [this, hek]
  · exact nf_mem_of_zero d e

theorem nf_split [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) (e : Fin n → Fin p)
    (he : ∀ i : Fin n, i.val < k → e i = 0) :
    nf d e = d.a k ^ (e ⟨k, hk⟩ : ℕ) * nf d (Function.update e ⟨k, hk⟩ 0) :=
  nf_split' d hk e he


/-- Coordinates: the inverse of `nf`. -/
noncomputable def coord [Fact p.Prime] [Finite G] (d : PCData p n G) : G → (Fin n → Fin p) :=
  (Equiv.ofBijective _ (nf_bijective d)).symm

/-! ## The code of pc data -/

/-- The code space: power codes and commutator codes, as coordinate vectors. -/
abbrev Code (p n : ℕ) := (Fin n → Fin n → Fin p) × (Fin n → Fin n → Fin n → Fin p)

/-- The code: coordinates of `a i ^ p`, and for `i < j` of `(a j)⁻¹ * ((a i)⁻¹ * a j * a i)`. -/
noncomputable def code [Fact p.Prime] [Finite G] (d : PCData p n G) : Code p n :=
  (fun i => coord d (d.a i ^ p),
   fun i j => if i < j then coord d ((d.a j)⁻¹ * ((d.a i)⁻¹ * d.a j * d.a i)) else 0)

/-- The codes that can occur. -/
def T (p n : ℕ) [Fact p.Prime] : Set (Code p n) :=
  {c | (∀ i t : Fin n, t.val ≤ i.val → c.1 i t = 0) ∧
       (∀ i j t : Fin n, (¬ i < j ∨ t.val ≤ j.val) → c.2 i j t = 0)}

/-! ## M3: rigidity -/


section RigidHelpers

theorem nf_coord [Fact p.Prime] [Finite G] (d : PCData p n G) (g : G) : nf d (coord d g) = g :=
  Equiv.ofBijective_apply_symm_apply _ (nf_bijective d) g

theorem coord_nf [Fact p.Prime] [Finite G] (d : PCData p n G) (e : Fin n → Fin p) :
    coord d (nf d e) = e :=
  Equiv.ofBijective_symm_apply_apply _ (nf_bijective d) e

theorem nf_zero [Fact p.Prime] (d : PCData p n G) : nf d 0 = 1 := by
  simp [nf]

theorem coord_one [Fact p.Prime] [Finite G] (d : PCData p n G) : coord d 1 = 0 := by
  rw [← nf_zero d, coord_nf]

theorem mem_S_coord [Fact p.Prime] [Finite G] (d : PCData p n G) {k : ℕ} (hk : k ≤ n) (x : G) :
    x ∈ d.S k ↔ ∀ i : Fin n, i.val < k → coord d x i = 0 := by
  conv_lhs => rw [← nf_coord d x]
  exact mem_S_iff d hk _

theorem eq_one_of_mem_S_n [Fact p.Prime] [Finite G] (d : PCData p n G) {x : G}
    (hx : x ∈ d.S n) : x = 1 := by
  have h := (mem_S_coord d le_rfl x).1 hx
  have : coord d x = 0 := funext fun i => h i i.isLt
  rw [← nf_coord d x, this, nf_zero]

theorem upd_zero_vanish {k : ℕ} (hk : k < n) (c : Fin n → Fin p) [NeZero p]
    (hc : ∀ i : Fin n, i.val < k → c i = 0) :
    ∀ i : Fin n, i.val ≤ k → Function.update c ⟨k, hk⟩ 0 i = 0 := by
  intro i hi
  by_cases h : i = ⟨k, hk⟩
  · subst h; simp
  · rw [Function.update_of_ne h]
    exact hc i (by have : i.val ≠ k := fun h' => h (Fin.ext h'); omega)

theorem nf_update [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) (c : Fin n → Fin p)
    (hc : ∀ i : Fin n, i.val ≤ k → c i = 0) (v : ℕ) (hv : v < p) :
    nf d (Function.update c ⟨k, hk⟩ ⟨v, hv⟩) = d.a k ^ v * nf d c := by
  rw [nf_split d hk _ (fun i hi => ?_)]
  · rw [Function.update_self, Function.update_idem,
      Function.update_eq_self_iff.mpr (hc _ le_rfl).symm]
  · have hne : i ≠ ⟨k, hk⟩ := ne_of_lt (show i < ⟨k, hk⟩ from hi)
    rw [Function.update_of_ne hne]
    exact hc i hi.le

theorem decomp [Fact p.Prime] [Finite G] (d : PCData p n G) {k : ℕ} (hk : k < n) (x : G)
    (hx : x ∈ d.S k) : ∃ v < p, ∃ y ∈ d.S (k + 1), x = d.a k ^ v * y := by
  have hc : ∀ i : Fin n, i.val < k → coord d x i = 0 := (mem_S_coord d hk.le x).1 hx
  have hz := upd_zero_vanish hk (coord d x) hc
  refine ⟨(coord d x ⟨k, hk⟩).val, (coord d x ⟨k, hk⟩).isLt,
    nf d (Function.update (coord d x) ⟨k, hk⟩ 0), ?_, ?_⟩
  · rw [mem_S_iff d hk]
    intro i hi
    exact hz i (by omega)
  · rw [← nf_update d hk _ hz _ (coord d x ⟨k, hk⟩).isLt, Function.update_idem]
    simp [nf_coord]


theorem conj_mem' (d : PCData p n G) (m : ℕ) {x : G} (hx : x ∈ d.S m) (g : G) :
    g⁻¹ * x * g ∈ d.S m := by
  have := (d.S m).mul_mem (d.S_anti m (d.central m g⁻¹ x hx)) hx
  simpa [mul_assoc] using this

theorem conj_pow' (a c : G) (v : ℕ) : (a⁻¹ * c * a) ^ v = a⁻¹ * c ^ v * a := by
  induction v with
  | zero => simp
  | succ v ih => rw [pow_succ, ih, pow_succ]; group

theorem down_ind {P : ℕ → Prop} (k N : ℕ) (hN : P N)
    (hstep : ∀ m, k ≤ m → m < N → P (m + 1) → P m) : ∀ m, k ≤ m → m ≤ N → P m := by
  suffices ∀ d m, N - m = d → k ≤ m → m ≤ N → P m from fun m h1 h2 => this _ m rfl h1 h2
  intro d
  induction d with
  | zero =>
    intro m hd _ hm
    obtain rfl : m = N := by omega
    exact hN
  | succ d ih =>
    intro m hd hkm hm
    exact hstep m hkm (by omega) (ih (m + 1) (by omega) (by omega) (by omega))

/-- The candidate isomorphism. -/
noncomputable def phi [Fact p.Prime] [Finite G] [Finite H] (dG : PCData p n G)
    (dH : PCData p n H) : G → H :=
  fun x => nf dH (coord dG x)

variable [Fact p.Prime] [Finite G] [Finite H] (dG : PCData p n G) (dH : PCData p n H)

theorem phi_one : phi dG dH 1 = 1 := by
  simp only [phi, coord_one, nf_zero]

theorem phi_step {k : ℕ} (hk : k < n) {e : ℕ} (he : e < p) {y : G} (hy : y ∈ dG.S (k + 1)) :
    phi dG dH (dG.a k ^ e * y) = dH.a k ^ e * phi dG dH y := by
  have hc : ∀ i : Fin n, i.val ≤ k → coord dG y i = 0 := fun i hi =>
    (mem_S_coord dG (Nat.succ_le_of_lt hk) y).1 hy i (by omega)
  have h1 := nf_update dG hk (coord dG y) hc e he
  have h2 := nf_update dH hk (coord dG y) hc e he
  rw [nf_coord] at h1
  unfold phi
  rw [← h1, coord_nf, h2]

theorem phi_code_pow (h : code dG = code dH) {k : ℕ} (hk : k < n) :
    phi dG dH (dG.a k ^ p) = dH.a k ^ p := by
  have hc := congrFun (congrArg Prod.fst h) ⟨k, hk⟩
  dsimp only [code] at hc
  exact (congrArg (nf dH) hc).trans (nf_coord dH _)

theorem phi_conj_gen (h : code dG = code dH) {k j : ℕ} (hkj : k < j) (hj : j < n) :
    phi dG dH ((dG.a k)⁻¹ * dG.a j * dG.a k) = (dH.a k)⁻¹ * dH.a j * dH.a k := by
  have hk : k < n := by omega
  have hc := congrFun (congrFun (congrArg Prod.snd h) ⟨k, hk⟩) ⟨j, hj⟩
  dsimp only [code] at hc
  rw [if_pos (show (⟨k, hk⟩ : Fin n) < ⟨j, hj⟩ from hkj),
    if_pos (show (⟨k, hk⟩ : Fin n) < ⟨j, hj⟩ from hkj)] at hc
  have ht : (dG.a j)⁻¹ * ((dG.a k)⁻¹ * dG.a j * dG.a k) ∈ dG.S (j + 1) := by
    have := dG.central j (dG.a k)⁻¹ (dG.a j)⁻¹ (inv_mem (dG.a_mem j))
    rw [← inv_mem_iff]
    convert this using 1
    group
  have h1 : (dG.a k)⁻¹ * dG.a j * dG.a k =
      dG.a j ^ 1 * ((dG.a j)⁻¹ * ((dG.a k)⁻¹ * dG.a j * dG.a k)) := by
    rw [pow_one, mul_inv_cancel_left]
  have h2 : phi dG dH ((dG.a j)⁻¹ * ((dG.a k)⁻¹ * dG.a j * dG.a k)) =
      (dH.a j)⁻¹ * ((dH.a k)⁻¹ * dH.a j * dH.a k) :=
    (congrArg (nf dH) hc).trans (nf_coord dH _)
  rw [h1, phi_step dG dH hj (Fact.out : p.Prime).one_lt ht, h2, pow_one, mul_inv_cancel_left]

theorem hom_base : ∀ x ∈ dG.S n, ∀ x' ∈ dG.S n,
    phi dG dH (x * x') = phi dG dH x * phi dG dH x' := by
  intro x hx x' hx'
  rw [eq_one_of_mem_S_n dG hx, eq_one_of_mem_S_n dG hx', mul_one, phi_one, mul_one]

theorem hom_step (h : code dG = code dH) {k : ℕ} (hk : k < n)
    (ih : ∀ x ∈ dG.S (k + 1), ∀ x' ∈ dG.S (k + 1),
      phi dG dH (x * x') = phi dG dH x * phi dG dH x') :
    ∀ x ∈ dG.S k, ∀ x' ∈ dG.S k, phi dG dH (x * x') = phi dG dH x * phi dG dH x' := by
  have hpow : ∀ w ∈ dG.S (k + 1), ∀ e : ℕ, phi dG dH (w ^ e) = phi dG dH w ^ e := by
    intro w hw e
    induction e with
    | zero => simp [phi_one]
    | succ e ihe => rw [pow_succ, ih _ (pow_mem hw e) _ hw, ihe, pow_succ]
  have hsig : ∀ m, k + 1 ≤ m → m ≤ n → ∀ z ∈ dG.S m,
      phi dG dH ((dG.a k)⁻¹ * z * dG.a k) = (dH.a k)⁻¹ * phi dG dH z * dH.a k := by
    refine down_ind (P := fun m => ∀ z ∈ dG.S m,
      phi dG dH ((dG.a k)⁻¹ * z * dG.a k) = (dH.a k)⁻¹ * phi dG dH z * dH.a k) (k + 1) n ?_ ?_
    · intro z hz
      rw [eq_one_of_mem_S_n dG hz]
      simp [phi_one]
    · intro m hkm hmn ihm z hz
      obtain ⟨v, hv, y, hy, rfl⟩ := decomp dG hmn z hz
      have e1 : (dG.a k)⁻¹ * (dG.a m ^ v * y) * dG.a k =
          ((dG.a k)⁻¹ * dG.a m * dG.a k) ^ v * ((dG.a k)⁻¹ * y * dG.a k) := by
        rw [conj_pow']; group
      have hyk : y ∈ dG.S (k + 1) := S_le dG (by omega) hy
      have hamk : dG.a m ∈ dG.S (k + 1) := S_le dG hkm (dG.a_mem m)
      rw [e1, ih _ (pow_mem (conj_mem' dG _ hamk _) v) _ (conj_mem' dG _ hyk _),
        hpow _ (conj_mem' dG _ hamk _), phi_conj_gen dG dH h (by omega) hmn, ihm y hy,
        phi_step dG dH hmn hv hy, conj_pow']
      group
  have hsig1 := hsig (k + 1) le_rfl hk
  have hsigp : ∀ e : ℕ, ∀ z ∈ dG.S (k + 1),
      phi dG dH ((dG.a k ^ e)⁻¹ * z * dG.a k ^ e) = (dH.a k ^ e)⁻¹ * phi dG dH z * dH.a k ^ e := by
    intro e
    induction e with
    | zero => intro z hz; simp
    | succ e ihe =>
      intro z hz
      have : (dG.a k ^ (e + 1))⁻¹ * z * dG.a k ^ (e + 1) =
          (dG.a k)⁻¹ * ((dG.a k ^ e)⁻¹ * z * dG.a k ^ e) * dG.a k := by
        rw [pow_succ]; group
      rw [this, hsig1 _ (conj_mem' dG _ hz _), ihe z hz, pow_succ]
      group
  intro x hx x' hx'
  obtain ⟨v, hv, y, hy, rfl⟩ := decomp dG hk x hx
  obtain ⟨v', hv', y', hy', rfl⟩ := decomp dG hk x' hx'
  have hw : (dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y' ∈ dG.S (k + 1) :=
    mul_mem (conj_mem' dG _ hy _) hy'
  have hphiw : phi dG dH ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y') =
      (dH.a k ^ v')⁻¹ * phi dG dH y * dH.a k ^ v' * phi dG dH y' := by
    rw [ih _ (conj_mem' dG _ hy _) _ hy', hsigp v' y hy]
  have e1 : dG.a k ^ v * y * (dG.a k ^ v' * y') =
      dG.a k ^ (v + v') * ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y') := by
    rw [pow_add]; group
  have key : phi dG dH (dG.a k ^ (v + v') * ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y')) =
      dH.a k ^ (v + v') * phi dG dH ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y') := by
    by_cases hlt : v + v' < p
    · exact phi_step dG dH hk hlt hw
    · have e2 : dG.a k ^ (v + v') * ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y') =
          dG.a k ^ (v + v' - p) * (dG.a k ^ p * ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y')) := by
        rw [← mul_assoc (dG.a k ^ (v + v' - p)), ← pow_add, Nat.sub_add_cancel (by omega)]
      rw [e2, phi_step dG dH hk (by omega) (mul_mem (dG.pow_mem k) hw),
        ih _ (dG.pow_mem k) _ hw, phi_code_pow dG dH h hk, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (by omega)]
  rw [e1, key, hphiw, phi_step dG dH hk hv hy, phi_step dG dH hk hv' hy', pow_add]
  group

end RigidHelpers

/-- Pc data with equal codes come from isomorphic groups. -/
theorem rigid [Fact p.Prime] [Finite G] [Finite H] (dG : PCData p n G) (dH : PCData p n H)
    (h : code dG = code dH) : Nonempty (G ≃* H) := by
  have h0 := down_ind (P := fun k => ∀ x ∈ dG.S k, ∀ x' ∈ dG.S k,
      phi dG dH (x * x') = phi dG dH x * phi dG dH x') 0 n (hom_base dG dH)
    (fun _ _ hm ih => hom_step dG dH h hm ih) 0 le_rfl (Nat.zero_le n)
  have hmul : ∀ x y : G, phi dG dH (x * y) = phi dG dH x * phi dG dH y := fun x y =>
    h0 x (by rw [dG.S_zero]; exact Subgroup.mem_top x) y (by rw [dG.S_zero]; exact Subgroup.mem_top y)
  have hbij : Function.Bijective (phi dG dH) :=
    (nf_bijective dH).comp (Equiv.ofBijective _ (nf_bijective dG)).symm.bijective
  exact ⟨MulEquiv.ofBijective (⟨phi dG dH, hmul⟩ : G →ₙ* H) hbij⟩


/-! ## M4: counting -/

theorem choose_arith (n : ℕ) : 6 * (n.choose 2 + n.choose 3) + n = n ^ 3 := by
  have h2 : ∀ m : ℕ, 2 * m.choose 2 + m = m ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      nlinarith
  induction n with
  | zero => simp
  | succ m ih =>
    have := h2 m
    rw [Nat.choose_succ_succ m 2, Nat.choose_succ_succ m 1, Nat.choose_one_right]
    nlinarith

theorem code_mem_T [Fact p.Prime] [Finite G] (d : PCData p n G) : code d ∈ T p n := by
  have hnorm : ∀ k (g x : G), x ∈ d.S k → g * x * g⁻¹ ∈ d.S k := by
    intro k g x hx
    have h1 := d.central k g x hx
    have h2 := d.S_anti k h1
    have := (d.S k).mul_mem h2 hx
    simpa [mul_assoc] using this
  have hco : ∀ (x : G) (k : ℕ), k + 1 ≤ n → x ∈ d.S (k + 1) →
      ∀ t : Fin n, t.val ≤ k → coord d x t = 0 := by
    intro x k hk hx t ht
    have h := (mem_S_iff d hk (coord d x)).1 (by
      have : nf d (coord d x) = x := (Equiv.ofBijective _ (nf_bijective d)).apply_symm_apply x
      rw [this]; exact hx)
    exact h t (by omega)
  refine ⟨?_, ?_⟩
  · intro i t ht
    exact hco _ i (by omega) (d.pow_mem i) t (by omega)
  · intro i j t h
    show (if i < j then coord d ((d.a j)⁻¹ * ((d.a i)⁻¹ * d.a j * d.a i)) else 0) t = 0
    by_cases hij : i < j
    · rw [if_pos hij]
      have ht : t.val ≤ j.val := by
        rcases h with h | h
        · exact absurd hij h
        · exact h
      apply hco _ j (by omega) _ t ht
      have hz := d.central j (d.a i)⁻¹ (d.a j) (d.a_mem j)
      have hy := hnorm (j + 1) (d.a j)⁻¹ _ hz
      have : (d.a j)⁻¹ * ((d.a i)⁻¹ * d.a j * (d.a i)⁻¹⁻¹ * (d.a j)⁻¹) * (d.a j)⁻¹⁻¹
          = (d.a j)⁻¹ * ((d.a i)⁻¹ * d.a j * d.a i) := by group
      rw [this] at hy
      exact hy
    · rw [if_neg hij]; rfl

theorem sum_range_choose_two (m : ℕ) : ∑ i ∈ Finset.range m, i = m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ m 1, Nat.choose_one_right]; ring

theorem sum_range_choose_three (m : ℕ) : ∑ i ∈ Finset.range m, i.choose 2 = m.choose 3 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ m 2]; ring

theorem card_lt_fin (m : ℕ) (j : Fin m) : ∑ i : Fin m, (if i < j then 1 else 0 : ℕ) = j.val := by
  rw [Finset.sum_boole]
  have : (Finset.univ.filter (fun i : Fin m => i < j)) = Finset.Iio j := by
    ext x; simp
  simp [this]

theorem card_pairs (m : ℕ) :
    Fintype.card {x : Fin m × Fin m // x.1 < x.2} = m.choose 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
  simp only [card_lt_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) m, sum_range_choose_two]

theorem card_triples (m : ℕ) :
    Fintype.card {x : Fin m × Fin m × Fin m // x.1 < x.2.1 ∧ x.2.1 < x.2.2} = m.choose 3 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have key : ∀ t : Fin m, ∑ i : Fin m, ∑ j : Fin m,
      (if i < j ∧ j < t then 1 else 0 : ℕ) = t.val.choose 2 := by
    intro t
    rw [Finset.sum_comm]
    have : ∀ j : Fin m, ∑ i : Fin m, (if i < j ∧ j < t then 1 else 0 : ℕ)
        = if j < t then j.val else 0 := by
      intro j
      by_cases hj : j < t
      · simp only [hj, and_true, if_true]; exact card_lt_fin m j
      · simp [hj]
    simp only [this]
    simp only [Fin.lt_def]
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < t.val then j else 0) m]
    rw [← sum_range_choose_two, ← Finset.sum_filter]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by omega, h⟩
  simp only [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl (fun i _ => Finset.sum_comm)).trans (Finset.sum_comm.trans ?_)
  simp only [key]
  rw [Fin.sum_univ_eq_sum_range (fun i => i.choose 2) m, sum_range_choose_three]

theorem T_ncard [Fact p.Prime] : (T p n).ncard = p ^ (n.choose 2 + n.choose 3) := by
  let Φ : T p n → (({x : Fin n × Fin n // x.1 < x.2}) → Fin p) ×
      (({x : Fin n × Fin n × Fin n // x.1 < x.2.1 ∧ x.2.1 < x.2.2}) → Fin p) :=
    fun c => (fun a => c.1.1 a.1.1 a.1.2, fun b => c.1.2 b.1.1 b.1.2.1 b.1.2.2)
  have hΦ : Function.Bijective Φ := by
    constructor
    · intro c c' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      apply Subtype.ext
      apply Prod.ext
      · funext i t
        by_cases hit : i < t
        · exact congrFun h1 ⟨(i, t), hit⟩
        · rw [c.2.1 i t (by simpa [not_lt] using hit), c'.2.1 i t (by simpa [not_lt] using hit)]
      · funext i j t
        by_cases hb : i < j ∧ j < t
        · exact congrFun h2 ⟨(i, j, t), hb⟩
        · have : ¬ i < j ∨ t.val ≤ j.val := by
            by_cases hij : i < j
            · right; have := not_and.1 hb hij; simpa [not_lt] using this
            · left; exact hij
          rw [c.2.2 i j t this, c'.2.2 i j t this]
    · rintro ⟨f, g⟩
      refine ⟨⟨(fun i t => if h : i < t then f ⟨(i, t), h⟩ else 0,
        fun i j t => if h : i < j ∧ j < t then g ⟨(i, j, t), h⟩ else 0), ?_, ?_⟩, ?_⟩
      · intro i t ht
        have : ¬ i < t := by simpa [not_lt] using ht
        simp [this]
      · intro i j t h
        have : ¬ (i < j ∧ j < t) := by
          rintro ⟨h1, h2⟩
          rcases h with h | h
          · exact h h1
          · exact absurd h2 (by simpa [not_lt] using h)
        simp [this]
      · apply Prod.ext
        · funext ⟨⟨i, t⟩, h⟩; simp [Φ, h]
        · funext ⟨⟨i, j, t⟩, h⟩; simp [Φ, h]
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective Φ hΦ)]
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, card_pairs, card_triples, pow_add]

end OMA.PC

namespace OMA.PC

open CategoryTheory

/-- The number of groups of order `p^n` is at most the number of codes. -/
theorem g_le (p n : ℕ) [Fact p.Prime] :
    Erdos1160.g (p ^ n) ≤ p ^ (n.choose 2 + n.choose 3) := by
  classical
  rw [← T_ncard (p := p) (n := n)]
  unfold Erdos1160.g
  let f : Quotient (isIsomorphicSetoid FiniteGrp.{0}) → Code p n := fun c =>
    if h : Nat.card c.out = p ^ n then code (exists_pcData h).some else 0
  -- an isomorphism in `FiniteGrp` gives equal cardinalities
  have card_eq : ∀ {X Y : FiniteGrp.{0}}, Nonempty (X ≅ Y) → Nat.card X = Nat.card Y := by
    rintro X Y ⟨e⟩
    exact Nat.card_congr ((forget FiniteGrp).mapIso e).toEquiv
  have out_card : ∀ G : FiniteGrp.{0}, Nat.card G = p ^ n →
      Nat.card (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G).out = p ^ n := by
    intro G hG
    rw [← hG]
    exact card_eq (Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G)
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_
  · rintro _ ⟨G, hG, rfl⟩
    simp only [f, dif_pos (out_card G hG)]
    exact code_mem_T _
  · rintro _ ⟨G₁, hG₁, rfl⟩ _ ⟨G₂, hG₂, rfl⟩ hf
    simp only [f, dif_pos (out_card G₁ hG₁), dif_pos (out_card G₂ hG₂)] at hf
    obtain ⟨e⟩ := rigid _ _ hf
    rw [← Quotient.out_eq (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G₁),
      ← Quotient.out_eq (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G₂)]
    exact Quotient.sound ⟨InducedCategory.isoMk (MulEquiv.toGrpIso e)⟩

end OMA.PC

theorem OMA.PC.g_pow_six_le (p a : ℕ) (hp : p.Prime) :
    Erdos1160.g (p ^ a) ^ 6 * p ^ a ≤ p ^ (a ^ 3) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h := OMA.PC.g_le p a
  calc Erdos1160.g (p ^ a) ^ 6 * p ^ a
      ≤ (p ^ (a.choose 2 + a.choose 3)) ^ 6 * p ^ a :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 6)
    _ = p ^ (a ^ 3) := by
        rw [← pow_mul, ← pow_add, mul_comm, OMA.PC.choose_arith]


-- Step Erdos1160.erdos_1160.variants.sum.R3.H1.R1.H2.R1.H2 (H2 of reduction ...R3.H1.R1.H2.R1)
-- Credit: @FarzanAhmedHossain
-- Sims-lite: log_p g(p^m) <= (2/25) m^3 + O(m^2), hence g(3^a)^12 <= 3^(a^3 + 84 (a+1)^2).

-- ===== NF =====
/-! Normal forms for lists of group elements (from the accepted proof of R3.H1.R1.H2.R1.H1). -/

namespace OMA.SimsLite

universe u v

section NF

variable {G : Type u} [Group G] {H : Type v} [Group H]

/-- The subgroup generated by the entries of a list. -/
def cl (l : List G) : Subgroup G := Subgroup.closure {x | x ∈ l}

lemma cl_def (l : List G) : cl l = Subgroup.closure {x | x ∈ l} := rfl

lemma mem_cl_of_mem {l : List G} {x : G} (h : x ∈ l) : x ∈ cl l := Subgroup.subset_closure h

/-- A normal-form product `l[n-1]^(e (n-1)) * ... * l[0]^(e 0)`. -/
def nf : List G → (ℕ → ℕ) → G
  | [], _ => 1
  | b :: l, e => nf l (fun k => e (k + 1)) * b ^ (e 0)

@[simp] lemma nf_nil (e : ℕ → ℕ) : nf ([] : List G) e = 1 := rfl

@[simp] lemma nf_cons (b : G) (l : List G) (e : ℕ → ℕ) :
    nf (b :: l) e = nf l (fun k => e (k + 1)) * b ^ (e 0) := rfl

lemma nf_map (f : G →* H) : ∀ (l : List G) (e : ℕ → ℕ), f (nf l e) = nf (l.map f) e
  | [], e => by simp
  | b :: l, e => by simp [nf_map f l]

lemma nf_mem : ∀ (l : List G) (e : ℕ → ℕ), nf l e ∈ cl l
  | [], e => by simp [cl]
  | b :: l, e => by
    rw [nf_cons]
    refine mul_mem ?_ (pow_mem (mem_cl_of_mem (by simp)) _)
    exact Subgroup.closure_mono (fun x hx => by simp_all) (nf_mem l _)

lemma nf_congr : ∀ (l : List G) (e e' : ℕ → ℕ), (∀ k < l.length, e k = e' k) →
    nf l e = nf l e'
  | [], e, e', _ => rfl
  | b :: l, e, e', h => by
    rw [nf_cons, nf_cons, nf_congr l _ (fun k => e' (k + 1))
      (fun k hk => h (k + 1) (by simp; omega)), h 0 (by simp)]

lemma cl_drop_mono (l : List G) {a b : ℕ} (h : a ≤ b) : cl (l.drop b) ≤ cl (l.drop a) :=
  Subgroup.closure_mono fun _ hx => (List.drop_sublist_drop_left l h).subset hx

lemma getElem_mem_drop (l : List G) {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) :
    l[j] ∈ l.drop i := by
  rw [List.mem_iff_getElem]
  refine ⟨j - i, by simp; omega, ?_⟩
  simp only [List.getElem_drop]
  congr 1
  omega

/-- Normal forms exist: under the power and normality hypotheses every element of the closure is
a normal-form product with exponents below `p`. -/
theorem nf_surj (p : ℕ) (hp : 0 < p) : ∀ (X : List G),
    (∀ i (hi : i < X.length), X[i] ^ p ∈ cl (X.drop (i + 1))) →
    (∀ i j (hij : i < j) (hj : j < X.length), X[i] * X[j] * X[i]⁻¹ ∈ cl (X.drop (i + 1))) →
    ∀ x ∈ cl X, ∃ e : ℕ → ℕ, (∀ k, e k < p) ∧ x = nf X e
  | [], _, _, x, hx => by
    refine ⟨fun _ => 0, fun _ => hp, ?_⟩
    have : x = 1 := by simpa [cl] using hx
    simp [this]
  | b :: Y, hpow, hnorm, x, hx => by
    have hpowY : ∀ i (hi : i < Y.length), Y[i] ^ p ∈ cl (Y.drop (i + 1)) := fun i hi =>
      hpow (i + 1) (by simp; omega)
    have hnormY : ∀ i j (hij : i < j) (hj : j < Y.length),
        Y[i] * Y[j] * Y[i]⁻¹ ∈ cl (Y.drop (i + 1)) := fun i j hij hj =>
      hnorm (i + 1) (j + 1) (by omega) (by simp; omega)
    have hbp : b ^ p ∈ cl Y := hpow 0 (by simp)
    have hconj : ∀ y ∈ cl Y, b * y * b⁻¹ ∈ cl Y := by
      intro y hy
      have hle : cl Y ≤ (cl Y).comap (MulAut.conj b).toMonoidHom := by
        rw [cl_def Y, Subgroup.closure_le]
        intro z hz
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
        exact hnorm 0 (j + 1) (by omega) (by simp; omega)
      simpa using hle hy
    have hconjm : ∀ m : ℕ, ∀ y ∈ cl Y, b ^ m * y * (b ^ m)⁻¹ ∈ cl Y := by
      intro m
      induction m with
      | zero => intro y hy; simpa using hy
      | succ m ih =>
        intro y hy
        have := hconj _ (ih y hy)
        convert this using 1
        group
    have key : ∀ z ∈ cl (b :: Y), ∃ y ∈ cl Y, ∃ k : ℕ, z = y * b ^ k := by
      intro z hz
      rw [cl_def] at hz
      induction hz using Subgroup.closure_induction_left with
      | one => exact ⟨1, one_mem _, 0, by simp⟩
      | mul_left g hg z hz ih =>
        obtain ⟨y, hy, k, rfl⟩ := ih
        simp only [Set.mem_ofPred_eq, List.mem_cons] at hg
        rcases hg with rfl | hg
        · exact ⟨g * y * g⁻¹, hconj y hy, k + 1, by group⟩
        · exact ⟨g * y, mul_mem (mem_cl_of_mem hg) hy, k, by group⟩
      | inv_mul_cancel g hg z hz ih =>
        obtain ⟨y, hy, k, rfl⟩ := ih
        simp only [Set.mem_ofPred_eq, List.mem_cons] at hg
        rcases hg with rfl | hg
        · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
          refine ⟨g ^ q * ((g ^ (q + 1))⁻¹ * y) * (g ^ q)⁻¹,
            hconjm q _ (mul_mem (inv_mem hbp) hy), q + k, ?_⟩
          group
        · exact ⟨g⁻¹ * y, mul_mem (inv_mem (mem_cl_of_mem hg)) hy, k, by group⟩
    obtain ⟨y, hy, k, rfl⟩ := key x hx
    have hy' : y * (b ^ p) ^ (k / p) ∈ cl Y := mul_mem hy (pow_mem hbp _)
    obtain ⟨e', he'p, he'⟩ := nf_surj p hp Y hpowY hnormY _ hy'
    refine ⟨fun i => Nat.casesOn i (k % p) e', ?_, ?_⟩
    · intro i
      cases i with
      | zero => exact Nat.mod_lt _ hp
      | succ i => exact he'p i
    · show y * b ^ k = nf Y e' * b ^ (k % p)
      rw [← he', mul_assoc, ← pow_mul, ← pow_add, Nat.div_add_mod]

end NF

section Suffix

variable {G : Type u} [Group G]

lemma suffix_hyps (p : ℕ) (l : List G)
    (h2 : ∀ i (hi : i < l.length), l[i] ^ p ∈ cl (l.drop (i + 1)))
    (h3 : ∀ (g : G) j (hj : j < l.length), g * l[j] * g⁻¹ * l[j]⁻¹ ∈ cl (l.drop (j + 1)))
    (m : ℕ) :
    (∀ i (hi : i < (l.drop m).length), (l.drop m)[i] ^ p ∈ cl ((l.drop m).drop (i + 1))) ∧
    (∀ i j (hij : i < j) (hj : j < (l.drop m).length),
      (l.drop m)[i] * (l.drop m)[j] * ((l.drop m)[i])⁻¹ ∈ cl ((l.drop m).drop (i + 1))) := by
  have hdd : ∀ i, (l.drop m).drop (i + 1) = l.drop (m + i + 1) := by
    intro i
    rw [List.drop_drop]
    congr 1
  constructor
  · intro i hi
    have hi' : m + i < l.length := by simp at hi; omega
    rw [hdd, List.getElem_drop]
    exact h2 (m + i) hi'
  · intro i j hij hj
    have hj' : m + j < l.length := by simp at hj; omega
    rw [hdd, List.getElem_drop, List.getElem_drop]
    have h := h3 (l[m + i]'(by omega)) (m + j) hj'
    have e : l[m + i] * l[m + j] * (l[m + i])⁻¹ =
        (l[m + i] * l[m + j] * (l[m + i])⁻¹ * (l[m + j])⁻¹) * l[m + j] := by group
    rw [e]
    exact mul_mem (cl_drop_mono l (by omega) h)
      (mem_cl_of_mem (getElem_mem_drop l (by omega) hj'))

lemma cl_append_comap {Q : Type v} [Group Q] (f : G →* Q) (z : G) (hker : f.ker = Subgroup.zpowers z)
    (A : List G) : cl (A ++ [z]) = (cl (A.map f)).comap f := by
  have e1 : {x | x ∈ A ++ [z]} = {x | x ∈ A} ∪ {z} := by
    ext x
    simp [or_comm]
  have e2 : {x | x ∈ A.map f} = f '' {x | x ∈ A} := by
    ext x
    simp
  rw [cl_def, cl_def, e1, e2, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, ← MonoidHom.map_closure,
    Subgroup.comap_map_eq, hker]

end Suffix

end OMA.SimsLite


-- ===== Comm =====
/-! Commutator calculus for the Sims-lite bound (C1 to C5 of the blueprint).
Convention: Mathlib's `⁅x, y⁆ = x * y * x⁻¹ * y⁻¹`; `lcs D n` is the lower central series with
`lcs D 0 = ⊤`, so `lcs D n` is `γ_{n+1}`. -/

namespace OMA.SimsLite

open scoped commutatorElement

universe u

section Comm

variable {D : Type u} [Group D]

/-- The lower central series, 0-indexed. -/
abbrev lcs (D : Type u) [Group D] (n : ℕ) : Subgroup D := (⊤ : Subgroup D).lowerCentralSeries n

lemma lcs_zero : lcs D 0 = ⊤ := rfl

lemma lcs_succ (n : ℕ) : lcs D (n + 1) = ⁅lcs D n, ⊤⁆ := rfl

lemma lcs_succ' (n : ℕ) : lcs D (n + 1) = ⁅(⊤ : Subgroup D), lcs D n⁆ := by
  rw [lcs_succ, Subgroup.commutator_comm]

lemma lcs_antitone {a b : ℕ} (h : a ≤ b) : lcs D b ≤ lcs D a :=
  Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup D) h

lemma commElem_mem_lcs_succ {n : ℕ} {x : D} (hx : x ∈ lcs D n) (g : D) :
    ⁅x, g⁆ ∈ lcs D (n + 1) := by
  rw [lcs_succ]
  exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top g)

lemma commElem_mem_lcs_succ' {n : ℕ} (g : D) {x : D} (hx : x ∈ lcs D n) :
    ⁅g, x⁆ ∈ lcs D (n + 1) := by
  rw [lcs_succ']
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) hx

/-- C1: for normal `N`, the elements `g` with `⁅x, g⁆ ∈ N` form a subgroup. -/
def zn (N : Subgroup D) [N.Normal] (x : D) : Subgroup D where
  carrier := {g | ⁅x, g⁆ ∈ N}
  one_mem' := by
    show ⁅x, (1 : D)⁆ ∈ N
    rw [commutatorElement_one_right]
    exact N.one_mem
  mul_mem' := by
    intro g h hg hh
    show ⁅x, g * h⁆ ∈ N
    have e : ⁅x, g * h⁆ = ⁅x, g⁆ * (g * ⁅x, h⁆ * g⁻¹) := by
      simp only [commutatorElement_def]
      group
    rw [e]
    exact N.mul_mem hg (‹N.Normal›.conj_mem _ hh g)
  inv_mem' := by
    intro g hg
    show ⁅x, g⁻¹⁆ ∈ N
    have e : ⁅x, g⁻¹⁆ = g⁻¹ * ⁅x, g⁆⁻¹ * g⁻¹⁻¹ := by
      simp only [commutatorElement_def]
      group
    rw [e]
    exact ‹N.Normal›.conj_mem _ (N.inv_mem hg) g⁻¹

lemma mem_zn {N : Subgroup D} [N.Normal] {x g : D} : g ∈ zn N x ↔ ⁅x, g⁆ ∈ N := Iff.rfl

lemma commElem_mem_symm {N : Subgroup D} {x g : D} (h : ⁅x, g⁆ ∈ N) : ⁅g, x⁆ ∈ N := by
  rw [← commutatorElement_inv]
  exact N.inv_mem h

/-- C1': commutators of generators control the commutator of the generated subgroups. -/
lemma commutator_closure_le {N : Subgroup D} [N.Normal] {A B : Set D}
    (h : ∀ a ∈ A, ∀ b ∈ B, ⁅a, b⁆ ∈ N) :
    ⁅Subgroup.closure A, Subgroup.closure B⁆ ≤ N := by
  have hB : ∀ a ∈ A, Subgroup.closure B ≤ zn N a := fun a ha =>
    (Subgroup.closure_le (zn N a)).mpr fun b hb => h a ha b hb
  rw [Subgroup.commutator_le]
  intro x hx y hy
  have hA : Subgroup.closure A ≤ zn N y :=
    (Subgroup.closure_le (zn N y)).mpr fun a ha => commElem_mem_symm (hB a ha hy)
  exact commElem_mem_symm (hA hx)

/-- Elementwise form of C1'. -/
lemma commElem_mem_of_closure {N : Subgroup D} [N.Normal] {A B : Set D}
    (h : ∀ a ∈ A, ∀ b ∈ B, ⁅a, b⁆ ∈ N) {x y : D}
    (hx : x ∈ Subgroup.closure A) (hy : y ∈ Subgroup.closure B) : ⁅x, y⁆ ∈ N :=
  commutator_closure_le h (Subgroup.commutator_mem_commutator hx hy)

/-- C2: a subgroup sandwiched between consecutive terms of the lower central series is normal. -/
lemma normal_of_sandwich {K : Subgroup D} {n : ℕ} (h1 : lcs D (n + 1) ≤ K) (h2 : K ≤ lcs D n) :
    K.Normal := by
  constructor
  intro k hk g
  have e : g * k * g⁻¹ = ⁅g, k⁆ * k := by
    simp only [commutatorElement_def]
    group
  rw [e]
  exact K.mul_mem (h1 (commElem_mem_lcs_succ' g (h2 hk))) hk

/-- C2: a subgroup containing the commutator subgroup is normal. -/
lemma normal_of_lcs_one_le {K : Subgroup D} (h1 : lcs D 1 ≤ K) : K.Normal :=
  normal_of_sandwich (n := 0) h1 le_top

/-- C3: the three subgroup lemma modulo a normal subgroup. -/
lemma three_subgroup_mod (N : Subgroup D) [N.Normal] {A B C : Subgroup D}
    (h1 : ⁅⁅B, C⁆, A⁆ ≤ N) (h2 : ⁅⁅C, A⁆, B⁆ ≤ N) : ⁅⁅A, B⁆, C⁆ ≤ N := by
  have key : ∀ X Y Z : Subgroup D, ⁅⁅X, Y⁆, Z⁆ ≤ N ↔
      ⁅⁅X.map (QuotientGroup.mk' N), Y.map (QuotientGroup.mk' N)⁆,
        Z.map (QuotientGroup.mk' N)⁆ = ⊥ := by
    intro X Y Z
    rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']
  rw [key] at h1 h2 ⊢
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2

/-- C4: `⁅γ_{a+1}, γ_{b+1}⁆ ≤ γ_{a+b+2}`. -/
lemma lcs_comm_le : ∀ (b a : ℕ), ⁅lcs D a, lcs D b⁆ ≤ lcs D (a + b + 1)
  | 0, a => by rw [lcs_zero, ← lcs_succ]
  | b + 1, a => by
    rw [lcs_succ b, Subgroup.commutator_comm]
    have h1 : ⁅⁅(⊤ : Subgroup D), lcs D a⁆, lcs D b⁆ ≤ lcs D (a + (b + 1) + 1) := by
      rw [← lcs_succ']
      have := lcs_comm_le b (a + 1)
      rwa [show a + 1 + b + 1 = a + (b + 1) + 1 by omega] at this
    have h2 : ⁅⁅lcs D a, lcs D b⁆, (⊤ : Subgroup D)⁆ ≤ lcs D (a + (b + 1) + 1) := by
      rw [show a + (b + 1) + 1 = a + b + 1 + 1 by omega, lcs_succ]
      exact Subgroup.commutator_mono (lcs_comm_le b a) le_rfl
    exact three_subgroup_mod _ h1 h2

lemma commElem_mem_lcs_add {a b : ℕ} {x y : D} (hx : x ∈ lcs D a) (hy : y ∈ lcs D b) :
    ⁅x, y⁆ ∈ lcs D (a + b + 1) :=
  lcs_comm_le b a (Subgroup.commutator_mem_commutator hx hy)

/-- C5 (I1). -/
lemma commElem_mul_right (x y z : D) : ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅y, ⁅x, z⁆⁆ * ⁅x, z⁆ := by
  simp only [commutatorElement_def]
  group

/-- C5 (I2). -/
lemma commElem_mul_left (x y z : D) : ⁅y * z, x⁆ = ⁅y, ⁅z, x⁆⁆ * ⁅z, x⁆ * ⁅y, x⁆ := by
  simp only [commutatorElement_def]
  group

/-- C5 consequence: modulo a subgroup `W ≥ γ_3`, `⁅x, y z⁆ ∈ W ↔ ⁅x, z⁆ ∈ W` when `⁅x, y⁆ ∈ W`. -/
lemma comm_mul_right_mem_iff {W : Subgroup D} (hW : lcs D 2 ≤ W) {x y z : D} (hxy : ⁅x, y⁆ ∈ W) :
    ⁅x, y * z⁆ ∈ W ↔ ⁅x, z⁆ ∈ W := by
  have h3 : ⁅y, ⁅x, z⁆⁆ ∈ W :=
    hW (commElem_mem_lcs_succ' y (commElem_mem_lcs_succ' (n := 0) x (Subgroup.mem_top z)))
  rw [commElem_mul_right, mul_assoc, Subgroup.mul_mem_cancel_left W hxy,
    Subgroup.mul_mem_cancel_left W h3]

/-- C5 consequence: modulo `W ≥ γ_3`, `⁅x, y z⁆ ∈ W ↔ ⁅x, y⁆ ∈ W` when `⁅x, z⁆ ∈ W`. -/
lemma comm_mul_right_mem_iff' {W : Subgroup D} (hW : lcs D 2 ≤ W) {x y z : D} (hxz : ⁅x, z⁆ ∈ W) :
    ⁅x, y * z⁆ ∈ W ↔ ⁅x, y⁆ ∈ W := by
  have h3 : ⁅y, ⁅x, z⁆⁆ ∈ W :=
    hW (commElem_mem_lcs_succ' y (commElem_mem_lcs_succ' (n := 0) x (Subgroup.mem_top z)))
  rw [commElem_mul_right, Subgroup.mul_mem_cancel_right W hxz,
    Subgroup.mul_mem_cancel_right W h3]

/-- C5 consequence: modulo `W ≥ γ_3`, `⁅y z, x⁆ ∈ W ↔ ⁅z, x⁆ ∈ W` when `⁅y, x⁆ ∈ W`. -/
lemma comm_mul_left_mem_iff {W : Subgroup D} (hW : lcs D 2 ≤ W) {x y z : D} (hyx : ⁅y, x⁆ ∈ W) :
    ⁅y * z, x⁆ ∈ W ↔ ⁅z, x⁆ ∈ W := by
  have h3 : ⁅y, ⁅z, x⁆⁆ ∈ W :=
    hW (commElem_mem_lcs_succ' y (commElem_mem_lcs_succ' (n := 0) z (Subgroup.mem_top x)))
  rw [commElem_mul_left, Subgroup.mul_mem_cancel_right W hyx,
    Subgroup.mul_mem_cancel_left W h3]

end Comm

end OMA.SimsLite


-- ===== Code =====
/-! The interface of the Sims-lite count: shapes, validity, index sets, codes, and what it means
for a generating tuple `X : Fin m → G` to realise a code.

Levels are 0-based: a position of level `ℓ` lies in `lcs G ℓ` (`γ_{ℓ+1}`).
* `df i = none`: `X i` is free (level 0);
* `df i = some none`: `X i = X (i-1) ^ p` (same level as `i-1`);
* `df i = some (some (a, b))`: `X i = ⁅X a, X b⁆` with `b` a core position and level `lv a + 1`.
Core positions carry a core index `cidx`; level-1 positions carry a step `st`.
Recorded relations: all `p`-th powers; commutators of level-0 pairs; commutators of a level-1
position `i` with core positions of core index `≤ st i`; commutators of a position of level `≥ 2`
with every core position. -/

namespace OMA.SimsLite

open scoped commutatorElement

universe u

section Code

/-- A shape on `m` positions: level, definition, core index, step. -/
abbrev Shape (m : ℕ) : Type :=
  (Fin m → Fin (m + 1)) × (Fin m → Option (Option (Fin m × Fin m))) ×
    (Fin m → Option (Fin m)) × (Fin m → Fin m)

variable {m : ℕ}

/-- Level (0-based weight). -/
def Shape.lv (s : Shape m) (i : Fin m) : ℕ := s.1 i

/-- Definition of a position. -/
def Shape.df (s : Shape m) (i : Fin m) : Option (Option (Fin m × Fin m)) := s.2.1 i

/-- Core index (`none` off the core). -/
def Shape.cidx (s : Shape m) (i : Fin m) : Option (Fin m) := s.2.2.1 i

/-- Step of a level-1 position. -/
def Shape.st (s : Shape m) (i : Fin m) : ℕ := s.2.2.2 i

/-- Number of core positions. -/
noncomputable def Shape.ncore (s : Shape m) : ℕ := Nat.card {i : Fin m // (s.cidx i).isSome}

/-- Number of positions of level `< w`; by monotonicity the positions of level `≥ w` are the
suffix starting here. -/
noncomputable def Shape.start (s : Shape m) (w : ℕ) : ℕ := Nat.card {i : Fin m // s.lv i < w}

/-- Validity conditions V1 to V6. -/
structure Shape.Valid (s : Shape m) : Prop where
  mono : ∀ i j : Fin m, i ≤ j → s.lv i ≤ s.lv j
  free : ∀ i, s.df i = none → s.lv i = 0
  pow : ∀ i, s.df i = some none → ∃ h : 0 < i.val,
    s.lv ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ = s.lv i ∧ (s.lv i = 1 → s.st i = s.st ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)
  comm : ∀ i a b, s.df i = some (some (a, b)) →
    a < i ∧ b < i ∧ (s.cidx b).isSome ∧ s.lv i = s.lv a + 1 ∧
      (s.lv i = 1 → ∃ ka kb : Fin m, s.cidx a = some ka ∧ s.cidx b = some kb ∧ ka < kb ∧
        kb.val = s.st i)
  core : ∀ i (k : Fin m), s.cidx i = some k → s.df i = none ∧ k.val < s.ncore
  core_inj : ∀ i j (k : Fin m), s.cidx i = some k → s.cidx j = some k → i = j
  steps : ∀ β, 1 ≤ β → β < s.ncore → ∃ i, s.lv i = 1 ∧ s.st i = β
  st_range : ∀ i, s.lv i = 1 → 1 ≤ s.st i ∧ s.st i < s.ncore

/-- Index predicate. Kind `0`: power relations; `1`: level-0 pairs; `2`: level 1 against core;
`3`: level `≥ 2` against core. The last coordinate is the column (position of the exponent). -/
def Shape.IdxP (s : Shape m) : Fin 4 × Fin m × Fin m × Fin m → Prop
  | (κ, i, k, j) =>
    (κ.val = 0 ∧ k = i ∧ i < j) ∨
    (κ.val = 1 ∧ s.lv i = 0 ∧ s.lv k = 0 ∧ i < k ∧ 1 ≤ s.lv j) ∨
    (κ.val = 2 ∧ s.lv i = 1 ∧ (∃ c : Fin m, s.cidx k = some c ∧ c.val ≤ s.st i) ∧ 2 ≤ s.lv j) ∨
    (κ.val = 3 ∧ 2 ≤ s.lv i ∧ (s.cidx k).isSome ∧ s.lv i + 1 ≤ s.lv j)

/-- The index set of a shape. -/
def Shape.Idx (s : Shape m) : Type := {q : Fin 4 × Fin m × Fin m × Fin m // s.IdxP q}

instance (s : Shape m) : Finite s.Idx := Subtype.finite

/-- Codes: a valid shape and an exponent below `p` for every index. -/
def Code (p m : ℕ) : Type := Σ s : {s : Shape m // s.Valid}, (s.1.Idx → Fin p)

instance (p m : ℕ) : Finite (Code p m) := by
  unfold Code
  infer_instance

open Classical in
/-- Exponent of column `j` in the relation of kind `κ` for the pair `(i, k)`; `0` off the index set. -/
noncomputable def Code.ex {p m : ℕ} (c : Code p m) (κ : Fin 4) (i k : Fin m) (j : ℕ) : ℕ :=
  if h : ∃ hj : j < m, c.1.1.IdxP (κ, i, k, ⟨j, hj⟩) then
    (c.2 ⟨(κ, i, k, ⟨j, h.1⟩), h.2⟩ : ℕ)
  else 0

/-- `(G, X)` realises the code `c`. -/
def Realizes {p m : ℕ} {G : Type u} [Group G] (X : Fin m → G) (c : Code p m) : Prop :=
  Nat.card G = p ^ m ∧
  Subgroup.closure (Set.range X) = ⊤ ∧
  (∀ i, c.1.1.df i = some none → ∀ h : 0 < i.val, X i = X ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ ^ p) ∧
  (∀ i a b, c.1.1.df i = some (some (a, b)) → X i = ⁅X a, X b⁆) ∧
  (∀ i, X i ^ p = nf ((List.ofFn X).drop (i.val + 1)) (fun j => c.ex 0 i i (i.val + 1 + j))) ∧
  (∀ i k, c.1.1.lv i = 0 → c.1.1.lv k = 0 → i < k →
    ⁅X i, X k⁆ = nf ((List.ofFn X).drop (c.1.1.start 1)) (fun j => c.ex 1 i k (c.1.1.start 1 + j))) ∧
  (∀ i k (κ : Fin m), c.1.1.lv i = 1 → c.1.1.cidx k = some κ → κ.val ≤ c.1.1.st i →
    ⁅X i, X k⁆ = nf ((List.ofFn X).drop (c.1.1.start 2)) (fun j => c.ex 2 i k (c.1.1.start 2 + j))) ∧
  (∀ i k, 2 ≤ c.1.1.lv i → (c.1.1.cidx k).isSome →
    ⁅X i, X k⁆ = nf ((List.ofFn X).drop (c.1.1.start (c.1.1.lv i + 1)))
      (fun j => c.ex 3 i k (c.1.1.start (c.1.1.lv i + 1) + j)))

end Code

end OMA.SimsLite


-- ===== Lie =====
/-! Theorem L and Corollary L' of the Sims-lite blueprint (sections 1 and 2), with 0-based
levels: `lieM E l = closure (E l) ⊔ lcs D (l + 1)` is the blueprint's `M_{l+1}`. -/

namespace OMA.SimsLite

open scoped commutatorElement

universe u

section Lie

variable {D : Type u} [Group D]

/-- The level-`l` target subgroup `closure (E l) ⊔ lcs D (l + 1)`. -/
abbrev lieM (E : ℕ → Set D) (l : ℕ) : Subgroup D := Subgroup.closure (E l) ⊔ lcs D (l + 1)

lemma lieM_sup_right {E : ℕ → Set D} {l : ℕ} {x : D} (h : x ∈ lcs D (l + 1)) :
    x ∈ lieM E l :=
  Subgroup.mem_sup_right h

lemma lieM_le {E : ℕ → Set D} (hcl : ∀ w, 1 ≤ w → Subgroup.closure (E w) ≤ lcs D w)
    {l : ℕ} (hl : 1 ≤ l) : lieM E l ≤ lcs D l :=
  sup_le (hcl l hl) (lcs_antitone (Nat.le_succ l))

lemma lieM_normal {E : ℕ → Set D} (hcl : ∀ w, 1 ≤ w → Subgroup.closure (E w) ≤ lcs D w)
    {l : ℕ} (hl : 1 ≤ l) : (lieM E l).Normal :=
  normal_of_sandwich (n := l) le_sup_right (lieM_le hcl hl)

/-- Reduction of `⁅x, g⁆ ∈ N` (for `x` in a join) to generators. -/
lemma lie_sup_comm {N : Subgroup D} [N.Normal] {S : Set D} {L : Subgroup D} {g : D}
    (hS : ∀ x ∈ S, ⁅x, g⁆ ∈ N) (hL : ∀ x ∈ L, ⁅x, g⁆ ∈ N) :
    ∀ x ∈ Subgroup.closure S ⊔ L, ⁅x, g⁆ ∈ N := by
  have hle : Subgroup.closure S ⊔ L ≤ zn N g :=
    sup_le ((Subgroup.closure_le (zn N g)).mpr fun y hy => mem_zn.mpr (commElem_mem_symm (hS y hy)))
      fun y hy => mem_zn.mpr (commElem_mem_symm (hL y hy))
  intro x hx
  exact commElem_mem_symm (mem_zn.mp (hle hx))

/-- Reduction of `⁅x, g⁆ ∈ N` (for `g` in a join) to generators. -/
lemma lie_sup_comm_right {N : Subgroup D} [N.Normal] {S : Set D} {L : Subgroup D} {x : D}
    (hS : ∀ g ∈ S, ⁅x, g⁆ ∈ N) (hL : ∀ g ∈ L, ⁅x, g⁆ ∈ N) :
    ∀ g ∈ Subgroup.closure S ⊔ L, ⁅x, g⁆ ∈ N := fun g hg =>
  commElem_mem_symm (lie_sup_comm (N := N) (S := S) (L := L) (g := x)
    (fun y hy => commElem_mem_symm (hS y hy)) (fun y hy => commElem_mem_symm (hL y hy)) g hg)

/-- Commutators of a subgroup with a generated subgroup. -/
lemma lie_comm_le_closure {N : Subgroup D} [N.Normal] {K : Subgroup D} {S : Set D}
    (h : ∀ x ∈ K, ∀ s ∈ S, ⁅x, s⁆ ∈ N) : ⁅K, Subgroup.closure S⁆ ≤ N := by
  have h' := commutator_closure_le (N := N) (A := (K : Set D)) (B := S)
    (fun x hx s hs => h x (SetLike.mem_coe.mp hx) s hs)
  rwa [Subgroup.closure_eq] at h'

/-- The three subgroup lemma for cyclic subgroups, elementwise. -/
lemma lie_three (N K K' : Subgroup D) [N.Normal] [K.Normal] [K'.Normal] {a b c : D}
    (hbc : ⁅b, c⁆ ∈ K) (hKa : ∀ z ∈ K, ⁅z, a⁆ ∈ N) (hca : ⁅c, a⁆ ∈ K')
    (hK'b : ∀ z ∈ K', ⁅z, b⁆ ∈ N) : ⁅⁅a, b⁆, c⁆ ∈ N := by
  have hBC : ⁅Subgroup.closure ({b} : Set D), Subgroup.closure ({c} : Set D)⁆ ≤ K :=
    commutator_closure_le fun x hx y hy => by
      rw [Set.mem_singleton_iff] at hx hy
      rw [hx, hy]
      exact hbc
  have hCA : ⁅Subgroup.closure ({c} : Set D), Subgroup.closure ({a} : Set D)⁆ ≤ K' :=
    commutator_closure_le fun x hx y hy => by
      rw [Set.mem_singleton_iff] at hx hy
      rw [hx, hy]
      exact hca
  have h1 : ⁅⁅Subgroup.closure ({b} : Set D), Subgroup.closure ({c} : Set D)⁆,
      Subgroup.closure ({a} : Set D)⁆ ≤ N :=
    (Subgroup.commutator_mono hBC le_rfl).trans (lie_comm_le_closure fun z hz s hs => by
      rw [Set.mem_singleton_iff] at hs
      rw [hs]
      exact hKa z hz)
  have h2 : ⁅⁅Subgroup.closure ({c} : Set D), Subgroup.closure ({a} : Set D)⁆,
      Subgroup.closure ({b} : Set D)⁆ ≤ N :=
    (Subgroup.commutator_mono hCA le_rfl).trans (lie_comm_le_closure fun z hz s hs => by
      rw [Set.mem_singleton_iff] at hs
      rw [hs]
      exact hK'b z hz)
  have h3 := three_subgroup_mod N h1 h2
  exact h3 (Subgroup.commutator_mem_commutator
    (Subgroup.commutator_mem_commutator (Subgroup.subset_closure (Set.mem_singleton a))
      (Subgroup.subset_closure (Set.mem_singleton b)))
    (Subgroup.subset_closure (Set.mem_singleton c)))

/-- The level-`w` generators lie in `lcs D w`. -/
theorem closure_E_le (t : ℕ) (u : ℕ → D) (P : Set (ℕ × ℕ)) (E : ℕ → Set D)
    (hE1 : E 1 = (fun ab : ℕ × ℕ => ⁅u ab.1, u ab.2⁆) '' P)
    (hL2 : ∀ w, 1 ≤ w → ∀ x ∈ E (w + 1), ∃ y ∈ Subgroup.closure (E w), ∃ b < t, x = ⁅y, u b⁆) :
    ∀ w, 1 ≤ w → Subgroup.closure (E w) ≤ lcs D w := by
  intro w hw
  induction w, hw using Nat.le_induction with
  | base =>
    refine (Subgroup.closure_le (lcs D 1)).mpr ?_
    intro x hx
    rw [hE1] at hx
    obtain ⟨ab, -, rfl⟩ := hx
    exact commElem_mem_lcs_succ (n := 0) (Subgroup.mem_top (u ab.1)) (u ab.2)
  | succ w hw ih =>
    refine (Subgroup.closure_le (lcs D (w + 1))).mpr ?_
    intro x hx
    obtain ⟨y, hy, b, -, rfl⟩ := hL2 w hw x hx
    exact commElem_mem_lcs_succ (ih hy) (u b)

/-- Theorem L (0-based levels). `E w` is the set of level-`w` generators (`E 1` the core
commutators indexed by `P`); then every `lcs D w` (w ≥ 1) is generated by `E w` modulo the
next term. -/
theorem lie_lemma (t : ℕ) (u : ℕ → D) (H1 : Set D) (P : Set (ℕ × ℕ)) (E : ℕ → Set D)
    (hP : ∀ ab ∈ P, ab.1 < ab.2 ∧ ab.2 < t)
    (hE1 : E 1 = (fun ab : ℕ × ℕ => ⁅u ab.1, u ab.2⁆) '' P)
    (hL2 : ∀ w, 1 ≤ w → ∀ x ∈ E (w + 1), ∃ y ∈ Subgroup.closure (E w), ∃ b < t, x = ⁅y, u b⁆)
    (hL0 : Subgroup.closure H1 ⊔ lcs D 1 = ⊤)
    (hH1 : ∀ x ∈ H1, ∀ y ∈ H1, ⁅x, y⁆ ∈ Subgroup.closure (E 1) ⊔ lcs D 2)
    (hH2 : ∀ ab ∈ P, ∀ k ≤ ab.2, ⁅⁅u ab.1, u ab.2⁆, u k⁆ ∈ Subgroup.closure (E 2) ⊔ lcs D 3)
    (hH3 : ∀ w, 2 ≤ w → ∀ x ∈ E w, ∀ k < t,
      ⁅x, u k⁆ ∈ Subgroup.closure (E (w + 1)) ⊔ lcs D (w + 2)) :
    ∀ w, 1 ≤ w → lcs D w ≤ Subgroup.closure (E w) ⊔ lcs D (w + 1) := by
  have hcl := closure_E_le t u P E hE1 hL2
  have hMn : ∀ l, 1 ≤ l → (lieM E l).Normal := fun l hl => lieM_normal hcl hl
  have hc1 : ∀ a b : D, ⁅a, b⁆ ∈ lcs D 1 := fun a b =>
    commElem_mem_lcs_succ (n := 0) (Subgroup.mem_top a) b
  have hg : ∀ g : D, g ∈ Subgroup.closure H1 ⊔ lcs D 1 := fun g => by
    rw [hL0]
    exact Subgroup.mem_top g
  -- A(0): the commutator subgroup lies in `lieM E 1`
  have hA0 : lcs D 1 ≤ lieM E 1 := by
    have := hMn 1 le_rfl
    rw [show lcs D 1 = ⁅(⊤ : Subgroup D), ⊤⁆ from lcs_succ 0, Subgroup.commutator_le]
    intro x _ g _
    refine lie_sup_comm ?_ ?_ x (hg x)
    · intro y hy
      refine lie_sup_comm_right ?_ ?_ g (hg g)
      · intro h hh
        exact hH1 y hy h hh
      · intro h hh
        exact lieM_sup_right (commElem_mem_lcs_succ' y hh)
    · intro y hy
      exact lieM_sup_right (commElem_mem_lcs_succ hy g)
  -- B(1), by strong induction on the core index
  have hB1 : ∀ k, k < t → ∀ x ∈ lieM E 1, ⁅x, u k⁆ ∈ lieM E 2 := by
    have := hMn 1 le_rfl
    have := hMn 2 (by omega)
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      refine lie_sup_comm ?_ ?_
      · intro z hz
        rw [hE1] at hz
        obtain ⟨ab, hab, rfl⟩ := hz
        obtain ⟨hab1, hab2⟩ := hP ab hab
        show ⁅⁅u ab.1, u ab.2⁆, u k⁆ ∈ lieM E 2
        by_cases hkb : k ≤ ab.2
        · exact hH2 ab hab k hkb
        · exact lie_three (lieM E 2) (lieM E 1) (lieM E 1) (a := u ab.1) (b := u ab.2) (c := u k)
            (hA0 (hc1 _ _)) (ih ab.1 (by omega) (by omega)) (hA0 (hc1 _ _))
            (ih ab.2 (by omega) (by omega))
      · intro z hz
        exact lieM_sup_right (commElem_mem_lcs_succ hz (u k))
  -- B(l) for all l ≥ 1
  have hB : ∀ l, 1 ≤ l → ∀ k, k < t → ∀ x ∈ lieM E l, ⁅x, u k⁆ ∈ lieM E (l + 1) := by
    intro l hl k hk
    rcases Nat.lt_or_ge l 2 with h | h
    · have hl1 : l = 1 := by omega
      subst hl1
      exact hB1 k hk
    · have := hMn (l + 1) (by omega)
      refine lie_sup_comm ?_ ?_
      · intro z hz
        exact hH3 l h z hz k hk
      · intro z hz
        exact lieM_sup_right (commElem_mem_lcs_succ hz (u k))
  -- reduction of A(l) to generators
  have hred : ∀ l, 1 ≤ l → (∀ x ∈ E l, ∀ h ∈ H1, ⁅x, h⁆ ∈ lieM E (l + 1)) →
      ∀ x ∈ lieM E l, ∀ g : D, ⁅x, g⁆ ∈ lieM E (l + 1) := by
    intro l hl hgen x hx g
    have := hMn (l + 1) (by omega)
    refine lie_sup_comm ?_ ?_ x hx
    · intro y hy
      refine lie_sup_comm_right ?_ ?_ g (hg g)
      · intro h hh
        exact hgen y hy h hh
      · intro h hh
        exact lieM_sup_right (commElem_mem_lcs_add (hcl l hl (Subgroup.subset_closure hy)) hh)
    · intro y hy
      exact lieM_sup_right (commElem_mem_lcs_succ hy g)
  -- A(l) for all l ≥ 1
  have hA : ∀ l, 1 ≤ l → ∀ x ∈ lieM E l, ∀ g : D, ⁅x, g⁆ ∈ lieM E (l + 1) := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base =>
      refine hred 1 le_rfl ?_
      have := hMn 1 le_rfl
      have := hMn 2 (by omega)
      intro x hx h _
      rw [hE1] at hx
      obtain ⟨ab, hab, rfl⟩ := hx
      obtain ⟨hab1, hab2⟩ := hP ab hab
      exact lie_three (lieM E 2) (lieM E 1) (lieM E 1) (a := u ab.1) (b := u ab.2) (c := h)
        (hA0 (hc1 _ _)) (hB 1 le_rfl ab.1 (by omega)) (hA0 (hc1 _ _)) (hB 1 le_rfl ab.2 hab2)
    | succ j hj ih =>
      refine hred (j + 1) (by omega) ?_
      have := hMn 1 le_rfl
      have := hMn (j + 1) (by omega)
      have := hMn (j + 1 + 1) (by omega)
      intro x hx h _
      obtain ⟨y, hy, bi, hbi, rfl⟩ := hL2 j hj x hx
      have hyM : y ∈ lieM E j := Subgroup.mem_sup_left hy
      have hyl : y ∈ lcs D j := hcl j hj hy
      have h5b : ∀ z ∈ lieM E 1, ⁅z, y⁆ ∈ lieM E (j + 1 + 1) := by
        refine lie_sup_comm ?_ ?_
        · intro z hz
          rw [hE1] at hz
          obtain ⟨cd, hcd, rfl⟩ := hz
          obtain ⟨hcd1, hcd2⟩ := hP cd hcd
          exact lie_three (lieM E (j + 1 + 1)) (lieM E (j + 1)) (lieM E (j + 1))
            (a := u cd.1) (b := u cd.2) (c := y)
            (commElem_mem_symm (hB j hj cd.2 hcd2 y hyM)) (hB (j + 1) (by omega) cd.1 (by omega))
            (hB j hj cd.1 (by omega) y hyM) (hB (j + 1) (by omega) cd.2 hcd2)
        · intro z hz
          exact lieM_sup_right (lcs_antitone (by omega) (commElem_mem_lcs_add hz hyl))
      exact lie_three (lieM E (j + 1 + 1)) (lieM E 1) (lieM E (j + 1)) (a := y) (b := u bi) (c := h)
        (hA0 (hc1 _ _)) h5b (commElem_mem_symm (ih y hyM h)) (hB (j + 1) (by omega) bi hbi)
  -- conclusion
  have hfin : ∀ l, 1 ≤ l → lcs D l ≤ lieM E l := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => exact hA0
    | succ j hj ih =>
      rw [lcs_succ, Subgroup.commutator_le]
      intro x hx g _
      exact hA j hj x (ih hx) g
  exact hfin

/-- Corollary L' (tail form): in a nilpotent group the level-`≥ w` generators generate `lcs D w`. -/
theorem lie_lemma_tail (t : ℕ) (u : ℕ → D) (H1 : Set D) (P : Set (ℕ × ℕ)) (E : ℕ → Set D)
    (hP : ∀ ab ∈ P, ab.1 < ab.2 ∧ ab.2 < t)
    (hE1 : E 1 = (fun ab : ℕ × ℕ => ⁅u ab.1, u ab.2⁆) '' P)
    (hL2 : ∀ w, 1 ≤ w → ∀ x ∈ E (w + 1), ∃ y ∈ Subgroup.closure (E w), ∃ b < t, x = ⁅y, u b⁆)
    (hL0 : Subgroup.closure H1 ⊔ lcs D 1 = ⊤)
    (hH1 : ∀ x ∈ H1, ∀ y ∈ H1, ⁅x, y⁆ ∈ Subgroup.closure (E 1) ⊔ lcs D 2)
    (hH2 : ∀ ab ∈ P, ∀ k ≤ ab.2, ⁅⁅u ab.1, u ab.2⁆, u k⁆ ∈ Subgroup.closure (E 2) ⊔ lcs D 3)
    (hH3 : ∀ w, 2 ≤ w → ∀ x ∈ E w, ∀ k < t,
      ⁅x, u k⁆ ∈ Subgroup.closure (E (w + 1)) ⊔ lcs D (w + 2))
    (N : ℕ) (hN : lcs D N = ⊥) :
    ∀ w, 1 ≤ w → lcs D w ≤ Subgroup.closure (⋃ v ∈ Set.Ici w, E v) := by
  have hL := lie_lemma t u H1 P E hP hE1 hL2 hL0 hH1 hH2 hH3
  have key : ∀ d w, 1 ≤ w → N ≤ w + d →
      lcs D w ≤ Subgroup.closure (⋃ v ∈ Set.Ici w, E v) := by
    intro d
    induction d with
    | zero =>
      intro w _ hw
      calc lcs D w ≤ lcs D N := lcs_antitone (by omega)
        _ = ⊥ := hN
        _ ≤ _ := bot_le
    | succ d ih =>
      intro w hw hwd
      have h1 := ih (w + 1) (by omega) (by omega)
      refine (hL w hw).trans (sup_le ?_ (h1.trans ?_))
      · exact Subgroup.closure_mono (Set.subset_biUnion_of_mem (u := E) (Set.mem_Ici.mpr le_rfl))
      · refine Subgroup.closure_mono (Set.biUnion_subset_biUnion_left ?_)
        intro v hv
        rw [Set.mem_Ici] at hv ⊢
        omega
  intro w hw
  exact key N w hw (by omega)

end Lie

end OMA.SimsLite


-- ===== Strict =====
/-! Theorem S of the blueprint (section 3): strict chains.
S1 (`exists_strict_chain`) by maximality, S2 (`strict_chain_indep`) via `zn`. -/

namespace OMA.SimsLite

open scoped commutatorElement

universe u

section StrictStmt

variable {G : Type u} [Group G]

/-- `W_k(u) = ⟨⁅u a, u b⁆ : a < b < k⟩ γ_3`. -/
def Wk (u : ℕ → G) (k : ℕ) : Subgroup G :=
  Subgroup.closure {x | ∃ a b, a < b ∧ b < k ∧ x = ⁅u a, u b⁆} ⊔ lcs G 2

/-- `u` is strict of length `t`: each new core element enlarges `W`. -/
def StrictChain (u : ℕ → G) (t : ℕ) : Prop := ∀ k, 2 ≤ k → k ≤ t → Wk u (k - 1) ≠ Wk u k

/-! Basic facts about `Wk`. -/

lemma lcs_two_le_Wk (u : ℕ → G) (k : ℕ) : lcs G 2 ≤ Wk u k := by
  unfold Wk
  exact le_sup_right

lemma comm_mem_Wk (u : ℕ → G) {a b k : ℕ} (hab : a < b) (hbk : b < k) :
    ⁅u a, u b⁆ ∈ Wk u k := by
  unfold Wk
  exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨a, b, hab, hbk, rfl⟩)

lemma Wk_le {u : ℕ → G} {k : ℕ} {H : Subgroup G} (h3 : lcs G 2 ≤ H)
    (h : ∀ a b, a < b → b < k → ⁅u a, u b⁆ ∈ H) : Wk u k ≤ H := by
  unfold Wk
  refine sup_le ?_ h3
  rw [Subgroup.closure_le]
  rintro _ ⟨a, b, hab, hbk, rfl⟩
  exact h a b hab hbk

lemma Wk_mono (u : ℕ → G) {k l : ℕ} (hkl : k ≤ l) : Wk u k ≤ Wk u l :=
  Wk_le (lcs_two_le_Wk u l) fun a b hab hbk => comm_mem_Wk u hab (by omega)

lemma Wk_le_lcs_one (u : ℕ → G) (k : ℕ) : Wk u k ≤ lcs G 1 :=
  Wk_le (lcs_antitone (by norm_num)) fun a b _ _ =>
    commElem_mem_lcs_succ (n := 0) (Subgroup.mem_top (u a)) (u b)

lemma Wk_normal (u : ℕ → G) (k : ℕ) : (Wk u k).Normal :=
  normal_of_sandwich (n := 1) (lcs_two_le_Wk u k) (Wk_le_lcs_one u k)

lemma Wk_congr_le {u v : ℕ → G} {k : ℕ} (h : ∀ i < k, u i = v i) : Wk u k ≤ Wk v k :=
  Wk_le (lcs_two_le_Wk v k) fun a b hab hbk => by
    rw [h a (by omega), h b hbk]
    exact comm_mem_Wk v hab hbk

lemma Wk_congr {u v : ℕ → G} {k : ℕ} (h : ∀ i < k, u i = v i) : Wk u k = Wk v k :=
  le_antisymm (Wk_congr_le h) (Wk_congr_le fun i hi => (h i hi).symm)

lemma Wk_succ_le {u : ℕ → G} {k : ℕ} (h : ∀ a < k, ⁅u a, u k⁆ ∈ Wk u k) :
    Wk u (k + 1) ≤ Wk u k := by
  refine Wk_le (lcs_two_le_Wk u k) ?_
  intro a b hab hbk
  by_cases hb : b < k
  · exact comm_mem_Wk u hab hb
  · rw [show b = k by omega]
    exact h a (by omega)

lemma Wk_exists_not_mem_of_ne {u : ℕ → G} {k : ℕ} (h : Wk u k ≠ Wk u (k + 1)) :
    ∃ a < k, ⁅u a, u k⁆ ∉ Wk u k := by
  by_contra hc
  apply h
  refine le_antisymm (Wk_mono u (show k ≤ k + 1 by omega)) (Wk_succ_le ?_)
  intro a ha
  by_contra hn
  exact hc ⟨a, ha, hn⟩

lemma Wk_ne_of_mem {A B : Subgroup G} {z : G} (hB : z ∈ B) (hA : z ∉ A) : A ≠ B := by
  rintro rfl
  exact hA hB

lemma Wk_exists_comm {W : Subgroup G} (h : ¬ lcs G 1 ≤ W) : ∃ x y : G, ⁅x, y⁆ ∉ W := by
  by_contra hc
  apply h
  have e : lcs G 1 = ⁅(⊤ : Subgroup G), ⊤⁆ := rfl
  rw [e, Subgroup.commutator_le]
  intro x _ y _
  by_contra hxy
  exact hc ⟨x, y, hxy⟩

/-! Basic facts about strict chains. -/

lemma strictChain_of {u : ℕ → G} {t : ℕ}
    (h : ∀ k, 1 ≤ k → k + 1 ≤ t → Wk u k ≠ Wk u (k + 1)) : StrictChain u t := by
  intro k hk hkt
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact h j (by omega) hkt

lemma StrictChain.ne_succ {u : ℕ → G} {t : ℕ} (h : StrictChain u t) {k : ℕ} (hk : 1 ≤ k)
    (hkt : k + 1 ≤ t) : Wk u k ≠ Wk u (k + 1) := by
  have := h (k + 1) (by omega) hkt
  rw [Nat.add_sub_cancel] at this
  exact this

lemma strictChain_zero (u : ℕ → G) : StrictChain u 0 := by
  intro k hk hkt
  omega

/-- A strict chain has length at most `Nat.card G`: the orders of the `Wk u k` increase. -/
lemma StrictChain.le_card [Finite G] {u : ℕ → G} {t : ℕ} (h : StrictChain u t) :
    t ≤ Nat.card G := by
  have key : ∀ k, 1 ≤ k → k ≤ t → k ≤ Nat.card (Wk u k) := by
    intro k
    induction k with
    | zero => intro hk _; omega
    | succ j ih =>
      intro hk hkt
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        show 1 ≤ Nat.card (Wk u 1)
        have hpos : 0 < Nat.card (Wk u 1) := Nat.card_pos
        omega
      · have h1 := ih (by omega) (by omega)
        have hne := h.ne_succ (k := j) (by omega) hkt
        have hle := Wk_mono u (show j ≤ j + 1 by omega)
        have hlt : Nat.card (Wk u j) < Nat.card (Wk u (j + 1)) := by
          by_contra hc
          exact hne (Subgroup.eq_of_le_of_card_ge hle (by omega))
        omega
  rcases Nat.eq_zero_or_pos t with ht | ht
  · omega
  · exact (key t (by omega) le_rfl).trans (Subgroup.card_le_card_group _)

/-- The chain `(x, y)` is strict of length 2 when `⁅x, y⁆ ∉ γ_3`. -/
lemma strict_two {u : ℕ → G} {x y : G} (e0 : u 0 = x) (e1 : u 1 = y)
    (hxy : ⁅x, y⁆ ∉ lcs G 2) : StrictChain u 2 := by
  apply strictChain_of
  intro k hk hkt
  rw [show k = 1 by omega]
  have hm : ⁅u 0, u 1⁆ ∈ Wk u (1 + 1) := comm_mem_Wk u (by norm_num) (by norm_num)
  have h1 : Wk u 1 ≤ lcs G 2 := Wk_le le_rfl fun a b hab hb => by
    exfalso
    omega
  rw [e0, e1] at hm
  exact Wk_ne_of_mem hm fun h => hxy (h1 h)

/-- Case 1 of S1: appending `v` with `⁅u a, v⁆ ∉ W_t`. -/
lemma strict_append {u u' : ℕ → G} {t a : ℕ} {v : G} (hu : StrictChain u t) (ha : a < t)
    (e1 : ∀ i < t, u' i = u i) (e2 : u' t = v) (hv : ⁅u a, v⁆ ∉ Wk u t) :
    StrictChain u' (t + 1) := by
  have hW : ∀ k ≤ t, Wk u' k = Wk u k := fun k hk => Wk_congr fun i hi => e1 i (by omega)
  apply strictChain_of
  intro k hk hkt
  rcases Nat.lt_or_ge k t with hkt' | hkt'
  · rw [hW k (by omega), hW (k + 1) (by omega)]
    exact hu.ne_succ hk (by omega)
  · rw [show k = t by omega, hW t le_rfl]
    have hm : ⁅u' a, u' t⁆ ∈ Wk u' (t + 1) := comm_mem_Wk u' ha (by omega)
    rw [e1 a ha, e2] at hm
    exact Wk_ne_of_mem hm hv

/-- Case 2 of S1: the exchange `u' = (u_0, ..., u_{s-1}, w, y)`. -/
lemma strict_exchange {u u' : ℕ → G} {s : ℕ} {w y : G} (hu : StrictChain u (s + 1))
    (hc : ∀ a < s + 1, ∀ v, ⁅u a, v⁆ ∈ Wk u (s + 1))
    (e1 : ∀ i < s, u' i = u i) (e2 : u' s = w) (e3 : u' (s + 1) = y)
    (hw1 : ∃ a < s, ⁅u a, w⁆ ∉ Wk u s) (hw2 : ⁅w, y⁆ ∉ Wk u (s + 1)) :
    StrictChain u' (s + 1 + 1) := by
  have hW : ∀ k ≤ s, Wk u' k = Wk u k := fun k hk => Wk_congr fun i hi => e1 i (by omega)
  have hle : Wk u' (s + 1) ≤ Wk u (s + 1) := by
    refine Wk_le (lcs_two_le_Wk u (s + 1)) ?_
    intro a b hab hb
    by_cases hbs : b < s
    · rw [e1 a (by omega), e1 b hbs]
      exact comm_mem_Wk u hab (by omega)
    · rw [show b = s by omega, e1 a (by omega), e2]
      exact hc a (by omega) w
  apply strictChain_of
  intro k hk hkt
  by_cases hks : k < s
  · rw [hW k (by omega), hW (k + 1) (by omega)]
    exact hu.ne_succ hk (by omega)
  · by_cases hk' : k = s
    · rw [hk']
      obtain ⟨a, ha, hna⟩ := hw1
      have hm : ⁅u' a, u' s⁆ ∈ Wk u' (s + 1) := comm_mem_Wk u' ha (by omega)
      rw [e1 a ha, e2] at hm
      rw [hW s le_rfl]
      exact Wk_ne_of_mem hm hna
    · rw [show k = s + 1 by omega]
      have hm : ⁅u' s, u' (s + 1)⁆ ∈ Wk u' (s + 1 + 1) :=
        comm_mem_Wk u' (by omega) (by omega)
      rw [e2, e3] at hm
      exact Wk_ne_of_mem hm fun h => hw2 (hle h)

/-- The extension step of S1: a strict chain of length `t ≥ 2` with `γ_2 ≰ W_t` extends. -/
lemma strict_extend {u : ℕ → G} {t : ℕ} (ht : 2 ≤ t) (hu : StrictChain u t) {x y : G}
    (hxy : ⁅x, y⁆ ∉ Wk u t) : ∃ u' : ℕ → G, StrictChain u' (t + 1) := by
  by_cases hc : ∃ a < t, ∃ v, ⁅u a, v⁆ ∉ Wk u t
  · obtain ⟨a, ha, v, hv⟩ := hc
    refine ⟨fun i => if i < t then u i else v, ?_⟩
    refine strict_append (u' := fun i => if i < t then u i else v) hu ha ?_ ?_ hv
    · intro i hi
      exact if_pos hi
    · show (if t < t then u t else v) = v
      exact if_neg (lt_irrefl t)
  · have hc' : ∀ a < t, ∀ v, ⁅u a, v⁆ ∈ Wk u t := fun a ha v => by
      by_contra hn
      exact hc ⟨a, ha, v, hn⟩
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    obtain ⟨a0, ha0, hna0⟩ := Wk_exists_not_mem_of_ne (hu.ne_succ (k := s) (by omega) le_rfl)
    have hw : ∃ w : G, (∃ a < s, ⁅u a, w⁆ ∉ Wk u s) ∧ ⁅w, y⁆ ∉ Wk u (s + 1) := by
      by_cases hx : ∃ a < s, ⁅u a, x⁆ ∉ Wk u s
      · exact ⟨x, hx, hxy⟩
      · refine ⟨u s * x, ⟨a0, ha0, ?_⟩, ?_⟩
        · have hax : ⁅u a0, x⁆ ∈ Wk u s := by
            by_contra hn
            exact hx ⟨a0, ha0, hn⟩
          rw [comm_mul_right_mem_iff' (lcs_two_le_Wk u s) hax]
          exact hna0
        · rw [comm_mul_left_mem_iff (lcs_two_le_Wk u (s + 1)) (hc' s (by omega) y)]
          exact hxy
    obtain ⟨w, hw1, hw2⟩ := hw
    refine ⟨fun i => if i < s then u i else if i = s then w else y, ?_⟩
    refine strict_exchange (u' := fun i => if i < s then u i else if i = s then w else y)
      hu hc' ?_ ?_ ?_ hw1 hw2
    · intro i hi
      exact if_pos hi
    · show (if s < s then u s else if s = s then w else y) = w
      rw [if_neg (lt_irrefl s), if_pos rfl]
    · show (if s + 1 < s then u (s + 1) else if s + 1 = s then w else y) = y
      rw [if_neg (show ¬ (s + 1 < s) by omega), if_neg (show ¬ (s + 1 = s) by omega)]

/-- S1: a strict chain whose commutators generate `γ_2` modulo `γ_3`. -/
theorem exists_strict_chain [Finite G] :
    ∃ (t : ℕ) (u : ℕ → G), t ≠ 1 ∧ StrictChain u t ∧ lcs G 1 ≤ Wk u t := by
  by_contra H
  have H' : ∀ (t : ℕ) (u : ℕ → G), t ≠ 1 → StrictChain u t → ¬ lcs G 1 ≤ Wk u t :=
    fun t u h1 h2 h3 => H ⟨t, u, h1, h2, h3⟩
  have key : ∀ n : ℕ, ∃ u : ℕ → G, StrictChain u (n + 2) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨x, y, hxy⟩ :=
        Wk_exists_comm (H' 0 (fun _ => 1) (by norm_num) (strictChain_zero _))
      refine ⟨fun i => if i = 0 then x else y, ?_⟩
      refine strict_two (u := fun i => if i = 0 then x else y) (x := x) (y := y) ?_ ?_ ?_
      · show (if (0 : ℕ) = 0 then x else y) = x
        exact if_pos rfl
      · show (if (1 : ℕ) = 0 then x else y) = y
        exact if_neg (by norm_num)
      · exact fun h => hxy (lcs_two_le_Wk (fun _ : ℕ => (1 : G)) 0 h)
    | succ n ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨x, y, hxy⟩ := Wk_exists_comm (H' (n + 2) u (by omega) hu)
      obtain ⟨u', hu'⟩ := strict_extend (by omega) hu hxy
      refine ⟨u', ?_⟩
      show StrictChain u' (n + 1 + 2)
      rw [show n + 1 + 2 = n + 2 + 1 by omega]
      exact hu'
  obtain ⟨u, hu⟩ := key (Nat.card G)
  have := hu.le_card
  omega

/-- S2: the elements of a strict chain are independent modulo `γ_2`. -/
theorem strict_chain_indep (u : ℕ → G) (t : ℕ) (h : StrictChain u t) (ht : 2 ≤ t) :
    ∀ k < t, u k ∉ Subgroup.closure (u '' Set.Iio k) ⊔ lcs G 1 := by
  intro k hk hmem
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    have hle : Subgroup.closure (u '' Set.Iio 0) ⊔ lcs G 1 ≤ lcs G 1 := by
      refine sup_le ?_ le_rfl
      rw [Subgroup.closure_le]
      rintro _ ⟨i, hi, rfl⟩
      exact absurd (Set.mem_Iio.mp hi) (Nat.not_lt_zero i)
    have h0 : u 0 ∈ lcs G 1 := hle hmem
    refine h.ne_succ (k := 1) le_rfl (by omega)
      (le_antisymm (Wk_mono u (show 1 ≤ 1 + 1 by omega)) (Wk_succ_le ?_))
    intro a ha
    obtain rfl : a = 0 := by omega
    exact lcs_two_le_Wk u 1 (commElem_mem_lcs_succ (n := 1) h0 (u 1))
  · have := Wk_normal u k
    refine h.ne_succ (k := k) (by omega) (by omega)
      (le_antisymm (Wk_mono u (show k ≤ k + 1 by omega)) (Wk_succ_le ?_))
    intro a ha
    have hle : Subgroup.closure (u '' Set.Iio k) ⊔ lcs G 1 ≤ zn (Wk u k) (u a) := by
      refine sup_le ?_ ?_
      · rw [Subgroup.closure_le]
        rintro _ ⟨b, hb, rfl⟩
        rw [SetLike.mem_coe, mem_zn]
        rcases lt_trichotomy a b with hab | hab | hab
        · exact comm_mem_Wk u hab (Set.mem_Iio.mp hb)
        · rw [hab, commutatorElement_self]
          exact (Wk u k).one_mem
        · exact commElem_mem_symm (comm_mem_Wk u hab ha)
      · intro z hz
        exact mem_zn.mpr (lcs_two_le_Wk u k (commElem_mem_lcs_succ' (n := 1) (u a) hz))
    exact mem_zn.mp (hle hmem)

end StrictStmt

end OMA.SimsLite


-- ===== Count =====
/-! Theorem C (the count of codes).

For a valid shape on `m` positions, let `a`, `b`, `c` be the numbers of positions of level `0`,
`1` and `≥ 2`, and `t` the number of core positions. The index set splits by kind:
* kind `0`: at most `m * m` indices;
* kind `1`: increasing pairs of level-0 positions times the positions of level `≥ 1`;
* kind `2`: for each level-1 position `i`, the core positions of core index `≤ st i`
  (at most `st i + 1` of them), times the positions of level `≥ 2`;
* kind `3`: increasing pairs of positions of level `≥ 2` times the core.
The steps of (V6) give the saving `Σ (st i + 1) ≤ t b - (t - 1) (t - 2) / 2`, and a cubic
inequality with explicit polynomial certificates gives `25 |Idx| ≤ 2 m^3 + 50 m^2`. -/

namespace OMA.SimsLite

open scoped commutatorElement

section Count

/-! Finsets attached to a shape -/

/-- Positions of level `0`. -/
def Shape.cntA {m : ℕ} (s : Shape m) : Finset (Fin m) :=
  Finset.univ.filter (fun i => s.lv i = 0)

/-- Positions of level `≥ 1`. -/
def Shape.cntN {m : ℕ} (s : Shape m) : Finset (Fin m) :=
  Finset.univ.filter (fun i => ¬ s.lv i = 0)

/-- Positions of level `1`. -/
def Shape.cntB {m : ℕ} (s : Shape m) : Finset (Fin m) :=
  Finset.univ.filter (fun i => s.lv i = 1)

/-- Positions of level `≥ 2`. -/
def Shape.cntC {m : ℕ} (s : Shape m) : Finset (Fin m) :=
  Finset.univ.filter (fun i => 2 ≤ s.lv i)

/-- Core positions. -/
def Shape.cntK {m : ℕ} (s : Shape m) : Finset (Fin m) :=
  Finset.univ.filter (fun i => (s.cidx i).isSome)

/-- Core positions whose core index is at most `st i`. -/
def Shape.cntKs {m : ℕ} (s : Shape m) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun k => ∃ c : Fin m, s.cidx k = some c ∧ c.val ≤ s.st i)

/-- Increasing pairs of elements of a finset. -/
def cntPairs {m : ℕ} (S : Finset (Fin m)) : Finset (Fin m × Fin m) :=
  (S ×ˢ S).filter (fun q => q.1 < q.2)

lemma Shape.mem_cntA {m : ℕ} (s : Shape m) (i : Fin m) : i ∈ s.cntA ↔ s.lv i = 0 := by
  simp [Shape.cntA]

lemma Shape.mem_cntN {m : ℕ} (s : Shape m) (i : Fin m) : i ∈ s.cntN ↔ ¬ s.lv i = 0 := by
  simp [Shape.cntN]

lemma Shape.mem_cntB {m : ℕ} (s : Shape m) (i : Fin m) : i ∈ s.cntB ↔ s.lv i = 1 := by
  simp [Shape.cntB]

lemma Shape.mem_cntC {m : ℕ} (s : Shape m) (i : Fin m) : i ∈ s.cntC ↔ 2 ≤ s.lv i := by
  simp [Shape.cntC]

lemma Shape.mem_cntK {m : ℕ} (s : Shape m) (i : Fin m) :
    i ∈ s.cntK ↔ (s.cidx i).isSome = true := by
  simp [Shape.cntK]

lemma Shape.mem_cntKs {m : ℕ} (s : Shape m) (i k : Fin m) :
    k ∈ s.cntKs i ↔ ∃ c : Fin m, s.cidx k = some c ∧ c.val ≤ s.st i := by
  simp [Shape.cntKs]

lemma mem_cntPairs {m : ℕ} (S : Finset (Fin m)) (q : Fin m × Fin m) :
    q ∈ cntPairs S ↔ q.1 ∈ S ∧ q.2 ∈ S ∧ q.1 < q.2 := by
  unfold cntPairs
  rw [Finset.mem_filter, Finset.mem_product, and_assoc]

/-! Elementary counts -/

lemma cnt_two_mul_pairs_le {m : ℕ} (S : Finset (Fin m)) :
    2 * (cntPairs S).card ≤ S.card * S.card := by
  have hXY : (cntPairs S).card ≤
      ((S ×ˢ S).filter (fun q : Fin m × Fin m => ¬ q.1 < q.2)).card := by
    rw [← Finset.card_image_of_injective (cntPairs S) Prod.swap_injective]
    apply Finset.card_le_card
    intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    rw [mem_cntPairs] at hr
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hr.2.1, hr.1⟩, not_lt.2 hr.2.2.le⟩
  have h : (cntPairs S).card + ((S ×ˢ S).filter (fun q : Fin m × Fin m => ¬ q.1 < q.2)).card =
      S.card * S.card := by
    rw [← Finset.card_product]
    exact Finset.card_filter_add_card_filter_not (fun q : Fin m × Fin m => q.1 < q.2)
  omega

lemma Shape.cnt_card_A_N {m : ℕ} (s : Shape m) : s.cntA.card + s.cntN.card = m := by
  have h : s.cntA.card + s.cntN.card = (Finset.univ : Finset (Fin m)).card :=
    Finset.card_filter_add_card_filter_not (fun i => s.lv i = 0)
  rw [h, Finset.card_univ, Fintype.card_fin]

lemma Shape.cnt_card_N {m : ℕ} (s : Shape m) : s.cntN.card = s.cntB.card + s.cntC.card := by
  have e1 : s.cntN.filter (fun i => s.lv i = 1) = s.cntB := by
    ext i
    rw [Finset.mem_filter, s.mem_cntN, s.mem_cntB]
    omega
  have e2 : s.cntN.filter (fun i => ¬ s.lv i = 1) = s.cntC := by
    ext i
    rw [Finset.mem_filter, s.mem_cntN, s.mem_cntC]
    omega
  rw [← e1, ← e2]
  exact (Finset.card_filter_add_card_filter_not (fun i => s.lv i = 1)).symm

lemma Shape.cnt_ncore_eq {m : ℕ} (s : Shape m) : s.ncore = s.cntK.card := by
  unfold Shape.ncore
  exact Nat.subtype_card _ (fun x => s.mem_cntK x)

/-- `t ≤ l1`: core positions are free, hence of level `0`. -/
lemma Shape.cnt_ncore_le {m : ℕ} (s : Shape m) (hs : s.Valid) : s.ncore ≤ s.cntA.card := by
  rw [s.cnt_ncore_eq]
  apply Finset.card_le_card
  intro i hi
  rw [s.mem_cntK] at hi
  rw [s.mem_cntA]
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hi
  exact hs.free i (hs.core i k hk).1

/-- At most `st i + 1` core positions have core index `≤ st i` (`core_inj`). -/
lemma Shape.cnt_card_Ks_le {m : ℕ} (s : Shape m) (hs : s.Valid) (i : Fin m) :
    (s.cntKs i).card ≤ s.st i + 1 := by
  calc (s.cntKs i).card ≤ (Finset.range (s.st i + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun k => ((s.cidx k).map Fin.val).getD 0)
        · intro k hk
          rw [Finset.mem_coe, s.mem_cntKs] at hk
          obtain ⟨c, hc, hle⟩ := hk
          simp only [Finset.coe_range, Set.mem_Iio, hc, Option.map_some, Option.getD_some]
          omega
        · intro k1 hk1 k2 hk2 hfeq
          rw [Finset.mem_coe, s.mem_cntKs] at hk1 hk2
          obtain ⟨c1, hc1, -⟩ := hk1
          obtain ⟨c2, hc2, -⟩ := hk2
          simp only [hc1, hc2, Option.map_some, Option.getD_some] at hfeq
          have h12 : c1 = c2 := Fin.ext hfeq
          rw [← h12] at hc2
          exact hs.core_inj k1 k2 c1 hc1 hc2
    _ = s.st i + 1 := Finset.card_range _

lemma cnt_gauss (n : ℕ) : (∑ i ∈ Finset.range n, i) * 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

/-- The rho bound: the steps of (V6) give distinct witnesses, so
`2 Σ_{lv i = 1} (st i + 1) + (t - 1)^2 ≤ 2 t l2 + (t - 1)`, and `t - 1 ≤ l2`. -/
lemma Shape.cnt_rho {m : ℕ} (s : Shape m) (hs : s.Valid) :
    s.ncore - 1 ≤ s.cntB.card ∧
      2 * (∑ i ∈ s.cntB, (s.st i + 1)) + (s.ncore - 1) * (s.ncore - 1) ≤
        2 * (s.cntB.card * s.ncore) + (s.ncore - 1) := by
  have hsum : ∑ i ∈ s.cntB, (s.st i + 1) + ∑ i ∈ s.cntB, (s.ncore - 1 - s.st i) =
      s.cntB.card * s.ncore := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_const_nat
    intro i hi
    have h1 := hs.st_range i ((s.mem_cntB i).1 hi)
    omega
  have hsub : Finset.range (s.ncore - 1) ⊆ s.cntB.image (fun i => s.ncore - 1 - s.st i) := by
    intro g hg
    rw [Finset.mem_range] at hg
    obtain ⟨i, hi1, hi2⟩ := hs.steps (s.ncore - 1 - g) (by omega) (by omega)
    rw [Finset.mem_image]
    exact ⟨i, (s.mem_cntB i).2 hi1, show s.ncore - 1 - s.st i = g by omega⟩
  have hdef : ∑ i ∈ Finset.range (s.ncore - 1), i ≤ ∑ i ∈ s.cntB, (s.ncore - 1 - s.st i) := by
    calc ∑ i ∈ Finset.range (s.ncore - 1), i
        ≤ ∑ i ∈ s.cntB.image (fun i => s.ncore - 1 - s.st i), i :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ i ∈ s.cntB, (s.ncore - 1 - s.st i) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
  have hg := cnt_gauss (s.ncore - 1)
  have hcard : s.ncore - 1 ≤ s.cntB.card := by
    have h1 := Finset.card_le_card hsub
    have h2 : (s.cntB.image (fun i => s.ncore - 1 - s.st i)).card ≤ s.cntB.card :=
      Finset.card_image_le
    rw [Finset.card_range] at h1
    omega
  exact ⟨hcard, by omega⟩

/-! Splitting the index set by kind -/

/-- Kind-0 indices. -/
def cntS0 (n : ℕ) : Finset (Fin 4 × Fin n × Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).image
    (fun q => ((⟨0, by omega⟩ : Fin 4), q.1, q.1, q.2))

/-- Kind-1 indices. -/
def Shape.cntS1 {m : ℕ} (s : Shape m) : Finset (Fin 4 × Fin m × Fin m × Fin m) :=
  ((cntPairs s.cntA) ×ˢ s.cntN).image (fun q => ((⟨1, by omega⟩ : Fin 4), q.1.1, q.1.2, q.2))

/-- Kind-2 indices. -/
def Shape.cntS2 {m : ℕ} (s : Shape m) : Finset (Fin 4 × Fin m × Fin m × Fin m) :=
  s.cntB.biUnion
    (fun i => (s.cntKs i ×ˢ s.cntC).image (fun q => ((⟨2, by omega⟩ : Fin 4), i, q.1, q.2)))

/-- Kind-3 indices. -/
def Shape.cntS3 {m : ℕ} (s : Shape m) : Finset (Fin 4 × Fin m × Fin m × Fin m) :=
  ((cntPairs s.cntC) ×ˢ s.cntK).image (fun q => ((⟨3, by omega⟩ : Fin 4), q.1.1, q.2, q.1.2))

lemma Shape.cnt_idx_parts {m : ℕ} (s : Shape m) (hs : s.Valid) :
    Nat.card s.Idx ≤ m * m + (cntPairs s.cntA).card * s.cntN.card +
      (∑ i ∈ s.cntB, (s.cntKs i).card) * s.cntC.card + (cntPairs s.cntC).card * s.ncore := by
  classical
  have e : Nat.card s.Idx = (Finset.univ.filter s.IdxP).card :=
    Nat.subtype_card _ (fun x => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
  have hsub : Finset.univ.filter s.IdxP ⊆ cntS0 m ∪ s.cntS1 ∪ s.cntS2 ∪ s.cntS3 := by
    rintro ⟨κ, i, k, j⟩ hq
    have hq2 : (κ.val = 0 ∧ k = i ∧ i < j) ∨
        (κ.val = 1 ∧ s.lv i = 0 ∧ s.lv k = 0 ∧ i < k ∧ 1 ≤ s.lv j) ∨
        (κ.val = 2 ∧ s.lv i = 1 ∧ (∃ c : Fin m, s.cidx k = some c ∧ c.val ≤ s.st i) ∧
          2 ≤ s.lv j) ∨
        (κ.val = 3 ∧ 2 ≤ s.lv i ∧ (s.cidx k).isSome ∧ s.lv i + 1 ≤ s.lv j) :=
      (Finset.mem_filter.1 hq).2
    simp only [Finset.mem_union]
    rcases hq2 with ⟨h0, rfl, -⟩ | ⟨h1, hi, hk, hik, hj⟩ | ⟨h2, hi, hk, hj⟩ |
      ⟨h3, hi, hk, hj⟩
    · obtain rfl : κ = ⟨0, by decide⟩ := Fin.ext h0
      exact Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(_, j), Finset.mem_univ _, rfl⟩)))
    · obtain rfl : κ = ⟨1, by decide⟩ := Fin.ext h1
      refine Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨((i, k), j), ?_, rfl⟩)))
      exact Finset.mem_product.2
        ⟨(mem_cntPairs _ _).2 ⟨(s.mem_cntA i).2 hi, (s.mem_cntA k).2 hk, hik⟩,
          (s.mem_cntN j).2 (by omega)⟩
    · obtain rfl : κ = ⟨2, by decide⟩ := Fin.ext h2
      refine Or.inl (Or.inr (Finset.mem_biUnion.2 ⟨i, (s.mem_cntB i).2 hi,
        Finset.mem_image.2 ⟨(k, j), ?_, rfl⟩⟩))
      exact Finset.mem_product.2 ⟨(s.mem_cntKs i k).2 hk, (s.mem_cntC j).2 hj⟩
    · obtain rfl : κ = ⟨3, by decide⟩ := Fin.ext h3
      have hij : i < j := not_le.1 (fun h => by have := hs.mono j i h; omega)
      refine Or.inr (Finset.mem_image.2 ⟨((i, j), k), ?_, rfl⟩)
      exact Finset.mem_product.2
        ⟨(mem_cntPairs _ _).2 ⟨(s.mem_cntC i).2 hi, (s.mem_cntC j).2 (by omega), hij⟩,
          (s.mem_cntK k).2 hk⟩
  have hu := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le (cntS0 m ∪ s.cntS1 ∪ s.cntS2) s.cntS3
  have hu2 := Finset.card_union_le (cntS0 m ∪ s.cntS1) s.cntS2
  have hu3 := Finset.card_union_le (cntS0 m) s.cntS1
  have h0 : (cntS0 m).card ≤ m * m := by
    refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have h1 : s.cntS1.card ≤ (cntPairs s.cntA).card * s.cntN.card :=
    Finset.card_image_le.trans (Finset.card_product _ _).le
  have h2 : s.cntS2.card ≤ (∑ i ∈ s.cntB, (s.cntKs i).card) * s.cntC.card := by
    refine Finset.card_biUnion_le.trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => Finset.card_image_le.trans (Finset.card_product _ _).le)
  have h3 : s.cntS3.card ≤ (cntPairs s.cntC).card * s.ncore := by
    refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_product, s.cnt_ncore_eq]
  omega

/-! The cubic inequality and the final arithmetic -/

/-- The cubic inequality of section 8, with explicit polynomial certificates. -/
lemma cnt_cubic (a b c u : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hua : u ≤ a) (hub : u ≤ b) :
    25 * (a ^ 2 * (b + c) + c * u * (2 * b - u + c)) ≤ 4 * (a + (b + c)) ^ 3 := by
  have hn : 0 ≤ b + c := add_nonneg hb hc
  rcases le_total b a with hba | hab
  · have P3 : 0 ≤ c * (b - u) * (b - u + c) :=
      mul_nonneg (mul_nonneg hc (by linarith)) (by linarith)
    rcases le_total (b + c) (4 * a) with h4 | h4
    · have P1 : 0 ≤ (2 * a - 3 * (b + c)) ^ 2 * (4 * a - (b + c)) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      have P2 : 0 ≤ (b + c) * (b - c) ^ 2 := mul_nonneg hn (sq_nonneg _)
      linarith
    · have Q1 : 0 ≤ (a + (b + c)) * ((b + c) - 4 * a) * (4 * (b + c) - a) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have Q2 : 0 ≤ (b + c) * a * b := mul_nonneg (mul_nonneg hn ha) hb
      have Q3 : 0 ≤ (b + c) * c * (a - b) := mul_nonneg (mul_nonneg hn hc) (by linarith)
      linarith
  · have R1 : 0 ≤ a ^ 3 := pow_nonneg ha 3
    have R2 : 0 ≤ (b + c) * (24 * a - 13 * (b + c)) ^ 2 := mul_nonneg hn (sq_nonneg _)
    have R3 : 0 ≤ (b + c) ^ 3 := pow_nonneg hn 3
    have R4 : 0 ≤ a * b * (b - a) := mul_nonneg (mul_nonneg ha hb) (by linarith)
    have R5 : 0 ≤ c * (a - u) * (2 * b - a - u + c) :=
      mul_nonneg (mul_nonneg hc (by linarith)) (by linarith)
    linarith

/-- The final arithmetic: `a, b, c` are the level counts, `t` the core size, `u = t - 1`. -/
lemma cnt_final (m a b c u t X1 X3 R I : ℕ) (hm : a + b + c = m) (hua : u ≤ a) (hub : u ≤ b)
    (htu : t ≤ u + 1) (hX1 : 2 * X1 ≤ a * a) (hX3 : 2 * X3 ≤ c * c)
    (hR : 2 * R + u * u ≤ 2 * (b * t) + u)
    (hI : I ≤ m * m + X1 * (b + c) + R * c + X3 * t) :
    I ≤ (2 * m ^ 3 + 50 * m ^ 2) / 25 := by
  refine (Nat.le_div_iff_mul_le (show (0 : ℕ) < 25 by norm_num)).2 ?_
  subst hm
  have hcub := cnt_cubic (a : ℤ) b c u (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hua) (by exact_mod_cast hub)
  have hua' : (u : ℤ) ≤ a := by exact_mod_cast hua
  have htu' : (t : ℤ) ≤ u + 1 := by exact_mod_cast htu
  have hX1' : 2 * (X1 : ℤ) ≤ a * a := by exact_mod_cast hX1
  have hX3' : 2 * (X3 : ℤ) ≤ c * c := by exact_mod_cast hX3
  have hR' : 2 * (R : ℤ) + u * u ≤ 2 * (b * t) + u := by exact_mod_cast hR
  have hI' : (I : ℤ) ≤ (a + b + c) * (a + b + c) + X1 * (b + c) + R * c + X3 * t := by
    exact_mod_cast hI
  have hc0 : (0 : ℤ) ≤ c := by positivity
  have ht0 : (0 : ℤ) ≤ t := by positivity
  have e1 : 2 * (X1 : ℤ) * (b + c) ≤ a * a * (b + c) :=
    mul_le_mul_of_nonneg_right hX1' (by positivity)
  have e2 : (2 * (R : ℤ) + u * u) * c ≤ (2 * (b * t) + u) * c :=
    mul_le_mul_of_nonneg_right hR' hc0
  have e3 : 2 * (X3 : ℤ) * t ≤ c * c * t := mul_le_mul_of_nonneg_right hX3' ht0
  have e4 : 0 ≤ ((u : ℤ) + 1 - t) * (b * c) := mul_nonneg (by linarith) (by positivity)
  have e5 : 0 ≤ ((u : ℤ) + 1 - t) * (c * c) := mul_nonneg (by linarith) (by positivity)
  have e6 : 0 ≤ ((a : ℤ) - u) * c := mul_nonneg (by linarith) hc0
  have e7 : (0 : ℤ) ≤ a * a := by positivity
  have e8 : (0 : ℤ) ≤ b * b := by positivity
  have e9 : (0 : ℤ) ≤ a * b := by positivity
  have e10 : (0 : ℤ) ≤ a * c := by positivity
  have e11 : (0 : ℤ) ≤ c * c := by positivity
  have e12 : (0 : ℤ) ≤ b * c := by positivity
  have goal : (I : ℤ) * 25 ≤ 2 * ((a : ℤ) + b + c) ^ 3 + 50 * ((a : ℤ) + b + c) ^ 2 := by
    linarith
  exact_mod_cast goal

/-- Every valid shape has at most `(2 m^3 + 50 m^2) / 25` indices. -/
lemma Shape.cnt_card_idx_le {m : ℕ} (s : Shape m) (hs : s.Valid) :
    Nat.card s.Idx ≤ (2 * m ^ 3 + 50 * m ^ 2) / 25 := by
  have hparts := s.cnt_idx_parts hs
  rw [s.cnt_card_N] at hparts
  have hAN := s.cnt_card_A_N
  have hN := s.cnt_card_N
  have hKA := s.cnt_ncore_le hs
  have hrho := s.cnt_rho hs
  have hks : ∑ i ∈ s.cntB, (s.cntKs i).card ≤ ∑ i ∈ s.cntB, (s.st i + 1) :=
    Finset.sum_le_sum (fun i _ => s.cnt_card_Ks_le hs i)
  have hPA := cnt_two_mul_pairs_le s.cntA
  have hPC := cnt_two_mul_pairs_le s.cntC
  exact cnt_final m s.cntA.card s.cntB.card s.cntC.card (s.ncore - 1) s.ncore
    (cntPairs s.cntA).card (cntPairs s.cntC).card (∑ i ∈ s.cntB, (s.cntKs i).card)
    (Nat.card s.Idx) (by omega) (by omega) (by omega) (by omega) hPA hPC (by omega) hparts

/-! The number of shapes and Theorem C -/

lemma cnt_card_shape_le (m : ℕ) : Nat.card (Shape m) ≤ (m + 2) ^ (5 * m) := by
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
  have h1 : (m + 1) ^ m ≤ (m + 2) ^ m := Nat.pow_le_pow_left (by omega) m
  have h2 : (m * m + 1 + 1) ^ m ≤ (m + 2) ^ (2 * m) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) m
  have h3 : m ^ m ≤ (m + 2) ^ m := Nat.pow_le_pow_left (by omega) m
  have h5 : (m + 2) ^ (5 * m) =
      (m + 2) ^ m * ((m + 2) ^ (2 * m) * ((m + 2) ^ m * (m + 2) ^ m)) := by
    ring
  rw [h5]
  exact Nat.mul_le_mul h1 (Nat.mul_le_mul h2 (Nat.mul_le_mul h1 h3))

/-- Theorem C: the number of codes. -/
theorem card_code_le (p m : ℕ) (hp : 0 < p) :
    Nat.card (Code p m) ≤ (m + 2) ^ (5 * m) * p ^ ((2 * m ^ 3 + 50 * m ^ 2) / 25) := by
  classical
  unfold Code
  rw [Nat.card_sigma]
  have key : ∀ s : {s : Shape m // s.Valid},
      Nat.card (s.1.Idx → Fin p) ≤ p ^ ((2 * m ^ 3 + 50 * m ^ 2) / 25) := by
    intro s
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin p), Fintype.card_fin]
    exact Nat.pow_le_pow_right hp (s.1.cnt_card_idx_le s.2)
  have hS : Fintype.card {s : Shape m // s.Valid} ≤ (m + 2) ^ (5 * m) := by
    have h1 := Fintype.card_subtype_le (fun s : Shape m => s.Valid)
    have h2 := cnt_card_shape_le m
    rw [Nat.card_eq_fintype_card] at h2
    exact h1.trans h2
  refine (Finset.sum_le_sum (fun s _ => key s)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hS

end Count

end OMA.SimsLite


-- ===== Rigidity =====
/-! Theorem R (rigidity): two groups realising the same code are isomorphic.

The proof works in the subgroup `D` of `G × G'` generated by the paired generators. The paired
generators satisfy the relations of the code, the Lie lemma (tail form) shows that every term of
the lower central series of `D` is generated by the later positions, so normal forms exist and
`Nat.card D ≤ p ^ m`. Both projections are onto, hence bijective. -/

namespace OMA.SimsLite

open scoped commutatorElement

universe u

section RigidityAux

/-- Strong induction over `Fin m`. -/
lemma fin_strong_ind {m : ℕ} {C : Fin m → Prop}
    (h : ∀ i : Fin m, (∀ j : Fin m, j.val < i.val → C j) → C i) : ∀ i, C i := by
  have key : ∀ n, ∀ i : Fin m, i.val = n → C i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      exact h i (fun j hj => ih j.val (by omega) j rfl)
  exact fun i => key _ i rfl

/-- Positions at or after `start w` have level at least `w`. -/
lemma le_lv_of_start_le {m : ℕ} {s : Shape m} (hs : s.Valid) {w : ℕ} {j : Fin m}
    (hj : s.start w ≤ j.val) : w ≤ s.lv j := by
  rcases Nat.lt_or_ge (s.lv j) w with hlt | hge
  · exfalso
    have hk : ∀ k : Fin (j.val + 1), k.val < m := fun k => by
      have h1 := k.isLt
      have h2 := j.isLt
      omega
    have hw : ∀ k : Fin (j.val + 1), s.lv ⟨k.val, hk k⟩ < w := fun k =>
      lt_of_le_of_lt (hs.mono ⟨k.val, hk k⟩ j (Fin.le_def.mpr (Nat.le_of_lt_succ k.isLt))) hlt
    have hc := Nat.card_le_card_of_injective
      (fun k : Fin (j.val + 1) => (⟨⟨k.val, hk k⟩, hw k⟩ : {i : Fin m // s.lv i < w}))
      (fun a b hab => Fin.ext (congrArg (fun x : {i : Fin m // s.lv i < w} => x.1.val) hab))
    rw [Nat.card_fin] at hc
    unfold Shape.start at hj
    omega
  · exact hge

/-- The positions of level `l` defined as commutators. -/
def levE {D : Type u} {m : ℕ} (s : Shape m) (Z : Fin m → D) (l : ℕ) : Set D :=
  {x | ∃ i a b, s.df i = some (some (a, b)) ∧ s.lv i = l ∧ x = Z i}

lemma mem_levE {D : Type u} {m : ℕ} {s : Shape m} {Z : Fin m → D} {l : ℕ} {x : D} :
    x ∈ levE s Z l ↔ ∃ i a b, s.df i = some (some (a, b)) ∧ s.lv i = l ∧ x = Z i := Iff.rfl

/-- The free positions. -/
def freeSet {D : Type u} {m : ℕ} (s : Shape m) (Z : Fin m → D) : Set D :=
  {x | ∃ i, s.df i = none ∧ x = Z i}

lemma mem_freeSet {D : Type u} {m : ℕ} {s : Shape m} {Z : Fin m → D} {x : D} :
    x ∈ freeSet s Z ↔ ∃ i, s.df i = none ∧ x = Z i := Iff.rfl

variable {D : Type u} [Group D]

lemma mem_cl_drop_ofFn {m : ℕ} (Z : Fin m → D) {n : ℕ} (j : Fin m) (h : n ≤ j.val) :
    Z j ∈ cl ((List.ofFn Z).drop n) := by
  have hm := getElem_mem_drop (List.ofFn Z) h (lt_of_lt_of_eq j.isLt List.length_ofFn.symm)
  rw [List.getElem_ofFn] at hm
  exact mem_cl_of_mem hm

lemma cl_drop_ofFn_le {m : ℕ} (Z : Fin m → D) (n : ℕ) (H : Subgroup D)
    (h : ∀ j : Fin m, n ≤ j.val → Z j ∈ H) : cl ((List.ofFn Z).drop n) ≤ H := by
  rw [cl_def, Subgroup.closure_le]
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_drop, List.getElem_ofFn]
  exact h _ (Nat.le_add_right n k)

open Classical in
/-- The core element of core index `k` (junk value `1` when there is none). -/
noncomputable def coreElt {m : ℕ} (s : Shape m) (Z : Fin m → D) (k : ℕ) : D :=
  if h : ∃ j : Fin m, ∃ κ : Fin m, s.cidx j = some κ ∧ κ.val = k then Z h.choose else 1

lemma coreElt_eq {m : ℕ} {s : Shape m} (hs : s.Valid) (Z : Fin m → D) {j κ : Fin m}
    (hj : s.cidx j = some κ) : coreElt s Z κ.val = Z j := by
  have h : ∃ j : Fin m, ∃ κ' : Fin m, s.cidx j = some κ' ∧ κ'.val = κ.val := ⟨j, κ, hj, rfl⟩
  unfold coreElt
  rw [dif_pos h]
  obtain ⟨κ', h1, h2⟩ := h.choose_spec
  have h1' : s.cidx h.choose = some κ := by rw [h1, Fin.ext h2]
  exact congrArg Z (hs.core_inj _ _ κ h1' hj)

lemma coreElt_cases {m : ℕ} {s : Shape m} (hs : s.Valid) (Z : Fin m → D) (k : ℕ) :
    coreElt s Z k = 1 ∨ ∃ j κ : Fin m, s.cidx j = some κ ∧ κ.val = k ∧ coreElt s Z k = Z j := by
  by_cases h : ∃ j : Fin m, ∃ κ : Fin m, s.cidx j = some κ ∧ κ.val = k
  · obtain ⟨j, κ, hj, rfl⟩ := h
    exact Or.inr ⟨j, κ, hj, rfl, coreElt_eq hs Z hj⟩
  · left
    unfold coreElt
    rw [dif_neg h]

/-- The pairs of core indices of the level-1 commutator positions. -/
def coreP {m : ℕ} (s : Shape m) : Set (ℕ × ℕ) :=
  {ab | ∃ (i a b ka kb : Fin m), s.df i = some (some (a, b)) ∧ s.lv i = 1 ∧
    s.cidx a = some ka ∧ s.cidx b = some kb ∧ ab = (ka.val, kb.val)}

lemma mem_coreP {m : ℕ} {s : Shape m} {ab : ℕ × ℕ} :
    ab ∈ coreP s ↔ ∃ (i a b ka kb : Fin m), s.df i = some (some (a, b)) ∧ s.lv i = 1 ∧
      s.cidx a = some ka ∧ s.cidx b = some kb ∧ ab = (ka.val, kb.val) := Iff.rfl

/-- The counting core of Theorem R: a nilpotent group generated by a tuple satisfying the
relations of a valid shape has at most `p ^ m` elements. -/
theorem card_le_of_code {p m : ℕ} (hp : 0 < p) (s : Shape m) (hs : s.Valid) (Z : Fin m → D)
    (hgen : Subgroup.closure (Set.range Z) = ⊤)
    (hN : ∃ N, lcs D N = ⊥)
    (hpow : ∀ i, s.df i = some none → ∀ _ : 0 < i.val,
      Z i = Z ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ ^ p)
    (hcomm : ∀ i a b, s.df i = some (some (a, b)) → Z i = ⁅Z a, Z b⁆)
    (h2 : ∀ i : Fin m, Z i ^ p ∈ cl ((List.ofFn Z).drop (i.val + 1)))
    (h3 : ∀ i k, s.lv i = 0 → s.lv k = 0 → i < k →
      ⁅Z i, Z k⁆ ∈ cl ((List.ofFn Z).drop (s.start 1)))
    (h4 : ∀ i k (κ : Fin m), s.lv i = 1 → s.cidx k = some κ → κ.val ≤ s.st i →
      ⁅Z i, Z k⁆ ∈ cl ((List.ofFn Z).drop (s.start 2)))
    (h5 : ∀ i k, 2 ≤ s.lv i → (s.cidx k).isSome →
      ⁅Z i, Z k⁆ ∈ cl ((List.ofFn Z).drop (s.start (s.lv i + 1)))) :
    Nat.card D ≤ p ^ m := by
  obtain ⟨N, hN⟩ := hN
  -- every generator lies in the term of the lower central series given by its level
  have hlv : ∀ i, Z i ∈ lcs D (s.lv i) := by
    refine fin_strong_ind ?_
    intro i ih
    match hdf : s.df i with
    | none =>
      rw [hs.free i hdf, lcs_zero]
      exact Subgroup.mem_top _
    | some none =>
      obtain ⟨h0, hl, -⟩ := hs.pow i hdf
      have hprev : Z _ ∈ lcs D (s.lv _) :=
        ih ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ (by show i.val - 1 < i.val; omega)
      rw [hl] at hprev
      rw [hpow i hdf h0]
      exact pow_mem hprev p
    | some (some (a, b)) =>
      obtain ⟨hai, -, -, hl, -⟩ := hs.comm i a b hdf
      rw [hcomm i a b hdf, hl]
      exact commElem_mem_lcs_succ (ih a (Fin.lt_def.mp hai)) _
  -- a generator of level `l ≥ 1` lies in the subgroup generated by the level-`l` commutators
  have hE : ∀ i, 1 ≤ s.lv i → Z i ∈ Subgroup.closure (levE s Z (s.lv i)) := by
    refine fin_strong_ind ?_
    intro i ih h1
    match hdf : s.df i with
    | none =>
      rw [hs.free i hdf] at h1
      omega
    | some none =>
      obtain ⟨h0, hl, -⟩ := hs.pow i hdf
      have hprev : Z _ ∈ Subgroup.closure (levE s Z (s.lv _)) :=
        ih ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
          (by show i.val - 1 < i.val; omega) (by rw [hl]; exact h1)
      rw [hl] at hprev
      rw [hpow i hdf h0]
      exact pow_mem hprev p
    | some (some (a, b)) =>
      exact Subgroup.subset_closure (mem_levE.mpr ⟨i, a, b, hdf, rfl, rfl⟩)
  -- the tail from `start w` lies in the level-`w` generators modulo the next term
  have hdrop : ∀ w, 1 ≤ w → cl ((List.ofFn Z).drop (s.start w)) ≤
      Subgroup.closure (levE s Z w) ⊔ lcs D (w + 1) := by
    intro w hw
    apply cl_drop_ofFn_le
    intro j hj
    have hwj := le_lv_of_start_le hs hj
    rcases Nat.lt_or_ge w (s.lv j) with hlt | hge
    · exact Subgroup.mem_sup_right (lcs_antitone (D := D) (show w + 1 ≤ s.lv j by omega) (hlv j))
    · have heq : s.lv j = w := le_antisymm hge hwj
      have hj' := hE j (by omega)
      rw [heq] at hj'
      exact Subgroup.mem_sup_left hj'
  -- the hypotheses of the Lie lemma
  have hP : ∀ ab ∈ coreP s, ab.1 < ab.2 ∧ ab.2 < s.ncore := by
    intro ab hab
    obtain ⟨i, a, b, ka, kb, hdf, hl, hka, hkb, rfl⟩ := mem_coreP.mp hab
    obtain ⟨-, -, -, -, h1⟩ := hs.comm i a b hdf
    obtain ⟨ka', kb', hka', hkb', hlt, -⟩ := h1 hl
    have e1 : ka' = ka := Option.some_inj.mp (hka'.symm.trans hka)
    have e2 : kb' = kb := Option.some_inj.mp (hkb'.symm.trans hkb)
    rw [e1, e2] at hlt
    exact ⟨Fin.lt_def.mp hlt, (hs.core b kb hkb).2⟩
  have hE1 : levE s Z 1 =
      (fun ab : ℕ × ℕ => ⁅coreElt s Z ab.1, coreElt s Z ab.2⁆) '' coreP s := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, a, b, hdf, hl, rfl⟩ := mem_levE.mp hx
      obtain ⟨-, -, -, -, h1⟩ := hs.comm i a b hdf
      obtain ⟨ka, kb, hka, hkb, -, -⟩ := h1 hl
      refine ⟨(ka.val, kb.val), mem_coreP.mpr ⟨i, a, b, ka, kb, hdf, hl, hka, hkb, rfl⟩, ?_⟩
      show ⁅coreElt s Z ka.val, coreElt s Z kb.val⁆ = Z i
      rw [coreElt_eq hs Z hka, coreElt_eq hs Z hkb, hcomm i a b hdf]
    · rintro ⟨ab, hab, rfl⟩
      obtain ⟨i, a, b, ka, kb, hdf, hl, hka, hkb, rfl⟩ := mem_coreP.mp hab
      refine mem_levE.mpr ⟨i, a, b, hdf, hl, ?_⟩
      show ⁅coreElt s Z ka.val, coreElt s Z kb.val⁆ = Z i
      rw [coreElt_eq hs Z hka, coreElt_eq hs Z hkb, hcomm i a b hdf]
  have hL2 : ∀ w, 1 ≤ w → ∀ x ∈ levE s Z (w + 1), ∃ y ∈ Subgroup.closure (levE s Z w),
      ∃ b < s.ncore, x = ⁅y, coreElt s Z b⁆ := by
    intro w hw x hx
    obtain ⟨i, a, b, hdf, hl, rfl⟩ := mem_levE.mp hx
    obtain ⟨-, -, hb, hla, -⟩ := hs.comm i a b hdf
    obtain ⟨kb, hkb⟩ := Option.isSome_iff_exists.mp hb
    have hya := hE a (by omega)
    rw [show s.lv a = w by omega] at hya
    refine ⟨Z a, hya, kb.val, (hs.core b kb hkb).2, ?_⟩
    rw [coreElt_eq hs Z hkb]
    exact hcomm i a b hdf
  have hfree : ∀ i, Z i ∈ Subgroup.closure (freeSet s Z) ⊔ lcs D 1 := by
    refine fin_strong_ind ?_
    intro i ih
    match hdf : s.df i with
    | none =>
      exact Subgroup.mem_sup_left (Subgroup.subset_closure (mem_freeSet.mpr ⟨i, hdf, rfl⟩))
    | some none =>
      obtain ⟨h0, -, -⟩ := hs.pow i hdf
      have hprev : Z _ ∈ Subgroup.closure (freeSet s Z) ⊔ lcs D 1 :=
        ih ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ (by show i.val - 1 < i.val; omega)
      rw [hpow i hdf h0]
      exact pow_mem hprev p
    | some (some (a, b)) =>
      rw [hcomm i a b hdf]
      exact Subgroup.mem_sup_right (commElem_mem_lcs_succ (n := 0) (Subgroup.mem_top _) _)
  have hL0 : Subgroup.closure (freeSet s Z) ⊔ lcs D 1 = ⊤ := by
    have hle : Subgroup.closure (Set.range Z) ≤ Subgroup.closure (freeSet s Z) ⊔ lcs D 1 := by
      rw [Subgroup.closure_le]
      rintro x ⟨i, rfl⟩
      exact hfree i
    rw [hgen] at hle
    exact top_le_iff.mp hle
  have hH1 : ∀ x ∈ freeSet s Z, ∀ y ∈ freeSet s Z,
      ⁅x, y⁆ ∈ Subgroup.closure (levE s Z 1) ⊔ lcs D 2 := by
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := mem_freeSet.mp hx
    obtain ⟨k, hk, rfl⟩ := mem_freeSet.mp hy
    have hli := hs.free i hi
    have hlk := hs.free k hk
    rcases lt_trichotomy i k with hik | rfl | hki
    · exact hdrop 1 le_rfl (h3 i k hli hlk hik)
    · rw [commutatorElement_self]
      exact one_mem _
    · rw [← commutatorElement_inv]
      exact inv_mem (hdrop 1 le_rfl (h3 k i hlk hli hki))
  have hH2 : ∀ ab ∈ coreP s, ∀ k ≤ ab.2,
      ⁅⁅coreElt s Z ab.1, coreElt s Z ab.2⁆, coreElt s Z k⁆ ∈
        Subgroup.closure (levE s Z 2) ⊔ lcs D 3 := by
    intro ab hab k hk
    obtain ⟨i, a, b, ka, kb, hdf, hl, hka, hkb, rfl⟩ := mem_coreP.mp hab
    obtain ⟨-, -, -, -, h1⟩ := hs.comm i a b hdf
    obtain ⟨-, kb', -, hkb', -, hst⟩ := h1 hl
    have e2 : kb' = kb := Option.some_inj.mp (hkb'.symm.trans hkb)
    rw [e2] at hst
    have hk' : k ≤ kb.val := hk
    show ⁅⁅coreElt s Z ka.val, coreElt s Z kb.val⁆, coreElt s Z k⁆ ∈ _
    rw [coreElt_eq hs Z hka, coreElt_eq hs Z hkb, ← hcomm i a b hdf]
    rcases coreElt_cases hs Z k with h0 | ⟨j, κ, hj, hκ, hjk⟩
    · rw [h0, commutatorElement_one_right]
      exact one_mem _
    · rw [hjk]
      exact hdrop 2 (by omega) (h4 i j κ hl hj (by omega))
  have hH3 : ∀ w, 2 ≤ w → ∀ x ∈ levE s Z w, ∀ k < s.ncore,
      ⁅x, coreElt s Z k⁆ ∈ Subgroup.closure (levE s Z (w + 1)) ⊔ lcs D (w + 2) := by
    intro w hw x hx k _
    obtain ⟨i, a, b, hdf, hl, rfl⟩ := mem_levE.mp hx
    rcases coreElt_cases hs Z k with h0 | ⟨j, κ, hj, hκ, hjk⟩
    · rw [h0, commutatorElement_one_right]
      exact one_mem _
    · rw [hjk]
      have h5' := h5 i j (by omega) (by simp [hj])
      rw [hl] at h5'
      have hres := hdrop (w + 1) (by omega) h5'
      rwa [show w + 1 + 1 = w + 2 by omega] at hres
  have htail := lie_lemma_tail s.ncore (coreElt s Z) (freeSet s Z) (coreP s) (levE s Z)
    hP hE1 hL2 hL0 hH1 hH2 hH3 N hN
  -- the term of level `lv j + 1` lies in the closure of the positions after `j`
  have htailcl : ∀ j : Fin m, lcs D (s.lv j + 1) ≤ cl ((List.ofFn Z).drop (j.val + 1)) := by
    intro j
    refine le_trans (htail (s.lv j + 1) (by omega)) ?_
    rw [Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_Ici, exists_prop] at hx
    obtain ⟨v, hv, hxv⟩ := hx
    obtain ⟨k, a, b, -, hlk, rfl⟩ := mem_levE.mp hxv
    refine mem_cl_drop_ofFn Z k ?_
    rcases Nat.lt_or_ge j.val k.val with hjk | hjk
    · omega
    · have hmono := hs.mono k j (Fin.le_def.mpr hjk)
      omega
  -- normal forms
  have hsurj : ∀ x : D, ∃ e : ℕ → ℕ, (∀ k, e k < p) ∧ x = nf (List.ofFn Z) e := by
    intro x
    refine nf_surj p hp (List.ofFn Z) ?_ ?_ x ?_
    · intro i hi
      have him : i < m := lt_of_lt_of_eq hi List.length_ofFn
      simp only [List.getElem_ofFn]
      exact h2 ⟨i, him⟩
    · intro i j hij hj
      have hjm : j < m := lt_of_lt_of_eq hj List.length_ofFn
      have him : i < m := lt_trans hij hjm
      simp only [List.getElem_ofFn]
      have hc : Z ⟨i, him⟩ * Z ⟨j, hjm⟩ * (Z ⟨i, him⟩)⁻¹ =
          ⁅Z ⟨i, him⟩, Z ⟨j, hjm⟩⁆ * Z ⟨j, hjm⟩ := by
        simp only [commutatorElement_def]
        group
      rw [hc]
      refine mul_mem ?_ (mem_cl_drop_ofFn Z ⟨j, hjm⟩ (show i + 1 ≤ j by omega))
      exact cl_drop_mono (List.ofFn Z) (show i + 1 ≤ j + 1 by omega)
        (htailcl ⟨j, hjm⟩ (commElem_mem_lcs_succ' (Z ⟨i, him⟩) (hlv ⟨j, hjm⟩)))
    · have hle : Subgroup.closure (Set.range Z) ≤ cl (List.ofFn Z) := by
        rw [Subgroup.closure_le]
        rintro y ⟨i, rfl⟩
        have hi := mem_cl_drop_ofFn Z (n := 0) i (Nat.zero_le _)
        rwa [List.drop_zero] at hi
      rw [hgen] at hle
      exact hle (Subgroup.mem_top x)
  have hF : Function.Surjective (fun f : Fin m → Fin p =>
      nf (List.ofFn Z) (fun k => if h : k < m then ((f ⟨k, h⟩ : Fin p) : ℕ) else 0)) := by
    intro x
    obtain ⟨e, he, rfl⟩ := hsurj x
    refine ⟨fun k => ⟨e k.val, he k.val⟩, ?_⟩
    apply nf_congr
    intro k hk
    have hkm : k < m := lt_of_lt_of_eq hk List.length_ofFn
    simp [hkm]
  have hc := Nat.card_le_card_of_surjective _ hF
  simpa only [Nat.card_fun, Nat.card_fin] using hc

end RigidityAux

section Diag

variable {G G' : Type u} [Group G] [Group G'] {m : ℕ}

/-- The subgroup of `G × G'` generated by the paired generators. -/
abbrev diagSub (X : Fin m → G) (X' : Fin m → G') : Subgroup (G × G') :=
  Subgroup.closure (Set.range fun i => (X i, X' i))

/-- The paired generators, as elements of `diagSub`. -/
def diagGen (X : Fin m → G) (X' : Fin m → G') (i : Fin m) : diagSub X X' :=
  ⟨(X i, X' i), Subgroup.subset_closure ⟨i, rfl⟩⟩

/-- The first projection on `diagSub`. -/
def diagFst (X : Fin m → G) (X' : Fin m → G') : diagSub X X' →* G :=
  (MonoidHom.fst G G').comp (diagSub X X').subtype

/-- The second projection on `diagSub`. -/
def diagSnd (X : Fin m → G) (X' : Fin m → G') : diagSub X X' →* G' :=
  (MonoidHom.snd G G').comp (diagSub X X').subtype

lemma diagFst_gen (X : Fin m → G) (X' : Fin m → G') (i : Fin m) :
    diagFst X X' (diagGen X X' i) = X i := rfl

lemma diagSnd_gen (X : Fin m → G) (X' : Fin m → G') (i : Fin m) :
    diagSnd X X' (diagGen X X' i) = X' i := rfl

lemma diag_ext (X : Fin m → G) (X' : Fin m → G') {x y : diagSub X X'}
    (h1 : diagFst X X' x = diagFst X X' y) (h2 : diagSnd X X' x = diagSnd X X' y) : x = y :=
  Subtype.ext (Prod.ext h1 h2)

lemma diagGen_closure (X : Fin m → G) (X' : Fin m → G') :
    Subgroup.closure (Set.range (diagGen X X')) = ⊤ := by
  have hpre : Set.range (diagGen X X') =
      ((↑) : diagSub X X' → G × G') ⁻¹' (Set.range fun i => (X i, X' i)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact Set.mem_preimage.mpr ⟨i, rfl⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, Subtype.ext hi⟩
  rw [hpre]
  exact Subgroup.closure_closure_coe_preimage

lemma diagFst_surj (X : Fin m → G) (X' : Fin m → G')
    (hX : Subgroup.closure (Set.range X) = ⊤) : Function.Surjective (diagFst X X') := by
  intro y
  have hy : y ∈ (diagSub X X').map (MonoidHom.fst G G') := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    have hr : (⇑(MonoidHom.fst G G') ∘ fun i => (X i, X' i)) = X := rfl
    rw [hr, hX]
    exact Subgroup.mem_top y
  obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hy
  exact ⟨⟨z, hz⟩, rfl⟩

lemma diagSnd_surj (X : Fin m → G) (X' : Fin m → G')
    (hX : Subgroup.closure (Set.range X') = ⊤) : Function.Surjective (diagSnd X X') := by
  intro y
  have hy : y ∈ (diagSub X X').map (MonoidHom.snd G G') := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    have hr : (⇑(MonoidHom.snd G G') ∘ fun i => (X i, X' i)) = X' := rfl
    rw [hr, hX]
    exact Subgroup.mem_top y
  obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hy
  exact ⟨⟨z, hz⟩, rfl⟩

/-- The paired subgroup of two realisations of the same code has at most `p ^ m` elements. -/
theorem diag_card_le {p : ℕ} (hp : 0 < p) [Group.IsNilpotent G] [Group.IsNilpotent G']
    (X : Fin m → G) (X' : Fin m → G') (c : Code p m) (h : Realizes X c) (h' : Realizes X' c) :
    Nat.card (diagSub X X') ≤ p ^ m := by
  obtain ⟨-, -, hpow, hcomm, h2, h3, h4, h5⟩ := h
  obtain ⟨-, -, hpow', hcomm', h2', h3', h4', h5'⟩ := h'
  have hmap : (List.ofFn (diagGen X X')).map (diagFst X X') = List.ofFn X := by
    rw [List.map_ofFn]
    rfl
  have hmap' : (List.ofFn (diagGen X X')).map (diagSnd X X') = List.ofFn X' := by
    rw [List.map_ofFn]
    rfl
  have hcl : ∀ (x : diagSub X X') (n : ℕ) (e : ℕ → ℕ),
      diagFst X X' x = nf ((List.ofFn X).drop n) e →
      diagSnd X X' x = nf ((List.ofFn X').drop n) e →
      x ∈ cl ((List.ofFn (diagGen X X')).drop n) := by
    intro x n e e1 e2
    have hx : x = nf ((List.ofFn (diagGen X X')).drop n) e := by
      apply diag_ext X X'
      · rw [e1, nf_map, List.map_drop, hmap]
      · rw [e2, nf_map, List.map_drop, hmap']
    rw [hx]
    exact nf_mem _ _
  refine card_le_of_code hp c.1.1 c.1.2 (diagGen X X') (diagGen_closure X X') ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Subgroup.nilpotent_iff_lowerCentralSeries.mp inferInstance
  · intro i hd h0
    apply diag_ext X X'
    · simp only [map_pow, diagFst_gen]
      exact hpow i hd h0
    · simp only [map_pow, diagSnd_gen]
      exact hpow' i hd h0
  · intro i a b hd
    apply diag_ext X X'
    · simp only [map_commutatorElement, diagFst_gen]
      exact hcomm i a b hd
    · simp only [map_commutatorElement, diagSnd_gen]
      exact hcomm' i a b hd
  · intro i
    apply hcl
    · simp only [map_pow, diagFst_gen]
      exact h2 i
    · simp only [map_pow, diagSnd_gen]
      exact h2' i
  · intro i k hi hk hik
    apply hcl
    · simp only [map_commutatorElement, diagFst_gen]
      exact h3 i k hi hk hik
    · simp only [map_commutatorElement, diagSnd_gen]
      exact h3' i k hi hk hik
  · intro i k κ hi hk hκ
    apply hcl
    · simp only [map_commutatorElement, diagFst_gen]
      exact h4 i k κ hi hk hκ
    · simp only [map_commutatorElement, diagSnd_gen]
      exact h4' i k κ hi hk hκ
  · intro i k hi hk
    apply hcl
    · simp only [map_commutatorElement, diagFst_gen]
      exact h5 i k hi hk
    · simp only [map_commutatorElement, diagSnd_gen]
      exact h5' i k hi hk

end Diag

/-- Theorem R: two finite groups realising the same code are isomorphic. -/
theorem rigidity {p m : Nat} (hp : p.Prime) {G G' : Type u} [Group G] [Group G'] [Finite G]
    [Finite G'] (X : Fin m -> G) (X' : Fin m -> G') (c : Code p m) (h : Realizes X c)
    (h' : Realizes X' c) : Nonempty (G ≃* G') := by
  have hR := h
  have hR' := h'
  obtain ⟨hcard, hgen, -⟩ := hR
  obtain ⟨hcard', hgen', -⟩ := hR'
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent G := (IsPGroup.of_card hcard).isNilpotent
  have : Group.IsNilpotent G' := (IsPGroup.of_card hcard').isNilpotent
  have hK := diag_card_le hp.pos X X' c h h'
  have hb1 : Function.Bijective (diagFst X X') :=
    (diagFst_surj X X' hgen).bijective_of_nat_card_le (by rw [hcard]; exact hK)
  have hb2 : Function.Bijective (diagSnd X X') :=
    (diagSnd_surj X X' hgen').bijective_of_nat_card_le (by rw [hcard']; exact hK)
  exact ⟨(MulEquiv.ofBijective (diagFst X X') hb1).symm.trans
    (MulEquiv.ofBijective (diagSnd X X') hb2)⟩

end OMA.SimsLite


-- ===== Existence =====
/-! Theorem E (existence): every group of order `p ^ m` realises some code.

Construction (0-based levels). Layer `w` is the greedy fold `layer` of a candidate list
`cands w` relative to `lcs G (w + 1)`: each candidate `c` contributes the chain
`c, c ^ p, c ^ (p ^ 2), ...` of length `log_p [K ⊔ ⟨c⟩ : K]`, where `K` is the closure of the
later candidates together with `lcs G (w + 1)`. The final list is `full m`, the concatenation of
the layers `0, ..., m - 1`; entries carry their level, definition, core index and step.
* `cands 0`: all elements of `G` (free), then the core `u (t - 1), ..., u 0`;
* `cands 1`: blocks `β = t - 1, ..., 1`, block `β` being `⁅u a, u β⁆` for `a < β`;
* `cands (w + 2)`: `⁅y, u b⁆` for every entry `y` of layer `w + 1` and every `b < t`.
The list invariants are collected in `LGood`; `realizes_of_good` turns them into a code. -/

namespace OMA.SimsLite

open scoped commutatorElement

universe u

/-! ## Tagged positions -/

section Ent

/-- A tagged position: element, level, definition, core index and step. -/
structure Ent (G : Type u) where
  g : G
  lv : ℕ
  df : Option (Option (ℕ × ℕ))
  ci : Option ℕ
  st : ℕ

variable {G : Type u} [Group G]

/-- The default entry, used by the total accessor `ent`. -/
def Ent.dft : Ent G := ⟨1, 0, none, none, 0⟩

/-- Total accessor for lists of entries. -/
def ent (L : List (Ent G)) (i : ℕ) : Ent G := (L[i]?).getD Ent.dft

lemma ent_eq (L : List (Ent G)) {i : ℕ} (h : i < L.length) : ent L i = L[i] := by
  unfold ent
  rw [List.getElem?_eq_getElem h]
  rfl

lemma ent_append_left (L M : List (Ent G)) {i : ℕ} (h : i < L.length) :
    ent (L ++ M) i = ent L i := by
  unfold ent
  rw [List.getElem?_append_left h]

lemma ent_append_right (L M : List (Ent G)) {i : ℕ} (h : L.length ≤ i) :
    ent (L ++ M) i = ent M (i - L.length) := by
  unfold ent
  rw [List.getElem?_append_right h]

lemma ent_mem (L : List (Ent G)) {i : ℕ} (h : i < L.length) : ent L i ∈ L := by
  rw [ent_eq L h]
  exact List.getElem_mem h

lemma exists_ent_of_mem {L : List (Ent G)} {e : Ent G} (h : e ∈ L) :
    ∃ i < L.length, ent L i = e := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i, hi, ent_eq L hi⟩

lemma cl_append (l l' : List G) : cl (l ++ l') = cl l ⊔ cl l' := by
  simp only [cl_def]
  rw [← Subgroup.closure_union]
  congr 1
  ext x
  simp

lemma cl_cons (x : G) (l : List G) : cl (x :: l) = Subgroup.zpowers x ⊔ cl l := by
  simp only [cl_def]
  rw [Subgroup.zpowers_eq_closure, ← Subgroup.closure_union]
  congr 1
  ext y
  simp

lemma cl_nil : cl ([] : List G) = ⊥ := by
  rw [cl_def, eq_bot_iff, Subgroup.closure_le]
  intro x hx
  simp at hx
lemma mem_sup_mid {A B N : Subgroup G} {x : G} (h : x ∈ B ⊔ N) : x ∈ A ⊔ B ⊔ N :=
  (sup_le_sup_right (le_sup_right : B ≤ A ⊔ B) N) h

lemma cl_le_of_forall {l : List G} {H : Subgroup G} (h : ∀ x ∈ l, x ∈ H) : cl l ≤ H := by
  rw [cl_def, Subgroup.closure_le]
  exact fun x hx => h x hx

end Ent

/-! ## Greedy chains and layers (Lemma G) -/

section Greedy

variable {G : Type u} [Group G]

/-- Chain length of `x` over `K`: `log_p [K ⊔ ⟨x⟩ : K]`. -/
noncomputable def clen (p : ℕ) (K : Subgroup G) (x : G) : ℕ :=
  Nat.log p (K.relIndex (K ⊔ Subgroup.zpowers x))

/-- The chain `c, c ^ p, ..., c ^ (p ^ (n - 1))`; non-initial entries are powers. -/
def chainE (p n : ℕ) (c : Ent G) : List (Ent G) :=
  (List.range n).map fun e => if e = 0 then c else ⟨c.g ^ (p ^ e), c.lv, some none, none, c.st⟩

/-- The greedy layer: the chain of each candidate is taken over the closure of the later
candidates together with `N`. -/
noncomputable def layer (p : ℕ) (N : Subgroup G) : List (Ent G) → List (Ent G)
  | [] => []
  | c :: C => chainE p (clen p (cl (C.map Ent.g) ⊔ N) c.g) c ++ layer p N C

@[simp] lemma layer_nil (p : ℕ) (N : Subgroup G) : layer p N ([] : List (Ent G)) = [] := rfl

lemma layer_cons (p : ℕ) (N : Subgroup G) (c : Ent G) (C : List (Ent G)) :
    layer p N (c :: C) = chainE p (clen p (cl (C.map Ent.g) ⊔ N) c.g) c ++ layer p N C := rfl

lemma chainE_zero (p : ℕ) (c : Ent G) : chainE p 0 c = [] := rfl

lemma length_chainE (p n : ℕ) (c : Ent G) : (chainE p n c).length = n := by
  simp [chainE]

lemma ent_chainE (p n : ℕ) (c : Ent G) {e : ℕ} (he : e < n) :
    ent (chainE p n c) e = if e = 0 then c else ⟨c.g ^ (p ^ e), c.lv, some none, none, c.st⟩ := by
  rw [ent_eq (chainE p n c) (by rw [length_chainE]; exact he)]
  simp [chainE]

lemma g_ent_chainE (p n : ℕ) (c : Ent G) {e : ℕ} (he : e < n) :
    (ent (chainE p n c) e).g = c.g ^ (p ^ e) := by
  rw [ent_chainE p n c he]
  by_cases h : e = 0
  · rw [if_pos h, h, pow_zero, pow_one]
  · rw [if_neg h]

lemma head_mem_chainE (p : ℕ) {n : ℕ} (hn : 0 < n) (c : Ent G) : c ∈ chainE p n c := by
  have h := ent_mem (chainE p n c) (i := 0) (by rw [length_chainE]; exact hn)
  rwa [ent_chainE p n c hn, if_pos rfl] at h

lemma cl_chainE (p : ℕ) {n : ℕ} (hn : 0 < n) (c : Ent G) :
    cl ((chainE p n c).map Ent.g) = Subgroup.zpowers c.g := by
  apply le_antisymm
  · refine cl_le_of_forall fun y hy => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    obtain ⟨j, hj, rfl⟩ := exists_ent_of_mem he
    rw [length_chainE] at hj
    rw [g_ent_chainE p n c hj]
    exact pow_mem (Subgroup.mem_zpowers _) _
  · rw [Subgroup.zpowers_le]
    exact mem_cl_of_mem (List.mem_map.mpr ⟨c, head_mem_chainE p hn c, rfl⟩)

/-- `layer p N C` is a suffix of `layer p N (A ++ C)`. -/
lemma layer_append (p : ℕ) (N : Subgroup G) (A C : List (Ent G)) :
    ∃ P, layer p N (A ++ C) = P ++ layer p N C := by
  induction A with
  | nil => exact ⟨[], rfl⟩
  | cons a A ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨chainE p (clen p (cl ((A ++ C).map Ent.g) ⊔ N) a.g) a ++ P, ?_⟩
    rw [List.cons_append, layer_cons, hP, List.append_assoc]

/-- Every entry of a layer is a candidate or a power entry derived from one. -/
lemma layer_src (p : ℕ) (N : Subgroup G) (C : List (Ent G)) :
    ∀ e ∈ layer p N C, ∃ c ∈ C, ∃ k : ℕ, e.g = c.g ^ k ∧ e.lv = c.lv ∧ e.st = c.st ∧
      (e = c ∨ (e.df = some none ∧ e.ci = none)) := by
  induction C with
  | nil => intro e he; simp at he
  | cons c C ih =>
    intro e he
    rw [layer_cons, List.mem_append] at he
    rcases he with he | he
    · simp only [chainE, List.mem_map, List.mem_range] at he
      obtain ⟨j, -, rfl⟩ := he
      refine ⟨c, List.mem_cons_self, ?_⟩
      by_cases hj : j = 0
      · rw [if_pos hj]
        exact ⟨1, (pow_one _).symm, rfl, rfl, Or.inl rfl⟩
      · rw [if_neg hj]
        exact ⟨p ^ j, rfl, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
    · obtain ⟨c', hc', k, h1, h2, h3, h4⟩ := ih e he
      exact ⟨c', List.mem_cons_of_mem _ hc', k, h1, h2, h3, h4⟩

/-- Power entries of a layer follow the previous entry of the same chain. -/
lemma layer_pow (p : ℕ) (N : Subgroup G) (C : List (Ent G)) (hC : ∀ c ∈ C, c.df ≠ some none) :
    ∀ r < (layer p N C).length, (ent (layer p N C) r).df = some none →
      0 < r ∧ (ent (layer p N C) (r - 1)).lv = (ent (layer p N C) r).lv ∧
      (ent (layer p N C) (r - 1)).st = (ent (layer p N C) r).st ∧
      (ent (layer p N C) r).g = (ent (layer p N C) (r - 1)).g ^ p := by
  induction C with
  | nil => intro r hr; simp at hr
  | cons c C ih =>
    intro r hr hdf
    have hC' : ∀ c ∈ C, c.df ≠ some none := fun c' hc' => hC c' (List.mem_cons_of_mem _ hc')
    rw [layer_cons] at hr hdf ⊢
    set n := clen p (cl (C.map Ent.g) ⊔ N) c.g with hn
    have hlen : (chainE p n c).length = n := length_chainE p n c
    rw [List.length_append, hlen] at hr
    by_cases hrn : r < n
    · rw [ent_append_left (chainE p n c) (layer p N C) (by rw [hlen]; exact hrn),
        ent_chainE p n c hrn] at hdf
      have hr0 : r ≠ 0 := by
        intro h0
        rw [if_pos h0] at hdf
        exact hC c List.mem_cons_self hdf
      have hr1 : r - 1 < n := by omega
      rw [ent_append_left (chainE p n c) (layer p N C) (by rw [hlen]; exact hr1),
        ent_append_left (chainE p n c) (layer p N C) (by rw [hlen]; exact hrn),
        ent_chainE p n c hr1, ent_chainE p n c hrn, if_neg hr0]
      refine ⟨Nat.pos_of_ne_zero hr0, ?_, ?_, ?_⟩
      · split_ifs <;> rfl
      · split_ifs <;> rfl
      · split_ifs with h1
        · have h2 : r = 1 := by omega
          subst h2
          show c.g ^ p ^ 1 = c.g ^ p
          rw [pow_one]
        · show c.g ^ p ^ r = (c.g ^ p ^ (r - 1)) ^ p
          rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    · push_neg at hrn
      rw [ent_append_right (chainE p n c) (layer p N C) (by rw [hlen]; exact hrn), hlen] at hdf
      have hr' : r - n < (layer p N C).length := by omega
      obtain ⟨h0, h1, h2, h3⟩ := ih hC' (r - n) hr' hdf
      have e1 : r - 1 - n = r - n - 1 := by omega
      rw [ent_append_right (chainE p n c) (layer p N C) (i := r) (by rw [hlen]; exact hrn),
        ent_append_right (chainE p n c) (layer p N C) (i := r - 1) (by rw [hlen]; omega), hlen, e1]
      exact ⟨by omega, h1, h2, h3⟩

/-- Subgroups between `lcs G (w + 1)` and `lcs G w` given by candidates are normal. -/
lemma normal_K (w : ℕ) (C : List (Ent G)) (hC : ∀ c ∈ C, c.g ∈ lcs G w) :
    (cl (C.map Ent.g) ⊔ lcs G (w + 1)).Normal := by
  refine normal_of_sandwich (n := w) le_sup_right
    (sup_le (cl_le_of_forall fun x hx => ?_) (lcs_antitone (Nat.le_succ w)))
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  exact hC c hc

variable [Finite G] {p m : ℕ}

/-- G1: chain lengths are exact `p`-power indices. -/
lemma clen_spec (hp : p.Prime) (hG : Nat.card G = p ^ m) (K : Subgroup G) [K.Normal] (x : G) :
    p ^ clen p K x = K.relIndex (K ⊔ Subgroup.zpowers x) ∧ x ^ (p ^ clen p K x) ∈ K ∧
      (clen p K x = 0 → x ∈ K) := by
  have hdvd : K.relIndex (K ⊔ Subgroup.zpowers x) ∣ p ^ m := by
    rw [← hG]
    exact (Subgroup.relIndex_dvd_card K _).trans (Subgroup.card_subgroup_dvd_card _)
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hclen : clen p K x = a := by
    rw [clen, ha, Nat.log_pow hp.one_lt]
  rw [hclen, ← ha]
  refine ⟨rfl, Subgroup.pow_relIndex_mem K (Subgroup.mem_sup_right (Subgroup.mem_zpowers x)), ?_⟩
  intro h0
  rw [h0, pow_zero, Subgroup.relIndex_eq_one] at ha
  exact ha (Subgroup.mem_sup_right (Subgroup.mem_zpowers x))

/-- Y3: a layer generates the same subgroup as its candidates, modulo `lcs G (w + 1)`. -/
lemma layer_sup (hp : p.Prime) (hG : Nat.card G = p ^ m) (w : ℕ) (C : List (Ent G))
    (hC : ∀ c ∈ C, c.g ∈ lcs G w) :
    cl ((layer p (lcs G (w + 1)) C).map Ent.g) ⊔ lcs G (w + 1) =
      cl (C.map Ent.g) ⊔ lcs G (w + 1) := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    have hC' : ∀ d ∈ C, d.g ∈ lcs G w := fun d hd => hC d (List.mem_cons_of_mem _ hd)
    haveI := normal_K w C hC'
    have e1 : cl ((layer p (lcs G (w + 1)) (c :: C)).map Ent.g) ⊔ lcs G (w + 1) =
        cl ((chainE p (clen p (cl (C.map Ent.g) ⊔ lcs G (w + 1)) c.g) c).map Ent.g) ⊔
          (cl (C.map Ent.g) ⊔ lcs G (w + 1)) := by
      rw [layer_cons, List.map_append, cl_append, sup_assoc, ih hC']
    have e2 : cl ((c :: C).map Ent.g) ⊔ lcs G (w + 1) =
        Subgroup.zpowers c.g ⊔ (cl (C.map Ent.g) ⊔ lcs G (w + 1)) := by
      rw [List.map_cons, cl_cons, sup_assoc]
    rw [e1, e2]
    obtain ⟨-, -, h3⟩ := clen_spec hp hG (cl (C.map Ent.g) ⊔ lcs G (w + 1)) c.g
    rcases Nat.eq_zero_or_pos (clen p (cl (C.map Ent.g) ⊔ lcs G (w + 1)) c.g) with h0 | h0
    · rw [sup_eq_right.mpr (Subgroup.zpowers_le.mpr (h3 h0)), h0, chainE_zero, List.map_nil,
        cl_nil, bot_sup_eq]
    · rw [cl_chainE p h0 c]

/-- Y4: the length of a layer is the `p`-logarithm of the index it covers. -/
lemma layer_card (hp : p.Prime) (hG : Nat.card G = p ^ m) (w : ℕ) (C : List (Ent G))
    (hC : ∀ c ∈ C, c.g ∈ lcs G w) :
    p ^ (layer p (lcs G (w + 1)) C).length =
      (lcs G (w + 1)).relIndex (cl (C.map Ent.g) ⊔ lcs G (w + 1)) := by
  induction C with
  | nil =>
    rw [layer_nil, List.length_nil, pow_zero, List.map_nil, cl_nil, bot_sup_eq,
      Subgroup.relIndex_self]
  | cons c C ih =>
    have hC' : ∀ d ∈ C, d.g ∈ lcs G w := fun d hd => hC d (List.mem_cons_of_mem _ hd)
    haveI := normal_K w C hC'
    obtain ⟨h1, -, -⟩ := clen_spec hp hG (cl (C.map Ent.g) ⊔ lcs G (w + 1)) c.g
    rw [layer_cons, List.length_append, length_chainE, pow_add, h1, ih hC', mul_comm,
      Subgroup.relIndex_mul_relIndex _ _ _ le_sup_right le_sup_left]
    congr 1
    rw [List.map_cons, cl_cons]
    ac_rfl

/-- Y2: `p`-th powers of layer entries lie in the later entries modulo `lcs G (w + 1)`. -/
lemma layer_powrel (hp : p.Prime) (hG : Nat.card G = p ^ m) (w : ℕ) (C : List (Ent G))
    (hC : ∀ c ∈ C, c.g ∈ lcs G w) :
    ∀ r < (layer p (lcs G (w + 1)) C).length,
      (ent (layer p (lcs G (w + 1)) C) r).g ^ p ∈
        cl (((layer p (lcs G (w + 1)) C).map Ent.g).drop (r + 1)) ⊔ lcs G (w + 1) := by
  induction C with
  | nil => intro r hr; simp at hr
  | cons c C ih =>
    intro r hr
    have hC' : ∀ d ∈ C, d.g ∈ lcs G w := fun d hd => hC d (List.mem_cons_of_mem _ hd)
    haveI := normal_K w C hC'
    obtain ⟨-, h2, -⟩ := clen_spec hp hG (cl (C.map Ent.g) ⊔ lcs G (w + 1)) c.g
    rw [layer_cons] at hr ⊢
    set n := clen p (cl (C.map Ent.g) ⊔ lcs G (w + 1)) c.g with hn
    have hlen : (chainE p n c).length = n := length_chainE p n c
    rw [List.length_append, hlen] at hr
    have hdrop : cl (((chainE p n c ++ layer p (lcs G (w + 1)) C).map Ent.g).drop (r + 1)) =
        cl (((chainE p n c).map Ent.g).drop (r + 1)) ⊔
          cl (((layer p (lcs G (w + 1)) C).map Ent.g).drop (r + 1 - n)) := by
      rw [List.map_append, List.drop_append, cl_append, List.length_map, hlen]
    rw [hdrop]
    by_cases hrn : r < n
    · rw [ent_append_left (chainE p n c) _ (by rw [hlen]; exact hrn), g_ent_chainE p n c hrn,
        ← pow_mul, ← pow_succ]
      rcases Nat.lt_or_ge (r + 1) n with hr1 | hr1
      · refine Subgroup.mem_sup_left (Subgroup.mem_sup_left (mem_cl_of_mem ?_))
        have hl : r + 1 < ((chainE p n c).map Ent.g).length := by
          rw [List.length_map, hlen]; exact hr1
        have hm := getElem_mem_drop ((chainE p n c).map Ent.g) (le_refl (r + 1)) hl
        rw [List.getElem_map, ← ent_eq (chainE p n c) (by rw [hlen]; exact hr1),
          g_ent_chainE p n c hr1] at hm
        exact hm
      · have hrn1 : r + 1 = n := by omega
        rw [hrn1, Nat.sub_self, List.drop_zero]
        have h' : c.g ^ p ^ n ∈ cl ((layer p (lcs G (w + 1)) C).map Ent.g) ⊔ lcs G (w + 1) := by
          rw [layer_sup hp hG w C hC']
          exact h2
        exact mem_sup_mid h'
    · push_neg at hrn
      have hr' : r - n < (layer p (lcs G (w + 1)) C).length := by omega
      rw [ent_append_right (chainE p n c) _ (by rw [hlen]; exact hrn), hlen]
      have h' := ih hC' (r - n) hr'
      rw [show r - n + 1 = r + 1 - n by omega] at h'
      exact mem_sup_mid h'

/-- Y5 (head form): a candidate outside the closure of the later ones keeps its head. -/
lemma layer_mem_head (hp : p.Prime) (hG : Nat.card G = p ^ m) (w : ℕ) (A C : List (Ent G))
    (c : Ent G) (hC : ∀ x ∈ A ++ c :: C, x.g ∈ lcs G w)
    (hc : c.g ∉ cl (C.map Ent.g) ⊔ lcs G (w + 1)) :
    c ∈ layer p (lcs G (w + 1)) (A ++ c :: C) := by
  obtain ⟨P, hP⟩ := layer_append p (lcs G (w + 1)) A (c :: C)
  rw [hP, layer_cons]
  have hC' : ∀ x ∈ C, x.g ∈ lcs G w := fun x hx =>
    hC x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  haveI := normal_K w C hC'
  obtain ⟨-, -, h3⟩ := clen_spec hp hG (cl (C.map Ent.g) ⊔ lcs G (w + 1)) c.g
  have hpos : 0 < clen p (cl (C.map Ent.g) ⊔ lcs G (w + 1)) c.g :=
    Nat.pos_of_ne_zero fun h => hc (h3 h)
  exact List.mem_append_right _ (List.mem_append_left _ (head_mem_chainE p hpos c))

/-- Y5 (block form): if a block enlarges the closure, one of its heads survives. -/
lemma layer_head_of_ne (hp : p.Prime) (hG : Nat.card G = p ^ m) (w : ℕ) (B C : List (Ent G))
    (hC : ∀ x ∈ B ++ C, x.g ∈ lcs G w)
    (hne : cl ((B ++ C).map Ent.g) ⊔ lcs G (w + 1) ≠ cl (C.map Ent.g) ⊔ lcs G (w + 1)) :
    ∃ c ∈ B, c ∈ layer p (lcs G (w + 1)) (B ++ C) := by
  induction B with
  | nil => exact (hne rfl).elim
  | cons b B ih =>
    have hC' : ∀ x ∈ B ++ C, x.g ∈ lcs G w := fun x hx => hC x (List.mem_cons_of_mem _ hx)
    haveI := normal_K w (B ++ C) hC'
    obtain ⟨-, -, h3⟩ := clen_spec hp hG (cl ((B ++ C).map Ent.g) ⊔ lcs G (w + 1)) b.g
    rw [List.cons_append, layer_cons]
    by_cases h0 : clen p (cl ((B ++ C).map Ent.g) ⊔ lcs G (w + 1)) b.g = 0
    · have e : cl ((b :: B ++ C).map Ent.g) ⊔ lcs G (w + 1) =
          cl ((B ++ C).map Ent.g) ⊔ lcs G (w + 1) := by
        rw [List.cons_append, List.map_cons, cl_cons, sup_assoc]
        exact sup_eq_right.mpr (Subgroup.zpowers_le.mpr (h3 h0))
      obtain ⟨c, hcB, hcl⟩ := ih hC' fun h => hne (e.trans h)
      exact ⟨c, List.mem_cons_of_mem _ hcB, List.mem_append_right _ hcl⟩
    · exact ⟨b, List.mem_cons_self,
        List.mem_append_left _ (head_mem_chainE p (Nat.pos_of_ne_zero h0) b)⟩

/-- Lemma K: a group of order `p ^ m` has `lcs G m = ⊥`. -/
lemma lcs_eq_bot_of_card (hp : p.Prime) (hG : Nat.card G = p ^ m) : lcs G m = ⊥ := by
  haveI := Fact.mk hp
  have hnil : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  obtain ⟨N, hN⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hnil
  have hN' : lcs G N = ⊥ := hN
  have key : ∀ w, lcs G w = ⊥ ∨ Nat.card (lcs G w) * p ^ w ≤ p ^ m := by
    intro w
    induction w with
    | zero =>
      right
      rw [lcs_zero, pow_zero, mul_one, Subgroup.card_top, hG]
    | succ w ih =>
      by_cases hb : lcs G (w + 1) = ⊥
      · exact Or.inl hb
      · right
        rcases ih with ih | ih
        · have h := lcs_antitone (D := G) (Nat.le_succ w)
          rw [ih] at h
          exact absurd (le_bot_iff.mp h) hb
        · have hlt : lcs G (w + 1) ≠ lcs G w := by
            intro heq
            have hconst : ∀ k, lcs G (w + k) = lcs G w := by
              intro k
              induction k with
              | zero => rfl
              | succ k ihk => rw [← Nat.add_assoc, lcs_succ, ihk, ← lcs_succ, heq]
            apply hb
            rw [heq, ← hconst N]
            have h := lcs_antitone (D := G) (Nat.le_add_left N w)
            rw [hN'] at h
            exact le_bot_iff.mp h
          have hdvd : (lcs G (w + 1)).relIndex (lcs G w) ∣ p ^ m := by
            rw [← hG]
            exact (Subgroup.relIndex_dvd_card _ _).trans (Subgroup.card_subgroup_dvd_card _)
          obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp).mp hdvd
          have ha1 : a ≠ 0 := by
            intro h0
            rw [h0, pow_zero, Subgroup.relIndex_eq_one] at ha
            exact hlt (le_antisymm (lcs_antitone (Nat.le_succ w)) ha)
          have hmul := Subgroup.relIndex_mul_relIndex ⊥ (lcs G (w + 1)) (lcs G w) bot_le
            (lcs_antitone (Nat.le_succ w))
          rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, ha] at hmul
          calc Nat.card (lcs G (w + 1)) * p ^ (w + 1)
              = Nat.card (lcs G (w + 1)) * p * p ^ w := by ring
            _ ≤ Nat.card (lcs G (w + 1)) * p ^ a * p ^ w := by
              gcongr
              exact Nat.le_self_pow ha1 p
            _ = Nat.card (lcs G w) * p ^ w := by rw [hmul]
            _ ≤ p ^ m := ih
  rcases key m with h | h
  · exact h
  · have hpos : 0 < p ^ m := pow_pos hp.pos m
    have h1 : Nat.card (lcs G m) ≤ 1 :=
      Nat.le_of_mul_le_mul_right (by rw [one_mul]; exact h) hpos
    exact Subgroup.eq_bot_of_card_le _ h1

end Greedy

/-! ## Shapes: suffix cuts -/

section ShapeCut

lemma Shape.start_le {m : ℕ} (s : Shape m) (w : ℕ) : s.start w ≤ m := by
  have h := Nat.card_le_card_of_injective (Subtype.val : {i : Fin m // s.lv i < w} → Fin m)
    Subtype.val_injective
  rw [Nat.card_fin] at h
  exact h

/-- For a monotone shape, the positions of level `< w` are exactly those below `start w`. -/
lemma Shape.lt_start_iff {m : ℕ} (s : Shape m) (hmono : ∀ i j : Fin m, i ≤ j → s.lv i ≤ s.lv j)
    (w : ℕ) (i : Fin m) : i.val < s.start w ↔ s.lv i < w := by
  constructor
  · intro hi
    by_contra hcon
    have hlt : ∀ j : {j : Fin m // s.lv j < w}, j.1.val < i.val := by
      intro j
      by_contra h
      have h1 := hmono i j.1 (Fin.le_def.mpr (by omega))
      have h2 := j.2
      omega
    have hle := Nat.card_le_card_of_injective
      (fun j : {j : Fin m // s.lv j < w} => (⟨j.1.val, hlt j⟩ : Fin i.val))
      (fun a b hab => Subtype.ext (Fin.ext (by simpa using hab)))
    rw [Nat.card_fin] at hle
    have h' : s.start w ≤ i.val := hle
    omega
  · intro hi
    have hle := Nat.card_le_card_of_injective
      (fun j : Fin (i.val + 1) => (⟨⟨j.val, by have := j.isLt; have := i.isLt; omega⟩,
        lt_of_le_of_lt (hmono _ i (Fin.le_def.mpr (by have := j.isLt; show j.val ≤ i.val; omega)))
          hi⟩ : {j : Fin m // s.lv j < w}))
      (fun a b hab => Fin.ext (by simpa using hab))
    rw [Nat.card_fin] at hle
    have h' : i.val + 1 ≤ s.start w := hle
    omega

end ShapeCut

/-! ## From a layout to a code (exponents, R2 to R5) -/

section Layout

variable {G : Type u} [Group G]

open Classical in
/-- Normal-form exponents of `x` over `l`, when they exist. -/
noncomputable def nfE (p : ℕ) (l : List G) (x : G) : ℕ → ℕ :=
  if h : ∃ e : ℕ → ℕ, (∀ k, e k < p) ∧ x = nf l e then Classical.choose h else fun _ => 0

lemma nfE_lt {p : ℕ} (hp : 0 < p) (l : List G) (x : G) (k : ℕ) : nfE p l x k < p := by
  unfold nfE
  by_cases h : ∃ e : ℕ → ℕ, (∀ k, e k < p) ∧ x = nf l e
  · rw [dif_pos h]
    exact (Classical.choose_spec h).1 k
  · rw [dif_neg h]
    exact hp

lemma nfE_spec {p : ℕ} {l : List G} {x : G} (h : ∃ e : ℕ → ℕ, (∀ k, e k < p) ∧ x = nf l e) :
    x = nf l (nfE p l x) := by
  unfold nfE
  rw [dif_pos h]
  exact (Classical.choose_spec h).2

/-- Offset of the suffix used by the relation of kind `κ` at position `i`. -/
noncomputable def relOff {m : ℕ} (s : Shape m) (κ : Fin 4) (i : Fin m) : ℕ :=
  if κ.val = 0 then i.val + 1 else if κ.val = 1 then s.start 1 else if κ.val = 2 then s.start 2
  else s.start (s.lv i + 1)

/-- Left-hand side of the relation of kind `κ` for the pair `(i, k)`. -/
def relLhs {m : ℕ} (p : ℕ) (X : Fin m → G) (κ : Fin 4) (i k : Fin m) : G :=
  if κ.val = 0 then X i ^ p else ⁅X i, X k⁆

lemma relOff_zero {m : ℕ} (s : Shape m) (i : Fin m) : relOff s 0 i = i.val + 1 := rfl
lemma relOff_one {m : ℕ} (s : Shape m) (i : Fin m) : relOff s 1 i = s.start 1 := rfl
lemma relOff_two {m : ℕ} (s : Shape m) (i : Fin m) : relOff s 2 i = s.start 2 := rfl
lemma relOff_three {m : ℕ} (s : Shape m) (i : Fin m) : relOff s 3 i = s.start (s.lv i + 1) := rfl

lemma relLhs_zero {m : ℕ} (p : ℕ) (X : Fin m → G) (i k : Fin m) : relLhs p X 0 i k = X i ^ p :=
  rfl

lemma relLhs_pos {m : ℕ} (p : ℕ) (X : Fin m → G) (κ : Fin 4) (hκ : κ.val ≠ 0) (i k : Fin m) :
    relLhs p X κ i k = ⁅X i, X k⁆ :=
  if_neg hκ

/-- The code whose exponents are the chosen normal forms. -/
noncomputable def codeOf {p m : ℕ} (hp : 0 < p) (X : Fin m → G) (s : Shape m) (hs : s.Valid) :
    Code p m :=
  ⟨⟨s, hs⟩, fun q => ⟨nfE p ((List.ofFn X).drop (relOff s q.1.1 q.1.2.1))
    (relLhs p X q.1.1 q.1.2.1 q.1.2.2.1) (q.1.2.2.2.val - relOff s q.1.1 q.1.2.1),
    nfE_lt hp _ _ _⟩⟩

lemma codeOf_ex {p m : ℕ} (hp : 0 < p) (X : Fin m → G) (s : Shape m) (hs : s.Valid)
    (κ : Fin 4) (i k : Fin m) (j : ℕ) (hj : j < m) (hq : s.IdxP (κ, i, k, ⟨j, hj⟩)) :
    (codeOf hp X s hs).ex κ i k j =
      nfE p ((List.ofFn X).drop (relOff s κ i)) (relLhs p X κ i k) (j - relOff s κ i) := by
  have h : ∃ hj : j < m, (codeOf hp X s hs).1.1.IdxP (κ, i, k, ⟨j, hj⟩) := ⟨hj, hq⟩
  unfold Code.ex
  exact dif_pos h

/-- A tuple with a valid shape whose levels are compatible with the lower central series
realises a code; the exponents are read off from `nf_surj`. -/
theorem realizes_of_layout {p m : ℕ} (hp : 0 < p) (hG : Nat.card G = p ^ m) (X : Fin m → G)
    (s : Shape m) (hs : s.Valid)
    (hpowdef : ∀ i, s.df i = some none → ∀ h : 0 < i.val,
      X i = X ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ ^ p)
    (hcommdef : ∀ i a b, s.df i = some (some (a, b)) → X i = ⁅X a, X b⁆)
    (hmem : ∀ i, X i ∈ lcs G (s.lv i))
    (hspan : ∀ w, lcs G w ≤ cl ((List.ofFn X).drop (s.start w)))
    (hpow : ∀ i : Fin m, X i ^ p ∈ cl ((List.ofFn X).drop (i.val + 1))) :
    ∃ c : Code p m, Realizes X c := by
  have hcut := Shape.lt_start_iff s hs.mono
  have h2 : ∀ i (hi : i < (List.ofFn X).length),
      (List.ofFn X)[i] ^ p ∈ cl ((List.ofFn X).drop (i + 1)) := by
    intro i hi
    rw [List.getElem_ofFn]
    exact hpow ⟨i, by simpa using hi⟩
  have h3 : ∀ (g : G) j (hj : j < (List.ofFn X).length),
      g * (List.ofFn X)[j] * g⁻¹ * ((List.ofFn X)[j])⁻¹ ∈ cl ((List.ofFn X).drop (j + 1)) := by
    intro g j hj
    have hjm : j < m := by simpa using hj
    rw [List.getElem_ofFn]
    have hc : ⁅g, X ⟨j, hjm⟩⁆ ∈ lcs G (s.lv ⟨j, hjm⟩ + 1) := commElem_mem_lcs_succ' g (hmem _)
    rw [commutatorElement_def] at hc
    have hle : j + 1 ≤ s.start (s.lv ⟨j, hjm⟩ + 1) :=
      (hcut _ ⟨j, hjm⟩).mpr (Nat.lt_succ_self _)
    exact cl_drop_mono _ hle (hspan _ hc)
  have key : ∀ o, ∀ x ∈ cl ((List.ofFn X).drop o),
      ∃ e : ℕ → ℕ, (∀ k, e k < p) ∧ x = nf ((List.ofFn X).drop o) e := by
    intro o
    obtain ⟨hA, hB⟩ := suffix_hyps p (List.ofFn X) h2 h3 o
    exact nf_surj p hp _ hA hB
  have hlvj : ∀ (w j : ℕ) (hj : s.start w + j < m), w ≤ s.lv ⟨s.start w + j, hj⟩ := by
    intro w j hj
    by_contra hcon
    have h' : s.start w + j < s.start w := (hcut w ⟨s.start w + j, hj⟩).mpr (by omega)
    omega
  have hdl : ∀ o j, j < ((List.ofFn X).drop o).length → o + j < m := by
    intro o j hj
    simp at hj
    omega
  refine ⟨codeOf hp X s hs, hG, ?_, hpowdef, hcommdef, ?_, ?_, ?_, ?_⟩
  · have h0 : s.start 0 = 0 :=
      Nat.card_eq_zero.mpr (Or.inl ⟨fun x => absurd x.2 (Nat.not_lt_zero _)⟩)
    have h := hspan 0
    rw [h0, List.drop_zero, lcs_zero, top_le_iff] at h
    rw [← h, cl_def]
    congr 1
    ext x
    simp
  · intro i
    have hx := key (i.val + 1) _ (hpow i)
    refine (nfE_spec hx).trans (nf_congr _ _ _ fun j hj => ?_)
    have hj' : i.val + 1 + j < m := hdl _ j hj
    refine Eq.trans ?_ (codeOf_ex hp X s hs 0 i i _ hj'
      (Or.inl ⟨rfl, rfl, by show i.val < i.val + 1 + j; omega⟩)).symm
    rw [relOff_zero, relLhs_zero, Nat.add_sub_cancel_left]
  · intro i k hi hk hik
    change s.lv i = 0 at hi
    have hc : ⁅X i, X k⁆ ∈ lcs G 1 := by
      have := commElem_mem_lcs_succ (hmem i) (X k)
      rwa [hi] at this
    have hx := key (s.start 1) _ (hspan 1 hc)
    refine (nfE_spec hx).trans (nf_congr _ _ _ fun j hj => ?_)
    have hj' : s.start 1 + j < m := hdl _ j hj
    refine Eq.trans ?_ (codeOf_ex hp X s hs 1 i k _ hj'
      (Or.inr (Or.inl ⟨rfl, hi, hk, hik, hlvj 1 j hj'⟩))).symm
    rw [relOff_one, relLhs_pos p X 1 (by decide), Nat.add_sub_cancel_left]
  · intro i k κ hi hk hκ
    change s.lv i = 1 at hi
    have hc : ⁅X i, X k⁆ ∈ lcs G 2 := by
      have := commElem_mem_lcs_succ (hmem i) (X k)
      rwa [hi] at this
    have hx := key (s.start 2) _ (hspan 2 hc)
    refine (nfE_spec hx).trans (nf_congr _ _ _ fun j hj => ?_)
    have hj' : s.start 2 + j < m := hdl _ j hj
    refine Eq.trans ?_ (codeOf_ex hp X s hs 2 i k _ hj'
      (Or.inr (Or.inr (Or.inl ⟨rfl, hi, ⟨κ, hk, hκ⟩, hlvj 2 j hj'⟩)))).symm
    rw [relOff_two, relLhs_pos p X 2 (by decide), Nat.add_sub_cancel_left]
  · intro i k hi hk
    change 2 ≤ s.lv i at hi
    have hc : ⁅X i, X k⁆ ∈ lcs G (s.lv i + 1) := commElem_mem_lcs_succ (hmem i) (X k)
    have hx := key (s.start (s.lv i + 1)) _ (hspan _ hc)
    refine (nfE_spec hx).trans (nf_congr _ _ _ fun j hj => ?_)
    have hj' : s.start (s.lv i + 1) + j < m := hdl _ j hj
    refine Eq.trans ?_ (codeOf_ex hp X s hs 3 i k _ hj'
      (Or.inr (Or.inr (Or.inr ⟨rfl, hi, hk, hlvj _ j hj'⟩)))).symm
    rw [relOff_three, relLhs_pos p X 3 (by decide), Nat.add_sub_cancel_left]

end Layout

/-! ## From good lists of entries to layouts -/

section Good

variable {G : Type u} [Group G]

/-- List-level form of V1 to V6, R1 and the generation facts, for a list of entries. -/
structure LGood (p t : ℕ) (pos : ℕ → ℕ) (L : List (Ent G)) : Prop where
  lv_lt : ∀ i < L.length, (ent L i).lv < L.length
  mono : ∀ i j, i ≤ j → j < L.length → (ent L i).lv ≤ (ent L j).lv
  free : ∀ i < L.length, (ent L i).df = none → (ent L i).lv = 0
  pow : ∀ i < L.length, (ent L i).df = some none → 0 < i ∧
    (ent L (i - 1)).lv = (ent L i).lv ∧ (ent L (i - 1)).st = (ent L i).st ∧
    (ent L i).g = (ent L (i - 1)).g ^ p
  comm : ∀ i < L.length, ∀ a b, (ent L i).df = some (some (a, b)) → a < i ∧ b < i ∧
    (∃ κ < t, b = pos κ) ∧ (ent L i).lv = (ent L a).lv + 1 ∧
    ((ent L i).lv = 1 → ∃ ka kb, ka < kb ∧ kb < t ∧ a = pos ka ∧ b = pos kb ∧
      kb = (ent L i).st) ∧
    (ent L i).g = ⁅(ent L a).g, (ent L b).g⁆
  core : ∀ κ < t, pos κ < L.length ∧ (ent L (pos κ)).ci = some κ
  ci : ∀ i < L.length, ∀ κ, (ent L i).ci = some κ → κ < t ∧ (ent L i).df = none
  steps : ∀ β, 1 ≤ β → β < t → ∃ i < L.length, (ent L i).lv = 1 ∧ (ent L i).st = β
  st_range : ∀ i < L.length, (ent L i).lv = 1 → 1 ≤ (ent L i).st ∧ (ent L i).st < t
  mem : ∀ i < L.length, (ent L i).g ∈ lcs G (ent L i).lv
  span : ∀ w k, k ≤ L.length → (∀ i < L.length, i < k ↔ (ent L i).lv < w) →
    lcs G w ≤ cl ((L.map Ent.g).drop k)
  powrel : ∀ i < L.length, (ent L i).g ^ p ∈ cl ((L.map Ent.g).drop (i + 1))

/-- The shape read off from a list of entries (values are clamped into range; the clamps are
inactive for good lists of length `m`). -/
def shapeOf (m : ℕ) (pos : ℕ → ℕ) (L : List (Ent G)) : Shape m :=
  (fun i => ⟨min (ent L i.val).lv m, by omega⟩,
   fun i => (ent L i.val).df.map (Option.map fun ab =>
     (⟨min ab.1 (m - 1), by have := i.isLt; omega⟩, ⟨min ab.2 (m - 1), by have := i.isLt; omega⟩)),
   fun i => (ent L i.val).ci.bind fun κ =>
     if pos κ = i.val then some ⟨min κ (m - 1), by have := i.isLt; omega⟩ else none,
   fun i => ⟨min (ent L i.val).st (m - 1), by have := i.isLt; omega⟩)

/-- The tuple read off from a list of entries. -/
def Xof (m : ℕ) (L : List (Ent G)) : Fin m → G := fun i => (ent L i.val).g

variable {p t m : ℕ} {pos : ℕ → ℕ} {L : List (Ent G)}

lemma LGood.t_le (hL : LGood p t pos L) : t ≤ L.length := by
  have h := Nat.card_le_card_of_injective
    (fun κ : Fin t => (⟨pos κ.val, (hL.core κ.val κ.isLt).1⟩ : Fin L.length)) (by
      intro a b hab
      have h1 := (hL.core a.val a.isLt).2
      have h2 := (hL.core b.val b.isLt).2
      have hab' : pos a.val = pos b.val := by simpa using hab
      rw [hab'] at h1
      rw [h1] at h2
      exact Fin.ext (Option.some.inj h2))
  rw [Nat.card_fin, Nat.card_fin] at h
  exact h

lemma ofFn_Xof (hlen : L.length = m) : List.ofFn (Xof m L) = L.map Ent.g := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_map, Xof]
    rw [ent_eq L (by simpa using h2)]

lemma shapeOf_lv (hL : LGood p t pos L) (hlen : L.length = m) (i : Fin m) :
    (shapeOf m pos L).lv i = (ent L i.val).lv := by
  have h := hL.lv_lt i.val (by omega)
  show min (ent L i.val).lv m = (ent L i.val).lv
  omega

lemma shapeOf_df_none (i : Fin m) :
    (shapeOf m pos L).df i = none ↔ (ent L i.val).df = none := by
  show Option.map _ _ = none ↔ _
  exact Option.map_eq_none_iff

lemma shapeOf_df_pow (i : Fin m) :
    (shapeOf m pos L).df i = some none ↔ (ent L i.val).df = some none := by
  show Option.map _ _ = some none ↔ _
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨a, ha, h⟩
    rw [ha, Option.map_eq_none_iff.mp h]
  · intro h
    exact ⟨none, h, rfl⟩

lemma shapeOf_df_comm (hL : LGood p t pos L) (hlen : L.length = m) (i a b : Fin m)
    (h : (shapeOf m pos L).df i = some (some (a, b))) :
    (ent L i.val).df = some (some (a.val, b.val)) := by
  have hi : i.val < L.length := by omega
  have him := i.isLt
  change Option.map _ (ent L i.val).df = _ at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, h⟩ := h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨a', b'⟩, rfl, h⟩ := h
  obtain ⟨ha, hb, -⟩ := hL.comm i.val hi a' b' hx
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [hx]
  simp only [Fin.val_mk, Option.some.injEq, Prod.mk.injEq]
  constructor <;> omega

lemma shapeOf_st (hL : LGood p t pos L) (hlen : L.length = m) (i : Fin m)
    (h1 : (ent L i.val).lv = 1) : (shapeOf m pos L).st i = (ent L i.val).st := by
  have h := (hL.st_range i.val (by omega) h1).2
  have htl := hL.t_le
  show min (ent L i.val).st (m - 1) = _
  omega

lemma shapeOf_cidx_pos (hL : LGood p t pos L) (hlen : L.length = m) {κ : ℕ} (hκ : κ < t)
    (i : Fin m) (hi : i.val = pos κ) :
    (shapeOf m pos L).cidx i = some ⟨κ, by have := hL.t_le; omega⟩ := by
  have hci : (ent L i.val).ci = some κ := by rw [hi]; exact (hL.core κ hκ).2
  have htl := hL.t_le
  show (ent L i.val).ci.bind _ = _
  rw [hci, Option.bind_some, if_pos hi.symm]
  congr 1
  apply Fin.ext
  show min κ (m - 1) = κ
  omega

lemma shapeOf_cidx_some (hL : LGood p t pos L) (hlen : L.length = m) {i k : Fin m}
    (h : (shapeOf m pos L).cidx i = some k) : (ent L i.val).ci = some k.val ∧ pos k.val = i.val := by
  have hi : i.val < L.length := by omega
  change (ent L i.val).ci.bind _ = _ at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨κ, hκ, h2⟩ := h
  have hκt := (hL.ci i.val hi κ hκ).1
  have htl := hL.t_le
  by_cases hp : pos κ = i.val
  · rw [if_pos hp, Option.some.injEq] at h2
    have hk : k.val = κ := by
      rw [← h2]
      show min κ (m - 1) = κ
      omega
    rw [hk]
    exact ⟨hκ, hp⟩
  · rw [if_neg hp] at h2
    exact absurd h2 (by simp)

lemma shapeOf_ncore (hL : LGood p t pos L) (hlen : L.length = m) : (shapeOf m pos L).ncore = t := by
  have hpos : ∀ κ : Fin t, pos κ.val < m := fun κ => by
    have := (hL.core κ.val κ.isLt).1
    omega
  let f : Fin t → {i : Fin m // ((shapeOf m pos L).cidx i).isSome} := fun κ =>
    ⟨⟨pos κ.val, hpos κ⟩,
      Option.isSome_iff_exists.mpr ⟨_, shapeOf_cidx_pos hL hlen κ.isLt ⟨pos κ.val, hpos κ⟩ rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have h1 := (hL.core a.val a.isLt).2
      have h2 := (hL.core b.val b.isLt).2
      have hab' : pos a.val = pos b.val := congrArg (fun x => x.1.val) hab
      rw [hab'] at h1
      rw [h1] at h2
      exact Fin.ext (Option.some.inj h2)
    · rintro ⟨i, hi⟩
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hi
      obtain ⟨hci, hpk⟩ := shapeOf_cidx_some hL hlen hk
      have hkt := (hL.ci i.val (by omega) k.val hci).1
      exact ⟨⟨k.val, hkt⟩, Subtype.ext (Fin.ext hpk)⟩
  unfold Shape.ncore
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_fin]

/-- V1 to V6 for the shape of a good list. -/
lemma shapeOf_valid (hL : LGood p t pos L) (hlen : L.length = m) : (shapeOf m pos L).Valid := by
  have hlv := shapeOf_lv hL hlen
  have hnc := shapeOf_ncore hL hlen
  have htl := hL.t_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hlv, hlv]
    exact hL.mono i.val j.val hij (by omega)
  · intro i h
    rw [hlv]
    exact hL.free i.val (by omega) ((shapeOf_df_none i).mp h)
  · intro i h
    obtain ⟨h0, h1, h2, -⟩ := hL.pow i.val (by omega) ((shapeOf_df_pow i).mp h)
    refine ⟨h0, ?_, fun _ => ?_⟩
    · rw [hlv, hlv]
      exact h1
    · show min (ent L i.val).st (m - 1) = min (ent L (i.val - 1)).st (m - 1)
      rw [h2]
  · intro i a b h
    have hdf := shapeOf_df_comm hL hlen i a b h
    obtain ⟨ha, hb, ⟨κ, hκ, hbκ⟩, hlva, h1, -⟩ := hL.comm i.val (by omega) a.val b.val hdf
    refine ⟨ha, hb, ?_, ?_, fun hl => ?_⟩
    · exact Option.isSome_iff_exists.mpr ⟨_, shapeOf_cidx_pos hL hlen hκ b hbκ⟩
    · rw [hlv, hlv]
      exact hlva
    · rw [hlv] at hl
      obtain ⟨ka, kb, hkab, hkb, hka', hkb', hst'⟩ := h1 hl
      refine ⟨⟨ka, by omega⟩, ⟨kb, by omega⟩, shapeOf_cidx_pos hL hlen (by omega) a hka',
        shapeOf_cidx_pos hL hlen hkb b hkb', hkab, ?_⟩
      show kb = (shapeOf m pos L).st i
      rw [shapeOf_st hL hlen i hl]
      exact hst'
  · intro i k h
    obtain ⟨hci, -⟩ := shapeOf_cidx_some hL hlen h
    obtain ⟨hkt, hdf⟩ := hL.ci i.val (by omega) k.val hci
    refine ⟨(shapeOf_df_none i).mpr hdf, ?_⟩
    rw [hnc]
    exact hkt
  · intro i j k hi hj
    obtain ⟨-, hpi⟩ := shapeOf_cidx_some hL hlen hi
    obtain ⟨-, hpj⟩ := shapeOf_cidx_some hL hlen hj
    exact Fin.ext (hpi.symm.trans hpj)
  · intro β h1 h2
    rw [hnc] at h2
    obtain ⟨i, hi, hlv1, hstβ⟩ := hL.steps β h1 h2
    refine ⟨⟨i, by omega⟩, ?_, ?_⟩
    · rw [hlv]
      exact hlv1
    · rw [shapeOf_st hL hlen ⟨i, by omega⟩ hlv1]
      exact hstβ
  · intro i h
    rw [hlv] at h
    rw [shapeOf_st hL hlen i h, hnc]
    exact hL.st_range i.val (by omega) h

lemma Xof_pow (hL : LGood p t pos L) (hlen : L.length = m) :
    ∀ i, (shapeOf m pos L).df i = some none → ∀ h : 0 < i.val,
      Xof m L i = Xof m L ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ ^ p := by
  intro i h _
  exact (hL.pow i.val (by omega) ((shapeOf_df_pow i).mp h)).2.2.2

lemma Xof_comm (hL : LGood p t pos L) (hlen : L.length = m) :
    ∀ i a b, (shapeOf m pos L).df i = some (some (a, b)) → Xof m L i = ⁅Xof m L a, Xof m L b⁆ := by
  intro i a b h
  exact (hL.comm i.val (by omega) a.val b.val (shapeOf_df_comm hL hlen i a b h)).2.2.2.2.2

lemma Xof_mem (hL : LGood p t pos L) (hlen : L.length = m) :
    ∀ i, Xof m L i ∈ lcs G ((shapeOf m pos L).lv i) := by
  intro i
  rw [shapeOf_lv hL hlen]
  exact hL.mem i.val (by omega)

lemma Xof_span (hL : LGood p t pos L) (hlen : L.length = m) :
    ∀ w, lcs G w ≤ cl ((List.ofFn (Xof m L)).drop ((shapeOf m pos L).start w)) := by
  intro w
  rw [ofFn_Xof hlen]
  refine hL.span w _ (by rw [hlen]; exact Shape.start_le _ w) fun i hi => ?_
  have h := Shape.lt_start_iff _ (shapeOf_valid hL hlen).mono w ⟨i, by omega⟩
  rw [shapeOf_lv hL hlen] at h
  exact h

lemma Xof_powrel (hL : LGood p t pos L) (hlen : L.length = m) :
    ∀ i : Fin m, Xof m L i ^ p ∈ cl ((List.ofFn (Xof m L)).drop (i.val + 1)) := by
  intro i
  rw [ofFn_Xof hlen]
  exact hL.powrel i.val (by omega)

/-- A good list of length `m` in a group of order `p ^ m` yields a realised code. -/
theorem realizes_of_good (hp : 0 < p) (hG : Nat.card G = p ^ m) (hL : LGood p t pos L)
    (hlen : L.length = m) : ∃ (X : Fin m → G) (c : Code p m), Realizes X c := by
  obtain ⟨c, hc⟩ := realizes_of_layout hp hG (Xof m L) (shapeOf m pos L) (shapeOf_valid hL hlen)
    (Xof_pow hL hlen) (Xof_comm hL hlen) (Xof_mem hL hlen) (Xof_span hL hlen) (Xof_powrel hL hlen)
  exact ⟨Xof m L, c, hc⟩

end Good

/-! ## The construction -/

/-- Data of the construction: the prime, the core length and core, and an enumeration of `G`. -/
structure Dat (G : Type u) where
  p : ℕ
  t : ℕ
  u : ℕ → G
  en : List G

namespace Dat

variable {G : Type u} [Group G]

/-- The entry of the core element `u κ`. -/
def coreE (d : Dat G) (κ : ℕ) : Ent G := ⟨d.u κ, 0, none, some κ, 0⟩

/-- Layer-0 candidates: all elements (free), then the core `u (t - 1), ..., u 0`. -/
def cand0 (d : Dat G) : List (Ent G) :=
  d.en.map (fun x => (⟨x, 0, none, none, 0⟩ : Ent G)) ++ (List.range d.t).reverse.map d.coreE

/-- Layer 0. -/
noncomputable def Y0 (d : Dat G) : List (Ent G) := layer d.p (lcs G 1) d.cand0

/-- Position of the core element `u κ` in layer 0. -/
noncomputable def pos (d : Dat G) (κ : ℕ) : ℕ := d.Y0.findIdx fun e => decide (e.ci = some κ)

/-- Block `β` of layer-1 candidates: `⁅u a, u β⁆` for `a < β`, with step `β`. -/
noncomputable def block (d : Dat G) (β : ℕ) : List (Ent G) :=
  (List.range β).map fun a =>
    (⟨⁅d.u a, d.u β⁆, 1, some (some (d.pos a, d.pos β)), none, β⟩ : Ent G)

/-- Layer-1 candidates: blocks `t - 1, ..., 0` (block `0` is empty). -/
noncomputable def cand1 (d : Dat G) : List (Ent G) := (List.range d.t).reverse.flatMap d.block

/-- Candidates of level `w ≥ 2`: `⁅y, u b⁆` for the entries `y` of the previous layer, which
starts at position `o`. -/
noncomputable def commC (d : Dat G) (w : ℕ) : ℕ → List (Ent G) → List (Ent G)
  | _, [] => []
  | o, y :: Y => (List.range d.t).map (fun b =>
      (⟨⁅y.g, d.u b⁆, w, some (some (o, d.pos b)), none, 0⟩ : Ent G)) ++ commC d w (o + 1) Y

/-- Layer `w` together with its starting position. -/
noncomputable def lay (d : Dat G) : ℕ → List (Ent G) × ℕ
  | 0 => (d.Y0, 0)
  | 1 => (layer d.p (lcs G 2) d.cand1, d.Y0.length)
  | w + 2 => (layer d.p (lcs G (w + 3)) (d.commC (w + 2) (lay d (w + 1)).2 (lay d (w + 1)).1),
      (lay d (w + 1)).2 + (lay d (w + 1)).1.length)

/-- Layer `w`. -/
noncomputable def Y (d : Dat G) (w : ℕ) : List (Ent G) := (d.lay w).1

/-- Starting position of layer `w`. -/
noncomputable def off (d : Dat G) (w : ℕ) : ℕ := (d.lay w).2

/-- Candidates of layer `w`. -/
noncomputable def cands (d : Dat G) : ℕ → List (Ent G)
  | 0 => d.cand0
  | 1 => d.cand1
  | w + 2 => d.commC (w + 2) (d.off (w + 1)) (d.Y (w + 1))

/-- Layers `0, ..., n - 1`. -/
noncomputable def full (d : Dat G) : ℕ → List (Ent G)
  | 0 => []
  | n + 1 => full d n ++ d.Y n

lemma Y_eq (d : Dat G) (w : ℕ) : d.Y w = layer d.p (lcs G (w + 1)) (d.cands w) := by
  rcases w with _ | _ | w <;> rfl

lemma off_succ (d : Dat G) (w : ℕ) : d.off (w + 1) = d.off w + (d.Y w).length := by
  rcases w with _ | w
  · show d.Y0.length = 0 + d.Y0.length
    omega
  · rfl

lemma full_length (d : Dat G) (n : ℕ) : (d.full n).length = d.off n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (d.full n ++ d.Y n).length = d.off (n + 1)
    rw [List.length_append, ih, off_succ]

/-- Hypotheses on the data. -/
structure Hyp (d : Dat G) (m : ℕ) : Prop where
  prime : d.p.Prime
  card : Nat.card G = d.p ^ m
  t_ne : d.t ≠ 1
  strict : StrictChain d.u d.t
  top : lcs G 1 ≤ Wk d.u d.t
  en : ∀ x, x ∈ d.en

/-! ### Candidates (no hypotheses needed) -/

lemma mem_commC (d : Dat G) (w o : ℕ) (Y : List (Ent G)) (c : Ent G) :
    c ∈ d.commC w o Y ↔ ∃ r < Y.length, ∃ b < d.t,
      c = ⟨⁅(ent Y r).g, d.u b⁆, w, some (some (o + r, d.pos b)), none, 0⟩ := by
  induction Y generalizing o with
  | nil => simp [commC]
  | cons y Y ih =>
    simp only [commC, List.mem_append]
    rw [ih]
    constructor
    · rintro (h | ⟨r, hr, b, hb, rfl⟩)
      · simp only [List.mem_map, List.mem_range] at h
        obtain ⟨b, hb, rfl⟩ := h
        exact ⟨0, by simp, b, hb, rfl⟩
      · refine ⟨r + 1, by simp; omega, b, hb, ?_⟩
        rw [show o + 1 + r = o + (r + 1) by omega]
        rfl
    · rintro ⟨r, hr, b, hb, rfl⟩
      rcases r with _ | r
      · left
        simp only [List.mem_map, List.mem_range]
        exact ⟨b, hb, rfl⟩
      · right
        refine ⟨r, by simpa using hr, b, hb, ?_⟩
        rw [show o + 1 + r = o + (r + 1) by omega]
        rfl

lemma mem_cand1 (d : Dat G) (c : Ent G) : c ∈ d.cand1 ↔ ∃ a b, a < b ∧ b < d.t ∧
    c = ⟨⁅d.u a, d.u b⁆, 1, some (some (d.pos a, d.pos b)), none, b⟩ := by
  simp only [cand1, block, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨b, hb, a, ha, rfl⟩
    exact ⟨a, b, ha, hb, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨b, hb, a, ha, rfl⟩

lemma cands_lv (d : Dat G) : ∀ w, ∀ c ∈ d.cands w, c.lv = w := by
  intro w c hc
  rcases w with _ | _ | w
  · simp only [cands, cand0, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨x, -, rfl⟩ | ⟨κ, -, rfl⟩ <;> rfl
  · obtain ⟨a, b, -, -, rfl⟩ := (d.mem_cand1 c).mp hc
    rfl
  · obtain ⟨r, -, b, -, rfl⟩ := (d.mem_commC _ _ _ c).mp hc
    rfl

lemma cands_df (d : Dat G) : ∀ w, ∀ c ∈ d.cands w, c.df ≠ some none ∧ (c.df = none ↔ w = 0) := by
  intro w c hc
  rcases w with _ | _ | w
  · simp only [cands, cand0, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨x, -, rfl⟩ | ⟨κ, -, rfl⟩
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp [coreE], by simp [coreE]⟩
  · obtain ⟨a, b, -, -, rfl⟩ := (d.mem_cand1 c).mp hc
    exact ⟨by simp, by simp⟩
  · obtain ⟨r, -, b, -, rfl⟩ := (d.mem_commC _ _ _ c).mp hc
    exact ⟨by simp, by simp⟩

lemma cands_ci (d : Dat G) : ∀ w, ∀ c ∈ d.cands w, ∀ κ, c.ci = some κ →
    κ < d.t ∧ c.g = d.u κ ∧ c.df = none := by
  intro w c hc κ hκ
  rcases w with _ | _ | w
  · simp only [cands, cand0, List.mem_append, List.mem_map, List.mem_reverse,
      List.mem_range] at hc
    rcases hc with ⟨x, -, rfl⟩ | ⟨κ', hκ', rfl⟩
    · exact absurd hκ (by simp)
    · simp only [coreE, Option.some.injEq] at hκ
      subst hκ
      exact ⟨hκ', rfl, rfl⟩
  · obtain ⟨a, b, -, -, rfl⟩ := (d.mem_cand1 c).mp hc
    exact absurd hκ (by simp)
  · obtain ⟨r, -, b, -, rfl⟩ := (d.mem_commC _ _ _ c).mp hc
    exact absurd hκ (by simp)

lemma cands_st (d : Dat G) : ∀ c ∈ d.cands 1, 1 ≤ c.st ∧ c.st < d.t := by
  intro c hc
  obtain ⟨a, b, hab, hb, rfl⟩ := (d.mem_cand1 c).mp hc
  exact ⟨by show 1 ≤ b; omega, hb⟩

/-- Closure of the blocks `k - 1, ..., 0`: the commutators `⁅u a, u b⁆` with `a < b < k`. -/
lemma cl_blocks (d : Dat G) (k : ℕ) : cl (((List.range k).reverse.flatMap d.block).map Ent.g) =
    Subgroup.closure {x | ∃ a b, a < b ∧ b < k ∧ x = ⁅d.u a, d.u b⁆} := by
  rw [cl_def]
  congr 1
  ext x
  simp only [Set.mem_setOf_eq, List.mem_map, List.mem_flatMap, List.mem_reverse, List.mem_range,
    block]
  constructor
  · rintro ⟨e, ⟨b, hb, a, ha, rfl⟩, rfl⟩
    exact ⟨a, b, ha, hb, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨_, ⟨b, hb, a, ha, rfl⟩, rfl⟩

/-! ### Layers and the full list (no hypotheses needed) -/

lemma Y_src (d : Dat G) (w : ℕ) (e : Ent G) (he : e ∈ d.Y w) :
    ∃ c ∈ d.cands w, ∃ k : ℕ, e.g = c.g ^ k ∧ e.lv = c.lv ∧ e.st = c.st ∧
      (e = c ∨ (e.df = some none ∧ e.ci = none)) := by
  rw [Y_eq] at he
  exact layer_src _ _ _ e he

lemma Y_lv (d : Dat G) : ∀ w, ∀ e ∈ d.Y w, e.lv = w := by
  intro w e he
  obtain ⟨c, hc, -, -, h, -, -⟩ := d.Y_src w e he
  rw [h, d.cands_lv w c hc]

lemma Y_ci (d : Dat G) : ∀ w, ∀ e ∈ d.Y w, ∀ κ, e.ci = some κ →
    κ < d.t ∧ e.g = d.u κ ∧ e.df = none := by
  intro w e he κ hκ
  obtain ⟨c, hc, -, -, -, -, h | h⟩ := d.Y_src w e he
  · rw [h] at hκ ⊢
    exact d.cands_ci w c hc κ hκ
  · rw [h.2] at hκ
    exact absurd hκ (by simp)

lemma Y_mem_of (d : Dat G) (w : ℕ) (h : ∀ c ∈ d.cands w, c.g ∈ lcs G w) :
    ∀ e ∈ d.Y w, e.g ∈ lcs G w := by
  intro e he
  obtain ⟨c, hc, k, hk, -⟩ := d.Y_src w e he
  rw [hk]
  exact pow_mem (h c hc) k

lemma cands_mem (d : Dat G) : ∀ w, ∀ c ∈ d.cands w, c.g ∈ lcs G w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro c hc
    rcases w with _ | _ | w
    · exact Subgroup.mem_top _
    · obtain ⟨a, b, -, -, rfl⟩ := (d.mem_cand1 c).mp hc
      exact commElem_mem_lcs_succ (n := 0) (Subgroup.mem_top _) _
    · obtain ⟨r, hr, b, -, rfl⟩ := (d.mem_commC _ _ _ c).mp hc
      have hy := d.Y_mem_of (w + 1) (ih (w + 1) (by omega)) _ (ent_mem _ hr)
      exact commElem_mem_lcs_succ hy _

lemma Y_mem (d : Dat G) : ∀ w, ∀ e ∈ d.Y w, e.g ∈ lcs G w := fun w =>
  d.Y_mem_of w (d.cands_mem w)

lemma off_mono (d : Dat G) {v w : ℕ} (h : v ≤ w) : d.off v ≤ d.off w := by
  induction w, h using Nat.le_induction with
  | base => exact le_rfl
  | succ w _ ih =>
    rw [off_succ]
    omega

lemma full_append (d : Dat G) {n n' : ℕ} (h : n ≤ n') : ∃ R, d.full n' = d.full n ++ R := by
  induction n', h using Nat.le_induction with
  | base => exact ⟨[], (List.append_nil _).symm⟩
  | succ n' _ ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨R ++ d.Y n', ?_⟩
    show d.full n' ++ d.Y n' = _
    rw [hR, List.append_assoc]

lemma full_prefix (d : Dat G) {n n' : ℕ} (h : n ≤ n') {i : ℕ} (hi : i < d.off n) :
    ent (d.full n') i = ent (d.full n) i := by
  obtain ⟨R, hR⟩ := d.full_append h
  rw [hR, ent_append_left (d.full n) R (by rw [full_length]; exact hi)]

lemma ent_full (d : Dat G) {n w r : ℕ} (hw : w < n) (hr : r < (d.Y w).length) :
    ent (d.full n) (d.off w + r) = ent (d.Y w) r := by
  have h1 : d.off w + r < d.off (w + 1) := by rw [off_succ]; omega
  rw [d.full_prefix (Nat.succ_le_of_lt hw) h1]
  show ent (d.full w ++ d.Y w) (d.off w + r) = _
  rw [ent_append_right (d.full w) (d.Y w) (i := d.off w + r) (by rw [full_length]; omega),
    full_length,
    Nat.add_sub_cancel_left]

lemma locate (d : Dat G) {n i : ℕ} (hi : i < (d.full n).length) :
    ∃ w < n, ∃ r < (d.Y w).length, i = d.off w + r := by
  induction n with
  | zero => simp [full] at hi
  | succ n ih =>
    rw [full_length, off_succ] at hi
    by_cases h : i < d.off n
    · obtain ⟨w, hw, r, hr, rfl⟩ := ih (by rw [full_length]; exact h)
      exact ⟨w, by omega, r, hr, rfl⟩
    · exact ⟨n, by omega, i - d.off n, by omega, by omega⟩

lemma full_cut (d : Dat G) (n : ℕ) {i : ℕ} (hi : i < (d.full n).length) (v : ℕ) :
    i < d.off v ↔ (ent (d.full n) i).lv < v := by
  obtain ⟨w, hw, r, hr, rfl⟩ := d.locate hi
  rw [d.ent_full hw hr, d.Y_lv w _ (ent_mem _ hr)]
  have h1 : d.off w + r < d.off (w + 1) := by rw [off_succ]; omega
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have := d.off_mono hc
    omega
  · intro h
    have : d.off (w + 1) ≤ d.off v := d.off_mono h
    omega

/-! ### Generic fields of `LGood` for `full n` -/

lemma good_mono (d : Dat G) (n : ℕ) :
    ∀ i j, i ≤ j → j < (d.full n).length → (ent (d.full n) i).lv ≤ (ent (d.full n) j).lv := by
  intro i j hij hj
  by_contra h
  push_neg at h
  have h1 := (d.full_cut n hj ((ent (d.full n) i).lv)).mpr h
  have h2 := (d.full_cut n (lt_of_le_of_lt hij hj) ((ent (d.full n) i).lv)).mp
    (lt_of_le_of_lt hij h1)
  exact lt_irrefl _ h2

lemma good_free (d : Dat G) (n : ℕ) :
    ∀ i < (d.full n).length, (ent (d.full n) i).df = none → (ent (d.full n) i).lv = 0 := by
  intro i hi hdf
  obtain ⟨w, hw, r, hr, rfl⟩ := d.locate hi
  rw [d.ent_full hw hr] at hdf ⊢
  have hmem := ent_mem (d.Y w) hr
  rw [d.Y_lv w _ hmem]
  obtain ⟨c, hc, -, -, -, -, h | h⟩ := d.Y_src w _ hmem
  · rw [h] at hdf
    exact (d.cands_df w c hc).2.mp hdf
  · rw [h.1] at hdf
    exact absurd hdf (by simp)

lemma good_pow (d : Dat G) (n : ℕ) :
    ∀ i < (d.full n).length, (ent (d.full n) i).df = some none → 0 < i ∧
      (ent (d.full n) (i - 1)).lv = (ent (d.full n) i).lv ∧
      (ent (d.full n) (i - 1)).st = (ent (d.full n) i).st ∧
      (ent (d.full n) i).g = (ent (d.full n) (i - 1)).g ^ d.p := by
  intro i hi hdf
  obtain ⟨w, hw, r, hr, rfl⟩ := d.locate hi
  rw [d.ent_full hw hr] at hdf ⊢
  have hY : d.Y w = layer d.p (lcs G (w + 1)) (d.cands w) := Y_eq d w
  have hC : ∀ c ∈ d.cands w, c.df ≠ some none := fun c hc => (d.cands_df w c hc).1
  have hr' : r < (layer d.p (lcs G (w + 1)) (d.cands w)).length := by rw [← hY]; exact hr
  have hdf' : (ent (layer d.p (lcs G (w + 1)) (d.cands w)) r).df = some none := by
    rw [← hY]; exact hdf
  obtain ⟨h0, h1, h2, h3⟩ := layer_pow _ _ _ hC r hr' hdf'
  rw [← hY] at h1 h2 h3
  have e1 : d.off w + r - 1 = d.off w + (r - 1) := by omega
  rw [e1, d.ent_full (r := r - 1) hw (by omega)]
  exact ⟨by omega, h1, h2, h3⟩

lemma good_ci (d : Dat G) (n : ℕ) :
    ∀ i < (d.full n).length, ∀ κ, (ent (d.full n) i).ci = some κ → κ < d.t ∧
      (ent (d.full n) i).df = none := by
  intro i hi κ hκ
  obtain ⟨w, hw, r, hr, rfl⟩ := d.locate hi
  rw [d.ent_full hw hr] at hκ ⊢
  obtain ⟨h1, -, h3⟩ := d.Y_ci w _ (ent_mem _ hr) κ hκ
  exact ⟨h1, h3⟩

lemma good_st (d : Dat G) (n : ℕ) :
    ∀ i < (d.full n).length, (ent (d.full n) i).lv = 1 → 1 ≤ (ent (d.full n) i).st ∧
      (ent (d.full n) i).st < d.t := by
  intro i hi hlv
  obtain ⟨w, hw, r, hr, rfl⟩ := d.locate hi
  rw [d.ent_full hw hr] at hlv ⊢
  have hmem := ent_mem (d.Y w) hr
  have hw1 : w = 1 := by rw [← d.Y_lv w _ hmem]; exact hlv
  subst hw1
  obtain ⟨c, hc, -, -, -, h, -⟩ := d.Y_src 1 _ hmem
  rw [h]
  exact d.cands_st c hc

lemma good_mem (d : Dat G) (n : ℕ) :
    ∀ i < (d.full n).length, (ent (d.full n) i).g ∈ lcs G (ent (d.full n) i).lv := by
  intro i hi
  obtain ⟨w, hw, r, hr, rfl⟩ := d.locate hi
  rw [d.ent_full hw hr, d.Y_lv w _ (ent_mem _ hr)]
  exact d.Y_mem w _ (ent_mem _ hr)

/-! ### Facts needing the hypotheses -/

variable [Finite G] {m : ℕ}

lemma core_Y0 {d : Dat G} (hd : d.Hyp m) :
    ∀ κ < d.t, d.pos κ < d.Y0.length ∧ (ent d.Y0 (d.pos κ)).ci = some κ := by
  intro κ hκ
  have ht2 : 2 ≤ d.t := by have := hd.t_ne; omega
  have hind := strict_chain_indep d.u d.t hd.strict ht2 κ hκ
  have hsplit : (List.range d.t).reverse =
      ((List.range (d.t - (κ + 1))).map (κ + 1 + ·)).reverse ++ κ :: (List.range κ).reverse := by
    conv_lhs => rw [show d.t = κ + 1 + (d.t - (κ + 1)) by omega]
    rw [List.range_add, List.range_succ, List.reverse_append, List.reverse_append]
    simp
  have hcand : d.cand0 = (d.en.map (fun x => (⟨x, 0, none, none, 0⟩ : Ent G)) ++
      (((List.range (d.t - (κ + 1))).map (κ + 1 + ·)).reverse.map d.coreE)) ++
      d.coreE κ :: (List.range κ).reverse.map d.coreE := by
    rw [cand0, hsplit, List.map_append, List.map_cons, List.append_assoc]
  have hmem : d.coreE κ ∈ d.Y0 := by
    show d.coreE κ ∈ layer d.p (lcs G (0 + 1)) d.cand0
    rw [hcand]
    refine layer_mem_head hd.prime hd.card 0 _ _ _ (fun x _ => Subgroup.mem_top _) ?_
    have e : cl (((List.range κ).reverse.map d.coreE).map Ent.g) =
        Subgroup.closure (d.u '' Set.Iio κ) := by
      rw [cl_def]
      congr 1
      ext x
      simp [coreE]
    rw [e]
    exact hind
  have hex : ∃ e ∈ d.Y0, decide (e.ci = some κ) = true := ⟨_, hmem, by simp [coreE]⟩
  have hlt : d.pos κ < d.Y0.length := List.findIdx_lt_length_of_exists hex
  refine ⟨hlt, ?_⟩
  rw [ent_eq d.Y0 hlt]
  exact of_decide_eq_true (List.findIdx_getElem (w := hlt))

lemma Y_nil {d : Dat G} (hd : d.Hyp m) {w : ℕ} (hw : m ≤ w) : d.Y w = [] := by
  have hbot : ∀ v, m ≤ v → lcs G v = ⊥ := fun v hv => by
    have h := lcs_antitone (D := G) hv
    rw [lcs_eq_bot_of_card hd.prime hd.card] at h
    exact le_bot_iff.mp h
  have hcard := layer_card hd.prime hd.card w (d.cands w) (d.cands_mem w)
  rw [← Y_eq] at hcard
  have hcl : cl ((d.cands w).map Ent.g) ⊔ lcs G (w + 1) = lcs G (w + 1) := by
    rw [hbot (w + 1) (by omega), sup_bot_eq, eq_bot_iff]
    refine cl_le_of_forall fun x hx => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    rw [← hbot w hw]
    exact d.cands_mem w c hc
  rw [hcl, Subgroup.relIndex_self] at hcard
  have h1 : d.p ^ (d.Y w).length = d.p ^ 0 := by rw [hcard, pow_zero]
  exact List.eq_nil_of_length_eq_zero (Nat.pow_right_injective hd.prime.two_le h1)

lemma steps_Y1 {d : Dat G} (hd : d.Hyp m) :
    ∀ β, 1 ≤ β → β < d.t → ∃ e ∈ d.Y 1, e.lv = 1 ∧ e.st = β := by
  intro β hβ1 hβ
  have hsplit : (List.range d.t).reverse =
      ((List.range (d.t - (β + 1))).map (β + 1 + ·)).reverse ++ β :: (List.range β).reverse := by
    conv_lhs => rw [show d.t = β + 1 + (d.t - (β + 1)) by omega]
    rw [List.range_add, List.range_succ, List.reverse_append, List.reverse_append]
    simp
  have hcand : d.cand1 =
      ((List.range (d.t - (β + 1))).map (β + 1 + ·)).reverse.flatMap d.block ++
        (d.block β ++ (List.range β).reverse.flatMap d.block) := by
    rw [cand1, hsplit, List.flatMap_append, List.flatMap_cons]
  have hb1 : (List.range (β + 1)).reverse.flatMap d.block =
      d.block β ++ (List.range β).reverse.flatMap d.block := by
    simp [List.range_succ]
  have hsub : ∀ x ∈ d.block β ++ (List.range β).reverse.flatMap d.block, x.g ∈ lcs G 1 :=
    fun x hx => d.cands_mem 1 x (show x ∈ d.cand1 by
      rw [hcand]; exact List.mem_append_right _ hx)
  have e1 : cl ((d.block β ++ (List.range β).reverse.flatMap d.block).map Ent.g) ⊔ lcs G 2 =
      Wk d.u (β + 1) := by
    rw [← hb1, cl_blocks]
    rfl
  have e2 : cl (((List.range β).reverse.flatMap d.block).map Ent.g) ⊔ lcs G 2 = Wk d.u β := by
    rw [cl_blocks]
    rfl
  have hs := hd.strict (β + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hs
  have hne : cl ((d.block β ++ (List.range β).reverse.flatMap d.block).map Ent.g) ⊔ lcs G 2 ≠
      cl (((List.range β).reverse.flatMap d.block).map Ent.g) ⊔ lcs G 2 :=
    fun h => hs (e2.symm.trans (h.symm.trans e1))
  obtain ⟨c, hcB, hcl⟩ := layer_head_of_ne hd.prime hd.card 1 (d.block β)
    ((List.range β).reverse.flatMap d.block) hsub hne
  obtain ⟨P, hP⟩ := layer_append d.p (lcs G 2)
    (((List.range (d.t - (β + 1))).map (β + 1 + ·)).reverse.flatMap d.block)
    (d.block β ++ (List.range β).reverse.flatMap d.block)
  refine ⟨c, ?_, ?_⟩
  · show c ∈ layer d.p (lcs G 2) d.cand1
    rw [hcand, hP]
    exact List.mem_append_right _ hcl
  · simp only [block, List.mem_map, List.mem_range] at hcB
    obtain ⟨a, -, rfl⟩ := hcB
    exact ⟨rfl, rfl⟩

/-- Theorem L applied in `G`: each layer generates `lcs G w` modulo `lcs G (w + 1)`. -/
lemma lie_app {d : Dat G} (hd : d.Hyp m) :
    ∀ w, lcs G w ≤ cl ((d.Y w).map Ent.g) ⊔ lcs G (w + 1) := by
  have hsup : ∀ w, cl ((d.Y w).map Ent.g) ⊔ lcs G (w + 1) =
      cl ((d.cands w).map Ent.g) ⊔ lcs G (w + 1) := by
    intro w
    rw [Y_eq]
    exact layer_sup hd.prime hd.card w _ (d.cands_mem w)
  intro w
  rw [hsup w]
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · rw [lcs_zero]
    intro x _
    apply Subgroup.mem_sup_left
    apply mem_cl_of_mem
    show x ∈ d.cand0.map Ent.g
    simp only [cand0, List.map_append, List.mem_append, List.map_map]
    left
    exact List.mem_map.mpr ⟨x, hd.en x, rfl⟩
  · let E : ℕ → Set G := fun v => {x | x ∈ (d.cands v).map Ent.g}
    have hE : ∀ v, Subgroup.closure (E v) = cl ((d.cands v).map Ent.g) := fun v => rfl
    have hE1 : E 1 = (fun ab : ℕ × ℕ => ⁅d.u ab.1, d.u ab.2⁆) ''
        {ab : ℕ × ℕ | ab.1 < ab.2 ∧ ab.2 < d.t} := by
      ext x
      simp only [E, Set.mem_setOf_eq, Set.mem_image, List.mem_map]
      constructor
      · rintro ⟨c, hc, rfl⟩
        obtain ⟨a, b, hab, hb, rfl⟩ := (d.mem_cand1 c).mp hc
        exact ⟨(a, b), ⟨hab, hb⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨hab, hb⟩, rfl⟩
        exact ⟨_, (d.mem_cand1 _).mpr ⟨a, b, hab, hb, rfl⟩, rfl⟩
    have hL2 : ∀ v, 1 ≤ v → ∀ x ∈ E (v + 1), ∃ y ∈ Subgroup.closure (E v), ∃ b < d.t,
        x = ⁅y, d.u b⁆ := by
      intro v hv x hx
      have hx' : x ∈ (d.cands (v + 1)).map Ent.g := hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx'
      obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
      obtain ⟨r, hr, b, hb, rfl⟩ := (d.mem_commC _ _ _ c).mp hc
      obtain ⟨c', hc', k, hk, -⟩ := d.Y_src (v' + 1) _ (ent_mem _ hr)
      refine ⟨(ent (d.Y (v' + 1)) r).g, ?_, b, hb, rfl⟩
      rw [hk]
      exact pow_mem (Subgroup.subset_closure
        (show c'.g ∈ E (v' + 1) from List.mem_map.mpr ⟨c', hc', rfl⟩)) k
    have hL0 : Subgroup.closure (Set.univ : Set G) ⊔ lcs G 1 = ⊤ := by
      rw [Subgroup.closure_univ, top_sup_eq]
    have hW : Wk d.u d.t = Subgroup.closure (E 1) ⊔ lcs G 2 := by
      rw [hE 1]
      show _ = cl (((List.range d.t).reverse.flatMap d.block).map Ent.g) ⊔ lcs G 2
      rw [cl_blocks]
      rfl
    have hH1 : ∀ x ∈ (Set.univ : Set G), ∀ y ∈ (Set.univ : Set G),
        ⁅x, y⁆ ∈ Subgroup.closure (E 1) ⊔ lcs G 2 := by
      intro x _ y _
      rw [← hW]
      exact hd.top (commElem_mem_lcs_succ (n := 0) (Subgroup.mem_top x) y)
    have hHgen : ∀ v, 1 ≤ v → ∀ x ∈ E v, ∀ k < d.t,
        ⁅x, d.u k⁆ ∈ Subgroup.closure (E (v + 1)) ⊔ lcs G (v + 2) := by
      intro v hv x hx k hk
      rw [hE]
      haveI : (cl ((d.cands (v + 1)).map Ent.g) ⊔ lcs G (v + 1 + 1)).Normal :=
        normal_K (v + 1) _ (d.cands_mem (v + 1))
      have hx1 : x ∈ cl ((d.Y v).map Ent.g) ⊔ lcs G (v + 1) := by
        rw [hsup v]
        exact Subgroup.mem_sup_left (mem_cl_of_mem (show x ∈ (d.cands v).map Ent.g from hx))
      have hle : cl ((d.Y v).map Ent.g) ⊔ lcs G (v + 1) ≤
          zn (cl ((d.cands (v + 1)).map Ent.g) ⊔ lcs G (v + 1 + 1)) (d.u k) := by
        refine sup_le (cl_le_of_forall fun y hy => ?_) (fun z hz => ?_)
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
          obtain ⟨r, hr, rfl⟩ := exists_ent_of_mem he
          rw [mem_zn]
          apply commElem_mem_symm
          apply Subgroup.mem_sup_left
          apply mem_cl_of_mem
          obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
          show _ ∈ (d.commC (v' + 2) (d.off (v' + 1)) (d.Y (v' + 1))).map Ent.g
          exact List.mem_map.mpr ⟨_, (d.mem_commC _ _ _ _).mpr ⟨r, hr, k, hk, rfl⟩, rfl⟩
        · rw [mem_zn]
          exact Subgroup.mem_sup_right (commElem_mem_lcs_succ' (d.u k) hz)
      exact commElem_mem_symm (mem_zn.mp (hle hx1))
    have hH2 : ∀ ab ∈ {ab : ℕ × ℕ | ab.1 < ab.2 ∧ ab.2 < d.t}, ∀ k ≤ ab.2,
        ⁅⁅d.u ab.1, d.u ab.2⁆, d.u k⁆ ∈ Subgroup.closure (E 2) ⊔ lcs G 3 := by
      intro ab hab k hk
      refine hHgen 1 le_rfl _ ?_ k (by have := hab.2; omega)
      rw [hE1]
      exact ⟨ab, hab, rfl⟩
    have hH3 : ∀ v, 2 ≤ v → ∀ x ∈ E v, ∀ k < d.t,
        ⁅x, d.u k⁆ ∈ Subgroup.closure (E (v + 1)) ⊔ lcs G (v + 2) :=
      fun v hv => hHgen v (by omega)
    have key := lie_lemma d.t d.u Set.univ {ab : ℕ × ℕ | ab.1 < ab.2 ∧ ab.2 < d.t} E
      (fun ab hab => hab) hE1 hL2 hL0 hH1 hH2 hH3 w hw
    rw [hE] at key
    exact key

lemma cands_sup {d : Dat G} (hd : d.Hyp m) (v : ℕ) :
    cl ((d.cands v).map Ent.g) ⊔ lcs G (v + 1) = lcs G v := by
  have h1 := layer_sup hd.prime hd.card v (d.cands v) (d.cands_mem v)
  rw [← Y_eq] at h1
  rw [← h1]
  apply le_antisymm
  · refine sup_le (cl_le_of_forall fun x hx => ?_) (lcs_antitone (Nat.le_succ v))
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact d.Y_mem v e he
  · exact lie_app hd v

lemma span_drop {d : Dat G} (hd : d.Hyp m) :
    ∀ v ≤ m, lcs G v = cl (((d.full m).map Ent.g).drop (d.off v)) := by
  have hlen := d.full_length m
  suffices h : ∀ k v, v + k = m → lcs G v = cl (((d.full m).map Ent.g).drop (d.off v)) by
    intro v hv
    exact h (m - v) v (by omega)
  intro k
  induction k with
  | zero =>
    intro v hv
    rw [show v = m by omega, lcs_eq_bot_of_card hd.prime hd.card,
      List.drop_eq_nil_of_le (as := (d.full m).map Ent.g) (i := d.off m)
        (by rw [List.length_map, hlen]), cl_nil]
  | succ k ih =>
    intro v hv
    have hv1 := ih (v + 1) (by omega)
    obtain ⟨R, hR⟩ := d.full_append (show v + 1 ≤ m by omega)
    have hA : d.off v = ((d.full v).map Ent.g).length := by rw [List.length_map, full_length]
    have hB : d.off (v + 1) = ((d.full v).map Ent.g ++ (d.Y v).map Ent.g).length := by
      rw [List.length_append, List.length_map, List.length_map, full_length, off_succ]
    have hsplit : ((d.full m).map Ent.g).drop (d.off v) =
        (d.Y v).map Ent.g ++ ((d.full m).map Ent.g).drop (d.off (v + 1)) := by
      rw [hR]
      show ((d.full v ++ d.Y v ++ R).map Ent.g).drop (d.off v) =
        (d.Y v).map Ent.g ++ ((d.full v ++ d.Y v ++ R).map Ent.g).drop (d.off (v + 1))
      rw [List.map_append, List.map_append, hB, List.drop_append_length, hA, List.append_assoc,
        List.drop_append_length]
    rw [hsplit, cl_append, ← hv1]
    apply le_antisymm
    · exact lie_app hd v
    · refine sup_le (cl_le_of_forall fun x hx => ?_) (lcs_antitone (Nat.le_succ v))
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact d.Y_mem v e he

lemma card_drop {d : Dat G} (hd : d.Hyp m) :
    ∀ v ≤ m, Nat.card (lcs G v) = d.p ^ ((d.full m).length - d.off v) := by
  have hlen := d.full_length m
  suffices h : ∀ k v, v + k = m → Nat.card (lcs G v) = d.p ^ ((d.full m).length - d.off v) by
    intro v hv
    exact h (m - v) v (by omega)
  intro k
  induction k with
  | zero =>
    intro v hv
    rw [show v = m by omega, lcs_eq_bot_of_card hd.prime hd.card, Subgroup.card_bot, hlen,
      Nat.sub_self, pow_zero]
  | succ k ih =>
    intro v hv
    have hv1 := ih (v + 1) (by omega)
    have hmul := Subgroup.relIndex_mul_relIndex ⊥ (lcs G (v + 1)) (lcs G v) bot_le
      (lcs_antitone (Nat.le_succ v))
    rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left] at hmul
    have hcard := layer_card hd.prime hd.card v (d.cands v) (d.cands_mem v)
    rw [← Y_eq, cands_sup hd v] at hcard
    rw [← hmul, hv1, ← hcard, ← pow_add]
    congr 1
    have h1 := d.off_mono (show v + 1 ≤ m by omega)
    rw [off_succ] at h1 ⊢
    omega

lemma full_length_eq {d : Dat G} (hd : d.Hyp m) : (d.full m).length = m := by
  have h := card_drop hd 0 (Nat.zero_le m)
  rw [lcs_zero, Subgroup.card_top, hd.card, show d.off 0 = 0 from rfl, Nat.sub_zero] at h
  exact (Nat.pow_right_injective hd.prime.two_le h).symm

/-! ### The fields of `LGood` for `full m` -/

lemma good_lv_lt {d : Dat G} (hd : d.Hyp m) :
    ∀ i < (d.full m).length, (ent (d.full m) i).lv < (d.full m).length := by
  intro i hi
  obtain ⟨w, hw, r, hr, rfl⟩ := d.locate hi
  rw [d.ent_full hw hr, d.Y_lv w _ (ent_mem _ hr), full_length_eq hd]
  exact hw

lemma good_comm {d : Dat G} (hd : d.Hyp m) :
    ∀ i < (d.full m).length, ∀ a b, (ent (d.full m) i).df = some (some (a, b)) → a < i ∧ b < i ∧
      (∃ κ < d.t, b = d.pos κ) ∧ (ent (d.full m) i).lv = (ent (d.full m) a).lv + 1 ∧
      ((ent (d.full m) i).lv = 1 → ∃ ka kb, ka < kb ∧ kb < d.t ∧ a = d.pos ka ∧ b = d.pos kb ∧
        kb = (ent (d.full m) i).st) ∧
      (ent (d.full m) i).g = ⁅(ent (d.full m) a).g, (ent (d.full m) b).g⁆ := by
  intro i hi a b hdf
  obtain ⟨w, hw, r, hr, rfl⟩ := d.locate hi
  rw [d.ent_full hw hr] at hdf ⊢
  have hm1 : 1 ≤ m := by omega
  have hcore := core_Y0 hd
  have hY0 : ∀ κ < d.t, ent (d.full m) (d.pos κ) = ent d.Y0 (d.pos κ) := fun κ hκ =>
    d.full_prefix hm1 (show d.pos κ < d.off 1 from (hcore κ hκ).1)
  have hgu : ∀ κ < d.t, (ent (d.full m) (d.pos κ)).g = d.u κ ∧
      (ent (d.full m) (d.pos κ)).lv = 0 := by
    intro κ hκ
    rw [hY0 κ hκ]
    have hmem : ent d.Y0 (d.pos κ) ∈ d.Y 0 := ent_mem _ (hcore κ hκ).1
    exact ⟨(d.Y_ci 0 _ hmem κ (hcore κ hκ).2).2.1, d.Y_lv 0 _ hmem⟩
  obtain ⟨c, hc, -, -, -, -, hec | hec⟩ := d.Y_src w _ (ent_mem _ hr)
  swap
  · rw [hec.1] at hdf
    exact absurd hdf (by simp)
  rw [hec] at hdf ⊢
  rcases w with _ | _ | w
  · rw [(d.cands_df 0 c hc).2.mpr rfl] at hdf
    exact absurd hdf (by simp)
  · obtain ⟨a', b', hab, hb, rfl⟩ := (d.mem_cand1 c).mp hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hdf
    obtain ⟨rfl, rfl⟩ := hdf
    have ha' : a' < d.t := by omega
    have hoff : d.off 1 ≤ d.off (0 + 1) + r := Nat.le_add_right _ _
    refine ⟨lt_of_lt_of_le (hcore a' ha').1 hoff, lt_of_lt_of_le (hcore b' hb).1 hoff,
      ⟨b', hb, rfl⟩, ?_, fun _ => ⟨a', b', hab, hb, rfl, rfl, rfl⟩, ?_⟩
    · show 1 = _
      simp [(hgu a' ha').2]
    · show ⁅d.u a', d.u b'⁆ = _
      rw [(hgu a' ha').1, (hgu b' hb).1]
  · obtain ⟨r', hr', b', hb, rfl⟩ := (d.mem_commC _ _ _ c).mp hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hdf
    obtain ⟨rfl, rfl⟩ := hdf
    have hw1 : w + 1 < m := by omega
    have hoff1 : d.off 1 ≤ d.off (w + 1 + 1) := d.off_mono (by omega)
    have hoffs : d.off (w + 1 + 1) = d.off (w + 1) + (d.Y (w + 1)).length := d.off_succ (w + 1)
    have hea : ent (d.full m) (d.off (w + 1) + r') = ent (d.Y (w + 1)) r' := d.ent_full hw1 hr'
    refine ⟨by omega,
      lt_of_lt_of_le (show d.pos b' < d.off 1 from (hcore b' hb).1) (by omega), ⟨b', hb, rfl⟩, ?_,
      fun h => by have h' : w + 2 = 1 := h; omega, ?_⟩
    · show w + 2 = _
      rw [hea, d.Y_lv (w + 1) _ (ent_mem _ hr')]
    · show ⁅(ent (d.Y (w + 1)) r').g, d.u b'⁆ = _
      rw [hea, (hgu b' hb).1]

lemma good_core {d : Dat G} (hd : d.Hyp m) :
    ∀ κ < d.t, d.pos κ < (d.full m).length ∧ (ent (d.full m) (d.pos κ)).ci = some κ := by
  intro κ hκ
  have hc := core_Y0 hd κ hκ
  have hm1 : 1 ≤ m := by
    by_contra h0
    push_neg at h0
    have h' := hc.1
    rw [show d.Y0 = d.Y 0 from rfl, Y_nil hd (w := 0) (by omega)] at h'
    simp at h'
  have hoff : d.pos κ < d.off 1 := hc.1
  refine ⟨?_, ?_⟩
  · rw [full_length]
    exact lt_of_lt_of_le hoff (d.off_mono hm1)
  · rw [d.full_prefix hm1 hoff]
    exact hc.2

lemma good_steps {d : Dat G} (hd : d.Hyp m) :
    ∀ β, 1 ≤ β → β < d.t → ∃ i < (d.full m).length, (ent (d.full m) i).lv = 1 ∧
      (ent (d.full m) i).st = β := by
  intro β hβ1 hβ
  obtain ⟨e, he, hlv, hst⟩ := steps_Y1 hd β hβ1 hβ
  obtain ⟨r, hr, rfl⟩ := exists_ent_of_mem he
  have hm2 : 1 < m := by
    by_contra h0
    push_neg at h0
    rw [Y_nil hd (w := 1) h0] at hr
    simp at hr
  refine ⟨d.off 1 + r, ?_, ?_⟩
  · rw [full_length]
    have h1 : d.off 2 ≤ d.off m := d.off_mono hm2
    have h2 : d.off 2 = d.off 1 + (d.Y 1).length := d.off_succ 1
    omega
  · rw [d.ent_full hm2 hr]
    exact ⟨hlv, hst⟩

lemma good_span {d : Dat G} (hd : d.Hyp m) :
    ∀ w k, k ≤ (d.full m).length → (∀ i < (d.full m).length, i < k ↔ (ent (d.full m) i).lv < w) →
      lcs G w ≤ cl (((d.full m).map Ent.g).drop k) := by
  intro w k hk hcut
  by_cases hw : w ≤ m
  · have hoff : d.off w ≤ (d.full m).length := by rw [full_length]; exact d.off_mono hw
    have hkw : k = d.off w := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have h1 := (d.full_cut m (show k < (d.full m).length by omega) w).mp h
        have h2 := (hcut k (by omega)).mpr h1
        omega
      · have h1 := (hcut (d.off w) (by omega)).mp h
        have h2 := (d.full_cut m (show d.off w < (d.full m).length by omega) w).mpr h1
        omega
    rw [hkw]
    exact le_of_eq (span_drop hd w hw)
  · have hbot : lcs G w = ⊥ := by
      have h := lcs_antitone (D := G) (le_of_lt (not_le.mp hw))
      rw [lcs_eq_bot_of_card hd.prime hd.card] at h
      exact le_bot_iff.mp h
    rw [hbot]
    exact bot_le

lemma good_powrel {d : Dat G} (hd : d.Hyp m) :
    ∀ i < (d.full m).length, (ent (d.full m) i).g ^ d.p ∈
      cl (((d.full m).map Ent.g).drop (i + 1)) := by
  intro i hi
  obtain ⟨w, hw, r, hr, rfl⟩ := d.locate hi
  rw [d.ent_full hw hr]
  have hY := Y_eq d w
  have h := layer_powrel hd.prime hd.card w (d.cands w) (d.cands_mem w) r
    (by rw [← hY]; exact hr)
  rw [← hY, span_drop hd (w + 1) (Nat.succ_le_of_lt hw)] at h
  obtain ⟨R, hR⟩ := d.full_append (Nat.succ_le_of_lt hw)
  have hA : d.off w + r + 1 = ((d.full w).map Ent.g).length + (r + 1) := by
    rw [List.length_map, full_length]
    omega
  have hle : r + 1 ≤ ((d.Y w).map Ent.g).length := by
    rw [List.length_map]
    omega
  have hsplit : ((d.full m).map Ent.g).drop (d.off w + r + 1) =
      ((d.Y w).map Ent.g).drop (r + 1) ++ R.map Ent.g := by
    rw [hR]
    show ((d.full w ++ d.Y w ++ R).map Ent.g).drop (d.off w + r + 1) = _
    rw [List.map_append, List.map_append, List.append_assoc, hA, List.drop_length_add_append,
      List.drop_append_of_le_length hle]
  have hdrop : ((d.full m).map Ent.g).drop (d.off (w + 1)) = R.map Ent.g := by
    rw [hR]
    show ((d.full w ++ d.Y w ++ R).map Ent.g).drop (d.off (w + 1)) = _
    rw [List.map_append, List.map_append, off_succ]
    have hB : d.off w + (d.Y w).length = ((d.full w).map Ent.g ++ (d.Y w).map Ent.g).length := by
      rw [List.length_append, List.length_map, List.length_map, full_length]
    rw [hB, List.drop_append_length]
  rw [hdrop] at h
  rw [hsplit, cl_append]
  exact h

/-- All invariants of `full m`. -/
theorem good_full {d : Dat G} (hd : d.Hyp m) : LGood d.p d.t d.pos (d.full m) where
  lv_lt := good_lv_lt hd
  mono := good_mono d m
  free := good_free d m
  pow := good_pow d m
  comm := good_comm hd
  core := good_core hd
  ci := good_ci d m
  steps := good_steps hd
  st_range := good_st d m
  mem := good_mem d m
  span := good_span hd
  powrel := good_powrel hd

end Dat

/-! ## Theorem E -/

theorem existence {p : ℕ} (hp : p.Prime) (m : ℕ) (G : Type u) [Group G] [Finite G]
    (hG : Nat.card G = p ^ m) : ∃ (X : Fin m → G) (c : Code p m), Realizes X c := by
  obtain ⟨t, u, ht, hstr, htop⟩ := exists_strict_chain (G := G)
  haveI : Fintype G := Fintype.ofFinite G
  let d : Dat G := ⟨p, t, u, (Finset.univ : Finset G).toList⟩
  have hd : d.Hyp m := ⟨hp, hG, ht, hstr, htop, fun x => Finset.mem_toList.mpr (Finset.mem_univ x)⟩
  exact realizes_of_good hp.pos hG (Dat.good_full hd) (Dat.full_length_eq hd)

end OMA.SimsLite


-- ===== Main =====
/-! Assembly: isomorphism classes inject into codes (existence + rigidity), the code count
bounds them, and the arithmetic gives the step with `B = 84`. -/

namespace OMA.SimsLite

open scoped commutatorElement

section Main


theorem gg_le_card_code (p : ℕ) (hp : p.Prime) (m : ℕ) : Erdos1160.g (p ^ m) ≤ Nat.card (Code p m) := by
  classical
  unfold Erdos1160.g
  set S := (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})) ''
    {G : FiniteGrp.{0} | Nat.card G = p ^ m} with hS
  let Pr : Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) → Code p m → Prop :=
    fun s c => ∃ G : FiniteGrp.{0}, Quotient.mk _ G = s ∧ ∃ X : Fin m → G, Realizes X c
  have key : ∀ s ∈ S, ∃ c, Pr s c := by
    rintro s ⟨G, hG, rfl⟩
    obtain ⟨X, c, hc⟩ := existence hp m G hG
    exact ⟨c, G, rfl, X, hc⟩
  rcases S.eq_empty_or_nonempty with hE | ⟨s₀, hs₀⟩
  · rw [hE, Set.ncard_empty]
    exact Nat.zero_le _
  obtain ⟨c₀, -⟩ := key s₀ hs₀
  let F : Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) → Code p m :=
    fun s => if h : ∃ c, Pr s c then h.choose else c₀
  have hF : ∀ s ∈ S, Pr s (F s) := by
    intro s hs
    have h := key s hs
    simp only [F, dif_pos h]
    exact h.choose_spec
  have hinj : Set.InjOn F S := by
    intro s₁ h₁ s₂ h₂ heq
    obtain ⟨G₁, rfl, X₁, hX₁⟩ := hF s₁ h₁
    obtain ⟨G₂, rfl, X₂, hX₂⟩ := hF s₂ h₂
    rw [heq] at hX₁
    obtain ⟨e⟩ := rigidity hp X₁ X₂ _ hX₁ hX₂
    apply Quotient.sound
    exact ⟨CategoryTheory.InducedCategory.isoMk (MulEquiv.toGrpIso e)⟩
  have h := Set.ncard_le_ncard_of_injOn F (fun s _ => Set.mem_univ (F s)) hinj Set.finite_univ
  rwa [Set.ncard_univ] at h

lemma add_two_le_three_pow (a : ℕ) : a + 2 ≤ 3 ^ (a + 1) := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    rw [pow_succ]
    omega

theorem gg_three_pow (a : ℕ) : Erdos1160.g (3 ^ a) ^ 12 ≤ 3 ^ (a ^ 3 + 84 * (a + 1) ^ 2) := by
  have h1 : Erdos1160.g (3 ^ a) ≤ (a + 2) ^ (5 * a) * 3 ^ ((2 * a ^ 3 + 50 * a ^ 2) / 25) :=
    (gg_le_card_code 3 Nat.prime_three a).trans (card_code_le 3 a (by norm_num))
  set q := (2 * a ^ 3 + 50 * a ^ 2) / 25 with hq
  have hq25 : 25 * (12 * q) ≤ 25 * (a ^ 3 + 24 * a ^ 2) := by
    have := Nat.div_mul_le_self (2 * a ^ 3 + 50 * a ^ 2) 25
    rw [← hq] at this
    nlinarith [Nat.zero_le (a ^ 3)]
  have h12q : 12 * q ≤ a ^ 3 + 24 * a ^ 2 := Nat.le_of_mul_le_mul_left hq25 (by norm_num)
  have h2 : (a + 2) ^ (60 * a) ≤ 3 ^ ((a + 1) * (60 * a)) :=
    (Nat.pow_le_pow_left (add_two_le_three_pow a) _).trans_eq (pow_mul 3 (a + 1) (60 * a)).symm
  calc Erdos1160.g (3 ^ a) ^ 12 ≤ ((a + 2) ^ (5 * a) * 3 ^ q) ^ 12 := Nat.pow_le_pow_left h1 12
    _ = (a + 2) ^ (60 * a) * 3 ^ (12 * q) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, show 5 * a * 12 = 60 * a by ring,
          show q * 12 = 12 * q by ring]
    _ ≤ 3 ^ ((a + 1) * (60 * a)) * 3 ^ (a ^ 3 + 24 * a ^ 2) :=
        Nat.mul_le_mul h2 (Nat.pow_le_pow_right (by norm_num) h12q)
    _ = 3 ^ ((a + 1) * (60 * a) + (a ^ 3 + 24 * a ^ 2)) := (pow_add _ _ _).symm
    _ ≤ 3 ^ (a ^ 3 + 84 * (a + 1) ^ 2) := by
        apply Nat.pow_le_pow_right (by norm_num)
        nlinarith [Nat.zero_le a]

/-- The step, for the local copy `Erdos1160.g`. -/
theorem step_H2 : ∃ B : ℕ, ∀ a : ℕ, Erdos1160.g (3 ^ a) ^ 12 ≤ 3 ^ (a ^ 3 + B * (a + 1) ^ 2) :=
  ⟨84, gg_three_pow⟩


theorem gg_three_pow_25 (a : ℕ) :
    Erdos1160.g (3 ^ a) ^ 25 ≤ (a + 2) ^ (125 * a) * 3 ^ (2 * a ^ 3 + 50 * a ^ 2) := by
  have h1 : Erdos1160.g (3 ^ a) ≤ (a + 2) ^ (5 * a) * 3 ^ ((2 * a ^ 3 + 50 * a ^ 2) / 25) :=
    (gg_le_card_code 3 Nat.prime_three a).trans (card_code_le 3 a (by norm_num))
  set q := (2 * a ^ 3 + 50 * a ^ 2) / 25 with hq
  have hq25 : q * 25 ≤ 2 * a ^ 3 + 50 * a ^ 2 := by
    rw [hq]
    exact Nat.div_mul_le_self (2 * a ^ 3 + 50 * a ^ 2) 25
  calc Erdos1160.g (3 ^ a) ^ 25 ≤ ((a + 2) ^ (5 * a) * 3 ^ q) ^ 25 := Nat.pow_le_pow_left h1 25
    _ = (a + 2) ^ (125 * a) * 3 ^ (q * 25) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, show 5 * a * 25 = 125 * a by ring]
    _ ≤ (a + 2) ^ (125 * a) * 3 ^ (2 * a ^ 3 + 50 * a ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hq25)

end Main
end OMA.SimsLite


/-
The prescribed-Sylow bound follows by counting groups with marked Sylow
subgroups along elementary abelian chief factors. The coefficient E = 10
comes from charging each stage to the drop in the binary logarithm of the order.
The multiplication-table encoding and simple-summand dimension argument
are adapted from @wispiANt's work in PR #18023.
-/

open scoped BigOperators

namespace Erdos1160ChiefSeries

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]

private def d₁ (b : G → G → M) (x y z : G) : M := b y z - b x z + b x y

private def d₂ (c : G → G → G → M) (w x y z : G) : M :=
  c x y z - c w y z + c w x z - c w x y

private theorem extend_primitive (P : Subgroup G) (c : G → G → G → M)
    (equiv_c : ∀ g x y z, c (g*x) (g*y) (g*z) = g • c x y z)
    (closed : ∀ w x y z, d₂ c w x y z = 0)
    (b : P → P → M)
    (equiv_b : ∀ (g x y : P), b (g*x) (g*y) = (g : G) • b x y)
    (primitive : ∀ x y z : P, d₁ b x y z = c x y z) :
    ∃ B : G → G → M,
      (∀ (g : P) (x y : G), B (g*x) (g*y) = (g : G) • B x y) ∧
      (∀ x y z, d₁ B x y z = c x y z) := by
  classical
  let r (x : G) : P := ⟨x * (QuotientGroup.mk x⁻¹ : G ⧸ P).out, by
    have h := (QuotientGroup.out_eq' (QuotientGroup.mk x⁻¹ : G ⧸ P)).symm
    simpa only [inv_inv] using QuotientGroup.eq.mp h⟩
  have equiv_r (g : P) (x : G) : r ((g:G)*x) = g * r x := by
    apply Subtype.ext
    have hq : (QuotientGroup.mk ((g:G)*x)⁻¹ : G ⧸ P) = QuotientGroup.mk x⁻¹ := by
      apply QuotientGroup.eq.mpr
      simp [mul_assoc, g.property]
    change ((g : G)*x) * (QuotientGroup.mk ((g:G)*x)⁻¹ : G ⧸ P).out =
      (g : G) * (x * (QuotientGroup.mk x⁻¹ : G ⧸ P).out)
    rw [hq, mul_assoc]
  let B (x y : G) := b (r x) (r y) + c (r x) x y - c (r x) (r y) y
  refine ⟨B, ?_, ?_⟩
  · intro g x y
    simp only [B, equiv_r, equiv_b, Subgroup.coe_mul, equiv_c, smul_add, smul_sub]
  · intro x y z
    have h₁ := closed (r x) x y z
    have h₂ := closed (r x) (r y) y z
    have h₃ := closed (r x) (r y) (r z) z
    have h₄ := primitive (r x) (r y) (r z)
    unfold d₂ at h₁ h₂ h₃
    unfold d₁ at h₄ ⊢
    change B y z - B x z + B x y = _
    calc
      _ = (b (r y) (r z) - b (r x) (r z) + b (r x) (r y)) +
          (c x y z - c (r x) (r y) (r z)) -
          (c x y z - c (r x) y z + c (r x) x z - c (r x) x y) +
          (c (r y) y z - c (r x) y z + c (r x) (r y) z - c (r x) (r y) y) -
          (c (r y) (r z) z - c (r x) (r z) z + c (r x) (r y) z -
            c (r x) (r y) (r z)) := by dsimp [B]; abel
      _ = _ := by rw [h₁, h₂, h₃, h₄]; abel

private theorem average_primitive (P : Subgroup G) [Fintype (G ⧸ P)] (c : G → G → G → M)
    (equiv_c : ∀ g x y z, c (g*x) (g*y) (g*z) = g • c x y z)
    (b : G → G → M)
    (equiv_b : ∀ (g : P) (x y : G), b (g*x) (g*y) = (g : G) • b x y)
    (primitive : ∀ x y z, d₁ b x y z = c x y z) :
    ∃ B : G → G → M,
      (∀ (g x y : G), B (g*x) (g*y) = g • B x y) ∧
      (∀ x y z, d₁ B x y z = Fintype.card (G ⧸ P) • c x y z) := by
  classical
  let t (g x y : G) := g • b (g⁻¹*x) (g⁻¹*y)
  let f (q : G ⧸ P) (x y : G) := t q.out x y
  have ht (g h x y : G) : t (g*h) (g*x) (g*y) = g • t h x y := by
    simp [t, mul_smul, mul_assoc]
  have hf (g x y : G) : f (QuotientGroup.mk g) x y = t g x y := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (s := P) g
    change t (QuotientGroup.mk g : G ⧸ P).out x y = _
    rw [hh]
    simp only [t, mul_inv_rev, mul_assoc, mul_smul]
    exact congrArg (g • ·) (by
      have h' := equiv_b h⁻¹ (g⁻¹*x) (g⁻¹*y)
      change b ((h : G)⁻¹*(g⁻¹*x)) ((h : G)⁻¹*(g⁻¹*y)) =
        (h : G)⁻¹ • b (g⁻¹*x) (g⁻¹*y) at h'
      rw [h']
      simp)
  let B (x y : G) := ∑ q : G ⧸ P, f q x y
  refine ⟨B, ?_, ?_⟩
  · intro g x y
    have transport (q : G ⧸ P) : f (g • q) (g*x) (g*y) = g • f q x y := by
      induction q using Quotient.inductionOn' with
      | _ h =>
        change f (QuotientGroup.mk (g*h)) (g*x) (g*y) = g • f (QuotientGroup.mk h) x y
        rw [hf, hf, ht]
    calc
      B (g*x) (g*y) = ∑ q : G ⧸ P, f (g • q) (g*x) (g*y) :=
        (Equiv.sum_comp (MulAction.toPerm g : (G ⧸ P) ≃ (G ⧸ P))
          (fun q => f q (g*x) (g*y))).symm
      _ = g • B x y := by simp only [transport, B, Finset.smul_sum]
  · intro x y z
    unfold d₁
    change (∑ q : G ⧸ P, f q y z) - (∑ q : G ⧸ P, f q x z) +
      (∑ q : G ⧸ P, f q x y) = _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have local_eq (q : G ⧸ P) : f q y z - f q x z + f q x y = c x y z := by
      change t q.out y z - t q.out x z + t q.out x y = _
      simp only [t, ← smul_sub, ← smul_add]
      rw [← d₁, primitive, ← equiv_c]
      simp
    simp [local_eq]

theorem scaled_primitive_of_restriction (P : Subgroup G) [Fintype (G ⧸ P)]
    (c : G → G → G → M)
    (equiv_c : ∀ g x y z, c (g*x) (g*y) (g*z) = g • c x y z)
    (closed : ∀ w x y z, d₂ c w x y z = 0)
    (b : P → P → M)
    (equiv_b : ∀ (g x y : P), b (g*x) (g*y) = (g : G) • b x y)
    (primitive : ∀ x y z : P, d₁ b x y z = c x y z) :
    ∃ B : G → G → M,
      (∀ (g x y : G), B (g*x) (g*y) = g • B x y) ∧
      (∀ x y z, d₁ B x y z = Fintype.card (G ⧸ P) • c x y z) := by
  obtain ⟨B, equiv_B, primitive_B⟩ := extend_primitive P c equiv_c closed b equiv_b primitive
  exact average_primitive P c equiv_c B equiv_B primitive_B

/-- A homogeneous coboundary on a subgroup lifts when the index is invertible on the coefficients. -/
theorem primitive_of_restriction (P : Subgroup G) [Fintype (G ⧸ P)]
    (index_invertible : Function.Bijective (fun z : M => Fintype.card (G ⧸ P) • z))
    (c : G → G → G → M)
    (equiv_c : ∀ g x y z, c (g*x) (g*y) (g*z) = g • c x y z)
    (closed : ∀ w x y z, d₂ c w x y z = 0)
    (b : P → P → M)
    (equiv_b : ∀ (g x y : P), b (g*x) (g*y) = (g : G) • b x y)
    (primitive : ∀ x y z : P, d₁ b x y z = c x y z) :
    ∃ B : G → G → M,
      (∀ (g x y : G), B (g*x) (g*y) = g • B x y) ∧
      (∀ x y z, d₁ B x y z = c x y z) := by
  classical
  let n := Fintype.card (G ⧸ P)
  obtain ⟨B, equiv_B, primitive_B⟩ := scaled_primitive_of_restriction P c equiv_c closed b equiv_b primitive
  have preimage (x y : G) : ∃ m : M, n • m = B x y := index_invertible.2 (B x y)
  choose A hA using preimage
  refine ⟨A, ?_, ?_⟩
  · intro g x y
    apply index_invertible.1
    change n • A (g*x) (g*y) = n • (g • A x y)
    rw [hA, smul_comm n g, hA, equiv_B]
  · intro x y z
    apply index_invertible.1
    change n • (A y z - A x z + A x y) = n • c x y z
    rw [nsmul_add, nsmul_sub, hA, hA, hA]
    exact primitive_B x y z

/-- In degree two, a coboundary on a subgroup of invertible index is a global coboundary. -/
theorem two_cocycle_coboundary_of_restriction (P : Subgroup G) [Fintype (G ⧸ P)]
    (index_invertible : Function.Bijective (fun z : M => Fintype.card (G ⧸ P) • z))
    (c : G → G → M)
    (cocycle : ∀ x y z, x • c y z - c (x*y) z + c x (y*z) - c x y = 0)
    (b : P → M)
    (local_coboundary : ∀ x y : P, (x : G) • b y - b (x*y) + b x = c x y) :
    ∃ B : G → M, ∀ x y, x • B y - B (x*y) + B x = c x y := by
  let C (x y z : G) := x • c (x⁻¹*y) (y⁻¹*z)
  let bP (x y : P) := (x : G) • b (x⁻¹*y)
  have equiv_C (g x y z : G) : C (g*x) (g*y) (g*z) = g • C x y z := by
    simp [C, mul_assoc, mul_smul]
  have closed_C (w x y z : G) : d₂ C w x y z = 0 := by
    have h := congrArg (w • ·) (cocycle (w⁻¹*x) (x⁻¹*y) (y⁻¹*z))
    simpa [d₂, C, smul_sub, smul_add, ← mul_smul, mul_assoc] using h
  have equiv_bP (g x y : P) : bP (g*x) (g*y) = (g : G) • bP x y := by
    simp [bP, Subgroup.coe_mul, mul_assoc, mul_smul]
  have primitive_bP (x y z : P) : d₁ bP x y z = C x y z := by
    have h := congrArg ((x : G) • ·) (local_coboundary (x⁻¹*y) (y⁻¹*z))
    simpa [d₁, C, bP, Subgroup.coe_mul, smul_sub, smul_add, ← mul_smul, mul_assoc] using h
  obtain ⟨B, equiv_B, hB⟩ := primitive_of_restriction P index_invertible C equiv_C closed_C
    bP equiv_bP primitive_bP
  refine ⟨B 1, fun x y => ?_⟩
  have h := hB 1 x (x*y)
  have hxy : B x (x*y) = x • B 1 y := by simpa using equiv_B x 1 y
  simpa [d₁, C, hxy] using h

private theorem two_cocycles_equiv_of_restriction (P : Subgroup G) [Fintype (G ⧸ P)]
    (index_invertible : Function.Bijective (fun z : M => Fintype.card (G ⧸ P) • z))
    (c₁ c₂ : G → G → M)
    (closed₁ : ∀ x y z, x • c₁ y z - c₁ (x*y) z + c₁ x (y*z) - c₁ x y = 0)
    (closed₂ : ∀ x y z, x • c₂ y z - c₂ (x*y) z + c₂ x (y*z) - c₂ x y = 0)
    (b : P → M)
    (same : ∀ x y : P, (x : G) • b y - b (x*y) + b x = c₁ x y - c₂ x y) :
    ∃ B : G → M, ∀ x y, x • B y - B (x*y) + B x = c₁ x y - c₂ x y := by
  apply two_cocycle_coboundary_of_restriction P index_invertible (fun x y => c₁ x y - c₂ x y)
    _ b same
  intro x y z
  simp only [smul_sub]
  calc
    _ = (x • c₁ y z - c₁ (x*y) z + c₁ x (y*z) - c₁ x y) -
        (x • c₂ y z - c₂ (x*y) z + c₂ x (y*z) - c₂ x y) := by abel
    _ = 0 := by rw [closed₁, closed₂, sub_zero]

private theorem crossed_products_comparison {X Y : Type*} [Group X] [Group Y]
    (P : Subgroup G) [Fintype (G ⧸ P)]
    (index_invertible : Function.Bijective (fun z : M => Fintype.card (G ⧸ P) • z))
    (coordX : X ≃ M × G) (coordY : Y ≃ M × G)
    (c₁ c₂ : G → G → M)
    (closed₁ : ∀ x y z, x • c₁ y z - c₁ (x*y) z + c₁ x (y*z) - c₁ x y = 0)
    (closed₂ : ∀ x y z, x • c₂ y z - c₂ (x*y) z + c₂ x (y*z) - c₂ x y = 0)
    (mulX : ∀ x y,
      coordX (x*y) = let a := coordX x; let b := coordX y;
        (a.1 + a.2 • b.1 + c₁ a.2 b.2, a.2*b.2))
    (mulY : ∀ x y,
      coordY (x*y) = let a := coordY x; let b := coordY y;
        (a.1 + a.2 • b.1 + c₂ a.2 b.2, a.2*b.2))
    (b : P → M)
    (same : ∀ x y : P, (x : G) • b y - b (x*y) + b x = c₁ x y - c₂ x y) :
    ∃ e : X ≃* Y, ∃ B : G → M,
      (∀ g h, g • B h - B (g*h) + B g = c₁ g h - c₂ g h) ∧
      (∀ x, coordY (e x) = ((coordX x).1 + B (coordX x).2, (coordX x).2)) := by
  obtain ⟨B, hB⟩ := two_cocycles_equiv_of_restriction P index_invertible c₁ c₂ closed₁ closed₂ b same
  let shift : (M × G) ≃ (M × G) :=
    { toFun := fun x => (x.1 + B x.2, x.2)
      invFun := fun x => (x.1 - B x.2, x.2)
      left_inv := fun (a,g) => by simp
      right_inv := fun (a,g) => by simp }
  let e := coordX.trans (shift.trans coordY.symm)
  let eMul : X ≃* Y :=
    { toEquiv := e
      map_mul' := by
        intro x y
        apply coordY.injective
        change coordY (e (x*y)) = coordY (e x * e y)
        rw [mulY]
        simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, mulX, shift, Equiv.coe_fn_mk]
        congr 1
        rw [smul_add]
        have h := hB (coordX x).2 (coordX y).2
        have hc : c₁ (coordX x).2 (coordX y).2 =
            (coordX x).2 • B (coordX y).2 - B ((coordX x).2*(coordX y).2) +
              B (coordX x).2 + c₂ (coordX x).2 (coordX y).2 := by
          rw [h, sub_add_cancel]
        rw [hc]
        abel }
  exact ⟨eMul, B, hB, fun x => by simp [eMul, e, shift]⟩

section Extensions

variable {X : Type*} [Group X]
variable (S : GroupExtension (Multiplicative M) X G) (σ : S.Section)

private def normalForm (a : M × G) : X := S.inl (Multiplicative.ofAdd a.1) * σ a.2

omit [DistribMulAction G M] in
private theorem normalForm_bijective : Function.Bijective (normalForm S σ) := by
  constructor
  · rintro ⟨a,g⟩ ⟨b,h⟩ eq
    have eq' := congrArg S.rightHom eq
    have hg : g = h := by simpa [normalForm] using eq'
    subst h
    have ab : S.inl (Multiplicative.ofAdd a) = S.inl (Multiplicative.ofAdd b) :=
      mul_right_cancel eq
    exact Prod.ext (congrArg Multiplicative.toAdd (S.inl_injective ab)) rfl
  · intro x
    have mem : x * (σ (S.rightHom x))⁻¹ ∈ S.inl.range := by
      simp [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
    obtain ⟨a,ha⟩ := mem
    exact ⟨(a.toAdd, S.rightHom x), by simp [normalForm, ha]⟩

/-- The factor set of a section of a group extension with abelian kernel. -/
noncomputable def factorSet (g h : G) : M :=
  (Classical.choose (σ.mul_mul_mul_inv_mem_range_inl g h)).toAdd

omit [DistribMulAction G M] in
private theorem factorSet_spec (g h : G) :
    S.inl (Multiplicative.ofAdd (factorSet S σ g h)) * σ (g*h) = σ g * σ h := by
  have h₀ := Classical.choose_spec (σ.mul_mul_mul_inv_mem_range_inl g h)
  change S.inl (Multiplicative.ofAdd (factorSet S σ g h)) = _ at h₀
  simp [h₀]

private theorem normalForm_mul
    (action : ∀ g a, σ g * S.inl (Multiplicative.ofAdd a) =
      S.inl (Multiplicative.ofAdd (g • a)) * σ g)
    (a b : M) (g h : G) :
    normalForm S σ (a,g) * normalForm S σ (b,h) =
      normalForm S σ (a + g • b + factorSet S σ g h, g*h) := by
  change (S.inl (Multiplicative.ofAdd a) * σ g) *
    (S.inl (Multiplicative.ofAdd b) * σ h) = _
  calc
    _ = S.inl (Multiplicative.ofAdd a) * (σ g * S.inl (Multiplicative.ofAdd b)) * σ h := by
      simp [mul_assoc]
    _ = (S.inl (Multiplicative.ofAdd a) * S.inl (Multiplicative.ofAdd (g • b))) *
        (σ g * σ h) := by rw [action]; simp [mul_assoc]
    _ = _ := by
      rw [← factorSet_spec S σ]
      unfold normalForm
      rw [← mul_assoc (S.inl (Multiplicative.ofAdd a) *
        S.inl (Multiplicative.ofAdd (g • b))), ← map_mul, ← map_mul]
      rfl

private theorem factorSet_cocycle
    (action : ∀ g a, σ g * S.inl (Multiplicative.ofAdd a) =
      S.inl (Multiplicative.ofAdd (g • a)) * σ g) (x y z : G) :
    x • factorSet S σ y z - factorSet S σ (x*y) z +
      factorSet S σ x (y*z) - factorSet S σ x y = 0 := by
  have eq := mul_assoc (normalForm S σ (0,x)) (normalForm S σ (0,y)) (normalForm S σ (0,z))
  simp only [normalForm_mul S σ action, smul_zero, zero_add, add_zero] at eq
  have h := congrArg Prod.fst ((normalForm_bijective S σ).1 eq)
  calc
    _ = (x • factorSet S σ y z + factorSet S σ x (y*z)) -
        (factorSet S σ x y + factorSet S σ (x*y) z) := by abel
    _ = 0 := sub_eq_zero.mpr h.symm

private theorem coord_mul
    (action : ∀ g a, σ g * S.inl (Multiplicative.ofAdd a) =
      S.inl (Multiplicative.ofAdd (g • a)) * σ g)
    (x y : X) :
    let coord := (Equiv.ofBijective (normalForm S σ) (normalForm_bijective S σ)).symm
    coord (x*y) = let a := coord x; let b := coord y;
      (a.1 + a.2 • b.1 + factorSet S σ a.2 b.2, a.2*b.2) := by
  let e := Equiv.ofBijective (normalForm S σ) (normalForm_bijective S σ)
  change e.symm (x*y) = _
  apply e.injective
  rw [Equiv.apply_symm_apply]
  change x*y = normalForm S σ _
  rw [← normalForm_mul S σ action]
  exact congrArg₂ (· * ·) (e.apply_symm_apply x).symm (e.apply_symm_apply y).symm

omit [DistribMulAction G M] in
private theorem coord_rightHom (x : X) :
    (((Equiv.ofBijective (normalForm S σ) (normalForm_bijective S σ)).symm x).2) = S.rightHom x := by
  let e := Equiv.ofBijective (normalForm S σ) (normalForm_bijective S σ)
  have h := congrArg S.rightHom (e.apply_symm_apply x)
  change S.rightHom (normalForm S σ (e.symm x)) = S.rightHom x at h
  simpa [normalForm] using h

omit [DistribMulAction G M] in
private theorem coord_inl (a : Multiplicative M) :
    (Equiv.ofBijective (normalForm S σ) (normalForm_bijective S σ)).symm (S.inl a) =
    (a.toAdd - factorSet S σ 1 1, (1:G)) := by
  let e := Equiv.ofBijective (normalForm S σ) (normalForm_bijective S σ)
  change e.symm (S.inl a) = _
  apply e.injective
  rw [Equiv.apply_symm_apply]
  have h : S.inl (Multiplicative.ofAdd (factorSet S σ 1 1)) = σ 1 := by
    apply mul_right_cancel (b := σ 1)
    simpa using factorSet_spec S σ 1 1
  change _ = S.inl (Multiplicative.ofAdd (a.toAdd - factorSet S σ 1 1)) * σ 1
  rw [← h, ← map_mul, ← ofAdd_add, sub_add_cancel]
  rfl

/-- With a common action, group extensions are isomorphic when the selected
    factor sets differ by a coboundary on a subgroup of invertible index. -/
theorem extensions_equiv_of_restriction {Y : Type*} [Group Y]
    (T : GroupExtension (Multiplicative M) Y G) (τ : T.Section)
    (P : Subgroup G) [Fintype (G ⧸ P)]
    (index_invertible : Function.Bijective (fun z : M => Fintype.card (G ⧸ P) • z))
    (actionS : ∀ g a, σ g * S.inl (Multiplicative.ofAdd a) =
      S.inl (Multiplicative.ofAdd (g • a)) * σ g)
    (actionT : ∀ g a, τ g * T.inl (Multiplicative.ofAdd a) =
      T.inl (Multiplicative.ofAdd (g • a)) * τ g)
    (b : P → M)
    (same : ∀ g h : P, (g : G) • b h - b (g*h) + b g =
      factorSet S σ g h - factorSet T τ g h) : Nonempty (S.Equiv T) := by
  let xCoord := (Equiv.ofBijective (normalForm S σ) (normalForm_bijective S σ)).symm
  let yCoord := (Equiv.ofBijective (normalForm T τ) (normalForm_bijective T τ)).symm
  obtain ⟨e, B, hB, coord⟩ := crossed_products_comparison P index_invertible xCoord yCoord
    (factorSet S σ) (factorSet T τ) (factorSet_cocycle S σ actionS) (factorSet_cocycle T τ actionT)
    (coord_mul S σ actionS) (coord_mul T τ actionT) b same
  refine ⟨{ __ := e, inl_comm := ?_, rightHom_comm := ?_ }⟩
  · funext a
    change e (S.inl a) = T.inl a
    apply yCoord.injective
    rw [coord, coord_inl S σ a, coord_inl T τ a]
    have atOne : B 1 = factorSet S σ 1 1 - factorSet T τ 1 1 := by
      simpa using hB 1 1
    simp only [atOne]
    congr 1
    abel
  · funext x
    change T.rightHom (e x) = S.rightHom x
    rw [← coord_rightHom T τ (e x), ← coord_rightHom S σ x, coord]

/-- For a common action on an abelian kernel, a compatible local map determines
    the global extension up to an equivalence preserving the kernel and quotient. -/
theorem extensions_equiv_of_local_map {Y : Type*} [Group Y]
    (T : GroupExtension (Multiplicative M) Y G) (τ : T.Section)
    (P : Subgroup G) [Fintype (G ⧸ P)]
    (index_invertible : Function.Bijective (fun z : M => Fintype.card (G ⧸ P) • z))
    (actionS : ∀ g a, σ g * S.inl (Multiplicative.ofAdd a) =
      S.inl (Multiplicative.ofAdd (g • a)) * σ g)
    (actionT : ∀ g a, τ g * T.inl (Multiplicative.ofAdd a) =
      T.inl (Multiplicative.ofAdd (g • a)) * τ g)
    (f : P.comap S.rightHom →* Y)
    (f_inl : ∀ a : Multiplicative M, f ⟨S.inl a, by
      change S.rightHom (S.inl a) ∈ P
      rw [S.rightHom_inl]
      exact P.one_mem⟩ = T.inl a)
    (f_proj : ∀ x, T.rightHom (f x) = S.rightHom x) : Nonempty (S.Equiv T) := by
  let s (g : P) : P.comap S.rightHom := ⟨σ g, by
    change S.rightHom (σ g) ∈ P
    rw [σ.rightHom_section]
    exact g.property⟩
  have eqInl (g : P) : ∃ a : Multiplicative M, T.inl a * τ g = f (s g) := by
    have hz : f (s g) * (τ g)⁻¹ ∈ T.inl.range := by
      simp [T.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, f_proj, s]
    obtain ⟨a,ha⟩ := hz
    exact ⟨a, by simp [ha]⟩
  choose d hd using eqInl
  let b (g : P) := (d g).toAdd
  have hb (g : P) : normalForm T τ (b g, (g:G)) = f (s g) := hd g
  apply extensions_equiv_of_restriction S σ T τ P index_invertible actionS actionT b
  intro g h
  let kern (a : Multiplicative M) : P.comap S.rightHom := ⟨S.inl a, by
    change S.rightHom (S.inl a) ∈ P
    rw [S.rightHom_inl]
    exact P.one_mem⟩
  have law : kern (Multiplicative.ofAdd (factorSet S σ g h)) * s (g*h) = s g * s h := by
    apply Subtype.ext
    exact factorSet_spec S σ g h
  have law' := congrArg f law
  rw [map_mul, map_mul] at law'
  change f _ * f (s (g*h)) = f (s g) * f (s h) at law'
  rw [show f (kern (Multiplicative.ofAdd (factorSet S σ g h))) = _ from f_inl _,
    ← hb, ← hb, ← hb, normalForm_mul T τ actionT] at law'
  have same : normalForm T τ (factorSet S σ g h + b (g*h), (g:G)*(h:G)) =
      normalForm T τ (b g + (g:G) • b h + factorSet T τ g h, (g:G)*(h:G)) := by
    unfold normalForm
    rw [show Multiplicative.ofAdd (factorSet S σ g h + b (g*h)) =
      Multiplicative.ofAdd (factorSet S σ g h) * Multiplicative.ofAdd (b (g*h)) from rfl,
      map_mul, mul_assoc]
    exact law'
  have he := congrArg Prod.fst ((normalForm_bijective T τ).1 same)
  change factorSet S σ g h + b (g*h) = b g + (g:G) • b h + factorSet T τ g h at he
  calc
    _ = (b g + (g:G) • b h + factorSet T τ g h) - b (g*h) - factorSet T τ g h := by abel
    _ = _ := by rw [← he]; abel

end Extensions

/-- The finite-group averaging argument for crossed homomorphisms. -/
theorem crossed_hom_principal [Fintype G]
    (index_invertible : Function.Bijective (fun z : M => Fintype.card G • z))
    (b : G → M) (crossed : ∀ x y, b (x*y) = b x + x • b y) :
    ∃ a : M, ∀ x, b x = a - x • a := by
  classical
  let S : M := ∑ x : G, b x
  obtain ⟨a, ha⟩ := index_invertible.2 S
  change Fintype.card G • a = S at ha
  refine ⟨a, ?_⟩
  intro x
  have h : Fintype.card G • b x + x • S = S := by
    calc
      _ = ∑ y : G, (b x + x • b y) := by simp [S, Finset.sum_add_distrib, Finset.smul_sum]
      _ = ∑ y : G, b (x*y) := by simp only [crossed]
      _ = S := Equiv.sum_comp (Equiv.mulLeft x) b
  apply index_invertible.1
  change Fintype.card G • b x = Fintype.card G • (a - x • a)
  rw [nsmul_sub, smul_comm (Fintype.card G) x, ha]
  exact eq_sub_of_add_eq h

/-- With the quotient map and a subgroup restriction fixed, each of the
    remaining generators contributes at most one kernel element of choice. -/
theorem marked_lifts_card_le {N X Q U : Type*} [Group N] [Group X] [Group Q] [Group U]
    [Finite N] (S : GroupExtension N X Q) (K : Subgroup U) (mark : K →* X) (proj : U →* Q)
    {d : ℕ} (v : Fin d → U) (generate : Subgroup.closure ((K : Set U) ∪ Set.range v) = ⊤) :
    Nat.card {f : U →* X // (∀ k : K, f k = mark k) ∧ ∀ u, S.rightHom (f u) = proj u} ≤
      Nat.card N ^ d := by
  classical
  let T := {f : U →* X // (∀ k : K, f k = mark k) ∧ ∀ u, S.rightHom (f u) = proj u}
  change Nat.card T ≤ _
  by_cases nonempty : Nonempty T
  · let base := Classical.choice nonempty
    have witness (f : T) (i : Fin d) : ∃ a : N, S.inl a = f.val (v i) * (base.val (v i))⁻¹ := by
      change f.val (v i) * (base.val (v i))⁻¹ ∈ S.inl.range
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
        f.property.2, base.property.2, mul_inv_cancel]
    choose encode hencode using witness
    have injective : Function.Injective encode := by
      intro f g h
      apply Subtype.ext
      apply MonoidHom.eq_of_eqOn_dense generate
      rintro u (hk | ⟨i, rfl⟩)
      · exact (f.property.1 ⟨u,hk⟩).trans (g.property.1 ⟨u,hk⟩).symm
      · apply mul_right_cancel (b := (base.val (v i))⁻¹)
        rw [← hencode f i, ← hencode g i, h]
    simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective encode injective
  · have h : IsEmpty T := ⟨fun x => nonempty ⟨x⟩⟩
    rw [Nat.card_eq_zero.mpr (.inl h)]
    exact Nat.zero_le _

omit [DistribMulAction G M] in
/-- The index of a Sylow subgroup acts invertibly on coefficients over the prime field. -/
theorem sylow_index_invertible {p : ℕ} [Fact p.Prime] [Module (ZMod p) M]
    (P : Sylow p G) [Fintype (G ⧸ (P : Subgroup G))] [(P : Subgroup G).FiniteIndex] :
    Function.Bijective (fun z : M => Fintype.card (G ⧸ (P : Subgroup G)) • z) := by
  have hdvd : ¬ p ∣ Fintype.card (G ⧸ (P : Subgroup G)) := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
    exact P.not_dvd_index
  have hn : (Fintype.card (G ⧸ (P : Subgroup G)) : ZMod p) ≠ 0 :=
    fun h => hdvd ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hu := (isUnit_iff_ne_zero.mpr hn).smul_bijective (β := M)
  simpa only [Nat.cast_smul_eq_nsmul] using hu

end Erdos1160ChiefSeries

namespace Erdos1160ChiefSeries

/-- At most `finrank F U` simple summands of a semisimple finite-dimensional module
are needed to represent all its simple quotients. -/
private theorem quotient_catalogue (F A U : Type*) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup U] [Module A U] [Module F U] [IsScalarTower F A U]
    [Module.Finite F U] [IsSemisimpleModule A U] :
    ∃ C : Finset (Submodule A U), C.card ≤ Module.finrank F U ∧
      ∀ (V : Type) [AddCommGroup V] [Module A V] [IsSimpleModule A V] (f : U →ₗ[A] V),
        f ≠ 0 → ∃ I ∈ C, Nonempty (I ≃ₗ[A] V) := by
  classical
  obtain ⟨S, independent, top, simple⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top A U
  have nonzero (I : S) : ∃ v : U, v ∈ I.val ∧ v ≠ 0 := by
    let _ := simple I.val I.property
    let _ := IsSimpleModule.nontrivial A I.val
    obtain ⟨v,hv⟩ := exists_ne (0 : I.val)
    exact ⟨v, v.property, fun h => hv (Subtype.ext h)⟩
  choose v hv hn using nonzero
  have indepF : iSupIndep (fun I : S => I.val.restrictScalars F) := by
    apply iSupIndep_def.mpr
    intro I
    simpa only [← Submodule.restrictScalars_iSup, Submodule.disjoint_restrictScalars_iff] using
      (iSupIndep_def.mp ((sSupIndep_iff S).mp independent) I)
  have lin := indepF.linearIndependent _ hv hn
  let _ : Finite S := lin.finite
  let finite : S.Finite := Set.toFinite _
  let _ := finite.fintype
  refine ⟨finite.toFinset, ?_, ?_⟩
  · simpa using lin.fintype_card_le_finrank
  · intro V _ _ _ f hf
    have nz : ∃ I ∈ S, f.comp I.subtype ≠ 0 := by
      by_contra! hz
      apply hf
      have le : sSup S ≤ LinearMap.ker f := by
        apply sSup_le
        intro I hI x hx
        have e := LinearMap.congr_fun (hz I hI) ⟨x,hx⟩
        exact e
      rw [top] at le
      exact LinearMap.ker_eq_top.mp (top_le_iff.mp le)
    obtain ⟨I,hI,hi⟩ := nz
    let _ := simple I hI
    exact ⟨I, finite.mem_toFinset.mpr hI, ⟨LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero hi)⟩⟩

/-- All simple modules over a finite-dimensional algebra occur in the semisimple top
of its regular module. This works even when the characteristic divides the group order. -/
theorem finite_algebra_simple_catalogue (F A : Type) [Field F] [Ring A] [Algebra F A]
    [Module.Finite F A] :
    ∃ C : Finset (Submodule A (A ⧸ Module.jacobson A A)), C.card ≤ Module.finrank F A ∧
      ∀ (V : Type) [AddCommGroup V] [Module A V] [IsSimpleModule A V],
        ∃ I ∈ C, Nonempty (I ≃ₗ[A] V) := by
  classical
  let J := Module.jacobson A A
  let _ : IsArtinian A A := isArtinian_of_tower F inferInstance
  let _ : IsSemisimpleModule A (A ⧸ J) :=
    (IsArtinian.isSemisimpleModule_iff_jacobson (R := A) (M := A ⧸ J)).mpr
      (Module.jacobson_quotient_jacobson A A)
  obtain ⟨C, size, cover⟩ := quotient_catalogue F A (A ⧸ J)
  refine ⟨C, size.trans ?_, ?_⟩
  · exact LinearMap.finrank_le_finrank_of_surjective (f := J.mkQ.restrictScalars F)
      (Submodule.Quotient.mk_surjective J)
  · intro V _ _ _
    let _ := IsSimpleModule.nontrivial A V
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    let f : A →ₗ[A] V := LinearMap.toSpanSingleton A V v
    have hJ : J ≤ LinearMap.ker f := IsSemisimpleModule.jacobson_le_ker A A A V f
    let b := J.liftQ f hJ
    have hb : b ≠ 0 := by
      intro h
      apply hv
      have e := LinearMap.congr_fun h (J.mkQ 1)
      change (J.liftQ f hJ) (Submodule.Quotient.mk (1:A)) = 0 at e
      rw [Submodule.liftQ_apply] at e
      change LinearMap.toSpanSingleton A V v 1 = 0 at e
      rwa [LinearMap.toSpanSingleton_apply_one] at e
    exact cover V b hb

/-- Simple group-algebra modules admit a catalogue of size at most the group order. -/
theorem group_algebra_simple_catalogue (F Q : Type) [Field F] [Group Q] [Finite Q] :
    ∃ C : Finset (Submodule (MonoidAlgebra F Q)
        (MonoidAlgebra F Q ⧸ Module.jacobson (MonoidAlgebra F Q) (MonoidAlgebra F Q))),
      C.card ≤ Nat.card Q ∧
      ∀ (V : Type) [AddCommGroup V] [Module (MonoidAlgebra F Q) V]
        [IsSimpleModule (MonoidAlgebra F Q) V], ∃ I ∈ C, Nonempty (I ≃ₗ[MonoidAlgebra F Q] V) := by
  classical
  let _ := Fintype.ofFinite Q
  let basis := MonoidAlgebra.basis Q F
  let _ : Module.Finite F (MonoidAlgebra F Q) := Module.Finite.of_basis basis
  obtain ⟨C,size,cover⟩ := finite_algebra_simple_catalogue F (MonoidAlgebra F Q)
  exact ⟨C, by simpa [Module.finrank_eq_card_basis basis, Nat.card_eq_fintype_card] using size, cover⟩

private noncomputable def comparisonLinearEquiv {F Q V : Type} [Field F] [Group Q]
    [AddCommGroup V] [Module F V] {ρ σ : Representation F Q V}
    (e : ρ.asModule ≃ₗ[MonoidAlgebra F Q] σ.asModule) : V ≃ₗ[F] V :=
  ρ.asModuleEquiv.symm.trans ((e.restrictScalars F).trans σ.asModuleEquiv)

private theorem comparisonLinearEquiv_intertwines {F Q V : Type} [Field F] [Group Q]
    [AddCommGroup V] [Module F V] {ρ σ : Representation F Q V}
    (e : ρ.asModule ≃ₗ[MonoidAlgebra F Q] σ.asModule) (g : Q) (x : V) :
    comparisonLinearEquiv e (ρ g x) = σ g (comparisonLinearEquiv e x) := by
  apply σ.asModuleEquiv.symm.injective
  change σ.asModuleEquiv.symm (σ.asModuleEquiv (e (ρ.asModuleEquiv.symm (ρ g x)))) = _
  rw [LinearEquiv.symm_apply_apply, ρ.asModuleEquiv_symm_map_rho,
    σ.asModuleEquiv_symm_map_rho, LinearEquiv.map_smul]
  simp [comparisonLinearEquiv]
  rfl

private theorem linear_aut_card_bound (F V : Type) [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] [Finite V] : Nat.card (V ≃ₗ[F] V) ≤ Nat.card V ^ Module.finrank F V := by
  classical
  let b := Module.finBasis F V
  let code (e : V ≃ₗ[F] V) (i : Fin (Module.finrank F V)) : V := e (b i)
  have inj : Function.Injective code := by
    intro e f h
    apply LinearEquiv.toLinearMap_injective
    apply b.ext
    intro i
    exact congrFun h i
  simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective code inj

/-- Count exact irreducible actions on a specified finite vector space. No coprimality
assumption on the order of the acting group is needed. -/
theorem irreducible_actions_card_bound (F Q V : Type) [Field F] [Group Q] [Finite Q]
    [AddCommGroup V] [Module F V] [Finite V] [Module.Finite F V] :
    Nat.card {ρ : Representation F Q V // IsSimpleModule (MonoidAlgebra F Q) ρ.asModule} ≤
      Nat.card Q * Nat.card V ^ Module.finrank F V := by
  classical
  let A := MonoidAlgebra F Q
  let I := {ρ : Representation F Q V // IsSimpleModule A ρ.asModule}
  change Nat.card I ≤ _
  by_cases nonempty : Nonempty I
  · let defaultAction := Classical.choice nonempty
    obtain ⟨C, size, cover⟩ := group_algebra_simple_catalogue F Q
    have catalogue (i : I) : ∃ L ∈ C, Nonempty (L ≃ₗ[A] i.val.asModule) := by
      let _ := i.property
      exact cover i.val.asModule
    choose label mem iso using catalogue
    let codeClass (i : I) : C := ⟨label i, mem i⟩
    let rep (c : C) : I := if h : ∃ i, codeClass i = c then h.choose else defaultAction
    have rep_class (i : I) : codeClass (rep (codeClass i)) = codeClass i := by
      have h : ∃ j, codeClass j = codeClass i := ⟨i,rfl⟩
      simpa only [rep, dif_pos h] using h.choose_spec
    have same (i : I) : Nonempty ((rep (codeClass i)).val.asModule ≃ₗ[A] i.val.asModule) := by
      have eq : label (rep (codeClass i)) = label i := congrArg Subtype.val (rep_class i)
      have h : Nonempty (label (rep (codeClass i)) ≃ₗ[A] i.val.asModule) := eq.symm ▸ iso i
      exact ⟨(iso (rep (codeClass i))).some.symm.trans h.some⟩
    let enc (i : I) : C × (V ≃ₗ[F] V) := ⟨codeClass i, comparisonLinearEquiv (same i).some⟩
    have compat (i : I) (g : Q) (x : V) :
        (enc i).2 ((rep (enc i).1).val g x) = i.val g ((enc i).2 x) :=
      comparisonLinearEquiv_intertwines (same i).some g x
    have inj : Function.Injective enc := by
      intro i j eq
      apply Subtype.ext
      ext g x
      obtain ⟨y,rfl⟩ := (enc j).2.surjective x
      have h := compat i g y
      rw [eq] at h
      exact h.symm.trans (compat j g y)
    let _ : Finite (V ≃ₗ[F] V) := Finite.of_injective
      (fun e : V ≃ₗ[F] V => (e : V → V)) DFunLike.coe_injective
    calc
      _ ≤ Nat.card (C × (V ≃ₗ[F] V)) := Nat.card_le_card_of_injective enc inj
      _ = C.card * Nat.card (V ≃ₗ[F] V) := by
        rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ↥C), Fintype.card_coe]
      _ ≤ _ := Nat.mul_le_mul size (linear_aut_card_bound F V)
  · have h : IsEmpty I := ⟨fun x => nonempty ⟨x⟩⟩
    rw [Nat.card_eq_zero.mpr (.inl h)]
    exact Nat.zero_le _

end Erdos1160ChiefSeries

namespace Erdos1160ChiefSeries

variable {M G Q : Type} [AddCommGroup M] [Group G] [Group Q]

private theorem conjugation_ker (S : GroupExtension (Multiplicative M) G Q) :
    S.rightHom.ker ≤ S.conjAct.ker := by
  intro x hx
  rw [← S.range_inl_eq_ker_rightHom] at hx
  obtain ⟨a,rfl⟩ := hx
  apply MonoidHom.mem_ker.mpr
  apply MulEquiv.ext
  intro b
  change S.conjAct (S.inl a) b = b
  apply S.inl_injective
  rw [S.inl_conjAct_comm]
  rw [← map_mul, ← map_inv, ← map_mul, mul_comm a b, mul_assoc, mul_inv_cancel, mul_one]

/-- Conjugation on an abelian kernel factors through the quotient. -/
noncomputable def quotientConjugation (S : GroupExtension (Multiplicative M) G Q) :
    Q →* MulAut (Multiplicative M) :=
  S.rightHom.liftOfSurjective S.rightHom_surjective ⟨S.conjAct, conjugation_ker S⟩

@[simp] theorem quotientConjugation_projection (S : GroupExtension (Multiplicative M) G Q) (x : G) :
    quotientConjugation S (S.rightHom x) = S.conjAct x := by
  unfold quotientConjugation
  rw [MonoidHom.liftOfRightInverse_comp_apply]

private def addMap (f : MulAut (Multiplicative M)) : M →+ M where
  toFun x := (f (Multiplicative.ofAdd x)).toAdd
  map_zero' := congrArg Multiplicative.toAdd (map_one f)
  map_add' x y := congrArg Multiplicative.toAdd (map_mul f (Multiplicative.ofAdd x) (Multiplicative.ofAdd y))

variable {p : ℕ} [Module (ZMod p) M]

/-- The representation of the quotient on an elementary abelian kernel. -/
noncomputable def kernelRepresentation (S : GroupExtension (Multiplicative M) G Q) :
    Representation (ZMod p) Q M where
  toFun q := (addMap (quotientConjugation S q)).toZModLinearMap p
  map_one' := by rw [map_one]; ext x; rfl
  map_mul' x y := by rw [map_mul]; ext a; rfl

@[simp] theorem kernelRepresentation_projection (S : GroupExtension (Multiplicative M) G Q)
    (x : G) (a : Multiplicative M) :
    (kernelRepresentation (p := p) S) (S.rightHom x) a.toAdd = (S.conjAct x a).toAdd := by
  change (quotientConjugation S (S.rightHom x) a).toAdd = _
  rw [quotientConjugation_projection]

/-- The associated action is exactly conjugation by a lift of the quotient element. -/
theorem kernelRepresentation_section (S : GroupExtension (Multiplicative M) G Q) (σ : S.Section)
    (q : Q) (a : M) :
    σ q * S.inl (Multiplicative.ofAdd a) =
      S.inl (Multiplicative.ofAdd (kernelRepresentation (p := p) S q a)) * σ q := by
  have eq := kernelRepresentation_projection (p := p) S (σ q) (Multiplicative.ofAdd a)
  rw [σ.rightHom_section] at eq
  change (kernelRepresentation (p := p) S) q a = _ at eq
  rw [eq]
  change σ q * S.inl (Multiplicative.ofAdd a) =
    S.inl (S.conjAct (σ q) (Multiplicative.ofAdd a)) * σ q
  rw [S.inl_conjAct_comm, inv_mul_cancel_right]

/-- The action on a minimal nontrivial normal elementary abelian kernel is simple. -/
theorem kernelRepresentation_simple (S : GroupExtension (Multiplicative M) G Q) [Nontrivial M]
    (minimal : ∀ N : Subgroup G, N.Normal → N ≤ S.inl.range → N = ⊥ ∨ N = S.inl.range) :
    IsSimpleModule (MonoidAlgebra (ZMod p) Q) (kernelRepresentation (p := p) S).asModule := by
  let ρ := kernelRepresentation (p := p) S
  let A := MonoidAlgebra (ZMod p) Q
  apply (isSimpleModule_iff A ρ.asModule).mpr
  have nt : Nontrivial ρ.asModule := ρ.asModuleEquiv.symm.injective.nontrivial
  let _ := nt
  refine { eq_bot_or_eq_top := ?_ }
  intro W
  let K : Subgroup (Multiplicative M) :=
    { carrier := {a | ρ.asModuleEquiv.symm a.toAdd ∈ W}
      one_mem' := by change ρ.asModuleEquiv.symm 0 ∈ W; simp
      mul_mem' := fun {a b} ha hb => by
        change ρ.asModuleEquiv.symm (a.toAdd+b.toAdd) ∈ W
        rw [map_add]
        exact W.add_mem ha hb
      inv_mem' := fun {a} ha => by
        change ρ.asModuleEquiv.symm (-a.toAdd) ∈ W
        rw [map_neg]
        exact W.neg_mem ha }
  let B := K.map S.inl
  have norms : B.Normal := by
    constructor
    intro x hx g
    obtain ⟨a,ha,rfl⟩ := hx
    refine ⟨S.conjAct g a, ?_, S.inl_conjAct_comm⟩
    change ρ.asModuleEquiv.symm ((S.conjAct g a).toAdd) ∈ W
    rw [← kernelRepresentation_projection (p := p) S g a]
    change ρ.asModuleEquiv.symm (ρ (S.rightHom g) a.toAdd) ∈ W
    rw [ρ.asModuleEquiv_symm_map_rho]
    exact W.smul_mem _ ha
  have incl : B ≤ S.inl.range := by rintro _ ⟨a, _, rfl⟩; exact ⟨a,rfl⟩
  obtain zero | full := minimal B norms incl
  · left
    apply le_antisymm ?_ bot_le
    intro v hv
    let a := Multiplicative.ofAdd (ρ.asModuleEquiv v)
    have ha : a ∈ K := by change ρ.asModuleEquiv.symm (ρ.asModuleEquiv v) ∈ W; simpa using hv
    have h := Subgroup.mem_map_of_mem S.inl ha
    change S.inl a ∈ B at h
    rw [zero, Subgroup.mem_bot, ← S.inl.map_one] at h
    have ha1 : a = 1 := S.inl_injective h
    rw [Submodule.mem_bot]
    apply ρ.asModuleEquiv.injective
    simpa [a] using congrArg Multiplicative.toAdd ha1
  · right
    apply le_antisymm le_top ?_
    intro v _
    let a := Multiplicative.ofAdd (ρ.asModuleEquiv v)
    have h : S.inl a ∈ B := full.symm ▸ (show S.inl a ∈ S.inl.range from ⟨a,rfl⟩)
    obtain ⟨a',ha',eq⟩ := h
    have eq' : a' = a := S.inl_injective eq
    rw [eq'] at ha'
    change ρ.asModuleEquiv.symm (ρ.asModuleEquiv v) ∈ W at ha'
    simpa using ha'

end Erdos1160ChiefSeries

open scoped BigOperators

namespace Erdos1160ChiefSeries

/-- In a fixed extension class, transport all markings to one representative.
The product of the cardinalities of the spaces of possible markings bounds the fiber. -/
theorem marked_extension_fiber_bound {A Q ι J : Type*} [Group A] [Group Q]
    [Fintype J] (E : ι → Type*) (P : J → Type*)
    [∀ i, Group (E i)] [∀ i, Finite (E i)] [∀ j, Group (P j)] [∀ j, Finite (P j)]
    (S : ∀ i, GroupExtension A (E i) Q)
    (mark : ∀ i j, P j →* E i)
    (admissible : ∀ i j, (P j →* E i) → Prop)
    (same_extension : ∀ a b, Nonempty ((S a).Equiv (S b)))
    (transport : ∀ a b (e : (S a).Equiv (S b)) j,
      admissible b j (e.toMulEquiv.toMonoidHom.comp (mark a j)))
    (distinct : ∀ a b (e : (S a).Equiv (S b)),
      (∀ j x, e (mark a j x) = mark b j x) → a = b)
    (capacity : J → ℕ)
    (bounds : ∀ i j, Nat.card {f : P j →* E i // admissible i j f} ≤ capacity j) :
    Finite ι ∧ Nat.card ι ≤ ∏ j, capacity j := by
  classical
  by_cases nonempty : Nonempty ι
  · let b := Classical.choice nonempty
    let e (a : ι) := Classical.choice (same_extension a b)
    let L (j : J) := {f : P j →* E b // admissible b j f}
    let (j : J) : Finite (P j →* E b) :=
      Finite.of_injective (fun f : P j →* E b => (f : P j → E b)) DFunLike.coe_injective
    let encode (a : ι) (j : J) : L j :=
      ⟨(e a).toMulEquiv.toMonoidHom.comp (mark a j), transport a b (e a) j⟩
    have injective : Function.Injective encode := by
      intro u v h
      apply distinct u v ((e u).trans (e v).symm)
      intro j x
      have eq := congrArg (fun z : (j : J) → L j => (z j).val x) h
      change (e u) (mark u j x) = (e v) (mark v j x) at eq
      change ((e v).toMulEquiv.symm) ((e u) (mark u j x)) = mark v j x
      rw [eq]
      exact (e v).toMulEquiv.symm_apply_apply (mark v j x)
    refine ⟨Finite.of_injective encode injective, (Nat.card_le_card_of_injective encode injective).trans ?_⟩
    rw [Nat.card_pi]
    exact Finset.prod_le_prod' (fun j _ => bounds b j)
  · have empty : IsEmpty ι := ⟨fun x => nonempty ⟨x⟩⟩
    let _ : IsEmpty ι := empty
    exact ⟨inferInstance, by rw [Nat.card_eq_zero.mpr (.inl empty)]; exact Nat.zero_le _⟩

end Erdos1160ChiefSeries

namespace Erdos1160ChiefSeries

/-- A finite nontrivial solvable group has a minimal nontrivial normal
subgroup that is elementary abelian. -/
theorem exists_elementary_chief_kernel (G : Type*) [Group G] [Finite G] [Nontrivial G]
    [Group.IsSolvable G] :
    ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧
      (∀ B : Subgroup G, B.Normal → B ≤ A → B = ⊥ ∨ B = A) ∧
      IsMulCommutative A ∧ ∃ p : ℕ, p.Prime ∧ ∀ x : A, x^p = 1 := by
  classical
  let S := {A : Subgroup G | A.Normal ∧ A ≠ ⊥}
  let _ : Finite (Subgroup G) :=
    Finite.of_injective (fun A : Subgroup G => (A : Set G)) SetLike.coe_injective
  have wf : WellFounded ((· < ·) : Subgroup G → Subgroup G → Prop) :=
    Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨A, hA, hmin⟩ := wf.has_min S ⟨⊤, inferInstance, top_ne_bot⟩
  have norm : A.Normal := hA.1
  let _ : A.Normal := norm
  have nontriv : A ≠ ⊥ := hA.2
  let _ : Nontrivial A := (Subgroup.nontrivial_iff_ne_bot A).mpr nontriv
  have minimal (B : Subgroup G) (hB : B.Normal) (le : B ≤ A) : B = ⊥ ∨ B = A := by
    by_cases hb : B = ⊥
    · exact .inl hb
    · right
      by_contra neq
      exact hmin B ⟨hB,hb⟩ (lt_of_le_of_ne le neq)
  have comm : IsMulCommutative A := by
    have lt := Group.IsSolvable.commutator_lt_of_ne_bot nontriv
    obtain eq | eq := minimal ⁅A,A⁆ inferInstance lt.le
    · exact Subgroup.commutator_self_eq_bot_iff.mp eq
    · exact False.elim (lt.ne eq)
  let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := comm.is_comm.comm }
  have A1 : 1 < Nat.card A := (Subgroup.one_lt_card_iff_ne_bot A).mpr nontriv
  obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd A1.ne'
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := A) p dvd
  have commute {x y : G} (hx : x ∈ A) (hy : y ∈ A) : Commute x y := by
    let x' : A := ⟨x,hx⟩
    let y' : A := ⟨y,hy⟩
    exact congrArg Subtype.val (mul_comm x' y')
  let T : Subgroup G :=
    { carrier := {x | x ∈ A ∧ x^p = 1}
      one_mem' := ⟨A.one_mem, one_pow _⟩
      mul_mem' := fun hx hy => ⟨A.mul_mem hx.1 hy.1, by
        rw [(commute hx.1 hy.1).mul_pow, hx.2, hy.2, mul_one]⟩
      inv_mem' := fun hx => ⟨A.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
  have Tnorm : T.Normal := by
    constructor
    intro x hx g
    exact ⟨norm.conj_mem x hx.1 g, by
      change (MulAut.conj g x)^p = 1
      rw [← map_pow, hx.2, map_one]⟩
  have uPow : u^p = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
  have huT : (u:G) ∈ T := ⟨u.property, congrArg Subtype.val uPow⟩
  have Tnontriv : T ≠ ⊥ := by
    intro eq
    have hu1 : u = 1 := Subtype.ext (Subgroup.mem_bot.mp (eq ▸ huT))
    rw [hu1, orderOf_one] at hu
    exact hp.ne_one hu.symm
  have eq : T = A := (minimal T Tnorm (fun _ hx => hx.1)).resolve_left Tnontriv
  refine ⟨A, norm, nontriv, minimal, comm, p, hp, ?_⟩
  intro x
  have hx : (x:G) ∈ T := eq.symm ▸ x.property
  exact Subtype.ext hx.2

open scoped BigOperators

end Erdos1160ChiefSeries

namespace Erdos1160ChiefSeries

/-- Build a generating tuple using at most one generator per doubling of subgroup order. -/
theorem subgroup_generating_tuple (G : Type*) [Group G] [Finite G] (S : Subgroup G) :
    ∃ d : ℕ, ∃ v : Fin d → G, Subgroup.closure (Set.range v) = S ∧ 2^d ≤ Nat.card S := by
  classical
  let _ : Finite (Subgroup G) := Finite.of_injective
    (fun A : Subgroup G => (A : Set G)) SetLike.coe_injective
  have wf : WellFounded ((· < ·) : Subgroup G → Subgroup G → Prop) :=
    Finite.wellFounded_of_trans_of_irrefl _
  apply wf.induction S
  clear S
  intro S ih
  by_cases hs : S = ⊥
  · subst S
    refine ⟨0, Fin.elim0, ?_, ?_⟩ <;> simp
  have wf' : WellFounded ((· > ·) : Subgroup G → Subgroup G → Prop) :=
    Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨H, hH, maximal⟩ := wf'.has_min {H : Subgroup G | H < S} ⟨⊥, bot_lt_iff_ne_bot.mpr hs⟩
  change H < S at hH
  obtain ⟨x, hxS, hxH⟩ := SetLike.exists_of_lt hH
  obtain ⟨d,v,vd,hd⟩ := ih H hH
  let U := H ⊔ Subgroup.closure ({x} : Set G)
  have hxcl : Subgroup.closure ({x} : Set G) ≤ S := by
    rw [Subgroup.closure_le]
    simpa using hxS
  have huS : U ≤ S := sup_le hH.le hxcl
  have xU : x ∈ U := Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_singleton x))
  have hHU : H < U := lt_of_le_of_ne le_sup_left (fun h => hxH (h.symm ▸ xU))
  have eq : U = S := by
    obtain eq | lt := eq_or_lt_of_le huS
    · exact eq
    · exact False.elim (maximal U lt hHU)
  refine ⟨d+1, Fin.snoc v x, ?_, ?_⟩
  · rw [Fin.range_snoc, Set.insert_eq, Subgroup.closure_union, vd, sup_comm]
    exact eq
  · let K := H.subgroupOf S
    have proper : K ≠ ⊤ := by
      intro h
      exact hH.not_ge ((Subgroup.subgroupOf_eq_top).mp h)
    have idx : 2 ≤ K.index := K.one_lt_index_of_ne_top proper
    have same : Nat.card K = Nat.card H := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH.le).toEquiv
    calc
      2^(d+1) = 2^d*2 := pow_succ ..
      _ ≤ Nat.card H * K.index := Nat.mul_le_mul hd idx
      _ = Nat.card S := by rw [← same, K.card_mul_index]

/-- The kernel choices of size `k` can be numbered by tuples of length `log₂ k`. -/
theorem subgroup_choices_card (G : Type*) [Group G] [Finite G] (k : ℕ) :
    Nat.card {A : Subgroup G // Nat.card A = k} ≤ Nat.card G ^ Nat.log 2 k := by
  classical
  let T := {A : Subgroup G // Nat.card A = k}
  have ex (A : T) : ∃ v : Fin (Nat.log 2 k) → G, Subgroup.closure (Set.range v) = A.val := by
    obtain ⟨d,v,hv,hk⟩ := subgroup_generating_tuple G A.val
    have dl := Nat.le_log_of_pow_le (by decide : 1 < 2) (A.property ▸ hk)
    let w (i : Fin (Nat.log 2 k)) := if h : i.val < d then v ⟨i.val,h⟩ else 1
    refine ⟨w, le_antisymm ?_ ?_⟩
    · rw [Subgroup.closure_le]
      rintro _ ⟨i,rfl⟩
      unfold w
      split
      · rw [← hv]; exact Subgroup.subset_closure (Set.mem_range_self _)
      · exact A.val.one_mem
    · rw [← hv]
      apply Subgroup.closure_mono
      rintro _ ⟨i,rfl⟩
      refine ⟨⟨i.val,i.isLt.trans_le dl⟩, ?_⟩
      simp [w,i.isLt]
  choose code decode using ex
  have inj : Function.Injective code := by
    intro A B h
    apply Subtype.ext
    have eq := congrArg (fun v : Fin (Nat.log 2 k) → G => Subgroup.closure (Set.range v)) h
    rw [decode A, decode B] at eq
    exact eq
  simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective code inj

end Erdos1160ChiefSeries

namespace Erdos1160ChiefSeries

variable {P G : Type*} [Group P] [Group G]

/-- A mark of the correct prime-power size identifies a Sylow subgroup. -/
def sylowOfMark [Finite G] {p : ℕ} [Fact p.Prime] (f : P →* G) (hf : Function.Injective f)
    (size : Nat.card P = p^(Nat.card G).factorization p) : Sylow p G :=
  Sylow.ofCard f.range ((Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm.trans size)

/-- A quotient mark has exactly the required Sylow cardinality in the quotient. -/
theorem quotient_sylow_mark_card [Finite G] {p : ℕ} [Fact p.Prime] (f : P →* G)
    (hf : Function.Injective f) (size : Nat.card P = p^(Nat.card G).factorization p)
    (A : Subgroup G) [A.Normal] :
    Nat.card (P ⧸ ((QuotientGroup.mk' A).comp f).ker) = p^(Nat.card (G ⧸ A)).factorization p := by
  let S := sylowOfMark f hf size
  let π := QuotientGroup.mk' A
  let T := S.mapSurjective (QuotientGroup.mk'_surjective A)
  calc
    _ = Nat.card ((π.comp f).range) := Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv
    _ = Nat.card T := by rw [MonoidHom.range_comp]; rfl
    _ = _ := T.card_eq_multiplicity

/-- If the marked subgroup and the kernel have coprime orders, its quotient mark
remains injective and the abstract kernel in that coordinate is trivial. -/
theorem quotient_mark_ker_eq_bot [Finite P] (f : P →* G) (hf : Function.Injective f)
    (A : Subgroup G) [A.Normal] (coprime : (Nat.card P).Coprime (Nat.card A)) :
    ((QuotientGroup.mk' A).comp f).ker = ⊥ := by
  let K := ((QuotientGroup.mk' A).comp f).ker
  let r : K →* A :=
    { toFun := fun x => ⟨f x, by
        have hx := MonoidHom.mem_ker.mp x.property
        exact (QuotientGroup.eq_one_iff (f x)).mp hx⟩
      map_one' := Subtype.ext f.map_one
      map_mul' := fun x y => Subtype.ext (f.map_mul _ _) }
  have inj : Function.Injective r := fun x y h => Subtype.ext (hf (congrArg Subtype.val h))
  have dv : Nat.card K ∣ Nat.card A := by
    rw [Nat.card_congr (MonoidHom.ofInjective inj).toEquiv]
    exact r.range.card_subgroup_dvd_card
  have one : Nat.card K ∣ 1 := coprime.gcd_eq_one ▸ Nat.dvd_gcd K.card_subgroup_dvd_card dv
  exact Subgroup.eq_bot_of_card_eq _ (Nat.dvd_one.mp one)

/-- A normal chief kernel is contained in the marked Sylow at its prime. -/
theorem chief_kernel_contained_in_mark [Finite G] {p : ℕ} [Fact p.Prime]
    (f : P →* G) (hf : Function.Injective f) (size : Nat.card P = p^(Nat.card G).factorization p)
    (A : Subgroup G) [A.Normal] (elem : ∀ a : A, a^p = 1) : A ≤ f.range := by
  have pgroup : IsPGroup p A := fun a => ⟨1, by simpa using elem a⟩
  exact pgroup.le_sylow_of_normal (sylowOfMark f hf size)

end Erdos1160ChiefSeries

namespace Erdos1160ChiefSeries

/-- A chief kernel changes exactly one abstract Sylow model. Keeping the full
subgroup tuple avoids transporting the other coordinates. -/
structure KernelLabel {J : Type} (P : J → FiniteGrp.{0}) (j₀ : J) (k : ℕ) where
  K : ∀ j, Subgroup (P j)
  normal : ∀ j, (K j).Normal
  size : Nat.card (K j₀) = k
  trivial : ∀ j ≠ j₀, K j = ⊥

/-- Abstract Sylow models of the resulting quotient. -/
noncomputable def KernelLabel.models {J : Type} {P : J → FiniteGrp.{0}} {j₀ : J} {k : ℕ}
    (L : KernelLabel P j₀ k) (j : J) : FiniteGrp.{0} := by
  let _ := L.normal j
  exact FiniteGrp.of ((P j) ⧸ L.K j)

theorem kernelLabel_finite_card {J : Type} (P : J → FiniteGrp.{0}) (j₀ : J) (k : ℕ) :
    Finite (KernelLabel P j₀ k) ∧ Nat.card (KernelLabel P j₀ k) ≤
      Nat.card (P j₀) ^ Nat.log 2 k := by
  classical
  let T := {K : Subgroup (P j₀) // Nat.card K = k}
  let code (a : KernelLabel P j₀ k) : T := ⟨a.K j₀, a.size⟩
  have inj : Function.Injective code := by
    intro a b e
    have hK : a.K = b.K := by
      funext j
      by_cases h : j=j₀
      · subst j; exact congrArg Subtype.val e
      · rw [a.trivial j h, b.trivial j h]
    cases a
    cases b
    cases hK
    rfl
  let _ : Finite (Subgroup (P j₀)) := Finite.of_injective (fun K : Subgroup (P j₀) => (K : Set (P j₀)))
    SetLike.coe_injective
  exact ⟨Finite.of_injective code inj, (Nat.card_le_card_of_injective code inj).trans
    (subgroup_choices_card (P j₀) k)⟩

/-- A normal kernel contained in a mark is identified with the marked kernel. -/
noncomputable def kernelMarkEquiv {P G : Type*} [Group P] [Group G] (m : P →* G)
    (hm : Function.Injective m) (A : Subgroup G) [A.Normal] (contains : A ≤ m.range) :
    ((QuotientGroup.mk' A).comp m).ker ≃* A := by
  let K := ((QuotientGroup.mk' A).comp m).ker
  let f : K →* A :=
    { toFun := fun x => ⟨m x, by
        have h := MonoidHom.mem_ker.mp x.property
        exact (QuotientGroup.eq_one_iff (m x)).mp h⟩
      map_one' := Subtype.ext m.map_one
      map_mul' := fun x y => Subtype.ext (m.map_mul _ _) }
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (hm (congrArg Subtype.val h))
  · intro a
    obtain ⟨b,hb⟩ := contains a.property
    have bk : b ∈ K := by
      apply MonoidHom.mem_ker.mpr
      change QuotientGroup.mk' A (m b) = 1
      rw [hb]
      exact (QuotientGroup.eq_one_iff (a:G)).mpr a.property
    exact ⟨⟨b,bk⟩, Subtype.ext hb⟩

/-- Each elementary normal chief kernel determines a label with only its own
prime changed. -/
theorem single_changed_sylow {J : Type} {G : Type} [Group G] [Finite G]
    (P : J → FiniteGrp.{0}) (prime : J → ℕ) (pr : ∀ j, (prime j).Prime)
    (different : Function.Injective prime)
    (cover : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∃ j, prime j = p)
    (sz : ∀ j, Nat.card (P j) = (prime j)^(Nat.card G).factorization (prime j))
    (mark : ∀ j, P j →* G) (injective : ∀ j, Function.Injective (mark j))
    (A : Subgroup G) [A.Normal] (nonempty : A ≠ ⊥) {p : ℕ} [Fact p.Prime]
    (elem : ∀ a : A, a^p=1) :
    ∃ j : J, prime j = p ∧ A ≤ (mark j).range ∧
      ∃ L : KernelLabel P j (Nat.card A), ∀ i, L.K i = ((QuotientGroup.mk' A).comp (mark i)).ker := by
  have pg : IsPGroup p A := fun a => ⟨1, by simpa using elem a⟩
  have dp : p ∣ Nat.card A := pg.card_eq_or_dvd.resolve_left
    (fun h => nonempty (Subgroup.eq_bot_of_card_eq A h))
  obtain ⟨j,hjp⟩ := cover p Fact.out (dp.trans A.card_subgroup_dvd_card)
  have jsize : Nat.card (P j) = p^(Nat.card G).factorization p := by simpa [hjp] using sz j
  have contain : A ≤ (mark j).range := chief_kernel_contained_in_mark (mark j) (injective j) jsize A elem
  let K (i : J) := ((QuotientGroup.mk' A).comp (mark i)).ker
  have size : Nat.card (K j) = Nat.card A := Nat.card_congr (kernelMarkEquiv (mark j) (injective j) A contain).toEquiv
  have trivial (i : J) (hne : i ≠ j) : K i = ⊥ := by
    obtain ⟨a,ca⟩ := pg.exists_card_eq
    have diff : prime i ≠ p := fun h => hne (different (h.trans hjp.symm))
    have co : (Nat.card (P i)).Coprime (Nat.card A) := by
      rw [sz, ca]
      exact Nat.coprime_pow_primes _ _ (pr i) Fact.out diff
    exact quotient_mark_ker_eq_bot (mark i) (injective i) A co
  exact ⟨j,hjp,contain,⟨K,fun _ => inferInstance,size,trivial⟩,fun _ => rfl⟩

end Erdos1160ChiefSeries

open scoped BigOperators
namespace Erdos1160ChiefSeries

section ChiefStep

variable {p : ℕ} {Q M : Type} [Fact p.Prime] [Group Q] [AddCommGroup M] [Module (ZMod p) M]

private abbrev representationAction (r : Representation (ZMod p) Q M) : DistribMulAction Q M where
  smul q m := r q m
  one_smul m := by change r 1 m = m; rw [map_one]; rfl
  mul_smul q t m := by change r (q*t) m = r q (r t m); rw [map_mul]; rfl
  smul_zero q := map_zero (r q)
  smul_add q a b := map_add (r q) a b

/-- Count marked chief extensions with one quotient and one abstract kernel.
A common local extension is supplied by the fixed marked Sylow model. -/
theorem fixed_chief_step_bound [Finite Q] [Finite M] [Nontrivial M]
    {ι : Type*} {J : Type} [Fintype J] (E : ι → Type) (P : J → Type)
    [∀ i, Group (E i)] [∀ i, Finite (E i)] [∀ j, Group (P j)] [∀ j, Finite (P j)]
    (S : ∀ i, GroupExtension (Multiplicative M) (E i) Q)
    (minimal : ∀ i (A : Subgroup (E i)), A.Normal → A ≤ (S i).inl.range →
      A = ⊥ ∨ A = (S i).inl.range)
    (L : Sylow p Q)
    (local_map : ∀ i j, ∃ f : ((L : Subgroup Q).comap (S i).rightHom) →* E j,
      (∀ a : Multiplicative M, f ⟨(S i).inl a, by
        change (S i).rightHom ((S i).inl a) ∈ (L : Subgroup Q)
        rw [(S i).rightHom_inl]
        exact (L : Subgroup Q).one_mem⟩ = (S j).inl a) ∧
      (∀ x, (S j).rightHom (f x) = (S i).rightHom x))
    (mark : ∀ i j, P j →* E i) (allowed : ∀ i j, (P j →* E i) → Prop)
    (transport : ∀ a b (e : (S a).Equiv (S b)) j,
      allowed b j (e.toMulEquiv.toMonoidHom.comp (mark a j)))
    (distinct : ∀ a b (e : (S a).Equiv (S b)), (∀ j x, e (mark a j x) = mark b j x) → a = b)
    (capacity : J → ℕ)
    (bounds : ∀ i j, Nat.card {f : P j →* E i // allowed i j f} ≤ capacity j) :
    Finite ι ∧ Nat.card ι ≤
      (Nat.card Q * Nat.card M ^ Module.finrank (ZMod p) M) * ∏ j, capacity j := by
  classical
  let _ : Module.Finite (ZMod p) M := Module.Finite.of_finite (R := ZMod p) (M := M)
  let Z := ZMod p
  let T := {ρ : Representation Z Q M // IsSimpleModule (MonoidAlgebra Z Q) ρ.asModule}
  let act (i : ι) : T := ⟨kernelRepresentation (p := p) (S i), kernelRepresentation_simple (S i) (minimal i)⟩
  let F (t : T) := {i : ι // act i = t}
  let _ : Finite (Representation Z Q M) := Finite.of_injective
    (fun a : Representation Z Q M => fun (q : Q) (v : M) => a q v) (fun _ _ h => by
      ext q v
      exact congrFun (congrFun h q) v)
  let _ : Fintype T := Fintype.ofFinite T
  let _ : Fintype (Q ⧸ (L : Subgroup Q)) := Fintype.ofFinite _
  have fd (q : T) : Finite (F q) ∧ Nat.card (F q) ≤ ∏ j, capacity j := by
    have eq_ext (a b : F q) : Nonempty ((S a.val).Equiv (S b.val)) := by
      let σ := (S a.val).surjInvRightHom
      let τ := (S b.val).surjInvRightHom
      let _ : DistribMulAction Q M := representationAction q.val
      obtain ⟨f, k, red⟩ := local_map a.val b.val
      have eq_a : kernelRepresentation (p := p) (S a.val) = q.val := congrArg Subtype.val a.property
      have eq_b : kernelRepresentation (p := p) (S b.val) = q.val := congrArg Subtype.val b.property
      apply extensions_equiv_of_local_map (S a.val) σ (S b.val) τ (L : Subgroup Q)
        (sylow_index_invertible L) _ _ f k red
      · intro g x
        change σ g * (S a.val).inl (Multiplicative.ofAdd x) =
          (S a.val).inl (Multiplicative.ofAdd (q.val g x)) * σ g
        rw [← eq_a]
        exact kernelRepresentation_section (S a.val) σ g x
      · intro g x
        change τ g * (S b.val).inl (Multiplicative.ofAdd x) =
          (S b.val).inl (Multiplicative.ofAdd (q.val g x)) * τ g
        rw [← eq_b]
        exact kernelRepresentation_section (S b.val) τ g x
    exact marked_extension_fiber_bound (fun i : F q => E i.val) P (fun i : F q => S i.val)
      (fun i : F q => mark i.val) (fun i : F q => allowed i.val) eq_ext
      (fun a b e j => transport a.val b.val e j)
      (fun a b e h => Subtype.ext (distinct a.val b.val e h)) capacity (fun a j => bounds a.val j)
  let (q : T) : Finite (F q) := (fd q).1
  let iso : ι ≃ ((q : T) × F q) :=
    { toFun := fun i => ⟨act i, i, rfl⟩
      invFun := fun x => x.2.val
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨q, i, rfl⟩; rfl }
  refine ⟨Finite.of_injective iso iso.injective, ?_⟩
  calc
    _ = ∑ q : T, Nat.card (F q) := (Nat.card_congr iso).trans Nat.card_sigma
    _ ≤ ∑ _q : T, ∏ j, capacity j := Finset.sum_le_sum (fun q _ => (fd q).2)
    _ = Nat.card T * ∏ j, capacity j := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
      rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (irreducible_actions_card_bound Z Q M)

end ChiefStep

end Erdos1160ChiefSeries

open scoped BigOperators
namespace Erdos1160ChiefSeries

section CoprimeLifts
variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]

/-- Lifts of a given map into the quotient are conjugate by the abelian kernel
when the domain order acts invertibly on it. -/
theorem lifts_conjugate_of_invertible_card {X Q : Type*} [Group X] [Group Q] [Fintype G]
    (S : GroupExtension (Multiplicative M) X Q)
    (index_invertible : Function.Bijective (fun z : M => Fintype.card G • z))
    (ψ : G →* Q) (f t : G →* X)
    (hf : ∀ x, S.rightHom (f x) = ψ x) (ht : ∀ x, S.rightHom (t x) = ψ x)
    (action : ∀ x a, t x * S.inl (Multiplicative.ofAdd a) =
      S.inl (Multiplicative.ofAdd (x • a)) * t x) :
    ∃ a : Multiplicative M, ∀ x, f x = S.inl a * t x * (S.inl a)⁻¹ := by
  have lift (x : G) : ∃ a : Multiplicative M, f x = S.inl a * t x := by
    have mem : f x * (t x)⁻¹ ∈ S.inl.range := by
      simp [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, hf, ht]
    obtain ⟨a, ha⟩ := mem
    exact ⟨a, by simp [ha]⟩
  choose d hd using lift
  let b (x : G) := (d x).toAdd
  have hb (x : G) : f x = S.inl (Multiplicative.ofAdd (b x)) * t x := hd x
  have crossed (x y : G) : b (x*y) = b x + x • b y := by
    have h : S.inl (Multiplicative.ofAdd (b (x*y))) * t (x*y) =
        S.inl (Multiplicative.ofAdd (b x + x • b y)) * t (x*y) := by
      calc
        _ = f x * f y := by rw [← hb, map_mul]
        _ = (S.inl (Multiplicative.ofAdd (b x)) * (t x *
            S.inl (Multiplicative.ofAdd (b y)))) * t y := by rw [hb x, hb y]; simp [mul_assoc]
        _ = _ := by
          rw [action, ofAdd_add, map_mul, map_mul]
          simp [mul_assoc]
    exact congrArg Multiplicative.toAdd (S.inl_injective (mul_right_cancel h))
  obtain ⟨a,ha⟩ := crossed_hom_principal index_invertible b crossed
  refine ⟨Multiplicative.ofAdd a, fun x => ?_⟩
  rw [hb, ha]
  calc
    _ = S.inl (Multiplicative.ofAdd a) * (S.inl (Multiplicative.ofAdd (x • (-a))) * t x) := by
      simp [sub_eq_add_neg, smul_neg, ofAdd_add, mul_assoc]
    _ = _ := by rw [← action]; simp [mul_assoc]

end CoprimeLifts

section QuotientLifts
variable {p : ℕ} {Q M : Type} [Fact p.Prime] [Group Q] [AddCommGroup M] [Module (ZMod p) M]

/-- Counting lifts over a coprime subgroup uses the abelian kernel rather than the full group. -/
theorem coprime_quotient_lifts_card_le {L E : Type} [Group L] [Finite L] [Group E] [Finite M]
    (S : GroupExtension (Multiplicative M) E Q) (ψ : L →* Q) (coprime : ¬ p ∣ Nat.card L) :
    Nat.card {f : L →* E // ∀ x, S.rightHom (f x) = ψ x} ≤ Nat.card M := by
  classical
  let I := {f : L →* E // ∀ x, S.rightHom (f x) = ψ x}
  change Nat.card I ≤ _
  by_cases h : Nonempty I
  · let t := Classical.choice h
    let _ : Fintype L := Fintype.ofFinite L
    let r : Representation (ZMod p) L M := (kernelRepresentation (p := p) S).comp ψ
    let _ : DistribMulAction L M := representationAction r
    have nz : (Fintype.card L : ZMod p) ≠ 0 := by
      intro hzero
      have hdiv := (ZMod.natCast_eq_zero_iff (Fintype.card L) p).mp hzero
      exact coprime (by simpa only [Nat.card_eq_fintype_card (α := L)] using hdiv)
    have invertible : Function.Bijective (fun a : M => Fintype.card L • a) := by
      simpa only [Nat.cast_smul_eq_nsmul] using (isUnit_iff_ne_zero.mpr nz).smul_bijective (β := M)
    have action (x : L) (a : M) : t.val x * S.inl (Multiplicative.ofAdd a) =
        S.inl (Multiplicative.ofAdd (x • a)) * t.val x := by
      change t.val x * S.inl (Multiplicative.ofAdd a) =
        S.inl (Multiplicative.ofAdd ((kernelRepresentation (p := p) S) (ψ x) a)) * t.val x
      have eq := kernelRepresentation_projection (p := p) S (t.val x) (Multiplicative.ofAdd a)
      rw [t.property x] at eq
      change (kernelRepresentation (p := p) S) (ψ x) a = _ at eq
      rw [eq]
      change t.val x * S.inl (Multiplicative.ofAdd a) =
        S.inl (S.conjAct (t.val x) (Multiplicative.ofAdd a)) * t.val x
      rw [S.inl_conjAct_comm, inv_mul_cancel_right]
    have ex (f : I) : ∃ a : Multiplicative M, ∀ x, f.val x = S.inl a * t.val x * (S.inl a)⁻¹ :=
      lifts_conjugate_of_invertible_card S invertible ψ f.val t.val f.property t.property action
    choose code hc using ex
    apply Nat.card_le_card_of_injective (fun i : I => (code i).toAdd)
    intro i j eq
    apply Subtype.ext
    ext x
    rw [hc i x, hc j x, Multiplicative.toAdd.injective eq]
  · have empty : IsEmpty I := ⟨fun x => h ⟨x⟩⟩
    rw [Nat.card_eq_zero.mpr (.inl empty)]
    exact Nat.zero_le _

/-- All marks over a fixed chief extension fit the step budget. The selected
prime pays for generator images, and each coprime prime pays for one kernel element. -/
theorem chief_mark_lift_budget {J E : Type} [Fintype J] [DecidableEq J] [Group E] [Finite E] [Finite M]
    (S : GroupExtension (Multiplicative M) E Q) (P : J → Type)
    [∀ j, Group (P j)] [∀ j, Finite (P j)]
    (j₀ : J) (r : ℕ) (size : Nat.card (P j₀) ≤ 2^r)
    (coprime : ∀ j ≠ j₀, ¬ p ∣ Nat.card (P j))
    (ψ : ∀ j, P j →* Q) (K : ∀ j, Subgroup (P j))
    (inc : ∀ j, K j →* Multiplicative M) :
    (∀ j, Nat.card {f : P j →* E // (∀ k : K j, f k = S.inl (inc j k)) ∧
       ∀ x, S.rightHom (f x) = ψ j x} ≤ if j=j₀ then Nat.card M^r else Nat.card M) ∧
    (∏ j : J, if j=j₀ then Nat.card M^r else Nat.card M) ≤ Nat.card M^(r+Fintype.card J) := by
  constructor
  · intro j
    by_cases eq : j=j₀
    · subst j
      rw [if_pos rfl]
      obtain ⟨d,v,gen,hd⟩ := subgroup_generating_tuple (P j₀) ⊤
      have gen' : Subgroup.closure ((K j₀ : Set (P j₀)) ∪ Set.range v) = ⊤ := by
        apply le_antisymm le_top
        rw [← gen]
        exact Subgroup.closure_mono Set.subset_union_right
      have hd' : d ≤ r := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        ((hd.trans (Subgroup.card_top.trans_le size)))
      have markCount := marked_lifts_card_le S (K j₀) (S.inl.comp (inc j₀)) (ψ j₀) v gen'
      have hm : Nat.card (Multiplicative M) = Nat.card M := Nat.card_congr Multiplicative.toAdd
      rw [hm] at markCount
      exact markCount.trans (Nat.pow_le_pow_right Nat.card_pos hd')
    · rw [if_neg eq]
      let _ : Finite (P j →* E) := Finite.of_injective
        (fun f : P j →* E => (f : P j → E)) DFunLike.coe_injective
      let L := {f : P j →* E // ∀ x, S.rightHom (f x) = ψ j x}
      let restrict (f : {f : P j →* E // (∀ k : K j, f k = S.inl (inc j k)) ∧
          ∀ x, S.rightHom (f x) = ψ j x}) : L := ⟨f.val, f.property.2⟩
      have less := Nat.card_le_card_of_injective restrict
        (fun _ _ f => Subtype.ext (congrArg (fun l : L => l.val) f))
      exact less.trans (coprime_quotient_lifts_card_le S (ψ j) (coprime j eq))
  · calc
      _ ≤ ∏ j : J, (if j=j₀ then Nat.card M^r else 1) * Nat.card M := by
        apply Finset.prod_le_prod'
        intro j _
        by_cases eq : j=j₀
        · simp only [eq]
          exact Nat.le_mul_of_pos_right _ Nat.card_pos
        · simp [eq]
      _ = Nat.card M^r * Nat.card M^(Fintype.card J) := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_const]
        simp
      _ = _ := (pow_add ..).symm

end QuotientLifts

end Erdos1160ChiefSeries

namespace Erdos1160ChiefSeries

variable {P E F Q : Type*} [Group P] [Group E] [Group F] [Group Q]

/-- A marked subgroup containing the extension kernel supplies a model for the
kernel in the abstract marked subgroup. -/
def extensionFromMark (m : P →* E) (π : E →* Q) (hm : Function.Injective m)
    (hπ : Function.Surjective π) (K : Subgroup P) (hK : K = (π.comp m).ker)
    (contains : π.ker ≤ m.range) : GroupExtension K E Q where
  inl := m.comp K.subtype
  rightHom := π
  inl_injective := hm.comp Subtype.val_injective
  rightHom_surjective := hπ
  range_inl_eq_ker_rightHom := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      have hx := x.property
      change (x : P) ∈ K at hx
      exact hK.le hx
    · intro x hx
      obtain ⟨y,rfl⟩ := contains hx
      refine ⟨⟨y, ?_⟩, rfl⟩
      rw [hK]
      exact hx

/-- The preimage of the image of a marked subgroup is the original subgroup
when it contains the entire kernel. -/
noncomputable def markedPreimage (m : P →* E) (π : E →* Q) (hm : Function.Injective m)
    (contains : π.ker ≤ m.range) : P ≃* (π.comp m).range.comap π := by
  have he : (π.comp m).range.comap π = m.range := by
    rw [MonoidHom.range_comp, Subgroup.comap_map_eq_self contains]
  exact (MonoidHom.ofInjective hm).trans (MulEquiv.subgroupCongr he.symm)

private theorem coe_markedPreimage (m : P →* E) (π : E →* Q) (hm : Function.Injective m)
    (contains : π.ker ≤ m.range) (x : P) :
    (markedPreimage m π hm contains x : E) = m x := by
  simp [markedPreimage, MonoidHom.ofInjective_apply]

/-- Equal marked quotient maps yield the local map needed for the extension
comparison, using only the common abstract marked subgroup. -/
theorem compatible_local_map_of_mark (m : P →* E) (m' : P →* F) (π : E →* Q) (π' : F →* Q)
    (hm : Function.Injective m) (contains : π.ker ≤ m.range) (same : π.comp m = π'.comp m') :
    ∃ f : ((π.comp m).range.comap π) →* F,
      (∀ x : P, f (markedPreimage m π hm contains x) = m' x) ∧
      ∀ x : (π.comp m).range.comap π, π' (f x) = π x := by
  let e := markedPreimage m π hm contains
  let f := m'.comp e.symm.toMonoidHom
  refine ⟨f, ?_, ?_⟩
  · intro x
    change m' (e.symm (e x)) = m' x
    rw [MulEquiv.symm_apply_apply]
  · intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    change π' (m' (e.symm (e y))) = π (e y)
    rw [MulEquiv.symm_apply_apply, coe_markedPreimage]
    exact (DFunLike.congr_fun same y).symm

/-- A factor of size `k` pays for at least `log₂ k` bits of the recursive drop. -/
theorem chief_factor_log_drop {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.log 2 a + Nat.log 2 b ≤ Nat.log 2 (a*b) := by
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.pow_log_le_self _ ha) (Nat.pow_log_le_self _ hb)

end Erdos1160ChiefSeries

open scoped BigOperators
namespace Erdos1160ChiefSeries

/-- Count a family with the same recorded kernel tuple and marked quotient.
The bound charges the possible actions and all choices of marked Sylow lifts. -/
theorem fixed_label_quotient_family_bound {J : Type} {I : Type*} [Fintype J] [DecidableEq J]
    {P : J → FiniteGrp.{0}} {j₀ : J} {k r p : ℕ} [Fact p.Prime] (L : KernelLabel P j₀ k)
    (hkr : k ≤ 2^r) (hk : 1 < k) (hJ : Fintype.card J ≤ r)
    (hP : Nat.card (P j₀) ≤ 2^r) (coprime : ∀ j ≠ j₀, ¬ p ∣ Nat.card (P j))
    (E : I → FiniteGrp.{0}) (Q : FiniteGrp.{0}) (π : ∀ i, E i →* Q)
    (surj : ∀ i, Function.Surjective (π i))
    (mark : ∀ i j, P j →* E i) (marksInj : ∀ i j, Function.Injective (mark i j))
    (markSize : ∀ i, Nat.card (P j₀) = p^(Nat.card (E i)).factorization p)
    (contain : ∀ i, (π i).ker ≤ (mark i j₀).range)
    (kerLabel : ∀ i j, L.K j = ((π i).comp (mark i j)).ker)
    (elementary : ∀ i, IsMulCommutative (π i).ker ∧ ∀ x : (π i).ker, x^p = 1)
    (minimal : ∀ i (B : Subgroup (E i)), B.Normal → B ≤ (π i).ker → B = ⊥ ∨ B = (π i).ker)
    (ψ : ∀ j, P j →* Q) (projection : ∀ i j, (π i).comp (mark i j) = ψ j)
    (distinct : ∀ i i' (e : E i ≃* E i'), (∀ j x, e (mark i j x) = mark i' j x) → i = i') :
    Finite I ∧ Nat.card I ≤ Nat.card Q * k^(3*r) := by
  classical
  by_cases hn : Nonempty I
  swap
  · let empty : IsEmpty I := ⟨fun x => hn ⟨x⟩⟩
    exact ⟨inferInstance, by rw [Nat.card_eq_zero.mpr (.inl empty)]; exact Nat.zero_le _⟩
  let i₀ := Classical.choice hn
  let K := L.K j₀
  let extK (i : I) : GroupExtension K (E i) Q :=
    extensionFromMark (mark i j₀) (π i) (marksInj i j₀) (surj i) K (kerLabel i j₀) (contain i)
  let kernelIso : K ≃* (π i₀).ker :=
    (MonoidHom.ofInjective (extK i₀).inl_injective).trans
      (MulEquiv.subgroupCongr (extK i₀).range_inl_eq_ker_rightHom)
  let _ : IsMulCommutative (π i₀).ker := (elementary i₀).1
  have comm (x y : K) : x*y = y*x := by
    apply kernelIso.injective
    rw [map_mul, map_mul]
    exact IsMulCommutative.is_comm.comm ..
  let _ : CommGroup K := { (inferInstance : Group K) with mul_comm := comm }
  let M := Additive K
  have torsion (a : K) : a^p = 1 := by
    apply kernelIso.injective
    rw [map_pow, map_one]
    exact (elementary i₀).2 _
  letI moduleM : Module (ZMod p) M := AddCommGroup.zmodModule (fun a : M =>
    show (show K from a)^p = 1 from torsion a)
  let _ : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).mpr
    ((Subgroup.one_lt_card_iff_ne_bot K).mp (L.size.symm ▸ hk))
  let _ : Nontrivial M := inferInstanceAs (Nontrivial (Additive K))
  let _ : Finite M := inferInstanceAs (Finite (Additive K))
  letI finiteModuleM : Module.Finite (ZMod p) M := Module.Finite.of_finite (R := ZMod p) (M := M)
  have cardM : Nat.card M = k := (Nat.card_congr Additive.toMul).trans L.size
  let ext (i : I) : GroupExtension (Multiplicative M) (E i) Q := extK i
  have min_ext (i : I) (B : Subgroup (E i)) (hB : B.Normal) (hle : B ≤ (ext i).inl.range) :
      B = ⊥ ∨ B = (ext i).inl.range := by
    rw [(ext i).range_inl_eq_ker_rightHom] at hle ⊢
    exact minimal i B hB hle
  let syl := (sylowOfMark (mark i₀ j₀) (marksInj i₀ j₀) (markSize i₀)).mapSurjective (surj i₀)
  have syl_eq : (syl : Subgroup Q) = (ψ j₀).range := by
    change (mark i₀ j₀).range.map (π i₀) = _
    rw [← MonoidHom.range_comp, projection]
  have localMaps (i i' : I) : ∃ f : ((syl : Subgroup Q).comap (ext i).rightHom) →* E i',
      (∀ a : Multiplicative M, f ⟨(ext i).inl a, by
        change (ext i).rightHom ((ext i).inl a) ∈ (syl : Subgroup Q)
        rw [(ext i).rightHom_inl]
        exact (syl : Subgroup Q).one_mem⟩ = (ext i').inl a) ∧
      (∀ x, (ext i').rightHom (f x) = (ext i).rightHom x) := by
    have hsame := (projection i j₀).trans (projection i' j₀).symm
    obtain ⟨f, lift, proj⟩ := compatible_local_map_of_mark (mark i j₀) (mark i' j₀)
      (π i) (π i') (marksInj i j₀) (contain i) hsame
    have rEq : (syl : Subgroup Q) = ((π i).comp (mark i j₀)).range := by
      rw [syl_eq, projection]
    let tr := MulEquiv.subgroupCongr (congrArg (Subgroup.comap (π i)) rEq)
    refine ⟨f.comp tr.toMonoidHom, ?_, ?_⟩
    · intro a
      have h : tr (⟨(ext i).inl a, by
          change (ext i).rightHom ((ext i).inl a) ∈ (syl : Subgroup Q)
          rw [(ext i).rightHom_inl]
          exact (syl : Subgroup Q).one_mem⟩ : (syl : Subgroup Q).comap (π i)) =
          markedPreimage (mark i j₀) (π i) (marksInj i j₀) (contain i) (a : K).val := by
        apply Subtype.ext
        change (mark i j₀) (a : K).val = _
        rw [coe_markedPreimage]
      change f (tr _) = (ext i').inl a
      exact (congrArg f h).trans (lift (a : K).val)
    · intro x
      exact proj (tr x)
  let inc (j : J) : L.K j →* Multiplicative M :=
    if h : j=j₀ then by subst j; exact MonoidHom.id K else 1
  have restrict_mark (i : I) (j : J) (a : L.K j) : (mark i j) a = (ext i).inl (inc j a) := by
    by_cases eq : j=j₀
    · subst j
      simp only [inc, dif_pos rfl]
      rfl
    · have one : (a : P j) = 1 := Subgroup.mem_bot.mp (L.trivial j eq ▸ a.property)
      simp [inc, eq, one]
  let allowed (i : I) (j : J) (f : P j →* E i) :=
    (∀ a : L.K j, f a = (ext i).inl (inc j a)) ∧ (∀ x, (ext i).rightHom (f x) = ψ j x)
  have transport (a b : I) (e : (ext a).Equiv (ext b)) (j : J) :
      allowed b j (e.toMulEquiv.toMonoidHom.comp (mark a j)) := by
    constructor
    · intro x
      change e (mark a j x) = (ext b).inl (inc j x)
      rw [restrict_mark, e.map_inl]
    · intro x
      change (ext b).rightHom (e (mark a j x)) = _
      rw [e.rightHom_map]
      exact DFunLike.congr_fun (projection a j) x
  let cap (j : J) := if j=j₀ then Nat.card M^r else Nat.card M
  have mark_budget (i : I) := chief_mark_lift_budget (ext i) (fun j => P j) j₀ r hP coprime ψ L.K inc
  obtain ⟨fi, bound⟩ := fixed_chief_step_bound (p := p) (Q := Q) (M := M) (fun i => E i) (fun j => P j) ext min_ext syl localMaps
    mark allowed transport (fun a b e h => distinct a b e.toMulEquiv h) cap
    (fun i j => (mark_budget i).1 j)
  refine ⟨fi, bound.trans ?_⟩
  have dim : Module.finrank (ZMod p) M ≤ r := by
    have hrepr : p^Module.finrank (ZMod p) M = k := by
      calc
        _ = Nat.card (ZMod p) ^ Module.finrank (ZMod p) M :=
          congrArg (fun a : ℕ => a ^ Module.finrank (ZMod p) M) (Nat.card_zmod p).symm
        _ = Nat.card M :=
          (@Module.natCard_eq_pow_finrank (ZMod p) M inferInstance inferInstance moduleM finiteModuleM).symm
        _ = k := cardM
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _).trans (hrepr.trans_le hkr))
  calc
    _ ≤ (Nat.card Q * Nat.card M ^ Module.finrank (ZMod p) M) *
        Nat.card M^(r+Fintype.card J) := Nat.mul_le_mul_left _ (mark_budget i₀).2
    _ = Nat.card Q * k^(Module.finrank (ZMod p) M + (r+Fintype.card J)) := by
      rw [cardM, mul_assoc, ← pow_add]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

end Erdos1160ChiefSeries

open CategoryTheory Erdos1160
open scoped BigOperators

namespace Erdos1160ChiefSeries

abbrev IsoClass := Quotient (isIsomorphicSetoid FiniteGrp.{0})

def cls (G : FiniteGrp.{0}) : IsoClass := Quotient.mk _ G

def orderClasses (n : ℕ) : Set IsoClass := cls '' {G : FiniteGrp.{0} | Nat.card G = n}

def solubleClasses (n : ℕ) : Set IsoClass :=
  cls '' {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G}

private theorem cls_eq_of_mulEquiv {X Y : FiniteGrp.{0}} (e : X ≃* Y) : cls X = cls Y :=
  Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) e.toGrpIso⟩

private noncomputable def classMulEquiv {X Y : FiniteGrp.{0}} (h : cls X = cls Y) : X ≃* Y :=
  ((inducedFunctor FiniteGrp.toGrp).mapIso (Classical.choice (Quotient.exact h))).groupIsoToMulEquiv

/-- Multiplication-table encoding, adapted from @wispiANt's finite_classes in PR #18023. -/
theorem orderClasses_finite (n : ℕ) : (orderClasses n).Finite := by
  classical
  let T := {m : Fin n → Fin n → Fin n // ∃ s : Group (Fin n), s.mul = m}
  let model (t : T) := @FiniteGrp.of (Fin n) t.property.choose inferInstance
  let c (t : T) := cls (model t)
  have cover : orderClasses n ⊆ Set.range c := by
    rintro _ ⟨G, hG, rfl⟩
    let e : Fin n ≃ G := ((Nat.equivFinOfCardPos (α := G) Nat.card_pos.ne').trans
      (finCongr hG)).symm
    let law : Group (Fin n) := e.group
    let t : T := ⟨law.mul, law, rfl⟩
    refine ⟨t, cls_eq_of_mulEquiv ?_⟩
    let f : model t ≃* G :=
      { toEquiv := e
        map_mul' := fun a b =>
          (congrArg e (congrFun (congrFun t.property.choose_spec a) b)).trans
            (e.apply_symm_apply (e a * e b)) }
    exact f
  exact (Set.finite_range c).subset cover

noncomputable def representative {n : ℕ} (x : orderClasses n) : FiniteGrp.{0} :=
  Classical.choose x.property

theorem representative_cls {n : ℕ} (x : orderClasses n) : cls (representative x) = x.val :=
  (Classical.choose_spec x.property).2

theorem representative_card {n : ℕ} (x : orderClasses n) : Nat.card (representative x) = n :=
  (Classical.choose_spec x.property).1

abbrev Profile (n : ℕ) := (p : n.primeFactors) → orderClasses ((p : ℕ)^n.factorization p)

/-- A group with injections identifying the specified abstract Sylow groups in it. -/
structure Marked (n : ℕ) {I : Type} (P : I → FiniteGrp.{0}) where
  group : FiniteGrp.{0}
  size : Nat.card group = n
  soluble : Group.IsSolvable group
  mark : ∀ i : I, P i →* group
  mark_injective : ∀ i, Function.Injective (mark i)

def markedSetoid (n : ℕ) {I : Type} (P : I → FiniteGrp.{0}) : Setoid (Marked n P) where
  r X Y := ∃ e : X.group ≃* Y.group, ∀ i x, e (X.mark i x) = Y.mark i x
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro X
      exact ⟨MulEquiv.refl _, fun _ _ => rfl⟩
    · intro X Y h
      obtain ⟨e,he⟩ := h
      exact ⟨e.symm, fun i x => by rw [← he, MulEquiv.symm_apply_apply]⟩
    · intro X Y Z h₁ h₂
      obtain ⟨e,he⟩ := h₁
      obtain ⟨f,hf⟩ := h₂
      exact ⟨e.trans f, fun i x => by rw [MulEquiv.trans_apply, he, hf]⟩

abbrev MarkedClass (n : ℕ) {I : Type} (P : I → FiniteGrp.{0}) := Quotient (markedSetoid n P)

def forgetMarked {n : ℕ} {I : Type} {P : I → FiniteGrp.{0}} : MarkedClass n P → IsoClass :=
  Quotient.lift (fun X => cls X.group) (fun _ _ e => cls_eq_of_mulEquiv e.choose)

private theorem profile_cover (n : ℕ) : solubleClasses n ⊆
    Set.range (fun z : (p : Profile n) × MarkedClass n (fun i => representative (p i)) =>
      forgetMarked z.2) := by
  classical
  rintro _ ⟨G, ⟨rfl,solvable⟩, rfl⟩
  let syl (p : (Nat.card G).primeFactors) : Sylow (p : ℕ) G := by
    letI : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    exact default
  let p : Profile (Nat.card G) := fun i => by
    letI : Fact (i : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
    exact ⟨cls (FiniteGrp.of (syl i)), FiniteGrp.of (syl i), (syl i).card_eq_multiplicity, rfl⟩
  let e (i : (Nat.card G).primeFactors) : representative (p i) ≃* (syl i) :=
    classMulEquiv (representative_cls (p i))
  let marked : Marked (Nat.card G) (fun i => representative (p i)) :=
    ⟨G, rfl, solvable, fun i => (syl i).toSubgroup.subtype.comp (e i).toMonoidHom,
      fun i => Subtype.val_injective.comp (e i).injective⟩
  exact ⟨⟨p, Quotient.mk _ marked⟩, rfl⟩

theorem profile_card (q : ℕ) : Nat.card (Profile q) =
    ∏ p ∈ q.primeFactors, g (p^q.factorization p) := by
  rw [Nat.card_pi]
  change (∏ p : q.primeFactors, g (p^q.factorization p)) = _
  exact Finset.prod_finset_coe (fun p => g (p^q.factorization p)) q.primeFactors

/-- The exact project target follows from a uniform bound on each marked profile fiber. -/
theorem project_bound_of_marked_fibers (E : ℕ)
    (bound : ∀ q r : ℕ, Odd q → q < 2^r → ∀ p : Profile q,
      Finite (MarkedClass q (fun i => representative (p i))) ∧
      Nat.card (MarkedClass q (fun i => representative (p i))) ≤ 2^(E*(r+1)^2)) :
    (∀ q r : ℕ, Odd q → q < 2^r →
      (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = q ∧ Group.IsSolvable G}).ncard ≤
        2^(E*(r+1)^2) * ∏ p ∈ q.primeFactors, Erdos1160.g (p^q.factorization p)) := by
  classical
  intro q r odd lt
  let (p : q.primeFactors) : Finite (orderClasses ((p : ℕ)^q.factorization p)) :=
    (orderClasses_finite _).to_subtype
  let _ : Finite (Profile q) := inferInstanceAs (Finite (∀ p : q.primeFactors, orderClasses _))
  let _ := Fintype.ofFinite (Profile q)
  let (p : Profile q) : Finite (MarkedClass q (fun i => representative (p i))) := (bound q r odd lt p).1
  let T := (p : Profile q) × MarkedClass q (fun i => representative (p i))
  let realize (z : T) := forgetMarked z.2
  change (solubleClasses q).ncard ≤ _
  calc
    _ ≤ (Set.range realize).ncard := Set.ncard_le_ncard (profile_cover q) (Set.finite_range _)
    _ ≤ Nat.card T := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ p : Profile q, Nat.card (MarkedClass q (fun i => representative (p i))) := Nat.card_sigma
    _ ≤ ∑ _p : Profile q, 2^(E*(r+1)^2) := Finset.sum_le_sum fun p _ => (bound q r odd lt p).2
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, ← Nat.card_eq_fintype_card, profile_card]
      rfl

end Erdos1160ChiefSeries

namespace Erdos1160ChiefSeries

structure PrescribedSylowSizes {J : Type} (prime : J → ℕ) (n : ℕ) (P : J → FiniteGrp.{0}) : Prop where
  positive : 0 < n
  size : ∀ j, Nat.card (P j) = prime j ^ n.factorization (prime j)
  cover : ∀ p : ℕ, p.Prime → p ∣ n → ∃ j, prime j = p

structure ChiefLabel {J : Type} (n : ℕ) (P : J → FiniteGrp.{0}) where
  coordinate : J
  k : ℕ
  k_gt : 1 < k
  k_le : k ≤ n
  kernels : KernelLabel P coordinate k

noncomputable def ChiefLabel.models {J : Type} {n : ℕ} {P : J → FiniteGrp.{0}}
    (D : ChiefLabel n P) (j : J) : FiniteGrp.{0} := D.kernels.models j

noncomputable def ChiefLabel.quotientMap {J : Type} {n : ℕ} {P : J → FiniteGrp.{0}}
    (D : ChiefLabel n P) (j : J) : P j →* D.models j := by
  let _ := D.kernels.normal j
  exact QuotientGroup.mk' (D.kernels.K j)

/-- Data for one step of the chief-kernel encoding of a marked group. -/
structure ChiefPacket {J : Type} {n : ℕ} {P : J → FiniteGrp.{0}} (prime : J → ℕ)
    (x : MarkedClass n P) (D : ChiefLabel n P) where
  source : Marked n P
  source_class : Quotient.mk (markedSetoid n P) source = x
  target : Marked (n / D.k) D.models
  target_valid : PrescribedSylowSizes prime (n / D.k) D.models
  order_factor : D.k * (n / D.k) = n
  π : source.group →* target.group
  surj : Function.Surjective π
  contain : π.ker ≤ (source.mark D.coordinate).range
  kerLabel : ∀ j, D.kernels.K j = (π.comp (source.mark j)).ker
  elementary : IsMulCommutative π.ker ∧ ∀ a : π.ker, a^(prime D.coordinate) = 1
  minimal : ∀ B : Subgroup source.group, B.Normal → B ≤ π.ker → B = ⊥ ∨ B = π.ker
  mark_project : ∀ j, π.comp (source.mark j) = (target.mark j).comp (D.quotientMap j)

set_option maxHeartbeats 2000000 in
/-- A nontrivial marked solvable group admits a step of the chief-kernel encoding. -/
theorem exists_chief_packet {J : Type} {n : ℕ} {P : J → FiniteGrp.{0}} (prime : J → ℕ)
    (pr : ∀ j, (prime j).Prime) (distinct : Function.Injective prime)
    (valid : PrescribedSylowSizes prime n P) (big : 1 < n) (x : MarkedClass n P) :
    ∃ D : ChiefLabel n P, Nonempty (ChiefPacket prime x D) := by
  classical
  let M := Quotient.out x
  have hcM : Quotient.mk (markedSetoid n P) M = x := Quotient.out_eq' x
  have nt : Nontrivial M.group := not_subsingleton_iff_nontrivial.mp fun hs => by
    have wrong : Nat.card M.group = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hs,inferInstance⟩
    exact big.ne' (M.size.symm.trans wrong)
  let _ : Nontrivial M.group := nt
  let _ : Group.IsSolvable M.group := M.soluble
  obtain ⟨A,normal,notBot,minA,comm,p,pp,elem⟩ := exists_elementary_chief_kernel M.group
  let _ : A.Normal := normal
  let _ : Fact p.Prime := ⟨pp⟩
  have cover (p : ℕ) (hp : p.Prime) (h : p ∣ Nat.card M.group) : ∃ j, prime j=p :=
    valid.cover p hp (M.size ▸ h)
  have cardSylow (j : J) : Nat.card (P j) = prime j ^ (Nat.card M.group).factorization (prime j) := by
    rw [M.size]
    exact valid.size j
  obtain ⟨j₀,jp,contain,L,kerEq⟩ := single_changed_sylow P prime pr distinct cover cardSylow
    M.mark M.mark_injective A notBot elem
  let k := Nat.card A
  have k_gt : 1 < k := (Subgroup.one_lt_card_iff_ne_bot A).mpr notBot
  have k_le : k ≤ n := A.card_le_card_group.trans_eq M.size
  let D : ChiefLabel n P := ⟨j₀,k,k_gt,k_le,L⟩
  have mulOrder : k * A.index = n := A.card_mul_index.trans M.size
  have qOrder : A.index = n/k := by
    have e := congrArg (fun u : ℕ => u/k) mulOrder
    rwa [Nat.mul_div_cancel_left _ (by omega : 0 < k)] at e
  let π := QuotientGroup.mk' A
  let _ (j : J) : (D.kernels.K j).Normal := D.kernels.normal j
  let transport (j : J) := QuotientGroup.quotientMulEquivOfEq (kerEq j)
  let target : Marked (n/D.k) D.models :=
    { group := FiniteGrp.of (M.group ⧸ A)
      size := A.index_eq_card.symm.trans qOrder
      soluble := by change Group.IsSolvable (M.group ⧸ A); infer_instance
      mark := fun j => (QuotientGroup.kerLift (π.comp (M.mark j))).comp (transport j).toMonoidHom
      mark_injective := fun j => (QuotientGroup.kerLift_injective _).comp (transport j).injective }
  have target_positive : 0 < n/D.k := target.size ▸ Nat.card_pos
  have target_cover (l : ℕ) (lp : l.Prime) (dv : l ∣ n/D.k) : ∃ j, prime j=l := by
    apply valid.cover l lp
    have factored : D.k * (n/D.k) = n := qOrder ▸ mulOrder
    exact dv.trans ⟨D.k, factored.symm.trans (Nat.mul_comm _ _)⟩
  have target_shape (j : J) : Nat.card (D.models j) = prime j ^ (n/D.k).factorization (prime j) := by
    let _ : Fact (prime j).Prime := ⟨pr j⟩
    have cardTransport := Nat.card_congr (transport j).toEquiv
    exact cardTransport.trans ((quotient_sylow_mark_card (M.mark j) (M.mark_injective j)
      (cardSylow j) A).trans (by rw [← target.size]; rfl))
  refine ⟨D, ⟨{
    source := M
    source_class := hcM
    target := target
    target_valid := ⟨target_positive,target_shape,target_cover⟩
    order_factor := qOrder ▸ mulOrder
    π := π
    surj := QuotientGroup.mk'_surjective A
    contain := ?_
    kerLabel := kerEq
    elementary := ?_
    minimal := ?_
    mark_project := ?_ }⟩⟩
  · change π.ker ≤ _
    rw [QuotientGroup.ker_mk']
    exact contain
  · change IsMulCommutative π.ker ∧ ∀ a : π.ker, a^(prime j₀) = 1
    rw [QuotientGroup.ker_mk', jp]
    exact ⟨comm,elem⟩
  · change ∀ B : Subgroup M.group, B.Normal → B ≤ π.ker → B = ⊥ ∨ B = π.ker
    rw [QuotientGroup.ker_mk']
    exact minA
  · intro j
    apply MonoidHom.ext
    intro a
    change (π.comp (M.mark j)) a =
      QuotientGroup.kerLift (π.comp (M.mark j)) (transport j (QuotientGroup.mk a))
    rw [QuotientGroup.quotientMulEquivOfEq_mk, QuotientGroup.kerLift_mk]

end Erdos1160ChiefSeries

namespace Erdos1160ChiefSeries

/-- Transport all quotient projections in a packet fiber to one common marked quotient. -/
theorem marked_packet_fiber_bound {J : Type} {I : Type*} [Fintype J] [DecidableEq J]
    {P : J → FiniteGrp.{0}} {n r : ℕ} (prime : J → ℕ) (pr : ∀ j, (prime j).Prime)
    (distinctPrimes : Function.Injective prime) (valid : PrescribedSylowSizes prime n P)
    (bound : n < 2^r) (number : Fintype.card J ≤ r)
    (D : ChiefLabel n P) (x : I → MarkedClass n P) (inj : Function.Injective x)
    (packet : ∀ i : I, ChiefPacket prime (x i) D) (y : MarkedClass (n/D.k) D.models)
    (same : ∀ i : I, Quotient.mk (markedSetoid (n/D.k) D.models) (packet i).target = y) :
    Finite I ∧ Nat.card I ≤ (n/D.k) * D.k^(3*r) := by
  classical
  let Q := Quotient.out y
  have orig : Quotient.mk (markedSetoid (n/D.k) D.models) Q = y := Quotient.out_eq' y
  have equiv (i : I) : ∃ e : (packet i).target.group ≃* Q.group,
      ∀ j a, e ((packet i).target.mark j a) = Q.mark j a :=
    Quotient.exact ((same i).trans orig.symm)
  choose toQ respects using equiv
  let projections (i : I) := (toQ i).toMonoidHom.comp (packet i).π
  let marks (i : I) := (packet i).source.mark
  have proj_surj (i : I) : Function.Surjective (projections i) :=
    (toQ i).surjective.comp (packet i).surj
  have ker_base (i : I) {z : (packet i).source.group} :
      projections i z = 1 ↔ (packet i).π z = 1 := by
    change toQ i ((packet i).π z) = 1 ↔ _
    rw [← (toQ i).map_one, (toQ i).injective.eq_iff]
  have same_ker (i : I) : (projections i).ker = (packet i).π.ker := by
    ext z
    simp only [MonoidHom.mem_ker, ker_base]
  have same_marked_ker (i : I) (j : J) :
      ((projections i).comp (marks i j)).ker = ((packet i).π.comp ((packet i).source.mark j)).ker := by
    ext z
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, marks, ker_base]
  have cardP : Nat.card (P D.coordinate) ≤ 2^r := by
    rw [valid.size]
    exact (Nat.le_of_dvd valid.positive (Nat.ordProj_dvd n _)).trans bound.le
  have cop (j : J) (hj : j ≠ D.coordinate) : ¬ prime D.coordinate ∣ Nat.card (P j) := by
    rw [valid.size]
    have ne : prime D.coordinate ≠ prime j := fun h => hj (distinctPrimes h).symm
    have co := Nat.coprime_pow_primes 1 (n.factorization (prime j)) (pr D.coordinate) (pr j) ne
    apply (pr D.coordinate).coprime_iff_not_dvd.mp
    simpa using co
  let p := prime D.coordinate
  let _ : Fact p.Prime := ⟨pr D.coordinate⟩
  let ψ (j : J) : P j →* Q.group := (Q.mark j).comp (D.quotientMap j)
  have projecting (i : I) (j : J) : (projections i).comp (marks i j) = ψ j := by
    apply MonoidHom.ext
    intro a
    have h := DFunLike.congr_fun ((packet i).mark_project j) a
    change (packet i).π ((packet i).source.mark j a) = (packet i).target.mark j (D.quotientMap j a) at h
    change toQ i ((packet i).π ((packet i).source.mark j a)) = Q.mark j (D.quotientMap j a)
    rw [h, respects]
  have unique (i i' : I) (e : (packet i).source.group ≃* (packet i').source.group)
      (h : ∀ j a, e (marks i j a) = marks i' j a) : i=i' := by
    apply inj
    rw [← (packet i).source_class, ← (packet i').source_class]
    exact Quotient.sound ⟨e,h⟩
  have hsz (i : I) : Nat.card (P D.coordinate) = p^(Nat.card (packet i).source.group).factorization p := by
    rw [(packet i).source.size]
    exact valid.size _
  obtain ⟨fi,count⟩ := fixed_label_quotient_family_bound (p := p) D.kernels (D.k_le.trans bound.le) D.k_gt
    number cardP cop (fun i => (packet i).source.group) Q.group projections proj_surj marks
    (fun i j => (packet i).source.mark_injective j) hsz
    (fun i => (same_ker i).symm ▸ (packet i).contain)
    (fun i j => ((packet i).kerLabel j).trans (same_marked_ker i j).symm)
    (fun i => (same_ker i).symm ▸ (packet i).elementary)
    (fun i => (same_ker i).symm ▸ (packet i).minimal) ψ projecting unique
  exact ⟨fi, by simpa only [Q.size] using count⟩

end Erdos1160ChiefSeries

open scoped BigOperators
namespace Erdos1160ChiefSeries

/-- Cardinality is the sum of the finite fibers of a map into a finite type. -/
private theorem count_by_fibers {X Y : Type*} [Fintype Y] (f : X → Y)
    (fiberFinite : ∀ y, Finite {x : X // f x=y}) :
    Finite X ∧ Nat.card X = ∑ y : Y, Nat.card {x : X // f x=y} := by
  let (y : Y) : Finite {x : X // f x=y} := fiberFinite y
  let e : X ≃ ((y : Y) × {x : X // f x=y}) :=
    { toFun := fun x => ⟨f x,x,rfl⟩
      invFun := fun z => z.2.val
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨y,x,rfl⟩; rfl }
  exact ⟨Finite.of_injective e e.injective, (Nat.card_congr e).trans Nat.card_sigma⟩

private theorem marked_classes_one {J : Type} (P : J → FiniteGrp.{0}) :
    Finite (MarkedClass 1 P) ∧ Nat.card (MarkedClass 1 P) ≤ 1 := by
  have same (U V : Marked 1 P) : (markedSetoid 1 P).r U V := by
    let _ : Subsingleton U.group := (Nat.card_eq_one_iff_unique.mp U.size).1
    let _ : Subsingleton V.group := (Nat.card_eq_one_iff_unique.mp V.size).1
    let e : U.group ≃* V.group := MulEquiv.ofBijective (1 : U.group →* V.group)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun z => ⟨1, Subsingleton.elim _ z⟩⟩
    exact ⟨e,fun _ _ => Subsingleton.elim _ _⟩
  let _ : Subsingleton (MarkedClass 1 P) := ⟨fun a b =>
    Quotient.inductionOn₂ a b (fun u v => Quotient.sound (same u v))⟩
  exact ⟨inferInstance, Finite.card_le_one_iff_subsingleton.mpr inferInstance⟩

private abbrev ChiefSize (n : ℕ) := { k : Fin (n+1) // 1 < k.val }
private abbrev LabelCode {J : Type} (n : ℕ) (P : J → FiniteGrp.{0}) :=
  (j : J) × ((k : ChiefSize n) × KernelLabel P j k.val.val)

private def labelCodeEquiv {J : Type} (n : ℕ) (P : J → FiniteGrp.{0}) :
    ChiefLabel n P ≃ LabelCode n P where
  toFun d := ⟨d.coordinate,⟨⟨d.k, Nat.lt_succ_of_le d.k_le⟩,d.k_gt⟩,d.kernels⟩
  invFun z := ⟨z.1,z.2.1.val.val,z.2.1.property,Nat.le_of_lt_succ z.2.1.val.isLt,z.2.2⟩
  left_inv := by intro x; cases x; rfl
  right_inv := by rintro ⟨j, ⟨⟨k,hk⟩,g⟩,l⟩; rfl

/-- A logarithmic loss of one chief kernel pays for the count of actions, all
marks, kernel embeddings, and the choice of prime and kernel order. -/
private theorem block_cost_exponent {n k r : ℕ} (k_gt : 1 < k) (k_le : k ≤ n) (hn : n ≤ 2^r) :
    2^(Nat.log 2 k*r) * ((n/k) * k^(3*r) * 2^(10*r*Nat.log 2 (n/k))) * 2^(2*r) ≤
      2^(10*r*Nat.log 2 n) := by
  let a := Nat.log 2 k
  let t := Nat.log 2 (n/k)
  have pos : 0 < n/k := Nat.div_pos k_le (by omega)
  have as : 1 ≤ a := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
  have loss : a+t ≤ Nat.log 2 n :=
    (chief_factor_log_drop (by omega : k ≠ 0) pos.ne').trans
      (Nat.log_mono_right (by simpa [Nat.mul_comm] using Nat.div_mul_le_self n k))
  have ksize : k ≤ 2^(a+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  have rsize : n/k ≤ 2^r := (Nat.div_le_self n k).trans hn
  calc
    _ ≤ 2^(a*r) * (2^r * (2^(a+1))^(3*r) * 2^(10*r*t)) * 2^(2*r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul rsize (Nat.pow_le_pow_left ksize _))))
    _ = 2^(a*r+r+(a+1)*(3*r)+10*r*t+2*r) := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      nlinarith only [Nat.le_mul_of_pos_right r as, Nat.mul_le_mul_left (10*r) loss])

set_option maxHeartbeats 2000000 in
/-- Strong induction on the marked group order. The logarithmic order drop
pays for the finite quotient fibers and for all kernel choices at each step. -/
theorem marked_profile_recursive_bound {J : Type} [Fintype J] [DecidableEq J]
    (prime : J → ℕ) (pr : ∀ j, (prime j).Prime) (different : Function.Injective prime)
    (r : ℕ) (number : Fintype.card J ≤ r) :
    ∀ n (P : J → FiniteGrp.{0}), PrescribedSylowSizes prime n P → n < 2^r →
      Finite (MarkedClass n P) ∧ Nat.card (MarkedClass n P) ≤ 2^(10*r*Nat.log 2 n) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P valid lt
    by_cases h1 : n=1
    · subst n
      simpa using marked_classes_one P
    have big : 1 < n := by have := valid.positive; omega
    let X := MarkedClass n P
    let C := LabelCode n P
    let e := labelCodeEquiv n P
    have packets (x : X) := exists_chief_packet prime pr different valid big x
    choose lab labPacket using packets
    let tag (x : X) : C := e (lab x)
    let B (c : C) := {x : X // tag x = c}
    let D (c : C) := e.symm c
    have data (c : C) (x : B c) : ChiefPacket prime x.val (D c) := by
      have eq : lab x.val = D c := by
        have h := congrArg e.symm x.property
        change e.symm (e (lab x.val)) = D c at h
        simpa only [Equiv.symm_apply_apply] using h
      exact eq ▸ (labPacket x.val).some
    have fibers (c : C) : Finite (B c) ∧ Nat.card (B c) ≤
        (n/(D c).k) * (D c).k^(3*r) * 2^(10*r*Nat.log 2 (n/(D c).k)) := by
      by_cases inhabited : Nonempty (B c)
      swap
      · let empty : IsEmpty (B c) := ⟨fun x => inhabited ⟨x⟩⟩
        exact ⟨inferInstance, by rw [Nat.card_eq_zero.mpr (.inl empty)]; exact Nat.zero_le _⟩
      let sample := Classical.choice inhabited
      have smaller : n/(D c).k < n := Nat.div_lt_self valid.positive (D c).k_gt
      have sub := ih _ smaller _ (data c sample).target_valid (smaller.trans lt)
      let Y := MarkedClass (n/(D c).k) (D c).models
      let _ : Finite Y := sub.1
      let _ : Fintype Y := Fintype.ofFinite Y
      let qtag (x : B c) : Y := Quotient.mk _ (data c x).target
      have qfib (y : Y) : Finite {x : B c // qtag x=y} ∧
          Nat.card {x : B c // qtag x=y} ≤ (n/(D c).k) * (D c).k^(3*r) := by
        exact marked_packet_fiber_bound prime pr different valid lt number (D c)
          (fun z : {x : B c // qtag x=y} => z.val.val)
          (fun _ _ h => Subtype.ext (Subtype.ext h)) (fun z => data c z.val) y (fun z => z.property)
      have counts := count_by_fibers qtag (fun y => (qfib y).1)
      refine ⟨counts.1, ?_⟩
      calc
        _ = ∑ y : Y, Nat.card {x : B c // qtag x=y} := counts.2
        _ ≤ ∑ _y : Y, (n/(D c).k) * (D c).k^(3*r) := Finset.sum_le_sum (fun y _ => (qfib y).2)
        _ = ((n/(D c).k) * (D c).k^(3*r)) * Nat.card Y := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
          simp [mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ sub.2
    let (j : J) (k : ChiefSize n) : Finite (KernelLabel P j k.val.val) :=
      (kernelLabel_finite_card P j k.val.val).1
    let (j : J) (k : ChiefSize n) : Fintype (KernelLabel P j k.val.val) := Fintype.ofFinite _
    let _ : Fintype C := inferInstanceAs (Fintype ((j : J) × ((k : ChiefSize n) × KernelLabel P j k.val.val)))
    have total := count_by_fibers tag (fun c => (fibers c).1)
    refine ⟨total.1, ?_⟩
    have block (j : J) (z : ChiefSize n) :
        (∑ K : KernelLabel P j z.val.val, Nat.card (B ⟨j,z,K⟩)) * 2^(2*r) ≤
          2^(10*r*Nat.log 2 n) := by
      let k := z.val.val
      have k_gt : 1 < k := z.property
      have k_le : k ≤ n := Nat.le_of_lt_succ z.val.isLt
      have pcard : Nat.card (P j) ≤ 2^r := by
        rw [valid.size]
        exact (Nat.le_of_dvd valid.positive (Nat.ordProj_dvd n _)).trans lt.le
      have nK : Nat.card (KernelLabel P j k) ≤ 2^(Nat.log 2 k*r) := by
        calc
          _ ≤ Nat.card (P j)^Nat.log 2 k := (kernelLabel_finite_card P j k).2
          _ ≤ (2^r)^Nat.log 2 k := Nat.pow_le_pow_left pcard _
          _ = _ := by rw [← pow_mul, mul_comm r]
      have sumK : (∑ K : KernelLabel P j k, Nat.card (B ⟨j,z,K⟩)) ≤
          2^(Nat.log 2 k*r) * ((n/k) * k^(3*r) * 2^(10*r*Nat.log 2 (n/k))) := by
        calc
          _ ≤ ∑ _K : KernelLabel P j k, (n/k) * k^(3*r) * 2^(10*r*Nat.log 2 (n/k)) :=
            Finset.sum_le_sum (fun K _ => (fibers ⟨j,z,K⟩).2)
          _ = Nat.card (KernelLabel P j k) * ((n/k) * k^(3*r) * 2^(10*r*Nat.log 2 (n/k))) := by
            rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
            rfl
          _ ≤ _ := Nat.mul_le_mul_right _ nK
      exact (Nat.mul_le_mul_right _ sumK).trans (block_cost_exponent k_gt k_le lt.le)
    have hcodes : Nat.card X = ∑ j : J, ∑ z : ChiefSize n,
        ∑ K : KernelLabel P j z.val.val, Nat.card (B ⟨j,z,K⟩) := by
      rw [total.2]
      change (∑ c : (j : J) × ((k : ChiefSize n) × KernelLabel P j k.val.val), Nat.card (B c)) = _
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fintype.sum_sigma]
    have hsz : Fintype.card (ChiefSize n) ≤ 2^r := by
      have h := Fintype.card_subtype_le (fun k : Fin (n+1) => 1 < k.val)
      exact h.trans (by simpa using lt)
    have nout : Fintype.card J * Fintype.card (ChiefSize n) ≤ 2^(2*r) := by
      calc
        _ ≤ 2^r * 2^r := Nat.mul_le_mul (number.trans r.lt_two_pow_self.le) hsz
        _ = _ := by rw [← pow_add, two_mul]
    have hmul : Nat.card X * 2^(2*r) ≤ 2^(10*r*Nat.log 2 n) * 2^(2*r) := by
      rw [hcodes]
      simp only [Finset.sum_mul]
      calc
        _ ≤ ∑ _j : J, ∑ _z : ChiefSize n, 2^(10*r*Nat.log 2 n) := by
          apply Finset.sum_le_sum
          intro j _
          apply Finset.sum_le_sum
          intro z _
          have h := block j z
          simpa only [Finset.sum_mul] using h
        _ = 2^(10*r*Nat.log 2 n) * (Fintype.card J * Fintype.card (ChiefSize n)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ nout
    exact Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos _)

end Erdos1160ChiefSeries

open scoped BigOperators
namespace Erdos1160ChiefSeries

private theorem prime_indices_bound {q r : ℕ} (hq : 0 < q) (hqr : q < 2^r) :
    Fintype.card q.primeFactors ≤ r := by
  have h : 2^q.primeFactors.card ≤ q := by
    calc
      _ = ∏ p ∈ q.primeFactors, (2:ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ q.primeFactors, p^q.factorization p := by
        apply Finset.prod_le_prod'
        intro p hp
        have pp := Nat.prime_of_mem_primeFactors hp
        have v := pp.factorization_pos_of_dvd hq.ne' (Nat.dvd_of_mem_primeFactors hp)
        exact pp.two_le.trans (by simpa using Nat.pow_le_pow_right pp.pos v)
      _ = q := Nat.prod_factorization_pow_eq_self hq.ne'
  simpa only [Fintype.card_coe] using
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h.trans hqr.le)

end Erdos1160ChiefSeries

/-- The prescribed-Sylow estimate for soluble groups. -/
theorem Erdos1160ChiefSeries.solvable_odd_pyber_ten :
    ∀ q r : ℕ, Odd q → q < 2^r →
      (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = q ∧ Group.IsSolvable G}).ncard ≤
        2^(10*(r+1)^2) * ∏ p ∈ q.primeFactors, Erdos1160.g (p^q.factorization p) := by
  classical
  apply Erdos1160ChiefSeries.project_bound_of_marked_fibers 10
  intro q r odd size profile
  let P (j : q.primeFactors) := Erdos1160ChiefSeries.representative (profile j)
  have qpos : 0 < q := by obtain ⟨a,ha⟩ := odd; omega
  have valid : Erdos1160ChiefSeries.PrescribedSylowSizes (Subtype.val : q.primeFactors → ℕ) q P :=
    { positive := qpos
      size := fun j => Erdos1160ChiefSeries.representative_card (profile j)
      cover := fun p hp dv => ⟨⟨p,Nat.mem_primeFactors.mpr ⟨hp,dv,qpos.ne'⟩⟩,rfl⟩ }
  obtain ⟨fin, h⟩ := Erdos1160ChiefSeries.marked_profile_recursive_bound
    (Subtype.val : q.primeFactors → ℕ) (fun j => Nat.prime_of_mem_primeFactors j.property)
    Subtype.val_injective r (Erdos1160ChiefSeries.prime_indices_bound qpos size) q P valid size
  refine ⟨fin,h.trans (Nat.pow_le_pow_right (by decide) ?_)⟩
  have lr := (Nat.log_lt_of_lt_pow qpos.ne' size).le
  nlinarith only [Nat.mul_le_mul_left (10*r) lr, Nat.zero_le r]

namespace OMA.PantelidakisR2H1

open Finset CategoryTheory Erdos1160

lemma log_gap {p a m A B : ℕ} (h : 2 ^ A ≤ p ^ B) (hp : p ^ a ≤ 2 ^ m) :
    A * a ≤ B * m := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ (A * a) = (2 ^ A) ^ a := pow_mul 2 A a
    _ ≤ (p ^ B) ^ a := Nat.pow_le_pow_left h a
    _ = (p ^ a) ^ B := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (2 ^ m) ^ B := Nat.pow_le_pow_left hp B
    _ = 2 ^ (B * m) := by rw [← pow_mul, Nat.mul_comm]

lemma lin_le_two_pow_div60 (b : ℕ) : 60 * b + 62 ≤ 2 ^ (b + 9) := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have h2 : 512 ≤ 2 ^ (b + 9) := by
      rw [pow_add]
      change 512 ≤ 2 ^ b * 512
      nlinarith
    have hstep : 2 ^ (b + 1 + 9) = 2 ^ (b + 9) + 2 ^ (b + 9) := by
      rw [show b + 1 + 9 = (b + 9) + 1 by omega, pow_succ]
      ring
    omega

lemma add_two_le_two_pow (a : ℕ) : a + 2 ≤ 2 ^ (a / 60 + 9) := by
  have h1 : a + 2 ≤ 60 * (a / 60) + 62 := by omega
  exact h1.trans (lin_le_two_pow_div60 (a / 60))

lemma local_three {a m : ℕ} (hr : 3 ^ a ≤ 2 ^ m) :
    Erdos1160.g (3 ^ a) ^ 2700 ≤
      (3 ^ a) ^ (87 * m ^ 2) * 2 ^ (3537 * m ^ 2 + 76737 * m) := by
  have hx : 19 * a ≤ 12 * m := log_gap (by norm_num : 2 ^ 19 ≤ 3 ^ 12) hr
  have hx2 : 361 * a ^ 2 ≤ 144 * m ^ 2 := by
    have hsq := Nat.pow_le_pow_left hx 2
    nlinarith
  have hs : 216 * a ^ 2 ≤ 87 * m ^ 2 := by nlinarith
  have hbase := OMA.SimsLite.gg_three_pow_25 a
  have hpow108 : Erdos1160.g (3 ^ a) ^ 2700 ≤
      ((a + 2) ^ (13500 * a) * 3 ^ (5400 * a ^ 2)) * (3 ^ a) ^ (216 * a ^ 2) := by
    calc Erdos1160.g (3 ^ a) ^ 2700
        = (Erdos1160.g (3 ^ a) ^ 25) ^ 108 := by
          rw [show 2700 = 25 * 108 by norm_num, pow_mul]
      _ ≤ ((a + 2) ^ (125 * a) * 3 ^ (2 * a ^ 3 + 50 * a ^ 2)) ^ 108 :=
          Nat.pow_le_pow_left hbase 108
      _ = ((a + 2) ^ (13500 * a) * 3 ^ (5400 * a ^ 2)) * (3 ^ a) ^ (216 * a ^ 2) := by
          rw [mul_pow, ← pow_mul, ← pow_mul,
            show 125 * a * 108 = 13500 * a by ring,
            show (2 * a ^ 3 + 50 * a ^ 2) * 108 = 5400 * a ^ 2 + a * (216 * a ^ 2) by ring,
            pow_add, pow_mul 3 a (216 * a ^ 2), ← mul_assoc]
  have ha2 : (a + 2) ^ (13500 * a) ≤ 2 ^ (225 * a ^ 2 + 121500 * a) := by
    have hd : 60 * (a / 60) ≤ a := Nat.mul_div_le a 60
    calc (a + 2) ^ (13500 * a)
        ≤ (2 ^ (a / 60 + 9)) ^ (13500 * a) :=
          Nat.pow_le_pow_left (add_two_le_two_pow a) (13500 * a)
      _ = 2 ^ ((a / 60 + 9) * (13500 * a)) := (pow_mul 2 _ _).symm
      _ ≤ 2 ^ (225 * a ^ 2 + 121500 * a) := by
          apply Nat.pow_le_pow_right (by decide : 1 ≤ 2)
          nlinarith
  have h3pow : 3 ^ (5400 * a ^ 2) ≤ 2 ^ (8640 * a ^ 2) := by
    calc 3 ^ (5400 * a ^ 2)
        = (3 ^ 5) ^ (1080 * a ^ 2) := by
          rw [← pow_mul, show 5 * (1080 * a ^ 2) = 5400 * a ^ 2 by ring]
      _ ≤ (2 ^ 8) ^ (1080 * a ^ 2) :=
          Nat.pow_le_pow_left (by norm_num : 3 ^ 5 ≤ 2 ^ 8) (1080 * a ^ 2)
      _ = 2 ^ (8640 * a ^ 2) := by
          rw [← pow_mul, show 8 * (1080 * a ^ 2) = 8640 * a ^ 2 by ring]
  have hextra : (a + 2) ^ (13500 * a) * 3 ^ (5400 * a ^ 2) ≤
      2 ^ (3537 * m ^ 2 + 76737 * m) := by
    calc (a + 2) ^ (13500 * a) * 3 ^ (5400 * a ^ 2)
        ≤ 2 ^ (225 * a ^ 2 + 121500 * a) * 2 ^ (8640 * a ^ 2) := Nat.mul_le_mul ha2 h3pow
      _ = 2 ^ (8865 * a ^ 2 + 121500 * a) := by
          rw [← pow_add, show 225 * a ^ 2 + 121500 * a + 8640 * a ^ 2 = 8865 * a ^ 2 + 121500 * a by ring]
      _ ≤ 2 ^ (3537 * m ^ 2 + 76737 * m) := by
          apply Nat.pow_le_pow_right (by decide : 1 ≤ 2)
          nlinarith
  calc Erdos1160.g (3 ^ a) ^ 2700
      ≤ ((a + 2) ^ (13500 * a) * 3 ^ (5400 * a ^ 2)) * (3 ^ a) ^ (216 * a ^ 2) := hpow108
    _ ≤ 2 ^ (3537 * m ^ 2 + 76737 * m) * (3 ^ a) ^ (87 * m ^ 2) :=
        Nat.mul_le_mul hextra (Nat.pow_le_pow_right (by positivity) hs)
    _ = (3 ^ a) ^ (87 * m ^ 2) * 2 ^ (3537 * m ^ 2 + 76737 * m) := Nat.mul_comm _ _

lemma local_ge_five {p a m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : p ^ a ≤ 2 ^ m) :
    Erdos1160.g (p ^ a) ^ 2700 ≤ (p ^ a) ^ (87 * m ^ 2) := by
  have hx : 16 * a ≤ 7 * m :=
    log_gap ((by norm_num : 2 ^ 16 ≤ 5 ^ 7).trans (Nat.pow_le_pow_left hp5 7)) hr
  have hx2 : 256 * a ^ 2 ≤ 49 * m ^ 2 := by
    have hsq := Nat.pow_le_pow_left hx 2
    nlinarith
  have hs : 450 * a ^ 2 ≤ 87 * m ^ 2 := by nlinarith
  have hb : Erdos1160.g (p ^ a) ^ 6 ≤ p ^ (a ^ 3) :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.pos)).trans (OMA.PC.g_pow_six_le p a hp)
  calc Erdos1160.g (p ^ a) ^ 2700
      = (Erdos1160.g (p ^ a) ^ 6) ^ 450 := by
        rw [show 2700 = 6 * 450 by norm_num, pow_mul]
    _ ≤ (p ^ (a ^ 3)) ^ 450 := Nat.pow_le_pow_left hb 450
    _ = (p ^ a) ^ (450 * a ^ 2) := by
        rw [← pow_mul, ← pow_mul, show a ^ 3 * 450 = a * (450 * a ^ 2) by ring]
    _ ≤ (p ^ a) ^ (87 * m ^ 2) := Nat.pow_le_pow_right (Nat.pow_pos hp.pos) hs

theorem main_bound : OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.H1 := by
  classical
  intro n m hm300 _hm1700 hodd _hgt hlt
  have hn0 : 0 < n := by obtain ⟨u, hu⟩ := hodd; omega
  let T := 3537 * m ^ 2 + 76737 * m
  have local_bound (p : ℕ) (hp : p ∈ n.primeFactors) :
      Erdos1160.g (p ^ n.factorization p) ^ 2700 ≤
        (p ^ n.factorization p) ^ (87 * m ^ 2) * (if p = 3 then 2 ^ T else 1) := by
    let a := n.factorization p
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hr : p ^ a ≤ 2 ^ m := (Nat.le_of_dvd hn0 (Nat.ordProj_dvd n p)).trans hlt.le
    have hn2 : p ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
    by_cases h3 : p = 3
    · subst p
      rw [if_pos rfl]
      exact local_three hr
    · rw [if_neg h3, mul_one]
      have hp5 : 5 ≤ p := by
        have hp2 := hprime.two_le
        have hn4 : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hprime)
        omega
      exact local_ge_five hprime hp5 hr
  have hcost : (∏ p ∈ n.primeFactors, if p = 3 then (2 : ℕ) ^ T else 1) ≤ 2 ^ T := by
    rw [Finset.prod_ite_eq']
    split <;> first | exact le_rfl | exact Nat.one_le_two_pow
  have hprod : (∏ p ∈ n.primeFactors, Erdos1160.g (p ^ n.factorization p)) ^ 2700 ≤
      2 ^ (87 * m ^ 3 + T) := by
    calc (∏ p ∈ n.primeFactors, Erdos1160.g (p ^ n.factorization p)) ^ 2700
        = ∏ p ∈ n.primeFactors, Erdos1160.g (p ^ n.factorization p) ^ 2700 :=
          (Finset.prod_pow ..).symm
      _ ≤ ∏ p ∈ n.primeFactors,
            ((p ^ n.factorization p) ^ (87 * m ^ 2) * (if p = 3 then 2 ^ T else 1)) :=
          Finset.prod_le_prod' local_bound
      _ = n ^ (87 * m ^ 2) * (∏ p ∈ n.primeFactors, if p = 3 then (2 : ℕ) ^ T else 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow]
          have he : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
            Nat.prod_factorization_pow_eq_self hn0.ne'
          rw [he]
      _ ≤ (2 ^ m) ^ (87 * m ^ 2) * 2 ^ T :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hlt.le _) hcost
      _ = 2 ^ (87 * m ^ 3 + T) := by
          rw [← pow_mul, ← pow_add, show m * (87 * m ^ 2) = 87 * m ^ 3 by ring]
  let S := (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G}).ncard
  have hpyb := Erdos1160ChiefSeries.solvable_odd_pyber_ten n m hodd hlt
  have hS : S ^ 2700 ≤ 2 ^ (87 * m ^ 3 + 27000 * (m + 1) ^ 2 + T) := by
    calc S ^ 2700
        ≤ (2 ^ (10 * (m + 1) ^ 2) * ∏ p ∈ n.primeFactors, Erdos1160.g (p ^ n.factorization p)) ^ 2700 :=
          Nat.pow_le_pow_left hpyb 2700
      _ ≤ (2 ^ (10 * (m + 1) ^ 2)) ^ 2700 * 2 ^ (87 * m ^ 3 + T) := by
          rw [mul_pow]
          exact Nat.mul_le_mul_left _ hprod
      _ = 2 ^ (87 * m ^ 3 + 27000 * (m + 1) ^ 2 + T) := by
          rw [← pow_mul, ← pow_add,
            show 10 * (m + 1) ^ 2 * 2700 + (87 * m ^ 3 + T) =
              87 * m ^ 3 + 27000 * (m + 1) ^ 2 + T by ring]
  have hhig : 2 ^ (200 * m ^ 3) ≤ Erdos1160.g (2 ^ m) ^ 2700 * 2 ^ (1200 * m ^ 2) := by
    have hh := Nat.pow_le_pow_left (Erdos1160Growth.SharpFamily.higman_lower_all m (by omega)) 100
    calc 2 ^ (200 * m ^ 3)
        = (2 ^ (2 * m ^ 3)) ^ 100 := by
          rw [← pow_mul, show 2 * m ^ 3 * 100 = 200 * m ^ 3 by ring]
      _ ≤ (Erdos1160.g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2)) ^ 100 := hh
      _ = Erdos1160.g (2 ^ m) ^ 2700 * 2 ^ (1200 * m ^ 2) := by
          rw [mul_pow, ← pow_mul, ← pow_mul,
            show 27 * 100 = 2700 by norm_num,
            show 12 * m ^ 2 * 100 = 1200 * m ^ 2 by ring]
  have hexp : 87 * m ^ 3 + 27000 * (m + 1) ^ 2 + T + 1200 * m ^ 2 ≤ 200 * m ^ 3 := by
    dsimp only [T]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm300
    have hcert : 200 * (300 + k) ^ 3 =
        (87 * (300 + k) ^ 3 + 27000 * (300 + k + 1) ^ 2 +
          (3537 * (300 + k) ^ 2 + 76737 * (300 + k)) + 1200 * (300 + k) ^ 2) +
        (113 * k ^ 3 + 69963 * k ^ 2 + 11337063 * k + 155421900) := by ring
    omega
  have hmul : S ^ 2700 * 2 ^ (1200 * m ^ 2) ≤ Erdos1160.g (2 ^ m) ^ 2700 * 2 ^ (1200 * m ^ 2) := by
    calc S ^ 2700 * 2 ^ (1200 * m ^ 2)
        ≤ 2 ^ (87 * m ^ 3 + 27000 * (m + 1) ^ 2 + T) * 2 ^ (1200 * m ^ 2) :=
          Nat.mul_le_mul_right _ hS
      _ = 2 ^ (87 * m ^ 3 + 27000 * (m + 1) ^ 2 + T + 1200 * m ^ 2) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (200 * m ^ 3) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp
      _ ≤ Erdos1160.g (2 ^ m) ^ 2700 * 2 ^ (1200 * m ^ 2) := hhig
  have hpow : S ^ 2700 ≤ Erdos1160.g (2 ^ m) ^ 2700 :=
    Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos _)
  exact (Nat.pow_le_pow_iff_left (by decide : 2700 ≠ 0)).mp hpow

end OMA.PantelidakisR2H1

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.H1 :=
  OMA.PantelidakisR2H1.main_bound
