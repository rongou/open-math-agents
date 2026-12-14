import OMAStatements.S_mo_288517
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-
The crux is local generation by algebraic cocharacters.
For every r : ℕ and every G : Subgroup (ComplexGL r), if IsReductiveAlgebraic G,
there exists U : Set (CoordinateSpace r) such that IsOpen U,
coordinates (1 : ComplexGL r) ∈ U, and for every g : G with coordinates g.val ∈ U,
g ∈ ⨆ a : cocharacters G, a.val.range.
Here cocharacters G consists of all monoid homomorphisms a : ℂˣ →* G for which
for every i : CoordinateIndex r there exists p : MvPolynomial Bool ℂ such that
for every u : ℂˣ, eval (torusCoordinates u) p = coordinates (a u).val i.
-/

open OMA.S_mo_288517
open MvPolynomial

private theorem coordinates_injective {n : ℕ} :
    Function.Injective (@coordinates n) := by
  intro g h he
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  exact congrFun he (Sum.inl (i, j))

private def invCoordinate {n : ℕ} : CoordinateIndex n → CoordinateIndex n :=
  Sum.elim Sum.inr Sum.inl

private theorem coordinates_inv {n : ℕ} (g : ComplexGL n) (i : CoordinateIndex n) :
    coordinates g⁻¹ i = coordinates g (invCoordinate i) := by
  rcases i with ⟨i, j⟩ | ⟨i, j⟩
  · rfl
  · simp [coordinates, invCoordinate]

private noncomputable def matrixProductPolynomial {n : ℕ} {ι : Type*}
    (p q : Fin n → Fin n → MvPolynomial ι ℂ) :
    Fin n → Fin n → MvPolynomial ι ℂ :=
  fun i j => ∑ k, p i k * q k j

private theorem eval_matrixProductPolynomial {n : ℕ} {ι : Type*}
    (p q : Fin n → Fin n → MvPolynomial ι ℂ) (z : ι → ℂ) (i j : Fin n) :
    eval z (matrixProductPolynomial p q i j) =
      ∑ k, eval z (p i k) * eval z (q k j) := by
  simp [matrixProductPolynomial, eval_sum]

private noncomputable def productPolynomial {n : ℕ} {ι : Type*}
    (p q : CoordinateIndex n → MvPolynomial ι ℂ) :
    CoordinateIndex n → MvPolynomial ι ℂ
  | Sum.inl (i, j) =>
    matrixProductPolynomial (fun a b => p (Sum.inl (a, b)))
      (fun a b => q (Sum.inl (a, b))) i j
  | Sum.inr (i, j) =>
    matrixProductPolynomial (fun a b => q (Sum.inr (a, b)))
      (fun a b => p (Sum.inr (a, b))) i j

private theorem eval_productPolynomial {n : ℕ} {ι : Type*}
    (p q : CoordinateIndex n → MvPolynomial ι ℂ) (z : ι → ℂ)
    (g h : ComplexGL n)
    (hp : ∀ i, eval z (p i) = coordinates g i)
    (hq : ∀ i, eval z (q i) = coordinates h i)
    (i : CoordinateIndex n) :
    eval z (productPolynomial p q i) = coordinates (g * h) i := by
  rcases i with ⟨i, j⟩ | ⟨i, j⟩
  · simp [productPolynomial, eval_matrixProductPolynomial, hp, hq,
      coordinates, Matrix.mul_apply]
  · simp [productPolynomial, eval_matrixProductPolynomial, hp, hq,
      coordinates, Matrix.mul_apply]

private theorem eval_substitution {ι ι' : Type*} (p : MvPolynomial ι' ℂ)
    (q : ι' → MvPolynomial ι ℂ) (z : ι → ℂ) :
    eval z (bind₁ q p) = eval (fun i => eval z (q i)) p := by
  exact aeval_bind₁ z q p

private theorem eval_left_translate {n : ℕ} (a x : ComplexGL n)
    (p : MvPolynomial (CoordinateIndex n) ℂ) :
    eval (coordinates x) (bind₁ (productPolynomial (fun i => C (coordinates a i)) X) p) =
      eval (coordinates (a * x)) p := by
  rw [eval_substitution]
  apply congrArg (fun e => eval e p)
  funext i
  exact eval_productPolynomial _ _ _ _ _ (fun j => eval_C _) (fun j => eval_X j) i

private theorem eval_right_translate {n : ℕ} (a x : ComplexGL n)
    (p : MvPolynomial (CoordinateIndex n) ℂ) :
    eval (coordinates x) (bind₁ (productPolynomial X (fun i => C (coordinates a i))) p) =
      eval (coordinates (x * a)) p := by
  rw [eval_substitution]
  apply congrArg (fun e => eval e p)
  funext i
  exact eval_productPolynomial _ _ _ _ _ (fun j => eval_X j) (fun j => eval_C _) i

private def algebraicHull {n : ℕ} (G : Subgroup (ComplexGL n)) :
    Subgroup (ComplexGL n) where
  carrier := {g | ∀ p : MvPolynomial (CoordinateIndex n) ℂ,
    (∀ a : G, eval (coordinates a.val) p = 0) → eval (coordinates g) p = 0}
  one_mem' := fun p hp => hp 1
  mul_mem' := by
    intro a b ha hb p hp
    have h₁ (x : G) : eval (coordinates (a * x.val)) p = 0 := by
      rw [← eval_right_translate x.val]
      apply ha
      intro y
      rw [eval_right_translate]
      exact hp (y * x)
    rw [← eval_left_translate a]
    apply hb
    intro x
    rw [eval_left_translate]
    exact h₁ x
  inv_mem' := by
    intro a ha p hp
    have hInv (x : ComplexGL n) :
        eval (coordinates x) (rename invCoordinate p) = eval (coordinates x⁻¹) p := by
      rw [eval_rename]
      apply congrArg (fun e => eval e p)
      funext i
      exact (coordinates_inv x i).symm
    rw [← hInv]
    apply ha
    intro x
    rw [hInv]
    exact hp x⁻¹

private theorem le_algebraicHull {n : ℕ} (G : Subgroup (ComplexGL n)) :
    G ≤ algebraicHull G :=
  fun g hg p hp => hp ⟨g, hg⟩

private theorem algebraicHull_le_of_equations {n : ℕ} {G H : Subgroup (ComplexGL n)}
    (hle : G ≤ H) (hH : IsPolynomialZeroLocus (Set.range fun h : H => coordinates h.val)) :
    algebraicHull G ≤ H := by
  obtain ⟨eqs, heqs⟩ := hH
  intro a ha
  have ha' : coordinates a ∈ Set.range (fun h : H => coordinates h.val) := by
    rw [heqs]
    intro p hp
    apply ha
    intro g
    have hmem : coordinates g.val ∈ Set.range (fun h : H => coordinates h.val) :=
      ⟨⟨g.val, hle g.property⟩, rfl⟩
    rw [heqs] at hmem
    exact hmem p hp
  obtain ⟨b, hb⟩ := ha'
  exact coordinates_injective hb ▸ b.property

private def matrixPart {n : ℕ} (z : CoordinateSpace n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => z (Sum.inl (i, j))

private def inversePart {n : ℕ} (z : CoordinateSpace n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => z (Sum.inr (i, j))

private noncomputable def inverseEquation {n : ℕ} (swap : Bool) (i j : Fin n) :
    MvPolynomial (CoordinateIndex n) ℂ :=
  let f := if swap then Sum.inr else Sum.inl
  let g := if swap then Sum.inl else Sum.inr
  matrixProductPolynomial (fun a b => X (f (a, b))) (fun a b => X (g (a, b))) i j -
    C ((1 : Matrix (Fin n) (Fin n) ℂ) i j)

private theorem eval_inverseEquation_false {n : ℕ} (z : CoordinateSpace n) (i j : Fin n) :
    eval z (inverseEquation false i j) = (matrixPart z * inversePart z - 1) i j := by
  simp [inverseEquation, eval_matrixProductPolynomial, matrixPart, inversePart, Matrix.mul_apply]

private theorem eval_inverseEquation_true {n : ℕ} (z : CoordinateSpace n) (i j : Fin n) :
    eval z (inverseEquation true i j) = (inversePart z * matrixPart z - 1) i j := by
  simp [inverseEquation, eval_matrixProductPolynomial, matrixPart, inversePart, Matrix.mul_apply]

private theorem exists_coordinates_iff {n : ℕ} (z : CoordinateSpace n) :
    (∃ a : ComplexGL n, coordinates a = z) ↔
      ∀ b i j, eval z (inverseEquation b i j) = 0 := by
  constructor
  · rintro ⟨a, rfl⟩ b i j
    have hm : matrixPart (coordinates a) = (a : Matrix (Fin n) (Fin n) ℂ) := rfl
    have hi : inversePart (coordinates a) = (a⁻¹ : ComplexGL n).val := rfl
    cases b
    · rw [eval_inverseEquation_false, hm, hi, Units.mul_inv, sub_self, Matrix.zero_apply]
    · rw [eval_inverseEquation_true, hm, hi, Units.inv_mul, sub_self, Matrix.zero_apply]
  · intro h
    have h₁ : matrixPart z * inversePart z = 1 := by
      ext i j
      exact sub_eq_zero.mp (by simpa only [eval_inverseEquation_false, Matrix.sub_apply] using h false i j)
    have h₂ : inversePart z * matrixPart z = 1 := by
      ext i j
      exact sub_eq_zero.mp (by simpa only [eval_inverseEquation_true, Matrix.sub_apply] using h true i j)
    refine ⟨⟨matrixPart z, inversePart z, h₁, h₂⟩, ?_⟩
    funext i
    rcases i with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

private theorem algebraicHull_isPolynomialZeroLocus {n : ℕ} (G : Subgroup (ComplexGL n)) :
    IsPolynomialZeroLocus (Set.range fun g : algebraicHull G => coordinates g.val) := by
  let equations : Set (MvPolynomial (CoordinateIndex n) ℂ) :=
    {p | ∀ g : G, eval (coordinates g.val) p = 0}
  refine ⟨equations, Set.ext fun z => ?_⟩
  constructor
  · rintro ⟨x, rfl⟩ p hp
    exact x.property p hp
  · intro hz
    have hinv (b i j) : eval z (inverseEquation b i j) = 0 :=
      hz _ (fun g => (exists_coordinates_iff _).mp ⟨g.val, rfl⟩ b i j)
    obtain ⟨g, rfl⟩ := (exists_coordinates_iff z).mpr hinv
    exact ⟨⟨g, fun p hp => hz p hp⟩, rfl⟩

private noncomputable def matrixFunctionalPolynomial {n : ℕ} {ι : Type*}
    (L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ)
    (p : Fin n → Fin n → MvPolynomial ι ℂ) :
    MvPolynomial ι ℂ :=
  ∑ i, ∑ j, C (L (Matrix.single i j 1)) * p i j

private theorem eval_matrixFunctionalPolynomial {n : ℕ} {ι : Type*}
    (L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ)
    (p : Fin n → Fin n → MvPolynomial ι ℂ) (z : ι → ℂ) :
    eval z (matrixFunctionalPolynomial L p) =
      L (Matrix.of fun i j => eval z (p i j)) := by
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => eval z (p i j)
  have hA : (∑ i, ∑ j, A i j • Matrix.single i j 1) = A := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using (Matrix.matrix_eq_sum_single A).symm
  change eval z (matrixFunctionalPolynomial L p) = L A
  conv_rhs => rw [← hA]
  simp only [matrixFunctionalPolynomial, eval_sum, map_mul, eval_C, map_sum, map_smul, smul_eq_mul]
  simp [A, mul_comm]

private theorem algebraicHull_conjugates_subspace {n : ℕ} (G : Subgroup (ComplexGL n))
    (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (hG : ∀ g : G, ∀ X ∈ V, g.val.val * X * (g.val⁻¹).val ∈ V) :
    ∀ g : algebraicHull G, ∀ X ∈ V, g.val.val * X * (g.val⁻¹).val ∈ V := by
  intro g A hA
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).mp
  intro L hL
  let q := matrixProductPolynomial
    (matrixProductPolynomial (fun i j => X (Sum.inl (i, j))) (fun i j => C (A i j)))
    (fun i j => X (Sum.inr (i, j)))
  let p := matrixFunctionalPolynomial L q
  have hp (a : ComplexGL n) : eval (coordinates a) p = L (a.val * A * a⁻¹.val) := by
    rw [eval_matrixFunctionalPolynomial]
    congr 1
    ext i j
    simp [q, eval_matrixProductPolynomial, coordinates, Matrix.mul_apply]
  rw [← hp]
  apply g.property
  intro a
  rw [hp]
  exact (Submodule.mem_dualAnnihilator (W := V) L).mp hL _ (hG a A hA)

private noncomputable def matrixExpUnit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ComplexGL n where
  val := NormedSpace.exp A
  inv := NormedSpace.exp (-A)
  val_inv := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  inv_val := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]

private theorem matrixExpUnit_conj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (g : ComplexGL n) :
    g * matrixExpUnit A * g⁻¹ = matrixExpUnit (g.val * A * g⁻¹.val) := by
  apply Units.ext
  exact (Matrix.exp_units_conj g A).symm

private def expGenerated {n : ℕ} (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    Subgroup (ComplexGL n) :=
  Subgroup.closure (matrixExpUnit '' (V : Set (Matrix (Fin n) (Fin n) ℂ)))

private theorem algebraicHull_normalizes_expGenerated {n : ℕ}
    (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (hV : ∀ g : expGenerated V, ∀ A ∈ V, g.val.val * A * g.val⁻¹.val ∈ V) :
    ∀ g : algebraicHull (expGenerated V), ∀ x : expGenerated V,
      g.val * x.val * g.val⁻¹ ∈ expGenerated V := by
  intro g x
  have heq : ∀ a : ComplexGL n, MulAut.conj g.val a = g.val * a * g.val⁻¹ := by
    intro a
    rfl
  rw [← heq]
  have hle : expGenerated V ≤ (expGenerated V).comap (MulAut.conj g.val).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨A, hA, rfl⟩
    change MulAut.conj g.val (matrixExpUnit A) ∈ expGenerated V
    rw [heq, matrixExpUnit_conj]
    apply Subgroup.subset_closure
    exact ⟨_, algebraicHull_conjugates_subspace _ V hV g A hA, rfl⟩
  exact hle x.property

private theorem algebraicHull_commutes_of_commutes {n : ℕ}
    (G : Subgroup (ComplexGL n)) (g : ComplexGL n)
    (hG : ∀ x : G, Commute x.val g) :
    ∀ x : algebraicHull G, Commute x.val g := by
  intro x
  change x.val * g = g * x.val
  apply coordinates_injective
  funext i
  let p := productPolynomial X (fun j => C (coordinates g j)) i -
    productPolynomial (fun j => C (coordinates g j)) X i
  have hp (a : ComplexGL n) : eval (coordinates a) p =
      coordinates (a * g) i - coordinates (g * a) i := by
    simp only [p, map_sub]
    rw [eval_productPolynomial _ _ _ _ _ (fun j => eval_X j) (fun _ => eval_C _) i,
      eval_productPolynomial _ _ _ _ _ (fun _ => eval_C _) (fun j => eval_X j) i]
  apply sub_eq_zero.mp
  rw [← hp]
  apply x.property
  intro a
  rw [hp, (hG a).eq, sub_self]

open scoped commutatorElement

private theorem algebraicHull_commutator_eq_of_perfect_split
    {n : ℕ} (G : Subgroup (ComplexGL n)) {B : Type*} [Group B]
    (π : algebraicHull G →* B)
    (hπ : Function.Bijective (π.comp (Subgroup.inclusion (le_algebraicHull G))))
    (hN : ∀ g : algebraicHull G, ∀ x : G, g.val * x.val * g.val⁻¹ ∈ G)
    (hperf : commutator G = ⊤) :
    ⁅algebraicHull G, algebraicHull G⁆ = G := by
  let inclusion : G →* algebraicHull G := Subgroup.inclusion (le_algebraicHull G)
  let N : Subgroup (algebraicHull G) := inclusion.range
  have hNmem (x : algebraicHull G) : x ∈ N ↔ x.val ∈ G := by
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x.val, hx⟩, rfl⟩
  letI : N.Normal := ⟨fun x hx y => (hNmem _).mpr (hN y ⟨x.val, (hNmem x).mp hx⟩)⟩
  have hker_comm (x : algebraicHull G) (hx : x ∈ π.ker) (g : G) :
      Commute g.val x.val := by
    have hn : x.val * g.val * x.val⁻¹ ∈ G := hN x g
    have he : inclusion ⟨x.val * g.val * x.val⁻¹, hn⟩ = x * inclusion g * x⁻¹ := rfl
    have hg := hπ.1 (a₁ := ⟨_, hn⟩) (a₂ := g) (by
      change π (inclusion ⟨_, hn⟩) = π (inclusion g)
      rw [he]
      simp [map_mul, show π x = 1 from hx])
    have hc : x * inclusion g * x⁻¹ = inclusion g := by rw [← he, hg]
    have hc' : x * inclusion g = inclusion g * x := mul_inv_eq_iff_eq_mul.mp hc
    exact (congrArg Subtype.val hc').symm
  have hcenter (x : algebraicHull G) (hx : x ∈ π.ker) (y : algebraicHull G) :
      Commute y x := by
    have h := algebraicHull_commutes_of_commutes G x.val (hker_comm x hx) y
    exact Subtype.ext h.eq
  have hsup : N ⊔ π.ker = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨g, hg⟩ := hπ.2 (π x)
    have hker : (inclusion g)⁻¹ * x ∈ π.ker := by
      change π ((inclusion g)⁻¹ * x) = 1
      change π (inclusion g) = π x at hg
      simp [hg]
    have hgmem : inclusion g ∈ N ⊔ π.ker :=
      (le_sup_left : N ≤ N ⊔ π.ker) ⟨g, rfl⟩
    have hkmem : (inclusion g)⁻¹ * x ∈ N ⊔ π.ker :=
      (le_sup_right : π.ker ≤ N ⊔ π.ker) hker
    simpa only [mul_inv_cancel_left] using (N ⊔ π.ker).mul_mem hgmem hkmem
  have hc : IsMulCommutative π.ker :=
    ⟨⟨fun x y => Subtype.ext (hcenter y.val y.property x.val).eq⟩⟩
  have hderived : commutator (algebraicHull G) ≤ N :=
    Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top hsup hc
  apply le_antisymm
  · intro x hx
    rw [← (algebraicHull G).map_subtype_commutator] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (hNmem y).mp (hderived hy)
  · have hG : ⁅G, G⁆ = G := by
      rw [← G.map_subtype_commutator, hperf, ← MonoidHom.range_eq_map, G.range_subtype]
    exact hG.ge.trans (Subgroup.commutator_mono (le_algebraicHull G) (le_algebraicHull G))

private theorem eval_scaled_left_product {n : ℕ} {ι : Type*}
    (p : CoordinateIndex n → MvPolynomial ι ℂ) (z : ι → ℂ)
    (a b : ComplexGL n) (c : ℂ)
    (hp : ∀ i, eval z (p i) = c * coordinates b i)
    (i : CoordinateIndex n) :
    eval z (productPolynomial (fun j => C (coordinates a j)) p i) =
      c * coordinates (a * b) i := by
  rcases i with ⟨i, j⟩ | ⟨i, j⟩ <;>
    simp only [productPolynomial, eval_matrixProductPolynomial, eval_C, hp, coordinates,
      Units.val_mul, mul_inv_rev, Matrix.mul_apply, Finset.mul_sum] <;>
    apply Finset.sum_congr rfl <;> intro k _ <;> ring

private def denominatorIdeal {r n : ℕ} {G : Subgroup (ComplexGL r)}
    {H : Subgroup (ComplexGL n)} (f : G →* H) :
    Ideal (MvPolynomial (CoordinateIndex r) ℂ) where
  carrier := {q | ∀ i : CoordinateIndex n, ∃ p : MvPolynomial (CoordinateIndex r) ℂ,
    ∀ g : G, eval (coordinates g.val) p = eval (coordinates g.val) q * coordinates (f g).val i}
  zero_mem' := by
    intro i
    exact ⟨0, fun _ => by simp⟩
  add_mem' := by
    intro a b ha hb i
    obtain ⟨p, hp⟩ := ha i
    obtain ⟨q, hq⟩ := hb i
    exact ⟨p + q, fun g => by simp [hp, hq, add_mul]⟩
  smul_mem' := by
    intro a b hb i
    obtain ⟨p, hp⟩ := hb i
    exact ⟨a * p, fun g => by simp [hp, mul_assoc, smul_eq_mul]⟩

private theorem denominatorIdeal_translate {r n : ℕ} {G : Subgroup (ComplexGL r)}
    {H : Subgroup (ComplexGL n)} (f : G →* H) (a : G)
    {q : MvPolynomial (CoordinateIndex r) ℂ} (hq : q ∈ denominatorIdeal f) :
    bind₁ (productPolynomial (fun j => C (coordinates a.val j)) X) q ∈ denominatorIdeal f := by
  classical
  choose p hp using (show ∀ i : CoordinateIndex n,
    ∃ p : MvPolynomial (CoordinateIndex r) ℂ, ∀ g : G,
      eval (coordinates g.val) p = eval (coordinates g.val) q * coordinates (f g).val i from hq)
  intro i
  refine ⟨productPolynomial (fun j => C (coordinates (f a)⁻¹.val j))
    (fun j => bind₁ (productPolynomial (fun k => C (coordinates a.val k)) X) (p j)) i,
    fun g => ?_⟩
  rw [eval_left_translate]
  have he (j : CoordinateIndex n) :
      eval (coordinates g.val) (bind₁ (productPolynomial (fun k => C (coordinates a.val k)) X) (p j)) =
        eval (coordinates (a * g).val) q * coordinates (f (a * g)).val j := by
    rw [eval_left_translate]
    exact hp j (a * g)
  rw [eval_scaled_left_product _ _ _ _ _ he]
  have hm : ((f a)⁻¹ : H).val * (f (a * g)).val = (f g).val := by
    change (((f a)⁻¹ * f (a * g) : H) : ComplexGL n) = (f g).val
    simp
  rw [hm]
  rfl

private theorem algebraic_of_rational_coordinates {r n : ℕ} {G : Subgroup (ComplexGL r)}
    {H : Subgroup (ComplexGL n)} (f : G →* H)
    (hG : IsPolynomialZeroLocus (Set.range fun g : G => coordinates g.val))
    (q : MvPolynomial (CoordinateIndex r) ℂ) (g₀ : G)
    (hq₀ : eval (coordinates g₀.val) q ≠ 0)
    (hq : ∀ i : CoordinateIndex n, ∃ p : MvPolynomial (CoordinateIndex r) ℂ,
      ∀ g : G, eval (coordinates g.val) p = eval (coordinates g.val) q * coordinates (f g).val i) :
    IsAlgebraic f := by
  let D := denominatorIdeal f
  have hD : D = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hDM⟩ := Ideal.exists_le_maximal D h
    obtain ⟨z, hz⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
    have hzero (p : MvPolynomial (CoordinateIndex r) ℂ) (hp : p ∈ D) : eval z p = 0 :=
      (mem_vanishingIdeal_singleton_iff _ _).mp (hz ▸ hDM hp)
    obtain ⟨S, hS⟩ := hG
    have hzmem : z ∈ Set.range (fun g : G => coordinates g.val) := by
      rw [hS]
      intro p hp
      apply hzero
      intro i
      refine ⟨0, fun g => ?_⟩
      have hg : coordinates g.val ∈ Set.range (fun g : G => coordinates g.val) := ⟨g, rfl⟩
      rw [hS] at hg
      simp [hg p hp]
    obtain ⟨g, rfl⟩ := hzmem
    have hw := hzero _ (denominatorIdeal_translate f (g₀ * g⁻¹) hq)
    rw [eval_left_translate] at hw
    exact hq₀ (by simpa only [← Subgroup.coe_mul, inv_mul_cancel_right] using hw)
  have hone : (1 : MvPolynomial (CoordinateIndex r) ℂ) ∈ denominatorIdeal f := by
    change 1 ∈ D
    rw [hD]
    trivial
  intro i
  obtain ⟨p, hp⟩ := hone i
  exact ⟨p, fun g => by simpa using hp g⟩

open OMA.S_mo_288517


private noncomputable def complexExpUnits : Multiplicative ℂ →* ℂˣ where
  toFun z := Units.mk0 (Complex.exp z.toAdd) (Complex.exp_ne_zero _)
  map_one' := by ext; exact Complex.exp_zero
  map_mul' z w := by ext; exact Complex.exp_add _ _

private theorem entire_character (F : ℂ → ℂ)
    (hone : F 0 = 1) (hmul : ∀ x y, F (x + y) = F x * F y)
    (hF : DifferentiableAt ℂ F 0) :
    ∀ z, F z = Complex.exp (deriv F 0 * z) := by
  have hderiv (z : ℂ) : HasDerivAt F (F z * deriv F 0) z := by
    have hz : -z + z = (0 : ℂ) := neg_add_cancel z
    have hlocal : HasDerivAt (fun x => F z * F x) (F z * deriv F 0) (-z + z) :=
      hz.symm ▸ hF.hasDerivAt.const_mul (F z)
    have h := hlocal.comp_const_add (-z) z
    have he : (fun x : ℂ => F z * F (-z + x)) = F := by
      funext x
      rw [← hmul]
      congr 1
      abel
    rw [he] at h
    exact h
  let E (z : ℂ) := F z * Complex.exp (-(deriv F 0) * z)
  have hE (z : ℂ) : HasDerivAt E 0 z := by
    have h := (hderiv z).mul
      ((Complex.hasDerivAt_exp (-(deriv F 0) * z)).comp z
        ((hasDerivAt_id z).const_mul (-(deriv F 0))))
    change HasDerivAt E _ z at h
    convert h using 1
    simp only [Function.comp_apply, mul_one]
    ring
  intro z
  have he := is_const_of_deriv_eq_zero (fun x => (hE x).differentiableAt)
    (fun x => (hE x).deriv) z 0
  have hv : F z * Complex.exp (-(deriv F 0) * z) = 1 := by
    simpa [E, hone] using he
  have hv' := congrArg (fun w => w * Complex.exp (deriv F 0 * z)) hv
  simpa [mul_assoc, ← Complex.exp_add, neg_mul] using hv'

private theorem scalar_character (f : ℂˣ →* ℂˣ)
    (hf : DifferentiableAt ℂ (fun z : ℂ => ((f (complexExpUnits (Multiplicative.ofAdd z))) : ℂ)) 0) :
    ∃ m : ℤ, ∀ z : ℂˣ, ((f z) : ℂ) = (z : ℂ) ^ m := by
  let F (z : ℂ) := ((f (complexExpUnits (Multiplicative.ofAdd z))) : ℂ)
  have hone : F 0 = 1 := by
    change ((f (complexExpUnits 1) : ℂˣ) : ℂ) = 1
    simp
  have hmul (x y : ℂ) : F (x + y) = F x * F y := by
    change ((f (complexExpUnits (Multiplicative.ofAdd x * Multiplicative.ofAdd y)) : ℂˣ) : ℂ) = _
    simp [F]
  have h := entire_character F hone hmul hf
  let period : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hperiod : ∀ z, Complex.exp z = 1 → complexExpUnits (Multiplicative.ofAdd z) = 1 := by
    intro z hz
    apply Units.ext
    exact hz
  have hz : Complex.exp (deriv F 0 * period) = 1 := by
    rw [← h]
    change ((f (complexExpUnits (Multiplicative.ofAdd period)) : ℂˣ) : ℂ) = 1
    rw [hperiod _ Complex.exp_two_pi_mul_I, map_one]
    rfl
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hz
  have hm' : deriv F 0 = (m : ℂ) := by
    apply mul_right_cancel₀ (show period ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero)
    exact hm
  refine ⟨m, fun z => ?_⟩
  have hlog : complexExpUnits (Multiplicative.ofAdd (Complex.log z)) = z := by
    apply Units.ext
    exact Complex.exp_log z.ne_zero
  simpa [F, hlog, hm', Complex.exp_int_mul, Complex.exp_log z.ne_zero]
    using h (Complex.log z)

open Filter Topology MvPolynomial

private def IsTorsionUnit (u : ℂˣ) : Prop :=
  ∃ m : ℕ, m ≠ 0 ∧ u ^ m = 1

private theorem complexExpUnits_surjective : Function.Surjective complexExpUnits := by
  intro u
  exact ⟨Multiplicative.ofAdd (Complex.log u), Units.ext (Complex.exp_log u.ne_zero)⟩

private theorem eq_zero_of_eq_zero_on_torsion (F : ℂ → ℂ)
    (hF : Differentiable ℂ F)
    (hz : ∀ z, IsTorsionUnit (complexExpUnits (Multiplicative.ofAdd z)) → F z = 0) :
    ∀ z, F z = 0 := by
  let ω : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hω : ω ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  let s (m : ℕ) : ℂ := ω / (m + 1)
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa [s, Function.comp_def] using (tendsto_const_div_atTop_nhds_zero_nat ω).comp
      (tendsto_add_atTop_nat 1)
  have hmember (m : ℕ) : s m ∈ {z | F z = 0} \ ({0} : Set ℂ) := by
    have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    refine ⟨hz _ ⟨m + 1, Nat.succ_ne_zero _, ?_⟩, div_ne_zero hω hm⟩
    apply Units.ext
    change Complex.exp (s m) ^ (m + 1) = 1
    rw [← Complex.exp_nat_mul]
    have he : ((m + 1 : ℕ) : ℂ) * s m = ω := by
      push_cast
      dsimp [s]
      field_simp
    rw [he]
    exact Complex.exp_two_pi_mul_I
  have hcl := mem_closure_of_tendsto hs (Eventually.of_forall hmember)
  have hresult := AnalyticOnNhd.eqOn_zero_of_preconnected_of_mem_closure
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hF) isPreconnected_univ (Set.mem_univ (0 : ℂ)) hcl
  exact fun z => hresult (Set.mem_univ z)

private noncomputable def torusAction {n : ℕ} (ρ : ℂˣ →* ComplexGL n) :
    ℂˣ →* Module.End ℂ (Fin n → ℂ) :=
  Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp ((Units.coeHom _).comp ρ)

private theorem torusAction_apply {n : ℕ} (ρ : ℂˣ →* ComplexGL n)
    (u : ℂˣ) (v : Fin n → ℂ) (i : Fin n) :
    torusAction ρ u v i = ∑ j, (ρ u).val i j * v j := by
  change Matrix.toLinAlgEquiv' (ρ u).val v i = _
  rw [Matrix.toLinAlgEquiv'_apply]
  rfl

private theorem torusAction_isSemisimple {n : ℕ} (ρ : ℂˣ →* ComplexGL n)
    (u : ℂˣ) (hu : IsTorsionUnit u) : (torusAction ρ u).IsSemisimple := by
  obtain ⟨m, hm, he⟩ := hu
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : ℂ) (by exact_mod_cast hm) one_ne_zero).squarefree
  simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one,
    ← map_pow (torusAction ρ), he, sub_self]

private theorem torus_joint_eigenspaces {n : ℕ} (ρ : ℂˣ →* ComplexGL n) :
    (⨆ χ : {u // IsTorsionUnit u} → ℂ, ⨅ u, (torusAction ρ u.val).eigenspace (χ u)) = ⊤ := by
  have hcomm : Pairwise fun (u v : {u // IsTorsionUnit u}) =>
      Commute (torusAction ρ u.val) (torusAction ρ v.val) := by
    intro u v _
    exact (Commute.all u.val v.val).map (torusAction ρ)
  have h := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (fun (u : {u // IsTorsionUnit u}) => torusAction ρ u.val) hcomm
    (fun u => Module.End.iSup_maxGenEigenspace_eq_top _)
  have he (u : {u // IsTorsionUnit u}) (c : ℂ) :=
    (torusAction_isSemisimple ρ u.val u.property).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace c
  simpa only [he] using h

private theorem torusAction_differentiable {n : ℕ} (ρ : ℂˣ →* ComplexGL n)
    (hρ : ∀ i j, Differentiable ℂ (fun z => (ρ (complexExpUnits (Multiplicative.ofAdd z))).val i j))
    (v : Fin n → ℂ) (i : Fin n) :
    Differentiable ℂ (fun z => torusAction ρ (complexExpUnits (Multiplicative.ofAdd z)) v i) := by
  simp only [torusAction_apply]
  exact Differentiable.fun_sum (fun j _ => (hρ i j).mul_const _)

private theorem torus_joint_eigencharacter {n : ℕ} (ρ : ℂˣ →* ComplexGL n)
    (hρ : ∀ i j, Differentiable ℂ (fun z => (ρ (complexExpUnits (Multiplicative.ofAdd z))).val i j))
    (χ : {u // IsTorsionUnit u} → ℂ)
    (v : Fin n → ℂ) (hv : v ≠ 0)
    (hχ : v ∈ ⨅ u, (torusAction ρ u.val).eigenspace (χ u)) :
    ∃ m : ℤ, ∀ u : ℂˣ, torusAction ρ u v = ((u : ℂ) ^ m) • v := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let c (u : ℂˣ) := torusAction ρ u v j / v j
  have hc (u : ℂˣ) : torusAction ρ u v = c u • v := by
    funext i
    obtain ⟨z, rfl⟩ := complexExpUnits_surjective u
    change torusAction ρ (complexExpUnits (Multiplicative.ofAdd z.toAdd)) v i =
      c (complexExpUnits (Multiplicative.ofAdd z.toAdd)) * v i
    apply sub_eq_zero.mp
    let F (z : ℂ) := torusAction ρ (complexExpUnits (Multiplicative.ofAdd z)) v i -
      c (complexExpUnits (Multiplicative.ofAdd z)) * v i
    have hF : Differentiable ℂ F := (torusAction_differentiable ρ hρ v i).sub
      (((torusAction_differentiable ρ hρ v j).div_const _).mul_const _)
    refine eq_zero_of_eq_zero_on_torsion F hF (fun w hw => ?_) z.toAdd
    let a : {u // IsTorsionUnit u} := ⟨complexExpUnits (Multiplicative.ofAdd w), hw⟩
    have he : torusAction ρ a.val v = χ a • v :=
      Module.End.mem_eigenspace_iff.mp (((Submodule.mem_iInf _).mp hχ) a)
    have hi : torusAction ρ a.val v i = χ a * v i := congrFun he i
    have hj' : torusAction ρ a.val v j = χ a * v j := congrFun he j
    change torusAction ρ a.val v i - (torusAction ρ a.val v j / v j) * v i = 0
    rw [hi, hj', mul_div_cancel_right₀ _ hj, sub_self]
  have hc1 : c 1 = 1 := by simp [c, hj]
  have hcm (a b : ℂˣ) : c (a * b) = c a * c b := by
    have h := hc (a * b)
    rw [map_mul, Module.End.mul_apply, hc b, map_smul, hc a, smul_smul] at h
    apply mul_right_cancel₀ hj
    simpa only [Pi.smul_apply, smul_eq_mul, mul_comm (c b) (c a)] using (congrFun h j).symm
  have hcn (a : ℂˣ) : c a ≠ 0 := by
    intro h
    have he := hcm a a⁻¹
    rw [mul_inv_cancel, hc1, h, zero_mul] at he
    exact one_ne_zero he
  let φ : ℂˣ →* ℂˣ :=
    { toFun := fun a => Units.mk0 (c a) (hcn a)
      map_one' := Units.ext hc1
      map_mul' := fun a b => Units.ext (hcm a b) }
  obtain ⟨m, hm⟩ := scalar_character φ
    ((torusAction_differentiable ρ hρ v j).div_const _).differentiableAt
  exact ⟨m, fun u => (hc u).trans (congrArg (fun t : ℂ => t • v) (hm u))⟩

private def torusCoordinates (u : ℂˣ) (b : Bool) : ℂ := if b then ↑u⁻¹ else ↑u

private theorem torus_laurent_power (m : ℤ) :
    ∃ p : MvPolynomial Bool ℂ, ∀ u : ℂˣ, eval (torusCoordinates u) p = (u : ℂ) ^ m := by
  cases m with
  | ofNat m => exact ⟨X false ^ m, fun u => by simp [torusCoordinates]⟩
  | negSucc m => exact ⟨X true ^ (m + 1), fun u => by simp [torusCoordinates, zpow_negSucc, inv_pow]⟩

private theorem algebraic_torus_representation {n : ℕ} (ρ : ℂˣ →* ComplexGL n)
    (hρ : ∀ i j, Differentiable ℂ (fun z => (ρ (complexExpUnits (Multiplicative.ofAdd z))).val i j)) :
    ∀ i : CoordinateIndex n, ∃ p : MvPolynomial Bool ℂ,
      ∀ u : ℂˣ, eval (torusCoordinates u) p = coordinates (ρ u) i := by
  let P : Submodule ℂ (Fin n → ℂ) :=
    { carrier := {v | ∀ i, ∃ p : MvPolynomial Bool ℂ,
        ∀ u : ℂˣ, eval (torusCoordinates u) p = torusAction ρ u v i}
      zero_mem' := fun i => ⟨0, fun u => by simp⟩
      add_mem' := by
        intro v w hv hw i
        obtain ⟨p, hp⟩ := hv i
        obtain ⟨q, hq⟩ := hw i
        exact ⟨p + q, fun u => by simp [hp, hq]⟩
      smul_mem' := by
        intro c v hv i
        obtain ⟨p, hp⟩ := hv i
        exact ⟨C c * p, fun u => by simp [hp]⟩ }
  have hle : (⨆ χ : {u // IsTorsionUnit u} → ℂ,
      ⨅ u, (torusAction ρ u.val).eigenspace (χ u)) ≤ P := by
    apply iSup_le
    intro χ v hv
    by_cases h : v = 0
    · rw [h]
      exact P.zero_mem
    obtain ⟨m, hm⟩ := torus_joint_eigencharacter ρ hρ χ v h hv
    obtain ⟨p, hp⟩ := torus_laurent_power m
    intro i
    exact ⟨p * C (v i), fun u => by simp [hp, hm]⟩
  rw [torus_joint_eigenspaces] at hle
  have hm (i j : Fin n) : ∃ p : MvPolynomial Bool ℂ, ∀ u : ℂˣ,
      eval (torusCoordinates u) p = (ρ u).val i j := by
    let v : Fin n → ℂ := Pi.single j 1
    have hv : v ∈ P := hle Submodule.mem_top
    obtain ⟨p, hp⟩ := hv i
    refine ⟨p, fun u => ?_⟩
    simpa [torusAction_apply, v, Pi.single_apply, mul_ite] using hp u
  rintro (⟨i, j⟩ | ⟨i, j⟩)
  · exact hm i j
  · obtain ⟨p, hp⟩ := hm i j
    refine ⟨rename Bool.not p, fun u => ?_⟩
    rw [eval_rename]
    have hv : torusCoordinates u ∘ Bool.not = torusCoordinates u⁻¹ := by
      funext b
      cases b <;> simp [torusCoordinates]
    rw [hv, hp, map_inv]
    rfl

private theorem differentiable_coordinates_comp {r n : ℕ}
    {G : Subgroup (ComplexGL r)} {H : Subgroup (ComplexGL n)}
    {f : G → H} (hf : IsHolomorphic f) (g : ℂ → G)
    (hg : Differentiable ℂ (fun z => coordinates (g z).val)) :
    Differentiable ℂ (fun z => coordinates (f (g z)).val) := by
  intro z
  obtain ⟨U, hU, hz, F, hF, hFeq⟩ := hf (g z)
  have hF' := (hF _ hz).differentiableAt (hU.mem_nhds hz)
  have he : (fun w => coordinates (f (g w)).val) =ᶠ[𝓝 z]
      (fun w => F (coordinates (g w).val)) := by
    have hnear : ∀ᶠ w in 𝓝 z, coordinates (g w).val ∈ U :=
      (hg z).continuousAt (hU.mem_nhds hz)
    filter_upwards [hnear] with w hw
    exact (hFeq (g w) hw).symm
  exact (hF'.comp z (hg z)).congr_of_eventuallyEq he

private def torusGL1 : ℂˣ ≃* ComplexGL 1 :=
  Units.mapEquiv (Matrix.uniqueRingEquiv (m := Fin 1) (A := ℂ)).toMulEquiv.symm

private theorem torusGL1_coordinates (u : ℂˣ) (i : CoordinateIndex 1) :
    coordinates (torusGL1 u) i = torusCoordinates u i.isRight := by
  rcases i with ⟨a, b⟩ | ⟨a, b⟩
  · rfl
  · change (torusGL1 u)⁻¹ a b = ↑u⁻¹
    rw [← map_inv]
    rfl

private theorem algebraic_GL1_source {n : ℕ} {H : Subgroup (ComplexGL n)}
    (f : (⊤ : Subgroup (ComplexGL 1)) →* H) (hf : IsHolomorphic f) :
    IsAlgebraic f := by
  let e : ℂˣ ≃* (⊤ : Subgroup (ComplexGL 1)) :=
    torusGL1.trans (Subgroup.topEquiv : (⊤ : Subgroup (ComplexGL 1)) ≃* ComplexGL 1).symm
  let ρ := H.subtype.comp (f.comp e.toMonoidHom)
  let g (z : ℂ) := e (complexExpUnits (Multiplicative.ofAdd z))
  have hg : Differentiable ℂ (fun z => coordinates (g z).val) := by
    apply differentiable_pi.mpr
    intro i
    change Differentiable ℂ (fun z => coordinates (torusGL1
      (complexExpUnits (Multiplicative.ofAdd z))) i)
    rw [show (fun z => coordinates (torusGL1 (complexExpUnits (Multiplicative.ofAdd z))) i) =
      (fun z => torusCoordinates (complexExpUnits (Multiplicative.ofAdd z)) i.isRight) from
      funext (fun z => torusGL1_coordinates _ _)]
    cases hi : i.isRight
    · exact Complex.differentiable_exp
    · exact Complex.differentiable_exp.inv (fun z => Complex.exp_ne_zero z)
  have hρ (i j : Fin n) : Differentiable ℂ (fun z =>
      (ρ (complexExpUnits (Multiplicative.ofAdd z))).val i j) :=
    differentiable_pi.mp (differentiable_coordinates_comp hf g hg) (Sum.inl (i, j))
  intro i
  obtain ⟨p, hp⟩ := algebraic_torus_representation ρ hρ i
  let k (b : Bool) : CoordinateIndex 1 := if b then Sum.inr (0, 0) else Sum.inl (0, 0)
  refine ⟨rename k p, fun x => ?_⟩
  obtain ⟨u, rfl⟩ := e.surjective x
  rw [eval_rename]
  have he : coordinates (e u).val ∘ k = torusCoordinates u := by
    funext b
    change coordinates (torusGL1 u) (k b) = _
    rw [torusGL1_coordinates]
    cases b <;> rfl
  rw [he]
  exact hp u

private theorem reduce_GL1_source {r n : ℕ} {G : Subgroup (ComplexGL r)}
    {H : Subgroup (ComplexGL n)} (f : G →* H) (hf : IsHolomorphic f)
    (h : ∃ e : r = 1, cast (congrArg (fun s => Subgroup (ComplexGL s)) e) G = ⊤) :
    IsAlgebraic f := by
  obtain ⟨rfl, h⟩ := h
  change G = ⊤ at h
  subst G
  exact algebraic_GL1_source f hf

open MvPolynomial PrimeSpectrum Topology

private theorem complex_point_injective {ι : Type*} :
    Function.Injective (pointToPoint (k := ℂ) (K := ℂ) (σ := ι)) := by
  intro x y h
  funext i
  have hx : X i - C (x i) ∈ (pointToPoint (k := ℂ) x).asIdeal := by
    change X i - C (x i) ∈ vanishingIdeal ℂ {x}
    rw [mem_vanishingIdeal_singleton_iff]
    simp
  rw [h] at hx
  change X i - C (x i) ∈ vanishingIdeal ℂ {y} at hx
  rw [mem_vanishingIdeal_singleton_iff] at hx
  simpa using (sub_eq_zero.mp (show y i - x i = 0 by simpa using hx)).symm

private theorem comap_complex_point {ι ι' : Type*}
    (q : ι' → MvPolynomial ι ℂ) (x : ι → ℂ) :
    comap (bind₁ q).toRingHom (pointToPoint (k := ℂ) x) =
      pointToPoint (k := ℂ) (fun i => eval x (q i)) := by
  apply PrimeSpectrum.ext
  ext p
  change bind₁ q p ∈ vanishingIdeal ℂ {x} ↔
    p ∈ vanishingIdeal ℂ {fun i => eval x (q i)}
  rw [mem_vanishingIdeal_singleton_iff, mem_vanishingIdeal_singleton_iff]
  rw [aeval_bind₁]
  rfl

private theorem complex_point_closed_locus {ι : Type*}
    (I : Ideal (MvPolynomial ι ℂ)) (x : ι → ℂ) :
    pointToPoint (k := ℂ) x ∈ PrimeSpectrum.zeroLocus (I : Set (MvPolynomial ι ℂ)) ↔
      x ∈ MvPolynomial.zeroLocus ℂ I := by
  change I ≤ vanishingIdeal ℂ {x} ↔ _
  simp only [SetLike.le_def, mem_vanishingIdeal_singleton_iff, mem_zeroLocus_iff]

private theorem complex_point_preimage_image {ι ι' : Type*} [Finite ι]
    (q : ι' → MvPolynomial ι ℂ) (I : Ideal (MvPolynomial ι ℂ)) :
    pointToPoint (k := ℂ) ⁻¹'
        (comap (bind₁ q).toRingHom '' PrimeSpectrum.zeroLocus (I : Set (MvPolynomial ι ℂ))) =
      (fun x : ι → ℂ => fun i => eval x (q i)) '' MvPolynomial.zeroLocus ℂ I := by
  ext y
  constructor
  · rintro ⟨P, hP, hPy⟩
    obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P.asIdeal P.isPrime.ne_top
    obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
    let Q : PrimeSpectrum (MvPolynomial ι ℂ) := ⟨M, hM.isPrime⟩
    have hQ : Q = pointToPoint (k := ℂ) x := PrimeSpectrum.ext hx
    have hle : (pointToPoint (k := ℂ) y).asIdeal ≤ (comap (bind₁ q).toRingHom Q).asIdeal := by
      rw [← hPy]
      exact Ideal.comap_mono hPM
    have he : comap (bind₁ q).toRingHom Q = pointToPoint (k := ℂ) y := by
      apply PrimeSpectrum.ext
      apply ((inferInstance : (vanishingIdeal ℂ {y}).IsMaximal).eq_of_le
        (comap (bind₁ q).toRingHom Q).isPrime.ne_top hle).symm
    rw [hQ, comap_complex_point] at he
    have hQmem : Q ∈ PrimeSpectrum.zeroLocus (I : Set (MvPolynomial ι ℂ)) :=
      fun _ hp => hPM (hP hp)
    rw [hQ, complex_point_closed_locus] at hQmem
    exact ⟨x, hQmem, complex_point_injective he⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨pointToPoint (k := ℂ) x, (complex_point_closed_locus I x).mpr hx, comap_complex_point _ _⟩

private theorem constructible_complex_image {ι ι' : Type*} [Finite ι] [Finite ι']
    (q : ι' → MvPolynomial ι ℂ) (I : Ideal (MvPolynomial ι ℂ)) :
    ∃ S : Set (PrimeSpectrum (MvPolynomial ι' ℂ)), IsConstructible S ∧
      pointToPoint (k := ℂ) ⁻¹' S =
        (fun x : ι → ℂ => fun i => eval x (q i)) '' MvPolynomial.zeroLocus ℂ I := by
  refine ⟨_, PrimeSpectrum.isConstructible_comap_image ?_ ?_,
    complex_point_preimage_image q I⟩
  · apply RingHom.FinitePresentation.of_finiteType.mp
    have h : ((bind₁ q).toRingHom.comp (algebraMap ℂ (MvPolynomial ι' ℂ))) =
        algebraMap ℂ (MvPolynomial ι ℂ) := (bind₁ q).comp_algebraMap
    apply RingHom.FiniteType.of_comp_finiteType
      (f := algebraMap ℂ (MvPolynomial ι' ℂ))
    rw [h, RingHom.finiteType_algebraMap]
    infer_instance
  · apply Topology.IsConstructible.of_compl
    exact (PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg
      (IsNoetherian.noetherian I)).isConstructible (isClosed_zeroLocus _).isOpen_compl

private theorem complex_point_basic_constructible {ι : Type*}
    (B : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial ι ℂ)) (x : ι → ℂ) :
    pointToPoint (k := ℂ) x ∈ B.toSet ↔
      (∀ i, eval x (B.g i) = 0) ∧ eval x B.f ≠ 0 := by
  rw [PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff,
    PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
    Set.range_subset_iff]
  change (∀ i, B.g i ∈ vanishingIdeal ℂ {x}) ∧ B.f ∉ vanishingIdeal ℂ {x} ↔ _
  simp only [mem_vanishingIdeal_singleton_iff]
  rfl

private theorem prime_vanishing_ideal_finite_cover {ι α : Type*}
    (S : Set (ι → ℂ)) (t : Finset α) (A : α → Set (ι → ℂ))
    (hs : S ⊆ ⋃ a ∈ t, A a) (hprime : (vanishingIdeal ℂ S).IsPrime) :
    ∃ a ∈ t, vanishingIdeal ℂ (A a) ≤ vanishingIdeal ℂ S := by
  classical
  by_contra! h
  have h' : ∀ a : t, ∃ p : MvPolynomial ι ℂ,
      p ∈ vanishingIdeal ℂ (A a.val) ∧ p ∉ vanishingIdeal ℂ S := by
    intro a
    have ha := h a.val a.property
    simp only [SetLike.le_def, not_forall] at ha
    obtain ⟨p, hp⟩ := ha
    obtain ⟨hm, hn⟩ := hp
    exact ⟨p, hm, hn⟩
  choose p hp using h'
  have hvan : (∏ a, p a) ∈ vanishingIdeal ℂ S := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (hs hx)
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨a, ha⟩ : t)) ((hp ⟨a, ha⟩).1 x hxa)
  let I := vanishingIdeal ℂ S
  letI : I.IsPrime := hprime
  have hnonzero : ∀ a, Ideal.Quotient.mk I (p a) ≠ 0 :=
    fun a => fun he => (hp a).2 (Ideal.Quotient.eq_zero_iff_mem.mp he)
  have hz : ∏ a, Ideal.Quotient.mk I (p a) = 0 := by
    rw [← map_prod]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hvan
  exact (Finset.prod_ne_zero_iff.mpr (fun a _ => hnonzero a)) hz

private theorem dense_constructible_contains_principal_open {ι : Type*}
    (S : Set (ι → ℂ))
    (hprime : (vanishingIdeal ℂ S).IsPrime)
    {T : Set (PrimeSpectrum (MvPolynomial ι ℂ))}
    (hT : IsConstructible T) (hS : pointToPoint (k := ℂ) ⁻¹' T = S) :
    ∃ p : MvPolynomial ι ℂ, p ∉ vanishingIdeal ℂ S ∧
      ∀ x ∈ MvPolynomial.zeroLocus ℂ (vanishingIdeal ℂ S), eval x p ≠ 0 → x ∈ S := by
  obtain ⟨data, rfl⟩ := exists_constructibleSetData_iff.mpr hT
  let A (b : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial ι ℂ)) : Set (ι → ℂ) :=
    pointToPoint (k := ℂ) ⁻¹' b.toSet
  have hcover : S ⊆ ⋃ b ∈ data, A b := by
    intro x hx
    rw [← hS] at hx
    change pointToPoint (k := ℂ) x ∈ ⋃ b ∈ data, b.toSet at hx
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨b, hb, hxb⟩
  obtain ⟨b, hb, hle⟩ := prime_vanishing_ideal_finite_cover S data A hcover hprime
  have hsub : A b ⊆ S := by
    intro x hx
    rw [← hS]
    exact Set.mem_iUnion₂.mpr ⟨b, hb, hx⟩
  have hnonempty : (A b).Nonempty := by
    by_contra! he
    rw [he, MvPolynomial.vanishingIdeal_empty, top_le_iff] at hle
    exact hprime.ne_top hle
  refine ⟨b.f, ?_, fun x hx hn => hsub ((complex_point_basic_constructible b x).mpr ⟨?_, hn⟩)⟩
  · obtain ⟨x, hx⟩ := hnonempty
    intro hf
    exact ((complex_point_basic_constructible b x).mp hx).2 (hf x (hsub hx))
  · intro i
    exact hx _ (hle (show b.g i ∈ vanishingIdeal ℂ (A b) from
      fun y hy => ((complex_point_basic_constructible b y).mp hy).1 i))

open MvPolynomial PrimeSpectrum Topology

private theorem subgroup_eq_algebraicHull_of_dense_constructible {n : ℕ}
    (G : Subgroup (ComplexGL n))
    (hprime : (MvPolynomial.vanishingIdeal ℂ (Set.range fun g : G => coordinates g.val)).IsPrime)
    {T : Set (PrimeSpectrum (MvPolynomial (CoordinateIndex n) ℂ))}
    (hT : IsConstructible T)
    (S : Set (CoordinateSpace n)) (hTpoints : pointToPoint (k := ℂ) ⁻¹' T = S)
    (hS : S ⊆ Set.range fun g : G => coordinates g.val)
    (hdense : MvPolynomial.vanishingIdeal ℂ S =
      MvPolynomial.vanishingIdeal ℂ (Set.range fun g : G => coordinates g.val)) :
    G = algebraicHull G := by
  let I := MvPolynomial.vanishingIdeal ℂ (Set.range fun g : G => coordinates g.val)
  have hvan (p : MvPolynomial (CoordinateIndex n) ℂ) :
      p ∈ I ↔ ∀ g : G, eval (coordinates g.val) p = 0 := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    exact Set.forall_mem_range
  have hSp : (MvPolynomial.vanishingIdeal ℂ S).IsPrime := hdense.symm ▸ hprime
  obtain ⟨p, hp, hopen⟩ := dense_constructible_contains_principal_open S hSp hT hTpoints
  rw [hdense] at hp hopen
  have hclosed (a : ComplexGL n) (ha : a ∈ algebraicHull G) :
      coordinates a ∈ MvPolynomial.zeroLocus ℂ I :=
    fun q hq => ha q ((hvan q).mp hq)
  have hmem (a : ComplexGL n) (ha : a ∈ algebraicHull G) (hna : eval (coordinates a) p ≠ 0) :
      a ∈ G := by
    obtain ⟨g, hg⟩ := hS (hopen _ (hclosed a ha) hna)
    exact coordinates_injective hg ▸ g.property
  apply le_antisymm (le_algebraicHull G)
  intro a ha
  let q := bind₁ (productPolynomial (fun i => C (coordinates a i)) X) p
  have hq : q ∉ I := by
    intro h
    have he : ∀ b ∈ algebraicHull G, eval (coordinates (a * b)) p = 0 := by
      intro b hb
      rw [← eval_left_translate]
      exact hclosed b hb q h
    apply hp
    rw [hvan]
    intro g
    have hb := (algebraicHull G).mul_mem ((algebraicHull G).inv_mem ha)
      (le_algebraicHull G g.property)
    simpa only [mul_inv_cancel_left] using he (a⁻¹ * g.val) hb
  have hpq : p * q ∉ I := fun h => (hprime.mem_or_mem h).elim hp hq
  rw [hvan, not_forall] at hpq
  obtain ⟨g, hg⟩ := hpq
  rw [map_mul] at hg
  have hg' := mul_ne_zero_iff.mp hg
  have hx : g.val ∈ algebraicHull G := le_algebraicHull G g.property
  have hy := hmem (a * g.val) ((algebraicHull G).mul_mem ha hx)
    (by simpa only [q, eval_left_translate] using hg'.2)
  simpa only [mul_inv_cancel_right] using G.mul_mem hy (G.inv_mem g.property)


open MvPolynomial

private theorem vanishingIdeal_prime_iff {ι : Type*} (S : Set (ι → ℂ)) :
    (vanishingIdeal ℂ S).IsPrime ↔
      S.Nonempty ∧ ∀ p q : MvPolynomial ι ℂ,
        (∀ x ∈ S, eval x p * eval x q = 0) →
        (∀ x ∈ S, eval x p = 0) ∨ (∀ x ∈ S, eval x q = 0) := by
  rw [Ideal.isPrime_iff]
  constructor
  · rintro ⟨hS, h⟩
    refine ⟨?_, fun p q hpq => h (x := p) (y := q) (fun x hx => ?_)⟩
    · by_contra! he
      exact hS (he ▸ MvPolynomial.vanishingIdeal_empty)
    · change eval x (p * q) = 0
      rw [map_mul]
      exact hpq x hx
  · rintro ⟨⟨x, hx⟩, h⟩
    refine ⟨?_, fun {p q} hpq => h p q (fun y hy => ?_)⟩
    · intro he
      have h1 : (1 : MvPolynomial ι ℂ) ∈ vanishingIdeal ℂ S := he ▸ Submodule.mem_top
      exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using h1 x hx)
    · have hy' : eval y (p * q) = 0 := hpq y hy
      simpa only [map_mul] using hy'

private theorem prime_vanishingIdeal_product {ι κ : Type*}
    (S : Set (ι → ℂ)) (T : Set (κ → ℂ))
    (hS : (vanishingIdeal ℂ S).IsPrime) (hT : (vanishingIdeal ℂ T).IsPrime) :
    (vanishingIdeal ℂ {z : ι ⊕ κ → ℂ |
      z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ T}).IsPrime := by
  classical
  obtain ⟨⟨x₀, hx₀⟩, hS⟩ := (vanishingIdeal_prime_iff S).mp hS
  obtain ⟨⟨y₀, hy₀⟩, hT⟩ := (vanishingIdeal_prime_iff T).mp hT
  let P := {z : ι ⊕ κ → ℂ | z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ T}
  refine (vanishingIdeal_prime_iff P).mpr ⟨⟨Sum.elim x₀ y₀, hx₀, hy₀⟩, ?_⟩
  intro p q hpq
  by_cases hp : ∀ z ∈ P, eval z p = 0
  · exact Or.inl hp
  push_neg at hp
  obtain ⟨z₀, hz₀, hp₀⟩ := hp
  let y := z₀ ∘ Sum.inr
  have hep (z : ι ⊕ κ → ℂ) : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
    funext i
    cases i <;> rfl
  have hall (x : ι → ℂ) (hx : x ∈ S) (w : κ → ℂ) (hw : w ∈ T) : eval (Sum.elim x y) p * eval (Sum.elim x w) q = 0 := by
    let L : ι ⊕ κ → MvPolynomial κ ℂ := Sum.elim (fun i => C (x i)) X
    have he (v : κ → ℂ) (r : MvPolynomial (ι ⊕ κ) ℂ) :
        eval v (bind₁ L r) = eval (Sum.elim x v) r := by
      rw [show eval v (bind₁ L r) = eval (fun i => eval v (L i)) r from aeval_bind₁ v L r]
      apply congrArg (fun w => eval w r)
      funext i
      cases i <;> simp [L]
    rcases hT (bind₁ L p) (bind₁ L q) (fun v hv => by
      rw [he, he]
      exact hpq _ ⟨hx, hv⟩) with H | H
    · rw [(he y p).symm.trans (H y hz₀.2), zero_mul]
    · rw [(he w q).symm.trans (H w hw), mul_zero]
  right
  intro z hz
  let w := z ∘ Sum.inr
  let L (v : κ → ℂ) : ι ⊕ κ → MvPolynomial ι ℂ := Sum.elim X (fun i => C (v i))
  have he (x : ι → ℂ) (v : κ → ℂ) (r : MvPolynomial (ι ⊕ κ) ℂ) :
      eval x (bind₁ (L v) r) = eval (Sum.elim x v) r := by
    rw [show eval x (bind₁ (L v) r) = eval (fun i => eval x (L v i)) r from aeval_bind₁ x (L v) r]
    apply congrArg (fun w => eval w r)
    funext i
    cases i <;> simp [L]
  rcases hS (bind₁ (L y) p) (bind₁ (L w) q) (fun x hx => by
    rw [he, he]
    exact hall x hx w hz.2) with H | H
  · exact False.elim (hp₀ (by simpa only [he, y, hep] using H _ hz₀.1))
  · simpa only [he, w, hep] using H _ hz.1

private theorem prime_vanishingIdeal_polynomial_image {ι κ : Type*}
    (S : Set (ι → ℂ)) (hS : (vanishingIdeal ℂ S).IsPrime)
    (q : κ → MvPolynomial ι ℂ) :
    (vanishingIdeal ℂ ((fun x : ι → ℂ => fun j => eval x (q j)) '' S)).IsPrime := by
  have he :
      vanishingIdeal ℂ ((fun x : ι → ℂ => fun j => eval x (q j)) '' S) =
        Ideal.comap (bind₁ q).toRingHom (vanishingIdeal ℂ S) := by
    ext p
    change (∀ x ∈ (fun x : ι → ℂ => fun j => eval x (q j)) '' S, eval x p = 0) ↔
      ∀ x ∈ S, eval x (bind₁ q p) = 0
    rw [Set.forall_mem_image]
    simp_rw [show ∀ x : ι → ℂ, eval x (bind₁ q p) = eval (fun j => eval x (q j)) p from
      fun x => aeval_bind₁ x q p]
  rw [he]
  letI := hS
  infer_instance

private theorem product_zeroLocus {ι κ : Type*}
    (I : Ideal (MvPolynomial ι ℂ)) (J : Ideal (MvPolynomial κ ℂ)) :
    ∃ K : Ideal (MvPolynomial (ι ⊕ κ) ℂ),
      zeroLocus ℂ K = {z | z ∘ Sum.inl ∈ zeroLocus ℂ I ∧ z ∘ Sum.inr ∈ zeroLocus ℂ J} := by
  refine ⟨Ideal.span ((rename Sum.inl '' (I : Set _)) ∪ (rename Sum.inr '' (J : Set _))), ?_⟩
  rw [MvPolynomial.zeroLocus_span]
  ext z
  constructor
  · intro hz
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · exact (eval_rename _ _ _).symm.trans (hz _ (Or.inl ⟨p, hp, rfl⟩))
    · exact (eval_rename _ _ _).symm.trans (hz _ (Or.inr ⟨p, hp, rfl⟩))
  · rintro ⟨hI, hJ⟩ _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact (eval_rename _ _ _).trans (hI _ hp)
    · exact (eval_rename _ _ _).trans (hJ _ hp)


open MvPolynomial PrimeSpectrum

private theorem minimal_prime_ideal_in_range {ι α : Type*} [Finite ι] [Nonempty α]
    (I : α → Ideal (MvPolynomial ι ℂ)) (hI : ∀ m, (I m).IsPrime)
    : ∃ N, ∀ m, I m ≤ I N → I m = I N := by
  classical
  let P (m : α) : PrimeSpectrum (MvPolynomial ι ℂ) := ⟨I m, hI m⟩
  have hdim : Order.krullDim (PrimeSpectrum (MvPolynomial ι ℂ)) < ⊤ := by
    change ringKrullDim (MvPolynomial ι ℂ) < ⊤
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
    exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)
  have hfin (m : α) : Order.height (P m) < ⊤ := by
    exact WithBot.coe_lt_coe.mp (lt_of_le_of_lt (Order.height_le_krullDim (P m)) hdim)
  let ht (m : α) := (Order.height (P m)).toNat
  obtain ⟨x⟩ := ‹Nonempty α›
  have h : ∃ k, ∃ m, ht m = k := ⟨ht x, x, rfl⟩
  obtain ⟨N, hN⟩ := Nat.find_spec h
  refine ⟨N, fun m hm => ?_⟩
  by_contra hn
  have hlt : P m < P N := lt_of_le_of_ne hm (fun he => hn (congrArg PrimeSpectrum.asIdeal he))
  have hh := Order.height_strictMono hlt (hfin m)
  have hcoe (k : α) : (ht k : ℕ∞) = Order.height (P k) :=
    ENat.natCast_toNat_eq_self.mpr (hfin k).ne
  rw [← hcoe m, ← hcoe N, Nat.cast_lt] at hh
  exact (Nat.not_lt_of_ge (Nat.find_min' h ⟨m, rfl⟩)) (hN ▸ hh)


private theorem eventually_constant_prime_chain {ι : Type*} [Finite ι]
    (I : ℕ → Ideal (MvPolynomial ι ℂ)) (hI : ∀ m, (I m).IsPrime)
    (hne : Antitone I) : ∃ N, ∀ m ≥ N, I m = I N := by
  obtain ⟨N, hN⟩ := minimal_prime_ideal_in_range I hI
  exact ⟨N, fun m hm => hN m (hne hm)⟩


private structure PolynomialParametrization {n : ℕ} (S : Set (ComplexGL n)) where
  vars : Type
  finite_vars : Finite vars
  equations : Ideal (MvPolynomial vars ℂ)
  prime_equations : (MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ equations)).IsPrime
  polynomial : CoordinateIndex n → MvPolynomial vars ℂ
  image_eq : (fun x => fun j => eval x (polynomial j)) '' MvPolynomial.zeroLocus ℂ equations =
    coordinates '' S

private theorem PolynomialParametrization.prime_image {n : ℕ} {S : Set (ComplexGL n)}
    (A : PolynomialParametrization S) :
    (MvPolynomial.vanishingIdeal ℂ (coordinates '' S)).IsPrime := by
  rw [← A.image_eq]
  exact prime_vanishingIdeal_polynomial_image _ A.prime_equations A.polynomial

private theorem PolynomialParametrization.constructible_image {n : ℕ} {S : Set (ComplexGL n)}
    (A : PolynomialParametrization S) :
    ∃ T : Set (PrimeSpectrum (MvPolynomial (CoordinateIndex n) ℂ)),
      IsConstructible T ∧ pointToPoint (k := ℂ) ⁻¹' T = coordinates '' S := by
  letI := A.finite_vars
  rw [← A.image_eq]
  exact constructible_complex_image A.polynomial A.equations

private noncomputable def PolynomialParametrization.of_zeroLocus {n : ℕ}
    (S : Set (ComplexGL n)) (hS : IsPolynomialZeroLocus (coordinates '' S))
    (hprime : (MvPolynomial.vanishingIdeal ℂ (coordinates '' S)).IsPrime) :
    PolynomialParametrization S := by
  classical
  let E := hS.choose
  have hE := hS.choose_spec
  have hEq : MvPolynomial.zeroLocus ℂ (Ideal.span E) = coordinates '' S :=
    (MvPolynomial.zeroLocus_span E).trans hE.symm
  refine ⟨CoordinateIndex n, inferInstance, Ideal.span E, hEq.symm ▸ hprime, X, ?_⟩
  simpa only [eval_X, Set.image_id'] using hEq

private noncomputable def PolynomialParametrization.one (n : ℕ) :
    PolynomialParametrization ({1} : Set (ComplexGL n)) := by
  classical
  have h : IsPolynomialZeroLocus (coordinates '' ({1} : Set (ComplexGL n))) := by
    refine ⟨Set.range (fun i => X i - C (coordinates (1 : ComplexGL n) i)), ?_⟩
    ext z
    simp only [Set.image_singleton, Set.mem_singleton_iff, Set.mem_setOf_eq, Set.forall_mem_range,
      map_sub, eval_X, eval_C, sub_eq_zero]
    exact funext_iff
  exact PolynomialParametrization.of_zeroLocus _ h (by simpa only [Set.image_singleton] using
    (inferInstance : (MvPolynomial.vanishingIdeal ℂ {coordinates (1 : ComplexGL n)}).IsPrime))

private noncomputable def PolynomialParametrization.binary {n : ℕ} {S T : Set (ComplexGL n)}
    (A : PolynomialParametrization S) (B : PolynomialParametrization T)
    (op : ComplexGL n → ComplexGL n → ComplexGL n)
    (q : CoordinateIndex n → MvPolynomial (A.vars ⊕ B.vars) ℂ)
    (hq : ∀ z a b,
      (∀ i, eval (z ∘ Sum.inl) (A.polynomial i) = coordinates a i) →
      (∀ i, eval (z ∘ Sum.inr) (B.polynomial i) = coordinates b i) →
      (∀ i, eval z (q i) = coordinates (op a b) i)) :
    PolynomialParametrization (Set.image2 op S T) := by
  classical
  letI := A.finite_vars
  letI := B.finite_vars
  let K := (product_zeroLocus A.equations B.equations).choose
  have hK := (product_zeroLocus A.equations B.equations).choose_spec
  refine ⟨A.vars ⊕ B.vars, inferInstance, K, ?_, q, ?_⟩
  · change (MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ K)).IsPrime
    rw [hK]
    exact prime_vanishingIdeal_product _ _ A.prime_equations B.prime_equations
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hK] at hz
      have hA : (fun i => eval (z ∘ Sum.inl) (A.polynomial i)) ∈ coordinates '' S := by
        rw [← A.image_eq]
        exact ⟨_, hz.1, rfl⟩
      have hB : (fun i => eval (z ∘ Sum.inr) (B.polynomial i)) ∈ coordinates '' T := by
        rw [← B.image_eq]
        exact ⟨_, hz.2, rfl⟩
      obtain ⟨a, ha, heA⟩ := hA
      obtain ⟨b, hb, heB⟩ := hB
      refine ⟨op a b, Set.mem_image2_of_mem ha hb, ?_⟩
      funext i
      have heAi (j : CoordinateIndex n) :
          eval (z ∘ Sum.inl) (A.polynomial j) = coordinates a j := (congrFun heA j).symm
      have heBi (j : CoordinateIndex n) :
          eval (z ∘ Sum.inr) (B.polynomial j) = coordinates b j := (congrFun heB j).symm
      exact (hq z a b heAi heBi i).symm
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      have hA : coordinates a ∈ coordinates '' S := ⟨a, ha, rfl⟩
      have hB : coordinates b ∈ coordinates '' T := ⟨b, hb, rfl⟩
      rw [← A.image_eq] at hA
      rw [← B.image_eq] at hB
      obtain ⟨x, hx, hxa⟩ := hA
      obtain ⟨y, hy, hyb⟩ := hB
      refine ⟨Sum.elim x y, ?_, ?_⟩
      · rw [hK]
        exact ⟨hx, hy⟩
      · funext i
        have heAi (j : CoordinateIndex n) :
            eval ((Sum.elim x y) ∘ Sum.inl) (A.polynomial j) = coordinates a j := congrFun hxa j
        have heBi (j : CoordinateIndex n) :
            eval ((Sum.elim x y) ∘ Sum.inr) (B.polynomial j) = coordinates b j := congrFun hyb j
        exact hq (Sum.elim x y) a b heAi heBi i

open scoped Pointwise commutatorElement

private noncomputable def PolynomialParametrization.mul {n : ℕ} {S T : Set (ComplexGL n)}
    (A : PolynomialParametrization S) (B : PolynomialParametrization T) :
    PolynomialParametrization (S * T) := by
  apply A.binary B (· * ·)
    (productPolynomial (fun i => rename Sum.inl (A.polynomial i))
      (fun i => rename Sum.inr (B.polynomial i)))
  intro z a b ha hb
  exact eval_productPolynomial _ _ _ a b (fun i => (eval_rename _ _ _).trans (ha i))
    (fun i => (eval_rename _ _ _).trans (hb i))

private noncomputable def PolynomialParametrization.commutators {n : ℕ}
    {S : Set (ComplexGL n)} (A : PolynomialParametrization S) :
    PolynomialParametrization (Set.image2 (fun a b => ⁅a, b⁆) S S) := by
  let p (i : CoordinateIndex n) := rename (Sum.inl : A.vars → A.vars ⊕ A.vars)
    (A.polynomial i)
  let q (i : CoordinateIndex n) := rename (Sum.inr : A.vars → A.vars ⊕ A.vars)
    (A.polynomial i)
  refine A.binary A (fun a b => ⁅a, b⁆)
    (productPolynomial (productPolynomial (productPolynomial p q) (p ∘ invCoordinate))
      (q ∘ invCoordinate)) ?_
  intro z a b ha hb
  have hp : ∀ i, eval z (p i) = coordinates a i := fun i => (eval_rename _ _ _).trans (ha i)
  have hq : ∀ i, eval z (q i) = coordinates b i := fun i => (eval_rename _ _ _).trans (hb i)
  have hpa : ∀ i, eval z ((p ∘ invCoordinate) i) = coordinates a⁻¹ i :=
    fun i => (hp _).trans (coordinates_inv a i).symm
  have hqb : ∀ i, eval z ((q ∘ invCoordinate) i) = coordinates b⁻¹ i :=
    fun i => (hq _).trans (coordinates_inv b i).symm
  exact eval_productPolynomial _ _ _ _ _
    (eval_productPolynomial _ _ _ _ _ (eval_productPolynomial _ _ _ _ _ hp hq) hpa) hqb


private theorem coordinates_image_subgroup {n : ℕ} (B : Subgroup (ComplexGL n)) :
    coordinates '' (B : Set (ComplexGL n)) = Set.range fun g : B => coordinates g.val := by
  ext z
  exact ⟨fun ⟨g, hg, hz⟩ => ⟨⟨g, hg⟩, hz⟩, fun ⟨g, hg⟩ => ⟨g.val, g.property, hg⟩⟩

private theorem algebraic_closure_of_parametrization {n : ℕ} (Cset : Set (ComplexGL n))
    (A : PolynomialParametrization Cset)
    (hone : 1 ∈ Cset) (hInv : ∀ x ∈ Cset, x⁻¹ ∈ Cset) :
    IsPolynomialZeroLocus (Set.range fun g : Subgroup.closure Cset => coordinates g.val) ∧
    (MvPolynomial.vanishingIdeal ℂ (Set.range fun g : Subgroup.closure Cset => coordinates g.val)).IsPrime := by
  classical
  let D := Subgroup.closure Cset
  have hInvPow : ∀ m (x : ComplexGL n), x ∈ Cset ^ m → x⁻¹ ∈ Cset ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro x hx
      rw [pow_succ, Set.mem_mul] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      rw [mul_inv_rev, pow_succ']
      exact Set.mul_mem_mul (hInv b hb) (ih a ha)
  have hAll : ∀ x ∈ D, ∃ m, x ∈ Cset ^ m := by
    intro x hx
    change x ∈ Subgroup.closure Cset at hx
    refine Subgroup.closure_induction (p := fun x _ => ∃ m, x ∈ Cset ^ m) ?_ ?_ ?_ ?_ hx
    · exact fun x hx => ⟨1, by simpa using hx⟩
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, by rw [pow_add]; exact Set.mul_mem_mul ha hb⟩
    · rintro x _ ⟨a, ha⟩
      exact ⟨a, hInvPow a x ha⟩
  have hsub : ∀ m, Cset ^ m ⊆ (D : Set (ComplexGL n)) := by
    intro m
    induction m with
    | zero => simpa
    | succ m ih =>
      intro x hx
      rw [pow_succ, Set.mem_mul] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      exact D.mul_mem (ih ha) (Subgroup.subset_closure hb)
  let words : ∀ m : ℕ, PolynomialParametrization (Cset ^ m) :=
    Nat.rec (motive := fun m => PolynomialParametrization (Cset ^ m))
      (by rw [pow_zero]; exact PolynomialParametrization.one n)
      (fun m ih => by simpa only [pow_succ] using ih.mul A)
  let I (m : ℕ) := MvPolynomial.vanishingIdeal ℂ (coordinates '' (Cset ^ m))
  obtain ⟨N, hN⟩ := eventually_constant_prime_chain I (fun m => (words m).prime_image)
    (fun a b hab => MvPolynomial.vanishingIdeal_anti_mono
      (Set.image_mono (Set.pow_subset_pow_right hone hab)))
  have hdense : I N = MvPolynomial.vanishingIdeal ℂ
      (Set.range fun g : D => coordinates g.val) := by
    apply le_antisymm
    · intro p hp y hy
      obtain ⟨g, rfl⟩ := hy
      obtain ⟨m, hm⟩ := hAll g.val g.property
      have hm' : g.val ∈ Cset ^ max m N :=
        Set.pow_subset_pow_right hone (le_max_left _ _) hm
      have hp' : p ∈ I (max m N) := (hN _ (le_max_right _ _)).symm ▸ hp
      exact hp' _ ⟨g.val, hm', rfl⟩
    · rw [← coordinates_image_subgroup D]
      exact MvPolynomial.vanishingIdeal_anti_mono (Set.image_mono (hsub N))
  obtain ⟨T, hT, hTpoints⟩ := (words N).constructible_image
  have he := subgroup_eq_algebraicHull_of_dense_constructible D
    (by rw [← hdense]; exact (words N).prime_image) hT _ hTpoints
    (by rw [← coordinates_image_subgroup D]; exact Set.image_mono (hsub N)) hdense
  refine ⟨?_, hdense ▸ (words N).prime_image⟩
  change IsPolynomialZeroLocus (Set.range fun g : D => coordinates g.val)
  rw [he]
  exact algebraicHull_isPolynomialZeroLocus D


private theorem algebraic_commutator_of_prime {n : ℕ} (G : Subgroup (ComplexGL n))
    (hG : IsPolynomialZeroLocus (Set.range fun g : G => coordinates g.val))
    (hprime : (MvPolynomial.vanishingIdeal ℂ (Set.range fun g : G => coordinates g.val)).IsPrime) :
    IsPolynomialZeroLocus (Set.range fun g : ↥(⁅G, G⁆) => coordinates g.val) := by
  classical
  let D := ⁅G, G⁆
  let Cset : Set (ComplexGL n) := Set.image2 (fun a b => ⁅a, b⁆) (G : Set (ComplexGL n)) (G : Set (ComplexGL n))
  have hD : D = Subgroup.closure Cset := rfl
  have hone : 1 ∈ Cset := ⟨1, G.one_mem, 1, G.one_mem, commutatorElement_self 1⟩
  have hInv : ∀ x ∈ Cset, x⁻¹ ∈ Cset := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, (commutatorElement_inv a b).symm⟩
  let A := PolynomialParametrization.of_zeroLocus (G : Set (ComplexGL n)) (by rw [coordinates_image_subgroup]; exact hG)
    (by rw [coordinates_image_subgroup]; exact hprime)
  exact (algebraic_closure_of_parametrization Cset A.commutators hone hInv).1


private theorem differentiable_eval {ι : Type*} (f : ℂ → ι → ℂ)
    (hf : ∀ i, Differentiable ℂ (fun z => f z i)) (p : MvPolynomial ι ℂ) :
    Differentiable ℂ (fun z => eval (f z) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (differentiable_const (c := c))
  | add p q hp hq => simpa only [map_add, Pi.add_apply] using hp.fun_add hq
  | mul_X p i hp => simpa only [map_mul, eval_X, Pi.mul_apply] using hp.fun_mul (hf i)

open scoped Matrix.Norms.Operator in
private theorem exp_line_coordinate_differentiable {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (i : CoordinateIndex n) :
    Differentiable ℂ (fun z : ℂ => coordinates (matrixExpUnit (z • A)) i) := by
  have h (B : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
      Differentiable ℂ (fun z : ℂ => NormedSpace.exp (z • B) a b) := by
    let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
      ⟨⟨fun M => M a b, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have he : Differentiable ℂ (fun z : ℂ => NormedSpace.exp (z • B)) := by
      intro z
      exact (NormedSpace.exp_analytic (𝕂 := ℂ) (z • B)).differentiableAt.comp z
        (differentiableAt_id.smul_const B)
    exact L.toContinuousLinearMap.differentiable.comp he
  rcases i with ⟨a, b⟩ | ⟨a, b⟩
  · exact h A a b
  · change Differentiable ℂ (fun z : ℂ => NormedSpace.exp (-(z • A)) a b)
    simpa only [smul_neg] using h (-A) a b

private theorem expGenerated_has_entire_path {n : ℕ}
    (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (x : ComplexGL n) (hx : x ∈ expGenerated V) :
    ∃ γ : ℂ → ComplexGL n, γ 0 = 1 ∧ γ 1 = x ∧
      (∀ z, γ z ∈ expGenerated V) ∧
      ∀ i, Differentiable ℂ (fun z => coordinates (γ z) i) := by
  refine Subgroup.closure_induction (p := fun a _ =>
    ∃ γ : ℂ → ComplexGL n, γ 0 = 1 ∧ γ 1 = a ∧
      (∀ z, γ z ∈ expGenerated V) ∧
      ∀ i, Differentiable ℂ (fun z => coordinates (γ z) i)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨A, hA, rfl⟩
    refine ⟨fun z => matrixExpUnit (z • A), ?_, ?_, ?_, exp_line_coordinate_differentiable A⟩
    · apply Units.ext
      simp [matrixExpUnit, NormedSpace.exp_zero]
    · simp
    · exact fun z => Subgroup.subset_closure ⟨_, V.smul_mem z hA, rfl⟩
  · exact ⟨fun _ => 1, rfl, rfl, fun _ => Subgroup.one_mem _, fun _ => differentiable_const _⟩
  · rintro a b _ _ ⟨γ, hγ0, hγ1, hγ, hγd⟩ ⟨δ, hδ0, hδ1, hδ, hδd⟩
    refine ⟨fun z => γ z * δ z, by simp [hγ0, hδ0], by simp [hγ1, hδ1],
      fun z => Subgroup.mul_mem _ (hγ z) (hδ z), ?_⟩
    intro i
    rcases i with ⟨i, j⟩ | ⟨i, j⟩
    · simp only [coordinates, Units.val_mul, Matrix.mul_apply]
      exact Differentiable.fun_sum (fun k _ => (hγd (Sum.inl (i, k))).mul (hδd (Sum.inl (k, j))))
    · simp only [coordinates, mul_inv_rev, Units.val_mul, Matrix.mul_apply]
      exact Differentiable.fun_sum (fun k _ => (hδd (Sum.inr (i, k))).mul (hγd (Sum.inr (k, j))))
  · rintro a _ ⟨γ, h0, h1, hG, hd⟩
    exact ⟨fun z => (γ z)⁻¹, by simp [h0], by simp [h1], fun z => Subgroup.inv_mem _ (hG z),
      fun i => by simpa only [coordinates_inv] using hd (invCoordinate i)⟩

private theorem expGenerated_prime {n : ℕ} (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    (MvPolynomial.vanishingIdeal ℂ (Set.range fun g : expGenerated V => coordinates g.val)).IsPrime := by
  classical
  let G := expGenerated V
  let S := Set.range fun g : G => coordinates g.val
  refine (vanishingIdeal_prime_iff S).mpr ⟨⟨coordinates (1 : ComplexGL n), ⟨1, rfl⟩⟩, ?_⟩
  intro p q hpq
  by_cases hp : ∀ y ∈ S, eval y p = 0
  · exact Or.inl hp
  push_neg at hp
  obtain ⟨y, ⟨a, rfl⟩, ha⟩ := hp
  right
  rintro y ⟨b, rfl⟩
  have hab : a.val⁻¹ * b.val ∈ G := G.mul_mem (G.inv_mem a.property) b.property
  obtain ⟨γ, h0, h1, hG, hd⟩ := expGenerated_has_entire_path V _ hab
  let F (z : ℂ) := coordinates (a.val * γ z)
  have hdF (i : CoordinateIndex n) : Differentiable ℂ (fun z => F z i) := by
    rcases i with ⟨i, j⟩ | ⟨i, j⟩
    · simp only [F, coordinates, Units.val_mul, Matrix.mul_apply]
      exact Differentiable.fun_sum (fun k _ => (hd (Sum.inl (k, j))).const_mul _)
    · simp only [F, coordinates, mul_inv_rev, Units.val_mul, Matrix.mul_apply]
      exact Differentiable.fun_sum (fun k _ => (hd (Sum.inr (i, k))).mul_const _)
  have hF : ∀ z, F z ∈ S :=
    fun z => ⟨⟨a.val * γ z, G.mul_mem a.property (hG z)⟩, rfl⟩
  have he := AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_eval F hdF p))
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_eval F hdF q))
    (fun z _ => hpq _ (hF z)) isPreconnected_univ
  rcases he with H | H
  · exact False.elim (ha (by simpa [F, h0] using H 0 (Set.mem_univ 0)))
  · simpa [F, h1] using H 1 (Set.mem_univ 1)


private theorem algebraic_expGenerated_of_perfect_split {n : ℕ}
    (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (hV : ∀ g : expGenerated V, ∀ A ∈ V, g.val.val * A * g.val⁻¹.val ∈ V)
    {B : Type*} [Group B] (π : algebraicHull (expGenerated V) →* B)
    (hπ : Function.Bijective (π.comp (Subgroup.inclusion (le_algebraicHull (expGenerated V)))))
    (hperf : commutator (expGenerated V) = ⊤) :
    IsPolynomialZeroLocus (Set.range fun g : expGenerated V => coordinates g.val) := by
  have hprime : (MvPolynomial.vanishingIdeal ℂ
      (Set.range fun g : algebraicHull (expGenerated V) => coordinates g.val)).IsPrime := by
    have he : MvPolynomial.vanishingIdeal ℂ
        (Set.range fun g : algebraicHull (expGenerated V) => coordinates g.val) =
        MvPolynomial.vanishingIdeal ℂ
          (Set.range fun g : expGenerated V => coordinates g.val) := by
      ext p
      constructor
      · intro h y hy
        obtain ⟨x, rfl⟩ := hy
        exact h _ ⟨⟨x.val, le_algebraicHull _ x.property⟩, rfl⟩
      · intro h y hy
        obtain ⟨x, rfl⟩ := hy
        exact x.property p (fun g => h _ ⟨g, rfl⟩)
    rw [he]
    exact expGenerated_prime V
  have hclosed := algebraic_commutator_of_prime (algebraicHull (expGenerated V))
    (algebraicHull_isPolynomialZeroLocus _) hprime
  rw [algebraicHull_commutator_eq_of_perfect_split _ π hπ
    (algebraicHull_normalizes_expGenerated V hV) hperf] at hclosed
  exact hclosed

private theorem algebraic_of_polynomial_on_open {r n : ℕ} {G : Subgroup (ComplexGL r)}
    {H : Subgroup (ComplexGL n)} (f : G →* H)
    (hG : IsPolynomialZeroLocus (Set.range fun g : G => coordinates g.val))
    (T : Set (CoordinateSpace r)) (hT : IsPolynomialZeroLocus T)
    (g₀ : G) (hg₀ : coordinates g₀.val ∉ T)
    (hp : ∀ i : CoordinateIndex n, ∃ p : MvPolynomial (CoordinateIndex r) ℂ,
      ∀ g : G, coordinates g.val ∉ T →
        eval (coordinates g.val) p = coordinates (f g).val i) :
    IsAlgebraic f := by
  classical
  obtain ⟨E, hE⟩ := hT
  have hz : ¬ ∀ q ∈ E, eval (coordinates g₀.val) q = 0 := by
    simpa only [hE, Set.mem_setOf_eq] using hg₀
  push_neg at hz
  obtain ⟨q, hqE, hq₀⟩ := hz
  apply algebraic_of_rational_coordinates f hG q g₀ hq₀
  intro i
  obtain ⟨p, hp⟩ := hp i
  refine ⟨q * p, fun g => ?_⟩
  rw [map_mul]
  by_cases hg : coordinates g.val ∈ T
  · rw [hE] at hg
    rw [hg q hqE, zero_mul, zero_mul]
  · rw [hp g hg]

private theorem algebraic_of_finite_cosets {r n : ℕ} {G : Subgroup (ComplexGL r)}
    {H : Subgroup (ComplexGL n)} (f : G →* H)
    (hG : IsPolynomialZeroLocus (Set.range fun g : G => coordinates g.val))
    (K : Subgroup G)
    (hK : IsPolynomialZeroLocus (Set.range fun k : K => coordinates k.val.val))
    (s : Finset G) (hs : ∀ a ∈ s, a ∉ K)
    (hcover : ∀ g : G, g ∉ K → ∃ a ∈ s, a⁻¹ * g ∈ K)
    (hp : ∀ i : CoordinateIndex n, ∃ p : MvPolynomial (CoordinateIndex r) ℂ,
      ∀ k : K, eval (coordinates k.val.val) p = coordinates (f k.val).val i) :
    IsAlgebraic f := by
  classical
  obtain ⟨E, hE⟩ := hK
  have hsep (a : G) (ha : a ∈ s) :
      ∃ p : MvPolynomial (CoordinateIndex r) ℂ,
        eval (coordinates (1 : G).val) p ≠ 0 ∧
        ∀ g : G, a⁻¹ * g ∈ K → eval (coordinates g.val) p = 0 := by
    have hnot : coordinates (a⁻¹ : G).val ∉ Set.range (fun k : K => coordinates k.val.val) := by
      rintro ⟨k, hk⟩
      have he : k.val = a⁻¹ := Subtype.ext (coordinates_injective hk)
      have hi : a⁻¹ ∈ K := he ▸ k.property
      exact hs a ha (K.inv_mem_iff.mp hi)
    rw [hE, Set.mem_setOf_eq] at hnot
    push_neg at hnot
    obtain ⟨p, hpE, hpa⟩ := hnot
    refine ⟨bind₁ (productPolynomial (fun i => C (coordinates (a⁻¹ : G).val i)) X) p,
      ?_, fun g hg => ?_⟩
    · rw [eval_left_translate]
      simpa only [Subgroup.coe_one, mul_one] using hpa
    · rw [eval_left_translate]
      have hz : coordinates (a⁻¹ * g).val ∈ Set.range (fun k : K => coordinates k.val.val) :=
        ⟨⟨a⁻¹ * g, hg⟩, rfl⟩
      rw [hE] at hz
      exact hz p hpE
  choose p hp₀ hpz using hsep
  let q := ∏ a ∈ s.attach, p a.val a.property
  have hq₀ : eval (coordinates (1 : G).val) q ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => hp₀ a.val a.property
  apply algebraic_of_rational_coordinates f hG q 1 hq₀
  intro i
  obtain ⟨t, ht⟩ := hp i
  refine ⟨q * t, fun g => ?_⟩
  rw [map_mul]
  by_cases hg : g ∈ K
  · rw [ht ⟨g, hg⟩]
  · obtain ⟨a, ha, hga⟩ := hcover g hg
    have hz : eval (coordinates g.val) q = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (i := (⟨a, ha⟩ : s)) (Finset.mem_attach _ _) (hpz a ha g hga)
    rw [hz, zero_mul, zero_mul]

private theorem algebraic_of_finite_source {r n : ℕ} {G : Subgroup (ComplexGL r)}
    {H : Subgroup (ComplexGL n)} (f : G →* H) [Fintype G] : IsAlgebraic f := by
  classical
  intro i
  have hsep (a b : G) (hab : a ≠ b) :
      ∃ i, coordinates a.val i ≠ coordinates b.val i := by
    by_contra! heq
    exact hab (Subtype.ext (coordinates_injective (funext heq)))
  let factor (a b : G) : MvPolynomial (CoordinateIndex r) ℂ :=
    if h : a ≠ b then
      let j := (hsep a b h).choose
      C ((coordinates a.val j - coordinates b.val j)⁻¹) * (X j - C (coordinates b.val j))
    else 1
  let basis (a : G) := ∏ b ∈ Finset.univ.erase a, factor a b
  have hbasis (a g : G) : eval (coordinates g.val) (basis a) = if a = g then 1 else 0 := by
    by_cases h : a = g
    · subst g
      simp only [basis, if_pos rfl, map_prod]
      apply Finset.prod_eq_one
      intro b hb
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      simp [factor, hab, inv_mul_cancel₀ (sub_ne_zero.mpr (hsep a b hab).choose_spec)]
    · simp only [basis, if_neg h, map_prod]
      apply Finset.prod_eq_zero (i := g) (by simp [Ne.symm h])
      simp [factor, h]
  refine ⟨∑ a : G, C (coordinates (f a).val i) * basis a, fun g => ?_⟩
  simp [map_sum, hbasis, mul_ite]

private theorem polynomial_injOn_aeval {ι κ : Type*} [Finite κ]
    {S : Set (κ → ℂ)} (hclosed : zeroLocus ℂ (vanishingIdeal ℂ S) = S)
    (q : ι → MvPolynomial κ ℂ)
    (hinj : Set.InjOn (fun z i => eval z (q i)) S)
    {L : Type*} [Field L] [Algebra ℂ L] (a b : κ → L)
    (ha : ∀ p ∈ vanishingIdeal ℂ S, aeval a p = 0)
    (hb : ∀ p ∈ vanishingIdeal ℂ S, aeval b p = 0)
    (hab : ∀ i, aeval a (q i) = aeval b (q i)) : a = b := by
  let I := vanishingIdeal ℂ S
  let l : MvPolynomial κ ℂ →ₐ[ℂ] MvPolynomial (κ ⊕ κ) ℂ := rename Sum.inl
  let r : MvPolynomial κ ℂ →ₐ[ℂ] MvPolynomial (κ ⊕ κ) ℂ := rename Sum.inr
  let E := l '' (I : Set (MvPolynomial κ ℂ)) ∪ r '' (I : Set (MvPolynomial κ ℂ)) ∪
    Set.range (fun i => l (q i) - r (q i))
  let J := Ideal.span E
  have hzero (z : κ ⊕ κ → ℂ) (hz : z ∈ zeroLocus ℂ J) :
      z ∘ Sum.inl = z ∘ Sum.inr := by
    apply hinj
    · rw [← hclosed]
      intro p hp
      simpa only [l, aeval_rename] using hz (l p) (Ideal.subset_span (Or.inl (Or.inl ⟨p, hp, rfl⟩)))
    · rw [← hclosed]
      intro p hp
      simpa only [r, aeval_rename] using hz (r p) (Ideal.subset_span (Or.inl (Or.inr ⟨p, hp, rfl⟩)))
    · funext i
      apply sub_eq_zero.mp
      simpa only [map_sub, l, r, aeval_rename, aeval_eq_eval] using
        hz _ (Ideal.subset_span (Or.inr ⟨i, rfl⟩) : l (q i) - r (q i) ∈ J)
  let e : MvPolynomial (κ ⊕ κ) ℂ →ₐ[ℂ] L := aeval (Sum.elim a b)
  have hJ : J ≤ RingHom.ker e.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨i, rfl⟩)
    · change aeval (Sum.elim a b) (l p) = 0
      simpa only [l, aeval_rename, Sum.elim_comp_inl] using ha p hp
    · change aeval (Sum.elim a b) (r p) = 0
      simpa only [r, aeval_rename, Sum.elim_comp_inr] using hb p hp
    · change aeval (Sum.elim a b) (l (q i) - r (q i)) = 0
      simpa only [map_sub, l, r, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr] using sub_eq_zero.mpr (hab i)
  funext j
  let p : MvPolynomial (κ ⊕ κ) ℂ := X (Sum.inl j) - X (Sum.inr j)
  have hp : p ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro z hz
    simpa only [p, map_sub, aeval_X, Function.comp_apply] using sub_eq_zero.mpr (congrFun (hzero z hz) j)
  obtain ⟨m, hm⟩ := hp
  have hh : e (p ^ m) = 0 := hJ hm
  rw [map_pow] at hh
  have hh₀ : e p = 0 := eq_zero_of_pow_eq_zero hh
  exact sub_eq_zero.mp (by simpa [e, p] using hh₀)

private theorem rational_coordinates_of_injective_polynomial_map {ι κ : Type*} [Finite κ]
    (S : Set (κ → ℂ)) (hclosed : zeroLocus ℂ (vanishingIdeal ℂ S) = S)
    (hprime : (vanishingIdeal ℂ S).IsPrime)
    (q : ι → MvPolynomial κ ℂ)
    (hinj : Set.InjOn (fun z i => eval z (q i)) S)
    (y : MvPolynomial κ ℂ) :
    ∃ num den : MvPolynomial ι ℂ, (∃ z ∈ S, eval (fun i => eval z (q i)) den ≠ 0) ∧
      ∀ z ∈ S, eval (fun i => eval z (q i)) num = eval (fun i => eval z (q i)) den * eval z y := by
  classical
  let I := vanishingIdeal ℂ S
  let R := MvPolynomial κ ℂ ⧸ I
  letI : I.IsPrime := hprime
  let T : MvPolynomial ι ℂ →ₐ[ℂ] R := (Ideal.Quotient.mkₐ ℂ I).comp (bind₁ q)
  let D := RingHom.ker T.toRingHom
  let A := MvPolynomial ι ℂ ⧸ D
  letI : D.IsPrime := RingHom.ker_isPrime T.toRingHom
  let K := FractionRing R
  let F := FractionRing A
  let t : A →ₐ[ℂ] R := Ideal.Quotient.liftₐ D T (fun _ h => h)
  have ht : Function.Injective t := by
    apply (injective_iff_map_eq_zero t).mpr
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact fun h => Ideal.Quotient.eq_zero_iff_mem.mpr h
  let j : A →ₐ[ℂ] K := (IsScalarTower.toAlgHom ℂ R K).comp t
  have hj : Function.Injective j := (IsFractionRing.injective R K).comp ht
  let J : F →ₐ[ℂ] K := IsFractionRing.liftAlgHom hj
  letI : Algebra F K := J.toRingHom.toAlgebra
  haveI : IsScalarTower ℂ F K := IsScalarTower.of_algebraMap_eq' J.comp_algebraMap.symm
  have hJ (p : MvPolynomial ι ℂ) :
      algebraMap F K (algebraMap A F (Ideal.Quotient.mk D p)) =
        algebraMap R K (Ideal.Quotient.mk I (bind₁ q p)) := by
    exact IsFractionRing.lift_algebraMap hj _
  let L := AlgebraicClosure K
  let u : MvPolynomial κ ℂ →ₐ[ℂ] K :=
    (IsScalarTower.toAlgHom ℂ R K).comp (Ideal.Quotient.mkₐ ℂ I)
  have hsub : Subsingleton (K →ₐ[F] L) := by
    constructor
    intro s₁ s₂
    let v (s : K →ₐ[F] L) : MvPolynomial κ ℂ →ₐ[ℂ] L := (s.restrictScalars ℂ).comp u
    let a (s : K →ₐ[F] L) (i : κ) := v s (X i)
    have hva (s : K →ₐ[F] L) : aeval (a s) = v s := by
      apply algHom_ext
      intro i
      exact aeval_X _ _
    have hvan (s : K →ₐ[F] L) (p : MvPolynomial κ ℂ) (hp : p ∈ I) :
        aeval (a s) p = 0 := by
      rw [hva]
      change s (algebraMap R K (Ideal.Quotient.mk I p)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero, map_zero]
    have hsame (s : K →ₐ[F] L) (i : ι) :
        aeval (a s) (q i) = algebraMap F L (algebraMap A F (Ideal.Quotient.mk D (X i))) := by
      rw [hva, ← s.commutes]
      change s (algebraMap R K (Ideal.Quotient.mk I (q i))) = _
      rw [hJ, bind₁_X_right]
    have ha := polynomial_injOn_aeval hclosed q hinj _ _ (hvan s₁) (hvan s₂)
      (fun i => (hsame s₁ i).trans (hsame s₂ i).symm)
    have hv : v s₁ = v s₂ := by rw [← hva, ← hva, ha]
    apply AlgHom.coe_ringHom_injective
    apply IsFractionRing.ringHom_ext (A := R)
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun hv p
  haveI : IsPurelyInseparable F K := (isPurelyInseparable_iff_subsingleton_emb F K).mpr hsub
  haveI : CharZero F := ⟨fun a b h => Nat.cast_injective (R := ℂ)
    ((algebraMap ℂ F).injective (by simpa only [map_natCast] using h))⟩
  obtain ⟨m, hm⟩ := IsPurelyInseparable.pow_mem F 1 (u y)
  rw [one_pow, pow_one] at hm
  obtain ⟨x, hx⟩ := hm
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A x
  obtain ⟨num, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨den, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hb' : Ideal.Quotient.mk D den ≠ 0 := nonZeroDivisors.ne_zero hb
  have he : algebraMap R K (Ideal.Quotient.mk I (bind₁ q num)) =
      algebraMap R K (Ideal.Quotient.mk I (bind₁ q den * y)) := by
    rw [map_mul, map_mul, mul_comm (algebraMap R K (Ideal.Quotient.mk I (bind₁ q den)))]
    rw [map_div₀, hJ, hJ] at hx
    have hd : j (Ideal.Quotient.mk D den) ≠ 0 := fun h => hb' (hj (h.trans j.map_zero.symm))
    exact (div_eq_iff hd).mp hx
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp
    (show Ideal.Quotient.mk I (bind₁ q num - bind₁ q den * y) = 0 by
      rw [map_sub, (IsFractionRing.injective R K) he, sub_self])
  refine ⟨num, den, ?_, fun z hz => ?_⟩
  · by_contra! hz
    apply hb'
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change T den = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro z hz'
    change aeval z (bind₁ q den) = 0
    simpa only [aeval_bind₁, aeval_eq_eval] using hz z hz'
  · have h := hm z hz
    simpa only [map_sub, map_mul, aeval_bind₁, aeval_eq_eval, sub_eq_zero] using h

private def blockGL {r n : ℕ} : ComplexGL r × ComplexGL n →* ComplexGL (r + n) := by
  let block : Matrix (Fin r) (Fin r) ℂ × Matrix (Fin n) (Fin n) ℂ →*
      Matrix (Fin r ⊕ Fin n) (Fin r ⊕ Fin n) ℂ :=
    { toFun := fun x => Matrix.fromBlocks x.1 0 0 x.2
      map_one' := Matrix.fromBlocks_one
      map_mul' := fun a b => by
        change _ = Matrix.fromBlocks a.1 0 0 a.2 * Matrix.fromBlocks b.1 0 0 b.2
        rw [Matrix.fromBlocks_multiply]
        simp }
  exact (Units.map ((Matrix.reindexRingEquiv ℂ finSumFinEquiv).toMonoidHom.comp block)).comp
    MulEquiv.prodUnits.symm.toMonoidHom

private def mapCoordinate {a b : ℕ} (e : Fin a → Fin b) : CoordinateIndex a → CoordinateIndex b :=
  Sum.map (Prod.map e e) (Prod.map e e)

private theorem blockGL_coord_left {r n : ℕ} (a : ComplexGL r) (b : ComplexGL n)
    (i : CoordinateIndex r) :
    coordinates (blockGL (a, b)) (mapCoordinate (finSumFinEquiv ∘ Sum.inl) i) = coordinates a i := by
  have hv (x : ComplexGL r) (y : ComplexGL n) (j k : Fin r) :
      (blockGL (x, y)) (finSumFinEquiv (Sum.inl j)) (finSumFinEquiv (Sum.inl k)) = x j k := by
    change Matrix.fromBlocks (↑x) 0 0 (↑y : Matrix (Fin n) (Fin n) ℂ)
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j)))
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl k))) = _
    simp
  rcases i with ⟨j, k⟩ | ⟨j, k⟩
  · exact hv _ _ _ _
  · change (blockGL (a, b))⁻¹ _ _ = _
    rw [← map_inv]
    exact hv a⁻¹ b⁻¹ j k

private theorem blockGL_coord_right {r n : ℕ} (a : ComplexGL r) (b : ComplexGL n)
    (i : CoordinateIndex n) :
    coordinates (blockGL (a, b)) (mapCoordinate (finSumFinEquiv ∘ Sum.inr) i) = coordinates b i := by
  have hv (x : ComplexGL r) (y : ComplexGL n) (j k : Fin n) :
      (blockGL (x, y)) (finSumFinEquiv (Sum.inr j)) (finSumFinEquiv (Sum.inr k)) = y j k := by
    change Matrix.fromBlocks (↑x : Matrix (Fin r) (Fin r) ℂ) 0 0 (↑y)
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j)))
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr k))) = _
    simp
  rcases i with ⟨j, k⟩ | ⟨j, k⟩
  · exact hv _ _ _ _
  · change (blockGL (a, b))⁻¹ _ _ = _
    rw [← map_inv]
    exact hv a⁻¹ b⁻¹ j k

private def matrixGraph {r n : ℕ} {G : Subgroup (ComplexGL r)} {H : Subgroup (ComplexGL n)}
    (f : G →* H) : G →* ComplexGL (r + n) :=
  blockGL.comp (G.subtype.prod (H.subtype.comp f))

private theorem algebraic_of_prime_closed_graph {r n : ℕ}
    {G : Subgroup (ComplexGL r)} {H : Subgroup (ComplexGL n)} (f : G →* H)
    (hG : IsPolynomialZeroLocus (Set.range fun g : G => coordinates g.val))
    (hgraph : IsPolynomialZeroLocus (Set.range fun g : G => coordinates (matrixGraph f g)))
    (hprime : (vanishingIdeal ℂ (Set.range fun g : G => coordinates (matrixGraph f g))).IsPrime) :
    IsAlgebraic f := by
  classical
  let S := Set.range fun g : G => coordinates (matrixGraph f g)
  have hclosed : MvPolynomial.zeroLocus ℂ (vanishingIdeal ℂ S) = S := by
    obtain ⟨E, hE⟩ := hgraph
    apply le_antisymm
    · intro z hz
      rw [show S = _ from hE]
      intro p hp
      apply hz p
      intro w hw
      change w ∈ Set.range (fun g : G => coordinates (matrixGraph f g)) at hw
      rw [hE] at hw
      exact hw p hp
    · exact fun z hz p hp => hp z hz
  let q (i : CoordinateIndex r) : MvPolynomial (CoordinateIndex (r + n)) ℂ :=
    X (mapCoordinate (finSumFinEquiv ∘ Sum.inl) i)
  have hq (g : G) : (fun i => eval (coordinates (matrixGraph f g)) (q i)) = coordinates g.val := by
    funext i
    exact (eval_X _).trans (blockGL_coord_left g.val (f g).val i)
  have hinj : Set.InjOn (fun z i => eval z (q i)) S := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩ hh
    change (fun i => eval (coordinates (matrixGraph f g)) (q i)) =
      (fun i => eval (coordinates (matrixGraph f h)) (q i)) at hh
    rw [hq, hq] at hh
    exact congrArg (fun k : G => coordinates (matrixGraph f k))
      (Subtype.ext (coordinates_injective hh))
  have hp (i : CoordinateIndex n) : ∃ num den : MvPolynomial (CoordinateIndex r) ℂ,
      (∃ g : G, eval (coordinates g.val) den ≠ 0) ∧
      ∀ g : G, eval (coordinates g.val) num = eval (coordinates g.val) den * coordinates (f g).val i := by
    obtain ⟨num, den, ⟨_, ⟨g, rfl⟩, hd⟩, he⟩ :=
      rational_coordinates_of_injective_polynomial_map S hclosed hprime q hinj
        (X (mapCoordinate (finSumFinEquiv ∘ Sum.inr) i))
    refine ⟨num, den, ⟨g, hq g ▸ hd⟩, fun a => ?_⟩
    have hh := he _ ⟨a, rfl⟩
    rw [hq, eval_X] at hh
    change _ = _ * coordinates (blockGL (a.val, (f a).val)) _ at hh
    rw [blockGL_coord_right] at hh
    exact hh
  choose num den hd he using hp
  let T := Set.range fun g : G => coordinates g.val
  have hT : ((fun z i => eval z (q i)) '' S) = T := by
    ext z
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, (hq g).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨_, ⟨g, rfl⟩, hq g⟩
  haveI : (vanishingIdeal ℂ T).IsPrime :=
    hT ▸ prime_vanishingIdeal_polynomial_image S hprime q
  let D := ∏ i, den i
  have hD : ∃ g : G, eval (coordinates g.val) D ≠ 0 := by
    by_contra! hz
    have hm : D ∈ vanishingIdeal ℂ T := by rintro _ ⟨g, rfl⟩; exact hz g
    obtain ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
    obtain ⟨g, hg⟩ := hd i
    exact hg (hi _ ⟨g, rfl⟩)
  obtain ⟨g, hg⟩ := hD
  apply algebraic_of_rational_coordinates f hG D g hg
  intro i
  refine ⟨num i * ∏ j ∈ Finset.univ.erase i, den j, fun a => ?_⟩
  change _ = eval (coordinates a.val) (∏ j, den j) * _
  rw [map_mul, he i, ← Finset.mul_prod_erase _ den (Finset.mem_univ i), map_mul]
  ring


private def IsPolynomialCocharacter {r : ℕ} {G : Subgroup (ComplexGL r)}
    (a : ℂˣ →* G) : Prop :=
  ∀ i : CoordinateIndex r, ∃ p : MvPolynomial Bool ℂ,
    ∀ u : ℂˣ, eval (torusCoordinates u) p = coordinates (a u).val i

private theorem differentiable_torus_evaluation (p : MvPolynomial Bool ℂ) :
    Differentiable ℂ (fun z => eval (torusCoordinates (complexExpUnits (Multiplicative.ofAdd z))) p) := by
  apply differentiable_eval
  intro b
  cases b
  · exact Complex.differentiable_exp
  · have he : (fun z => torusCoordinates (complexExpUnits (Multiplicative.ofAdd z)) true) =
        fun z => Complex.exp (-z) := by
      funext z
      simp [torusCoordinates, complexExpUnits, Complex.exp_neg]
    rw [he]
    exact Complex.differentiable_exp.comp differentiable_neg

set_option maxHeartbeats 700000 in
private noncomputable def PolynomialParametrization.of_torus {n : ℕ} (ρ : ℂˣ →* ComplexGL n)
    (q : CoordinateIndex n → MvPolynomial Bool ℂ)
    (hq : ∀ i u, eval (torusCoordinates u) (q i) = coordinates (ρ u) i) :
    PolynomialParametrization (Set.range ρ) := by
  let I := Ideal.span {X false * X true - C (1 : ℂ)}
  have hI : MvPolynomial.zeroLocus ℂ I = Set.range torusCoordinates := by
    ext z
    rw [MvPolynomial.zeroLocus_span]
    change (∀ q ∈ ({X false * X true - C (1 : ℂ)} : Set (MvPolynomial Bool ℂ)), eval z q = 0) ↔ _
    rw [show (∀ q ∈ ({X false * X true - C (1 : ℂ)} : Set (MvPolynomial Bool ℂ)), eval z q = 0) ↔
      eval z (X false * X true - C (1 : ℂ)) = 0 from
        ⟨fun h => h _ rfl, fun h q hq => (Set.mem_singleton_iff.mp hq).symm ▸ h⟩]
    simp only [map_sub, map_mul, eval_X, eval_C, sub_eq_zero]
    constructor
    · intro hz
      let u : ℂˣ := ⟨z false, z true, hz, (mul_comm _ _).trans hz⟩
      exact ⟨u, funext fun b => by cases b <;> rfl⟩
    · rintro ⟨u, rfl⟩
      exact u.val_inv
  refine ⟨Bool, inferInstance, I, ?_, q, ?_⟩
  · rw [hI]
    refine (vanishingIdeal_prime_iff _).mpr ⟨⟨_, ⟨1, rfl⟩⟩, ?_⟩
    intro p q hpq
    have hzero (z : ℂ) : eval (torusCoordinates (complexExpUnits (Multiplicative.ofAdd z))) p *
        eval (torusCoordinates (complexExpUnits (Multiplicative.ofAdd z))) q = 0 :=
      hpq _ ⟨_, rfl⟩
    rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero
        (Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_torus_evaluation p))
        (Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_torus_evaluation q))
        (fun z _ => hzero z) isPreconnected_univ with hp | hq
    · left
      rintro _ ⟨u, rfl⟩
      obtain ⟨z, rfl⟩ := complexExpUnits_surjective u
      exact hp z.toAdd trivial
    · right
      rintro _ ⟨u, rfl⟩
      obtain ⟨z, rfl⟩ := complexExpUnits_surjective u
      exact hq z.toAdd trivial
  · rw [hI]
    ext z
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, hz⟩
      refine ⟨ρ u, ⟨u, rfl⟩, ?_⟩
      exact (funext fun i => (hq i u).symm).trans hz
    · rintro ⟨_, ⟨u, rfl⟩, hz⟩
      refine ⟨torusCoordinates u, ⟨u, rfl⟩, ?_⟩
      exact (funext fun i => hq i u).trans hz

private noncomputable def blockCoordinatePolynomial {r n : ℕ} {ι : Type*}
    (p : CoordinateIndex r → MvPolynomial ι ℂ) (q : CoordinateIndex n → MvPolynomial ι ℂ) :
    CoordinateIndex (r + n) → MvPolynomial ι ℂ
  | Sum.inl (i, j) =>
    match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | Sum.inl a, Sum.inl b => p (Sum.inl (a, b))
    | Sum.inr a, Sum.inr b => q (Sum.inl (a, b))
    | _, _ => 0
  | Sum.inr (i, j) =>
    match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | Sum.inl a, Sum.inl b => p (Sum.inr (a, b))
    | Sum.inr a, Sum.inr b => q (Sum.inr (a, b))
    | _, _ => 0

private theorem eval_blockCoordinatePolynomial {r n : ℕ} {ι : Type*}
    (p : CoordinateIndex r → MvPolynomial ι ℂ) (q : CoordinateIndex n → MvPolynomial ι ℂ)
    (z : ι → ℂ) (a : ComplexGL r) (b : ComplexGL n)
    (hp : ∀ i, eval z (p i) = coordinates a i) (hq : ∀ i, eval z (q i) = coordinates b i)
    (i : CoordinateIndex (r + n)) :
    eval z (blockCoordinatePolynomial p q i) = coordinates (blockGL (a, b)) i := by
  rcases i with ⟨i, j⟩ | ⟨i, j⟩
  · change _ = Matrix.fromBlocks a.val 0 0 b.val
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
    cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
      simp [blockCoordinatePolynomial, hi, hj, hp, hq, coordinates]
  · change _ = ((blockGL (a, b))⁻¹).val i j
    rw [← map_inv]
    change _ = Matrix.fromBlocks a⁻¹.val 0 0 b⁻¹.val
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
    cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
      simp [blockCoordinatePolynomial, hi, hj, hp, hq, coordinates]

private noncomputable def matrixGraph_cocharacter {r n : ℕ} {G : Subgroup (ComplexGL r)}
    {H : Subgroup (ComplexGL n)} (f : G →* H) (hf : IsHolomorphic f)
    (a : ℂˣ →* G) (ha : IsPolynomialCocharacter a) :
    PolynomialParametrization (Set.range ((matrixGraph f).comp a)) := by
  classical
  choose p hp using ha
  have hd : Differentiable ℂ (fun z => coordinates (a (complexExpUnits (Multiplicative.ofAdd z))).val) := by
    apply differentiable_pi.mpr
    intro i
    simp_rw [← hp i]
    exact differentiable_torus_evaluation (p i)
  have he := differentiable_coordinates_comp hf (fun z => a (complexExpUnits (Multiplicative.ofAdd z))) hd
  let ρ := (H.subtype.comp f).comp a
  have hρ := Classical.axiomOfChoice (algebraic_torus_representation ρ
    (fun i j => differentiable_pi.mp he (Sum.inl (i, j))))
  let q := hρ.choose
  have hq := hρ.choose_spec
  exact PolynomialParametrization.of_torus ((matrixGraph f).comp a) (blockCoordinatePolynomial p q)
    (fun i u => eval_blockCoordinatePolynomial p q _ (a u).val (f (a u)).val
      (fun j => hp j u) (fun j => hq j u) i)
private theorem algebraic_iSup_of_parametrization {n : ℕ} {α : Type*} (A : α → Subgroup (ComplexGL n))
    (hA : ∀ i, PolynomialParametrization (A i : Set (ComplexGL n))) :
    IsPolynomialZeroLocus (Set.range fun g : ↥(⨆ i, A i) => coordinates g.val) ∧
    (MvPolynomial.vanishingIdeal ℂ (Set.range fun g : ↥(⨆ i, A i) => coordinates g.val)).IsPrime := by
  classical
  let property (G : Subgroup (ComplexGL n)) :=
    IsPolynomialZeroLocus (Set.range fun g : G => coordinates g.val) ∧
    (MvPolynomial.vanishingIdeal ℂ (Set.range fun g : G => coordinates g.val)).IsPrime
  let D := ⨆ i, A i
  let B := {G : Subgroup (ComplexGL n) // G ≤ D ∧ property G}
  have hparam {K : Subgroup (ComplexGL n)} (hK : property K) :
      PolynomialParametrization (K : Set (ComplexGL n)) :=
    PolynomialParametrization.of_zeroLocus _ (by rw [coordinates_image_subgroup]; exact hK.1)
      (by rw [coordinates_image_subgroup]; exact hK.2)
  have hclose (K : Subgroup (ComplexGL n))
      (hK : PolynomialParametrization (K : Set (ComplexGL n))) : property K := by
    have h := algebraic_closure_of_parametrization _ hK K.one_mem (fun x hx => K.inv_mem hx)
    rw [Subgroup.closure_eq] at h
    exact h
  haveI : Nonempty B := ⟨⟨⊥, bot_le, hclose ⊥ (by
    simpa only [Subgroup.coe_bot] using PolynomialParametrization.one n)⟩⟩
  let I (K : B) := MvPolynomial.vanishingIdeal ℂ (Set.range fun g : K.val => coordinates g.val)
  obtain ⟨K, hK⟩ := minimal_prime_ideal_in_range I (fun K => K.property.2.2)
  have hmax (L : B) (hle : K.val ≤ L.val) : K.val = L.val := by
    have hI : I L = I K := hK L (MvPolynomial.vanishingIdeal_anti_mono
      (fun _ ⟨k, hk⟩ => ⟨⟨k.val, hle k.property⟩, hk⟩))
    apply le_antisymm hle
    have hHull : algebraicHull K.val ≤ K.val :=
      algebraicHull_le_of_equations le_rfl K.property.2.1
    intro x hx
    apply hHull
    intro p hp
    have hm : p ∈ I K := by
      rintro _ ⟨k, rfl⟩
      exact hp k
    have hm' : p ∈ I L := hI.symm ▸ hm
    exact hm' (coordinates x) ⟨⟨x, hx⟩, rfl⟩
  have hJoin (i : α) : property (K.val ⊔ A i) := by
    let S := (K.val : Set (ComplexGL n)) * (A i : Set (ComplexGL n)) * (K.val : Set (ComplexGL n))
    have hS : Subgroup.closure S = K.val ⊔ A i := by
      apply le_antisymm
      · apply (Subgroup.closure_le _).mpr
        rintro x ⟨ab, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
        exact (K.val ⊔ A i).mul_mem ((K.val ⊔ A i).mul_mem ((show K.val ≤ K.val ⊔ A i from le_sup_left) ha)
          ((show A i ≤ K.val ⊔ A i from le_sup_right) hb))
          ((show K.val ≤ K.val ⊔ A i from le_sup_left) hc)
      · apply sup_le
        · intro x hx
          apply Subgroup.subset_closure
          exact ⟨x, ⟨x, hx, 1, (A i).one_mem, mul_one _⟩, 1, K.val.one_mem, mul_one _⟩
        · intro x hx
          apply Subgroup.subset_closure
          exact ⟨x, ⟨1, K.val.one_mem, x, hx, one_mul _⟩, 1, K.val.one_mem, mul_one _⟩
    rw [← hS]
    apply algebraic_closure_of_parametrization _ (((hparam K.property.2).mul (hA i)).mul (hparam K.property.2))
    · exact ⟨1, ⟨1, K.val.one_mem, 1, (A i).one_mem, mul_one _⟩, 1, K.val.one_mem, mul_one _⟩
    · rintro x ⟨ab, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
      exact ⟨c⁻¹ * b⁻¹, ⟨c⁻¹, K.val.inv_mem hc, b⁻¹, (A i).inv_mem hb, rfl⟩,
        a⁻¹, K.val.inv_mem ha, by simp [mul_inv_rev, mul_assoc]⟩
  have hDK : D ≤ K.val := by
    apply iSup_le
    intro i
    let L : B := ⟨K.val ⊔ A i, sup_le K.property.1 (le_iSup A i), hJoin i⟩
    have he := hmax L le_sup_left
    exact he.symm ▸ (show A i ≤ L.val from le_sup_right)
  have he : D = K.val := le_antisymm hDK K.property.1
  change property D
  rw [he]
  exact K.property.2

private def cocharacters {r : ℕ} (G : Subgroup (ComplexGL r)) :=
  {a : ℂˣ →* G // IsPolynomialCocharacter a}

private def cocharacterSubgroup {r : ℕ} (G : Subgroup (ComplexGL r)) : Subgroup G :=
  ⨆ a : cocharacters G, a.val.range

private theorem cocharacterSubgroup_map {r : ℕ} (G : Subgroup (ComplexGL r)) {D : Type*}
    [Group D] (k : G →* D) :
    (cocharacterSubgroup G).map k = ⨆ a : cocharacters G, (k.comp a.val).range := by
  change (⨆ a : cocharacters G, a.val.range).map k = _
  rw [Subgroup.map_iSup]
  exact iSup_congr (fun a => MonoidHom.map_range k a.val)

private theorem cocharacterSubgroup_map_isPolynomialZeroLocus {r : ℕ} (G : Subgroup (ComplexGL r)) :
    IsPolynomialZeroLocus (Set.range fun g : (cocharacterSubgroup G).map G.subtype =>
      coordinates g.val) := by
  have he := cocharacterSubgroup_map G G.subtype
  have hparam (a : cocharacters G) :
      PolynomialParametrization (Set.range (G.subtype.comp a.val)) := by
    choose p hp using a.property
    exact PolynomialParametrization.of_torus _ p hp
  have hz := (algebraic_iSup_of_parametrization
    (fun a : cocharacters G => (G.subtype.comp a.val).range) hparam).1
  exact he.symm ▸ hz

private theorem cocharacterSubgroup_isPolynomialZeroLocus {r : ℕ} (G : Subgroup (ComplexGL r)) :
    IsPolynomialZeroLocus (Set.range fun k : cocharacterSubgroup G => coordinates k.val.val) := by
  let K := cocharacterSubgroup G
  let J := K.map G.subtype
  let e : K ≃* J := Subgroup.equivMapOfInjective K G.subtype Subtype.val_injective
  convert cocharacterSubgroup_map_isPolynomialZeroLocus G using 1
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨e k, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨e.symm j, congrArg (fun x : J => coordinates x.val) (e.apply_symm_apply j)⟩

private theorem algebraic_of_finite_index_cocharacters {r n : ℕ} {G : Subgroup (ComplexGL r)}
    {H : Subgroup (ComplexGL n)} (f : G →* H)
    (hG : IsPolynomialZeroLocus (Set.range fun g : G => coordinates g.val)) (hf : IsHolomorphic f)
    (s : Finset G) (hs : ∀ a ∈ s, a ∉ cocharacterSubgroup G)
    (hcover : ∀ g : G, g ∉ cocharacterSubgroup G → ∃ a ∈ s, a⁻¹ * g ∈ cocharacterSubgroup G) :
    IsAlgebraic f := by
  classical
  let K := cocharacterSubgroup G
  have hsource := cocharacterSubgroup_map_isPolynomialZeroLocus G
  have htarget := algebraic_iSup_of_parametrization
    (fun a : cocharacters G => ((matrixGraph f).comp a.val).range)
    (fun a => matrixGraph_cocharacter f hf a.val a.property)
  rw [← cocharacterSubgroup_map G (matrixGraph f)] at htarget
  let J := K.map G.subtype
  let e : K ≃* J := Subgroup.equivMapOfInjective K G.subtype Subtype.val_injective
  have heval (k : K) : (e k).val = k.val.val := rfl
  let fJ : J →* H := f.comp (K.subtype.comp e.symm.toMonoidHom)
  have hgraph : (Set.range fun j : J => coordinates (matrixGraph fJ j)) =
      Set.range fun j : K.map (matrixGraph f) => coordinates j.val := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨⟨matrixGraph fJ j, ?_⟩, rfl⟩
      exact ⟨(e.symm j).val, (e.symm j).property, congrArg
        (fun x : ComplexGL r => blockGL (x, (fJ j).val))
        (congrArg Subtype.val (e.apply_symm_apply j))⟩
    · rintro ⟨⟨x, ⟨g, hg, rfl⟩⟩, rfl⟩
      refine ⟨e ⟨g, hg⟩, ?_⟩
      change coordinates (blockGL ((e ⟨g, hg⟩).val,
        (f (e.symm (e ⟨g, hg⟩))).val)) = coordinates (blockGL (g.val, (f g).val))
      rw [e.symm_apply_apply, heval]
  have hK := cocharacterSubgroup_isPolynomialZeroLocus G
  rw [← hgraph] at htarget
  have halg := algebraic_of_prime_closed_graph fJ hsource htarget.1 htarget.2
  apply algebraic_of_finite_cosets f hG K hK s hs hcover
  intro i
  obtain ⟨p, hp⟩ := halg i
  refine ⟨p, fun k => ?_⟩
  have hh := hp (e k)
  change eval (coordinates (e k).val) p = coordinates (f (e.symm (e k))).val i at hh
  rw [e.symm_apply_apply, heval] at hh
  exact hh

private theorem coset_representatives_of_finite_quotient {D : Type*} [Group D]
    (K : Subgroup D) [Finite (D ⧸ K)] :
    ∃ s : Finset D, (∀ a ∈ s, a ∉ K) ∧
      (∀ g : D, g ∉ K → ∃ a ∈ s, a⁻¹ * g ∈ K) := by
  classical
  letI : Fintype (D ⧸ K) := Fintype.ofFinite _
  let mk : D → D ⧸ K := QuotientGroup.mk
  choose rep hrep using (show Function.Surjective mk from QuotientGroup.mk_surjective)
  let s := (Finset.univ.image rep).filter (fun a => a ∉ K)
  refine ⟨s, fun a ha => (Finset.mem_filter.mp ha).2, ?_⟩
  intro g hg
  let a := rep (mk g)
  have ha : a⁻¹ * g ∈ K := QuotientGroup.eq.mp (hrep (mk g))
  have hn : a ∉ K := by
    intro h
    exact hg (by simpa using K.mul_mem h ha)
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨mk g, Finset.mem_univ _, rfl⟩, hn⟩, ha⟩

private theorem mvPolynomial_avoid_countable {ι : Type*} [Countable ι] (d : ℕ)
    (p : ι → MvPolynomial (Fin d) ℂ) (hp : ∀ i, p i ≠ 0) :
    ∃ x : Fin d → ℂ, ∀ i, eval x (p i) ≠ 0 := by
  classical
  induction d with
  | zero =>
    let x : Fin 0 → ℂ := Fin.elim0
    have hinj : Function.Injective (aeval x : MvPolynomial (Fin 0) ℂ →ₐ[ℂ] ℂ) :=
      aeval_injective_iff_of_isEmpty.mpr (by simpa using Function.injective_id)
    refine ⟨x, fun i hz => hp i (hinj ?_)⟩
    rw [map_zero]
    exact hz
  | succ d ih =>
    have hn (i : ι) : finSuccEquiv ℂ d (p i) ≠ 0 := fun h =>
      hp i ((finSuccEquiv ℂ d).injective (by simpa only [map_zero] using h))
    have hc (i : ι) : ∃ k, (finSuccEquiv ℂ d (p i)).coeff k ≠ 0 := by
      by_contra! he
      exact hn i (Polynomial.ext (by simpa only [Polynomial.coeff_zero] using he))
    choose k hk using hc
    obtain ⟨x, hx⟩ := ih (fun i => (finSuccEquiv ℂ d (p i)).coeff (k i)) hk
    let q (i : ι) := Polynomial.map (eval x) (finSuccEquiv ℂ d (p i))
    have hq (i : ι) : q i ≠ 0 := by
      intro he
      apply hx i
      rw [← Polynomial.coeff_map]
      change (q i).coeff (k i) = 0
      rw [he, Polynomial.coeff_zero]
    have hroots : (⋃ i, {y : ℂ | (q i).IsRoot y}).Countable :=
      Set.countable_iUnion fun i => (Polynomial.finite_setOfPred_isRoot (hq i)).countable
    haveI : Uncountable ℂ := Complex.ofReal_injective.uncountable
    have huniv : (⋃ i, {y : ℂ | (q i).IsRoot y}) ≠ Set.univ := fun h =>
      Set.not_countable_univ (h ▸ hroots)
    obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr huniv
    refine ⟨Fin.cases y x, fun i hz => hy (Set.mem_iUnion.mpr ⟨i, ?_⟩)⟩
    exact (eval_eq_eval_mv_eval' x y (p i)).symm.trans hz

private theorem prime_zeroLocus_avoid_countable {σ ι : Type*} [Finite σ] [Countable ι]
    (P : Ideal (MvPolynomial σ ℂ)) [P.IsPrime]
    (p : ι → MvPolynomial σ ℂ) (hp : ∀ i, p i ∉ P) :
    ∃ x : σ → ℂ, (∀ q ∈ P, eval x q = 0) ∧ ∀ i, eval x (p i) ≠ 0 := by
  classical
  let R := MvPolynomial σ ℂ
  let A := R ⧸ P
  let e : R →+* A := Ideal.Quotient.mk P
  obtain ⟨d, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg ℂ A
  let B := MvPolynomial (Fin d) ℂ
  letI : Algebra B A := g.toRingHom.toAlgebra
  haveI : Algebra.IsIntegral B A := ⟨hint⟩
  have hcon (i : ι) : ∃ q : B, g q ∈ Ideal.span {e (p i)} ∧ q ≠ 0 := by
    have he : e (p i) ≠ 0 := fun h => hp i (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hs : Ideal.span {e (p i)} ≠ ⊥ := by simpa
    exact (Ideal.span {e (p i)} |>.comap (algebraMap B A)).ne_bot_iff.mp
      (Ideal.IsIntegral.comap_ne_bot B hs)
  choose q hq hne using hcon
  obtain ⟨y, hy⟩ := mvPolynomial_avoid_countable d q hne
  let M : Ideal B := RingHom.ker (eval y)
  haveI : M.IsMaximal := RingHom.ker_isMaximal_of_surjective (eval y) (by
    intro c
    exact ⟨C c, eval_C c⟩)
  have hbot : RingHom.ker (algebraMap B A) = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp hg
  obtain ⟨Q, hQ, hQM⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) M
    (hbot ▸ bot_le)
  have hL : (Q.comap e).IsMaximal := Ideal.comap_isMaximal_of_surjective e Ideal.Quotient.mk_surjective
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hL
  refine ⟨x, ?_, ?_⟩
  · intro r hr
    have hh : r ∈ Q.comap e := by
      change e r ∈ Q
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr hr : e r = 0) ▸ Q.zero_mem
    exact (hx ▸ hh) x (Set.mem_singleton x)
  · intro i hi
    have hh : p i ∈ Q.comap e := by
      rw [hx]
      rintro _ rfl
      exact hi
    have hle : Ideal.span {e (p i)} ≤ Q := (Ideal.span_singleton_le_iff_mem (I := Q)).mpr hh
    have hm : q i ∈ M := hQM ▸ (show q i ∈ Q.comap (algebraMap B A) from hle (hq i))
    exact hy i hm

private theorem finite_subcover_zeroLocus {σ ι : Type*} [Finite σ] [Countable ι]
    (I : Ideal (MvPolynomial σ ℂ)) (J : ι → Ideal (MvPolynomial σ ℂ))
    (hcov : ∀ x ∈ zeroLocus ℂ I, ∃ i, x ∈ zeroLocus ℂ (J i)) :
    ∃ s : Finset ι, ∀ x ∈ zeroLocus ℂ I, ∃ i ∈ s, x ∈ zeroLocus ℂ (J i) := by
  classical
  have hcomponent (P : I.minimalPrimes) : ∃ i, J i ≤ P.val := by
    by_contra! hn
    haveI : P.val.IsPrime := P.property.1.1
    have he (i : ι) : ∃ q : MvPolynomial σ ℂ, q ∈ J i ∧ q ∉ P.val :=
      Set.not_subset.mp (hn i)
    choose q hq hnp using he
    obtain ⟨x, hx, hq'⟩ := prime_zeroLocus_avoid_countable P.val q hnp
    obtain ⟨i, hi⟩ := hcov x (fun p hp => hx p (P.property.1.2 hp))
    exact hq' i (hi (q i) (hq i))
  choose i hi using hcomponent
  letI : Fintype I.minimalPrimes := (I.finite_minimalPrimes_of_isNoetherianRing _).fintype
  refine ⟨Finset.univ.image i, ?_⟩
  intro x hx
  let M := vanishingIdeal ℂ {x}
  haveI : M.IsMaximal := inferInstanceAs (vanishingIdeal ℂ {x}).IsMaximal
  have hIM : I ≤ M := fun p hp => by
    rintro _ rfl
    exact hx p hp
  obtain ⟨P, hP, hPM⟩ := Ideal.exists_minimalPrimes_le hIM
  let P' : I.minimalPrimes := ⟨P, hP⟩
  refine ⟨i P', Finset.mem_image.mpr ⟨P', Finset.mem_univ _, rfl⟩, ?_⟩
  exact fun p hp => hPM (hi P' hp) x (Set.mem_singleton x)

set_option maxHeartbeats 500000 in
private theorem finite_index_of_countable_of_algebraic {n : ℕ} (G : Subgroup (ComplexGL n))
    (K : Subgroup G) [Countable (G ⧸ K)]
    (hG : IsPolynomialZeroLocus (Set.range fun g : G => coordinates g.val))
    (hK : IsPolynomialZeroLocus (Set.range fun k : K => coordinates k.val.val)) :
    Finite (G ⧸ K) := by
  classical
  obtain ⟨E, hE⟩ := hG
  obtain ⟨T, hT⟩ := hK
  let I : Ideal (MvPolynomial (CoordinateIndex n) ℂ) := Ideal.span E
  let mk : G → G ⧸ K := QuotientGroup.mk
  choose rep hrep using (show Function.Surjective mk from QuotientGroup.mk_surjective)
  let translate (q : G ⧸ K) := bind₁
    (productPolynomial (fun i => C (coordinates ((rep q)⁻¹ : G).val i)) X)
  let J (q : G ⧸ K) := Ideal.span (translate q '' T)
  have hI : zeroLocus ℂ I = Set.range fun g : G => coordinates g.val := by
    rw [hE]
    ext x
    change (I ≤ RingHom.ker (eval x)) ↔ _
    rw [Ideal.span_le]
    rfl
  have hJ (q : G ⧸ K) (g : G) :
      coordinates g.val ∈ zeroLocus ℂ (J q) ↔ q = mk g := by
    change (J q ≤ RingHom.ker (eval (coordinates g.val))) ↔ _
    rw [Ideal.span_le]
    conv_rhs => rw [← hrep q]
    change (∀ p ∈ translate q '' T, eval (coordinates g.val) p = 0) ↔ mk (rep q) = mk g
    have hs : (∀ p ∈ translate q '' T, eval (coordinates g.val) p = 0) ↔
        ∀ p ∈ T, eval (coordinates ((rep q)⁻¹ * g : G).val) p = 0 := by
      constructor
      · intro h p hp
        exact (eval_left_translate ((rep q)⁻¹ : G).val g.val p).symm.trans (h _ ⟨p, hp, rfl⟩)
      · rintro h _ ⟨p, hp, rfl⟩
        exact (eval_left_translate ((rep q)⁻¹ : G).val g.val p).trans (h p hp)
    rw [hs, QuotientGroup.eq]
    change coordinates ((rep q)⁻¹ * g : G).val ∈ {z | ∀ p ∈ T, eval z p = 0} ↔ _
    rw [← hT]
    exact ⟨fun ⟨k, hk⟩ => (Subtype.ext (coordinates_injective hk) : k.val = (rep q)⁻¹ * g) ▸ k.property,
      fun h => ⟨⟨_, h⟩, rfl⟩⟩
  have hcov : ∀ x ∈ zeroLocus ℂ I, ∃ q, x ∈ zeroLocus ℂ (J q) := by
    rw [hI]
    rintro _ ⟨g, rfl⟩
    exact ⟨mk g, (hJ _ _).mpr rfl⟩
  obtain ⟨s, hs⟩ := finite_subcover_zeroLocus I J hcov
  apply Finite.of_surjective (fun q : s => q.val)
  intro q
  obtain ⟨g, rfl⟩ := (show Function.Surjective mk from QuotientGroup.mk_surjective) q
  have hg : coordinates g.val ∈ zeroLocus ℂ I := by rw [hI]; exact ⟨g, rfl⟩
  obtain ⟨q, hq, hqg⟩ := hs (coordinates g.val) hg
  exact ⟨⟨q, hq⟩, (hJ _ _).mp hqg⟩

private theorem countable_quotient_of_coordinate_neighborhood {n : ℕ}
    (G : Subgroup (ComplexGL n)) (K : Subgroup G)
    (U : Set (CoordinateSpace n)) (hU : IsOpen U) (h1 : coordinates (1 : ComplexGL n) ∈ U)
    (hK : ∀ g : G, coordinates g.val ∈ U → g ∈ K) : Countable (G ⧸ K) := by
  classical
  let S := Set.range fun g : G => coordinates g.val
  let mk : G → G ⧸ K := QuotientGroup.mk
  choose rep hrep using (show Function.Surjective mk from QuotientGroup.mk_surjective)
  let P (q : G ⧸ K) := productPolynomial (fun i => C (coordinates (rep q)⁻¹.val i)) X
  let Φ (q : G ⧸ K) (x : CoordinateSpace n) (i : CoordinateIndex n) := eval x (P q i)
  let V (q : G ⧸ K) : Set S := {x | Φ q x.val ∈ U}
  have hΦ (q : G ⧸ K) (g : G) : Φ q (coordinates g.val) = coordinates ((rep q)⁻¹ * g : G).val := by
    funext i
    exact eval_productPolynomial _ _ _ _ _ (fun j => eval_C _) (fun j => eval_X j) i
  have hV (q : G ⧸ K) (g : G) (hg : Φ q (coordinates g.val) ∈ U) : q = mk g := by
    rw [hΦ] at hg
    exact (hrep q).symm.trans (QuotientGroup.eq.mpr (hK _ hg))
  have hpair : Pairwise (fun p q => Disjoint (V p) (V q)) := by
    intro p q hpq
    rw [Set.disjoint_left]
    rintro ⟨_, g, rfl⟩ hp hq
    exact hpq ((hV p g hp).trans (hV q g hq).symm)
  apply hpair.countable_of_isOpen_disjoint
  · intro q
    apply hU.preimage
    exact (continuous_pi (fun i => MvPolynomial.continuous_eval (P q i))).comp continuous_subtype_val
  · intro q
    refine ⟨⟨coordinates (rep q).val, rep q, rfl⟩, ?_⟩
    change Φ q (coordinates (rep q).val) ∈ U
    rw [hΦ, inv_mul_cancel, Subgroup.coe_one]
    exact h1

private theorem hasDerivAt_eval_of_derivation {ι : Type*}
    {z : ℂ} {γ : ℂ → ι → ℂ}
    (D : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ))
    (hγ : ∀ i, HasDerivAt (fun t => γ t i) (eval (γ z) (D (X i))) z)
    (p : MvPolynomial ι ℂ) :
    HasDerivAt (fun t : ℂ => eval (γ t) p) (eval (γ z) (D p)) z := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show C c = algebraMap ℂ (MvPolynomial ι ℂ) c from rfl, D.map_algebraMap, map_zero]
    simpa only [← MvPolynomial.C_eq_algebraMap, eval_C] using hasDerivAt_const z c
  | add p q hp hq =>
    simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp =>
    simpa only [map_mul, eval_X, D.leibniz, smul_eq_mul, map_add, mul_comm, add_comm] using
      hp.fun_mul (hγ i)

private noncomputable def matrixFieldCoordinates {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) : CoordinateIndex n → MvPolynomial (CoordinateIndex n) ℂ
  | Sum.inl (i, j) =>
    matrixProductPolynomial (fun a b => X (Sum.inl (a, b))) (fun a b => C (A a b)) i j
  | Sum.inr (i, j) =>
    matrixProductPolynomial (fun a b => C ((-A) a b)) (fun a b => X (Sum.inr (a, b))) i j

private noncomputable def matrixFieldCoordinateMap {n : ℕ} :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (CoordinateIndex n → MvPolynomial (CoordinateIndex n) ℂ) where
  toFun := matrixFieldCoordinates
  map_add' A B := by
    funext i
    rcases i with ⟨i, j⟩ | ⟨i, j⟩ <;>
      simp [matrixFieldCoordinates, matrixProductPolynomial, Matrix.add_apply,
        Matrix.neg_apply, mul_add, add_mul, Finset.sum_add_distrib, add_comm]
  map_smul' c A := by
    funext i
    change matrixFieldCoordinates (c • A) i = c • matrixFieldCoordinates A i
    rcases i with ⟨i, j⟩ | ⟨i, j⟩ <;>
      simp [matrixFieldCoordinates, matrixProductPolynomial, Matrix.smul_apply,
        Matrix.neg_apply, smul_eq_mul, smul_eq_C_mul, Finset.mul_sum,
        mul_left_comm, mul_assoc, mul_comm]

private noncomputable def matrixField {n : ℕ} :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ]
      Derivation ℂ (MvPolynomial (CoordinateIndex n) ℂ) (MvPolynomial (CoordinateIndex n) ℂ) :=
  (MvPolynomial.mkDerivationEquiv ℂ).toLinearMap.comp matrixFieldCoordinateMap

open scoped Matrix.Norms.Operator in
private theorem hasDerivAt_matrixField {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (g : ComplexGL n) (z : ℂ) (p : MvPolynomial (CoordinateIndex n) ℂ) :
    HasDerivAt (fun t : ℂ => eval (coordinates (g * matrixExpUnit (t • A))) p)
      (eval (coordinates (g * matrixExpUnit (z • A))) (matrixField A p)) z := by
  apply hasDerivAt_eval_of_derivation
  let ev (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
    (show Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ from
      ⟨⟨fun M => M i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩).toContinuousLinearMap
  have hh (i : CoordinateIndex n) :
      matrixField A (X i) = matrixFieldCoordinates A i := by
    change mkDerivation ℂ (matrixFieldCoordinates A) (X i) = _
    exact mkDerivation_X _ _ _
  intro i
  rw [hh]
  rcases i with ⟨i, j⟩ | ⟨i, j⟩
  · have hd := (ev i j).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_exp_smul_const A z).const_mul g.val)
    change HasDerivAt (fun t => (g.val * NormedSpace.exp (t • A)) i j)
      ((g.val * (NormedSpace.exp (z • A) * A)) i j) z at hd
    rw [← Matrix.mul_assoc] at hd
    have he (t : ℂ) : (g * matrixExpUnit (t • A)).val = g.val * NormedSpace.exp (t • A) := rfl
    simpa only [matrixFieldCoordinates, eval_matrixProductPolynomial, eval_X, eval_C,
      coordinates, he, ← Matrix.mul_apply] using hd
  · have hd := (ev i j).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_exp_smul_const' (-A) z).mul_const g⁻¹.val)
    change HasDerivAt (fun t => (NormedSpace.exp (t • -A) * g⁻¹.val) i j)
      (((-A * NormedSpace.exp (z • -A)) * g⁻¹.val) i j) z at hd
    rw [Matrix.mul_assoc] at hd
    have he (t : ℂ) : (g * matrixExpUnit (t • A))⁻¹.val = NormedSpace.exp (t • -A) * g⁻¹.val := by
      rw [mul_inv_rev, Units.val_mul]
      change NormedSpace.exp (-(t • A)) * _ = _
      rw [smul_neg]
    simpa only [matrixFieldCoordinates, eval_matrixProductPolynomial, eval_X, eval_C,
      coordinates, he, Matrix.mul_apply] using hd

private theorem matrixExpUnit_zero {n : ℕ} :
    matrixExpUnit (0 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  apply Units.ext
  exact NormedSpace.exp_zero

private noncomputable def matrixTangent {n : ℕ} (G : Subgroup (ComplexGL n)) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | ∀ p : MvPolynomial (CoordinateIndex n) ℂ,
    (∀ g : G, eval (coordinates g.val) p = 0) →
    eval (coordinates (1 : ComplexGL n)) (matrixField A p) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB p hp
    simp [hA p hp, hB p hp]
  smul_mem' := by
    intro c A hA p hp
    rw [map_smul, Derivation.coe_smul, Pi.smul_apply, smul_eval, hA p hp, mul_zero]

set_option maxHeartbeats 500000 in
private theorem matrixField_preserves_vanishing {n : ℕ} (G : Subgroup (ComplexGL n))
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ matrixTangent G)
    (p : MvPolynomial (CoordinateIndex n) ℂ)
    (hp : ∀ g : G, eval (coordinates g.val) p = 0) :
    ∀ g : G, eval (coordinates g.val) (matrixField A p) = 0 := by
  intro g
  let q : MvPolynomial (CoordinateIndex n) ℂ :=
    bind₁ (productPolynomial (n := n) (fun i => C (coordinates g.val i)) X) p
  have hq (x : G) : eval (coordinates x.val) q = 0 := by
    exact (eval_left_translate g.val x.val p).trans (hp (g * x))
  have h₁ := (hasDerivAt_matrixField A g.val 0 p).deriv
  have h₂ := (hasDerivAt_matrixField A (1 : ComplexGL n) 0 q).deriv
  simp only [zero_smul, matrixExpUnit_zero, mul_one, one_mul] at h₁ h₂
  have hd : (fun t : ℂ => eval (coordinates (g.val * matrixExpUnit (t • A))) p) =
      (fun t : ℂ => eval (coordinates (matrixExpUnit (t • A))) q) :=
    funext fun (t : ℂ) => (eval_left_translate g.val (matrixExpUnit (t • A)) p).symm
  rw [hd, h₂] at h₁
  have hzero : eval (coordinates (1 : ComplexGL n)) (matrixField A q) = 0 :=
    (show ∀ p : MvPolynomial (CoordinateIndex n) ℂ,
      (∀ g : G, eval (coordinates g.val) p = 0) →
      eval (coordinates (1 : ComplexGL n)) (matrixField A p) = 0 from hA) q hq
  exact h₁.symm.trans hzero

set_option maxHeartbeats 500000 in
private theorem mem_matrixTangent_iff {n : ℕ} (G : Subgroup (ComplexGL n))
    (hG : IsPolynomialZeroLocus (Set.range fun g : G => coordinates g.val))
    (A : Matrix (Fin n) (Fin n) ℂ) :
    A ∈ matrixTangent G ↔ ∀ z : ℂ, matrixExpUnit (z • A) ∈ G := by
  constructor
  · intro hA z
    have hm : matrixExpUnit (z • A) ∈ algebraicHull G := by
      change ∀ p : MvPolynomial (CoordinateIndex n) ℂ,
        (∀ g : G, eval (coordinates g.val) p = 0) →
        eval (coordinates (matrixExpUnit (z • A))) p = 0
      intro p hp
      let P (p : MvPolynomial (CoordinateIndex n) ℂ) (t : ℂ) :=
        eval (coordinates (matrixExpUnit (t • A))) p
      have hd (p : MvPolynomial (CoordinateIndex n) ℂ) : deriv (P p) = P (matrixField A p) := by
        funext t
        simpa only [P, one_mul] using (hasDerivAt_matrixField A 1 t p).deriv
      have ha (t : ℂ) : AnalyticAt ℂ (P p) t :=
        (Complex.analyticOnNhd_univ_iff_differentiable.mpr
          (differentiable_eval _ (exp_line_coordinate_differentiable A) p)) _ trivial
      have hz (k : ℕ) : ∀ p : MvPolynomial (CoordinateIndex n) ℂ,
          (∀ g : G, eval (coordinates g.val) p = 0) → iteratedDeriv k (P p) 0 = 0 := by
        induction k with
        | zero =>
          intro p hp
          simpa only [iteratedDeriv_zero, id_eq, P, zero_smul, matrixExpUnit_zero, Subgroup.coe_one] using hp 1
        | succ k ih =>
          intro p hp
          rw [iteratedDeriv_succ', hd]
          exact ih _ (matrixField_preserves_vanishing G hA p hp)
      have ht : analyticOrderAt (P p) 0 = ⊤ := by
        apply ENat.eq_of_forall_natCast_le_iff
        intro k
        simp only [le_top, iff_true]
        exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha 0)).mpr (fun j _ => hz j p hp)
      exact congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 ha).mp ht) z
    exact algebraicHull_le_of_equations (le_refl G) hG hm
  · intro hA p hp
    have he : (fun z : ℂ => eval (coordinates (matrixExpUnit (z • A))) p) = (fun _ : ℂ => 0) := by
      funext z
      let g : G := ⟨matrixExpUnit (z • A), hA z⟩
      change eval (coordinates g.val) p = 0
      exact hp g
    have h := (hasDerivAt_matrixField A (1 : ComplexGL n) 0 p).deriv
    simp only [one_mul, zero_smul, matrixExpUnit_zero] at h
    rw [he, deriv_const] at h
    exact h.symm

private noncomputable def binomialMatrixPolynomial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) : Polynomial ℂ :=
  ∑ k ∈ Finset.range n,
    Polynomial.C ((A ^ k) i j / (k.factorial : ℂ)) * descPochhammer ℂ k

private theorem eval_binomialMatrixPolynomial_nat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A ^ n = 0) (m : ℕ) (i j : Fin n) :
    (binomialMatrixPolynomial A i j).eval (m : ℂ) = ((A + 1) ^ m) i j := by
  classical
  let a (k : ℕ) : ℂ := (A ^ k) i j * (m.choose k : ℂ)
  have hlarge (k : ℕ) (hk : n ≤ k) : a k = 0 := by
    have h : A ^ k = 0 := pow_eq_zero_of_le hk hA
    simp [a, h]
  have hsmall (k : ℕ) (hk : m < k) : a k = 0 := by
    simp [a, Nat.choose_eq_zero_of_lt hk]
  have hsum : ∑ k ∈ Finset.range n, a k = ∑ k ∈ Finset.range (m + 1), a k := by
    rcases le_total n (m + 1) with h | h
    · apply Finset.sum_subset (Finset.range_mono h)
      intro k _ hk
      exact hlarge k (by simpa only [Finset.mem_range, not_lt] using hk)
    · symm
      apply Finset.sum_subset (Finset.range_mono h)
      intro k _ hk
      exact hsmall k (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (by simpa only [Finset.mem_range, not_lt] using hk))
  calc
    _ = ∑ k ∈ Finset.range n, a k := by
      simp only [binomialMatrixPolynomial, Polynomial.eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C, a, Nat.cast_choose_eq_descPochhammer_div ℂ]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ k ∈ Finset.range (m + 1), a k := hsum
    _ = _ := by
      rw [(Commute.one_right A).add_pow]
      rw [Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [one_pow, mul_one]
      rw [← Nat.cast_comm, ← nsmul_eq_mul]
      simp [a, mul_comm]

private theorem isUnipotent_inv {n : ℕ} (g : ComplexGL n) (hg : IsUnipotent g) :
    IsUnipotent g⁻¹ := by
  change (g⁻¹.val - 1) ^ n = 0
  change (g.val - 1) ^ n = 0 at hg
  have he : g⁻¹.val - 1 = -(g⁻¹.val * (g.val - 1)) := by
    rw [mul_sub, Units.inv_mul, mul_one, neg_sub]
  have hc : Commute g⁻¹.val (g.val - 1) := by
    apply Commute.sub_right _ (Commute.one_right _)
    change g⁻¹.val * g.val = g.val * g⁻¹.val
    rw [Units.inv_mul, Units.mul_inv]
  rw [he, neg_pow, hc.mul_pow, hg, mul_zero, mul_zero]

private theorem isConnected_of_unipotent_algebraic {n : ℕ} (G : Subgroup (ComplexGL n))
    (hG : IsPolynomialZeroLocus (Set.range fun g : G => coordinates g.val))
    (hu : ∀ g : G, IsUnipotent g.val) :
    IsConnected (Set.range fun g : G => coordinates g.val) := by
  classical
  let Q (g : G) : CoordinateIndex n → Polynomial ℂ :=
    Sum.elim (fun (i,j) => binomialMatrixPolynomial (g.val.val - 1) i j)
      (fun (i,j) => binomialMatrixPolynomial (g.val⁻¹.val - 1) i j)
  let F (g : G) (z : ℂ) (i : CoordinateIndex n) := (Q g i).eval z
  have hNat (g : G) (m : ℕ) : F g m = coordinates (g ^ m).val := by
    funext i
    rcases i with ⟨i,j⟩ | ⟨i,j⟩
    · simp only [F, Q, Sum.elim_inl, eval_binomialMatrixPolynomial_nat _ (hu g),
        sub_add_cancel, coordinates, Subgroup.coe_pow, Units.val_pow_eq_pow_val]
    · simp only [F, Q, Sum.elim_inr, eval_binomialMatrixPolynomial_nat _ (isUnipotent_inv _ (hu g)),
        sub_add_cancel, coordinates, Subgroup.coe_pow, ← inv_pow, Units.val_pow_eq_pow_val]
  obtain ⟨E, hE⟩ := hG
  have hmem (g : G) (z : ℂ) : F g z ∈ Set.range fun g : G => coordinates g.val := by
    rw [hE]
    intro p hp
    let R : Polynomial ℂ := aeval (Q g) p
    have hEval (w : ℂ) : R.eval w = eval (F g w) p := by
      change ((Polynomial.aeval w).comp (aeval (Q g))) p = _
      rw [comp_aeval]
      rfl
    have hzero : R = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
      rintro _ ⟨m, rfl⟩
      change R.eval (m : ℂ) = 0
      rw [hEval, hNat]
      have H : coordinates (g ^ m).val ∈ Set.range (fun g : G => coordinates g.val) := ⟨g ^ m, rfl⟩
      rw [hE] at H
      exact H p hp
    rw [← hEval, hzero, Polynomial.eval_zero]
  have hset : (Set.range fun g : G => coordinates g.val) = ⋃ g : G, Set.range (F g) := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact Set.mem_iUnion.mpr ⟨g, ⟨1, by simpa only [Nat.cast_one, pow_one] using hNat g 1⟩⟩
    · rintro hx
      obtain ⟨g, z, rfl⟩ := Set.mem_iUnion.mp hx
      exact hmem g z
  refine ⟨⟨_, ⟨1, rfl⟩⟩, ?_⟩
  rw [hset]
  apply isPreconnected_iUnion
  · refine ⟨coordinates (1 : ComplexGL n), Set.mem_iInter.mpr fun g => ⟨0, ?_⟩⟩
    simpa only [Nat.cast_zero, pow_zero, Subgroup.coe_one] using hNat g 0
  · intro g
    rw [← Set.image_univ]
    exact isPreconnected_univ.image _ ((continuous_pi fun i => (Q g i).continuous).continuousOn)

private theorem matrixTangent_conjugates {n : ℕ} (G : Subgroup (ComplexGL n))
    (hG : IsPolynomialZeroLocus (Set.range fun g : G => coordinates g.val))
    (g : G) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ matrixTangent G) :
    g.val.val * A * g.val⁻¹.val ∈ matrixTangent G := by
  apply (mem_matrixTangent_iff G hG _).mpr
  intro z
  have h : matrixExpUnit (z • (g.val.val * A * g.val⁻¹.val)) =
      g.val * matrixExpUnit (z • A) * g.val⁻¹ := by
    rw [matrixExpUnit_conj]
    congr 1
    rw [← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm]
  rw [h]
  exact G.mul_mem (G.mul_mem g.property ((mem_matrixTangent_iff G hG A).mp hA z))
    (G.inv_mem g.property)

private theorem expGenerated_matrixTangent_le {n : ℕ} (G : Subgroup (ComplexGL n))
    (hG : IsPolynomialZeroLocus (Set.range fun g : G => coordinates g.val)) :
    expGenerated (matrixTangent G) ≤ G := by
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨A, hA, rfl⟩
  change matrixExpUnit A ∈ G
  simpa only [one_smul] using (mem_matrixTangent_iff G hG A).mp hA 1

section

private theorem finite_rational_weights {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    ∃ d : ℕ, d ≠ 0 ∧ ∃ w : ι → ℤ, ∀ i, (w i : ℚ) = (d : ℚ) * q i := by
  classical
  let d := ∏ i, (q i).den
  let w (i : ι) := ((∏ j ∈ Finset.univ.erase i, (q j).den : ℕ) : ℤ) * (q i).num
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (q i).den_nz)
  refine ⟨d, hd, w, fun i => ?_⟩
  have he : (d : ℚ) = ((q i).den : ℚ) * (↑(∏ j ∈ Finset.univ.erase i, (q j).den : ℕ) : ℚ) := by
    norm_cast
    exact (Finset.mul_prod_erase _ (fun j => (q j).den) (Finset.mem_univ i)).symm
  simp only [w, Int.cast_mul, Int.cast_natCast, he]
  rw [mul_comm ((q i).den : ℚ), mul_assoc, mul_comm ((q i).den : ℚ), Rat.mul_den_eq_num]

private theorem eigenvalues_eq_zero_of_integer_weight_pairing {ι : Type*} [Fintype ι]
    (eigenvalues : ι → ℂ) (E : Submodule ℚ ℂ) (e : ι → E) (he : ∀ i, (e i).val = eigenvalues i)
    (h : ∀ (f : E →ₗ[ℚ] ℚ) (d : ℕ) (w : ι → ℤ), d ≠ 0 →
      (∀ i, (w i : ℚ) = (d : ℚ) * f (e i)) → ∑ i, (w i : ℂ) * eigenvalues i = 0) :
    ∀ i, eigenvalues i = 0 := by
  classical
  have hz (f : E →ₗ[ℚ] ℚ) (i : ι) : f (e i) = 0 := by
    obtain ⟨d, hd, w, hw⟩ := finite_rational_weights (fun i => f (e i))
    have hsum : ∑ i, (w i : ℚ) • e i = 0 := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def, Rat.cast_intCast,
        he, Submodule.coe_zero] using h f d w hd hw
    have hs := congrArg f hsum
    simp only [map_sum, map_smul, smul_eq_mul, map_zero, hw, mul_assoc, ← Finset.mul_sum] at hs
    have hsq := (mul_eq_zero.mp hs).resolve_left (Nat.cast_ne_zero.mpr hd)
    exact mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (f (e j)))).mp hsq i
        (Finset.mem_univ _))
  intro i
  by_contra hi
  have hne : e i ≠ 0 := fun h0 => hi (by rw [← he, h0]; rfl)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ hne
  exact zero_ne_one ((hz f i).symm.trans hf)

end

section

open Polynomial Module

private def entireFunctions : Submodule ℂ (ℂ → ℂ) where
  carrier := {F | Differentiable ℂ F}
  zero_mem' := differentiable_const _
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

private noncomputable def entireDerivative : Module.End ℂ entireFunctions where
  toFun f := ⟨deriv f.val, fun z => ((Complex.analyticOnNhd_univ_iff_differentiable.mpr f.property).deriv z trivial).differentiableAt⟩
  map_add' f g := by
    ext z
    exact deriv_add (f.property z) (g.property z)
  map_smul' c f := by
    ext z
    exact deriv_const_mul c (f.property z)

private noncomputable def exponentialPolynomial (μ : ℂ) (p : ℂ[X]) : entireFunctions :=
  ⟨fun z => p.eval z * Complex.exp (μ * z), p.differentiable.mul
    (Complex.differentiable_exp.comp (differentiable_id.const_mul μ))⟩

private theorem entireDerivative_shift_apply (μ : ℂ) (p : ℂ[X]) :
    (entireDerivative - μ • 1) (exponentialPolynomial μ p) =
      exponentialPolynomial μ p.derivative := by
  ext z
  change deriv (fun t => p.eval t * Complex.exp (μ * t)) z -
    μ * (p.eval z * Complex.exp (μ * z)) = p.derivative.eval z * Complex.exp (μ * z)
  have hz : HasDerivAt (fun t => Complex.exp (μ * t)) (Complex.exp (μ * z) * μ) z :=
    (Complex.hasDerivAt_exp (μ * z)).comp z (by
      simpa using (hasDerivAt_id z).const_mul μ)
  rw [((p.hasDerivAt z).fun_mul hz).deriv]
  ring

private theorem entireDerivative_shift_pow_apply (μ : ℂ) (p : ℂ[X]) (k : ℕ) :
    ((entireDerivative - μ • 1) ^ k) (exponentialPolynomial μ p) =
      exponentialPolynomial μ ((derivative^[k]) p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, entireDerivative_shift_apply,
      Function.iterate_succ_apply']

private theorem exponential_polynomial_independent (s : Finset ℂ) (p : ℂ → ℂ[X])
    (h : ∀ z : ℂ, ∑ μ ∈ s, (p μ).eval z * Complex.exp (μ * z) = 0) :
    ∀ μ ∈ s, p μ = 0 := by
  let v (μ : ℂ) := exponentialPolynomial μ (p μ)
  have hs : (∑ μ ∈ s, v μ) = 0 := by
    ext z
    simpa [v, exponentialPolynomial, Submodule.coe_sum] using h z
  have hv (μ : ℂ) : v μ ∈ entireDerivative.genEigenspace μ ⊤ := by
    rw [Module.End.mem_genEigenspace_top]
    refine ⟨(p μ).natDegree + 1, ?_⟩
    rw [LinearMap.mem_ker, entireDerivative_shift_pow_apply,
      iterate_derivative_eq_zero (Nat.lt_succ_self _)]
    ext z
    simp [exponentialPolynomial]
  have hi := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    (entireDerivative.independent_genEigenspace ⊤) s v (fun μ _ => hv μ) hs
  intro μ hμ
  apply Polynomial.funext
  intro z
  have hz := congrArg (fun f : entireFunctions => f.val z) (hi μ hμ)
  change (p μ).eval z * Complex.exp (μ * z) = 0 at hz
  simpa only [Polynomial.eval_zero] using (mul_eq_zero.mp hz).resolve_right (Complex.exp_ne_zero _)

end

section

open OMA.S_mo_288517
open scoped Matrix.Norms.Operator

private theorem exp_smul_of_pow_eq_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (h : A ^ m = 0) (z : ℂ) :
    NormedSpace.exp (z • A) = ∑ k ∈ Finset.range m, ((k.factorial : ℂ)⁻¹ * z ^ k) • A ^ k := by
  simp only [NormedSpace.exp_eq_tsum ℂ]
  rw [tsum_eq_sum (s := Finset.range m)]
  · simp only [smul_pow, smul_smul]
  · intro k hk
    rw [smul_pow, pow_eq_zero_of_le (by simpa only [Finset.mem_range, not_lt] using hk) h, smul_zero, smul_zero]

private noncomputable def nilpotentExpPolynomial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (m : ℕ) (i j : Fin n) : Polynomial ℂ :=
  ∑ k ∈ Finset.range m, Polynomial.C ((k.factorial : ℂ)⁻¹ * (A ^ k) i j) * Polynomial.X ^ k

private theorem eval_nilpotentExpPolynomial {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (h : A ^ m = 0) (z : ℂ) (i j : Fin n) :
    (nilpotentExpPolynomial A m i j).eval z = NormedSpace.exp (z • A) i j := by
  rw [exp_smul_of_pow_eq_zero A h, Matrix.sum_apply]
  simp only [nilpotentExpPolynomial, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

end

section

open scoped Matrix.Norms.Operator

private noncomputable def exponentialEvaluation (t : ℂ) (χ : Multiplicative ℂ →* ℂ) :
    AddMonoidAlgebra (Polynomial ℂ) ℂ →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.liftNCAlgHom (Polynomial.aeval t) χ (fun _ _ => Commute.all _ _)

private noncomputable def exponentialFrequency (f : ℂ →+ ℂ) (z : ℂ) :
    Multiplicative ℂ →* ℂ where
  toFun μ := Complex.exp (f μ.toAdd * z)
  map_one' := by simp
  map_mul' a b := by
    change Complex.exp (f (a.toAdd + b.toAdd) * z) = _
    rw [map_add, add_mul, Complex.exp_add]

private theorem exponentialEvaluation_single (t : ℂ) (χ : Multiplicative ℂ →* ℂ)
    (μ : ℂ) (q : Polynomial ℂ) :
    exponentialEvaluation t χ (AddMonoidAlgebra.single μ q) =
      q.eval t * χ (Multiplicative.ofAdd μ) := by
  simp [exponentialEvaluation, AddMonoidAlgebra.liftNC_single]

private theorem exponentialEvaluation_eq_zero {Q : AddMonoidAlgebra (Polynomial ℂ) ℂ}
    (h : ∀ z, exponentialEvaluation z (exponentialFrequency (AddMonoidHom.id ℂ) z) Q = 0) :
    Q = 0 := by
  classical
  have he (z : ℂ) :
      exponentialEvaluation z (exponentialFrequency (AddMonoidHom.id ℂ) z) Q =
        ∑ μ ∈ Q.coeff.support, (Q.coeff μ).eval z * Complex.exp (μ * z) := by
    simp [exponentialEvaluation, exponentialFrequency, AddMonoidAlgebra.liftNC, Finsupp.sum]
  have hz := exponential_polynomial_independent Q.coeff.support Q.coeff (fun z => he z ▸ h z)
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro μ
  change Q.coeff μ = 0
  by_cases hm : μ ∈ Q.coeff.support
  · simpa using hz μ hm
  · simpa using (Finsupp.notMem_support_iff.mp hm)

private noncomputable def jordanModel {n : ℕ} (P : ComplexGL n)
    (N : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (eigs : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) (AddMonoidAlgebra (Polynomial ℂ) ℂ) :=
  let R := AddMonoidAlgebra (Polynomial ℂ) ℂ
  (P.val.map (algebraMap ℂ R) *
    Matrix.of (fun i j => AddMonoidAlgebra.single (eigs j) (nilpotentExpPolynomial N m i j))) *
      P⁻¹.val.map (algebraMap ℂ R)

private theorem expEvaluation_jordanModel {n m : ℕ} (P : ComplexGL n)
    (N : Matrix (Fin n) (Fin n) ℂ) (hN : N ^ m = 0) (eigs : Fin n → ℂ)
    (t : ℂ) (χ : Multiplicative ℂ →* ℂ) :
    (jordanModel P N m eigs).map (exponentialEvaluation t χ) =
      P.val * (NormedSpace.exp (t • N) * Matrix.diagonal (fun j => χ (Multiplicative.ofAdd (eigs j)))) *
        P⁻¹.val := by
  classical
  have hmap (B : Matrix (Fin n) (Fin n) ℂ) :
      (B.map (algebraMap ℂ (AddMonoidAlgebra (Polynomial ℂ) ℂ))).map
        (exponentialEvaluation t χ) = B := by
    ext i j
    exact (exponentialEvaluation t χ).commutes (B i j)
  simp only [jordanModel, Matrix.map_mul (f := exponentialEvaluation t χ), hmap]
  congr 2
  ext i j
  simp [Matrix.mul_diagonal, exponentialEvaluation_single, eval_nilpotentExpPolynomial N hN]

private theorem matrixExp_diagonal {n : ℕ} (eigs : Fin n → ℂ) (z : ℂ) :
    NormedSpace.exp (z • Matrix.diagonal eigs) =
      Matrix.diagonal (fun j => Complex.exp (eigs j * z)) := by
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  simp [Complex.exp_eq_exp_ℂ, mul_comm]

private theorem exp_jordan_of_commute {n : ℕ} (P : ComplexGL n)
    (N : Matrix (Fin n) (Fin n) ℂ) (eigs : Fin n → ℂ)
    (hc : Commute N (Matrix.diagonal eigs)) (z : ℂ) :
    NormedSpace.exp (z • (P.val * (N + Matrix.diagonal eigs) * P⁻¹.val)) =
      P.val * (NormedSpace.exp (z • N) * Matrix.diagonal (fun j => Complex.exp (eigs j * z))) *
        P⁻¹.val := by
  rw [← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm, Matrix.exp_units_conj,
    smul_add, Matrix.exp_add_of_commute _ _ ((hc.smul_left z).smul_right z), matrixExp_diagonal]

private theorem matrixTangent_diagonal_transfer {n : ℕ} (G : Subgroup (ComplexGL n))
    (hG : IsPolynomialZeroLocus (Set.range fun g : G => coordinates g.val))
    (P : ComplexGL n) (N : Matrix (Fin n) (Fin n) ℂ) (eigs : Fin n → ℂ)
    (hN : IsNilpotent N) (hc : Commute N (Matrix.diagonal eigs))
    (hA : P.val * (N + Matrix.diagonal eigs) * P⁻¹.val ∈ matrixTangent G)
    (f : ℂ →+ ℂ) :
    P.val * Matrix.diagonal (fun j => f (eigs j)) * P⁻¹.val ∈ matrixTangent G := by
  classical
  obtain ⟨m, hm⟩ := hN
  let model : CoordinateIndex n → AddMonoidAlgebra (Polynomial ℂ) ℂ :=
    Sum.elim (fun (i,j) => jordanModel P N m eigs i j)
      (fun (i,j) => jordanModel P (-N) m (-eigs) i j)
  have hm' : (-N) ^ m = 0 := by rw [neg_pow, hm, mul_zero]
  have hn : -(P.val * (N + Matrix.diagonal eigs) * P⁻¹.val) =
      P.val * (-N + Matrix.diagonal (-eigs)) * P⁻¹.val := by
    have hd : Matrix.diagonal (-eigs) = -Matrix.diagonal eigs :=
      (Matrix.diagonal_neg eigs).symm
    simp only [hd, ← neg_add, mul_neg, neg_mul]
  have hc' : Commute (-N) (Matrix.diagonal (-eigs)) := by
    rw [show Matrix.diagonal (-eigs) = -Matrix.diagonal eigs from
      (Matrix.diagonal_neg eigs).symm]
    exact hc.neg_left.neg_right
  have hn' : -(P.val * Matrix.diagonal (fun j => f (eigs j)) * P⁻¹.val) =
      P.val * Matrix.diagonal (fun j => f (-eigs j)) * P⁻¹.val := by
    rw [← neg_mul, ← mul_neg, Matrix.diagonal_neg]
    simp only [map_neg]
  have hspec (z : ℂ) (i : CoordinateIndex n) :
      exponentialEvaluation z (exponentialFrequency (AddMonoidHom.id ℂ) z) (model i) =
        coordinates (matrixExpUnit (z • (P.val * (N + Matrix.diagonal eigs) * P⁻¹.val))) i := by
    rcases i with ⟨i,j⟩ | ⟨i,j⟩
    · dsimp only [model, Sum.elim_inl, Sum.elim_inr]
      change (jordanModel P N m eigs).map (exponentialEvaluation z (exponentialFrequency (AddMonoidHom.id ℂ) z)) i j =
        (matrixExpUnit (z • (P.val * (N + Matrix.diagonal eigs) * P⁻¹.val))).val i j
      simp only [matrixExpUnit]
      rw [expEvaluation_jordanModel _ _ hm, exp_jordan_of_commute _ _ _ hc]
      rfl
    · dsimp only [model, Sum.elim_inl, Sum.elim_inr]
      change (jordanModel P (-N) m (-eigs)).map (exponentialEvaluation z (exponentialFrequency (AddMonoidHom.id ℂ) z)) i j =
        (matrixExpUnit (z • (P.val * (N + Matrix.diagonal eigs) * P⁻¹.val)))⁻¹.val i j
      change _ = NormedSpace.exp (-(z • (P.val * (N + Matrix.diagonal eigs) * P⁻¹.val))) i j
      rw [expEvaluation_jordanModel _ _ hm', ← smul_neg, hn,
        exp_jordan_of_commute _ _ _ hc']
      rfl
  have hspec' (z : ℂ) (i : CoordinateIndex n) :
      exponentialEvaluation 0 (exponentialFrequency f z) (model i) =
        coordinates (matrixExpUnit (z • (P.val * Matrix.diagonal (fun j => f (eigs j)) * P⁻¹.val))) i := by
    rcases i with ⟨i,j⟩ | ⟨i,j⟩
    · dsimp only [model, Sum.elim_inl, Sum.elim_inr]
      change (jordanModel P N m eigs).map (exponentialEvaluation 0 (exponentialFrequency f z)) i j =
        (matrixExpUnit (z • (P.val * (Matrix.diagonal (fun j => f (eigs j))) * P⁻¹.val))).val i j
      simp only [matrixExpUnit]
      rw [expEvaluation_jordanModel _ _ hm, zero_smul, NormedSpace.exp_zero, one_mul,
        ← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm, Matrix.exp_units_conj, matrixExp_diagonal]
      rfl
    · dsimp only [model, Sum.elim_inl, Sum.elim_inr]
      change (jordanModel P (-N) m (-eigs)).map (exponentialEvaluation 0 (exponentialFrequency f z)) i j =
        (matrixExpUnit (z • (P.val * (Matrix.diagonal (fun j => f (eigs j))) * P⁻¹.val)))⁻¹.val i j
      change _ = NormedSpace.exp (-(z • (P.val * Matrix.diagonal (fun j => f (eigs j)) * P⁻¹.val))) i j
      rw [expEvaluation_jordanModel _ _ hm', zero_smul, NormedSpace.exp_zero, one_mul,
        ← smul_neg, hn', ← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm, Matrix.exp_units_conj,
        matrixExp_diagonal]
      rfl
  apply (mem_matrixTangent_iff G hG _).mpr
  intro z
  apply algebraicHull_le_of_equations le_rfl hG
  intro p hp
  let Q := aeval model p
  have ev (t : ℂ) (χ : Multiplicative ℂ →* ℂ) :
      exponentialEvaluation t χ Q = eval (fun i => exponentialEvaluation t χ (model i)) p := by
    change ((exponentialEvaluation t χ).comp (aeval model)) p = _
    rw [comp_aeval]
    rfl
  have hQ : Q = 0 := by
    apply exponentialEvaluation_eq_zero
    intro t
    rw [ev, funext (hspec t)]
    exact hp ⟨_, (mem_matrixTangent_iff G hG _).mp hA t⟩
  rw [← funext (hspec' z), ← ev, hQ, map_zero]

end

section

open scoped Matrix.Norms.Operator

private def matrixConjHom {n : ℕ} (P : ComplexGL n) :
    Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin n) (Fin n) ℂ where
  toFun B := P.val * B * P⁻¹.val
  map_one' := by rw [mul_one, Units.mul_inv]
  map_zero' := by simp
  map_add' X Y := by rw [mul_add, add_mul]
  map_mul' X Y := by
    simp only [mul_assoc, ← mul_assoc P⁻¹.val P.val, Units.inv_mul, one_mul]

private theorem matrixConjHom_apply {n : ℕ} (P : ComplexGL n)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    matrixConjHom P B = P.val * B * P⁻¹.val := rfl

private theorem matrixConjHom_inv {n : ℕ} (P : ComplexGL n)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    matrixConjHom P⁻¹ (matrixConjHom P B) = B := by
  simp only [matrixConjHom_apply, inv_inv, ← mul_assoc, Units.inv_mul, one_mul]
  rw [mul_assoc, Units.inv_mul, mul_one]

set_option maxHeartbeats 1000000 in
private theorem matrix_jordan_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (P : ComplexGL n) (N : Matrix (Fin n) (Fin n) ℂ) (eigs : Fin n → ℂ),
      IsNilpotent N ∧ Commute N (Matrix.diagonal eigs) ∧
      A = P.val * (N + Matrix.diagonal eigs) * P⁻¹.val := by
  classical
  let L := Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)
  obtain ⟨X, hX, S, hS, hnil, hss, he⟩ := Module.End.exists_isNilpotent_isSemisimple (f := L A)
  let E : Set (Fin n → ℂ) := ⋃ μ : ℂ, (S.eigenspace μ : Set (Fin n → ℂ))
  have hE : Submodule.span ℂ E = ⊤ := by
    simp only [E, Submodule.span_iUnion, Submodule.span_eq, hss.iSup_eigenspace_eq_top]
  let b₀ := Module.Basis.ofSpan (top_le_iff.mpr hE)
  letI := Fintype.ofFinite (((linearIndepOn_empty ℂ (id : (Fin n → ℂ) → (Fin n → ℂ))).extend (Set.empty_subset E)))
  let b : Module.Basis (Fin n) ℂ (Fin n → ℂ) :=
    b₀.reindex (Fintype.equivOfCardEq (by rw [← Module.finrank_eq_card_basis b₀, Module.finrank_fin_fun, Fintype.card_fin]))
  have hb (i : Fin n) : ∃ μ : ℂ, S (b i) = μ • b i := by
    have hh : b i ∈ E := by
      apply Module.Basis.ofSpan_subset (top_le_iff.mpr hE)
      simp only [b, Module.Basis.reindex_apply]
      exact Set.mem_range_self _
    obtain ⟨μ, hμ⟩ := Set.mem_iUnion.mp hh
    exact ⟨μ, Module.End.mem_eigenspace_iff.mp hμ⟩
  choose eigs hs using hb
  let b₁ := Pi.basisFun ℂ (Fin n)
  let e := b₁.equiv b (Equiv.refl _)
  let P : ComplexGL n :=
    (Units.mapEquiv L.toMulEquiv).symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  have hP : L P.val = e.toLinearMap := by
    exact congrArg Units.val ((Units.mapEquiv L.toMulEquiv).apply_symm_apply _)
  have hd : S * e.toLinearMap = e.toLinearMap * L (Matrix.diagonal eigs) := by
    apply b₁.ext
    intro i
    have hei : e (b₁ i) = b i := Module.Basis.equiv_apply _ _ _ _
    have hdiag : L (Matrix.diagonal eigs) (b₁ i) = eigs i • b₁ i :=
      (hasEigenvector_toLin'_diagonal eigs i).apply_eq_smul
    simp only [Module.End.mul_apply, LinearEquiv.coe_coe, hei, hdiag, map_smul, hs]
  let N := P⁻¹.val * L.symm X * P.val
  have hc : Commute X S :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute hS (Algebra.commute_of_mem_adjoin_self hX).symm
  have hs' : L.symm S = P.val * Matrix.diagonal eigs * P⁻¹.val := by
    have hr : L.symm S * P.val = P.val * Matrix.diagonal eigs := by
      apply L.injective
      simpa only [map_mul, AlgEquiv.apply_symm_apply, hP] using hd
    calc
      L.symm S = (L.symm S * P.val) * P⁻¹.val := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [hr]
  have hN : N = matrixConjHom P⁻¹ (L.symm X) := rfl
  have hS' : L.symm S = matrixConjHom P (Matrix.diagonal eigs) := hs'
  refine ⟨P, N, eigs, ?_, ?_, ?_⟩
  · rw [hN]
    exact (hnil.map L.symm).map (matrixConjHom P⁻¹)
  · have hcs := (hc.map L.symm).map (matrixConjHom P⁻¹)
    rw [hS', matrixConjHom_inv, ← hN] at hcs
    exact hcs
  · change A = matrixConjHom P (N + Matrix.diagonal eigs)
    rw [map_add, hN, ← hS']
    have hr := matrixConjHom_inv P⁻¹ (L.symm X)
    rw [inv_inv] at hr
    rw [hr]
    simpa only [AlgEquiv.symm_apply_apply, map_add] using congrArg L.symm he

private noncomputable def diagonalPowers {n : ℕ} (w : Fin n → ℤ) : ℂˣ →* ComplexGL n where
  toFun u :=
    ⟨Matrix.diagonal (fun i => ((u ^ w i : ℂˣ) : ℂ)),
      Matrix.diagonal (fun i => (((u ^ w i : ℂˣ)⁻¹) : ℂ)),
      by
        rw [Matrix.diagonal_mul_diagonal]
        exact (congrArg Matrix.diagonal (_root_.funext fun i =>
          mul_inv_cancel₀ (u ^ w i).ne_zero)).trans Matrix.diagonal_one,
      by
        rw [Matrix.diagonal_mul_diagonal]
        exact (congrArg Matrix.diagonal (_root_.funext fun i =>
          inv_mul_cancel₀ (u ^ w i).ne_zero)).trans Matrix.diagonal_one⟩
  map_one' := by
    apply Units.ext
    simp [Matrix.diagonal_one]
  map_mul' u v := by
    apply Units.ext
    change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [mul_zpow, Units.val_mul]

private theorem exp_diagonalPowers {n : ℕ} (P : ComplexGL n) (w : Fin n → ℤ) (z : ℂ) :
    matrixExpUnit (z • (P.val * Matrix.diagonal (fun j => (w j : ℂ)) * P⁻¹.val)) =
      P * diagonalPowers w (complexExpUnits (Multiplicative.ofAdd z)) * P⁻¹ := by
  apply Units.ext
  change NormedSpace.exp _ = P.val * Matrix.diagonal _ * P⁻¹.val
  rw [← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm, Matrix.exp_units_conj, matrixExp_diagonal]
  apply congrArg (fun B => P.val * B * P⁻¹.val)
  apply congrArg Matrix.diagonal
  funext j
  rw [Complex.exp_int_mul, Units.val_zpow_eq_zpow_val]
  rfl

private theorem diagonalPowers_tangent {n : ℕ} (G : Subgroup (ComplexGL n))
    (hG : IsPolynomialZeroLocus (Set.range fun g : G => coordinates g.val))
    (P : ComplexGL n) (w : Fin n → ℤ)
    (hW : P.val * Matrix.diagonal (fun j => (w j : ℂ)) * P⁻¹.val ∈ matrixTangent G) :
    P.val * Matrix.diagonal (fun j => (w j : ℂ)) * P⁻¹.val ∈
      matrixTangent ((cocharacterSubgroup G).map G.subtype) := by
  let J := (cocharacterSubgroup G).map G.subtype
  let ρ : ℂˣ →* ComplexGL n := (MulAut.conj P).toMonoidHom.comp (diagonalPowers w)
  have hρ (z : ℂ) : ρ (complexExpUnits (Multiplicative.ofAdd z)) =
      matrixExpUnit (z • (P.val * Matrix.diagonal (fun j => (w j : ℂ)) * P⁻¹.val)) :=
    (exp_diagonalPowers P w z).symm
  have hg (u : ℂˣ) : ρ u ∈ G := by
    obtain ⟨z, rfl⟩ := complexExpUnits_surjective u
    rw [show z = Multiplicative.ofAdd z.toAdd from rfl, hρ]
    exact (mem_matrixTangent_iff G hG _).mp hW z.toAdd
  let a : ℂˣ →* G := ρ.codRestrict G hg
  have ha : IsPolynomialCocharacter a := by
    apply algebraic_torus_representation ρ
    intro i j
    simp only [hρ]
    exact exp_line_coordinate_differentiable _ (Sum.inl (i,j))
  apply (mem_matrixTangent_iff J (cocharacterSubgroup_map_isPolynomialZeroLocus G) _).mpr
  intro z
  rw [← hρ]
  exact ⟨a (complexExpUnits (Multiplicative.ofAdd z)),
    (le_iSup (fun a : cocharacters G => a.val.range) ⟨a,ha⟩)
      ⟨complexExpUnits (Multiplicative.ofAdd z), rfl⟩, rfl⟩

private theorem commute_diagonal_map {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (eigs : Fin n → ℂ) (f : ℂ → ℂ) (h : Commute A (Matrix.diagonal eigs)) :
    Commute A (Matrix.diagonal (f ∘ eigs)) := by
  ext i j
  have h' := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) h.eq
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h' ⊢
  rcases eq_or_ne (eigs j) (eigs i) with he | he
  · simp only [Function.comp_apply, he, mul_comm]
  · have hz : A i j = 0 := by
      apply (mul_eq_zero.mp (show A i j * (eigs j - eigs i) = 0 by
        rw [mul_sub, h', mul_comm (eigs i), sub_self])).resolve_right (sub_ne_zero.mpr he)
    simp [hz]

set_option maxHeartbeats 1000000 in
private theorem nilpotent_of_cocharacter_trace_annihilator {n : ℕ}
    (G : Subgroup (ComplexGL n))
    (hG : IsPolynomialZeroLocus (Set.range fun g : G => coordinates g.val))
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A ∈ matrixTangent G)
    (htrace : ∀ B ∈ matrixTangent ((cocharacterSubgroup G).map G.subtype), Matrix.trace (A * B) = 0) :
    IsNilpotent A := by
  obtain ⟨P, N, eigs, hn, hc, he⟩ := matrix_jordan_diagonal A
  let E : Submodule ℚ ℂ := ⊤
  let e (i : Fin n) : E := ⟨eigs i, Submodule.mem_top⟩
  have hz : ∀ i, eigs i = 0 := by
    apply eigenvalues_eq_zero_of_integer_weight_pairing eigs E e (fun _ => rfl)
    intro f d w _ hw
    let f₀ : ℂ →ₗ[ℚ] ℚ := f.comp (Submodule.topEquiv (R := ℚ) (M := ℂ)).symm.toLinearMap
    let F : ℂ →+ ℂ := (Rat.castHom ℂ).toAddMonoidHom.comp (d • f₀).toAddMonoidHom
    have hF (i : Fin n) : F (eigs i) = (w i : ℂ) := by
      have hh : (w i : ℚ) = (d : ℚ) * f₀ (eigs i) := hw i
      change (((d : ℚ) * f₀ (eigs i) : ℚ) : ℂ) = _
      rw [← hh]
      norm_cast
    let D := Matrix.diagonal (fun j => (w j : ℂ))
    have hD : D = Matrix.diagonal (fun j => F (eigs j)) :=
      congrArg Matrix.diagonal (_root_.funext fun i => (hF i).symm)
    have hW := matrixTangent_diagonal_transfer G hG P N eigs hn hc (he ▸ hA) F
    have hW₀ : P.val * D * P⁻¹.val ∈ matrixTangent G := by rw [hD]; exact hW
    have hW' := htrace _ (diagonalPowers_tangent G hG P w hW₀)
    change Matrix.trace (A * (P.val * D * P⁻¹.val)) = 0 at hW'
    have hc' : Commute N D := hD.symm ▸ commute_diagonal_map N eigs F hc
    have hnil : Matrix.trace (N * D) = 0 :=
      (Matrix.isNilpotent_trace_of_isNilpotent (hc'.isNilpotent_mul_right hn)).eq_zero
    rw [he, show P.val * (N + Matrix.diagonal eigs) * P⁻¹.val * (P.val * D * P⁻¹.val) =
        P.val * ((N + Matrix.diagonal eigs) * D) * P⁻¹.val by
      simp only [mul_assoc, ← mul_assoc P⁻¹.val P.val, Units.inv_mul, one_mul]] at hW'
    rw [Matrix.trace_units_conj, add_mul, Matrix.trace_add, hnil, zero_add,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal] at hW'
    simpa only [Pi.mul_apply, mul_comm] using hW'
  have hd : Matrix.diagonal eigs = 0 := by simp [show eigs = 0 from _root_.funext hz]
  rw [he, hd, add_zero]
  exact hn.map (matrixConjHom P)

end

section

open scoped Matrix.Norms.Operator

private theorem cocharacterSubgroup_normal {n : ℕ} (G : Subgroup (ComplexGL n)) :
    (cocharacterSubgroup G).Normal := by
  constructor
  intro y hy g
  change (MulAut.conj g) y ∈ _
  have hle : (cocharacterSubgroup G).map (MulAut.conj g).toMonoidHom ≤ cocharacterSubgroup G := by
    rw [cocharacterSubgroup_map]
    apply iSup_le
    intro a
    let b := (MulAut.conj g).toMonoidHom.comp a.val
    have hb : IsPolynomialCocharacter b := by
      choose p hp using a.property
      let q := productPolynomial (fun i => C (coordinates g.val i)) p
      let t := productPolynomial q (fun i => C (coordinates g⁻¹.val i))
      intro i
      refine ⟨t i, fun u => ?_⟩
      exact eval_productPolynomial _ _ _ _ _
        (eval_productPolynomial _ _ _ _ _ (fun j => eval_C _) (fun j => hp j u))
        (fun j => eval_C _) i
    exact le_iSup (fun a : cocharacters G => a.val.range) ⟨b, hb⟩
  exact hle ⟨y, hy, rfl⟩

private theorem matrixTangent_mono {n : ℕ} {A B : Subgroup (ComplexGL n)} (h : A ≤ B) :
    matrixTangent A ≤ matrixTangent B := by
  intro X hX p hp
  exact hX p (fun a => hp ⟨a.val, h a.property⟩)

private theorem matrixTangent_conjugates_normal {n : ℕ}
    (G J : Subgroup (ComplexGL n))
    (hJ : IsPolynomialZeroLocus (Set.range fun g : J => coordinates g.val))
    (hconj : ∀ g : G, ∀ j ∈ J, g.val * j * g.val⁻¹ ∈ J)
    (g : G) (A : Matrix (Fin n) (Fin n) ℂ) (ha : A ∈ matrixTangent J) :
    g.val.val * A * g.val⁻¹.val ∈ matrixTangent J := by
  apply (mem_matrixTangent_iff J hJ _).mpr
  intro z
  rw [← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm, ← matrixExpUnit_conj]
  exact hconj g _ ((mem_matrixTangent_iff J hJ A).mp ha z)

set_option maxHeartbeats 1000000 in
private theorem bracket_mem_of_conjugation {n : ℕ}
    (G : Subgroup (ComplexGL n))
    (hG : IsPolynomialZeroLocus (Set.range fun g : G => coordinates g.val))
    (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (hV : ∀ g : G, ∀ B ∈ V, g.val.val * B * g.val⁻¹.val ∈ V)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A ∈ matrixTangent G) (hB : B ∈ V) :
    A * B - B * A ∈ V := by
  let γ (z : ℂ) := NormedSpace.exp (z • A) * B * NormedSpace.exp (z • -A)
  have hγ (z : ℂ) : γ z ∈ V := by
    let g : G := ⟨matrixExpUnit (z • A), (mem_matrixTangent_iff G hG A).mp hA z⟩
    have hh := hV g B hB
    change NormedSpace.exp (z • A) * B * NormedSpace.exp (-(z • A)) ∈ V at hh
    simpa only [γ, smul_neg] using hh
  have hd := ((hasDerivAt_exp_smul_const A (0 : ℂ)).mul_const B).fun_mul
    (hasDerivAt_exp_smul_const (-A) (0 : ℂ))
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one, mul_neg, add_comm] at hd
  have he := hd.tendsto_slope_zero
  simp only [zero_add, ← sub_eq_add_neg] at he
  change Filter.Tendsto (fun z : ℂ => z⁻¹ • (γ z - γ 0))
    (nhdsWithin 0 {0}ᶜ) (nhds (A * B - B * A)) at he
  apply V.closed_of_finiteDimensional.mem_of_tendsto he
  exact Filter.Eventually.of_forall (fun z => V.smul_mem _ (V.sub_mem (hγ _) (hγ _)))

private theorem matrix_nilpotent_pow_dim {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (h : IsNilpotent A) : A ^ n = 0 := by
  have hc := (h.map Matrix.toLinAlgEquiv').charpoly_eq_X_pow_finrank
  change (Matrix.toLin' A).charpoly = _ at hc
  rw [Matrix.charpoly_toLin', Module.finrank_fin_fun] at hc
  simpa only [hc, map_pow, Polynomial.aeval_X] using A.aeval_self_charpoly

private theorem algebraicHull_unipotent {n : ℕ} (G : Subgroup (ComplexGL n))
    (h : ∀ g : G, IsUnipotent g.val) : ∀ g : algebraicHull G, IsUnipotent g.val := by
  intro g
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (CoordinateIndex n) ℂ) :=
    Matrix.of fun i j => X (Sum.inl (i,j))
  have he (a : ComplexGL n) (i j : Fin n) :
      eval (coordinates a) (((M - 1) ^ n) i j) = ((a.val - 1) ^ n) i j := by
    let F : Matrix (Fin n) (Fin n) (MvPolynomial (CoordinateIndex n) ℂ) →+*
        Matrix (Fin n) (Fin n) ℂ := (eval (coordinates a)).mapMatrix
    have hM : F M = a.val := by
      ext k l
      exact eval_X _
    change (F ((M - 1) ^ n)) i j = _
    rw [map_pow, map_sub, map_one, hM]
  change (g.val.val - 1) ^ n = 0
  ext i j
  rw [← he]
  apply g.property
  intro a
  exact (he a.val i j).trans (congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => B i j) (h a))

set_option maxHeartbeats 1000000 in
private theorem expGenerated_unipotent_of_nilpotent {n : ℕ}
    (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (hbracket : ∀ A ∈ V, ∀ B ∈ V, A * B - B * A ∈ V)
    (hnil : ∀ A ∈ V, IsNilpotent A) :
    ∀ g : expGenerated V, IsUnipotent g.val := by
  classical
  letI : LieRing (Matrix (Fin n) (Fin n) ℂ) := LieRing.ofAssociativeRing
  let L : LieSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) :=
    { V with lie_mem' := fun {A B} hA hB => hbracket A hA B hB }
  let M := Fin n → ℂ
  let F := LieModule.lowerCentralSeries ℂ L M
  have hEngel : LieModule.IsNilpotent L M := by
    apply (LieModule.isNilpotent_iff_forall' (R := ℂ)).mpr
    intro x
    change IsNilpotent (Matrix.toLinAlgEquiv' x.val)
    exact (hnil x.val x.property).map Matrix.toLinAlgEquiv'
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff ℂ L M).mp hEngel
  let lowers (A : Matrix (Fin n) (Fin n) ℂ) := ∀ l v, v ∈ F l → A.mulVec v ∈ F (l+1)
  have hA (A : Matrix (Fin n) (Fin n) ℂ) (hAV : A ∈ V) : lowers A := by
    intro l v h
    change ⁅(⟨A,hAV⟩ : L), v⁆ ∈ F (l+1)
    dsimp only [F]
    rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) h
  have hlower_mono (A : Matrix (Fin n) (Fin n) ℂ) (hA : lowers A)
      (l : ℕ) (v : M) (hv : v ∈ F l) : A.mulVec v ∈ F l :=
    LieModule.antitone_lowerCentralSeries ℂ L M (Nat.le_succ l) (hA l v hv)
  have hpow (A : Matrix (Fin n) (Fin n) ℂ) (hA : lowers A)
      (l : ℕ) (v : M) (hv : v ∈ F l) (p : ℕ) : (A ^ p).mulVec v ∈ F l := by
    induction p with
    | zero => simpa only [pow_zero, Matrix.one_mulVec] using hv
    | succ p ih => rw [pow_succ', ← Matrix.mulVec_mulVec]; exact hlower_mono _ hA _ _ ih
  have hexp (A : Matrix (Fin n) (Fin n) ℂ) (hAV : A ∈ V) : lowers (NormedSpace.exp A - 1) := by
    obtain ⟨m, hm⟩ := hnil A hAV
    have hm' : A ^ (m+1) = 0 := by rw [pow_succ, hm, zero_mul]
    have he := exp_smul_of_pow_eq_zero A hm' 1
    simp only [one_smul, one_pow, mul_one, Finset.sum_range_succ', Nat.factorial_zero,
      Nat.cast_one, inv_one, pow_zero, add_sub_cancel_right] at he
    intro l v hv
    rw [he, add_sub_cancel_right, Matrix.sum_mulVec]
    apply (F (l+1)).sum_mem
    intro p hp
    rw [Matrix.smul_mulVec, pow_succ', ← Matrix.mulVec_mulVec]
    exact (F (l+1)).smul_mem _ (hA A hAV _ _ (hpow A (hA A hAV) l v hv p))
  let Good (g : ComplexGL n) := lowers (g.val - 1)
  have hmul (g h : ComplexGL n) (hg : Good g) (hh : Good h) : Good (g*h) := by
    intro l v hv
    have he : ((g*h).val - 1) = (g.val - 1) * h.val + (h.val - 1) := by
      rw [Units.val_mul, sub_mul, one_mul]
      abel
    have hh' : h.val.mulVec v ∈ F l := by
      have H := (F l).add_mem (hlower_mono _ hh l v hv) hv
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_cancel] at H
      exact H
    rw [he, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    exact (F (l+1)).add_mem (hg _ _ hh') (hh _ _ hv)
  have hgood (g : ComplexGL n) (hg : g ∈ expGenerated V) : Good g ∧ Good g⁻¹ := by
    refine Subgroup.closure_induction (p := fun x _ => Good x ∧ Good x⁻¹) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨A, hAV, rfl⟩
      exact ⟨hexp A hAV, hexp (-A) (V.neg_mem hAV)⟩
    · have ho : Good 1 := by
        intro l v hv
        simp
      exact ⟨ho, by simpa only [inv_one] using ho⟩
    · intro g h _ _ hg hh
      exact ⟨hmul g h hg.1 hh.1, by rw [mul_inv_rev]; exact hmul _ _ hh.2 hg.2⟩
    · intro g _ hg
      exact ⟨hg.2, by simpa only [inv_inv] using hg.1⟩
  intro g
  apply matrix_nilpotent_pow_dim
  refine ⟨k, ?_⟩
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_zero]
  apply LinearMap.ext
  intro v
  change ((g.val.val - 1)^k).mulVec v = 0
  have himg (j : ℕ) : ((g.val.val - 1)^j).mulVec v ∈ F j := by
    induction j with
    | zero => simp [F, LieModule.lowerCentralSeries_zero]
    | succ j ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact (hgood g.val g.property).1 j _ ih
  have hh := himg k
  dsimp only [F] at hh
  rw [hk] at hh
  exact (LieSubmodule.mem_bot _).mp hh

private theorem algebraicHull_conj_mem {n : ℕ} (A : Subgroup (ComplexGL n))
    (g : ComplexGL n) (h : ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (x : algebraicHull A) : g * x.val * g⁻¹ ∈ algebraicHull A := by
  intro p hp
  let q := bind₁ (productPolynomial (productPolynomial (fun i => C (coordinates g i)) X)
    (fun i => C (coordinates g⁻¹ i))) p
  have hq (a : ComplexGL n) : eval (coordinates a) q = eval (coordinates (g*a*g⁻¹)) p := by
    rw [eval_substitution]
    apply congrArg (fun z => eval z p)
    funext i
    exact eval_productPolynomial _ _ _ _ _
      (eval_productPolynomial _ _ _ _ _ (fun j => eval_C _) (fun j => eval_X j))
      (fun j => eval_C _) i
  rw [← hq]
  apply x.property
  intro a
  rw [hq]
  exact hp ⟨_, h _ a.property⟩

private theorem reductive_nilpotent_tangent_eq_bot {n : ℕ}
    (G : Subgroup (ComplexGL n)) (hG : IsReductiveAlgebraic G)
    (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (hVG : V ≤ matrixTangent G)
    (hV : ∀ g : G, ∀ A ∈ V, g.val.val * A * g.val⁻¹.val ∈ V)
    (hnil : ∀ A ∈ V, IsNilpotent A) : V = ⊥ := by
  let D := expGenerated V
  let U := algebraicHull D
  have hDG : D ≤ G := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨A, hA, rfl⟩
    have hh := (mem_matrixTangent_iff G hG.1 A).mp (hVG hA) 1
    rw [one_smul] at hh
    exact hh
  have hUG : U ≤ G := algebraicHull_le_of_equations hDG hG.1
  let K := U.comap G.subtype
  have hu : ∀ u : U, IsUnipotent u.val :=
    algebraicHull_unipotent D (expGenerated_unipotent_of_nilpotent V
      (fun A hA B hB => bracket_mem_of_conjugation G hG.1 V hV A B (hVG hA) hB) hnil)
  have hU := algebraicHull_isPolynomialZeroLocus D
  have hn : K.Normal := by
    constructor
    intro x hx g
    change g.val * x.val * g.val⁻¹ ∈ U
    apply algebraicHull_conj_mem D g.val _ ⟨x.val,hx⟩
    have hle : D ≤ D.comap (MulAut.conj g.val).toMonoidHom := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨A,hA,rfl⟩
      change g.val * matrixExpUnit A * g.val⁻¹ ∈ D
      rw [matrixExpUnit_conj]
      exact Subgroup.subset_closure ⟨_, hV g A hA, rfl⟩
    exact fun a ha => hle ha
  have hc : (Set.range fun k : K => coordinates k.val.val) =
      Set.range fun u : U => coordinates u.val := by
    ext z
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨⟨k.val.val,k.property⟩,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨⟨⟨u.val,hUG u.property⟩,u.property⟩,rfl⟩
  have hbot := hG.2 K hn (hc.symm ▸ hU)
    (hc.symm ▸ isConnected_of_unipotent_algebraic U hU hu) (fun k => hu ⟨k.val.val,k.property⟩)
  apply le_antisymm _ bot_le
  intro A hA
  change A = 0
  have hline (z : ℂ) : matrixExpUnit (z • A) = 1 := by
    have hdz : matrixExpUnit (z • A) ∈ D := Subgroup.subset_closure ⟨_, V.smul_mem z hA, rfl⟩
    let k : G := ⟨_, hDG hdz⟩
    have hk : k ∈ K := le_algebraicHull D hdz
    rw [hbot] at hk
    exact congrArg Subtype.val (Subgroup.mem_bot.mp hk)
  have he : (fun z : ℂ => NormedSpace.exp (z • A)) = (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    funext fun z => congrArg Units.val (hline z)
  have hd := hasDerivAt_exp_smul_const A (0 : ℂ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hd
  have hh := hasDerivAt_const (0 : ℂ) (1 : Matrix (Fin n) (Fin n) ℂ)
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => (congrFun he z).symm)).unique hh

private noncomputable def traceRestriction {n : ℕ}
    (U V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) : U →ₗ[ℂ] Module.Dual ℂ V where
  toFun A :=
    { toFun := fun B => Matrix.trace (A.val * B.val)
      map_add' := fun B C => by simp [mul_add, Matrix.trace_add]
      map_smul' := fun c B => by simp [Algebra.mul_smul_comm, Matrix.trace_smul] }
  map_add' A B := by
    ext C
    simp [add_mul, Matrix.trace_add]
  map_smul' c A := by
    ext B
    simp [Algebra.smul_mul_assoc, Matrix.trace_smul]

private theorem reductive_tangent_eq_cocharacter_tangent {n : ℕ}
    (G : Subgroup (ComplexGL n)) (hG : IsReductiveAlgebraic G) :
    matrixTangent ((cocharacterSubgroup G).map G.subtype) = matrixTangent G := by
  let J := (cocharacterSubgroup G).map G.subtype
  let U := matrixTangent G
  let V := matrixTangent J
  let T := traceRestriction U V
  let W := T.ker.map U.subtype
  have hJ : J ≤ G := by rintro _ ⟨g, hg, rfl⟩; exact g.property
  have hJconj (g : G) (x : ComplexGL n) (hx : x ∈ J) : g.val*x*g.val⁻¹ ∈ J := by
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨g*a*g⁻¹, (cocharacterSubgroup_normal G).conj_mem a ha g, rfl⟩
  have hV (g : G) (B : Matrix (Fin n) (Fin n) ℂ) (hB : B ∈ V) :
      g.val.val * B * g.val⁻¹.val ∈ V :=
    matrixTangent_conjugates_normal G J (cocharacterSubgroup_map_isPolynomialZeroLocus G)
      hJconj g B hB
  have hW : ∀ A, A ∈ W ↔ A ∈ U ∧ ∀ B ∈ V, Matrix.trace (A*B) = 0 := by
    intro A
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨a.property, fun B hB => ?_⟩
      exact congrArg (fun L : Module.Dual ℂ V => L ⟨B, hB⟩) (LinearMap.mem_ker.mp ha)
    · rintro ⟨hA, h⟩
      refine ⟨⟨A,hA⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      ext B
      exact h _ B.property
  have hzero : W = ⊥ := by
    apply reductive_nilpotent_tangent_eq_bot G hG W (fun A hA => ((hW A).mp hA).1) ?_ ?_
    · intro g A hA
      obtain ⟨ha, htr⟩ := (hW A).mp hA
      refine (hW _).mpr ⟨matrixTangent_conjugates G hG.1 g ha, fun B hB => ?_⟩
      have he : Matrix.trace (g.val.val * A * g.val⁻¹.val * B) =
          Matrix.trace (A * (g.val⁻¹.val * B * g.val.val)) := by
        rw [show g.val.val * A * g.val⁻¹.val * B = g.val.val * (A * (g.val⁻¹.val * B)) by simp [mul_assoc],
          Matrix.trace_mul_comm]
        simp only [mul_assoc]
      rw [he]
      exact htr _ (hV g⁻¹ B hB)
    · intro A ha
      obtain ⟨hA, ht⟩ := (hW A).mp ha
      exact nilpotent_of_cocharacter_trace_annihilator G hG.1 A hA ht
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro a ha
    have hh : a.val ∈ W := ⟨a, ha, rfl⟩
    rw [hzero] at hh
    exact Subtype.ext hh
  change V = U
  apply Submodule.eq_of_le_of_finrank_le (matrixTangent_mono hJ)
  simpa only [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hinj

end

section

open scoped Matrix.Norms.Operator

private abbrev MatrixSpace (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private noncomputable def equationLinearization {n : ℕ}
    (p : MvPolynomial (CoordinateIndex n) ℂ) : MatrixSpace n →ₗ[ℂ] ℂ where
  toFun A := eval (coordinates (1 : ComplexGL n)) (matrixField A p)
  map_add' A B := by simp
  map_smul' c A := by
    rw [map_smul, Derivation.coe_smul, Pi.smul_apply, smul_eval]
    rfl

private theorem equationStrictDerivative {n : ℕ} (p : MvPolynomial (CoordinateIndex n) ℂ) :
    HasStrictFDerivAt (fun A : MatrixSpace n => eval (coordinates (matrixExpUnit A)) p)
      (equationLinearization p).toContinuousLinearMap 0 := by
  have hd : ∃ L : MatrixSpace n →L[ℂ] ℂ,
      HasStrictFDerivAt (fun A : MatrixSpace n => eval (coordinates (matrixExpUnit A)) p) L 0 := by
    let ev (i j : Fin n) : MatrixSpace n →L[ℂ] ℂ :=
      (show MatrixSpace n →ₗ[ℂ] ℂ from
        ⟨⟨fun M => M i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩).toContinuousLinearMap
    have hx (i : CoordinateIndex n) : ∃ L : MatrixSpace n →L[ℂ] ℂ,
        HasStrictFDerivAt (fun A : MatrixSpace n => coordinates (matrixExpUnit A) i) L 0 := by
      have he : HasStrictFDerivAt (NormedSpace.exp : MatrixSpace n → MatrixSpace n) 1 0 :=
        hasStrictFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := MatrixSpace n)
      rcases i with ⟨i,j⟩ | ⟨i,j⟩
      · exact ⟨_, (ev i j).hasStrictFDerivAt.comp 0 he⟩
      · have hn := (hasStrictFDerivAt_id (𝕜 := ℂ) (0 : MatrixSpace n)).neg
        have hen := (by simpa only [neg_zero] using he :
          HasStrictFDerivAt (NormedSpace.exp : MatrixSpace n → MatrixSpace n) 1 (-(0 : MatrixSpace n)))
        exact ⟨_, (ev i j).hasStrictFDerivAt.comp 0 (hen.comp 0 hn)⟩
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨0, by simpa only [eval_C] using
        (hasStrictFDerivAt_const (𝕜 := ℂ) c (0 : MatrixSpace n))⟩
    | add p q hp hq =>
      obtain ⟨L,hL⟩ := hp
      obtain ⟨K,hK⟩ := hq
      refine ⟨L+K, ?_⟩
      simp only [map_add]
      exact hL.add hK
    | mul_X p i hp =>
      obtain ⟨L,hL⟩ := hp
      obtain ⟨K,hK⟩ := hx i
      refine ⟨eval (coordinates (matrixExpUnit (0 : MatrixSpace n))) p • K +
        coordinates (matrixExpUnit (0 : MatrixSpace n)) i • L, ?_⟩
      simp only [map_mul, eval_X]
      exact hL.mul hK
  obtain ⟨L,hL⟩ := hd
  convert hL using 1
  ext1 A
  have h := hasDerivAt_matrixField A (1 : ComplexGL n) 0 p
  simp only [one_mul, zero_smul, matrixExpUnit_zero] at h
  have hline := (hasDerivAt_id (0 : ℂ)).smul_const A
  have hL' : HasFDerivAt (fun B : MatrixSpace n => eval (coordinates (matrixExpUnit B)) p) L
      ((0 : ℂ) • A) := by
    rw [zero_smul]
    exact hL.hasFDerivAt
  have he := hL'.comp_hasDerivAt 0 hline
  rw [one_smul] at he
  change HasDerivAt (fun z : ℂ => eval (coordinates (matrixExpUnit (z • A))) p) (L A) 0 at he
  exact h.unique he

private def vanishingEquations {n : ℕ} (G : Subgroup (ComplexGL n)) :
    Submodule ℂ (MvPolynomial (CoordinateIndex n) ℂ) where
  carrier := {p | ∀ g : G, eval (coordinates g.val) p = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq g
    rw [map_add, hp g, hq g, add_zero]
  smul_mem' := by
    intro c p hp g
    rw [smul_eval, hp g, mul_zero]

set_option maxHeartbeats 600000 in
private noncomputable def vanishingLinearizations {n : ℕ} (G : Subgroup (ComplexGL n)) :
    vanishingEquations G →ₗ[ℂ] Module.Dual ℂ (MatrixSpace n) where
  toFun p := equationLinearization p.val
  map_add' p q := by
    ext1 A
    change eval (coordinates (1 : ComplexGL n)) (matrixField A (p.val + q.val)) =
      eval (coordinates (1 : ComplexGL n)) (matrixField A p.val) +
        eval (coordinates (1 : ComplexGL n)) (matrixField A q.val)
    rw [map_add, map_add]
  map_smul' c p := by
    ext1 A
    change eval (coordinates (1 : ComplexGL n)) (matrixField A (c • p.val)) =
      c * eval (coordinates (1 : ComplexGL n)) (matrixField A p.val)
    rw [Derivation.map_smul, smul_eval]

set_option maxHeartbeats 1200000 in
private theorem exp_mem_near_zero_imp_tangent {n : ℕ} (G : Subgroup (ComplexGL n))
    (hG : IsPolynomialZeroLocus (Set.range fun g : G => coordinates g.val)) :
    ∀ᶠ A : MatrixSpace n in nhds 0, matrixExpUnit A ∈ G → A ∈ matrixTangent G := by
  classical
  let V := matrixTangent G
  obtain ⟨C,hC⟩ := V.exists_isCompl
  let P : MatrixSpace n →L[ℂ] MatrixSpace n := (V.projection C hC).toContinuousLinearMap
  let S := (vanishingLinearizations G).range
  let I := Fin (Module.finrank ℂ S)
  let b : Module.Basis I ℂ S := Module.finBasis ℂ S
  have hb (i : I) : ∃ p : vanishingEquations G, equationLinearization p.val = (b i).val :=
    (b i).property
  choose p hp using hb
  let F (A : MatrixSpace n) (i : I) := eval (coordinates (matrixExpUnit A)) (p i).val
  let L : MatrixSpace n →L[ℂ] (I → ℂ) :=
    ContinuousLinearMap.pi fun i => (equationLinearization (p i).val).toContinuousLinearMap
  have hF : HasStrictFDerivAt F L 0 :=
    hasStrictFDerivAt_pi.mpr fun i => equationStrictDerivative (p i).val
  have hker (A : MatrixSpace n) : L A = 0 ↔ A ∈ V := by
    constructor
    · intro hA q hq
      let g : S →ₗ[ℂ] ℂ :=
        { toFun := fun f => f.val A
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hg : g = 0 := by
        apply b.ext
        intro i
        change (b i).val A = 0
        rw [← hp i]
        exact congrFun hA i
      exact congrArg (fun g' : S →ₗ[ℂ] ℂ => g' ⟨equationLinearization q, ⟨⟨q,hq⟩,rfl⟩⟩) hg
    · intro hA
      funext i
      exact hA (p i).val (p i).property
  let LC := L.toLinearMap.comp C.subtype
  have hLC : LinearMap.ker LC = ⊥ := by
    apply le_antisymm _ bot_le
    intro A hA
    have hh : A.val ∈ V ⊓ C := ⟨(hker A.val).mp hA, A.property⟩
    rw [hC.inf_eq_bot] at hh
    exact Subtype.ext hh
  obtain ⟨R,hR⟩ := LC.exists_leftInverse_of_injective hLC
  let T : (I → ℂ) →L[ℂ] MatrixSpace n := (C.subtype.comp R).toContinuousLinearMap
  let Q (A : MatrixSpace n) := P A + T (F A)
  have hPQ (A : MatrixSpace n) : P A ∈ V := (V.projectionOnto C hC A).property
  have hPP (A : MatrixSpace n) : P (P A) = P A :=
    congrArg Subtype.val (V.projectionOnto_apply_left hC (V.projectionOnto C hC A))
  have hQ : HasStrictFDerivAt Q (ContinuousLinearEquiv.refl ℂ (MatrixSpace n)).toContinuousLinearMap 0 := by
    have h := P.hasStrictFDerivAt.add (T.hasStrictFDerivAt.comp 0 hF)
    apply h.congr_fderiv
    ext1 A
    change P A + T (L A) = A
    symm
    let a := (V.prodEquivOfIsCompl C hC).symm A
    have ha : A = a.1.val + a.2.val := ((V.prodEquivOfIsCompl C hC).apply_symm_apply A).symm
    have hp₁ : P a.1.val = a.1.val := congrArg Subtype.val (V.projectionOnto_apply_left hC a.1)
    have hp₂ : P a.2.val = 0 := by
      exact congrArg Subtype.val (V.projectionOnto_apply_right hC a.2)
    have hl₁ : L a.1.val = 0 := (hker _).mpr a.1.property
    have hl₂ : T (L a.2.val) = a.2.val := by
      exact congrArg (fun r : C => r.val) (congrArg (fun f : C →ₗ[ℂ] C => f a.2) hR)
    conv_lhs => rw [ha]
    rw [ha, map_add, hp₁, hp₂, add_zero, map_add, hl₁, zero_add, hl₂]
  have hleft := hQ.eventually_left_inverse
  have hPc : Filter.Tendsto P (nhds 0) (nhds 0) := by
    have hh : ContinuousAt P 0 := P.continuous.continuousAt
    have ht := hh.tendsto
    rw [map_zero] at ht
    exact ht
  filter_upwards [hleft, hPc.eventually hleft] with A hA hPA hmem
  have hz (X : MatrixSpace n) (hX : matrixExpUnit X ∈ G) : F X = 0 := by
    funext i
    exact (p i).property ⟨_, hX⟩
  have hmemP : matrixExpUnit (P A) ∈ G := by
    have hh := (mem_matrixTangent_iff G hG _).mp (hPQ A) 1
    rw [one_smul] at hh
    exact hh
  have hq : Q A = Q (P A) := by simp only [Q, hz _ hmem, hz _ hmemP, hPP]
  have he : A = P A := hA.symm.trans ((congrArg _ hq).trans hPA)
  exact he.symm ▸ hPQ A

private theorem tangent_eq_imp_coordinate_neighborhood {n : ℕ}
    (G : Subgroup (ComplexGL n))
    (hG : IsPolynomialZeroLocus (Set.range fun g : G => coordinates g.val))
    (h : matrixTangent ((cocharacterSubgroup G).map G.subtype) = matrixTangent G) :
    ∃ U : Set (CoordinateSpace n), IsOpen U ∧ coordinates (1 : ComplexGL n) ∈ U ∧
      ∀ g : G, coordinates g.val ∈ U → g ∈ cocharacterSubgroup G := by
  let S : Set (MatrixSpace n) := {A | matrixExpUnit A ∈ G → A ∈ matrixTangent G}
  have hS : S ∈ nhds 0 := exp_mem_near_zero_imp_tangent G hG
  have he : HasStrictFDerivAt (NormedSpace.exp : MatrixSpace n → MatrixSpace n)
      (ContinuousLinearEquiv.refl ℂ (MatrixSpace n)).toContinuousLinearMap 0 :=
    hasStrictFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := MatrixSpace n)
  have himage := Filter.image_mem_map (m := (NormedSpace.exp : MatrixSpace n → MatrixSpace n)) hS
  have hmap := he.map_nhds_eq_of_equiv
  change Filter.map (NormedSpace.exp : MatrixSpace n → MatrixSpace n) (nhds (0 : MatrixSpace n)) =
    nhds (NormedSpace.exp (0 : MatrixSpace n)) at hmap
  rw [hmap, NormedSpace.exp_zero] at himage
  obtain ⟨U,hU,hopen,h1⟩ := mem_nhds_iff.mp himage
  let M : CoordinateSpace n →ₗ[ℂ] MatrixSpace n :=
    ⟨⟨matrixPart, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine ⟨matrixPart ⁻¹' U, hopen.preimage M.toContinuousLinearMap.continuous, h1, ?_⟩
  intro g hg
  have hg' : g.val.val ∈ U := hg
  obtain ⟨A,hA,heq⟩ := hU hg'
  have heq' : matrixExpUnit A = g.val := Units.ext heq
  have ht : A ∈ matrixTangent ((cocharacterSubgroup G).map G.subtype) := by
    rw [h]
    exact hA (heq'.symm ▸ g.property)
  have hm := (mem_matrixTangent_iff _ (cocharacterSubgroup_map_isPolynomialZeroLocus G) _).mp ht 1
  rw [one_smul, heq'] at hm
  obtain ⟨j,hj,he⟩ := hm
  have hh : j = g := Subtype.ext he
  exact hh ▸ hj

end

theorem OMA.solution : type_of% @OMA.S_mo_288517.main := by
  classical
  intro r n G H f hG hH hf
  by_cases h : Finite G
  · letI := Fintype.ofFinite G
    exact algebraic_of_finite_source f
  · by_cases htop : ∃ e : r = 1, cast (congrArg (fun s => Subgroup (ComplexGL s)) e) G = ⊤
    · exact reduce_GL1_source f hf htop
    · have hopen : ∃ U : Set (CoordinateSpace r), IsOpen U ∧
          coordinates (1 : ComplexGL r) ∈ U ∧
          ∀ g : G, coordinates g.val ∈ U → g ∈ cocharacterSubgroup G := by
        exact tangent_eq_imp_coordinate_neighborhood G hG.1
          (reductive_tangent_eq_cocharacter_tangent G hG)
      obtain ⟨U, hU, h1, hUK⟩ := hopen
      haveI := countable_quotient_of_coordinate_neighborhood G (cocharacterSubgroup G) U hU h1 hUK
      haveI := finite_index_of_countable_of_algebraic G (cocharacterSubgroup G) hG.1
        (cocharacterSubgroup_isPolynomialZeroLocus G)
      obtain ⟨s, hs, hc⟩ := coset_representatives_of_finite_quotient (cocharacterSubgroup G)
      exact algebraic_of_finite_index_cocharacters f hG.1 hf s hs hc
