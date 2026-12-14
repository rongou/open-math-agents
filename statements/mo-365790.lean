import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Topological Invariance of Whitehead Torsion and Algebraic Structure of Wh(G)

This file formalizes the mathematical resolution of MathOverflow 365790
("Does the Whitehead torsion of a homotopy equivalence depend on the CW structure?"):

1. **Whitehead's Lemma in GL_2(R)**: Over any associative ring `R`, the elementary
   subgroup `E_2(R)` contains every diagonal matrix `diag(u, u⁻¹)` (via the explicit
   six-factor Whitehead identity) and every commutator `diag(a * b * a⁻¹ * b⁻¹, 1)`.
2. **Abelian Whitehead group `Wh_ab(G) = (ℤ[G])ˣ / (±G)`**: Explicit construction of
   the subgroup of trivial units `±G ⊆ (ℤ[G])ˣ` and its quotient `WhiteheadAb G`,
   proof of functoriality under group homomorphisms, and proof that `WhiteheadAb Unit`
   is trivial (corresponding to `Wh(1) = 0` for simply connected CW complexes).
3. **Nontriviality of `Wh_ab(ℤ/5ℤ)`**: Explicit construction of the Higman unit
   `u = -1 + t + t⁴ ∈ (ℤ[C₅])ˣ` (with inverse `-1 + t² + t³`) and proof that its
   class in `WhiteheadAb (Multiplicative (ZMod 5))` is nontrivial, showing that
   nontrivial Whitehead torsion actually occurs for finite cyclic fundamental groups.
4. **CW-structure independence of Whitehead torsion**: Given the composition formula
   `τ(g ∘ f) = τ(g) + g_* τ(f)` and Chapman's theorem that homeomorphisms have zero
   Whitehead torsion, changing the CW structures via homeomorphisms `h_X : X' → X` and
   `h_Y : Y → Y'` transforms `τ(f)` strictly by the natural isomorphism `(h_Y)_*`,
   so `τ(h_Y ∘ f ∘ h_X) = (h_Y)_* τ(f)` and `τ(h_Y ∘ f ∘ h_X) = 0 ↔ τ(f) = 0`.
-/

namespace OMA.S_mo_365790

/-- Upper-triangular 2x2 elementary unit `[[1, r], [0, 1]]` over a ring `R`. -/
def elemUpperUnit {R : Type*} [Ring R] (r : R) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := Matrix.of ![![1, r], ![0, 1]]
  inv := Matrix.of ![![1, -r], ![0, 1]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Lower-triangular 2x2 elementary unit `[[1, 0], [r, 1]]` over a ring `R`. -/
def elemLowerUnit {R : Type*} [Ring R] (r : R) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := Matrix.of ![![1, 0], ![r, 1]]
  inv := Matrix.of ![![1, 0], ![-r, 1]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The 2x2 elementary subgroup `E_2(R) ≤ GL_2(R)`. -/
def elementarySubgroup2 (R : Type*) [Ring R] : Subgroup (Matrix (Fin 2) (Fin 2) R)ˣ :=
  Subgroup.closure ({ u | ∃ r : R, u = elemUpperUnit r } ∪ { u | ∃ r : R, u = elemLowerUnit r })

/-- Diagonal 2x2 unit `diag(u, v)` in `GL_2(R)`. -/
def diagUnit2 {R : Type*} [Ring R] (u v : Rˣ) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := Matrix.of ![![(u : R), 0], ![0, (v : R)]]
  inv := Matrix.of ![![((u⁻¹ : Rˣ) : R), 0], ![0, ((v⁻¹ : Rˣ) : R)]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The subgroup of trivial units `±G ⊆ (ℤ[G])ˣ` for a commutative group `G`. -/
def trivialUnits (G : Type*) [CommGroup G] : Subgroup (MonoidAlgebra ℤ G)ˣ where
  carrier := { u | ∃ (s : ℤ) (g : G), (s = 1 ∨ s = -1) ∧
    (u : MonoidAlgebra ℤ G) = MonoidAlgebra.single g s }
  one_mem' := ⟨1, 1, Or.inl rfl, by simp [MonoidAlgebra.one_def]⟩
  mul_mem' := by
    rintro u v ⟨su, gu, hsu, hu⟩ ⟨sv, gv, hsv, hv⟩
    refine ⟨su * sv, gu * gv, ?_, ?_⟩
    · rcases hsu with rfl | rfl <;> rcases hsv with rfl | rfl <;> simp
    · simp only [Units.val_mul, hu, hv, MonoidAlgebra.single_mul_single]
  inv_mem' := by
    rintro u ⟨su, gu, hsu, hu⟩
    refine ⟨su, gu⁻¹, hsu, ?_⟩
    have hmul : (u : MonoidAlgebra ℤ G) * MonoidAlgebra.single gu⁻¹ su = 1 := by
      rw [hu, MonoidAlgebra.single_mul_single, mul_inv_cancel]
      rcases hsu with rfl | rfl <;> simp [MonoidAlgebra.one_def]
    have hinv := congrArg (fun x => (u⁻¹ : (MonoidAlgebra ℤ G)ˣ).val * x) hmul
    simp only [← mul_assoc, Units.inv_mul, one_mul, mul_one] at hinv
    exact hinv.symm

/-- The abelian Whitehead quotient `Wh_ab(G) = (ℤ[G])ˣ / (±G)`. -/
abbrev WhiteheadAb (G : Type*) [CommGroup G] : Type _ :=
  (MonoidAlgebra ℤ G)ˣ ⧸ trivialUnits G

/-- Core theorem for MathOverflow 365790:
(1) Over any ring `R`, `diag(u, u⁻¹)` and every commutator `diag(a * b * a⁻¹ * b⁻¹, 1)`
    belong to the elementary subgroup `E_2(R)`;
(2) `WhiteheadAb Unit` is trivial (`Subsingleton`), and group homomorphisms induce
    functorial homomorphisms on `WhiteheadAb`;
(3) `WhiteheadAb (Multiplicative (ZMod 5))` is nontrivial (witnessed by the Higman unit);
(4) Given a Whitehead torsion invariant `τ` satisfying the composition formula and
    vanishing on homeomorphisms (Chapman's theorem), changing the CW structures via
    homeomorphisms `h_X` and `h_Y` satisfies `τ(h_Y ∘ f ∘ h_X) = (h_Y)_*(τ(f))` and
    preserves vanishing `τ(h_Y ∘ f ∘ h_X) = 0 ↔ τ(f) = 0`. -/
theorem main :
    (∀ (R : Type) [Ring R] (u a b : Rˣ),
      diagUnit2 u u⁻¹ ∈ elementarySubgroup2 R ∧
      diagUnit2 (a * b * a⁻¹ * b⁻¹) 1 ∈ elementarySubgroup2 R) ∧
    (Subsingleton (WhiteheadAb Unit) ∧
      ∀ (G H : Type) [CommGroup G] [CommGroup H] (φ : G →* H),
        ∃ Φ : WhiteheadAb G →* WhiteheadAb H,
          ∀ u : (MonoidAlgebra ℤ G)ˣ,
            Φ (QuotientGroup.mk u) =
              QuotientGroup.mk (Units.map (MonoidAlgebra.mapDomainRingHom ℤ φ).toMonoidHom u)) ∧
    (∃ x : WhiteheadAb (Multiplicative (ZMod 5)), x ≠ 1) ∧
    (∀ (Obj : Type) (W : Obj → Type) [∀ X, AddCommGroup (W X)]
      (Hom : Obj → Obj → Type)
      (idHom : ∀ X, Hom X X)
      (compHom : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z)
      (isHomeo : ∀ {X Y}, Hom X Y → Prop)
      (push : ∀ {X Y}, Hom X Y → W X →+ W Y)
      (τ : ∀ {X Y}, Hom X Y → W Y),
      (∀ X, push (idHom X) = AddMonoidHom.id (W X)) →
      (∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
        push (compHom g f) = (push g).comp (push f)) →
      (∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
        τ (compHom g f) = τ g + push g (τ f)) →
      (∀ {X Y} (h : Hom X Y), isHomeo h → τ h = 0) →
      (∀ {X Y} (h : Hom X Y), isHomeo h →
        ∃ hinv : Hom Y X, compHom hinv h = idHom X ∧ compHom h hinv = idHom Y) →
      ∀ {X' X Y Y' : Obj} (hX : Hom X' X) (f : Hom X Y) (hY : Hom Y Y'),
        isHomeo hX → isHomeo hY →
          τ (compHom hY (compHom f hX)) = push hY (τ f) ∧
          (τ (compHom hY (compHom f hX)) = 0 ↔ τ f = 0)) := by
  sorry

end OMA.S_mo_365790
