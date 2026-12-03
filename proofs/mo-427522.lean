import OMAStatements.S_mo_427522
import Mathlib

open CategoryTheory
open OMA.S_mo_427522

namespace OMA.P_mo_427522


/-- The Frobenius group of order 21 -/
structure F21 where
  a : ZMod 7
  b : ZMod 3
deriving DecidableEq, Fintype

namespace F21

/-- Helper for the order 21 counterexample. -/
instance : Mul F21 := ⟨fun x y => ⟨x.a + 2 ^ x.b.val * y.a, x.b + y.b⟩⟩
/-- Helper for the order 21 counterexample. -/
instance : One F21 := ⟨⟨0, 0⟩⟩
/-- Helper for the order 21 counterexample. -/
instance : Inv F21 := ⟨fun x => ⟨-(2 ^ (-x.b).val * x.a), -x.b⟩⟩

/-- Helper for the order 21 counterexample. -/
lemma pw : ∀ b d : ZMod 3, (2 : ZMod 7) ^ (b + d).val = 2 ^ b.val * 2 ^ d.val := by decide

/-- Helper for the order 21 counterexample. -/
lemma pw0 : ∀ b : ZMod 3, (2 : ZMod 7) ^ (-b).val * 2 ^ b.val = 1 := by decide

/-- Helper for the order 21 counterexample. -/
lemma mul_a (x y : F21) : (x * y).a = x.a + 2 ^ x.b.val * y.a := rfl
/-- Helper for the order 21 counterexample. -/
lemma mul_b (x y : F21) : (x * y).b = x.b + y.b := rfl
/-- Helper for the order 21 counterexample. -/
lemma one_a : (1 : F21).a = 0 := rfl
/-- Helper for the order 21 counterexample. -/
lemma one_b : (1 : F21).b = 0 := rfl
/-- Helper for the order 21 counterexample. -/
lemma inv_a (x : F21) : (x⁻¹).a = -(2 ^ (-x.b).val * x.a) := rfl
/-- Helper for the order 21 counterexample. -/
lemma inv_b (x : F21) : (x⁻¹).b = -x.b := rfl

/-- Helper for the order 21 counterexample. -/
lemma ext' {x y : F21} (h1 : x.a = y.a) (h2 : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

/-- Helper for the order 21 counterexample. -/
instance : Group F21 := Group.ofLeftAxioms
  (fun x y z => ext' (by simp only [mul_a, mul_b, pw]; ring) (by simp only [mul_b]; ring))
  (fun x => ext' (by simp [mul_a, one_a, one_b]) (by simp [mul_b, one_b]))
  (fun x => ext' (by simp [mul_a, one_a, inv_a, inv_b]) (by simp [mul_b, one_b, inv_b]))

/-- Helper for the order 21 counterexample. -/
lemma key : ∀ x y : F21, (∃ c : F21, c * (⟨1, 0⟩ : F21)⁻¹ * c⁻¹ = x) →
    (∃ c : F21, c * (⟨0, 1⟩ : F21)⁻¹ * c⁻¹ = y) → y * x * y⁻¹ ≠ x * x := by decide

/-- Helper for the order 21 counterexample. -/
lemma rel : (⟨0, 1⟩ : F21) * ⟨1, 0⟩ * (⟨0, 1⟩ : F21)⁻¹ = ⟨1, 0⟩ * ⟨1, 0⟩ := by decide

end F21

section general
variable {G : Type} [Group G]

/-- Inversion on conjugacy classes, as a permutation. -/
def invCl : Equiv.Perm (ConjClasses G) :=
  Function.Involutive.toPerm
    (Quotient.map (fun g : G => g⁻¹) (fun a b h => by
      change IsConj a⁻¹ b⁻¹
      change IsConj a b at h
      rw [isConj_iff] at h ⊢
      obtain ⟨c, hc⟩ := h
      exact ⟨c, by rw [← hc]; group⟩))
    (by
      intro c
      induction c using Quotient.inductionOn with
      | _ g => exact congrArg ConjClasses.mk (inv_inv g))

/-- Helper for the order 21 counterexample. -/
lemma invCl_mk (g : G) : invCl (ConjClasses.mk g) = ConjClasses.mk g⁻¹ := rfl

/-- Helper for the order 21 counterexample. -/
lemma cent (g h : G) (hc : IsConj g⁻¹ h) :
    Nonempty (Subgroup.centralizer {g} ≃* Subgroup.centralizer {h}) := by
  rw [isConj_iff] at hc
  obtain ⟨c, rfl⟩ := hc
  refine ⟨{ toFun := fun x => ⟨c * x.1 * c⁻¹, ?_⟩, invFun := fun x => ⟨c⁻¹ * x.1 * c, ?_⟩,
            left_inv := ?_, right_inv := ?_, map_mul' := ?_ }⟩
  · have hx := x.2
    rw [Subgroup.mem_centralizer_singleton_iff] at hx ⊢
    have h1 : Commute x.1 g := hx
    have h2 : Commute (c * x.1 * c⁻¹) (c * g⁻¹ * c⁻¹) := (Commute.conj_iff _).mpr h1.inv_right
    exact h2.eq
  · have hx := x.2
    rw [Subgroup.mem_centralizer_singleton_iff] at hx ⊢
    have h1 : Commute x.1 (c * g⁻¹ * c⁻¹) := hx
    have h2 : Commute (c⁻¹ * x.1 * c⁻¹⁻¹) (c⁻¹ * (c * g⁻¹ * c⁻¹) * c⁻¹⁻¹) := (Commute.conj_iff _).mpr h1
    have h3 : c⁻¹ * (c * g⁻¹ * c⁻¹) * c⁻¹⁻¹ = g⁻¹ := by group
    rw [h3, inv_inv] at h2
    exact (Commute.inv_right_iff.mp h2).eq
  · intro x; exact Subtype.ext (by show c⁻¹ * (c * x.1 * c⁻¹) * c = x.1; group)
  · intro x; exact Subtype.ext (by show c * (c⁻¹ * x.1 * c) * c⁻¹ = x.1; group)
  · intro x y; exact Subtype.ext (by show c * (x.1 * y.1) * c⁻¹ = c * x.1 * c⁻¹ * (c * y.1 * c⁻¹); group)

variable [Fintype G]

/-- Helper for the order 21 counterexample. -/
lemma dual_simple (V : FDRep ℂ G) (hV : Simple V) :
    Simple (FDRep.of (Representation.dual V.ρ)) := by
  rw [FDRep.simple_iff_char_is_norm_one] at hV ⊢
  rw [← hV]
  simp only [FDRep.char_dual, inv_inv]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun g => by simp)

end general

/-- Class inversion is a symmetry of the character table (rows go to dual characters). -/
lemma invCl_sym {G : Type} [Group G] [Fintype G] : IsTableSymmetry G (invCl : Equiv.Perm (ConjClasses G)) := by
  have hmem : ∀ χ : IrrChar G, (fun g : G => (χ : G → ℂ) g⁻¹) ∈ IrrChar G := by
    rintro ⟨_, V, hV, rfl⟩
    exact ⟨FDRep.of (Representation.dual V.ρ), dual_simple V hV, funext (FDRep.char_dual V)⟩
  have hinv : Function.Involutive (fun χ : IrrChar G => (⟨_, hmem χ⟩ : IrrChar G)) := by
    intro χ
    exact Subtype.ext (funext fun g => by simp)
  refine ⟨hinv.toPerm, ?_⟩
  rintro ⟨_, V, hV, rfl⟩ g h hgh
  rw [invCl_mk, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hgh
  obtain ⟨c, rfl⟩ := hgh
  show V.character (c * g⁻¹ * c⁻¹)⁻¹ = V.character g
  have : (c * g⁻¹ * c⁻¹)⁻¹ = c * g * c⁻¹ := by group
  rw [this, FDRep.char_conj]

end OMA.P_mo_427522

open OMA.P_mo_427522 in
theorem OMA.solution : type_of% @OMA.S_mo_427522.main := by
  intro H
  obtain ⟨α, hα⟩ := H F21 invCl invCl_sym (fun g h hgh => by
    rw [invCl_mk, ConjClasses.mk_eq_mk_iff_isConj] at hgh
    exact cent g h hgh)
  have hc : ∀ g : F21, ∃ c : F21, c * g⁻¹ * c⁻¹ = α g := by
    intro g
    have := hα g
    rw [invCl_mk, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at this
    exact this
  refine F21.key (α ⟨1, 0⟩) (α ⟨0, 1⟩) (hc _) (hc _) ?_
  rw [← map_inv, ← map_mul, ← map_mul, ← map_mul, F21.rel]
