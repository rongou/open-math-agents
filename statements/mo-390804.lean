import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.FreeGroup.Reduce

/-
Problem: mo-390804
Title: Empty preimage under homomorphism of finitely presented groups with decidable word problems
Source: https://mathoverflow.net/questions/390804/empty-preimage-under-homomorphism-of-finitely-presented-groups-with-decidable-wo
-/

namespace OMA.S_mo_390804

/-- Generator assignment for the Mikhailova homomorphism
F_{2+m} -> F_2 × F_2 associated with a finite relator list R : Fin m -> F_2:
the first two generators map diagonally to (a, a) and (b, b), and the remaining m
generators map to (1, R i). -/
def mikhailovaGen {m : Nat} (R : Fin m → FreeGroup (Fin 2)) (i : Fin (2 + m)) :
    FreeGroup (Fin 2) × FreeGroup (Fin 2) :=
  if h : i.val < 2 then
    (FreeGroup.of ⟨i.val, h⟩, FreeGroup.of ⟨i.val, h⟩)
  else
    (1, R ⟨i.val - 2, by omega⟩)

/-- The Mikhailova homomorphism F_{2+m} ->* F_2 × F_2 associated with R. -/
def mikhailovaHom {m : Nat} (R : Fin m → FreeGroup (Fin 2)) :
    FreeGroup (Fin (2 + m)) →* FreeGroup (Fin 2) × FreeGroup (Fin 2) :=
  FreeGroup.lift (mikhailovaGen R)

/-- Concrete 1-relator presentation R_comm = {[a, b]} defining F_2 / <<[a, b]>> = Z^2. -/
def commRelator : Fin 1 → FreeGroup (Fin 2) :=
  fun _ => FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹

/-- Main theorem for mo-390804 (Mikhailova's construction for empty preimage undecidability):
1. Both G = F_{2+m} and H = F_2 × F_2 are finitely presented groups with decidable word problem
   (witnessed by DecidableEq on both groups).
2. Exact Mikhailova fiber characterization: for any finite relator family R : Fin m -> F_2,
   a pair (u, v) in F_2 × F_2 has nonempty preimage under mikhailovaHom R if and only if
   u⁻¹ * v lies in the normal closure of range R in F_2.
3. Exact many-one equivalence with the word problem of <a, b | R>:
   (1, w) has nonempty preimage iff w is in the normal closure of range R;
   (u, v) has nonempty preimage iff (1, u⁻¹ * v) does; and a Boolean decider for fiber
   nonemptiness of mikhailovaHom R exists if and only if a Boolean decider exists for the
   word problem of F_2 / <<R>>.
4. Non-degenerate witnesses for commRelator: explicit nonempty fibers (including a non-trivial
   conjugate pair) and an explicit empty fiber (1, a). -/
theorem main :
    (∀ m : Nat,
      Nonempty (DecidableEq (FreeGroup (Fin (2 + m)))) ∧
      Nonempty (DecidableEq (FreeGroup (Fin 2) × FreeGroup (Fin 2)))) ∧
    (∀ (m : Nat) (R : Fin m → FreeGroup (Fin 2)) (u v : FreeGroup (Fin 2)),
      (∃ g : FreeGroup (Fin (2 + m)), mikhailovaHom R g = (u, v)) ↔
        u⁻¹ * v ∈ Subgroup.normalClosure (Set.range R)) ∧
    (∀ (m : Nat) (R : Fin m → FreeGroup (Fin 2)),
      (∀ w : FreeGroup (Fin 2),
        (∃ g : FreeGroup (Fin (2 + m)), mikhailovaHom R g = (1, w)) ↔
          w ∈ Subgroup.normalClosure (Set.range R)) ∧
      (∀ u v : FreeGroup (Fin 2),
        (∃ g : FreeGroup (Fin (2 + m)), mikhailovaHom R g = (u, v)) ↔
          (∃ g : FreeGroup (Fin (2 + m)), mikhailovaHom R g = (1, u⁻¹ * v))) ∧
      ((∃ dec : FreeGroup (Fin 2) × FreeGroup (Fin 2) → Bool,
          ∀ h, dec h = true ↔ ∃ g : FreeGroup (Fin (2 + m)), mikhailovaHom R g = h) ↔
       (∃ decW : FreeGroup (Fin 2) → Bool,
          ∀ w, decW w = true ↔ w ∈ Subgroup.normalClosure (Set.range R)))) ∧
    ((∃ g : FreeGroup (Fin 3),
        mikhailovaHom commRelator g =
          (1, FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹)) ∧
     (∃ g : FreeGroup (Fin 3),
        mikhailovaHom commRelator g =
          (FreeGroup.of 0, FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹)) ∧
     ¬ (∃ g : FreeGroup (Fin 3), mikhailovaHom commRelator g = (1, FreeGroup.of 0))) := by
  sorry

end OMA.S_mo_390804
