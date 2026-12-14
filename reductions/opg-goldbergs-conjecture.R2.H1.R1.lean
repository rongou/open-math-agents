import OMAReductions.R_opg_goldbergs_conjecture_R2
import Mathlib

/-!
Reduction of `OMA.R_opg_goldbergs_conjecture_R2.H1` by isolating Vizing's Theorem on finite
simple loopless edge-sets (`H1`) from the multigraph stage-elementarity residual (`H2`).
-/

namespace OMA.R_opg_goldbergs_conjecture_R2_H1_R1

open scoped Sym2

/-- Vizing's Theorem on finite simple loopless edge-sets. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s : Finset (Sym2 V)) (k : ℕ),
    (∀ e ∈ s, ¬ e.IsDiag) →
    (∀ v : V, (s.filter (fun e => v ∈ e)).card + 1 ≤ k) →
    ∃ c : Sym2 V → Fin k,
      ∀ e₁ ∈ s, ∀ e₂ ∈ s, e₁ ≠ e₂ → (∃ v : V, v ∈ e₁ ∧ v ∈ e₂) → c e₁ ≠ c e₂

/-- Stage elementarity for loopless multigraphs with at least one pair of parallel edges. -/
def H2 : Prop := by
  classical
  exact
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (p : E → V × V)
      (k : ℕ),
    let I := fun e x => (p e).1 = x ∨ (p e).2 = x
    let J := fun e x y => ((p e).1 = x ∧ (p e).2 = y) ∨ ((p e).1 = y ∧ (p e).2 = x)
    let P := fun (s : Finset E) (c : E → Fin k) =>
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∃ x, I i x ∧ I j x) → c i ≠ c j
    let M := fun (s : Finset E) (c : E → Fin k) x a =>
      ∀ i ∈ s, I i x → c i ≠ a
    let C := fun (s : Finset E) (c : E → Fin k) (U : Finset V) =>
      @Nat.rec (fun _ => Finset V) U (fun _ X => X ∪ Finset.univ.filter fun v =>
        ∃ i ∈ s, ∃ u ∈ X, J i v u ∧ ∃ w ∈ X, M s c w (c i)) (Fintype.card V)
    let A := fun (s : Finset E) (c : E → Fin k) a b (X : Finset V) =>
      X ∪ Finset.univ.filter fun v =>
        ∃ (x : ℕ → V) (g : ℕ → E) (m : ℕ),
          (∀ i ≤ m, ∀ j ≤ m, x i = x j → i = j) ∧
          (∀ l, 1 ≤ l → l ≤ m → g l ∈ s ∧ (c (g l) = a ∨ c (g l) = b) ∧ J (g l) (x l) (x (l-1))) ∧
          x 0 ∈ X ∧ x m ∈ X ∧ (∀ l, 0 < l → l < m → x l ∉ X) ∧
          ∃ l, 0 < l ∧ l < m ∧ x l = v
    let T := fun (s : Finset E) (c : E → Fin k) e a (d : ℕ → Fin k) =>
      @Nat.rec (fun _ => Finset V) (C s c {(p e).1, (p e).2}) (fun n X => C s c (A s c a (d n) X))
    let B :=
      ∀ (s : Finset E) e, e ∉ s → (¬ ∃ c, P (insert e s) c) →
        ∀ c a d n, P s c → 1 ≤ n →
        (M s c (p e).1 a ∨ M s c (p e).2 a) → 7 ≤ (T s c e a d 0).card →
        ∀ x ∈ T s c e a d n, ∀ y ∈ T s c e a d n, x ≠ y → ∀ b, M s c x b → ¬ M s c y b
    (∀ e, (p e).1 ≠ (p e).2) →
    (∀ x, (Finset.univ.filter fun e => I e x).card + 1 ≤ k) →
    (∃ i j : E, i ≠ j ∧ J i (p j).1 (p j).2) →
    B

theorem main : H1 → H2 → OMA.R_opg_goldbergs_conjecture_R2.H1 := by
  intro h1 h2 V E _ _ _ p k
  dsimp only
  intro hloop hdeg
  classical
  by_cases hmult : ∃ i j : E, i ≠ j ∧
      (((p i).1 = (p j).1 ∧ (p i).2 = (p j).2) ∨ ((p i).1 = (p j).2 ∧ (p i).2 = (p j).1))
  · exact h2 V E p k hloop hdeg hmult
  · intro s e _ hncrit
    exfalso
    apply hncrit
    let edgeMap : E → Sym2 V := fun f => s((p f).1, (p f).2)
    have hinj : Function.Injective edgeMap := by
      intro i j hij
      by_contra hne
      apply hmult
      refine ⟨i, j, hne, ?_⟩
      exact Sym2.eq_iff.mp hij
    let S : Finset (Sym2 V) := Finset.univ.image edgeMap
    have hS_nd : ∀ f ∈ S, ¬ f.IsDiag := by
      intro f hf
      rw [Finset.mem_image] at hf
      obtain ⟨i, _, rfl⟩ := hf
      exact mt Sym2.mk_isDiag_iff.mp (hloop i)
    have hS_deg : ∀ v : V, (S.filter (fun f => v ∈ f)).card + 1 ≤ k := by
      intro v
      have hcard : (S.filter (fun f => v ∈ f)).card =
          (Finset.univ.filter (fun i : E => (p i).1 = v ∨ (p i).2 = v)).card := by
        have himg : S.filter (fun f => v ∈ f) =
            (Finset.univ.filter (fun i : E => (p i).1 = v ∨ (p i).2 = v)).image edgeMap := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, S]
          constructor
          · rintro ⟨⟨i, rfl⟩, hv⟩
            rw [Sym2.mem_iff] at hv
            exact ⟨i, hv.imp Eq.symm Eq.symm, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            refine ⟨⟨i, rfl⟩, ?_⟩
            rw [Sym2.mem_iff]
            exact hi.imp Eq.symm Eq.symm
        rw [himg, Finset.card_image_of_injective _ hinj]
      rw [hcard]
      exact hdeg v
    obtain ⟨c, hc⟩ := h1 V S k hS_nd hS_deg
    refine ⟨fun i => c (edgeMap i), fun i _ j _ hne ⟨x, hix, hjx⟩ => ?_⟩
    apply hc (edgeMap i) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (edgeMap j) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun h => hne (hinj h))
    refine ⟨x, ?_, ?_⟩
    · rw [Sym2.mem_iff]; exact hix.imp Eq.symm Eq.symm
    · rw [Sym2.mem_iff]; exact hjx.imp Eq.symm Eq.symm

end OMA.R_opg_goldbergs_conjecture_R2_H1_R1
