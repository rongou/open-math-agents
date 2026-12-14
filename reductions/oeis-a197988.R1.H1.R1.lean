import OMAReductions.R_oeis_a197988_R1
import Mathlib
/-! Transfer counts of fixed markings along explicit equivalences. -/
-- Source: reductions/oeis-a197988.R1.lean
namespace OMA.R_oeis_a197988_R1_H1_R1
open OMA.S_oeis_a197988 PowerSeries MulAction
open scoped Pointwise
private noncomputable def corner (n : ℕ) (c : Classes (boundary n)) : Subgroup (Equiv.Perm (Fin 3)) := by
    classical
    let M := c.out.val
    let d := if h : ∃ z ∈ outside M, boundaryWord M z = boundary n ∨
        boundaryWord M z = (boundary n).reverse then Classical.choose h else M.root
    let corners (i : Fin 3) : Set (Fin M.size) :=
      let j := (2*n+1)*i.val
      let k := if boundaryWord M d = boundary n then j else (boundary n).length-2-j
      let z := (face M ^ k) d
      {z,M.flip z}
    let D : Subgroup (Equiv.Perm (Fin M.size)) :=
      Subgroup.centralizer {M.flip} ⊓
      (stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn,M.turn⁻¹} : Set _)).comap
        (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
      stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}
    exact Subgroup.closure {s | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)}

private noncomputable def plain (n : ℕ) :=
  Nat.card (Σ c : Classes (boundary n), (Equiv.Perm (Fin 3)) ⧸ corner n c)

private lemma identity_count (n : ℕ) :
    Nat.card (Σ c : Classes (boundary n),
      fixedBy ((Equiv.Perm (Fin 3)) ⧸ corner n c) (1 : Equiv.Perm (Fin 3))) = plain n := by
  apply Nat.card_congr
  refine Equiv.sigmaCongrRight (fun c => ?_)
  exact ⟨fun x => x.val, fun x => ⟨x, by rw [mem_fixedBy, one_smul]⟩,
    fun x => Subtype.ext rfl, fun _ => rfl⟩

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Nonempty (Classes (boundary n)) ∧ Finite (Classes (boundary n))

def H2 : Prop :=
  (PowerSeries.mk fun n : ℕ => if n=0 then 0 else (plain n : ℚ)) *
    ((1-X)^4*(1+X+X^2)) = X*(X^4+2*X^3+6*X^2+2*X+1)

theorem main : H1 → H2 → OMA.R_oeis_a197988_R1.H1 := by
  intro classes series
  refine ⟨plain, ?_, series⟩
  intro n hn
  obtain ⟨hne, hfin⟩ := classes n hn
  letI : Finite (Classes (boundary n)) := hfin
  obtain ⟨c⟩ := hne
  letI : Nonempty (Σ u : Classes (boundary n), (Equiv.Perm (Fin 3)) ⧸ corner n u) :=
    ⟨⟨c, QuotientGroup.mk (s := corner n c) (1 : Equiv.Perm (Fin 3))⟩⟩
  exact ⟨Nat.card_pos, identity_count n⟩

end OMA.R_oeis_a197988_R1_H1_R1
