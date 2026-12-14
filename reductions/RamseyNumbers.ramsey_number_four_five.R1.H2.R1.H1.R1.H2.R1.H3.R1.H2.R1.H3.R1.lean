import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# Splitting the degree-free Paley-17 gluing with four pivot neighbours inside `L`

The parent step is the labelled gluing with vertex `0` adjacent exactly to `1..6`, Paley 17 on
`7..23`, `L = {0,1,2,3,4} ∪ M` with `M` a five-subset of the block, `L` triangle-free and the rest
without an independent four-set. Its kernel certificates (twenty orbits of `M` under the affine
automorphisms of Paley 17) do not fit one proof file, so the case is split by two properties of `M`
read off the Paley graph: some vertex of `M` has three neighbours inside `M` (`H1`, eight orbits);
otherwise some vertex of `M` has none (`H2`, six orbits) or every vertex has one or two (`H3`, six
orbits). Every part keeps all hypotheses of the parent. Proofs of the parts: fleet worker r45-a2,
built on r45-a4's gluing proof, r45-b2's and r45-b4's K-generalisations and certificate scripts.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-- Some vertex of `M` has three neighbours inside `M`. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 5 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 5 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 5 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    (∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, ∃ w ∈ M, y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj x w) →
    False

/-- No vertex of `M` has three neighbours inside `M`, and some vertex of `M` has none. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 5 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 5 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 5 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    ¬ (∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, ∃ w ∈ M, y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj x w) →
    (∃ x ∈ M, ∀ y ∈ M, ¬ G.Adj x y) →
    False

/-- Every vertex of `M` has one or two neighbours inside `M`. -/
def H3 : Prop :=
  ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 5 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 5 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 5 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    ¬ (∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, ∃ w ∈ M, y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj x w) →
    ¬ (∃ x ∈ M, ∀ y ∈ M, ¬ G.Adj x y) →
    False

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro hA hB hC G hK hI h0 hblk M hM hc tri ind
  by_cases d : (∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, ∃ w ∈ M, y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj x w)
  · exact hA G hK hI h0 hblk M hM hc tri ind d
  · by_cases i : (∃ x ∈ M, ∀ y ∈ M, ¬ G.Adj x y)
    · exact hB G hK hI h0 hblk M hM hc tri ind d i
    · exact hC G hK hI h0 hblk M hM hc tri ind d i

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
