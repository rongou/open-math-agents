import OMAStatements.S_arxiv_2609_32065
import Mathlib

namespace OMA.P32065
open OMA.S_arxiv_2609_32065

theorem tPos_inv (k : Fin 4) : tPos (tPos k) = k := by revert k; decide
theorem rtPos_inv (k : Fin 4) : rtPos (rtPos k) = k := by revert k; decide

theorem image_inv_iff {α : Type*} [DecidableEq α] (σ : α → α) (hσ : ∀ x, σ (σ x) = x)
    (S : Finset α) : S.image σ = S ↔ ∀ x, (σ x ∈ S ↔ x ∈ S) := by
  have key : ∀ x, x ∈ S.image σ ↔ σ x ∈ S := by
    intro x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [hσ]
    · intro h
      exact ⟨σ x, h, hσ x⟩
  constructor
  · intro h x
    rw [← key, h]
  · intro h
    ext x
    rw [key, h]

def E (r : ℕ) : Finset (Fin r × Fin 4) ≃ (Fin r → Fin 4 → Bool) where
  toFun S j k := decide ((j, k) ∈ S)
  invFun f := Finset.univ.filter (fun p => f p.1 p.2 = true)
  left_inv S := by ext p; simp
  right_inv f := by funext j k; simp

theorem card_inv (r : ℕ) (Q : (Fin 4 → Bool) → Prop) [DecidablePred Q] :
    (Finset.univ.filter (fun S : Finset (Fin r × Fin 4) => ∀ j, Q (E r S j))).card
      = (Fintype.card {g // Q g}) ^ r := by
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr ((E r).subtypeEquiv (p := fun S => ∀ j, Q (E r S j))
    (q := fun f => ∀ j, Q (f j)) (fun S => Iff.rfl))]
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi)]
  simp [Fintype.card_pi]

theorem tA (r : ℕ) (S : Finset (Fin r × Fin 4)) :
    S.image tAct = S ↔ ∀ j, (fun g : Fin 4 → Bool => ∀ k, g (tPos k) = g k) (E r S j) := by
  rw [image_inv_iff tAct (fun x => by simp [tAct, tPos_inv])]
  simp [E, tAct, Prod.forall]

theorem rtA (r : ℕ) (S : Finset (Fin r × Fin 4)) :
    S.image rtAct = S ↔ ∀ j, (fun g : Fin 4 → Bool => ∀ k, g (rtPos k) = g k) (E r S j) := by
  rw [image_inv_iff rtAct (fun x => by simp [rtAct, rtPos_inv])]
  simp [E, rtAct, Prod.forall]

theorem c1 : Fintype.card {g : Fin 4 → Bool // ∀ k, g (tPos k) = g k} = 4 := by decide +kernel
theorem c2 : Fintype.card {g : Fin 4 → Bool // ∀ k, g (rtPos k) = g k} = 4 := by decide +kernel
theorem c3 : Fintype.card {g : Fin 4 → Bool // (∀ k, g (tPos k) = g k) ∧ ∀ k, g (rtPos k) = g k} = 2 := by
  decide +kernel

end OMA.P32065

open OMA.P32065 OMA.S_arxiv_2609_32065 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_32065.main := by
  intro r
  set A := Finset.univ.filter (fun S : Finset (Fin r × Fin 4) => S.image tAct = S) with hA
  set B := Finset.univ.filter (fun S : Finset (Fin r × Fin 4) => S.image rtAct = S) with hB
  have hAc : A.card = 4 ^ r := by
    rw [hA, Finset.filter_congr (fun S _ => tA r S)]
    exact (card_inv r (fun g : Fin 4 → Bool => ∀ k, g (tPos k) = g k)).trans (by rw [c1])
  have hBc : B.card = 4 ^ r := by
    rw [hB, Finset.filter_congr (fun S _ => rtA r S)]
    exact (card_inv r (fun g : Fin 4 → Bool => ∀ k, g (rtPos k) = g k)).trans (by rw [c2])
  have hIc : (A ∩ B).card = 2 ^ r := by
    rw [hA, hB, ← Finset.filter_and]
    rw [Finset.filter_congr (fun S _ => (and_congr (tA r S) (rtA r S)).trans forall_and.symm)]
    exact (card_inv r (fun g : Fin 4 → Bool => (∀ k, g (tPos k) = g k) ∧ ∀ k, g (rtPos k) = g k)).trans (by rw [c3])
  have hU := Finset.card_union_add_card_inter A B
  have hset : (Finset.univ.filter (fun S : Finset (Fin r × Fin 4) =>
      S.Nonempty ∧ (S.image tAct = S ∨ S.image rtAct = S))) = (A ∪ B).erase ∅ := by
    ext S
    simp [hA, hB, Finset.nonempty_iff_ne_empty]
  have hmem : (∅ : Finset (Fin r × Fin 4)) ∈ A ∪ B := by simp [hA]
  rw [hset, Finset.card_erase_of_mem hmem]
  omega
