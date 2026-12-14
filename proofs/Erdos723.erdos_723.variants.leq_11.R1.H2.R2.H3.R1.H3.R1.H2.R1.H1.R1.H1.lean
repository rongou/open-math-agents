import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- The fixed masks and incidence conventions are from the merged reduction, PR 35915.
open Finset

-- Enumerate the members of the specified finite set for bounded universal checks.
private instance (priority := 2000) catalogueAll {α : Type} (s : Finset α) (p : α → Prop)
    [DecidablePred p] : Decidable (∀ x ∈ s, p x) := Finset.decidableDforallFinset

private abbrev P := Fin 111
private def base : Finset P := ([0,1,2,3,4,5] : List P).toFinset
private def X1 : Fin 15 → Finset P := ![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}]
private def X0 : Fin 15 → Finset (Finset P) := ![{X1 0, X1 14, X1 9}, {X1 0, X1 10, X1 13}, {X1 0, X1 11, X1 12}, {X1 1, X1 14, X1 6}, {X1 1, X1 13, X1 7}, {X1 1, X1 12, X1 8}, {X1 14, X1 2, X1 5}, {X1 11, X1 2, X1 7}, {X1 10, X1 2, X1 8}, {X1 13, X1 3, X1 5}, {X1 11, X1 3, X1 6}, {X1 3, X1 8, X1 9}, {X1 12, X1 4, X1 5}, {X1 10, X1 4, X1 6}, {X1 4, X1 7, X1 9}]
private def X2 : Fin 60 → Finset (Finset (Finset P)) := ![{X0 0, X0 4}, {X0 0, X0 5}, {X0 0, X0 7}, {X0 0, X0 8}, {X0 0, X0 9}, {X0 0, X0 10}, {X0 0, X0 12}, {X0 0, X0 13}, {X0 1, X0 3}, {X0 1, X0 5}, {X0 1, X0 6}, {X0 1, X0 7}, {X0 1, X0 10}, {X0 1, X0 11}, {X0 1, X0 12}, {X0 1, X0 14}, {X0 2, X0 3}, {X0 2, X0 4}, {X0 2, X0 6}, {X0 2, X0 8}, {X0 2, X0 9}, {X0 11, X0 2}, {X0 13, X0 2}, {X0 14, X0 2}, {X0 3, X0 7}, {X0 3, X0 8}, {X0 3, X0 9}, {X0 11, X0 3}, {X0 12, X0 3}, {X0 14, X0 3}, {X0 4, X0 6}, {X0 4, X0 8}, {X0 10, X0 4}, {X0 11, X0 4}, {X0 12, X0 4}, {X0 13, X0 4}, {X0 5, X0 6}, {X0 5, X0 7}, {X0 5, X0 9}, {X0 10, X0 5}, {X0 13, X0 5}, {X0 14, X0 5}, {X0 10, X0 6}, {X0 11, X0 6}, {X0 13, X0 6}, {X0 14, X0 6}, {X0 7, X0 9}, {X0 11, X0 7}, {X0 12, X0 7}, {X0 13, X0 7}, {X0 8, X0 9}, {X0 10, X0 8}, {X0 12, X0 8}, {X0 14, X0 8}, {X0 13, X0 9}, {X0 14, X0 9}, {X0 10, X0 12}, {X0 10, X0 14}, {X0 11, X0 12}, {X0 11, X0 13}]
private def matching (M : Finset (Finset P)) : Prop :=
  M.card = 3 ∧ (∀ e ∈ M, e ⊆ base ∧ e.card = 2) ∧
    ∀ l ∈ base, ∃! e, e ∈ M ∧ l ∈ e
private def valid (C : Finset (Finset (Finset P))) : Prop :=
  C.card = 2 ∧ (∀ M ∈ C, matching M) ∧
    ∀ M ∈ C, ∀ N ∈ C, M ≠ N → Disjoint M N


private def allM := Finset.univ.image X0
private def allC := Finset.univ.image X2

private theorem pairOK (g : Fin 15) : X1 g ∈ base.powersetCard 2 := by
  exact (by decide +kernel : ∀ g, X1 g ∈ base.powersetCard 2) g

private theorem mediumOK (j : Fin 15) : matching (X0 j) := by
  have cert : ∀ i, (X0 i).card = 3 ∧
      (∀ e ∈ X0 i, e ⊆ base ∧ e.card = 2) ∧
      ∀ x ∈ base, ∃ e ∈ X0 i, x ∈ e ∧
        ∀ f ∈ X0 i, x ∈ f → f = e := by decide +kernel
  obtain ⟨a,b,c⟩ := cert j
  refine ⟨a,b, fun x hx => ?_⟩
  obtain ⟨e, he, hx', h⟩ := c x hx
  exact ⟨e, ⟨he,hx'⟩, fun f hf => h f hf.1 hf.2⟩

private theorem exteriorOK (p : Fin 60) : valid (X2 p) := by
  have cert : ∀ i, (X2 i).card = 2 ∧ (X2 i ⊆ allM) ∧
      ∀ m ∈ X2 i, ∀ n ∈ X2 i, m ≠ n → Disjoint m n := by decide +kernel
  obtain ⟨a,b,c⟩ := cert p
  refine ⟨a,fun m hm => ?_,c⟩
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (b hm)
  exact mediumOK j

private theorem matchComplete {M : Finset (Finset P)} (h : matching M) : M ∈ allM := by
  have hsub : M ⊆ base.powersetCard 2 := fun e he => mem_powersetCard.mpr (h.2.1 e he)
  have hc : M ∈ (base.powersetCard 2).powersetCard 3 := mem_powersetCard.mpr ⟨hsub,h.1⟩
  have cert : ∀ m ∈ (base.powersetCard 2).powersetCard 3,
      (∀ x ∈ base, ∃ e ∈ m, x ∈ e) → m ∈ allM := by decide +kernel
  apply cert M hc
  intro x hx
  obtain ⟨e,he,_⟩ := h.2.2 x hx
  exact ⟨e,he⟩

private theorem labelComplete {C : Finset (Finset (Finset P))} (h : valid C) :
    ∃ p, X2 p = C := by
  have hc : C ∈ allM.powersetCard 2 := mem_powersetCard.mpr
    ⟨fun m hm => matchComplete (h.2.1 m hm), h.1⟩
  have cert : ∀ c ∈ allM.powersetCard 2,
      (∀ m ∈ c, ∀ n ∈ c, m ≠ n → Disjoint m n) → c ∈ allC := by decide +kernel
  obtain ⟨p,_,hp⟩ := Finset.mem_image.mp (cert C hc h.2.2)
  exact ⟨p,hp⟩

private def allowed (g : Fin 15) (p : Fin 60) := (0xfffc3ef80fafa00f3bbfb03bed00eeaeefc0bef00bdbdcf43b5efe00e7db781eef77db7007715f55fdd75f5f003c3740d75d7ddf5d5c1dd01e7d77fa4b5ea76c0beee5fa2a83ababebbbaf00cccf3cf3f3f3f033333cf3cfcfcffc003cf3cf3f3f3ffffc0000fcfcfcfffffffff000000:Nat).testBit (60 * g.val + p.val) = true
private def required (g m : Fin 15) := (0x1fedbef6efdbf6f77bf5bff76df7edf6fdf6df8fffe3fff8fffe3fff8:Nat).testBit (15 * g.val + m.val) = true
private def endpoint (p : Fin 60) (m : Fin 15) := (0x5000600220014008400880208011000a000c01040108011000a0202020401080110201020200840088005000604020404040804100220014200410081010082008400888008801040202040208011000a000c80044008401040201040108011000a400240042008201020202040108011:Nat).testBit (15 * p.val + m.val) = true

private theorem groupInj : ∀ i j, X1 i = X1 j → i = j := by decide +kernel
private theorem labelInj : ∀ i j, X2 i = X2 j → i = j := by decide +kernel
private theorem tableA : ∀ g p, allowed g p ↔ ∀ m ∈ X2 p, X1 g ∉ m := by 
  unfold allowed
  decide +kernel
private theorem tableR : ∀ g m, required g m ↔ X1 g ∉ X0 m := by 
  unfold required
  decide +kernel
private theorem tableE : ∀ p m, endpoint p m ↔ X0 m ∈ X2 p := by 
  unfold endpoint
  decide +kernel

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  refine ⟨X0, X2, fun i => ⟨X1 i, pairOK i⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact groupInj i j (congrArg Subtype.val h)
  · intro i j h
    exact labelInj i j h
  · intro C h
    exact labelComplete h
  · exact mediumOK
  · exact exteriorOK
  · exact tableA
  · exact tableR
  · exact tableE
