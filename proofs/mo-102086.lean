import OMAStatements.S_mo_102086
import Mathlib

open Finset
open scoped BigOperators
open OMA.S_mo_102086

namespace Mo102086Proof

private lemma card_ne_fin {q : ℕ} (a : Fin q) :
    Fintype.card {x : Fin q // x ≠ a} = q - 1 := by
  have h1 : Fintype.card {x : Fin q // x ≠ a} = (Finset.univ.filter (fun x : Fin q => x ≠ a)).card :=
    Fintype.card_subtype _
  have h2 : Finset.univ.filter (fun x : Fin q => x ≠ a) = Finset.univ.erase a := by
    ext x; simp [Finset.mem_erase]
  rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]

private lemma card_ne_two_fin {q : ℕ} {a b : Fin q} (hab : a ≠ b) :
    Fintype.card {x : Fin q // x ≠ a ∧ x ≠ b} = q - 2 := by
  have h1 : Fintype.card {x : Fin q // x ≠ a ∧ x ≠ b} =
      (Finset.univ.filter (fun x : Fin q => x ≠ a ∧ x ≠ b)).card :=
    Fintype.card_subtype _
  have h2 : Finset.univ.filter (fun x : Fin q => x ≠ a ∧ x ≠ b) = (Finset.univ.erase a).erase b := by
    ext x; simp [Finset.mem_erase, and_comm]
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [h1, h2, Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_fin]
  omega

private lemma card_words_with_diffSet {q length : ℕ} (S : Finset (Fin length))
    (w : Word q length) :
    (Finset.univ.filter fun c : Word q length => Finset.univ.filter (fun k => c k ≠ w k) = S).card =
      (q - 1) ^ S.card := by
  rw [← Fintype.card_subtype]
  let e : {c : Word q length // Finset.univ.filter (fun k => c k ≠ w k) = S} ≃
      (∀ k : S, {a : Fin q // a ≠ w k.1}) :=
    { toFun := fun c k =>
        ⟨c.1 k.1, by
          have hk : k.1 ∈ Finset.univ.filter (fun j => c.1 j ≠ w j) := c.2.symm ▸ k.2
          exact (Finset.mem_filter.mp hk).2⟩
      invFun := fun f =>
        ⟨fun k => if hk : k ∈ S then (f ⟨k, hk⟩).1 else w k, by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hk : k ∈ S
          · simp [hk, (f ⟨k, hk⟩).2]
          · simp [hk]⟩
      left_inv := by
        rintro ⟨c, hc⟩
        apply Subtype.ext
        funext k
        by_cases hk : k ∈ S
        · simp [hk]
        · simp only [dif_neg hk]
          have hnot : k ∉ Finset.univ.filter (fun j => c j ≠ w j) := hc ▸ hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
          exact hnot.symm
      right_inv := by
        intro f
        funext k
        apply Subtype.ext
        simp [k.2] }
  rw [Fintype.card_congr e, Fintype.card_pi]
  simp_rw [card_ne_fin]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

private lemma card_shell {q length : ℕ} (w : Word q length) (d : ℕ) :
    (Finset.univ.filter fun c : Word q length => hammingDist c w = d).card =
      shellSize q length d := by
  have hpart : Finset.univ.filter (fun c : Word q length => hammingDist c w = d) =
      (Finset.powersetCard d (Finset.univ : Finset (Fin length))).biUnion
        (fun S => Finset.univ.filter fun c : Word q length =>
          Finset.univ.filter (fun k => c k ≠ w k) = S) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro h
      refine ⟨Finset.univ.filter (fun k => c k ≠ w k), h, rfl⟩
    · rintro ⟨S, hSc, rfl⟩
      exact hSc
  rw [hpart, Finset.card_biUnion]
  · simp_rw [card_words_with_diffSet]
    have hcongr : ∑ S ∈ Finset.powersetCard d (Finset.univ : Finset (Fin length)), (q - 1) ^ S.card =
        ∑ _S ∈ Finset.powersetCard d (Finset.univ : Finset (Fin length)), (q - 1) ^ d :=
      Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
    rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, shellSize]
  · intro S₁ _ S₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    have h1 := (Finset.mem_filter.mp hc1).2
    have h2 := (Finset.mem_filter.mp hc2).2
    exact hne (h1.symm.trans h2)

private lemma card_ball {q length : ℕ} (w : Word q length) (radius : ℕ) :
    (Finset.univ.filter fun c : Word q length => hammingDist c w ≤ radius).card =
      ballVolume q length radius := by
  have hpart : Finset.univ.filter (fun c : Word q length => hammingDist c w ≤ radius) =
      (Finset.range (min length radius + 1)).biUnion
        (fun d => Finset.univ.filter fun c : Word q length => hammingDist c w = d) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro h
      have hle : hammingDist c w ≤ length := by
        simpa using hammingDist_le_card_fintype (x := c) (y := w)
      exact ⟨hammingDist c w, by omega, rfl⟩
    · rintro ⟨d, hd, hEq⟩
      omega
  rw [hpart, Finset.card_biUnion]
  · simp_rw [card_shell]
    rfl
  · intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    exact hne ((Finset.mem_filter.mp hc1).2.symm.trans (Finset.mem_filter.mp hc2).2)

private lemma card_ball_inter {q length : ℕ} (w₁ w₂ : Word q length) (radius : ℕ) :
    (Finset.univ.filter fun c : Word q length =>
      hammingDist c w₁ ≤ radius ∧ hammingDist c w₂ ≤ radius).card =
      intersectionVolume q length radius (hammingDist w₁ w₂) := by
  let D : Finset (Fin length) := Finset.univ.filter fun k => w₁ k ≠ w₂ k
  let E : Finset (Fin length) := Dᶜ
  have hD_card : D.card = hammingDist w₁ w₂ := rfl
  let d : ℕ := hammingDist w₁ w₂
  have hE_card : E.card = length - d := by
    have h1 : E.card = length - D.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    simpa [hD_card, d] using h1
  have hDE_disj : Disjoint D E := disjoint_compl_right
  have hDE_union : D ∪ E = Finset.univ := Finset.union_compl D
  let σ : E ≃ Fin (length - d) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hE_card])
  let wE : Word q (length - d) := fun m => w₁ (σ.symm m).1
  have hE_eq : ∀ k ∈ E, w₁ k = w₂ k := by
    intro k hk
    have hnot : k ∉ D := Finset.mem_compl.mp hk
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    exact hnot
  have hdist_split : ∀ c : Word q length,
      let A := D.filter fun k => c k = w₁ k
      let B := D.filter fun k => c k = w₂ k
      let e := hammingDist (fun m : Fin (length - d) => c (σ.symm m).1) wE
      hammingDist c w₁ = (d - A.card) + e ∧ hammingDist c w₂ = (d - B.card) + e := by
    intro c A B e
    have he_eq : e = (E.filter fun k => c k ≠ w₁ k).card := by
      change (Finset.univ.filter fun m : Fin (length - d) => c (σ.symm m).1 ≠ w₁ (σ.symm m).1).card =
        (E.filter fun k => c k ≠ w₁ k).card
      rw [← Fintype.card_subtype, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun m => ⟨(σ.symm m.1).1, Finset.mem_filter.mpr ⟨(σ.symm m.1).2, m.2⟩⟩
          invFun := fun k => ⟨σ ⟨k.1, (Finset.mem_filter.mp k.2).1⟩, by
            simpa using (Finset.mem_filter.mp k.2).2⟩
          left_inv := fun m => by apply Subtype.ext; simp
          right_inv := fun k => by apply Subtype.ext; simp }
    have h1 : hammingDist c w₁ = (D.filter fun k => c k ≠ w₁ k).card + (E.filter fun k => c k ≠ w₁ k).card := by
      change (Finset.univ.filter fun k => c k ≠ w₁ k).card = _
      rw [← hDE_union, Finset.filter_union, Finset.card_union_of_disjoint
        (hDE_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have h2 : hammingDist c w₂ = (D.filter fun k => c k ≠ w₂ k).card + (E.filter fun k => c k ≠ w₂ k).card := by
      change (Finset.univ.filter fun k => c k ≠ w₂ k).card = _
      rw [← hDE_union, Finset.filter_union, Finset.card_union_of_disjoint
        (hDE_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hDA : (D.filter fun k => c k ≠ w₁ k).card = d - A.card := by
      have := Finset.card_filter_add_card_filter_not (s := D) (p := fun k => c k = w₁ k)
      dsimp [A]; omega
    have hDB : (D.filter fun k => c k ≠ w₂ k).card = d - B.card := by
      have := Finset.card_filter_add_card_filter_not (s := D) (p := fun k => c k = w₂ k)
      dsimp [B]; omega
    have hE12 : (E.filter fun k => c k ≠ w₂ k) = (E.filter fun k => c k ≠ w₁ k) := by
      ext k
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨hk, hne⟩ <;> refine ⟨hk, ?_⟩
      · rwa [hE_eq k hk]
      · rwa [← hE_eq k hk]
    rw [h1, h2, hDA, hDB, hE12, he_eq]
    exact ⟨rfl, rfl⟩
  have hpart_ij :
      (Finset.univ.filter fun c : Word q length => hammingDist c w₁ ≤ radius ∧ hammingDist c w₂ ≤ radius) =
      (Finset.range (d + 1)).biUnion fun i =>
        (Finset.range (d - i + 1)).biUnion fun j =>
          Finset.univ.filter fun c : Word q length =>
            (D.filter fun k => c k = w₁ k).card = i ∧
            (D.filter fun k => c k = w₂ k).card = j ∧
            hammingDist c w₁ ≤ radius ∧ hammingDist c w₂ ≤ radius := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro h
      let A := D.filter fun k => c k = w₁ k
      let B := D.filter fun k => c k = w₂ k
      have hdisjAB : Disjoint A B := by
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro k hkA hkB
        have hkD : k ∈ D := (Finset.mem_filter.mp hkA).1
        have hne : w₁ k ≠ w₂ k := (Finset.mem_filter.mp hkD).2
        exact hne ((Finset.mem_filter.mp hkA).2.symm.trans (Finset.mem_filter.mp hkB).2)
      have hABsub : A ∪ B ⊆ D := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hsum_le : A.card + B.card ≤ d := by
        rw [← Finset.card_union_of_disjoint hdisjAB]
        exact Finset.card_le_card hABsub
      exact ⟨A.card, by omega, B.card, by omega, rfl, rfl, h.1, h.2⟩
    · rintro ⟨i, _, j, _, _, _, h1, h2⟩
      exact ⟨h1, h2⟩
  rw [hpart_ij, Finset.card_biUnion]
  · unfold intersectionVolume
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj_le : j ≤ d - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      split_ifs with hrad
      · let r' := radius - (d - min i j)
        have hpart_AB :
            (Finset.univ.filter fun c : Word q length =>
              (D.filter fun k => c k = w₁ k).card = i ∧
              (D.filter fun k => c k = w₂ k).card = j ∧
              hammingDist c w₁ ≤ radius ∧ hammingDist c w₂ ≤ radius) =
            (D.powersetCard i).biUnion fun A =>
              ((D \ A).powersetCard j).biUnion fun B =>
                Finset.univ.filter fun c : Word q length =>
                  (D.filter fun k => c k = w₁ k) = A ∧
                  (D.filter fun k => c k = w₂ k) = B ∧
                  hammingDist (fun m : Fin (length - d) => c (σ.symm m).1) wE ≤ r' := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_powersetCard]
          constructor
          · rintro ⟨hAc, hBc, hd1, hd2⟩
            let A := D.filter fun k => c k = w₁ k
            let B := D.filter fun k => c k = w₂ k
            have hAsub : A ⊆ D := Finset.filter_subset _ _
            have hBsub : B ⊆ D \ A := by
              intro k hk
              rw [Finset.mem_sdiff]
              refine ⟨(Finset.mem_filter.mp hk).1, ?_⟩
              intro hkA
              have hne : w₁ k ≠ w₂ k := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
              exact hne ((Finset.mem_filter.mp hkA).2.symm.trans (Finset.mem_filter.mp hk).2)
            have hsp := hdist_split c
            refine ⟨A, ⟨hAsub, hAc⟩, B, ⟨hBsub, hBc⟩, rfl, rfl, ?_⟩
            dsimp [r']
            omega
          · rintro ⟨A, ⟨_, hAc⟩, B, ⟨_, hBc⟩, hAeq, hBeq, he_le⟩
            have hsp := hdist_split c
            refine ⟨hAeq ▸ hAc, hBeq ▸ hBc, ?_, ?_⟩
            · dsimp [d, r'] at hsp he_le ⊢; rw [hAeq, hAc] at hsp; omega
            · dsimp [d, r'] at hsp he_le ⊢; rw [hBeq, hBc] at hsp; omega
        rw [hpart_AB, Finset.card_biUnion]
        · have hinner : ∀ A ∈ D.powersetCard i,
              (((D \ A).powersetCard j).biUnion fun B =>
                Finset.univ.filter fun c : Word q length =>
                  (D.filter fun k => c k = w₁ k) = A ∧
                  (D.filter fun k => c k = w₂ k) = B ∧
                  hammingDist (fun m : Fin (length - d) => c (σ.symm m).1) wE ≤ r').card =
              (d - i).choose j * (q - 2) ^ (d - i - j) * ballVolume q (length - d) r' := by
            intro A hA
            have hAsub : A ⊆ D := (Finset.mem_powersetCard.mp hA).1
            have hAc : A.card = i := (Finset.mem_powersetCard.mp hA).2
            rw [Finset.card_biUnion]
            · have hfix : ∀ B ∈ (D \ A).powersetCard j,
                  (Finset.univ.filter fun c : Word q length =>
                    (D.filter fun k => c k = w₁ k) = A ∧
                    (D.filter fun k => c k = w₂ k) = B ∧
                    hammingDist (fun m : Fin (length - d) => c (σ.symm m).1) wE ≤ r').card =
                  (q - 2) ^ (d - i - j) * ballVolume q (length - d) r' := by
                intro B hB
                have hBsub : B ⊆ D \ A := (Finset.mem_powersetCard.mp hB).1
                have hBc : B.card = j := (Finset.mem_powersetCard.mp hB).2
                let R : Finset (Fin length) := (D \ A) \ B
                have hR_card : R.card = d - i - j := by
                  rw [Finset.card_sdiff_of_subset hBsub, Finset.card_sdiff_of_subset hAsub, hD_card, hAc, hBc]
                rw [← Fintype.card_subtype]
                let mkW : ((∀ k : R, {a : Fin q // a ≠ w₁ k.1 ∧ a ≠ w₂ k.1}) ×
                    {cE : Word q (length - d) // hammingDist cE wE ≤ r'}) → Word q length :=
                  fun ⟨fR, cE⟩ k =>
                    if hkA : k ∈ A then w₁ k
                    else if hkB : k ∈ B then w₂ k
                    else if hkR : k ∈ R then (fR ⟨k, hkR⟩).1
                    else cE.1 (σ ⟨k, by
                      rw [Finset.mem_compl]
                      intro hkD
                      exact hkR (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hkD, hkA⟩, hkB⟩)⟩)
                let eqv :
                    {c : Word q length //
                      (D.filter fun k => c k = w₁ k) = A ∧
                      (D.filter fun k => c k = w₂ k) = B ∧
                      hammingDist (fun m : Fin (length - d) => c (σ.symm m).1) wE ≤ r'} ≃
                    ((∀ k : R, {a : Fin q // a ≠ w₁ k.1 ∧ a ≠ w₂ k.1}) ×
                      {cE : Word q (length - d) // hammingDist cE wE ≤ r'}) :=
                  { toFun := fun c =>
                      (fun k => ⟨c.1 k.1, by
                        have hkR : k.1 ∈ (D \ A) \ B := k.2
                        have hkDA : k.1 ∈ D \ A := (Finset.mem_sdiff.mp hkR).1
                        have hkD : k.1 ∈ D := (Finset.mem_sdiff.mp hkDA).1
                        have hkA : k.1 ∉ A := (Finset.mem_sdiff.mp hkDA).2
                        have hkB : k.1 ∉ B := (Finset.mem_sdiff.mp hkR).2
                        refine ⟨?_, ?_⟩
                        · intro h1; exact hkA (c.2.1 ▸ Finset.mem_filter.mpr ⟨hkD, h1⟩)
                        · intro h2; exact hkB (c.2.2.1 ▸ Finset.mem_filter.mpr ⟨hkD, h2⟩)⟩,
                       ⟨fun m => c.1 (σ.symm m).1, c.2.2.2⟩)
                    invFun := fun p =>
                      ⟨mkW p, by
                        rcases p with ⟨fR, cE⟩
                        have hAeq : (D.filter fun k => mkW (fR, cE) k = w₁ k) = A := by
                          ext k
                          simp only [Finset.mem_filter]
                          constructor
                          · rintro ⟨hkD, heq⟩
                            by_cases hkA : k ∈ A
                            · exact hkA
                            · by_cases hkB : k ∈ B
                              · simp only [mkW, dif_neg hkA, dif_pos hkB] at heq
                                exact ((Finset.mem_filter.mp hkD).2 heq.symm).elim
                              · have hkR : k ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hkD, hkA⟩, hkB⟩
                                simp only [mkW, dif_neg hkA, dif_neg hkB, dif_pos hkR] at heq
                                exact ((fR ⟨k, hkR⟩).2.1 heq).elim
                          · intro hkA
                            refine ⟨hAsub hkA, ?_⟩
                            simp [mkW, hkA]
                        have hBeq : (D.filter fun k => mkW (fR, cE) k = w₂ k) = B := by
                          ext k
                          simp only [Finset.mem_filter]
                          constructor
                          · rintro ⟨hkD, heq⟩
                            by_cases hkA : k ∈ A
                            · simp only [mkW, dif_pos hkA] at heq
                              exact ((Finset.mem_filter.mp hkD).2 heq).elim
                            · by_cases hkB : k ∈ B
                              · exact hkB
                              · have hkR : k ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hkD, hkA⟩, hkB⟩
                                simp only [mkW, dif_neg hkA, dif_neg hkB, dif_pos hkR] at heq
                                exact ((fR ⟨k, hkR⟩).2.2 heq).elim
                          · intro hkB
                            have hkDA : k ∈ D \ A := hBsub hkB
                            have hkD : k ∈ D := (Finset.mem_sdiff.mp hkDA).1
                            have hkA : k ∉ A := (Finset.mem_sdiff.mp hkDA).2
                            refine ⟨hkD, ?_⟩
                            simp [mkW, hkA, hkB]
                        have hEeq : (fun m : Fin (length - d) => mkW (fR, cE) (σ.symm m).1) = cE.1 := by
                          funext m
                          have hmE : (σ.symm m).1 ∈ E := (σ.symm m).2
                          have hmD : (σ.symm m).1 ∉ D := Finset.mem_compl.mp hmE
                          have hmA : (σ.symm m).1 ∉ A := fun h => hmD (hAsub h)
                          have hmB : (σ.symm m).1 ∉ B := fun h => hmD (Finset.mem_sdiff.mp (hBsub h)).1
                          have hmR : (σ.symm m).1 ∉ R := fun h => hmD (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
                          simp only [mkW, dif_neg hmA, dif_neg hmB, dif_neg hmR]
                          have hsub : (⟨(σ.symm m).1, hmE⟩ : E) = σ.symm m := Subtype.ext rfl
                          simp
                        refine ⟨hAeq, hBeq, ?_⟩
                        rw [hEeq]
                        exact cE.2⟩
                    left_inv := by
                      rintro ⟨c, hAeq, hBeq, _⟩
                      apply Subtype.ext
                      funext k
                      dsimp only [mkW]
                      by_cases hkA : k ∈ A
                      · simp only [dif_pos hkA]
                        have := (Finset.mem_filter.mp (hAeq.symm ▸ hkA)).2
                        exact this.symm
                      · by_cases hkB : k ∈ B
                        · simp only [dif_neg hkA, dif_pos hkB]
                          have := (Finset.mem_filter.mp (hBeq.symm ▸ hkB)).2
                          exact this.symm
                        · by_cases hkR : k ∈ R
                          · simp [hkA, hkB, hkR]
                          · simp only [dif_neg hkA, dif_neg hkB, dif_neg hkR, Equiv.symm_apply_apply]
                    right_inv := by
                      rintro ⟨fR, cE⟩
                      apply Prod.ext
                      · funext k
                        apply Subtype.ext
                        have hkR : k.1 ∈ R := k.2
                        have hkDA : k.1 ∈ D \ A := (Finset.mem_sdiff.mp hkR).1
                        have hkA : k.1 ∉ A := (Finset.mem_sdiff.mp hkDA).2
                        have hkB : k.1 ∉ B := (Finset.mem_sdiff.mp hkR).2
                        simp [mkW, hkA, hkB, hkR]
                      · apply Subtype.ext
                        funext m
                        have hmE : (σ.symm m).1 ∈ E := (σ.symm m).2
                        have hmD : (σ.symm m).1 ∉ D := Finset.mem_compl.mp hmE
                        have hmA : (σ.symm m).1 ∉ A := fun h => hmD (hAsub h)
                        have hmB : (σ.symm m).1 ∉ B := fun h => hmD (Finset.mem_sdiff.mp (hBsub h)).1
                        have hmR : (σ.symm m).1 ∉ R := fun h => hmD (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
                        simp [mkW, hmA, hmB, hmR] }
                rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_pi]
                have hprod : (∏ k : R, Fintype.card {a : Fin q // a ≠ w₁ k.1 ∧ a ≠ w₂ k.1}) =
                    (q - 2) ^ (d - i - j) := by
                  have hterm : ∀ k : R, Fintype.card {a : Fin q // a ≠ w₁ k.1 ∧ a ≠ w₂ k.1} = q - 2 := by
                    intro k
                    have hkD : k.1 ∈ D := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp k.2).1).1
                    exact card_ne_two_fin (Finset.mem_filter.mp hkD).2
                  simp_rw [hterm]
                  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hR_card]
                have hballE : Fintype.card {cE : Word q (length - d) // hammingDist cE wE ≤ r'} =
                    ballVolume q (length - d) r' := by
                  rw [Fintype.card_subtype]
                  exact card_ball wE r'
                rw [hprod, hballE]
              rw [Finset.sum_congr rfl hfix, Finset.sum_const, Finset.card_powersetCard,
                  Finset.card_sdiff_of_subset hAsub, hD_card, hAc, smul_eq_mul, mul_assoc]
            · intro B₁ _ B₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro c hc1 hc2
              exact hne ((Finset.mem_filter.mp hc1).2.2.1.symm.trans (Finset.mem_filter.mp hc2).2.2.1)
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
              hD_card, smul_eq_mul]
          ring
        · intro A₁ _ A₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro c hc1 hc2
          rcases Finset.mem_biUnion.mp hc1 with ⟨_, _, hc1'⟩
          rcases Finset.mem_biUnion.mp hc2 with ⟨_, _, hc2'⟩
          exact hne ((Finset.mem_filter.mp hc1').2.1.symm.trans (Finset.mem_filter.mp hc2').2.1)
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c _ h
        have hsp := hdist_split c
        rcases h with ⟨hAc, hBc, hd1, hd2⟩
        dsimp [d] at hsp
        rw [hAc, hBc] at hsp
        omega
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      exact hne ((Finset.mem_filter.mp hc1).2.2.1.symm.trans (Finset.mem_filter.mp hc2).2.2.1)
  · intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    rcases Finset.mem_biUnion.mp hc1 with ⟨_, _, hc1'⟩
    rcases Finset.mem_biUnion.mp hc2 with ⟨_, _, hc2'⟩
    exact hne ((Finset.mem_filter.mp hc1').2.1.symm.trans (Finset.mem_filter.mp hc2').2.1)

private def missedSize {q length draws : ℕ} (radius : ℕ) (centers : Sample q length draws) : ℕ :=
  (Finset.univ.filter fun word : Word q length =>
    ∀ i : Fin draws, ¬ hammingDist (centers i) word ≤ radius).card

private lemma covered_add_missed {q length draws : ℕ} (radius : ℕ)
    (centers : Sample q length draws) :
    coveredSize radius centers + missedSize radius centers = q ^ length := by
  unfold coveredSize missedSize
  have hnot : (Finset.univ.filter fun word : Word q length =>
      ∀ i : Fin draws, ¬ hammingDist (centers i) word ≤ radius) =
      (Finset.univ.filter fun word : Word q length =>
      ¬ ∃ i : Fin draws, hammingDist (centers i) word ≤ radius) := by
    ext word; simp
  rw [hnot, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  simp [Word]

private lemma card_sample (q length draws : ℕ) :
    Fintype.card (Sample q length draws) = (q ^ length) ^ draws := by
  simp [Sample, Word]

private lemma card_word (q length : ℕ) :
    Fintype.card (Word q length) = q ^ length := by
  simp [Word]

private lemma sum_missedSize (q length radius draws : ℕ) :
    ∑ centers : Sample q length draws, (missedSize radius centers : ℚ) =
      ((q ^ length : ℕ) : ℚ) *
        (((q ^ length : ℕ) : ℚ) - (ballVolume q length radius : ℚ)) ^ draws := by
  have h1 : ∀ centers : Sample q length draws,
      (missedSize radius centers : ℚ) =
        ∑ w : Word q length, if ∀ i : Fin draws, ¬ hammingDist (centers i) w ≤ radius then (1 : ℚ) else 0 := by
    intro centers
    unfold missedSize
    rw [Finset.sum_boole]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hterm : ∀ w : Word q length,
      (∑ centers : Sample q length draws,
        if ∀ i : Fin draws, ¬ hammingDist (centers i) w ≤ radius then (1 : ℚ) else 0) =
      (((q ^ length : ℕ) : ℚ) - (ballVolume q length radius : ℚ)) ^ draws := by
    intro w
    rw [Finset.sum_boole]
    let M : Finset (Word q length) := Finset.univ.filter fun c => ¬ hammingDist c w ≤ radius
    have hM_card : (M.card : ℚ) = ((q ^ length : ℕ) : ℚ) - (ballVolume q length radius : ℚ) := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Word q length))) (p := fun c => hammingDist c w ≤ radius)
      rw [card_ball w radius, Finset.card_univ, card_word] at hadd
      have haddQ : (ballVolume q length radius : ℚ) + (M.card : ℚ) = ((q ^ length : ℕ) : ℚ) := by
        exact_mod_cast hadd
      linarith
    have hcnt : (Finset.univ.filter fun centers : Sample q length draws =>
        ∀ i : Fin draws, ¬ hammingDist (centers i) w ≤ radius).card = M.card ^ draws := by
      rw [← Fintype.card_subtype]
      let e : {centers : Sample q length draws // ∀ i : Fin draws, ¬ hammingDist (centers i) w ≤ radius} ≃
          (Fin draws → M) :=
        { toFun := fun c i => ⟨c.1 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2 i⟩⟩
          invFun := fun f => ⟨fun i => (f i).1, fun i => (Finset.mem_filter.mp (f i).2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    rw [hcnt, Nat.cast_pow, hM_card]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, card_word, nsmul_eq_mul]

private lemma sum_missedSize_sq (q length radius draws : ℕ) :
    ∑ centers : Sample q length draws, (missedSize radius centers : ℚ) ^ 2 =
      ((q ^ length : ℕ) : ℚ) *
        ∑ d ∈ Finset.range (length + 1),
          (shellSize q length d : ℚ) *
            (((q ^ length : ℕ) : ℚ) -
              (2 * (ballVolume q length radius : ℚ) -
                (intersectionVolume q length radius d : ℚ))) ^ draws := by
  have h1 : ∀ centers : Sample q length draws,
      (missedSize radius centers : ℚ) ^ 2 =
        ∑ w₁ : Word q length, ∑ w₂ : Word q length,
          if (∀ i : Fin draws, ¬ hammingDist (centers i) w₁ ≤ radius ∧ ¬ hammingDist (centers i) w₂ ≤ radius)
          then (1 : ℚ) else 0 := by
    intro centers
    have hsq : (missedSize radius centers : ℚ) ^ 2 =
        (∑ w₁ : Word q length, if ∀ i : Fin draws, ¬ hammingDist (centers i) w₁ ≤ radius then (1 : ℚ) else 0) *
        (∑ w₂ : Word q length, if ∀ i : Fin draws, ¬ hammingDist (centers i) w₂ ≤ radius then (1 : ℚ) else 0) := by
      unfold missedSize; rw [sq, Finset.sum_boole]
    rw [hsq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    simp only [forall_and]
    split_ifs <;> simp_all
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hinner : ∀ w₁ : Word q length,
      (∑ centers : Sample q length draws, ∑ w₂ : Word q length,
        if (∀ i : Fin draws, ¬ hammingDist (centers i) w₁ ≤ radius ∧ ¬ hammingDist (centers i) w₂ ≤ radius)
        then (1 : ℚ) else 0) =
      ∑ d ∈ Finset.range (length + 1),
        (shellSize q length d : ℚ) *
          (((q ^ length : ℕ) : ℚ) -
            (2 * (ballVolume q length radius : ℚ) -
              (intersectionVolume q length radius d : ℚ))) ^ draws := by
    intro w₁
    rw [Finset.sum_comm]
    have hpair : ∀ w₂ : Word q length,
        (∑ centers : Sample q length draws,
          if (∀ i : Fin draws, ¬ hammingDist (centers i) w₁ ≤ radius ∧ ¬ hammingDist (centers i) w₂ ≤ radius)
          then (1 : ℚ) else 0) =
        (((q ^ length : ℕ) : ℚ) -
          (2 * (ballVolume q length radius : ℚ) -
            (intersectionVolume q length radius (hammingDist w₁ w₂) : ℚ))) ^ draws := by
      intro w₂
      rw [Finset.sum_boole]
      let M : Finset (Word q length) :=
        Finset.univ.filter fun c => ¬ hammingDist c w₁ ≤ radius ∧ ¬ hammingDist c w₂ ≤ radius
      have hM_card : (M.card : ℚ) =
          ((q ^ length : ℕ) : ℚ) -
            (2 * (ballVolume q length radius : ℚ) -
              (intersectionVolume q length radius (hammingDist w₁ w₂) : ℚ)) := by
        let B₁ : Finset (Word q length) := Finset.univ.filter fun c => hammingDist c w₁ ≤ radius
        let B₂ : Finset (Word q length) := Finset.univ.filter fun c => hammingDist c w₂ ≤ radius
        have hU : (B₁ ∪ B₂).card + (B₁ ∩ B₂).card = B₁.card + B₂.card :=
          Finset.card_union_add_card_inter B₁ B₂
        have hI : B₁ ∩ B₂ = Finset.univ.filter fun c => hammingDist c w₁ ≤ radius ∧ hammingDist c w₂ ≤ radius := by
          ext c; simp [B₁, B₂]
        have hcompl : M = (B₁ ∪ B₂)ᶜ := by
          ext c; simp [M, B₁, B₂]
        have hMadd : (B₁ ∪ B₂).card + M.card = q ^ length := by
          rw [hcompl, Finset.card_add_card_compl, card_word]
        have hB1 : B₁.card = ballVolume q length radius := card_ball w₁ radius
        have hB2 : B₂.card = ballVolume q length radius := card_ball w₂ radius
        have hBI : (B₁ ∩ B₂).card = intersectionVolume q length radius (hammingDist w₁ w₂) := by
          rw [hI]; exact card_ball_inter w₁ w₂ radius
        have hU_Q : ((B₁ ∪ B₂).card : ℚ) + ((B₁ ∩ B₂).card : ℚ) =
            (B₁.card : ℚ) + (B₂.card : ℚ) := by
          exact_mod_cast hU
        rw [hB1, hB2, hBI] at hU_Q
        have hM_Q : ((B₁ ∪ B₂).card : ℚ) + (M.card : ℚ) = ((q ^ length : ℕ) : ℚ) := by
          exact_mod_cast hMadd
        linarith
      have hcnt : (Finset.univ.filter fun centers : Sample q length draws =>
          ∀ i : Fin draws, ¬ hammingDist (centers i) w₁ ≤ radius ∧ ¬ hammingDist (centers i) w₂ ≤ radius).card =
          M.card ^ draws := by
        rw [← Fintype.card_subtype]
        let e : {centers : Sample q length draws //
            ∀ i : Fin draws, ¬ hammingDist (centers i) w₁ ≤ radius ∧ ¬ hammingDist (centers i) w₂ ≤ radius} ≃
            (Fin draws → M) :=
          { toFun := fun c i => ⟨c.1 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2 i⟩⟩
            invFun := fun f => ⟨fun i => (f i).1, fun i => (Finset.mem_filter.mp (f i).2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      rw [hcnt, Nat.cast_pow, hM_card]
    simp_rw [hpair]
    have hpart_w2 : (Finset.univ : Finset (Word q length)) =
        (Finset.range (length + 1)).biUnion fun d =>
          Finset.univ.filter fun w₂ : Word q length => hammingDist w₂ w₁ = d := by
      ext w₂
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, true_and, true_iff]
      have hle : hammingDist w₂ w₁ ≤ length := by
        simpa using hammingDist_le_card_fintype (x := w₂) (y := w₁)
      exact ⟨hammingDist w₂ w₁, by omega, rfl⟩
    conv_lhs => rw [hpart_w2]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun d _ => ?_
      have hcongr : ∑ w₂ ∈ Finset.univ.filter (fun w₂ : Word q length => hammingDist w₂ w₁ = d),
          (((q ^ length : ℕ) : ℚ) -
            (2 * (ballVolume q length radius : ℚ) -
              (intersectionVolume q length radius (hammingDist w₁ w₂) : ℚ))) ^ draws =
          ∑ _w₂ ∈ Finset.univ.filter (fun w₂ : Word q length => hammingDist w₂ w₁ = d),
          (((q ^ length : ℕ) : ℚ) -
            (2 * (ballVolume q length radius : ℚ) -
              (intersectionVolume q length radius d : ℚ))) ^ draws :=
        Finset.sum_congr rfl fun w₂ hw₂ => by
          rw [hammingDist_comm, (Finset.mem_filter.mp hw₂).2]
      rw [hcongr, Finset.sum_const, card_shell w₁ d, nsmul_eq_mul]
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w₂ h1' h2'
      exact hne ((Finset.mem_filter.mp h1').2.symm.trans (Finset.mem_filter.mp h2').2)
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, card_word, nsmul_eq_mul]

end Mo102086Proof

theorem OMA.solution : type_of% @OMA.S_mo_102086.main := by
  intro q length radius draws hq
  dsimp only
  let N : ℚ := ((q ^ length : ℕ) : ℚ)
  let V : ℚ := ((ballVolume q length radius : ℕ) : ℚ)
  let miss : ℚ := 1 - V / N
  have hN_pos : (0 : ℚ) < N := by
    have : 0 < q ^ length := pow_pos hq length
    dsimp [N]
    exact_mod_cast this
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hNd_ne : N ^ draws ≠ 0 := pow_ne_zero draws hN_ne
  have hcardS : (Fintype.card (Sample q length draws) : ℚ) = N ^ draws := by
    rw [Mo102086Proof.card_sample, Nat.cast_pow]
  have hU_mean : uniformAverage (fun c : Sample q length draws => (Mo102086Proof.missedSize radius c : ℚ)) =
      N * miss ^ draws := by
    unfold uniformAverage
    rw [hcardS, Mo102086Proof.sum_missedSize]
    have hdiv : (N - V) / N = miss := by
      dsimp [miss]; field_simp [hN_ne]
    rw [mul_div_assoc, ← div_pow, hdiv]
  have hcov_eq : ∀ c : Sample q length draws,
      (coveredSize radius c : ℚ) = N - (Mo102086Proof.missedSize radius c : ℚ) := by
    intro c
    have hadd : (coveredSize radius c : ℚ) + (Mo102086Proof.missedSize radius c : ℚ) = N := by
      dsimp [N]
      exact_mod_cast Mo102086Proof.covered_add_missed radius c
    linarith
  have hmean : meanCoverage q length radius draws = N * (1 - miss ^ draws) := by
    unfold meanCoverage uniformAverage
    simp_rw [hcov_eq]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        sub_div, mul_div_cancel_left₀ _ (by rw [hcardS]; exact hNd_ne)]
    have h2 : (∑ x : Sample q length draws, (Mo102086Proof.missedSize radius x : ℚ)) /
        (Fintype.card (Sample q length draws) : ℚ) = N * miss ^ draws := hU_mean
    rw [h2]
    ring
  refine ⟨hmean, ?_⟩
  unfold varianceCoverage uniformAverage
  have hdiff : ∀ c : Sample q length draws,
      ((coveredSize radius c : ℚ) - meanCoverage q length radius draws) ^ 2 =
        ((Mo102086Proof.missedSize radius c : ℚ) - N * miss ^ draws) ^ 2 := by
    intro c
    rw [hcov_eq c, hmean]
    ring
  simp_rw [hdiff]
  have hexp : ∑ c : Sample q length draws, ((Mo102086Proof.missedSize radius c : ℚ) - N * miss ^ draws) ^ 2 =
      (∑ c : Sample q length draws, (Mo102086Proof.missedSize radius c : ℚ) ^ 2) -
      2 * (N * miss ^ draws) * (∑ c : Sample q length draws, (Mo102086Proof.missedSize radius c : ℚ)) +
      (Fintype.card (Sample q length draws) : ℚ) * (N * miss ^ draws) ^ 2 := by
    have h1 : ∀ c : Sample q length draws,
        ((Mo102086Proof.missedSize radius c : ℚ) - N * miss ^ draws) ^ 2 =
          (Mo102086Proof.missedSize radius c : ℚ) ^ 2 -
          2 * (N * miss ^ draws) * (Mo102086Proof.missedSize radius c : ℚ) +
          (N * miss ^ draws) ^ 2 := fun c => by ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hexp, add_div, sub_div]
  have h3 : (Fintype.card (Sample q length draws) : ℚ) * (N * miss ^ draws) ^ 2 /
      (Fintype.card (Sample q length draws) : ℚ) = (N * miss ^ draws) ^ 2 :=
    mul_div_cancel_left₀ _ (by rw [hcardS]; exact hNd_ne)
  have h2 : 2 * (N * miss ^ draws) * (∑ c : Sample q length draws, (Mo102086Proof.missedSize radius c : ℚ)) /
      (Fintype.card (Sample q length draws) : ℚ) = 2 * (N * miss ^ draws) ^ 2 := by
    rw [mul_div_assoc]
    have hm : (∑ c : Sample q length draws, (Mo102086Proof.missedSize radius c : ℚ)) /
        (Fintype.card (Sample q length draws) : ℚ) = N * miss ^ draws := hU_mean
    rw [hm]; ring
  have h1 : (∑ c : Sample q length draws, (Mo102086Proof.missedSize radius c : ℚ) ^ 2) /
      (Fintype.card (Sample q length draws) : ℚ) =
      N * (∑ d ∈ Finset.range (length + 1),
        (shellSize q length d : ℚ) *
          (1 - (2 * V - (intersectionVolume q length radius d : ℚ)) / N) ^ draws) := by
    rw [hcardS, Mo102086Proof.sum_missedSize_sq, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_div_assoc, ← div_pow]
    congr 2
    field_simp [hN_ne]
    rfl
  rw [h1, h2, h3]
  have hpow : (N * miss ^ draws) ^ 2 = N ^ 2 * miss ^ (2 * draws) := by
    rw [mul_pow, ← pow_mul, mul_comm draws 2]
  linarith
