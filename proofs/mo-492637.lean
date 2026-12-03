import OMAStatements.S_mo_492637
import Mathlib
open Finset OMA.S_mo_492637

theorem OMA.solution : type_of% @OMA.S_mo_492637.main := by
  classical
  intro n k r c _ _ hk hkn F _ hF
  let D := sh c k F
  let R := fun (s t : Finset (Fin n)) => t ⊆ s
  have low (s) (hs : s ∈ F) : k-r ≤ (D.filter (R s)).card := by
    obtain ⟨hc,hh⟩ := hF s hs
    choose f hf he using hh
    let T := univ.image f
    have hT : T.card ≤ r := (card_image_le).trans (by simp)
    let U := s \ T
    have hU : k-r ≤ U.card := by
      have hle := le_card_sdiff T s
      rw [hc] at hle
      exact (Nat.sub_le_sub_left hT k).trans hle
    apply hU.trans
    apply card_le_card_of_injOn (fun x => s.erase x)
    · intro x hx
      have hxS : x ∈ s := (mem_sdiff.mp hx).1
      have hxT : x ∉ T := (mem_sdiff.mp hx).2
      apply mem_filter.mpr
      refine ⟨?_, erase_subset _ _⟩
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
      · rw [card_erase_of_mem hxS, hc]
      · refine ⟨?_, s, hs, erase_subset _ _⟩
        intro i
        refine ⟨f i, mem_erase.mpr ⟨?_, hf i⟩, he i⟩
        intro hxi
        apply hxT
        rw [← hxi]
        exact mem_image_of_mem f (mem_univ i)
    · intro x hx y hy hxy
      change s.erase x = s.erase y at hxy
      by_contra hne
      have hmem : x ∈ s.erase y := mem_erase.mpr ⟨hne, (mem_sdiff.mp hx).1⟩
      rw [← hxy] at hmem
      exact (notMem_erase _ _) hmem
  have high (t) (ht : t ∈ D) : (F.filter (fun s => R s t)).card ≤ n-k+1 := by
    have hc := (mem_powersetCard.mp (mem_filter.mp ht).1).2
    have aux (s) (hs : s ∈ F.filter (fun s => R s t)) : ∃ x ∉ t, s = insert x t := by
      obtain ⟨ha,hb⟩ := mem_filter.mp hs
      have hd := card_sdiff_of_subset hb
      rw [(hF s ha).1,hc] at hd
      have h1 : (s \ t).card = 1 := by omega
      obtain ⟨x,hx⟩ := card_eq_one.mp h1
      have hm : x ∈ s \ t := by simp [hx]
      refine ⟨x,(mem_sdiff.mp hm).2, ?_⟩
      rw [← singleton_union, ← hx, sdiff_union_of_subset hb]
    choose f hf he using aux
    let Q := F.filter (fun s => R s t)
    let g := fun s => if h : s ∈ Q then f s h else (⟨0,by omega⟩ : Fin n)
    have bound : Q.card ≤ (univ \ t).card := by
      apply card_le_card_of_injOn g
      · intro s hs
        change s ∈ Q at hs
        change g s ∈ univ \ t
        exact mem_sdiff.mpr ⟨mem_univ _, by simpa [g,hs] using hf s hs⟩
      · intro s hs u hu eq
        change s ∈ Q at hs
        change u ∈ Q at hu
        have eq' : f s hs = f u hu := by simpa [g, hs, hu] using eq
        exact (he s hs).trans ((congrArg (fun x => insert x t) eq').trans (he u hu).symm)
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hc] at bound
    exact bound.trans (by omega)
  exact card_mul_le_card_mul R low high
