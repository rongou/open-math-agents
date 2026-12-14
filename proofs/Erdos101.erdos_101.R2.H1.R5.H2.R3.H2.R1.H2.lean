import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R3_H2_R1
import Mathlib

open Finset
open scoped Classical

/- Charge K units per vertex. If a vertex meets at least K forbidden pairs,
pay for its removal with those pairs. Otherwise take it and remove at most
K vertices including itself, at a cost of K^2 for one selected vertex. -/
private lemma thin (K : ℕ) {V : Type} (A : Finset V) (B : Finset (V × V))
    (loop : ∀ p ∈ B, p.1 ≠ p.2) :
    ∃ T ⊆ A, K*A.card ≤ B.card + K^2*T.card ∧ ∀ a ∈ T, ∀ b ∈ T, (a,b) ∉ B := by
  induction A using Finset.strongInductionOn generalizing B with
  | _ A ih =>
    obtain emp | ⟨v,hv⟩ := A.eq_empty_or_nonempty
    · subst A
      exact ⟨∅,by simp⟩
    let D := B.filter fun q => q.1=v ∨ q.2=v
    by_cases many : K ≤ D.card
    · have nloop (q) (hq : q ∈ B \ D) := loop q (mem_sdiff.mp hq).1
      obtain ⟨T,ht,hb,ind⟩ := ih (A.erase v) (erase_ssubset hv) (B \ D) nloop
      refine ⟨T,ht.trans (erase_subset _ _),?_,?_⟩
      · have de : (B \ D).card + D.card = B.card := card_sdiff_add_card_eq_card (filter_subset ..)
        rw [← card_erase_add_one hv,Nat.mul_add,mul_one]
        omega
      · intro a ha b hc bad
        have na := (mem_erase.mp (ht ha)).1
        have nb := (mem_erase.mp (ht hc)).1
        exact ind a ha b hc (mem_sdiff.mpr ⟨bad,fun h =>
          (mem_filter.mp h).2.elim na nb⟩)
    · let ends (q : V × V) := if q.1=v then q.2 else q.1
      let N := insert v (D.image ends)
      have small : N.card ≤ K :=
        (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le 1).trans (by omega))
      have strict : A \ N ⊂ A := ⟨sdiff_subset,fun h =>
        (mem_sdiff.mp (h hv)).2 (mem_insert_self ..)⟩
      obtain ⟨T,ht,hb,ind⟩ := ih (A \ N) strict B loop
      have avoid {x : V} (hx : x ∈ T) : x ∉ N := (mem_sdiff.mp (ht hx)).2
      have nv : v ∉ T := fun h => avoid h (mem_insert_self ..)
      refine ⟨insert v T,insert_subset hv (ht.trans sdiff_subset),?_,?_⟩
      · have le : A.card ≤ (A \ N).card + K :=
          card_le_card_sdiff_add_card.trans (Nat.add_le_add_left small _)
        rw [card_insert_of_notMem nv]
        have cost := Nat.mul_le_mul_left K le
        rw [Nat.mul_add,←sq] at cost
        rw [Nat.mul_add (K^2),mul_one]
        omega
      · have miss (a b : V) (h : (a,b) ∈ B) (hv : a=v ∨ b=v) :
            ends (a,b) ∈ N :=
          mem_insert_of_mem (mem_image_of_mem ends (mem_filter.mpr ⟨h,hv⟩ : (a,b) ∈ D))
        intro a ha b hbb bad
        rcases mem_insert.mp ha with ea|ha <;> rcases mem_insert.mp hbb with eb|hbb
        · exact loop _ bad (ea.trans eb.symm)
        · subst a
          exact avoid hbb (by simpa [ends] using miss v b bad (.inl rfl))
        · subst b
          have na : a ≠ v := fun e => nv (e ▸ ha)
          exact avoid ha (by simpa [ends,na] using miss a v bad (.inr rfl))
        · exact ind a ha b hbb bad

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R3_H2_R1.H2 := by
  intro C
  refine ⟨(((C:ℝ)+1)^2)⁻¹,by positivity,?_⟩
  intro V A B sparse loop
  obtain ⟨T,ha,bound,free⟩ := thin (C+1) A B loop
  refine ⟨T,ha,?_,free⟩
  rw [Nat.add_mul,one_mul] at bound
  have h : A.card ≤ (C+1)^2*T.card := by omega
  rw [inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast h
