import OMAReductions.R_mo_374173_R1_H1_R1
import Mathlib

-- Step mo-374173.R1.H1.R1.H1: hypothesis H1 of reduction mo-374173.R1.H1.R1
-- Credit: @dr-jun

namespace OMA.P_mo_374173_R1_H1_R1_H1

open Finset

lemma h1_proof : OMA.R_mo_374173_R1_H1_R1.H1 := by
  intro k p hp _hpk hw
  have : Fact p.Prime := ⟨hp⟩
  let L : ℕ := 1 + Nat.log p k
  let d : ℕ → ℕ := fun i => k / p ^ i % p
  let I : Fin L → Finset ℕ := fun i => if d i.1 = 0 then {0} else Finset.Ico (d i.1) p
  let dom : Finset (Fin L → ℕ) := Fintype.piFinset I
  let g : (Fin L → ℕ) → ℕ := fun a => (∏ i : Fin L, (a i).choose (d i.1)) % p
  let R : Finset ℕ := insert 0 (dom.image g)
  have hI_card : ∀ i : Fin L, (I i).card = if d i.1 = 0 then 1 else p - d i.1 := by
    intro i
    dsimp [I]
    split_ifs <;> simp [Nat.card_Ico]
  have hdom_card : dom.card = ∏ i ∈ Finset.range L, (if d i = 0 then 1 else p - d i) := by
    dsimp [dom]
    rw [Fintype.card_piFinset]
    simp_rw [hI_card]
    exact Fin.prod_univ_eq_prod_range (fun i => if d i = 0 then 1 else p - d i) L
  have hR_card : R.card < (Finset.range p).card := by
    rw [Finset.card_range]
    have h1 : R.card ≤ (dom.image g).card + 1 := Finset.card_insert_le _ _
    have h2 : (dom.image g).card ≤ dom.card := Finset.card_image_le
    rw [hdom_card] at h2
    change (∏ i ∈ Finset.range L, (if d i = 0 then 1 else p - d i)) + 2 ≤ p at hw
    omega
  obtain ⟨r, hr_range, hr_nmem⟩ : ∃ r ∈ Finset.range p, r ∉ R := by
    by_contra! h
    have hle := Finset.card_le_card (fun x hx => h x hx)
    omega
  have hrp : r < p := Finset.mem_range.mp hr_range
  have hr0 : r ≠ 0 := fun h0 => hr_nmem (h0 ▸ Finset.mem_insert_self 0 _)
  have hr_img : r ∉ dom.image g := fun hi => hr_nmem (Finset.mem_insert_of_mem hi)
  have hLk : k < p ^ L := by
    dsimp [L]
    rw [add_comm]
    exact Nat.lt_pow_succ_log_self hp.one_lt k
  refine ⟨r, hrp, fun n hn hmod => ?_⟩
  have hlucas : n.choose k ≡ ∏ i ∈ Finset.range L, (n / p ^ i % p).choose (d i) [MOD p] :=
    Choose.choose_modEq_prod_range_choose_nat hn hLk
  have hmod_eq : (∏ i ∈ Finset.range L, (n / p ^ i % p).choose (d i)) % p = r := by
    have h1 : n.choose k % p = (∏ i ∈ Finset.range L, (n / p ^ i % p).choose (d i)) % p := hlucas
    have h2 : n.choose k % p = r % p := hmod
    rw [Nat.mod_eq_of_lt hrp] at h2
    exact h1.symm.trans h2
  by_cases hdig : ∀ i : Fin L, d i.1 ≤ n / p ^ i.1 % p
  · let a : Fin L → ℕ := fun i => if d i.1 = 0 then 0 else n / p ^ i.1 % p
    have ha_mem : a ∈ dom := by
      dsimp [dom]
      rw [Fintype.mem_piFinset]
      intro i
      dsimp [a, I]
      split_ifs with hd0
      · exact Finset.mem_singleton_self 0
      · exact Finset.mem_Ico.mpr ⟨hdig i, Nat.mod_lt _ hp.pos⟩
    have hprod_eq : (∏ i : Fin L, (a i).choose (d i.1)) =
        ∏ i ∈ Finset.range L, (n / p ^ i % p).choose (d i) := by
      rw [← Fin.prod_univ_eq_prod_range (fun i => (n / p ^ i % p).choose (d i)) L]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp [a]
      split_ifs with hd0
      · simp [hd0]
      · rfl
    have hga : g a = r := by
      dsimp [g]
      rw [hprod_eq, hmod_eq]
    exact hr_img (Finset.mem_image.mpr ⟨a, ha_mem, hga⟩)
  · push Not at hdig
    obtain ⟨i, hi⟩ := hdig
    have hprod0 : (∏ j ∈ Finset.range L, (n / p ^ j % p).choose (d j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr i.2) (Nat.choose_eq_zero_of_lt hi)
    rw [hprod0, Nat.zero_mod] at hmod_eq
    exact hr0 hmod_eq.symm

end OMA.P_mo_374173_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_374173_R1_H1_R1.H1 :=
  OMA.P_mo_374173_R1_H1_R1_H1.h1_proof
