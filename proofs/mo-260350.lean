import OMAStatements.S_mo_260350
import Mathlib
open ZMod
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_260350.main := by
  intro p k r hp _ hk hr S h0 hsize
  have : Fact p.Prime := ⟨hp⟩
  classical
  by_contra hn
  let nz := (univ : Finset (ZMod p)).erase 0
  have hnz : nz.card = p - 1 := by simp [nz, ZMod.card]
  have hp2 (h1 : 1 ≤ r) : (2 : ZMod p) ≠ 0 := fun h => by
    have : 2 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) h1
    have := Nat.le_of_dvd (by decide : 0 < 2) ((natCast_eq_zero_iff 2 p).1 h)
    omega
  let D (i : ℕ) := S.image fun x => (2 : ZMod p) ^ i * x
  have hpw {i : ℕ} (hi : i ≤ r) : (2 : ZMod p) ^ i ≠ 0 := by
    rcases i with _ | i
    · simp
    · exact pow_ne_zero _ (hp2 (by omega))
  have hdisj {i j : ℕ} (hij : i < j) (hj : j ≤ r) : Disjoint (D i) (D j) :=
    disjoint_left.2 fun z hzi hzj => by
      obtain ⟨a, ha, haz⟩ := mem_image.1 hzi
      obtain ⟨b, hb, hbz⟩ := mem_image.1 hzj
      let d := j - i
      have hdlo : 2 ≤ 2 ^ d := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ d by omega)
      have hdhi : 2 ^ d ≤ k := (Nat.pow_le_pow_right (by decide) (show d ≤ r by omega)).trans hr
      have hab : a = ((2 ^ d : ℕ) : ZMod p) * b := by
        push_cast; refine mul_left_cancel₀ (hpw (by omega : i ≤ r)) ?_
        rw [← mul_assoc, ← pow_add, show i + d = j by omega]; exact haz.trans hbz.symm
      refine hn ⟨b, hb, a, ha, fun hba => ?_, 2 ^ d, by omega, hdhi, hab⟩
      subst hba
      have hpw1 : ((2 ^ d : ℕ) : ZMod p) = 1 := mul_right_cancel₀ (fun h => h0 (h ▸ ha)) (by simpa using hab.symm)
      have hv := congrArg ZMod.val hpw1
      rw [val_natCast_of_lt (hdhi.trans_lt hk), val_one p] at hv
      omega
  have hd : (range (r + 1) : Set ℕ).PairwiseDisjoint D := fun i hi j hj hij => by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdisj h (Nat.lt_succ_iff.1 (mem_range.1 hj))
    · exact (hdisj h (Nat.lt_succ_iff.1 (mem_range.1 hi))).symm
  have hsub : (range (r + 1)).biUnion D ⊆ nz := fun z hz => by
    obtain ⟨i, hi, hz⟩ := mem_biUnion.1 hz
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hz
    exact mem_erase.2 ⟨mul_ne_zero (hpw (Nat.lt_succ_iff.1 (mem_range.1 hi)))
      (fun h => h0 (h ▸ ha)), mem_univ _⟩
  have hle := card_le_card hsub
  rw [card_biUnion hd, hnz, sum_congr rfl fun i hi =>
    card_image_iff.2 fun _ _ _ _ h => mul_left_cancel₀ (hpw (Nat.lt_succ_iff.1 (mem_range.1 hi))) h] at hle
  simp only [sum_const, card_range, smul_eq_mul, Nat.mul_comm] at hle
  exact hle.not_gt ((Nat.div_lt_iff_lt_mul (Nat.succ_pos r)).1 hsize)
