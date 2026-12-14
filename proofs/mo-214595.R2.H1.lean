import OMAReductions.R_mo_214595_R2
import Mathlib

namespace N3Mo214595

theorem pow_half_a (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) (h3 : p % 3 = 2) :
    (3 : ZMod p) ^ (p / 2) = -1 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) h4 (by norm_num)
  have hrec' : legendreSym p 3 = legendreSym 3 p := by
    push_cast at hrec
    exact hrec.symm
  have h3p : legendreSym 3 (p : ℤ) = -1 := by
    rw [legendreSym.mod 3 (p : ℤ)]
    have hm : (p : ℤ) % ((3 : ℕ) : ℤ) = 2 := by
      push_cast
      omega
    rw [hm, legendreSym.at_two (by norm_num), ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num
  have h := legendreSym.eq_pow p 3
  rw [hrec', h3p] at h
  push_cast at h
  exact h.symm

theorem pow_half_b (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) (h3 : p % 3 = 1) :
    (3 : ZMod p) ^ (p / 2) = 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) h4 (by norm_num)
  have hrec' : legendreSym p 3 = legendreSym 3 p := by
    push_cast at hrec
    exact hrec.symm
  have h3p : legendreSym 3 (p : ℤ) = 1 := by
    rw [legendreSym.mod 3 (p : ℤ)]
    have hm : (p : ℤ) % ((3 : ℕ) : ℤ) = 1 := by
      push_cast
      omega
    rw [hm, legendreSym.at_one]
  have h := legendreSym.eq_pow p 3
  rw [hrec', h3p] at h
  push_cast at h
  exact h.symm

theorem pow_half_c (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 3) (h3 : p % 3 = 1) :
    (3 : ZMod p) ^ (p / 2) = -1 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hrec := legendreSym.quadratic_reciprocity_three_mod_four (p := p) (q := 3) h4 (by norm_num)
  have h3p : legendreSym 3 (p : ℤ) = 1 := by
    rw [legendreSym.mod 3 (p : ℤ)]
    have hm : (p : ℤ) % ((3 : ℕ) : ℤ) = 1 := by
      push_cast
      omega
    rw [hm, legendreSym.at_one]
  have hrec' : legendreSym p 3 = -1 := by
    push_cast at hrec
    rw [h3p] at hrec
    linarith
  have h := legendreSym.eq_pow p 3
  rw [hrec'] at h
  push_cast at h
  exact h.symm

theorem pow_half_d (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 3) (h3 : p % 3 = 2) :
    (3 : ZMod p) ^ (p / 2) = 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hrec := legendreSym.quadratic_reciprocity_three_mod_four (p := p) (q := 3) h4 (by norm_num)
  have h3p : legendreSym 3 (p : ℤ) = -1 := by
    rw [legendreSym.mod 3 (p : ℤ)]
    have hm : (p : ℤ) % ((3 : ℕ) : ℤ) = 2 := by
      push_cast
      omega
    rw [hm, legendreSym.at_two (by norm_num), ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num
  have hrec' : legendreSym p 3 = 1 := by
    push_cast at hrec
    rw [h3p] at hrec
    linarith
  have h := legendreSym.eq_pow p 3
  rw [hrec'] at h
  push_cast at h
  exact h.symm

end N3Mo214595

theorem OMA.solution : OMA.R_mo_214595_R2.H1 := by
  unfold OMA.R_mo_214595_R2.H1
  intro t
  show (∀ k ∈ ({1, 3, 7, 9} : Finset ℕ), (12 * t + 4 + k).Prime) →
      (((12 * t + 4 : ℕ) : ℤ) + 1 ∣ (3 : ℤ) ^ ((12 * t + 4) / 2) + 1) ∧
      (((12 * t + 4 : ℕ) : ℤ) + 3 ∣ 3 * (3 : ℤ) ^ ((12 * t + 4) / 2) + 1) ∧
      (((12 * t + 4 : ℕ) : ℤ) + 7 ∣ 27 * (3 : ℤ) ^ ((12 * t + 4) / 2) - 1) ∧
      (((12 * t + 4 : ℕ) : ℤ) + 9 ∣ 81 * (3 : ℤ) ^ ((12 * t + 4) / 2) - 1)
  intro hpr
  have hp1 : (12 * t + 5).Prime := by
    have h := hpr 1 (by simp)
    rwa [show 12 * t + 4 + 1 = 12 * t + 5 by omega] at h
  have hp3 : (12 * t + 7).Prime := by
    have h := hpr 3 (by simp)
    rwa [show 12 * t + 4 + 3 = 12 * t + 7 by omega] at h
  have hp7 : (12 * t + 11).Prime := by
    have h := hpr 7 (by simp)
    rwa [show 12 * t + 4 + 7 = 12 * t + 11 by omega] at h
  have hp9 : (12 * t + 13).Prime := by
    have h := hpr 9 (by simp)
    rwa [show 12 * t + 4 + 9 = 12 * t + 13 by omega] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · haveI := Fact.mk hp1
    haveI : NeZero (12 * t + 5) := ⟨by omega⟩
    rw [show ((12 * t + 4 : ℕ) : ℤ) + 1 = ((12 * t + 5 : ℕ) : ℤ) by push_cast; ring,
      show (12 * t + 4) / 2 = (12 * t + 5) / 2 by omega]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [N3Mo214595.pow_half_a (12 * t + 5) (by omega) (by omega)]
    ring
  · haveI := Fact.mk hp3
    haveI : NeZero (12 * t + 7) := ⟨by omega⟩
    rw [show ((12 * t + 4 : ℕ) : ℤ) + 3 = ((12 * t + 7 : ℕ) : ℤ) by push_cast; ring,
      ← pow_succ', show (12 * t + 4) / 2 + 1 = (12 * t + 7) / 2 by omega]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [N3Mo214595.pow_half_c (12 * t + 7) (by omega) (by omega)]
    ring
  · haveI := Fact.mk hp7
    haveI : NeZero (12 * t + 11) := ⟨by omega⟩
    rw [show ((12 * t + 4 : ℕ) : ℤ) + 7 = ((12 * t + 11 : ℕ) : ℤ) by push_cast; ring,
      show (27 : ℤ) = 3 ^ 3 by norm_num, ← pow_add,
      show 3 + (12 * t + 4) / 2 = (12 * t + 11) / 2 by omega]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [N3Mo214595.pow_half_d (12 * t + 11) (by omega) (by omega)]
    ring
  · haveI := Fact.mk hp9
    haveI : NeZero (12 * t + 13) := ⟨by omega⟩
    rw [show ((12 * t + 4 : ℕ) : ℤ) + 9 = ((12 * t + 13 : ℕ) : ℤ) by push_cast; ring,
      show (81 : ℤ) = 3 ^ 4 by norm_num, ← pow_add,
      show 4 + (12 * t + 4) / 2 = (12 * t + 13) / 2 by omega]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [N3Mo214595.pow_half_b (12 * t + 13) (by omega) (by omega)]
    ring
