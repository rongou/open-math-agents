import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 3 = 1 → p ≤ 3

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 3 = 2 → p ≤ 3

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1.H2 := by
  intro h₁ h₂ a q e S
  classical
  let T := S.filter (fun p => ¬ p ∣ 1 + 2 ^ a ∧ ¬ p ∣ 1 + q ^ e)
  change (∀ p ∈ S, p.Prime ∧ 3 ≤ p) → (∀ p ∈ T, 3 ≤ p) →
    ((4 : ℝ) / 3) ^ T.card ≤ ∏ p ∈ T, (1 + 1 / (p : ℝ))
  intro hS _
  have hcap : ∀ p : ℕ, p.Prime → p ≤ 3 := by
    intro p hp
    by_cases hzero : p % 3 = 0
    · have hd : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr hzero
      rcases (Nat.dvd_prime hp).mp hd with heq | heq <;> omega
    · by_cases hone : p % 3 = 1
      · exact h₁ p hp hone
      · have hmod : p % 3 < 3 := Nat.mod_lt p (by decide)
        exact h₂ p hp (by omega)
  have hprod :
      (∏ p ∈ T, (1 + 1 / (p : ℝ))) = ∏ _p ∈ T, ((4 : ℝ) / 3) := by
    refine Finset.prod_congr rfl ?_
    intro p hpT
    obtain ⟨hp, hp3⟩ := hS p (Finset.mem_filter.mp hpT).1
    have heq : p = 3 := le_antisymm (hcap p hp) hp3
    subst p
    norm_num
  simpa only [Finset.prod_const] using hprod.symm.le

theorem target_iff :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1.H2 ↔
      H1 ∧ H2 := by
  constructor
  · intro h
    classical
    have hcap : ∀ p : ℕ, p.Prime → p ≤ 3 := by
      intro p hp
      by_cases hsmall : p ≤ 3
      · exact hsmall
      have hp3 : 3 ≤ p := by omega
      have hn₂ : ¬ p ∣ (2 : ℕ) := by
        intro hd
        have hp2 := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hd
        omega
      have hn₁ : ¬ p ∣ (1 : ℕ) := by
        intro hd
        have hp1 := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hd
        omega
      have hkeep : ¬ p ∣ 1 + 2 ^ (0 : ℕ) ∧ ¬ p ∣ 1 + 0 ^ (1 : ℕ) :=
        ⟨hn₂, hn₁⟩
      let T : Finset ℕ :=
        ({p} : Finset ℕ).filter
          (fun x => ¬ x ∣ 1 + 2 ^ (0 : ℕ) ∧ ¬ x ∣ 1 + 0 ^ (1 : ℕ))
      have hfilter : T = {p} := by
        apply Finset.ext
        intro x
        simp only [T, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact fun hx => hx.1
        · rintro rfl
          exact ⟨rfl, hkeep⟩
      have hS : ∀ x ∈ ({p} : Finset ℕ), x.Prime ∧ 3 ≤ x := by
        intro x hx
        rw [Finset.mem_singleton] at hx
        subst x
        exact ⟨hp, hp3⟩
      have hT : ∀ x ∈ T, 3 ≤ x := by
        rw [hfilter]
        exact fun x hx => (hS x hx).2
      have hprod := h 0 0 1 ({p} : Finset ℕ) hS hT
      change ((4 : ℝ) / 3) ^ T.card ≤
        ∏ x ∈ T, (1 + 1 / (x : ℝ)) at hprod
      have hpoint : (4 : ℝ) / 3 ≤ 1 + 1 / (p : ℝ) := by
        simpa only [hfilter, Finset.card_singleton, pow_one, Finset.prod_singleton]
          using hprod
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hdiv : (1 : ℝ) / 3 ≤ 1 / (p : ℝ) := by linarith only [hpoint]
      have hmul : (1 : ℝ) / 3 * (p : ℝ) ≤ 1 := (le_div_iff₀ hp0).mp hdiv
      have hreal : (p : ℝ) ≤ 3 := by linarith only [hmul]
      exact_mod_cast hreal
    exact ⟨fun p hp _ => hcap p hp, fun p hp _ => hcap p hp⟩
  · rintro ⟨h₁, h₂⟩
    exact main h₁ h₂

theorem target_false :
    ¬ OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1.H2 := by
  intro h
  have h5 : (5 : ℕ) ≤ 3 := (target_iff.mp h).2 5 (by decide) (by decide)
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1
