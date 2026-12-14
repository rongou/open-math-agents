import OMAReductions.R_ABC_abc_variants_quality_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
For a primitive sum a + b = c with b odd, the identity
4ac + b² = (a+c)² produces a primitive sum with two odd square terms.
The new radicals grow by at most the factor a+c. A quality gap ε
transfers to the positive gap ε/(2+ε), and a bound for the new
square root bounds all three original coordinates.
-/

namespace OMA.R_ABC_abc_variants_quality_R1_H2_R2

/-- At fixed radical the primitive two-square equation has bounded height.
Normalizing by z² gives an S-unit equation with a fixed finite prime support. -/
def H1 : Prop :=
  ∀ T : ℕ, ∃ B : ℕ, ∀ x y z : ℕ,
    0 < x → 0 < y → 0 < z → Odd y → Odd z → Nat.Coprime x y →
    4*x + y^2 = z^2 → ABC.radical (4*x*y^2*z^2) ≤ T → z ≤ B

/-- At any positive quality gap, the radicals of exceptional primitive
two-square equations are bounded. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ T : ℕ, ∀ x y z : ℕ,
    0 < x → 0 < y → 0 < z → Odd y → Odd z → Nat.Coprime x y →
    4*x + y^2 = z^2 →
    (ABC.radical (4*x*y^2*z^2) : ℝ) ^ (1+δ) < (z : ℝ)^2 →
    ABC.radical (4*x*y^2*z^2) ≤ T

section Proof

private theorem lift_radical (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hs : a+b=c) (ho : Odd b) :
    ABC.radical (4*(a*c)*b^2*(a+c)^2) ≤ ABC.radical (a*b*c) * (a+c) := by
  have hc : 0 < c := by omega
  have hr : 0 < ABC.radical (a*b*c) :=
    Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hpos : 0 < ABC.radical (a*b*c) * (a+c) := by positivity
  have htwo : 2 ∣ a*b*c := by
    obtain ⟨k,hk⟩ := ho
    have hd : 2 ∣ a ∨ 2 ∣ c := by omega
    rcases hd with h | h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h b) c
    · exact dvd_mul_of_dvd_right h (a*b)
  apply Nat.le_of_dvd hpos
  apply (Nat.prod_primeFactors_dvd_iff hpos.ne').mpr
  intro p hmem
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hmem
  apply Nat.mem_primeFactors.mpr
  refine ⟨hp, ?_, hpos.ne'⟩
  rcases hp.dvd_mul.mp hd with h | h
  · apply dvd_mul_of_dvd_left
    have hbase : p ∣ a*b*c := by
      rcases hp.dvd_mul.mp h with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ (2:ℕ)^2 from h)
          exact hp2.trans htwo
        · rcases hp.dvd_mul.mp h with h | h
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h b) c
          · exact dvd_mul_of_dvd_right h (a*b)
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h) a) c
    exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hbase, by positivity⟩)
  · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h) _

private theorem transfer_exponent {R D ε : ℝ} (hR : 0 ≤ R) (hD : 0 < D)
    (hε : 0 < ε) (hgap : R ^ (1+ε) < D) :
    (R*D) ^ (1+ε/(2+ε)) < D^2 := by
  have h₁ : 0 < 1+ε := by linarith
  have h₂ : 0 < 2+ε := by linarith
  have hδ : 0 < 1+ε/(2+ε) := by positivity
  have hroot : R < D ^ (1+ε)⁻¹ := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg hR _) hgap (inv_pos.mpr h₁)
    rwa [← Real.rpow_mul hR, mul_inv_cancel₀ h₁.ne', Real.rpow_one] at h
  have hprod : R*D < D ^ ((1+ε)⁻¹+1) := by
    rw [Real.rpow_add hD, Real.rpow_one]
    exact mul_lt_mul_of_pos_right hroot hD
  have h := Real.rpow_lt_rpow (mul_nonneg hR hD.le) hprod hδ
  have hexp : ((1+ε)⁻¹+1)*(1+ε/(2+ε)) = 2 := by
    field_simp [h₁.ne', h₂.ne']
    ring
  rwa [← Real.rpow_mul hD.le, hexp, Real.rpow_two] at h

private theorem oriented_bound {ε : ℝ} (hε : 0 < ε) {B : ℕ}
    (hB : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → Odd y → Odd z →
      Nat.Coprime x y → 4*x + y^2 = z^2 →
      (ABC.radical (4*x*y^2*z^2) : ℝ) ^ (1+ε/(2+ε)) < (z : ℝ)^2 → z ≤ B)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : a+b=c) (ho : Odd b)
    (hab : Nat.Coprime a b) (hcb : Nat.Coprime c b)
    (hg : (ABC.radical (a*b*c) : ℝ) ^ (1+ε) < (c : ℝ)) : c ≤ B := by
  have hc : 0 < c := by omega
  have hz : 0 < a+c := by omega
  have hodd : Odd (a+c) := by
    obtain ⟨k,hk⟩ := ho
    exact ⟨a+k, by omega⟩
  have hsquare : 4*(a*c) + b^2 = (a+c)^2 := by rw [← hs]; ring
  have hr : (ABC.radical (4*(a*c)*b^2*(a+c)^2) : ℝ) ≤
      (ABC.radical (a*b*c) : ℝ) * ((a+c : ℕ) : ℝ) := by
    exact_mod_cast lift_radical a b c ha hb hs ho
  have hgap : (ABC.radical (a*b*c) : ℝ) ^ (1+ε) < ((a+c : ℕ) : ℝ) :=
    hg.trans_le (by exact_mod_cast (show c ≤ a+c by omega))
  have he := transfer_exponent (by positivity : (0:ℝ) ≤ (ABC.radical (a*b*c) : ℝ))
    (by exact_mod_cast hz) hε hgap
  have hh := hB (a*c) b (a+c) (Nat.mul_pos ha hc) hb hz ho hodd
    (hab.mul_left hcb) hsquare
    ((Real.rpow_le_rpow (by positivity) hr (by positivity)).trans_lt he)
  omega

theorem main : H1 → H2 → OMA.R_ABC_abc_variants_quality_R1.H2 := by
  intro hFixed hLarge ε hε
  obtain ⟨T,hT⟩ := hLarge (ε/(2+ε)) (by positivity)
  obtain ⟨B,hSmall⟩ := hFixed T
  have hB (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
      (hoy : Odd y) (hoz : Odd z) (hcop : Nat.Coprime x y)
      (heq : 4*x+y^2=z^2)
      (he : (ABC.radical (4*x*y^2*z^2) : ℝ) ^ (1+ε/(2+ε)) < (z : ℝ)^2) :
      z ≤ B :=
    hSmall x y z hx hy hz hoy hoz hcop heq (hT x y z hx hy hz hoy hoz hcop heq he)
  apply (Set.finite_Iic (B,B,B)).subset
  rintro ⟨a,b,c⟩ ⟨ha,hb,hc,hcop,hs,_,_,hgap⟩
  have hac : Nat.Coprime a c := hcop (by simp) (by simp) (by omega)
  have hbc : Nat.Coprime b c := hcop (by simp) (by simp) (by omega)
  have hab : Nat.Coprime a b := Nat.coprime_self_add_right.mp (by rwa [hs])
  have odd_of_not_two (n : ℕ) (hn : ¬ 2 ∣ n) : Odd n := ⟨n/2, by omega⟩
  have hcB : c ≤ B := by
    by_cases h2b : 2 ∣ b
    · have hn : ¬ 2 ∣ a := fun h => Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) h h2b hab
      apply oriented_bound hε hB hb ha (by omega) (odd_of_not_two a hn) hab.symm hac.symm
      simpa only [Nat.mul_comm b a] using hgap
    · exact oriented_bound hε hB ha hb hs (odd_of_not_two b h2b) hab hbc.symm hgap
  change a ≤ B ∧ b ≤ B ∧ c ≤ B
  omega

end Proof

end OMA.R_ABC_abc_variants_quality_R1_H2_R2
