import OMAReductions.R_OeisA135508_conjecture_R2

-- Reduction OeisA135508.conjecture.R2.H1.R2 of step OeisA135508.conjecture.R2.H1
-- Credit: @Alewawa

namespace OMA.R_OeisA135508_conjecture_R2_H1_R2

open OeisA135508
open OMA.R_OeisA135508_conjecture_R2 (divides_later target_of_noncoprime x_succ_mul_a)

/-- A finite prime search with a quadratic bound. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ 1000000 →
    ∃ r : ℕ, r.Prime ∧ 5 < r ∧ r < q^2 ∧ r % 3 = 2 ∧ q ∣ r + 2

/-- A bounded prime witness `r` with `r - 2` divisible by 3 or 5. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 1000000 < q →
    ∃ r : ℕ, r.Prime ∧ r ≤ q^3 ∧ q ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2)

private lemma introduction_of_prime {q r N : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r)
    (hfactor : ¬ Nat.Coprime 15 (r - 2)) (hresidue : q ∣ r + 2)
    (hbound : r ≤ N) : q ∣ x N := by
  have hstock : 15 ∣ x (r - 3) :=
    divides_later (m := 4) (by decide) (by omega) (by decide)
  have ha : a (r - 1) = r := by
    apply target_of_noncoprime hr (by omega)
    intro hc
    exact hfactor (hc.coprime_dvd_left hstock)
  have hstep := x_succ_mul_a (r - 1) (by omega : 1 ≤ r - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r), ha] at hstep
  apply divides_later (m := r) (by omega) hbound
  rw [hstep]
  exact hresidue.trans (dvd_mul_left _ _)

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R2.H1 := by
  intro hfinite hlarge q hq hq5
  by_cases hcut : q ≤ 1000000
  · obtain ⟨r, hr, hr5, hrbound, hrmod, hresidue⟩ := hfinite q hq hq5 hcut
    have hfactor : ¬ Nat.Coprime 15 (r - 2) := by
      intro hc
      have hthree : 3 ∣ r - 2 := by omega
      have hg := Nat.dvd_gcd (by decide : 3 ∣ (15 : ℕ)) hthree
      rw [hc.gcd_eq_one] at hg
      exact (by decide : ¬ 3 ∣ (1 : ℕ)) hg
    have hbound : r ≤ q^3 :=
      hrbound.le.trans (Nat.pow_le_pow_right hq.pos (by decide))
    exact introduction_of_prime hr (by omega) hfactor hresidue hbound
  · obtain ⟨r, hr, hbound, hresidue, hfactor⟩ := hlarge q hq (by omega)
    have hqr := Nat.le_of_dvd (by omega : 0 < r + 2) hresidue
    exact introduction_of_prime hr (by omega) hfactor hresidue hbound

end OMA.R_OeisA135508_conjecture_R2_H1_R2
