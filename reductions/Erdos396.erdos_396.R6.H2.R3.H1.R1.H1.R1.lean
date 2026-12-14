import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H1_R1

/-! Transfer smooth-number density to one shifted arithmetic progression. -/

namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H1_R1

open Finset Nat
open scoped Classical

/-- Positive density of smooth integers coprime to a fixed modulus. -/
def H1 : Prop := ∀ M u : ℕ, 0 < M → 0 < u →
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ T ≥ N,
    c * T ≤ ((range T).filter fun n => n.Coprime M ∧
      ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T).card

/-- Multiply each unit residue by a representative in [1,M] to hit
the desired class. Each resulting value has at most M preimages. -/
def H2 : Prop := ∀ M a T : ℕ, 0 < a → a ≤ M →
  ∀ S : Finset ℕ, S ⊆ range T → (∀ n ∈ S, n.Coprime M) →
    S.card ≤ M * ((range T).filter fun t =>
      ∃ n ∈ S, ∃ d : ℕ, 0 < d ∧ d ≤ M ∧ M*(t+1)-a = d*n).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1.H1 := by
  classical
  intro density transfer k u i hu hi
  let M := (k+1).factorial * primorial (k+2)
  have hm : k+1 ≤ M := by
    exact (Nat.self_le_factorial _).trans
      (Nat.le_mul_of_pos_right _ (primorial_pos _))
  have hmpos : 0 < M := by omega
  obtain ⟨c, hc, N, hN⟩ := density M u hmpos hu
  refine ⟨c / M, by positivity, max N (M^u), ?_⟩
  intro T hT
  let S := (range T).filter fun n => n.Coprime M ∧
    ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T
  have hS := transfer M (i+1) T (by omega) (by omega) S
    (filter_subset ..) (fun n hn => (mem_filter.mp hn).2.1)
  let G := (range T).filter fun t => ∀ p : ℕ, p.Prime →
    p ∣ M*(t+1)-1-i → p^u ≤ T
  have hcard : S.card ≤ M * G.card := by
    apply hS.trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro t ht
    obtain ⟨ht, n, hn, d, hd, hdM, he⟩ := mem_filter.mp ht
    apply mem_filter.mpr
    refine ⟨ht, ?_⟩
    intro p hp hdiv
    have he' : M*(t+1)-1-i = d*n := by omega
    rw [he'] at hdiv
    rcases hp.dvd_mul.mp hdiv with hpd | hpn
    · exact (Nat.pow_le_pow_left ((Nat.le_of_dvd hd hpd).trans hdM) _).trans
        ((le_max_right ..).trans hT)
    · exact (mem_filter.mp hn).2.2 p hp hpn
  have hreal : (S.card : ℝ) ≤ (M : ℝ) * G.card := by exact_mod_cast hcard
  have hh := (hN T ((le_max_left ..).trans hT)).trans hreal
  change c / (M : ℝ) * T ≤ (G.card : ℝ)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hmpos : (0 : ℝ) < M)]
  simpa only [mul_comm] using hh

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H1_R1
