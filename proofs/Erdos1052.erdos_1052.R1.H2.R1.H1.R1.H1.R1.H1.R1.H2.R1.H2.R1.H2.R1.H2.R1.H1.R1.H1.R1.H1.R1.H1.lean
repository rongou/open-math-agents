import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1 for descendant step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.

/-!
# The exponent class 332 modulo 664 has no unitary perfect number

The prime 11953 and the 44-digit prime below both divide 2^332 + 1. The
first forces 139, and both 139 and the second prime supply 5. This
contradicts the simplicity of 5 when 3 is the only repeated odd prime.

The power-sum factors are listed by FactorDB. The generic binary modular
power and Lucas certificate proof follow Carlos Baquero's #43072, itself
based on mse-4756846.R1. All factor and primality claims are checked here.
-/

namespace Supplier332

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one one_add_pow_dvd_of_odd_mul)

theorem L (p a : ℕ) (l : List ℕ) (h : p - 1 = l.prod ∧ (∀ x ∈ l, x.Prime) ∧ (a : ZMod p) ^ (p - 1) = 1 ∧ ∀ x ∈ l, (a : ZMod p) ^ ((p - 1) / x) ≠ 1 := by simp; norm_num; reduce_mod_char; decide) : p.Prime :=
  lucas_primality p a h.2.2.1 fun q hq hd => by
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 (h.1 ▸ hd)
    exact (Nat.prime_dvd_prime_iff_eq hq (h.2.1 x hx)).1 hqx ▸ h.2.2.2 x hx

@[simp] theorem prime_11953 : Nat.Prime 11953 := L _ 5 [2, 2, 2, 2, 3, 3, 83]
@[simp] theorem c2 : Nat.Prime 490520489 := L _ 3 [2, 2, 2, 5233, 11717]
@[simp] theorem c6 : Nat.Prime 859638761 := L _ 3 [2, 2, 2, 5, 37, 580837]
@[simp] theorem c5 : Nat.Prime 6877110089 := L _ 3 [2, 2, 2, 859638761]
@[simp] theorem c4 : Nat.Prime 715219449257 := L _ 3 [2, 2, 2, 13, 6877110089]
@[simp] theorem c7 : Nat.Prime 53807065687951 := L _ 6 [2, 3, 5, 5, 47, 131, 257, 226697]
@[simp] theorem c3 : Nat.Prime 692709477974487648734443327 := L _ 3 [2, 3, 3, 715219449257, 53807065687951]
@[simp] theorem prime_14767689550320172808742174828062347720350769 : Nat.Prime 14767689550320172808742174828062347720350769 := L _ 7 [2, 2, 2, 2, 3, 83, 10909, 490520489, 692709477974487648734443327]

set_option maxRecDepth 8000 in
set_option maxRecDepth 8000 in
set_option maxRecDepth 8000 in
set_option maxRecDepth 8000 in
set_option maxRecDepth 8000 in
set_option maxRecDepth 8000 in
set_option maxRecDepth 8000 in
set_option maxRecDepth 8000 in
set_option maxRecDepth 8000 in
set_option maxRecDepth 8000 in
set_option maxRecDepth 8000 in
set_option maxRecDepth 8000 in
theorem impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (hm : padicValNat 2 n % 664=332) : False := by
  have d3 : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hu 3).mpr rfl).2.2
  have hs (p : ℕ) (hp : p ∈ n.primeFactors) (h₂ : p ≠ 2) (h₃ : p ≠ 3) :
      n.factorization p = 1 := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have pos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    by_contra h
    exact h₃ ((hu p).mp ⟨pp,h₂,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d3,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3 (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have core : ∀ p : ℕ, p.Prime → p ∣ 3^(n.factorization 3) → p ∈ ({3} : Finset ℕ) := by
    intro p hp hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hp.dvd_of_dvd_pow hd))
  obtain ⟨child,seed,unique,_⟩ := facts hP core E
  have lift := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=332) hm
  have small : 11953 ∣ 2^(padicValNat 2 n)+1 := by
    simpa only [Nat.add_comm] using (by decide +kernel : 11953 ∣ 1+2^332).trans lift
  have large : 14767689550320172808742174828062347720350769 ∣ 2^(padicValNat 2 n)+1 := by
    simpa only [Nat.add_comm] using (by decide +kernel : 14767689550320172808742174828062347720350769 ∣ 1+2^332).trans lift
  have p11953 := seed 11953 prime_11953 (by decide) (by decide) small
  have big := seed 14767689550320172808742174828062347720350769 prime_14767689550320172808742174828062347720350769 (by decide) (by decide) large
  have p139 := child 139 (by norm_num) (by decide) (by decide) 11953 p11953 (by decide)
  exact (by decide : (139:ℕ) ≠ 14767689550320172808742174828062347720350769)
    (unique 5 (by norm_num) (by decide) (by decide) 139 p139 14767689550320172808742174828062347720350769 big
      (by decide) (by decide))

end Supplier332

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hu _ _ _ _ _ _ _ _ hm _
  exact (Supplier332.impossible hn hu hm).elim
