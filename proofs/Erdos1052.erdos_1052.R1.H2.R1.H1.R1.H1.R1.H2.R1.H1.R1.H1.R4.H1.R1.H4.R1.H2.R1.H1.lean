import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H4_R1_H2_R1

-- Binary exponentiation lets the kernel verify each Lucas witness directly.
theorem L (p a : ℕ) (l : List ℕ) (h : p - 1 = l.prod ∧ (∀ x ∈ l, x.Prime) ∧ (a : ZMod p) ^ (p - 1) = 1 ∧ ∀ x ∈ l, (a : ZMod p) ^ ((p - 1) / x) ≠ 1 := by simp; norm_num; reduce_mod_char; decide) : p.Prime :=
  lucas_primality p a h.2.2.1 fun q hq hd => by
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 (h.1 ▸ hd)
    exact (Nat.prime_dvd_prime_iff_eq hq (h.2.1 x hx)).1 hqx ▸ h.2.2.2 x hx

@[simp] theorem c5 : Nat.Prime 3301663 := L _ 3 [2, 3, 7, 13, 6047]
@[simp] theorem c4 : Nat.Prime 14472210905955043 := L _ 5 [2, 3, 71, 3089, 3331, 3301663]
@[simp] theorem c3 : Nat.Prime 132652285163983924139 := L _ 2 [2, 4583, 14472210905955043]
@[simp] theorem c2 : Nat.Prime 38203858127227370152033 := L _ 10 [2, 2, 2, 2, 2, 3, 3, 132652285163983924139]
@[simp] theorem c6 : Nat.Prime 74005691 := L _ 6 [2, 5, 11, 672779]
@[simp] theorem c8 : Nat.Prime 1555773389 := L _ 2 [2, 2, 13, 103, 290473]
@[simp] theorem c7 : Nat.Prime 68454029117 := L _ 2 [2, 2, 11, 1555773389]
@[simp] theorem c1 : Nat.Prime 2055010654591389583739255606184832119519951719 := L _ 11 [2, 5309, 74005691, 68454029117, 38203858127227370152033]
@[simp] theorem prime_132798898521004777680398175782876221227618319985219 : Nat.Prime 132798898521004777680398175782876221227618319985219 := L _ 6 [2, 79, 409, 2055010654591389583739255606184832119519951719]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

-- The certified prime Q divides 2^409 + 1. Its shift Q + 1 forces 58909.
-- Both Q + 1 and 58909 + 1 supply 5, forcing 25 ∣ n.
private theorem exclude_residue {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 818 = 409) : False := by
  have hn0 := hn.2.ne'
  have h3sq := ((honly 3).mpr rfl).2.2
  have h3mem := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, dvd_trans (by decide : 3 ∣ 3 ^ 2) h3sq, hn0⟩
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun hle =>
      hr3 ((honly r).mp ⟨hp, hr2, (hp.pow_dvd_iff_le_factorization hn0).mpr hle⟩)
    omega
  obtain ⟨hP, hbalance⟩ := kernel_balance_one hn h3mem (by decide) simple
  obtain ⟨child, root, uniqueSource, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := n.factorization 3) Nat.prime_three) hbalance
  rw [← Nat.factorization_def n Nat.prime_two] at hmod
  have hroot := (show 132798898521004777680398175782876221227618319985219 ∣ 2 ^ 409 + 1 by
    rw [show (409 : ℕ) = 200 * 2 + 9 by decide, pow_add, pow_mul]
    decide +kernel).trans
    (two_pow_add_one_dvd_of_odd_mul (d := 409) hmod)
  have hq := root 132798898521004777680398175782876221227618319985219 prime_132798898521004777680398175782876221227618319985219 (by decide) (by decide) hroot
  have hx := child 58909 (by norm_num) (by decide) (by decide) _ hq (by decide)
  have heq := uniqueSource 5 (by norm_num) (by decide) (by decide) _ hq _ hx (by decide) (by decide)
  exact (by decide : 132798898521004777680398175782876221227618319985219 ≠ 58909) heq

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H4_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hsolo _ _ _ _ hmod
  exact (exclude_residue hn hsolo hmod).elim
