import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

/-! Prime divisors of dyadic 257 shifts and their successors exclude these exponent levels. -/

namespace OMA.Dyadic257Additional

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem iter_mod (b d k : ℕ) :
    (fun x : ℕ => x ^ 2 % d)^[k] (b % d) = b ^ (2 ^ k) % d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.pow_mod, ← pow_mul, ← pow_succ]

private theorem modular_witness {b d k : ℕ}
    (cert : (fun x : ℕ => x ^ 2 % d)^[k] (b % d) + 1 = d) : d ∣ b^(2^k)+1 := by
  rw [iter_mod] at cert
  have divmod := Nat.div_add_mod (b^(2^k)) d
  refine ⟨b^(2^k)/d+1,?_⟩
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem odd_lift {b d e : ℕ} (h : e % (2*d) = d) :
    b^d+1 ∣ b^e+1 := by
  obtain ⟨j,rfl⟩ : ∃ j, e = d*(2*j+1) := ⟨e/(2*d), by
    have eq := Nat.div_add_mod e (2*d)
    rw [h] at eq
    nlinarith only [eq]⟩
  rw [pow_mul]
  simpa only [one_pow] using (show Odd (2*j+1) from ⟨j,rfl⟩).nat_add_dvd_pow_add_pow (b^d) 1

private theorem odd_source {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hcop : d.Coprime 2)
    (hd : d ∣ p^(n.factorization p)+1) : d ∣ n := by
  have hm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩
  have balance := prod_eq_two_mul hn
  have src : 1+p^(n.factorization p) ∣ 2*n :=
    balance ▸ Finset.dvd_prod_of_mem (fun x : ℕ => 1 + x^n.factorization x) hm
  rw [Nat.add_comm] at src
  exact hcop.dvd_of_dvd_mul_left (hd.trans src)

private theorem simple_source {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (u : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257)
    (hp : p.Prime) (hpn : p ∣ n) (hp2 : p ≠ 2) (hp257 : p ≠ 257)
    (hc : d.Coprime 2) (hd : d ∣ p+1) : d ∣ n := by
  have hm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩
  have hsimple := (simple_of_unique_repeated hn.2.ne' u).2 p hm hp2 hp257
  apply odd_source hn hp hpn hc
  simpa only [hsimple,pow_one] using hd

/-- The repeated 257 component supplies a simple prime q. An odd prime s
supplied by the q component cannot in turn supply a square of 3. -/
theorem impossible_chain {n q s k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (u : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257)
    (level : n.factorization 257 % (2*2^k) = 2^k)
    (seed : q ∣ 257^(2^k)+1) (hq : q.Prime) (hq2 : q ≠ 2) (hq257 : q ≠ 257)
    (hqc : q.Coprime 2) (hs : s.Prime) (hs2 : s ≠ 2) (hs257 : s ≠ 257)
    (hsc : s.Coprime 2) (hedge : s ∣ q+1) (hsq : 3^2 ∣ s+1) : False := by
  have h257 : 257 ∣ n := (simple_of_unique_repeated hn.2.ne' u).1
  have qn := odd_source hn (by norm_num : Nat.Prime 257) h257 hqc
    (seed.trans (odd_lift (b:=257) level))
  have sn := simple_source hn u hq qn hq2 hq257 hsc hedge
  have sq := simple_source hn u hs sn hs2 hs257 (by decide : (3^2).Coprime 2) hsq
  exact (by decide : (3:ℕ) ≠ 257) ((u 3).mp ⟨Nat.prime_three,by decide,sq⟩)

theorem L (p a : ℕ) (l : List ℕ) (h : p - 1 = l.prod ∧ (∀ x ∈ l, x.Prime) ∧ (a : ZMod p) ^ (p - 1) = 1 ∧ ∀ x ∈ l, (a : ZMod p) ^ ((p - 1) / x) ≠ 1 := by simp; norm_num; reduce_mod_char; decide) : p.Prime :=
  lucas_primality p a h.2.2.1 fun q hq hd => by
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 (h.1 ▸ hd)
    exact (Nat.prime_dvd_prime_iff_eq hq (h.2.1 x hx)).1 hqx ▸ h.2.2.2 x hx

@[simp] theorem prime_18205937 : Nat.Prime 18205937 := L _ 3 [2, 2, 2, 2, 7, 162553]
@[simp] theorem prime_40594684275326977 : Nat.Prime 40594684275326977 := L _ 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 193, 522373]
@[simp] theorem c4 : Nat.Prime 5740759523 := L _ 2 [2, 19, 1129, 133811]
@[simp] theorem c3 : Nat.Prime 11481519047 := L _ 5 [2, 5740759523]
@[simp] theorem prime_288941887589449729 : Nat.Prime 288941887589449729 := L _ 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 11481519047]

theorem impossible_22 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (u : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257)
    (level : n.factorization 257 % (2*2^22) = 2^22) : False := by
  have seed := modular_witness (b:=257) (d:=288941887589449729) (k:=22) (by decide +kernel)
  exact impossible_chain (s:=71) hn u level seed prime_288941887589449729 (by decide) (by decide)
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem impossible_23 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (u : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257)
    (level : n.factorization 257 % (2*2^23) = 2^23) : False := by
  have seed := modular_witness (b:=257) (d:=40594684275326977) (k:=23) (by decide +kernel)
  exact impossible_chain (s:=18205937) hn u level seed prime_40594684275326977 (by decide) (by decide)
    (by decide) prime_18205937 (by decide) (by decide) (by decide) (by decide) (by decide)

end OMA.Dyadic257Additional

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2.H3 := by
  refine ⟨0,?_⟩
  intro n hn unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ levels
  rcases levels with h | h
  · exact (OMA.Dyadic257Additional.impossible_22 hn unique h).elim
  · exact (OMA.Dyadic257Additional.impossible_23 hn unique h).elim
