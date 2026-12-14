import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R2
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

/-! A prime factor of the 257 shift forces first 71 and then a square of 3. -/

namespace OMA.Dyadic257Level22

private theorem prime_13381 : Nat.Prime 13381 := by norm_num

private theorem prime_133811 : Nat.Prime 133811 := by norm_num

private theorem prime_5740759523 : Nat.Prime 5740759523 := by
  refine lucas_primality 5740759523 (2 : ZMod 5740759523) (by reduce_mod_char) (fun r hr hd => ?_)
  have fact : 5740759523 - 1 = [2 ^ 1, 19 ^ 1, 1129 ^ 1, 133811 ^ 1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hdiv⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hdiv)
    subst h
    reduce_mod_char
    decide
  · have h : r = 19 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hdiv)
    subst h
    reduce_mod_char
    decide
  · have h : r = 1129 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hdiv)
    subst h
    reduce_mod_char
    decide
  · have h : r = 133811 := (Nat.prime_dvd_prime_iff_eq hr prime_133811).mp (hr.dvd_of_dvd_pow hdiv)
    subst h
    reduce_mod_char
    decide

private theorem prime_11481519047 : Nat.Prime 11481519047 := by
  refine lucas_primality 11481519047 (5 : ZMod 11481519047) (by reduce_mod_char) (fun r hr hd => ?_)
  have fact : 11481519047 - 1 = [2 ^ 1, 5740759523 ^ 1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hdiv⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hdiv)
    subst h
    reduce_mod_char
    decide
  · have h : r = 5740759523 := (Nat.prime_dvd_prime_iff_eq hr prime_5740759523).mp (hr.dvd_of_dvd_pow hdiv)
    subst h
    reduce_mod_char
    decide

private theorem prime_288941887589449729 : Nat.Prime 288941887589449729 := by
  refine lucas_primality 288941887589449729 (7 : ZMod 288941887589449729) (by reduce_mod_char) (fun r hr hd => ?_)
  have fact : 288941887589449729 - 1 = [2 ^ 23, 3 ^ 1, 11481519047 ^ 1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hdiv⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hdiv)
    subst h
    reduce_mod_char
    decide
  · have h : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hdiv)
    subst h
    reduce_mod_char
    decide
  · have h : r = 11481519047 := (Nat.prime_dvd_prime_iff_eq hr prime_11481519047).mp (hr.dvd_of_dvd_pow hdiv)
    subst h
    reduce_mod_char
    decide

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

private theorem factor_at_level {e : ℕ} (he : e % (2 * 2^22) = 2^22) :
    288941887589449729 ∣ 257^e + 1 :=
  (modular_witness (b:=257) (d:=288941887589449729) (k:=22) (by decide +kernel)).trans
    (odd_lift (b:=257) he)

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

/-- The level itself is impossible for every unitary perfect number whose
only repeated odd prime is 257. -/
theorem impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (u : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257)
    (level : n.factorization 257 % (2 * 2^22) = 2^22) : False := by
  have h257 : 257 ∣ n := (simple_of_unique_repeated hn.2.ne' u).1
  have qn : 288941887589449729 ∣ n :=
    odd_source (p:=257) hn (by norm_num) h257 (by decide) (factor_at_level level)
  have sn : 71 ∣ n :=
    simple_source hn u prime_288941887589449729 qn (by decide) (by decide)
      (by decide) (by decide)
  have sq : 3^2 ∣ n :=
    simple_source (p:=71) hn u (by norm_num) sn (by decide) (by decide)
      (by decide) (by decide)
  exact (by decide : (3:ℕ) ≠ 257) ((u 3).mp ⟨Nat.prime_three,by decide,sq⟩)

end OMA.Dyadic257Level22

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R2.H2 := by
  refine ⟨0,?_⟩
  intro n hn u _ _ _
  dsimp only
  intro level _
  exact (OMA.Dyadic257Level22.impossible hn u level).elim
