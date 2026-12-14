import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-!
The four forced repeated primes and the Lucas certificates below come
from the earlier reduction of the sibling case
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.
Here the additional bound of four on the number of repeated odd primes
contradicts the five-element subset including 65537.
-/

namespace FourRepeatedSuccessors

-- Binary modular exponentiation and the Lucas test, following the verifier
-- in Menelik Baye’s MSE 4756846 reduction (c14d2155d) and futurum-dev’s Erdős 1052 proof (ccd28151f892).
set_option maxRecDepth 12000 in
theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

theorem prime4365089 : Nat.Prime 4365089 := by norm_num
theorem prime332873 : Nat.Prime 332873 := by norm_num
theorem prime6657461 : Nat.Prime 6657461 := by norm_num
set_option maxRecDepth 12000 in
theorem prime33766642193 : Nat.Prime 33766642193 := by
  apply prime_of_cert 33766642193 3 [2, 2, 2, 2, 317, 6657461] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime6657461
set_option maxRecDepth 12000 in
theorem prime38899171806337 : Nat.Prime 38899171806337 := by
  apply prime_of_cert 38899171806337 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 33766642193] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime33766642193
set_option maxRecDepth 12000 in
theorem prime29416339 : Nat.Prime 29416339 := by
  apply prime_of_cert 29416339 3 [2, 3, 3, 3, 7, 59, 1319] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 12000 in
theorem prime731762088686190817 : Nat.Prime 731762088686190817 := by
  apply prime_of_cert 731762088686190817 5 [2, 2, 2, 2, 2, 3, 19, 19, 43, 16693, 29416339] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime29416339
theorem prime54667 : Nat.Prime 54667 := by norm_num
set_option maxRecDepth 12000 in
theorem prime24307900219 : Nat.Prime 24307900219 := by
  apply prime_of_cert 24307900219 2 [2, 3, 3, 7, 3529, 54667] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime54667
set_option maxRecDepth 12000 in
theorem prime7350952105227791 : Nat.Prime 7350952105227791 := by
  apply prime_of_cert 7350952105227791 11 [2, 5, 30241, 24307900219] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime24307900219
set_option maxRecDepth 12000 in
theorem prime9787278161463437771131 : Nat.Prime 9787278161463437771131 := by
  apply prime_of_cert 9787278161463437771131 2 [2, 3, 5, 44381, 7350952105227791] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime7350952105227791
set_option maxRecDepth 12000 in
theorem prime7941317009635833532183463618657 : Nat.Prime 7941317009635833532183463618657 := by
  apply prime_of_cert 7941317009635833532183463618657 3 [2, 2, 2, 2, 2, 13, 17, 17, 17, 397, 9787278161463437771131] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime9787278161463437771131
open OMA.R_Erdos1052_erdos_1052_R1

theorem component {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : Nat.Coprime q 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  apply hq.dvd_of_dvd_mul_left
  rw [← prod_eq_two_mul hn]
  apply hd.trans
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩)

theorem force_square {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : Nat.Coprime q 2)
    (hd : q ∣ 1+p) (he : ¬q ∣ n) : p^2 ∣ n := by
  by_contra hs
  have he1 := (hp.pow_dvd_iff_le_factorization hn.2.ne').mp
    (show p^1 ∣ n by simpa using hpn)
  have he2 := mt (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hs
  have h1 : n.factorization p = 1 := by omega
  exact he (component hn hp hpn hq (by simpa [h1] using hd))

theorem low_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hF : 65537 ^ 2 ∣ n)
    (he : n.factorization 65537 % 32 = 16) {d : ℕ}
    (hcop : Nat.Coprime d 2) (hdiv : d ∣ 65537^16+1) : d ∣ n := by
  let e := n.factorization 65537
  have hex : n.factorization 65537 = 16 * (2*(e / 32)+1) := by dsimp [e]; omega
  have hodd : Odd (2*(e / 32)+1) := ⟨_,rfl⟩
  have base : 65537^16 + 1 ∣ 1 + 65537^(n.factorization 65537) := by
    rw [hex, pow_mul, add_comm 1]; simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow (65537^16) 1
  exact component hn (by norm_num : Nat.Prime 65537) (dvd_trans (by decide : 65537 ∣ 65537^2) hF) hcop (hdiv.trans base)

theorem low_square {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hF : 65537 ^ 2 ∣ n)
    (he : n.factorization 65537 % 32 = 16) {p q : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p 2) (hdiv : p ∣ 65537^16+1) (hq : Nat.Coprime q 2)
    (hsucc : q ∣ 1+p) (hmiss : ¬q ∣ n) : p^2 ∣ n :=
  force_square hn hp (low_dvd hn hF he hcop hdiv) hq hsucc hmiss

end FourRepeatedSuccessors

open FourRepeatedSuccessors

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hns S hS adm prod h4 h3 h5 h7 h19 univ h16 h64 h31 hsmall h223 h991 h1783 h48 mass htwo ha hF h43 partner h8191 hc h7927 he
  have hprime : Nat.Prime 65537 := by norm_num
  have hmem := (hS 65537).mpr ⟨hprime, by decide, hF⟩
  have absent (q : ℕ) (hp : q.Prime) (hlt : q < 1899)
      (hk : q ∉ ([2,3,5,7,19,31,223,991,1783] : List ℕ)) : ¬ q ∣ n := by
    intro hd
    exact hk (by simpa using hsmall q hp hd hlt)
  have member (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hf : p.Coprime 2)
      (hd : p ∣ 65537 ^ 16 + 1) (hop : q.Coprime 2) (hs : q ∣ 1+p)
      (hq : q.Prime) (hlt : q < 1899) (hk : q ∉ ([2,3,5,7,19,31,223,991,1783] : List ℕ)) : p ∈ S :=
    (hS p).mpr ⟨hp, hp2, low_square hn hF he hp hf hd hop hs (absent q hq hlt hk)⟩
  have member1 := member 4365089 17 prime4365089 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have member3 := member 38899171806337 23 prime38899171806337 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have member4 := member 731762088686190817 131 prime731762088686190817 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have member5 := member 7941317009635833532183463618657 607 prime7941317009635833532183463618657 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hL : ({65537, 4365089, 38899171806337, 731762088686190817, 7941317009635833532183463618657} : Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hmem,member1,member3,member4,member5⟩
  have hbound := Finset.card_le_card hL
  have hcount : ({65537,4365089,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ).card = 5 := by decide
  rw [hcount] at hbound
  exact False.elim ((by decide : ¬5 ≤ 4) (hbound.trans hc))
