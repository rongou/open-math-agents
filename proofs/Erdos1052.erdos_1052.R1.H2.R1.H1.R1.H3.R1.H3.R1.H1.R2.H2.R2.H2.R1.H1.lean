import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1
-- The modular exponentiation verifier for the 29-adic Lucas certificates builds on project PR #42675.

/-! Two independent components of a unitary-perfect number constrain the exponents and the second repeated odd prime. The small numerical prime-factor certificates use the FactorDB entries for 17^256+1 and 17^2048+1 and the original 17/29 and binary-source calculations. The Lean kernel checks each factor and each successor used below. -/


/-
For the branch with a repeated factor 17, a prime in its odd source is
either repeated or has exponent one and contributes its successor.
Two distinct ordinary sources cannot supply a simple prime twice.
The finite cases below combine this observation with the unique prime
of odd exponent congruent to two modulo three.
The factors used at the indices 8 and 11 were listed by FactorDB for
17^256+1 and 17^2048+1. The modular and Lucas certificates below
independently verify their divisibility and primality.
-/
namespace OMA.SeventeenSource
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1 (mem_S_of)

abbrev Kernel (n : ℕ) (S : Finset ℕ) := ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n

structure Data (n : ℕ) (S : Finset ℕ) (q : ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  kernel : Kernel n S
  seventeen : 17∈S
  qclass : q%9=5
  uniq : ∀y∈n.primeFactors,y%3=2 → n.factorization y%2=1 → y=q

private theorem component {n r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pr : r.Prime) (dr : r∣n) :
    (1+r^(n.factorization r))∣2*n := by
  rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
  exact dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨pr,dr,h.2.ne'⟩)

private theorem from_component {n r c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pr : r.Prime) (dr : r∣n) (pc : c.Prime) (c2 : c≠2) (dv : c∣r^(n.factorization r)+1) : c∣n := by
  have prod := dv.trans (Nat.add_comm .. ▸ component h pr dr)
  exact (pc.dvd_mul.mp prod).resolve_left (fun hit => c2 ((Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp hit))

private theorem dyadic_divisor {b e : ℕ} (pos : 0<e) : b^(2^(padicValNat 2 e))+1∣b^e+1 := by
  let u := e/2^(e.factorization 2)
  have nd : ¬2∣u := Nat.not_dvd_ordCompl Nat.prime_two pos.ne'
  have eq : 2^(padicValNat 2 e)*u=e := by
    simpa only [u,Nat.factorization_def _ Nat.prime_two] using Nat.ordProj_mul_ordCompl_eq_self e 2
  have odd : Odd u := Nat.odd_iff.mpr (by omega)
  have d := odd.nat_add_dvd_pow_add_pow (b^(2^(padicValNat 2 e))) 1
  rwa [one_pow,←pow_mul,eq] at d

theorem root {n q s p : ℕ} {S : Finset ℕ} (h : Data n S q)
    (phase : padicValNat 2 (n.factorization 17)=s) (pp : p.Prime) (p2 : p≠2)
    (edge : p∣17^(2^s)+1) : p∣n := by
  have pr : Nat.Prime 17 := by decide
  have d : 17∣n := (dvd_pow_self 17 (by decide : 2≠0)).trans ((h.kernel 17).mp h.seventeen).2.2
  have base := dyadic_divisor (b:=17) (pr.factorization_pos_of_dvd h.perfect.2.ne' d)
  exact from_component h.perfect pr d pp p2 (edge.trans (phase ▸ base))

private theorem simple {n q z p : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (pp : p.Prime) (p2 : p≠2) (pn : p∣n) (n17 : p≠17) (nz : p≠z) : n.factorization p=1 := by
  have pos := pp.factorization_pos_of_dvd h.perfect.2.ne' pn
  have small : ¬2≤n.factorization p := by
    intro le
    have ins := (h.kernel p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization h.perfect.2.ne').mpr le⟩
    simp [pair,n17,nz] at ins
  omega

private theorem successor {n r p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (rp : r.Prime) (rn : r∣n)
    (one : n.factorization r=1) (pp : p.Prime) (p2 : p≠2) (d : p∣r+1) : p∣n :=
  from_component h rp rn pp p2 (by simpa only [one,pow_one] using d)

private theorem mod9_repeated {n q p : ℕ} {S : Finset ℕ} (h : Data n S q) (pp : p.Prime)
    (p2 : p≠2) (pn : p∣n) (cl : p%9=2 ∨ p%9=8) : p∈S := by
  have c3 : p%3=2 := by omega
  exact mem_S_of h.perfect h.kernel h.uniq pp p2 c3 (by rintro rfl; have := h.qclass; omega) pn

private theorem exceptional {n q p : ℕ} {S : Finset ℕ} (h : Data n S q) (pp : p.Prime)
    (pn : p∣n) (cl : p%3=2) (one : n.factorization p=1) : p=q :=
  h.uniq p (Nat.mem_primeFactors.mpr ⟨pp,pn,h.perfect.2.ne'⟩) cl (by simp [one])

private theorem square_at_one {n p : ℕ} (hp : Erdos1052.IsUnitaryPerfect n) (pr : p.Prime)
    (one : n.factorization p=1) (dv : p^2∣2*n) (odd : p≠2) : False := by
  have cop : Nat.Coprime (p^2) 2 := ((Nat.coprime_primes pr Nat.prime_two).mpr odd).pow_left 2
  have bad := (pr.pow_dvd_iff_le_factorization hp.2.ne').mp (cop.dvd_of_dvd_mul_left dv)
  omega

private theorem repeat_from_square {n r y : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (rp : r.Prime)
    (rn : r∣n) (one : n.factorization r=1) (w : y^2∣r+1) : y^2∣2*n := by
  exact w.trans (by simpa only [one,pow_one,Nat.add_comm] using component h rp rn)

private theorem repeat_from_pair {n r s y : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rp : r.Prime) (rn : r∣n) (sp : s.Prime) (sn : s∣n) (rs : r≠s)
    (ro : n.factorization r=1) (so : n.factorization s=1) (yr : y∣r+1) (ys : y∣s+1) : y^2∣2*n := by
  have sub : ({r,s}:Finset ℕ)⊆n.primeFactors := by
    intro u m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨rp,rn,h.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨sp,sn,h.2.ne'⟩
  rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
  apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (fun x : ℕ => 1+x^(n.factorization x)) sub)
  simpa only [prod_insert (notMem_singleton.mpr rs),prod_singleton,ro,so,pow_one,pow_two,Nat.add_comm 1] using Nat.mul_dvd_mul yr ys

private def residue (p : ℕ) : ℕ → ℕ
  | 0 => 17%p
  | s+1 => (residue p s * residue p s)%p

private theorem residue_eq (p s : ℕ) : 17^(2^s)%p=residue p s := by
  induction s with
  | zero => simp [residue]
  | succ s ih =>
    rw [show 2^(s+1)=2^s*2 by rw [pow_succ],pow_mul,pow_two,Nat.mul_mod,ih]
    rfl

private theorem divides_phase {p s : ℕ} (big : 1<p) (cert : (residue p s+1)%p=0) :
    p∣17^(2^s)+1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,residue_eq,Nat.mod_eq_of_lt big]
  exact cert

/- Binary Lucas certificates follow the verified 19423 prime catalogue. -/
namespace SeventeenPratt
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h






theorem certify (n g bits : ℕ) (fs : List ℕ) (hn : 1<n)
    (power : n-1 < 2^bits) (decomp : fs.prod = n-1)
    (primes : ∀ p ∈ fs, Nat.Prime p)
    (check : modPow n g bits (n-1) = 1 ∧
      fs.all (fun p => !(modPow n g bits ((n-1)/p) == 1)) = true) : n.Prime := by
  have translate (e : ℕ) (he : e < 2^bits) :
      (g : ZMod n)^e = 1 ↔ modPow n g bits e = 1 := by
    rw [modPow_correct _ _ _ _ (by omega) he]
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hn] using
      (ZMod.natCast_eq_natCast_iff' (g^e) 1 n)
  apply lucas_primality n (g : ZMod n) ((translate (n-1) power).mpr check.1)
  intro p hp hd
  rw [←decomp] at hd
  obtain ⟨q,hq,d⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp d
  subst q
  have test := List.all_eq_true.mp check.2 p hq
  have notone : modPow n g bits ((n-1)/p) ≠ 1 := by simpa using test
  exact fun h => notone ((translate _ (lt_of_le_of_lt (Nat.div_le_self _ _) power)).mp h)



end SeventeenPratt

private theorem prime2 : Nat.Prime 2 := by norm_num

private theorem prime3 : Nat.Prime 3 := by norm_num

private theorem prime5 : Nat.Prime 5 := by norm_num

private theorem prime7 : Nat.Prime 7 := by norm_num

private theorem prime11 : Nat.Prime 11 := by norm_num

private theorem prime13 : Nat.Prime 13 := by norm_num

private theorem prime17 : Nat.Prime 17 := by norm_num

private theorem prime19 : Nat.Prime 19 := by norm_num

private theorem prime29 : Nat.Prime 29 := by norm_num

private theorem prime31 : Nat.Prime 31 := by norm_num

private theorem prime41 : Nat.Prime 41 := by norm_num

private theorem prime43 : Nat.Prime 43 := by norm_num

private theorem prime47 : Nat.Prime 47 := by norm_num

private theorem prime53 : Nat.Prime 53 := by norm_num

private theorem prime79 : Nat.Prime 79 := by norm_num

private theorem prime89 : Nat.Prime 89 := by norm_num

private theorem prime101 : Nat.Prime 101 := by norm_num

private theorem prime109 : Nat.Prime 109 := by norm_num

private theorem prime113 : Nat.Prime 113 := by norm_num

private theorem prime151 : Nat.Prime 151 := by norm_num

private theorem prime157 : Nat.Prime 157 := by norm_num

private theorem prime167 : Nat.Prime 167 := by norm_num

private theorem prime173 : Nat.Prime 173 := by norm_num

private theorem prime181 : Nat.Prime 181 := by norm_num

private theorem prime197 : Nat.Prime 197 := by norm_num

private theorem prime199 : Nat.Prime 199 := by norm_num

private theorem prime233 : Nat.Prime 233 := by norm_num

private theorem prime251 : Nat.Prime 251 := by norm_num

private theorem prime257 : Nat.Prime 257 := by norm_num

private theorem prime347 : Nat.Prime 347 := by norm_num

private theorem prime353 : Nat.Prime 353 := by norm_num

private theorem prime463 : Nat.Prime 463 := by norm_num

private theorem prime509 : Nat.Prime 509 := by norm_num

private theorem prime523 : Nat.Prime 523 := by norm_num

private theorem prime541 : Nat.Prime 541 := by norm_num

private theorem prime563 : Nat.Prime 563 := by norm_num

private theorem prime601 : Nat.Prime 601 := by norm_num

private theorem prime647 : Nat.Prime 647 := by norm_num

private theorem prime709 : Nat.Prime 709 := by norm_num

private theorem prime769 : Nat.Prime 769 := by norm_num

private theorem prime1093 : Nat.Prime 1093 := by norm_num

private theorem prime1301 : Nat.Prime 1301 := by norm_num

private theorem prime1409 : Nat.Prime 1409 := by norm_num

private theorem prime1429 : Nat.Prime 1429 := by norm_num

private theorem prime1709 : Nat.Prime 1709 := by norm_num

private theorem prime1789 : Nat.Prime 1789 := by norm_num

private theorem prime1877 : Nat.Prime 1877 := by norm_num

private theorem prime3329 : Nat.Prime 3329 := by norm_num

private theorem prime5519 : Nat.Prime 5519 := by norm_num

private theorem prime5717 : Nat.Prime 5717 := by norm_num

private theorem prime8329 : Nat.Prime 8329 := by norm_num

private theorem prime9091 : Nat.Prime 9091 := by norm_num

private theorem prime9811 : Nat.Prime 9811 := by norm_num

private theorem prime13121 : Nat.Prime 13121 := by norm_num

private theorem prime17783 : Nat.Prime 17783 := by norm_num

private theorem prime18913 : Nat.Prime 18913 := by norm_num

private theorem prime19447 : Nat.Prime 19447 := by norm_num

private theorem prime41761 : Nat.Prime 41761 := by norm_num

private theorem prime43721 : Nat.Prime 43721 := by norm_num

private theorem prime49537 : Nat.Prime 49537 := by norm_num

private theorem prime65537 : Nat.Prime 65537 := by norm_num

private theorem prime74561 : Nat.Prime 74561 := by norm_num

private theorem prime87443 : Nat.Prime 87443 := by norm_num

private theorem prime138497 : Nat.Prime 138497 := by norm_num

private theorem prime146477 : Nat.Prime 146477 := by norm_num

private theorem prime165569 : Nat.Prime 165569 := by norm_num

private theorem prime184417 : Nat.Prime 184417 := by norm_num

private theorem prime272257 : Nat.Prime 272257 := by norm_num

private theorem prime395459 : Nat.Prime 395459 := by norm_num

private theorem prime544513 : Nat.Prime 544513 := by norm_num

private theorem prime596489 : Nat.Prime 596489 := by norm_num

private theorem prime1801601 : Nat.Prime 1801601 := by norm_num

private theorem prime4169729 : Nat.Prime 4169729 := by norm_num

private theorem prime6926567 : Nat.Prime 6926567 := by norm_num

private theorem prime22265857 : Nat.Prime 22265857 := by
  apply SeventeenPratt.certify 22265857 5 25 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,151] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,151] : List ℕ), r=2 ∨ r=3 ∨ r=151 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime151
  · decide +kernel

private theorem prime167772161 : Nat.Prime 167772161 := by
  apply SeventeenPratt.certify 167772161 3 28 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5] : List ℕ), r=2 ∨ r=5 := by decide +kernel
    rcases hs r hr with rfl|rfl
    · exact prime2
    · exact prime5
  · decide +kernel

private theorem prime330301441 : Nat.Prime 330301441 := by
  apply SeventeenPratt.certify 330301441 22 29 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,7] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,7] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=7 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime7
  · decide +kernel

private theorem prime411769103 : Nat.Prime 411769103 := by
  apply SeventeenPratt.certify 411769103 5 29 [2,19,1301,8329] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,19,1301,8329] : List ℕ), r=2 ∨ r=19 ∨ r=1301 ∨ r=8329 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime19
    · exact prime1301
    · exact prime8329
  · decide +kernel

private theorem prime6115414751 : Nat.Prime 6115414751 := by
  apply SeventeenPratt.certify 6115414751 19 33 [2,5,5,5,167,146477] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,5,5,5,167,146477] : List ℕ), r=2 ∨ r=5 ∨ r=167 ∨ r=146477 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime167
    · exact prime146477
  · decide +kernel

private theorem prime52556480513 : Nat.Prime 52556480513 := by
  apply SeventeenPratt.certify 52556480513 3 36 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,1709,1877] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,1709,1877] : List ℕ), r=2 ∨ r=1709 ∨ r=1877 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime1709
    · exact prime1877
  · decide +kernel

private theorem prime506498285309 : Nat.Prime 506498285309 := by
  apply SeventeenPratt.certify 506498285309 2 39 [2,2,101,181,6926567] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,101,181,6926567] : List ℕ), r=2 ∨ r=101 ∨ r=181 ∨ r=6926567 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime101
    · exact prime181
    · exact prime6926567
  · decide +kernel

private theorem prime150292432920577 : Nat.Prime 150292432920577 := by
  apply SeventeenPratt.certify 150292432920577 5 48 [2,2,2,2,2,2,2,2,2,2,2,2,2,3,6115414751] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,2,2,3,6115414751] : List ℕ), r=2 ∨ r=3 ∨ r=6115414751 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime6115414751
  · decide +kernel

private theorem prime55582108833239041 : Nat.Prime 55582108833239041 := by
  apply SeventeenPratt.certify 55582108833239041 46 56 [2,2,2,2,2,2,2,2,2,2,2,2,3,5,13,13,13,411769103] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,2,3,5,13,13,13,411769103] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=13 ∨ r=411769103 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime13
    · exact prime411769103
  · decide +kernel

private theorem prime416420137483480695801857 : Nat.Prime 416420137483480695801857 := by
  apply SeventeenPratt.certify 416420137483480695801857 3 79 [2,2,2,2,2,2,2,2,2,2,2,53,1789,9091,395459,596489] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,53,1789,9091,395459,596489] : List ℕ), r=2 ∨ r=53 ∨ r=1789 ∨ r=9091 ∨ r=395459 ∨ r=596489 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime53
    · exact prime1789
    · exact prime9091
    · exact prime395459
    · exact prime596489
  · decide +kernel

private theorem cert1_5 : 5∣17^(2^1)+1 :=
  divides_phase (p:=5) (s:=1) (by decide) (by decide +kernel)

private theorem cert1_29 : 29∣17^(2^1)+1 :=
  divides_phase (p:=29) (s:=1) (by decide) (by decide +kernel)

private theorem cert2_41761 : 41761∣17^(2^2)+1 :=
  divides_phase (p:=41761) (s:=2) (by decide) (by decide +kernel)

private theorem cert3_18913 : 18913∣17^(2^3)+1 :=
  divides_phase (p:=18913) (s:=3) (by decide) (by decide +kernel)

private theorem cert3_184417 : 184417∣17^(2^3)+1 :=
  divides_phase (p:=184417) (s:=3) (by decide) (by decide +kernel)

private theorem cert4_257 : 257∣17^(2^4)+1 :=
  divides_phase (p:=257) (s:=4) (by decide) (by decide +kernel)

private theorem cert4_1801601 : 1801601∣17^(2^4)+1 :=
  divides_phase (p:=1801601) (s:=4) (by decide) (by decide +kernel)

private theorem cert5_1409 : 1409∣17^(2^5)+1 :=
  divides_phase (p:=1409) (s:=5) (by decide) (by decide +kernel)

private theorem cert5_165569 : 165569∣17^(2^5)+1 :=
  divides_phase (p:=165569) (s:=5) (by decide) (by decide +kernel)

private theorem cert6_769 : 769∣17^(2^6)+1 :=
  divides_phase (p:=769) (s:=6) (by decide) (by decide +kernel)

private theorem cert6_138497 : 138497∣17^(2^6)+1 :=
  divides_phase (p:=138497) (s:=6) (by decide) (by decide +kernel)

private theorem cert7_3329 : 3329∣17^(2^7)+1 :=
  divides_phase (p:=3329) (s:=7) (by decide) (by decide +kernel)

private theorem cert7_544513 : 544513∣17^(2^7)+1 :=
  divides_phase (p:=544513) (s:=7) (by decide) (by decide +kernel)

private theorem cert8_150292432920577 : 150292432920577∣17^(2^8)+1 :=
  divides_phase (p:=150292432920577) (s:=8) (by decide) (by decide +kernel)

private theorem cert8_416420137483480695801857 : 416420137483480695801857∣17^(2^8)+1 :=
  divides_phase (p:=416420137483480695801857) (s:=8) (by decide) (by decide +kernel)

private theorem cert11_52556480513 : 52556480513∣17^(2^11)+1 :=
  divides_phase (p:=52556480513) (s:=11) (by decide) (by decide +kernel)

private theorem cert11_55582108833239041 : 55582108833239041∣17^(2^11)+1 :=
  divides_phase (p:=55582108833239041) (s:=11) (by decide) (by decide +kernel)

private theorem cert12_4169729 : 4169729∣17^(2^12)+1 :=
  divides_phase (p:=4169729) (s:=12) (by decide) (by decide +kernel)

private theorem cert13_65537 : 65537∣17^(2^13)+1 :=
  divides_phase (p:=65537) (s:=13) (by decide) (by decide +kernel)

private theorem cert13_22265857 : 22265857∣17^(2^13)+1 :=
  divides_phase (p:=22265857) (s:=13) (by decide) (by decide +kernel)

private theorem cert17_330301441 : 330301441∣17^(2^17)+1 :=
  divides_phase (p:=330301441) (s:=17) (by decide) (by decide +kernel)

private theorem cert24_167772161 : 167772161∣17^(2^24)+1 :=
  divides_phase (p:=167772161) (s:=24) (by decide) (by decide +kernel)

theorem phase1 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=1) : z∈({29}:Finset ℕ) := by
  by_contra outside
  have d29 := root h phase prime29 (by decide) cert1_29
  have u29 := simple h pair prime29 (by decide) d29 (by decide) (fun t => outside (t ▸ (by decide : 29∈({29}:Finset ℕ))))
  have eq := exceptional h prime29 d29 (by decide) u29
  exact (by decide : 29%9≠5) (eq.symm ▸ h.qclass)

theorem phase2 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=2) : z∈({5,19,79,157,41761}:Finset ℕ) := by
  by_contra outside
  have d41761 := root h phase prime41761 (by decide) cert2_41761
  have u41761 := simple h pair prime41761 (by decide) d41761 (by decide) (fun t => outside (t ▸ (by decide : 41761∈({5,19,79,157,41761}:Finset ℕ))))
  have d157 := successor h.perfect prime41761 d41761 u41761 prime157 (by decide) (by decide)
  have u157 := simple h pair prime157 (by decide) d157 (by decide) (fun t => outside (t ▸ (by decide : 157∈({5,19,79,157,41761}:Finset ℕ))))
  have d79 := successor h.perfect prime157 d157 u157 prime79 (by decide) (by decide)
  have u79 := simple h pair prime79 (by decide) d79 (by decide) (fun t => outside (t ▸ (by decide : 79∈({5,19,79,157,41761}:Finset ℕ))))
  have d5 := successor h.perfect prime79 d79 u79 prime5 (by decide) (by decide)
  have d19 := successor h.perfect prime41761 d41761 u41761 prime19 (by decide) (by decide)
  have u19 := simple h pair prime19 (by decide) d19 (by decide) (fun t => outside (t ▸ (by decide : 19∈({5,19,79,157,41761}:Finset ℕ))))
  have u5 := simple h pair prime5 (by decide) d5 (by decide) (fun t => outside (t ▸ (by decide : 5∈({5,19,79,157,41761}:Finset ℕ))))
  exact square_at_one h.perfect prime5 u5 (repeat_from_pair h.perfect prime79 d79 prime19 d19 (by decide) u79 u19 (by decide) (by decide)) (by decide)

theorem phase3 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=3) : False := by
  by_cases off173 : z=173
  · subst z
    have d18913 := root h phase prime18913 (by decide) cert3_18913
    have u18913 := simple h pair prime18913 (by decide) d18913 (by decide) (by decide)
    have d7 := successor h.perfect prime18913 d18913 u18913 prime7 (by decide) (by decide)
    have u7 := simple h pair prime7 (by decide) d7 (by decide) (by decide)
    exact square_at_one h.perfect prime7 u7 (repeat_from_square h.perfect prime18913 d18913 u18913 (by decide)) (by decide)
  by_cases off184417 : z=184417
  · subst z
    have d18913 := root h phase prime18913 (by decide) cert3_18913
    have u18913 := simple h pair prime18913 (by decide) d18913 (by decide) (by decide)
    have d7 := successor h.perfect prime18913 d18913 u18913 prime7 (by decide) (by decide)
    have u7 := simple h pair prime7 (by decide) d7 (by decide) (by decide)
    exact square_at_one h.perfect prime7 u7 (repeat_from_square h.perfect prime18913 d18913 u18913 (by decide)) (by decide)
  have d184417 := root h phase prime184417 (by decide) cert3_184417
  have u184417 := simple h pair prime184417 (by decide) d184417 (by decide) (Ne.symm off184417)
  have d173 := successor h.perfect prime184417 d184417 u184417 prime173 (by decide) (by decide)
  have u173 := simple h pair prime173 (by decide) d173 (by decide) (Ne.symm off173)
  have eq := exceptional h prime173 d173 (by decide) u173
  exact (by decide : 173%9≠5) (eq.symm ▸ h.qclass)

theorem phase4 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=4) : False := by
  by_cases off1801601 : z=1801601
  · subst z
    have d257 := root h phase prime257 (by decide) cert4_257
    have u257 := simple h pair prime257 (by decide) d257 (by decide) (by decide)
    have d43 := successor h.perfect prime257 d257 u257 prime43 (by decide) (by decide)
    have u43 := simple h pair prime43 (by decide) d43 (by decide) (by decide)
    have d11 := successor h.perfect prime43 d43 u43 prime11 (by decide) (by decide)
    have u11 := simple h pair prime11 (by decide) d11 (by decide) (by decide)
    have eq := exceptional h prime11 d11 (by decide) u11
    exact (by decide : 11%9≠5) (eq.symm ▸ h.qclass)
  have d1801601 := root h phase prime1801601 (by decide) cert4_1801601
  have u1801601 := simple h pair prime1801601 (by decide) d1801601 (by decide) (Ne.symm off1801601)
  have eq := exceptional h prime1801601 d1801601 (by decide) u1801601
  exact (by decide : 1801601%9≠5) (eq.symm ▸ h.qclass)

theorem phase5 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=5) : False := by
  by_cases off1409 : z=1409
  · subst z
    have d165569 := root h phase prime165569 (by decide) cert5_165569
    have u165569 := simple h pair prime165569 (by decide) d165569 (by decide) (by decide)
    have d5519 := successor h.perfect prime165569 d165569 u165569 prime5519 (by decide) (by decide)
    have u5519 := simple h pair prime5519 (by decide) d5519 (by decide) (by decide)
    have eq := exceptional h prime5519 d5519 (by decide) u5519
    exact (by decide : 5519%9≠5) (eq.symm ▸ h.qclass)
  by_cases off165569 : z=165569
  · subst z
    have d1409 := root h phase prime1409 (by decide) cert5_1409
    have u1409 := simple h pair prime1409 (by decide) d1409 (by decide) (by decide)
    have d47 := successor h.perfect prime1409 d1409 u1409 prime47 (by decide) (by decide)
    have u47 := simple h pair prime47 (by decide) d47 (by decide) (by decide)
    have eq := exceptional h prime47 d47 (by decide) u47
    exact (by decide : 47%9≠5) (eq.symm ▸ h.qclass)
  have d1409 := root h phase prime1409 (by decide) cert5_1409
  have d165569 := root h phase prime165569 (by decide) cert5_165569
  have u1409 := simple h pair prime1409 (by decide) d1409 (by decide) (Ne.symm off1409)
  have u165569 := simple h pair prime165569 (by decide) d165569 (by decide) (Ne.symm off165569)
  exact (by decide : 1409≠165569) ((exceptional h prime1409 d1409 (by decide) u1409).trans (exceptional h prime165569 d165569 (by decide) u165569).symm)

theorem phase6 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=6) : False := by
  by_cases off11 : z=11
  · subst z
    have d138497 := root h phase prime138497 (by decide) cert6_138497
    have u138497 := simple h pair prime138497 (by decide) d138497 (by decide) (by decide)
    have d41 := successor h.perfect prime138497 d138497 u138497 prime41 (by decide) (by decide)
    have u41 := simple h pair prime41 (by decide) d41 (by decide) (by decide)
    exact (by decide : 41≠138497) ((exceptional h prime41 d41 (by decide) u41).trans (exceptional h prime138497 d138497 (by decide) u138497).symm)
  by_cases off769 : z=769
  · subst z
    have d138497 := root h phase prime138497 (by decide) cert6_138497
    have u138497 := simple h pair prime138497 (by decide) d138497 (by decide) (by decide)
    have d41 := successor h.perfect prime138497 d138497 u138497 prime41 (by decide) (by decide)
    have u41 := simple h pair prime41 (by decide) d41 (by decide) (by decide)
    exact (by decide : 41≠138497) ((exceptional h prime41 d41 (by decide) u41).trans (exceptional h prime138497 d138497 (by decide) u138497).symm)
  have d769 := root h phase prime769 (by decide) cert6_769
  have u769 := simple h pair prime769 (by decide) d769 (by decide) (Ne.symm off769)
  have d11 := successor h.perfect prime769 d769 u769 prime11 (by decide) (by decide)
  have u11 := simple h pair prime11 (by decide) d11 (by decide) (Ne.symm off11)
  have eq := exceptional h prime11 d11 (by decide) u11
  exact (by decide : 11%9≠5) (eq.symm ▸ h.qclass)

theorem phase7 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=7) : False := by
  by_cases off3329 : z=3329
  · subst z
    have d544513 := root h phase prime544513 (by decide) cert7_544513
    have u544513 := simple h pair prime544513 (by decide) d544513 (by decide) (by decide)
    have d272257 := successor h.perfect prime544513 d544513 u544513 prime272257 (by decide) (by decide)
    have u272257 := simple h pair prime272257 (by decide) d272257 (by decide) (by decide)
    have d19447 := successor h.perfect prime272257 d272257 u272257 prime19447 (by decide) (by decide)
    have u19447 := simple h pair prime19447 (by decide) d19447 (by decide) (by decide)
    have d11 := successor h.perfect prime19447 d19447 u19447 prime11 (by decide) (by decide)
    have u11 := simple h pair prime11 (by decide) d11 (by decide) (by decide)
    have eq := exceptional h prime11 d11 (by decide) u11
    exact (by decide : 11%9≠5) (eq.symm ▸ h.qclass)
  have d3329 := root h phase prime3329 (by decide) cert7_3329
  have u3329 := simple h pair prime3329 (by decide) d3329 (by decide) (Ne.symm off3329)
  have eq := exceptional h prime3329 d3329 (by decide) u3329
  exact (by decide : 3329%9≠5) (eq.symm ▸ h.qclass)

theorem phase13 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=13) : False := by
  by_cases off65537 : z=65537
  · subst z
    have d22265857 := root h phase prime22265857 (by decide) cert13_22265857
    have u22265857 := simple h pair prime22265857 (by decide) d22265857 (by decide) (by decide)
    have d647 := successor h.perfect prime22265857 d22265857 u22265857 prime647 (by decide) (by decide)
    have u647 := simple h pair prime647 (by decide) d647 (by decide) (by decide)
    have eq := exceptional h prime647 d647 (by decide) u647
    exact (by decide : 647%9≠5) (eq.symm ▸ h.qclass)
  have d65537 := root h phase prime65537 (by decide) cert13_65537
  have u65537 := simple h pair prime65537 (by decide) d65537 (by decide) (Ne.symm off65537)
  have eq := exceptional h prime65537 d65537 (by decide) u65537
  exact (by decide : 65537%9≠5) (eq.symm ▸ h.qclass)

theorem phase8 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=8) : False := by
  by_cases off5717 : z=5717
  · subst z
    have d150292432920577 := root h phase prime150292432920577 (by decide) cert8_150292432920577
    have u150292432920577 := simple h pair prime150292432920577 (by decide) d150292432920577 (by decide) (by decide)
    have d87443 := successor h.perfect prime150292432920577 d150292432920577 u150292432920577 prime87443 (by decide) (by decide)
    have u87443 := simple h pair prime87443 (by decide) d87443 (by decide) (by decide)
    have eq := exceptional h prime87443 d87443 (by decide) u87443
    exact (by decide : 87443%9≠5) (eq.symm ▸ h.qclass)
  by_cases off150292432920577 : z=150292432920577
  · subst z
    have d416420137483480695801857 := root h phase prime416420137483480695801857 (by decide) cert8_416420137483480695801857
    have u416420137483480695801857 := simple h pair prime416420137483480695801857 (by decide) d416420137483480695801857 (by decide) (by decide)
    have d49537 := successor h.perfect prime416420137483480695801857 d416420137483480695801857 u416420137483480695801857 prime49537 (by decide) (by decide)
    have u49537 := simple h pair prime49537 (by decide) d49537 (by decide) (by decide)
    have d47 := successor h.perfect prime49537 d49537 u49537 prime47 (by decide) (by decide)
    have u47 := simple h pair prime47 (by decide) d47 (by decide) (by decide)
    have eq := exceptional h prime47 d47 (by decide) u47
    exact (by decide : 47%9≠5) (eq.symm ▸ h.qclass)
  have d150292432920577 := root h phase prime150292432920577 (by decide) cert8_150292432920577
  have u150292432920577 := simple h pair prime150292432920577 (by decide) d150292432920577 (by decide) (Ne.symm off150292432920577)
  have d5717 := successor h.perfect prime150292432920577 d150292432920577 u150292432920577 prime5717 (by decide) (by decide)
  have u5717 := simple h pair prime5717 (by decide) d5717 (by decide) (Ne.symm off5717)
  have eq := exceptional h prime5717 d5717 (by decide) u5717
  exact (by decide : 5717%9≠5) (eq.symm ▸ h.qclass)

theorem phase11 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=11) : False := by
  by_cases off52556480513 : z=52556480513
  · subst z
    have d55582108833239041 := root h phase prime55582108833239041 (by decide) cert11_55582108833239041
    have u55582108833239041 := simple h pair prime55582108833239041 (by decide) d55582108833239041 (by decide) (by decide)
    have d506498285309 := successor h.perfect prime55582108833239041 d55582108833239041 u55582108833239041 prime506498285309 (by decide) (by decide)
    have u506498285309 := simple h pair prime506498285309 (by decide) d506498285309 (by decide) (by decide)
    have d13121 := successor h.perfect prime506498285309 d506498285309 u506498285309 prime13121 (by decide) (by decide)
    have u13121 := simple h pair prime13121 (by decide) d13121 (by decide) (by decide)
    have eq := exceptional h prime13121 d13121 (by decide) u13121
    exact (by decide : 13121%9≠5) (eq.symm ▸ h.qclass)
  have d52556480513 := root h phase prime52556480513 (by decide) cert11_52556480513
  have u52556480513 := simple h pair prime52556480513 (by decide) d52556480513 (by decide) (Ne.symm off52556480513)
  have eq := exceptional h prime52556480513 d52556480513 (by decide) u52556480513
  exact (by decide : 52556480513%9≠5) (eq.symm ▸ h.qclass)

theorem phase12 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=12) : z∈({4169729}:Finset ℕ) := by
  by_contra outside
  have d4169729 := root h phase prime4169729 (by decide) cert12_4169729
  have u4169729 := simple h pair prime4169729 (by decide) d4169729 (by decide) (fun t => outside (t ▸ (by decide : 4169729∈({4169729}:Finset ℕ))))
  have eq := exceptional h prime4169729 d4169729 (by decide) u4169729
  exact (by decide : 4169729%9≠5) (eq.symm ▸ h.qclass)

theorem phase17 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=17) : z∈({330301441}:Finset ℕ) := by
  by_cases off251 : z=251
  · subst z
    exfalso
    have d330301441 := root h phase prime330301441 (by decide) cert17_330301441
    have u330301441 := simple h pair prime330301441 (by decide) d330301441 (by decide) (by decide)
    have d17783 := successor h.perfect prime330301441 d330301441 u330301441 prime17783 (by decide) (by decide)
    have u17783 := simple h pair prime17783 (by decide) d17783 (by decide) (by decide)
    have eq := exceptional h prime17783 d17783 (by decide) u17783
    exact (by decide : 17783%9≠5) (eq.symm ▸ h.qclass)
  by_cases off330301441 : z=330301441
  · subst z
    decide
  exfalso
  have d330301441 := root h phase prime330301441 (by decide) cert17_330301441
  have u330301441 := simple h pair prime330301441 (by decide) d330301441 (by decide) (Ne.symm off330301441)
  have d251 := successor h.perfect prime330301441 d330301441 u330301441 prime251 (by decide) (by decide)
  have u251 := simple h pair prime251 (by decide) d251 (by decide) (Ne.symm off251)
  have eq := exceptional h prime251 d251 (by decide) u251
  exact (by decide : 251%9≠5) (eq.symm ▸ h.qclass)

theorem phase24 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=24) : z∈({167772161}:Finset ℕ) := by
  by_contra outside
  have d167772161 := root h phase prime167772161 (by decide) cert24_167772161
  have u167772161 := simple h pair prime167772161 (by decide) d167772161 (by decide) (fun t => outside (t ▸ (by decide : 167772161∈({167772161}:Finset ℕ))))
  have eq := exceptional h prime167772161 d167772161 (by decide) u167772161
  exact (by decide : 167772161%9≠5) (eq.symm ▸ h.qclass)

/- The second member of the repeated odd support is constrained by the 2-adic
order of the exponent of 17. -/
theorem rank_two {n q : ℕ} {S : Finset ℕ} (h : Data n S q) (card : S.card=2) :
    let s := padicValNat 2 (n.factorization 17)
    ∃z : ℕ, z.Prime ∧ z≠17 ∧ S={17,z} ∧
      s∉({3,4,5,6,7,8,11,13}:Finset ℕ) ∧
      (s=1 → z=29 ∧ q=5) ∧
      (s=2 → z∈({5,19,79,157,41761}:Finset ℕ)) ∧
      (s=12 → z=4169729) ∧ (s=17 → z=330301441) ∧ (s=24 → z=167772161) := by
  dsimp only
  have pair : ∃z : ℕ, z≠17 ∧ S={17,z} := by
    obtain ⟨u,v,ne,e⟩ := card_eq_two.mp card
    have m := h.seventeen
    rw [e] at m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact ⟨v,ne.symm,e⟩
    · exact ⟨u,ne,e.trans (pair_comm _ _)⟩
  obtain ⟨z,ne,pair⟩ := pair
  have mz : z∈S := pair ▸ (mem_insert_of_mem (mem_singleton_self z))
  refine ⟨z,((h.kernel z).mp mz).1,ne,pair,?_,?_,phase2 h pair,?_,?_,?_⟩
  · intro banned
    simp only [mem_insert,mem_singleton] at banned
    rcases banned with v|v|v|v|v|v|v|v
    · exact phase3 h pair v
    · exact phase4 h pair v
    · exact phase5 h pair v
    · exact phase6 h pair v
    · exact phase7 h pair v
    · exact phase8 h pair v
    · exact phase11 h pair v
    · exact phase13 h pair v
  · intro v
    have z29 := mem_singleton.mp (phase1 h pair v)
    have d := root h v prime5 (by decide) cert1_5
    have e := simple h pair prime5 (by decide) d (by decide) (by omega)
    exact ⟨z29,(exceptional h prime5 d (by decide) e).symm⟩
  · exact fun v => mem_singleton.mp (phase12 h pair v)
  · exact fun v => mem_singleton.mp (phase17 h pair v)
  · exact fun v => mem_singleton.mp (phase24 h pair v)

/- Specialization to the repeated-prime and exceptional-prime assumptions
of the registered 4 modulo 8 branch. -/
theorem physical_rank_two {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (card : S.card=2) (mem : 17∈S)
    {q : ℕ} (qclass : q%9=5)
    (uniq : ∀x∈n.primeFactors,x%3=2 → n.factorization x%2=1 → x=q) :
    let s := padicValNat 2 (n.factorization 17)
    ∃z : ℕ, z.Prime ∧ z≠17 ∧ S={17,z} ∧
      s∉({3,4,5,6,7,8,11,13}:Finset ℕ) ∧
      (s=1 → z=29 ∧ q=5) ∧
      (s=2 → z∈({5,19,79,157,41761}:Finset ℕ)) ∧
      (s=12 → z=4169729) ∧ (s=17 → z=330301441) ∧ (s=24 → z=167772161) :=
  rank_two ⟨h,hs,mem,qclass,uniq⟩ card


end OMA.SeventeenSource

namespace OMA.SeventeenSource

theorem phase_members {n q : ℕ} {S : Finset ℕ} (h : Data n S q) :
    ∀u∈([(1,29),(4,1801601),(7,3329),(11,52556480513),(12,4169729),(13,65537),(24,167772161)]:List (ℕ×ℕ)),
      padicValNat 2 (n.factorization 17)=u.1 → u.2∈S := by
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro phase
    change padicValNat 2 (n.factorization 17)=1 at phase
    change 29∈S
    exact mod9_repeated h prime29 (by decide) (root (s:=1) h phase prime29 (by decide) cert1_29) (by decide)
  · intro phase
    change padicValNat 2 (n.factorization 17)=4 at phase
    change 1801601∈S
    exact mod9_repeated h prime1801601 (by decide) (root (s:=4) h phase prime1801601 (by decide) cert4_1801601) (by decide)
  · intro phase
    change padicValNat 2 (n.factorization 17)=7 at phase
    change 3329∈S
    exact mod9_repeated h prime3329 (by decide) (root (s:=7) h phase prime3329 (by decide) cert7_3329) (by decide)
  · intro phase
    change padicValNat 2 (n.factorization 17)=11 at phase
    change 52556480513∈S
    exact mod9_repeated h prime52556480513 (by decide) (root (s:=11) h phase prime52556480513 (by decide) cert11_52556480513) (by decide)
  · intro phase
    change padicValNat 2 (n.factorization 17)=12 at phase
    change 4169729∈S
    exact mod9_repeated h prime4169729 (by decide) (root (s:=12) h phase prime4169729 (by decide) cert12_4169729) (by decide)
  · intro phase
    change padicValNat 2 (n.factorization 17)=13 at phase
    change 65537∈S
    exact mod9_repeated h prime65537 (by decide) (root (s:=13) h phase prime65537 (by decide) cert13_65537) (by decide)
  · intro phase
    change padicValNat 2 (n.factorization 17)=24 at phase
    change 167772161∈S
    exact mod9_repeated h prime167772161 (by decide) (root (s:=24) h phase prime167772161 (by decide) cert24_167772161) (by decide)

end OMA.SeventeenSource



/- Fresh prime divisors of the binary source at every new factor 17 of its index. -/

namespace OMA.Fresh0510.Binary

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_prime_mod3 exists_quot_mod)

theorem bin_lift {a d : ℕ} (ha : a % 8 = 4) (hd : d ∣ a) (ho : Odd d) :
    2^(4*d)+1 ∣ 2^a+1 := by
  have ea : a=4*(a/4) := by omega
  have ot : Odd (a/4) := Nat.odd_iff.mpr (by omega)
  have cp : Nat.Coprime d 4 := (Nat.coprime_two_left.mpr ho).symm.pow_right 2
  obtain ⟨k,hk⟩ := cp.dvd_of_dvd_mul_left (show d∣4*(a/4) by rwa [← ea])
  have ok : Odd k := (Nat.odd_mul.mp (hk ▸ ot)).2
  have ex : a=(4*d)*k := by rw [mul_assoc, ←hk, ←ea]
  rw [ex, pow_mul 2 (4*d) k]
  simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow (2^(4*d)) 1

private def power (k : ℕ) : ℕ := 2^(4*17^k)
private def layer (k : ℕ) : ℕ := power k + 1

private theorem power_succ (k : ℕ) : power (k+1) = (power k)^17 := by
  unfold power
  rw [pow_succ, ← Nat.mul_assoc, pow_mul]

private theorem layer_more (k : ℕ) : layer k ∣ layer (k+1) := by
  change power k + 1 ∣ power (k+1) + 1
  rw [power_succ]
  simpa only [one_pow] using (show Odd 17 by decide).nat_add_dvd_pow_add_pow (power k) 1

private theorem layer_mono {i j : ℕ} (ij : i≤j) : layer i ∣ layer j := by
  induction j,ij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih => exact ih.trans (layer_more j)

private theorem layer_mod (k : ℕ) : layer k % 3 = 2 := by
  have hp : power k % 3=1 := by
    unfold power
    rw [pow_mul, Nat.pow_mod, show 2^4%3=1 by decide,one_pow]
    decide
  unfold layer
  omega

private theorem new_prime (k : ℕ) :
    ∃ p, p.Prime ∧ p%3=2 ∧ p∣layer (k+1) ∧ ¬p∣layer k := by
  obtain ⟨Q,hQ,hmod⟩ := exists_quot_mod (z:=power k) (e:=17) (by decide)
  change Nat.ModEq (layer k) Q 17 at hmod
  have mulQ : layer (k+1)=layer k*Q := by
    simpa only [layer,power_succ, Nat.add_comm 1] using hQ
  have base : 17∣layer k := (show 17∣layer 0 by decide +kernel).trans (layer_mono (Nat.zero_le k))
  have divQ : 17∣Q := ((hmod.of_dvd base).dvd_iff (dvd_refl _)).mpr (dvd_refl 17)
  have notsq : ¬ 17^2∣Q := by
    cases k with
    | zero =>
      have hv : Q=(16^17+1)/17 := by
        change 16^17+1=17*Q at mulQ
        omega
      rw [hv]
      decide +kernel
    | succ j =>
      have square : 17^2∣layer (j+1) :=
        (show 17^2∣layer 1 by decide +kernel).trans (layer_mono (by omega))
      exact fun hd => (by decide : ¬17^2∣17) (((hmod.of_dvd square).dvd_iff (dvd_refl _)).mp hd)
  obtain ⟨B,eqB⟩ := divQ
  have modQ : Q%3=1 := by
    have hn := layer_mod (k+1)
    rw [mulQ,Nat.mul_mod,layer_mod] at hn
    omega
  have modB : B%3=2 := by
    rw [eqB,Nat.mul_mod] at modQ
    omega
  obtain ⟨p,pp,pB,pm⟩ := exists_prime_mod3 B modB
  have pQ : p∣Q := eqB ▸ dvd_mul_of_dvd_right pB 17
  refine ⟨p,pp,pm,mulQ ▸ dvd_mul_of_dvd_right pQ _,?_⟩
  intro old
  have d17 : p∣17 := ((hmod.of_dvd old).dvd_iff (dvd_refl _)).mp pQ
  have peq := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 17)).mp d17
  subst p
  exact notsq (by rw [eqB,pow_two]; exact Nat.mul_dvd_mul_left _ pB)

private def colored (k : ℕ) := (layer k).primeFactors.filter fun p => p%3=2

private theorem colored_count (k : ℕ) : k+1≤(colored k).card := by
  induction k with
  | zero =>
    have m : 17∈colored 0 := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨by decide,by decide +kernel,by decide +kernel⟩,by decide⟩
    exact Finset.card_pos.mpr ⟨17,m⟩
  | succ k ih =>
    obtain ⟨p,pp,pm,pn,po⟩ := new_prime k
    have hn : layer (k+1)≠0 := Nat.succ_ne_zero _
    have inner : colored k ⊆ colored (k+1) := by
      intro z hz
      obtain ⟨zm,z3⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors zm,(Nat.dvd_of_mem_primeFactors zm).trans (layer_more k),hn⟩,z3⟩
    have pmem : p∈colored (k+1) := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,pn,hn⟩,pm⟩
    have pold : p∉colored k := fun hm => po (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hm).1)
    have sz := Finset.card_le_card (Finset.insert_subset pmem inner)
    rw [Finset.card_insert_of_notMem pold] at sz
    omega

/- Every factor 17 in the binary index requires a further, previously absent prime
congruent to 2 modulo 3. The source can use only the distinguished prime and the repeated support. -/
theorem power17_bound {a k q : ℕ} {S : Finset ℕ} (ha : a%8=4)
    (cover : ∀ c, c.Prime → c%3=2 → c∣2^a+1 → c=q ∨ c∈S)
    (hk : 17^k∣a) : k≤S.card := by
  have grow := colored_count k
  have sub : colored k⊆insert q S := by
    intro c hc
    obtain ⟨cm,c3⟩ := Finset.mem_filter.mp hc
    have cseed := (Nat.dvd_of_mem_primeFactors cm).trans (bin_lift ha hk ((by decide : Odd 17).pow))
    simpa only [Finset.mem_insert] using cover c (Nat.prime_of_mem_primeFactors cm) c3 cseed
  exact Nat.le_of_succ_le_succ ((grow.trans (Finset.card_le_card sub)).trans (Finset.card_insert_le q S))

end OMA.Fresh0510.Binary


/- Certificates for ordinary and repeated suppliers in the two-prime branch. -/

namespace OMA.Fresh0510.Binary

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq cop2 dvd_two_mul_of_src two_src le_fact_of_sq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1 (mem_S_of)

/- All fields are literal input facts of the two-element branch. -/
structure TwoData (n a q r : ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  exp2 : a=padicValNat 2 n
  residue : a%8=4
  repeated : ∀ p, p∈({17,r} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n
  exp3 : n.factorization 3=1
  qmod : q%9=5
  unique : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q
  qindex : q∣2^a+1 → ¬q∣a

def Signal (n s c : ℕ) : Prop := s∈n.primeFactors ∧ c∣1+s^n.factorization s

namespace TwoData

variable {n a q r : ℕ} (X : TwoData n a q r)
include X

theorem seed {d c : ℕ} (hd : d∣a) (od : Odd d) (cp : c∣2^(4*d)+1) :
    Signal n 2 c := by
  refine ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect X.perfect,X.perfect.2.ne'⟩,?_⟩
  rw [fact2_eq,←X.exp2,add_comm 1]
  exact cp.trans (bin_lift X.residue hd od)

theorem actual {s p : ℕ} (sig : Signal n s p) (hp : p.Prime) (p2 : p≠2) : p∣n :=
  (cop2 hp p2).dvd_of_dvd_mul_left (dvd_two_mul_of_src X.perfect sig.1 sig.2)

omit X in
theorem out {p : ℕ} (p17 : p≠17) (pr : p≠r) : p∉({17,r} : Finset ℕ) := by
  simp [p17,pr]

theorem step {s p c : ℕ} (sig : Signal n s p) (hp : p.Prime) (p2 : p≠2)
    (p17 : p≠17) (pr : p≠r) (d : c∣1+p) : Signal n p c := by
  have pn := X.actual sig hp p2
  have e1 : n.factorization p=1 := by
    have pos := hp.factorization_pos_of_dvd X.perfect.2.ne' pn
    by_contra bad
    exact out p17 pr ((X.repeated p).mpr ⟨hp,p2,
      (hp.pow_dvd_iff_le_factorization X.perfect.2.ne').mpr (by omega)⟩)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hp,pn,X.perfect.2.ne'⟩,by simpa only [e1,pow_one]⟩

private theorem prohibit_sq {p : ℕ} (hp : p.Prime) (p2 : p≠2) (p17 : p≠17) (pr : p≠r)
    (div : p*p∣2*n) : False :=
  out p17 pr ((X.repeated p).mpr ⟨hp,p2,(hp.pow_dvd_iff_le_factorization X.perfect.2.ne').mpr
    (le_fact_of_sq X.perfect.2.ne' hp p2 div)⟩)

theorem square_hit {p s : ℕ} (sig : Signal n s (p*p)) (hp : p.Prime) (p2 : p≠2)
    (p17 : p≠17) (pr : p≠r) : False :=
  X.prohibit_sq hp p2 p17 pr (dvd_two_mul_of_src X.perfect sig.1 sig.2)

theorem double_hit {p s t : ℕ} (u : Signal n s p) (v : Signal n t p) (st : s≠t)
    (hp : p.Prime) (p2 : p≠2) (p17 : p≠17) (pr : p≠r) : False :=
  X.prohibit_sq hp p2 p17 pr (two_src X.perfect u.1 v.1 st u.2 v.2)

theorem colored_q {s p : ℕ} (sig : Signal n s p) (hp : p.Prime) (p2 : p≠2)
    (p17 : p≠17) (pr : p≠r) (h3 : p%3=2) : p=q := by
  by_contra bad
  exact out p17 pr (mem_S_of X.perfect X.repeated X.unique hp p2 h3 bad (X.actual sig hp p2))

theorem never_three : (3:ℕ)≠r := by
  intro eqr
  have hm : (3:ℕ)∈({17,r}:Finset ℕ) := by simp [←eqr]
  have dvd := (X.repeated 3).mp hm
  have e := (Nat.prime_three.pow_dvd_iff_le_factorization X.perfect.2.ne').mp dvd.2.2
  have := X.exp3
  omega

theorem seed_index_hit {c d : ℕ} (cd : c∣2^(4*d)+1) (hd : d∣a) (od : Odd d)
     (cq : c=q) (di : c∣d) : False := by
  subst c
  exact X.qindex (cd.trans (bin_lift X.residue hd od)) (di.trans hd)

end TwoData

theorem two_support {S : Finset ℕ} (hs : S.card=2) (h17 : 17∈S) :
    ∃ r, r≠17 ∧ S={17,r} := by
  obtain ⟨x,y,hxy,eq⟩ := Finset.card_eq_two.mp hs
  subst S
  simp only [Finset.mem_insert,Finset.mem_singleton] at h17
  rcases h17 with hx|hy
  · subst x
    exact ⟨y,Ne.symm hxy,rfl⟩
  · subst y
    exact ⟨x,hxy,Finset.pair_comm _ _⟩

end OMA.Fresh0510.Binary


/- Lucas certificates for the primes appearing in the binary traces. -/

namespace OMA.Fresh0510.Binary.Certs


namespace Pratt
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h






set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem certify (n g bits : ℕ) (fs : List ℕ) (hn : 1<n)
    (power : n-1 < 2^bits) (decomp : fs.prod = n-1)
    (primes : ∀ p ∈ fs, Nat.Prime p)
    (check : modPow n g bits (n-1) = 1 ∧
      fs.all (fun p => !(modPow n g bits ((n-1)/p) == 1)) = true) : n.Prime := by
  have translate (e : ℕ) (he : e < 2^bits) :
      (g : ZMod n)^e = 1 ↔ modPow n g bits e = 1 := by
    rw [modPow_correct _ _ _ _ (by omega) he]
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hn] using
      (ZMod.natCast_eq_natCast_iff' (g^e) 1 n)
  apply lucas_primality n (g : ZMod n) ((translate (n-1) power).mpr check.1)
  intro p hp hd
  rw [←decomp] at hd
  obtain ⟨q,hq,d⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp d
  subst q
  have test := List.all_eq_true.mp check.2 p hq
  have notone : modPow n g bits ((n-1)/p) ≠ 1 := by simpa using test
  exact fun h => notone ((translate _ (lt_of_le_of_lt (Nat.div_le_self _ _) power)).mp h)



end Pratt

theorem pr2 : Nat.Prime 2 := by norm_num

theorem pr3 : Nat.Prime 3 := by norm_num

theorem pr5 : Nat.Prime 5 := by norm_num

theorem pr7 : Nat.Prime 7 := by norm_num

theorem pr11 : Nat.Prime 11 := by norm_num

theorem pr13 : Nat.Prime 13 := by norm_num

theorem pr17 : Nat.Prime 17 := by norm_num

theorem pr19 : Nat.Prime 19 := by norm_num

theorem pr23 : Nat.Prime 23 := by norm_num

theorem pr29 : Nat.Prime 29 := by norm_num

theorem pr31 : Nat.Prime 31 := by norm_num

theorem pr37 : Nat.Prime 37 := by norm_num

theorem pr41 : Nat.Prime 41 := by norm_num

theorem pr43 : Nat.Prime 43 := by norm_num

theorem pr47 : Nat.Prime 47 := by norm_num

theorem pr53 : Nat.Prime 53 := by norm_num

theorem pr59 : Nat.Prime 59 := by norm_num

theorem pr67 : Nat.Prime 67 := by norm_num

theorem pr71 : Nat.Prime 71 := by norm_num

theorem pr73 : Nat.Prime 73 := by norm_num

theorem pr79 : Nat.Prime 79 := by norm_num

theorem pr83 : Nat.Prime 83 := by norm_num

theorem pr89 : Nat.Prime 89 := by norm_num

theorem pr97 : Nat.Prime 97 := by norm_num

theorem pr101 : Nat.Prime 101 := by norm_num

theorem pr103 : Nat.Prime 103 := by norm_num

theorem pr109 : Nat.Prime 109 := by norm_num

theorem pr113 : Nat.Prime 113 := by norm_num

theorem pr127 : Nat.Prime 127 := by norm_num

theorem pr137 : Nat.Prime 137 := by norm_num

theorem pr139 : Nat.Prime 139 := by norm_num

theorem pr149 : Nat.Prime 149 := by norm_num

theorem pr151 : Nat.Prime 151 := by norm_num

theorem pr157 : Nat.Prime 157 := by norm_num

theorem pr163 : Nat.Prime 163 := by norm_num

theorem pr173 : Nat.Prime 173 := by norm_num

theorem pr179 : Nat.Prime 179 := by norm_num

theorem pr181 : Nat.Prime 181 := by norm_num

theorem pr197 : Nat.Prime 197 := by norm_num

theorem pr223 : Nat.Prime 223 := by norm_num

theorem pr227 : Nat.Prime 227 := by norm_num

theorem pr233 : Nat.Prime 233 := by norm_num

theorem pr241 : Nat.Prime 241 := by norm_num

theorem pr251 : Nat.Prime 251 := by norm_num

theorem pr257 : Nat.Prime 257 := by norm_num

theorem pr269 : Nat.Prime 269 := by norm_num

theorem pr271 : Nat.Prime 271 := by norm_num

theorem pr277 : Nat.Prime 277 := by norm_num

theorem pr293 : Nat.Prime 293 := by norm_num

theorem pr307 : Nat.Prime 307 := by norm_num

theorem pr337 : Nat.Prime 337 := by norm_num

theorem pr347 : Nat.Prime 347 := by norm_num

theorem pr349 : Nat.Prime 349 := by norm_num

theorem pr353 : Nat.Prime 353 := by norm_num

theorem pr379 : Nat.Prime 379 := by norm_num

theorem pr397 : Nat.Prime 397 := by norm_num

theorem pr449 : Nat.Prime 449 := by norm_num

theorem pr631 : Nat.Prime 631 := by norm_num

theorem pr641 : Nat.Prime 641 := by norm_num

theorem pr673 : Nat.Prime 673 := by norm_num

theorem pr677 : Nat.Prime 677 := by norm_num

theorem pr683 : Nat.Prime 683 := by norm_num

theorem pr691 : Nat.Prime 691 := by norm_num

theorem pr787 : Nat.Prime 787 := by norm_num

theorem pr827 : Nat.Prime 827 := by norm_num

theorem pr919 : Nat.Prime 919 := by norm_num

theorem pr967 : Nat.Prime 967 := by norm_num

theorem pr977 : Nat.Prime 977 := by norm_num

theorem pr1217 : Nat.Prime 1217 := by norm_num

theorem pr1237 : Nat.Prime 1237 := by norm_num

theorem pr1301 : Nat.Prime 1301 := by norm_num

theorem pr1361 : Nat.Prime 1361 := by norm_num

theorem pr1451 : Nat.Prime 1451 := by norm_num

theorem pr1523 : Nat.Prime 1523 := by norm_num

theorem pr1889 : Nat.Prime 1889 := by norm_num

theorem pr1913 : Nat.Prime 1913 := by norm_num

theorem pr2113 : Nat.Prime 2113 := by norm_num

theorem pr2203 : Nat.Prime 2203 := by norm_num

theorem pr2213 : Nat.Prime 2213 := by norm_num

theorem pr2273 : Nat.Prime 2273 := by norm_num

theorem pr2609 : Nat.Prime 2609 := by norm_num

theorem pr2767 : Nat.Prime 2767 := by norm_num

theorem pr2897 : Nat.Prime 2897 := by norm_num

theorem pr3181 : Nat.Prime 3181 := by norm_num

theorem pr3529 : Nat.Prime 3529 := by norm_num

theorem pr3769 : Nat.Prime 3769 := by norm_num

theorem pr3917 : Nat.Prime 3917 := by norm_num

theorem pr4229 : Nat.Prime 4229 := by norm_num

theorem pr4241 : Nat.Prime 4241 := by norm_num

theorem pr4337 : Nat.Prime 4337 := by norm_num

theorem pr5689 : Nat.Prime 5689 := by norm_num

theorem pr5801 : Nat.Prime 5801 := by norm_num

theorem pr6361 : Nat.Prime 6361 := by norm_num

theorem pr6673 : Nat.Prime 6673 := by norm_num

theorem pr6911 : Nat.Prime 6911 := by norm_num

theorem pr7057 : Nat.Prime 7057 := by norm_num

theorem pr7537 : Nat.Prime 7537 := by norm_num

theorem pr8707 : Nat.Prime 8707 := by norm_num

theorem pr9041 : Nat.Prime 9041 := by norm_num

theorem pr9377 : Nat.Prime 9377 := by norm_num

theorem pr10429 : Nat.Prime 10429 := by norm_num

theorem pr10433 : Nat.Prime 10433 := by norm_num

theorem pr11329 : Nat.Prime 11329 := by norm_num

theorem pr11953 : Nat.Prime 11953 := by norm_num

theorem pr12721 : Nat.Prime 12721 := by norm_num

theorem pr13009 : Nat.Prime 13009 := by norm_num

theorem pr13121 : Nat.Prime 13121 := by norm_num

theorem pr13297 : Nat.Prime 13297 := by norm_num

theorem pr16937 : Nat.Prime 16937 := by norm_num

theorem pr30841 : Nat.Prime 30841 := by norm_num

theorem pr38737 : Nat.Prime 38737 := by norm_num

theorem pr39371 : Nat.Prime 39371 := by norm_num

theorem pr49481 : Nat.Prime 49481 := by norm_num

theorem pr52561 : Nat.Prime 52561 := by norm_num

theorem pr59393 : Nat.Prime 59393 := by norm_num

theorem pr61681 : Nat.Prime 61681 := by norm_num

theorem pr72497 : Nat.Prime 72497 := by norm_num

theorem pr74561 : Nat.Prime 74561 := by norm_num

theorem pr75041 : Nat.Prime 75041 := by norm_num

theorem pr83431 : Nat.Prime 83431 := by norm_num

theorem pr83537 : Nat.Prime 83537 := by norm_num

theorem pr94513 : Nat.Prime 94513 := by norm_num

theorem pr133801 : Nat.Prime 133801 := by norm_num

theorem pr136753 : Nat.Prime 136753 := by norm_num

theorem pr148961 : Nat.Prime 148961 := by norm_num

theorem pr152041 : Nat.Prime 152041 := by norm_num

theorem pr164089 : Nat.Prime 164089 := by norm_num

theorem pr166861 : Nat.Prime 166861 := by norm_num

theorem pr238939 : Nat.Prime 238939 := by norm_num

theorem pr252169 : Nat.Prime 252169 := by norm_num

theorem pr267601 : Nat.Prime 267601 := by norm_num

theorem pr273617 : Nat.Prime 273617 := by norm_num

theorem pr290657 : Nat.Prime 290657 := by norm_num

theorem pr304081 : Nat.Prime 304081 := by norm_num

theorem pr328177 : Nat.Prime 328177 := by norm_num

theorem pr333721 : Nat.Prime 333721 := by norm_num

theorem pr340801 : Nat.Prime 340801 := by norm_num

theorem pr354689 : Nat.Prime 354689 := by norm_num

theorem pr423991 : Nat.Prime 423991 := by norm_num

theorem pr454849 : Nat.Prime 454849 := by norm_num

theorem pr504337 : Nat.Prime 504337 := by norm_num

theorem pr557281 : Nat.Prime 557281 := by norm_num

theorem pr580231 : Nat.Prime 580231 := by norm_num

theorem pr598193 : Nat.Prime 598193 := by norm_num

theorem pr667441 : Nat.Prime 667441 := by norm_num

theorem pr854257 : Nat.Prime 854257 := by norm_num

theorem pr858001 : Nat.Prime 858001 := by norm_num

theorem pr994769 : Nat.Prime 994769 := by norm_num

theorem pr1205951 : Nat.Prime 1205951 := by norm_num

theorem pr1433633 : Nat.Prime 1433633 := by norm_num

theorem pr3161749 : Nat.Prime 3161749 := by norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem pr15790321 : Nat.Prime 15790321 := by
  apply Pratt.certify 15790321 19 24 [2,2,2,2,3,3,5,7,13,241] (by decide) (by decide +kernel) (by decide +kernel)
  · intro c hc
    have cover : ∀c∈([2,2,2,2,3,3,5,7,13,241]:List ℕ), c=2 ∨ c=3 ∨ c=5 ∨ c=7 ∨ c=13 ∨ c=241 := by decide +kernel
    rcases cover c hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr7
    · exact pr13
    · exact pr241
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem pr25507121 : Nat.Prime 25507121 := by
  apply Pratt.certify 25507121 3 25 [2,2,2,2,5,19,97,173] (by decide) (by decide +kernel) (by decide +kernel)
  · intro c hc
    have cover : ∀c∈([2,2,2,2,5,19,97,173]:List ℕ), c=2 ∨ c=5 ∨ c=19 ∨ c=97 ∨ c=173 := by decide +kernel
    rcases cover c hc with rfl | rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr5
    · exact pr19
    · exact pr97
    · exact pr173
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem pr308761441 : Nat.Prime 308761441 := by
  apply Pratt.certify 308761441 17 29 [2,2,2,2,2,3,5,13,49481] (by decide) (by decide +kernel) (by decide +kernel)
  · intro c hc
    have cover : ∀c∈([2,2,2,2,2,3,5,13,49481]:List ℕ), c=2 ∨ c=3 ∨ c=5 ∨ c=13 ∨ c=49481 := by decide +kernel
    rcases cover c hc with rfl | rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr13
    · exact pr49481
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem pr2931542417 : Nat.Prime 2931542417 := by
  apply Pratt.certify 2931542417 3 32 [2,2,2,2,11,1913,8707] (by decide) (by decide +kernel) (by decide +kernel)
  · intro c hc
    have cover : ∀c∈([2,2,2,2,11,1913,8707]:List ℕ), c=2 ∨ c=11 ∨ c=1913 ∨ c=8707 := by decide +kernel
    rcases cover c hc with rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr11
    · exact pr1913
    · exact pr8707
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem pr2879347902817 : Nat.Prime 2879347902817 := by
  apply Pratt.certify 2879347902817 15 42 [2,2,2,2,2,3,7,11,17,19,1205951] (by decide) (by decide +kernel) (by decide +kernel)
  · intro c hc
    have cover : ∀c∈([2,2,2,2,2,3,7,11,17,19,1205951]:List ℕ), c=2 ∨ c=3 ∨ c=7 ∨ c=11 ∨ c=17 ∨ c=19 ∨ c=1205951 := by decide +kernel
    rcases cover c hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr11
    · exact pr17
    · exact pr19
    · exact pr1205951
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem pr218844570055711 : Nat.Prime 218844570055711 := by
  apply Pratt.certify 218844570055711 12 48 [2,3,5,19,23,39371,423991] (by decide) (by decide +kernel) (by decide +kernel)
  · intro c hc
    have cover : ∀c∈([2,3,5,19,23,39371,423991]:List ℕ), c=2 ∨ c=3 ∨ c=5 ∨ c=19 ∨ c=23 ∨ c=39371 ∨ c=423991 := by decide +kernel
    rcases cover c hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr19
    · exact pr23
    · exact pr39371
    · exact pr423991
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem pr291280009243618888211558641 : Nat.Prime 291280009243618888211558641 := by
  apply Pratt.certify 291280009243618888211558641 17 88 [2,2,2,2,3,5,23,89,353,397,683,2113,2931542417] (by decide) (by decide +kernel) (by decide +kernel)
  · intro c hc
    have cover : ∀c∈([2,2,2,2,3,5,23,89,353,397,683,2113,2931542417]:List ℕ), c=2 ∨ c=3 ∨ c=5 ∨ c=23 ∨ c=89 ∨ c=353 ∨ c=397 ∨ c=683 ∨ c=2113 ∨ c=2931542417 := by decide +kernel
    rcases cover c hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr23
    · exact pr89
    · exact pr353
    · exact pr397
    · exact pr683
    · exact pr2113
    · exact pr2931542417
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem pr82280195167144119832390568177 : Nat.Prime 82280195167144119832390568177 := by
  apply Pratt.certify 82280195167144119832390568177 3 97 [2,2,2,2,13,17,29,71,89,580231,218844570055711] (by decide) (by decide +kernel) (by decide +kernel)
  · intro c hc
    have cover : ∀c∈([2,2,2,2,13,17,29,71,89,580231,218844570055711]:List ℕ), c=2 ∨ c=13 ∨ c=17 ∨ c=29 ∨ c=71 ∨ c=89 ∨ c=580231 ∨ c=218844570055711 := by decide +kernel
    rcases cover c hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr13
    · exact pr17
    · exact pr29
    · exact pr71
    · exact pr89
    · exact pr580231
    · exact pr218844570055711
  · decide +kernel

end OMA.Fresh0510.Binary.Certs


/- Checkable prime-supplier traces at the odd divisors of the binary exponent. -/

namespace OMA.Fresh0510.Binary

open Certs


variable {n a q r : ℕ} (X : TwoData n a q r)
include X

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index3 (hd : 3∣a) : r∈([11,241] : List ℕ) := by
  by_cases h11 : (11:ℕ)=r
  · subst r
    decide +kernel
  by_cases h241 : (241:ℕ)=r
  · subst r
    decide +kernel
  have sig1 : Signal n 2 241 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 241 121 := X.step sig1 pr241 (by decide) (by decide) h241 (by decide +kernel)
  exact False.elim (X.square_hit (p:=11) sig2 pr11 (by decide) (by decide) h11)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index5 (hd : 5∣a) : r∈([29,2203,30841,61681] : List ℕ) := by
  by_cases h29 : (29:ℕ)=r
  · subst r
    decide +kernel
  by_cases h2203 : (2203:ℕ)=r
  · subst r
    decide +kernel
  by_cases h30841 : (30841:ℕ)=r
  · subst r
    decide +kernel
  by_cases h61681 : (61681:ℕ)=r
  · subst r
    decide +kernel
  have sig1 : Signal n 2 61681 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 61681 30841 := X.step sig1 pr61681 (by decide) (by decide) h61681 (by decide +kernel)
  have sig3 : Signal n 30841 2203 := X.step sig2 pr30841 (by decide) (by decide) h30841 (by decide +kernel)
  have sig4 : Signal n 2203 29 := X.step sig3 pr2203 (by decide) (by decide) h2203 (by decide +kernel)
  have eq1 := X.colored_q sig4 pr29 (by decide) (by decide) h29 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (29:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index7 (hd : 7∣a) : r∈([15790321] : List ℕ) := by
  by_cases h11 : (11:ℕ)=r
  · subst r
    have sig1 : Signal n 2 15790321 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 15790321 1361 := X.step sig1 pr15790321 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig2 pr1361 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (1361:ℕ)%9≠5) hm)
  by_cases h967 : (967:ℕ)=r
  · subst r
    have sig1 : Signal n 2 15790321 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 15790321 1361 := X.step sig1 pr15790321 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig2 pr1361 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (1361:ℕ)%9≠5) hm)
  by_cases h5801 : (5801:ℕ)=r
  · subst r
    have sig1 : Signal n 2 15790321 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 15790321 1361 := X.step sig1 pr15790321 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig2 pr1361 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (1361:ℕ)%9≠5) hm)
  by_cases h15790321 : (15790321:ℕ)=r
  · subst r
    decide +kernel
  have sig1 : Signal n 2 15790321 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 15790321 5801 := X.step sig1 pr15790321 (by decide) (by decide) h15790321 (by decide +kernel)
  have sig3 : Signal n 5801 967 := X.step sig2 pr5801 (by decide) (by decide) h5801 (by decide +kernel)
  have sig4 : Signal n 967 121 := X.step sig3 pr967 (by decide) (by decide) h967 (by decide +kernel)
  exact False.elim (X.square_hit (p:=11) sig4 pr11 (by decide) (by decide) h11)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index9 (hd : 9∣a) : False := by
  by_cases h11 : (11:ℕ)=r
  · subst r
    have sig1 : Signal n 2 38737 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 38737 2767 := X.step sig1 pr38737 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig3 : Signal n 2767 173 := X.step sig2 pr2767 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig3 pr173 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (173:ℕ)%9≠5) hm)
  by_cases h241 : (241:ℕ)=r
  · subst r
    have sig1 : Signal n 2 38737 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 38737 2767 := X.step sig1 pr38737 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig3 : Signal n 2767 173 := X.step sig2 pr2767 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig3 pr173 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (173:ℕ)%9≠5) hm)
  have sig1 : Signal n 2 241 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 241 121 := X.step sig1 pr241 (by decide) (by decide) h241 (by decide +kernel)
  exact False.elim (X.square_hit (p:=11) sig2 pr11 (by decide) (by decide) h11)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index11 (hd : 11∣a) : False := by
  by_cases h353 : (353:ℕ)=r
  · subst r
    have sig1 : Signal n 2 2931542417 := X.seed hd (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig1 pr2931542417 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (2931542417:ℕ)%9≠5) hm)
  have sig1 : Signal n 2 353 := X.seed hd (by decide) (by decide +kernel)
  have eq1 := X.colored_q sig1 pr353 (by decide) (by decide) h353 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (353:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index13 (hd : 13∣a) : False := by
  by_cases h3917 : (3917:ℕ)=r
  · subst r
    have sig1 : Signal n 2 308761441 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 308761441 11 := X.step sig1 pr308761441 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig2 pr11 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (11:ℕ)%9≠5) hm)
  by_cases h308761441 : (308761441:ℕ)=r
  · subst r
    have sig1 : Signal n 2 858001 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 858001 337 := X.step sig1 pr858001 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig3 : Signal n 337 169 := X.step sig2 pr337 (by decide) (by decide) (by decide) (by decide +kernel)
    exact False.elim (X.square_hit (p:=13) sig3 pr13 (by decide) (by decide) (by decide))
  have sig1 : Signal n 2 308761441 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 308761441 3917 := X.step sig1 pr308761441 (by decide) (by decide) h308761441 (by decide +kernel)
  have eq1 := X.colored_q sig2 pr3917 (by decide) (by decide) h3917 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (3917:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index17 (hd : 17∣a) : False := by
  by_cases h354689 : (354689:ℕ)=r
  · subst r
    have sig1 : Signal n 2 2879347902817 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 2879347902817 3161749 := X.step sig1 pr2879347902817 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig3 : Signal n 3161749 25 := X.step sig2 pr3161749 (by decide) (by decide) (by decide) (by decide +kernel)
    exact False.elim (X.square_hit (p:=5) sig3 pr5 (by decide) (by decide) (by decide))
  have sig1 : Signal n 2 354689 := X.seed hd (by decide) (by decide +kernel)
  have eq1 := X.colored_q sig1 pr354689 (by decide) (by decide) h354689 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (354689:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index19 (hd : 19∣a) : False := by
  by_cases h1217 : (1217:ℕ)=r
  · subst r
    have sig1 : Signal n 2 148961 := X.seed hd (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig1 pr148961 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (148961:ℕ)%9≠5) hm)
  have sig1 : Signal n 2 1217 := X.seed hd (by decide) (by decide +kernel)
  have eq1 := X.colored_q sig1 pr1217 (by decide) (by decide) h1217 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (1217:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index23 (hd : 23∣a) : r∈([11,291280009243618888211558641] : List ℕ) := by
  by_cases h11 : (11:ℕ)=r
  · subst r
    decide +kernel
  by_cases h291280009243618888211558641 : (291280009243618888211558641:ℕ)=r
  · subst r
    decide +kernel
  have sig1 : Signal n 2 291280009243618888211558641 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 291280009243618888211558641 11 := X.step sig1 pr291280009243618888211558641 (by decide) (by decide) h291280009243618888211558641 (by decide +kernel)
  have eq1 := X.colored_q sig2 pr11 (by decide) (by decide) h11 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (11:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index25 (hd : 25∣a) : False := by
  by_cases h2213 : (2213:ℕ)=r
  · subst r
    have sig1 : Signal n 2 340801 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 340801 11 := X.step sig1 pr340801 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig2 pr11 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (11:ℕ)%9≠5) hm)
  by_cases h340801 : (340801:ℕ)=r
  · subst r
    have sig1 : Signal n 2 61681 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 61681 30841 := X.step sig1 pr61681 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig3 : Signal n 30841 2203 := X.step sig2 pr30841 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig4 : Signal n 2203 29 := X.step sig3 pr2203 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig4 pr29 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (29:ℕ)%9≠5) hm)
  have sig1 : Signal n 2 340801 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 340801 2213 := X.step sig1 pr340801 (by decide) (by decide) h340801 (by decide +kernel)
  have eq1 := X.colored_q sig2 pr2213 (by decide) (by decide) h2213 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (2213:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index29 (hd : 29∣a) : False := by
  by_cases h59393 : (59393:ℕ)=r
  · subst r
    have sig1 : Signal n 2 82280195167144119832390568177 := X.seed hd (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig1 pr82280195167144119832390568177 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (82280195167144119832390568177:ℕ)%9≠5) hm)
  have sig1 : Signal n 2 59393 := X.seed hd (by decide) (by decide +kernel)
  have eq1 := X.colored_q sig1 pr59393 (by decide) (by decide) h59393 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (59393:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index31 (hd : 31∣a) : r∈([290657] : List ℕ) := by
  by_cases h290657 : (290657:ℕ)=r
  · subst r
    decide +kernel
  have sig1 : Signal n 2 290657 := X.seed hd (by decide) (by decide +kernel)
  have eq1 := X.colored_q sig1 pr290657 (by decide) (by decide) h290657 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (290657:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index41 (hd : 41∣a) : r∈([13121] : List ℕ) := by
  by_cases h13121 : (13121:ℕ)=r
  · subst r
    decide +kernel
  have sig1 : Signal n 2 13121 := X.seed hd (by decide) (by decide +kernel)
  have eq1 := X.colored_q sig1 pr13121 (by decide) (by decide) h13121 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (13121:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index49 (hd : 49∣a) : False := by
  by_cases h273617 : (273617:ℕ)=r
  · subst r
    have sig1 : Signal n 2 7057 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 7057 3529 := X.step sig1 pr7057 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig3 : Signal n 3529 353 := X.step sig2 pr3529 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig3 pr353 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (353:ℕ)%9≠5) hm)
  have sig1 : Signal n 2 273617 := X.seed hd (by decide) (by decide +kernel)
  have eq1 := X.colored_q sig1 pr273617 (by decide) (by decide) h273617 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (273617:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index59 (hd : 59∣a) : False := by
  by_cases h1889 : (1889:ℕ)=r
  · subst r
    have sig1 : Signal n 2 11329 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 11329 11 := X.step sig1 pr11329 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig2 pr11 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (11:ℕ)%9≠5) hm)
  have sig1 : Signal n 2 1889 := X.seed hd (by decide) (by decide +kernel)
  have eq1 := X.colored_q sig1 pr1889 (by decide) (by decide) h1889 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (1889:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index61 (hd : 61∣a) : r∈([41,163,977] : List ℕ) := by
  by_cases h41 : (41:ℕ)=r
  · subst r
    decide +kernel
  by_cases h163 : (163:ℕ)=r
  · subst r
    decide +kernel
  by_cases h977 : (977:ℕ)=r
  · subst r
    decide +kernel
  have sig1 : Signal n 2 977 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 977 163 := X.step sig1 pr977 (by decide) (by decide) h977 (by decide +kernel)
  have sig3 : Signal n 163 41 := X.step sig2 pr163 (by decide) (by decide) h163 (by decide +kernel)
  have eq1 := X.colored_q sig1 pr977 (by decide) (by decide) h977 (by decide)
  have eq2 := X.colored_q sig3 pr41 (by decide) (by decide) h41 (by decide)
  exact False.elim ((by decide : (977:ℕ)≠41) (eq1.trans eq2.symm))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index67 (hd : 67∣a) : r∈([75041] : List ℕ) := by
  by_cases h75041 : (75041:ℕ)=r
  · subst r
    decide +kernel
  have sig1 : Signal n 2 75041 := X.seed hd (by decide) (by decide +kernel)
  have eq1 := X.colored_q sig1 pr75041 (by decide) (by decide) h75041 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (75041:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index71 (hd : 71∣a) : False := by
  by_cases h5 : (5:ℕ)=r
  · subst r
    have sig1 : Signal n 2 2273 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 2 1433633 := X.seed hd (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig1 pr2273 (by decide) (by decide) (by decide) (by decide)
    have eq2 := X.colored_q sig2 pr1433633 (by decide) (by decide) (by decide) (by decide)
    exact False.elim ((by decide : (2273:ℕ)≠1433633) (eq1.trans eq2.symm))
  by_cases h19 : (19:ℕ)=r
  · subst r
    have sig1 : Signal n 2 2273 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 2273 379 := X.step sig1 pr2273 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig3 : Signal n 379 5 := X.step sig2 pr379 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig1 pr2273 (by decide) (by decide) (by decide) (by decide)
    have eq2 := X.colored_q sig3 pr5 (by decide) (by decide) (by decide) (by decide)
    exact False.elim ((by decide : (2273:ℕ)≠5) (eq1.trans eq2.symm))
  by_cases h379 : (379:ℕ)=r
  · subst r
    have sig1 : Signal n 2 2273 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 2 1433633 := X.seed hd (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig1 pr2273 (by decide) (by decide) (by decide) (by decide)
    have eq2 := X.colored_q sig2 pr1433633 (by decide) (by decide) (by decide) (by decide)
    exact False.elim ((by decide : (2273:ℕ)≠1433633) (eq1.trans eq2.symm))
  by_cases h2273 : (2273:ℕ)=r
  · subst r
    have sig1 : Signal n 2 1433633 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 1433633 238939 := X.step sig1 pr1433633 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig3 : Signal n 238939 5 := X.step sig2 pr238939 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig4 : Signal n 238939 919 := X.step sig2 pr238939 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig5 : Signal n 919 5 := X.step sig4 pr919 (by decide) (by decide) (by decide) (by decide +kernel)
    exact False.elim (X.double_hit sig3 sig5 (by decide) pr5 (by decide) (by decide) (by decide))
  have sig1 : Signal n 2 2273 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 2273 379 := X.step sig1 pr2273 (by decide) (by decide) h2273 (by decide +kernel)
  have sig3 : Signal n 379 5 := X.step sig2 pr379 (by decide) (by decide) h379 (by decide +kernel)
  have sig4 : Signal n 379 19 := X.step sig2 pr379 (by decide) (by decide) h379 (by decide +kernel)
  have sig5 : Signal n 19 5 := X.step sig4 pr19 (by decide) (by decide) h19 (by decide +kernel)
  exact False.elim (X.double_hit sig3 sig5 (by decide) pr5 (by decide) (by decide) h5)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index79 (hd : 79∣a) : False := by
  by_cases h994769 : (994769:ℕ)=r
  · subst r
    have sig1 : Signal n 2 504337 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 504337 252169 := X.step sig1 pr504337 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig3 : Signal n 252169 5 := X.step sig2 pr252169 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig4 : Signal n 252169 151 := X.step sig2 pr252169 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig5 : Signal n 151 19 := X.step sig4 pr151 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig6 : Signal n 19 5 := X.step sig5 pr19 (by decide) (by decide) (by decide) (by decide +kernel)
    exact False.elim (X.double_hit sig3 sig6 (by decide) pr5 (by decide) (by decide) (by decide))
  have sig1 : Signal n 2 994769 := X.seed hd (by decide) (by decide +kernel)
  have eq1 := X.colored_q sig1 pr994769 (by decide) (by decide) h994769 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (994769:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index83 (hd : 83∣a) : r∈([11,43,11953] : List ℕ) := by
  by_cases h11 : (11:ℕ)=r
  · subst r
    decide +kernel
  by_cases h43 : (43:ℕ)=r
  · subst r
    decide +kernel
  by_cases h11953 : (11953:ℕ)=r
  · subst r
    decide +kernel
  have sig1 : Signal n 2 11953 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 11953 43 := X.step sig1 pr11953 (by decide) (by decide) h11953 (by decide +kernel)
  have sig3 : Signal n 43 11 := X.step sig2 pr43 (by decide) (by decide) h43 (by decide +kernel)
  have eq1 := X.colored_q sig3 pr11 (by decide) (by decide) h11 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (11:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index97 (hd : 97∣a) : r∈([25507121] : List ℕ) := by
  by_cases h16937 : (16937:ℕ)=r
  · subst r
    have sig1 : Signal n 2 25507121 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 25507121 251 := X.step sig1 pr25507121 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig2 pr251 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (251:ℕ)%9≠5) hm)
  by_cases h25507121 : (25507121:ℕ)=r
  · subst r
    decide +kernel
  have sig1 : Signal n 2 25507121 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 25507121 16937 := X.step sig1 pr25507121 (by decide) (by decide) h25507121 (by decide +kernel)
  have eq1 := X.colored_q sig2 pr16937 (by decide) (by decide) h16937 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (16937:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index103 (hd : 103∣a) : False := by
  by_cases h5 : (5:ℕ)=r
  · subst r
    have sig1 : Signal n 2 454849 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 454849 827 := X.step sig1 pr454849 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig2 pr827 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (827:ℕ)%9≠5) hm)
  by_cases h454849 : (454849:ℕ)=r
  · subst r
    have sig1 : Signal n 2 667441 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 667441 333721 := X.step sig1 pr667441 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig3 : Signal n 333721 166861 := X.step sig2 pr333721 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig4 : Signal n 166861 83431 := X.step sig3 pr166861 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig5 : Signal n 83431 10429 := X.step sig4 pr83431 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig6 : Signal n 10429 149 := X.step sig5 pr10429 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig7 : Signal n 149 25 := X.step sig6 pr149 (by decide) (by decide) (by decide) (by decide +kernel)
    exact False.elim (X.square_hit (p:=5) sig7 pr5 (by decide) (by decide) (by decide))
  have sig1 : Signal n 2 454849 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 454849 25 := X.step sig1 pr454849 (by decide) (by decide) h454849 (by decide +kernel)
  exact False.elim (X.square_hit (p:=5) sig2 pr5 (by decide) (by decide) h5)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index109 (hd : 109∣a) : r∈([598193] : List ℕ) := by
  by_cases h598193 : (598193:ℕ)=r
  · subst r
    decide +kernel
  have sig1 : Signal n 2 598193 := X.seed hd (by decide) (by decide +kernel)
  have eq1 := X.colored_q sig1 pr598193 (by decide) (by decide) h598193 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (598193:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index111 (hd : 111∣a) : False := by
  by_cases h11 : (11:ℕ)=r
  · subst r
    have sig1 : Signal n 2 854257 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 854257 4229 := X.step sig1 pr854257 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig2 pr4229 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (4229:ℕ)%9≠5) hm)
  by_cases h241 : (241:ℕ)=r
  · subst r
    have sig1 : Signal n 2 854257 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 854257 4229 := X.step sig1 pr854257 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig2 pr4229 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (4229:ℕ)%9≠5) hm)
  have sig1 : Signal n 2 241 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 241 121 := X.step sig1 pr241 (by decide) (by decide) h241 (by decide +kernel)
  exact False.elim (X.square_hit (p:=11) sig2 pr11 (by decide) (by decide) h11)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index113 (hd : 113∣a) : r∈([9041] : List ℕ) := by
  by_cases h137 : (137:ℕ)=r
  · subst r
    have sig1 : Signal n 2 9041 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 9041 11 := X.step sig1 pr9041 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig2 pr11 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (11:ℕ)%9≠5) hm)
  by_cases h9041 : (9041:ℕ)=r
  · subst r
    decide +kernel
  have sig1 : Signal n 2 9041 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 9041 137 := X.step sig1 pr9041 (by decide) (by decide) h9041 (by decide +kernel)
  have eq1 := X.colored_q sig2 pr137 (by decide) (by decide) h137 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (137:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index129 (hd : 129∣a) : False := by
  by_cases h11 : (11:ℕ)=r
  · subst r
    have sig1 : Signal n 2 328177 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 328177 164089 := X.step sig1 pr328177 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig3 : Signal n 164089 269 := X.step sig2 pr164089 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig3 pr269 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (269:ℕ)%9≠5) hm)
  by_cases h241 : (241:ℕ)=r
  · subst r
    have sig1 : Signal n 2 328177 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 328177 164089 := X.step sig1 pr328177 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig3 : Signal n 164089 269 := X.step sig2 pr164089 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig3 pr269 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (269:ℕ)%9≠5) hm)
  have sig1 : Signal n 2 241 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 241 121 := X.step sig1 pr241 (by decide) (by decide) h241 (by decide +kernel)
  exact False.elim (X.square_hit (p:=11) sig2 pr11 (by decide) (by decide) h11)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index139 (hd : 139∣a) : r∈([6673] : List ℕ) := by
  by_cases h71 : (71:ℕ)=r
  · subst r
    have sig1 : Signal n 2 6673 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 6673 47 := X.step sig1 pr6673 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig2 pr47 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (47:ℕ)%9≠5) hm)
  by_cases h6673 : (6673:ℕ)=r
  · subst r
    decide +kernel
  have sig1 : Signal n 2 6673 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 6673 71 := X.step sig1 pr6673 (by decide) (by decide) h6673 (by decide +kernel)
  have eq1 := X.colored_q sig2 pr71 (by decide) (by decide) h71 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (71:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index157 (hd : 157∣a) : r∈([29,3769,7537] : List ℕ) := by
  by_cases h29 : (29:ℕ)=r
  · subst r
    decide +kernel
  by_cases h3769 : (3769:ℕ)=r
  · subst r
    decide +kernel
  by_cases h7537 : (7537:ℕ)=r
  · subst r
    decide +kernel
  have sig1 : Signal n 2 7537 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 7537 3769 := X.step sig1 pr7537 (by decide) (by decide) h7537 (by decide +kernel)
  have sig3 : Signal n 3769 29 := X.step sig2 pr3769 (by decide) (by decide) h3769 (by decide +kernel)
  have eq1 := X.colored_q sig3 pr29 (by decide) (by decide) h29 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (29:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index159 (hd : 159∣a) : r∈([11] : List ℕ) := by
  by_cases h11 : (11:ℕ)=r
  · subst r
    decide +kernel
  by_cases h241 : (241:ℕ)=r
  · subst r
    have sig1 : Signal n 2 12721 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 12721 6361 := X.step sig1 pr12721 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig3 : Signal n 6361 3181 := X.step sig2 pr6361 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig4 : Signal n 3181 43 := X.step sig3 pr3181 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig5 : Signal n 43 11 := X.step sig4 pr43 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig5 pr11 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (11:ℕ)%9≠5) hm)
  have sig1 : Signal n 2 241 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 241 121 := X.step sig1 pr241 (by decide) (by decide) h241 (by decide +kernel)
  exact False.elim (X.square_hit (p:=11) sig2 pr11 (by decide) (by decide) h11)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index163 (hd : 163∣a) : False := by
  by_cases h2609 : (2609:ℕ)=r
  · subst r
    have sig1 : Signal n 2 10433 := X.seed hd (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig1 pr10433 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (10433:ℕ)%9≠5) hm)
  have sig1 : Signal n 2 2609 := X.seed hd (by decide) (by decide +kernel)
  have eq1 := X.colored_q sig1 pr2609 (by decide) (by decide) h2609 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (2609:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index179 (hd : 179∣a) : r∈([11,43,94513] : List ℕ) := by
  by_cases h11 : (11:ℕ)=r
  · subst r
    decide +kernel
  by_cases h43 : (43:ℕ)=r
  · subst r
    decide +kernel
  by_cases h94513 : (94513:ℕ)=r
  · subst r
    decide +kernel
  have sig1 : Signal n 2 94513 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 94513 43 := X.step sig1 pr94513 (by decide) (by decide) h94513 (by decide +kernel)
  have sig3 : Signal n 43 11 := X.step sig2 pr43 (by decide) (by decide) h43 (by decide +kernel)
  have eq1 := X.colored_q sig3 pr11 (by decide) (by decide) h11 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (11:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index181 (hd : 181∣a) : False := by
  by_cases h2897 : (2897:ℕ)=r
  · subst r
    have sig1 : Signal n 2 304081 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 304081 152041 := X.step sig1 pr304081 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig3 : Signal n 152041 6911 := X.step sig2 pr152041 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig3 pr6911 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (6911:ℕ)%9≠5) hm)
  have sig1 : Signal n 2 2897 := X.seed hd (by decide) (by decide +kernel)
  have eq1 := X.colored_q sig1 pr2897 (by decide) (by decide) h2897 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (2897:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index197 (hd : 197∣a) : r∈([72497] : List ℕ) := by
  by_cases h72497 : (72497:ℕ)=r
  · subst r
    decide +kernel
  have sig1 : Signal n 2 72497 := X.seed hd (by decide) (by decide +kernel)
  have eq1 := X.colored_q sig1 pr72497 (by decide) (by decide) h72497 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (72497:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index215 (hd : 215∣a) : False := by
  by_cases h29 : (29:ℕ)=r
  · subst r
    have sig1 : Signal n 2 557281 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 557281 347 := X.step sig1 pr557281 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig3 : Signal n 557281 73 := X.step sig1 pr557281 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig4 : Signal n 73 37 := X.step sig3 pr73 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig5 : Signal n 37 19 := X.step sig4 pr37 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig6 : Signal n 19 5 := X.step sig5 pr19 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig2 pr347 (by decide) (by decide) (by decide) (by decide)
    have eq2 := X.colored_q sig6 pr5 (by decide) (by decide) (by decide) (by decide)
    exact False.elim ((by decide : (347:ℕ)≠5) (eq1.trans eq2.symm))
  by_cases h347 : (347:ℕ)=r
  · subst r
    have sig1 : Signal n 2 557281 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 557281 11 := X.step sig1 pr557281 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig2 pr11 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (11:ℕ)%9≠5) hm)
  by_cases h557281 : (557281:ℕ)=r
  · subst r
    have sig1 : Signal n 2 61681 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 61681 30841 := X.step sig1 pr61681 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig3 : Signal n 30841 2203 := X.step sig2 pr30841 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig4 : Signal n 2203 29 := X.step sig3 pr2203 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig4 pr29 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (29:ℕ)%9≠5) hm)
  have sig1 : Signal n 2 557281 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 557281 347 := X.step sig1 pr557281 (by decide) (by decide) h557281 (by decide +kernel)
  have sig3 : Signal n 347 29 := X.step sig2 pr347 (by decide) (by decide) h347 (by decide +kernel)
  have eq1 := X.colored_q sig3 pr29 (by decide) (by decide) h29 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (29:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index219 (hd : 219∣a) : False := by
  by_cases h11 : (11:ℕ)=r
  · subst r
    have sig1 : Signal n 2 52561 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 52561 641 := X.step sig1 pr52561 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig2 pr641 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (641:ℕ)%9≠5) hm)
  by_cases h241 : (241:ℕ)=r
  · subst r
    have sig1 : Signal n 2 52561 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 52561 641 := X.step sig1 pr52561 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig2 pr641 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (641:ℕ)%9≠5) hm)
  have sig1 : Signal n 2 241 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 241 121 := X.step sig1 pr241 (by decide) (by decide) h241 (by decide +kernel)
  exact False.elim (X.square_hit (p:=11) sig2 pr11 (by decide) (by decide) h11)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index223 (hd : 223∣a) : r∈([133801,267601] : List ℕ) := by
  by_cases h449 : (449:ℕ)=r
  · subst r
    have sig1 : Signal n 2 267601 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 267601 133801 := X.step sig1 pr267601 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig3 : Signal n 133801 149 := X.step sig2 pr133801 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig4 : Signal n 149 25 := X.step sig3 pr149 (by decide) (by decide) (by decide) (by decide +kernel)
    exact False.elim (X.square_hit (p:=5) sig4 pr5 (by decide) (by decide) (by decide))
  by_cases h133801 : (133801:ℕ)=r
  · subst r
    decide +kernel
  by_cases h267601 : (267601:ℕ)=r
  · subst r
    decide +kernel
  have sig1 : Signal n 2 267601 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 267601 133801 := X.step sig1 pr267601 (by decide) (by decide) h267601 (by decide +kernel)
  have sig3 : Signal n 133801 449 := X.step sig2 pr133801 (by decide) (by decide) h133801 (by decide +kernel)
  have eq1 := X.colored_q sig3 pr449 (by decide) (by decide) h449 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (449:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index227 (hd : 227∣a) : r∈([83537] : List ℕ) := by
  by_cases h83537 : (83537:ℕ)=r
  · subst r
    decide +kernel
  have sig1 : Signal n 2 83537 := X.seed hd (by decide) (by decide +kernel)
  have eq1 := X.colored_q sig1 pr83537 (by decide) (by decide) h83537 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (83537:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index233 (hd : 233∣a) : r∈([11,43,74561] : List ℕ) := by
  by_cases h11 : (11:ℕ)=r
  · subst r
    decide +kernel
  by_cases h43 : (43:ℕ)=r
  · subst r
    decide +kernel
  by_cases h74561 : (74561:ℕ)=r
  · subst r
    decide +kernel
  have sig1 : Signal n 2 74561 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 74561 43 := X.step sig1 pr74561 (by decide) (by decide) h74561 (by decide +kernel)
  have sig3 : Signal n 43 11 := X.step sig2 pr43 (by decide) (by decide) h43 (by decide +kernel)
  have eq1 := X.colored_q sig3 pr11 (by decide) (by decide) h11 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (11:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index259 (hd : 259∣a) : False := by
  by_cases h677 : (677:ℕ)=r
  · subst r
    have sig1 : Signal n 2 136753 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 136753 101 := X.step sig1 pr136753 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig2 pr101 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (101:ℕ)%9≠5) hm)
  by_cases h136753 : (136753:ℕ)=r
  · subst r
    have sig1 : Signal n 2 15790321 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 15790321 5801 := X.step sig1 pr15790321 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig3 : Signal n 5801 967 := X.step sig2 pr5801 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig4 : Signal n 967 121 := X.step sig3 pr967 (by decide) (by decide) (by decide) (by decide +kernel)
    exact False.elim (X.square_hit (p:=11) sig4 pr11 (by decide) (by decide) (by decide))
  have sig1 : Signal n 2 136753 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 136753 677 := X.step sig1 pr136753 (by decide) (by decide) h136753 (by decide +kernel)
  have eq1 := X.colored_q sig2 pr677 (by decide) (by decide) h677 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (677:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index265 (hd : 265∣a) : False := by
  by_cases h4241 : (4241:ℕ)=r
  · subst r
    have sig1 : Signal n 2 61681 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 61681 30841 := X.step sig1 pr61681 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig3 : Signal n 30841 2203 := X.step sig2 pr30841 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig4 : Signal n 2203 29 := X.step sig3 pr2203 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig4 pr29 (by decide) (by decide) (by decide) (by decide)
    have hm := X.qmod
    rw [←eq1] at hm
    exact False.elim ((by decide : (29:ℕ)%9≠5) hm)
  have sig1 : Signal n 2 4241 := X.seed hd (by decide) (by decide +kernel)
  have eq1 := X.colored_q sig1 pr4241 (by decide) (by decide) h4241 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (4241:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index271 (hd : 271∣a) : False := by
  by_cases h4337 : (4337:ℕ)=r
  · subst r
    have sig1 : Signal n 2 13009 := X.seed hd (by decide) (by decide +kernel)
    have sig2 : Signal n 13009 1301 := X.step sig1 pr13009 (by decide) (by decide) (by decide) (by decide +kernel)
    have sig3 : Signal n 13009 5 := X.step sig1 pr13009 (by decide) (by decide) (by decide) (by decide +kernel)
    have eq1 := X.colored_q sig2 pr1301 (by decide) (by decide) (by decide) (by decide)
    have eq2 := X.colored_q sig3 pr5 (by decide) (by decide) (by decide) (by decide)
    exact False.elim ((by decide : (1301:ℕ)≠5) (eq1.trans eq2.symm))
  have sig1 : Signal n 2 4337 := X.seed hd (by decide) (by decide +kernel)
  have eq1 := X.colored_q sig1 pr4337 (by decide) (by decide) h4337 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (4337:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index277 (hd : 277∣a) : r∈([11,109,13297] : List ℕ) := by
  by_cases h11 : (11:ℕ)=r
  · subst r
    decide +kernel
  by_cases h109 : (109:ℕ)=r
  · subst r
    decide +kernel
  by_cases h13297 : (13297:ℕ)=r
  · subst r
    decide +kernel
  have sig1 : Signal n 2 13297 := X.seed hd (by decide) (by decide +kernel)
  have sig2 : Signal n 13297 109 := X.step sig1 pr13297 (by decide) (by decide) h13297 (by decide +kernel)
  have sig3 : Signal n 109 11 := X.step sig2 pr109 (by decide) (by decide) h109 (by decide +kernel)
  have eq1 := X.colored_q sig3 pr11 (by decide) (by decide) h11 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (11:ℕ)%9≠5) hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem index293 (hd : 293∣a) : r∈([9377] : List ℕ) := by
  by_cases h9377 : (9377:ℕ)=r
  · subst r
    decide +kernel
  have sig1 : Signal n 2 9377 := X.seed hd (by decide) (by decide +kernel)
  have eq1 := X.colored_q sig1 pr9377 (by decide) (by decide) h9377 (by decide)
  have hm := X.qmod
  rw [←eq1] at hm
  exact False.elim ((by decide : (9377:ℕ)%9≠5) hm)

end OMA.Fresh0510.Binary


/- The restrictions on the binary exponent, directly from the official H2 hypotheses. -/

namespace OMA.Fresh0510.Binary


set_option maxRecDepth 4096 in
def excluded : List ℕ := [9,11,13,15,17,19,21,25,29,35,49,59,71,79,103,111,129,163,181,215,219,259,265,271]

set_option maxRecDepth 4096 in
def alternatives : List (ℕ × List ℕ) :=
  [(3,[11,241]),
   (5,[29,2203,30841,61681]),
   (7,[15790321]),
   (23,[11,291280009243618888211558641]),
   (31,[290657]),
   (41,[13121]),
   (61,[41,163,977]),
   (67,[75041]),
   (83,[11,43,11953]),
   (97,[25507121]),
   (109,[598193]),
   (113,[9041]),
   (139,[6673]),
   (157,[29,3769,7537]),
   (159,[11]),
   (179,[11,43,94513]),
   (197,[72497]),
   (223,[133801,267601]),
   (227,[83537]),
   (233,[11,43,74561]),
   (277,[11,109,13297]),
   (293,[9377])]

set_option maxRecDepth 4096 in
theorem two_primes_index_table {n a q r : ℕ} (X : TwoData n a q r) :
    (∀ d∈excluded, ¬d∣a) ∧ (∀ e∈alternatives, e.1∣a → r∈e.2) := by
  constructor
  · intro d hm
    simp only [excluded,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact index9 X
    · exact index11 X
    · exact index13 X
    · intro hd
      have da := index3 X ((by decide : 3∣15).trans hd)
      have db := index5 X ((by decide : 5∣15).trans hd)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at da db
      omega
    · exact index17 X
    · exact index19 X
    · intro hd
      have da := index3 X ((by decide : 3∣21).trans hd)
      have db := index7 X ((by decide : 7∣21).trans hd)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at da db
      omega
    · exact index25 X
    · exact index29 X
    · intro hd
      have da := index5 X ((by decide : 5∣35).trans hd)
      have db := index7 X ((by decide : 7∣35).trans hd)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at da db
      omega
    · exact index49 X
    · exact index59 X
    · exact index71 X
    · exact index79 X
    · exact index103 X
    · exact index111 X
    · exact index129 X
    · exact index163 X
    · exact index181 X
    · exact index215 X
    · exact index219 X
    · exact index259 X
    · exact index265 X
    · exact index271 X
  · intro e hm
    simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact index3 X
    · exact index5 X
    · exact index7 X
    · exact index23 X
    · exact index31 X
    · exact index41 X
    · exact index61 X
    · exact index67 X
    · exact index83 X
    · exact index97 X
    · exact index109 X
    · exact index113 X
    · exact index139 X
    · exact index157 X
    · exact index159 X
    · exact index179 X
    · exact index197 X
    · exact index223 X
    · exact index227 X
    · exact index233 X
    · exact index277 X
    · exact index293 X

/- Exact H2 data, with the repeated support specialized solely by its cardinality. -/
set_option maxRecDepth 4096 in
theorem original_two {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2)
    (e3 : n.factorization 3=1) (ha : padicValNat 2 n%8=4) (h17 : 17∈S)
    (distinguished : ∃ q∈n.primeFactors, q%9=5 ∧ n.factorization q=1 ∧
      (∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q) ∧
      (∀ p, p.Prime → p%3=2 → p∣2^padicValNat 2 n+1 → p=q ∨ p∈S) ∧
      (q∣2^padicValNat 2 n+1 → ¬q∣padicValNat 2 n)) :
    ∃ r, r≠17 ∧ S={17,r} ∧ (∀ d∈excluded, ¬d∣padicValNat 2 n) ∧
       (∀ e∈alternatives, e.1∣padicValNat 2 n → r∈e.2) := by
  obtain ⟨q,_,qm,_,uq,_,qi⟩ := distinguished
  obtain ⟨r,r17,eq⟩ := two_support card h17
  subst S
  exact ⟨r,r17,rfl,two_primes_index_table
    (⟨hn,rfl,ha,hs,e3,qm,uq,qi⟩ : TwoData n (padicValNat 2 n) q r)⟩


end OMA.Fresh0510.Binary


/- The binary index cannot contain 5 when the second repeated prime is 29
and the exponent of 17 is twice an odd integer. -/

namespace OMA.Fresh0510.Binary

theorem fixed29_no_five {n a q : ℕ} (X : TwoData n a q 29)
    (phase : padicValNat 2 (n.factorization 17)=1) : ¬5∣a := by
  have nz : n.factorization 17≠0 := by
    intro h
    rw [h,padicValNat_zero_right] at phase
    omega
  have e17 : n.factorization 17 % 4=2 := by
    have two : (2:ℕ)^1∣n.factorization 17 :=
      (Nat.pow_dvd_iff_le_padicValNat (by decide : (2:ℕ)≠1) nz).mpr (by omega)
    have four : ¬(2:ℕ)^2∣n.factorization 17 := fun hd =>
      (by omega : ¬2≤padicValNat 2 (n.factorization 17))
        ((Nat.pow_dvd_iff_le_padicValNat (by decide : (2:ℕ)≠1) nz).mp hd)
    norm_num at two four
    omega
  have v := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul
    (z:=17) (e0:=2) (e:=n.factorization 17) e17
  have mem := (X.repeated 17).mp (Finset.mem_insert_self _ _)
  have s17 : Signal n 17 5 := ⟨Nat.mem_primeFactors.mpr ⟨mem.1,
    (dvd_pow_self 17 (by decide : (2:ℕ)≠0)).trans mem.2.2,X.perfect.2.ne'⟩,
    (by decide : 5∣1+17^2).trans v⟩
  intro hd
  have b : Signal n 2 61681 := X.seed hd (by decide) (by decide +kernel)
  have c : Signal n 61681 30841 := X.step b Certs.pr61681 (by decide) (by decide) (by decide) (by decide)
  have d : Signal n 30841 2203 := X.step c Certs.pr30841 (by decide) (by decide) (by decide) (by decide)
  have e : Signal n 2203 19 := X.step d Certs.pr2203 (by decide) (by decide) (by decide) (by decide)
  have f : Signal n 19 5 := X.step e Certs.pr19 (by decide) (by decide) (by decide) (by decide)
  exact X.double_hit s17 f (by decide) Certs.pr5 (by decide) (by decide) (by decide)


end OMA.Fresh0510.Binary


/- Each occurrence of a prime divisor of a binary or odd source forces a fresh
prime congruent to two modulo three when the starting divisor is two modulo three. -/

namespace OMA.Fresh0510.Layers

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod exists_prime_mod3)

def colors (N : ℕ) : Finset ℕ := N.primeFactors.filter fun p => p≠2 ∧ p%3=2

/- The quotient (x^c+1)/(c*(x+1)) has a prime 2 modulo 3 which does not divide x+1. -/
theorem successor_prime {x c : ℕ} (cp : c.Prime) (co : Odd c) (c3 : c%3=2)
    (x3 : x%3=1) (base : c∣x+1) :
    ∃ p, p.Prime ∧ p%3=2 ∧ p∣x^c+1 ∧ ¬p∣x+1 := by
  let : Fact c.Prime := ⟨cp⟩
  obtain ⟨Q,hQ,congr⟩ := exists_quot_mod (z:=x) co
  change Nat.ModEq (x+1) Q c at congr
  have eq : x^c+1=(x+1)*Q := by simpa only [Nat.add_comm 1] using hQ
  have qz : Q≠0 := by
    intro hz
    rw [hz,mul_zero] at eq
    omega
  have ndiv : ¬c∣x := by
    intro dv
    exact cp.not_dvd_one ((Nat.dvd_add_right dv).mp base)
  have lte : padicValNat c (x^c+1)=padicValNat c (x+1)+1 := by
    simpa only [one_pow,padicValNat_base cp.one_lt] using
      padicValNat.pow_add_pow co (y:=1) base ndiv co
  rw [eq,padicValNat.mul (Nat.succ_ne_zero _) qz] at lte
  have vQ : padicValNat c Q=1 := Nat.add_left_cancel lte
  have nonsquare : ¬c^2∣Q := fun hd => (by omega : ¬2≤padicValNat c Q)
    ((Nat.pow_dvd_iff_le_padicValNat cp.ne_one qz).mp hd)
  obtain ⟨B,hB⟩ := ((congr.of_dvd base).dvd_iff (dvd_refl c)).mpr (dvd_refl c)
  have xp : x^c%3=1 := by rw [Nat.pow_mod,x3,one_pow]; decide
  have me := congrArg (·%3) eq
  rw [Nat.mul_mod,Nat.add_mod (x^c) 1,xp,Nat.add_mod x 1,x3] at me
  norm_num only [Nat.reduceMod,Nat.reduceAdd] at me
  have Q3 : Q%3=1 := by omega
  rw [hB,Nat.mul_mod,c3] at Q3
  have B3 : B%3=2 := by omega
  obtain ⟨p,pp,pB,p3⟩ := exists_prime_mod3 B B3
  have pQ : p∣Q := hB ▸ dvd_mul_of_dvd_right pB _
  refine ⟨p,pp,p3,eq ▸ dvd_mul_of_dvd_right pQ _,?_⟩
  intro old
  have pc := ((congr.of_dvd old).dvd_iff (dvd_refl p)).mp pQ
  have peq := (Nat.prime_dvd_prime_iff_eq pp cp).mp pc
  subst p
  exact nonsquare (by rw [hB,pow_two]; exact Nat.mul_dvd_mul_left _ pB)

private theorem colors_mono {x y : ℕ} (dvd : x∣y) (yn : y≠0) : colors x ⊆ colors y := by
  intro p hp
  obtain ⟨pm,p3⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors pm,
    (Nat.dvd_of_mem_primeFactors pm).trans dvd,yn⟩,p3⟩

private theorem power_layer {B c : ℕ} (co : Odd c) (k : ℕ) : B+1∣B^(c^k)+1 := by
  simpa only [one_pow] using co.pow.nat_add_dvd_pow_add_pow B 1 (n:=c^k)

/- Even existing primes of the first layer are retained in the counting bound. -/
theorem layer_count {B c : ℕ} (cp : c.Prime) (co : Odd c) (c3 : c%3=2)
    (B3 : B%3=1) (base : c∣B+1) (k : ℕ) :
    (colors (B+1)).card + k ≤ (colors (B^(c^k)+1)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    let x := B^(c^k)
    have x3 : x%3=1 := by unfold x; rw [Nat.pow_mod,B3,one_pow]; decide
    obtain ⟨p,pp,p3,new,old⟩ := successor_prime cp co c3 x3 (base.trans (power_layer co k))
    have d : x+1 ∣ x^c+1 := by simpa only [one_pow] using co.nat_add_dvd_pow_add_pow x 1
    have into := colors_mono d (Nat.succ_ne_zero _)
    have pn2 : p≠2 := by
      rintro rfl
      have dx : 2∣x := by omega
      have dp : 2∣x^c := dvd_trans dx (dvd_pow_self x cp.ne_zero)
      have impossible : 2∣1 := (Nat.dvd_add_right dp).mp new
      omega
    have pm : p∈colors (x^c+1) := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pp,new,Nat.succ_ne_zero _⟩,pn2,p3⟩
    have pmout : p∉colors (x+1) := fun h => old (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
    have larger := Finset.card_le_card (Finset.insert_subset pm into)
    rw [Finset.card_insert_of_notMem pmout] at larger
    rw [pow_succ c k,pow_mul]
    change _≤(colors (x^c+1)).card
    change _≤(colors (x+1)).card at ih
    omega

theorem support_count {B c M k q : ℕ} {S : Finset ℕ} (cp : c.Prime) (co : Odd c) (c3 : c%3=2)
    (B3 : B%3=1) (base : c∣B+1) (mo : Odd M)
    (cover : ∀p, p.Prime → p≠2 → p%3=2 → p∣B^M+1 → p=q ∨ p∈S) (hk : c^k∣M) :
    (colors (B+1)).card+k ≤ (insert q S).card := by
  obtain ⟨m,hm⟩ := hk
  have mo' : Odd m := (Nat.odd_mul.mp (hm ▸ mo)).2
  have lift : B^(c^k)+1 ∣ B^M+1 := by
    rw [hm,pow_mul B (c^k) m]
    simpa only [one_pow] using mo'.nat_add_dvd_pow_add_pow (B^(c^k)) 1
  refine (layer_count cp co c3 B3 base k).trans (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨pm,p2,p3⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_insert.mpr (cover p (Nat.prime_of_mem_primeFactors pm) p2 p3
    ((Nat.dvd_of_mem_primeFactors pm).trans lift))

/- Any one distinguished prime and S can accommodate at most |S| new layers. -/
theorem source_power_bound {B c M k q : ℕ} {S : Finset ℕ} (cp : c.Prime) (co : Odd c) (c3 : c%3=2)
    (B3 : B%3=1) (base : c∣B+1) (mo : Odd M)
    (cover : ∀p, p.Prime → p≠2 → p%3=2 → p∣B^M+1 → p=q ∨ p∈S) (hk : c^k∣M) : k≤S.card := by
  have count := support_count cp co c3 B3 base mo cover hk
  have c2 : c≠2 := by have := Nat.odd_iff.mp co; omega
  have hc : c∈colors (B+1) := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨cp,base,Nat.succ_ne_zero _⟩,c2,c3⟩
  have lower := Finset.card_pos.mpr ⟨c,hc⟩
  have upper := Finset.card_insert_le q S
  omega

end OMA.Fresh0510.Layers


/- Lifted prime powers in the actual 17-source of a unitary perfect number. -/

namespace OMA.Fresh0510.Layers

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1 (mem_S_of)

/- Exact prime-index bound for the odd part of the exponent of 17 in H2. -/
theorem actual_seventeen_power {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h17 : 17∈S) (even : Even (n.factorization 17))
    (unique : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q) :
    let s := padicValNat 2 (n.factorization 17)
    ∀ c k : ℕ, c.Prime → c≠2 → c%3=2 → c∣17^(2^s)+1 →
      c^k∣n.factorization 17/2^s → k≤S.card := by
  let e := n.factorization 17
  let s := padicValNat 2 e
  let M := e/2^s
  have pr17 : Nat.Prime 17 := by decide
  have he : 2≤e := (pr17.pow_dvd_iff_le_factorization hn.2.ne').mp ((hs 17).mp h17).2.2
  have ene : e≠0 := by omega
  have eq : 2^s*M=e := by
    simpa only [M,s,←Nat.factorization_def e Nat.prime_two] using Nat.ordProj_mul_ordCompl_eq_self e 2
  have nd : ¬2∣M := by
    simpa only [M,s,←Nat.factorization_def e Nat.prime_two] using Nat.not_dvd_ordCompl Nat.prime_two ene
  have om : Odd M := Nat.odd_iff.mpr (by omega)
  have s1 : 1 ≤ s := (Nat.pow_dvd_iff_le_padicValNat (by decide : (2:ℕ)≠1) ene).mp
    (by simpa using even_iff_two_dvd.mp even)
  have b3 : 17^(2^s)%3=1 := by
    obtain ⟨i,hi⟩ : ∃i, s=i+1 := ⟨s-1,by omega⟩
    rw [hi,Nat.pow_succ',pow_mul, Nat.pow_mod,show 17^2%3=1 by decide,one_pow]
    decide
  have mem17 : 17∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨pr17,(dvd_pow_self 17 (by decide : (2:ℕ)≠0)).trans ((hs 17).mp h17).2.2,hn.2.ne'⟩
  have cover : ∀p, p.Prime → p≠2 → p%3=2 → p∣(17^(2^s))^M+1 → p=q ∨ p∈S := by
    intro p pp p2 p3 pd
    rw [←pow_mul,eq,add_comm _ 1] at pd
    by_cases pq : p=q
    · exact Or.inl pq
    · exact Or.inr (mem_S_of hn hs unique pp p2 p3 pq
        ((cop2 pp p2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn mem17 pd)))
  change ∀ c k : ℕ, c.Prime → c≠2 → c%3=2 → c∣17^(2^s)+1 → c^k∣M → k≤S.card
  intro c k cp c2 c3 base pk
  exact source_power_bound cp (cp.odd_of_ne_two c2) c3 b3 base om cover pk

theorem actual_seventeen_power_h1 {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h17 : 17∈S) (q9 : q%9=5)
    (unique : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q) :
    let s := padicValNat 2 (n.factorization 17)
    ∀ c k : ℕ, c.Prime → c≠2 → c%3=2 → c∣17^(2^s)+1 →
      c^k∣n.factorization 17/2^s → k≤S.card := by
  have m17 : 17∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(dvd_pow_self 17 (by decide : (2:ℕ)≠0)).trans ((hs 17).mp h17).2.2,hn.2.ne'⟩
  apply actual_seventeen_power hn hs h17 _ unique
  apply Nat.even_iff.mpr
  by_contra bad
  have eq := unique 17 m17 (by decide) (by omega)
  omega


end OMA.Fresh0510.Layers


/- The prime 17 is always absent from its own source. -/

namespace OMA.Fresh0510.Layers

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1 (mem_S_of)

/- Count all initial classes, removing 17 itself from its own source. -/
theorem actual_seventeen_count {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h17 : 17∈S) (even : Even (n.factorization 17))
    (unique : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q) :
    let s := padicValNat 2 (n.factorization 17)
    ∀ c k : ℕ, c.Prime → c≠2 → c%3=2 → c∣17^(2^s)+1 →
      c^k∣n.factorization 17/2^s → (colors (17^(2^s)+1)).card+k≤(insert q (S.erase 17)).card := by
  let e := n.factorization 17
  let s := padicValNat 2 e
  let M := e/2^s
  have pr17 : Nat.Prime 17 := by decide
  have he : 2≤e := (pr17.pow_dvd_iff_le_factorization hn.2.ne').mp ((hs 17).mp h17).2.2
  have ene : e≠0 := by omega
  have eq : 2^s*M=e := by
    simpa only [M,s,←Nat.factorization_def e Nat.prime_two] using Nat.ordProj_mul_ordCompl_eq_self e 2
  have nd : ¬2∣M := by
    simpa only [M,s,←Nat.factorization_def e Nat.prime_two] using Nat.not_dvd_ordCompl Nat.prime_two ene
  have om : Odd M := Nat.odd_iff.mpr (by omega)
  have s1 : 1 ≤ s := (Nat.pow_dvd_iff_le_padicValNat (by decide : (2:ℕ)≠1) ene).mp
    (by simpa using even_iff_two_dvd.mp even)
  have b3 : 17^(2^s)%3=1 := by
    obtain ⟨i,hi⟩ : ∃i, s=i+1 := ⟨s-1,by omega⟩
    rw [hi,Nat.pow_succ',pow_mul, Nat.pow_mod,show 17^2%3=1 by decide,one_pow]
    decide
  have mem17 : 17∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨pr17,(dvd_pow_self 17 (by decide : (2:ℕ)≠0)).trans ((hs 17).mp h17).2.2,hn.2.ne'⟩
  have cover : ∀p, p.Prime → p≠2 → p%3=2 → p∣(17^(2^s))^M+1 → p=q ∨ p∈S.erase 17 := by
    intro p pp p2 p3 pd
    rw [←pow_mul,eq,add_comm _ 1] at pd
    by_cases pq : p=q
    · exact Or.inl pq
    · have dif : p≠17 := by
        intro eqp
        subst p
        have ds := dvd_pow_self 17 ene
        have imp : 17∣1 := (Nat.dvd_add_right ds).mp (by simpa only [Nat.add_comm 1] using pd)
        omega
      exact Or.inr (Finset.mem_erase.mpr ⟨dif,mem_S_of hn hs unique pp p2 p3 pq
        ((cop2 pp p2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn mem17 pd))⟩)
  change ∀ c k : ℕ, c.Prime → c≠2 → c%3=2 → c∣17^(2^s)+1 → c^k∣M → (colors (17^(2^s)+1)).card+k≤(insert q (S.erase 17)).card
  intro c k cp c2 c3 base pk
  exact support_count cp (cp.odd_of_ne_two c2) c3 b3 base om cover pk


/- One fewer available prime because 17 cannot divide its own source. -/
theorem actual_strict {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h17 : 17∈S) (even : Even (n.factorization 17))
    (unique : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q) :
    let s := padicValNat 2 (n.factorization 17)
    ∀ c k : ℕ, c.Prime → c≠2 → c%3=2 → c∣17^(2^s)+1 →
      c^k∣n.factorization 17/2^s → k<S.card := by
  dsimp only
  intro c k cp c2 c3 cb ck
  have count := actual_seventeen_count hn hs h17 even unique c k cp c2 c3 cb ck
  have cm : c ∈ colors (17^(2^(padicValNat 2 (n.factorization 17)))+1) :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨cp,cb,Nat.succ_ne_zero _⟩,c2,c3⟩
  have lower := Finset.card_pos.mpr ⟨c,cm⟩
  have upper := Finset.card_insert_le q (S.erase 17)
  have sz := Finset.card_erase_add_one h17
  omega

/- At the fixed pair and in phase one, none of the two primes in 290 can occur in the exponent. -/
theorem fixed29_coprime_exponent {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p∈({17,29}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (unique : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q)
    (phase : padicValNat 2 (n.factorization 17)=1) :
    ¬5∣n.factorization 17 ∧ ¬29∣n.factorization 17 := by
  let e := n.factorization 17
  have nz : e≠0 := by
    intro z
    change padicValNat 2 e=1 at phase
    rw [z,padicValNat_zero_right] at phase
    omega
  have two : 2∣e := by
    have : (2:ℕ)^1∣e := (Nat.pow_dvd_iff_le_padicValNat (by decide : (2:ℕ)≠1) nz).mpr (by exact phase.ge)
    simpa using this
  have even : Even e := even_iff_two_dvd.mpr two
  have count := actual_seventeen_count hn hs (Finset.mem_insert_self _ _) even unique
  dsimp only at count
  rw [phase] at count
  have bound := Finset.card_insert_le q (({17,29}:Finset ℕ).erase 17)
  have small : (({17,29}:Finset ℕ).erase 17).card=1 := by decide +kernel
  have initial : (colors (17^(2^1)+1)).card=2 := by decide +kernel
  have kill (c : ℕ) (cp : c.Prime) (c2 : c≠2) (c3 : c%3=2) (dvd : c∣17^(2^1)+1) : ¬c∣e := by
    intro hd
    have whole : e=2*(e/2) := (Nat.mul_div_cancel' two).symm
    have half : c∣e/2 := (cop2 cp c2).dvd_of_dvd_mul_left (whole ▸ hd)
    have wrong := count c 1 cp c2 c3 dvd (by simpa [e] using half)
    omega
  exact ⟨kill 5 (by decide) (by decide) (by decide) (by decide),
    kill 29 (by decide) (by decide) (by decide) (by decide)⟩


end OMA.Fresh0510.Layers


/- The fixed repeated-prime pair in the two-member branch of #49947.H2. -/
namespace OMA.Fixed1729
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact_pos cop2 dvd_two_mul_of_src two_src le_fact_of_sq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1 (mem_S_of)

set_option maxRecDepth 16000 in
theorem source_mem {n r c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (m : r∈n.primeFactors) (pc : c.Prime) (c2 : c≠2) (d : c∣1+r^n.factorization r) :
    c∈n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨pc,(cop2 pc c2).dvd_of_dvd_mul_left (dvd_two_mul_of_src h m d),h.2.ne'⟩

set_option maxRecDepth 16000 in
theorem simple {n r : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (pair : S={17,29})
    (mr : r∈n.primeFactors) (r2 : r≠2) (r17 : r≠17) (r29 : r≠29) : n.factorization r=1 := by
  have pr := Nat.prime_of_mem_primeFactors mr
  have pos := fact_pos mr
  by_contra ne
  have ins := (spec r).mpr ⟨pr,r2,(pr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩
  simp [pair,r17,r29] at ins

set_option maxRecDepth 16000 in
theorem phase17 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) : n.factorization 17%4=2 := by
  have big := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 17) h.2.ne').mp
    ((spec 17).mp m17).2.2
  have d2 : 2^1∣n.factorization 17 := (padicValNat_dvd_iff 1 _).mpr (Or.inr (by omega))
  have n4 : ¬ 2^2∣n.factorization 17 := by
    intro d
    rcases (padicValNat_dvd_iff 2 _).mp d with z|le <;> omega
  norm_num at d2 n4
  omega

set_option maxRecDepth 16000 in
theorem support {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q) :
    S={17,29} ∧ q=5 ∧ 29∈n.primeFactors ∧ 5∈n.primeFactors ∧
      n.factorization 5=1 ∧ Even (n.factorization 29) ∧ ¬5∣n.factorization 17 := by
  have pp : Nat.Prime 17 := by decide
  have pf17 : 17∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨pp,(dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans ((spec 17).mp m17).2.2,h.2.ne'⟩
  have ph := phase17 h spec m17 v
  have step : 1+17^2∣1+17^n.factorization 17 := one_add_pow_dvd_of_odd_mul ph
  have p5 : 5∈n.primeFactors := source_mem h pf17 (by decide) (by decide)
    ((by decide : 5∣1+17^2).trans step)
  have p29 : 29∈n.primeFactors := source_mem h pf17 (by decide) (by decide)
    ((by decide : 29∣1+17^2).trans step)
  have m29 := mem_S_of h spec uq (by decide : Nat.Prime 29) (by decide) (by decide)
    (by rintro rfl; norm_num at q9) (Nat.dvd_of_mem_primeFactors p29)
  have pair : S={17,29} := Eq.symm (Finset.eq_of_subset_of_card_le (s:=({17,29}:Finset ℕ)) (t:=S)
    (by intro p hp; rcases Finset.mem_insert.mp hp with rfl|hm
        · exact m17
        · exact (Finset.mem_singleton.mp hm) ▸ m29)
    (by simpa only [card] using (by decide : 2≤({17,29}:Finset ℕ).card)))
  have five := simple h spec pair p5 (by decide) (by decide) (by decide)
  have eq5 : q=5 := (uq 5 p5 (by decide) (by omega)).symm
  have ev : Even (n.factorization 29) := by
    rw [Nat.even_iff]
    by_contra ne
    have := uq 29 p29 (by decide) (by omega)
    omega
  have n5 : ¬5∣n.factorization 17 := by
    intro dvd
    have lift : 1+17^10 ∣ 1+17^n.factorization 17 := one_add_pow_dvd_of_odd_mul (by omega)
    have hits := dvd_two_mul_of_src h pf17 ((by decide : 25∣1+17^10).trans lift)
    have bound := le_fact_of_sq h.2.ne' (by decide : Nat.Prime 5) (by decide) hits
    omega
  exact ⟨pair,eq5,p29,p5,five,ev,n5⟩

end OMA.Fixed1729



/- Binary Lucas certificates for the forced 29-adic gates. The verifier derives from the earlier OMA ElevenPratt construction for Erdős 1052. -/

namespace OMA.Fixed1729Pow
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h

end OMA.Fixed1729Pow

namespace OMA.Fixed1729Lucas
open OMA.Fixed1729Pow

theorem certify (n g bits : ℕ) (fs : List ℕ) (hn : 1<n)
    (power : n-1 < 2^bits) (decomp : fs.prod = n-1)
    (primes : ∀ p ∈ fs, Nat.Prime p)
    (check : modPow n g bits (n-1) = 1 ∧
      fs.all (fun p => !(modPow n g bits ((n-1)/p) == 1)) = true) : n.Prime := by
  have translate (e : ℕ) (he : e < 2^bits) :
      (g : ZMod n)^e = 1 ↔ modPow n g bits e = 1 := by
    rw [modPow_correct _ _ _ _ (by omega) he]
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hn] using
      (ZMod.natCast_eq_natCast_iff' (g^e) 1 n)
  apply lucas_primality n (g : ZMod n) ((translate (n-1) power).mpr check.1)
  intro p hp hd
  rw [←decomp] at hd
  obtain ⟨q,hq,d⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp d
  subst q
  have test := List.all_eq_true.mp check.2 p hq
  have notone : modPow n g bits ((n-1)/p) ≠ 1 := by simpa using test
  exact fun h => notone ((translate _ (lt_of_le_of_lt (Nat.div_le_self _ _) power)).mp h)


end OMA.Fixed1729Lucas



namespace OMA.Fixed1729Certs

open OMA.Fixed1729Lucas

theorem c2 : Nat.Prime 2 := by norm_num

theorem c3 : Nat.Prime 3 := by norm_num

theorem c5 : Nat.Prime 5 := by norm_num

theorem c7 : Nat.Prime 7 := by norm_num

theorem c11 : Nat.Prime 11 := by norm_num

theorem c17 : Nat.Prime 17 := by norm_num

theorem c19 : Nat.Prime 19 := by norm_num

theorem c53 : Nat.Prime 53 := by norm_num

theorem c331 : Nat.Prime 331 := by norm_num

theorem c421 : Nat.Prime 421 := by norm_num

theorem c10753 : Nat.Prime 10753 := by norm_num

theorem c26209 : Nat.Prime 26209 := by norm_num

theorem c47809 : Nat.Prime 47809 := by norm_num

theorem c58369 : Nat.Prime 58369 := by norm_num

theorem c95617 : Nat.Prime 95617 := by norm_num

theorem c353641 : Nat.Prime 353641 := by norm_num

theorem c428033 : Nat.Prime 428033 := by norm_num

theorem c561377 : Nat.Prime 561377 := by norm_num

set_option maxRecDepth 32768 in
theorem c125123236840173674393761 : Nat.Prime 125123236840173674393761 := by
  apply certify 125123236840173674393761 19 77 [2,2,2,2,2,3,5,7,17,421,26209,353641,561377] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,2,3,5,7,17,421,26209,353641,561377]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=17 ∨ q=421 ∨ q=26209 ∨ q=353641 ∨ q=561377 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c7
    · exact c17
    · exact c421
    · exact c26209
    · exact c353641
    · exact c561377
  · decide +kernel

end OMA.Fixed1729Certs


/- Excluding the first nine two-adic valuations of the exponent of 29. -/
namespace OMA.Fixed1729
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (dvd_two_mul_of_src two_src le_fact_of_sq)
open OMA.Fixed1729Certs

set_option maxRecDepth 16000 in
set_option maxHeartbeats 800000 in
private theorem double_if_absent {e d r : ℕ} (de : d∣e) (hit : r∣1+29^d)
    (ban : ¬r∣1+29^e) : 2*d∣e := by
  obtain ⟨k,eq⟩ := de
  rcases Nat.even_or_odd k with ⟨s,hs⟩|odd
  · exact ⟨s,by rw [eq,hs]; ring⟩
  · exfalso
    apply ban (hit.trans ?_)
    rw [eq,pow_mul,add_comm 1,add_comm 1]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (29^d) 1

/- The proof only uses the registered perfectness, support, uniqueness and index assumptions. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 800000 in
theorem exponent29 {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q) :
    1024∣n.factorization 29 := by
  obtain ⟨pair,rfl,p29,_,five,even,_⟩ := support h spec card m17 v q9 uq
  have pf17 : 17∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans ((spec 17).mp m17).2.2,h.2.ne'⟩
  have firstFive : 5∣1+17^n.factorization 17 := (by decide : 5∣1+17^2).trans
    (one_add_pow_dvd_of_odd_mul (phase17 h spec m17 v))
  have single (p : ℕ) (m : p∈n.primeFactors) (off : p∉({2,17,29}:Finset ℕ)) : n.factorization p=1 :=
    simple h spec pair m (by rintro rfl; exact off (by decide))
      (by rintro rfl; exact off (by decide)) (by rintro rfl; exact off (by decide))
  have child (p c : ℕ) (m : p∈n.primeFactors) (off : p∉({2,17,29}:Finset ℕ))
      (prime : c.Prime) (c2 : c≠2) (link : c∣p+1) : c∈n.primeFactors :=
    source_mem h m prime c2 (by rw [single p m off,pow_one,add_comm]; exact link)
  have red (p : ℕ) (m : p∈n.primeFactors) (off : p∉({2,17,29}:Finset ℕ))
      (n5 : p≠5) (bad : p%3=2) : False :=
    n5 (uq p m bad (by rw [single p m off]))
  have usedFive (p : ℕ) (m : p∈n.primeFactors) (off : p∉({2,17,29}:Finset ℕ))
      (link : 5∣p+1) : False := by
    have ne : 17≠p := fun e => off (e ▸ by decide)
    have d := two_src h pf17 m ne firstFive (by rw [single p m off,pow_one,add_comm]; exact link)
    have bound := le_fact_of_sq h.2.ne' (by decide : Nat.Prime 5) (by decide) d
    omega
  have seed (r : ℕ) (pr : r.Prime) (r2 : r≠2) (bad : r∈n.primeFactors → False) :
      ¬r∣1+29^n.factorization 29 := fun d => bad (source_mem h p29 pr r2 d)
  have d2 := even.two_dvd
  have d4 : 4∣n.factorization 29 := double_if_absent d2 (by decide : 421∣1+29^2)
    (seed _ c421 (by decide) (fun m =>
      red 53 (child 211 53 (child 421 211 m (by decide) (by decide) (by decide) (by decide))
        (by decide) c53 (by decide) (by decide)) (by decide) (by decide) (by decide)))
  have d8 : 8∣n.factorization 29 := double_if_absent d4 (by decide : 353641∣1+29^4)
    (seed _ c353641 (by decide) (fun m =>
      usedFive 19 (child 151 19 (child 353641 151 m (by decide) (by decide) (by decide) (by decide))
        (by decide) c19 (by decide) (by decide)) (by decide) (by decide)))
  have d16 : 16∣n.factorization 29 := double_if_absent d8 (by decide +kernel : 561377∣1+29^8)
    (seed _ c561377 (by decide) (fun m => red _ m (by decide) (by decide) (by decide)))
  have d32 : 32∣n.factorization 29 := double_if_absent d16 (by decide +kernel : 125123236840173674393761∣1+29^16)
    (seed _ c125123236840173674393761 (by decide) (fun m =>
      usedFive 47809 (child 95617 47809
        (child 125123236840173674393761 95617 m (by decide) c95617 (by decide) (by decide +kernel))
        (by decide) c47809 (by decide) (by decide)) (by decide) (by decide)))
  have d64 : 64∣n.factorization 29 := double_if_absent d32 (by decide +kernel : 193∣1+29^32)
    (seed _ (by decide : Nat.Prime 193) (by decide) (by
      intro m
      have m97 := child 193 97 m (by decide) (by decide) (by decide) (by decide)
      have d := dvd_two_mul_of_src h m97 (show 7*7∣1+97^n.factorization 97 by
        rw [single 97 m97 (by decide)]; decide)
      have large := le_fact_of_sq h.2.ne' (by decide : Nat.Prime 7) (by decide) d
      have sq7 := ((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization h.2.ne').mpr large
      have inside := (spec 7).mpr ⟨by decide,by decide,sq7⟩
      simp [pair] at inside))
  have d128 : 128∣n.factorization 29 := double_if_absent d64 (by decide +kernel : 257∣1+29^64)
    (seed _ (by decide : Nat.Prime 257) (by decide) (fun m => red _ m (by decide) (by decide) (by decide)))
  have d256 : 256∣n.factorization 29 := double_if_absent d128 (by decide +kernel : 10753∣1+29^128)
    (seed _ c10753 (by decide) (fun m => usedFive 19 (child 10753 19 m (by decide) c19 (by decide) (by decide))
      (by decide) (by decide)))
  have d512 : 512∣n.factorization 29 := double_if_absent d256 (by decide +kernel : 428033∣1+29^256)
    (seed _ c428033 (by decide) (fun m => red _ m (by decide) (by decide) (by decide)))
  exact double_if_absent d512 (by decide +kernel : 58369∣1+29^512)
    (seed _ c58369 (by decide) (fun m => usedFive _ m (by decide) (by decide)))

end OMA.Fixed1729


/- The binary and 17-adic sources have odd multiplicities at 17 and 29,
respectively. Each of the two primes therefore needs another source. -/
namespace OMA.Fixed1729
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_pow_dvd_of_odd_mul prod_eq_two_mul exists_prime_mod3 two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq dvd_two_mul_of_src le_fact_of_sq pmod_two_even)

set_option maxRecDepth 16000 in
private theorem lone_red {N p : ℕ} (mp : p%3=2) (prime : p.Prime) (mn : N%3=2)
    (unique : ∀c : ℕ,c.Prime → c∣N → c%3=2 → c=p) : Odd (N.factorization p) := by
  rw [Nat.odd_iff]
  by_contra ne
  have ev : N.factorization p%2=0 := by omega
  have pe := pmod_two_even mp ev
  have co : (ordCompl[p] N)%3=2 := by
    have step := congrArg (fun x : ℕ => x%3) (Nat.ordProj_mul_ordCompl_eq_self N p)
    change (p^N.factorization p*(ordCompl[p] N))%3=N%3 at step
    rw [Nat.mul_mod,pe,one_mul,Nat.mod_mod,mn] at step
    exact step
  obtain ⟨c,pc,dc,mc⟩ := exists_prime_mod3 _ co
  have eq := unique c pc (dc.trans (Nat.ordCompl_dvd N p)) mc
  exact (Nat.not_dvd_ordCompl prime (show N≠0 by omega)) (eq ▸ dc)

set_option maxRecDepth 16000 in
theorem no29binary {a : ℕ} (ha : a%8=4) : ¬29∣1+2^a := by
  have d4 : 4∣a := by omega
  obtain ⟨k,ek⟩ := d4
  intro bad
  have cv := (ZMod.natCast_eq_zero_iff _ _).mpr bad
  push_cast at cv
  have eq : (2:ZMod 29)^a= -1 := by linear_combination cv
  have p7 := congrArg (fun z : ZMod 29 => z^7) eq
  change ((2:ZMod 29)^a)^7=(-1:ZMod 29)^7 at p7
  rw [←pow_mul,ek,show 4*k*7=28*k by ring,pow_mul,show (2:ZMod 29)^28=1 by decide,one_pow] at p7
  exact (by decide : (1:ZMod 29)≠(-1)^7) p7

set_option maxRecDepth 16000 in
theorem no17source29 {e : ℕ} (dv : 16∣e) : ¬17∣1+29^e := by
  obtain ⟨k,eq⟩ := dv
  have md : 29^e ≡ 1 [MOD 17] := by
    rw [eq,pow_mul]
    simpa only [one_pow] using (show 29^16 ≡ 1 [MOD 17] by decide).pow k
  intro d
  have abs := (md.add_left 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr d)
  exact (by decide : ¬17∣1+1) (Nat.modEq_zero_iff_dvd.mp abs)

set_option maxRecDepth 16000 in
theorem source_parities {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q)
    (ha : padicValNat 2 n%8=4) (no5bin : ¬5∣2^padicValNat 2 n+1) :
    Odd ((1+2^n.factorization 2).factorization 17) ∧
      Odd ((1+17^n.factorization 17).factorization 29) := by
  obtain ⟨pair,rfl,_,_,five,_,_⟩ := support h spec card m17 v q9 uq
  rw [←fact2_eq] at ha no5bin
  have red (r : ℕ) (pr : r.Prime) (dr : r∈n.primeFactors) (mr : r%3=2) :
      r=2 ∨ r=5 ∨ r=17 ∨ r=29 := by
    by_contra! off
    have one := simple h spec pair dr off.1 off.2.2.1 off.2.2.2
    exact off.2.1 (uq r dr mr (by rw [one]))
  have pf2 : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have pf17 : 17∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans ((spec 17).mp m17).2.2,h.2.ne'⟩
  have n29 := no29binary ha
  constructor
  · have residue := pmod_two_even (q:=2) (e:=n.factorization 2) (by decide) (by omega)
    apply lone_red (by decide) (by decide) (by omega)
    intro c pc dc mc
    have n2 : c≠2 := by
      rintro rfl
      have even : 2∣2^n.factorization 2 := dvd_pow_self _ (by omega)
      omega
    rcases red c pc (source_mem h pf2 pc n2 dc) mc with rfl|rfl|rfl|rfl
    · contradiction
    · exact (no5bin (by rwa [add_comm] at dc)).elim
    · rfl
    · exact (n29 dc).elim
  · let F := 1+17^n.factorization 17
    let H := F/10
    have ph := phase17 h spec m17 v
    have ten : 10∣F := (by decide : 10∣1+17^2).trans (one_add_pow_dvd_of_odd_mul ph)
    have eq : 10*H=F := Nat.mul_div_cancel' ten
    have pos : F≠0 := by dsimp [F]; positivity
    have hn : H≠0 := by intro z; simp [z] at eq; omega
    have all := pmod_two_even (q:=17) (e:=n.factorization 17) (by decide) (by omega)
    have m3 : H%3=2 := by
      have r : F%3=2 := by dsimp [F]; omega
      rw [←eq,Nat.mul_mod] at r
      simpa using r
    have no2 : ¬2∣H := by
      intro d
      have four : 4∣F := eq ▸ (show 4∣10*H from mul_dvd_mul (by decide : 2∣10) d)
      have r : 17^n.factorization 17 ≡ 1 [MOD 4] := by
        simpa using (show 17 ≡ 1 [MOD 4] by decide).pow (n.factorization 17)
      change 17^n.factorization 17%4=1 at r
      dsimp [F] at four
      omega
    have no5 : ¬5∣H := by
      intro d
      have hit : 5*5∣F := eq ▸ (show 5*5∣10*H from mul_dvd_mul (by decide : 5∣10) d)
      have bound := le_fact_of_sq h.2.ne' (by decide : Nat.Prime 5) (by decide)
        (dvd_two_mul_of_src h pf17 hit)
      omega
    have no17 : ¬17∣F := by
      intro hit
      have d : 17∣17^n.factorization 17 := dvd_pow_self _ (by omega)
      dsimp [F] at hit
      omega
    have odd : Odd (H.factorization 29) := by
      apply lone_red (by decide) (by decide) m3
      intro c pc dc mc
      have nc : c≠2 := fun en => no2 (en ▸ dc)
      have src : c∣F := dc.trans (eq ▸ (dvd_mul_left H 10))
      rcases red c pc (source_mem h pf17 pc nc src) mc with rfl|rfl|rfl|rfl
      · contradiction
      · exact (no5 dc).elim
      · exact (no17 src).elim
      · rfl
    change Odd (F.factorization 29)
    rw [←eq,Nat.factorization_mul (by decide) hn,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬29∣10),zero_add]
    exact odd

end OMA.Fixed1729


/- Each repeated odd prime needs an additional simple source of odd multiplicity. -/
namespace OMA.Fixed1729
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos)

set_option maxRecDepth 16000 in
private theorem another_odd_source {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (mb : b∈n.primeFactors) (nc : ¬c∣2) (even : Even (n.factorization c))
    (odd : Odd ((1+b^n.factorization b).factorization c)) :
    ∃r∈n.primeFactors,r≠b ∧ Odd ((1+r^n.factorization r).factorization c) := by
  let f (r : ℕ) := (1+r^n.factorization r).factorization c
  have vals := congrArg (fun z : ℕ => z.factorization c) (prod_eq_two_mul h)
  change (∏r∈n.primeFactors,(1+r^n.factorization r)).factorization c=(2*n).factorization c at vals
  rw [Nat.factorization_prod_apply (fun i _ => by positivity),Nat.factorization_mul (by decide) h.2.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nc,zero_add] at vals
  change ∑r∈n.primeFactors,f r=n.factorization c at vals
  by_contra no
  have es : Even (∑r∈n.primeFactors.erase b,f r) := Finset.even_sum f (by
    intro r hr
    rcases Finset.mem_erase.mp hr with ⟨ne,mem⟩
    exact Nat.not_odd_iff_even.mp (fun o => no ⟨r,mem,ne,o⟩))
  have bad := es.add_odd odd
  change Odd ((∑r∈n.primeFactors.erase b,f r)+f b) at bad
  rw [Finset.sum_erase_add _ _ mb,vals] at bad
  exact (Nat.not_even_iff_odd.mpr bad) even

set_option maxRecDepth 16000 in
private theorem odd_dvd {c N : ℕ} (odd : Odd (N.factorization c)) : c∣N := by
  by_contra ne
  rw [Nat.factorization_eq_zero_of_not_dvd ne] at odd
  exact (by decide : ¬Odd (0:ℕ)) odd

set_option maxRecDepth 16000 in
theorem required_suppliers {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q)
    (ha : padicValNat 2 n%8=4) (no5bin : ¬5∣2^padicValNat 2 n+1) :
    ∀c∈({17,29}:Finset ℕ),∃r∈n.primeFactors,r∉({2,3,5,17,29}:Finset ℕ) ∧
      r%3=1 ∧ n.factorization r=1 ∧ Odd ((r+1).factorization c) := by
  have both := source_parities h spec card m17 v q9 uq ha no5bin
  have exp29 := exponent29 h spec card m17 v q9 uq
  obtain ⟨pair,rfl,p29,_,_,even29,_⟩ := support h spec card m17 v q9 uq
  have pf2 : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have pf17 : 17∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans ((spec 17).mp m17).2.2,h.2.ne'⟩
  have even17 : Even (n.factorization 17) := Nat.even_iff.mpr (by have ph := phase17 h spec m17 v; omega)
  have evenSelf (p : ℕ) (m : p∈n.primeFactors) : ¬p∣1+p^n.factorization p := by
    have pp := Nat.prime_of_mem_primeFactors m
    have pos := fact_pos m
    exact fun dg => pp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self p (by omega))).mpr dg)
  have cross17 := no17source29 ((by decide : 16∣1024).trans exp29)
  have cross29 := no29binary (a:=n.factorization 2) (by rwa [fact2_eq])
  have finish (c p : ℕ) (pc : c=17 ∨ c=29) (mp : p∈n.primeFactors)
      (p2 : p≠2) (p17 : p≠17) (p29 : p≠29) (od : Odd ((1+p^n.factorization p).factorization c)) :
      ∃r∈n.primeFactors,r∉({2,3,5,17,29}:Finset ℕ) ∧ r%3=1 ∧ n.factorization r=1 ∧ Odd ((r+1).factorization c) := by
    have one := simple h spec pair mp p2 p17 p29
    rw [one,pow_one,add_comm 1] at od
    have div := odd_dvd od
    have p3 : p≠3 := by rintro rfl; rcases pc with rfl|rfl <;> norm_num at div
    have p5 : p≠5 := by rintro rfl; rcases pc with rfl|rfl <;> norm_num at div
    have vz : ¬3∣p := fun d => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors mp)).mp d).symm
    have rr : p%3≠2 := fun two => p5 (uq p mp two (by rw [one]))
    exact ⟨p,mp,by simp [p2,p3,p5,p17,p29],by omega,one,od⟩
  intro c hc
  rcases Finset.mem_insert.mp hc with rfl|last
  · obtain ⟨p,mp,p2,od⟩ := another_odd_source h pf2 (by decide : ¬17∣2) even17 both.1
    have d := odd_dvd od
    exact finish 17 p (Or.inl rfl) mp p2 (fun e => evenSelf 17 pf17 (e ▸ d)) (fun e => cross17 (e ▸ d)) od
  · obtain rfl := Finset.mem_singleton.mp last
    obtain ⟨p,mp,p17,od⟩ := another_odd_source h pf17 (by decide : ¬29∣2) even29 both.2
    have d := odd_dvd od
    exact finish 29 p (Or.inr rfl) mp (fun e => cross29 (e ▸ d)) p17 (fun e => evenSelf 29 p29 (e ▸ d)) od

end OMA.Fixed1729

open Finset in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1.H1 := by
  intro n q S
  dsimp only
  intro hn hs m17 e3 ha no5 mq q9 eq1 uniq cover once
  let facts : OMA.SeventeenSource.Data n S q := ⟨hn,hs,m17,q9,uniq⟩
  have m17pf : 17∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(dvd_pow_self 17 (by decide : 2≠0)).trans ((hs 17).mp m17).2.2,hn.2.ne'⟩
  have even17 : Even (n.factorization 17) := by
    apply Nat.even_iff.mpr
    by_contra nonzero
    have qeq := uniq 17 m17pf (by decide) (by omega)
    exact (by decide : 17%9≠5) (qeq.symm ▸ q9)
  refine ⟨fun k hk => OMA.Fresh0510.Binary.power17_bound ha cover hk,?_,
    OMA.SeventeenSource.phase_members facts,?_⟩
  · exact OMA.Fresh0510.Layers.actual_strict hn hs m17 even17 uniq
  · intro card
    obtain ⟨z,zp,ne,sz,banned,first,second,twelve,seventeen,last⟩ :=
      OMA.SeventeenSource.physical_rank_two hn hs card m17 q9 uniq
    obtain ⟨r,ne',sr,exclude,possibilities⟩ :=
      OMA.Fresh0510.Binary.original_two hn hs card e3 ha m17
        ⟨q,mq,q9,eq1,uniq,cover,once⟩
    have rz : r=z := by
      have inS : r∈S := sr ▸ mem_insert_of_mem (mem_singleton_self r)
      rw [sz] at inS
      exact mem_singleton.mp ((mem_insert.mp inS).resolve_left ne')
    subst r
    refine ⟨z,zp,ne,sz,banned,?_,second,twelve,seventeen,last,exclude,possibilities⟩
    intro phase
    obtain ⟨z29,q5⟩ := first phase
    have pair29 : S=({17,29}:Finset ℕ) := z29 ▸ sz
    let raw : OMA.Fresh0510.Binary.TwoData n (padicValNat 2 n) q 29 :=
      ⟨hn,rfl,ha,pair29 ▸ hs,e3,q9,uniq,once⟩
    exact ⟨z29,q5,OMA.Fixed1729.exponent29 hn hs card m17 phase q9 uniq,
      OMA.Fresh0510.Binary.fixed29_no_five raw phase,
      OMA.Fresh0510.Layers.fixed29_coprime_exponent hn (pair29 ▸ hs) uniq phase,
      OMA.Fixed1729.required_suppliers hn hs card m17 phase q9 uniq ha no5⟩
