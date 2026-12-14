import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic
-- Credit: @RGerhardt-Pressmind

/-! Exact dyadic order and a lower bound for every odd prime from the repeated 29-source. The modular exponentiation checker adapts the Lucas certificates of @MatriX- (PR #42675). -/

/- The fixed repeated-prime pair in the two-member branch of #49947.H2. -/
namespace OMA.Fixed1729
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact_pos cop2 dvd_two_mul_of_src two_src le_fact_of_sq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1 (mem_S_of)

theorem source_mem {n r c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (m : r∈n.primeFactors) (pc : c.Prime) (c2 : c≠2) (d : c∣1+r^n.factorization r) :
    c∈n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨pc,(cop2 pc c2).dvd_of_dvd_mul_left (dvd_two_mul_of_src h m d),h.2.ne'⟩

theorem simple {n r : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (pair : S={17,29})
    (mr : r∈n.primeFactors) (r2 : r≠2) (r17 : r≠17) (r29 : r≠29) : n.factorization r=1 := by
  have pr := Nat.prime_of_mem_primeFactors mr
  have pos := fact_pos mr
  by_contra ne
  have ins := (spec r).mpr ⟨pr,r2,(pr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩
  simp [pair,r17,r29] at ins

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

/- Binary Lucas certificates for the forced 29-adic gates. The verifier derives from the earlier OMA ElevenPratt construction for Erdős 1052. Its modular exponentiation proof was adapted from @MatriX- in PR #42675; the 29-source factors and their certificates were computed independently here. -/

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


theorem c17 : Nat.Prime 17 := by norm_num

theorem c19 : Nat.Prime 19 := by norm_num

theorem c53 : Nat.Prime 53 := by norm_num


theorem c421 : Nat.Prime 421 := by norm_num

theorem c10753 : Nat.Prime 10753 := by norm_num

theorem c26209 : Nat.Prime 26209 := by norm_num

theorem c47809 : Nat.Prime 47809 := by norm_num

theorem c58369 : Nat.Prime 58369 := by norm_num

theorem c95617 : Nat.Prime 95617 := by norm_num

theorem c353641 : Nat.Prime 353641 := by norm_num

theorem c428033 : Nat.Prime 428033 := by norm_num

theorem c561377 : Nat.Prime 561377 := by norm_num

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

theorem no17source29 {e : ℕ} (dv : 16∣e) : ¬17∣1+29^e := by
  obtain ⟨k,eq⟩ := dv
  have md : 29^e ≡ 1 [MOD 17] := by
    rw [eq,pow_mul]
    simpa only [one_pow] using (show 29^16 ≡ 1 [MOD 17] by decide).pow k
  intro d
  have abs := (md.add_left 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr d)
  exact (by decide : ¬17∣1+1) (Nat.modEq_zero_iff_dvd.mp abs)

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

private theorem odd_dvd {c N : ℕ} (odd : Odd (N.factorization c)) : c∣N := by
  by_contra ne
  rw [Nat.factorization_eq_zero_of_not_dvd ne] at odd
  exact (by decide : ¬Odd (0:ℕ)) odd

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

/- Congruence and local closure for primes supplied by 29. The group-order
argument generalizes the earlier 257 source congruence from CompleteConstraints. -/
namespace OMA.Fixed1729

theorem order_bound29 {q e : ℕ} (prime : q.Prime) (odd : q≠2) (ep : 0<e)
    (index : 1024∣e) (mem : q∣29^e+1) : 2048∣q-1 := by
  let : Fact q.Prime := ⟨prime⟩
  have nd : ¬q∣29 := fun d => prime.not_dvd_one ((Nat.dvd_add_right (d.trans (dvd_pow_self 29 ep.ne'))).mp mem)
  have nz : (29:ZMod q)≠0 := by simpa using (mt ((ZMod.natCast_eq_zero_iff 29 q).mp) nd)
  have n2 : ¬q∣2 := fun h => odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
  have two : (2:ZMod q)≠0 := by simpa using (mt ((ZMod.natCast_eq_zero_iff 2 q).mp) n2)
  have neg : (29:ZMod q)^e = -1 := by
    have w := (ZMod.natCast_eq_zero_iff _ _).mpr mem
    push_cast at w
    exact eq_neg_of_add_eq_zero_left w
  let o := orderOf (29:ZMod q)
  have nondiv : ¬o∣e := by
    intro dv
    have bad := (orderOf_dvd_iff_pow_eq_one.mp dv).symm.trans neg
    apply two
    calc (2:ZMod q) = 1+1 := by norm_num
         _ = -1+1 := congrArg (·+1) bad
         _ = 0 := by ring
  have dv : o∣2*e := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [Nat.mul_comm 2 e,pow_mul,neg]; norm_num
  obtain ⟨k,hk⟩ := dv
  have ok : Odd k := by
    rw [Nat.odd_iff]; by_contra h
    have ev : k=2*(k/2) := by omega
    have twice : 2*e=2*(o*(k/2)) := calc
      2*e = o*k := hk
      _ = o*(2*(k/2)) := congrArg (o*·) ev
      _ = _ := by ring
    exact nondiv ⟨k/2,by omega⟩
  have cop : Nat.Coprime 2048 k := (ok.coprime_two_right.pow_right 11).symm
  have big : 2048∣o*k := by
    rw [←hk]
    obtain ⟨b,hb⟩ := index
    exact ⟨b,by omega⟩
  exact (cop.dvd_of_dvd_mul_right big).trans (ZMod.orderOf_dvd_card_sub_one nz)

theorem source_class29 {n q p : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀v,v∈S↔v.Prime ∧ v≠2 ∧ v^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q)
    (pp : p.Prime) (p2 : p≠2) (dp : p∣1+29^n.factorization 29) :
    p∈n.primeFactors ∧ n.factorization p=1 ∧ 6144∣p-1 := by
  have index := exponent29 h spec card m17 v q9 uq
  obtain ⟨pair,rfl,p29,_,_,_,_⟩ := support h spec card m17 v q9 uq
  have pos := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos p29
  have big := order_bound29 pp p2 pos index (by rwa [add_comm] at dp)
  have ppos := pp.two_le
  have lb := Nat.le_of_dvd (show 0<p-1 by omega) big
  have mem := source_mem h p29 pp p2 dp
  have one := simple h spec pair mem p2 (by omega) (by omega)
  have n3 : ¬3∣p := fun d => (show p≠3 by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d).symm
  have n2 : p%3≠2 := fun m => (show p≠5 by omega) (uq p mem m (by rw [one]))
  have m3 : 3∣p-1 := by omega
  exact ⟨mem,one,(show Nat.Coprime 3 2048 by decide).mul_dvd_of_dvd_of_dvd m3 big⟩

end OMA.Fixed1729

/- Verified list of prime witnesses in the finite 29-source table. -/

namespace OMA.Fixed1729.Catalog

open OMA.Fixed1729Lucas



private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p5 : Nat.Prime 5 := by norm_num

private theorem p7 : Nat.Prime 7 := by norm_num

private theorem p11 : Nat.Prime 11 := by norm_num

private theorem p13 : Nat.Prime 13 := by norm_num

private theorem p17 : Nat.Prime 17 := by norm_num

private theorem p19 : Nat.Prime 19 := by norm_num

private theorem p23 : Nat.Prime 23 := by norm_num

private theorem p29 : Nat.Prime 29 := by norm_num

private theorem p31 : Nat.Prime 31 := by norm_num

private theorem p37 : Nat.Prime 37 := by norm_num

private theorem p41 : Nat.Prime 41 := by norm_num

private theorem p43 : Nat.Prime 43 := by norm_num

private theorem p47 : Nat.Prime 47 := by norm_num

private theorem p53 : Nat.Prime 53 := by norm_num

private theorem p59 : Nat.Prime 59 := by norm_num

private theorem p61 : Nat.Prime 61 := by norm_num

private theorem p71 : Nat.Prime 71 := by norm_num

private theorem p73 : Nat.Prime 73 := by norm_num

private theorem p79 : Nat.Prime 79 := by norm_num

private theorem p83 : Nat.Prime 83 := by norm_num

private theorem p89 : Nat.Prime 89 := by norm_num

private theorem p97 : Nat.Prime 97 := by norm_num

private theorem p101 : Nat.Prime 101 := by norm_num

private theorem p103 : Nat.Prime 103 := by norm_num

private theorem p107 : Nat.Prime 107 := by norm_num

private theorem p109 : Nat.Prime 109 := by norm_num

private theorem p113 : Nat.Prime 113 := by norm_num

private theorem p131 : Nat.Prime 131 := by norm_num

private theorem p137 : Nat.Prime 137 := by norm_num

private theorem p139 : Nat.Prime 139 := by norm_num

private theorem p149 : Nat.Prime 149 := by norm_num

private theorem p151 : Nat.Prime 151 := by norm_num

private theorem p163 : Nat.Prime 163 := by norm_num

private theorem p167 : Nat.Prime 167 := by norm_num

private theorem p173 : Nat.Prime 173 := by norm_num

private theorem p179 : Nat.Prime 179 := by norm_num

private theorem p181 : Nat.Prime 181 := by norm_num

private theorem p191 : Nat.Prime 191 := by norm_num

private theorem p193 : Nat.Prime 193 := by norm_num

private theorem p199 : Nat.Prime 199 := by norm_num

private theorem p223 : Nat.Prime 223 := by norm_num

private theorem p227 : Nat.Prime 227 := by norm_num

private theorem p229 : Nat.Prime 229 := by norm_num

private theorem p233 : Nat.Prime 233 := by norm_num

private theorem p239 : Nat.Prime 239 := by norm_num

private theorem p241 : Nat.Prime 241 := by norm_num

private theorem p251 : Nat.Prime 251 := by norm_num

private theorem p257 : Nat.Prime 257 := by norm_num

private theorem p277 : Nat.Prime 277 := by norm_num

private theorem p281 : Nat.Prime 281 := by norm_num

private theorem p347 : Nat.Prime 347 := by norm_num

private theorem p349 : Nat.Prime 349 := by norm_num

private theorem p353 : Nat.Prime 353 := by norm_num

private theorem p359 : Nat.Prime 359 := by norm_num

private theorem p367 : Nat.Prime 367 := by norm_num

private theorem p379 : Nat.Prime 379 := by norm_num

private theorem p383 : Nat.Prime 383 := by norm_num


private theorem p409 : Nat.Prime 409 := by norm_num

private theorem p431 : Nat.Prime 431 := by norm_num

private theorem p439 : Nat.Prime 439 := by norm_num

private theorem p443 : Nat.Prime 443 := by norm_num

private theorem p449 : Nat.Prime 449 := by norm_num

private theorem p461 : Nat.Prime 461 := by norm_num

private theorem p479 : Nat.Prime 479 := by norm_num

private theorem p509 : Nat.Prime 509 := by norm_num

private theorem p563 : Nat.Prime 563 := by norm_num

private theorem p587 : Nat.Prime 587 := by norm_num

private theorem p599 : Nat.Prime 599 := by norm_num

private theorem p709 : Nat.Prime 709 := by norm_num

private theorem p739 : Nat.Prime 739 := by norm_num

private theorem p761 : Nat.Prime 761 := by norm_num

private theorem p811 : Nat.Prime 811 := by norm_num

private theorem p857 : Nat.Prime 857 := by norm_num

private theorem p877 : Nat.Prime 877 := by norm_num

private theorem p967 : Nat.Prime 967 := by norm_num

private theorem p991 : Nat.Prime 991 := by norm_num

private theorem p1039 : Nat.Prime 1039 := by norm_num

private theorem p1109 : Nat.Prime 1109 := by norm_num

private theorem p1129 : Nat.Prime 1129 := by norm_num

private theorem p1231 : Nat.Prime 1231 := by norm_num

private theorem p1399 : Nat.Prime 1399 := by norm_num

private theorem p1483 : Nat.Prime 1483 := by norm_num

private theorem p1609 : Nat.Prime 1609 := by norm_num

private theorem p1759 : Nat.Prime 1759 := by norm_num

private theorem p2027 : Nat.Prime 2027 := by norm_num


private theorem p2393 : Nat.Prime 2393 := by norm_num


private theorem p3137 : Nat.Prime 3137 := by norm_num

private theorem p3361 : Nat.Prime 3361 := by norm_num

private theorem p3691 : Nat.Prime 3691 := by norm_num

private theorem p3739 : Nat.Prime 3739 := by norm_num

private theorem p4241 : Nat.Prime 4241 := by norm_num


private theorem p4337 : Nat.Prime 4337 := by norm_num


private theorem p5503 : Nat.Prime 5503 := by norm_num



private theorem p6271 : Nat.Prime 6271 := by norm_num


private theorem p7207 : Nat.Prime 7207 := by norm_num

private theorem p7451 : Nat.Prime 7451 := by norm_num


private theorem p8017 : Nat.Prime 8017 := by norm_num

private theorem p11863 : Nat.Prime 11863 := by norm_num

private theorem p11941 : Nat.Prime 11941 := by norm_num

private theorem p12149 : Nat.Prime 12149 := by norm_num

private theorem p12527 : Nat.Prime 12527 := by norm_num

private theorem p12547 : Nat.Prime 12547 := by norm_num


private theorem p16069 : Nat.Prime 16069 := by norm_num

private theorem p17551 : Nat.Prime 17551 := by norm_num

private theorem p20983 : Nat.Prime 20983 := by norm_num

private theorem p21943 : Nat.Prime 21943 := by norm_num

private theorem p22811 : Nat.Prime 22811 := by norm_num

private theorem p26731 : Nat.Prime 26731 := by norm_num

private theorem p29527 : Nat.Prime 29527 := by norm_num

private theorem p29803 : Nat.Prime 29803 := by norm_num

private theorem p34019 : Nat.Prime 34019 := by norm_num

private theorem p35381 : Nat.Prime 35381 := by norm_num

private theorem p39239 : Nat.Prime 39239 := by norm_num



private theorem p44839 : Nat.Prime 44839 := by norm_num

private theorem p50417 : Nat.Prime 50417 := by norm_num

private theorem p54751 : Nat.Prime 54751 := by norm_num

private theorem p65777 : Nat.Prime 65777 := by norm_num

private theorem p70573 : Nat.Prime 70573 := by norm_num

private theorem p74167 : Nat.Prime 74167 := by norm_num

private theorem p74719 : Nat.Prime 74719 := by norm_num

private theorem p83449 : Nat.Prime 83449 := by norm_num

private theorem p89527 : Nat.Prime 89527 := by norm_num

private theorem p90353 : Nat.Prime 90353 := by norm_num

private theorem p91243 : Nat.Prime 91243 := by norm_num

private theorem p94903 : Nat.Prime 94903 := by norm_num

private theorem p96497 : Nat.Prime 96497 := by norm_num

private theorem p101377 : Nat.Prime 101377 := by norm_num

private theorem p111799 : Nat.Prime 111799 := by norm_num

private theorem p138157 : Nat.Prime 138157 := by norm_num

private theorem p160453 : Nat.Prime 160453 := by norm_num

private theorem p167863 : Nat.Prime 167863 := by norm_num

private theorem p169951 : Nat.Prime 169951 := by norm_num

private theorem p179441 : Nat.Prime 179441 := by norm_num

private theorem p200671 : Nat.Prime 200671 := by norm_num

private theorem p233911 : Nat.Prime 233911 := by norm_num

private theorem p279991 : Nat.Prime 279991 := by norm_num

private theorem p280817 : Nat.Prime 280817 := by norm_num

private theorem p319489 : Nat.Prime 319489 := by norm_num

private theorem p375223 : Nat.Prime 375223 := by norm_num

private theorem p473089 : Nat.Prime 473089 := by norm_num

private theorem p498103 : Nat.Prime 498103 := by norm_num

private theorem p507589 : Nat.Prime 507589 := by norm_num

private theorem p559813 : Nat.Prime 559813 := by norm_num

private theorem p581047 : Nat.Prime 581047 := by norm_num

private theorem p648631 : Nat.Prime 648631 := by norm_num

private theorem p685057 : Nat.Prime 685057 := by norm_num

private theorem p746497 : Nat.Prime 746497 := by norm_num

private theorem p759223 : Nat.Prime 759223 := by norm_num

private theorem p814081 : Nat.Prime 814081 := by norm_num

private theorem p826807 : Nat.Prime 826807 := by norm_num

private theorem p875521 : Nat.Prime 875521 := by norm_num

private theorem p894391 : Nat.Prime 894391 := by norm_num

private theorem p921601 : Nat.Prime 921601 := by norm_num

private theorem p995329 : Nat.Prime 995329 := by norm_num

private theorem p1053697 : Nat.Prime 1053697 := by norm_num

private theorem p1256449 : Nat.Prime 1256449 := by norm_num

private theorem p1320961 : Nat.Prime 1320961 := by norm_num

private theorem p1376257 : Nat.Prime 1376257 := by norm_num

private theorem p1397761 : Nat.Prime 1397761 := by norm_num

private theorem p1437697 : Nat.Prime 1437697 := by norm_num

private theorem p1563649 : Nat.Prime 1563649 := by norm_num

private theorem p1597441 : Nat.Prime 1597441 := by norm_num

private theorem p1714177 : Nat.Prime 1714177 := by norm_num

private theorem p1794049 : Nat.Prime 1794049 := by norm_num

private theorem p1843201 : Nat.Prime 1843201 := by norm_num

private theorem p2052097 : Nat.Prime 2052097 := by norm_num

private theorem p2147329 : Nat.Prime 2147329 := by norm_num

private theorem p2297857 : Nat.Prime 2297857 := by norm_num

private theorem p2331649 : Nat.Prime 2331649 := by norm_num

private theorem p2350081 : Nat.Prime 2350081 := by norm_num

private theorem p2654209 : Nat.Prime 2654209 := by norm_num

private theorem p2715649 : Nat.Prime 2715649 := by norm_num

private theorem p2761729 : Nat.Prime 2761729 := by norm_num

private theorem p2795521 : Nat.Prime 2795521 := by norm_num

private theorem p2912257 : Nat.Prime 2912257 := by norm_num

private theorem p3038209 : Nat.Prime 3038209 := by norm_num

private theorem p3072001 : Nat.Prime 3072001 := by norm_num

private theorem p3115009 : Nat.Prime 3115009 := by norm_num

private theorem p3127297 : Nat.Prime 3127297 := by norm_num

private theorem p3391489 : Nat.Prime 3391489 := by norm_num

private theorem p3394561 : Nat.Prime 3394561 := by norm_num

private theorem p3445249 : Nat.Prime 3445249 := by norm_num

private theorem p3621889 : Nat.Prime 3621889 := by norm_num

private theorem p3652609 : Nat.Prime 3652609 := by norm_num

private theorem p3870721 : Nat.Prime 3870721 := by norm_num

private theorem p3956737 : Nat.Prime 3956737 := by norm_num

private theorem p4079617 : Nat.Prime 4079617 := by norm_num

private theorem p4263937 : Nat.Prime 4263937 := by norm_num

private theorem p4663297 : Nat.Prime 4663297 := by norm_num

private theorem p4866049 : Nat.Prime 4866049 := by norm_num

private theorem p4924417 : Nat.Prime 4924417 := by norm_num

private theorem p5019649 : Nat.Prime 5019649 := by norm_num

private theorem p5222401 : Nat.Prime 5222401 := by norm_num

private theorem p5246977 : Nat.Prime 5246977 := by norm_num

private theorem p5369857 : Nat.Prime 5369857 := by norm_num

private theorem p5403649 : Nat.Prime 5403649 := by norm_num

private theorem p5523457 : Nat.Prime 5523457 := by norm_num

private theorem p6190081 : Nat.Prime 6190081 := by norm_num

private theorem p6383617 : Nat.Prime 6383617 := by norm_num

private theorem p6537217 : Nat.Prime 6537217 := by norm_num

private theorem p6666241 : Nat.Prime 6666241 := by norm_num

private theorem p6782977 : Nat.Prime 6782977 := by norm_num

private theorem p6789121 : Nat.Prime 6789121 := by norm_num

private theorem p6890497 : Nat.Prime 6890497 := by norm_num

private theorem p7305217 : Nat.Prime 7305217 := by norm_num

private theorem p7342081 : Nat.Prime 7342081 := by norm_num

def listed : List ℕ := [7,11,13,19,23,31,37,41,43,47,53,59,71,73,79,89,97,103,107,109,113,137,139,149,151,163,173,179,181,191,193,199,227,233,239,241,251,257,281,347,349,353,359,367,379,383,409,431,439,443,449,461,479,563,587,599,709,739,761,811,877,967,991,1109,1129,1231,1399,1483,1609,2027,2393,3137,3691,3739,4337,5503,6271,7451,8017,11863,11941,12149,12527,12547,16069,20983,21943,22811,26731,29527,29803,34019,35381,39239,44839,50417,54751,65777,70573,74167,74719,83449,89527,90353,91243,94903,96497,101377,111799,138157,160453,167863,169951,179441,200671,233911,279991,280817,319489,375223,473089,498103,507589,559813,581047,648631,685057,746497,759223,814081,826807,875521,894391,921601,995329,1053697,1256449,1320961,1376257,1397761,1437697,1563649,1597441,1714177,1794049,1843201,2052097,2147329,2297857,2331649,2350081,2654209,2715649,2761729,2795521,2912257,3038209,3072001,3115009,3127297,3391489,3394561,3445249,3621889,3652609,3870721,3956737,4079617,4263937,4663297,4866049,4924417,5019649,5222401,5246977,5369857,5403649,5523457,6190081,6383617,6537217,6666241,6782977,6789121,6890497,7305217,7342081]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem listed_sound : ∀p∈listed,p.Prime := by
  simp only [listed,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨p7,p11,p13,p19,p23,p31,p37,p41,p43,p47,p53,p59,p71,p73,p79,p89,p97,p103,p107,p109,p113,p137,p139,p149,p151,p163,p173,p179,p181,p191,p193,p199,p227,p233,p239,p241,p251,p257,p281,p347,p349,p353,p359,p367,p379,p383,p409,p431,p439,p443,p449,p461,p479,p563,p587,p599,p709,p739,p761,p811,p877,p967,p991,p1109,p1129,p1231,p1399,p1483,p1609,p2027,p2393,p3137,p3691,p3739,p4337,p5503,p6271,p7451,p8017,p11863,p11941,p12149,p12527,p12547,p16069,p20983,p21943,p22811,p26731,p29527,p29803,p34019,p35381,p39239,p44839,p50417,p54751,p65777,p70573,p74167,p74719,p83449,p89527,p90353,p91243,p94903,p96497,p101377,p111799,p138157,p160453,p167863,p169951,p179441,p200671,p233911,p279991,p280817,p319489,p375223,p473089,p498103,p507589,p559813,p581047,p648631,p685057,p746497,p759223,p814081,p826807,p875521,p894391,p921601,p995329,p1053697,p1256449,p1320961,p1376257,p1397761,p1437697,p1563649,p1597441,p1714177,p1794049,p1843201,p2052097,p2147329,p2297857,p2331649,p2350081,p2654209,p2715649,p2761729,p2795521,p2912257,p3038209,p3072001,p3115009,p3127297,p3391489,p3394561,p3445249,p3621889,p3652609,p3870721,p3956737,p4079617,p4263937,p4663297,p4866049,p4924417,p5019649,p5222401,p5246977,p5369857,p5403649,p5523457,p6190081,p6383617,p6537217,p6666241,p6782977,p6789121,p6890497,p7305217,p7342081⟩

end OMA.Fixed1729.Catalog

/- The finite 29-source certificate. Each row exhibits a factor, a period, or
an impossible forced prime path in the source balance. -/
namespace OMA.Fixed1729
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (dvd_two_mul_of_src two_src le_fact_of_sq)

abbrev ordinary (p : ℕ) : Prop := p∉({2,17,29}:Finset ℕ)

structure Rules (F : Finset ℕ) : Prop where
  child : ∀r∈F,ordinary r → ∀c : ℕ,c.Prime → c≠2 → c∣r+1 → c∈F
  red : ∀r∈F,ordinary r → r≠5 → r%3=2 → False
  five : ∀r∈F,ordinary r → 5∣r+1 → False
  square : ∀r∈F,ordinary r → ∀c : ℕ,c.Prime → ordinary c → c*c∣r+1 → False
  distinct : ∀r∈F,ordinary r → ∀s∈F,ordinary s → r≠s → ∀c : ℕ,c.Prime →
    ordinary c → c∣r+1 → c∣s+1 → False

theorem raw_rules {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q) :
    Rules n.primeFactors := by
  obtain ⟨pair,rfl,_,_,five,_,_⟩ := support h spec card m17 v q9 uq
  have pf17 : 17∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans ((spec 17).mp m17).2.2,h.2.ne'⟩
  have first : 5∣1+17^n.factorization 17 := (by decide : 5∣1+17^2).trans
    (one_add_pow_dvd_of_odd_mul (phase17 h spec m17 v))
  have one (p : ℕ) (m : p∈n.primeFactors) (off : ordinary p) : n.factorization p=1 :=
    simple h spec pair m (by rintro rfl; exact off (by decide))
      (by rintro rfl; exact off (by decide)) (by rintro rfl; exact off (by decide))
  have translate (p c : ℕ) (m : p∈n.primeFactors) (off : ordinary p) (d : c∣p+1) :
      c∣1+p^n.factorization p := by rwa [one p m off,pow_one,add_comm]
  have repeated (c : ℕ) (pc : c.Prime) (off : ordinary c) (sq : c*c∣2*n) : False := by
    have c2 : c≠2 := by rintro rfl; exact off (by decide)
    have ge := le_fact_of_sq h.2.ne' pc c2 sq
    have mc := (spec c).mpr ⟨pc,c2,(pc.pow_dvd_iff_le_factorization h.2.ne').mpr ge⟩
    apply off
    rw [pair] at mc
    exact Finset.mem_insert_of_mem mc
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact fun r m o c pc c2 d => source_mem h m pc c2 (translate _ _ m o d)
  · exact fun r m o n5 m3 => n5 (uq r m m3 (by rw [one r m o]))
  · intro r m o d
    have ne : 17≠r := by rintro rfl; exact o (by decide)
    have ge := le_fact_of_sq h.2.ne' (by decide : Nat.Prime 5) (by decide)
      (two_src h pf17 m ne first (translate _ _ m o d))
    omega
  · exact fun r m o c pc oc d => repeated c pc oc (dvd_two_mul_of_src h m (translate _ _ m o d))
  · exact fun r mr or s ms os ne c pc oc d1 d2 => repeated c pc oc
      (two_src h mr ms ne (translate _ _ mr or d1) (translate _ _ ms os d2))

inductive Evidence where
  | tiny
  | factor (divisor : ℕ)
  | period (oddPart : ℕ)
  | red (route : List ℕ)
  | five (route : List ℕ)
  | square (route : List ℕ) (c : ℕ)
  | duplicate (left right : List ℕ) (c : ℕ)

def arrival : ℕ → List ℕ → ℕ
  | p,[] => p
  | _,c::cs => arrival c cs

def routeOk : ℕ → List ℕ → Bool
  | _,[] => true
  | p,c::cs => decide (ordinary p ∧ c∈Catalog.listed ∧ c≠2 ∧ c∣p+1) && routeOk c cs

private theorem arrival_mem {F : Finset ℕ} (ctx : Rules F) {p : ℕ} (m : p∈F)
    {l : List ℕ} (h : routeOk p l=true) : arrival p l∈F := by
  induction l generalizing p with
  | nil => exact m
  | cons c cs ih =>
    simp only [routeOk,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ih (ctx.child p m h.1.1 c (Catalog.listed_sound c h.1.2.1) h.1.2.2.1 h.1.2.2.2) h.2

def rowOk (p : ℕ) : Evidence → Bool
  | .tiny => decide (p<2)
  | .factor d => decide (1<d ∧ d<p ∧ d∣p)
  | .period u => decide (u%2=1 ∧ 1024*u<2^32 ∧ Fixed1729Pow.modPow p 29 32 (1024*u)=1)
  | .red l => routeOk p l && decide (ordinary (arrival p l) ∧ arrival p l≠5 ∧ arrival p l%3=2)
  | .five l => routeOk p l && decide (ordinary (arrival p l) ∧ 5∣arrival p l+1)
  | .square l c => routeOk p l && decide (ordinary (arrival p l) ∧ c∈Catalog.listed ∧ ordinary c ∧ c*c∣arrival p l+1)
  | .duplicate l r c => routeOk p l && routeOk p r && decide (ordinary (arrival p l) ∧ ordinary (arrival p r) ∧
      arrival p l≠arrival p r ∧ c∈Catalog.listed ∧ ordinary c ∧ c∣arrival p l+1 ∧ c∣arrival p r+1)

private theorem period_impossible {p e u : ℕ} (pr : p.Prime) (p2 : p≠2) (de : 1024∣e) (dv : p∣1+29^e)
    (tu : u%2=1) (bound : 1024*u<2^32) (check : Fixed1729Pow.modPow p 29 32 (1024*u)=1) : False := by
  let : Fact p.Prime := ⟨pr⟩
  rw [Fixed1729Pow.modPow_correct _ _ _ _ pr.pos bound] at check
  have pos := pr.two_le
  have mod : 29^(1024*u) ≡ 1 [MOD p] := by
    change 29^(1024*u)%p=1%p
    rwa [Nat.mod_eq_of_lt (by omega : 1<p)]
  have per : (29:ZMod p)^(1024*u)=1 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr mod
  have cv := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at cv
  have neg : (29:ZMod p)^e = -1 := by linear_combination cv
  obtain ⟨k,ek⟩ := de
  have eq := congrArg (fun z : ZMod p => z^u) neg
  change ((29:ZMod p)^e)^u=(-1:ZMod p)^u at eq
  rw [←pow_mul,show e*u=(1024*u)*k by rw [ek];ring,pow_mul,per,one_pow,(Nat.odd_iff.mpr tu).neg_pow,one_pow] at eq
  have two : (2:ZMod p)=0 := by linear_combination eq
  have div := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using two)
  exact p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp div)

private theorem row_absurd {p e : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2)
    (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (r : Evidence) (chk : rowOk p r=true) : False := by
  cases r with
  | tiny => exact (Nat.not_lt.mpr pr.two_le) (of_decide_eq_true chk)
  | factor d =>
    obtain ⟨lo,hi,dv⟩ : 1<d ∧ d<p ∧ d∣p := of_decide_eq_true chk
    rcases (Nat.dvd_prime pr).mp dv with one|same <;> omega
  | period u =>
    obtain ⟨odd,cap,hit⟩ : u%2=1 ∧ 1024*u<2^32 ∧ _ := of_decide_eq_true chk
    exact period_impossible pr p2 de dv odd cap hit
  | red l =>
    simp only [rowOk,Bool.and_eq_true,decide_eq_true_eq] at chk
    exact ctx.red _ (arrival_mem ctx m chk.1) chk.2.1 chk.2.2.1 chk.2.2.2
  | five l =>
    simp only [rowOk,Bool.and_eq_true,decide_eq_true_eq] at chk
    exact ctx.five _ (arrival_mem ctx m chk.1) chk.2.1 chk.2.2
  | square l c =>
    simp only [rowOk,Bool.and_eq_true,decide_eq_true_eq] at chk
    exact ctx.square _ (arrival_mem ctx m chk.1) chk.2.1 c (Catalog.listed_sound _ chk.2.2.1) chk.2.2.2.1 chk.2.2.2.2
  | duplicate l r c =>
    simp only [rowOk,Bool.and_eq_true,decide_eq_true_eq] at chk
    exact ctx.distinct _ (arrival_mem ctx m chk.1.1) chk.2.1 _ (arrival_mem ctx m chk.1.2) chk.2.2.1
      chk.2.2.2.1 c (Catalog.listed_sound _ chk.2.2.2.2.1) chk.2.2.2.2.2.1 chk.2.2.2.2.2.2.1 chk.2.2.2.2.2.2.2

def scans : ℕ → List Evidence → Bool
  | _,[] => true
  | k,r::rs => rowOk (6144*k+1) r && scans (k+1) rs

theorem scan_absurd {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2)
    (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1)
    (start : ℕ) (rows : List Evidence) (chk : scans start rows=true) (lo : start≤k)
    (hi : k < start+rows.length) : False := by
  induction rows generalizing start with
  | nil => simp at hi; omega
  | cons r rows ih =>
    simp only [scans,Bool.and_eq_true] at chk
    by_cases eq : start=k
    · obtain rfl := eq
      exact row_absurd ctx pr p2 m de dv r (pk ▸ chk.1)
    · simp only [List.length_cons] at hi
      exact ih _ chk.2 (by omega) (by omega)

end OMA.Fixed1729

/- Finite local exclusions for part of the 29-source residue class. -/

namespace OMA.Fixed1729.Table
open OMA.Fixed1729


private def rows0 : List Evidence := [
  .tiny,
  .factor 5,
  .five [],
  .five [709],
  .factor 7,
  .factor 31,
  .factor 5,
  .factor 41,
  .factor 13,
  .factor 11,
  .duplicate [991] [] 31,
  .factor 5,
  .factor 17,
  .period 39,
  .red [41],
  .factor 23,
  .factor 5,
  .factor 149,
  .factor 7,
  .factor 107,
  .factor 11,
  .factor 5,
  .factor 29,
  .factor 251,
  .red [4337],
  .factor 7,
  .factor 5,
  .factor 19,
  .factor 71,
  .factor 17,
  .red [23],
  .factor 5,
  .factor 7,
  .red [101377,173],
  .factor 13,
  .factor 359,
  .factor 5,
  .factor 281,
  .factor 23,
  .factor 7,
  .factor 53,
  .factor 5,
  .factor 11,
  .factor 349,
  .red [59],
  .factor 151,
  .factor 5,
  .factor 13
]

private theorem proof0 : scans 0 rows0=true := by decide +kernel

theorem exclude0 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 0≤k) (hi : k<48) : False :=
  scan_absurd ctx pr p2 m de dv pk 0 rows0 proof0 lo hi

private def rows1 : List Evidence := [
  .factor 41,
  .five [109],
  .duplicate [21943,13] [] 7,
  .factor 5,
  .period 39,
  .factor 7,
  .five [19],
  .factor 37,
  .factor 5,
  .factor 67,
  .factor 461,
  .factor 89,
  .factor 7,
  .factor 5,
  .five [],
  .factor 17,
  .factor 11,
  .factor 19,
  .factor 5,
  .factor 7,
  .five [16069],
  .factor 43,
  .red [359],
  .factor 5,
  .factor 277,
  .factor 13,
  .factor 7,
  .factor 11,
  .factor 5,
  .five [],
  .factor 113,
  .factor 61,
  .factor 17,
  .factor 5,
  .factor 127,
  .factor 103,
  .factor 19,
  .factor 367,
  .factor 5,
  .period 261,
  .factor 7,
  .factor 41,
  .factor 379,
  .factor 5,
  .factor 37,
  .factor 53,
  .square [97] 7,
  .factor 7
]

private theorem proof1 : scans 48 rows1=true := by decide +kernel

theorem exclude1 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 48≤k) (hi : k<96) : False :=
  scan_absurd ctx pr p2 m de dv pk 48 rows1 proof1 lo hi

private def rows2 : List Evidence := [
  .factor 5,
  .factor 11,
  .factor 31,
  .factor 13,
  .factor 463,
  .factor 5,
  .factor 7,
  .factor 19,
  .five [319489],
  .factor 167,
  .factor 5,
  .factor 23,
  .factor 11,
  .factor 7,
  .five [37,19],
  .factor 5,
  .factor 13,
  .period 339,
  .factor 17,
  .period 345,
  .factor 5,
  .factor 449,
  .period 177,
  .factor 11,
  .duplicate [13] [] 7,
  .factor 5,
  .factor 19,
  .factor 7,
  .factor 67,
  .factor 13,
  .factor 5,
  .factor 751,
  .red [11],
  .factor 31,
  .factor 7,
  .factor 5,
  .factor 433,
  .period 399,
  .factor 139,
  .factor 211,
  .factor 5,
  .factor 7,
  .factor 13,
  .period 417,
  .factor 59,
  .factor 5,
  .factor 157,
  .period 429
]

private theorem proof2 : scans 96 rows2=true := by decide +kernel

theorem exclude2 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 96≤k) (hi : k<144) : False :=
  scan_absurd ctx pr p2 m de dv pk 96 rows2 proof2 lo hi

private def rows3 : List Evidence := [
  .factor 7,
  .period 435,
  .factor 5,
  .factor 641,
  .factor 17,
  .factor 233,
  .red [11],
  .factor 5,
  .factor 11,
  .factor 23,
  .five [473089],
  .factor 43,
  .factor 5,
  .five [],
  .factor 7,
  .factor 919,
  .factor 19,
  .factor 5,
  .period 243,
  .factor 11,
  .factor 13,
  .factor 7,
  .factor 5,
  .factor 29,
  .five [19],
  .five [74167,73,37,19],
  .factor 47,
  .factor 5,
  .factor 7,
  .period 519,
  .factor 11,
  .five [877,439],
  .factor 5,
  .factor 13,
  .red [41],
  .factor 7,
  .factor 79,
  .factor 5,
  .factor 17,
  .period 549,
  .five [37,19],
  .factor 11,
  .factor 5,
  .factor 193,
  .factor 109,
  .period 567,
  .factor 13,
  .factor 5
]

private theorem proof3 : scans 144 rows3=true := by decide +kernel

theorem exclude3 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 144≤k) (hi : k<192) : False :=
  scan_absurd ctx pr p2 m de dv pk 144 rows3 proof3 lo hi

private def rows4 : List Evidence := [
  .five [],
  .factor 7,
  .red [11],
  .period 585,
  .factor 5,
  .period 591,
  .factor 19,
  .factor 17,
  .factor 7,
  .factor 5,
  .factor 479,
  .factor 13,
  .square [89527] 19,
  .factor 827,
  .factor 5,
  .factor 7,
  .factor 101,
  .factor 127,
  .factor 523,
  .factor 5,
  .factor 41,
  .factor 1009,
  .factor 7,
  .five [199],
  .factor 5,
  .factor 19,
  .factor 11,
  .period 657,
  .factor 439,
  .factor 5,
  .factor 23,
  .red [685057,11],
  .duplicate [1231] [13] 7,
  .factor 29,
  .factor 5,
  .factor 263,
  .factor 7,
  .factor 11,
  .factor 307,
  .factor 5,
  .factor 887,
  .factor 17,
  .period 351,
  .factor 7,
  .factor 5,
  .factor 89,
  .factor 163,
  .factor 431
]

private theorem proof4 : scans 192 rows4=true := by decide +kernel

theorem exclude4 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 192≤k) (hi : k<240) : False :=
  scan_absurd ctx pr p2 m de dv pk 192 rows4 proof4 lo hi

end OMA.Fixed1729.Table

/- Finite local exclusions for part of the 29-source residue class. -/

namespace OMA.Fixed1729.Table
open OMA.Fixed1729


private def rows5 : List Evidence := [
  .factor 11,
  .factor 5,
  .factor 7,
  .five [746497,73,37,19],
  .factor 269,
  .factor 23,
  .factor 5,
  .period 741,
  .factor 389,
  .factor 7,
  .factor 17,
  .factor 5,
  .factor 53,
  .factor 31,
  .factor 29,
  .factor 13,
  .factor 5,
  .five [],
  .factor 59,
  .factor 79,
  .period 195,
  .factor 5,
  .factor 11,
  .factor 7,
  .factor 47,
  .red [814081,59],
  .factor 5,
  .factor 17,
  .factor 13,
  .red [71],
  .factor 7,
  .factor 5,
  .factor 167,
  .factor 11,
  .factor 19,
  .red [443],
  .factor 5,
  .factor 7,
  .period 417,
  .period 837,
  .red [59],
  .factor 5,
  .five [],
  .factor 29,
  .factor 7,
  .square [875521,97] 7,
  .factor 5,
  .factor 179
]

private theorem proof5 : scans 240 rows5=true := by decide +kernel

theorem exclude5 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 240≤k) (hi : k<288) : False :=
  scan_absurd ctx pr p2 m de dv pk 240 rows5 proof5 lo hi

private def rows6 : List Evidence := [
  .square [97] 7,
  .factor 103,
  .factor 83,
  .factor 5,
  .period 219,
  .factor 19,
  .factor 13,
  .factor 11,
  .factor 5,
  .factor 109,
  .factor 7,
  .factor 157,
  .red [921601,11],
  .factor 5,
  .factor 491,
  .factor 1283,
  .factor 113,
  .factor 7,
  .factor 5,
  .factor 13,
  .period 231,
  .factor 101,
  .factor 863,
  .factor 5,
  .factor 7,
  .period 939,
  .factor 23,
  .factor 31,
  .factor 5,
  .factor 11,
  .factor 17,
  .factor 7,
  .factor 13,
  .factor 5,
  .factor 241,
  .factor 61,
  .five [995329],
  .factor 67,
  .factor 5,
  .factor 43,
  .factor 11,
  .red [23],
  .factor 347,
  .factor 5,
  .factor 257,
  .factor 7,
  .red [35381],
  .factor 17
]

private theorem proof6 : scans 288 rows6=true := by decide +kernel

theorem exclude6 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 288≤k) (hi : k<336) : False :=
  scan_absurd ctx pr p2 m de dv pk 288 rows6 proof6 lo hi

private def rows7 : List Evidence := [
  .factor 5,
  .factor 23,
  .factor 79,
  .factor 11,
  .factor 7,
  .factor 5,
  .period 513,
  .red [1053697,251],
  .factor 181,
  .period 1035,
  .factor 5,
  .factor 7,
  .factor 227,
  .factor 277,
  .factor 11,
  .factor 5,
  .factor 17,
  .factor 1013,
  .factor 7,
  .factor 853,
  .factor 5,
  .factor 1291,
  .factor 47,
  .factor 13,
  .factor 23,
  .factor 5,
  .factor 487,
  .factor 593,
  .red [65777],
  .factor 719,
  .factor 5,
  .five [],
  .factor 7,
  .factor 17,
  .factor 29,
  .factor 5,
  .factor 11,
  .factor 83,
  .square [193,97] 7,
  .factor 7,
  .factor 5,
  .factor 31,
  .factor 197,
  .factor 239,
  .factor 193,
  .factor 5,
  .factor 7,
  .factor 11
]

private theorem proof7 : scans 336 rows7=true := by decide +kernel

theorem exclude7 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 336≤k) (hi : k<384) : False :=
  scan_absurd ctx pr p2 m de dv pk 336 rows7 proof7 lo hi

private def rows8 : List Evidence := [
  .factor 61,
  .factor 13,
  .factor 5,
  .five [],
  .factor 19,
  .factor 7,
  .factor 283,
  .factor 5,
  .factor 67,
  .period 1179,
  .factor 11,
  .factor 1499,
  .factor 5,
  .factor 1021,
  .factor 13,
  .factor 29,
  .factor 971,
  .factor 5,
  .five [],
  .factor 7,
  .red [479],
  .factor 11,
  .factor 5,
  .factor 19,
  .factor 31,
  .five [1256449],
  .factor 7,
  .factor 5,
  .factor 139,
  .factor 43,
  .red [11],
  .factor 89,
  .factor 5,
  .factor 7,
  .factor 397,
  .period 1257,
  .factor 17,
  .factor 5,
  .five [],
  .period 1269,
  .factor 7,
  .factor 37,
  .factor 5,
  .factor 11,
  .factor 29,
  .factor 23,
  .five [1320961,199],
  .factor 5
]

private theorem proof8 : scans 384 rows8=true := by decide +kernel

theorem exclude8 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 384≤k) (hi : k<432) : False :=
  scan_absurd ctx pr p2 m de dv pk 384 rows8 proof8 lo hi

end OMA.Fixed1729.Table

/- Finite local exclusions for part of the 29-source residue class. -/

namespace OMA.Fixed1729.Table
open OMA.Fixed1729


private def rows9 : List Evidence := [
  .five [],
  .period 1299,
  .factor 911,
  .factor 59,
  .factor 5,
  .factor 13,
  .factor 7,
  .factor 31,
  .factor 1033,
  .factor 5,
  .five [],
  .five [37,19],
  .factor 73,
  .factor 7,
  .factor 5,
  .factor 107,
  .duplicate [1376257,1231] [1376257,13] 7,
  .factor 11,
  .factor 13,
  .factor 5,
  .factor 7,
  .factor 947,
  .factor 17,
  .red [1397761,5503,43,11],
  .factor 5,
  .factor 29,
  .factor 41,
  .factor 7,
  .factor 11,
  .factor 5,
  .factor 37,
  .factor 13,
  .factor 19,
  .red [41],
  .factor 5,
  .five [],
  .red [1437697,449],
  .factor 379,
  .factor 31,
  .factor 5,
  .factor 1621,
  .factor 7,
  .red [89],
  .factor 23,
  .factor 5,
  .period 1431,
  .red [431],
  .period 1437
]

private theorem proof9 : scans 432 rows9=true := by decide +kernel

theorem exclude9 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 432≤k) (hi : k<480) : False :=
  scan_absurd ctx pr p2 m de dv pk 432 rows9 proof9 lo hi

private def rows10 : List Evidence := [
  .factor 7,
  .factor 5,
  .factor 11,
  .factor 19,
  .factor 173,
  .period 1455,
  .factor 5,
  .factor 7,
  .factor 17,
  .factor 13,
  .factor 263,
  .factor 5,
  .five [],
  .factor 11,
  .factor 7,
  .factor 103,
  .factor 5,
  .five [],
  .factor 23,
  .factor 37,
  .red [90353],
  .factor 5,
  .factor 13,
  .factor 317,
  .factor 11,
  .factor 17,
  .factor 5,
  .five [],
  .factor 7,
  .period 1527,
  .five [19],
  .factor 5,
  .factor 727,
  .factor 269,
  .factor 131,
  .factor 7,
  .factor 5,
  .factor 53,
  .factor 647,
  .factor 461,
  .square [1597441] 11,
  .factor 5,
  .factor 7,
  .factor 577,
  .period 393,
  .factor 71,
  .factor 5,
  .five []
]

private theorem proof10 : scans 480 rows10=true := by decide +kernel

theorem exclude10 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 480≤k) (hi : k<528) : False :=
  scan_absurd ctx pr p2 m de dv pk 480 rows10 proof10 lo hi

private def rows11 : List Evidence := [
  .factor 13,
  .factor 7,
  .factor 113,
  .factor 5,
  .factor 31,
  .duplicate [233911] [] 7,
  .red [96497],
  .factor 137,
  .factor 5,
  .factor 11,
  .period 807,
  .factor 17,
  .factor 19,
  .factor 5,
  .factor 43,
  .factor 7,
  .factor 23,
  .period 1635,
  .factor 5,
  .five [],
  .factor 11,
  .period 1647,
  .factor 7,
  .factor 5,
  .five [],
  .factor 59,
  .factor 13,
  .factor 1301,
  .factor 5,
  .factor 7,
  .red [1714177,50417],
  .factor 11,
  .factor 1579,
  .factor 5,
  .five [],
  .factor 31,
  .factor 7,
  .factor 433,
  .factor 5,
  .factor 13,
  .period 213,
  .factor 1487,
  .factor 11,
  .factor 5,
  .factor 587,
  .factor 17,
  .period 861,
  .factor 79
]

private theorem proof11 : scans 528 rows11=true := by decide +kernel

theorem exclude11 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 528≤k) (hi : k<576) : False :=
  scan_absurd ctx pr p2 m de dv pk 528 rows11 proof11 lo hi

private def rows12 : List Evidence := [
  .factor 5,
  .factor 311,
  .factor 7,
  .period 1737,
  .factor 13,
  .factor 5,
  .factor 1319,
  .red [26731,41],
  .five [1794049],
  .factor 7,
  .factor 5,
  .five [],
  .red [41],
  .factor 257,
  .factor 17,
  .factor 5,
  .factor 7,
  .factor 13,
  .factor 31,
  .period 1785,
  .factor 5,
  .factor 19,
  .factor 103,
  .factor 7,
  .red [1843201,921601,11],
  .factor 5,
  .factor 29,
  .factor 11,
  .factor 373,
  .factor 199,
  .factor 5,
  .factor 17,
  .red [113],
  .factor 271,
  .factor 37,
  .factor 5,
  .factor 59,
  .factor 7,
  .factor 11,
  .factor 233,
  .factor 5,
  .factor 1259,
  .factor 239,
  .factor 13,
  .factor 7,
  .factor 5,
  .factor 41,
  .factor 53
]

private theorem proof12 : scans 576 rows12=true := by decide +kernel

theorem exclude12 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 576≤k) (hi : k<624) : False :=
  scan_absurd ctx pr p2 m de dv pk 576 rows12 proof12 lo hi

end OMA.Fixed1729.Table

/- Finite local exclusions for part of the 29-source residue class. -/

namespace OMA.Fixed1729.Table
open OMA.Fixed1729


private def rows13 : List Evidence := [
  .factor 17,
  .factor 11,
  .factor 5,
  .factor 7,
  .factor 43,
  .factor 97,
  .period 945,
  .factor 5,
  .factor 13,
  .factor 941,
  .factor 7,
  .factor 19,
  .factor 5,
  .factor 389,
  .five [279991,1129],
  .red [163,41],
  .factor 47,
  .factor 5,
  .five [],
  .factor 113,
  .square [241] 11,
  .factor 13,
  .factor 5,
  .factor 11,
  .factor 7,
  .factor 151,
  .red [29803,7451],
  .factor 5,
  .five [],
  .period 1959,
  .factor 19,
  .factor 7,
  .factor 5,
  .factor 173,
  .factor 11,
  .factor 23,
  .factor 29,
  .factor 5,
  .factor 7,
  .factor 41,
  .red [257],
  .period 1995,
  .factor 5,
  .factor 71,
  .red [2052097,35381],
  .factor 7,
  .factor 431,
  .factor 5
]

private theorem proof13 : scans 624 rows13=true := by decide +kernel

theorem exclude13 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 624≤k) (hi : k<672) : False :=
  scan_absurd ctx pr p2 m de dv pk 624 rows13 proof13 lo hi

private def rows14 : List Evidence := [
  .factor 137,
  .factor 19,
  .red [23],
  .factor 17,
  .factor 5,
  .factor 347,
  .red [11],
  .duplicate [160453] [13] 7,
  .factor 11,
  .factor 5,
  .factor 23,
  .factor 7,
  .factor 13,
  .period 2055,
  .factor 5,
  .factor 31,
  .factor 557,
  .factor 29,
  .factor 7,
  .factor 5,
  .factor 17,
  .factor 1061,
  .period 1041,
  .period 2085,
  .factor 5,
  .factor 7,
  .factor 223,
  .five [2147329],
  .red [11],
  .factor 5,
  .factor 11,
  .five [109],
  .factor 7,
  .factor 23,
  .factor 5,
  .factor 1613,
  .factor 1553,
  .factor 17,
  .factor 13,
  .factor 5,
  .factor 1307,
  .factor 11,
  .factor 43,
  .factor 1381,
  .factor 5,
  .factor 127,
  .factor 7,
  .period 2157
]

private theorem proof14 : scans 672 rows14=true := by decide +kernel

theorem exclude14 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 672≤k) (hi : k<720) : False :=
  scan_absurd ctx pr p2 m de dv pk 672 rows14 proof14 lo hi

private def rows15 : List Evidence := [
  .red [23],
  .factor 5,
  .five [],
  .factor 13,
  .factor 11,
  .factor 7,
  .factor 5,
  .factor 67,
  .factor 23,
  .factor 53,
  .factor 19,
  .factor 5,
  .factor 7,
  .factor 79,
  .factor 47,
  .factor 11,
  .factor 5,
  .factor 1213,
  .factor 71,
  .factor 7,
  .factor 2027,
  .factor 5,
  .factor 383,
  .factor 17,
  .factor 1187,
  .factor 41,
  .factor 5,
  .factor 29,
  .square [2297857,193,97] 7,
  .factor 13,
  .factor 61,
  .factor 5,
  .five [],
  .factor 7,
  .five [74719],
  .red [11],
  .factor 5,
  .factor 11,
  .factor 37,
  .five [2331649],
  .factor 7,
  .factor 5,
  .factor 13,
  .period 2289,
  .red [233],
  .red [2350081,167863,20983,43,11],
  .factor 5,
  .factor 7
]

private theorem proof15 : scans 720 rows15=true := by decide +kernel

theorem exclude15 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 720≤k) (hi : k<768) : False :=
  scan_absurd ctx pr p2 m de dv pk 720 rows15 proof15 lo hi

private def rows16 : List Evidence := [
  .factor 11,
  .factor 743,
  .factor 157,
  .factor 5,
  .factor 197,
  .factor 167,
  .factor 7,
  .factor 13,
  .factor 5,
  .factor 17,
  .duplicate [811] [] 7,
  .factor 11,
  .factor 31,
  .factor 5,
  .factor 53,
  .period 2349,
  .five [349],
  .factor 1109,
  .factor 5,
  .factor 19,
  .factor 7,
  .factor 59,
  .factor 11,
  .factor 5,
  .five [],
  .factor 491,
  .factor 17,
  .factor 7,
  .factor 5,
  .factor 23,
  .period 1197,
  .period 2397,
  .factor 43,
  .factor 5,
  .factor 7,
  .square [967] 11,
  .factor 103,
  .factor 29,
  .factor 5,
  .five [],
  .factor 1867,
  .factor 7,
  .factor 421,
  .factor 5,
  .factor 11,
  .five [37,19],
  .factor 13,
  .factor 397
]

private theorem proof16 : scans 768 rows16=true := by decide +kernel

theorem exclude16 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 768≤k) (hi : k<816) : False :=
  scan_absurd ctx pr p2 m de dv pk 768 rows16 proof16 lo hi

private def rows17 : List Evidence := [
  .factor 5,
  .five [],
  .factor 1429,
  .factor 367,
  .factor 23,
  .factor 5,
  .five [],
  .factor 7,
  .factor 179,
  .factor 19,
  .factor 5,
  .factor 13,
  .factor 17,
  .factor 139,
  .factor 7,
  .factor 5,
  .factor 37,
  .period 2499,
  .factor 11,
  .factor 53,
  .factor 5,
  .factor 7,
  .factor 1811,
  .period 2517,
  .factor 13,
  .factor 5,
  .factor 31,
  .factor 23,
  .factor 7,
  .factor 11,
  .factor 5,
  .period 2541,
  .factor 59,
  .factor 487,
  .square [70573] 71,
  .factor 5,
  .five [],
  .factor 13,
  .red [11],
  .red [375223,89],
  .factor 5,
  .factor 239,
  .factor 7,
  .factor 1171,
  .factor 89,
  .factor 5,
  .factor 17,
  .factor 19
]

private theorem proof17 : scans 816 rows17=true := by decide +kernel

theorem exclude17 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 816≤k) (hi : k<864) : False :=
  scan_absurd ctx pr p2 m de dv pk 816 rows17 proof17 lo hi

end OMA.Fixed1729.Table

/- Finite local exclusions for part of the 29-source residue class. -/

namespace OMA.Fixed1729.Table
open OMA.Fixed1729


private def rows18 : List Evidence := [
  .five [2654209],
  .factor 7,
  .factor 5,
  .factor 11,
  .factor 41,
  .factor 37,
  .red [59],
  .factor 5,
  .factor 7,
  .factor 31,
  .red [12149],
  .factor 47,
  .factor 5,
  .five [],
  .factor 11,
  .factor 7,
  .factor 71,
  .factor 5,
  .factor 19,
  .period 2649,
  .five [2715649],
  .factor 967,
  .factor 5,
  .factor 181,
  .factor 53,
  .factor 11,
  .factor 163,
  .factor 5,
  .factor 13,
  .factor 7,
  .red [107],
  .factor 2333,
  .factor 5,
  .period 2691,
  .period 1347,
  .period 2697,
  .factor 7,
  .factor 5,
  .factor 467,
  .factor 277,
  .factor 31,
  .factor 13,
  .factor 5,
  .factor 7,
  .red [71],
  .factor 41,
  .red [2795521,1397761,5503,43,11],
  .factor 5
]

private theorem proof18 : scans 864 rows18=true := by decide +kernel

theorem exclude18 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 864≤k) (hi : k<912) : False :=
  scan_absurd ctx pr p2 m de dv pk 864 rows18 proof18 lo hi

private def rows19 : List Evidence := [
  .factor 23,
  .factor 17,
  .factor 7,
  .factor 101,
  .factor 5,
  .period 2751,
  .factor 13,
  .factor 509,
  .factor 19,
  .factor 5,
  .factor 11,
  .factor 457,
  .five [37,19],
  .factor 1289,
  .factor 5,
  .factor 157,
  .factor 7,
  .factor 43,
  .factor 17,
  .factor 5,
  .five [],
  .factor 11,
  .period 1401,
  .factor 7,
  .factor 5,
  .factor 1153,
  .five [379],
  .factor 19,
  .factor 167,
  .factor 5,
  .factor 7,
  .factor 37,
  .factor 11,
  .period 2835,
  .factor 5,
  .factor 17,
  .red [2912257,89],
  .factor 7,
  .factor 29,
  .factor 5,
  .five [],
  .red [11],
  .factor 83,
  .factor 11,
  .factor 5,
  .factor 13,
  .factor 19,
  .factor 193
]

private theorem proof19 : scans 912 rows19=true := by decide +kernel

theorem exclude19 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 912≤k) (hi : k<960) : False :=
  scan_absurd ctx pr p2 m de dv pk 912 rows19 proof19 lo hi

private def rows20 : List Evidence := [
  .factor 521,
  .factor 5,
  .five [],
  .factor 7,
  .factor 17,
  .five [1399],
  .factor 5,
  .five [],
  .factor 139,
  .factor 47,
  .factor 7,
  .factor 5,
  .factor 43,
  .factor 617,
  .period 1461,
  .period 2925,
  .factor 5,
  .factor 7,
  .period 1467,
  .factor 29,
  .factor 37,
  .factor 5,
  .factor 107,
  .factor 13,
  .factor 7,
  .factor 1019,
  .factor 5,
  .five [],
  .factor 11,
  .five [3038209],
  .duplicate [29527,3691] [103] 13,
  .factor 5,
  .factor 761,
  .red [179441],
  .factor 53,
  .factor 67,
  .factor 5,
  .factor 31,
  .factor 7,
  .factor 11,
  .red [3072001,90353],
  .factor 5,
  .five [],
  .factor 173,
  .factor 23,
  .factor 7,
  .factor 5,
  .factor 613
]

private theorem proof20 : scans 960 rows20=true := by decide +kernel

theorem exclude20 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 960≤k) (hi : k<1008) : False :=
  scan_absurd ctx pr p2 m de dv pk 960 rows20 proof20 lo hi

private def rows21 : List Evidence := [
  .factor 29,
  .factor 13,
  .factor 11,
  .factor 5,
  .factor 7,
  .period 3039,
  .five [3115009],
  .factor 17,
  .factor 5,
  .factor 37,
  .five [3127297,1563649],
  .factor 7,
  .factor 787,
  .factor 5,
  .factor 13,
  .five [19],
  .factor 347,
  .factor 59,
  .factor 5,
  .factor 23,
  .factor 31,
  .factor 227,
  .factor 2081,
  .factor 5,
  .factor 11,
  .factor 7,
  .factor 19,
  .factor 13,
  .factor 5,
  .factor 29,
  .factor 89,
  .red [41],
  .factor 7,
  .factor 5,
  .five [],
  .factor 11,
  .factor 569,
  .factor 241,
  .factor 5,
  .factor 7,
  .factor 13,
  .factor 17,
  .factor 23,
  .factor 5,
  .five [],
  .factor 19,
  .factor 7,
  .factor 61
]

private theorem proof21 : scans 1008 rows21=true := by decide +kernel

theorem exclude21 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 1008≤k) (hi : k<1056) : False :=
  scan_absurd ctx pr p2 m de dv pk 1008 rows21 proof21 lo hi

end OMA.Fixed1729.Table

/- Finite local exclusions for part of the 29-source residue class. -/

namespace OMA.Fixed1729.Table
open OMA.Fixed1729


private def rows22 : List Evidence := [
  .factor 5,
  .period 3171,
  .factor 43,
  .factor 31,
  .factor 109,
  .factor 5,
  .factor 67,
  .factor 47,
  .square [97] 7,
  .factor 11,
  .factor 5,
  .period 3201,
  .factor 7,
  .five [1609],
  .red [137],
  .factor 5,
  .factor 19,
  .factor 23,
  .factor 13,
  .factor 7,
  .factor 5,
  .factor 997,
  .factor 919,
  .period 3237,
  .five [19],
  .factor 5,
  .factor 7,
  .factor 17,
  .factor 59,
  .red [11],
  .factor 5,
  .factor 11,
  .red [23],
  .factor 7,
  .factor 31,
  .factor 5,
  .factor 2473,
  .factor 71,
  .factor 1877,
  .factor 29,
  .factor 5,
  .five [],
  .factor 11,
  .period 3297,
  .factor 13,
  .factor 5,
  .factor 151,
  .factor 7
]

private theorem proof22 : scans 1056 rows22=true := by decide +kernel

theorem exclude22 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 1056≤k) (hi : k<1104) : False :=
  scan_absurd ctx pr p2 m de dv pk 1056 rows22 proof22 lo hi

private def rows23 : List Evidence := [
  .five [3391489],
  .red [3394561,54751,59],
  .factor 5,
  .factor 139,
  .factor 1693,
  .factor 11,
  .factor 7,
  .factor 5,
  .factor 359,
  .factor 13,
  .factor 41,
  .factor 1117,
  .factor 5,
  .factor 7,
  .factor 1847,
  .factor 23,
  .factor 11,
  .factor 5,
  .factor 661,
  .factor 1667,
  .factor 7,
  .factor 383,
  .factor 5,
  .factor 89,
  .factor 37,
  .factor 19,
  .five [8017,19],
  .factor 5,
  .five [],
  .period 3399,
  .factor 17,
  .five [498103,19],
  .factor 5,
  .factor 317,
  .factor 7,
  .factor 13,
  .factor 191,
  .factor 5,
  .factor 11,
  .factor 59,
  .factor 43,
  .factor 7,
  .factor 5,
  .period 3441,
  .factor 19,
  .factor 563,
  .five [79],
  .factor 5
]

private theorem proof23 : scans 1104 rows23=true := by decide +kernel

theorem exclude23 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 1104≤k) (hi : k<1152) : False :=
  scan_absurd ctx pr p2 m de dv pk 1104 rows23 proof23 lo hi

private def rows24 : List Evidence := [
  .factor 7,
  .factor 11,
  .period 1731,
  .factor 41,
  .factor 5,
  .factor 47,
  .period 1737,
  .factor 7,
  .factor 479,
  .factor 5,
  .five [],
  .square [] 7,
  .factor 11,
  .factor 13,
  .factor 5,
  .factor 19,
  .factor 17,
  .factor 109,
  .duplicate [11941] [] 7,
  .factor 5,
  .five [],
  .factor 7,
  .factor 73,
  .factor 11,
  .factor 5,
  .factor 61,
  .factor 13,
  .five [3621889],
  .factor 7,
  .factor 5,
  .factor 29,
  .factor 31,
  .factor 823,
  .factor 17,
  .factor 5,
  .factor 7,
  .factor 23,
  .period 3567,
  .factor 211,
  .factor 5,
  .factor 229,
  .red [53],
  .factor 7,
  .period 3585,
  .factor 5,
  .factor 11,
  .red [281],
  .factor 311
]

private theorem proof24 : scans 1152 rows24=true := by decide +kernel

theorem exclude24 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 1152≤k) (hi : k<1200) : False :=
  scan_absurd ctx pr p2 m de dv pk 1152 rows24 proof24 lo hi

private def rows25 : List Evidence := [
  .factor 811,
  .factor 5,
  .factor 17,
  .factor 83,
  .factor 13,
  .factor 19,
  .factor 5,
  .factor 79,
  .factor 7,
  .factor 149,
  .five [199],
  .factor 5,
  .factor 397,
  .five [19],
  .factor 31,
  .factor 7,
  .factor 5,
  .factor 13,
  .factor 101,
  .factor 11,
  .factor 137,
  .factor 5,
  .factor 7,
  .red [761],
  .factor 19,
  .factor 127,
  .factor 5,
  .factor 379,
  .square [] 11,
  .factor 7,
  .factor 11,
  .factor 5,
  .five [],
  .factor 599,
  .factor 23,
  .factor 71,
  .factor 5,
  .factor 41,
  .factor 61,
  .factor 37,
  .factor 29,
  .factor 5,
  .five [],
  .factor 7,
  .red [41],
  .factor 31,
  .factor 5,
  .factor 73
]

private theorem proof25 : scans 1200 rows25=true := by decide +kernel

theorem exclude25 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 1200≤k) (hi : k<1248) : False :=
  scan_absurd ctx pr p2 m de dv pk 1200 rows25 proof25 lo hi

end OMA.Fixed1729.Table

/- Finite local exclusions for part of the 29-source residue class. -/

namespace OMA.Fixed1729.Table
open OMA.Fixed1729


private def rows26 : List Evidence := [
  .five [109],
  .factor 181,
  .factor 7,
  .factor 5,
  .factor 11,
  .factor 17,
  .red [353],
  .factor 607,
  .factor 5,
  .factor 7,
  .square [97] 7,
  .factor 53,
  .red [3870721,149],
  .factor 5,
  .factor 19,
  .factor 11,
  .factor 7,
  .factor 1181,
  .factor 5,
  .factor 541,
  .red [599],
  .factor 13,
  .factor 17,
  .factor 5,
  .five [],
  .factor 43,
  .factor 11,
  .period 3825,
  .factor 5,
  .five [],
  .factor 7,
  .factor 263,
  .factor 23,
  .factor 5,
  .factor 13,
  .red [11],
  .factor 491,
  .factor 7,
  .factor 5,
  .factor 17,
  .square [3956737,241] 11,
  .period 3867,
  .square [] 13,
  .factor 5,
  .factor 7,
  .period 3879,
  .factor 2441,
  .factor 13
]

private theorem proof26 : scans 1248 rows26=true := by decide +kernel

theorem exclude26 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 1248≤k) (hi : k<1296) : False :=
  scan_absurd ctx pr p2 m de dv pk 1248 rows26 proof26 lo hi

private def rows27 : List Evidence := [
  .factor 5,
  .period 3891,
  .factor 29,
  .factor 7,
  .factor 19,
  .factor 5,
  .factor 797,
  .factor 23,
  .factor 17,
  .factor 89,
  .factor 5,
  .factor 11,
  .factor 13,
  .factor 2707,
  .factor 1129,
  .factor 5,
  .factor 53,
  .factor 7,
  .factor 233,
  .factor 1163,
  .factor 5,
  .factor 1051,
  .factor 11,
  .factor 19,
  .factor 7,
  .factor 5,
  .five [],
  .period 3969,
  .duplicate [581047,13] [] 7,
  .factor 1637,
  .factor 5,
  .factor 7,
  .red [4079617,257],
  .factor 11,
  .factor 67,
  .factor 5,
  .five [],
  .factor 353,
  .factor 7,
  .factor 239,
  .factor 5,
  .five [],
  .factor 17,
  .factor 1609,
  .factor 11,
  .factor 5,
  .five [],
  .factor 1231
]

private theorem proof27 : scans 1296 rows27=true := by decide +kernel

theorem exclude27 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 1296≤k) (hi : k<1344) : False :=
  scan_absurd ctx pr p2 m de dv pk 1296 rows27 proof27 lo hi

private def rows28 : List Evidence := [
  .red [137],
  .factor 47,
  .factor 5,
  .factor 13,
  .factor 7,
  .factor 23,
  .factor 37,
  .factor 5,
  .factor 127,
  .factor 1433,
  .red [347],
  .factor 7,
  .factor 5,
  .factor 19,
  .factor 149,
  .factor 43,
  .factor 13,
  .factor 5,
  .factor 7,
  .factor 197,
  .square [] 23,
  .factor 53,
  .factor 5,
  .factor 223,
  .five [37,19],
  .factor 7,
  .factor 1097,
  .factor 5,
  .factor 17,
  .factor 11,
  .red [47],
  .factor 1511,
  .factor 5,
  .factor 71,
  .red [2393],
  .factor 59,
  .factor 457,
  .factor 5,
  .factor 1217,
  .factor 7,
  .factor 11,
  .factor 29,
  .factor 5,
  .factor 37,
  .five [4263937,151,19],
  .factor 17,
  .factor 7,
  .factor 5
]

private theorem proof28 : scans 1344 rows28=true := by decide +kernel

theorem exclude28 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 1344≤k) (hi : k<1392) : False :=
  scan_absurd ctx pr p2 m de dv pk 1344 rows28 proof28 lo hi

private def rows29 : List Evidence := [
  .factor 47,
  .factor 73,
  .factor 89,
  .factor 11,
  .factor 5,
  .factor 7,
  .factor 157,
  .factor 13,
  .factor 31,
  .factor 5,
  .factor 43,
  .factor 877,
  .factor 7,
  .factor 97,
  .factor 5,
  .period 4221,
  .square [] 7,
  .period 4227,
  .factor 107,
  .factor 5,
  .factor 13,
  .period 4239,
  .factor 19,
  .factor 389,
  .factor 5,
  .factor 11,
  .factor 7,
  .factor 701,
  .factor 101,
  .factor 5,
  .factor 103,
  .factor 17,
  .factor 37,
  .factor 7,
  .factor 5,
  .factor 1327,
  .factor 11,
  .factor 641,
  .factor 181,
  .factor 5,
  .factor 7,
  .factor 19,
  .factor 113,
  .red [257],
  .factor 5,
  .period 4311,
  .factor 13,
  .factor 7
]

private theorem proof29 : scans 1392 rows29=true := by decide +kernel

theorem exclude29 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 1392≤k) (hi : k<1440) : False :=
  scan_absurd ctx pr p2 m de dv pk 1392 rows29 proof29 lo hi

private def rows30 : List Evidence := [
  .factor 17,
  .factor 5,
  .factor 41,
  .factor 29,
  .factor 79,
  .factor 43,
  .factor 5,
  .factor 1303,
  .factor 71,
  .period 4347,
  .factor 11,
  .factor 5,
  .factor 19,
  .factor 7,
  .factor 317,
  .red [1231,11],
  .factor 5,
  .factor 17,
  .factor 307,
  .period 4377,
  .factor 7,
  .factor 5,
  .factor 31,
  .factor 1427,
  .factor 13,
  .period 4395,
  .factor 5,
  .factor 7,
  .red [47],
  .red [179],
  .square [] 11,
  .factor 5,
  .factor 11,
  .factor 1033,
  .factor 7,
  .red [239],
  .factor 5,
  .factor 13,
  .red [648631,89],
  .factor 127,
  .red [2027],
  .factor 5,
  .factor 61,
  .factor 11,
  .red [383],
  .period 4455,
  .factor 5,
  .factor 23
]

private theorem proof30 : scans 1440 rows30=true := by decide +kernel

theorem exclude30 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 1440≤k) (hi : k<1488) : False :=
  scan_absurd ctx pr p2 m de dv pk 1440 rows30 proof30 lo hi

end OMA.Fixed1729.Table

/- Finite local exclusions for part of the 29-source residue class. -/

namespace OMA.Fixed1729.Table
open OMA.Fixed1729


private def rows31 : List Evidence := [
  .factor 7,
  .factor 463,
  .factor 13,
  .factor 5,
  .five [],
  .factor 31,
  .factor 11,
  .factor 7,
  .factor 5,
  .factor 59,
  .factor 37,
  .red [461],
  .factor 677,
  .factor 5,
  .factor 7,
  .factor 13,
  .factor 1787,
  .factor 11,
  .factor 5,
  .factor 149,
  .factor 17,
  .factor 7,
  .factor 23,
  .factor 5,
  .factor 743,
  .factor 2689,
  .factor 977,
  .red [47],
  .factor 5,
  .factor 107,
  .five [4663297,2331649],
  .factor 71,
  .red [39239],
  .factor 5,
  .factor 173,
  .factor 7,
  .factor 31,
  .factor 17,
  .factor 5,
  .factor 11,
  .factor 19,
  .factor 13,
  .factor 7,
  .factor 5,
  .factor 431,
  .factor 23,
  .factor 1993,
  .factor 37
]

private theorem proof31 : scans 1488 rows31=true := by decide +kernel

theorem exclude31 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 1488≤k) (hi : k<1536) : False :=
  scan_absurd ctx pr p2 m de dv pk 1488 rows31 proof31 lo hi

private def rows32 : List Evidence := [
  .factor 5,
  .factor 7,
  .factor 11,
  .factor 73,
  .factor 179,
  .factor 5,
  .factor 13,
  .factor 61,
  .factor 7,
  .factor 409,
  .factor 5,
  .factor 19,
  .factor 1759,
  .factor 11,
  .factor 331,
  .factor 5,
  .factor 1933,
  .factor 367,
  .red [280817],
  .factor 13,
  .factor 5,
  .factor 757,
  .factor 7,
  .factor 17,
  .factor 11,
  .factor 5,
  .factor 131,
  .factor 929,
  .factor 739,
  .factor 7,
  .factor 5,
  .five [],
  .factor 13,
  .red [11],
  .red [1109],
  .factor 5,
  .factor 7,
  .factor 1447,
  .factor 43,
  .period 4725,
  .factor 5,
  .factor 53,
  .red [59],
  .factor 7,
  .factor 47,
  .factor 5,
  .factor 11,
  .period 4749
]

private theorem proof32 : scans 1536 rows32=true := by decide +kernel

theorem exclude32 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 1536≤k) (hi : k<1584) : False :=
  scan_absurd ctx pr p2 m de dv pk 1536 rows32 proof32 lo hi

private def rows33 : List Evidence := [
  .five [4866049],
  .factor 19,
  .factor 5,
  .period 4761,
  .factor 29,
  .factor 269,
  .factor 71,
  .factor 5,
  .five [],
  .factor 7,
  .factor 13,
  .period 4785,
  .factor 5,
  .period 4791,
  .factor 67,
  .factor 97,
  .factor 7,
  .factor 5,
  .factor 23,
  .red [4924417,71],
  .factor 11,
  .factor 109,
  .factor 5,
  .factor 7,
  .factor 167,
  .factor 37,
  .factor 17,
  .factor 5,
  .factor 73,
  .factor 569,
  .factor 7,
  .factor 11,
  .factor 5,
  .factor 29,
  .factor 83,
  .factor 1087,
  .factor 13,
  .factor 5,
  .factor 101,
  .factor 19,
  .factor 107,
  .factor 23,
  .factor 5,
  .factor 17,
  .factor 7,
  .factor 751,
  .factor 53,
  .factor 5
]

private theorem proof33 : scans 1584 rows33=true := by decide +kernel

theorem exclude33 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 1584≤k) (hi : k<1632) : False :=
  scan_absurd ctx pr p2 m de dv pk 1584 rows33 proof33 lo hi

private def rows34 : List Evidence := [
  .five [],
  .factor 13,
  .five [5019649],
  .factor 7,
  .factor 5,
  .factor 11,
  .red [367,23],
  .factor 479,
  .red [23],
  .factor 5,
  .factor 7,
  .red [107],
  .factor 17,
  .period 4935,
  .factor 5,
  .factor 41,
  .factor 11,
  .factor 7,
  .factor 229,
  .factor 5,
  .factor 421,
  .period 4959,
  .red [41],
  .factor 809,
  .factor 5,
  .five [],
  .five [139],
  .factor 11,
  .factor 43,
  .factor 5,
  .factor 2803,
  .factor 7,
  .duplicate [138157] [] 37,
  .factor 61,
  .factor 5,
  .five [],
  .factor 907,
  .factor 1597,
  .factor 7,
  .factor 5,
  .factor 13,
  .red [149],
  .factor 47,
  .factor 29,
  .factor 5,
  .factor 7,
  .factor 17,
  .factor 31
]

private theorem proof34 : scans 1632 rows34=true := by decide +kernel

theorem exclude34 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 1632≤k) (hi : k<1680) : False :=
  scan_absurd ctx pr p2 m de dv pk 1632 rows34 proof34 lo hi

end OMA.Fixed1729.Table

/- Finite local exclusions for part of the 29-source residue class. -/

namespace OMA.Fixed1729.Table
open OMA.Fixed1729


private def rows35 : List Evidence := [
  .factor 19,
  .factor 5,
  .five [],
  .factor 37,
  .factor 7,
  .factor 13,
  .factor 5,
  .factor 1489,
  .factor 41,
  .factor 953,
  .red [11],
  .factor 5,
  .factor 11,
  .factor 131,
  .factor 23,
  .factor 17,
  .factor 5,
  .period 5091,
  .factor 7,
  .factor 19,
  .square [5222401,70573] 71,
  .factor 5,
  .five [],
  .factor 11,
  .factor 29,
  .factor 7,
  .factor 5,
  .five [],
  .red [5246977,11],
  .factor 619,
  .factor 31,
  .factor 5,
  .factor 7,
  .factor 191,
  .factor 11,
  .red [169951,47],
  .factor 5,
  .factor 23,
  .factor 19,
  .factor 7,
  .factor 37,
  .factor 5,
  .five [],
  .factor 101,
  .factor 13,
  .factor 11,
  .factor 5,
  .period 5181
]

private theorem proof35 : scans 1680 rows35=true := by decide +kernel

theorem exclude35 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 1680≤k) (hi : k<1728) : False :=
  scan_absurd ctx pr p2 m de dv pk 1680 rows35 proof35 lo hi

private def rows36 : List Evidence := [
  .factor 1523,
  .factor 17,
  .duplicate [759223,94903,11863,1483] [] 7,
  .factor 5,
  .factor 67,
  .factor 7,
  .factor 277,
  .factor 313,
  .factor 5,
  .factor 13,
  .period 2607,
  .period 5217,
  .factor 7,
  .factor 5,
  .five [],
  .square [97] 7,
  .red [12547,3137],
  .factor 1123,
  .factor 5,
  .factor 7,
  .red [5369857,12149],
  .factor 1997,
  .factor 13,
  .factor 5,
  .factor 2143,
  .factor 761,
  .factor 7,
  .period 5265,
  .factor 5,
  .factor 37,
  .factor 11,
  .five [5403649],
  .factor 79,
  .factor 5,
  .factor 29,
  .factor 13,
  .five [19],
  .factor 307,
  .factor 5,
  .factor 3271,
  .factor 7,
  .factor 11,
  .factor 41,
  .factor 5,
  .factor 31,
  .factor 113,
  .factor 709,
  .factor 7
]

private theorem proof36 : scans 1728 rows36=true := by decide +kernel

theorem exclude36 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 1728≤k) (hi : k<1776) : False :=
  scan_absurd ctx pr p2 m de dv pk 1728 rows36 proof36 lo hi

private def rows37 : List Evidence := [
  .factor 5,
  .five [],
  .period 2667,
  .factor 523,
  .factor 11,
  .factor 5,
  .factor 7,
  .factor 661,
  .factor 83,
  .period 5355,
  .factor 5,
  .factor 61,
  .factor 349,
  .factor 7,
  .period 2685,
  .factor 5,
  .factor 59,
  .factor 97,
  .factor 19,
  .period 5385,
  .factor 5,
  .factor 17,
  .five [5523457,2761729],
  .factor 67,
  .square [] 7,
  .factor 5,
  .factor 11,
  .factor 7,
  .factor 389,
  .factor 149,
  .factor 5,
  .factor 787,
  .factor 541,
  .factor 23,
  .factor 7,
  .factor 5,
  .factor 647,
  .factor 11,
  .factor 17,
  .factor 13,
  .factor 5,
  .factor 7,
  .red [41],
  .period 5457,
  .factor 29,
  .factor 5,
  .factor 2731,
  .factor 109
]

private theorem proof37 : scans 1776 rows37=true := by decide +kernel

theorem exclude37 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 1776≤k) (hi : k<1824) : False :=
  scan_absurd ctx pr p2 m de dv pk 1776 rows37 proof37 lo hi

private def rows38 : List Evidence := [
  .factor 7,
  .factor 1453,
  .factor 5,
  .period 5481,
  .factor 13,
  .factor 1669,
  .factor 359,
  .factor 5,
  .factor 19,
  .period 5499,
  .factor 31,
  .factor 11,
  .factor 5,
  .factor 457,
  .factor 7,
  .factor 79,
  .five [19],
  .factor 5,
  .factor 53,
  .period 5529,
  .factor 1949,
  .factor 7,
  .factor 5,
  .five [],
  .factor 17,
  .factor 29,
  .factor 2293,
  .factor 5,
  .factor 7,
  .period 5559,
  .factor 13,
  .factor 23,
  .factor 5,
  .factor 11,
  .factor 269,
  .factor 7,
  .factor 127,
  .factor 5,
  .factor 47,
  .five [409],
  .factor 433,
  .factor 17,
  .factor 5,
  .factor 13,
  .factor 11,
  .factor 157,
  .factor 19,
  .factor 5
]

private theorem proof38 : scans 1824 rows38=true := by decide +kernel

theorem exclude38 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 1824≤k) (hi : k<1872) : False :=
  scan_absurd ctx pr p2 m de dv pk 1824 rows38 proof38 lo hi

end OMA.Fixed1729.Table

/- Finite local exclusions for part of the 29-source residue class. -/

namespace OMA.Fixed1729.Table
open OMA.Fixed1729


private def rows39 : List Evidence := [
  .period 351,
  .factor 7,
  .factor 71,
  .factor 43,
  .factor 5,
  .factor 733,
  .factor 23,
  .factor 11,
  .factor 7,
  .factor 5,
  .factor 17,
  .period 5649,
  .duplicate [826807,181] [] 7,
  .period 5655,
  .factor 5,
  .factor 7,
  .red [11],
  .factor 19,
  .factor 11,
  .factor 5,
  .five [],
  .factor 13,
  .factor 7,
  .factor 53,
  .factor 5,
  .factor 3331,
  .factor 179,
  .factor 17,
  .red [41],
  .factor 5,
  .factor 461,
  .period 5709,
  .factor 73,
  .factor 37,
  .factor 5,
  .factor 29,
  .factor 7,
  .factor 47,
  .factor 59,
  .factor 5,
  .factor 11,
  .factor 449,
  .period 2871,
  .factor 7,
  .factor 5,
  .five [],
  .factor 43,
  .factor 13
]

private theorem proof39 : scans 1872 rows39=true := by decide +kernel

theorem exclude39 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 1872≤k) (hi : k<1920) : False :=
  scan_absurd ctx pr p2 m de dv pk 1872 rows39 proof39 lo hi

private def rows40 : List Evidence := [
  .factor 367,
  .factor 5,
  .factor 7,
  .factor 11,
  .factor 23,
  .factor 101,
  .factor 5,
  .factor 19,
  .factor 89,
  .factor 7,
  .factor 1777,
  .factor 5,
  .factor 13,
  .factor 17,
  .factor 11,
  .factor 2411,
  .factor 5,
  .factor 103,
  .red [47],
  .red [23],
  .duplicate [13] [] 7,
  .factor 5,
  .factor 37,
  .factor 7,
  .factor 1069,
  .factor 11,
  .factor 5,
  .factor 23,
  .factor 53,
  .period 5847,
  .factor 7,
  .factor 5,
  .factor 463,
  .red [239],
  .factor 149,
  .factor 131,
  .factor 5,
  .factor 7,
  .factor 13,
  .factor 2251,
  .red [353],
  .factor 5,
  .factor 983,
  .factor 431,
  .factor 7,
  .factor 19,
  .factor 5,
  .factor 11
]

private theorem proof40 : scans 1920 rows40=true := by decide +kernel

theorem exclude40 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 1920≤k) (hi : k<1968) : False :=
  scan_absurd ctx pr p2 m de dv pk 1920 rows40 proof40 lo hi

private def rows41 : List Evidence := [
  .factor 2719,
  .factor 59,
  .factor 23,
  .factor 5,
  .period 1479,
  .factor 181,
  .period 2961,
  .factor 41,
  .factor 5,
  .factor 73,
  .factor 7,
  .factor 37,
  .factor 499,
  .factor 5,
  .five [],
  .five [83449],
  .factor 13,
  .factor 7,
  .factor 5,
  .factor 97,
  .red [53],
  .factor 11,
  .red [91243,22811],
  .factor 5,
  .factor 7,
  .factor 23,
  .factor 29,
  .period 5985,
  .factor 5,
  .factor 13,
  .factor 199,
  .factor 7,
  .factor 11,
  .factor 5,
  .factor 521,
  .factor 19,
  .factor 43,
  .factor 1873,
  .factor 5,
  .factor 823,
  .factor 151,
  .factor 241,
  .factor 13,
  .factor 5,
  .five [],
  .factor 7,
  .factor 1619,
  .red [6190081,23]
]

private theorem proof41 : scans 1968 rows41=true := by decide +kernel

theorem exclude41 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 1968≤k) (hi : k<2016) : False :=
  scan_absurd ctx pr p2 m de dv pk 1968 rows41 proof41 lo hi

private def rows42 : List Evidence := [
  .factor 5,
  .factor 89,
  .factor 17,
  .factor 1307,
  .factor 7,
  .factor 5,
  .factor 11,
  .factor 13,
  .factor 1361,
  .square [200671,6271] 7,
  .factor 5,
  .factor 7,
  .factor 59,
  .period 6087,
  .factor 1171,
  .factor 5,
  .five [],
  .factor 11,
  .factor 7,
  .factor 17,
  .factor 5,
  .five [],
  .five [894391,111799],
  .factor 23,
  .factor 103,
  .factor 5,
  .factor 137,
  .period 6129,
  .factor 11,
  .period 6135,
  .factor 5,
  .factor 43,
  .factor 7,
  .factor 13,
  .factor 47,
  .factor 5,
  .factor 17,
  .factor 37,
  .factor 53,
  .factor 7,
  .factor 5,
  .factor 41,
  .red [227],
  .period 6177,
  .factor 19,
  .factor 5,
  .factor 7,
  .factor 1987
]

private theorem proof42 : scans 2016 rows42=true := by decide +kernel

theorem exclude42 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 2016≤k) (hi : k<2064) : False :=
  scan_absurd ctx pr p2 m de dv pk 2016 rows42 proof42 lo hi

private def rows43 : List Evidence := [
  .red [11],
  .factor 347,
  .factor 5,
  .factor 67,
  .factor 263,
  .factor 7,
  .factor 641,
  .factor 5,
  .factor 307,
  .factor 421,
  .factor 997,
  .factor 13,
  .factor 5,
  .factor 11,
  .red [6383617,41],
  .factor 19,
  .factor 139,
  .factor 5,
  .factor 31,
  .factor 7,
  .factor 97,
  .factor 23,
  .factor 5,
  .factor 59,
  .factor 11,
  .red [191],
  .factor 7,
  .factor 5,
  .factor 61,
  .factor 1621,
  .square [] 7,
  .factor 191,
  .factor 5,
  .factor 7,
  .factor 19,
  .factor 11,
  .red [23],
  .factor 5,
  .factor 2287,
  .factor 17,
  .factor 7,
  .factor 1049,
  .factor 5,
  .factor 53,
  .factor 23,
  .factor 167,
  .factor 11,
  .factor 5
]

private theorem proof43 : scans 2064 rows43=true := by decide +kernel

theorem exclude43 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 2064≤k) (hi : k<2112) : False :=
  scan_absurd ctx pr p2 m de dv pk 2064 rows43 proof43 lo hi

end OMA.Fixed1729.Table

/- Finite local exclusions for part of the 29-source residue class. -/

namespace OMA.Fixed1729.Table
open OMA.Fixed1729


private def rows44 : List Evidence := [
  .factor 113,
  .factor 31,
  .factor 13,
  .factor 1549,
  .factor 5,
  .factor 19,
  .factor 7,
  .period 6357,
  .factor 17,
  .factor 5,
  .five [],
  .factor 73,
  .factor 883,
  .factor 7,
  .factor 5,
  .factor 13,
  .square [6537217,97] 7,
  .factor 2137,
  .factor 337,
  .factor 5,
  .factor 7,
  .factor 43,
  .factor 67,
  .factor 1913,
  .factor 5,
  .factor 17,
  .period 3207,
  .factor 7,
  .factor 13,
  .factor 5,
  .factor 593,
  .factor 11,
  .factor 31,
  .period 6435,
  .factor 5,
  .five [],
  .five [507589],
  .red [12527],
  .factor 109,
  .factor 5,
  .factor 1321,
  .factor 7,
  .factor 11,
  .factor 19,
  .factor 5,
  .five [],
  .factor 71,
  .factor 107
]

private theorem proof44 : scans 2112 rows44=true := by decide +kernel

theorem exclude44 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 2112≤k) (hi : k<2160) : False :=
  scan_absurd ctx pr p2 m de dv pk 2112 rows44 proof44 lo hi

private def rows45 : List Evidence := [
  .factor 7,
  .factor 5,
  .five [],
  .period 6489,
  .factor 37,
  .factor 11,
  .factor 5,
  .factor 7,
  .factor 29,
  .period 6507,
  .red [6666241,11],
  .factor 5,
  .five [],
  .period 6519,
  .factor 7,
  .factor 31,
  .factor 5,
  .factor 23,
  .red [107],
  .factor 13,
  .factor 41,
  .factor 5,
  .factor 569,
  .factor 157,
  .factor 653,
  .red [11],
  .factor 5,
  .factor 11,
  .factor 7,
  .factor 359,
  .factor 2039,
  .factor 5,
  .factor 13,
  .factor 19,
  .factor 163,
  .factor 7,
  .factor 5,
  .factor 29,
  .factor 11,
  .factor 83,
  .factor 23,
  .factor 5,
  .factor 7,
  .period 6609,
  .five [44839],
  .factor 13,
  .factor 5,
  .factor 617
]

private theorem proof45 : scans 2160 rows45=true := by decide +kernel

theorem exclude45 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 2160≤k) (hi : k<2208) : False :=
  scan_absurd ctx pr p2 m de dv pk 2160 rows45 proof45 lo hi

private def rows46 : List Evidence := [
  .five [6782977,3391489],
  .factor 7,
  .red [6789121,3394561,54751,59],
  .factor 5,
  .factor 19,
  .factor 53,
  .factor 61,
  .red [23],
  .factor 5,
  .factor 131,
  .factor 13,
  .factor 43,
  .factor 11,
  .factor 5,
  .factor 17,
  .factor 7,
  .red [359],
  .factor 113,
  .factor 5,
  .period 6681,
  .factor 101,
  .factor 71,
  .factor 7,
  .factor 5,
  .factor 1117,
  .factor 613,
  .factor 79,
  .factor 271,
  .factor 5,
  .factor 7,
  .factor 37,
  .factor 17,
  .factor 2741,
  .factor 5,
  .factor 11,
  .five [6890497,3445249],
  .factor 7,
  .factor 211,
  .factor 5,
  .factor 1429,
  .red [34019],
  .period 6747,
  .factor 19,
  .factor 5,
  .factor 149,
  .factor 11,
  .factor 577,
  .factor 29
]

private theorem proof46 : scans 2208 rows46=true := by decide +kernel

theorem exclude46 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 2208≤k) (hi : k<2256) : False :=
  scan_absurd ctx pr p2 m de dv pk 2208 rows46 proof46 lo hi

private def rows47 : List Evidence := [
  .factor 5,
  .factor 13,
  .factor 7,
  .factor 109,
  .factor 881,
  .factor 5,
  .factor 41,
  .factor 401,
  .factor 11,
  .factor 7,
  .factor 5,
  .five [],
  .factor 31,
  .factor 19,
  .factor 13,
  .factor 5,
  .factor 7,
  .factor 17,
  .factor 383,
  .factor 11,
  .factor 5,
  .factor 683,
  .factor 97,
  .factor 7,
  .factor 877,
  .factor 5,
  .factor 83,
  .factor 13,
  .factor 29,
  .factor 47,
  .factor 5,
  .factor 367,
  .factor 19,
  .period 6867,
  .factor 17,
  .factor 5,
  .factor 23,
  .factor 7,
  .factor 457,
  .red [11],
  .factor 5,
  .factor 11,
  .red [563],
  .factor 31,
  .factor 7,
  .factor 5,
  .factor 523,
  .factor 41
]

private theorem proof47 : scans 2256 rows47=true := by decide +kernel

theorem exclude47 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 2256≤k) (hi : k<2304) : False :=
  scan_absurd ctx pr p2 m de dv pk 2256 rows47 proof47 lo hi

end OMA.Fixed1729.Table

/- Finite local exclusions for part of the 29-source residue class. -/

namespace OMA.Fixed1729.Table
open OMA.Fixed1729


private def rows48 : List Evidence := [
  .square [] 13,
  .factor 43,
  .factor 5,
  .factor 7,
  .factor 11,
  .factor 13,
  .factor 151,
  .factor 5,
  .factor 37,
  .factor 29,
  .factor 7,
  .factor 23,
  .factor 5,
  .period 6951,
  .red [587],
  .factor 11,
  .factor 1613,
  .factor 5,
  .factor 13,
  .factor 59,
  .factor 17,
  .square [97] 7,
  .factor 5,
  .factor 2767,
  .factor 7,
  .factor 101,
  .factor 11,
  .factor 5,
  .factor 47,
  .factor 587,
  .five [19],
  .factor 7,
  .factor 5,
  .factor 229,
  .factor 23,
  .square [] 7,
  .factor 157,
  .factor 5,
  .factor 7,
  .factor 1801,
  .factor 41,
  .factor 19,
  .factor 5,
  .factor 947,
  .factor 13,
  .factor 7,
  .red [11],
  .factor 5
]

private theorem proof48 : scans 2304 rows48=true := by decide +kernel

theorem exclude48 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 2304≤k) (hi : k<2352) : False :=
  scan_absurd ctx pr p2 m de dv pk 2304 rows48 proof48 lo hi

private def rows49 : List Evidence := [
  .factor 11,
  .five [19],
  .factor 2521,
  .period 7065,
  .factor 5,
  .factor 163,
  .factor 17,
  .factor 557,
  .five [3739],
  .factor 5,
  .factor 449,
  .factor 7,
  .factor 19,
  .factor 83,
  .factor 5,
  .period 7101,
  .factor 109,
  .red [559813,41],
  .factor 7,
  .factor 5,
  .factor 53,
  .factor 89,
  .factor 11,
  .factor 17,
  .factor 5,
  .factor 7,
  .five [7305217,3652609],
  .factor 47,
  .factor 751,
  .factor 5,
  .factor 59,
  .factor 19,
  .factor 7,
  .factor 11,
  .factor 5,
  .factor 13,
  .factor 257,
  .five [739],
  .red [7342081,11],
  .factor 5,
  .factor 17,
  .period 7179,
  .factor 431,
  .period 7185,
  .factor 5,
  .factor 61,
  .factor 7,
  .period 7197
]

private theorem proof49 : scans 2352 rows49=true := by decide +kernel

theorem exclude49 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 2352≤k) (hi : k<2400) : False :=
  scan_absurd ctx pr p2 m de dv pk 2352 rows49 proof49 lo hi

private def rows50 : List Evidence := [
  .factor 13,
  .factor 5,
  .factor 19,
  .factor 397,
  .red [59],
  .factor 7,
  .factor 5,
  .factor 11,
  .factor 2539,
  .factor 17,
  .factor 419,
  .factor 5,
  .factor 7,
  .factor 13,
  .five [79],
  .factor 73,
  .factor 5,
  .five [],
  .factor 11,
  .factor 7,
  .factor 2297,
  .factor 5,
  .five [],
  .factor 31,
  .period 909,
  .factor 53,
  .factor 5,
  .five [],
  .factor 1747,
  .factor 11,
  .factor 23,
  .factor 5,
  .five [],
  .factor 7,
  .factor 43,
  .factor 179,
  .factor 5,
  .five [],
  .factor 2753,
  .factor 13,
  .factor 7,
  .factor 5,
  .factor 71,
  .factor 17,
  .factor 661,
  .period 7335,
  .factor 5,
  .factor 7
]

private theorem proof50 : scans 2400 rows50=true := by decide +kernel

theorem exclude50 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 2400≤k) (hi : k<2448) : False :=
  scan_absurd ctx pr p2 m de dv pk 2400 rows50 proof50 lo hi

private def rows51 : List Evidence := [
  .factor 83,
  .period 7347
]

private theorem proof51 : scans 2448 rows51=true := by decide +kernel

theorem exclude51 {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1) (lo : 2448≤k) (hi : k<2450) : False :=
  scan_absurd ctx pr p2 m de dv pk 2448 rows51 proof51 lo hi

end OMA.Fixed1729.Table

/- Exact cutoff for every ordinary prime supplied by 29. -/
namespace OMA.Fixed1729.Table
open OMA.Fixed1729

theorem data {p e : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2) (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (cls : 6144∣p-1) : 15052801≤p := by
  by_contra! low
  have pp := pr.two_le
  let k := (p-1)/6144
  have pk : p=6144*k+1 := by dsimp [k]; omega
  have kb : k<2450 := by omega
  by_cases hh0 : k<48
  · exact exclude0 ctx pr p2 m de dv pk (by omega) hh0
  by_cases hh1 : k<96
  · exact exclude1 ctx pr p2 m de dv pk (by omega) hh1
  by_cases hh2 : k<144
  · exact exclude2 ctx pr p2 m de dv pk (by omega) hh2
  by_cases hh3 : k<192
  · exact exclude3 ctx pr p2 m de dv pk (by omega) hh3
  by_cases hh4 : k<240
  · exact exclude4 ctx pr p2 m de dv pk (by omega) hh4
  by_cases hh5 : k<288
  · exact exclude5 ctx pr p2 m de dv pk (by omega) hh5
  by_cases hh6 : k<336
  · exact exclude6 ctx pr p2 m de dv pk (by omega) hh6
  by_cases hh7 : k<384
  · exact exclude7 ctx pr p2 m de dv pk (by omega) hh7
  by_cases hh8 : k<432
  · exact exclude8 ctx pr p2 m de dv pk (by omega) hh8
  by_cases hh9 : k<480
  · exact exclude9 ctx pr p2 m de dv pk (by omega) hh9
  by_cases hh10 : k<528
  · exact exclude10 ctx pr p2 m de dv pk (by omega) hh10
  by_cases hh11 : k<576
  · exact exclude11 ctx pr p2 m de dv pk (by omega) hh11
  by_cases hh12 : k<624
  · exact exclude12 ctx pr p2 m de dv pk (by omega) hh12
  by_cases hh13 : k<672
  · exact exclude13 ctx pr p2 m de dv pk (by omega) hh13
  by_cases hh14 : k<720
  · exact exclude14 ctx pr p2 m de dv pk (by omega) hh14
  by_cases hh15 : k<768
  · exact exclude15 ctx pr p2 m de dv pk (by omega) hh15
  by_cases hh16 : k<816
  · exact exclude16 ctx pr p2 m de dv pk (by omega) hh16
  by_cases hh17 : k<864
  · exact exclude17 ctx pr p2 m de dv pk (by omega) hh17
  by_cases hh18 : k<912
  · exact exclude18 ctx pr p2 m de dv pk (by omega) hh18
  by_cases hh19 : k<960
  · exact exclude19 ctx pr p2 m de dv pk (by omega) hh19
  by_cases hh20 : k<1008
  · exact exclude20 ctx pr p2 m de dv pk (by omega) hh20
  by_cases hh21 : k<1056
  · exact exclude21 ctx pr p2 m de dv pk (by omega) hh21
  by_cases hh22 : k<1104
  · exact exclude22 ctx pr p2 m de dv pk (by omega) hh22
  by_cases hh23 : k<1152
  · exact exclude23 ctx pr p2 m de dv pk (by omega) hh23
  by_cases hh24 : k<1200
  · exact exclude24 ctx pr p2 m de dv pk (by omega) hh24
  by_cases hh25 : k<1248
  · exact exclude25 ctx pr p2 m de dv pk (by omega) hh25
  by_cases hh26 : k<1296
  · exact exclude26 ctx pr p2 m de dv pk (by omega) hh26
  by_cases hh27 : k<1344
  · exact exclude27 ctx pr p2 m de dv pk (by omega) hh27
  by_cases hh28 : k<1392
  · exact exclude28 ctx pr p2 m de dv pk (by omega) hh28
  by_cases hh29 : k<1440
  · exact exclude29 ctx pr p2 m de dv pk (by omega) hh29
  by_cases hh30 : k<1488
  · exact exclude30 ctx pr p2 m de dv pk (by omega) hh30
  by_cases hh31 : k<1536
  · exact exclude31 ctx pr p2 m de dv pk (by omega) hh31
  by_cases hh32 : k<1584
  · exact exclude32 ctx pr p2 m de dv pk (by omega) hh32
  by_cases hh33 : k<1632
  · exact exclude33 ctx pr p2 m de dv pk (by omega) hh33
  by_cases hh34 : k<1680
  · exact exclude34 ctx pr p2 m de dv pk (by omega) hh34
  by_cases hh35 : k<1728
  · exact exclude35 ctx pr p2 m de dv pk (by omega) hh35
  by_cases hh36 : k<1776
  · exact exclude36 ctx pr p2 m de dv pk (by omega) hh36
  by_cases hh37 : k<1824
  · exact exclude37 ctx pr p2 m de dv pk (by omega) hh37
  by_cases hh38 : k<1872
  · exact exclude38 ctx pr p2 m de dv pk (by omega) hh38
  by_cases hh39 : k<1920
  · exact exclude39 ctx pr p2 m de dv pk (by omega) hh39
  by_cases hh40 : k<1968
  · exact exclude40 ctx pr p2 m de dv pk (by omega) hh40
  by_cases hh41 : k<2016
  · exact exclude41 ctx pr p2 m de dv pk (by omega) hh41
  by_cases hh42 : k<2064
  · exact exclude42 ctx pr p2 m de dv pk (by omega) hh42
  by_cases hh43 : k<2112
  · exact exclude43 ctx pr p2 m de dv pk (by omega) hh43
  by_cases hh44 : k<2160
  · exact exclude44 ctx pr p2 m de dv pk (by omega) hh44
  by_cases hh45 : k<2208
  · exact exclude45 ctx pr p2 m de dv pk (by omega) hh45
  by_cases hh46 : k<2256
  · exact exclude46 ctx pr p2 m de dv pk (by omega) hh46
  by_cases hh47 : k<2304
  · exact exclude47 ctx pr p2 m de dv pk (by omega) hh47
  by_cases hh48 : k<2352
  · exact exclude48 ctx pr p2 m de dv pk (by omega) hh48
  by_cases hh49 : k<2400
  · exact exclude49 ctx pr p2 m de dv pk (by omega) hh49
  by_cases hh50 : k<2448
  · exact exclude50 ctx pr p2 m de dv pk (by omega) hh50
  by_cases hh51 : k<2450
  · exact exclude51 ctx pr p2 m de dv pk (by omega) hh51
  omega
end OMA.Fixed1729.Table

/- The first possible prime at the finite cutoff has a specific exponent residue. -/
namespace OMA.Fixed1729

private theorem residue (e t : ℕ) (he : e<2^32) (ht : t<15052801)
    (w : Fixed1729Pow.modPow 15052801 29 32 e=t) : (29:ZMod 15052801)^e=t := by
  rw [Fixed1729Pow.modPow_correct _ _ _ _ (by decide) he] at w
  have mo : 29^e ≡ t [MOD 15052801] := by
    change 29^e%15052801=t%15052801
    rwa [Nat.mod_eq_of_lt ht]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr mo

theorem endpoint_order : orderOf (29:ZMod 15052801)=15052800 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · exact residue _ 1 (by decide) (by decide) (by decide +kernel)
  · intro p pp dv
    have m := Nat.mem_primeFactors.mpr ⟨pp,dv,(by decide : (15052800:ℕ)≠0)⟩
    have fs : (15052800:ℕ).primeFactors={2,3,5,7} := by decide +kernel
    rw [fs] at m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    · rw [residue _ 15052800 (by decide) (by decide) (by decide +kernel)]; decide +kernel
    · rw [residue _ 7529760 (by decide) (by decide) (by decide +kernel)]; decide +kernel
    · rw [residue _ 4336851 (by decide) (by decide) (by decide +kernel)]; decide +kernel
    · rw [residue _ 4006676 (by decide) (by decide) (by decide +kernel)]; decide +kernel

theorem endpoint_iff (e : ℕ) : 15052801∣1+29^e ↔ e%15052800=7526400 := by
  have half : (29:ZMod 15052801)^7526400 = -1 := by
    rw [residue _ 15052800 (by decide) (by decide) (by decide +kernel)]
    decide +kernel
  have finite : IsOfFinOrder (29:ZMod 15052801) := orderOf_pos_iff.mp (by rw [endpoint_order];decide)
  have iff := finite.pow_eq_pow_iff_modEq (n:=e) (m:=7526400)
  rw [endpoint_order] at iff
  change ((29:ZMod 15052801)^e=(29:ZMod 15052801)^7526400 ↔ e%15052800=7526400%15052800) at iff
  rw [show 7526400%15052800=7526400 by decide,half] at iff
  rw [←iff,← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination h

end OMA.Fixed1729

/- Every odd prime in the 29-source is at least 15,052,801. -/
namespace OMA.Fixed1729
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)

set_option maxRecDepth 16000 in
theorem source_floor {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀v,v∈S↔v.Prime ∧ v≠2 ∧ v^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q) :
    (∀p : ℕ,p.Prime → p≠2 → p∣1+29^n.factorization 29 →
      p∈n.primeFactors ∧ n.factorization p=1 ∧ 6144∣p-1 ∧ 15052801≤p) ∧
    (∃p∈n.primeFactors,15052801≤p ∧ p∣1+29^n.factorization 29) ∧
    (15052801∣1+29^n.factorization 29 → n.factorization 29%15052800=7526400 ∧
      ({127,463,59263,15052801} : Finset ℕ)⊆n.primeFactors) := by
  have ctx := raw_rules h spec card m17 v q9 uq
  have index := exponent29 h spec card m17 v q9 uq
  have require (p : ℕ) (pp : p.Prime) (p2 : p≠2) (d : p∣1+29^n.factorization 29) :
      p∈n.primeFactors ∧ n.factorization p=1 ∧ 6144∣p-1 ∧ 15052801≤p := by
    obtain ⟨m,one,cls⟩ := source_class29 h spec card m17 v q9 uq pp p2 d
    exact ⟨m,one,cls,Table.data ctx pp p2 m index d cls⟩
  refine ⟨require,?_,?_⟩
  · obtain ⟨_,_,p29,_,_,_,_⟩ := support h spec card m17 v q9 uq
    let e := n.factorization 29
    have pos : 1≤e := fact_pos p29
    have lower : 29≤29^e := by simpa using Nat.pow_le_pow_right (by decide : 0<(29:ℕ)) pos
    have mod4 : 29^e ≡ 1 [MOD 4] := by simpa using (show 29 ≡ 1 [MOD 4] by decide).pow e
    change 29^e%4=1 at mod4
    obtain ⟨p,pp,dp⟩ := Nat.exists_prime_and_dvd (show (1+29^e)/2≠1 by omega)
    have div : (1+29^e)/2∣1+29^e := Nat.div_dvd_of_dvd (by omega)
    have p2 : p≠2 := by rintro rfl; omega
    exact ⟨p,(require p pp p2 (dp.trans div)).1,(require p pp p2 (dp.trans div)).2.2.2,dp.trans div⟩
  · intro hit
    have m := (require _ (by norm_num : Nat.Prime 15052801) (by decide) hit).1
    have p127 := ctx.child 15052801 m (by decide) 127 (by decide) (by decide) (by decide)
    have p59263 := ctx.child 15052801 m (by decide) 59263 (by norm_num) (by decide) (by decide)
    have p463 := ctx.child 59263 p59263 (by decide) 463 (by decide) (by decide) (by decide)
    refine ⟨(endpoint_iff _).mp hit,?_⟩
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> assumption

end OMA.Fixed1729

/- The previously possible first prime supplied by 29 is excluded by a second
prime forced in the same exponent class. -/
namespace OMA.Fresh0510.NoThirteenOrders

open OMA.Fixed1729
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (two_src le_fact_of_sq)

structure Context (n : ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  repeated : ∀p,p∈({17,29}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n
  unique : ∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5

def Signal (n s c : ℕ) : Prop := s∈n.primeFactors ∧ c∣1+s^n.factorization s

theorem Context.shift {n s c : ℕ} (X : Context n) (m : s∈n.primeFactors)
    (off : ordinary s) (dvd : c∣s+1) : Signal n s c := by
  have ex : s≠2 ∧ s≠17 ∧ s≠29 := by simpa [ordinary] using off
  have one := simple X.perfect X.repeated rfl m ex.1 ex.2.1 ex.2.2
  exact ⟨m,by simpa only [one,pow_one,Nat.add_comm 1] using dvd⟩

theorem Context.step {n s r c : ℕ} (X : Context n) (src : Signal n s r)
    (rp : r.Prime) (off : ordinary r) (dvd : c∣r+1) : Signal n r c := by
  have r2 : r≠2 := by rintro rfl;exact off (by decide)
  exact X.shift (source_mem X.perfect src.1 rp r2 src.2) off dvd

theorem Context.collision {n s t r : ℕ} (X : Context n) (a : Signal n s r) (b : Signal n t r)
    (ne : s≠t) (rp : r.Prime) (off : ordinary r) : False := by
  have ex : r≠2 ∧ r≠17 ∧ r≠29 := by simpa [ordinary] using off
  have ge := le_fact_of_sq X.perfect.2.ne' rp ex.1 (two_src X.perfect a.1 b.1 ne a.2 b.2)
  have one := simple X.perfect X.repeated rfl (source_mem X.perfect a.1 rp ex.1 a.2) ex.1 ex.2.1 ex.2.2
  omega

theorem finite_power {r b t : ℕ} (rp : 0<r) (cap : t<2^32)
    (w : Fixed1729Pow.modPow r b 32 t=r-1) : r∣b^t+1 := by
  rw [Fixed1729Pow.modPow_correct _ _ _ _ rp cap] at w
  have eq := Nat.mod_add_div (b^t) r
  refine ⟨(b^t)/r+1,?_⟩
  rw [Nat.mul_add,mul_one]
  omega

theorem in_phase {b t r e : ℕ} (res : e%(2*t)=t) (root : r∣b^t+1) : r∣1+b^e := by
  have eq := Nat.mod_add_div e (2*t)
  rw [res] at eq
  have ex : e=t*(2*(e/(2*t))+1) := by
    calc e=t+(2*t)*(e/(2*t)) := eq.symm
         _=t*(2*(e/(2*t))+1) := by ring
  have odd : Odd (2*(e/(2*t))+1) := ⟨_,rfl⟩
  rw [ex,pow_mul,Nat.add_comm 1]
  exact root.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (b^t) 1)

theorem mem_base {n p : ℕ} (X : Context n) (inside : p∈({17,29}:Finset ℕ)) :
    p∈n.primeFactors := by
  obtain ⟨pp,_,dv⟩ := (X.repeated p).mp inside
  exact Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self p (by decide : (2:ℕ)≠0)).trans dv,X.perfect.2.ne'⟩

private theorem prime30 : Nat.Prime 30105601 := by norm_num
private theorem prime15 : Nat.Prime 15052801 := by norm_num

theorem second29 {e : ℕ} (phase : e%5017600=2508800) : 30105601∣1+29^e :=
  in_phase (t:=2508800) phase (finite_power (by decide) (by decide) (by decide +kernel))

theorem no_first29 {n : ℕ} (X : Context n) : ¬15052801∣1+29^n.factorization 29 := by
  intro hit
  have phase := (OMA.Fixed1729.endpoint_iff _).mp hit
  have small := congrArg (·%5017600) phase
  rw [Nat.mod_mod_of_dvd _ (by decide : 5017600∣15052800)] at small
  have base := mem_base X (by decide : 29∈({17,29}:Finset ℕ))
  have root : Signal n 29 30105601 := ⟨base,second29 small⟩
  have shifted : Signal n 30105601 15052801 := X.step root prime30 (by decide) (by decide)
  exact X.collision ⟨base,hit⟩ shifted (by decide) prime15 (by decide)

theorem excluded_29_residue {n : ℕ} (X : Context n) :
    n.factorization 29%15052800≠7526400 := fun h => no_first29 X ((OMA.Fixed1729.endpoint_iff _).mpr h)


end OMA.Fresh0510.NoThirteenOrders

/- Convert occupied simple shifts into exclusions for the three large sources. -/
namespace OMA.Fresh0510.NoThirteenOrders

open OMA.Fixed1729
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq)

private theorem from_odd_part {e h u d b r : ℕ} (decomp : e=h*u) (odd : Odd u)
    (idx : d∣e) (cop : d.Coprime h) (src : r∣b^(h*d)+1) : r∣1+b^e := by
  obtain ⟨t,dt⟩ := cop.dvd_of_dvd_mul_left (decomp ▸ idx)
  have ot := (Nat.odd_mul.mp (dt ▸ odd : Odd (d*t))).2
  have ex : e=(h*d)*t := by rw [decomp,dt,Nat.mul_assoc]
  rw [ex,pow_mul,Nat.add_comm 1]
  exact src.trans (by simpa only [one_pow] using ot.nat_add_dvd_pow_add_pow (b^(h*d)) 1)

theorem Context.binary {n r d : ℕ} (X : Context n) (ha : padicValNat 2 n%8=4)
    (idx : d∣padicValNat 2 n) (cop : d.Coprime 4) (src : r∣2^(4*d)+1) : Signal n 2 r := by
  have mb : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect X.perfect,X.perfect.2.ne'⟩
  refine ⟨mb,?_⟩
  rw [fact2_eq]
  exact from_odd_part (show padicValNat 2 n=4*(padicValNat 2 n/4) by omega)
    (Nat.odd_iff.mpr (by omega)) idx cop src

theorem Context.seventeen {n r d : ℕ} (X : Context n) (phase : padicValNat 2 (n.factorization 17)=1)
    (idx : d∣n.factorization 17) (cop : d.Coprime 2) (src : r∣17^(2*d)+1) : Signal n 17 r := by
  have b4 := phase17 X.perfect X.repeated (by decide) phase
  refine ⟨mem_base X (by decide),?_⟩
  exact from_odd_part (show n.factorization 17=2*(n.factorization 17/2) by omega)
    (Nat.odd_iff.mpr (by omega)) idx cop src

theorem Context.twentynine {n r t : ℕ} (X : Context n) (res : n.factorization 29%(2*t)=t)
    (src : r∣29^t+1) : Signal n 29 r :=
  ⟨mem_base X (by decide),in_phase res src⟩


end OMA.Fresh0510.NoThirteenOrders

/- Exact multiplicative orders in the mandatory prime set and at the obstructed sources. -/
namespace OMA.Fresh0510.NoThirteenOrders

structure SourceOrder where
  modulus : ℕ
  base : ℕ
  value : ℕ
deriving DecidableEq

private def checked (r b o : ℕ) : Bool := decide
  (1<r ∧ 0<o ∧ o<2^32 ∧ Fixed1729Pow.modPow r b 32 o=1 ∧
   ∀p∈o.primeFactors, Fixed1729Pow.modPow r b 32 (o/p)≠1)

private theorem power_iff {r b e : ℕ} (r1 : 1<r) (cap : e<2^32) :
    (b:ZMod r)^e=1 ↔ Fixed1729Pow.modPow r b 32 e=1 := by
  rw [Fixed1729Pow.modPow_correct _ _ _ _ (by omega) cap]
  simpa only [Nat.cast_pow,Nat.cast_one,Nat.ModEq,Nat.mod_eq_of_lt r1] using
    (ZMod.natCast_eq_natCast_iff (b^e) 1 r)

private theorem order_checked {r b o : ℕ} (ok : checked r b o=true) :
    orderOf (b:ZMod r)=o := by
  obtain ⟨r1,pos,cap,period,proper⟩ := of_decide_eq_true ok
  apply orderOf_eq_of_pow_and_pow_div_prime pos
  · exact (power_iff r1 cap).mpr period
  · intro p prime dv h
    have notOne := proper p (Nat.mem_primeFactors.mpr ⟨prime,dv,pos.ne'⟩)
    exact notOne ((power_iff r1 ((Nat.div_le_self ..).trans_lt cap)).mp h)

structure MandatoryOrder where
  prime : ℕ
  order2 : ℕ
  order17 : ℕ
  order29 : ℕ
deriving DecidableEq

def mandatoryOrders : List MandatoryOrder :=
  [⟨7,3,6,1⟩, ⟨31,5,30,10⟩, ⟨61,60,60,12⟩, ⟨67,66,33,3⟩, ⟨127,7,63,126⟩,
   ⟨223,37,37,111⟩, ⟨271,135,135,6⟩, ⟨463,231,231,231⟩,
   ⟨541,540,60,60⟩, ⟨577,144,288,192⟩]

theorem mandatory_orders_exact {row : MandatoryOrder} (inside : row∈mandatoryOrders) :
    orderOf (2:ZMod row.prime)=row.order2 ∧ orderOf (17:ZMod row.prime)=row.order17 ∧
    orderOf (29:ZMod row.prime)=row.order29 := by
  have ok : ∀r∈mandatoryOrders, checked r.prime 2 r.order2=true ∧
      checked r.prime 17 r.order17=true ∧ checked r.prime 29 r.order29=true := by decide +kernel
  obtain ⟨o2,o17,o29⟩ := ok row inside
  exact ⟨order_checked o2,order_checked o17,order_checked o29⟩

def explicitSourceOrders : List SourceOrder :=
  [⟨2013457,2,335576⟩, ⟨2050033,2,341672⟩, ⟨3007633,2,501272⟩,
   ⟨26192833,2,1091368⟩, ⟨26397937,2,1466552⟩, ⟨28190257,2,4698376⟩,
   ⟨31054993,2,5175832⟩, ⟨72493,17,24164⟩, ⟨106261,17,7084⟩,
   ⟨237997,17,26444⟩, ⟨481837,17,160612⟩, ⟨492757,17,164252⟩,
   ⟨528013,17,19556⟩, ⟨818581,17,54572⟩, ⟨969457,17,80788⟩,
   ⟨1651981,17,110132⟩, ⟨1846777,17,307796⟩, ⟨1877917,17,625972⟩,
   ⟨2009113,17,334852⟩, ⟨3771133,17,1257044⟩, ⟨4377193,17,729532⟩,
   ⟨6403993,17,1067332⟩, ⟨6963337,17,386852⟩, ⟨7453861,17,496924⟩,
   ⟨7687237,17,2562412⟩, ⟨7861153,17,327548⟩, ⟨9122341,17,608156⟩,
   ⟨13593361,17,226556⟩, ⟨14461021,17,45908⟩, ⟨14525197,17,4841732⟩,
   ⟨14533237,17,538268⟩, ⟨14990317,17,454252⟩, ⟨15052801,29,15052800⟩,
   ⟨30105601,29,5017600⟩, ⟨54405121,29,54405120⟩, ⟨56635393,29,5148672⟩,
   ⟨60211201,29,10035200⟩, ⟨108810241,29,4730880⟩, ⟨111599617,29,111599616⟩,
   ⟨229079041,29,229079040⟩, ⟨457082881,29,152360960⟩, ⟨914165761,29,182833152⟩]

theorem source_orders_exact {row : SourceOrder} (inside : row∈explicitSourceOrders) :
    orderOf (row.base:ZMod row.modulus)=row.value := by
  have ok : ∀r∈explicitSourceOrders, checked r.modulus r.base r.value=true := by decide +kernel
  exact order_checked (ok row inside)

end OMA.Fresh0510.NoThirteenOrders

/- Small Lucas certificates for factors of the 29-source. -/
namespace OMA.Fresh0510.NoThirteenOrders.DyadicPrimes
open OMA.Fixed1729Lucas

theorem cert2 : Nat.Prime 2 := by norm_num
theorem cert3 : Nat.Prime 3 := by norm_num
theorem cert5 : Nat.Prime 5 := by norm_num
theorem cert7 : Nat.Prime 7 := by norm_num
theorem cert11 : Nat.Prime 11 := by norm_num
theorem cert443 : Nat.Prime 443 := by norm_num
theorem cert3191 : Nat.Prime 3191 := by norm_num
theorem cert9479983 : Nat.Prime 9479983 := by norm_num

theorem cert398159287 : Nat.Prime 398159287 := by
  apply certify 398159287 3 29 [2,3,7,9479983] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q h
    have split : ∀q∈([2,3,7,9479983]:List ℕ), q=2 ∨ q=3 ∨ q=7 ∨ q=9479983 := by decide +kernel
    rcases split q h with rfl|rfl|rfl|rfl
    · exact cert2
    · exact cert3
    · exact cert7
    · exact cert9479983
  · decide +kernel

theorem cert5574230017 : Nat.Prime 5574230017 := by
  apply certify 5574230017 14 33 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,443] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q h
    have split : ∀q∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,443]:List ℕ), q=2 ∨ q=3 ∨ q=443 := by decide +kernel
    rcases split q h with rfl|rfl|rfl
    · exact cert2
    · exact cert3
    · exact cert443
  · decide +kernel

theorem cert220836397057 : Nat.Prime 220836397057 := by
  apply certify 220836397057 5 38 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,11,3191] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q h
    have split : ∀q∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,11,3191]:List ℕ), q=2 ∨ q=3 ∨ q=11 ∨ q=3191 := by decide +kernel
    rcases split q h with rfl|rfl|rfl|rfl
    · exact cert2
    · exact cert3
    · exact cert11
    · exact cert3191
  · decide +kernel

theorem cert2061584302081 : Nat.Prime 2061584302081 := by
  apply certify 2061584302081 7 41 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q h
    have split : ∀q∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5]:List ℕ), q=2 ∨ q=3 ∨ q=5 := by decide +kernel
    rcases split q h with rfl|rfl|rfl
    · exact cert2
    · exact cert3
    · exact cert5
  · decide +kernel

theorem cert2783138807809 : Nat.Prime 2783138807809 := by
  apply certify 2783138807809 11 42 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q h
    have split : ∀q∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3]:List ℕ), q=2 ∨ q=3 := by decide +kernel
    rcases split q h with rfl|rfl
    · exact cert2
    · exact cert3
  · decide +kernel

theorem cert4123168604161 : Nat.Prime 4123168604161 := by
  apply certify 4123168604161 7 42 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q h
    have split : ∀q∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5]:List ℕ), q=2 ∨ q=3 ∨ q=5 := by decide +kernel
    rcases split q h with rfl|rfl|rfl
    · exact cert2
    · exact cert3
    · exact cert5
  · decide +kernel

theorem cert5566277615617 : Nat.Prime 5566277615617 := by
  apply certify 5566277615617 5 43 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q h
    have split : ∀q∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3]:List ℕ), q=2 ∨ q=3 := by decide +kernel
    rcases split q h with rfl|rfl
    · exact cert2
    · exact cert3
  · decide +kernel

theorem cert6597069766657 : Nat.Prime 6597069766657 := by
  apply certify 6597069766657 5 43 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q h
    have split : ∀q∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3]:List ℕ), q=2 ∨ q=3 := by decide +kernel
    rcases split q h with rfl|rfl
    · exact cert2
    · exact cert3
  · decide +kernel

end OMA.Fresh0510.NoThirteenOrders.DyadicPrimes

/- Obstructed 2-adic valuations of the exponent of the repeated prime 29. -/
namespace OMA.Fresh0510.NoThirteenOrders
open OMA.Fixed1729
open DyadicPrimes

private theorem bad_class {n s r : ℕ} (X : Context n) (source : Signal n s r)
    (pr : r.Prime) (off : ordinary r) (red : r%3=2) (r5 : r≠5) : False := by
  have ex : r≠2 ∧ r≠17 ∧ r≠29 := by simpa [ordinary] using off
  have inside := source_mem X.perfect source.1 pr ex.1 source.2
  have idx := simple X.perfect X.repeated rfl inside ex.1 ex.2.1 ex.2.2
  exact r5 (X.unique r inside red (by rw [idx]))

private theorem pure {n p s : ℕ} (X : Context n)
    (phase : n.factorization 29%(2*2^s)=2^s)
    (check : Fixed1729Pow.modPow p 29 64 (2^s)=p-1) (pos : 0<p) (cap : 2^s<2^64) :
    Signal n 29 p := by
  rw [Fixed1729Pow.modPow_correct _ _ _ _ pos cap] at check
  apply X.twentynine phase
  refine ⟨(29^(2^s))/p+1,?_⟩
  have h := Nat.mod_add_div (29^(2^s)) p
  rw [Nat.mul_add,mul_one]
  omega

private theorem too_small {n p : ℕ} (X : Context n) (v : padicValNat 2 (n.factorization 17)=1)
    (p2 : p≠2) (pp : p.Prime) (bound : p<15052801) (source : Signal n 29 p) : False :=
  (Nat.not_le_of_lt bound)
    ((source_floor X.perfect X.repeated (by decide) (by decide) v (by decide : 5%9=5) X.unique).1
      p pp p2 source.2).2.2.2

def dyadic29Cuts : List ℕ := [11,13,15,16,17,20,35,36,40]

theorem dyadic29_residues {n : ℕ} (X : Context n) (v : padicValNat 2 (n.factorization 17)=1) :
    ∀s∈dyadic29Cuts, n.factorization 29%(2*2^s)≠2^s := by
  intro s hs res
  simp only [dyadic29Cuts,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact too_small X v (p:=8441857) (by decide) (by norm_num) (by decide)
      (pure X res (by decide +kernel) (by decide) (by decide))
  · exact too_small X v (p:=147457) (by decide) (by norm_num) (by decide)
      (pure X res (by decide +kernel) (by decide) (by decide))
  · exact too_small X v (p:=65537) (by decide) (by norm_num) (by decide)
      (pure X res (by decide +kernel) (by decide) (by decide))
  · exact bad_class X (r:=65929217) (pure X res (by decide +kernel) (by decide) (by decide))
      (by norm_num) (by decide) (by decide) (by decide)
  · have root : Signal n 29 5574230017 := pure X res (by decide +kernel) (by decide) (by decide)
    have child : Signal n 5574230017 398159287 := X.step root cert5574230017 (by decide) (by decide)
    have at19 : Signal n 398159287 19 := X.step child cert398159287 (by decide) (by decide)
    have at5 : Signal n 19 5 := X.step at19 (by decide) (by decide) (by decide)
    have used : Signal n 17 5 := X.seventeen v (d:=1) (one_dvd _) (by decide) (by decide)
    exact X.collision used at5 (by decide) (by decide) (by decide)
  · have root : Signal n 29 220836397057 := pure X res (by decide +kernel) (by decide) (by decide)
    have child : Signal n 220836397057 311 := X.step root cert220836397057 (by decide) (by decide)
    exact bad_class X child (by norm_num) (by decide) (by decide) (by decide)
  · have root : Signal n 29 5566277615617 := pure X res (by decide +kernel) (by decide) (by decide)
    have child : Signal n 5566277615617 2783138807809 := X.step root cert5566277615617 (by decide) (by decide)
    have bad : Signal n 2783138807809 701 := X.step child cert2783138807809 (by decide) (by decide)
    exact bad_class X bad (by norm_num) (by decide) (by decide) (by decide)
  · have root : Signal n 29 4123168604161 := pure X res (by decide +kernel) (by decide) (by decide)
    have child : Signal n 4123168604161 2061584302081 := X.step root cert4123168604161 (by decide) (by decide)
    have bad : Signal n 2061584302081 2903 := X.step child cert2061584302081 (by decide) (by decide)
    exact bad_class X bad (by norm_num) (by decide) (by decide) (by decide)
  · have root : Signal n 29 6597069766657 := pure X res (by decide +kernel) (by decide) (by decide)
    have child : Signal n 6597069766657 10243 := X.step root cert6597069766657 (by decide) (by decide)
    have bad : Signal n 10243 197 := X.step child (by norm_num) (by decide) (by decide)
    exact bad_class X bad (by norm_num) (by decide) (by decide) (by decide)

theorem residue_of_val {e s : ℕ} (nz : e≠0) (eq : padicValNat 2 e=s) :
    e%(2*2^s)=2^s := by
  obtain ⟨t,et⟩ := (padicValNat_dvd_iff_le (p:=2) nz).mpr eq.ge
  have odd : Odd t := by
    rw [Nat.odd_iff]
    by_contra! nt
    have twice : t=2*(t/2) := by omega
    have dv : 2^(s+1)∣e := ⟨t/2,by
      calc e = 2^s*(2*(t/2)) := et.trans (congrArg (2^s*·) twice)
           _ = 2^(s+1)*(t/2) := by rw [pow_succ,Nat.mul_assoc]⟩
    have high := (padicValNat_dvd_iff_le (p:=2) nz).mp dv
    omega
  obtain ⟨k,tk⟩ := odd
  have h : e=2^s+(2*2^s)*k := by rw [et,tk]; ring
  rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
  have pos : 0<2^s := by positivity
  omega

theorem dyadic29_exponents {n : ℕ} (X : Context n) (v : padicValNat 2 (n.factorization 17)=1) :
    ∀s∈dyadic29Cuts, padicValNat 2 (n.factorization 29)≠s := by
  intro s inside eq
  have positive : ∀t∈dyadic29Cuts, 0<t := by decide
  have nz : n.factorization 29≠0 := by
    rintro h
    simp [h] at eq
    exact (positive s inside).ne eq
  exact dyadic29_residues X v s inside (residue_of_val nz eq)

theorem no_second29 {n : ℕ} (X : Context n) (v : padicValNat 2 (n.factorization 17)=1) :
    ¬30105601∣1+29^n.factorization 29 := by
  intro source
  have ord : orderOf (29:ZMod 30105601)=5017600 :=
    source_orders_exact (row:=⟨30105601,29,5017600⟩) (by decide)
  let e := n.factorization 29
  have neg : (29:ZMod 30105601)^e = -1 := by
    have w := (ZMod.natCast_eq_zero_iff _ _).mpr source
    push_cast at w
    exact eq_neg_of_add_eq_zero_right w
  have dv : 5017600∣2*e := by
    rw [←ord,orderOf_dvd_iff_pow_eq_one,Nat.mul_comm,pow_mul,neg]; norm_num
  have nodiv : ¬5017600∣e := by
    intro hd
    rw [←ord,orderOf_dvd_iff_pow_eq_one,neg] at hd
    exact (by decide : (-1:ZMod 30105601)≠1) hd
  have re : e%4096=2048 := by omega
  exact dyadic29_residues X v 11 (by decide) re

end OMA.Fresh0510.NoThirteenOrders

/- All ten early prime divisors of the 29-source compatible with the individual shift test fail a second source test. -/
namespace OMA.Fresh0510.NoThirteenOrders
open OMA.Fixed1729

private theorem exact_phase {r o e : ℕ} (ord : orderOf (29:ZMod r)=o) (pos : 0<o)
    (half : r∣1+29^(o/2)) (source : r∣1+29^e) : e%o=o/2 := by
  have neg (t : ℕ) (dvd : r∣1+29^t) : (29:ZMod r)^t = -1 := by
    have w := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
    push_cast at w
    exact eq_neg_of_add_eq_zero_right w
  have finite : IsOfFinOrder (29:ZMod r) := orderOf_pos_iff.mp (ord.trans_gt pos)
  have mo := finite.pow_eq_pow_iff_modEq.mp ((neg _ source).trans (neg _ half).symm)
  rw [ord] at mo
  change e%o=(o/2)%o at mo
  exact mo.trans (Nat.mod_eq_of_lt (Nat.div_lt_self pos (by decide : 1<2)))

private theorem cross_forbidden {n r t q : ℕ} (X : Context n) (v : padicValNat 2 (n.factorization 17)=1)
    (ord : orderOf (29:ZMod r)=2*t) (tp : 0<t) (cap : t<2^32)
    (rp : 0<r) (half : Fixed1729Pow.modPow r 29 32 t=r-1)
    (q2 : q≠2) (qp : q.Prime) (small : q<15052801)
    (wire : Fixed1729Pow.modPow q 29 32 t=q-1) : ¬r∣1+29^n.factorization 29 := by
  intro src
  have hh := finite_power rp cap half
  have div : 2*t/2=t := by omega
  have ph := exact_phase ord (by omega) (by rw [div,Nat.add_comm];exact hh) src
  rw [div] at ph
  have ds := in_phase ph (finite_power qp.pos cap wire)
  have low := (source_floor X.perfect X.repeated (by decide) (by decide) v (by decide : 5%9=5) X.unique).1
    q qp q2 ds
  omega

def early29Primes : List ℕ :=
  [15052801,30105601,54405121,56635393,60211201,108810241,111599617,229079041,457082881,914165761]

theorem early29_forbidden {n : ℕ} (X : Context n) (v : padicValNat 2 (n.factorization 17)=1) :
    ∀r∈early29Primes, ¬r∣1+29^n.factorization 29 := by
  intro r inside
  simp only [early29Primes,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no_first29 X
  · exact no_second29 X v
  · exact cross_forbidden X v (r:=54405121) (t:=27202560) (q:=12289)
      (source_orders_exact (row:=⟨54405121,29,54405120⟩) (by decide))
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact cross_forbidden X v (r:=56635393) (t:=2574336) (q:=8441857)
      (source_orders_exact (row:=⟨56635393,29,5148672⟩) (by decide))
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact cross_forbidden X v (r:=60211201) (t:=5017600) (q:=114689)
      (source_orders_exact (row:=⟨60211201,29,10035200⟩) (by decide))
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact cross_forbidden X v (r:=108810241) (t:=2365440) (q:=8441857)
      (source_orders_exact (row:=⟨108810241,29,4730880⟩) (by decide))
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact cross_forbidden X v (r:=111599617) (t:=55799808) (q:=3072001)
      (source_orders_exact (row:=⟨111599617,29,111599616⟩) (by decide))
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact cross_forbidden X v (r:=229079041) (t:=114539520) (q:=12289)
      (source_orders_exact (row:=⟨229079041,29,229079040⟩) (by decide))
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact cross_forbidden X v (r:=457082881) (t:=76180480) (q:=133121)
      (source_orders_exact (row:=⟨457082881,29,152360960⟩) (by decide))
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact cross_forbidden X v (r:=914165761) (t:=91416576) (q:=8441857)
      (source_orders_exact (row:=⟨914165761,29,182833152⟩) (by decide))
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide +kernel)

end OMA.Fresh0510.NoThirteenOrders

/- Small kernel-checked Lucas certificates and a directory of shifted prime factors. -/
namespace OMA.Fresh0510.NoThirteenOrders.HundredTable
open OMA.Fixed1729Lucas
open OMA.Fixed1729Pow

private inductive PrimeList : List ℕ → Prop
  | e : PrimeList []
  | c {p : ℕ} {l : List ℕ} : p.Prime → PrimeList l → PrimeList (p::l)

private theorem PrimeList.r {p : ℕ} {l : List ℕ} (k : ℕ) (hp : p.Prime) (h : PrimeList l) :
    PrimeList (List.replicate k p ++ l) := by
  induction k with
  | zero => exact h
  | succ k ih => simpa only [List.replicate_succ,List.cons_append] using PrimeList.c hp ih

private theorem PrimeList.all {l : List ℕ} (h : PrimeList l) : ∀p∈l,p.Prime := by
  induction h with
  | e => simp
  | c hp _ ih =>
    intro q qm
    rcases List.mem_cons.mp qm with rfl|inside
    · exact hp
    · exact ih q inside

private def witnessOK (n g : ℕ) (fs : List ℕ) : Bool := decide (1<n ∧ n-1<2^32 ∧
  fs.prod=n-1 ∧ modPow n g 32 (n-1)=1 ∧ fs.all (fun p => !(modPow n g 32 ((n-1)/p)==1))=true)

private theorem verified {n : ℕ} {fs : List ℕ} (g : ℕ) (hf : PrimeList fs)
    (check : witnessOK n g fs=true) : n.Prime := by
  obtain ⟨large,bound,prod,power,checks⟩ := of_decide_eq_true check
  exact certify n g 32 fs large bound prod hf.all ⟨power,checks⟩

private def inSlot (book : List (List ℕ)) (i p : ℕ) : Prop := p∈(book[i]?).getD []

private instance (book : List (List ℕ)) (i p : ℕ) : Decidable (inSlot book i p) :=
  inferInstanceAs (Decidable (p∈(_ : List ℕ)))

private theorem slot_sound {book : List (List ℕ)} (cert : ∀l∈book, ∀p∈l,p.Prime)
    {i p : ℕ} (inside : inSlot book i p) : p.Prime := by
  unfold inSlot at inside
  match eq : book[i]? with
  | none => simp [eq] at inside
  | some l =>
    have member : l∈book := List.mem_iff_getElem?.mpr ⟨i,eq⟩
    exact cert l member p (by simpa only [eq,Option.getD_some] using inside)

end OMA.Fresh0510.NoThirteenOrders.HundredTable

namespace OMA.Fresh0510.NoThirteenOrders.HundredTable

private abbrev P (n : ℕ) := n.Prime
private theorem p2 : P 2 := by change Nat.Prime 2;norm_num
private theorem p3 : P 3 := by change Nat.Prime 3;norm_num
private theorem p5 : P 5 := by change Nat.Prime 5;norm_num
private theorem p7 : P 7 := by change Nat.Prime 7;norm_num
private theorem p11 : P 11 := by change Nat.Prime 11;norm_num
private theorem p13 : P 13 := by change Nat.Prime 13;norm_num
private theorem p17 : P 17 := by change Nat.Prime 17;norm_num
private theorem p19 : P 19 := by change Nat.Prime 19;norm_num
private theorem p23 : P 23 := by change Nat.Prime 23;norm_num
private theorem p29 : P 29 := by change Nat.Prime 29;norm_num
private theorem p31 : P 31 := by change Nat.Prime 31;norm_num
private theorem p37 : P 37 := by change Nat.Prime 37;norm_num
private theorem p41 : P 41 := by change Nat.Prime 41;norm_num
private theorem p43 : P 43 := by change Nat.Prime 43;norm_num
private theorem p47 : P 47 := by change Nat.Prime 47;norm_num
private theorem p53 : P 53 := by change Nat.Prime 53;norm_num
private theorem p59 : P 59 := by change Nat.Prime 59;norm_num
private theorem p61 : P 61 := by change Nat.Prime 61;norm_num
private theorem p67 : P 67 := by change Nat.Prime 67;norm_num
private theorem p71 : P 71 := by change Nat.Prime 71;norm_num
private theorem p73 : P 73 := by change Nat.Prime 73;norm_num
private theorem p79 : P 79 := by change Nat.Prime 79;norm_num
private theorem p83 : P 83 := by change Nat.Prime 83;norm_num
private theorem p89 : P 89 := by change Nat.Prime 89;norm_num
private theorem p97 : P 97 := by change Nat.Prime 97;norm_num
private theorem p101 : P 101 := by change Nat.Prime 101;norm_num
private theorem p103 : P 103 := by change Nat.Prime 103;norm_num
private theorem p107 : P 107 := by change Nat.Prime 107;norm_num
private theorem p109 : P 109 := by change Nat.Prime 109;norm_num
private theorem p113 : P 113 := by change Nat.Prime 113;norm_num
private theorem p127 : P 127 := by change Nat.Prime 127;norm_num
private theorem p131 : P 131 := by change Nat.Prime 131;norm_num
private theorem p137 : P 137 := by change Nat.Prime 137;norm_num
private theorem p139 : P 139 := by change Nat.Prime 139;norm_num
private theorem p149 : P 149 := by change Nat.Prime 149;norm_num
private theorem p151 : P 151 := by change Nat.Prime 151;norm_num
private theorem p157 : P 157 := by change Nat.Prime 157;norm_num
private theorem p163 : P 163 := by change Nat.Prime 163;norm_num
private theorem p167 : P 167 := by change Nat.Prime 167;norm_num
private theorem p173 : P 173 := by change Nat.Prime 173;norm_num
private theorem p179 : P 179 := by change Nat.Prime 179;norm_num
private theorem p181 : P 181 := by change Nat.Prime 181;norm_num
private theorem p191 : P 191 := by change Nat.Prime 191;norm_num
private theorem p193 : P 193 := by change Nat.Prime 193;norm_num
private theorem p197 : P 197 := by change Nat.Prime 197;norm_num
private theorem p199 : P 199 := by change Nat.Prime 199;norm_num
private theorem p211 : P 211 := by change Nat.Prime 211;norm_num
private theorem p223 : P 223 := by change Nat.Prime 223;norm_num
private theorem p227 : P 227 := by change Nat.Prime 227;norm_num
private theorem p229 : P 229 := by change Nat.Prime 229;norm_num
private theorem p233 : P 233 := by change Nat.Prime 233;norm_num
private theorem p239 : P 239 := by change Nat.Prime 239;norm_num
private theorem p241 : P 241 := by change Nat.Prime 241;norm_num
private theorem p251 : P 251 := by change Nat.Prime 251;norm_num
private theorem p257 : P 257 := by change Nat.Prime 257;norm_num
private theorem p263 : P 263 := by change Nat.Prime 263;norm_num
private theorem p269 : P 269 := by change Nat.Prime 269;norm_num
private theorem p271 : P 271 := by change Nat.Prime 271;norm_num
private theorem p277 : P 277 := by change Nat.Prime 277;norm_num
private theorem p281 : P 281 := by change Nat.Prime 281;norm_num
private theorem p283 : P 283 := by change Nat.Prime 283;norm_num
private theorem p293 : P 293 := by change Nat.Prime 293;norm_num
private theorem p307 : P 307 := by change Nat.Prime 307;norm_num
private theorem p311 : P 311 := by change Nat.Prime 311;norm_num
private theorem p317 : P 317 := by change Nat.Prime 317;norm_num
private theorem p331 : P 331 := by change Nat.Prime 331;norm_num
private theorem p337 : P 337 := by change Nat.Prime 337;norm_num
private theorem p347 : P 347 := by change Nat.Prime 347;norm_num
private theorem p349 : P 349 := by change Nat.Prime 349;norm_num
private theorem p353 : P 353 := by change Nat.Prime 353;norm_num
private theorem p359 : P 359 := by change Nat.Prime 359;norm_num
private theorem p367 : P 367 := by change Nat.Prime 367;norm_num
private theorem p373 : P 373 := by change Nat.Prime 373;norm_num
private theorem p379 : P 379 := by change Nat.Prime 379;norm_num
private theorem p383 : P 383 := by change Nat.Prime 383;norm_num
private theorem p389 : P 389 := by change Nat.Prime 389;norm_num
private theorem p401 : P 401 := by change Nat.Prime 401;norm_num
private theorem p409 : P 409 := by change Nat.Prime 409;norm_num
private theorem p419 : P 419 := by change Nat.Prime 419;norm_num
private theorem p431 : P 431 := by change Nat.Prime 431;norm_num
private theorem p433 : P 433 := by change Nat.Prime 433;norm_num
private theorem p439 : P 439 := by change Nat.Prime 439;norm_num
private theorem p443 : P 443 := by change Nat.Prime 443;norm_num
private theorem p449 : P 449 := by change Nat.Prime 449;norm_num
private theorem p457 : P 457 := by change Nat.Prime 457;norm_num
private theorem p461 : P 461 := by change Nat.Prime 461;norm_num
private theorem p467 : P 467 := by change Nat.Prime 467;norm_num
private theorem p479 : P 479 := by change Nat.Prime 479;norm_num
private theorem p487 : P 487 := by change Nat.Prime 487;norm_num
private theorem p491 : P 491 := by change Nat.Prime 491;norm_num
private theorem p499 : P 499 := by change Nat.Prime 499;norm_num
private theorem p503 : P 503 := by change Nat.Prime 503;norm_num
private theorem p509 : P 509 := by change Nat.Prime 509;norm_num
private theorem p521 : P 521 := by change Nat.Prime 521;norm_num
private theorem p523 : P 523 := by change Nat.Prime 523;norm_num
private theorem p547 : P 547 := by change Nat.Prime 547;norm_num
private theorem p557 : P 557 := by change Nat.Prime 557;norm_num
private theorem p563 : P 563 := by change Nat.Prime 563;norm_num
private theorem p569 : P 569 := by change Nat.Prime 569;norm_num
private theorem p571 : P 571 := by change Nat.Prime 571;norm_num
private theorem p587 : P 587 := by change Nat.Prime 587;norm_num
private theorem p593 : P 593 := by change Nat.Prime 593;norm_num
private theorem p599 : P 599 := by change Nat.Prime 599;norm_num
private theorem p601 : P 601 := by change Nat.Prime 601;norm_num
private theorem p617 : P 617 := by change Nat.Prime 617;norm_num
private theorem p619 : P 619 := by change Nat.Prime 619;norm_num
private theorem p643 : P 643 := by change Nat.Prime 643;norm_num
private theorem p647 : P 647 := by change Nat.Prime 647;norm_num
private theorem p653 : P 653 := by change Nat.Prime 653;norm_num
private theorem p659 : P 659 := by change Nat.Prime 659;norm_num
private theorem p661 : P 661 := by change Nat.Prime 661;norm_num
private theorem p673 : P 673 := by change Nat.Prime 673;norm_num
private theorem p677 : P 677 := by change Nat.Prime 677;norm_num
private theorem p683 : P 683 := by change Nat.Prime 683;norm_num
private theorem p701 : P 701 := by change Nat.Prime 701;norm_num
private theorem p709 : P 709 := by change Nat.Prime 709;norm_num
private theorem p719 : P 719 := by change Nat.Prime 719;norm_num
private theorem p727 : P 727 := by change Nat.Prime 727;norm_num
private theorem p739 : P 739 := by change Nat.Prime 739;norm_num
private theorem p743 : P 743 := by change Nat.Prime 743;norm_num
private theorem p751 : P 751 := by change Nat.Prime 751;norm_num
private theorem p757 : P 757 := by change Nat.Prime 757;norm_num
private theorem p761 : P 761 := by change Nat.Prime 761;norm_num
private theorem p787 : P 787 := by change Nat.Prime 787;norm_num
private theorem p797 : P 797 := by change Nat.Prime 797;norm_num
private theorem p809 : P 809 := by change Nat.Prime 809;norm_num
private theorem p811 : P 811 := by change Nat.Prime 811;norm_num
private theorem p823 : P 823 := by change Nat.Prime 823;norm_num
private theorem p829 : P 829 := by change Nat.Prime 829;norm_num
private theorem p839 : P 839 := by change Nat.Prime 839;norm_num
private theorem p853 : P 853 := by change Nat.Prime 853;norm_num
private theorem p857 : P 857 := by change Nat.Prime 857;norm_num
private theorem p863 : P 863 := by change Nat.Prime 863;norm_num
private theorem p877 : P 877 := by change Nat.Prime 877;norm_num
private theorem p911 : P 911 := by change Nat.Prime 911;norm_num
private theorem p919 : P 919 := by change Nat.Prime 919;norm_num
private theorem p929 : P 929 := by change Nat.Prime 929;norm_num
private theorem p941 : P 941 := by change Nat.Prime 941;norm_num
private theorem p953 : P 953 := by change Nat.Prime 953;norm_num
private theorem p967 : P 967 := by change Nat.Prime 967;norm_num
private theorem p977 : P 977 := by change Nat.Prime 977;norm_num
private theorem p983 : P 983 := by change Nat.Prime 983;norm_num
private theorem p997 : P 997 := by change Nat.Prime 997;norm_num
private theorem p1009 : P 1009 := by change Nat.Prime 1009;norm_num
private theorem p1013 : P 1013 := by change Nat.Prime 1013;norm_num
private theorem p1019 : P 1019 := by change Nat.Prime 1019;norm_num
private theorem p1021 : P 1021 := by change Nat.Prime 1021;norm_num
private theorem p1031 : P 1031 := by change Nat.Prime 1031;norm_num
private theorem p1033 : P 1033 := by change Nat.Prime 1033;norm_num
private theorem p1039 : P 1039 := by change Nat.Prime 1039;norm_num
private theorem p1061 : P 1061 := by change Nat.Prime 1061;norm_num
private theorem p1063 : P 1063 := by change Nat.Prime 1063;norm_num
private theorem p1069 : P 1069 := by change Nat.Prime 1069;norm_num
private theorem p1091 : P 1091 := by change Nat.Prime 1091;norm_num
private theorem p1093 : P 1093 := by change Nat.Prime 1093;norm_num
private theorem p1103 : P 1103 := by change Nat.Prime 1103;norm_num
private theorem p1109 : P 1109 := by change Nat.Prime 1109;norm_num
private theorem p1117 : P 1117 := by change Nat.Prime 1117;norm_num
private theorem p1123 : P 1123 := by change Nat.Prime 1123;norm_num
private theorem p1129 : P 1129 := by change Nat.Prime 1129;norm_num
private theorem p1151 : P 1151 := by change Nat.Prime 1151;norm_num
private theorem p1163 : P 1163 := by change Nat.Prime 1163;norm_num
private theorem p1171 : P 1171 := by change Nat.Prime 1171;norm_num
private theorem p1187 : P 1187 := by change Nat.Prime 1187;norm_num
private theorem p1193 : P 1193 := by change Nat.Prime 1193;norm_num
private theorem p1201 : P 1201 := by change Nat.Prime 1201;norm_num
private theorem p1229 : P 1229 := by change Nat.Prime 1229;norm_num
private theorem p1231 : P 1231 := by change Nat.Prime 1231;norm_num
private theorem p1237 : P 1237 := by change Nat.Prime 1237;norm_num
private theorem p1249 : P 1249 := by change Nat.Prime 1249;norm_num
private theorem p1277 : P 1277 := by change Nat.Prime 1277;norm_num
private theorem p1279 : P 1279 := by change Nat.Prime 1279;norm_num
private theorem p1289 : P 1289 := by change Nat.Prime 1289;norm_num
private theorem p1291 : P 1291 := by change Nat.Prime 1291;norm_num
private theorem p1297 : P 1297 := by change Nat.Prime 1297;norm_num
private theorem p1301 : P 1301 := by change Nat.Prime 1301;norm_num
private theorem p1307 : P 1307 := by change Nat.Prime 1307;norm_num
private theorem p1321 : P 1321 := by change Nat.Prime 1321;norm_num
private theorem p1327 : P 1327 := by change Nat.Prime 1327;norm_num
private theorem p1361 : P 1361 := by change Nat.Prime 1361;norm_num
private theorem p1367 : P 1367 := by change Nat.Prime 1367;norm_num
private theorem p1373 : P 1373 := by change Nat.Prime 1373;norm_num
private theorem p1399 : P 1399 := by change Nat.Prime 1399;norm_num
private theorem p1423 : P 1423 := by change Nat.Prime 1423;norm_num
private theorem p1427 : P 1427 := by change Nat.Prime 1427;norm_num
private theorem p1433 : P 1433 := by change Nat.Prime 1433;norm_num
private theorem p1439 : P 1439 := by change Nat.Prime 1439;norm_num
private theorem p1459 : P 1459 := by change Nat.Prime 1459;norm_num
private theorem p1471 : P 1471 := by change Nat.Prime 1471;norm_num
private theorem p1487 : P 1487 := by change Nat.Prime 1487;norm_num
private theorem p1489 : P 1489 := by change Nat.Prime 1489;norm_num
private theorem p1493 : P 1493 := by change Nat.Prime 1493;norm_num
private theorem p1523 : P 1523 := by change Nat.Prime 1523;norm_num
private theorem p1531 : P 1531 := by change Nat.Prime 1531;norm_num
private theorem p1543 : P 1543 := by change Nat.Prime 1543;norm_num
private theorem p1549 : P 1549 := by change Nat.Prime 1549;norm_num
private theorem p1567 : P 1567 := by change Nat.Prime 1567;norm_num
private theorem p1571 : P 1571 := by change Nat.Prime 1571;norm_num
private theorem p1579 : P 1579 := by change Nat.Prime 1579;norm_num
private theorem p1597 : P 1597 := by change Nat.Prime 1597;norm_num
private theorem p1601 : P 1601 := by change Nat.Prime 1601;norm_num
private theorem p1609 : P 1609 := by change Nat.Prime 1609;norm_num
private theorem p1613 : P 1613 := by change Nat.Prime 1613;norm_num
private theorem p1619 : P 1619 := by change Nat.Prime 1619;norm_num
private theorem p1657 : P 1657 := by change Nat.Prime 1657;norm_num
private theorem p1667 : P 1667 := by change Nat.Prime 1667;norm_num
private theorem p1693 : P 1693 := by change Nat.Prime 1693;norm_num
private theorem p1723 : P 1723 := by change Nat.Prime 1723;norm_num
private theorem p1733 : P 1733 := by change Nat.Prime 1733;norm_num
private theorem p1741 : P 1741 := by change Nat.Prime 1741;norm_num
private theorem p1753 : P 1753 := by change Nat.Prime 1753;norm_num
private theorem p1759 : P 1759 := by change Nat.Prime 1759;norm_num
private theorem p1777 : P 1777 := by change Nat.Prime 1777;norm_num
private theorem p1787 : P 1787 := by change Nat.Prime 1787;norm_num
private theorem p1789 : P 1789 := by change Nat.Prime 1789;norm_num
private theorem p1847 : P 1847 := by change Nat.Prime 1847;norm_num
private theorem p1871 : P 1871 := by change Nat.Prime 1871;norm_num
private theorem p1877 : P 1877 := by change Nat.Prime 1877;norm_num
private theorem p1879 : P 1879 := by change Nat.Prime 1879;norm_num
private theorem p1889 : P 1889 := by change Nat.Prime 1889;norm_num
private theorem p1933 : P 1933 := by change Nat.Prime 1933;norm_num
private theorem p1949 : P 1949 := by change Nat.Prime 1949;norm_num
private theorem p1973 : P 1973 := by change Nat.Prime 1973;norm_num
private theorem p1997 : P 1997 := by change Nat.Prime 1997;norm_num
private theorem p2017 : P 2017 := by change Nat.Prime 2017;norm_num
private theorem p2039 : P 2039 := by change Nat.Prime 2039;norm_num
private theorem p2053 : P 2053 := by change Nat.Prime 2053;norm_num
private theorem p2063 : P 2063 := by change Nat.Prime 2063;norm_num
private theorem p2081 : P 2081 := by change Nat.Prime 2081;norm_num
private theorem p2083 : P 2083 := by change Nat.Prime 2083;norm_num
private theorem p2087 : P 2087 := by change Nat.Prime 2087;norm_num
private theorem p2099 : P 2099 := by change Nat.Prime 2099;norm_num
private theorem p2137 : P 2137 := by change Nat.Prime 2137;norm_num
private theorem p2221 : P 2221 := by change Nat.Prime 2221;norm_num
private theorem p2251 : P 2251 := by change Nat.Prime 2251;norm_num
private theorem p2267 : P 2267 := by change Nat.Prime 2267;norm_num
private theorem p2269 : P 2269 := by change Nat.Prime 2269;norm_num
private theorem p2281 : P 2281 := by change Nat.Prime 2281;norm_num
private theorem p2309 : P 2309 := by change Nat.Prime 2309;norm_num
private theorem p2333 : P 2333 := by change Nat.Prime 2333;norm_num
private theorem p2339 : P 2339 := by change Nat.Prime 2339;norm_num
private theorem p2341 : P 2341 := by change Nat.Prime 2341;norm_num
private theorem p2371 : P 2371 := by change Nat.Prime 2371;norm_num
private theorem p2381 : P 2381 := by change Nat.Prime 2381;norm_num
private theorem p2389 : P 2389 := by change Nat.Prime 2389;norm_num
private theorem p2399 : P 2399 := by change Nat.Prime 2399;norm_num
private theorem p2437 : P 2437 := by change Nat.Prime 2437;norm_num
private theorem p2441 : P 2441 := by change Nat.Prime 2441;norm_num
private theorem p2447 : P 2447 := by change Nat.Prime 2447;norm_num
private theorem p2543 : P 2543 := by change Nat.Prime 2543;norm_num
private theorem p2551 : P 2551 := by change Nat.Prime 2551;norm_num
private theorem p2647 : P 2647 := by change Nat.Prime 2647;norm_num
private theorem p2657 : P 2657 := by change Nat.Prime 2657;norm_num
private theorem p2663 : P 2663 := by change Nat.Prime 2663;norm_num
private theorem p2687 : P 2687 := by change Nat.Prime 2687;norm_num
private theorem p2711 : P 2711 := by change Nat.Prime 2711;norm_num
private theorem p2753 : P 2753 := by change Nat.Prime 2753;norm_num
private theorem p2789 : P 2789 := by change Nat.Prime 2789;norm_num
private theorem p2791 : P 2791 := by change Nat.Prime 2791;norm_num
private theorem p2797 : P 2797 := by change Nat.Prime 2797;norm_num
private theorem p2803 : P 2803 := by change Nat.Prime 2803;norm_num
private theorem p2837 : P 2837 := by change Nat.Prime 2837;norm_num
private theorem p2861 : P 2861 := by change Nat.Prime 2861;norm_num
private theorem p2879 : P 2879 := by change Nat.Prime 2879;norm_num
private theorem p2917 : P 2917 := by change Nat.Prime 2917;norm_num
private theorem p2927 : P 2927 := by change Nat.Prime 2927;norm_num
private theorem p2957 : P 2957 := by change Nat.Prime 2957;norm_num
private theorem p2963 : P 2963 := by change Nat.Prime 2963;norm_num
private theorem p2969 : P 2969 := by change Nat.Prime 2969;norm_num
private theorem p2971 : P 2971 := by change Nat.Prime 2971;norm_num
private theorem p3001 : P 3001 := by change Nat.Prime 3001;norm_num
private theorem p3019 : P 3019 := by change Nat.Prime 3019;norm_num
private theorem p3079 : P 3079 := by change Nat.Prime 3079;norm_num
private theorem p3089 : P 3089 := by change Nat.Prime 3089;norm_num
private theorem p3119 : P 3119 := by change Nat.Prime 3119;norm_num
private theorem p3169 : P 3169 := by change Nat.Prime 3169;norm_num
private theorem p3187 : P 3187 := by change Nat.Prime 3187;norm_num
private theorem p3203 : P 3203 := by change Nat.Prime 3203;norm_num
private theorem p3221 : P 3221 := by change Nat.Prime 3221;norm_num
private theorem p3307 : P 3307 := by change Nat.Prime 3307;norm_num
private theorem p3331 : P 3331 := by change Nat.Prime 3331;norm_num
private theorem p3343 : P 3343 := by change Nat.Prime 3343;norm_num
private theorem p3347 : P 3347 := by change Nat.Prime 3347;norm_num
private theorem p3361 : P 3361 := by change Nat.Prime 3361;norm_num
private theorem p3371 : P 3371 := by change Nat.Prime 3371;norm_num
private theorem p3389 : P 3389 := by change Nat.Prime 3389;norm_num
private theorem p3461 : P 3461 := by change Nat.Prime 3461;norm_num
private theorem p3529 : P 3529 := by change Nat.Prime 3529;norm_num
private theorem p3559 : P 3559 := by change Nat.Prime 3559;norm_num
private theorem p3583 : P 3583 := by change Nat.Prime 3583;norm_num
private theorem p3613 : P 3613 := by change Nat.Prime 3613;norm_num
private theorem p3617 : P 3617 := by change Nat.Prime 3617;norm_num
private theorem p3691 : P 3691 := by change Nat.Prime 3691;norm_num
private theorem p3719 : P 3719 := by change Nat.Prime 3719;norm_num
private theorem p3851 : P 3851 := by change Nat.Prime 3851;norm_num
private theorem p3881 : P 3881 := by change Nat.Prime 3881;norm_num
private theorem p3907 : P 3907 := by change Nat.Prime 3907;norm_num
private theorem p3923 : P 3923 := by change Nat.Prime 3923;norm_num
private theorem p4127 : P 4127 := by change Nat.Prime 4127;norm_num
private theorem p4157 : P 4157 := by change Nat.Prime 4157;norm_num
private theorem p4229 : P 4229 := by change Nat.Prime 4229;norm_num
private theorem p4241 : P 4241 := by change Nat.Prime 4241;norm_num
private theorem p4339 : P 4339 := by change Nat.Prime 4339;norm_num
private theorem p4363 : P 4363 := by change Nat.Prime 4363;norm_num
private theorem p4463 : P 4463 := by change Nat.Prime 4463;norm_num
private theorem p4583 : P 4583 := by change Nat.Prime 4583;norm_num
private theorem p4657 : P 4657 := by change Nat.Prime 4657;norm_num
private theorem p4663 : P 4663 := by change Nat.Prime 4663;norm_num
private theorem p4723 : P 4723 := by change Nat.Prime 4723;norm_num
private theorem p4759 : P 4759 := by change Nat.Prime 4759;norm_num
private theorem p4783 : P 4783 := by change Nat.Prime 4783;norm_num
private theorem p4787 : P 4787 := by change Nat.Prime 4787;norm_num
private theorem p4789 : P 4789 := by change Nat.Prime 4789;norm_num
private theorem p4793 : P 4793 := by change Nat.Prime 4793;norm_num
private theorem p4801 : P 4801 := by change Nat.Prime 4801;norm_num
private theorem p4813 : P 4813 := by change Nat.Prime 4813;norm_num
private theorem p4877 : P 4877 := by change Nat.Prime 4877;norm_num
private theorem p4909 : P 4909 := by change Nat.Prime 4909;norm_num
private theorem p4967 : P 4967 := by change Nat.Prime 4967;norm_num
private theorem p4973 : P 4973 := by change Nat.Prime 4973;norm_num
private theorem p4999 : P 4999 := by change Nat.Prime 4999;norm_num
private theorem p5101 : P 5101 := by change Nat.Prime 5101;norm_num
private theorem p5113 : P 5113 := by change Nat.Prime 5113;norm_num
private theorem p5443 : P 5443 := by change Nat.Prime 5443;norm_num
private theorem p5479 : P 5479 := by change Nat.Prime 5479;norm_num
private theorem p5501 : P 5501 := by change Nat.Prime 5501;norm_num
private theorem p5519 : P 5519 := by change Nat.Prime 5519;norm_num
private theorem p5563 : P 5563 := by change Nat.Prime 5563;norm_num
private theorem p5581 : P 5581 := by change Nat.Prime 5581;norm_num
private theorem p5659 : P 5659 := by change Nat.Prime 5659;norm_num
private theorem p5839 : P 5839 := by change Nat.Prime 5839;norm_num
private theorem p5857 : P 5857 := by change Nat.Prime 5857;norm_num
private theorem p6271 : P 6271 := by change Nat.Prime 6271;norm_num
private theorem p6311 : P 6311 := by change Nat.Prime 6311;norm_num
private theorem p6359 : P 6359 := by change Nat.Prime 6359;norm_num
private theorem p6397 : P 6397 := by change Nat.Prime 6397;norm_num
private theorem p6449 : P 6449 := by change Nat.Prime 6449;norm_num
private theorem p6481 : P 6481 := by change Nat.Prime 6481;norm_num
private theorem p6607 : P 6607 := by change Nat.Prime 6607;norm_num
private theorem p6661 : P 6661 := by change Nat.Prime 6661;norm_num
private theorem p6673 : P 6673 := by change Nat.Prime 6673;norm_num
private theorem p6709 : P 6709 := by change Nat.Prime 6709;norm_num
private theorem p6883 : P 6883 := by change Nat.Prime 6883;norm_num
private theorem p6961 : P 6961 := by change Nat.Prime 6961;norm_num
private theorem p7207 : P 7207 := by change Nat.Prime 7207;norm_num
private theorem p7243 : P 7243 := by change Nat.Prime 7243;norm_num
private theorem p7309 : P 7309 := by change Nat.Prime 7309;norm_num
private theorem p7321 : P 7321 := by change Nat.Prime 7321;norm_num
private theorem p7523 : P 7523 := by change Nat.Prime 7523;norm_num
private theorem p7583 : P 7583 := by change Nat.Prime 7583;norm_num
private theorem p7867 : P 7867 := by change Nat.Prime 7867;norm_num
private theorem p7879 : P 7879 := by change Nat.Prime 7879;norm_num
private theorem p8011 : P 8011 := by change Nat.Prime 8011;norm_num
private theorem p8161 : P 8161 := by change Nat.Prime 8161;norm_num
private theorem p8377 : P 8377 := by change Nat.Prime 8377;norm_num
private theorem p8419 : P 8419 := by change Nat.Prime 8419;norm_num
private theorem p8467 : P 8467 := by change Nat.Prime 8467;norm_num
private theorem p8819 : P 8819 := by change Nat.Prime 8819;norm_num
private theorem p9281 : P 9281 := by change Nat.Prime 9281;norm_num
private theorem p9319 : P 9319 := by change Nat.Prime 9319;norm_num
private theorem p9433 : P 9433 := by change Nat.Prime 9433;norm_num
private theorem p9781 : P 9781 := by change Nat.Prime 9781;norm_num
private theorem p10099 : P 10099 := by change Nat.Prime 10099;norm_num
private theorem p10343 : P 10343 := by change Nat.Prime 10343;norm_num
private theorem p10499 : P 10499 := by change Nat.Prime 10499;norm_num
private theorem p10607 : P 10607 := by change Nat.Prime 10607;norm_num
private theorem p10909 : P 10909 := by change Nat.Prime 10909;norm_num
private theorem p11071 : P 11071 := by change Nat.Prime 11071;norm_num
private theorem p11161 : P 11161 := by change Nat.Prime 11161;norm_num
private theorem p11317 : P 11317 := by change Nat.Prime 11317;norm_num
private theorem p11677 : P 11677 := by change Nat.Prime 11677;norm_num
private theorem p12253 : P 12253 := by change Nat.Prime 12253;norm_num
private theorem p12301 : P 12301 := by change Nat.Prime 12301;norm_num
private theorem p12343 : P 12343 := by change Nat.Prime 12343;norm_num
private theorem p12539 : P 12539 := by change Nat.Prime 12539;norm_num
private theorem p12541 : P 12541 := by change Nat.Prime 12541;norm_num
private theorem p12601 : P 12601 := by change Nat.Prime 12601;norm_num
private theorem p12809 : P 12809 := by change Nat.Prime 12809;norm_num
private theorem p12899 : P 12899 := by change Nat.Prime 12899;norm_num
private theorem p12973 : P 12973 := by change Nat.Prime 12973;norm_num
private theorem p13109 : P 13109 := by change Nat.Prime 13109;norm_num
private theorem p13163 : P 13163 := by change Nat.Prime 13163;norm_num
private theorem p13249 : P 13249 := by change Nat.Prime 13249;norm_num
private theorem p13669 : P 13669 := by change Nat.Prime 13669;norm_num
private theorem p13691 : P 13691 := by change Nat.Prime 13691;norm_num
private theorem p13759 : P 13759 := by change Nat.Prime 13759;norm_num
private theorem p13789 : P 13789 := by change Nat.Prime 13789;norm_num
private theorem p14011 : P 14011 := by change Nat.Prime 14011;norm_num
private theorem p14669 : P 14669 := by change Nat.Prime 14669;norm_num
private theorem p14723 : P 14723 := by change Nat.Prime 14723;norm_num
private theorem p15091 : P 15091 := by change Nat.Prime 15091;norm_num
private theorem p15139 : P 15139 := by change Nat.Prime 15139;norm_num
private theorem p15937 : P 15937 := by change Nat.Prime 15937;norm_num
private theorem p16267 : P 16267 := by change Nat.Prime 16267;norm_num
private theorem p16673 : P 16673 := by change Nat.Prime 16673;norm_num
private theorem p16931 : P 16931 := by change Nat.Prime 16931;norm_num
private theorem p17041 : P 17041 := by change Nat.Prime 17041;norm_num
private theorem p17443 : P 17443 := by change Nat.Prime 17443;norm_num
private theorem p17551 : P 17551 := by change Nat.Prime 17551;norm_num
private theorem p17749 : P 17749 := by change Nat.Prime 17749;norm_num
private theorem p19051 : P 19051 := by change Nat.Prime 19051;norm_num
private theorem p20113 : P 20113 := by change Nat.Prime 20113;norm_num
private theorem p20359 : P 20359 := by change Nat.Prime 20359;norm_num
private theorem p20807 : P 20807 := by change Nat.Prime 20807;norm_num
private theorem p20899 : P 20899 := by change Nat.Prime 20899;norm_num
private theorem p21379 : P 21379 := by change Nat.Prime 21379;norm_num
private theorem p22133 : P 22133 := by change Nat.Prime 22133;norm_num
private theorem p22817 : P 22817 := by change Nat.Prime 22817;norm_num
private theorem p23189 : P 23189 := by change Nat.Prime 23189;norm_num
private theorem p23509 : P 23509 := by change Nat.Prime 23509;norm_num
private theorem p24151 : P 24151 := by change Nat.Prime 24151;norm_num
private theorem p27011 : P 27011 := by change Nat.Prime 27011;norm_num
private theorem p27067 : P 27067 := by change Nat.Prime 27067;norm_num
private theorem p27779 : P 27779 := by change Nat.Prime 27779;norm_num
private theorem p28687 : P 28687 := by change Nat.Prime 28687;norm_num
private theorem p28927 : P 28927 := by change Nat.Prime 28927;norm_num
private theorem p29131 : P 29131 := by change Nat.Prime 29131;norm_num
private theorem p29723 : P 29723 := by change Nat.Prime 29723;norm_num
private theorem p30871 : P 30871 := by change Nat.Prime 30871;norm_num
private theorem p32029 : P 32029 := by change Nat.Prime 32029;norm_num
private theorem p32479 : P 32479 := by change Nat.Prime 32479;norm_num
private theorem p33203 : P 33203 := by change Nat.Prime 33203;norm_num
private theorem p33641 : P 33641 := by change Nat.Prime 33641;norm_num
private theorem p34031 : P 34031 := by change Nat.Prime 34031;norm_num
private theorem p35977 : P 35977 := by change Nat.Prime 35977;norm_num
private theorem p37123 : P 37123 := by change Nat.Prime 37123;norm_num
private theorem p38449 : P 38449 := by change Nat.Prime 38449;norm_num
private theorem p38501 : P 38501 := by change Nat.Prime 38501;norm_num
private theorem p39199 : P 39199 := by change Nat.Prime 39199;norm_num
private theorem p39251 : P 39251 := by change Nat.Prime 39251;norm_num
private theorem p41149 : P 41149 := by change Nat.Prime 41149;norm_num
private theorem p41771 : P 41771 := by change Nat.Prime 41771;norm_num
private theorem p44119 : P 44119 := by change Nat.Prime 44119;norm_num
private theorem p44701 : P 44701 := by change Nat.Prime 44701;norm_num
private theorem p45533 : P 45533 := by change Nat.Prime 45533;norm_num
private theorem p45613 : P 45613 := by change Nat.Prime 45613;norm_num
private theorem p46307 : P 46307 := by change Nat.Prime 46307;norm_num
private theorem p47017 : P 47017 := by change Nat.Prime 47017;norm_num
private theorem p47977 : P 47977 := by change Nat.Prime 47977;norm_num
private theorem p49417 : P 49417 := by change Nat.Prime 49417;norm_num
private theorem p49531 : P 49531 := by change Nat.Prime 49531;norm_num
private theorem p51239 : P 51239 := by change Nat.Prime 51239;norm_num
private theorem p52289 : P 52289 := by change Nat.Prime 52289;norm_num
private theorem p52489 : P 52489 := by change Nat.Prime 52489;norm_num
private theorem p54377 : P 54377 := by change Nat.Prime 54377;norm_num
private theorem p55171 : P 55171 := by change Nat.Prime 55171;norm_num
private theorem p55807 : P 55807 := by change Nat.Prime 55807;norm_num
private theorem p57397 : P 57397 := by change Nat.Prime 57397;norm_num
private theorem p57853 : P 57853 := by change Nat.Prime 57853;norm_num
private theorem p58171 : P 58171 := by change Nat.Prime 58171;norm_num
private theorem p63337 : P 63337 := by change Nat.Prime 63337;norm_num
private theorem p63527 : P 63527 := by change Nat.Prime 63527;norm_num
private theorem p67399 : P 67399 := by change Nat.Prime 67399;norm_num
private theorem p69193 : P 69193 := by change Nat.Prime 69193;norm_num
private theorem p69833 : P 69833 := by change Nat.Prime 69833;norm_num
private theorem p69959 : P 69959 := by change Nat.Prime 69959;norm_num
private theorem p70309 : P 70309 := by change Nat.Prime 70309;norm_num
private theorem p70999 : P 70999 := by change Nat.Prime 70999;norm_num
private theorem p71389 : P 71389 := by change Nat.Prime 71389;norm_num
private theorem p71983 : P 71983 := by change Nat.Prime 71983;norm_num
private theorem p76253 : P 76253 := by change Nat.Prime 76253;norm_num
private theorem p76873 : P 76873 := by change Nat.Prime 76873;norm_num
private theorem p78607 : P 78607 := by change Nat.Prime 78607;norm_num
private theorem p78697 : P 78697 := by change Nat.Prime 78697;norm_num
private theorem p85669 : P 85669 := by change Nat.Prime 85669;norm_num
private theorem p87323 : P 87323 := by change Nat.Prime 87323;norm_num
private theorem p88259 : P 88259 := by change Nat.Prime 88259;norm_num
private theorem p91969 : P 91969 := by change Nat.Prime 91969;norm_num
private theorem p92119 : P 92119 := by change Nat.Prime 92119;norm_num
private theorem p94033 : P 94033 := by change Nat.Prime 94033;norm_num
private theorem p94057 : P 94057 := by change Nat.Prime 94057;norm_num
private theorem p97127 : P 97127 := by change Nat.Prime 97127;norm_num
private theorem p98369 : P 98369 := by change Nat.Prime 98369;norm_num
private theorem p100183 : P 100183 := verified 3 (.c p2 (.c p3 (.c p59 (.c p283 .e)))) (by decide +kernel)
private theorem p100279 : P 100279 := verified 3 (.c p2 (.r 4 p3 (.c p619 .e))) (by decide +kernel)
private theorem p102607 : P 102607 := verified 5 (.c p2 (.c p3 (.r 2 p7 (.c p349 .e)))) (by decide +kernel)
private theorem p107747 : P 107747 := verified 2 (.c p2 (.c p17 (.c p3169 .e))) (by decide +kernel)
private theorem p110731 : P 110731 := verified 2 (.c p2 (.c p3 (.c p5 (.c p3691 .e)))) (by decide +kernel)
private theorem p112691 : P 112691 := verified 2 (.c p2 (.c p5 (.c p59 (.c p191 .e)))) (by decide +kernel)
private theorem p118891 : P 118891 := verified 10 (.c p2 (.r 2 p3 (.c p5 (.c p1321 .e)))) (by decide +kernel)
private theorem p118927 : P 118927 := verified 3 (.c p2 (.r 2 p3 (.c p6607 .e))) (by decide +kernel)
private theorem p121687 : P 121687 := verified 5 (.c p2 (.c p3 (.c p17 (.c p1193 .e)))) (by decide +kernel)
private theorem p122741 : P 122741 := verified 2 (.r 2 p2 (.c p5 (.c p17 (.r 2 p19 .e)))) (by decide +kernel)
private theorem p129083 : P 129083 := verified 2 (.c p2 (.c p233 (.c p277 .e))) (by decide +kernel)
private theorem p130633 : P 130633 := verified 10 (.r 3 p2 (.c p3 (.c p5443 .e))) (by decide +kernel)
private theorem p131779 : P 131779 := verified 2 (.c p2 (.r 2 p3 (.c p7321 .e))) (by decide +kernel)
private theorem p149269 : P 149269 := verified 2 (.r 2 p2 (.c p3 (.c p7 (.c p1777 .e)))) (by decide +kernel)
private theorem p152407 : P 152407 := verified 3 (.c p2 (.r 2 p3 (.c p8467 .e))) (by decide +kernel)
private theorem p156899 : P 156899 := verified 2 (.c p2 (.r 2 p7 (.c p1601 .e))) (by decide +kernel)
private theorem p162529 : P 162529 := verified 7 (.r 5 p2 (.c p3 (.c p1693 .e))) (by decide +kernel)
private theorem p170767 : P 170767 := verified 3 (.c p2 (.r 2 p3 (.c p53 (.c p179 .e)))) (by decide +kernel)
private theorem p194431 : P 194431 := verified 19 (.c p2 (.c p3 (.c p5 (.c p6481 .e)))) (by decide +kernel)
private theorem p215863 : P 215863 := verified 3 (.c p2 (.c p3 (.c p35977 .e))) (by decide +kernel)
private theorem p218819 : P 218819 := verified 2 (.c p2 (.c p37 (.c p2957 .e))) (by decide +kernel)
private theorem p221461 : P 221461 := verified 2 (.r 2 p2 (.c p3 (.c p5 (.c p3691 .e)))) (by decide +kernel)
private theorem p224309 : P 224309 := verified 2 (.r 2 p2 (.c p7 (.c p8011 .e))) (by decide +kernel)
private theorem p230203 : P 230203 := verified 2 (.c p2 (.r 4 p3 (.r 2 p7 (.c p29 .e)))) (by decide +kernel)
private theorem p245149 : P 245149 := verified 2 (.r 2 p2 (.c p3 (.c p31 (.c p659 .e)))) (by decide +kernel)
private theorem p265781 : P 265781 := verified 2 (.r 2 p2 (.c p5 (.c p97 (.c p137 .e)))) (by decide +kernel)
private theorem p267541 : P 267541 := verified 11 (.r 2 p2 (.c p3 (.c p5 (.r 3 p7 (.c p13 .e))))) (by decide +kernel)
private theorem p275783 : P 275783 := verified 5 (.c p2 (.c p13 (.c p10607 .e))) (by decide +kernel)
private theorem p276041 : P 276041 := verified 3 (.r 3 p2 (.c p5 (.c p67 (.c p103 .e)))) (by decide +kernel)
private theorem p277051 : P 277051 := verified 2 (.c p2 (.c p3 (.r 2 p5 (.c p1847 .e)))) (by decide +kernel)
private theorem p278269 : P 278269 := verified 6 (.r 2 p2 (.c p3 (.c p23189 .e))) (by decide +kernel)
private theorem p280817 : P 280817 := verified 3 (.r 4 p2 (.c p17551 .e)) (by decide +kernel)
private theorem p296503 : P 296503 := verified 3 (.c p2 (.c p3 (.c p49417 .e))) (by decide +kernel)
private theorem p316663 : P 316663 := verified 3 (.c p2 (.c p3 (.c p89 (.c p593 .e)))) (by decide +kernel)
private theorem p329059 : P 329059 := verified 2 (.c p2 (.r 2 p3 (.c p101 (.c p181 .e)))) (by decide +kernel)
private theorem p336727 : P 336727 := verified 3 (.c p2 (.r 2 p3 (.c p13 (.c p1439 .e)))) (by decide +kernel)
private theorem p349291 : P 349291 := verified 3 (.c p2 (.r 2 p3 (.c p5 (.c p3881 .e)))) (by decide +kernel)
private theorem p352951 : P 352951 := verified 3 (.c p2 (.c p3 (.r 2 p5 (.c p13 (.c p181 .e))))) (by decide +kernel)
private theorem p354271 : P 354271 := verified 3 (.c p2 (.c p3 (.c p5 (.r 2 p7 (.c p241 .e))))) (by decide +kernel)
private theorem p366463 : P 366463 := verified 3 (.c p2 (.r 2 p3 (.c p20359 .e))) (by decide +kernel)
private theorem p380657 : P 380657 := verified 3 (.r 4 p2 (.c p37 (.c p643 .e))) (by decide +kernel)
private theorem p385589 : P 385589 := verified 2 (.r 2 p2 (.c p7 (.c p47 (.c p293 .e)))) (by decide +kernel)
private theorem p408631 : P 408631 := verified 3 (.c p2 (.c p3 (.c p5 (.c p53 (.c p257 .e))))) (by decide +kernel)
private theorem p410731 : P 410731 := verified 14 (.c p2 (.c p3 (.c p5 (.c p13691 .e)))) (by decide +kernel)
private theorem p412639 : P 412639 := verified 3 (.c p2 (.c p3 (.c p97 (.c p709 .e)))) (by decide +kernel)
private theorem p415159 : P 415159 := verified 6 (.c p2 (.c p3 (.c p69193 .e))) (by decide +kernel)
private theorem p415577 : P 415577 := verified 3 (.r 3 p2 (.c p7 (.c p41 (.c p181 .e)))) (by decide +kernel)
private theorem p426737 : P 426737 := verified 3 (.r 4 p2 (.c p149 (.c p179 .e))) (by decide +kernel)
private theorem p441109 : P 441109 := verified 2 (.r 2 p2 (.r 2 p3 (.c p12253 .e))) (by decide +kernel)
private theorem p458993 : P 458993 := verified 3 (.r 4 p2 (.c p28687 .e)) (by decide +kernel)
private theorem p461239 : P 461239 := verified 3 (.c p2 (.c p3 (.c p76873 .e))) (by decide +kernel)
private theorem p477637 : P 477637 := verified 6 (.r 2 p2 (.c p3 (.c p53 (.c p751 .e)))) (by decide +kernel)
private theorem p478039 : P 478039 := verified 7 (.c p2 (.c p3 (.c p11 (.c p7243 .e)))) (by decide +kernel)
private theorem p498761 : P 498761 := verified 6 (.r 3 p2 (.c p5 (.c p37 (.c p337 .e)))) (by decide +kernel)
private theorem p506551 : P 506551 := verified 3 (.c p2 (.c p3 (.r 2 p5 (.c p11 (.c p307 .e))))) (by decide +kernel)
private theorem p530197 : P 530197 := verified 5 (.r 2 p2 (.c p3 (.c p17 (.c p23 (.c p113 .e))))) (by decide +kernel)
private theorem p546103 : P 546103 := verified 3 (.c p2 (.r 4 p3 (.c p3371 .e))) (by decide +kernel)
private theorem p556537 : P 556537 := verified 19 (.r 3 p2 (.c p3 (.c p23189 .e))) (by decide +kernel)
private theorem p567991 : P 567991 := verified 3 (.c p2 (.r 2 p3 (.c p5 (.c p6311 .e)))) (by decide +kernel)
private theorem p572657 : P 572657 := verified 3 (.r 4 p2 (.c p7 (.c p5113 .e))) (by decide +kernel)
private theorem p576439 : P 576439 := verified 6 (.c p2 (.c p3 (.c p191 (.c p503 .e)))) (by decide +kernel)
private theorem p581047 : P 581047 := verified 5 (.c p2 (.c p3 (.c p113 (.c p857 .e)))) (by decide +kernel)
private theorem p581599 : P 581599 := verified 3 (.c p2 (.r 2 p3 (.c p79 (.c p409 .e)))) (by decide +kernel)
private theorem p582499 : P 582499 := verified 2 (.c p2 (.r 3 p3 (.c p7 (.c p23 (.c p67 .e))))) (by decide +kernel)
private theorem p582763 : P 582763 := verified 5 (.c p2 (.c p3 (.c p97127 .e))) (by decide +kernel)
private theorem p597781 : P 597781 := verified 2 (.r 2 p2 (.r 6 p3 (.c p5 (.c p41 .e)))) (by decide +kernel)
private theorem p624259 : P 624259 := verified 2 (.c p2 (.r 2 p3 (.c p79 (.c p439 .e)))) (by decide +kernel)
private theorem p624607 : P 624607 := verified 3 (.c p2 (.c p3 (.c p19 (.c p5479 .e)))) (by decide +kernel)
private theorem p626761 : P 626761 := verified 17 (.r 3 p2 (.r 2 p3 (.c p5 (.c p1741 .e)))) (by decide +kernel)
private theorem p627953 : P 627953 := verified 3 (.r 4 p2 (.c p13 (.c p3019 .e))) (by decide +kernel)
private theorem p636547 : P 636547 := verified 2 (.c p2 (.c p3 (.c p277 (.c p383 .e)))) (by decide +kernel)
private theorem p637717 : P 637717 := verified 2 (.r 2 p2 (.c p3 (.c p19 (.c p2797 .e)))) (by decide +kernel)
private theorem p642871 : P 642871 := verified 3 (.c p2 (.r 3 p3 (.c p5 (.c p2381 .e)))) (by decide +kernel)
private theorem p650347 : P 650347 := verified 5 (.c p2 (.c p3 (.c p107 (.c p1013 .e)))) (by decide +kernel)
private theorem p658117 : P 658117 := verified 2 (.r 2 p2 (.r 2 p3 (.c p101 (.c p181 .e)))) (by decide +kernel)
private theorem p659563 : P 659563 := verified 3 (.c p2 (.c p3 (.c p37 (.c p2971 .e)))) (by decide +kernel)
private theorem p663991 : P 663991 := verified 3 (.c p2 (.c p3 (.c p5 (.c p22133 .e)))) (by decide +kernel)
private theorem p667129 : P 667129 := verified 23 (.r 3 p2 (.c p3 (.c p7 (.c p11 (.r 2 p19 .e))))) (by decide +kernel)
private theorem p671851 : P 671851 := verified 11 (.c p2 (.r 2 p3 (.r 2 p5 (.c p1493 .e)))) (by decide +kernel)
private theorem p698053 : P 698053 := verified 6 (.r 2 p2 (.c p3 (.c p58171 .e))) (by decide +kernel)
private theorem p717751 : P 717751 := verified 3 (.c p2 (.r 2 p3 (.r 3 p5 (.c p11 (.c p29 .e))))) (by decide +kernel)
private theorem p735473 : P 735473 := verified 3 (.r 4 p2 (.c p43 (.c p1069 .e))) (by decide +kernel)
private theorem p736951 : P 736951 := verified 19 (.c p2 (.c p3 (.r 2 p5 (.r 3 p17 .e)))) (by decide +kernel)
private theorem p774853 : P 774853 := verified 2 (.r 2 p2 (.c p3 (.c p13 (.c p4967 .e)))) (by decide +kernel)
private theorem p783799 : P 783799 := verified 3 (.c p2 (.c p3 (.c p130633 .e))) (by decide +kernel)
private theorem p802231 : P 802231 := verified 6 (.c p2 (.c p3 (.c p5 (.r 2 p11 (.c p13 (.c p17 .e)))))) (by decide +kernel)
private theorem p809201 : P 809201 := verified 11 (.r 4 p2 (.r 2 p5 (.c p7 (.r 2 p17 .e)))) (by decide +kernel)
private theorem p815669 : P 815669 := verified 2 (.r 2 p2 (.c p7 (.c p29131 .e))) (by decide +kernel)
private theorem p826807 : P 826807 := verified 3 (.c p2 (.c p3 (.c p41 (.c p3361 .e)))) (by decide +kernel)
private theorem p839921 : P 839921 := verified 3 (.r 4 p2 (.c p5 (.c p10499 .e))) (by decide +kernel)
private theorem p857161 : P 857161 := verified 13 (.r 3 p2 (.r 2 p3 (.c p5 (.c p2381 .e)))) (by decide +kernel)
private theorem p860599 : P 860599 := verified 6 (.c p2 (.r 3 p3 (.c p15937 .e))) (by decide +kernel)
private theorem p888799 : P 888799 := verified 3 (.c p2 (.c p3 (.c p41 (.c p3613 .e)))) (by decide +kernel)
private theorem p906949 : P 906949 := verified 2 (.r 2 p2 (.r 2 p3 (.c p7 (.c p59 (.c p61 .e))))) (by decide +kernel)
private theorem p928453 : P 928453 := verified 5 (.r 2 p2 (.c p3 (.r 2 p7 (.c p1579 .e)))) (by decide +kernel)
private theorem p934597 : P 934597 := verified 2 (.r 2 p2 (.r 2 p3 (.c p13 (.c p1997 .e)))) (by decide +kernel)
private theorem p977539 : P 977539 := verified 2 (.c p2 (.c p3 (.c p191 (.c p853 .e)))) (by decide +kernel)
private theorem p1039327 : P 1039327 := verified 3 (.c p2 (.c p3 (.c p83 (.c p2087 .e)))) (by decide +kernel)
private theorem p1075843 : P 1075843 := verified 3 (.c p2 (.r 4 p3 (.c p29 (.c p229 .e)))) (by decide +kernel)
private theorem p1076191 : P 1076191 := verified 3 (.c p2 (.c p3 (.c p5 (.c p29 (.c p1237 .e))))) (by decide +kernel)
private theorem p1100419 : P 1100419 := verified 2 (.c p2 (.c p3 (.c p11 (.c p16673 .e)))) (by decide +kernel)
private theorem p1153589 : P 1153589 := verified 2 (.r 2 p2 (.c p23 (.c p12539 .e))) (by decide +kernel)
private theorem p1164997 : P 1164997 := verified 2 (.r 2 p2 (.r 3 p3 (.c p7 (.c p23 (.c p67 .e))))) (by decide +kernel)
private theorem p1226993 : P 1226993 := verified 3 (.r 4 p2 (.c p13 (.c p17 (.c p347 .e)))) (by decide +kernel)
private theorem p1254367 : P 1254367 := verified 5 (.c p2 (.r 5 p3 (.c p29 (.c p89 .e)))) (by decide +kernel)
private theorem p1257713 : P 1257713 := verified 3 (.r 4 p2 (.c p78607 .e)) (by decide +kernel)
private theorem p1383391 : P 1383391 := verified 3 (.c p2 (.r 2 p3 (.c p5 (.c p19 (.c p809 .e))))) (by decide +kernel)
private theorem p1434353 : P 1434353 := verified 3 (.r 4 p2 (.c p157 (.c p571 .e))) (by decide +kernel)
private theorem p1463537 : P 1463537 := verified 3 (.r 4 p2 (.c p23 (.c p41 (.c p97 .e)))) (by decide +kernel)
private theorem p1518277 : P 1518277 := verified 2 (.r 2 p2 (.c p3 (.c p23 (.c p5501 .e)))) (by decide +kernel)
private theorem p1536991 : P 1536991 := verified 3 (.c p2 (.c p3 (.c p5 (.c p7 (.c p13 (.c p563 .e)))))) (by decide +kernel)
private theorem p1548997 : P 1548997 := verified 6 (.r 2 p2 (.c p3 (.c p129083 .e))) (by decide +kernel)
private theorem p1552351 : P 1552351 := verified 3 (.c p2 (.c p3 (.r 2 p5 (.c p79 (.c p131 .e))))) (by decide +kernel)
private theorem p1558213 : P 1558213 := verified 2 (.r 2 p2 (.c p3 (.c p89 (.c p1459 .e)))) (by decide +kernel)
private theorem p1588663 : P 1588663 := verified 3 (.c p2 (.r 2 p3 (.c p88259 .e))) (by decide +kernel)
private theorem p1594807 : P 1594807 := verified 5 (.c p2 (.c p3 (.c p157 (.c p1693 .e)))) (by decide +kernel)
private theorem p1613509 : P 1613509 := verified 14 (.r 2 p2 (.c p3 (.c p13 (.c p10343 .e)))) (by decide +kernel)
private theorem p1641713 : P 1641713 := verified 3 (.r 4 p2 (.c p102607 .e)) (by decide +kernel)
private theorem p1656247 : P 1656247 := verified 3 (.c p2 (.c p3 (.c p276041 .e))) (by decide +kernel)
private theorem p1662307 : P 1662307 := verified 2 (.c p2 (.c p3 (.c p277051 .e))) (by decide +kernel)
private theorem p1726903 : P 1726903 := verified 6 (.c p2 (.r 2 p3 (.c p197 (.c p487 .e)))) (by decide +kernel)
private theorem p1818979 : P 1818979 := verified 2 (.c p2 (.c p3 (.r 2 p7 (.c p23 (.c p269 .e))))) (by decide +kernel)
private theorem p1819333 : P 1819333 := verified 2 (.r 2 p2 (.r 2 p3 (.c p97 (.c p521 .e)))) (by decide +kernel)
private theorem p1828549 : P 1828549 := verified 10 (.r 2 p2 (.r 3 p3 (.c p16931 .e))) (by decide +kernel)
private theorem p1863607 : P 1863607 := verified 6 (.c p2 (.c p3 (.c p131 (.c p2371 .e)))) (by decide +kernel)
private theorem p1902833 : P 1902833 := verified 3 (.r 4 p2 (.c p118927 .e)) (by decide +kernel)
private theorem p1957573 : P 1957573 := verified 5 (.r 2 p2 (.r 2 p3 (.c p54377 .e))) (by decide +kernel)
private theorem p1970417 : P 1970417 := verified 3 (.r 4 p2 (.c p7 (.c p73 (.c p241 .e)))) (by decide +kernel)
private theorem p2132407 : P 2132407 := verified 5 (.c p2 (.r 4 p3 (.c p13163 .e))) (by decide +kernel)
private theorem p2138551 : P 2138551 := verified 3 (.c p2 (.c p3 (.r 2 p5 (.c p53 (.c p269 .e))))) (by decide +kernel)
private theorem p2160881 : P 2160881 := verified 6 (.r 4 p2 (.c p5 (.c p27011 .e))) (by decide +kernel)
private theorem p2172343 : P 2172343 := verified 3 (.c p2 (.c p3 (.c p79 (.c p4583 .e)))) (by decide +kernel)
private theorem p2187973 : P 2187973 := verified 2 (.r 2 p2 (.r 5 p3 (.c p2251 .e))) (by decide +kernel)
private theorem p2222321 : P 2222321 := verified 3 (.r 4 p2 (.c p5 (.c p27779 .e))) (by decide +kernel)
private theorem p2224837 : P 2224837 := verified 2 (.r 2 p2 (.r 2 p3 (.c p23 (.c p2687 .e)))) (by decide +kernel)
private theorem p2225393 : P 2225393 := verified 3 (.r 4 p2 (.r 2 p13 (.c p823 .e))) (by decide +kernel)
private theorem p2289349 : P 2289349 := verified 2 (.r 2 p2 (.r 2 p3 (.c p19 (.c p3347 .e)))) (by decide +kernel)
private theorem p2356663 : P 2356663 := verified 3 (.c p2 (.c p3 (.c p7 (.c p11 (.c p5101 .e))))) (by decide +kernel)
private theorem p2372023 : P 2372023 := verified 3 (.c p2 (.r 2 p3 (.c p131779 .e))) (by decide +kernel)
private theorem p2403013 : P 2403013 := verified 2 (.r 2 p2 (.c p3 (.c p43 (.c p4657 .e)))) (by decide +kernel)
private theorem p2431217 : P 2431217 := verified 3 (.r 4 p2 (.c p47 (.c p53 (.c p61 .e)))) (by decide +kernel)
private theorem p2452721 : P 2452721 := verified 3 (.r 4 p2 (.c p5 (.c p23 (.c p31 (.c p43 .e))))) (by decide +kernel)
private theorem p2526721 : P 2526721 := verified 17 (.r 9 p2 (.c p3 (.c p5 (.c p7 (.c p47 .e))))) (by decide +kernel)
private theorem p2533303 : P 2533303 := verified 3 (.c p2 (.r 3 p3 (.c p43 (.c p1091 .e)))) (by decide +kernel)
private theorem p2654917 : P 2654917 := verified 5 (.r 2 p2 (.c p3 (.c p11 (.c p20113 .e)))) (by decide +kernel)
private theorem p2732273 : P 2732273 := verified 3 (.r 4 p2 (.c p170767 .e)) (by decide +kernel)
private theorem p2762437 : P 2762437 := verified 2 (.r 2 p2 (.c p3 (.c p230203 .e))) (by decide +kernel)
private theorem p2796229 : P 2796229 := verified 6 (.r 2 p2 (.r 3 p3 (.c p17 (.c p1523 .e)))) (by decide +kernel)
private theorem p2823607 : P 2823607 := verified 3 (.c p2 (.r 3 p3 (.c p52289 .e))) (by decide +kernel)
private theorem p2824433 : P 2824433 := verified 3 (.r 4 p2 (.c p13 (.c p37 (.c p367 .e)))) (by decide +kernel)
private theorem p2829751 : P 2829751 := verified 3 (.c p2 (.c p3 (.r 3 p5 (.r 3 p7 (.c p11 .e))))) (by decide +kernel)
private theorem p2833093 : P 2833093 := verified 2 (.r 2 p2 (.r 2 p3 (.c p78697 .e))) (by decide +kernel)
private theorem p2846647 : P 2846647 := verified 3 (.c p2 (.r 2 p3 (.r 2 p11 (.c p1307 .e)))) (by decide +kernel)
private theorem p2873029 : P 2873029 := verified 2 (.r 2 p2 (.c p3 (.c p19 (.c p12601 .e)))) (by decide +kernel)
private theorem p2882801 : P 2882801 := verified 3 (.r 4 p2 (.r 2 p5 (.c p7207 .e))) (by decide +kernel)
private theorem p2992567 : P 2992567 := verified 3 (.c p2 (.c p3 (.c p498761 .e))) (by decide +kernel)
private theorem p3241669 : P 3241669 := verified 2 (.r 2 p2 (.c p3 (.c p151 (.c p1789 .e)))) (by decide +kernel)
private theorem p3269047 : P 3269047 := verified 3 (.c p2 (.c p3 (.c p11 (.c p49531 .e)))) (by decide +kernel)
private theorem p3275191 : P 3275191 := verified 3 (.c p2 (.r 2 p3 (.c p5 (.c p151 (.c p241 .e))))) (by decide +kernel)
private theorem p3321271 : P 3321271 := verified 6 (.c p2 (.r 3 p3 (.c p5 (.c p12301 .e)))) (by decide +kernel)
private theorem p3324613 : P 3324613 := verified 2 (.r 2 p2 (.c p3 (.c p277051 .e))) (by decide +kernel)
private theorem p3585733 : P 3585733 := verified 2 (.r 2 p2 (.c p3 (.c p131 (.c p2281 .e)))) (by decide +kernel)
private theorem p3637957 : P 3637957 := verified 2 (.r 2 p2 (.c p3 (.r 2 p7 (.c p23 (.c p269 .e))))) (by decide +kernel)
private theorem p3689911 : P 3689911 := verified 6 (.c p2 (.r 2 p3 (.c p5 (.c p7 (.c p5857 .e))))) (by decide +kernel)
private theorem p3708613 : P 3708613 := verified 2 (.r 2 p2 (.r 3 p3 (.c p23 (.c p1493 .e)))) (by decide +kernel)
private theorem p3760567 : P 3760567 := verified 5 (.c p2 (.c p3 (.c p626761 .e))) (by decide +kernel)
private theorem p3785143 : P 3785143 := verified 5 (.c p2 (.c p3 (.c p19 (.c p33203 .e)))) (by decide +kernel)
private theorem p3831493 : P 3831493 := verified 11 (.r 2 p2 (.c p3 (.c p7 (.c p45613 .e)))) (by decide +kernel)
private theorem p3874231 : P 3874231 := verified 3 (.c p2 (.r 4 p3 (.c p5 (.c p4783 .e)))) (by decide +kernel)
private theorem p3938743 : P 3938743 := verified 3 (.c p2 (.r 2 p3 (.c p218819 .e))) (by decide +kernel)
private theorem p3990967 : P 3990967 := verified 3 (.c p2 (.c p3 (.c p7 (.c p167 (.c p569 .e))))) (by decide +kernel)
private theorem p4052407 : P 4052407 := verified 10 (.c p2 (.c p3 (.c p43 (.c p113 (.c p139 .e))))) (by decide +kernel)
private theorem p4119991 : P 4119991 := verified 6 (.c p2 (.c p3 (.c p5 (.c p7 (.c p23 (.c p853 .e)))))) (by decide +kernel)
private theorem p4368823 : P 4368823 := verified 3 (.c p2 (.c p3 (.r 2 p19 (.c p2017 .e)))) (by decide +kernel)
private theorem p4384183 : P 4384183 := verified 3 (.c p2 (.c p3 (.c p11 (.c p181 (.c p367 .e))))) (by decide +kernel)
private theorem p4411831 : P 4411831 := verified 3 (.c p2 (.c p3 (.c p5 (.c p199 (.c p739 .e))))) (by decide +kernel)
private theorem p4430263 : P 4430263 := verified 5 (.c p2 (.c p3 (.c p233 (.c p3169 .e)))) (by decide +kernel)
private theorem p4543927 : P 4543927 := verified 3 (.c p2 (.c p3 (.c p19 (.c p23 (.c p1733 .e))))) (by decide +kernel)
private theorem p4611511 : P 4611511 := verified 6 (.c p2 (.r 2 p3 (.c p5 (.c p51239 .e)))) (by decide +kernel)
private theorem p4679041 : P 4679041 := verified 21 (.r 7 p2 (.c p3 (.c p5 (.c p2437 .e)))) (by decide +kernel)
private theorem p4851127 : P 4851127 := verified 3 (.c p2 (.r 2 p3 (.c p7 (.c p38501 .e)))) (by decide +kernel)
private theorem p5019649 : P 5019649 := verified 7 (.r 11 p2 (.c p3 (.c p19 (.c p43 .e)))) (by decide +kernel)
private theorem p5053441 : P 5053441 := verified 29 (.r 10 p2 (.c p3 (.c p5 (.c p7 (.c p47 .e))))) (by decide +kernel)
private theorem p5142967 : P 5142967 := verified 6 (.c p2 (.c p3 (.c p857161 .e))) (by decide +kernel)
private theorem p5311927 : P 5311927 := verified 6 (.c p2 (.r 3 p3 (.c p98369 .e))) (by decide +kernel)
private theorem p5612983 : P 5612983 := verified 3 (.c p2 (.c p3 (.c p41 (.c p22817 .e)))) (by decide +kernel)
private theorem p5717431 : P 5717431 := verified 3 (.c p2 (.r 2 p3 (.c p5 (.c p63527 .e)))) (by decide +kernel)
private theorem p5742007 : P 5742007 := verified 5 (.c p2 (.c p3 (.c p31 (.c p30871 .e)))) (by decide +kernel)
private theorem p5828023 : P 5828023 := verified 3 (.c p2 (.r 2 p3 (.c p19 (.c p17041 .e)))) (by decide +kernel)
private theorem p5895607 : P 5895607 := verified 3 (.c p2 (.c p3 (.c p593 (.c p1657 .e)))) (by decide +kernel)
private theorem p6270391 : P 6270391 := verified 7 (.c p2 (.r 2 p3 (.c p5 (.c p7 (.c p37 (.c p269 .e)))))) (by decide +kernel)
private theorem p6310327 : P 6310327 := verified 3 (.c p2 (.c p3 (.c p11 (.c p23 (.c p4157 .e))))) (by decide +kernel)
private theorem p6417847 : P 6417847 := verified 3 (.c p2 (.r 3 p3 (.c p157 (.c p757 .e)))) (by decide +kernel)
private theorem p6884791 : P 6884791 := verified 6 (.c p2 (.c p3 (.c p5 (.c p11 (.c p31 (.c p673 .e)))))) (by decide +kernel)
private theorem p7342081 : P 7342081 := verified 11 (.r 11 p2 (.c p3 (.c p5 (.c p239 .e)))) (by decide +kernel)
private theorem p7362049 : P 7362049 := verified 13 (.r 9 p2 (.c p3 (.c p4793 .e))) (by decide +kernel)
private theorem p7815169 : P 7815169 := verified 7 (.r 14 p2 (.r 2 p3 (.c p53 .e))) (by decide +kernel)
private theorem p7964161 : P 7964161 := verified 11 (.r 9 p2 (.c p3 (.c p5 (.c p17 (.c p61 .e))))) (by decide +kernel)
private theorem p8025601 : P 8025601 := verified 14 (.r 9 p2 (.c p3 (.r 2 p5 (.c p11 (.c p19 .e))))) (by decide +kernel)
private theorem p8122369 : P 8122369 := verified 11 (.r 12 p2 (.c p3 (.c p661 .e))) (by decide +kernel)
private theorem p8134657 : P 8134657 := verified 7 (.r 13 p2 (.c p3 (.c p331 .e))) (by decide +kernel)
private theorem p8257537 : P 8257537 := verified 5 (.r 17 p2 (.r 2 p3 (.c p7 .e))) (by decide +kernel)
private theorem p8567809 : P 8567809 := verified 7 (.r 10 p2 (.c p3 (.c p2789 .e))) (by decide +kernel)
private theorem p8844289 : P 8844289 := verified 7 (.r 10 p2 (.c p3 (.c p2879 .e))) (by decide +kernel)
private theorem p8885761 : P 8885761 := verified 14 (.r 9 p2 (.c p3 (.c p5 (.c p13 (.c p89 .e))))) (by decide +kernel)
private theorem p8939521 : P 8939521 := verified 7 (.r 11 p2 (.r 2 p3 (.c p5 (.c p97 .e)))) (by decide +kernel)
private theorem p9031681 : P 9031681 := verified 17 (.r 12 p2 (.r 2 p3 (.c p5 (.r 2 p7 .e)))) (by decide +kernel)
private theorem p9059329 : P 9059329 := verified 13 (.r 10 p2 (.r 2 p3 (.c p983 .e))) (by decide +kernel)
private theorem p9102337 : P 9102337 := verified 7 (.r 10 p2 (.c p3 (.c p2963 .e))) (by decide +kernel)
private theorem p9166849 : P 9166849 := verified 7 (.r 13 p2 (.c p3 (.c p373 .e))) (by decide +kernel)
private theorem p9250561 : P 9250561 := verified 7 (.r 8 p2 (.r 2 p3 (.c p5 (.c p11 (.c p73 .e))))) (by decide +kernel)
private theorem p9358081 : P 9358081 := verified 11 (.r 8 p2 (.c p3 (.c p5 (.c p2437 .e)))) (by decide +kernel)
private theorem p9520129 : P 9520129 := verified 7 (.r 10 p2 (.r 2 p3 (.c p1033 .e))) (by decide +kernel)
private theorem p9547777 : P 9547777 := verified 5 (.r 12 p2 (.r 2 p3 (.c p7 (.c p37 .e)))) (by decide +kernel)
private theorem p9784321 : P 9784321 := verified 29 (.r 10 p2 (.c p3 (.c p5 (.r 2 p7 (.c p13 .e))))) (by decide +kernel)
private theorem p9811969 : P 9811969 := verified 7 (.r 11 p2 (.c p3 (.c p1597 .e))) (by decide +kernel)
private theorem p9950209 : P 9950209 := verified 14 (.r 10 p2 (.c p3 (.c p41 (.c p79 .e)))) (by decide +kernel)
private theorem p10027009 : P 10027009 := verified 7 (.r 16 p2 (.r 2 p3 (.c p17 .e))) (by decide +kernel)
private theorem p10039297 : P 10039297 := verified 13 (.r 12 p2 (.c p3 (.c p19 (.c p43 .e)))) (by decide +kernel)
private theorem p10106881 : P 10106881 := verified 13 (.r 11 p2 (.c p3 (.c p5 (.c p7 (.c p47 .e))))) (by decide +kernel)
private theorem p10214401 : P 10214401 := verified 26 (.r 10 p2 (.c p3 (.r 2 p5 (.c p7 (.c p19 .e))))) (by decide +kernel)
private theorem p10242049 : P 10242049 := verified 21 (.r 11 p2 (.c p3 (.c p1667 .e))) (by decide +kernel)
private theorem p10457089 : P 10457089 := verified 7 (.r 12 p2 (.c p3 (.c p23 (.c p37 .e)))) (by decide +kernel)
private theorem p10460161 : P 10460161 := verified 7 (.r 10 p2 (.r 2 p3 (.c p5 (.c p227 .e)))) (by decide +kernel)
private theorem p10610689 : P 10610689 := verified 13 (.r 11 p2 (.c p3 (.c p11 (.c p157 .e)))) (by decide +kernel)
private theorem p10838017 : P 10838017 := verified 5 (.r 13 p2 (.r 3 p3 (.r 2 p7 .e))) (by decide +kernel)
private theorem p10879489 : P 10879489 := verified 7 (.r 9 p2 (.r 3 p3 (.c p787 .e))) (by decide +kernel)
private theorem p10890241 : P 10890241 := verified 13 (.r 10 p2 (.c p3 (.c p5 (.c p709 .e)))) (by decide +kernel)
private theorem p10994689 : P 10994689 := verified 7 (.r 10 p2 (.r 2 p3 (.c p1193 .e))) (by decide +kernel)
private theorem p11059201 : P 11059201 := verified 7 (.r 14 p2 (.r 3 p3 (.r 2 p5 .e))) (by decide +kernel)
private theorem p11225089 : P 11225089 := verified 11 (.r 11 p2 (.r 3 p3 (.c p7 (.c p29 .e)))) (by decide +kernel)
private theorem p11424769 : P 11424769 := verified 13 (.r 10 p2 (.c p3 (.c p3719 .e))) (by decide +kernel)
private theorem p11555329 : P 11555329 := verified 23 (.r 9 p2 (.c p3 (.c p7523 .e))) (by decide +kernel)
private theorem p11575297 : P 11575297 := verified 7 (.r 13 p2 (.r 2 p3 (.c p157 .e))) (by decide +kernel)
private theorem p11619841 : P 11619841 := verified 11 (.r 9 p2 (.c p3 (.c p5 (.c p17 (.c p89 .e))))) (by decide +kernel)
private theorem p11778049 : P 11778049 := verified 17 (.r 11 p2 (.r 4 p3 (.c p71 .e))) (by decide +kernel)
private theorem p11974657 : P 11974657 := verified 5 (.r 11 p2 (.c p3 (.c p1949 .e))) (by decide +kernel)
private theorem p12418561 : P 12418561 := verified 34 (.r 9 p2 (.r 2 p3 (.c p5 (.r 2 p7 (.c p11 .e))))) (by decide +kernel)
private theorem p12942337 : P 12942337 := verified 10 (.r 10 p2 (.c p3 (.c p11 (.c p383 .e)))) (by decide +kernel)
private theorem p13009921 : P 13009921 := verified 26 (.r 10 p2 (.c p3 (.c p5 (.c p7 (.r 2 p11 .e))))) (by decide +kernel)
private theorem p13019137 : P 13019137 := verified 5 (.r 11 p2 (.c p3 (.c p13 (.c p163 .e)))) (by decide +kernel)
private theorem p13114369 : P 13114369 := verified 13 (.r 10 p2 (.r 2 p3 (.c p1423 .e))) (by decide +kernel)
private theorem p13440001 : P 13440001 := verified 17 (.r 10 p2 (.c p3 (.r 4 p5 (.c p7 .e)))) (by decide +kernel)
private theorem p13664257 : P 13664257 := verified 5 (.r 15 p2 (.c p3 (.c p139 .e))) (by decide +kernel)
private theorem p14100481 : P 14100481 := verified 7 (.r 11 p2 (.r 4 p3 (.c p5 (.c p17 .e)))) (by decide +kernel)
private theorem p14155777 : P 14155777 := verified 7 (.r 19 p2 (.r 3 p3 .e)) (by decide +kernel)
private theorem p14284801 : P 14284801 := verified 7 (.r 11 p2 (.r 2 p3 (.r 2 p5 (.c p31 .e)))) (by decide +kernel)
private theorem p14469121 : P 14469121 := verified 11 (.r 11 p2 (.r 2 p3 (.c p5 (.c p157 .e)))) (by decide +kernel)
private theorem p14509057 : P 14509057 := verified 7 (.r 10 p2 (.c p3 (.c p4723 .e))) (by decide +kernel)
private theorem p14684161 : P 14684161 := verified 11 (.r 12 p2 (.c p3 (.c p5 (.c p239 .e)))) (by decide +kernel)
private theorem p14714881 : P 14714881 := verified 19 (.r 11 p2 (.c p3 (.c p5 (.c p479 .e)))) (by decide +kernel)
private theorem p14724097 : P 14724097 := verified 5 (.r 10 p2 (.c p3 (.c p4793 .e))) (by decide +kernel)
private theorem p14799361 : P 14799361 := verified 19 (.r 9 p2 (.c p3 (.c p5 (.c p41 (.c p47 .e))))) (by decide +kernel)
private theorem p14942209 : P 14942209 := verified 11 (.r 18 p2 (.c p3 (.c p19 .e))) (by decide +kernel)
private theorem p14988289 : P 14988289 := verified 22 (.r 10 p2 (.c p3 (.c p7 (.c p17 (.c p41 .e))))) (by decide +kernel)
private theorem p15203329 : P 15203329 := verified 13 (.r 10 p2 (.c p3 (.r 2 p7 (.c p101 .e)))) (by decide +kernel)
private theorem p15246337 : P 15246337 := verified 10 (.r 10 p2 (.c p3 (.c p7 (.c p709 .e)))) (by decide +kernel)
private theorem p15277057 : P 15277057 := verified 5 (.r 10 p2 (.c p3 (.c p4973 .e))) (by decide +kernel)
private theorem p15372289 : P 15372289 := verified 47 (.r 12 p2 (.r 3 p3 (.c p139 .e))) (by decide +kernel)
private theorem p15415297 : P 15415297 := verified 10 (.r 11 p2 (.c p3 (.c p13 (.c p193 .e)))) (by decide +kernel)
private theorem p15556609 : P 15556609 := verified 11 (.r 13 p2 (.r 2 p3 (.c p211 .e))) (by decide +kernel)
private theorem p15618049 : P 15618049 := verified 11 (.r 12 p2 (.c p3 (.c p31 (.c p41 .e)))) (by decide +kernel)
private theorem p15694849 : P 15694849 := verified 19 (.r 10 p2 (.r 2 p3 (.c p13 (.c p131 .e)))) (by decide +kernel)
private theorem p15928321 : P 15928321 := verified 11 (.r 10 p2 (.c p3 (.c p5 (.c p17 (.c p61 .e))))) (by decide +kernel)
private theorem p15974401 : P 15974401 := verified 17 (.r 14 p2 (.c p3 (.r 2 p5 (.c p13 .e)))) (by decide +kernel)
private theorem p16009729 : P 16009729 := verified 13 (.r 9 p2 (.c p3 (.c p7 (.c p1489 .e)))) (by decide +kernel)
private theorem p16040449 : P 16040449 := verified 7 (.r 9 p2 (.r 2 p3 (.r 2 p59 .e))) (by decide +kernel)
private theorem p16051201 : P 16051201 := verified 7 (.r 10 p2 (.c p3 (.r 2 p5 (.c p11 (.c p19 .e))))) (by decide +kernel)
private theorem p16128001 : P 16128001 := verified 13 (.r 11 p2 (.r 2 p3 (.r 3 p5 (.c p7 .e)))) (by decide +kernel)
private theorem p16244737 : P 16244737 := verified 5 (.r 13 p2 (.c p3 (.c p661 .e))) (by decide +kernel)
private theorem p16465921 : P 16465921 := verified 11 (.r 14 p2 (.c p3 (.c p5 (.c p67 .e)))) (by decide +kernel)
private theorem p16588801 : P 16588801 := verified 19 (.r 13 p2 (.r 4 p3 (.r 2 p5 .e))) (by decide +kernel)
private theorem p16674817 : P 16674817 := verified 7 (.r 12 p2 (.c p3 (.c p23 (.c p59 .e)))) (by decide +kernel)
private theorem p16770049 : P 16770049 := verified 11 (.r 10 p2 (.c p3 (.c p53 (.c p103 .e)))) (by decide +kernel)
private theorem p17089537 : P 17089537 := verified 5 (.r 10 p2 (.c p3 (.c p5563 .e))) (by decide +kernel)
private theorem p17115649 : P 17115649 := verified 7 (.r 9 p2 (.c p3 (.c p11 (.c p1013 .e)))) (by decide +kernel)
private theorem p17135617 : P 17135617 := verified 5 (.r 11 p2 (.c p3 (.c p2789 .e))) (by decide +kernel)
private theorem p17233921 : P 17233921 := verified 14 (.r 11 p2 (.r 2 p3 (.c p5 (.c p11 (.c p17 .e))))) (by decide +kernel)
private theorem p17264641 : P 17264641 := verified 43 (.r 12 p2 (.c p3 (.c p5 (.c p281 .e)))) (by decide +kernel)
private theorem p17369089 : P 17369089 := verified 7 (.r 11 p2 (.c p3 (.c p11 (.c p257 .e)))) (by decide +kernel)
private theorem p17448961 : P 17448961 := verified 11 (.r 14 p2 (.c p3 (.c p5 (.c p71 .e)))) (by decide +kernel)
private theorem p17522689 : P 17522689 := verified 11 (.r 13 p2 (.c p3 (.c p23 (.c p31 .e)))) (by decide +kernel)
private theorem p17611777 : P 17611777 := verified 10 (.r 10 p2 (.r 3 p3 (.r 2 p7 (.c p13 .e)))) (by decide +kernel)
private theorem p17771521 : P 17771521 := verified 7 (.r 10 p2 (.c p3 (.c p5 (.c p13 (.c p89 .e))))) (by decide +kernel)
private theorem p17879041 : P 17879041 := verified 7 (.r 12 p2 (.r 2 p3 (.c p5 (.c p97 .e)))) (by decide +kernel)
private theorem p17983489 : P 17983489 := verified 7 (.r 11 p2 (.c p3 (.c p2927 .e))) (by decide +kernel)
private theorem p18382849 : P 18382849 := verified 23 (.r 15 p2 (.c p3 (.c p11 (.c p17 .e)))) (by decide +kernel)
private theorem p18501121 : P 18501121 := verified 26 (.r 9 p2 (.r 2 p3 (.c p5 (.c p11 (.c p73 .e))))) (by decide +kernel)
private theorem p18685441 : P 18685441 := verified 17 (.r 9 p2 (.r 2 p3 (.c p5 (.c p811 .e)))) (by decide +kernel)
private theorem p18716161 : P 18716161 := verified 17 (.r 9 p2 (.c p3 (.c p5 (.c p2437 .e)))) (by decide +kernel)
private theorem p18800641 : P 18800641 := verified 11 (.r 13 p2 (.r 3 p3 (.c p5 (.c p17 .e)))) (by decide +kernel)
private theorem p18908161 : P 18908161 := verified 22 (.r 10 p2 (.c p3 (.c p5 (.c p1231 .e)))) (by decide +kernel)
private theorem p18920449 : P 18920449 := verified 13 (.r 10 p2 (.r 2 p3 (.c p2053 .e))) (by decide +kernel)
private theorem p19089409 : P 19089409 := verified 14 (.r 11 p2 (.c p3 (.c p13 (.c p239 .e)))) (by decide +kernel)
private theorem p19196929 : P 19196929 := verified 7 (.r 10 p2 (.r 2 p3 (.c p2083 .e))) (by decide +kernel)
private theorem p19470337 : P 19470337 := verified 7 (.r 11 p2 (.c p3 (.c p3169 .e))) (by decide +kernel)
private theorem p19534849 : P 19534849 := verified 14 (.r 10 p2 (.c p3 (.c p6359 .e))) (by decide +kernel)
private theorem p19608577 : P 19608577 := verified 5 (.r 10 p2 (.c p3 (.c p13 (.c p491 .e)))) (by decide +kernel)
private theorem p19676161 : P 19676161 := verified 37 (.r 10 p2 (.r 2 p3 (.c p5 (.c p7 (.c p61 .e))))) (by decide +kernel)
private theorem p19726849 : P 19726849 := verified 11 (.r 9 p2 (.r 3 p3 (.c p1427 .e))) (by decide +kernel)
private theorem p19799041 : P 19799041 := verified 14 (.r 10 p2 (.c p3 (.c p5 (.c p1289 .e)))) (by decide +kernel)
private theorem p20146177 : P 20146177 := verified 10 (.r 11 p2 (.r 2 p3 (.c p1093 .e))) (by decide +kernel)
private theorem p20213761 : P 20213761 := verified 33 (.r 12 p2 (.c p3 (.c p5 (.c p7 (.c p47 .e))))) (by decide +kernel)
private theorem p20428801 : P 20428801 := verified 11 (.r 11 p2 (.c p3 (.r 2 p5 (.c p7 (.c p19 .e))))) (by decide +kernel)
private theorem p20563969 : P 20563969 := verified 7 (.r 11 p2 (.c p3 (.c p3347 .e))) (by decide +kernel)
private theorem p20610049 : P 20610049 := verified 7 (.r 10 p2 (.c p3 (.c p6709 .e))) (by decide +kernel)
private theorem p20901889 : P 20901889 := verified 13 (.r 12 p2 (.r 6 p3 (.c p7 .e))) (by decide +kernel)
private theorem p21027841 : P 21027841 := verified 22 (.r 10 p2 (.c p3 (.c p5 (.r 2 p37 .e)))) (by decide +kernel)
private theorem p21144577 : P 21144577 := verified 5 (.r 10 p2 (.c p3 (.c p6883 .e))) (by decide +kernel)
private theorem p21304321 : P 21304321 := verified 17 (.r 10 p2 (.c p3 (.c p5 (.c p19 (.c p73 .e))))) (by decide +kernel)
private theorem p21439489 : P 21439489 := verified 17 (.r 10 p2 (.c p3 (.c p7 (.c p997 .e)))) (by decide +kernel)
private theorem p21577729 : P 21577729 := verified 7 (.r 14 p2 (.c p3 (.c p439 .e))) (by decide +kernel)
private theorem p21758977 : P 21758977 := verified 10 (.r 10 p2 (.r 3 p3 (.c p787 .e))) (by decide +kernel)
private theorem p21964801 : P 21964801 := verified 19 (.r 11 p2 (.c p3 (.r 2 p5 (.c p11 (.c p13 .e))))) (by decide +kernel)
private theorem p22142977 : P 22142977 := verified 5 (.r 13 p2 (.c p3 (.c p17 (.c p53 .e)))) (by decide +kernel)
private theorem p22422529 : P 22422529 := verified 7 (.r 10 p2 (.r 3 p3 (.c p811 .e))) (by decide +kernel)
private theorem p22450177 : P 22450177 := verified 17 (.r 12 p2 (.r 3 p3 (.c p7 (.c p29 .e)))) (by decide +kernel)
private theorem p22665217 : P 22665217 := verified 15 (.r 11 p2 (.c p3 (.c p7 (.c p17 (.c p31 .e))))) (by decide +kernel)
private theorem p22760449 : P 22760449 := verified 7 (.r 10 p2 (.c p3 (.c p31 (.c p239 .e)))) (by decide +kernel)
private theorem p22794241 : P 22794241 := verified 33 (.r 12 p2 (.c p3 (.c p5 (.c p7 (.c p53 .e))))) (by decide +kernel)
private theorem p22824961 : P 22824961 := verified 21 (.r 11 p2 (.c p3 (.c p5 (.c p743 .e)))) (by decide +kernel)
private theorem p23110657 : P 23110657 := verified 7 (.r 10 p2 (.c p3 (.c p7523 .e))) (by decide +kernel)
private theorem p23239681 : P 23239681 := verified 21 (.r 10 p2 (.c p3 (.c p5 (.c p17 (.c p89 .e))))) (by decide +kernel)
private theorem p23294977 : P 23294977 := verified 5 (.r 10 p2 (.c p3 (.c p7583 .e))) (by decide +kernel)
private theorem p23316481 : P 23316481 := verified 7 (.r 11 p2 (.r 2 p3 (.c p5 (.c p11 (.c p23 .e))))) (by decide +kernel)
private theorem p23482369 : P 23482369 := verified 31 (.r 12 p2 (.r 2 p3 (.r 2 p7 (.c p13 .e)))) (by decide +kernel)
private theorem p23500801 : P 23500801 := verified 23 (.r 11 p2 (.r 3 p3 (.r 2 p5 (.c p17 .e)))) (by decide +kernel)
private theorem p23556097 : P 23556097 := verified 7 (.r 12 p2 (.r 4 p3 (.c p71 .e))) (by decide +kernel)
private theorem p23869441 : P 23869441 := verified 22 (.r 11 p2 (.r 2 p3 (.c p5 (.c p7 (.c p37 .e))))) (by decide +kernel)
private theorem p23961601 : P 23961601 := verified 14 (.r 13 p2 (.r 2 p3 (.r 2 p5 (.c p13 .e)))) (by decide +kernel)
private theorem p24004609 : P 24004609 := verified 11 (.r 11 p2 (.c p3 (.c p3907 .e))) (by decide +kernel)
private theorem p24035329 : P 24035329 := verified 7 (.r 14 p2 (.r 2 p3 (.c p163 .e))) (by decide +kernel)
private theorem p24176641 : P 24176641 := verified 19 (.r 11 p2 (.c p3 (.c p5 (.c p787 .e)))) (by decide +kernel)
private theorem p24360961 : P 24360961 := verified 23 (.r 11 p2 (.c p3 (.c p5 (.c p13 (.c p61 .e))))) (by decide +kernel)
private theorem p24511489 : P 24511489 := verified 11 (.r 10 p2 (.c p3 (.c p79 (.c p101 .e)))) (by decide +kernel)
private theorem p24542209 : P 24542209 := verified 7 (.r 10 p2 (.r 2 p3 (.c p2663 .e))) (by decide +kernel)
private theorem p24576001 : P 24576001 := verified 11 (.r 16 p2 (.c p3 (.r 3 p5 .e))) (by decide +kernel)
private theorem p24800257 : P 24800257 := verified 7 (.r 10 p2 (.r 4 p3 (.c p13 (.c p23 .e)))) (by decide +kernel)
private theorem p24837121 : P 24837121 := verified 23 (.r 10 p2 (.r 2 p3 (.c p5 (.r 2 p7 (.c p11 .e))))) (by decide +kernel)
private theorem p24975361 : P 24975361 := verified 7 (.r 11 p2 (.r 2 p3 (.c p5 (.c p271 .e)))) (by decide +kernel)
private theorem p25276417 : P 25276417 := verified 5 (.r 12 p2 (.c p3 (.r 2 p11 (.c p17 .e)))) (by decide +kernel)
private theorem p25620481 : P 25620481 := verified 7 (.r 12 p2 (.r 2 p3 (.c p5 (.c p139 .e)))) (by decide +kernel)
private theorem p25758721 : P 25758721 := verified 22 (.r 10 p2 (.r 2 p3 (.c p5 (.c p13 (.c p43 .e))))) (by decide +kernel)
private theorem p26090497 : P 26090497 := verified 5 (.r 10 p2 (.r 2 p3 (.c p19 (.c p149 .e)))) (by decide +kernel)
private theorem p26136577 : P 26136577 := verified 7 (.r 12 p2 (.r 2 p3 (.c p709 .e))) (by decide +kernel)
private theorem p26228737 : P 26228737 := verified 5 (.r 11 p2 (.r 2 p3 (.c p1423 .e))) (by decide +kernel)
private theorem p26403841 : P 26403841 := verified 11 (.r 10 p2 (.r 3 p3 (.c p5 (.c p191 .e)))) (by decide +kernel)
private theorem p26572801 : P 26572801 := verified 7 (.r 11 p2 (.c p3 (.r 2 p5 (.c p173 .e)))) (by decide +kernel)
private theorem p26787841 : P 26787841 := verified 14 (.r 14 p2 (.c p3 (.c p5 (.c p109 .e)))) (by decide +kernel)
private theorem p26910721 : P 26910721 := verified 11 (.r 13 p2 (.r 2 p3 (.c p5 (.c p73 .e)))) (by decide +kernel)
private theorem p27018241 : P 27018241 := verified 11 (.r 10 p2 (.c p3 (.c p5 (.c p1759 .e)))) (by decide +kernel)
private theorem p27091969 : P 27091969 := verified 19 (.r 10 p2 (.c p3 (.c p8819 .e))) (by decide +kernel)
private theorem p27104257 : P 27104257 := verified 13 (.r 10 p2 (.r 2 p3 (.c p17 (.c p173 .e)))) (by decide +kernel)
private theorem p27875329 : P 27875329 := verified 7 (.r 11 p2 (.c p3 (.c p13 (.c p349 .e)))) (by decide +kernel)
private theorem p27921409 : P 27921409 := verified 7 (.r 10 p2 (.c p3 (.c p61 (.c p149 .e)))) (by decide +kernel)
private theorem p27985921 : P 27985921 := verified 7 (.r 11 p2 (.c p3 (.c p5 (.c p911 .e)))) (by decide +kernel)
private theorem p28121089 : P 28121089 := verified 7 (.r 11 p2 (.c p3 (.c p23 (.c p199 .e)))) (by decide +kernel)
private theorem p28200961 : P 28200961 := verified 19 (.r 12 p2 (.r 4 p3 (.c p5 (.c p17 .e)))) (by decide +kernel)
private theorem p28627969 : P 28627969 := verified 7 (.r 10 p2 (.c p3 (.c p9319 .e))) (by decide +kernel)
private theorem p28907521 : P 28907521 := verified 7 (.r 11 p2 (.c p3 (.c p5 (.c p941 .e)))) (by decide +kernel)
private theorem p29030401 : P 29030401 := verified 17 (.r 11 p2 (.r 4 p3 (.r 2 p5 (.c p7 .e)))) (by decide +kernel)
private theorem p29147137 : P 29147137 := verified 10 (.r 14 p2 (.c p3 (.c p593 .e))) (by decide +kernel)
private theorem p29168641 : P 29168641 := verified 13 (.r 10 p2 (.r 3 p3 (.c p5 (.c p211 .e)))) (by decide +kernel)
private theorem p29239297 : P 29239297 := verified 5 (.r 11 p2 (.c p3 (.c p4759 .e))) (by decide +kernel)
private theorem p29245441 : P 29245441 := verified 29 (.r 14 p2 (.c p3 (.c p5 (.c p7 (.c p17 .e))))) (by decide +kernel)
private theorem p29411329 : P 29411329 := verified 7 (.r 11 p2 (.c p3 (.c p4787 .e))) (by decide +kernel)
private theorem p29518849 : P 29518849 := verified 7 (.r 10 p2 (.r 2 p3 (.c p3203 .e))) (by decide +kernel)
private theorem p29598721 : P 29598721 := verified 23 (.r 10 p2 (.c p3 (.c p5 (.c p41 (.c p47 .e))))) (by decide +kernel)
private theorem p29779969 : P 29779969 := verified 13 (.r 11 p2 (.c p3 (.c p37 (.c p131 .e)))) (by decide +kernel)
private theorem p29853697 : P 29853697 := verified 5 (.r 11 p2 (.c p3 (.c p43 (.c p113 .e)))) (by decide +kernel)
private theorem p30007297 : P 30007297 := verified 5 (.r 13 p2 (.r 2 p3 (.c p11 (.c p37 .e)))) (by decide +kernel)
private theorem p30059521 : P 30059521 := verified 26 (.r 10 p2 (.c p3 (.c p5 (.c p19 (.c p103 .e))))) (by decide +kernel)
private theorem p30099457 : P 30099457 := verified 5 (.r 11 p2 (.r 2 p3 (.c p23 (.c p71 .e)))) (by decide +kernel)
private theorem p30148609 : P 30148609 := verified 11 (.r 11 p2 (.c p3 (.c p7 (.c p701 .e)))) (by decide +kernel)
private theorem p30348289 : P 30348289 := verified 7 (.r 10 p2 (.r 2 p3 (.c p37 (.c p89 .e)))) (by decide +kernel)
private theorem p30566401 : P 30566401 := verified 7 (.r 11 p2 (.c p3 (.r 2 p5 (.c p199 .e)))) (by decide +kernel)
private theorem p30658561 : P 30658561 := verified 7 (.r 12 p2 (.c p3 (.c p5 (.c p499 .e)))) (by decide +kernel)
private theorem p30944257 : P 30944257 := verified 5 (.r 10 p2 (.c p3 (.c p7 (.c p1439 .e)))) (by decide +kernel)
private theorem p31024129 : P 31024129 := verified 7 (.r 10 p2 (.c p3 (.c p10099 .e))) (by decide +kernel)
private theorem p31113217 : P 31113217 := verified 5 (.r 14 p2 (.r 2 p3 (.c p211 .e))) (by decide +kernel)
private theorem p31196161 : P 31196161 := verified 7 (.r 10 p2 (.r 2 p3 (.c p5 (.c p677 .e)))) (by decide +kernel)
private theorem p31282177 : P 31282177 := verified 5 (.r 10 p2 (.c p3 (.c p17 (.c p599 .e)))) (by decide +kernel)
private theorem p31395841 : P 31395841 := verified 19 (.r 12 p2 (.c p3 (.c p5 (.c p7 (.c p73 .e))))) (by decide +kernel)
private theorem p31435777 : P 31435777 := verified 5 (.r 10 p2 (.r 4 p3 (.c p379 .e))) (by decide +kernel)
private theorem p31469569 : P 31469569 := verified 7 (.r 12 p2 (.c p3 (.c p13 (.c p197 .e)))) (by decide +kernel)
private theorem p31561729 : P 31561729 := verified 14 (.r 11 p2 (.c p3 (.c p11 (.c p467 .e)))) (by decide +kernel)
private theorem p31641601 : P 31641601 := verified 7 (.r 12 p2 (.c p3 (.r 2 p5 (.c p103 .e)))) (by decide +kernel)
private theorem p31856641 : P 31856641 := verified 7 (.r 11 p2 (.c p3 (.c p5 (.c p17 (.c p61 .e))))) (by decide +kernel)
private theorem p31865857 : P 31865857 := verified 10 (.r 10 p2 (.c p3 (.c p11 (.c p23 (.c p41 .e))))) (by decide +kernel)
private theorem p31948801 : P 31948801 := verified 21 (.r 15 p2 (.c p3 (.r 2 p5 (.c p13 .e)))) (by decide +kernel)
private theorem p32019457 : P 32019457 := verified 5 (.r 10 p2 (.c p3 (.c p7 (.c p1489 .e)))) (by decide +kernel)
private theorem p32080897 : P 32080897 := verified 10 (.r 10 p2 (.r 2 p3 (.r 2 p59 .e))) (by decide +kernel)
private theorem p32188417 : P 32188417 := verified 5 (.r 11 p2 (.c p3 (.r 2 p13 (.c p31 .e)))) (by decide +kernel)
private theorem p32249857 : P 32249857 := verified 5 (.r 11 p2 (.c p3 (.c p29 (.c p181 .e)))) (by decide +kernel)
private theorem p32640001 : P 32640001 := verified 19 (.r 10 p2 (.c p3 (.r 4 p5 (.c p17 .e)))) (by decide +kernel)
private theorem p32962561 : P 32962561 := verified 13 (.r 11 p2 (.c p3 (.c p5 (.c p29 (.c p37 .e))))) (by decide +kernel)
private theorem p33005569 : P 33005569 := verified 23 (.r 13 p2 (.c p3 (.c p17 (.c p79 .e)))) (by decide +kernel)
private theorem p33082369 : P 33082369 := verified 7 (.r 10 p2 (.c p3 (.r 2 p11 (.c p89 .e)))) (by decide +kernel)
private theorem p34231297 : P 34231297 := verified 5 (.r 10 p2 (.c p3 (.c p11 (.c p1013 .e)))) (by decide +kernel)
private theorem p34492417 : P 34492417 := verified 13 (.r 12 p2 (.c p3 (.c p7 (.c p401 .e)))) (by decide +kernel)
private theorem p34652161 : P 34652161 := verified 7 (.r 14 p2 (.r 2 p3 (.c p5 (.c p47 .e)))) (by decide +kernel)
private theorem p34940929 : P 34940929 := verified 23 (.r 11 p2 (.c p3 (.r 2 p11 (.c p47 .e)))) (by decide +kernel)
private theorem p35094529 : P 35094529 := verified 11 (.r 15 p2 (.r 2 p3 (.c p7 (.c p17 .e)))) (by decide +kernel)
private theorem p35466241 : P 35466241 := verified 13 (.r 10 p2 (.c p3 (.c p5 (.c p2309 .e)))) (by decide +kernel)
private theorem p35589121 : P 35589121 := verified 19 (.r 10 p2 (.c p3 (.c p5 (.c p7 (.c p331 .e))))) (by decide +kernel)
private theorem p35650561 : P 35650561 := verified 31 (.r 10 p2 (.c p3 (.c p5 (.c p11 (.c p211 .e))))) (by decide +kernel)
private theorem p35788801 : P 35788801 := verified 7 (.r 11 p2 (.c p3 (.r 2 p5 (.c p233 .e)))) (by decide +kernel)
private theorem p35834881 : P 35834881 := verified 14 (.r 10 p2 (.c p3 (.c p5 (.c p2333 .e)))) (by decide +kernel)
private theorem p36357121 : P 36357121 := verified 13 (.r 10 p2 (.r 3 p3 (.c p5 (.c p263 .e)))) (by decide +kernel)
private theorem p36372481 : P 36372481 := verified 7 (.r 16 p2 (.c p3 (.c p5 (.c p37 .e)))) (by decide +kernel)
private theorem p36876289 : P 36876289 := verified 11 (.r 12 p2 (.c p3 (.c p3001 .e))) (by decide +kernel)
private theorem p37002241 : P 37002241 := verified 14 (.r 10 p2 (.r 2 p3 (.c p5 (.c p11 (.c p73 .e))))) (by decide +kernel)
private theorem p37137409 : P 37137409 := verified 23 (.r 10 p2 (.c p3 (.c p7 (.c p11 (.c p157 .e))))) (by decide +kernel)
private theorem p37370881 : P 37370881 := verified 13 (.r 10 p2 (.r 2 p3 (.c p5 (.c p811 .e)))) (by decide +kernel)
private theorem p37426177 : P 37426177 := verified 10 (.r 10 p2 (.r 2 p3 (.c p31 (.c p131 .e)))) (by decide +kernel)
private theorem p37432321 : P 37432321 := verified 7 (.r 10 p2 (.c p3 (.c p5 (.c p2437 .e)))) (by decide +kernel)
private theorem p37447681 : P 37447681 := verified 7 (.r 11 p2 (.c p3 (.c p5 (.c p23 (.c p53 .e))))) (by decide +kernel)
private theorem p37475329 : P 37475329 := verified 13 (.r 10 p2 (.c p3 (.c p11 (.c p1109 .e)))) (by decide +kernel)
private theorem p37920769 : P 37920769 := verified 11 (.r 13 p2 (.c p3 (.c p1543 .e))) (by decide +kernel)
private theorem p38154241 : P 38154241 := verified 7 (.r 12 p2 (.r 4 p3 (.c p5 (.c p23 .e)))) (by decide +kernel)
private theorem p38535169 : P 38535169 := verified 11 (.r 18 p2 (.c p3 (.r 2 p7 .e))) (by decide +kernel)
private theorem p39069697 : P 39069697 := verified 10 (.r 11 p2 (.c p3 (.c p6359 .e))) (by decide +kernel)
private theorem p39223297 : P 39223297 := verified 10 (.r 15 p2 (.r 2 p3 (.c p7 (.c p19 .e)))) (by decide +kernel)
private theorem p39303169 : P 39303169 := verified 7 (.r 11 p2 (.c p3 (.c p6397 .e))) (by decide +kernel)
private theorem p39349249 : P 39349249 := verified 23 (.r 10 p2 (.c p3 (.c p12809 .e))) (by decide +kernel)
private theorem p39453697 : P 39453697 := verified 5 (.r 10 p2 (.r 3 p3 (.c p1427 .e))) (by decide +kernel)
private theorem p39475201 : P 39475201 := verified 11 (.r 11 p2 (.c p3 (.r 2 p5 (.c p257 .e)))) (by decide +kernel)
private theorem p39628801 : P 39628801 := verified 29 (.r 12 p2 (.r 2 p3 (.r 2 p5 (.c p43 .e)))) (by decide +kernel)
private theorem p39748609 : P 39748609 := verified 7 (.r 10 p2 (.r 2 p3 (.c p19 (.c p227 .e)))) (by decide +kernel)
private theorem p39853057 : P 39853057 := verified 5 (.r 10 p2 (.c p3 (.c p12973 .e))) (by decide +kernel)
private theorem p40058881 : P 40058881 := verified 13 (.r 14 p2 (.c p3 (.c p5 (.c p163 .e)))) (by decide +kernel)
private theorem p40101889 : P 40101889 := verified 34 (.r 11 p2 (.c p3 (.c p61 (.c p107 .e)))) (by decide +kernel)
private theorem p40209409 : P 40209409 := verified 17 (.r 10 p2 (.r 2 p3 (.c p4363 .e))) (by decide +kernel)
private theorem p40270849 : P 40270849 := verified 7 (.r 10 p2 (.c p3 (.c p13109 .e))) (by decide +kernel)
private theorem p40329217 : P 40329217 := verified 5 (.r 13 p2 (.r 2 p3 (.c p547 .e))) (by decide +kernel)
private theorem p40636417 : P 40636417 := verified 5 (.r 12 p2 (.c p3 (.c p3307 .e))) (by decide +kernel)
private theorem p40657921 : P 40657921 := verified 26 (.r 10 p2 (.c p3 (.c p5 (.c p2647 .e)))) (by decide +kernel)
private theorem p40836097 : P 40836097 := verified 5 (.r 10 p2 (.r 3 p3 (.c p7 (.c p211 .e)))) (by decide +kernel)
private theorem p40857601 : P 40857601 := verified 13 (.r 12 p2 (.c p3 (.r 2 p5 (.c p7 (.c p19 .e))))) (by decide +kernel)
private theorem p40900609 : P 40900609 := verified 17 (.r 11 p2 (.r 2 p3 (.c p7 (.c p317 .e)))) (by decide +kernel)
private theorem p41131009 : P 41131009 := verified 14 (.r 10 p2 (.r 2 p3 (.c p4463 .e))) (by decide +kernel)
private theorem p41195521 : P 41195521 := verified 7 (.r 11 p2 (.r 3 p3 (.c p5 (.c p149 .e)))) (by decide +kernel)
private theorem p41453569 : P 41453569 := verified 7 (.r 11 p2 (.r 2 p3 (.c p13 (.c p173 .e)))) (by decide +kernel)
private theorem p41680897 : P 41680897 := verified 5 (.r 18 p2 (.c p3 (.c p53 .e))) (by decide +kernel)
private theorem p41834497 : P 41834497 := verified 5 (.r 11 p2 (.c p3 (.c p11 (.c p619 .e)))) (by decide +kernel)
private theorem p42018817 : P 42018817 := verified 10 (.r 11 p2 (.c p3 (.c p7 (.c p977 .e)))) (by decide +kernel)
private theorem p42071041 : P 42071041 := verified 14 (.r 10 p2 (.r 2 p3 (.c p5 (.c p11 (.c p83 .e))))) (by decide +kernel)
private theorem p42080257 : P 42080257 := verified 5 (.r 11 p2 (.r 3 p3 (.c p761 .e))) (by decide +kernel)
private theorem p42326017 : P 42326017 := verified 5 (.r 11 p2 (.c p3 (.r 2 p83 .e))) (by decide +kernel)
private theorem p42347521 : P 42347521 := verified 7 (.r 10 p2 (.r 2 p3 (.c p5 (.c p919 .e)))) (by decide +kernel)
private theorem p42359809 : P 42359809 := verified 11 (.r 10 p2 (.c p3 (.c p13789 .e))) (by decide +kernel)
private theorem p42378241 : P 42378241 := verified 7 (.r 10 p2 (.c p3 (.c p5 (.c p31 (.c p89 .e))))) (by decide +kernel)
private theorem p42608641 : P 42608641 := verified 7 (.r 11 p2 (.c p3 (.c p5 (.c p19 (.c p73 .e))))) (by decide +kernel)
private theorem p42786817 : P 42786817 := verified 7 (.r 13 p2 (.c p3 (.c p1741 .e))) (by decide +kernel)
private theorem p42974209 : P 42974209 := verified 7 (.r 10 p2 (.r 2 p3 (.c p4663 .e))) (by decide +kernel)
private theorem p43081729 : P 43081729 := verified 13 (.r 13 p2 (.c p3 (.c p1753 .e))) (by decide +kernel)
private theorem p43238401 : P 43238401 := verified 13 (.r 10 p2 (.c p3 (.r 2 p5 (.c p563 .e)))) (by decide +kernel)
private theorem p43327489 : P 43327489 := verified 11 (.r 13 p2 (.c p3 (.c p41 (.c p43 .e)))) (by decide +kernel)
private theorem p43422721 : P 43422721 := verified 7 (.r 10 p2 (.c p3 (.c p5 (.c p11 (.c p257 .e))))) (by decide +kernel)
private theorem p43769857 : P 43769857 := verified 7 (.r 13 p2 (.c p3 (.c p13 (.c p137 .e)))) (by decide +kernel)
private theorem p43868161 : P 43868161 := verified 11 (.r 13 p2 (.r 2 p3 (.c p5 (.c p7 (.c p17 .e))))) (by decide +kernel)
private theorem p44249089 : P 44249089 := verified 7 (.r 12 p2 (.c p3 (.c p13 (.c p277 .e)))) (by decide +kernel)
private theorem p44264449 : P 44264449 := verified 7 (.r 10 p2 (.r 3 p3 (.c p1601 .e))) (by decide +kernel)
private theorem p44445697 : P 44445697 := verified 10 (.r 12 p2 (.c p3 (.c p3617 .e))) (by decide +kernel)
private theorem p44476417 : P 44476417 := verified 5 (.r 11 p2 (.r 2 p3 (.c p19 (.c p127 .e)))) (by decide +kernel)
private theorem p44587009 : P 44587009 := verified 7 (.r 11 p2 (.r 2 p3 (.c p41 (.c p59 .e)))) (by decide +kernel)
private theorem p45229057 : P 45229057 := verified 5 (.r 10 p2 (.c p3 (.c p14723 .e))) (by decide +kernel)
private theorem p45585409 : P 45585409 := verified 43 (.r 10 p2 (.c p3 (.c p11 (.c p19 (.c p71 .e))))) (by decide +kernel)
private theorem p45588481 : P 45588481 := verified 23 (.r 13 p2 (.c p3 (.c p5 (.c p7 (.c p53 .e))))) (by decide +kernel)
private theorem p45649921 : P 45649921 := verified 19 (.r 12 p2 (.c p3 (.c p5 (.c p743 .e)))) (by decide +kernel)
private theorem p45800449 : P 45800449 := verified 11 (.r 10 p2 (.c p3 (.c p17 (.c p877 .e)))) (by decide +kernel)
private theorem p45907969 : P 45907969 := verified 11 (.r 15 p2 (.c p3 (.c p467 .e))) (by decide +kernel)
private theorem p45969409 : P 45969409 := verified 11 (.r 12 p2 (.r 2 p3 (.c p29 (.c p43 .e)))) (by decide +kernel)
private theorem p46169089 : P 46169089 := verified 11 (.r 10 p2 (.c p3 (.c p7 (.c p19 (.c p113 .e))))) (by decide +kernel)
private theorem p46507009 : P 46507009 := verified 7 (.r 10 p2 (.c p3 (.c p15139 .e))) (by decide +kernel)
private theorem p46565377 : P 46565377 := verified 5 (.r 11 p2 (.c p3 (.c p11 (.c p13 (.c p53 .e))))) (by decide +kernel)
private theorem p46780417 : P 46780417 := verified 7 (.r 12 p2 (.r 5 p3 (.c p47 .e))) (by decide +kernel)
private theorem p47047681 : P 47047681 := verified 19 (.r 10 p2 (.r 2 p3 (.c p5 (.c p1021 .e)))) (by decide +kernel)
private theorem p47241217 : P 47241217 := verified 5 (.r 11 p2 (.r 2 p3 (.c p11 (.c p233 .e)))) (by decide +kernel)
private theorem p47585281 : P 47585281 := verified 17 (.r 11 p2 (.c p3 (.c p5 (.c p1549 .e)))) (by decide +kernel)
private theorem p48199681 : P 48199681 := verified 11 (.r 11 p2 (.r 2 p3 (.c p5 (.c p523 .e)))) (by decide +kernel)
private theorem p48334849 : P 48334849 := verified 7 (.r 11 p2 (.c p3 (.c p7867 .e))) (by decide +kernel)
private theorem p48768001 : P 48768001 := verified 11 (.r 10 p2 (.c p3 (.r 3 p5 (.c p127 .e)))) (by decide +kernel)
private theorem p48792577 : P 48792577 := verified 5 (.r 10 p2 (.c p3 (.c p7 (.c p2269 .e)))) (by decide +kernel)
private theorem p49274881 : P 49274881 := verified 7 (.r 13 p2 (.c p3 (.c p5 (.c p401 .e)))) (by decide +kernel)
private theorem p49474561 : P 49474561 := verified 14 (.r 10 p2 (.c p3 (.c p5 (.c p3221 .e)))) (by decide +kernel)
private theorem p49674241 : P 49674241 := verified 13 (.r 11 p2 (.r 2 p3 (.c p5 (.r 2 p7 (.c p11 .e))))) (by decide +kernel)
private theorem p49993729 : P 49993729 := verified 13 (.r 11 p2 (.c p3 (.c p79 (.c p103 .e)))) (by decide +kernel)
private def book : List (List ℕ) :=
  [[193,257,449,2753,4801,9281,13249,91969,2526721,4679041,5019649,5053441,7342081,7362049,7815169,7964161,8025601,8122369,8134657,8257537,8567809,8844289,8885761,8939521,9031681,9059329,9102337,9166849,9250561,9358081,9520129,9547777,9784321,9811969,9950209,10027009,10039297,10106881,10214401,10242049,10457089,10460161,10610689,10838017,10879489,10890241,10994689,11059201,11225089,11424769,11555329,11575297,11619841,11778049,11974657,12418561,12942337,13009921,13019137,13114369,13440001,13664257,14100481,14155777,14284801,14469121,14509057,14684161,14714881,14724097,14799361,14942209,14988289,15203329,15246337,15277057,15372289,15415297,15556609,15618049,15694849,15928321,15974401,16009729,16040449,16051201,16128001,16244737,16465921,16588801,16674817,16770049,17089537,17115649,17135617,17233921,17264641,17369089,17448961,17522689,17611777,17771521,17879041,17983489,18382849,18501121,18685441,18716161,18800641,18908161,18920449,19089409,19196929,19470337,19534849,19608577,19676161,19726849,19799041,20146177,20213761,20428801,20563969,20610049,20901889,21027841,21144577,21304321,21439489,21577729,21758977,21964801,22142977,22422529,22450177,22665217,22760449,22794241,22824961,23110657,23239681,23294977,23316481,23482369,23500801,23556097,23869441,23961601,24004609,24035329,24176641,24360961,24511489,24542209,24576001,24800257,24837121,24975361,25276417,25620481,25758721,26090497,26136577,26228737,26403841,26572801,26787841,26910721,27018241,27091969,27104257,27875329,27921409,27985921,28121089,28200961,28627969,28907521,29030401,29147137,29168641,29239297,29245441,29411329,29518849,29598721,29779969,29853697,30007297,30059521,30099457,30148609,30348289,30566401,30658561,30944257,31024129,31113217,31196161,31282177,31395841,31435777,31469569,31561729,31641601,31856641,31865857,31948801,32019457,32080897,32188417,32249857,32640001,32962561,33005569,33082369,34231297,34492417,34652161,34940929,35094529,35466241,35589121,35650561,35788801,35834881,36357121,36372481,36876289,37002241,37137409,37370881,37426177,37432321,37447681,37475329,37920769,38154241,38535169,39069697,39223297,39303169,39349249,39453697,39475201,39628801,39748609,39853057,40058881,40101889,40209409,40270849,40329217,40636417,40657921,40836097,40857601,40900609,41131009,41195521,41453569,41680897,41834497,42018817,42071041,42080257,42326017,42347521,42359809,42378241,42608641,42786817,42974209,43081729,43238401,43327489,43422721,43769857,43868161,44249089,44264449,44445697,44476417,44587009,45229057,45585409,45588481,45649921,45800449,45907969,45969409,46169089,46507009,46565377,46780417,47047681,47241217,47585281,48199681,48334849,48768001,48792577,49274881,49474561,49674241,49993729],
   [67,131,643,1091,1667,2371,3331,21379,37123,55171,624259,636547,977539,1075843,1100419],
   [197,389,709,2053,3461,4229,6661,477637,658117,698053,774853,906949,928453,934597,1164997,1518277,1548997,1558213,1613509,1819333,1828549,1957573,2187973,2224837,2289349,2403013,2654917,2762437,2796229,2833093,2873029,3241669,3324613,3585733,3637957,3708613,3831493],
   [7,71,199,263,647,839,967,1031,1543,3079,4999,7879,20807,67399,69959,275783],
   [73,137,457,521,1609,2441,3529,52489,69833],
   [11,139,587,1163,1291,2251,3019,3851,16267,110731],
   [13,269,461,653,1229,1613,1933,4813,4877,5581,7309,14669],
   [79,271,719,911,1039,1103,1231,1487,1871,2063,2447,3343,5519,5839],
   [337,401,593,1297,1361,3089,4241,6673,94033],
   [19,83,211,467,659,787,1171,1619,3923,39251],
   [149,277,1301,1877,2389,2837,17749,23509,149269,221461,267541,441109,530197,597781,637717],
   [23,151,599,727,1367,1879,2711,24151,44119,70999,92119,100183,121687,152407,336727,478039],
   [89,281,409,601,1433,2137,2969,9433,11161,415577],
   [1307,2267,5659,29723,87323],
   [157,349,797,1117,1373,2269,10909,11677,32029,44701,45533,71389,76253,245149],
   [31,223,479,863,1567,1759,2399,4127,32479,39199,354271,412639,581599,624607,888799,1039327,1076191,1254367,1383391,1536991,1552351],
   [97,353,673,929,1249,1889,2017,2081,2657,3361,8161,162529],
   [163,227,419,739,1123,1187,1571,2339,8419,12899,17443,20899,46307,107747,156899,329059,582499,1662307,1818979],
   [37,101,229,293,1061,2341,2917,13669,70309,85669],
   [103,167,359,743,1063,2791,3559,4583],
   [41,233,617,809,1129,33641,47017,47977,63337,94057],
   [43,107,491,619,683,811,1579,19051,41771,118891,349291,410731,582763,650347,659563,671851],
   [109,173,557,877,1069,2221,2797,2861,4909],
   [47,239,431,751,1327,2543,3119,34031,71983],
   [113,241,433,1009,1201,6449,6961,38449,280817,380657,426737,458993,572657,627953,735473,809201,839921,1226993,1257713,1434353,1463537,1641713,1902833,1970417,2160881,2222321,2225393,2431217,2452721,2732273,2824433,2882801],
   [179,307,499,563,1459,2099,2803,3187,4339,15091,112691],
   [53,181,1013,1973,4789,9781,11317,57397,122741,224309,265781,385589,815669,1153589],
   [311,439,503,1399,2039,2551,12343,100279,215863,296503,316663,352951,408631,415159,461239,506551,546103,567991,576439,581047,642871,663991,717751,736951,783799,802231,826807,860599,1588663,1594807,1656247,1726903,1863607,2132407,2138551,2172343,2356663,2372023,2533303,2823607,2829751,2846647,2992567,3269047,3275191,3321271,3689911,3760567,3785143,3874231,3938743,3990967,4052407,4119991,4368823,4384183,4411831,4430263,4543927,4611511,4851127,5142967,5311927,5612983,5717431,5742007,5828023,5895607,6270391,6310327,6417847,6884791],
   [569,953,1657,8377,556537,667129],
   [59,251,379,443,1019,1531,1723,1787,14011,27067],
   [61,317,509,701,829,1021,1277,3389,4157,12541,41149,57853,278269],
   [191,383,1151,1279,1471,3583,6271,11071,13759,28927,55807,194431,366463]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem book_primes : ∀l∈book,∀p∈l,p.Prime := by
  simp only [book,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨p193,p257,p449,p2753,p4801,p9281,p13249,p91969,p2526721,p4679041,p5019649,p5053441,p7342081,p7362049,p7815169,p7964161,p8025601,p8122369,p8134657,p8257537,p8567809,p8844289,p8885761,p8939521,p9031681,p9059329,p9102337,p9166849,p9250561,p9358081,p9520129,p9547777,p9784321,p9811969,p9950209,p10027009,p10039297,p10106881,p10214401,p10242049,p10457089,p10460161,p10610689,p10838017,p10879489,p10890241,p10994689,p11059201,p11225089,p11424769,p11555329,p11575297,p11619841,p11778049,p11974657,p12418561,p12942337,p13009921,p13019137,p13114369,p13440001,p13664257,p14100481,p14155777,p14284801,p14469121,p14509057,p14684161,p14714881,p14724097,p14799361,p14942209,p14988289,p15203329,p15246337,p15277057,p15372289,p15415297,p15556609,p15618049,p15694849,p15928321,p15974401,p16009729,p16040449,p16051201,p16128001,p16244737,p16465921,p16588801,p16674817,p16770049,p17089537,p17115649,p17135617,p17233921,p17264641,p17369089,p17448961,p17522689,p17611777,p17771521,p17879041,p17983489,p18382849,p18501121,p18685441,p18716161,p18800641,p18908161,p18920449,p19089409,p19196929,p19470337,p19534849,p19608577,p19676161,p19726849,p19799041,p20146177,p20213761,p20428801,p20563969,p20610049,p20901889,p21027841,p21144577,p21304321,p21439489,p21577729,p21758977,p21964801,p22142977,p22422529,p22450177,p22665217,p22760449,p22794241,p22824961,p23110657,p23239681,p23294977,p23316481,p23482369,p23500801,p23556097,p23869441,p23961601,p24004609,p24035329,p24176641,p24360961,p24511489,p24542209,p24576001,p24800257,p24837121,p24975361,p25276417,p25620481,p25758721,p26090497,p26136577,p26228737,p26403841,p26572801,p26787841,p26910721,p27018241,p27091969,p27104257,p27875329,p27921409,p27985921,p28121089,p28200961,p28627969,p28907521,p29030401,p29147137,p29168641,p29239297,p29245441,p29411329,p29518849,p29598721,p29779969,p29853697,p30007297,p30059521,p30099457,p30148609,p30348289,p30566401,p30658561,p30944257,p31024129,p31113217,p31196161,p31282177,p31395841,p31435777,p31469569,p31561729,p31641601,p31856641,p31865857,p31948801,p32019457,p32080897,p32188417,p32249857,p32640001,p32962561,p33005569,p33082369,p34231297,p34492417,p34652161,p34940929,p35094529,p35466241,p35589121,p35650561,p35788801,p35834881,p36357121,p36372481,p36876289,p37002241,p37137409,p37370881,p37426177,p37432321,p37447681,p37475329,p37920769,p38154241,p38535169,p39069697,p39223297,p39303169,p39349249,p39453697,p39475201,p39628801,p39748609,p39853057,p40058881,p40101889,p40209409,p40270849,p40329217,p40636417,p40657921,p40836097,p40857601,p40900609,p41131009,p41195521,p41453569,p41680897,p41834497,p42018817,p42071041,p42080257,p42326017,p42347521,p42359809,p42378241,p42608641,p42786817,p42974209,p43081729,p43238401,p43327489,p43422721,p43769857,p43868161,p44249089,p44264449,p44445697,p44476417,p44587009,p45229057,p45585409,p45588481,p45649921,p45800449,p45907969,p45969409,p46169089,p46507009,p46565377,p46780417,p47047681,p47241217,p47585281,p48199681,p48334849,p48768001,p48792577,p49274881,p49474561,p49674241,p49993729⟩,⟨p67,p131,p643,p1091,p1667,p2371,p3331,p21379,p37123,p55171,p624259,p636547,p977539,p1075843,p1100419⟩,⟨p197,p389,p709,p2053,p3461,p4229,p6661,p477637,p658117,p698053,p774853,p906949,p928453,p934597,p1164997,p1518277,p1548997,p1558213,p1613509,p1819333,p1828549,p1957573,p2187973,p2224837,p2289349,p2403013,p2654917,p2762437,p2796229,p2833093,p2873029,p3241669,p3324613,p3585733,p3637957,p3708613,p3831493⟩,⟨p7,p71,p199,p263,p647,p839,p967,p1031,p1543,p3079,p4999,p7879,p20807,p67399,p69959,p275783⟩,⟨p73,p137,p457,p521,p1609,p2441,p3529,p52489,p69833⟩,⟨p11,p139,p587,p1163,p1291,p2251,p3019,p3851,p16267,p110731⟩,⟨p13,p269,p461,p653,p1229,p1613,p1933,p4813,p4877,p5581,p7309,p14669⟩,⟨p79,p271,p719,p911,p1039,p1103,p1231,p1487,p1871,p2063,p2447,p3343,p5519,p5839⟩,⟨p337,p401,p593,p1297,p1361,p3089,p4241,p6673,p94033⟩,⟨p19,p83,p211,p467,p659,p787,p1171,p1619,p3923,p39251⟩,⟨p149,p277,p1301,p1877,p2389,p2837,p17749,p23509,p149269,p221461,p267541,p441109,p530197,p597781,p637717⟩,⟨p23,p151,p599,p727,p1367,p1879,p2711,p24151,p44119,p70999,p92119,p100183,p121687,p152407,p336727,p478039⟩,⟨p89,p281,p409,p601,p1433,p2137,p2969,p9433,p11161,p415577⟩,⟨p1307,p2267,p5659,p29723,p87323⟩,⟨p157,p349,p797,p1117,p1373,p2269,p10909,p11677,p32029,p44701,p45533,p71389,p76253,p245149⟩,⟨p31,p223,p479,p863,p1567,p1759,p2399,p4127,p32479,p39199,p354271,p412639,p581599,p624607,p888799,p1039327,p1076191,p1254367,p1383391,p1536991,p1552351⟩,⟨p97,p353,p673,p929,p1249,p1889,p2017,p2081,p2657,p3361,p8161,p162529⟩,⟨p163,p227,p419,p739,p1123,p1187,p1571,p2339,p8419,p12899,p17443,p20899,p46307,p107747,p156899,p329059,p582499,p1662307,p1818979⟩,⟨p37,p101,p229,p293,p1061,p2341,p2917,p13669,p70309,p85669⟩,⟨p103,p167,p359,p743,p1063,p2791,p3559,p4583⟩,⟨p41,p233,p617,p809,p1129,p33641,p47017,p47977,p63337,p94057⟩,⟨p43,p107,p491,p619,p683,p811,p1579,p19051,p41771,p118891,p349291,p410731,p582763,p650347,p659563,p671851⟩,⟨p109,p173,p557,p877,p1069,p2221,p2797,p2861,p4909⟩,⟨p47,p239,p431,p751,p1327,p2543,p3119,p34031,p71983⟩,⟨p113,p241,p433,p1009,p1201,p6449,p6961,p38449,p280817,p380657,p426737,p458993,p572657,p627953,p735473,p809201,p839921,p1226993,p1257713,p1434353,p1463537,p1641713,p1902833,p1970417,p2160881,p2222321,p2225393,p2431217,p2452721,p2732273,p2824433,p2882801⟩,⟨p179,p307,p499,p563,p1459,p2099,p2803,p3187,p4339,p15091,p112691⟩,⟨p53,p181,p1013,p1973,p4789,p9781,p11317,p57397,p122741,p224309,p265781,p385589,p815669,p1153589⟩,⟨p311,p439,p503,p1399,p2039,p2551,p12343,p100279,p215863,p296503,p316663,p352951,p408631,p415159,p461239,p506551,p546103,p567991,p576439,p581047,p642871,p663991,p717751,p736951,p783799,p802231,p826807,p860599,p1588663,p1594807,p1656247,p1726903,p1863607,p2132407,p2138551,p2172343,p2356663,p2372023,p2533303,p2823607,p2829751,p2846647,p2992567,p3269047,p3275191,p3321271,p3689911,p3760567,p3785143,p3874231,p3938743,p3990967,p4052407,p4119991,p4368823,p4384183,p4411831,p4430263,p4543927,p4611511,p4851127,p5142967,p5311927,p5612983,p5717431,p5742007,p5828023,p5895607,p6270391,p6310327,p6417847,p6884791⟩,⟨p569,p953,p1657,p8377,p556537,p667129⟩,⟨p59,p251,p379,p443,p1019,p1531,p1723,p1787,p14011,p27067⟩,⟨p61,p317,p509,p701,p829,p1021,p1277,p3389,p4157,p12541,p41149,p57853,p278269⟩,⟨p191,p383,p1151,p1279,p1471,p3583,p6271,p11071,p13759,p28927,p55807,p194431,p366463⟩⟩
private def known (p:ℕ) : Prop := inSlot book (p/2%32) p
private instance (p:ℕ) : Decidable (known p) := inferInstanceAs (Decidable (inSlot _ _ _))
private theorem known_prime (p:ℕ) (h : known p) : p.Prime := slot_sound book_primes h
open OMA.Fixed1729
inductive Evidence where
  | z
  | f (divisor : ℕ)
  | p (oddPart : ℕ)
  | r (route : List ℕ)
  | v (route : List ℕ)
  | s (route : List ℕ) (c : ℕ)
  | d (left right : List ℕ) (c : ℕ)

def arrival : ℕ → List ℕ → ℕ
  | p,[] => p
  | _,c::cs => arrival c cs

def routeOk : ℕ → List ℕ → Bool
  | _,[] => true
  | p,c::cs => decide (ordinary p ∧ known c ∧ c≠2 ∧ c∣p+1) && routeOk c cs

private theorem arrival_mem {F : Finset ℕ} (ctx : Rules F) {p : ℕ} (m : p∈F)
    {l : List ℕ} (h : routeOk p l=true) : arrival p l∈F := by
  induction l generalizing p with
  | nil => exact m
  | cons c cs ih =>
    simp only [routeOk,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ih (ctx.child p m h.1.1 c (known_prime c h.1.2.1) h.1.2.2.1 h.1.2.2.2) h.2

def rowOk (p : ℕ) : Evidence → Bool
  | .z => decide (p<2)
  | .f d => decide (1<d ∧ d<p ∧ d∣p)
  | .p u => decide (u%2=1 ∧ 1024*u<2^32 ∧ Fixed1729Pow.modPow p 29 32 (1024*u)=1)
  | .r l => routeOk p l && decide (ordinary (arrival p l) ∧ arrival p l≠5 ∧ arrival p l%3=2)
  | .v l => routeOk p l && decide (ordinary (arrival p l) ∧ 5∣arrival p l+1)
  | .s l c => routeOk p l && decide (ordinary (arrival p l) ∧ known c ∧ ordinary c ∧ c*c∣arrival p l+1)
  | .d l r c => routeOk p l && routeOk p r && decide (ordinary (arrival p l) ∧ ordinary (arrival p r) ∧
      arrival p l≠arrival p r ∧ known c ∧ ordinary c ∧ c∣arrival p l+1 ∧ c∣arrival p r+1)

private theorem period_impossible {p e u : ℕ} (pr : p.Prime) (p2 : p≠2) (de : 1024∣e) (dv : p∣1+29^e)
    (tu : u%2=1) (bound : 1024*u<2^32) (check : Fixed1729Pow.modPow p 29 32 (1024*u)=1) : False := by
  let : Fact p.Prime := ⟨pr⟩
  rw [Fixed1729Pow.modPow_correct _ _ _ _ pr.pos bound] at check
  have pos := pr.two_le
  have mod : 29^(1024*u) ≡ 1 [MOD p] := by
    change 29^(1024*u)%p=1%p
    rwa [Nat.mod_eq_of_lt (by omega : 1<p)]
  have per : (29:ZMod p)^(1024*u)=1 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr mod
  have cv := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at cv
  have neg : (29:ZMod p)^e = -1 := by linear_combination cv
  obtain ⟨k,ek⟩ := de
  have eq := congrArg (fun z : ZMod p => z^u) neg
  change ((29:ZMod p)^e)^u=(-1:ZMod p)^u at eq
  rw [←pow_mul,show e*u=(1024*u)*k by rw [ek];ring,pow_mul,per,one_pow,(Nat.odd_iff.mpr tu).neg_pow,one_pow] at eq
  have two : (2:ZMod p)=0 := by linear_combination eq
  have div := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using two)
  exact p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp div)

private theorem row_absurd {p e : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2)
    (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (r : Evidence) (chk : rowOk p r=true) : False := by
  cases r with
  | z => exact (Nat.not_lt.mpr pr.two_le) (of_decide_eq_true chk)
  | f d =>
    obtain ⟨lo,hi,dv⟩ : 1<d ∧ d<p ∧ d∣p := of_decide_eq_true chk
    rcases (Nat.dvd_prime pr).mp dv with one|same <;> omega
  | p u =>
    obtain ⟨odd,cap,hit⟩ : u%2=1 ∧ 1024*u<2^32 ∧ _ := of_decide_eq_true chk
    exact period_impossible pr p2 de dv odd cap hit
  | r l =>
    simp only [rowOk,Bool.and_eq_true,decide_eq_true_eq] at chk
    exact ctx.red _ (arrival_mem ctx m chk.1) chk.2.1 chk.2.2.1 chk.2.2.2
  | v l =>
    simp only [rowOk,Bool.and_eq_true,decide_eq_true_eq] at chk
    exact ctx.five _ (arrival_mem ctx m chk.1) chk.2.1 chk.2.2
  | s l c =>
    simp only [rowOk,Bool.and_eq_true,decide_eq_true_eq] at chk
    exact ctx.square _ (arrival_mem ctx m chk.1) chk.2.1 c (known_prime _ chk.2.2.1) chk.2.2.2.1 chk.2.2.2.2
  | d l r c =>
    simp only [rowOk,Bool.and_eq_true,decide_eq_true_eq] at chk
    exact ctx.distinct _ (arrival_mem ctx m chk.1.1) chk.2.1 _ (arrival_mem ctx m chk.1.2) chk.2.2.1
      chk.2.2.2.1 c (known_prime _ chk.2.2.2.2.1) chk.2.2.2.2.2.1 chk.2.2.2.2.2.2.1 chk.2.2.2.2.2.2.2

def scans : ℕ → List Evidence → Bool
  | _,[] => true
  | k,r::rs => rowOk (6144*k+1) r && scans (k+1) rs

theorem scan_absurd {p e k : ℕ} {F : Finset ℕ} (ctx : Rules F) (pr : p.Prime) (p2 : p≠2)
    (m : p∈F) (de : 1024∣e) (dv : p∣1+29^e) (pk : p=6144*k+1)
    (start : ℕ) (rows : List Evidence) (chk : scans start rows=true) (lo : start≤k)
    (hi : k < start+rows.length) : False := by
  induction rows generalizing start with
  | nil => simp at hi; omega
  | cons r rows ih =>
    simp only [scans,Bool.and_eq_true] at chk
    by_cases eq : start=k
    · obtain rfl := eq
      exact row_absurd ctx pr p2 m de dv r (pk ▸ chk.1)
    · simp only [List.length_cons] at hi
      exact ih _ chk.2 (by omega) (by omega)


end OMA.Fresh0510.NoThirteenOrders.HundredTable

namespace OMA.Fresh0510.NoThirteenOrders
open OMA.Fixed1729
private def excludedRange (a b : ℕ) : Prop := ∀ {p e k : ℕ} {F : Finset ℕ},
  Rules F → p.Prime → p≠2 → p∈F → 1024∣e → p∣1+29^e → p=6144*k+1 → a≤k → k<a+b → False
private theorem checkedRange (a b : ℕ) (rs : List HundredTable.Evidence) (len : rs.length=b)
    (check : HundredTable.scans a rs=true) : excludedRange a b := by
  intro p e k F ctx pr p2 m de src pk lo hi
  exact HundredTable.scan_absurd ctx pr p2 m de src pk a rs check lo (by rwa [len])
private def d2451 : List HundredTable.Evidence :=
  [.f 5,.f 13,.f 23,.f 7,.r [47],.f 5,.p 7371,.f 29,.f 19,.f 17,.f 5,.f 11,
   .p 7389,.f 809,.f 13,.f 5,.f 41,.f 7,.f 67,.f 1871,.f 5,.f 97,.f 11,.r [41],
   .f 7,.f 5,.f 17,.f 13,.f 131,.f 107,.f 5,.f 7,.f 709,.f 11,.f 31,.f 5,
   .f 29,.f 73,.f 7,.r [443],.f 5,.f 929,.p 7479,.f 17,.f 11,.f 5,.f 19,.f 3343,
   .f 23,.f 59,.f 5,.v [],.f 7,.f 13,.f 631,.f 5,.p 7521,.f 41,.p 7527,.f 7,
   .f 5,.f 2221,.f 71,.f 761,.f 941,.f 5,.f 7,.r [53],.f 61,.f 43,.f 5,.f 23]
private theorem g2451 : excludedRange 2451 72 :=
  checkedRange 2451 72 d2451 (by decide) (by decide +kernel)
private def d2523 : List HundredTable.Evidence :=
  [.f 521,.f 7,.p 7575,.f 5,.v [],.f 11,.p 7587,.f 13,.f 5,.v [],.f 251,.f 37,
   .f 19,.f 5,.v [],.f 7,.f 11,.r [458993],.f 5,.v [],.f 13,.v [7815169],.f 7,.f 5,
   .f 31,.f 359,.f 41,.f 11,.f 5,.f 7,.r [1031],.f 19,.f 103,.f 5,.v [],.f 3823,
   .f 7,.f 173,.f 5,.f 17,.f 43,.f 113,.f 277,.f 5,.f 47,.f 23,.f 13,.p 3855,
   .f 5,.f 11,.f 7,.f 29,.f 907,.f 5,.v [],.f 31,.f 17,.f 7,.f 5,.f 13,
   .f 11,.f 53,.f 3049,.f 5,.f 7,.r [2441],.v [4999],.f 41,.f 5,.f 19,.r [118891,29723],.f 7]
private theorem g2523 : excludedRange 2523 72 :=
  checkedRange 2523 72 d2523 (by decide) (by decide +kernel)
private def d2595 : List HundredTable.Evidence :=
  [.f 13,.f 5,.f 479,.p 3897,.f 1217,.v [19],.f 5,.f 2341,.f 29,.r [797],.f 11,.f 5,
   .p 7821,.f 7,.f 31,.f 131,.f 5,.f 151,.f 17,.f 23,.f 7,.f 5,.v [],.f 59,
   .p 7857,.f 3467,.f 5,.f 7,.p 7869,.r [53],.p 7875,.f 5,.f 11,.f 829,.f 7,.f 17,
   .f 5,.f 29,.p 7899,.f 13,.v [439],.f 5,.f 23,.f 11,.p 7917,.f 31,.f 5,.f 953,
   .f 7,.v [8122369],.f 37,.f 5,.f 13,.d [8134657,581047,13] [8134657] 7,.f 11,.f 7,.f 5,.v [],.f 3607,.f 157,
   .f 71,.f 5,.f 7,.f 103,.f 2063,.f 11,.f 5,.p 3993,.v [37,19],.f 7,.f 269,.f 5]
private theorem g2595 : excludedRange 2595 72 :=
  checkedRange 2595 72 d2595 (by decide) (by decide +kernel)
private def d2667 : List HundredTable.Evidence :=
  [.f 211,.f 19,.r [11],.f 67,.f 5,.f 41,.f 13,.f 313,.f 1867,.f 5,.f 59,.f 7,
   .f 547,.s [] 11,.f 5,.f 11,.f 23,.p 2013,.f 7,.f 5,.f 19,.r [8257537,137],.p 8067,.f 29,
   .f 5,.f 7,.f 11,.f 107,.f 109,.f 5,.f 83,.f 17,.f 7,.v [37,19],.f 5,.f 31,
   .p 8109,.f 11,.f 223,.f 5,.f 73,.f 47,.r [311],.r [69959],.f 5,.f 13,.f 7,.p 4071,
   .f 11,.f 5,.v [],.p 4077,.f 29,.f 7,.f 5,.f 317,.f 3307,.r [11],.f 13,.f 5,
   .f 7,.p 1023,.f 23,.f 433,.f 5,.f 17,.f 31,.f 7,.f 43,.f 5,.f 11,.f 13]
private theorem g2667 : excludedRange 2667 72 :=
  checkedRange 2667 72 d2667 (by decide) (by decide +kernel)
private def d2739 : List HundredTable.Evidence :=
  [.f 2179,.f 3217,.f 5,.f 197,.f 53,.f 19,.f 353,.f 5,.f 2087,.f 7,.f 17,.f 1303,
   .f 5,.f 23,.p 8259,.f 41,.f 7,.f 5,.f 491,.f 1741,.f 11,.v [457,229],.f 5,.f 7,
   .f 19,.f 13,.f 2311,.f 5,.f 2027,.p 519,.f 7,.f 11,.f 5,.f 409,.p 8319,.f 4057,
   .f 23,.f 5,.f 13,.f 43,.r [11],.f 73,.f 5,.f 19,.f 7,.f 251,.v [658117,329059],.f 5,
   .f 79,.r [89],.v [8567809],.f 7,.f 5,.f 11,.f 37,.f 199,.f 31,.f 5,.f 7,.f 23,
   .p 8397,.f 17,.f 5,.f 47,.f 11,.f 7,.p 8415,.f 5,.f 1297,.d [8161] [] 7,.v [19],.p 4215]
private theorem g2739 : excludedRange 2739 72 :=
  checkedRange 2739 72 d2739 (by decide) (by decide +kernel)
private def d2811 : List HundredTable.Evidence :=
  [.f 5,.v [],.p 8439,.f 11,.f 1061,.f 5,.f 17,.f 7,.f 967,.f 19,.f 5,.f 811,
   .f 1031,.f 61,.f 7,.f 5,.v [],.p 2121,.f 13,.f 37,.f 5,.f 7,.v [379],.f 17,
   .f 29,.f 5,.f 653,.f 563,.f 7,.r [101],.f 5,.f 13,.r [41],.f 23,.f 227,.f 5,
   .f 11,.f 149,.f 47,.f 1879,.f 5,.v [],.f 7,.f 59,.f 13,.f 5,.f 31,.f 11,
   .f 191,.f 7,.f 5,.v [],.f 83,.f 29,.f 293,.f 5,.f 7,.f 13,.f 11,.p 4305,
   .f 5,.f 131,.p 8619,.f 7,.f 3793,.f 5,.f 19,.f 181,.v [8844289],.f 11,.f 5,.v []]
private theorem g2811 : excludedRange 2811 72 :=
  checkedRange 2811 72 d2811 (by decide) (by decide +kernel)
private def d2883 : List HundredTable.Evidence :=
  [.f 1889,.p 2163,.f 17,.f 5,.f 3889,.f 7,.f 193,.f 23,.f 5,.f 1733,.f 29,.f 13,
   .f 7,.f 5,.p 8691,.f 643,.f 863,.f 2129,.f 5,.f 7,.f 113,.f 37,.f 4177,.f 5,
   .f 13,.f 107,.f 7,.r [8939521,1231,11],.f 5,.f 2557,.f 11,.f 139,.f 19,.f 5,.p 8751,.f 41,
   .f 17,.f 13,.f 5,.f 29,.f 7,.f 11,.f 3797,.f 5,.p 8781,.f 223,.p 8787,.f 7,
   .f 5,.v [],.f 13,.f 19,.f 11,.f 5,.f 7,.f 67,.f 71,.s [9031681] 11,.f 5,.p 4413,
   .f 47,.f 7,.f 79,.f 5,.f 619,.f 1609,.v [9059329],.f 31,.f 5,.v [],.f 17,.s [698053] 7]
private theorem g2883 : excludedRange 2883 72 :=
  checkedRange 2883 72 d2883 (by decide) (by decide +kernel)
private def d2955 : List HundredTable.Evidence :=
  [.f 53,.f 5,.f 11,.f 7,.f 13,.f 683,.f 5,.f 1637,.s [9102337] 7,.v [149269],.f 7,.f 5,
   .f 103,.f 11,.r [839],.f 17,.f 5,.f 7,.f 241,.f 2269,.p 8925,.f 5,.v [],.f 37,
   .f 7,.f 29,.f 5,.f 23,.f 2243,.v [9166849],.f 13,.f 5,.f 17,.r [11],.p 8967,.f 11,
   .f 5,.v [],.f 7,.r [59],.f 1567,.f 5,.f 149,.f 13,.f 73,.f 7,.f 5,.v [],
   .f 127,.f 17,.f 23,.f 5,.f 7,.f 53,.f 29,.f 19,.f 5,.f 11,.f 1069,.f 7,
   .f 37,.f 5,.f 443,.p 4527,.r [47],.f 1447,.f 5,.f 109,.f 11,.f 13,.f 2909,.f 5]
private theorem g2955 : excludedRange 2955 72 :=
  checkedRange 2955 72 d2955 (by decide) (by decide +kernel)
private def d3027 : List HundredTable.Evidence :=
  [.v [],.f 7,.f 19,.f 599,.f 5,.f 857,.p 9099,.f 11,.f 7,.f 5,.f 13,.f 17,
   .f 317,.f 383,.f 5,.f 7,.f 31,.f 521,.f 11,.f 5,.p 9141,.f 19,.f 7,.f 13,
   .f 5,.f 37,.f 139,.f 97,.f 17,.f 5,.f 2617,.p 4587,.f 181,.r [46307],.f 5,.v [],
   .f 7,.r [431],.f 151,.f 5,.f 11,.f 61,.r [1871],.f 7,.f 5,.f 17,.p 9219,.f 23,
   .v [19],.f 5,.f 7,.f 11,.f 43,.f 3833,.f 5,.f 41,.p 9249,.f 7,.f 89,.f 5,
   .p 9261,.f 1979,.f 11,.f 59,.f 5,.v [],.r [293],.s [] 19,.p 9285,.f 5,.f 23,.f 7]
private theorem g3027 : excludedRange 3027 72 :=
  checkedRange 3027 72 d3027 (by decide) (by decide +kernel)
private def d3099 : List HundredTable.Evidence :=
  [.v [9520129],.f 11,.f 5,.f 13,.f 79,.s [1933,967] 11,.f 7,.f 5,.v [],.r [9547777,280817],.p 9327,.v [151,19],
   .f 5,.f 7,.v [19],.f 53,.f 13,.f 5,.f 3167,.f 1187,.f 7,.f 23,.f 5,.f 11,
   .f 17,.f 19,.f 29,.f 5,.f 2381,.f 13,.f 61,.f 127,.f 5,.p 2349,.f 7,.f 131,
   .f 1259,.f 5,.f 101,.f 137,.f 67,.f 7,.f 5,.f 2089,.f 19,.f 11,.f 73,.f 5,
   .f 7,.f 2053,.f 59,.f 773,.f 5,.f 71,.f 601,.f 7,.f 11,.f 5,.f 17,.f 293,
   .f 257,.r [47],.f 5,.f 19,.f 37,.f 41,.f 43,.f 5,.f 13,.f 7,.r [572657],.v [19]]
private theorem g3099 : excludedRange 3099 72 :=
  checkedRange 3099 72 d3099 (by decide) (by decide +kernel)
private def d3171 : List HundredTable.Evidence :=
  [.f 5,.f 163,.f 103,.f 17,.f 7,.f 5,.f 11,.f 47,.f 2417,.f 13,.f 5,.f 7,
   .f 29,.f 349,.r [9784321,41],.f 5,.p 9561,.f 11,.f 7,.f 61,.f 5,.f 139,.f 13,.v [9811969],
   .f 83,.f 5,.f 397,.f 31,.f 11,.f 19,.f 5,.v [],.f 7,.f 3361,.f 41,.f 5,
   .p 9621,.f 17,.r [863],.f 7,.f 5,.f 23,.f 1093,.f 241,.f 373,.f 5,.f 7,.f 73,
   .f 13,.f 53,.f 5,.v [],.f 71,.f 7,.f 17,.f 5,.v [],.f 2333,.f 31,.r [11],
   .f 5,.f 11,.f 4421,.p 4851,.f 23,.f 5,.f 37,.f 7,.v [9950209],.f 109,.f 5,.f 17]
private theorem g3171 : excludedRange 3171 72 :=
  checkedRange 3171 72 d3171 (by decide) (by decide +kernel)
private def d3243 : List HundredTable.Evidence :=
  [.f 11,.f 1039,.f 7,.f 5,.f 239,.f 97,.s [337] 13,.p 4875,.f 5,.f 7,.f 229,.f 11,
   .r [131],.f 5,.f 19,.f 13,.f 7,.f 31,.f 5,.v [],.f 89,.v [10027009],.f 11,.f 5,
   .f 59,.v [10039297,5019649],.p 9807,.f 29,.f 5,.f 47,.f 7,.f 37,.f 137,.f 5,.p 9831,.f 83,
   .p 9837,.f 7,.f 5,.f 157,.p 9849,.f 13,.f 461,.f 5,.f 7,.f 2953,.r [59],.p 4935,
   .f 5,.f 1091,.f 17,.f 7,.f 19,.f 5,.f 13,.f 11,.f 29,.f 211,.f 5,.v [],
   .p 9909,.f 23,.p 9915,.f 5,.f 1759,.f 7,.f 11,.f 13,.f 5,.f 61,.f 971,.f 19]
private theorem g3243 : excludedRange 3243 72 :=
  checkedRange 3243 72 d3243 (by decide) (by decide +kernel)
private def d3315 : List HundredTable.Evidence :=
  [.f 7,.f 5,.v [],.f 3001,.f 47,.f 11,.f 5,.f 7,.f 13,.r [2803,701],.r [10214401,11],.f 5,
   .f 17,.f 29,.f 7,.f 179,.f 5,.v [],.f 19,.v [10242049],.f 163,.f 5,.f 43,.f 2837,
   .f 101,.f 67,.f 5,.f 11,.f 7,.f 17,.f 97,.f 5,.v [],.f 37,.f 13,.f 7,
   .f 5,.f 19,.f 11,.r [2551,11],.f 113,.f 5,.f 7,.f 1901,.d [103,13] [100183] 7,.f 389,.f 5,.f 13,
   .p 10089,.f 7,.f 71,.f 5,.f 151,.f 2003,.f 41,.v [10909],.f 5,.v [],.f 23,.f 223,
   .f 11,.f 5,.f 1861,.f 7,.f 53,.f 43,.f 5,.v [],.f 263,.f 31,.f 7,.f 5]
private theorem g3315 : excludedRange 3315 72 :=
  checkedRange 3315 72 d3315 (by decide) (by decide +kernel)
private def d3387 : List HundredTable.Evidence :=
  [.p 10161,.f 13,.d [47977] [] 7,.f 19,.f 5,.f 7,.f 1499,.f 659,.f 17,.f 5,.f 11,.v [19],
   .f 7,.f 2693,.f 5,.p 5103,.f 2777,.v [10457089],.v [10460161,2017,1009],.f 5,.f 67,.f 11,.f 19,.f 41,
   .f 5,.f 17,.f 7,.f 13,.f 29,.f 5,.f 4127,.v [619],.f 11,.f 7,.f 5,.f 37,
   .f 43,.f 3023,.f 173,.f 5,.f 7,.f 19,.f 17,.f 11,.f 5,.f 53,.r [113],.f 7,
   .p 10305,.f 5,.f 73,.p 5157,.f 157,.f 13,.f 5,.f 23,.f 107,.f 29,.f 167,.f 5,
   .f 19,.f 7,.f 2203,.f 2579,.f 5,.f 11,.f 13,.v [10610689],.f 7,.f 5,.f 829,.f 109]
private theorem g3387 : excludedRange 3387 72 :=
  checkedRange 3387 72 d3387 (by decide) (by decide +kernel)
private def d3459 : List HundredTable.Evidence :=
  [.f 37,.f 47,.f 5,.f 7,.f 11,.f 509,.f 23,.f 5,.f 2659,.f 113,.f 7,.f 139,
   .f 5,.f 269,.f 29,.f 11,.r [627953],.f 5,.f 31,.f 337,.f 13,.f 17,.f 5,.f 103,
   .f 7,.f 3119,.f 11,.f 5,.v [],.f 23,.p 10467,.f 7,.f 5,.f 13,.p 10479,.f 3463,
   .f 61,.f 5,.f 7,.f 79,.f 2371,.f 2113,.f 5,.f 29,.f 59,.f 7,.f 13,.f 5,
   .f 11,.f 31,.f 43,.f 73,.f 5,.v [],.f 827,.f 17,.f 3511,.f 5,.v [],.f 7,
   .v [3079],.v [79],.f 5,.f 701,.f 19,.f 2477,.f 7,.f 5,.f 83,.v [10838017,19],.f 11,.f 89]
private theorem g3459 : excludedRange 3459 72 :=
  checkedRange 3459 72 d3459 (by decide) (by decide +kernel)
private def d3531 : List HundredTable.Evidence :=
  [.f 5,.f 7,.f 37,.f 23,.p 10605,.f 5,.f 251,.f 53,.f 7,.f 11,.f 5,.f 19,
   .f 1487,.f 13,.s [10890241] 11,.f 5,.p 10641,.f 17,.f 137,.f 107,.f 5,.f 43,.f 7,.f 47,
   .f 479,.f 5,.f 13,.v [20899],.f 1193,.f 7,.f 5,.f 11,.r [173],.f 1097,.f 17,.f 5,
   .f 7,.f 1129,.p 10707,.f 13,.f 5,.v [],.f 11,.f 7,.r [354271,11071,173],.f 5,.f 79,.f 71,
   .v [10994689],.f 19,.f 5,.f 17,.f 13,.f 11,.f 103,.f 5,.f 3251,.f 7,.f 29,.f 199,
   .f 5,.v [],.f 149,.f 397,.f 7,.f 5,.f 223,.f 173,.f 17,.s [11059201] 7,.f 5,.f 7]
private theorem g3531 : excludedRange 3531 72 :=
  checkedRange 3531 72 d3531 (by decide) (by decide +kernel)
private def d3603 : List HundredTable.Evidence :=
  [.f 23,.r [11],.p 10815,.f 5,.f 37,.f 67,.f 7,.f 83,.f 5,.f 167,.f 313,.p 5421,
   .f 41,.f 5,.f 11,.f 19,.f 89,.d [1588663] [] 7,.f 5,.f 13,.f 7,.r [647],.f 359,.f 5,
   .f 1181,.f 11,.f 599,.f 7,.f 5,.f 31,.f 17,.r [1594807,311],.f 13,.f 5,.f 7,.f 43,
   .f 11,.r [385589],.f 5,.f 101,.f 683,.f 7,.f 3821,.f 5,.f 29,.f 13,.f 23,.f 11,
   .f 5,.v [],.f 823,.v [11225089],.s [193,97] 7,.f 5,.f 107,.f 7,.r [11],.r [359],.f 5,.v [],
   .f 31,.f 1549,.f 7,.f 5,.f 17,.v [3529],.f 151,.r [11],.f 5,.f 7,.f 257,.f 13]
private theorem g3603 : excludedRange 3603 72 :=
  checkedRange 3603 72 d3603 (by decide) (by decide +kernel)
private def d3675 : List HundredTable.Evidence :=
  [.f 19,.f 5,.p 11031,.f 61,.f 7,.f 59,.f 5,.v [],.f 11,.f 17,.p 11055,.f 5,
   .f 13,.f 103,.p 11067,.f 281,.f 5,.v [],.f 7,.f 11,.f 23,.f 5,.f 41,.f 2917,
   .p 11097,.f 7,.f 5,.v [],.r [11],.f 467,.f 11,.f 5,.f 7,.f 89,.f 449,.r [23],
   .f 5,.v [],.f 13,.f 7,.r [653],.f 5,.v [],.f 17,.v [11424769],.f 71,.f 5,.f 211,
   .f 2657,.f 43,.f 31,.f 5,.f 11,.f 7,.f 73,.v [1279],.f 5,.f 19,.f 97,.f 29,
   .f 7,.f 5,.v [],.f 11,.f 13,.f 4231,.f 5,.f 7,.f 101,.f 293,.f 1559,.f 5]
private theorem g3675 : excludedRange 3675 72 :=
  checkedRange 3675 72 d3675 (by decide) (by decide +kernel)
private def d3747 : List HundredTable.Evidence :=
  [.f 1583,.f 139,.f 7,.f 53,.f 5,.f 13,.f 157,.f 601,.f 37,.f 5,.f 421,.p 5637,
   .f 2099,.f 11,.f 5,.f 863,.f 7,.f 23,.f 13,.f 5,.f 43,.d [11575297,826807,181] [11575297] 7,.f 17,.f 7,
   .f 5,.p 2829,.f 547,.s [1656247] 11,.s [6661,3331] 7,.f 5,.f 7,.f 13,.f 41,.f 887,.f 5,.f 11,
   .f 181,.f 7,.f 109,.f 5,.f 23,.f 251,.f 19,.r [53],.f 5,.f 29,.f 11,.f 4663,
   .r [569],.f 5,.f 89,.f 7,.p 11397,.f 61,.f 5,.f 73,.f 17,.f 11,.f 7,.f 5,
   .f 113,.f 19,.f 67,.f 23,.f 5,.f 7,.f 4153,.f 79,.f 11,.f 5,.f 13,.f 31]
private theorem g3747 : excludedRange 3747 72 :=
  checkedRange 3747 72 d3747 (by decide) (by decide +kernel)
private def d3819 : List HundredTable.Evidence :=
  [.f 7,.f 17,.f 5,.p 5733,.f 137,.f 163,.p 11475,.f 5,.f 19,.f 757,.f 37,.f 13,
   .f 5,.f 1973,.f 7,.v [11778049],.f 919,.f 5,.f 11,.v [906949],.r [2837],.f 7,.f 5,.v [],
   .f 13,.f 101,.p 11535,.f 5,.f 7,.f 11,.f 31,.f 29,.f 5,.v [],.f 43,.f 7,
   .p 11565,.f 5,.f 59,.s [] 7,.f 11,.r [6673,47],.f 5,.f 71,.f 3623,.v [109],.f 19,.f 5,
   .f 179,.f 7,.f 13,.f 11,.f 5,.v [],.f 1931,.r [227],.f 7,.f 5,.f 233,.f 1873,
   .f 23,.f 31,.f 5,.f 7,.f 47,.f 19,.p 11655,.f 5,.f 139,.f 17,.f 7,.f 883]
private theorem g3819 : excludedRange 3819 72 :=
  checkedRange 3819 72 d3819 (by decide) (by decide +kernel)
private def d3891 : List HundredTable.Evidence :=
  [.f 5,.f 11,.f 79,.f 103,.f 13,.f 5,.v [],.r [11974657,257],.p 11697,.r [83],.f 5,.f 23,
   .f 7,.f 1531,.f 17,.f 5,.p 11721,.f 13,.f 53,.f 7,.f 5,.p 1467,.p 11739,.f 11,
   .p 11745,.f 5,.f 7,.r [2251,563],.f 4079,.f 113,.f 5,.f 17,.f 773,.f 7,.f 11,.f 5,
   .f 97,.f 983,.v [928453,19],.f 47,.f 5,.f 4019,.f 71,.f 13,.s [1726903,215863] 11,.f 5,.f 29,.f 7,
   .f 17,.f 37,.f 5,.f 31,.f 41,.f 173,.f 7,.f 5,.f 11,.f 23,.v [19],.f 277,
   .f 5,.f 7,.p 11859,.f 4483,.d [934597] [13] 7,.f 5,.p 11871,.f 11,.f 7,.f 13,.f 5,.f 53]
private theorem g3891 : excludedRange 3891 72 :=
  checkedRange 3891 72 d3891 (by decide) (by decide +kernel)
private def d3963 : List HundredTable.Evidence :=
  [.r [23],.f 181,.p 11895,.f 5,.p 11901,.f 3863,.f 11,.f 4271,.f 5,.f 79,.f 7,.s [97] 7,
   .f 59,.f 5,.f 37,.f 107,.f 19,.f 7,.f 5,.f 43,.f 61,.f 41,.f 577,.f 5,
   .f 7,.f 199,.p 11967,.f 17,.f 5,.v [],.f 641,.f 7,.f 29,.f 5,.f 103,.f 19,
   .f 13,.r [11],.f 5,.f 11,.f 109,.f 31,.f 191,.f 5,.f 17,.f 7,.f 4463,.f 67,
   .f 5,.f 13,.f 11,.f 37,.f 7,.f 5,.f 19,.p 6027,.f 127,.p 3015,.f 5,.f 7,
   .p 12069,.f 11,.f 13,.f 5,.v [],.r [1619],.f 7,.f 557,.f 5,.v [],.f 113,.f 59]
private theorem g3963 : excludedRange 3963 72 :=
  checkedRange 3963 72 d3963 (by decide) (by decide +kernel)
private def d4035 : List HundredTable.Evidence :=
  [.f 11,.f 5,.f 293,.f 13,.f 251,.f 23,.f 5,.f 1019,.f 7,.f 61,.f 4751,.f 5,
   .f 193,.f 1913,.f 3967,.f 7,.f 5,.f 4373,.f 29,.f 4943,.f 19,.f 5,.f 7,.f 17,
   .f 3347,.r [1171,293],.f 5,.p 6093,.f 23,.f 7,.r [1877],.f 5,.f 157,.f 11,.f 283,.r [735473],
   .f 5,.f 613,.p 12219,.f 19,.f 17,.f 5,.f 13,.f 7,.f 11,.d [103,13] [121687] 7,.f 5,.f 29,
   .p 12249,.r [137],.f 7,.f 5,.p 12261,.f 37,.p 12267,.f 11,.f 5,.f 7,.f 19,.f 73,
   .p 12285,.f 5,.f 31,.p 6147,.f 7,.f 103,.f 5,.v [],.f 13,.f 1297,.f 61,.f 5]
private theorem g4035 : excludedRange 4035 72 :=
  checkedRange 4035 72 d4035 (by decide) (by decide +kernel)
private def d4107 : List HundredTable.Evidence :=
  [.f 41,.f 83,.f 17,.f 233,.f 5,.f 11,.f 7,.r [41],.f 4159,.f 5,.f 173,.f 47,
   .r [809],.f 7,.f 5,.f 151,.f 11,.f 3761,.f 37,.f 5,.f 7,.f 31,.f 13,.f 79,
   .f 5,.f 23,.f 4391,.f 7,.p 12405,.f 5,.v [],.f 389,.p 12417,.f 29,.f 5,.f 13,
   .f 17,.f 67,.f 11,.f 5,.f 101,.f 7,.p 12447,.f 19,.f 5,.f 59,.f 89,.f 43,
   .f 7,.f 5,.f 353,.f 449,.f 31,.f 17,.f 5,.f 7,.p 12489,.v [412639],.f 47,.f 5,
   .f 11,.f 13,.f 7,.p 6255,.f 5,.f 263,.p 12519,.f 53,.f 1747,.f 5,.f 17,.f 11]
private theorem g4107 : excludedRange 4107 72 :=
  checkedRange 4107 72 d4107 (by decide) (by decide +kernel)
private def d4179 : List HundredTable.Evidence :=
  [.s [] 3583,.v [37,19],.f 5,.f 131,.f 7,.f 643,.f 619,.f 5,.f 199,.f 19,.f 11,.f 7,
   .f 5,.f 107,.p 12579,.f 13,.v [199],.f 5,.f 7,.f 29,.f 37,.f 11,.f 5,.f 2689,
   .f 103,.f 7,.p 12615,.f 5,.f 13,.f 677,.f 79,.f 2251,.f 5,.f 47,.r [12942337,380657],.f 2309,
   .d [13] [] 7,.f 5,.f 71,.f 7,.f 1433,.f 13,.f 5,.f 11,.f 701,.f 23,.f 7,.f 5,
   .f 29,.f 17,.f 2039,.f 41,.f 5,.f 7,.f 11,.f 137,.r [13009921,224309],.f 5,.v [],.r [13019137,11],
   .f 7,.f 43,.f 5,.f 89,.f 4457,.f 11,.f 17,.f 5,.f 23,.f 101,.f 1009,.f 4049]
private theorem g4179 : excludedRange 4179 72 :=
  checkedRange 4179 72 d4179 (by decide) (by decide +kernel)
private def d4251 : List HundredTable.Evidence :=
  [.f 5,.f 31,.f 7,.r [101],.f 11,.f 5,.p 12771,.f 487,.f 13,.f 7,.f 5,.f 17,
   .p 12789,.f 19,.f 5119,.f 5,.f 7,.f 401,.p 12807,.f 23,.f 5,.f 13,.f 37,.f 7,
   .f 691,.f 5,.f 11,.f 67,.f 17,.f 53,.f 5,.f 4229,.f 19,.f 971,.f 13,.f 5,
   .v [],.f 7,.p 12867,.f 173,.f 5,.v [],.f 23,.p 6441,.f 7,.f 5,.v [],.f 13,
   .f 11,.v [109],.f 5,.f 7,.r [131],.f 139,.f 1187,.f 5,.f 317,.r [11],.f 7,.f 11,
   .f 5,.f 41,.f 17,.f 29,.f 97,.f 5,.f 1427,.f 197,.f 4241,.f 547,.f 5,.v []]
private theorem g4251 : excludedRange 4251 72 :=
  checkedRange 4251 72 d4251 (by decide) (by decide +kernel)
private def d4323 : List HundredTable.Evidence :=
  [.f 7,.f 13,.r [719],.f 5,.p 12981,.r [227],.f 59,.f 7,.f 5,.f 11,.f 53,.f 373,
   .f 3517,.f 5,.f 7,.f 149,.f 23,.f 19,.f 5,.f 4547,.f 11,.f 7,.f 31,.f 5,
   .f 17,.p 3261,.f 61,.f 13,.f 5,.f 283,.f 41,.f 11,.f 211,.f 5,.f 83,.f 7,
   .f 19,.r [41],.f 5,.f 23,.f 13,.f 17,.f 7,.f 5,.f 79,.r [653],.f 43,.f 3491,
   .f 5,.f 7,.f 2161,.f 1409,.r [13440001,163,41],.f 5,.p 13131,.f 19,.f 7,.r [2039],.f 5,.v [],
   .f 1091,.f 37,.f 23,.f 5,.f 11,.f 59,.f 13,.r [89],.f 5,.v [],.f 7,.f 41]
private theorem g4323 : excludedRange 4323 72 :=
  checkedRange 4323 72 d4323 (by decide) (by decide +kernel)
private def d4395 : List HundredTable.Evidence :=
  [.p 13185,.f 5,.f 19,.f 11,.r [263],.f 7,.f 5,.f 13,.f 271,.f 179,.f 1013,.f 5,
   .f 7,.f 23,.f 11,.f 61,.f 5,.f 43,.r [3461],.f 7,.f 13,.f 5,.p 13251,.r [11],
   .f 241,.f 11,.f 5,.v [],.f 1279,.f 151,.f 3559,.f 5,.f 661,.f 7,.p 13287,.f 29,
   .f 5,.f 17,.f 193,.f 227,.f 7,.f 5,.p 13311,.f 31,.f 53,.f 83,.f 5,.f 7,
   .f 139,.f 131,.f 977,.f 5,.f 47,.r [13664257,359],.f 7,.f 101,.f 5,.p 3339,.f 11,.f 13,
   .f 43,.f 5,.f 1667,.f 37,.f 29,.f 1811,.f 5,.f 433,.f 7,.f 11,.f 2803,.f 5]
private theorem g4395 : excludedRange 4395 72 :=
  checkedRange 4395 72 d4395 (by decide) (by decide +kernel)
private def d4467 : List HundredTable.Evidence :=
  [.f 13,.p 3351,.f 31,.f 7,.f 5,.v [],.f 19,.r [63337,11],.f 11,.f 5,.f 7,.r [809201],
   .f 67,.f 13,.f 5,.f 509,.f 17,.f 7,.f 113,.f 5,.f 149,.f 29,.f 223,.f 797,
   .f 5,.f 19,.f 13,.f 47,.f 37,.f 5,.f 11,.f 7,.f 1741,.f 17,.f 5,.v [],
   .f 3617,.f 277,.f 7,.f 5,.f 181,.f 11,.f 89,.f 353,.f 5,.f 7,.f 107,.f 593,
   .f 197,.f 5,.f 17,.f 769,.f 7,.f 739,.f 5,.v [],.f 23,.r [41],.f 79,.f 5,
   .f 127,.f 307,.f 331,.f 11,.f 5,.f 13,.f 7,.f 17,.f 3229,.f 5,.p 13611,.f 157]
private theorem g4467 : excludedRange 4467 72 :=
  checkedRange 4467 72 d4467 (by decide) (by decide +kernel)
private def d4539 : List HundredTable.Evidence :=
  [.f 1319,.f 7,.f 5,.f 1867,.f 571,.s [] 7,.f 13,.f 5,.f 7,.f 109,.f 19,.p 6825,
   .f 5,.f 11,.f 2731,.f 7,.p 13665,.f 5,.f 1609,.f 13,.p 13677,.f 3203,.f 5,.f 31,
   .f 11,.r [83],.f 59,.f 5,.f 2459,.f 7,.f 23,.p 6855,.f 5,.f 71,.v [7879],.f 11,
   .f 7,.f 5,.v [],.f 191,.f 457,.f 349,.f 5,.f 7,.f 179,.f 13,.f 11,.f 5,
   .f 19,.f 47,.f 7,.r [14100481,11],.f 5,.f 23,.f 31,.r [11],.f 3851,.f 5,.f 13,.f 53,
   .f 41,.r [71],.f 5,.f 17,.f 7,.f 29,.f 73,.f 5,.f 11,.s [14155777] 13,.p 13827,.f 7]
private theorem g4539 : excludedRange 4539 72 :=
  checkedRange 4539 72 d4539 (by decide) (by decide +kernel)
private def d4611 : List HundredTable.Evidence :=
  [.f 5,.v [],.f 67,.f 167,.f 23,.f 5,.f 7,.f 11,.f 17,.f 107,.f 5,.f 821,
   .f 13,.f 7,.f 19,.f 5,.f 43,.p 3471,.f 11,.r [23],.f 5,.v [],.f 29,.f 641,
   .f 47,.f 5,.p 13911,.f 7,.f 163,.f 11,.f 5,.p 6963,.f 37,.f 19,.f 7,.f 5,
   .v [],.r [839921],.f 13,.s [14284801,97] 7,.f 5,.f 7,.f 17,.f 61,.f 31,.f 5,.f 109,.p 6987,
   .f 7,.f 241,.f 5,.f 11,.f 19,.r [47],.f 1489,.f 5,.f 887,.f 461,.f 401,.f 17,
   .f 5,.v [],.f 7,.f 271,.f 13,.f 5,.f 4637,.f 73,.f 719,.f 7,.f 5,.f 19]
private theorem g4611 : excludedRange 4611 72 :=
  checkedRange 4611 72 d4611 (by decide) (by decide +kernel)
private def d4683 : List HundredTable.Evidence :=
  [.f 59,.f 11,.f 613,.f 5,.f 7,.f 13,.f 83,.f 503,.f 5,.p 3519,.r [11],.f 7,
   .f 11,.f 5,.f 1129,.f 263,.f 1439,.f 1277,.f 5,.f 359,.f 97,.f 17,.r [59],.f 5,
   .f 23,.f 7,.v [19],.v [14469121,151,19],.f 5,.f 197,.f 43,.f 13,.f 7,.f 5,.f 11,.f 103,
   .f 1481,.f 19,.f 5,.f 7,.r [14509057,426737],.f 2207,.p 14175,.f 5,.f 13,.f 11,.f 7,.f 23,
   .f 5,.v [],.f 2221,.f 5147,.v [37,19],.f 5,.v [],.f 17,.f 11,.f 13,.f 5,.f 59,
   .f 7,.r [53],.f 487,.f 5,.f 67,.f 31,.f 29,.f 7,.f 5,.f 1193,.f 13,.f 37]
private theorem g4683 : excludedRange 4683 72 :=
  checkedRange 4683 72 d4683 (by decide) (by decide +kernel)
private def d4755 : List HundredTable.Evidence :=
  [.f 17,.f 5,.f 7,.f 19,.r [11],.r [751,47],.f 5,.f 79,.f 41,.f 7,.p 14295,.f 5,
   .f 1237,.r [23],.f 191,.r [11],.f 5,.f 11,.f 883,.f 1523,.r [389],.f 5,.f 19,.f 7,
   .f 13,.r [14684161,7342081,11],.f 5,.f 137,.f 11,.f 199,.f 7,.f 5,.p 14361,.r [431],.f 17,.d [14714881,13] [14714881] 7,
   .f 5,.f 7,.v [14724097,7362049],.f 11,.r [1787],.f 5,.f 761,.p 7197,.f 7,.f 97,.f 5,.f 163,
   .f 2437,.f 41,.f 11,.f 5,.f 29,.f 1181,.f 173,.f 31,.f 5,.f 1847,.f 7,.f 67,
   .f 19,.f 5,.f 269,.f 13,.f 193,.f 7,.f 5,.f 23,.f 17,.f 73,.r [11],.f 5]
private theorem g4755 : excludedRange 4755 72 :=
  checkedRange 4755 72 d4755 (by decide) (by decide +kernel)
private def d4827 : List HundredTable.Evidence :=
  [.f 7,.f 37,.p 14487,.v [439],.f 5,.v [],.f 4603,.f 7,.f 307,.f 5,.f 61,.f 11,
   .f 4327,.f 17,.f 5,.f 43,.p 14529,.f 13,.f 23,.f 5,.v [],.f 7,.f 11,.r [53],
   .f 5,.f 157,.f 19,.f 101,.f 7,.f 5,.f 13,.f 1381,.p 14577,.f 11,.f 5,.f 7,
   .f 53,.v [14942209],.f 29,.f 5,.f 547,.f 23,.f 7,.f 13,.f 5,.f 19,.d [2138551,13] [] 7,.f 17,
   .f 109,.f 5,.f 151,.d [1021] [13] 7,.v [14988289],.f 1087,.f 5,.f 11,.f 7,.r [71],.f 43,.f 5,
   .f 2903,.f 227,.p 14667,.f 7,.f 5,.f 1499,.f 11,.f 29,.f 433,.f 5,.f 7,.f 61]
private theorem g4827 : excludedRange 4827 72 :=
  checkedRange 4827 72 d4827 (by decide) (by decide +kernel)
private def d4899 : List HundredTable.Evidence :=
  [.p 14697]
private theorem g4899 : excludedRange 4899 1 :=
  checkedRange 4899 1 d4899 (by decide) (by decide +kernel)
private def d4901 : List HundredTable.Evidence :=
  [.f 5,.f 37,.f 31,.f 7,.f 1907,.f 5,.p 14721,.f 17,.f 13,.f 19,.f 5,.v [],
   .r [11],.f 23,.f 11,.f 5,.f 47,.f 7,.f 59,.f 79,.f 5,.f 13,.f 29,.f 103,
   .f 7,.f 5,.f 41,.f 43,.f 19,.v [1164997,582499],.f 5,.f 7,.r [569],.f 31,.f 13,.f 5,
   .f 11,.f 83,.f 7,.r [1871],.f 5,.f 17,.f 2341,.s [97] 7,.f 271,.f 5,.f 2539,.f 11,
   .v [15203329],.r [2172343,41],.f 5,.f 29,.f 7,.f 89,.f 101,.f 5,.p 14871,.f 257,.f 11,.f 7,
   .f 5,.v [],.r [15246337,43,11],.f 47,.f 31,.f 5,.f 7,.f 41,.f 53,.f 11,.f 5,.v []]
private theorem g4901 : excludedRange 4901 72 :=
  checkedRange 4901 72 d4901 (by decide) (by decide +kernel)
private def d4973 : List HundredTable.Evidence :=
  [.r [15277057,101],.f 7,.p 14925,.f 5,.p 14931,.f 59,.s [] 11,.f 431,.f 5,.f 173,.f 23,.f 109,
   .p 14955,.f 5,.f 13,.f 7,.f 911,.p 7485,.f 5,.f 11,.f 17,.f 97,.f 7,.f 5,
   .f 2683,.f 71,.f 79,.f 13,.f 5,.f 7,.f 11,.v [15372289],.f 19,.f 5,.v [],.s [] 13,
   .f 7,.f 17,.f 5,.f 193,.f 13,.f 11,.f 67,.f 5,.f 379,.r [15415297,265781],.p 15057,.f 61,
   .f 5,.f 53,.f 7,.f 19,.f 11,.f 5,.f 17,.f 151,.f 23,.f 7,.f 5,.v [],
   .f 1217,.f 4951,.f 127,.f 5,.f 7,.f 3271,.f 13,.s [] 47,.f 5,.f 233,.f 19,.f 7]
private theorem g4973 : excludedRange 4973 72 :=
  checkedRange 4973 72 d4973 (by decide) (by decide +kernel)
private def d5045 : List HundredTable.Evidence :=
  [.p 15135,.f 5,.f 11,.f 107,.f 439,.f 37,.f 5,.f 13,.f 1607,.f 541,.p 15165,.f 5,
   .f 43,.f 7,.p 15177,.f 2399,.f 5,.f 19,.p 15189,.v [15556609],.f 7,.f 5,.f 1979,.f 29,
   .f 11,.f 401,.f 5,.f 7,.p 15219,.p 7611,.f 23,.f 5,.f 4283,.f 13,.f 7,.f 11,
   .f 5,.f 67,.f 149,.v [15618049],.f 229,.f 5,.f 37,.f 661,.f 31,.f 563,.f 5,.v [],
   .f 7,.f 2767,.f 17,.f 5,.f 29,.f 23,.f 131,.f 7,.f 5,.f 11,.p 15309,.f 13,
   .f 47,.f 5,.f 7,.v [19],.v [15694849],.r [152407,19051,11],.f 5,.f 17,.f 11,.f 7,.f 167,.f 5]
private theorem g5045 : excludedRange 5045 72 :=
  checkedRange 5045 72 d5045 (by decide) (by decide +kernel)
private def d5117 : List HundredTable.Evidence :=
  [.f 13,.r [59],.f 19,.f 31,.f 5,.p 7683,.r [211,53],.f 11,.f 1543,.f 5,.f 5153,.f 7,
   .f 17,.f 13,.f 5,.f 41,.p 15399,.f 4349,.f 7,.f 5,.v [],.f 19,.f 577,.f 71,
   .f 5,.f 7,.f 13,.f 23,.f 1223,.f 5,.v [],.f 3061,.f 7,.p 7725,.f 5,.f 47,
   .d [643] [] 7,.f 2239,.f 29,.f 5,.f 11,.f 223,.f 239,.r [37123,9281],.f 5,.f 127,.f 7,.p 3873,
   .v [19],.f 5,.f 23,.f 11,.f 13,.f 7,.f 5,.v [],.f 41,.r [107],.f 2389,.f 5,
   .f 7,.f 313,.f 11,.f 17,.f 5,.f 13,.p 15549,.f 7,.p 15555,.f 5,.f 83,.f 97]
private theorem g5117 : excludedRange 5117 72 :=
  checkedRange 5117 72 d5117 (by decide) (by decide +kernel)
private def d5189 : List HundredTable.Evidence :=
  [.f 73,.f 11,.f 5,.f 2081,.f 137,.r [479],.f 13,.f 5,.f 17,.f 7,.f 47,.v [15974401,19],
   .f 5,.f 109,.f 61,.p 3903,.f 7,.f 5,.p 15621,.f 13,.f 293,.r [11],.f 5,.f 7,
   .f 23,.f 17,.f 257,.f 5,.p 15651,.f 4813,.f 7,.r [131],.f 5,.f 3701,.f 11,.f 263,
   .r [16051201,8025601,83],.f 5,.f 743,.f 3331,.f 43,.f 131,.f 5,.f 149,.f 7,.f 11,.f 37,.f 5,
   .p 15711,.f 1861,.r [71],.f 7,.f 5,.f 29,.f 2269,.f 31,.f 11,.f 5,.f 7,.f 17,
   .p 15747,.r [16128001,11],.f 5,.f 19,.r [587],.f 7,.f 41,.f 5,.v [],.f 101,.f 23,.f 13]
private theorem g5189 : excludedRange 5189 72 :=
  checkedRange 5189 72 d5189 (by decide) (by decide +kernel)
private def d5261 : List HundredTable.Evidence :=
  [.f 5,.f 73,.f 2633,.f 61,.f 17,.f 5,.f 11,.f 7,.f 3019,.f 83,.f 5,.f 37,
   .f 13,.r [23],.f 7,.f 5,.f 139,.f 11,.f 929,.r [89],.f 5,.f 7,.f 67,.f 5227,
   .f 97,.f 5,.f 53,.v [16244737,8122369],.f 7,.f 19,.f 5,.f 617,.f 47,.f 251,.p 15885,.f 5,
   .f 1579,.f 613,.f 13,.f 11,.f 5,.v [],.f 7,.f 1559,.f 23,.f 5,.p 15921,.v [157,79],
   .f 19,.f 7,.f 5,.f 13,.p 15939,.f 229,.f 43,.f 5,.f 7,.r [2063],.f 709,.r [11],
   .f 5,.f 11,.f 157,.f 7,.f 13,.f 5,.v [],.f 19,.f 29,.f 137,.f 5,.f 59]
private theorem g5261 : excludedRange 5261 72 :=
  checkedRange 5261 72 d5261 (by decide) (by decide +kernel)
private def d5333 : List HundredTable.Evidence :=
  [.f 11,.f 4409,.f 73,.f 5,.f 31,.f 7,.r [3851],.f 47,.f 5,.f 191,.f 419,.f 11,
   .f 7,.f 5,.f 19,.v [52489],.f 2549,.f 17,.f 5,.f 7,.f 71,.r [59],.f 11,.f 5,
   .p 16071,.f 29,.f 7,.s [16465921] 11,.f 5,.f 1753,.f 3529,.f 13,.p 16095,.f 5,.f 17,.f 31,
   .f 107,.d [2356663,223] [] 7,.f 5,.v [],.f 7,.f 23,.r [11],.f 5,.f 11,.f 41,.f 1399,.f 7,
   .f 5,.f 97,.f 37,.f 17,.f 19,.f 5,.f 7,.f 11,.f 113,.f 13,.f 5,.v [],
   .f 53,.f 7,.f 3659,.f 5,.f 23,.f 193,.f 11,.v [16588801,37,19],.f 5,.v [],.f 13,.f 19]
private theorem g5333 : excludedRange 5333 72 :=
  checkedRange 5333 72 d5333 (by decide) (by decide +kernel)
private def d5405 : List HundredTable.Evidence :=
  [.d [2372023,296503,13] [] 7,.f 5,.p 16221,.f 7,.p 16227,.f 11,.f 5,.f 181,.s [] 59,.f 547,.f 7,.f 5,
   .f 67,.f 17,.f 41,.f 23,.f 5,.f 7,.f 19,.f 71,.p 16275,.f 5,.v [],.v [16674817,19],
   .f 7,.f 31,.f 5,.f 11,.r [53],.f 47,.f 17,.f 5,.f 4919,.p 8157,.f 103,.f 523,
   .f 5,.f 13,.f 7,.f 43,.f 29,.f 5,.f 61,.f 2447,.f 167,.f 7,.f 5,.f 17,
   .f 373,.f 11,.f 13,.f 5,.f 7,.r [23],.v [16770049],.f 41,.f 5,.f 2531,.s [] 11,.f 7,
   .f 11,.f 5,.f 137,.f 13,.f 17,.f 643,.f 5,.f 257,.f 79,.f 29,.f 2393,.f 5]
private theorem g5405 : excludedRange 5405 72 :=
  checkedRange 5405 72 d5405 (by decide) (by decide +kernel)
private def d5477 : List HundredTable.Evidence :=
  [.v [],.f 7,.f 97,.f 19,.f 5,.v [],.p 16449,.f 67,.f 7,.f 5,.f 11,.f 89,
   .f 23,.r [353],.f 5,.f 7,.f 457,.f 13,.f 71,.f 5,.p 16491,.f 11,.f 7,.f 197,
   .f 5,.f 113,.f 17,.f 607,.f 449,.f 5,.f 13,.f 61,.f 11,.f 4789,.f 5,.f 23,
   .f 7,.r [491],.f 2083,.f 5,.v [],.f 19,.f 83,.f 7,.f 5,.f 331,.f 31,.s [] 7,
   .p 16575,.f 5,.f 7,.f 47,.f 109,.f 43,.f 5,.f 29,.f 13,.f 7,.f 23,.f 5,
   .f 17,.f 1831,.f 1151,.r [11],.f 5,.f 11,.f 127,.v [409],.f 251,.f 5,.f 1627,.f 7]
private theorem g5477 : excludedRange 5477 72 :=
  checkedRange 5477 72 d5477 (by decide) (by decide +kernel)
private def d5549 : List HundredTable.Evidence :=
  [.f 1153,.r [23],.f 5,.f 53,.f 11,.f 17,.f 7,.f 5,.f 601,.f 23,.f 13,.r [83],
   .f 5,.f 7,.r [17089537,41],.f 11,.p 16695,.f 5,.p 16701,.f 37,.f 7,.p 8355,.f 5,.f 13,
   .f 43,.v [79],.f 11,.f 5,.f 89,.v [17135617,8567809],.f 397,.f 199,.f 5,.v [],.f 7,.s [] 11,
   .f 13,.f 5,.v [],.f 17,.f 1213,.f 7,.f 5,.v [],.f 181,.f 19,.f 541,.f 5,
   .f 7,.f 13,.f 2819,.f 2273,.f 5,.f 83,.f 857,.f 7,.f 17,.f 5,.f 2111,.f 11,
   .f 2357,.s [17233921,15091] 7,.f 5,.f 277,.f 19,.p 8421,.f 113,.f 5,.f 163,.f 7,.f 11,.s [17264641,97] 7]
private theorem g5549 : excludedRange 5549 72 :=
  checkedRange 5549 72 d5549 (by decide) (by decide +kernel)
private def d5621 : List HundredTable.Evidence :=
  [.f 5,.f 17,.f 131,.f 13,.f 7,.f 5,.f 23,.p 4221,.f 3301,.f 11,.f 5,.f 7,
   .d [1063] [223] 7,.f 3049,.f 409,.f 5,.f 13,.f 109,.f 7,.v [19],.f 5,.f 37,.f 4877,.v [21379],
   .f 103,.f 5,.f 31,.f 29,.f 521,.f 13,.f 5,.f 11,.f 7,.v [17369089],.p 16965,.f 5,
   .f 179,.f 53,.f 43,.f 7,.f 5,.f 101,.f 11,.f 3547,.f 41,.f 5,.f 7,.r [101],
   .f 47,.f 19,.f 5,.v [],.f 17,.f 7,.f 443,.f 5,.f 29,.f 31,.f 37,.r [17448961,101],
   .f 5,.p 8523,.p 17049,.f 5779,.f 11,.f 5,.v [],.f 7,.f 13,.f 17,.f 5,.f 683]
private theorem g5621 : excludedRange 5621 72 :=
  checkedRange 5621 72 d5621 (by decide) (by decide +kernel)
private def d5693 : List HundredTable.Evidence :=
  [.p 17079,.f 139,.f 7,.f 5,.f 197,.r [47],.f 5557,.f 73,.f 5,.f 7,.f 491,.v [17522689],
   .p 17115,.f 5,.f 11,.f 19,.f 7,.f 79,.f 5,.v [],.p 17139,.r [263],.f 13,.f 5,
   .v [],.f 11,.f 23,.f 967,.f 5,.p 8583,.f 7,.f 17,.f 2011,.f 5,.f 19,.f 13,
   .f 11,.f 7,.f 5,.v [],.v [17611777,37,19],.p 8601,.f 29,.f 5,.f 7,.r [11],.p 17217,.f 11,
   .f 5,.f 23,.f 1997,.f 7,.f 43,.f 5,.f 41,.f 103,.f 661,.f 263,.f 5,.f 61,
   .f 37,.f 13,.f 89,.f 5,.p 17271,.f 7,.f 1301,.r [11],.f 5,.f 11,.f 47,.f 29]
private theorem g5693 : excludedRange 5693 72 :=
  checkedRange 5693 72 d5693 (by decide) (by decide +kernel)
private def d5765 : List HundredTable.Evidence :=
  [.f 7,.f 5,.f 13,.f 83,.p 17307,.f 97,.f 5,.f 7,.f 11,.f 181,.f 17,.f 5,
   .f 1423,.v [91969],.f 7,.f 13,.f 5,.v [],.f 151,.f 11,.v [17771521,8885761,79],.f 5,.p 17361,.f 23,
   .f 79,.f 37,.f 5,.f 17,.f 7,.f 157,.f 11,.f 5,.f 107,.p 8697,.p 17397,.f 7,
   .f 5,.f 31,.f 19,.f 59,.f 1973,.f 5,.f 7,.s [] 37,.f 17,.f 47,.f 5,.v [],
   .f 61,.f 7,.p 17445,.f 5,.f 11,.s [] 7,.f 13,.r [17879041,8939521,1231,11],.f 5,.f 19,.p 17469,.f 2957,
   .r [9433,53],.f 5,.f 37,.f 7,.f 41,.v [19],.f 5,.f 13,.f 31,.f 23,.f 7,.f 5]
private theorem g5765 : excludedRange 5765 72 :=
  checkedRange 5765 72 d5765 (by decide) (by decide +kernel)
private def d5837 : List HundredTable.Evidence :=
  [.f 337,.r [34031],.f 11,.r [587],.f 5,.f 7,.f 17,.f 89,.f 13,.f 5,.f 173,.f 4799,
   .f 7,.f 11,.f 5,.f 4801,.f 331,.v [17983489],.f 587,.f 5,.f 23,.f 13,.f 4909,.f 17,
   .f 5,.f 421,.f 7,.f 31,.f 241,.f 5,.f 97,.f 79,.v [581599],.f 7,.f 5,.f 11,
   .p 17619,.f 43,.p 17625,.f 5,.f 7,.f 137,.f 19,.f 23,.f 5,.f 347,.f 11,.f 7,
   .f 131,.f 5,.p 17661,.r [167],.f 277,.f 1373,.f 5,.f 317,.f 269,.f 11,.f 31,.f 5,
   .f 13,.f 7,.v [17749],.f 911,.f 5,.v [],.f 23,.f 47,.f 7,.f 5,.v [],.f 1511]
private theorem g5837 : excludedRange 5837 72 :=
  checkedRange 5837 72 d5837 (by decide) (by decide +kernel)
private def d5909 : List HundredTable.Evidence :=
  [.f 29,.f 13,.f 5,.f 7,.p 17739,.f 1447,.f 191,.f 5,.f 19,.f 2789,.f 7,.r [683],
   .f 5,.f 59,.f 13,.f 127,.f 1483,.f 5,.f 11,.f 17,.f 1999,.f 4993,.f 5,.v [],
   .f 7,.f 83,.f 61,.f 5,.p 17811,.f 11,.p 17817,.f 7,.f 5,.v [],.f 163,.f 829,
   .f 17,.f 5,.f 7,.v [2269],.f 11,.f 167,.f 5,.f 41,.f 67,.f 7,.f 19,.f 5,
   .f 31,.r [11],.f 2609,.f 11,.f 5,.f 13,.f 523,.f 97,.f 101,.f 5,.f 29,.f 7,
   .r [11],.f 743,.f 5,.f 23,.p 17919,.f 19,.f 7,.f 5,.f 149,.f 199,.f 17,.r [11]]
private theorem g5909 : excludedRange 5909 72 :=
  checkedRange 5909 72 d5909 (by decide) (by decide +kernel)
private def d5981 : List HundredTable.Evidence :=
  [.f 5,.f 7,.f 4423,.v [18382849],.r [173],.f 5,.p 17961,.f 13,.f 7,.s [1567] 7,.f 5,.f 71,
   .f 11,.f 827,.f 23,.f 5,.p 17991,.f 47,.f 3881,.f 4091,.f 5,.p 9003,.f 7,.f 11,
   .p 18015,.f 5,.v [],.f 2677,.f 509,.f 7,.f 5,.f 19,.f 17,.f 13,.f 11,.f 5,
   .f 7,.f 23,.f 31,.f 67,.f 5,.f 89,.f 227,.f 7,.f 29,.f 5,.f 13,.f 709,
   .f 53,.f 17,.f 5,.v [],.r [23],.f 41,.r [11],.f 5,.f 11,.f 7,.f 467,.f 13,
   .f 5,.f 619,.f 211,.f 409,.f 7,.f 5,.f 17,.f 11,.f 37,.f 19,.f 5,.f 7]
private theorem g5981 : excludedRange 5981 72 :=
  checkedRange 5981 72 d5981 (by decide) (by decide +kernel)
private def d6053 : List HundredTable.Evidence :=
  [.f 13,.f 29,.p 18165,.f 5,.f 61,.p 9087,.f 7,.r [599],.f 5,.f 997,.f 71,.f 17,
   .f 73,.f 5,.f 113,.s [] 11,.f 19,.f 11,.f 5,.v [],.f 7,.f 109,.f 41,.f 5,
   .p 18231,.r [317],.f 13,.f 7,.f 5,.f 53,.f 29,.f 797,.f 151,.f 5,.f 7,.f 19,
   .f 43,.r [11],.f 5,.f 11,.f 2693,.f 7,.r [1723,431],.f 5,.v [],.f 17,.f 59,.f 83,
   .f 5,.f 653,.f 11,.f 383,.f 13,.f 5,.f 19,.f 7,.r [461],.f 23,.f 5,.f 29,
   .f 643,.f 11,.f 7,.f 5,.f 167,.f 13,.f 463,.r [18800641,46307],.f 5,.f 7,.f 37,.f 1667]
private theorem g6053 : excludedRange 6053 72 :=
  checkedRange 6053 72 d6053 (by decide) (by decide +kernel)
private def d6125 : List HundredTable.Evidence :=
  [.f 11,.f 5,.v [],.f 3947,.f 7,.r [311],.f 5,.f 17,.f 23,.f 71,.f 53,.f 5,
   .p 18411,.f 73,.f 47,.f 5953,.f 5,.f 6143,.f 7,.f 13,.f 19,.f 5,.f 11,.r [23],
   .f 17,.f 7,.f 5,.f 137,.v [19],.f 67,.d [18908161,13] [18908161] 7,.f 5,.f 7,.f 11,.v [18920449],.f 37,
   .f 5,.f 269,.p 18489,.f 7,.f 569,.f 5,.f 101,.r [47],.f 11,.f 13,.f 5,.v [],
   .f 5843,.f 31,.f 43,.f 5,.f 199,.f 7,.f 23,.f 11,.f 5,.v [],.f 13,.f 79,
   .f 7,.f 5,.f 1693,.f 53,.f 1493,.p 9285,.f 5,.f 7,.f 173,.f 179,.p 18585,.f 5]
private theorem g6125 : excludedRange 6125 72 :=
  checkedRange 6125 72 d6125 (by decide) (by decide +kernel)
private def d6197 : List HundredTable.Evidence :=
  [.f 37,.f 41,.f 7,.f 17,.f 5,.f 11,.f 907,.p 4653,.f 31,.f 5,.f 233,.f 929,
   .f 13,.s [] 7,.f 5,.f 1871,.f 7,.v [19089409],.p 18645,.f 5,.f 17,.f 43,.f 281,.f 7,
   .f 5,.f 13,.p 18669,.f 11,.f 23,.f 5,.f 7,.f 29,.f 347,.f 229,.f 5,.v [],
   .f 47,.f 7,.f 11,.f 5,.f 1123,.f 5077,.f 41,.f 19,.f 5,.f 773,.f 257,.r [11],
   .v [139],.f 5,.f 5179,.f 7,.v [19196929],.f 139,.f 5,.v [],.p 18759,.f 211,.f 7,.f 5,
   .f 11,.f 557,.f 19,.f 3607,.f 5,.f 7,.f 79,.f 821,.f 157,.f 5,.f 31,.f 11]
private theorem g6197 : excludedRange 6197 72 :=
  checkedRange 6197 72 d6197 (by decide) (by decide +kernel)
private def d6269 : List HundredTable.Evidence :=
  [.f 7,.f 937,.f 5,.v [],.f 223,.f 13,.f 149,.f 5,.f 1721,.f 19,.f 11,.f 41,
   .f 5,.p 9423,.f 7,.f 73,.f 17,.f 5,.f 13,.f 67,.f 89,.f 7,.f 5,.f 109,
   .f 113,.f 23,.p 18885,.f 5,.f 7,.f 31,.p 18897,.f 13,.f 5,.f 17,.r [624607,131],.f 7,
   .f 127,.f 5,.v [],.f 37,.p 18927,.f 2801,.f 5,.f 11,.f 13,.r [1301],.f 29,.f 5,
   .f 23,.f 7,.f 17,.f 673,.f 5,.p 9483,.f 11,.f 367,.f 7,.f 5,.f 47,.f 727,
   .f 31,.f 1109,.f 5,.f 7,.f 283,.f 11,.f 19,.f 5,.f 1657,.r [19470337,572657],.f 7,.f 23]
private theorem g6269 : excludedRange 6269 72 :=
  checkedRange 6269 72 d6269 (by decide) (by decide +kernel)
private def d6341 : List HundredTable.Evidence :=
  [.f 5,.f 79,.p 19029,.f 29,.f 11,.f 5,.f 43,.f 691,.f 83,.p 9525,.f 5,.f 13,
   .f 7,.f 19,.f 67,.f 5,.f 73,.f 1733,.v [19534849],.f 7,.f 5,.f 41,.f 23,.p 4773,
   .f 13,.f 5,.f 7,.f 1223,.f 101,.f 17,.f 5,.v [],.f 19,.f 7,.f 683,.f 5,
   .p 19131,.f 11,.p 19137,.f 2657,.f 5,.f 37,.r [19608577,11],.v [139],.f 1571,.f 5,.f 17,.f 7,
   .f 11,.f 43,.f 5,.f 19,.p 19179,.f 59,.f 7,.f 5,.p 19191,.f 2017,.f 977,.f 11,
   .f 5,.f 7,.f 41,.f 13,.r [19676161,11],.f 5,.f 457,.s [3361] 41,.f 7,.f 661,.f 5,.v []]
private theorem g6341 : excludedRange 6341 72 :=
  checkedRange 6341 72 d6341 (by decide) (by decide +kernel)
private def d6413 : List HundredTable.Evidence :=
  [.r [137],.f 3673,.f 4447,.f 5,.f 13,.f 71,.f 37,.r [11],.f 5,.f 11,.f 7,.f 149,
   .p 19275,.f 5,.p 19281,.s [241] 11,.f 479,.f 7,.f 5,.f 23,.f 11,.v [2823607,352951,44119],.f 2377,.f 5,
   .f 7,.f 17,.f 107,.f 233,.f 5,.f 587,.f 13,.f 7,.r [19799041,521],.f 5,.f 3023,.r [2829751,20807],
   .f 19,.r [47],.f 5,.f 5113,.f 31,.f 953,.f 11,.f 5,.v [],.f 7,.f 229,.f 29,
   .f 5,.f 4583,.r [383],.r [11],.f 7,.f 5,.f 89,.f 19,.f 13,.f 101,.f 5,.f 7,
   .p 19419,.r [467],.r [11],.f 5,.f 11,.f 23,.f 7,.f 3919,.f 5,.f 13,.p 19449,.f 31]
private theorem g6413 : excludedRange 6413 72 :=
  checkedRange 6413 72 d6413 (by decide) (by decide +kernel)
private def d6485 : List HundredTable.Evidence :=
  [.f 41,.f 5,.f 19,.f 11,.f 17,.p 9735,.f 5,.f 1093,.f 7,.r [239],.f 13,.f 5,
   .f 359,.f 181,.f 11,.f 7,.f 5,.p 9753,.f 73,.s [] 7,.p 19515,.f 5,.f 7,.f 13,
   .f 809,.f 11,.f 5,.f 59,.p 19539,.f 7,.f 31,.f 5,.f 1487,.f 29,.f 43,.r [449],
   .f 5,.p 9783,.f 17,.f 23,.f 19,.f 5,.p 19581,.f 7,.f 787,.f 37,.f 5,.f 11,
   .f 379,.f 13,.f 7,.f 5,.f 1063,.f 151,.f 173,.f 17,.f 5,.f 7,.f 11,.f 19,
   .f 61,.f 5,.f 13,.v [37,19],.f 7,.r [137],.f 5,.f 179,.f 5741,.f 11,.r [1548997,11],.f 5]
private theorem g6485 : excludedRange 6485 72 :=
  checkedRange 6485 72 d6485 (by decide) (by decide +kernel)
private def d6557 : List HundredTable.Evidence :=
  [.f 17,.s [20146177,774853] 37,.f 53,.f 13,.f 5,.f 43,.f 7,.v [157,79],.f 11,.f 5,.f 37,.r [3187,797],
   .p 19707,.f 7,.f 5,.f 103,.f 13,.f 17,.f 199,.f 5,.f 7,.f 5449,.f 79,.s [20213761,10106881,5053441,2526721] 11,
   .f 5,.f 19,.p 19749,.f 7,.p 19755,.f 5,.f 11,.f 241,.p 19767,.v [19],.f 5,.f 919,
   .f 23,.d [1558213] [13] 7,.f 163,.f 5,.v [],.f 7,.f 13,.f 419,.f 5,.v [],.f 3119,.f 37,
   .f 7,.f 5,.v [],.f 17,.f 11,.f 2791,.f 5,.f 7,.d [9781] [] 67,.p 9921,.f 2917,.f 5,
   .v [],.f 167,.f 7,.f 11,.f 5,.v [],.f 67,.f 599,.f 13,.f 5,.f 433,.f 353]
private theorem g6557 : excludedRange 6557 72 :=
  checkedRange 6557 72 d6557 (by decide) (by decide +kernel)
private def d6629 : List HundredTable.Evidence :=
  [.p 19887,.f 59,.f 5,.f 113,.f 7,.f 29,.p 19905,.f 5,.v [],.f 13,.f 19,.f 7,
   .f 5,.f 11,.f 97,.r [94057,131],.f 89,.f 5,.f 7,.f 43,.f 41,.r [20428801,10214401,11],.f 5,.v [],
   .f 11,.f 7,.f 3613,.f 5,.p 19971,.f 19,.f 17,.f 1607,.f 5,.f 23,.f 29,.f 11,
   .f 53,.f 5,.f 61,.f 7,.f 4111,.f 31,.f 5,.f 101,.f 233,.f 293,.f 7,.f 5,
   .f 13,.f 37,.f 181,.v [79],.f 5,.f 7,.p 20049,.r [11],.f 23,.f 5,.f 967,.f 229,
   .f 7,.f 13,.f 5,.f 29,.f 17,.v [20563969],.r [11],.f 5,.f 11,.f 1297,.p 20097,.f 137]
private theorem g6629 : excludedRange 6629 72 :=
  checkedRange 6629 72 d6629 (by decide) (by decide +kernel)
private def d6701 : List HundredTable.Evidence :=
  [.f 5,.f 71,.f 7,.f 227,.p 20115,.f 5,.f 3299,.f 11,.v [20610049],.f 7,.f 5,.f 173,
   .f 743,.f 1171,.f 19,.f 5,.f 7,.f 53,.f 11,.f 277,.f 5,.f 73,.f 2707,.f 7,
   .f 1877,.f 5,.f 17,.f 61,.f 13,.f 11,.f 5,.f 31,.r [239],.f 19,.f 1327,.f 5,
   .f 79,.f 7,.r [11],.f 97,.f 5,.f 13,.f 313,.f 17,.f 7,.f 5,.v [],.f 59,
   .f 193,.f 29,.f 5,.f 7,.f 19,.f 23,.f 13,.f 5,.f 67,.f 163,.f 7,.f 107,
   .f 5,.f 1549,.f 11,.f 83,.f 5309,.f 5,.v [],.f 13,.r [23],.f 397,.f 5,.f 19]
private theorem g6701 : excludedRange 6701 72 :=
  checkedRange 6701 72 d6701 (by decide) (by decide +kernel)
private def d6773 : List HundredTable.Evidence :=
  [.f 7,.f 11,.f 5023,.f 5,.f 23,.f 17,.f 29,.f 7,.f 5,.f 5701,.p 20349,.r [1013],
   .f 11,.f 5,.f 7,.r [659],.f 37,.r [1226993],.f 5,.v [],.r [89],.f 7,.f 17,.f 5,
   .f 47,.s [] 7,.p 20397,.f 23,.f 5,.f 131,.f 4219,.v [20901889],.f 439,.f 5,.f 11,.f 7,
   .p 20427,.f 19,.f 5,.f 17,.f 41,.f 3089,.f 7,.f 5,.p 20451,.f 11,.r [2992567,12899],.f 13,
   .f 5,.f 7,.f 23,.f 53,.f 31,.f 5,.f 571,.v [1613509],.f 7,.f 3163,.f 5,.f 239,
   .f 13,.r [4127],.r [1327,83],.f 5,.f 29,.f 3251,.r [179],.f 11,.f 5,.f 271,.f 7,.f 47]
private theorem g6773 : excludedRange 6773 72 :=
  checkedRange 6773 72 d6773 (by decide) (by decide +kernel)
private def d6845 : List HundredTable.Evidence :=
  [.r [21027841,11],.f 5,.f 83,.f 19,.r [11],.f 7,.f 5,.f 449,.p 20559,.f 41,.f 1097,.f 5,
   .f 7,.f 113,.f 13,.f 181,.f 5,.f 11,.f 17,.f 7,.f 1787,.f 5,.f 19,.f 73,
   .f 23,.f 191,.f 5,.f 13,.f 11,.f 101,.f 2339,.f 5,.f 53,.f 7,.f 197,.f 17,
   .f 5,.v [],.s [21144577] 7,.f 11,.f 7,.f 5,.f 31,.r [59],.p 20667,.r [167],.f 5,.f 7,
   .f 157,.p 10341,.f 11,.f 5,.f 17,.f 13,.f 7,.f 37,.f 5,.p 10353,.s [4801] 7,.r [11],
   .f 19,.f 5,.v [],.f 479,.s [] 271,.f 179,.f 5,.f 89,.f 7,.f 17,.f 23,.f 5]
private theorem g6845 : excludedRange 6845 72 :=
  checkedRange 6845 72 d6845 (by decide) (by decide +kernel)
private def d6917 : List HundredTable.Evidence :=
  [.f 11,.f 31,.f 2383,.f 7,.f 5,.f 631,.f 347,.f 13,.f 59,.f 5,.f 7,.f 11,
   .p 20787,.f 53,.f 5,.v [],.f 131,.f 7,.r [21304321,137],.f 5,.f 13,.f 23,.f 11,.f 127,
   .f 5,.f 193,.f 19,.p 651,.f 139,.f 5,.f 1031,.f 7,.f 31,.f 11,.f 5,.f 167,
   .f 29,.f 2221,.f 7,.f 5,.f 3463,.f 67,.p 20877,.r [1257713],.f 5,.f 7,.f 13,.v [229],
   .f 17,.f 5,.f 293,.r [3119],.f 7,.f 499,.f 5,.f 11,.f 199,.f 37,.f 101,.f 5,
   .f 41,.p 10467,.v [21439489],.f 31,.f 5,.f 17,.f 7,.f 23,.f 47,.f 5,.p 20961,.f 647]
private theorem g6917 : excludedRange 6917 72 :=
  checkedRange 6917 72 d6917 (by decide) (by decide +kernel)
private def d6989 : List HundredTable.Evidence :=
  [.f 13,.f 7,.f 5,.f 43,.f 673,.f 11,.p 20985,.f 5,.f 7,.r [2371,593],.f 17,.f 19,
   .f 5,.f 13,.r [11],.f 7,.f 11,.f 5,.f 23,.f 733,.f 523,.p 10515,.f 5,.v [],
   .f 83,.f 73,.f 13,.f 5,.p 21051,.f 7,.f 19,.f 149,.f 5,.v [],.f 349,.v [21577729],
   .f 7,.f 5,.f 11,.f 13,.f 587,.f 23,.f 5,.f 7,.f 17,.p 10551,.f 43,.f 5,
   .v [],.f 11,.f 7,.f 29,.f 5,.f 31,.f 59,.r [701],.f 463,.f 5,.p 21141,.f 37,
   .f 11,.f 17,.f 5,.v [],.f 7,.f 13,.f 109,.f 5,.f 19,.f 173,.f 41,.f 7]
private theorem g6989 : excludedRange 6989 72 :=
  checkedRange 6989 72 d6989 (by decide) (by decide +kernel)
private def d7061 : List HundredTable.Evidence :=
  [.f 5,.f 281,.p 21189,.f 131,.f 263,.f 5,.f 7,.r [23],.f 29,.f 241,.f 5,.f 3389,
   .f 31,.f 7,.f 401,.f 5,.f 3181,.f 43,.f 47,.f 13,.f 5,.f 11,.v [21758977,10879489],.f 17,
   .f 37,.f 5,.f 73,.f 7,.f 53,.f 89,.f 5,.f 67,.f 11,.f 61,.f 7,.f 5,
   .f 2179,.f 29,.f 23,.f 41,.f 5,.f 7,.f 3557,.f 11,.p 21315,.f 5,.p 21321,.f 311,
   .f 7,.f 907,.f 5,.f 3041,.f 271,.f 19,.f 11,.f 5,.v [],.f 17,.f 13,.r [107747],
   .f 5,.f 23,.f 7,.r [11],.f 421,.f 5,.f 29,.f 71,.r [53],.f 7,.f 5,.f 13]
private theorem g7061 : excludedRange 7061 72 :=
  checkedRange 7061 72 d7061 (by decide) (by decide +kernel)
private def d7133 : List HundredTable.Evidence :=
  [.f 19,.v [109],.f 17,.f 5,.f 7,.f 1193,.f 233,.v [37,19],.f 5,.f 53,.f 617,.f 7,
   .f 13,.f 5,.f 3083,.f 11,.f 5851,.r [21964801,354271,11071,173],.f 5,.f 17,.f 1699,.f 5801,.f 61,.f 5,
   .p 21471,.f 7,.f 11,.f 73,.f 5,.p 10743,.f 2153,.f 43,.f 7,.f 5,.f 397,.f 23,
   .f 17,.f 11,.f 5,.f 7,.f 47,.f 1627,.s [97] 7,.f 5,.f 101,.f 4273,.f 7,.f 487,
   .f 5,.f 41,.s [] 23,.f 13,.f 29,.f 5,.v [],.f 107,.f 4481,.f 19,.f 5,.f 11,
   .f 7,.f 127,.f 53,.f 5,.f 13,.f 641,.f 71,.f 7,.f 5,.v [],.f 11,.f 5101]
private theorem g7133 : excludedRange 7133 72 :=
  checkedRange 7133 72 d7133 (by decide) (by decide +kernel)
private def d7205 : List HundredTable.Evidence :=
  [.f 503,.f 5,.f 7,.r [22142977,11],.f 19,.f 13,.f 5,.f 521,.p 21639,.f 7,.f 359,.f 5,
   .f 3877,.f 541,.p 21657,.f 17,.f 5,.f 181,.f 13,.r [167],.f 11,.f 5,.p 21681,.f 7,
   .r [23],.p 10845,.f 5,.v [],.f 37,.r [11],.f 7,.f 5,.f 17,.f 269,.p 21717,.f 2437,
   .f 5,.f 7,.f 29,.f 439,.r [11],.f 5,.f 11,.f 53,.f 7,.f 43,.f 5,.f 191,
   .f 383,.f 17,.v [19],.f 5,.v [],.f 11,.f 31,.f 23,.f 5,.f 13,.f 7,.f 41,
   .p 21795,.f 5,.f 47,.f 89,.f 11,.f 7,.f 5,.f 29,.f 109,.f 277,.f 13,.f 5]
private theorem g7205 : excludedRange 7205 72 :=
  checkedRange 7205 72 d7205 (by decide) (by decide +kernel)
private def d7277 : List HundredTable.Evidence :=
  [.f 7,.f 101,.f 59,.f 11,.f 5,.v [],.f 23,.f 7,.f 19,.f 5,.f 2879,.f 13,
   .f 1069,.f 31,.f 5,.v [],.f 43,.f 5323,.f 107,.f 5,.f 2423,.f 7,.v [22422529],.r [11],
   .f 5,.f 11,.f 569,.f 19,.f 7,.f 5,.f 37,.v [22450177,11225089],.f 211,.f 113,.f 5,.f 7,
   .f 11,.f 13,.v [4339],.f 5,.f 857,.f 149,.f 7,.f 2089,.f 5,.f 17,.f 19,.f 11,
   .f 607,.f 5,.f 13,.f 193,.f 23,.f 29,.f 5,.f 3923,.f 7,.f 353,.f 11,.f 5,
   .p 22011,.f 59,.f 17,.f 7,.f 5,.f 19,.f 281,.f 37,.f 83,.f 5,.f 7,.f 659]
private theorem g7277 : excludedRange 7277 72 :=
  checkedRange 7277 72 d7277 (by decide) (by decide +kernel)
private def d7349 : List HundredTable.Evidence :=
  [.v [157,79],.f 1049,.f 5,.f 23,.f 13,.f 7,.f 1723,.f 5,.f 11,.p 11037,.f 29,.f 67,
   .f 5,.f 139,.p 22089,.f 157,.p 22095,.f 5,.f 4759,.f 7,.f 79,.f 1289,.f 5,.f 233,
   .f 17,.f 2003,.f 7,.f 5,.v [],.r [22665217,1229],.f 11,.f 19,.f 5,.f 7,.f 31,.f 271,
   .f 137,.f 5,.f 41,.f 29,.f 7,.f 11,.f 5,.f 13,.f 2239,.r [41],.p 22185,.f 5,
   .f 59,.f 23,.f 19,.f 1039,.f 5,.f 107,.f 7,.f 173,.f 13,.f 5,.f 17,.f 47,
   .v [22760449],.f 7,.f 5,.f 11,.p 22239,.f 31,.v [349],.f 5,.f 7,.f 13,.f 97,.r [22794241,23]]
private theorem g7349 : excludedRange 7349 72 :=
  checkedRange 7349 72 d7349 (by decide) (by decide +kernel)
private def d7421 : List HundredTable.Evidence :=
  [.f 5,.f 43,.f 11,.f 7,.f 367,.f 5,.f 67,.f 41,.r [2267],.p 11145,.f 5,.v [],
   .p 22299,.f 11,.s [] 7,.f 5,.f 19,.f 7,.f 1109,.f 467,.f 5,.v [],.f 191,.f 13,
   .f 7,.f 5,.f 179,.f 79,.d [3269047,408631] [] 7,.p 11175,.f 5,.f 7,.f 167,.r [11],.f 37,.f 5,
   .f 13,.f 17,.f 7,.f 53,.f 5,.v [],.r [3275191,113],.f 3583,.f 43,.f 5,.f 11,.f 1361,
   .f 41,.f 13,.f 5,.v [],.f 7,.p 11211,.f 17,.f 5,.f 317,.f 11,.f 593,.f 7,
   .f 5,.p 11223,.f 13,.p 5613,.r [163,41],.f 5,.f 7,.f 3847,.f 11,.f 23,.f 5,.f 17]
private theorem g7421 : excludedRange 7421 72 :=
  checkedRange 7421 72 d7421 (by decide) (by decide +kernel)
private def d7493 : List HundredTable.Evidence :=
  [.f 433,.f 7,.p 22485,.f 5,.p 22491,.f 1231,.f 103,.f 11,.f 5,.f 47,.p 22509,.f 29,
   .p 22515,.f 5,.f 31,.f 7,.f 13,.f 41,.f 5,.f 2269,.f 19,.f 2887,.f 7,.f 5,
   .p 22551,.r [2099],.v [3019],.f 211,.f 5,.f 7,.v [23110657,11555329],.r [863],.f 73,.f 5,.f 79,.f 257,
   .f 7,.r [14011,113],.f 5,.f 19,.f 11,.p 11301,.f 13,.f 5,.p 22611,.f 31,.p 22617,.p 5655,
   .f 5,.f 877,.f 7,.f 11,.r [2341,1171,293],.f 5,.v [],.f 13,.f 47,.f 7,.f 5,.f 241,
   .f 251,.f 71,.f 11,.f 5,.f 7,.f 1451,.f 23,.f 17,.f 5,.f 29,.p 22689,.f 7]
private theorem g7493 : excludedRange 7493 72 :=
  checkedRange 7493 72 d7493 (by decide) (by decide +kernel)
private def d7565 : List HundredTable.Evidence :=
  [.d [23239681,11619841,103] [23239681,11619841] 13,.f 5,.p 22701,.v [3321271,415159],.f 31,.f 19,.f 5,.v [],.f 163,.f 13,.f 127,.f 5,
   .f 11,.f 7,.v [1879],.f 2347,.f 5,.f 23,.v [23294977,37,19],.f 181,.f 7,.f 5,.f 13,.f 11,
   .f 19,.r [23316481,569],.f 5,.f 7,.f 677,.f 17,.f 151,.f 5,.p 22791,.f 73,.f 7,.f 13,
   .f 5,.f 103,.f 37,.f 229,.f 23,.f 5,.p 22821,.f 19,.r [359],.f 11,.f 5,.f 227,
   .f 7,.r [113],.p 22845,.f 5,.f 347,.r [349291,87323],.f 53,.f 7,.f 5,.f 2351,.f 1051,.f 89,
   .f 71,.f 5,.f 7,.f 17,.f 4969,.f 2671,.f 5,.f 11,.f 41,.f 7,.f 647,.f 5]
private theorem g7565 : excludedRange 7565 72 :=
  checkedRange 7565 72 d7565 (by decide) (by decide +kernel)
private def d7637 : List HundredTable.Evidence :=
  [.f 43,.d [1201,601] [] 7,.f 13,.f 37,.f 5,.v [],.f 11,.v [23482369],.f 17,.f 5,.v [],.f 7,
   .f 29,.s [23500801] 13,.f 5,.f 13,.p 22959,.f 11,.f 7,.f 5,.f 5813,.f 4733,.f 137,.s [97] 7,
   .f 5,.f 7,.r [11],.r [1973],.f 11,.f 5,.f 197,.v [23556097,11778049],.f 7,.f 379,.f 5,.f 53,
   .p 23019,.f 23,.r [1091],.f 5,.f 37,.f 13,.f 17,.f 43,.f 5,.f 101,.f 7,.f 19,
   .f 79,.f 5,.f 11,.f 811,.r [23],.f 7,.f 5,.f 59,.f 31,.f 4679,.f 67,.f 5,
   .f 7,.f 11,.r [1819333,11],.r [815669],.f 5,.f 127,.f 19,.f 7,.f 103,.f 5,.f 29,.f 503]
private theorem g7637 : excludedRange 7637 72 :=
  checkedRange 7637 72 d7637 (by decide) (by decide +kernel)
private def d7709 : List HundredTable.Evidence :=
  [.f 11,.f 97,.f 5,.v [],.f 17,.f 37,.f 41,.f 5,.f 13,.f 7,.f 131,.f 11,
   .f 5,.f 19,.f 43,.f 31,.f 7,.f 5,.p 23181,.f 701,.f 4523,.f 13,.f 5,.f 7,
   .f 521,.f 1697,.f 1931,.f 5,.f 47,.v [1828549],.f 7,.f 1997,.f 5,.f 11,.f 13,.f 73,
   .p 23235,.f 5,.f 17,.f 283,.f 5647,.f 173,.f 5,.v [],.f 7,.r [233],.f 31,.f 5,
   .v [],.p 11637,.f 541,.f 7,.f 5,.f 67,.f 3203,.f 11,.f 29,.f 5,.f 7,.f 823,
   .f 13,.r [23869441,113],.f 5,.f 1709,.r [11],.f 7,.f 11,.f 5,.f 839,.f 53,.f 19,.r [27067,101]]
private theorem g7709 : excludedRange 7709 72 :=
  checkedRange 7709 72 d7709 (by decide) (by decide +kernel)
private def d7781 : List HundredTable.Evidence :=
  [.f 5,.f 13,.f 101,.f 47,.f 257,.f 5,.f 167,.f 7,.f 23,.f 2903,.f 5,.f 367,
   .f 241,.f 29,.f 7,.f 5,.f 11,.f 17,.p 23397,.r [23961601,83],.f 5,.f 7,.p 23409,.f 251,
   .f 179,.f 5,.f 97,.f 11,.f 7,.f 59,.f 5,.f 23,.r [47],.v [24004609],.f 17,.f 5,
   .f 19,.f 109,.f 11,.f 1523,.f 5,.f 599,.f 7,.v [24035329],.f 37,.f 5,.p 23481,.f 277,
   .f 67,.f 7,.f 5,.f 17,.f 229,.f 13,.f 23,.f 5,.f 7,.f 41,.f 227,.r [113],
   .f 5,.v [],.f 79,.f 7,.p 23535,.f 5,.f 13,.f 31,.f 17,.f 131,.f 5,.f 11]
private theorem g7781 : excludedRange 7781 72 :=
  checkedRange 7781 72 d7781 (by decide) (by decide +kernel)
private def d7853 : List HundredTable.Evidence :=
  [.p 23559,.f 263,.f 19,.f 5,.f 419,.f 7,.f 337,.f 13,.f 5,.f 37,.f 11,.f 197,
   .f 7,.f 5,.v [],.f 2393,.f 59,.s [24176641,1726903,215863] 11,.f 5,.f 7,.f 13,.f 11,.f 113,.f 5,
   .f 401,.f 47,.f 7,.f 1693,.f 5,.p 11823,.f 17,.f 53,.f 11,.f 5,.f 61,.r [173],
   .f 2381,.f 73,.f 5,.v [],.f 7,.f 2333,.f 43,.f 5,.f 151,.f 2549,.f 13,.f 7,
   .f 5,.v [],.p 23709,.f 23,.f 281,.f 5,.f 7,.f 5197,.f 71,.f 29,.f 5,.f 13,
   .v [139],.f 7,.p 23745,.f 5,.f 17,.f 11,.p 23757,.f 41,.f 5,.f 79,.f 173,.r [53]]
private theorem g7853 : excludedRange 7853 72 :=
  checkedRange 7853 72 d7853 (by decide) (by decide +kernel)
private def d7925 : List HundredTable.Evidence :=
  [.f 13,.f 5,.f 23,.f 7,.f 11,.r [24360961,43,11],.f 5,.f 607,.f 137,.f 17,.f 7,.f 5,
   .f 53,.f 13,.f 29,.f 11,.f 5,.f 7,.p 23829,.f 2753,.p 23835,.f 5,.v [],.f 61,
   .f 7,.f 19,.f 5,.f 1097,.r [113],.f 167,.p 23865,.f 5,.f 2099,.f 6067,.p 23877,.r [11],
   .f 5,.f 11,.f 7,.f 13,.r [23],.f 5,.f 421,.f 17,.f 19,.f 7,.f 5,.f 31,
   .f 11,.s [] 7,.f 2591,.f 5,.f 7,.f 1031,.v [24511489],.f 71,.f 5,.f 2593,.f 1471,.f 7,
   .f 17,.f 5,.f 59,.f 19,.v [24542209],.f 13,.f 5,.f 157,.f 2531,.f 1657,.f 11,.f 5]
private theorem g7925 : excludedRange 7925 72 :=
  checkedRange 7925 72 d7925 (by decide) (by decide +kernel)
private def d7997 : List HundredTable.Evidence :=
  [.f 29,.f 7,.f 2969,.r [24576001,11],.f 5,.f 17,.f 13,.f 1487,.f 7,.f 5,.f 19,.r [71],
   .f 61,.f 37,.f 5,.f 7,.f 2417,.f 103,.f 1213,.f 5,.f 11,.r [5519],.f 7,.r [269],
   .f 5,.v [],.s [] 7,.f 43,.p 24075,.f 5,.f 239,.f 11,.f 13,.f 67,.f 5,.f 853,
   .f 7,.f 31,.p 24105,.f 5,.v [],.s [194431] 7,.f 11,.f 7,.f 5,.f 13,.f 41,.f 107,
   .f 19,.f 5,.f 7,.f 151,.f 379,.f 11,.f 5,.v [],.f 17,.f 7,.f 13,.f 5,
   .f 139,.d [433] [] 7,.p 24177,.r [557],.f 5,.f 163,.f 149,.f 19,.f 23,.f 5,.f 43,.f 7]
private theorem g7997 : excludedRange 7997 72 :=
  checkedRange 7997 72 d7997 (by decide) (by decide +kernel)
private def d8069 : List HundredTable.Evidence :=
  [.f 89,.f 17,.f 5,.f 11,.d [24800257,181] [24800257] 7,.r [293],.f 7,.f 5,.f 863,.f 3371,.p 24237,.f 79,
   .f 5,.f 7,.f 11,.f 29,.p 24255,.f 5,.f 17,.f 23,.f 7,.f 6421,.f 5,.f 83,
   .p 24279,.f 11,.r [47],.f 5,.f 67,.f 97,.r [1463537],.f 193,.f 5,.f 19,.f 7,.f 17,
   .f 11,.f 5,.f 13,.f 5333,.f 73,.f 7,.f 5,.f 131,.f 29,.r [11],.f 6053,.f 5,
   .f 7,.f 1019,.p 24357,.f 13,.f 5,.f 71,.r [1277],.f 7,.f 41,.f 5,.f 11,.d [13] [] 7,
   .p 24387,.r [24975361,1877],.f 5,.v [],.f 13,.f 23,.p 24405,.f 5,.p 24411,.f 7,.f 293,.f 19]
private theorem g8069 : excludedRange 8069 72 :=
  checkedRange 8069 72 d8069 (by decide) (by decide +kernel)
private def d8141 : List HundredTable.Evidence :=
  [.f 5,.f 29,.p 24429,.f 937,.f 7,.f 5,.p 24441,.s [] 19,.f 11,.r [71],.f 5,.f 7,
   .f 43,.f 487,.f 17,.f 5,.f 23,.f 31,.f 7,.f 11,.f 5,.f 4051,.f 179,.f 59,
   .f 2543,.f 5,.f 199,.f 971,.r [11],.f 331,.f 5,.f 13,.f 7,.f 857,.f 83,.f 5,
   .f 1399,.f 19,.r [113],.f 7,.f 5,.f 11,.f 2861,.f 631,.f 13,.f 5,.f 7,.s [] 587,
   .f 17,.f 859,.f 5,.f 61,.f 11,.f 7,.f 37,.f 5,.f 19,.f 13,.f 151,.f 29,
   .f 5,.f 53,.f 23,.f 11,.f 4073,.f 5,.f 41,.f 7,.f 3061,.f 127,.f 5,.f 149]
private theorem g8141 : excludedRange 8141 72 :=
  checkedRange 8141 72 d8141 (by decide) (by decide +kernel)
private def d8213 : List HundredTable.Evidence :=
  [.f 5501,.f 113,.f 7,.f 5,.v [],.r [23],.s [] 7,.f 31,.f 5,.f 7,.f 17,.f 13,
   .f 163,.f 5,.v [],.r [25276417,41],.f 7,.p 12345,.f 5,.f 37,.p 24699,.p 12351,.f 19,.f 5,
   .f 11,.f 79,.f 43,.f 17,.f 5,.f 3373,.f 7,.v [151,19],.p 24735,.f 5,.f 89,.f 11,
   .f 23,.f 7,.f 5,.f 6679,.f 61,.f 19,.f 53,.f 5,.f 7,.f 29,.f 11,.f 1279,
   .f 5,.f 6947,.f 13,.f 7,.p 24795,.f 5,.f 1607,.s [] 7,.f 37,.f 11,.f 5,.f 23,
   .f 19,.f 17,.f 241,.f 5,.f 6701,.f 7,.r [11],.f 223,.f 5,.f 31,.p 24849,.r [1957573,167]]
private theorem g8213 : excludedRange 8213 72 :=
  checkedRange 8213 72 d8213 (by decide) (by decide +kernel)
private def d8285 : List HundredTable.Evidence :=
  [.f 7,.f 5,.f 29,.f 101,.f 13,.r [11],.f 5,.f 7,.f 193,.p 12441,.f 23,.f 5,
   .v [],.f 67,.f 7,.f 541,.f 5,.f 13,.f 11,.f 233,.f 883,.f 5,.f 2039,.f 17,
   .f 3271,.d [13] [] 7,.f 5,.v [],.f 7,.f 11,.f 13,.f 5,.f 79,.f 23,.v [19],.f 7,
   .f 5,.v [],.f 103,.v [37,19],.f 11,.f 5,.f 7,.f 13,.p 24987,.f 19,.f 5,.v [],
   .f 443,.f 7,.f 71,.f 5,.f 127,.p 12507,.f 673,.r [25620481,23],.f 5,.f 17,.f 37,.f 31,
   .f 29,.f 5,.f 11,.f 7,.f 19,.f 151,.f 5,.f 311,.f 977,.f 13,.f 7,.f 5]
private theorem g8285 : excludedRange 8285 72 :=
  checkedRange 8285 72 d8285 (by decide) (by decide +kernel)
private def d8357 : List HundredTable.Evidence :=
  [.v [],.f 11,.f 17,.f 953,.f 5,.f 7,.f 109,.f 23,.f 67,.f 5,.f 13,.f 19,
   .f 7,.f 757,.f 5,.v [],.p 25119,.f 29,.f 31,.f 5,.f 617,.r [11],.p 25137,.f 11,
   .f 5,.f 277,.f 7,.r [107],.s [25758721] 11,.f 5,.f 19,.f 163,.f 97,.f 7,.f 5,.v [],
   .f 13,.v [85669],.f 47,.f 5,.f 7,.f 191,.f 1049,.f 59,.f 5,.f 11,.f 29,.f 7,
   .f 3319,.f 5,.p 25221,.v [3689911,461239],.f 4723,.f 17,.f 5,.f 41,.f 11,.f 53,.f 2017,.f 5,
   .f 37,.f 7,.f 13,.f 3221,.f 5,.f 1559,.p 25269,.f 11,.f 7,.f 5,.f 17,.f 317]
private theorem g8357 : excludedRange 8357 72 :=
  checkedRange 8357 72 d8357 (by decide) (by decide +kernel)
private def d8429 : List HundredTable.Evidence :=
  [.f 701,.f 919,.f 5,.f 7,.f 23,.f 463,.f 11,.f 5,.f 31,.r [1433],.f 7,.f 113,
   .f 5,.f 47,.f 2237,.f 17,.f 13,.f 5,.v [],.f 6277,.r [2447],.r [179],.f 5,.p 6339,
   .f 7,.f 37,.f 167,.f 5,.f 11,.f 13,.f 59,.f 7,.f 5,.v [],.f 19,.f 127,
   .p 25395,.f 5,.f 7,.f 11,.v [139],.p 12705,.f 5,.f 107,.f 1553,.f 7,.f 79,.f 5,
   .f 71,.f 17,.f 11,.f 641,.f 5,.f 19,.f 1123,.f 13,.p 25455,.f 5,.f 1879,.f 7,
   .f 47,.f 11,.f 5,.v [],.r [26090497,1863607,71],.f 41,.f 7,.f 5,.f 13,.f 409,.f 31,.r [6449]]
private theorem g8429 : excludedRange 8429 72 :=
  checkedRange 8429 72 d8429 (by decide) (by decide +kernel)
private def d8501 : List HundredTable.Evidence :=
  [.f 5,.f 7,.f 223,.f 5087,.f 131,.f 5,.f 83,.r [26136577,101],.f 7,.f 13,.f 5,.f 11,
   .f 6101,.f 89,.p 25545,.f 5,.v [],.f 59,.f 29,.f 19,.f 5,.v [],.f 7,.f 4391,
   .f 23,.f 5,.f 1783,.f 37,.f 17,.f 7,.f 5,.p 6399,.f 337,.f 11,.f 41,.f 5,
   .f 7,.v [26228737,13114369],.f 19,.f 43,.f 5,.p 12813,.p 25629,.f 7,.f 11,.f 5,.f 73,.f 23,
   .f 13,.f 1889,.f 5,.p 3207,.f 113,.f 79,.p 25665,.f 5,.f 251,.f 7,.f 3331,.f 4241,
   .f 5,.f 13,.f 17,.r [4229],.f 7,.f 5,.f 11,.f 2609,.d [3760567] [] 7,.r [69833],.f 5,.f 7]
private theorem g8501 : excludedRange 8501 72 :=
  checkedRange 8501 72 d8501 (by decide) (by decide +kernel)
private def d8573 : List HundredTable.Evidence :=
  [.f 53,.f 4861,.f 13,.f 5,.f 19,.f 11,.f 7,.f 17,.f 5,.f 6577,.f 43,.f 1759,
   .v [19],.f 5,.v [],.f 13,.f 11,.f 83,.f 5,.f 31,.f 7,.f 23,.r [26403841,307,11],.f 5,
   .f 17,.f 1427,.f 3943,.f 7,.f 5,.f 37,.f 89,.f 1229,.f 3539,.f 5,.f 7,.f 2579,
   .s [] 11,.r [1187],.f 5,.f 3323,.f 139,.f 7,.f 19,.f 5,.f 23,.f 137,.f 61,.f 73,
   .f 5,.f 11,.f 31,.r [41],.r [3785143,11],.f 5,.f 13,.f 7,.p 25887,.f 47,.f 5,.f 103,
   .f 11,.f 19,.f 7,.f 5,.f 3767,.r [4241],.f 37,.f 13,.f 5,.f 7,.f 263,.f 11]
private theorem g8573 : excludedRange 8573 72 :=
  checkedRange 8573 72 d8573 (by decide) (by decide +kernel)
private def d8645 : List HundredTable.Evidence :=
  [.r [239],.f 5,.v [],.f 17,.f 7,.r [26572801,719],.f 5,.f 151,.f 13,.f 31,.f 11,.f 5,
   .f 7057,.f 41,.f 149,.f 5279,.f 5,.v [],.f 7,.f 29,.f 17,.f 5,.v [],.v [71389],
   .f 43,.f 7,.f 5,.f 19,.f 83,.f 1051,.r [11],.f 5,.f 7,.f 1093,.f 13,.f 61,
   .f 5,.f 17,.f 3049,.f 7,.f 31,.f 5,.p 26061,.f 11,.p 26067,.f 71,.f 5,.f 13,
   .f 29,.p 13041,.f 59,.f 5,.p 26091,.f 7,.f 11,.f 67,.f 5,.p 13053,.r [1103],.f 1033,
   .f 7,.f 5,.f 2789,.r [11],.f 23,.f 11,.f 5,.f 7,.f 37,.f 163,.f 2711,.f 5]
private theorem g8645 : excludedRange 8645 72 :=
  checkedRange 8645 72 d8645 (by decide) (by decide +kernel)
private def d8717 : List HundredTable.Evidence :=
  [.p 26151,.f 13,.f 7,.r [26787841,41],.f 5,.f 29,.f 5413,.f 47,.f 293,.f 5,.f 821,.p 3273,
   .f 19,.s [] 11,.f 5,.f 11,.f 7,.v [79],.f 103,.f 5,.v [],.v [624259],.f 271,.f 7,
   .f 5,.p 13113,.f 11,.f 13,.f 317,.f 5,.f 7,.f 19,.f 229,.f 17,.f 5,.f 139,
   .r [47],.f 7,.f 23,.f 5,.f 13,.f 6163,.v [441109],.r [26910721,2039],.f 5,.v [],.r [11],.f 199,
   .f 11,.f 5,.f 17,.f 7,.v [109],.f 13,.f 5,.f 1613,.p 26319,.p 13161,.f 7,.f 5,
   .f 97,.f 23,.f 113,.f 29,.f 5,.f 7,.f 13,.f 17,.f 53,.f 5,.f 11,.f 173]
private theorem g8717 : excludedRange 8717 72 :=
  checkedRange 8717 72 d8717 (by decide) (by decide +kernel)
private def d8789 : List HundredTable.Evidence :=
  [.f 7,.f 587,.f 5,.f 433,.f 101,.v [19],.d [27018241,221461,110731] [27018241,61] 31,.f 5,.v [],.f 11,.f 109,.r [47],
   .f 5,.f 61,.f 7,.f 5471,.f 19,.f 5,.f 379,.f 149,.f 11,.f 7,.f 5,.f 2377,
   .f 59,.f 1223,.f 631,.f 5,.f 7,.f 17,.v [27091969],.f 11,.f 5,.f 13,.r [27104257,23],.f 7,
   .p 26475,.f 5,.v [],.r [3874231,467],.f 1361,.r [122741],.f 5,.f 71,.p 26499,.f 67,.f 13,.f 5,
   .p 26511,.f 7,.f 73,.f 31,.f 5,.f 11,.f 19,.f 1459,.f 7,.f 5,.f 23,.f 13,
   .f 197,.v [3559],.f 5,.f 7,.f 11,.v [41149]]
private theorem g8789 : excludedRange 8789 66 :=
  checkedRange 8789 66 d8789 (by decide) (by decide +kernel)
private def d8856 : List HundredTable.Evidence :=
  [.f 5,.f 6427,.p 13287,.f 7,.f 6029,.f 5,.f 19,.f 41,.f 11,.f 47,.f 5,.f 29,
   .f 1753,.f 17,.f 23,.f 5,.f 59,.f 7,.f 13,.f 11,.f 5,.f 163,.r [53],.f 179,
   .f 7,.f 5,.v [],.p 26649,.f 43,.f 853,.f 5,.f 7,.r [131],.f 4547,.f 787,.f 5,
   .f 113,.f 23,.f 7,.f 3499,.f 5,.f 11,.f 37,.f 4133,.f 13,.f 5,.f 31,.f 17,
   .f 41,.p 26715,.f 5,.f 409,.f 7,.p 26727,.d [636547] [43] 11,.f 5,.f 47,.f 13,.r [1667],.f 7,
   .f 5,.f 2141,.p 13377,.f 11,.f 17,.f 5,.f 7,.f 3701,.f 61,.f 29,.f 5,.f 43]
private theorem g8856 : excludedRange 8856 72 :=
  checkedRange 8856 72 d8856 (by decide) (by decide +kernel)
private def d8928 : List HundredTable.Evidence :=
  [.r [11],.f 7,.f 11,.f 5,.v [],.f 31,.f 157,.f 37,.f 5,.f 17,.f 19,.f 13,
   .f 863,.f 5,.f 743,.f 7,.f 53,.f 41,.f 5,.f 677,.f 3643,.f 79,.f 7,.f 5,
   .f 11,.p 26859,.f 17,.p 26865,.f 5,.f 7,.r [410731,14669],.f 47,.f 1861,.f 5,.f 23,.f 11,
   .f 7,.f 13,.f 5,.p 26901,.f 67,.v [888799],.f 43,.f 5,.f 37,.f 1663,.f 11,.s [3938743,193,97] 7,
   .f 5,.f 6709,.f 7,.p 26937,.r [797],.f 5,.v [],.f 29,.v [19],.f 7,.f 5,.p 26961,
   .f 17,.p 26967,.f 59,.f 5,.f 7,.f 719,.f 617,.f 19,.f 5,.f 53,.f 241,.f 7]
private theorem g8928 : excludedRange 8928 72 :=
  checkedRange 8928 72 d8928 (by decide) (by decide +kernel)
private def d9000 : List HundredTable.Evidence :=
  [.f 439,.f 5,.v [],.f 233,.f 13,.f 17,.f 5,.f 11,.f 23,.f 37,.f 271,.f 5,
   .f 29,.f 7,.f 19,.v [1579],.f 5,.f 13,.f 11,.p 27057,.f 7,.f 5,.f 17,.r [23],
   .v [38449],.f 1979,.f 5,.f 7,.f 79,.f 11,.f 13,.f 5,.f 181,.f 19,.f 7,.f 67,
   .f 5,.f 2657,.f 1777,.f 17,.f 11,.f 5,.p 13563,.f 13,.f 103,.f 71,.f 5,.p 27141,
   .f 7,.f 59,.f 53,.f 5,.f 19,.f 47,.f 23,.f 7,.f 5,.f 31,.f 73,.f 251,
   .r [11],.f 5,.f 7,.f 509,.f 6659,.f 193,.f 5,.v [],.f 41,.f 7,.f 29,.f 5]
private theorem g9000 : excludedRange 9000 72 :=
  checkedRange 9000 72 d9000 (by decide) (by decide +kernel)
private def d9072 : List HundredTable.Evidence :=
  [.v [],.f 11,.v [27875329],.p 27225,.f 5,.f 23,.f 1723,.p 27237,.f 401,.f 5,.f 13,.f 7,
   .f 11,.r [1641713],.f 5,.v [],.f 31,.v [27921409],.f 7,.f 5,.f 3709,.f 5039,.s [3990967,97] 7,.f 11,
   .f 5,.f 7,.p 13647,.f 29,.f 23,.f 5,.f 67,.f 53,.f 7,.f 151,.f 5,.f 17,
   .f 13,.f 19,.r [27985921,227],.f 5,.f 691,.v [13249],.f 107,.p 27345,.f 5,.f 11,.f 7,.f 31,
   .f 37,.f 5,.v [],.f 23,.f 17,.f 7,.f 5,.f 757,.f 11,.p 27387,.f 701,.f 5,
   .f 7,.f 307,.f 13,.p 27405,.f 5,.f 89,.f 2207,.f 7,.f 491,.f 5,.f 43,.r [53]]
private theorem g9072 : excludedRange 9072 72 :=
  checkedRange 9072 72 d9072 (by decide) (by decide +kernel)
private def d9144 : List HundredTable.Evidence :=
  [.f 5563,.r [257],.f 5,.f 13,.r [11],.f 457,.f 11,.f 5,.f 397,.f 7,.v [28121089],.v [19],
   .f 5,.f 29,.f 17,.r [11],.f 7,.f 5,.f 191,.f 283,.f 6047,.f 97,.f 5,.f 7,
   .f 61,.f 23,.r [11],.f 5,.f 11,.f 13,.f 7,.f 17,.f 5,.p 27531,.f 577,.p 27537,
   .r [28200961,14100481,11],.f 5,.v [],.f 11,.f 3343,.f 19,.f 5,.f 71,.f 7,.r [59],.r [3851],.f 5,
   .f 17,.p 27579,.f 11,.f 7,.f 5,.f 101,.r [41],.f 13,.f 1831,.f 5,.f 7,.f 163,
   .f 19,.f 11,.f 5,.f 229,.f 211,.f 7,.f 5981,.f 5,.f 13,.f 181,.f 2339,.f 23]
private theorem g9144 : excludedRange 9144 72 :=
  checkedRange 9144 72 d9144 (by decide) (by decide +kernel)
private def d9216 : List HundredTable.Evidence :=
  [.f 5,.f 503]
private theorem g9216 : excludedRange 9216 2 :=
  checkedRange 9216 2 d9216 (by decide) (by decide +kernel)
private def d9219 : List HundredTable.Evidence :=
  [.f 443,.d [13] [] 7,.f 5,.f 239,.f 7,.p 3459,.f 13,.f 5,.f 11,.f 43,.f 61,.f 7,
   .f 5,.f 41,.s [] 13,.r [4052407,506551,23],.f 109,.f 5,.f 7,.f 11,.f 241,.r [107],.f 5,.f 19,
   .f 17,.f 7,.p 27735,.f 5,.f 313,.f 157,.f 11,.f 103,.f 5,.f 4211,.p 27759,.f 83,
   .f 149,.f 5,.p 27771,.f 7,.v [2187973,709],.f 11,.f 5,.f 53,.f 1567,.f 13,.f 7,.f 5,
   .p 27801,.f 37,.p 27807,.f 2939,.f 5,.f 7,.f 29,.f 31,.s [673,337] 13,.f 5,.f 13,.f 461,
   .f 7,.f 19,.f 5,.f 11,.v [55807,109],.f 23,.f 59,.f 5,.f 2129,.f 47,.p 27867,.f 13]
private theorem g9219 : excludedRange 9219 72 :=
  checkedRange 9219 72 d9219 (by decide) (by decide +kernel)
private def d9291 : List HundredTable.Evidence :=
  [.f 5,.f 1297,.f 7,.f 17,.p 27885,.f 5,.p 27891,.f 101,.f 19,.f 7,.f 5,.f 29,
   .f 13,.f 11,.f 31,.f 5,.f 7,.f 139,.p 27927,.f 251,.f 5,.v [],.f 953,.f 7,
   .f 11,.f 5,.v [],.f 19,.v [28627969],.f 3001,.f 5,.p 13983,.r [45533],.r [11],.f 659,.f 5,
   .f 257,.f 7,.f 13,.f 23,.f 5,.v [],.r [251],.f 773,.f 7,.f 5,.f 11,.p 14007,
   .r [1531,383],.r [39251],.f 5,.f 7,.f 1523,.f 59,.f 17,.f 5,.p 28041,.f 11,.f 7,.f 73,
   .f 5,.f 347,.f 23,.f 2081,.f 13,.f 5,.f 43,.r [719],.f 11,.f 29,.f 5,.f 17]
private theorem g9291 : excludedRange 9291 72 :=
  checkedRange 9291 72 d9291 (by decide) (by decide +kernel)
private def d9363 : List HundredTable.Evidence :=
  [.f 7,.v [19],.p 28095,.f 5,.f 31,.f 13,.f 359,.f 7,.f 5,.v [],.f 5419,.r [89],
   .f 19,.f 5,.f 7,.f 2897,.f 17,.r [503],.f 5,.f 47,.p 28149,.f 7,.p 28155,.f 5,
   .v [],.r [4119991,101],.f 29,.f 269,.f 5,.f 11,.p 28179,.f 13,.f 223,.f 5,.v [],.f 7,
   .f 23,.f 43,.f 5,.f 5081,.f 11,.f 89,.f 7,.f 5,.f 13,.r [53],.f 2089,.r [28907521,59],
   .f 5,.f 7,.f 17,.f 11,.d [2224837] [13] 7,.f 5,.f 1789,.f 29,.f 7,.f 13,.f 5,.f 23,
   .f 73,.r [197],.f 11,.f 5,.f 1069,.f 227,.f 31,.f 17,.f 5,.f 19,.f 7,.p 14151]
private theorem g9363 : excludedRange 9363 72 :=
  checkedRange 9363 72 d9363 (by decide) (by decide +kernel)
private def d9435 : List HundredTable.Evidence :=
  [.f 107,.f 5,.f 41,.p 14157,.f 439,.f 7,.f 5,.v [],.f 43,.s [] 7,.f 23,.f 5,
   .f 7,.f 1049,.v [499],.r [29030401,233],.f 5,.f 353,.f 37,.f 7,.f 839,.f 5,.f 113,.f 11,
   .f 13,.f 31,.f 5,.f 59,.p 28389,.f 17,.f 499,.f 5,.p 28401,.f 7,.f 11,.f 19,
   .f 5,.f 13,.f 61,.f 53,.f 7,.f 5,.f 4243,.f 41,.r [1613],.f 11,.f 5,.f 7,
   .f 4349,.f 5009,.f 13,.f 5,.v [],.r [29147137,53],.f 7,.f 37,.f 5,.v [],.f 89,.f 331,
   .r [29168641,1151],.f 5,.f 1873,.f 13,.p 28497,.f 101,.f 5,.f 11,.f 7,.f 67,.f 29,.f 5]
private theorem g9435 : excludedRange 9435 72 :=
  checkedRange 9435 72 d9435 (by decide) (by decide +kernel)
private def d9507 : List HundredTable.Evidence :=
  [.v [],.f 19,.p 28527,.f 7,.f 5,.v [],.f 11,.f 23,.f 17,.f 5,.f 7,.r [29239297,11],
   .f 41,.r [29245441,751,47],.f 5,.f 31,.f 47,.f 7,.p 28575,.f 5,.f 19,.f 5519,.f 43,.p 14295,
   .f 5,.f 17,.f 419,.f 29,.f 11,.f 5,.f 13,.f 7,.f 1279,.p 7155,.f 5,.f 71,
   .p 28629,.f 191,.f 7,.f 5,.f 1801,.f 821,.f 17,.f 13,.f 5,.f 7,.f 31,.f 3467,
   .r [11],.f 5,.f 11,.f 151,.f 7,.f 23,.f 5,.f 109,.f 13,.f 37,.f 19,.f 5,
   .p 28701,.f 11,.f 73,.f 47,.f 5,.f 43,.f 7,.v [29411329],.f 181,.f 5,.f 137,.r [443]]
private theorem g9507 : excludedRange 9507 72 :=
  checkedRange 9507 72 d9507 (by decide) (by decide +kernel)
private def d9579 : List HundredTable.Evidence :=
  [.f 11,.f 7,.f 5,.f 89,.f 17,.f 19,.p 28755,.f 5,.f 7,.f 967,.f 13,.f 11,
   .f 5,.f 29,.p 28779,.f 7,.f 61,.f 5,.p 28791,.p 14397,.p 28797,.f 17,.f 5,.f 13,
   .f 19,.f 293,.p 28815,.f 5,.f 127,.f 7,.v [29518849],.r [11],.f 5,.f 11,.f 71,.p 14421,
   .f 7,.f 5,.f 17,.f 223,.f 599,.p 7215,.f 5,.f 7,.f 11,.f 167,.f 2341,.f 5,
   .f 367,.f 13,.f 7,.f 211,.f 5,.f 2239,.f 53,.f 11,.r [29598721,14799361,179],.f 5,.f 197,.f 37,
   .f 59,.f 1949,.f 5,.f 41,.f 7,.f 193,.f 11,.f 5,.v [],.r [113],.f 107,.f 7]
private theorem g9579 : excludedRange 9579 72 :=
  checkedRange 9579 72 d9579 (by decide) (by decide +kernel)
private def d9651 : List HundredTable.Evidence :=
  [.f 5,.f 23,.f 173,.f 13,.f 227,.f 5,.f 7,.f 43,.f 269,.f 19,.f 5,.f 103,
   .p 28989,.f 7,.f 229,.f 5,.f 11,.f 17,.f 83,.p 14505,.f 5,.p 3627,.p 29019,.p 14511,
   .f 23,.f 5,.f 31,.f 7,.f 19,.f 13,.f 5,.f 571,.f 41,.f 71,.f 7,.f 5,
   .v [],.v [2289349],.f 11,.r [23],.f 5,.f 7,.f 13,.v [29779969],.f 263,.f 5,.v [],.f 19,
   .f 7,.f 11,.f 5,.f 17,.p 29109,.v [157,79],.f 67,.f 5,.p 29121,.f 29,.f 151,.r [83],
   .f 5,.f 37,.f 7,.f 137,.f 73,.f 5,.f 19,.v [29853697,2132407,19],.f 13,.f 7,.f 5,.f 11]
private theorem g9651 : excludedRange 9651 72 :=
  checkedRange 9651 72 d9651 (by decide) (by decide +kernel)
private def d9723 : List HundredTable.Evidence :=
  [.f 1601,.f 41,.f 139,.f 5,.f 7,.f 359,.f 283,.r [89],.f 5,.f 13,.f 11,.f 7,
   .f 191,.f 5,.f 29,.f 853,.f 31,.s [] 13,.f 5,.p 14613,.f 4409,.f 11,.f 13,.f 5,
   .f 97,.f 7,.f 37,.p 14625,.f 5,.f 83,.f 17,.f 1543,.f 7,.f 5,.f 59,.f 13,
   .f 199,.f 89,.f 5,.f 7,.v [19],.f 601,.f 41,.f 5,.f 23,.r [30007297,71],.f 7,.f 17,
   .f 5,.f 67,.p 29319,.f 19,.f 467,.f 5,.f 11,.f 61,.p 29337,.f 109,.f 5,.f 479,
   .f 7,.f 13,.r [30059521,131],.f 5,.f 17,.f 11,.p 29367,.f 7,.f 5,.f 53,.f 19,.p 14691]
private theorem g9723 : excludedRange 9723 72 :=
  checkedRange 9723 72 d9723 (by decide) (by decide +kernel)
private def d9795 : List HundredTable.Evidence :=
  [.f 29,.f 5,.f 7,.s [30099457] 19,.f 11]
private theorem g9795 : excludedRange 9795 5 :=
  checkedRange 9795 5 d9795 (by decide) (by decide +kernel)
private def d9801 : List HundredTable.Evidence :=
  [.f 5,.v [],.f 101,.f 7,.f 47,.f 5,.v [],.f 1277,.r [101],.f 11,.f 5,.f 19,
   .f 23,.v [30148609],.f 131,.f 5,.f 521,.f 7,.p 29457,.v [19],.f 5,.f 5903,.f 13,.f 29,
   .f 7,.f 5,.v [],.s [] 23,.f 2111,.f 43,.f 5,.f 7,.f 1229,.f 197,.f 83,.f 5,
   .f 193,.f 17,.f 7,.v [79],.f 5,.v [],.f 11,.f 97,.f 53,.f 5,.f 41,.r [419],
   .f 13,.f 19,.f 5,.f 47,.f 7,.f 11,.f 17,.f 5,.p 29571,.f 2399,.f 23,.f 7,
   .f 5,.f 13,.f 31,.f 139,.f 11,.f 5,.f 7,.f 103,.f 19,.d [223] [13] 7,.f 5,.f 17]
private theorem g9801 : excludedRange 9801 72 :=
  checkedRange 9801 72 d9801 (by decide) (by decide +kernel)
private def d9873 : List HundredTable.Evidence :=
  [.f 43,.f 7,.f 13,.f 5,.p 29631,.f 439,.v [30348289],.f 3881,.f 5,.f 23,.p 29649,.f 757,
   .f 3449,.f 5,.f 11,.f 7,.f 17,.f 751,.f 5,.v [],.f 1811,.f 31,.f 7,.f 5,
   .f 37,.f 11,.f 47,.f 61,.f 5,.f 7,.f 3089,.f 101,.f 23,.f 5,.f 19,.f 859,
   .f 7,.r [101],.f 5,.p 3717,.f 2663,.f 13,.f 991,.f 5,.f 2521,.f 83,.f 3359,.f 11,
   .f 5,.v [],.f 7,.f 929,.f 31,.f 5,.f 13,.f 23,.f 41,.f 7,.f 5,.v [],
   .p 29799,.f 37,.f 233,.f 5,.f 7,.f 89,.f 239,.f 13,.f 5,.f 11,.f 6011,.f 7]
private theorem g9873 : excludedRange 9873 72 :=
  checkedRange 9873 72 d9873 (by decide) (by decide +kernel)
private def d9945 : List HundredTable.Evidence :=
  [.f 19,.f 5,.p 29841,.f 1289,.p 29847,.v [30566401,19],.f 5,.f 419,.f 11,.f 1871,.d [4368823,546103,13] [] 7,.f 5,
   .f 17,.f 7,.f 43,.f 1231,.f 5,.f 241,.f 727,.f 11,.f 7,.f 5,.f 2029,.f 71,
   .f 29,.f 41,.f 5,.f 7,.f 67,.f 17,.f 11,.f 5,.v [],.r [911],.f 7,.r [30658561,11],
   .f 5,.p 14973,.f 19,.f 659,.f 4951,.f 5,.f 31,.f 127,.f 887,.d [4384183] [] 7,.f 5,.f 13,
   .f 7,.f 367,.f 449,.f 5,.f 11,.f 29,.f 173,.f 7,.f 5,.f 19,.f 139,.f 53,
   .f 13,.f 5,.f 7,.f 11,.f 1373,.f 1409,.f 5,.f 283,.f 317,.f 7,.f 2731,.f 5]
private theorem g9945 : excludedRange 9945 72 :=
  checkedRange 9945 72 d9945 (by decide) (by decide +kernel)
private def d10017 : List HundredTable.Evidence :=
  [.v [],.f 13,.f 11,.f 23,.f 5,.f 61,.f 6967,.f 5927,.f 17,.f 5,.f 29,.f 7,
   .v [19],.f 11,.f 5,.v [],.f 157,.f 1579,.f 7,.f 5,.f 1223,.f 97,.f 71,.f 19,
   .f 5,.f 7,.f 23,.f 13,.f 37,.f 5,.p 30141,.v [19],.f 7,.f 997,.f 5,.f 11,
   .d [4411831,223] [] 7,.f 307,.f 79,.f 5,.f 13,.f 2203,.f 17,.r [1487],.f 5,.v [],.f 7,.f 223,
   .p 30195,.f 5,.v [],.f 6287,.f 797,.f 7,.f 5,.f 421,.r [30944257,41],.f 11,.f 3947,.f 5,
   .f 7,.f 19,.f 1583,.f 31,.f 5,.f 37,.f 13,.f 7,.f 11,.f 5,.f 47,.f 43]
private theorem g10017 : excludedRange 10017 72 :=
  checkedRange 10017 72 d10017 (by decide) (by decide +kernel)
private def d10089 : List HundredTable.Evidence :=
  [.f 23,.p 15135,.f 5,.f 5849,.f 17,.f 271,.r [4430263,101],.f 5,.f 19,.f 7,.v [31024129],.r [41],
   .f 5,.f 487,.r [2657],.r [23],.f 7,.f 5,.f 11,.r [57397,11],.f 13,.f 17,.f 5,.f 7,
   .p 30339,.f 29,.f 127,.f 5,.f 191,.f 11,.f 7,.r [2399],.f 5,.f 13,.f 229,.f 761,
   .f 137,.f 5,.f 17,.v [31113217,15556609],.f 11,.s [] 7,.f 5,.f 179,.f 7,.f 41,.f 13,.f 5,
   .p 30411,.f 6323,.p 30417,.f 7,.f 5,.f 31,.f 29,.f 17,.f 7883,.f 5,.f 7,.f 13,
   .f 149,.p 15225,.f 5,.f 431,.f 73,.f 7,.r [31196161,41],.f 5,.f 199,.f 23,.p 30477,.r [11]]
private theorem g10089 : excludedRange 10089 72 :=
  checkedRange 10089 72 d10089 (by decide) (by decide +kernel)
private def d10161 : List HundredTable.Evidence :=
  [.f 5,.f 11,.f 53,.f 349,.p 30495,.f 5,.f 83,.f 7,.v [2403013,109],.f 59,.f 5,.f 29,
   .f 11,.f 13,.f 7,.f 5,.f 103,.f 17,.p 30537,.r [563],.f 5,.f 7,.v [31282177,1609],.f 11,
   .p 30555,.f 5,.f 13,.f 2729,.f 7,.f 157,.f 5,.f 19,.f 37,.f 6079,.f 11,.f 5,
   .f 269,.f 1621,.r [317],.f 13,.f 5,.f 613,.f 7,.f 23,.f 61,.f 5,.f 101,.f 131,
   .f 5867,.f 7,.f 5,.f 17,.f 13,.p 15321,.r [11],.f 5,.f 7,.f 311,.v [19],.r [31395841,152407,19051,11],
   .f 5,.f 2971,.f 193,.f 7,.p 30675,.f 5,.f 23,.f 11,.f 17,.f 19,.f 5,.f 97]
private theorem g10161 : excludedRange 10161 72 :=
  checkedRange 10161 72 d10161 (by decide) (by decide +kernel)
private def d10233 : List HundredTable.Evidence :=
  [.r [31435777,11],.f 7177,.f 31,.f 5,.f 823,.f 7,.f 11,.f 1187,.f 5,.f 127,.p 30729,.v [31469569],
   .f 7,.f 5,.v [],.f 113,.f 19,.f 11,.f 5,.f 7,.f 571,.f 3697,.f 1447,.f 5,
   .f 41,.f 3181,.f 7,.f 43,.f 5,.f 137,.f 17,.r [41],.f 13,.f 5,.f 37,.f 19,
   .f 53,.f 2381,.f 5,.f 11,.f 7,.v [31561729],.f 47,.f 5,.v [],.f 13,.f 6311,.f 7,
   .f 5,.f 709,.f 11,.s [241] 11,.v [37,19],.f 5,.f 7,.f 29,.p 30867,.f 4297,.f 5,.f 79,
   .f 4871,.f 7,.f 283,.f 5,.f 17,.f 41,.f 73,.s [31641601,17443] 7,.f 5,.f 373,.f 43,.f 13]
private theorem g10233 : excludedRange 10233 72 :=
  checkedRange 10233 72 d10233 (by decide) (by decide +kernel)
private def d10305 : List HundredTable.Evidence :=
  [.f 11,.f 5,.f 977,.f 7,.f 7561,.f 1783,.f 5,.v [],.f 151,.f 17,.f 7,.f 5,
   .f 13,.p 15477,.f 23,.f 6271,.f 5,.f 7,.f 71,.f 2143,.f 19,.f 5,.f 11,.f 31,
   .f 7,.f 13,.f 5,.f 577,.f 83,.r [23],.s [6961] 59,.f 5,.f 547,.f 11,.f 41,.p 7755,
   .f 5,.f 23,.f 7,.f 19,.f 173,.f 5,.f 59,.f 17,.f 11,.f 7,.f 5,.f 229,
   .f 1847,.v [4543927,567991,70999],.f 257,.f 5,.f 7,.f 673,.f 31,.f 11,.f 5,.f 389,.f 19,.f 7,
   .f 17,.f 5,.v [],.r [156899],.f 13,.v [31856641,15928321,7964161,229],.f 5,.f 73,.r [31865857,83],.f 1483,.f 29,.f 5]
private theorem g10305 : excludedRange 10305 72 :=
  checkedRange 10305 72 d10305 (by decide) (by decide +kernel)
private def d10377 : List HundredTable.Evidence :=
  [.v [],.f 7,.p 31137,.f 41,.f 5,.f 11,.f 89,.r [2081],.f 7,.f 5,.v [],.f 23,
   .f 43,.f 31,.f 5,.f 7,.f 11,.f 71,.f 13,.f 5,.p 31191,.f 107,.f 7,.v [31948801,15974401,19],
   .f 5,.v [],.f 641,.f 11,.p 31215,.f 5,.f 5051,.f 13,.f 101,.s [193,97] 7,.f 5,.v [],
   .f 7,.f 6551,.f 11,.f 5,.f 239,.f 1103,.r [179],.f 7,.f 5,.v [],.v [32019457,16009729],.s [] 7,
   .f 197,.f 5,.f 7,.f 53,.p 31287,.f 2417,.f 5,.f 43,.f 17,.f 7,.r [11],.f 5,
   .f 11,.p 15657,.f 19,.f 4451,.f 5,.f 67,.v [32080897,16040449],.f 241,.f 73,.f 5,.f 13,.f 7]
private theorem g10377 : excludedRange 10377 72 :=
  checkedRange 10377 72 d10377 (by decide) (by decide +kernel)
private def d10449 : List HundredTable.Evidence :=
  [.f 61,.f 17,.f 5,.f 31,.p 31359,.r [743],.f 7,.f 5,.f 23,.f 19,.f 11,.f 13,
   .f 5,.f 7,.f 47,.f 151,.f 59,.f 5,.f 17,.f 5387,.f 7,.f 11,.f 5,.f 89,
   .f 13,.f 113,.f 43,.f 5,.f 19,.r [32188417,71],.f 1877,.f 23,.f 5,.p 15723,.f 7,.f 17,
   .p 31455,.f 5,.f 331,.v [1039327,32479],.f 37,.f 7,.f 5,.f 11,.f 421,.f 691,.f 7621,.f 5,
   .f 7,.r [32249857,149],.f 13,.p 7875,.f 5,.v [],.f 11,.f 7,.f 107,.f 5,.f 163,.v [4611511,576439],
   .f 67,.f 47,.f 5,.f 13,.f 349,.f 11,.f 19,.f 5,.f 1039,.f 7,.f 3797,.f 29]
private theorem g10449 : excludedRange 10449 72 :=
  checkedRange 10449 72 d10449 (by decide) (by decide +kernel)
private def d10521 : List HundredTable.Evidence :=
  [.f 5,.v [],.f 97,.f 59,.f 7,.f 5,.p 31581,.r [530197,179],.f 79,.r [1902833],.f 5,.f 7,
   .p 31599,.f 19,.f 17,.f 5,.f 3511,.f 13,.f 7,.p 7905,.f 5,.v [],.f 109,.f 41,
   .f 31,.f 5,.f 11,.f 443,.f 23,.r [233],.f 5,.f 17,.f 7,.f 809,.f 199,.f 5,
   .f 47,.f 11,.f 139,.f 7,.f 5,.p 15843,.f 37,.f 13,.f 251,.f 5,.f 7,.f 1303,
   .f 11,.s [97] 7,.f 5,.f 19,.p 31719,.f 7,.f 2593,.f 5,.f 13,.f 29,.f 5479,.f 11,
   .f 5,.f 83,.f 59,.r [617],.f 41,.f 5,.f 53,.f 7,.f 103,.f 13,.f 5,.v []]
private theorem g10521 : excludedRange 10521 72 :=
  checkedRange 10521 72 d10521 (by decide) (by decide +kernel)
private def d10593 : List HundredTable.Evidence :=
  [.f 2797,.v [1579],.f 7,.f 5,.f 7547,.f 277,.v [19],.f 37,.f 5,.f 7,.f 13,.f 43,
   .r [59],.f 5,.f 29,.f 79,.f 7,.f 19,.f 5,.f 107,.f 11,.f 643,.f 151,.f 5,
   .v [],.f 23,.f 1163,.f 17,.f 5,.f 197,.f 7,.f 11,.r [32640001,267541,11],.f 5,.p 31881,.f 2767,
   .f 13,.f 7,.f 5,.f 61,.r [11],.f 233,.f 11,.f 5,.f 7,.f 31,.f 6353,.f 53,
   .f 5,.f 13,.f 67,.f 7,.f 7079,.f 5,.f 43,.f 19,.p 31947,.f 89,.f 5,.f 109,
   .f 4801,.f 17,.f 13,.f 5,.f 11,.f 7,.p 31977,.f 3557,.f 5,.f 6761,.s [337] 13,.f 23]
private theorem g10593 : excludedRange 10593 72 :=
  checkedRange 10593 72 d10593 (by decide) (by decide +kernel)
private def d10665 : List HundredTable.Evidence :=
  [.f 7,.f 5,.f 19,.f 11,.f 31,.f 163,.f 5,.f 7,.f 137,.f 37,.f 373,.f 5,
   .f 2137,.f 71,.f 7,.f 2237,.f 5,.v [],.r [275783],.f 401,.f 211,.f 5,.f 23,.f 17,
   .f 1259,.f 11,.f 5,.f 103,.f 7,.f 13,.p 32085,.f 5,.f 2753,.f 47,.f 6449,.f 7,
   .f 5,.f 379,.p 32109,.f 7039,.f 17,.f 5,.f 7,.f 41,.f 467,.f 23,.f 5,.f 11,
   .f 1181,.f 7,.f 281,.f 5,.f 97,.f 3677,.f 107,.f 13,.f 5,.f 17,.f 11,.f 19,
   .r [23],.f 5,.p 32181,.f 7,.f 1123,.r [32962561,101],.f 5,.f 131,.f 13,.f 11,.f 7,.f 5]
private theorem g10665 : excludedRange 10665 72 :=
  checkedRange 10665 72 d10665 (by decide) (by decide +kernel)
private def d10737 : List HundredTable.Evidence :=
  [.f 73,.f 907,.f 17,.f 347,.f 5,.f 7,.f 19,.v [33005569],.f 11,.f 5,.f 263,.f 37,
   .f 7,.f 127,.f 5,.f 29,.f 3347,.f 61,.r [3389],.f 5,.p 32271,.v [1399],.f 13,.f 59,
   .f 5,.f 19,.f 7,.s [97] 7,.p 32295,.f 5,.f 11,.f 4909,.v [33082369],.f 7,.f 5,.f 13,
   .f 17,.r [47],.p 32325,.f 5,.f 7,.f 11,.f 23,.f 4111,.f 5,.p 16173,.r [233],.f 7,
   .f 13,.f 5,.p 32361,.v [79],.f 11,.f 17,.f 5,.f 47,.f 31,.p 16191,.f 103,.f 5,
   .p 32391,.f 7,.f 53,.f 11,.f 5,.f 23,.p 32409,.p 8103,.f 7,.f 5,.f 17,.v [19]]
private theorem g10737 : excludedRange 10737 72 :=
  checkedRange 10737 72 d10737 (by decide) (by decide +kernel)
private def d10809 : List HundredTable.Evidence :=
  [.f 983,.f 29,.f 5,.f 7,.f 101,.f 97,.f 61,.f 5,.f 599,.f 157,.f 7,.f 71,
   .f 5,.f 11,.p 32469,.f 13,.f 23,.f 5,.v [],.f 89,.r [173],.f 1567,.f 5,.v [],
   .f 7,.f 8087,.p 32505,.f 5,.f 13,.f 19,.f 29,.f 7,.f 5,.f 181,.p 32529,.f 11,
   .f 79,.f 5,.f 7,.f 23,.r [71983,11],.f 13,.f 5,.f 53,.f 929,.f 7,.f 11,.f 5,
   .f 19,.f 17,.f 37,.s [1076191] 13,.f 5,.f 43,.f 13,.f 173,.s [] 7,.f 5,.f 233,.f 7,
   .f 257,.f 109,.f 5,.f 41,.p 32619,.f 6197,.f 7,.f 5,.f 11,.f 59,.r [41],.f 773]
private theorem g10809 : excludedRange 10809 72 :=
  checkedRange 10809 72 d10809 (by decide) (by decide +kernel)
private def d10881 : List HundredTable.Evidence :=
  [.f 5,.f 7,.f 73,.f 547,.f 761,.f 5,.v [],.f 11,.f 7,.r [1153589],.f 5,.f 17,
   .f 449,.f 23,.f 19,.f 5,.f 29,.f 103,.f 11,.r [59],.f 5,.f 13,.f 7,.r [1970417],
   .f 43,.f 5,.f 271,.f 2617,.f 17,.f 7,.f 5,.v [],.f 41,.f 19,.f 13,.f 5,
   .f 7,.f 829,.p 32757,.f 8191,.f 5,.v [],.f 4993,.f 7,.f 1471,.f 5,.f 3209,.f 13,
   .f 1091,.p 16395,.f 5,.f 11,.f 19,.f 5581,.f 4253,.f 5,.f 59,.f 7,.p 32817,.f 23,
   .f 5,.v [],.f 11,.r [257],.f 7,.f 5,.f 137,.f 31,.p 32847,.p 16425,.f 5,.f 7]
private theorem g10881 : excludedRange 10881 72 :=
  checkedRange 10881 72 d10881 (by decide) (by decide +kernel)
private def d10953 : List HundredTable.Evidence :=
  [.f 199,.f 11,.f 29,.f 5,.f 433,.f 53,.f 7,.f 17,.f 5,.f 71,.f 23,.f 317,
   .f 11,.f 5,.f 13,.f 2969,.f 2069,.f 37,.f 5,.v [],.f 7,.r [11],.f 157,.f 5,
   .f 17,.f 67,.f 31,.f 7,.f 5,.v [],.p 32949,.f 29,.f 3803,.f 5,.f 7,.v [37,19],
   .f 2213,.f 19,.f 5,.f 4729,.f 13,.f 7,.f 41,.f 5,.f 83,.f 11,.r [389],.r [197],
   .f 5,.f 6037,.f 79,.f 127,.f 541,.f 5,.f 37,.f 7,.f 11,.f 31,.f 5,.v [],
   .f 29,.f 431,.f 7,.f 5,.f 227,.r [11],.f 13,.f 11,.f 5,.f 7,.f 181,.r [23]]
private theorem g10953 : excludedRange 10953 72 :=
  checkedRange 10953 72 d10953 (by decide) (by decide +kernel)
private def d11025 : List HundredTable.Evidence :=
  [.f 1201,.f 5,.f 47,.f 17,.f 7,.s [16267] 7,.f 5,.f 13,.f 71,.f 43,.f 7121,.f 5,
   .f 173,.p 16557,.f 113,.f 107,.f 5,.f 11,.f 7,.f 37,.f 13,.f 5,.f 19,.f 373,
   .p 33147,.f 7,.f 5,.v [],.f 11,.s [4851127] 31,.f 23,.f 5,.f 7,.f 13,.f 61,.f 823,
   .f 5,.f 17,.r [1229],.f 7,.f 3257,.f 5,.f 251,.f 151,.f 293,.f 881,.f 5,.f 31,
   .r [11],.f 47,.f 11,.f 5,.f 41,.f 7,.f 17,.f 83,.f 5,.f 79,.f 383,.f 13,
   .f 7,.f 5,.f 347,.f 109,.f 2833,.r [251],.f 5,.f 7,.p 33279,.f 3877,.f 89,.f 5]
private theorem g11025 : excludedRange 11025 72 :=
  checkedRange 11025 72 d11025 (by decide) (by decide +kernel)
private def d11097 : List HundredTable.Evidence :=
  [.f 11,.f 1571,.f 7,.f 29,.f 5,.f 73,.f 31,.f 19,.f 97,.f 5,.f 211,.f 11,
   .f 3623,.f 13,.f 5,.f 67,.f 7,.f 59,.f 139,.f 5,.f 53,.f 37,.f 11,.f 7,
   .f 5,.f 461,.f 13,.f 23,.f 131,.f 5,.f 7,.f 1697,.f 29,.f 11,.f 5,.f 157,
   .f 839,.f 7,.p 33405,.f 5,.f 397,.f 587,.r [11],.f 389,.f 5,.f 19,.v [34231297,17115649],.f 283,
   .p 33435,.f 5,.f 17,.f 7,.f 13,.f 719,.f 5,.f 11,.p 33459,.f 8171,.f 7,.f 5,
   .f 7757,.f 29,.f 41,.v [199],.f 5,.f 7,.f 11,.f 17,.f 31,.f 5,.f 241,.f 47]
private theorem g11097 : excludedRange 11097 72 :=
  checkedRange 11097 72 d11097 (by decide) (by decide +kernel)
private def d11169 : List HundredTable.Evidence :=
  [.f 7,.f 23,.f 5,.v [],.f 59,.f 11,.f 13,.f 5,.f 2609,.f 271,.f 67,.f 19,
   .f 5,.v [],.f 7,.f 89,.f 11,.f 5,.f 29,.f 13,.f 2377,.f 7,.f 5,.f 37,
   .f 23,.r [11],.f 439,.f 5,.f 7,.f 17,.f 19,.f 41,.f 5,.f 97,.p 33609,.f 7,
   .r [11],.f 5,.f 11,.s [] 7,.f 419,.f 173,.f 5,.f 463,.f 197,.f 13,.f 17,.f 5,
   .f 101,.f 7,.f 151,.p 8415,.f 5,.v [],.f 53,.f 7793,.f 7,.f 5,.f 13,.r [34492417,1297,11],
   .f 11,.r [113],.f 5,.f 7,.f 701,.f 3769,.s [2654917] 7,.f 5,.f 19,.p 16857,.f 7,.f 11]
private theorem g11169 : excludedRange 11169 72 :=
  checkedRange 11169 72 d11169 (by decide) (by decide +kernel)
private def d11241 : List HundredTable.Evidence :=
  [.f 5,.f 61,.f 1097,.f 227,.f 29,.f 5,.v [],.f 73,.f 17,.f 2287,.f 5,.v [],
   .f 7,.f 107,.f 3923,.f 5,.f 643,.f 31,.f 4177,.f 7,.f 5,.f 11,.f 191,.v [19],
   .f 113,.f 5,.f 7,.f 229,.f 8273,.f 3061,.f 5,.v [],.f 11,.f 7,.f 19,.f 5,
   .f 281,.p 16917,.f 13,.v [34652161,19],.f 5,.f 41,.f 17,.f 11,.f 23,.f 5,.f 3821,.f 7,
   .f 31,.s [336727] 7,.f 5,.f 13,.r [11],.f 19,.f 7,.f 5,.f 1543,.r [521],.f 97,.f 17,
   .f 5,.f 7,.f 29,.f 4289,.f 13,.f 5,.f 3019,.f 23,.f 7,.f 103,.f 5,.f 1009]
private theorem g11241 : excludedRange 11241 72 :=
  checkedRange 11241 72 d11241 (by decide) (by decide +kernel)
private def d11313 : List HundredTable.Evidence :=
  [.f 19,.f 1153,.f 5077,.f 5,.f 11,.f 13,.f 79,.f 31,.f 5,.f 163,.f 7,.f 1601,
   .p 33975,.f 5,.f 5107,.f 11,.f 53,.f 7,.f 5,.f 19,.f 233,.f 17,.f 43,.f 5,
   .f 7,.p 17007,.f 11,.f 37,.f 5,.f 449,.f 2281,.f 7,.f 2207,.f 5,.v [],.f 1801,
   .f 4003,.f 11,.f 5,.f 3491,.v [5659],.f 23,.p 34065,.f 5,.f 13,.f 7,.r [11],.f 2053,
   .f 5,.f 89,.f 809,.f 41,.f 7,.f 5,.p 34101,.f 17,.f 3517,.f 13,.f 5,.f 7,
   .f 239,.v [34940929],.f 3413,.f 5,.f 23,.f 43,.f 7,.f 67,.f 5,.f 31,.f 11,.f 1433]
private theorem g11313 : excludedRange 11313 72 :=
  checkedRange 11313 72 d11313 (by decide) (by decide +kernel)
private def d11385 : List HundredTable.Evidence :=
  [.f 17,.f 5,.f 131,.f 71,.f 19,.f 29,.f 5,.f 751,.f 7,.f 11,.f 571,.f 5,
   .p 34191,.f 79,.f 1321,.f 7,.f 5,.f 17,.f 47,.s [] 7,.f 11,.f 5,.f 7,.f 19,
   .f 13,.f 197,.f 5,.f 83,.f 31,.f 7,.f 109,.f 5,.f 727,.f 4933,.f 17,.v [79],
   .f 5,.f 13,.f 23,.v [35094529],.f 61,.f 5,.f 11,.f 7,.f 277,.s [] 13,.f 5,.v [],
   .r [1889],.f 347,.f 7,.f 5,.v [],.f 11,.f 769,.f 1721,.f 5,.f 7,.p 34329,.f 31,
   .f 431,.f 5,.f 67,.f 13,.f 7,.f 47,.f 5,.f 1427,.f 17,.f 191,.f 2179,.f 5]
private theorem g11385 : excludedRange 11385 72 :=
  checkedRange 11385 72 d11385 (by decide) (by decide +kernel)
private def d11457 : List HundredTable.Evidence :=
  [.p 34371,.r [11],.f 71,.f 11,.f 5,.f 311,.f 7,.f 43,.f 19,.f 5,.f 73,.f 59,
   .f 23,.f 7,.f 5,.v [],.p 34419,.f 13,.f 31,.f 5,.f 7,.f 8011,.f 2693,.f 331,
   .f 5,.f 11,.p 34449,.f 7,.f 163,.f 5,.f 13,.f 37,.s [241] 11,.f 149,.f 5,.f 23,
   .f 11,.r [41],.f 83,.f 5,.f 47,.f 7,.f 1993,.f 13,.f 5,.p 17253,.f 19,.f 11,
   .f 7,.f 5,.f 43,.r [131],.r [509],.f 7451,.f 5,.f 7,.f 13,.f 67,.f 11,.f 5,
   .f 647,.f 131,.f 7,.f 101,.f 5,.f 19,.f 359,.f 109,.f 37,.f 5,.f 59,.f 41]
private theorem g11457 : excludedRange 11457 72 :=
  checkedRange 11457 72 d11457 (by decide) (by decide +kernel)
private def d11529 : List HundredTable.Evidence :=
  [.f 211,.f 71,.f 5,.f 139,.f 7,.f 397,.f 29,.f 5,.f 11,.f 17,.f 13,.f 7,
   .f 5,.f 269,.f 3559,.f 47,.r [35466241,2533303,316663,23],.f 5,.f 7,.f 11,.v [19],.f 43,.f 5,.f 13,
   .f 2339,.f 7,.f 17,.f 5,.f 1733,.f 281,.f 11,.f 19,.f 5,.f 37,.f 487,.f 29,
   .f 13,.f 5,.f 601,.f 7,.f 41,.f 11,.f 5,.f 17,.p 34719,.f 193,.f 7,.f 5,
   .p 34731,.f 13,.f 19,.f 3271,.f 5,.f 7,.f 461,.f 23,.r [35589121,43,11],.f 5,.p 34761,.v [157,79],
   .f 7,.f 97,.f 5,.f 11,.f 29,.f 53,.f 491,.f 5,.f 1931,.f 19,.f 31,.s [] 7]
private theorem g11529 : excludedRange 11529 72 :=
  checkedRange 11529 72 d11529 (by decide) (by decide +kernel)
private def d11601 : List HundredTable.Evidence :=
  [.f 5,.f 857,.f 7,.f 13,.v [35650561,2797,1399],.f 5,.f 23,.f 61,.p 34827,.f 7,.f 5,.f 239,
   .f 73,.f 11,.f 3373,.f 5,.f 7,.p 17427,.f 103,.r [47],.f 5,.f 29,.f 17,.f 7,
   .f 11,.f 5,.p 34881,.f 167,.f 89,.f 13,.f 5,.f 137,.f 109,.f 439,.f 79,.f 5,
   .v [],.f 7,.f 127,.f 17,.f 5,.p 17463,.f 13,.f 4889,.f 7,.f 5,.f 11,.f 67,
   .f 131,.r [35788801,9433,53],.f 5,.f 7,.f 23,.f 1213,.f 19,.f 5,.f 17,.f 11,.f 7,.f 4967,
   .f 5,.f 1583,.f 797,.r [211,53],.r [35834881,307,11],.f 5,.p 35001,.r [23],.f 11,.f 4481,.f 5,.f 71]
private theorem g11601 : excludedRange 11601 72 :=
  checkedRange 11601 72 d11601 (by decide) (by decide +kernel)
private def d11673 : List HundredTable.Evidence :=
  [.f 7,.f 17,.f 463,.f 5,.f 2503,.f 4129,.f 43,.f 7,.f 5,.f 13,.v [1039],.p 8763,
   .f 47,.f 5,.f 7,.r [89],.p 35067,.d [2762437] [13] 7,.f 5,.f 31,.f 19,.f 7,.f 13,.f 5,
   .v [],.f 227,.f 23,.f 53,.f 5,.f 11,.p 35109,.f 59,.p 35115,.f 5,.v [],.f 7,
   .f 29,.f 37,.f 5,.f 19,.f 11,.f 79,.f 7,.f 5,.f 113,.f 89,.r [5142967,642871,163,41],.f 271,
   .f 5,.f 7,.f 31,.f 11,.f 17,.f 5,.f 6043,.f 1619,.f 7,.f 61,.f 5,.f 47,
   .f 41,.f 13,.f 11,.f 5,.f 3617,.f 29,.p 35217,.f 211,.f 5,.f 17,.f 7,.f 83]
private theorem g11673 : excludedRange 11673 72 :=
  checkedRange 11673 72 d11673 (by decide) (by decide +kernel)
private def d11745 : List HundredTable.Evidence :=
  [.f 23,.f 5,.f 13,.v [13759],.f 199,.f 7,.f 5,.f 2909,.f 53,.f 31,.s [] 11,.f 5,
   .f 7,.f 2011,.f 17,.f 13,.f 5,.f 1459,.f 59,.f 7,.f 43,.f 5,.f 29,.f 11,
   .f 19,.f 409,.f 5,.v [],.f 13,.f 41,.v [11161,5581,2791,349],.f 5,.v [],.f 7,.f 11,.f 131,
   .f 5,.f 67,.f 827,.f 37,.f 7,.f 5,.p 35361,.f 19,.f 107,.f 11,.f 5,.f 7,
   .f 17,.f 373,.f 167,.f 5,.f 4931,.f 5023,.f 7,.r [911],.f 5,.v [],.f 1033,.f 197,
   .p 35415,.f 5,.f 19,.f 43,.p 35427,.f 17,.f 5,.f 11,.f 7,.f 23,.f 41,.f 5]
private theorem g11745 : excludedRange 11745 72 :=
  checkedRange 11745 72 d11745 (by decide) (by decide +kernel)
private def d11817 : List HundredTable.Evidence :=
  [.f 947,.r [617],.f 1621,.f 7,.f 5,.f 59,.f 11,.f 4093,.f 13,.f 5,.f 7,.f 557,
   .f 367,.f 113,.f 5,.f 73,.v [2796229],.f 7,.r [36357121,4157],.f 5,.f 23,.f 13,.f 281,.r [36372481,683],
   .f 5,.v [],.f 1669,.f 17,.f 11,.f 5,.f 31,.f 7,.f 67,.f 1283,.f 5,.f 61,
   .p 35559,.f 29,.f 7,.f 5,.f 1483,.f 37,.f 53,.f 23,.f 5,.f 7,.p 35589,.f 13,
   .r [11],.f 5,.f 11,.r [83],.f 7,.r [597781,257],.f 5,.f 79,.f 47,.p 17811,.f 1109,.f 5,
   .f 13,.f 11,.f 6661,.r [1307],.f 5,.f 359,.f 7,.f 3457,.f 71,.f 5,.f 401,.v [829]]
private theorem g11817 : excludedRange 11817 72 :=
  checkedRange 11817 72 d11817 (by decide) (by decide +kernel)
private def d11889 : List HundredTable.Evidence :=
  [.f 11,.f 7,.f 5,.f 937,.f 127,.f 43,.f 17,.f 5,.f 7,.r [11],.p 35697,.f 11,
   .f 5,.f 19,.f 13,.f 7,.f 73,.f 5,.p 35721,.f 7573,.f 31,.f 83,.f 5,.f 17,
   .f 61,.f 743,.f 317,.f 5,.f 157,.f 7,.p 35757,.f 47,.f 5,.f 11,.f 353,.f 101,
   .f 7,.f 5,.f 877,.f 103,.f 13,.r [101],.f 5,.f 7,.f 11,.f 701,.f 3323,.f 5,
   .f 43,.f 41,.f 7,.f 19,.f 5,.f 13,.f 113,.f 11,.p 35835,.f 5,.p 35841,.f 199,
   .f 139,.p 17925,.f 5,.f 23,.f 7,.p 17931,.f 11,.f 5,.f 1093,.r [2160881],.f 19,.f 7]
private theorem g11889 : excludedRange 11889 72 :=
  checkedRange 11889 72 d11889 (by decide) (by decide +kernel)
private def d11961 : List HundredTable.Evidence :=
  [.f 5,.f 167,.f 17,.f 5477,.f 53,.f 5,.f 7,.f 13,.f 37,.f 29,.f 5,.f 839,
   .v [79],.f 7,.f 23,.f 5,.f 11,.f 19,.f 41,.f 17,.f 5,.v [],.f 67,.r [71],
   .f 89,.f 5,.v [],.f 7,.s [2833093] 11,.p 17985,.f 5,.v [],.f 83,.f 13,.f 7,.f 5,
   .f 17,.f 23,.f 11,.f 6301,.f 5,.f 7,.f 107,.v [36876289],.p 36015,.f 5,.f 13,.f 6329,
   .f 7,.f 11,.f 5,.f 6653,.r [23],.f 17,.f 599,.f 5,.v [],.f 53,.f 4783,.f 13,
   .f 5,.v [],.f 7,.f 4673,.f 101,.f 5,.f 71,.f 29,.p 36087,.f 7,.f 5,.f 11]
private theorem g11961 : excludedRange 11961 72 :=
  checkedRange 11961 72 d11961 (by decide) (by decide +kernel)
private def d12033 : List HundredTable.Evidence :=
  [.f 13,.r [83],.f 19,.f 5,.f 7,.f 787,.v [109],.r [173],.f 5,.f 131,.f 11,.f 7,
   .v [37002241,18501121,9250561,151,19],.f 5,.f 419,.f 17,.r [43,11],.f 67,.f 5,.f 971,.p 36159,.f 11,.f 1627,.f 5,
   .f 29,.f 7,.f 13,.r [659],.f 5,.f 263,.f 577,.f 31,.f 7,.f 5,.f 23,.r [41],
   .f 109,.f 3121,.f 5,.f 7,.f 19,.f 89,.f 97,.f 5,.f 4079,.r [467],.f 7,.f 37,
   .f 5,.f 17,.v [139],.f 311,.f 13,.f 5,.f 11,.f 139,.v [37137409],.f 23,.f 5,.f 19,
   .f 7,.r [251],.f 31,.f 5,.f 1279,.f 11,.f 17,.f 7,.f 5,.f 41,.r [149],.d [5311927,663991] [] 7]
private theorem g12033 : excludedRange 12033 72 :=
  checkedRange 12033 72 d12033 (by decide) (by decide +kernel)
private def d12105 : List HundredTable.Evidence :=
  [.r [23],.f 5,.f 7,.f 47,.f 11,.f 107,.f 5,.v [],.f 23,.f 7,.f 29,.f 5,
   .f 37,.s [] 11,.f 4153,.f 11,.f 5,.p 18183,.r [1619],.f 13,.f 151,.f 5,.v [],.f 7,
   .f 167,.f 19,.f 5,.v [],.f 17,.f 103,.f 7,.f 5,.f 13,.f 463,.f 733,.p 9105,
   .f 5,.f 7,.f 41,.f 29,.p 36435,.f 5,.f 127,.v [109],.f 7,.f 13,.f 5,.f 43,
   .f 11,.f 37,.f 47,.f 5,.f 31,.v [2873029],.f 23,.r [1019],.f 5,.f 211,.f 7,.f 11,
   .r [37370881,18685441,257],.f 5,.f 17,.f 19,.f 71,.f 7,.f 5,.f 97,.f 29,.r [23],.f 11,.f 5]
private theorem g12105 : excludedRange 12105 72 :=
  checkedRange 12105 72 d12105 (by decide) (by decide +kernel)
private def d12177 : List HundredTable.Evidence :=
  [.f 7,.f 109,.f 409,.f 137,.f 5,.f 23,.r [37426177,59],.f 7,.r [37432321,18716161,9358081,4679041,71],.f 5,.f 19,.f 31,
   .f 13,.r [37447681,1723,431],.f 5,.f 2791,.p 36579,.f 1019,.f 43,.f 5,.f 11,.f 7,.v [37475329],.f 1847,
   .f 5,.f 13,.f 307,.r [653],.f 7,.f 5,.p 36621,.f 11,.f 2939,.f 2843,.f 5,.f 7,
   .f 4051,.v [19],.f 13,.f 5,.f 107,.f 17,.f 7,.r [23],.f 5,.p 18333,.f 593,.r [41771],
   .f 19,.f 5,.f 101,.f 13,.f 5273,.f 11,.f 5,.f 317,.f 7,.r [167],.f 17,.f 5,
   .f 103,.f 43,.f 523,.f 7,.f 5,.f 83,.r [23],.f 19,.f 1879,.f 5,.f 7,.f 173]
private theorem g12177 : excludedRange 12177 72 :=
  checkedRange 12177 72 d12177 (by decide) (by decide +kernel)
private def d12249 : List HundredTable.Evidence :=
  [.f 47,.f 31,.f 5,.f 11,.p 36759,.f 7,.p 36765,.f 5,.f 2399,.f 349,.f 2687,.f 29,
   .f 5,.f 271,.f 11,.f 1301,.f 37,.f 5,.f 13,.f 7,.f 17,.f 73,.f 5,.v [],
   .p 36819,.f 11,.f 7,.f 5,.f 911,.f 4073,.f 61,.f 13,.f 5,.f 7,.f 53,.p 9213,
   .f 11,.f 5,.f 109,.f 401,.f 7,.f 181,.f 5,.v [],.f 13,.f 59,.p 36885,.f 5,
   .f 23,.r [2222321],.f 1663,.f 163,.f 5,.f 37,.f 7,.f 131,.f 5101,.f 5,.f 11,.v [379],
   .p 36927,.f 7,.f 5,.f 31,.p 36939,.p 18471,.r [2225393],.f 5,.f 7,.f 11,.f 13,.f 17]
private theorem g12249 : excludedRange 12249 72 :=
  checkedRange 12249 72 d12249 (by decide) (by decide +kernel)
private def d12321 : List HundredTable.Evidence :=
  [.f 5,.f 251,.p 36969,.f 7,.f 83,.f 5,.p 36981,.f 101,.f 11,.r [569],.f 5,.f 13,
   .v [1291,19],.r [101],.f 1217,.f 5,.f 17,.f 7,.f 19,.f 11,.f 5,.f 2389,.f 23,.v [37920769],
   .f 7,.f 5,.f 29,.f 41,.f 269,.r [311],.f 5,.f 7,.f 59,.f 17,.r [41],.f 5,
   .v [],.f 13,.f 7,.f 7283,.f 5,.f 11,.p 37089,.f 1061,.v [11677,5839],.f 5,.f 43,.v [79],
   .p 37107,.p 18555,.f 5,.f 241,.f 7,.f 31,.p 37125,.f 5,.f 19,.f 4903,.f 227,.f 7,
   .f 5,.f 71,.f 8233,.f 11,.f 67,.f 5,.f 7,.f 17,.f 23,.f 47,.f 5,.f 863]
private theorem g12321 : excludedRange 12321 72 :=
  checkedRange 12321 72 d12321 (by decide) (by decide +kernel)
private def d12393 : List HundredTable.Evidence :=
  [.r [11],.f 7,.f 11,.f 5,.f 13,.r [503],.p 37197,.r [89],.f 5,.f 3191,.r [191],.f 3767,
   .f 17,.f 5,.f 761,.f 7,.f 191,.f 13,.f 5,.f 23,.f 37,.r [233],.f 7,.f 5,
   .f 11,.f 2131,.f 2273,.s [38154241] 7,.f 5,.f 7,.f 13,.f 569,.f 79,.f 5,.f 151,.f 11,
   .f 7,.f 41,.f 5,.v [],.f 4159,.f 19,.f 23,.f 5,.f 47,.f 2521,.f 11,.v [1069],
   .f 5,.f 53,.f 7,.s [] 13,.f 1151,.f 5,.p 37341,.r [11],.f 13,.f 7,.f 5,.f 67,
   .f 19,.f 137,.v [2053,79],.f 5,.f 7,.f 23,.f 179,.f 797,.f 5,.f 13,.f 29,.f 7]
private theorem g12393 : excludedRange 12393 72 :=
  checkedRange 12393 72 d12393 (by decide) (by decide +kernel)
private def d12465 : List HundredTable.Evidence :=
  [.f 1487,.f 5,.f 31,.p 9351,.p 37407,.r [11],.f 5,.f 11,.f 17,.r [1123,281],.f 13,.f 5,
   .f 6337,.f 7,.p 37437,.s [] 19,.f 5,.f 4513,.f 11,.f 47,.f 7,.f 5,.f 37,.f 13,
   .f 73,.f 17,.f 5,.f 7,.f 3023,.f 11,.f 53,.f 5,.p 37491,.f 31,.f 7,.v [139],
   .f 5,.v [],.r [11],.f 23,.f 11,.f 5,.f 17,.f 113,.f 1013,.f 19,.f 5,.f 41,
   .f 7,.f 13,.p 37545,.f 5,.f 223,.v [19],.f 67,.f 7,.f 5,.f 683,.f 61,.f 17,
   .f 547,.f 5,.f 7,.f 127,.f 19,.f 59,.f 5,.v [],.f 149,.f 7,.r [53],.f 5]
private theorem g12465 : excludedRange 12465 72 :=
  checkedRange 12465 72 d12465 (by decide) (by decide +kernel)
private def d12537 : List HundredTable.Evidence :=
  [.f 277,.f 11,.f 43,.f 13,.f 5,.f 3943,.f 643,.v [38535169],.f 157,.f 5,.v [],.f 7,
   .f 11,.f 23,.f 5,.f 907,.f 13,.f 811,.f 7,.f 5,.f 5591,.f 17,.f 283,.f 11,
   .f 5,.f 7,.f 367,.f 2539,.r [23],.f 5,.f 19,.f 239,.f 7,.p 18855,.f 5,.v [],
   .f 23,.f 83,.f 17,.f 5,.f 337,.f 47,.f 13,.s [] 7,.f 5,.f 11,.f 7,.f 61,
   .p 37755,.f 5,.v [],.f 263,.f 59,.f 7,.f 5,.f 13,.f 11,.f 41,.f 71,.f 5,
   .f 7,.f 37,.p 37797,.f 191,.f 5,.f 1609,.f 3907,.f 7,.f 13,.f 5,.f 349,.f 29]
private theorem g12537 : excludedRange 12537 72 :=
  checkedRange 12537 72 d12537 (by decide) (by decide +kernel)
private def d12609 : List HundredTable.Evidence :=
  [.f 17,.f 827,.f 5,.v [],.f 241,.f 109,.f 11,.f 5,.f 5323,.f 7,.f 23,.f 659,
   .f 5,.f 31,.f 3329,.f 19,.f 7,.f 5,.f 3169,.f 541,.f 353,.f 167,.f 5,.f 7,
   .p 37899,.f 1069,.f 37,.f 5,.f 11,.f 179,.f 7,.f 577,.f 5,.f 23,.f 17,.f 13,
   .f 61,.f 5,.v [],.f 11,.f 103,.f 887,.f 5,.f 181,.f 7,.f 53,.f 127,.f 5,
   .f 13,.v [1254367,39199],.f 11,.f 7,.f 5,.f 19,.r [637717,419],.f 6491,.f 23,.f 5,.f 7,.f 43,
   .f 1571,.f 11,.f 5,.f 37,.p 38019,.f 7,.f 8123,.f 5,.f 17,.s [] 7,.p 38037,.f 2357]
private theorem g12609 : excludedRange 12609 72 :=
  checkedRange 12609 72 d12609 (by decide) (by decide +kernel)
private def d12681 : List HundredTable.Evidence :=
  [.f 5,.f 149,.f 13,.f 31,.s [337] 13,.f 5,.f 7607,.f 7,.f 401,.f 313,.f 5,.f 11,
   .v [109],.f 17,.f 7,.f 5,.f 89,.r [83],.p 38097,.f 19,.f 5,.f 7,.f 11,.s [97] 7,
   .r [1613],.f 5,.f 53,.f 73,.f 7,.d [582763,13] [582763] 7,.f 5,.f 3037,.f 3659,.f 11,.f 31,.f 5,
   .f 41,.v [39069697,19534849],.f 19,.f 67,.f 5,.f 13,.f 7,.f 29,.f 11,.f 5,.v [],.f 17,
   .f 151,.f 7,.f 5,.f 101,.f 4001,.f 23,.f 13,.f 5,.f 7,.f 19,.v [2389],.f 83,
   .f 5,.v [],.r [257],.f 7,.f 17,.f 5,.f 11,.f 13,.p 38247,.r [683],.f 5,.f 103]
private theorem g12681 : excludedRange 12681 72 :=
  checkedRange 12681 72 d12681 (by decide) (by decide +kernel)
private def d12753 : List HundredTable.Evidence :=
  [.f 29,.f 43,.f 1373,.f 5,.f 19,.f 7,.p 38277,.f 53,.f 5,.f 17,.f 443,.f 947,
   .f 7,.f 5,.f 61,.v [39223297,139],.f 11,.r [1571],.f 5,.f 7,.f 7211,.f 13,.f 983,.f 5,
   .f 31,.r [11],.f 7,.f 11,.f 5,.f 29,.f 37,.f 1637,.r [191],.f 5,.f 13,.f 607,
   .f 163,.d [5612983,13] [] 7,.f 5,.f 1667,.f 7,.v [39303169],.f 19,.f 5,.f 43,.f 4373,.f 41,.f 7,
   .f 5,.f 11,.f 23,.f 271,.f 457,.f 5,.f 7,.f 31,.v [39349249],.f 3533,.f 5,.v [],
   .f 11,.f 7,.p 38445,.f 5,.f 179,.r [23],.r [1301],.f 37,.f 5,.f 347,.f 83,.f 11]
private theorem g12753 : excludedRange 12753 72 :=
  checkedRange 12753 72 d12753 (by decide) (by decide +kernel)
private def d12825 : List HundredTable.Evidence :=
  [.f 59,.f 5,.f 293,.f 7,.f 937,.f 17,.f 5,.f 109,.f 19,.p 19251,.f 7,.f 5,
   .v [],.v [37,19],.f 13,.f 29,.f 5,.f 7,.v [39453697,19726849],.f 2719,.f 3187,.f 5,.f 17,.f 1597,
   .f 7,.r [39475201,1518277,179],.f 5,.f 13,.p 38559,.f 67,.f 103,.f 5,.f 11,.r [479],.f 107,.f 47,
   .f 5,.f 1831,.f 7,.f 17,.f 13,.f 5,.f 1213,.f 11,.f 29,.f 7,.f 5,.f 23,
   .p 38619,.f 2803,.f 89,.f 5,.f 7,.f 13,.f 11,.f 151,.f 5,.v [],.f 43,.f 7,
   .f 419,.f 5,.f 269,.f 991,.f 61,.f 11,.f 5,.f 1423,.p 38679,.f 37,.f 23,.f 5]
private theorem g12825 : excludedRange 12825 72 :=
  checkedRange 12825 72 d12825 (by decide) (by decide +kernel)
private def d12897 : List HundredTable.Evidence :=
  [.p 38691,.f 7,.f 79,.r [39628801,47],.f 5,.f 2027,.p 38709,.f 13,.f 7,.f 5,.f 47,.r [953],
   .f 19,.f 1747,.f 5,.f 7,.f 373,.f 337,.f 17,.f 5,.f 13,.f 23,.f 7,.f 4483,
   .f 5,.f 41,.f 11,.r [4583],.f 193,.f 5,.f 29,.f 19,.r [41],.f 13,.f 5,.f 17,
   .f 7,.f 11,.f 4463,.f 5,.v [],.f 7817,.v [39748609],.f 7,.f 5,.f 557,.f 13,.r [389],
   .f 11,.f 5,.f 7,.f 97,.f 17,.f 61,.f 5,.f 163,.r [719],.f 7,.f 5801,.f 5,
   .f 6911,.f 103,.f 131,.f 113,.f 5,.p 19443,.f 31,.f 23,.f 1657,.f 5,.f 11,.f 7]
private theorem g12897 : excludedRange 12897 72 :=
  checkedRange 12897 72 d12897 (by decide) (by decide +kernel)
private def d12969 : List HundredTable.Evidence :=
  [.f 13,.r [41],.f 5,.f 53,.d [39853057,2846647] [39853057] 7,.f 2063,.f 7,.f 5,.f 769,.f 11,.p 38937,.f 149,
   .f 5,.f 7,.f 17,.f 1109,.f 19,.f 5,.f 23,.f 67,.f 7,.p 19485,.f 5,.f 3089,
   .f 569,.f 31,.f 13,.f 5,.f 409,.f 383,.v [349],.f 11,.f 5,.f 59,.f 7,.f 19,
   .f 37,.f 5,.p 39021,.f 13,.f 677,.f 7,.f 5,.f 43,.p 39039,.f 29,.p 39045,.f 5,
   .f 7,.r [809],.f 421,.f 661,.f 5,.f 11,.f 19,.f 7,.f 31,.f 5,.p 39081,.d [5717431] [] 7,
   .r [2969],.p 19545,.f 5,.f 4133,.f 11,.f 13,.f 101,.f 5,.p 39111,.f 7,.p 39117,.r [40058881,449]]
private theorem g12969 : excludedRange 12969 72 :=
  checkedRange 12969 72 d12969 (by decide) (by decide +kernel)
private def d13041 : List HundredTable.Evidence :=
  [.f 5,.f 19,.f 29,.f 11,.f 7,.f 5,.f 13,.f 47,.p 39147,.f 109,.f 5,.f 7,
   .f 89,.v [40101889],.f 11,.f 5,.f 79,.r [787,197],.f 7,.f 13,.f 5,.v [],.f 3671,.f 463,
   .p 39195,.f 5,.p 39201,.f 17,.v [19],.s [] 7,.f 5,.f 29,.f 7,.v [1063,19],.f 251,.f 5,
   .f 11,.f 53,.f 23,.f 7,.f 5,.v [],.r [59],.s [5742007,717751] 7,.f 17,.f 5,.f 7,.f 11,
   .v [40209409],.f 131,.f 5,.f 71,.r [41],.f 7,.f 47,.f 5,.f 3259,.f 43,.f 11,.f 229,
   .f 5,.f 17,.f 1193,.r [179],.f 5197,.f 5,.p 39321,.f 7,.v [40270849],.f 11,.f 5,.f 13]
private theorem g13041 : excludedRange 13041 72 :=
  checkedRange 13041 72 d13041 (by decide) (by decide +kernel)
private def d13113 : List HundredTable.Evidence :=
  [.f 173,.f 263,.f 7,.f 5,.f 7213,.f 19,.f 17,.f 59,.f 5,.f 7,.p 39369,.f 307,
   .f 13,.f 5,.f 41,.v [40329217,157,79],.f 7,.f 29,.f 5,.f 11,.f 61,.p 19701,.f 331,.f 5,
   .f 19,.f 13,.f 137,.f 2557,.f 5,.f 47,.f 7,.f 1381,.f 7877,.f 5,.v [],.f 23,
   .f 31,.f 7,.f 5,.v [],.f 17,.f 11,.f 83,.f 5,.f 7,.f 5437,.f 29,.p 4935,
   .f 5,.f 2633,.f 71,.f 7,.f 11,.f 5,.v [],.f 41,.f 347,.f 17,.f 5,.f 7949,
   .f 157,.f 1303,.f 19,.f 5,.f 13,.f 7,.f 59,.f 31,.f 5,.f 151,.f 197,.f 43]
private theorem g13113 : excludedRange 13113 72 :=
  checkedRange 13113 72 d13113 (by decide) (by decide +kernel)
private def d13185 : List HundredTable.Evidence :=
  [.f 7,.f 5,.f 11,.f 29,.f 47,.f 13,.f 5,.f 7,.f 2971,.f 19,.f 181,.f 5,
   .f 233,.f 11,.f 7,.f 139,.f 5,.f 2213,.f 13,.f 17,.f 683,.f 5,.f 1259,.v [37,19],
   .f 11,.p 19815,.f 5,.v [],.f 7,.f 2251,.f 79,.f 5,.f 23,.p 19827,.f 73,.f 7,
   .f 5,.f 7459,.p 39669,.d [13] [] 7,.v [556537,278269],.f 5,.f 7,.v [40636417,1759],.f 13,.v [2917,1459],.f 5,.f 19,
   .p 39699,.f 7,.s [40657921,12541,6271] 7,.f 5,.f 53,.f 17,.f 97,.f 23,.f 5,.f 11,.f 1873,.f 281,
   .f 1583,.f 5,.p 39741,.f 7,.f 2999,.f 41,.f 5,.v [],.f 11,.v [94033,47017,23509],.f 7,.f 5]
private theorem g13185 : excludedRange 13185 72 :=
  checkedRange 13185 72 d13185 (by decide) (by decide +kernel)
private def d13257 : List HundredTable.Evidence :=
  [.f 797,.f 691,.p 39777,.r [59],.f 5,.f 7,.f 23,.f 11,.r [47],.f 5,.f 103,.f 13,
   .f 7,.f 19,.f 5,.f 17,.f 31,.p 19911,.f 11,.f 5,.f 4651,.f 149,.f 659,.r [5828023,173],
   .f 5,.p 19923,.f 7,.r [11],.f 239,.f 5,.f 107,.f 2887,.f 17,.f 7,.f 5,.f 73,
   .v [40836097,1579],.f 13,.p 39885,.f 5,.f 7,.f 167,.f 113,.r [40857601,20428801,10214401,11],.f 5,.v [],.p 39909,.f 7,
   .f 71,.f 5,.f 13,.f 11,.f 23,.v [11317,5659],.f 5,.v [],.f 43,.v [40900609],.f 2293,.f 5,
   .f 4259,.f 7,.f 11,.f 13,.f 5,.v [],.f 17,.r [23],.f 7,.f 5,.f 19,.f 311]
private theorem g13257 : excludedRange 13257 72 :=
  checkedRange 13257 72 d13257 (by decide) (by decide +kernel)
private def d13329 : List HundredTable.Evidence :=
  [.f 229,.f 11,.f 5,.f 7,.f 13,.f 3449,.f 31,.f 5,.p 40011,.f 37,.f 7,.f 17,
   .f 5,.p 20013,.f 53,.f 859,.r [929],.f 5,.f 1619,.r [293],.p 40047,.r [11],.f 5,.f 11,
   .f 7,.f 179,.f 23,.f 5,.f 17,.r [191],.f 13,.f 7,.f 5,.f 29,.f 11,.f 191,
   .f 19,.f 5,.f 7,.f 277,.p 40107,.f 103,.f 5,.f 13,.f 41,.f 7,.f 37,.f 5,
   .f 47,.f 23,.r [89],.f 197,.f 5,.v [],.f 2003,.f 19,.f 11,.f 5,.p 40161,.f 7,
   .v [41131009],.f 67,.f 5,.f 5527,.r [23],.f 107,.f 7,.f 5,.f 31,.f 13,.f 43,.f 743]
private theorem g13329 : excludedRange 13329 72 :=
  checkedRange 13329 72 d13329 (by decide) (by decide +kernel)
private def d13401 : List HundredTable.Evidence :=
  [.f 5,.f 7,.f 19,.f 83,.f 829,.f 5,.f 11,.f 17,.f 7,.r [41195521,53],.f 5,.f 37,
   .f 137,.f 41,.f 59,.f 5,.f 127,.f 11,.f 6571,.f 29,.f 5,.f 19,.f 7,.f 13,
   .f 17,.f 5,.f 149,.f 31,.f 11,.f 7,.f 5,.f 2477,.f 97,.v [5895607,736951,92119],.f 4861,.f 5,
   .f 7,.f 61,.f 101,.f 11,.f 5,.f 17,.f 7681,.f 7,.p 40335,.f 5,.f 23,.p 5043,
   .f 29,.f 13,.f 5,.f 79,.p 40359,.r [2431217],.f 41,.f 5,.f 67,.f 7,.f 17,.f 19,
   .f 5,.f 11,.f 13,.f 521,.f 7,.f 5,.v [],.f 7541,.p 40407,.f 23,.f 5,.f 7]
private theorem g13401 : excludedRange 13401 72 :=
  checkedRange 13401 72 d13401 (by decide) (by decide +kernel)
private def d13473 : List HundredTable.Evidence :=
  [.f 11,.f 59,.r [71],.f 5,.p 40431,.f 29,.f 7,.s [97] 7,.f 5,.f 5653,.f 131,.f 11,
   .f 43,.f 5,.f 83,.r [1367],.f 13,.f 31,.f 5,.f 1993,.f 7,.v [41453569],.f 11,.f 5,
   .v [],.f 19,.f 61,.f 7,.f 5,.f 13,.p 40509,.f 193,.r [2861],.f 5,.f 7,.r [23],
   .v [1069],.f 17,.f 5,.f 1669,.p 40539,.f 7,.f 13,.f 5,.f 11,.f 47,.f 397,.f 1229,
   .f 5,.f 1013,.f 37,.f 67,.f 113,.f 5,.f 17,.f 7,.f 823,.f 97,.f 5,.v [],
   .f 59,.f 5743,.f 7,.f 5,.f 41,.f 1949,.f 11,.f 101,.f 5,.f 7,.p 40629,.f 17]
private theorem g13473 : excludedRange 13473 72 :=
  checkedRange 13473 72 d13473 (by decide) (by decide +kernel)
private def d13545 : List HundredTable.Evidence :=
  [.f 2129,.f 5,.f 4751,.r [11],.f 7,.f 11,.f 5,.f 31,.v [79],.f 13,.f 19,.f 5,
   .f 181,.f 229,.f 491,.f 37,.f 5,.f 23,.f 7,.v [7309],.f 29,.f 5,.f 13,.r [41680897,1013],
   .p 40707,.f 7,.f 5,.f 11,.r [2452721],.f 19,.r [1361],.f 5,.f 7,.f 17,.f 1367,.f 13,
   .f 5,.v [],.f 11,.f 7,.f 23,.f 5,.f 89,.f 337,.f 71,.r [33641],.f 5,.f 59,
   .f 13,.f 11,.f 17,.f 5,.f 37,.f 7,.f 1489,.f 431,.f 5,.v [],.f 883,.f 163,
   .f 7,.f 5,.p 40821,.f 23,.s [] 7,.f 79,.f 5,.f 7,.f 1913,.f 31,.v [37,19],.f 5]
private theorem g13545 : excludedRange 13545 72 :=
  checkedRange 13545 72 d13545 (by decide) (by decide +kernel)
private def d13617 : List HundredTable.Evidence :=
  [.f 139,.v [41834497,4909],.f 7,.f 1153,.f 5,.f 2153,.f 29,.f 2281,.r [11],.f 5,.f 11,.r [3089],
   .f 17,.r [557],.f 5,.f 13,.f 7,.f 37,.f 151,.f 5,.v [],.f 11,.f 211,.f 7,
   .f 5,.v [],.f 4283,.f 157,.f 13,.f 5,.f 7,.f 7901,.f 11,.f 19,.f 5,.f 29,
   .f 83,.f 7,.f 7159,.f 5,.f 43,.f 13,.f 47,.f 11,.f 5,.v [],.f 17,.f 367,
   .p 40995,.f 5,.v [],.f 7,.f 19,.f 1021,.f 5,.v [],.r [59],.f 5521,.f 7,.f 5,
   .f 23,.r [42018817,179],.f 103,.f 17,.f 5,.f 7,.v [977539],.f 13,.p 41055,.f 5,.f 137,.f 19]
private theorem g13617 : excludedRange 13617 72 :=
  checkedRange 13617 72 d13617 (by decide) (by decide +kernel)
private def d13689 : List HundredTable.Evidence :=
  [.f 7,.p 20535,.f 5,.v [],.f 11,.f 269,.v [42071041,24151,3019],.f 5,.f 13,.r [42080257,11],.f 8147,.f 23,
   .f 5,.v [],.f 7,.f 11,.p 41115,.f 5,.f 19,.f 37,.p 41127,.f 7,.f 5,.f 179,
   .f 881,.f 17,.f 11,.f 5,.f 7,.v [3241669],.f 457,.f 4243,.f 5,.v [],.f 13,.f 7,
   .f 67,.f 5,.f 1103,.v [457,229],.f 1129,.f 73,.f 5,.p 10299,.f 3727,.f 379,.p 41205,.f 5,
   .f 11,.f 7,.f 29,.f 1171,.f 5,.f 41,.f 43,.f 503,.f 7,.f 5,.v [],.f 11,
   .f 13,.r [2339],.f 5,.f 7,.f 47,.r [53],.p 41265,.f 5,.v [],.f 983,.f 7,.f 3673]
private theorem g13689 : excludedRange 13689 72 :=
  checkedRange 13689 72 d13689 (by decide) (by decide +kernel)
private def d13761 : List HundredTable.Evidence :=
  [.f 5,.f 13,.f 239,.f 19,.f 17,.f 5,.f 53,.f 29,.f 23,.f 11,.f 5,.f 1319,
   .f 7,.f 197,.f 13,.f 5,.p 41331,.v [42326017,70309],.r [11],.f 7,.f 5,.f 17,.f 19,.r [23],
   .r [42347521,137],.f 5,.f 7,.f 13,.v [42359809],.f 809,.f 5,.f 11,.p 41379,.f 7,.r [42378241,263],.f 5,
   .f 29,.f 127,.f 17,.f 31,.f 5,.f 19,.f 11,.f 61,.f 173,.f 5,.f 941,.f 7,
   .d [44701] [13] 7,.p 20715,.f 5,.f 599,.f 109,.f 11,.f 7,.f 5,.f 317,.f 241,.f 37,.f 53,
   .f 5,.f 7,.r [11],.f 41,.f 11,.f 5,.f 13,.f 59,.f 7,.p 20745,.f 5,.f 4349]
private theorem g13761 : excludedRange 13761 72 :=
  checkedRange 13761 72 d13761 (by decide) (by decide +kernel)
private def d13833 : List HundredTable.Evidence :=
  [.f 17,.r [11],.p 41505,.f 5,.v [],.f 23,.p 41517,.f 13,.f 5,.p 20763,.f 7,.v [67399],
   .r [11],.f 5,.f 11,.v [19],.f 6569,.f 7,.f 5,.v [],.f 13,.f 89,.f 29,.f 5,
   .f 7,.f 11,.f 19,.p 10395,.f 5,.f 31,.f 347,.f 7,.f 41,.f 5,.f 17,.s [97] 7,
   .f 11,.r [42608641,21304321,137],.f 5,.f 43,.f 53,.f 149,.p 41625,.f 5,.f 1867,.f 7,.f 13,.f 11,
   .f 5,.v [],.f 3463,.f 17,.f 7,.f 5,.f 59,.f 271,.p 41667,.f 193,.f 5,.f 7,
   .f 31,.f 47,.f 139,.f 5,.f 19,.v [32029],.f 7,.r [11],.f 5,.f 11,.f 263,.r [167]]
private theorem g13833 : excludedRange 13833 72 :=
  checkedRange 13833 72 d13833 (by decide) (by decide +kernel)
private def d13905 : List HundredTable.Evidence :=
  [.f 13,.f 5,.f 23,.r [2221,11],.p 41727,.v [1129],.f 5,.f 1523,.f 7,.s [12343,1543,193,97] 7,.f 43,.f 5,
   .p 41751,.f 13,.f 181,.f 7,.f 5,.f 109,.r [47],.f 11,.f 127,.f 5,.f 7,.v [42786817,229],
   .f 107,.f 23,.f 5,.v [],.p 41799,.f 7,.f 11,.f 5,.f 151,.f 199,.f 5279,.f 4943,
   .f 5,.f 29,.f 89,.f 13,.r [23],.f 5,.f 41,.f 7,.f 73,.f 311,.f 5,.f 17,
   .f 23,.f 19,.f 7,.f 5,.f 11,.f 43,.f 3637,.r [1383391,2543],.f 5,.f 7,.f 269,.f 1567,
   .p 41895,.f 5,.f 37,.f 11,.f 7,.f 13,.f 5,.f 773,.f 19,.f 283,.p 41925,.f 5]
private theorem g13905 : excludedRange 13905 72 :=
  checkedRange 13905 72 d13905 (by decide) (by decide +kernel)
private def d13977 : List HundredTable.Evidence :=
  [.f 113,.f 173,.f 11,.p 10485,.f 5,.v [],.f 7,.r [43,11],.f 83,.f 5,.f 61,.f 41,
   .v [42974209],.f 7,.f 5,.f 19,.f 67,.f 971,.f 7417,.f 5,.f 7,.f 487,.f 23,.f 29,
   .f 5,.f 239,.f 17,.f 7,.f 59,.f 5,.f 131,.r [443],.f 13,.r [11],.f 5,.f 11,
   .f 1787,.r [23],.f 71,.f 5,.f 31,.f 7,.v [19],.f 17,.f 5,.f 13,.f 11,.v [43081729],
   .f 7,.f 5,.f 3823,.r [257],.f 29,.f 19,.f 5,.f 7,.p 42099,.f 11,.f 13,.f 5,
   .f 17,.f 997,.f 7,.r [149],.f 5,.v [],.r [11],.f 43,.f 11,.f 5,.f 1847,.f 13]
private theorem g13977 : excludedRange 13977 72 :=
  checkedRange 13977 72 d13977 (by decide) (by decide +kernel)
private def d14049 : List HundredTable.Evidence :=
  [.f 19,.f 491,.f 5,.f 127,.f 7,.f 17,.r [107],.f 5,.f 4261,.f 29,.f 241,.f 7,
   .f 5,.f 5827,.f 4567,.f 59,.f 2113,.f 5,.f 7,.f 19,.r [3324613,1662307,415577],.f 41,.f 5,.v [],
   .f 587,.f 7,.r [43238401,47],.f 5,.v [],.f 11,.f 31,.f 1213,.f 5,.f 47,.f 193,.f 79,
   .f 53,.f 5,.f 13,.f 7,.f 11,.f 113,.f 5,.f 443,.f 163,.p 21141,.f 7,.f 5,
   .v [],.f 137,.f 911,.f 11,.f 5,.f 7,.f 2659,.v [43327489],.f 17,.f 5,.p 42321,.f 1163,
   .f 7,.f 31,.f 5,.f 97,.f 13,.f 23,.f 37,.f 5,.p 42351,.f 863,.f 4099,.r [11]]
private theorem g14049 : excludedRange 14049 72 :=
  checkedRange 14049 72 d14049 (by decide) (by decide +kernel)
private def d14121 : List HundredTable.Evidence :=
  [.f 5,.f 11,.f 7,.f 1879,.f 19,.f 5,.f 67,.f 191,.f 47,.f 7,.f 5,.f 5039,
   .f 11,.f 317,.s [43422721] 7,.f 5,.f 7,.f 53,.f 13,.f 109,.f 5,.f 419,.f 107,.f 7,
   .f 29,.f 5,.f 383,.s [] 7,.f 2963,.f 8317,.f 5,.f 13,.f 509,.v [13669],.f 11,.f 5,
   .f 71,.f 7,.f 271,.f 23,.f 5,.v [],.f 19,.f 1031,.f 7,.f 5,.p 42501,.f 73,
   .f 3203,.f 61,.f 5,.f 7,.f 17,.f 29,.p 42525,.f 5,.f 11,.f 13,.f 7,.f 2503,
   .f 5,.f 19,.f 23,.r [650347,23],.r [71],.f 5,.p 42561,.f 11,.f 37,.f 17,.f 5,.v []]
private theorem g14121 : excludedRange 14121 72 :=
  checkedRange 14121 72 d14121 (by decide) (by decide +kernel)
private def d14193 : List HundredTable.Evidence :=
  [.f 7,.f 67,.f 227,.f 5,.p 42591,.f 2243,.f 11,.f 7,.f 5,.f 1091,.f 29,.f 13,
   .f 7753,.f 5,.f 7,.r [11],.f 97,.f 11,.f 5,.p 10659,.v [739],.f 7,.f 977,.f 5,
   .f 13,.r [1103],.p 42657,.f 19,.f 5,.f 3229,.f 47,.f 17,.f 7127,.f 5,.p 42681,.f 7,
   .f 23,.f 13,.f 5,.f 11,.f 1877,.f 31,.f 7,.f 5,.f 1409,.p 21357,.f 19,.f 1571,
   .f 5,.f 7,.f 11,.f 53,.f 229,.f 5,.f 101,.r [43769857,11],.f 7,.f 107,.f 5,.f 23,
   .r [101],.f 11,.f 313,.f 5,.f 283,.f 17,.f 43,.r [1163],.f 5,.f 337,.f 7,.f 827]
private theorem g14193 : excludedRange 14193 72 :=
  checkedRange 14193 72 d14193 (by decide) (by decide +kernel)
private def d14265 : List HundredTable.Evidence :=
  [.f 11,.f 5,.p 42801,.f 439,.f 13,.f 7,.f 5,.f 157,.f 1361,.p 21411,.f 17,.f 5,
   .f 7,.r [233],.v [10909],.v [43868161,37,19],.f 5,.f 13,.p 42849,.f 7,.f 2789,.f 5,.f 11,.v [6270391,783799],
   .p 42867,.f 29,.f 5,.f 17,.f 401,.f 8311,.f 13,.f 5,.f 53,.f 7,.f 71,.f 37,
   .f 5,.f 43,.p 42909,.v [19],.f 7,.f 5,.f 2341,.f 13,.f 11,.p 21465,.f 5,.f 7,
   .f 397,.f 73,.f 19,.f 5,.f 47,.f 3919,.f 7,.f 11,.f 5,.f 3257,.p 42969,.f 173,
   .f 727,.f 5,.f 31,.f 67,.r [11],.f 251,.f 5,.v [],.f 7,.f 13,.p 43005,.f 5]
private theorem g14265 : excludedRange 14265 72 :=
  checkedRange 14265 72 d14265 (by decide) (by decide +kernel)
private def d14337 : List HundredTable.Evidence :=
  [.f 37,.f 733,.f 1009,.f 7,.f 5,.f 11,.f 17,.f 23,.f 43,.f 5,.f 7,.f 29,
   .f 461,.f 53,.f 5,.f 307,.f 11,.f 7,.p 43065,.f 5,.f 41,.f 31,.f 59,.f 13,
   .f 5,.f 233,.f 677,.f 11,.f 197,.f 5,.f 23,.f 7,.f 1777,.f 71,.f 5,.f 19,
   .f 13,.f 37,.f 7,.f 5,.f 17,.p 21567,.s [6310327,193,97] 7,.f 4507,.f 5,.f 7,.f 1543,.p 2697,
   .r [659563,911],.f 5,.f 73,.f 43,.f 7,.f 23,.f 5,.v [],.p 43179,.f 17,.f 67,.f 5,
   .f 11,.f 41,.f 13,.f 79,.f 5,.p 21603,.f 7,.v [44249089],.f 373,.f 5,.f 7019,.f 11]
private theorem g14337 : excludedRange 14337 72 :=
  checkedRange 14337 72 d14337 (by decide) (by decide +kernel)
private def d14409 : List HundredTable.Evidence :=
  [.v [44264449],.f 7,.f 5,.f 13,.f 23,.f 61,.p 43245,.f 5,.f 7,.f 59,.f 11,.f 31,
   .f 5,.f 227,.f 967,.f 7,.f 13,.f 5,.f 6581,.f 17,.f 19,.f 11,.f 5,.f 2551,
   .f 127,.f 7193,.f 29,.f 5,.v [],.f 7,.f 41,.f 1907,.f 5,.v [],.r [53],.v [245149],
   .f 7,.f 5,.v [],.f 19,.f 101,.r [11],.f 5,.f 7,.f 463,.f 9059,.f 499,.f 5,
   .p 43371,.f 47,.f 7,.f 73,.f 5,.f 17,.f 11,.f 13,.p 43395,.f 5,.f 19,.r [44445697,11],
   .f 193,.f 149,.f 5,.f 643,.f 7,.f 11,.f 61,.f 5,.f 13,.s [44476417] 7,.f 17,.f 7]
private theorem g14409 : excludedRange 14409 72 :=
  checkedRange 14409 72 d14409 (by decide) (by decide +kernel)
private def d14481 : List HundredTable.Evidence :=
  [.f 5,.f 23,.f 83,.p 10863,.f 11,.f 5,.f 7,.v [439],.f 839,.f 13,.f 5,.f 379,
   .f 29,.f 7,.r [1471,23],.f 5,.f 173,.d [13] [] 7,.p 43497,.f 97,.f 5,.v [],.f 13,.r [191],
   .f 19,.f 5,.f 11,.f 7,.f 53,.f 191,.f 5,.f 71,.f 17,.v [44587009],.f 7,.f 5,
   .f 43,.f 11,.f 1117,.r [23],.f 5,.f 7,.p 43569,.f 19,.f 1381,.f 5,.p 43581,.f 23,
   .f 7,.f 17,.f 5,.v [],.f 73,.f 1097,.f 199,.f 5,.v [],.p 21807,.v [73,37,19],.f 11,
   .f 5,.f 13,.f 7,.f 31,.p 43635,.f 5,.f 17,.v [277,139],.f 2131,.f 7,.f 5,.f 47]
private theorem g14481 : excludedRange 14481 72 :=
  checkedRange 14481 72 d14481 (by decide) (by decide +kernel)
private def d14553 : List HundredTable.Evidence :=
  [.d [433] [223] 7,.f 3889,.f 13,.f 5,.f 7,.f 79,.f 37,.f 43,.f 5,.f 11,.r [509],.f 7,
   .d [55171,13] [811] 7,.f 5,.f 6883,.f 13,.f 929,.v [19],.f 5,.f 311,.f 11,.f 23,.f 31,.f 5,
   .v [],.f 7,.f 3833,.f 29,.f 5,.f 163,.f 71,.f 11,.f 7,.f 5,.f 4297,.v [8419],
   .p 43767,.f 139,.f 5,.f 7,.p 43779,.f 13,.f 11,.f 5,.f 23,.f 17,.f 7,.f 19,
   .f 5,.f 5431,.f 41,.r [11],.p 43815,.f 5,.f 13,.f 1709,.f 29,.f 2143,.f 5,.v [],
   .f 7,.f 6101,.f 17,.f 5,.f 11,.p 21927,.f 19,.f 7,.f 5,.f 1657,.r [647],.v [6417847,802231,100279]]
private theorem g14553 : excludedRange 14553 72 :=
  checkedRange 14553 72 d14553 (by decide) (by decide +kernel)
private def d14625 : List HundredTable.Evidence :=
  [.p 43875,.f 5,.f 7,.f 11,.p 43887,.f 3583,.f 5,.f 17,.f 13,.f 7,.r [23],.f 5,
   .f 31,.f 19,.f 11,.f 691,.f 5,.v [],.f 23,.f 41,.p 43935,.f 5,.p 43941,.f 7,
   .f 17,.f 11,.f 5,.f 1693,.r [671851,101],.f 59,.f 7,.f 5,.f 19,.f 61,.f 13,.f 587,
   .f 5,.f 7,.f 67,.r [3923],.v [19],.f 5,.f 29,.f 31,.f 7,.f 37,.f 5,.f 11,
   .f 1039,.p 22011,.f 2351,.f 5,.v [],.f 107,.f 73,.f 1459,.f 5,.v [],.f 7,.v [19],
   .f 13,.f 5,.f 127,.v [37,19],.f 23,.f 7,.f 5,.f 151,.f 47,.f 11,.f 19,.f 5]
private theorem g14625 : excludedRange 14625 72 :=
  checkedRange 14625 72 d14625 (by decide) (by decide +kernel)
private def d14697 : List HundredTable.Evidence :=
  [.f 7,.f 13,.f 31,.f 17,.f 5,.v [],.f 229,.f 7,.f 11,.f 5,.f 37,.f 619,
   .f 103,.f 397,.f 5,.f 23,.f 59,.f 19,.r [179],.f 5,.f 17,.f 7,.f 61,.r [1123,281],
   .f 5,.v [],.s [45229057] 7,.f 13,.f 7,.f 5,.f 11,.f 2749,.f 139,.f 31,.f 5,.f 7,
   .f 19,.f 17,.f 23,.f 5,.f 13,.f 11,.f 7,.f 47,.f 5,.f 3911,.f 157,.f 37,
   .f 163,.f 5,.f 223,.f 941,.f 11,.f 13,.f 5,.f 19,.f 7,.f 29,.p 44265,.f 5,
   .v [],.f 23,.f 197,.f 7,.f 5,.f 8243,.f 13,.f 1901,.f 367,.f 5,.f 7,.f 17]
private theorem g14697 : excludedRange 14697 72 :=
  checkedRange 14697 72 d14697 (by decide) (by decide +kernel)
private def d14769 : List HundredTable.Evidence :=
  [.f 1217,.f 269,.f 5,.f 59,.f 1153,.f 7,.f 43,.f 5,.p 44331,.f 373,.p 44337,.f 61,
   .f 5,.f 11,.f 29,.f 1789,.f 17,.f 5,.f 47,.f 7,.f 13,.f 19,.f 5,.f 31,
   .f 11,.f 109,.f 7,.f 5,.f 67,.s [] 61,.p 44397,.v [1039],.f 5,.f 7,.p 44409,.f 11,
   .p 44415,.f 5,.p 44421,.f 41,.f 7,.f 461,.f 5,.f 29,.f 1451,.f 127,.f 11,.f 5,
   .p 44451,.f 37,.f 17,.f 3371,.f 5,.v [],.f 7,.f 181,.f 73,.f 5,.f 23,.f 13,
   .f 4423,.f 7,.f 5,.f 251,.f 89,.f 47,.f 6089,.f 5,.f 7,.s [97] 7,.v [45585409],.r [45588481,22794241,23]]
private theorem g14769 : excludedRange 14769 72 :=
  checkedRange 14769 72 d14769 (by decide) (by decide +kernel)
private def d14841 : List HundredTable.Evidence :=
  [.f 5,.v [],.f 151,.f 7,.f 6269,.f 5,.f 19,.f 11,.f 41,.f 23,.f 5,.f 8039,
   .f 17,.f 13,.f 37,.f 5,.p 44571,.f 7,.f 11,.r [45649921,22824961,653],.f 5,.f 3221,.f 919,.f 67,
   .f 7,.f 5,.f 13,.f 139,.p 44607,.f 11,.f 5,.f 7,.f 23,.f 79,.p 44625,.f 5,
   .p 44631,.f 293,.f 7,.f 13,.f 5,.f 1721,.f 311,.f 1231,.f 19,.f 5,.f 17,.f 97,
   .f 6029,.f 41,.f 5,.f 11,.f 7,.p 22341,.p 44685,.f 5,.v [],.f 73,.f 29,.f 7,
   .f 5,.f 61,.f 11,.f 17,.f 211,.f 5,.f 7,.f 163,.v [45800449],.r [47],.f 5,.f 467]
private theorem g14841 : excludedRange 14841 72 :=
  checkedRange 14841 72 d14841 (by decide) (by decide +kernel)
private def d14913 : List HundredTable.Evidence :=
  [.f 383,.f 7,.f 103,.f 5,.f 149,.f 5857,.f 13,.f 137,.f 5,.f 89,.f 19,.f 131,
   .f 11,.f 5,.p 44781,.f 7,.f 37,.f 281,.f 5,.f 13,.f 53,.f 449,.f 7,.f 5,
   .p 44811,.f 17,.r [83],.r [197],.f 5,.f 7,.v [2137,1069],.v [45907969],.f 13,.f 5,.f 11,.f 577,
   .f 7,.f 1801,.f 5,.v [],.f 79,.f 101,.f 17,.f 5,.f 29,.f 11,.f 2521,.r [101],
   .f 5,.f 1979,.f 7,.v [45969409],.f 23,.f 5,.v [],.f 167,.f 11,.f 7,.f 5,.f 17,
   .p 44919,.f 1511,.f 47,.f 5,.f 7,.f 31,.p 44937,.f 11,.f 5,.v [],.f 2791,.f 7]
private theorem g14913 : excludedRange 14913 72 :=
  checkedRange 14913 72 d14913 (by decide) (by decide +kernel)
private def d14985 : List HundredTable.Evidence :=
  [.f 97,.f 5,.f 811,.f 23,.f 17,.f 43,.f 5,.p 2811,.p 44979,.f 113,.p 44985,.f 5,
   .f 13,.f 7,.f 19,.r [11],.f 5,.f 11,.f 37,.r [47],.f 7,.f 5,.f 139,.f 59,
   .f 31,.f 13,.f 5,.f 7,.f 11,.r [269],.f 29,.f 5,.v [],.f 19,.f 7,.r [41],
   .f 5,.f 47,.f 13,.f 11,.r [3343,11],.f 5,.f 521,.f 5147,.v [46169089],.f 277,.f 5,.f 79,
   .f 7,.f 23,.f 11,.f 5,.f 19,.p 22557,.f 53,.f 7,.f 5,.f 409,.f 3319,.f 29,
   .p 45135,.f 5,.f 7,.f 193,.f 13,.f 349,.f 5,.f 727,.f 2843,.f 7,.f 101,.f 5]
private theorem g14985 : excludedRange 14985 72 :=
  checkedRange 14985 72 d14985 (by decide) (by decide +kernel)
private def d15057 : List HundredTable.Evidence :=
  [.f 11,.v [37,19],.s [1075843] 7,.p 11295,.f 5,.f 13,.f 829,.f 83,.f 67,.f 5,.f 59,.f 7,
   .f 47,.r [89],.f 5,.v [],.f 29,.f 17,.f 7,.f 5,.f 37,.f 5297,.f 11,.f 23,
   .f 5,.f 7,.f 191,.v [877,439],.f 61,.f 5,.v [],.f 13,.f 7,.f 11,.f 5,.f 53,
   .f 6823,.f 19,.f 41,.f 5,.p 45291,.p 22647,.r [11],.f 89,.f 5,.f 29,.f 7,.f 1289,
   .r [83],.f 5,.f 113,.f 17,.p 45327,.f 7,.f 5,.f 11,.f 19,.f 13,.f 643,.f 5,
   .f 7,.p 22677,.f 43,.r [2732273],.f 5,.p 22683,.f 11,.f 7,.f 17,.f 5,.f 13,.s [] 7]
private theorem g15057 : excludedRange 15057 72 :=
  checkedRange 15057 72 d15057 (by decide) (by decide +kernel)
private def d15129 : List HundredTable.Evidence :=
  [.s [97] 7,.f 3137,.f 5,.f 19,.f 31,.f 11,.f 167,.f 5,.p 45411,.f 7,.v [46507009],.f 13,
   .f 5,.f 17,.s [] 11,.f 179,.f 7,.f 5,.f 83,.f 2939,.f 23,.v [366463,409],.f 5,.f 7,
   .f 13,.f 2237,.p 45465,.f 5,.v [],.v [46565377,1879],.f 7,.f 29,.f 5,.f 43,.f 47,.f 31,
   .p 45495,.f 5,.f 11,.d [181,13] [181] 7,.p 45507,.f 19,.f 5,.f 23,.f 7,.r [3585733,293],.f 823,.f 5,
   .f 41,.f 11,.f 13,.f 7,.f 5,.f 3847,.f 757,.r [41],.f 59,.f 5,.f 7,.f 37,
   .f 11,.f 73,.f 5,.f 13,.f 17,.f 7,.f 23,.f 5,.f 239,.f 53,.f 67,.f 11]
private theorem g15129 : excludedRange 15129 72 :=
  checkedRange 15129 72 d15129 (by decide) (by decide +kernel)
private def d15201 : List HundredTable.Evidence :=
  [.f 5,.f 1109,.r [929],.v [829],.f 13,.f 5,.f 61,.f 7,.f 6947,.f 17,.f 5,.v [],
   .f 107,.f 157,.f 7,.f 5,.p 45651,.f 13,.p 45657,.f 113,.f 5,.f 7,.p 45669,.f 103,
   .f 37,.f 5,.f 17,.r [46780417,113],.f 7,.f 83,.f 5,.v [],.f 11,.f 163,.v [19],.f 5,
   .v [],.f 257,.f 2663,.r [167],.f 5,.v [],.f 7,.f 11,.f 709,.f 5,.f 29,.f 43,
   .r [4813,83],.f 7,.f 5,.v [],.f 503,.f 683,.f 11,.f 5,.f 7,.f 3323,.f 41,.f 547,
   .f 5,.f 37,.f 73,.f 7,.f 19,.f 5,.f 5393,.f 61,.f 79,.f 13,.f 5,.v []]
private theorem g15201 : excludedRange 15201 72 :=
  checkedRange 15201 72 d15201 (by decide) (by decide +kernel)
private def d15273 : List HundredTable.Evidence :=
  [.f 307,.f 191,.f 4919,.f 5,.f 11,.f 7,.r [23],.p 2865,.f 5,.p 22923,.f 13,.f 19,
   .f 7,.f 5,.f 23,.f 11,.p 45867,.v [162529],.f 5,.f 7,.f 71,.f 233,.f 17,.f 5,
   .v [],.p 22947,.f 7,.f 41,.f 5,.f 167,.f 19,.f 47,.f 29,.f 5,.f 277,.f 269,
   .f 13,.f 11,.f 5,.f 17,.f 7,.p 22971,.r [47047681,11],.f 5,.f 131,.p 22977,.f 31,.f 7,
   .f 5,.f 13,.f 179,.f 431,.p 45975,.f 5,.f 7,.f 839,.f 17,.f 227,.f 5,.f 11,
   .f 23,.f 7,.f 13,.f 5,.v [],.f 1471,.f 109,.f 2141,.f 5,.v [],.f 11,.r [53]]
private theorem g15273 : excludedRange 15273 72 :=
  checkedRange 15273 72 d15273 (by decide) (by decide +kernel)
private def d15345 : List HundredTable.Evidence :=
  [.s [241] 11,.f 5,.p 46041,.f 7,.v [19],.f 31,.f 5,.f 4003,.r [401],.f 11,.f 7,.f 5,
   .f 53,.f 101,.f 1249,.f 19,.f 5,.f 7,.f 17,.f 71,.f 11,.f 5,.f 89,.f 2857,
   .f 7,.v [79],.f 5,.p 11529,.f 37,.f 13,.f 3853,.f 5,.f 43,.r [47241217,23],.f 19,.f 17,
   .f 5,.f 41,.f 7,.r [59],.f 1499,.f 5,.f 11,.f 6599,.f 283,.f 7,.f 5,.f 29,
   .p 46179,.f 9043,.v [3637957,1818979],.f 5,.f 7,.f 11,.f 349,.f 13,.f 5,.f 23,.v [1100419],.f 7,
   .p 46215,.f 5,.f 3761,.f 809,.f 11,.f 37,.f 5,.f 31,.f 13,.f 17,.f 2213,.f 5]
private theorem g15345 : excludedRange 15345 72 :=
  checkedRange 15345 72 d15345 (by decide) (by decide +kernel)
private def d15417 : List HundredTable.Evidence :=
  [.f 19,.f 7,.f 389,.f 11,.f 5,.v [],.f 41,.f 139,.f 7,.f 5,.f 79,.v [37,19],
   .f 6521,.f 103,.f 5,.f 7,.f 5153,.f 193,.f 71,.f 5,.f 1181,.f 5693,.f 7,.r [11],
   .f 5,.f 11,.f 31,.v [19],.f 47,.f 5,.f 37,.f 17,.f 127,.f 29,.f 5,.f 13,
   .f 7,.f 4801,.f 19,.f 5,.p 46371,.f 5051,.f 101,.f 7,.f 5,.v [],.f 43,.f 11,
   .f 13,.f 5,.f 7,.f 137,.f 167,.f 97,.f 5,.f 359,.p 46419,.f 7,.f 11,.f 5,
   .f 2731,.f 13,.f 29,.f 59,.f 5,.f 17,.p 46449,.f 37,.f 1993,.f 5,.f 1949,.f 7]
private theorem g15417 : excludedRange 15417 72 :=
  checkedRange 15417 72 d15417 (by decide) (by decide +kernel)
private def d15489 : List HundredTable.Evidence :=
  [.f 1193,.r [47585281,701],.f 5,.f 47,.f 19,.f 23,.f 7,.f 5,.f 11,.f 929,.f 17,.r [173],
   .f 5,.f 7,.f 3109,.f 13,.f 31,.f 5,.f 313,.f 11,.f 7,.d [1536991,1117] [1536991] 43,.f 5,.f 19,
   .f 149,.f 271,.p 46545,.f 5,.f 13,.f 773,.f 11,.s [] 7,.f 5,.v [],.f 7,.f 373,
   .f 577,.f 5,.f 233,.f 157,.r [281],.f 7,.f 5,.f 3301,.f 17,.f 67,.f 173,.f 5,
   .f 7,.f 211,.f 47,.f 23,.f 5,.v [],.f 13,.f 7,.f 89,.f 5,.f 197,.f 181,
   .f 43,.f 17,.f 5,.f 11,.p 46659,.r [839],.f 73,.f 5,.f 109,.f 7,.f 113,.f 101]
private theorem g15489 : excludedRange 15489 72 :=
  checkedRange 15489 72 d15489 (by decide) (by decide +kernel)
private def d15561 : List HundredTable.Evidence :=
  [.f 5,.f 83,.f 11,.d [727] [13] 7,.f 7,.f 5,.f 17,.f 7129,.f 13,.r [257],.f 5,.f 7,
   .f 61,.f 11,.p 46725,.f 5,.f 71,.r [23],.f 7,.f 307,.f 5,.f 13,.r [11],.f 17,
   .f 11,.f 5,.f 41,.f 19,.f 6899,.d [13] [] 7,.f 5,.f 43,.f 7,.r [11],.f 13,.f 5,
   .f 2081,.f 31,.p 46797,.f 7,.f 5,.p 23403,.f 3593,.p 11703,.f 137,.f 5,.f 7,.f 13,
   .f 23,.f 337,.f 5,.v [],.r [76253],.f 7,.f 3079,.f 5,.p 46851,.f 11,.f 229,.f 1759,
   .f 5,.f 53,.p 46869,.f 29,.f 1663,.f 5,.f 193,.f 7,.f 11,.r [2824433],.f 5,.f 23]
private theorem g15561 : excludedRange 15561 72 :=
  checkedRange 15561 72 d15561 (by decide) (by decide +kernel)
private def d15633 : List HundredTable.Evidence :=
  [.f 47,.f 13,.f 7,.f 5,.p 46911,.r [11],.f 223,.f 11,.f 5,.f 7,.f 2671,.r [599],
   .f 19,.f 5,.f 13,.f 71,.f 7,.r [191],.f 5,.f 17,.f 29,.p 23481,.f 23,.f 5,
   .f 59,.p 23487,.f 1783,.f 13,.f 5,.f 11,.f 7,.f 19,.v [1552351,139],.f 5,.f 9539,.f 67,
   .f 17,.f 7,.f 5,.f 113,.f 11,.f 2129,.f 53,.f 5,.f 7,.f 23,.f 383,.f 47,
   .f 5,.f 29,.f 19,.f 7,.f 157,.f 5,.p 47061,.v [6884791,860599],.f 941,.r [48199681,41],.f 5,.v [],
   .r [11],.s [3708613] 7,.f 11,.f 5,.f 2557,.f 7,.f 13,.r [131],.f 5,.f 19,.f 17,.r [11]]
private theorem g15633 : excludedRange 15633 72 :=
  checkedRange 15633 72 d15633 (by decide) (by decide +kernel)
private def d15705 : List HundredTable.Evidence :=
  [.f 7,.f 5,.p 47121,.f 173,.f 853,.f 41,.f 5,.f 7,.f 8419,.f 7057,.p 47145,.f 5,
   .f 11,.s [337] 13,.f 7,.f 17,.f 5,.f 31,.f 89,.f 23,.f 13,.f 5,.f 47,.f 11,
   .f 181,.v [1249],.f 5,.f 461,.f 7,.v [48334849],.f 67,.f 5,.f 17,.f 13,.f 11,.f 7,
   .f 5,.f 137,.f 37,.f 197,.f 2851,.f 5,.f 7,.f 107,.f 151,.f 11,.f 5,.f 257,
   .f 31,.f 7,.f 431,.f 5,.f 293,.f 643,.f 19,.f 233,.f 5,.f 101,.p 47289,.f 13,
   .f 8117,.f 5,.v [],.f 7,.f 29,.f 23,.f 5,.f 11,.f 281,.f 47,.f 7,.f 5]
private theorem g15705 : excludedRange 15705 72 :=
  checkedRange 15705 72 d15705 (by decide) (by decide +kernel)
private def d15777 : List HundredTable.Evidence :=
  [.f 13,.f 19,.f 727,.f 37,.f 5,.f 7,.f 11,.f 31,.f 113,.f 5,.f 563,.f 17,
   .f 7,.f 13,.f 5,.f 41,.f 23,.f 11,.f 2633,.f 5,.f 19,.f 29,.p 47397,.f 1787,
   .f 5,.f 67,.f 7,.f 733,.f 11,.f 5,.f 43,.f 389,.v [4789],.f 7,.f 5,.f 89,
   .f 2179,.s [] 7,.f 31,.f 5,.f 7,.f 419,.r [587],.f 193,.f 5,.f 17,.f 607,.f 7,
   .f 4639,.f 5,.f 11,.r [149],.f 13,.f 127,.f 5,.f 449,.f 41,.f 53,.f 19,.f 5,
   .v [],.f 7,.f 17,.r [41],.f 5,.f 13,.f 7591,.f 863,.f 7,.f 5,.f 73,.f 229]
private theorem g15777 : excludedRange 15777 72 :=
  checkedRange 15777 72 d15777 (by decide) (by decide +kernel)
private def d15849 : List HundredTable.Evidence :=
  [.f 11,.f 43,.f 5,.f 7,.v [667129],.f 19,.f 13,.f 5,.p 47571,.f 97,.f 7,.f 11,
   .f 5,.f 23,.f 101,.f 443,.f 3929,.f 5,.v [],.f 13,.f 67,.f 3343,.f 5,.f 2699,
   .f 7,.f 41,.r [48768001,1434353],.f 5,.f 31,.f 61,.f 137,.f 7,.f 5,.f 11,.r [48792577,2711],.f 109,
   .f 23,.f 5,.f 7,.r [2753],.p 47667,.f 17,.f 5,.f 19,.f 11,.f 7,.v [229],.f 5,
   .f 373,.f 113,.r [1373],.f 151,.f 5,.v [],.f 4649,.f 11,.f 2281,.f 5,.f 13,.f 7,
   .f 2477,.f 181,.f 5,.v [],.p 47739,.f 29,.f 7,.f 5,.f 4093,.f 827,.p 47757,.f 13]
private theorem g15849 : excludedRange 15849 72 :=
  checkedRange 15849 72 d15849 (by decide) (by decide +kernel)
private def d15921 : List HundredTable.Evidence :=
  [.f 5,.f 7,.p 47769,.f 17,.r [197],.f 5,.p 47781,.f 37,.f 7,.f 19,.f 5,.f 71,
   .f 13,.f 1279,.f 1033,.f 5,.f 11,.p 23907,.f 31,.f 53,.f 5,.v [],.f 7,.r [47],
   .f 103,.f 5,.f 337,.f 11,.f 19,.f 7,.f 5,.f 59,.r [2882801],.f 23,.f 97,.f 5,
   .f 7,.f 17,.f 11,.f 149,.f 5,.f 47,.f 571,.f 7,.f 37,.f 5,.p 47901,.f 19,
   .r [23],.f 11,.f 5,.f 13,.f 787,.r [59],.f 17,.f 5,.f 23,.f 7,.f 43,.f 79,
   .f 5,.v [],.v [37,19],.f 953,.f 7,.f 5,.f 19,.v [1657,829],.f 4019,.f 89,.f 5,.f 7]
private theorem g15921 : excludedRange 15921 72 :=
  checkedRange 15921 72 d15921 (by decide) (by decide +kernel)
private def d15993 : List HundredTable.Evidence :=
  [.f 53,.f 3719,.p 47985,.f 5,.f 41,.f 13,.f 7,.f 23,.f 5,.f 37,.f 11,.f 457,
   .p 48015,.f 5,.f 263,.f 379,.f 17,.p 24015,.f 5,.v [],.f 7,.f 11,.r [23],.f 5,
   .f 8059,.r [83],.r [173],.f 7,.f 5,.f 43,.f 23,.f 13,.f 11,.f 5,.f 7,.v [478039],
   .p 48087,.f 29,.f 5,.f 31,.v [19],.f 7,.p 48105,.f 5,.f 13,.f 41,.f 37,.r [49274881,269],
   .f 5,.f 1597,.f 17,.f 19,.r [11],.f 5,.f 11,.f 7,.f 163,.f 13,.f 5,.f 97,
   .f 769,.f 173,.f 7,.f 5,.v [],.f 11,.f 29,.f 17,.f 5,.f 7,.f 13,.r [57853,28927,113]]
private theorem g15993 : excludedRange 15993 72 :=
  checkedRange 15993 72 d15993 (by decide) (by decide +kernel)
private def d16065 : List HundredTable.Evidence :=
  [.f 43,.f 5,.v [],.s [241] 11,.f 7,.f 59,.f 5,.v [],.d [181] [] 7,.f 71,.p 48225,.f 5,
   .f 17,.r [11],.f 41,.f 11,.f 5,.f 19,.f 7,.f 127,.f 223,.f 5,.f 251,.f 29,
   .f 13,.f 7,.f 5,.f 23,.p 48279,.f 17,.p 48285,.f 5,.f 7,.v [379],.f 53,.r [11],
   .f 5,.f 11,.f 47,.f 7,.r [49474561,8377,59],.f 5,.v [],.f 43,.f 149,.f 1877,.f 5,.v [],
   .f 11,.f 331,.f 13,.f 5,.f 29,.f 7,.f 139,.f 19,.f 5,.f 61,.p 48369,.f 11,
   .f 7,.f 5,.f 199,.f 13,.f 59,.p 24195,.f 5,.f 7,.f 313,.r [43,11],.f 11,.f 5]
private theorem g16065 : excludedRange 16065 72 :=
  checkedRange 16065 72 d16065 (by decide) (by decide +kernel)
private def d16137 : List HundredTable.Evidence :=
  [.f 67,.f 23,.f 7,.f 701,.f 5,.f 2617,.f 83,.r [11],.f 17,.f 5,.p 48441,.f 3851,
   .f 97,.f 37,.f 5,.f 53,.f 7,.f 13,.p 48465,.f 5,.f 11,.f 19,.f 353,.f 7,
   .f 5,.f 17,.r [4877],.f 2971,.r [683],.f 5,.f 7,.f 11,.f 977,.d [49674241,24837121,12418561,477637] [49674241,24837121,12418561,13] 7,.f 5,.f 641,
   .r [71],.f 7,.f 29,.f 5,.f 19,.f 2113,.f 11,.f 13,.f 5,.v [],.f 61,.f 23,
   .v [19],.f 5,.f 31,.f 7,.f 509,.f 11,.f 5,.v [],.f 13,.f 43,.f 7,.f 5,
   .f 47,.f 887,.p 48597,.s [193,97] 7,.f 5,.f 7,.f 2753,.f 29,.f 53,.f 5,.f 23,.f 599]
private theorem g16137 : excludedRange 16137 72 :=
  checkedRange 16137 72 d16137 (by decide) (by decide +kernel)
private def d16209 : List HundredTable.Evidence :=
  [.f 7,.f 4519,.f 5,.f 11,.f 17,.r [3831493,112691],.f 19,.f 5,.f 79,.f 31,.f 13,.p 12165,
   .f 5,.v [],.f 7,.f 37,.r [359],.f 5,.f 173,.f 241,.f 191,.f 7,.f 5,.f 13,
   .f 29,.f 11,.f 3041,.f 5,.f 7,.f 227,.p 48717,.r [1061],.f 5,.v [],.f 41,.f 7,
   .f 11,.f 5,.f 17,.f 2999,.f 31,.r [41],.f 5,.f 883,.f 19,.f 103,.f 3067,.f 5,
   .f 89,.f 7,.f 503,.f 6829,.f 5,.f 29,.p 48789,.f 17,.f 7,.f 5,.f 11,.r [23],
   .f 409,.f 263,.f 5,.f 7,.f 6079,.v [49993729],.p 48825,.f 5]
private theorem g16209 : excludedRange 16209 68 :=
  checkedRange 16209 68 d16209 (by decide) (by decide +kernel)
theorem hundred_million_29_floor {n p : ℕ} (X : Context n) (v : padicValNat 2 (n.factorization 17)=1)
    (pr : p.Prime) (p2 : p≠2) (src : p∣1+29^n.factorization 29) : 100005889≤p := by
  obtain ⟨m,_,cls,low⟩ := (source_floor X.perfect X.repeated (by decide) (by decide) v (by decide : 5%9=5) X.unique).1 p pr p2 src
  have ctx := raw_rules X.perfect X.repeated (by decide) (by decide) v (by decide : 5%9=5) X.unique
  have de := exponent29 X.perfect X.repeated (by decide) (by decide) v (by decide : 5%9=5) X.unique
  by_contra! bad
  let k := (p-1)/6144
  have pp := pr.two_le
  have pk : p=6144*k+1 := by dsimp [k]; omega
  have kmin : 2450≤k := by omega
  have kmax : k<16277 := by omega
  by_cases split0 : k<9219
  · by_cases split1 : k<5837
    · by_cases split2 : k<4179
      · by_cases split3 : k<3243
        · by_cases split4 : k<2811
          · by_cases split5 : k<2595
            · by_cases split6 : k<2451
              · have eqp : p=15052801 := by omega
                exact early29_forbidden X v 15052801 (by decide) (eqp ▸ src)
              · by_cases split7 : k<2523
                · exact g2451 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g2523 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<2667
              · exact g2595 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<2739
                · exact g2667 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g2739 ctx pr p2 m de src pk (by omega) (by omega)
          · by_cases split5 : k<3027
            · by_cases split6 : k<2883
              · exact g2811 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<2955
                · exact g2883 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g2955 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<3099
              · exact g3027 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<3171
                · exact g3099 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g3171 ctx pr p2 m de src pk (by omega) (by omega)
        · by_cases split4 : k<3675
          · by_cases split5 : k<3459
            · by_cases split6 : k<3315
              · exact g3243 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<3387
                · exact g3315 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g3387 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<3531
              · exact g3459 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<3603
                · exact g3531 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g3603 ctx pr p2 m de src pk (by omega) (by omega)
          · by_cases split5 : k<3891
            · by_cases split6 : k<3747
              · exact g3675 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<3819
                · exact g3747 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g3819 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<4035
              · by_cases split7 : k<3963
                · exact g3891 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g3963 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<4107
                · exact g4035 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g4107 ctx pr p2 m de src pk (by omega) (by omega)
      · by_cases split3 : k<4901
        · by_cases split4 : k<4611
          · by_cases split5 : k<4395
            · by_cases split6 : k<4251
              · exact g4179 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<4323
                · exact g4251 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g4323 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<4467
              · exact g4395 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<4539
                · exact g4467 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g4539 ctx pr p2 m de src pk (by omega) (by omega)
          · by_cases split5 : k<4827
            · by_cases split6 : k<4683
              · exact g4611 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<4755
                · exact g4683 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g4755 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<4899
              · exact g4827 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<4900
                · exact g4899 ctx pr p2 m de src pk (by omega) (by omega)
                · have eqp : p=30105601 := by omega
                  exact early29_forbidden X v 30105601 (by decide) (eqp ▸ src)
        · by_cases split4 : k<5333
          · by_cases split5 : k<5117
            · by_cases split6 : k<4973
              · exact g4901 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<5045
                · exact g4973 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g5045 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<5189
              · exact g5117 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<5261
                · exact g5189 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g5261 ctx pr p2 m de src pk (by omega) (by omega)
          · by_cases split5 : k<5549
            · by_cases split6 : k<5405
              · exact g5333 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<5477
                · exact g5405 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g5477 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<5693
              · by_cases split7 : k<5621
                · exact g5549 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g5621 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<5765
                · exact g5693 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g5765 ctx pr p2 m de src pk (by omega) (by omega)
    · by_cases split2 : k<7637
      · by_cases split3 : k<6701
        · by_cases split4 : k<6269
          · by_cases split5 : k<6053
            · by_cases split6 : k<5909
              · exact g5837 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<5981
                · exact g5909 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g5981 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<6125
              · exact g6053 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<6197
                · exact g6125 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g6197 ctx pr p2 m de src pk (by omega) (by omega)
          · by_cases split5 : k<6485
            · by_cases split6 : k<6341
              · exact g6269 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<6413
                · exact g6341 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g6413 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<6557
              · exact g6485 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<6629
                · exact g6557 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g6629 ctx pr p2 m de src pk (by omega) (by omega)
        · by_cases split4 : k<7133
          · by_cases split5 : k<6917
            · by_cases split6 : k<6773
              · exact g6701 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<6845
                · exact g6773 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g6845 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<6989
              · exact g6917 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<7061
                · exact g6989 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g7061 ctx pr p2 m de src pk (by omega) (by omega)
          · by_cases split5 : k<7349
            · by_cases split6 : k<7205
              · exact g7133 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<7277
                · exact g7205 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g7277 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<7493
              · by_cases split7 : k<7421
                · exact g7349 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g7421 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<7565
                · exact g7493 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g7565 ctx pr p2 m de src pk (by omega) (by omega)
      · by_cases split3 : k<8501
        · by_cases split4 : k<8069
          · by_cases split5 : k<7853
            · by_cases split6 : k<7709
              · exact g7637 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<7781
                · exact g7709 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g7781 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<7925
              · exact g7853 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<7997
                · exact g7925 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g7997 ctx pr p2 m de src pk (by omega) (by omega)
          · by_cases split5 : k<8285
            · by_cases split6 : k<8141
              · exact g8069 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<8213
                · exact g8141 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g8213 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<8357
              · exact g8285 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<8429
                · exact g8357 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g8429 ctx pr p2 m de src pk (by omega) (by omega)
        · by_cases split4 : k<8856
          · by_cases split5 : k<8717
            · by_cases split6 : k<8573
              · exact g8501 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<8645
                · exact g8573 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g8645 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<8789
              · exact g8717 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<8855
                · exact g8789 ctx pr p2 m de src pk (by omega) (by omega)
                · have eqp : p=54405121 := by omega
                  exact early29_forbidden X v 54405121 (by decide) (eqp ▸ src)
          · by_cases split5 : k<9072
            · by_cases split6 : k<8928
              · exact g8856 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<9000
                · exact g8928 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g9000 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<9216
              · by_cases split7 : k<9144
                · exact g9072 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g9144 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<9218
                · exact g9216 ctx pr p2 m de src pk (by omega) (by omega)
                · have eqp : p=56635393 := by omega
                  exact early29_forbidden X v 56635393 (by decide) (eqp ▸ src)
  · by_cases split1 : k<12681
    · by_cases split2 : k<10881
      · by_cases split3 : k<9945
        · by_cases split4 : k<9651
          · by_cases split5 : k<9435
            · by_cases split6 : k<9291
              · exact g9219 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<9363
                · exact g9291 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g9363 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<9507
              · exact g9435 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<9579
                · exact g9507 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g9579 ctx pr p2 m de src pk (by omega) (by omega)
          · by_cases split5 : k<9800
            · by_cases split6 : k<9723
              · exact g9651 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<9795
                · exact g9723 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g9795 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<9801
              · have eqp : p=60211201 := by omega
                exact early29_forbidden X v 60211201 (by decide) (eqp ▸ src)
              · by_cases split7 : k<9873
                · exact g9801 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g9873 ctx pr p2 m de src pk (by omega) (by omega)
        · by_cases split4 : k<10377
          · by_cases split5 : k<10161
            · by_cases split6 : k<10017
              · exact g9945 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<10089
                · exact g10017 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g10089 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<10233
              · exact g10161 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<10305
                · exact g10233 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g10305 ctx pr p2 m de src pk (by omega) (by omega)
          · by_cases split5 : k<10593
            · by_cases split6 : k<10449
              · exact g10377 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<10521
                · exact g10449 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g10521 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<10737
              · by_cases split7 : k<10665
                · exact g10593 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g10665 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<10809
                · exact g10737 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g10809 ctx pr p2 m de src pk (by omega) (by omega)
      · by_cases split3 : k<11745
        · by_cases split4 : k<11313
          · by_cases split5 : k<11097
            · by_cases split6 : k<10953
              · exact g10881 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<11025
                · exact g10953 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g11025 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<11169
              · exact g11097 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<11241
                · exact g11169 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g11241 ctx pr p2 m de src pk (by omega) (by omega)
          · by_cases split5 : k<11529
            · by_cases split6 : k<11385
              · exact g11313 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<11457
                · exact g11385 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g11457 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<11601
              · exact g11529 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<11673
                · exact g11601 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g11673 ctx pr p2 m de src pk (by omega) (by omega)
        · by_cases split4 : k<12177
          · by_cases split5 : k<11961
            · by_cases split6 : k<11817
              · exact g11745 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<11889
                · exact g11817 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g11889 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<12033
              · exact g11961 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<12105
                · exact g12033 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g12105 ctx pr p2 m de src pk (by omega) (by omega)
          · by_cases split5 : k<12393
            · by_cases split6 : k<12249
              · exact g12177 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<12321
                · exact g12249 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g12321 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<12537
              · by_cases split7 : k<12465
                · exact g12393 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g12465 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<12609
                · exact g12537 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g12609 ctx pr p2 m de src pk (by omega) (by omega)
    · by_cases split2 : k<14481
      · by_cases split3 : k<13545
        · by_cases split4 : k<13113
          · by_cases split5 : k<12897
            · by_cases split6 : k<12753
              · exact g12681 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<12825
                · exact g12753 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g12825 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<12969
              · exact g12897 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<13041
                · exact g12969 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g13041 ctx pr p2 m de src pk (by omega) (by omega)
          · by_cases split5 : k<13329
            · by_cases split6 : k<13185
              · exact g13113 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<13257
                · exact g13185 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g13257 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<13401
              · exact g13329 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<13473
                · exact g13401 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g13473 ctx pr p2 m de src pk (by omega) (by omega)
        · by_cases split4 : k<13977
          · by_cases split5 : k<13761
            · by_cases split6 : k<13617
              · exact g13545 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<13689
                · exact g13617 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g13689 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<13833
              · exact g13761 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<13905
                · exact g13833 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g13905 ctx pr p2 m de src pk (by omega) (by omega)
          · by_cases split5 : k<14193
            · by_cases split6 : k<14049
              · exact g13977 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<14121
                · exact g14049 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g14121 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<14337
              · by_cases split7 : k<14265
                · exact g14193 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g14265 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<14409
                · exact g14337 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g14409 ctx pr p2 m de src pk (by omega) (by omega)
      · by_cases split3 : k<15345
        · by_cases split4 : k<14913
          · by_cases split5 : k<14697
            · by_cases split6 : k<14553
              · exact g14481 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<14625
                · exact g14553 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g14625 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<14769
              · exact g14697 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<14841
                · exact g14769 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g14841 ctx pr p2 m de src pk (by omega) (by omega)
          · by_cases split5 : k<15129
            · by_cases split6 : k<14985
              · exact g14913 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<15057
                · exact g14985 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g15057 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<15201
              · exact g15129 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<15273
                · exact g15201 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g15273 ctx pr p2 m de src pk (by omega) (by omega)
        · by_cases split4 : k<15777
          · by_cases split5 : k<15561
            · by_cases split6 : k<15417
              · exact g15345 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<15489
                · exact g15417 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g15489 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<15633
              · exact g15561 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<15705
                · exact g15633 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g15705 ctx pr p2 m de src pk (by omega) (by omega)
          · by_cases split5 : k<15993
            · by_cases split6 : k<15849
              · exact g15777 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<15921
                · exact g15849 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g15921 ctx pr p2 m de src pk (by omega) (by omega)
            · by_cases split6 : k<16137
              · by_cases split7 : k<16065
                · exact g15993 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g16065 ctx pr p2 m de src pk (by omega) (by omega)
              · by_cases split7 : k<16209
                · exact g16137 ctx pr p2 m de src pk (by omega) (by omega)
                · exact g16209 ctx pr p2 m de src pk (by omega) (by omega)


end OMA.Fresh0510.NoThirteenOrders

/- The 29-source has a prime of pure 2-power order in the least possible 2-adic class. -/
namespace OMA.Fresh0510.NoThirteenOrders
open OMA.Fixed1729

private theorem power_decomposition (s : ℕ) : ∃k : ℕ, 29^(2^s)=1+2^(s+2)*(2*k+1) := by
  induction s with
  | zero => exact ⟨3,by decide⟩
  | succ s ih =>
    obtain ⟨k,eq⟩ := ih
    refine ⟨k+2^s*(2*k+1)^2,?_⟩
    rw [pow_succ (2:ℕ) s,pow_mul,pow_two,eq]
    simp only [pow_succ]
    ring

private theorem product_one {d : ℕ} (l : List ℕ) (all : ∀p∈l, p≡1 [MOD d]) :
    l.prod≡1 [MOD d] := by
  induction l with
  | nil => exact Nat.ModEq.refl _
  | cons x xs ih =>
    simpa using (all x (by simp)).mul (ih (fun _ m => all _ (by simp [m])))

private theorem pure_order {r s : ℕ} (pp : r.Prime) (odd : r≠2) (source : r∣1+29^(2^s)) :
    orderOf (29:ZMod r)=2^(s+1) ∧ 2^(s+1)∣r-1 := by
  let : Fact r.Prime := ⟨pp⟩
  have n2 : (2:ZMod r)≠0 := by
    have nd : ¬r∣2 := fun d => odd ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d)
    simpa using (mt ((ZMod.natCast_eq_zero_iff 2 r).mp) nd)
  have neg : (29:ZMod r)^(2^s) = -1 := by
    have w := (ZMod.natCast_eq_zero_iff _ _).mpr source
    push_cast at w
    exact eq_neg_of_add_eq_zero_right w
  have nz : (29:ZMod r)≠0 := by
    intro z
    rw [z,zero_pow (by positivity : 2^s≠0)] at neg
    exact one_ne_zero (by linear_combination neg)
  let o := orderOf (29:ZMod r)
  have dv : o∣2^(s+1) := orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_succ,pow_mul,neg];norm_num)
  have no : ¬o∣2^s := by
    intro d
    have h := (orderOf_dvd_iff_pow_eq_one.mp d).symm.trans neg
    exact n2 (by linear_combination h)
  obtain ⟨k,low,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dv
  have eqk : k=s+1 := by
    by_contra! ne
    apply no
    rw [hk]
    exact pow_dvd_pow 2 (show k ≤ s by omega)
  have order : orderOf (29:ZMod r)=2^(s+1) := hk.trans (congrArg (2^·) eqk)
  exact ⟨order,order ▸ ZMod.orderOf_dvd_card_sub_one nz⟩

theorem pure_prime_exact_class (s : ℕ) :
    ∃r : ℕ, r.Prime ∧ r≠2 ∧ r∣29^(2^s)+1 ∧ orderOf (29:ZMod r)=2^(s+1) ∧
      padicValNat 2 (r-1)=s+1 := by
  obtain ⟨k,hk⟩ := power_decomposition s
  let A := 2^(s+1)
  let M := 1+A*(2*k+1)
  have A1 : 1<A := by dsimp [A];exact one_lt_pow₀ (by decide) (by omega)
  have split : 29^(2^s)+1=2*M := by rw [hk];dsimp [A,M];rw [show s+2=(s+1)+1 by omega,pow_succ];ring
  have nm : M≠0 := by dsimp [M];omega
  have oddM : M%2=1 := by
    have eq : M=1+2*((2^s)*(2*k+1)) := by dsimp [M,A];rw [pow_succ];ring
    rw [eq]
    omega
  have fails : ¬M≡1 [MOD 2*A] := by
    change M%(2*A)≠1%(2*A)
    have eq : M=(1+A)+(2*A)*k := by dsimp [M];ring
    rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : 1+A<2*A),
      Nat.mod_eq_of_lt (by omega : 1<2*A)]
    omega
  obtain ⟨r,prime,dvd,off⟩ : ∃r : ℕ,r.Prime ∧ r∣M ∧ ¬r≡1 [MOD 2*A] := by
    by_contra! all
    apply fails
    have congr := product_one (d:=2*A) M.primeFactorsList (fun p m =>
      all p (Nat.prime_of_mem_primeFactorsList m) (Nat.dvd_of_mem_primeFactorsList m))
    rwa [Nat.prod_primeFactorsList nm] at congr
  have r2 : r≠2 := by rintro rfl;omega
  have whole : r∣29^(2^s)+1 := by rw [split];exact dvd.trans (dvd_mul_left _ _)
  obtain ⟨order,div⟩ := pure_order prime r2 (by simpa only [Nat.add_comm 1] using whole)
  refine ⟨r,prime,r2,whole,order,?_⟩
  have nonzero : r-1≠0 := by have p := prime.two_le;omega
  have small := (padicValNat_dvd_iff_le (p:=2) nonzero).mp div
  have big : ¬2^(s+2)∣r-1 := by
    rintro ⟨t,dt⟩
    apply off
    have ae : 2^(s+2)=2*A := by dsimp [A];rw [pow_succ (2:ℕ) (s+1),Nat.mul_comm]
    rw [ae] at dt
    have r1 := prime.two_le
    have eq : r=1+2*A*t := by omega
    change r%(2*A)=1%(2*A)
    rw [eq,Nat.add_mul_mod_self_left]
  have high := mt (padicValNat_dvd_iff_le (p:=2) (n:=s+2) nonzero).mpr big
  omega

theorem actual_pure_class {n : ℕ} (X : Context n) (v : padicValNat 2 (n.factorization 17)=1) :
    let e:=n.factorization 29
    let s:=padicValNat 2 e
    ∃r∈n.primeFactors, r%3=1 ∧ r∣1+29^e ∧ orderOf (29:ZMod r)=2^(s+1) ∧
      padicValNat 2 (r-1)=s+1 := by
  intro e s
  obtain ⟨r,pr,r2,half,ord,val⟩ := pure_prime_exact_class s
  have e0 : e≠0 := by
    have inside := (X.repeated 29).mp (by decide)
    have low := (Nat.Prime.pow_dvd_iff_le_factorization inside.1 X.perfect.2.ne').mp inside.2.2
    dsimp [e];omega
  have src : r∣1+29^e := in_phase (residue_of_val e0 (rfl : padicValNat 2 e=s)) half
  have all := (source_floor X.perfect X.repeated (by decide) (by decide) v (by decide : 5%9=5) X.unique).1 r pr r2 src
  obtain ⟨m,_,class3,_⟩ := all
  have two := pr.two_le
  exact ⟨r,m,by omega,src,ord,val⟩

end OMA.Fresh0510.NoThirteenOrders

/- Source bounds for the fixed 17/29 case, with the supplier of 7 when 13 divides the number. -/
namespace OMA.Fresh0510.NoThirteenOrders
open OMA.Fixed1729

private theorem forced_third {e s : ℕ} (nz : e≠0) (v : padicValNat 2 e=s) (three : 3∣e) :
    ∃k : ℕ, e=(2^s*3)*(2*k+1) := by
  have dp := (padicValNat_dvd_iff_le (p:=2) nz).mpr v.ge
  have cp : (2^s).Coprime 3 := (by decide : Nat.Coprime 2 3).pow_left s
  obtain ⟨t,ht⟩ := cp.mul_dvd_of_dvd_of_dvd dp three
  have odd : Odd t := by
    rw [Nat.odd_iff]
    by_contra! nt
    have twice : t=2*(t/2) := by omega
    have high : 2^(s+1)∣e := ⟨3*(t/2),by
      calc e = (2^s*3)*(2*(t/2)) := ht.trans (congrArg ((2^s*3)*·) twice)
           _ = 2^(s+1)*(3*(t/2)) := by rw [pow_succ];ring⟩
    have bad := (padicValNat_dvd_iff_le (p:=2) nz).mp high
    omega
  obtain ⟨k,hk⟩ := odd
  exact ⟨k,by rw [ht,hk]⟩

private theorem third_gate {n : ℕ} (X : Context n) (v : padicValNat 2 (n.factorization 17)=1)
    (de : 1024∣n.factorization 29) (three : 3∣n.factorization 29) : 524288∣n.factorization 29 := by
  let e:=n.factorization 29
  change 524288∣e
  by_cases nz : e=0
  · rw [nz];exact dvd_zero _
  let t:=padicValNat 2 e
  have low : 10≤t := (padicValNat_dvd_iff_le (p:=2) nz).mp (show 2^10∣e from de)
  apply (padicValNat_dvd_iff_le (p:=2) (n:=19) nz).mpr
  by_contra! small
  obtain ⟨k,eq⟩ := forced_third nz (s:=t) rfl three
  have incompatible (s p : ℕ) (h : t=s) (pr : p.Prime) (p2 : p≠2) (lt : p<100005889)
      (cap : 2^s*3<2^32) (power : Fixed1729Pow.modPow p 29 32 (2^s*3)=p-1) : False := by
    have base := finite_power pr.pos cap power
    have odd : Odd (2*k+1) := ⟨k,rfl⟩
    have hit : p∣1+29^e := by
      rw [eq,h,pow_mul,Nat.add_comm 1]
      exact base.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (29^(2^s*3)) 1)
    exact (Nat.not_le_of_lt lt) (hundred_million_29_floor X v pr p2 hit)
  have parts : t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 ∨ t=18 := by
    change t<19 at small;omega
  rcases parts with h|h|h|h|h|h|h|h|h
  · exact incompatible 10 12289 h (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact dyadic29_exponents X v _ (by decide : 11∈dyadic29Cuts) h
  · exact incompatible 12 3072001 h (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact dyadic29_exponents X v _ (by decide : 13∈dyadic29Cuts) h
  · exact incompatible 14 1179649 h (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact dyadic29_exponents X v _ (by decide : 15∈dyadic29Cuts) h
  · exact dyadic29_exponents X v _ (by decide : 16∈dyadic29Cuts) h
  · exact dyadic29_exponents X v _ (by decide : 17∈dyadic29Cuts) h
  · exact incompatible 18 28311553 h (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem thirteen_supplier {n : ℕ} (X : Context n) (d : 13∣n) :
    7∣n ∧ ¬223∣n ∧ (∀p∈n.primeFactors, 7∣1+p^n.factorization p → p=13) := by
  have m : 13∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,d,X.perfect.2.ne'⟩
  have used : Signal n 13 7 := X.shift m (by decide) (by decide)
  have seven := source_mem X.perfect used.1 (by decide : Nat.Prime 7) (by decide) used.2
  have only (p : ℕ) (pm : p∈n.primeFactors) (hit : 7∣1+p^n.factorization p) : p=13 := by
    by_contra neq
    exact X.collision ⟨pm,hit⟩ used neq (by decide) (by decide)
  refine ⟨(Nat.mem_primeFactors.mp seven).2.1,?_,only⟩
  intro d223
  have m223 : 223∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,d223,X.perfect.2.ne'⟩
  have other : Signal n 223 7 := X.shift m223 (by decide) (by decide)
  exact (by decide : 223≠13) (only _ m223 other.2)

end OMA.Fresh0510.NoThirteenOrders

open OMA.Fresh0510.NoThirteenOrders

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro n _a _s e t perfect repeated _three _ha phase div29 _five unique _a5 _bCuts _roots _indices
  let X : Context n := ⟨perfect,repeated,unique⟩
  have lower (p : ℕ) (pr : p.Prime) (p2 : p≠2) (src : p∣1+29^e) : 100005889≤p :=
    hundred_million_29_floor X phase pr p2 src
  refine ⟨⟨lower,?_,?_,third_gate X phase div29⟩,thirteen_supplier X⟩
  · obtain ⟨r,m,cls,src,ord,hv⟩ := actual_pure_class X phase
    exact ⟨r,m,lower r (Nat.mem_primeFactors.mp m).1 (by omega) src,cls,src,ord,hv⟩
  · intro member
    exact dyadic29_exponents X phase t member rfl
