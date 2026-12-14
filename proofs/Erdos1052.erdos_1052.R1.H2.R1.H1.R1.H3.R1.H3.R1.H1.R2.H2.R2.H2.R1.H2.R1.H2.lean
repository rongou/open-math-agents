import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H2_R1
-- Credit: @RGerhardt-Pressmind

/-! The two possible suppliers of 61 are determined by the exact source balance and rational path bounds. The modular primality checker adapts the Lucas certificates of @MatriX- (PR #42675). The geometric root estimate uses the earlier Weight257Roots proof. -/

section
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
end

section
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
end

section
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
end

section
namespace OMA.Fixed1729
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_pow_dvd_of_odd_mul prod_eq_two_mul exists_prime_mod3 two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq dvd_two_mul_of_src le_fact_of_sq pmod_two_even)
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
end OMA.Fixed1729
end

section
namespace OMA.Fixed1729
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq)
theorem lift_index {p b d t : ℕ} (pp : p.Prime) (p2 : p≠2)
    (ot : Odd t) (dp : 0<d) (hit : p∣b^d+1) (base : ¬p∣b^d)
    (once : padicValNat p (b^d+1)=1) (ind : ¬p∣d) :
    padicValNat p (1+b^(d*t))=1+padicValNat p (d*t) := by
  let : Fact p.Prime := ⟨pp⟩
  have lte := padicValNat.pow_add_pow (pp.odd_of_ne_two p2) hit base ot
  rw [pow_mul,add_comm 1,padicValNat.mul dp.ne' ot.pos.ne',padicValNat.eq_zero_of_not_dvd ind,zero_add]
  simpa only [one_pow,once] using lte
end OMA.Fixed1729
end

section
namespace OMA.Fixed1729
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul one_add_pow_dvd_of_odd_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos)
theorem index_exclusions {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q)
    (ha : padicValNat 2 n%8=4) :
    ¬17∣n.factorization 2 ∧ ¬29∣n.factorization 17 := by
  obtain ⟨pair,rfl,_,_,_,_,_⟩ := support h spec card m17 v q9 uq
  have die (p : ℕ) (m : p∈n.primeFactors) (off : p∉({2,5,17,29}:Finset ℕ)) (red : p%3=2) : False := by
    have one := simple h spec pair m (by rintro rfl; exact off (by decide))
      (by rintro rfl; exact off (by decide)) (by rintro rfl; exact off (by decide))
    have e := uq p m red (by rw [one])
    exact off (e ▸ (by decide : (5:ℕ)∈({2,5,17,29}:Finset ℕ)))
  have pf2 : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have pf17 : 17∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans ((spec 17).mp m17).2.2,h.2.ne'⟩
  have ph := phase17 h spec m17 v
  rw [←fact2_eq] at ha
  constructor
  · intro d
    have lift : 1+2^68∣1+2^n.factorization 2 := one_add_pow_dvd_of_odd_mul (by omega)
    exact die 354689 (source_mem h pf2 (by norm_num) (by decide)
      ((by decide +kernel : 354689∣1+2^68).trans lift)) (by decide) (by decide)
  · intro d
    have lift : 1+17^58∣1+17^n.factorization 17 := one_add_pow_dvd_of_odd_mul (by omega)
    exact die 4908077 (source_mem h pf17 (by norm_num) (by decide)
      ((by decide +kernel : 4908077∣1+17^58).trans lift)) (by decide) (by decide)
theorem exact_ledger {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q)
    (ha : padicValNat 2 n%8=4) :
    (1+2^n.factorization 2).factorization 17=1 ∧
    (1+17^n.factorization 17).factorization 29=1 ∧
    (∑r∈n.primeFactors\{2,17,29},(r+1).factorization 17)=n.factorization 17-1 ∧
    (∑r∈n.primeFactors\{2,17,29},(r+1).factorization 29)=n.factorization 29-1 ∧
    1023≤∑r∈n.primeFactors\{2,17,29},(r+1).factorization 29 := by
  have d := exponent29 h spec card m17 v q9 uq
  obtain ⟨za,zb⟩ := index_exclusions h spec card m17 v q9 uq ha
  obtain ⟨pair,_,p29,_,_,_,_⟩ := support h spec card m17 v q9 uq
  have pf2 : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have pf17 : 17∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans ((spec 17).mp m17).2.2,h.2.ne'⟩
  have sub : ({2,17,29}:Finset ℕ)⊆n.primeFactors := by
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl <;> assumption
  rw [←fact2_eq] at ha
  have ph := phase17 h spec m17 v
  have ae : n.factorization 2=4*(2*(n.factorization 2/8)+1) := by omega
  have be : n.factorization 17=2*(2*(n.factorization 17/4)+1) := by omega
  have A := lift_index (b:=2) (d:=4) (by decide : Nat.Prime 17) (by decide)
    (show Odd (2*(n.factorization 2/8)+1) from ⟨_,rfl⟩) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide)
  have B := lift_index (b:=17) (d:=2) (by decide : Nat.Prime 29) (by decide)
    (show Odd (2*(n.factorization 17/4)+1) from ⟨_,rfl⟩) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide)
  rw [←ae,padicValNat.eq_zero_of_not_dvd za,add_zero] at A
  rw [←be,padicValNat.eq_zero_of_not_dvd zb,add_zero] at B
  have a17 : (1+2^n.factorization 2).factorization 17=1 :=
    (Nat.factorization_def _ (by decide : Nat.Prime 17)).trans A
  have b29 : (1+17^n.factorization 17).factorization 29=1 :=
    (Nat.factorization_def _ (by decide : Nat.Prime 29)).trans B
  have rest (c : ℕ) (nz : ¬c∣2) :
      (∑r∈n.primeFactors\{2,17,29},(r+1).factorization c)+
      ((1+2^n.factorization 2).factorization c+
      (1+17^n.factorization 17).factorization c+
      (1+29^n.factorization 29).factorization c)=n.factorization c := by
    let f (r : ℕ) := (1+r^n.factorization r).factorization c
    have vals := congrArg (fun z : ℕ => z.factorization c) (prod_eq_two_mul h)
    change (∏r∈n.primeFactors,(1+r^n.factorization r)).factorization c=(2*n).factorization c at vals
    rw [Nat.factorization_prod_apply (fun i _ => by positivity),Nat.factorization_mul (by decide) h.2.ne',
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nz,zero_add] at vals
    change ∑r∈n.primeFactors,f r=n.factorization c at vals
    rw [←Finset.sum_sdiff sub] at vals
    have left : (∑r∈n.primeFactors\{2,17,29},f r) =
        ∑r∈n.primeFactors\{2,17,29},(r+1).factorization c := by
      apply Finset.sum_congr rfl
      intro r hr
      obtain ⟨mr,o⟩ := Finset.mem_sdiff.mp hr
      have one := simple h spec pair mr (by rintro rfl; exact o (by decide))
        (by rintro rfl; exact o (by decide)) (by rintro rfl; exact o (by decide))
      simp [f,one,add_comm]
    rw [left,Finset.sum_insert (by decide : (2:ℕ)∉({17,29}:Finset ℕ)),
      Finset.sum_insert (by decide : (17:ℕ)∉({29}:Finset ℕ)),Finset.sum_singleton] at vals
    simpa only [f,add_assoc] using vals
  have zA := Nat.factorization_eq_zero_of_not_dvd (no29binary ha)
  have zC := Nat.factorization_eq_zero_of_not_dvd (no17source29 ((by decide : 16∣1024).trans d))
  have self (p : ℕ) (m : p∈n.primeFactors) : (1+p^n.factorization p).factorization p=0 := by
    have pos := fact_pos m
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun dv => (Nat.prime_of_mem_primeFactors m).not_dvd_one
      ((Nat.dvd_add_iff_left (dvd_pow_self p (by omega))).mpr dv)
  have r17 := rest 17 (by decide)
  have r29 := rest 29 (by decide)
  rw [a17,self 17 pf17,zC] at r17
  rw [zA,b29,self 29 p29] at r29
  have large := Nat.le_of_dvd (fact_pos p29) d
  exact ⟨a17,b29,by omega,by omega,by omega⟩
end OMA.Fixed1729
end

section
namespace OMA.Fixed1729
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos)
end OMA.Fixed1729
end

section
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
end

section
namespace OMA.Fixed1729.Catalog
open OMA.Fixed1729Lucas
private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p223 : Nat.Prime 223 := by norm_num
end OMA.Fixed1729.Catalog
end

section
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
end OMA.Fixed1729
end

section
namespace OMA.Fixed1729.Weights
open Finset
def beta (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)
def deficit (p : ℕ) : ℚ := 2/((p : ℚ)+1)
private theorem product_of_complements {ι : Type*} (s : Finset ι) (w : ι → ℚ)
    (hw : ∀ i∈s, 0≤w i ∧ w i≤1) :
    1-(∑ i∈s,w i) ≤ ∏ i∈s,(1-w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have wa := hw a (by simp)
    have ws (i) (hi : i∈s) := hw i (mem_insert_of_mem hi)
    have nonneg : 0 ≤ ∑ i∈s, w i := sum_nonneg fun i hi => (ws i hi).1
    rw [sum_insert ha,prod_insert ha]
    calc
      _ ≤ (1-w a)*(1-∑ i∈s,w i) := by nlinarith [mul_nonneg wa.1 nonneg]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih ws) (sub_nonneg.mpr wa.2)
theorem product_bound (s : Finset ℕ) {b : ℚ} (h : ∀p∈s,2≤p)
    (hb : b<1) (sum_bound : ∑ p∈s,deficit p ≤ b) :
    ∏ p∈s,beta p ≤ 1/(1-b) := by
  have hp (p : ℕ) (m : p∈s) : (2:ℚ) ≤ p := by exact_mod_cast h p m
  have wd (p : ℕ) (m : p∈s) : 0≤deficit p ∧ deficit p≤1 := by
    have := hp p m
    constructor
    · unfold deficit; positivity
    · unfold deficit
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
  have comp := product_of_complements s deficit wd
  have bridge : ∏ p∈s,beta p = (∏ p∈s,(1-deficit p))⁻¹ := by
    rw [← prod_inv_distrib]
    apply prod_congr rfl
    intro p m
    have := hp p m
    unfold beta deficit
    have eqn : 1-2/((p:ℚ)+1) = ((p:ℚ)-1)/((p:ℚ)+1) := by
      field_simp
      ring
    rw [eqn,inv_div]
  rw [bridge, ← one_div]
  exact one_div_le_one_div_of_le (sub_pos.mpr hb) ((sub_le_sub_left sum_bound 1).trans comp)
theorem sum_powers (s : Finset ℕ) (m : ℕ) {x : ℚ}
    (hx : 0≤x) (h1 : x<1) (hm : ∀k∈s,m≤k) :
    ∑ k∈s,x^k ≤ x^m / (1-x) := by
  let n := s.sup id + 1
  have sub : s ⊆ Ico m n := by
    intro k hk
    have bound : k ≤ s.sup id := le_sup (f:=id) hk
    exact mem_Ico.mpr ⟨hm k hk,by dsimp [n]; omega⟩
  exact (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => pow_nonneg hx i).trans
    (geom_sum_Ico_le_of_lt_one hx h1)
private theorem mersenne_sum (s : Finset ℕ) (pr : ∀p∈s,p.Prime)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k) (low : ∀p∈s,31≤p) :
    ∑ p∈s,deficit p ≤ 41/512 := by
  classical
  have ex (p : ℕ) : ∃ k : ℕ, p∈s → p+1=2^k := by
    by_cases hp : p∈s
    · obtain ⟨k,hk⟩ := repr p hp
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq heq
    have ep := hf p hp
    have eq := hf q hq
    rw [heq,← eq] at ep
    omega
  let A := s.image f
  let H := A.filter fun k => 11≤k
  let small : Finset ℕ := {5,7}
  have small_table : ∀ t : Fin 11, 31≤2^t.val-1 → Nat.Prime (2^t.val-1) →
      t.val=5 ∨ t.val=7 := by decide +kernel
  have subset : A ⊆ small ∪ H := by
    intro k hk
    by_cases high : 11≤k
    · exact mem_union_right _ (mem_filter.mpr ⟨hk,high⟩)
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    have ep := hf p hp
    have sub : 2^f p-1=p := by omega
    have small7 := small_table ⟨f p,by omega⟩ (sub ▸ low p hp) (sub ▸ pr p hp)
    exact mem_union_left _ (by simpa [small] using small7)
  have dis : Disjoint small H := by
    apply disjoint_left.mpr
    intro k lo hi
    have := (mem_filter.mp hi).2
    simp only [small,mem_insert,mem_singleton] at lo
    omega
  have tailBound := sum_powers H 11 (x:=(1/2:ℚ)) (by norm_num) (by norm_num)
      (fun k hk => (mem_filter.mp hk).2)
  have small_sum : (∑ k∈small,(1/2:ℚ)^k)=5/128 := by decide +kernel
  have total := sum_le_sum_of_subset_of_nonneg (f:=fun k => (1/2:ℚ)^k) subset (by intros; positivity)
  rw [sum_union dis,small_sum] at total
  norm_num at tailBound
  have conv : (∑ p∈s,deficit p) = 2*∑ k∈A,(1/2:ℚ)^k := by
    rw [mul_sum, sum_image inj]
    apply sum_congr rfl
    intro p hp
    have ep : (p:ℚ)+1=(2:ℚ)^f p := by exact_mod_cast hf p hp
    rw [deficit,ep]
    simp [div_eq_mul_inv]
  rw [conv]
  linarith
theorem mersenne_bound (s : Finset ℕ) (pr : ∀p∈s,p.Prime)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k) (low : ∀p∈s,31≤p) :
    ∏ p∈s,beta p ≤ 512/471 := by
  have result := product_bound s (fun p hp => (pr p hp).two_le) (b:=(41/512:ℚ)) (by norm_num)
    (mersenne_sum s pr repr low)
  norm_num at result
  exact result
end OMA.Fixed1729.Weights
end

section
namespace OMA.Fixed1729.Weights
open Finset
def cubeWeight (z : ℕ×ℕ×ℕ) : ℚ := 2*((1/2:ℚ)^z.1*((1/17:ℚ)^z.2.1*(1/29:ℚ)^z.2.2))
def rootValue (z : ℕ×ℕ×ℕ) : ℕ := 2^z.1*17^z.2.1*29^z.2.2
def missing : Finset (ℕ×ℕ×ℕ) := {(1,1,0),(3,1,0),(1,0,1),(2,0,1),(3,0,1)}
private theorem box (s : Finset (ℕ×ℕ×ℕ)) (a b c : ℕ)
    (lo : ∀z∈s,a≤z.1 ∧ b≤z.2.1 ∧ c≤z.2.2) :
    ∑z∈s,cubeWeight z ≤ 2*(((1/2:ℚ)^a/(1-1/2))*
      (((1/17:ℚ)^b/(1-1/17))*((1/29:ℚ)^c/(1-1/29)))) := by
  let X := s.image Prod.fst
  let Y := s.image fun z => z.2.1
  let Z := s.image fun z => z.2.2
  have hx := sum_powers X a (x:=(1/2:ℚ)) (by norm_num) (by norm_num) (by
    intro u hu; obtain ⟨z,hz,rfl⟩ := mem_image.mp hu; exact (lo z hz).1)
  have hy := sum_powers Y b (x:=(1/17:ℚ)) (by norm_num) (by norm_num) (by
    intro u hu; obtain ⟨z,hz,rfl⟩ := mem_image.mp hu; exact (lo z hz).2.1)
  have hz := sum_powers Z c (x:=(1/29:ℚ)) (by norm_num) (by norm_num) (by
    intro u hu; obtain ⟨z,hm,rfl⟩ := mem_image.mp hu; exact (lo z hm).2.2)
  have inc : s⊆X ×ˢ (Y ×ˢ Z) := fun z m => Finset.mem_product.mpr ⟨mem_image_of_mem _ m,
    Finset.mem_product.mpr ⟨mem_image_of_mem _ m,mem_image_of_mem _ m⟩⟩
  have bound := sum_le_sum_of_subset_of_nonneg (f:=cubeWeight) inc (by intros; dsimp [cubeWeight]; positivity)
  have eql : ∑z∈X ×ˢ (Y ×ˢ Z),cubeWeight z =
      2*((∑i∈X,(1/2:ℚ)^i)*((∑j∈Y,(1/17:ℚ)^j)*(∑k∈Z,(1/29:ℚ)^k))) := by
    simp only [cubeWeight,sum_product,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (s:=X) (t:=Y)]
    simp_rw [Finset.sum_comm (s:=X) (t:=Z)]
    rw [Finset.sum_comm (s:=Y) (t:=Z)]
  rw [eql] at bound
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul hx _ (by positivity) (by positivity)
  exact mul_le_mul hy hz (by positivity) (by positivity)
private theorem mixed_cube (s : Finset (ℕ×ℕ×ℕ))
    (lo : ∀z∈s,1≤z.1 ∧ (1≤z.2.1 ∨ 1≤z.2.2)) : ∑z∈s,cubeWeight z ≤ 23/112 := by
  have a := box (s.filter (fun (z:ℕ×ℕ×ℕ) => 1≤z.2.1)) 1 1 0 (by
    intro z h; obtain ⟨m,lo'⟩ := mem_filter.mp h; exact ⟨(lo z m).1,lo',Nat.zero_le _⟩)
  have b := box (s.filter (fun (z:ℕ×ℕ×ℕ) => ¬1≤z.2.1)) 1 0 1 (by
    intro z h; obtain ⟨m,lo'⟩ := mem_filter.mp h
    exact ⟨(lo z m).1,Nat.zero_le _,((lo z m).2).resolve_left lo'⟩)
  rw [← Finset.sum_filter_add_sum_filter_not s (fun (z:ℕ×ℕ×ℕ) => 1≤z.2.1)]
  norm_num at a b ⊢
  linarith
private theorem deficit_eq {p : ℕ} {z : ℕ×ℕ×ℕ} (eq : p+1=rootValue z) : deficit p=cubeWeight z := by
  have e : (p:ℚ)+1=(2:ℚ)^z.1*17^z.2.1*29^z.2.2 := by exact_mod_cast eq
  rw [deficit,e,cubeWeight]
  simp [div_eq_mul_inv,mul_assoc,mul_comm]
theorem mixed_product (s : Finset ℕ) (pr : ∀p∈s,p.Prime)
    (shape : ∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=rootValue z ∧ 1≤z.1 ∧ (1≤z.2.1 ∨ 1≤z.2.2)) :
    ∏p∈s,beta p ≤ 55216/51269 := by
  classical
  have ex (p : ℕ) : ∃z : ℕ×ℕ×ℕ,p∈s → p+1=rootValue z ∧ 1≤z.1 ∧ (1≤z.2.1 ∨ 1≤z.2.2) := by
    by_cases m : p∈s
    · obtain ⟨z,h⟩ := shape p m; exact ⟨z,fun _ => h⟩
    · exact ⟨(1,0,0),fun h => (m h).elim⟩
  choose f hf using ex
  let A := s.image f
  have inj : Set.InjOn f (s : Set ℕ) := by
    intro p mp q mq same
    have h1 := (hf p mp).1
    have h2 := (hf q mq).1
    rw [same,←h2] at h1; omega
  have bad : ∀z∈missing,¬(rootValue z-1).Prime := by decide +kernel
  have dis : Disjoint A missing := by
    apply Finset.disjoint_left.mpr; intro z ma mb
    obtain ⟨p,mp,rfl⟩ := mem_image.mp ma
    exact bad _ mb (by rw [←(hf p mp).1,Nat.add_sub_cancel]; exact pr p mp)
  have bound := mixed_cube (A∪missing) (by
    intro z mz
    rcases mem_union.mp mz with inA|inBad
    · obtain ⟨p,mp,rfl⟩ := mem_image.mp inA; exact (hf _ mp).2
    · exact (by decide +kernel : ∀z∈missing,1≤z.1 ∧ (1≤z.2.1 ∨ 1≤z.2.2)) _ inBad)
  rw [sum_union dis,show ∑z∈missing,cubeWeight z=66/493 by decide +kernel] at bound
  have shift : ∑p∈s,deficit p = ∑z∈A,cubeWeight z := by
    rw [show A=s.image f by rfl,sum_image inj]
    exact Finset.sum_congr rfl (fun p mp => deficit_eq (hf p mp).1)
  have sb : ∑p∈s,deficit p ≤ 3947/55216 := by rw [shift];linarith
  have bnd := product_bound s (fun p mp => (pr p mp).two_le) (by norm_num : (3947/55216:ℚ)<1) sb
  norm_num at bnd
  exact bnd
theorem all_products (s : Finset ℕ) (pr : ∀p∈s,p.Prime) (off : ∀p∈s,p≠3 ∧ p≠7)
    (repr : ∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=rootValue z ∧ 1≤z.1) :
    ∏p∈s,beta p ≤ (512/471)*(55216/51269) := by
  classical
  let pure (p : ℕ) := ∃k : ℕ,p+1=2^k
  let M := s.filter pure
  let R := s.filter (fun p => ¬pure p)
  have a := mersenne_bound M (fun p h => pr p (mem_filter.mp h).1)
    (fun _ m => (mem_filter.mp m).2) (by
      intro p m
      obtain ⟨k,eq⟩ := (mem_filter.mp m).2
      by_contra! low
      have lt : k<5 := by
        by_contra! ge
        have h := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ge
        omega
      have sub : 2^k-1=p := by omega
      have tests : ∀i : Fin 5,(2^i.val-1).Prime → 2^i.val-1=3 ∨ 2^i.val-1=7 := by decide +kernel
      have branch := tests ⟨k,lt⟩ (sub ▸ pr _ (mem_filter.mp m).1)
      rw [sub] at branch
      exact branch.elim (off _ (mem_filter.mp m).1).1 (off _ (mem_filter.mp m).1).2)
  have b := mixed_product R (fun p m => pr p (mem_filter.mp m).1) (by
    intro p m
    obtain ⟨ms,neg⟩ := mem_filter.mp m
    obtain ⟨⟨i,j,k⟩,eq,pos⟩ := repr p ms
    refine ⟨(i,j,k),eq,pos,?_⟩
    dsimp
    by_contra! z
    have jz : j=0 := by omega
    have kz : k=0 := by omega
    apply neg
    exact ⟨i,by simpa only [rootValue,jz,kz,pow_zero,mul_one] using eq⟩)
  rw [←prod_filter_mul_prod_filter_not s pure]
  exact mul_le_mul a b (prod_nonneg (fun p m => by
    have t := (pr p (mem_filter.mp m).1).two_le
    have tp : (2:ℚ)≤p := by exact_mod_cast t
    unfold beta; apply div_nonneg (by positivity); linarith)) (by norm_num)
end OMA.Fixed1729.Weights
end

section
namespace OMA.Fixed1729
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_dvd_of_isUnitaryPerfect kernel_balance one_add_pow_dvd_of_odd_mul master_gen one_add_le_B prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq le_fact_of_sq two_src)
private theorem m12Leaf_form {r : ℕ} (pp : r.Prime) (r2 : r≠2)
    (allowed : ∀c : ℕ,c.Prime → c∣r+1 → c∈({2,17,29}:Finset ℕ)) :
    ∃z : ℕ×ℕ×ℕ,r+1=Weights.rootValue z ∧ 1≤z.1 := by
  let M := r+1
  have nz : M≠0 := Nat.succ_ne_zero _
  have sub : M.primeFactors⊆({2,17,29}:Finset ℕ) := fun c mc =>
    allowed c (Nat.prime_of_mem_primeFactors mc) (Nat.dvd_of_mem_primeFactors mc)
  have d : 2∣M := by obtain ⟨k,hk⟩ := pp.odd_of_ne_two r2; exact ⟨k+1,by dsimp [M];omega⟩
  have p2 : 2∈M.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d,nz⟩
  have val : 1≤M.factorization 2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos p2
  have ext : (∏c∈M.primeFactors,c^M.factorization c) =
      ∏c∈({2,17,29}:Finset ℕ),c^M.factorization c := prod_subset sub (by
    intro c _ off
    have notsupport : c∉M.factorization.support := by rwa [Nat.support_factorization]
    rw [Finsupp.notMem_support_iff.mp notsupport,pow_zero])
  refine ⟨(M.factorization 2,M.factorization 17,M.factorization 29),?_,val⟩
  change M=2^M.factorization 2*17^M.factorization 17*29^M.factorization 29
  rw [prod_primeFactors_pow_self nz] at ext
  simpa [mul_assoc] using ext
private theorem m12Kernel_factors {b e c : ℕ} (pp : c.Prime) (dvd : c∣15*17^b*29^e) :
    c∈({3,5,17,29}:Finset ℕ) := by
  rcases pp.dvd_mul.mp dvd with d|d
  · rcases pp.dvd_mul.mp d with v|v
    · rcases pp.dvd_mul.mp (show c∣3*5 from v) with t|t
      · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp t; simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_five).mp t; simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 17)).mp (pp.dvd_of_dvd_pow v); simp [this]
  · have := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 29)).mp (pp.dvd_of_dvd_pow d); simp [this]
theorem seven {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q)
    (ha : padicValNat 2 n%8=4) (three : n.factorization 3=1) : 7∈n.primeFactors := by
  classical
  by_contra no7
  obtain ⟨pair,rfl,p29,p5,five,_,_⟩ := support h spec card m17 v q9 uq
  let N : Finset ℕ := {3,5,17,29}
  let P := (n.primeFactors.erase 2).filter (fun r => r∉N)
  let a := n.factorization 2
  let b := n.factorization 17
  let e := n.factorization 29
  have b2 : 2≤b := ((by decide : Nat.Prime 17).pow_dvd_iff_le_factorization h.2.ne').mp ((spec _).mp m17).2.2
  have e2 : 2≤e := ((by decide : Nat.Prime 29).pow_dvd_iff_le_factorization h.2.ne').mp
    ((spec 29).mp (by simp [pair])).2.2
  have a4 : 4≤a := by dsimp [a]; rw [fact2_eq]; omega
  have p17 : 17∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans ((spec 17).mp m17).2.2,h.2.ne'⟩
  have p3 : 3∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,three]; decide
  have pres : N⊆n.primeFactors := by
    intro p m
    simp only [N,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl <;> assumption
  have pProps (r:ℕ) (m:r∈P) : r∈n.primeFactors ∧ r≠2 ∧ r∉N :=
    ⟨mem_of_mem_erase (mem_filter.mp m).1,ne_of_mem_erase (mem_filter.mp m).1,(mem_filter.mp m).2⟩
  have prime (r:ℕ) (m:r∈P) : r.Prime ∧ r≠2 :=
    ⟨Nat.prime_of_mem_primeFactors (pProps r m).1,(pProps r m).2.1⟩
  have indexOne (r : ℕ) (mr : r∈n.primeFactors) (r2 : r≠2) (off : r∉N) : n.factorization r=1 :=
    simple h spec pair mr r2 (by rintro rfl;exact off (by decide)) (by rintro rfl;exact off (by decide))
  have specN : (n.primeFactors.erase 2).filter (fun r => r∈N)=N := by
    ext r
    simp only [mem_filter,mem_erase]
    exact ⟨And.right,fun m => ⟨⟨by rintro rfl; exact (by decide : (2:ℕ)∉N) m,pres m⟩,m⟩⟩
  have eq := kernel_balance (N:=N) h (two_dvd_of_isUnitaryPerfect h) indexOne
  rw [specN] at eq
  change (2^a+1)*(∏z∈N,(1+z^n.factorization z))*∏p∈P,(p+1) =
    2^(a+1)*(∏z∈N,z^n.factorization z)*∏p∈P,p at eq
  have mtop : ∏z∈N,(1+z^n.factorization z)=24*(1+17^b)*(1+29^e) := by
    simp [N,three,five,b,e];ring
  have mbot : ∏z∈N,z^n.factorization z=15*17^b*29^e := by
    simp [N,three,five,b,e];ring
  rw [mtop,mbot] at eq
  obtain ⟨L,sub,root,lower⟩ := master_gen prime (N:=N) (K:=15*17^b*29^e)
    (fun _ => m12Kernel_factors) (by positivity) eq Weights.beta
    (fun p m => ⟨one_add_le_B (prime p m).1.two_le,le_rfl⟩)
    (fun _ _ _ _ _ _ contra => (contra rfl).elim)
  have fiveSrc : 5∣1+17^n.factorization 17 := (by decide : 5∣1+17^2).trans
    (one_add_pow_dvd_of_odd_mul (phase17 h spec m17 v))
  have free5 (r : ℕ) (mr : r∈P) : ¬5∣r+1 := by
    intro dv
    obtain ⟨m,r2,off⟩ := pProps r mr
    have ne : r≠17 := by rintro rfl;exact off (by decide)
    have sq := two_src h m p17 ne (by rw [indexOne r m r2 off,pow_one,add_comm];exact dv) fiveSrc
    have bound := le_fact_of_sq h.2.ne' (by decide : Nat.Prime 5) (by decide) sq
    omega
  have free3 (r : ℕ) (mr : r∈P) : ¬3∣r+1 := by
    intro dv
    obtain ⟨m,r2,off⟩ := pProps r mr
    have same := uq r m (by omega) (by rw [indexOne r m r2 off])
    exact off (same ▸ (by decide : (5:ℕ)∈N))
  have upper := Weights.all_products L (fun p m => (prime p (sub m)).1) (fun p m =>
    ⟨fun en => (pProps p (sub m)).2.2 (en ▸ (by decide : (3:ℕ)∈N)),fun en => no7 (en ▸ (pProps p (sub m)).1)⟩)
    (fun r mr => m12Leaf_form (prime r (sub mr)).1 (prime r (sub mr)).2 (by
      intro c cp dv
      by_cases c2 : c=2
      · simp [c2]
      have mv := root r mr c cp c2 dv
      simp only [N,mem_insert,mem_singleton] at mv
      rcases mv with rfl|rfl|rfl|rfl
      · exact ((free3 r (sub mr)) dv).elim
      · exact ((free5 r (sub mr)) dv).elim
      · decide
      · decide))
  have ratio : ((24*(1+17^b)*(1+29^e) : ℕ) : ℚ)/(15*17^b*29^e : ℕ) =
      (8/5:ℚ)*(1+1/(17:ℚ)^b)*(1+1/(29:ℚ)^e) := by
    push_cast
    field_simp
    ring
  rw [ratio] at lower
  have aa : 1+1/(2:ℚ)^a≤17/16 := calc
    _ ≤ 1+1/(2:ℚ)^4 := by gcongr; norm_num
    _ = _ := by norm_num
  have bb : 1+1/(17:ℚ)^b≤290/289 := calc
    _ ≤ 1+1/(17:ℚ)^2 := by gcongr; norm_num
    _ = _ := by norm_num
  have ee : 1+1/(29:ℚ)^e≤842/841 := calc
    _ ≤ 1+1/(29:ℚ)^2 := by gcongr; norm_num
    _ = _ := by norm_num
  have bound : (1+1/(2:ℚ)^a)*(8/5*(1+1/(17:ℚ)^b)*(1+1/(29:ℚ)^e))*(∏r∈L,Weights.beta r) ≤
      (17/16)*(8/5*(290/289)*(842/841))*((512/471)*(55216/51269)) := by
    have po : 0≤∏r∈L,Weights.beta r := Finset.prod_nonneg (fun p mp => by
      have q := (prime p (sub mp)).1.two_le
      have qp : (2:ℚ)≤p := by exact_mod_cast q
      unfold Weights.beta; apply div_nonneg (by positivity);linarith)
    gcongr
  linarith
end OMA.Fixed1729
end

section
namespace OMA.Fixed1729
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq)
set_option maxRecDepth 20000 in
theorem no_small_indices {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q)
    (ha : padicValNat 2 n%8=4) :
    ¬3∣n.factorization 2 ∧ ¬3∣n.factorization 17 ∧ ¬5∣n.factorization 2 ∧ ¬11∣n.factorization 17 := by
  have ctx := raw_rules h spec card m17 v q9 uq
  have pf2 : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have pf17 : 17∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans ((spec 17).mp m17).2.2,h.2.ne'⟩
  rw [←fact2_eq] at ha
  have ph := phase17 h spec m17 v
  refine ⟨?_,?_,?_,?_⟩
  · intro d
    have factor : 1+2^12∣1+2^n.factorization 2 := one_add_pow_dvd_of_odd_mul (by omega)
    have m := source_mem h pf2 (by decide : Nat.Prime 241) (by decide)
      ((by decide : 241∣1+2^12).trans factor)
    exact ctx.square _ m (by decide) 11 (by decide) (by decide) (by decide)
  · intro d
    have factor : 1+17^6∣1+17^n.factorization 17 := one_add_pow_dvd_of_odd_mul (by omega)
    have m := source_mem h pf17 (by norm_num : Nat.Prime 83233) (by decide)
      ((by decide : 83233∣1+17^6).trans factor)
    have a := ctx.child _ m (by decide) 41617 (by norm_num) (by decide) (by decide)
    have b := ctx.child _ a (by decide) 20809 (by norm_num) (by decide) (by decide)
    exact ctx.five _ b (by decide) (by decide)
  · intro d
    have factor : 1+2^20∣1+2^n.factorization 2 := one_add_pow_dvd_of_odd_mul (by omega)
    have m := source_mem h pf2 (by norm_num : Nat.Prime 61681) (by decide)
      ((by decide : 61681∣1+2^20).trans factor)
    have a := ctx.child _ m (by decide) 30841 (by norm_num) (by decide) (by decide)
    have b := ctx.child _ a (by decide) 2203 (by norm_num) (by decide) (by decide)
    have c := ctx.child _ b (by decide) 19 (by decide) (by decide) (by decide)
    exact ctx.five _ c (by decide) (by decide)
  · intro d
    have factor : 1+17^22∣1+17^n.factorization 17 := one_add_pow_dvd_of_odd_mul (by omega)
    have m := source_mem h pf17 (by decide : Nat.Prime 89) (by decide)
      ((by decide +kernel : 89∣1+17^22).trans factor)
    exact ctx.red _ m (by decide) (by decide) (by decide)
end OMA.Fixed1729
end

section
namespace OMA.Fixed1729
open Finset
def stemValues : Finset ℕ := {7,13,103,223,433,811,823,853,883,937}
private theorem m14Three_order {p b e k u : ℕ} (pp : p.Prime) (period : p-1=3^k*u)
    (nz : (b:ZMod p)≠0) (w : (b:ZMod p)^u≠1) (nt : ¬3∣e) : ¬p∣1+b^e := by
  let : Fact p.Prime := ⟨pp⟩
  intro bad
  have cv := (ZMod.natCast_eq_zero_iff _ _).mpr bad
  push_cast at cv
  have neg : (b:ZMod p)^e= -1 := by linear_combination cv
  have div : orderOf (b:ZMod p)∣2*e := by
    apply orderOf_dvd_iff_pow_eq_one.mpr; rw [mul_comm 2 e,pow_mul,neg];norm_num
  have n3 : ¬3∣orderOf (b:ZMod p) := fun d =>
    ((Nat.prime_three.dvd_mul).mp (d.trans div)).elim (by decide) nt
  have cop := (Nat.prime_three.coprime_iff_not_dvd.mpr n3).symm.pow_right k
  have all := ZMod.orderOf_dvd_card_sub_one nz
  rw [period] at all
  exact w (orderOf_dvd_iff_pow_eq_one.mp (cop.dvd_of_dvd_mul_left all))
private theorem m14Not_square_source {p b e : ℕ} (pp : p.Prime) (r : p%4=3) (ev : Even e) :
    ¬p∣1+b^e := by
  let : Fact p.Prime := ⟨pp⟩
  intro bad
  have cv := (ZMod.natCast_eq_zero_iff _ _).mpr bad
  push_cast at cv
  have neg : (b:ZMod p)^e= -1 := by linear_combination cv
  obtain ⟨z,ez⟩ := ev
  apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y:=(b:ZMod p)^z) _ r
  rwa [←pow_mul,show z*2=e by omega]
theorem stems_absent {a b p : ℕ} (m : p∈stemValues) (ea : Even a) (eb : Even b)
    (a3 : ¬3∣a) (b3 : ¬3∣b) : ¬p∣1+2^a ∧ ¬p∣1+17^b := by
  have pp := (by decide +kernel : ∀p∈stemValues,p.Prime) p m
  by_cases hm : p%4=3
  · exact ⟨m14Not_square_source pp hm ea,m14Not_square_source pp hm eb⟩
  have xs := (by decide +kernel : ∀p∈stemValues,p%4≠3 → p=13 ∨ p=433 ∨ p=853 ∨ p=937) p m hm
  rcases xs with rfl|rfl|rfl|rfl
  · exact ⟨m14Three_order (k:=1) (u:=4) pp (by decide) (by decide) (by decide) a3,
            m14Three_order (k:=1) (u:=4) pp (by decide) (by decide) (by decide) b3⟩
  · exact ⟨m14Three_order (k:=3) (u:=16) pp (by decide) (by decide) (by decide +kernel) a3,
            m14Three_order (k:=3) (u:=16) pp (by decide) (by decide) (by decide +kernel) b3⟩
  · exact ⟨m14Three_order (k:=1) (u:=284) pp (by decide) (by decide) (by decide +kernel) a3,
            m14Three_order (k:=1) (u:=284) pp (by decide) (by decide) (by decide +kernel) b3⟩
  · exact ⟨m14Three_order (k:=2) (u:=104) pp (by decide) (by decide) (by decide +kernel) a3,
            m14Three_order (k:=2) (u:=104) pp (by decide) (by decide) (by decide +kernel) b3⟩
theorem small_transition {F : Finset ℕ} (ctx : Rules F) {r s : ℕ} (mr : r∈stemValues)
    (ms : s∈F) (ps : s.Prime) (s3 : s%3=1) (edge : r∣s+1) (low : s<1000) : s∈stemValues := by
  let extra : Finset ℕ := {97,139,181,307,337,349,571,601,643,727,769}
  obtain ⟨j,hj⟩ := edge
  have classes := (by decide +kernel : ∀c∈stemValues,7≤c ∧ c%2=1 ∧ c%3=1) r mr
  have s2 : s%2=1 := Nat.odd_iff.mp (ps.odd_of_ne_two (by intro e; omega))
  have j2 := congrArg (fun x : ℕ => x%2) hj
  have j3 := congrArg (fun x : ℕ => x%3) hj
  rw [Nat.mul_mod,classes.2.1] at j2
  rw [Nat.mul_mod,classes.2.2] at j3
  simp only [one_mul,Nat.mod_mod] at j2 j3
  let t := j/6
  have form : j=6*t+2 := by dsimp [t]; omega
  rw [form] at hj
  have t24 : t<24 := by nlinarith [Nat.mul_le_mul_right (6*t+2) classes.1]
  have table : ∀c∈stemValues,∀i : Fin 24,
      let z := c*(6*i.val+2)-1
      z<1000 → z.Prime → z∈stemValues ∨ z∈extra := by decide +kernel
  have hval : r*(6*t+2)-1=s := by omega
  have hit := table r mr ⟨t,t24⟩
  dsimp only at hit
  rw [hval] at hit
  rcases hit low ps with good|bad
  · exact good
  exfalso
  have double7 (p : ℕ) (mp : p∈F) (op : ordinary p) (n13 : p≠13) (v13 : 13∣p+1) (v7 : 7∣p+1) :
      False := by
    have m13 := ctx.child _ mp op 13 (by decide) (by decide) v13
    exact ctx.distinct _ mp op 13 m13 (by decide) n13 7 (by decide) (by decide) v7 (by decide)
  have badChild (p c : ℕ) (mp : p∈F) (op : ordinary p) (pc : c.Prime) (o : ordinary c) (c2 : c≠2)
      (n5 : c≠5) (mc : c%3=2) (dv : c∣p+1) : False :=
    ctx.red _ (ctx.child _ mp op c pc c2 dv) o n5 mc
  simp only [extra,mem_insert,mem_singleton] at bad
  rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ctx.square _ ms (by decide) 7 (by decide) (by decide) (by decide)
  · exact ctx.five _ ms (by decide) (by decide)
  · exact double7 _ ms (by decide) (by decide) (by decide) (by decide)
  · exact badChild _ 11 ms (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ctx.square _ ms (by decide) 13 (by decide) (by decide) (by decide)
  · exact ctx.five _ ms (by decide) (by decide)
  · exact badChild _ 11 ms (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have m := ctx.child _ ms (by decide) 43 (by decide) (by decide) (by decide)
    exact badChild _ 11 m (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact badChild _ 23 ms (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact double7 _ ms (by decide) (by decide) (by decide) (by decide)
  · exact ctx.five _ ms (by decide) (by decide)
end OMA.Fixed1729
end

section
namespace OMA.Fixed1729
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq le_fact_of_sq two_src)
structure OrdinaryStep (n r s : ℕ) : Prop where
  mem : s∈n.primeFactors
  simple : n.factorization s=1
  residue : s%3=1
  increase : r<s
  supplies : r∣s+1
def SpecialSource (n r : ℕ) : Prop :=
  r∣1+2^n.factorization 2 ∨ r∣1+17^n.factorization 17 ∨ r∣1+29^n.factorization 29
private theorem m15Next_of_free {n r : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (pair : S={17,29})
    (uq : ∀s∈n.primeFactors,s%3=2 → n.factorization s%2=1 → s=5)
    (mr : r∈n.primeFactors) (orr : ordinary r) (lb : 7≤r) (free : ¬SpecialSource n r) :
    ∃s,OrdinaryStep n r s ∧ (∀u∈n.primeFactors,r∣1+u^n.factorization u → u=s) := by
  have pr := Nat.prime_of_mem_primeFactors mr
  have offs : r≠2 ∧ r≠17 ∧ r≠29 := by simpa [ordinary] using orr
  have r1 := simple h spec pair mr offs.1 offs.2.1 offs.2.2
  have dv : r∣∏p∈n.primeFactors,(1+p^n.factorization p) := by
    rw [prod_eq_two_mul h]
    exact (Nat.dvd_of_mem_primeFactors mr).trans (dvd_mul_left n 2)
  obtain ⟨s,ms,ds⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp dv
  have s2 : s≠2 := fun eq => free (Or.inl (eq ▸ ds))
  have s17 : s≠17 := fun eq => free (Or.inr (Or.inl (eq ▸ ds)))
  have s29 : s≠29 := fun eq => free (Or.inr (Or.inr (eq ▸ ds)))
  have one := simple h spec pair ms s2 s17 s29
  have edge : r∣s+1 := by simpa only [one,pow_one,add_comm 1] using ds
  have ps := Nat.prime_of_mem_primeFactors ms
  have size := two_mul_le pr (by omega) ps s2 edge
  have three : s%3=1 := by
    have nr : s%3≠2 := fun mod => (show s≠5 by omega) (uq _ ms mod (by simp [one]))
    have nz : s%3≠0 := by
      intro mod
      have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ps).mp (Nat.dvd_of_mod_eq_zero mod)
      omega
    omega
  refine ⟨s,⟨ms,one,three,by omega,edge⟩,?_⟩
  intro u mu du
  by_contra ne
  have bad := le_fact_of_sq h.2.ne' pr (by omega) (two_src h mu ms ne du ds)
  omega
theorem small_supplier {n q r : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀s∈n.primeFactors,s%3=2 → n.factorization s%2=1 → s=q)
    (ha : padicValNat 2 n%8=4) (mr : r∈n.primeFactors) (stem : r∈stemValues) :
    ∃s,OrdinaryStep n r s ∧ (1000 ≤ s ∨ s∈stemValues) ∧
      (∀u∈n.primeFactors,r∣1+u^n.factorization u → u=s) := by
  have ctx := raw_rules h spec card m17 v q9 uq
  have ids := no_small_indices h spec card m17 v q9 uq ha
  have ph := phase17 h spec m17 v
  have hpa := ha
  rw [←fact2_eq] at hpa
  have bands := (by decide : ∀p∈stemValues,7≤p ∧ p<1000 ∧ ordinary p) r stem
  have nb := stems_absent stem (Nat.even_iff.mpr (by omega)) (Nat.even_iff.mpr (by omega))
    ids.1 ids.2.1
  have m29 : ¬r∣1+29^n.factorization 29 := by
    intro bad
    have cls := (source_class29 h spec card m17 v q9 uq (Nat.prime_of_mem_primeFactors mr)
      (by omega) bad).2.2
    have upper := Nat.le_of_dvd (by omega : 0<r-1) cls
    omega
  have free : ¬SpecialSource n r := fun d => d.elim nb.1 (fun z => z.elim nb.2 m29)
  obtain ⟨pair,rfl,_⟩ := support h spec card m17 v q9 uq
  obtain ⟨s,step,un⟩ := m15Next_of_free h spec pair uq mr bands.2.2 bands.1 free
  refine ⟨s,step,?_,un⟩
  by_cases high : 1000 ≤ s
  · exact Or.inl high
  · exact Or.inr (small_transition ctx stem step.mem (Nat.prime_of_mem_primeFactors step.mem)
      step.residue step.supplies (by omega))
theorem seven_supplier_path {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀s∈n.primeFactors,s%3=2 → n.factorization s%2=1 → s=q)
    (ha : padicValNat 2 n%8=4) (three : n.factorization 3=1) :
    (∃s,OrdinaryStep n 7 s ∧ s%42=13 ∧
      (s=13 ∨ s=223 ∨ s=433 ∨ s=811 ∨ s=853 ∨ s=937 ∨ 1000 ≤ s) ∧
      ∀u∈n.primeFactors,7∣1+u^n.factorization u → u=s) ∧
    (13∈n.primeFactors → ∃s,OrdinaryStep n 13 s ∧
      (s=103 ∨ s=883 ∨ 1000 ≤ s) ∧ ∀u∈n.primeFactors,13∣1+u^n.factorization u → u=s) ∧
    (∃t∈n.primeFactors,1000 ≤ t ∧ n.factorization t=1 ∧
      Relation.ReflTransGen (OrdinaryStep n) 7 t ∧ SpecialSource n t) := by
  classical
  have start := seven h spec card m17 v q9 uq ha three
  have mv (r : ℕ) (mr : r∈n.primeFactors) (hr : r∈stemValues) :=
    small_supplier h spec card m17 v q9 uq ha mr hr
  constructor
  · obtain ⟨s,step,alt,un⟩ := mv 7 start (by decide)
    have odd := (Nat.prime_of_mem_primeFactors step.mem).odd_of_ne_two (by have := step.increase; omega)
    have r2 := Nat.odd_iff.mp odd
    have v3 := step.residue
    have d7 := step.supplies
    refine ⟨s,step,by omega,?_,un⟩
    rcases alt with high|small
    · tauto
    · have poss := (by decide : ∀j∈stemValues,7∣j+1 →
          j=13 ∨ j=223 ∨ j=433 ∨ j=811 ∨ j=853 ∨ j=937) s small d7
      tauto
  constructor
  · intro m13
    obtain ⟨s,step,alt,un⟩ := mv 13 m13 (by decide)
    refine ⟨s,step,?_,un⟩
    rcases alt with high|small
    · tauto
    · have poss := (by decide : ∀j∈stemValues,13∣j+1 → j=103 ∨ j=883) s small step.supplies
      tauto
  · let A := (n.primeFactors ∩ stemValues).filter (fun u => Relation.ReflTransGen (OrdinaryStep n) 7 u)
    have m7 : 7∈A := mem_filter.mpr ⟨mem_inter.mpr ⟨start,by decide⟩,Relation.ReflTransGen.refl⟩
    have non : A.Nonempty := ⟨7,m7⟩
    obtain ⟨both,reach⟩ := mem_filter.mp (A.max'_mem non)
    obtain ⟨mem,stem⟩ := mem_inter.mp both
    obtain ⟨s,step,alt,_⟩ := mv _ mem stem
    have large : 1000 ≤ s := by
      rcases alt with high|stay
      · exact high
      · have msA : s∈A := mem_filter.mpr ⟨mem_inter.mpr ⟨step.mem,stay⟩,reach.tail step⟩
        exact False.elim (not_lt_of_ge (A.le_max' s msA) step.increase)
    let R := n.primeFactors.filter (fun u => Relation.ReflTransGen (OrdinaryStep n) 7 u)
    have msR : s∈R := mem_filter.mpr ⟨step.mem,reach.tail step⟩
    have rn : R.Nonempty := ⟨s,msR⟩
    let t := R.max' rn
    have mt : t∈R := R.max'_mem rn
    obtain ⟨mtF,rt⟩ := mem_filter.mp mt
    have floor : 1000 ≤ t := le_trans large (R.le_max' s msR)
    obtain ⟨pair,rfl,_⟩ := support h spec card m17 v q9 uq
    have tor : ordinary t := by simp [ordinary]; omega
    refine ⟨t,mtF,floor,simple h spec pair mtF (by omega) (by omega) (by omega),rt,?_⟩
    by_contra bad
    obtain ⟨x,next,_⟩ := m15Next_of_free h spec pair uq mtF tor (by omega) bad
    have mx : x∈R := mem_filter.mpr ⟨next.mem,rt.tail next⟩
    exact not_lt_of_ge (R.le_max' x mx) next.increase
end OMA.Fixed1729
end

section
namespace OMA.Fixed1729
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq)
theorem dyadic_floor {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=q)
    (ha : padicValNat 2 n%8=4) (three : n.factorization 3=1) :
    28 ≤ n.factorization 2 := by
  obtain ⟨pair,_,_,m5,v5,_⟩ := support h spec card m17 v q9 uq
  have m7 := seven h spec card m17 v q9 uq ha three
  have v7 := simple h spec pair m7 (by decide) (by decide) (by decide)
  have m3 : 3∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,three]; decide
  have inc : ({3,5,7}:Finset ℕ)⊆n.primeFactors := by
    intro p mp; simp only [mem_insert,mem_singleton] at mp
    rcases mp with rfl|rfl|rfl <;> assumption
  let f := fun p : ℕ => (1+p^n.factorization p).factorization 2
  have low := sum_le_sum_of_subset_of_nonneg (f:=f) inc (fun _ _ _ => Nat.zero_le _)
  have low4 := (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : (4:ℕ)≠0)).mp
    (by decide : 2^2∣4)
  have low6 := (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : (6:ℕ)≠0)).mp
    (by decide : 2^1∣6)
  have low8 := (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : (8:ℕ)≠0)).mp
    (by decide : 2^3∣8)
  have val : 6 ≤ ∑p∈({3,5,7}:Finset ℕ),f p := by
    simp [f,three,v5,v7]; omega
  have eq := congrArg (fun z : ℕ => z.factorization 2) (prod_eq_two_mul h)
  change (∏p∈n.primeFactors,(1+p^n.factorization p)).factorization 2=(2*n).factorization 2 at eq
  rw [Nat.factorization_prod_apply (fun i _ => by positivity),Nat.factorization_mul (by decide) h.2.ne',
    Finsupp.add_apply] at eq
  change ∑p∈n.primeFactors,f p=(2:ℕ).factorization 2+n.factorization 2 at eq
  rw [eq] at low
  have six : 6≤1+n.factorization 2 := by
    simpa only [Nat.prime_two.factorization_self] using val.trans low
  have ids := no_small_indices h spec card m17 v q9 uq ha
  rw [←fact2_eq] at ha
  by_contra! upper
  have table : ∀k : Fin 28,6≤1+k.val → k.val%8=4 → ¬3∣k.val → ¬5∣k.val → False := by decide
  exact table ⟨_,upper⟩ six ha ids.1 ids.2.2.1
end OMA.Fixed1729
end

section
namespace OMA.Fixed1729.Sharp
open Finset Weights
def compositeRoots : Finset (ℕ×ℕ×ℕ) := {(1,1,0),(1,0,1),(2,0,1),(3,1,0),(3,0,1),(5,1,0),(5,0,1),(1,1,1),(2,2,0),(1,0,2),(6,0,1),(2,1,1),(7,1,0),(2,0,2),(7,0,1),(8,1,0),(4,2,0),(3,0,2),(8,0,1),(4,1,1),(9,1,0),(5,2,0)}
private theorem box (s : Finset (ℕ×ℕ×ℕ)) (a b c : ℕ)
    (lo : ∀z∈s,a≤z.1 ∧ b≤z.2.1 ∧ c≤z.2.2) :
    ∑z∈s,cubeWeight z ≤ 2*(((1/2:ℚ)^a/(1-1/2))*
      (((1/17:ℚ)^b/(1-1/17))*((1/29:ℚ)^c/(1-1/29)))) := by
  let X := s.image Prod.fst
  let Y := s.image fun z => z.2.1
  let Z := s.image fun z => z.2.2
  have hx := sum_powers X a (x:=(1/2:ℚ)) (by norm_num) (by norm_num) (by
    intro u hu; obtain ⟨z,hz,rfl⟩ := mem_image.mp hu; exact (lo z hz).1)
  have hy := sum_powers Y b (x:=(1/17:ℚ)) (by norm_num) (by norm_num) (by
    intro u hu; obtain ⟨z,hz,rfl⟩ := mem_image.mp hu; exact (lo z hz).2.1)
  have hz := sum_powers Z c (x:=(1/29:ℚ)) (by norm_num) (by norm_num) (by
    intro u hu; obtain ⟨z,hm,rfl⟩ := mem_image.mp hu; exact (lo z hm).2.2)
  have inc : s⊆X ×ˢ (Y ×ˢ Z) := fun z m => Finset.mem_product.mpr ⟨mem_image_of_mem _ m,
    Finset.mem_product.mpr ⟨mem_image_of_mem _ m,mem_image_of_mem _ m⟩⟩
  have bound := sum_le_sum_of_subset_of_nonneg (f:=cubeWeight) inc (by intros; dsimp [cubeWeight]; positivity)
  have eql : ∑z∈X ×ˢ (Y ×ˢ Z),cubeWeight z =
      2*((∑i∈X,(1/2:ℚ)^i)*((∑j∈Y,(1/17:ℚ)^j)*(∑k∈Z,(1/29:ℚ)^k))) := by
    simp only [cubeWeight,sum_product,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (s:=X) (t:=Y)]
    simp_rw [Finset.sum_comm (s:=X) (t:=Z)]
    rw [Finset.sum_comm (s:=Y) (t:=Z)]
  rw [eql] at bound
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul hx _ (by positivity) (by positivity)
  exact mul_le_mul hy hz (by positivity) (by positivity)
private theorem mixed_cube (s : Finset (ℕ×ℕ×ℕ))
    (lo : ∀z∈s,1≤z.1 ∧ (1≤z.2.1 ∨ 1≤z.2.2)) : ∑z∈s,cubeWeight z ≤ 23/112 := by
  have a := box (s.filter (fun (z:ℕ×ℕ×ℕ) => 1≤z.2.1)) 1 1 0 (by
    intro z h; obtain ⟨m,lo'⟩ := mem_filter.mp h; exact ⟨(lo z m).1,lo',Nat.zero_le _⟩)
  have b := box (s.filter (fun (z:ℕ×ℕ×ℕ) => ¬1≤z.2.1)) 1 0 1 (by
    intro z h; obtain ⟨m,lo'⟩ := mem_filter.mp h
    exact ⟨(lo z m).1,Nat.zero_le _,((lo z m).2).resolve_left lo'⟩)
  rw [← Finset.sum_filter_add_sum_filter_not s (fun (z:ℕ×ℕ×ℕ) => 1≤z.2.1)]
  norm_num at a b ⊢
  linarith
private theorem deficit_eq {p : ℕ} {z : ℕ×ℕ×ℕ} (eq : p+1=rootValue z) : deficit p=cubeWeight z := by
  have e : (p:ℚ)+1=(2:ℚ)^z.1*17^z.2.1*29^z.2.2 := by exact_mod_cast eq
  rw [deficit,e,cubeWeight]
  simp [div_eq_mul_inv,mul_assoc,mul_comm]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem mixed_product (s : Finset ℕ) (pr : ∀p∈s,p.Prime)
    (shape : ∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=rootValue z ∧ 1≤z.1 ∧ (1≤z.2.1 ∨ 1≤z.2.2)) :
    ∏p∈s,beta p ≤ 529/500 := by
  classical
  have ex (p : ℕ) : ∃z : ℕ×ℕ×ℕ,p∈s → p+1=rootValue z ∧ 1≤z.1 ∧ (1≤z.2.1 ∨ 1≤z.2.2) := by
    by_cases m : p∈s
    · obtain ⟨z,h⟩ := shape p m; exact ⟨z,fun _ => h⟩
    · exact ⟨(1,0,0),fun h => (m h).elim⟩
  choose f hf using ex
  let A := s.image f
  have inj : Set.InjOn f (s : Set ℕ) := by
    intro p mp q mq same
    have h1 := (hf p mp).1
    have h2 := (hf q mq).1
    rw [same,←h2] at h1; omega
  have bad : ∀z∈compositeRoots,¬(rootValue z-1).Prime := by decide +kernel
  have dis : Disjoint A compositeRoots := by
    apply Finset.disjoint_left.mpr; intro z ma mb
    obtain ⟨p,mp,rfl⟩ := mem_image.mp ma
    exact bad _ mb (by rw [←(hf p mp).1,Nat.add_sub_cancel]; exact pr p mp)
  have bound := mixed_cube (A∪compositeRoots) (by
    intro z mz
    rcases mem_union.mp mz with inA|inBad
    · obtain ⟨p,mp,rfl⟩ := mem_image.mp inA; exact (hf _ mp).2
    · exact (by decide +kernel : ∀z∈compositeRoots,1≤z.1 ∧ (1≤z.2.1 ∨ 1≤z.2.2)) _ inBad)
  rw [sum_union dis,show ∑z∈compositeRoots,cubeWeight z= 9392565/62220544 by decide +kernel] at bound
  have shift : ∑p∈s,deficit p = ∑z∈A,cubeWeight z := by
    rw [show A=s.image f by rfl,sum_image inj]
    exact Finset.sum_congr rfl (fun p mp => deficit_eq (hf p mp).1)
  have sb : ∑p∈s,deficit p ≤ 23694077/435543808 := by rw [shift];linarith
  have bnd := product_bound s (fun p mp => (pr p mp).two_le) (by norm_num : (23694077/435543808:ℚ)<1) sb
  norm_num at bnd
  linarith
theorem after31 (s : Finset ℕ) (pr : ∀p∈s,p.Prime)
    (repr : ∀p∈s,∃ k : ℕ,p+1=2^k) (low : ∀p∈s,31≤p) (off : 31∉s) :
    ∏p∈s,beta p ≤ 160/157 := by
  classical
  have h := mersenne_bound (insert 31 s) (fun p mp => by
    rcases mem_insert.mp mp with rfl|m
    · decide
    · exact pr _ m) (fun p mp => by
    rcases mem_insert.mp mp with rfl|m
    · exact ⟨5,by decide⟩
    · exact repr _ m) (fun p mp => by
    rcases mem_insert.mp mp with rfl|m
    · exact le_rfl
    · exact low _ m)
  rw [prod_insert off,show beta 31=16/15 by norm_num [beta]] at h
  linarith
theorem all_products (s : Finset ℕ) (pr : ∀p∈s,p.Prime) (off : ∀p∈s,p≠3 ∧ p≠7)
    (off31 : 31∉s)
    (repr : ∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=rootValue z ∧ 1≤z.1) :
    ∏p∈s,beta p ≤ (160/157)*(529/500) := by
  classical
  let pure (p : ℕ) := ∃k : ℕ,p+1=2^k
  let M := s.filter pure
  let R := s.filter (fun p => ¬pure p)
  have a := after31 M (fun p h => pr p (mem_filter.mp h).1)
    (fun _ m => (mem_filter.mp m).2) (by
      intro p m
      obtain ⟨k,eq⟩ := (mem_filter.mp m).2
      by_contra! low
      have lt : k<5 := by
        by_contra! ge
        have h := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ge
        omega
      have sub : 2^k-1=p := by omega
      have tests : ∀i : Fin 5,(2^i.val-1).Prime → 2^i.val-1=3 ∨ 2^i.val-1=7 := by decide +kernel
      have branch := tests ⟨k,lt⟩ (sub ▸ pr _ (mem_filter.mp m).1)
      rw [sub] at branch
      exact branch.elim (off _ (mem_filter.mp m).1).1 (off _ (mem_filter.mp m).1).2)
    (fun m => off31 (mem_filter.mp m).1)
  have b := mixed_product R (fun p m => pr p (mem_filter.mp m).1) (by
    intro p m
    obtain ⟨ms,neg⟩ := mem_filter.mp m
    obtain ⟨⟨i,j,k⟩,eq,pos⟩ := repr p ms
    refine ⟨(i,j,k),eq,pos,?_⟩
    dsimp
    by_contra! z
    have jz : j=0 := by omega
    have kz : k=0 := by omega
    apply neg
    exact ⟨i,by simpa only [rootValue,jz,kz,pow_zero,mul_one] using eq⟩)
  rw [←prod_filter_mul_prod_filter_not s pure]
  exact mul_le_mul a b (prod_nonneg (fun p m => by
    have t := (pr p (mem_filter.mp m).1).two_le
    have tp : (2:ℚ)≤p := by exact_mod_cast t
    unfold beta; apply div_nonneg (by positivity); linarith)) (by norm_num)
def gamma (p : ℕ) : ℚ := if p=7 then (8/7)*(224/222) else beta p
theorem gamma_bounds {p : ℕ} (pr : p.Prime) :
    1+1/(p:ℚ) ≤ gamma p ∧ gamma p ≤ beta p := by
  by_cases e : p=7
  · subst p; norm_num [gamma,beta]
  · rw [gamma,if_neg e]
    exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B pr.two_le,le_rfl⟩
theorem gamma_step {p c : ℕ} (pr : p.Prime) (gap : c=7 → 223 ≤ p) (diff : gamma c≠beta c) :
    (1+1/(c:ℚ))*gamma p ≤ gamma c := by
  have c7 : c=7 := by by_contra ne; exact diff (by simp [gamma,ne])
  subst c
  have hp := gap rfl
  have b := (gamma_bounds pr).2
  have pp : (223:ℚ)≤p := by exact_mod_cast hp
  have be : beta p ≤ 224/222 := by
    unfold beta
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  change (1+1/(7:ℚ))*gamma p ≤ (8/7)*(224/222)
  linarith
theorem root_mass (s : Finset ℕ) (pr : ∀p∈s,p.Prime)
    (off3 : 3∉s) (off31 : 31∉s)
    (shape : ∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=rootValue z ∧ 1≤z.1) :
    ∏p∈s,gamma p ≤ ((8/7)*(224/222))*((160/157)*(529/500)) := by
  classical
  let A := s.erase 7
  have est := all_products A (fun p m => pr p (mem_of_mem_erase m))
    (fun p m => ⟨fun e => off3 (e ▸ mem_of_mem_erase m),ne_of_mem_erase m⟩)
    (fun m => off31 (mem_of_mem_erase m)) (fun p m => shape p (mem_of_mem_erase m))
  have eq : ∏p∈A,gamma p = ∏p∈A,beta p := prod_congr rfl (fun p m => by
    rw [gamma,if_neg (ne_of_mem_erase m)])
  by_cases m7 : 7∈s
  · have mins : 7∉A := notMem_erase _ _
    have ids : s=insert 7 A := (insert_erase m7).symm
    rw [ids,prod_insert mins,eq,show gamma 7=(8/7)*(224/222) by norm_num [gamma]]
    exact mul_le_mul_of_nonneg_left est (by norm_num)
  · have es : A=s := erase_eq_of_notMem m7
    rw [←es,eq]
    linarith
end OMA.Fixed1729.Sharp
end

section
namespace OMA.Fixed1729
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_dvd_of_isUnitaryPerfect kernel_balance one_add_pow_dvd_of_odd_mul master_gen one_add_le_B prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq le_fact_of_sq two_src)
private theorem m18Leaf_form {r : ℕ} (pp : r.Prime) (r2 : r≠2)
    (allowed : ∀c : ℕ,c.Prime → c∣r+1 → c∈({2,17,29}:Finset ℕ)) :
    ∃z : ℕ×ℕ×ℕ,r+1=Weights.rootValue z ∧ 1≤z.1 := by
  let M := r+1
  have nz : M≠0 := Nat.succ_ne_zero _
  have sub : M.primeFactors⊆({2,17,29}:Finset ℕ) := fun c mc =>
    allowed c (Nat.prime_of_mem_primeFactors mc) (Nat.dvd_of_mem_primeFactors mc)
  have d : 2∣M := by obtain ⟨k,hk⟩ := pp.odd_of_ne_two r2; exact ⟨k+1,by dsimp [M];omega⟩
  have p2 : 2∈M.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d,nz⟩
  have val : 1≤M.factorization 2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos p2
  have ext : (∏c∈M.primeFactors,c^M.factorization c) =
      ∏c∈({2,17,29}:Finset ℕ),c^M.factorization c := prod_subset sub (by
    intro c _ off
    have notsupport : c∉M.factorization.support := by rwa [Nat.support_factorization]
    rw [Finsupp.notMem_support_iff.mp notsupport,pow_zero])
  refine ⟨(M.factorization 2,M.factorization 17,M.factorization 29),?_,val⟩
  change M=2^M.factorization 2*17^M.factorization 17*29^M.factorization 29
  rw [prod_primeFactors_pow_self nz] at ext
  simpa [mul_assoc] using ext
private theorem m18Kernel_factors {b e c : ℕ} (pp : c.Prime) (dvd : c∣15*17^b*29^e) :
    c∈({3,5,17,29}:Finset ℕ) := by
  rcases pp.dvd_mul.mp dvd with d|d
  · rcases pp.dvd_mul.mp d with v|v
    · rcases pp.dvd_mul.mp (show c∣3*5 from v) with t|t
      · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp t; simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_five).mp t; simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 17)).mp (pp.dvd_of_dvd_pow v); simp [this]
  · have := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 29)).mp (pp.dvd_of_dvd_pow d); simp [this]
theorem thirteen_or_thirtyone {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q)
    (ha : padicValNat 2 n%8=4) (three : n.factorization 3=1) : 13∈n.primeFactors ∨ 31∈n.primeFactors := by
  classical
  by_contra impossible
  have no13 : 13∉n.primeFactors := fun m => impossible (Or.inl m)
  have no31 : 31∉n.primeFactors := fun m => impossible (Or.inr m)
  obtain ⟨s,step,_,profile,un⟩ := (seven_supplier_path h spec card m17 v q9 uq ha three).1
  have s13 : s≠13 := fun eq => no13 (eq ▸ step.mem)
  have floor : 223 ≤ s := by rcases profile with h|h|h|h|h|h|h <;> omega
  have dyadic := dyadic_floor h spec card m17 v q9 uq ha three
  obtain ⟨pair,rfl,p29,p5,five,_,_⟩ := support h spec card m17 v q9 uq
  let N : Finset ℕ := {3,5,17,29}
  let P := (n.primeFactors.erase 2).filter (fun r => r∉N)
  let a := n.factorization 2
  let b := n.factorization 17
  let e := n.factorization 29
  have b2 : 2≤b := ((by decide : Nat.Prime 17).pow_dvd_iff_le_factorization h.2.ne').mp ((spec _).mp m17).2.2
  have e2 : 2≤e := ((by decide : Nat.Prime 29).pow_dvd_iff_le_factorization h.2.ne').mp
    ((spec 29).mp (by simp [pair])).2.2
  have a12 : 12≤a := by dsimp [a]; omega
  have p17 : 17∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans ((spec 17).mp m17).2.2,h.2.ne'⟩
  have p3 : 3∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,three]; decide
  have pres : N⊆n.primeFactors := by
    intro p m
    simp only [N,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl <;> assumption
  have pProps (r:ℕ) (m:r∈P) : r∈n.primeFactors ∧ r≠2 ∧ r∉N :=
    ⟨mem_of_mem_erase (mem_filter.mp m).1,ne_of_mem_erase (mem_filter.mp m).1,(mem_filter.mp m).2⟩
  have prime (r:ℕ) (m:r∈P) : r.Prime ∧ r≠2 :=
    ⟨Nat.prime_of_mem_primeFactors (pProps r m).1,(pProps r m).2.1⟩
  have indexOne (r : ℕ) (mr : r∈n.primeFactors) (r2 : r≠2) (off : r∉N) : n.factorization r=1 :=
    simple h spec pair mr r2 (by rintro rfl;exact off (by decide)) (by rintro rfl;exact off (by decide))
  have specN : (n.primeFactors.erase 2).filter (fun r => r∈N)=N := by
    ext r
    simp only [mem_filter,mem_erase]
    exact ⟨And.right,fun m => ⟨⟨by rintro rfl; exact (by decide : (2:ℕ)∉N) m,pres m⟩,m⟩⟩
  have eq := kernel_balance (N:=N) h (two_dvd_of_isUnitaryPerfect h) indexOne
  rw [specN] at eq
  change (2^a+1)*(∏z∈N,(1+z^n.factorization z))*∏p∈P,(p+1) =
    2^(a+1)*(∏z∈N,z^n.factorization z)*∏p∈P,p at eq
  have mtop : ∏z∈N,(1+z^n.factorization z)=24*(1+17^b)*(1+29^e) := by
    simp [N,three,five,b,e];ring
  have mbot : ∏z∈N,z^n.factorization z=15*17^b*29^e := by
    simp [N,three,five,b,e];ring
  rw [mtop,mbot] at eq
  have supplier_gap (p : ℕ) (mp : p∈P) (d : 7∣p+1) : 223 ≤ p := by
    obtain ⟨m,r2,off⟩ := pProps p mp
    have ds : 7∣1+p^n.factorization p := by rw [indexOne p m r2 off,pow_one,add_comm];exact d
    exact un p m ds ▸ floor
  obtain ⟨L,sub,root,lower⟩ := master_gen prime (N:=N) (K:=15*17^b*29^e)
    (fun _ => m18Kernel_factors) (by positivity) eq Sharp.gamma
    (fun p m => Sharp.gamma_bounds (prime p m).1)
    (fun p mp c _ d _ diff => Sharp.gamma_step (prime p mp).1
      (fun eq => supplier_gap p mp (eq ▸ d)) diff)
  have fiveSrc : 5∣1+17^n.factorization 17 := (by decide : 5∣1+17^2).trans
    (one_add_pow_dvd_of_odd_mul (phase17 h spec m17 v))
  have free5 (r : ℕ) (mr : r∈P) : ¬5∣r+1 := by
    intro dv
    obtain ⟨m,r2,off⟩ := pProps r mr
    have ne : r≠17 := by rintro rfl;exact off (by decide)
    have sq := two_src h m p17 ne (by rw [indexOne r m r2 off,pow_one,add_comm];exact dv) fiveSrc
    have bound := le_fact_of_sq h.2.ne' (by decide : Nat.Prime 5) (by decide) sq
    omega
  have free3 (r : ℕ) (mr : r∈P) : ¬3∣r+1 := by
    intro dv
    obtain ⟨m,r2,off⟩ := pProps r mr
    have same := uq r m (by omega) (by rw [indexOne r m r2 off])
    exact off (same ▸ (by decide : (5:ℕ)∈N))
  have upper := Sharp.root_mass L (fun p m => (prime p (sub m)).1)
    (fun m => (pProps 3 (sub m)).2.2 (by decide)) (fun m => no31 (pProps 31 (sub m)).1)
    (fun r mr => m18Leaf_form (prime r (sub mr)).1 (prime r (sub mr)).2 (by
      intro c cp dv
      by_cases c2 : c=2
      · simp [c2]
      have mv := root r mr c cp c2 dv
      simp only [N,mem_insert,mem_singleton] at mv
      rcases mv with rfl|rfl|rfl|rfl
      · exact ((free3 r (sub mr)) dv).elim
      · exact ((free5 r (sub mr)) dv).elim
      · decide
      · decide))
  have ratio : ((24*(1+17^b)*(1+29^e) : ℕ) : ℚ)/(15*17^b*29^e : ℕ) =
      (8/5:ℚ)*(1+1/(17:ℚ)^b)*(1+1/(29:ℚ)^e) := by
    push_cast
    field_simp
    ring
  rw [ratio] at lower
  have aa : 1+1/(2:ℚ)^a≤4097/4096 := calc
    _ ≤ 1+1/(2:ℚ)^12 := by gcongr; norm_num
    _ = _ := by norm_num
  have bb : 1+1/(17:ℚ)^b≤290/289 := calc
    _ ≤ 1+1/(17:ℚ)^2 := by gcongr; norm_num
    _ = _ := by norm_num
  have ee : 1+1/(29:ℚ)^e≤842/841 := calc
    _ ≤ 1+1/(29:ℚ)^2 := by gcongr; norm_num
    _ = _ := by norm_num
  have bound : (1+1/(2:ℚ)^a)*(8/5*(1+1/(17:ℚ)^b)*(1+1/(29:ℚ)^e))*(∏r∈L,Sharp.gamma r) ≤
      (4097/4096)*(8/5*(290/289)*(842/841))*(((8/7)*(224/222))*((160/157)*(529/500))) := by
    have po : 0≤∏r∈L,Sharp.gamma r := Finset.prod_nonneg (fun p mp => by
      exact (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (Sharp.gamma_bounds (prime p (sub mp)).1).1)
    gcongr
  linarith
end OMA.Fixed1729
end

section
namespace OMA.Fixed1729.Certified
open Finset
inductive Reason where
  | weight | factor (d : ℕ) | absent | five | child13 | smaller (d : ℕ)
  | red (d : ℕ) | square (d : ℕ)
  deriving DecidableEq, Repr
structure Row where
  prime : ℕ
  numerator : ℕ
  denominator : ℕ
  entries : List Reason
  deriving DecidableEq, Repr
def findRow : List Row → ℕ → Option Row
  | [],_ => none
  | r::rest,p => if r.prime=p then some r else findRow rest p
private theorem find_spec {rows : List Row} {p} {r : Row} (h : findRow rows p=some r) :
    r∈rows ∧ r.prime=p := by
  induction rows with
  | nil => simp [findRow] at h
  | cons a as ih =>
    by_cases same : a.prime=p
    · simp only [findRow,same,if_true,Option.some.injEq] at h
      subst r; exact ⟨List.mem_cons_self,same⟩
    · simp only [findRow,same,if_false] at h
      obtain ⟨m,e⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ m,e⟩
def numden (rows : List Row) (p : ℕ) : ℕ×ℕ :=
  match findRow rows p with
  | none => (p+1,p-1)
  | some r => (r.numerator,r.denominator)
def potential (rows : List Row) (p : ℕ) : ℚ := ((numden rows p).1:ℚ)/(numden rows p).2
def childValue (c k : ℕ) : ℕ := c*(6*k+2)-1
def weightOK (c : ℕ) (parent child : ℕ×ℕ) : Prop :=
  0<child.2 ∧ (c+1)*child.1*parent.2 ≤ c*child.2*parent.1
deriving instance Decidable for weightOK
def rowWeight (r : Row) : ℕ×ℕ := (r.numerator,r.denominator)
def okReason (rows : List Row) (absent : ℕ) (r : Row) (k : ℕ) (reason : Reason) : Bool :=
  let p := childValue r.prime k
  match reason with
  | .weight => decide (weightOK r.prime (rowWeight r) (numden rows p))
  | .factor d => decide (1<d ∧ d<p ∧ d∣p)
  | .absent => decide (p=13 ∨ p=absent)
  | .five => decide (5∣p+1)
  | .child13 => decide (13∣p+1)
  | .smaller d => decide (d.Prime ∧ d∉({2,3,5,17,29}:Finset ℕ) ∧ d<r.prime ∧ d∣p+1)
  | .red d => decide (d.Prime ∧ ordinary d ∧ d≠5 ∧ d%3=2 ∧ d∣p+1)
  | .square d => decide (d.Prime ∧ ordinary d ∧ d*d∣p+1)
def scanRow (rows : List Row) (absent : ℕ) (r : Row) : ℕ → List Reason → Bool
  | _,[] => true
  | k,reason::rest => okReason rows absent r k reason && scanRow rows absent r (k+1) rest
def rowOK (rows : List Row) (absent : ℕ) (r : Row) : Bool :=
  let c := r.prime
  let t := childValue c r.entries.length
  decide (7≤c ∧ c%2=1 ∧ c%3=1 ∧ 0<r.denominator ∧
      (c+1)*r.denominator ≤ c*r.numerator ∧ r.numerator*(c-1) ≤ (c+1)*r.denominator ∧
      2≤t ∧ weightOK c (rowWeight r) (t+1,t-1)) && scanRow rows absent r 0 r.entries
private theorem scan_spec {rows : List Row} {absent : ℕ} {r : Row} {l : List Reason} {k}
    (good : scanRow rows absent r k l=true) (j : ℕ) (small : j<l.length) :
    ∃x,okReason rows absent r (k+j) x=true := by
  induction l generalizing k j with
  | nil => simp at small
  | cons x rest ih =>
    obtain ⟨here,tail⟩ := Bool.and_eq_true_iff.mp good
    cases j with
    | zero => exact ⟨x,by simpa using here⟩
    | succ j =>
      obtain ⟨y,hy⟩ := ih tail j (by simpa using small)
      exact ⟨y,by simpa only [Nat.add_assoc,Nat.add_comm 1 j] using hy⟩
private theorem translate {c : ℕ} {u v : ℕ×ℕ} (hc : 0<c) (pv : 0<u.2)
    (h : weightOK c u v) :
    (1+1/(c:ℚ))*((v.1:ℚ)/v.2) ≤ (u.1:ℚ)/u.2 := by
  have cp : (0:ℚ)<c := by exact_mod_cast hc
  have vp : (0:ℚ)<v.2 := by exact_mod_cast h.1
  have up : (0:ℚ)<u.2 := by exact_mod_cast pv
  have arith : ((c:ℚ)+1)*v.1*u.2 ≤ c*v.2*u.1 := by exact_mod_cast h.2
  have eq : 1+1/(c:ℚ)=(c+1)/c := by field_simp
  rw [eq,div_mul_div_comm,div_le_div_iff₀ (mul_pos cp vp) up]
  linarith
theorem bounds {rows : List Row} {missing p : ℕ} (checked : ∀r∈rows,rowOK rows missing r=true)
    (pp : p.Prime) : 1+1/(p:ℚ) ≤ potential rows p ∧ potential rows p ≤ Weights.beta p := by
  cases h : findRow rows p with
  | none =>
    have e : potential rows p=Weights.beta p := by
      simp only [potential,numden,h,Weights.beta,Nat.cast_add,Nat.cast_one]
      rw [Nat.cast_sub pp.one_le,Nat.cast_one]
    rw [e]
    exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B pp.two_le,le_rfl⟩
  | some r =>
    obtain ⟨mem,key⟩ := find_spec h
    have ok := of_decide_eq_true (Bool.and_eq_true_iff.mp (checked r mem)).1
    rw [key] at ok
    have den : (0:ℚ)<r.denominator := by exact_mod_cast ok.2.2.2.1
    have pc : (0:ℚ)<p := by exact_mod_cast pp.pos
    have big : (1:ℚ)<p := by exact_mod_cast pp.one_lt
    have le₁ : ((p:ℚ)+1)*r.denominator ≤ p*r.numerator := by exact_mod_cast ok.2.2.2.2.1
    have le₂ : (r.numerator:ℚ)*(p-1:ℚ) ≤ (p+1:ℚ)*r.denominator := by
      have E : (r.numerator:ℚ)*((p-1:ℕ):ℚ)≤((p+1:ℕ):ℚ)*r.denominator := by
        exact_mod_cast ok.2.2.2.2.2.1
      simpa only [Nat.cast_sub pp.one_le,Nat.cast_add,Nat.cast_one] using E
    have eq : 1+1/(p:ℚ)=(p+1)/p := by field_simp
    simp only [potential,numden,h,Weights.beta,eq]
    constructor
    · rw [div_le_div_iff₀ pc den]; linarith
    · rw [div_le_div_iff₀ den (by linarith)]; linarith
private theorem beta_decreasing {p t : ℕ} (lo : 2≤t) (le : t≤p) :
    Weights.beta p ≤ ((t+1:ℕ):ℚ)/((t-1:ℕ):ℚ) := by
  have tl : (2:ℚ)≤t := by exact_mod_cast lo
  have lp : (t:ℚ)≤p := by exact_mod_cast le
  simp only [Weights.beta,Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : 1≤t)]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16000 in
theorem step {F : Finset ℕ} {rows : List Row} {missing p c : ℕ}
    (checked : ∀r∈rows,rowOK rows missing r=true)
    (ctx : Rules F) (m : p∈F) (op : ordinary p) (pp : p.Prime) (p2 : p≠2) (p3 : p%3=1)
    (n13 : 13∉F) (no : missing∉F) (d : c∣p+1)
    (smallest : ∀u : ℕ,u.Prime → u∉({2,3,5,17,29}:Finset ℕ) → u∣p+1 → c≤u)
    (diff : potential rows c≠Weights.beta c) :
    (1+1/(c:ℚ))*potential rows p ≤ potential rows c := by
  cases h : findRow rows c with
  | none =>
    exfalso
    apply diff
    have low : 1≤c := by
      by_contra! bad
      have z : c=0 := by omega
      simp [z] at d
    simp [potential,numden,h,Weights.beta,Nat.cast_sub low]
  | some r =>
    obtain ⟨mem,key⟩ := find_spec h
    subst c
    have ok := of_decide_eq_true (Bool.and_eq_true_iff.mp (checked r mem)).1
    have denom := ok.2.2.2.1
    have exactR : potential rows r.prime=(r.numerator:ℚ)/r.denominator := by
      simp [potential,numden,h]
    rw [exactR]
    obtain ⟨j,hj⟩ := d
    have odd := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
    have j2 := congrArg (fun x : ℕ => x%2) hj
    have j3 := congrArg (fun x : ℕ => x%3) hj
    rw [Nat.mul_mod,ok.2.1] at j2
    rw [Nat.mul_mod,ok.2.2.1] at j3
    simp only [one_mul,Nat.mod_mod] at j2 j3
    let k := j/6
    have form : j=6*k+2 := by dsimp [k]; omega
    have eq : p=childValue r.prime k := by rw [form] at hj; unfold childValue;omega
    by_cases short : k<r.entries.length
    · have scan : scanRow rows missing r 0 r.entries=true := (Bool.and_eq_true_iff.mp (checked r mem)).2
      obtain ⟨x,hx⟩ := scan_spec (rows:=rows) (absent:=missing) (r:=r) scan k short
      simp only [zero_add] at hx
      cases x with
      | weight =>
        have chk := of_decide_eq_true hx
        rw [←eq] at chk
        exact translate (by omega) denom chk
      | factor a =>
        obtain ⟨a1,ap,dv⟩ := of_decide_eq_true hx
        rw [←eq] at ap dv
        rcases (Nat.dvd_prime pp).mp dv with one|same <;> omega
      | absent =>
        rcases of_decide_eq_true hx with aa|ab
        · exact (n13 (aa ▸ eq ▸ m)).elim
        · exact (no (ab ▸ eq ▸ m)).elim
      | five =>
        have dv := of_decide_eq_true hx
        exact (ctx.five _ m op (eq ▸ dv)).elim
      | child13 =>
        have dv := of_decide_eq_true hx
        exact (n13 (ctx.child p m op 13 (by decide) (by decide) (eq ▸ dv))).elim
      | smaller a =>
        obtain ⟨pr,off,lt,dv⟩ := of_decide_eq_true hx
        have le := smallest _ pr off (eq ▸ dv)
        omega
      | red a =>
        obtain ⟨pr,ord,n5,mod,dv⟩ := of_decide_eq_true hx
        have ma := ctx.child _ m op a pr (by simp [ordinary] at ord;tauto) (eq ▸ dv)
        exact (ctx.red _ ma ord n5 mod).elim
      | square a =>
        obtain ⟨pr,ord,dv⟩ := of_decide_eq_true hx
        exact (ctx.square _ m op a pr ord (eq ▸ dv)).elim
    · let t := childValue r.prime r.entries.length
      have le : t≤p := by
        rw [eq]; dsimp [t,childValue]
        exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (by omega)) 1
      have tl : 2≤t := ok.2.2.2.2.2.2.1
      have cap : potential rows p≤((t+1:ℕ):ℚ)/((t-1:ℕ):ℚ) :=
        (bounds checked pp).2.trans (beta_decreasing tl le)
      have last := translate (u:=rowWeight r) (v:=(t+1,t-1)) (by omega : 0<r.prime) denom ok.2.2.2.2.2.2.2
      exact (mul_le_mul_of_nonneg_left cap (by positivity)).trans last
end OMA.Fixed1729.Certified
end

section
namespace OMA.Fixed1729.Certified
open Finset Weights
private theorem box (s : Finset (ℕ×ℕ×ℕ)) (a b c : ℕ)
    (lo : ∀z∈s,a≤z.1 ∧ b≤z.2.1 ∧ c≤z.2.2) :
    ∑z∈s,cubeWeight z ≤ 2*(((1/2:ℚ)^a/(1-1/2))*
      (((1/17:ℚ)^b/(1-1/17))*((1/29:ℚ)^c/(1-1/29)))) := by
  let X := s.image Prod.fst
  let Y := s.image fun z => z.2.1
  let Z := s.image fun z => z.2.2
  have hx := sum_powers X a (x:=(1/2:ℚ)) (by norm_num) (by norm_num) (by
    intro u hu; obtain ⟨z,hz,rfl⟩ := mem_image.mp hu; exact (lo z hz).1)
  have hy := sum_powers Y b (x:=(1/17:ℚ)) (by norm_num) (by norm_num) (by
    intro u hu; obtain ⟨z,hz,rfl⟩ := mem_image.mp hu; exact (lo z hz).2.1)
  have hz := sum_powers Z c (x:=(1/29:ℚ)) (by norm_num) (by norm_num) (by
    intro u hu; obtain ⟨z,hm,rfl⟩ := mem_image.mp hu; exact (lo z hm).2.2)
  have inc : s⊆X ×ˢ (Y ×ˢ Z) := fun z m => Finset.mem_product.mpr ⟨mem_image_of_mem _ m,
    Finset.mem_product.mpr ⟨mem_image_of_mem _ m,mem_image_of_mem _ m⟩⟩
  have bound := sum_le_sum_of_subset_of_nonneg (f:=cubeWeight) inc (by intros; dsimp [cubeWeight]; positivity)
  have eql : ∑z∈X ×ˢ (Y ×ˢ Z),cubeWeight z =
      2*((∑i∈X,(1/2:ℚ)^i)*((∑j∈Y,(1/17:ℚ)^j)*(∑k∈Z,(1/29:ℚ)^k))) := by
    simp only [cubeWeight,sum_product,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (s:=X) (t:=Y)]
    simp_rw [Finset.sum_comm (s:=X) (t:=Z)]
    rw [Finset.sum_comm (s:=Y) (t:=Z)]
  rw [eql] at bound
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul hx _ (by positivity) (by positivity)
  exact mul_le_mul hy hz (by positivity) (by positivity)
private theorem deficit_eq {p : ℕ} {z : ℕ×ℕ×ℕ} (eq : p+1=rootValue z) : deficit p=cubeWeight z := by
  have e : (p:ℚ)+1=(2:ℚ)^z.1*17^z.2.1*29^z.2.2 := by exact_mod_cast eq
  rw [deficit,e,cubeWeight]
  simp [div_eq_mul_inv,mul_assoc,mul_comm]
theorem roots {rows : List Row} {missing : ℕ} (checked : ∀r∈rows,rowOK rows missing r=true)
    (s small : Finset ℕ) (grid : Finset (ℕ×ℕ×ℕ)) (total : ℚ)
    (pr : ∀p∈s,p.Prime) (ps : ∀p∈small,p.Prime) (off3 : 3∉s) (absent : missing∉s)
    (shape : ∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=rootValue z ∧ 1≤z.1)
    (indices : ∀z∈grid,1≤z.1)
    (catalog : ∀z∈grid,(rootValue z-1).Prime → rootValue z-1=3 ∨ rootValue z-1=missing ∨ rootValue z-1∈small)
    (gs : ∑z∈grid,cubeWeight z=total) (pos : 493/224-total<1) :
    ∏p∈s,potential rows p ≤ (∏p∈small,potential rows p)/(1-(493/224-total)) := by
  classical
  let S := s.filter (fun p => p∈small)
  let A := s.filter (fun p => p∉small)
  have ex (p : ℕ) : ∃z : ℕ×ℕ×ℕ,p∈A → p+1=rootValue z ∧ 1≤z.1 := by
    by_cases h : p∈A
    · obtain ⟨z,e⟩ := shape p (mem_filter.mp h).1;exact ⟨z,fun _ => e⟩
    · exact ⟨(1,0,0),fun k => (h k).elim⟩
  choose f hf using ex
  let G := A.image f
  have inj : Set.InjOn f (A : Set ℕ) := by
    intro p mp q mq eq
    have ep := (hf p mp).1
    rw [eq,←(hf _ mq).1] at ep
    omega
  have dis : Disjoint G grid := by
    apply disjoint_left.mpr; intro z mg mz
    obtain ⟨p,mp,rfl⟩ := mem_image.mp mg
    obtain ⟨ms,out⟩ := mem_filter.mp mp
    have eq : rootValue (f p)-1=p := by rw [←(hf p mp).1];omega
    have cases := catalog (f p) mz (by rw [eq]; exact pr p ms)
    rw [eq] at cases
    rcases cases with e|e|e
    · exact off3 (e ▸ ms)
    · exact absent (e ▸ ms)
    · exact out e
  have full := box (G∪grid) 1 0 0 (by
    intro z mz
    refine ⟨?_,Nat.zero_le _,Nat.zero_le _⟩
    rcases mem_union.mp mz with mg|mg
    · obtain ⟨p,mp,rfl⟩ := mem_image.mp mg;exact (hf p mp).2
    · exact indices _ mg)
  rw [sum_union dis,gs] at full
  norm_num at full
  have conv : ∑p∈A,deficit p=∑z∈G,cubeWeight z := by
    rw [show G=A.image f by rfl,sum_image inj]
    exact sum_congr rfl (fun p mp => deficit_eq (hf _ mp).1)
  have big := product_bound A (fun p m => (pr p (mem_filter.mp m).1).two_le) pos
    (by rw [conv];linarith)
  have large : (∏p∈A,potential rows p) ≤ 1/(1-(493/224-total)) := by
    apply le_trans _ big
    apply Finset.prod_le_prod
    · intro p mp
      have lb := (bounds checked (pr p (mem_filter.mp mp).1)).1
      exact (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans lb
    · intro p mp;exact (bounds checked (pr p (mem_filter.mp mp).1)).2
  have little : (∏p∈S,potential rows p) ≤ ∏p∈small,potential rows p := by
    have sub : S⊆small := fun p mp => (mem_filter.mp mp).2
    have ee := Finset.prod_sdiff (f:=potential rows) sub
    have ones : 1 ≤ ∏p∈small\S,potential rows p := by
      apply Finset.one_le_prod
      intro p hp
      exact (le_add_of_nonneg_right (by positivity) : (1:ℚ)≤1+1/(p:ℚ)).trans (bounds checked (ps p (mem_sdiff.mp hp).1)).1
    have non : 0≤∏p∈S,potential rows p := Finset.prod_nonneg (fun p mp =>
      (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (bounds checked (ps p (sub mp))).1)
    rw [←ee]
    simpa using mul_le_mul_of_nonneg_right ones non
  rw [←prod_filter_mul_prod_filter_not s (fun p => p∈small)]
  change (∏p∈S,potential rows p)*(∏p∈A,potential rows p)≤_
  have an : 0≤∏p∈A,potential rows p := prod_nonneg (fun p m =>
    (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (bounds checked (pr p (mem_filter.mp m).1)).1)
  have sn : 0≤∏p∈small,potential rows p := prod_nonneg (fun p m =>
    (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (bounds checked (ps p m)).1)
  simpa only [div_eq_mul_inv,one_mul] using mul_le_mul little large an sn
end OMA.Fixed1729.Certified
end

section
namespace OMA.Fixed1729.Certified
open Finset
theorem impossible_prime {p d : ℕ} (lo : 1<d) (hi : d<p) (dv : d∣p) (pp : p.Prime) : False := by
  rcases (Nat.dvd_prime pp).mp dv with e|e <;> omega
theorem product_le {rows : List Row} {s : Finset ℕ} {a b : ℕ}
    (pos : 0<b) (den : ∀p∈s,0<(numden rows p).2)
    (test : (∏p∈s,(numden rows p).1)*b ≤ a*(∏p∈s,(numden rows p).2)) :
    ∏p∈s,potential rows p ≤ (a:ℚ)/b := by
  have db : 0 < ∏p∈s,(numden rows p).2 := Finset.prod_pos den
  have eb : (0:ℚ)<b := by exact_mod_cast pos
  have ed : (0:ℚ)<((∏p∈s,(numden rows p).2:ℕ):ℚ) := by exact_mod_cast db
  simp only [potential,Finset.prod_div_distrib,←Nat.cast_prod]
  rw [div_le_div_iff₀ ed eb]
  exact_mod_cast test
end OMA.Fixed1729.Certified
end

section
namespace OMA.Fixed1729.Certified.Plan67
open Finset
def r0 : Row := ⟨7,2298541,2000000,[.absent,.factor 5,.square 7,.five,.child13,.weight,.factor 5,.red 11,.five]⟩
def r1 : Row := ⟨31,105238659,100000000,[.weight]⟩
def r2 : Row := ⟨61,2038999,2000000,[.factor 11,.weight]⟩
def r3 : Row := ⟨127,1261103,1250000,[.factor 11,.factor 5,.smaller 7]⟩
def r4 : Row := ⟨223,6285073,6250000,[.factor 5]⟩
def r5 : Row := ⟨271,50327567,50000000,[.weight]⟩
def r6 : Row := ⟨433,25082807,25000000,[.factor 5]⟩
def r7 : Row := ⟨463,100316249,100000000,[.factor 5]⟩
def r8 : Row := ⟨487,20061119,20000000,[.factor 7]⟩
def r9 : Row := ⟨541,50142539,50000000,[.factor 23]⟩
def r10 : Row := ⟨853,100217401,100000000,[.factor 5]⟩
def r11 : Row := ⟨991,5010053,5000000,[.factor 7]⟩
def rows : List Row := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11]
private theorem check0 : rowOK rows 67 r0=true := by decide +kernel
private theorem check1 : rowOK rows 67 r1=true := by decide +kernel
private theorem check2 : rowOK rows 67 r2=true := by decide +kernel
private theorem check3 : rowOK rows 67 r3=true := by decide +kernel
private theorem check4 : rowOK rows 67 r4=true := by decide +kernel
private theorem check5 : rowOK rows 67 r5=true := by decide +kernel
private theorem check6 : rowOK rows 67 r6=true := by decide +kernel
private theorem check7 : rowOK rows 67 r7=true := by decide +kernel
private theorem check8 : rowOK rows 67 r8=true := by decide +kernel
private theorem check9 : rowOK rows 67 r9=true := by decide +kernel
private theorem check10 : rowOK rows 67 r10=true := by decide +kernel
private theorem check11 : rowOK rows 67 r11=true := by decide +kernel
theorem checked : ∀r∈rows,rowOK rows 67 r=true := by
  intro r m
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
end OMA.Fixed1729.Certified.Plan67
end

section
namespace OMA.Fixed1729.Certified.Plan67
open Finset
def small : Finset ℕ := {7,31,127,271,463,577,1087,2311,3943,8191}
def grid : Finset (ℕ×ℕ×ℕ) := {(1,0,0),(1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,2,0),(1,3,0),(2,0,0),(2,0,1),(2,0,2),(2,1,0),(2,1,1),(2,2,0),(3,0,0),(3,0,1),(3,0,2),(3,1,0),(3,1,1),(3,2,0),(4,0,0),(4,0,1),(4,1,0),(4,1,1),(4,2,0),(5,0,0),(5,0,1),(5,1,0),(5,2,0),(6,0,0),(6,0,1),(6,1,0),(7,0,0),(7,0,1),(7,1,0),(8,0,0),(8,0,1),(8,1,0),(9,0,0),(9,1,0),(10,0,0),(11,0,0),(12,0,0),(13,0,0)}
private theorem small_prime : ∀p∈small,p.Prime := by
  intro p mp
  simp only [small,mem_insert,mem_singleton] at mp
  rcases mp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
private theorem classify : ∀z∈grid,(Weights.rootValue z-1).Prime → Weights.rootValue z-1=3 ∨ Weights.rootValue z-1=67 ∨ Weights.rootValue z-1∈small := by
  intro z mz pp
  simp only [grid,mem_insert,mem_singleton] at mz
  rcases mz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Nat.not_prime_one pp).elim
  · exact (impossible_prime (p:=57) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1681) (d:=41) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=33) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=985) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=9825) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=115) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=3363) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=1971) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1155) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=231) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=6727) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=135) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · decide +kernel
  · exact (impossible_prime (p:=15) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · decide +kernel
  · exact (impossible_prime (p:=7887) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4623) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=927) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=543) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=9247) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=63) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1855) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · decide +kernel
  · exact (impossible_prime (p:=3711) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=2175) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=255) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=7423) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4351) (d:=19) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=511) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=8703) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1023) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=2047) (d:=23) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4095) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
private theorem small_le : ∏p∈small,potential rows p ≤ 1240657569831/1000000000000 := product_le (by decide) (by decide +kernel) (by decide +kernel)
private theorem gridWeight : ∑z∈grid,Weights.cubeWeight z=37210113239/16923987968 := by decide +kernel
def limit : ℚ := 12434327/10000000
theorem root_bound {s : Finset ℕ} (pr : ∀p∈s,p.Prime) (off3 : 3∉s) (off : 67∉s)
    (shape : ∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=Weights.rootValue z ∧ 1≤z.1) :
    ∏p∈s,potential rows p ≤ limit := by
  have H := roots checked s small grid _ pr small_prime off3 off shape (by decide +kernel)
    classify gridWeight (by norm_num)
  apply H.trans
  unfold limit
  have hh := small_le
  norm_num at hh ⊢
  linarith
theorem numeric : (1+1/(2:ℚ)^28)*(8/5*(290/289)*(1+1/(29:ℚ)^4))*limit < 2 := by norm_num [limit]
end OMA.Fixed1729.Certified.Plan67
end

section
namespace OMA.Fixed1729.Certified.Plan127
open Finset
def r0 : Row := ⟨7,14359619,12500000,[.absent,.factor 5,.square 7,.five,.child13,.weight,.factor 5,.red 11,.five]⟩
def r1 : Row := ⟨31,52573483,50000000,[.weight]⟩
def r2 : Row := ⟨61,101861123,100000000,[.factor 11,.weight,.weight]⟩
def r3 : Row := ⟨67,6347037,6250000,[.factor 7,.factor 5,.smaller 7,.factor 13,.child13,.weight,.factor 5,.factor 7,.factor 17]⟩
def r4 : Row := ⟨223,100517333,100000000,[.factor 5,.weight]⟩
def r5 : Row := ⟨271,50295171,50000000,[.weight]⟩
def r6 : Row := ⟨433,4010897,4000000,[.factor 5,.weight]⟩
def r7 : Row := ⟨463,100228511,100000000,[.factor 5,.factor 7,.smaller 7,.factor 47,.child13,.factor 5]⟩
def r8 : Row := ⟨487,100218201,100000000,[.factor 7,.factor 5,.factor 17,.five,.factor 11]⟩
def r9 : Row := ⟨541,25055131,25000000,[.factor 23,.weight]⟩
def r10 : Row := ⟨577,4010909,4000000,[.weight]⟩
def r11 : Row := ⟨601,4010493,4000000,[.weight]⟩
def r12 : Row := ⟨811,4008021,4000000,[.weight]⟩
def r13 : Row := ⟨853,4005777,4000000,[.factor 5,.weight]⟩
def r14 : Row := ⟨937,50086771,50000000,[.weight]⟩
def r15 : Row := ⟨991,25031513,25000000,[.factor 7,.weight]⟩
def r16 : Row := ⟨1021,100122459,100000000,[.factor 13]⟩
def r17 : Row := ⟨1063,50053293,50000000,[.factor 5,.factor 11,.factor 23]⟩
def r18 : Row := ⟨1087,100104509,100000000,[.factor 41,.factor 5,.smaller 7]⟩
def r19 : Row := ⟨1153,50049621,50000000,[.factor 5,.factor 23]⟩
def r20 : Row := ⟨1201,3127993,3125000,[.factor 7,.factor 13]⟩
def r21 : Row := ⟨1621,800617,800000,[.factor 7]⟩
def r22 : Row := ⟨1777,100068783,100000000,[.factor 11,.factor 5]⟩
def r23 : Row := ⟨1783,50034297,50000000,[.factor 5,.factor 17]⟩
def r24 : Row := ⟨1873,100066747,100000000,[.factor 5]⟩
def r25 : Row := ⟨1951,50032039,50000000,[.factor 47]⟩
def r26 : Row := ⟨2113,100059833,100000000,[.factor 5]⟩
def r27 : Row := ⟨2143,100059171,100000000,[.factor 5]⟩
def r28 : Row := ⟨2281,20015657,20000000,[.weight]⟩
def r29 : Row := ⟨2293,50028059,50000000,[.factor 5]⟩
def r30 : Row := ⟨2953,100046369,100000000,[.factor 5]⟩
def r31 : Row := ⟨3121,50022273,50000000,[.factor 79]⟩
def r32 : Row := ⟨3373,12505269,12500000,[.factor 5]⟩
def r33 : Row := ⟨3463,50020691,50000000,[.factor 5]⟩
def r34 : Row := ⟨3583,50020207,50000000,[.factor 5]⟩
def r35 : Row := ⟨3793,100038869,100000000,[.factor 5]⟩
def r36 : Row := ⟨3877,100051201,100000000,[.weight]⟩
def r37 : Row := ⟨3943,50018933,50000000,[.factor 5]⟩
def r38 : Row := ⟨3967,100050323,100000000,[.weight]⟩
def r39 : Row := ⟨4153,100036583,100000000,[.factor 5]⟩
def r40 : Row := ⟨4297,1563059,1562500,[.factor 13]⟩
def r41 : Row := ⟨4327,20007123,20000000,[.factor 17]⟩
def r42 : Row := ⟨4423,100035113,100000000,[.factor 5]⟩
def r43 : Row := ⟨4561,100034429,100000000,[.factor 7]⟩
def r44 : Row := ⟨6397,12503517,12500000,[.factor 11]⟩
def r45 : Row := ⟨6481,100027933,100000000,[.factor 13]⟩
def r46 : Row := ⟨6823,100027159,100000000,[.factor 5]⟩
def r47 : Row := ⟨7321,50013081,50000000,[.factor 11]⟩
def r48 : Row := ⟨7573,25006427,25000000,[.factor 5]⟩
def r49 : Row := ⟨7753,100025401,100000000,[.factor 5]⟩
def r50 : Row := ⟨7873,20005041,20000000,[.factor 5]⟩
def r51 : Row := ⟨7927,50012559,50000000,[.factor 83]⟩
def r52 : Row := ⟨7933,25006277,25000000,[.factor 5]⟩
def r53 : Row := ⟨7993,50012507,50000000,[.factor 5]⟩
def rows : List Row := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53]
private theorem check0 : rowOK rows 127 r0=true := by decide +kernel
private theorem check1 : rowOK rows 127 r1=true := by decide +kernel
private theorem check2 : rowOK rows 127 r2=true := by decide +kernel
private theorem check3 : rowOK rows 127 r3=true := by decide +kernel
private theorem check4 : rowOK rows 127 r4=true := by decide +kernel
private theorem check5 : rowOK rows 127 r5=true := by decide +kernel
private theorem check6 : rowOK rows 127 r6=true := by decide +kernel
private theorem check7 : rowOK rows 127 r7=true := by decide +kernel
private theorem check8 : rowOK rows 127 r8=true := by decide +kernel
private theorem check9 : rowOK rows 127 r9=true := by decide +kernel
private theorem check10 : rowOK rows 127 r10=true := by decide +kernel
private theorem check11 : rowOK rows 127 r11=true := by decide +kernel
private theorem check12 : rowOK rows 127 r12=true := by decide +kernel
private theorem check13 : rowOK rows 127 r13=true := by decide +kernel
private theorem check14 : rowOK rows 127 r14=true := by decide +kernel
private theorem check15 : rowOK rows 127 r15=true := by decide +kernel
private theorem check16 : rowOK rows 127 r16=true := by decide +kernel
private theorem check17 : rowOK rows 127 r17=true := by decide +kernel
private theorem check18 : rowOK rows 127 r18=true := by decide +kernel
private theorem check19 : rowOK rows 127 r19=true := by decide +kernel
private theorem check20 : rowOK rows 127 r20=true := by decide +kernel
private theorem check21 : rowOK rows 127 r21=true := by decide +kernel
private theorem check22 : rowOK rows 127 r22=true := by decide +kernel
private theorem check23 : rowOK rows 127 r23=true := by decide +kernel
private theorem check24 : rowOK rows 127 r24=true := by decide +kernel
private theorem check25 : rowOK rows 127 r25=true := by decide +kernel
private theorem check26 : rowOK rows 127 r26=true := by decide +kernel
private theorem check27 : rowOK rows 127 r27=true := by decide +kernel
private theorem check28 : rowOK rows 127 r28=true := by decide +kernel
private theorem check29 : rowOK rows 127 r29=true := by decide +kernel
private theorem check30 : rowOK rows 127 r30=true := by decide +kernel
private theorem check31 : rowOK rows 127 r31=true := by decide +kernel
private theorem check32 : rowOK rows 127 r32=true := by decide +kernel
private theorem check33 : rowOK rows 127 r33=true := by decide +kernel
private theorem check34 : rowOK rows 127 r34=true := by decide +kernel
private theorem check35 : rowOK rows 127 r35=true := by decide +kernel
private theorem check36 : rowOK rows 127 r36=true := by decide +kernel
private theorem check37 : rowOK rows 127 r37=true := by decide +kernel
private theorem check38 : rowOK rows 127 r38=true := by decide +kernel
private theorem check39 : rowOK rows 127 r39=true := by decide +kernel
private theorem check40 : rowOK rows 127 r40=true := by decide +kernel
private theorem check41 : rowOK rows 127 r41=true := by decide +kernel
private theorem check42 : rowOK rows 127 r42=true := by decide +kernel
private theorem check43 : rowOK rows 127 r43=true := by decide +kernel
private theorem check44 : rowOK rows 127 r44=true := by decide +kernel
private theorem check45 : rowOK rows 127 r45=true := by decide +kernel
private theorem check46 : rowOK rows 127 r46=true := by decide +kernel
private theorem check47 : rowOK rows 127 r47=true := by decide +kernel
private theorem check48 : rowOK rows 127 r48=true := by decide +kernel
private theorem check49 : rowOK rows 127 r49=true := by decide +kernel
private theorem check50 : rowOK rows 127 r50=true := by decide +kernel
private theorem check51 : rowOK rows 127 r51=true := by decide +kernel
private theorem check52 : rowOK rows 127 r52=true := by decide +kernel
private theorem check53 : rowOK rows 127 r53=true := by decide +kernel
theorem checked : ∀r∈rows,rowOK rows 127 r=true := by
  intro r m
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
end OMA.Fixed1729.Certified.Plan127
end

section
namespace OMA.Fixed1729.Certified.Plan127
open Finset
def small : Finset ℕ := {7,31,67,271,463,577,1087,2311,3943,8191}
def grid : Finset (ℕ×ℕ×ℕ) := {(1,0,0),(1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,1,2),(1,2,0),(1,2,1),(1,3,0),(2,0,0),(2,0,1),(2,0,2),(2,1,0),(2,1,1),(2,2,0),(2,3,0),(3,0,0),(3,0,1),(3,0,2),(3,1,0),(3,1,1),(3,2,0),(4,0,0),(4,0,1),(4,0,2),(4,1,0),(4,1,1),(4,2,0),(5,0,0),(5,0,1),(5,0,2),(5,1,0),(5,1,1),(5,2,0),(6,0,0),(6,0,1),(6,1,0),(6,1,1),(6,2,0),(7,0,0),(7,0,1),(7,1,0),(8,0,0),(8,0,1),(8,1,0),(9,0,0),(9,0,1),(9,1,0),(10,0,0),(10,0,1),(10,1,0),(11,0,0),(12,0,0),(13,0,0),(14,0,0),(15,0,0)}
private theorem small_prime : ∀p∈small,p.Prime := by
  intro p mp
  simp only [small,mem_insert,mem_singleton] at mp
  rcases mp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
private theorem classify : ∀z∈grid,(Weights.rootValue z-1).Prime → Weights.rootValue z-1=3 ∨ Weights.rootValue z-1=127 ∨ Weights.rootValue z-1∈small := by
  intro z mz pp
  simp only [grid,mem_insert,mem_singleton] at mz
  rcases mz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Nat.not_prime_one pp).elim
  · exact (impossible_prime (p:=57) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1681) (d:=41) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=33) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=985) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=28593) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=16761) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=9825) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=115) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=3363) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=1971) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1155) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=19651) (d:=43) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=231) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=6727) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=135) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · decide +kernel
  · exact (impossible_prime (p:=15) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=13455) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=7887) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4623) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=927) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=26911) (d:=17) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=543) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=15775) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=9247) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=63) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1855) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=31551) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=18495) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=3711) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=2175) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=255) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=7423) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4351) (d:=19) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=511) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=14847) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=8703) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1023) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=29695) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=17407) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=2047) (d:=23) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4095) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=16383) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=32767) (d:=7) (by decide) (by decide) (by decide) pp).elim
private theorem small_le : ∏p∈small,potential rows p ≤ 1243228603149/1000000000000 := product_le (by decide) (by decide +kernel) (by decide +kernel)
private theorem gridWeight : ∑z∈grid,Weights.cubeWeight z=148929291591/67695951872 := by decide +kernel
def limit : ℚ := 777733/625000
theorem root_bound {s : Finset ℕ} (pr : ∀p∈s,p.Prime) (off3 : 3∉s) (off : 127∉s)
    (shape : ∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=Weights.rootValue z ∧ 1≤z.1) :
    ∏p∈s,potential rows p ≤ limit := by
  have H := roots checked s small grid _ pr small_prime off3 off shape (by decide +kernel)
    classify gridWeight (by norm_num)
  apply H.trans
  unfold limit
  have hh := small_le
  norm_num at hh ⊢
  linarith
theorem numeric : (1+1/(2:ℚ)^28)*(8/5*(290/289)*(1+1/(29:ℚ)^4))*limit < 2 := by norm_num [limit]
end OMA.Fixed1729.Certified.Plan127
end

section
namespace OMA.Fixed1729
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_dvd_of_isUnitaryPerfect kernel_balance one_add_pow_dvd_of_odd_mul master_gen one_add_le_B prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq le_fact_of_sq two_src)
private theorem m26Leaf_form {r : ℕ} (pp : r.Prime) (r2 : r≠2)
    (allowed : ∀c : ℕ,c.Prime → c∣r+1 → c∈({2,17,29}:Finset ℕ)) :
    ∃z : ℕ×ℕ×ℕ,r+1=Weights.rootValue z ∧ 1≤z.1 := by
  let M := r+1
  have nz : M≠0 := Nat.succ_ne_zero _
  have sub : M.primeFactors⊆({2,17,29}:Finset ℕ) := fun c mc =>
    allowed c (Nat.prime_of_mem_primeFactors mc) (Nat.dvd_of_mem_primeFactors mc)
  have d : 2∣M := by obtain ⟨k,hk⟩ := pp.odd_of_ne_two r2; exact ⟨k+1,by dsimp [M];omega⟩
  have p2 : 2∈M.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d,nz⟩
  have val : 1≤M.factorization 2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos p2
  have ext : (∏c∈M.primeFactors,c^M.factorization c) =
      ∏c∈({2,17,29}:Finset ℕ),c^M.factorization c := prod_subset sub (by
    intro c _ off
    have notsupport : c∉M.factorization.support := by rwa [Nat.support_factorization]
    rw [Finsupp.notMem_support_iff.mp notsupport,pow_zero])
  refine ⟨(M.factorization 2,M.factorization 17,M.factorization 29),?_,val⟩
  change M=2^M.factorization 2*17^M.factorization 17*29^M.factorization 29
  rw [prod_primeFactors_pow_self nz] at ext
  simpa [mul_assoc] using ext
private theorem m26Kernel_factors {b e c : ℕ} (pp : c.Prime) (dvd : c∣15*17^b*29^e) :
    c∈({3,5,17,29}:Finset ℕ) := by
  rcases pp.dvd_mul.mp dvd with d|d
  · rcases pp.dvd_mul.mp d with v|v
    · rcases pp.dvd_mul.mp (show c∣3*5 from v) with t|t
      · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp t; simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_five).mp t; simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 17)).mp (pp.dvd_of_dvd_pow v); simp [this]
  · have := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 29)).mp (pp.dvd_of_dvd_pow d); simp [this]
private theorem consequence {rows : List Certified.Row} {missing : ℕ} {limit : ℚ}
    (checked : ∀r∈rows,Certified.rowOK rows missing r=true)
    (mass : ∀{s : Finset ℕ},(∀p∈s,p.Prime) → 3∉s → missing∉s →
      (∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=Weights.rootValue z ∧ 1≤z.1) →
      ∏p∈s,Certified.potential rows p ≤ limit)
    (numeric : (1+1/(2:ℚ)^28)*(8/5*(290/289)*(1+1/(29:ℚ)^4))*limit < 2)
    {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q)
    (ha : padicValNat 2 n%8=4) (three : n.factorization 3=1) (no13 : 13∉n.primeFactors) : missing∈n.primeFactors := by
  classical
  by_contra no
  have rule := raw_rules h spec card m17 v q9 uq
  have dyadic := dyadic_floor h spec card m17 v q9 uq ha three
  have eindex := exponent29 h spec card m17 v q9 uq
  obtain ⟨pair,rfl,p29,p5,five,_,_⟩ := support h spec card m17 v q9 uq
  let N : Finset ℕ := {3,5,17,29}
  let P := (n.primeFactors.erase 2).filter (fun r => r∉N)
  let a := n.factorization 2
  let b := n.factorization 17
  let e := n.factorization 29
  have b2 : 2≤b := ((by decide : Nat.Prime 17).pow_dvd_iff_le_factorization h.2.ne').mp ((spec _).mp m17).2.2
  have e2 : 2≤e := ((by decide : Nat.Prime 29).pow_dvd_iff_le_factorization h.2.ne').mp
    ((spec 29).mp (by simp [pair])).2.2
  have e4 : 4≤e := by
    change 1024∣e at eindex
    obtain ⟨k,ek⟩ := eindex;omega
  have a28 : 28≤a := dyadic
  have p17 : 17∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans ((spec 17).mp m17).2.2,h.2.ne'⟩
  have p3 : 3∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,three]; decide
  have pres : N⊆n.primeFactors := by
    intro p m
    simp only [N,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl <;> assumption
  have pProps (r:ℕ) (m:r∈P) : r∈n.primeFactors ∧ r≠2 ∧ r∉N :=
    ⟨mem_of_mem_erase (mem_filter.mp m).1,ne_of_mem_erase (mem_filter.mp m).1,(mem_filter.mp m).2⟩
  have prime (r:ℕ) (m:r∈P) : r.Prime ∧ r≠2 :=
    ⟨Nat.prime_of_mem_primeFactors (pProps r m).1,(pProps r m).2.1⟩
  have indexOne (r : ℕ) (mr : r∈n.primeFactors) (r2 : r≠2) (off : r∉N) : n.factorization r=1 :=
    simple h spec pair mr r2 (by rintro rfl;exact off (by decide)) (by rintro rfl;exact off (by decide))
  have specN : (n.primeFactors.erase 2).filter (fun r => r∈N)=N := by
    ext r
    simp only [mem_filter,mem_erase]
    exact ⟨And.right,fun m => ⟨⟨by rintro rfl; exact (by decide : (2:ℕ)∉N) m,pres m⟩,m⟩⟩
  have eq := kernel_balance (N:=N) h (two_dvd_of_isUnitaryPerfect h) indexOne
  rw [specN] at eq
  change (2^a+1)*(∏z∈N,(1+z^n.factorization z))*∏p∈P,(p+1) =
    2^(a+1)*(∏z∈N,z^n.factorization z)*∏p∈P,p at eq
  have mtop : ∏z∈N,(1+z^n.factorization z)=24*(1+17^b)*(1+29^e) := by
    simp [N,three,five,b,e];ring
  have mbot : ∏z∈N,z^n.factorization z=15*17^b*29^e := by
    simp [N,three,five,b,e];ring
  rw [mtop,mbot] at eq
  have residue (p : ℕ) (mp : p∈P) : p%3=1 := by
    obtain ⟨m,r2,off⟩ := pProps p mp
    have pp := Nat.prime_of_mem_primeFactors m
    have mod : p%3≠2 := fun bad => off ((uq p m bad (by rw [indexOne p m r2 off])) ▸
      (by decide : (5:ℕ)∈N))
    have nz : p%3≠0 := by
      intro div
      have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero div)
      exact off (e ▸ (by decide : (3:ℕ)∈N))
    omega
  obtain ⟨L,sub,root,lower⟩ := master_gen prime (N:=N) (K:=15*17^b*29^e)
    (fun _ => m26Kernel_factors) (by positivity) eq (Certified.potential rows)
    (fun p m => Certified.bounds checked (prime p m).1) (by
      intro p mp c _ dv select diff
      obtain ⟨m,p2,off⟩ := pProps p mp
      have op : ordinary p := by
        intro ins
        simp only [mem_insert,mem_singleton] at ins
        rcases ins with rfl|rfl|rfl
        · exact p2 rfl
        · exact off (by decide)
        · exact off (by decide)
      apply Certified.step checked rule m op (prime p mp).1 p2 (residue p mp) no13 no dv _ diff
      intro u primeU avoid hit
      have u2 : u≠2 := fun e => avoid (e ▸ (by decide : (2:ℕ)∈({2,3,5,17,29}:Finset ℕ)))
      have un : u∉N := by
        intro mN
        have inc : N ⊆ ({2,3,5,17,29}:Finset ℕ) := by decide
        exact avoid (inc mN)
      exact select u primeU u2 un hit)
  have fiveSrc : 5∣1+17^n.factorization 17 := (by decide : 5∣1+17^2).trans
    (one_add_pow_dvd_of_odd_mul (phase17 h spec m17 v))
  have free5 (r : ℕ) (mr : r∈P) : ¬5∣r+1 := by
    intro dv
    obtain ⟨m,r2,off⟩ := pProps r mr
    have ne : r≠17 := by rintro rfl;exact off (by decide)
    have sq := two_src h m p17 ne (by rw [indexOne r m r2 off,pow_one,add_comm];exact dv) fiveSrc
    have bound := le_fact_of_sq h.2.ne' (by decide : Nat.Prime 5) (by decide) sq
    omega
  have free3 (r : ℕ) (mr : r∈P) : ¬3∣r+1 := by
    intro dv
    obtain ⟨m,r2,off⟩ := pProps r mr
    have same := uq r m (by omega) (by rw [indexOne r m r2 off])
    exact off (same ▸ (by decide : (5:ℕ)∈N))
  have upper := mass (s:=L) (fun p m => (prime p (sub m)).1)
    (fun m => (pProps 3 (sub m)).2.2 (by decide)) (fun m => no (pProps missing (sub m)).1)
    (fun r mr => m26Leaf_form (prime r (sub mr)).1 (prime r (sub mr)).2 (by
      intro c cp dv
      by_cases c2 : c=2
      · simp [c2]
      have mv := root r mr c cp c2 dv
      simp only [N,mem_insert,mem_singleton] at mv
      rcases mv with rfl|rfl|rfl|rfl
      · exact ((free3 r (sub mr)) dv).elim
      · exact ((free5 r (sub mr)) dv).elim
      · decide
      · decide))
  have ratio : ((24*(1+17^b)*(1+29^e) : ℕ) : ℚ)/(15*17^b*29^e : ℕ) =
      (8/5:ℚ)*(1+1/(17:ℚ)^b)*(1+1/(29:ℚ)^e) := by
    push_cast
    field_simp
    ring
  rw [ratio] at lower
  have aa : 1+1/(2:ℚ)^a ≤ 1+1/(2:ℚ)^28 := by gcongr;norm_num
  have bb : 1+1/(17:ℚ)^b≤290/289 := calc
    _ ≤ 1+1/(17:ℚ)^2 := by gcongr; norm_num
    _ = _ := by norm_num
  have ee : 1+1/(29:ℚ)^e ≤ 1+1/(29:ℚ)^4 := by gcongr;norm_num
  have mass_non : 0 ≤ ∏p∈L,Certified.potential rows p := Finset.prod_nonneg (fun p mp =>
    (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (Certified.bounds checked (prime p (sub mp)).1).1)
  have cap : (1+1/(2:ℚ)^a)*(8/5*(1+1/(17:ℚ)^b)*(1+1/(29:ℚ)^e))*
      (∏r∈L,Certified.potential rows r) ≤
      (1+1/(2:ℚ)^28)*(8/5*(290/289)*(1+1/(29:ℚ)^4))*limit := by gcongr
  linarith
theorem mandatory_when_no13 {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q)
    (ha : padicValNat 2 n%8=4) (three : n.factorization 3=1) (no13 : 13∉n.primeFactors) :
    31∈n.primeFactors ∧ 67∈n.primeFactors ∧ 127∈n.primeFactors := by
  refine ⟨(thirteen_or_thirtyone h spec card m17 v q9 uq ha three).resolve_left no13,?_,?_⟩
  · exact consequence Certified.Plan67.checked Certified.Plan67.root_bound Certified.Plan67.numeric
      h spec card m17 v q9 uq ha three no13
  · exact consequence Certified.Plan127.checked Certified.Plan127.root_bound Certified.Plan127.numeric
      h spec card m17 v q9 uq ha three no13
end OMA.Fixed1729
end

section
namespace OMA.Fixed1729.Certified.PlanSparse17
open Finset
def r0 : Row := ⟨7,57460019,50000000,[.absent,.factor 5,.square 7,.five,.child13,.weight,.factor 5,.red 11,.five]⟩
def r1 : Row := ⟨31,105186053,100000000,[.weight]⟩
def r2 : Row := ⟨61,25474747,25000000,[.factor 11,.weight]⟩
def r3 : Row := ⟨67,50793651,50000000,[.factor 7,.factor 5,.smaller 7,.factor 13,.child13]⟩
def r4 : Row := ⟨127,6302363,6250000,[.factor 11,.factor 5,.smaller 7,.five,.child13]⟩
def r5 : Row := ⟨223,100555033,100000000,[.factor 5,.weight]⟩
def r6 : Row := ⟨271,100604819,100000000,[.weight]⟩
def r7 : Row := ⟨433,100288851,100000000,[.factor 5]⟩
def r8 : Row := ⟨463,12533263,12500000,[.factor 5,.factor 7]⟩
def r9 : Row := ⟨487,20051091,20000000,[.factor 7,.factor 5]⟩
def r10 : Row := ⟨541,25058737,25000000,[.factor 23]⟩
def r11 : Row := ⟨577,20062067,20000000,[.weight]⟩
def r12 : Row := ⟨601,100299931,100000000,[.weight]⟩
def r13 : Row := ⟨811,100235177,100000000,[.weight]⟩
def r14 : Row := ⟨853,20033461,20000000,[.factor 5]⟩
def r15 : Row := ⟨937,12526283,12500000,[.weight]⟩
def r16 : Row := ⟨991,25037743,25000000,[.factor 7]⟩
def r17 : Row := ⟨1021,20029601,20000000,[.factor 13]⟩
def r18 : Row := ⟨1063,100144133,100000000,[.factor 5]⟩
def r19 : Row := ⟨1087,20028411,20000000,[.factor 41]⟩
def r20 : Row := ⟨1153,100136787,100000000,[.factor 5]⟩
def r21 : Row := ⟨1201,100133319,100000000,[.factor 7]⟩
def r22 : Row := ⟨1621,50055867,50000000,[.factor 7]⟩
def r23 : Row := ⟨1777,25026579,25000000,[.factor 11]⟩
def r24 : Row := ⟨1783,50053063,50000000,[.factor 5]⟩
def r25 : Row := ⟨1873,10010343,10000000,[.factor 5]⟩
def r26 : Row := ⟨1951,50050647,50000000,[.factor 47]⟩
def rows : List Row := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26]
private theorem check0 : rowOK rows 0 r0=true := by decide +kernel
private theorem check1 : rowOK rows 0 r1=true := by decide +kernel
private theorem check2 : rowOK rows 0 r2=true := by decide +kernel
private theorem check3 : rowOK rows 0 r3=true := by decide +kernel
private theorem check4 : rowOK rows 0 r4=true := by decide +kernel
private theorem check5 : rowOK rows 0 r5=true := by decide +kernel
private theorem check6 : rowOK rows 0 r6=true := by decide +kernel
private theorem check7 : rowOK rows 0 r7=true := by decide +kernel
private theorem check8 : rowOK rows 0 r8=true := by decide +kernel
private theorem check9 : rowOK rows 0 r9=true := by decide +kernel
private theorem check10 : rowOK rows 0 r10=true := by decide +kernel
private theorem check11 : rowOK rows 0 r11=true := by decide +kernel
private theorem check12 : rowOK rows 0 r12=true := by decide +kernel
private theorem check13 : rowOK rows 0 r13=true := by decide +kernel
private theorem check14 : rowOK rows 0 r14=true := by decide +kernel
private theorem check15 : rowOK rows 0 r15=true := by decide +kernel
private theorem check16 : rowOK rows 0 r16=true := by decide +kernel
private theorem check17 : rowOK rows 0 r17=true := by decide +kernel
private theorem check18 : rowOK rows 0 r18=true := by decide +kernel
private theorem check19 : rowOK rows 0 r19=true := by decide +kernel
private theorem check20 : rowOK rows 0 r20=true := by decide +kernel
private theorem check21 : rowOK rows 0 r21=true := by decide +kernel
private theorem check22 : rowOK rows 0 r22=true := by decide +kernel
private theorem check23 : rowOK rows 0 r23=true := by decide +kernel
private theorem check24 : rowOK rows 0 r24=true := by decide +kernel
private theorem check25 : rowOK rows 0 r25=true := by decide +kernel
private theorem check26 : rowOK rows 0 r26=true := by decide +kernel
theorem checked : ∀r∈rows,rowOK rows 0 r=true := by
  intro r m
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
end OMA.Fixed1729.Certified.PlanSparse17
end

section
namespace OMA.Fixed1729.Certified.Sparse
open Finset Weights
private theorem box (s : Finset (ℕ×ℕ×ℕ)) (a b c : ℕ)
    (lo : ∀z∈s,a≤z.1 ∧ b≤z.2.1 ∧ c≤z.2.2) :
    ∑z∈s,cubeWeight z ≤ 2*(((1/2:ℚ)^a/(1-1/2))*
      (((1/17:ℚ)^b/(1-1/17))*((1/29:ℚ)^c/(1-1/29)))) := by
  let X := s.image Prod.fst
  let Y := s.image fun z => z.2.1
  let Z := s.image fun z => z.2.2
  have hx := sum_powers X a (x:=(1/2:ℚ)) (by norm_num) (by norm_num) (by
    intro u hu; obtain ⟨z,hz,rfl⟩ := mem_image.mp hu; exact (lo z hz).1)
  have hy := sum_powers Y b (x:=(1/17:ℚ)) (by norm_num) (by norm_num) (by
    intro u hu; obtain ⟨z,hz,rfl⟩ := mem_image.mp hu; exact (lo z hz).2.1)
  have hz := sum_powers Z c (x:=(1/29:ℚ)) (by norm_num) (by norm_num) (by
    intro u hu; obtain ⟨z,hm,rfl⟩ := mem_image.mp hu; exact (lo z hm).2.2)
  have inc : s⊆X ×ˢ (Y ×ˢ Z) := fun z m => Finset.mem_product.mpr ⟨mem_image_of_mem _ m,
    Finset.mem_product.mpr ⟨mem_image_of_mem _ m,mem_image_of_mem _ m⟩⟩
  have bound := sum_le_sum_of_subset_of_nonneg (f:=cubeWeight) inc (by intros; dsimp [cubeWeight]; positivity)
  have eql : ∑z∈X ×ˢ (Y ×ˢ Z),cubeWeight z =
      2*((∑i∈X,(1/2:ℚ)^i)*((∑j∈Y,(1/17:ℚ)^j)*(∑k∈Z,(1/29:ℚ)^k))) := by
    simp only [cubeWeight,sum_product,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (s:=X) (t:=Y)]
    simp_rw [Finset.sum_comm (s:=X) (t:=Z)]
    rw [Finset.sum_comm (s:=Y) (t:=Z)]
  rw [eql] at bound
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul hx _ (by positivity) (by positivity)
  exact mul_le_mul hy hz (by positivity) (by positivity)
private theorem deficit_eq {p : ℕ} {z : ℕ×ℕ×ℕ} (eq : p+1=rootValue z) : deficit p=cubeWeight z := by
  have e : (p:ℚ)+1=(2:ℚ)^z.1*17^z.2.1*29^z.2.2 := by exact_mod_cast eq
  rw [deficit,e,cubeWeight]
  simp [div_eq_mul_inv,mul_assoc,mul_comm]
theorem roots_present {rows : List Row} {missing : ℕ} (checked : ∀r∈rows,rowOK rows missing r=true)
    (s small : Finset ℕ) (grid : Finset (ℕ×ℕ×ℕ)) (total : ℚ)
    (pr : ∀p∈s,p.Prime) (ps : ∀p∈small,p.Prime) (off3 : 3∉s) (absent : missing∉s)
    (shape : ∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=rootValue z ∧ 1≤z.1)
    (indices : ∀z∈grid,1≤z.1)
    (catalog : ∀z∈grid,rootValue z-1∈s → (rootValue z-1).Prime → rootValue z-1=3 ∨ rootValue z-1=missing ∨ rootValue z-1∈small)
    (gs : ∑z∈grid,cubeWeight z=total) (pos : 493/224-total<1) :
    ∏p∈s,potential rows p ≤ (∏p∈small,potential rows p)/(1-(493/224-total)) := by
  classical
  let S := s.filter (fun p => p∈small)
  let A := s.filter (fun p => p∉small)
  have ex (p : ℕ) : ∃z : ℕ×ℕ×ℕ,p∈A → p+1=rootValue z ∧ 1≤z.1 := by
    by_cases h : p∈A
    · obtain ⟨z,e⟩ := shape p (mem_filter.mp h).1;exact ⟨z,fun _ => e⟩
    · exact ⟨(1,0,0),fun k => (h k).elim⟩
  choose f hf using ex
  let G := A.image f
  have inj : Set.InjOn f (A : Set ℕ) := by
    intro p mp q mq eq
    have ep := (hf p mp).1
    rw [eq,←(hf _ mq).1] at ep
    omega
  have dis : Disjoint G grid := by
    apply disjoint_left.mpr; intro z mg mz
    obtain ⟨p,mp,rfl⟩ := mem_image.mp mg
    obtain ⟨ms,out⟩ := mem_filter.mp mp
    have eq : rootValue (f p)-1=p := by rw [←(hf p mp).1];omega
    have cases := catalog (f p) mz (by rw [eq]; exact ms) (by rw [eq]; exact pr p ms)
    rw [eq] at cases
    rcases cases with e|e|e
    · exact off3 (e ▸ ms)
    · exact absent (e ▸ ms)
    · exact out e
  have full := box (G∪grid) 1 0 0 (by
    intro z mz
    refine ⟨?_,Nat.zero_le _,Nat.zero_le _⟩
    rcases mem_union.mp mz with mg|mg
    · obtain ⟨p,mp,rfl⟩ := mem_image.mp mg;exact (hf p mp).2
    · exact indices _ mg)
  rw [sum_union dis,gs] at full
  norm_num at full
  have conv : ∑p∈A,deficit p=∑z∈G,cubeWeight z := by
    rw [show G=A.image f by rfl,sum_image inj]
    exact sum_congr rfl (fun p mp => deficit_eq (hf _ mp).1)
  have big := product_bound A (fun p m => (pr p (mem_filter.mp m).1).two_le) pos
    (by rw [conv];linarith)
  have large : (∏p∈A,potential rows p) ≤ 1/(1-(493/224-total)) := by
    apply le_trans _ big
    apply Finset.prod_le_prod
    · intro p mp
      have lb := (bounds checked (pr p (mem_filter.mp mp).1)).1
      exact (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans lb
    · intro p mp;exact (bounds checked (pr p (mem_filter.mp mp).1)).2
  have little : (∏p∈S,potential rows p) ≤ ∏p∈small,potential rows p := by
    have sub : S⊆small := fun p mp => (mem_filter.mp mp).2
    have ee := Finset.prod_sdiff (f:=potential rows) sub
    have ones : 1 ≤ ∏p∈small\S,potential rows p := by
      apply Finset.one_le_prod
      intro p hp
      exact (le_add_of_nonneg_right (by positivity) : (1:ℚ)≤1+1/(p:ℚ)).trans (bounds checked (ps p (mem_sdiff.mp hp).1)).1
    have non : 0≤∏p∈S,potential rows p := Finset.prod_nonneg (fun p mp =>
      (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (bounds checked (ps p (sub mp))).1)
    rw [←ee]
    simpa using mul_le_mul_of_nonneg_right ones non
  rw [←prod_filter_mul_prod_filter_not s (fun p => p∈small)]
  change (∏p∈S,potential rows p)*(∏p∈A,potential rows p)≤_
  have an : 0≤∏p∈A,potential rows p := prod_nonneg (fun p m =>
    (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (bounds checked (pr p (mem_filter.mp m).1)).1)
  have sn : 0≤∏p∈small,potential rows p := prod_nonneg (fun p m =>
    (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (bounds checked (ps p m)).1)
  simpa only [div_eq_mul_inv,one_mul] using mul_le_mul little large an sn
theorem at_most_one {rows : List Row} {missing : ℕ}
    (checked : ∀r∈rows,rowOK rows missing r=true) {s : Finset ℕ}
    (pr : ∀p∈s,p.Prime) (off3 : 3∉s) (off : missing∉s)
    (shape : ∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=rootValue z ∧ 1≤z.1)
    (unique : ∀p∈s,∀q∈s,17∣p+1 → 17∣q+1 → p=q)
    (base keys : Finset ℕ) (grid : Finset (ℕ×ℕ×ℕ)) (total tag : ℚ)
    (keysNon : keys.Nonempty) (keyDv : ∀p∈keys,17∣p+1)
    (apart : Disjoint keys base) (primeBase : ∀p∈base,p.Prime) (primeKeys : ∀p∈keys,p.Prime)
    (keyCap : ∀p∈keys,potential rows p≤tag)
    (indices : ∀z∈grid,1≤z.1)
    (cat : ∀z∈grid,(rootValue z-1).Prime → rootValue z-1=3 ∨ rootValue z-1=missing ∨
      rootValue z-1∈base ∨ rootValue z-1∈keys)
    (gs : ∑z∈grid,cubeWeight z=total) (pos : 493/224-total<1) :
    ∏p∈s,potential rows p ≤ (tag*(∏p∈base,potential rows p))/(1-(493/224-total)) := by
  classical
  have rep : ∃x∈keys,∀p∈keys,p∈s → p=x := by
    by_cases active : ∃x∈keys,x∈s
    · obtain ⟨x,mx,sx⟩ := active
      exact ⟨x,mx,fun p mp sp => unique p sp x sx (keyDv p mp) (keyDv x mx)⟩
    · obtain ⟨x,mx⟩ := keysNon
      exact ⟨x,mx,fun p mp sp => (active ⟨p,mp,sp⟩).elim⟩
  obtain ⟨x,mx,select⟩ := rep
  have xx : x∉base := fun b => disjoint_left.mp apart mx b
  have cap := roots_present checked s (insert x base) grid total pr (fun p mp => by
    rcases mem_insert.mp mp with rfl|mb
    · exact primeKeys _ mx
    · exact primeBase p mb) off3 off shape indices (by
      intro z mz ms pp
      rcases cat z mz pp with three|no|finite|key
      · exact Or.inl three
      · exact Or.inr (Or.inl no)
      · exact Or.inr (Or.inr (mem_insert_of_mem finite))
      · exact Or.inr (Or.inr (mem_insert.mpr (Or.inl (select _ key ms))))) gs pos
  rw [prod_insert xx] at cap
  apply cap.trans
  apply div_le_div_of_nonneg_right _ (by linarith)
  exact mul_le_mul_of_nonneg_right (keyCap x mx) (prod_nonneg (fun p mp =>
    (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (bounds checked (primeBase p mp)).1))
end OMA.Fixed1729.Certified.Sparse
end

section
namespace OMA.Fixed1729.Certified.PlanSparse17
open Finset
def small : Finset ℕ := {7,31,67,127,271,463,577,1087,2311,3943,8191}
def base : Finset ℕ := {7,31,127,463,8191}
def keys : Finset ℕ := {67,271,577,1087,2311,3943}
def tag : ℚ := 50793651/50000000
def grid : Finset (ℕ×ℕ×ℕ) := {(1,0,0),(1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,2,0),(1,3,0),(2,0,0),(2,0,1),(2,0,2),(2,1,0),(2,1,1),(2,2,0),(3,0,0),(3,0,1),(3,0,2),(3,1,0),(3,1,1),(3,2,0),(4,0,0),(4,0,1),(4,0,2),(4,1,0),(4,1,1),(4,2,0),(5,0,0),(5,0,1),(5,1,0),(5,1,1),(5,2,0),(6,0,0),(6,0,1),(6,1,0),(7,0,0),(7,0,1),(7,1,0),(8,0,0),(8,0,1),(8,1,0),(9,0,0),(9,0,1),(9,1,0),(10,0,0),(11,0,0),(12,0,0),(13,0,0),(14,0,0)}
private theorem small_prime : ∀p∈small,p.Prime := by
  intro p mp
  simp only [small,mem_insert,mem_singleton] at mp
  rcases mp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
private theorem classify : ∀z∈grid,(Weights.rootValue z-1).Prime → Weights.rootValue z-1=3 ∨ Weights.rootValue z-1=0 ∨ Weights.rootValue z-1∈small := by
  intro z mz pp
  simp only [grid,mem_insert,mem_singleton] at mz
  rcases mz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Nat.not_prime_one pp).elim
  · exact (impossible_prime (p:=57) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1681) (d:=41) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=33) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=985) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=9825) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=115) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=3363) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=1971) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1155) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=231) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=6727) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=135) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · decide +kernel
  · exact (impossible_prime (p:=15) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=13455) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=7887) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4623) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=927) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=543) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=15775) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=9247) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=63) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1855) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · decide +kernel
  · exact (impossible_prime (p:=3711) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=2175) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=255) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=7423) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4351) (d:=19) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=511) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=14847) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=8703) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1023) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=2047) (d:=23) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4095) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=16383) (d:=3) (by decide) (by decide) (by decide) pp).elim
private theorem small_le : ∏p∈base,potential rows p ≤ 38202124883/31250000000 := product_le (by decide) (by decide +kernel) (by decide +kernel)
private theorem gridWeight : ∑z∈grid,Weights.cubeWeight z=74438239559/33847975936 := by decide +kernel
def limit : ℚ := 6219933/5000000
theorem root_bound {s : Finset ℕ} (pr : ∀p∈s,p.Prime) (off3 : 3∉s) (off : 0∉s)
    (shape : ∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=Weights.rootValue z ∧ 1≤z.1)
    (uniq : ∀p∈s,∀q∈s,17∣p+1 → 17∣q+1 → p=q) :
    ∏p∈s,potential rows p ≤ limit := by
  have H := Sparse.at_most_one checked pr off3 off shape uniq base keys grid _ tag
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun p m => small_prime p ((by decide : base⊆small) m))
    (fun p m => small_prime p ((by decide : keys⊆small) m))
    (by decide +kernel) (by decide +kernel) (by
      intro z mz pp
      rcases classify z mz pp with t|x|mem
      · exact Or.inl t
      · exact Or.inr (Or.inl x)
      · exact Or.inr (Or.inr (mem_union.mp ((by decide : small⊆base∪keys) mem))))
    gridWeight (by norm_num)
  apply H.trans
  have hh := small_le
  norm_num [tag,limit] at hh ⊢
  linarith
theorem numeric : (1+1/(2:ℚ)^28)*(8/5*(290/289)*(1+1/(29:ℚ)^4))*limit < 2 := by norm_num [limit]
end OMA.Fixed1729.Certified.PlanSparse17
end

section
namespace OMA.Fixed1729.Certified.Plan61
open Finset
def r0 : Row := ⟨7,57475687,50000000,[.absent,.factor 5,.square 7,.five,.child13,.weight,.factor 5,.red 11]⟩
def r1 : Row := ⟨31,12929293,12500000,[.absent,.factor 13,.smaller 7,.five,.factor 5]⟩
def r2 : Row := ⟨67,101627951,100000000,[.factor 7,.factor 5,.smaller 7,.factor 13]⟩
def r3 : Row := ⟨127,6459,6400,[.factor 11,.factor 5]⟩
def r4 : Row := ⟨223,25145613,25000000,[.factor 5]⟩
def r5 : Row := ⟨271,25172173,25000000,[.weight]⟩
def r6 : Row := ⟨433,50182339,50000000,[.factor 5]⟩
def r7 : Row := ⟨463,50174847,50000000,[.factor 5]⟩
def r8 : Row := ⟨541,6269907,6250000,[.factor 23]⟩
def rows : List Row := [r0,r1,r2,r3,r4,r5,r6,r7,r8]
private theorem check0 : rowOK rows 61 r0=true := by decide +kernel
private theorem check1 : rowOK rows 61 r1=true := by decide +kernel
private theorem check2 : rowOK rows 61 r2=true := by decide +kernel
private theorem check3 : rowOK rows 61 r3=true := by decide +kernel
private theorem check4 : rowOK rows 61 r4=true := by decide +kernel
private theorem check5 : rowOK rows 61 r5=true := by decide +kernel
private theorem check6 : rowOK rows 61 r6=true := by decide +kernel
private theorem check7 : rowOK rows 61 r7=true := by decide +kernel
private theorem check8 : rowOK rows 61 r8=true := by decide +kernel
theorem checked : ∀r∈rows,rowOK rows 61 r=true := by
  intro r m
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
end OMA.Fixed1729.Certified.Plan61
end

section
namespace OMA.Fixed1729.Certified.Plan61
open Finset
def small : Finset ℕ := {7,31,67,127,271,463,577,1087,2311,3943,8191}
def grid : Finset (ℕ×ℕ×ℕ) := {(1,0,0),(1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,2,0),(2,0,0),(2,0,1),(2,0,2),(2,1,0),(2,1,1),(2,2,0),(3,0,0),(3,0,1),(3,0,2),(3,1,0),(3,1,1),(3,2,0),(4,0,0),(4,0,1),(4,1,0),(4,1,1),(4,2,0),(5,0,0),(5,0,1),(5,1,0),(6,0,0),(6,0,1),(6,1,0),(7,0,0),(7,0,1),(7,1,0),(8,0,0),(8,0,1),(8,1,0),(9,0,0),(10,0,0),(11,0,0),(12,0,0),(13,0,0)}
private theorem small_prime : ∀p∈small,p.Prime := by
  intro p mp
  simp only [small,mem_insert,mem_singleton] at mp
  rcases mp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
private theorem classify : ∀z∈grid,(Weights.rootValue z-1).Prime → Weights.rootValue z-1=3 ∨ Weights.rootValue z-1=61 ∨ Weights.rootValue z-1∈small := by
  intro z mz pp
  simp only [grid,mem_insert,mem_singleton] at mz
  rcases mz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Nat.not_prime_one pp).elim
  · exact (impossible_prime (p:=57) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1681) (d:=41) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=33) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=985) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · decide +kernel
  · exact (impossible_prime (p:=115) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=3363) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=1971) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1155) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=231) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=6727) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=135) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · decide +kernel
  · exact (impossible_prime (p:=15) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · decide +kernel
  · exact (impossible_prime (p:=7887) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4623) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=927) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=543) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=63) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1855) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · decide +kernel
  · exact (impossible_prime (p:=3711) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=2175) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=255) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=7423) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4351) (d:=19) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=511) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1023) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=2047) (d:=23) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4095) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
private theorem small_le : ∏p∈small,potential rows p ≤ 1240739949877/1000000000000 := product_le (by decide) (by decide +kernel) (by decide +kernel)
private theorem gridWeight : ∑z∈grid,Weights.cubeWeight z=2188183511/995528704 := by decide +kernel
def limit : ℚ := 6221627/5000000
theorem root_bound {s : Finset ℕ} (pr : ∀p∈s,p.Prime) (off3 : 3∉s) (off : 61∉s)
    (shape : ∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=Weights.rootValue z ∧ 1≤z.1) :
    ∏p∈s,potential rows p ≤ limit := by
  have H := roots checked s small grid _ pr small_prime off3 off shape (by decide +kernel)
    classify gridWeight (by norm_num)
  apply H.trans
  unfold limit
  have hh := small_le
  norm_num at hh ⊢
  linarith
theorem numeric : (1+1/(2:ℚ)^28)*(8/5*(290/289)*(1+1/(29:ℚ)^4))*limit < 2 := by norm_num [limit]
end OMA.Fixed1729.Certified.Plan61
end

section
namespace OMA.Fixed1729
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_dvd_of_isUnitaryPerfect kernel_balance one_add_pow_dvd_of_odd_mul master_gen one_add_le_B prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq le_fact_of_sq two_src)
private theorem m32Leaf_form {r : ℕ} (pp : r.Prime) (r2 : r≠2)
    (allowed : ∀c : ℕ,c.Prime → c∣r+1 → c∈({2,17,29}:Finset ℕ)) :
    ∃z : ℕ×ℕ×ℕ,r+1=Weights.rootValue z ∧ 1≤z.1 := by
  let M := r+1
  have nz : M≠0 := Nat.succ_ne_zero _
  have sub : M.primeFactors⊆({2,17,29}:Finset ℕ) := fun c mc =>
    allowed c (Nat.prime_of_mem_primeFactors mc) (Nat.dvd_of_mem_primeFactors mc)
  have d : 2∣M := by obtain ⟨k,hk⟩ := pp.odd_of_ne_two r2; exact ⟨k+1,by dsimp [M];omega⟩
  have p2 : 2∈M.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d,nz⟩
  have val : 1≤M.factorization 2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos p2
  have ext : (∏c∈M.primeFactors,c^M.factorization c) =
      ∏c∈({2,17,29}:Finset ℕ),c^M.factorization c := prod_subset sub (by
    intro c _ off
    have notsupport : c∉M.factorization.support := by rwa [Nat.support_factorization]
    rw [Finsupp.notMem_support_iff.mp notsupport,pow_zero])
  refine ⟨(M.factorization 2,M.factorization 17,M.factorization 29),?_,val⟩
  change M=2^M.factorization 2*17^M.factorization 17*29^M.factorization 29
  rw [prod_primeFactors_pow_self nz] at ext
  simpa [mul_assoc] using ext
private theorem m32Kernel_factors {b e c : ℕ} (pp : c.Prime) (dvd : c∣15*17^b*29^e) :
    c∈({3,5,17,29}:Finset ℕ) := by
  rcases pp.dvd_mul.mp dvd with d|d
  · rcases pp.dvd_mul.mp d with v|v
    · rcases pp.dvd_mul.mp (show c∣3*5 from v) with t|t
      · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp t; simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_five).mp t; simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 17)).mp (pp.dvd_of_dvd_pow v); simp [this]
  · have := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 29)).mp (pp.dvd_of_dvd_pow d); simp [this]
private theorem unique_from_sum {R : Finset ℕ} (sum : (∑r∈R,(r+1).factorization 17)=1)
    (p : ℕ) (mp : p∈R) (q : ℕ) (mq : q∈R) (dp : 17∣p+1) (dq : 17∣q+1) : p=q := by
  classical
  by_contra ne
  have pos (k : ℕ) (dv : 17∣k+1) : 1≤(k+1).factorization 17 :=
    ((by decide : Nat.Prime 17).pow_dvd_iff_le_factorization (by omega : k+1≠0)).mp (by simpa using dv)
  have inc : ({p,q}:Finset ℕ)⊆R := by
    intro u mu; simp only [mem_insert,mem_singleton] at mu
    rcases mu with rfl|rfl <;> assumption
  have le := sum_le_sum_of_subset_of_nonneg (f:=fun r:ℕ => (r+1).factorization 17)
    inc (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using ne : p∉({q}:Finset ℕ)),sum_singleton,sum] at le
  have hp := pos p dp
  have hq := pos q dq
  omega
theorem priced_forest_consequence {bmin : ℕ} {limited : Prop} {rows : List Certified.Row} {missing : ℕ} {limit : ℚ}
    (checked : ∀r∈rows,Certified.rowOK rows missing r=true)
    (mass : ∀{s : Finset ℕ},(∀p∈s,p.Prime) → 3∉s → missing∉s →
      (∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=Weights.rootValue z ∧ 1≤z.1) →
      (limited → ∀p∈s,∀q∈s,17∣p+1 → 17∣q+1 → p=q) →
      ∏p∈s,Certified.potential rows p ≤ limit)
    (numeric : (1+1/(2:ℚ)^28)*(8/5*(1+1/(17:ℚ)^bmin)*(1+1/(29:ℚ)^4))*limit < 2)
    {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q)
    (ha : padicValNat 2 n%8=4) (three : n.factorization 3=1) (no13 : 13∉n.primeFactors)
    (floor17 : bmin≤n.factorization 17) (limit17 : limited → n.factorization 17=2) : missing∈n.primeFactors := by
  classical
  by_contra no
  have rule := raw_rules h spec card m17 v q9 uq
  have dyadic := dyadic_floor h spec card m17 v q9 uq ha three
  have eindex := exponent29 h spec card m17 v q9 uq
  have ledger := (exact_ledger h spec card m17 v q9 uq ha).2.2.1
  obtain ⟨pair,rfl,p29,p5,five,_,_⟩ := support h spec card m17 v q9 uq
  let N : Finset ℕ := {3,5,17,29}
  let P := (n.primeFactors.erase 2).filter (fun r => r∉N)
  let a := n.factorization 2
  let b := n.factorization 17
  let e := n.factorization 29
  have b2 : 2≤b := ((by decide : Nat.Prime 17).pow_dvd_iff_le_factorization h.2.ne').mp ((spec _).mp m17).2.2
  have e2 : 2≤e := ((by decide : Nat.Prime 29).pow_dvd_iff_le_factorization h.2.ne').mp
    ((spec 29).mp (by simp [pair])).2.2
  have e4 : 4≤e := by
    change 1024∣e at eindex
    obtain ⟨k,ek⟩ := eindex;omega
  have a28 : 28≤a := dyadic
  have p17 : 17∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans ((spec 17).mp m17).2.2,h.2.ne'⟩
  have p3 : 3∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,three]; decide
  have pres : N⊆n.primeFactors := by
    intro p m
    simp only [N,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl <;> assumption
  have pProps (r:ℕ) (m:r∈P) : r∈n.primeFactors ∧ r≠2 ∧ r∉N :=
    ⟨mem_of_mem_erase (mem_filter.mp m).1,ne_of_mem_erase (mem_filter.mp m).1,(mem_filter.mp m).2⟩
  have prime (r:ℕ) (m:r∈P) : r.Prime ∧ r≠2 :=
    ⟨Nat.prime_of_mem_primeFactors (pProps r m).1,(pProps r m).2.1⟩
  have indexOne (r : ℕ) (mr : r∈n.primeFactors) (r2 : r≠2) (off : r∉N) : n.factorization r=1 :=
    simple h spec pair mr r2 (by rintro rfl;exact off (by decide)) (by rintro rfl;exact off (by decide))
  have specN : (n.primeFactors.erase 2).filter (fun r => r∈N)=N := by
    ext r
    simp only [mem_filter,mem_erase]
    exact ⟨And.right,fun m => ⟨⟨by rintro rfl; exact (by decide : (2:ℕ)∉N) m,pres m⟩,m⟩⟩
  have eq := kernel_balance (N:=N) h (two_dvd_of_isUnitaryPerfect h) indexOne
  rw [specN] at eq
  change (2^a+1)*(∏z∈N,(1+z^n.factorization z))*∏p∈P,(p+1) =
    2^(a+1)*(∏z∈N,z^n.factorization z)*∏p∈P,p at eq
  have mtop : ∏z∈N,(1+z^n.factorization z)=24*(1+17^b)*(1+29^e) := by
    simp [N,three,five,b,e];ring
  have mbot : ∏z∈N,z^n.factorization z=15*17^b*29^e := by
    simp [N,three,five,b,e];ring
  rw [mtop,mbot] at eq
  have residue (p : ℕ) (mp : p∈P) : p%3=1 := by
    obtain ⟨m,r2,off⟩ := pProps p mp
    have pp := Nat.prime_of_mem_primeFactors m
    have mod : p%3≠2 := fun bad => off ((uq p m bad (by rw [indexOne p m r2 off])) ▸
      (by decide : (5:ℕ)∈N))
    have nz : p%3≠0 := by
      intro div
      have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero div)
      exact off (e ▸ (by decide : (3:ℕ)∈N))
    omega
  obtain ⟨L,sub,root,lower⟩ := master_gen prime (N:=N) (K:=15*17^b*29^e)
    (fun _ => m32Kernel_factors) (by positivity) eq (Certified.potential rows)
    (fun p m => Certified.bounds checked (prime p m).1) (by
      intro p mp c _ dv select diff
      obtain ⟨m,p2,off⟩ := pProps p mp
      have op : ordinary p := by
        intro ins
        simp only [mem_insert,mem_singleton] at ins
        rcases ins with rfl|rfl|rfl
        · exact p2 rfl
        · exact off (by decide)
        · exact off (by decide)
      apply Certified.step checked rule m op (prime p mp).1 p2 (residue p mp) no13 no dv _ diff
      intro u primeU avoid hit
      have u2 : u≠2 := fun e => avoid (e ▸ (by decide : (2:ℕ)∈({2,3,5,17,29}:Finset ℕ)))
      have un : u∉N := by
        intro mN
        have inc : N ⊆ ({2,3,5,17,29}:Finset ℕ) := by decide
        exact avoid (inc mN)
      exact select u primeU u2 un hit)
  have fiveSrc : 5∣1+17^n.factorization 17 := (by decide : 5∣1+17^2).trans
    (one_add_pow_dvd_of_odd_mul (phase17 h spec m17 v))
  have free5 (r : ℕ) (mr : r∈P) : ¬5∣r+1 := by
    intro dv
    obtain ⟨m,r2,off⟩ := pProps r mr
    have ne : r≠17 := by rintro rfl;exact off (by decide)
    have sq := two_src h m p17 ne (by rw [indexOne r m r2 off,pow_one,add_comm];exact dv) fiveSrc
    have bound := le_fact_of_sq h.2.ne' (by decide : Nat.Prime 5) (by decide) sq
    omega
  have free3 (r : ℕ) (mr : r∈P) : ¬3∣r+1 := by
    intro dv
    obtain ⟨m,r2,off⟩ := pProps r mr
    have same := uq r m (by omega) (by rw [indexOne r m r2 off])
    exact off (same ▸ (by decide : (5:ℕ)∈N))
  have upper := mass (s:=L) (fun p m => (prime p (sub m)).1)
    (fun m => (pProps 3 (sub m)).2.2 (by decide)) (fun m => no (pProps missing (sub m)).1)
    (fun r mr => m32Leaf_form (prime r (sub mr)).1 (prime r (sub mr)).2 (by
      intro c cp dv
      by_cases c2 : c=2
      · simp [c2]
      have mv := root r mr c cp c2 dv
      simp only [N,mem_insert,mem_singleton] at mv
      rcases mv with rfl|rfl|rfl|rfl
      · exact ((free3 r (sub mr)) dv).elim
      · exact ((free5 r (sub mr)) dv).elim
      · decide
      · decide))
    (by
      intro cond p mp q mq dp dq
      have exactOne : (∑r∈n.primeFactors\{2,17,29},(r+1).factorization 17)=1 := by
        rw [ledger,limit17 cond]
      have inside (r : ℕ) (m : r∈L) : r∈n.primeFactors\{2,17,29} := by
        obtain ⟨mF,two,out⟩ := pProps r (sub m)
        refine mem_sdiff.mpr ⟨mF,?_⟩
        intro special
        simp only [mem_insert,mem_singleton] at special
        rcases special with rfl|rfl|rfl
        · exact two rfl
        · exact out (by decide)
        · exact out (by decide)
      exact unique_from_sum exactOne p (inside p mp) q (inside q mq) dp dq)
  have ratio : ((24*(1+17^b)*(1+29^e) : ℕ) : ℚ)/(15*17^b*29^e : ℕ) =
      (8/5:ℚ)*(1+1/(17:ℚ)^b)*(1+1/(29:ℚ)^e) := by
    push_cast
    field_simp
    ring
  rw [ratio] at lower
  have aa : 1+1/(2:ℚ)^a ≤ 1+1/(2:ℚ)^28 := by gcongr;norm_num
  have atLeast : bmin≤b := floor17
  have bb : 1+1/(17:ℚ)^b ≤ 1+1/(17:ℚ)^bmin := by gcongr;norm_num
  have ee : 1+1/(29:ℚ)^e ≤ 1+1/(29:ℚ)^4 := by gcongr;norm_num
  have mass_non : 0 ≤ ∏p∈L,Certified.potential rows p := Finset.prod_nonneg (fun p mp =>
    (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (Certified.bounds checked (prime p (sub mp)).1).1)
  have cap : (1+1/(2:ℚ)^a)*(8/5*(1+1/(17:ℚ)^b)*(1+1/(29:ℚ)^e))*
      (∏r∈L,Certified.potential rows r) ≤
      (1+1/(2:ℚ)^28)*(8/5*(1+1/(17:ℚ)^bmin)*(1+1/(29:ℚ)^4))*limit := by gcongr
  linarith
theorem large_exponent_when_no13 {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q)
    (ha : padicValNat 2 n%8=4) (three : n.factorization 3=1) (no13 : 13∉n.primeFactors) :
    14 ≤ n.factorization 17 ∧ 61∈n.primeFactors := by
  have ge2 := ((by decide : Nat.Prime 17).pow_dvd_iff_le_factorization h.2.ne').mp ((spec 17).mp m17).2.2
  constructor
  · by_contra! low
    have indices := no_small_indices h spec card m17 v q9 uq ha
    have five := (support h spec card m17 v q9 uq).2.2.2.2.2.2
    have table : ∀k : Fin 14,k.val%4=2 → ¬3∣k.val → ¬5∣k.val → k.val=2 := by decide
    have eq := table ⟨_,low⟩ (phase17 h spec m17 v) indices.2.1 five
    have m0 := priced_forest_consequence (limited:=True) (bmin:=2) Certified.PlanSparse17.checked
      (fun pr off3 off shape uniq => Certified.PlanSparse17.root_bound pr off3 off shape (uniq True.intro))
      (by rw [show (1+1/(17:ℚ)^2)=(290/289:ℚ) by norm_num];exact Certified.PlanSparse17.numeric)
      h spec card m17 v q9 uq ha three no13 ge2 (fun _ => eq)
    exact Nat.not_prime_zero (Nat.prime_of_mem_primeFactors m0)
  · exact priced_forest_consequence (limited:=False) (bmin:=2) Certified.Plan61.checked
      (fun pr off3 off shape _ => Certified.Plan61.root_bound pr off3 off shape)
      (by rw [show (1+1/(17:ℚ)^2)=(290/289:ℚ) by norm_num];exact Certified.Plan61.numeric)
      h spec card m17 v q9 uq ha three no13 ge2 False.elim
end OMA.Fixed1729
end

section
namespace OMA.Fixed1729.Certified.Plan271
open Finset
def r0 : Row := ⟨7,57450443,50000000,[.absent,.factor 5,.square 7,.five,.child13,.weight,.factor 5,.red 11,.five]⟩
def r1 : Row := ⟨31,105168523,100000000,[.weight]⟩
def r2 : Row := ⟨61,50941003,50000000,[.factor 11,.weight]⟩
def r3 : Row := ⟨67,101573751,100000000,[.factor 7,.factor 5,.smaller 7,.factor 13,.child13,.weight]⟩
def r4 : Row := ⟨127,100821003,100000000,[.factor 11,.factor 5,.smaller 7,.five,.child13,.factor 17,.factor 5,.factor 37]⟩
def r5 : Row := ⟨223,4021531,4000000,[.factor 5,.weight]⟩
def r6 : Row := ⟨433,100288851,100000000,[.factor 5]⟩
def r7 : Row := ⟨463,50124697,50000000,[.factor 5,.factor 7]⟩
def r8 : Row := ⟨487,100238747,100000000,[.factor 7,.factor 5]⟩
def r9 : Row := ⟨577,50146809,50000000,[.weight]⟩
def r10 : Row := ⟨601,20056643,20000000,[.weight]⟩
def r11 : Row := ⟨811,12527309,12500000,[.weight]⟩
def r12 : Row := ⟨853,25037653,25000000,[.factor 5]⟩
def r13 : Row := ⟨937,25048391,25000000,[.weight]⟩
def r14 : Row := ⟨991,100134281,100000000,[.factor 7]⟩
def r15 : Row := ⟨1021,20026263,20000000,[.factor 13]⟩
def r16 : Row := ⟨1063,25031861,25000000,[.factor 5]⟩
def r17 : Row := ⟨1087,50062683,50000000,[.factor 41]⟩
def r18 : Row := ⟨1153,100120099,100000000,[.factor 5]⟩
def r19 : Row := ⟨1201,100116631,100000000,[.factor 7]⟩
def r20 : Row := ⟨1621,2001901,2000000,[.factor 7]⟩
def r21 : Row := ⟨1777,100089633,100000000,[.factor 11]⟩
def r22 : Row := ⟨1783,100089443,100000000,[.factor 5]⟩
def r23 : Row := ⟨1873,100086747,100000000,[.factor 5]⟩
def r24 : Row := ⟨1951,25021153,25000000,[.factor 47]⟩
def r25 : Row := ⟨2113,100080681,100000000,[.factor 5]⟩
def r26 : Row := ⟨2143,100080019,100000000,[.factor 5]⟩
def r27 : Row := ⟨2293,20015393,20000000,[.factor 5]⟩
def r28 : Row := ⟨2953,20013443,20000000,[.factor 5]⟩
def rows : List Row := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28]
private theorem check0 : rowOK rows 271 r0=true := by decide +kernel
private theorem check1 : rowOK rows 271 r1=true := by decide +kernel
private theorem check2 : rowOK rows 271 r2=true := by decide +kernel
private theorem check3 : rowOK rows 271 r3=true := by decide +kernel
private theorem check4 : rowOK rows 271 r4=true := by decide +kernel
private theorem check5 : rowOK rows 271 r5=true := by decide +kernel
private theorem check6 : rowOK rows 271 r6=true := by decide +kernel
private theorem check7 : rowOK rows 271 r7=true := by decide +kernel
private theorem check8 : rowOK rows 271 r8=true := by decide +kernel
private theorem check9 : rowOK rows 271 r9=true := by decide +kernel
private theorem check10 : rowOK rows 271 r10=true := by decide +kernel
private theorem check11 : rowOK rows 271 r11=true := by decide +kernel
private theorem check12 : rowOK rows 271 r12=true := by decide +kernel
private theorem check13 : rowOK rows 271 r13=true := by decide +kernel
private theorem check14 : rowOK rows 271 r14=true := by decide +kernel
private theorem check15 : rowOK rows 271 r15=true := by decide +kernel
private theorem check16 : rowOK rows 271 r16=true := by decide +kernel
private theorem check17 : rowOK rows 271 r17=true := by decide +kernel
private theorem check18 : rowOK rows 271 r18=true := by decide +kernel
private theorem check19 : rowOK rows 271 r19=true := by decide +kernel
private theorem check20 : rowOK rows 271 r20=true := by decide +kernel
private theorem check21 : rowOK rows 271 r21=true := by decide +kernel
private theorem check22 : rowOK rows 271 r22=true := by decide +kernel
private theorem check23 : rowOK rows 271 r23=true := by decide +kernel
private theorem check24 : rowOK rows 271 r24=true := by decide +kernel
private theorem check25 : rowOK rows 271 r25=true := by decide +kernel
private theorem check26 : rowOK rows 271 r26=true := by decide +kernel
private theorem check27 : rowOK rows 271 r27=true := by decide +kernel
private theorem check28 : rowOK rows 271 r28=true := by decide +kernel
theorem checked : ∀r∈rows,rowOK rows 271 r=true := by
  intro r m
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
end OMA.Fixed1729.Certified.Plan271
end

section
namespace OMA.Fixed1729.Certified.RootPrimes
open OMA.Fixed1729Lucas Finset
private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime31 : Nat.Prime 31 := by norm_num
private theorem prime67 : Nat.Prime 67 := by norm_num
private theorem prime127 : Nat.Prime 127 := by norm_num
private theorem prime271 : Nat.Prime 271 := by norm_num
private theorem prime463 : Nat.Prime 463 := by norm_num
private theorem prime577 : Nat.Prime 577 := by norm_num
private theorem prime1087 : Nat.Prime 1087 := by norm_num
private theorem prime2311 : Nat.Prime 2311 := by norm_num
private theorem prime3943 : Nat.Prime 3943 := by norm_num
private theorem prime8191 : Nat.Prime 8191 := by norm_num
private theorem prime63103 : Nat.Prime 63103 := by norm_num
private theorem prime78607 : Nat.Prime 78607 := by norm_num
private theorem prime107647 : Nat.Prime 107647 := by norm_num
private theorem prime131071 : Nat.Prime 131071 := by norm_num
private theorem prime228751 : Nat.Prime 228751 := by norm_num
private theorem prime390223 : Nat.Prime 390223 := by norm_num
private theorem prime524287 : Nat.Prime 524287 := by norm_num
def known : Finset ℕ := {7,31,67,127,271,463,577,1087,2311,3943,8191,63103,78607,107647,131071,228751,390223,524287}
theorem sound : ∀p∈known,p.Prime := by
  intro p m
  simp only [known,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime7
  · exact prime31
  · exact prime67
  · exact prime127
  · exact prime271
  · exact prime463
  · exact prime577
  · exact prime1087
  · exact prime2311
  · exact prime3943
  · exact prime8191
  · exact prime63103
  · exact prime78607
  · exact prime107647
  · exact prime131071
  · exact prime228751
  · exact prime390223
  · exact prime524287
end OMA.Fixed1729.Certified.RootPrimes
end

section
namespace OMA.Fixed1729.Certified.Plan271
open Finset
def small : Finset ℕ := {7,31,67,127,463,577,1087,2311,3943,8191,63103}
def grid : Finset (ℕ×ℕ×ℕ) := {(1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,2,0),(1,2,1),(1,3,0),(2,0,0),(2,0,1),(2,0,2),(2,1,0),(2,1,1),(2,1,2),(2,2,0),(2,2,1),(2,3,0),(3,0,0),(3,0,1),(3,0,2),(3,1,0),(3,1,1),(3,2,0),(3,3,0),(4,0,0),(4,0,1),(4,0,2),(4,1,0),(4,1,1),(4,2,0),(5,0,0),(5,0,1),(5,0,2),(5,1,0),(5,1,1),(5,2,0),(6,0,0),(6,0,1),(6,0,2),(6,1,0),(6,1,1),(6,2,0),(7,0,0),(7,0,1),(7,1,0),(7,1,1),(7,2,0),(8,0,0),(8,0,1),(8,1,0),(9,0,0),(9,0,1),(9,1,0),(10,0,0),(10,0,1),(10,1,0),(11,0,0),(11,0,1),(11,1,0),(12,0,0),(13,0,0),(14,0,0),(15,0,0),(16,0,0)}
private theorem small_prime : ∀p∈small,p.Prime := fun p m => RootPrimes.sound p ((by decide +kernel : small⊆RootPrimes.known) m)
private theorem classify : ∀z∈grid,(Weights.rootValue z-1).Prime → Weights.rootValue z-1=3 ∨ Weights.rootValue z-1=271 ∨ Weights.rootValue z-1∈small := by
  intro z mz pp
  simp only [grid,mem_insert,mem_singleton] at mz
  rcases mz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Nat.not_prime_one pp).elim
  · exact (impossible_prime (p:=57) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1681) (d:=41) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=48777) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=33) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=985) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=28593) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=16761) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=9825) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=115) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=3363) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=1971) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=57187) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1155) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=33523) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=19651) (d:=43) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=231) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=6727) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=135) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · decide +kernel
  · exact (impossible_prime (p:=39303) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=15) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=13455) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=7887) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4623) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=927) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=26911) (d:=17) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=543) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=15775) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=9247) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=63) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1855) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=53823) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=31551) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=18495) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=3711) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=2175) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=36991) (d:=71) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=255) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=7423) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4351) (d:=19) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=511) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=14847) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=8703) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1023) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=29695) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=17407) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=2047) (d:=23) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=59391) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=34815) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4095) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=16383) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=32767) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=65535) (d:=3) (by decide) (by decide) (by decide) pp).elim
private theorem small_le : ∏p∈small,potential rows p ≤ 1247833872143/1000000000000 := product_le (by decide) (by decide +kernel) (by decide +kernel)
private theorem gridWeight : ∑z∈grid,Weights.cubeWeight z=8639591463179/3926365208576 := by decide +kernel
def limit : ℚ := 12484437/10000000
theorem root_bound {s : Finset ℕ} (pr : ∀p∈s,p.Prime) (off3 : 3∉s) (off : 271∉s)
    (shape : ∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=Weights.rootValue z ∧ 1≤z.1) :
    ∏p∈s,potential rows p ≤ limit := by
  have H := roots checked s small grid _ pr small_prime off3 off shape (by decide +kernel)
    classify gridWeight (by norm_num)
  apply H.trans
  unfold limit
  have hh := small_le
  norm_num at hh ⊢
  linarith
theorem numeric : (1+1/(2:ℚ)^28)*(8/5*(1+1/(17:ℚ)^14)*(1+1/(29:ℚ)^4))*limit < 2 := by norm_num [limit]
end OMA.Fixed1729.Certified.Plan271
end

section
namespace OMA.Fixed1729.Certified.Plan223
open Finset
def r0 : Row := ⟨7,28647593,25000000,[.absent,.factor 5,.square 7,.five,.child13,.absent,.factor 5,.red 11,.five,.factor 17,.weight,.factor 5,.factor 11,.factor 13,.weight,.red 23,.factor 5,.child13]⟩
def r1 : Row := ⟨31,52573483,50000000,[.weight]⟩
def r2 : Row := ⟨61,101861123,100000000,[.factor 11,.weight,.weight]⟩
def r3 : Row := ⟨67,25386667,25000000,[.factor 7,.factor 5,.smaller 7,.factor 13,.child13,.weight,.factor 5,.factor 7,.factor 17]⟩
def r4 : Row := ⟨127,25200241,25000000,[.factor 11,.factor 5,.smaller 7,.five,.child13,.factor 17,.factor 5,.factor 37,.factor 7,.factor 13,.smaller 31,.factor 5,.smaller 37,.five,.factor 67,.factor 7,.factor 5,.factor 47,.factor 61,.weight]⟩
def r5 : Row := ⟨271,50292237,50000000,[.weight]⟩
def r6 : Row := ⟨433,4010663,4000000,[.factor 5,.weight]⟩
def r7 : Row := ⟨463,20044533,20000000,[.factor 5,.factor 7,.smaller 7,.factor 47,.child13,.factor 5,.factor 73,.factor 13,.factor 7,.factor 11,.factor 5]⟩
def r8 : Row := ⟨487,100218201,100000000,[.factor 7,.factor 5,.factor 17,.five,.factor 11]⟩
def r9 : Row := ⟨541,50107339,50000000,[.factor 23,.weight]⟩
def r10 : Row := ⟨577,25066719,25000000,[.weight]⟩
def r11 : Row := ⟨601,25064119,25000000,[.weight]⟩
def r12 : Row := ⟨811,4008021,4000000,[.weight]⟩
def r13 : Row := ⟨853,12517323,12500000,[.factor 5,.weight]⟩
def r14 : Row := ⟨937,20034707,20000000,[.weight]⟩
def r15 : Row := ⟨991,100120211,100000000,[.factor 7,.weight]⟩
def r16 : Row := ⟨1021,100122459,100000000,[.factor 13]⟩
def r17 : Row := ⟨1063,100100747,100000000,[.factor 5,.factor 11,.factor 23,.factor 7,.factor 29]⟩
def r18 : Row := ⟨1087,10009867,10000000,[.factor 41,.factor 5,.smaller 7,.five,.factor 59]⟩
def r19 : Row := ⟨1153,100093403,100000000,[.factor 5,.factor 23,.smaller 7,.five,.factor 31]⟩
def r20 : Row := ⟨1201,100089937,100000000,[.factor 7,.factor 13,.factor 17,.five]⟩
def r21 : Row := ⟨1621,800617,800000,[.factor 7]⟩
def r22 : Row := ⟨1777,50031473,50000000,[.factor 11,.factor 5,.smaller 7]⟩
def r23 : Row := ⟨1873,5003337,5000000,[.factor 5,.weight]⟩
def r24 : Row := ⟨1951,50032039,50000000,[.factor 47]⟩
def r25 : Row := ⟨2113,20011833,20000000,[.factor 5]⟩
def r26 : Row := ⟨2143,50026667,50000000,[.factor 5,.factor 7]⟩
def r27 : Row := ⟨2281,100072447,100000000,[.weight]⟩
def r28 : Row := ⟨2293,100050281,100000000,[.factor 5,.factor 13]⟩
def r29 : Row := ⟨2953,50021167,50000000,[.factor 5]⟩
def r30 : Row := ⟨3121,20008011,20000000,[.factor 79]⟩
def r31 : Row := ⟨3373,100036317,100000000,[.factor 5,.factor 11]⟩
def r32 : Row := ⟨3463,50017773,50000000,[.factor 5,.factor 13]⟩
def r33 : Row := ⟨3583,10003489,10000000,[.factor 5]⟩
def r34 : Row := ⟨3793,50016517,50000000,[.factor 5]⟩
def r35 : Row := ⟨3877,20009073,20000000,[.weight]⟩
def r36 : Row := ⟨3943,10003203,10000000,[.factor 5]⟩
def r37 : Row := ⟨3967,100044487,100000000,[.weight]⟩
def r38 : Row := ⟨4153,25007687,25000000,[.factor 5]⟩
def r39 : Row := ⟨4297,100029941,100000000,[.factor 13]⟩
def r40 : Row := ⟨4327,5001489,5000000,[.factor 17]⟩
def r41 : Row := ⟨4423,50014639,50000000,[.factor 5]⟩
def r42 : Row := ⟨4561,50014297,50000000,[.factor 7]⟩
def r43 : Row := ⟨5431,100034291,100000000,[.weight]⟩
def r44 : Row := ⟨5557,20006733,20000000,[.weight]⟩
def r45 : Row := ⟨6397,100022301,100000000,[.factor 11]⟩
def r46 : Row := ⟨6481,50011049,50000000,[.factor 13]⟩
def r47 : Row := ⟨6823,4000853,4000000,[.factor 5]⟩
def r48 : Row := ⟨7321,12502541,12500000,[.factor 11]⟩
def r49 : Row := ⟨7573,100019873,100000000,[.factor 5]⟩
def r50 : Row := ⟨7753,50009783,50000000,[.factor 5]⟩
def r51 : Row := ⟨7873,10001937,10000000,[.factor 5]⟩
def r52 : Row := ⟨7927,100019283,100000000,[.factor 83]⟩
def r53 : Row := ⟨7933,50009637,50000000,[.factor 5]⟩
def r54 : Row := ⟨7993,100019179,100000000,[.factor 5]⟩
def r55 : Row := ⟨8431,100018529,100000000,[.factor 13]⟩
def r56 : Row := ⟨8581,50009161,50000000,[.factor 131]⟩
def r57 : Row := ⟨9001,50008889,50000000,[.factor 47]⟩
def r58 : Row := ⟨9043,50008863,50000000,[.factor 5]⟩
def r59 : Row := ⟨9421,100017283,100000000,[.factor 83]⟩
def r60 : Row := ⟨9631,100017051,100000000,[.factor 11]⟩
def r61 : Row := ⟨9733,50008471,50000000,[.factor 5]⟩
def r62 : Row := ⟨9781,25004223,25000000,[.factor 31]⟩
def r63 : Row := ⟨10513,5000809,5000000,[.factor 5]⟩
def r64 : Row := ⟨10663,50008023,50000000,[.factor 5]⟩
def r65 : Row := ⟨10861,800127,800000,[.factor 7]⟩
def r66 : Row := ⟨11113,50007833,50000000,[.factor 5]⟩
def r67 : Row := ⟨11353,25003869,25000000,[.factor 5]⟩
def r68 : Row := ⟨11437,25003853,25000000,[.factor 89]⟩
def r69 : Row := ⟨11833,100015119,100000000,[.factor 5]⟩
def r70 : Row := ⟨11941,50007521,50000000,[.factor 11]⟩
def r71 : Row := ⟨12277,100014813,100000000,[.factor 43]⟩
def r72 : Row := ⟨12487,25003669,25000000,[.factor 13]⟩
def r73 : Row := ⟨12697,6250909,6250000,[.factor 67]⟩
def r74 : Row := ⟨12823,50007233,50000000,[.factor 5]⟩
def r75 : Row := ⟨13297,25003547,25000000,[.factor 7]⟩
def r76 : Row := ⟨13873,25003469,25000000,[.factor 5]⟩
def r77 : Row := ⟨14293,3125427,3125000,[.factor 5]⟩
def r78 : Row := ⟨14713,20002693,20000000,[.factor 5]⟩
def r79 : Row := ⟨14731,6250841,6250000,[.factor 17]⟩
def r80 : Row := ⟨14983,50006671,50000000,[.factor 5]⟩
def rows : List Row := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80]
private theorem check0 : rowOK rows 223 r0=true := by decide +kernel
private theorem check1 : rowOK rows 223 r1=true := by decide +kernel
private theorem check2 : rowOK rows 223 r2=true := by decide +kernel
private theorem check3 : rowOK rows 223 r3=true := by decide +kernel
private theorem check4 : rowOK rows 223 r4=true := by decide +kernel
private theorem check5 : rowOK rows 223 r5=true := by decide +kernel
private theorem check6 : rowOK rows 223 r6=true := by decide +kernel
private theorem check7 : rowOK rows 223 r7=true := by decide +kernel
private theorem check8 : rowOK rows 223 r8=true := by decide +kernel
private theorem check9 : rowOK rows 223 r9=true := by decide +kernel
private theorem check10 : rowOK rows 223 r10=true := by decide +kernel
private theorem check11 : rowOK rows 223 r11=true := by decide +kernel
private theorem check12 : rowOK rows 223 r12=true := by decide +kernel
private theorem check13 : rowOK rows 223 r13=true := by decide +kernel
private theorem check14 : rowOK rows 223 r14=true := by decide +kernel
private theorem check15 : rowOK rows 223 r15=true := by decide +kernel
private theorem check16 : rowOK rows 223 r16=true := by decide +kernel
private theorem check17 : rowOK rows 223 r17=true := by decide +kernel
private theorem check18 : rowOK rows 223 r18=true := by decide +kernel
private theorem check19 : rowOK rows 223 r19=true := by decide +kernel
private theorem check20 : rowOK rows 223 r20=true := by decide +kernel
private theorem check21 : rowOK rows 223 r21=true := by decide +kernel
private theorem check22 : rowOK rows 223 r22=true := by decide +kernel
private theorem check23 : rowOK rows 223 r23=true := by decide +kernel
private theorem check24 : rowOK rows 223 r24=true := by decide +kernel
private theorem check25 : rowOK rows 223 r25=true := by decide +kernel
private theorem check26 : rowOK rows 223 r26=true := by decide +kernel
private theorem check27 : rowOK rows 223 r27=true := by decide +kernel
private theorem check28 : rowOK rows 223 r28=true := by decide +kernel
private theorem check29 : rowOK rows 223 r29=true := by decide +kernel
private theorem check30 : rowOK rows 223 r30=true := by decide +kernel
private theorem check31 : rowOK rows 223 r31=true := by decide +kernel
private theorem check32 : rowOK rows 223 r32=true := by decide +kernel
private theorem check33 : rowOK rows 223 r33=true := by decide +kernel
private theorem check34 : rowOK rows 223 r34=true := by decide +kernel
private theorem check35 : rowOK rows 223 r35=true := by decide +kernel
private theorem check36 : rowOK rows 223 r36=true := by decide +kernel
private theorem check37 : rowOK rows 223 r37=true := by decide +kernel
private theorem check38 : rowOK rows 223 r38=true := by decide +kernel
private theorem check39 : rowOK rows 223 r39=true := by decide +kernel
private theorem check40 : rowOK rows 223 r40=true := by decide +kernel
private theorem check41 : rowOK rows 223 r41=true := by decide +kernel
private theorem check42 : rowOK rows 223 r42=true := by decide +kernel
private theorem check43 : rowOK rows 223 r43=true := by decide +kernel
private theorem check44 : rowOK rows 223 r44=true := by decide +kernel
private theorem check45 : rowOK rows 223 r45=true := by decide +kernel
private theorem check46 : rowOK rows 223 r46=true := by decide +kernel
private theorem check47 : rowOK rows 223 r47=true := by decide +kernel
private theorem check48 : rowOK rows 223 r48=true := by decide +kernel
private theorem check49 : rowOK rows 223 r49=true := by decide +kernel
private theorem check50 : rowOK rows 223 r50=true := by decide +kernel
private theorem check51 : rowOK rows 223 r51=true := by decide +kernel
private theorem check52 : rowOK rows 223 r52=true := by decide +kernel
private theorem check53 : rowOK rows 223 r53=true := by decide +kernel
private theorem check54 : rowOK rows 223 r54=true := by decide +kernel
private theorem check55 : rowOK rows 223 r55=true := by decide +kernel
private theorem check56 : rowOK rows 223 r56=true := by decide +kernel
private theorem check57 : rowOK rows 223 r57=true := by decide +kernel
private theorem check58 : rowOK rows 223 r58=true := by decide +kernel
private theorem check59 : rowOK rows 223 r59=true := by decide +kernel
private theorem check60 : rowOK rows 223 r60=true := by decide +kernel
private theorem check61 : rowOK rows 223 r61=true := by decide +kernel
private theorem check62 : rowOK rows 223 r62=true := by decide +kernel
private theorem check63 : rowOK rows 223 r63=true := by decide +kernel
private theorem check64 : rowOK rows 223 r64=true := by decide +kernel
private theorem check65 : rowOK rows 223 r65=true := by decide +kernel
private theorem check66 : rowOK rows 223 r66=true := by decide +kernel
private theorem check67 : rowOK rows 223 r67=true := by decide +kernel
private theorem check68 : rowOK rows 223 r68=true := by decide +kernel
private theorem check69 : rowOK rows 223 r69=true := by decide +kernel
private theorem check70 : rowOK rows 223 r70=true := by decide +kernel
private theorem check71 : rowOK rows 223 r71=true := by decide +kernel
private theorem check72 : rowOK rows 223 r72=true := by decide +kernel
private theorem check73 : rowOK rows 223 r73=true := by decide +kernel
private theorem check74 : rowOK rows 223 r74=true := by decide +kernel
private theorem check75 : rowOK rows 223 r75=true := by decide +kernel
private theorem check76 : rowOK rows 223 r76=true := by decide +kernel
private theorem check77 : rowOK rows 223 r77=true := by decide +kernel
private theorem check78 : rowOK rows 223 r78=true := by decide +kernel
private theorem check79 : rowOK rows 223 r79=true := by decide +kernel
private theorem check80 : rowOK rows 223 r80=true := by decide +kernel
theorem checked : ∀r∈rows,rowOK rows 223 r=true := by
  intro r m
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55
  · exact check56
  · exact check57
  · exact check58
  · exact check59
  · exact check60
  · exact check61
  · exact check62
  · exact check63
  · exact check64
  · exact check65
  · exact check66
  · exact check67
  · exact check68
  · exact check69
  · exact check70
  · exact check71
  · exact check72
  · exact check73
  · exact check74
  · exact check75
  · exact check76
  · exact check77
  · exact check78
  · exact check79
  · exact check80
end OMA.Fixed1729.Certified.Plan223
end

section
namespace OMA.Fixed1729.Certified.Plan223
open Finset
def small : Finset ℕ := {7,31,67,127,271,463,577,1087,2311,3943,8191,63103,78607,107647,131071,228751}
def grid : Finset (ℕ×ℕ×ℕ) := {(1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,2,0),(1,2,1),(1,3,0),(1,4,0),(2,0,0),(2,0,1),(2,0,2),(2,0,3),(2,1,0),(2,1,1),(2,1,2),(2,2,0),(2,2,1),(2,3,0),(3,0,0),(3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),(3,1,2),(3,2,0),(3,2,1),(3,3,0),(4,0,0),(4,0,1),(4,0,2),(4,1,0),(4,1,1),(4,1,2),(4,2,0),(4,2,1),(4,3,0),(5,0,0),(5,0,1),(5,0,2),(5,1,0),(5,1,1),(5,2,0),(5,3,0),(6,0,0),(6,0,1),(6,0,2),(6,1,0),(6,1,1),(6,2,0),(7,0,0),(7,0,1),(7,0,2),(7,1,0),(7,1,1),(7,2,0),(8,0,0),(8,0,1),(8,0,2),(8,1,0),(8,1,1),(8,2,0),(9,0,0),(9,0,1),(9,1,0),(9,1,1),(9,2,0),(10,0,0),(10,0,1),(10,1,0),(11,0,0),(11,0,1),(11,1,0),(12,0,0),(12,0,1),(12,1,0),(13,0,0),(13,0,1),(13,1,0),(14,0,0),(15,0,0),(16,0,0),(17,0,0),(18,0,0)}
private theorem small_prime : ∀p∈small,p.Prime := fun p m => RootPrimes.sound p ((by decide +kernel : small⊆RootPrimes.known) m)
private theorem classify : ∀z∈grid,(Weights.rootValue z-1).Prime → Weights.rootValue z-1=3 ∨ Weights.rootValue z-1=223 ∨ Weights.rootValue z-1∈small := by
  intro z mz pp
  simp only [grid,mem_insert,mem_singleton] at mz
  rcases mz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Nat.not_prime_one pp).elim
  · exact (impossible_prime (p:=57) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1681) (d:=41) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=48777) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=33) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=985) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=28593) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=16761) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=9825) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=167041) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=115) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=3363) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=97555) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=1971) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=57187) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1155) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=33523) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=19651) (d:=43) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=231) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=6727) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=195111) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=135) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=114375) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=67047) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=39303) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=15) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=13455) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=7887) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=4623) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=134095) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · decide +kernel
  · exact (impossible_prime (p:=927) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=26911) (d:=17) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=543) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=15775) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=9247) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=157215) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=63) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1855) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=53823) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=31551) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=18495) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=3711) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=2175) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=36991) (d:=71) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=255) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=7423) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=215295) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4351) (d:=19) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=126207) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=73983) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=511) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=14847) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=8703) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=252415) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=147967) (d:=79) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1023) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=29695) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=17407) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=2047) (d:=23) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=59391) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=34815) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4095) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=118783) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=69631) (d:=179) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=237567) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=139263) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=16383) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=32767) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=65535) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=262143) (d:=3) (by decide) (by decide) (by decide) pp).elim
private theorem small_le : ∏p∈small,potential rows p ≤ 1249747297431/1000000000000 := product_le (by decide) (by decide +kernel) (by decide +kernel)
private theorem gridWeight : ∑z∈grid,Weights.cubeWeight z=587581736307131/266992834183168 := by decide +kernel
def limit : ℚ := 3124847/2500000
theorem root_bound {s : Finset ℕ} (pr : ∀p∈s,p.Prime) (off3 : 3∉s) (off : 223∉s)
    (shape : ∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=Weights.rootValue z ∧ 1≤z.1) :
    ∏p∈s,potential rows p ≤ limit := by
  have H := roots checked s small grid _ pr small_prime off3 off shape (by decide +kernel)
    classify gridWeight (by norm_num)
  apply H.trans
  unfold limit
  have hh := small_le
  norm_num at hh ⊢
  linarith
theorem numeric : (1+1/(2:ℚ)^28)*(8/5*(1+1/(17:ℚ)^14)*(1+1/(29:ℚ)^4))*limit < 2 := by norm_num [limit]
end OMA.Fixed1729.Certified.Plan223
end

section
namespace OMA.Fixed1729.Certified.Plan577
open Finset
def r0 : Row := ⟨7,459481,400000,[.absent,.factor 5,.square 7,.five,.child13,.weight,.factor 5,.red 11,.five,.factor 17]⟩
def r1 : Row := ⟨31,52573483,50000000,[.weight]⟩
def r2 : Row := ⟨61,101861123,100000000,[.factor 11,.weight,.weight]⟩
def r3 : Row := ⟨67,25386667,25000000,[.factor 7,.factor 5,.smaller 7,.factor 13,.child13,.weight,.factor 5,.factor 7,.factor 17]⟩
def r4 : Row := ⟨127,25200241,25000000,[.factor 11,.factor 5,.smaller 7,.five,.child13,.factor 17,.factor 5,.factor 37,.factor 7,.factor 13,.smaller 31,.factor 5,.smaller 37,.five,.factor 67,.factor 7,.factor 5,.factor 47,.factor 61,.weight]⟩
def r5 : Row := ⟨223,25127867,25000000,[.factor 5,.weight,.weight]⟩
def r6 : Row := ⟨271,50292237,50000000,[.weight]⟩
def r7 : Row := ⟨433,4010663,4000000,[.factor 5,.weight]⟩
def r8 : Row := ⟨463,20044533,20000000,[.factor 5,.factor 7,.smaller 7,.factor 47,.child13,.factor 5,.factor 73,.factor 13,.factor 7,.factor 11,.factor 5]⟩
def r9 : Row := ⟨487,100218201,100000000,[.factor 7,.factor 5,.factor 17,.five,.factor 11]⟩
def r10 : Row := ⟨541,50107339,50000000,[.factor 23,.weight]⟩
def r11 : Row := ⟨601,25064119,25000000,[.weight]⟩
def r12 : Row := ⟨811,4008021,4000000,[.weight]⟩
def r13 : Row := ⟨853,12517323,12500000,[.factor 5,.weight]⟩
def r14 : Row := ⟨937,20034707,20000000,[.weight]⟩
def r15 : Row := ⟨991,100120211,100000000,[.factor 7,.weight]⟩
def r16 : Row := ⟨1021,100122459,100000000,[.factor 13]⟩
def r17 : Row := ⟨1063,100100747,100000000,[.factor 5,.factor 11,.factor 23,.factor 7,.factor 29]⟩
def r18 : Row := ⟨1087,10009867,10000000,[.factor 41,.factor 5,.smaller 7,.five,.factor 59]⟩
def r19 : Row := ⟨1201,100089937,100000000,[.factor 7,.factor 13,.factor 17,.five]⟩
def r20 : Row := ⟨1621,800617,800000,[.factor 7]⟩
def r21 : Row := ⟨1777,50031473,50000000,[.factor 11,.factor 5,.smaller 7]⟩
def r22 : Row := ⟨1783,25015689,25000000,[.factor 5,.factor 17,.factor 109]⟩
def r23 : Row := ⟨1873,5003337,5000000,[.factor 5,.weight]⟩
def r24 : Row := ⟨1951,50032039,50000000,[.factor 47]⟩
def r25 : Row := ⟨2113,20011833,20000000,[.factor 5]⟩
def r26 : Row := ⟨2143,50026667,50000000,[.factor 5,.factor 7]⟩
def r27 : Row := ⟨2281,100072447,100000000,[.weight]⟩
def r28 : Row := ⟨2293,100050281,100000000,[.factor 5,.factor 13]⟩
def r29 : Row := ⟨2953,50021167,50000000,[.factor 5]⟩
def r30 : Row := ⟨3121,20008011,20000000,[.factor 79]⟩
def r31 : Row := ⟨3373,100036317,100000000,[.factor 5,.factor 11]⟩
def r32 : Row := ⟨3463,50017773,50000000,[.factor 5,.factor 13]⟩
def r33 : Row := ⟨3583,10003489,10000000,[.factor 5]⟩
def r34 : Row := ⟨3793,50016517,50000000,[.factor 5]⟩
def r35 : Row := ⟨3877,20009073,20000000,[.weight]⟩
def r36 : Row := ⟨3943,10003203,10000000,[.factor 5]⟩
def r37 : Row := ⟨3967,100044487,100000000,[.weight]⟩
def r38 : Row := ⟨4153,25007687,25000000,[.factor 5]⟩
def r39 : Row := ⟨4297,100029941,100000000,[.factor 13]⟩
def r40 : Row := ⟨4327,5001489,5000000,[.factor 17]⟩
def r41 : Row := ⟨4423,50014639,50000000,[.factor 5]⟩
def r42 : Row := ⟨4561,50014297,50000000,[.factor 7]⟩
def r43 : Row := ⟨5431,100034291,100000000,[.weight]⟩
def r44 : Row := ⟨5557,20006733,20000000,[.weight]⟩
def r45 : Row := ⟨6397,100022301,100000000,[.factor 11]⟩
def r46 : Row := ⟨6481,50011049,50000000,[.factor 13]⟩
def r47 : Row := ⟨6823,4000853,4000000,[.factor 5]⟩
def r48 : Row := ⟨7321,12502541,12500000,[.factor 11]⟩
def r49 : Row := ⟨7573,100019873,100000000,[.factor 5]⟩
def r50 : Row := ⟨7753,50009783,50000000,[.factor 5]⟩
def r51 : Row := ⟨7873,10001937,10000000,[.factor 5]⟩
def r52 : Row := ⟨7927,100019283,100000000,[.factor 83]⟩
def r53 : Row := ⟨7933,50009637,50000000,[.factor 5]⟩
def r54 : Row := ⟨7993,100019179,100000000,[.factor 5]⟩
def r55 : Row := ⟨8431,100018529,100000000,[.factor 13]⟩
def r56 : Row := ⟨8581,50009161,50000000,[.factor 131]⟩
def r57 : Row := ⟨9001,50008889,50000000,[.factor 47]⟩
def r58 : Row := ⟨9043,50008863,50000000,[.factor 5]⟩
def r59 : Row := ⟨9421,100017283,100000000,[.factor 83]⟩
def r60 : Row := ⟨9631,100017051,100000000,[.factor 11]⟩
def r61 : Row := ⟨9733,50008471,50000000,[.factor 5]⟩
def r62 : Row := ⟨9781,25004223,25000000,[.factor 31]⟩
def r63 : Row := ⟨10513,5000809,5000000,[.factor 5]⟩
def r64 : Row := ⟨10663,50008023,50000000,[.factor 5]⟩
def r65 : Row := ⟨10861,800127,800000,[.factor 7]⟩
def r66 : Row := ⟨11113,50007833,50000000,[.factor 5]⟩
def r67 : Row := ⟨11353,25003869,25000000,[.factor 5]⟩
def r68 : Row := ⟨11437,25003853,25000000,[.factor 89]⟩
def r69 : Row := ⟨11833,100015119,100000000,[.factor 5]⟩
def r70 : Row := ⟨11941,50007521,50000000,[.factor 11]⟩
def r71 : Row := ⟨12277,100014813,100000000,[.factor 43]⟩
def r72 : Row := ⟨12487,25003669,25000000,[.factor 13]⟩
def r73 : Row := ⟨12697,6250909,6250000,[.factor 67]⟩
def r74 : Row := ⟨12823,50007233,50000000,[.factor 5]⟩
def r75 : Row := ⟨13297,25003547,25000000,[.factor 7]⟩
def r76 : Row := ⟨13873,25003469,25000000,[.factor 5]⟩
def r77 : Row := ⟨14293,3125427,3125000,[.factor 5]⟩
def r78 : Row := ⟨14713,20002693,20000000,[.factor 5]⟩
def r79 : Row := ⟨14731,6250841,6250000,[.factor 17]⟩
def r80 : Row := ⟨14983,50006671,50000000,[.factor 5]⟩
def rows : List Row := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80]
private theorem check0 : rowOK rows 577 r0=true := by decide +kernel
private theorem check1 : rowOK rows 577 r1=true := by decide +kernel
private theorem check2 : rowOK rows 577 r2=true := by decide +kernel
private theorem check3 : rowOK rows 577 r3=true := by decide +kernel
private theorem check4 : rowOK rows 577 r4=true := by decide +kernel
private theorem check5 : rowOK rows 577 r5=true := by decide +kernel
private theorem check6 : rowOK rows 577 r6=true := by decide +kernel
private theorem check7 : rowOK rows 577 r7=true := by decide +kernel
private theorem check8 : rowOK rows 577 r8=true := by decide +kernel
private theorem check9 : rowOK rows 577 r9=true := by decide +kernel
private theorem check10 : rowOK rows 577 r10=true := by decide +kernel
private theorem check11 : rowOK rows 577 r11=true := by decide +kernel
private theorem check12 : rowOK rows 577 r12=true := by decide +kernel
private theorem check13 : rowOK rows 577 r13=true := by decide +kernel
private theorem check14 : rowOK rows 577 r14=true := by decide +kernel
private theorem check15 : rowOK rows 577 r15=true := by decide +kernel
private theorem check16 : rowOK rows 577 r16=true := by decide +kernel
private theorem check17 : rowOK rows 577 r17=true := by decide +kernel
private theorem check18 : rowOK rows 577 r18=true := by decide +kernel
private theorem check19 : rowOK rows 577 r19=true := by decide +kernel
private theorem check20 : rowOK rows 577 r20=true := by decide +kernel
private theorem check21 : rowOK rows 577 r21=true := by decide +kernel
private theorem check22 : rowOK rows 577 r22=true := by decide +kernel
private theorem check23 : rowOK rows 577 r23=true := by decide +kernel
private theorem check24 : rowOK rows 577 r24=true := by decide +kernel
private theorem check25 : rowOK rows 577 r25=true := by decide +kernel
private theorem check26 : rowOK rows 577 r26=true := by decide +kernel
private theorem check27 : rowOK rows 577 r27=true := by decide +kernel
private theorem check28 : rowOK rows 577 r28=true := by decide +kernel
private theorem check29 : rowOK rows 577 r29=true := by decide +kernel
private theorem check30 : rowOK rows 577 r30=true := by decide +kernel
private theorem check31 : rowOK rows 577 r31=true := by decide +kernel
private theorem check32 : rowOK rows 577 r32=true := by decide +kernel
private theorem check33 : rowOK rows 577 r33=true := by decide +kernel
private theorem check34 : rowOK rows 577 r34=true := by decide +kernel
private theorem check35 : rowOK rows 577 r35=true := by decide +kernel
private theorem check36 : rowOK rows 577 r36=true := by decide +kernel
private theorem check37 : rowOK rows 577 r37=true := by decide +kernel
private theorem check38 : rowOK rows 577 r38=true := by decide +kernel
private theorem check39 : rowOK rows 577 r39=true := by decide +kernel
private theorem check40 : rowOK rows 577 r40=true := by decide +kernel
private theorem check41 : rowOK rows 577 r41=true := by decide +kernel
private theorem check42 : rowOK rows 577 r42=true := by decide +kernel
private theorem check43 : rowOK rows 577 r43=true := by decide +kernel
private theorem check44 : rowOK rows 577 r44=true := by decide +kernel
private theorem check45 : rowOK rows 577 r45=true := by decide +kernel
private theorem check46 : rowOK rows 577 r46=true := by decide +kernel
private theorem check47 : rowOK rows 577 r47=true := by decide +kernel
private theorem check48 : rowOK rows 577 r48=true := by decide +kernel
private theorem check49 : rowOK rows 577 r49=true := by decide +kernel
private theorem check50 : rowOK rows 577 r50=true := by decide +kernel
private theorem check51 : rowOK rows 577 r51=true := by decide +kernel
private theorem check52 : rowOK rows 577 r52=true := by decide +kernel
private theorem check53 : rowOK rows 577 r53=true := by decide +kernel
private theorem check54 : rowOK rows 577 r54=true := by decide +kernel
private theorem check55 : rowOK rows 577 r55=true := by decide +kernel
private theorem check56 : rowOK rows 577 r56=true := by decide +kernel
private theorem check57 : rowOK rows 577 r57=true := by decide +kernel
private theorem check58 : rowOK rows 577 r58=true := by decide +kernel
private theorem check59 : rowOK rows 577 r59=true := by decide +kernel
private theorem check60 : rowOK rows 577 r60=true := by decide +kernel
private theorem check61 : rowOK rows 577 r61=true := by decide +kernel
private theorem check62 : rowOK rows 577 r62=true := by decide +kernel
private theorem check63 : rowOK rows 577 r63=true := by decide +kernel
private theorem check64 : rowOK rows 577 r64=true := by decide +kernel
private theorem check65 : rowOK rows 577 r65=true := by decide +kernel
private theorem check66 : rowOK rows 577 r66=true := by decide +kernel
private theorem check67 : rowOK rows 577 r67=true := by decide +kernel
private theorem check68 : rowOK rows 577 r68=true := by decide +kernel
private theorem check69 : rowOK rows 577 r69=true := by decide +kernel
private theorem check70 : rowOK rows 577 r70=true := by decide +kernel
private theorem check71 : rowOK rows 577 r71=true := by decide +kernel
private theorem check72 : rowOK rows 577 r72=true := by decide +kernel
private theorem check73 : rowOK rows 577 r73=true := by decide +kernel
private theorem check74 : rowOK rows 577 r74=true := by decide +kernel
private theorem check75 : rowOK rows 577 r75=true := by decide +kernel
private theorem check76 : rowOK rows 577 r76=true := by decide +kernel
private theorem check77 : rowOK rows 577 r77=true := by decide +kernel
private theorem check78 : rowOK rows 577 r78=true := by decide +kernel
private theorem check79 : rowOK rows 577 r79=true := by decide +kernel
private theorem check80 : rowOK rows 577 r80=true := by decide +kernel
theorem checked : ∀r∈rows,rowOK rows 577 r=true := by
  intro r m
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55
  · exact check56
  · exact check57
  · exact check58
  · exact check59
  · exact check60
  · exact check61
  · exact check62
  · exact check63
  · exact check64
  · exact check65
  · exact check66
  · exact check67
  · exact check68
  · exact check69
  · exact check70
  · exact check71
  · exact check72
  · exact check73
  · exact check74
  · exact check75
  · exact check76
  · exact check77
  · exact check78
  · exact check79
  · exact check80
end OMA.Fixed1729.Certified.Plan577
end

section
namespace OMA.Fixed1729.Certified.Plan577
open Finset
def small : Finset ℕ := {7,31,67,127,271,463,1087,2311,3943,8191,63103,78607,107647,131071}
def grid : Finset (ℕ×ℕ×ℕ) := {(1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,2,0),(1,2,1),(1,3,0),(2,0,0),(2,0,1),(2,0,2),(2,0,3),(2,1,0),(2,1,1),(2,1,2),(2,2,0),(2,2,1),(2,3,0),(3,0,0),(3,0,1),(3,0,2),(3,1,0),(3,1,1),(3,1,2),(3,2,0),(3,2,1),(3,3,0),(4,0,0),(4,0,1),(4,0,2),(4,1,0),(4,1,1),(4,2,0),(4,3,0),(5,0,0),(5,0,1),(5,0,2),(5,1,0),(5,1,1),(5,2,0),(6,0,0),(6,0,1),(6,0,2),(6,1,0),(6,1,1),(6,2,0),(7,0,0),(7,0,1),(7,0,2),(7,1,0),(7,1,1),(7,2,0),(8,0,0),(8,0,1),(8,1,0),(8,1,1),(8,2,0),(9,0,0),(9,0,1),(9,1,0),(10,0,0),(10,0,1),(10,1,0),(11,0,0),(11,0,1),(11,1,0),(12,0,0),(12,0,1),(12,1,0),(13,0,0),(14,0,0),(15,0,0),(16,0,0),(17,0,0)}
private theorem small_prime : ∀p∈small,p.Prime := fun p m => RootPrimes.sound p ((by decide +kernel : small⊆RootPrimes.known) m)
private theorem classify : ∀z∈grid,(Weights.rootValue z-1).Prime → Weights.rootValue z-1=3 ∨ Weights.rootValue z-1=577 ∨ Weights.rootValue z-1∈small := by
  intro z mz pp
  simp only [grid,mem_insert,mem_singleton] at mz
  rcases mz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Nat.not_prime_one pp).elim
  · exact (impossible_prime (p:=57) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1681) (d:=41) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=48777) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=33) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=985) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=28593) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=16761) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=9825) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=115) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=3363) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=97555) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=1971) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=57187) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1155) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=33523) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=19651) (d:=43) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=231) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=6727) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=135) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=114375) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=67047) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=39303) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=15) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=13455) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=7887) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4623) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · decide +kernel
  · exact (impossible_prime (p:=927) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=26911) (d:=17) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=543) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=15775) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=9247) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=63) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1855) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=53823) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=31551) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=18495) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=3711) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=2175) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=36991) (d:=71) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=255) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=7423) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4351) (d:=19) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=126207) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=73983) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=511) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=14847) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=8703) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1023) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=29695) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=17407) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=2047) (d:=23) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=59391) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=34815) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4095) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=118783) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=69631) (d:=179) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=16383) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=32767) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=65535) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
private theorem small_le : ∏p∈small,potential rows p ≤ 1249454260331/1000000000000 := product_le (by decide) (by decide +kernel) (by decide +kernel)
private theorem gridWeight : ∑z∈grid,Weights.cubeWeight z=17280875477259/7852730417152 := by decide +kernel
def limit : ℚ := 12497953/10000000
theorem root_bound {s : Finset ℕ} (pr : ∀p∈s,p.Prime) (off3 : 3∉s) (off : 577∉s)
    (shape : ∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=Weights.rootValue z ∧ 1≤z.1) :
    ∏p∈s,potential rows p ≤ limit := by
  have H := roots checked s small grid _ pr small_prime off3 off shape (by decide +kernel)
    classify gridWeight (by norm_num)
  apply H.trans
  unfold limit
  have hh := small_le
  norm_num at hh ⊢
  linarith
theorem numeric : (1+1/(2:ℚ)^28)*(8/5*(1+1/(17:ℚ)^14)*(1+1/(29:ℚ)^4))*limit < 2 := by norm_num [limit]
end OMA.Fixed1729.Certified.Plan577
end

section
namespace OMA.Fixed1729.Certified.Plan463
open Finset
def r0 : Row := ⟨7,11486677,10000000,[.absent,.factor 5,.square 7,.five,.child13,.weight,.factor 5,.red 11,.five,.factor 17]⟩
def r1 : Row := ⟨31,52572021,50000000,[.weight]⟩
def r2 : Row := ⟨61,10185829,10000000,[.factor 11,.weight,.weight]⟩
def r3 : Row := ⟨67,101543591,100000000,[.factor 7,.factor 5,.smaller 7,.factor 13,.child13,.weight,.factor 5,.factor 7,.factor 17,.factor 11]⟩
def r4 : Row := ⟨127,10079791,10000000,[.factor 11,.factor 5,.smaller 7,.five,.child13,.factor 17,.factor 5,.factor 37,.factor 7,.factor 13,.smaller 31,.factor 5,.smaller 37,.five,.factor 67,.factor 7,.factor 5,.factor 47,.factor 61,.weight,.weight,.factor 5,.factor 7,.factor 23,.smaller 73]⟩
def r5 : Row := ⟨223,100508423,100000000,[.factor 5,.weight,.weight]⟩
def r6 : Row := ⟨271,50290713,50000000,[.weight]⟩
def r7 : Row := ⟨433,100263537,100000000,[.factor 5,.weight,.factor 11]⟩
def r8 : Row := ⟨487,50107707,50000000,[.factor 7,.factor 5,.factor 17,.five,.factor 11,.weight,.factor 5]⟩
def r9 : Row := ⟨541,100211641,100000000,[.factor 23,.weight]⟩
def r10 : Row := ⟨577,100263837,100000000,[.weight]⟩
def r11 : Row := ⟨601,10025501,10000000,[.weight]⟩
def r12 : Row := ⟨811,50100153,50000000,[.weight]⟩
def r13 : Row := ⟨853,100135577,100000000,[.factor 5,.weight]⟩
def r14 : Row := ⟨937,100170499,100000000,[.weight]⟩
def r15 : Row := ⟨991,50058589,50000000,[.factor 7,.weight]⟩
def r16 : Row := ⟨1021,100119971,100000000,[.factor 13,.weight]⟩
def r17 : Row := ⟨1063,50048857,50000000,[.factor 5,.factor 11,.factor 23,.factor 7,.factor 29,.factor 5,.factor 31,.smaller 11,.five]⟩
def r18 : Row := ⟨1087,100095637,100000000,[.factor 41,.factor 5,.smaller 7,.five,.factor 59,.factor 7,.factor 5,.factor 13,.factor 17]⟩
def r19 : Row := ⟨1153,10009037,10000000,[.factor 5,.factor 23,.smaller 7,.five,.factor 31,.factor 5,.factor 7,.factor 97]⟩
def r20 : Row := ⟨1201,100088473,100000000,[.factor 7,.factor 13,.factor 17,.five,.factor 5]⟩
def r21 : Row := ⟨1621,50038453,50000000,[.factor 7,.weight]⟩
def r22 : Row := ⟨1777,50029957,50000000,[.factor 11,.factor 5,.smaller 7,.factor 7,.factor 47]⟩
def r23 : Row := ⟨1783,25014931,25000000,[.factor 5,.factor 17,.factor 109,.factor 13,.factor 151]⟩
def r24 : Row := ⟨1873,100063707,100000000,[.factor 5,.weight]⟩
def r25 : Row := ⟨1951,50030653,50000000,[.factor 47,.weight]⟩
def r26 : Row := ⟨2113,25014221,25000000,[.factor 5,.weight]⟩
def r27 : Row := ⟨2143,50025151,50000000,[.factor 5,.factor 7,.factor 19,.five]⟩
def r28 : Row := ⟨2281,20013883,20000000,[.weight]⟩
def r29 : Row := ⟨2293,400189,400000,[.factor 5,.factor 13,.factor 47,.factor 11]⟩
def r30 : Row := ⟨2311,50042403,50000000,[.weight]⟩
def r31 : Row := ⟨2953,100041737,100000000,[.factor 5,.weight]⟩
def r32 : Row := ⟨3121,50019843,50000000,[.factor 79,.weight]⟩
def r33 : Row := ⟨3373,20006657,20000000,[.factor 5,.factor 11,.smaller 7]⟩
def r34 : Row := ⟨3463,20006503,20000000,[.factor 5,.factor 13,.smaller 7]⟩
def r35 : Row := ⟨3583,10003489,10000000,[.factor 5]⟩
def r36 : Row := ⟨3793,50015001,50000000,[.factor 5,.factor 19,.smaller 7]⟩
def r37 : Row := ⟨3877,50021167,50000000,[.weight]⟩
def r38 : Row := ⟨3943,12503963,12500000,[.factor 5]⟩
def r39 : Row := ⟨3967,6252591,6250000,[.weight]⟩
def r40 : Row := ⟨4153,100030101,100000000,[.factor 5]⟩
def r41 : Row := ⟨4297,10002691,10000000,[.factor 13,.factor 5]⟩
def r42 : Row := ⟨4327,25006687,25000000,[.factor 17,.factor 5]⟩
def r43 : Row := ⟨4423,100026247,100000000,[.factor 5,.factor 41]⟩
def r44 : Row := ⟨4561,100025563,100000000,[.factor 7,.factor 11]⟩
def r45 : Row := ⟨4621,25010379,25000000,[.weight]⟩
def r46 : Row := ⟨5431,100031261,100000000,[.weight]⟩
def r47 : Row := ⟨5557,50015317,50000000,[.weight]⟩
def r48 : Row := ⟨6397,10001927,10000000,[.factor 11,.factor 5]⟩
def r49 : Row := ⟨6481,100019067,100000000,[.factor 13,.factor 139]⟩
def r50 : Row := ⟨6823,50009161,50000000,[.factor 5]⟩
def r51 : Row := ⟨7321,100017297,100000000,[.factor 11]⟩
def r52 : Row := ⟨7573,50008421,50000000,[.factor 5]⟩
def r53 : Row := ⟨7753,12502067,12500000,[.factor 5]⟩
def r54 : Row := ⟨7873,100016339,100000000,[.factor 5]⟩
def r55 : Row := ⟨7927,100016253,100000000,[.factor 83]⟩
def r56 : Row := ⟨7933,100016243,100000000,[.factor 5]⟩
def r57 : Row := ⟨7993,25004037,25000000,[.factor 5]⟩
def r58 : Row := ⟨8167,50011003,50000000,[.weight]⟩
def r59 : Row := ⟨8191,1562843,1562500,[.weight]⟩
def r60 : Row := ⟨8287,5001087,5000000,[.weight]⟩
def r61 : Row := ⟨8431,50007749,50000000,[.factor 13]⟩
def r62 : Row := ⟨8581,100015291,100000000,[.factor 131]⟩
def r63 : Row := ⟨9001,100014747,100000000,[.factor 47]⟩
def r64 : Row := ⟨9043,12501837,12500000,[.factor 5]⟩
def r65 : Row := ⟨9127,50010037,50000000,[.weight]⟩
def r66 : Row := ⟨9241,100019871,100000000,[.weight]⟩
def r67 : Row := ⟨9421,25003563,25000000,[.factor 83]⟩
def r68 : Row := ⟨9631,5000701,5000000,[.factor 11]⟩
def r69 : Row := ⟨9733,12501739,12500000,[.factor 5]⟩
def r70 : Row := ⟨9781,100013861,100000000,[.factor 31]⟩
def r71 : Row := ⟨10177,100018377,100000000,[.weight]⟩
def r72 : Row := ⟨10513,100013149,100000000,[.factor 5]⟩
def r73 : Row := ⟨10597,50008897,50000000,[.weight]⟩
def r74 : Row := ⟨10663,20002603,20000000,[.factor 5]⟩
def r75 : Row := ⟨10861,20002569,20000000,[.factor 7]⟩
def r76 : Row := ⟨11113,25003159,25000000,[.factor 5]⟩
def r77 : Row := ⟨11353,20002489,20000000,[.factor 5]⟩
def r78 : Row := ⟨11437,100012381,100000000,[.factor 89]⟩
def r79 : Row := ⟨11833,12501511,12500000,[.factor 5]⟩
def r80 : Row := ⟨11941,25003003,25000000,[.factor 11]⟩
def r81 : Row := ⟨12277,100011783,100000000,[.factor 43]⟩
def r82 : Row := ⟨12487,50005823,50000000,[.factor 13]⟩
def r83 : Row := ⟨12697,100011513,100000000,[.factor 67]⟩
def r84 : Row := ⟨12823,25002859,25000000,[.factor 5]⟩
def r85 : Row := ⟨12967,50007603,50000000,[.weight]⟩
def r86 : Row := ⟨13297,50005579,50000000,[.factor 7]⟩
def r87 : Row := ⟨13537,100014719,100000000,[.weight]⟩
def r88 : Row := ⟨13873,20002169,20000000,[.factor 5]⟩
def r89 : Row := ⟨14293,50005317,50000000,[.factor 5]⟩
def r90 : Row := ⟨14713,50005217,50000000,[.factor 5]⟩
def r91 : Row := ⟨14731,50005213,50000000,[.factor 17]⟩
def r92 : Row := ⟨14983,100010311,100000000,[.factor 5]⟩
def r93 : Row := ⟨15217,100010209,100000000,[.factor 13]⟩
def r94 : Row := ⟨15493,25002523,25000000,[.factor 5]⟩
def r95 : Row := ⟨15511,25002521,25000000,[.factor 67]⟩
def r96 : Row := ⟨15583,50005027,50000000,[.factor 5]⟩
def r97 : Row := ⟨15607,20002009,20000000,[.factor 7]⟩
def r98 : Row := ⟨16057,20001973,20000000,[.factor 17]⟩
def r99 : Row := ⟨16141,100009833,100000000,[.factor 19]⟩
def r100 : Row := ⟨16183,12501227,12500000,[.factor 5]⟩
def r101 : Row := ⟨16333,625061,625000,[.factor 5]⟩
def r102 : Row := ⟨16381,50004871,50000000,[.factor 181]⟩
def r103 : Row := ⟨16573,100009671,100000000,[.factor 5]⟩
def r104 : Row := ⟨16903,100009553,100000000,[.factor 5]⟩
def r105 : Row := ⟨17317,25002353,25000000,[.factor 59]⟩
def r106 : Row := ⟨18223,800073,800000,[.factor 5]⟩
def r107 : Row := ⟨18253,25002279,25000000,[.factor 5]⟩
def r108 : Row := ⟨18427,12501133,12500000,[.factor 137]⟩
def r109 : Row := ⟨18481,12501131,12500000,[.factor 23]⟩
def r110 : Row := ⟨18493,20001809,20000000,[.factor 5]⟩
def r111 : Row := ⟨19333,10000881,10000000,[.factor 5]⟩
def r112 : Row := ⟨19543,50004377,50000000,[.factor 5]⟩
def r113 : Row := ⟨20233,5000429,5000000,[.factor 5]⟩
def r114 : Row := ⟨20341,100008553,100000000,[.factor 17]⟩
def r115 : Row := ⟨20353,2000171,2000000,[.factor 5]⟩
def r116 : Row := ⟨20521,10000851,10000000,[.factor 7]⟩
def r117 : Row := ⟨20551,100008503,100000000,[.factor 23]⟩
def r118 : Row := ⟨20593,100008493,100000000,[.factor 5]⟩
def r119 : Row := ⟨20887,4000337,4000000,[.factor 37]⟩
def r120 : Row := ⟨21013,25002099,25000000,[.factor 5]⟩
def r121 : Row := ⟨21193,25002089,25000000,[.factor 5]⟩
def r122 : Row := ⟨21433,100008303,100000000,[.factor 5]⟩
def r123 : Row := ⟨21727,1250103,1250000,[.factor 19]⟩
def r124 : Row := ⟨21841,12501027,12500000,[.factor 11]⟩
def r125 : Row := ⟨21937,25002049,25000000,[.factor 73]⟩
def r126 : Row := ⟨22273,100008127,100000000,[.factor 5]⟩
def r127 : Row := ⟨23197,25001987,25000000,[.factor 17]⟩
def r128 : Row := ⟨23623,10000787,10000000,[.factor 5]⟩
def r129 : Row := ⟨24121,100007783,100000000,[.factor 19]⟩
def r130 : Row := ⟨24247,100007761,100000000,[.factor 71]⟩
def r131 : Row := ⟨24373,5000387,5000000,[.factor 5]⟩
def r132 : Row := ⟨24877,100007657,100000000,[.factor 11]⟩
def r133 : Row := ⟨24967,50003821,50000000,[.factor 13]⟩
def r134 : Row := ⟨25357,100007581,100000000,[.factor 13]⟩
def r135 : Row := ⟨25633,50003769,50000000,[.factor 5]⟩
def r136 : Row := ⟨25801,100007513,100000000,[.factor 11]⟩
def r137 : Row := ⟨25867,100007503,100000000,[.factor 11]⟩
def r138 : Row := ⟨25933,100007493,100000000,[.factor 5]⟩
def r139 : Row := ⟨25951,10000749,10000000,[.factor 17]⟩
def r140 : Row := ⟨26053,4000299,4000000,[.factor 5]⟩
def r141 : Row := ⟨27031,100007337,100000000,[.factor 7]⟩
def r142 : Row := ⟨27073,100007331,100000000,[.factor 5]⟩
def r143 : Row := ⟨27397,100007287,100000000,[.factor 157]⟩
def rows : List Row := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95,r96,r97,r98,r99,r100,r101,r102,r103,r104,r105,r106,r107,r108,r109,r110,r111,r112,r113,r114,r115,r116,r117,r118,r119,r120,r121,r122,r123,r124,r125,r126,r127,r128,r129,r130,r131,r132,r133,r134,r135,r136,r137,r138,r139,r140,r141,r142,r143]
private theorem check0 : rowOK rows 463 r0=true := by decide +kernel
private theorem check1 : rowOK rows 463 r1=true := by decide +kernel
private theorem check2 : rowOK rows 463 r2=true := by decide +kernel
private theorem check3 : rowOK rows 463 r3=true := by decide +kernel
private theorem check4 : rowOK rows 463 r4=true := by decide +kernel
private theorem check5 : rowOK rows 463 r5=true := by decide +kernel
private theorem check6 : rowOK rows 463 r6=true := by decide +kernel
private theorem check7 : rowOK rows 463 r7=true := by decide +kernel
private theorem check8 : rowOK rows 463 r8=true := by decide +kernel
private theorem check9 : rowOK rows 463 r9=true := by decide +kernel
private theorem check10 : rowOK rows 463 r10=true := by decide +kernel
private theorem check11 : rowOK rows 463 r11=true := by decide +kernel
private theorem check12 : rowOK rows 463 r12=true := by decide +kernel
private theorem check13 : rowOK rows 463 r13=true := by decide +kernel
private theorem check14 : rowOK rows 463 r14=true := by decide +kernel
private theorem check15 : rowOK rows 463 r15=true := by decide +kernel
private theorem check16 : rowOK rows 463 r16=true := by decide +kernel
private theorem check17 : rowOK rows 463 r17=true := by decide +kernel
private theorem check18 : rowOK rows 463 r18=true := by decide +kernel
private theorem check19 : rowOK rows 463 r19=true := by decide +kernel
private theorem check20 : rowOK rows 463 r20=true := by decide +kernel
private theorem check21 : rowOK rows 463 r21=true := by decide +kernel
private theorem check22 : rowOK rows 463 r22=true := by decide +kernel
private theorem check23 : rowOK rows 463 r23=true := by decide +kernel
private theorem check24 : rowOK rows 463 r24=true := by decide +kernel
private theorem check25 : rowOK rows 463 r25=true := by decide +kernel
private theorem check26 : rowOK rows 463 r26=true := by decide +kernel
private theorem check27 : rowOK rows 463 r27=true := by decide +kernel
private theorem check28 : rowOK rows 463 r28=true := by decide +kernel
private theorem check29 : rowOK rows 463 r29=true := by decide +kernel
private theorem check30 : rowOK rows 463 r30=true := by decide +kernel
private theorem check31 : rowOK rows 463 r31=true := by decide +kernel
private theorem check32 : rowOK rows 463 r32=true := by decide +kernel
private theorem check33 : rowOK rows 463 r33=true := by decide +kernel
private theorem check34 : rowOK rows 463 r34=true := by decide +kernel
private theorem check35 : rowOK rows 463 r35=true := by decide +kernel
private theorem check36 : rowOK rows 463 r36=true := by decide +kernel
private theorem check37 : rowOK rows 463 r37=true := by decide +kernel
private theorem check38 : rowOK rows 463 r38=true := by decide +kernel
private theorem check39 : rowOK rows 463 r39=true := by decide +kernel
private theorem check40 : rowOK rows 463 r40=true := by decide +kernel
private theorem check41 : rowOK rows 463 r41=true := by decide +kernel
private theorem check42 : rowOK rows 463 r42=true := by decide +kernel
private theorem check43 : rowOK rows 463 r43=true := by decide +kernel
private theorem check44 : rowOK rows 463 r44=true := by decide +kernel
private theorem check45 : rowOK rows 463 r45=true := by decide +kernel
private theorem check46 : rowOK rows 463 r46=true := by decide +kernel
private theorem check47 : rowOK rows 463 r47=true := by decide +kernel
private theorem check48 : rowOK rows 463 r48=true := by decide +kernel
private theorem check49 : rowOK rows 463 r49=true := by decide +kernel
private theorem check50 : rowOK rows 463 r50=true := by decide +kernel
private theorem check51 : rowOK rows 463 r51=true := by decide +kernel
private theorem check52 : rowOK rows 463 r52=true := by decide +kernel
private theorem check53 : rowOK rows 463 r53=true := by decide +kernel
private theorem check54 : rowOK rows 463 r54=true := by decide +kernel
private theorem check55 : rowOK rows 463 r55=true := by decide +kernel
private theorem check56 : rowOK rows 463 r56=true := by decide +kernel
private theorem check57 : rowOK rows 463 r57=true := by decide +kernel
private theorem check58 : rowOK rows 463 r58=true := by decide +kernel
private theorem check59 : rowOK rows 463 r59=true := by decide +kernel
private theorem check60 : rowOK rows 463 r60=true := by decide +kernel
private theorem check61 : rowOK rows 463 r61=true := by decide +kernel
private theorem check62 : rowOK rows 463 r62=true := by decide +kernel
private theorem check63 : rowOK rows 463 r63=true := by decide +kernel
private theorem check64 : rowOK rows 463 r64=true := by decide +kernel
private theorem check65 : rowOK rows 463 r65=true := by decide +kernel
private theorem check66 : rowOK rows 463 r66=true := by decide +kernel
private theorem check67 : rowOK rows 463 r67=true := by decide +kernel
private theorem check68 : rowOK rows 463 r68=true := by decide +kernel
private theorem check69 : rowOK rows 463 r69=true := by decide +kernel
private theorem check70 : rowOK rows 463 r70=true := by decide +kernel
private theorem check71 : rowOK rows 463 r71=true := by decide +kernel
private theorem check72 : rowOK rows 463 r72=true := by decide +kernel
private theorem check73 : rowOK rows 463 r73=true := by decide +kernel
private theorem check74 : rowOK rows 463 r74=true := by decide +kernel
private theorem check75 : rowOK rows 463 r75=true := by decide +kernel
private theorem check76 : rowOK rows 463 r76=true := by decide +kernel
private theorem check77 : rowOK rows 463 r77=true := by decide +kernel
private theorem check78 : rowOK rows 463 r78=true := by decide +kernel
private theorem check79 : rowOK rows 463 r79=true := by decide +kernel
private theorem check80 : rowOK rows 463 r80=true := by decide +kernel
private theorem check81 : rowOK rows 463 r81=true := by decide +kernel
private theorem check82 : rowOK rows 463 r82=true := by decide +kernel
private theorem check83 : rowOK rows 463 r83=true := by decide +kernel
private theorem check84 : rowOK rows 463 r84=true := by decide +kernel
private theorem check85 : rowOK rows 463 r85=true := by decide +kernel
private theorem check86 : rowOK rows 463 r86=true := by decide +kernel
private theorem check87 : rowOK rows 463 r87=true := by decide +kernel
private theorem check88 : rowOK rows 463 r88=true := by decide +kernel
private theorem check89 : rowOK rows 463 r89=true := by decide +kernel
private theorem check90 : rowOK rows 463 r90=true := by decide +kernel
private theorem check91 : rowOK rows 463 r91=true := by decide +kernel
private theorem check92 : rowOK rows 463 r92=true := by decide +kernel
private theorem check93 : rowOK rows 463 r93=true := by decide +kernel
private theorem check94 : rowOK rows 463 r94=true := by decide +kernel
private theorem check95 : rowOK rows 463 r95=true := by decide +kernel
private theorem check96 : rowOK rows 463 r96=true := by decide +kernel
private theorem check97 : rowOK rows 463 r97=true := by decide +kernel
private theorem check98 : rowOK rows 463 r98=true := by decide +kernel
private theorem check99 : rowOK rows 463 r99=true := by decide +kernel
private theorem check100 : rowOK rows 463 r100=true := by decide +kernel
private theorem check101 : rowOK rows 463 r101=true := by decide +kernel
private theorem check102 : rowOK rows 463 r102=true := by decide +kernel
private theorem check103 : rowOK rows 463 r103=true := by decide +kernel
private theorem check104 : rowOK rows 463 r104=true := by decide +kernel
private theorem check105 : rowOK rows 463 r105=true := by decide +kernel
private theorem check106 : rowOK rows 463 r106=true := by decide +kernel
private theorem check107 : rowOK rows 463 r107=true := by decide +kernel
private theorem check108 : rowOK rows 463 r108=true := by decide +kernel
private theorem check109 : rowOK rows 463 r109=true := by decide +kernel
private theorem check110 : rowOK rows 463 r110=true := by decide +kernel
private theorem check111 : rowOK rows 463 r111=true := by decide +kernel
private theorem check112 : rowOK rows 463 r112=true := by decide +kernel
private theorem check113 : rowOK rows 463 r113=true := by decide +kernel
private theorem check114 : rowOK rows 463 r114=true := by decide +kernel
private theorem check115 : rowOK rows 463 r115=true := by decide +kernel
private theorem check116 : rowOK rows 463 r116=true := by decide +kernel
private theorem check117 : rowOK rows 463 r117=true := by decide +kernel
private theorem check118 : rowOK rows 463 r118=true := by decide +kernel
private theorem check119 : rowOK rows 463 r119=true := by decide +kernel
private theorem check120 : rowOK rows 463 r120=true := by decide +kernel
private theorem check121 : rowOK rows 463 r121=true := by decide +kernel
private theorem check122 : rowOK rows 463 r122=true := by decide +kernel
private theorem check123 : rowOK rows 463 r123=true := by decide +kernel
private theorem check124 : rowOK rows 463 r124=true := by decide +kernel
private theorem check125 : rowOK rows 463 r125=true := by decide +kernel
private theorem check126 : rowOK rows 463 r126=true := by decide +kernel
private theorem check127 : rowOK rows 463 r127=true := by decide +kernel
private theorem check128 : rowOK rows 463 r128=true := by decide +kernel
private theorem check129 : rowOK rows 463 r129=true := by decide +kernel
private theorem check130 : rowOK rows 463 r130=true := by decide +kernel
private theorem check131 : rowOK rows 463 r131=true := by decide +kernel
private theorem check132 : rowOK rows 463 r132=true := by decide +kernel
private theorem check133 : rowOK rows 463 r133=true := by decide +kernel
private theorem check134 : rowOK rows 463 r134=true := by decide +kernel
private theorem check135 : rowOK rows 463 r135=true := by decide +kernel
private theorem check136 : rowOK rows 463 r136=true := by decide +kernel
private theorem check137 : rowOK rows 463 r137=true := by decide +kernel
private theorem check138 : rowOK rows 463 r138=true := by decide +kernel
private theorem check139 : rowOK rows 463 r139=true := by decide +kernel
private theorem check140 : rowOK rows 463 r140=true := by decide +kernel
private theorem check141 : rowOK rows 463 r141=true := by decide +kernel
private theorem check142 : rowOK rows 463 r142=true := by decide +kernel
private theorem check143 : rowOK rows 463 r143=true := by decide +kernel
theorem checked : ∀r∈rows,rowOK rows 463 r=true := by
  intro r m
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55
  · exact check56
  · exact check57
  · exact check58
  · exact check59
  · exact check60
  · exact check61
  · exact check62
  · exact check63
  · exact check64
  · exact check65
  · exact check66
  · exact check67
  · exact check68
  · exact check69
  · exact check70
  · exact check71
  · exact check72
  · exact check73
  · exact check74
  · exact check75
  · exact check76
  · exact check77
  · exact check78
  · exact check79
  · exact check80
  · exact check81
  · exact check82
  · exact check83
  · exact check84
  · exact check85
  · exact check86
  · exact check87
  · exact check88
  · exact check89
  · exact check90
  · exact check91
  · exact check92
  · exact check93
  · exact check94
  · exact check95
  · exact check96
  · exact check97
  · exact check98
  · exact check99
  · exact check100
  · exact check101
  · exact check102
  · exact check103
  · exact check104
  · exact check105
  · exact check106
  · exact check107
  · exact check108
  · exact check109
  · exact check110
  · exact check111
  · exact check112
  · exact check113
  · exact check114
  · exact check115
  · exact check116
  · exact check117
  · exact check118
  · exact check119
  · exact check120
  · exact check121
  · exact check122
  · exact check123
  · exact check124
  · exact check125
  · exact check126
  · exact check127
  · exact check128
  · exact check129
  · exact check130
  · exact check131
  · exact check132
  · exact check133
  · exact check134
  · exact check135
  · exact check136
  · exact check137
  · exact check138
  · exact check139
  · exact check140
  · exact check141
  · exact check142
  · exact check143
end OMA.Fixed1729.Certified.Plan463
end

section
namespace OMA.Fixed1729.Certified.Plan463
open Finset
def small : Finset ℕ := {7,31,67,127,271,577,1087,2311,3943,8191,63103,78607,107647,131071,228751,390223,524287}
def grid : Finset (ℕ×ℕ×ℕ) := {(1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,2,0),(1,2,1),(1,2,2),(1,3,0),(1,3,1),(1,4,0),(2,0,0),(2,0,1),(2,0,2),(2,0,3),(2,1,0),(2,1,1),(2,1,2),(2,2,0),(2,2,1),(2,3,0),(2,4,0),(3,0,0),(3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),(3,1,2),(3,2,0),(3,2,1),(3,3,0),(4,0,0),(4,0,1),(4,0,2),(4,0,3),(4,1,0),(4,1,1),(4,1,2),(4,2,0),(4,2,1),(4,3,0),(5,0,0),(5,0,1),(5,0,2),(5,1,0),(5,1,1),(5,1,2),(5,2,0),(5,2,1),(5,3,0),(6,0,0),(6,0,1),(6,0,2),(6,1,0),(6,1,1),(6,2,0),(6,3,0),(7,0,0),(7,0,1),(7,0,2),(7,1,0),(7,1,1),(7,2,0),(8,0,0),(8,0,1),(8,0,2),(8,1,0),(8,1,1),(8,2,0),(9,0,0),(9,0,1),(9,0,2),(9,1,0),(9,1,1),(9,2,0),(10,0,0),(10,0,1),(10,1,0),(10,1,1),(10,2,0),(11,0,0),(11,0,1),(11,1,0),(12,0,0),(12,0,1),(12,1,0),(13,0,0),(13,0,1),(13,1,0),(14,0,0),(14,0,1),(14,1,0),(15,0,0),(16,0,0),(17,0,0),(18,0,0),(19,0,0)}
private theorem small_prime : ∀p∈small,p.Prime := fun p m => RootPrimes.sound p ((by decide +kernel : small⊆RootPrimes.known) m)
private theorem classify : ∀z∈grid,(Weights.rootValue z-1).Prime → Weights.rootValue z-1=3 ∨ Weights.rootValue z-1=463 ∨ Weights.rootValue z-1∈small := by
  intro z mz pp
  simp only [grid,mem_insert,mem_singleton] at mz
  rcases mz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Nat.not_prime_one pp).elim
  · exact (impossible_prime (p:=57) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1681) (d:=41) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=48777) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=33) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=985) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=28593) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=16761) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=486097) (d:=241) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=9825) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=284953) (d:=79) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=167041) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=115) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=3363) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=97555) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=1971) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=57187) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1155) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=33523) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=19651) (d:=43) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=334083) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=231) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=6727) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=195111) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=135) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=114375) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=67047) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=39303) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=15) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=13455) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · decide +kernel
  · exact (impossible_prime (p:=7887) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=4623) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=134095) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · decide +kernel
  · exact (impossible_prime (p:=927) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=26911) (d:=17) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=543) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=15775) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=457503) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=9247) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=268191) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=157215) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=63) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1855) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=53823) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=31551) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=18495) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=314431) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=3711) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=2175) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=36991) (d:=71) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=255) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=7423) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=215295) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4351) (d:=19) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=126207) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=73983) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=511) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=14847) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=430591) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=8703) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=252415) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=147967) (d:=79) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1023) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=29695) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=17407) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=504831) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=295935) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=2047) (d:=23) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=59391) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=34815) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4095) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=118783) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=69631) (d:=179) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=237567) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=139263) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=16383) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=475135) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=278527) (d:=223) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=32767) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=65535) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=262143) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
private theorem small_le : ∏p∈small,potential rows p ≤ 1249708471147/1000000000000 := product_le (by decide) (by decide +kernel) (by decide +kernel)
private theorem gridWeight : ∑z∈grid,Weights.cubeWeight z=1175201387596219/533985668366336 := by decide +kernel
def limit : ℚ := 195283/156250
theorem root_bound {s : Finset ℕ} (pr : ∀p∈s,p.Prime) (off3 : 3∉s) (off : 463∉s)
    (shape : ∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=Weights.rootValue z ∧ 1≤z.1) :
    ∏p∈s,potential rows p ≤ limit := by
  have H := roots checked s small grid _ pr small_prime off3 off shape (by decide +kernel)
    classify gridWeight (by norm_num)
  apply H.trans
  unfold limit
  have hh := small_le
  norm_num at hh ⊢
  linarith
theorem numeric : (1+1/(2:ℚ)^28)*(8/5*(1+1/(17:ℚ)^14)*(1+1/(29:ℚ)^4))*limit < 2 := by norm_num [limit]
end OMA.Fixed1729.Certified.Plan463
end

section
namespace OMA.Fixed1729.Certified.Plan541
open Finset
def r0 : Row := ⟨7,14358143,12500000,[.absent,.factor 5,.square 7,.five,.child13,.weight,.factor 5,.red 11,.five,.factor 17]⟩
def r1 : Row := ⟨31,21028511,20000000,[.weight]⟩
def r2 : Row := ⟨61,2037137,2000000,[.factor 11,.weight,.weight]⟩
def r3 : Row := ⟨67,50771077,50000000,[.factor 7,.factor 5,.smaller 7,.factor 13,.child13,.weight,.factor 5,.factor 7,.factor 17,.factor 11]⟩
def r4 : Row := ⟨127,25199121,25000000,[.factor 11,.factor 5,.smaller 7,.five,.child13,.factor 17,.factor 5,.factor 37,.factor 7,.factor 13,.smaller 31,.factor 5,.smaller 37,.five,.factor 67,.factor 7,.factor 5,.factor 47,.factor 61,.weight,.weight,.factor 5,.factor 7,.factor 23,.smaller 73,.factor 97,.factor 5,.factor 59,.five]⟩
def r5 : Row := ⟨223,100507001,100000000,[.factor 5,.weight,.weight]⟩
def r6 : Row := ⟨271,50188341,50000000,[.absent,.factor 11,.smaller 7,.five,.factor 5,.factor 13,.factor 7,.smaller 11,.factor 17,.factor 5,.factor 53,.weight,.factor 11,.factor 7,.factor 5,.factor 107]⟩
def r7 : Row := ⟨433,100262119,100000000,[.factor 5,.weight,.factor 11]⟩
def r8 : Row := ⟨463,20043873,20000000,[.factor 5,.factor 7,.smaller 7,.factor 47,.child13,.factor 5,.factor 73,.factor 13,.factor 7,.factor 11,.factor 5,.factor 19,.smaller 37,.five,.factor 29,.factor 5,.factor 17,.factor 179,.five,.factor 43,.factor 5]⟩
def r9 : Row := ⟨487,100213997,100000000,[.factor 7,.factor 5,.factor 17,.five,.factor 11,.weight,.factor 5,.factor 7]⟩
def r10 : Row := ⟨577,5013121,5000000,[.weight]⟩
def r11 : Row := ⟨601,100254629,100000000,[.weight]⟩
def r12 : Row := ⟨811,100198889,100000000,[.weight]⟩
def r13 : Row := ⟨853,100135577,100000000,[.factor 5,.weight]⟩
def r14 : Row := ⟨937,25042271,25000000,[.weight]⟩
def r15 : Row := ⟨991,50057881,50000000,[.factor 7,.weight]⟩
def r16 : Row := ⟨1021,20023711,20000000,[.factor 13,.weight]⟩
def r17 : Row := ⟨1063,50048149,50000000,[.factor 5,.factor 11,.factor 23,.factor 7,.factor 29,.factor 5,.factor 31,.smaller 11,.five,.factor 13,.factor 5,.factor 41,.factor 11,.factor 277]⟩
def r18 : Row := ⟨1087,100094221,100000000,[.factor 41,.factor 5,.smaller 7,.five,.factor 59,.factor 7,.factor 5,.factor 13,.factor 17,.factor 29,.factor 19,.factor 5,.factor 7,.five]⟩
def r19 : Row := ⟨1153,20017791,20000000,[.factor 5,.factor 23,.smaller 7,.five,.factor 31,.factor 5,.factor 7,.factor 97,.five,.smaller 7,.factor 5,.factor 13,.factor 41]⟩
def r20 : Row := ⟨1201,100088093,100000000,[.factor 7,.factor 13,.factor 17,.five,.factor 5,.weight]⟩
def r21 : Row := ⟨1621,100075491,100000000,[.factor 7,.weight]⟩
def r22 : Row := ⟨1777,100058499,100000000,[.factor 11,.factor 5,.smaller 7,.factor 7,.factor 47,.factor 101,.factor 5,.factor 41,.factor 23]⟩
def r23 : Row := ⟨1783,100058309,100000000,[.factor 5,.factor 17,.factor 109,.factor 13,.factor 151,.factor 5,.factor 7,.factor 19,.factor 59]⟩
def r24 : Row := ⟨1873,100062293,100000000,[.factor 5,.weight]⟩
def r25 : Row := ⟨1951,100059891,100000000,[.factor 47,.weight]⟩
def r26 : Row := ⟨2113,100055469,100000000,[.factor 5,.weight]⟩
def r27 : Row := ⟨2143,100048887,100000000,[.factor 5,.factor 7,.factor 19,.five,.child13,.factor 5,.factor 11]⟩
def r28 : Row := ⟨2281,25017,25000,[.weight]⟩
def r29 : Row := ⟨2293,20009167,20000000,[.factor 5,.factor 13,.factor 47,.factor 11,.child13,.factor 5,.smaller 19]⟩
def r30 : Row := ⟨2311,100083391,100000000,[.weight]⟩
def r31 : Row := ⟨2953,100040323,100000000,[.factor 5,.weight]⟩
def r32 : Row := ⟨3121,781549,781250,[.factor 79,.weight]⟩
def r33 : Row := ⟨3373,100031871,100000000,[.factor 5,.factor 11,.smaller 7,.factor 7,.child13]⟩
def r34 : Row := ⟨3463,1000311,1000000,[.factor 5,.factor 13,.smaller 7,.five]⟩
def r35 : Row := ⟨3583,12504203,12500000,[.factor 5,.weight]⟩
def r36 : Row := ⟨3793,25007147,25000000,[.factor 5,.factor 19,.smaller 7,.factor 7]⟩
def r37 : Row := ⟨3877,100040919,100000000,[.weight]⟩
def r38 : Row := ⟨3943,25007689,25000000,[.factor 5,.weight]⟩
def r39 : Row := ⟨3967,10004097,10000000,[.weight]⟩
def r40 : Row := ⟨4153,50014657,50000000,[.factor 5,.weight]⟩
def r41 : Row := ⟨4297,20005099,20000000,[.factor 13,.factor 5,.factor 43,.factor 7]⟩
def r42 : Row := ⟨4423,390722,390625,[.factor 5,.factor 41,.factor 19,.factor 7]⟩
def r43 : Row := ⟨4561,25006037,25000000,[.factor 7,.factor 11,.smaller 7]⟩
def r44 : Row := ⟨4621,50020051,50000000,[.weight]⟩
def r45 : Row := ⟨5431,20005969,20000000,[.weight]⟩
def r46 : Row := ⟨5557,100029247,100000000,[.weight]⟩
def r47 : Row := ⟨6397,20003571,20000000,[.factor 11,.factor 5,.factor 13]⟩
def r48 : Row := ⟨6481,100017653,100000000,[.factor 13,.factor 139]⟩
def r49 : Row := ⟨6823,50009161,50000000,[.factor 5]⟩
def r50 : Row := ⟨7321,4000683,4000000,[.factor 11]⟩
def r51 : Row := ⟨7573,25003857,25000000,[.factor 5,.factor 47]⟩
def r52 : Row := ⟨7753,100015121,100000000,[.factor 5,.factor 13]⟩
def r53 : Row := ⟨7873,50007939,50000000,[.factor 5]⟩
def r54 : Row := ⟨7927,50007419,50000000,[.factor 83,.factor 5]⟩
def r55 : Row := ⟨7933,50007879,50000000,[.factor 5]⟩
def r56 : Row := ⟨7993,50007367,50000000,[.factor 5,.factor 11]⟩
def r57 : Row := ⟨8167,100020591,100000000,[.weight]⟩
def r58 : Row := ⟨8191,50010269,50000000,[.weight]⟩
def r59 : Row := ⟨8287,50010163,50000000,[.weight]⟩
def r60 : Row := ⟨8431,100014827,100000000,[.factor 13]⟩
def r61 : Row := ⟨8581,100013877,100000000,[.factor 131,.factor 19]⟩
def r62 : Row := ⟨9001,100013333,100000000,[.factor 47,.factor 13]⟩
def r63 : Row := ⟨9043,100013281,100000000,[.factor 5,.factor 73]⟩
def r64 : Row := ⟨9127,100018659,100000000,[.weight]⟩
def r65 : Row := ⟨9241,100018457,100000000,[.weight]⟩
def r66 : Row := ⟨9421,100013269,100000000,[.factor 83]⟩
def r67 : Row := ⟨9631,5000649,5000000,[.factor 11]⟩
def r68 : Row := ⟨9733,25003211,25000000,[.factor 5]⟩
def r69 : Row := ⟨9781,100012447,100000000,[.factor 31,.factor 13]⟩
def r70 : Row := ⟨10177,100016963,100000000,[.weight]⟩
def r71 : Row := ⟨10513,20002347,20000000,[.factor 5,.factor 31]⟩
def r72 : Row := ⟨10597,100016379,100000000,[.weight]⟩
def r73 : Row := ⟨10663,25002931,25000000,[.factor 5]⟩
def r74 : Row := ⟨10861,10001143,10000000,[.factor 7,.factor 17]⟩
def r75 : Row := ⟨11113,100011249,100000000,[.factor 5]⟩
def r76 : Row := ⟨11353,100011031,100000000,[.factor 5]⟩
def r77 : Row := ⟨11437,50005483,50000000,[.factor 89]⟩
def r78 : Row := ⟨11833,50005337,50000000,[.factor 5]⟩
def r79 : Row := ⟨11941,100010597,100000000,[.factor 11]⟩
def r80 : Row := ⟨12277,781331,781250,[.factor 43]⟩
def r81 : Row := ⟨12487,100010231,100000000,[.factor 13]⟩
def r82 : Row := ⟨12697,100010099,100000000,[.factor 67]⟩
def r83 : Row := ⟨12823,100010021,100000000,[.factor 5]⟩
def r84 : Row := ⟨12967,3125431,3125000,[.weight]⟩
def r85 : Row := ⟨13297,100009743,100000000,[.factor 7]⟩
def r86 : Row := ⟨13537,20002661,20000000,[.weight]⟩
def r87 : Row := ⟨13873,100009431,100000000,[.factor 5]⟩
def r88 : Row := ⟨14197,10001279,10000000,[.weight]⟩
def r89 : Row := ⟨14293,100009219,100000000,[.factor 5]⟩
def r90 : Row := ⟨14461,100012597,100000000,[.weight]⟩
def r91 : Row := ⟨14713,5000451,5000000,[.factor 5]⟩
def r92 : Row := ⟨14731,100009011,100000000,[.factor 17]⟩
def r93 : Row := ⟨14983,100008897,100000000,[.factor 5]⟩
def r94 : Row := ⟨15217,50004397,50000000,[.factor 13]⟩
def r95 : Row := ⟨15427,100011947,100000000,[.weight]⟩
def r96 : Row := ⟨15493,100008677,100000000,[.factor 5]⟩
def r97 : Row := ⟨15511,10000867,10000000,[.factor 67]⟩
def r98 : Row := ⟨15583,312527,312500,[.factor 5]⟩
def r99 : Row := ⟨15607,10000863,10000000,[.factor 7]⟩
def r100 : Row := ⟨16057,100008451,100000000,[.factor 17]⟩
def r101 : Row := ⟨16141,50004209,50000000,[.factor 19]⟩
def r102 : Row := ⟨16183,50004201,50000000,[.factor 5]⟩
def r103 : Row := ⟨16333,20001669,20000000,[.factor 5]⟩
def r104 : Row := ⟨16381,12501041,12500000,[.factor 181]⟩
def r105 : Row := ⟨16573,100008257,100000000,[.factor 5]⟩
def r106 : Row := ⟨16903,100008139,100000000,[.factor 5]⟩
def r107 : Row := ⟨16981,100011057,100000000,[.weight]⟩
def r108 : Row := ⟨17191,100010949,100000000,[.weight]⟩
def r109 : Row := ⟨17317,50003999,50000000,[.factor 59]⟩
def r110 : Row := ⟨18223,10000771,10000000,[.factor 5]⟩
def r111 : Row := ⟨18253,100007701,100000000,[.factor 5]⟩
def r112 : Row := ⟨18427,2000153,2000000,[.factor 137]⟩
def r113 : Row := ⟨18481,50003817,50000000,[.factor 23]⟩
def r114 : Row := ⟨18493,10000763,10000000,[.factor 5]⟩
def r115 : Row := ⟨18661,50005131,50000000,[.weight]⟩
def r116 : Row := ⟨19231,12501253,12500000,[.weight]⟩
def r117 : Row := ⟨19333,20001479,20000000,[.factor 5]⟩
def r118 : Row := ⟨19417,100009949,100000000,[.weight]⟩
def r119 : Row := ⟨19543,5000367,5000000,[.factor 5]⟩
def r120 : Row := ⟨20233,20001433,20000000,[.factor 5]⟩
def r121 : Row := ⟨20341,100007139,100000000,[.factor 17]⟩
def r122 : Row := ⟨20353,3125223,3125000,[.factor 5]⟩
def r123 : Row := ⟨20521,12500887,12500000,[.factor 7]⟩
def r124 : Row := ⟨20551,100007089,100000000,[.factor 23]⟩
def r125 : Row := ⟨20593,100007079,100000000,[.factor 5]⟩
def r126 : Row := ⟨20887,100007011,100000000,[.factor 37]⟩
def r127 : Row := ⟨21013,50003491,50000000,[.factor 5]⟩
def r128 : Row := ⟨21193,100006941,100000000,[.factor 5]⟩
def r129 : Row := ⟨21433,100006889,100000000,[.factor 5]⟩
def r130 : Row := ⟨21601,6250573,6250000,[.weight]⟩
def r131 : Row := ⟨21727,4000273,4000000,[.factor 19]⟩
def r132 : Row := ⟨21841,100006801,100000000,[.factor 11]⟩
def r133 : Row := ⟨21937,100006781,100000000,[.factor 73]⟩
def r134 : Row := ⟨22273,100006713,100000000,[.factor 5]⟩
def r135 : Row := ⟨23197,50003267,50000000,[.factor 17]⟩
def r136 : Row := ⟨23623,12500807,12500000,[.factor 5]⟩
def r137 : Row := ⟨24121,100006369,100000000,[.factor 19]⟩
def r138 : Row := ⟨24247,100006347,100000000,[.factor 71]⟩
def r139 : Row := ⟨24373,50003163,50000000,[.factor 5]⟩
def r140 : Row := ⟨24877,100006243,100000000,[.factor 11]⟩
def r141 : Row := ⟨24967,25001557,25000000,[.factor 13]⟩
def r142 : Row := ⟨25357,100006167,100000000,[.factor 13]⟩
def r143 : Row := ⟨25633,25001531,25000000,[.factor 5]⟩
def r144 : Row := ⟨25801,100006099,100000000,[.factor 11]⟩
def r145 : Row := ⟨25867,100006089,100000000,[.factor 11]⟩
def r146 : Row := ⟨25933,100006079,100000000,[.factor 5]⟩
def r147 : Row := ⟨25951,25001519,25000000,[.factor 17]⟩
def r148 : Row := ⟨26053,100006061,100000000,[.factor 5]⟩
def r149 : Row := ⟨27031,50002961,50000000,[.factor 7]⟩
def r150 : Row := ⟨27073,100005917,100000000,[.factor 5]⟩
def r151 : Row := ⟨27397,100005873,100000000,[.factor 157]⟩
def r152 : Row := ⟨27901,100005807,100000000,[.factor 41]⟩
def r153 : Row := ⟨27943,50002901,50000000,[.factor 5]⟩
def r154 : Row := ⟨28393,20001149,20000000,[.factor 5]⟩
def r155 : Row := ⟨28663,6250357,6250000,[.factor 5]⟩
def r156 : Row := ⟨28921,100005681,100000000,[.factor 7]⟩
def r157 : Row := ⟨29401,12500703,12500000,[.factor 127]⟩
def r158 : Row := ⟨29443,100005619,100000000,[.factor 5]⟩
def r159 : Row := ⟨29581,100005603,100000000,[.factor 67]⟩
def r160 : Row := ⟨29833,4000223,4000000,[.factor 5]⟩
def r161 : Row := ⟨29881,100005569,100000000,[.factor 13]⟩
def r162 : Row := ⟨29983,50002779,50000000,[.factor 5]⟩
def r163 : Row := ⟨30253,12500691,12500000,[.factor 5]⟩
def r164 : Row := ⟨30853,12500683,12500000,[.factor 5]⟩
def r165 : Row := ⟨30937,20001091,20000000,[.factor 7]⟩
def r166 : Row := ⟨31231,4000217,4000000,[.factor 7]⟩
def r167 : Row := ⟨31513,25001349,25000000,[.factor 5]⟩
def r168 : Row := ⟨31543,100005393,100000000,[.factor 5]⟩
def r169 : Row := ⟨32353,50002657,50000000,[.factor 5]⟩
def r170 : Row := ⟨32983,20001051,20000000,[.factor 5]⟩
def r171 : Row := ⟨33223,100005233,100000000,[.factor 5]⟩
def r172 : Row := ⟨33961,100005167,100000000,[.factor 7]⟩
def r173 : Row := ⟨34303,50002569,50000000,[.factor 5]⟩
def r174 : Row := ⟨34327,6250321,6250000,[.factor 13]⟩
def r175 : Row := ⟨34381,100005131,100000000,[.factor 7]⟩
def r176 : Row := ⟨34471,25001281,25000000,[.factor 71]⟩
def r177 : Row := ⟨34543,50002559,50000000,[.factor 5]⟩
def r178 : Row := ⟨34687,50002553,50000000,[.factor 173]⟩
def r179 : Row := ⟨35257,100005059,100000000,[.factor 107]⟩
def r180 : Row := ⟨35401,12500631,12500000,[.factor 101]⟩
def r181 : Row := ⟨36007,20001,20000,[.factor 23]⟩
def r182 : Row := ⟨36313,100004977,100000000,[.factor 5]⟩
def r183 : Row := ⟨36637,12500619,12500000,[.factor 47]⟩
def r184 : Row := ⟨36721,50002473,50000000,[.factor 271]⟩
def r185 : Row := ⟨36973,100004927,100000000,[.factor 5]⟩
def r186 : Row := ⟨37057,100004921,100000000,[.factor 13]⟩
def r187 : Row := ⟨37117,100004917,100000000,[.factor 19]⟩
def r188 : Row := ⟨37321,50002451,50000000,[.factor 7]⟩
def r189 : Row := ⟨37447,100004893,100000000,[.factor 7]⟩
def r190 : Row := ⟨37561,20000977,20000000,[.factor 43]⟩
def r191 : Row := ⟨37633,1250061,1250000,[.factor 5]⟩
def r192 : Row := ⟨37813,100004867,100000000,[.factor 5]⟩
def r193 : Row := ⟨38431,4000193,4000000,[.factor 101]⟩
def r194 : Row := ⟨38461,100004823,100000000,[.factor 13]⟩
def r195 : Row := ⟨38737,25001201,25000000,[.factor 11]⟩
def r196 : Row := ⟨38833,50002399,50000000,[.factor 5]⟩
def r197 : Row := ⟨39157,100004777,100000000,[.factor 71]⟩
def r198 : Row := ⟨39241,100004771,100000000,[.factor 13]⟩
def r199 : Row := ⟨39367,100004763,100000000,[.factor 43]⟩
def r200 : Row := ⟨39703,50002371,50000000,[.factor 5]⟩
def r201 : Row := ⟨39877,100004731,100000000,[.factor 173]⟩
def r202 : Row := ⟨40423,100004697,100000000,[.factor 5]⟩
def r203 : Row := ⟨40543,100004689,100000000,[.factor 5]⟩
def r204 : Row := ⟨40867,10000467,10000000,[.factor 37]⟩
def r205 : Row := ⟨41047,100004659,100000000,[.factor 11]⟩
def r206 : Row := ⟨41113,20000931,20000000,[.factor 5]⟩
def r207 : Row := ⟨41341,50002321,50000000,[.factor 89]⟩
def r208 : Row := ⟨41593,100004627,100000000,[.factor 5]⟩
def r209 : Row := ⟨41761,100004617,100000000,[.factor 17]⟩
def r210 : Row := ⟨41941,100004607,100000000,[.factor 7]⟩
def r211 : Row := ⟨42013,100004603,100000000,[.factor 5]⟩
def r212 : Row := ⟨42391,50002291,50000000,[.factor 149]⟩
def r213 : Row := ⟨42577,100004571,100000000,[.factor 17]⟩
def r214 : Row := ⟨42841,100004557,100000000,[.factor 47]⟩
def r215 : Row := ⟨42853,25001139,25000000,[.factor 5]⟩
def r216 : Row := ⟨42937,12500569,12500000,[.factor 79]⟩
def r217 : Row := ⟨43063,20000909,20000000,[.factor 5]⟩
def r218 : Row := ⟨43201,50002269,50000000,[.factor 7]⟩
def r219 : Row := ⟨44071,25001123,25000000,[.factor 19]⟩
def r220 : Row := ⟨44281,100004481,100000000,[.factor 11]⟩
def r221 : Row := ⟨44533,25001117,25000000,[.factor 5]⟩
def r222 : Row := ⟨44617,6250279,6250000,[.factor 17]⟩
def r223 : Row := ⟨44701,5000223,5000000,[.factor 13]⟩
def r224 : Row := ⟨44773,12500557,12500000,[.factor 5]⟩
def r225 : Row := ⟨44887,100004451,100000000,[.factor 107]⟩
def rows : List Row := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95,r96,r97,r98,r99,r100,r101,r102,r103,r104,r105,r106,r107,r108,r109,r110,r111,r112,r113,r114,r115,r116,r117,r118,r119,r120,r121,r122,r123,r124,r125,r126,r127,r128,r129,r130,r131,r132,r133,r134,r135,r136,r137,r138,r139,r140,r141,r142,r143,r144,r145,r146,r147,r148,r149,r150,r151,r152,r153,r154,r155,r156,r157,r158,r159,r160,r161,r162,r163,r164,r165,r166,r167,r168,r169,r170,r171,r172,r173,r174,r175,r176,r177,r178,r179,r180,r181,r182,r183,r184,r185,r186,r187,r188,r189,r190,r191,r192,r193,r194,r195,r196,r197,r198,r199,r200,r201,r202,r203,r204,r205,r206,r207,r208,r209,r210,r211,r212,r213,r214,r215,r216,r217,r218,r219,r220,r221,r222,r223,r224,r225]
private theorem check0 : rowOK rows 541 r0=true := by decide +kernel
private theorem check1 : rowOK rows 541 r1=true := by decide +kernel
private theorem check2 : rowOK rows 541 r2=true := by decide +kernel
private theorem check3 : rowOK rows 541 r3=true := by decide +kernel
private theorem check4 : rowOK rows 541 r4=true := by decide +kernel
private theorem check5 : rowOK rows 541 r5=true := by decide +kernel
private theorem check6 : rowOK rows 541 r6=true := by decide +kernel
private theorem check7 : rowOK rows 541 r7=true := by decide +kernel
private theorem check8 : rowOK rows 541 r8=true := by decide +kernel
private theorem check9 : rowOK rows 541 r9=true := by decide +kernel
private theorem check10 : rowOK rows 541 r10=true := by decide +kernel
private theorem check11 : rowOK rows 541 r11=true := by decide +kernel
private theorem check12 : rowOK rows 541 r12=true := by decide +kernel
private theorem check13 : rowOK rows 541 r13=true := by decide +kernel
private theorem check14 : rowOK rows 541 r14=true := by decide +kernel
private theorem check15 : rowOK rows 541 r15=true := by decide +kernel
private theorem check16 : rowOK rows 541 r16=true := by decide +kernel
private theorem check17 : rowOK rows 541 r17=true := by decide +kernel
private theorem check18 : rowOK rows 541 r18=true := by decide +kernel
private theorem check19 : rowOK rows 541 r19=true := by decide +kernel
private theorem check20 : rowOK rows 541 r20=true := by decide +kernel
private theorem check21 : rowOK rows 541 r21=true := by decide +kernel
private theorem check22 : rowOK rows 541 r22=true := by decide +kernel
private theorem check23 : rowOK rows 541 r23=true := by decide +kernel
private theorem check24 : rowOK rows 541 r24=true := by decide +kernel
private theorem check25 : rowOK rows 541 r25=true := by decide +kernel
private theorem check26 : rowOK rows 541 r26=true := by decide +kernel
private theorem check27 : rowOK rows 541 r27=true := by decide +kernel
private theorem check28 : rowOK rows 541 r28=true := by decide +kernel
private theorem check29 : rowOK rows 541 r29=true := by decide +kernel
private theorem check30 : rowOK rows 541 r30=true := by decide +kernel
private theorem check31 : rowOK rows 541 r31=true := by decide +kernel
private theorem check32 : rowOK rows 541 r32=true := by decide +kernel
private theorem check33 : rowOK rows 541 r33=true := by decide +kernel
private theorem check34 : rowOK rows 541 r34=true := by decide +kernel
private theorem check35 : rowOK rows 541 r35=true := by decide +kernel
private theorem check36 : rowOK rows 541 r36=true := by decide +kernel
private theorem check37 : rowOK rows 541 r37=true := by decide +kernel
private theorem check38 : rowOK rows 541 r38=true := by decide +kernel
private theorem check39 : rowOK rows 541 r39=true := by decide +kernel
private theorem check40 : rowOK rows 541 r40=true := by decide +kernel
private theorem check41 : rowOK rows 541 r41=true := by decide +kernel
private theorem check42 : rowOK rows 541 r42=true := by decide +kernel
private theorem check43 : rowOK rows 541 r43=true := by decide +kernel
private theorem check44 : rowOK rows 541 r44=true := by decide +kernel
private theorem check45 : rowOK rows 541 r45=true := by decide +kernel
private theorem check46 : rowOK rows 541 r46=true := by decide +kernel
private theorem check47 : rowOK rows 541 r47=true := by decide +kernel
private theorem check48 : rowOK rows 541 r48=true := by decide +kernel
private theorem check49 : rowOK rows 541 r49=true := by decide +kernel
private theorem check50 : rowOK rows 541 r50=true := by decide +kernel
private theorem check51 : rowOK rows 541 r51=true := by decide +kernel
private theorem check52 : rowOK rows 541 r52=true := by decide +kernel
private theorem check53 : rowOK rows 541 r53=true := by decide +kernel
private theorem check54 : rowOK rows 541 r54=true := by decide +kernel
private theorem check55 : rowOK rows 541 r55=true := by decide +kernel
private theorem check56 : rowOK rows 541 r56=true := by decide +kernel
private theorem check57 : rowOK rows 541 r57=true := by decide +kernel
private theorem check58 : rowOK rows 541 r58=true := by decide +kernel
private theorem check59 : rowOK rows 541 r59=true := by decide +kernel
private theorem check60 : rowOK rows 541 r60=true := by decide +kernel
private theorem check61 : rowOK rows 541 r61=true := by decide +kernel
private theorem check62 : rowOK rows 541 r62=true := by decide +kernel
private theorem check63 : rowOK rows 541 r63=true := by decide +kernel
private theorem check64 : rowOK rows 541 r64=true := by decide +kernel
private theorem check65 : rowOK rows 541 r65=true := by decide +kernel
private theorem check66 : rowOK rows 541 r66=true := by decide +kernel
private theorem check67 : rowOK rows 541 r67=true := by decide +kernel
private theorem check68 : rowOK rows 541 r68=true := by decide +kernel
private theorem check69 : rowOK rows 541 r69=true := by decide +kernel
private theorem check70 : rowOK rows 541 r70=true := by decide +kernel
private theorem check71 : rowOK rows 541 r71=true := by decide +kernel
private theorem check72 : rowOK rows 541 r72=true := by decide +kernel
private theorem check73 : rowOK rows 541 r73=true := by decide +kernel
private theorem check74 : rowOK rows 541 r74=true := by decide +kernel
private theorem check75 : rowOK rows 541 r75=true := by decide +kernel
private theorem check76 : rowOK rows 541 r76=true := by decide +kernel
private theorem check77 : rowOK rows 541 r77=true := by decide +kernel
private theorem check78 : rowOK rows 541 r78=true := by decide +kernel
private theorem check79 : rowOK rows 541 r79=true := by decide +kernel
private theorem check80 : rowOK rows 541 r80=true := by decide +kernel
private theorem check81 : rowOK rows 541 r81=true := by decide +kernel
private theorem check82 : rowOK rows 541 r82=true := by decide +kernel
private theorem check83 : rowOK rows 541 r83=true := by decide +kernel
private theorem check84 : rowOK rows 541 r84=true := by decide +kernel
private theorem check85 : rowOK rows 541 r85=true := by decide +kernel
private theorem check86 : rowOK rows 541 r86=true := by decide +kernel
private theorem check87 : rowOK rows 541 r87=true := by decide +kernel
private theorem check88 : rowOK rows 541 r88=true := by decide +kernel
private theorem check89 : rowOK rows 541 r89=true := by decide +kernel
private theorem check90 : rowOK rows 541 r90=true := by decide +kernel
private theorem check91 : rowOK rows 541 r91=true := by decide +kernel
private theorem check92 : rowOK rows 541 r92=true := by decide +kernel
private theorem check93 : rowOK rows 541 r93=true := by decide +kernel
private theorem check94 : rowOK rows 541 r94=true := by decide +kernel
private theorem check95 : rowOK rows 541 r95=true := by decide +kernel
private theorem check96 : rowOK rows 541 r96=true := by decide +kernel
private theorem check97 : rowOK rows 541 r97=true := by decide +kernel
private theorem check98 : rowOK rows 541 r98=true := by decide +kernel
private theorem check99 : rowOK rows 541 r99=true := by decide +kernel
private theorem check100 : rowOK rows 541 r100=true := by decide +kernel
private theorem check101 : rowOK rows 541 r101=true := by decide +kernel
private theorem check102 : rowOK rows 541 r102=true := by decide +kernel
private theorem check103 : rowOK rows 541 r103=true := by decide +kernel
private theorem check104 : rowOK rows 541 r104=true := by decide +kernel
private theorem check105 : rowOK rows 541 r105=true := by decide +kernel
private theorem check106 : rowOK rows 541 r106=true := by decide +kernel
private theorem check107 : rowOK rows 541 r107=true := by decide +kernel
private theorem check108 : rowOK rows 541 r108=true := by decide +kernel
private theorem check109 : rowOK rows 541 r109=true := by decide +kernel
private theorem check110 : rowOK rows 541 r110=true := by decide +kernel
private theorem check111 : rowOK rows 541 r111=true := by decide +kernel
private theorem check112 : rowOK rows 541 r112=true := by decide +kernel
private theorem check113 : rowOK rows 541 r113=true := by decide +kernel
private theorem check114 : rowOK rows 541 r114=true := by decide +kernel
private theorem check115 : rowOK rows 541 r115=true := by decide +kernel
private theorem check116 : rowOK rows 541 r116=true := by decide +kernel
private theorem check117 : rowOK rows 541 r117=true := by decide +kernel
private theorem check118 : rowOK rows 541 r118=true := by decide +kernel
private theorem check119 : rowOK rows 541 r119=true := by decide +kernel
private theorem check120 : rowOK rows 541 r120=true := by decide +kernel
private theorem check121 : rowOK rows 541 r121=true := by decide +kernel
private theorem check122 : rowOK rows 541 r122=true := by decide +kernel
private theorem check123 : rowOK rows 541 r123=true := by decide +kernel
private theorem check124 : rowOK rows 541 r124=true := by decide +kernel
private theorem check125 : rowOK rows 541 r125=true := by decide +kernel
private theorem check126 : rowOK rows 541 r126=true := by decide +kernel
private theorem check127 : rowOK rows 541 r127=true := by decide +kernel
private theorem check128 : rowOK rows 541 r128=true := by decide +kernel
private theorem check129 : rowOK rows 541 r129=true := by decide +kernel
private theorem check130 : rowOK rows 541 r130=true := by decide +kernel
private theorem check131 : rowOK rows 541 r131=true := by decide +kernel
private theorem check132 : rowOK rows 541 r132=true := by decide +kernel
private theorem check133 : rowOK rows 541 r133=true := by decide +kernel
private theorem check134 : rowOK rows 541 r134=true := by decide +kernel
private theorem check135 : rowOK rows 541 r135=true := by decide +kernel
private theorem check136 : rowOK rows 541 r136=true := by decide +kernel
private theorem check137 : rowOK rows 541 r137=true := by decide +kernel
private theorem check138 : rowOK rows 541 r138=true := by decide +kernel
private theorem check139 : rowOK rows 541 r139=true := by decide +kernel
private theorem check140 : rowOK rows 541 r140=true := by decide +kernel
private theorem check141 : rowOK rows 541 r141=true := by decide +kernel
private theorem check142 : rowOK rows 541 r142=true := by decide +kernel
private theorem check143 : rowOK rows 541 r143=true := by decide +kernel
private theorem check144 : rowOK rows 541 r144=true := by decide +kernel
private theorem check145 : rowOK rows 541 r145=true := by decide +kernel
private theorem check146 : rowOK rows 541 r146=true := by decide +kernel
private theorem check147 : rowOK rows 541 r147=true := by decide +kernel
private theorem check148 : rowOK rows 541 r148=true := by decide +kernel
private theorem check149 : rowOK rows 541 r149=true := by decide +kernel
private theorem check150 : rowOK rows 541 r150=true := by decide +kernel
private theorem check151 : rowOK rows 541 r151=true := by decide +kernel
private theorem check152 : rowOK rows 541 r152=true := by decide +kernel
private theorem check153 : rowOK rows 541 r153=true := by decide +kernel
private theorem check154 : rowOK rows 541 r154=true := by decide +kernel
private theorem check155 : rowOK rows 541 r155=true := by decide +kernel
private theorem check156 : rowOK rows 541 r156=true := by decide +kernel
private theorem check157 : rowOK rows 541 r157=true := by decide +kernel
private theorem check158 : rowOK rows 541 r158=true := by decide +kernel
private theorem check159 : rowOK rows 541 r159=true := by decide +kernel
private theorem check160 : rowOK rows 541 r160=true := by decide +kernel
private theorem check161 : rowOK rows 541 r161=true := by decide +kernel
private theorem check162 : rowOK rows 541 r162=true := by decide +kernel
private theorem check163 : rowOK rows 541 r163=true := by decide +kernel
private theorem check164 : rowOK rows 541 r164=true := by decide +kernel
private theorem check165 : rowOK rows 541 r165=true := by decide +kernel
private theorem check166 : rowOK rows 541 r166=true := by decide +kernel
private theorem check167 : rowOK rows 541 r167=true := by decide +kernel
private theorem check168 : rowOK rows 541 r168=true := by decide +kernel
private theorem check169 : rowOK rows 541 r169=true := by decide +kernel
private theorem check170 : rowOK rows 541 r170=true := by decide +kernel
private theorem check171 : rowOK rows 541 r171=true := by decide +kernel
private theorem check172 : rowOK rows 541 r172=true := by decide +kernel
private theorem check173 : rowOK rows 541 r173=true := by decide +kernel
private theorem check174 : rowOK rows 541 r174=true := by decide +kernel
private theorem check175 : rowOK rows 541 r175=true := by decide +kernel
private theorem check176 : rowOK rows 541 r176=true := by decide +kernel
private theorem check177 : rowOK rows 541 r177=true := by decide +kernel
private theorem check178 : rowOK rows 541 r178=true := by decide +kernel
private theorem check179 : rowOK rows 541 r179=true := by decide +kernel
private theorem check180 : rowOK rows 541 r180=true := by decide +kernel
private theorem check181 : rowOK rows 541 r181=true := by decide +kernel
private theorem check182 : rowOK rows 541 r182=true := by decide +kernel
private theorem check183 : rowOK rows 541 r183=true := by decide +kernel
private theorem check184 : rowOK rows 541 r184=true := by decide +kernel
private theorem check185 : rowOK rows 541 r185=true := by decide +kernel
private theorem check186 : rowOK rows 541 r186=true := by decide +kernel
private theorem check187 : rowOK rows 541 r187=true := by decide +kernel
private theorem check188 : rowOK rows 541 r188=true := by decide +kernel
private theorem check189 : rowOK rows 541 r189=true := by decide +kernel
private theorem check190 : rowOK rows 541 r190=true := by decide +kernel
private theorem check191 : rowOK rows 541 r191=true := by decide +kernel
private theorem check192 : rowOK rows 541 r192=true := by decide +kernel
private theorem check193 : rowOK rows 541 r193=true := by decide +kernel
private theorem check194 : rowOK rows 541 r194=true := by decide +kernel
private theorem check195 : rowOK rows 541 r195=true := by decide +kernel
private theorem check196 : rowOK rows 541 r196=true := by decide +kernel
private theorem check197 : rowOK rows 541 r197=true := by decide +kernel
private theorem check198 : rowOK rows 541 r198=true := by decide +kernel
private theorem check199 : rowOK rows 541 r199=true := by decide +kernel
private theorem check200 : rowOK rows 541 r200=true := by decide +kernel
private theorem check201 : rowOK rows 541 r201=true := by decide +kernel
private theorem check202 : rowOK rows 541 r202=true := by decide +kernel
private theorem check203 : rowOK rows 541 r203=true := by decide +kernel
private theorem check204 : rowOK rows 541 r204=true := by decide +kernel
private theorem check205 : rowOK rows 541 r205=true := by decide +kernel
private theorem check206 : rowOK rows 541 r206=true := by decide +kernel
private theorem check207 : rowOK rows 541 r207=true := by decide +kernel
private theorem check208 : rowOK rows 541 r208=true := by decide +kernel
private theorem check209 : rowOK rows 541 r209=true := by decide +kernel
private theorem check210 : rowOK rows 541 r210=true := by decide +kernel
private theorem check211 : rowOK rows 541 r211=true := by decide +kernel
private theorem check212 : rowOK rows 541 r212=true := by decide +kernel
private theorem check213 : rowOK rows 541 r213=true := by decide +kernel
private theorem check214 : rowOK rows 541 r214=true := by decide +kernel
private theorem check215 : rowOK rows 541 r215=true := by decide +kernel
private theorem check216 : rowOK rows 541 r216=true := by decide +kernel
private theorem check217 : rowOK rows 541 r217=true := by decide +kernel
private theorem check218 : rowOK rows 541 r218=true := by decide +kernel
private theorem check219 : rowOK rows 541 r219=true := by decide +kernel
private theorem check220 : rowOK rows 541 r220=true := by decide +kernel
private theorem check221 : rowOK rows 541 r221=true := by decide +kernel
private theorem check222 : rowOK rows 541 r222=true := by decide +kernel
private theorem check223 : rowOK rows 541 r223=true := by decide +kernel
private theorem check224 : rowOK rows 541 r224=true := by decide +kernel
private theorem check225 : rowOK rows 541 r225=true := by decide +kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 3500000 in
theorem checked : ∀r∈rows,rowOK rows 541 r=true := by
  intro r m
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55
  · exact check56
  · exact check57
  · exact check58
  · exact check59
  · exact check60
  · exact check61
  · exact check62
  · exact check63
  · exact check64
  · exact check65
  · exact check66
  · exact check67
  · exact check68
  · exact check69
  · exact check70
  · exact check71
  · exact check72
  · exact check73
  · exact check74
  · exact check75
  · exact check76
  · exact check77
  · exact check78
  · exact check79
  · exact check80
  · exact check81
  · exact check82
  · exact check83
  · exact check84
  · exact check85
  · exact check86
  · exact check87
  · exact check88
  · exact check89
  · exact check90
  · exact check91
  · exact check92
  · exact check93
  · exact check94
  · exact check95
  · exact check96
  · exact check97
  · exact check98
  · exact check99
  · exact check100
  · exact check101
  · exact check102
  · exact check103
  · exact check104
  · exact check105
  · exact check106
  · exact check107
  · exact check108
  · exact check109
  · exact check110
  · exact check111
  · exact check112
  · exact check113
  · exact check114
  · exact check115
  · exact check116
  · exact check117
  · exact check118
  · exact check119
  · exact check120
  · exact check121
  · exact check122
  · exact check123
  · exact check124
  · exact check125
  · exact check126
  · exact check127
  · exact check128
  · exact check129
  · exact check130
  · exact check131
  · exact check132
  · exact check133
  · exact check134
  · exact check135
  · exact check136
  · exact check137
  · exact check138
  · exact check139
  · exact check140
  · exact check141
  · exact check142
  · exact check143
  · exact check144
  · exact check145
  · exact check146
  · exact check147
  · exact check148
  · exact check149
  · exact check150
  · exact check151
  · exact check152
  · exact check153
  · exact check154
  · exact check155
  · exact check156
  · exact check157
  · exact check158
  · exact check159
  · exact check160
  · exact check161
  · exact check162
  · exact check163
  · exact check164
  · exact check165
  · exact check166
  · exact check167
  · exact check168
  · exact check169
  · exact check170
  · exact check171
  · exact check172
  · exact check173
  · exact check174
  · exact check175
  · exact check176
  · exact check177
  · exact check178
  · exact check179
  · exact check180
  · exact check181
  · exact check182
  · exact check183
  · exact check184
  · exact check185
  · exact check186
  · exact check187
  · exact check188
  · exact check189
  · exact check190
  · exact check191
  · exact check192
  · exact check193
  · exact check194
  · exact check195
  · exact check196
  · exact check197
  · exact check198
  · exact check199
  · exact check200
  · exact check201
  · exact check202
  · exact check203
  · exact check204
  · exact check205
  · exact check206
  · exact check207
  · exact check208
  · exact check209
  · exact check210
  · exact check211
  · exact check212
  · exact check213
  · exact check214
  · exact check215
  · exact check216
  · exact check217
  · exact check218
  · exact check219
  · exact check220
  · exact check221
  · exact check222
  · exact check223
  · exact check224
  · exact check225
end OMA.Fixed1729.Certified.Plan541
end

section
namespace OMA.Fixed1729.Certified.Plan541
open Finset
def small : Finset ℕ := {7,31,67,127,271,463,577,1087,2311,3943,8191,63103,78607,107647,131071,228751,390223,524287}
def grid : Finset (ℕ×ℕ×ℕ) := {(1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,2,0),(1,2,1),(1,2,2),(1,3,0),(1,3,1),(1,4,0),(2,0,0),(2,0,1),(2,0,2),(2,0,3),(2,1,0),(2,1,1),(2,1,2),(2,2,0),(2,2,1),(2,3,0),(2,4,0),(3,0,0),(3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),(3,1,2),(3,2,0),(3,2,1),(3,3,0),(4,0,0),(4,0,1),(4,0,2),(4,0,3),(4,1,0),(4,1,1),(4,1,2),(4,2,0),(4,2,1),(4,3,0),(5,0,0),(5,0,1),(5,0,2),(5,1,0),(5,1,1),(5,1,2),(5,2,0),(5,2,1),(5,3,0),(6,0,0),(6,0,1),(6,0,2),(6,1,0),(6,1,1),(6,2,0),(6,3,0),(7,0,0),(7,0,1),(7,0,2),(7,1,0),(7,1,1),(7,2,0),(8,0,0),(8,0,1),(8,0,2),(8,1,0),(8,1,1),(8,2,0),(9,0,0),(9,0,1),(9,0,2),(9,1,0),(9,1,1),(9,2,0),(10,0,0),(10,0,1),(10,1,0),(10,1,1),(10,2,0),(11,0,0),(11,0,1),(11,1,0),(12,0,0),(12,0,1),(12,1,0),(13,0,0),(13,0,1),(13,1,0),(14,0,0),(14,0,1),(14,1,0),(15,0,0),(16,0,0),(17,0,0),(18,0,0),(19,0,0)}
private theorem small_prime : ∀p∈small,p.Prime := fun p m => RootPrimes.sound p ((by decide +kernel : small⊆RootPrimes.known) m)
private theorem classify : ∀z∈grid,(Weights.rootValue z-1).Prime → Weights.rootValue z-1=3 ∨ Weights.rootValue z-1=541 ∨ Weights.rootValue z-1∈small := by
  intro z mz pp
  simp only [grid,mem_insert,mem_singleton] at mz
  rcases mz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Nat.not_prime_one pp).elim
  · exact (impossible_prime (p:=57) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1681) (d:=41) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=48777) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=33) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=985) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=28593) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=16761) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=486097) (d:=241) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=9825) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=284953) (d:=79) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=167041) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=115) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=3363) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=97555) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=1971) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=57187) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1155) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=33523) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=19651) (d:=43) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=334083) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=231) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=6727) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=195111) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=135) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=114375) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=67047) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=39303) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=15) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=13455) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · decide +kernel
  · exact (impossible_prime (p:=7887) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=4623) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=134095) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · decide +kernel
  · exact (impossible_prime (p:=927) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=26911) (d:=17) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=543) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=15775) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=457503) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=9247) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=268191) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=157215) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=63) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1855) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=53823) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=31551) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=18495) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=314431) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=3711) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=2175) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=36991) (d:=71) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=255) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=7423) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=215295) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4351) (d:=19) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=126207) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=73983) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=511) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=14847) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=430591) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=8703) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=252415) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=147967) (d:=79) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1023) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=29695) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=17407) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=504831) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=295935) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=2047) (d:=23) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=59391) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=34815) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4095) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=118783) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=69631) (d:=179) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=237567) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=139263) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=16383) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=475135) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=278527) (d:=223) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=32767) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=65535) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=262143) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
private theorem small_le : ∏p∈small,potential rows p ≤ 1249747137347/1000000000000 := product_le (by decide) (by decide +kernel) (by decide +kernel)
private theorem gridWeight : ∑z∈grid,Weights.cubeWeight z=1175201387596219/533985668366336 := by decide +kernel
def limit : ℚ := 6249249/5000000
theorem root_bound {s : Finset ℕ} (pr : ∀p∈s,p.Prime) (off3 : 3∉s) (off : 541∉s)
    (shape : ∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=Weights.rootValue z ∧ 1≤z.1) :
    ∏p∈s,potential rows p ≤ limit := by
  have H := roots checked s small grid _ pr small_prime off3 off shape (by decide +kernel)
    classify gridWeight (by norm_num)
  apply H.trans
  unfold limit
  have hh := small_le
  norm_num at hh ⊢
  linarith
theorem numeric : (1+1/(2:ℚ)^28)*(8/5*(1+1/(17:ℚ)^14)*(1+1/(29:ℚ)^4))*limit < 2 := by norm_num [limit]
end OMA.Fixed1729.Certified.Plan541
end

section
namespace OMA.Fixed1729
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq le_fact_of_sq two_src)
def no13Primes : Finset ℕ := {7,31,61,67,127,223,271,463,541,577}
theorem no13_primes {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q)
    (ha : padicValNat 2 n%8=4) (three : n.factorization 3=1) (no13 : 13∉n.primeFactors) :
    no13Primes⊆n.primeFactors ∧ 14≤n.factorization 17 := by
  obtain ⟨b14,p61⟩ := large_exponent_when_no13 h spec card m17 v q9 uq ha three no13
  obtain ⟨p31,p67,p127⟩ := mandatory_when_no13 h spec card m17 v q9 uq ha three no13
  have p7 := seven h spec card m17 v q9 uq ha three
  have p271 := priced_forest_consequence (limited:=False) (bmin:=14) Certified.Plan271.checked
    (fun pr off3 off shape _ => Certified.Plan271.root_bound pr off3 off shape)
    Certified.Plan271.numeric h spec card m17 v q9 uq ha three no13 b14 False.elim
  have p223 := priced_forest_consequence (limited:=False) (bmin:=14) Certified.Plan223.checked
    (fun pr off3 off shape _ => Certified.Plan223.root_bound pr off3 off shape)
    Certified.Plan223.numeric h spec card m17 v q9 uq ha three no13 b14 False.elim
  have p577 := priced_forest_consequence (limited:=False) (bmin:=14) Certified.Plan577.checked
    (fun pr off3 off shape _ => Certified.Plan577.root_bound pr off3 off shape)
    Certified.Plan577.numeric h spec card m17 v q9 uq ha three no13 b14 False.elim
  have p463 := priced_forest_consequence (limited:=False) (bmin:=14) Certified.Plan463.checked
    (fun pr off3 off shape _ => Certified.Plan463.root_bound pr off3 off shape)
    Certified.Plan463.numeric h spec card m17 v q9 uq ha three no13 b14 False.elim
  have p541 := priced_forest_consequence (limited:=False) (bmin:=14) Certified.Plan541.checked
    (fun pr off3 off shape _ => Certified.Plan541.root_bound pr off3 off shape)
    Certified.Plan541.numeric h spec card m17 v q9 uq ha three no13 b14 False.elim
  refine ⟨?_,b14⟩
  intro p m
  simp only [no13Primes,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
end OMA.Fixed1729
end

section
namespace OMA.Fixed1729
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul prod_primeFactors_pow_self)
def ordinaryCore : Finset ℕ := insert 3 (insert 5 no13Primes)
def allowedSmall : Finset ℕ := {2,17,29} ∪ ordinaryCore
private def exactWeight (n p : ℕ) : ℚ := (1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p
private def wt (p : ℕ) : ℚ := 1+1/(p:ℚ)
private theorem all_weights {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏p∈n.primeFactors,exactWeight n p=2 := by
  have hx : ∏p∈n.primeFactors,(1+(p:ℚ)^n.factorization p)=2*n := by
    exact_mod_cast prod_eq_two_mul h
  have hy : ∏p∈n.primeFactors,(p:ℚ)^n.factorization p=n := by
    exact_mod_cast prod_primeFactors_pow_self h.2.ne'
  simp only [exactWeight,Finset.prod_div_distrib,hx,hy]
  have pos : (0:ℚ)<n := by exact_mod_cast h.2
  field_simp
theorem small_prime_cutoff {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q)
    (ha : padicValNat 2 n%8=4) (three : n.factorization 3=1) (no13 : 13∉n.primeFactors) :
    ∀p∈n.primeFactors,p≤197 → p∈allowedSmall := by
  classical
  obtain ⟨core,_⟩ := no13_primes h spec card m17 v q9 uq ha three no13
  obtain ⟨pair,_,_,five,_⟩ := support h spec card m17 v q9 uq
  have m3 : 3∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff,three];decide
  have base : ordinaryCore⊆n.primeFactors := by
    intro p mp
    rcases mem_insert.mp mp with rfl|m
    · exact m3
    rcases mem_insert.mp m with rfl|m
    · exact five
    · exact core m
  intro p mp low
  by_contra no
  have o : p∉({2,17,29}:Finset ℕ) := fun e => no (mem_union_left _ e)
  have pNot : p∉ordinaryCore := fun e => no (mem_union_right _ e)
  have off : p≠2 ∧ p≠17 ∧ p≠29 := by simpa using o
  have pp := Nat.prime_of_mem_primeFactors mp
  have p1 : n.factorization p=1 := simple h spec pair mp off.1 off.2.1 off.2.2
  have val (r : ℕ) (pos : 0<r) (one : n.factorization r=1) : exactWeight n r=wt r := by
    have pr : (0:ℚ)<r := by exact_mod_cast pos
    simp only [exactWeight,wt,one,pow_one]
    field_simp;ring
  have coreValue : ∏r∈ordinaryCore,exactWeight n r=∏r∈ordinaryCore,wt r := by
    apply prod_congr rfl;intro r mr
    have ns := (by decide : ∀r∈ordinaryCore,r≠2 ∧ r≠17 ∧ r≠29) r mr
    exact val r (Nat.prime_of_mem_primeFactors (base mr)).pos (simple h spec pair (base mr) ns.1 ns.2.1 ns.2.2)
  let T := insert p ordinaryCore
  have subs : T⊆n.primeFactors := insert_subset mp base
  have ones : 1 ≤ ∏r∈n.primeFactors\T,exactWeight n r := by
    apply Finset.one_le_prod
    intro r mr
    have pos := (Nat.prime_of_mem_primeFactors (mem_sdiff.mp mr).1).pos
    have rp : (0:ℚ)<r := by exact_mod_cast pos
    unfold exactWeight
    rw [le_div_iff₀ (pow_pos rp _)]
    linarith
  have ne : 0≤∏r∈T,exactWeight n r := prod_nonneg (fun r _ => by unfold exactWeight;positivity)
  have lim := mul_le_mul_of_nonneg_right ones ne
  rw [one_mul,prod_sdiff subs,all_weights h] at lim
  change ∏r∈insert p ordinaryCore,exactWeight n r≤2 at lim
  rw [prod_insert pNot,val _ pp.pos p1,coreValue] at lim
  have small : wt 197≤wt p := by
    unfold wt
    have pl : (p:ℚ)≤197 := by exact_mod_cast low
    have po : (0:ℚ)<p := by exact_mod_cast pp.pos
    gcongr
  have non : 0≤∏r∈ordinaryCore,wt r := Finset.prod_nonneg (fun r _ => by unfold wt;positivity)
  have bad : 2<wt 197*(∏r∈ordinaryCore,wt r) := by norm_num [ordinaryCore,no13Primes,wt]
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right small non).trans lim)) bad
end OMA.Fixed1729
end

section
namespace OMA.Fixed1729
open Finset
private theorem classify {F : Finset ℕ} (ctx : Rules F) (small : ∀p∈F,p≤197 → p∈allowedSmall)
    (core : no13Primes⊆F) {r : ℕ} (ms : r∈F) (ps : r.Prime) (off : r∉allowedSmall) :
    r=487 ∨ 1087 ≤ r := by
  have large : 197<r := by by_contra! low;exact off (small r ms low)
  have po : ordinary r := fun d => off (mem_union_left _ d)
  have not2 : r%3≠2 := fun m => ctx.red _ ms po (by omega) m
  have nz : r%3≠0 := by
    intro m
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ps).mp (Nat.dvd_of_mod_eq_zero m)
    omega
  have even := Nat.odd_iff.mp (ps.odd_of_ne_two (by omega))
  have f : ∃k,r=6*k+199 := ⟨(r-199)/6,by omega⟩
  obtain ⟨k,rfl⟩ := f
  by_cases hi : 1087 ≤ 6*k+199
  · exact Or.inr hi
  have bound : k<148 := by omega
  interval_cases k
  · exfalso
    exact ctx.five 199 ms (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=205) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    have m0 := ctx.child 211 ms (by decide) 53 (by decide +kernel) (by decide) (by decide)
    exact (by decide +kernel : 53∉allowedSmall) (small 53 m0 (by decide))
  · exact (Certified.impossible_prime (p:=217) (d:=7) (by decide) (by decide) (by decide) ps).elim
  · exact (off (by decide +kernel)).elim
  · exfalso
    exact ctx.five 229 ms (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=235) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    exact ctx.square 241 ms (by decide) 11 (by decide +kernel) (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=247) (d:=13) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=253) (d:=11) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=259) (d:=7) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=265) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exact (off (by decide +kernel)).elim
  · exfalso
    have m0 := ctx.child 277 ms (by decide) 139 (by decide +kernel) (by decide) (by decide)
    exact (by decide +kernel : 139∉allowedSmall) (small 139 m0 (by decide))
  · exfalso
    have m0 := ctx.child 283 ms (by decide) 71 (by decide +kernel) (by decide) (by decide)
    exact (by decide +kernel : 71∉allowedSmall) (small 71 m0 (by decide))
  · exact (Certified.impossible_prime (p:=289) (d:=17) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=295) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=301) (d:=7) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    exact ctx.distinct 307 ms (by decide) 223 (core (by decide)) (by decide) (by decide) 7 (by decide +kernel) (by decide) (by decide) (by decide)
  · exfalso
    have m0 := ctx.child 313 ms (by decide) 157 (by decide +kernel) (by decide) (by decide)
    exact (by decide +kernel : 157∉allowedSmall) (small 157 m0 (by decide))
  · exact (Certified.impossible_prime (p:=319) (d:=11) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=325) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    have m0 := ctx.child 331 ms (by decide) 83 (by decide +kernel) (by decide) (by decide)
    exact (by decide +kernel : 83∉allowedSmall) (small 83 m0 (by decide))
  · exfalso
    exact ctx.square 337 ms (by decide) 13 (by decide +kernel) (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=343) (d:=7) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    exact ctx.five 349 ms (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=355) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=361) (d:=19) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    have m0 := ctx.child 367 ms (by decide) 23 (by decide +kernel) (by decide) (by decide)
    exact (by decide +kernel : 23∉allowedSmall) (small 23 m0 (by decide))
  · exfalso
    have m0 := ctx.child 373 ms (by decide) 11 (by decide +kernel) (by decide) (by decide)
    exact (by decide +kernel : 11∉allowedSmall) (small 11 m0 (by decide))
  · exfalso
    exact ctx.five 379 ms (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=385) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=391) (d:=17) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    have m0 := ctx.child 397 ms (by decide) 199 (by decide +kernel) (by decide) (by decide)
    exact ctx.five 199 m0 (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=403) (d:=13) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    exact ctx.five 409 ms (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=415) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    have m0 := ctx.child 421 ms (by decide) 211 (by decide +kernel) (by decide) (by decide)
    have m1 := ctx.child 211 m0 (by decide) 53 (by decide +kernel) (by decide) (by decide)
    exact (by decide +kernel : 53∉allowedSmall) (small 53 m1 (by decide))
  · exact (Certified.impossible_prime (p:=427) (d:=7) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    exact ctx.distinct 433 ms (by decide) 223 (core (by decide)) (by decide) (by decide) 7 (by decide +kernel) (by decide) (by decide) (by decide)
  · exfalso
    exact ctx.five 439 ms (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=445) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=451) (d:=11) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    have m0 := ctx.child 457 ms (by decide) 229 (by decide +kernel) (by decide) (by decide)
    exact ctx.five 229 m0 (by decide) (by decide)
  · exact (off (by decide +kernel)).elim
  · exact (Certified.impossible_prime (p:=469) (d:=7) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=475) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=481) (d:=13) (by decide) (by decide) (by decide) ps).elim
  · exact Or.inl rfl
  · exact (Certified.impossible_prime (p:=493) (d:=17) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    exact ctx.five 499 ms (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=505) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=511) (d:=7) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=517) (d:=11) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    have m0 := ctx.child 523 ms (by decide) 131 (by decide +kernel) (by decide) (by decide)
    exact (by decide +kernel : 131∉allowedSmall) (small 131 m0 (by decide))
  · exact (Certified.impossible_prime (p:=529) (d:=23) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=535) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exact (off (by decide +kernel)).elim
  · exfalso
    have m0 := ctx.child 547 ms (by decide) 137 (by decide +kernel) (by decide) (by decide)
    exact (by decide +kernel : 137∉allowedSmall) (small 137 m0 (by decide))
  · exact (Certified.impossible_prime (p:=553) (d:=7) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=559) (d:=13) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=565) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    have m0 := ctx.child 571 ms (by decide) 11 (by decide +kernel) (by decide) (by decide)
    exact (by decide +kernel : 11∉allowedSmall) (small 11 m0 (by decide))
  · exact (off (by decide +kernel)).elim
  · exact (Certified.impossible_prime (p:=583) (d:=11) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=589) (d:=19) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=595) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    exact ctx.distinct 601 ms (by decide) 223 (core (by decide)) (by decide) (by decide) 7 (by decide +kernel) (by decide) (by decide) (by decide)
  · exfalso
    have m0 := ctx.child 607 ms (by decide) 19 (by decide +kernel) (by decide) (by decide)
    exact (by decide +kernel : 19∉allowedSmall) (small 19 m0 (by decide))
  · exfalso
    have m0 := ctx.child 613 ms (by decide) 307 (by decide +kernel) (by decide) (by decide)
    exact ctx.distinct 307 m0 (by decide) 223 (core (by decide)) (by decide) (by decide) 7 (by decide +kernel) (by decide) (by decide) (by decide)
  · exfalso
    exact ctx.five 619 ms (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=625) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    have m0 := ctx.child 631 ms (by decide) 79 (by decide +kernel) (by decide) (by decide)
    exact (by decide +kernel : 79∉allowedSmall) (small 79 m0 (by decide))
  · exact (Certified.impossible_prime (p:=637) (d:=7) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    exact ctx.distinct 643 ms (by decide) 223 (core (by decide)) (by decide) (by decide) 7 (by decide +kernel) (by decide) (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=649) (d:=11) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=655) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    have m0 := ctx.child 661 ms (by decide) 331 (by decide +kernel) (by decide) (by decide)
    have m1 := ctx.child 331 m0 (by decide) 83 (by decide +kernel) (by decide) (by decide)
    exact (by decide +kernel : 83∉allowedSmall) (small 83 m1 (by decide))
  · exact (Certified.impossible_prime (p:=667) (d:=23) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    have m0 := ctx.child 673 ms (by decide) 337 (by decide +kernel) (by decide) (by decide)
    exact ctx.square 337 m0 (by decide) 13 (by decide +kernel) (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=679) (d:=7) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=685) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    have m0 := ctx.child 691 ms (by decide) 173 (by decide +kernel) (by decide) (by decide)
    exact (by decide +kernel : 173∉allowedSmall) (small 173 m0 (by decide))
  · exact (Certified.impossible_prime (p:=697) (d:=17) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=703) (d:=19) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    exact ctx.five 709 ms (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=715) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=721) (d:=7) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    exact ctx.distinct 727 ms (by decide) 223 (core (by decide)) (by decide) (by decide) 7 (by decide +kernel) (by decide) (by decide) (by decide)
  · exfalso
    have m0 := ctx.child 733 ms (by decide) 367 (by decide +kernel) (by decide) (by decide)
    have m1 := ctx.child 367 m0 (by decide) 23 (by decide +kernel) (by decide) (by decide)
    exact (by decide +kernel : 23∉allowedSmall) (small 23 m1 (by decide))
  · exfalso
    exact ctx.five 739 ms (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=745) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    have m0 := ctx.child 751 ms (by decide) 47 (by decide +kernel) (by decide) (by decide)
    exact (by decide +kernel : 47∉allowedSmall) (small 47 m0 (by decide))
  · exfalso
    have m0 := ctx.child 757 ms (by decide) 379 (by decide +kernel) (by decide) (by decide)
    exact ctx.five 379 m0 (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=763) (d:=7) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    exact ctx.five 769 ms (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=775) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=781) (d:=11) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    have m0 := ctx.child 787 ms (by decide) 197 (by decide +kernel) (by decide) (by decide)
    exact (by decide +kernel : 197∉allowedSmall) (small 197 m0 (by decide))
  · exact (Certified.impossible_prime (p:=793) (d:=13) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=799) (d:=17) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=805) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    exact ctx.distinct 811 ms (by decide) 223 (core (by decide)) (by decide) (by decide) 7 (by decide +kernel) (by decide) (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=817) (d:=19) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    have m0 := ctx.child 823 ms (by decide) 103 (by decide +kernel) (by decide) (by decide)
    exact (by decide +kernel : 103∉allowedSmall) (small 103 m0 (by decide))
  · exfalso
    exact ctx.five 829 ms (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=835) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=841) (d:=29) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=847) (d:=7) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    exact ctx.distinct 853 ms (by decide) 223 (core (by decide)) (by decide) (by decide) 7 (by decide +kernel) (by decide) (by decide) (by decide)
  · exfalso
    exact ctx.five 859 ms (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=865) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=871) (d:=13) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    have m0 := ctx.child 877 ms (by decide) 439 (by decide +kernel) (by decide) (by decide)
    exact ctx.five 439 m0 (by decide) (by decide)
  · exfalso
    have m0 := ctx.child 883 ms (by decide) 13 (by decide +kernel) (by decide) (by decide)
    exact (by decide +kernel : 13∉allowedSmall) (small 13 m0 (by decide))
  · exact (Certified.impossible_prime (p:=889) (d:=7) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=895) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=901) (d:=17) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    have m0 := ctx.child 907 ms (by decide) 227 (by decide +kernel) (by decide) (by decide)
    exact ctx.red 227 m0 (by decide) (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=913) (d:=11) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    exact ctx.five 919 ms (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=925) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=931) (d:=7) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    exact ctx.distinct 937 ms (by decide) 223 (core (by decide)) (by decide) (by decide) 7 (by decide +kernel) (by decide) (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=943) (d:=23) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=949) (d:=13) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=955) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=961) (d:=31) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    exact ctx.square 967 ms (by decide) 11 (by decide +kernel) (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=973) (d:=7) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=979) (d:=11) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=985) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    exact ctx.distinct 991 ms (by decide) 61 (core (by decide)) (by decide) (by decide) 31 (by decide +kernel) (by decide) (by decide) (by decide)
  · exfalso
    have m0 := ctx.child 997 ms (by decide) 499 (by decide +kernel) (by decide) (by decide)
    exact ctx.five 499 m0 (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=1003) (d:=17) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    exact ctx.five 1009 ms (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=1015) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    exact ctx.distinct 1021 ms (by decide) 223 (core (by decide)) (by decide) (by decide) 7 (by decide +kernel) (by decide) (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=1027) (d:=13) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    have m0 := ctx.child 1033 ms (by decide) 11 (by decide +kernel) (by decide) (by decide)
    exact (by decide +kernel : 11∉allowedSmall) (small 11 m0 (by decide))
  · exfalso
    exact ctx.five 1039 ms (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=1045) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    have m0 := ctx.child 1051 ms (by decide) 263 (by decide +kernel) (by decide) (by decide)
    exact ctx.red 263 m0 (by decide) (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=1057) (d:=7) (by decide) (by decide) (by decide) ps).elim
  · exfalso
    exact ctx.distinct 1063 ms (by decide) 223 (core (by decide)) (by decide) (by decide) 7 (by decide +kernel) (by decide) (by decide) (by decide)
  · exfalso
    exact ctx.five 1069 ms (by decide) (by decide)
  · exact (Certified.impossible_prime (p:=1075) (d:=5) (by decide) (by decide) (by decide) ps).elim
  · exact (Certified.impossible_prime (p:=1081) (d:=23) (by decide) (by decide) (by decide) ps).elim
theorem first_possible_extra {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q)
    (ha : padicValNat 2 n%8=4) (three : n.factorization 3=1) (no13 : 13∉n.primeFactors) :
    ∀p∈n.primeFactors,p∉allowedSmall → p=487 ∨ 1087 ≤ p := by
  have ctx := raw_rules h spec card m17 v q9 uq
  have small := small_prime_cutoff h spec card m17 v q9 uq ha three no13
  have core := (no13_primes h spec card m17 v q9 uq ha three no13).1
  exact fun _ mp off => classify ctx small core mp (Nat.prime_of_mem_primeFactors mp) off
end OMA.Fixed1729
end

section
namespace OMA.Fixed1729.Multi
open OMA.Fixed1729.Certified
open Finset
def Blocked (p : ℕ) : Prop :=
  (p<1087 ∧ p∉allowedSmall) ∨ (7∣p+1 ∧ p≠223) ∨ (31∣p+1 ∧ p≠61) ∨ (271∣p+1 ∧ p≠541)
deriving instance Decidable for Blocked
private theorem find_spec {rows : List Row} {p} {r : Row} (h : findRow rows p=some r) :
    r∈rows ∧ r.prime=p := by
  induction rows with
  | nil => simp [findRow] at h
  | cons a as ih =>
    by_cases same : a.prime=p
    · simp only [findRow,same,if_true,Option.some.injEq] at h
      subst r; exact ⟨List.mem_cons_self,same⟩
    · simp only [findRow,same,if_false] at h
      obtain ⟨m,e⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ m,e⟩
def okReason (rows : List Row) (absent : ℕ) (r : Row) (k : ℕ) (reason : Reason) : Bool :=
  let p := childValue r.prime k
  match reason with
  | .weight => decide (weightOK r.prime (rowWeight r) (numden rows p))
  | .factor d => decide (1<d ∧ d<p ∧ d∣p)
  | .absent => decide (p=13 ∨ p=487 ∨ p=absent ∨ Blocked p)
  | .five => decide (5∣p+1)
  | .child13 => decide (13∣p+1)
  | .smaller d => decide (d.Prime ∧ d∉({2,3,5,17,29}:Finset ℕ) ∧ d<r.prime ∧ d∣p+1)
  | .red d => decide (d.Prime ∧ ordinary d ∧ d≠5 ∧ d%3=2 ∧ d∣p+1)
  | .square d => decide (d.Prime ∧ ordinary d ∧ d*d∣p+1)
def scanRow (rows : List Row) (absent : ℕ) (r : Row) : ℕ → List Reason → Bool
  | _,[] => true
  | k,reason::rest => okReason rows absent r k reason && scanRow rows absent r (k+1) rest
def rowOK (rows : List Row) (absent : ℕ) (r : Row) : Bool :=
  let c := r.prime
  let t := childValue c r.entries.length
  decide (7≤c ∧ c%2=1 ∧ c%3=1 ∧ 0<r.denominator ∧
      (c+1)*r.denominator ≤ c*r.numerator ∧ r.numerator*(c-1) ≤ (c+1)*r.denominator ∧
      2≤t ∧ weightOK c (rowWeight r) (t+1,t-1)) && scanRow rows absent r 0 r.entries
private theorem scan_spec {rows : List Row} {absent : ℕ} {r : Row} {l : List Reason} {k}
    (good : scanRow rows absent r k l=true) (j : ℕ) (small : j<l.length) :
    ∃x,okReason rows absent r (k+j) x=true := by
  induction l generalizing k j with
  | nil => simp at small
  | cons x rest ih =>
    obtain ⟨here,tail⟩ := Bool.and_eq_true_iff.mp good
    cases j with
    | zero => exact ⟨x,by simpa using here⟩
    | succ j =>
      obtain ⟨y,hy⟩ := ih tail j (by simpa using small)
      exact ⟨y,by simpa only [Nat.add_assoc,Nat.add_comm 1 j] using hy⟩
private theorem translate {c : ℕ} {u v : ℕ×ℕ} (hc : 0<c) (pv : 0<u.2)
    (h : weightOK c u v) :
    (1+1/(c:ℚ))*((v.1:ℚ)/v.2) ≤ (u.1:ℚ)/u.2 := by
  have cp : (0:ℚ)<c := by exact_mod_cast hc
  have vp : (0:ℚ)<v.2 := by exact_mod_cast h.1
  have up : (0:ℚ)<u.2 := by exact_mod_cast pv
  have arith : ((c:ℚ)+1)*v.1*u.2 ≤ c*v.2*u.1 := by exact_mod_cast h.2
  have eq : 1+1/(c:ℚ)=(c+1)/c := by field_simp
  rw [eq,div_mul_div_comm,div_le_div_iff₀ (mul_pos cp vp) up]
  linarith
theorem bounds {rows : List Row} {missing p : ℕ} (checked : ∀r∈rows,rowOK rows missing r=true)
    (pp : p.Prime) : 1+1/(p:ℚ) ≤ potential rows p ∧ potential rows p ≤ Weights.beta p := by
  cases h : findRow rows p with
  | none =>
    have e : potential rows p=Weights.beta p := by
      simp only [potential,numden,h,Weights.beta,Nat.cast_add,Nat.cast_one]
      rw [Nat.cast_sub pp.one_le,Nat.cast_one]
    rw [e]
    exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B pp.two_le,le_rfl⟩
  | some r =>
    obtain ⟨mem,key⟩ := find_spec h
    have ok := of_decide_eq_true (Bool.and_eq_true_iff.mp (checked r mem)).1
    rw [key] at ok
    have den : (0:ℚ)<r.denominator := by exact_mod_cast ok.2.2.2.1
    have pc : (0:ℚ)<p := by exact_mod_cast pp.pos
    have big : (1:ℚ)<p := by exact_mod_cast pp.one_lt
    have le₁ : ((p:ℚ)+1)*r.denominator ≤ p*r.numerator := by exact_mod_cast ok.2.2.2.2.1
    have le₂ : (r.numerator:ℚ)*(p-1:ℚ) ≤ (p+1:ℚ)*r.denominator := by
      have E : (r.numerator:ℚ)*((p-1:ℕ):ℚ)≤((p+1:ℕ):ℚ)*r.denominator := by
        exact_mod_cast ok.2.2.2.2.2.1
      simpa only [Nat.cast_sub pp.one_le,Nat.cast_add,Nat.cast_one] using E
    have eq : 1+1/(p:ℚ)=(p+1)/p := by field_simp
    simp only [potential,numden,h,Weights.beta,eq]
    constructor
    · rw [div_le_div_iff₀ pc den]; linarith
    · rw [div_le_div_iff₀ den (by linarith)]; linarith
private theorem beta_decreasing {p t : ℕ} (lo : 2≤t) (le : t≤p) :
    Weights.beta p ≤ ((t+1:ℕ):ℚ)/((t-1:ℕ):ℚ) := by
  have tl : (2:ℚ)≤t := by exact_mod_cast lo
  have lp : (t:ℚ)≤p := by exact_mod_cast le
  simp only [Weights.beta,Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : 1≤t)]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16000 in
theorem step {F : Finset ℕ} {rows : List Row} {missing p c : ℕ}
    (checked : ∀r∈rows,rowOK rows missing r=true)
    (ctx : Rules F) (m : p∈F) (op : ordinary p) (pp : p.Prime) (p2 : p≠2) (p3 : p%3=1)
    (unblocked : ∀q∈F,ordinary q → ¬Blocked q) (n13 : 13∉F) (no487 : 487∉F) (no : missing∉F) (d : c∣p+1)
    (smallest : ∀u : ℕ,u.Prime → u∉({2,3,5,17,29}:Finset ℕ) → u∣p+1 → c≤u)
    (diff : potential rows c≠Weights.beta c) :
    (1+1/(c:ℚ))*potential rows p ≤ potential rows c := by
  cases h : findRow rows c with
  | none =>
    exfalso
    apply diff
    have low : 1≤c := by
      by_contra! bad
      have z : c=0 := by omega
      simp [z] at d
    simp [potential,numden,h,Weights.beta,Nat.cast_sub low]
  | some r =>
    obtain ⟨mem,key⟩ := find_spec h
    subst c
    have ok := of_decide_eq_true (Bool.and_eq_true_iff.mp (checked r mem)).1
    have denom := ok.2.2.2.1
    have exactR : potential rows r.prime=(r.numerator:ℚ)/r.denominator := by
      simp [potential,numden,h]
    rw [exactR]
    obtain ⟨j,hj⟩ := d
    have odd := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
    have j2 := congrArg (fun x : ℕ => x%2) hj
    have j3 := congrArg (fun x : ℕ => x%3) hj
    rw [Nat.mul_mod,ok.2.1] at j2
    rw [Nat.mul_mod,ok.2.2.1] at j3
    simp only [one_mul,Nat.mod_mod] at j2 j3
    let k := j/6
    have form : j=6*k+2 := by dsimp [k]; omega
    have eq : p=childValue r.prime k := by rw [form] at hj; unfold childValue;omega
    by_cases short : k<r.entries.length
    · have scan : scanRow rows missing r 0 r.entries=true := (Bool.and_eq_true_iff.mp (checked r mem)).2
      obtain ⟨x,hx⟩ := scan_spec (rows:=rows) (absent:=missing) (r:=r) scan k short
      simp only [zero_add] at hx
      cases x with
      | weight =>
        have chk := of_decide_eq_true hx
        rw [←eq] at chk
        exact translate (by omega) denom chk
      | factor a =>
        obtain ⟨a1,ap,dv⟩ := of_decide_eq_true hx
        rw [←eq] at ap dv
        rcases (Nat.dvd_prime pp).mp dv with one|same <;> omega
      | absent =>
        rcases of_decide_eq_true hx with aa|ac|ab|ab
        · exact (n13 (aa ▸ eq ▸ m)).elim
        · exact (no487 (ac ▸ eq ▸ m)).elim
        · exact (no (ab ▸ eq ▸ m)).elim
        · exact (unblocked p m op (eq ▸ ab)).elim
      | five =>
        have dv := of_decide_eq_true hx
        exact (ctx.five _ m op (eq ▸ dv)).elim
      | child13 =>
        have dv := of_decide_eq_true hx
        exact (n13 (ctx.child p m op 13 (by decide) (by decide) (eq ▸ dv))).elim
      | smaller a =>
        obtain ⟨pr,off,lt,dv⟩ := of_decide_eq_true hx
        have le := smallest _ pr off (eq ▸ dv)
        omega
      | red a =>
        obtain ⟨pr,ord,n5,mod,dv⟩ := of_decide_eq_true hx
        have ma := ctx.child _ m op a pr (by simp [ordinary] at ord;tauto) (eq ▸ dv)
        exact (ctx.red _ ma ord n5 mod).elim
      | square a =>
        obtain ⟨pr,ord,dv⟩ := of_decide_eq_true hx
        exact (ctx.square _ m op a pr ord (eq ▸ dv)).elim
    · let t := childValue r.prime r.entries.length
      have le : t≤p := by
        rw [eq]; dsimp [t,childValue]
        exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (by omega)) 1
      have tl : 2≤t := ok.2.2.2.2.2.2.1
      have cap : potential rows p≤((t+1:ℕ):ℚ)/((t-1:ℕ):ℚ) :=
        (bounds checked pp).2.trans (beta_decreasing tl le)
      have last := translate (u:=rowWeight r) (v:=(t+1,t-1)) (by omega : 0<r.prime) denom ok.2.2.2.2.2.2.2
      exact (mul_le_mul_of_nonneg_left cap (by positivity)).trans last
end OMA.Fixed1729.Multi
end

section
namespace OMA.Fixed1729.Multi
open OMA.Fixed1729.Certified
open Finset Weights
private theorem box (s : Finset (ℕ×ℕ×ℕ)) (a b c : ℕ)
    (lo : ∀z∈s,a≤z.1 ∧ b≤z.2.1 ∧ c≤z.2.2) :
    ∑z∈s,cubeWeight z ≤ 2*(((1/2:ℚ)^a/(1-1/2))*
      (((1/17:ℚ)^b/(1-1/17))*((1/29:ℚ)^c/(1-1/29)))) := by
  let X := s.image Prod.fst
  let Y := s.image fun z => z.2.1
  let Z := s.image fun z => z.2.2
  have hx := sum_powers X a (x:=(1/2:ℚ)) (by norm_num) (by norm_num) (by
    intro u hu; obtain ⟨z,hz,rfl⟩ := mem_image.mp hu; exact (lo z hz).1)
  have hy := sum_powers Y b (x:=(1/17:ℚ)) (by norm_num) (by norm_num) (by
    intro u hu; obtain ⟨z,hz,rfl⟩ := mem_image.mp hu; exact (lo z hz).2.1)
  have hz := sum_powers Z c (x:=(1/29:ℚ)) (by norm_num) (by norm_num) (by
    intro u hu; obtain ⟨z,hm,rfl⟩ := mem_image.mp hu; exact (lo z hm).2.2)
  have inc : s⊆X ×ˢ (Y ×ˢ Z) := fun z m => Finset.mem_product.mpr ⟨mem_image_of_mem _ m,
    Finset.mem_product.mpr ⟨mem_image_of_mem _ m,mem_image_of_mem _ m⟩⟩
  have bound := sum_le_sum_of_subset_of_nonneg (f:=cubeWeight) inc (by intros; dsimp [cubeWeight]; positivity)
  have eql : ∑z∈X ×ˢ (Y ×ˢ Z),cubeWeight z =
      2*((∑i∈X,(1/2:ℚ)^i)*((∑j∈Y,(1/17:ℚ)^j)*(∑k∈Z,(1/29:ℚ)^k))) := by
    simp only [cubeWeight,sum_product,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (s:=X) (t:=Y)]
    simp_rw [Finset.sum_comm (s:=X) (t:=Z)]
    rw [Finset.sum_comm (s:=Y) (t:=Z)]
  rw [eql] at bound
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul hx _ (by positivity) (by positivity)
  exact mul_le_mul hy hz (by positivity) (by positivity)
private theorem deficit_eq {p : ℕ} {z : ℕ×ℕ×ℕ} (eq : p+1=rootValue z) : deficit p=cubeWeight z := by
  have e : (p:ℚ)+1=(2:ℚ)^z.1*17^z.2.1*29^z.2.2 := by exact_mod_cast eq
  rw [deficit,e,cubeWeight]
  simp [div_eq_mul_inv,mul_assoc,mul_comm]
theorem roots_present {rows : List Row} {missing : ℕ} (checked : ∀r∈rows,Multi.rowOK rows missing r=true)
    (s small : Finset ℕ) (grid : Finset (ℕ×ℕ×ℕ)) (total : ℚ)
    (pr : ∀p∈s,p.Prime) (ps : ∀p∈small,p.Prime) (off3 : 3∉s) (absent : missing∉s)
    (shape : ∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=rootValue z ∧ 1≤z.1)
    (indices : ∀z∈grid,1≤z.1)
    (catalog : ∀z∈grid,rootValue z-1∈s → (rootValue z-1).Prime → rootValue z-1=3 ∨ rootValue z-1=missing ∨ rootValue z-1∈small)
    (gs : ∑z∈grid,cubeWeight z=total) (pos : 493/224-total<1) :
    ∏p∈s,potential rows p ≤ (∏p∈small,potential rows p)/(1-(493/224-total)) := by
  classical
  let S := s.filter (fun p => p∈small)
  let A := s.filter (fun p => p∉small)
  have ex (p : ℕ) : ∃z : ℕ×ℕ×ℕ,p∈A → p+1=rootValue z ∧ 1≤z.1 := by
    by_cases h : p∈A
    · obtain ⟨z,e⟩ := shape p (mem_filter.mp h).1;exact ⟨z,fun _ => e⟩
    · exact ⟨(1,0,0),fun k => (h k).elim⟩
  choose f hf using ex
  let G := A.image f
  have inj : Set.InjOn f (A : Set ℕ) := by
    intro p mp q mq eq
    have ep := (hf p mp).1
    rw [eq,←(hf _ mq).1] at ep
    omega
  have dis : Disjoint G grid := by
    apply disjoint_left.mpr; intro z mg mz
    obtain ⟨p,mp,rfl⟩ := mem_image.mp mg
    obtain ⟨ms,out⟩ := mem_filter.mp mp
    have eq : rootValue (f p)-1=p := by rw [←(hf p mp).1];omega
    have cases := catalog (f p) mz (by rw [eq]; exact ms) (by rw [eq]; exact pr p ms)
    rw [eq] at cases
    rcases cases with e|e|e
    · exact off3 (e ▸ ms)
    · exact absent (e ▸ ms)
    · exact out e
  have full := box (G∪grid) 1 0 0 (by
    intro z mz
    refine ⟨?_,Nat.zero_le _,Nat.zero_le _⟩
    rcases mem_union.mp mz with mg|mg
    · obtain ⟨p,mp,rfl⟩ := mem_image.mp mg;exact (hf p mp).2
    · exact indices _ mg)
  rw [sum_union dis,gs] at full
  norm_num at full
  have conv : ∑p∈A,deficit p=∑z∈G,cubeWeight z := by
    rw [show G=A.image f by rfl,sum_image inj]
    exact sum_congr rfl (fun p mp => deficit_eq (hf _ mp).1)
  have big := product_bound A (fun p m => (pr p (mem_filter.mp m).1).two_le) pos
    (by rw [conv];linarith)
  have large : (∏p∈A,potential rows p) ≤ 1/(1-(493/224-total)) := by
    apply le_trans _ big
    apply Finset.prod_le_prod
    · intro p mp
      have lb := (Multi.bounds checked (pr p (mem_filter.mp mp).1)).1
      exact (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans lb
    · intro p mp;exact (Multi.bounds checked (pr p (mem_filter.mp mp).1)).2
  have little : (∏p∈S,potential rows p) ≤ ∏p∈small,potential rows p := by
    have sub : S⊆small := fun p mp => (mem_filter.mp mp).2
    have ee := Finset.prod_sdiff (f:=potential rows) sub
    have ones : 1 ≤ ∏p∈small\S,potential rows p := by
      apply Finset.one_le_prod
      intro p hp
      exact (le_add_of_nonneg_right (by positivity) : (1:ℚ)≤1+1/(p:ℚ)).trans (Multi.bounds checked (ps p (mem_sdiff.mp hp).1)).1
    have non : 0≤∏p∈S,potential rows p := Finset.prod_nonneg (fun p mp =>
      (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (Multi.bounds checked (ps p (sub mp))).1)
    rw [←ee]
    simpa using mul_le_mul_of_nonneg_right ones non
  rw [←prod_filter_mul_prod_filter_not s (fun p => p∈small)]
  change (∏p∈S,potential rows p)*(∏p∈A,potential rows p)≤_
  have an : 0≤∏p∈A,potential rows p := prod_nonneg (fun p m =>
    (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (Multi.bounds checked (pr p (mem_filter.mp m).1)).1)
  have sn : 0≤∏p∈small,potential rows p := prod_nonneg (fun p m =>
    (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (Multi.bounds checked (ps p m)).1)
  simpa only [div_eq_mul_inv,one_mul] using mul_le_mul little large an sn
end OMA.Fixed1729.Multi
end

section
namespace OMA.Fixed1729.Multi
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_dvd_of_isUnitaryPerfect kernel_balance one_add_pow_dvd_of_odd_mul master_gen one_add_le_B prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq le_fact_of_sq two_src)
private theorem leaf_form {r : ℕ} (pp : r.Prime) (r2 : r≠2)
    (allowed : ∀c : ℕ,c.Prime → c∣r+1 → c∈({2,17,29}:Finset ℕ)) :
    ∃z : ℕ×ℕ×ℕ,r+1=Weights.rootValue z ∧ 1≤z.1 := by
  let M := r+1
  have nz : M≠0 := Nat.succ_ne_zero _
  have sub : M.primeFactors⊆({2,17,29}:Finset ℕ) := fun c mc =>
    allowed c (Nat.prime_of_mem_primeFactors mc) (Nat.dvd_of_mem_primeFactors mc)
  have d : 2∣M := by obtain ⟨k,hk⟩ := pp.odd_of_ne_two r2; exact ⟨k+1,by dsimp [M];omega⟩
  have p2 : 2∈M.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d,nz⟩
  have val : 1≤M.factorization 2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos p2
  have ext : (∏c∈M.primeFactors,c^M.factorization c) =
      ∏c∈({2,17,29}:Finset ℕ),c^M.factorization c := prod_subset sub (by
    intro c _ off
    have notsupport : c∉M.factorization.support := by rwa [Nat.support_factorization]
    rw [Finsupp.notMem_support_iff.mp notsupport,pow_zero])
  refine ⟨(M.factorization 2,M.factorization 17,M.factorization 29),?_,val⟩
  change M=2^M.factorization 2*17^M.factorization 17*29^M.factorization 29
  rw [prod_primeFactors_pow_self nz] at ext
  simpa [mul_assoc] using ext
private theorem kernel_factors {b e c : ℕ} (pp : c.Prime) (dvd : c∣15*17^b*29^e) :
    c∈({3,5,17,29}:Finset ℕ) := by
  rcases pp.dvd_mul.mp dvd with d|d
  · rcases pp.dvd_mul.mp d with v|v
    · rcases pp.dvd_mul.mp (show c∣3*5 from v) with t|t
      · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp t; simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_five).mp t; simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 17)).mp (pp.dvd_of_dvd_pow v); simp [this]
  · have := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 29)).mp (pp.dvd_of_dvd_pow d); simp [this]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem requires_when_no487 {rows : List Certified.Row} {missing bmin : ℕ} {limit : ℚ}
    (checked : ∀r∈rows,Multi.rowOK rows missing r=true)
    (mass : ∀{s : Finset ℕ},(∀p∈s,p.Prime) → 3∉s → missing∉s →
      (∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=Weights.rootValue z ∧ 1≤z.1) →
      ∏p∈s,Certified.potential rows p ≤ limit)
    (numeric : (1+1/(2:ℚ)^28)*(8/5*(1+1/(17:ℚ)^bmin)*(1+1/(29:ℚ)^4))*limit < 2)
    {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q)
    (ha : padicValNat 2 n%8=4) (three : n.factorization 3=1) (no13 : 13∉n.primeFactors)
    (no487 : 487∉n.primeFactors) (floor17 : bmin≤n.factorization 17) : missing∈n.primeFactors := by
  classical
  by_contra no
  have rule := raw_rules h spec card m17 v q9 uq
  have core := (no13_primes h spec card m17 v q9 uq ha three no13).1
  have smallest := first_possible_extra h spec card m17 v q9 uq ha three no13
  have unblocked : ∀p∈n.primeFactors,ordinary p → ¬Blocked p := by
    intro p mp ord bad
    rcases bad with ex|⟨dv,ne⟩|⟨dv,ne⟩|⟨dv,ne⟩
    · rcases smallest p mp ex.2 with eq|lb
      · exact no487 (eq ▸ mp)
      · omega
    · exact rule.distinct p mp ord 223 (core (by decide)) (by decide) ne 7 (by decide) (by decide) dv (by decide)
    · exact rule.distinct p mp ord 61 (core (by decide)) (by decide) ne 31 (by decide) (by decide) dv (by decide)
    · exact rule.distinct p mp ord 541 (core (by decide)) (by decide) ne 271 (by decide) (by decide) dv (by decide)
  have dyadic := dyadic_floor h spec card m17 v q9 uq ha three
  have eindex := exponent29 h spec card m17 v q9 uq
  obtain ⟨pair,rfl,p29,p5,five,_,_⟩ := support h spec card m17 v q9 uq
  let N : Finset ℕ := {3,5,17,29}
  let P := (n.primeFactors.erase 2).filter (fun r => r∉N)
  let a := n.factorization 2
  let b := n.factorization 17
  let e := n.factorization 29
  have b2 : 2≤b := ((by decide : Nat.Prime 17).pow_dvd_iff_le_factorization h.2.ne').mp ((spec _).mp m17).2.2
  have e2 : 2≤e := ((by decide : Nat.Prime 29).pow_dvd_iff_le_factorization h.2.ne').mp
    ((spec 29).mp (by simp [pair])).2.2
  have e4 : 4≤e := by
    change 1024∣e at eindex
    obtain ⟨k,ek⟩ := eindex;omega
  have a28 : 28≤a := dyadic
  have p17 : 17∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans ((spec 17).mp m17).2.2,h.2.ne'⟩
  have p3 : 3∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,three]; decide
  have pres : N⊆n.primeFactors := by
    intro p m
    simp only [N,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl <;> assumption
  have pProps (r:ℕ) (m:r∈P) : r∈n.primeFactors ∧ r≠2 ∧ r∉N :=
    ⟨mem_of_mem_erase (mem_filter.mp m).1,ne_of_mem_erase (mem_filter.mp m).1,(mem_filter.mp m).2⟩
  have prime (r:ℕ) (m:r∈P) : r.Prime ∧ r≠2 :=
    ⟨Nat.prime_of_mem_primeFactors (pProps r m).1,(pProps r m).2.1⟩
  have indexOne (r : ℕ) (mr : r∈n.primeFactors) (r2 : r≠2) (off : r∉N) : n.factorization r=1 :=
    simple h spec pair mr r2 (by rintro rfl;exact off (by decide)) (by rintro rfl;exact off (by decide))
  have specN : (n.primeFactors.erase 2).filter (fun r => r∈N)=N := by
    ext r
    simp only [mem_filter,mem_erase]
    exact ⟨And.right,fun m => ⟨⟨by rintro rfl; exact (by decide : (2:ℕ)∉N) m,pres m⟩,m⟩⟩
  have eq := kernel_balance (N:=N) h (two_dvd_of_isUnitaryPerfect h) indexOne
  rw [specN] at eq
  change (2^a+1)*(∏z∈N,(1+z^n.factorization z))*∏p∈P,(p+1) =
    2^(a+1)*(∏z∈N,z^n.factorization z)*∏p∈P,p at eq
  have mtop : ∏z∈N,(1+z^n.factorization z)=24*(1+17^b)*(1+29^e) := by
    simp [N,three,five,b,e];ring
  have mbot : ∏z∈N,z^n.factorization z=15*17^b*29^e := by
    simp [N,three,five,b,e];ring
  rw [mtop,mbot] at eq
  have residue (p : ℕ) (mp : p∈P) : p%3=1 := by
    obtain ⟨m,r2,off⟩ := pProps p mp
    have pp := Nat.prime_of_mem_primeFactors m
    have mod : p%3≠2 := fun bad => off ((uq p m bad (by rw [indexOne p m r2 off])) ▸
      (by decide : (5:ℕ)∈N))
    have nz : p%3≠0 := by
      intro div
      have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero div)
      exact off (e ▸ (by decide : (3:ℕ)∈N))
    omega
  obtain ⟨L,sub,root,lower⟩ := master_gen prime (N:=N) (K:=15*17^b*29^e)
    (fun _ => kernel_factors) (by positivity) eq (Certified.potential rows)
    (fun p m => Multi.bounds checked (prime p m).1) (by
      intro p mp c _ dv select diff
      obtain ⟨m,p2,off⟩ := pProps p mp
      have op : ordinary p := by
        intro ins
        simp only [mem_insert,mem_singleton] at ins
        rcases ins with rfl|rfl|rfl
        · exact p2 rfl
        · exact off (by decide)
        · exact off (by decide)
      apply Multi.step checked rule m op (prime p mp).1 p2 (residue p mp) unblocked no13 no487 no dv _ diff
      intro u primeU avoid hit
      have u2 : u≠2 := fun e => avoid (e ▸ (by decide : (2:ℕ)∈({2,3,5,17,29}:Finset ℕ)))
      have un : u∉N := by
        intro mN
        have inc : N ⊆ ({2,3,5,17,29}:Finset ℕ) := by decide
        exact avoid (inc mN)
      exact select u primeU u2 un hit)
  have fiveSrc : 5∣1+17^n.factorization 17 := (by decide : 5∣1+17^2).trans
    (one_add_pow_dvd_of_odd_mul (phase17 h spec m17 v))
  have free5 (r : ℕ) (mr : r∈P) : ¬5∣r+1 := by
    intro dv
    obtain ⟨m,r2,off⟩ := pProps r mr
    have ne : r≠17 := by rintro rfl;exact off (by decide)
    have sq := two_src h m p17 ne (by rw [indexOne r m r2 off,pow_one,add_comm];exact dv) fiveSrc
    have bound := le_fact_of_sq h.2.ne' (by decide : Nat.Prime 5) (by decide) sq
    omega
  have free3 (r : ℕ) (mr : r∈P) : ¬3∣r+1 := by
    intro dv
    obtain ⟨m,r2,off⟩ := pProps r mr
    have same := uq r m (by omega) (by rw [indexOne r m r2 off])
    exact off (same ▸ (by decide : (5:ℕ)∈N))
  have upper := mass (s:=L) (fun p m => (prime p (sub m)).1)
    (fun m => (pProps 3 (sub m)).2.2 (by decide)) (fun m => no (pProps missing (sub m)).1)
    (fun r mr => leaf_form (prime r (sub mr)).1 (prime r (sub mr)).2 (by
      intro c cp dv
      by_cases c2 : c=2
      · simp [c2]
      have mv := root r mr c cp c2 dv
      simp only [N,mem_insert,mem_singleton] at mv
      rcases mv with rfl|rfl|rfl|rfl
      · exact ((free3 r (sub mr)) dv).elim
      · exact ((free5 r (sub mr)) dv).elim
      · decide
      · decide))
  have ratio : ((24*(1+17^b)*(1+29^e) : ℕ) : ℚ)/(15*17^b*29^e : ℕ) =
      (8/5:ℚ)*(1+1/(17:ℚ)^b)*(1+1/(29:ℚ)^e) := by
    push_cast
    field_simp
    ring
  rw [ratio] at lower
  have aa : 1+1/(2:ℚ)^a ≤ 1+1/(2:ℚ)^28 := by gcongr;norm_num
  have atLeast : bmin≤b := floor17
  have bb : 1+1/(17:ℚ)^b ≤ 1+1/(17:ℚ)^bmin := by gcongr;norm_num
  have ee : 1+1/(29:ℚ)^e ≤ 1+1/(29:ℚ)^4 := by gcongr;norm_num
  have mass_non : 0 ≤ ∏p∈L,Certified.potential rows p := Finset.prod_nonneg (fun p mp =>
    (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (Multi.bounds checked (prime p (sub mp)).1).1)
  have cap : (1+1/(2:ℚ)^a)*(8/5*(1+1/(17:ℚ)^b)*(1+1/(29:ℚ)^e))*
      (∏r∈L,Certified.potential rows r) ≤
      (1+1/(2:ℚ)^28)*(8/5*(1+1/(17:ℚ)^bmin)*(1+1/(29:ℚ)^4))*limit := by gcongr
  linarith
end OMA.Fixed1729.Multi
end

section
namespace OMA.Fixed1729.Multi.No487P1951
open Finset OMA.Fixed1729.Certified
def r0 : Row := ⟨7,114866421,100000000,[.absent,.factor 5,.absent,.absent,.absent,.weight,.factor 5,.absent,.absent,.factor 17]⟩
def r1 : Row := ⟨31,52465199,50000000,[.weight]⟩
def r2 : Row := ⟨61,101651323,100000000,[.factor 11,.absent,.absent,.factor 23,.factor 5,.absent,.factor 7,.smaller 11,.five,.factor 5,.factor 19,.factor 11,.smaller 37,.factor 7,.factor 5,.factor 31,.factor 43,.child13,.five,.factor 5,.factor 7,.factor 37,.factor 11,.absent,.factor 5,.factor 73,.factor 23,.factor 7,.five,.factor 5,.factor 17,.smaller 47,.weight,.factor 11,.factor 5,.factor 67,.weight,.factor 13,.five,.factor 5,.factor 29,.factor 7,.weight,.five,.factor 5,.factor 47,.factor 31]⟩
def r3 : Row := ⟨67,101543283,100000000,[.factor 7,.factor 5,.absent,.factor 13,.child13,.weight,.factor 5,.factor 7,.factor 17,.factor 11]⟩
def r4 : Row := ⟨127,20159521,20000000,[.factor 11,.factor 5,.absent,.five,.child13,.factor 17,.factor 5,.factor 37,.factor 7,.factor 13,.absent,.factor 5,.smaller 37,.five,.factor 67,.factor 7,.factor 5,.factor 47,.factor 61,.weight,.weight,.factor 5,.factor 7,.factor 23,.smaller 73,.factor 97]⟩
def r5 : Row := ⟨223,50254059,50000000,[.factor 5,.weight,.absent]⟩
def r6 : Row := ⟨271,100581121,100000000,[.weight]⟩
def r7 : Row := ⟨463,20043873,20000000,[.factor 5,.factor 7,.absent,.factor 47,.child13,.factor 5,.factor 73,.factor 13,.factor 7,.factor 11,.factor 5,.factor 19,.smaller 37,.five,.factor 29,.factor 5,.factor 17,.factor 179,.five,.factor 43,.factor 5]⟩
def r8 : Row := ⟨541,100211337,100000000,[.factor 23,.weight]⟩
def r9 : Row := ⟨577,50131767,50000000,[.weight]⟩
def r10 : Row := ⟨1087,100095333,100000000,[.factor 41,.factor 5,.absent,.five,.factor 59,.factor 7,.factor 5,.factor 13,.factor 17]⟩
def r11 : Row := ⟨1153,100090067,100000000,[.factor 5,.factor 23,.absent,.five,.factor 31,.factor 5,.factor 7,.factor 97,.five]⟩
def r12 : Row := ⟨1783,100059421,100000000,[.factor 5,.factor 17,.factor 109,.factor 13,.factor 151,.factor 5]⟩
def r13 : Row := ⟨2143,100049999,100000000,[.factor 5,.factor 7,.factor 19,.five,.child13]⟩
def r14 : Row := ⟨2311,100084503,100000000,[.weight]⟩
def r15 : Row := ⟨3943,12503963,12500000,[.factor 5]⟩
def r16 : Row := ⟨4327,20005289,20000000,[.factor 17,.factor 5]⟩
def r17 : Row := ⟨4621,100041213,100000000,[.weight]⟩
def r18 : Row := ⟨8191,100021649,100000000,[.weight]⟩
def r19 : Row := ⟨9241,6251223,6250000,[.weight]⟩
def r20 : Row := ⟨9781,50006779,50000000,[.factor 31]⟩
def r21 : Row := ⟨11833,20002357,20000000,[.factor 5]⟩
def r22 : Row := ⟨13297,20002171,20000000,[.factor 7]⟩
def r23 : Row := ⟨14731,100010123,100000000,[.factor 17]⟩
def r24 : Row := ⟨15493,100009789,100000000,[.factor 5]⟩
def r25 : Row := ⟨16381,100009439,100000000,[.factor 181]⟩
def r26 : Row := ⟨18223,50004411,50000000,[.factor 5]⟩
def r27 : Row := ⟨18481,20001749,20000000,[.factor 23]⟩
def r28 : Row := ⟨20233,25002069,25000000,[.factor 5]⟩
def r29 : Row := ⟨21841,100007913,100000000,[.factor 11]⟩
def r30 : Row := ⟨25867,125009,125000,[.factor 11]⟩
def r31 : Row := ⟨29401,20001347,20000000,[.factor 127]⟩
def r32 : Row := ⟨29881,100006681,100000000,[.factor 13]⟩
def rows : List Row := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32]
private theorem check0 : Multi.rowOK rows 1951 r0=true := by decide +kernel
private theorem check1 : Multi.rowOK rows 1951 r1=true := by decide +kernel
private theorem check2 : Multi.rowOK rows 1951 r2=true := by decide +kernel
private theorem check3 : Multi.rowOK rows 1951 r3=true := by decide +kernel
private theorem check4 : Multi.rowOK rows 1951 r4=true := by decide +kernel
private theorem check5 : Multi.rowOK rows 1951 r5=true := by decide +kernel
private theorem check6 : Multi.rowOK rows 1951 r6=true := by decide +kernel
private theorem check7 : Multi.rowOK rows 1951 r7=true := by decide +kernel
private theorem check8 : Multi.rowOK rows 1951 r8=true := by decide +kernel
private theorem check9 : Multi.rowOK rows 1951 r9=true := by decide +kernel
private theorem check10 : Multi.rowOK rows 1951 r10=true := by decide +kernel
private theorem check11 : Multi.rowOK rows 1951 r11=true := by decide +kernel
private theorem check12 : Multi.rowOK rows 1951 r12=true := by decide +kernel
private theorem check13 : Multi.rowOK rows 1951 r13=true := by decide +kernel
private theorem check14 : Multi.rowOK rows 1951 r14=true := by decide +kernel
private theorem check15 : Multi.rowOK rows 1951 r15=true := by decide +kernel
private theorem check16 : Multi.rowOK rows 1951 r16=true := by decide +kernel
private theorem check17 : Multi.rowOK rows 1951 r17=true := by decide +kernel
private theorem check18 : Multi.rowOK rows 1951 r18=true := by decide +kernel
private theorem check19 : Multi.rowOK rows 1951 r19=true := by decide +kernel
private theorem check20 : Multi.rowOK rows 1951 r20=true := by decide +kernel
private theorem check21 : Multi.rowOK rows 1951 r21=true := by decide +kernel
private theorem check22 : Multi.rowOK rows 1951 r22=true := by decide +kernel
private theorem check23 : Multi.rowOK rows 1951 r23=true := by decide +kernel
private theorem check24 : Multi.rowOK rows 1951 r24=true := by decide +kernel
private theorem check25 : Multi.rowOK rows 1951 r25=true := by decide +kernel
private theorem check26 : Multi.rowOK rows 1951 r26=true := by decide +kernel
private theorem check27 : Multi.rowOK rows 1951 r27=true := by decide +kernel
private theorem check28 : Multi.rowOK rows 1951 r28=true := by decide +kernel
private theorem check29 : Multi.rowOK rows 1951 r29=true := by decide +kernel
private theorem check30 : Multi.rowOK rows 1951 r30=true := by decide +kernel
private theorem check31 : Multi.rowOK rows 1951 r31=true := by decide +kernel
private theorem check32 : Multi.rowOK rows 1951 r32=true := by decide +kernel
theorem checked : ∀r∈rows,Multi.rowOK rows 1951 r=true := by
  intro r m
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
end OMA.Fixed1729.Multi.No487P1951
end

section
namespace OMA.Fixed1729.Multi.BranchRootPrimes
open Finset
def known : Finset ℕ := insert 915007 Certified.RootPrimes.known
private theorem p915007 : Nat.Prime 915007 := by norm_num
theorem sound : ∀p∈known,p.Prime := by
  intro p m
  rcases mem_insert.mp m with rfl|m
  · exact p915007
  · exact Certified.RootPrimes.sound p m
end OMA.Fixed1729.Multi.BranchRootPrimes
end

section
namespace OMA.Fixed1729.Multi.No487P1951
open Finset OMA.Fixed1729.Certified
def small : Finset ℕ := {7,31,67,127,271,463,577,1087,2311,3943,8191,63103,78607,107647,131071,228751,390223,524287}
def grid : Finset (ℕ×ℕ×ℕ) := {(1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,2,0),(1,2,1),(1,2,2),(1,3,0),(1,3,1),(1,4,0),(2,0,0),(2,0,1),(2,0,2),(2,0,3),(2,1,0),(2,1,1),(2,1,2),(2,2,0),(2,2,1),(2,3,0),(2,4,0),(3,0,0),(3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),(3,1,2),(3,2,0),(3,2,1),(3,3,0),(4,0,0),(4,0,1),(4,0,2),(4,0,3),(4,1,0),(4,1,1),(4,1,2),(4,2,0),(4,2,1),(4,3,0),(5,0,0),(5,0,1),(5,0,2),(5,1,0),(5,1,1),(5,1,2),(5,2,0),(5,2,1),(5,3,0),(6,0,0),(6,0,1),(6,0,2),(6,1,0),(6,1,1),(6,2,0),(6,3,0),(7,0,0),(7,0,1),(7,0,2),(7,1,0),(7,1,1),(7,2,0),(8,0,0),(8,0,1),(8,0,2),(8,1,0),(8,1,1),(8,2,0),(9,0,0),(9,0,1),(9,0,2),(9,1,0),(9,1,1),(9,2,0),(10,0,0),(10,0,1),(10,1,0),(10,1,1),(10,2,0),(11,0,0),(11,0,1),(11,1,0),(12,0,0),(12,0,1),(12,1,0),(13,0,0),(13,0,1),(13,1,0),(14,0,0),(14,0,1),(14,1,0),(15,0,0),(16,0,0),(17,0,0),(18,0,0),(19,0,0)}
private theorem small_prime : ∀p∈small,p.Prime := fun p m => BranchRootPrimes.sound p ((by decide +kernel : small⊆BranchRootPrimes.known) m)
private theorem classify : ∀z∈grid,(Weights.rootValue z-1).Prime → Weights.rootValue z-1=3 ∨ Weights.rootValue z-1=1951 ∨ Weights.rootValue z-1∈small := by
  intro z mz pp
  simp only [grid,mem_insert,mem_singleton] at mz
  rcases mz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Nat.not_prime_one pp).elim
  · exact (impossible_prime (p:=57) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1681) (d:=41) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=48777) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=33) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=985) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=28593) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=16761) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=486097) (d:=241) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=9825) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=284953) (d:=79) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=167041) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=115) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=3363) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=97555) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=1971) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=57187) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1155) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=33523) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=19651) (d:=43) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=334083) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=231) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=6727) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=195111) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=135) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=114375) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=67047) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=39303) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=15) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=13455) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · decide +kernel
  · exact (impossible_prime (p:=7887) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=4623) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=134095) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · decide +kernel
  · exact (impossible_prime (p:=927) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=26911) (d:=17) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=543) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=15775) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=457503) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=9247) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=268191) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=157215) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=63) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1855) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=53823) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=31551) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=18495) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=314431) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=3711) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=2175) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=36991) (d:=71) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=255) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=7423) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=215295) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4351) (d:=19) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=126207) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=73983) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=511) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=14847) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=430591) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=8703) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=252415) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=147967) (d:=79) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=1023) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=29695) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=17407) (d:=13) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=504831) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=295935) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=2047) (d:=23) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=59391) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=34815) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=4095) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=118783) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=69631) (d:=179) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=237567) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=139263) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=16383) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=475135) (d:=5) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=278527) (d:=223) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=32767) (d:=7) (by decide) (by decide) (by decide) pp).elim
  · exact (impossible_prime (p:=65535) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
  · exact (impossible_prime (p:=262143) (d:=3) (by decide) (by decide) (by decide) pp).elim
  · decide +kernel
private theorem small_le : ∏p∈small,potential rows p ≤ 124987471513/100000000000 := product_le (by decide) (by decide +kernel) (by decide +kernel)
private theorem gridWeight : ∑z∈grid,Weights.cubeWeight z=1175201387596219/533985668366336 := by decide +kernel
def limit : ℚ := 6249887/5000000
theorem root_bound {s : Finset ℕ} (pr : ∀p∈s,p.Prime) (off3 : 3∉s) (off : 1951∉s)
    (shape : ∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=Weights.rootValue z ∧ 1≤z.1) :
    ∏p∈s,potential rows p ≤ limit := by
  have H := roots_present checked s small grid _ pr small_prime off3 off shape (by decide +kernel)
    (fun z mz _ => classify z mz) gridWeight (by norm_num)
  apply H.trans
  unfold limit
  have hh := small_le
  norm_num at hh ⊢
  linarith
theorem numeric : (1+1/(2:ℚ)^28)*(8/5*(1+1/(17:ℚ)^14)*(1+1/(29:ℚ)^4))*limit < 2 := by norm_num [limit]
end OMA.Fixed1729.Multi.No487P1951
end

section
namespace OMA.Fixed1729.Branch
open Finset
theorem supplier61_split {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q)
    (ha : padicValNat 2 n%8=4) (three : n.factorization 3=1) (no13 : 13∉n.primeFactors) :
    (487∈n.primeFactors ↔ 1951∉n.primeFactors) ∧
    (1951∈n.primeFactors ↔ 487∉n.primeFactors) := by
  classical
  have rule := raw_rules h spec card m17 v q9 uq
  have clash (x : 487∈n.primeFactors) (y : 1951∈n.primeFactors) : False :=
    rule.distinct 487 x (by decide) 1951 y (by decide) (by decide) 61 (by decide) (by decide)
      (by decide) (by decide)
  have fromAbsent (x : 487∉n.primeFactors) : 1951∈n.primeFactors := by
    have floor := (large_exponent_when_no13 h spec card m17 v q9 uq ha three no13).1
    exact Multi.requires_when_no487 (bmin:=14) Multi.No487P1951.checked Multi.No487P1951.root_bound
      Multi.No487P1951.numeric h spec card m17 v q9 uq ha three no13 x floor
  exact ⟨⟨clash,fun hy => by by_contra hx;exact hy (fromAbsent hx)⟩,
    fun y x => clash x y,fromAbsent⟩
end OMA.Fixed1729.Branch
end

open Finset OMA.Fixed1729 OMA.Fixed1729.Branch in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro n
  dsimp only
  intro h spec three ha v _ _ uq _ _ _ _ without13
  have no13 : 13∉n.primeFactors := fun m => without13 (Nat.dvd_of_mem_primeFactors m)
  have ten := (no13_primes (S:=({17,29}:Finset ℕ)) (q:=5) h spec (by decide) (by decide) v
    (by decide) uq ha three no13).1
  have split := supplier61_split (S:=({17,29}:Finset ℕ)) (q:=5) h spec (by decide) (by decide) v
    (by decide) uq ha three no13
  have m487 : 487∈n.primeFactors ↔ 487∣n := by
    rw [Nat.mem_primeFactors];simp [(by norm_num : Nat.Prime 487),h.2.ne']
  have m1951 : 1951∈n.primeFactors ↔ 1951∣n := by
    rw [Nat.mem_primeFactors];simp [(by norm_num : Nat.Prime 1951),h.2.ne']
  have exc : 487∣n ↔ ¬1951∣n := by simpa only [m487,m1951] using split.1
  refine ⟨ten,exc,?_⟩
  have locked {r : ℕ} (mr : r∈n.primeFactors) (oo : r≠2 ∧ r≠17 ∧ r≠29) (dv : 61∣r+1) :
      ∀p∈n.primeFactors,61∣1+p^n.factorization p → p=r := by
    have one := simple h spec rfl mr oo.1 oo.2.1 oo.2.2
    have paid : 61∣1+r^n.factorization r := by simpa only [one,pow_one,add_comm 1] using dv
    have single := simple h spec rfl (ten (by decide : 61∈no13Primes))
      (by decide) (by decide) (by decide)
    intro p mp div
    by_contra ne
    have ge := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.le_fact_of_sq h.2.ne'
      (by decide : Nat.Prime 61) (by decide)
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.two_src h mp mr ne div paid)
    omega
  intro p mp div
  by_cases x : 487∈n.primeFactors
  · exact Or.inl (locked x (by decide) (by decide) p mp div)
  · exact Or.inr (locked (split.2.2 x) (by decide) (by decide) p mp div)
