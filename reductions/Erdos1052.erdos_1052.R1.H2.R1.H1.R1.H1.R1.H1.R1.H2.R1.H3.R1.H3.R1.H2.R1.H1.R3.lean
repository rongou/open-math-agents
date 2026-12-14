import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-! A squared power-of-two congruence for the product of shifted Fermat factors separates the two-prime and many-prime residual equations. The residual valuation bound forces a prime above t+4 outside the Fermat seed. The proof uses the earlier prime-forest balance identities. Credit: @smrivero. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R3


open Finset

theorem linear_term (T : Finset ℕ) (D : ℕ) (k : ℕ → ℕ) :
    ∃ z : ℕ, (∏ i ∈ T, (1 + D*k i)) = 1 + D*(∑ i ∈ T, k i) + D^2*z := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a T ha ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z + k a*(∑ i ∈ T, k i) + D*k a*z,?_⟩
    rw [prod_insert ha,sum_insert ha,hz]
    ring

theorem fermat_half_product_lift (D : ℕ) (T : Finset ℕ) (k : ℕ → ℕ) :
    Nat.ModEq (2*D^2) (2 * ∏ i ∈ T, (1+D*k i)) (1 + ∏ i ∈ T, (1+2*D*k i)) := by
  obtain ⟨u,hu⟩ := linear_term T D k
  obtain ⟨v,hv⟩ := linear_term T (2*D) k
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨2*(v:ℤ)-u,?_⟩
  rw [hu,hv]
  push_cast
  ring

theorem exponent_room {t : ℕ} (ht : 4 ≤ t) : 2*t+4 ≤ 2^t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 4+(n+1) = (4+n)+1 by omega,pow_succ]
    omega

theorem seed_product_congruence {t : ℕ} (ht : 4 ≤ t) (T : Finset ℕ)
    (members : ∀ p ∈ T, 0 < p ∧ 2^(t+2) ∣ p-1)
    (factor : (∏ p ∈ T, p) = 2^(2^t)+1) :
    Nat.ModEq ((2^(t+1))^2) (∏ p ∈ T, ((p+1)/2)) 1 := by
  let D := 2^(t+1)
  let k (p : ℕ) := (p-1)/(2*D)
  have scale : 2^(t+2) = 2*D := by dsimp [D]; rw [pow_succ]; omega
  have form (p : ℕ) (hp : p ∈ T) : p = 1+2*D*k p := by
    obtain ⟨pos,dv⟩ := members p hp
    rw [scale] at dv
    have h : (2*D)*k p = p-1 := Nat.mul_div_cancel' dv
    omega
  have halves (p : ℕ) (hp : p ∈ T) : (p+1)/2 = 1+D*k p := by
    have h := form p hp
    rw [Nat.mul_assoc] at h
    omega
  have full : (∏ p ∈ T, (1+2*D*k p)) = 2^(2^t)+1 :=
    (prod_congr rfl (fun p hp => (form p hp).symm)).trans factor
  have seedPow : 2*D^2 = 2^(2*t+3) := by
    dsimp [D]; rw [←pow_mul,show 2*t+3=(t+1)*2+1 by omega,pow_succ]; omega
  have div : 2*D^2 ∣ 2^(2^t) := by rw [seedPow]; exact pow_dvd_pow 2 (by have := exponent_room ht; omega)
  have finish : Nat.ModEq (2*D^2) 2 (1+(2^(2^t)+1)) := by
    rw [show (1:ℕ)+(2^(2^t)+1) = 2+2^(2^t) by ring]
    exact Nat.left_modEq_add_iff.mpr div
  have calcMod := fermat_half_product_lift D T k
  rw [full] at calcMod
  have h : Nat.ModEq (D^2) (∏ p ∈ T, (1+D*k p)) 1 :=
    Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ) ≠ 0) (calcMod.trans finish.symm)
  rw [prod_congr rfl halves]
  exact h

theorem pair_sum_lift {t r s : ℕ} (ht : 4 ≤ t) (hr : 0 < r) (hs : 0 < s)
    (dr : 2^(t+2) ∣ r-1) (ds : 2^(t+2) ∣ s-1) (prod : r*s=2^(2^t)+1) :
    ∃ z : ℕ, r+s=2+2^(2*t+4)*z := by
  let M := 2^(t+2)
  have sq : M^2=2^(2*t+4) := by dsimp [M]; rw [←pow_mul]; congr 1; omega
  have seed : M^2 ∣ 2^(2^t) := sq ▸ pow_dvd_pow 2 (exponent_room ht)
  obtain ⟨a,ha⟩ := dr
  obtain ⟨b,hb⟩ := ds
  change r-1=M*a at ha
  change s-1=M*b at hb
  have e₁ : r=1+M*a := by omega
  have e₂ : s=1+M*b := by omega
  rw [e₁,e₂] at prod
  have total : M*(a+b)+M^2*(a*b)=2^(2^t) := by nlinarith only [prod]
  have lin : M^2 ∣ M*(a+b) := (Nat.dvd_add_left (dvd_mul_right (M^2) (a*b))).mp (total ▸ seed)
  obtain ⟨z,hz⟩ := lin
  exact ⟨z, by rw [←sq,←hz,e₁,e₂]; ring⟩


/-- This gap uses only primes outside the Fermat seed. A fixed support
therefore yields a finite upper bound for the possible Fermat levels. -/
private theorem gap_of_balance {M N W D k e : ℕ} (mpos : 0 < M) (wn : 1 < W)
    (nn : ¬2 ∣ N) (evenD : 2 ∣ D) (lift : Nat.ModEq D W 1)
    (balance : 256*2^k*W*M = 2^e*243*N) :
    ∃ v : ℕ, 0 < v ∧ 243*N = (ordCompl[2] M) + D*v := by
  have parity : Nat.ModEq 2 W 1 := lift.of_dvd evenD
  have nw : ¬2 ∣ W := by change W%2 = 1%2 at parity; omega
  have oddFix (x : ℕ) (h : ¬2 ∣ x) : (ordCompl[2] x) = x :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd x Nat.prime_two).mpr (Or.inr h)
  have E := congrArg (fun x : ℕ => ordCompl[2] x) balance
  change (ordCompl[2] ((2^8)*2^k*W*M)) = (ordCompl[2] (2^e*243*N)) at E
  simp only [Nat.ordCompl_mul,Nat.ordCompl_self_pow Nat.prime_two,oddFix W nw,
    oddFix 243 (by decide),oddFix N nn,one_mul] at E
  obtain ⟨u,hu⟩ := lift.symm.dvd'
  have wu : W = 1+D*u := by omega
  have up : 0 < u := by
    cases u with
    | zero => simp only [Nat.mul_zero,Nat.add_zero] at wu; omega
    | succ u => exact Nat.succ_pos u
  have ap := Nat.ordCompl_pos 2 mpos.ne'
  refine ⟨u*(ordCompl[2] M),Nat.mul_pos up ap,?_⟩
  rw [←E,wu]
  ring

/-- A positive gap divisible by the squared modulus bounds the Fermat level
by a valuation of the remaining support alone. -/
theorem level_le_support_valuation {t A n : ℕ}
    (gap : ∃ v : ℕ, 0 < v ∧ n = A+(2^(t+1))^2*v) :
    2*(t+1) ≤ (n-A).factorization 2 := by
  obtain ⟨v,hv,rfl⟩ := gap
  rw [Nat.add_sub_cancel_left]
  have scale : (2^(t+1))^2 = 2^(2*(t+1)) := by rw [←pow_mul,Nat.mul_comm (t+1) 2]
  rw [scale]
  exact (Nat.prime_two.pow_dvd_iff_le_factorization
    (Nat.mul_ne_zero (pow_ne_zero _ (by decide)) hv.ne')).mp (dvd_mul_right _ _)

/-- The missing primes 2, 3, 23 and 137 decrease the largest possible
product of a bounded support. The gap then forces a prime above t+4. -/
theorem large_residual_prime {t A : ℕ} {P : Finset ℕ} (ht : 137 ≤ t)
    (qp : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) (h23 : 23 ∉ P) (h137 : 137 ∉ P)
    (gap : ∃ v : ℕ, 0 < v ∧ 243*(∏ q ∈ P, q) = A+(2^(t+1))^2*v) :
    ∃ q ∈ P, t+5 ≤ q := by
  classical
  by_contra! small
  let S : Finset ℕ := {2,3,23,137}
  have sinfo (p : ℕ) (h : p ∈ S) : p.Prime ∧ p ≤ t+4 ∧ p ∉ P := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two,by omega,fun m => (qp 2 m).2.1 rfl⟩
    · exact ⟨Nat.prime_three,by omega,fun m => (qp 3 m).2.2 rfl⟩
    · exact ⟨by decide,by omega,h23⟩
    · exact ⟨by decide,by omega,h137⟩
  have disj : Disjoint S P := by
    apply Finset.disjoint_left.mpr
    intro p hp hP
    exact (sinfo p hp).2.2 hP
  have sub : S ∪ P ⊆ (Finset.range (t+4+1)).filter Nat.Prime := by
    intro q h
    rcases Finset.mem_union.mp h with h|h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (sinfo q h).2.1; omega),
        (sinfo q h).1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (small q h),(qp q h).1⟩
  have divides : (∏ q ∈ S ∪ P, q) ∣ primorial (t+4) :=
    Finset.prod_dvd_prod_of_subset _ _ (fun q => q) sub
  have prodS : (∏ q ∈ S, q) = 18906 := by norm_num [S,Finset.prod_insert]
  rw [Finset.prod_union disj,prodS] at divides
  have upper := (Nat.le_of_dvd (primorial_pos _) divides).trans (primorial_le_four_pow _)
  let N := ∏ q ∈ P, q
  have np : 0 < N := Finset.prod_pos (fun q h => (qp q h).1.pos)
  have smaller : 243*N*64 < 18906*N := by
    calc
      243*N*64 = 15552*N := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (by decide) np
  have bs : (2^(t+1))^2 = 4^(t+1) := by
    rw [←pow_mul,Nat.mul_comm (t+1) 2,pow_mul]; rfl
  have step : 4^(t+4) = (2^(t+1))^2*64 := by
    rw [show t+4=(t+1)+3 by omega,pow_add,bs]
    rfl
  rw [step] at upper
  have upper' : 243*N < (2^(t+1))^2 :=
    (Nat.mul_lt_mul_right (by decide : 0 < 64)).mp (smaller.trans_le upper)
  obtain ⟨v,vpos,vgap⟩ := gap
  change 243*N = A + (2^(t+1))^2*v at vgap
  have lo : (2^(t+1))^2 ≤ (2^(t+1))^2*v := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((2^(t+1))^2) vpos
  omega

/-- Bound the two-prime case after eliminating both primes from the support
and expressing their sum using its forced power-of-two modulus. -/
def H1 : Prop :=
  ∃ B : ℕ,
  ∀ (t r s z : ℕ) (P : Finset ℕ), 512 ≤ t →
    r.Prime → s.Prime → r ≠ s → r % 3 = 2 →
    r*s = 2^(2^t)+1 → 2^(t+2) ∣ r-1 → 2^(t+2) ∣ s-1 →
    r+s = 2+2^(2*t+4)*z → r ∉ P → s ∉ P →
    (∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) → 23 ∉ P → 137 ∉ P → 547 ∉ P →
    2*(t+1) ≤ (243*(∏ q ∈ P, q) - (ordCompl[2] (∏ q ∈ P, (q+1)))).factorization 2 →
    (∃ q ∈ P, t+5 ≤ q) →
    256*((2^(2^t)+1)+3+2^(2*t+4)*z)*(∏ q ∈ P, (q+1)) =
      2^(2^t+1)*243*(∏ q ∈ P, q) → t ≤ B

/-- Bound the case with at least three seed primes. Their shifted product
has been replaced in the balance by a single constrained odd multiplier. -/
def H2 : Prop :=
  ∃ B : ℕ,
  ∀ (t : ℕ) (T P : Finset ℕ) (u : ℕ), 512 ≤ t →
    3 ≤ T.card → Disjoint T P →
    (∀ p ∈ T, p.Prime ∧ 2^(t+2) ∣ p-1) → (∃ r ∈ T, r % 3 = 2) →
    (∏ p ∈ T, p) = 2^(2^t)+1 →
    (∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) → 23 ∉ P → 137 ∉ P → 547 ∉ P →
    2*(t+1) ≤ (243*(∏ q ∈ P, q) - (ordCompl[2] (∏ q ∈ P, (q+1)))).factorization 2 →
    (∃ q ∈ P, t+5 ≤ q) →
    (∏ p ∈ T, ((p+1)/2)) = 1+(2^(t+1))^2*u →
    256*2^T.card*(1+(2^(t+1))^2*u)*(∏ q ∈ P, (q+1)) =
      2^(2^t+1)*243*(∏ q ∈ P, q) → t ≤ B


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  classical
  rintro ⟨b,twoCase⟩ ⟨c,manyCase⟩
  refine ⟨max b c,?_⟩
  intro t Q ht qp no23 no137 no547 F E roots
  obtain ⟨r,hrQ,s,hsQ,ne,dr,ds,_,_,res⟩ := roots
  have fpos : 0 < F := Nat.succ_pos _
  have no2 : ¬2∣F := by
    have d : 2∣2^(2^t) := dvd_pow_self 2 (by positivity)
    dsimp [F]; omega
  have no3 : ¬3∣F := by
    have ev : Even (2^t) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    obtain ⟨k,hk⟩ := ev
    have m : F%3=2 := by dsimp [F]; rw [hk,←two_mul,pow_mul,Nat.add_mod,Nat.pow_mod]; norm_num
    omega
  obtain ⟨_,seed,_,_,sq,_⟩ := facts (fun p h => ⟨(qp p h).1,(qp p h).2.1⟩)
    (prime_dvd_prime_pow (e:=5) Nat.prime_three) E
  have one (p : ℕ) (hp : p.Prime) (dv : p ∣ F) : p ∈ Q ∧ ¬p*p ∣ F := by
    have n2 : p ≠ 2 := fun e => no2 (e ▸ dv)
    have n3 : p ≠ 3 := fun e => no3 (e ▸ dv)
    have off : p ∉ ({3} : Finset ℕ) := by simpa using n3
    exact ⟨seed p hp n2 off dv,sq p hp n2 off⟩
  have sf : Squarefree F := Nat.squarefree_iff_prime_squarefree.mpr (fun p hp bad =>
    (one p hp ((dvd_mul_right p p).trans bad)).2 bad)
  let T := F.primeFactors
  have sub : T ⊆ Q := fun p hp =>
    (one p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).1
  have props (p : ℕ) (hp : p ∈ T) : p.Prime ∧ 2^(t+2) ∣ p-1 := by
    have prime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt t p (by omega) prime (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨prime,k,by rw [hk,Nat.add_sub_cancel,Nat.mul_comm]⟩
  have factor : (∏ p ∈ T, p) = 2^(2^t)+1 := Nat.prod_primeFactors_of_squarefree sf
  have hr : r ∈ T := Nat.mem_primeFactors.mpr ⟨(qp r hrQ).1,dr,fpos.ne'⟩
  have hs : s ∈ T := Nat.mem_primeFactors.mpr ⟨(qp s hsQ).1,ds,fpos.ne'⟩
  let P := Q \ T
  have memQ {p : ℕ} (hp : p ∈ P) : p ∈ Q := (Finset.mem_sdiff.mp hp).1
  have qp' (p : ℕ) (hp : p ∈ P) := qp p (memQ hp)
  have excl {p : ℕ} (h : p ∉ Q) : p ∉ P := fun hp => h (memQ hp)
  have excT {p : ℕ} (h : p ∈ T) : p ∉ P := fun hp => (Finset.mem_sdiff.mp hp).2 h
  have parts (f : ℕ → ℕ) : (∏ q ∈ Q, f q) = (∏ p ∈ T, f p)*(∏ p ∈ P, f p) := by
    rw [Nat.mul_comm]
    exact (Finset.prod_sdiff (f := f) sub).symm
  change (2^(2^t)+1)*256*(∏ q ∈ Q, (q+1)) = 2^(2^t+1)*243*(∏ q ∈ Q, q) at E
  rw [parts (fun q => q+1), parts (fun q => q), factor] at E
  have cancel : 256*(∏ p ∈ T, (p+1))*(∏ q ∈ P, (q+1)) =
      2^(2^t+1)*243*(∏ q ∈ P, q) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^(2^t)+1 from Nat.succ_pos _)
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using E
  have rp := (props r hr).1
  have sp := (props s hs).1
  let W := ∏ p ∈ T, ((p+1)/2)
  have positive : 0 < W := Finset.prod_pos fun p hp => by have := (props p hp).1.pos; omega
  have lift := seed_product_congruence (by omega) T (fun p hp =>
    ⟨(props p hp).1.pos,(props p hp).2⟩) factor
  have doubled (p : ℕ) (hp : p ∈ T) : p+1 = 2*((p+1)/2) := by
    have ep : p ≠ 2 := (qp p (sub hp)).2.1
    have odd := (props p hp).1.odd_of_ne_two ep
    obtain ⟨k,hk⟩ := odd
    omega
  have shifts : (∏ p ∈ T, (p+1)) = 2^T.card*W := by
    rw [Finset.prod_congr rfl doubled,Finset.prod_mul_distrib]
    simp [W]
  have scaledW : 256*2^T.card*W*(∏ q ∈ P, (q+1)) =
      2^(2^t+1)*243*(∏ q ∈ P, q) := by
    rw [shifts] at cancel
    simpa only [Nat.mul_assoc] using cancel
  have wbig : 1 < W := by
    have d : (r+1)/2 ∣ W := Finset.dvd_prod_of_mem (fun p : ℕ => (p+1)/2) hr
    have le := Nat.le_of_dvd positive d
    have low := rp.two_le
    have nz := (qp r (sub hr)).2.1
    omega
  have oddN : ¬2 ∣ ∏ q ∈ P, q := by
    intro bad
    obtain ⟨q,hq,dv⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp bad
    exact (qp' q hq).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (qp' q hq).1).mp dv).symm
  have evenD : 2 ∣ (2^(t+1))^2 :=
    (dvd_pow_self 2 (Nat.succ_ne_zero t)).trans (dvd_pow_self _ (by decide : 2 ≠ 0))
  have gap : ∃ v : ℕ, 0 < v ∧ 243*(∏ q ∈ P, q) =
      (ordCompl[2] (∏ q ∈ P, (q+1))) + (2^(t+1))^2*v := gap_of_balance (Finset.prod_pos (fun q _ => Nat.succ_pos q))
    wbig oddN evenD lift scaledW
  have level := level_le_support_valuation gap
  have large := large_residual_prime (by omega) qp' (excl no23) (excl no137) gap
  by_cases hpair : T = {r,s}
  · have prodRS : r*s = 2^(2^t)+1 := by simpa [hpair,ne] using factor
    obtain ⟨z,hz⟩ := pair_sum_lift (by omega) rp.pos sp.pos (props r hr).2 (props s hs).2 prodRS
    have shifts : (∏ p ∈ T, (p+1)) = (2^(2^t)+1)+3+2^(2*t+4)*z := by
      simp only [hpair,Finset.prod_insert (show r ∉ ({s} : Finset ℕ) by simpa using ne),
        Finset.prod_singleton]
      calc
        (r+1)*(s+1) = r*s+(r+s)+1 := by ring
        _ = _ := by rw [prodRS,hz]; omega
    rw [shifts] at cancel
    exact (twoCase t r s z P ht rp sp ne res prodRS (props r hr).2 (props s hs).2 hz
      (excT hr) (excT hs) qp' (excl no23) (excl no137) (excl no547) level large cancel).trans (le_max_left ..)
  · have incl : ({r,s} : Finset ℕ) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hr
      · exact hs
    have strict : ({r,s} : Finset ℕ) ⊂ T := ssubset_of_subset_of_ne incl (Ne.symm hpair)
    have card : 3 ≤ T.card := by
      have lt : 2 < T.card := by simpa [ne] using Finset.card_lt_card strict
      omega
    have dvd : (2^(t+1))^2 ∣ W-1 :=
      (Nat.modEq_iff_dvd' (a := 1) (b := W) (by omega)).mp lift.symm
    obtain ⟨u,hu⟩ := dvd
    have wu : W = 1+(2^(t+1))^2*u := by omega
    have scaled := scaledW
    rw [wu] at scaled
    exact (manyCase t T P u ht card Finset.disjoint_sdiff props ⟨r,hr,res⟩ factor
      qp' (excl no23) (excl no137) (excl no547) level large wu scaled).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R3
