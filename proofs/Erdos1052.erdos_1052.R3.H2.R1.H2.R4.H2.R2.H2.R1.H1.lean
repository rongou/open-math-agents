import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H2_R1
import Mathlib

/-! Exclusion of the 603 admissible binary-exponent and fixed-prime pairs. -/

/-! Shared Lucas certificates for all explicit primes in the interval tables. -/
namespace FamilyLucas
def exponent : List Bool → Nat
  | [] => 0
  | false :: tail => exponent tail + exponent tail
  | true :: tail => exponent tail + exponent tail + 1

def residue (base modulus : Nat) : List Bool → Nat
  | [] => 1 % modulus
  | bit :: tail =>
    let r := residue base modulus tail
    let square := r * r % modulus
    if bit then square * base % modulus else square

theorem residue_eq (base modulus : Nat) (bits : List Bool) :
    residue base modulus bits = base ^ exponent bits % modulus := by
  induction bits with
  | nil => rfl
  | cons bit tail ih =>
    have square : residue base modulus tail * residue base modulus tail % modulus =
        base ^ (exponent tail + exponent tail) % modulus := by
      rw [ih, Nat.pow_add, Nat.mod_mul_mod, Nat.mul_mod_mod]
    cases bit
    · exact square
    · change (residue base modulus tail * residue base modulus tail % modulus) * base % modulus =
        base ^ (exponent tail + exponent tail + 1) % modulus
      rw [square, Nat.mod_mul_mod, Nat.pow_succ]

end FamilyLucas
namespace FamilyLucasSieve
def digits : ℕ → ℕ → List Bool
  | 0, _ => []
  | fuel+1, e => (e % 2 == 1) :: digits fuel (e/2)

theorem digits_value (fuel e : ℕ) (fit : e < 2^fuel) :
    FamilyLucas.exponent (digits fuel e) = e := by
  induction fuel generalizing e with
  | zero =>
    simp only [Nat.pow_zero] at fit
    change 0 = e
    omega
  | succ k ih =>
    rw [pow_succ] at fit
    have tail := ih (e/2) (by omega)
    by_cases odd : e % 2 = 1
    · simp only [digits, odd, beq_self_eq_true, FamilyLucas.exponent, tail]
      omega
    · have he : e % 2 = 0 := by omega
      simp only [digits, he, show ((0:ℕ) == 1) = false by decide, FamilyLucas.exponent, tail]
      omega

theorem in_factors {q : ℕ} (hq : q.Prime) (f : List ℕ)
    (primes : ∀ t ∈ f, Nat.Prime t) (divides : q ∣ f.prod) : q ∈ f := by
  induction f with
  | nil => exact (hq.not_dvd_one divides).elim
  | cons p tail ih =>
    have ok : p.Prime ∧ ∀ t ∈ tail, Nat.Prime t := List.forall_mem_cons.mp primes
    rcases hq.dvd_mul.mp divides with first | rest
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ok.1).mp first
      simp [eq]
    · exact List.mem_cons_of_mem _ (ih ok.2 rest)

end FamilyLucasSieve
namespace FamilyLucas

def modPower (width base p e : ℕ) : ℕ := residue base p (FamilyLucasSieve.digits width e)

theorem modPower_one {width base p e : ℕ} (hp : 1 < p) (he : e < 2^width) :
    (base : ZMod p)^e = 1 ↔ modPower width base p e = 1 := by
  rw [modPower, residue_eq, FamilyLucasSieve.digits_value _ _ he]
  simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hp] using
    ZMod.natCast_eq_natCast_iff' (base^e) 1 p

theorem lucas_checked {p : ℕ} (width base : ℕ) (f : List ℕ)
    (hp : 1 < p) (fit : p-1 < 2^width)
    (factors : p-1 = f.prod) (primes : ∀ t ∈ f, Nat.Prime t)
    (full : modPower width base p (p-1) = 1)
    (proper : f.all (fun q => modPower width base p ((p-1)/q) != 1) = true) : p.Prime := by
  apply lucas_primality p (base : ZMod p) ((modPower_one hp fit).mpr full)
  intro q prime divides one
  have check := List.all_eq_true.mp proper q (FamilyLucasSieve.in_factors prime f primes (factors ▸ divides))
  have value := (modPower_one hp ((Nat.div_le_self _ _).trans_lt fit)).mp one
  simp [value] at check

end FamilyLucas

/-! A checked list of Lucas witnesses can extend any already proved catalogue of primes. -/
namespace SourceChain.Lucas

structure Row where
  p : ℕ
  base : ℕ
  factors : List ℕ
deriving Repr

def verifies (known : List ℕ) (r : Row) : Bool :=
  let w := r.p.log2+1
  decide (1 < r.p ∧ r.p-1 < 2^w ∧ r.p-1 = r.factors.prod) &&
    (FamilyLucas.modPower w r.base r.p (r.p-1) == 1) &&
    r.factors.eraseDups.all (fun q => known.contains q &&
      FamilyLucas.modPower w r.base r.p ((r.p-1)/q) != 1)

theorem verifies_prime {known : List ℕ} {r : Row} (prior : ∀ q ∈ known,q.Prime)
    (ok : verifies known r=true) : r.p.Prime := by
  simp only [verifies,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨hp,fit,factor⟩,full⟩,each⟩ := ok
  have test {q : ℕ} (qm : q ∈ r.factors) := List.all_eq_true.mp each q (List.mem_eraseDups.mpr qm)
  refine FamilyLucas.lucas_checked (r.p.log2+1) r.base r.factors hp fit factor ?_ full ?_
  · intro q qm
    exact prior q (by simpa using (Bool.and_eq_true_iff.mp (test qm)).1)
  · exact List.all_eq_true.mpr (fun _ qm => (Bool.and_eq_true_iff.mp (test qm)).2)

def scan (known : List ℕ) : List Row → Bool
  | [] => true
  | r::rs => verifies known r && scan (r.p::known) rs

theorem scan_sound (rs : List Row) {known : List ℕ} (prime : ∀ q ∈ known,q.Prime)
    (ok : scan known rs=true) : ∀ q ∈ rs.map Row.p,q.Prime := by
  induction rs generalizing known with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    have pr := verifies_prime prime first
    have prior : ∀ q ∈ r.p::known,q.Prime := List.forall_mem_cons.mpr ⟨pr,prime⟩
    exact List.forall_mem_cons.mpr ⟨pr,ih prior rest⟩

theorem extend (rs : List Row) {known : List ℕ} (prime : ∀ q ∈ known,q.Prime)
    (ok : scan known rs=true) : ∀ q ∈ rs.map Row.p ++ known,q.Prime := by
  intro q qm
  exact (List.mem_append.mp qm).elim (scan_sound rs prime ok q) (prime q)

end SourceChain.Lucas

namespace SourceChain.Lucas

def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,821,823,827,829,839,853,857,863,877,911,919,929,937,941,947,953,977,983,997,1009,1013,1019,1021,1031,1033,1039,1049,1061,1063,1069,1087,1091,1093,1097,1103,1117,1129,1153,1163,1171,1181,1193,1201,1217,1229,1231,1237,1249,1259,1277,1279,1297,1307,1319,1321,1327,1361,1367,1373,1381,1409,1423,1429,1433,1439,1451,1453,1459,1481,1483,1487,1489,1499,1511,1543,1553,1559,1571,1579,1597,1601,1613,1627,1637,1657,1663,1667,1669,1693,1697,1709,1721,1723,1741,1747,1753,1777,1789,1801,1811,1831,1861,1873,1879,1889,1913,1933,1951,1973,1979,1997,1999,2003,2017,2069,2089,2113,2129,2137,2153,2179,2203,2221,2239,2251,2273,2281,2309,2311,2333,2339,2341,2357,2371,2381,2383,2393,2417,2437,2459,2503,2531,2539,2543,2549,2557,2593,2609,2617,2621,2633,2657,2663,2683,2689,2693,2699,2749,2753,2791,2801,2803,2833,2843,2857,2861,2897,2917,2953,2963,2969,3019,3041,3049,3061,3083,3089,3109,3119,3121,3137,3169,3217,3221,3229,3253,3259,3301,3313,3329,3347,3359,3361,3389,3433,3449,3457,3461,3511,3517,3527,3539,3541,3581,3583,3593,3617,3623,3701,3719,3727,3739,3761,3821,3833,3851,3881,3889,3907,3917,3923,3947,3967,4001,4019,4027,4057,4093,4129,4157,4211,4217,4219,4241,4253,4261,4273,4289,4339,4391,4421,4441,4457,4481,4513,4583,4591,4621,4637,4639,4657,4673,4729,4733,4787,4789,4813,4817,4861,4903,4909,4931,4943,4951,4973,4987,4993,5039,5087,5107,5153,5231,5233,5237,5281,5303,5309,5387,5399,5419,5441,5449,5471,5503,5519,5569,5581,5641,5657,5659,5669,5693,5711,5801,5813,5821,5857,5861,5897,5927,5981,5987,6037,6091,6113,6121,6173,6247,6329,6337,6553,6679,6689,6719,6763,6781,6793,6829,6863,6947,6961,7001,7057,7079,7121,7187,7237,7321,7393,7433,7489,7577,7583,7673,7681,7691,7703,7789,7793,7883,7937,7993,8017,8089,8101,8161,8191,8263,8297,8317,8353,8377,8513,8581,8599,8629,8641,8681,8689,8707,8821,8837,8849,8887,8929,8999,9013,9041,9109,9281,9337,9413,9463,9521,9539,9677,9689,9769,9781,9887,9929,9949,10079,10093,10169,10177,10181,10273,10303,10321,10433,10453,10487,10529,10607,10631,10733,10937,11177,11287,11329,11423,11597,11657,11777,11939,11953,11969,12037,12097,12281,12391,12473,12583,12659,12697,12703,12809,12893,12973,13009,13099,13121,13171,13241,13291,13313,13327,13457,13537,13553,13649,13669,13681,14159,14177,14281,14321,14449,14657,14831,14887,15073,15361,15377,15629,15649,15661,15727,15937,16001,16193,16301,16381,16481,16519,16657,16693,16747,17029,17041,17093,17167,17209,17257,17291,17393,17401,17449,17573,17627,17761,17791,17911,18049,18217,18353,18433,18713,18749,18793,18797,18913,19333,19433,19553,19603,19801,19961,19973,19993,20873,21061,21067,21089,21169,21577,21649,21661,21701,21739,21841,21937,22721,22769,22817,23041,23071,23297,23339,23371,23609,23633,23669,23689,23747,23873,24677,24683,24989,25309,25367,25391,25409,25601,25657,25741,25793,25913,25943,26041,26113,26209,26317,26347,26417,26497,26647,26881,27241,27361,27539,27617,28001,28081,28751,28949,29009,29581,29587,29761]

def trialMultiple : ℕ := 36927733697396923753829554635211962404299715564140382424433649868278555214296659802052327860953228596413291334931704037143411082635200789592708437910693220744422451783693904122568819692138717826140678603271725989637483256524946200711557865266227200777205900363920166407372800000000000000000000000000000000000000000

private def smallTest (q : ℕ) : Bool :=
  if q≤173 then decide q.Prime else decide (q≤30000 ∧ q.Coprime trialMultiple)

private theorem smallTest_sound {q : ℕ} (ok : smallTest q=true) : q.Prime := by
  unfold smallTest at ok
  split at ok
  · exact of_decide_eq_true ok
  rename_i gt
  obtain ⟨bound,cop⟩ := of_decide_eq_true ok
  by_contra bad
  have sq := Nat.minFac_sq_le_self (by omega : 0<q) bad
  have low : q.minFac≤173 := by
    by_contra! large
    have lo : (174:ℕ)^2≤q.minFac^2 := Nat.pow_le_pow_left large 2
    omega
  have covers : q.minFac ∣ trialMultiple := by
    rw [show trialMultiple=Nat.factorial 173 by decide +kernel]
    exact Nat.dvd_factorial (Nat.minFac_pos q) low
  have both := Nat.dvd_gcd (Nat.minFac_dvd q) covers
  rw [cop.gcd_eq_one] at both
  exact (Nat.minFac_prime (by omega : q≠1)).not_dvd_one both

set_option maxRecDepth 65000 in
set_option maxHeartbeats 15000000 in
theorem smallPrimes_prime : ∀ q ∈ smallPrimes,q.Prime := by
  have allPrime : smallPrimes.all smallTest=true := by decide +kernel
  exact fun q qm => smallTest_sound (List.all_eq_true.mp allPrime q qm)

end SourceChain.Lucas

/-! The factor-chain search uses an ordinary integer product identity on ten distinct
odd primes. Its arithmetic hypotheses do not refer to the definition of a unitary divisor. -/
namespace SourceChain

def pins (h : ℕ) : Finset ℕ := {3,5,7,h}

structure Profile (a h : ℕ) where
  support : Finset ℕ
  exponent : ℕ → ℕ
  size : support.card = 10
  prime : ∀ p ∈ support,p.Prime ∧ p ≠ 2
  positive : ∀ p ∈ support,0 < exponent p
  bounded : ∀ p ∈ support,p^exponent p < 2^494
  fixed : ∀ p ∈ pins h,p ∈ support ∧ exponent p = 1
  balance : (2^a+1) * (∏ p ∈ support, (p^exponent p+1)) =
    2 * 2^a * (∏ p ∈ support, p^exponent p)

namespace Profile

theorem six_blocks {a h : ℕ} (data : Profile a h) (head : h=13 ∨ h=19 ∨ h=31) :
    (data.support \ pins h).card = 6 ∧
      (2^a+1)*(192*(h+1)) * (∏ p ∈ data.support \ pins h, (p^data.exponent p+1)) =
      2*2^a*(105*h) * (∏ p ∈ data.support \ pins h, p^data.exponent p) := by
  classical
  have sub : pins h ⊆ data.support := fun p hp => (data.fixed p hp).1
  have size : (pins h).card=4 := by rcases head with rfl|rfl|rfl <;> decide +kernel
  have ups : (∏ p ∈ pins h, (p^data.exponent p+1)) = 192*(h+1) := by
    calc
      _ = ∏ p ∈ pins h, (p+1) := Finset.prod_congr rfl (fun p hp => by rw [(data.fixed p hp).2,pow_one])
      _ = _ := by rcases head with rfl|rfl|rfl <;> decide +kernel
  have downs : (∏ p ∈ pins h, p^data.exponent p) = 105*h := by
    calc
      _ = ∏ p ∈ pins h, p := Finset.prod_congr rfl (fun p hp => by rw [(data.fixed p hp).2,pow_one])
      _ = _ := by rcases head with rfl|rfl|rfl <;> decide +kernel
  refine ⟨by rw [Finset.card_sdiff_of_subset sub,data.size,size],?_⟩
  have eq := data.balance
  rw [← Finset.prod_sdiff (f := fun p => p^data.exponent p+1) sub,
      ← Finset.prod_sdiff (f := fun p => p^data.exponent p) sub,ups,downs] at eq
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using eq

end Profile
end SourceChain

/-! Every binary or odd-component successor spends some of the exact prime valuations
on the right side of the unitary product identity. -/
namespace SourceChain.Profile

theorem valuation_balance {a h : ℕ} (data : SourceChain.Profile a h) (q : ℕ) :
    (2^a+1).factorization q + (∑ p ∈ data.support,(p^data.exponent p+1).factorization q) =
    (if 2=q then a+1 else 0) + (if q∈data.support then data.exponent q else 0) := by
  classical
  have up (p : ℕ) (_ : p∈data.support) : p^data.exponent p+1≠0 := Nat.succ_ne_zero _
  have down (p : ℕ) (hp : p∈data.support) : p^data.exponent p≠0 := pow_ne_zero _ (data.prime p hp).1.ne_zero
  have upProd : (∏ p ∈ data.support,(p^data.exponent p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr up
  have downProd : (∏ p ∈ data.support,p^data.exponent p) ≠ 0 := Finset.prod_ne_zero_iff.mpr down
  have src := congrArg (fun x : ℕ => x.factorization q) data.balance
  change ((2^a+1)*_).factorization q=((2*2^a)*_).factorization q at src
  have bin : 2*2^a=2^(a+1) := by rw [pow_succ,Nat.mul_comm]
  rw [bin,Nat.factorization_mul (Nat.succ_ne_zero _) upProd,Finsupp.add_apply,
    Nat.factorization_prod_apply up,Nat.factorization_mul (pow_ne_zero _ (by decide : (2:ℕ)≠0)) downProd,
    Finsupp.add_apply,Nat.factorization_prod_apply down,Nat.prime_two.factorization_pow,Finsupp.single_apply] at src
  have sum : (∑ p ∈ data.support,(p^data.exponent p).factorization q) =
      if q∈data.support then data.exponent q else 0 := by
    calc
      _ = ∑ p ∈ data.support, (if p=q then data.exponent p else 0) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [(data.prime p hp).1.factorization_pow,Finsupp.single_apply]
      _ = _ := by simp
  simpa only [sum] using src

end SourceChain.Profile

/-! An odd prime in any successor must appear in the same ten-prime support.
Cumulative valuations of fixed components can be used to rule out a branch. -/
namespace SourceChain.Profile

theorem binary_prime_mem {a h q : ℕ} (data : SourceChain.Profile a h) (prime : q.Prime)
    (odd : q ≠ 2) (dv : q ∣ 2^a+1) : q ∈ data.support := by
  by_contra off
  have positive : 0 < (2^a+1).factorization q := prime.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
  have eq := data.valuation_balance q
  simp only [if_neg (Ne.symm odd),if_neg off,Nat.add_zero] at eq
  omega

theorem successor_prime_mem {a h p q : ℕ} (data : SourceChain.Profile a h)
    (pm : p ∈ data.support) (prime : q.Prime) (odd : q ≠ 2)
    (dv : q ∣ p^data.exponent p+1) : q ∈ data.support := by
  by_contra off
  have positive : 0 < (p^data.exponent p+1).factorization q := prime.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
  have sub := Finset.single_le_sum (f:=fun r => (r^data.exponent r+1).factorization q)
    (fun _ _ => Nat.zero_le _) pm
  have eq := data.valuation_balance q
  simp only [if_neg (Ne.symm odd),if_neg off,Nat.add_zero] at eq
  omega

theorem charged_at_most_one {a h q : ℕ} (data : SourceChain.Profile a h) (pin : q ∈ pins h)
    (T : Finset ℕ) (sub : T ⊆ data.support) :
    (2^a+1).factorization q + (∑ p ∈ T,(p^data.exponent p+1).factorization q) ≤ 1 := by
  obtain ⟨qm,one⟩ := data.fixed q pin
  have eq := data.valuation_balance q
  simp only [if_neg (Ne.symm (data.prime q qm).2),if_pos qm,Nat.zero_add,one] at eq
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun r => (r^data.exponent r+1).factorization q)
    sub (fun _ _ _ => Nat.zero_le _)
  omega

end SourceChain.Profile

/-! Arithmetic bounds for the factor-chain proof. Each block at least its assigned floor
has at most the corresponding abundancy. Every positive exponent is an odd multiple
of one of the checked powers of two. -/
namespace SourceChain

theorem deficient_floors {α : Type*} (S : Finset α) (block floor : α → ℕ) {P Q : ℕ}
    (pos : ∀ q ∈ S, 0 < block q)
    (balance : P * (∏ q ∈ S, (block q+1)) = Q * (∏ q ∈ S, block q))
    (insufficient : P * (∏ q ∈ S, (floor q+1)) < Q * (∏ q ∈ S, floor q)) :
    ∃ q ∈ S, block q < floor q := by
  by_contra! lower
  have bounded : (∏ q ∈ S, floor q) * (∏ q ∈ S, (block q+1)) ≤
      (∏ q ∈ S, (floor q+1)) * (∏ q ∈ S, block q) := by
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro q qm
    nlinarith only [lower q qm]
  have conflict : (Q * ∏ q ∈ S, floor q) * (∏ q ∈ S, block q) ≤
      (P * ∏ q ∈ S, (floor q+1)) * (∏ q ∈ S, block q) := calc
    _ = (∏ q ∈ S, floor q) * (Q * ∏ q ∈ S, block q) := by ring
    _ = P * ((∏ q ∈ S, floor q) * (∏ q ∈ S, (block q+1))) := by rw [← balance]; ring
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left P bounded
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right insufficient (Finset.prod_pos pos))) conflict

theorem dyadic_alternatives {q e : ℕ} (prime : q.Prime) (pos : 0 < e) (cap : q^e < 2^494) :
    ∃ j < 9, ∃ t, Odd t ∧ e=2^j*t ∧ q^(2^j)<2^494 ∧ q^(2^j)+1 ∣ q^e+1 := by
  obtain ⟨j,t,odd,shape⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  have positive : 0 < t := by obtain ⟨v,hv⟩ := odd; omega
  have expBound : 2^j ≤ e := by rw [shape]; exact Nat.le_mul_of_pos_right _ positive
  have powerBound := (Nat.pow_le_pow_right prime.pos expBound).trans_lt cap
  have jBound : j < 9 := by
    by_contra! huge
    have ex : 512 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) huge
    have le : (2:ℕ)^494 ≤ q^(2^j) := calc
      _ ≤ q^494 := Nat.pow_le_pow_left prime.two_le 494
      _ ≤ q^(2^j) := Nat.pow_le_pow_right prime.pos (by omega)
    exact (Nat.not_lt_of_ge le) powerBound
  refine ⟨j,jBound,t,odd,shape,powerBound,?_⟩
  rw [shape,pow_mul]
  simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (q^(2^j)) 1

end SourceChain

/-! A search branch records one partial successor for each component on
which it has branched. Distinct source keys allow valuations to be added
without counting the same component twice. The binary component has key 2. -/
namespace SourceChain.Profile

def successor {a h : ℕ} (data : Profile a h) (i : ℕ) : ℕ :=
  if i=2 then 2^a+1 else i^data.exponent i+1

theorem successor_positive {a h : ℕ} (data : Profile a h) (i : ℕ) : 0<data.successor i := by
  unfold successor
  split <;> exact Nat.succ_pos _

structure PartialSources {a h : ℕ} (data : Profile a h) (I : Finset ℕ) (v : ℕ → ℕ) : Prop where
  present : I ⊆ insert 2 data.support
  divides : ∀ i ∈ I,v i ∣ data.successor i

namespace PartialSources
variable {a h : ℕ} {data : Profile a h} {I : Finset ℕ} {v : ℕ → ℕ}

theorem prime_mem (s : PartialSources data I v) {i q : ℕ} (mem : i∈I) (pr : q.Prime)
    (odd : q≠2) (dv : q∣v i) : q∈data.support := by
  have input := s.present mem
  have hit := dv.trans (s.divides i mem)
  rcases Finset.mem_insert.mp input with rfl|other
  · exact data.binary_prime_mem pr odd (by simpa [successor] using hit)
  · exact data.successor_prime_mem other pr odd (by simpa [successor,(data.prime _ other).2] using hit)

theorem cap (s : PartialSources data I v) {q : ℕ} (pin : q∈pins h) :
    (∑ i ∈ I,(v i).factorization q) ≤ 1 := by
  let actual (i : ℕ) := (data.successor i).factorization q
  have point (i : ℕ) (im : i∈I) : (v i).factorization q≤actual i :=
    (Nat.factorization_le_iff_dvd (by
      intro zero
      have dv := s.divides i im
      rw [zero,zero_dvd_iff] at dv
      exact (data.successor_positive i).ne' dv) (data.successor_positive i).ne').mpr (s.divides i im) q
  have mono := Finset.sum_le_sum point
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (f:=actual) s.present (fun _ _ _ => Nat.zero_le _)
  have off : 2∉data.support := fun m => (data.prime 2 m).2 rfl
  have eq : (∑ i ∈ insert 2 data.support,actual i) =
      (2^a+1).factorization q + ∑ i ∈ data.support,(i^data.exponent i+1).factorization q := by
    rw [Finset.sum_insert off]
    apply congrArg₂ (·+·) (by simp [actual,successor])
    exact Finset.sum_congr rfl (fun i im => by simp [actual,successor,(data.prime i im).2])
  have total := data.charged_at_most_one pin data.support (fun _ m => m)
  omega

theorem extend_source (s : PartialSources data I v) {i b : ℕ} (present : i∈insert 2 data.support)
    (newKey : i∉I) (hit : b∣data.successor i) :
    PartialSources data (insert i I) (Function.update v i b) where
  present := Finset.insert_subset_iff.mpr ⟨present,s.present⟩
  divides := by
    intro p pm
    rcases Finset.mem_insert.mp pm with rfl|old
    · simpa using hit
    · simpa [Function.update_of_ne (show p≠i from fun eq => newKey (eq ▸ old))] using s.divides p old

theorem dyadic_source (s : PartialSources data I v) {p : ℕ} (mem : p∈data.support) (fresh : p∉I) :
    ∃ j < 9, ∃ t, Odd t ∧ data.exponent p=2^j*t ∧ p^(2^j)<2^494 ∧
      PartialSources data (insert p I) (Function.update v p (p^(2^j)+1)) := by
  obtain ⟨j,small,t,odd,shape,bound,dv⟩ := dyadic_alternatives (data.prime p mem).1
    (data.positive p mem) (data.bounded p mem)
  exact ⟨j,small,t,odd,shape,bound,s.extend_source (Finset.mem_insert_of_mem mem) fresh
    (by simpa [successor,(data.prime p mem).2] using dv)⟩

end PartialSources
end SourceChain.Profile

/-! Reflective search branches store pairs (source prime, supplied divisor).
Source keys may recur in the transcript, but a double charge always requires
two distinct keys. -/
namespace SourceChain.Branch
abbrev Entry := ℕ × ℕ

def Fits {a h : ℕ} (data : Profile a h) (S : List Entry) : Prop :=
  ∀ r ∈ S,r.1 ∈ insert 2 data.support ∧ r.2 ∣ data.successor r.1

def initial (a h : ℕ) : List Entry :=
  (2,2^a+1)::(([3,5,7,h] : List ℕ).map (fun p => (p,p+1)))

theorem initial_fits {a h : ℕ} (data : Profile a h) : Fits data (initial a h) := by
  intro r rm
  rcases List.mem_cons.mp rm with eq|tail
  · subst r
    simp [Profile.successor]
  · obtain ⟨p,pm,rfl⟩ := List.mem_map.mp tail
    have fixed := data.fixed p (by simpa [pins] using pm)
    exact ⟨Finset.mem_insert_of_mem fixed.1,by simp [Profile.successor,(data.prime p fixed.1).2,fixed.2]⟩

theorem Fits.prime_mem {a h p : ℕ} {data : Profile a h} {S : List Entry} (fit : Fits data S)
    (pr : p.Prime) (odd : p≠2) (forced : p∈pins h ∨ ∃ r ∈ S,p∣r.2) : p∈data.support := by
  rcases forced with pin|⟨r,rm,dvd⟩
  · exact (data.fixed p pin).1
  · obtain ⟨present,hit⟩ := fit r rm
    have d := dvd.trans hit
    rcases Finset.mem_insert.mp present with binary|other
    · exact data.binary_prime_mem pr odd (by simpa [Profile.successor,binary] using d)
    · exact data.successor_prime_mem other pr odd (by simpa [Profile.successor,(data.prime _ other).2] using d)

theorem Fits.on_level {a h p j t : ℕ} {data : Profile a h} {S : List Entry} (fit : Fits data S)
    (present : p∈data.support) (odd : Odd t) (shape : data.exponent p=2^j*t) :
    Fits data ((p,p^(2^j)+1)::S) := by
  intro r rm
  rcases List.mem_cons.mp rm with rfl|old
  · refine ⟨Finset.mem_insert_of_mem present,?_⟩
    simp only [Profile.successor,if_neg (data.prime p present).2,shape,pow_mul]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (p^(2^j)) 1
  · exact fit r old

def spent (h : ℕ) (S : List Entry) : Bool := decide (∃ q ∈ pins h, ∃ r ∈ S,
  q^2∣r.2 ∨ (q∣r.2 ∧ ∃ u ∈ S,r.1≠u.1 ∧ q∣u.2))

theorem Fits.spent_false {a h : ℕ} {data : Profile a h} {S : List Entry} (fit : Fits data S)
    (hspent : spent h S=true) : False := by
  obtain ⟨q,pin,r,rm,sq|⟨once,u,um,ne,extra⟩⟩ := of_decide_eq_true hspent
  · have pr := (data.prime q (data.fixed q pin).1).1
    have two := (pr.pow_dvd_iff_le_factorization (data.successor_positive r.1).ne').mp
      (sq.trans (fit r rm).2)
    have src : data.PartialSources {r.1} data.successor :=
      ⟨Finset.singleton_subset_iff.mpr (fit r rm).1,fun _ _ => dvd_rfl⟩
    have cap := src.cap pin
    rw [Finset.sum_singleton] at cap
    omega
  · have pr := (data.prime q (data.fixed q pin).1).1
    have first := pr.factorization_pos_of_dvd (data.successor_positive r.1).ne' (once.trans (fit r rm).2)
    have second := pr.factorization_pos_of_dvd (data.successor_positive u.1).ne' (extra.trans (fit u um).2)
    have src : data.PartialSources {r.1,u.1} data.successor :=
      ⟨Finset.insert_subset_iff.mpr ⟨(fit r rm).1,Finset.singleton_subset_iff.mpr (fit u um).1⟩,fun _ _ => dvd_rfl⟩
    have cap := src.cap pin
    rw [Finset.sum_insert (by simpa using ne),Finset.sum_singleton] at cap
    omega

end SourceChain.Branch

/-! A common multiple certifies that every prime divisor of a coprime cofactor exceeds 8192. -/
namespace SourceChain

def wheel : ℕ := 163192450845895463442737229088800504545490958111024709374828741540446333952506519255848055512677329202840727960243358614725330119605625217543481631813757313502502216015256199981434483241996818898775356841014067966146701318832742464942244255100316467891242743313242060825889562076290553838973734233421465201380640852197466550074076160021578032203500238601611732224667225771545903095137897276777070185566225046808957952972813148778257023463744050439447598735440424759434281641495825721208967449009986503523110131854445177840488869508577651855025298265666084955029658388866117234580118171360627820895101268296680757200286201715070623557848660203308859132120137653521270181472958293907077934445029359823265441777246630944539851796516466799763331016708141118075492529332664069828099785038121043255505227441719876040086415952847255861396121438491974742050596559104946268008580015684451788633361904513957928707931251604719557333067419238394677910743465101284589786206362691336055451631952799442827922791950727470278486976838083671049075836781178524564057736856482548333435159487002293285622469822167556874821920043921273703369760351706247488772826925907894424138325544108369861780985334347524222922209356425901998494724013884145452510829169577839056275929258836534669773070623308661127797011507499050231898469321424723152510006464340384621776961651523241988344595531599939028025609475011953852351699889176051037581639378211862020550008121048355458338203386585771873518922533022666057719821824776775776195069162398813991018420374234514649675951475800910582882978128532691745002500903399448283094770924404127706254125991072440482316315793971851257839701512527472026705346468382962508279889623992890900114318889021917904429704422505096452552351957055071125089317464239745264176311093640727513187109866727882975823432781665779790159593018403888316554332024440396958478539709331266582536933184290725627673043865332169553038092516286817884621262450706252299877322413862463950173367921691905314583086906243889677411830204711073305880811149583803899436242091228799602754446300717644051306353923835216659864361478682011833699773302203434134185506565805805635356750834349615556631711040385085913948614810937562553672795018448528501936984696123735268292416588255937679983942272867442232539032962080267882671268332508103755952609810380104654262515400589166516053217258051592752487359764441710472951921325149042375980921359605464947140547111814555821746136019943576293846396976770906818752736632893196272274913609630425741204460235735250025988608207002271235065837341777440295087432705156735615332780325132997003101387594564351902362729298406900316605179980385760367337946754534777634262948756829659137475778157656353821947790700025895858531002092510835611726513795310433985447189290576417349330673279432017976324362968514982146559213311716120372185452552124133579695739993306524107630341069641663194417726212674049267189963200768869762519481924923307690624775686466308667774606692716824918085554262065110243892166361517872443197281155655550923258033787235554662064707142422727783600964510758602799429997362349325220319960169717464016099325164491619364782029172066433716756500382758845456187730274173177491350527442490526864417943435396678597020942841314492271818618610703118332372526237621028734753154383523607020061974783019169336502001964605864161844986964284862619909451328646678746165484133714272206852455953024557359074921433285997572928410519635566457307456458567351881677355690259605665229599845808681051372626802698692421819877787109340667024773996202396646400000

def covers (lo len : ℕ) := (List.range len).all (fun i => decide (lo+i ∣ wheel))

theorem covers_join {lo m n : ℕ} (left : covers lo m=true) (right : covers (lo+m) n=true) :
    covers lo (m+n)=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have bound := List.mem_range.mp hi
  by_cases small : i < m
  · exact List.all_eq_true.mp left i (List.mem_range.mpr small)
  · have r := List.all_eq_true.mp right (i-m) (List.mem_range.mpr (by omega))
    change decide (lo+m+(i-m) ∣ wheel)=true at r
    change decide (lo+i ∣ wheel)=true
    rwa [show lo+m+(i-m)=lo+i by omega] at r

private theorem slice00 : covers 1 256=true := by decide +kernel
private theorem slice01 : covers 257 256=true := by decide +kernel
private theorem slice02 : covers 513 256=true := by decide +kernel
private theorem slice03 : covers 769 256=true := by decide +kernel
private theorem slice04 : covers 1025 256=true := by decide +kernel
private theorem slice05 : covers 1281 256=true := by decide +kernel
private theorem slice06 : covers 1537 256=true := by decide +kernel
private theorem slice07 : covers 1793 256=true := by decide +kernel
private theorem slice08 : covers 2049 256=true := by decide +kernel
private theorem slice09 : covers 2305 256=true := by decide +kernel
private theorem slice10 : covers 2561 256=true := by decide +kernel
private theorem slice11 : covers 2817 256=true := by decide +kernel
private theorem slice12 : covers 3073 256=true := by decide +kernel
private theorem slice13 : covers 3329 256=true := by decide +kernel
private theorem slice14 : covers 3585 256=true := by decide +kernel
private theorem slice15 : covers 3841 256=true := by decide +kernel
private theorem slice16 : covers 4097 256=true := by decide +kernel
private theorem slice17 : covers 4353 256=true := by decide +kernel
private theorem slice18 : covers 4609 256=true := by decide +kernel
private theorem slice19 : covers 4865 256=true := by decide +kernel
private theorem slice20 : covers 5121 256=true := by decide +kernel
private theorem slice21 : covers 5377 256=true := by decide +kernel
private theorem slice22 : covers 5633 256=true := by decide +kernel
private theorem slice23 : covers 5889 256=true := by decide +kernel
private theorem slice24 : covers 6145 256=true := by decide +kernel
private theorem slice25 : covers 6401 256=true := by decide +kernel
private theorem slice26 : covers 6657 256=true := by decide +kernel
private theorem slice27 : covers 6913 256=true := by decide +kernel
private theorem slice28 : covers 7169 256=true := by decide +kernel
private theorem slice29 : covers 7425 256=true := by decide +kernel
private theorem slice30 : covers 7681 256=true := by decide +kernel
private theorem slice31 : covers 7937 256=true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 15000000 in
private theorem covered : covers 1 8192=true :=
(covers_join (covers_join (covers_join (covers_join (covers_join slice00 slice01) (covers_join slice02 slice03)) (covers_join (covers_join slice04 slice05) (covers_join slice06 slice07))) (covers_join (covers_join (covers_join slice08 slice09) (covers_join slice10 slice11)) (covers_join (covers_join slice12 slice13) (covers_join slice14 slice15)))) (covers_join (covers_join (covers_join (covers_join slice16 slice17) (covers_join slice18 slice19)) (covers_join (covers_join slice20 slice21) (covers_join slice22 slice23))) (covers_join (covers_join (covers_join slice24 slice25) (covers_join slice26 slice27)) (covers_join (covers_join slice28 slice29) (covers_join slice30 slice31)))))

theorem prime_floor {q d : ℕ} (prime : q.Prime) (divides : q ∣ d) (cop : d.Coprime wheel) :
    8193 ≤ q := by
  by_contra! small
  have checked := List.all_eq_true.mp covered (q-1) (List.mem_range.mpr (by have := prime.pos; omega))
  change decide (1+(q-1)∣wheel)=true at checked
  rw [show 1+(q-1)=q by have := prime.pos; omega] at checked
  have both := Nat.dvd_gcd divides (of_decide_eq_true checked)
  rw [cop.gcd_eq_one] at both
  exact prime.not_dvd_one both

end SourceChain

/-! A lower bound for one of the unknown summands in an exact valuation sum. -/
namespace RemainingDonor

theorem exists_above {α : Type*} [DecidableEq α] {all known : Finset α} {weight bound : α → ℕ}
    (sub : known ⊆ all) (cap : ∀ x ∈ known, weight x ≤ bound x) {t : ℕ}
    (short : (∑ x ∈ known, bound x) + (all \ known).card * t < ∑ x ∈ all, weight x) :
    ∃ x ∈ all \ known, t < weight x := by
  by_contra! small
  have inside := Finset.sum_le_sum cap
  have outside : (∑ x ∈ all \ known, weight x) ≤ (all \ known).card * t := by
    calc
      _ ≤ ∑ _x ∈ all \ known, t := Finset.sum_le_sum small
      _ = _ := by simp
  have total := Finset.sum_sdiff (f := weight) sub
  omega

end RemainingDonor

/-! A validated cofactor represents one extra source. Pairwise coprimality and the
absence of known divisors make all represented sources distinct. -/
namespace SourceChain.Profile

structure Cofactors {a h : ℕ} (data : SourceChain.Profile a h) (known D : Finset ℕ) : Prop where
  known_mem : known ⊆ data.support
  nontrivial : ∀ d ∈ D, d ≠ 1
  supplied : ∀ d ∈ D, ∀ q, q.Prime → q ∣ d → q ∈ data.support
  separate : ∀ d ∈ D, ∀ z ∈ D, d ≠ z → d.Coprime z
  fresh : ∀ d ∈ D, ∀ q ∈ known, ¬ q ∣ d

namespace Cofactors
variable {a h : ℕ} {data : SourceChain.Profile a h} {known D : Finset ℕ}

theorem distinct (ok : Cofactors data known D) : Set.InjOn Nat.minFac D := by
  intro d dm z zm same
  by_contra ne
  have dvd : d.minFac ∣ z := same ▸ Nat.minFac_dvd z
  have both := Nat.dvd_gcd (Nat.minFac_dvd d) dvd
  rw [(ok.separate d dm z zm ne).gcd_eq_one] at both
  exact (Nat.minFac_prime (ok.nontrivial d dm)).not_dvd_one both

theorem disjoint (ok : Cofactors data known D) : Disjoint known (D.image Nat.minFac) := by
  apply Finset.disjoint_left.mpr
  intro q qm img
  obtain ⟨d,dm,rfl⟩ := Finset.mem_image.mp img
  exact ok.fresh d dm _ qm (Nat.minFac_dvd d)

theorem inside (ok : Cofactors data known D) : known ∪ D.image Nat.minFac ⊆ data.support := by
  apply Finset.union_subset ok.known_mem
  intro q qm
  obtain ⟨d,dm,rfl⟩ := Finset.mem_image.mp qm
  exact ok.supplied d dm _ (Nat.minFac_prime (ok.nontrivial d dm)) (Nat.minFac_dvd d)

theorem occupied (ok : Cofactors data known D) :
    (known ∪ D.image Nat.minFac).card = known.card+D.card := by
  rw [Finset.card_union_of_disjoint ok.disjoint,Finset.card_image_of_injOn ok.distinct]

theorem capacity (ok : Cofactors data known D) : known.card+D.card ≤ 10 := by
  rw [← ok.occupied,← data.size]
  exact Finset.card_le_card ok.inside

theorem free_count (ok : Cofactors data known D) :
    (data.support \ (known ∪ D.image Nat.minFac)).card = 10-known.card-D.card := by
  rw [Finset.card_sdiff_of_subset ok.inside,ok.occupied,data.size]
  omega

theorem rough_block (ok : Cofactors data known D) (rough : ∀ d ∈ D,d.Coprime SourceChain.wheel)
    {q : ℕ} (qm : q ∈ D.image Nat.minFac) : 8193 ≤ q^data.exponent q := by
  obtain ⟨d,dm,rfl⟩ := Finset.mem_image.mp qm
  have pr := Nat.minFac_prime (ok.nontrivial d dm)
  have mem := ok.supplied d dm _ pr (Nat.minFac_dvd d)
  exact (SourceChain.prime_floor pr (Nat.minFac_dvd d) (rough d dm)).trans
    (Nat.le_self_pow (data.positive _ mem).ne' _)

end Cofactors

theorem two_balance {a h : ℕ} (data : SourceChain.Profile a h) (positive : 0 < a) :
    (∑ p ∈ data.support,(p^data.exponent p+1).factorization 2)=a+1 := by
  have off : 2 ∉ data.support := fun m => (data.prime 2 m).2 rfl
  have zero : (2^a+1).factorization 2=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro dvd
    exact (by decide : ¬2∣1) ((Nat.dvd_add_iff_right (dvd_pow_self 2 positive.ne')).mpr dvd)
  simpa [zero,off] using data.valuation_balance 2

end SourceChain.Profile

/-! The two-adic balance bounds the number and size of unrepresented odd
components. The cofactor bounds are indexed by their integer witnesses. -/
namespace SourceChain.Profile
namespace Cofactors

variable {a h : ℕ} {data : SourceChain.Profile a h} {known D : Finset ℕ}

private theorem occupied_cost (ok : Cofactors data known D) {cost : ℕ → ℕ}
    {kc dc : ℕ → ℕ} (onKnown : ∀ p ∈ known, cost p ≤ kc p)
    (onD : ∀ d ∈ D, cost d.minFac ≤ dc d) :
    (∑ p ∈ known ∪ D.image Nat.minFac,cost p) ≤
      (∑ p ∈ known,kc p) + ∑ d ∈ D,dc d := by
  rw [Finset.sum_union ok.disjoint,Finset.sum_image ok.distinct]
  exact Nat.add_le_add (Finset.sum_le_sum onKnown) (Finset.sum_le_sum onD)

theorem budget (ok : Cofactors data known D) (positive : 0<a)
    {kc dc : ℕ → ℕ} (onKnown : ∀ p ∈ known, (p^data.exponent p+1).factorization 2 ≤ kc p)
    (onD : ∀ d ∈ D, (d.minFac^data.exponent d.minFac+1).factorization 2 ≤ dc d)
    {t : ℕ} (onFree : ∀ p ∈ data.support \ (known ∪ D.image Nat.minFac),
      (p^data.exponent p+1).factorization 2 ≤ t) :
    a+1 ≤ (∑ p ∈ known,kc p) + (∑ d ∈ D,dc d) + (10-known.card-D.card)*t := by
  let cost (p : ℕ) := (p^data.exponent p+1).factorization 2
  have occupied := ok.occupied_cost (cost:=cost) onKnown onD
  have free : (∑ p ∈ data.support \ (known ∪ D.image Nat.minFac),cost p) ≤
      (10-known.card-D.card)*t := calc
    _ ≤ ∑ _p ∈ data.support \ (known ∪ D.image Nat.minFac),t := Finset.sum_le_sum onFree
    _ = _ := by simp [ok.free_count]
  have eq := Finset.sum_sdiff (f:=cost) ok.inside
  have bal : (∑ p ∈ data.support,cost p)=a+1 := data.two_balance positive
  omega

theorem full_budget (ok : Cofactors data known D) (positive : 0<a) (full : known.card+D.card=10)
    {kc dc : ℕ → ℕ} (onKnown : ∀ p ∈ known, (p^data.exponent p+1).factorization 2 ≤ kc p)
    (onD : ∀ d ∈ D, (d.minFac^data.exponent d.minFac+1).factorization 2 ≤ dc d) :
    a+1 ≤ (∑ p ∈ known,kc p) + ∑ d ∈ D,dc d := by
  have empty : data.support \ (known ∪ D.image Nat.minFac)=∅ :=
    Finset.card_eq_zero.mp (ok.free_count.trans (by omega))
  simpa using ok.budget positive onKnown onD (t:=0) (by simp [empty])

theorem free_donor (ok : Cofactors data known D) (positive : 0<a)
    {kc dc : ℕ → ℕ} (onKnown : ∀ p ∈ known, (p^data.exponent p+1).factorization 2 ≤ kc p)
    (onD : ∀ d ∈ D, (d.minFac^data.exponent d.minFac+1).factorization 2 ≤ dc d)
    {t : ℕ} (short : (∑ p ∈ known,kc p) + (∑ d ∈ D,dc d) + (10-known.card-D.card)*t < a+1) :
    ∃ p ∈ data.support \ (known ∪ D.image Nat.minFac), 2^(t+1)-1 ≤ p^data.exponent p := by
  obtain ⟨p,pm,high⟩ : ∃ p ∈ data.support \ (known ∪ D.image Nat.minFac),
      t < (p^data.exponent p+1).factorization 2 := by
    by_contra! low
    exact (Nat.not_lt_of_ge (ok.budget positive onKnown onD low)) short
  have dv := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr high
  have bound := Nat.le_of_dvd (Nat.succ_pos _) dv
  exact ⟨p,pm,by omega⟩

end Cofactors
end SourceChain.Profile

/-! Two-adic costs of named components and prime divisors of cofactors. -/
namespace SourceChain.Profile
private theorem odd_power_shift {q : ℕ} (odd : Odd q) (j : ℕ) :
    ∃ t,q^(2*j+1)+1=(q+1)*(2*t+1) := by
  obtain ⟨h,eq⟩ := odd
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+h*q^(2*j+1),?_⟩
    rw [show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    have fac : q^2=1+2*h*(q+1) := by rw [eq]; ring
    rw [fac]
    calc
      _ = (q^(2*j+1)+1)+(q+1)*(2*h*q^(2*j+1)) := by ring
      _ = _ := by rw [ht]; ring

theorem even_shift_le_one {q e : ℕ} (odd : Odd q) (ev : Even e) : (q^e+1).factorization 2≤1 := by
  obtain ⟨j,rfl⟩ := ev
  have op : Odd (q^j) := odd.pow
  have phase : q^(j+j)%4=1 := by
    rw [pow_add,Nat.mul_mod]
    have rem : (q^j)%4=1 ∨ (q^j)%4=3 := by have := Nat.odd_iff.mp op; omega
    rcases rem with h|h <;> rw [h]
  by_contra! two
  have dvd := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr (show 2≤(q^(j+j)+1).factorization 2 by omega)
  change 4∣q^(j+j)+1 at dvd
  omega

theorem shift_le {q e : ℕ} (odd : Odd q) :
    (q^e+1).factorization 2 ≤ (q+1).factorization 2 := by
  by_cases h : Odd e
  · obtain ⟨j,rfl⟩ := h
    obtain ⟨t,ht⟩ := odd_power_shift odd j
    rw [ht,Nat.factorization_mul (Nat.succ_ne_zero _) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2∣2*t+1),add_zero]
  · have up := even_shift_le_one odd (Nat.not_odd_iff_even.mp h)
    exact up.trans ((Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp (even_iff_two_dvd.mp (odd.add_odd (by decide : Odd (1:ℕ)))))

theorem square_successor_cost {q x e : ℕ} (pr : q.Prime) (odd : q≠2) (dv : q∣x^2+1) :
    (q^e+1).factorization 2≤1 := by
  let : Fact q.Prime := ⟨pr⟩
  have z := (ZMod.natCast_eq_zero_iff (x^2+1) q).mpr dv
  push_cast at z
  have phase := ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left z)
  apply (shift_le (pr.odd_of_ne_two odd)).trans
  by_contra! high
  have four : 4∣q+1 := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr high
  omega

theorem bounded_divisor_cost {q d e k : ℕ} (pr : q.Prime) (odd : q≠2) (dp : 0<d)
    (dvd : q∣d) (hi : d<2^k) : (q^e+1).factorization 2≤k := by
  apply (shift_le (pr.odd_of_ne_two odd)).trans
  have power := Nat.le_of_dvd (Nat.succ_pos q) (Nat.ordProj_dvd (q+1) 2)
  have qle := Nat.le_of_dvd dp dvd
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  change 2^(q+1).factorization 2 ≤ q+1 at power
  omega

theorem even_of_two_mod_three {a h q : ℕ} (data : SourceChain.Profile a h)
    (qm : q ∈ data.support) (other : q≠5) (phase : q%3=2) : Even (data.exponent q) := by
  have five := data.fixed 5 (by simp [pins])
  have pin : 3 ∈ pins h := by simp [pins]
  by_contra nh
  have odd := Nat.not_even_iff_odd.mp nh
  have d : 3 ∣ q^data.exponent q+1 :=
    dvd_trans (by omega : 3 ∣ q+1)
      (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow q 1)
  have cap := data.charged_at_most_one pin {q,5}
    (by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro qm five.1)
  rw [Finset.sum_insert (by simpa using other),Finset.sum_singleton,five.2,pow_one] at cap
  have pos : 0 < (q^data.exponent q+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) d
  have v : (5+1:ℕ).factorization 3=1 := by decide +kernel
  omega

end SourceChain.Profile

/-! Count and two-adic tests for arbitrary partial successor transcripts. Each
independent divisor represents one distinct prime outside the four pins. -/
namespace SourceChain.Branch

def Independent (h : ℕ) (S : List Entry) (D : Finset ℕ) : Prop :=
  (∀ d ∈ D, 1<d ∧ ¬2∣d ∧ (∃ r ∈ S,d∣r.2) ∧ ∀ p ∈ pins h,¬p∣d) ∧
    ∀ d ∈ D,∀ z ∈ D,d≠z → d.Coprime z

instance (h : ℕ) (S : List Entry) (D : Finset ℕ) : Decidable (Independent h S D) := by
  unfold Independent
  infer_instance

variable {a h : ℕ} {data : Profile a h} {S : List Entry} {D : Finset ℕ}

theorem Independent.cofactors (ind : Independent h S D) (fit : Fits data S) :
    data.Cofactors (pins h) D := by
  refine {
    known_mem := fun p pm => (data.fixed p pm).1
    nontrivial := fun d dm => (ind.1 d dm).1.ne'
    supplied := ?_
    fresh := fun d dm => (ind.1 d dm).2.2.2
    separate := ind.2 }
  intro d dm p pr dvd
  obtain ⟨r,rm,dv⟩ := (ind.1 d dm).2.2.1
  exact fit.prime_mem pr (fun eq => (ind.1 d dm).2.1 (eq ▸ dvd)) (Or.inr ⟨r,rm,dvd.trans dv⟩)

def squareSource (S : List Entry) (d : ℕ) : Bool := decide (∃ r ∈ S,
  d∣r.2 ∧ (r.2-1).sqrt^2+1=r.2)

def cost (named : List ℕ) (S : List Entry) (d : ℕ) : ℕ :=
  if squareSource S d then 1 else if d∈named then
    (if d%3=2 then 1 else (padicValNat 2 (d+1))) else d.log2+1

theorem Independent.cost_le (ind : Independent h S D) (fit : Fits data S) {named : List ℕ}
    (primes : ∀ p ∈ named,p.Prime) {d : ℕ} (dm : d∈D) :
    (d.minFac^data.exponent d.minFac+1).factorization 2 ≤ cost named S d := by
  have cert := ind.cofactors fit
  have pr := Nat.minFac_prime (cert.nontrivial d dm)
  have mem := cert.supplied d dm _ pr (Nat.minFac_dvd d)
  have odd := (data.prime _ mem).2
  unfold cost
  split
  · rename_i sq
    obtain ⟨r,_,dvd,eq⟩ := of_decide_eq_true sq
    apply Profile.square_successor_cost (x:=(r.2-1).sqrt) pr odd
    rw [eq]
    exact (Nat.minFac_dvd d).trans dvd
  · split
    · rename_i namedD
      have eq := (primes d namedD).minFac_eq
      rw [eq] at pr odd mem ⊢
      split
      · rename_i phase
        have nf : d≠5 := by rintro rfl; exact cert.fresh 5 dm 5 (by simp [pins]) dvd_rfl
        exact Profile.even_shift_le_one (pr.odd_of_ne_two odd) (data.even_of_two_mod_three mem nf phase)
      · exact Profile.shift_le (pr.odd_of_ne_two odd)
    · apply Profile.bounded_divisor_cost pr odd (by have := (ind.1 d dm).1; omega) (Nat.minFac_dvd _)
      rw [Nat.log2_eq_log_two]
      exact Nat.lt_pow_succ_log_self (by decide) _

end SourceChain.Branch

/-! Every proper subcollection of the six unfixed prime powers has strictly
smaller abundancy than the required product. Applied to a singleton this gives
the first permitted size of every remaining prime power. -/
namespace SourceChain

theorem proper_product {α : Type*} [DecidableEq α] {S T : Finset α} {b : α → ℕ} {L R : ℕ}
    (sub : T ⊆ S) (small : T.card < S.card) (lp : 0<L) (pos : ∀ q ∈ S,0<b q)
    (balance : L*(∏ q ∈ S,(b q+1)) = R*(∏ q ∈ S,b q)) :
    L*(∏ q ∈ T,(b q+1)) < R*(∏ q ∈ T,b q) := by
  let U := S \ T
  have rest : U.Nonempty := Finset.card_pos.mp (by dsimp [U]; rw [Finset.card_sdiff_of_subset sub]; omega)
  have increase : (∏ q ∈ U,b q) < ∏ q ∈ U,(b q+1) := Finset.prod_lt_prod_of_nonempty
    (fun _ m => pos _ (Finset.mem_sdiff.mp m).1) (fun _ _ => Nat.lt_succ_self _) rest
  have splitUp := Finset.prod_sdiff (f:=fun q => b q+1) sub
  have splitDown := Finset.prod_sdiff (f:=b) sub
  have eq : (L*(∏ q ∈ T,(b q+1)))*(∏ q ∈ U,(b q+1)) =
      (R*(∏ q ∈ T,b q))*(∏ q ∈ U,b q) := by
    simpa only [← splitUp,← splitDown,U,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using balance
  have up : 0<L*(∏ q ∈ T,(b q+1)) := Nat.mul_pos lp (Finset.prod_pos (fun _ _ => Nat.succ_pos _))
  have strict := Nat.mul_lt_mul_of_pos_left increase up
  rw [eq] at strict
  exact Nat.lt_of_mul_lt_mul_right strict

namespace Profile

theorem small_block_floor {a h q : ℕ} (data : Profile a h) (head : h=13 ∨ h=19 ∨ h=31)
    (qm : q ∈ data.support \ pins h) :
    (if h=13 then 65 else if h=19 then 26 else 17) ≤ q^data.exponent q := by
  let B := 2^a
  let P := 192*(h+1)
  let Q := 105*h
  let x := q^data.exponent q
  obtain ⟨six,balance⟩ := data.six_blocks head
  have sub : {q} ⊆ data.support \ pins h := Finset.singleton_subset_iff.mpr qm
  have pos (r : ℕ) (rm : r ∈ data.support \ pins h) : 0<r^data.exponent r :=
    pow_pos (data.prime r (Finset.mem_sdiff.mp rm).1).1.pos _
  have strict := proper_product sub (by rw [six]; simp) (by positivity) pos balance
  simp only [Finset.prod_singleton] at strict
  change ((B+1)*P)*(x+1)<(2*B*Q)*x at strict
  have bound : B*(P*(x+1)) < B*((2*Q)*x) := calc
    _ = (B*P)*(x+1) := by ring
    _ ≤ ((B+1)*P)*(x+1) := by gcongr; omega
    _ < (2*B*Q)*x := strict
    _ = _ := by ring
  have num := Nat.lt_of_mul_lt_mul_left bound
  change (if h=13 then 65 else if h=19 then 26 else 17) ≤ x
  dsimp [P,Q] at num
  rcases head with rfl|rfl|rfl <;> simp at num ⊢ <;> omega

end Profile
end SourceChain

/-! Upper bounds on products of (x+1)/x can be multiplied on disjoint
sets. A distinguished free component can receive a higher floor. -/
namespace SourceChain

def RatioBound (b : ℕ → ℕ) (S : Finset ℕ) (P Q : ℕ) : Prop :=
  Q*(∏ q ∈ S,(b q+1)) ≤ P*(∏ q ∈ S,b q)

namespace RatioBound
variable {b : ℕ → ℕ} {S T : Finset ℕ}

theorem floors (f : ℕ → ℕ) (lower : ∀ q ∈ S,f q≤b q) :
    RatioBound b S (∏ q ∈ S,(f q+1)) (∏ q ∈ S,f q) := by
  unfold RatioBound
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod' (fun q qm => by nlinarith only [lower q qm])

theorem uniform {k : ℕ} (lower : ∀ q ∈ S,k≤b q) :
    RatioBound b S ((k+1)^S.card) (k^S.card) := by
  simpa using floors (fun _ => k) lower

theorem combine {P Q V W : ℕ} (apart : Disjoint S T)
    (left : RatioBound b S P Q) (right : RatioBound b T V W) : RatioBound b (S∪T) (P*V) (Q*W) := by
  unfold RatioBound at *
  rw [Finset.prod_union apart,Finset.prod_union apart]
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul left right

theorem distinguished {t k q : ℕ} (qm : q∈S) (lower : ∀ p ∈ S,t≤b p) (large : k≤b q) :
    RatioBound b S (((t+1)^(S.card-1))*(k+1)) ((t^(S.card-1))*k) := by
  have except := uniform (S:=S.erase q) (fun p pm => lower p (Finset.mem_erase.mp pm).2)
  have single : RatioBound b {q} (k+1) k := by
    apply (show RatioBound b {q} ((k+1)^({q}:Finset ℕ).card) (k^({q}:Finset ℕ).card) → _ by simp)
    exact uniform (by simpa using large)
  have both := combine (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase q S)) except single
  simpa [Finset.insert_erase qm,Finset.card_erase_of_mem qm] using both

theorem inconsistent {L R P Q : ℕ} (pos : ∀ q ∈ S,0<b q)
    (eq : L*(∏ q ∈ S,(b q+1))=R*(∏ q ∈ S,b q))
    (cap : RatioBound b S P Q) (lt : L*P<R*Q) : False := by
  unfold RatioBound at cap
  have le := Nat.mul_le_mul_left L cap
  have bound : (R*Q)*(∏ q ∈ S,b q) ≤ (L*P)*(∏ q ∈ S,b q) := calc
    _ = Q*(R*(∏ q ∈ S,b q)) := by ring
    _ = L*(Q*(∏ q ∈ S,(b q+1))) := by rw [← eq]; ring
    _ ≤ _ := by simpa only [Nat.mul_assoc] using le
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right lt (Finset.prod_pos pos))) bound

end RatioBound
end SourceChain

/-! An abundance comparison on named components, independent cofactor
representatives, and the remaining free primes. -/
namespace SourceChain.Profile.Cofactors
variable {a h : ℕ} {data : Profile a h} {known D : Finset ℕ}

theorem partition (ok : data.Cofactors known D) (fixed : pins h ⊆ known) :
    ((known \ pins h) ∪ D.image Nat.minFac) ∪
      (data.support \ (known ∪ D.image Nat.minFac)) = data.support \ pins h := by
  ext p
  have inKnown (m : p∈known) := ok.known_mem m
  have inImage (m : p∈D.image Nat.minFac) := ok.inside (Finset.mem_union_right _ m)
  have notKnown (m : p∈D.image Nat.minFac) : p∉known := fun hit => Finset.disjoint_left.mp ok.disjoint hit m
  have inPins (m : p∈pins h) := fixed m
  simp only [Finset.mem_union,Finset.mem_sdiff]
  tauto

theorem cofactor_ratio (ok : data.Cofactors known D) (floor : ℕ → ℕ)
    (lower : ∀ d ∈ D, floor d ≤ d.minFac^data.exponent d.minFac) :
    RatioBound (fun p => p^data.exponent p) (D.image Nat.minFac)
      (∏ d ∈ D,(floor d+1)) (∏ d ∈ D,floor d) := by
  unfold RatioBound
  rw [Finset.prod_image ok.distinct,Finset.prod_image ok.distinct,
    ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod' (fun d dm => by nlinarith only [lower d dm])

theorem abundance (ok : data.Cofactors known D) (head : h=13 ∨ h=19 ∨ h=31) (fixed : pins h ⊆ known)
    (kf df : ℕ → ℕ) (kFloor : ∀ p ∈ known \ pins h, kf p≤p^data.exponent p)
    (dFloor : ∀ d ∈ D, df d≤d.minFac^data.exponent d.minFac) {P Q : ℕ}
    (free : RatioBound (fun p => p^data.exponent p) (data.support \ (known ∪ D.image Nat.minFac)) P Q)
    (short : ((2^a+1)*(192*(h+1)))*(((∏ p ∈ known \ pins h,(kf p+1))*(∏ d ∈ D,(df d+1)))*P) <
      (2*2^a*(105*h))*(((∏ p ∈ known \ pins h,kf p)*(∏ d ∈ D,df d))*Q)) : False := by
  have apart : Disjoint (known \ pins h) (D.image Nat.minFac) :=
    ok.disjoint.mono_left Finset.sdiff_subset
  have outside : Disjoint ((known \ pins h) ∪ D.image Nat.minFac)
      (data.support \ (known ∪ D.image Nat.minFac)) := by
    apply Finset.disjoint_left.mpr
    intro p pm fm
    apply (Finset.mem_sdiff.mp fm).2
    rcases Finset.mem_union.mp pm with k|d
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp k).1
    · exact Finset.mem_union_right _ d
  have cap := RatioBound.combine outside
    (RatioBound.combine apart (RatioBound.floors kf kFloor) (ok.cofactor_ratio df dFloor)) free
  rw [ok.partition fixed] at cap
  exact RatioBound.inconsistent
    (fun p pm => pow_pos (data.prime p (Finset.mem_sdiff.mp pm).1).1.pos _)
    (data.six_blocks head).2 cap short

end SourceChain.Profile.Cofactors

namespace SourceChain.BinaryRatio
def least (h : ℕ) : ℕ := if h=13 then 65 else if h=19 then 26 else 17
end SourceChain.BinaryRatio

/-! A path records the exact two-adic part of an odd exponent, or the value
of a prime-power block fixed by a small-block split. Both facts give lower
bounds for abundance and upper bounds for the two-adic sum. -/
namespace SourceChain.Branch

structure Path where
  levels : List Entry
  blocks : List Entry
deriving Inhabited

namespace Path

def Realizes {a h : ℕ} (P : Path) (data : Profile a h) : Prop :=
  (∀ r ∈ P.levels,r.1∈data.support ∧ ∃ t,Odd t ∧ data.exponent r.1=2^r.2*t) ∧
  (∀ r ∈ P.blocks,r.1∈data.support ∧ r.2=r.1^data.exponent r.1)

def sources (P : Path) (a h : ℕ) : List Entry :=
  initial a h ++ P.levels.map (fun r => (r.1,r.1^(2^r.2)+1)) ++
    P.blocks.map (fun r => (r.1,r.2+1))

theorem Realizes.fits {P : Path} {a h : ℕ} {data : Profile a h} (real : P.Realizes data) :
    Fits data (P.sources a h) := by
  intro r rm
  obtain (root|level)|block := (List.mem_append.mp rm).imp_left List.mem_append.mp
  · exact initial_fits data r root
  · obtain ⟨⟨p,j⟩,mem,rfl⟩ := List.mem_map.mp level
    obtain ⟨pm,t,odd,shape⟩ := real.1 _ mem
    exact (initial_fits data).on_level pm odd shape _ List.mem_cons_self
  · obtain ⟨⟨p,x⟩,mem,rfl⟩ := List.mem_map.mp block
    obtain ⟨pm,exact⟩ := real.2 _ mem
    change x=p^data.exponent p at exact
    exact ⟨Finset.mem_insert_of_mem pm,by simp [Profile.successor,(data.prime p pm).2,exact]⟩

def lower (P : Path) (h p : ℕ) : ℕ :=
  match P.blocks.lookup p with
  | some x => x
  | none =>
    match P.levels.lookup p with
    | some j => let s := 2^j; if p^s<BinaryRatio.least h then p^(s*3) else p^s
    | none => if p<BinaryRatio.least h ∨ p%3=2 then p^2 else p

def upper (P : Path) (h p : ℕ) : ℕ :=
  if p∈pins h then (padicValNat 2 (p+1)) else
  match P.blocks.lookup p with
  | some x => (padicValNat 2 (x+1))
  | none => if 0<(P.levels.lookup p).getD 0 ∨ p%3=2 then 1 else (padicValNat 2 (p+1))

private theorem lookup_mem {L : List Entry} {p x : ℕ} (found : L.lookup p=some x) : (p,x)∈L := by
  induction L with
  | nil => simp at found
  | cons r rs ih =>
    obtain ⟨k,v⟩ := r
    by_cases eq : p=k
    · subst k
      simp at found
      simp [found]
    · exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup,show (p==k)=false from beq_eq_false_iff_ne.mpr eq] using found))

theorem Realizes.lower_le {P : Path} {a h p : ℕ} {data : Profile a h} (real : P.Realizes data)
    (head : h=13 ∨ h=19 ∨ h=31) (pm : p∈data.support) (off : p∉pins h) : P.lower h p≤p^data.exponent p := by
  have lb : BinaryRatio.least h≤p^data.exponent p := data.small_block_floor head (Finset.mem_sdiff.mpr ⟨pm,off⟩)
  have pos := (data.prime p pm).1.pos
  have positive := data.positive p pm
  unfold lower
  cases b : P.blocks.lookup p with
  | some x => exact (real.2 _ (lookup_mem b)).2.le
  | none =>
    cases l : P.levels.lookup p with
    | some j =>
      obtain ⟨_,t,⟨k,odd⟩,shape⟩ := real.1 _ (lookup_mem l)
      change data.exponent p=2^j*t at shape
      change (if p^(2^j)<BinaryRatio.least h then p^(2^j*3) else p^(2^j)) ≤ _
      split
      · rename_i below
        have three : 3≤t := by
          by_contra! small
          have one : t=1 := by omega
          rw [one,mul_one] at shape
          rw [shape] at lb
          omega
        exact Nat.pow_le_pow_right pos (shape ▸ Nat.mul_le_mul_left (2^j) three)
      · exact Nat.pow_le_pow_right pos (shape ▸ Nat.le_mul_of_pos_right _ (by omega))
    | none =>
      change (if p<BinaryRatio.least h ∨ p%3=2 then p^2 else p) ≤ _
      split
      · rename_i reason
        apply Nat.pow_le_pow_right pos
        by_contra! low
        have one : data.exponent p=1 := by omega
        rw [one,pow_one] at lb
        rcases reason with small|two
        · omega
        · have even := data.even_of_two_mod_three pm (by rintro rfl; exact off (by simp [pins])) two
          rw [one] at even
          exact (by decide : ¬Even (1:ℕ)) even
      · exact Nat.le_self_pow positive.ne' _

theorem Realizes.cost_le {P : Path} {a h p : ℕ} {data : Profile a h} (real : P.Realizes data)
    (pm : p∈data.support) : (p^data.exponent p+1).factorization 2 ≤ P.upper h p := by
  obtain ⟨pr,ne⟩ := data.prime p pm
  unfold upper
  split
  · rename_i pin
    rw [(data.fixed p pin).2,pow_one,Nat.factorization_def _ Nat.prime_two]
  · rename_i off
    cases b : P.blocks.lookup p with
    | some x =>
      change _ ≤ (x+1).factorization 2
      rw [show x=p^data.exponent p from (real.2 _ (lookup_mem b)).2]
    | none =>
      change _ ≤ (if 0<(P.levels.lookup p).getD 0 ∨ p%3=2 then 1 else (p+1).factorization 2)
      split
      · rename_i reason
        apply Profile.even_shift_le_one (pr.odd_of_ne_two ne)
        rcases reason with level|mod3
        · cases hit : P.levels.lookup p with
          | none => simp [hit] at level
          | some j =>
            simp only [hit,Option.getD_some] at level
            obtain ⟨_,t,_,shape⟩ := real.1 _ (lookup_mem hit)
            change data.exponent p=2^j*t at shape
            rw [shape]
            exact (even_iff_two_dvd.mpr (dvd_pow_self 2 level.ne')).mul_right _
        · exact data.even_of_two_mod_three pm (by rintro rfl; exact off (by simp [pins])) mod3
      · exact Profile.shift_le (pr.odd_of_ne_two ne)

end Path
end SourceChain.Branch

/-! Named and anonymous divisors attached to a search node. All support
and coprimality assertions are checked against the partial successor list. -/
namespace SourceChain.Branch

structure Frame where
  known : List ℕ
  anonymous : List ℕ
deriving Inhabited

namespace Frame
abbrev K (F : Frame) : Finset ℕ := F.known.toFinset
abbrev D (F : Frame) : Finset ℕ := F.anonymous.toFinset

def Valid (F : Frame) (named : List ℕ) (h : ℕ) (S : List Entry) : Prop :=
  pins h ⊆ F.K ∧
  (∀ p ∈ F.K,p∈named ∧ p≠2 ∧ (p∈pins h ∨ ∃ r ∈ S,r.1=p ∨ p∣r.2)) ∧
  Independent h S F.D ∧ ∀ d ∈ F.D, ∀ p ∈ F.K,¬p∣d

instance (F : Frame) (named : List ℕ) (h : ℕ) (S : List Entry) : Decidable (F.Valid named h S) := by
  unfold Valid
  infer_instance

variable {a h : ℕ} {data : Profile a h} {P : Path} {F : Frame} {named : List ℕ}
variable (primes : ∀ p ∈ named,p.Prime)
include primes

theorem Valid.cofactors {S : List Entry} (valid : F.Valid named h S) (fit : Fits data S) :
    data.Cofactors F.K F.D := by
  have aux := valid.2.2.1.cofactors fit
  refine ⟨?_,aux.nontrivial,aux.supplied,aux.separate,valid.2.2.2⟩
  intro p pm
  obtain ⟨namedP,odd,pin|⟨r,rm,source|divisor⟩⟩ := valid.2.1 p pm
  · exact (data.fixed p pin).1
  · have member := (fit r rm).1
    rw [source] at member
    exact (Finset.mem_insert.mp member).resolve_left odd
  · exact fit.prime_mem (primes p namedP) odd (Or.inr ⟨r,rm,divisor⟩)

def total (F : Frame) (P : Path) (a h : ℕ) : ℕ :=
  (∑ p ∈ F.K,P.upper h p) + ∑ d ∈ F.D,cost [] (P.sources a h) d

def free (F : Frame) : ℕ := 10-F.K.card-F.D.card

theorem count_or_budget (real : P.Realizes data) (valid : F.Valid named h (P.sources a h)) (positive : 0<a)
    (bad : 10<F.K.card+F.D.card ∨ (F.K.card+F.D.card=10 ∧ F.total P a h<a+1)) : False := by
  have cert := valid.cofactors primes real.fits
  rcases bad with tooMany|⟨full,small⟩
  · exact (Nat.not_lt_of_ge cert.capacity) tooMany
  · have cap := cert.full_budget positive full (fun p pm => real.cost_le (cert.known_mem pm))
      (fun d dm => valid.2.2.1.cost_le real.fits (named:=[]) (by simp) dm)
    exact (Nat.not_lt_of_ge cap) small

theorem donor (real : P.Realizes data) (valid : F.Valid named h (P.sources a h)) (positive : 0<a)
    {t : ℕ} (short : F.total P a h+F.free*t<a+1) :
    ∃ p ∈ data.support \ (F.K ∪ F.D.image Nat.minFac),2^(t+1)-1≤p^data.exponent p := by
  have cert := valid.cofactors primes real.fits
  exact cert.free_donor positive (fun p pm => real.cost_le (cert.known_mem pm))
    (fun d dm => valid.2.2.1.cost_le real.fits (named:=[]) (by simp) dm) short

end Frame
end SourceChain.Branch

/-! The general abundance test forces an unrepresented block below a cut.
A successful minimum-cut test is therefore a terminal contradiction. -/
namespace SourceChain.Branch.Frame

def freeProducts (m cut : ℕ) : Option ℕ → ℕ × ℕ
  | none => ((cut+1)^m,cut^m)
  | some t =>
    let b := max cut (2^(t+1)-1)
    ((cut+1)^(m-1)*(b+1),cut^(m-1)*b)

def donorEnough (m used a : ℕ) : Option ℕ → Prop
  | none => True
  | some t => used+m*t<a+1

instance (m used a : ℕ) (t : Option ℕ) : Decidable (donorEnough m used a t) := by
  cases t <;> unfold donorEnough <;> infer_instance

def ratio (F : Frame) (P : Path) (a h cut : ℕ) (t : Option ℕ) : Prop :=
  let frac := freeProducts F.free cut t
  let K := F.K \ pins h
  (2^a+1)*(192*(h+1))*(((∏ p ∈ K,(P.lower h p+1))*8194^F.D.card)*frac.1) <
    2*2^a*(105*h)*(((∏ p ∈ K,P.lower h p)*8193^F.D.card)*frac.2)

instance (F : Frame) (P : Path) (a h cut : ℕ) (t : Option ℕ) : Decidable (ratio F P a h cut t) := by
  unfold ratio
  infer_instance

variable {a h cut : ℕ} {data : Profile a h} {P : Path} {F : Frame} {named : List ℕ} {t : Option ℕ}

theorem below (primes : ∀ p ∈ named,p.Prime) (real : P.Realizes data) (head : h=13 ∨ h=19 ∨ h=31) (positive : 0<a)
    (valid : F.Valid named h (P.sources a h)) (rough : ∀ d ∈ F.D,d.Coprime wheel)
    (enough : donorEnough F.free (F.total P a h) a t) (short : F.ratio P a h cut t) :
    ∃ p ∈ data.support \ (F.K ∪ F.D.image Nat.minFac),p^data.exponent p<cut := by
  by_contra! lower
  have cert := valid.cofactors primes real.fits
  let U := data.support \ (F.K ∪ F.D.image Nat.minFac)
  have card : U.card=F.free := cert.free_count
  have rest : RatioBound (fun p => p^data.exponent p) U (freeProducts F.free cut t).1
      (freeProducts F.free cut t).2 := by
    cases t with
    | none =>
      have bound := RatioBound.uniform (S:=U) lower
      simpa only [freeProducts,card] using bound
    | some k =>
      obtain ⟨q,qm,big⟩ := donor primes real valid positive (t:=k) enough
      have bound := RatioBound.distinguished (S:=U) qm lower (max_le (lower q qm) big)
      simpa only [freeProducts,card] using bound
  apply cert.abundance head valid.1 (P.lower h) (fun _ => 8193)
    (fun p pm => real.lower_le head (cert.known_mem (Finset.mem_sdiff.mp pm).1) (Finset.mem_sdiff.mp pm).2)
    (fun d dm => cert.rough_block rough (Finset.mem_image_of_mem Nat.minFac dm)) rest
  simpa [ratio] using short

theorem terminal (primes : ∀ p ∈ named,p.Prime) (real : P.Realizes data) (head : h=13 ∨ h=19 ∨ h=31) (positive : 0<a)
    (valid : F.Valid named h (P.sources a h)) (rough : ∀ d ∈ F.D,d.Coprime wheel)
    (enough : donorEnough F.free (F.total P a h) a t) (short : F.ratio P a h (BinaryRatio.least h) t) : False := by
  obtain ⟨p,pm,small⟩ := below primes real head positive valid rough enough short
  obtain ⟨mem,off⟩ := Finset.mem_sdiff.mp pm
  have notPin : p∉pins h := fun pin => off (Finset.mem_union_left _ (valid.1 pin))
  exact (Nat.not_lt_of_ge (data.small_block_floor head (Finset.mem_sdiff.mpr ⟨mem,notPin⟩))) small

end SourceChain.Branch.Frame

/-! Extend a branch with one dyadic exponent or one exact prime-power block.
A proper subset of the six blocks must have a strictly smaller abundance. -/
namespace SourceChain.Branch.Path
variable {a h : ℕ} {data : Profile a h} {P : Path}

def withLevel (P : Path) (p j : ℕ) : Path := ⟨(p,j)::P.levels,P.blocks⟩
def withBlock (P : Path) (p x : ℕ) : Path := ⟨P.levels,(p,x)::P.blocks⟩

theorem Realizes.add_level (real : P.Realizes data) {p j t : ℕ} (mem : p∈data.support)
    (odd : Odd t) (shape : data.exponent p=2^j*t) : (P.withLevel p j).Realizes data := by
  refine ⟨?_,real.2⟩
  intro r rm
  rcases List.mem_cons.mp rm with rfl|old
  · exact ⟨mem,t,odd,shape⟩
  · exact real.1 r old

theorem Realizes.add_block (real : P.Realizes data) {p x : ℕ} (mem : p∈data.support)
    (exactBlock : x=p^data.exponent p) : (P.withBlock p x).Realizes data := by
  refine ⟨real.1,?_⟩
  intro r rm
  rcases List.mem_cons.mp rm with rfl|old
  · exact ⟨mem,exactBlock⟩
  · exact real.2 r old

def excess (P : Path) (a h : ℕ) : Bool :=
  let B := P.blocks.toFinset
  decide (B.card<6 ∧ (∀ r ∈ B,r.1∉pins h) ∧
    2*2^a*(105*h)*(∏ r ∈ B,r.2) ≤ (2^a+1)*(192*(h+1))*(∏ r ∈ B,(r.2+1)))

theorem Realizes.excess_false (real : P.Realizes data) (head : h=13 ∨ h=19 ∨ h=31)
    (bad : P.excess a h=true) : False := by
  obtain ⟨short,off,tooHigh⟩ := of_decide_eq_true bad
  let B := P.blocks.toFinset
  let T := B.image Prod.fst
  have fixed (r : Entry) (rm : r∈B) := real.2 r (List.mem_toFinset.mp rm)
  have inj : Set.InjOn (fun r : Entry => r.1) (B : Set Entry) := by
    rintro ⟨p,x⟩ px ⟨q,y⟩ qy eq
    change p=q at eq
    subst q
    exact Prod.ext rfl ((fixed _ px).2.trans (fixed _ qy).2.symm)
  have sub : T ⊆ data.support \ pins h := by
    intro p pm
    obtain ⟨r,rm,rfl⟩ := Finset.mem_image.mp pm
    exact Finset.mem_sdiff.mpr ⟨(fixed _ rm).1,off r rm⟩
  have bal := data.six_blocks head
  have few : T.card < (data.support \ pins h).card := by
    rw [bal.1,Finset.card_image_of_injOn inj]
    exact short
  have small := proper_product sub few (by positivity)
    (fun p pm => pow_pos (data.prime p (Finset.mem_sdiff.mp pm).1).1.pos _) bal.2
  change _*(∏ p ∈ B.image Prod.fst,(p^data.exponent p+1)) <
    _*(∏ p ∈ B.image Prod.fst,p^data.exponent p) at small
  rw [Finset.prod_image inj,Finset.prod_image inj] at small
  have up : (∏ r ∈ B,(r.1^data.exponent r.1+1))=∏ r ∈ B,(r.2+1) :=
    Finset.prod_congr rfl (fun r rm => congrArg (·+1) (fixed r rm).2.symm)
  have down : (∏ r ∈ B,r.1^data.exponent r.1)=∏ r ∈ B,r.2 :=
    Finset.prod_congr rfl (fun r rm => (fixed r rm).2.symm)
  rw [up,down] at small
  exact (Nat.not_le_of_gt small) tooHigh

end SourceChain.Branch.Path

/-! A bounded-depth verifier for trees that branch solely on dyadic exponents.
Every accepting path ends in a proved counting, valuation or abundance contradiction. -/
namespace SourceChain.Branch

inductive LevelTree where
  | spent
  | count (frame : Frame)
  | abundance (frame : Frame) (donor : Option ℕ)
  | excess
  | levels (p : ℕ) (children : List (ℕ × LevelTree))
deriving Inhabited

def levelCheck {α : Type} (P : Path) (a h p : ℕ) (children : List (ℕ × α))
    (pass : Path → α → Bool) : Bool :=
  (List.range 9).all (fun j =>
    let next := P.withLevel p j
    decide (2^494≤p^(2^j) ∨ (j=0 ∧ p%3=2)) ||
      spent h (next.sources a h) ||
      match children.lookup j with | none => false | some child => pass next child)

def forced (named : List ℕ) (P : Path) (a h p : ℕ) : Bool :=
  decide (p∈named ∧ p≠2 ∧ p≠5 ∧ (p∈pins h ∨ ∃ r ∈ P.sources a h,p∣r.2))

def levelTreeCheck (named : List ℕ) (a h : ℕ) : ℕ → Path → LevelTree → Bool
  | 0,_,_ => false
  | fuel+1,P,tree =>
    let S := P.sources a h
    match tree with
    | .spent => spent h S
    | .excess => P.excess a h
    | .count F => decide (F.Valid named h S ∧
        (10<F.K.card+F.D.card ∨ (F.K.card+F.D.card=10 ∧ F.total P a h<a+1)))
    | .abundance F t => decide (F.Valid named h S ∧ (∀ d ∈ F.D,d.Coprime wheel) ∧
        Frame.donorEnough F.free (F.total P a h) a t ∧ F.ratio P a h (BinaryRatio.least h) t)
    | .levels p children => forced named P a h p && levelCheck P a h p children (levelTreeCheck named a h fuel)

theorem levelCheck_sound {α : Type} {named : List ℕ} (primes : ∀ q ∈ named,q.Prime)
    {a h p : ℕ} {data : Profile a h} {P : Path} (real : P.Realizes data)
    {children : List (ℕ × α)} {pass : Path → α → Bool}
    (ih : ∀ U c,U.Realizes data → pass U c=true → False)
    (f : forced named P a h p=true) (run : levelCheck P a h p children pass=true) : False := by
  obtain ⟨name,odd,other,hit⟩ := of_decide_eq_true f
  have pr := primes p name
  have mem := real.fits.prime_mem pr odd hit
  obtain ⟨j,small,t,ot,shape,bound,_⟩ := dyadic_alternatives pr (data.positive p mem) (data.bounded p mem)
  have test := List.all_eq_true.mp run j (List.mem_range.mpr small)
  have next := real.add_level mem ot shape
  obtain (skip|excess)|found := (Bool.or_eq_true_iff.mp test).imp_left Bool.or_eq_true_iff.mp
  · obtain huge|⟨rfl,two⟩ := of_decide_eq_true skip
    · omega
    · have even := data.even_of_two_mod_three mem other two
      simp only [pow_zero,one_mul] at shape
      exact (Nat.not_even_iff_odd.mpr ot) (shape ▸ even)
  · exact next.fits.spent_false excess
  · cases key : children.lookup j with
    | none => simp [key] at found
    | some c => exact ih _ c next (by simpa [key] using found)

theorem levelTree_sound {named : List ℕ} (primes : ∀ q ∈ named,q.Prime) {a h : ℕ}
    (data : Profile a h) (head : h=13 ∨ h=19 ∨ h=31) (positive : 0<a) (fuel : ℕ) :
    ∀ P tree,P.Realizes data → levelTreeCheck named a h fuel P tree=true → False := by
  induction fuel with
  | zero => simp [levelTreeCheck]
  | succ fuel ih =>
    intro P tree real result
    cases tree with
    | spent => exact real.fits.spent_false result
    | excess => exact real.excess_false head result
    | count F =>
      obtain ⟨valid,bad⟩ := of_decide_eq_true result
      exact Frame.count_or_budget primes real valid positive bad
    | abundance F t =>
      obtain ⟨valid,rough,enough,short⟩ := of_decide_eq_true result
      exact Frame.terminal primes real head positive valid rough enough short
    | levels p cs =>
      obtain ⟨hit,run⟩ := Bool.and_eq_true_iff.mp result
      exact levelCheck_sound primes real ih hit run

theorem root_excludes {named : List ℕ} (primes : ∀ q ∈ named,q.Prime) {a h : ℕ} (data : Profile a h)
    (head : h=13 ∨ h=19 ∨ h=31) (positive : 0<a) (fuel : ℕ) (tree : LevelTree)
    (ok : levelTreeCheck named a h fuel ⟨[],[]⟩ tree=true) : False :=
  levelTree_sound primes data head positive fuel _ tree (by simp [Path.Realizes]) ok

end SourceChain.Branch

/-! If the abundance test forces a free prime power below a finite cut, its
least prime factor recovers the unique source key for the corresponding child. -/
namespace SourceChain.Branch

def smallCandidate (F : Frame) (h x : ℕ) : Bool := decide (BinaryRatio.least h≤x ∧
  x.minFac≠2 ∧ x.minFac∉F.K ∧ x.minFac^(x.factorization x.minFac)=x)

def smallCheck {α : Type} (named : List ℕ) (P : Path) (a h : ℕ) (F : Frame)
    (t : Option ℕ) (cut : ℕ) (children : List (ℕ × α)) (pass : Path → α → Bool) : Bool :=
  decide (F.Valid named h (P.sources a h) ∧ (∀ d ∈ F.D,d.Coprime wheel) ∧
    Frame.donorEnough F.free (F.total P a h) a t ∧ F.ratio P a h cut t) &&
    (List.range cut).all (fun x =>
      let next := P.withBlock x.minFac x
      !(smallCandidate F h x) || spent h (next.sources a h) ||
        match children.lookup x with | none => false | some child => pass next child)

theorem smallCheck_sound {α : Type} {named : List ℕ} (primes : ∀ q ∈ named,q.Prime)
    {a h cut : ℕ} {data : Profile a h} {P : Path} (real : P.Realizes data) (head : h=13 ∨ h=19 ∨ h=31)
    (positive : 0<a) {F : Frame} {t : Option ℕ} {children : List (ℕ × α)} {pass : Path → α → Bool}
    (ih : ∀ U c,U.Realizes data → pass U c=true → False)
    (result : smallCheck named P a h F t cut children pass=true) : False := by
  obtain ⟨first,all⟩ := Bool.and_eq_true_iff.mp result
  obtain ⟨valid,rough,enough,short⟩ := of_decide_eq_true first
  obtain ⟨p,pm,below⟩ := Frame.below primes real head positive valid rough enough short
  obtain ⟨mem,off⟩ := Finset.mem_sdiff.mp pm
  let x := p^data.exponent p
  have pr := (data.prime p mem).1
  have odd := (data.prime p mem).2
  have mf : x.minFac=p := pr.pow_minFac (data.positive p mem).ne'
  have outside : p∉F.K := fun m => off (Finset.mem_union_left _ m)
  have notPin : p∉pins h := fun m => outside (valid.1 m)
  have lb := data.small_block_floor head (Finset.mem_sdiff.mpr ⟨mem,notPin⟩)
  have candidate : smallCandidate F h x=true := by
    apply decide_eq_true
    rw [mf]
    exact ⟨lb,odd,outside,by rw [show x.factorization p=data.exponent p from Nat.factorization_pow_self pr]⟩
  have test := List.all_eq_true.mp all x (List.mem_range.mpr below)
  have next : (P.withBlock x.minFac x).Realizes data := mf ▸ real.add_block mem (x:=x) rfl
  obtain (skip|paid)|found := (Bool.or_eq_true_iff.mp test).imp_left Bool.or_eq_true_iff.mp
  · simp [candidate] at skip
  · exact next.fits.spent_false paid
  · cases key : children.lookup x with
    | none => simp [key] at found
    | some child => exact ih _ child next (by simpa [key] using found)

end SourceChain.Branch

/-! A finite-depth kernel evaluator for mixed dyadic and small-block trees. -/
namespace SourceChain.Branch
inductive Tree where
  | closed (proof : LevelTree)
  | levels (p : ℕ) (children : List (ℕ × Tree))
  | small (F : Frame) (t : Option ℕ) (cut : ℕ) (children : List (ℕ × Tree))
deriving Inhabited

def treeCheck (named : List ℕ) (a h : ℕ) : ℕ → Path → Tree → Bool
  | 0,_,_ => false
  | fuel+1,P,tree =>
    match tree with
    | .closed e => levelTreeCheck named a h 7 P e
    | .levels p cs => forced named P a h p && levelCheck P a h p cs (treeCheck named a h fuel)
    | .small F t cut cs => smallCheck named P a h F t cut cs (treeCheck named a h fuel)

theorem tree_sound {named : List ℕ} (primes : ∀ q ∈ named,q.Prime) {a h : ℕ} (data : Profile a h)
    (head : h=13 ∨ h=19 ∨ h=31) (positive : 0<a) (fuel : ℕ) :
    ∀ P tree,P.Realizes data → treeCheck named a h fuel P tree=true → False := by
  induction fuel with
  | zero => simp [treeCheck]
  | succ fuel ih =>
    intro P tree real ok
    cases tree with
    | closed e => exact levelTree_sound primes data head positive 7 P e real ok
    | levels p cs =>
      obtain ⟨f,test⟩ := Bool.and_eq_true_iff.mp ok
      exact levelCheck_sound primes real ih f test
    | small F t cut cs => exact smallCheck_sound primes real head positive ih ok

theorem mixed_excludes {named : List ℕ} (primes : ∀ q ∈ named,q.Prime) {a h : ℕ} (data : Profile a h)
    (head : h=13 ∨ h=19 ∨ h=31) (positive : 0<a) (tree : Tree) (ok : treeCheck named a h 7 ⟨[],[]⟩ tree=true) : False :=
  tree_sound primes data head positive 7 _ tree (by simp [Path.Realizes]) ok

end SourceChain.Branch

namespace SourceChain.Lucas

def rows0 : List Row := [
⟨30133,5,[2,2,3,3,3,3,3,31]⟩,
⟨30241,11,[2,2,2,2,2,3,3,3,5,7]⟩,
⟨30269,3,[2,2,7,23,47]⟩,
⟨30341,2,[2,2,5,37,41]⟩,
⟨30553,5,[2,2,2,3,19,67]⟩,
⟨30757,5,[2,2,3,11,233]⟩,
⟨30841,7,[2,2,2,3,5,257]⟩,
⟨31153,10,[2,2,2,2,3,11,59]⟩,
⟨31249,23,[2,2,2,2,3,3,7,31]⟩,
⟨31393,5,[2,2,2,2,2,3,3,109]⟩,
⟨31541,3,[2,2,5,19,83]⟩,
⟨32603,2,[2,16301]⟩,
⟨33053,2,[2,2,8263]⟩,
⟨33521,6,[2,2,2,2,5,419]⟩,
⟨33997,2,[2,2,3,2833]⟩,
⟨34283,2,[2,61,281]⟩,
⟨34913,3,[2,2,2,2,2,1091]⟩,
⟨35327,5,[2,17,1039]⟩,
⟨35617,11,[2,2,2,2,2,3,7,53]⟩,
⟨35933,2,[2,2,13,691]⟩,
⟨36161,3,[2,2,2,2,2,2,5,113]⟩,
⟨36913,5,[2,2,2,2,3,769]⟩,
⟨37201,7,[2,2,2,2,3,5,5,31]⟩,
⟨37853,2,[2,2,9463]⟩]
def primes0 := rows0.map Row.p ++ smallPrimes
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes0_prime : ∀ q ∈ primes0,q.Prime := extend rows0 smallPrimes_prime (by decide +kernel)

def rows1 : List Row := [
⟨38737,5,[2,2,2,2,3,3,269]⟩,
⟨38749,2,[2,2,3,3229]⟩,
⟨38767,5,[2,3,7,13,71]⟩,
⟨38803,5,[2,3,29,223]⟩,
⟨39079,3,[2,3,3,13,167]⟩,
⟨39367,3,[2,3,3,3,3,3,3,3,3,3]⟩,
⟨40559,7,[2,7,2897]⟩,
⟨40763,2,[2,89,229]⟩,
⟨41201,3,[2,2,2,2,5,5,103]⟩,
⟨41231,7,[2,5,7,19,31]⟩,
⟨41761,19,[2,2,2,2,2,3,3,5,29]⟩,
⟨42373,5,[2,2,3,3,11,107]⟩,
⟨42641,3,[2,2,2,2,5,13,41]⟩,
⟨42667,7,[2,3,13,547]⟩,
⟨42697,5,[2,2,2,3,3,593]⟩,
⟨42841,23,[2,2,2,3,3,5,7,17]⟩,
⟨43133,2,[2,2,41,263]⟩,
⟨44449,13,[2,2,2,2,2,3,463]⟩,
⟨45697,10,[2,2,2,2,2,2,2,3,7,17]⟩,
⟨46049,3,[2,2,2,2,2,1439]⟩,
⟨46679,17,[2,23339]⟩,
⟨46811,2,[2,5,31,151]⟩,
⟨46889,3,[2,2,2,5861]⟩,
⟨46957,5,[2,2,3,7,13,43]⟩]
def primes1 := rows1.map Row.p ++ primes0
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes1_prime : ∀ q ∈ primes1,q.Prime := extend rows1 primes0_prime (by decide +kernel)

def rows2 : List Row := [
⟨47143,6,[2,3,3,3,3,3,97]⟩,
⟨47189,2,[2,2,47,251]⟩,
⟨47521,17,[2,2,2,2,2,3,3,3,5,11]⟩,
⟨48679,3,[2,3,7,19,61]⟩,
⟨49477,11,[2,2,3,7,19,31]⟩,
⟨49481,3,[2,2,2,5,1237]⟩,
⟨49529,3,[2,2,2,41,151]⟩,
⟨49681,17,[2,2,2,2,3,3,3,5,23]⟩,
⟨50177,3,[2,2,2,2,2,2,2,2,2,2,7,7]⟩,
⟨50789,2,[2,2,12697]⟩,
⟨51481,17,[2,2,2,3,3,5,11,13]⟩,
⟨51487,3,[2,3,8581]⟩,
⟨51503,5,[2,11,2341]⟩,
⟨51521,3,[2,2,2,2,2,2,5,7,23]⟩,
⟨52009,17,[2,2,2,3,11,197]⟩,
⟨52673,3,[2,2,2,2,2,2,823]⟩,
⟨52757,2,[2,2,11,11,109]⟩,
⟨52879,3,[2,3,7,1259]⟩,
⟨52999,3,[2,3,11,11,73]⟩,
⟨53881,31,[2,2,2,3,5,449]⟩,
⟨53951,7,[2,5,5,13,83]⟩,
⟨54001,11,[2,2,2,2,3,3,3,5,5,5]⟩,
⟨54721,11,[2,2,2,2,2,2,3,3,5,19]⟩,
⟨55609,13,[2,2,2,3,7,331]⟩]
def primes2 := rows2.map Row.p ++ primes1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes2_prime : ∀ q ∈ primes2,q.Prime := extend rows2 primes1_prime (by decide +kernel)

def rows3 : List Row := [
⟨56101,7,[2,2,3,5,5,11,17]⟩,
⟨57149,2,[2,2,7,13,157]⟩,
⟨57487,6,[2,3,11,13,67]⟩,
⟨57899,2,[2,28949]⟩,
⟨58309,6,[2,2,3,43,113]⟩,
⟨58789,2,[2,2,3,3,23,71]⟩,
⟨59393,5,[2,2,2,2,2,2,2,2,2,2,2,29]⟩,
⟨59797,2,[2,2,3,3,11,151]⟩,
⟨60251,6,[2,5,5,5,241]⟩,
⟨61681,29,[2,2,2,2,3,5,257]⟩,
⟨63439,3,[2,3,97,109]⟩,
⟨63473,3,[2,2,2,2,3967]⟩,
⟨63901,7,[2,2,3,3,5,5,71]⟩,
⟨63913,13,[2,2,2,3,2663]⟩,
⟨65309,2,[2,2,29,563]⟩,
⟨65423,5,[2,7,4673]⟩,
⟨65537,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩,
⟨65831,31,[2,5,29,227]⟩,
⟨66037,2,[2,2,3,5503]⟩,
⟨66791,7,[2,5,6679]⟩,
⟨67411,2,[2,3,3,5,7,107]⟩,
⟨67741,6,[2,2,3,5,1129]⟩,
⟨68473,10,[2,2,2,3,3,3,317]⟩,
⟨68567,5,[2,34283]⟩]
def primes3 := rows3.map Row.p ++ primes2
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes3_prime : ∀ q ∈ primes3,q.Prime := extend rows3 primes2_prime (by decide +kernel)

def rows4 : List Row := [
⟨69029,2,[2,2,17257]⟩,
⟨69467,2,[2,47,739]⟩,
⟨70313,3,[2,2,2,11,17,47]⟩,
⟨70621,6,[2,2,3,5,11,107]⟩,
⟨71867,2,[2,35933]⟩,
⟨74713,10,[2,2,2,3,11,283]⟩,
⟨75041,3,[2,2,2,2,2,5,7,67]⟩,
⟨75541,2,[2,2,3,5,1259]⟩,
⟨75707,2,[2,37853]⟩,
⟨76511,7,[2,5,7,1093]⟩,
⟨77359,3,[2,3,12893]⟩,
⟨77513,3,[2,2,2,9689]⟩,
⟨77551,6,[2,3,5,5,11,47]⟩,
⟨78941,2,[2,2,5,3947]⟩,
⟨79973,2,[2,2,19993]⟩,
⟨80513,3,[2,2,2,2,2,2,2,17,37]⟩,
⟨80897,3,[2,2,2,2,2,2,2,2,2,2,79]⟩,
⟨82129,13,[2,2,2,2,3,29,59]⟩,
⟨83761,11,[2,2,2,2,3,5,349]⟩,
⟨84961,11,[2,2,2,2,2,3,3,5,59]⟩,
⟨85061,2,[2,2,5,4253]⟩,
⟨85607,5,[2,23,1861]⟩,
⟨85837,2,[2,2,3,23,311]⟩,
⟨86201,3,[2,2,2,5,5,431]⟩]
def primes4 := rows4.map Row.p ++ primes3
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes4_prime : ∀ q ∈ primes4,q.Prime := extend rows4 primes3_prime (by decide +kernel)

def rows5 : List Row := [
⟨86923,2,[2,3,3,11,439]⟩,
⟨87421,6,[2,2,3,5,31,47]⟩,
⟨87509,2,[2,2,131,167]⟩,
⟨87959,7,[2,13,17,199]⟩,
⟨90289,23,[2,2,2,2,3,3,3,11,19]⟩,
⟨90971,2,[2,5,11,827]⟩,
⟨91961,15,[2,2,2,5,11,11,19]⟩,
⟨92353,5,[2,2,2,2,2,2,3,13,37]⟩,
⟨94379,2,[2,47189]⟩,
⟨94849,7,[2,2,2,2,2,2,2,3,13,19]⟩,
⟨96001,7,[2,2,2,2,2,2,2,2,3,5,5,5]⟩,
⟨97171,10,[2,3,5,41,79]⟩,
⟨97967,5,[2,11,61,73]⟩,
⟨100297,13,[2,2,2,3,3,7,199]⟩,
⟨101399,7,[2,11,11,419]⟩,
⟨101653,5,[2,2,3,43,197]⟩,
⟨101863,3,[2,3,3,5659]⟩,
⟨101921,11,[2,2,2,2,2,5,7,7,13]⟩,
⟨106739,2,[2,83,643]⟩,
⟨106747,2,[2,3,17791]⟩,
⟨107449,7,[2,2,2,3,11,11,37]⟩,
⟨107843,2,[2,7,7703]⟩,
⟨107903,5,[2,53951]⟩,
⟨108461,2,[2,2,5,11,17,29]⟩]
def primes5 := rows5.map Row.p ++ primes4
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes5_prime : ∀ q ∈ primes5,q.Prime := extend rows5 primes4_prime (by decide +kernel)

def rows6 : List Row := [
⟨109097,3,[2,2,2,13,1049]⟩,
⟨109121,3,[2,2,2,2,2,2,5,11,31]⟩,
⟨109441,14,[2,2,2,2,2,2,2,3,3,5,19]⟩,
⟨109717,5,[2,2,3,41,223]⟩,
⟨110567,5,[2,59,937]⟩,
⟨111641,3,[2,2,2,5,2791]⟩,
⟨115903,3,[2,3,3,47,137]⟩,
⟨119101,10,[2,2,3,5,5,397]⟩,
⟨123121,17,[2,2,2,2,3,3,3,3,5,19]⟩,
⟨123601,17,[2,2,2,2,3,5,5,103]⟩,
⟨123719,7,[2,7,8837]⟩,
⟨123911,7,[2,5,12391]⟩,
⟨126097,5,[2,2,2,2,3,37,71]⟩,
⟨127031,7,[2,5,12703]⟩,
⟨127549,2,[2,2,3,3,3,1181]⟩,
⟨127681,13,[2,2,2,2,2,2,3,5,7,19]⟩,
⟨128657,6,[2,2,2,2,11,17,43]⟩,
⟨129001,7,[2,2,2,3,5,5,5,43]⟩,
⟨130267,5,[2,3,3,7237]⟩,
⟨131101,17,[2,2,3,5,5,19,23]⟩,
⟨131617,7,[2,2,2,2,2,3,3,457]⟩,
⟨132661,6,[2,2,3,3,5,11,67]⟩,
⟨133271,13,[2,5,13327]⟩,
⟨133379,2,[2,7,7,1361]⟩]
def primes6 := rows6.map Row.p ++ primes5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes6_prime : ∀ q ∈ primes6,q.Prime := extend rows6 primes5_prime (by decide +kernel)

def rows7 : List Row := [
⟨136273,5,[2,2,2,2,3,17,167]⟩,
⟨137089,11,[2,2,2,2,2,2,2,3,3,7,17]⟩,
⟨140449,17,[2,2,2,2,2,3,7,11,19]⟩,
⟨140627,2,[2,70313]⟩,
⟨147293,2,[2,2,23,1601]⟩,
⟨148471,3,[2,3,5,7,7,101]⟩,
⟨148721,6,[2,2,2,2,5,11,13,13]⟩,
⟨148961,3,[2,2,2,2,2,5,7,7,19]⟩,
⟨148997,3,[2,2,193,193]⟩,
⟨151681,11,[2,2,2,2,2,2,2,3,5,79]⟩,
⟨152203,3,[2,3,25367]⟩,
⟨155027,2,[2,77513]⟩,
⟨157639,3,[2,3,13,43,47]⟩,
⟨157649,3,[2,2,2,2,59,167]⟩,
⟨159209,3,[2,2,2,7,2843]⟩,
⟨160969,11,[2,2,2,3,19,353]⟩,
⟨165553,5,[2,2,2,2,3,3449]⟩,
⟨166571,2,[2,5,16657]⟩,
⟨167249,3,[2,2,2,2,10453]⟩,
⟨168781,11,[2,2,3,5,29,97]⟩,
⟨169373,5,[2,2,7,23,263]⟩,
⟨171671,11,[2,5,17167]⟩,
⟨174763,17,[2,3,3,7,19,73]⟩,
⟨174877,5,[2,2,3,13,19,59]⟩]
def primes7 := rows7.map Row.p ++ primes6
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes7_prime : ∀ q ∈ primes7,q.Prime := extend rows7 primes6_prime (by decide +kernel)

def rows8 : List Row := [
⟨175919,7,[2,87959]⟩,
⟨178481,3,[2,2,2,2,5,23,97]⟩,
⟨180071,17,[2,5,11,1637]⟩,
⟨181549,6,[2,2,3,3,3,41,41]⟩,
⟨181943,5,[2,90971]⟩,
⟨184417,10,[2,2,2,2,2,3,17,113]⟩,
⟨185243,2,[2,23,4027]⟩,
⟨189061,10,[2,2,3,5,23,137]⟩,
⟨189977,3,[2,2,2,23747]⟩,
⟨189997,5,[2,2,3,71,223]⟩,
⟨192817,5,[2,2,2,2,3,3,13,103]⟩,
⟨192961,11,[2,2,2,2,2,2,3,3,5,67]⟩,
⟨199453,2,[2,2,3,11,1511]⟩,
⟨202799,7,[2,101399]⟩,
⟨202933,2,[2,2,3,3,3,1879]⟩,
⟨205441,13,[2,2,2,2,2,2,2,3,5,107]⟩,
⟨206033,3,[2,2,2,2,79,163]⟩,
⟨206489,3,[2,2,2,53,487]⟩,
⟨207973,5,[2,2,3,3,53,109]⟩,
⟨209089,7,[2,2,2,2,2,2,3,3,3,11,11]⟩,
⟨213641,3,[2,2,2,5,7,7,109]⟩,
⟨215687,5,[2,107843]⟩,
⟨218461,6,[2,2,3,5,11,331]⟩,
⟨228929,3,[2,2,2,2,2,2,7,7,73]⟩]
def primes8 := rows8.map Row.p ++ primes7
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes8_prime : ∀ q ∈ primes8,q.Prime := extend rows8 primes7_prime (by decide +kernel)

def rows9 : List Row := [
⟨229153,15,[2,2,2,2,2,3,7,11,31]⟩,
⟨232819,2,[2,3,38803]⟩,
⟨235621,10,[2,2,3,3,5,7,11,17]⟩,
⟨238201,14,[2,2,2,3,5,5,397]⟩,
⟨238703,5,[2,41,41,71]⟩,
⟨239297,3,[2,2,2,2,2,2,3739]⟩,
⟨243367,3,[2,3,47,863]⟩,
⟨246241,11,[2,2,2,2,2,3,3,3,3,5,19]⟩,
⟨252169,23,[2,2,2,3,7,19,79]⟩,
⟨258721,23,[2,2,2,2,2,3,5,7,7,11]⟩,
⟨259009,17,[2,2,2,2,2,2,3,19,71]⟩,
⟨261529,13,[2,2,2,3,17,641]⟩,
⟨262657,5,[2,2,2,2,2,2,2,2,2,3,3,3,19]⟩,
⟨265261,6,[2,2,3,5,4421]⟩,
⟨266677,5,[2,2,3,71,313]⟩,
⟨266837,2,[2,2,19,3511]⟩,
⟨268501,6,[2,2,3,5,5,5,179]⟩,
⟨271919,7,[2,79,1721]⟩,
⟨273617,3,[2,2,2,2,7,7,349]⟩,
⟨274177,5,[2,2,2,2,2,2,2,2,3,3,7,17]⟩,
⟨279073,10,[2,2,2,2,2,3,3,3,17,19]⟩,
⟨281651,6,[2,5,5,43,131]⟩,
⟨282851,2,[2,5,5,5657]⟩,
⟨286721,11,[2,2,2,2,2,2,2,2,2,2,2,2,2,5,7]⟩]
def primes9 := rows9.map Row.p ++ primes8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes9_prime : ∀ q ∈ primes9,q.Prime := extend rows9 primes8_prime (by decide +kernel)

def rows10 : List Row := [
⟨290657,3,[2,2,2,2,2,31,293]⟩,
⟨298049,3,[2,2,2,2,2,2,4657]⟩,
⟨298817,3,[2,2,2,2,2,2,7,23,29]⟩,
⟨301331,2,[2,5,30133]⟩,
⟨301993,5,[2,2,2,3,12583]⟩,
⟨312709,7,[2,2,3,11,23,103]⟩,
⟨318781,10,[2,2,3,3,5,7,11,23]⟩,
⟨330469,2,[2,2,3,27539]⟩,
⟨333041,3,[2,2,2,2,5,23,181]⟩,
⟨335021,2,[2,2,5,7,2393]⟩,
⟨340801,11,[2,2,2,2,2,2,3,5,5,71]⟩,
⟨347891,2,[2,5,19,1831]⟩,
⟨348661,6,[2,2,3,3,5,13,149]⟩,
⟨349519,6,[2,3,13,4481]⟩,
⟨353641,11,[2,2,2,3,5,7,421]⟩,
⟨354689,3,[2,2,2,2,2,2,2,17,163]⟩,
⟨365669,2,[2,2,113,809]⟩,
⟨370661,3,[2,2,5,43,431]⟩,
⟨383521,11,[2,2,2,2,2,3,5,17,47]⟩,
⟨384773,3,[2,2,29,31,107]⟩,
⟨408209,3,[2,2,2,2,31,823]⟩,
⟨408211,2,[2,3,5,11,1237]⟩,
⟨408913,11,[2,2,2,2,3,7,1217]⟩,
⟨411233,3,[2,2,2,2,2,71,181]⟩]
def primes10 := rows10.map Row.p ++ primes9
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes10_prime : ∀ q ∈ primes10,q.Prime := extend rows10 primes9_prime (by decide +kernel)

def rows11 : List Row := [
⟨414721,13,[2,2,2,2,2,2,2,2,2,2,3,3,3,3,5]⟩,
⟨442243,5,[2,3,3,79,311]⟩,
⟨451177,5,[2,2,2,3,11,1709]⟩,
⟨454849,7,[2,2,2,2,2,2,3,23,103]⟩,
⟨468577,10,[2,2,2,2,2,3,3,1627]⟩,
⟨468781,17,[2,2,3,5,13,601]⟩,
⟨475763,2,[2,7,17,1999]⟩,
⟨489157,2,[2,2,3,40763]⟩,
⟨500177,3,[2,2,2,2,43,727]⟩,
⟨504337,5,[2,2,2,2,3,7,19,79]⟩,
⟨517207,3,[2,3,86201]⟩,
⟨519787,2,[2,3,3,67,431]⟩,
⟨525313,5,[2,2,2,2,2,2,2,2,2,2,3,3,3,19]⟩,
⟨532801,19,[2,2,2,2,2,2,3,3,5,5,37]⟩,
⟨534301,2,[2,2,3,5,5,13,137]⟩,
⟨540961,13,[2,2,2,2,2,3,5,7,7,23]⟩,
⟨545231,7,[2,5,7,7789]⟩,
⟨550801,19,[2,2,2,2,3,3,3,3,5,5,17]⟩,
⟨554887,3,[2,3,3,29,1063]⟩,
⟨557761,11,[2,2,2,2,2,2,3,5,7,83]⟩,
⟨561377,3,[2,2,2,2,2,53,331]⟩,
⟨563377,15,[2,2,2,2,3,11,11,97]⟩,
⟨567863,5,[2,499,569]⟩,
⟨571381,2,[2,2,3,5,89,107]⟩]
def primes11 := rows11.map Row.p ++ primes10
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes11_prime : ∀ q ∈ primes11,q.Prime := extend rows11 primes10_prime (by decide +kernel)

def rows12 : List Row := [
⟨573967,7,[2,3,3,3,3,3,1181]⟩,
⟨575251,3,[2,3,5,5,5,13,59]⟩,
⟨577043,2,[2,29,9949]⟩,
⟨579637,2,[2,2,3,3,3,3,1789]⟩,
⟨581429,2,[2,2,137,1061]⟩,
⟨582409,17,[2,2,2,3,3,8089]⟩,
⟨586433,3,[2,2,2,2,2,2,7,7,11,17]⟩,
⟨593627,2,[2,11,11,11,223]⟩,
⟨596419,3,[2,3,107,929]⟩,
⟨597521,12,[2,2,2,2,5,7,11,97]⟩,
⟨598193,5,[2,2,2,2,7,7,7,109]⟩,
⟨612671,11,[2,5,197,311]⟩,
⟨622091,2,[2,5,7,8887]⟩,
⟨627377,3,[2,2,2,2,113,347]⟩,
⟨631529,3,[2,2,2,78941]⟩,
⟨653651,2,[2,5,5,17,769]⟩,
⟨658303,6,[2,3,109717]⟩,
⟨660071,11,[2,5,149,443]⟩,
⟨661513,5,[2,2,2,3,43,641]⟩,
⟨667441,7,[2,2,2,2,3,3,3,3,5,103]⟩,
⟨684857,3,[2,2,2,85607]⟩,
⟨694789,2,[2,2,3,57899]⟩,
⟨695701,10,[2,2,3,3,5,5,773]⟩,
⟨736961,3,[2,2,2,2,2,2,5,7,7,47]⟩]
def primes12 := rows12.map Row.p ++ primes11
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes12_prime : ∀ q ∈ primes12,q.Prime := extend rows12 primes11_prime (by decide +kernel)

def rows13 : List Row := [
⟨742439,11,[2,43,89,97]⟩,
⟨762187,2,[2,3,127031]⟩,
⟨763649,3,[2,2,2,2,2,2,2,2,19,157]⟩,
⟨790333,2,[2,2,3,67,983]⟩,
⟨797813,2,[2,2,199453]⟩,
⟨805109,2,[2,2,431,467]⟩,
⟨816769,13,[2,2,2,2,2,2,2,3,3,709]⟩,
⟨819719,41,[2,61,6719]⟩,
⟨823481,3,[2,2,2,5,7,17,173]⟩,
⟨843449,3,[2,2,2,19,31,179]⟩,
⟨843589,6,[2,2,3,3,3,73,107]⟩,
⟨853669,7,[2,2,3,3,23,1031]⟩,
⟨854257,5,[2,2,2,2,3,13,37,37]⟩,
⟨855739,2,[2,3,3,3,13,23,53]⟩,
⟨858001,17,[2,2,2,2,3,5,5,5,11,13]⟩,
⟨892027,2,[2,3,3,3,16519]⟩,
⟨905917,7,[2,2,3,11,6863]⟩,
⟨919129,17,[2,2,2,3,7,5471]⟩,
⟨927497,3,[2,2,2,191,607]⟩,
⟨928513,5,[2,2,2,2,2,2,2,2,3,3,13,31]⟩,
⟨938983,3,[2,3,11,41,347]⟩,
⟨958673,3,[2,2,2,2,11,13,419]⟩,
⟨989753,3,[2,2,2,123719]⟩,
⟨994769,3,[2,2,2,2,79,787]⟩]
def primes13 := rows13.map Row.p ++ primes12
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes13_prime : ∀ q ∈ primes13,q.Prime := extend rows13 primes12_prime (by decide +kernel)

def rows14 : List Row := [
⟨1007441,11,[2,2,2,2,5,7,7,257]⟩,
⟨1013533,5,[2,2,3,13,73,89]⟩,
⟨1030027,2,[2,3,171671]⟩,
⟨1038803,2,[2,17,30553]⟩,
⟨1054267,2,[2,3,29,73,83]⟩,
⟨1061959,3,[2,3,379,467]⟩,
⟨1067851,3,[2,3,3,3,5,5,7,113]⟩,
⟨1073881,22,[2,2,2,3,3,5,19,157]⟩,
⟨1084219,2,[2,3,137,1319]⟩,
⟨1108001,3,[2,2,2,2,2,5,5,5,277]⟩,
⟨1130641,11,[2,2,2,2,3,5,7,673]⟩,
⟨1149061,2,[2,2,3,5,11,1741]⟩,
⟨1181969,3,[2,2,2,2,31,2383]⟩,
⟨1192837,2,[2,2,3,107,929]⟩,
⟨1205951,13,[2,5,5,89,271]⟩,
⟨1208657,3,[2,2,2,2,75541]⟩,
⟨1258753,15,[2,2,2,2,2,2,2,2,3,11,149]⟩,
⟨1264909,6,[2,2,3,23,4583]⟩,
⟨1274323,2,[2,3,7,30341]⟩,
⟨1316621,3,[2,2,5,65831]⟩,
⟨1360283,5,[2,7,11,11,11,73]⟩,
⟨1395659,2,[2,11,63439]⟩,
⟨1396429,6,[2,2,3,11,71,149]⟩,
⟨1404709,2,[2,2,3,19,61,101]⟩]
def primes14 := rows14.map Row.p ++ primes13
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes14_prime : ∀ q ∈ primes14,q.Prime := extend rows14 primes13_prime (by decide +kernel)

def rows15 : List Row := [
⟨1408349,3,[2,2,17,139,149]⟩,
⟨1424681,3,[2,2,2,5,35617]⟩,
⟨1433633,3,[2,2,2,2,2,71,631]⟩,
⟨1438057,5,[2,2,2,3,3,19973]⟩,
⟨1489153,5,[2,2,2,2,2,2,2,2,3,7,277]⟩,
⟨1527299,2,[2,763649]⟩,
⟨1547939,2,[2,7,110567]⟩,
⟨1553081,7,[2,2,2,5,41,947]⟩,
⟨1574681,3,[2,2,2,5,39367]⟩,
⟨1585447,3,[2,3,89,2969]⟩,
⟨1721441,3,[2,2,2,2,2,5,7,29,53]⟩,
⟨1725497,3,[2,2,2,215687]⟩,
⟨1768141,6,[2,2,3,3,5,11,19,47]⟩,
⟨1849037,2,[2,2,7,66037]⟩,
⟨1875793,5,[2,2,2,2,3,39079]⟩,
⟨1892461,2,[2,2,3,5,31541]⟩,
⟨1896229,2,[2,2,3,3,52673]⟩,
⟨1940621,2,[2,2,5,11,8821]⟩,
⟨1952201,3,[2,2,2,5,5,43,227]⟩,
⟨1974641,3,[2,2,2,2,5,24683]⟩,
⟨2072363,2,[2,349,2969]⟩,
⟨2093537,3,[2,2,2,2,2,65423]⟩,
⟨2134697,3,[2,2,2,266837]⟩,
⟨2175353,3,[2,2,2,271919]⟩]
def primes15 := rows15.map Row.p ++ primes14
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes15_prime : ∀ q ∈ primes15,q.Prime := extend rows15 primes14_prime (by decide +kernel)

def rows16 : List Row := [
⟨2179153,5,[2,2,2,2,3,3,37,409]⟩,
⟨2197703,5,[2,13,181,467]⟩,
⟨2220919,3,[2,3,7,52879]⟩,
⟨2226767,5,[2,47,23689]⟩,
⟨2234417,3,[2,2,2,2,359,389]⟩,
⟨2362153,15,[2,2,2,3,13,67,113]⟩,
⟨2458949,2,[2,2,17,36161]⟩,
⟨2582029,6,[2,2,3,3,17,4219]⟩,
⟨2627857,15,[2,2,2,2,3,3,3,7,11,79]⟩,
⟨2640397,13,[2,2,3,11,83,241]⟩,
⟨2664329,3,[2,2,2,333041]⟩,
⟨2688377,3,[2,2,2,109,3083]⟩,
⟨2699393,3,[2,2,2,2,2,2,2,21089]⟩,
⟨2732099,2,[2,73,18713]⟩,
⟨2787601,7,[2,2,2,2,3,5,5,23,101]⟩,
⟨2789747,2,[2,67,109,191]⟩,
⟨2796203,5,[2,23,89,683]⟩,
⟨2852249,3,[2,2,2,7,31,31,53]⟩,
⟨2924723,2,[2,193,7577]⟩,
⟨2995763,2,[2,7,7,7,11,397]⟩,
⟨2998279,3,[2,3,3,166571]⟩,
⟨3007481,3,[2,2,2,5,7,23,467]⟩,
⟨3038579,2,[2,157,9677]⟩,
⟨3108221,3,[2,2,5,23,29,233]⟩]
def primes16 := rows16.map Row.p ++ primes15
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes16_prime : ∀ q ∈ primes16,q.Prime := extend rows16 primes15_prime (by decide +kernel)

def rows17 : List Row := [
⟨3265673,3,[2,2,2,408209]⟩,
⟨3299941,2,[2,2,3,3,3,3,3,5,7,97]⟩,
⟨3308801,3,[2,2,2,2,2,2,2,2,5,5,11,47]⟩,
⟨3350209,13,[2,2,2,2,2,2,3,17449]⟩,
⟨3388727,5,[2,11,11,11,19,67]⟩,
⟨3426853,5,[2,2,3,11,13,1997]⟩,
⟨3456749,3,[2,2,31,61,457]⟩,
⟨3602561,3,[2,2,2,2,2,2,2,5,13,433]⟩,
⟨3618757,11,[2,2,3,3,3,3,3,3,17,73]⟩,
⟨3668081,3,[2,2,2,2,5,13,3527]⟩,
⟨3775501,10,[2,2,3,3,5,5,5,839]⟩,
⟨3853249,29,[2,2,2,2,2,2,3,7,47,61]⟩,
⟨3908867,2,[2,13,149,1009]⟩,
⟨3932573,2,[2,2,7,140449]⟩,
⟨3954697,5,[2,2,2,3,41,4019]⟩,
⟨4112281,7,[2,2,2,3,3,5,11423]⟩,
⟨4209809,3,[2,2,2,2,107,2459]⟩,
⟨4260133,5,[2,2,3,3,17,6961]⟩,
⟨4327489,7,[2,2,2,2,2,2,3,3,11,683]⟩,
⟨4350707,2,[2,2175353]⟩,
⟨4353691,2,[2,3,5,11,79,167]⟩,
⟨4362569,3,[2,2,2,7,7,31,359]⟩,
⟨4365089,12,[2,2,2,2,2,7,13,1499]⟩,
⟨4431443,2,[2,47,47143]⟩]
def primes17 := rows17.map Row.p ++ primes16
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes17_prime : ∀ q ∈ primes17,q.Prime := extend rows17 primes16_prime (by decide +kernel)

def rows18 : List Row := [
⟨4598533,14,[2,2,3,3,3,3,3,3,19,83]⟩,
⟨4855681,11,[2,2,2,2,2,2,2,3,3,3,5,281]⟩,
⟨4940417,3,[2,2,2,2,2,2,2,13,2969]⟩,
⟨4996619,2,[2,11,383,593]⟩,
⟨5015783,5,[2,17,29,5087]⟩,
⟨5080081,7,[2,2,2,2,3,5,61,347]⟩,
⟨5203949,2,[2,2,19,68473]⟩,
⟨5304641,3,[2,2,2,2,2,2,5,11,11,137]⟩,
⟨5397793,10,[2,2,2,2,2,3,59,953]⟩,
⟨5429251,2,[2,3,3,5,5,5,19,127]⟩,
⟨5521693,5,[2,2,3,11,59,709]⟩,
⟨5523481,7,[2,2,2,3,3,5,67,229]⟩,
⟨5675149,11,[2,2,3,3,19,8297]⟩,
⟨5704499,2,[2,2852249]⟩,
⟨5746001,15,[2,2,2,2,5,5,5,13,13,17]⟩,
⟨5826763,2,[2,3,3,3,107903]⟩,
⟨5939513,3,[2,2,2,742439]⟩,
⟨5948443,5,[2,3,3,330469]⟩,
⟨6096383,5,[2,179,17029]⟩,
⟨6304673,3,[2,2,2,2,2,11,17911]⟩,
⟨6530333,3,[2,2,223,7321]⟩,
⟨6542857,5,[2,2,2,3,3,3,3,23,439]⟩,
⟨6557753,3,[2,2,2,819719]⟩,
⟨6700417,5,[2,2,2,2,2,2,2,3,17449]⟩]
def primes18 := rows18.map Row.p ++ primes17
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes18_prime : ∀ q ∈ primes18,q.Prime := extend rows18 primes17_prime (by decide +kernel)

def rows19 : List Row := [
⟨7221449,3,[2,2,2,13,23,3019]⟩,
⟨7416361,11,[2,2,2,3,3,3,3,3,5,7,109]⟩,
⟨7638497,3,[2,2,2,2,2,238703]⟩,
⟨7807049,3,[2,2,2,163,5987]⟩,
⟨8019247,5,[2,3,157,8513]⟩,
⟨8341369,19,[2,2,2,3,7,7,41,173]⟩,
⟨8369281,11,[2,2,2,2,2,2,2,3,3,5,1453]⟩,
⟨8432477,2,[2,2,13,17,9539]⟩,
⟨8725139,2,[2,4362569]⟩,
⟨8923157,2,[2,2,11,202799]⟩,
⟨9467173,5,[2,2,3,3,3,11,13,613]⟩,
⟨9507161,3,[2,2,2,5,13,47,389]⟩,
⟨9573757,5,[2,2,3,797813]⟩,
⟨9623401,11,[2,2,2,3,5,5,43,373]⟩,
⟨10699921,26,[2,2,2,2,3,3,5,7,11,193]⟩,
⟨10783147,3,[2,3,11,19,8599]⟩,
⟨10995797,2,[2,2,7,7,56101]⟩,
⟨11355349,2,[2,2,3,193,4903]⟩,
⟨11540861,2,[2,2,5,577043]⟩,
⟨11616697,5,[2,2,2,3,3,3,3,7,13,197]⟩,
⟨12112549,6,[2,2,3,7,41,3517]⟩,
⟨12452641,7,[2,2,2,2,2,3,5,25943]⟩,
⟨12717361,11,[2,2,2,2,3,3,5,17,1039]⟩,
⟨12815119,11,[2,3,3,3,43,5519]⟩]
def primes19 := rows19.map Row.p ++ primes18
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes19_prime : ∀ q ∈ primes19,q.Prime := extend rows19 primes18_prime (by decide +kernel)

def rows20 : List Row := [
⟨12968821,2,[2,2,3,3,5,109,661]⟩,
⟨13012913,3,[2,2,2,2,11,107,691]⟩,
⟨13063537,5,[2,2,2,2,3,3,83,1093]⟩,
⟨13224619,2,[2,3,3,11,66791]⟩,
⟨13235309,2,[2,2,827,4001]⟩,
⟨13274137,5,[2,2,2,3,3,263,701]⟩,
⟨13334701,6,[2,2,3,5,5,44449]⟩,
⟨13360603,5,[2,3,2226767]⟩,
⟨14414377,5,[2,2,2,3,23,26113]⟩,
⟨14828257,5,[2,2,2,2,2,3,3,51487]⟩,
⟨15096281,3,[2,2,2,5,23,61,269]⟩,
⟨15152453,11,[2,2,7,41,67,197]⟩,
⟨15358129,7,[2,2,2,2,3,53,6037]⟩,
⟨15594629,10,[2,2,7,241,2311]⟩,
⟨15790321,19,[2,2,2,2,3,3,5,7,13,241]⟩,
⟨15854471,19,[2,5,1585447]⟩,
⟨16412467,3,[2,3,7,19,131,157]⟩,
⟨16452031,13,[2,3,5,7,157,499]⟩,
⟨16674937,5,[2,2,2,3,694789]⟩,
⟨17273021,2,[2,2,5,17,101,503]⟩,
⟨17325013,7,[2,2,3,103,107,131]⟩,
⟨17462801,3,[2,2,2,2,5,5,149,293]⟩,
⟨17875337,3,[2,2,2,2234417]⟩,
⟨18369973,7,[2,2,3,3,71,7187]⟩]
def primes20 := rows20.map Row.p ++ primes19
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes20_prime : ∀ q ∈ primes20,q.Prime := extend rows20 primes19_prime (by decide +kernel)

def rows21 : List Row := [
⟨20054767,3,[2,3,19,175919]⟩,
⟨21671147,2,[2,7,1547939]⟩,
⟨22253377,5,[2,2,2,2,2,2,3,115903]⟩,
⟨23492723,2,[2,11,1067851]⟩,
⟨23650061,3,[2,2,5,7,17,19,523]⟩,
⟨25173179,2,[2,23,31,127,139]⟩,
⟨25212001,19,[2,2,2,2,2,3,5,5,5,11,191]⟩,
⟨25507121,3,[2,2,2,2,5,19,97,173]⟩,
⟨28999489,11,[2,2,2,2,2,2,3,7,21577]⟩,
⟨29246281,19,[2,2,2,3,5,7,37,941]⟩,
⟨29247661,14,[2,2,3,3,5,13,29,431]⟩,
⟨29491321,17,[2,2,2,3,5,53,4637]⟩,
⟨30433969,7,[2,2,2,2,3,3,3,3,23,1021]⟩,
⟨31815461,7,[2,2,5,179,8887]⟩,
⟨33186913,5,[2,2,2,2,2,3,11,11,2857]⟩,
⟨33975937,5,[2,2,2,2,2,2,2,3,3,3,3,29,113]⟩,
⟨34110701,15,[2,2,5,5,13,19,1381]⟩,
⟨37050173,2,[2,2,37,139,1801]⟩,
⟨39291697,5,[2,2,2,2,3,3,3,19,4787]⟩,
⟨39594977,3,[2,2,2,2,2,29,42667]⟩,
⟨39699241,11,[2,2,2,3,5,7,167,283]⟩,
⟨39708497,3,[2,2,2,2,73,33997]⟩,
⟨40151873,3,[2,2,2,2,2,2,103,6091]⟩,
⟨40932193,5,[2,2,2,2,2,3,7,17,3583]⟩]
def primes21 := rows21.map Row.p ++ primes20
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes21_prime : ∀ q ∈ primes21,q.Prime := extend rows21 primes20_prime (by decide +kernel)

def rows22 : List Row := [
⟨42875177,3,[2,2,2,41,67,1951]⟩,
⟨43249589,3,[2,2,31,41,47,181]⟩,
⟨44701249,7,[2,2,2,2,2,2,3,232819]⟩,
⟨45008489,6,[2,2,2,7,41,19603]⟩,
⟨46239731,6,[2,5,19,243367]⟩,
⟨47392381,6,[2,2,3,3,5,7,29,1297]⟩,
⟨47886721,31,[2,2,2,2,2,2,2,3,5,7,7,509]⟩,
⟨49481981,2,[2,2,5,61,40559]⟩,
⟨50778401,3,[2,2,2,2,2,5,5,63473]⟩,
⟨51771649,7,[2,2,2,2,2,2,2,2,3,67411]⟩,
⟨52597081,19,[2,2,2,3,3,3,5,31,1571]⟩,
⟨52898477,2,[2,2,13224619]⟩,
⟨53430101,2,[2,2,5,5,534301]⟩,
⟨53790973,5,[2,2,3,53,83,1019]⟩,
⟨54865357,5,[2,2,3,7,13,47,1069]⟩,
⟨58689313,5,[2,2,2,2,2,3,11,149,373]⟩,
⟨60533377,5,[2,2,2,2,2,2,2,3,157639]⟩,
⟨61400063,5,[2,1747,17573]⟩,
⟨62966161,7,[2,2,2,2,3,3,3,3,3,5,41,79]⟩,
⟨64169113,13,[2,2,2,3,7,29,13171]⟩,
⟨64620583,3,[2,3,13,47,17627]⟩,
⟨66699749,2,[2,2,16674937]⟩,
⟨69394447,3,[2,3,3,11,67,5231]⟩,
⟨69581623,5,[2,3,11,1054267]⟩]
def primes22 := rows22.map Row.p ++ primes21
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes22_prime : ∀ q ∈ primes22,q.Prime := extend rows22 primes21_prime (by decide +kernel)

def rows23 : List Row := [
⟨69905131,2,[2,3,5,101,23071]⟩,
⟨72118729,13,[2,2,2,3,3,3,11,127,239]⟩,
⟨72778369,7,[2,2,2,2,2,2,2,3,13,61,239]⟩,
⟨75005713,5,[2,2,2,2,3,3,167,3119]⟩,
⟨81523681,22,[2,2,2,2,2,3,5,7,19,1277]⟩,
⟨82471201,11,[2,2,2,2,2,3,5,5,7,4909]⟩,
⟨83132849,3,[2,2,2,2,47,227,487]⟩,
⟨86896987,2,[2,3,11,1316621]⟩,
⟨89119361,12,[2,2,2,2,2,2,2,5,11,12659]⟩,
⟨90576121,7,[2,2,2,3,5,71,10631]⟩,
⟨91063517,2,[2,2,2017,11287]⟩,
⟨94789873,5,[2,2,2,2,3,3,3,59,3719]⟩,
⟨94994369,3,[2,2,2,2,2,2,7,17,12473]⟩,
⟨95110361,3,[2,2,2,5,59,191,211]⟩,
⟨95768689,31,[2,2,2,2,3,23,223,389]⟩,
⟨106979941,6,[2,2,3,3,3,3,5,66037]⟩,
⟨107367629,3,[2,2,29,113,8191]⟩,
⟨119543033,3,[2,2,2,7,2134697]⟩,
⟨119577209,3,[2,2,2,29,107,4817]⟩,
⟨119782433,3,[2,2,2,2,2,7,11,173,281]⟩,
⟨128307953,3,[2,2,2,2,8019247]⟩,
⟨132316123,2,[2,3,31,89,7993]⟩,
⟨133399499,2,[2,66699749]⟩,
⟨140385293,3,[2,2,103,127,2683]⟩]
def primes23 := rows23.map Row.p ++ primes22
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes23_prime : ∀ q ∈ primes23,q.Prime := extend rows23 primes22_prime (by decide +kernel)

def rows24 : List Row := [
⟨148587949,6,[2,2,3,3,61,71,953]⟩,
⟨155179729,7,[2,2,2,2,3,3,11,97967]⟩,
⟨162497089,11,[2,2,2,2,2,2,3,3,13,21701]⟩,
⟨168410989,7,[2,2,3,3,3,3,519787]⟩,
⟨178978823,5,[2,11,17,19,89,283]⟩,
⟨180201997,7,[2,2,3,3,3,3,3,13,13,1097]⟩,
⟨181685263,3,[2,3,11,1439,1913]⟩,
⟨183076097,3,[2,2,2,2,2,2,2,2,7,19,19,283]⟩,
⟨184481113,15,[2,2,2,3,37,83,2503]⟩,
⟨207376571,2,[2,5,193,107449]⟩,
⟨209160253,6,[2,2,3,3,3,7,23,23,523]⟩,
⟨209924353,10,[2,2,2,2,2,2,2,2,3,3,3,11,11,251]⟩,
⟨214473433,5,[2,2,2,3,67,133379]⟩,
⟨231769777,5,[2,2,2,2,3,7,37,103,181]⟩,
⟨237359249,3,[2,2,2,2,7,19,71,1571]⟩,
⟨242906129,3,[2,2,2,2,23,660071]⟩,
⟨248055361,13,[2,2,2,2,2,2,3,5,7,36913]⟩,
⟨264130589,2,[2,2,53,383,3253]⟩,
⟨269389009,11,[2,2,2,2,3,3,7,31,37,233]⟩,
⟨269665073,3,[2,2,2,2,131,128657]⟩,
⟨269896441,14,[2,2,2,3,5,11,41,4987]⟩,
⟨286709629,6,[2,2,3,23,1038803]⟩,
⟨308761441,17,[2,2,2,2,2,3,5,13,49481]⟩,
⟨318194713,10,[2,2,2,3,3,11,17,23633]⟩]
def primes24 := rows24.map Row.p ++ primes23
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes24_prime : ∀ q ∈ primes24,q.Prime := extend rows24 primes23_prime (by decide +kernel)

def rows25 : List Row := [
⟨341414617,5,[2,2,2,3,79,180071]⟩,
⟨347587949,2,[2,2,86896987]⟩,
⟨364711657,11,[2,2,2,3,29,53,9887]⟩,
⟨369307553,3,[2,2,2,2,2,11540861]⟩,
⟨375327457,5,[2,2,2,2,2,3,7,7,73,1093]⟩,
⟨394783681,7,[2,2,2,2,2,2,3,5,411233]⟩,
⟨407865361,11,[2,2,2,2,3,5,7,17,14281]⟩,
⟨428109569,3,[2,2,2,2,2,2,2,2,107,15629]⟩,
⟨431612561,11,[2,2,2,2,5,1163,4639]⟩,
⟨446960641,29,[2,2,2,2,2,2,2,2,2,2,3,5,7,4157]⟩,
⟨458352053,2,[2,2,4903,23371]⟩,
⟨466181959,3,[2,3,11,53,133271]⟩,
⟨475379609,3,[2,2,2,11,103,179,293]⟩,
⟨509081623,10,[2,3,7,701,17291]⟩,
⟨520379897,3,[2,2,2,103,631529]⟩,
⟨525005513,3,[2,2,2,3761,17449]⟩,
⟨536220731,2,[2,5,29,1849037]⟩,
⟨536903681,7,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,29,113]⟩,
⟨537299129,3,[2,2,2,6793,9887]⟩,
⟨551353793,3,[2,2,2,2,2,2,11,17,23,2003]⟩,
⟨567471221,3,[2,2,5,17,37,79,571]⟩,
⟨568210697,3,[2,2,2,83,855739]⟩,
⟨584950477,2,[2,2,3,11,4431443]⟩,
⟨586477649,3,[2,2,2,2,53,181,3821]⟩]
def primes25 := rows25.map Row.p ++ primes24
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes25_prime : ∀ q ∈ primes25,q.Prime := extend rows25 primes24_prime (by decide +kernel)

def rows26 : List Row := [
⟨602633653,11,[2,2,3,37,229,5927]⟩,
⟨610548481,29,[2,2,2,2,2,2,2,2,3,3,5,52999]⟩,
⟨615499879,6,[2,3,7,7,2093537]⟩,
⟨642811237,5,[2,2,3,131,408913]⟩,
⟨666184021,7,[2,2,3,5,109,101863]⟩,
⟨691947761,6,[2,2,2,2,5,7,83,14887]⟩,
⟨694512857,3,[2,2,2,227,281,1361]⟩,
⟨715827883,5,[2,3,7,11,31,151,331]⟩,
⟨723447661,7,[2,2,3,5,13,927497]⟩,
⟨748264961,3,[2,2,2,2,2,2,2,2,2,5,29,10079]⟩,
⟨755667361,13,[2,2,2,2,2,3,3,3,5,7,24989]⟩,
⟨765373489,21,[2,2,2,2,3,11,59,79,311]⟩,
⟨784119601,13,[2,2,2,2,3,3,5,5,11,19801]⟩,
⟨802333429,6,[2,2,3,13,17,41,47,157]⟩,
⟨820026769,19,[2,2,2,2,3,11,1553081]⟩,
⟨822346121,3,[2,2,2,5,2281,9013]⟩,
⟨846322657,5,[2,2,2,2,2,3,41,53,4057]⟩,
⟨863225123,2,[2,431612561]⟩,
⟨869467061,3,[2,2,5,7,11,151,3739]⟩,
⟨894434441,3,[2,2,2,5,47,475763]⟩,
⟨936802513,7,[2,2,2,2,3,3,23,282851]⟩,
⟨1021622741,3,[2,2,5,23,2220919]⟩,
⟨1068602021,2,[2,2,5,53430101]⟩,
⟨1079423677,5,[2,2,3,3,197,152203]⟩]
def primes26 := rows26.map Row.p ++ primes25
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes26_prime : ∀ q ∈ primes26,q.Prime := extend rows26 primes25_prime (by decide +kernel)

def rows27 : List Row := [
⟨1093308299,2,[2,19,73,73,5399]⟩,
⟨1118482097,3,[2,2,2,2,69905131]⟩,
⟨1164777409,21,[2,2,2,2,2,2,3,3,3,3,23,9769]⟩,
⟨1182468601,14,[2,2,2,3,3,5,5,73,8999]⟩,
⟨1198107457,5,[2,2,2,2,2,2,3,7,13,47,1459]⟩,
⟨1210509821,3,[2,2,5,13,13,17,21067]⟩,
⟨1251287137,17,[2,2,2,2,2,3,3,3,11,11,11969]⟩,
⟨1301260549,29,[2,2,3,7,37,179,2339]⟩,
⟨1326700741,13,[2,2,3,5,17,17,76511]⟩,
⟨1392776941,6,[2,2,3,5,37,627377]⟩,
⟨1398316729,7,[2,2,2,3,37,1574681]⟩,
⟨1470213697,10,[2,2,2,2,2,2,3,7,29,67,563]⟩,
⟨1587969641,3,[2,2,2,5,39699241]⟩,
⟨1691595709,6,[2,2,3,11,12815119]⟩,
⟨1692645313,11,[2,2,2,2,2,2,3,41,53,4057]⟩,
⟨1715373901,2,[2,2,3,3,5,5,101,113,167]⟩,
⟨1761345169,14,[2,2,2,2,3,11,73,45697]⟩,
⟨1761796163,2,[2,7,73,137,12583]⟩,
⟨2039731321,23,[2,2,2,3,5,11,19,167,487]⟩,
⟨2200312927,7,[2,3,3,7,17462801]⟩,
⟨2245984577,3,[2,2,2,2,2,2,11,11,29,73,137]⟩,
⟨2400573761,3,[2,2,2,2,2,2,5,13,347,1663]⟩,
⟨2559066073,15,[2,2,2,3,19,67,83761]⟩,
⟨2745098189,3,[2,2,7,7,17,19,131,331]⟩]
def primes27 := rows27.map Row.p ++ primes26
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes27_prime : ∀ q ∈ primes27,q.Prime := extend rows27 primes26_prime (by decide +kernel)

def rows28 : List Row := [
⟨2790467761,41,[2,2,2,2,3,5,103,157,719]⟩,
⟨2798138201,3,[2,2,2,5,5,11,13,227,431]⟩,
⟨2821726031,11,[2,5,307,919129]⟩,
⟨2931542417,3,[2,2,2,2,11,1913,8707]⟩,
⟨2959175189,2,[2,2,349,829,2557]⟩,
⟨3019242689,6,[2,2,2,2,2,2,7,11,612671]⟩,
⟨3173389601,6,[2,2,2,2,2,5,5,571,6947]⟩,
⟨3404676001,7,[2,2,2,2,2,3,5,5,5,11,25793]⟩,
⟨3429989911,6,[2,3,3,5,37,1030027]⟩,
⟨3523592327,5,[2,1761796163]⟩,
⟨3555339061,6,[2,2,3,5,7,7,7,13,97,137]⟩,
⟨3674051959,3,[2,3,281,2179153]⟩,
⟨3770202641,11,[2,2,2,2,5,31,139,10937]⟩,
⟨3853149761,6,[2,2,2,2,2,2,5,719,16747]⟩,
⟨3855260977,5,[2,2,2,2,3,7,43,266837]⟩,
⟨4125519877,5,[2,2,3,41,2531,3313]⟩,
⟨4150962701,3,[2,2,5,5,59,251,2803]⟩,
⟨4261383649,7,[2,2,2,2,2,3,3,3,71,69467]⟩,
⟨4278255361,23,[2,2,2,2,2,2,2,2,3,5,17,65537]⟩,
⟨4345052821,6,[2,2,3,5,23,37,43,1979]⟩,
⟨4538991421,6,[2,2,3,3,5,43,586433]⟩,
⟨4562284561,11,[2,2,2,2,3,5,17,19,229,257]⟩,
⟨4826612561,29,[2,2,2,2,5,7,11,11,19,23,163]⟩,
⟨4855955473,5,[2,2,2,2,3,3,4973,6781]⟩]
def primes28 := rows28.map Row.p ++ primes27
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes28_prime : ∀ q ∈ primes28,q.Prime := extend rows28 primes27_prime (by decide +kernel)

def rows29 : List Row := [
⟨4959325597,6,[2,2,3,23,97,185243]⟩,
⟨4977454861,13,[2,2,3,3,3,3,5,7,31,14159]⟩,
⟨4999465853,3,[2,2,31,71,567863]⟩,
⟨5049019561,7,[2,2,2,3,5,13,53,79,773]⟩,
⟨5585522857,5,[2,2,2,3,17,71,192817]⟩,
⟨5661492593,3,[2,2,2,2,7,17,227,13099]⟩,
⟨5918350379,2,[2,2959175189]⟩,
⟨5972216269,6,[2,2,3,19,29,191,4729]⟩,
⟨6012271351,6,[2,3,3,5,5,13360603]⟩,
⟨7439220181,6,[2,2,3,3,5,7,7,843449]⟩,
⟨7484047069,10,[2,2,3,47,283,46889]⟩,
⟨7548993629,2,[2,2,11,2017,85061]⟩,
⟨7763701441,14,[2,2,2,2,2,2,3,5,11,17,59,733]⟩,
⟨7798338113,3,[2,2,2,2,2,2,19,137,46811]⟩,
⟨7834788541,6,[2,2,3,3,5,23,1892461]⟩,
⟨8562191377,5,[2,2,2,2,3,41,4350707]⟩,
⟨8846151469,6,[2,2,3,7,11,9573757]⟩,
⟨8973817381,10,[2,2,3,3,5,11,11,31,13291]⟩,
⟨9036489073,10,[2,2,2,2,3,13,19,762187]⟩,
⟨9491060093,3,[2,2,101,23492723]⟩,
⟨9840321229,6,[2,2,3,820026769]⟩,
⟨10686744839,7,[2,7,11,69394447]⟩,
⟨11342687617,15,[2,2,2,2,2,2,2,3,3,13,239,3169]⟩,
⟨11658907441,7,[2,2,2,2,3,3,5,89,181943]⟩]
def primes29 := rows29.map Row.p ++ primes28
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes29_prime : ∀ q ∈ primes29,q.Prime := extend rows29 primes28_prime (by decide +kernel)

def rows30 : List Row := [
⟨11802234793,5,[2,2,2,3,823,597521]⟩,
⟨12961064789,3,[2,2,7,23,149,293,461]⟩,
⟨13625405957,3,[2,2,17,59,67,173,293]⟩,
⟨15736774913,3,[2,2,2,2,2,2,2,2,139,442243]⟩,
⟨18533742247,6,[2,3,3,3,181,1896229]⟩,
⟨18558466369,37,[2,2,2,2,2,2,3,13,709,10487]⟩,
⟨19676576999,7,[2,13,277,2732099]⟩,
⟨19707683773,5,[2,2,3,7,7,7,17,281651]⟩,
⟨21981222553,7,[2,2,2,3,37,37,131,5107]⟩,
⟨22850839129,7,[2,2,2,3,13,2333,31393]⟩,
⟨23592342593,3,[2,2,2,2,2,2,7,13,47,79,1091]⟩,
⟨23877647873,3,[2,2,2,2,2,2,2,2,2,13,29,103,1201]⟩,
⟨25629623713,5,[2,2,2,2,2,3,3,7,11,11,29,3623]⟩,
⟨26509131221,3,[2,2,5,11,13,17,545231]⟩,
⟨26785337149,6,[2,2,3,3,3,23,10783147]⟩,
⟨27046740769,7,[2,2,2,2,2,3,19,14828257]⟩,
⟨27920807689,7,[2,2,2,3,29,37,1084219]⟩,
⟨32450888711,13,[2,5,1103,1307,2251]⟩,
⟨33074236421,10,[2,2,5,229,7221449]⟩,
⟨37831175201,3,[2,2,2,2,2,5,5,7,7,13,61,1217]⟩,
⟨38941695937,17,[2,2,2,2,2,2,3,3,11,13,19,149,167]⟩,
⟨40388473189,10,[2,2,3,3,7,29,73,75707]⟩,
⟨40524027877,6,[2,2,3,3,71,15854471]⟩,
⟨40824702271,3,[2,3,3,3,3,3,5,11,1527299]⟩]
def primes30 := rows30.map Row.p ++ primes29
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes30_prime : ∀ q ∈ primes30,q.Prime := extend rows30 primes29_prime (by decide +kernel)

def rows31 : List Row := [
⟨43717618369,7,[2,2,2,2,2,2,3,3,23,3299941]⟩,
⟨43872038849,3,[2,2,2,2,2,2,11,41,307,4951]⟩,
⟨45293944933,2,[2,2,3,3,3,47,8923157]⟩,
⟨46202197673,3,[2,2,2,83,69581623]⟩,
⟨46531191151,6,[2,3,3,3,3,5,5,223,51521]⟩,
⟨46908728641,7,[2,2,2,2,2,2,3,3,3,5,5429251]⟩,
⟨51897126773,2,[2,2,1487,8725139]⟩,
⟨53567812937,3,[2,2,2,11,37,16452031]⟩,
⟨53681766059,2,[2,4093,6557753]⟩,
⟨54410972897,3,[2,2,2,2,2,7,242906129]⟩,
⟨65427463921,17,[2,2,2,2,3,5,7,13,2995763]⟩,
⟨71848008781,6,[2,2,3,5,67,83,349,617]⟩,
⟨74153335873,5,[2,2,2,2,2,2,3,7,11,5015783]⟩,
⟨77852679293,3,[2,2,29,239,839,3347]⟩,
⟨84948746297,3,[2,2,2,23,101,229,19961]⟩,
⟨87255998201,3,[2,2,2,5,5,7,47,61,21739]⟩,
⟨87323143241,3,[2,2,2,5,367,5948443]⟩,
⟨88959882481,26,[2,2,2,2,3,5,7,67,790333]⟩,
⟨96645260801,3,[2,2,2,2,2,2,2,2,2,5,5,11,29,23669]⟩,
⟨98618273953,5,[2,2,2,2,2,3,11,151,317,1951]⟩,
⟨100173492161,3,[2,2,2,2,2,2,5,7,37,1208657]⟩,
⟨103308219233,3,[2,2,2,2,2,107,3923,7691]⟩,
⟨104399276341,6,[2,2,3,5,59,29491321]⟩,
⟨112756658491,2,[2,3,3,5,7,178978823]⟩]
def primes31 := rows31.map Row.p ++ primes30
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes31_prime : ∀ q ∈ primes31,q.Prime := extend rows31 primes30_prime (by decide +kernel)

def rows32 : List Row := [
⟨115927640417,3,[2,2,2,2,2,7,23,103,218461]⟩,
⟨118750098349,6,[2,2,3,3,7,73,101,63913]⟩,
⟨137603804161,11,[2,2,2,2,2,2,2,2,2,2,3,5,1663,5387]⟩,
⟨146919792181,10,[2,2,3,5,7,6121,57149]⟩,
⟨152874915601,13,[2,2,2,2,3,5,5,11,197,58789]⟩,
⟨168692292721,11,[2,2,2,2,3,3,5,7,101,283,1171]⟩,
⟨174853916161,13,[2,2,2,2,2,2,2,2,2,3,5,7,11,17,17393]⟩,
⟨175132692529,26,[2,2,2,2,3,67,577,94379]⟩,
⟨176007188353,5,[2,2,2,2,2,2,2,3,458352053]⟩,
⟨179781388993,5,[2,2,2,2,2,2,3,3,19,47,349519]⟩,
⟨180846660913,5,[2,2,2,2,3,47,127,337,1873]⟩,
⟨195192751261,10,[2,2,3,5,13,5861,42697]⟩,
⟨209957719973,14,[2,2,7,7,11,13,17,83,5309]⟩,
⟨244716883381,6,[2,2,3,3,5,29,181,259009]⟩,
⟨250527187073,3,[2,2,2,2,2,2,2,37,52898477]⟩,
⟨259726065509,10,[2,2,7,13,1231,579637]⟩,
⟨275415303169,7,[2,2,2,2,2,2,2,2,2,2,3,3,3,3,19,174763]⟩,
⟨278452876033,5,[2,2,2,2,2,2,2,2,3,3,19,23,347,797]⟩,
⟨311712063697,13,[2,2,2,2,3,3,3,11,47,1395659]⟩,
⟨368140581013,6,[2,2,3,61,12973,38767]⟩,
⟨371335727233,5,[2,2,2,2,2,2,2,3,3,37,73,131,911]⟩,
⟨386363079161,6,[2,2,2,5,73,132316123]⟩,
⟨391249826881,23,[2,2,2,2,2,2,3,5,11,37050173]⟩,
⟨394563864677,3,[2,2,97,14831,68567]⟩]
def primes32 := rows32.map Row.p ++ primes31
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes32_prime : ∀ q ∈ primes32,q.Prime := extend rows32 primes31_prime (by decide +kernel)

def rows33 : List Row := [
⟨415878438361,17,[2,2,2,3,5,7,11,45008489]⟩,
⟨472287102421,10,[2,2,3,5,7,17,31,41,71,733]⟩,
⟨487824887233,5,[2,2,2,2,2,2,3,3,3,3,3,1091,28751]⟩,
⟨492717674609,3,[2,2,2,2,17,61,139,213641]⟩,
⟨494782681681,11,[2,2,2,2,3,3,5,7,79,787,1579]⟩,
⟨526511408281,7,[2,2,2,3,5,11,13,13,23,89,1153]⟩,
⟨610691224963,3,[2,3,7,13,1118482097]⟩,
⟨617280951149,2,[2,2,7121,21671147]⟩,
⟨667055378149,6,[2,2,3,61,251,1049,3461]⟩,
⟨704710824913,5,[2,2,2,2,3,3,17,73,457,8629]⟩,
⟨724703118929,3,[2,2,2,2,45293944933]⟩,
⟨754997816801,6,[2,2,2,2,2,5,5,19,37,313,4289]⟩,
⟨779532400001,3,[2,2,2,2,2,2,2,5,5,5,5,5,257,7583]⟩,
⟨810791440841,13,[2,2,2,5,47,131,337,9769]⟩,
⟨953743398479,7,[2,13,13,2821726031]⟩,
⟨1112388285061,6,[2,2,3,3,5,13,475379609]⟩,
⟨1136752316449,11,[2,2,2,2,2,3,7,1691595709]⟩,
⟨1259036730797,3,[2,2,13,13,43,821,52757]⟩,
⟨1392971637361,7,[2,2,2,2,3,5,17,341414617]⟩,
⟨1405628248417,5,[2,2,2,2,2,3,7,7,3947,75707]⟩,
⟨1467129352609,11,[2,2,2,2,2,3,3,17,67,491,9109]⟩,
⟨1580019259393,23,[2,2,2,2,2,2,2,2,2,2,2,3,3,7,7,7,17,61,241]⟩,
⟨1759217765581,6,[2,2,3,3,3,5,11,31,41,43,5419]⟩,
⟨1819762572673,5,[2,2,2,2,2,2,2,3,3,11,17,41,206033]⟩]
def primes33 := rows33.map Row.p ++ primes32
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes33_prime : ∀ q ∈ primes33,q.Prime := extend rows33 primes32_prime (by decide +kernel)

def rows34 : List Row := [
⟨1881237063913,15,[2,2,2,3,19,4125519877]⟩,
⟨2291059412513,3,[2,2,2,2,2,13,17,3727,86923]⟩,
⟨2368179743873,3,[2,2,2,2,2,2,2,17,61,2437,7321]⟩,
⟨2792688414613,5,[2,2,3,31,67,127,127,6947]⟩,
⟨2879347902817,15,[2,2,2,2,2,3,7,11,17,19,1205951]⟩,
⟨3333950193493,5,[2,2,3,3,3,3,3,3429989911]⟩,
⟨3357909154141,10,[2,2,3,5,23,47,51771649]⟩,
⟨3630105520141,6,[2,2,3,5,11,269,397,51503]⟩,
⟨3718266498433,5,[2,2,2,2,2,2,2,3,3,3,3,3,119543033]⟩,
⟨4209508589941,10,[2,2,3,3,5,61,79,139,34913]⟩,
⟨4489558797389,10,[2,2,7,17,47,599,335021]⟩,
⟨4746181497403,3,[2,3,17,46531191151]⟩,
⟨4981857697937,5,[2,2,2,2,7,7,127,337,148471]⟩,
⟨5218735279937,3,[2,2,2,2,2,2,61,101,13235309]⟩,
⟨5245762346777,3,[2,2,2,7,7,307,809,53881]⟩,
⟨5364759977671,6,[2,3,5,37,2801,1725497]⟩,
⟨5415624023749,6,[2,2,3,17,23,89,12968821]⟩,
⟨6041730265889,3,[2,2,2,2,2,1723,3361,32603]⟩,
⟨6211454306149,6,[2,2,3,3,7,13,13,19,229,33521]⟩,
⟨6440452782193,5,[2,2,2,2,3,3,11,13,4789,65309]⟩,
⟨7152893721041,3,[2,2,2,2,5,37,173,181,229,337]⟩,
⟨8000328870943,5,[2,3,41,179,181685263]⟩,
⟨8174912477117,3,[2,2,7,11,107,248055361]⟩,
⟨8463901912489,17,[2,2,2,3,3,11,10686744839]⟩]
def primes34 := rows34.map Row.p ++ primes33
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes34_prime : ∀ q ∈ primes34,q.Prime := extend rows34 primes33_prime (by decide +kernel)

def rows35 : List Row := [
⟨8857714771093,6,[2,2,3,11,19,37,67,1424681]⟩,
⟨8988357880501,6,[2,2,3,5,5,5,127,929,50789]⟩,
⟨9739278030221,3,[2,2,5,17,17,67,2371,10607]⟩,
⟨9810958633253,3,[2,2,7,29,29,79,2069,2549]⟩,
⟨9931427344991,11,[2,5,37,499,53790973]⟩,
⟨11035465708081,17,[2,2,2,2,3,5,11,71,89,661513]⟩,
⟨11877363656593,10,[2,2,2,2,3,7,23,419,3668081]⟩,
⟨12127627350301,10,[2,2,3,5,5,7,11,525005513]⟩,
⟨12239719573537,5,[2,2,2,2,2,3,3,3,3,3,3,7,13,41,140627]⟩,
⟨12763660054721,3,[2,2,2,2,2,2,5,139,439,653651]⟩,
⟨12836737570021,6,[2,2,3,5,7,13,61,67,575251]⟩,
⟨13379250952981,22,[2,2,3,3,5,11,17,1087,365669]⟩,
⟨14641916303149,19,[2,2,3,101,149,523,155027]⟩,
⟨15975607282273,5,[2,2,2,2,2,3,3,11,11177,451177]⟩,
⟨17637260034881,3,[2,2,2,2,2,2,5,97,568210697]⟩,
⟨18455044087121,3,[2,2,2,2,5,211,1093308299]⟩,
⟨20111008087273,5,[2,2,2,3,71,11802234793]⟩,
⟨20291694874753,5,[2,2,2,2,2,2,2,3,7,7548993629]⟩,
⟨21316654212673,5,[2,2,2,2,2,2,3,7,13,19,1117,57487]⟩,
⟨23439624889459,11,[2,3,31,53,2239,1061959]⟩,
⟨23528569104401,3,[2,2,2,2,5,5,67,107,199,41231]⟩,
⟨24517014940753,15,[2,2,2,2,3,17,19,2309,684857]⟩,
⟨26129603777437,6,[2,2,3,3,3,3,3,3,3,983,3038579]⟩,
⟨28739737348957,5,[2,2,3,3,3,181,1470213697]⟩]
def primes35 := rows35.map Row.p ++ primes34
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes35_prime : ∀ q ∈ primes35,q.Prime := extend rows35 primes34_prime (by decide +kernel)

def rows36 : List Row := [
⟨30500013280577,3,[2,2,2,2,2,2,7,7,43,103,113,19433]⟩,
⟨35253596768881,23,[2,2,2,2,3,5,7,19,2357,468577]⟩,
⟨38425816980821,3,[2,2,5,47,167,421,581429]⟩,
⟨44479210368001,13,[2,2,2,2,2,2,2,2,2,2,3,5,5,5,19,6096383]⟩,
⟨46571330499581,2,[2,2,5,130267,17875337]⟩,
⟨52317884766401,3,[2,2,2,2,2,2,5,5,11,59,103,489157]⟩,
⟨61213422340181,7,[2,2,5,11,41,77551,87509]⟩,
⟨67280421310721,3,[2,2,2,2,2,2,2,2,5,47,373,2998279]⟩,
⟨68016300334849,7,[2,2,2,2,2,2,2,2,3,3,3,9840321229]⟩,
⟨70334392823809,19,[2,2,2,2,2,2,2,2,2,2,2,2,3,23,89,2796203]⟩,
⟨74323515777853,5,[2,2,3,11,19,79,109,463,7433]⟩,
⟨76096559910757,5,[2,2,3,7,11,223,369307553]⟩,
⟨76119208744309,6,[2,2,3,59,241,4591,97171]⟩,
⟨76392570609857,3,[2,2,2,2,2,2,23,51897126773]⟩,
⟨76554648784441,23,[2,2,2,3,3,5,199,1068602021]⟩,
⟨84885296460737,3,[2,2,2,2,2,2,19,19,3674051959]⟩,
⟨89618875387061,7,[2,2,5,17,73,79,191,239297]⟩,
⟨94046448644303,7,[2,7,11,610691224963]⟩,
⟨99463730244517,5,[2,2,3,3,3,11,19,26347,167249]⟩,
⟨108140989558681,17,[2,2,2,3,3,5,13,683,1433,23609]⟩,
⟨116503103764643,2,[2,7,449,18533742247]⟩,
⟨126848469231149,3,[2,2,7,19,139,1715373901]⟩,
⟨134921168163073,5,[2,2,2,2,2,2,2,2,3,3,3,3,3,191,11355349]⟩,
⟨138991501037953,5,[2,2,2,2,2,2,2,3,3,3,79,509081623]⟩]
def primes36 := rows36.map Row.p ++ primes35
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes36_prime : ∀ q ∈ primes36,q.Prime := extend rows36 primes35_prime (by decide +kernel)

def rows37 : List Row := [
⟨140737471578113,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,47,178481]⟩,
⟨142307322503233,5,[2,2,2,2,2,2,3,353,43133,48679]⟩,
⟨142500609730433,3,[2,2,2,2,2,2,2,31,67,103,5203949]⟩,
⟨149389981207781,10,[2,2,5,83,70621,1274323]⟩,
⟨159008132938211,2,[2,5,23,31,6829,3265673]⟩,
⟨165041853060421,10,[2,2,3,3,3,5,7,197,4813,46049]⟩,
⟨168434085820849,11,[2,2,2,2,3,101,137,15661,16193]⟩,
⟨178925762979037,6,[2,2,3,3,79,181,347587949]⟩,
⟨180385374178753,5,[2,2,2,2,2,2,3,17,5813,9507161]⟩,
⟨230512752775793,3,[2,2,2,2,31,106747,4353691]⟩,
⟨239686663718401,37,[2,2,2,2,2,2,2,2,2,3,5,5,29,109,1974641]⟩,
⟨260125854015641,3,[2,2,2,5,43,131617,1149061]⟩,
⟨306178659371201,3,[2,2,2,2,2,2,5,5,7,7,11,127,683,4093]⟩,
⟨307116398490301,6,[2,2,3,3,5,5,7,1063,1721,26647]⟩,
⟨333808138537249,7,[2,2,2,2,2,3,67,241,619,347891]⟩,
⟨358429848460993,15,[2,2,2,2,2,2,3,3,7,11,19,5693,74713]⟩,
⟨361292327316629,2,[2,2,37,109,108461,206489]⟩,
⟨364565561997841,11,[2,2,2,2,3,5,7,7,7883,3932573]⟩,
⟨413150254353901,10,[2,2,3,3,5,5,7,47,719,1940621]⟩,
⟨430089224920139,2,[2,7,239,367,373,938983]⟩,
⟨536296539263941,6,[2,2,3,3,5,7,13,17,487,3954697]⟩,
⟨593914915675537,5,[2,2,2,2,3,7,13,43,46679,67741]⟩,
⟨600503817460697,3,[2,2,2,101,127549,5826763]⟩,
⟨615946323850313,3,[2,2,2,7,13,13,227,286709629]⟩]
def primes37 := rows37.map Row.p ++ primes36
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes37_prime : ∀ q ∈ primes37,q.Prime := extend rows37 primes36_prime (by decide +kernel)

def rows38 : List Row := [
⟨643966863870017,3,[2,2,2,2,2,2,19,3259,162497089]⟩,
⟨649301712182209,13,[2,2,2,2,2,2,3,3,3,3,73,15727,109097]⟩,
⟨679253585011429,6,[2,2,3,7,19,19,577,3617,10733]⟩,
⟨696395491240307,2,[2,11,13,743,2333,1404709]⟩,
⟨737539985835313,5,[2,2,2,2,3,11,17,1777,46239731]⟩,
⟨951088215727633,5,[2,2,2,2,3,31,25391,25173179]⟩,
⟨962405741937713,3,[2,2,2,2,83,724703118929]⟩,
⟨1041815865690181,10,[2,2,3,3,3,3,3,3,5,7,509,20054767]⟩,
⟨1174029487714513,17,[2,2,2,2,3,3,3,3,3,11,13,13,283,573967]⟩,
⟨1238926361552897,3,[2,2,2,2,2,2,2,2,2,2,2,157,3853149761]⟩,
⟨1372226516822701,6,[2,2,3,3,5,5,7,7,7,11,41,199,49529]⟩,
⟨1401345270171101,3,[2,2,5,5,43,1373,237359249]⟩,
⟨1538595959564161,23,[2,2,2,2,2,2,2,3,3,5,7,839,2179,20873]⟩,
⟨1801439824104653,3,[2,2,31,53,157,601,1613,1801]⟩,
⟨2546717317681681,29,[2,2,2,2,3,3,3,3,3,5,11,13,13,79,892027]⟩,
⟨3237811125343321,13,[2,2,2,3,5,47,97,5918350379]⟩,
⟨3830538323149121,7,[2,2,2,2,2,2,5,11,181,6012271351]⟩,
⟨4501946625921233,3,[2,2,2,2,47,622091,9623401]⟩,
⟨4964166554103541,6,[2,2,3,3,5,7,37,173,615499879]⟩,
⟨5941035366826969,7,[2,2,2,3,3,23,157,22850839129]⟩,
⟨6027043735173469,11,[2,2,3,7,41,587,27241,109441]⟩,
⟨6269989892198401,7,[2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,5,5,17,133399499]⟩,
⟨7361031152998637,2,[2,2,10303,16693,10699921]⟩,
⟨8421850388552369,3,[2,2,2,2,53,9931427344991]⟩]
def primes38 := rows38.map Row.p ++ primes37
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes38_prime : ∀ q ∈ primes38,q.Prime := extend rows38 primes37_prime (by decide +kernel)

def rows39 : List Row := [
⟨8861085190774909,6,[2,2,3,3,7,13,1543,2953,593627]⟩,
⟨8925278993793241,11,[2,2,2,3,5,13,21661,264130589]⟩,
⟨10389476529713761,11,[2,2,2,2,2,3,5,23,29,32450888711]⟩,
⟨12458723489217613,5,[2,2,3,3,3,3,17,2897,10093,77359]⟩,
⟨16875081675650881,13,[2,2,2,2,2,2,3,3,5,11,136273,3908867]⟩,
⟨19125556519918081,11,[2,2,2,2,2,2,2,2,2,3,5,61,40824702271]⟩,
⟨20847858316750657,5,[2,2,2,2,2,2,3,3,59,191,12281,261529]⟩,
⟨22170214192500421,6,[2,2,3,5,29,113,112756658491]⟩,
⟨22415398357688737,5,[2,2,2,2,2,3,29,31,259726065509]⟩,
⟨27362254540091201,3,[2,2,2,2,2,2,5,5,19,106739,8432477]⟩,
⟨27395325377910797,3,[2,2,43,167,953743398479]⟩,
⟨35155077044989397,3,[2,2,11,17,2113,10733,2072363]⟩,
⟨52016435676012089,3,[2,2,2,17,47,223,919,39708497]⟩,
⟨56621263321146353,3,[2,2,2,2,35327,100173492161]⟩,
⟨59649589127497217,3,[2,2,2,2,2,2,2,2,2,116503103764643]⟩,
⟨64082150767423457,3,[2,2,2,2,2,43,46571330499581]⟩,
⟨69394460463940481,3,[2,2,2,2,2,2,2,5,11,19,601,863225123]⟩,
⟨82777720757144341,6,[2,2,3,5,19,29,41,131,466181959]⟩,
⟨89455004423659313,3,[2,2,2,2,97,1279,2609,17273021]⟩,
⟨96758771543686753,5,[2,2,2,2,2,3,43,23439624889459]⟩,
⟨115846651946400929,3,[2,2,2,2,2,7,17,19,181,8846151469]⟩,
⟨148067197374074653,5,[2,2,3,3,3,83,239,4211,16412467]⟩,
⟨149832750683283097,10,[2,2,2,3,11,13,19,29,47,127,13274137]⟩,
⟨166242935471754241,17,[2,2,2,2,2,2,2,2,2,2,3,3,3,5,11,257,3433,123911]⟩]
def primes39 := rows39.map Row.p ++ primes38
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes39_prime : ∀ q ∈ primes39,q.Prime := extend rows39 primes38_prime (by decide +kernel)

def rows40 : List Row := [
⟨238495197879143209,19,[2,2,2,3,3,3,3,3,3,17,33053,72778369]⟩,
⟨276696631250953741,6,[2,2,3,3,5,19,3041,100297,265261]⟩,
⟨370244405487013669,7,[2,2,3,3,3,3,13,1360283,64620583]⟩,
⟨469775495062434961,19,[2,2,2,2,3,3,5,7,151,617280951149]⟩,
⟨473000157711296729,3,[2,2,2,103,107,5364759977671]⟩,
⟨542584411746660593,3,[2,2,2,2,227,149389981207781]⟩,
⟨549675408461419937,3,[2,2,2,2,2,23,79,2789747,3388727]⟩,
⟨556338525912325157,3,[2,2,7,11,13,37,658303,5704499]⟩,
⟨623293182848475361,7,[2,2,2,2,2,3,3,3,3,5,13,1264909,2924723]⟩,
⟨715668470267111297,3,[2,2,2,2,2,2,2,13,430089224920139]⟩,
⟨722501809616926841,6,[2,2,2,5,17,29,47,779532400001]⟩,
⟨758399801407611361,23,[2,2,2,2,2,3,5,41,71867,536220731]⟩,
⟨1232793370966841921,3,[2,2,2,2,2,2,5,23,181,769,19973,60251]⟩,
⟨1258710725115650761,13,[2,2,2,3,5,37,5281,53681766059]⟩,
⟨1459574594862075553,5,[2,2,2,2,2,3,7,17,19,773,1741,4996619]⟩,
⟨1486811410142377153,5,[2,2,2,2,2,2,3,2197703,3523592327]⟩,
⟨1746518852140345553,3,[2,2,2,2,109,211,4746181497403]⟩,
⟨2416923620660807201,3,[2,2,2,2,2,5,5,19,159008132938211]⟩,
⟨2996287199342356921,17,[2,2,2,3,5,7,11,13,19,31,173,3061,79973]⟩,
⟨3066290411598855013,5,[2,2,3,11,13,19,94046448644303]⟩,
⟨3399426377632056001,11,[2,2,2,2,2,2,3,5,5,5,17,43,25367,7638497]⟩,
⟨3442404051886487041,11,[2,2,2,2,2,2,2,2,2,3,3,5,29,59,87323143241]⟩,
⟨3902095192430070721,19,[2,2,2,2,2,2,3,3,5,7,29,29,38749,5939513]⟩,
⟨4170165570896115649,7,[2,2,2,2,2,2,3,11,13,69029,2200312927]⟩]
def primes40 := rows40.map Row.p ++ primes39
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes40_prime : ∀ q ∈ primes40,q.Prime := extend rows40 primes39_prime (by decide +kernel)

def rows41 : List Row := [
⟨4611545283086450689,11,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,7,31,151,715827883]⟩,
⟨6670914925963435577,3,[2,2,2,11,13,17,47,83,1777,49481981]⟩,
⟨6912010464887165201,13,[2,2,2,2,5,5,17,31,223,59797,2458949]⟩,
⟨7226904352843746841,11,[2,2,2,3,5,17,41,1613,53567812937]⟩,
⟨7331112117637315613,2,[2,2,11,17093,22769,428109569]⟩,
⟨12450751815271172041,13,[2,2,2,3,3,3,5,11,131,8000328870943]⟩,
⟨13743842758264589849,3,[2,2,2,29587,159209,364711657]⟩,
⟨14402030644704405877,6,[2,2,3,17,29,29,29,193,4987,3007481]⟩,
⟨15576974348063186977,5,[2,2,2,2,2,3,233,696395491240307]⟩,
⟨18093927039368350337,3,[2,2,2,2,2,2,2,41,139,554887,44701249]⟩,
⟨18446744069414584321,7,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,17,257,65537]⟩,
⟨125123236840173674393761,19,[2,2,2,2,2,3,5,7,17,421,26209,353641,561377]⟩]
def primes41 := rows41.map Row.p ++ primes40
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem primes41_prime : ∀ q ∈ primes41,q.Prime := extend rows41 primes40_prime (by decide +kernel)

end SourceChain.Lucas

namespace SourceChain.Branch.Book

def values : Array ℕ := #[3,5,7,11,13,17,29,53,211,241,421,113,197,4112281,115552867011475073,7717724813102410325464352397215227681,257,16001,37,41,401,137,1697,55609,19664190095164367153,4129,99905622038487077405271506542214678585059160214676636928719821310147921566759686401,97,1181969,61,493431386621756135281,7321,6304673,22974864931786081,193,2228957842262951197934756066684920769745080717495763357756967413121,15361,646865837196212646763762881437950842899985729195216644765037580292225779328617942698037982511089901705667281571049998771348442881,1217,400122486940787147999181461470736921633,1409,151,1171,353641,1033,60533377,569,13743842758264589849,7194853621342903338355586924191399786761233,1601,18688757632488775883187677750812850878068404177714129981592948018646840729047894891521,26209,561377,49657913268246841552321,449,2113,125123236840173674393761,62561618420086837196881,7827912198681097295103616102752764125437862561,7673,162236522252457975028052923132318011162708097,2699393,56621263321146353,3329,556638387482048346135335955904769,7489,917022648605700702948857502939222229286127753612116363221342358601409,94327381958910914052230216188205328403137358629776456027640116084131982709355205420239750914488474783575150526981482623088776075120653179739904001,641,7937,293,41761,228929,73,89455004423659313,1883387349805517837093555006299676370496624283779449861868792435793,673,4625270337900532391846542559758861441,21283620033217629539178799361,941,441095375230154744099833123795593366182225380523410803383720889997479073,233,189977,230512752775793,7681,3998526581582383182280807681,577,3269562831821985940445185747256088062746306721981429946151873,7118049394242586493660442376235077953981411193256365678341361395812027151850352441997853663902028638388345675000581348994698241,3661326617270192771894064313412035402634390679291894551210995226348653580566422534658262291450011194470875195266446547339236118225358268023061352961,173,18913,184417,64169113,1288034437847173889,5233,18353,9226001394955285834171039052890395635589848681065839669076111217089455952985749153,128307953,94671579524643713,12097,15377,165553,5857,25409,65537,80897,298049,2633,840280906586397177375481297842779009,1587969641,7767083055576158315189761,1243867612210686020600978024376885740307280908193,11969,2432561992609820045445382990656325554296953856263418135892867398405400465027105291704237519649089,769,17393,3645647152536449449389678587770548505854286345750814387417333659048492723969,174853916161,1232793370966841921,7478102974588990525347431260307209833246627841,2689,64887948878868851227673158538515522686147263510848599761905506294373632850362384179969,4261,386363079161,6213675331881778151093084849,6113,353423398102336316209001238457296481308081243479886914711761,10497698686194177024992648676821349492914731915566074547782354325627875394272972213586167918935617492722731570721936765746041473,119101,238201,691947761,89,18793,962405741937713,17931672755558360573220514981653998111809,27617,1944870954483274610313854655846467284537936439120732091728199005134637942291030753,334701318781216433,1743928876683703217953925341602535404747476672767004081474965072433730653660033,9411846741489486295830077065750935682080639626270374186666978301879502695919303128041,1499665279440945383810948232720366727529627232539690885262937173164075993732769599489,6784935622623519530996457880485775803641186208734191080996975239033844745495571658557734093784565158512429294827539381601379088993,6964979266142167474343496737477729,12544849229548598718094944641,41507187614542401846943822833974620707662869131546896706197441,1069,1669,1889,53475234546062967608343975181729,537299129,81063559130502063545619841,135490734410400092221340100073189234962121924685473,345455934592107274128230552904149597987009031660860073233208396342550442199520607167141609154338195330561,557,5569,25657,1875793,1505698954492266307939933189753964249308653419665410862878863113324577089,4632458802461936442001,22721,1888972717442637056259226504401221891681,14220474756418376805335856912988399349874709665764163648948758338314038544948675137,596419,1192837,3581,1073881,12119891336053127161,977,2097607634964862414796027469722823786321724193,10273,13241,90576121,8689,3131619789749207485052417,427962278013066943897859520351773448285633500798339283709441,171660017369351078855763410683774517504433886515357187998736200022494604217612776844601680683366902427635673369729,19,79,157,2688377,1297,142307322503233,68134087338311652398492776425866401,9284507714849360459440210288683327856574429664985592924215534149652801,670833334685582048809337325168759018537056252805417064224635712087549704292831206057721799241590330916080556088333334076528247485561848193,929,2897365982257,4187607606525652553739648137649601,1873410337720367982541879085222308392353432104272066168330806881,4263616103417312909639998907903137146582995889491148337234242173595865810294787735791129324015732093148784326990030793484687862891713,3511,408211,2153,79778652199016833,467381435917157872582122106847957922900741121,436890813279968702118274669054015863020922148866137524154227782125317536819195536319191041,31,4621,8821,81523681,179,61400063,21981222553,25195041476746927903123500469639239577,2657,521,2801,170045165556862353070769,3375533395896989085995753262212119641193403630219141380987489,4513,1641013078963353392161199331910435260862960963960540355162569520131532690728933966266032947602793146132545865742872469601,3121,250527187073,14377020295575091134229191348504413013339833,433,17919298551511996301717017984451644889960566260350532530290771385109628191165833947760977,353366276339896558409817277595521,28968654581061754841148189114002215390487937288558342006702486382273,67,324753511714757186622930811099123420100291467757300152847858689,485352492145972861573049960210329437269097569863235286790671062797228904617634066740966838507309194565292949019992441835339775233,8681,49477,582409,23598799366943873,321890125642414371933129862358702881,10177,397,19333,195192751261,2996287199342356921,201285524885495379599119250691821,40299880649494553467772900497974675692579054322195763650278935244940629041,2129,89745551922388613966946011601268222838795943316511724923433822291175894546077063705624452481649430099742038519824536462929220808926338781302017,4241,249046062414326946138774973161553,3701,10181,3340922748144626191989473334956524119888106077898327766956281636566704417,3761,754997816801,948591290218264062354658807313,8641,27361,2199835127285364407752611800795161687906616782542491041,3137,172459723198054089020979195070712616248022476178484238539865802756254942455489543782268524055850376180141323747574028750913,542584411746660593,20508776733455150102088873928389183344049367336394844514607708681377,14614211251061239023445458757786549435935328539298173337135856435729760273007900947451981430825780566592606832609910716484718003185960652993,662108769483001933114767648120700673,4339,6763,4365089,58689313,226049105920016995094321394181517456074248221133746444193737153,11877363656593,6553,1298772730829299476907441,9527000988961,70378857253351882985967574016523594779216260140415353684677761,181527495687308690085741121,679427457536203609863609837383373802625274840094753,45009308741338017893410978393089588684678893733867019274745662876528777716679142438881325407567389694017,102127495840983112389432297097465264668824250937376195773757094401261473624806178193722601647063778028136254278299973676193,109,149,1721441,584950477,4390748626615526462911681,397498422724250140597341753731887636909483367713,2273,4001,1193,6041730265889,39189201249807916863199685146830295700677133188913,887688639877613015206273890108442188045118664813119151824583304904679495559125018997100665357129843841,757,1693,123994562181742563042568311521,21169,155179729,558537455998933017361,3617,257562603438228245101244873828614130972840208353,9281,187024220397764387214322630109494888016674158015957815348408012840225295521531039245650854731894721,1153,4993,13690744483017624183499211987583512255592466052635057508929,181,16381,12424126725781406332636819946329644116889622862987060635326821929555813698781304191429520055579406527817820480089490053175343281281,1777,301993,4289,22817,123601,108535748702566399520689316189057,880408851326393660961478282810001260853002699219905164898770393898598081,2015916113117971227953420344281531742914096367293399004299536418768996434814788385894360394606339698257250581301582263910316134531963025431169,3833,15073,563377,1486811410142377153,41599224530443736315714468252770959458881,3460990963068543788318478332702071449263686113880287283618415623822018626740626561,10529,103308219233,6168755957108583181137121,271,541,547,127,293767008205120812589123795560552382696455617,11584581376354485471557313691349677722801732537784533376763566482635677668349331844973436853000209281,229,457,2017,1108001,8421850388552369,28598135646686720794946336100494312161,1635706724932587412412160255270995562856865668119567223517089265224036355521,14414377,951260809614549424801,16181849731467494879160372005465355361,27889486577359700259785795076788348470220030317212419811066577534301150202430721,14281,407865361,125219535036353,10433,68675120456139881482562689,381426996947005979242528716777365788763430505844583244337725610588033,19218482810293493844744294552858367392070048142843738836802902378422155668146507562777326091994009815413592123100230646663367856431099152789761,509,1753,30841,61681,452359598222466481,24074024247528388167576589758359633,13313,25162239609854878735107676986686761462785503853261641505505443802817,1162848502575665407877735273091446482639988523274413817647392514146608977537897166502144690332517261613088558245927013882413622277187466220737,10995797,2798138201,13009,561866248354031194896649,10321,82732508951939612223337060335657792971982638353,83970959906676103909274754802073382737638452187728250184520019163703553352225062215900806891167431968990753,7237284223771534561,18749,14231295458674729937238702230959361,11616697,617835950261219632321,4166512161403068873565453169021488577,4535754752736756101553930457238715027545968075015175088453112661544983199322296833,21947876186297995860924023967464223505708211050431899314908790293571231597441,2203,14321,822346121,16316877767143882024016993,1586464010713963662639313363916155776281221524534913,47362423102095177163442431660463160816955939243750045930127712804301569795439498715243433780696572697040321,199,19801,9967081111681,784119601,180385374178753,3024260707038777360639558573762398401,18292305648277371090416548905214671319888751261504437111487552588169916801,18433,220383826103219317009761498186477377630668017742208472815613303875375402194074284568729312824677036419341813474459023965557103093022250881,11687377163155081378062833,78951785703318894420069011500053108299508313425707521,26497,470497374475811584106838042834858460227816922532717915182845084735208084977622090131658661279595879553,1489,8341369,4150962701,857,2824480085600383462709273,103702739702710383928040443059501786014141143285010417,274642246469556894456578553014037146696134232516953460953220822827840286557913834545096371489707756072035343041,18148683923657262593,42184487674928296175029226432443706497,297576451273,198703161071655140432408017,152631301109625881005146784321045318083828214161010245793,2271450975790965936473016554532420148974384936751327562591499992018155358993132967332990304232739249468856579721537,3254838522393826169876953820320953492451130180935382645410869380214311694529,1613,4855955473,7303489760992139756753,15649,347596970760601684323935687665490577306418753,211281053352060857178917155694822714894788065917548191446350185500037027803320166739709474131400577,1361,5801,989753,15790321,3217,176007188353,641199135402615924239606983201,8477037757547674018173662746135117795230001565411230705633,10930659372344727531590558182330562586336899381951468091365234466219994655649023954063583070794611042242868021421377,50778401,474293619493689004909793,10370473256229560952981482990365800156047441757484513,7468361743745423226067326384265476976817739180629160106286472509355611963533057391900455704888024913022833969906561,661,1093,335021,3350209,6700417,370517909807639998073,411139250881826814001342123924611330084817,12592805458400163594293065308418857468583591196636592674943192786916744940114143059344161,4217,905917,3705174674261249115194993,5633578528563711598833668926189247406779325697,205441,125927453175623421629528686150557142527364848094836826494659946711769953678110528433102538172517305464321,84411598081,838272693000455445233,352264735755313361702568573284779025321857,329933906286108498408668248223199689029276206799866933653987379296349139630979410922711041,4489558797389,10078069097606481976608661,1129,4388406607882249776061796836534826192913079289,82527618644355656275153847184079123981768820617675736701076082596096546510018215699480687394175597841,11323673143377565191830249,281,111641,20291694874753,7748365712589468217549663865281,14657,42447080028628452545582822603096368228777195316695730561,145905265927174227633364319744339758999249642740244013061482509145067257768376697350378158243311826240962026653146145537,11453191709126773160424973529150839575078413056561,15937,11889803185366720568810568225203744841778007653117582355543393480256346832290612207114172744210046881,953,3449,26317,119577209,14177,23995448407225207553,353,655664559031602210040326050733381165002909537,3049,107137824809601722398457487435315127634317713233143169175628879082879180701541020302729394600321,62048964983840161,84877240232489112094860184801,74069058005451887929788011086422252995005925228548009834264498241,28124596626247905208744295540481321566212886555342799119596371538236593210983337916420169755457439446180680750146318029246764771157658881,38737,11939,262657,525313,2379720339629966361601,666243399393948523361168764927902578931953,2644977262499077810387282470237711995263471188736067366789709312534612175453963465633,1721,22123902097076807561,8213731212867325899655285465250977829515937,16813587181805823537765074152917961366455693613302291301518818698828244452272950289029406721,4278255361,1429,14449,12809,2931542417,691680297493,733,505861787165090399116540064712460057,7763701441,120550120114443550081,29064662919213534807915790950055823112961,7193043546370342726641468240645076951817780851094021791763064900395439399041,13681,11726615883489388640157671919671007314089910343863057868929370146318273,277,1013,1657,30269,526511408281,32613442711707689878433,3041,786631958697652438831193562322083964309633,1310075855428089990097074681483717758071722081522441410305564760305268296313072145189361352833,22253377,3583,3917,858001,308761441,7959060565069,337,4544250261234827468296289086591681,368082858001,270969980707632493716001,508129622454634780898915629707304409142904609,43129528327008644417518223996680705017649777818195590277959262969683450498455923443529846864001,29009,83747682511240112862523013158260564494977106034813862413685537,4436215251821567366204649866290218717354102623520163996399057402884678303212442100146699783438019319081671147146066426820945183377409,123121,246241,279073,1838279182529855033281,35018345626141265063167533568856785104577,19553,48167125431293957529574410585057859764997936316430720465911400784591114859798081,829,5153,54410972897,23026856592301,2089,17209,395995454830129338871596638851345119057417309853462582723431681011425239528859191073,2417,25913,107367629,536903681,1522075977076192583593,34357676207701889000917434136040226118931363108149547344098833,283168529146709,807953745033803576103514885535993219393577073077152212690231237560901831140112020228930611365277383529710811581836849914791777,2444030430065584610505054870434033,619960240887777952647069496102281743912393728509511080349915871809,123524981955618209102121703517386755444435748505573068421204996144723560527668557653528577234906638838203468279861387839310386267004899137,27046740769,207376571,4562284561,593,24677,11658907441,216620464906010893554806009622313861921,93848851632192594245298227417452425585738680133553643110507806614814279896641,5581,384773,274177,67280421310721,11333187125155382896279661826666580560165687961849,137089,209932473673423560647219674207576946382736456719661482414985088936758684027018649795084177390094482567684244481,9337,805109,2617,1079668329729954313,15966810297772384329710681844262687928663041,516505342216074970642977024919768532571182804792805035868288477661350068032302049,8929,1499884722325604980921,1861,2969,8849,312709,4327489,761,13457,5245762346777,7618499151663363103629928078481624242561,167691573031702023086117992823838114498668130909959626598384734716920813490472133249,23609,354689,2664329,2879347902817,70029728129998128017,1553,7793,10348457760130261897785918810608089729,23873,1314094277885846316903858278592659323772683382218889898956702813568242305712660053697,487824887233,184481113,231769777,148961,24517014940753,382856064716627915987393,281826833875949555332423949301906125050497931866401,16481,3960291728279106532976401565967549157849865429098806647535331187798654277285048010449019637369082968801,19676576999,4457,85837,2137,115200880563166633,2683552905196218845491506153589839889,29385377248729895248348263620279784770427147667085887779283077134497423255616167681,313,1249,21841,71,17041,301331,414721,44479210368001,13537,73073803463133916445473,1957033586574632140804776938123364752262285108692736001,3035945588111373157768323805888114332877153474142213247488982112211595898117467325209906657984038037809,10169,181549,12112549,43249589,3361,88959882481,101653,500177,1759217765581,229153,119782433,43872038849,1321,54001,29247661,291280009243618888211558641,7484047069,140737471578113,11538784452632428554938653847635834986522978040872497393,76956969960412251529839553933497201132644045477937417522458297246589148012301974191768765932215886905987993436161,18446744069414584321,2190552672971842159779441980333,240232550061154375140538263818470184549212187722281895005432937332097347601,7361031152998637,19707683773,4981857697937,340801,2787601,3173389601,409,3061,13669,1326700741,78919881726271091143763623681,15358129,586477649,1801439824104653,3261963957168059018184049752837732202913388824447203564159898863893952703558534110642546259122995261510131626600401409793,33975937,138991501037953,183076097,358429848460993,131101,160969,275415303169,13649,59393,1136752316449,82280195167144119832390568177,4554106502298535862360430823566119153,11987654127812570843668835709903607203298402078883009217063011063900158771201,1181,3541,157649,174877,5521693,104399276341,394783681,46908728641,1709,3456749,368140581013,667055378149,290657,3770202641,209915365624707551153,1141629180401976895873,18049,1411117419206326623003656032835553685249,13374909655962250431848968567655660602656820874181318472947523319937229353323050921633,40388473189,118750098349,59649589127497217,5704689200685129054721,721718759245280771124374511713,338119943138496701902481930539736422806437569884564694667593441,1277,709171400880956953815147144280275719366098947928568983537036796717989184539717453347087050545510698561107188986763218812701825718417,51481,34110701,108140989558681,7393,1761345169,98618273953,269,15152453,42875177,2559066073,9739278030221,383521,2368179743873,373200722470799764577,5415624023749,70334392823809,84179842077657862011867889681,148587949,4999465853,5585522857,472287102421,6337,38941695937,278452876033,9929,649301712182209,9444732965601851473921,20988936657440586486151264256610222593863921,101,1201,8101,63901,268501,13334701,1182468601,69394460463940481,11699557817717358904481,8317,869467061,3019242689,76096559910757,84159375948762099254554456081,317,751,1789,1879,5049019561,381364611866507317969,604462909806215075725313,12746299263680316361,3313,1102013144807804291696373597868553,12421599112243676918455110073020589081725842020197916068550838831466692096273,35253596768881,23297,4499121978976742230520327600353,54058799293657316267040489156594777046169426708854228843539709519862739363382081,3602561,94455684953484563055991838558081,3618757,106979941,168410989,4977454861,13121,1438057,8562191377,12243864122465612155106392056552353,7331112117637315613,8585495987439087238590273835310879017,3169,268088564562981126499627292572035827095723535783497722130167979612550443217,997,13063537,46202197673,209957719973,148067197374074653,25629623713,1538595959564161,1021,4421,550801,23650061,7226904352843746841,3855260977,64082150767423457,1425343275103126327372769,8431761661161438888420927666353209189417575720906480416972852030401,142189209421263814761980263938233925176468356160101727344366393566363034326850565357729959296407824921680354070228441692540750752380801,3727,517207,464882392204495710793782725897,24400586399087580861814770026917654632442442292273850817356656667468614824641,349,29581,27920807689,22170214192500421,5304641,275509565477848842604777623828011666349761,571381,28999489,579017791994999956106149,123794003928545064364330189,1801,1681975122423577,561117350385742538622819841112581983617,11777,56490616155164627861753576038080971816104410419916661440566099052613965625732679941889,936802513,852690935009367331570321,5356884004812173584990558045584260660984513,21912869987863610684961416416247766159624637794821379666058547127254341130294813451795130463617,168692292721,469775495062434961,4733,8861085190774909,556338525912325157,43717618369,549675408461419937,3970299567472902879791777,373,951088215727633,4611545283086450689,1198107457,23592342593,4501946625921233,181352306852476069537,54721,276696631250953741,2416923620660807201,442499826945303593556473164314770689,389,3881,4657,5821,3555339061,4959325597,394563864677,17637260034881,7057,273617,1007441,375327457,1405628248417,364565561997841,42373,235621,8463901912489,15975607282273,25601,82471201,432363203127002885506543172618401,809,9491060093,5218735279937,600503817460697,53425037363873248657,8161,40932193,1467129352609,737539985835313,41201,17325013,520379897,473000157711296729,117070097457656623005977,928513,18558466369,23877647873,21316654212673,715668470267111297,7416361,47392381,146919792181,1041815865690181,846322657,1692645313,10920513604018498900801,20946001591429012199281424246257,361292327316629,4104250467013268641774785712465092481,4576788994967703775954738757036846802641536954639627486079714236494401,11485924281549369234496627877957454963728229632218353482665279191317633871260150097042339113093103538582938729001753135172527679477944773147137,843589,8174912477117,23528569104401,37866809061660057264219253397,209924353,4261383649,5669,666184021,74323515777853,1746518852140345553,171857646012809566969,109121,148721,3404676001,11035465708081,2546717317681681,3109,1398316729,4345052821,167773885276849215533569,37414057161322375957408148834323969,8377,58309,202933,2362153,15079116213901326178369,10384593717069655112945804582584321,5897,1881237063913,28081,24528469317392104137691017211873,2753,90289,9036489073,461,5981,15096281,1021622741,7834788541,8353,39594977,15694604006012505869851221169365594050637743819041,21061,348661,1112388285061,370244405487013669,11329,84961,765373489,4667813439458532797392797231517680422795032583489,2381,9521,42841,823481,536296539263941,23041,14768784307009061644318236958041601,3389,91961,4036962584010807014809213,1339272539833668386958920468400193,37831175201,4889940029309876547089,9200725871078697500072796227876997617,2953,802333429,6027043735173469,197107422273014301919781414466039325387889623676342705850752210599969,7001,28001,96001,3775501,1009,2627857,269389009,18797,26417,72118729,140385293,2792688414613,8988357880501,1238926361552897,153493852935069965774132909261,93461639715357977769163558199606896584051237541638188580280321,103,155283675632246509873315816279846125928096585866429577,2775453497272181715273462836037808748084857046476900661580444858121520917107336570416521607495948270178823606824651694081,23,367,43,17029,46957,96758771543686753,42641,5746001,2400573761,65427463921,269665073,642811237,2745098189,810791440841,12450751815271172041,308544695409769427309,16875081675650881,1597,126848469231149,679253585011429,75041,333808138537249,55713936676851610476680244001,1113767094422199900605896348724787045161997478687751948513969,589170112941488293312610385933788246576176640481392473,23493035859669127359385919894919000632187193133396504368165489641990099559936895846699531975052770242157039059121,30241,49681,165041853060421,166242935471754241,5441,335631827046798245410603730138717057,63406006407727721042109834220642811713,189061,168434085820849,206875670104957744917147613,14185020633152563075061540401,921525707911840587390617330886362701,1097,17761,21673197913835446537262350613501553325771003201,6920775181624929578903129237178817237936409656835738956462710604256004718534870674828608298122017707579394801,5770338946481798744593,17631969887860014158574508770817,1408349,15736774913,492717674609,12763660054721,1251163891299967635860272509229764287909,4481,557761,736961,5641,1768141,54865357,180846660913,1433633,91063517,561089862628529469701880307617682175171538701774485416358584106265670728689,51515521958192809938521,63600644184214604084004577457965788910273,159212745613038181751624628030209565517161234594980831607080010393284995417256229528111243669008641,25741,958673,3426853,9467173,4170165570896115649,3457,816769,1562985901350085709953,1422346738975853644793916289,17401,168781,244716883381,3902095192430070721,19602880710043505617,23877558370585153535255125267231814835993843079185883107034076803873,540961,80513,6152896135288560374679945371974689688835168151742564408104565373600581564260451457,12961064789,14641916303149,27243386602395588437243602121,11011808951971745915313242336927641,4373689270176379261201,130530323901899210670077,2854495385411919762116496381035264358442074113,7798338113,179781388993,84885296460737,643966863870017,27362254540091201,237157827243967596481,613,2582029,4260133,318194713,12458723489217613,238495197879143209,13553,74153335873,1867935023317328048519811865525337712653538206737478396129,37201,87421,52597081,8973817381,94849,13306320418205909319940605309019024034703545187073,2790467761,5941035366826969,2203942033439148343973,332980200281970359508067789877,182687704666362864775461208552445184771578920961,26041,34318485953093111210863847403981480524081115693271123393,6867341786146443315507509086333997433932017873798273742407622008127565591106140346340482896024183075731479600338226102197617,504337,994769,494782681681,15652605325219818652993083172107461429783643502979960839389487552451781198261880337,11941946443460828795321,53520547987224907100811257670383658935233,4739736041086669889573034255407091154357214036757728645717654099980054192959552641072787013153,252169,149021015652571697,21937,1121418372939176782599969128014884161,90309109962220401226924060850589380662266320779234729050150907284124806732167404815400993,207973,30007459254393181618012897,7971862004867103303293462593,286721,446960641,96645260801,3442404051886487041,2715862005931406599419575483412481,1933,3221,169373,298817,209160253,115927640417,3889,30433969,1164777409,3718266498433,134921168163073,1174029487714513,653,9781,7807049,4826612561,9716134201585679932947173,11692013098647223345629483497433542615764159168513,12239719573537,18093927039368350337,25394524415842506913,378321539354637595471013489406983903120592833,3301,8581,391249826881,415878438361,3630105520141,12127627350301,13379250952981,139,11953,14767689550320172808742174828062347720350769,2915547797343721112173446482628529057775979692132113,147293,600383517569873,876991917304083244587514049,86816188771730653402140473645202775788392479972615841005096882561,78104151635738565573205547412192837010715823989048378002761777408248143171118106411149302923371509877106978188019274329901855297,75005713,27395325377910797,18208260781190156536114609,187072209578355573530071639244871112681892570202113,281628016354904431478510533593869033641681189181273251772550096841,48347662051812446168703987750911398933823307609762880922610079512479788271562174797105308368132142448368609286874842462216353601,47886721,677,180201997,1259036730797,615946323850313,12717361,1392971637361,25309,4598533,5675149,39291697,99463730244517,33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689,6173,13625405957,7152893721041,78191834471645790289,1673815085186574700322174232069942181681,175739665310505752968877740350313227534889,76992455737880111678834380363769597093482026734993,21649,158265532035547575424578551524475829192379018285377747289372852880057156255870906539301566652538289,82129,10389476529713761,59372021171164475019217,565288195624678452623377,701,1258753,441995541378330835457,2724766004649595434157241343741767729156891206422918570211139111809,709,12037,31153,5397793,94789873,20847858316750657,8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761,31815461,1301260549,416115013830990336221,11575709336636595278866333,588850381287433028279084110474400181861465037,8369281,9413,28739737348957,178925762979037,3830538323149121,95016376135553173181,106646454159157789533685339377679881781493,593914915675537,889699724270954868382634043341555740249741984247578510445178451442481793,5080081,4209508589941,12836737570021,19125556519918081,76392570609857,1335570346574631363954390476479681,150694033691619684005414159415168873741594385552181777,89915373937922777877614505795576574280561874130802566460033,754141184576632319573058013038867081321765238019541532358513721115644687771751485130788145669957548435529729,29246281,567471221,1392776941,4964166554103541,1258710725115650761,29761,22415398357688737,5237,551353793,26509131221,1819762572673,35155077044989397,3308801,3853249,487073399939357470433,163875530636702837695009,2673989784183378728255297,220079330589145989807908723201,3435950210316335724157758000789490561,153787279330237476887106331233239525756635010497681,3821,25212001,5972216269,89618875387061,1833085153842665442652283234165143433597,20844252715379252090938485003447004944677,349621839326921795694385454593,331192380488114152600457428497953408512758882817,773,3089,148997,14402030644704405877,635283689603233836449,378791300027089635677652285973,25564774360363212740382247547878573,25507121,6137860582157,1453877963178138896046426642058339479766721357185952218845250161520480654019427312503941108372323925802584001,446922797165879996988289,348600832510164104640218533983454117519115497269215760833,16052884545296716664280715182088665415086739748245102256290222454859772525214136585256880380295870767596546451383960961,2341,468781,723447661,8925278993793241,50177,101921,258721,4729,52009,1079423677,152874915601,51480369709170501304394118553664009,3862163385805798697201354795194661512726441364448411929,311712063697,797,12452641,76554648784441,2099073106303095025303885460879717918033130293,1008116715344410461444141839610180239223178503751442552629,81402281175658876844881,3980974094683705339140133829525920506133409,15459977136759093229234321362311905728807791847306230604741859898508032222237817238249601,3399426377632056001,4850484222084371979240001,129541188208935646963818844716591986208974410651257601,10453,132661,192961,214473433,71848008781,175132692529,4126631533969610752526181761,588943501843708599443948572545716455743917429442946085514657968934735722314417529833656361841,9810958633253,21597468549493958664902504331670645757,28474083676894571496726280348891354240661831606009,116244395157193581337282640791798084114394917399572436767868837818708235649281,821,269896441,61213422340181,82777720757144341,758399801407611361,454849,667441,40151873,52317884766401,142500609730433,6846308393020964165241534187187578280122560160805821004078877538585253503361,18217,318781,853669,6542857,26785337149,4940417,11342687617,703135063886107310322869668180880900631970395041438633085656587740154733922499375339477804972453889,6689,2039731321,8857714771093,149832750683283097,3066290411598855013,127681,1130641,755667361,11657,95110361,18455044087121,6208568179870797401,178325724886188112393573476458482965256782477560753,6920400848110359047653995057624941367485834954585997077,58000315023317303529268318145726929154291882913793441,2593,490630573264854648428173823549723249445855197047313870202916304686153884981695886334055576451809,99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273,853,189997,266677,1396429,18369973,40524027877,20111008087273,4209809,13012913,992005069953996722026755979686303668059315249,750305988172977439124935900508680523429897046359842693070433217278337,129001,370661,1952201,4538991421,260125854015641,1401345270171101,68016300334849,31249,598193,35695338233523972669330604417,576694829762330794568961139476826913,847676809695323228372386223737948820266344360100553839813537,877,1013533,371335727233,704710824913,47521,89119361,1210509821,2291059412513,6670914925963435577,92353,126097,532801,854257,85337232196804809313,1167921844796930836978129504180973017018182961,11597,6530333,95768689,52016435676012089,6912010464887165201,5150313398606574060240971858429891941,2705981985587527191852752325795076108854553,1489153,26459340441441866087731114978932791810378456514228699635808330483947834929412856490368283423658331445600601857,695701,307116398490301,413150254353901,6269989892198401,9041,30500013280577,147893610511188135727417,2480804957198250028708057046134715162580217174841698341177678467976358037638627697229748833079974029669969423384495713,129973951595119923210330673626169722479603632651649,374429649994746731662406349824589260069292853268390261219369387333363236345727479746800379809684390502339841,5449,83132849,694512857,5661492593,4565795412500725128240734773,121090008650245240545321284919376582913,9447623200404223747744805461919020208953,1459574594862075553,320507768196690588004609,1067252124073670544578597216793724332593915233,2749,5523481,602633653,33074236421,84948746297,6211454306149,44185520789894155033573,979593335915791354913977669,21535805979875847804128272826013997,254697295909573204954870539927521,38270370273627701558694122020168438884826027965104715922556374000428385841,748264961,2245984577,239686663718401,15929619591127520827829953,6033312171721035031651315652130497,18774318450142955120650303957350521748903233,30757,3108221,15576974348063186977,25336594975374725568037,1137139284834559382500297,888192486543339587170250231534633545752101759653207234833104273,1873,6440452782193,623293182848475361,894434441,87255998201,3357909154141,38425816980821,3237811125343321,722501809616926841,25342605037666235678081,1872291970855130338581402920066957633405194531207487931491005489894425834163480404545369495166430812046758483848544641,151681,18890331057055511701,1487840558911519281039078769,2408840984250243046611173150925486103064449,94994369,1580019259393,115846651946400929,77852679293,18368100959438264629530364478148374842031401,2269474963255693085711432948387582114817557263546457947501201,883423532389192164791648750371459256584513952652893606156996040365965313,8017,19816821467981148728720560237930576146127320308674921843077967618168061419649,26881,4855681,610548481,137603804161,2640397,15594629,76119208744309,225486428396474227112409054380791819318562873,3533694129556768659166595001485837028996511802181406170435598282024550401,209089,33186913,1251287137,38608979869428210686559330362638245355335498797441,8469440919770574005769693908434732506225873994236085602665729,2917,4861,3333950193493,26129603777437,1035817877926014488587133818491976759389034764353,3002073757428777382273857922385512797763792723266417656025021527116989779952950182556537541850817,7439220181,306178659371201,1372226516822701,62966161,36034153124236158775665988887328808295354925107894665253667088041792025629199746059239041]

def value (i : ℕ) := values[i]?.getD 0

def frameChunk0 : Array (List ℕ × List ℕ) := #[
([0,1,2,3,4,5,6,7,8,9,10],[]),
([0,1,2,3,4,5,6,11,12,8,9,10],[]),
([0,1,2,3,4,5,6,8,9,10,13],[]),
([0,1,2,3,4,5,6,8,9,10],[14]),
([0,1,2,3,4,5,6,8,9,10],[15]),
([0,1,2,3,4,5,6,8,9,16,10,17],[]),
([0,1,2,3,4,5,6,18,19,7,9,20,10],[]),
([0,1,2,3,4,5,6,21,9,20,10,22,23],[]),
([0,1,2,3,4,5,6,9,20,10],[24]),
([0,1,2,3,4,5,6,9,20,10,25],[]),
([0,1,2,3,4,5,6,9,20,10],[26]),
([0,1,2,3,4,5,6,27,21,9,10,28],[]),
([0,1,2,3,4,5,6,29,9,10],[30]),
([0,1,2,3,4,5,6,9,10,31],[30]),
([0,1,2,3,4,5,6,9,10,32],[30]),
([0,1,2,3,4,5,6,9,10],[33,30]),
([0,1,2,3,4,5,6,34,9,16,10],[]),
([0,1,2,3,4,5,6,9,10],[30,35]),
([0,1,2,3,4,5,6,9,10,36],[30,37]),
([0,1,2,3,4,5,6,9,10,38],[39]),
([0,1,2,3,4,5,6,34,9,10,40],[]),
([0,1,2,3,4,5,6,41,9,42,43],[]),
([0,1,2,3,4,5,6,9,44,43,45],[]),
([0,1,2,3,4,5,6,9,46,43,47],[]),
([0,1,2,3,4,5,6,29,9,43],[48]),
([0,1,2,3,4,5,6,9,31,43],[48]),
([0,1,2,3,4,5,6,9,43,32],[48]),
([0,1,2,3,4,5,6,9,43],[33,48]),
([0,1,2,3,4,5,6,34,9,16,43],[]),
([0,1,2,3,4,5,6,9,43],[48,35]),
([0,1,2,3,4,5,6,9,36,43],[48,37]),
([0,1,2,3,4,5,6,9,49,43],[50]),
([0,1,2,3,4,5,6,9,51,52],[53]),
([0,1,2,3,4,5,6,9,22,51,52],[]),
([0,1,2,3,4,5,6,9,54,55,51,52],[]),
([0,1,2,3,4,5,6,29,9,56],[57]),
([0,1,2,3,4,5,6,9,31,56],[57]),
([0,1,2,3,4,5,6,9,32,56],[57]),
([0,1,2,3,4,5,6,9,56],[33,57]),
([0,1,2,3,4,5,6,34,9,16,56],[]),
([0,1,2,3,4,5,6,9,56],[57,35]),
([0,1,2,3,4,5,6,9,36,56],[57,37]),
([0,1,2,3,4,5,6,29,9,56],[58]),
([0,1,2,3,4,5,6,9,31,56],[58]),
([0,1,2,3,4,5,6,9,32,56],[58]),
([0,1,2,3,4,5,6,9,56],[33,58]),
([0,1,2,3,4,5,6,9,56],[58,35]),
([0,1,2,3,4,5,6,9,36,56],[58,37]),
([0,1,2,3,4,5,6,9,22,59,56],[]),
([0,1,2,3,4,5,6,27,34,9],[60]),
([0,1,2,3,4,5,6,34,9,16,61],[]),
([0,1,2,3,4,5,6,34,9,62],[60]),
([0,1,2,3,4,5,6,34,9,63],[64,60]),
([0,1,2,3,4,5,6,34,9,65],[60,66]),
([0,1,2,3,4,5,6,34,9],[60,67]),
([0,1,2,3,4,5,6,9,16,68,69],[]),
([0,1,2,3,4,5,9,70,71,72],[]),
([0,1,2,3,4,5,6,73,12,9,71,74],[]),
([0,1,2,3,4,5,9,71,74],[75]),
([0,1,2,3,4,5,9,54,76,71,74],[]),
([0,1,2,3,4,5,29,9,71],[77]),
([0,1,2,3,4,5,9,31,71],[77]),
([0,1,2,3,4,5,9,71,32],[77]),
([0,1,2,3,4,5,9,71],[33,77])]

def frameChunk1 : Array (List ℕ × List ℕ) := #[
([0,1,2,3,4,5,34,9,16,71],[78,77]),
([0,1,2,3,4,5,9,71],[77,35]),
([0,1,2,3,4,5,9,36,71],[77,37]),
([0,1,2,3,4,5,27,9,79,71],[80]),
([0,1,2,3,4,5,27,81,9,71,82],[]),
([0,1,2,3,4,5,27,9,71,83],[80]),
([0,1,2,3,4,5,27,9,84,71],[85,80]),
([0,1,2,3,4,5,27,9,86,71],[87,80]),
([0,1,2,3,4,5,27,9,71],[80,88]),
([0,1,2,3,4,5,29,9,71],[89]),
([0,1,2,3,4,5,9,31,71],[89]),
([0,1,2,3,4,5,9,71,32],[89]),
([0,1,2,3,4,5,9,71],[33,89]),
([0,1,2,3,4,5,34,9,16,71],[78,89]),
([0,1,2,3,4,5,9,71],[35,89]),
([0,1,2,3,4,5,9,36,71],[37,89]),
([0,1,2,3,4,5,19,90,9,91,92],[]),
([0,1,2,3,4,5,7,9,91,92,93],[]),
([0,1,2,3,4,5,9,54,91,92],[94]),
([0,1,2,3,4,5,9,95,96,91,92],[]),
([0,1,2,3,4,5,27,9,91,92],[97]),
([0,1,2,3,4,5,9,16,98],[99]),
([0,1,2,3,4,5,34,9,16,49,100,101,102],[]),
([0,1,2,3,4,5,27,9,16,103,104],[]),
([0,1,2,3,4,5,9,16,105,106,107],[]),
([0,1,2,3,4,5,6,9,40,108],[109]),
([0,1,2,3,4,5,73,9,40,110],[109]),
([0,1,2,3,4,5,9,40],[111,109]),
([0,1,2,3,4,5,27,9,40],[109,112]),
([0,1,2,3,4,5,9,40,113],[109,114]),
([0,1,2,3,4,5,9,115,116],[117]),
([0,1,2,3,4,5,9,115,118],[117]),
([0,1,2,3,4,5,34,9,16,115,119],[]),
([0,1,2,3,4,5,9,115],[120,117]),
([0,1,2,3,4,5,9,68,115,121],[117,122]),
([0,1,2,4,5,11,9,16,123,98,124],[]),
([0,1,2,4,5,11,34,9,16,98],[125]),
([0,1,2,4,5,11,9,16,126,98],[127]),
([0,1,2,4,5,11,9,16,98],[128]),
([0,1,2,4,5,11,34,9,16,49,100,101,102],[]),
([0,1,2,4,5,27,11,9,16,103,104],[]),
([0,1,2,4,5,11,9,16,105,106,107],[]),
([0,1,2,4,5,6,73,27,9,129,130],[]),
([0,1,2,4,5,73,27,9,71,129,130],[]),
([0,1,2,4,5,73,27,9,91,129,92,130],[]),
([0,1,2,4,5,73,27,9,16,129,130],[]),
([0,1,2,4,5,73,27,9,40,129,130],[]),
([0,1,2,4,5,73,27,9,115,129,130],[]),
([0,1,2,4,5,19,73,27,9,130,131],[]),
([0,1,2,4,5,73,132,27,9,133,130,134],[]),
([0,1,2,4,5,6,73,27,9,130],[135]),
([0,1,2,4,5,73,27,9,71,130],[135]),
([0,1,2,4,5,73,27,9,91,92,130],[]),
([0,1,2,4,5,73,27,9,16,130],[99,135]),
([0,1,2,4,5,73,27,9,40,130],[109,135]),
([0,1,2,4,5,73,27,9,115,130],[135,117]),
([0,1,2,4,5,73,27,9,136,130],[137]),
([0,1,2,4,5,6,8,9,10],[138]),
([0,1,2,4,5,6,9,20,10],[138]),
([0,1,2,4,5,6,27,21,9,10,28],[]),
([0,1,2,4,5,6,9,10],[138,30]),
([0,1,2,4,5,6,9,10,38],[138,39]),
([0,1,2,4,5,6,34,9,10,40],[138,139]),
([0,1,2,4,5,6,41,9,42,43],[138])]

def frameChunk2 : Array (List ℕ × List ℕ) := #[
([0,1,2,4,5,6,9,44,43,45],[138]),
([0,1,2,4,5,6,9,46,43,47],[138]),
([0,1,2,4,5,6,9,43],[138,48]),
([0,1,2,4,5,6,9,49,43],[138,50]),
([0,1,2,4,5,6,9,51,52],[138]),
([0,1,2,4,5,6,9,56],[138,57]),
([0,1,2,4,5,6,9,56],[138,58]),
([0,1,2,4,5,6,9,22,59,56],[138,140]),
([0,1,2,4,5,6,34,9],[138,60]),
([0,1,2,4,5,6,9,16,68,69],[138,141]),
([0,1,2,4,5,9,70,71,72],[138]),
([0,1,2,4,5,6,73,12,9,71,74],[]),
([0,1,2,4,5,9,71,74],[138,75]),
([0,1,2,4,5,9,54,76,71,74],[138,142]),
([0,1,2,4,5,9,71],[138,77]),
([0,1,2,4,5,27,9,71],[138,80]),
([0,1,2,4,5,9,71],[138,89]),
([0,1,2,4,5,19,90,9,91,92],[138]),
([0,1,2,4,5,7,9,91,92,93],[138]),
([0,1,2,4,5,9,54,91,92],[138,94]),
([0,1,2,4,5,9,95,96,91,92],[138,143]),
([0,1,2,4,5,27,9,91,92],[138,97]),
([0,1,2,4,5,9,16,98],[99,138]),
([0,1,2,4,5,34,9,16,49,100,101,102],[]),
([0,1,2,4,5,27,9,16,103,104],[99,138,144]),
([0,1,2,4,5,9,16,105,106,107],[99,138,145]),
([0,1,2,4,5,6,9,40,108],[138,109]),
([0,1,2,4,5,73,9,40,110],[138,109]),
([0,1,2,4,5,9,40],[138,111,109]),
([0,1,2,4,5,27,9,40],[138,109,112]),
([0,1,2,4,5,9,40,113],[138,109,114]),
([0,1,2,4,5,9,115,116],[138,117]),
([0,1,2,4,5,9,115,118],[138,117]),
([0,1,2,4,5,34,9,16,115,119],[138,117]),
([0,1,2,4,5,9,115],[138,120,117]),
([0,1,2,4,5,9,68,115,121],[138,117,122]),
([0,1,2,4,5,9,68,146,147,148],[149]),
([0,1,2,4,5,19,9,68,148,150],[149]),
([0,1,2,4,5,9,68,148],[151,149]),
([0,1,2,4,5,27,9,68,148],[149,152]),
([0,1,2,4,5,9,68,148],[149,153]),
([0,1,2,4,5,9,154,155,156,157],[158]),
([0,1,2,4,5,9,154,155],[159,158]),
([0,1,2,4,5,9,154,155,160],[161,158]),
([0,1,2,4,5,9,54,154,86,155],[158,162]),
([0,1,2,4,5,9,155,163,164],[158]),
([0,1,2,4,5,18,9,165,155,166,164],[]),
([0,1,2,4,5,9,155,164],[167,158]),
([0,1,2,4,5,9,168,155,164],[169,158]),
([0,1,2,4,5,27,9,68,155,170,164],[]),
([0,1,2,4,5,9,20,155,171,172],[158]),
([0,1,2,4,5,9,155,173],[174,158]),
([0,1,2,4,5,6,9,155],[175,158]),
([0,1,2,4,5,9,155,71],[175,158]),
([0,1,2,4,5,9,155,91,92],[175,158]),
([0,1,2,4,5,9,16,155],[99,175,158]),
([0,1,2,4,5,9,40,155],[109,175,158]),
([0,1,2,4,5,9,115,155],[175,158,117]),
([0,1,2,4,5,9,68,63,155],[158,176]),
([0,1,2,3,5,177,178,179,9,71],[]),
([0,1,2,3,5,177,11,179,9,71,180],[]),
([0,1,2,3,5,177,179,9,181,71,182],[]),
([0,1,2,3,5,177,179,9,71],[183]),
([0,1,2,3,5,177,179,9,71],[184])]

def frameChunk3 : Array (List ℕ × List ℕ) := #[
([0,1,2,3,5,177,179,9,16,71],[185]),
([0,1,2,3,4,5,177,9,70,71,72],[]),
([0,1,2,3,5,177,9,71,74],[75]),
([0,1,2,3,5,177,9,54,76,71,74],[]),
([0,1,2,3,5,177,29,9,71],[77]),
([0,1,2,3,5,177,9,31,71],[77]),
([0,1,2,3,5,177,9,71,32],[77]),
([0,1,2,3,5,177,9,71],[33,77]),
([0,1,2,3,5,177,34,9,16,71],[78,77]),
([0,1,2,3,5,177,9,71],[77,35]),
([0,1,2,3,5,177,9,36,71],[77,37]),
([0,1,2,3,5,177,27,9,71],[80]),
([0,1,2,3,5,177,29,9,71],[89]),
([0,1,2,3,5,177,9,31,71],[89]),
([0,1,2,3,5,177,9,71,32],[89]),
([0,1,2,3,5,177,9,71],[33,89]),
([0,1,2,3,5,177,34,9,16,71],[78,89]),
([0,1,2,3,5,177,9,71],[35,89]),
([0,1,2,3,5,177,9,36,71],[37,89]),
([0,1,2,5,177,11,9,16,71],[]),
([0,1,2,5,177,73,27,9,71,130],[]),
([0,1,2,5,177,178,179,9,71],[138]),
([0,1,2,5,177,11,179,9,71,180],[138]),
([0,1,2,5,177,179,9,181,71,182],[138]),
([0,1,2,5,177,179,9,71],[138,183]),
([0,1,2,5,177,179,9,71],[138,184]),
([0,1,2,5,177,179,9,16,71],[138,185]),
([0,1,2,4,5,177,9,70,71,72],[138]),
([0,1,2,5,177,9,71,74],[138]),
([0,1,2,5,177,9,71],[138,77]),
([0,1,2,5,177,27,9,71],[138,80]),
([0,1,2,5,177,9,71],[138,89]),
([0,1,2,5,177,9,68,148,71],[149]),
([0,1,2,4,5,177,9,155,71,164],[158]),
([0,1,2,5,177,9,20,155,171,71,172],[]),
([0,1,2,5,177,9,155,173,71],[174,158]),
([0,1,2,5,177,9,155,71],[175,158]),
([0,1,2,5,177,9,68,63,155,71],[158,176]),
([0,1,2,4,5,177,19,90,9,91,92],[]),
([0,1,2,5,177,9,54,91,92],[94]),
([0,1,2,5,177,9,95,96,91,92],[143]),
([0,1,2,5,177,27,9,91,92],[97]),
([0,1,2,5,177,11,34,9,16,98],[99,125]),
([0,1,2,5,177,9,16,126,98],[99,127]),
([0,1,2,5,177,9,16,98],[99,128]),
([0,1,2,5,177,34,9,16,49,100,101,102],[]),
([0,1,2,5,177,27,9,16,103,104],[99,144]),
([0,1,2,5,177,9,16,105,106,107],[99,145]),
([0,1,2,4,5,177,6,9,40,108],[109]),
([0,1,2,5,177,73,9,40,110],[109]),
([0,1,2,3,5,177,9,40],[111,109]),
([0,1,2,5,177,11,9,16,40],[111,109]),
([0,1,2,5,177,73,27,9,40,130],[111,109]),
([0,1,2,5,177,9,40],[138,111,109]),
([0,1,2,5,177,9,68,40,148],[111,149,109]),
([0,1,2,5,177,9,40,155],[111,109,158]),
([0,1,2,5,177,27,9,40],[109,112]),
([0,1,2,5,177,9,40,113],[109,114]),
([0,1,2,5,177,9,115,186,116],[187,117]),
([0,1,2,5,177,9,115,116],[188,117]),
([0,1,2,5,177,27,34,9,115,116],[189,117]),
([0,1,2,5,177,9,86,115,116],[117,190]),
([0,1,2,5,177,29,9,115,191,192,118],[]),
([0,1,2,5,177,132,9,115,193,118],[194,117])]

def frameChunk4 : Array (List ℕ × List ℕ) := #[
([0,1,2,5,177,9,115,118],[195,117]),
([0,1,2,5,177,9,115,118],[117,196]),
([0,1,2,5,177,34,9,16,115,119],[117]),
([0,1,2,3,5,177,9,115],[120,117]),
([0,1,2,5,177,11,9,16,115],[120,117]),
([0,1,2,5,177,73,27,9,115,130],[120,117]),
([0,1,2,5,177,9,115],[138,120,117]),
([0,1,2,5,177,9,68,115,148],[149,120,117]),
([0,1,2,5,177,9,115,155],[120,158,117]),
([0,1,2,5,177,9,68,115,121],[117,122]),
([0,1,2,3,5,6,197,8,9,10],[]),
([0,1,2,3,4,5,6,197,9,20,10],[]),
([0,1,2,3,5,6,197,27,21,9,10,28],[]),
([0,1,2,3,5,6,197,9,10],[30]),
([0,1,2,3,5,6,197,9,10,38],[39]),
([0,1,2,3,5,6,197,34,9,10,40],[]),
([0,1,2,3,5,6,197,41,9,42,43],[]),
([0,1,2,3,5,6,197,9,44,43,45],[]),
([0,1,2,3,5,6,197,9,46,43,47],[]),
([0,1,2,3,5,6,197,9,43],[48]),
([0,1,2,3,5,6,197,9,49,43],[50]),
([0,1,2,3,5,6,197,9,51,52],[]),
([0,1,2,3,5,6,197,9,56],[57]),
([0,1,2,3,5,6,197,9,56],[58]),
([0,1,2,3,5,6,197,9,22,59,56],[]),
([0,1,2,3,5,6,197,34,9],[60]),
([0,1,2,3,5,6,197,9,16,68,69],[]),
([0,1,2,3,5,177,197,178,179,9,71],[]),
([0,1,2,3,5,177,197,11,179,9,71,180],[]),
([0,1,2,3,5,177,197,179,9,181,71,182],[]),
([0,1,2,3,5,177,197,179,9,71],[183]),
([0,1,2,3,5,177,197,179,9,71],[184]),
([0,1,2,3,5,177,197,179,9,16,71],[]),
([0,1,2,3,4,5,197,9,70,71,72],[]),
([0,1,2,3,5,6,197,73,12,9,71,74],[]),
([0,1,2,3,5,197,9,71,74],[75]),
([0,1,2,3,5,197,9,54,76,71,74],[]),
([0,1,2,3,5,197,29,9,71],[77]),
([0,1,2,3,5,197,9,31,71],[77]),
([0,1,2,3,5,197,9,71,32],[77]),
([0,1,2,3,5,197,9,71],[33,77]),
([0,1,2,3,5,197,34,9,16,71],[78,77]),
([0,1,2,3,5,197,9,71],[77,35]),
([0,1,2,3,5,197,9,36,71],[77,37]),
([0,1,2,3,5,197,27,9,71],[80]),
([0,1,2,3,5,197,29,9,71],[89]),
([0,1,2,3,5,197,9,31,71],[89]),
([0,1,2,3,5,197,9,71,32],[89]),
([0,1,2,3,5,197,9,71],[33,89]),
([0,1,2,3,5,197,34,9,16,71],[78,89]),
([0,1,2,3,5,197,9,71],[35,89]),
([0,1,2,3,5,197,9,36,71],[37,89]),
([0,1,2,3,4,5,197,19,90,9,91,92],[]),
([0,1,2,3,5,197,7,9,91,92,93],[]),
([0,1,2,3,5,197,9,54,91,92],[94]),
([0,1,2,3,5,197,9,95,96,91,92],[]),
([0,1,2,3,5,197,27,9,91,92],[97]),
([0,1,2,3,5,197,9,16,98],[99]),
([0,1,2,3,5,197,34,9,16,49,100,101,102],[]),
([0,1,2,3,5,197,27,9,16,103,104],[]),
([0,1,2,3,5,197,9,16,105,106,107],[]),
([0,1,2,3,4,5,6,197,9,40,108],[]),
([0,1,2,3,5,197,73,9,40,110],[109]),
([0,1,2,3,5,197,9,40],[111,109])]

def frameChunk5 : Array (List ℕ × List ℕ) := #[
([0,1,2,3,5,197,27,9,40],[109,112]),
([0,1,2,3,5,197,9,40,113],[109,114]),
([0,1,2,3,5,197,29,9,115],[117]),
([0,1,2,3,5,197,9,115,31],[117]),
([0,1,2,3,5,197,9,115,32],[117]),
([0,1,2,3,5,197,9,115],[33,117]),
([0,1,2,3,5,197,34,9,16,115],[78,117]),
([0,1,2,3,5,197,9,115],[35,117]),
([0,1,2,3,5,197,9,115,36],[117,37]),
([0,1,2,3,5,197,9,115,116],[117]),
([0,1,2,3,5,197,9,115,118],[117]),
([0,1,2,3,5,197,34,9,16,115,119],[]),
([0,1,2,3,5,197,9,115],[120,117]),
([0,1,2,3,5,197,9,68,115,121],[117,122]),
([0,1,2,5,197,11,9,16,123,98,124],[]),
([0,1,2,5,197,11,34,9,16,98],[125]),
([0,1,2,5,197,11,9,16,126,98],[127]),
([0,1,2,5,197,11,9,16,98],[128]),
([0,1,2,5,197,11,34,9,16,49,100,101,102],[]),
([0,1,2,5,197,27,11,9,16,103,104],[]),
([0,1,2,5,197,11,9,16,105,106,107],[]),
([0,1,2,5,197,73,27,9,129,130],[]),
([0,1,2,5,197,19,73,27,9,130,131],[]),
([0,1,2,5,197,73,132,27,9,133,130,134],[]),
([0,1,2,5,197,73,27,9,130],[135]),
([0,1,2,5,197,73,27,9,136,130],[137]),
([0,1,2,5,6,197,8,9,10],[138]),
([0,1,2,4,5,6,197,9,20,10],[138]),
([0,1,2,5,6,197,27,21,9,10,28],[]),
([0,1,2,5,6,197,9,10],[138,30]),
([0,1,2,5,6,197,9,10,38],[138,39]),
([0,1,2,5,6,197,34,9,10,40],[138,139]),
([0,1,2,5,6,197,41,9,42,43],[138]),
([0,1,2,5,6,197,9,44,43,45],[138]),
([0,1,2,5,6,197,9,46,43,47],[138]),
([0,1,2,5,6,197,9,43],[138,48]),
([0,1,2,5,6,197,9,49,43],[138,50]),
([0,1,2,5,6,197,9,51,52],[138]),
([0,1,2,5,6,197,9,56],[138,57]),
([0,1,2,5,6,197,9,56],[138,58]),
([0,1,2,5,6,197,9,22,59,56],[138,140]),
([0,1,2,5,6,197,34,9],[138,60]),
([0,1,2,5,6,197,9,16,68,69],[138,141]),
([0,1,2,5,177,197,178,179,9,71],[138]),
([0,1,2,5,177,197,11,179,9,71,180],[]),
([0,1,2,5,177,197,179,9,181,71,182],[]),
([0,1,2,5,177,197,179,9,71],[138,183]),
([0,1,2,5,177,197,179,9,71],[138,184]),
([0,1,2,5,177,197,179,9,16,71],[138,185]),
([0,1,2,4,5,197,9,70,71,72],[138]),
([0,1,2,5,197,9,71,74],[138]),
([0,1,2,5,197,9,71],[138,77]),
([0,1,2,5,197,27,9,71],[138,80]),
([0,1,2,5,197,9,71],[138,89]),
([0,1,2,5,197,9,91,92],[138]),
([0,1,2,5,197,9,16],[99,138]),
([0,1,2,5,197,9,40],[138,109]),
([0,1,2,3,5,197,9,115],[138,117]),
([0,1,2,5,197,9,115,116],[138,117]),
([0,1,2,5,197,9,115,118],[138,117]),
([0,1,2,5,197,34,9,16,115,119],[138,117]),
([0,1,2,5,197,9,115],[138,120,117]),
([0,1,2,5,197,9,68,115,121],[138,117,122]),
([0,1,2,5,197,9,68,146,147,148],[149])]

def frameChunk6 : Array (List ℕ × List ℕ) := #[
([0,1,2,5,197,19,9,68,148,150],[149]),
([0,1,2,5,197,9,68,148],[151,149]),
([0,1,2,5,197,27,9,68,148],[149,152]),
([0,1,2,5,197,9,68,148],[149,153]),
([0,1,2,5,197,9,154,155,156,157],[158]),
([0,1,2,5,197,9,154,155],[159,158]),
([0,1,2,5,197,9,154,155,160],[161,158]),
([0,1,2,5,197,9,54,154,86,155],[158,162]),
([0,1,2,4,5,197,9,155,164],[158]),
([0,1,2,5,197,9,20,155,171,172],[158]),
([0,1,2,5,197,9,155,173],[174,158]),
([0,1,2,5,6,197,9,155],[175,158]),
([0,1,2,5,197,9,155,71],[175,158]),
([0,1,2,5,197,9,155,91,92],[175,158]),
([0,1,2,5,197,9,16,155],[99,175,158]),
([0,1,2,5,197,9,40,155],[109,175,158]),
([0,1,2,5,197,9,115,155],[175,158,117]),
([0,1,2,5,197,9,68,63,155],[158,176]),
([0,1,2,4,6,11,10,198,199,200],[]),
([0,1,2,4,6,11,198,199,43,200],[]),
([0,1,2,4,5,6,11,198,199,51,52,200],[]),
([0,1,2,4,6,11,198,199,200,56],[]),
([0,1,2,4,6,11,34,198,199,200],[60]),
([0,1,2,4,6,11,16,68,198,69,199,200],[]),
([0,1,2,4,6,11,201,20,202,200,203],[]),
([0,1,2,4,6,19,11,20,200,203],[204]),
([0,1,2,4,5,6,11,20,205,200,203],[]),
([0,1,2,4,6,132,11,206,207,200],[208]),
([0,1,2,4,5,6,11,71,200],[209]),
([0,1,2,4,5,6,11,91,92,200],[209]),
([0,1,2,4,5,6,11,16,200],[99,209]),
([0,1,2,4,5,6,11,40,200],[109,209]),
([0,1,2,4,5,6,11,115,200],[209,117]),
([0,1,2,4,6,11,16,210,200],[211]),
([0,1,2,4,5,6,11,21,212,213],[214]),
([0,1,2,4,5,6,11,215,212,213],[216]),
([0,1,2,4,6,7,11,8,10],[217]),
([0,1,2,4,6,11,12,8,10],[217]),
([0,1,2,4,6,11,8,9,10,13],[217]),
([0,1,2,4,5,6,11,8,10],[14,217]),
([0,1,2,4,6,11,8,10],[217,15]),
([0,1,2,4,6,11,8,16,10,17],[217,218]),
([0,1,2,4,5,6,11,20,10],[217]),
([0,1,2,4,6,27,11,21,10,28],[217]),
([0,1,2,4,6,11,10],[30,217]),
([0,1,2,4,5,6,219,11,10],[30,217]),
([0,1,2,4,6,11,10,38],[217,39]),
([0,1,2,4,6,11,34,10,40],[217,139]),
([0,1,2,4,6,11,41,42,43],[217]),
([0,1,2,4,6,11,44,43,45],[217]),
([0,1,2,4,6,11,46,43,47],[217]),
([0,1,2,4,5,6,11,43],[217,48]),
([0,1,2,4,6,11,49,43],[217,50]),
([0,1,2,4,5,6,11,51,52],[217]),
([0,1,2,4,6,11,56],[57,217]),
([0,1,2,4,6,11,56],[217,58]),
([0,1,2,4,6,11,22,59,56],[217,140]),
([0,1,2,4,6,27,11,34],[217,60]),
([0,1,2,4,6,11,34,16,61],[217,60]),
([0,1,2,4,5,6,11,34,62],[217,60]),
([0,1,2,4,6,11,34,63],[217,64,60]),
([0,1,2,4,6,11,34,65],[217,60,66]),
([0,1,2,4,6,11,34],[217,60,67]),
([0,1,2,4,6,11,16,68,69],[217,141])]

def frameChunk7 : Array (List ℕ × List ℕ) := #[
([0,1,2,4,5,6,11,115,116],[220]),
([0,1,2,4,6,29,11,115,191,192,118],[]),
([0,1,2,4,6,132,11,115,193,118],[194,220]),
([0,1,2,4,6,11,115,118],[195,220]),
([0,1,2,4,6,11,115,118],[220,196]),
([0,1,2,4,6,11,34,16,115,119],[220]),
([0,1,2,4,6,11,10,115],[120,220]),
([0,1,2,4,6,11,115,43],[120,220]),
([0,1,2,4,5,6,11,115,51,52],[120,220]),
([0,1,2,4,6,11,115,56],[120,220]),
([0,1,2,4,6,11,34,115],[60,120,220]),
([0,1,2,4,6,11,16,68,115,69],[120,220,141]),
([0,1,2,4,6,11,68,115,121],[220,122]),
([0,1,2,4,5,6,11,16,98],[221]),
([0,1,2,4,6,11,34,16,49,100,101,102],[]),
([0,1,2,4,6,27,11,16,103,104],[144,221]),
([0,1,2,4,6,11,16,105,106,107],[145,221]),
([0,1,2,6,197,11,10,198,199,200],[]),
([0,1,2,6,197,11,198,199,43,200],[]),
([0,1,2,5,6,197,11,198,199,51,52,200],[]),
([0,1,2,6,197,11,198,199,200,56],[]),
([0,1,2,6,197,11,34,198,199,200],[60]),
([0,1,2,6,197,11,16,68,198,69,199,200],[]),
([0,1,2,4,6,197,11,20,200,203],[]),
([0,1,2,6,197,132,11,206,207,200],[208]),
([0,1,2,5,6,197,11,71,200],[209]),
([0,1,2,5,6,197,11,91,92,200],[209]),
([0,1,2,5,6,197,11,16,200],[99,209]),
([0,1,2,5,6,197,11,40,200],[109,209]),
([0,1,2,5,6,197,11,115,200],[209,117]),
([0,1,2,6,197,11,16,210,200],[211]),
([0,1,2,5,6,197,11,21,212,213],[214]),
([0,1,2,5,6,197,11,215,212,213],[216]),
([0,1,2,6,197,7,11,8,10],[217]),
([0,1,2,6,197,11,12,8,10],[217]),
([0,1,2,6,197,11,8,9,10,13],[217]),
([0,1,2,5,6,197,11,8,10],[14,217]),
([0,1,2,6,197,11,8,10],[217,15]),
([0,1,2,6,197,11,8,16,10,17],[217,218]),
([0,1,2,4,5,6,197,11,20,10],[217]),
([0,1,2,6,197,27,11,21,10,28],[217]),
([0,1,2,6,197,11,10],[30,217]),
([0,1,2,6,197,11,10,38],[217,39]),
([0,1,2,6,197,11,34,10,40],[217,139]),
([0,1,2,6,197,11,41,42,43],[217]),
([0,1,2,6,197,11,44,43,45],[217]),
([0,1,2,6,197,11,46,43,47],[217]),
([0,1,2,5,6,197,11,43],[217,48]),
([0,1,2,6,197,11,49,43],[217,50]),
([0,1,2,5,6,197,11,51,52],[217]),
([0,1,2,6,197,11,56],[57,217]),
([0,1,2,6,197,11,56],[217,58]),
([0,1,2,6,197,11,22,59,56],[217,140]),
([0,1,2,6,197,27,11,34],[217,60]),
([0,1,2,6,197,11,34,16,61],[217,60]),
([0,1,2,5,6,197,11,34,62],[217,60]),
([0,1,2,6,197,11,34,63],[217,64,60]),
([0,1,2,6,197,11,34,65],[217,60,66]),
([0,1,2,6,197,11,34],[217,60,67]),
([0,1,2,6,197,11,16,68,69],[217,141]),
([0,1,2,5,6,197,11,115,116],[220]),
([0,1,2,6,197,29,11,115,191,192,118],[]),
([0,1,2,6,197,132,11,115,193,118],[194,220]),
([0,1,2,6,197,11,115,118],[195,220])]

def frameChunk8 : Array (List ℕ × List ℕ) := #[
([0,1,2,6,197,11,115,118],[220,196]),
([0,1,2,6,197,11,34,16,115,119],[220]),
([0,1,2,6,197,11,10,115],[120,220]),
([0,1,2,6,197,11,115,43],[120,220]),
([0,1,2,5,6,197,11,115,51,52],[120,220]),
([0,1,2,6,197,11,115,56],[120,220]),
([0,1,2,6,197,11,34,115],[60,120,220]),
([0,1,2,6,197,11,16,68,115,69],[120,220,141]),
([0,1,2,6,197,11,68,115,121],[220,122]),
([0,1,2,5,6,197,11,16,98],[221]),
([0,1,2,6,197,11,34,16,49,100,101,102],[]),
([0,1,2,6,197,27,11,16,103,104],[144,221]),
([0,1,2,6,197,11,16,105,106,107],[145,221]),
([0,1,2,3,4,90,115,222,223,105,224],[]),
([0,1,2,3,4,5,90,222,223,105],[225]),
([0,1,2,3,4,90,222,223,105],[226]),
([0,1,2,3,4,90,34,222,227,223,105],[]),
([0,1,2,3,4,90,16,121,222,223,105],[]),
([0,1,2,4,228,222,229,223,105,230,231],[]),
([0,1,2,4,6,115,222,223,105,231],[232]),
([0,1,2,4,222,223,105,231],[233]),
([0,1,2,4,5,234,222,223,105,231],[235]),
([0,1,2,4,5,236,222,223,105],[237]),
([0,1,2,4,34,238,222,239,223,105],[240]),
([0,1,2,4,34,241,222,223,105,242],[240]),
([0,1,2,4,5,34,222,223,105],[243,240]),
([0,1,2,4,34,244,222,245,223,105],[246,240]),
([0,1,2,4,34,247,222,223,105],[240,248]),
([0,1,2,4,5,6,55,105,249],[250]),
([0,1,2,4,5,55,71,105,249],[250]),
([0,1,2,4,5,55,91,105,92,249],[250]),
([0,1,2,4,5,16,55,105,249],[99,250]),
([0,1,2,4,5,40,55,105,249],[109,250]),
([0,1,2,4,5,115,55,105,249],[250,117]),
([0,1,2,4,5,16,105,98,249],[251]),
([0,1,2,4,5,34,16,49,100,101,105,102,249],[]),
([0,1,2,4,5,27,16,103,104,105,249],[]),
([0,1,2,4,5,16,105,106,107,249],[145,251]),
([0,1,2,4,5,16,123,105,98,124],[252]),
([0,1,2,4,5,11,34,16,105,98],[125,252]),
([0,1,2,4,5,16,126,105,98],[252,127]),
([0,1,2,4,5,16,105,98],[252,128]),
([0,1,2,4,34,16,49,100,101,105,102],[]),
([0,1,2,4,27,16,103,104,105],[144,252]),
([0,1,2,4,16,105,106,107],[252,145]),
([0,1,2,4,253,254,105,255,256],[257]),
([0,1,2,4,6,105,255,256,258],[257]),
([0,1,2,4,5,19,259,105,255,256],[260,257]),
([0,1,2,4,105,255,256],[261,262,257]),
([0,1,2,4,105,255,256],[263,262,257]),
([0,1,2,4,27,105,255,256],[264,262,257]),
([0,1,2,4,34,105,255,256],[262,257,265]),
([0,1,2,4,27,105,255,256],[257,266]),
([0,1,2,5,177,55,71,105,249],[250]),
([0,1,2,5,177,55,91,105,92,249],[250]),
([0,1,2,5,177,16,55,105,249],[99,250]),
([0,1,2,5,177,40,55,105,249],[109,250]),
([0,1,2,5,177,115,55,105,249],[250,117]),
([0,1,2,5,177,16,105,98,249],[251]),
([0,1,2,5,177,34,16,49,100,101,105,102,249],[]),
([0,1,2,5,177,27,16,103,104,105,249],[]),
([0,1,2,5,177,16,105,106,107,249],[145,251]),
([0,1,2,5,177,11,34,16,105,98],[125,252]),
([0,1,2,5,177,16,126,105,98],[252,127])]

def frameChunk9 : Array (List ℕ × List ℕ) := #[
([0,1,2,5,177,16,105,98],[252,128]),
([0,1,2,177,34,16,49,100,101,105,102],[]),
([0,1,2,177,27,16,103,104,105],[144,252]),
([0,1,2,177,16,105,106,107],[252,145]),
([0,1,2,177,253,254,105,255,256],[257]),
([0,1,2,5,177,19,259,105,255,256],[260,257]),
([0,1,2,177,105,255,256],[262,257]),
([0,1,2,177,27,105,255,256],[257,266]),
([0,1,2,3,4,197,90,222,223,105],[]),
([0,1,2,197,228,222,229,223,105,230,231],[]),
([0,1,2,6,197,115,222,223,105,231],[232]),
([0,1,2,197,222,223,105,231],[233]),
([0,1,2,5,197,234,222,223,105,231],[235]),
([0,1,2,5,197,236,222,223,105],[237]),
([0,1,2,197,34,238,222,239,223,105],[240]),
([0,1,2,197,34,241,222,223,105,242],[240]),
([0,1,2,5,197,34,222,223,105],[243,240]),
([0,1,2,197,34,244,222,245,223,105],[246,240]),
([0,1,2,197,34,247,222,223,105],[240,248]),
([0,1,2,5,6,197,55,105,249],[250]),
([0,1,2,5,197,55,71,105,249],[250]),
([0,1,2,5,197,55,91,105,92,249],[250]),
([0,1,2,5,197,16,55,105,249],[99,250]),
([0,1,2,5,197,40,55,105,249],[109,250]),
([0,1,2,5,197,115,55,105,249],[250,117]),
([0,1,2,5,197,16,105,98,249],[251]),
([0,1,2,5,197,34,16,49,100,101,105,102,249],[]),
([0,1,2,5,197,27,16,103,104,105,249],[]),
([0,1,2,5,197,16,105,106,107,249],[145,251]),
([0,1,2,5,197,16,123,105,98,124],[252]),
([0,1,2,5,197,11,34,16,105,98],[125,252]),
([0,1,2,5,197,16,126,105,98],[252,127]),
([0,1,2,5,197,16,105,98],[252,128]),
([0,1,2,197,34,16,49,100,101,105,102],[]),
([0,1,2,197,27,16,103,104,105],[144,252]),
([0,1,2,197,16,105,106,107],[252,145]),
([0,1,2,197,253,254,105,255,256],[257]),
([0,1,2,6,197,105,255,256,258],[257]),
([0,1,2,5,197,19,259,105,255,256],[260,257]),
([0,1,2,197,105,255,256],[262,257]),
([0,1,2,197,27,105,255,256],[257,266]),
([0,1,2,4,5,18,19,267,268,269,270],[]),
([0,1,2,4,18,19,267,269],[271]),
([0,1,2,4,18,19,27,267,269],[272]),
([0,1,2,4,18,19,267,273,274,69,269],[]),
([0,1,2,4,5,18,19,27,267,275,276],[]),
([0,1,2,4,5,18,27,267,276],[277]),
([0,1,2,4,5,18,27,267,276],[278]),
([0,1,2,4,18,267,279,49,280],[281]),
([0,1,2,4,18,267,49,282,283],[281]),
([0,1,2,4,5,18,267,49,273],[284,281]),
([0,1,2,4,18,267,49,285],[281,286]),
([0,1,2,4,18,267,49,287],[281,288]),
([0,1,2,4,18,267,289,290],[291]),
([0,1,2,4,177,18,267,292,293],[294]),
([0,1,2,4,177,18,267,292,295,296],[294]),
([0,1,2,4,5,177,18,267,292,207,297,298,299],[]),
([0,1,2,4,177,18,267,292,126],[300,294]),
([0,1,2,4,177,18,267,292],[301,294]),
([0,1,2,4,177,18,267,292,115],[294,302]),
([0,1,2,4,5,177,18,267,303],[294]),
([0,1,2,4,177,18,267,304,305],[294]),
([0,1,2,4,177,18,27,267,306],[294]),
([0,1,2,4,177,18,267],[307,294])]

def frameChunk10 : Array (List ℕ × List ℕ) := #[
([0,1,2,4,177,18,267],[308,294]),
([0,1,2,4,18,132,267,309],[294]),
([0,1,2,4,5,18,267,310],[294]),
([0,1,2,4,18,267],[311,294]),
([0,1,2,4,5,18,219,267],[311,294]),
([0,1,2,4,18,73,267],[311,294]),
([0,1,2,4,18,73,267,312,313],[311,294]),
([0,1,2,4,18,73,267,21,314],[311,294]),
([0,1,2,4,5,18,73,267,86],[311,294]),
([0,1,2,3,4,18,29,267],[311,294]),
([0,1,2,4,18,267,315],[311,294]),
([0,1,2,4,18,267,54,86],[316,294]),
([0,1,2,4,18,267],[317,294]),
([0,1,2,4,5,18,219,267],[317,294]),
([0,1,2,4,18,73,267],[317,294]),
([0,1,2,4,18,73,267,312,313],[317,294]),
([0,1,2,4,18,73,267,21,314],[317,294]),
([0,1,2,4,5,18,73,267,86],[317,294]),
([0,1,2,3,4,18,29,267],[317,294]),
([0,1,2,4,18,267,315],[317,294]),
([0,1,2,4,197,18,267,318,319,320],[]),
([0,1,2,4,5,197,18,73,267,318,319,321],[]),
([0,1,2,4,197,18,267,318,54,319,322],[]),
([0,1,2,4,197,18,267,318,319],[323]),
([0,1,2,4,197,18,267,318,319],[324]),
([0,1,2,4,5,197,18,132,267,319,325],[]),
([0,1,2,4,177,197,18,267,319],[326]),
([0,1,2,4,197,18,132,267,319,309],[326]),
([0,1,2,4,5,197,18,267,319,310],[326]),
([0,1,2,4,197,18,267,319],[326,311]),
([0,1,2,4,197,18,267,54,319,86],[326,316]),
([0,1,2,4,197,18,267,319],[326,317]),
([0,1,2,4,197,18,27,267,319,289],[327]),
([0,1,2,4,197,18,267,34,319,38],[328]),
([0,1,2,4,5,197,18,19,267,268,269,270],[]),
([0,1,2,4,197,18,19,267,269],[271]),
([0,1,2,4,197,18,19,27,267,269],[272]),
([0,1,2,4,197,18,19,267,273,274,69,269],[]),
([0,1,2,4,5,197,18,27,267,276],[]),
([0,1,2,4,197,18,267,279,49,280],[281]),
([0,1,2,4,197,18,267,49,282,283],[281]),
([0,1,2,4,5,197,18,267,49,273],[284,281]),
([0,1,2,4,197,18,267,49,285],[281,286]),
([0,1,2,4,197,18,267,49,287],[281,288]),
([0,1,2,4,197,18,267,289,290],[291]),
([0,1,2,4,177,197,18,267,292],[294]),
([0,1,2,4,5,177,197,18,267,303],[294]),
([0,1,2,4,177,197,18,267,304,305],[294]),
([0,1,2,4,177,197,18,27,267,306],[294]),
([0,1,2,4,177,197,18,267],[307,294]),
([0,1,2,4,177,197,18,267],[308,294]),
([0,1,2,4,197,18,132,267,309],[294]),
([0,1,2,4,5,197,18,267,310],[294]),
([0,1,2,4,197,18,267],[311,294]),
([0,1,2,4,197,18,267,329],[311,294]),
([0,1,2,4,197,18,267,330],[311,294]),
([0,1,2,4,197,18,267,205],[331,311,294]),
([0,1,2,4,197,18,267,34,49,332],[311,333,294]),
([0,1,2,4,197,18,267,16],[311,334,294]),
([0,1,2,4,197,18,267],[311,294,335]),
([0,1,2,4,197,18,267,54,86],[316,294]),
([0,1,2,4,197,18,267],[317,294]),
([0,1,2,4,197,18,267,329],[317,294]),
([0,1,2,4,197,18,267,330],[317,294])]

def frameChunk11 : Array (List ℕ × List ℕ) := #[
([0,1,2,4,197,18,267,205],[331,317,294]),
([0,1,2,4,197,18,267,34,49,332],[333,317,294]),
([0,1,2,4,197,18,267,16],[334,317,294]),
([0,1,2,4,197,18,267],[317,294,335]),
([0,1,2,4,5,19,336,337,338,339],[]),
([0,1,2,4,5,6,338,339],[340]),
([0,1,2,4,5,338,71,339],[340]),
([0,1,2,4,5,91,338,339,92],[340]),
([0,1,2,4,5,16,338,339],[99,340]),
([0,1,2,4,5,40,338,339],[340,109]),
([0,1,2,4,5,115,338,339],[340,117]),
([0,1,2,4,5,6,338,339],[341]),
([0,1,2,4,5,338,71,339],[341]),
([0,1,2,4,5,91,338,339,92],[341]),
([0,1,2,4,5,16,338,339],[99,341]),
([0,1,2,4,5,40,338,339],[341,109]),
([0,1,2,4,5,115,338,339],[341,117]),
([0,1,2,4,5,342,338,339],[343]),
([0,1,2,4,5,34,338,339],[344]),
([0,1,2,4,5,6,268,90,339,345,346],[]),
([0,1,2,4,5,90,347,339,345],[348]),
([0,1,2,4,5,90,215,349,339,345],[350]),
([0,1,2,4,5,90,34,40,339,345],[351]),
([0,1,2,4,5,6,10,339],[352]),
([0,1,2,4,5,6,339,43],[352]),
([0,1,2,4,5,6,51,339,52],[352]),
([0,1,2,4,5,6,339,56],[352]),
([0,1,2,4,5,6,34,339],[352,60]),
([0,1,2,4,5,6,16,68,69,339],[352,141]),
([0,1,2,4,5,70,71,339,72],[352]),
([0,1,2,4,5,71,339,74],[352]),
([0,1,2,4,5,71,339],[352,77]),
([0,1,2,4,5,27,71,339],[352,80]),
([0,1,2,4,5,71,339],[352,89]),
([0,1,2,4,5,91,339,92],[352]),
([0,1,2,4,5,16,339],[99,352]),
([0,1,2,4,5,40,339],[352,109]),
([0,1,2,4,5,115,339],[352,117]),
([0,1,2,4,5,215,353,339],[354]),
([0,1,2,4,5,132,215,339,355],[354]),
([0,1,2,4,5,215,339],[356,354]),
([0,1,2,4,5,27,215,148,339],[354,357]),
([0,1,2,4,5,16,215,339],[354,358]),
([0,1,2,4,5,6,10,339],[359]),
([0,1,2,4,5,6,339,43],[359]),
([0,1,2,4,5,6,51,339,52],[359]),
([0,1,2,4,5,6,339,56],[359]),
([0,1,2,4,5,6,34,339],[60,359]),
([0,1,2,4,5,6,16,68,69,339],[359,141]),
([0,1,2,4,5,70,71,339,72],[359]),
([0,1,2,4,5,71,339,74],[359]),
([0,1,2,4,5,71,339],[77,359]),
([0,1,2,4,5,27,71,339],[80,359]),
([0,1,2,4,5,71,339],[359,89]),
([0,1,2,4,5,91,339,92],[359]),
([0,1,2,4,5,16,339],[99,359]),
([0,1,2,4,5,40,339],[109,359]),
([0,1,2,4,5,115,339],[117,359]),
([0,1,2,5,177,360,338,71,339],[]),
([0,1,2,4,5,177,19,336,337,338,71,339],[]),
([0,1,2,5,177,338,71,339],[340]),
([0,1,2,5,177,338,71,339],[341]),
([0,1,2,5,177,342,338,71,339],[343]),
([0,1,2,5,177,34,338,71,339],[344])]

def frameChunk12 : Array (List ℕ × List ℕ) := #[
([0,1,2,5,177,90,71,339,345],[]),
([0,1,2,5,177,179,71,339],[352]),
([0,1,2,4,5,177,70,71,339,72],[352]),
([0,1,2,5,177,71,339,74],[352]),
([0,1,2,5,177,71,339],[352,77]),
([0,1,2,5,177,27,71,339],[352,80]),
([0,1,2,5,177,71,339],[352,89]),
([0,1,2,5,177,215,71,339],[354]),
([0,1,2,5,177,179,71,339],[359]),
([0,1,2,4,5,177,70,71,339,72],[359]),
([0,1,2,5,177,71,339,74],[359]),
([0,1,2,5,177,71,339],[77,359]),
([0,1,2,5,177,27,71,339],[80,359]),
([0,1,2,5,177,71,339],[359,89]),
([0,1,2,4,5,177,19,90,91,339,92],[]),
([0,1,2,5,177,54,91,339,92],[94]),
([0,1,2,5,177,95,96,91,339,92],[143]),
([0,1,2,5,177,27,91,339,92],[97]),
([0,1,2,5,177,16,339,98],[99]),
([0,1,2,5,177,34,16,49,100,101,339,102],[]),
([0,1,2,5,177,27,16,103,104,339],[99,144]),
([0,1,2,5,177,16,339,105,106,107],[99,145]),
([0,1,2,4,5,177,6,40,108,339],[109]),
([0,1,2,5,177,73,40,339,110],[109]),
([0,1,2,5,177,40,339],[111,109]),
([0,1,2,5,177,27,40,339],[109,112]),
([0,1,2,5,177,40,113,339],[109,114]),
([0,1,2,5,177,115,116,339],[117]),
([0,1,2,5,177,115,339,118],[117]),
([0,1,2,5,177,34,16,115,339,119],[117]),
([0,1,2,5,177,115,339],[120,117]),
([0,1,2,5,177,68,115,121,339],[117,122]),
([0,1,2,5,177,6,197,360,338,339],[]),
([0,1,2,5,6,197,360,361,338,339,362],[]),
([0,1,2,5,6,197,360,338,339],[363]),
([0,1,2,5,6,197,27,360,338,339],[364]),
([0,1,2,5,6,197,360,338,339],[365]),
([0,1,2,5,197,360,338,71,339],[]),
([0,1,2,5,197,360,91,338,339,92],[]),
([0,1,2,5,197,16,360,338,339],[99]),
([0,1,2,5,197,40,360,338,339],[109]),
([0,1,2,5,197,115,360,338,339],[117]),
([0,1,2,4,5,197,19,336,337,338,339],[]),
([0,1,2,5,6,197,338,339],[340]),
([0,1,2,5,197,338,71,339],[340]),
([0,1,2,5,197,91,338,339,92],[340]),
([0,1,2,5,197,16,338,339],[99,340]),
([0,1,2,5,197,40,338,339],[340,109]),
([0,1,2,5,197,115,338,339],[340,117]),
([0,1,2,5,6,197,338,339],[341]),
([0,1,2,5,197,338,71,339],[341]),
([0,1,2,5,197,91,338,339,92],[341]),
([0,1,2,5,197,16,338,339],[99,341]),
([0,1,2,5,197,40,338,339],[341,109]),
([0,1,2,5,197,115,338,339],[341,117]),
([0,1,2,5,197,342,338,339],[343]),
([0,1,2,5,197,34,338,339],[344]),
([0,1,2,5,6,197,268,90,339,345,346],[]),
([0,1,2,5,197,90,347,339,345],[348]),
([0,1,2,5,197,90,215,349,339,345],[350]),
([0,1,2,5,197,90,34,40,339,345],[351]),
([0,1,2,5,6,197,10,339],[352]),
([0,1,2,5,6,197,339,43],[352]),
([0,1,2,5,6,197,51,339,52],[352])]

def frameChunk13 : Array (List ℕ × List ℕ) := #[
([0,1,2,5,6,197,339,56],[352]),
([0,1,2,5,6,197,34,339],[352,60]),
([0,1,2,5,6,197,16,68,69,339],[352,141]),
([0,1,2,5,177,197,179,71,339],[352]),
([0,1,2,4,5,197,70,71,339,72],[352]),
([0,1,2,5,197,71,339,74],[352]),
([0,1,2,5,197,71,339],[352,77]),
([0,1,2,5,197,27,71,339],[352,80]),
([0,1,2,5,197,71,339],[352,89]),
([0,1,2,5,197,91,339,92],[352]),
([0,1,2,5,197,16,339],[99,352]),
([0,1,2,5,197,40,339],[352,109]),
([0,1,2,5,197,115,339],[352,117]),
([0,1,2,5,6,197,215,339],[354]),
([0,1,2,5,197,215,71,339],[354]),
([0,1,2,5,197,215,91,339,92],[354]),
([0,1,2,5,197,16,215,339],[99,354]),
([0,1,2,5,197,215,40,339],[354,109]),
([0,1,2,5,197,215,115,339],[354,117]),
([0,1,2,5,6,197,10,339],[359]),
([0,1,2,5,6,197,339,43],[359]),
([0,1,2,5,6,197,51,339,52],[359]),
([0,1,2,5,6,197,339,56],[359]),
([0,1,2,5,6,197,34,339],[60,359]),
([0,1,2,5,6,197,16,68,69,339],[359,141]),
([0,1,2,5,177,197,179,71,339],[359]),
([0,1,2,4,5,197,70,71,339,72],[359]),
([0,1,2,5,197,71,339,74],[359]),
([0,1,2,5,197,71,339],[77,359]),
([0,1,2,5,197,27,71,339],[80,359]),
([0,1,2,5,197,71,339],[359,89]),
([0,1,2,5,197,91,339,92],[359]),
([0,1,2,5,197,16,339],[99,359]),
([0,1,2,5,197,40,339],[109,359]),
([0,1,2,5,197,115,339],[117,359]),
([0,1,2,4,366,228,55,367],[368]),
([0,1,2,4,366,228,55,369],[368]),
([0,1,2,4,5,366,228,20,55,370],[368]),
([0,1,2,4,366,228,55],[368,371]),
([0,1,2,4,366,228,55],[368,372]),
([0,1,2,4,366,16,228,68,55,373],[368,374]),
([0,1,2,4,5,366,228,55],[375]),
([0,1,2,4,366,228,55,367],[376]),
([0,1,2,4,366,228,55,369],[376]),
([0,1,2,4,5,366,228,20,55,370],[376]),
([0,1,2,4,366,228,55],[371,376]),
([0,1,2,4,366,228,55],[376,372]),
([0,1,2,4,366,16,228,68,55,373],[376,374]),
([0,1,2,4,366,228,55,377],[378]),
([0,1,2,4,5,6,228,379,55,380,381],[]),
([0,1,2,4,228,382,379,55,380],[383]),
([0,1,2,4,11,228,379,55,380],[384]),
([0,1,2,4,228,379,55,380],[385]),
([0,1,2,4,5,228,55],[368,386]),
([0,1,2,4,5,228,55],[386,375]),
([0,1,2,4,5,228,55],[386,376]),
([0,1,2,4,5,228,55,377],[386,378]),
([0,1,2,4,18,29,228,55,210],[387]),
([0,1,2,4,5,19,228,55,210],[388,387]),
([0,1,2,4,228,215,55,210],[389,387]),
([0,1,2,4,27,228,55,210],[387,390]),
([0,1,2,4,34,228,55,210],[387,391]),
([0,1,2,4,34,16,228,54,55],[392]),
([0,1,2,197,41,366,228,55,367],[])]

def frameChunk14 : Array (List ℕ × List ℕ) := #[
([0,1,2,197,41,366,228,55,369],[]),
([0,1,2,5,197,41,366,228,20,55,370],[]),
([0,1,2,197,41,366,228,55],[371]),
([0,1,2,197,41,366,228,55],[372]),
([0,1,2,197,41,366,16,228,68,55,373],[]),
([0,1,2,197,366,228,55,367],[368]),
([0,1,2,197,366,228,55,369],[368]),
([0,1,2,5,197,366,228,20,55,370],[368]),
([0,1,2,197,366,228,55],[368,371]),
([0,1,2,197,366,228,55],[368,372]),
([0,1,2,197,366,16,228,68,55,373],[368,374]),
([0,1,2,5,197,366,228,55],[375]),
([0,1,2,197,366,228,55,367],[376]),
([0,1,2,197,366,228,55,369],[376]),
([0,1,2,5,197,366,228,20,55,370],[376]),
([0,1,2,197,366,228,55],[371,376]),
([0,1,2,197,366,228,55],[376,372]),
([0,1,2,197,366,16,228,68,55,373],[376,374]),
([0,1,2,197,366,228,55,377],[378]),
([0,1,2,5,6,197,228,379,55,380,381],[]),
([0,1,2,197,228,382,379,55,380],[383]),
([0,1,2,197,11,228,379,55,380],[384]),
([0,1,2,197,228,379,55,380],[385]),
([0,1,2,5,197,228,55,71],[386]),
([0,1,2,5,197,228,55,91,92],[386]),
([0,1,2,5,197,16,228,55],[99,386]),
([0,1,2,5,197,228,40,55],[386,109]),
([0,1,2,5,197,228,115,55],[386,117]),
([0,1,2,197,18,29,228,55,210],[387]),
([0,1,2,5,197,19,228,55,210],[388,387]),
([0,1,2,197,228,215,55,210],[389,387]),
([0,1,2,197,27,228,55,210],[387,390]),
([0,1,2,197,34,228,55,210],[387,391]),
([0,1,2,197,34,16,228,54,55],[392]),
([0,1,2,4,5,27,16,76,98],[]),
([0,1,2,4,27,34,16,76,49,100,101,102],[]),
([0,1,2,4,27,16,76,103,104],[144]),
([0,1,2,4,27,16,76,105,106,107],[145]),
([0,1,2,5,177,27,16,76,98],[]),
([0,1,2,177,27,34,16,76,49,100,101,102],[]),
([0,1,2,177,27,16,76,103,104],[144]),
([0,1,2,177,27,16,76,105,106,107],[145]),
([0,1,2,5,197,27,16,76,98],[]),
([0,1,2,197,27,34,16,76,49,100,101,102],[]),
([0,1,2,197,27,16,76,103,104],[144]),
([0,1,2,197,27,16,76,105,106,107],[145]),
([0,1,2,4,5,19,7,179,393,394],[]),
([0,1,2,4,7,179,393,247],[395]),
([0,1,2,4,7,179,34,393,396],[397]),
([0,1,2,4,7,179,393,332],[398]),
([0,1,2,5,197,19,7,179,393,394],[]),
([0,1,2,197,7,179,393,247],[395]),
([0,1,2,197,7,179,34,393,396],[397]),
([0,1,2,197,7,179,393,332],[398]),
([0,1,2,4,5,399,400,401,402],[]),
([0,1,2,4,5,399,403,400,402,404],[]),
([0,1,2,4,5,399,400,402],[405]),
([0,1,2,4,5,27,399,400,402],[406]),
([0,1,2,4,5,34,68,399,400,402],[407]),
([0,1,2,4,5,19,81,16,402,408],[]),
([0,1,2,4,5,222,223,105,402],[409]),
([0,1,2,4,5,105,402,249],[409]),
([0,1,2,4,5,16,105,402],[409,252]),
([0,1,2,4,5,105,255,402,256],[409,257])]

def frameChunk15 : Array (List ℕ × List ℕ) := #[
([0,1,2,4,5,27,11,402],[410]),
([0,1,2,4,5,6,10,402],[411]),
([0,1,2,4,5,6,43,402],[411]),
([0,1,2,4,5,6,51,52,402],[411]),
([0,1,2,4,5,6,402,56],[411]),
([0,1,2,4,5,6,34,402],[60,411]),
([0,1,2,4,5,6,16,68,69,402],[141,411]),
([0,1,2,4,5,70,71,72,402],[411]),
([0,1,2,4,5,71,402,74],[411]),
([0,1,2,4,5,71,402],[77,411]),
([0,1,2,4,5,27,71,402],[80,411]),
([0,1,2,4,5,71,402],[411,89]),
([0,1,2,4,5,91,92,402],[411]),
([0,1,2,4,5,16,402],[99,411]),
([0,1,2,4,5,40,402],[109,411]),
([0,1,2,4,5,115,402],[117,411]),
([0,1,2,5,177,399,400,71,402],[]),
([0,1,2,5,177,399,400,91,92,402],[]),
([0,1,2,5,177,16,399,400,402],[99]),
([0,1,2,5,177,399,40,400,402],[109]),
([0,1,2,5,177,115,399,400,402],[117]),
([0,1,2,5,177,19,81,16,402,408],[]),
([0,1,2,5,177,105,402,249],[409]),
([0,1,2,5,177,16,105,402],[409,252]),
([0,1,2,5,177,105,255,402,256],[409,257]),
([0,1,2,5,177,27,11,402],[410]),
([0,1,2,5,177,179,71,402],[411]),
([0,1,2,4,5,177,70,71,72,402],[411]),
([0,1,2,5,177,71,402,74],[411]),
([0,1,2,5,177,71,402],[77,411]),
([0,1,2,5,177,27,71,402],[80,411]),
([0,1,2,5,177,71,402],[411,89]),
([0,1,2,5,177,91,92,402],[411]),
([0,1,2,5,177,16,402],[99,411]),
([0,1,2,5,177,40,402],[109,411]),
([0,1,2,5,177,115,402],[117,411]),
([0,1,2,5,197,399,400,401,402],[]),
([0,1,2,5,197,399,403,400,402,404],[]),
([0,1,2,5,197,399,400,402],[405]),
([0,1,2,5,197,27,399,400,402],[406]),
([0,1,2,5,197,34,68,399,400,402],[407]),
([0,1,2,5,197,19,81,16,402,408],[]),
([0,1,2,5,197,222,223,105,402],[409]),
([0,1,2,5,197,105,402,249],[409]),
([0,1,2,5,197,16,105,402],[409,252]),
([0,1,2,5,197,105,255,402,256],[409,257]),
([0,1,2,5,197,27,11,402],[410]),
([0,1,2,5,6,197,10,402],[411]),
([0,1,2,5,6,197,43,402],[411]),
([0,1,2,5,6,197,51,52,402],[411]),
([0,1,2,5,6,197,402,56],[411]),
([0,1,2,5,6,197,34,402],[60,411]),
([0,1,2,5,6,197,16,68,69,402],[141,411]),
([0,1,2,5,177,197,179,71,402],[411]),
([0,1,2,4,5,197,70,71,72,402],[411]),
([0,1,2,5,197,71,402,74],[411]),
([0,1,2,5,197,71,402],[77,411]),
([0,1,2,5,197,27,71,402],[80,411]),
([0,1,2,5,197,71,402],[411,89]),
([0,1,2,5,197,91,92,402],[411]),
([0,1,2,5,197,16,402],[99,411]),
([0,1,2,5,197,40,402],[109,411]),
([0,1,2,5,197,115,402],[117,411]),
([0,1,2,4,90,54,68,412,413,414,415,416],[])]

def frameChunk16 : Array (List ℕ × List ℕ) := #[
([0,1,2,4,5,68,414,415,416],[417]),
([0,1,2,4,34,68,414,415,416],[418]),
([0,1,2,4,68,414,415,416],[419]),
([0,1,2,4,11,68,420,421,415,416],[]),
([0,1,2,4,5,68,415,416],[422]),
([0,1,2,4,54,68,247,415,416],[423]),
([0,1,2,4,68,424,415,416],[425]),
([0,1,2,4,68,415,416],[426,425]),
([0,1,2,4,5,68,415,416],[427,425]),
([0,1,2,4,68,289,415,416],[428,425]),
([0,1,2,4,68,415,416],[429,425]),
([0,1,2,4,68,424,416,430],[431]),
([0,1,2,4,68,416,430],[426,431]),
([0,1,2,4,5,68,416,430],[427,431]),
([0,1,2,4,68,289,416,430],[431,428]),
([0,1,2,4,68,416,430],[431,429]),
([0,1,2,4,19,68,432,416,430],[433]),
([0,1,2,4,68,424,416,430],[434]),
([0,1,2,4,68,416,430],[426,434]),
([0,1,2,4,5,68,416,430],[427,434]),
([0,1,2,4,68,289,416,430],[428,434]),
([0,1,2,4,68,416,430],[429,434]),
([0,1,2,4,5,132,81,68,416],[435]),
([0,1,2,4,132,436,68,437,416],[435]),
([0,1,2,4,132,27,68,416,438],[435]),
([0,1,2,4,132,68,416],[435,439]),
([0,1,2,4,132,34,68,440,416],[435,441]),
([0,1,2,4,132,16,68,115,416],[435,442]),
([0,1,2,4,5,68,332,416],[443]),
([0,1,2,4,27,54,68,444,416],[445]),
([0,1,2,4,177,11,68,420,421,415,416],[]),
([0,1,2,5,177,68,415,416],[422]),
([0,1,2,177,54,68,247,415,416],[423]),
([0,1,2,177,68,424,415,416],[425]),
([0,1,2,177,68,415,416],[426,425]),
([0,1,2,5,177,68,415,416],[427,425]),
([0,1,2,177,68,289,415,416],[428,425]),
([0,1,2,177,68,415,416],[429,425]),
([0,1,2,5,177,132,81,68,416],[435]),
([0,1,2,177,132,436,68,437,416],[435]),
([0,1,2,177,132,27,68,416,438],[435]),
([0,1,2,177,132,68,416],[435,439]),
([0,1,2,177,132,34,68,440,416],[435,441]),
([0,1,2,177,132,16,68,115,416],[435,442]),
([0,1,2,5,177,68,332,416],[443]),
([0,1,2,177,27,54,68,444,416],[445]),
([0,1,2,197,90,54,68,412,413,414,415,416],[]),
([0,1,2,5,197,68,414,415,416],[417]),
([0,1,2,197,34,68,414,415,416],[418]),
([0,1,2,197,68,414,415,416],[419]),
([0,1,2,4,197,11,68,420,421,415,416],[]),
([0,1,2,5,197,68,415,416],[422]),
([0,1,2,197,54,68,247,415,416],[423]),
([0,1,2,197,68,424,415,416],[425]),
([0,1,2,197,68,415,416],[426,425]),
([0,1,2,5,197,68,415,416],[427,425]),
([0,1,2,197,68,289,415,416],[428,425]),
([0,1,2,197,68,415,416],[429,425]),
([0,1,2,197,68,424,416,430],[431]),
([0,1,2,197,68,416,430],[426,431]),
([0,1,2,5,197,68,416,430],[427,431]),
([0,1,2,197,68,289,416,430],[431,428]),
([0,1,2,197,68,416,430],[431,429]),
([0,1,2,197,19,68,432,416,430],[433])]

def frameChunk17 : Array (List ℕ × List ℕ) := #[
([0,1,2,197,68,424,416,430],[434]),
([0,1,2,197,68,416,430],[426,434]),
([0,1,2,5,197,68,416,430],[427,434]),
([0,1,2,197,68,289,416,430],[428,434]),
([0,1,2,197,68,416,430],[429,434]),
([0,1,2,5,197,132,81,68,416],[435]),
([0,1,2,197,132,436,68,437,416],[435]),
([0,1,2,197,132,27,68,416,438],[435]),
([0,1,2,197,132,68,416],[435,439]),
([0,1,2,197,132,34,68,440,416],[435,441]),
([0,1,2,197,132,16,68,115,416],[435,442]),
([0,1,2,5,197,68,332,416],[443]),
([0,1,2,197,27,54,68,444,416],[445]),
([0,1,2,4,21,446,447,448,449],[]),
([0,1,2,4,21,446,450,448],[451]),
([0,1,2,4,21,452,446,448],[453]),
([0,1,2,4,19,21,446,40,454,448],[455]),
([0,1,2,4,21,446,448],[456,455]),
([0,1,2,4,21,16,452,446,448],[457,455]),
([0,1,2,4,21,446,49,448],[458,455]),
([0,1,2,4,21,446,448],[455,459]),
([0,1,2,197,21,446,447,448,449],[]),
([0,1,2,197,21,446,450,448],[451]),
([0,1,2,197,21,452,446,448],[453]),
([0,1,2,197,19,21,446,40,454,448],[455]),
([0,1,2,197,21,446,448],[456,455]),
([0,1,2,197,21,16,452,446,448],[457,455]),
([0,1,2,197,21,446,49,448],[458,455]),
([0,1,2,197,21,446,448],[455,459]),
([0,1,2,4,5,9,215,353,460],[]),
([0,1,2,4,5,132,9,215,460,355],[]),
([0,1,2,4,5,9,215,460],[356]),
([0,1,2,4,5,27,9,215,148,460],[357]),
([0,1,2,4,5,9,16,215,460],[358]),
([0,1,2,5,177,9,215,460,71],[]),
([0,1,2,5,177,9,215,91,460,92],[]),
([0,1,2,5,177,9,16,215,460],[99]),
([0,1,2,5,177,9,215,40,460],[109]),
([0,1,2,5,177,9,215,115,460],[117]),
([0,1,2,3,5,197,9,215,460],[]),
([0,1,2,5,197,11,9,16,215,460],[]),
([0,1,2,5,197,73,27,9,215,460,130],[]),
([0,1,2,5,197,9,215,460],[138]),
([0,1,2,5,197,9,215,68,148,460],[149]),
([0,1,2,5,197,9,215,155,460],[158]),
([0,1,2,3,4,318,319,461,462,463],[]),
([0,1,2,4,318,319,462,463],[464]),
([0,1,2,4,5,318,319,462,463],[465]),
([0,1,2,4,27,318,319,462,463],[466]),
([0,1,2,4,318,319,467,463],[468]),
([0,1,2,4,318,452,319,463],[469]),
([0,1,2,4,318,319,320,463],[470]),
([0,1,2,4,5,73,318,319,463,321],[470]),
([0,1,2,4,318,54,319,463,322],[470]),
([0,1,2,4,318,319,463],[323,470]),
([0,1,2,4,318,319,463],[324,470]),
([0,1,2,4,5,132,318,319,463,325],[470]),
([0,1,2,4,318,319,463],[326,470]),
([0,1,2,4,27,318,319,289,463],[327,470]),
([0,1,2,4,34,318,319,38,463],[328,470]),
([0,1,2,3,197,318,319,461,462,463],[]),
([0,1,2,197,318,319,462,463],[464]),
([0,1,2,5,197,318,319,462,463],[465]),
([0,1,2,197,27,318,319,462,463],[466])]

def frameChunk18 : Array (List ℕ × List ℕ) := #[
([0,1,2,197,318,319,467,463],[468]),
([0,1,2,197,318,452,319,463],[469]),
([0,1,2,4,197,318,319,320,463],[470]),
([0,1,2,5,197,73,318,319,463,321],[470]),
([0,1,2,197,318,54,319,463,322],[470]),
([0,1,2,197,318,319,463],[323,470]),
([0,1,2,197,318,319,463],[324,470]),
([0,1,2,5,197,132,318,319,463,325],[470]),
([0,1,2,197,318,319,463],[326,470]),
([0,1,2,197,27,318,319,289,463],[327,470]),
([0,1,2,197,34,318,319,38,463],[328,470]),
([0,1,2,4,5,16,123,98,471,124],[]),
([0,1,2,4,5,11,34,16,98,471],[125]),
([0,1,2,4,5,16,126,98,471],[127]),
([0,1,2,4,5,16,98,471],[128]),
([0,1,2,4,34,16,49,100,101,102,471],[]),
([0,1,2,4,27,16,103,104,471],[144]),
([0,1,2,4,16,105,106,107,471],[145]),
([0,1,2,5,177,11,34,16,98,471],[125]),
([0,1,2,5,177,16,126,98,471],[127]),
([0,1,2,5,177,16,98,471],[128]),
([0,1,2,177,34,16,49,100,101,102,471],[]),
([0,1,2,177,27,16,103,104,471],[144]),
([0,1,2,177,16,105,106,107,471],[145]),
([0,1,2,5,197,16,123,98,471,124],[]),
([0,1,2,5,197,11,34,16,98,471],[125]),
([0,1,2,5,197,16,126,98,471],[127]),
([0,1,2,5,197,16,98,471],[128]),
([0,1,2,197,34,16,49,100,101,102,471],[]),
([0,1,2,197,27,16,103,104,471],[144]),
([0,1,2,197,16,105,106,107,471],[145]),
([0,1,2,4,6,11,472,473,200],[]),
([0,1,2,4,5,6,11,472,212,473,213],[]),
([0,1,2,4,6,11,472,473],[217]),
([0,1,2,4,6,11,115,472,473],[220]),
([0,1,2,4,6,11,16,472,473],[221]),
([0,1,2,4,6,197,11,472,473],[]),
([0,1,2,4,5,27,452,474,475],[476]),
([0,1,2,4,5,73,452,477,475],[478]),
([0,1,2,4,5,73,452,475,479],[478]),
([0,1,2,4,5,73,452,475],[480,478]),
([0,1,2,4,5,73,452,475],[478,481]),
([0,1,2,4,5,73,34,452,38,475],[478,482]),
([0,1,2,4,5,452,483,475],[484]),
([0,1,2,5,177,73,452,475],[478]),
([0,1,2,5,177,452,483,475],[484]),
([0,1,2,5,197,27,452,474,475],[476]),
([0,1,2,5,197,73,452,475],[478]),
([0,1,2,5,197,452,483,475],[484]),
([0,1,2,4,485,486,487,488,489],[]),
([0,1,2,4,5,485,486,487,488],[490]),
([0,1,2,4,16,485,486,487,491,488],[492]),
([0,1,2,4,485,86,486,487,488],[493]),
([0,1,2,197,485,486,487,488,489],[]),
([0,1,2,5,197,485,486,487,488],[490]),
([0,1,2,197,16,485,486,487,491,488],[492]),
([0,1,2,197,485,86,486,487,488],[493]),
([0,1,2,4,34,222,223,105,494],[]),
([0,1,2,4,5,34,105,494,249],[]),
([0,1,2,4,34,16,105,494],[252]),
([0,1,2,4,34,105,255,494,256],[257]),
([0,1,2,5,177,34,105,494,249],[]),
([0,1,2,177,34,16,105,494],[252]),
([0,1,2,177,34,105,255,494,256],[257])]

def frameChunk19 : Array (List ℕ × List ℕ) := #[
([0,1,2,197,34,222,223,105,494],[]),
([0,1,2,5,197,34,105,494,249],[]),
([0,1,2,197,34,16,105,494],[252]),
([0,1,2,197,34,105,255,494,256],[257]),
([0,1,2,3,4,5,495,496,497,498],[]),
([0,1,2,4,5,7,11,497,498],[499]),
([0,1,2,4,5,177,219,500,497,498],[501]),
([0,1,2,4,5,497,498],[502,501]),
([0,1,2,4,5,497,498],[503,501]),
([0,1,2,4,5,497,498],[501,504]),
([0,1,2,4,5,497,498],[501,505]),
([0,1,2,4,5,506,497,498],[507]),
([0,1,2,4,5,115,497,498],[508]),
([0,1,2,3,5,177,495,496,497,498],[]),
([0,1,2,5,177,7,11,497,498],[499]),
([0,1,2,5,177,71,497,498],[501]),
([0,1,2,5,177,91,92,497,498],[501]),
([0,1,2,5,177,16,497,498],[99,501]),
([0,1,2,5,177,40,497,498],[501,109]),
([0,1,2,5,177,115,497,498],[501,117]),
([0,1,2,5,177,506,497,498],[507]),
([0,1,2,5,177,115,497,498],[508]),
([0,1,2,3,5,197,495,496,497,498],[]),
([0,1,2,5,197,7,11,497,498],[499]),
([0,1,2,5,177,197,219,500,497,498],[501]),
([0,1,2,5,197,497,498],[502,501]),
([0,1,2,5,197,497,498],[503,501]),
([0,1,2,5,197,497,498],[501,504]),
([0,1,2,5,197,497,498],[501,505]),
([0,1,2,5,197,506,497,498],[507]),
([0,1,2,5,197,115,497,498],[508]),
([0,1,2,4,18,267,509,510,511],[]),
([0,1,2,4,18,267,510,511],[512]),
([0,1,2,4,18,267,34,510,511],[513]),
([0,1,2,4,18,27,267,514,510,511],[515]),
([0,1,2,4,197,18,267,510,511],[]),
([0,1,2,4,16,516,275,517,518],[519]),
([0,1,2,4,5,19,16,520,517,521,518],[]),
([0,1,2,4,27,16,517,518],[522]),
([0,1,2,5,177,19,16,520,517,521,518],[]),
([0,1,2,177,27,16,517,518],[522]),
([0,1,2,4,197,16,516,275,517,518],[519]),
([0,1,2,5,197,19,16,520,517,521,518],[]),
([0,1,2,197,27,16,517,518],[522]),
([0,1,2,4,5,19,523,524,525,526],[527]),
([0,1,2,4,16,525,526],[528]),
([0,1,2,4,34,336,525,526],[529,530]),
([0,1,2,4,5,34,525,526],[531,530]),
([0,1,2,4,34,155,525,526],[532,530]),
([0,1,2,4,34,525,526],[530,533]),
([0,1,2,4,197,27,525,526,534],[]),
([0,1,2,5,197,19,523,524,525,526],[527]),
([0,1,2,197,16,525,526],[528]),
([0,1,2,197,34,336,525,526],[529,530]),
([0,1,2,5,197,34,525,526],[531,530]),
([0,1,2,197,34,155,525,526],[532,530]),
([0,1,2,197,34,525,526],[530,533]),
([0,1,2,3,4,5,9,339,535,536],[]),
([0,1,2,4,5,29,9,537,538,339,536,539],[]),
([0,1,2,4,5,9,339,536],[540]),
([0,1,2,4,5,9,339,536],[541]),
([0,1,2,3,5,177,9,339,535,536],[]),
([0,1,2,5,177,29,9,537,538,339,536,539],[]),
([0,1,2,5,177,9,339,536],[540])]

def frameChunk20 : Array (List ℕ × List ℕ) := #[
([0,1,2,5,177,9,339,536],[541]),
([0,1,2,3,5,197,9,339,535,536],[]),
([0,1,2,5,197,29,9,537,538,339,536,539],[]),
([0,1,2,5,197,9,339,536],[540]),
([0,1,2,5,197,9,339,536],[541]),
([0,1,2,4,542,222,223,543],[]),
([0,1,2,197,542,222,223,543],[]),
([0,1,2,4,5,19,181,544,545],[546]),
([0,1,2,4,547,544,545],[548]),
([0,1,2,4,549,544,550,545],[548]),
([0,1,2,4,551,544,545],[552,548]),
([0,1,2,4,544,545],[553,548]),
([0,1,2,4,27,227,544,545],[554,548]),
([0,1,2,4,177,555,544,545],[556]),
([0,1,2,5,177,19,181,544,545],[546]),
([0,1,2,177,547,544,545],[548]),
([0,1,2,177,551,544,545],[552,548]),
([0,1,2,177,544,545],[553,548]),
([0,1,2,177,27,227,544,545],[554,548]),
([0,1,2,4,197,555,544,545],[556]),
([0,1,2,5,197,19,181,544,545],[546]),
([0,1,2,197,547,544,545],[548]),
([0,1,2,197,549,544,550,545],[548]),
([0,1,2,197,551,544,545],[552,548]),
([0,1,2,197,544,545],[553,548]),
([0,1,2,197,27,227,544,545],[554,548]),
([0,1,2,4,228,557,55,558,559,560,561],[]),
([0,1,2,4,132,228,562,55,563,560,561,564],[]),
([0,1,2,4,5,452,228,55,560,561],[565]),
([0,1,2,4,27,16,228,55,560,561],[566]),
([0,1,2,4,197,228,55,560,561],[]),
([0,1,2,4,5,567,568,569,570],[]),
([0,1,2,4,5,11,568,570],[571]),
([0,1,2,4,5,572,573,568,570],[574]),
([0,1,2,4,5,575,568,570],[576]),
([0,1,2,5,177,567,568,569,570],[]),
([0,1,2,5,177,11,568,570],[571]),
([0,1,2,5,177,572,573,568,570],[574]),
([0,1,2,5,177,575,568,570],[576]),
([0,1,2,5,197,567,568,569,570],[]),
([0,1,2,5,197,11,568,570],[571]),
([0,1,2,5,197,572,573,568,570],[574]),
([0,1,2,5,197,575,568,570],[576]),
([0,1,2,4,27,16,86,76,577],[]),
([0,1,2,177,27,16,86,76,577],[]),
([0,1,2,197,27,16,86,76,577],[]),
([0,1,2,4,268,537,578,579],[]),
([0,1,2,197,268,537,578,579],[]),
([0,1,2,4,5,179,38,580,581],[582]),
([0,1,2,4,5,68,38,580,581],[583]),
([0,1,2,4,5,38,584,580,581],[585]),
([0,1,2,5,177,132,38,580,586,581],[]),
([0,1,2,5,177,68,38,580,581],[583]),
([0,1,2,5,177,38,584,580,581],[585]),
([0,1,2,5,6,197,38,587,588,580,581],[]),
([0,1,2,5,197,38,589,580,581],[590]),
([0,1,2,5,197,38,205,580,581],[591]),
([0,1,2,5,197,38,580,581],[592]),
([0,1,2,4,7,179,593,594,393,212,595],[]),
([0,1,2,4,197,7,179,593,594,393,212,595],[]),
([0,1,2,4,29,596,597,105,598,599,600],[]),
([0,1,2,4,601,105,599,600],[602]),
([0,1,2,4,105,599,600],[603]),
([0,1,2,4,5,34,115,105,599,600],[604])]

def frameChunk21 : Array (List ℕ × List ℕ) := #[
([0,1,2,5,177,105,599,600,249],[]),
([0,1,2,177,16,105,599,600],[252]),
([0,1,2,177,105,599,255,256,600],[257]),
([0,1,2,197,29,596,597,105,598,599,600],[]),
([0,1,2,197,601,105,599,600],[602]),
([0,1,2,197,105,599,600],[603]),
([0,1,2,5,197,34,115,105,599,600],[604]),
([0,1,2,4,605,606,607,608],[]),
([0,1,2,197,605,606,607,608],[]),
([0,1,2,4,5,9,609,402,610],[]),
([0,1,2,5,177,9,609,402,610],[]),
([0,1,2,5,197,9,609,402,610],[]),
([0,1,2,4,90,611,612,613],[]),
([0,1,2,197,90,611,612,613],[]),
([0,1,2,4,16,614,615,616],[]),
([0,1,2,177,16,614,615,616],[]),
([0,1,2,197,16,614,615,616],[]),
([0,1,2,4,18,19,29,267,292,617,618,619],[]),
([0,1,2,4,197,18,19,29,267,292,617,618,619],[]),
([0,1,2,4,5,6,8,10],[620]),
([0,1,2,4,5,6,20,10],[620]),
([0,1,2,4,5,6,27,21,10,28],[620]),
([0,1,2,4,5,6,10],[30,620]),
([0,1,2,4,5,6,10,38],[620,39]),
([0,1,2,4,5,6,34,10,40],[620,139]),
([0,1,2,4,5,6,41,42,43],[620]),
([0,1,2,4,5,6,44,43,45],[620]),
([0,1,2,4,5,6,46,43,47],[620]),
([0,1,2,4,5,6,43],[620,48]),
([0,1,2,4,5,6,49,43],[620,50]),
([0,1,2,4,5,6,51,52],[620]),
([0,1,2,4,5,6,56],[57,620]),
([0,1,2,4,5,6,219,56],[57,620]),
([0,1,2,4,5,6,18,73,56],[57,620]),
([0,1,2,4,5,6,56],[620,58]),
([0,1,2,4,5,6,22,59,56],[620,140]),
([0,1,2,4,5,6,34],[620,60]),
([0,1,2,4,5,6,16,68,69],[620,141]),
([0,1,2,4,5,70,71,72],[620]),
([0,1,2,4,5,71,74],[620]),
([0,1,2,4,5,71],[620,77]),
([0,1,2,4,5,27,71],[620,80]),
([0,1,2,4,5,71],[620,89]),
([0,1,2,4,5,91,92],[620]),
([0,1,2,4,5,16,98],[99,620]),
([0,1,2,4,5,34,16,49,100,101,102],[]),
([0,1,2,4,5,27,16,103,104],[99,620,144]),
([0,1,2,4,5,16,105,106,107],[99,620,145]),
([0,1,2,4,5,6,40,108],[620,109]),
([0,1,2,4,5,73,40,110],[620,109]),
([0,1,2,4,5,40],[111,620,109]),
([0,1,2,4,5,27,40],[620,109,112]),
([0,1,2,4,5,40,113],[620,109,114]),
([0,1,2,4,5,115,116],[620,117]),
([0,1,2,4,5,115,118],[620,117]),
([0,1,2,4,5,34,16,115,119],[620,117]),
([0,1,2,4,5,115],[620,120,117]),
([0,1,2,4,5,68,115,121],[620,117,122]),
([0,1,2,5,177,178,179,71],[620]),
([0,1,2,5,177,11,179,71,180],[620]),
([0,1,2,5,177,179,181,71,182],[620]),
([0,1,2,5,177,179,71],[620,183]),
([0,1,2,5,177,179,71],[620,184]),
([0,1,2,5,177,179,16,71],[620,185])]

def frameChunk22 : Array (List ℕ × List ℕ) := #[
([0,1,2,4,5,177,70,71,72],[620]),
([0,1,2,5,177,71,74],[620]),
([0,1,2,5,177,71],[620,77]),
([0,1,2,5,177,27,71],[620,80]),
([0,1,2,5,177,71],[620,89]),
([0,1,2,5,177,91,92],[620]),
([0,1,2,5,177,16],[99,620]),
([0,1,2,5,177,40],[620,109]),
([0,1,2,5,177,115,116],[620,117]),
([0,1,2,5,177,115,118],[620,117]),
([0,1,2,5,177,34,16,115,119],[620,117]),
([0,1,2,5,177,115],[620,120,117]),
([0,1,2,5,177,68,115,121],[620,117,122]),
([0,1,2,5,6,197,8,10],[620]),
([0,1,2,4,5,6,197,20,10],[620]),
([0,1,2,5,6,197,27,21,10,28],[620]),
([0,1,2,5,6,197,10],[30,620]),
([0,1,2,5,6,197,10,38],[620,39]),
([0,1,2,5,6,197,34,10,40],[620,139]),
([0,1,2,5,6,197,41,42,43],[620]),
([0,1,2,5,6,197,44,43,45],[620]),
([0,1,2,5,6,197,46,43,47],[620]),
([0,1,2,5,6,197,43],[620,48]),
([0,1,2,5,6,197,49,43],[620,50]),
([0,1,2,5,6,197,51,52],[620]),
([0,1,2,5,6,197,56],[57,620]),
([0,1,2,5,6,197,56],[620,58]),
([0,1,2,5,6,197,22,59,56],[620,140]),
([0,1,2,5,6,197,34],[620,60]),
([0,1,2,5,6,197,16,68,69],[620,141]),
([0,1,2,5,177,197,179,71],[620]),
([0,1,2,4,5,197,70,71,72],[620]),
([0,1,2,5,197,71,74],[620]),
([0,1,2,5,197,71],[620,77]),
([0,1,2,5,197,27,71],[620,80]),
([0,1,2,5,197,71],[620,89]),
([0,1,2,5,197,91,92],[620]),
([0,1,2,5,197,16],[99,620]),
([0,1,2,5,197,40],[620,109]),
([0,1,2,3,5,197,115],[620,117]),
([0,1,2,5,197,115,116],[620,117]),
([0,1,2,5,197,115,118],[620,117]),
([0,1,2,5,197,34,16,115,119],[620,117]),
([0,1,2,5,197,115],[620,120,117]),
([0,1,2,5,197,68,115,121],[620,117,122]),
([0,1,2,4,5,241,621,622],[623]),
([0,1,2,4,241,621,622],[624]),
([0,1,2,5,197,241,621,622],[623]),
([0,1,2,197,241,621,622],[624]),
([0,1,2,4,18,11,68,472,416,625],[626]),
([0,1,2,4,9,68,416,625],[627]),
([0,1,2,177,201,68,416,628,625],[]),
([0,1,2,4,177,18,11,68,472,416,625],[]),
([0,1,2,177,9,68,416,625],[627]),
([0,1,2,197,201,68,416,628,625],[]),
([0,1,2,4,197,18,11,68,472,416,625],[]),
([0,1,2,197,9,68,416,625],[627]),
([0,1,2,4,6,11,12,629,630],[]),
([0,1,2,6,197,11,12,629,630],[]),
([0,1,2,4,5,20,339,631,632,633],[]),
([0,1,2,5,177,20,339,631,632,633],[]),
([0,1,2,5,197,20,339,631,632,633],[]),
([0,1,2,4,21,634,446,635,636,448,637],[]),
([0,1,2,4,197,21,634,446,635,636,448,637],[])]

def frameChunk23 : Array (List ℕ × List ℕ) := #[
([0,1,2,4,5,16,123,98,124],[638]),
([0,1,2,4,5,11,34,16,98],[125,638]),
([0,1,2,4,5,16,126,98],[638,127]),
([0,1,2,4,5,16,98],[638,128]),
([0,1,2,4,34,16,49,100,101,102],[638]),
([0,1,2,4,27,16,103,104],[144,638]),
([0,1,2,4,16,105,106,107],[638,145]),
([0,1,2,5,177,11,34,16,98],[125,638]),
([0,1,2,5,177,16,126,98],[638,127]),
([0,1,2,5,177,16,98],[638,128]),
([0,1,2,177,34,16,49,100,101,102],[638]),
([0,1,2,177,27,16,103,104],[144,638]),
([0,1,2,177,16,105,106,107],[638,145]),
([0,1,2,5,197,16,123,98,124],[638]),
([0,1,2,5,197,11,34,16,98],[125,638]),
([0,1,2,5,197,16,126,98],[638,127]),
([0,1,2,5,197,16,98],[638,128]),
([0,1,2,197,34,16,49,100,101,102],[638]),
([0,1,2,197,27,16,103,104],[144,638]),
([0,1,2,197,16,105,106,107],[638,145]),
([0,1,2,4,19,73,27,593,639,640,641],[]),
([0,1,2,4,5,639,640,641],[642]),
([0,1,2,197,19,73,27,593,639,640,641],[]),
([0,1,2,5,197,639,640,641],[642]),
([0,1,2,4,5,9,215,460,643,644],[]),
([0,1,2,5,177,9,215,460,643,644],[]),
([0,1,2,5,197,9,215,460,643,644],[]),
([0,1,2,4,54,121,105,645,646],[]),
([0,1,2,177,54,121,105,645,646],[]),
([0,1,2,197,54,121,105,645,646],[]),
([0,1,2,4,318,319,647,648,463,649],[]),
([0,1,2,4,197,318,319,647,648,463,649],[]),
([0,1,2,4,5,20,650,651,652],[653]),
([0,1,2,4,5,6,651],[653,654]),
([0,1,2,4,5,71,651],[653,654]),
([0,1,2,4,5,91,651,92],[653,654]),
([0,1,2,4,5,16,651],[99,653,654]),
([0,1,2,4,5,40,651],[653,109,654]),
([0,1,2,4,5,115,651],[653,654,117]),
([0,1,2,4,5,6,651],[653,655]),
([0,1,2,4,5,71,651],[653,655]),
([0,1,2,4,5,91,651,92],[653,655]),
([0,1,2,4,5,16,651],[99,653,655]),
([0,1,2,4,5,40,651],[653,109,655]),
([0,1,2,4,5,115,651],[653,117,655]),
([0,1,2,5,177,20,650,651,652],[653]),
([0,1,2,5,177,71,651],[653,654]),
([0,1,2,5,177,91,651,92],[653,654]),
([0,1,2,5,177,16,651],[99,653,654]),
([0,1,2,5,177,40,651],[653,109,654]),
([0,1,2,5,177,115,651],[653,654,117]),
([0,1,2,5,177,71,651],[653,655]),
([0,1,2,5,177,91,651,92],[653,655]),
([0,1,2,5,177,16,651],[99,653,655]),
([0,1,2,5,177,40,651],[653,109,655]),
([0,1,2,5,177,115,651],[653,117,655]),
([0,1,2,5,197,20,650,651,652],[653]),
([0,1,2,5,6,197,651],[653,654]),
([0,1,2,5,197,71,651],[653,654]),
([0,1,2,5,197,91,651,92],[653,654]),
([0,1,2,5,197,16,651],[99,653,654]),
([0,1,2,5,197,40,651],[653,109,654]),
([0,1,2,5,197,115,651],[653,654,117]),
([0,1,2,5,6,197,651],[653,655])]

def frameChunk24 : Array (List ℕ × List ℕ) := #[
([0,1,2,5,197,71,651],[653,655]),
([0,1,2,5,197,91,651,92],[653,655]),
([0,1,2,5,197,16,651],[99,653,655]),
([0,1,2,5,197,40,651],[653,109,655]),
([0,1,2,5,197,115,651],[653,117,655]),
([0,1,2,4,656,657,658,659,660,661],[]),
([0,1,2,197,656,657,658,659,660,661],[]),
([0,1,2,4,27,16,76,662,471,663],[]),
([0,1,2,177,27,16,76,662,471,663],[]),
([0,1,2,197,27,16,76,662,471,663],[]),
([0,1,2,4,477,664,665,666,667],[]),
([0,1,2,197,477,664,665,666,667],[]),
([0,1,2,4,5,668,669],[670,671]),
([0,1,2,4,5,672,668,669],[671,673]),
([0,1,2,4,5,27,668,669],[671,674]),
([0,1,2,5,177,668,669],[670,671]),
([0,1,2,5,177,672,668,669],[671,673]),
([0,1,2,5,177,27,668,669],[671,674]),
([0,1,2,5,197,668,669],[670,671]),
([0,1,2,5,197,672,668,669],[671,673]),
([0,1,2,5,197,27,668,669],[671,674]),
([0,1,2,4,6,18,267,11,472,473,675,676],[]),
([0,1,2,4,6,197,18,267,11,472,473,675,676],[]),
([0,1,2,4,5,6,677],[678,679]),
([0,1,2,4,27,34,79,677],[678,680]),
([0,1,2,4,27,34,81,82,677],[678,680]),
([0,1,2,4,5,27,34,83,677],[678,680]),
([0,1,2,4,27,34,84,677],[678,85,680]),
([0,1,2,4,27,34,86,677],[678,87,680]),
([0,1,2,4,27,34,677],[678,680,88]),
([0,1,2,4,11,681,677],[678,682]),
([0,1,2,4,11,200,677],[678,682]),
([0,1,2,4,5,11,212,213,677],[678,682]),
([0,1,2,4,11,677],[678,217,682]),
([0,1,2,4,11,115,677],[678,220,682]),
([0,1,2,4,11,16,677],[678,221,682]),
([0,1,2,177,27,34,677],[678,680]),
([0,1,2,177,11,677],[678,682]),
([0,1,2,5,6,197,677],[678,679]),
([0,1,2,197,27,34,677],[678,680]),
([0,1,2,197,11,677],[678,682]),
([0,1,2,4,19,7,179,206,393,683,684,685],[]),
([0,1,2,197,19,7,179,206,393,683,684,685],[]),
([0,1,2,4,5,9,452,686,687,475,688],[]),
([0,1,2,5,177,9,452,686,687,475,688],[]),
([0,1,2,5,197,9,452,686,687,475,688],[]),
([0,1,2,4,689,690,691,692,693],[]),
([0,1,2,197,689,690,691,692,693],[]),
([0,1,2,4,16,694,695],[696]),
([0,1,2,177,16,694,695],[696]),
([0,1,2,197,16,694,695],[696]),
([0,1,2,4,485,486,487,488,697,698],[]),
([0,1,2,4,197,485,486,487,488,697,698],[]),
([0,1,2,4,5,399,400,339,402],[699]),
([0,1,2,4,5,19,81,16,339,402,408],[]),
([0,1,2,4,5,339,105,402],[409,699]),
([0,1,2,4,5,27,11,339,402],[699,410]),
([0,1,2,4,5,339,402],[699,411]),
([0,1,2,5,177,399,400,339,402],[699]),
([0,1,2,5,177,19,81,16,339,402,408],[]),
([0,1,2,5,177,339,105,402],[409,699]),
([0,1,2,5,177,27,11,339,402],[699,410]),
([0,1,2,5,177,339,402],[699,411]),
([0,1,2,5,197,399,400,339,402],[699])]

def frameChunk25 : Array (List ℕ × List ℕ) := #[
([0,1,2,5,197,19,81,16,339,402,408],[]),
([0,1,2,5,197,339,105,402],[409,699]),
([0,1,2,5,197,27,11,339,402],[699,410]),
([0,1,2,5,197,339,402],[699,411]),
([0,1,2,4,46,700,701,702,703],[]),
([0,1,2,197,46,700,701,702,703],[]),
([0,1,2,4,34,289,704,105,494,705,706],[]),
([0,1,2,177,34,289,704,105,494,705,706],[]),
([0,1,2,197,34,289,704,105,494,705,706],[]),
([0,1,2,4,70,707,708],[709]),
([0,1,2,197,70,707,708],[709]),
([0,1,2,4,5,6,8,10],[710]),
([0,1,2,4,5,6,20,10],[710]),
([0,1,2,4,5,6,27,21,10,28],[710]),
([0,1,2,4,5,6,10],[30,710]),
([0,1,2,4,5,6,10,38],[39,710]),
([0,1,2,4,5,6,34,10,40],[710,139]),
([0,1,2,4,5,6,41,42,43],[710]),
([0,1,2,4,5,6,44,43,45],[710]),
([0,1,2,4,5,6,46,43,47],[710]),
([0,1,2,4,5,6,43],[48,710]),
([0,1,2,4,5,6,49,43],[710,50]),
([0,1,2,4,5,6,51,52],[710]),
([0,1,2,4,5,6,56],[57,710]),
([0,1,2,4,5,6,56],[710,58]),
([0,1,2,4,5,6,22,59,56],[710,140]),
([0,1,2,4,5,6,34],[710,60]),
([0,1,2,4,5,6,16,68,69],[710,141]),
([0,1,2,4,5,70,71,72],[710]),
([0,1,2,4,5,71,74],[710]),
([0,1,2,4,5,71],[77,710]),
([0,1,2,4,5,27,71],[710,80]),
([0,1,2,4,5,71],[710,89]),
([0,1,2,4,5,91,92],[710]),
([0,1,2,4,5,16,98],[99,710]),
([0,1,2,4,5,27,16,103,104],[99,144,710]),
([0,1,2,4,5,16,105,106,107],[99,710,145]),
([0,1,2,4,5,6,40,108],[109,710]),
([0,1,2,4,5,73,40,110],[109,710]),
([0,1,2,4,5,40],[111,109,710]),
([0,1,2,4,5,27,40],[109,710,112]),
([0,1,2,4,5,40,113],[109,710,114]),
([0,1,2,4,5,115,116],[710,117]),
([0,1,2,4,5,115,118],[710,117]),
([0,1,2,4,5,34,16,115,119],[710,117]),
([0,1,2,4,5,115],[710,120,117]),
([0,1,2,4,5,68,115,121],[710,117,122]),
([0,1,2,5,177,178,179,71],[710]),
([0,1,2,5,177,11,179,71,180],[710]),
([0,1,2,5,177,179,181,71,182],[710]),
([0,1,2,5,177,179,71],[183,710]),
([0,1,2,5,177,179,71],[710,184]),
([0,1,2,5,177,179,16,71],[710,185]),
([0,1,2,4,5,177,70,71,72],[710]),
([0,1,2,5,177,71,74],[710]),
([0,1,2,5,177,71],[77,710]),
([0,1,2,5,177,27,71],[710,80]),
([0,1,2,5,177,71],[710,89]),
([0,1,2,5,177,91,92],[710]),
([0,1,2,5,177,16],[99,710]),
([0,1,2,5,177,40],[109,710]),
([0,1,2,5,177,115,116],[710,117]),
([0,1,2,5,177,115,118],[710,117]),
([0,1,2,5,177,34,16,115,119],[710,117])]

def frameChunk26 : Array (List ℕ × List ℕ) := #[
([0,1,2,5,177,115],[710,120,117]),
([0,1,2,5,177,68,115,121],[710,117,122]),
([0,1,2,5,6,197,8,10],[710]),
([0,1,2,4,5,6,197,20,10],[710]),
([0,1,2,5,6,197,27,21,10,28],[710]),
([0,1,2,5,6,197,10],[30,710]),
([0,1,2,5,6,197,10,38],[39,710]),
([0,1,2,5,6,197,34,10,40],[710,139]),
([0,1,2,5,6,197,41,42,43],[710]),
([0,1,2,5,6,197,44,43,45],[710]),
([0,1,2,5,6,197,46,43,47],[710]),
([0,1,2,5,6,197,43],[48,710]),
([0,1,2,5,6,197,49,43],[710,50]),
([0,1,2,5,6,197,51,52],[710]),
([0,1,2,5,6,197,56],[57,710]),
([0,1,2,5,6,197,56],[710,58]),
([0,1,2,5,6,197,22,59,56],[710,140]),
([0,1,2,5,6,197,34],[710,60]),
([0,1,2,5,6,197,16,68,69],[710,141]),
([0,1,2,5,177,197,179,71],[710]),
([0,1,2,4,5,197,70,71,72],[710]),
([0,1,2,5,197,71,74],[710]),
([0,1,2,5,197,71],[77,710]),
([0,1,2,5,197,27,71],[710,80]),
([0,1,2,5,197,71],[710,89]),
([0,1,2,5,197,91,92],[710]),
([0,1,2,5,197,16],[99,710]),
([0,1,2,5,197,40],[109,710]),
([0,1,2,3,5,197,115],[710,117]),
([0,1,2,5,197,115,116],[710,117]),
([0,1,2,5,197,115,118],[710,117]),
([0,1,2,5,197,34,16,115,119],[710,117]),
([0,1,2,5,197,115],[710,120,117]),
([0,1,2,5,197,68,115,121],[710,117,122]),
([0,1,2,4,19,29,711,712,617,713,714,715,716,717],[]),
([0,1,2,4,197,19,29,711,712,617,713,714,715,716,717],[]),
([0,1,2,4,16,245,718],[719]),
([0,1,2,177,16,245,718],[719]),
([0,1,2,197,16,245,718],[719]),
([0,1,2,4,6,11,228,55,720,721,722,723],[]),
([0,1,2,6,197,11,228,55,720,721,722,723],[]),
([0,1,2,4,5,9,497,498],[724]),
([0,1,2,5,177,9,497,498],[724]),
([0,1,2,5,197,9,497,498],[724]),
([0,1,2,4,725,726,727,728,729],[730,731]),
([0,1,2,4,725,729],[732,730,731]),
([0,1,2,4,132,725,733,729],[730,731,734]),
([0,1,2,4,5,725,729],[730,731,735]),
([0,1,2,4,5,9,725,452,736],[730,731]),
([0,1,2,4,34,16,725,737],[730,731,738]),
([0,1,2,4,725],[730,731,739]),
([0,1,2,197,725,729],[730,731]),
([0,1,2,5,197,9,725,452,736],[730,731]),
([0,1,2,197,34,16,725,737],[730,731,738]),
([0,1,2,197,725],[730,731,739]),
([0,1,2,4,68,740,416],[741]),
([0,1,2,177,68,740,416],[741]),
([0,1,2,197,68,740,416],[741]),
([0,1,2,4,18,267,510,511,742,743,744,745],[]),
([0,1,2,4,197,18,267,510,511,742,743,744,745],[]),
([0,1,2,4,5,318,746,747,748],[749]),
([0,1,2,4,5,746,748,750],[749]),
([0,1,2,4,5,593,746,748],[749,751]),
([0,1,2,4,5,752,746,748],[749,753])]

def frameChunk27 : Array (List ℕ × List ℕ) := #[
([0,1,2,4,5,177,318,746,747,748],[749]),
([0,1,2,5,177,593,746,748],[749,751]),
([0,1,2,5,177,752,746,748],[749,753]),
([0,1,2,4,5,197,318,746,747,748],[749]),
([0,1,2,5,197,746,748,750],[749]),
([0,1,2,5,197,593,746,748],[749,751]),
([0,1,2,5,197,752,746,748],[749,753]),
([0,1,2,4,754,755,756,757,758],[]),
([0,1,2,197,754,755,756,757,758],[]),
([0,1,2,4,27,16,76,320,517,759,518,760],[]),
([0,1,2,177,27,16,76,320,517,759,518,760],[]),
([0,1,2,197,27,16,76,320,517,759,518,760],[]),
([0,1,2,4,19,21,446,761,762,448,763,764,765],[]),
([0,1,2,197,19,21,446,761,762,448,763,764,765],[]),
([0,1,2,4,5,766,767],[768,769]),
([0,1,2,4,5,766,767],[768,770]),
([0,1,2,5,177,771,772,766,767],[768]),
([0,1,2,5,177,21,452,766,767],[768,773]),
([0,1,2,5,177,766,767],[768,774]),
([0,1,2,5,197,766,767],[768,769]),
([0,1,2,5,197,766,767],[768,770]),
([0,1,2,4,775,776,525,526,777,778],[]),
([0,1,2,4,197,775,776,525,526,777,778],[]),
([0,1,2,4,222,223,105,779],[780]),
([0,1,2,4,5,105,779,249],[780]),
([0,1,2,4,16,105,779],[252,780]),
([0,1,2,4,105,255,779,256],[780,257]),
([0,1,2,5,177,105,779,249],[780]),
([0,1,2,177,16,105,779],[252,780]),
([0,1,2,177,105,255,779,256],[780,257]),
([0,1,2,197,222,223,105,779],[780]),
([0,1,2,5,197,105,779,249],[780]),
([0,1,2,197,16,105,779],[252,780]),
([0,1,2,197,105,255,779,256],[780,257]),
([0,1,2,4,215,146,781,782],[783,784]),
([0,1,2,4,73,9,146,785,781],[786,783,784]),
([0,1,2,4,5,68,186,146,781],[783,784,787]),
([0,1,2,4,27,146,788,781],[783,784,789]),
([0,1,2,4,5,19,146,790],[783,784]),
([0,1,2,4,146],[783,791,784]),
([0,1,2,4,452,115,146],[783,784,792]),
([0,1,2,4,34,146],[783,784,793]),
([0,1,2,197,146,781],[783,784]),
([0,1,2,5,197,19,146,790],[783,784]),
([0,1,2,197,146],[783,791,784]),
([0,1,2,197,452,115,146],[783,784,792]),
([0,1,2,197,34,146],[783,784,793]),
([0,1,2,4,5,9,215,460,339,536,794,795],[]),
([0,1,2,5,177,9,215,460,339,536,794,795],[]),
([0,1,2,5,197,9,215,460,339,536,794,795],[]),
([0,1,2,4,6,7,11,179,413,393,796,797,798],[]),
([0,1,2,6,197,7,11,179,413,393,796,797,798],[]),
([0,1,2,4,16,799,800],[801]),
([0,1,2,177,16,799,800],[801]),
([0,1,2,197,16,799,800],[801]),
([0,1,2,4,802,542,222,223,543,803,804],[]),
([0,1,2,4,197,802,542,222,223,543,803,804],[]),
([0,1,2,4,5,805,806,807],[808]),
([0,1,2,5,177,805,806,807],[808]),
([0,1,2,5,197,805,806,807],[808]),
([0,1,2,4,19,318,319,562,809,463,810,811],[]),
([0,1,2,197,19,318,319,562,809,463,810,811],[]),
([0,1,2,4,5,19,115,181,544,545],[812,546]),
([0,1,2,4,115,544,545],[812,548])]

def frameChunk28 : Array (List ℕ × List ℕ) := #[
([0,1,2,4,177,115,555,544,545],[556,812]),
([0,1,2,5,177,19,115,181,544,545],[812,546]),
([0,1,2,177,115,544,545],[812,548]),
([0,1,2,4,197,115,555,544,545],[556,812]),
([0,1,2,5,197,19,115,181,544,545],[812,546]),
([0,1,2,197,115,544,545],[812,548]),
([0,1,2,4,813,814,815,816,817,818,819,820],[]),
([0,1,2,197,813,814,815,816,817,818,819,820],[]),
([0,1,2,4,5,821,822,823,402,824,825,826],[]),
([0,1,2,5,177,821,822,823,402,824,825,826],[]),
([0,1,2,5,197,821,822,823,402,824,825,826],[]),
([0,1,2,4,18,267,228,55,827,828,560,561,829,830],[]),
([0,1,2,4,197,18,267,228,55,827,828,560,561,829,830],[]),
([0,1,2,4,16,49,831,832,471],[833]),
([0,1,2,177,16,49,831,832,471],[833]),
([0,1,2,197,16,49,831,832,471],[833]),
([0,1,2,4,834,835,836,837],[838]),
([0,1,2,197,834,835,836,837],[838]),
([0,1,2,4,5,9,839,568,840,841,570,842],[]),
([0,1,2,5,177,9,839,568,840,841,570,842],[]),
([0,1,2,5,197,9,839,568,840,841,570,842],[]),
([0,1,2,4,843,844,845,846],[847]),
([0,1,2,197,843,844,845,846],[847]),
([0,1,2,4,105,848,849,850,851,852],[]),
([0,1,2,177,105,848,849,850,851,852],[]),
([0,1,2,197,105,848,849,850,851,852],[]),
([0,1,2,4,6,19,29,11,10,617,472,473,853,854,855,856],[]),
([0,1,2,4,6,197,19,29,11,10,617,472,473,853,854,855,856],[]),
([0,1,2,4,5,857,858],[859,860]),
([0,1,2,4,5,29,858,861],[859,860]),
([0,1,2,4,5,858],[859,860,862]),
([0,1,2,4,5,215,858],[859,860,863]),
([0,1,2,4,5,16,115,858],[859,860,864]),
([0,1,2,5,177,857,858],[859,860]),
([0,1,2,5,177,858],[859,860,862]),
([0,1,2,5,177,215,858],[859,860,863]),
([0,1,2,5,177,16,115,858],[859,860,864]),
([0,1,2,5,197,857,858],[859,860]),
([0,1,2,4,5,197,29,858,861],[859,860]),
([0,1,2,5,197,858],[859,860,862]),
([0,1,2,5,197,215,858],[859,860,863]),
([0,1,2,5,197,16,115,858],[859,860,864]),
([0,1,2,4,382,865,866,867],[868]),
([0,1,2,197,382,865,866,867],[868]),
([0,1,2,4,27,16,86,76,869,870,577],[]),
([0,1,2,177,27,16,86,76,869,870,577],[]),
([0,1,2,197,27,16,86,76,869,870,577],[]),
([0,1,2,4,871,872,873,874],[875]),
([0,1,2,197,871,872,873,874],[875]),
([0,1,2,4,5,452,339,876,877,475,878,879,880],[]),
([0,1,2,5,177,452,339,876,877,475,878,879,880],[]),
([0,1,2,5,197,452,339,876,877,475,878,879,880],[]),
([0,1,2,4,268,537,881,578,579,882,883],[]),
([0,1,2,4,197,268,537,881,578,579,882,883],[]),
([0,1,2,4,68,415,416],[884,885]),
([0,1,2,4,68,416,430],[884,885]),
([0,1,2,4,132,68,416],[884,435,885]),
([0,1,2,4,5,68,332,416],[884,885,443]),
([0,1,2,4,27,54,68,444,416],[884,885,445]),
([0,1,2,177,68,416],[884,885]),
([0,1,2,197,68,416],[884,885]),
([0,1,2,4,886,887,888,889],[890,891]),
([0,1,2,4,206,892,887,889,893],[890,891]),
([0,1,2,4,27,894,887,889],[890,895,891])]

def frameChunk29 : Array (List ℕ × List ℕ) := #[
([0,1,2,4,34,16,896,555,170,309,887,889],[]),
([0,1,2,197,887,889],[890,891]),
([0,1,2,4,5,9,38,897,580,898,581],[]),
([0,1,2,5,177,9,38,897,580,898,581],[]),
([0,1,2,5,197,9,38,897,580,898,581],[]),
([0,1,2,4,19,485,899,486,487,900,488,901,902,903],[]),
([0,1,2,197,19,485,899,486,487,900,488,901,902,903],[]),
([0,1,2,4,16,186,155,904,905],[906]),
([0,1,2,177,16,186,155,904,905],[906]),
([0,1,2,197,16,186,155,904,905],[906]),
([0,1,2,4,18,7,267,179,593,594,393,212,65,907,595,908,909,910],[]),
([0,1,2,4,197,18,7,267,179,593,594,393,212,65,907,595,908,909,910],[]),
([0,1,2,4,5,148,911,912,913],[914]),
([0,1,2,5,177,148,911,912,913],[914]),
([0,1,2,5,197,148,911,912,913],[914]),
([0,1,2,4,6,11,21,446,915,916,448,917,918,919],[]),
([0,1,2,6,197,11,21,446,915,916,448,917,918,919],[]),
([0,1,2,4,34,920,105,599,494,600],[921]),
([0,1,2,177,34,920,105,599,494,600],[921]),
([0,1,2,197,34,920,105,599,494,600],[921]),
([0,1,2,4,228,55,922,923],[924,925]),
([0,1,2,197,228,55,922,923],[924,925]),
([0,1,2,4,5,168,926],[927,928]),
([0,1,2,5,177,168,926],[927,928]),
([0,1,2,5,197,168,926],[927,928]),
([0,1,2,4,929,605,606,607,608,930,931],[]),
([0,1,2,4,197,929,605,606,607,608,930,931],[]),
([0,1,2,4,5,16,555,98],[932]),
([0,1,2,4,34,16,49,555,100,101,102],[]),
([0,1,2,4,27,16,103,555,104],[144,932]),
([0,1,2,4,16,555,105,106,107],[145,932]),
([0,1,2,5,177,16,555,98],[932]),
([0,1,2,177,34,16,49,555,100,101,102],[]),
([0,1,2,177,27,16,103,555,104],[144,932]),
([0,1,2,177,16,555,105,106,107],[145,932]),
([0,1,2,5,197,16,555,98],[932]),
([0,1,2,197,34,16,49,555,100,101,102],[]),
([0,1,2,197,27,16,103,555,104],[144,932]),
([0,1,2,197,16,555,105,106,107],[145,932]),
([0,1,2,4,19,711,933,713,934,935,715,936],[]),
([0,1,2,197,19,711,933,713,934,935,715,936],[]),
([0,1,2,4,5,9,215,937,609,282,460,938,402,939,610],[]),
([0,1,2,5,177,9,215,937,609,282,460,938,402,939,610],[]),
([0,1,2,5,197,9,215,937,609,282,460,938,402,939,610],[]),
([0,1,2,4,336,940,941,942,943,944,945],[]),
([0,1,2,197,336,940,941,942,943,944,945],[]),
([0,1,2,4,946],[947,948]),
([0,1,2,4,5,219,71,946],[947,948]),
([0,1,2,4,5,219,91,92,946],[947,948]),
([0,1,2,4,5,219,16,946],[99,947,948]),
([0,1,2,4,5,219,40,946],[947,109,948]),
([0,1,2,4,5,219,115,946],[947,948,117]),
([0,1,2,4,18,73,946],[947,948]),
([0,1,2,4,949,946],[947,948]),
([0,1,2,3,4,29,946],[947,948]),
([0,1,2,4,315,946],[947,948]),
([0,1,2,4,5,73,126,946],[950,948]),
([0,1,2,4,946],[948,951]),
([0,1,2,4,5,6,219,946],[948,951]),
([0,1,2,4,5,219,71,946],[948,951]),
([0,1,2,4,5,219,91,92,946],[948,951]),
([0,1,2,4,5,219,16,946],[99,948,951]),
([0,1,2,4,5,219,40,946],[109,948,951]),
([0,1,2,4,5,219,115,946],[948,117,951])]

def frameChunk30 : Array (List ℕ × List ℕ) := #[
([0,1,2,4,18,73,946],[948,951]),
([0,1,2,4,178,946],[948,951]),
([0,1,2,4,177,178,292,946],[948,951]),
([0,1,2,4,952,178,953,946],[948,951]),
([0,1,2,4,949,946],[948,951]),
([0,1,2,3,4,29,267,946],[948,951]),
([0,1,2,3,4,267,31,946],[948,951]),
([0,1,2,3,4,5,267,32,946],[948,951]),
([0,1,2,3,4,267,946],[33,948,951]),
([0,1,2,3,4,267,34,16,946],[78,948,951]),
([0,1,2,3,4,267,946],[948,35,951]),
([0,1,2,3,4,267,36,946],[948,951,37]),
([0,1,2,3,4,29,946],[948,951]),
([0,1,2,4,315,946],[948,951]),
([0,1,2,5,177,73,126,946],[950,948]),
([0,1,2,177,946],[948,951]),
([0,1,2,177,197,946],[948,951]),
([0,1,2,177,197,178,179,946],[948,951]),
([0,1,2,177,18,946],[948,951]),
([0,1,2,3,177,954,946],[948,951]),
([0,1,2,197,946],[947,948]),
([0,1,2,5,197,73,126,946],[950,948]),
([0,1,2,197,946],[948,951]),
([0,1,2,4,90,955,956,611,612,613,957],[]),
([0,1,2,4,197,90,955,956,611,612,613,957],[]),
([0,1,2,4,5,958,339,497,959,498,960,961],[]),
([0,1,2,5,177,958,339,497,959,498,960,961],[]),
([0,1,2,5,197,958,339,497,959,498,960,961],[]),
([0,1,2,4,962,963,964,965,966],[967]),
([0,1,2,197,962,963,964,965,966],[967]),
([0,1,2,4,27,16,76,614,615,616,968],[]),
([0,1,2,177,27,16,76,614,615,616,968],[]),
([0,1,2,197,27,16,76,614,615,616,968],[]),
([0,1,2,4,6,11,318,319,969,234,463,970,971],[]),
([0,1,2,6,197,11,318,319,969,234,463,970,971],[]),
([0,1,2,4,5,972,973],[974,975]),
([0,1,2,4,5,19,16,972,973],[976,975]),
([0,1,2,4,5,34,972,973],[975,977]),
([0,1,2,5,177,972,973],[974,975]),
([0,1,2,5,177,19,16,972,973],[976,975]),
([0,1,2,5,177,34,972,973],[975,977]),
([0,1,2,5,197,972,973],[974,975]),
([0,1,2,5,197,19,16,972,973],[976,975]),
([0,1,2,5,197,34,972,973],[975,977]),
([0,1,2,4,18,19,29,267,292,313,617,978,979,618,510,511,619,980,981],[]),
([0,1,2,4,197,18,19,29,267,292,313,617,978,979,618,510,511,619,980,981],[]),
([0,1,2,4,982,222,223,105],[983,984]),
([0,1,2,4,5,982,105,249],[983,984]),
([0,1,2,4,16,982,105],[983,252,984]),
([0,1,2,4,982,105,255,256],[983,984,257]),
([0,1,2,177,982,105],[983,984]),
([0,1,2,197,982,105],[983,984]),
([0,1,2,4,985,986],[987,988,989]),
([0,1,2,4,446,990,991,985,986],[987,989,992]),
([0,1,2,4,5,896,985,986],[987,989,993]),
([0,1,2,197,985,986],[987,989]),
([0,1,2,4,5,9],[994,620,995]),
([0,1,2,5,177,9],[994,620,995]),
([0,1,2,5,197,9],[994,620,995]),
([0,1,2,4,154,996,997,998,999],[1000]),
([0,1,2,197,154,996,997,998,999],[1000]),
([0,1,2,4,16,1001,517,1002,1003,471,518],[]),
([0,1,2,177,16,1001,517,1002,1003,471,518],[]),
([0,1,2,197,16,1001,517,1002,1003,471,518],[])]

def frameChunk31 : Array (List ℕ × List ℕ) := #[
([0,1,2,4,432,241,1004,1005,1006,621,1007,622],[]),
([0,1,2,4,197,432,241,1004,1005,1006,621,1007,622],[]),
([0,1,2,4,5,18,29,273,1008,1009],[1010]),
([0,1,2,4,5,19,273,1008],[1011,1010]),
([0,1,2,4,5,27,9,452,273,1008],[1012,1010]),
([0,1,2,4,5,273,1008],[1010,1013]),
([0,1,2,5,177,19,273,1008],[1011,1010]),
([0,1,2,5,177,27,9,452,273,1008],[1012,1010]),
([0,1,2,5,177,273,1008],[1010,1013]),
([0,1,2,5,197,18,29,273,1008,1009],[1010]),
([0,1,2,5,197,19,273,1008],[1011,1010]),
([0,1,2,5,197,27,9,452,273,1008],[1012,1010]),
([0,1,2,5,197,273,1008],[1010,1013]),
([0,1,2,4,7,179,228,393,55,1014,1015,1016,1017,1018],[]),
([0,1,2,197,7,179,228,393,55,1014,1015,1016,1017,1018],[]),
([0,1,2,4,68,1019,1020,416,625],[1021,1022]),
([0,1,2,177,68,1019,1020,416,625],[1021,1022]),
([0,1,2,197,68,1019,1020,416,625],[1021,1022]),
([0,1,2,4,19,1023,1024,525,526,1025,1026],[]),
([0,1,2,197,19,1023,1024,525,526,1025,1026],[]),
([0,1,2,4,5,6,10],[1027,1028]),
([0,1,2,4,5,6,43],[1027,1028]),
([0,1,2,4,5,6,51,52],[1027,1028]),
([0,1,2,4,5,6,56],[1027,1028]),
([0,1,2,4,5,6,34],[1027,60,1028]),
([0,1,2,4,5,6,16,68,69],[1027,1028,141]),
([0,1,2,4,5,70,71,72],[1027,1028]),
([0,1,2,4,5,71,74],[1027,1028]),
([0,1,2,4,5,71],[1027,77,1028]),
([0,1,2,4,5,27,71],[1027,1028,80]),
([0,1,2,4,5,71],[1027,1028,89]),
([0,1,2,4,5,91,92],[1027,1028]),
([0,1,2,4,5,16],[99,1027,1028]),
([0,1,2,4,5,40],[1027,109,1028]),
([0,1,2,4,5,115],[1027,1028,117]),
([0,1,2,5,177,71],[1027,1028]),
([0,1,2,5,177,91,92],[1027,1028]),
([0,1,2,5,177,16],[99,1027,1028]),
([0,1,2,5,177,40],[1027,109,1028]),
([0,1,2,5,177,115],[1027,1028,117]),
([0,1,2,5,6,197,10],[1027,1028]),
([0,1,2,5,6,197,43],[1027,1028]),
([0,1,2,5,6,197,51,52],[1027,1028]),
([0,1,2,5,6,197,56],[1027,1028]),
([0,1,2,5,6,197,34],[1027,60,1028]),
([0,1,2,5,6,197,16,68,69],[1027,1028,141]),
([0,1,2,5,197,71],[1027,1028]),
([0,1,2,5,197,91,92],[1027,1028]),
([0,1,2,5,197,16],[99,1027,1028]),
([0,1,2,5,197,40],[1027,109,1028]),
([0,1,2,5,197,115],[1027,1028,117]),
([0,1,2,4,6,11,12,472,473,1029,629,630],[]),
([0,1,2,4,6,197,11,12,472,473,1029,629,630],[]),
([0,1,2,4,5,16,1030,98],[1031]),
([0,1,2,4,34,16,49,100,101,1030,102],[]),
([0,1,2,4,27,16,103,104,1030],[144,1031]),
([0,1,2,4,16,105,1030,106,107],[145,1031]),
([0,1,2,5,177,16,1030,98],[1031]),
([0,1,2,177,34,16,49,100,101,1030,102],[]),
([0,1,2,177,27,16,103,104,1030],[144,1031]),
([0,1,2,177,16,105,1030,106,107],[145,1031]),
([0,1,2,5,197,16,1030,98],[1031]),
([0,1,2,197,34,16,49,100,101,1030,102],[]),
([0,1,2,197,27,16,103,104,1030],[144,1031])]

def frameChunk32 : Array (List ℕ × List ℕ) := #[
([0,1,2,197,16,105,1030,106,107],[145,1031]),
([0,1,2,4,727,1032,1033],[1034,1035]),
([0,1,2,197,727,1032,1033],[1034,1035]),
([0,1,2,4,5,9,20,339,631,632,633,536],[]),
([0,1,2,5,177,9,20,339,631,632,633,536],[]),
([0,1,2,5,197,9,20,339,631,632,633,536],[]),
([0,1,2,4],[1036,1037,1038]),
([0,1,2,4,5,219,71],[1036,1037,1038]),
([0,1,2,4,5,219,91,92],[1036,1037,1038]),
([0,1,2,4,5,219,16],[99,1036,1037,1038]),
([0,1,2,4,5,219,40],[1036,1037,109,1038]),
([0,1,2,4,5,219,115],[1036,1037,1038,117]),
([0,1,2,4,18,73],[1036,1037,1038]),
([0,1,2,4,949],[1036,1037,1038]),
([0,1,2,3,4,29],[1036,1037,1038]),
([0,1,2,4,315],[1036,1037,1038]),
([0,1,2,197],[1036,1037,1038]),
([0,1,2,4,105,1039,1040,1041,1042,1043],[1044]),
([0,1,2,177,105,1039,1040,1041,1042,1043],[1044]),
([0,1,2,197,105,1039,1040,1041,1042,1043],[1044]),
([0,1,2,4,18,267,21,634,1045,446,635,636,448,1046,1047,1048,637,1049,1050],[]),
([0,1,2,4,197,18,267,21,634,1045,446,635,636,448,1046,1047,1048,637,1049,1050],[]),
([0,1,2,4,5,452,1051,402,475,1052],[1053]),
([0,1,2,5,177,452,1051,402,475,1052],[1053]),
([0,1,2,5,197,452,1051,402,475,1052],[1053]),
([0,1,2,4,19,542,222,1054,223,1055,543,1056,1057],[]),
([0,1,2,197,19,542,222,1054,223,1055,543,1056,1057],[]),
([0,1,2,4,27,16,76,290,1058],[638,1059]),
([0,1,2,177,27,16,76,290,1058],[638,1059]),
([0,1,2,197,27,16,76,290,1058],[638,1059]),
([0,1,2,4,7,1060,1061],[1062,1063,1064]),
([0,1,2,4,5,19,1065,1060,1061],[1062,1064,1066]),
([0,1,2,4,11,1060,1061],[1062,1064,1067]),
([0,1,2,197,1060,1061],[1062,1064]),
([0,1,2,4,5,1068,1069,1070],[1071]),
([0,1,2,4,5,19,1068,1069],[1072,1071]),
([0,1,2,4,5,215,38,1068,1069],[1073,1071]),
([0,1,2,4,5,27,1068,1069],[1071,1074]),
([0,1,2,5,177,1075,1068,1069],[1071]),
([0,1,2,5,177,11,1068,1069],[1076,1071]),
([0,1,2,5,177,9,452,1077,1068,1069],[1078,1071]),
([0,1,2,5,177,27,1068,1069],[1071,1079]),
([0,1,2,5,197,1068,1069,1070],[1071]),
([0,1,2,5,197,19,1068,1069],[1072,1071]),
([0,1,2,5,197,215,38,1068,1069],[1073,1071]),
([0,1,2,5,197,27,1068,1069],[1071,1074]),
([0,1,2,4,227,1080,639,640,641],[1081,1082]),
([0,1,2,4,197,227,1080,639,640,641],[1081,1082]),
([0,1,2,4,544,1083,1084,1085,545,1086],[1087]),
([0,1,2,177,544,1083,1084,1085,545,1086],[1087]),
([0,1,2,197,544,1083,1084,1085,545,1086],[1087]),
([0,1,2,4,6,11,485,486,487,1088,1089,488,1090,1091,1092,1093],[]),
([0,1,2,6,197,11,485,486,487,1088,1089,488,1090,1091,1092,1093],[]),
([0,1,2,4,5,9,215,181,1094,460,1095,643,1096,1097,1098,644,1099],[]),
([0,1,2,5,177,9,215,181,1094,460,1095,643,1096,1097,1098,644,1099],[]),
([0,1,2,5,197,9,215,181,1094,460,1095,643,1096,1097,1098,644,1099],[]),
([0,1,2,4,1100,1101,1102,1103],[1104,1105]),
([0,1,2,197,1100,1101,1102,1103],[1104,1105]),
([0,1,2,4,16,1106,1107],[1108,1109]),
([0,1,2,177,16,1106,1107],[1108,1109]),
([0,1,2,197,16,1106,1107],[1108,1109]),
([0,1,2,4,19,29,228,412,617,55,1110,1111,560,561,1112,1113,1114,1115,1116],[]),
([0,1,2,4,197,19,29,228,412,617,55,1110,1111,560,561,1112,1113,1114,1115,1116],[]),
([0,1,2,4,5,954,1117,1118],[1119,1120])]

def frameChunk33 : Array (List ℕ × List ℕ) := #[
([0,1,2,4,5,27,1118,1121],[1119,1120]),
([0,1,2,4,5,1118],[1122,1119,1120]),
([0,1,2,4,5,452,76,1118],[1123,1119,1120]),
([0,1,2,4,5,1118],[1119,1120,1124]),
([0,1,2,4,5,34,1118],[1119,1120,1125]),
([0,1,2,5,177,1118,71],[1119,1120]),
([0,1,2,5,177,1118,91,92],[1119,1120]),
([0,1,2,5,177,16,1118],[99,1119,1120]),
([0,1,2,5,177,40,1118],[109,1119,1120]),
([0,1,2,5,177,115,1118],[1119,1120,117]),
([0,1,2,5,197,954,1117,1118],[1119,1120]),
([0,1,2,5,197,27,1118,1121],[1119,1120]),
([0,1,2,5,197,1118],[1122,1119,1120]),
([0,1,2,5,197,452,76,1118],[1123,1119,1120]),
([0,1,2,5,197,1118],[1119,1120,1124]),
([0,1,2,5,197,34,1118],[1119,1120,1125]),
([0,1,2,4,1126,1127],[1128,1129,1130]),
([0,1,2,4,5,34,1126,1127],[1128,1129,1131]),
([0,1,2,197,1126,1127],[1128,1129]),
([0,1,2,4,34,54,121,105,494,1132,645,646],[]),
([0,1,2,177,34,54,121,105,494,1132,645,646],[]),
([0,1,2,197,34,54,121,105,494,1132,645,646],[]),
([0,1,2,4,7,179,1133,393,1134,1135,1136],[]),
([0,1,2,197,7,179,1133,393,1134,1135,1136],[]),
([0,1,2,4,5,399,339,568,1137,1138,570],[]),
([0,1,2,5,177,399,339,568,1137,1138,570],[]),
([0,1,2,5,197,399,339,568,1137,1138,570],[]),
([0,1,2,4,18,267,318,319,1139,647,648,463,1140,1141,1142,649,1143],[]),
([0,1,2,4,197,18,267,318,319,1139,647,648,463,1140,1141,1142,649,1143],[]),
([0,1,2,4,5,16,25,98],[1144]),
([0,1,2,4,34,16,49,25,100,101,102],[]),
([0,1,2,4,27,16,25,103,104],[144,1144]),
([0,1,2,4,16,25,105,106,107],[145,1144]),
([0,1,2,5,177,16,25,98],[1144]),
([0,1,2,177,34,16,49,25,100,101,102],[]),
([0,1,2,177,27,16,25,103,104],[144,1144]),
([0,1,2,177,16,25,105,106,107],[145,1144]),
([0,1,2,5,197,16,25,98],[1144]),
([0,1,2,197,34,16,49,25,100,101,102],[]),
([0,1,2,197,27,16,25,103,104],[144,1144]),
([0,1,2,197,16,25,105,106,107],[145,1144]),
([0,1,2,4,7,1145,1146,1147],[1148,1149,1150]),
([0,1,2,4,5,1146,1147],[1149,1150,1151]),
([0,1,2,4,1152,1146,1147],[1149,1150,1153]),
([0,1,2,197,1146,1147],[1149,1150]),
([0,1,2,4,5,9,651,1154,1155],[1156,1157,653]),
([0,1,2,5,177,9,651,1154,1155],[1156,1157,653]),
([0,1,2,5,197,9,651,1154,1155],[1156,1157,653]),
([0,1,2,4,6,19,711,11,1158,713,715,853,854],[]),
([0,1,2,6,197,19,711,11,1158,713,715,853,854],[]),
([0,1,2,4,68,40,1159,416],[1160,1161]),
([0,1,2,177,68,40,1159,416],[1160,1161]),
([0,1,2,197,68,40,1159,416],[1160,1161]),
([0,1,2,4,1162,656,657,1163,1164,658,659,1165,660,1166,661,1167],[]),
([0,1,2,4,197,1162,656,657,1163,1164,658,659,1165,660,1166,661,1167],[]),
([0,1,2,4,5,6,8,10],[1168]),
([0,1,2,4,5,6,20,10],[1168]),
([0,1,2,4,5,6,27,21,10,28],[1168]),
([0,1,2,4,5,6,10],[30,1168]),
([0,1,2,4,5,6,10,38],[39,1168]),
([0,1,2,4,5,6,34,10,40],[139,1168]),
([0,1,2,4,5,6,41,42,43],[1168]),
([0,1,2,4,5,6,44,43,45],[1168]),
([0,1,2,4,5,6,46,43,47],[1168])]

def frameChunk34 : Array (List ℕ × List ℕ) := #[
([0,1,2,4,5,6,43],[48,1168]),
([0,1,2,4,5,6,49,43],[50,1168]),
([0,1,2,4,5,6,51,52],[1168]),
([0,1,2,4,5,6,56],[57,1168]),
([0,1,2,4,5,6,56],[58,1168]),
([0,1,2,4,5,6,22,59,56],[140,1168]),
([0,1,2,4,5,6,34],[60,1168]),
([0,1,2,4,5,6,16,68,69],[141,1168]),
([0,1,2,4,5,70,71,72],[1168]),
([0,1,2,4,5,71,74],[1168]),
([0,1,2,4,5,71],[77,1168]),
([0,1,2,4,5,27,71],[80,1168]),
([0,1,2,4,5,71],[1168,89]),
([0,1,2,4,5,91,92],[1168]),
([0,1,2,4,5,16,98],[99,1168]),
([0,1,2,4,5,27,16,103,104],[99,144,1168]),
([0,1,2,4,5,16,105,106,107],[99,145,1168]),
([0,1,2,4,5,6,40,108],[109,1168]),
([0,1,2,4,5,73,40,110],[109,1168]),
([0,1,2,4,5,40],[111,109,1168]),
([0,1,2,4,5,27,40],[109,112,1168]),
([0,1,2,4,5,40,113],[109,114,1168]),
([0,1,2,4,5,115,116],[117,1168]),
([0,1,2,4,5,115,118],[117,1168]),
([0,1,2,4,5,34,16,115,119],[117,1168]),
([0,1,2,4,5,115],[120,117,1168]),
([0,1,2,4,5,68,115,121],[117,122,1168]),
([0,1,2,5,177,178,179,71],[1168]),
([0,1,2,5,177,11,179,71,180],[1168]),
([0,1,2,5,177,179,181,71,182],[1168]),
([0,1,2,5,177,179,71],[183,1168]),
([0,1,2,5,177,179,71],[184,1168]),
([0,1,2,5,177,179,16,71],[1168,185]),
([0,1,2,4,5,177,70,71,72],[1168]),
([0,1,2,5,177,71,74],[1168]),
([0,1,2,5,177,71],[77,1168]),
([0,1,2,5,177,27,71],[80,1168]),
([0,1,2,5,177,71],[1168,89]),
([0,1,2,5,177,91,92],[1168]),
([0,1,2,5,177,16],[99,1168]),
([0,1,2,5,177,40],[109,1168]),
([0,1,2,5,177,115,116],[117,1168]),
([0,1,2,5,177,115,118],[117,1168]),
([0,1,2,5,177,34,16,115,119],[117,1168]),
([0,1,2,5,177,115],[120,117,1168]),
([0,1,2,5,177,68,115,121],[117,122,1168]),
([0,1,2,5,6,197,8,10],[1168]),
([0,1,2,4,5,6,197,20,10],[1168]),
([0,1,2,5,6,197,27,21,10,28],[1168]),
([0,1,2,5,6,197,10],[30,1168]),
([0,1,2,5,6,197,10,38],[39,1168]),
([0,1,2,5,6,197,34,10,40],[139,1168]),
([0,1,2,5,6,197,41,42,43],[1168]),
([0,1,2,5,6,197,44,43,45],[1168]),
([0,1,2,5,6,197,46,43,47],[1168]),
([0,1,2,5,6,197,43],[48,1168]),
([0,1,2,5,6,197,49,43],[50,1168]),
([0,1,2,5,6,197,51,52],[1168]),
([0,1,2,5,6,197,56],[57,1168]),
([0,1,2,5,6,197,56],[58,1168]),
([0,1,2,5,6,197,22,59,56],[140,1168]),
([0,1,2,5,6,197,34],[60,1168]),
([0,1,2,5,6,197,16,68,69],[141,1168]),
([0,1,2,5,177,197,179,71],[1168])]

def frameChunk35 : Array (List ℕ × List ℕ) := #[
([0,1,2,4,5,197,70,71,72],[1168]),
([0,1,2,5,197,71,74],[1168]),
([0,1,2,5,197,71],[77,1168]),
([0,1,2,5,197,27,71],[80,1168]),
([0,1,2,5,197,71],[1168,89]),
([0,1,2,5,197,91,92],[1168]),
([0,1,2,5,197,16],[99,1168]),
([0,1,2,5,197,40],[109,1168]),
([0,1,2,3,5,197,115],[117,1168]),
([0,1,2,5,197,115,116],[117,1168]),
([0,1,2,5,197,115,118],[117,1168]),
([0,1,2,5,197,34,16,115,119],[117,1168]),
([0,1,2,5,197,115],[120,117,1168]),
([0,1,2,5,197,68,115,121],[117,122,1168]),
([0,1,2,4,1169,1170],[1171,1172,1173]),
([0,1,2,197,1169,1170],[1171,1172,1173]),
([0,1,2,4,27,16,86,76,1174,662,471,663,577],[]),
([0,1,2,177,27,16,86,76,1174,662,471,663,577],[]),
([0,1,2,197,27,16,86,76,1174,662,471,663,577],[]),
([0,1,2,4,1175,1176,1177,1178],[1179,1180]),
([0,1,2,197,1175,1176,1177,1178],[1179,1180]),
([0,1,2,4,5,497,402,498,1181],[1182]),
([0,1,2,5,177,497,402,498,1181],[1182]),
([0,1,2,5,197,497,402,498,1181],[1182]),
([0,1,2,4,477,664,665,1183,666,667,1184,1185,1186],[]),
([0,1,2,4,197,477,664,665,1183,666,667,1184,1185,1186],[]),
([0,1,2,4,11,105,1187],[1188,1189,1190]),
([0,1,2,4,115,105,1187],[1188,1190,1191]),
([0,1,2,177,105,1187],[1188,1190]),
([0,1,2,197,105,1187],[1188,1190]),
([0,1,2,4,19,268,537,1192,578,579,1193,1194,1195,1196],[]),
([0,1,2,197,19,268,537,1192,578,579,1193,1194,1195,1196],[]),
([0,1,2,4,5,9,379,1197,668,669,1198],[]),
([0,1,2,5,177,9,379,1197,668,669,1198],[]),
([0,1,2,5,197,9,379,1197,668,669,1198],[]),
([0,1,2,4,21,228,446,55,1199,448,1200,1201,1202,1203],[]),
([0,1,2,197,21,228,446,55,1199,448,1200,1201,1202,1203],[]),
([0,1,2,4,16,1204,1205],[1206,1207,1208,1209]),
([0,1,2,177,16,1204,1205],[1206,1207,1208,1209]),
([0,1,2,197,16,1204,1205],[1206,1207,1208,1209]),
([0,1,2,4,6,18,267,11,279,472,473,510,511,675,676],[]),
([0,1,2,4,6,197,18,267,11,279,472,473,510,511,675,676],[]),
([0,1,2,4,5,38,339,580,581],[1210,1211]),
([0,1,2,5,177,38,339,580,581],[1210,1211]),
([0,1,2,5,197,38,339,580,581],[1210,1211]),
([0,1,2,4,1212,1213,1214,1215],[1216,1217]),
([0,1,2,197,1212,1213,1214,1215],[1216,1217]),
([0,1,2,4,5,6,677],[678,1218,679,1219]),
([0,1,2,4,27,34,677],[678,1218,1219,680]),
([0,1,2,4,11,677],[678,1218,1219,682]),
([0,1,2,177,677],[678,1218,1219]),
([0,1,2,197,677],[678,1218,1219]),
([0,1,2,4,1220,1221,1222,1223],[1224,1225,1226]),
([0,1,2,197,1220,1221,1222,1223],[1224,1225,1226]),
([0,1,2,4,5,7,1227],[1228,1229]),
([0,1,2,4,5,132,593,1227],[1230,1229]),
([0,1,2,4,5,16,1227],[1231,1229]),
([0,1,2,4,5,6,1227],[1229,1232]),
([0,1,2,4,5,71,1227],[1229,1232]),
([0,1,2,4,5,91,92,1227],[1229,1232]),
([0,1,2,4,5,16,1227],[99,1229,1232]),
([0,1,2,4,5,40,1227],[109,1229,1232]),
([0,1,2,4,5,115,1227],[117,1229,1232]),
([0,1,2,5,177,7,1227],[1228,1229])]

def frameChunk36 : Array (List ℕ × List ℕ) := #[
([0,1,2,5,177,132,593,1227],[1230,1229]),
([0,1,2,5,177,16,1227],[1231,1229]),
([0,1,2,5,177,71,1227],[1229,1232]),
([0,1,2,5,177,91,92,1227],[1229,1232]),
([0,1,2,5,177,16,1227],[99,1229,1232]),
([0,1,2,5,177,40,1227],[109,1229,1232]),
([0,1,2,5,177,115,1227],[117,1229,1232]),
([0,1,2,5,197,7,1227],[1228,1229]),
([0,1,2,5,197,132,593,1227],[1230,1229]),
([0,1,2,5,197,16,1227],[1231,1229]),
([0,1,2,5,6,197,1227],[1229,1232]),
([0,1,2,5,197,71,1227],[1229,1232]),
([0,1,2,5,197,91,92,1227],[1229,1232]),
([0,1,2,5,197,16,1227],[99,1229,1232]),
([0,1,2,5,197,40,1227],[109,1229,1232]),
([0,1,2,5,197,115,1227],[117,1229,1232]),
([0,1,2,4,19,7,29,179,593,206,594,617,393,1233,212,595,683,1234,684,1235,685,1236],[]),
([0,1,2,4,197,19,7,29,179,593,206,594,617,393,1233,212,595,683,1234,684,1235,685,1236],[]),
([0,1,2,4,16,247,517,1237,1238,1239,518],[]),
([0,1,2,177,16,247,517,1237,1238,1239,518],[]),
([0,1,2,197,16,247,517,1237,1238,1239,518],[]),
([0,1,2,4,1240,1241,1242,1243],[1244,1245]),
([0,1,2,197,1240,1241,1242,1243],[1244,1245]),
([0,1,2,4,5,9,452,215,686,460,687,475,688,1246],[]),
([0,1,2,5,177,9,452,215,686,460,687,475,688,1246],[]),
([0,1,2,5,197,9,452,215,686,460,687,475,688,1246],[]),
([0,1,2,4,5,1247,446,1248,1249],[1250,1251]),
([0,1,2,4,1247,1249],[1252,1250,1251]),
([0,1,2,4,1247,63,1249],[1253,1250,1251]),
([0,1,2,4,1247,160,1249],[1250,1251,1254]),
([0,1,2,197,1247,1249],[1250,1251]),
([0,1,2,4,105,599,600,1255],[1256,1257]),
([0,1,2,177,105,599,600,1255],[1256,1257]),
([0,1,2,197,105,599,600,1255],[1256,1257]),
([0,1,2,4,689,403,1258,1259,1260,690,691,1261,692,1262,1263,693],[]),
([0,1,2,4,197,689,403,1258,1259,1260,690,691,1261,692,1262,1263,693],[]),
([0,1,2,4,5,6,10],[1264,1265]),
([0,1,2,4,5,6,43],[1264,1265]),
([0,1,2,4,5,6,51,52],[1264,1265]),
([0,1,2,4,5,6,56],[1264,1265]),
([0,1,2,4,5,6,34],[1264,60,1265]),
([0,1,2,4,5,6,16,68,69],[1264,141,1265]),
([0,1,2,4,5,70,71,72],[1264,1265]),
([0,1,2,4,5,71,74],[1264,1265]),
([0,1,2,4,5,71],[1264,77,1265]),
([0,1,2,4,5,27,71],[1264,80,1265]),
([0,1,2,4,5,71],[1264,1265,89]),
([0,1,2,4,5,91,92],[1264,1265]),
([0,1,2,4,5,16],[99,1264,1265]),
([0,1,2,4,5,40],[1264,109,1265]),
([0,1,2,4,5,115],[1264,117,1265]),
([0,1,2,5,177,71],[1264,1265]),
([0,1,2,5,177,91,92],[1264,1265]),
([0,1,2,5,177,16],[99,1264,1265]),
([0,1,2,5,177,40],[1264,109,1265]),
([0,1,2,5,177,115],[1264,117,1265]),
([0,1,2,5,6,197,10],[1264,1265]),
([0,1,2,5,6,197,43],[1264,1265]),
([0,1,2,5,6,197,51,52],[1264,1265]),
([0,1,2,5,6,197,56],[1264,1265]),
([0,1,2,5,6,197,34],[1264,60,1265]),
([0,1,2,5,6,197,16,68,69],[1264,141,1265]),
([0,1,2,5,197,71],[1264,1265]),
([0,1,2,5,197,91,92],[1264,1265])]

def frameChunk37 : Array (List ℕ × List ℕ) := #[
([0,1,2,5,197,16],[99,1264,1265]),
([0,1,2,5,197,40],[1264,109,1265]),
([0,1,2,5,197,115],[1264,117,1265]),
([0,1,2,4,6,11,525,526,1266],[1267,1268]),
([0,1,2,6,197,11,525,526,1266],[1267,1268]),
([0,1,2,4,27,16,76,694,695],[696,1269]),
([0,1,2,177,27,16,76,694,695],[696,1269]),
([0,1,2,197,27,16,76,694,695],[696,1269]),
([0,1,2,4,19,1270,605,606,607,608,1271,1272,1273,1274],[]),
([0,1,2,197,19,1270,605,606,607,608,1271,1272,1273,1274],[]),
([0,1,2,4,5,1275,1276,1277,1278,1279],[1280]),
([0,1,2,5,177,1275,1276,1277,1278,1279],[1280]),
([0,1,2,5,197,1275,1276,1277,1278,1279],[1280]),
([0,1,2,4,18,267,485,516,486,487,733,1281,488,1282,1283,1284,1285,697,698],[]),
([0,1,2,4,197,18,267,485,516,486,487,733,1281,488,1282,1283,1284,1285,697,698],[]),
([0,1,2,4,68,1286,416,1287],[1288]),
([0,1,2,177,68,1286,416,1287],[1288]),
([0,1,2,197,68,1286,416,1287],[1288]),
([0,1,2,4,318,228,319,55,1289,463,1290,1291,1292,1293],[]),
([0,1,2,197,318,228,319,55,1289,463,1290,1291,1292,1293],[]),
([0,1,2,4,5,9,609,339,1294,1295,402,1296,536,610],[]),
([0,1,2,5,177,9,609,339,1294,1295,402,1296,536,610],[]),
([0,1,2,5,197,9,609,339,1294,1295,402,1296,536,610],[]),
([0,1,2,4,292,1297,1298,1299],[1300,1301,1302]),
([0,1,2,4,1298,1299],[1301,1303,1302]),
([0,1,2,4,5,11,1304,896,1298,1299],[1301,1302,1305]),
([0,1,2,197,1298,1299],[1301,1302]),
([0,1,2,4,5,16,22,98],[1306]),
([0,1,2,4,34,16,49,22,100,101,102],[]),
([0,1,2,4,27,16,22,103,104],[144,1306]),
([0,1,2,4,16,22,105,106,107],[145,1306]),
([0,1,2,5,177,16,22,98],[1306]),
([0,1,2,177,34,16,49,22,100,101,102],[]),
([0,1,2,177,27,16,22,103,104],[144,1306]),
([0,1,2,177,16,22,105,106,107],[145,1306]),
([0,1,2,5,197,16,22,98],[1306]),
([0,1,2,197,34,16,49,22,100,101,102],[]),
([0,1,2,197,27,16,22,103,104],[144,1306]),
([0,1,2,197,16,22,105,106,107],[145,1306]),
([0,1,2,4,46,1307,1308,1309,1310,1311,700,701,702,1312,703,1313],[]),
([0,1,2,4,197,46,1307,1308,1309,1310,1311,700,701,702,1312,703,1313],[]),
([0,1,2,4,5,1314,1315],[1316,1317]),
([0,1,2,5,177,1314,1315],[1316,1317]),
([0,1,2,5,197,1314,1315],[1316,1317]),
([0,1,2,4,19,90,611,1318,1319,612,1320,1321,613,1322,1323],[]),
([0,1,2,197,19,90,611,1318,1319,612,1320,1321,613,1322,1323],[]),
([0,1,2,4,34,289,704,105,494,705,706,1324],[]),
([0,1,2,177,34,289,704,105,494,705,706,1324],[]),
([0,1,2,197,34,289,704,105,494,705,706,1324],[]),
([0,1,2,4,6,11,542,222,1325,223,543],[]),
([0,1,2,6,197,11,542,222,1325,223,543],[]),
([0,1,2,4,5,1326],[1327,1328,1329]),
([0,1,2,5,177,1326],[1327,1328,1329]),
([0,1,2,5,197,1326],[1327,1328,1329]),
([0,1,2,4,70,1330,707,1331,1332,1333,708],[]),
([0,1,2,4,197,70,1330,707,1331,1332,1333,708],[]),
([0,1,2,4,16,1334,614,1335,615,471,616],[]),
([0,1,2,177,16,1334,614,1335,615,471,616],[]),
([0,1,2,197,16,1334,614,1335,615,471,616],[]),
([0,1,2,4,7,21,179,446,393,448,1336,1337,1338],[]),
([0,1,2,197,7,21,179,446,393,448,1336,1337,1338],[]),
([0,1,2,4,5,9,1339,1340,1341,1342],[1343,710,1344]),
([0,1,2,5,177,9,1339,1340,1341,1342],[1343,710,1344]),
([0,1,2,5,197,9,1339,1340,1341,1342],[1343,710,1344])]

def frameChunk38 : Array (List ℕ × List ℕ) := #[
([0,1,2,4,1345,1346,1347,1348,1349],[1350,1351]),
([0,1,2,197,1345,1346,1347,1348,1349],[1350,1351]),
([0,1,2,4,544,1352,545],[1353]),
([0,1,2,177,544,1352,545],[1353]),
([0,1,2,197,544,1352,545],[1353]),
([0,1,2,4,18,19,29,711,267,292,712,617,713,618,714,715,1354,716,619,717,1355,1356,1357],[]),
([0,1,2,4,197,18,19,29,711,267,292,712,617,713,618,714,715,1354,716,619,717,1355,1356,1357],[]),
([0,1,2,4,5,18,1358,1359],[1360,1361]),
([0,1,2,4,5,63,1358,1359],[1362,1361]),
([0,1,2,4,5,1358,1359],[1363,1361]),
([0,1,2,5,177,63,1358,1359],[1362,1361]),
([0,1,2,5,177,1358,1359],[1363,1361]),
([0,1,2,5,197,18,1358,1359],[1360,1361]),
([0,1,2,5,197,63,1358,1359],[1362,1361]),
([0,1,2,5,197,1358,1359],[1363,1361]),
([0,1,2,4,1364,1365,1366,1367],[1368,1369,1370]),
([0,1,2,197,1364,1365,1366,1367],[1368,1369,1370]),
([0,1,2,4,27,16,76,245,718,1371],[719,1372,1373]),
([0,1,2,177,27,16,76,245,718,1371],[719,1372,1373]),
([0,1,2,197,27,16,76,245,718,1371],[719,1372,1373]),
([0,1,2,4,1374,1375,1376,1377,1378,1379],[1380,1381,1382]),
([0,1,2,197,1374,1375,1376,1377,1378,1379],[1380,1381,1382]),
([0,1,2,4,5,339],[620,1383,1384]),
([0,1,2,5,177,339],[620,1383,1384]),
([0,1,2,5,197,339],[620,1383,1384]),
([0,1,2,4,6,11,228,472,55,720,473,560,561,721,722,723],[]),
([0,1,2,4,6,197,11,228,472,55,720,473,560,561,721,722,723],[]),
([0,1,2,4,105,1385,1386,1387],[1388,1389,1390]),
([0,1,2,177,105,1385,1386,1387],[1388,1389,1390]),
([0,1,2,197,105,1385,1386,1387],[1388,1389,1390]),
([0,1,2,4,1391,1392,1393],[1394,1395,1396]),
([0,1,2,197,1391,1392,1393],[1394,1395,1396]),
([0,1,2,4,5,9,215,1397,460,497,498,1398,1399],[]),
([0,1,2,5,177,9,215,1397,460,497,498,1398,1399],[]),
([0,1,2,5,197,9,215,1397,460,497,498,1398,1399],[]),
([0,1,2,4,19,79,241,1400,621,1401,1402,1403,622,1404,1405],[]),
([0,1,2,197,19,79,241,1400,621,1401,1402,1403,622,1404,1405],[]),
([0,1,2,4,5,16,98],[1406,1407]),
([0,1,2,4,34,16,49,100,101,102],[1406,1407]),
([0,1,2,4,27,16,103,104],[1406,144,1407]),
([0,1,2,4,16,105,106,107],[1406,145,1407]),
([0,1,2,5,177,16,98],[1406,1407]),
([0,1,2,177,34,16,49,100,101,102],[1406,1407]),
([0,1,2,177,27,16,103,104],[1406,144,1407]),
([0,1,2,177,16,105,106,107],[1406,145,1407]),
([0,1,2,5,197,16,98],[1406,1407]),
([0,1,2,197,34,16,49,100,101,102],[1406,1407]),
([0,1,2,197,27,16,103,104],[1406,144,1407]),
([0,1,2,197,16,105,106,107],[1406,145,1407]),
([0,1,2,4,725,1408],[1409,730,731,1410,1411]),
([0,1,2,4,197,725,1408],[1409,730,731,1410,1411]),
([0,1,2,4,5,568,402,1412,1413,570,1414],[]),
([0,1,2,5,177,568,402,1412,1413,570,1414],[]),
([0,1,2,5,197,568,402,1412,1413,570,1414],[]),
([0,1,2,4,1415],[1416,1417,1418]),
([0,1,2,4,5,215,86,1419,1415],[1417,1418,1420]),
([0,1,2,197,1415],[1416,1417,1418]),
([0,1,2,5,197,215,86,1419,1415],[1417,1418,1420]),
([0,1,2,4,68,1421,740,1422,416,1423,1424,625],[]),
([0,1,2,177,68,1421,740,1422,416,1423,1424,625],[]),
([0,1,2,197,68,1421,740,1422,416,1423,1424,625],[]),
([0,1,2,4,1425,1426,1427],[1428,1429]),
([0,1,2,197,1425,1426,1427],[1428,1429]),
([0,1,2,4,5,452,1430,1431,1432,475],[1433,1434])]

def frameChunk39 : Array (List ℕ × List ℕ) := #[
([0,1,2,5,177,452,1430,1431,1432,475],[1433,1434]),
([0,1,2,5,197,452,1430,1431,1432,475],[1433,1434]),
([0,1,2,4,18,267,1435,1436,510,511,742,743,744,745,1437,1438],[]),
([0,1,2,4,197,18,267,1435,1436,510,511,742,743,744,745,1437,1438],[]),
([0,1,2,4,5,16,98],[1439,1440]),
([0,1,2,4,34,16,49,100,101,102],[1439,1440]),
([0,1,2,4,27,16,103,104],[144,1439,1440]),
([0,1,2,4,16,105,106,107],[1439,145,1440]),
([0,1,2,5,177,16,98],[1439,1440]),
([0,1,2,177,34,16,49,100,101,102],[1439,1440]),
([0,1,2,177,27,16,103,104],[144,1439,1440]),
([0,1,2,177,16,105,106,107],[1439,145,1440]),
([0,1,2,5,197,16,98],[1439,1440]),
([0,1,2,197,34,16,49,100,101,102],[1439,1440]),
([0,1,2,197,27,16,103,104],[144,1439,1440]),
([0,1,2,197,16,105,106,107],[1439,145,1440]),
([0,1,2,4,6,19,11,12,853,854,1441,629,630,1442,1443],[]),
([0,1,2,6,197,19,11,12,853,854,1441,629,630,1442,1443],[]),
([0,1,2,4,5,9,746,1444,748],[749,1445]),
([0,1,2,5,177,9,746,1444,748],[749,1445]),
([0,1,2,5,197,9,746,1444,748],[749,1445])]

def frames := #[frameChunk0,frameChunk1,frameChunk2,frameChunk3,frameChunk4,frameChunk5,frameChunk6,frameChunk7,frameChunk8,frameChunk9,frameChunk10,frameChunk11,frameChunk12,frameChunk13,frameChunk14,frameChunk15,frameChunk16,frameChunk17,frameChunk18,frameChunk19,frameChunk20,frameChunk21,frameChunk22,frameChunk23,frameChunk24,frameChunk25,frameChunk26,frameChunk27,frameChunk28,frameChunk29,frameChunk30,frameChunk31,frameChunk32,frameChunk33,frameChunk34,frameChunk35,frameChunk36,frameChunk37,frameChunk38,frameChunk39]

def frame (i : ℕ) : Frame :=
  let chunk := frames[i/64]?.getD #[]
  let f := chunk[i%64]?.getD ([],[])
  ⟨f.1.map value,f.2.map value⟩

structure Batch where
  names : List ℕ
  rows : List (ℕ × ℕ × Tree)
  prime : ∀ q ∈ names,q.Prime
  checked : rows.all (fun r => treeCheck names r.1 r.2.1 7 ⟨[],[]⟩ r.2.2)=true

def Batch.pairs (b : Batch) := b.rows.map (fun r => (r.1,r.2.1))
theorem Batch.excludes (b : Batch) {a h : ℕ} (data : Profile a h) (head : h=13 ∨ h=19 ∨ h=31)
    (positive : 0<a) (hit : (a,h)∈b.pairs) : False := by
  obtain ⟨⟨k,l,e⟩,m,eq⟩ := List.mem_map.mp hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact mixed_excludes b.prime data head positive e (List.all_eq_true.mp b.checked _ m)


def primeAt (xs : Array Nat) (i : Nat) := xs[i]?.getD 2

theorem primeAt_prime {xs : Array Nat} (prime : ∀ q∈xs,q.Prime) (i : Nat) :
    (primeAt xs i).Prime := by
  by_cases hit : i < xs.size
  · simp only [primeAt, getElem?_pos xs i hit, Option.getD_some]
    exact prime _ (Array.getElem_mem hit)
  · simp [primeAt, getElem?_neg xs i hit, Nat.prime_two]

theorem prime_selection {xs : List Nat} (prime : ∀ q∈xs,q.Prime) (indices : List Nat) :
    ∀ q∈indices.map (primeAt xs.toArray), q.Prime := by
  intro q mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact primeAt_prime (fun p hp => prime p (List.mem_toArray.mp hp)) i


def certified (indices : List ℕ) : List ℕ := indices.map (primeAt Lucas.primes41.toArray)
theorem selected (indices : List ℕ) : ∀ q∈certified indices,q.Prime :=
  prime_selection Lucas.primes41_prime indices

def ids0 : List ℕ := [997,998,999,1000,1001,1002,1005,1011,1042,1048,1077,1025,1040,579,1050,1585,1007,1008,1074,1028,1224,947,1363,1020,648,1013,1462,559,1039,1578,1178,1195,1031,1174,746,1159,460,1099,6,1215,1667,728,1082,1251,11,1468,600,49,1324,1465,1111,1475,1057,958,803,1016,54,1116,1148,1046,788,93,1469,1101,1035,1617,785,463,1407,1611,440,1544,1579,820,1431,1658,916,892,733,1285,336,1542,1130,1601,210,24,1289,1370,225,1439,835,759,353,1019,1615,66,1677,1164,1222,1239,390,1097,1420,1660,626,1638,692,649,1338,643,1151,1522,1559,429,1493]
def names0 : List ℕ := certified ids0
def trees0 : List (ℕ × ℕ × Tree) := [
(12,13,.levels (value 9) [(0,.closed (.levels (value 5) [(1,.levels (value 6) [(1,.levels (value 10) [(0,.levels (value 8) [(0,.count (frame 0)),(1,.count (frame 1)),(2,.count (frame 2)),(3,.count (frame 3)),(4,.count (frame 4)),(5,.count (frame 5))]),(1,.levels (value 20) [(1,.count (frame 6)),(2,.count (frame 7)),(3,.count (frame 8)),(4,.count (frame 9)),(5,.count (frame 10))]),(2,.count (frame 11)),(3,.levels (value 3) [(1,.count (frame 12)),(2,.count (frame 13)),(3,.count (frame 14)),(4,.count (frame 15)),(5,.count (frame 16)),(6,.count (frame 17)),(7,.count (frame 18))]),(4,.count (frame 19)),(5,.count (frame 20))]),(2,.levels (value 43) [(0,.count (frame 21)),(1,.count (frame 22)),(2,.count (frame 23)),(3,.levels (value 3) [(1,.count (frame 24)),(2,.count (frame 25)),(3,.count (frame 26)),(4,.count (frame 27)),(5,.count (frame 28)),(6,.count (frame 29)),(7,.count (frame 30))]),(4,.count (frame 31))]),(3,.levels (value 52) [(2,.count (frame 32)),(3,.count (frame 33)),(4,.count (frame 34))]),(4,.levels (value 56) [(0,.levels (value 3) [(1,.count (frame 35)),(2,.count (frame 36)),(3,.count (frame 37)),(4,.count (frame 38)),(5,.count (frame 39)),(6,.count (frame 40)),(7,.count (frame 41))]),(1,.levels (value 3) [(1,.count (frame 42)),(2,.count (frame 43)),(3,.count (frame 44)),(4,.count (frame 45)),(5,.count (frame 39)),(6,.count (frame 46)),(7,.count (frame 47))]),(2,.count (frame 48))]),(5,.levels (value 34) [(0,.count (frame 49)),(2,.count (frame 50)),(3,.count (frame 51)),(4,.count (frame 52)),(5,.count (frame 53)),(6,.count (frame 54))]),(6,.count (frame 55))]),(2,.levels (value 71) [(1,.abundance (frame 56) none),(2,.levels (value 74) [(1,.count (frame 57)),(2,.abundance (frame 58) none),(3,.count (frame 59))]),(3,.levels (value 3) [(1,.abundance (frame 60) none),(2,.abundance (frame 61) none),(3,.abundance (frame 62) none),(4,.abundance (frame 63) none),(5,.count (frame 64)),(6,.abundance (frame 65) none),(7,.count (frame 66))]),(4,.levels (value 27) [(1,.count (frame 67)),(2,.count (frame 68)),(3,.count (frame 69)),(4,.count (frame 70)),(5,.count (frame 71)),(6,.count (frame 72))]),(5,.levels (value 3) [(1,.abundance (frame 73) none),(2,.abundance (frame 74) none),(3,.abundance (frame 75) none),(4,.abundance (frame 76) none),(5,.count (frame 77)),(6,.abundance (frame 78) none),(7,.count (frame 79))])]),(3,.levels (value 92) [(0,.count (frame 80)),(1,.count (frame 81)),(2,.count (frame 82)),(3,.count (frame 83)),(4,.count (frame 84))]),(4,.levels (value 16) [(2,.abundance (frame 85) none),(3,.count (frame 86)),(4,.count (frame 87)),(5,.count (frame 88))]),(5,.levels (value 40) [(1,.count (frame 89)),(2,.count (frame 90)),(3,.abundance (frame 91) none),(4,.count (frame 92)),(5,.count (frame 93))]),(6,.levels (value 115) [(1,.abundance (frame 94) none),(2,.abundance (frame 95) none),(3,.count (frame 96)),(4,.abundance (frame 97) none),(5,.count (frame 98))])])),(1,.closed (.levels (value 16) [(2,.levels (value 98) [(1,.count (frame 99)),(2,.count (frame 100)),(3,.count (frame 101)),(4,.abundance (frame 102) none)]),(3,.count (frame 103)),(4,.count (frame 104)),(5,.count (frame 105))])),(2,.closed (.levels (value 130) [(0,.levels (value 5) [(1,.count (frame 106)),(2,.count (frame 107)),(3,.count (frame 108)),(4,.count (frame 109)),(5,.count (frame 110)),(6,.count (frame 111))]),(1,.count (frame 112)),(2,.count (frame 113)),(3,.levels (value 5) [(1,.count (frame 114)),(2,.count (frame 115)),(3,.count (frame 116)),(4,.count (frame 117)),(5,.count (frame 118)),(6,.count (frame 119))]),(4,.count (frame 120))])),(3,.levels (value 5) [(1,.closed (.levels (value 6) [(1,.levels (value 10) [(0,.abundance (frame 121) none),(1,.abundance (frame 122) none),(2,.count (frame 123)),(3,.abundance (frame 124) none),(4,.count (frame 125)),(5,.count (frame 126))]),(2,.levels (value 43) [(0,.count (frame 127)),(1,.count (frame 128)),(2,.count (frame 129)),(3,.abundance (frame 130) none),(4,.count (frame 131))]),(3,.abundance (frame 132) none),(4,.levels (value 56) [(0,.abundance (frame 133) none),(1,.abundance (frame 134) none),(2,.count (frame 135))]),(5,.abundance (frame 136) none),(6,.count (frame 137))])),(2,.levels (value 71) [(1,.closed (.abundance (frame 138) none)),(2,.closed (.levels (value 74) [(1,.count (frame 139)),(2,.abundance (frame 140) none),(3,.count (frame 141))])),(3,.small (frame 142) (some 0) 67 []),(4,.closed (.abundance (frame 143) none)),(5,.small (frame 144) (some 0) 67 [])]),(3,.closed (.levels (value 92) [(0,.count (frame 145)),(1,.count (frame 146)),(2,.count (frame 147)),(3,.count (frame 148)),(4,.count (frame 149))])),(4,.closed (.levels (value 16) [(2,.abundance (frame 150) none),(3,.count (frame 151)),(4,.count (frame 152)),(5,.count (frame 153))])),(5,.closed (.levels (value 40) [(1,.count (frame 154)),(2,.count (frame 155)),(3,.abundance (frame 156) none),(4,.count (frame 157)),(5,.count (frame 158))])),(6,.closed (.levels (value 115) [(1,.abundance (frame 159) none),(2,.abundance (frame 160) none),(3,.count (frame 161)),(4,.abundance (frame 162) none),(5,.count (frame 163))]))]),(4,.closed (.levels (value 148) [(1,.count (frame 164)),(2,.count (frame 165)),(3,.abundance (frame 166) none),(4,.count (frame 167)),(5,.abundance (frame 168) none)])),(5,.closed (.levels (value 155) [(0,.levels (value 154) [(2,.count (frame 169)),(3,.abundance (frame 170) none),(4,.count (frame 171)),(5,.count (frame 172))]),(1,.levels (value 164) [(0,.abundance (frame 173) none),(1,.count (frame 174)),(2,.abundance (frame 175) none),(3,.count (frame 176)),(4,.count (frame 177))]),(2,.count (frame 178)),(3,.abundance (frame 179) none),(4,.levels (value 5) [(1,.abundance (frame 180) none),(2,.abundance (frame 181) none),(3,.count (frame 182)),(4,.count (frame 183)),(5,.count (frame 184)),(6,.count (frame 185))]),(5,.count (frame 186))]))])]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch0 : Batch := ⟨names0,trees0,selected ids0,by decide +kernel⟩

def ids1 : List ℕ := [997,998,999,1000,1001,1002,1005,1048,1025,1050,1008,1074,1020,1013,1462,559,1039,1578,1195,1215,1082,1324,1111,1057,958,803,1016,54,1116,1101,1035,1617,785,1407,1611,440,1544,1579,820,1431,1658,916,892,733,1285,336,1542,1130,1601,210,24,1289,1439,759,1019,1239,1420,649,1559,429,1493,1003,1017,1032,599,1186,85,1146,1333,753,1254]
def names1 : List ℕ := certified ids1
def trees1 : List (ℕ × ℕ × Tree) := [
(12,19,.closed (.levels (value 5) [(2,.levels (value 9) [(0,.levels (value 71) [(0,.levels (value 179) [(0,.abundance (frame 187) none),(2,.count (frame 188)),(3,.count (frame 189)),(4,.abundance (frame 190) none),(5,.abundance (frame 191) none),(6,.count (frame 192))]),(1,.count (frame 193)),(2,.levels (value 74) [(2,.abundance (frame 194) none),(3,.count (frame 195))]),(3,.levels (value 3) [(1,.abundance (frame 196) none),(2,.abundance (frame 197) none),(3,.abundance (frame 198) none),(4,.abundance (frame 199) none),(5,.count (frame 200)),(6,.abundance (frame 201) none),(7,.count (frame 202))]),(4,.abundance (frame 203) none),(5,.levels (value 3) [(1,.abundance (frame 204) none),(2,.abundance (frame 205) none),(3,.abundance (frame 206) none),(4,.abundance (frame 207) none),(5,.count (frame 208)),(6,.abundance (frame 209) none),(7,.count (frame 210))])]),(1,.abundance (frame 211) none),(2,.abundance (frame 212) none),(3,.levels (value 71) [(0,.levels (value 179) [(0,.abundance (frame 213) none),(2,.count (frame 214)),(3,.count (frame 215)),(4,.abundance (frame 216) none),(5,.abundance (frame 217) none),(6,.count (frame 218))]),(1,.count (frame 219)),(2,.abundance (frame 220) none),(3,.abundance (frame 221) none),(4,.abundance (frame 222) none),(5,.abundance (frame 223) none)]),(4,.abundance (frame 224) none),(5,.levels (value 155) [(1,.count (frame 225)),(2,.count (frame 226)),(3,.count (frame 227)),(4,.abundance (frame 228) none),(5,.count (frame 229))])]),(3,.levels (value 92) [(0,.count (frame 230)),(2,.abundance (frame 231) none),(3,.count (frame 232)),(4,.abundance (frame 233) none)]),(4,.levels (value 16) [(2,.levels (value 98) [(2,.count (frame 234)),(3,.count (frame 235)),(4,.abundance (frame 236) none)]),(3,.count (frame 237)),(4,.count (frame 238)),(5,.count (frame 239))]),(5,.levels (value 40) [(1,.count (frame 240)),(2,.abundance (frame 241) none),(3,.levels (value 9) [(0,.abundance (frame 242) none),(1,.count (frame 243)),(2,.count (frame 244)),(3,.abundance (frame 245) none),(4,.count (frame 246)),(5,.count (frame 247))]),(4,.abundance (frame 248) none),(5,.abundance (frame 249) none)]),(6,.levels (value 115) [(1,.levels (value 116) [(2,.count (frame 250)),(3,.abundance (frame 251) none),(4,.count (frame 252)),(5,.count (frame 253))]),(2,.levels (value 118) [(0,.count (frame 254)),(1,.count (frame 255)),(2,.abundance (frame 256) none),(3,.abundance (frame 257) none)]),(3,.count (frame 258)),(4,.levels (value 9) [(0,.abundance (frame 259) none),(1,.count (frame 260)),(2,.count (frame 261)),(3,.abundance (frame 262) none),(4,.count (frame 263)),(5,.count (frame 264))]),(5,.count (frame 265))])]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch1 : Batch := ⟨names1,trees1,selected ids1,by decide +kernel⟩

def ids2 : List ℕ := [997,998,999,1000,1001,1002,1005,1011,1042,1048,1077,1025,1040,1050,1008,1074,1028,1224,1020,648,1013,1462,559,1039,1578,1178,1195,1031,1174,746,1159,460,1099,6,1215,1667,728,1082,11,1468,1324,1111,1475,1057,958,803,1016,54,1116,1101,1035,1617,785,463,1407,1611,440,1544,1579,820,1431,1658,916,892,733,1285,336,1542,1130,1601,210,24,1289,1370,225,1439,835,759,353,1019,1615,66,1677,1164,1222,1239,390,1097,1420,1660,626,1638,649,1559,429,1493,1003,1017,1032,599,1186,85,1006]
def names2 : List ℕ := certified ids2
def trees2 : List (ℕ × ℕ × Tree) := [
(12,31,.closed (.levels (value 9) [(0,.levels (value 5) [(1,.levels (value 6) [(1,.levels (value 10) [(0,.abundance (frame 266) none),(1,.count (frame 267)),(2,.count (frame 268)),(3,.abundance (frame 269) none),(4,.count (frame 270)),(5,.count (frame 271))]),(2,.levels (value 43) [(0,.count (frame 272)),(1,.count (frame 273)),(2,.count (frame 274)),(3,.abundance (frame 275) none),(4,.count (frame 276))]),(3,.abundance (frame 277) none),(4,.levels (value 56) [(0,.abundance (frame 278) none),(1,.abundance (frame 279) none),(2,.count (frame 280))]),(5,.abundance (frame 281) none),(6,.count (frame 282))]),(2,.levels (value 71) [(0,.levels (value 179) [(0,.count (frame 283)),(2,.count (frame 284)),(3,.count (frame 285)),(4,.count (frame 286)),(5,.count (frame 287)),(6,.count (frame 288))]),(1,.count (frame 289)),(2,.levels (value 74) [(1,.count (frame 290)),(2,.abundance (frame 291) none),(3,.count (frame 292))]),(3,.levels (value 3) [(1,.abundance (frame 293) none),(2,.abundance (frame 294) none),(3,.abundance (frame 295) none),(4,.abundance (frame 296) none),(5,.count (frame 297)),(6,.abundance (frame 298) none),(7,.count (frame 299))]),(4,.abundance (frame 300) none),(5,.levels (value 3) [(1,.abundance (frame 301) none),(2,.abundance (frame 302) none),(3,.abundance (frame 303) none),(4,.abundance (frame 304) none),(5,.count (frame 305)),(6,.abundance (frame 306) none),(7,.count (frame 307))])]),(3,.levels (value 92) [(0,.count (frame 308)),(1,.count (frame 309)),(2,.count (frame 310)),(3,.count (frame 311)),(4,.count (frame 312))]),(4,.levels (value 16) [(2,.abundance (frame 313) none),(3,.count (frame 314)),(4,.count (frame 315)),(5,.count (frame 316))]),(5,.levels (value 40) [(1,.count (frame 317)),(2,.count (frame 318)),(3,.abundance (frame 319) none),(4,.count (frame 320)),(5,.count (frame 321))]),(6,.levels (value 115) [(0,.levels (value 3) [(1,.abundance (frame 322) none),(2,.abundance (frame 323) none),(3,.abundance (frame 324) none),(4,.abundance (frame 325) none),(5,.count (frame 326)),(6,.abundance (frame 327) none),(7,.count (frame 328))]),(1,.abundance (frame 329) none),(2,.abundance (frame 330) none),(3,.count (frame 331)),(4,.abundance (frame 332) none),(5,.count (frame 333))])]),(1,.levels (value 16) [(2,.levels (value 98) [(1,.count (frame 334)),(2,.count (frame 335)),(3,.count (frame 336)),(4,.abundance (frame 337) none)]),(3,.count (frame 338)),(4,.count (frame 339)),(5,.count (frame 340))]),(2,.levels (value 130) [(0,.abundance (frame 341) none),(1,.count (frame 342)),(2,.count (frame 343)),(3,.abundance (frame 344) none),(4,.count (frame 345))]),(3,.levels (value 5) [(1,.levels (value 6) [(1,.levels (value 10) [(0,.abundance (frame 346) none),(1,.count (frame 347)),(2,.count (frame 348)),(3,.abundance (frame 349) none),(4,.count (frame 350)),(5,.count (frame 351))]),(2,.levels (value 43) [(0,.count (frame 352)),(1,.count (frame 353)),(2,.count (frame 354)),(3,.abundance (frame 355) none),(4,.count (frame 356))]),(3,.abundance (frame 357) none),(4,.levels (value 56) [(0,.abundance (frame 358) none),(1,.abundance (frame 359) none),(2,.count (frame 360))]),(5,.abundance (frame 361) none),(6,.count (frame 362))]),(2,.levels (value 71) [(0,.levels (value 179) [(0,.count (frame 363)),(2,.count (frame 364)),(3,.count (frame 365)),(4,.count (frame 366)),(5,.count (frame 367)),(6,.count (frame 368))]),(1,.count (frame 369)),(2,.abundance (frame 370) none),(3,.abundance (frame 371) none),(4,.abundance (frame 372) none),(5,.abundance (frame 373) none)]),(3,.abundance (frame 374) none),(4,.abundance (frame 375) none),(5,.abundance (frame 376) none),(6,.levels (value 115) [(0,.abundance (frame 377) none),(1,.abundance (frame 378) none),(2,.abundance (frame 379) none),(3,.count (frame 380)),(4,.abundance (frame 381) none),(5,.count (frame 382))])]),(4,.levels (value 148) [(1,.count (frame 383)),(2,.count (frame 384)),(3,.abundance (frame 385) none),(4,.count (frame 386)),(5,.abundance (frame 387) none)]),(5,.levels (value 155) [(0,.levels (value 154) [(2,.count (frame 388)),(3,.abundance (frame 389) none),(4,.count (frame 390)),(5,.count (frame 391))]),(1,.abundance (frame 392) none),(2,.count (frame 393)),(3,.abundance (frame 394) none),(4,.levels (value 5) [(1,.abundance (frame 395) none),(2,.abundance (frame 396) none),(3,.count (frame 397)),(4,.count (frame 398)),(5,.count (frame 399)),(6,.count (frame 400))]),(5,.count (frame 401))])]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch2 : Batch := ⟨names2,trees2,selected ids2,by decide +kernel⟩

def ids3 : List ℕ := [997,998,999,1001,1002,1005,1011,1042,1048,1077,1025,1040,579,1050,1585,1008,1074,1028,1224,1020,648,1013,1039,1178,1195,1031,1174,746,1159,460,1099,6,1215,1667,728,11,1468,600,49,1324,1465,1111,1475,958,1617,785,440,1544,1579,820,1431,1658,916,892,733,1130,1601,210,24,1289,1019,1333,753,1254,1382,1495,424,1036,461,260,1286,1093,1295,1379,1314,218,1079,1014]
def names3 : List ℕ := certified ids3
def trees3 : List (ℕ × ℕ × Tree) := [
(14,13,.levels (value 11) [(2,.closed (.levels (value 200) [(0,.levels (value 6) [(1,.count (frame 402)),(2,.count (frame 403)),(3,.count (frame 404)),(4,.count (frame 405)),(5,.count (frame 406)),(6,.count (frame 407))]),(1,.levels (value 203) [(0,.count (frame 408)),(2,.count (frame 409)),(3,.count (frame 410))]),(2,.count (frame 411)),(3,.levels (value 5) [(2,.count (frame 412)),(3,.count (frame 413)),(4,.count (frame 414)),(5,.count (frame 415)),(6,.count (frame 416))]),(4,.count (frame 417))])),(3,.closed (.levels (value 213) [(2,.count (frame 418)),(3,.count (frame 419))])),(4,.levels (value 6) [(1,.levels (value 10) [(0,.closed (.levels (value 8) [(0,.count (frame 420)),(1,.count (frame 421)),(2,.count (frame 422)),(3,.count (frame 423)),(4,.count (frame 424)),(5,.count (frame 425))])),(1,.closed (.count (frame 426))),(2,.closed (.count (frame 427))),(3,.small (frame 428) (some 2) 71 [(67,.closed (.count (frame 429)))]),(4,.closed (.count (frame 430))),(5,.closed (.count (frame 431)))]),(2,.closed (.levels (value 43) [(0,.abundance (frame 432) none),(1,.count (frame 433)),(2,.count (frame 434)),(3,.count (frame 435)),(4,.count (frame 436))])),(3,.closed (.count (frame 437))),(4,.levels (value 56) [(0,.small (frame 438) none 66 []),(1,.small (frame 439) (some 2) 66 []),(2,.closed (.count (frame 440)))]),(5,.closed (.levels (value 34) [(0,.count (frame 441)),(2,.count (frame 442)),(3,.count (frame 443)),(4,.count (frame 444)),(5,.count (frame 445)),(6,.count (frame 446))])),(6,.closed (.count (frame 447)))]),(5,.closed (.levels (value 115) [(1,.count (frame 448)),(2,.levels (value 118) [(0,.count (frame 449)),(1,.count (frame 450)),(2,.count (frame 451)),(3,.count (frame 452))]),(3,.count (frame 453)),(4,.levels (value 6) [(1,.count (frame 454)),(2,.count (frame 455)),(3,.count (frame 456)),(4,.count (frame 457)),(5,.count (frame 458)),(6,.count (frame 459))]),(5,.count (frame 460))])),(6,.closed (.levels (value 16) [(2,.count (frame 461)),(3,.count (frame 462)),(4,.count (frame 463)),(5,.count (frame 464))]))])]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch3 : Batch := ⟨names3,trees3,selected ids3,by decide +kernel⟩

def ids4 : List ℕ := [997,998,999,1001,1002,1005,1011,1042,1048,1077,1025,1040,579,1050,1585,1074,1028,1224,1020,648,1013,1039,1178,1195,1031,1174,746,1159,460,1099,6,1215,1667,728,11,1468,600,49,1324,1465,1111,1475,958,1617,785,440,1544,1579,820,1431,1658,916,892,733,1130,1601,210,24,1289,1019,1333,753,1254,1006,1382,1495,424,260,1093,1295,1379,1314,218,1079]
def names4 : List ℕ := certified ids4
def trees4 : List (ℕ × ℕ × Tree) := [
(14,31,.levels (value 11) [(2,.closed (.levels (value 200) [(0,.levels (value 6) [(1,.abundance (frame 465) none),(2,.abundance (frame 466) none),(3,.count (frame 467)),(4,.abundance (frame 468) none),(5,.count (frame 469)),(6,.count (frame 470))]),(1,.abundance (frame 471) none),(2,.count (frame 472)),(3,.levels (value 5) [(2,.abundance (frame 473) none),(3,.count (frame 474)),(4,.count (frame 475)),(5,.count (frame 476)),(6,.count (frame 477))]),(4,.abundance (frame 478) none)])),(3,.closed (.levels (value 213) [(2,.count (frame 479)),(3,.count (frame 480))])),(4,.levels (value 6) [(1,.levels (value 10) [(0,.closed (.levels (value 8) [(0,.abundance (frame 481) none),(1,.abundance (frame 482) none),(2,.count (frame 483)),(3,.count (frame 484)),(4,.abundance (frame 485) none),(5,.count (frame 486))])),(1,.closed (.count (frame 487))),(2,.closed (.count (frame 488))),(3,.small (frame 489) none 18 []),(4,.closed (.abundance (frame 490) none)),(5,.closed (.count (frame 491)))]),(2,.closed (.levels (value 43) [(0,.abundance (frame 492) none),(1,.abundance (frame 493) none),(2,.abundance (frame 494) none),(3,.abundance (frame 495) none),(4,.abundance (frame 496) none)])),(3,.closed (.abundance (frame 497) none)),(4,.closed (.levels (value 56) [(0,.abundance (frame 498) none),(1,.abundance (frame 499) none),(2,.count (frame 500))])),(5,.closed (.levels (value 34) [(0,.abundance (frame 501) none),(2,.count (frame 502)),(3,.count (frame 503)),(4,.count (frame 504)),(5,.count (frame 505)),(6,.abundance (frame 506) none)])),(6,.closed (.count (frame 507)))]),(5,.closed (.levels (value 115) [(1,.abundance (frame 508) none),(2,.levels (value 118) [(0,.count (frame 509)),(1,.count (frame 510)),(2,.abundance (frame 511) none),(3,.abundance (frame 512) none)]),(3,.count (frame 513)),(4,.levels (value 6) [(1,.abundance (frame 514) none),(2,.abundance (frame 515) none),(3,.count (frame 516)),(4,.abundance (frame 517) none),(5,.count (frame 518)),(6,.count (frame 519))]),(5,.count (frame 520))])),(6,.closed (.levels (value 16) [(2,.abundance (frame 521) none),(3,.count (frame 522)),(4,.count (frame 523)),(5,.count (frame 524))]))])]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch4 : Batch := ⟨names4,trees4,selected ids4,by decide +kernel⟩

def ids5 : List ℕ := [997,998,999,1000,1001,1002,1005,1025,1050,1008,1020,1039,1195,1215,1251,958,1035,1617,785,440,1544,1579,820,1431,1658,916,892,733,1130,1289,1370,225,1439,1492,928,689,1520,1073,1618,215,30,1252,1368,1343,1521,1347,191,1491,1675,1315,17,1373,1449,586,459,138,1445]
def names5 : List ℕ := certified ids5
def trees5 : List (ℕ × ℕ × Tree) := [
(16,13,.closed (.levels (value 105) [(1,.levels (value 223) [(0,.levels (value 90) [(2,.count (frame 525)),(3,.count (frame 526)),(4,.count (frame 527)),(5,.count (frame 528)),(6,.count (frame 529))]),(2,.levels (value 231) [(0,.count (frame 530)),(1,.count (frame 531)),(2,.abundance (frame 532) (some 4)),(3,.count (frame 533))]),(3,.count (frame 534)),(4,.levels (value 222) [(1,.count (frame 535)),(2,.count (frame 536)),(3,.count (frame 537)),(4,.count (frame 538)),(5,.count (frame 539))])]),(2,.levels (value 249) [(2,.levels (value 5) [(1,.count (frame 540)),(2,.count (frame 541)),(3,.count (frame 542)),(4,.count (frame 543)),(5,.count (frame 544)),(6,.count (frame 545))]),(3,.levels (value 16) [(2,.count (frame 546)),(3,.count (frame 547)),(4,.count (frame 548)),(5,.count (frame 549))])]),(3,.levels (value 16) [(2,.levels (value 98) [(1,.count (frame 550)),(2,.count (frame 551)),(3,.count (frame 552)),(4,.count (frame 553))]),(3,.count (frame 554)),(4,.count (frame 555)),(5,.count (frame 556))]),(4,.levels (value 256) [(0,.count (frame 557)),(1,.count (frame 558)),(2,.count (frame 559)),(3,.levels (value 255) [(1,.count (frame 560)),(2,.count (frame 561)),(3,.count (frame 562)),(4,.count (frame 563))]),(4,.count (frame 564))])]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch5 : Batch := ⟨names5,trees5,selected ids5,by decide +kernel⟩

def ids6 : List ℕ := [997,998,999,1002,1025,1050,1008,1020,1039,1195,1215,1251,958,1617,785,440,1544,1579,820,1431,1658,916,892,733,1130,1439,1003,17,1373,1449,586,459,1445]
def names6 : List ℕ := certified ids6
def trees6 : List (ℕ × ℕ × Tree) := [
(16,19,.closed (.levels (value 105) [(2,.levels (value 249) [(2,.levels (value 5) [(2,.count (frame 565)),(3,.count (frame 566)),(4,.count (frame 567)),(5,.count (frame 568)),(6,.count (frame 569))]),(3,.levels (value 16) [(2,.count (frame 570)),(3,.count (frame 571)),(4,.count (frame 572)),(5,.count (frame 573))])]),(3,.levels (value 16) [(2,.levels (value 98) [(2,.count (frame 574)),(3,.count (frame 575)),(4,.count (frame 576))]),(3,.count (frame 577)),(4,.count (frame 578)),(5,.count (frame 579))]),(4,.levels (value 256) [(0,.count (frame 580)),(2,.count (frame 581)),(3,.abundance (frame 582) (some 3)),(4,.count (frame 583))])]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch6 : Batch := ⟨names6,trees6,selected ids6,by decide +kernel⟩

def ids7 : List ℕ := [997,998,999,1000,1001,1002,1005,1025,1050,1008,1020,1039,1195,1215,1251,958,1035,1617,785,440,1544,1579,820,1431,1658,916,892,733,1130,1370,225,1439,1006,1492,928,1073,1618,215,30,1252,1368,1343,1521,1347,191,1491,1675,1315,17,1373,1449,586,459,138,1445]
def names7 : List ℕ := certified ids7
def trees7 : List (ℕ × ℕ × Tree) := [
(16,31,.closed (.levels (value 105) [(1,.levels (value 223) [(0,.abundance (frame 584) none),(2,.levels (value 231) [(0,.count (frame 585)),(1,.count (frame 586)),(2,.abundance (frame 587) (some 0)),(3,.count (frame 588))]),(3,.abundance (frame 589) none),(4,.levels (value 222) [(1,.count (frame 590)),(2,.count (frame 591)),(3,.count (frame 592)),(4,.count (frame 593)),(5,.count (frame 594))])]),(2,.levels (value 249) [(2,.levels (value 5) [(1,.abundance (frame 595) none),(2,.abundance (frame 596) none),(3,.count (frame 597)),(4,.count (frame 598)),(5,.count (frame 599)),(6,.count (frame 600))]),(3,.levels (value 16) [(2,.abundance (frame 601) none),(3,.count (frame 602)),(4,.count (frame 603)),(5,.count (frame 604))])]),(3,.levels (value 16) [(2,.levels (value 98) [(1,.count (frame 605)),(2,.count (frame 606)),(3,.count (frame 607)),(4,.abundance (frame 608) none)]),(3,.count (frame 609)),(4,.count (frame 610)),(5,.abundance (frame 611) none)]),(4,.levels (value 256) [(0,.abundance (frame 612) none),(1,.abundance (frame 613) none),(2,.count (frame 614)),(3,.abundance (frame 615) (some 0)),(4,.abundance (frame 616) none)])]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch7 : Batch := ⟨names7,trees7,selected ids7,by decide +kernel⟩

def ids8 : List ℕ := [997,998,999,1000,1001,1002,1007,1008,1028,1020,1013,1215,1082,1475,1016,1101,1130,1439,1019,1003,1295,1014,1024,1030,622,394,1260,1358,1176,173,1128,1223,1630,397,1341,1504,1172,1401,1037,1588,1231,736,1372,1640,837,1349,1577,729,27,1528,249,1053,1095,1096,1026]
def names8 : List ℕ := certified ids8
def trees8 : List (ℕ × ℕ × Tree) := [
(18,13,.levels (value 267) [(2,.closed (.levels (value 269) [(1,.count (frame 617)),(2,.abundance (frame 618) (some 6)),(3,.count (frame 619)),(4,.count (frame 620))])),(3,.closed (.levels (value 276) [(1,.count (frame 621)),(2,.count (frame 622)),(3,.count (frame 623))])),(4,.closed (.levels (value 49) [(1,.count (frame 624)),(2,.count (frame 625)),(3,.count (frame 626)),(4,.count (frame 627)),(5,.count (frame 628))])),(5,.closed (.abundance (frame 629) (some 6))),(6,.levels (value 18) [(0,.closed (.levels (value 177) [(1,.levels (value 292) [(1,.count (frame 630)),(2,.count (frame 631)),(3,.count (frame 632)),(4,.count (frame 633)),(5,.count (frame 634)),(6,.count (frame 635))]),(2,.count (frame 636)),(3,.count (frame 637)),(4,.count (frame 638)),(5,.abundance (frame 639) (some 6)),(6,.abundance (frame 640) (some 6))])),(2,.closed (.abundance (frame 641) (some 6))),(3,.closed (.abundance (frame 642) (some 6))),(4,.small (frame 643) (some 3) 131 [(67,.closed (.count (frame 644))),(73,.small (frame 645) (some 6) 606 [(67,.closed (.excess)),(121,.closed (.excess)),(127,.closed (.excess)),(151,.closed (.excess)),(157,.closed (.excess)),(163,.closed (.excess)),(193,.closed (.excess)),(211,.closed (.excess)),(241,.closed (.excess)),(271,.closed (.excess)),(277,.closed (.excess)),(283,.closed (.excess)),(313,.closed (.excess)),(331,.closed (.excess)),(361,.closed (.excess)),(367,.closed (.excess)),(373,.closed (.excess)),(397,.closed (.excess)),(421,.closed (.excess)),(457,.closed (.excess)),(463,.closed (.excess)),(487,.closed (.excess)),(523,.closed (.excess)),(541,.closed (.count (frame 646))),(547,.closed (.count (frame 647))),(577,.closed (.count (frame 648)))]),(121,.closed (.count (frame 649))),(127,.small (frame 650) (some 0) 135 [(67,.closed (.excess)),(73,.closed (.excess)),(121,.closed (.excess))])]),(5,.closed (.count (frame 651))),(6,.small (frame 652) (some 3) 131 [(67,.closed (.count (frame 653))),(73,.small (frame 654) (some 6) 606 [(67,.closed (.excess)),(121,.closed (.excess)),(127,.closed (.excess)),(151,.closed (.excess)),(157,.closed (.excess)),(163,.closed (.excess)),(193,.closed (.excess)),(211,.closed (.excess)),(241,.closed (.excess)),(271,.closed (.excess)),(277,.closed (.excess)),(283,.closed (.excess)),(313,.closed (.excess)),(331,.closed (.excess)),(361,.closed (.excess)),(367,.closed (.excess)),(373,.closed (.excess)),(397,.closed (.excess)),(421,.closed (.excess)),(457,.closed (.excess)),(463,.closed (.excess)),(487,.closed (.excess)),(523,.closed (.excess)),(541,.closed (.count (frame 655))),(547,.closed (.count (frame 656))),(577,.closed (.count (frame 657)))]),(121,.closed (.count (frame 658))),(127,.small (frame 659) (some 0) 135 [(67,.closed (.excess)),(73,.closed (.excess)),(121,.closed (.excess))])])])])]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch8 : Batch := ⟨names8,trees8,selected ids8,by decide +kernel⟩

def ids9 : List ℕ := [997,998,999,1001,1002,1050,1007,1008,1020,1039,1178,1215,1082,1475,1016,1101,1019,1003,1006,1286,1024,1030,622,394,1260,1358,173,1128,1223,1630,397,1341,1504,1172,1401,1037,1349,1577,729,27,1528,249,1045,1083,1248,645,83,500,1571,378,1525]
def names9 : List ℕ := certified ids9
def trees9 : List (ℕ × ℕ × Tree) := [
(18,31,.closed (.levels (value 267) [(1,.levels (value 319) [(0,.levels (value 318) [(1,.count (frame 660)),(2,.count (frame 661)),(3,.count (frame 662)),(4,.count (frame 663)),(5,.count (frame 664))]),(2,.count (frame 665)),(3,.levels (value 18) [(0,.count (frame 666)),(2,.count (frame 667)),(3,.count (frame 668)),(4,.count (frame 669)),(5,.count (frame 670)),(6,.count (frame 671))]),(4,.count (frame 672)),(5,.count (frame 673))]),(2,.levels (value 269) [(1,.count (frame 674)),(2,.count (frame 675)),(3,.count (frame 676)),(4,.count (frame 677))]),(3,.count (frame 678)),(4,.levels (value 49) [(1,.count (frame 679)),(2,.count (frame 680)),(3,.count (frame 681)),(4,.count (frame 682)),(5,.count (frame 683))]),(5,.count (frame 684)),(6,.levels (value 18) [(0,.levels (value 177) [(1,.count (frame 685)),(2,.count (frame 686)),(3,.count (frame 687)),(4,.count (frame 688)),(5,.count (frame 689)),(6,.count (frame 690))]),(2,.count (frame 691)),(3,.count (frame 692)),(4,.levels (value 4) [(0,.abundance (frame 693) (some 2)),(2,.count (frame 694)),(3,.count (frame 695)),(4,.count (frame 696)),(5,.count (frame 697)),(6,.count (frame 698)),(7,.count (frame 699))]),(5,.count (frame 700)),(6,.levels (value 4) [(0,.abundance (frame 701) (some 2)),(2,.count (frame 702)),(3,.count (frame 703)),(4,.count (frame 704)),(5,.count (frame 705)),(6,.count (frame 706)),(7,.count (frame 707))])])]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch9 : Batch := ⟨names9,trees9,selected ids9,by decide +kernel⟩

def ids10 : List ℕ := [997,998,999,1001,1002,1005,1077,1050,1008,1020,1039,1195,746,1667,728,11,1111,1475,1057,958,803,54,1035,1617,785,1130,1019,1239,1079,1030,1092,1230,978,909,1561,532,301,1555,1524,1614,535]
def names10 : List ℕ := certified ids10
def trees10 : List (ℕ × ℕ × Tree) := [
(20,13,.closed (.levels (value 339) [(0,.levels (value 338) [(1,.count (frame 708)),(2,.levels (value 5) [(1,.abundance (frame 709) (some 8)),(2,.abundance (frame 710) (some 8)),(3,.count (frame 711)),(4,.count (frame 712)),(5,.count (frame 713)),(6,.count (frame 714))]),(3,.levels (value 5) [(1,.abundance (frame 715) (some 8)),(2,.abundance (frame 716) (some 8)),(3,.count (frame 717)),(4,.count (frame 718)),(5,.count (frame 719)),(6,.count (frame 720))]),(4,.abundance (frame 721) (some 8)),(5,.abundance (frame 722) (some 8))]),(1,.levels (value 345) [(1,.count (frame 723)),(2,.count (frame 724)),(3,.count (frame 725)),(4,.count (frame 726))]),(2,.levels (value 5) [(1,.levels (value 6) [(1,.abundance (frame 727) (some 8)),(2,.abundance (frame 728) (some 8)),(3,.count (frame 729)),(4,.abundance (frame 730) (some 8)),(5,.count (frame 731)),(6,.count (frame 732))]),(2,.levels (value 71) [(1,.count (frame 733)),(2,.abundance (frame 734) (some 8)),(3,.abundance (frame 735) (some 8)),(4,.count (frame 736)),(5,.abundance (frame 737) (some 8))]),(3,.abundance (frame 738) (some 8)),(4,.abundance (frame 739) (some 8)),(5,.abundance (frame 740) (some 8)),(6,.abundance (frame 741) (some 8))]),(3,.levels (value 215) [(1,.abundance (frame 742) (some 8)),(2,.count (frame 743)),(3,.abundance (frame 744) (some 8)),(4,.count (frame 745)),(5,.count (frame 746))]),(4,.levels (value 5) [(1,.levels (value 6) [(1,.abundance (frame 747) (some 8)),(2,.abundance (frame 748) (some 8)),(3,.count (frame 749)),(4,.abundance (frame 750) (some 8)),(5,.count (frame 751)),(6,.count (frame 752))]),(2,.levels (value 71) [(1,.count (frame 753)),(2,.abundance (frame 754) (some 8)),(3,.abundance (frame 755) (some 8)),(4,.count (frame 756)),(5,.abundance (frame 757) (some 8))]),(3,.abundance (frame 758) (some 8)),(4,.abundance (frame 759) (some 8)),(5,.abundance (frame 760) (some 8)),(6,.abundance (frame 761) (some 8))])]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch10 : Batch := ⟨names10,trees10,selected ids10,by decide +kernel⟩

def ids11 : List ℕ := [997,998,999,1001,1002,1005,1050,1008,1020,1039,1195,1215,1082,1111,1057,958,803,1016,54,1035,1617,785,1407,1611,440,1544,1579,820,1431,1658,916,892,733,1285,336,1542,1130,1601,210,24,1289,1003,1032,1079,1092,1230,978,909,1561,532,1256]
def names11 : List ℕ := certified ids11
def trees11 : List (ℕ × ℕ × Tree) := [
(20,19,.closed (.levels (value 5) [(2,.levels (value 339) [(0,.levels (value 338) [(0,.abundance (frame 762) (some 6)),(1,.count (frame 763)),(2,.abundance (frame 764) (some 7)),(3,.abundance (frame 765) (some 7)),(4,.count (frame 766)),(5,.count (frame 767))]),(1,.abundance (frame 768) (some 7)),(2,.levels (value 71) [(0,.abundance (frame 769) (some 7)),(1,.count (frame 770)),(2,.abundance (frame 771) (some 7)),(3,.abundance (frame 772) (some 7)),(4,.count (frame 773)),(5,.abundance (frame 774) (some 7))]),(3,.abundance (frame 775) (some 7)),(4,.levels (value 71) [(0,.abundance (frame 776) (some 7)),(1,.count (frame 777)),(2,.abundance (frame 778) (some 7)),(3,.abundance (frame 779) (some 7)),(4,.count (frame 780)),(5,.abundance (frame 781) (some 7))])]),(3,.levels (value 92) [(0,.count (frame 782)),(2,.count (frame 783)),(3,.count (frame 784)),(4,.count (frame 785))]),(4,.levels (value 16) [(2,.abundance (frame 786) (some 7)),(3,.count (frame 787)),(4,.count (frame 788)),(5,.count (frame 789))]),(5,.levels (value 40) [(1,.count (frame 790)),(2,.count (frame 791)),(3,.abundance (frame 792) (some 7)),(4,.count (frame 793)),(5,.count (frame 794))]),(6,.levels (value 115) [(1,.abundance (frame 795) (some 7)),(2,.abundance (frame 796) (some 7)),(3,.count (frame 797)),(4,.abundance (frame 798) (some 7)),(5,.count (frame 799))])]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch11 : Batch := ⟨names11,trees11,selected ids11,by decide +kernel⟩

def ids12 : List ℕ := [997,998,999,1001,1002,1005,1077,1050,1008,1020,1039,1195,746,1667,728,11,1111,1475,1057,958,803,54,1035,1617,785,1130,1003,1032,1006,1079,1030,1092,1230,978,909,1561,532,301,1555,1524,1256,1572,363]
def names12 : List ℕ := certified ids12
def trees12 : List (ℕ × ℕ × Tree) := [
(20,31,.closed (.levels (value 339) [(0,.levels (value 338) [(0,.levels (value 5) [(1,.levels (value 360) [(0,.count (frame 800)),(2,.count (frame 801)),(3,.count (frame 802)),(4,.count (frame 803)),(5,.count (frame 804))]),(2,.abundance (frame 805) (some 3)),(3,.count (frame 806)),(4,.count (frame 807)),(5,.count (frame 808)),(6,.count (frame 809))]),(1,.count (frame 810)),(2,.levels (value 5) [(1,.abundance (frame 811) (some 4)),(2,.abundance (frame 812) (some 4)),(3,.count (frame 813)),(4,.count (frame 814)),(5,.count (frame 815)),(6,.count (frame 816))]),(3,.levels (value 5) [(1,.abundance (frame 817) (some 4)),(2,.abundance (frame 818) (some 4)),(3,.count (frame 819)),(4,.count (frame 820)),(5,.count (frame 821)),(6,.count (frame 822))]),(4,.abundance (frame 823) (some 4)),(5,.abundance (frame 824) (some 4))]),(1,.levels (value 345) [(1,.count (frame 825)),(2,.count (frame 826)),(3,.count (frame 827)),(4,.count (frame 828))]),(2,.levels (value 5) [(1,.levels (value 6) [(1,.abundance (frame 829) (some 4)),(2,.abundance (frame 830) (some 4)),(3,.count (frame 831)),(4,.abundance (frame 832) (some 4)),(5,.count (frame 833)),(6,.count (frame 834))]),(2,.levels (value 71) [(0,.count (frame 835)),(1,.count (frame 836)),(2,.abundance (frame 837) (some 4)),(3,.abundance (frame 838) (some 4)),(4,.count (frame 839)),(5,.abundance (frame 840) (some 4))]),(3,.abundance (frame 841) (some 4)),(4,.abundance (frame 842) (some 4)),(5,.abundance (frame 843) (some 4)),(6,.abundance (frame 844) (some 4))]),(3,.levels (value 5) [(1,.abundance (frame 845) (some 4)),(2,.abundance (frame 846) (some 4)),(3,.count (frame 847)),(4,.count (frame 848)),(5,.count (frame 849)),(6,.count (frame 850))]),(4,.levels (value 5) [(1,.levels (value 6) [(1,.abundance (frame 851) (some 4)),(2,.abundance (frame 852) (some 4)),(3,.count (frame 853)),(4,.abundance (frame 854) (some 4)),(5,.count (frame 855)),(6,.count (frame 856))]),(2,.levels (value 71) [(0,.count (frame 857)),(1,.count (frame 858)),(2,.abundance (frame 859) (some 4)),(3,.abundance (frame 860) (some 4)),(4,.count (frame 861)),(5,.abundance (frame 862) (some 4))]),(3,.abundance (frame 863) (some 4)),(4,.abundance (frame 864) (some 4)),(5,.abundance (frame 865) (some 4)),(6,.abundance (frame 866) (some 4))])]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch12 : Batch := ⟨names12,trees12,selected ids12,by decide +kernel⟩

def ids13 : List ℕ := [997,998,999,1001,1002,1005,1025,1050,1007,1008,1074,1020,1013,1039,1082,1251,1111,1379,1079,1073,1041,1622,360,92,1612,1671,1206,521,316,1141]
def names13 : List ℕ := certified ids13
def trees13 : List (ℕ × ℕ × Tree) := [
(22,13,.closed (.levels (value 228) [(0,.levels (value 55) [(2,.levels (value 366) [(1,.abundance (frame 867) (some 10)),(2,.abundance (frame 868) (some 10)),(3,.count (frame 869)),(4,.abundance (frame 870) (some 10)),(5,.abundance (frame 871) (some 10)),(6,.count (frame 872))]),(3,.abundance (frame 873) (some 8)),(4,.levels (value 366) [(1,.abundance (frame 874) (some 10)),(2,.abundance (frame 875) (some 10)),(3,.count (frame 876)),(4,.abundance (frame 877) (some 10)),(5,.abundance (frame 878) (some 10)),(6,.count (frame 879))]),(5,.abundance (frame 880) (some 8))]),(2,.levels (value 380) [(1,.count (frame 881)),(2,.count (frame 882)),(3,.count (frame 883)),(4,.abundance (frame 884) (some 10))]),(3,.levels (value 55) [(2,.abundance (frame 885) (some 10)),(3,.abundance (frame 886) (some 10)),(4,.abundance (frame 887) (some 10)),(5,.count (frame 888))]),(4,.levels (value 210) [(0,.count (frame 889)),(2,.count (frame 890)),(3,.count (frame 891)),(4,.count (frame 892)),(5,.count (frame 893))]),(5,.count (frame 894))]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch13 : Batch := ⟨names13,trees13,selected ids13,by decide +kernel⟩

def ids14 : List ℕ := [997,998,999,1001,1002,1005,1011,1025,1050,1007,1008,1074,1020,1013,1039,1195,1031,1215,1082,1251,1111,958,1116,1617,785,440,1544,1579,820,1431,1658,916,892,733,1130,1003,1032,1006,1379,1079,1073,1315,1525,1041,1622,360,92,1612,1671,1206,521,316,1141,1216,323,1581]
def names14 : List ℕ := certified ids14
def trees14 : List (ℕ × ℕ × Tree) := [
(22,31,.closed (.levels (value 228) [(0,.levels (value 55) [(0,.levels (value 366) [(1,.abundance (frame 895) (some 4)),(2,.abundance (frame 896) (some 4)),(3,.count (frame 897)),(4,.abundance (frame 898) (some 4)),(5,.abundance (frame 899) (some 4)),(6,.count (frame 900))]),(2,.levels (value 366) [(1,.abundance (frame 901) (some 6)),(2,.abundance (frame 902) (some 6)),(3,.count (frame 903)),(4,.abundance (frame 904) (some 6)),(5,.abundance (frame 905) (some 6)),(6,.count (frame 906))]),(3,.abundance (frame 907) (some 4)),(4,.levels (value 366) [(1,.abundance (frame 908) (some 6)),(2,.abundance (frame 909) (some 6)),(3,.count (frame 910)),(4,.abundance (frame 911) (some 6)),(5,.abundance (frame 912) (some 6)),(6,.count (frame 913))]),(5,.abundance (frame 914) (some 4))]),(2,.levels (value 380) [(1,.count (frame 915)),(2,.count (frame 916)),(3,.count (frame 917)),(4,.abundance (frame 918) (some 6))]),(3,.levels (value 5) [(2,.abundance (frame 919) (some 6)),(3,.count (frame 920)),(4,.count (frame 921)),(5,.count (frame 922)),(6,.count (frame 923))]),(4,.levels (value 210) [(0,.count (frame 924)),(2,.count (frame 925)),(3,.count (frame 926)),(4,.count (frame 927)),(5,.count (frame 928))]),(5,.count (frame 929))])),
(24,13,.closed (.levels (value 16) [(2,.abundance (frame 930) (some 12)),(3,.count (frame 931)),(4,.count (frame 932)),(5,.count (frame 933))])),
(24,19,.closed (.levels (value 16) [(2,.abundance (frame 934) (some 11)),(3,.count (frame 935)),(4,.count (frame 936)),(5,.count (frame 937))])),
(24,31,.closed (.levels (value 16) [(2,.abundance (frame 938) (some 8)),(3,.count (frame 939)),(4,.count (frame 940)),(5,.count (frame 941))])),
(26,13,.closed (.levels (value 393) [(2,.count (frame 942)),(3,.abundance (frame 943) (some 14)),(4,.count (frame 944)),(5,.abundance (frame 945) (some 14))]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch14 : Batch := ⟨names14,trees14,selected ids14,by decide +kernel⟩

def ids15 : List ℕ := [997,998,999,1001,1002,1005,1011,1077,1025,1050,1008,1020,1039,1195,746,1667,728,11,1111,1475,1057,958,803,54,1046,1617,785,916,1130,1003,1032,1006,1492,928,1315,17,586,459,1525,1216,323,1581,1191,1428,682,506,1317,212,452]
def names15 : List ℕ := certified ids15
def trees15 : List (ℕ × ℕ × Tree) := [
(26,31,.closed (.levels (value 393) [(2,.count (frame 946)),(3,.abundance (frame 947) (some 10)),(4,.count (frame 948)),(5,.abundance (frame 949) (some 10))])),
(28,13,.closed (.levels (value 402) [(0,.levels (value 400) [(1,.abundance (frame 950) (some 16)),(2,.count (frame 951)),(3,.abundance (frame 952) (some 16)),(4,.count (frame 953)),(5,.count (frame 954))]),(1,.count (frame 955)),(2,.levels (value 105) [(1,.count (frame 956)),(2,.abundance (frame 957) (some 16)),(3,.count (frame 958)),(4,.count (frame 959))]),(3,.abundance (frame 960) (some 16)),(4,.levels (value 5) [(1,.levels (value 6) [(1,.abundance (frame 961) (some 16)),(2,.abundance (frame 962) (some 16)),(3,.count (frame 963)),(4,.abundance (frame 964) (some 16)),(5,.count (frame 965)),(6,.count (frame 966))]),(2,.levels (value 71) [(1,.count (frame 967)),(2,.abundance (frame 968) (some 16)),(3,.abundance (frame 969) (some 16)),(4,.count (frame 970)),(5,.abundance (frame 971) (some 16))]),(3,.abundance (frame 972) (some 16)),(4,.abundance (frame 973) (some 16)),(5,.abundance (frame 974) (some 16)),(6,.abundance (frame 975) (some 16))])])),
(28,19,.closed (.levels (value 402) [(0,.levels (value 5) [(2,.abundance (frame 976) (some 15)),(3,.count (frame 977)),(4,.count (frame 978)),(5,.count (frame 979)),(6,.count (frame 980))]),(1,.count (frame 981)),(2,.levels (value 105) [(2,.abundance (frame 982) (some 15)),(3,.count (frame 983)),(4,.count (frame 984))]),(3,.abundance (frame 985) (some 15)),(4,.levels (value 5) [(2,.levels (value 71) [(0,.abundance (frame 986) (some 15)),(1,.count (frame 987)),(2,.abundance (frame 988) (some 15)),(3,.abundance (frame 989) (some 15)),(4,.count (frame 990)),(5,.abundance (frame 991) (some 15))]),(3,.abundance (frame 992) (some 15)),(4,.abundance (frame 993) (some 15)),(5,.abundance (frame 994) (some 15)),(6,.abundance (frame 995) (some 15))])]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch15 : Batch := ⟨names15,trees15,selected ids15,by decide +kernel⟩

def ids16 : List ℕ := [997,998,999,1001,1002,1005,1077,1025,1050,1008,1020,1039,1195,746,1667,728,11,1111,1475,1057,958,803,54,1046,1617,785,916,1130,1003,1032,1006,1492,928,17,586,459,1191,1428,682,506,1317,212,452]
def names16 : List ℕ := certified ids16
def trees16 : List (ℕ × ℕ × Tree) := [
(28,31,.closed (.levels (value 402) [(0,.levels (value 400) [(1,.abundance (frame 996) (some 12)),(2,.count (frame 997)),(3,.abundance (frame 998) (some 12)),(4,.count (frame 999)),(5,.count (frame 1000))]),(1,.count (frame 1001)),(2,.levels (value 105) [(1,.count (frame 1002)),(2,.abundance (frame 1003) (some 12)),(3,.count (frame 1004)),(4,.count (frame 1005))]),(3,.abundance (frame 1006) (some 12)),(4,.levels (value 5) [(1,.levels (value 6) [(1,.abundance (frame 1007) (some 12)),(2,.abundance (frame 1008) (some 12)),(3,.count (frame 1009)),(4,.abundance (frame 1010) (some 12)),(5,.count (frame 1011)),(6,.count (frame 1012))]),(2,.levels (value 71) [(0,.count (frame 1013)),(1,.count (frame 1014)),(2,.abundance (frame 1015) (some 12)),(3,.abundance (frame 1016) (some 12)),(4,.count (frame 1017)),(5,.abundance (frame 1018) (some 12))]),(3,.abundance (frame 1019) (some 12)),(4,.abundance (frame 1020) (some 12)),(5,.abundance (frame 1021) (some 12)),(6,.abundance (frame 1022) (some 12))])])),
(30,13,.closed (.spent)),
(30,31,.closed (.spent))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch16 : Batch := ⟨names16,trees16,selected ids16,by decide +kernel⟩

def ids17 : List ℕ := [997,998,999,1001,1002,1025,1050,1008,1020,1039,1082,1111,1046,1035,1130,1019,1003,1315,1172,1525,1115,1167,741,567,563,1366,676,795,166,1171,1055,833,149,1574,1584]
def names17 : List ℕ := certified ids17
def trees17 : List (ℕ × ℕ × Tree) := [
(32,13,.closed (.levels (value 416) [(0,.levels (value 415) [(0,.levels (value 414) [(1,.count (frame 1023)),(2,.count (frame 1024)),(3,.count (frame 1025)),(4,.abundance (frame 1026) (some 20))]),(1,.count (frame 1027)),(2,.abundance (frame 1028) (some 20)),(3,.count (frame 1029)),(4,.levels (value 68) [(1,.abundance (frame 1030) (some 20)),(2,.abundance (frame 1031) (some 20)),(3,.count (frame 1032)),(4,.count (frame 1033)),(5,.abundance (frame 1034) (some 20))])]),(1,.levels (value 430) [(1,.levels (value 68) [(1,.abundance (frame 1035) (some 20)),(2,.abundance (frame 1036) (some 20)),(3,.count (frame 1037)),(4,.count (frame 1038)),(5,.abundance (frame 1039) (some 20))]),(2,.count (frame 1040)),(3,.levels (value 68) [(1,.abundance (frame 1041) (some 20)),(2,.abundance (frame 1042) (some 20)),(3,.count (frame 1043)),(4,.count (frame 1044)),(5,.abundance (frame 1045) (some 20))])]),(2,.levels (value 132) [(1,.count (frame 1046)),(2,.count (frame 1047)),(3,.count (frame 1048)),(4,.abundance (frame 1049) (some 20)),(5,.count (frame 1050)),(6,.count (frame 1051))]),(3,.abundance (frame 1052) (some 20)),(4,.count (frame 1053))])),
(32,19,.closed (.levels (value 416) [(0,.levels (value 415) [(1,.count (frame 1054)),(2,.abundance (frame 1055) (some 19)),(3,.count (frame 1056)),(4,.levels (value 68) [(1,.abundance (frame 1057) (some 19)),(2,.abundance (frame 1058) (some 19)),(3,.count (frame 1059)),(4,.count (frame 1060)),(5,.abundance (frame 1061) (some 19))])]),(2,.levels (value 132) [(1,.count (frame 1062)),(2,.count (frame 1063)),(3,.count (frame 1064)),(4,.abundance (frame 1065) (some 19)),(5,.count (frame 1066)),(6,.count (frame 1067))]),(3,.abundance (frame 1068) (some 19)),(4,.count (frame 1069))]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch17 : Batch := ⟨names17,trees17,selected ids17,by decide +kernel⟩

def ids18 : List ℕ := [997,998,999,1001,1002,1048,1025,1050,1008,1028,1020,1039,1195,1215,1082,1111,1046,1035,1130,1019,1239,1006,1079,1315,1172,1525,1614,535,1115,1167,741,567,563,1366,676,795,166,1171,1055,833,149,1574,1584,1150,1330,1668,438,1570,1066,1308,948]
def names18 : List ℕ := certified ids18
def trees18 : List (ℕ × ℕ × Tree) := [
(32,31,.closed (.levels (value 416) [(0,.levels (value 415) [(0,.levels (value 414) [(1,.count (frame 1070)),(2,.count (frame 1071)),(3,.count (frame 1072)),(4,.abundance (frame 1073) (some 16))]),(1,.count (frame 1074)),(2,.abundance (frame 1075) (some 16)),(3,.count (frame 1076)),(4,.levels (value 68) [(1,.abundance (frame 1077) (some 16)),(2,.abundance (frame 1078) (some 16)),(3,.count (frame 1079)),(4,.count (frame 1080)),(5,.abundance (frame 1081) (some 16))])]),(1,.levels (value 430) [(1,.levels (value 68) [(1,.abundance (frame 1082) (some 16)),(2,.abundance (frame 1083) (some 16)),(3,.count (frame 1084)),(4,.count (frame 1085)),(5,.abundance (frame 1086) (some 16))]),(2,.count (frame 1087)),(3,.levels (value 68) [(1,.abundance (frame 1088) (some 16)),(2,.abundance (frame 1089) (some 16)),(3,.count (frame 1090)),(4,.count (frame 1091)),(5,.abundance (frame 1092) (some 16))])]),(2,.levels (value 132) [(1,.count (frame 1093)),(2,.count (frame 1094)),(3,.count (frame 1095)),(4,.abundance (frame 1096) (some 16)),(5,.count (frame 1097)),(6,.count (frame 1098))]),(3,.abundance (frame 1099) (some 16)),(4,.count (frame 1100))])),
(34,13,.closed (.levels (value 446) [(2,.abundance (frame 1101) (some 22)),(3,.abundance (frame 1102) (some 22)),(4,.abundance (frame 1103) (some 22)),(5,.levels (value 21) [(2,.count (frame 1104)),(3,.abundance (frame 1105) (some 22)),(4,.count (frame 1106)),(5,.count (frame 1107)),(6,.abundance (frame 1108) (some 22))])])),
(34,31,.closed (.levels (value 446) [(2,.abundance (frame 1109) (some 18)),(3,.abundance (frame 1110) (some 18)),(4,.abundance (frame 1111) (some 18)),(5,.levels (value 21) [(2,.count (frame 1112)),(3,.abundance (frame 1113) (some 18)),(4,.count (frame 1114)),(5,.count (frame 1115)),(6,.abundance (frame 1116) (some 18))])])),
(36,13,.closed (.levels (value 215) [(1,.abundance (frame 1117) (some 24)),(2,.count (frame 1118)),(3,.abundance (frame 1119) (some 24)),(4,.count (frame 1120)),(5,.count (frame 1121))]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch18 : Batch := ⟨names18,trees18,selected ids18,by decide +kernel⟩

def ids19 : List ℕ := [997,998,999,1000,1001,1002,1048,1025,1050,1020,1039,1178,1195,1215,1082,1111,958,1016,1617,785,440,1544,1579,820,1431,1658,916,892,733,1130,1370,225,1439,759,1019,1239,1420,1003,1006,1079,1172,1045,1083,1248,645,83,500,1066,948,1540,768,720,1226,318]
def names19 : List ℕ := certified ids19
def trees19 : List (ℕ × ℕ × Tree) := [
(36,19,.closed (.levels (value 5) [(2,.abundance (frame 1122) (some 23)),(3,.count (frame 1123)),(4,.count (frame 1124)),(5,.count (frame 1125)),(6,.count (frame 1126))])),
(36,31,.closed (.levels (value 9) [(0,.abundance (frame 1127) (some 20)),(1,.count (frame 1128)),(2,.count (frame 1129)),(3,.abundance (frame 1130) (some 20)),(4,.count (frame 1131)),(5,.count (frame 1132))])),
(38,13,.closed (.levels (value 463) [(0,.levels (value 462) [(0,.count (frame 1133)),(2,.abundance (frame 1134) (some 26)),(3,.count (frame 1135)),(4,.count (frame 1136))]),(2,.abundance (frame 1137) (some 26)),(3,.abundance (frame 1138) (some 26)),(4,.levels (value 319) [(0,.levels (value 318) [(1,.abundance (frame 1139) (some 26)),(2,.count (frame 1140)),(3,.count (frame 1141)),(4,.abundance (frame 1142) (some 26)),(5,.abundance (frame 1143) (some 26))]),(2,.count (frame 1144)),(3,.abundance (frame 1145) (some 26)),(4,.count (frame 1146)),(5,.count (frame 1147))])])),
(38,31,.closed (.levels (value 463) [(0,.levels (value 462) [(0,.count (frame 1148)),(2,.abundance (frame 1149) (some 22)),(3,.count (frame 1150)),(4,.count (frame 1151))]),(2,.abundance (frame 1152) (some 22)),(3,.abundance (frame 1153) (some 22)),(4,.levels (value 319) [(0,.levels (value 318) [(1,.count (frame 1154)),(2,.count (frame 1155)),(3,.count (frame 1156)),(4,.abundance (frame 1157) (some 22)),(5,.abundance (frame 1158) (some 22))]),(2,.count (frame 1159)),(3,.abundance (frame 1160) (some 22)),(4,.count (frame 1161)),(5,.count (frame 1162))])])),
(40,13,.closed (.levels (value 16) [(2,.levels (value 98) [(1,.count (frame 1163)),(2,.count (frame 1164)),(3,.count (frame 1165)),(4,.abundance (frame 1166) (some 28))]),(3,.count (frame 1167)),(4,.count (frame 1168)),(5,.count (frame 1169))]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch19 : Batch := ⟨names19,trees19,selected ids19,by decide +kernel⟩

def ids20 : List ℕ := [997,998,999,1001,1002,1005,1025,1050,1020,1039,1178,1215,1016,1101,440,1544,1579,820,1431,1658,916,892,733,1130,1370,225,1439,1003,1006,424,1314,218,1492,928,17,586,459,1066,318,1197,1573,1552,303,1124,288,1568,1054,1155,1219,974,185,1307,470]
def names20 : List ℕ := certified ids20
def trees20 : List (ℕ × ℕ × Tree) := [
(40,19,.closed (.levels (value 16) [(2,.levels (value 98) [(2,.count (frame 1170)),(3,.count (frame 1171)),(4,.abundance (frame 1172) (some 27))]),(3,.count (frame 1173)),(4,.count (frame 1174)),(5,.count (frame 1175))])),
(40,31,.closed (.levels (value 16) [(2,.levels (value 98) [(1,.count (frame 1176)),(2,.count (frame 1177)),(3,.count (frame 1178)),(4,.abundance (frame 1179) (some 24))]),(3,.count (frame 1180)),(4,.count (frame 1181)),(5,.count (frame 1182))])),
(42,13,.closed (.levels (value 11) [(2,.abundance (frame 1183) (some 30)),(3,.count (frame 1184)),(4,.abundance (frame 1185) (some 30)),(5,.count (frame 1186)),(6,.count (frame 1187))])),
(42,31,.closed (.abundance (frame 1188) (some 26))),
(44,13,.closed (.levels (value 475) [(1,.count (frame 1189)),(2,.levels (value 452) [(1,.count (frame 1190)),(2,.count (frame 1191)),(3,.count (frame 1192)),(4,.count (frame 1193)),(5,.count (frame 1194))]),(3,.abundance (frame 1195) (some 32))])),
(44,19,.closed (.levels (value 475) [(2,.abundance (frame 1196) (some 31)),(3,.abundance (frame 1197) (some 31))])),
(44,31,.closed (.levels (value 475) [(1,.count (frame 1198)),(2,.abundance (frame 1199) (some 28)),(3,.abundance (frame 1200) (some 28))])),
(46,13,.closed (.levels (value 486) [(2,.abundance (frame 1201) (some 34)),(3,.count (frame 1202)),(4,.count (frame 1203)),(5,.count (frame 1204))])),
(46,31,.closed (.levels (value 486) [(2,.abundance (frame 1205) (some 30)),(3,.count (frame 1206)),(4,.count (frame 1207)),(5,.count (frame 1208))])),
(48,13,.closed (.levels (value 105) [(1,.abundance (frame 1209) (some 36)),(2,.abundance (frame 1210) (some 36)),(3,.abundance (frame 1211) (some 36)),(4,.count (frame 1212))])),
(48,19,.closed (.levels (value 105) [(2,.abundance (frame 1213) (some 35)),(3,.abundance (frame 1214) (some 35)),(4,.count (frame 1215))])),
(48,31,.closed (.levels (value 105) [(1,.abundance (frame 1216) (some 32)),(2,.abundance (frame 1217) (some 32)),(3,.abundance (frame 1218) (some 32)),(4,.count (frame 1219))])),
(50,13,.closed (.spent))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch20 : Batch := ⟨names20,trees20,selected ids20,by decide +kernel⟩

def ids21 : List ℕ := [997,998,999,1000,1001,1002,1011,1025,1050,1007,1008,1020,1039,1195,958,1617,785,1130,1420,1003,1006,1014,1024,1176,1092,1339,1354,674,418,1063,1682,836,763,776,1620,1138,1405,237,1250,1598,1272,1663,436,389]
def names21 : List ℕ := certified ids21
def trees21 : List (ℕ × ℕ × Tree) := [
(50,31,.closed (.spent)),
(52,13,.closed (.levels (value 498) [(0,.count (frame 1220)),(1,.count (frame 1221)),(2,.levels (value 497) [(0,.count (frame 1222)),(1,.abundance (frame 1223) (some 40)),(2,.abundance (frame 1224) (some 40)),(3,.abundance (frame 1225) (some 40)),(4,.abundance (frame 1226) (some 40))]),(3,.abundance (frame 1227) (some 40)),(4,.abundance (frame 1228) (some 40))])),
(52,19,.closed (.levels (value 498) [(0,.count (frame 1229)),(1,.count (frame 1230)),(2,.levels (value 5) [(2,.abundance (frame 1231) (some 39)),(3,.count (frame 1232)),(4,.count (frame 1233)),(5,.count (frame 1234)),(6,.count (frame 1235))]),(3,.abundance (frame 1236) (some 39)),(4,.abundance (frame 1237) (some 39))])),
(52,31,.closed (.levels (value 498) [(0,.count (frame 1238)),(1,.count (frame 1239)),(2,.levels (value 497) [(0,.count (frame 1240)),(1,.abundance (frame 1241) (some 36)),(2,.abundance (frame 1242) (some 36)),(3,.abundance (frame 1243) (some 36)),(4,.abundance (frame 1244) (some 36))]),(3,.abundance (frame 1245) (some 36)),(4,.abundance (frame 1246) (some 36))])),
(54,13,.closed (.levels (value 510) [(0,.abundance (frame 1247) (some 42)),(2,.abundance (frame 1248) (some 42)),(3,.count (frame 1249)),(4,.count (frame 1250))])),
(54,31,.closed (.abundance (frame 1251) (some 38))),
(56,13,.closed (.levels (value 518) [(1,.count (frame 1252)),(2,.count (frame 1253)),(3,.abundance (frame 1254) (some 44))])),
(56,19,.closed (.levels (value 518) [(2,.count (frame 1255)),(3,.abundance (frame 1256) (some 43))])),
(56,31,.closed (.levels (value 518) [(1,.count (frame 1257)),(2,.count (frame 1258)),(3,.abundance (frame 1259) (some 40))])),
(58,13,.closed (.levels (value 525) [(2,.count (frame 1260)),(3,.abundance (frame 1261) (some 23)),(4,.levels (value 526) [(1,.count (frame 1262)),(2,.count (frame 1263)),(3,.count (frame 1264)),(4,.abundance (frame 1265) (some 46))])]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch21 : Batch := ⟨names21,trees21,selected ids21,by decide +kernel⟩

def ids22 : List ℕ := [997,998,999,1000,1001,1002,1048,1025,1050,1008,1020,1013,1039,1251,1019,1420,1003,1186,1006,1492,928,1520,1073,1092,909,1066,1272,1663,436,389,267,405,321,1103,1652,299,1421,751,775,115,805,1505,665,1283,1499,1236,1305,1497,737,582,1129,1563,170,1646,747,598,160,1210,1473,1651]
def names22 : List ℕ := certified ids22
def trees22 : List (ℕ × ℕ × Tree) := [
(58,31,.closed (.levels (value 525) [(1,.abundance (frame 1266) (some 42)),(2,.count (frame 1267)),(3,.abundance (frame 1268) (some 21)),(4,.levels (value 526) [(1,.count (frame 1269)),(2,.count (frame 1270)),(3,.count (frame 1271)),(4,.abundance (frame 1272) (some 42))])])),
(60,13,.closed (.levels (value 536) [(0,.count (frame 1273)),(1,.count (frame 1274)),(2,.abundance (frame 1275) (some 48)),(3,.abundance (frame 1276) (some 48))])),
(60,19,.closed (.levels (value 536) [(0,.count (frame 1277)),(1,.count (frame 1278)),(2,.abundance (frame 1279) (some 47)),(3,.abundance (frame 1280) (some 47))])),
(60,31,.closed (.levels (value 536) [(0,.count (frame 1281)),(1,.count (frame 1282)),(2,.abundance (frame 1283) (some 44)),(3,.abundance (frame 1284) (some 44))])),
(62,13,.closed (.abundance (frame 1285) (some 25))),
(62,31,.closed (.abundance (frame 1286) (some 23))),
(64,13,.levels (value 545) [(2,.closed (.count (frame 1287))),(3,.levels (value 544) [(0,.closed (.abundance (frame 1288) (some 26))),(1,.closed (.abundance (frame 1289) (some 52))),(2,.closed (.abundance (frame 1290) (some 52))),(3,.small (frame 1291) (some 26) 66 []),(4,.closed (.count (frame 1292)))])]),
(64,19,.closed (.levels (value 545) [(1,.abundance (frame 1293) (some 51)),(2,.count (frame 1294)),(3,.levels (value 544) [(0,.abundance (frame 1295) (some 26)),(2,.abundance (frame 1296) (some 51)),(3,.abundance (frame 1297) (some 26)),(4,.count (frame 1298))])])),
(64,31,.closed (.levels (value 545) [(1,.abundance (frame 1299) (some 48)),(2,.count (frame 1300)),(3,.levels (value 544) [(0,.abundance (frame 1301) (some 24)),(1,.abundance (frame 1302) (some 48)),(2,.abundance (frame 1303) (some 48)),(3,.abundance (frame 1304) (some 24)),(4,.count (frame 1305))])])),
(66,13,.closed (.levels (value 560) [(1,.count (frame 1306)),(2,.count (frame 1307)),(3,.count (frame 1308)),(4,.count (frame 1309))])),
(66,31,.closed (.abundance (frame 1310) (some 50))),
(68,13,.closed (.levels (value 568) [(1,.abundance (frame 1311) (some 56)),(2,.abundance (frame 1312) (some 56)),(3,.count (frame 1313)),(4,.abundance (frame 1314) (some 56))]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch22 : Batch := ⟨names22,trees22,selected ids22,by decide +kernel⟩

def ids23 : List ℕ := [997,998,999,1001,1002,1005,1011,1048,1025,1050,1007,1008,1020,1013,1039,1178,1111,1116,1101,1035,916,1130,1019,1003,1032,1006,1286,1314,17,586,459,1024,1030,1037,1216,506,1103,1646,747,598,160,1210,1473,1651,182,404,409,811,153,1589,258,1377,898,1253,1060,1182,1636,1015,1595,735,708,111,1564,1519,783,536,445,1327,245,867,716,202,756,439,229,1189,945,478]
def names23 : List ℕ := certified ids23
def trees23 : List (ℕ × ℕ × Tree) := [
(68,19,.closed (.levels (value 568) [(1,.abundance (frame 1315) (some 55)),(2,.abundance (frame 1316) (some 55)),(3,.count (frame 1317)),(4,.abundance (frame 1318) (some 55))])),
(68,31,.closed (.levels (value 568) [(1,.abundance (frame 1319) (some 52)),(2,.abundance (frame 1320) (some 52)),(3,.count (frame 1321)),(4,.abundance (frame 1322) (some 52))])),
(70,13,.closed (.spent)),
(70,31,.closed (.spent)),
(72,13,.closed (.abundance (frame 1323) (some 60))),
(72,19,.closed (.abundance (frame 1324) (some 59))),
(72,31,.closed (.abundance (frame 1325) (some 56))),
(74,13,.closed (.abundance (frame 1326) (some 31))),
(74,31,.closed (.abundance (frame 1327) (some 29))),
(76,13,.closed (.levels (value 581) [(1,.count (frame 1328)),(2,.count (frame 1329)),(3,.count (frame 1330))])),
(76,19,.closed (.levels (value 581) [(0,.count (frame 1331)),(2,.count (frame 1332)),(3,.count (frame 1333))])),
(76,31,.closed (.levels (value 580) [(1,.count (frame 1334)),(2,.count (frame 1335)),(3,.count (frame 1336)),(4,.abundance (frame 1337) (some 60))])),
(78,13,.closed (.count (frame 1338))),
(78,31,.closed (.count (frame 1339))),
(80,13,.closed (.levels (value 600) [(0,.count (frame 1340)),(1,.abundance (frame 1341) (some 68)),(2,.abundance (frame 1342) (some 34)),(3,.count (frame 1343))])),
(80,19,.closed (.levels (value 105) [(2,.abundance (frame 1344) (some 67)),(3,.abundance (frame 1345) (some 67)),(4,.count (frame 1346))])),
(80,31,.closed (.levels (value 600) [(0,.count (frame 1347)),(1,.abundance (frame 1348) (some 64)),(2,.abundance (frame 1349) (some 32)),(3,.count (frame 1350))])),
(82,13,.closed (.abundance (frame 1351) (some 35))),
(82,31,.closed (.abundance (frame 1352) (some 33))),
(84,13,.closed (.abundance (frame 1353) (some 72))),
(84,19,.closed (.abundance (frame 1354) (some 71))),
(84,31,.closed (.abundance (frame 1355) (some 68))),
(86,13,.closed (.abundance (frame 1356) (some 37))),
(86,31,.closed (.abundance (frame 1357) (some 35))),
(88,13,.closed (.abundance (frame 1358) (some 38))),
(88,19,.closed (.abundance (frame 1359) (some 38))),
(88,31,.closed (.abundance (frame 1360) (some 36))),
(90,13,.closed (.count (frame 1361))),
(90,31,.closed (.count (frame 1362)))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch23 : Batch := ⟨names23,trees23,selected ids23,by decide +kernel⟩

def ids24 : List ℕ := [997,998,999,1001,1002,1005,1042,1077,1050,1007,1074,1028,1224,1020,648,1039,1178,1195,1031,1174,746,1159,460,1099,6,1215,1667,728,11,1468,1111,1475,1057,958,803,1016,54,1617,785,440,1544,1579,820,1431,1658,916,892,733,1285,336,1542,1130,1601,210,24,1289,1014]
def names24 : List ℕ := certified ids24
def trees24 : List (ℕ × ℕ × Tree) := [
(92,13,.levels (value 5) [(1,.levels (value 6) [(1,.closed (.levels (value 10) [(0,.abundance (frame 1363) (some 79)),(1,.abundance (frame 1364) (some 80)),(2,.count (frame 1365)),(3,.abundance (frame 1366) (some 80)),(4,.count (frame 1367)),(5,.count (frame 1368))])),(2,.closed (.levels (value 43) [(0,.count (frame 1369)),(1,.count (frame 1370)),(2,.count (frame 1371)),(3,.abundance (frame 1372) (some 80)),(4,.count (frame 1373))])),(3,.closed (.abundance (frame 1374) (some 80))),(4,.levels (value 56) [(0,.small (frame 1375) (some 5) 85 [(67,.closed (.count (frame 1376))),(73,.closed (.count (frame 1377)))]),(1,.closed (.abundance (frame 1378) (some 80))),(2,.closed (.count (frame 1379)))]),(5,.closed (.abundance (frame 1380) (some 80))),(6,.closed (.count (frame 1381)))]),(2,.levels (value 71) [(1,.closed (.abundance (frame 1382) (some 80))),(2,.closed (.abundance (frame 1383) (some 40))),(3,.small (frame 1384) (some 40) 66 []),(4,.closed (.abundance (frame 1385) (some 80))),(5,.small (frame 1386) (some 40) 66 [])]),(3,.closed (.abundance (frame 1387) (some 40))),(4,.closed (.levels (value 16) [(2,.abundance (frame 1388) (some 80)),(3,.count (frame 1389)),(4,.count (frame 1390)),(5,.count (frame 1391))])),(5,.closed (.levels (value 40) [(1,.count (frame 1392)),(2,.count (frame 1393)),(3,.abundance (frame 1394) (some 80)),(4,.count (frame 1395)),(5,.count (frame 1396))])),(6,.closed (.levels (value 115) [(1,.abundance (frame 1397) (some 80)),(2,.abundance (frame 1398) (some 80)),(3,.count (frame 1399)),(4,.abundance (frame 1400) (some 80)),(5,.count (frame 1401))]))])]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch24 : Batch := ⟨names24,trees24,selected ids24,by decide +kernel⟩

def ids25 : List ℕ := [997,998,999,1000,1001,1002,1005,1042,1077,1025,1050,1074,1028,1224,1020,648,1039,1178,1195,1031,1174,746,1159,460,1099,6,1215,1667,728,11,1468,1111,1475,1057,958,803,54,1617,785,1130,1601,210,24,1289,1003,1017,1032,599,1186,85,1006,1347,286,84]
def names25 : List ℕ := certified ids25
def trees25 : List (ℕ × ℕ × Tree) := [
(92,19,.closed (.levels (value 5) [(2,.levels (value 71) [(0,.levels (value 179) [(0,.abundance (frame 1402) (some 76)),(2,.count (frame 1403)),(3,.count (frame 1404)),(4,.abundance (frame 1405) (some 79)),(5,.abundance (frame 1406) (some 79)),(6,.count (frame 1407))]),(1,.count (frame 1408)),(2,.abundance (frame 1409) (some 40)),(3,.abundance (frame 1410) (some 40)),(4,.abundance (frame 1411) (some 79)),(5,.abundance (frame 1412) (some 40))]),(3,.abundance (frame 1413) (some 40)),(4,.abundance (frame 1414) (some 40)),(5,.abundance (frame 1415) (some 40)),(6,.levels (value 115) [(1,.abundance (frame 1416) (some 79)),(2,.abundance (frame 1417) (some 79)),(3,.count (frame 1418)),(4,.abundance (frame 1419) (some 79)),(5,.count (frame 1420))])])),
(92,31,.levels (value 5) [(1,.levels (value 6) [(1,.closed (.levels (value 10) [(0,.abundance (frame 1421) (some 75)),(1,.count (frame 1422)),(2,.count (frame 1423)),(3,.abundance (frame 1424) (some 76)),(4,.count (frame 1425)),(5,.count (frame 1426))])),(2,.closed (.levels (value 43) [(0,.count (frame 1427)),(1,.count (frame 1428)),(2,.count (frame 1429)),(3,.abundance (frame 1430) (some 76)),(4,.count (frame 1431))])),(3,.closed (.abundance (frame 1432) (some 76))),(4,.levels (value 56) [(0,.small (frame 1433) (some 1) 18 []),(1,.closed (.abundance (frame 1434) (some 76))),(2,.closed (.count (frame 1435)))]),(5,.closed (.abundance (frame 1436) (some 76))),(6,.closed (.count (frame 1437)))]),(2,.closed (.levels (value 71) [(0,.abundance (frame 1438) (some 75)),(1,.count (frame 1439)),(2,.abundance (frame 1440) (some 38)),(3,.abundance (frame 1441) (some 38)),(4,.abundance (frame 1442) (some 76)),(5,.abundance (frame 1443) (some 38))])),(3,.closed (.abundance (frame 1444) (some 38))),(4,.closed (.abundance (frame 1445) (some 38))),(5,.closed (.abundance (frame 1446) (some 38))),(6,.closed (.levels (value 115) [(0,.abundance (frame 1447) (some 76)),(1,.abundance (frame 1448) (some 76)),(2,.abundance (frame 1449) (some 76)),(3,.count (frame 1450)),(4,.abundance (frame 1451) (some 76)),(5,.count (frame 1452))]))]),
(94,13,.closed (.levels (value 622) [(2,.abundance (frame 1453) (some 82)),(3,.abundance (frame 1454) (some 41))]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch25 : Batch := ⟨names25,trees25,selected ids25,by decide +kernel⟩

def ids26 : List ℕ := [997,998,999,1001,1002,1005,1048,1025,1040,1050,1007,1008,1074,1028,1020,1039,1215,1082,1111,1016,440,1544,1579,820,1431,1658,916,892,733,1289,1370,225,1439,1003,1006,1036,1079,1347,1045,1083,909,563,1150,1668,948,720,1197,1060,286,84,10,82,259,168,742,602,306,1075,1309,1567,332,504,395,73,483,131,403,99,847,819,220]
def names26 : List ℕ := certified ids26
def trees26 : List (ℕ × ℕ × Tree) := [
(94,31,.closed (.levels (value 622) [(2,.abundance (frame 1455) (some 78)),(3,.abundance (frame 1456) (some 39))])),
(96,13,.closed (.levels (value 625) [(1,.count (frame 1457)),(2,.abundance (frame 1458) (some 84))])),
(96,19,.closed (.levels (value 625) [(0,.abundance (frame 1459) (some 83)),(1,.count (frame 1460)),(2,.abundance (frame 1461) (some 83))])),
(96,31,.closed (.levels (value 625) [(0,.abundance (frame 1462) (some 80)),(1,.count (frame 1463)),(2,.abundance (frame 1464) (some 80))])),
(98,13,.closed (.abundance (frame 1465) (some 86))),
(98,31,.closed (.abundance (frame 1466) (some 82))),
(100,13,.closed (.count (frame 1467))),
(100,19,.closed (.count (frame 1468))),
(100,31,.closed (.count (frame 1469))),
(102,13,.closed (.count (frame 1470))),
(102,31,.closed (.count (frame 1471))),
(104,13,.closed (.levels (value 16) [(2,.levels (value 98) [(1,.count (frame 1472)),(2,.count (frame 1473)),(3,.count (frame 1474)),(4,.abundance (frame 1475) (some 92))]),(3,.count (frame 1476)),(4,.count (frame 1477)),(5,.count (frame 1478))])),
(104,19,.closed (.levels (value 16) [(2,.levels (value 98) [(2,.count (frame 1479)),(3,.count (frame 1480)),(4,.abundance (frame 1481) (some 91))]),(3,.count (frame 1482)),(4,.count (frame 1483)),(5,.count (frame 1484))])),
(104,31,.closed (.levels (value 16) [(2,.levels (value 98) [(1,.count (frame 1485)),(2,.count (frame 1486)),(3,.count (frame 1487)),(4,.abundance (frame 1488) (some 88))]),(3,.count (frame 1489)),(4,.count (frame 1490)),(5,.count (frame 1491))])),
(106,13,.closed (.levels (value 641) [(2,.count (frame 1492)),(3,.abundance (frame 1493) (some 94))])),
(106,31,.closed (.levels (value 641) [(2,.count (frame 1494)),(3,.abundance (frame 1495) (some 90))])),
(108,13,.closed (.count (frame 1496))),
(108,19,.closed (.count (frame 1497))),
(108,31,.closed (.count (frame 1498))),
(110,13,.closed (.spent)),
(110,31,.closed (.spent)),
(112,13,.closed (.abundance (frame 1499) (some 100))),
(112,19,.closed (.abundance (frame 1500) (some 99))),
(112,31,.closed (.abundance (frame 1501) (some 96))),
(114,13,.closed (.count (frame 1502))),
(114,31,.closed (.count (frame 1503)))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch26 : Batch := ⟨names26,trees26,selected ids26,by decide +kernel⟩

def ids27 : List ℕ := [997,998,999,1001,1002,1005,1050,1074,1020,1195,958,1116,1617,785,1130,1003,1006,318,1124,1566,906,196,1175,1337,817,827,550,250,377,233,1225,570,223,188,732,312,1609]
def names27 : List ℕ := certified ids27
def trees27 : List (ℕ × ℕ × Tree) := [
(116,13,.closed (.levels (value 651) [(2,.count (frame 1504)),(3,.levels (value 5) [(1,.abundance (frame 1505) (some 104)),(2,.abundance (frame 1506) (some 104)),(3,.count (frame 1507)),(4,.count (frame 1508)),(5,.count (frame 1509)),(6,.count (frame 1510))]),(4,.levels (value 5) [(1,.abundance (frame 1511) (some 104)),(2,.abundance (frame 1512) (some 104)),(3,.count (frame 1513)),(4,.count (frame 1514)),(5,.count (frame 1515)),(6,.count (frame 1516))])])),
(116,19,.closed (.levels (value 651) [(2,.count (frame 1517)),(3,.levels (value 5) [(2,.abundance (frame 1518) (some 103)),(3,.count (frame 1519)),(4,.count (frame 1520)),(5,.count (frame 1521)),(6,.count (frame 1522))]),(4,.levels (value 5) [(2,.abundance (frame 1523) (some 103)),(3,.count (frame 1524)),(4,.count (frame 1525)),(5,.count (frame 1526)),(6,.count (frame 1527))])])),
(116,31,.closed (.levels (value 651) [(2,.count (frame 1528)),(3,.levels (value 5) [(1,.abundance (frame 1529) (some 100)),(2,.abundance (frame 1530) (some 100)),(3,.count (frame 1531)),(4,.count (frame 1532)),(5,.count (frame 1533)),(6,.count (frame 1534))]),(4,.levels (value 5) [(1,.abundance (frame 1535) (some 100)),(2,.abundance (frame 1536) (some 100)),(3,.count (frame 1537)),(4,.count (frame 1538)),(5,.count (frame 1539)),(6,.count (frame 1540))])])),
(118,13,.closed (.count (frame 1541))),
(118,31,.closed (.count (frame 1542))),
(120,13,.closed (.count (frame 1543))),
(120,19,.closed (.count (frame 1544))),
(120,31,.closed (.count (frame 1545))),
(122,13,.closed (.abundance (frame 1546) (some 110))),
(122,31,.closed (.abundance (frame 1547) (some 106))),
(124,13,.closed (.levels (value 668) [(2,.abundance (frame 1548) (some 112)),(3,.count (frame 1549)),(4,.count (frame 1550))])),
(124,19,.closed (.levels (value 668) [(2,.abundance (frame 1551) (some 111)),(3,.count (frame 1552)),(4,.count (frame 1553))])),
(124,31,.closed (.levels (value 668) [(2,.abundance (frame 1554) (some 108)),(3,.count (frame 1555)),(4,.count (frame 1556))]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch27 : Batch := ⟨names27,trees27,selected ids27,by decide +kernel⟩

def ids28 : List ℕ := [997,998,999,1001,1002,1005,1011,1048,1025,1050,1007,1008,1020,1039,1099,1057,1148,1046,788,93,1469,1101,916,1130,1003,1032,1006,424,1093,1314,218,1024,1172,909,1216,1191,1428,506,452,1066,1197,1573,303,1054,1155,1219,974,470,273,205,50,1184,934,484,127,1463,340,247,1052,503,444,346,134,750,158,172,117,396,278,280,181,1444,272,221,1515,61]
def names28 : List ℕ := certified ids28
def trees28 : List (ℕ × ℕ × Tree) := [
(126,13,.closed (.count (frame 1557))),
(126,31,.closed (.count (frame 1558))),
(128,13,.closed (.levels (value 677) [(1,.abundance (frame 1559) (some 116)),(2,.levels (value 27) [(1,.count (frame 1560)),(2,.count (frame 1561)),(3,.count (frame 1562)),(4,.count (frame 1563)),(5,.count (frame 1564)),(6,.count (frame 1565))]),(3,.levels (value 11) [(1,.abundance (frame 1566) (some 116)),(2,.abundance (frame 1567) (some 116)),(3,.count (frame 1568)),(4,.abundance (frame 1569) (some 116)),(5,.count (frame 1570)),(6,.count (frame 1571))])])),
(128,19,.closed (.levels (value 677) [(2,.abundance (frame 1572) (some 115)),(3,.abundance (frame 1573) (some 58))])),
(128,31,.closed (.levels (value 677) [(1,.abundance (frame 1574) (some 112)),(2,.abundance (frame 1575) (some 112)),(3,.abundance (frame 1576) (some 56))])),
(130,13,.closed (.count (frame 1577))),
(130,31,.closed (.count (frame 1578))),
(132,13,.closed (.count (frame 1579))),
(132,19,.closed (.count (frame 1580))),
(132,31,.closed (.count (frame 1581))),
(134,13,.closed (.abundance (frame 1582) (some 122))),
(134,31,.closed (.abundance (frame 1583) (some 118))),
(136,13,.closed (.abundance (frame 1584) (some 62))),
(136,19,.closed (.abundance (frame 1585) (some 62))),
(136,31,.closed (.abundance (frame 1586) (some 60))),
(138,13,.closed (.count (frame 1587))),
(138,31,.closed (.count (frame 1588))),
(140,13,.closed (.levels (value 402) [(0,.count (frame 1589)),(1,.count (frame 1590)),(2,.count (frame 1591)),(3,.count (frame 1592)),(4,.abundance (frame 1593) (some 128))])),
(140,19,.closed (.levels (value 402) [(0,.count (frame 1594)),(1,.count (frame 1595)),(2,.count (frame 1596)),(3,.count (frame 1597)),(4,.abundance (frame 1598) (some 127))])),
(140,31,.closed (.levels (value 402) [(0,.count (frame 1599)),(1,.count (frame 1600)),(2,.count (frame 1601)),(3,.count (frame 1602)),(4,.abundance (frame 1603) (some 124))])),
(142,13,.closed (.abundance (frame 1604) (some 130))),
(142,31,.closed (.abundance (frame 1605) (some 126))),
(144,13,.closed (.count (frame 1606))),
(144,19,.closed (.count (frame 1607))),
(144,31,.closed (.count (frame 1608))),
(146,13,.closed (.abundance (frame 1609) (some 67))),
(146,31,.closed (.abundance (frame 1610) (some 65)))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch28 : Batch := ⟨names28,trees28,selected ids28,by decide +kernel⟩

def ids29 : List ℕ := [997,998,999,1001,1002,1005,1042,1077,1050,1074,1028,1224,1020,648,1039,1178,1195,1031,1174,746,1159,460,1099,6,1215,1667,728,11,1468,1111,1475,1057,958,803,1016,54,1617,785,440,1544,1579,820,1431,1658,916,892,733,1285,336,1542,1130,1601,210,24,1289]
def names29 : List ℕ := certified ids29
def trees29 : List (ℕ × ℕ × Tree) := [
(148,13,.levels (value 5) [(1,.closed (.levels (value 6) [(1,.levels (value 10) [(0,.abundance (frame 1611) (some 135)),(1,.abundance (frame 1612) (some 136)),(2,.count (frame 1613)),(3,.abundance (frame 1614) (some 136)),(4,.count (frame 1615)),(5,.count (frame 1616))]),(2,.levels (value 43) [(0,.count (frame 1617)),(1,.count (frame 1618)),(2,.count (frame 1619)),(3,.abundance (frame 1620) (some 136)),(4,.count (frame 1621))]),(3,.abundance (frame 1622) (some 136)),(4,.levels (value 56) [(0,.abundance (frame 1623) (some 61)),(1,.abundance (frame 1624) (some 136)),(2,.count (frame 1625))]),(5,.abundance (frame 1626) (some 136)),(6,.count (frame 1627))])),(2,.levels (value 71) [(1,.closed (.abundance (frame 1628) (some 136))),(2,.closed (.abundance (frame 1629) (some 68))),(3,.small (frame 1630) (some 68) 66 []),(4,.closed (.abundance (frame 1631) (some 136))),(5,.small (frame 1632) (some 68) 66 [])]),(3,.closed (.abundance (frame 1633) (some 68))),(4,.closed (.levels (value 16) [(2,.abundance (frame 1634) (some 136)),(3,.count (frame 1389)),(4,.count (frame 1635)),(5,.count (frame 1636))])),(5,.closed (.levels (value 40) [(1,.count (frame 1637)),(2,.count (frame 1638)),(3,.abundance (frame 1639) (some 136)),(4,.count (frame 1640)),(5,.count (frame 1641))])),(6,.closed (.levels (value 115) [(1,.abundance (frame 1642) (some 136)),(2,.abundance (frame 1643) (some 136)),(3,.count (frame 1644)),(4,.abundance (frame 1645) (some 136)),(5,.count (frame 1646))]))])]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch29 : Batch := ⟨names29,trees29,selected ids29,by decide +kernel⟩

def ids30 : List ℕ := [997,998,999,1000,1001,1002,1005,1042,1077,1025,1050,1008,1074,1028,1224,1020,648,1013,1039,1178,1195,1031,1174,746,1159,460,1099,6,1215,1667,728,11,1468,1111,1475,1057,958,803,54,1617,785,1130,1601,210,24,1289,1003,1017,1032,599,1186,85,1006,1675,1189,1021,1177,1479,912,772,498,327,52]
def names30 : List ℕ := certified ids30
def trees30 : List (ℕ × ℕ × Tree) := [
(148,19,.closed (.levels (value 5) [(2,.levels (value 71) [(0,.levels (value 179) [(0,.abundance (frame 1647) (some 132)),(2,.count (frame 1648)),(3,.count (frame 1649)),(4,.abundance (frame 1650) (some 135)),(5,.abundance (frame 1651) (some 135)),(6,.count (frame 1652))]),(1,.count (frame 1653)),(2,.abundance (frame 1654) (some 68)),(3,.abundance (frame 1655) (some 68)),(4,.abundance (frame 1656) (some 135)),(5,.abundance (frame 1657) (some 68))]),(3,.abundance (frame 1658) (some 68)),(4,.abundance (frame 1659) (some 68)),(5,.abundance (frame 1660) (some 68)),(6,.levels (value 115) [(1,.abundance (frame 1661) (some 135)),(2,.abundance (frame 1662) (some 135)),(3,.count (frame 1663)),(4,.abundance (frame 1664) (some 135)),(5,.count (frame 1665))])])),
(148,31,.closed (.levels (value 5) [(1,.levels (value 6) [(1,.levels (value 10) [(0,.abundance (frame 1666) (some 131)),(1,.count (frame 1667)),(2,.count (frame 1668)),(3,.abundance (frame 1669) (some 132)),(4,.count (frame 1670)),(5,.count (frame 1671))]),(2,.levels (value 43) [(0,.count (frame 1672)),(1,.count (frame 1673)),(2,.count (frame 1674)),(3,.abundance (frame 1675) (some 132)),(4,.count (frame 1676))]),(3,.abundance (frame 1677) (some 132)),(4,.levels (value 56) [(0,.abundance (frame 1678) (some 57)),(1,.abundance (frame 1679) (some 132)),(2,.count (frame 1680))]),(5,.abundance (frame 1681) (some 132)),(6,.count (frame 1682))]),(2,.levels (value 71) [(0,.abundance (frame 1683) (some 131)),(1,.count (frame 1684)),(2,.abundance (frame 1685) (some 66)),(3,.abundance (frame 1686) (some 66)),(4,.abundance (frame 1687) (some 132)),(5,.abundance (frame 1688) (some 66))]),(3,.abundance (frame 1689) (some 66)),(4,.abundance (frame 1690) (some 66)),(5,.abundance (frame 1691) (some 66)),(6,.levels (value 115) [(0,.abundance (frame 1692) (some 132)),(1,.abundance (frame 1693) (some 132)),(2,.abundance (frame 1694) (some 132)),(3,.count (frame 1695)),(4,.abundance (frame 1696) (some 132)),(5,.count (frame 1697))])])),
(150,13,.closed (.count (frame 1698))),
(150,31,.closed (.count (frame 1699))),
(152,13,.closed (.abundance (frame 1700) (some 70)))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch30 : Batch := ⟨names30,trees30,selected ids30,by decide +kernel⟩

def ids31 : List ℕ := [997,998,999,1001,1002,1005,1048,1025,1050,1007,1008,1028,1020,1039,1251,1111,1116,916,1019,1003,1006,1492,928,1073,1675,17,586,459,1024,1045,1248,563,1150,1668,1066,674,418,763,776,1405,237,436,389,1060,52,1484,366,305,119,1061,1127,1232,1238,279,1323,109,1643,571,572,435,399,277,1557,615,291,4,1316,1153,494,231,216,57,264,72,1157,1375,725,472,3,314,51,1345,718,1065,1683,268,43,547]
def names31 : List ℕ := certified ids31
def trees31 : List (ℕ × ℕ × Tree) := [
(152,19,.closed (.abundance (frame 1701) (some 70))),
(152,31,.closed (.abundance (frame 1702) (some 68))),
(154,13,.closed (.count (frame 1703))),
(154,31,.closed (.count (frame 1704))),
(156,13,.closed (.abundance (frame 1705) (some 144))),
(156,19,.closed (.abundance (frame 1706) (some 143))),
(156,31,.closed (.abundance (frame 1707) (some 140))),
(158,13,.levels (value 725) [(2,.closed (.levels (value 729) [(0,.count (frame 1708)),(1,.abundance (frame 1709) (some 146)),(2,.count (frame 1710)),(3,.count (frame 1711))])),(3,.closed (.count (frame 1712))),(4,.closed (.count (frame 1713))),(5,.small (frame 1714) (some 73) 66 [])]),
(158,31,.closed (.levels (value 725) [(2,.abundance (frame 1715) (some 71)),(3,.count (frame 1716)),(4,.count (frame 1717)),(5,.abundance (frame 1718) (some 71))])),
(160,13,.closed (.abundance (frame 1719) (some 74))),
(160,19,.closed (.abundance (frame 1720) (some 74))),
(160,31,.closed (.abundance (frame 1721) (some 72))),
(162,13,.closed (.count (frame 1722))),
(162,31,.closed (.count (frame 1723))),
(164,13,.closed (.levels (value 748) [(0,.count (frame 1724)),(1,.abundance (frame 1725) (some 152)),(2,.count (frame 1726)),(3,.count (frame 1727))])),
(164,19,.closed (.levels (value 748) [(0,.count (frame 1728)),(2,.count (frame 1729)),(3,.count (frame 1730))])),
(164,31,.closed (.levels (value 748) [(0,.count (frame 1731)),(1,.abundance (frame 1732) (some 148)),(2,.count (frame 1733)),(3,.count (frame 1734))])),
(166,13,.closed (.abundance (frame 1735) (some 154))),
(166,31,.closed (.abundance (frame 1736) (some 150))),
(168,13,.closed (.count (frame 1737))),
(168,19,.closed (.count (frame 1738))),
(168,31,.closed (.count (frame 1739))),
(170,13,.closed (.count (frame 1740))),
(170,31,.closed (.count (frame 1741))),
(172,13,.closed (.levels (value 767) [(2,.abundance (frame 1742) (some 160)),(3,.abundance (frame 1743) (some 160))])),
(172,19,.closed (.levels (value 766) [(0,.count (frame 1744)),(2,.count (frame 1745)),(3,.abundance (frame 1746) (some 159))])),
(172,31,.closed (.levels (value 767) [(2,.abundance (frame 1747) (some 156)),(3,.abundance (frame 1748) (some 156))])),
(174,13,.closed (.count (frame 1749))),
(174,31,.closed (.count (frame 1750))),
(176,13,.closed (.levels (value 105) [(1,.abundance (frame 1751) (some 164)),(2,.abundance (frame 1752) (some 164)),(3,.abundance (frame 1753) (some 164)),(4,.count (frame 1754))]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch31 : Batch := ⟨names31,trees31,selected ids31,by decide +kernel⟩

def ids32 : List ℕ := [997,998,999,1001,1002,1005,1011,1048,1025,1050,1007,1008,1020,1039,1215,1251,1111,1016,916,1130,1164,1003,1032,1186,1146,1006,1079,1492,928,1073,17,586,459,1024,1045,1083,909,1216,506,1167,1066,948,720,318,321,1421,751,775,115,1499,737,582,1129,747,160,547,731,476,1233,1539,368,209,15,1388,36,19,228,18,1069,65,0,328,262,77,946,13,29,1072,1351,1385,1430,310,276,227,146,1457,774,636,376,199,101,959,758,179,145,1659,425,1134,295,169,106,1480,491,200,64]
def names32 : List ℕ := certified ids32
def trees32 : List (ℕ × ℕ × Tree) := [
(176,19,.closed (.levels (value 105) [(2,.abundance (frame 1755) (some 163)),(3,.abundance (frame 1756) (some 163)),(4,.count (frame 1757))])),
(176,31,.closed (.levels (value 105) [(1,.abundance (frame 1758) (some 160)),(2,.abundance (frame 1759) (some 160)),(3,.abundance (frame 1760) (some 160)),(4,.count (frame 1761))])),
(178,13,.levels (value 146) [(1,.closed (.levels (value 781) [(1,.count (frame 1762)),(2,.count (frame 1763)),(3,.count (frame 1764)),(4,.count (frame 1765))])),(2,.closed (.count (frame 1766))),(3,.small (frame 1767) (some 83) 66 []),(4,.closed (.count (frame 1768))),(5,.closed (.abundance (frame 1769) (some 166)))]),
(178,31,.closed (.levels (value 146) [(1,.abundance (frame 1770) (some 81)),(2,.count (frame 1771)),(3,.abundance (frame 1772) (some 81)),(4,.count (frame 1773)),(5,.abundance (frame 1774) (some 162))])),
(180,13,.closed (.count (frame 1775))),
(180,19,.closed (.count (frame 1776))),
(180,31,.closed (.count (frame 1777))),
(182,13,.closed (.count (frame 1778))),
(182,31,.closed (.count (frame 1779))),
(184,13,.closed (.abundance (frame 1780) (some 86))),
(184,19,.closed (.abundance (frame 1781) (some 86))),
(184,31,.closed (.abundance (frame 1782) (some 84))),
(186,13,.closed (.count (frame 1783))),
(186,31,.closed (.count (frame 1784))),
(188,13,.closed (.abundance (frame 1785) (some 176))),
(188,19,.closed (.abundance (frame 1786) (some 175))),
(188,31,.closed (.abundance (frame 1787) (some 172))),
(190,13,.closed (.count (frame 1788))),
(190,31,.closed (.count (frame 1789))),
(192,13,.closed (.levels (value 545) [(2,.count (frame 1790)),(3,.abundance (frame 1791) (some 180))])),
(192,19,.closed (.levels (value 545) [(1,.count (frame 1792)),(2,.count (frame 1793)),(3,.abundance (frame 1794) (some 179))])),
(192,31,.closed (.levels (value 545) [(1,.count (frame 1795)),(2,.count (frame 1796)),(3,.abundance (frame 1797) (some 176))])),
(194,13,.closed (.count (frame 1798))),
(194,31,.closed (.count (frame 1799))),
(196,13,.closed (.count (frame 1800))),
(196,19,.closed (.count (frame 1801))),
(196,31,.closed (.count (frame 1802))),
(198,13,.closed (.count (frame 1803))),
(198,31,.closed (.count (frame 1804))),
(200,13,.closed (.count (frame 1805))),
(200,19,.closed (.count (frame 1806))),
(200,31,.closed (.count (frame 1807))),
(202,13,.closed (.abundance (frame 1808) (some 190))),
(202,31,.closed (.abundance (frame 1809) (some 186))),
(204,13,.closed (.count (frame 1810))),
(204,19,.closed (.count (frame 1811)))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch32 : Batch := ⟨names32,trees32,selected ids32,by decide +kernel⟩

def ids33 : List ℕ := [997,998,999,1001,1002,1005,1011,1048,1077,1025,1050,1007,1008,1028,1020,1013,1039,1178,1082,1465,1111,1116,1101,916,1130,1019,1239,1420,1522,1003,1032,1146,1006,1093,1314,1079,1024,1030,1528,1525,909,1141,1216,567,563,166,1584,1150,1668,1066,1197,1573,303,1054,1155,1219,974,1103,1499,747,160,182,404,409,811,153,1060,1182,1636,1189,1480,491,200,64,956,512,386,16,679,257,263,150,21,517,449,207,67,364,338,100,670,178,152,407,317,1425,352,118,28,829,810,307,137,74,1312,334,319,1486,904,794,593,1433,156,1679,1293,856,294,1084,1435,502,369,290,1485,487,1627,744,195,14,1535,895,359,1269,1508,963,668,104]
def names33 : List ℕ := certified ids33
def trees33 : List (ℕ × ℕ × Tree) := [
(204,31,.closed (.count (frame 1812))),
(206,13,.closed (.abundance (frame 1813) (some 194))),
(206,31,.closed (.abundance (frame 1814) (some 190))),
(208,13,.closed (.count (frame 1815))),
(208,19,.closed (.count (frame 1816))),
(208,31,.closed (.count (frame 1817))),
(210,13,.closed (.count (frame 1818))),
(210,31,.closed (.count (frame 1819))),
(212,13,.closed (.levels (value 858) [(0,.abundance (frame 1820) (some 200)),(1,.count (frame 1821)),(2,.abundance (frame 1822) (some 200)),(3,.count (frame 1823)),(4,.count (frame 1824))])),
(212,19,.closed (.levels (value 858) [(0,.abundance (frame 1825) (some 199)),(2,.abundance (frame 1826) (some 199)),(3,.count (frame 1827)),(4,.count (frame 1828))])),
(212,31,.closed (.levels (value 858) [(0,.abundance (frame 1829) (some 196)),(1,.count (frame 1830)),(2,.abundance (frame 1831) (some 196)),(3,.count (frame 1832)),(4,.count (frame 1833))])),
(214,13,.closed (.abundance (frame 1834) (some 202))),
(214,31,.closed (.abundance (frame 1835) (some 198))),
(216,13,.closed (.count (frame 1836))),
(216,19,.closed (.count (frame 1837))),
(216,31,.closed (.count (frame 1838))),
(218,13,.closed (.abundance (frame 1839) (some 206))),
(218,31,.closed (.abundance (frame 1840) (some 202))),
(220,13,.closed (.count (frame 1841))),
(220,19,.closed (.count (frame 1842))),
(220,31,.closed (.count (frame 1843))),
(222,13,.closed (.count (frame 1844))),
(222,31,.closed (.count (frame 1845))),
(224,13,.closed (.levels (value 416) [(0,.abundance (frame 1846) (some 212)),(1,.abundance (frame 1847) (some 212)),(2,.count (frame 1848)),(3,.count (frame 1849)),(4,.count (frame 1850))])),
(224,19,.closed (.abundance (frame 1851) (some 106))),
(224,31,.closed (.abundance (frame 1852) (some 104))),
(226,13,.closed (.levels (value 887) [(1,.count (frame 1853)),(2,.count (frame 1854)),(3,.count (frame 1855)),(4,.count (frame 1856))])),
(226,31,.closed (.abundance (frame 1857) (some 105))),
(228,13,.closed (.count (frame 1858))),
(228,19,.closed (.count (frame 1859))),
(228,31,.closed (.count (frame 1860))),
(230,13,.closed (.count (frame 1861))),
(230,31,.closed (.count (frame 1862))),
(232,13,.closed (.count (frame 1863))),
(232,19,.closed (.count (frame 1864))),
(232,31,.closed (.count (frame 1865))),
(234,13,.closed (.count (frame 1866))),
(234,31,.closed (.count (frame 1867))),
(236,13,.closed (.count (frame 1868))),
(236,19,.closed (.count (frame 1869))),
(236,31,.closed (.count (frame 1870))),
(238,13,.closed (.count (frame 1871)))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch33 : Batch := ⟨names33,trees33,selected ids33,by decide +kernel⟩

def ids34 : List ℕ := [997,998,999,1001,1002,1005,1048,1025,1050,1008,1028,1020,1039,1215,1251,440,1544,1579,820,1431,1658,916,892,733,1151,1003,1006,1079,1073,1630,1092,506,1150,1668,948,470,1499,708,111,1519,783,536,445,1327,245,1021,1479,772,1269,1508,963,668,104,1641,1328,858,271,1303,361,80,1456,1678,862,574,1154,596,414,1616,1670,421,443,159,133]
def names34 : List ℕ := certified ids34
def trees34 : List (ℕ × ℕ × Tree) := [
(238,31,.closed (.count (frame 1872))),
(240,13,.closed (.count (frame 1873))),
(240,19,.closed (.count (frame 1874))),
(240,31,.closed (.count (frame 1875))),
(242,13,.closed (.count (frame 1876))),
(242,31,.closed (.count (frame 1877))),
(244,13,.closed (.abundance (frame 1878) (some 232))),
(244,19,.closed (.abundance (frame 1879) (some 231))),
(244,31,.closed (.abundance (frame 1880) (some 228))),
(246,13,.closed (.count (frame 1881))),
(246,31,.closed (.count (frame 1882))),
(248,13,.closed (.levels (value 16) [(2,.abundance (frame 1883) (some 236)),(3,.count (frame 1884)),(4,.count (frame 1885)),(5,.count (frame 1886))])),
(248,19,.closed (.levels (value 16) [(2,.abundance (frame 1887) (some 235)),(3,.count (frame 1888)),(4,.count (frame 1889)),(5,.count (frame 1890))])),
(248,31,.closed (.levels (value 16) [(2,.abundance (frame 1891) (some 232)),(3,.count (frame 1892)),(4,.count (frame 1893)),(5,.count (frame 1894))])),
(250,13,.closed (.count (frame 1895))),
(250,31,.closed (.count (frame 1896))),
(252,13,.closed (.count (frame 1897))),
(252,19,.closed (.count (frame 1898))),
(252,31,.closed (.count (frame 1899))),
(254,13,.closed (.count (frame 1900))),
(254,31,.closed (.count (frame 1901)))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch34 : Batch := ⟨names34,trees34,selected ids34,by decide +kernel⟩

def ids35 : List ℕ := [997,998,999,1000,1001,1002,1005,1050,1007,1013,1462,559,1039,1578,1195,958,1016,1617,785,1130,1439,1003,1017,1014,1024,1037,1026,69,1022,1004,1068]
def names35 : List ℕ := certified ids35
def trees35 : List (ℕ × ℕ × Tree) := [
(256,13,.levels (value 946) [(1,.small (frame 1902) (some 82) 131 [(67,.closed (.levels (value 5) [(2,.count (frame 1903)),(3,.count (frame 1904)),(4,.count (frame 1905)),(5,.count (frame 1906)),(6,.count (frame 1907))])),(73,.closed (.abundance (frame 1908) (some 244))),(103,.small (frame 1909) (some 121) 179 [(67,.closed (.excess)),(73,.closed (.excess)),(121,.closed (.excess)),(127,.closed (.excess)),(151,.closed (.excess)),(157,.closed (.excess)),(163,.closed (.excess))]),(121,.closed (.abundance (frame 1910) (some 244))),(127,.small (frame 1911) (some 119) 135 [(67,.closed (.excess)),(73,.closed (.excess)),(103,.closed (.excess)),(121,.closed (.excess))])]),(2,.closed (.count (frame 1912))),(3,.small (frame 1913) (some 82) 131 [(67,.closed (.levels (value 5) [(1,.count (frame 1914)),(2,.count (frame 1915)),(3,.count (frame 1916)),(4,.count (frame 1917)),(5,.count (frame 1918)),(6,.count (frame 1919))])),(73,.closed (.abundance (frame 1920) (some 244))),(79,.small (frame 1921) (some 121) 373 [(67,.closed (.excess)),(73,.closed (.excess)),(103,.closed (.excess)),(121,.closed (.excess)),(127,.closed (.excess)),(151,.closed (.excess)),(157,.closed (.excess)),(163,.closed (.excess)),(193,.closed (.excess)),(211,.closed (.excess)),(241,.closed (.excess)),(271,.closed (.excess)),(277,.closed (.excess)),(283,.closed (.excess)),(313,.closed (.excess)),(331,.closed (.excess)),(361,.closed (.count (frame 1922))),(367,.closed (.count (frame 1923)))]),(103,.small (frame 1924) (some 121) 179 [(67,.closed (.excess)),(73,.closed (.excess)),(79,.closed (.excess)),(109,.closed (.excess)),(121,.closed (.excess)),(127,.closed (.excess)),(151,.closed (.excess)),(157,.closed (.excess)),(163,.closed (.excess))]),(109,.closed (.levels (value 3) [(1,.count (frame 1925)),(2,.count (frame 1926)),(3,.count (frame 1927)),(4,.count (frame 1928)),(5,.count (frame 1929)),(6,.count (frame 1930)),(7,.count (frame 1931))])),(121,.closed (.abundance (frame 1932) (some 244))),(127,.small (frame 1933) (some 119) 135 [(67,.closed (.excess)),(73,.closed (.excess)),(79,.closed (.excess)),(103,.closed (.excess)),(109,.closed (.excess)),(121,.closed (.excess))])])])]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch35 : Batch := ⟨names35,trees35,selected ids35,by decide +kernel⟩

def ids36 : List ℕ := [997,998,999,1000,1001,1002,1005,1025,1050,1007,1008,1020,1013,1039,1016,1116,1035,1439,1003,1017,1032,1006,1252,1024,1037,1095,1045,1083,909,720,674,418,763,776,867,716,202,756,439,229,1189,945,478,69,1009,1594,971,55,960,554,345,238,415,351,347,193,5,40,1214,129,62,882,98,973,931,89,59]
def names36 : List ℕ := certified ids36
def trees36 : List (ℕ × ℕ × Tree) := [
(256,19,.levels (value 946) [(2,.closed (.count (frame 1934))),(3,.small (frame 1935) (some 81) 53 [(31,.small (frame 1936) (some 120) 158 [(37,.closed (.excess)),(43,.closed (.excess)),(61,.closed (.excess)),(67,.closed (.excess)),(73,.closed (.excess)),(103,.closed (.excess)),(121,.closed (.excess)),(127,.closed (.excess)),(151,.closed (.excess)),(157,.closed (.count (frame 1937)))]),(37,.small (frame 1938) (some 122) 88 [(31,.closed (.excess)),(43,.closed (.excess)),(61,.closed (.excess)),(67,.closed (.excess)),(73,.closed (.excess))]),(43,.closed (.abundance (frame 1939) (some 242)))])]),
(256,31,.levels (value 946) [(1,.small (frame 1940) (some 80) 35 []),(2,.closed (.count (frame 1941))),(3,.small (frame 1942) (some 80) 35 [(19,.small (frame 1936) (some 120) 158 [(37,.closed (.excess)),(43,.closed (.excess)),(61,.closed (.excess)),(67,.closed (.excess)),(73,.closed (.excess)),(103,.closed (.excess)),(121,.closed (.excess)),(127,.closed (.excess)),(151,.closed (.excess)),(157,.closed (.count (frame 1937)))])])]),
(258,13,.closed (.count (frame 1943))),
(258,31,.closed (.count (frame 1944))),
(260,13,.closed (.count (frame 1945))),
(260,19,.closed (.count (frame 1946))),
(260,31,.closed (.count (frame 1947))),
(262,13,.closed (.count (frame 1948))),
(262,31,.closed (.count (frame 1949))),
(264,13,.closed (.count (frame 1950))),
(264,19,.closed (.count (frame 1951))),
(264,31,.closed (.count (frame 1952))),
(266,13,.closed (.count (frame 1953))),
(266,31,.closed (.count (frame 1954))),
(268,13,.closed (.levels (value 973) [(1,.abundance (frame 1955) (some 256)),(2,.count (frame 1956)),(3,.count (frame 1957))])),
(268,19,.closed (.levels (value 973) [(1,.abundance (frame 1958) (some 255)),(2,.count (frame 1959)),(3,.count (frame 1960))])),
(268,31,.closed (.levels (value 973) [(1,.abundance (frame 1961) (some 252)),(2,.count (frame 1962)),(3,.count (frame 1963))])),
(270,13,.closed (.count (frame 1964))),
(270,31,.closed (.count (frame 1965)))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch36 : Batch := ⟨names36,trees36,selected ids36,by decide +kernel⟩

def ids37 : List ℕ := [997,998,999,1001,1002,1005,1011,1048,1077,1050,1007,1008,1020,1013,1039,1195,746,1667,728,1251,11,1111,1475,1057,958,803,54,1617,785,916,1130,1097,1003,1032,1006,1492,928,1073,1347,17,586,459,1260,1216,563,1171,1150,1066,318,1405,237,436,389,286,84,10,1293,1415,787,90,1168,1606,612,255,183,141,1378,727,707,1422,624,458,214,614,430,1661,681,569,526,35,1331,666,1602,823,217,34]
def names37 : List ℕ := certified ids37
def trees37 : List (ℕ × ℕ × Tree) := [
(272,13,.closed (.levels (value 105) [(1,.count (frame 1966)),(2,.count (frame 1967)),(3,.count (frame 1968)),(4,.count (frame 1969))])),
(272,19,.closed (.abundance (frame 1970) (some 130))),
(272,31,.closed (.abundance (frame 1971) (some 128))),
(274,13,.closed (.levels (value 986) [(1,.abundance (frame 1972) (some 262)),(2,.count (frame 1973)),(3,.count (frame 1974))])),
(274,31,.closed (.abundance (frame 1975) (some 129))),
(276,13,.closed (.abundance (frame 1976) (some 264))),
(276,19,.closed (.abundance (frame 1977) (some 263))),
(276,31,.closed (.abundance (frame 1978) (some 260))),
(278,13,.closed (.count (frame 1979))),
(278,31,.closed (.count (frame 1980))),
(280,13,.closed (.count (frame 1981))),
(280,19,.closed (.count (frame 1982))),
(280,31,.closed (.count (frame 1983))),
(282,13,.closed (.count (frame 1984))),
(282,31,.closed (.count (frame 1985))),
(284,13,.closed (.levels (value 1008) [(1,.count (frame 1986)),(2,.count (frame 1987)),(3,.count (frame 1988)),(4,.abundance (frame 1989) (some 272))])),
(284,19,.closed (.levels (value 1008) [(2,.count (frame 1990)),(3,.count (frame 1991)),(4,.abundance (frame 1992) (some 271))])),
(284,31,.closed (.levels (value 1008) [(1,.count (frame 1993)),(2,.count (frame 1994)),(3,.count (frame 1995)),(4,.abundance (frame 1996) (some 268))])),
(286,13,.closed (.count (frame 1997))),
(286,31,.closed (.count (frame 1998))),
(288,13,.closed (.count (frame 1999))),
(288,19,.closed (.count (frame 2000))),
(288,31,.closed (.count (frame 2001))),
(290,13,.closed (.count (frame 2002))),
(290,31,.closed (.count (frame 2003))),
(292,13,.closed (.levels (value 5) [(1,.levels (value 6) [(1,.abundance (frame 2004) (some 280)),(2,.abundance (frame 2005) (some 280)),(3,.count (frame 2006)),(4,.abundance (frame 2007) (some 280)),(5,.count (frame 2008)),(6,.count (frame 2009))]),(2,.levels (value 71) [(1,.count (frame 2010)),(2,.abundance (frame 2011) (some 280)),(3,.abundance (frame 2012) (some 280)),(4,.count (frame 2013)),(5,.abundance (frame 2014) (some 280))]),(3,.abundance (frame 2015) (some 280)),(4,.abundance (frame 2016) (some 280)),(5,.abundance (frame 2017) (some 280)),(6,.abundance (frame 2018) (some 280))]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch37 : Batch := ⟨names37,trees37,selected ids37,by decide +kernel⟩

def ids38 : List ℕ := [997,998,999,1000,1001,1002,1005,1048,1077,1025,1040,1050,1007,1074,1020,1013,1039,1195,746,1215,1667,728,11,1111,1475,958,1016,1617,785,440,1544,1579,820,1431,1658,916,892,733,1130,1003,1006,1014,1026,909,1197,1573,321,259,168,742,602,306,1232,1022,723,891,253,144,289,213,123,60,45]
def names38 : List ℕ := certified ids38
def trees38 : List (ℕ × ℕ × Tree) := [
(292,19,.closed (.levels (value 5) [(2,.abundance (frame 2019) (some 140)),(3,.abundance (frame 2020) (some 279)),(4,.abundance (frame 2021) (some 279)),(5,.abundance (frame 2022) (some 279)),(6,.abundance (frame 2023) (some 279))])),
(292,31,.closed (.levels (value 5) [(1,.levels (value 6) [(1,.abundance (frame 2024) (some 276)),(2,.abundance (frame 2025) (some 276)),(3,.count (frame 2026)),(4,.abundance (frame 2027) (some 276)),(5,.count (frame 2028)),(6,.count (frame 2029))]),(2,.abundance (frame 2030) (some 138)),(3,.abundance (frame 2031) (some 276)),(4,.abundance (frame 2032) (some 276)),(5,.abundance (frame 2033) (some 276)),(6,.abundance (frame 2034) (some 276))])),
(294,13,.closed (.count (frame 2035))),
(294,31,.closed (.count (frame 2036))),
(296,13,.closed (.levels (value 16) [(2,.abundance (frame 2037) (some 284)),(3,.count (frame 2038)),(4,.count (frame 2039)),(5,.count (frame 2040))])),
(296,19,.closed (.levels (value 16) [(2,.abundance (frame 2041) (some 283)),(3,.count (frame 2042)),(4,.count (frame 2043)),(5,.count (frame 2044))])),
(296,31,.closed (.levels (value 16) [(2,.abundance (frame 2045) (some 280)),(3,.count (frame 2046)),(4,.count (frame 2047)),(5,.count (frame 2048))])),
(298,13,.closed (.abundance (frame 2049) (some 286))),
(298,31,.closed (.abundance (frame 2050) (some 282))),
(300,13,.closed (.count (frame 2051))),
(300,19,.closed (.count (frame 2052))),
(300,31,.closed (.count (frame 2053))),
(302,13,.small (frame 2054) (some 97) 132 [(67,.closed (.levels (value 5) [(2,.count (frame 2055)),(3,.count (frame 2056)),(4,.count (frame 2057)),(5,.count (frame 2058)),(6,.count (frame 2059))])),(73,.closed (.abundance (frame 2060) (some 290))),(103,.small (frame 2061) (some 144) 183 [(67,.closed (.excess)),(73,.closed (.excess)),(121,.closed (.excess)),(127,.closed (.excess)),(151,.closed (.excess)),(157,.closed (.excess)),(163,.closed (.excess))]),(121,.closed (.abundance (frame 2062) (some 290))),(127,.small (frame 2063) (some 142) 137 [(67,.closed (.excess)),(73,.closed (.excess)),(103,.closed (.excess)),(121,.closed (.excess))])]),
(302,31,.small (frame 2064) (some 96) 35 []),
(304,13,.closed (.count (frame 2065)))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch38 : Batch := ⟨names38,trees38,selected ids38,by decide +kernel⟩

def ids39 : List ℕ := [997,998,999,1001,1002,1005,1011,1048,1025,1050,1007,1008,1028,1020,1013,1039,1178,1195,1251,958,1116,1617,785,916,1130,1003,1186,1006,1079,1492,928,1520,1073,1024,1401,506,1115,1150,1668,1066,948,303,1054,1155,1219,974,1421,751,775,115,737,582,1189,1075,1309,1567,332,504,395,73,483,131,1009,289,213,123,60,45,1107,595,581,419,39,12,1565,240,994,853,454,293,861,300,79,1665,717,683,184,764,1637,798,779,381,246,33,1241,1318,824,734,406,204,1352,480,326,164,130,68,1113,1513,519,322,140,9,1322,1488,226,180,163,139,143,1029,1541,808]
def names39 : List ℕ := certified ids39
def trees39 : List (ℕ × ℕ × Tree) := [
(304,19,.closed (.count (frame 2066))),
(304,31,.closed (.count (frame 2067))),
(306,13,.closed (.count (frame 2068))),
(306,31,.closed (.count (frame 2069))),
(308,13,.closed (.count (frame 2070))),
(308,19,.closed (.count (frame 2071))),
(308,31,.closed (.count (frame 2072))),
(310,13,.closed (.count (frame 2073))),
(310,31,.closed (.count (frame 2074))),
(312,13,.closed (.count (frame 2075))),
(312,19,.closed (.count (frame 2076))),
(312,31,.closed (.count (frame 2077))),
(314,13,.closed (.levels (value 1061) [(1,.count (frame 2078)),(2,.count (frame 2079)),(3,.count (frame 2080))])),
(314,31,.closed (.abundance (frame 2081) (some 149))),
(316,13,.closed (.levels (value 1069) [(1,.abundance (frame 2082) (some 304)),(2,.count (frame 2083)),(3,.count (frame 2084)),(4,.count (frame 2085))])),
(316,19,.closed (.levels (value 1068) [(0,.abundance (frame 2086) (some 303)),(2,.count (frame 2087)),(3,.count (frame 2088)),(4,.count (frame 2089))])),
(316,31,.closed (.levels (value 1069) [(1,.abundance (frame 2090) (some 300)),(2,.count (frame 2091)),(3,.count (frame 2092)),(4,.count (frame 2093))])),
(318,13,.closed (.count (frame 2094))),
(318,31,.closed (.count (frame 2095))),
(320,13,.closed (.count (frame 2096))),
(320,19,.closed (.count (frame 2097))),
(320,31,.closed (.count (frame 2098))),
(322,13,.closed (.count (frame 2099))),
(322,31,.closed (.count (frame 2100))),
(324,13,.closed (.count (frame 2101))),
(324,19,.closed (.count (frame 2102))),
(324,31,.closed (.count (frame 2103))),
(326,13,.closed (.count (frame 2104))),
(326,31,.closed (.count (frame 2105))),
(328,13,.closed (.abundance (frame 2106) (some 316))),
(328,19,.closed (.abundance (frame 2107) (some 315))),
(328,31,.closed (.abundance (frame 2108) (some 312))),
(330,13,.closed (.count (frame 2109))),
(330,31,.closed (.count (frame 2110))),
(332,13,.closed (.levels (value 1118) [(0,.count (frame 2111)),(1,.count (frame 2112)),(2,.abundance (frame 2113) (some 320)),(3,.count (frame 2114)),(4,.abundance (frame 2115) (some 320)),(5,.count (frame 2116))])),
(332,19,.closed (.levels (value 5) [(2,.abundance (frame 2117) (some 319)),(3,.count (frame 2118)),(4,.count (frame 2119)),(5,.count (frame 2120)),(6,.count (frame 2121))]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch39 : Batch := ⟨names39,trees39,selected ids39,by decide +kernel⟩

def ids40 : List ℕ := [997,998,999,1001,1002,1005,1011,1048,1025,1050,1007,1008,1363,1020,1039,1195,1215,1082,1111,1116,440,1544,1579,820,1431,1658,916,892,733,1289,1003,1032,1006,1024,1045,1083,909,1216,1191,563,1066,720,470,747,160,403,99,847,819,220,906,1175,1337,817,827,550,250,1021,1479,772,517,449,1009,1029,1541,808,423,46,450,1117,401,197,107,538,198,1655,540,552,486,126,1441,254,176,1632,893,38,1120,652,1121,1543,979,548,431,42]
def names40 : List ℕ := certified ids40
def trees40 : List (ℕ × ℕ × Tree) := [
(332,31,.closed (.levels (value 1118) [(0,.count (frame 2122)),(1,.count (frame 2123)),(2,.abundance (frame 2124) (some 316)),(3,.count (frame 2125)),(4,.abundance (frame 2126) (some 316)),(5,.count (frame 2127))])),
(334,13,.closed (.levels (value 1127) [(2,.abundance (frame 2128) (some 322)),(3,.count (frame 2129))])),
(334,31,.closed (.abundance (frame 2130) (some 159))),
(336,13,.closed (.count (frame 2131))),
(336,19,.closed (.count (frame 2132))),
(336,31,.closed (.count (frame 2133))),
(338,13,.closed (.count (frame 2134))),
(338,31,.closed (.count (frame 2135))),
(340,13,.closed (.count (frame 2136))),
(340,19,.closed (.count (frame 2137))),
(340,31,.closed (.count (frame 2138))),
(342,13,.closed (.count (frame 2139))),
(342,31,.closed (.count (frame 2140))),
(344,13,.closed (.levels (value 16) [(2,.abundance (frame 2141) (some 332)),(3,.count (frame 2142)),(4,.count (frame 2143)),(5,.count (frame 2144))])),
(344,19,.closed (.levels (value 16) [(2,.abundance (frame 2145) (some 331)),(3,.count (frame 2146)),(4,.count (frame 2147)),(5,.count (frame 2148))])),
(344,31,.closed (.levels (value 16) [(2,.abundance (frame 2149) (some 328)),(3,.count (frame 2150)),(4,.count (frame 2151)),(5,.count (frame 2152))])),
(346,13,.closed (.levels (value 1147) [(1,.count (frame 2153)),(2,.count (frame 2154)),(3,.count (frame 2155))])),
(346,31,.closed (.abundance (frame 2156) (some 165))),
(348,13,.closed (.count (frame 2157))),
(348,19,.closed (.count (frame 2158))),
(348,31,.closed (.count (frame 2159))),
(350,13,.closed (.count (frame 2160))),
(350,31,.closed (.count (frame 2161))),
(352,13,.closed (.count (frame 2162))),
(352,19,.closed (.count (frame 2163))),
(352,31,.closed (.count (frame 2164))),
(354,13,.closed (.count (frame 2165))),
(354,31,.closed (.count (frame 2166)))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch40 : Batch := ⟨names40,trees40,selected ids40,by decide +kernel⟩

def ids41 : List ℕ := [997,998,999,1001,1002,1005,1042,1077,1050,1074,1028,1224,1020,648,1039,1178,1195,1031,1174,746,1159,460,1099,6,1215,1667,728,11,1468,1111,1475,1057,958,803,1016,54,1617,785,440,1544,1579,820,1431,1658,916,892,733,1285,336,1542,1130,1601,210,24,1289]
def names41 : List ℕ := certified ids41
def trees41 : List (ℕ × ℕ × Tree) := [
(356,13,.levels (value 5) [(1,.closed (.levels (value 6) [(1,.levels (value 10) [(0,.abundance (frame 2167) (some 343)),(1,.abundance (frame 2168) (some 344)),(2,.count (frame 2169)),(3,.abundance (frame 2170) (some 344)),(4,.count (frame 2171)),(5,.count (frame 2172))]),(2,.levels (value 43) [(0,.count (frame 2173)),(1,.count (frame 2174)),(2,.count (frame 2175)),(3,.abundance (frame 2176) (some 344)),(4,.count (frame 2177))]),(3,.abundance (frame 2178) (some 344)),(4,.levels (value 56) [(0,.abundance (frame 2179) (some 269)),(1,.abundance (frame 2180) (some 344)),(2,.count (frame 2181))]),(5,.abundance (frame 2182) (some 344)),(6,.count (frame 2183))])),(2,.levels (value 71) [(1,.closed (.abundance (frame 2184) (some 344))),(2,.closed (.abundance (frame 2185) (some 172))),(3,.small (frame 2186) (some 172) 66 []),(4,.closed (.abundance (frame 2187) (some 344))),(5,.small (frame 2188) (some 172) 66 [])]),(3,.closed (.abundance (frame 2189) (some 172))),(4,.closed (.levels (value 16) [(2,.abundance (frame 2190) (some 344)),(3,.count (frame 1389)),(4,.count (frame 2191)),(5,.count (frame 2192))])),(5,.closed (.levels (value 40) [(1,.count (frame 2193)),(2,.count (frame 2194)),(3,.abundance (frame 2195) (some 344)),(4,.count (frame 2196)),(5,.count (frame 2197))])),(6,.closed (.levels (value 115) [(1,.abundance (frame 2198) (some 344)),(2,.abundance (frame 2199) (some 344)),(3,.count (frame 2200)),(4,.abundance (frame 2201) (some 344)),(5,.count (frame 2202))]))])]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch41 : Batch := ⟨names41,trees41,selected ids41,by decide +kernel⟩

def ids42 : List ℕ := [997,998,999,1000,1001,1002,1005,1042,1077,1025,1050,1074,1028,1224,1020,648,1039,1178,1195,1031,1174,746,1159,460,1099,6,1215,1667,728,11,1468,1111,1475,1057,958,803,54,1116,1101,1617,785,1130,1601,210,24,1289,1003,1017,1032,599,1186,85,1006,318,182,377,233,481,331,522]
def names42 : List ℕ := certified ids42
def trees42 : List (ℕ × ℕ × Tree) := [
(356,19,.closed (.levels (value 5) [(2,.levels (value 71) [(0,.levels (value 179) [(0,.abundance (frame 2203) (some 340)),(2,.count (frame 2204)),(3,.count (frame 2205)),(4,.abundance (frame 2206) (some 343)),(5,.abundance (frame 2207) (some 343)),(6,.count (frame 2208))]),(1,.count (frame 2209)),(2,.abundance (frame 2210) (some 172)),(3,.abundance (frame 2211) (some 172)),(4,.abundance (frame 2212) (some 343)),(5,.abundance (frame 2213) (some 172))]),(3,.abundance (frame 2214) (some 172)),(4,.abundance (frame 2215) (some 172)),(5,.abundance (frame 2216) (some 172)),(6,.levels (value 115) [(1,.abundance (frame 2217) (some 343)),(2,.abundance (frame 2218) (some 343)),(3,.count (frame 2219)),(4,.abundance (frame 2220) (some 343)),(5,.count (frame 2221))])])),
(356,31,.closed (.levels (value 5) [(1,.levels (value 6) [(1,.levels (value 10) [(0,.abundance (frame 2222) (some 339)),(1,.count (frame 2223)),(2,.count (frame 2224)),(3,.abundance (frame 2225) (some 340)),(4,.count (frame 2226)),(5,.count (frame 2227))]),(2,.levels (value 43) [(0,.count (frame 2228)),(1,.count (frame 2229)),(2,.count (frame 2230)),(3,.abundance (frame 2231) (some 340)),(4,.count (frame 2232))]),(3,.abundance (frame 2233) (some 340)),(4,.levels (value 56) [(0,.abundance (frame 2234) (some 265)),(1,.abundance (frame 2235) (some 340)),(2,.count (frame 2236))]),(5,.abundance (frame 2237) (some 340)),(6,.count (frame 2238))]),(2,.levels (value 71) [(0,.abundance (frame 2239) (some 339)),(1,.count (frame 2240)),(2,.abundance (frame 2241) (some 170)),(3,.abundance (frame 2242) (some 170)),(4,.abundance (frame 2243) (some 340)),(5,.abundance (frame 2244) (some 170))]),(3,.abundance (frame 2245) (some 170)),(4,.abundance (frame 2246) (some 170)),(5,.abundance (frame 2247) (some 170)),(6,.levels (value 115) [(0,.abundance (frame 2248) (some 340)),(1,.abundance (frame 2249) (some 340)),(2,.abundance (frame 2250) (some 340)),(3,.count (frame 2251)),(4,.abundance (frame 2252) (some 340)),(5,.count (frame 2253))])])),
(358,13,.closed (.abundance (frame 2254) (some 346))),
(358,31,.closed (.abundance (frame 2255) (some 342))),
(360,13,.closed (.count (frame 2256)))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch42 : Batch := ⟨names42,trees42,selected ids42,by decide +kernel⟩

def ids43 : List ℕ := [997,998,999,1001,1002,1005,1011,1048,1025,1050,1007,1008,1028,1020,1039,1178,1195,1251,958,1116,1101,1617,785,916,1130,1019,1003,1006,1073,1024,1030,1128,909,1206,506,1150,1668,318,1197,1573,1124,674,418,763,776,1103,182,404,409,811,153,1060,377,233,1225,570,223,188,732,312,273,205,50,522,1506,155,91,76,105,545,165,142,41,121,477,392,333,78,25,1685,44,1408,391,265,203,47,566,575,1348,474,283,124,1131,1311,812,7,475]
def names43 : List ℕ := certified ids43
def trees43 : List (ℕ × ℕ × Tree) := [
(360,19,.closed (.count (frame 2257))),
(360,31,.closed (.count (frame 2258))),
(362,13,.closed (.count (frame 2259))),
(362,31,.closed (.count (frame 2260))),
(364,13,.closed (.count (frame 2261))),
(364,19,.closed (.count (frame 2262))),
(364,31,.closed (.count (frame 2263))),
(366,13,.closed (.count (frame 2264))),
(366,31,.closed (.count (frame 2265))),
(368,13,.closed (.levels (value 1187) [(2,.count (frame 2266)),(3,.count (frame 2267))])),
(368,19,.closed (.abundance (frame 2268) (some 178))),
(368,31,.closed (.abundance (frame 2269) (some 176))),
(370,13,.closed (.count (frame 2270))),
(370,31,.closed (.count (frame 2271))),
(372,13,.closed (.count (frame 2272))),
(372,19,.closed (.count (frame 2273))),
(372,31,.closed (.count (frame 2274))),
(374,13,.closed (.count (frame 2275))),
(374,31,.closed (.count (frame 2276))),
(376,13,.closed (.count (frame 2277))),
(376,19,.closed (.count (frame 2278))),
(376,31,.closed (.count (frame 2279))),
(378,13,.closed (.count (frame 2280))),
(378,31,.closed (.count (frame 2281))),
(380,13,.closed (.count (frame 2282))),
(380,19,.closed (.count (frame 2283))),
(380,31,.closed (.count (frame 2284))),
(382,13,.closed (.count (frame 2285))),
(382,31,.closed (.count (frame 2286))),
(384,13,.closed (.levels (value 677) [(1,.count (frame 2287)),(2,.count (frame 2288)),(3,.count (frame 2289))])),
(384,19,.closed (.abundance (frame 2290) (some 186))),
(384,31,.closed (.abundance (frame 2291) (some 184))),
(386,13,.closed (.count (frame 2292))),
(386,31,.closed (.count (frame 2293))),
(388,13,.closed (.levels (value 1227) [(1,.abundance (frame 2294) (some 376)),(2,.count (frame 2295)),(3,.abundance (frame 2296) (some 376)),(4,.levels (value 5) [(1,.abundance (frame 2297) (some 376)),(2,.abundance (frame 2298) (some 376)),(3,.count (frame 2299)),(4,.count (frame 2300)),(5,.count (frame 2301)),(6,.count (frame 2302))])])),
(388,19,.closed (.levels (value 1227) [(1,.abundance (frame 2303) (some 375)),(2,.count (frame 2304)),(3,.abundance (frame 2305) (some 375)),(4,.levels (value 5) [(2,.abundance (frame 2306) (some 375)),(3,.count (frame 2307)),(4,.count (frame 2308)),(5,.count (frame 2309)),(6,.count (frame 2310))])]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch43 : Batch := ⟨names43,trees43,selected ids43,by decide +kernel⟩

def ids44 : List ℕ := [997,998,999,1001,1002,1005,1011,1048,1077,1050,1008,1020,1013,1039,1195,746,1667,728,11,1324,1111,1475,1057,958,803,54,1617,785,916,1130,1019,1638,1003,1032,1006,1093,1314,1079,1315,1216,1317,1150,1066,948,303,1405,237,1060,1182,1636,708,111,1189,934,484,127,1463,340,247,1052,503,444,346,134,475,1266,713,356,37,932,869,765,1387,938,371,208,222,1133,537,122,32,1526,849,791,408,239,211]
def names44 : List ℕ := certified ids44
def trees44 : List (ℕ × ℕ × Tree) := [
(388,31,.closed (.levels (value 1227) [(1,.abundance (frame 2311) (some 372)),(2,.count (frame 2312)),(3,.abundance (frame 2313) (some 372)),(4,.levels (value 5) [(1,.abundance (frame 2314) (some 372)),(2,.abundance (frame 2315) (some 372)),(3,.count (frame 2316)),(4,.count (frame 2317)),(5,.count (frame 2318)),(6,.count (frame 2319))])])),
(390,13,.closed (.count (frame 2320))),
(390,31,.closed (.count (frame 2321))),
(392,13,.closed (.count (frame 2322))),
(392,19,.closed (.count (frame 2323))),
(392,31,.closed (.count (frame 2324))),
(394,13,.closed (.count (frame 2325))),
(394,31,.closed (.count (frame 2326))),
(396,13,.closed (.count (frame 2327))),
(396,19,.closed (.count (frame 2328))),
(396,31,.closed (.count (frame 2329))),
(398,13,.closed (.levels (value 1247) [(2,.count (frame 2330)),(3,.abundance (frame 2331) (some 386)),(4,.count (frame 2332)),(5,.count (frame 2333))])),
(398,31,.closed (.abundance (frame 2334) (some 191))),
(400,13,.closed (.count (frame 2335))),
(400,19,.closed (.count (frame 2336))),
(400,31,.closed (.count (frame 2337))),
(402,13,.closed (.count (frame 2338))),
(402,31,.closed (.count (frame 2339))),
(404,13,.closed (.levels (value 5) [(1,.levels (value 6) [(1,.abundance (frame 2340) (some 392)),(2,.abundance (frame 2341) (some 392)),(3,.count (frame 2342)),(4,.abundance (frame 2343) (some 392)),(5,.count (frame 2344)),(6,.count (frame 2345))]),(2,.levels (value 71) [(1,.count (frame 2346)),(2,.abundance (frame 2347) (some 392)),(3,.abundance (frame 2348) (some 392)),(4,.count (frame 2349)),(5,.abundance (frame 2350) (some 392))]),(3,.abundance (frame 2351) (some 392)),(4,.abundance (frame 2352) (some 392)),(5,.abundance (frame 2353) (some 392)),(6,.abundance (frame 2354) (some 392))])),
(404,19,.closed (.levels (value 5) [(2,.abundance (frame 2355) (some 196)),(3,.abundance (frame 2356) (some 391)),(4,.abundance (frame 2357) (some 391)),(5,.abundance (frame 2358) (some 391)),(6,.abundance (frame 2359) (some 391))]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch44 : Batch := ⟨names44,trees44,selected ids44,by decide +kernel⟩

def ids45 : List ℕ := [997,998,999,1001,1002,1005,1048,1077,1025,1050,1007,1008,1224,1020,1039,1195,746,1099,1215,1667,728,1251,11,1111,1475,958,1116,1035,1617,785,440,1544,1579,820,1431,1658,916,892,733,1130,1003,1006,1492,928,1073,1024,1172,1037,1045,1083,909,506,563,720,1054,1155,1219,974,470,1138,436,389,321,1421,751,1519,783,536,445,1327,245,867,716,202,750,158,172,117,396,278,280,181,1444,272,221,1323,1293,135,1135,416,114,53,23,711,703,490,113,86,1610,738,671,561,266,542,298,1447,342,132,58,31,843,646,358,1538,433,147,1281,1140,789,770,658,515,274,148,580,493,845,749,630,320,95,71,116,980]
def names45 : List ℕ := certified ids45
def trees45 : List (ℕ × ℕ × Tree) := [
(404,31,.closed (.levels (value 5) [(1,.levels (value 6) [(1,.abundance (frame 2360) (some 388)),(2,.abundance (frame 2361) (some 388)),(3,.count (frame 2362)),(4,.abundance (frame 2363) (some 388)),(5,.count (frame 2364)),(6,.count (frame 2365))]),(2,.abundance (frame 2366) (some 194)),(3,.abundance (frame 2367) (some 388)),(4,.abundance (frame 2368) (some 388)),(5,.abundance (frame 2369) (some 388)),(6,.abundance (frame 2370) (some 388))])),
(406,13,.closed (.count (frame 2371))),
(406,31,.closed (.count (frame 2372))),
(408,13,.closed (.count (frame 2373))),
(408,19,.closed (.count (frame 2374))),
(408,31,.closed (.count (frame 2375))),
(410,13,.closed (.count (frame 2376))),
(410,31,.closed (.count (frame 2377))),
(412,13,.closed (.count (frame 2378))),
(412,19,.closed (.count (frame 2379))),
(412,31,.closed (.count (frame 2380))),
(414,13,.closed (.count (frame 2381))),
(414,31,.closed (.count (frame 2382))),
(416,13,.closed (.abundance (frame 2383) (some 404))),
(416,19,.closed (.abundance (frame 2384) (some 403))),
(416,31,.closed (.abundance (frame 2385) (some 400))),
(418,13,.closed (.count (frame 2386))),
(418,31,.closed (.count (frame 2387))),
(420,13,.closed (.count (frame 2388))),
(420,19,.closed (.count (frame 2389))),
(420,31,.closed (.count (frame 2390))),
(422,13,.closed (.levels (value 1299) [(1,.count (frame 2391)),(2,.abundance (frame 2392) (some 410)),(3,.count (frame 2393))])),
(422,31,.closed (.abundance (frame 2394) (some 203))),
(424,13,.closed (.levels (value 16) [(2,.abundance (frame 2395) (some 412)),(3,.count (frame 2396)),(4,.count (frame 2397)),(5,.count (frame 2398))])),
(424,19,.closed (.levels (value 16) [(2,.abundance (frame 2399) (some 411)),(3,.count (frame 2400)),(4,.count (frame 2401)),(5,.count (frame 2402))])),
(424,31,.closed (.levels (value 16) [(2,.abundance (frame 2403) (some 408)),(3,.count (frame 2404)),(4,.count (frame 2405)),(5,.count (frame 2406))])),
(426,13,.closed (.count (frame 2407))),
(426,31,.closed (.count (frame 2408))),
(428,13,.closed (.abundance (frame 2409) (some 416))),
(428,19,.closed (.abundance (frame 2410) (some 415))),
(428,31,.closed (.abundance (frame 2411) (some 412))),
(430,13,.closed (.count (frame 2412))),
(430,31,.closed (.count (frame 2413))),
(432,13,.closed (.count (frame 2414))),
(432,19,.closed (.count (frame 2415))),
(432,31,.closed (.count (frame 2416))),
(434,13,.closed (.count (frame 2417))),
(434,31,.closed (.count (frame 2418)))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch45 : Batch := ⟨names45,trees45,selected ids45,by decide +kernel⟩

def ids46 : List ℕ := [997,998,999,1001,1002,1005,1011,1048,1025,1050,1007,1008,1028,1020,1013,1039,1215,1251,1324,1057,1116,1148,440,1544,1579,820,1431,1658,916,892,733,1003,1032,1006,1079,1073,1347,1675,1024,1037,909,1216,1150,1668,948,318,1197,1573,674,418,775,115,737,582,756,439,229,1189,945,478,286,84,1515,61,1021,1177,1479,912,772,498,327,52,1484,366,305,119,694,1143,637,224,189,926,428,329,157,1,859,840,721,672,1537,560,434,48,2,616,706,97,102,81,1502,108,1416,426,354,281,26,1292,551,348,270,242,174,357,344,94,977,611,8,1237,175,20,367,243,162,110,75,22]
def names46 : List ℕ := certified ids46
def trees46 : List (ℕ × ℕ × Tree) := [
(436,13,.closed (.abundance (frame 2419) (some 424))),
(436,19,.closed (.abundance (frame 2420) (some 423))),
(436,31,.closed (.abundance (frame 2421) (some 420))),
(438,13,.closed (.count (frame 2422))),
(438,31,.closed (.count (frame 2423))),
(440,13,.closed (.count (frame 2424))),
(440,19,.closed (.count (frame 2425))),
(440,31,.closed (.count (frame 2426))),
(442,13,.closed (.count (frame 2427))),
(442,31,.closed (.count (frame 2428))),
(444,13,.closed (.count (frame 2429))),
(444,19,.closed (.count (frame 2430))),
(444,31,.closed (.count (frame 2431))),
(446,13,.closed (.count (frame 2432))),
(446,31,.closed (.count (frame 2433))),
(448,13,.closed (.abundance (frame 2434) (some 218))),
(448,19,.closed (.abundance (frame 2435) (some 218))),
(448,31,.closed (.abundance (frame 2436) (some 216))),
(450,13,.closed (.count (frame 2437))),
(450,31,.closed (.count (frame 2438))),
(452,13,.closed (.levels (value 1359) [(1,.count (frame 2439)),(2,.count (frame 2440)),(3,.abundance (frame 2441) (some 440))])),
(452,19,.closed (.levels (value 1359) [(2,.count (frame 2442)),(3,.abundance (frame 2443) (some 439))])),
(452,31,.closed (.levels (value 1359) [(1,.count (frame 2444)),(2,.count (frame 2445)),(3,.abundance (frame 2446) (some 436))])),
(454,13,.closed (.count (frame 2447))),
(454,31,.closed (.count (frame 2448))),
(456,13,.closed (.count (frame 2449))),
(456,19,.closed (.count (frame 2450))),
(456,31,.closed (.count (frame 2451))),
(458,13,.closed (.count (frame 2452))),
(458,31,.closed (.count (frame 2453))),
(460,13,.closed (.abundance (frame 2454) (some 448))),
(460,19,.closed (.abundance (frame 2455) (some 447))),
(460,31,.closed (.abundance (frame 2456) (some 444))),
(462,13,.closed (.count (frame 2457))),
(462,31,.closed (.count (frame 2458))),
(464,13,.closed (.count (frame 2459))),
(464,19,.closed (.count (frame 2460))),
(464,31,.closed (.count (frame 2461))),
(466,13,.closed (.count (frame 2462))),
(466,31,.closed (.count (frame 2463))),
(468,13,.closed (.count (frame 2464))),
(468,19,.closed (.count (frame 2465))),
(468,31,.closed (.count (frame 2466))),
(470,13,.closed (.count (frame 2467))),
(470,31,.closed (.count (frame 2468))),
(472,13,.closed (.levels (value 16) [(2,.abundance (frame 2469) (some 460)),(3,.count (frame 2470)),(4,.count (frame 2471)),(5,.count (frame 2472))])),
(472,19,.closed (.levels (value 16) [(2,.abundance (frame 2473) (some 459)),(3,.count (frame 2474)),(4,.count (frame 2475)),(5,.count (frame 2476))]))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch46 : Batch := ⟨names46,trees46,selected ids46,by decide +kernel⟩

def ids47 : List ℕ := [997,998,999,1001,1002,1005,1048,1025,1040,1050,1007,1008,1020,1039,1215,1111,1101,440,1544,1579,820,1431,1658,916,892,733,1003,1006,1079,1024,506,563,1066,303,763,776,747,160,10,259,168,1061,571,572,435,399,277,1557,291,517,449,813,432,201,56,241,1477,1673,541,349,206,597,505,120,799,482,330,1302,1393,161,154,285,96,70,462]
def names47 : List ℕ := certified ids47
def trees47 : List (ℕ × ℕ × Tree) := [
(472,31,.closed (.levels (value 16) [(2,.abundance (frame 2477) (some 456)),(3,.count (frame 2478)),(4,.count (frame 2479)),(5,.count (frame 2480))])),
(474,13,.closed (.count (frame 2481))),
(474,31,.closed (.count (frame 2482))),
(476,13,.closed (.count (frame 2483))),
(476,19,.closed (.count (frame 2484))),
(476,31,.closed (.count (frame 2485))),
(478,13,.levels (value 1415) [(2,.small (frame 2486) (some 233) 66 []),(3,.closed (.count (frame 2487)))]),
(478,31,.closed (.levels (value 1415) [(2,.abundance (frame 2488) (some 231)),(3,.count (frame 2489))])),
(480,13,.closed (.count (frame 2490))),
(480,19,.closed (.count (frame 2491))),
(480,31,.closed (.count (frame 2492))),
(482,13,.closed (.abundance (frame 2493) (some 470))),
(482,31,.closed (.abundance (frame 2494) (some 466))),
(484,13,.closed (.count (frame 2495))),
(484,19,.closed (.count (frame 2496))),
(484,31,.closed (.count (frame 2497))),
(486,13,.closed (.count (frame 2498))),
(486,31,.closed (.count (frame 2499))),
(488,13,.closed (.levels (value 16) [(2,.abundance (frame 2500) (some 476)),(3,.count (frame 2501)),(4,.count (frame 2502)),(5,.count (frame 2503))])),
(488,19,.closed (.levels (value 16) [(2,.abundance (frame 2504) (some 475)),(3,.count (frame 2505)),(4,.count (frame 2506)),(5,.count (frame 2507))])),
(488,31,.closed (.levels (value 16) [(2,.abundance (frame 2508) (some 472)),(3,.count (frame 2509)),(4,.count (frame 2510)),(5,.count (frame 2511))])),
(490,13,.closed (.count (frame 2512))),
(490,31,.closed (.count (frame 2513))),
(492,13,.closed (.count (frame 2514))),
(492,19,.closed (.count (frame 2515))),
(492,31,.closed (.count (frame 2516)))]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
def batch47 : Batch := ⟨names47,trees47,selected ids47,by decide +kernel⟩

def batches : List Batch := [batch0,batch1,batch2,batch3,batch4,batch5,batch6,batch7,batch8,batch9,batch10,batch11,batch12,batch13,batch14,batch15,batch16,batch17,batch18,batch19,batch20,batch21,batch22,batch23,batch24,batch25,batch26,batch27,batch28,batch29,batch30,batch31,batch32,batch33,batch34,batch35,batch36,batch37,batch38,batch39,batch40,batch41,batch42,batch43,batch44,batch45,batch46,batch47]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
theorem complete : ∀ a ∈ List.range 493, ∀ h ∈ ([13,19,31] : List ℕ), 12≤a →
    a%2=0 → (h=19 → a%4=0) → (a,h)∈batches.flatMap Batch.pairs := by decide +kernel

end SourceChain.Branch.Book

open SourceChain.Branch.Book in
theorem SourceChain.excludes_profiles {a h : ℕ} (head : h=13 ∨ h=19 ∨ h=31)
    (low : 12≤a) (high : a≤492) (even : a%2=0) (phase : h=19 → a%4=0)
    (data : Profile a h) : False := by
  have mem := complete a (List.mem_range.mpr (by omega)) h (by simpa using head) low even phase
  obtain ⟨b,_,hit⟩ := List.mem_flatMap.mp mem
  exact b.excludes data head (by omega) hit


/-!
# Necessary conditions for an eleven-prime unitary perfect number

If an eleven-prime unitary perfect number exists, the primes 3, 5 and 7
occur to exponent exactly one. The exponent of 2 is even and at least 12.
These restrictions give the initial conditions for the finite exclusion proof.
All numerical tables use kernel evaluation.

This standalone file was assembled from the Left to Solve work of
@JacksonAHannan and the Apache-2.0 project sources. The small prime-count
results include the earlier upstream reductions and proofs used by
ExteriorCriterion.lean and ExteriorFourFactors.lean. The divisor-sum
identity comes from reduction Erdos1052.erdos_1052.R1 (@adammcarter).
The valuation identities come from reduction
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.
The five- and six-factor proof comes from
Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H1. The seven-through-nine
certificate uses the proof Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R3.H1
by @Salofe.
-/
namespace UnitaryPerfectExterior
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs
open Finset in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem total {n c : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (pc : c.Prime) (odd : c≠2) :
    ∑p∈n.primeFactors,(p^(n.factorization p)+1).factorization c=n.factorization c := by
  have h:=congrArg (fun z : ℕ => z.factorization c) (prod_eq_two_mul good)
  have hv : (2:ℕ).factorization c=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun dv => odd ((Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp dv))
  simpa only [Nat.factorization_prod_apply (g:=fun p : ℕ => p^(n.factorization p)+1)
    (fun _ _ => by positivity),Nat.factorization_mul (by decide : (2:ℕ)≠0) good.2.ne',
    Finsupp.add_apply,hv,zero_add,Nat.add_comm 1] using h
open Finset in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem block_dvd {n q c : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (mq : q∈n.primeFactors)
    (pc : c.Prime) (odd : c≠2) (dv : c∣q^(n.factorization q)+1) : c∣n := by
  have h := (dvd_trans (show c∣1+q^(n.factorization q) by rwa [Nat.add_comm])
    (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^(n.factorization p)) mq))
  rw [prod_eq_two_mul good] at h
  exact (pc.dvd_mul.mp h).resolve_left (fun h => odd ((Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp h))
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def oddSupplied (n c : ℕ) := ∃ s ∈ n.primeFactors, s ≠ 2 ∧ c ∣ s ^ n.factorization s + 1
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def residualOrder (n c : ℕ) := n.factorization c - (2 ^ padicValNat 2 n + 1).factorization c
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem residual_order_eq {n c : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (cp : c.Prime) (cn : c≠2) :
    residualOrder n c = ∑ p ∈ n.primeFactors.erase 2,(p ^ n.factorization p+1).factorization c := by
  classical
  let f (p : ℕ) := (p ^ n.factorization p + 1).factorization c
  have all : (∑ p∈n.primeFactors,f p)=n.factorization c := total good cp cn
  change n.factorization c - (2^padicValNat 2 n+1).factorization c = ∑p∈n.primeFactors.erase 2,f p
  by_cases mem : 2 ∈ n.primeFactors
  · have split := Finset.sum_erase_add n.primeFactors f mem
    have eq : f 2 = (2^padicValNat 2 n+1).factorization c := by simp only [f,Nat.factorization_def n Nat.prime_two]
    omega
  · have z : n.factorization 2 = 0 := Finsupp.notMem_support_iff.mp mem
    rw [Nat.factorization_def n Nat.prime_two] at z
    rw [z,pow_zero,show (1+1:ℕ)=2 by rfl,Nat.prime_two.factorization,
      Finsupp.single_eq_of_ne cn,Nat.sub_zero,Finset.erase_eq_of_notMem mem]
    exact all.symm
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem supplied_iff_residual {n c : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (cp : c.Prime) (cn : c≠2) :
    oddSupplied n c ↔ 0 < residualOrder n c := by
  classical
  rw [residual_order_eq good cp cn]
  constructor
  · rintro ⟨p,pm,pn,d⟩
    exact (cp.factorization_pos_of_dvd (Nat.succ_ne_zero _) d).trans_le
      (Finset.single_le_sum (f:=fun p => (p ^ n.factorization p+1).factorization c)
        (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨pn,pm⟩))
  · intro positive
    by_contra no
    have eq : (∑ p ∈ n.primeFactors.erase 2,(p ^ n.factorization p+1).factorization c)=0 := by
      apply Finset.sum_eq_zero
      intro p mem
      obtain ⟨pn,pm⟩:=Finset.mem_erase.mp mem
      exact Nat.factorization_eq_zero_of_not_dvd (fun d => no ⟨p,pm,pn,d⟩)
    omega
end UnitaryPerfectExterior
namespace UnitaryPerfectExterior.Wall
end UnitaryPerfectExterior.Wall
namespace UnitaryPerfectExterior
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem card_odd_primeFactors_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 := by
  have hpos : 0 < n := h.2
  have h1 := prod_eq_two_mul h
  have hev : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2), 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact (hpo.pow).add_one
  have hdvd : 2 ^ (n.primeFactors.filter (fun p => p ≠ 2)).card ∣ 2 * n := by
    rw [← h1, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hle
  omega
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem prime_count_by_binary_exponent {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.card ≤ padicValNat 2 n + 2 := by
  have hT := card_odd_primeFactors_le h
  have hsub : n.primeFactors ⊆ insert 2 (n.primeFactors.filter (fun p => p ≠ 2)) := by
    intro p hp
    by_cases h2 : p = 2
    · simp [h2]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, h2⟩)
  calc n.primeFactors.card
      ≤ (insert 2 (n.primeFactors.filter (fun p => p ≠ 2))).card := Finset.card_le_card hsub
    _ ≤ (n.primeFactors.filter (fun p => p ≠ 2)).card + 1 := Finset.card_insert_le _ _
    _ ≤ padicValNat 2 n + 2 := by omega
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem two_total {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (pos : 0<padicValNat 2 n) :
    (∑ r∈n.primeFactors.erase 2,(r^(n.factorization r)+1).factorization 2)=padicValNat 2 n+1 := by
  let F (r : ℕ):=1+r^(n.factorization r)
  have total := Nat.factorization_prod_apply (p:=2) (S:=n.primeFactors) (g:=F)
    (fun r _ => by dsimp [F]; omega)
  have product : (∏ r∈n.primeFactors,F r)=2*n := prod_eq_two_mul good
  rw [product,Nat.factorization_mul (by decide : (2:ℕ)≠0) good.2.ne',Finsupp.add_apply,
    Nat.prime_two.factorization_self,Nat.factorization_def n Nat.prime_two] at total
  have mt : 2∈n.primeFactors := by
    apply Nat.prime_two.mem_primeFactors _ good.2.ne'
    apply (Nat.prime_two.dvd_iff_one_le_factorization good.2.ne').mpr
    rw [Nat.factorization_def n Nat.prime_two]; omega
  have ep : 0<n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; exact pos
  have bin : (F 2).factorization 2=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have dv := dvd_pow_self 2 ep.ne'
    exact (by decide : ¬2∣1) ((Nat.dvd_add_iff_left dv).mpr h)
  have erase := Finset.sum_erase_add n.primeFactors (fun r => (F r).factorization 2) mt
  rw [bin,add_zero,←total,add_comm] at erase
  simpa only [F,add_comm 1] using erase
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem scaled_power_period {C x s T M : ℕ} (tp : 0<T)
    (h : C*x^(s+T) ≡ C*x^s [MOD M]) (k : ℕ) :
    C*x^(s+k) ≡ C*x^(s+k%T) [MOD M] := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k<T
    · rw [Nat.mod_eq_of_lt small]
    let j:=k-T
    have sum : T+j=k := by dsimp [j]; omega
    have red:=h.mul_right (x^j)
    rw [Nat.mul_assoc,Nat.mul_assoc,←pow_add,←pow_add,Nat.add_assoc,sum] at red
    have step:=ih j (by dsimp [j]; omega)
    have modEq : k%T=j%T := by rw [←sum,Nat.add_comm T j,Nat.add_mod_right]
    exact modEq ▸ red.trans step
end UnitaryPerfectExterior
namespace UnitaryPerfectExterior.FiveSix
end UnitaryPerfectExterior.FiveSix
namespace UnitaryPerfectExterior
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def upperBlockWeight (b : ℕ) : ℚ≥0 := 1+1/(b:ℚ≥0)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem upperBlockWeight_one (b : ℕ) : 1≤upperBlockWeight b := by
  dsimp [upperBlockWeight]
  exact le_add_of_nonneg_right zero_le
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem upperBlockWeight_anti {x y : ℕ} (xp : 0<x) (xy : x≤y) :
    upperBlockWeight y≤upperBlockWeight x := by
  dsimp [upperBlockWeight]
  gcongr
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem upper_weight_product (S E : Finset ℕ) {L k : ℕ} (lp : 0<L) (count : S.card≤k)
    (small : ∀p∈S,p∉E → L≤p) (listed : ∀p∈E,0<p ∧ p≤L) :
    (∏p∈S,upperBlockWeight p)≤(upperBlockWeight L)^k*
      ∏p∈E,(upperBlockWeight p/upperBlockWeight L) := by
  classical
  let w:=upperBlockWeight L
  have wp : 0<w := lt_of_lt_of_le zero_lt_one (upperBlockWeight_one L)
  let f (p : ℕ):=upperBlockWeight p/w
  have indiv (p : ℕ) (m : p∈S) : upperBlockWeight p≤w*(if p∈E then f p else 1) := by
    by_cases hit : p∈E
    · simp only [hit,if_true,f]; rw [mul_comm,div_mul_cancel₀ _ wp.ne']
    · simp only [hit,if_false,mul_one]; exact upperBlockWeight_anti lp (small p m hit)
  have extra : S.filter (·∈E)⊆E := fun _ m => (Finset.mem_filter.mp m).2
  have correct : (∏p∈S.filter (·∈E),f p) ≤ ∏p∈E,f p := by
    apply Finset.prod_le_prod_of_subset_of_one_le' extra
    intro p pm _
    exact (one_le_div₀ wp).mpr (upperBlockWeight_anti (listed p pm).1 (listed p pm).2)
  calc
    (∏p∈S,upperBlockWeight p) ≤ ∏p∈S,w*(if p∈E then f p else 1) := Finset.prod_le_prod' indiv
    _ = w^S.card * ∏p∈S.filter (·∈E),f p := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_filter]
    _ ≤ _ := mul_le_mul' (pow_le_pow_right₀ (upperBlockWeight_one L) count) correct
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem weight_exact_product {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n) :
    (∏p∈n.primeFactors,upperBlockWeight (p^n.factorization p))=2 := by
  let b (p : ℕ):=p^n.factorization p
  have num : (∏p∈n.primeFactors,((b p:ℚ≥0)+1))=2*(n:ℚ≥0) := by
    dsimp [b]
    exact_mod_cast (by simpa only [Nat.add_comm 1] using prod_eq_two_mul good :
      (∏p∈n.primeFactors,(p^n.factorization p+1))=2*n)
  have den : (∏p∈n.primeFactors,(b p:ℚ≥0))=n := by
    dsimp [b]; exact_mod_cast Nat.prod_factorization_pow_eq_self good.2.ne'
  calc
    _ = ∏p∈n.primeFactors,(((b p:ℚ≥0)+1)/b p) := Finset.prod_congr rfl (fun p m => by
      have pos : 0<b p:=pow_pos (Nat.prime_of_mem_primeFactors m).pos _
      have nz : (b p:ℚ≥0)≠0:=by exact_mod_cast pos.ne'
      dsimp only [upperBlockWeight]; change 1+1/(b p:ℚ≥0)=_; field_simp)
    _ = 2 := by rw [Finset.prod_div_distrib,num,den]; field_simp [good.2.ne']
end UnitaryPerfectExterior
namespace UnitaryPerfectExterior.SevenToNine
end UnitaryPerfectExterior.SevenToNine
namespace UnitaryPerfectExterior
end UnitaryPerfectExterior
namespace UnitaryPerfectExterior.FiveRoster
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def mandatoryBinary (h x : ℕ) : Bool := (h==0 && x==3) || (h==1 && x==5)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem tail_ratio {T : Finset ℕ} {lo k : ℕ} (count : T.card≤k) (floor : ∀p∈T,lo≤p) :
    lo^k*(∏p∈T,(p+1))≤(lo+1)^k*(∏p∈T,p) := by
  have basic:=Finset.prod_le_prod' (f:=fun p : ℕ => lo*(p+1)) (g:=fun p => (lo+1)*p)
    (s:=T) (fun p m => by have := floor p m; nlinarith)
  simp only [Finset.prod_mul_distrib,Finset.prod_const] at basic
  rw [show (∏i∈T,(lo+1)*i)=(lo+1)^T.card*(∏i∈T,i) by exact Finset.pow_card_mul_prod.symm] at basic
  let j:=k-T.card
  have jk : T.card+j=k := by dsimp [j]; omega
  calc
    _ = lo^j*(lo^T.card*(∏p∈T,(p+1))) := by rw [←jk,pow_add]; ring
    _ ≤ (lo+1)^j*((lo+1)^T.card*(∏p∈T,p)) := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ _) _) basic
    _ = _ := by rw [←jk,pow_add]; ring
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def binaryRow (a : ℕ) := if a%2=1 then 0 else if a%4=2 then 1 else 2
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem mandatory_spec {p a : ℕ} (m : mandatoryBinary (binaryRow a) p=true) :
    p.Prime ∧ p≠2 ∧ p∣2^a+1 := by
  have red (p : ℕ) (per : 1*2^(0+4) ≡ 1*2^0 [MOD p]) (small : p∣2^(a%4)+1) : p∣2^a+1 := by
    have r:=scaled_power_period (by decide : 0<4) per a
    simp only [one_mul,zero_add] at r
    exact ((r.add_right 1).dvd_iff (dvd_refl p)).mpr small
  simp only [mandatoryBinary,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at m
  rcases m with ⟨row,rfl⟩|⟨row,rfl⟩
  · refine ⟨by decide,by decide,red _ (by decide) ?_⟩
    unfold binaryRow at row
    have odd : a%2=1 := by split_ifs at row; omega
    have residues : a%4=1 ∨ a%4=3 := by omega
    rcases residues with r|r <;> rw [r] <;> decide
  · refine ⟨by decide,by decide,red _ (by decide) ?_⟩
    unfold binaryRow at row
    split_ifs at row <;> (first | contradiction | (rename_i eq; rw [eq]; decide))
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def block (n p : ℕ) := p^n.factorization p
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
noncomputable def sources (n : ℕ) := n.primeFactors.erase 2
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
noncomputable def actualBlocks (n : ℕ) := (sources n).image (block n)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem source_spec {n p : ℕ} (pm : p∈sources n) :
    p.Prime ∧ p≠2 ∧ 0<n.factorization p ∧ (block n p).minFac=p := by
  obtain ⟨pn,m⟩:=Finset.mem_erase.mp pm
  have pp:=Nat.prime_of_mem_primeFactors m
  have pos : 0<n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp m)
  exact ⟨pp,pn,pos,pp.pow_minFac pos.ne'⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem block_balance {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (two : 2∈n.primeFactors) :
    (2^padicValNat 2 n+1)*(∏x∈actualBlocks n,(x+1))=2*2^padicValNat 2 n*(∏x∈actualBlocks n,x) := by
  classical
  have inj : Set.InjOn (block n) (sources n) := by
    intro p pm q qm eq
    exact (source_spec pm).2.2.2.symm.trans ((congrArg Nat.minFac eq).trans (source_spec qm).2.2.2)
  have num : (∏p∈n.primeFactors,(block n p+1))=2*n := by
    simpa only [block,Nat.add_comm 1] using prod_eq_two_mul good
  have den : (∏p∈n.primeFactors,block n p)=n := Nat.prod_factorization_pow_eq_self good.2.ne'
  rw [← Finset.mul_prod_erase _ _ two] at num den
  have binary : block n 2=2^padicValNat 2 n := by simp only [block,Nat.factorization_def n Nat.prime_two]
  rw [binary] at num den
  rw [actualBlocks,Finset.prod_image inj,Finset.prod_image inj]
  simpa only [Nat.mul_assoc,sources] using num.trans (congrArg (2*·) den.symm)
end UnitaryPerfectExterior.FiveRoster
namespace UnitaryPerfectExterior
end UnitaryPerfectExterior
namespace UnitaryPerfectExterior.FiveRoster
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
noncomputable def otherBlocks (n : ℕ) := ((sources n).erase 3).image (block n)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem others_sub {n : ℕ} : otherBlocks n⊆actualBlocks n := Finset.image_subset_image (Finset.erase_subset ..)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem block_inj (n : ℕ) : Set.InjOn (block n) (sources n) := by
  intro p pm q qm eq
  exact (source_spec pm).2.2.2.symm.trans ((congrArg Nat.minFac eq).trans (source_spec qm).2.2.2)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem block_base {n x : ℕ} (m : x∈actualBlocks n) : block n x.minFac=x := by
  obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp m
  rw [(source_spec pm).2.2.2]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem block_budget {n c : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (cp : c.Prime) (cn : c≠2)
    (U : Finset ℕ) (sub : U⊆actualBlocks n) : (∑u∈U,(u+1).factorization c)≤n.factorization c := calc
  _ ≤ ∑u∈actualBlocks n,(u+1).factorization c := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  _ = ∑p∈sources n,(block n p+1).factorization c := Finset.sum_image (block_inj n)
  _ = residualOrder n c := (residual_order_eq good cp cn).symm
  _ ≤ _ := Nat.sub_le ..
end UnitaryPerfectExterior.FiveRoster
namespace UnitaryPerfectExterior
end UnitaryPerfectExterior
namespace UnitaryPerfectExterior.FiveRoster
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem exact_prime_block {n p : ℕ} (pp : p.Prime) (m : p∈actualBlocks n) : n.factorization p=1 := by
  have form:=block_base m
  rw [pp.minFac_eq,block] at form
  exact (Nat.pow_right_injective pp.one_lt) (by simpa only [pow_one] using form)
end UnitaryPerfectExterior.FiveRoster
namespace UnitaryPerfectExterior
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem last_block_divisors {P Q b x : ℕ} (pp : 0<P) (bp : 0<b) (xp : 0<x)
    (balance : (b+1)*P*(x+1)=2*b*Q*x) :
    ∃d e : ℕ,0<d ∧ 0<e ∧ d*e=2*P*Q ∧ (2*Q-P)*b=P+d ∧ (2*Q-P)*x=P+e ∧
      b≤P*(2*Q+1) ∧ x≤P*(2*Q+1) := by
  have eq : ((b:ℤ)+1)*P*(x+1)=2*b*Q*x := by exact_mod_cast balance
  have bp' : 0<(b:ℤ) := by exact_mod_cast bp
  have xp' : 0<(x:ℤ) := by exact_mod_cast xp
  have pp' : 0<(P:ℤ) := by exact_mod_cast pp
  let A:ℤ:=2*(Q:ℤ)-P
  let d:ℤ:=A*b-P
  let e:ℤ:=A*x-P
  have ab : d*x=P*(b+1) := by dsimp [d,A]; linear_combination -eq
  have ax : e*b=P*(x+1) := by dsimp [e,A]; linear_combination -eq
  have dp : 0<d := pos_of_mul_pos_left (ab.symm ▸ mul_pos pp' (by omega)) xp'.le
  have ep : 0<e := pos_of_mul_pos_left (ax.symm ▸ mul_pos pp' (by omega)) bp'.le
  have cert : d*e=2*P*Q := by dsimp [d,e,A]; linear_combination -(2*(Q:ℤ)-P)*eq
  have Ap : 0<A := by
    have pos : 0<A*b := by dsimp [d] at dp; omega
    exact pos_of_mul_pos_left pos bp'.le
  have An : (P:ℤ)≤2*Q := by dsimp [A] at Ap; omega
  have An' : P≤2*Q := by exact_mod_cast An
  have castA : ((2*Q-P:ℕ):ℤ)=A := by simp [A,Nat.cast_sub An']
  have dc : (d.toNat:ℤ)=d := Int.toNat_of_nonneg dp.le
  have ec : (e.toNat:ℤ)=e := Int.toNat_of_nonneg ep.le
  have boundD : d≤2*P*Q := by rw [←cert]; exact le_mul_of_one_le_right dp.le (by omega)
  have boundE : e≤2*P*Q := by rw [←cert]; exact le_mul_of_one_le_left ep.le (by omega)
  refine ⟨d.toNat,e.toNat,by omega,by omega,?_,?_,?_,?_,?_⟩
  · zify; simpa only [dc,ec] using cert
  · zify; rw [castA,dc]; dsimp [d]; ring
  · zify; rw [castA,ec]; dsimp [e]; ring
  · have h : (b:ℤ)≤A*b := le_mul_of_one_le_left bp'.le (by omega)
    dsimp [d] at boundD
    zify; nlinarith only [boundD,h]
  · have h : (x:ℤ)≤A*x := le_mul_of_one_le_left xp'.le (by omega)
    dsimp [e] at boundE
    zify; nlinarith only [boundE,h]
end UnitaryPerfectExterior
namespace UnitaryPerfectExterior.TenFive
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def charge (x : ℕ) := if 3∣x+1 then 1 else 0
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def candidate (x : ℕ) : Bool := x.primeFactorsList.all (·==x.minFac) && decide (x%2=1)
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def possibleLast (P Q lo a : ℕ) : Bool :=
  if a%2≠0 ∨ a<12 then false else
    let b:=2^a
    let num:=(b+1)*P
    let den:=2*b*Q-num
    if den=0 ∨ num%den≠0 then false else
      let x:=num/den
      decide (lo≤x) && candidate x
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def lastClosed (P Q lo : ℕ) : Bool :=
  ! (List.range ((P*(2*Q+1)).log2+1)).any (possibleLast P Q lo)
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def prune (lo k P Q : ℕ) : Bool :=
  decide (2*Q≤P ∨ P*4097*(lo+1)^k<2*Q*4096*lo^k)
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def closed : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [],k,P,Q,_ => if k=1 then lastClosed P Q 3001 else prune 3001 k P Q
  | x::xs,k,P,Q,paid =>
    if prune x k P Q then true else if k=1 then lastClosed P Q x else
      closed xs k P Q paid && (decide (1<paid+charge x) ||
        closed xs (k-1) (P*(x+1)) (Q*x) (paid+charge x))
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem last_open {P Q x a lo : ℕ} (pos : 0<P) (xp : 0<x) (big : 12≤a) (even : a%2=0)
    (floor : lo≤x) (accept : candidate x=true)
    (eq : (2^a+1)*P*(x+1)=2*2^a*Q*x) : lastClosed P Q lo=false := by
  let b:=2^a
  let num:=(b+1)*P
  let full:=2*b*Q
  have bb : 0<b := pow_pos (by decide) _
  obtain ⟨_,_,_,_,_,_,_,hi,_⟩:=last_block_divisors pos bb xp eq
  have mem : a∈List.range ((P*(2*Q+1)).log2+1) := by
    apply List.mem_range.mpr
    exact Nat.lt_succ_of_le ((Nat.le_log2 (bb.trans_le hi).ne').mpr hi)
  have eq' : num*(x+1)=full*x := eq
  have np : 0<num := Nat.mul_pos (Nat.succ_pos _) pos
  have order : num<full := by
    by_contra! no
    have lt:=Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self x) np
    have le:=Nat.mul_le_mul_right x no
    rw [eq'] at lt
    exact lt.not_ge le
  have form : (full-num)*x=num := by
    rw [Nat.sub_mul,←eq',Nat.mul_add,Nat.mul_one]
    omega
  have dp : 0<full-num := Nat.sub_pos_of_lt order
  have dv : full-num∣num := ⟨x,form.symm⟩
  have val : num/(full-num)=x := by
    conv_lhs => lhs; rw [←form]
    exact Nat.mul_div_cancel_left _ dp
  have yes : possibleLast P Q lo a=true := by
    dsimp only [possibleLast]
    rw [if_neg (by omega : ¬(a%2≠0 ∨ a<12))]
    change (if full-num=0 ∨ num%(full-num)≠0 then false else decide (lo≤num/(full-num)) && candidate (num/(full-num)))=true
    rw [if_neg (by have := Nat.mod_eq_zero_of_dvd dv; omega),val,decide_eq_true floor,accept]
    rfl
  have found:=List.any_eq_true.mpr ⟨a,mem,yes⟩
  simp only [lastClosed,found,Bool.not_true]
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem prune_false {T : Finset ℕ} {b P Q k lo : ℕ} (binary : 4096≤b)
    (qp : 0<Q) (pos : ∀x∈T,0<x) (count : T.card≤k) (floor : ∀p∈T,lo≤p)
    (balance : (b+1)*P*(∏p∈T,(p+1))=2*b*Q*(∏p∈T,p)) : prune lo k P Q=false := by
  let a:=∏p∈T,(p+1)
  let d:=∏p∈T,p
  have dp : 0<d:=Finset.prod_pos pos
  have db : d≤a:=Finset.prod_le_prod' (fun p _ => Nat.le_succ p)
  change (b+1)*P*a=2*b*Q*d at balance
  have bpos : 0<b := by omega
  have h:=FiveRoster.tail_ratio count floor
  change lo^k*a≤(lo+1)^k*d at h
  apply decide_eq_false
  rintro (bad|bad)
  · have z:=Nat.mul_le_mul (Nat.mul_le_mul_left (b+1) bad) db
    have gt : 2*b*Q*d<(b+1)*(2*Q)*d := by nlinarith only [Nat.mul_pos qp dp]
    omega
  · have z : (b+1)*4096≤b*4097 := by omega
    have cmp : 2*Q*4096*lo^k≤P*4097*(lo+1)^k := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos bpos dp)
      calc
        _ = (2*b*Q*d)*(4096*lo^k) := by ring
        _ = ((b+1)*4096)*P*(lo^k*a) := by rw [←balance]; ring
        _ ≤ (b*4097)*P*((lo+1)^k*d) := Nat.mul_le_mul (Nat.mul_le_mul_right P z) h
        _ = _ := by ring
    omega
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem closed_excludes {a : ℕ} (big : 12≤a) (even : a%2=0) (xs : List ℕ) (T : Finset ℕ)
    (k P Q paid : ℕ) (count : T.card=k) (pp : 0<P) (qp : 0<Q)
    (pos : ∀x∈T,0<x ∧ candidate x=true)
    (charges : paid+(∑x∈T,charge x)≤1)
    (window : ∀x∈T,3001≤x ∨ x∈xs)
    (upper : ∀x∈xs,x≤3001) (sorted : xs.Pairwise (·<·))
    (balance : (2^a+1)*P*(∏p∈T,(p+1))=2*2^a*Q*(∏p∈T,p))
    (yes : closed xs k P Q paid=true) : False := by
  classical
  have bin : 4096≤2^a := Nat.pow_le_pow_right (by decide : 0<2) big
  have endcase {T : Finset ℕ} {P Q lo : ℕ} (one : T.card=1) (pp : 0<P)
      (pos : ∀x∈T,0<x ∧ candidate x=true) (floor : ∀x∈T,lo≤x)
      (balance : (2^a+1)*P*(∏p∈T,(p+1))=2*2^a*Q*(∏p∈T,p)) :
      lastClosed P Q lo=false := by
    obtain ⟨x,rfl⟩:=Finset.card_eq_one.mp one
    have xm : x∈({x}:Finset ℕ) := by simp
    exact last_open pp (pos x xm).1 big even (floor x xm) (pos x xm).2 (by simpa using balance)
  induction xs generalizing T k P Q paid with
  | nil =>
    have floor (x : ℕ) (xm : x∈T) : 3001≤x := by simpa using window x xm
    by_cases one : k=1
    · have bad:=endcase (count.trans one) pp pos floor balance
      simp only [closed,if_pos one,bad] at yes
      contradiction
    · have bad:=prune_false bin qp (fun x m => (pos x m).1) count.le floor balance
      simp only [closed,if_neg one,bad] at yes
      contradiction
  | cons x xs ih =>
    obtain ⟨first,rest⟩:=List.pairwise_cons.mp sorted
    have floor (y : ℕ) (m : y∈T) : x≤y := by
      rcases window y m with b|m
      · exact (upper x List.mem_cons_self).trans b
      rcases List.mem_cons.mp m with rfl|m
      · rfl
      · exact (first y m).le
    have bad:=prune_false bin qp (fun y m => (pos y m).1) count.le floor balance
    rw [closed,bad] at yes
    by_cases one : k=1
    · have no:=endcase (count.trans one) pp pos floor balance
      simp [one,no] at yes
    · simp only [Bool.false_eq_true,if_false,if_neg one,Bool.and_eq_true] at yes
      have tail {y : ℕ} (ym : y∈T) (ne : y≠x) : 3001≤y ∨ y∈xs := by
        rcases window y ym with b|mem
        · exact Or.inl b
        · exact Or.inr ((List.mem_cons.mp mem).resolve_left ne)
      have up (y : ℕ) (mem : y∈xs) := upper y (List.mem_cons_of_mem _ mem)
      by_cases hit : x∈T
      · have ch:=charges
        rw [←Finset.add_sum_erase T charge hit] at ch
        have take : ¬1<paid+charge x := by omega
        have bal:=balance
        rw [←Finset.mul_prod_erase T (fun u => u+1) hit,←Finset.mul_prod_erase T (fun u => u) hit] at bal
        exact ih (T.erase x) (k-1) (P*(x+1)) (Q*x) (paid+charge x)
          (by rw [Finset.card_erase_of_mem hit,count]) (Nat.mul_pos pp (Nat.succ_pos _)) (Nat.mul_pos qp (pos x hit).1)
          (fun y m => pos y (Finset.mem_erase.mp m).2) (by omega)
          (fun y m => tail (Finset.mem_erase.mp m).2 (Finset.mem_erase.mp m).1)
          up rest (by simpa only [Nat.mul_assoc] using bal)
          (by simpa only [decide_eq_false take,Bool.false_or] using yes.2)
      · exact ih T k P Q paid count pp qp pos charges (fun y m => tail m (fun eq => hit (eq ▸ m)))
          up rest balance yes.1
end UnitaryPerfectExterior.TenFive
namespace UnitaryPerfectExterior
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def threeFreeMinimum (p : ℕ) := if p%3=2 then p^2 else p
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def minimumList (L : ℕ) : Finset ℕ :=
  ((Finset.range L).filter (fun p => p.Prime ∧ 3<p ∧ threeFreeMinimum p<L)).image threeFreeMinimum
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem three_free_table :
    (∀x∈minimumList 49,0<x ∧ x≤49) ∧
    upperBlockWeight 256*(upperBlockWeight 49^19*
      ∏x∈minimumList 49,upperBlockWeight x/upperBlockWeight 49)<2 := by decide +kernel
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem absent_three_twenty_one {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (no : 3∉n.primeFactors) (many : 11≤n.primeFactors.card) : 21≤n.primeFactors.card := by
  classical
  by_contra! low
  have a:=prime_count_by_binary_exponent good
  have two : 2∈n.primeFactors := Nat.prime_two.mem_primeFactors
    (by by_contra nd; have := padicValNat.eq_zero_of_not_dvd nd; omega) good.2.ne'
  let O:=sources n
  let S:=O.image threeFreeMinimum
  have card : O.card+1=n.primeFactors.card := Finset.card_erase_add_one two
  have spec (p : ℕ) (pm : p∈O) : 3<p ∧ 0<threeFreeMinimum p ∧ threeFreeMinimum p≤block n p ∧
      (threeFreeMinimum p).minFac=p ∧ p≤threeFreeMinimum p := by
    obtain ⟨pp,p2,pos,_⟩:=source_spec pm
    have p3 : p≠3 := fun eq => no (eq ▸ (Finset.mem_erase.mp pm).2)
    have base:=pp.two_le
    unfold threeFreeMinimum
    split
    · rename_i res
      have e : 2≤n.factorization p := by
        by_contra! sm
        have one : n.factorization p=1 := by omega
        apply no
        exact Nat.prime_three.mem_primeFactors (block_dvd good (Finset.mem_erase.mp pm).2 Nat.prime_three
          (by decide) (by rw [one,pow_one,Nat.dvd_iff_mod_eq_zero]; omega)) good.2.ne'
      exact ⟨by omega,pow_pos pp.pos _,Nat.pow_le_pow_right pp.pos e,pp.pow_minFac (by decide),Nat.le_self_pow (by decide : (2:ℕ)≠0) p⟩
    · exact ⟨by omega,pp.pos,Nat.le_self_pow pos.ne' p,pp.minFac_eq,le_rfl⟩
  have inj : Set.InjOn threeFreeMinimum O := by
    intro p pm q qm eq
    exact (spec p pm).2.2.2.1.symm.trans ((congrArg Nat.minFac eq).trans (spec q qm).2.2.2.1)
  have rank {L k : ℕ} (lp : 0<L) (oc : O.card≤k) (list : ∀x∈minimumList L,0<x ∧ x≤L) :
      (∏p∈O,upperBlockWeight (block n p))≤upperBlockWeight L^k*∏x∈minimumList L,upperBlockWeight x/upperBlockWeight L := by
    have b:=upper_weight_product S (minimumList L) lp (Finset.card_image_le.trans oc) (by
      intro x xm off
      by_contra! under
      obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp xm
      have h:=spec p pm
      exact off (Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h.2.2.2.2.trans_lt under),
        (source_spec pm).1,h.1,under⟩,rfl⟩)) list
    rw [show (∏x∈S,upperBlockWeight x)=∏p∈O,upperBlockWeight (threeFreeMinimum p) from Finset.prod_image inj] at b
    exact (Finset.prod_le_prod' (fun p pm => upperBlockWeight_anti (spec p pm).2.1 (spec p pm).2.2.1)).trans b
  have total:=weight_exact_product good
  rw [←Finset.mul_prod_erase _ _ two,Nat.factorization_def _ Nat.prime_two] at total
  obtain ⟨list,lt⟩:=three_free_table
  have bin:=upperBlockWeight_anti (by decide : 0<256) (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 8≤padicValNat 2 n))
  exact lt.not_ge (total.symm.le.trans (mul_le_mul' bin (rank (by decide : 0<49) (by omega : O.card≤19) list)))
end UnitaryPerfectExterior
namespace UnitaryPerfectExterior.Eleven
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def heads : Finset ℕ := {5,11,17,19}
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def prefixFits (e : ℕ) (A : Finset ℕ) (x : ℕ) : Prop :=
  3<x.minFac ∧ x.primeFactorsList.all (·==x.minFac)=true ∧
  (x∈heads → x∈A) ∧ (x.minFac∈A → x=x.minFac) ∧
  (e<5 → (∑u∈insert x A,(u+1).factorization 3)≤e) ∧
  (∀p∈A,(∑u∈(if e<5 then insert (3^e) (insert x A) else insert x A),(u+1).factorization p)≤1)
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
instance (e : ℕ) (A : Finset ℕ) (x : ℕ) : Decidable (prefixFits e A x) := by
  unfold prefixFits; infer_instance
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def smallList (e : ℕ) (A : Finset ℕ) := (List.range 98).filter (fun x => decide (prefixFits e A x))
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def limit (e : ℕ) (A : Finset ℕ) := ((smallList e A)[8]?).getD 97
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def smallSet (e : ℕ) (A : Finset ℕ) := ((smallList e A).takeWhile (·<limit e A)).toFinset
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eleven_table : ∀e∈([3,4,5]:List ℕ),∀A∈heads.powerset,
    0<limit e A ∧ (∀x∈smallSet e A,0<x ∧ x≤limit e A) ∧
    (∀x∈List.range (limit e A),prefixFits e A x → x∈smallSet e A) ∧
    upperBlockWeight 512*upperBlockWeight (3^e)*((upperBlockWeight (limit e A))^9*
      ∏p∈smallSet e A,upperBlockWeight p/upperBlockWeight (limit e A))<2 := by
  decide +kernel
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eleven_blocks {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (count : n.primeFactors.card=11) :
    3∈n.primeFactors ∧ (otherBlocks n).card≤9 ∧
    2≤upperBlockWeight 512*upperBlockWeight (3^n.factorization 3)*(∏x∈otherBlocks n,upperBlockWeight x) := by
  classical
  have three : 3∈n.primeFactors := by by_contra no; have := absent_three_twenty_one good no (by omega); omega
  have a:=prime_count_by_binary_exponent good
  have two : 2∈n.primeFactors := Nat.prime_two.mem_primeFactors
    (by by_contra no; have := padicValNat.eq_zero_of_not_dvd no; omega) good.2.ne'
  have t3 : 3∈n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide,three⟩
  refine ⟨three,Finset.card_image_le.trans ?_,?_⟩
  · change ((n.primeFactors.erase 2).erase 3).card≤9
    rw [Finset.card_erase_of_mem t3,Finset.card_erase_of_mem two,count]
  · have total:=weight_exact_product good
    rw [←Finset.mul_prod_erase _ _ two,←Finset.mul_prod_erase _ _ t3,Nat.factorization_def _ Nat.prime_two,←mul_assoc] at total
    have bin:=upperBlockWeight_anti (by decide : 0<512) (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 9≤padicValNat 2 n))
    rw [otherBlocks,Finset.prod_image ((block_inj n).mono (Finset.erase_subset ..))]
    exact total.symm.le.trans (mul_le_mul' (mul_le_mul' bin le_rfl) le_rfl)
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eleven_prefix_fits {n e : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (three : 3∈n.primeFactors) (precise : e<5 → e=n.factorization 3) :
    ∀x∈otherBlocks n,prefixFits e (otherBlocks n∩heads) x := by
  classical
  let S:=otherBlocks n
  let A:=S∩heads
  have aa : A⊆actualBlocks n := Finset.inter_subset_left.trans others_sub
  have ep : ∀p∈A,n.factorization p=1 := by
    have primes : ∀p∈heads,Nat.Prime p := by decide
    exact fun p pm => exact_prime_block (primes p (Finset.mem_inter.mp pm).2) (aa pm)
  have threeB : 3^n.factorization 3∈actualBlocks n := Finset.mem_image.mpr
    ⟨3,Finset.mem_erase.mpr ⟨by decide,three⟩,rfl⟩
  intro x xm
  change x∈S at xm
  change prefixFits e A x
  obtain ⟨p,pm,eq⟩:=Finset.mem_image.mp xm
  obtain ⟨p3,ps⟩:=Finset.mem_erase.mp pm
  obtain ⟨pp,p2,pn,fac⟩:=source_spec ps
  have xf : x.minFac=p := eq ▸ fac
  have hi : 3<p := by have := pp.two_le; omega
  have sub : insert x A⊆actualBlocks n := Finset.insert_subset (others_sub xm) aa
  refine ⟨xf ▸ hi,?_,fun h => Finset.mem_inter.mpr ⟨xm,h⟩,?_,?_,?_⟩
  · rw [xf,←eq,block,pp.primeFactorsList_pow,List.all_eq_true]
    exact fun q m => beq_iff_eq.mpr (List.eq_of_mem_replicate m)
  · intro h
    rw [xf] at h ⊢
    simpa only [block,ep p h,pow_one] using eq.symm
  · intro small
    have t := precise small
    exact (block_budget good Nat.prime_three (by decide) _ sub).trans t.ge
  · intro q qm
    have primes : ∀r∈heads,Nat.Prime r ∧ r≠2 := by decide
    obtain ⟨qp,q2⟩:=primes q (Finset.mem_inter.mp qm).2
    apply (le_trans (block_budget good qp q2 _ _) (ep q qm).le)
    split
    · rename_i small
      have t := precise small
      exact Finset.insert_subset (t ▸ threeB) sub
    · exact sub
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eleven_three_cap {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (count : n.primeFactors.card=11) :
    n.factorization 3=1 ∨ n.factorization 3=2 := by
  classical
  obtain ⟨three,card,total⟩:=eleven_blocks good count
  have pos : 0<n.factorization 3 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp three)
  by_contra! bad
  let e:=min (n.factorization 3) 5
  let S:=otherBlocks n
  let A:=S∩heads
  have em : e∈([3,4,5]:List ℕ) := by simp only [List.mem_cons,List.not_mem_nil,or_false]; dsimp [e]; omega
  have am : A∈heads.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  have fit := eleven_prefix_fits good three (e:=e) (by intro small; dsimp [e] at small ⊢; omega)
  obtain ⟨lp,listed,covered,lt⟩:=eleven_table e em A am
  have rank:=upper_weight_product S (smallSet e A) lp card (by
    intro x m off
    by_contra! low
    exact off (covered x (List.mem_range.mpr low) (fit x m))) listed
  have weight:=upperBlockWeight_anti (pow_pos (by decide : 0<3) e)
    (Nat.pow_le_pow_right (by decide : 0<3) (min_le_left (n.factorization 3) 5))
  exact lt.not_ge (total.trans (mul_le_mul' (mul_le_mul' le_rfl weight) rank))
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def reserve (A : Finset ℕ) (d : Bool) : Bool := d && decide (5∈A)
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def slots (A : Finset ℕ) (d : Bool) := if reserve A d then 8 else 9
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def extra (A : Finset ℕ) (d : Bool) := if reserve A d then upperBlockWeight 361 else 1
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def nineList (A : Finset ℕ) (d : Bool) :=
  (smallList 2 A).filter (fun x => d || x != 37)
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def nineLimit (A : Finset ℕ) (d : Bool) := ((nineList A d)[slots A d - 1]?).getD 97
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def nineSet (A : Finset ℕ) (d : Bool) := ((nineList A d).takeWhile (·<nineLimit A d)).toFinset
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem nine_table : ∀A∈heads.powerset,∀d : Bool,
    0<nineLimit A d ∧ (∀x∈nineSet A d,0<x ∧ x≤nineLimit A d) ∧
    (∀x∈List.range (nineLimit A d),prefixFits 2 A x → (x=37 → d=true) → x∈nineSet A d) ∧
    upperBlockWeight 512*upperBlockWeight 9*(extra A d*
      (upperBlockWeight (nineLimit A d)^(slots A d)*
      ∏p∈nineSet A d,upperBlockWeight p/upperBlockWeight (nineLimit A d)))<2 := by
  decide +kernel
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eleven_three_exact {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (count : n.primeFactors.card=11) : n.factorization 3=1 := by
  classical
  rcases eleven_three_cap good count with one|two
  · exact one
  exfalso
  obtain ⟨three,sc,total⟩:=eleven_blocks good count
  rw [two] at total
  let S:=otherBlocks n
  let A:=S∩heads
  let d:=decide (37∈S)
  have am : A∈heads.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  have fit:=eleven_prefix_fits good three (e:=2) (fun _ => two.symm)
  obtain ⟨lp,listed,covered,lt⟩:=nine_table A am d
  have reject (U : Finset ℕ) (sub : U⊆S) (oc : U.card ≤ slots A d)
      (decomp : (∏x∈S,upperBlockWeight x)≤extra A d*(∏x∈U,upperBlockWeight x)) : False := by
    have rank:=upper_weight_product U (nineSet A d) lp oc (by
      intro x xm off
      by_contra! low
      exact off (covered x (List.mem_range.mpr low) (fit x (sub xm)) (by
        rintro rfl; exact decide_eq_true (sub xm)))) listed
    exact lt.not_ge (total.trans (mul_le_mul' le_rfl (decomp.trans (mul_le_mul' le_rfl rank))))
  by_cases r : reserve A d=true
  case neg =>
    exact reject S (fun _ m => m) (by simpa [slots,r] using sc) (by simp [extra,r])
  have ⟨h37,h5⟩ : 37∈S ∧ 5∈A := by simpa [reserve,d] using r
  have e5:=exact_prime_block (by decide : Nat.Prime 5) (others_sub (Finset.mem_inter.mp h5).1)
  have pm : 19∈n.primeFactors := by
    obtain ⟨p,pm,eq⟩:=Finset.mem_image.mp (others_sub h37)
    exact (by decide : Nat.Prime 19).mem_primeFactors
      (block_dvd good (Finset.mem_erase.mp pm).2 (by decide : Nat.Prime 19) (by decide)
        (show 19∣block n p+1 from eq ▸ (by decide : 19∣37+1))) good.2.ne'
  have mem : 19∈(sources n).erase 3 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,pm⟩⟩
  let y:=block n 19
  have ym : y∈S := Finset.mem_image.mpr ⟨19,mem,rfl⟩
  have nine : 9∈actualBlocks n := Finset.mem_image.mpr ⟨3,Finset.mem_erase.mpr ⟨by decide,three⟩,by simp [block,two]⟩
  have big : 361≤y := by
    change 19^2≤19^n.factorization 19
    apply Nat.pow_le_pow_right (by decide : 0<19)
    by_contra! low
    have pos := (source_spec (Finset.mem_erase.mp mem).2).2.2.1
    have eq : y=19 := by simp [y,block,show n.factorization 19=1 by omega]
    have ym' : 19∈actualBlocks n := eq ▸ others_sub ym
    have budget:=block_budget good (by decide : Nat.Prime 5) (by decide) {9,19}
      (Finset.insert_subset nine (Finset.singleton_subset_iff.mpr ym'))
    rw [e5] at budget
    exact (by decide +kernel : ¬(∑x∈({9,19}:Finset ℕ),(x+1).factorization 5)≤1) budget
  apply reject (S.erase y) (Finset.erase_subset ..)
  · have h:=Finset.card_erase_add_one ym
    change S.card≤9 at sc
    simp only [slots,r,ite_true]; omega
  · rw [←Finset.mul_prod_erase _ _ ym]
    exact mul_le_mul' (by simpa only [extra,r,ite_true] using upperBlockWeight_anti (by decide : 0<361) big) le_rfl
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def oddBound (c : Bool) : ℕ := if c then 61 else 73
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def oddExceptional (b c : Bool) : Finset ℕ :=
  {if b then 7 else 49,13,19,25,31,37} ∪ (if c then {43} else {61,67})
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def oddExtra (c : Bool) : ℚ≥0 := if c then upperBlockWeight 121 else 1
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def oddSlots (c : Bool) : ℕ := if c then 8 else 9
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem odd_table : ∀b c : Bool,0<oddBound c ∧
    (∀x∈oddExceptional b c,0<x ∧ x≤oddBound c) ∧
    (∀x∈List.range (oddBound c),3<x.minFac → x.primeFactorsList.all (·==x.minFac)=true →
     ¬3∣x+1 → (x=7 → b=true) → (b=true → x.minFac=7 → x=7) →
     (x=43 → c=true) → x∈oddExceptional b c) ∧
    upperBlockWeight 2048*upperBlockWeight 3*(oddExtra c*(upperBlockWeight (oddBound c)^(oddSlots c)*
      ∏p∈oddExceptional b c,upperBlockWeight p/upperBlockWeight (oddBound c)))<2 := by decide +kernel
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eleven_binary_even {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (count : n.primeFactors.card=11) : padicValNat 2 n%2=0 := by
  classical
  by_contra! no
  let a:=padicValNat 2 n
  have odd : a%2=1 := by dsimp [a]; omega
  have e3:=eleven_three_exact good count
  obtain ⟨three,sc,_⟩:=eleven_blocks good count
  have ac:=prime_count_by_binary_exponent good
  have two : 2∈n.primeFactors := Nat.prime_two.mem_primeFactors
    (by by_contra nd; have := padicValNat.eq_zero_of_not_dvd nd; omega) good.2.ne'
  have bound : (2^a+1).factorization 3≤n.factorization 3 := by
    have h:=Finset.single_le_sum (f:=fun p => (p^n.factorization p+1).factorization 3)
      (fun _ _ => Nat.zero_le _) two
    rw [total good Nat.prime_three (by decide),Nat.factorization_def n Nat.prime_two] at h
    exact h
  have large : 11≤a := by
    by_contra! low
    have eq : a=9 := by change n.primeFactors.card≤a+2 at ac; omega
    rw [eq,e3] at bound
    exact (by decide +kernel : ¬(2^9+1:ℕ).factorization 3≤1) bound
  have red : a%2=1 := odd
  have mand : mandatoryBinary (binaryRow a) 3=true := by simp only [binaryRow,red,if_true]; decide
  have bin:=Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) (mandatory_spec mand).2.2
  change 0<(2^a+1).factorization 3 at bin
  have clean {x : ℕ} (xm : x∈otherBlocks n) : ¬3∣x+1 := by
    obtain ⟨p,pm,eq⟩:=Finset.mem_image.mp (others_sub xm)
    intro dv
    have h:=(supplied_iff_residual good Nat.prime_three (by decide)).mp
      ⟨p,(Finset.mem_erase.mp pm).2,(Finset.mem_erase.mp pm).1,(show 3∣block n p+1 from eq ▸ dv)⟩
    change 0<n.factorization 3-(2^a+1).factorization 3 at h
    omega
  let S:=otherBlocks n
  let b:=decide (7∈S)
  let c:=decide (43∈S)
  have ss : 3∈n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide,three⟩
  have all:=weight_exact_product good
  rw [←Finset.mul_prod_erase _ _ two,←Finset.mul_prod_erase _ _ ss,Nat.factorization_def _ Nat.prime_two,e3,pow_one,←mul_assoc] at all
  have cap : 2≤upperBlockWeight 2048*upperBlockWeight 3*(∏x∈S,upperBlockWeight x) := by
    dsimp only [S,otherBlocks]
    rw [Finset.prod_image ((block_inj n).mono (Finset.erase_subset ..))]
    have binle:=upperBlockWeight_anti (by decide : 0<2048) (Nat.pow_le_pow_right (by decide : 0<2) large)
    exact all.symm.le.trans (mul_le_mul' (mul_le_mul' binle le_rfl) le_rfl)
  obtain ⟨lp,listed,covered,lt⟩:=odd_table b c
  have fit:=eleven_prefix_fits good three (e:=1) (fun _ => e3.symm)
  have reject (U : Finset ℕ) (sub : U⊆S) (slots : U.card ≤ oddSlots c)
      (decomp : (∏x∈S,upperBlockWeight x)≤oddExtra c*(∏x∈U,upperBlockWeight x)) : False := by
    have rank:=upper_weight_product U (oddExceptional b c) lp slots (by
      intro x xm off
      by_contra! low
      have m:=sub xm
      have t:=fit x m
      apply off (covered x (List.mem_range.mpr low) t.1 t.2.1 (clean m) ?_ ?_ ?_)
      · rintro rfl; exact decide_eq_true m
      · intro hb xf
        have e7:=exact_prime_block (by decide : Nat.Prime 7) (others_sub (of_decide_eq_true (show decide (7∈S)=true from hb)))
        have h:=block_base (others_sub m)
        simpa only [xf,block,e7,pow_one] using h.symm
      · rintro rfl; exact decide_eq_true m) listed
    exact lt.not_ge (cap.trans (mul_le_mul' le_rfl (decomp.trans (mul_le_mul' le_rfl rank))))
  by_cases hc : 43∈S
  case neg =>
    exact reject S (fun _ m => m) (by simpa [oddSlots,c,hc] using sc) (by simp [oddExtra,c,hc])
  have cp : c=true := decide_eq_true hc
  have eleven : 11∈n.primeFactors := by
    obtain ⟨p,pm,eq⟩:=Finset.mem_image.mp (others_sub hc)
    exact (by decide : Nat.Prime 11).mem_primeFactors
      (block_dvd good (Finset.mem_erase.mp pm).2 (by decide : Nat.Prime 11) (by decide)
        (show 11∣block n p+1 from eq ▸ (by decide : 11∣43+1))) good.2.ne'
  have mem : 11∈(sources n).erase 3 := Finset.mem_erase.mpr ⟨by decide,Finset.mem_erase.mpr ⟨by decide,eleven⟩⟩
  let y:=block n 11
  have ym : y∈S := Finset.mem_image.mpr ⟨11,mem,rfl⟩
  have big : 121≤y := by
    change 11^2≤11^n.factorization 11
    apply Nat.pow_le_pow_right (by decide : 0<11)
    by_contra! low
    have pos:=(source_spec (Finset.mem_erase.mp mem).2).2.2.1
    have eq : y=11 := by simp [y,block,show n.factorization 11=1 by omega]
    exact clean (eq ▸ ym : 11∈S) (by decide)
  apply reject (S.erase y) (Finset.erase_subset ..)
  · have h:=Finset.card_erase_add_one ym
    change S.card≤9 at sc
    simp only [oddSlots,cp,ite_true]; omega
  · rw [←Finset.mul_prod_erase _ _ ym]
    exact mul_le_mul' (by simpa only [oddExtra,cp,ite_true] using upperBlockWeight_anti (by decide : 0<121) big) le_rfl
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eleven_supplier_residue {n x : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (count : n.primeFactors.card=11) (xm : x∈otherBlocks n) (dv : 3∣x+1) : x%9=5 := by
  classical
  have even:=eleven_binary_even good count
  have e3:=eleven_three_exact good count
  have low:=prime_count_by_binary_exponent good
  have two : 2∈n.primeFactors := Nat.prime_two.mem_primeFactors
    (by by_contra nd; have := padicValNat.eq_zero_of_not_dvd nd; omega) good.2.ne'
  have three : 3∈n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide,
    Finsupp.mem_support_iff.mpr (show n.factorization 3≠0 by omega)⟩
  obtain ⟨q,qm,qx⟩:=Finset.mem_image.mp xm
  change q∈(n.primeFactors.erase 2).erase 3 at qm
  let T:=((sources n).erase 3).erase q
  let b:=2^padicValNat 2 n
  have card : T.card=8 := by
    dsimp [T,sources]
    rw [Finset.card_erase_of_mem qm,Finset.card_erase_of_mem three,Finset.card_erase_of_mem two,count]
  have xv : 0<(x+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
  have residues (p : ℕ) (pm : p∈T) : block n p ≡ 1 [MOD 3] := by
    obtain ⟨nq,pm'⟩:=Finset.mem_erase.mp pm
    obtain ⟨n3,ps⟩:=Finset.mem_erase.mp pm'
    obtain ⟨pp,_,_,fac⟩:=source_spec ps
    have not0 : ¬3∣block n p := fun h => n3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp
      (Nat.prime_three.dvd_of_dvd_pow h)).symm
    have ne : x≠block n p := fun h => nq ((block_inj n (Finset.mem_erase.mp qm).2 ps (qx.trans h)).symm)
    have sub : ({x,block n p}:Finset ℕ)⊆actualBlocks n := Finset.insert_subset (others_sub xm)
      (Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨p,ps,rfl⟩))
    have lim:=block_budget good Nat.prime_three (by decide) _ sub
    rw [Finset.sum_pair ne,e3] at lim
    have not2 : ¬3∣block n p+1 := by
      intro hit
      have h : 0<(block n p+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) hit
      omega
    rw [Nat.dvd_iff_mod_eq_zero] at not0 not2
    change block n p%3=1; omega
  have bin : b ≡ 1 [MOD 3] := by
    simpa only [b,one_mul,zero_add,even,pow_zero] using scaled_power_period (C:=1) (x:=2) (s:=0) (M:=3)
      (by decide : 0<2) (by decide) (padicValNat 2 n)
  have num : (∏p∈T,(block n p+1)) ≡ 1 [MOD 3] := by
    have h:=Nat.ModEq.prod (g:=fun _ => 2) (fun p pm => (residues p pm).add_right 1)
    rw [Finset.prod_const,card] at h
    exact h.trans (by decide)
  have den : (∏p∈T,block n p) ≡ 1 [MOD 3] := Nat.ModEq.prod_one residues
  have lhs : (∏p∈n.primeFactors,(block n p+1))=2*n := by
    simpa only [block,Nat.add_comm 1] using prod_eq_two_mul good
  have rhs : (∏p∈n.primeFactors,block n p)=n := Nat.prod_factorization_pow_eq_self good.2.ne'
  have bal:=lhs.trans (congrArg (2*·) rhs.symm)
  rw [←Finset.mul_prod_erase _ (fun p => block n p+1) two,←Finset.mul_prod_erase _ (fun p => block n p+1) three,
    ←Finset.mul_prod_erase _ (fun p => block n p+1) qm,←Finset.mul_prod_erase _ (block n) two,
    ←Finset.mul_prod_erase _ (block n) three,←Finset.mul_prod_erase _ (block n) qm] at bal
  rw [show block n 2=b by simp [block,b,Nat.factorization_def n Nat.prime_two],
      show block n 3=3 by simp [block,e3],qx] at bal
  let P:=∏p∈T,(block n p+1)
  let Q:=∏p∈T,block n p
  obtain ⟨u,hu⟩:=dv
  change (b+1)*(4*((x+1)*P))=2*(b*(3*(x*Q))) at bal
  rw [hu] at bal
  have reduced : (b+1)*4*u*P=2*b*x*Q := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
    linear_combination bal
  have xr : x ≡ 2 [MOD 3] := by change x%3=2; omega
  have l : (b+1)*4*u*P ≡ (1+1)*4*u*1 [MOD 3] := (((bin.add_right 1).mul_right 4).mul_right u).mul num
  have r : 2*b*x*Q ≡ 2*1*2*1 [MOD 3] := ((bin.mul_left 2).mul xr).mul den
  rw [reduced] at l
  have h:=l.symm.trans r
  change (8*u*1)%3=4%3 at h
  omega
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eleven_binary_lower_seven {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (count : n.primeFactors.card=11) (e7 : n.factorization 7=1) :
    12≤padicValNat 2 n := by
  classical
  have old:=prime_count_by_binary_exponent good
  have ap : 0<padicValNat 2 n := by omega
  have two : 2∈n.primeFactors := Nat.prime_two.mem_primeFactors
    (by by_contra no; exact ap.ne' (padicValNat.eq_zero_of_not_dvd no)) good.2.ne'
  have three : 3∈sources n := Finset.mem_erase.mpr ⟨by decide,(eleven_blocks good count).1⟩
  have seven : 7∈(sources n).erase 3 := Finset.mem_erase.mpr ⟨by decide,Finset.mem_erase.mpr ⟨by decide,
    Finsupp.mem_support_iff.mpr (show n.factorization 7≠0 by omega)⟩⟩
  let T:=((sources n).erase 3).erase 7
  have tc : T.card=8 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem seven,Finset.card_erase_of_mem three,sources,Finset.card_erase_of_mem two,count]
  let f (p : ℕ):=(block n p+1).factorization 2
  have base : T.card≤∑p∈T,f p := by
    calc
      _ = ∑_p∈T,1 := by simp
      _ ≤ _ := Finset.sum_le_sum (by
        intro p pm
        obtain ⟨pp,pn,_,_⟩:=source_spec (Finset.mem_erase.mp (Finset.mem_erase.mp pm).2).2
        have odd:=(pp.odd_of_ne_two pn).pow (n:=n.factorization p)
        exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) (even_iff_two_dvd.mp (odd.add_odd (by decide : Odd (1:ℕ)))))
  have sum:=two_total good ap
  change (∑p∈sources n,f p)=padicValNat 2 n+1 at sum
  rw [←Finset.add_sum_erase _ _ three,←Finset.add_sum_erase _ _ seven] at sum
  have f3 : f 3=2 := by dsimp [f,block]; rw [eleven_three_exact good count]; decide +kernel
  have f7 : f 7=3 := by dsimp [f,block]; rw [e7]; decide +kernel
  have parity:=eleven_binary_even good count
  change f 3+(f 7+∑p∈T,f p)=_ at sum
  omega
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def supplyRoster : Bool → Bool → Bool → ℕ × Finset ℕ
  | false,false,false => (67,{13,19,25,31,37,49,61})
  | false,false,true => (67,{13,19,25,31,37,49,61})
  | false,true,false => (49,{13,19,25,31,37,43})
  | false,true,true => (49,{13,19,25,31,37,43})
  | true,false,false => (67,{7,13,19,25,31,37,61})
  | true,false,true => (73,{7,19,25,31,37,61,67})
  | true,true,false => (43,{7,13,19,25,31,37})
  | true,true,true => (61,{7,19,25,31,37,43})
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def binaryFloor (b : Bool) : ℕ := if b then 4096 else 1024
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def supplyFloor (u : Bool) : ℕ := if u then 41 else 59
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def supplySlots (c : Bool) : ℕ := if c then 7 else 8
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem supplier_table : ∀b c u : Bool,let R:=supplyRoster b c u
    0<R.1 ∧ (∀x∈R.2,0<x ∧ x≤R.1) ∧
    (∀x∈List.range R.1,3<x.minFac → x.primeFactorsList.all (·==x.minFac)=true →
     ¬3∣x+1 → (x=7 → b=true) → (b=true → x.minFac=7 → x=7) →
     (x=43 → c=true) → (b=true → u=true → x≠13) → x∈R.2) ∧
    upperBlockWeight (binaryFloor b)*upperBlockWeight 3*(upperBlockWeight (supplyFloor u)*
      (oddExtra c*(upperBlockWeight R.1^(supplySlots c)*∏p∈R.2,upperBlockWeight p/upperBlockWeight R.1)))<2 := by
  decide +kernel
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eleven_supplier_options {n z : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (count : n.primeFactors.card=11) (zm : z∈otherBlocks n) (zd : 3∣z+1) : z=5 ∨ z=23 := by
  classical
  by_contra! skip
  have res:=eleven_supplier_residue good count zm zd
  have e3:=eleven_three_exact good count
  have even:=eleven_binary_even good count
  have ac:=prime_count_by_binary_exponent good
  obtain ⟨three,sc,_⟩:=eleven_blocks good count
  have two : 2∈n.primeFactors := Nat.prime_two.mem_primeFactors
    (by by_contra nd; have := padicValNat.eq_zero_of_not_dvd nd; omega) good.2.ne'
  let S:=otherBlocks n
  let T:=S.erase z
  let b:=decide (7∈S)
  let c:=decide (43∈S)
  let u:=decide (z=41)
  have se : b=true → n.factorization 7=1 := fun hb =>
    exact_prime_block (by decide : Nat.Prime 7) (others_sub (of_decide_eq_true (show decide (7∈S)=true from hb)))
  have bf : 0<binaryFloor b ∧ binaryFloor b≤2^padicValNat 2 n := by
    cases hb : b
    · exact ⟨by decide,Nat.pow_le_pow_right (by decide : 0<2) (by omega : 10≤padicValNat 2 n)⟩
    · exact ⟨by decide,Nat.pow_le_pow_right (by decide : 0<2) (eleven_binary_lower_seven good count (se hb))⟩
  have fit:=eleven_prefix_fits good three (e:=1) (fun _ => e3.symm)
  have zf : 0<supplyFloor u ∧ supplyFloor u≤z := by
    by_cases hu : z=41
    · simp [supplyFloor,u,hu]
    · have lo : 59≤z := by
        by_contra! low
        have tab : ∀x∈List.range 59,3<x.minFac → x.primeFactorsList.all (·==x.minFac)=true →
          x%9=5 → x=5 ∨ x=23 ∨ x=41 := by decide +kernel
        have f:=fit z zm
        rcases tab z (List.mem_range.mpr low) f.1 f.2.1 res with h|h|h <;> omega
      simpa [supplyFloor,u,hu] using lo
  have tcard : T.card≤8 := by
    change S.card≤9 at sc
    change (S.erase z).card≤8
    have h:=Finset.card_erase_add_one (show z∈S from zm); omega
  have t3 : 3∈n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide,three⟩
  have all:=weight_exact_product good
  rw [←Finset.mul_prod_erase _ _ two,←Finset.mul_prod_erase _ _ t3,Nat.factorization_def _ Nat.prime_two,e3,pow_one,←mul_assoc] at all
  have whole : 2≤upperBlockWeight (binaryFloor b)*upperBlockWeight 3*(∏x∈S,upperBlockWeight x) := by
    dsimp only [S,otherBlocks]
    rw [Finset.prod_image ((block_inj n).mono (Finset.erase_subset ..))]
    exact all.symm.le.trans (mul_le_mul' (mul_le_mul' (upperBlockWeight_anti bf.1 bf.2) le_rfl) le_rfl)
  rw [←Finset.mul_prod_erase S upperBlockWeight zm] at whole
  have cap : 2≤upperBlockWeight (binaryFloor b)*upperBlockWeight 3*
      (upperBlockWeight (supplyFloor u)*(∏x∈T,upperBlockWeight x)) := by
    exact whole.trans (mul_le_mul' le_rfl (mul_le_mul' (upperBlockWeight_anti zf.1 zf.2) le_rfl))
  have clean {x : ℕ} (xm : x∈T) : ¬3∣x+1 := by
    obtain ⟨ne,m⟩:=Finset.mem_erase.mp xm
    have bud:=block_budget good Nat.prime_three (by decide) {x,z} (Finset.insert_subset (others_sub m)
      (Finset.singleton_subset_iff.mpr (others_sub zm)))
    rw [Finset.sum_pair ne,e3] at bud
    intro hit
    have h : 0<(x+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) hit
    have k : 0<(z+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) zd
    omega
  have no13 (hb : b=true) (hu : u=true) : 13∉S := by
    intro hit
    have eq : z=41 := of_decide_eq_true hu
    have z41 : 41∈S := eq ▸ zm
    have bud:=block_budget good (by decide : Nat.Prime 7) (by decide) {13,41}
      (Finset.insert_subset (others_sub hit) (Finset.singleton_subset_iff.mpr (others_sub z41)))
    rw [se hb] at bud
    exact (by decide +kernel : ¬(∑x∈({13,41}:Finset ℕ),(x+1).factorization 7)≤1) bud
  obtain ⟨lp,listed,covered,lt⟩:=supplier_table b c u
  have reject (U : Finset ℕ) (sub : U⊆T) (places : U.card ≤ supplySlots c)
      (decomp : (∏x∈T,upperBlockWeight x)≤oddExtra c*(∏x∈U,upperBlockWeight x)) : False := by
    have rank:=upper_weight_product U (supplyRoster b c u).2 lp places (by
      intro x xm off
      by_contra! low
      have m:=(Finset.mem_erase.mp (sub xm)).2
      have f:=fit x m
      apply off (covered x (List.mem_range.mpr low) f.1 f.2.1 (clean (sub xm)) ?_ ?_ ?_ ?_)
      · rintro rfl; exact decide_eq_true m
      · intro hb xf
        have h:=block_base (others_sub m)
        simpa only [xf,block,se hb,pow_one] using h.symm
      · rintro rfl; exact decide_eq_true m
      · rintro hb hu rfl; exact no13 hb hu m) listed
    exact lt.not_ge (cap.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (decomp.trans (mul_le_mul' le_rfl rank)))))
  by_cases hc : 43∈S
  case neg =>
    exact reject T (fun _ m => m) (by simpa [supplySlots,c,hc] using tcard) (by simp [oddExtra,c,hc])
  have cp : c=true := decide_eq_true hc
  have eleven : 11∈n.primeFactors := by
    obtain ⟨p,pm,eq⟩:=Finset.mem_image.mp (others_sub hc)
    exact (by decide : Nat.Prime 11).mem_primeFactors
      (block_dvd good (Finset.mem_erase.mp pm).2 (by decide : Nat.Prime 11) (by decide)
        (show 11∣block n p+1 from eq ▸ (by decide : 11∣43+1))) good.2.ne'
  let y:=block n 11
  have mem : 11∈(sources n).erase 3 := Finset.mem_erase.mpr ⟨by decide,Finset.mem_erase.mpr ⟨by decide,eleven⟩⟩
  have ys : y∈S := Finset.mem_image.mpr ⟨11,mem,rfl⟩
  have yne : y≠z := by
    intro eq
    have huge : 212≤z := by
      have r : 11^(n.factorization 11)%9=5 := by simpa only [←eq,y,block] using res
      have exp : 3≤n.factorization 11 := by
        by_contra! low
        interval_cases (n.factorization 11) <;> norm_num at r
      rw [←eq]
      exact (by decide : 212≤11^3).trans (Nat.pow_le_pow_right (by decide : 0<11) exp)
    let E : Finset ℕ:={7,13,19,25,31,37,43}
    have listed : ∀x∈E,0<x ∧ x≤49 := by decide
    have rank:=upper_weight_product T E (by decide : 0<49) tcard (by
      intro x xm off
      by_contra! low
      have f:=fit x (Finset.mem_erase.mp xm).2
      have tab : ∀x∈List.range 49,3<x.minFac → x.primeFactorsList.all (·==x.minFac)=true →
        ¬3∣x+1 → x∈E := by decide +kernel
      exact off (tab x (List.mem_range.mpr low) f.1 f.2.1 (clean xm))) listed
    have coarse : upperBlockWeight 1024*upperBlockWeight 3*(upperBlockWeight 212*
        (upperBlockWeight 49^8*∏x∈E,upperBlockWeight x/upperBlockWeight 49))<2 := by decide +kernel
    have base : 1024≤binaryFloor b := by cases b <;> decide
    exact coarse.not_ge (whole.trans (mul_le_mul' (mul_le_mul' (upperBlockWeight_anti (by decide) base) le_rfl)
      (mul_le_mul' (upperBlockWeight_anti (by decide) huge) rank)))
  have ym : y∈T := Finset.mem_erase.mpr ⟨yne,ys⟩
  have big : 121≤y := by
    change 11^2≤11^n.factorization 11
    apply Nat.pow_le_pow_right (by decide : 0<11)
    by_contra! low
    have pos:=(source_spec (Finset.mem_erase.mp mem).2).2.2.1
    have eq : y=11 := by simp [y,block,show n.factorization 11=1 by omega]
    exact clean (eq ▸ ym : 11∈T) (by decide)
  apply reject (T.erase y) (Finset.erase_subset ..)
  · have h:=Finset.card_erase_add_one ym
    simp only [supplySlots,cp,ite_true]; omega
  · rw [←Finset.mul_prod_erase _ _ ym]
    exact mul_le_mul' (by simpa only [oddExtra,cp,ite_true] using upperBlockWeight_anti (by decide : 0<121) big) le_rfl
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eleven_five_or_twenty_three {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (count : n.primeFactors.card=11) : n.factorization 5=1 ∨ n.factorization 23=1 := by
  classical
  have e3:=eleven_three_exact good count
  have even:=eleven_binary_even good count
  have bin : 2^padicValNat 2 n ≡ 1 [MOD 3] := by
    simpa only [one_mul,zero_add,even,pow_zero] using scaled_power_period (C:=1) (x:=2) (s:=0) (M:=3)
      (by decide : 0<2) (by decide) (padicValNat 2 n)
  have bin0 : ¬3∣2^padicValNat 2 n+1 := by
    rw [Nat.dvd_iff_mod_eq_zero]; change 2^padicValNat 2 n%3=1 at bin; omega
  have supply : 0<residualOrder n 3 := by simp [residualOrder,e3,Nat.factorization_eq_zero_of_not_dvd bin0]
  obtain ⟨p,pm,p2,d⟩:=(supplied_iff_residual good Nat.prime_three (by decide)).mpr supply
  have p3 : p≠3 := by rintro rfl; rw [e3,pow_one] at d; exact (by decide : ¬3∣3+1) d
  have xm : block n p∈otherBlocks n := Finset.mem_image.mpr ⟨p,
    Finset.mem_erase.mpr ⟨p3,Finset.mem_erase.mpr ⟨p2,pm⟩⟩,rfl⟩
  rcases eleven_supplier_options good count xm d with eq|eq
  · exact Or.inl (exact_prime_block (by decide : Nat.Prime 5) (eq ▸ others_sub xm))
  · exact Or.inr (exact_prime_block (by decide : Nat.Prime 23) (eq ▸ others_sub xm))
end UnitaryPerfectExterior.Eleven
namespace UnitaryPerfectExterior.FiveRoster
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem exact_mem_other {n p : ℕ} (_pp : p.Prime) (p2 : p≠2) (p3 : p≠3) (one : n.factorization p=1) :
    p∈otherBlocks n := Finset.mem_image.mpr ⟨p,Finset.mem_erase.mpr ⟨p3,Finset.mem_erase.mpr ⟨p2,
    Finsupp.mem_support_iff.mpr (show n.factorization p≠0 by omega)⟩⟩,by simp [block,one]⟩
end UnitaryPerfectExterior.FiveRoster
namespace UnitaryPerfectExterior.Eleven
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def after23 (x : ℕ) : Bool := decide (5≤x ∧ x%3=1 ∧ 3<x.minFac ∧ x.minFac≠7 ∧ x.minFac≠23) &&
    x.primeFactorsList.all (·==x.minFac)
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def rows23 := (List.range' 5 2996).filter after23
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem interval23 : TenFive.closed rows23 7 768 483 0=true := by decide +kernel
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem second_clean {n x : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (e3 : n.factorization 3=1) (m : x∈actualBlocks n) (z : 23∈actualBlocks n) (ne : x≠23) : ¬3∣x+1 := by
  intro hit
  have bud:=block_budget good Nat.prime_three (by decide) {x,23}
    (Finset.insert_subset m (Finset.singleton_subset_iff.mpr z))
  rw [Finset.sum_pair ne,e3,show (23+1:ℕ).factorization 3=1 by decide +kernel] at bud
  have h : 0<(x+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) hit
  omega
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem twenty_three_forces_seven {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (count : n.primeFactors.card=11) (z : 23∈otherBlocks n) : 7∈otherBlocks n := by
  classical
  by_contra missing
  have e3:=eleven_three_exact good count
  obtain ⟨three,sc,cap⟩:=eleven_blocks good count
  rw [e3,pow_one,←Finset.mul_prod_erase _ _ z] at cap
  let U:=(otherBlocks n).erase 23
  have uc : U.card≤8 := by dsimp [U]; rw [Finset.card_erase_of_mem z]; omega
  let E : Finset ℕ:={13,19,25,31,37,43,49}
  have fit:=eleven_prefix_fits good three (e:=1) (fun _ => e3.symm)
  have rank:=upper_weight_product U E (by decide : 0<61) uc (by
    intro x xm off
    by_contra! low
    obtain ⟨ne,m⟩:=Finset.mem_erase.mp xm
    have clean:=second_clean good e3 (others_sub m) (others_sub z) ne
    have f:=fit x m
    have tab : ∀v∈List.range 61,3<v.minFac → v.primeFactorsList.all (·==v.minFac)=true →
      ¬3∣v+1 → v≠7 → v∈E := by decide +kernel
    exact off (tab x (List.mem_range.mpr low) f.1 f.2.1 clean (fun eq => missing (eq ▸ m))))
    (by decide : ∀x∈E,0<x ∧ x≤61)
  have lt : upperBlockWeight 512*upperBlockWeight 3*(upperBlockWeight 23*
      (upperBlockWeight 61^8*∏x∈E,upperBlockWeight x/upperBlockWeight 61))<2 := by decide +kernel
  exact lt.not_ge (cap.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl rank)))
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eleven_no_twenty_three {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (count : n.primeFactors.card=11) : n.factorization 23≠1 := by
  classical
  intro e23
  have z:=exact_mem_other (n:=n) (by decide : Nat.Prime 23) (by decide) (by decide) e23
  have sevenOther:=twenty_three_forces_seven good count z
  have e7:=exact_prime_block (by decide : Nat.Prime 7) (others_sub sevenOther)
  have e3:=eleven_three_exact good count
  let a:=padicValNat 2 n
  have big : 12≤a := eleven_binary_lower_seven good count e7
  have two : 2∈n.primeFactors := Nat.prime_two.mem_primeFactors
    (by by_contra no; have := padicValNat.eq_zero_of_not_dvd no; dsimp [a] at big; omega) good.2.ne'
  let S:=actualBlocks n
  let T:=((S.erase 3).erase 7).erase 23
  have three : 3∈S := Finset.mem_image.mpr ⟨3,Finset.mem_erase.mpr ⟨by decide,(eleven_blocks good count).1⟩,by simp [block,e3]⟩
  have seven : 7∈S.erase 3 := Finset.mem_erase.mpr ⟨by decide,others_sub sevenOther⟩
  have zz : 23∈(S.erase 3).erase 7 := Finset.mem_erase.mpr ⟨by decide,Finset.mem_erase.mpr ⟨by decide,others_sub z⟩⟩
  have tc : T.card=7 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem zz,Finset.card_erase_of_mem seven,Finset.card_erase_of_mem three]
    dsimp [S,actualBlocks]
    rw [Finset.card_image_of_injOn (block_inj n),sources,Finset.card_erase_of_mem two,count]
  have sub : T⊆S := (Finset.erase_subset ..).trans ((Finset.erase_subset ..).trans (Finset.erase_subset ..))
  have paid : 0+(∑x∈T,TenFive.charge x)≤1 := by
    have bud:=block_budget good Nat.prime_three (by decide) _ sub
    rw [e3] at bud
    rw [Nat.zero_add]
    apply le_trans (Finset.sum_le_sum _) bud
    intro x _
    dsimp [TenFive.charge]; split
    · rename_i d; exact Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) d
    · exact Nat.zero_le _
  have shape {x : ℕ} (xm : x∈T) : after23 x=true ∧ 0<x ∧ TenFive.candidate x=true := by
    have xs:=sub xm
    obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp xs
    obtain ⟨pp,p2,pos,fac⟩:=source_spec pm
    obtain ⟨n23,m⟩:=Finset.mem_erase.mp xm
    obtain ⟨n7,m⟩:=Finset.mem_erase.mp m
    obtain ⟨n3,_⟩:=Finset.mem_erase.mp m
    have p3 : p≠3 := by rintro rfl; exact n3 (by simp [block,e3])
    have p7 : p≠7 := by rintro rfl; exact n7 (by simp [block,e7])
    have p23 : p≠23 := by rintro rfl; exact n23 (by simp [block,e23])
    have p4 : p≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) pp
    have := pp.two_le
    have b5 : 5≤block n p := (show 5≤p by omega).trans (Nat.le_self_pow pos.ne' p)
    have nx : ¬3∣block n p := fun h => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp
      (Nat.prime_three.dvd_of_dvd_pow h)).symm
    have nx1:=second_clean good e3 xs (others_sub z) n23
    rw [Nat.dvd_iff_mod_eq_zero] at nx nx1
    have residue : block n p%3=1 := by omega
    have all : (block n p).primeFactorsList.all (·==(block n p).minFac)=true := by
      rw [fac,block,pp.primeFactorsList_pow,List.all_eq_true]
      exact fun q m => beq_iff_eq.mpr (List.eq_of_mem_replicate m)
    have odd : (block n p)%2=1 := Nat.odd_iff.mp ((pp.odd_of_ne_two p2).pow (n:=n.factorization p))
    refine ⟨?_,by omega,?_⟩
    · apply Bool.and_eq_true_iff.mpr
      refine ⟨decide_eq_true ?_,all⟩
      rw [fac]; exact ⟨b5,residue,by omega,p7,p23⟩
    · simp [TenFive.candidate,all,odd]
  have bal:=block_balance good two
  change (2^a+1)*(∏x∈S,(x+1))=2*2^a*(∏x∈S,x) at bal
  rw [←Finset.mul_prod_erase S (fun x => x+1) three,←Finset.mul_prod_erase _ (fun x => x+1) seven,
      ←Finset.mul_prod_erase _ (fun x => x+1) zz,←Finset.mul_prod_erase S (fun x => x) three,
      ←Finset.mul_prod_erase _ (fun x => x) seven,←Finset.mul_prod_erase _ (fun x => x) zz] at bal
  apply TenFive.closed_excludes big (eleven_binary_even good count) rows23 T 7 768 483 0 tc (by decide) (by decide)
      (fun x xm => (shape xm).2) paid _ _ _ _ interval23
  · intro x xm
    by_cases hi : 3001≤x
    · exact Or.inl hi
    · have h:=(shape xm).1
      have lo : 5≤x := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).1
      exact Or.inr (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨lo,by omega⟩,h⟩)
  · intro x xm
    have h:=(List.mem_range'_1.mp (List.mem_filter.mp xm).1).2; omega
  · exact (List.pairwise_lt_range' 1).filter _
  · change (2^a+1)*(4*(8*(24*∏x∈T,(x+1))))=2*2^a*(3*(7*(23*∏x∈T,x))) at bal
    simpa only [Nat.mul_assoc,show (768:ℕ)=4*(8*24) by decide,show (483:ℕ)=3*(7*23) by decide] using bal
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eleven_five_exact {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (count : n.primeFactors.card=11) : n.factorization 5=1 :=
  (eleven_five_or_twenty_three good count).resolve_right (eleven_no_twenty_three good count)
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eleven_restrictions {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (count : n.primeFactors.card=11) :
    n.factorization 3=1 ∧ n.factorization 5=1 ∧ padicValNat 2 n%2=0 :=
  ⟨eleven_three_exact good count,eleven_five_exact good count,eleven_binary_even good count⟩
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem other_successor_coprime {n x z q : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (qp : q.Prime) (q2 : q≠2) (one : n.factorization q=1)
    (xm : x∈actualBlocks n) (zm : z∈actualBlocks n) (ne : x≠z) (zd : q∣z+1) : ¬q∣x+1 := by
  intro hit
  have b:=block_budget good qp q2 {x,z} (Finset.insert_subset xm (Finset.singleton_subset_iff.mpr zm))
  rw [Finset.sum_pair ne,one] at b
  have h : 0<(x+1).factorization q := qp.factorization_pos_of_dvd (Nat.succ_ne_zero _) hit
  have k : 0<(z+1).factorization q := qp.factorization_pos_of_dvd (Nat.succ_ne_zero _) zd
  omega
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def absentSevenList (p : ℕ) : Finset ℕ :=
  if p=13 then {19,31,37,43,49,61,67} else {13,31,37,43,49,61,67}
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem absent_seven_bound : ∀p∈([13,19]:List ℕ),let E:=absentSevenList p
    (∀x∈List.range 73,3<x.minFac → x.primeFactorsList.all (·==x.minFac)=true →
      x.minFac≠5 → x≠7 → x≠p → ¬3∣x+1 → x∈E) ∧
    (∀x∈E,0<x ∧ x≤73) ∧ upperBlockWeight 512*upperBlockWeight 3*(upperBlockWeight 5*
      (upperBlockWeight 73^8*∏x∈E,upperBlockWeight x/upperBlockWeight 73))<2 := by decide +kernel
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eleven_no_seven_pair {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (count : n.primeFactors.card=11) (missing : 7∉otherBlocks n) :
    13∈otherBlocks n ∧ 19∈otherBlocks n := by
  classical
  obtain ⟨three,sc,cap⟩:=eleven_blocks good count
  have e3:=eleven_three_exact good count
  have e5:=eleven_five_exact good count
  have five:=exact_mem_other (n:=n) (by decide : Nat.Prime 5) (by decide) (by decide) e5
  let T:=(otherBlocks n).erase 5
  have tc : T.card≤8 := by dsimp [T]; rw [Finset.card_erase_of_mem five]; omega
  rw [e3,pow_one,←Finset.mul_prod_erase _ _ five] at cap
  have fit:=eleven_prefix_fits good three (e:=1) (fun _ => e3.symm)
  have must (p : ℕ) (pm : p∈([13,19]:List ℕ)) : p∈otherBlocks n := by
    by_contra no
    obtain ⟨tab,listed,lt⟩:=absent_seven_bound p pm
    have rank:=upper_weight_product T (absentSevenList p) (by decide : 0<73) tc (by
      intro x xm off
      by_contra! low
      obtain ⟨ne,m⟩:=Finset.mem_erase.mp xm
      have f:=fit x m
      have n5 : x.minFac≠5 := by
        intro h
        have eq:=block_base (others_sub m)
        exact ne (by simpa only [h,block,e5,pow_one] using eq.symm)
      have clean:=other_successor_coprime good Nat.prime_three (by decide) e3 (others_sub m) (others_sub five) ne (by decide)
      exact off (tab x (List.mem_range.mpr low) f.1 f.2.1 n5 (fun h => missing (h ▸ m))
        (fun h => no (h ▸ m)) clean)) listed
    exact lt.not_ge (cap.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl rank)))
  exact ⟨must 13 (by decide),must 19 (by decide)⟩
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eleven_binary_mod_four {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (count : n.primeFactors.card=11) (nineteen : 19∈otherBlocks n) : padicValNat 2 n%4=0 := by
  have even:=eleven_binary_even good count
  have low:=prime_count_by_binary_exponent good
  have two : 2∈n.primeFactors := Nat.prime_two.mem_primeFactors
    (by by_contra nd; have := padicValNat.eq_zero_of_not_dvd nd; omega) good.2.ne'
  have e5:=eleven_five_exact good count
  have e19:=exact_prime_block (by decide : Nat.Prime 19) (others_sub nineteen)
  have nm : 19∈n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide,
    Finsupp.mem_support_iff.mpr (show n.factorization 19≠0 by omega)⟩
  by_contra! bad
  have rem : padicValNat 2 n%4=2 := by omega
  let f:=fun p => (p^n.factorization p+1).factorization 5
  have sum : (∑p∈n.primeFactors,f p)=1 := (total good (by decide : Nat.Prime 5) (by decide)).trans e5
  rw [←Finset.add_sum_erase _ _ two] at sum
  have part:=Finset.single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) nm
  have k : f 19=1 := by simp only [f,e19,pow_one]; decide +kernel
  have cyc : 2^padicValNat 2 n ≡ 4 [MOD 5] := by
    simpa only [one_mul,zero_add,rem,show (2:ℕ)^2=4 by decide] using scaled_power_period (C:=1) (x:=2) (s:=0) (M:=5)
      (by decide : 0<4) (by decide) (padicValNat 2 n)
  have dv : 5∣2^padicValNat 2 n+1 := by rw [Nat.dvd_iff_mod_eq_zero]; change 2^padicValNat 2 n%5=4 at cyc; omega
  have val : 0<f 2 := by
    dsimp only [f]; rw [Nat.factorization_def _ Nat.prime_two]
    exact (by decide : Nat.Prime 5).factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
  omega
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def fixedFour : Finset ℕ := {3,5,13,19}
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def forkPrimes : List ℕ := [31,37,43,61]
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def forkEligible (i x : ℕ) : Bool :=
  decide (5≤x ∧ x%3=1 ∧ x.minFac∉fixedFour ∧ x≠7 ∧ ¬5∣x+1 ∧ x≠i) && TenFive.candidate x
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def forkRows (i : ℕ) := (List.range' 5 2996).filter (forkEligible i)
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem no_seven_intervals : ∀i∈forkPrimes,TenFive.closed (forkRows i) 6 6720 3705 0=true := by decide +kernel
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem no_seven_four {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (count : n.primeFactors.card=11) (missing : 7∉otherBlocks n) :
    ∀i∈forkPrimes,i∈actualBlocks n := by
  classical
  have ⟨p13,p19⟩:=eleven_no_seven_pair good count missing
  have ⟨e3,e5,even⟩:=eleven_restrictions good count
  have e13:=exact_prime_block (by decide : Nat.Prime 13) (others_sub p13)
  have e19:=exact_prime_block (by decide : Nat.Prime 19) (others_sub p19)
  have factor (p : ℕ) (m : p∈fixedFour) : n.factorization p=1 := by
    simp only [fixedFour,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl <;> assumption
  have sub : fixedFour⊆actualBlocks n := by
    intro p m
    have pp : ∀q∈fixedFour,Nat.Prime q ∧ q≠2 := by decide
    have eq:=factor p m
    exact Finset.mem_image.mpr ⟨p,Finset.mem_erase.mpr ⟨(pp p m).2,Finsupp.mem_support_iff.mpr (show n.factorization p≠0 by omega)⟩,
      by simp [block,eq]⟩
  let a:=padicValNat 2 n
  have big : 12≤a := by
    have l:=prime_count_by_binary_exponent good
    have r:=eleven_binary_mod_four good count p19
    dsimp [a]; omega
  have two : 2∈n.primeFactors := Nat.prime_two.mem_primeFactors
    (by by_contra no; have := padicValNat.eq_zero_of_not_dvd no; dsimp [a] at big; omega) good.2.ne'
  let S:=actualBlocks n
  let T:=S \ fixedFour
  have tc : T.card=6 := by
    dsimp [T]
    rw [Finset.card_sdiff_of_subset sub,show fixedFour.card=4 by decide]
    dsimp [S,actualBlocks]
    rw [Finset.card_image_of_injOn (block_inj n),sources,Finset.card_erase_of_mem two,count]
  have bud:=block_budget good Nat.prime_three (by decide) T (Finset.sdiff_subset : T⊆S)
  rw [e3] at bud
  have paid : 0+(∑x∈T,TenFive.charge x)≤1 := by
    rw [Nat.zero_add]
    apply le_trans (Finset.sum_le_sum _) bud
    intro x _
    dsimp [TenFive.charge]; split
    · rename_i d; exact Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) d
    · exact Nat.zero_le _
  intro i hm
  by_contra no
  have shape {x : ℕ} (xm : x∈T) : forkEligible i x=true ∧ 0<x ∧ TenFive.candidate x=true := by
    obtain ⟨xs,off⟩:=Finset.mem_sdiff.mp xm
    obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp xs
    obtain ⟨pp,p2,pos,fac⟩:=source_spec pm
    have notbase : p∉fixedFour := by
      intro h
      exact off (by simpa only [block,factor p h,pow_one] using h)
    have p3 : p≠3 := by rintro rfl; exact notbase (by decide)
    have p4 : p≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) pp
    have := pp.two_le
    have b5 : 5≤block n p := (show 5≤p by omega).trans (Nat.le_self_pow pos.ne' p)
    have ne5 : block n p≠5 := fun eq => off (eq ▸ (by decide : 5∈fixedFour))
    have ne19 : block n p≠19 := fun eq => off (eq ▸ (by decide : 19∈fixedFour))
    have ne7 : block n p≠7 := fun eq => missing (Finset.mem_image.mpr ⟨p,Finset.mem_erase.mpr ⟨p3,pm⟩,eq⟩)
    have clean:=other_successor_coprime good Nat.prime_three (by decide) e3 xs (sub (by decide : 5∈fixedFour)) ne5 (by decide)
    have clean5:=other_successor_coprime good (by decide : Nat.Prime 5) (by decide) e5 xs (others_sub p19) ne19 (by decide)
    have nx : ¬3∣block n p := fun h => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp
      (Nat.prime_three.dvd_of_dvd_pow h)).symm
    rw [Nat.dvd_iff_mod_eq_zero] at nx clean
    have residue : block n p%3=1 := by omega
    have all : (block n p).primeFactorsList.all (·==(block n p).minFac)=true := by
      rw [fac,block,pp.primeFactorsList_pow,List.all_eq_true]
      exact fun q m => beq_iff_eq.mpr (List.eq_of_mem_replicate m)
    have odd : (block n p)%2=1 := Nat.odd_iff.mp ((pp.odd_of_ne_two p2).pow (n:=n.factorization p))
    have cand : TenFive.candidate (block n p)=true := by simp [TenFive.candidate,all,odd]
    refine ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,cand⟩,by omega,cand⟩
    rw [fac]
    exact ⟨b5,residue,notbase,ne7,clean5,fun eq => no (eq ▸ xs)⟩
  have bal:=block_balance good two
  change (2^a+1)*(∏x∈S,(x+1))=2*2^a*(∏x∈S,x) at bal
  rw [←Finset.prod_sdiff (f:=fun x => x+1) sub,←Finset.prod_sdiff (f:=fun x => x) sub] at bal
  have num : (∏x∈fixedFour,(x+1))=6720 := by decide +kernel
  have den : (∏x∈fixedFour,x)=3705 := by decide +kernel
  apply TenFive.closed_excludes big even (forkRows i) T 6 6720 3705 0 tc (by decide) (by decide)
      (fun x xm => (shape xm).2) paid _ _ _ _ (no_seven_intervals i hm)
  · intro x xm
    by_cases hi : 3001≤x
    · exact Or.inl hi
    · have h:=(shape xm).1
      have lo : 5≤x := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).1
      exact Or.inr (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨lo,by omega⟩,h⟩)
  · intro x xm
    have h:=(List.mem_range'_1.mp (List.mem_filter.mp xm).1).2; omega
  · exact (List.pairwise_lt_range' 1).filter _
  · change (2^a+1)*((∏x∈T,(x+1))*∏x∈fixedFour,(x+1))=2*2^a*((∏x∈T,x)*∏x∈fixedFour,x) at bal
    rw [num,den] at bal
    simpa only [Nat.mul_right_comm,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bal
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem seven_noncontributing_base (p : ℕ) (pm : p∈([2,7,11]:List ℕ)) (e : ℕ) : ¬7∣p^e+1 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  by_cases hp : p=7
  · subst p
    cases e with
    | zero => decide
    | succ e => rw [pow_succ,Nat.add_mod,Nat.mul_mod]; simp
  · have tab : ∀q∈([2,7,11]:List ℕ),q≠7 → 1*q^(0+3) ≡ 1*q^0 [MOD 7] ∧
        ∀k∈List.range 3,q^k%7≠6 := by decide +kernel
    obtain ⟨per,never⟩:=tab p pm hp
    have h:=scaled_power_period (C:=1) (x:=p) (s:=0) (M:=7) (by decide : 0<3) per e
    simp only [one_mul,zero_add] at h
    have k:=never (e%3) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    change p^e%7=p^(e%3)%7 at h
    omega
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eleven_seven_exact {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (count : n.primeFactors.card=11) : n.factorization 7=1 := by
  classical
  by_contra notone
  have missing : 7∉otherBlocks n := fun hit => notone (exact_prime_block (by decide) (others_sub hit))
  have ⟨a13,a19⟩:=eleven_no_seven_pair good count missing
  have four:=no_seven_four good count missing
  have e3:=eleven_three_exact good count
  have e5:=eleven_five_exact good count
  have e13:=exact_prime_block (by decide : Nat.Prime 13) (others_sub a13)
  have e19:=exact_prime_block (by decide : Nat.Prime 19) (others_sub a19)
  let F : Finset ℕ:={3,5,13,19,31,37,43,61}
  have exacts (p : ℕ) (m : p∈F) : n.factorization p=1 := by
    have sp : p∈fixedFour ∨ p∈forkPrimes := by simpa [F,fixedFour,forkPrimes,or_assoc] using m
    rcases sp with m|m
    · simp only [fixedFour,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl|rfl <;> assumption
    · have primes : ∀q∈forkPrimes,Nat.Prime q := by decide
      exact exact_prime_block (primes p m) (four p m)
  have p43 : 43∈actualBlocks n := four 43 (by decide)
  have successor {x q : ℕ} (m : x∈actualBlocks n) (pr : q.Prime) (q2 : q≠2) (d : q∣x+1) : q∈n.primeFactors := by
    obtain ⟨p,pm,eq⟩:=Finset.mem_image.mp m
    exact pr.mem_primeFactors (block_dvd good (Finset.mem_erase.mp pm).2 pr q2 (show q∣block n p+1 from eq ▸ d)) good.2.ne'
  have seven:=successor (others_sub a13) (by decide : Nat.Prime 7) (by decide) (by decide)
  have eleven:=successor p43 (by decide : Nat.Prime 11) (by decide) (by decide)
  have l:=prime_count_by_binary_exponent good
  have two : 2∈n.primeFactors := Nat.prime_two.mem_primeFactors
    (by by_contra nd; have := padicValNat.eq_zero_of_not_dvd nd; omega) good.2.ne'
  let G:={2,7,11}∪F
  have supp : n.primeFactors=G := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro p m
      obtain h|h:=Finset.mem_union.mp m
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl|rfl|rfl <;> assumption
      · exact Finsupp.mem_support_iff.mpr (show n.factorization p≠0 by rw [exacts p h]; decide)
    · rw [count]; decide
  let f (p : ℕ):=(p^n.factorization p+1).factorization 7
  have sum : (∑p∈G,f p)=n.factorization 7 := by simpa only [←supp,f] using total good (by decide : Nat.Prime 7) (by decide)
  have compare : (∑p∈G,f p)=∑p∈G,(if p=13 then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro p pm
    obtain h|h:=Finset.mem_union.mp pm
    · have pl : p∈([2,7,11]:List ℕ) := by simpa using h
      have d:=seven_noncontributing_base p pl (n.factorization p)
      have ne : p≠13 := by intro eq; subst p; exact (by decide : 13∉([2,7,11]:List ℕ)) pl
      simp [f,ne,Nat.factorization_eq_zero_of_not_dvd d]
    · have tab : ∀q∈F,(q+1).factorization 7=(if q=13 then 1 else 0) := by decide +kernel
      simpa only [f,exacts p h,pow_one] using tab p h
  have val : (∑p∈G,(if p=13 then 1 else 0):ℕ)=1 := by decide
  exact notone (sum.symm.trans (compare.trans val))
open FiveRoster in

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eleven_exact_small_primes {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (count : n.primeFactors.card=11) :
    n.factorization 3=1 ∧ n.factorization 5=1 ∧ n.factorization 7=1 ∧
      12≤padicValNat 2 n ∧ padicValNat 2 n%2=0 := by
  obtain ⟨e3,e5,even⟩:=eleven_restrictions good count
  have e7:=eleven_seven_exact good count
  exact ⟨e3,e5,e7,eleven_binary_lower_seven good count e7,even⟩
end UnitaryPerfectExterior.Eleven

namespace UnitaryPerfectExterior.Eleven
open FiveRoster
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def fixedSmall : Finset ℕ := {3,5,7}
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def largeHeads : List ℕ := [37,43,61]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def largeEligible (i x : ℕ) : Bool :=
  decide (5≤x ∧ x%3=1 ∧ x.minFac∉fixedSmall ∧ x≠13 ∧ x≠19 ∧ x≠31 ∧ x≠i) && TenFive.candidate x
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def largeRows (i : ℕ) := (List.range' 5 2996).filter (largeEligible i)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem large_intervals : ∀i∈largeHeads,TenFive.closed (largeRows i) 7 192 105 0=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eleven_large_heads {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (count : n.primeFactors.card=11) (no13 : 13∉actualBlocks n)
    (no19 : 19∉actualBlocks n) (no31 : 31∉actualBlocks n) :
    ∀i∈largeHeads,i∈actualBlocks n := by
  classical
  have ⟨e3,e5,e7,lower,even⟩:=eleven_exact_small_primes good count
  have factor (p : ℕ) (m : p∈fixedSmall) : n.factorization p=1 := by
    simp only [fixedSmall,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> assumption
  have sub : fixedSmall⊆actualBlocks n := by
    intro p m
    have pp : ∀q∈fixedSmall,Nat.Prime q ∧ q≠2 := by decide
    have eq:=factor p m
    exact Finset.mem_image.mpr ⟨p,Finset.mem_erase.mpr ⟨(pp p m).2,Finsupp.mem_support_iff.mpr (show n.factorization p≠0 by omega)⟩,
      by simp [block,eq]⟩
  let a:=padicValNat 2 n
  have big : 12≤a := lower
  have two : 2∈n.primeFactors := Nat.prime_two.mem_primeFactors
    (by by_contra no; have := padicValNat.eq_zero_of_not_dvd no; dsimp [a] at big; omega) good.2.ne'
  let S:=actualBlocks n
  let T:=S \ fixedSmall
  have tc : T.card=7 := by
    dsimp [T]
    rw [Finset.card_sdiff_of_subset sub,show fixedSmall.card=3 by decide]
    dsimp [S,actualBlocks]
    rw [Finset.card_image_of_injOn (block_inj n),sources,Finset.card_erase_of_mem two,count]
  have bud:=block_budget good Nat.prime_three (by decide) T (Finset.sdiff_subset : T⊆S)
  rw [e3] at bud
  have paid : 0+(∑x∈T,TenFive.charge x)≤1 := by
    rw [Nat.zero_add]
    apply le_trans (Finset.sum_le_sum _) bud
    intro x _
    dsimp [TenFive.charge]; split
    · rename_i d; exact Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) d
    · exact Nat.zero_le _
  intro i hm
  by_contra no
  have shape {x : ℕ} (xm : x∈T) : largeEligible i x=true ∧ 0<x ∧ TenFive.candidate x=true := by
    obtain ⟨xs,off⟩:=Finset.mem_sdiff.mp xm
    obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp xs
    obtain ⟨pp,p2,pos,fac⟩:=source_spec pm
    have notbase : p∉fixedSmall := by
      intro h
      exact off (by simpa only [block,factor p h,pow_one] using h)
    have p3 : p≠3 := by rintro rfl; exact notbase (by decide)
    have p4 : p≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) pp
    have := pp.two_le
    have b5 : 5≤block n p := (show 5≤p by omega).trans (Nat.le_self_pow pos.ne' p)
    have ne5 : block n p≠5 := fun eq => off (eq ▸ (by decide : 5∈fixedSmall))
    have clean:=other_successor_coprime good Nat.prime_three (by decide) e3 xs (sub (by decide : 5∈fixedSmall)) ne5 (by decide)
    have nx : ¬3∣block n p := fun h => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp
      (Nat.prime_three.dvd_of_dvd_pow h)).symm
    rw [Nat.dvd_iff_mod_eq_zero] at nx clean
    have residue : block n p%3=1 := by omega
    have all : (block n p).primeFactorsList.all (·==(block n p).minFac)=true := by
      rw [fac,block,pp.primeFactorsList_pow,List.all_eq_true]
      exact fun q m => beq_iff_eq.mpr (List.eq_of_mem_replicate m)
    have odd : (block n p)%2=1 := Nat.odd_iff.mp ((pp.odd_of_ne_two p2).pow (n:=n.factorization p))
    have cand : TenFive.candidate (block n p)=true := by simp [TenFive.candidate,all,odd]
    refine ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,cand⟩,by omega,cand⟩
    rw [fac]
    exact ⟨b5,residue,notbase,fun eq => no13 (eq ▸ xs),fun eq => no19 (eq ▸ xs),fun eq => no31 (eq ▸ xs),fun eq => no (eq ▸ xs)⟩
  have bal:=block_balance good two
  change (2^a+1)*(∏x∈S,(x+1))=2*2^a*(∏x∈S,x) at bal
  rw [←Finset.prod_sdiff (f:=fun x => x+1) sub,←Finset.prod_sdiff (f:=fun x => x) sub] at bal
  have num : (∏x∈fixedSmall,(x+1))=192 := by decide +kernel
  have den : (∏x∈fixedSmall,x)=105 := by decide +kernel
  apply TenFive.closed_excludes big even (largeRows i) T 7 192 105 0 tc (by decide) (by decide)
      (fun x xm => (shape xm).2) paid _ _ _ _ (large_intervals i hm)
  · intro x xm
    by_cases hi : 3001≤x
    · exact Or.inl hi
    · have h:=(shape xm).1
      have lo : 5≤x := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).1
      exact Or.inr (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨lo,by omega⟩,h⟩)
  · intro x xm
    have h:=(List.mem_range'_1.mp (List.mem_filter.mp xm).1).2; omega
  · exact (List.pairwise_lt_range' 1).filter _
  · change (2^a+1)*((∏x∈T,(x+1))*∏x∈fixedSmall,(x+1))=2*2^a*((∏x∈T,x)*∏x∈fixedSmall,x) at bal
    rw [num,den] at bal
    simpa only [Nat.mul_right_comm,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bal
end UnitaryPerfectExterior.Eleven
namespace UnitaryPerfectExterior.Eleven
open FiveRoster
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def tenBases : Finset ℕ := {2,3,5,7,11,19,31,37,43,61}
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def exactSix : Finset ℕ := {3,5,7,37,43,61}
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def minBlock (d : Bool) (p : ℕ) :=
  if p=2 then 4096 else if p=11 ∨ p=31 then p^2 else if p=19 then (if d then 361 else 6859) else p
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
def lastFloor (d : Bool) : ℕ := if d then 181 else 71
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eleven_small_fork {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (count : n.primeFactors.card=11) : n.factorization 13=1 ∨ n.factorization 19=1 ∨ n.factorization 31=1 := by
  classical
  by_contra! none
  have no13 : 13∉actualBlocks n := fun m => none.1 (exact_prime_block (by decide) m)
  have no19 : 19∉actualBlocks n := fun m => none.2.1 (exact_prime_block (by decide) m)
  have no31 : 31∉actualBlocks n := fun m => none.2.2 (exact_prime_block (by decide) m)
  have heads:=eleven_large_heads good count no13 no19 no31
  obtain ⟨e3,e5,e7,exp,_⟩:=eleven_exact_small_primes good count
  have exacts (p : ℕ) (m : p∈exactSix) : n.factorization p=1 := by
    have sp : p=3 ∨ p=5 ∨ p=7 ∨ p∈largeHeads := by simpa [exactSix,largeHeads,or_assoc] using m
    rcases sp with rfl|rfl|rfl|sp
    · exact e3
    · exact e5
    · exact e7
    · have prime : ∀q∈largeHeads,Nat.Prime q := by decide
      exact exact_prime_block (prime p sp) (heads p sp)
  have succMem {x q : ℕ} (m : x∈actualBlocks n) (pr : q.Prime) (q2 : q≠2) (dv : q∣x+1) : q∈n.primeFactors := by
    obtain ⟨r,rm,eq⟩:=Finset.mem_image.mp m
    exact pr.mem_primeFactors (block_dvd good (Finset.mem_erase.mp rm).2 pr q2 (show q∣block n r+1 from eq ▸ dv)) good.2.ne'
  have m11:=succMem (heads 43 (by decide)) (by decide : Nat.Prime 11) (by decide) (by decide)
  have m19:=succMem (heads 37 (by decide)) (by decide : Nat.Prime 19) (by decide) (by decide)
  have m31:=succMem (heads 61 (by decide)) (by decide : Nat.Prime 31) (by decide) (by decide)
  have two : 2∈n.primeFactors := Nat.prime_two.mem_primeFactors
    (by by_contra nd; have := padicValNat.eq_zero_of_not_dvd nd; omega) good.2.ne'
  have sub : tenBases⊆n.primeFactors := by
    intro p pm
    have sp : ∀q∈tenBases,q=2 ∨ q=11 ∨ q=19 ∨ q=31 ∨ q∈exactSix := by decide
    rcases sp p pm with rfl|rfl|rfl|rfl|m <;> first | assumption | exact Finsupp.mem_support_iff.mpr (show n.factorization _≠0 by rw [exacts _ m]; decide)
  have one : (n.primeFactors \ tenBases).card=1 := by rw [Finset.card_sdiff_of_subset sub,count]; decide
  obtain ⟨p,sp⟩:=Finset.card_eq_one.mp one
  have pm : p∈n.primeFactors \ tenBases := sp ▸ Finset.mem_singleton_self p
  have outside {q : ℕ} (m : q∈n.primeFactors) (off : q∉tenBases) : q=p :=
    Finset.mem_singleton.mp (sp ▸ (Finset.mem_sdiff.mpr ⟨m,off⟩ : q∈n.primeFactors \ tenBases))
  obtain ⟨pn,off⟩:=Finset.mem_sdiff.mp pm
  have p2 : p≠2 := by rintro rfl; exact off (by decide)
  have p3 : p≠3 := by rintro rfl; exact off (by decide)
  have ps : p∈sources n := Finset.mem_erase.mpr ⟨p2,pn⟩
  let x:=block n p
  have xm : x∈otherBlocks n := Finset.mem_image.mpr ⟨p,Finset.mem_erase.mpr ⟨p3,ps⟩,rfl⟩
  have xf : x.minFac=p := (source_spec ps).2.2.2
  have five:=exact_mem_other (n:=n) (by decide : Nat.Prime 5) (by decide) (by decide) e5
  have x5 : x≠5 := by intro eq; rw [eq] at xf; exact off (xf ▸ (by decide +kernel : Nat.minFac 5∈tenBases))
  have clean:=other_successor_coprime good Nat.prime_three (by decide) e3 (others_sub xm) (others_sub five) x5 (by decide)
  have floor : 71≤x := by
    by_contra! low
    have f:=eleven_prefix_fits good (eleven_blocks good count).1 (e:=1) (fun _ => e3.symm) x xm
    have tab : ∀v∈List.range 71,3<v.minFac → v.primeFactorsList.all (·==v.minFac)=true → v.minFac∉tenBases →
      ¬3∣v+1 → v≠13 → v=67 := by decide +kernel
    have eq:=tab x (List.mem_range.mpr low) f.1 f.2.1 (xf ▸ off) clean (fun eq => no13 (eq ▸ others_sub xm))
    have other:=outside (succMem (eq ▸ others_sub xm : 67∈actualBlocks n) (by decide : Nat.Prime 17) (by decide) (by decide)) (by decide)
    rw [eq,←other] at xf
    exact (by decide +kernel : Nat.minFac 67≠17) xf
  have e11 : 2≤n.factorization 11 := by
    have pos : n.factorization 11≠0 := Finsupp.mem_support_iff.mp m11
    by_contra! sm
    have ex : n.factorization 11=1 := by omega
    have m:=exact_mem_other (n:=n) (by decide : Nat.Prime 11) (by decide) (by decide) ex
    have res:=eleven_supplier_residue good count m (by decide)
    contradiction
  have e19 : 2≤n.factorization 19 := by have pos : n.factorization 19≠0 := Finsupp.mem_support_iff.mp m19; omega
  have e31 : 2≤n.factorization 31 := by have pos : n.factorization 31≠0 := Finsupp.mem_support_iff.mp m31; omega
  let d:=decide (n.factorization 19=2)
  have extra : lastFloor d≤x := by
    by_cases eq : n.factorization 19=2
    · have yy : 361∈actualBlocks n := Finset.mem_image.mpr ⟨19,Finset.mem_erase.mpr ⟨by decide,m19⟩,by simp [block,eq]⟩
      have pp:=outside (succMem yy (by decide : Nat.Prime 181) (by decide) (by decide)) (by decide)
      have pos:=(source_spec ps).2.2.1
      calc
        lastFloor d = 181 := by simp [d,eq,lastFloor]
        _ = p := pp
        _ ≤ x := Nat.le_self_pow pos.ne' p
    · simpa [d,eq,lastFloor] using floor
  have weight (q : ℕ) (m : q∈tenBases) : upperBlockWeight (block n q)≤upperBlockWeight (minBlock d q) := by
    have pos : ∀b : Bool,∀u∈tenBases,0 < minBlock b u := by decide
    apply upperBlockWeight_anti (pos d q m)
    have cs : ∀u∈tenBases,u=2 ∨ u=11 ∨ u=31 ∨ u=19 ∨ u∈exactSix := by decide
    rcases cs q m with rfl|rfl|rfl|rfl|h
    · simpa [minBlock,block,Nat.factorization_def n Nat.prime_two] using Nat.pow_le_pow_right (by decide : 0<2) exp
    · simpa [minBlock,block] using Nat.pow_le_pow_right (by decide : 0<11) e11
    · simpa [minBlock,block] using Nat.pow_le_pow_right (by decide : 0<31) e31
    · by_cases eq : n.factorization 19=2
      · simp [minBlock,block,d,eq]
      · simpa [minBlock,block,d,eq] using Nat.pow_le_pow_right (by decide : 0<19) (by omega : 3≤n.factorization 19)
    · have form : ∀b : Bool,∀u∈exactSix,minBlock b u=u := by decide
      simp [form d q h,block,exacts q h]
  have all:=weight_exact_product good
  rw [←Finset.prod_sdiff (f:=fun q => upperBlockWeight (q^n.factorization q)) sub,sp,Finset.prod_singleton] at all
  have num : ∀b : Bool,upperBlockWeight (lastFloor b)*(∏q∈tenBases,upperBlockWeight (minBlock b q))<2 := by decide +kernel
  have fp : ∀b : Bool,0<lastFloor b := by decide
  exact (num d).not_ge (all.symm.le.trans (mul_le_mul' (upperBlockWeight_anti (fp d) extra) (Finset.prod_le_prod' weight)))
end UnitaryPerfectExterior.Eleven

namespace UnitaryPerfectExterior.FiveRoster.ThreeHeadBounds
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem positive_tail_gap {T : Finset ℕ} {P Q : ℕ} (ne : T.Nonempty)
    (pp : 0<P) (pos : ∀x∈T,0<x)
    (bal : P*(∏x∈T,(x+1))=2*Q*(∏x∈T,x)) : P<2*Q := by
  obtain ⟨z,zm⟩:=ne
  let R:=T.erase z
  have rp : 0<∏x∈R,x:=Finset.prod_pos (fun x m => pos x (Finset.mem_erase.mp m).2)
  have more : (∏x∈R,x)≤∏x∈R,(x+1):=Finset.prod_le_prod' (fun x _ => Nat.le_succ x)
  rw [←Finset.mul_prod_erase T (fun x => x+1) zm,←Finset.mul_prod_erase T (fun x => x) zm] at bal
  have gt : z*(∏x∈R,x)<(z+1)*(∏x∈R,(x+1)) :=
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self z) rp).trans_le (Nat.mul_le_mul_left _ more)
  by_contra! bad
  have lt:=Nat.mul_lt_mul_of_pos_left gt pp
  have le:=Nat.mul_le_mul_right (z*(∏x∈R,x)) bad
  change P*((z+1)*(∏x∈R,(x+1)))=2*Q*(z*(∏x∈R,x)) at bal
  omega
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem tail_has_below {T : Finset ℕ} {P Q L k : ℕ} (pos : ∀x∈T,0<x)
    (card : T.card≤k) (bal : P*(∏x∈T,(x+1))=2*Q*(∏x∈T,x))
    (tooLow : P*(L+1)^k<2*Q*L^k) : ∃x∈T,x<L := by
  by_contra! lower
  have h:=tail_ratio card lower
  let v:=∏x∈T,x
  have vp : 0<v:=Finset.prod_pos pos
  have le : 2*Q*L^k*v≤P*(L+1)^k*v := calc
    _ = (2*Q*v)*L^k := by ring
    _ = P*(L^k*(∏x∈T,(x+1))) := by dsimp [v]; rw [←bal]; ring
    _ ≤ P*((L+1)^k*v) := Nat.mul_le_mul_left _ h
    _ = _ := by ring
  exact (Nat.mul_lt_mul_of_pos_right tooLow vp).not_ge le
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem tail_has_small {T : Finset ℕ} {P Q : ℕ} (ne : T.Nonempty) (card : T.card≤7)
    (pp : 0<P) (qp : 0<Q) (pos : ∀x∈T,0<x) (bal : P*(∏x∈T,(x+1))=2*Q*(∏x∈T,x)) :
    ∃x∈T,x≤18*Q := by
  let L:=18*Q+1
  have lower : 14≤L := by dsimp [L]; omega
  have approx : (L+1)^7≤(L+9)*L^6 := by
    obtain ⟨u,hu⟩:=Nat.exists_eq_add_of_le lower
    rw [hu]
    ring_nf
    omega
  have gap:=positive_tail_gap ne pp pos bal
  have strict : P*(L+9)<2*Q*L := by
    have h:=Nat.mul_le_mul_right L (show P+1≤2*Q by omega)
    have nine : 9*P<L := by dsimp [L]; omega
    nlinarith only [h,nine]
  have small : P*(L+1)^7<2*Q*L^7 := calc
    _ ≤ P*((L+9)*L^6) := Nat.mul_le_mul_left P approx
    _ = (P*(L+9))*L^6 := by ring
    _ < (2*Q*L)*L^6 := Nat.mul_lt_mul_of_pos_right strict (pow_pos (by omega : 0<L) _)
    _ = _ := by ring
  obtain ⟨x,xm,hx⟩:=tail_has_below pos card bal small
  exact ⟨x,xm,Nat.le_of_lt_succ hx⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem tail_factor_maximum {T : Finset ℕ} {P Q k : ℕ} (card : T.card=k+1) (size : T.card≤7)
    (pp : 0<P) (qp : 0<Q) (pos : ∀x∈T,0<x) (bal : P*(∏x∈T,(x+1))=2*Q*(∏x∈T,x)) :
    ∀z∈T,z≤(18*Q)^(2^k) := by
  classical
  induction k generalizing T P Q with
  | zero =>
    obtain ⟨z,rfl⟩:=Finset.card_eq_one.mp card
    obtain ⟨x,hx,sm⟩:=tail_has_small (Finset.singleton_nonempty _) size pp qp pos bal
    simpa using (show z≤18*Q from (Finset.mem_singleton.mp hx) ▸ sm)
  | succ k ih =>
    have ne : T.Nonempty:=Finset.card_pos.mp (by omega)
    obtain ⟨x,xm,sm⟩:=tail_has_small ne size pp qp pos bal
    let R:=T.erase x
    have rc : R.card=k+1 := by dsimp [R]; rw [Finset.card_erase_of_mem xm,card]; omega
    have rb:=bal
    rw [←Finset.mul_prod_erase T (fun x => x+1) xm,←Finset.mul_prod_erase T (fun x => x) xm] at rb
    have rb' : (P*(x+1))*(∏z∈R,(z+1))=2*(Q*x)*(∏z∈R,z) := by simpa only [R,Nat.mul_assoc] using rb
    intro z zm
    by_cases same : z=x
    · exact same ▸ sm.trans (Nat.le_self_pow (Nat.two_pow_pos _).ne' _)
    · have le:=ih rc (by omega) (Nat.mul_pos pp (Nat.succ_pos _)) (Nat.mul_pos qp (pos x xm))
        (fun z m => pos z (Finset.mem_erase.mp m).2) rb' z (Finset.mem_erase.mpr ⟨same,zm⟩)
      have step : 18*(Q*x)≤(18*Q)^2 := by simpa only [pow_two,Nat.mul_assoc] using Nat.mul_le_mul_left (18*Q) sm
      exact le.trans (calc
        _ ≤ ((18*Q)^2)^(2^k) := Nat.pow_le_pow_left step _
        _ = _ := by rw [←pow_mul,pow_succ 2 k,Nat.mul_comm 2 (2^k)])
end UnitaryPerfectExterior.FiveRoster.ThreeHeadBounds
namespace UnitaryPerfectExterior.Eleven.ThreeHeads
open FiveRoster FiveRoster.ThreeHeadBounds
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
private theorem seven_factor_cap {T : Finset ℕ} {P Q U : ℕ} (tc : T.card=7)
    (pp : 0<P) (qp : 0<Q) (pos : ∀x∈T,0<x) (bal : P*(∏x∈T,(x+1))=2*Q*(∏x∈T,x))
    (usmall : U<2^494) (first : P*(U+2)^7<2*Q*(U+1)^7)
    (off : 17∉T) (second : ∀x∈List.range (U+1),x≠17 → 0<x → P*(x+1)<2*(Q*x) →
      let L:=107100000/(Q*x)+1
      (P*(x+1))*(L+1)^6<2*(Q*x)*L^6) : ∀z∈T,z<2^494 := by
  classical
  obtain ⟨x,xm,xlow⟩:=tail_has_below pos tc.le bal (L:=U+1) first
  let R:=T.erase x
  have rc : R.card=6 := by dsimp [R]; rw [Finset.card_erase_of_mem xm,tc]
  have rp (z : ℕ) (zm : z∈R) : 0<z:=pos _ (Finset.mem_erase.mp zm).2
  have b1:=bal
  rw [←Finset.mul_prod_erase T (fun x => x+1) xm,←Finset.mul_prod_erase T (fun x => x) xm] at b1
  have b1' : (P*(x+1))*(∏w∈R,(w+1))=2*(Q*x)*(∏w∈R,w) := by simpa only [R,Nat.mul_assoc] using b1
  have gap:=positive_tail_gap (Finset.card_pos.mp (show 0<R.card by omega)) (Nat.mul_pos pp (Nat.succ_pos _)) rp b1'
  obtain ⟨y,ym,ylow⟩:=tail_has_below rp rc.le b1' (second x (List.mem_range.mpr xlow) (fun eq => off (eq ▸ xm)) (pos x xm) gap)
  let S:=R.erase y
  have sc : S.card=5 := by dsimp [S]; rw [Finset.card_erase_of_mem ym,rc]
  have b2:=b1'
  rw [←Finset.mul_prod_erase R (fun x => x+1) ym,←Finset.mul_prod_erase R (fun x => x) ym] at b2
  have b2' : (P*(x+1)*(y+1))*(∏w∈S,(w+1))=2*(Q*x*y)*(∏w∈S,w) := by simpa only [S,Nat.mul_assoc] using b2
  have qx:=Nat.mul_pos qp (pos x xm)
  have qxy : Q*x*y≤107100000 := by
    rw [Nat.mul_comm (Q*x)]
    exact (Nat.le_div_iff_mul_le qx).mp (by omega)
  intro z zm
  by_cases zx : z=x
  · rw [zx]; exact (Nat.le_of_lt_succ xlow).trans_lt usmall
  by_cases zy : z=y
  · rw [zy]
    have le:=Nat.le_mul_of_pos_left y qx
    exact (le.trans qxy).trans_lt (by decide)
  have sz : z∈S:=Finset.mem_erase.mpr ⟨zy,Finset.mem_erase.mpr ⟨zx,zm⟩⟩
  have bound:=tail_factor_maximum (k:=4) sc (by omega) (by positivity : 0<P*(x+1)*(y+1))
    (Nat.mul_pos qx (rp y ym)) (fun w m => rp w (Finset.mem_erase.mp m).2) b2' z sz
  have limit : (18*107100000)^(2^4)<2^494 := by decide +kernel
  exact (bound.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 18 qxy) _)).trans_lt limit
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eleven_component_ceiling {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (count : n.primeFactors.card=11) : ∀p∈n.primeFactors,p^n.factorization p<2^494 := by
  classical
  obtain ⟨e3,e5,e7,lo,_⟩:=eleven_exact_small_primes good count
  have alt:=eleven_small_fork good count
  obtain ⟨h,hh,one⟩ : ∃h,(h=13 ∨ h=19 ∨ h=31) ∧ n.factorization h=1 := by
    rcases alt with one|one|one
    · exact ⟨13,Or.inl rfl,one⟩
    · exact ⟨19,Or.inr (Or.inl rfl),one⟩
    · exact ⟨31,Or.inr (Or.inr rfl),one⟩
  let pins : Finset ℕ:={3,5,7,h}
  have fixed (p : ℕ) (m : p∈pins) : n.factorization p=1 := by
    simp only [pins,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl <;> assumption
  have sub : pins⊆actualBlocks n := by
    intro p m
    have pr : ∀q∈pins,Nat.Prime q ∧ q≠2 := by rcases hh with rfl|rfl|rfl <;> decide +kernel
    have exp:=fixed p m
    exact Finset.mem_image.mpr ⟨p,Finset.mem_erase.mpr ⟨(pr p m).2,Finsupp.mem_support_iff.mpr
      (show n.factorization p≠0 by omega)⟩,by simp [block,exp]⟩
  have two:=Nat.prime_two.mem_primeFactors (by by_contra nd; have := padicValNat.eq_zero_of_not_dvd nd; omega) good.2.ne'
  let R:=actualBlocks n\pins
  let b:=2^padicValNat 2 n
  let T:=insert b R
  have rc : R.card=6 := by
    dsimp [R]; rw [Finset.card_sdiff_of_subset sub,show pins.card=4 by rcases hh with rfl|rfl|rfl <;> decide +kernel]
    rw [actualBlocks,Finset.card_image_of_injOn (block_inj n),sources,Finset.card_erase_of_mem two,count]
  have notMem : b∉R := by
    intro bm
    obtain ⟨p,pm,same⟩:=Finset.mem_image.mp (Finset.mem_sdiff.mp bm).1
    have sp:=source_spec pm
    have odd : Odd b:=same ▸ (sp.1.odd_of_ne_two sp.2.1).pow
    have ev : Even b:=Even.pow_of_ne_zero (by decide : Even 2) (by omega)
    exact Nat.not_even_iff_odd.mpr odd ev
  have tc : T.card=7 := by dsimp [T]; rw [Finset.card_insert_of_notMem notMem,rc]
  have pos (x : ℕ) (xm : x∈T) : 0<x := by
    rcases Finset.mem_insert.mp xm with same|rm
    · rw [same]; exact Nat.two_pow_pos _
    obtain ⟨p,pm,same⟩:=Finset.mem_image.mp (Finset.mem_sdiff.mp rm).1
    rw [←same]; exact pow_pos (source_spec pm).1.pos _
  have bal:=block_balance good two
  rw [←Finset.prod_sdiff (f:=fun x => x+1) sub,←Finset.prod_sdiff (f:=fun x => x) sub] at bal
  have bal' : (∏x∈pins,(x+1))*(∏x∈T,(x+1))=2*(∏x∈pins,x)*(∏x∈T,x) := by
    dsimp only [T]; rw [Finset.prod_insert notMem,Finset.prod_insert notMem]
    simpa only [b,R,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bal
  have bmem : b∈T:=Finset.mem_insert_self ..
  have off : 17∉T := by
    intro mem
    rcases Finset.mem_insert.mp mem with same|rm
    · have evenB : 2∣b := dvd_pow_self 2 (by omega)
      rw [←same] at evenB
      exact (by decide : ¬2∣17) evenB
    · have xm : 17∈actualBlocks n := (Finset.mem_sdiff.mp rm).1
      have five : 5∈actualBlocks n := sub (by simp [pins])
      exact other_successor_coprime good Nat.prime_three (by decide) e3 xm five (by decide) (by decide) (by decide)
  have cap : ∀z∈T,z<2^494 := by
    rcases hh with rfl|rfl|rfl
    · have p : (∏x∈pins,(x+1))=2688 := by decide
      have q : (∏x∈pins,x)=1365 := by decide
      rw [p,q] at bal'
      have reduced : 128*(∏x∈T,(x+1))=2*65*(∏x∈T,x) := by omega
      exact seven_factor_cap tc (by decide) (by decide) pos reduced (U:=450) (by decide) (by decide +kernel)
        off (by decide +kernel)
    · have p : (∏x∈pins,(x+1))=3840 := by decide
      have q : (∏x∈pins,x)=1995 := by decide
      rw [p,q] at bal'
      have reduced : 256*(∏x∈T,(x+1))=2*133*(∏x∈T,x) := by omega
      exact seven_factor_cap tc (by decide) (by decide) pos reduced (U:=182) (by decide) (by decide +kernel)
        off (by decide +kernel)
    · have p : (∏x∈pins,(x+1))=6144 := by decide
      have q : (∏x∈pins,x)=3255 := by decide
      rw [p,q] at bal'
      have reduced : 2048*(∏x∈T,(x+1))=2*1085*(∏x∈T,x) := by omega
      exact seven_factor_cap tc (by decide) (by decide) pos reduced (U:=120) (by decide) (by decide +kernel)
        off (by decide +kernel)
  intro p pm
  by_cases twoBase : p=2
  · rw [twoBase,Nat.factorization_def _ Nat.prime_two]
    exact cap b bmem
  have xm : block n p∈actualBlocks n:=Finset.mem_image.mpr ⟨p,Finset.mem_erase.mpr ⟨twoBase,pm⟩,rfl⟩
  by_cases pin : block n p∈pins
  · have small : ∀x∈pins,x<2^494 := by rcases hh with rfl|rfl|rfl <;> decide +kernel
    exact small _ pin
  · exact cap _ (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨xm,pin⟩))
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eleven_binary_ceiling {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (count : n.primeFactors.card=11) : padicValNat 2 n≤492 := by
  have lo:=(eleven_exact_small_primes good count).2.2.2.1
  have two:=Nat.prime_two.mem_primeFactors (by by_contra nd; have := padicValNat.eq_zero_of_not_dvd nd; omega) good.2.ne'
  have cap:=eleven_component_ceiling good count 2 two
  rw [Nat.factorization_def _ Nat.prime_two] at cap
  have even:=eleven_binary_even good count
  by_contra! bad
  exact cap.not_ge (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 24000 in
theorem eleven_source_profile {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (count : n.primeFactors.card=11) :
    ∃ h, (h=13 ∨ h=19 ∨ h=31) ∧ (h=19 → padicValNat 2 n%4=0) ∧
      Nonempty (SourceChain.Profile (padicValNat 2 n) h) := by
  classical
  obtain ⟨e3,e5,e7,lo,_⟩ := eleven_exact_small_primes good count
  obtain ⟨h,head,one⟩ : ∃h,(h=13 ∨ h=19 ∨ h=31) ∧ n.factorization h=1 := by
    rcases eleven_small_fork good count with one|one|one
    · exact ⟨13,Or.inl rfl,one⟩
    · exact ⟨19,Or.inr (Or.inl rfl),one⟩
    · exact ⟨31,Or.inr (Or.inr rfl),one⟩
  have two := Nat.prime_two.mem_primeFactors (by by_contra nd; have := padicValNat.eq_zero_of_not_dvd nd; omega) good.2.ne'
  refine ⟨h,head,?_,⟨{
    support := sources n
    exponent := fun p => n.factorization p
    size := by rw [sources,Finset.card_erase_of_mem two,count]
    prime := fun p hp => ⟨(source_spec hp).1,(source_spec hp).2.1⟩
    positive := fun p hp => (source_spec hp).2.2.1
    bounded := fun p hp => eleven_component_ceiling good count p (Finset.mem_erase.mp hp).2
    fixed := ?_
    balance := ?_ }⟩⟩
  · rintro rfl
    have mod4 := eleven_binary_mod_four good count (exact_mem_other (by decide : Nat.Prime 19) (by decide) (by decide) one)
    omega
  · intro p hp
    have val : n.factorization p=1 := by
      simp only [SourceChain.pins,Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> assumption
    have odd : ∀q ∈ SourceChain.pins h, q≠2 := by rcases head with rfl|rfl|rfl <;> decide +kernel
    exact ⟨Finset.mem_erase.mpr ⟨odd p hp,Finsupp.mem_support_iff.mpr (show n.factorization p ≠ 0 by omega)⟩,val⟩
  · have eq := block_balance good two
    rw [actualBlocks,Finset.prod_image (block_inj n),Finset.prod_image (block_inj n)] at eq
    exact eq
end UnitaryPerfectExterior.Eleven.ThreeHeads


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H2_R1.H1 := by
  intro n good count
  obtain ⟨h,head,phase,⟨data⟩⟩ := UnitaryPerfectExterior.Eleven.ThreeHeads.eleven_source_profile good count
  obtain ⟨_,_,_,lo,even⟩ := UnitaryPerfectExterior.Eleven.eleven_exact_small_primes good count
  exact SourceChain.excludes_profiles head lo (UnitaryPerfectExterior.Eleven.ThreeHeads.eleven_binary_ceiling good count) even phase data
