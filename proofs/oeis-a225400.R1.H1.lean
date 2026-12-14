import OMAReductions.R_oeis_a225400_R1
import Mathlib

/-! Finite proof of A225400 for all counts from 0 through 100.
Credit: @ordinarybob (Solver B).

Take a divisor B of M = 72,201,776,446,800, the least common multiple of
1 through 31. If Q and P = 2BQ-1 are prime and Q > 2B+1, a proper
nontrivial triangular divisor of T(P) must divide B. The converse holds as
well. We verify all 15,360 divisor products of M, which yield 173 nontrivial
triangular indices. The witness table then supplies B, Q and P for each
requested cardinality. Both primality and the counts are checked in Lean.
-/

namespace SolverBOrderCertificates

/-- A common element having order F modulo every prime divisor of n
forces all those divisors to exceed F. This is the Pocklington test. -/
theorem pocklington {n F b : ℕ} (n2 : 1<n) (fpos : 0<F) (size : n≤F^2)
    (full : b^F ≡ 1 [MOD n])
    (part : ∀ q : ℕ, q.Prime → q∣F → ((b^(F/q))%n-1).Coprime n) : n.Prime := by
  by_contra cmp
  let r := n.minFac
  have rp : r.Prime := Nat.minFac_prime (by omega)
  let : Fact r.Prime := ⟨rp⟩
  have rd : r∣n := Nat.minFac_dvd _
  have fe : (b:ZMod r)^F=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ r).mpr (full.of_dvd rd)
  have nz : (b:ZMod r)≠0 := by intro z;simp [z,fpos.ne'] at fe
  have ord : orderOf (b:ZMod r)=F := by
    apply orderOf_eq_of_pow_and_pow_div_prime fpos fe
    intro q qp qd eq
    have h : b^(F/q)≡1 [MOD r] := (ZMod.natCast_eq_natCast_iff _ _ r).mp (by simpa using eq)
    have hz : 1≡(b^(F/q))%n [MOD r] :=
      h.symm.trans ((Nat.mod_modEq _ n).of_dvd rd).symm
    have bad := Nat.dvd_gcd hz.dvd' rd
    rw [(part q qp qd).gcd_eq_one] at bad
    exact rp.not_dvd_one bad
  have dv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [ord] at dv
  have rr := rp.two_le
  have small := Nat.le_of_dvd (by omega : 0<r-1) dv
  have stric := Nat.pow_lt_pow_left (show F<r by omega) (by decide : (2:ℕ)≠0)
  exact stric.not_ge ((Nat.minFac_sq_le_self (by omega) cmp).trans size)

/-- Horner evaluation in base 16 permits kernel reduction of modular
powers without constructing a large ordinary power. -/
def exponent (ds : List ℕ) := ds.foldl (fun e d => e*16+d) 0
def residue (n b : ℕ) (ds : List ℕ) := ds.foldl (fun a d => (a^16*b^d)%n) 1

lemma digit_sound (n b : ℕ) (L : List ℕ) (v e : ℕ) (hv : v ≡ b^e [MOD n]) :
    L.foldl (fun a d => (a^16*b^d)%n) v ≡ b^(L.foldl (fun a d => a*16+d) e) [MOD n] := by
  induction L generalizing v e with
  | nil => exact hv
  | cons d L ih =>
    apply ih
    rw [pow_add,pow_mul]
    exact (Nat.mod_modEq _ _).trans ((hv.pow 16).mul_right _)

lemma eval_correct (n b : ℕ) (L : List ℕ) : residue n b L ≡ b^(exponent L) [MOD n] :=
  digit_sound n b L 1 0 (by rw [pow_zero])

-- Each row gives a distinct prime q, its multiplicity, and the digits of F/q.
abbrev Row := ℕ × ℕ × List ℕ
def certificate (n F b : ℕ) (full : List ℕ) (rows : List Row) : Bool :=
  decide (1<n ∧ 0<F ∧ n≤F^2 ∧ (rows.map (fun r => r.1^r.2.1)).prod=F ∧
    exponent full=F ∧ (residue n b full)%n=1) &&
  rows.all (fun r => decide (exponent r.2.2=F/r.1 ∧ ((residue n b r.2.2)%n-1).Coprime n))

theorem certificate_sound {n F b : ℕ} {full : List ℕ} {rows : List Row}
    (primes : ∀ r∈rows,r.1.Prime) (check : certificate n F b full rows = true) : n.Prime := by
  obtain ⟨h,each⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨n2,fp,sz,fac,fx,fv⟩ := of_decide_eq_true h
  apply pocklington (b:=b) n2 fp sz
  · have h := eval_correct n b full
    rw [fx] at h
    change residue n b full % n=b^F%n at h
    change b^F%n=1%n
    rwa [Nat.mod_eq_of_lt n2,←h]
  · intro q pq dq
    rw [←fac] at dq
    obtain ⟨p,hp,pdv⟩ := pq.prime.dvd_prod_iff.mp dq
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp hp
    rw [←eq] at pdv
    have same := (Nat.prime_dvd_prime_iff_eq pq (primes r hr)).mp (pq.dvd_of_dvd_pow pdv)
    obtain ⟨expOK,gcdOK⟩ := of_decide_eq_true (List.all_eq_true.mp each r hr)
    have evaluated := eval_correct n b r.2.2
    rw [expOK,←same] at evaluated
    change residue n b r.2.2%n=b^(F/q)%n at evaluated
    rwa [←evaluated]

end SolverBOrderCertificates

namespace SolverBOrderCertificates

/-- Little-endian hexadecimal digits, with a structural bound on the number of divisions. -/
def littleHex : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, x => if x=0 then [] else x%16 :: littleHex k (x/16)

def hexOf (x : ℕ) : List ℕ := (littleHex (x.log2/4+1) x).reverse

abbrev Factor := ℕ × ℕ
def makeRow (F : ℕ) (p : Factor) : Row := (p.1,p.2,hexOf (F/p.1))

lemma makeRows_prime {F : ℕ} {ps : List Factor} (h : ∀ t ∈ ps, t.1.Prime) :
    ∀ r ∈ ps.map (makeRow F), r.1.Prime := by
  intro r hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  exact h p hp

theorem primeMinus {n F b : ℕ} {ps : List Factor} (h : ∀ t ∈ ps, t.1.Prime)
    (test : certificate n F b (hexOf F) (ps.map (makeRow F)) = true) : n.Prime :=
  certificate_sound (makeRows_prime h) test

end SolverBOrderCertificates

namespace SolverBTriangularPrimes
open SolverBOrderCertificates

structure Entry where
  value : ℕ
  F : ℕ
  b : ℕ
  factors : List (ℕ × ℕ)

def Entry.test (c : Entry) := certificate c.value c.F c.b (hexOf c.F) (c.factors.map (makeRow c.F))

lemma Entry.sound (c : Entry) (pr : ∀ t∈c.factors,t.1.Prime) (ok : c.test=true) : c.value.Prime :=
  primeMinus pr ok

inductive PrimeTree where
  | empty
  | fork (left : PrimeTree) (cert : Entry) (right : PrimeTree)

def PrimeTree.find (t : PrimeTree) (q : ℕ) : Option Entry :=
  match t with
  | .empty => none
  | .fork l c r => if q=c.value then some c else if q<c.value then l.find q else r.find q

def PrimeTree.allP (t : PrimeTree) (f : Entry → Bool) : Bool :=
  match t with
  | .empty => true
  | .fork l c r => (l.allP f && f c) && r.allP f

lemma forkOK {l r : PrimeTree} {c : Entry} {f : Entry → Bool}
    (hl : l.allP f=true) (hc : f c=true) (hr : r.allP f=true) :
    (PrimeTree.fork l c r).allP f=true := by simp [PrimeTree.allP,hl,hc,hr]

lemma PrimeTree.found (t : PrimeTree) (f : Entry → Bool) (ha : t.allP f=true)
    {n : ℕ} {c : Entry} (hc : t.find n=some c) : c.value=n ∧ f c=true := by
  induction t with
  | empty => simp [PrimeTree.find] at hc
  | fork l d r ihl ihr =>
    obtain ⟨hh,hr⟩ := Bool.and_eq_true_iff.mp ha
    obtain ⟨hl,hd⟩ := Bool.and_eq_true_iff.mp hh
    simp only [PrimeTree.find] at hc
    split at hc
    · rename_i eq
      cases hc
      exact ⟨eq.symm,hd⟩
    · split at hc
      · exact ihl hl hc
      · exact ihr hr hc

def available (tree : PrimeTree) (n : ℕ) : Bool :=
  if n≤3000 then decide n.Prime else (tree.find n).isSome

def Entry.linked (t : PrimeTree) (c : Entry) : Bool :=
  c.factors.all (fun p => decide (p.1<c.value) && available t p.1)

theorem tree_sound (t : PrimeTree) (numerical : t.allP Entry.test=true)
    (links : t.allP (Entry.linked t)=true) : ∀ n : ℕ, available t n=true → n.Prime := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro member
    unfold available at member
    split at member
    · exact of_decide_eq_true member
    · cases e : t.find n with
      | none => simp [e] at member
      | some c =>
        obtain ⟨eq,num⟩ := t.found _ numerical e
        have all := (t.found _ links e).2
        rw [←eq]
        apply c.sound _ num
        intro p hp
        obtain ⟨lt,link⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all p hp)
        exact ih p.1 (eq ▸ of_decide_eq_true lt) link

end SolverBTriangularPrimes

namespace SolverBTriangularPrimes

def branch_0 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨3299,97,83,[(97,1)]⟩ .empty) ⟨3301,275,3281,[(5,2),(11,1)]⟩ .empty) ⟨3361,224,2037,[(2,5),(7,1)]⟩ (.fork .empty ⟨3373,281,723,[(281,1)]⟩ .empty)) ⟨3433,143,145,[(13,1),(11,1)]⟩ (.fork (.fork (.fork .empty ⟨3637,101,2023,[(101,1)]⟩ .empty) ⟨3691,369,1024,[(41,1),(3,2)]⟩ .empty) ⟨3697,176,2774,[(2,4),(11,1)]⟩ (.fork .empty ⟨3779,1889,4,[(1889,1)]⟩ .empty))) ⟨3943,73,1406,[(73,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨4421,221,3595,[(17,1),(13,1)]⟩ .empty) ⟨4457,557,256,[(557,1)]⟩ .empty) ⟨4657,97,3285,[(97,1)]⟩ (.fork .empty ⟨4943,353,1555,[(353,1)]⟩ .empty)) ⟨5051,101,4241,[(101,1)]⟩ (.fork (.fork .empty ⟨5059,281,4135,[(281,1)]⟩ .empty) ⟨5189,1297,16,[(1297,1)]⟩ (.fork .empty ⟨5231,523,1024,[(523,1)]⟩ .empty))))

def branch_1 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨5419,387,3411,[(43,1),(3,2)]⟩ .empty) ⟨5443,907,64,[(907,1)]⟩ .empty) ⟨5531,79,4918,[(79,1)]⟩ (.fork .empty ⟨5647,941,64,[(941,1)]⟩ .empty)) ⟨5741,287,3714,[(41,1),(7,1)]⟩ (.fork (.fork .empty ⟨5879,2939,4,[(2939,1)]⟩ .empty) ⟨5897,737,256,[(67,1),(11,1)]⟩ (.fork .empty ⟨6361,424,1119,[(53,1),(2,3)]⟩ .empty))) ⟨6761,169,264,[(13,2)]⟩ (.fork (.fork (.fork (.fork .empty ⟨6781,113,5754,[(113,1)]⟩ .empty) ⟨6833,976,2187,[(61,1),(2,4)]⟩ .empty) ⟨6997,583,4096,[(53,1),(11,1)]⟩ (.fork .empty ⟨7039,391,1701,[(23,1),(17,1)]⟩ .empty)) ⟨7477,89,1515,[(89,1)]⟩ (.fork (.fork .empty ⟨8069,2017,16,[(2017,1)]⟩ .empty) ⟨8273,752,3414,[(47,1),(2,4)]⟩ (.fork .empty ⟨8429,2107,16,[(7,2),(43,1)]⟩ .empty))))

def center_2 : Entry := ⟨5407,901,64,[(53,1),(17,1)]⟩
def branch_2 := PrimeTree.fork branch_0 center_2 branch_1

def branch_3 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨9013,751,4096,[(751,1)]⟩ .empty) ⟨9029,2257,16,[(61,1),(37,1)]⟩ .empty) ⟨9127,169,6091,[(13,2)]⟩ (.fork .empty ⟨9343,173,6421,[(173,1)]⟩ .empty)) ⟨9781,163,8386,[(163,1)]⟩ (.fork (.fork .empty ⟨9931,331,2104,[(331,1)]⟩ .empty) ⟨9941,497,4771,[(71,1),(7,1)]⟩ (.fork .empty ⟨10069,839,4096,[(839,1)]⟩ .empty))) ⟨10103,5051,4,[(5051,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨10331,1033,1024,[(1033,1)]⟩ .empty) ⟨10687,137,170,[(137,1)]⟩ .empty) ⟨10739,767,5645,[(59,1),(13,1)]⟩ (.fork .empty ⟨11083,1847,64,[(1847,1)]⟩ .empty)) ⟨11213,2803,16,[(2803,1)]⟩ (.fork (.fork .empty ⟨11483,5741,4,[(5741,1)]⟩ .empty) ⟨12589,1049,4096,[(1049,1)]⟩ (.fork .empty ⟨12641,2528,243,[(79,1),(2,5)]⟩ .empty))))

def branch_4 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨13513,563,7583,[(563,1)]⟩ .empty) ⟨13931,199,2991,[(199,1)]⟩ .empty) ⟨14149,131,1723,[(131,1)]⟩ (.fork .empty ⟨14431,481,3269,[(37,1),(13,1)]⟩ .empty)) ⟨15187,2531,64,[(2531,1)]⟩ (.fork (.fork .empty ⟨16139,8069,4,[(8069,1)]⟩ .empty) ⟨16217,2027,256,[(2027,1)]⟩ (.fork .empty ⟨16253,239,4963,[(239,1)]⟩ .empty))) ⟨16693,1391,4096,[(107,1),(13,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨19183,139,14012,[(139,1)]⟩ .empty) ⟨19751,9875,4,[(5,3),(79,1)]⟩ .empty) ⟨20173,1681,4096,[(41,2)]⟩ (.fork .empty ⟨20399,1457,16384,[(47,1),(31,1)]⟩ .empty)) ⟨20599,3433,64,[(3433,1)]⟩ (.fork (.fork .empty ⟨20771,2077,1024,[(67,1),(31,1)]⟩ .empty) ⟨21149,311,12027,[(311,1)]⟩ (.fork .empty ⟨21211,707,19793,[(101,1),(7,1)]⟩ .empty))))

def center_5 : Entry := ⟨13183,2197,64,[(13,3)]⟩
def branch_5 := PrimeTree.fork branch_3 center_5 branch_4

def center_6 : Entry := ⟨8527,1421,64,[(7,2),(29,1)]⟩
def branch_6 := PrimeTree.fork branch_2 center_6 branch_5

def branch_7 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨22051,1225,6470,[(7,2),(5,2)]⟩ .empty) ⟨22147,3691,64,[(3691,1)]⟩ .empty) ⟨22391,2239,1024,[(2239,1)]⟩ (.fork .empty ⟨22807,181,5987,[(181,1)]⟩ .empty)) ⟨23633,211,19587,[(211,1)]⟩ (.fork (.fork (.fork .empty ⟨25367,1153,8749,[(1153,1)]⟩ .empty) ⟨25981,433,7782,[(433,1)]⟩ .empty) ⟨27179,13589,4,[(127,1),(107,1)]⟩ (.fork .empty ⟨28087,4681,64,[(151,1),(31,1)]⟩ .empty))) ⟨28279,1571,7633,[(1571,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨29129,331,1866,[(331,1)]⟩ .empty) ⟨30707,1181,14069,[(1181,1)]⟩ .empty) ⟨30941,221,18588,[(17,1),(13,1)]⟩ (.fork .empty ⟨31063,5177,64,[(167,1),(31,1)]⟩ .empty)) ⟨32507,16253,4,[(16253,1)]⟩ (.fork (.fork .empty ⟨33599,16799,4,[(157,1),(107,1)]⟩ .empty) ⟨34613,509,12267,[(509,1)]⟩ (.fork .empty ⟨37199,2657,16384,[(2657,1)]⟩ .empty))))

def branch_8 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨38201,4775,256,[(191,1),(5,2)]⟩ .empty) ⟨39313,432,18811,[(3,3),(2,4)]⟩ .empty) ⟨39503,19751,4,[(19751,1)]⟩ (.fork .empty ⟨40277,10069,16,[(10069,1)]⟩ .empty)) ⟨40283,1831,4872,[(1831,1)]⟩ (.fork (.fork .empty ⟨42491,607,13432,[(607,1)]⟩ .empty) ⟨42773,289,25960,[(17,2)]⟩ (.fork .empty ⟨43777,256,1460,[(2,8)]⟩ .empty))) ⟨45553,1168,10832,[(73,1),(2,4)]⟩ (.fork (.fork (.fork (.fork .empty ⟨46171,243,15101,[(3,5)]⟩ .empty) ⟨47129,5891,256,[(137,1),(43,1)]⟩ .empty) ⟨47609,541,41707,[(541,1)]⟩ (.fork .empty ⟨49811,293,4669,[(293,1)]⟩ .empty)) ⟨51481,1287,17744,[(13,1),(11,1),(3,2)]⟩ (.fork (.fork .empty ⟨52433,3277,13103,[(113,1),(29,1)]⟩ .empty) ⟨52733,13183,16,[(13183,1)]⟩ (.fork .empty ⟨52901,529,28731,[(23,2)]⟩ .empty))))

def center_9 : Entry := ⟨38149,289,4367,[(17,2)]⟩
def branch_9 := PrimeTree.fork branch_7 center_9 branch_8

def branch_10 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨55469,283,35842,[(283,1)]⟩ .empty) ⟨58687,9781,64,[(9781,1)]⟩ .empty) ⟨60761,1519,15296,[(7,2),(31,1)]⟩ (.fork .empty ⟨63611,6361,1024,[(6361,1)]⟩ .empty)) ⟨65521,1872,17876,[(2,4),(13,1),(3,2)]⟩ (.fork (.fork .empty ⟨67819,11303,64,[(127,1),(89,1)]⟩ .empty) ⟨74561,14912,243,[(233,1),(2,6)]⟩ (.fork .empty ⟨76733,19183,16,[(19183,1)]⟩ .empty))) ⟨77977,361,5434,[(19,2)]⟩ (.fork (.fork (.fork (.fork .empty ⟨83561,2089,29625,[(2089,1)]⟩ .empty) ⟨87013,2417,2843,[(2417,1)]⟩ .empty) ⟨91229,22807,16,[(22807,1)]⟩ (.fork .empty ⟨91867,15311,64,[(251,1),(61,1)]⟩ .empty)) ⟨95191,3173,82535,[(167,1),(19,1)]⟩ (.fork (.fork .empty ⟨95219,47609,4,[(47609,1)]⟩ .empty) ⟨97001,12125,256,[(5,3),(97,1)]⟩ (.fork .empty ⟨98411,757,84826,[(757,1)]⟩ .empty))))

def branch_11 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨99623,49811,4,[(49811,1)]⟩ .empty) ⟨104417,8032,28068,[(251,1),(2,5)]⟩ .empty) ⟨105467,52733,4,[(52733,1)]⟩ (.fork .empty ⟨110899,6161,40346,[(101,1),(61,1)]⟩ .empty)) ⟨112349,28087,16,[(28087,1)]⟩ (.fork (.fork .empty ⟨113117,28279,16,[(28279,1)]⟩ .empty) ⟨113357,1667,28790,[(1667,1)]⟩ (.fork .empty ⟨124567,1597,15835,[(1597,1)]⟩ .empty))) ⟨126733,10561,4096,[(179,1),(59,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨131543,739,27336,[(739,1)]⟩ .empty) ⟨131939,1609,14106,[(1609,1)]⟩ .empty) ⟨142223,4183,41899,[(89,1),(47,1)]⟩ (.fork .empty ⟨143111,1301,96766,[(1301,1)]⟩ .empty)) ⟨144413,457,17451,[(457,1)]⟩ (.fork (.fork .empty ⟨147853,1369,32124,[(37,2)]⟩ .empty) ⟨166169,20771,256,[(20771,1)]⟩ (.fork .empty ⟨166351,1109,121316,[(1109,1)]⟩ .empty))))

def center_12 : Entry := ⟨99103,16517,64,[(199,1),(83,1)]⟩
def branch_12 := PrimeTree.fork branch_10 center_12 branch_11

def center_13 : Entry := ⟨54367,697,23459,[(41,1),(17,1)]⟩
def branch_13 := PrimeTree.fork branch_9 center_13 branch_12

def center_14 : Entry := ⟨21491,307,11704,[(307,1)]⟩
def branch_14 := PrimeTree.fork branch_6 center_14 branch_13

def branch_15 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨172673,9088,172177,[(2,7),(71,1)]⟩ .empty) ⟨175229,617,144881,[(617,1)]⟩ .empty) ⟨185063,5443,100768,[(5443,1)]⟩ (.fork .empty ⟨194003,97001,4,[(97001,1)]⟩ .empty)) ⟨202357,803,59702,[(73,1),(11,1)]⟩ (.fork (.fork (.fork .empty ⟨203873,8864,131998,[(277,1),(2,5)]⟩ .empty) ⟨205319,102659,4,[(409,1),(251,1)]⟩ .empty) ⟨208387,6129,28130,[(227,1),(3,3)]⟩ (.fork .empty ⟨211433,2033,104587,[(107,1),(19,1)]⟩ .empty))) ⟨214051,1427,9459,[(1427,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨218531,1681,65715,[(41,2)]⟩ .empty) ⟨221797,6161,112226,[(101,1),(61,1)]⟩ .empty) ⟨224233,9343,183974,[(9343,1)]⟩ (.fork .empty ⟨224699,112349,4,[(112349,1)]⟩ .empty)) ⟨234749,58687,16,[(58687,1)]⟩ (.fork (.fork .empty ⟨241663,40277,64,[(40277,1)]⟩ .empty) ⟨256639,42773,64,[(42773,1)]⟩ (.fork .empty ⟨261641,6541,123529,[(211,1),(31,1)]⟩ .empty))))

def branch_16 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨277297,5777,212135,[(109,1),(53,1)]⟩ .empty) ⟨295541,2111,210499,[(2111,1)]⟩ .empty) ⟨303053,75763,16,[(317,1),(239,1)]⟩ (.fork .empty ⟨304943,13861,230045,[(167,1),(83,1)]⟩ .empty)) ⟨308887,51481,64,[(51481,1)]⟩ (.fork (.fork .empty ⟨315373,641,20315,[(641,1)]⟩ .empty) ⟨325051,4925,262928,[(197,1),(5,2)]⟩ (.fork .empty ⟨332767,2641,81195,[(139,1),(19,1)]⟩ .empty))) ⟨339239,2389,95607,[(2389,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨342847,907,181934,[(907,1)]⟩ .empty) ⟨350459,175229,4,[(175229,1)]⟩ .empty) ⟨355139,25367,16384,[(25367,1)]⟩ (.fork .empty ⟨367457,11483,129880,[(11483,1)]⟩ .empty)) ⟨372061,1431,117197,[(53,1),(3,3)]⟩ (.fork (.fork .empty ⟨381529,757,24268,[(757,1)]⟩ .empty) ⟨382649,6833,217678,[(6833,1)]⟩ (.fork .empty ⟨399571,701,57835,[(701,1)]⟩ .empty))))

def center_17 : Entry := ⟨268607,10331,225721,[(10331,1)]⟩
def branch_17 := PrimeTree.fork branch_15 center_17 branch_16

def branch_18 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨432433,5616,348805,[(3,3),(2,4),(13,1)]⟩ .empty) ⟨433291,1313,310308,[(101,1),(13,1)]⟩ .empty) ⟨447467,977,374538,[(977,1)]⟩ (.fork .empty ⟨472103,1723,146478,[(1723,1)]⟩ .empty)) ⟨483397,40283,4096,[(40283,1)]⟩ (.fork (.fork .empty ⟨533879,1543,420298,[(1543,1)]⟩ .empty) ⟨537041,6713,455241,[(137,1),(7,2)]⟩ (.fork .empty ⟨541693,15047,302756,[(367,1),(41,1)]⟩ .empty))) ⟨550117,2183,141187,[(59,1),(37,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨556093,7317,100841,[(271,1),(3,3)]⟩ .empty) ⟨649793,4544,25927,[(71,1),(2,6)]⟩ .empty) ⟨665299,1607,548973,[(1607,1)]⟩ (.fork .empty ⟨665783,883,331420,[(883,1)]⟩ .empty)) ⟨712739,27413,111398,[(347,1),(79,1)]⟩ (.fork (.fork .empty ⟨734189,2017,545332,[(2017,1)]⟩ .empty) ⟨816043,136007,64,[(491,1),(277,1)]⟩ (.fork .empty ⟨890863,21211,199910,[(21211,1)]⟩ .empty))))

def branch_19 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨1036039,172673,64,[(172673,1)]⟩ .empty) ⟨1053361,3344,910588,[(19,1),(2,4),(11,1)]⟩ .empty) ⟨1074083,537041,4,[(537041,1)]⟩ (.fork .empty ⟨1109189,277297,16,[(277297,1)]⟩ .empty)) ⟨1113877,30941,1062975,[(30941,1)]⟩ (.fork (.fork .empty ⟨1114907,42881,214444,[(313,1),(137,1)]⟩ .empty) ⟨1220743,67819,262144,[(67819,1)]⟩ (.fork .empty ⟨1289713,26869,1183213,[(277,1),(97,1)]⟩ .empty))) ⟨1441673,180209,256,[(587,1),(307,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨1445863,21907,653255,[(1153,1),(19,1)]⟩ .empty) ⟨1488419,43777,537086,[(43777,1)]⟩ .empty) ⟨1526117,381529,16,[(381529,1)]⟩ (.fork .empty ⟨1635229,8343,1064312,[(103,1),(3,4)]⟩ .empty)) ⟨1737871,57929,1475417,[(1093,1),(53,1)]⟩ (.fork (.fork .empty ⟨1837837,5967,580625,[(3,3),(17,1),(13,1)]⟩ .empty) ⟨1885033,2909,1089221,[(2909,1)]⟩ (.fork .empty ⟨1965631,65521,507298,[(65521,1)]⟩ .empty))))

def center_20 : Entry := ⟨966653,241663,16,[(241663,1)]⟩
def branch_20 := PrimeTree.fork branch_18 center_20 branch_19

def center_21 : Entry := ⟨402221,2873,147690,[(13,2),(17,1)]⟩
def branch_21 := PrimeTree.fork branch_17 center_21 branch_20

def branch_22 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨2097503,95341,2096801,[(1423,1),(67,1)]⟩ .empty) ⟨2148857,268607,256,[(268607,1)]⟩ .empty) ⟨2322497,3299,1352198,[(3299,1)]⟩ (.fork .empty ⟨2684809,37289,855027,[(761,1),(7,2)]⟩ .empty)) ⟨2833319,74561,630840,[(74561,1)]⟩ (.fork (.fork .empty ⟨2882923,68641,445531,[(827,1),(83,1)]⟩ .empty) ⟨2976719,34613,276936,[(34613,1)]⟩ (.fork .empty ⟨3187169,99599,1850653,[(727,1),(137,1)]⟩ .empty))) ⟨3642427,202357,262144,[(202357,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨3786271,2069,1260308,[(2069,1)]⟩ .empty) ⟨3809719,19241,1487100,[(271,1),(71,1)]⟩ .empty) ⟨3855541,4943,1548480,[(4943,1)]⟩ (.fork .empty ⟨3902009,16819,495236,[(139,1),(11,2)]⟩ .empty)) ⟨4133263,98411,2550061,[(98411,1)]⟩ (.fork (.fork .empty ⟨4284593,20599,3715105,[(20599,1)]⟩ .empty) ⟨4324363,5419,78448,[(5419,1)]⟩ (.fork .empty ⟨4424039,2212019,4,[(1889,1),(1171,1)]⟩ .empty))))

def branch_23 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨4933127,224233,4194304,[(224233,1)]⟩ .empty) ⟨4961659,63611,4562993,[(63611,1)]⟩ .empty) ⟨5172653,5647,3236679,[(5647,1)]⟩ (.fork .empty ⟨5289611,528961,1024,[(1723,1),(307,1)]⟩ .empty)) ⟨5654881,14688,5003636,[(2,5),(3,3),(17,1)]⟩ (.fork (.fork .empty ⟨6167773,5157,1276899,[(191,1),(3,3)]⟩ .empty) ⟨6374339,3187169,4,[(3187169,1)]⟩ (.fork .empty ⟨6456551,129131,2976461,[(929,1),(139,1)]⟩ .empty))) ⟨6603169,6253,2810367,[(13,2),(37,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨7264217,22147,5681148,[(22147,1)]⟩ .empty) ⟨7351349,1837837,16,[(1837837,1)]⟩ .empty) ⟨7393913,54367,7058991,[(54367,1)]⟩ (.fork .empty ⟨7611589,211433,2051244,[(211433,1)]⟩ .empty)) ⟨8210159,373189,4194304,[(2377,1),(157,1)]⟩ (.fork (.fork .empty ⟨8648837,308887,321509,[(308887,1)]⟩ .empty) ⟨9201287,77977,7080691,[(77977,1)]⟩ (.fork .empty ⟨9405761,20672,6246090,[(2,6),(19,1),(17,1)]⟩ .empty))))

def center_24 : Entry := ⟨4455509,1113877,16,[(1113877,1)]⟩
def branch_24 := PrimeTree.fork branch_22 center_24 branch_23

def branch_25 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨10265561,256639,8451310,[(256639,1)]⟩ .empty) ⟨11309791,16391,1321580,[(443,1),(37,1)]⟩ .empty) ⟨12194629,23633,9609299,[(23633,1)]⟩ (.fork .empty ⟨12324937,39503,1075406,[(39503,1)]⟩ .empty)) ⟨12342817,80672,11377176,[(2521,1),(2,5)]⟩ (.fork (.fork .empty ⟨12641987,29129,8264965,[(29129,1)]⟩ .empty) ⟨12729779,205319,9132041,[(205319,1)]⟩ (.fork .empty ⟨13262857,32507,1320351,[(32507,1)]⟩ .empty))) ⟨13366169,21149,6401520,[(21149,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨14575943,70757,13896662,[(409,1),(173,1)]⟩ .empty) ⟨15695443,124567,10051324,[(124567,1)]⟩ .empty) ⟨17297321,432433,7418411,[(432433,1)]⟩ (.fork .empty ⟨17912429,5189,12850269,[(5189,1)]⟩ .empty)) ⟨18712607,44767,9387361,[(503,1),(89,1)]⟩ (.fork (.fork .empty ⟨19375897,42491,12717012,[(42491,1)]⟩ .empty) ⟨19520593,4469,15309148,[(109,1),(41,1)]⟩ (.fork .empty ⟨20055407,5531,15368876,[(5531,1)]⟩ .empty))))

def branch_26 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨21854563,3642427,64,[(3642427,1)]⟩ .empty) ⟨21985241,549631,7740125,[(1039,1),(23,2)]⟩ .empty) ⟨22362311,131543,7329729,[(131543,1)]⟩ (.fork .empty ⟨24096337,45637,1075363,[(971,1),(47,1)]⟩ .empty)) ⟨24322663,14849,19857466,[(479,1),(31,1)]⟩ (.fork (.fork .empty ⟨24504587,12252293,4,[(4457,1),(2749,1)]⟩ .empty) ⟨25459559,12729779,4,[(12729779,1)]⟩ (.fork .empty ⟨26092921,31063,8005494,[(31063,1)]⟩ .empty))) ⟨26412677,6603169,16,[(6603169,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨26423179,9941,8636876,[(9941,1)]⟩ .empty) ⟨26848091,2684809,1024,[(2684809,1)]⟩ .empty) ⟨27387361,7904,15604421,[(2,5),(19,1),(13,1)]⟩ (.fork .empty ⟨29179483,14431,27320087,[(14431,1)]⟩ .empty)) ⟨31035919,5172653,64,[(5172653,1)]⟩ (.fork (.fork .empty ⟨31613783,45553,11334592,[(45553,1)]⟩ .empty) ⟨33112559,447467,7904167,[(447467,1)]⟩ (.fork .empty ⟨40448951,51725,38564585,[(2069,1),(5,2)]⟩ .empty))))

def center_27 : Entry := ⟨21621629,772201,8975908,[(1759,1),(439,1)]⟩
def branch_27 := PrimeTree.fork branch_25 center_27 branch_26

def center_28 : Entry := ⟨9472321,19136,5097406,[(2,6),(23,1),(13,1)]⟩
def branch_28 := PrimeTree.fork branch_24 center_28 branch_27

def center_29 : Entry := ⟨2021783,144413,16384,[(144413,1)]⟩
def branch_29 := PrimeTree.fork branch_21 center_29 branch_28

def center_30 : Entry := ⟨166931,16693,1024,[(16693,1)]⟩
def branch_30 := PrimeTree.fork branch_14 center_30 branch_29

def branch_31 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨44993521,6992,20004264,[(23,1),(19,1),(2,4)]⟩ .empty) ⟨46595071,517723,38569489,[(3779,1),(137,1)]⟩ .empty) ⟨47327117,695987,43828408,[(1453,1),(479,1)]⟩ (.fork .empty ⟨47598583,7477,35586853,[(7477,1)]⟩ .empty)) ⟨47803997,91229,12875248,[(91229,1)]⟩ (.fork (.fork (.fork .empty ⟨48975341,16217,7068083,[(16217,1)]⟩ .empty) ⟨49009183,355139,16032290,[(355139,1)]⟩ .empty) ⟨50637967,83561,47788429,[(83561,1)]⟩ (.fork .empty ⟨53297681,21491,10178310,[(21491,1)]⟩ .empty))) ⟨53512751,214051,11763662,[(214051,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨54774773,1053361,44284044,[(1053361,1)]⟩ .empty) ⟨55122019,1312429,25981151,[(1447,1),(907,1)]⟩ .empty) ⟨57406859,1688437,15218343,[(2999,1),(563,1)]⟩ (.fork .empty ⟨66306497,1036039,15663602,[(1036039,1)]⟩ .empty)) ⟨73902401,30400,10197314,[(2,6),(5,2),(19,1)]⟩ (.fork (.fork .empty ⟨82162151,234749,25887744,[(234749,1)]⟩ .empty) ⟨86646383,110801,8003750,[(619,1),(179,1)]⟩ (.fork .empty ⟨86708291,76733,52093210,[(76733,1)]⟩ .empty))))

def branch_32 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨98018189,1289713,37483453,[(1289713,1)]⟩ .empty) ⟨101671919,696383,92277488,[(6761,1),(103,1)]⟩ .empty) ⟨107442851,2148857,39528266,[(2148857,1)]⟩ (.fork .empty ⟨116717933,29179483,16,[(29179483,1)]⟩ .empty)) ⟨117278263,224671,113601576,[(1129,1),(199,1)]⟩ (.fork (.fork .empty ⟨123186733,10265561,4096,[(10265561,1)]⟩ .empty) ⟨147026981,7351349,1048576,[(7351349,1)]⟩ (.fork .empty ⟨161591231,16159123,1024,[(6781,1),(2383,1)]⟩ .empty))) ⟨164324257,1711711,59704007,[(3697,1),(463,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨164833831,261641,51606510,[(261641,1)]⟩ .empty) ⟨175881929,21985241,256,[(21985241,1)]⟩ .empty) ⟨180584639,301981,108580705,[(971,1),(311,1)]⟩ (.fork .empty ⟨220488077,55122019,16,[(55122019,1)]⟩ .empty)) ⟨221817391,7393913,186472260,[(7393913,1)]⟩ (.fork (.fork .empty ⟨282279737,52901,172792198,[(52901,1)]⟩ .empty) ⟨283389149,1445863,182445347,[(1445863,1)]⟩ (.fork .empty ⟨294053891,2261953,14431574,[(3361,1),(673,1)]⟩ .empty))))

def center_33 : Entry := ⟨96667471,1074083,11997348,[(1074083,1)]⟩
def branch_33 := PrimeTree.fork branch_31 center_33 branch_32

def branch_34 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨313999267,325051,114929256,[(325051,1)]⟩ .empty) ⟨328648469,27179,155483889,[(27179,1)]⟩ .empty) ⟨397837483,9472321,350974022,[(9472321,1)]⟩ (.fork .empty ⟨446767379,355141,398482273,[(2711,1),(131,1)]⟩ .empty)) ⟨465585143,21162961,4194304,[(9931,1),(2131,1)]⟩ (.fork (.fork .empty ⟨469113053,117278263,16,[(117278263,1)]⟩ .empty) ⟨502882909,3809719,312714815,[(3809719,1)]⟩ (.fork .empty ⟨520051591,3059127,329803230,[(12589,1),(3,5)]⟩ .empty))) ⟨639572173,53297681,4096,[(53297681,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨659208607,15695443,465893807,[(15695443,1)]⟩ .empty) ⟨733719347,194003,23962686,[(194003,1)]⟩ .empty) ⟨735134531,5654881,639746087,[(5654881,1)]⟩ (.fork .empty ⟨768800339,8178727,727609019,[(12641,1),(647,1)]⟩ .empty)) ⟨775975273,1114907,518589935,[(1114907,1)]⟩ (.fork (.fork .empty ⟨778697389,38149,485744719,[(38149,1)]⟩ .empty) ⟨794233543,46171,38461620,[(46171,1)]⟩ (.fork .empty ⟨821620831,27387361,252120993,[(27387361,1)]⟩ .empty))))

def branch_35 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨892371481,96577,626849320,[(23,1),(19,1),(17,1),(13,1)]⟩ .empty) ⟨931170697,2042041,489709986,[(1429,2)]⟩ .empty) ⟨1122756421,18712607,316917028,[(18712607,1)]⟩ (.fork .empty ⟨1135087771,879913,678940685,[(1499,1),(587,1)]⟩ .empty)) ⟨1264778477,24322663,457259959,[(24322663,1)]⟩ (.fork (.fork .empty ⟨1415077379,4947823,203430446,[(8429,1),(587,1)]⟩ .empty) ⟨1421259971,10932769,1412649310,[(9013,1),(1213,1)]⟩ (.fork .empty ⟨1434350899,79686161,262144,[(13513,1),(5897,1)]⟩ .empty))) ⟨1470268927,315373,1441905384,[(315373,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨1537060139,40448951,1281202202,[(40448951,1)]⟩ .empty) ⟨1690809389,14575943,1063088500,[(14575943,1)]⟩ .empty) ⟨1826736917,12342817,1609865722,[(12342817,1)]⟩ (.fork .empty ⟨1862340679,9405761,1149560327,[(9405761,1)]⟩ .empty)) ⟨1964273317,4424039,354010399,[(4424039,1)]⟩ (.fork (.fork .empty ⟨1964726971,1597339,34948490,[(2099,1),(761,1)]⟩ .empty) ⟨1994956933,2725351,1871138054,[(5231,1),(521,1)]⟩ (.fork .empty ⟨2082393149,47327117,128721664,[(47327117,1)]⟩ .empty))))

def center_36 : Entry := ⟨856676621,481279,139874859,[(2659,1),(181,1)]⟩
def branch_36 := PrimeTree.fork branch_34 center_36 branch_35

def center_37 : Entry := ⟨294525409,180469,198094443,[(719,1),(251,1)]⟩
def branch_37 := PrimeTree.fork branch_33 center_37 branch_36

def branch_38 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨2519637149,60761,2398231252,[(60761,1)]⟩ .empty) ⟨2793510763,936791,1983140325,[(1231,1),(761,1)]⟩ .empty) ⟨2818035469,26092921,570625390,[(26092921,1)]⟩ (.fork .empty ⟨3074120279,1537060139,4,[(1537060139,1)]⟩ .empty)) ⟨3487586161,14531609,1843565831,[(22051,1),(659,1)]⟩ (.fork (.fork (.fork .empty ⟨3611692781,180584639,1048576,[(180584639,1)]⟩ .empty) ⟨3755484401,113117,2168294135,[(113117,1)]⟩ .empty) ⟨3887750429,1488419,96984691,[(1488419,1)]⟩ (.fork .empty ⟨3960494347,556093,858677853,[(556093,1)]⟩ .empty))) ⟨4140704417,7611589,337782362,[(7611589,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨4557833303,295541,885054304,[(295541,1)]⟩ .empty) ⟨4655851639,775975273,64,[(775975273,1)]⟩ .empty) ⟨4921799713,104417,2541480567,[(104417,1)]⟩ (.fork .empty ⟨5019589583,382649,2022001703,[(382649,1)]⟩ .empty)) ⟨5464646879,6167773,2307487008,[(6167773,1)]⟩ (.fork (.fork .empty ⟨5496021233,26423179,3000212314,[(26423179,1)]⟩ .empty) ⟨5587021603,541693,4146831146,[(541693,1)]⟩ (.fork .empty ⟨5636030657,88062979,3186987929,[(33599,1),(2621,1)]⟩ .empty))))

def branch_39 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨5966681209,5289611,4819885145,[(5289611,1)]⟩ .empty) ⟨6137258401,440800,4188286892,[(2,5),(29,1),(5,2),(19,1)]⟩ .empty) ⟨6607134451,2097503,6118453379,[(2097503,1)]⟩ (.fork .empty ⟨6916874579,51618467,5885684447,[(30707,1),(41,2)]⟩ .empty)) ⟨6983776993,463361,5143099547,[(701,1),(661,1)]⟩ (.fork (.fork .empty ⟨7558911449,2321533,3716985982,[(1933,1),(1201,1)]⟩ .empty) ⟨7942334471,4933127,4010021902,[(4933127,1)]⟩ (.fork .empty ⟨9311702527,73902401,142643463,[(73902401,1)]⟩ .empty))) ⟨9531102131,86646383,4965827597,[(86646383,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨12202462369,2492333,9079782069,[(37199,1),(67,1)]⟩ .empty) ⟨12296425679,26848091,8482745385,[(26848091,1)]⟩ .empty) ⟨12651469711,649793,2456604200,[(649793,1)]⟩ (.fork .empty ⟨13967553667,9201287,5770166872,[(9201287,1)]⟩ .empty)) ⟨17061979387,1635229,15155698520,[(1635229,1)]⟩ (.fork (.fork .empty ⟨18897278821,44993521,12640076343,[(44993521,1)]⟩ .empty) ⟨20703018337,405536,222032551,[(2,5),(29,1),(23,1),(19,1)]⟩ (.fork .empty ⟨21416915561,3284803,6871313397,[(4421,1),(743,1)]⟩ .empty))))

def center_40 : Entry := ⟨5679659281,816043,1466659377,[(816043,1)]⟩
def branch_40 := PrimeTree.fork branch_38 center_40 branch_39

def branch_41 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨24072781379,433291,3468093777,[(433291,1)]⟩ .empty) ⟨24238684651,161591231,14436148458,[(161591231,1)]⟩ .empty) ⟨27672903719,11656657,141459311,[(8273,1),(1409,1)]⟩ (.fork .empty ⟨27935107439,3786271,2284472460,[(3786271,1)]⟩ .empty)) ⟨32125373627,43767539,30353287436,[(87013,1),(503,1)]⟩ (.fork (.fork .empty ⟨32688976501,7264217,27631826899,[(7264217,1)]⟩ .empty) ⟨34077955687,5679659281,64,[(5679659281,1)]⟩ (.fork .empty ⟨42637795283,20055407,36507194272,[(20055407,1)]⟩ .empty))) ⟨42833831077,8438501,1585692491,[(1409,1),(113,1),(53,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨45578332999,286667,32017908492,[(653,1),(439,1)]⟩ .empty) ⟨52415082899,331741031,23389451759,[(47129,1),(7039,1)]⟩ .empty) ⟨53542288829,1526117,46805561443,[(1526117,1)]⟩ (.fork .empty ⟨53542288903,4133263,1123303858,[(4133263,1)]⟩ .empty)) ⟨54387607957,9582031,49467951346,[(203873,1),(47,1)]⟩ (.fork (.fork .empty ⟨59061596557,4921799713,4096,[(4921799713,1)]⟩ .empty) ⟨61836559549,31613783,11514694550,[(31613783,1)]⟩ (.fork .empty ⟨64250746633,892371481,13830075604,[(892371481,1)]⟩ .empty))))

def branch_42 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨91336845851,1826736917,81944883198,[(1826736917,1)]⟩ .empty) ⟨95723561821,734189,81867396028,[(734189,1)]⟩ .empty) ⟨107084577659,53542288829,4,[(53542288829,1)]⟩ (.fork .empty ⟨110652529679,3254486167,17179869184,[(303053,1),(10739,1)]⟩ .empty)) ⟨128501493151,856676621,127047870142,[(856676621,1)]⟩ (.fork (.fork .empty ⟨134730770521,1122756421,10556141190,[(1122756421,1)]⟩ .empty) ⟨135019684823,6137258401,4194304,[(6137258401,1)]⟩ (.fork .empty ⟨144331387679,72165693839,4,[(72165693839,1)]⟩ .empty))) ⟨160626866657,5019589583,4294967296,[(5019589583,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨162023621803,12324937,43776573945,[(12324937,1)]⟩ .empty) ⟨182673691703,91336845851,4,[(91336845851,1)]⟩ .empty) ⟨214169155463,2490339017,193668497560,[(224699,1),(11083,1)]⟩ (.fork .empty ⟨226743246307,1220743,119062831534,[(1220743,1)]⟩ .empty)) ⟨238639966157,3509411267,89370876970,[(91867,1),(38201,1)]⟩ (.fork (.fork .empty ⟨245167322597,143540587,142477437666,[(105467,1),(1361,1)]⟩ .empty) ⟨307467190799,48975341,257512611831,[(48975341,1)]⟩ (.fork .empty ⟨321253732991,3922991,226797420158,[(2309,1),(1699,1)]⟩ .empty))))

def center_43 : Entry := ⟨72165693839,43316743,4071538073,[(43316743,1)]⟩
def branch_43 := PrimeTree.fork branch_41 center_43 branch_42

def center_44 : Entry := ⟨22007981573,2322497,2226168551,[(2322497,1)]⟩
def branch_44 := PrimeTree.fork branch_40 center_44 branch_43

def center_45 : Entry := ⟨2190959083,550769,298933885,[(9029,1),(61,1)]⟩
def branch_45 := PrimeTree.fork branch_37 center_45 branch_44

def branch_46 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨335191802779,886750801,131609406765,[(126733,1),(6997,1)]⟩ .empty) ⟨367774112437,220488077,302028523562,[(220488077,1)]⟩ .empty) ⟨384057844777,1116629,51040914483,[(1511,1),(739,1)]⟩ (.fork .empty ⟨405059054431,313999267,44340954333,[(313999267,1)]⟩ .empty)) ⟨481455627581,24072781379,1048576,[(24072781379,1)]⟩ (.fork (.fork (.fork .empty ⟨490334645057,51419321,41426080628,[(13931,1),(3691,1)]⟩ .empty) ⟨519521282279,3902009,471931488841,[(3902009,1)]⟩ .empty) ⟨563327256857,773801177,113201527099,[(143111,1),(5407,1)]⟩ (.fork .empty ⟨621090550303,4961659,125358936696,[(4961659,1)]⟩ .empty))) ⟨642507465983,321253732991,4,[(321253732991,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨663924381277,12194629,604586110900,[(12194629,1)]⟩ .empty) ⟨738637099223,2976719,412801962020,[(2976719,1)]⟩ .empty) ⟨810118109501,10063579,7779441355,[(3637,1),(2767,1)]⟩ (.fork .empty ⟨863761412231,3755484401,820901155732,[(3755484401,1)]⟩ .empty)) ⟨865988323279,57941143,711227733208,[(342847,1),(13,2)]⟩ (.fork (.fork .empty ⟨888302950919,417828293,853305898468,[(166931,1),(2503,1)]⟩ .empty) ⟨906972985229,226743246307,16,[(226743246307,1)]⟩ (.fork .empty ⟨965911073399,446767379,702793226451,[(446767379,1)]⟩ .empty))))

def branch_47 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨990521118451,733719347,801694231429,[(733719347,1)]⟩ .empty) ⟨991948485089,2818035469,494832488650,[(2818035469,1)]⟩ .empty) ⟨1048301654539,7596388801,794299102649,[(890863,1),(8527,1)]⟩ (.fork .empty ⟨1091957120389,50637967,253173153008,[(50637967,1)]⟩ .empty)) ⟨1242181100221,20703018337,1053885527594,[(20703018337,1)]⟩ (.fork (.fork .empty ⟨1327848762293,1964273317,681746120561,[(1964273317,1)]⟩ .empty) ⟨1674244091797,2082393149,895687571638,[(2082393149,1)]⟩ (.fork .empty ⟨1750368104791,26412677,1099113293945,[(26412677,1)]⟩ .empty))) ⟨2028622169087,175881929,265439006155,[(175881929,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨2077780264559,9531102131,1493468164103,[(9531102131,1)]⟩ .empty) ⟨2092805115409,15848821,1118310765978,[(10687,1),(1483,1)]⟩ .empty) ⟨2232026138659,3611692781,920147812195,[(3611692781,1)]⟩ (.fork .empty ⟨3335533917421,52894607,304601104583,[(20399,1),(2593,1)]⟩ .empty)) ⟨3532067864887,53516179771,1741444222908,[(472103,1),(113357,1)]⟩ (.fork (.fork .empty ⟨4219202798683,469113053,192090098065,[(469113053,1)]⟩ .empty) ⟨4674982352039,17061979387,4666181251490,[(17061979387,1)]⟩ (.fork .empty ⟨4962724144559,47803997,1781258391613,[(47803997,1)]⟩ .empty))))

def center_48 : Entry := ⟨980669289973,587931229,867934742447,[(52433,1),(11213,1)]⟩
def branch_48 := PrimeTree.fork branch_46 center_48 branch_47

def branch_49 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨6278415343259,716877751,5320961900121,[(483397,1),(1483,1)]⟩ .empty) ⟨7131763462511,809507771,1116442602491,[(367457,1),(2203,1)]⟩ .empty) ⟨8027030740153,4284593,1992653623329,[(4284593,1)]⟩ (.fork .empty ⟨9640419919783,12651469711,4618186454177,[(12651469711,1)]⟩ .empty)) ⟨17433618332927,19375897,10342322379841,[(19375897,1)]⟩ (.fork (.fork .empty ⟨18700169407919,861838391,14296580661136,[(185063,1),(4657,1)]⟩ .empty) ⟨21192407189323,3532067864887,64,[(3532067864887,1)]⟩ (.fork .empty ⟨23581060929593,24096337,5250788187973,[(24096337,1)]⟩ .empty))) ⟨28005889676657,1750368104791,65536,[(1750368104791,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨31977755465039,238639966157,9214397174592,[(238639966157,1)]⟩ .empty) ⟨36515064682853,12641987,12124484902971,[(12641987,1)]⟩ .empty) ⟨44663321036879,123186733,35507687258557,[(123186733,1)]⟩ (.fork .empty ⟨53763980660653,725090099,19212868956250,[(3943,1),(599,1),(307,1)]⟩ .empty)) ⟨69975342338557,5496021233,24116506433991,[(5496021233,1)]⟩ (.fork (.fork .empty ⟨73030129365707,36515064682853,4,[(36515064682853,1)]⟩ .empty) ⟨74799151146719,463445341,14166963733455,[(166169,1),(2789,1)]⟩ (.fork .empty ⟨80167334128619,54387607957,5253306748621,[(54387607957,1)]⟩ .empty))))

def branch_50 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨106946049148039,659208607,100236694188583,[(659208607,1)]⟩ .empty) ⟨116873553396599,3887750429,17113029465981,[(3887750429,1)]⟩ .empty) ⟨126763525022039,4140704417,37644910715382,[(4140704417,1)]⟩ (.fork .empty ⟨150118040512439,2028622169087,5031916130656,[(2028622169087,1)]⟩ .empty)) ⟨600472272319919,13053745050433,70368744177664,[(6456551,1),(2021783,1)]⟩ (.fork (.fork .empty ⟨602719248291701,2687112119,483422195932346,[(339239,1),(89,2)]⟩ .empty) ⟨626576799856951,1402208347,407984678739164,[(99103,1),(14149,1)]⟩ (.fork .empty ⟨750068213534639,4746125701,592134601844807,[(1737871,1),(2731,1)]⟩ .empty))) ⟨819055185112349,77532675607,736557146021872,[(372061,1),(208387,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨1099133625910319,134730770521,174768636399041,[(134730770521,1)]⟩ .empty) ⟨1453512134336123,221817391,875352881475865,[(221817391,1)]⟩ .empty) ⟨1687653305858519,116717933,443979397600357,[(116717933,1)]⟩ (.fork .empty ⟨1879579092338639,384057844777,462225215485277,[(384057844777,1)]⟩ .empty)) ⟨2222010894896321,3487586161,924862350051996,[(3487586161,1)]⟩ (.fork (.fork .empty ⟨2401884751986719,294525409,992440623840180,[(294525409,1)]⟩ .empty) ⟨2885988038998679,906972985229,1664188500999064,[(906972985229,1)]⟩ (.fork .empty ⟨3459522655386163,22007981573,2323255692477184,[(22007981573,1)]⟩ .empty))))

def center_51 : Entry := ⟨96092226594233,1091957120389,39877102172995,[(1091957120389,1)]⟩
def branch_51 := PrimeTree.fork branch_49 center_51 branch_50

def center_52 : Entry := ⟨5114489443229,2473157371,3327326695793,[(95191,1),(25981,1)]⟩
def branch_52 := PrimeTree.fork branch_48 center_52 branch_51

def branch_53 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨5725470323193253,481455627581,3844476211946465,[(481455627581,1)]⟩ .empty) ⟨6750611374787279,639572173,54094338820359,[(639572173,1)]⟩ .empty) ⟨21616913072795039,372705397806811,7210506205376237,[(96667471,1),(3855541,1)]⟩ (.fork .empty ⟨27002441801855519,1135087771,22677901739846581,[(1135087771,1)]⟩ .empty)) ⟨34744129394251363,3234137843,16000419063867897,[(550117,1),(5879,1)]⟩ (.fork (.fork .empty ⟨39568661443190879,6607134451,36498052904556717,[(6607134451,1)]⟩ .empty) ⟨54192378668468039,1994956933,36206906508098519,[(1994956933,1)]⟩ (.fork .empty ⟨85132351905820819,834630901037459,55300163342102346,[(46595071,1),(17912429,1)]⟩ .empty))) ⟨135105670591491599,96092226594233,61893472451004323,[(96092226594233,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨157701709755069479,335191802779,69958114446192991,[(335191802779,1)]⟩ .empty) ⟨168765191115721199,9640419919783,32064874416433422,[(9640419919783,1)]⟩ .empty) ⟨216769610351614319,17433618332927,145615262355386274,[(17433618332927,1)]⟩ (.fork .empty ⟨232978673795099993,572769751,133298371711900220,[(218531,1),(2621,1)]⟩ .empty)) ⟨504994929745466159,778697389,11641146917495241,[(778697389,1)]⟩ (.fork (.fork .empty ⟨540422632744394399,2232026138659,12118498734468606,[(2232026138659,1)]⟩ .empty) ⟨636495713911514473,69975342338557,25951454086465403,[(69975342338557,1)]⟩ (.fork .empty ⟨714708983775706919,5114489443229,21399444439115873,[(5114489443229,1)]⟩ .empty))))

def branch_54 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨1587142822387842719,12202462369,217630260350756105,[(12202462369,1)]⟩ .empty) ⟨1950925565718969839,2222010894896321,1203406965960286301,[(2222010894896321,1)]⟩ .empty) ⟨5193461078276430959,367774112437,1096463486541273802,[(367774112437,1)]⟩ (.fork .empty ⟨5419238110115029199,990521118451,5040640390643138680,[(990521118451,1)]⟩ .empty)) ⟨7803702370426042079,95723561821,5090895272169783202,[(95723561821,1)]⟩ (.fork (.fork .empty ⟨7941210029545993199,142894339611077,5760332973376505996,[(1434350899,1),(99623,1)]⟩ .empty) ⟨8225639767544394427,61836559549,4624547481528209966,[(61836559549,1)]⟩ (.fork .empty ⟨12193284935021790599,200937426832039,4267033371634743376,[(502882909,1),(399571,1)]⟩ .empty))) ⟨14284285405270040159,2776277298239,14254015787585306615,[(19520593,1),(142223,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨15770169071332275599,2326669972164691,4401134507722931750,[(283389149,1),(8210159,1)]⟩ .empty) ⟨21676950692187991199,28005889676657,20899339096274285294,[(28005889676657,1)]⟩ .empty) ⟨48773138626174762799,1308081816933293,27671355156236349632,[(1964726971,1),(665783,1)]⟩ (.fork .empty ⟨57829717457368964819,2080969634297,14348844825870492293,[(21854563,1),(95219,1)]⟩ .empty)) ⟨89276784720715191599,1716690301891,70971064139441566583,[(520051591,1),(3301,1)]⟩ (.fork (.fork .empty ⟨114671067817227601679,23581060929593,59945709824505401250,[(23581060929593,1)]⟩ .empty) ⟨195092555237995615199,24238684651,11229359115931404585,[(24238684651,1)]⟩ (.fork .empty ⟨258009904881710621639,34744129394251363,68113637440733950642,[(34744129394251363,1)]⟩ .empty))))

def center_55 : Entry := ⟨867078108513096479,10876817136821,138644499109297900,[(31035919,1),(350459,1)]⟩
def branch_55 := PrimeTree.fork branch_53 center_55 branch_54

def branch_56 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨343417613240842800659,1196668780327561,300111644242023182557,[(53512751,1),(22362311,1)]⟩ .empty) ⟨435387665256907731133,5725470323193253,338320722344476276161,[(5725470323193253,1)]⟩ .empty) ⟨454495395764020010399,32008354495027,177740231022404006611,[(33112559,1),(966653,1)]⟩ (.fork .empty ⟨458684270787029807519,3459522655386163,178460127425845372482,[(3459522655386163,1)]⟩ .empty)) ⟨519346107474411016799,34077955687,329489454679029464228,[(34077955687,1)]⟩ (.fork (.fork .empty ⟨686835226481685601319,343417613240842800659,4,[(343417613240842800659,1)]⟩ .empty) ⟨716694173864365296599,636495713911514473,684679518739784736099,[(636495713911514473,1)]⟩ (.fork .empty ⟨914847675735442476913,863761412231,320784805920449788990,[(863761412231,1)]⟩ .empty))) ⟨1032039609551914083119,5334599605397,338598445720159485042,[(13262857,1),(402221,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨2866776691522102959599,819055185112349,2353948371414947638500,[(819055185112349,1)]⟩ .empty) ⟨4128158434513238405279,8027030740153,2947141844729512302451,[(8027030740153,1)]⟩ .empty) ⟨4557578821649200947599,106946049148039,3086453054694646616416,[(106946049148039,1)]⟩ (.fork .empty ⟨5207887350052764577199,4219202798683,3837377080648798644434,[(4219202798683,1)]⟩ .empty)) ⟨6450247562691138406199,232978673795099993,325487476070943724410,[(232978673795099993,1)]⟩ (.fork (.fork .empty ⟨6562913503798640308319,11097263300681,3874150137292182502592,[(282279737,1),(39313,1)]⟩ .empty) ⟨8342419387129456028399,126763525022039,612665191108321040730,[(126763525022039,1)]⟩ (.fork .empty ⟨11467106773852043714399,80167334128619,3309031110385076547248,[(80167334128619,1)]⟩ .empty))))

def branch_57 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty ⟨25800990238315971478799,626576799856951,23023956843734281950548,[(626576799856951,1)]⟩ .empty) ⟨41018209390994747511599,991948485089,16946611866175289898378,[(991948485089,1)]⟩ .empty) ⟨60107016004289542688399,85132351905820819,2313103172564604999483,[(85132351905820819,1)]⟩ (.fork .empty ⟨96438367884295045168559,50264922926633,43779176207464344469147,[(164833831,1),(304943,1)]⟩ .empty)) ⟨103203960899453885671199,563327256857,102347660978569411143417,[(563327256857,1)]⟩ (.fork (.fork .empty ⟨110198895987452785072559,53763980660653,60620944276530087594608,[(53763980660653,1)]⟩ .empty) ⟨136396191082894823480399,67355678075753957,19143825993757239165149,[(1415077379,1),(47598583,1)]⟩ (.fork .empty ⟨164072837693395357927199,21192407189323,76252140350361312678416,[(21192407189323,1)]⟩ .empty))) ⟨187483943996790183943199,57829717457368964819,120327012057395581529429,[(57829717457368964819,1)]⟩ (.fork (.fork (.fork (.fork .empty ⟨220397791931584504277039,8225639767544394427,17434391094119935846681,[(8225639767544394427,1)]⟩ .empty) ⟨240428063982589578295199,129401541433040677231,157952306511962610698169,[(59061596557,1),(2190959083,1)]⟩ .empty) ⟨274734089690872742330399,23631007198595625523,258338046529870802659057,[(5966681209,1),(3960494347,1)]⟩ (.fork .empty ⟨385753471417620249783839,435387665256907731133,162403997227086197399154,[(435387665256907731133,1)]⟩ .empty)) ⟨440795583863169008554079,220397791931584504277039,4,[(220397791931584504277039,1)]⟩ (.fork (.fork .empty ⟨700773319613348937315359,914847675735442476913,146593615426702255539736,[(914847675735442476913,1)]⟩ .empty) ⟨1094958312242609361947399,3335533917421,531041554018756342261773,[(3335533917421,1)]⟩ (.fork .empty ⟨9854624805524900072872199,1453512134336123,35495659377866564098302,[(1453512134336123,1)]⟩ .empty))))

def center_58 : Entry := ⟨15026754005270876068199,602719248291701,14368154571891620989807,[(602719248291701,1)]⟩
def branch_58 := PrimeTree.fork branch_56 center_58 branch_57

def center_59 : Entry := ⟨267142294691556364079,7131763462511,68495419925048123650,[(7131763462511,1)]⟩
def branch_59 := PrimeTree.fork branch_55 center_59 branch_58

def center_60 : Entry := ⟨5404229573062319,73030129365707,2858228553568575,[(73030129365707,1)]⟩
def branch_60 := PrimeTree.fork branch_52 center_60 branch_59

def center_61 : Entry := ⟨321253733159,1264778477,29653260401,[(1264778477,1)]⟩
def branch_61 := PrimeTree.fork branch_45 center_61 branch_60

def center_62 : Entry := ⟨43316743,9127,23198115,[(9127,1)]⟩
def branch_62 := PrimeTree.fork branch_30 center_62 branch_61

def primeIndex := branch_62
set_option maxRecDepth 8192 in
theorem branch_0_numerical : branch_0.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_1_numerical : branch_1.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_2_numerical : branch_2.allP Entry.test=true :=
  @forkOK branch_0 branch_1 center_2 Entry.test branch_0_numerical (by decide +kernel) branch_1_numerical
set_option maxRecDepth 8192 in
theorem branch_3_numerical : branch_3.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_4_numerical : branch_4.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_5_numerical : branch_5.allP Entry.test=true :=
  @forkOK branch_3 branch_4 center_5 Entry.test branch_3_numerical (by decide +kernel) branch_4_numerical
set_option maxRecDepth 8192 in
theorem branch_6_numerical : branch_6.allP Entry.test=true :=
  @forkOK branch_2 branch_5 center_6 Entry.test branch_2_numerical (by decide +kernel) branch_5_numerical
set_option maxRecDepth 8192 in
theorem branch_7_numerical : branch_7.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_8_numerical : branch_8.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_9_numerical : branch_9.allP Entry.test=true :=
  @forkOK branch_7 branch_8 center_9 Entry.test branch_7_numerical (by decide +kernel) branch_8_numerical
set_option maxRecDepth 8192 in
theorem branch_10_numerical : branch_10.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_11_numerical : branch_11.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_12_numerical : branch_12.allP Entry.test=true :=
  @forkOK branch_10 branch_11 center_12 Entry.test branch_10_numerical (by decide +kernel) branch_11_numerical
set_option maxRecDepth 8192 in
theorem branch_13_numerical : branch_13.allP Entry.test=true :=
  @forkOK branch_9 branch_12 center_13 Entry.test branch_9_numerical (by decide +kernel) branch_12_numerical
set_option maxRecDepth 8192 in
theorem branch_14_numerical : branch_14.allP Entry.test=true :=
  @forkOK branch_6 branch_13 center_14 Entry.test branch_6_numerical (by decide +kernel) branch_13_numerical
set_option maxRecDepth 8192 in
theorem branch_15_numerical : branch_15.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_16_numerical : branch_16.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_17_numerical : branch_17.allP Entry.test=true :=
  @forkOK branch_15 branch_16 center_17 Entry.test branch_15_numerical (by decide +kernel) branch_16_numerical
set_option maxRecDepth 8192 in
theorem branch_18_numerical : branch_18.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_19_numerical : branch_19.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_20_numerical : branch_20.allP Entry.test=true :=
  @forkOK branch_18 branch_19 center_20 Entry.test branch_18_numerical (by decide +kernel) branch_19_numerical
set_option maxRecDepth 8192 in
theorem branch_21_numerical : branch_21.allP Entry.test=true :=
  @forkOK branch_17 branch_20 center_21 Entry.test branch_17_numerical (by decide +kernel) branch_20_numerical
set_option maxRecDepth 8192 in
theorem branch_22_numerical : branch_22.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_23_numerical : branch_23.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_24_numerical : branch_24.allP Entry.test=true :=
  @forkOK branch_22 branch_23 center_24 Entry.test branch_22_numerical (by decide +kernel) branch_23_numerical
set_option maxRecDepth 8192 in
theorem branch_25_numerical : branch_25.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_26_numerical : branch_26.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_27_numerical : branch_27.allP Entry.test=true :=
  @forkOK branch_25 branch_26 center_27 Entry.test branch_25_numerical (by decide +kernel) branch_26_numerical
set_option maxRecDepth 8192 in
theorem branch_28_numerical : branch_28.allP Entry.test=true :=
  @forkOK branch_24 branch_27 center_28 Entry.test branch_24_numerical (by decide +kernel) branch_27_numerical
set_option maxRecDepth 8192 in
theorem branch_29_numerical : branch_29.allP Entry.test=true :=
  @forkOK branch_21 branch_28 center_29 Entry.test branch_21_numerical (by decide +kernel) branch_28_numerical
set_option maxRecDepth 8192 in
theorem branch_30_numerical : branch_30.allP Entry.test=true :=
  @forkOK branch_14 branch_29 center_30 Entry.test branch_14_numerical (by decide +kernel) branch_29_numerical
set_option maxRecDepth 8192 in
theorem branch_31_numerical : branch_31.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_32_numerical : branch_32.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_33_numerical : branch_33.allP Entry.test=true :=
  @forkOK branch_31 branch_32 center_33 Entry.test branch_31_numerical (by decide +kernel) branch_32_numerical
set_option maxRecDepth 8192 in
theorem branch_34_numerical : branch_34.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_35_numerical : branch_35.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_36_numerical : branch_36.allP Entry.test=true :=
  @forkOK branch_34 branch_35 center_36 Entry.test branch_34_numerical (by decide +kernel) branch_35_numerical
set_option maxRecDepth 8192 in
theorem branch_37_numerical : branch_37.allP Entry.test=true :=
  @forkOK branch_33 branch_36 center_37 Entry.test branch_33_numerical (by decide +kernel) branch_36_numerical
set_option maxRecDepth 8192 in
theorem branch_38_numerical : branch_38.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_39_numerical : branch_39.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_40_numerical : branch_40.allP Entry.test=true :=
  @forkOK branch_38 branch_39 center_40 Entry.test branch_38_numerical (by decide +kernel) branch_39_numerical
set_option maxRecDepth 8192 in
theorem branch_41_numerical : branch_41.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_42_numerical : branch_42.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_43_numerical : branch_43.allP Entry.test=true :=
  @forkOK branch_41 branch_42 center_43 Entry.test branch_41_numerical (by decide +kernel) branch_42_numerical
set_option maxRecDepth 8192 in
theorem branch_44_numerical : branch_44.allP Entry.test=true :=
  @forkOK branch_40 branch_43 center_44 Entry.test branch_40_numerical (by decide +kernel) branch_43_numerical
set_option maxRecDepth 8192 in
theorem branch_45_numerical : branch_45.allP Entry.test=true :=
  @forkOK branch_37 branch_44 center_45 Entry.test branch_37_numerical (by decide +kernel) branch_44_numerical
set_option maxRecDepth 8192 in
theorem branch_46_numerical : branch_46.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_47_numerical : branch_47.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_48_numerical : branch_48.allP Entry.test=true :=
  @forkOK branch_46 branch_47 center_48 Entry.test branch_46_numerical (by decide +kernel) branch_47_numerical
set_option maxRecDepth 8192 in
theorem branch_49_numerical : branch_49.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_50_numerical : branch_50.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_51_numerical : branch_51.allP Entry.test=true :=
  @forkOK branch_49 branch_50 center_51 Entry.test branch_49_numerical (by decide +kernel) branch_50_numerical
set_option maxRecDepth 8192 in
theorem branch_52_numerical : branch_52.allP Entry.test=true :=
  @forkOK branch_48 branch_51 center_52 Entry.test branch_48_numerical (by decide +kernel) branch_51_numerical
set_option maxRecDepth 8192 in
theorem branch_53_numerical : branch_53.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_54_numerical : branch_54.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_55_numerical : branch_55.allP Entry.test=true :=
  @forkOK branch_53 branch_54 center_55 Entry.test branch_53_numerical (by decide +kernel) branch_54_numerical
set_option maxRecDepth 8192 in
theorem branch_56_numerical : branch_56.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_57_numerical : branch_57.allP Entry.test=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_58_numerical : branch_58.allP Entry.test=true :=
  @forkOK branch_56 branch_57 center_58 Entry.test branch_56_numerical (by decide +kernel) branch_57_numerical
set_option maxRecDepth 8192 in
theorem branch_59_numerical : branch_59.allP Entry.test=true :=
  @forkOK branch_55 branch_58 center_59 Entry.test branch_55_numerical (by decide +kernel) branch_58_numerical
set_option maxRecDepth 8192 in
theorem branch_60_numerical : branch_60.allP Entry.test=true :=
  @forkOK branch_52 branch_59 center_60 Entry.test branch_52_numerical (by decide +kernel) branch_59_numerical
set_option maxRecDepth 8192 in
theorem branch_61_numerical : branch_61.allP Entry.test=true :=
  @forkOK branch_45 branch_60 center_61 Entry.test branch_45_numerical (by decide +kernel) branch_60_numerical
set_option maxRecDepth 8192 in
theorem branch_62_numerical : branch_62.allP Entry.test=true :=
  @forkOK branch_30 branch_61 center_62 Entry.test branch_30_numerical (by decide +kernel) branch_61_numerical
set_option maxRecDepth 8192 in
theorem branch_0_links : branch_0.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_1_links : branch_1.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_2_links : branch_2.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_0 branch_1 center_2 (Entry.linked primeIndex) branch_0_links (by decide +kernel) branch_1_links
set_option maxRecDepth 8192 in
theorem branch_3_links : branch_3.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_4_links : branch_4.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_5_links : branch_5.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_3 branch_4 center_5 (Entry.linked primeIndex) branch_3_links (by decide +kernel) branch_4_links
set_option maxRecDepth 8192 in
theorem branch_6_links : branch_6.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_2 branch_5 center_6 (Entry.linked primeIndex) branch_2_links (by decide +kernel) branch_5_links
set_option maxRecDepth 8192 in
theorem branch_7_links : branch_7.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_8_links : branch_8.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_9_links : branch_9.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_7 branch_8 center_9 (Entry.linked primeIndex) branch_7_links (by decide +kernel) branch_8_links
set_option maxRecDepth 8192 in
theorem branch_10_links : branch_10.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_11_links : branch_11.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_12_links : branch_12.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_10 branch_11 center_12 (Entry.linked primeIndex) branch_10_links (by decide +kernel) branch_11_links
set_option maxRecDepth 8192 in
theorem branch_13_links : branch_13.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_9 branch_12 center_13 (Entry.linked primeIndex) branch_9_links (by decide +kernel) branch_12_links
set_option maxRecDepth 8192 in
theorem branch_14_links : branch_14.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_6 branch_13 center_14 (Entry.linked primeIndex) branch_6_links (by decide +kernel) branch_13_links
set_option maxRecDepth 8192 in
theorem branch_15_links : branch_15.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_16_links : branch_16.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_17_links : branch_17.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_15 branch_16 center_17 (Entry.linked primeIndex) branch_15_links (by decide +kernel) branch_16_links
set_option maxRecDepth 8192 in
theorem branch_18_links : branch_18.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_19_links : branch_19.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_20_links : branch_20.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_18 branch_19 center_20 (Entry.linked primeIndex) branch_18_links (by decide +kernel) branch_19_links
set_option maxRecDepth 8192 in
theorem branch_21_links : branch_21.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_17 branch_20 center_21 (Entry.linked primeIndex) branch_17_links (by decide +kernel) branch_20_links
set_option maxRecDepth 8192 in
theorem branch_22_links : branch_22.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_23_links : branch_23.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_24_links : branch_24.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_22 branch_23 center_24 (Entry.linked primeIndex) branch_22_links (by decide +kernel) branch_23_links
set_option maxRecDepth 8192 in
theorem branch_25_links : branch_25.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_26_links : branch_26.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_27_links : branch_27.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_25 branch_26 center_27 (Entry.linked primeIndex) branch_25_links (by decide +kernel) branch_26_links
set_option maxRecDepth 8192 in
theorem branch_28_links : branch_28.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_24 branch_27 center_28 (Entry.linked primeIndex) branch_24_links (by decide +kernel) branch_27_links
set_option maxRecDepth 8192 in
theorem branch_29_links : branch_29.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_21 branch_28 center_29 (Entry.linked primeIndex) branch_21_links (by decide +kernel) branch_28_links
set_option maxRecDepth 8192 in
theorem branch_30_links : branch_30.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_14 branch_29 center_30 (Entry.linked primeIndex) branch_14_links (by decide +kernel) branch_29_links
set_option maxRecDepth 8192 in
theorem branch_31_links : branch_31.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_32_links : branch_32.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_33_links : branch_33.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_31 branch_32 center_33 (Entry.linked primeIndex) branch_31_links (by decide +kernel) branch_32_links
set_option maxRecDepth 8192 in
theorem branch_34_links : branch_34.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_35_links : branch_35.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_36_links : branch_36.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_34 branch_35 center_36 (Entry.linked primeIndex) branch_34_links (by decide +kernel) branch_35_links
set_option maxRecDepth 8192 in
theorem branch_37_links : branch_37.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_33 branch_36 center_37 (Entry.linked primeIndex) branch_33_links (by decide +kernel) branch_36_links
set_option maxRecDepth 8192 in
theorem branch_38_links : branch_38.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_39_links : branch_39.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_40_links : branch_40.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_38 branch_39 center_40 (Entry.linked primeIndex) branch_38_links (by decide +kernel) branch_39_links
set_option maxRecDepth 8192 in
theorem branch_41_links : branch_41.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_42_links : branch_42.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_43_links : branch_43.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_41 branch_42 center_43 (Entry.linked primeIndex) branch_41_links (by decide +kernel) branch_42_links
set_option maxRecDepth 8192 in
theorem branch_44_links : branch_44.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_40 branch_43 center_44 (Entry.linked primeIndex) branch_40_links (by decide +kernel) branch_43_links
set_option maxRecDepth 8192 in
theorem branch_45_links : branch_45.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_37 branch_44 center_45 (Entry.linked primeIndex) branch_37_links (by decide +kernel) branch_44_links
set_option maxRecDepth 8192 in
theorem branch_46_links : branch_46.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_47_links : branch_47.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_48_links : branch_48.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_46 branch_47 center_48 (Entry.linked primeIndex) branch_46_links (by decide +kernel) branch_47_links
set_option maxRecDepth 8192 in
theorem branch_49_links : branch_49.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_50_links : branch_50.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_51_links : branch_51.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_49 branch_50 center_51 (Entry.linked primeIndex) branch_49_links (by decide +kernel) branch_50_links
set_option maxRecDepth 8192 in
theorem branch_52_links : branch_52.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_48 branch_51 center_52 (Entry.linked primeIndex) branch_48_links (by decide +kernel) branch_51_links
set_option maxRecDepth 8192 in
theorem branch_53_links : branch_53.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_54_links : branch_54.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_55_links : branch_55.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_53 branch_54 center_55 (Entry.linked primeIndex) branch_53_links (by decide +kernel) branch_54_links
set_option maxRecDepth 8192 in
theorem branch_56_links : branch_56.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_57_links : branch_57.allP (Entry.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_58_links : branch_58.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_56 branch_57 center_58 (Entry.linked primeIndex) branch_56_links (by decide +kernel) branch_57_links
set_option maxRecDepth 8192 in
theorem branch_59_links : branch_59.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_55 branch_58 center_59 (Entry.linked primeIndex) branch_55_links (by decide +kernel) branch_58_links
set_option maxRecDepth 8192 in
theorem branch_60_links : branch_60.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_52 branch_59 center_60 (Entry.linked primeIndex) branch_52_links (by decide +kernel) branch_59_links
set_option maxRecDepth 8192 in
theorem branch_61_links : branch_61.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_45 branch_60 center_61 (Entry.linked primeIndex) branch_45_links (by decide +kernel) branch_60_links
set_option maxRecDepth 8192 in
theorem branch_62_links : branch_62.allP (Entry.linked primeIndex)=true :=
  @forkOK branch_30 branch_61 center_62 (Entry.linked primeIndex) branch_30_links (by decide +kernel) branch_61_links
theorem certified_prime : ∀ p : ℕ, available primeIndex p=true → p.Prime :=
  tree_sound primeIndex branch_62_numerical branch_62_links
end SolverBTriangularPrimes

namespace SolverBTriangular
open OMA.S_oeis_a225400

lemma twice_tri (k : ℕ) : 2*tri k=k*(k+1) := by
  have even : 2∣k*(k+1) := by
    by_cases h : 2∣k
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (by omega : 2∣k+1) _
  exact Nat.mul_div_cancel' even

lemma index_le_tri (k : ℕ) : k≤tri k := by
  by_cases z : k=0
  · subst k; decide
  have le := Nat.mul_le_mul_left k (by omega : 2≤k+1)
  nlinarith [twice_tri k]

lemma prime_not_in_tri {r k : ℕ} (pr : r.Prime) (pos : 0<k) (lt : k+1<r) : ¬r∣tri k := by
  intro d
  have h : r∣k*(k+1) := (twice_tri k) ▸ dvd_mul_of_dvd_right d 2
  rcases pr.dvd_mul.mp h with h|h
  · have := Nat.le_of_dvd pos h; omega
  · have := Nat.le_of_dvd (by omega) h; omega

/-- For the prime P = 2BQ-1, all proper nontrivial triangular divisors
of T(P) come from B if Q is prime and exceeds 2B+1. -/
theorem divisor_transfer {B Q P k : ℕ} (bp : 0<B) (qp : Q.Prime) (pp : P.Prime)
    (large : 2*B+1<Q) (rel : P+1=2*(B*Q)) (low : 1<k) :
    (k<P ∧ tri k∣tri P) ↔ tri k∣B := by
  have tP : tri P=P*(B*Q) := by
    unfold tri
    rw [rel]
    have e : P*(2*(B*Q))=P*(B*Q)*2 := by ring
    rw [e,Nat.mul_div_cancel _ (by decide : 0<2)]
  have bigB : B<P := by
    have e : Q≤B*Q := Nat.le_mul_of_pos_left Q bp
    omega
  constructor
  · rintro ⟨lt,dv⟩
    rw [tP] at dv
    have pn : ¬P∣tri k := by
      intro h
      have d : P∣k*(k+1) := (twice_tri k) ▸ dvd_mul_of_dvd_right h 2
      rcases pp.dvd_mul.mp d with dk|dk
      · exact (Nat.not_dvd_of_pos_of_lt (by omega) lt) dk
      have ke : k+1=P := by have := Nat.le_of_dvd (by omega : 0<k+1) dk; omega
      have tk : tri k=(B*Q-1)*P := by
        have e : k=2*(B*Q-1) := by omega
        have t := twice_tri k
        rw [ke,e] at t
        rw [e]
        nlinarith
      rw [tk,mul_comm P] at dv
      have h' := (Nat.mul_dvd_mul_iff_right pp.pos).mp dv
      have one : B*Q-1∣1 := by
        have d1 := Nat.dvd_sub h' (dvd_refl (B*Q-1))
        have val : B*Q-(B*Q-1)=1 := by
          have pos := Nat.mul_pos bp qp.pos
          omega
        rwa [val] at d1
      have bound := Nat.le_of_dvd (by decide : 0<1) one
      have qq : Q≤B*Q := Nat.le_mul_of_pos_left Q bp
      omega
    have inner : tri k∣B*Q := (pp.coprime_iff_not_dvd.mpr pn).symm.dvd_of_dvd_mul_left dv
    have bound := Nat.le_of_dvd (Nat.mul_pos bp qp.pos) inner
    have kq : k+1<Q := by
      by_contra! opp
      have both := Nat.mul_le_mul (by omega : 2*B+1≤k) opp
      nlinarith [twice_tri k,qp.pos]
    exact (qp.coprime_iff_not_dvd.mpr (prime_not_in_tri qp (by omega) kq)).symm.dvd_of_dvd_mul_right inner
  · intro h
    have bound := Nat.le_of_dvd bp h
    refine ⟨by have := index_le_tri k; omega,?_⟩
    rw [tP]
    exact h.trans ((dvd_mul_right B Q).trans (dvd_mul_left (B*Q) P))

end SolverBTriangular

namespace SolverBTriangular

abbrev Factor := ℕ × ℕ

def fprod : List Factor → ℕ
  | [] => 1
  | t::ts => t.1^t.2*fprod ts

def factorDivs : List Factor → List ℕ
  | [] => [1]
  | t::ts => (List.range (t.2+1)).flatMap (fun j => (factorDivs ts).map (fun d => t.1^j*d))

lemma split_prime_pow {p m : ℕ} (prime : p.Prime) (e d : ℕ) (dv : d∣p^e*m) :
    ∃ j ≤ e, ∃ t, t∣m ∧ d=p^j*t := by
  induction e generalizing d with
  | zero => exact ⟨0,le_rfl,d,by simpa using dv,by simp⟩
  | succ e ih =>
    rw [pow_succ',mul_assoc] at dv
    by_cases pd : p∣d
    · obtain ⟨x,rfl⟩ := pd
      obtain ⟨j,hj,t,ht,eq⟩ := ih x ((Nat.mul_dvd_mul_iff_left prime.pos).mp dv)
      exact ⟨j+1,by omega,t,ht,by rw [eq,pow_succ',mul_assoc]⟩
    · have inner := (prime.coprime_iff_not_dvd.mpr pd).symm.dvd_of_dvd_mul_left dv
      obtain ⟨j,hj,t,ht,eq⟩ := ih d inner
      exact ⟨j,by omega,t,ht,eq⟩

lemma split_factors (ts : List Factor) (pr : ∀ t ∈ ts,t.1.Prime) (m d : ℕ) (dv : d∣fprod ts*m) :
    ∃ x ∈ factorDivs ts, ∃ y, y∣m ∧ d=x*y := by
  induction ts generalizing d with
  | nil => exact ⟨1,by simp [factorDivs],d,by simpa [fprod] using dv,by simp⟩
  | cons t ts ih =>
    change d∣(t.1^t.2*fprod ts)*m at dv
    rw [mul_assoc] at dv
    obtain ⟨j,hj,k,hk,eq⟩ := split_prime_pow (pr t (by simp)) t.2 d dv
    obtain ⟨x,hx,y,hy,ex⟩ := ih (fun p hp => pr p (List.mem_cons_of_mem _ hp)) k hk
    refine ⟨t.1^j*x,?_,y,hy,by rw [eq,ex,mul_assoc]⟩
    apply List.mem_flatMap.mpr
    exact ⟨j,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨x,hx,rfl⟩⟩

lemma whole_factors (ts : List Factor) (pr : ∀ t ∈ ts,t.1.Prime) {d : ℕ} (dv : d∣fprod ts) :
    d∈factorDivs ts := by
  obtain ⟨x,hx,y,hy,eq⟩ := split_factors ts pr 1 d (by simpa using dv)
  have one : y=1 := Nat.dvd_one.mp hy
  simpa [eq,one] using hx

end SolverBTriangular

namespace SolverBTriangular
open OMA.S_oeis_a225400

def master : ℕ := 72201776446800
def leftFs : List Factor := [(2,4),(3,3),(5,2)]
def rightFs : List Factor := [(7,1),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1),(31,1)]
def indices : List ℕ := [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,38,39,44,45,50,51,54,55,56,57,62,65,68,69,75,76,77,84,87,90,91,92,95,99,104,114,115,116,119,132,135,143,144,152,153,154,155,160,170,174,175,186,189,203,207,208,209,216,220,224,230,231,247,252,260,272,275,279,285,299,322,340,341,350,351,377,390,399,434,455,459,464,475,493,494,495,527,550,551,560,594,608,620,650,713,714,759,782,805,836,899,935,1044,1104,1196,1275,1287,1364,1425,1449,1495,1595,1767,2001,2015,2079,2184,2232,2261,2464,2639,2736,2925,2975,3059,3450,4185,4199,4640,4784,4959,5642,5796,5984,6324,6669,7656,7904,9424,10556,11780,11934,12121,13299,19227,21735,27404,31464,122264]
def rightVals : List ℕ := [1,31,29,899,23,713,667,20677,19,589,551,17081,437,13547,12673,392863,17,527,493,15283,391,12121,11339,351509,323,10013,9367,290377,7429,230299,215441,6678671,13,403,377,11687,299,9269,8671,268801,247,7657,7163,222053,5681,176111,164749,5107219,221,6851,6409,198679,5083,157573,147407,4569617,4199,130169,121771,3774901,96577,2993887,2800733,86822723,11,341,319,9889,253,7843,7337,227447,209,6479,6061,187891,4807,149017,139403,4321493,187,5797,5423,168113,4301,133331,124729,3866599,3553,110143,103037,3194147,81719,2533289,2369851,73465381,143,4433,4147,128557,3289,101959,95381,2956811,2717,84227,78793,2442583,62491,1937221,1812239,56179409,2431,75361,70499,2185469,55913,1733303,1621477,50265787,46189,1431859,1339481,41523911,1062347,32932757,30808063,955049953,7,217,203,6293,161,4991,4669,144739,133,4123,3857,119567,3059,94829,88711,2750041,119,3689,3451,106981,2737,84847,79373,2460563,2261,70091,65569,2032639,52003,1612093,1508087,46750697,91,2821,2639,81809,2093,64883,60697,1881607,1729,53599,50141,1554371,39767,1232777,1153243,35750533,1547,47957,44863,1390753,35581,1103011,1031849,31987319,29393,911183,852397,26424307,676039,20957209,19605131,607759061,77,2387,2233,69223,1771,54901,51359,1592129,1463,45353,42427,1315237,33649,1043119,975821,30250451,1309,40579,37961,1176791,30107,933317,873103,27066193,24871,771001,721259,22359029,572033,17733023,16588957,514257667,1001,31031,29029,899899,23023,713713,667667,20697677,19019,589589,551551,17098081,437437,13560547,12685673,393255863,17017,527527,493493,15298283,391391,12133121,11350339,351860509,323323,10023013,9376367,290667377,7436429,230529299,215656441,6685349671]

def backIndex (d : ℕ) := (Nat.sqrt (8*d+1)-1)/2
lemma back_tri (k : ℕ) : backIndex (tri k)=k := by
  have sq : 8*tri k+1=(2*k+1)^2 := by nlinarith [twice_tri k]
  rw [backIndex,sq,Nat.sqrt_eq']
  omega
def covers (d : ℕ) := if tri (backIndex d)=d ∧ 1<backIndex d then indices.contains (backIndex d) else true
def rightOK (x : ℕ) := rightVals.all (fun y => covers (x*y))

def left_0 : List ℕ := [1,5,25,3]
set_option maxRecDepth 8192 in
theorem scan_0 : left_0.all rightOK=true := by decide +kernel
def left_1 : List ℕ := [15,75,9,45]
set_option maxRecDepth 8192 in
theorem scan_1 : left_1.all rightOK=true := by decide +kernel
def left_2 : List ℕ := [225,27,135,675]
set_option maxRecDepth 8192 in
theorem scan_2 : left_2.all rightOK=true := by decide +kernel
def left_3 : List ℕ := [2,10,50,6]
set_option maxRecDepth 8192 in
theorem scan_3 : left_3.all rightOK=true := by decide +kernel
def left_4 : List ℕ := [30,150,18,90]
set_option maxRecDepth 8192 in
theorem scan_4 : left_4.all rightOK=true := by decide +kernel
def left_5 : List ℕ := [450,54,270,1350]
set_option maxRecDepth 8192 in
theorem scan_5 : left_5.all rightOK=true := by decide +kernel
def left_6 : List ℕ := [4,20,100,12]
set_option maxRecDepth 8192 in
theorem scan_6 : left_6.all rightOK=true := by decide +kernel
def left_7 : List ℕ := [60,300,36,180]
set_option maxRecDepth 8192 in
theorem scan_7 : left_7.all rightOK=true := by decide +kernel
def left_8 : List ℕ := [900,108,540,2700]
set_option maxRecDepth 8192 in
theorem scan_8 : left_8.all rightOK=true := by decide +kernel
def left_9 : List ℕ := [8,40,200,24]
set_option maxRecDepth 8192 in
theorem scan_9 : left_9.all rightOK=true := by decide +kernel
def left_10 : List ℕ := [120,600,72,360]
set_option maxRecDepth 8192 in
theorem scan_10 : left_10.all rightOK=true := by decide +kernel
def left_11 : List ℕ := [1800,216,1080,5400]
set_option maxRecDepth 8192 in
theorem scan_11 : left_11.all rightOK=true := by decide +kernel
def left_12 : List ℕ := [16,80,400,48]
set_option maxRecDepth 8192 in
theorem scan_12 : left_12.all rightOK=true := by decide +kernel
def left_13 : List ℕ := [240,1200,144,720]
set_option maxRecDepth 8192 in
theorem scan_13 : left_13.all rightOK=true := by decide +kernel
def left_14 : List ℕ := [3600,432,2160,10800]
set_option maxRecDepth 8192 in
theorem scan_14 : left_14.all rightOK=true := by decide +kernel
def leftVals := left_0 ++ left_1 ++ left_2 ++ left_3 ++ left_4 ++ left_5 ++ left_6 ++ left_7 ++ left_8 ++ left_9 ++ left_10 ++ left_11 ++ left_12 ++ left_13 ++ left_14
lemma appendOK {xs ys : List ℕ} (hx : xs.all rightOK=true) (hy : ys.all rightOK=true) : (xs++ys).all rightOK=true := by
  simp only [List.all_append,hx,hy,Bool.true_and]
theorem scans : leftVals.all rightOK=true := (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK scan_0 scan_1) scan_2) scan_3) scan_4) scan_5) scan_6) scan_7) scan_8) scan_9) scan_10) scan_11) scan_12) scan_13) scan_14)
theorem leftEq : leftVals=factorDivs leftFs := by decide +kernel
theorem rightEq : rightVals=factorDivs rightFs := by decide +kernel
theorem baseProd : master=fprod leftFs*fprod rightFs := by decide +kernel
theorem leftPrimes : leftFs.all (fun t => decide t.1.Prime)=true := by decide +kernel
theorem rightPrimes : rightFs.all (fun t => decide t.1.Prime)=true := by decide +kernel
theorem distinct : indices.Nodup := by decide +kernel

theorem master_cover {k : ℕ} (lo : 1<k) (div : tri k∣master) : k∈indices := by
  rw [baseProd] at div
  obtain ⟨x,hx,y,hy,eq⟩ := split_factors leftFs
    (fun t ht => of_decide_eq_true (List.all_eq_true.mp leftPrimes t ht)) (fprod rightFs) _ div
  have mem := whole_factors rightFs (fun t ht => of_decide_eq_true (List.all_eq_true.mp rightPrimes t ht)) hy
  rw [←leftEq] at hx
  rw [←rightEq] at mem
  have checked := List.all_eq_true.mp (List.all_eq_true.mp scans x hx) y mem
  change covers (x*y)=true at checked
  rw [←eq] at checked
  simpa [covers,back_tri,lo] using checked

def selected (B : ℕ) := indices.filter (fun k => decide (1<k ∧ tri k∣B))
theorem count_transfer {B Q P : ℕ} (bp : 0<B) (qp : Q.Prime) (pp : P.Prime)
    (large : 2*B+1<Q) (rel : P+1=2*(B*Q)) (dm : B∣master) : A225399 P=(selected B).length := by
  have eq : ((Finset.Ioo 1 P).filter (fun k => tri k∣tri P))=(selected B).toFinset := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_Ioo,List.mem_toFinset,selected,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨lo,hi⟩,dv⟩
      have small := (divisor_transfer bp qp pp large rel lo).mp ⟨hi,dv⟩
      exact ⟨master_cover lo (small.trans dm),lo,small⟩
    · rintro ⟨_,lo,dv⟩
      obtain ⟨hi,dd⟩ := (divisor_transfer bp qp pp large rel lo).mpr dv
      exact ⟨⟨lo,hi⟩,dd⟩
  unfold A225399
  rw [eq]
  exact List.toFinset_card_of_nodup (distinct.filter _)
end SolverBTriangular

namespace SolverBTriangular
open OMA.S_oeis_a225400 SolverBTriangularPrimes
structure Witness where
  target : ℕ
  divisor : ℕ
  q : ℕ
  p : ℕ
def witnesses : List Witness := [
  ⟨0,1,19,37⟩,
  ⟨1,3,43,257⟩,
  ⟨2,6,79,947⟩,
  ⟨3,36,311,22391⟩,
  ⟨4,30,269,16139⟩,
  ⟨5,90,733,131939⟩,
  ⟨6,180,1483,533879⟩,
  ⟨7,210,1697,712739⟩,
  ⟨8,420,3373,2833319⟩,
  ⟨9,630,5059,6374339⟩,
  ⟨10,1890,15187,57406859⟩,
  ⟨11,1260,10103,25459559⟩,
  ⟨12,2520,20173,101671919⟩,
  ⟨13,6930,55469,768800339⟩,
  ⟨14,18480,147853,5464646879⟩,
  ⟨15,20790,166351,6916874579⟩,
  ⟨16,13860,110899,3074120279⟩,
  ⟨17,27720,221797,12296425679⟩,
  ⟨18,41580,332767,27672903719⟩,
  ⟨19,83160,665299,110652529679⟩,
  ⟨20,138600,1109189,307467190799⟩,
  ⟨21,245700,1965631,965911073399⟩,
  ⟨22,235620,1885033,888302950919⟩,
  ⟨23,180180,1441673,519521282279⟩,
  ⟨24,556920,4455509,4962724144559⟩,
  ⟨25,360360,2882923,2077780264559⟩,
  ⟨26,540540,4324363,4674982352039⟩,
  ⟨27,1670760,13366169,44663321036879⟩,
  ⟨28,1081080,8648837,18700169407919⟩,
  ⟨29,1413720,11309791,31977755465039⟩,
  ⟨30,2702700,21621629,116873553396599⟩,
  ⟨31,2162160,17297321,74799151146719⟩,
  ⟨32,10838520,86708291,1879579092338639⟩,
  ⟨33,3063060,24504587,150118040512439⟩,
  ⟨34,8288280,66306497,1099133625910319⟩,
  ⟨35,13430340,107442851,2885988038998679⟩,
  ⟨36,6846840,54774773,750068213534639⟩,
  ⟨37,10270260,82162151,1687653305858519⟩,
  ⟨38,6126120,49009183,600472272319919⟩,
  ⟨39,12252240,98018189,2401884751986719⟩,
  ⟨40,20540520,164324257,6750611374787279⟩,
  ⟨41,49729680,397837483,39568661443190879⟩,
  ⟨42,99279180,794233543,157701709755069479⟩,
  ⟨43,18378360,147026981,5404229573062319⟩,
  ⟨44,41081040,328648469,27002441801855519⟩,
  ⟨45,58198140,465585143,54192378668468039⟩,
  ⟨46,36756720,294053891,21616913072795039⟩,
  ⟨47,177657480,1421259971,504994929745466159⟩,
  ⟨48,102702600,821620831,168765191115721199⟩,
  ⟨49,91891800,735134531,135105670591491599⟩,
  ⟨50,211351140,1690809389,714708983775706919⟩,
  ⟨51,116396280,931170697,216769610351614319⟩,
  ⟨52,314954640,2519637149,1587142822387842719⟩,
  ⟨53,183783600,1470268927,540422632744394399⟩,
  ⟨54,232792560,1862340679,867078108513096479⟩,
  ⟨55,569729160,4557833303,5193461078276430959⟩,
  ⟨56,992791800,7942334471,15770169071332275599⟩,
  ⟨57,349188840,2793510763,1950925565718969839⟩,
  ⟨58,704503800,5636030657,7941210029545993199⟩,
  ⟨59,944863920,7558911449,14284285405270040159⟩,
  ⟨60,872972100,6983776993,12193284935021790599⟩,
  ⟨61,581981400,4655851639,5419238110115029199⟩,
  ⟨62,698377680,5587021603,7803702370426042079⟩,
  ⟨63,4086122040,32688976501,267142294691556364079⟩,
  ⟨64,2362159800,18897278821,89276784720715191599⟩,
  ⟨65,1163962800,9311702527,21676950692187991199⟩,
  ⟨66,6551885340,52415082899,686835226481685601319⟩,
  ⟨67,5329724400,42637795283,454495395764020010399⟩,
  ⟨68,1745944200,13967553667,48773138626174762799⟩,
  ⟨69,5697291600,45578332999,519346107474411016799⟩,
  ⟨70,4015671660,32125373627,258009904881710621639⟩,
  ⟨71,2677114440,21416915561,114671067817227601679⟩,
  ⟨72,6692786100,53542288903,716694173864365296599⟩,
  ⟨73,30645915300,245167322597,15026754005270876068199⟩,
  ⟨74,3491888400,27935107439,195092555237995615199⟩,
  ⟨75,5354228880,42833831077,458684270787029807519⟩,
  ⟨76,22834211400,182673691703,8342419387129456028399⟩,
  ⟨77,18041423400,144331387679,5207887350052764577199⟩,
  ⟨78,16877460600,135019684823,4557578821649200947599⟩,
  ⟨79,8031343320,64250746633,1032039609551914083119⟩,
  ⟨80,20252952720,162023621803,6562913503798640308319⟩,
  ⟨81,20078358300,160626866657,6450247562691138406199⟩,
  ⟨82,92329637400,738637099223,136396191082894823480399⟩,
  ⟨83,13385572200,107084577659,2866776691522102959599⟩,
  ⟨84,61291830600,490334645057,60107016004289542688399⟩,
  ⟨85,16062686640,128501493151,4128158434513238405279⟩,
  ⟨86,50632381800,405059054431,41018209390994747511599⟩,
  ⟨87,261600639300,2092805115409,1094958312242609361947399⟩,
  ⟨88,26771144400,214169155463,11467106773852043714399⟩,
  ⟨89,82990547640,663924381277,110198895987452785072559⟩,
  ⟨90,77636318760,621090550303,96438367884295045168559⟩,
  ⟨91,122583661200,980669289973,240428063982589578295199⟩,
  ⟨92,40156716600,321253733159,25800990238315971478799⟩,
  ⟨93,131037706800,1048301654539,274734089690872742330399⟩,
  ⟨94,209280511440,1674244091797,700773319613348937315359⟩,
  ⟨95,101264763600,810118109501,164072837693395357927199⟩,
  ⟨96,165981095280,1327848762293,440795583863169008554079⟩,
  ⟨97,155272637520,1242181100221,385753471417620249783839⟩,
  ⟨98,108248540400,865988323279,187483943996790183943199⟩,
  ⟨99,80313433200,642507465983,103203960899453885671199⟩,
  ⟨100,784801917900,6278415343259,9854624805524900072872199⟩]
def witnessOK (w : Witness) :=
  (available primeIndex w.q && available primeIndex w.p) &&
  decide (0<w.divisor ∧ 2*w.divisor+1<w.q ∧ w.p+1=2*(w.divisor*w.q) ∧
    w.divisor∣master ∧ (selected w.divisor).length=w.target)
set_option maxRecDepth 8192 in
theorem allWitnesses : witnesses.all witnessOK=true := by decide +kernel
theorem coverage : witnesses.map Witness.target=List.range 101 := by decide +kernel
theorem finite_counts (n : ℕ) (hi : n ≤ 100) : ∃ m : ℕ, A225399 m=n := by
  have hm : n ∈ witnesses.map Witness.target := by rw [coverage]; exact List.mem_range.mpr (by omega)
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
  obtain ⟨primes,conditions⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp allWitnesses w hw)
  obtain ⟨prQ,prP⟩ := Bool.and_eq_true_iff.mp primes
  obtain ⟨bp,large,rel,dom,count⟩ := of_decide_eq_true conditions
  exact ⟨w.p,(count_transfer bp (certified_prime _ prQ) (certified_prime _ prP) large rel dom).trans count⟩
end SolverBTriangular

theorem OMA.solution : OMA.R_oeis_a225400_R1.H1 := SolverBTriangular.finite_counts

