import OMAReductions.R_oeis_a376118_R1_H3_R1_H1_R1_H4_R1

-- Reuses the merged census by @lastguru-net, with its original credits below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a376118.R1.H2.R1.H4.R1.H3.lean

/-!
# The wider alphabets of cryptarithmically unique prime palindromes

The half-word determines the digit pattern. Every row is excluded by certificates for two distinct prime assignments.
The palette split uses the relationship between the center and earlier symbols.

The decimal-painting and primality certificate lemmas are adapted from the
one- and two-symbol census (#226789 and #221507), which builds on
@qma951654-ctrl's length-17 machinery in #180803.
-/

namespace CryptPrime

/-- Radix-16 modular powering. The kernel computes each bounded power on literals. -/
def windowMod (n a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % n
  | t+1, e => if e = 0 then 1 % n else
    let r := windowMod n a t (e / 16)
    (r^16 * a^(e%16)) % n

theorem windowMod_cast (n a t e : Nat) (he : e < 16^t) :
    ((windowMod n a t e : Nat) : ZMod n) = (a : ZMod n)^e := by
  induction t generalizing e with
  | zero =>
    have hz : e = 0 := by simpa using he
    simp [windowMod, hz, ZMod.natCast_mod]
  | succ t ih =>
    by_cases hz : e = 0
    · simp [windowMod, hz, ZMod.natCast_mod]
    rw [windowMod, if_neg hz, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    have ht : e / 16 < 16^t := (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).2 (by simpa [pow_succ] using he)
    rw [ih _ ht, ← pow_mul, ← pow_add]
    congr 1
    omega

def residue (n a e : Nat) := windowMod n a 20 e

theorem residue_spec {n a e : Nat} (he : e < 2^80) :
    residue n a e = ((a : ZMod n)^e).val := by
  have hw : e < 16^20 := he
  rw [← windowMod_cast n a 20 e hw, ZMod.val_natCast]
  unfold residue
  cases e with
  | zero => simp [windowMod]
  | succ e => simp [windowMod, Nat.mod_mod]

end CryptPrime

namespace CryptPrime
open OMA.S_oeis_a376118

def value (key ds : List Nat) := Nat.ofDigits 10 (key.map (fun j => ds.getD j 0))

def digit (p i : Nat) := (Nat.digits 10 p).getD i 0

theorem getD_is_get (xs : List Nat) (i : Nat) (h : i < xs.length) :
    xs.getD i 0 = xs[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]


end CryptPrime

namespace CryptPrime
open OMA.S_oeis_a376118

def signature (w : List Nat) := w.map w.idxOf

def mirror (w : List Nat) := w ++ w.dropLast.reverse

theorem signature_append (w v : List Nat) (h : ∀ d ∈ v, d ∈ w) :
    signature (w++v) = signature w ++ v.map w.idxOf := by
  simp only [signature, List.map_append]
  congr 1
  · apply List.map_congr_left
    exact fun x hx => List.idxOf_append_of_mem hx
  · apply List.map_congr_left
    exact fun x hx => List.idxOf_append_of_mem (h x hx)

theorem sig_snoc (w : List Nat) (d : Nat) :
    signature (w++[d]) = signature w ++ [w.idxOf d] := by
  simp only [signature, List.map_append, List.map_singleton]
  congr 1
  · apply List.map_congr_left
    exact fun x hx => List.idxOf_append_of_mem hx
  · by_cases h : d ∈ w
    · simp [List.idxOf_append,h]
    · simp [List.idxOf_append,h]

theorem sig_mirror (w : List Nat) : signature (mirror w) = mirror (signature w) := by
  unfold mirror
  rw [signature_append _ _ (fun _ h => List.dropLast_subset _ (List.mem_reverse.mp h))]
  simp [signature, List.map_reverse, List.dropLast_eq_take, List.map_take]

/-- The first position of a new symbol is the current length. A reused symbol
has the same first position as one of the preceding symbols. -/
def keysOf : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (keysOf k).flatMap fun t => (t.eraseDups ++ [k]).map fun j => t ++ [j]

theorem sig_covered (w : List Nat) : signature w ∈ keysOf w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [keysOf,signature]
  | append_singleton w d ih =>
    simp only [List.length_append, List.length_singleton, sig_snoc]
    apply List.mem_flatMap.mpr
    refine ⟨signature w,ih,List.mem_map.mpr ⟨w.idxOf d,?_,rfl⟩⟩
    by_cases h : d ∈ w
    · have m : w.idxOf d ∈ signature w := List.mem_map.mpr ⟨d,h,rfl⟩
      simp [m]
    · simp [List.idxOf_eq_length h]

/-- Palindromes are determined by the half-word through the middle digit.
The take/drop argument also appears in @mariebks's PR 172373. -/
theorem rebuild {w : List Nat} {h : Nat} (pal : w.reverse = w) (len : w.length = 2*h+1) :
    mirror (w.take (h+1)) = w := by
  have cut : (w.take (h+1)).dropLast = w.take h := by
    rw [List.dropLast_eq_take, List.length_take, Nat.min_eq_left (by omega), List.take_take]
    simp
  have rev : (w.take h).reverse = w.drop (h+1) := by
    rw [List.reverse_take,pal,len,show 2*h+1-h=h+1 by omega]
  rw [mirror,cut,rev,List.take_append_drop]

theorem odd_key {p h : Nat} (term : IsTerm p) (len : (Nat.digits 10 p).length = 2*h+1) :
    ∃ t ∈ keysOf (h+1), signature (Nat.digits 10 p) = mirror t := by
  let half := (Nat.digits 10 p).take (h+1)
  have size : half.length=h+1 := by simp [half,List.length_take,len]; omega
  refine ⟨signature half,size ▸ sig_covered half,?_⟩
  rw [← sig_mirror,rebuild term.2.1 len]

theorem same_of_sig {p q : Nat} (eq : signature (Nat.digits 10 p) = signature (Nat.digits 10 q)) :
    SamePattern p q := by
  let u := Nat.digits 10 p
  let v := Nat.digits 10 q
  have e : signature u = signature v := eq
  have l : u.length=v.length := by simpa [signature] using congrArg List.length e
  refine ⟨l,?_⟩
  intro i j hi hj
  have labels (k : Nat) (h : k < u.length) :
      u.idxOf (u.getD k 0) = v.idxOf (v.getD k 0) := by
    have vlt : k<v.length := l ▸ h
    have x := congrArg (fun xs : List Nat => xs.getD k 0) e
    change (signature u).getD k 0 = (signature v).getD k 0 at x
    rw [getD_is_get _ _ (show k < (signature u).length by simpa [signature] using h),
        getD_is_get _ _ (show k < (signature v).length by simpa [signature] using vlt)] at x
    simpa only [signature, List.getElem_map, getD_is_get _ _ h, getD_is_get _ _ vlt] using x
  have hu : u.getD i 0 ∈ u := by rw [getD_is_get _ _ hi]; exact List.getElem_mem hi
  have hv : v.getD i 0 ∈ v := by rw [getD_is_get _ _ (l ▸ hi)]; exact List.getElem_mem _
  change u.getD i 0 = u.getD j 0 ↔ v.getD i 0 = v.getD j 0
  rw [← List.idxOf_inj hu,← List.idxOf_inj hv,labels i hi,labels j hj]

end CryptPrime

namespace CryptPrime
open OMA.S_oeis_a376118

def children (k : Nat) (t : List Nat) := (t.eraseDups ++ [k]).map fun j => t++[j]

def Captures (keys : List (List Nat)) (hits : List Nat) :=
  ∀ t ∈ keys, ∀ p : Nat, IsTerm p → signature (Nat.digits 10 p) = mirror t → p ∈ hits

end CryptPrime

namespace CryptPrime

/-- Check the orders for all omitted prime factors, reusing the powers shared by successive checks. -/
def orderChain (n : Nat) : List Nat → Nat → Bool
  | [],b => b%n == 1
  | q::qs,b => residue n b qs.prod != 1 && orderChain n qs (residue n b q)

theorem residue_cast {n a e : Nat} (h : e<2^80) :
    ((residue n a e : Nat) : ZMod n) = (a : ZMod n)^e := by
  exact windowMod_cast n a 20 e h

theorem orderChain_sound {n : Nat} (pos : 1<n) (qs : List Nat) (b : Nat)
    (factors : ∀ q ∈ qs, 0<q ∧ q<2^80) (size : qs.prod < 2^80) (ok : orderChain n qs b = true) :
    (b : ZMod n)^qs.prod = 1 ∧ ∀ q ∈ qs, (b : ZMod n)^(qs.prod / q) ≠ 1 := by
  let : NeZero n := ⟨by omega⟩
  induction qs generalizing b with
  | nil =>
    have h : b%n=1 := by simpa [orderChain] using ok
    constructor
    · simp only [List.prod_nil,pow_one]
      apply ZMod.val_injective
      rw [ZMod.val_natCast,h,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt pos]
    · simp
  | cons q qs ih =>
    have qok := factors q (by simp)
    have small : qs.prod<2^80 := by
      rw [List.prod_cons] at size
      exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ qok.1) size
    simp only [orderChain,Bool.and_eq_true,bne_iff_ne] at ok
    obtain ⟨full,except⟩ := ih (residue n b q) (fun r hr => factors r (by simp [hr])) small ok.2
    rw [residue_cast qok.2,← pow_mul] at full
    constructor
    · simpa [List.prod_cons] using full
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | htail
      · simp only [List.prod_cons,Nat.mul_div_cancel_left _ qok.1]
        intro bad
        have ev := congrArg ZMod.val bad
        rw [← residue_spec small,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt pos] at ev
        exact ok.1 ev
      · have no := except k htail
        rw [residue_cast qok.2,← pow_mul] at no
        simpa only [List.prod_cons,Nat.mul_div_assoc q (List.dvd_prod htail)] using no

def fusedTest (n a : Nat) (fs : List Nat) :=
  let ds := fs.eraseDups.reverse
  let exp := (n-1)/ds.prod
  decide (1<n ∧ n<2^80) && fs.prod == n-1 &&
  decide (0<ds.prod ∧ ds.prod<2^80 ∧ exp<2^80) && exp*ds.prod == n-1 &&
  ds.all (fun q => decide (0<q ∧ q<2^80)) && orderChain n ds (residue n a exp)

theorem fusedPrime (n a : Nat) (fs : List Nat) (pr : ∀ q ∈ fs, Nat.Prime q)
    (ok : fusedTest n a fs = true) : n.Prime := by
  let ds := fs.eraseDups.reverse
  let e := (n-1)/ds.prod
  change (decide (1<n ∧ n<2^80) && fs.prod == n-1 &&
    decide (0<ds.prod ∧ ds.prod<2^80 ∧ e<2^80) && e*ds.prod == n-1 &&
    ds.all (fun q => decide (0<q ∧ q<2^80)) && orderChain n ds (residue n a e)) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨pos,_⟩,prod⟩,⟨_,sb,eb⟩⟩,product⟩,dsb⟩,chain⟩ := ok
  obtain ⟨all,proper⟩ := orderChain_sound pos ds (residue n a e)
    (fun q h => of_decide_eq_true (List.all_eq_true.mp dsb q h)) sb chain
  rw [residue_cast eb,← pow_mul,product] at all
  apply lucas_primality n (a : ZMod n) all
  intro q hq dv
  have mem := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
    (fun v hv => Nat.prime_iff.mp (pr v hv)) (prod.symm ▸ dv)
  have md : q ∈ ds := by simpa [ds] using mem
  have bad := proper q md
  rw [residue_cast eb,← pow_mul] at bad
  rw [← product,Nat.mul_div_assoc e (List.dvd_prod md)]
  exact bad

end CryptPrime

namespace CryptPrime.Stream

/-- A generator is encoded as its predecessor with an Elias gamma code. -/
def gamma (bits : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (1,bits)
  | fuel+1, z => if (bits / 2^z) % 2 = 1 then
      (2^z + (bits / 2^(z+1)) % 2^z, bits / 2^(2*z+1))
    else gamma bits fuel (z+1)

/-- Return multiplicity and remaining cofactor. A fixed fuel also handles malformed input. -/
def strip (p : Nat) : Nat → Nat → Nat × Nat
  | 0,n => (0,n)
  | fuel+1,n => if n > 0 && p > 1 && n%p == 0 then
      let (e,r) := strip p fuel (n/p)
      (e+1,r)
    else (0,n)

def peelSmallAux : List Nat → Nat → List Nat → List Nat × Nat
  | [],n,acc => (acc.reverse,n)
  | p::ps,n,acc => if n=1 then (acc.reverse,1) else
    let (e,q) := strip p 80 n
    peelSmallAux ps q (List.replicate e p ++ acc)



def peelBig : Nat → Nat → Nat → List Nat × Nat
  | 0,n,b => (if n=1 then [] else [n],b)
  | fuel+1,n,b =>
    if n ≤ 1 then ([],b) else
    if b%2=0 then ([n],b/2) else
      let radix := 2^((n.log2+2)/2)
      let p := (b/2) % radix
      let (e,r) := strip p 80 n
      let (fs,bits) := peelBig fuel r (b/(2*radix))
      (List.replicate e p ++ fs,bits)

def noDivisors (n : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | count+1,d => n%d != 0 && noDivisors n count (d+1)

theorem noDivisors_sound {n d k count : Nat} (ok : noDivisors n count d = true)
    (lo : d ≤ k) (hi : k < d+count) : ¬ k ∣ n := by
  induction count generalizing d with
  | zero => omega
  | succ count ih =>
    simp only [noDivisors,Bool.and_eq_true,bne_iff_ne] at ok
    by_cases eq : k=d
    · subst k
      exact fun h => ok.1 (Nat.mod_eq_zero_of_dvd h)
    · exact ih ok.2 (by omega) (by omega)

def smallPrime (n : Nat) := decide (2 ≤ n) && noDivisors n (n.sqrt-1) 2

theorem smallPrime_sound {n : Nat} (ok : smallPrime n = true) : n.Prime := by
  simp only [smallPrime,Bool.and_eq_true,decide_eq_true_eq] at ok
  apply Nat.prime_def_le_sqrt.mpr
  exact ⟨ok.1,fun k lower upper => noDivisors_sound ok.2 lower (by omega)⟩


abbrev Trial := List (Nat × List Nat)

def groupedPeel : Trial → Nat → List Nat → List Nat × Nat
  | [],n,acc => (acc.reverse,n)
  | (product,ps)::more,n,acc =>
    if n=1 then (acc.reverse,1) else
    if n.gcd product = 1 then groupedPeel more n acc else
    let pair := peelSmallAux ps n []
    groupedPeel more pair.2 (pair.1.reverse ++ acc)

def firstPrimesProduct : Nat := 0x168e8fa52c7b0274ddc9a7b6bb14fb2437b91638cb25161bd004ef43565b5231faf88e13ab885ae0e7c20fc96ba3be15436f03d1602

set_option maxRecDepth 10000 in
private theorem firstDivisors : ∀ i : Fin 317, Nat.Prime i.val → i.val ∣ firstPrimesProduct := by
  decide +kernel

def quickSmall (n : Nat) := if n≤316 then smallPrime n else decide (2≤n ∧ n≤100000 ∧ n.gcd firstPrimesProduct=1)

theorem quickSmall_sound {n : Nat} (ok : quickSmall n = true) : n.Prime := by
  unfold quickSmall at ok
  split at ok
  next => exact smallPrime_sound ok
  next =>
    obtain ⟨low,high,unit⟩ := of_decide_eq_true ok
    by_contra bad
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have sqbound := Nat.minFac_sq_le_self (by omega : 0<n) bad
    have small : n.minFac < 317 := by
      by_contra! big
      have both := Nat.mul_le_mul big big
      rw [sq] at sqbound
      omega
    have divides := firstDivisors ⟨n.minFac,small⟩ hp
    have d := Nat.dvd_gcd (Nat.minFac_dvd n) divides
    rw [unit] at d
    have e := Nat.dvd_one.mp d
    have h := hp.one_lt
    omega
/-! Fast Pocklington certificates when a single prime factor suffices. -/
theorem residue_nat (n a e : Nat) (he : e < 2^80) : residue n a e = a^e % n := by
  rw [residue_spec he, ← Nat.cast_pow, ZMod.val_natCast]

def pockTest (n q b : Nat) := decide (1 < n ∧ n < q*q ∧ q < 2^80 ∧ 1 ≤ b) &&
  residue n b q == 1 && (b-1).gcd n == 1

theorem pock_sound {n q b : Nat} (hq : q.Prime) (ok : pockTest n q b = true) : n.Prime := by
  simp only [pockTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hn,big,qlim,hb⟩,one⟩,cop⟩ := ok
  have hn0 : 0 < n := by omega
  by_contra bad
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := Nat.minFac_dvd n
  let : Fact p.Prime := ⟨hp⟩
  have hm : b^q ≡ 1 [MOD n] := by
    change b^q % n = 1 % n
    rw [← residue_nat n b q qlim, one, Nat.mod_eq_of_lt hn]
  have hz : (b : ZMod p)^q = 1 := by
    simpa only [Nat.cast_pow,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hm.of_dvd hpn)
  have hnz : (b : ZMod p) ≠ 0 := by
    intro e
    rw [e, zero_pow hq.ne_zero] at hz
    exact zero_ne_one hz
  have hn1 : (b : ZMod p) ≠ 1 := by
    intro e
    have hmod : b ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
      (by simpa only [Nat.cast_one] using e)
    have hd : p ∣ b-1 := (Nat.modEq_iff_dvd' hb).mp hmod.symm
    have both := Nat.dvd_gcd hd hpn
    rw [cop] at both
    exact hp.not_dvd_one both
  have horder : orderOf (b : ZMod p) = q := by
    obtain h | h := (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hz)
    · exact (hn1 (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have qdvd : q ∣ p-1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hnz
  have qle := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p-1) qdvd
  have pq : q ≤ p := by omega
  have sq : p*p ≤ n := by simpa [p,pow_two] using (Nat.minFac_sq_le_self hn0 bad)
  exact (not_le_of_gt big) ((Nat.mul_le_mul pq pq).trans sq)


end CryptPrime.Stream


namespace CompactPainting

def profile (w : List Nat) := w.map w.idxOf

theorem index_map (x : Nat) (w : List Nat) (f : Nat → Nat)
    (inject : ∀ y ∈ w, f y = f x → y = x) : (w.map f).idxOf (f x) = w.idxOf x := by
  induction w with
  | nil => simp
  | cons a w ih =>
    by_cases h : a=x
    · subst a; simp
    · have ne : f a ≠ f x := fun e => h (inject a (by simp) e)
      have rest := ih (fun y hy => inject y (by simp [hy]))
      simp [List.idxOf_cons,ne,h,rest]

theorem profile_map (w : List Nat) (f : Nat → Nat)
    (inj : ∀ x ∈ w, ∀ y ∈ w, f x=f y → x=y) : profile (w.map f) = profile w := by
  simp only [profile,List.map_map]
  apply List.map_congr_left
  intro x hx
  exact index_map x w f (fun y hy => inj y hy x hx)

theorem renumber (w : List Nat) : profile (w.map w.eraseDups.idxOf) = profile w :=
  profile_map w _ fun x hx y _ h => (List.idxOf_inj (by simpa using hx : x ∈ w.eraseDups)).mp h

def painted (key ds : List Nat) := key.map (fun j => ds.getD j 0)

def check (key ds : List Nat) :=
  let w := painted key ds
  decide ds.Nodup && key.all (fun i => i < ds.length) && w.all (fun d => d < 10) && w.getLastD 0 != 0

theorem correct (key ds : List Nat) (ok : check key ds = true) :
    profile (Nat.digits 10 (Nat.ofDigits 10 (painted key ds))) = profile key := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
  obtain ⟨⟨⟨nd,indices⟩,bounds⟩,last⟩ := ok
  have digits := Nat.digits_ofDigits 10 (by decide) (painted key ds)
    (fun v hv => of_decide_eq_true (List.all_eq_true.mp bounds v hv)) (fun hn => by
      simpa only [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hn, Option.getD_some] using last)
  rw [digits]
  apply profile_map
  intro x hx y hy e
  have ix : x < ds.length := of_decide_eq_true (List.all_eq_true.mp indices x hx)
  have iy : y < ds.length := of_decide_eq_true (List.all_eq_true.mp indices y hy)
  change ds.getD x 0 = ds.getD y 0 at e
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ix,List.getElem?_eq_getElem iy, Option.getD_some] at e
  exact nd.getElem_inj_iff.mp e

/-- A direct painting check that does not rebuild the whole digit word. -/
def checkFast (key ds : List Nat) : Bool :=
  decide (key ≠ []) && decide ds.Nodup && key.all (fun i => i < ds.length) &&
    ds.all (fun d => d < 10) && ds.getD (key.getLastD 0) 0 != 0

theorem checkFast_spec {key ds : List Nat} (ok : checkFast key ds = true) : check key ds = true := by
  simp only [checkFast,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨hk,nd⟩,ix⟩,digits⟩,tail⟩ := ok
  have bounds : (painted key ds).all (fun n => decide (n<10)) = true := by
    apply List.all_eq_true.mpr
    intro d hd
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
    have le : i<ds.length := of_decide_eq_true (List.all_eq_true.mp ix i hi)
    have dm : ds.getD i 0 ∈ ds := by
      rw [List.getD_eq_getElem _ _ le]
      exact List.getElem_mem le
    exact List.all_eq_true.mp digits _ dm
  have tip : (painted key ds).getLastD 0 = ds.getD (key.getLastD 0) 0 := by
    have e := List.getLast?_eq_some_getLast hk
    simp [painted,List.getLastD_eq_getLast?,e]
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne]
  exact ⟨⟨⟨nd,ix⟩,bounds⟩,tip.symm ▸ tail⟩

end CompactPainting

namespace CryptPrime.Stream
open OMA.S_oeis_a376118

def symbols (t : List Nat) := t.map t.eraseDups.idxOf
def scanKey (t : List Nat) := mirror (symbols t)
def positions (t : List Nat) := t.eraseDups.map t.idxOf

structure RowProof (t : List Nat) where
  rest : Nat
  hits : List Nat
  upper : ∀ p, IsTerm p → signature (Nat.digits 10 p) = mirror t → p ∈ hits
  lower : ∀ p ∈ hits, IsTerm p

def absent {t : List Nat} (rest : Nat)
    (no : ∀ p, IsTerm p → signature (Nat.digits 10 p) = mirror t → False) : RowProof t :=
  ⟨rest,[],fun p h s => (no p h s).elim,by simp⟩

def twice {t : List Nat} (a b rest : Nat) (ha : a.Prime) (hb : b.Prime)
    (sa : signature (Nat.digits 10 a)=mirror t) (sb : signature (Nat.digits 10 b)=mirror t)
    (ne : a ≠ b) : RowProof t :=
  absent rest (fun p hp h => ne ((hp.2.2 a ha (same_of_sig (h.trans sa.symm))).trans
    (hp.2.2 b hb (same_of_sig (h.trans sb.symm))).symm))

end CryptPrime.Stream

namespace CryptPrime.Stream
open OMA.S_oeis_a376118

def compactTrial : Trial := [(32589158477190044730, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]), (16137160443118396219519316344231, [59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]), (697874479951793629033168838113351811, [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223]), (531686064517938582361758945535187680969, [227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311]), (313, [313])]

def smoothProduct : Nat := 0x484fb71e1b2f11cd9888b5b7b80fcc447cd20a80eba678d193852bb4bfd8256815c3c794ab8a374595d65d48e4eef00931d26a0af18121b82a1252ef01d367bf012535fa7df2fd35051aa77ac80ce9e957c9e3f88a08eca526f5c070701df89099da3c6cb9ba9105e70b131f9f38fe84a183398246913c02e8a53c03cca3b9bedea63c740035b5e9c32d1df4e098a0e0f220c2b4e01d89432ec82889f8956766db88a9a8640b9332c09429747d153e8eb376287db2dce857b73090a359f656f4df6d19f9ec4862d5386ddb165703cf8f627b4ea77ef45fb47e38c3dad1b90e05fcf8ec98b238c6b7dc9e11be021ef32aed416fd253462544592f17840fbb2612fa1fae592d39ec53702407c72afa08636f453563904e407b7e11c094bc73deeffcbd0cc3026c7e4c99b902435fa1467b50da84217c604c80603a681752425b92ab02790e0dd31b15bd28e4e12b7807b96c4b6a5fc3a0c494c8cd8976c16d21ef519d6cbcf92fb78a890524c0a6f565ad2acf8de0ba5492f02ab7623f9a1b5af0a3341534c0d13b02394e31fe7c1ba2c77948157117b51fb1d2a8e7e654999817c62fd9ba7a6f9aa016fc41cf1bc560b389999a73285a002db83df3239d4c7dafa4a6403ce0885f244a737d6ba43afd7444063df07ff7a7b37658591dc08ee5432691fe625991143455759c87e0bdbb1a7038fea6b67a8b20cb6af2ca8446dcce703d9b9adc815a0438da4fb3389648644fedd452e4da565b550000000000000000

/-- Decode a positive Elias gamma code by locating the trailing zero run. -/
def gammaFast (b : Nat) : Nat × Nat :=
  if b = 0 then (1,0) else
    let z := (b ^^^ (b-1)).log2
    let low := (b >>> (z+1)) &&& ((1 <<< z)-1)
    ((1 <<< z)+low, b >>> (2*z+1))

def factorsFast : Nat → Nat → Nat → List Nat × Nat
  | 0,n,b => (if n=1 then [] else [n], b)
  | fuel+1,n,b =>
    if n ≤ 1 then ([],b) else
    if b % 2 = 0 then ([n],b >>> 1) else
      let (q,s) := gammaFast (b >>> 1)
      let (e,r) := strip q 80 n
      let (xs,t) := factorsFast fuel r s
      (List.replicate e q ++ xs,t)

def fastCollect (check : Nat → Nat → Option Nat) : List Nat → Nat → Option Nat
  | [],b => some b
  | q::qs,b => do
    let r ← check q b
    fastCollect check qs r

def verifyFast : Nat → Nat → Nat → Option Nat
  | 0,_,_ => none
  | fuel+1,n,bits =>
    if n ≤ 100000 then if quickSmall n then some bits else none
    else
      let dec := gammaFast (bits >>> 1)
      if bits % 2 = 1 then do
        let resize := gammaFast dec.2
        let m := resize.1 * (n-1).gcd smoothProduct
        let q := (n-1)/m
        let t ← verifyFast fuel q resize.2
        if pockTest n q (residue n (dec.1+1) m) then some t else none
      else do
        let small := groupedPeel compactTrial (n-1) []
        let large := peelBig 32 small.2 dec.2
        let fs := small.1++large.1
        let t ← fastCollect (verifyFast fuel) fs.eraseDups large.2
        if fusedTest n (dec.1+1) fs then some t else none

def paintingDigits (word k : Nat) : List Nat :=
  (List.range k).map fun i => (word >>> (4*i)) &&& 15

def fastRow (t : List Nat) (bits : Nat) : Option Nat :=
  let tail := bits >>> 1
  if bits % 2 = 0 then none else do
    let k := t.eraseDups.length
    let width := 4*k
    let key := scanKey t
    let ds := paintingDigits tail k
    let es := paintingDigits (tail >>> width) k
    let a := value key ds
    let b := value key es
    let u ← verifyFast 64 a (tail >>> (2*width))
    let r ← verifyFast 64 b u
    if a != b && CompactPainting.checkFast key ds && CompactPainting.checkFast key es then some r else none

def fastRows : List (List Nat) → Nat → Option Nat
  | [],b => some b
  | t::ts,b => do
    let s ← fastRow t b
    fastRows ts s

theorem fastCollect_sound {check : Nat → Nat → Option Nat}
    (sound : ∀ q b r, check q b = some r → q.Prime)
    {fs : List Nat} {b r : Nat} (ok : fastCollect check fs b = some r) :
    ∀ q ∈ fs, q.Prime := by
  induction fs generalizing b with
  | nil => simp
  | cons p ps ih =>
    intro q hq
    cases hx : check p b with
    | none => simp [fastCollect,hx] at ok
    | some next =>
      have later : fastCollect check ps next = some r := by simpa [fastCollect,hx] using ok
      rcases List.mem_cons.mp hq with eq | tl
      · subst q
        exact sound _ _ _ hx
      · exact ih later q tl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem verifyFast_sound {fuel n b r : Nat} (ok : verifyFast fuel n b = some r) : n.Prime := by
  induction fuel generalizing n b r with
  | zero => simp [verifyFast] at ok
  | succ fuel ih =>
    by_cases small : n ≤ 100000
    · by_cases s : quickSmall n = true
      · exact quickSmall_sound s
      · simp [verifyFast,small,s] at ok
    · let a := (gammaFast (b >>> 1)).1
      let args := (gammaFast (b >>> 1)).2
      by_cases mode : b%2=1
      · let m := (gammaFast args).1 * (n-1).gcd smoothProduct
        let q := (n-1)/m
        let t := (gammaFast args).2
        change (if n ≤ 100000 then _ else if b%2=1 then _ else _) = _ at ok
        rw [if_neg small, if_pos mode] at ok
        change (do
          let rest ← verifyFast fuel q t
          if pockTest n q (residue n (a+1) m) then some rest else none) = some r at ok
        cases hq : verifyFast fuel q t with
        | none => simp [hq] at ok
        | some rest =>
          by_cases valid : pockTest n q (residue n (a+1) m) = true
          · exact pock_sound (ih hq) valid
          · simp [hq,valid] at ok
      · let sm := groupedPeel compactTrial (n-1) []
        let lg := peelBig 32 sm.2 args
        let fs := sm.1++lg.1
        change (if n ≤ 100000 then _ else if b%2=1 then _ else _) = _ at ok
        rw [if_neg small, if_neg mode] at ok
        change (do
          let rest ← fastCollect (verifyFast fuel) fs.eraseDups lg.2
          if fusedTest n (a+1) fs then some rest else none) = some r at ok
        cases hf : fastCollect (verifyFast fuel) fs.eraseDups lg.2 with
        | none => simp [hf] at ok
        | some rest =>
          by_cases valid : fusedTest n (a+1) fs = true
          · have pr := fastCollect_sound (fun _ _ _ h => ih h) hf
            exact fusedPrime n (a+1) fs (fun q hq => pr q (by simpa using hq)) valid
          · simp [hf,valid] at ok

theorem paintShape {t ds : List Nat} (canonical : signature t=t)
    (valid : CompactPainting.check (scanKey t) ds = true) :
    signature (Nat.digits 10 (value (scanKey t) ds)) = mirror t := by
  have z := CompactPainting.correct _ _ valid
  change signature (Nat.digits 10 (value (scanKey t) ds)) = signature (scanKey t) at z
  have rn := CompactPainting.renumber t
  change signature (symbols t) = signature t at rn
  rw [z,scanKey,sig_mirror,rn,canonical]


theorem sigIdem (d : List Nat) : signature (signature d) = signature d := by
  change CompactPainting.profile (d.map d.idxOf) = CompactPainting.profile d
  exact CompactPainting.profile_map d _ (fun x hx y _ e => (List.idxOf_inj hx).mp e)

theorem sigTake (d : List Nat) (n : Nat) : signature (d.take n) = (signature d).take n := by
  unfold signature
  rw [← List.map_take]
  apply List.map_congr_left
  intro a ha
  have eq : ((d.take n)++d.drop n).idxOf a = (d.take n).idxOf a := List.idxOf_append_of_mem ha
  simpa only [List.take_append_drop] using eq.symm

theorem fixOfMirror {d t : List Nat} (h : signature d=mirror t) : signature t=t := by
  have cut : (signature d).take t.length=t := by rw [h]; simp [mirror]
  have fix := sigTake (signature d) t.length
  rw [cut,sigIdem,cut] at fix
  exact fix
theorem fastRow_sound {t : List Nat} {b r : Nat} (ok : fastRow t b = some r)
    {p : Nat} (hp : IsTerm p) (hs : signature (Nat.digits 10 p) = mirror t) : False := by
  let tail := b >>> 1
  by_cases zero : b%2=0
  · simp [fastRow,zero] at ok
  · let k := t.eraseDups.length
    let width := 4*k
    let key := scanKey t
    let ds := paintingDigits tail k
    let es := paintingDigits (tail >>> width) k
    let a := value key ds
    let c := value key es
    change (if b%2=0 then _ else _) = _ at ok
    rw [if_neg zero] at ok
    change (do
      let u ← verifyFast 64 a (tail >>> (2*width))
      let v ← verifyFast 64 c u
      if a != c && CompactPainting.checkFast key ds && CompactPainting.checkFast key es
        then some v else none) = some r at ok
    cases ha : verifyFast 64 a (tail >>> (2*width)) with
    | none => simp [ha] at ok
    | some u =>
      cases hc : verifyFast 64 c u with
      | none => simp [ha,hc] at ok
      | some v =>
        simp only [ha,hc, Option.bind_some] at ok
        split at ok
        next cond =>
          simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at cond
          obtain ⟨⟨ne, ck1⟩, ck2⟩ := cond
          have can := fixOfMirror hs
          exact List.not_mem_nil ((twice a c v (verifyFast_sound ha) (verifyFast_sound hc)
            (paintShape can (CompactPainting.checkFast_spec ck1))
            (paintShape can (CompactPainting.checkFast_spec ck2)) ne).upper p hp hs)
        · simp at ok

theorem fastRows_sound {ts : List (List Nat)} {b r : Nat}
    (ok : fastRows ts b = some r) : Captures ts [] := by
  induction ts generalizing b with
  | nil => simp [Captures]
  | cons t ts ih =>
    intro v hv p hp hs
    cases hx : fastRow t b with
    | none => simp [fastRows,hx] at ok
    | some next =>
      have rest : fastRows ts next = some r := by simpa [fastRows,hx] using ok
      rcases List.mem_cons.mp hv with eq | htail
      · subst v
        exact (fastRow_sound hx hp hs).elim
      · exact ih rest v htail p hp hs

end CryptPrime.Stream

namespace CryptPrime.Stream
open OMA.S_oeis_a376118

theorem signature_card (w : List Nat) : (signature w).toFinset.card = w.toFinset.card := by
  classical
  have setEq : (signature w).toFinset = w.toFinset.image w.idxOf := by
    ext v
    simp [signature]
  rw [setEq]
  apply Finset.card_image_of_injOn
  intro x hx y _ eq
  exact (List.idxOf_inj (by simpa using hx : x ∈ w)).mp eq

theorem mirror_set (w : List Nat) : (mirror w).toFinset = w.toFinset := by
  ext x
  simp only [mirror,List.mem_toFinset,List.mem_append,List.mem_reverse]
  exact ⟨fun h => h.elim id (fun m => List.dropLast_subset w m),Or.inl⟩

theorem symbolsCount {p : Nat} {t : List Nat} (h : signature (Nat.digits 10 p) = mirror t) :
    (Nat.digits 10 p).toFinset.card = t.toFinset.card := by
  rw [← signature_card,h,mirror_set]



end CryptPrime.Stream

namespace CryptPrime.Census
open OMA.S_oeis_a376118
open CryptPrime.Stream

/-- The only even-length palindromic prime is 11. -/
theorem even_term {p : Nat} (hp : IsTerm p) (h : Even (Nat.digits 10 p).length) : p = 11 := by
  have hd := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq hp.2.1) h
  rcases hp.1.eq_one_or_self_of_dvd _ hd with h1 | h2
  · omega
  · exact h2.symm
end CryptPrime.Census

namespace CryptPrime.Exclusion

open OMA.S_oeis_a376118
open CryptPrime CryptPrime.Stream CryptPrime.Census

/-- Extend a half-word using first-occurrence labels, stopping at four symbols. -/
def extend (t : List Nat) : List (List Nat) :=
  (children t.length t).filter (fun u => decide (u.toFinset.card ≤ 10))

def grow : Nat → List Nat → List (List Nat)
  | 0, t => [t]
  | n+1, t => (extend t).flatMap (grow n)

theorem grow_add (n m : Nat) (t : List Nat) :
    grow (n+m) t = (grow n t).flatMap (grow m) := by
  induction n generalizing t with
  | zero => simp [grow]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [grow, List.flatMap_assoc]
    congr 1
    funext u
    exact ih u

theorem len_keys {n : Nat} {t : List Nat} (h : t ∈ keysOf n) : t.length = n := by
  induction n generalizing t with
  | zero => simpa [keysOf] using h
  | succ n ih =>
    obtain ⟨u, hu, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm
    simp [ih hu]

theorem in_grow {n : Nat} {t : List Nat} (h : t ∈ keysOf n) (h4 : t.toFinset.card ≤ 10) :
    t ∈ grow n [] := by
  induction n generalizing t with
  | zero => simpa [keysOf, grow] using h
  | succ n ih =>
    obtain ⟨u, hu, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp hm
    have sub : u.toFinset ⊆ t.toFinset := by
      intro x hx
      rw [← eq]
      simpa only [List.mem_toFinset] using List.mem_append_left [j] (List.mem_toFinset.mp hx)
    have he : t ∈ extend u := by
      refine List.mem_filter.mpr ⟨?_, by simpa using h4⟩
      unfold children
      rw [len_keys hu]
      exact List.mem_map.mpr ⟨j, hj, eq⟩
    rw [show n+1=n+(1:Nat) by rfl, grow_add]
    exact List.mem_flatMap.mpr ⟨u, ih hu ((Finset.card_le_card sub).trans h4), by simpa [grow] using he⟩

/-- Length and prefix identify a packet of complete half-words. -/
abbrev Packet := Nat × List Nat

def starters : List Packet := (List.range 10).flatMap fun j =>
  let pre := min 6 (j+1)
  (grow pre []).map fun t => (j+1-pre, t)
def group (t : List Nat) : Nat :=
  if t.toFinset.card = 6 then
    if t.getLastD 0 ∉ t.dropLast ∨ t.getLastD 0 = t.headD 0 then 0 else 1
  else 2

def couldGroup (g : Nat) (q : Packet) : Bool := true


def cardAfter (p : List Nat) (d : Nat) : Nat :=
  if d ∈ p then p.toFinset.card else p.toFinset.card+1

theorem cardAfter_spec (p : List Nat) (d : Nat) :
    (p++[d]).toFinset.card = cardAfter p d := by
  rw [List.toFinset_append]
  change (p.toFinset ∪ {d}).card = _
  rw [Finset.union_singleton]
  by_cases e : d ∈ p
  · rw [cardAfter,if_pos e,Finset.card_insert_of_mem (by simpa using e)]
  · rw [cardAfter,if_neg e,Finset.card_insert_of_notMem (by simpa using e)]

def centerGroup (p : List Nat) (d : Nat) : Nat :=
  if cardAfter p d=6 then
    if d∉p ∨ d=(p++[d]).headD 0 then 0 else 1
  else 2

theorem centerGroup_spec (p : List Nat) (d : Nat) : group (p++[d]) = centerGroup p d := by
  have hd : (p++[d]).dropLast=p := by simp [List.dropLast_append_cons]
  simp only [group,centerGroup,cardAfter_spec,List.getLastD_concat,hd]

/-- Choose only admissible final labels before building the full half-word. -/
def centerChoices (g : Nat) (p : List Nat) : List (List Nat) :=
  ((p.eraseDups++[p.length]).filter (fun d => decide
    (6 ≤ cardAfter p d ∧ cardAfter p d ≤ 10 ∧ centerGroup p d = g))).map (fun d => p++[d])

theorem in_centerChoices {p t : List Nat} {g : Nat}
    (ht : t∈extend p) (hc : 6 ≤ t.toFinset.card) (hg : group t=g) : t∈centerChoices g p := by
  obtain ⟨hm,hu⟩ := List.mem_filter.mp ht
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
  apply List.mem_map.mpr
  refine ⟨d,List.mem_filter.mpr ⟨hd,?_⟩,rfl⟩
  simpa only [decide_eq_true_eq,← cardAfter_spec,← centerGroup_spec] using
    (show 6 ≤ (p++[d]).toFinset.card ∧ (p++[d]).toFinset.card ≤ 10 ∧ group (p++[d])=g from
      ⟨hc,of_decide_eq_true hu,hg⟩)


def needPalette (g : Nat) : Nat := if g=2 then 7 else 6

theorem group_needsPalette {g : Nat} {t : List Nat} (hc : 6≤t.toFinset.card)
    (hg : group t=g) : needPalette g ≤ t.toFinset.card := by
  by_cases e : g=2
  · rw [needPalette,if_pos e]
    by_contra! h
    have ht : t.toFinset.card=6 := by omega
    rw [group,if_pos ht,e] at hg
    split at hg <;> omega
  · simpa [needPalette,e] using hc

theorem grow_maxPalette {n : Nat} {p t : List Nat} (h : t∈grow n p) :
    t.toFinset.card ≤ p.toFinset.card+n := by
  induction n generalizing p with
  | zero =>
    have e : t=p := by simpa [grow] using h
    simp [e]
  | succ n ih =>
    obtain ⟨v,hv,ht⟩ := List.mem_flatMap.mp h
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hv).1
    have hcard : (p++[d]).toFinset.card ≤ p.toFinset.card+1 := by
      rw [cardAfter_spec,cardAfter]
      split <;> omega
    have lim := ih ht
    omega

/-- Skip a prefix when the remaining positions cannot introduce enough symbols. -/
def reachable (g : Nat) : Nat → List Nat → List (List Nat)
  | 0,p => [p].filter (fun t => decide (6 ≤ t.toFinset.card ∧ group t=g))
  | n+1,p => if needPalette g ≤ p.toFinset.card+(n+1) then
      match n with
      | 0 => centerChoices g p
      | k+1 => (extend p).flatMap (reachable g (k+1))
    else []

theorem reachable_complete {g n : Nat} {p t : List Nat} (ht : t∈grow n p)
    (hc : 6≤t.toFinset.card) (hg : group t=g) : t∈reachable g n p := by
  induction n generalizing p with
  | zero => exact List.mem_filter.mpr ⟨ht,by simp [hc,hg]⟩
  | succ n ih =>
    have possible := (group_needsPalette hc hg).trans (grow_maxPalette ht)
    obtain ⟨q,hq,hfrom⟩ := List.mem_flatMap.mp ht
    cases n with
    | zero =>
      rw [reachable,if_pos possible]
      have eq : t=q := by simpa [grow] using hfrom
      subst q
      exact in_centerChoices hq hc hg
    | succ k =>
      rw [reachable,if_pos possible]
      exact List.mem_flatMap.mpr ⟨q,hq,ih hfrom⟩

def segment (g : Nat) (q : Packet) : List (List Nat) :=
  if couldGroup g q then reachable g q.1 q.2 else []

theorem segment_contains {g r : Nat} {p t : List Nat}
    (elig : couldGroup g (r,p) = true) (ht : t∈grow r p)
    (hc : 6 ≤ t.toFinset.card) (hg : group t=g) : t∈segment g (r,p) := by
  rw [segment,if_pos elig]
  exact reachable_complete ht hc hg

theorem grow_length {n : ℕ} {t u : List Nat} (h : u ∈ grow n t) : u.length = t.length+n := by
  induction n generalizing t with
  | zero =>
    have ht : u=t := by simpa [grow] using h
    subst u
    simp
  | succ n ih =>
    obtain ⟨v,hv,hu⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hv).1
    have e := ih hu
    simp only [List.length_append,List.length_singleton] at e
    omega

theorem in_segment {j : Nat} {t : List Nat} (hj : j < 10)
    (ht : t ∈ grow (j+1) []) (hc : 6 ≤ t.toFinset.card) :
    ∃ q ∈ starters, t ∈ segment (group t) q := by
  let k := min 6 (j+1)
  let r := j+1-k
  have hkr : k+r=j+1 := by dsimp [k, r]; omega
  rw [← hkr, grow_add] at ht
  obtain ⟨pre, hpre, hg⟩ := List.mem_flatMap.mp ht
  refine ⟨(r,pre), ?_, ?_⟩
  · exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ⟨pre, hpre, rfl⟩⟩
  · have elig : couldGroup (group t) (r,pre) = true := by
      rfl
    exact segment_contains elig hg hc rfl

def exactFastFrame (keys : List (List Nat)) (b : Nat) : Bool :=
  match fastRows keys b with
  | none => false
  | some rest => rest == 0

theorem exactFastFrame_sound {keys : List (List Nat)} {b : Nat}
    (h : exactFastFrame keys b = true) : Captures keys [] := by
  cases ok : fastRows keys b with
  | none => simp [exactFastFrame,ok] at h
  | some z => exact fastRows_sound ok

/-- Replay untrusted bit packets in order, requiring that every row is consumed. -/
def playFrames : List (List Nat) → List Nat → Bool
  | keys, [] => keys.isEmpty
  | keys, code::rest =>
    let n := code &&& 15
    exactFastFrame (keys.take n) (code >>> 4) && playFrames (keys.drop n) rest

theorem playFrames_sound {keys : List (List Nat)} {frames : List Nat}
    (ok : playFrames keys frames = true) : Captures keys [] := by
  induction frames generalizing keys with
  | nil =>
    have emp : keys = [] := by simpa [playFrames] using ok
    simp [emp, Captures]
  | cons code frames ih =>
    let n := code &&& 15
    simp only [playFrames, Bool.and_eq_true] at ok
    obtain ⟨left,right⟩ := ok
    have hl := exactFastFrame_sound left
    have hr := ih right
    intro t ht p hp hs
    rw [← List.take_append_drop n keys, List.mem_append] at ht
    exact ht.elim (fun h => hl t h p hp hs) (fun h => hr t h p hp hs)

/-- All starters in one group replay, excluding that group of patterns. -/
def Ready (g : Nat) (qs : List Packet) : Prop :=
  ∀ q ∈ qs, Captures (segment g q) []

theorem readyNil {g : Nat} : Ready g [] := by simp [Ready]

theorem readyOne {g : Nat} {q : Packet} {frames : List Nat}
    (h : playFrames (segment g q) frames = true) : Ready g [q] := by
  intro q' hq
  rcases List.mem_singleton.mp hq with rfl
  exact playFrames_sound h

theorem readyJoin {g : Nat} {us vs : List Packet} (hu : Ready g us) (hv : Ready g vs) :
    Ready g (us ++ vs) := by
  intro q hq
  exact (List.mem_append.mp hq).elim (hu q) (hv q)

end CryptPrime.Exclusion

namespace CryptPrime.Exclusion

open OMA.S_oeis_a376118
open CryptPrime CryptPrime.Stream CryptPrime.Census

/-- The low nibbles give the prefix, its length and the remaining depth. -/
def unpack (u : Nat) : Packet :=
  ((u >>> 28) &&& 15, (List.range ((u >>> 24) &&& 15)).map fun i => (u >>> (4*i)) &&& 15)

def playPackets (g : Nat) : List Packet → List (List Nat) → Bool
  | [], [] => true
  | q::qs, b::bs => playFrames (segment g q) b && playPackets g qs bs
  | _, _ => false

theorem playPackets_sound {g : Nat} {ps : List Packet} {bs : List (List Nat)}
    (ok : playPackets g ps bs = true) : Ready g ps := by
  induction ps generalizing bs with
  | nil => exact readyNil
  | cons q qs ih =>
    cases bs with
    | nil => simp [playPackets] at ok
    | cons b bs =>
      simp only [playPackets,Bool.and_eq_true] at ok
      exact readyJoin (readyOne ok.1) (ih ok.2)

theorem excludeWide {g p : Nat} (done : Ready g starters) (hp : IsTerm p) (hb : p < 100^10)
    (hlow : 6 ≤ (Nat.digits 10 p).toFinset.card) (hhigh : (Nat.digits 10 p).toFinset.card ≤ 10)
    (pick : ∀ (t : List Nat) (j : Nat), j < 10 → (Nat.digits 10 p).length = 2*j+1 →
      t.length = j+1 → signature (Nat.digits 10 p) = mirror t →
      t = signature ((Nat.digits 10 p).take (((Nat.digits 10 p).length+1)/2)) → group t = g) : False := by
  let w := Nat.digits 10 p
  have hlen : w.length ≤ 20 := (Nat.digits_length_le_iff (by decide : 1 < 10) p).mpr hb
  by_cases he : Even w.length
  · rw [even_term hp he] at hlow
    exact (by decide : ¬ 6 ≤ (Nat.digits 10 11).toFinset.card) hlow
  · have hn : w.length % 2 = 1 := by rw [Nat.even_iff] at he; omega
    let j := w.length/2
    have hj : w.length = 2*j+1 := by dsimp [j]; omega
    have jr : j+1 = (w.length+1)/2 := by omega
    let half := w.take (j+1)
    let t := signature half
    have size : half.length = j+1 := by simp [half,List.length_take,hj]; omega
    have ts : t.length = j+1 := by simpa [t,signature] using size
    have ht : t ∈ keysOf (j+1) := size ▸ sig_covered half
    have hs : signature w = mirror t := by
      dsimp [t]
      rw [← sig_mirror,rebuild hp.2.1 hj]
    have c := symbolsCount hs
    obtain ⟨q,hq,htq⟩ := in_segment (by omega : j<10) (in_grow ht (c ▸ hhigh)) (c ▸ hlow)
    rw [pick t j (by omega) hj ts hs (by dsimp [t,half,w]; rw [jr])] at htq
    exact List.not_mem_nil (done q hq t htq p hp hs)

theorem digit_card_le_ten (p : Nat) : (Nat.digits 10 p).toFinset.card ≤ 10 := by
  have h : (Nat.digits 10 p).toFinset ⊆ Finset.range 10 := by
    intro d hd
    exact Finset.mem_range.mpr (Nat.digits_lt_base (by decide) (List.mem_toFinset.mp hd))
  exact (Finset.card_le_card h).trans (Finset.card_range 10).le

end CryptPrime.Exclusion

namespace CryptPrime.Exclusion

open CryptPrime

private theorem lastD_map_ne {α β : Type} (f : α → β) {l : List α}
    (hl : l ≠ []) (a : α) (b : β) : (l.map f).getLastD b = f (l.getLastD a) := by
  have h := List.getLast?_eq_some_getLast hl
  simp [List.getLastD_eq_getLast?, h]

private theorem headD_map_ne {α β : Type} (f : α → β) {l : List α}
    (hl : l ≠ []) (a : α) (b : β) : (l.map f).headD b = f (l.headD a) := by
  cases l with
  | nil => contradiction
  | cons x xs => rfl

private theorem lastD_mem {l : List Nat} (hl : l ≠ []) : l.getLastD 0 ∈ l := by
  rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast hl]
  exact List.getLast_mem hl

private theorem headD_mem {l : List Nat} (hl : l ≠ []) : l.headD 0 ∈ l := by
  cases l with
  | nil => contradiction
  | cons x xs => exact List.mem_cons_self

theorem sig_center_last {l : List Nat} (hl : l ≠ []) :
    (signature l).getLastD 0 = l.idxOf (l.getLastD 0) := by
  exact lastD_map_ne l.idxOf hl 0 0

theorem sig_center_repeated {l : List Nat} (hl : l ≠ []) :
    (signature l).getLastD 0 ∈ (signature l).dropLast ↔ l.getLastD 0 ∈ l.dropLast := by
  rw [sig_center_last hl]
  change l.idxOf (l.getLastD 0) ∈ (l.map l.idxOf).dropLast ↔ _
  rw [← List.map_dropLast]
  constructor
  · intro hm
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp hm
    have eu : u = l.getLastD 0 := (List.idxOf_inj (List.dropLast_subset l hu)).mp eq
    rwa [eu] at hu
  · intro hm
    exact List.mem_map.mpr ⟨l.getLastD 0,hm,rfl⟩

theorem sig_center_position {l : List Nat} (hl : l ≠ []) :
    (signature l).idxOf ((signature l).getLastD 0) = l.idxOf (l.getLastD 0) := by
  rw [sig_center_last hl]
  exact CompactPainting.index_map _ _ _ (fun x hx e => (List.idxOf_inj hx).mp e)

theorem sig_center_outermost {l : List Nat} (hl : l ≠ []) :
    (signature l).getLastD 0 = (signature l).headD 0 ↔ l.getLastD 0 = l.headD 0 := by
  rw [sig_center_last hl]
  have head : (signature l).headD 0 = l.idxOf (l.headD 0) := headD_map_ne l.idxOf hl 0 0
  rw [head,List.idxOf_inj (lastD_mem hl)]

end CryptPrime.Exclusion

namespace MiddleSymbolWide
open CryptPrime CryptPrime.Exclusion

private def q0 : List Packet := ([0x1000000,0x2000000,0x2000010,0x3000000,0x3000200,0x3000010,0x3000110,0x3000210,0x4000000,0x4003000,0x4000200,0x4002200,0x4003200,0x4000010,0x4001010,0x4003010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v0 : Ready 2 q0 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q1 : List Packet := ([0x4000110,0x4001110,0x4003110,0x4000210,0x4001210,0x4002210,0x4003210,0x5000000,0x5040000,0x5003000,0x5033000,0x5043000,0x5000200,0x5020200,0x5040200,0x5002200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v1 : Ready 2 q1 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q2 : List Packet := ([0x5022200,0x5042200,0x5003200,0x5023200,0x5033200,0x5043200,0x5000010,0x5010010,0x5040010,0x5001010,0x5011010,0x5041010,0x5003010,0x5013010,0x5033010,0x5043010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v2 : Ready 2 q2 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q3 : List Packet := ([0x5000110,0x5010110,0x5040110,0x5001110,0x5011110,0x5041110,0x5003110,0x5013110,0x5033110,0x5043110,0x5000210,0x5010210,0x5020210,0x5040210,0x5001210,0x5011210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v3 : Ready 2 q3 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q4 : List Packet := ([0x5021210,0x5041210,0x5002210,0x5012210,0x5022210,0x5042210,0x5003210,0x5013210,0x5023210,0x5033210,0x5043210,0x6000000,0x6500000,0x6040000,0x6440000,0x6540000] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v4 : Ready 2 q4 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q5 : List Packet := ([0x6003000,0x6303000,0x6503000,0x6033000,0x6333000,0x6533000,0x6043000,0x6343000,0x6443000,0x6543000,0x6000200,0x6200200,0x6500200,0x6020200,0x6220200,0x6520200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v5 : Ready 2 q5 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q6 : List Packet := ([0x6040200,0x6240200,0x6440200,0x6540200,0x6002200,0x6202200,0x6502200,0x6022200,0x6222200,0x6522200,0x6042200,0x6242200,0x6442200,0x6542200,0x6003200,0x6203200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v6 : Ready 2 q6 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q7 : List Packet := ([0x6303200,0x6503200,0x6023200,0x6223200,0x6323200,0x6523200,0x6033200,0x6233200,0x6333200,0x6533200,0x6043200,0x6243200,0x6343200,0x6443200,0x6543200,0x6000010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v7 : Ready 2 q7 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q8 : List Packet := ([0x6100010,0x6500010,0x6010010,0x6110010,0x6510010,0x6040010,0x6140010,0x6440010,0x6540010,0x6001010,0x6101010,0x6501010,0x6011010,0x6111010,0x6511010,0x6041010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v8 : Ready 2 q8 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q9 : List Packet := ([0x6141010,0x6441010,0x6541010,0x6003010,0x6103010,0x6303010,0x6503010,0x6013010,0x6113010,0x6313010,0x6513010,0x6033010,0x6133010,0x6333010,0x6533010,0x6043010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v9 : Ready 2 q9 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q10 : List Packet := ([0x6143010,0x6343010,0x6443010,0x6543010,0x6000110,0x6100110,0x6500110,0x6010110,0x6110110,0x6510110,0x6040110,0x6140110,0x6440110,0x6540110,0x6001110,0x6101110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v10 : Ready 2 q10 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q11 : List Packet := ([0x6501110,0x6011110,0x6111110,0x6511110,0x6041110,0x6141110,0x6441110,0x6541110,0x6003110,0x6103110,0x6303110,0x6503110,0x6013110,0x6113110,0x6313110,0x6513110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v11 : Ready 2 q11 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q12 : List Packet := ([0x6033110,0x6133110,0x6333110,0x6533110,0x6043110,0x6143110,0x6343110,0x6443110,0x6543110,0x6000210,0x6100210,0x6200210,0x6500210,0x6010210,0x6110210,0x6210210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v12 : Ready 2 q12 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q13 : List Packet := ([0x6510210,0x6020210,0x6120210,0x6220210,0x6520210,0x6040210,0x6140210,0x6240210,0x6440210,0x6540210,0x6001210,0x6101210,0x6201210,0x6501210,0x6011210,0x6111210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v13 : Ready 2 q13 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q14 : List Packet := ([0x6211210,0x6511210,0x6021210,0x6121210,0x6221210,0x6521210,0x6041210,0x6141210,0x6241210,0x6441210,0x6541210,0x6002210,0x6102210,0x6202210,0x6502210,0x6012210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v14 : Ready 2 q14 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q15 : List Packet := ([0x6112210,0x6212210,0x6512210,0x6022210,0x6122210,0x6222210,0x6522210,0x6042210,0x6142210,0x6242210,0x6442210,0x6542210,0x6003210,0x6103210,0x6203210,0x6303210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v15 : Ready 2 q15 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q16 : List Packet := ([0x6503210,0x6013210,0x6113210,0x6213210,0x6313210,0x6513210,0x6023210,0x6123210,0x6223210,0x6323210,0x6523210,0x6033210,0x6133210,0x6233210,0x6333210,0x6533210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v16 : Ready 2 q16 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q17 : List Packet := ([0x6043210,0x6143210,0x6243210,0x6343210,0x6443210,0x6543210,0x16000000,0x16500000,0x16040000,0x16440000,0x16540000,0x16003000,0x16303000,0x16503000,0x16033000,0x16333000] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v17 : Ready 2 q17 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q18 : List Packet := ([0x16533000,0x16043000,0x16343000,0x16443000,0x16543000,0x16000200,0x16200200,0x16500200,0x16020200,0x16220200,0x16520200,0x16040200,0x16240200,0x16440200,0x16540200,0x16002200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v18 : Ready 2 q18 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q19 : List Packet := ([0x16202200,0x16502200,0x16022200,0x16222200,0x16522200,0x16042200,0x16242200,0x16442200,0x16542200,0x16003200,0x16203200,0x16303200,0x16503200,0x16023200,0x16223200,0x16323200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v19 : Ready 2 q19 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q20 : List Packet := ([0x16523200,0x16033200,0x16233200,0x16333200,0x16533200,0x16043200,0x16243200,0x16343200,0x16443200,0x16543200,0x16000010,0x16100010,0x16500010,0x16010010,0x16110010,0x16510010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v20 : Ready 2 q20 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q21 : List Packet := ([0x16040010,0x16140010,0x16440010,0x16540010,0x16001010,0x16101010,0x16501010,0x16011010,0x16111010,0x16511010,0x16041010,0x16141010,0x16441010,0x16541010,0x16003010,0x16103010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v21 : Ready 2 q21 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q22 : List Packet := ([0x16303010,0x16503010,0x16013010,0x16113010,0x16313010,0x16513010,0x16033010,0x16133010,0x16333010,0x16533010,0x16043010,0x16143010,0x16343010,0x16443010,0x16543010,0x16000110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v22 : Ready 2 q22 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q23 : List Packet := ([0x16100110,0x16500110,0x16010110,0x16110110,0x16510110,0x16040110,0x16140110,0x16440110,0x16540110,0x16001110,0x16101110,0x16501110,0x16011110,0x16111110,0x16511110,0x16041110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v23 : Ready 2 q23 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q24 : List Packet := ([0x16141110,0x16441110,0x16541110,0x16003110,0x16103110,0x16303110,0x16503110,0x16013110,0x16113110,0x16313110,0x16513110,0x16033110,0x16133110,0x16333110,0x16533110,0x16043110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v24 : Ready 2 q24 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q25 : List Packet := ([0x16143110,0x16343110,0x16443110,0x16543110,0x16000210,0x16100210,0x16200210,0x16500210,0x16010210,0x16110210,0x16210210,0x16510210,0x16020210,0x16120210,0x16220210,0x16520210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v25 : Ready 2 q25 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q26 : List Packet := ([0x16040210,0x16140210,0x16240210,0x16440210,0x16540210,0x16001210,0x16101210,0x16201210,0x16501210,0x16011210,0x16111210,0x16211210,0x16511210,0x16021210,0x16121210,0x16221210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v26 : Ready 2 q26 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q27 : List Packet := ([0x16521210,0x16041210,0x16141210,0x16241210,0x16441210,0x16541210,0x16002210,0x16102210,0x16202210,0x16502210,0x16012210,0x16112210,0x16212210,0x16512210,0x16022210,0x16122210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v27 : Ready 2 q27 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q28 : List Packet := ([0x16222210,0x16522210,0x16042210,0x16142210,0x16242210,0x16442210,0x16542210,0x16003210,0x16103210,0x16203210,0x16303210,0x16503210,0x16013210,0x16113210,0x16213210,0x16313210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v28 : Ready 2 q28 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q29 : List Packet := ([0x16513210,0x16023210,0x16123210,0x16223210,0x16323210,0x16523210,0x16033210,0x16133210,0x16233210,0x16333210,0x16533210,0x16043210,0x16143210,0x16243210,0x16343210,0x16443210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v29 : Ready 2 q29 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q30 : List Packet := ([0x16543210,0x26000000,0x26500000,0x26040000,0x26440000,0x26540000,0x26003000,0x26303000,0x26503000,0x26033000,0x26333000,0x26533000,0x26043000,0x26343000,0x26443000,0x26543000] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v30 : Ready 2 q30 := playPackets_sound (bs := [[0x1fff12e86032c704031],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q31 : List Packet := ([0x26000200,0x26200200,0x26500200,0x26020200,0x26220200,0x26520200,0x26040200,0x26240200,0x26440200,0x26540200,0x26002200,0x26202200,0x26502200,0x26022200,0x26222200,0x26522200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v31 : Ready 2 q31 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q32 : List Packet := ([0x26042200,0x26242200,0x26442200,0x26542200,0x26003200,0x26203200,0x26303200,0x26503200,0x26023200,0x26223200,0x26323200,0x26523200,0x26033200,0x26233200,0x26333200,0x26533200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v32 : Ready 2 q32 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q33 : List Packet := ([0x26043200,0x26243200,0x26343200,0x26443200,0x26543200,0x26000010,0x26100010,0x26500010,0x26010010,0x26110010,0x26510010,0x26040010,0x26140010,0x26440010,0x26540010,0x26001010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v33 : Ready 2 q33 := playPackets_sound (bs := [[],[],[],[],[0x77b807c8300692d0402cb284031],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q34 : List Packet := ([0x26101010,0x26501010,0x26011010,0x26111010,0x26511010,0x26041010,0x26141010,0x26441010,0x26541010,0x26003010,0x26103010,0x26303010,0x26503010,0x26013010,0x26113010,0x26313010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v34 : Ready 2 q34 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q35 : List Packet := ([0x26513010,0x26033010,0x26133010,0x26333010,0x26533010,0x26043010,0x26143010,0x26343010,0x26443010,0x26543010,0x26000110,0x26100110,0x26500110,0x26010110,0x26110110,0x26510110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v35 : Ready 2 q35 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[0x1fdb801f4b80648ce6024f086031],[],[],[],[],[],[]]) (by decide +kernel)

private def q36 : List Packet := ([0x26040110,0x26140110,0x26440110,0x26540110,0x26001110,0x26101110,0x26501110,0x26011110,0x26111110,0x26511110,0x26041110,0x26141110,0x26441110,0x26541110,0x26003110,0x26103110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v36 : Ready 2 q36 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q37 : List Packet := ([0x26303110,0x26503110,0x26013110,0x26113110,0x26313110,0x26513110,0x26033110,0x26133110,0x26333110,0x26533110,0x26043110,0x26143110,0x26343110,0x26443110,0x26543110,0x26000210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v37 : Ready 2 q37 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0x1ffea9126030c8a4031],[]]) (by decide +kernel)

private def q38 : List Packet := ([0x26100210,0x26200210,0x26500210,0x26010210,0x26110210,0x26210210,0x26510210,0x26020210,0x26120210,0x26220210,0x26520210,0x26040210,0x26140210,0x26240210,0x26440210,0x26540210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v38 : Ready 2 q38 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0x16300ffe4f286026b124031]]) (by decide +kernel)

private def q39 : List Packet := ([0x26001210,0x26101210,0x26201210,0x26501210,0x26011210,0x26111210,0x26211210,0x26511210,0x26021210,0x26121210,0x26221210,0x26521210,0x26041210,0x26141210,0x26241210,0x26441210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v39 : Ready 2 q39 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q40 : List Packet := ([0x26541210,0x26002210,0x26102210,0x26202210,0x26502210,0x26012210,0x26112210,0x26212210,0x26512210,0x26022210,0x26122210,0x26222210,0x26522210,0x26042210,0x26142210,0x26242210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v40 : Ready 2 q40 := playPackets_sound (bs := [[0x1ffe70d2402ae904031],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q41 : List Packet := ([0x26442210,0x26542210,0x26003210,0x26103210,0x26203210,0x26303210,0x26503210,0x26013210,0x26113210,0x26213210,0x26313210,0x26513210,0x26023210,0x26123210,0x26223210,0x26323210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v41 : Ready 2 q41 := playPackets_sound (bs := [[],[0x1ffeea48602c68a4031],[],[],[],[],[0x1ffe69304030c8a4031],[],[],[],[],[0x1ffec69240270ea4031],[],[],[],[]]) (by decide +kernel)

private def q42 : List Packet := ([0x26523210,0x26033210,0x26133210,0x26233210,0x26333210,0x26533210,0x26043210,0x26143210,0x26243210,0x26343210,0x26443210,0x26543210,0x36000000,0x36500000,0x36040000,0x36440000] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v42 : Ready 2 q42 := playPackets_sound (bs := [[0x1ffed26a4030f284031],[],[],[],[],[0x1ffef2b0402d2704031],[0x1fff0ea4602ec6a4031],[0x1d2b007dcf006ce92402c8b04031],[0x1ffe50ec60268ca4031],[0x1ffef0ac602d1284031],[0x1ffeaf30402d28a4031],[0x3fe0dc00dca10c06610c807f87600fb424900abcc100fffe1d14c058dd0807ffea5306030ce8603fff47263012764301fffb239900aca1900fffda4dc80565d8807ffea52c60306c8403fff89743013945201ff3e007fc12b980c33a980fffc9a10c050e1c807ffe690c402c728403c,0x3f3f003e9700e14d188061164c807ffea92e403268e4032],[],[],[],[]]) (by decide +kernel)

private def q43 : List Packet := ([0x36540000,0x36003000,0x36303000,0x36503000,0x36033000,0x36333000,0x36533000,0x36043000,0x36343000,0x36443000,0x36543000,0x36000200,0x36200200,0x36500200,0x36020200,0x36220200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v43 : Ready 2 q43 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[0x1f1ef8001f04a858000064b28602cb2e4031],[],[],[],[],[]]) (by decide +kernel)

private def q44 : List Packet := ([0x36520200,0x36040200,0x36240200,0x36440200,0x36540200,0x36002200,0x36202200,0x36502200,0x36022200,0x36222200,0x36522200,0x36042200,0x36242200,0x36442200,0x36542200,0x36003200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v44 : Ready 2 q44 := playPackets_sound (bs := [[],[],[],[],[0xfe45bec00000ffea68c40330a84031],[],[],[],[],[],[],[],[],[],[0x710df17000001f6ce006e8c4602f0ac4031],[]]) (by decide +kernel)

private def q45 : List Packet := ([0x36203200,0x36303200,0x36503200,0x36023200,0x36223200,0x36323200,0x36523200,0x36033200,0x36233200,0x36333200,0x36533200,0x36043200,0x36243200,0x36343200,0x36443200,0x36543200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v45 : Ready 2 q45 := playPackets_sound (bs := [[],[],[0x7bd1e06000007e26937000006a728402b0c64031],[],[],[],[0x7fd709c0006c872402692a4031],[],[],[],[0x1e8b1ac00007d95230000692506032cb04031],[0x1aec0037886000685c00c4633000068eb2602f2ac6031],[0x63f0034c3c001949800ec4700070a4c6026f2c4031],[0xf9c00efbf000678e003c09e00070e72402870e4031],[0x24e00ef1801903003f9816000068f3040270ec4031],[0x1e9bb8001f4dfa60000692c4602ae84603e39ac000f8397000342963019384201ffc9ac006e52a60330a8403f368c000fa1700357963017965301fff85d58000d5d90c065590c067be003e5ae0039158006cf12602b2c4603e337000fb2700375483016738201f51b60007ff89543014395201aef0031c0a7800007ff39872019785201f43f001d6600e77006d048602728e403eabb3600003606006169b8000373852017635201f8be00735803eac90602aec6403c,0x2de01cd1edf000003f6f71dc00000e54d18805651cc8072300e7c5d600001fdb6e0006492e602d2ae603ef7ec000fc3dbfc0000356892018635201f782c001f5db001bcc11809b23900fff8c01ee600de498c052254807d8df8001ffb15d8000072c8e4028b0c403e4f0c000ffecf30602ace64037]]) (by decide +kernel)

private def q46 : List Packet := ([0x36000010,0x36100010,0x36500010,0x36010010,0x36110010,0x36510010,0x36040010,0x36140010,0x36440010,0x36540010,0x36001010,0x36101010,0x36501010,0x36011010,0x36111010,0x36511010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v46 : Ready 2 q46 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[0x4de00db0e00192e00c8a2c00072a4e60326f04031],[],[],[],[],[],[]]) (by decide +kernel)

private def q47 : List Packet := ([0x36041010,0x36141010,0x36441010,0x36541010,0x36003010,0x36103010,0x36303010,0x36503010,0x36013010,0x36113010,0x36313010,0x36513010,0x36033010,0x36133010,0x36333010,0x36533010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v47 : Ready 2 q47 := playPackets_sound (bs := [[],[],[],[0x1d7d70007d564c000650ae602ae8c6031],[],[],[],[0x1fff2cae402ca6e4031],[],[],[],[0x1eee01fe871240290ca4031],[],[],[],[0x75e3001faf8070d2e60252c86031]]) (by decide +kernel)

private def q48 : List Packet := ([0x36043010,0x36143010,0x36343010,0x36443010,0x36543010,0x36000110,0x36100110,0x36500110,0x36010110,0x36110110,0x36510110,0x36040110,0x36140110,0x36440110,0x36540110,0x36001110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v48 : Ready 2 q48 := playPackets_sound (bs := [[0x1ccb0079b00dabc006b2506032ace4031],[0x1fc503000075f00feb3c0006f06a4030e864031],[0xfa37000ffeb2c86032a6c4031],[0x1fde01f3f66000692ca60286ce4031],[0x1d5b1e0001f9d1c001c22b980b449900e1601f608f0000359c0182600de0e48060dd4807fff2b001aca1180ca9c100fcf600ff49253015693201fffccb00378452019563201f1bb001f31fc001a449180b1ab900fbfc03fd15d88051d4c807eab7e0001aa9800e770068af0602d268403f516f0000f43006bb00d6588c05d1a4807ffe12c00e19e4c0659e0c06e380391e006bb00c4f80194ba180a49c100fffdcb70006ea92402b26e403c,0x22dc007f961bf000038437620186573201cd8c003f7807db530006b0ec4026d08403ffa0600e160194c3980bcb1900fe04c003fe61148055e4c807e48c007fcab3980c4a3980fa9f800f8bc007434c000de518806190c807d9fc006e7803518070c4e603092c4037],[],[],[],[],[],[],[],[],[],[0x1cd6c006b96003e852e602eac86031],[]]) (by decide +kernel)

private def q49 : List Packet := ([0x36101110,0x36501110,0x36011110,0x36111110,0x36511110,0x36041110,0x36141110,0x36441110,0x36541110,0x36003110,0x36103110,0x36303110,0x36503110,0x36013110,0x36113110,0x36313110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v49 : Ready 2 q49 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[0x7b00fff12c480328ac6031],[],[],[],[0x7af807fd803eb0f2402f0d24031],[],[],[]]) (by decide +kernel)

private def q50 : List Packet := ([0x36513110,0x36033110,0x36133110,0x36333110,0x36533110,0x36043110,0x36143110,0x36343110,0x36443110,0x36543110,0x36000210,0x36100210,0x36200210,0x36500210,0x36010210,0x36110210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v50 : Ready 2 q50 := playPackets_sound (bs := [[0x1ffea84c602a9246031],[],[],[],[0xffa0600d2bb0006c8ae6026cea4031],[0x416003ef78007cadcc0006ca926032ed04031],[0x7f1d803ef0486028d246031],[0x1fff2b0e40308ce4031],[0xf89c00ffe90ea602b2c86031],[0x1f97b003f0ac8602e8c6403fff47852019763201fffa9b39009bc3100fffec01f56492017593201d1e00ffe530c6027308403e5de003fd5208c04da54807c7f801ffd159cc05d498c07ff6b003b18064930602d2a6403607001fe6ac00ce15880591cc807f4f801f28c01c3ac980b9a4900fffe0a50c061e4c807ffed24e603308c403c,0x159803f8300fb3c1a900b4c29900fffe11d48054dd0807fed801fc1806b250602f048603fffed304802904e603f8300ff9a38000de4a0c061490c070180305c01ffd2618c065d08c07ffe46ec80312a46037],[],[],[],[0x6c3800ff6c380068f1260292ae4031],[],[]]) (by decide +kernel)

private def q51 : List Packet := ([0x36210210,0x36510210,0x36020210,0x36120210,0x36220210,0x36520210,0x36040210,0x36140210,0x36240210,0x36440210,0x36540210,0x36001210,0x36101210,0x36201210,0x36501210,0x36011210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v51 : Ready 2 q51 := playPackets_sound (bs := [[],[0x16f00ff8f6006cb30402a6904031],[],[],[],[0x1ffeca50602ad286031],[0x3e7003bb807f170064d0a602e8a46031],[0xe600f25c0060a18003a5806a86e4030aec4031],[0x1d6e01f55e0072c846030e8a4031],[0x701f8007f2cc0068b2e60304e86031],[0x3f5c03bf6007e025c0000e1d24c049a14c07e2f801f1c58006ae5260268b2403e629800357b001b716000ca514c05661c807ccb007fbfc0386924013785201fff4e01922c180abcb180fa17c003ffa294980c392180f887003fda5d080525cc807c38c007e9ec00692a64030e86403576007acc9e00003ff9343980b1bc900c4f801bb3960000fcb700342683017942301f73c01feee00652e8602b0ec40391b8007ffee52c602b2ec403c,0x7fffe6a8ec402cae86403ffffde610c04da14807ff1fe00652ce602d286403fbf00ff89243016537201fffc349200c39a100e3601fee00ff94652019543201f4a8cc0001e0c03e50c8602e90c4037],[],[],[],[0x1d9f801fd3e0066f04802d0e64031],[]]) (by decide +kernel)

private def q52 : List Packet := ([0x36111210,0x36211210,0x36511210,0x36021210,0x36121210,0x36221210,0x36521210,0x36041210,0x36141210,0x36241210,0x36441210,0x36541210,0x36002210,0x36102210,0x36202210,0x36502210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v52 : Ready 2 q52 := playPackets_sound (bs := [[],[],[0xfffdf806a8c46032d064031],[],[],[],[0x1fff2ea48026d084031],[0x3ffec7a6c00006ac8e6030c4a6031],[0x7fe77006e68a402e9064031],[0x785807c475c000704d2602b04e6031],[0x7fc8fb0006cf28602a8c46031],[0x5de007ff93472016984201f7e8c001fee00fa1cc100aca3100ffe357e000384763015986201f5d807fcc3b180ca43900dcf007ff31800e51c8c061a5c807c9038001ffd4990c05d520807fdbc03f2a5060252ca603ffce3800da4a0c05a4e080655f000fffe49d8c060dd8807ff1e00e570066ace40330c8403fff95623014978201fdb003ffd0c006c9306024ec8603c,0x7aee0075b80395c01cc31a900cab42100ffb7807e5a0c805e54c807f51801f6bc01c33a180a1ac100ff6458007f4e01c299200a3b4180c830068b5380003ffc3a2980c1ca900df300649c00d1b801f2e00da1d0c0564d0807ffed6006930e602ead04037],[],[],[],[0x4be003fcadff00006ceb0402b2ec4031]]) (by decide +kernel)

private def q53 : List Packet := ([0x36012210,0x36112210,0x36212210,0x36512210,0x36022210,0x36122210,0x36222210,0x36522210,0x36042210,0x36142210,0x36242210,0x36442210,0x36542210,0x36003210,0x36103210,0x36203210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v53 : Ready 2 q53 := playPackets_sound (bs := [[],[],[],[0x3fe14e0038460072b0c603048a6031],[],[],[],[0x7582e0007c16ac00068f0a602ac846031],[0x8180341b70001f32d800672d04032ec64031],[0xfffeeac460312ca4031],[0x3ffc9cac0006b0d2402ca924031],[0x7b18071d803ed072402b30e4031],[0x3ffff65923014652301fbc03ffa2b4900a4b3900ffe4b80393724017268301fffa1c3900c4ba900ffe41600398742019583201fffaa33980a29c100fdf0d700003fcf00e255c804da54806df00ecb5bc000073c60032ef001c4b1180cc23900ff996000ff67823017865201ffc3f801f25800dca58c05a250c07fff6f600353862016374201fffff092c4030ec6403c,0x3ffff02c0006ec70a40308cea403e95e003ab6006e6e00342583018675301f82c01f599c001cc23900b2c1900fff5980337852019564201f77d7c0001ff28f04028ac6403ffe2e00dd908c06594c807ede01fe873040330c84037],[0x707b8007b3803eae64802a6c84031],[0x1c1fee0001ff2c8e602d2ea6031],[0x74eb001f126007128c60306ae4031]]) (by decide +kernel)

private def q54 : List Packet := ([0x36303210,0x36503210,0x36013210,0x36113210,0x36213210,0x36313210,0x36513210,0x36023210,0x36123210,0x36223210,0x36323210,0x36523210,0x36033210,0x36133210,0x36233210,0x36333210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v54 : Ready 2 q54 := playPackets_sound (bs := [[0x759c01fe8eca402e68a4031],[0x78f6007dd1801aa34980b9ac100fffe519cc049d94c07d48f8001f9cb001cc13180a49b900ffefc01f64392019534201ffcaf007cf00d1e58c05a614807ff787001b429180b43c900fa2b003ed27000e1518c05e158807fff2c8e4028d2a40388f8007c69801f616000c91d8c061e48c07d6e01af600f9b2c900aca1900fffe1cd4805e150807dd76001f32de600006b2e46028ed0403c,0x7fffee712a402e72ca403e93560003fd521c805d650807e6b007fc3a9180a9b4100f9465c0003ff4b801b3ca980aa1c900f9ef800ff97543017954201ee600f6e300067b00cd70072d0e402eb2c403fff99a8e0000708d24026ac84037],[0xe39cc000ffeb064802ead24031],[0x7f5b803f286c402cf284031],[0x38ce00ff3d806b2e4603072a4031],[0x1ffbef8006c48a60292a64031],[0x3f67c01880e000de608c059d60807ffffaa3b180a49c100c73007094e0003e4f3000d5a60c06151cc07dd601f3ff8006e6c8402d2e6403ffc8d060000e61d8c0611a4807ff1cc01b9aa100c4b9900fffd1e54c061d94807fddc03f2ea98000389473013576201fe5760007c56c00648b26030cf24037e1c001b561c0003ffcb43980c4a9900e18c007fbcf00394672015384201f00070001aae00c57b0006eb268028b2e603c,0x2d803ffbb44a100a3ac1900fee7003edf00d6490c050e188076de003e9700cd670007308a60290c6403ff8b600e61d0c0595c8c07fd730007fcb3a180c1ac900fff71e00346782013948201f6c3bf00001f8a438000650ca60328ea4037],[0x101803ee4c00f0bc0070f2c602ae904031],[0x1ffe912c602ea864031],[0xfffeb30e60328ae6031],[0x1c1ee001fecb30402870a4031],[0xffffd1cd4805d650807ffeb04c60306f2403ff95e00e119c8061158807ff058c001d44c00398653017845201f9cf80076300fa923180a9a4100feed800ff46853013654201c0f0039f8580007fcbc2980baa4900fb4530003fdcd58805e194807d1803338180007ff48952019745201ffd570070aec602c870403083001fe997000e5a08c060d64807c13b8001f06e006e72c402f08a403c,0xa3001b2b003e19780034963720186734201d2c032bede00007ff58623017458201ffffec8ea402c926403e0f7000ff89243015962301f8ccc001e7c03d3806b08c403128a403e43d8003e16c00e6188c054e18807ffb7e007124a602ca724037],[0x1cb630007fa1c0072b04602ed064031],[0x3c826000fff2a9060292b04031],[0x19c3000c8b801fcd8070e8c6026ea84031],[0xeeb00ffe8f12402e90c4031]]) (by decide +kernel)

private def q55 : List Packet := ([0x36533210,0x36043210,0x36143210,0x36243210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v55 : Ready 2 q55 := playPackets_sound (bs := [[0xe6b803f42c00dd1a4c051a14c07ce1d8001f9dc01ac94180cb29900d6e018616000fff2ac860270d2403e65803ffa32c180c1ba900f9d7003fd5418000392643014568201aed800d9f801fe8d2e602e924603fff38542015483201f225bc0001f41ec001bc22980b3c1900fffe5c94c04d9d0807c43801ddc03ddf001bac318093a3180fff2c01f84962016473201ffc84f700006eb28402d0a8403c,0x1eedc007ac6003d6c01b2c3a100b9cb2100fe7570003ff942b980b439180ffe146003aac01abcb100acc1900f96600ff24853016897201ffffea50e602a870403fe700f9a5f000394583017582301ffcf3700072ce4802c90a6037],[0x3869800ffe930c602d12a403e55760003e45930000cdda0805a15c807d2dee0001f96e60006ec906024cae603c260075e7000fff2cb04032ea6403fff28743016587201f5d807fc2bc900c22b100fffff954730174392018b600faf1800fb3a4180c4a3900fd8c0c0003ffacc31809b3a100fe6f9c0003fcd7e000343592017593201f0ec01ffe1d90c05525c8064dac000d6e01f5da980006e87240270c8403c,0x7551180007ff4859620185364201a8c03ffac21180bcb1900fec5b0003fc91d8c065d08c07e01e001fe3980398673018345201f9338007cb1801cbaa180cab9180ffedf00f9bcc100a2b1900fffe9ec0072eca602d04a6037],[0xa5807ffec0345892015768201dce00edb007d438e0001a12c180bb42100cfd801f55c01f46872018736201f18e007f5803bbac001ab149809a42900c91e001feee78003627430184932019ec03fe8e01c1a3100ab1a100fa446000fe2e00d2098c060950c07d4601f0bf001b29c900a343900fffb9c00d1658c051608c07ff4460070d2a60272e8403e34c00fb68260000d609cc058d24807f43007fc77c0006d2ae4026c8a403c,0x1fff0ce6a403290a6403ed53000d8dc00725d800375683018973201f9ee1c0001faab80068b0e60326b04030878007fff24a8602e6c8403996007ff63472013475201ffd7601cba2900ca41900fff35803d380690ae603304c6037],[0x3ffe4a10c0515cc8078f803ffa9c1200c123980fde01cd600ffe8d0e602e904603e93f000ffeb0684033086403fd0b30000ff79563015467201f49c01f52c01cab4180cb2a100d4bc006e76c000ffec4ea602c8f2403e09803fd5d8900658c9007f8b47000376e0072d0a60286f2403ff851c003cd806aed0402c6ea403fc6c00fe9f0039758201984320199b00367c01fcef60006e8d06026a8e403c,0x1e700ffeb2c6e4032c6a8403e33803ffb4bc180c3ca100fbd600fe0c0348672018357201fffc22c9009bcc100d2e01b97003ffc4bb180c4a2980fa3730003f8c01857c00329473013496201fea59c000ffe9270402690a4037]]) (by decide +kernel)

private def q56 : List Packet := ([0x36343210,0x36443210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v56 : Ready 2 q56 := playPackets_sound (bs := [[0x41803ffca34180c3ca180f8e8c00340e0063e60032796301968720181300381e007ea1801c2cb180a4bb180fffd15e4805e4d0807ff926006690e402728e403fff65873017684301f034c001f7fcb800070d2e602cb30403e66c00d6cc0061d80328953015478201fd3e006566003ec6f0402ec6a403f4af8003e2e46000372943015867201ffff8d3000335782018935201faf72c0001faab8006cb08402b0e8403c,0xfff5346720136785201f469e0007d7de001a43b180abcc100fa92c003fe5214c065d90807cd3007f799700007092c602c70a403f7e2cc0000ff7354201689320196600e652e0001ff0f2a6030ec4603fffe528c602cea46037],[0xffffd9d60c050a18c07d6e01ffd525cc056118c07ffec92e402e70c403ee2830000dc1b00075580387493017596201f625e0007cbf006c4ae602a528603ffffe251c806594c807d97000e8af0007c47006ead06028712403fb6007fbe9a30000372863017586201fbff001fe7b518000352743013846201fffb65800d94dc80514dc807fffdd218c058d50806bb00ca45380001fd0c4600006e8ca603304a603c,0x1d9f007eef00668cea40306ac8403f184180003fe5e08c05951c807ffe8af0402f30c403fff36582017486201f332c001e6f0037278006ead0602ea50603f43fe0003e337000d64dc8059e10807ceece0001fe52ea6030a6c4037]]) (by decide +kernel)

private def q57 : List Packet := ([0x36543210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v57 : Ready 2 q57 := playPackets_sound (bs := [[0x3ffe11d88050e54807ffe7b00e4a1cc0514dc8073580389c01f9d4f0001924b180b14a180ff0fe007d1da4804e558807f5b007ffeb8072850602cb28603fd9df00068d803458b0001b3aa180a1b3900f9a600fdef00368743019473201ffffeae70402eb08403f03c00fc6ef000345983015389201fdab001f4600d896b00006ce52602a6d2403ff8bb6000fc4ba900b429900fffe8f00730ce402af08403c,0x3ff9300c93cac00007248e60304a8603618067e7000fb806000dd590c065da0807d77801f71b001932c1809a34900fe6f38000f90858000d1624805610c807cb7ae0001f40fc00194a4180ca41180fffda090c05961c807ffb0f001c22c9809232980fff1f7800386243014376201fff9a3800dca10c06519c807c364980001d6600c93801b3cc1009abb100ede01fef700d2558c8061590c807ffc9e006cf246026ae8403c,0x1f2558001f3f98006cb1260284f2603ffffd4dd0805a14c8079b00fb8e00f4e01a34a980a3c2900fc23003ea580354923015689201f74d0700001851800dbf801a3a9180a33c900f917003fc9da0c06251c807ffffba94980bc93180fffe0d18804e254807ffe598037495620179456201aec035037b00001f4f800fba4c180c3ab180fea5c003fdcd50805d18c807c1730007ecdb000692ea602c48a603c,0x7e6be0006df00d0f006912a602912e403eba38003ffb80375693013469201ffe306001c3ac900b3ca900f8a89e0000ffe8c526030a4e603e41803e39730000e5d58c05e514807fed801ffda508c05225c807f953003e8af264030d2a640363e007ec5801f96472018435201ffa9803ed2b060270d2403e34c00fff0d2e403126e403f4bad8000352c01c89800d6188c059164807f9d8e0001fed308602cf28403c,0x16c01d5d360000fa2f6000e15a4c061a5cc07cb8c007d3418001c32b900c9b2900fffe4ac0066c8a4032ea6403f23c00ff46372013875201fe1fc00c43801c4ab3900cb41b900fbe78e0000ff26843018397201fffa3c2980c3ca180d2bc006048c000fde300376492016458201f666007ff48573014537201f67807d0f006930a40272ca403e2b3000ffc20c000324763019684201f17fb0001fea8ce602c870403c,0x3ddc03f9e7000da09cc05a4d0807fc2c03ec50a6028cea6037b806ff00ff7854620175843201f7b807cf944c00006eb06802e930603e372e0003fe25d4c05160c807ff01f001f4600cde108061d90807fffdc964c05258c807f283c0007f2b3800191caa00b4b9180f9de00fff08f2402a8d0403e803800313e600077c06000349563016972301ffff58623017493201f0fac001f44600704ec602490a603c,0x1c56c007e56e001bc322900c34aa100d3ab0007fb80309e00607d800389463013946201fff0b6001f87c00345973017568201f71c01f99060006af04602c872403fffb7e006ad2e40268ac403fff95263013985201fffa432980a32c100d09c007ff53792014759201fb66007fb1bc900a1cb100ff8c2e0000fe19f60000dc964c065914807fffe4958c05cd90807ffe8eca602d08e403c,0x3f6060079f00e1890c04e250807f1f007f0198001b2449009b3a900dbb6001f2fc01efc0392863013586201ccc03efc018ab003ec8a460272ea403ea1803ff9caa3900ab1ba100c970071d803c4cc001b12c00345823014957201fffe1a23000039287301796430195e00cf601f1cc70001ba94980a2c3100ff2c6007d5e18c05d524806f700c75b0007fba2c100cb9a100d24c007fb8e00dd96480655cc807daf007f614c0006b28e402e68c403c,0xd9f000ff4549800071268e402906ac4030bf001fff98c006cea4802b2c8603ffce01f93482013857201f8f41c0001fe4d0e6028b0c403fa1803f7700ca158c061d14c07ffc4e00670b24032c86403fff3860072cb06030ac8403fffbb8b0001a342980cc33900fffc39c60001bc1b2100c2b1a100fffd0a54c066114807c277c0007cd97000686f04026ec8403ec300fff2ea4603068c403c,0xe600ff0d9c0019c4b100cc39900f9bcb8000f8a8e000e2508c04d6508071ec00f7e01f4f42e00006c8506028b0c403e51803fd1d48c05cd14807d082300007fb4c1a100c2ba1900fffdab801c13c980aa34980e9601fe8380395683019562301a3d800d26960001bcb800fb358001b399200a3ca980fffdc98e000194b1a00ca93180f8e9800f37801f95832015473201f1dc01f8360070ea46032e84603fffec904602d072403c,0x1fff3068e402ca926403e405c000fdde00de150c056258807bc3000fba3003ae1c001cb1a900c2a1900fb8e00ff49572019785201fafc01feed28602ea70403e23803c9807dd618c0660d880720c00ffcbec001acb21809bac900fcc85b0000359c0195300379243019874201ffed3801a43300036485720159743201f1bb30001fd033000193cb180abc2180d49c007fcc9c00324863018456301fbb807f6ac00706ae402cb08403c,0x1cbbc007616003eec728402af308403ebb00ff7359620157463201ff3807ddb801ac1b3900a33c9900ef1801a8c03fe59cd0805d660c807f97b003ffc2b9a100aa3b1900fffff74892018947201feab8037ac01d71c00324953013689201f55c01a3600fcc39180b429900ffab6007d961cc0659608062b3000fffdda148059d4c806a180331860007f8f00712ac602ea68403607001a1d6000ffece48602a692403c,0x3b5ac700003ff9cc3b2100ca32c1900fffd8601c34a1900c2ba1900fe13003066007e1e558804e5d90807f837003ffb9b22900aa4c1900dbf801a3600fff2f06a4032cea64035]]) (by decide +kernel)

private def q58 : List Packet := ([0x46000000,0x46500000,0x46040000,0x46440000,0x46540000,0x46003000,0x46303000,0x46503000,0x46033000,0x46333000,0x46533000,0x46043000,0x46343000,0x46443000,0x46543000,0x46000200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v58 : Ready 2 q58 := playPackets_sound (bs := [[],[],[],[],[0x1fa706c0003fe03006ead2602a4f06031],[],[],[0x1f9e01c3170003fe17c0072c90602b3086031],[],[],[0x1fffd010c0006ae6480248d26031],[0xff266001b84c0031c710f80000070e4c602c9264031],[0xff8b1c0036f807306480273084031],[0x1ea7c0062bd8003f834d80003f248e602f04a6031],[0x7ff878a2300000398273019753201ffff05c01ab11a00a34b900edb0063538003ebc01b7f55600000d6250c061508c07fffea3801caba180b4c3900ff32c01805800edafac000064aec602f286403fdabe001ffe5094c0661c8c07ff1cc01a844d600000d90a0c049950c07fb3f800c1b801d557180000d49e0c05d948c07fffda3c006d0b260292d0403fff967001f65893014695201fe84c00ff6f7001c3cb180abc2180f8c2e000fc25800fecf000648ec6032ae8403c,0xfffcd807e11d58804d1a14807fd3b003f97803678072c904032b0e403fcaebde00001fe3c12ee00000372843016948201fed9f000ff5a71c000194ab180b2c1900fffff835240154382019e3800df1a6318000001fa63fbd800000690a4602c8a4603eab98003ffc43130000392543019587201ff3300fff2ac6802e8b2403fc822380001ff0c9c000e4d49005a0d4807df2d84e000001a26c003bff001b9c9200ba34180ff576006598032df80064d068026f28403b],[]]) (by decide +kernel)

private def q59 : List Packet := ([0x46200200,0x46500200,0x46020200,0x46220200,0x46520200,0x46040200,0x46240200,0x46440200,0x46540200,0x46002200,0x46202200,0x46502200,0x46022200,0x46222200,0x46522200,0x46042200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v59 : Ready 2 q59 := playPackets_sound (bs := [[],[0x1d38b6d38000001fe8ad0602852a6031],[],[],[0x1fffceef00072c8a40271284031],[0x7ebb00ff93f1800066ad240292ae4031],[0xaac01e681380000c1b801ff2ad060250ce6031],[0x7e93fe0003f00660003eb2f0402e90a4031],[0x66007529f600003ff92a3180cbb4100fddc03ffe30f000367483013645201fe29d8003fdf300704ae603126e403f8bb06c00000ff20c600064cea602926c403e7354c0000ffeec90602d2a8603fe05c007fe9b800e11c8c064d18807f51801ffc13ad800019ab12009ba3100c707000736b000d0f007fb394980cba1900c83006950ec0000fc85e000ca518c055920807f871800ffe78068b0e602cf2a403fdaffc0007fa5925e00000e5e14c0525d8807f82e00ffe8f2c603268c403c,0xe5cd8003ffa1e00d5219c805cd618807ff683c00007fb14a980ac1c900fffff9c0339562018975201f5c037f4f4e000007fbdc0376943015987201f7109f00001fb9e0afc000001b92c980ab4c100f9013bc00003fcd3006d04860292c64030bf0018504f00003fac018df830000398743017892301fe88c60003ff90df30000066c904032ce6403b4f8007542be0000373c018a81cd800000e5c90c0591e48072300c1fc007edb9c0007de108c0561d8807f837003f0c6003eace4802e508603b],[],[],[0x3f28c01c25800c7c94c000070e8a60306b24031],[],[],[0x1f98fe000fff2850602f0a64031],[0x7f90170000ff1c3800650e680330e46031]]) (by decide +kernel)

private def q60 : List Packet := ([0x46242200,0x46442200,0x46542200,0x46003200,0x46203200,0x46303200,0x46503200,0x46023200,0x46223200,0x46323200,0x46523200,0x46033200,0x46233200,0x46333200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v60 : Ready 2 q60 := playPackets_sound (bs := [[0xf11c00eb7f0007d16db9c000006ca704028ac64031],[0x7e7f6003fc97006930a6032ce46031],[0x769360007ff67493015764301fe63c78c00000ff896f0001bc24980a133980fdcf5d9800000f9c2721c00000389472015764201ffef5e001d34fc000329364015946201ff5f00ffe4c8a602f26a403fff0d300007f90300368452018493201fcda567000001ffcd924805d8d0807feb600fb81a180000d9e6080524dc807fbfc03fd3dc006c53060330a46035180680c4c7000000fff0ea4602ed12403fe71c007fa127000397643017593201f88f8007fee370003e8d306032ec8603c,0x5ce00fd342c00007b9ac000c494db000006f26ac402d28a6403ff53007ff96453015874201907800c687d6c000007f81f00354862017536201fea838003ff9f38001c1b1200b2cc100ff4598007ff89324014836201fe40ec000ffb9fc001c132980a4b4100f925800f73801ffdd208c0515cc807fe15c003fdad801c3cb180bca1180d93801a6115f800000ffcc1cc0001b9c4900a9c3900fffff48923014563201ff84c00ffee238000648ec6030a8e403b],[0x72bc01ccc03ebd803eeb0c602ac924031],[0x7e161780003fda641c000066ce4802a8c64031],[0x3c7600ff67eb3de000000712ce6026aec4031],[0x79b003942e0007c438ac00006cf068030c4e603ffe5e6000ce3483c00000724d060304ac603fe545f00007e47801e7c0392683017869201f6af001fe5780386473019783201fe79fc000d8601b3e00c9a10c05ce60807cd33db000007dda79e00001ac13180cb21900f9ec03ffd26001f86492013854201fe51803fcc6ec000724d0602b26c403fd81e001fe3980352634017954201ffffe84b0602492a603feef007fb9700389273016534201fe3fc00fff04d2602cb04603c,0x3ffff4876320179463201f914b8f8000006f980393ac001b3c2980b43c900ff5bab80007f8706000e1248c04dd50807ff926007b19d1b800000329583019348201ffffe3c01a9241809ab4900c21e00193d14600000ffecf286032b0e403fc9c6001fe273000c9224c04995cc07fd379e0000ffa518007072a402eac8403e8d803fd0938001f57283013948201eb4f00030e985800007ff37462013794201fe2ac00ffe70ec402d2e8403b],[0x1d30c007ff26a66e000007048e60272d04031],[0x1fffc8603c00006f28c602f2a86031],[0x3fc3d8007ebc60c000070e8c60328a46031],[0x3ff9300ce1801a13c980bc21900fffff48263016425301f2a6b8c00001ffe5e14806158c806e3803fde36001cc21180abca100ffffbe9800c9a1cc06495cc07f91c98000ffef30a602872a4030258006d44114c000000ff176006c8f260248b0603536c001c3fc003e6d3000fab39200bca3100ffa42eb00001f74b1d800007092c602ed04603ff68c007e89c007e5214c05d218807fa07003fc0e6001bacc180cb12180fdb2c003ec5803aad8006ec52602b08e603c,0xfc988c0007f80719e00000cd21d8805254d8807d6e01fff9ab4100ab1a100fffd58b0006a92e602c6ea403fca3007ff7007d59d0c0558dc807eb44e0001ffec5800354673015749201fee7e300001ffe195cc0564d0807c8f300062f6003fcfbc0072c90402eca6403ffb15e000c3a10c00006d2b0602b126403feb6afb000007fc8ed8000d94a0c055e4c8067de003cfab600007ff69234019587201fe49b380003ffeeff00006c6ae4028b0c403b],[0x31e00616659800003e2fe003f2a8e4030d264031],[0x3859800ff57b780006930a60284ca6031],[0xa2180062f9f80003fd9f007124c602e8724031]]) (by decide +kernel)

private def q61 : List Packet := ([0x46533200,0x46043200,0x46243200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v61 : Ready 2 q61 := playPackets_sound (bs := [[0x1fccf00e000001fe38600382753017265301ff71803ffab941809ba3100ffe17001ffdda10c05a5cc807fe6a1e0000fff0e006e4ac602b24c603fff5cb001f894630135892018e600d4b3f80001f30788580000072a9060272e8403ffe1b0007d0f007de250c051588c07e2f801ffea778000378693016287301fedd803f6182e0000375634012563401fa8e007e48c0066259f00000ce1a48055a50807cd2dcc00007fa5f00356932017843201f67e007ff7b80712ae402d308403c,0x7f23c00fa0600fca1c39009c2b3900fffe45166b00000064ec6802ac68403ffff3300dcda480625d48072460039f8e300001fcfdedb800000646ea802930a603ffffd9214c049d94c07ff7cc01f93762019463201f6f807ffadc30001bb1aa00b2a1180fffceef0007e0950c051d48c07f87600fd6ae70000386324015928301ddc033e06c0001ffd4918c04a514c07e1a65a5800000182e00c92c006b3068028e50603b],[0x3ffd8601f79563019865301f446007ffca580072a90402ca6840310e00612bb0000fc61800d21a4c051a5cc07ddb801f06b8000fdff800fa94b980baa4100fbe600c97c00759803ea55800337652019873201c95800eef00774f000ff92683012985301fa58072300ffcf38006e9046032f0c403fc07801ffe15d8c0611948061e3000e307180001f583e0007d50a0c051d88c07d6cc007ffbf6006e8d2402ea90403fd9db8001ffd5260c05d618807fffdaec0066ec4802b2ec403c,0x1676000ffea57000de2594804e51948075f7c000ebe19c00007fd64c00352783016745301e9c03232be00007facb00327593018492301fc4f00188a1300003fe5cc006f2a4802b2f0603ebb00d51d886000001ca7003f9bc00cd95c80594dc807ff17003fff70068ca4602d0b2403ffff9b00ca5e0c061e54807fffe7f801c21b900acb2100fc0600fce6001c97770000327893017256301fe63c00fd1e00f9344980a4ac100fec79d9e000000fff0c8e602c8f0403b],[0x703db600007fadc0397653016458201ffc56c000df30074a5f700000cd9d480661908068efc000ceab0007fbdc0367823014967201fffe330000ff4bf5c0001b294980ca2b980ff0cce00061d803b488e00006d28e60312a8603f40fb0000fff2a64802b08e403fd6577f000007f8c27000336582017365201fe0873b800003fd7aec000724ac602b26e403e14e003ffa8b800d51d8c059650807fef300398f0019ac49c0000353782019473201fea300fccc032f660006f2c84032a6840344d800610fbf800003feb3006f308402cea6403c,0x7ffde371c000036794820187493201f1054e6000007dc60c000651286028b12403fec601fe65260003635240174682018370034f1e1c00001ffe5490c050de4807dc9801ffe9b927800001b14a980a2b4900fff97803088132c0000019cbc1009a34100fff26c00e9b5e0001922b180cc1b900ff053001fff4e00389473014672301ffffef7b0001c32b900a2b9900ffff99b00352983012485301ffffb78068eb040292ac403b]]) (by decide +kernel)

private def q62 : List Packet := ([0x46343200,0x46443200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v62 : Ready 2 q62 := playPackets_sound (bs := [[0x4298001ff26c00e248d00625d0c07facdc003ffb178001a2c3180caa3900ff2cc01ff4780374983012486301fffd73003eb2ce4032c86403fc3f801ffe6189005a61c807facb003858079d078000387463016783201fef62180003fe15a60001bc32980c2c9180c02c006c0fe0003ff97006f092602f126403ea66003337c001d2cb000358942018764201f22686000075f00eaae001c4b2980b9ac100fac1c003e8d7000dd608c051a0c8076f00ff89c01fe526a8032e46803c,0x21e00fd8d800ff125c001a1b2b9009abb2100fc5c63f000003dc160007a1f800358734012753401f6661700001fea7b000d219cc0611d4c07ffe7807d618d0066190c07fd77003ffce01c9b9200b1ab900ff4b807f99600de12480525e0807fbbdfe0000ff773001b1cb9009a3a900ff0d330001ffde520c0526188076300df9dde00001f1abbc86000000692ea6032c6e403ffff2e600369853013695201ffd758003fd03006e8b2602ea8c603b],[0x7f85c60003ff59be0001b9c9200b1ba900f1f801a0e5826000000fcaeb0e00000cde248061a50807fcca360000fc8ba9be000000e1d4d0065498c07ffffde019432180a2b4900fffff05c00327963016374201f28aadc00001ffca5d8c05c950c07ffffc34a9809b42100fff64c001ffd780376283018297301fe975c000ff6c8b80006c69040270ea403e3b803ff8c0c00335692018376201ffd2c6001ecd9c000356943015489201ff70d21800003fdea7c0006ed0a6024ec8603c,0x3fffb8e00d6519c80526158807fffe770070eb2602ea86403fcad6c0007f833800dd224805e1908062d3000c959c3000007fd86b000347253018264301fee54098000007ea3801ca34180c9b2100ffaffe0007ff74983017683201f45e60007ebe01b07c00376593017495301faac01ffde0066b61c0000d4920c04d5a4807fffe2f801c943180cbc2180ff3b3001f4be0072ae4802eac8603fefdbc0007d579fc00006e692402870a403b]]) (by decide +kernel)

private def q63 : List Packet := ([0x46543200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v63 : Ready 2 q63 := playPackets_sound (bs := [[0xfd1ef00070b00c75e3f000006ceb26032aec603fc8b8b00007fb4e6e0000de098c04e1e4807d727180001ffe125c8065cd4807ff21eb000007cb5eac00006b092602c6e8403e8ce6b80000301e006b33560000348693013849201bac030d9b80007dc072b98000001cac2180a9ca100ffe57a600007f5b006eb00d4924c064dd8807fffd6e01ab4a1809baa100d2e01ba50f80000f800813f000000395472015346201ffeee01c2836b00000345963014695301fe7cf780003f73998000389453019453201fefb93600003fcd700704c6802b2e8603c,0x1fe6c03fcbf006ace4802a912603eaee28c00000fcd801f7cc01cba4180a42b980ffa518007ff46872015874201ffff3cac001cb41a00c2b4980fffc3f600d8000001ca3b100b9a2900c1e780019cec003b6c01e01c3000039856720184367201fe303000ff93572018453201f81f780007ff28953016847201917003ef9b898000007fc2f00379643017462301ffffbbac001bcab100aca1900ff5606b800006b3803c487000194c3180b14a980ffceb001f40760006ce84602ec70403c,0x1f73801f040397000001a3cc180a312980fe1801c23b2c00003e61b000dd258c055d908075f00d26de5600000195f800c4f1780001a33c180bb29900fb81d226000000c09801f8b04700000328643017865201fffc09c60000d1660c0661d8c07f8a5907000003fc0989600001bca4180b9cb100ff64e007ffcbce0000d5d8900561a4c07290c000c8ff0007fdbdf270000006f0a8602870c403fd58e00030fdc001ffd5260c05d5a0c07ed96b36000001b2d800e2c74de000001bb42980a39c100fffdb86001acb9a00ac24900f9a9800fff0a8e60270ce403c,0x7f396003fc757c00070cae602d0f2403ffe506000f0601c2cb980a4ab100ff3043e00007f8f007e158d005a114c07d0f007ff193c001cab2180bca9180ff756007fd858e0000e0918c0491d4c07f964e000ffecf28602ec84603fce6bc0007f81300398253015976201ff35803fc4f801c33a180c29b100fe09ce0000ff885800712e8602712c403ffa9600ff84293016793201fee8be98000007fe4f0037698520196583201fe4ec4b800003fc840ac00006d092602872c403c,0xfa5b380003f2245dc00000ce19c8060d5c807fa75800fd9bc003d3806e850602ac4e603fd8601fee780346853018534201fc600d6993580000185b00382030001aca43100ba9b2100ff6956b00001a23003fdd254c058e50807f8136000e28b0006b1f000cd218806550c807ffec03fe4601bcb4180a39a900ffe282c000ce6bda6000001b242980cc31900ffdde30001ffa523c0000d5da4c05915c807ffffa32c180c4b2180ffee00ffe7c1b0000cd1a080558d0807fd47003ff38c006b0648030b2e603c,0xb86000f5f6001fde238e00000708b26030c92603ff43007fb4c780001c2b2180ba1c100ffc90e0007ff83572019846201ff98460003ff54e001a933980ba9a100ffdac003fd5ac00726e4802e90a403f19846e000003c77001b2d800d9cc90059d14806c300f8dd800fd6e00c055c0007284a602ecb0403fdcdc007fe7c0367234013967201fe7fc00ff2b380068a52602ad2860388e007ffee52680328e64030b18007dcecc0000c9d801f5dc00392854014879201fbb807ffee8d0402a6ce403c,0x1ff877800634f000e618900559d0807fb04c003e96f000fa3291809b44900fffd317e0001c293200a943180fffe7bc007e1cc9005e614807ff49c018acc00369524014927301fe83803fdf0c0064d286028eca403fe6ef700007f9eb370000354982016785201fe9be003fcb30064cea602b08e403ee4c00d43007ff9600d4d25c80619d50807f810c003fec6b0006e4d06024eca603fd332b00007f8401f80000c9d8d0049160c07f8ce00fbe5c003ecae6802b0c6803c,0x3f4adb0001ff2ed800386534019436201fed7803fef26c00070c92a4032c86a403ff85f800e24564300000072eac6032e84603fd7d18001a7b800f9c4b100c9ab100c1b801fb1f0003f0c8abf000000e165cc0564d0807cc4c007ff7ce00670b2402a8ce403e8cb60c00000ffee00cde18805da50807cd5801ffea9c600019b4b900bb42100f8956666000000fcc2be0000e1d890049d60c07fbc16000ffd70c001acc3180a1b4100ff07f001fece8c000dd5a08059214807ff123c0003f97803fae006f2a860286ce403c,0xe3803f3fc00fc7600d4601b43a980bc1a100f45801fff2601f59824018962401f06646f000001ff4b00da108c065920807d83ff36000001f2b3001f59843017684201f44ba8560000007aac00f0f6001cb2c180cc2b100ff9888600007fad8ff80000e189cc058dd0807e6978001ff2a5c000e158c806518c807ffffc942980c4b2180fcd198600000f927003f0c8a40328e64031a18007fbb8f000357693017845201fe4b80321ae0007cf00e4a10c0594dc807f890b60000fffd8066b2c4032d06403c,0xe780079c7d178000003797001867c60000dd0a4c05d4d8807f82600cdbb0006a580368473017936201f13438c00001ffda51cc055cd8807d07007ff67e00690d2602d12e603ea06003fe8e01b0c0379863017492301fcd807f8981be00000d5da0c065a10c07e238003b772b00001c006000f0ec0070eb2602cb28403fff0da60006aed2602cb30603fd57007fc6c0375643016548201ff41c00e11801fe916300000386973014726301f3e33d360000007ff24593019648201fe558c000ff8580686f0c402a8ec6403c,0xfeaa30007f95e00d51c8c05e588c07fffe6b7000692ec602ad0e403fe26e001f8d807e5a1c8060d9c807ee13c0007fc11800f9abc900bb1c900fffc9ac007e559cc04d924807d3818001f30ac001f83472019643201fffb00ffb6c01b24b9809cab900ffec03ffc5de2e00000cd61c80654d8807c1819f0000065c60035f772ce0000006cf0480250ce603be7001db330003fecd8019c2cb100ca3a9900fb2b003f06f000fab941809bb4100e3601fa5b8000ff1a94600006512e602a508603c,0x1fffeb9801b493980c2b1900f9381d80000fc08a60000cdd94805e50c807ffffb4c11809aca100ff5e00ffeed43c0000de589005a1d0c07fc76ac0003fd31c0066cb2402c6b2403d6c01b03003fcc8d80019ab3900b242900e03c00657e003e663b9600000386792015438201fffd66cbc000038345720153496201dbf0032d41c0001ff6f00e5d58c05a11c807ce3c007d4ccf16000001a2cb980b1c4900ffd600fffe549cc051588c07fb67003fd2cb00072a8e602e6d2403c,0xfc80de0001ffc9a14c0525a08072300c20be4e000001b71e000e90b380001c4baa00cb1a900ff1c3001b0ac00385c7f00001bcb29009caa100fffd05bd80001a9249809b42900fff54e000677803c3675800006b0c8602b0e6403f9300c67db80001f7ce00621c00dcd214805d0e14807d06e001fe59dc000fa2bb1009c4a900fdb600ffebd0c000d5a5c804dd9480658c00fe13c0030ebe00066d30403128e403ea12d700000fff08ae6026cea403ff8530007ff52973013958201ff7a7f0000ff5802660000066f2a8028ed0403c,0x1fa416000ff7f80692ce602c86a403e89d30000fc14b7c0000378653016473201ffff61806530e6032e86403ff0601feb038f60000039835720156973201f1fe007ffdb380070f26803306a403fd4b007d03007de08d0059d64807fffc29d8001a314180b3ca900ffffb9e00e2558c04de58807fab018000ffa5b0019433a00c493200cd3006118b8b000000ce3c0072e76700000e61c8c04da50807fe6c03e5ec00fa3cc100bcc1900fefc0355c01fea930602c68a403c,0xffa3a59800001ff796003976830156283018196000c98d5b70000007ff9537620179845201fe90ac000ff32770001a9a4100ca3b100fffff24983012478301fe262580003f51c00fb21c100cb43900ff7bf8007f97e00de490c04d5a0807f7b14d6000001ff701800328953012795301fe43f000f9731eb00000346253018597201fe626003ffa61800e5508c062514807ffe219e000389253017942301ffee030007689e0e00000354372015796201f4df001f2b30086000000730c48028d30403c,0x7fd700ff91806691240290d2403fe4d801ccbc00363d625c0000019423980a2cc100fe9c035b806589b380000357324018247301ffe9270000fc95800fcb9b200ac4b100ffe93803eb28e602b30c403ebc01fff8a38c00037953820189647201fe6f0c000ff17d8c00019cc2100b2b9900fbb688c00003fd547300006b2e46032c8a403f1b00cef007f8727000379382017638201b3ac0037bbd80007e8697be000001a41a900bc2a100fabb3c0003fdc01b0d2c000365893018579301ffffe7806c8f060308a4603c,0x7eccb60003ee0d8003758066ad2402926c403fc9f52c00007ff7834620186475201ff45580035d78007fc293980a3b1180ff62c01f3547f000019324180c31c900ff9f2c0003ffc4dc00386724014675301ff5cc00f3770006e5ba6b000000d94e4806165c807fc5ff0003f7e6f0000fcb3c180ab23900fffae007dcdc007e0964c065590c07fb243000396e006e28c000de5588061518807caf007ffca8e0006b308c4030d2e8403fffea71f0000d4a50c0651d4807fc73800fff3806ae506028d26403c,0x7fffc6b0019a4a900b1c2900fff2c01feeb00c95d8c05a54c807fcf801f80c01f87392018397201e326000d7618001ffde1a4c056618807aac00d5025b98000001fecf00e509cc0525d8c07fb4a6f800001ffe54d20804e2550807faae00ff6db800648d06030a6e40367f001fffadfeec0000347983014592301f5d807ffdf3001c2cb200cc23180ff25c01ff93c00c9660c059254c07ffe7780327934016348201ffebf8003feb7006ae50602906a403c,0xff8c70033d80670d24030ed2403fc09801f410c001f5783620143765201ffee7f0000fbfc03f1248602ea6c403e4164f800003ff9cac100b241900fffe317cbe000001a3b4980c2a3900ffd398007fca9260000de194c060d64807fffcc7c0066ec8402c8e6403fdbe01fef800e491f70000070ed24030e72403fe6449c00007fe3f00365723016947201ff3a7be00003fd2198001c9bc2900b4aa1900fad92e0000fe5f5f0000392563018936201ffff3f60064c90603284a603c,0x1f8bf73e00000fab2658b00000037398520197645201fe9698003fcc1e001ba4c3100aa4b9900fffff9635420157843201fe8d803fd0ea3000072e68a402ec86a403b7806a7c5c0000ff2efe0006d2b0e40330e68403e453afbc000000ffe6930a402d0b26403fd07007beb000f8230006e8d2602eb30603ff85970003ae9b6000072e468028cb0403fffe0b1800365482017845201fffe852f0000327564019875301ff7cb0c0000f9a600d4601ba94180b413980fffec9f0006ea6c40306e8403c,0xe281bc0000f1f007dda14d08061659cc807ffffcc233900aca41900f9c807770000003ed6b0e000035896720186937201f877c001fffe3006d068e402c91264034]]) (by decide +kernel)

private def q64 : List Packet := ([0x46000010,0x46100010,0x46500010,0x46010010,0x46110010,0x46510010,0x46040010,0x46140010,0x46440010,0x46540010,0x46001010,0x46101010,0x46501010,0x46011010,0x46111010,0x46511010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v64 : Ready 2 q64 := playPackets_sound (bs := [[],[],[0x7fffe70ea80330c46031],[],[],[0x7fffe84ec602d1264031],[0x1faf600ff46f8006ca8e402f12c4031],[0x2b0e0007ff36980068eac602ec724031],[0x7fe700fff2af060248ea6031],[0x19f0037a7fae000006e26003afc01933c180bc29180fffdc01fe13b000dd490c05cd90807c4c70007c0918001bcc29809322980fffde7c00690b260272a8403fcb639600001fe6af000da55cc056108c07c75de0001a22c003ed12a602d30a40322e0072f7e4c00000fc39b000348273017589201f436980007ff76593016935201fff9713c000326834018934201ffe85801fc0870000359243016958201f4bbf0001ff8be00395842013954201f4b806fdc00ffb1f60006ae4c60268f2403c,0xcf00c2b1f600001ff6f00d50e5c805e194c806567e0003ffe2e00dd4c9006165c8069d6003d3807c7487000064b0e60306d2403ffffca19cc061ce4807d6b645800001ffde108c0559cc8076fbc000c4772b000007bb980032908c0001aba4980b21c900ff75807f85c006ad068028b26403ffffd58a0c05924c807fe4e5180000ffe6ed2403270c4037cc01e52c003e08e00325973018265301fcf807ff40e006528c6028eb2403b],[],[],[0x1f90600ffed2506032e846031],[],[],[0x7fffeb048602b0c46031]]) (by decide +kernel)

private def q65 : List Packet := ([0x46041010,0x46141010,0x46441010,0x46541010,0x46003010,0x46103010,0x46303010,0x46503010,0x46013010,0x46113010,0x46313010,0x46513010,0x46033010,0x46133010,0x46333010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v65 : Ready 2 q65 := playPackets_sound (bs := [[0xfebe01b42f0003ee90c602cb264031],[0x1f94600ffeb2e8602ec704031],[0x77cc01fff8f006b24c602e92a6031],[0x1ffffbb2c180a3c9180ffffaa300329653019465301ffff067001abcb180caa1180ffebc01ff9300d1588c0559cc807ffffba29180ca33900fff20c00c20dd9800001ba43180a3c9180ff82c01f40c01f54793019685201ffffee9246026f0c403ff82600e6830007124c60330e6403ffffd8de480655a08062918003fb3001ffcda5c8054e1c807c6dc007ef00fd1c03e48d2603092c603c,0xfd43007febac0036743520179584201fffff290c60326ce403ffe21c0007ff5e00da1c8c065214807ffffc9b1200c2b3980fffef38ce00001a2b4980b42b900fff17e003741a98000072c84602ce70403ffffe165880655d8807ffffba4b100a2b9900ffff6b30006b0ce602ceb2403fffe3b80376524013496201f91580071b600309180070f24602d128403b],[0x1fc7600ffe50ec603286e4031],[0x7471c4c0000187f003ee813e000006730e402c6e84031],[0x1ffecf803f2a70402e92c4031],[0xfca7c00651803eec48602cf046032cc01ffff7e00d09d4c059e50c07eeac007ff1cc01cb42980943a980fffff68954018467201ffffe652a802eb2c603ffffcdd148061e50807fffcd5208055d8c806033c000f80ec0007fc2300375482019473201ffa0169800003f03c00ebf006ceb06032b08403ffff2c01b9ac100b3c9900ffc4560007dee01f27563013659201fee4f000ffe8f12402b0e8403c,0x7ec2f8003f50c37c00000d59cd080519e0c807ffc600ffc7f70001ac11a00b4c3900fd15df00003febee001bc92980a3ab100d8601f60fb70000033d80648cc000e11948061650807ffffabc1180aca3100ff05c01ffff600392573019368201ff515600007d657c0006c70a8030d2a603fc205800188e00ff75624012856301ffd76c007f9b4c100b1cc100f919df000032fc01b01b000398573019426301f4b807ffec52e602aec8603b],[0x3b5e00fc2c03ee8b240326f04031],[0xffc3f0039ef6000652ac603086a4031],[0x3febb00c8b421c000006e8ac60272ec4031],[0x2bf000ca3801ffde08d005a610c06e67000e79801ffbf00e11a4c05921c807df4c007fdf6b000365743014589201d7e00eab9eb800001ffe54c9006518c806e47000e2cfc0007ff58673016584201ffc1fc0073bbbcc00000d519cc059208c07fbb470003fdd57ff000006a48e603250a603ffbe7003255b0001caa1180caa3100ff67807ff76524016984201f0437a6000007ff75283014537201ff13803ff3e01cb22980c4aa100ed1c007363000ffcf8072ec8602a8ce403c,0x3fffd1c035783620187395201ffffd9c01a43b1809aa3900ff51060007cec460001f65873014365201fffd803ff9b6001a4b2980b492980f9e3800ffeccc00e1924c05194c807d8dc007fff0f2c6032c84603f7700ffec93060308c64036f8075bad300000ff9f003f0c926032e90603593c001fffca41180c4b1180ff41b1c0001f47b001f94652013854201cde00fffef9c00685306032e90403b],[0x85d80036cf60007f5803a178006c8a4602692c4031],[0x7ffff24b0603128a4031],[0x7ec00f14ef8000189b800c8a8c00064d2e6028f2c6031]]) (by decide +kernel)

private def q66 : List Packet := ([0x46533010,0x46043010,0x46143010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v66 : Ready 2 q66 := playPackets_sound (bs := [[0xf1e8380003ffa943180cab2100ffefee0038215800072a6c402ea6c403fccb007ff57243014965201bdc03fff72e006c4e6802e912403ffffe4d50805a60c807ff11c018ce90600000e55e08051cd8807ffff9422980c932180fffff2547301758420195ac003ada5f00001ffe14a4c061d8c807fa99800ff758070b2c4032f0c403ffffd1d88c05d260807f92c007ff04e7800072aec402f0a8403c,0x1cae3700007f99b0038769520147935201fe63e003e7b00fb934980c9ab100fffff63524017268301fd16007ff3ae006cae8602c9124032bf001fec6e00367293014795201fed96003e8fed8000354263017836201ffff51806b2ce602b26c403fffec5600374923014976201fecf00ffeca52602b12c603ffffe6190c0615d8807fd1c03fc38c006c48e602ed24603b],[0x56fe000dc700685c00c1b07f00000650e86028730403fd65801ffd4e490062590c07d2e01fe6580392863013875201fee4c00f8ce00dc920c066158806936c000f1b163000007ff46593015739201ffff3bc01c492980cbc2100ffe22c00c08de0001a4ab900a3cb100ff5c7e0007fb3778000d49e4c060990c07ffff7e01a2cb180a4b9180ff68fbc0001fca0c001f28793012798301ffe76c000fd81fcb00000389573018645301bac03fff9a98006cb12402ce72403c,0xfffec300d25ce080551d8c807f87f003e453000fcc3a980b2c2180fbfa6b00003fcc2c0070e8460292ca403fe1601fe6b1240328d040350c0189b800fea0dec0000368953016837201fffa78ed80000d2158c0525c8c07ff7580681c00cda248055a1c807fc856000ff19c01b24a980b3a9180fffd0743e00001b3a4180cba2980c5d801fffdb2c00382634014659201fe1c78003f29803e48b06030d2a603b],[0x68180036d3dc0001ffdd4c9005658c807fc47003fc74c006c50a60312c8603ffffe5d18c066188c07ffffc4921809abc900e1601ffdc7000fc24a980bb24100ff1eac001f3458007d9c94c051948c07fff6300fcc231009cc2100ff92b001ffc951cc054a18c07f9c5e000ff34be0006af2c602f2a8403ffffe1d49005519cc07ff6780701e6580000353982013867201ffff0218006f30680284ae603c,0x1f9ae00ffeceb284026ed08403fc170069700ff86273018642301fffbe003ffee003eca8e60268ce403ffb53f8000d5248c04dd64807ffff94ba9809a2b900ffbf6007dad801f59634019675201fe5cf8003fef658001b493980b4b9180c73007d2077800003f9846000387324019734201fe23803da2c001d1d7b0000393654016274301fffff049260270ca403eee007270d700000ffe4b2e603086a403b]]) (by decide +kernel)

private def q67 : List Packet := ([0x46343010,0x46443010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v67 : Ready 2 q67 := playPackets_sound (bs := [[0x705c01ff9c2c000d1e60804e1d8807fffca67dc00000d25e0804d1e0807ffeb4e5d80000328793019425301f245cc0001f64e0068f0a602ed264034c7001b06f93000003ffa432980ab92180ffe5078003761c001a449180c3b2100ffe168e0003f5330001baa3180cc22980ffff96300373524018435201fffff05286028ae4603ffd8c03a5806ad30602c92e403ffffe25c900655d0807cfac007ff38600708ca402f0c6403c,0xff59e6e00001fea2e0034987620169784201ffffea492602eac8603ff337c0007d6630007d1964c059d60807fc5f003ff93ac980c313980ff40e007fd06e000d4a1cc05a550807da3b8001f18e007de114c064d90807c19801ffd1d7c00068e5060306b2403fffe0980389462014953201fb1b001ffda250c0651c8c0665803fdc58c00001ff1b00d15c8c061518807fffee4c006724a80328ae603b],[0x3c5f5980000ffeea906030ed2403fffe9380364593016957201f953abc00001ccc034b80704c6802d248603846007ff84e60007e49e0c056108c07a700fffdaf800334592015487201ff568c0001ffd5d18c04e618807ffffcaa3180abc2100ff756007ff86592013876201ffffead124028ed04031ca600063046ec00000c38f0007e28b0000e1e58c056518c07efc5ff000007f227b000070b2e60308ae40368ec001bc26000fff30ec4032a86403c,0x94e006558fb800003ffb29c3900ab449900fffff62793015938201ffe6f0069d96000324683018965301ffcf00ffbeac001b499200c9a2900f90600f9a600d5b533000006eb2c602ed12403f37f8003fde0067ec30000dca24c05a24c807fb7478000ff47fb0001a934180a933980ff67f001f17bc00194a3180c9c3100fffccb0068bc00d9e54805e194807f765e0001feef80072ca480252d0603fff76e006d28e402c6e8403b]]) (by decide +kernel)

private def q68 : List Packet := ([0x46543010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v68 : Ready 2 q68 := playPackets_sound (bs := [[0x38c700335c01fe5180395682016547201ffdaf0075980382753015496201fe496003ffcab1180ba9c100ff6d98007fba9f000367243014756201ffffee90a603308c403eaf9c000c5b0064308b80000368753015386201f25c01fffcaba180aba4100ffed658003682f0001cc31200a13c180fffff64953017985301ff4d030000ffec8ea602f0d2403fe96c007fcde00d0960c04de18807fcf7800ff49e0070e4a60328e6403c,0x173803140b300001f25660c00001ac39a00b4b9200c498018f43c7800000fff04b2602ea48603d7ec001d31d5c00003d4c01c895b000038962301478620193cc0032c56c0001ffc9960c065d4c807ff7ac01b9785e00000da0c9004a518c07f82600ff12f60006728ca40330ca8403fd430075bf8003990600072ca4602d084603532c001ffef1801b4a3900c1aa100fff17c00fb14a980aa39180fd6e00ffec6e00367924015847201f45d8e0000610600350f18000730a8602e72c403f5f00fff2ae68032ace403c,0x7fff9980730c460312e8403f0da3c0000ff0e3c001bb2a180ca31180fffff86793013489201f50c0194d800c13bb5c00000704c8602a6d2403ffffe15a480590e4807ffeb700fa3b1180b39a100ea1801b5c25e00000ffecae4802ce64803feb7007f3218001c9b1200ac23980fb1bc380000f96d970000348592014653201fcbc01f3b9c001bc31200caba100ff252180007feb9800e595cc055ce080663c00f9de00fbab003ee8b2403068c403c,0xe4227b800003ff9b24900c1b2100fffff8700353842018674201fcc9ce6000007e75b8001a9bb100aba1900fcf3003fff95283019386201ff9f00ffbb80728b0602c72e403c1807fff29c00cd589005d4a4c07fc8c03ffb922980cb1a100fffff85693016792301fecfc00e1f6001f28634016539201f6bd8007f88e00fcbac180c3a1180ffec037b807ff5843620186573201ffff22b8006ead2602e4d2603c,0x3fffe3e00e255c8059d50807fffc2438001a4b3900cbb2100fffff37524018943201a5c032eb600072ee0035ec01ca31b900cb2ba100f9ec03ffb8e00e4d58806118c807fc2c03e9c3e000358973012675301eb7800d76d8001abb0036648d800006c4b260272b0403ffa26001f85898000730ce602a6ce403fcc2b0007ff9746301576420199f0035477ec00001ffe494d005e254807ffe47bf0000c9160c05a514807fffcb3006c9304032e6c403c,0x1fa0530003ff625e0001a3129809bcc100f985800ff57eb0001c234980a44b980c3f801d8e0b80000fc7600e2490c04d524807ffe4b80374893016837201ff9b00ffe508c602d26a403ffffd1d648061950807fcde00ffec70a802eb0c603ffffc9920c059d14c07fffe1e508064e10806c8180031f297c00001ffdda14c054990c07f91bc003ffe1801cc22980bb2c900f8776000ffeb12e60308b2403c,0x7ffc6cc00348972018956201ffffe6b0c403308c403fe4601f031ffc00001a293180c2b4900e95c006a40c600003ffbc311809bb4900ff61807e8e003960d56000006ce92403126e403f73803e6b80363972016794201d4700335e6ac00001ffcd960805ce50807d150c7000007f95300352763014578201ffa700ff9600c83006d092a4030ace8403fdc6c007ff84563019854301985b0003a5807ff65283014853201ffffe50c86030e6a403c,0xfffe66c00d5098c0561d0807f985b0003fcd3f00070c8ae402aed06403e043c000f99f00369810e0000065308602b06e403ef9e60003ffadee000d261cc065d90807ffe21a67600000382673014365201ffffeb04e602acf0403d01c001ffe55801a923180a39c900ffff8af6000e1a4d0064dd0807ffec03ffb2c1a00bcc2980fd246d80000dbe01ade8c000379483016348201a530032fc01f1547000192c4980aa4c100f9dae000ffe4cf26030aec603c,0x1e4ec007c1b03b00000684d0602ad26403fff191600070d24602b084603ffffd4d90805a10c807ff5c03ff93c4980c22c980d2de001a840700003e6b73c0000d0a5cc05a5cc807ffe5180334792013786201fe9d6003f2b803eb28c603286a403fffecf00d95cc806610c806ab8031095fe000007c7ff21800001923b180a2b3900ffe8f001e1db0003158a600006ad30602cf08603fffe6580348793012568301ffffec52a602b304603c,0xfcf601ffe4d4900558dc807d237980001f55e007d255c804e15c807facf360000ff9ec01b229180a31c100ec6019585bb800000ff76253015436201ffffcf8070b24602e924603fc27801f5e4f0001f43682013648201ffffa0e006af0c602f28a40375807fa93800cc98c000692b0602c8a6403e387000ddf006117cc0000d525cc05da54807c630a3c000007fe3e00d89e0c05591c807fffca02e00019bc4900a9b2100fffd13000da9300069072e4030c72e403c,0xf00bf7c00000ef78018243000375692014378201f3378007fb04c00356324016475201fffe0c03e872a402b068403e04c00ffec8e4603290e403ff95e00d5ae001a1c3900ca41900e3b007ffee8c00d9ce48055e50807fbab003ff486001cab9200c2c9180ffe68c001ff0580346823016583201f9600db2c00665803c73580006f0a4602c8b24033bc018e443c00003f2f370000de2514804de190807fffee70064f30602e8ac603f14f000fffd806708a4028b26403c,0x38e8c003f4fe003bbc01c4b2180b41b900f92b4a3000003df807f9a43900c9b2900ff55d13000003c9c60007b980365873019657301b74e000fffda550c05521c807d7e58001fa2696e0000072ea68028f0c603ecfebd800003f25a78c00000d6618805d90c807fff25fc980000392673018739201ff1a3000ff1f84c0001c329a100c3a29900ff2978007fd2a1c000359683018569201fed9c00fad2e000fcb1c100b29b900f917003e7ff000fbb121809cb4100fb0be000ffef12a8028ae6403c,0x1cbf007fff30e680252f0603fff62b70001ac121809ca4100fffff86953012794301ffff21ec001aa43180abb4100ff06e007ff62354018762301adc038137e00006e78035b807270ac402d2ea6403fc1b801ffddb8000684f26032cb0603ffffe58a0c06519cc07f9aec003ffc2c9180c34a100ffd2e007ff59832016853201ffff5b806c8ea602708c403ffd936000d774c0006acf2603128e603c,0x7fa1803df560006357000dc9a0c062588c07fffc130066a904028b2c403fffee83000c9a50c064a10c07c7eae000187f0034be86e0000070d28e4030f2ac403ffffcda490061254807e7ddd80001ffe098d005a09cc07fffdcc95006618d007eee01ffe48c006cb12602f2a46031fe007fffafab80000728ae6030a86403fc55801f6180608600379463013948201f27acee000007ff76493017546201ffd53b0000ffe4cf0602c6b2403c,0x4df001d6438000fbb7003ea4ce602b2d0403ffffa980334865201794652019d7003dd8f300001ffde610c0519e4807fd1d4380000fff7806ca4e6028f06403fa42e0003ffaa13980bb22900ffe28b000c49801c3ca900c9ba900fffc9c509c000006e52c602ce90403ffff7180374983013975201de7800f76f0007ff75923014687201fcd807ff4e78006ce90602e8ac403cd806ca11ac00000ffe490e602eb26403e0c56ac00000ff5b47800066b04802c90e403c,0x3a92c00310e00778ee000375963019653201e6f003032c001ffca1d8c05ce54807fffc29c006f2c86028b0e403fc67007f87600d64c90059524c07f9db6000c3ce001d8d6000d18a4c05d4e0807fef730003fa9a598000037638420195843201fff80f003ec8704026f28403fff4ea8e000068cb0602b04e603eb43eac00000ff93782019435201fe7b3000fff2ea8403290640380c01ffff42683017594201ffff4b8064f126028c6a403c,0x7ffd3bf000363254019684201f9d78cc00001ffe114d8805e56108071860039a98007ed038f000006ed2a603092c403fe13ec0007f83ec60000e4994c04d660807ffe1d803ea850602c8e6403eb5ab0000ff24e0068b30603290c603ffe4f003dd9ca6000006ec4a8028ed26037ac01cd97e0000ff6780650ac8032c84603fff6b800cf601a43b180a3a9180fffff8954620179365201fe3dfc000d1c6001fef2d060248ca60305c01ce5800ffee48c60286d2403c,0x7fffe6ca4802cf04603e8b7b0000ffbb806cae4802926e403fff82fe8c00001a394980c12b980ffdf807f88e00de610c064d90807fd1c03ffbac1180ac34900ffe1858003f2b0e8402ca8e6403fc16dbc00007ff69534016534201ff4ec00ffb17001bb2a180bb12180fffc3f18001a42b980c329180ce4e001b37c003fd49d0c0650d4807d1bc73000007ff75693019783201ff8b803028c001fe50ce602f08c403c,0xf0e0032b6e23000001ffd965cc04d52080654f8003e9bc001fbc033f27800068b30e4032f086403ffff9b00e551cc04d9e4807ffe71e00398573015734201fe2ac00ff99807308a4027308403ffffe165cc049d50c07ffe4d6003f04a68024ad2603e4b803fff633000359673019582301ff8300fff018006e4b260328ea403fff8d807e6195c80516258807fbfc03ffac339809c2b900f9de00ffea9126032cb0603c,0x1fffde5194806159cc807fecdf0003ffa9cba100baa31900f8c670003edb3000e24d9c805e10d4807ebe01ffe58d5c8065194c807ffffbca1a900cb2c1900fa1e00d866001fead8c000e4de188059e150807fa57800ff1d18007086c4027308403fe01e001ff515c000c99d500649e0c07ff46f8007b7f78000358693015674301ffd807d489c0006904c6030a68403fffe28f000e561c805611c807f88e00ffeec8a60290a6403c,0x7fffe6e90ca402ad30e6403f2211300000ffe92b0c40292e6c403f870b0000fff2e70a402ad286403e43222c00000ffe6930c402ca8e64034]]) (by decide +kernel)

private def q69 : List Packet := ([0x46000110,0x46100110,0x46500110,0x46010110,0x46110110,0x46510110,0x46040110,0x46140110,0x46440110,0x46540110,0x46001110,0x46101110,0x46501110,0x46011110,0x46111110,0x46511110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v69 : Ready 2 q69 := playPackets_sound (bs := [[],[],[0x7fffe8f2c40306e84031],[],[],[0x1fd6600fff0a648030d2a6031],[0x7fffeeac4802d08a6031],[0x1fff5b803f12a4802b2d06031],[0x7fffec52e603250e6031],[0xffdfd800f32a780001c49920092b4180fd2d800fffc91a4c064dd4807f0b6300007efb801a932180c2b4900ff29800fff2af0603308e603ffffdd0e0804da14807fffce76001a33a980b212980fffff89463019487201fffa3d800e24dc806124c807ffffb2cc100cabc100fa3600fff0f286032ec4603ffffe5520c04d650807c148b80001d7c03eed04802a8f0403c,0x7fff2bc019a4ba900cab21900ffe81803eee006e850602924c603fcd5e001fe8380358472013894201d7e00d2f8019170039416300001c4b2180c9ab100ff126007f9de00e24c9004e11c807fc7fe000ffe6b048032c84603f1fcf80003e5180345923016852301ffffee508602a708403ff9eac00352934012496301ed3c003544c001fd3807e18950056188c07faae00ffe4d12602d286403b],[],[],[0x7ffff0e48602ed124031],[],[],[0x1e3601f4be00684d26030a4e6031]]) (by decide +kernel)

private def q70 : List Packet := ([0x46041110,0x46141110,0x46441110,0x46541110,0x46003110,0x46103110,0x46303110,0x46503110,0x46013110,0x46113110,0x46313110,0x46513110,0x46033110,0x46133110,0x46333110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v70 : Ready 2 q70 := playPackets_sound (bs := [[0x3a4e00ffec8a4602a8ec4031],[0x7fffeb2e68024ac68031],[0xe94c00ffeaf04602e9304031],[0x39ae00ffe86ec402c708403fffe90d2402ae90403ffffd14a4c04d914807ffffbb2c100bb42900fffff94753019465201fffcb5800d909cc059e54807ffffa924980a4c3100f9377c0003d698007e549cc05965c807ffffab94980aa1b100fce01e4c035ec01f68943014769201f7e00f43007ff65293019367201ffffe904a60312ea403c,0x7fffed290a402b0e864033d807fb00fff092a602f2d0403ffffdd520c060dd4806bd803fff78924015987301ffe53007d75800393472015396201fffff0d2a8030a8e403ffffd1d88c051d8c807fe7c03ffc2b4980c33a900e8f007ff3c0382973015674301ffffeb28e403092a403f00930000ffeec48602ed12403b],[0xfffe8ec460270c84031],[0xb700f6a160001c6c0341b8006eca4602b0ec4031],[0xa4e0036ea7c0001fe37600070e4a6030ea64031],[0xffffd925cc061e4c8079b00f08f0007ff86572014586201fe80360003fd1bf0006cf0a602ce48603c18072b7000fff24c680308ac403ff4e01fe75c00e151c8054e58807ced59c00007327000c81801ac3a180cab4100d67006b22580003fd9f006a50e6028d12403ffffca158c05e4d0807fffca5cd005cd24807ffff9ac39009b3a100faaf003fd17801f79582019367201ffffbb806b248602cea6403c,0x1fd6e00fff30ea84030f268403fc6c00ffe508a60268d0403fffeca46803248a603e48e003ffc129a00c29b100fffff57342017983201ffffeb2f06032cea403ff6de001f737001f84623016538201f532c001feb700e4dc90055d24807ca847c00007d700fac39180a1ac900e1601dd9b8000fff2b0c6032c90403ffb3c03eae4c802cf08603b],[0x7ff33000ff1ff2e00006a49060330ae6031],[0x7ffbdc03f0d2a602712a4031],[0x7fffeec506028ea46031],[0xa270018d29700003f09600368493014265301ffc97e001f53674016485201f2ab001fff9ac9200cb42900ff836007ff97582017834201ffef00ffe5306803072c403fd63e001ffca5a0c0565c8c07ffff9c34900b3c2100ffffbac032695301847530192d6000e9df8001ffe259cc05924c807f8c7e0001f1c1c001a32c980cb92180fffa700ff57863015673201f1598007ffe512c602b12e403c,0x3ffff9678520198764201fe0b803e496003f2c6a402912640391807ffaf807dda15006614d0060a3000fffe588d005d48d007ffffc2a3100c23a900ffd6c01fcd8064d2a602f128403ffffe580358693014639201ffffee7248030aec603f41c00ff885b0001a993200c4ba900ff59c01afbc00386324018742301f26bc001ef3003712e0006a724802f264803b],[0x293800c19801fee6d04032ec84031],[0x3fe50ec000e311c0006ceb260268ca4031],[0xfff3cd3e00006f24c60286b04031]]) (by decide +kernel)

private def q71 : List Packet := ([0x46533110,0x46043110,0x46143110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v71 : Ready 2 q71 := playPackets_sound (bs := [[0x1fffde114c055908c066af000d9b38001ffde158c059e54807dd1801f5d807fb429a00c942180ffff8ee00ca25cc0589d4c07fffc836001b942980ab4b900f9de00fffe1d4d00651d4807fff0e006e2600348723016498201cd600e85e001fe6df30000dd924c049258c07bb6003fff89524015749201ffffe50ec60328ea403e122dc0000fff28f06030ec8603f387b0000ffed290603250a603c,0x3fffb7c034936720178956201fffff0a92402e90c403ffffc9964c0590e4807e6f007ff011bc0001ca2c180c12b180ff4ac01ffe2548c0619d0807f8f007ff5db001b493980c39a900f0601dbc03ee20660000395324015628301f0f3e0007f7d8003c5f001b2c9180abc2100ffaa78007ff8259301593420193b003b336c0001ffd5920806515c807f888f80001a19c0039498006d0f2602cb08603b],[0x3ffff75623019845201f09cec0001ffda6090065920c07fffd195cc05d4e0807fac1c003206007fbab4180bb24900fffff65792015869201fffff2c6e402ae6c403fffe1fc00e519cc05ce24807ffffaa4398093c2180ffffaa139809c22900fffff48792019764201935e000e4f7cc00007ff75823015984201fffff0a8e602ed08403c,0x7e9e98003ffcb41b900c1a4a900fc6a6000f871c70000349263017942301f09e007ffe68ae402eb06403ffffd9d48c065148c07ffff93cc180bcaa180f87600d5ae001f64823017569201a2300362bc001fe7806f30a602ea48603fff0ec01b429200b44a980fffefab0006ecb0402a8c6403ffffd259cc0514d8807fcb9800fa4f003e924a602f08a403b],[0x617800ddde001aafc00385f001ca1b9009c3b100ffff09801f86924017452301fffff2cb04032b06403e69803ebdd78000357923013485201ffffe90ce602c68a403fff18e006b0c4802d0ea403ffffe5c98c05da14c07fff7380397283019568201ffff84962016984201feee9c000fb3c03fde0064a92602ed28603ffffed600394582018547201ffffec7248030ec4803c,0x3952e000fff30c6a4032b0c6403ffffcd61c804d658807ffffcac3100cb21900ffff4e1b80001a329180ba9a100fffff84923018753201ffff57423017863201ffffe652c802c72a403fc5b007e83801f28453013647201f1c580066b803e8f246032ca6403ffffe4a1cc0525a0807e9e30007ff6ff60006d064802d092603b]]) (by decide +kernel)

private def q72 : List Packet := ([0x46343110,0x46443110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v72 : Ready 2 q72 := playPackets_sound (bs := [[0x1e606001ffdca10c06258c807c6818001f375e0006c870402ad28403fffe3df000d61248061e54807f8f007c326001f87692015397201fff76f0007e495cc051618c07c55801fffb2c1a00b942180ffd0c01aec035ec019a2c900c9bc100fffff46892015397201fe87803e1e9c0001a4ab180bc4a900f8cb800ffe852a60270ac403ffffe61d0c049d90c07c97007ffed308602708e403c,0x1e6e001b3f003ff9cc000e11d588059e60c807ffffcc33900cc21900fffff9c0386792016857201ffffe492e602d2ea403efd8006fdc00ff9bc01a2b9180b244900fffff84793014765201fffff2ae4802ec8a603ffffd51a0c05914c807ff25c01c4e00d1e60c04925cc07ffffa32c900b429900e08c0071380335c01ff0c846028eb0403b],[0x84c00ebcc007ff38724018759301f07f001ffb2b000d8a54c06619c807ca8bc0007f9dbe0001a4c1180a4ab900fffcf00daf0068f2c60330c8403fcfae001bfc032875301697820199600fffd64a0c052618c07c7cc007ff27953013468201ffede019f7800e1590c061158806ef803c03d80007ff95682014785201ffff518066d124030b2c40322b800613ec000ffee48a6032ce6403e498007fff086a4030b26403c,0x3f2e00fffa8c00e4dd948062518c807ffefa600347823018375201e0c03cfb001c03c00385f001c3a2980a4bb100fffff64352019753201ffffe76006eb124026ad0403ff83c007eb4c007dd254c065a10807bf00fffe1d148065a0c807ece003b4bb0001ffe1d58c05cd648076f00e4056c00007f9322980ca2c100ffffb2c3900ca9b900ffe54c00e7f8c00072e48602ed26403b]]) (by decide +kernel)

private def q73 : List Packet := ([0x46543110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v73 : Ready 2 q73 := playPackets_sound (bs := [[0x7e7cb600007ff46953019745201ffff96723017349201806e000fffde150c05d908c07ffffaca3900a33a900fffebe01b242900cb1a100fffdb96001acc39009cc2100fffd9e01f64732017943201ffff46e006cb24802728e40371c01e7c03ed71800398273015637201ffd12f0007e59c8c05964c807ffe3b803ea4d2602f0ac603ea300ffea90c6028f0c403c,0xeceb000fd1e00fabc3200b932980d1fec0007cc170000faf006f53e000324573017539201f7cc01fff5c00ca1d8c049590c07fffd0e1c804e1d4807ff6ce0077e9c000ca1a4c059148c06ef803fff9386520154863201c396000d76019f7800c2d801c1bc900c3b2900fffff85793018756201ffffeeb2480290ea603fff9c7001a2b1180b439900fffff75263019573201ffffe6ea48032cea403c,0xfcef007d9650c05ce58807fd7c03fec3c006f2c48030a6c4032bf001c50760000f8ad800d9ca4c058d64807cf601f142c001f76324014573201fffff0ea46028a6e403fdb3801ffe5518804d518807ffffc31c900cb1c100f96efc0003ffac24900bac3100d6e01c2c03ffbab1200c13a180ff206007ff9382401845630181f00396360006eb7800356ec001f93624016958201ffffead124026c90403c,0x3ffe9601f75983017285301ffff2bc01ab21180b241900f89f003fef1801f29843014563201a8c03fff42783017453201ffffeb2c68024ea6803fd9e003fff78652013674201fed87000ffeb04e602a52c603fc3b007ff49762019754201ad9800ffe1cf000e25c8c0565cc807ff5e00fe8b00365943019654301fecfc00c70e0018af6000cd619c804da1d4807ffe5f803eec9240290c6403c,0x1ff9c030918006ce3800397862017834201f5c160007ff56392018497201ffd3001fba780068d3040328ea40343c01fe698039738520187963201b363000332360007abc00e9030006ad26402f306403ea8c00fffd6188c050d64807ffffbc2c900cb21900fa6f800fc4a70003f08ca60330a46034b8073cc00ff42583015764301f110c001fbb807fa9bc900acb3900d0f00633803ffb2cc180b932980f97006c27000ffead3060248ec603c,0x3fe2d803f2af0402ce86403fd9758001ffc9258c059d60807ffff94bb180b9ca900fff726003ed124802f2ca40322e0068d803f260079f00c99e0c058d6480669803c92f600007c47006cf0a60306ca403e5130c0000d30c0064180374953015974201ff1b00fffdc01bacb180b412180d9f0075f460003fa700fa4ac100b1a2900ff713001f8c3001f42573019675301ff6d803ffa3b2980bcaa100fff8e7000d24c0072a4e602d0a8603c,0x30c03b66007c97007e1a48c0660dc8079b00fffc77006a4ce6032b0e403ff88938000ca6c00652ca602528a603fa700fffd4da4805e190807fc23003ffae01bcc11809aca100ffffa4c3980bc29900ffffb23800cd5c9005961c807ff1c5e0007a3c70000dd920c055218c07ffffaa49b900a1c3b100fffff95263013649201b9b800cd42700007d4b38001c1cb900a31a900fffc80bc00068cf04028b2e403c,0xf877980003ffb2c2180c39c900ffffbbbc0037549620197586201fffff2a8c602d124603ffffe5914c0591cc806a300ffffcc23900cc29900c87b0006ad7000ffea92e602d128403e8ec780003ffc123980b39a900fffff84263015924301fffff286e403086c403a48c001886c60000fd28b8000d261cc0561d8c07fbf7003fe8e01b429180a1ca900ffe778034f6e0006ceb0602c8ae403c,0x1fe57800ff3ae006b12c602ca68403fe0d801f055c0019cc3900c233900fffff9657201698320184ec003fe47801a49a900cb39900dfe01f62c01f76923013765201d59300033ef001ffde614c059094c07cd4c007ff476820156482018ab003fff85492018467201b3c03fff26843014793201feb06003ffa4bc100ca43100ff22860007f93b00364923017682301ffffea84e6024e8a603c,0x3ffff87543014837201aec0373c01ffd1e0c805d90c807c3c6001fe27e003f270a40328ea403fffa3807e1c94c0651cc807ffffc133980c339180ffbb8066f7000e5618c04e518807fffd1e00395783014875201fffff24ac60304e8603ffff2dc00d1624c0594e4807ff4c007fb9e00d95cd0050dd480657f000fffe6108c04d9d4807e3db0007ffeecb064030ec86403c,0x7fdaec00652f000e55cd005a11c807ffc18079ca5c0000e5d8d005da50807ffffa294980b49a100c818018a3c003ffc323980a31c900ffc4f8007ff29743015783201ffffe912a4030d28403fff5c03a58068b0e402e92c403ffffe4d1c805e194807ffffa1ab900cc3a900fffcf17f000072e708402ce8a6403ffffc9254c05cda0807fb03003e65803ecb30402b30e403c,0xffde01ffe119cc06190c807ffffca34180acb4100ffe48e003fdd22480651d4807cc7801fff9ba9200c1a9200f8c26000ffeb2c680306ea40311c01fffc329180cb1a900fffff57634019543201ffffee68ca402b2c86403ffffe5a1c805195c807ffffb4ab900bc21900fd496e0000f943800e5920805d158807c8a8c0007ffe708e4028cea403c,0x1ffffa9cb900ca2b900fffc5ef0007e2514c065520807ffffac3b100b3c1900ff29b580007ff85473017896201b09c003ffa923980bac9900ffffa9cbb100c4bb1900fffff46273016987201f0ec01ffceb80194ab180a142980fffff38692014769201ffffeb28e602f12a403e67c00ff52634014879301ffffaff80068f124030c8a403c,0x1ffffbc23180b1c2100ff3b003fdca660001a943180cc12180ffffdb600cdd89004e5d8807ff6e2c001aa5d8000dda4e0804d65d0807fffd6d3000712ae40309264031fe007ef00c63801bef5c000339762016345201ffffe6ea480312c6403ffffde514c05194c807fe9c03ffa4ac180ab9b100ffff9f78001c9ab900a1ba900fffff26743016784201ffffea50c60308ea603c,0x1f058300007ff28693019642301ffffe8b12c40328eac403ffffe5cd880624d0807ffffc1b9200ab49900ff66060000fff2d0e60290a6403ffffdd4e4806611c807fff36000ffed284602ae6c40390600633efe0000301e007d64a0c05d648c077360031d3be00007f0f7f00006e4b2602708c403ffffd9e50c0524d8807fddc0352f001a8c0362534016947301ffffeaf06802d286403c,0x5b18003fb38039b9c001922c980c1ab100ff67c01f46382019837201ffff25964019486301fab6007fdacc003ee46c8032ac6403ffffe2514c05a114c07ffffcb1c3900cc1ab100d716001bdc03e9700d8a50c05921c807fffd9e019a34900a2cb100ffffcb23900b43a100fffff28543019876201f3d807fff06ce403128c403c7c01a186000ffeca4e6030ca6403c,0x7fffed30a4028cea403a5806465cc0000f2ec007d1e258805ce51480684c00c8478001ffe5960c05d14c807ffffb1c4900c3a3100f060199600f81b6c000368972018934201fffff08e46032eb0403e975c000f8907000374823013896201ffff4b8070692402f0c6403e93e70000fff2c4a602f2a8603ffffe24d5c805610dc807f88ae000fb27003f2b0c6028f264030fe007fff2c704032a8e403c,0xffffd5d24c06251cc07ffffc249180b2b9180ffdf806d1dc000f9ab4100bcb2900ffffe19c0036584301856230199600f17007ff39762018495201ffc19801ca53c00035783920153864201fffff0e0072ca4602b290403ffe8600dd601bac1180cba1900f81bf0003fd5a0d0065e14807ffffc39b200ba1a900fa3600fffd8924c05491cc07fbd600fd8c03f268c402ad06403c,0xe57803fd9f007e0a54c0499d4c07ffe3c01f5374620196483201f8d4c001ff13803e8b3060328c6403f25abe00003ec7c00e51a0c05491cc07ffffa33a9809b4a900fffff95673017839201ffc64f0006df00dd4c90065d60807f8e1c003706c001f64593013468201febb00ff00b001c2b1180b9ac100c7f801f28c01c467e0000e1a5d48065e14c80626e0038718007fba14180abc1180ffeb380354438000724c6802d28a603c,0x3ffeb7006b30ce4030b286403ffffd1e25480561e508065f8c000fffdcd1948065d50c806ab803fff9734820179345201ffff67c019aa43900b4a9b900fa922f00003ffbaa4b100b4b9a100ffffb3a9a00cb29900ffe1498003bdb2c0001c21c900c2c9900ff8d807ff57843018356201ffffed28e4030f2a403eef803ffbac0327983019256301ffffece8a602f2a8403c,0x3ffff954673201659743201fffff2ae7040330ac6403fffe238033549720153497201ffffee70a84032ad064034]]) (by decide +kernel)

private def q74 : List Packet := ([0x46000210,0x46100210,0x46200210,0x46500210,0x46010210,0x46110210,0x46210210,0x46510210,0x46020210,0x46120210,0x46220210,0x46520210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v74 : Ready 2 q74 := playPackets_sound (bs := [[0x4c00db5ad800018957000355f8006f24c6030d264031],[0x7fffe6b2c4030b264031],[0x5ec00c1b801aec03a85160000670ca4032ae64031],[0xff95e00fab4c100baa4100e6b00695803ffbb1aa00a9a3100ffeb7001ff5f00dda248051cd4807ffffab3c900bc2a100fffff62834015294301fe08e003ffa433980a34c100ffffb3300359763014975301f5b3001fffba2c180bc23100fffff95863013546201fffbac6000f9aa3900b1c2100f857c003fff8dc00342673015487201fe2e007ffd56006e870402e906403c,0x3ffff7394620147563201ffffdffc001ab3c98092bc180f8813af000003ffb4a9180bab4100f801c003ffab2c00326974019876201a3ac003e1b001ffd499cc066094c07ffee93040326ac403ffffca514c051d8c807ffffa434980943a180ffeb807ff87293012954301fef76003fbf00facb4100b39c100fc89800ffe84d2602d0ae403b],[0x7ff5f000ffeac6e4030ae84031],[0x7ffff0ae4602ae924031],[0x7f353000fff30ce60306ec4031],[0x3f01f001fe59d800379542014983201f40fc001d87800faca3180bb42900fee96000f43007fb3a9180bc1a900fffee30c0006e84a602cf28603ffffd5e1080558d0807faec03ffa2cc180cc1b100ffffdf09e0000dd224c0650e080746d80034df001feb0c460330e6403fd57801f3af80066b0e403286e403fffe73f000e5ca0c059d20807fff1812c0000dda248058d14807fff59803e92f040270ae403c,0x1ff0c7e000666176000034986320187563201fffff2e4c6028cf2403fcf0e001fe0f3000e0d18804e550807ffffb499200b3c4900ffffaaf00374592019436201f1b003ffff0af2402c930403eeb18003ffc3a2980c9b3900fffff34672013976201f1697ec00001ffd9e10c0515e4807ffea6d800375234018654201ff84c00ff5c18006c72a8028ace603b],[0x7fffe690e403086a4031],[0x7ffff284c602b2ce4031],[0x1ffe71cb80000686d240270ea4031],[0xfd29d600003f5f00fcba92009c24900faff060000fff36006924a60306ae403fee3007da0657000006ace680328e4603fdfe01fe4df800348563018345201ffdee01962ccc0000397634015374201fe3eb000e8e01c54360000d89e0c065890c06b700fffc3b006b24c6026eb0403ffffe5d48c058d24807fcc96000ff5d8066c8a4030c86403ec9f000fff2c8a6032e70403ffffe5d9080591cc807e700fffd9f006a506802d28a403c,0xf247d80003fad803f126c8402ce926403ffce01ffe4a1cc060e5c80634c00cdcc4c00007ff48293019485201fef5803ff5c00f94baa009b2c100ff5be000ffeb30c80292e6403ffffd24a0c065518c0603c00c5ef0007e9ae001a432980b243900fee600ffeceb2402b08c403fff79f5800064f12602f068403fc7bb0007dfe01f64892017435201feb3e003fcafc006eca8602c930403b]]) (by decide +kernel)

private def q75 : List Packet := ([0x46040210,0x46140210,0x46240210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v75 : Ready 2 q75 := playPackets_sound (bs := [[0x1fd2d800ca300668e00336924018375201f25c01ffc83006f264802ae8c4033df80062746000335b001d28b8000e1ce4805d21880609803ffff2d0860290e4603ffff897000e124c805d90c807fffe46019abb100b9b2100ff77c01fe12c00e4e090054a18c07fffd4924c0651d8807e671b3800001ffd6118c0615a4806b07000f477bc00007ff56892016753201fe57ab0000d09801ff2ec6802b0e8603e3ef8003f7f6003eed048026ea4803c,0x3dde00fffe1951c805a2514807ffe147a60000364973017648201fe6a6003ffb449900cc31900d34f0007e5803ffa3b1180b421180f8f630003e95803ec92460292a6403f11e6700000cd5801f94823018597201fffe85b000375392013764201ff86870000f8028c0003ecae4602b2d040313e0079300ffef24c602cb06403fffc7c01f68243017546201fffff24f06028ce6403b],[0x7f2ac00ffc7c01acb1180ba1a900ffa118007d8f801f98753017359201f142c001f12d5ec00001a3b4100ba43100fffff62583014935201ffffeb2c86032a90403fabc00fff250c802b08c403ff46e001ffe61d8c055cd0807fd5600ff88580072ea6802eac4803fff96bc600006f084602d0ae403fffe9700de610c0659cc807f815c003e582ab00000c9d90c056090c07f8e600ffeb08c602a8e6403c,0x13300fffe58e1480525a0c8072300c16fc000616c00c0ef0600001944b980baca100d2e01df02f00003ffa924180a432900fb243000316c01e68aac0000385362013854201fff92e00fa942180c33c900ca9801aee38000ffeb308602a70e403ec5df0000ff64583015697201f6f807d2e01bb2a180c29b100ffffcff00325643014635201ffffeae84602c690403fc278019c3003ece846030aec403b],[0x7ff6c00ffed0f24033068403fda7801f023c001c31c900c24a900ffed7001ffe11a4c051a60807caf007c0f801f85492017395201fde6007ff74fedc00001ca2b180bc49180ff9ac01fecb3800384963016548201feff00ff81e0068512602850c603f7700ffee70480312ac403fff3f9800706ec40268ca403ffffd4da080650d4807c49e001801ef00003fcf08580001b2c3980bcaa180cc9e001dd5800ffe68ac4028d2a403c,0xfc5d801ffe5915c804de194807fb030032930019b2c900ab9a100f9a600fffde518804da148060b98003ae1e0007ff97543015683201fffff2e8a6026e90403e4d6003ffb2bc980c3cb180ede01ff01803e8f046032a90403ffffdd098c065d58807ff3de000ffc9e0072e8a6032e8a403e453000ffe807800346583018562301ffffcd806708e40290c6403b]]) (by decide +kernel)

private def q76 : List Packet := ([0x46440210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v76 : Ready 2 q76 := playPackets_sound (bs := [[0x7d5e007ff48953014573201fe5f803ea1dcc0000da15cc05e588c06300c000f7cdec00007faf600e0a54c05961c80660c00c6c227000007ff67953019368201fffd6ac00376492018743201f1dc01fe7b00fb1a4900c2bb100ffa7f001ffd1498c04e51c807ffffcc32900c4b9900fffea7c00706d2402912a403e703000ffecf00cda1c8061650807f983003febe01a41c9009b2a100ffecef8003e7807270c4026d0a403c,0x351800e4725c00007ff3796420157493201ffffe8730402b0c8403176007ffe8b2e602c90e403e8bc00fffe10e4804de18807dd5df3000007f823800c91a4c04d5a0807faec03fc1f0e000194a3180b922980f80d8e0000d10c007c216f00000d5218c05e4d08065de00317bc001ffd5d18c061d64807fb1f003f6f00fbb12180cbab100fffff79352014973201ffffe87124026d28403b]]) (by decide +kernel)

private def q77 : List Packet := ([0x46540210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v77 : Ready 2 q77 := playPackets_sound (bs := [[0x1fa4cc003ffb249180ab4c100f9ecf0003eb59360000396872013846201f1e3ec3000001d79800e219e7000006ed30602ace4603fffe75c00e189cc061098c07fc6c03ffb22c900b3a2900fffff75493014678201ffff86453017468201ffff88e0072ca680312ce403ffffcd6608051d8c807c3b007ff26b001a9b4900c9c3900ff4d1e0007ff47382017685201eb600c12a4b800001a13003ba78006d3068028ae6403c,0x1d4d70007fbc31a00ba43100ffaf807fdd26000d09d8c054e58807fb69c003ffd2e00192ba180a1ab100ffffccc0375293012857301a8c036304f00001c93003c6458000712e4802f28a603fff2fcc001f7896520135964201ffffec512602708a403fff45d2e00006ea6c8030ac4603e95d8003fff86524014539201fffa1700359643015769201b7c037c0c001ffd6490c05658c807ff1cc01fef0b26026c90403c,0x3f33600659803d5970001aa43100ac3b100ff026c001ff7807e24dc80658d0806df00d2b007c473b9800001c3ac9809424980ff01d8000cbf007fbca9180c3c9900ff3d8d80007fe4eb8000dca18c0591e0807ffffb4a3900c3b2900ffffc1600da490c065218807fb7c03ffbac9a00a4bb100ff1dc01fcaf001f64372019583201b7600e62593800001ffe6090c059248c07f76c007ff53872014395201ff7af000ffd218006530c80284ae603c,0x3fd6c01fb2be0006b308602c4e8603e6b6003ffbc29200aa14180fffe57007d8de08051a14807fdef003858062ba6180000357843015936201ffffe8e4c602ec92403ff4e01ffda164c059d50c07f13801ffdbe01ca92180a32c900f9fb003fff92453018734201ffffe708a4030ea6403ffff2980375463014596201ffcf601b3c58000e4d914805cd610807c7cc007ff6eb8006e692402730e403c,0x1ffffcc3b180c9b2100e8e01ef8e000ffe50b2603128a603ecfc00fdae6000d9520c04d9d4807ffffa41bb100a4ba9900f8d66000fffd6190c059610807ffa5c003fdd5801c942180acbc100ff3eb001a60e000e60a980001a2cb180c31c900f947003fff39562017483201b7c034c44fe000007e10b0006ae5260292ca603e20e003ff9ae00e1254c04dd20807fb1600ffe8d30402c870403ffa17c003b72d80006e90c602c8e4603c,0x7fd700ff002d80006a8526024eca603fffc26007d661c804d91c807ffff9e01b3c9200b94a180fabece0000fff0ea4602e8c6403356007ff0878007e619cc065490c07e0ee60001ec430003758072ce8402e8c6403ffffe5c98c05e108c06df00e4e0d80001c95800c19c006d0e48030ce6403fc4dc007ff94672015963201ff438c000ebfb2cb980c49a100ffffd7c03572630183942019ae00c3378001f03e0070c926028a52603c,0x14b0063ef42e000003f4d3000e1da4c064d9c807fffc77006eb126026d12403fcef007fa4f00326483016374201ff05803fdfe01b2ba180a2c9180ff82cc00182600ff62473013856201c77800e9601ffde188c061e58807ffffb14a180b3a4900ffce70003ff942c980c329900fffff4837520176943201ff5cc00caf00684e00384953015673201fe2d803f20e00327983015867201ffffed0b260252d0603c,0x2c601faa9c0003ffba44900b9aa100fffff4758620153784201fff5f000ff18d8006f306802512c603fbcc00ffacc01b2b92009c32100d506001dfc38000fff284a602cf08403fff77b5800070c8a4033086403fdbb007ff65293015683201ff826003ffa93c98092c3980fb3f003ffbc00cba0700007308c602d2a8403fff6b470001f68492015748201d1e00d3f35b000007faec0324693012896301fe84c00ffe4b08602af30403c,0xffffe5518805618c807d6e00376f001ffc9224c056190807c6dc007ff84592016457201ffcf601f54273014857201ddc0346c01fb24b8e000006924e6024f0a603ffff333000d8a60c04d1d8807fd1d58000ff9960068d306032a9060326fc001cbd460000ff12c00389453018653201fee66003ffc292180cbc1180fffff62593015493201f30d8007caef2bc00000652b0602d24a6038580694ac700000ffaf8072a6c40308e6403c,0x78e1c00191e6000fb1c4900a1c2900ffff8e0b000372543016589201ff47803f5178003ea6d240270ce403feab007d1b801f97563019684201ffffed28e40292e6403fff10d4e00006e86c402f08a403fff57260007c9158c058e50807ffffc9ac100a9cb900fdbe3c0003fdae00334692014975201f69e007defd8001c23c980b3ac900fb97003fcfc00ff29583018745201ffffef2ad04028c72e403c,0x1ffffb29c100b39a900faa3c9c00003e2e007bb7000e0994c05d60c807ffffcbb2900cb22900f7e0184f003fcd3006f264802d2ea6038fbc001d0730003ffabcc100abc9900ffe30e003eb0ce402a7084032fc01859cbc00003ffa144980c9c2100fa1dc003ff83dc00372893017596201fffff286c40330a64031c30018edac0003e643d800034586720183567201ffff9e30019b2b900bac3100f98c007d8b000ffe52ae602c692403c,0x3d9b003ff83ed8000d61d8804dd18807ff5d8061c16e0000347862018754201f906007ff737001c9c3100ba9a100d1ef00068e3000fbd600fbaa4180944a180f86f0e0000fa63800da094c0615cc807ffed76003f06ce40270c8403ffae018e6b00036f980070c4e60308a4603ffffd6521880659d14807ffe91d91c00000d261cc050a1cc07ffe886003ee6904032c6a403ff9ffc003a4f5c0001aba4180a4b1900ffe62600391806f08a4028ce6403c,0x7fffef30a4032f0a40311c01bf4d8000de9700062b7800348623015836201f817001fefa6003eb2f04029270403fd4601fe807800374853017452301f298c00197ec00346e006c708402f086403edf00fff54180038945620169453201fffff30e4802a8f0403e7f6003bb807e5cc900609a4c07f7730007ffe8b12403308e403ee38037b807f856e000de19500559c9007ff340c001ff2730000375423016375201ffff31e006f2a4803308a403c,0x74f7001ffcd67780001c22c900bc4a100ffffde01f86953019624301ff5cc00d59e001f94273015867201ffffec6b084032a906403fe700fffdd8c9005610c807fa37003f4b00fbca3100c9ba900fffefec007e561880661cc8061fc00ffa0dc001b4c1a00b412980ff826f0001fe3d600364325018732401feea82b00000ff2fc01ba99200bb12180ffffaa300336824018692301fe1d803fff700670a48029072403c,0x7ffff2f0c602730e403ff0601ffe54dd88050e558807dd8e60001ffc9590c0655e0807f2f007fb89800fb24b980a4b4100fffff72463018725301f5c03fffe8ae46028f26403fd65e001ffe1648c05259c807ffe8fc6000378534016385201fe17e003ffcac2180b1cc100ff3278007fff048e6030f24603f47001e49ff600000e41801c666000e49d4c052558807c3cb0007ff50c003e8eb240312a6403c,0x63e00f411700007f82e00d9e48c05e18c807f917003ff9c3c9009bac100f8c27c7000003fd95801b12b980b24b900fffe23801f65972015694201ffffecb04802d052603ffffd9661c805a1d4c807da0f0007718032b38006b2d06030f28603e80d8003ffc932980c4ab900ffc7e007d89b6f000006d25060250c8603ff17007d3600353472019483201ffffece92602712c403fc14c006264c000c13c0070e8c602af12403c,0x1faae00ffacc01b24298094a2980fffffaab8000e0d1d480618e50807f28e001ffda1cd005d160807fa0e00fabfc00398473016954301b91c0030aa58e000007ff46873019785301fd70032ef1b00001ffcde60804da14807fdde00ffed2906032a90603f57cd3800003e49bc000c9a1cc05e114c07c3c3f80001b3e00de90eb000006c53060324ac603ffdbc034a48b00001a33c2900c9bc2100ffbc03fff87293015246301ff0bc00ffed0468026d04803c,0x704c01ffe8fc006a8d06030c86403e54c00fffe6098c0590dc807ffffc2ca180b423900fffc456001f95783018945201ff4b6003ff3d70006caf0603248a603e8bc00fffa7001acc3a100b4a29900ffffc1600e11a4805e518807fffe5803eea6c4026ca8403ecf5e5800003ffce0194329809b3c100fff8c01f863001c393180b229180ffffd1e00e1ce48065a0c807e85801fe52a6802852c603c,0x1fbd3f0003ffa3141809ac3100f835a380000fff2c70e403126a8403feb7007fdde00d5258c065160807bf00efab0007ff68952019763201acdc003112c9800007edc00d1d38001c2bc900c49a900d8601e6af0003ff9242980a9bb100fffff64372017465201ffff01e006ad2e6026ca8403ed7803fd9666e00001acc3900abcb100fffff3897620195734201fff88df000369782019876201fb7d2d800007cfbc0064b2e60290ae403c,0xffffe6195c80518dd4807ffe5ec00d1d6588065d20c807ffce060007e14d1880651a0c807f985800ffecf12840292ac6403f6ae003eb3970000d5e258805a560c807d700e3d6001ffce195c8056118c806f86003a393b6000007ff28463015364201fe24c00ffafc01cb21180acba100fff0b00f9ac3900bac9900ffff88918000d5d890064d14806727c000f131ec00007ff76523019546201ccb00371c01f85806e52c80330a4603c,0x3ffff685794201768534201ffff75806c68ae402870ac40313e00681fc000ffe6a92c402eb26c403fe35e001f4b8072f0ac4032ca684034]]) (by decide +kernel)

private def q78 : List Packet := ([0x46001210,0x46101210,0x46201210,0x46501210,0x46011210,0x46111210,0x46211210,0x46511210,0x46021210,0x46121210,0x46221210,0x46521210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v78 : Ready 2 q78 := playPackets_sound (bs := [[0xfff747f9800006a730402692a4031],[0x7fffe90ec60326c84031],[0x3ffd88c006eb0c602a6f24031],[0x3f1c1c001fc9807e5949004de14807ffffcb13980cab4100faec03fcf00c2198001cc23100bb49900dfe01c85e000fff2c50602ea8c603ffffce610805e60c807c13007cf601d713000378392015987201fd600ffe04d800339482019487201f51ae0007ff82563018765301fecf00ffcf806f1248032b0c403ff852c003276006ca72402f26c403ffffe1d48c0659e0807ee3007ffef246802f2c8403c,0xe380377617c00001f7e00f682fc0000672c8a402f0b28403fdd830007d09d7e000019ca2900bcb1900fa0df8000ff55c01a342980a3b1180fff3807fc0600e15a4806518c807ffe27ab700000dca150065148c07ffff9244980bc12180ffead6003f8e70001b2c9a00abc9180fffff45982016874201fffff0b286030ca8403fc0ae001fe74ac000dd8a4c04e59c806b3803b9c180006a58039b180072a4680328b0403b],[0x7fffe6b248028d124031],[0x1fadc03ffcb006e6a480249306031],[0x7ffbac03ec4b06032c4e6031],[0x1ffe51466c00000c9520c059214807fffde5c006ead26031286403ffffe4e1500611e4807f8b600ff6ce006c50e6024d08603fd7601ffd50a4c061cd0807dfe01ffb5e6000335724018954301ffff656006ed24602af26403ffffe4de08052594807ffe3f9c7c00000d1e08c066158806e938003a1a6000667c00ef3eb8000194b1a00cc3a180ff7a830001f80c01f98253019746201ff7a3000ffa8e0064d286030ec8403c,0x1f55801ffc970072e8ac4030ae6c403fffcf807c959cc055e10c07ffe881e000338972013486201ffff39672018346201ffff10a60006cf0680312a86033f6007fa02bc000378254018793201ffff00dc001a1bb1009bc2900fb51800ff85807cda090061e48c07ffffa42c900c9ba100ff17bc001ff95b800346973018275301fffd1c03f0d28602ca72403b],[0x1fff01803e92ac402f0864031],[0x7fffee90a60312486031],[0x1f81f6000ff518066d04802e7304031],[0x1fffd8b0068d1240328ae403ffffd4e60804e61c807f024d80001cd1c003a9ee00064b12602f052603e29a2dc00000d43007c2cc000d50a4c0519e0c07fdb74c0003ffa2b4100c1cb900ffe7807fdbc0342983015843201febb00f8141c000395724016945201c33c00377c01f6df001bac9180acbb100ff1c9b80007fccb00368234016279301fe2d803fd7b006ac8e402692a403e0bc980003e169c000de18d0065950c0607c00f1ad700006dbe0036ca77800006e4b2602c8f2403c,0x3fe74c60003725cf000019cb2b900cbb21900fb1600c32f0007ef00ff75863017624301fe5f803ffcb12a00bca1180ff82c01f0ad4700001b2c9180c2b9180ffd25c001fb18078300e4a10c0661c8c07fef2e000ffed290602d04a603ff2bc007faa2e000dd524c0651d4c07fc1d3e0000ff9c035b807124c602ce70403ffffd2594c065490c07ffff93b2180c1b2900e6d6001f25800ffe6eca802b28e603b]]) (by decide +kernel)

private def q79 : List Packet := ([0x46041210,0x46141210,0x46241210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v79 : Ready 2 q79 := playPackets_sound (bs := [[0x30c03fff518070cb26026c8e403ffff3300dc924c04a5d8c07ffffaa3c180c3b4900ff4e79c0001f56b001bcb1200bcaa100fd6a7b00003fdd601ac31200b4a3900fffff5428301628730188b003a4fef800007ff59283016379201f40539e00000707980034577d80000648ca60324a8603fc73006727000cbf300066912403072c403ffffe9c00d225cc0558dc807fb00ca7b0007ff96573012875301fe075c000ffef2d0602508e603c,0x7fb9803ffbc22b100caa39900da7e0018a07700003ffb3a92009a34900fffff78593015948301f35d8007fc71e000fc23b100b3a2900cc1801aae3180000fff2ac4802e4b0603ffffe61c8c051da4807fcd801dc9800fb1c1200a34c180ffc5f001ffed6003675930178652019a3800fb16001ffdd188c055d0c807fcc0c003ffb4a9180a3c1900fffd35dc00064ed0602eb28603b],[0x1ffffc3a3180bc21900ff2bc01a5600d126c0006ca72403286c403fe27007fbb7800e189d00521a4807ffffcba9a00c1cb100fffff82763019765201d2c03ef9803c42b78000064f26802f28a403ffa3007ff43682018795201f41b980007fbac0362753013657201fff943800c9660c056520c07ffc3003ff0601a32c1009bc3100ffff9ec0332754015486301e0c03ffff2c90602b12c403c,0x3fe5c01ffcdd6188059214c807ffffcb14180a343980fffff76492013968201ff7807fc71e000fb3a9200a39c900fffff65243014378201fffd0bc00395862018593201f0fe007f95e00e521cc055e60806eb00d011530000073d803bbba98000068a70402b26c403fe18c007f9ffc00327583019782301f80c01fd6c01bba92600000e61c9005d224807ff5c03fc3830006f072402730c403b],[0xe59803ffdd3800e5d20c059650c07d0fc007fa26c003e52f06032a50603e3a45300000ffc9e980000da5e0c065d20807e53007ffe68ca402b286403fdbf801fe2b06000386293014763201ffffec9124030ea64036f806a8560003e231800346583019356201dbc03ffff3064802ac72403758065fbc000fff28f0402b30e403fd81c007ff46293016478201ffdad801db0cc000374692015937201feb83000fff092a40290ea403c,0x3ffff6798320198763201ffffb18072ed04032ca6403ff94600f94bb180c34a100c3f70007026f3800003feab00728ea6026aec403eaf4e0003ae6007d4e5880565d0807f871800fff304e802d0e8403fffed780396583013746201fe13c00ff4b8072850602b2c4603efab000f76c0066eb960000392473012684301fffff2b0860268ae403fffaea5e00006eac8402d0a8403b]]) (by decide +kernel)

private def q80 : List Packet := ([0x46441210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v80 : Ready 2 q80 := playPackets_sound (bs := [[0x1fe6f003ee5c00f9234180bb1a900ff13e380007fd909c0000650e8602b28c403fca1c007e893cc0000652ec6030ae6403fd6e01f906007d1d58c061d18807fecb6000fad458000fc92a180acba100ff1be60007edb007d59c8c059660807f97e00ffea530602d306403ffd730007db2fab000006a870402ca86403eba6e0003ffc314980bb2c100fffff76943014857201ffffae380064d0a602a6d2403fff129980006c52a602d2e6403c,0x13f001cafb0003d3e006778b98000039536720175396201f6306000750f000fc493980a34a980fffff35982019345201fff8ee00c9524c060924c07ff2f60073c600367293014572301fffd2c03eaf246028cb0403feb6f0007fd6e00da520805d520807ffffc3b1200b1a2900ffff9d700329654015263401fff7e01aac89e00000e5a150055d24807f9f7800ff746006d0724026cf0403b]]) (by decide +kernel)

private def q81 : List Packet := ([0x46541210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v81 : Ready 2 q81 := playPackets_sound (bs := [[0x7188f0001ff3300d57801b124980c232900ffd31c001fe10d800386473015784201f7d045c00001ffe515cc065ce0807fc19580001ffe11d4805a0d0807d05ac0007cbd1c700000712c4602ec6a403fff99807d64e0805158c807ffe94c00fbcc21809cba900ffff9e01f92753015974201f5a2dec00001ba3003bd0c700001ac93180c31c900ffff9a3800d961cc05d648c06cdb000cc61980001fec7c00d9e60c059608c07e1c78001d3dc0033a12e000068b2e402c906403c,0x17b003fff51806a8f2603250e603e2d760003e83d800348293017492301fff953003e4f2a602cb0e403ffffe1d648055a50807ffffa2b1180bac4900ebe01e5cf8000ff7ee006b068c4032e6ca403f7b3000fff2c90602ad0e603fde007fff2c46802a90e603fccdc007fe0b98000da5c8c050e14807ffff931aa00cb41a00fbf006551ac0000c7ac007993ec0000e589cc061258807cd870007fff0cf24028af0403c,0x70fe007ff79854013465201ffff7007fa4bc180cb9a100f8fac003e2fe0031cc01cb19200acb3900ff54600639803fd5e58c05da54807ffedd80338542019473201ff213c000fe6e98000d5890c05d660807e5930007ffaf806ad0680248ec603e1358003fd86019c29200cbac180fcf658000ff89c0194bc180c932980ffe01b8003eac6e4032d08403fd4601f01f001f62754015346201fffff2e8c602d248603c,0x3fffb02e600001cba9a00aa13980e18f000731c98000327d80065d9ff00000e6114c05da10807fc1b003e66c00fb1bc100cba2900f8defc0003fcd25480611d4807fffe6601a44b100a49a900eb370006b705600003fdefb00066ce840308a6403ffd8b0007fbfc0346893017589301ffffe68d2402acf0403fd700ff93260007d1624805d258807ff93003ffa4b39809ab4900fffff4679520175384201f19c01f6bc01fcd806b128602acf2403c,0xff9d9800c5f3cc000070c92402690c403fee070007c276001f249730164753019ec03fff85e006ae90402a8ec403f77c8e00003e810d6000034983720148695201fff913d8000dda490051658807faf3800ff35600648d0602ca7240340c01fe5b3460000363524014563201f67807ffee84a60272ae403edb3000ffef476000397653016457201858c0031ca60007ff39752019654201ff8300ffe8f2a4033068403fffead0860330ac403c,0x1fffd9c8d006148d007fed801ffe0e5c806259c807fffa5c3c0000d9c8d0051da4807fbe4c003fd8b006c4ea8024f28603f3d803f99800660dc000de610c04da10807fffcf601ba49180bc29180fffff92573016437201ffe700f8f63000334752014673201fffff30ae60330c6403fe503c0007ffc8c00372954016478201f956007cb138001a492980bc9b100fbed98000ffecb0e6024a8c603c,0x3fe12c00fb142180ca1a900ffffb414980a2c3100fffd8b007d26188061d14807ff549e00067a04580000325643019637201fb8c01fe4ae003e6ec48028b06403e81c00fcd9b000395463017534201f30d8007ff65742013574201ff24c00c7f801acf6000e5d90c051e0c807fea30032c36000692e6a402cb086403fffe72998000385924018924301e19c003bf61ec0000194d800c90873800001943b180ac1a100fff978030acf5800006d0a4602b0c6403c,0x1ffeb18e000345283019682301fffa0700365837201735942019a600ddd9c600001fe2ec00ce15c805964c807d0edfb800001dff800ef26580001ac4a180b1a4900f90a6000ff0218007dd164c065d50c07f851800fff0f800712486026930403fedbc007ff64573013576201c3bc003ccf3600007f844e000da548c06590c807c77007ffed2e4602e8a4603ffffdd1a0c06164c807fffd67006cf12402930c40333e007ffecea4802ac50603c,0x367003a84f0001fec300da5e0c052258c07d733c0007ff68293014736201ffff41c019cb2100aa49900ffd37001ffe60c9004da60807fe48fc0003fea7c006ea48602b28c403df80702e003fd4b00704ce6026eb2403ffffc9e50c05a15c807c9e30f000007ff97324013489201ff8ee003fc83006c490602f0ca603f31cb0000ff9338006ea9040312ac403ffffe5158c05a5cc807fd13800cf601ff2a50602d2ae403c,0x3f637001ecafb0000387234017942301ff4918003f5f8033bc019ab9200bb1c100ff75d8007fcd1e000d9254804da10806578036a560007fd7c0389542015834201ffad803ff6700650ae602a6ce403ffb1f003aee006acf0602d092403ffffd8a24c062590807ff5fec00184058000dce14805224c807ff9600ff3eb001b14a980a9c4900ff653001febce00367492015894201fffff092c60306a8403a8e0060f7000fff12c6a40312ae6403c,0x5f800c15c780001a4e00ff95823016437201ffff3ae0072e84602e6b2403ffffd61c8c064e14807fccb003ffa413980c323900fffff48623018653201fe57803ff2601a4b4100ac1a100ffead8007fbd600dda24c05e590c06693000ea631c00007ff695720183762018c3800d57801ffd9164c052614c07ffffa9cbb100a41ba900ca30074b00ff723800652ea6028b30403c6b0019a3e000fff12c6802af30603c,0xe49c00fff4700d591c806514c807fc1dc003ffc4a39809bb2100fc2155e00000ffbff001c23b180cabb100f8d71e600000fff28b06027290403e9700fffe5094c0515e0807ffffca2c180ab21900ffffd153f00000726a8402e926403ffc9b003176600068ac6e402ae92c403ffffe165cc061e54c07fe6ee000ff2df8006f28a6026ed2403e4678003ffcc2a100ab49900ede01b3c03ff58c0067092402eb08403c,0xe238039bc01fe1e7c000dd218c04dda4807f917003d2b001b0014e00000d09d8c0595cc807fc9de000ffed2e86030d2a403fdfac007fa9600d4da4805d8d4807dad801fd16007c9258c064d9c807ffe51c00fc31aa100a3ca9900fefe8c0003ffa44b980a32c900f97b2d600000f947003ec8a4602b072403e8ab15800003f8300fc4ab9809cc3900ff0938007f45801f46873015926301acb003405d80007ff56943018394201fe008e0003febf0070d2a6030e6a403c,0xffffe1094c0595248075e6003f8db0001ffca11cc066150807c49f00078b8035906fc00001b9ca100c33a100c06700070aa9800033c7001a3de000dd50e0805160dc807ffffcbac1009a43100ffff0c0b600001ac24980b3a2900fffe136001f25843019638201ffffeb2ce402d2e8403ffd79c00305e3b8000072ac4802730c403e23803ffb3f00373604214356021fbf6007e7b6001c2b3980c923980ffd86006f09c000c037f000072c4a602ac8e403c,0x1fba3003fc26d5c00007072c402ad06403fc13c007cd7007ce619c8054da50807ffffab4c100a2b1900c416001f67800fe4c03ea90e60308ec403fe6f007fc2b360000e1490c05d648c07c74c60001ffedc00c9194c0661cc80636e0037854d800007ff6b800c95d8c05e248c07c130062d803fd65f8001a2941809a2c900fffc0b2b80001c1a9200c2ba180ff0c18007ff98253017294301f35d2f00001ffd5d89005e550c07f99b800ffbee006c52e6028d26403c,0x76949e00007ff83764018927301932f000313a0c0001fe90e4602e6ca403f6f00fffa980369734013874201ffdcf801948b30000392563017945201fa2bb0001fe1bca9c00000d25e0c0551d8c07c53ef80001fa43001f3569720157896201ffffb8c019b49200c3a9900fac2fd80000ff0a7001ba14980a39c900fffda1f8001b449200ba44980de7e001fff9b3c900bc31900ffbb807ff63924016594201ff608e0003ef3e003f2ea4802b2c8603c,0x3e637fc00003fe6830006ace46032ae4603ffff018038463720149735201fd3800cb939d800001f1838006b0ce602f2a8603e207e0003ffc31aa00cba2980fffff84573018925301d01800e6c6001ffd14e480658d4807ffffb399200a3cc100ffe73cc000c49801bab49809c4a100ff5ec01fedf5c000d4a50c055a60807fff66c00fa1bc3100bc322900fffff73624013965201fffff04b26028a4e603c,0x15a600334c0700001b7600e2fc0066f284030ac8403d2b001be1800edf8019d5cd80000e1258c061d14807fff98a6000354263018493201ffffc98072ad0602ac92403fffe1d80348763017659201fec829c0000ff9a380066f0ca402f0ca8403ffffd6588c05e188c071b00c49760001ffca618c04e5d4807fba3003ffb5c007290e602926a403fd43007c49801f39562018936201a3d800c9d165800001ffdd920c051d4c806a6d8003fedbc00684ca6028a6e403c,0x3a00d8000feb600cd5248065d4c807ffffcbc1b100bcaa1900f80778000ff5d806caf2402b086403fddbc007face00d6618c04a194c07f87600ffeead2402d0b2403fdfe01ffc9600386573012754301d7c03f1d803fdeb007306c402ce6a403fa9803ffc72c00365723016849201ff6f00ffeed0a402f128403e8959b800003fe2559c805a24d4807fffcb3006d304602930e4034b80706d7c0000ffead246030c72403c,0xfced70007ff4697320184573201fa3807ff031ac00019cab3900c2a1b100db8b00065acc000fdf1f8000d24de0804da61c807eb14b00007ff7493820145367201905800e4b4cb000007fbdcc0034769320179683201f0896600007f437780001cac239009c3a2900fffff92463019638201ffff62873019537201fe4b803ff94a2980a34c100fffff74963015948201f1f9c001ff22600324893013568201ffff3af80072c8e40286ac403c,0x69c03ffdb600e158e5080551da0c807fb1600ffed2e8a402d2b06403fff62c01f7964520183645201f047001ffcd70070872e403306ca4034]]) (by decide +kernel)

private def q82 : List Packet := ([0x46002210,0x46102210,0x46202210,0x46502210,0x46012210,0x46112210,0x46212210,0x46512210,0x46022210,0x46122210,0x46222210,0x46522210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v82 : Ready 2 q82 := playPackets_sound (bs := [[0x728f8007f37f0006ec92402c72e4031],[0x7fffecf3060286b24031],[0x3f6af001947003d3cd1800007052a8028f126031],[0x7156007fc03960000e0c950061964807ff0b6007bde30000d59c9005d948c07c1aec0007ff82643019583201febadb80003ffbc49200c2b9200fffff75423013465201ffffae00194b3980b9ac100fffff4f800e25c900515d8c07ffffa923980c3b2100ffcc5c001ffd90a4c05da60c07ffc1106c00001bb41200aba4100fffff86593018275301ffff61980068cae602eb08403c,0xfdc9801ff7ec00cde250804da150807fc55b0003fc13006e8a4602cf26403fd07007fd7e00dcd18805920c806e5c00c500cb000007ff58473019384201ff6ab000faef003ee8d0602d1286035c2e000796f000fe3d8c000392763019658201c9d800c4b6001f62c01f97463016874201e22c003218b0001febb00d9248c052194806bb00e0e34b800001ff9b00dd588c05a0e4807f9d2cc0003ffc33c980b94a980fc9e9f80000ffeb2c4602ea8c403b],[0x1df3801f244f260000064ed2602ad084031],[0x1fa1e00ff22e0064ad26032cea4031],[0x3380330d0e00007eb7b0006d2e4802d0526031],[0x3ffff89724012756301ffff04c019ab39009aca100fff8c01fd86007dd260c059d20807f2f0073c60030bf580006f2ac60290b2403ff3601f287001f98273017654201ffd67007d0c5b00000e19d4c0595d0c07fbfc03ffa42b180b4a3900fff3807fb3e00d21d880624d0807ffffa942180ba49900f99c9eb800000fff308c602f2c46034b80755803f42c00f9433980ca3a980ff296b0001e9b800ef04700006ea724030e6c403c,0x8e3000d7af8001f726000fd0c006a8f30402d1286403fcd5e001fb4e007dd948c05ce58807fadc03fec601a134980c2a3180ffffb9f00363824017869301aae00ffe48e003ead24802d30e403ffff1b00e1588c060da4807f84f003ffb499200acb3980faa3003fdd650c04dd58807e846001feb0e6000376493014789201ce0e000feef800eab006528e6028d064035de00658a25800003fc372f7000006b0648030ace403b],[0x7fffe72ae402b30c4031],[0x8c8c0018076000ffeec5260272c84031],[0x7ffccc03ee512602f0864031],[0xee83000ffe70a4802d128603fd526001ffe4958c065590c07ffffc293980ac1b100fffffd600e5d188051a54807d8b007f92e00fac3a180b4ba100e6ff00073fc00ffed0b2602a90e403fffe8e1e000362854019826301ffffe930a6032b08403ffffdd0d4804d9d0807deb53f000006a8c00ebf160001a9b4900c4a2900fffff52873015378201fffff0a52602c92a603c,0x3c2f003ffac24b1009baca100fe3007d0487c00000ff4600fcbb4180caa3980fcf3003fd57e001f6982301853720189cc003f3b52e000007c5a56000192cc180b1ca100ffe9700c9b58001ca34180c14a180ff34c01a5c03339b0001c1b4900cc22900ffffbbe00e0d24805e4d8807ffffa4339809b4c100fffde007cec00ee7e9c00007128a60306ea403fff4b806ad046030a8e403b18c001b0f2f600000fff12e86032c48603b]]) (by decide +kernel)

private def q83 : List Packet := ([0x46042210,0x46142210,0x46242210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v83 : Ready 2 q83 := playPackets_sound (bs := [[0xffffda5d0c051e18807ffffa33c100a31c100ff3f6007ff96852016934201ffffbf8c001a4ab180a9cb100ffff963f000328563017396201fccafc0001fe3b80328593014652301ffffe708a402ad26403ffd85800dffe73000006a9306032ad0603ffffe6148c05158c807ffffb2b9a009b49200fddc03ffdce00e5194c05cda4807ffdb003fc41c006a52860306b2403c,0x3a1417c000031d78007ed60038375420165893201ffccb006da0ef00000e1ca4c051e4c807ff44f0000640c00fe9db7800001b2a4180a492980ffff9ff003286430149723018ff0036fe007e1c8570000068a4e60290e6403fd3dc007ff69273014963201ff5f00fb0c03eb12c403092a403fff601ffca254c05da60807ffaac01c346000d8a14c04d650807ff3560072092700000da15c8055a0c807e18c007cffac000730ec6027128403b],[0xf077000c170072300e11948059cd4807e84c0c00007d33c00712e4602af28403ffffe552080651d8807ffe03c00d4de08050e14807ce151e00001f21d9c0001cb13980c24a980ff90260006b2c00c9524c0521d4807ffe303000d4a0d004d518807fab5800ffee506802e6a4803ffffda09cc061d94c07ffff4e01a14c180a1c4900cb300637870000ff91806e4b2602f12a603e21c00ffed04e6030a84603c,0x1ffffc1cb2900c2339900ffffc4b3980b421900fff29803c7f3fc00001cc239009cba100ffe8bc00dc898001b429200bc49900ffffb7b800da5e0c04a258c07ffffca93180c4ba180fa93b00039c9e0007d215c80655cc807ffec03ffa43c980ca14180ffffb3c0329863017658201ff1bf000ff3ae0064ace602d12a603ffa4f003f9180070ce8602cb24603b],[0x1ffff932a180b42a100fffff89423013586201ffffe70ea40326a8403e5b830000fff0f286028f26403fd29801f836007ce250805224c807ffb8c01fa672e00000d9e490049a54c07fbac03fdd830006cf26802c8a6403d4c01f87c003811c001a7d6ec0000352483013579201f421f700001feb380358492015478201ffffeeb24802c6e8403ffffe55a080521d4807f8b600fff2ac68026b28403c,0x1760039df058000077700c7be0019b44a100ca2b1900fff3806eb00d921c805a5d48067b00fa3d800f2fd8001b2bc900c4b2900f9f06000fa26c00329483016374201ff267000ffb56c001ca13980ca33900f27801ff13803f2ca84032e68403ffabec003fe0d8900659e0807ffffc93c180b214180fff78c00f850e600001a43c900c29a100fffc4f0001fb6c01f76423014698201f658f0001b0c03ea52c602e86a403b]]) (by decide +kernel)

private def q84 : List Packet := ([0x46442210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v84 : Ready 2 q84 := playPackets_sound (bs := [[0x3b3e00ffe8780397524016289301eb600e1601fbdc003a7c5e00006ac70402b2ce4033dee0006f8bb0000fff0e4a6030c6a403ffffc9160c0625c8c07ebf007f95e00e259cc055a48c07ffdbaf80000e3b0073c1a380000379462013846201ffd4d60003ff94b3980c24a980fff8afc000f1f0ac00007284c6032eb0403fd6cc007ff78943018356201fe16c00fff2850602850a603ffeb007ff57863012974301ffebe01ff2a50603286a403c,0x1fa5d38000ff09380068d12a4030e6ca403ee087f800003f1c98c0000d9610c06615c807dd35300007c4f801f94672019863201f525e300001f56b70001c3931809ac3100ff4d3c001ffd8960c064d20807c48bd5c000007ff79643019754201ffc6c00ff91e00692ce602728e40399807ffb1ac0019fb00353942018943201fe4ec00fff2a84602708c403e24c00ff248f0001c12c980c92c180fcb007ffee72c402a8ec403b]]) (by decide +kernel)

private def q85 : List Packet := ([0x46542210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v85 : Ready 2 q85 := playPackets_sound (bs := [[0x1fc22b60000fe70c003f08ae60272d0403fd135c0007e85801f48652018364201f2df8007cd26001b214980ab1c900c7cc007339180003feab006852a602c68a403fa180377c01ff2ed800346873014736201fe15f000ffec90a603286e403ffffd491cc05e54c807ff7f807fac11a00b4c1200fffff65234014785301fea898003febb801ab49180c4a9180c0f8019df2300003ffbb24180aa39180fffdf0af00006c5086026f12403c,0x7fffe4cea802e70a403fff2ebb0001c1c9200b943180ff1bb001ff139800347253019862301fa118007ff6af001b922980bac4900fffff83642017693201f07af0001ffd618d08056190c807c6dc007ffe8ec460292d0403fc43801ffc95e4c061d50c07fb65800fff2a8c4032f08403fedf801ffd19e48052594807ff79e00698e00375264013962401f3d806aae003ff03df000072eac602ea48603c,0xeb2270000ff62943015793201f0b6007f9d7c003ed0b24032c90403ff2601ffd5a60805d960807cef007fe4c0389253013487201ffff95600650ea602e8b0403ed5c00fffc780338492018596201fecf803ffa2c3100c339900f9a9800ffeb3046032c6a403ffffe5a0c8059d4c807f84fbc0003edbe003eb0ec602ea6c40376e007a8c00ffecb2e60326d0403fa5c00fe7c03cf8070c64802530c603c,0x8d806ed1ff00000cd30060980374253018264301ffffed052602cb12403fff35c01f24583017354201f7d3001feabc00c9260c04d15c807ffffac31200c1b2900ff46ac001fe7b00ca55cc059d60807fa4cc003e75c00fac49180b4ac100ffe1e3000f9015e00001ba4a900b3c9900ffff88e00d24a0c059d50807fc5070003fefd801bc11a00a14c180ff71c01ffd9e4d4805195cc807f9136000fc3fc003eb052602cb26403c,0xfdb2580003ffcb23980c21a900ff202c001ff11c00e09e4c051cd8807fffc56f00072a6c4028d26403fe12c007ff3659720168973201ffff59c01a4ac100c3b1900fbac03edec30000dd4c9004951cc0603c00fff8300e1c8d0065d58c07ff9c03f2e6003ed2e8602f248603e176003ffbc129809c33900ff1dc01ff12a6802f264803e73b000ffecf0a60330c6403fffe8d046026d0e403c,0xff97007d7803e096300001ab9c100c39b100fffff46753014763201ffdee019d7460000d9d50806618c807eb7007ff6bc01aa43900b3c9900fcde00fffe6108c056118807fff947c000e560900618c9007fd713c0003ffc3cb100bc22900ff3d807e95f300006a912602cb28403fff80c01f84572016974201fffd23de0000d9610c0560dc8069580300569b000001fe8380374963019643201f5d807fff0ace402b06c403c,0x3cf0033b618000702e00311be00072e4a6026c90403fe28ec0007f8d298000c9624c050e58807f9ec03fdd601cc3a100cc39900ffad7780007dd601f37642017934201c6c038f6007ff47593016795201f06670001c230033bc63c00001c3b2980bc12980ffff944b980c3b1180d8ac007a7cb700000ffed28e6032c7040371c01f850b00003ff9cc23100b9b42900fffd27ce0001942b980ac9b100ffd0c01ff77f000d8d608059d20807f913d8000f99f00364e006b250603270e403c,0x1c0f00072158003ffb439180b44a900f9b0e000f85c006e38037853620187436201ffffe6e90402690c403ffffc9d18c05da50807fff4b00fc33a180b24c100ff95c01ffae3000d51a4c055da4807e6165c00007fab5800d5d24805651880720c00e653700007ec2c007de588c04e5d0807ff2870019f16000e4e090059624807fa0798000ff3c0385692015378201fe5c6003ffba44980b3a4180f9331cd800000ffe8d30602a92e603c,0xe556003ffb43a900a4b2900ffff8061c000396783014892301ff156c000ffb8c019a43100ba1b100fffbf00d24c007048e6032e4c603998061f95300000ffeac6e402f30c403fff38cc00191bb200a93a180fffff29634013645201f28f3c00019ad800c0880e00001bab1180cb1a900fffff56472018493201fef9c00ff1e78006d0a860312ca403fa47000ffe6d248030a48603ef5803fc70c006ac72402ed2a403c,0x7f50c00ff93e6000672e48030c68403fd20b0007f852c00396483018495301ff3b803ff5aa180000374563014987201fea0cc000ffe512a60292a6403d860070292e00003adc01af600e55e0c059ce4807ff1c58006552e000374683015893201fff9da98000ca158c05915c807fc378001ffcd9c9004d5e4807face00ffe92ce602d304603ffa3f00071b6003c999e0000728e4603126a403fedb007ff96743013485201ff598039dc01ff290ac402d0ae6403c,0x1ffffab11a00ab49200fffe860037f807046a80312e8403fd7601ffdd4a0c06558c807fee600ffed2b060272a8403f6e0079eb800395b8007740c000dd158c04e5d0807ffec03fc97006a8f26024c90603e0a18003fff75492014756201f84c9600007ff85934018473201ffff51806eca8603270e403361c00189fe000ffe8ac70402ac90e403ffcb007fef5e000d8d14804e190807cc7c007fff0c52602ad2e403c,0x1fdaac003ffa2bb180ab1a100fffff97634014635201ffffeca9260268ec40325c0182438000e360186a78000d5e49004a114c07d13000dfe01f9600c9793e00001932c180a2cb100fff3300fad38c00006e52c602d290403ff92db000381b30001c24b180c293180ffc4b37800007fe83d8000e5d8e080615e58807ffffbab1200ab9b100ff9c7001ff6f00d2194c05520c807faec034f7001934170000356482018345201ffffe530680312ac403c,0x1ff09df0001902e000dd8c90064d18807caa2dc00007fa5300345673019863201ff256003eff00fbcb2180cc22900ff83cf0001ffdc01cc1b2009243980fff8c01ffd95e48065158807ffffcc2b3900a3b49900fffff69472017683201fffb4f003ed04e602a924603ffffd64e0805da50807a6b000fff3d803e912c602e730403fefb801f9dc01f79283017846301ffffee930402b2c6403c,0x1ff03e0061eee000367892015497201f3558600007fa81800dd649005e608c07fdde00e8e01892bf0000337482014793201ffffed268e40308eca403c458006d9bdf00000fff2cb0402d126403e526003cbc019116980000e1d8d005d51880720e0033aed80007ff58293014786301fffd3801f97afe00000e1c8d00549e0c07e83801ffc9258c04e11c807fffed3801cac3980b942980f983e000ffcafb0000334682018764201ffffeb3046032ec4603c,0x1ffebb00facb21809b43900f90600fffe50d5880525d94807edb007f85d800facb2180a4ba900fffff49762018754201ffffe48ec602f0a4603fff0af70001cb92980a41c900ffe065800355def8000072b06802b04e603ffffd9d48c05e124807dcf007ffea92e602ae70403fa69f800036f807e18c000d5218c04e1a48077dc00c5a53f000007f84b00327583018927301fe68b000ffeb290602730a403c,0xfffe7ec00d95e0c05ce50806598032cc60007ff36952013785201ff6f00fff2c50602912e403ffffe189d006558d007f4e01db3003f2b001c13c980b4ac100ffe0b9800367809800006a90ec402730a8403ffffe49e0c054e60807fb93800fddc03e48b06030872403fffeb25c000e259cc04a250c071b6003df807ff45792018534201ff96f000e8e01cab9200ab4a180cf0e0019b94c0003fd1cc007052a60330e4603c,0xffffd15d8c050994c07fae5e000fff3600726a8e4026d2ea4030fe007e7b5700000d77801f43572019784201bdc03fff67806a4c8602c728403fc868e00003f623b700000d8a54c061d18807fccb003fe4601b24c100cc3a100ff637001e7234600000c9520c066094c07fa5c03fc9bb00068c70402ca70403fd4cc007ff69583018467301febd803fa09a98000035734620147563201ffe5b801f384bc0000386453013698201ffdfe01fecf28602a8d2403c,0x7f0f8380003fc51c60001ac23900acb1900ffff01f8001cc23180c9a3100df0c007f466b00000fdbcd8000d8a60c0515d88062878003fff36924018569301fffff2ae4803092e403ee7803fff4937620169453201b89800cfac007fa93800dd9648060dd08063b803c552bc00001d7e00ff39482019536201f2318be000006e3360003298c001b49b900c21b900fffff89624017846301f0282700001f9d0c001aa4b900c239900f88b003f73803e4ea6802e68c403c,0x74d58007ff64273018625301ffffe70ae8402c8b26403c2d8006727580003ffba93180cb3c100fffff56473013758201f17ef800072ce003af3001bb22980ca43900ffffabc3180cc2a100ff6622700001ffde248c05a4e0807ffffc3b2900b4a2900fffcb844b000006708a402f306403f9300ffe8224c0000e5915c806151cc807fe59800ffeae92602c708403f1d803f5f803e4f30602e8ac403c,0x3ffff4783520169874201ffff9486720138647201fe63c00fa0600ce5d188059e250807fd2170003fc27801a31ac100a4b39900ffff92f800de4e188064e1d0807ff77c01ddf2380000ce55d8805e1650807ffffc22c900bcb4100fffff79653019765201f7b807ff69573015843201f0398007de6c0600001c2b4900b4c2900fffd800ffe34c00de560c064e18807dccc0070858003e904c6026d0e403c,0x1d6e01fffabcb42100caa341900fffff9653720165493201fbc03e04c00ff8697520156874201ffffeca92e402f08ca4034]]) (by decide +kernel)

private def q86 : List Packet := ([0x46003210,0x46103210,0x46203210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v86 : Ready 2 q86 := playPackets_sound (bs := [[0xfff02b001f57492017695201f08e2ec00001f60980068f2a60324ca603ffffca5a0c049160c07d3fc007e3601a657980000da114805258c807ffffb3c4900cac3900f27801f1c6000ffef2d0602f06a403fff97730001a3ac180ac49900fff92e003dbbd80006eb2c6032e8c403e1418003ff3601b932980c3cb100ff0a38007d65801a4b9180a429180fffff57924017968301f172700018cb800ffec6f2402b2e6403c,0x1f8ad800faf600fcaa1b100aa3b1900f98d6000ff139b0000389632018453201f04c01fe46f000d225cc04dd20807fffd03006ce70402f086403836007f6b000ff5b8070b246028b2e403fe5cc007f90600d6610c058e5c807ffffbb42180a2c4900fffff645920193852019ec038fc3c0001ffd5e24c05a14c807ff546007ca5d0c059d48c07f851800ffbb80708e460272ce403b],[0xff950e000fbcfc0006af248028f0c603ffffd8e1c8059d4c807ffe66c00faa3c180a4b3900fffff85273019843201883800c83007ca3007dc990c058e14807cfae001fe2f600373482017356201ff78c00ffbb806cea48028cf2603fffebb600386973013497201fffcee00d5188c065214807ff3c03f26d600038625301649720187ee000fffe25d0c05cd24807fffc5b00712a860270d2403c,0x9380377a780007f2601f8395420158963201fea5e003fc7f801c9ab900b3c9900f932cc0003e6b803fec01c134980c34a100ffff8e600d1da0806551c807fd02c003f4700cef006ead26031284603f29803fff73892019768201fffb07a180000ca24d005a520807fd1c03ffc9ab100c31a900fffe27bb80001939aa00c4a2900fffff74562017395201ffffa5806852a602708a403b],[0x3ffff67493016924301ff0cf000d7601871800e5a10c050e24807f3cf60001f0878007dd194c0559c8c07fffd2b0066ca4802cb2e60357600730ae0003f9d6003ed270402c68a40393b001df7c003f2cd60003e850c60290a6403ff3ec000ddf0065f80324793012698301ffe0e300079f76000353924016487201ffffae6000d619c8055d90807d33c007ff72863013495201fff4c001fee380374693015498201ffff49e006e506802cae4803c,0xfc7803ffd6e00e60d5c80619e4c807e47801fffc324900c9a3900ff91807cef007c99d4c061a54807ffffc233900a339900cace001aa9800fbfc03e90ec402e8c6403ffffce5148061e50807fa9600ff444600068d04602b2f0403fe36c007fa0600d21d8c0624d0807fbac03e496003ed0a4602b2ce403fe7b007ff96873014796301ffffef30a602d28a403b]]) (by decide +kernel)

private def q87 : List Packet := ([0x46303210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v87 : Ready 2 q87 := playPackets_sound (bs := [[0x72d21ac00001f55030001b4a9200acbc180fb60ce0000ffeb0d24032aec403fffd1f001f65324017846201fbc0323f30001b47800f93cc18093b4180fffcf68cc0000652ae60268d0403fee46001fcd807e48d50054a50c07b98030bb8007cc7dec0000684ce6030a84603e9658003ffc22c980b294980fffcbe3e000193b4180c9b2100ff906007fb7c0389634015673201ffffe8cf0402a68e403c9807ffec4b0602b0d2403c,0xfe53007c9d801be600d5e51880625d94807fe8600f9ec0e0000e2514c05a494c07ff5ee000fffc4e0006c92a402d086403ffffd61a4806159c807cd1f8f800001f3df001ab1a100aa39900fe9f003f4b00ff75293016584301fe95803ffac12180a29c100dd8700064dd56000030ec01965bd80000d095cc0564d8807c8a6001e5e00ea18019ca3900cb42900fffff569730138642019ec0328f800724c00c5ee7c00006c4ea6028a6e403b]]) (by decide +kernel)

private def q88 : List Packet := ([0x46503210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v88 : Ready 2 q88 := playPackets_sound (bs := [[0x3ffff62583015496201f0b6007ffe92ea402f0c6403ffffc9914c0520d4807dc14fe00001ffd64e08061d94807fffe95c0072d06802ac8e403ffffe14e480624dc807ffffed6001c234900acb2100ffff92c21809a32900fffff98534015829301fffca284c0000352793013846201fff9f1130000372963016395201ffad803fff4c0068eb240286d0403c,0xffb00ffe6646000327853014836201fffb00ff82130001cc29a00a329900fffff53942016473201983003fffed2ea6028d06403ffffd4da0804e550807e73e001ffda50e0805921d4807dd2dd7000007ff87943019576201bdc03ffdbc03eeac480272a8403fd8f6001f16c01f56472019375201fe090c000ffe8af0602c52e603fbb4cc0000ffe92ec602f2c6403fd73c0061dd80037e82e0000728ac403068a403c,0x7fd1b801c7600d5d89004a19cc07fa85c003ecac00f9344980c2c9900fffff48973015478201fffdbc0349863016743201ffe18c000fff86006b28c602e8a4603fc09801ffd1e48c0615cc807ffef97000d19e0c050a1cc07d103c0007ff42893014359201ff0b00fff0b2e6028b2e403ec34cc0000ffeb08e6030c8e603e04c00fffe15a4c062588c07fffd57006eb304028eca403c,0xfff10e75b000001c3a9a00a2cb980fffd8601f65324016395201fffa1c007399ae0000386792019684201fbe130001ffd1d64c055a50807e71e001fff92b2180cab2100d77801b7d70003f4cbf0000c9920c04de58807e53007ffaac01ab4c180a33c100f9f7800ffeac64802b0c6403ffffe164d005e54d0071b6003d093300001f2bf001b214180b424900ca30064b803e2fe0035389620159483201ffffe4f28602e92a403c,0xec71f80003ffb49a900b449900ff1818007feee6000e2549005a1d4807ffffa43c980aba1180fffff7935620194736201fe867000ff42e006730480272e4803ffffd2618c064dd8807ffffac9c100ab1c100ffcec003e60b9700000dd8e48065d20807e6601ffe5194c0590d4807fffcd700730648024ca8603eeead80003ffcb3a980cc32980f99918000ffa0e006692c4028b0c403c,0x5e7001ee5c3c00003fdfdb0006d290602712e403bc600769c00ffecf12402f068403ffe46001ffdd248c06559080613c00c5653b800001ffe2518c061d48c07fffd88c0068ad04030ce8403ff576001ffd4a58c05d218807ffffb2c4900c29b900fc7b00369e007e1f801f539820197842018f3c00351807ff76452016583201ffffe8c4a6030c6a403fffe4be00324653016589201ffffec84e6030b2c403c,0x1ec601ffc1c70006ce724026b0e40304f001d6d7c0003c5c01cc8f000342683015489201ffffe912a40286ea403fffe32470000dd164c05cd94807f8cbe000ff523e000670e48026b0c4033fe0078300f8edce0000de4d48065d90806f9803752c001813003aab800686ec402ce86403f24c00ff623001f98653016783201ffffe712ac402f268a40357dc00199f003fd5d801b9b49009ca3900fffff86953019673201ffffe6ed2402d270403c,0x3b5ec003ffbc34900c4bb100ffffca2b3900b44ba900fffff69583014369201fffff0cb240268b0403fdfe01c03c00385806d0f2402cf08403ff6038001be600ff35792016793201f2e657c00001a3600fb4c1180cac1900f3e018987e0000ff3d8072a5060270b2403fff20c0007ff72593017485201ffff226e000690b24028a6e403fc97007ed53f000072ae6802d0a8603fba78003f2f3000d6cc0064ed0602f0a4603c,0xffffd4a58c052494c07ff83580063db30000e0d49005d4a0c07fcdce000ff0d22600006d30a402b0c84032cd800752f70000ffecf04802cb2e60309600759f000f38c007aeb000d5cc9004d25c807ffbc03ffab241009b4a900fc9d55e00000fd8e4c000345273015674201f1e4fc7000001fa3807ca164c04e610807ffffb1ac100a41b900fffff65723016893201fe21c00f964df0000358293017965201ffffe704a80328d0403c,0x3f67f001ffda15cc04a550c07eb8c4c00006ea7c000e8b37c0000652f0602ca86403fc13007f8b1730000354832019843201fcf7e0007ffe8e70402a70c403ff69e001ffd18a4c061d0c807fffdd58900660d4807fca7003fd6516c00006f05260328d0603ffa8c033c4df000019bc9200a44b900ffffbac0385923015946201ffffec50a602a6d2403ffffe0e5480591cc807f86c00762c00faaab000072d06e40308e6a403c,0x1f849c003db60064ac86028d0460324b001abcf0003ffc3a9200ac23100e0b0075a1d80003eb19cc0000de258c05cda0807ff7e00ff72e00692f0602f250603fff01f001c14b180b2b9900fff2c01ffd1ce08060dd8807e72c007ff96453015482301f367980007e02f8001923498092cb180ea830006df00ffe92c4602ce90403ffff8300d9e51480625cd0807ffde600616ec000e1950c064d50807f971800ffdf806528c60328ec403c,0x7fffee50a60270ac403fff428c001f96523018796201ffdb580035bb8006c2b8c0000d2098c04e11c807f8a2c003e30e003e6eb0402c8b0403e4ea2300000ffa580650c680312e4803fff8786000726d040326ca403ffffd61890055d0c807ff2a60075b8033684720149765201ffff55e006d24e6028f0a403fe6601fc9807e619c805920c807ffffac49180a339180ffeb38031da7b6000006b0c4802e90c403c,0xffff4780329453015978201ffd700ff19c01ab4a180b44b900fffff65982013576201ffffe8a4e6030d2a603ff9a600f923c980a14b980fffce5a148061964c807ffd0f0019ec0345983017895301ff2c01febb00fbb49200ac24900fffff49673017369201fff8ce00fb44b9809c23100ced18001fb1b0003d0c01b6d4ec0000385973013498201ffffeea5260268ac403c,0x26b0007ad803ffca9b100b422900fffc94260001c92b180bb4a100fffd03801f72943014937201f6ec01f3b93600006b2c8e4028ed06403e9700ffef0924032e6a403ffbac03fc9224c05e1a4807fa39800ffc8c003645230147352018ee00fffeb4c006ec526026d2e403f186c000ff257001fb86000ca254c056520807e9fc007ffe3c01c233900cc3a900fffff45872013976201ffffe52906027290403c,0x1ffe736d8000382563015479201fffa0497000033658720179836201ff3206e00003feace180001cbab1009b2a100f9a9800ffe90ac603126a40394cc001fffce01a4b2980b9b4900ffff01f58000193a4980b2b9180fffa980387462019654201dbc03ff79800340c01c193200bc22980fbfc03ff81f00385673017396201ffc77c007fb2c9200bc4a180ffff957c00367924019873201ff91bf0000ffeac846032ec8403c,0x3fe59803fdd518c06615c807ffd7e000ffb1b001b9b2900b3c1900f8ad800ffeb700cd59c806520c807f852a8c00003e52e6f00000d90a0c064d18807f8fd4e00001fecb80068cf0402ac70403ffffde6158805d0d58807fd58c003efe36000362783015846201ff0f2e0003bb807fc49b900aa49900fffda6b980001c4b1200aba1900fc2f003ffa32c900c4a3100fffff3af8000e10a4c04a114c07f827800fff4e0072a8e602a6ce403c,0x7ffff06d2402a6d2403fcfa58001ffe614d88061d8d4807ff5c03ff2cc006d0ea6024cea603ff906c003c50b300001b42398092ca180ff35b001ee600c214300006d2a4603128c403fe03007f80f00364753013869201fe693c000ffe73180006d248602cb2e403f1eab600003fc0ac0072ce8602f084603fff858064a906028c6e4030fe007d66003fd4d700069270c4028af06403ffffd1da4805521c807f4f801e796000ffe1078000672f0402b26e403c,0x1cf81b00007ff47952018364201ff6300ffe50ea6028ac6403eff6f700000ff94873013789201fffb26d8000ca124c05e0d8807ff784c001ada3c000359724015693201fe958c000f8d801ae5800d64e1880611e4c807fe7c03fd4b006aed0602b068403ffffda4d48065d50807ffff5cc0064c906032ec8603fff3f6006ed1240306e8403ff04c007fcd600d8c95005ce5480604c00fffcacc0072ad060270ca403c,0x7a49366000007ff69543014785201ffff4839620148965201fe8bc00ffe6ed04028eca403fffeb6600348672017354201f5b58007ffe48d060328b0403fcffe001fe0ef800364892018734201ffdf6700069aee000338924012794301f61b8007fff0b2c602ce86403f59803f55b000fb22c980b423980ebf00617b4e00003ffa2cc3900cb43a900ff99807fe2f800e58c90065590807ffe23803eed28602d0b2403c,0x7fff76e0066eb0c402f26ca4036bc01b5e00f82858000da551c804e25d8807c1730007ff3976420178453201fe34b000fffac01bcaa3100cbc1a100ffa3c01ffe559d080659d50807faf3800c3f70006dcbc000e11e54804d9d148063a60035a64700001fb9c0194a3180c4a3100ffffb9300326493014627301aec030e78007d45c00708ce6026b0e403ef3c00fbe600ff94523016857201ffffecf1240268b0403b41800709fcc0000ffc98070b28402ae68403c,0x1ff24c003fd17801cc3a9a100bcb2c1900ffff8be18000e15a508055e10c807fcf600fff0c92640312c86403e4626300000ffe70aec40328e6a4034]]) (by decide +kernel)

private def q89 : List Packet := ([0x46013210,0x46113210,0x46213210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v89 : Ready 2 q89 := playPackets_sound (bs := [[0xefa6003ef10e700000d21e4804d960807ffffbaa4100ab41900ff2f6006dd803b81e4c00001ab43980bcb1180ffc9807fb3f800d2558c05a550c07ff3b5c001f90460000d9ce480514d8807e411780001ffd1648c055d20807ef00fffe59608054e10806c580301e006da7000ff74653014637201ffff82593019573201fe57803ffcc13980a312980fb40dde00000fc4e00d6618c059ce4807f8ee00ff5d7ee00006af08602ea48603c,0x7f276003fe7b006c72b0402f2d0a403ffffda508c0590e4807fd6600ff105e000648ce602f0ac603fffe5c01abcb180a2c3900fffff37982014965201ffffef2d0602508e603f31350c00000fcae00e099cc0610dc807ff28c01c932980ca9b100f85e64e00000fa26b000347592018543201fe8dc00ff35c01c3121809bac100fb27003fea74b00006530c60292d0403b],[0x3ffc4cf00065290602850c603ffffdd924c064994c07ff0bdc0003ffa12c180b1c2900fbdc03fff62953017853201ffffecea4602cf08403ffce01f99807dd148c050e5c807fffd215c804d9d0807fb8e00fb52b0003f2ec680312c4603e7b00ff867d700001ba49180a1ac900fd8cf0003ffba349809a4c100fffff93672013845201ffffe924a602a8ce403c,0xffffdcda10805a11cc807ffffbc9c100c4ab100fffdac00f43d2c00006e4d06026f0a403fc7070007fe95800dd590c04d95c806698030086000639803e8ed0402b2c8403e78e003ffb9a2900c3b1900fd8c03fff98463015647201ff62c00ffecb086028c6a403fcf7c0072980349c0192b9a00a341900fffff82473014963201fee00edc18001f84f38000726ae4030ec6403b],[0x1fffd136001baa1180b49a100fffff85324012549301fea738003ffb2c3980b2c3900ff32c01ffe091cc054de4807ff31800c3b007c2f000cd25480659d0807ff28c01a26c00365982017896201f403380006d718003900b16000006e8b06032a50603ffffd1da0c055ce0807c164ae00001a7b6000c61cc0006ae926028d24603ffa902c000369853018462301f177d63000001fc1300194a39809a2c900fce01ffd6ed7c000072c8460292ac403c,0xffffda4e1c8061195c807ffff9bac100a4ab100f9f3bc0003fb6c00e1254c065490c07ff5d807e255c804e61880641b000df578001fb1807d1d58c04e618807f8e9800ff293001bcc1a00b9a2900f95870003ff26019ab12009cc3900fffff46283019754201fb3641800007fb3c006ed24602ea84603ffffe1c98c051e54807ffd76e0000f8d3003f28ea402f08a403b]]) (by decide +kernel)

private def q90 : List Packet := ([0x46313210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v90 : Ready 2 q90 := playPackets_sound (bs := [[0x7e57f000ff758c001b3ac980b2c3900ffffb7c0389652019345201fffff1264802906e403ff883e000cbee16c0000070ca680308ac603fffeef7000d259c80624d8807fdb36000ffb83c001cb23980cbc3100ff4b807fbac0395483017954301ffabc00fcb700397482016794201fffc0600fb932980b4b9900e3b007feb3560000d619c80561d0807cbd801fecf00dd964804d16080633803fff3ae006a8f040328c6403c,0x7fddf007641c000d215d880650e148071b3000f073e0001f22b2be000006ceb2602d28e603e6698003fc69801c3b2180cc21900ffecf00e0d801a3c2980ca29900fffff45982013896201fffff2a648026b0e4035b807fdfb003fd58c9006259cc07fff3806c10d980000359473019784201915c0039ec01d1c03d3806a528602708e403fea7c007ff97243015983201ffffec86e402d30a403b]]) (by decide +kernel)

private def q91 : List Packet := ([0x46513210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v91 : Ready 2 q91 := playPackets_sound (bs := [[0x7f42c00fa6c98000e54d8806194c807f2601ffda3f000648ae6028f04603f09545800003e4f7800397634015438201ffffe6f2c40330c8403ffffdac00e4960c059214807fffd15a0c0614dc807f8bd800feab003ec70e40330e6403ffffd5924c05a51cc072f98003f000e00007ff28943013769201ff62fc000ff193c00194c29809342980ff85807c670068a7040330e8403a7f00181a6000fff270e40326ac403c,0x3ffff89473018647201fa83e0c00001ffdd590c06114c807551c000e57007ff96783015476301ffffeb3001c323980ac93980fffc47007cd258805e518807ff6f807e4d2188059d50c807ffea427380000348763019462301fffff12c86032ace403ffde01e91c00339f56c00001c3cb180ac4a180fffff36782014935201efc03dbe1e00007f95e00d5e588054e10807f9ec0303e00712c6802d2a6803c,0x1ff93003ffa12c980a1c2900caac006dfbe0003d37001f4458000dcd49004a610c07c77007ffecb0e602f0ac403ffffdd9208059d508075580303f7c0001c6c0369bd6000066ec4802a70c4037e1800621c00ffeb24e602e6b2403ffc08e000e6e38001c499200c492180ffcf807d09801f36872013854201fe109780003f1b6003f2c4e602708a403ffffcd21880611cc807c63a700007dab80192e00da560c06250c807fbac03e95803ec8526030ace403c,0x3ffff28643018573201acb00350de0007ff86792017938201f0fe007ff64723017863201ddc03cf130001ffe18dc8059cd4807ffad800fff308e402e708403eab803eccc00fc2b1200bb2c100fb11d8000f971800e5920804e11c807fffd8a50c05e590807e9230007fce01f24583017583201fecf803fc9c6001c929a00a4c3100ffffb7c036589720148795201ffffb18070c6a802ae64803c,0x3ffdbb006512a6024eca603ffffd21a48058d6480660c00ffffab4b980c3ca980ff4b807faa30033867520197583201ff5f00ffe8aec6032cea403ffffdd8e0805d8d4807ffd2c003fd43006e92a602ac84603ffffd96490054de4807f851e980000ffe9f6000726c480248ea603fffe930e603270e403ffcfd23600000dca14c04d518807fffb800ec6c007308a602d24a603c,0x2d3801e2bae0000ff336006eac68028ad040350c01df812c00003fdce248055e60806bb00fffe6149005d224c07fbdc03fcd32980001a392980ab49900fed5800fffd15a0c0611e4807fffccb006b12e4028d0a403f1c3b0000da7801d1c0376823018952301fe24c00ffec52a60270ca403fd2e01fe57e00395683015647201a833000346285800007cfbd380001bc9a900c3a9900fffff87692013697201fd7b8007a700c7ff9c00006f124602aed0403c,0x3ffcc1801f24563016745201ffd818019c300334782015394201ff71803fd818019c2c900bc4b100ffffbdf6000d1a60805165880751d80033d807ff34782018647201ae0c0037fe260000649c00dee01cbb4180c349180ca9801bdd04e00000fe0c0397653016572301ffff607001c3a4900ab4c100e0d6001fff95cc0034856720149653201fff9d47c000325483014927301f61e3600007ff37592016953201fffff2d0a402ae68403c,0x7e83803f813000dd58d0051ce4807ff601bc9e000ffe9126e40312e6a403e0001c0000faae00dd254c05da10807fb97003ff94b1a00ab9b100d0b801b52d8000ff67806d124602d0a6403ffff1380389753017986201ffff66600650ae6030c6a403f0b00f8f007d9660c05159cc07eee003fed6003e264c000fa94b180c3b1900c4b6001b0c03ffc13aa00a924980fffff84273015649201ffff1a78006ce468030e72403c,0x374f000685c00f953a9c000038749301894620193cc003e6c8e00007cc7801cc32980c39a100feb007e86003976c001c2c0359273016753201f1b7a3c00001ff9e7000d09a0c065208c07de7cfb800001ffd6508c0658e0807fffedbc00725086028d2a403ffffd0a14c0615c8c07dd32c00062b3000f06b0006d284602ed28403fffe4be00356732019543201fffd3f800ce5d8805e54c806e47000e7d70007ff24793015796301ffffe730003e6ca48028ed2403c,0x1fb3c03ff5bc006d0a86028c6e4038f60069bdf9800003e0cc760000326893017856201ff9f00fff04ca602a730403b360065754c0000ffe8a5060270ae403fc3b007ff47263018496201fa7060007ff0740b00001934aa009bcc100ffffb9700367892016354201f3b995800007fe35800cd260804e5e08069700c88700064f3000df757b00000724c68032e8c403fc1b801feb6600356324014572301ffffef28c602a70e403ff5b58001fb5ee000728f0640328ac6403c,0x3fe1a180034a870001ba4a980a13a980fff8c01fecb12602f306403ff730068f6003e730e4032ae8403fff7ac01f62873015247301f4ac01ffed3e0019cac100c49b900fffff46382014835201ff0de0007ff4718006f2a4802c8ae603c2f001f17003ffc339200b3cc100ffff9ac3900c4b1900ff336007d6e01f9684720183496201fea5803fc4b000fc23c900a3b1900fffd8dc006ec68402d286403c,0x7f7ec00ffdce00672a48032a84603fff8bf0019b2c900b4a1900ff73c01ff6b9800396734017654201ff1b00ffeeb304032ec8403ffffd619c806158c807d71b0007ffe86f04032cae403f6cb000ffef980354763013976201989700032c9c001ff3b7000dd6618804e6118807fd2c03fc19fc0006c8ae602b24e603fe2f801fe3b1800398524014758201ffffe4a90603304a603fe0cf0007dbb006ec64802a90e403c,0x3b3c03ffb8fb00037258301453920197e00d79c007ede01aba4980a9bc100ffffd98c00387953018653201feee55800007cc1801f7284301536920191d800d5ac007ff87263018395201f20b001fffb1c4b900cc31b900ffbee007ff65723014736201fe2d803ffa2b39809b44900ffffe9c0339472016984201fffff2ce48028b2e403f3807fbd600f001c00066af2402b286403fffed56600006e9306028cf2403c,0x1d6267f800001f1d4600068f1260308ea603fff3b39f000019b4c100c1ca100f4ac0068aee0003ffcc1b100abc2100fff47001fea300d4e118804de590807f8ee00ff7f806cf306028eb2403ffffd1a5c80615d0807f1ac0061e98003bd7ce00006b0ce4030eca4033678006d824300000fd5318000d5e10c064d58807fff4b00fc22b100bcb2900f96600ff1906b8000068eb0402d0e8403fd1b007fefdf000334762016483201ffffe930e602ed26403c,0x1fb3c03ffbaa3180a9a4100c27801fffab1ca100aca39900ffffefc0394653014786201be600f36167000007ff56823015783201ffffe8c52602ea84603ff953003b7806a4926028d0a6039e9c001f5b807de094c05a614807f88b003f5f00fb12a180ab9c900fffddd70007da520805590c807f953003afc01ff2e4860312ec403ffffd1d588064d18807fd6600ffe8eb260306a8403c,0x392e00f9170036369600006a4d0602ac8e603fff43c01f86352015483201ffeecc0001fe52600376453016538201ff93c00fff0ace4030eca403fe07801fe3d600394652015634201a1c700036df001fbe7001f8493520157893201fec300ff1fe0066cf040272ce403fc38c007ff7628301758920196b800d358b80001ffe2518c05e54c8076d8034c419800006a160031dc01c9339809ca3900ff43c01ffe61d8c064d50807e07801ffdf13c0006ad2680250f2603c,0x7066007f9a600d1ca0c05d894c07ffffc4b9b100b1c2a100f10c00691b000ddb801eed800e0a50c052248c07cbaceb000007fccc0345963017358201d9530003ab830001ffca164c04da148076f00fff0fb000d1a1c80619cc8071ec00fd458001ffca164c0550e0806cf00fffd3418001a4ab180ab43900fbf8b5c00003e369dc0000e5214c05218c807ffffa1cab900a9c32100feaf003fff78563018574301ffffe8a4e602b0c8603c,0x1fff2ee003ed284602a930403ffffe1964c058a1cc07f90600fff0c468030c8a403ffffe6149005da24807fe6c03ec6fc000da61cc065520806398038ad8007ff4869520196845201d6600ffffcbc2980b412180fffff3c0347523017398201ffff7ee0072c90602904c603f363000f95c7b0000335962018735201fea300fd540fe00000c9e54c050de0807e4a2d3800001f607c5800006b2d0602d26a403c,0x1fe3f003ffba44980c3a1900fffff6853420197453201fffff2850602c48a603f34a6e00003ffba32980b49a100ffff9e56000e5518c064da0807ffe17600358763019738201ffd307000708d2402f2a8403ffffd700e19d0c056588c07fc23003ee8358000364983018379201ffffeb0e6c402b26c8403ffff647000d1498c05a0d4807fff636003f2b0c60268f2403c,0x7f423000db960018c70039564820179654201ff3b803ffac2339009ba32900ff02f4c00003ffbb1ca900bb421900ff49f8007ff8563720157683201fe0b803f3300fa41ca900c31a2900ff99807fa07e000e58e14805625d0807ffffbc34980b42b900fffff52873017953201a75800c277c0007a18034bd80070c4a6031268403f27497800003d0c0180b6000e5cd880659cc807ffffa14b180b392180c53f000676b9300000ff11be00066a90403072c403c,0x3fff8c5f000072ead0640308b2e6403fe4eb0007ff9453720176485201fff88ae000d661d88055a1cc807fffdccc00672ac8402e90a64034]]) (by decide +kernel)

private def q92 : List Packet := ([0x46023210,0x46123210,0x46223210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v92 : Ready 2 q92 := playPackets_sound (bs := [[0x1ffffa3cc180a9b4100ff3eb8007ff47862017845201fec300ff176bc0001b13a980932a180ffc3b60007d2bc007d6124c05e4d4807ff85e0063f8e3c00000d51a0c050de0807ff4b8068ebe000398752017865201ffffea724802acf2603ffffce1e480559208074b6003cf7e0007d7601f29463019345201fffff284c60308c6403fd8ebf00007d03801f85243018639201f606007ffe72e4802cae4803c,0xb5d8000f6dc007ff8394520145963201fff7e01d0de1c0000365273017456301acfe000dd14c0007ff27643016483201f39f180007ff42683014693201ffffe9304602712e403ffffd49d0c05651c807f8fe6000ff99806b0468028f2a403fdcf801ffe1ce4805161c807ffff8030006cea6402c8a6403c7c01b7babe00000ff25963016495301c2f003cf6c0e000006e79800398178000684f26032eb0403b],[0x1d7238001f931c001a9c3900ab9a100ff91807ff62943014376201ffd73c0072b80379324019563201bfc039ef001ff7dc00d64d0806150c807cff801ffca09c000670d24032ea6403ffffe15d8c05e590807ffe87803eceb24030b2c403fe53e0003e12440600000357924015487301ff45b000fff2e50603248a60329b001f95c01ff0cb24030d26403ffff23e6000389724019672301fffff0cf2602a72c403c,0x117003fffe8cae6402f0ac6403edf9c000fff2e48602ec8a403ffd9c007fea600d9524c061148c06eb00d2b2e600001fe51c00d1da48058d64807e23801fff9b449009bc2100ff8c8c001ffe37000e61d0805618c807ffffcabc100b21b900f833003fff48263019845301ffaf80070b00f94600e81c0072e5060292ea40379f001e0fb380000ff81e0068cf04028ace403ff8ee00d0b700070d2e602c912403b],[0x1ffe45c00fb9ab100b3c9900ffbc03fff24863014376201febb00ffc9806ad04802d2e8403fe93df80001fed89800356873014965301fea1803ffac941809cb2900ffe3c01f156007e58d48051d4c807f84b70003fc2213000064f2a6030a86403fd3c860001fb7807ce589004a164c06bb00d70a6b000007f45cac00006e90a6028ed24030430019b8de0000d11801f97482016437201f05f580007ff46973013489201fff80f003f04ae6032708403c,0x3ffff4568720175396201d8c03fff27834017493201f32a180007ff35672016734201ffffeaf126028c52603fc10b8001f44bc001f3c0363492018439201ffcf00ffee8b0403068a403ffffe119c80659cc807fdb600fff2490602c90a603edee003fd7601ece00dca14c0659cc807fe7c03795800627a3c0000d94a4c0521cc807f953003fd3fc006b0926028b06403b]]) (by decide +kernel)

private def q93 : List Packet := ([0x46323210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v93 : Ready 2 q93 := playPackets_sound (bs := [[0x1fddc03ffab3a180cb1a900fb7c03ffe4c0368524012786301fffff290e4027308403fffe30007c876001f49853015792301d1e00c059fb000007fbab2180b423900ff38b80071b00ff68724019548301ffff9bc019c3c900aa31900ff5c03fff76342017953201fe17001ff20c00fcc13980acc3180fcf600fffa700dca19005ca4d007f805800fff30ac6032ae6403ffd55800c97c00728ae403126c403c,0x1ffffac1cb900a3cb1900ff3eb001fe0a80c0000ce55880650d4807fff38d2c0000d60e4805195c807fa5c0367807fa2c1180a449900e3601fffeaf00378693019683201f28e007f87600fb9b1200cab1900fffff74952016734201ff65f000ffed290602f092403ffff9300d95e0c0615d8807ffffaf006ace4602ce6a403f68eb0000ffeceb2603128a403b]]) (by decide +kernel)

private def q94 : List Packet := ([0x46523210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v94 : Ready 2 q94 := playPackets_sound (bs := [[0x34f003da5f16000007eb25be00001a44b1809ba3100ff066007dd8f9e0000192bb180cc1b100ff0d3001facc01f52963012865301ffff73c01abcc180ba32900ff51807deb007ca5d8c05d908c07c17007f8bb003eec8a602930e403ffb03003e8ae4602cb12403ffffdca60c051d60c07fffc95c006ae4c8024d08603fffe48e00367593016759201fe3980386780070c600356473017456301dce00d091300007e9fc300007084e602c8a6403c,0xfff9ec01f24763016947201fe91b000e7f801848b8000e09a4c051964c07ffffca99200a43a980fccc03ffd8c0358392019357201ff06f000f8d5c00338654014357201ffe96c0071ec00ce125c8054e59080755803023b80007df8217000006924c602b048603ffffdd224c0655cc807ffffca33900a3ab100ff47fbdc00001fed9600352783017592301fec300ffed08a602f068403f6300fcde00c65c0072cea802f0c8403c,0x38789700003f3806a580327893018597301e6c034c3001f066b0001c21c9009b42900fffdf3007e5da0c058e1c807ff06600777df0000de124c05520c807ffff923c180b3ac100ffff851800d51e48060e54807f82600dd1ef00006cf3060324ea603fdee01ffde4d8805a50c8066580362cc600007fb8e00c9e50c065518807ffffc4921809ba4100fffff87954015893201ff5b001f71c01fee50a6030a92403c,0x7ef5803fd2bb000726f04032c8a403fc5a6001fff180354892016849201fffe3007f9433980a433900c0fe001d1fc003b558006279a60000369852016783201f9dc01993c0037c11600006d28e402cb26403fceee001f1db37c00001aba1180ac1c900e38f0007c28c006bbc00cdd9080519cc807d2e01f67800f09801baa4180aca3100fffff85792019645201fe007000f926f0003e4eb060272ea403ffff3d8035463920163984201fffff04e8602708a403c,0x7f1b00ffef30c402c926403fcc9e001ff1a82c0000cdd208065610807ffffba34100b429900fffface00e4e1d0806159cc807c27801fe6cf000f92bb180aa31180fffff45682013758201ffcb4c000ffc980692ec602e6ca403ffffde58d0056188c07ffffbcc1200bc22980ffc9807ff97482015863201ff77803ff008bc00006e4b2602e708403ffd1e00dfcf00064e90603290a403c,0x3fffda700317f001cc3a180c49a100fff89c00eb57c00070c64802af06403ffffd6588c06611c807c93801ffc7be001b9c49009ab2100fffffec0364783017635201f6aca300001ff82600367354012954301ffff673240162843018e600ff18e007052c60328f0403ffffdc914c05d950807fffdd601b934180a43b180ff61b8007fa5c0353792019486201ffffe8d30402cae6403c,0x1c1fcf9c000007f1ac0068aec60268b0403ffffc9d50c05a090c07ffff3d70006b2c8602ead2403c558006145ee00003ff3601a4c1900bb21900ff24b001ff9b00d2158805e0d0807fb3f003ff45801bb49180a431180cf7c006a83000fff2c01a9b41009a43100ff5f3000351807f2f000d0a5cc0565208077f6003ef1b7800007ff7843620146875201ffffa700369873013689201f070b80007ff56783015649201ffe6dc000d9e01f758070c9240312e6403c,0x19c01805800f8b96000ca0d50054a24c07ff7f807fd7000d16618806255d0807f85b003fe23801943a980abb4100ff51807ff72963014367201f77b0300001ffe50dc806520c807fdfcb300003ccdc001f86543018463201fee9fe0003ffc3801bc22980c33c900fe7700076300f7e01f58732017563201ffade003fcb30066cb0402b2c8403fffcbda1c00001abc3200abcb180ffef0e003d36b80006d08e402ed26403eab98003ff7cc0070a724028f2c403c,0x3ffe288ec000070f26802e90a603ffaf1800c44b800194c2180a43c900f9d618000fa4e00fa12c180cbc2980f81f003fff29743017943201fe4ec00ff02bf0001b242980cc32100ffffcb3800d96490052494c07d6a0d80001f8a6e0006a87040270c8403fd63e001fb6c01fec0382493018596301fe890780003fc4ecb00006e90c402690a403fffebd80368392019548201fe31c00e47801c5d3000374983019627301f94e007fc57003f2ac4802ac86403c,0x7fd1803fc77007290460292c46034ac01ffd4b33c000068cb2602af2c403fee46001f67807d25a0c06150c807ffffc932a00b12c180ffec300dee01b94c1809433980ff399e0007ffbc86700000373624019847301fff8bd7780000e1c90c0561c8c07fde01fffce01bc22980cc3b100ffffa6f800e4d490049520c07fff4700d15a4c049d94c0658c00f7e01f0a5dc0001b2bc980bcb4100ff15b001fa7800cb6207000006b2e6c402e906a403c,0x12b803fff87543013459201fe22c00fff0a6480312ac603ffa60e000c9d63e00001a4bc100ba34100ffffb20380001a3ca9809ca4100fa93800ff780188c7380000e61890060dd0807ffecf803ee93060308ea603febc780003ffc9801ab39a00a439180fffff56273016783201ff3b803ffbab1180a29c100ff26c4e00007d447c0007e4e1d88066190c807f9f5800ff356006f0b26030a8c403e9c0c000fff04e860290e6403c,0x3e7c03c7d180007f8f7c00382473018479201ffffe930e402c86a403ffffc99d4c065608c07f92e00fff28ea402e86a403ffffc9518c061164807fffcbbc0064b08602f0ca403ffe830007f4f801f69734013765201867300031b6ef00001eeb300033721f00001b4c1b900bc34a900fb889c0003ffc934180c932980ffb6c018ff003760c001b13c980c924180fe90c0039b1800670cc000d18e480565d0807ebdc03000006a4b000c38f00064e6a8024ca6803c,0xfffff006000385792015978201fe2d803e416003f30c46026ad2403ff61801ffdda490060da4807ffffbac3200c9b9200ff1acc001ffdc01f75923013789201fe3d6003f407000fc3a9a100b22c9900ffffb3c0326473019472301fe1d803ffcab1200cc1b100f51801fff8ef800d8e5c805255c807ffffc4b1200cb3c180ff2278000ede01ca6260000d8914c05611c807fb15800fadc03ef12a60326b0403c,0xfd2b007f4e01cb43980a3ca980d1498001b109a7000003ff92a4980c4ab980ff04c01fee4c00ce150806190c807ffffa4abb100c32b9900fa2ec700003fe095cc04d924807fffe24f00070ea4802f0c460334c01d6a2e0000f8c26000ca194c055e50c07fffffb0070ce4802a92e4031fe006fdd8b00000ffee8b040286ac403fff135c600006ca4e602d2a8403e3d2c000fd3fe000de189006164c807c658c0007fff08724028f06403c,0x1fff31e003f24ca602d2a6403feefe001fb8c01b2bcc100ca2bc100fb67003ea5803cb1e0006c6a480286ae403ffffda550c04d214807fd966000cc1801b3ed8000de498c062558807dd5801ffe59d4c05d50c807ffffae01b124180a132980ff1dc01961b00037346000650926032904603ff8f5800fb424980c323900ff94c01fe6cf000e11c8c0660d4807f920c003fe7dc0072ace40312a8403fffe8d126028b26403c,0x7f52d8003e13c00fbcb2980baa4900cb30071b18003e4948780000368524014928301de30030d3ff800007cc1801cab1a00aa4b980d78c007f830e000dafb8001a43c980c293180fffe359c0006730e4027128403fffbbfc001acc33900b1cc2900eab006ec92c0000fd0de000fcbc2900ba31900fffc606001f45673013946201fffdbc03f0d2e602530e603e53e003fff68cc000367583015746201fffb2f2c000328463013456201aa5700035c6c001ccc034be007046a802490e603c,0x1fab76000f828c003e8ca4602ac92403e96c001ee600ff0bf001b1c4b900c3cb2900fffff78492017958201f2d4986000007ff67482019643201fe39803fdbe01abcb100a1c3100cf601b8eb0003fcfdf00072c8a602c68a403fe41801bb730003b5980070a4e602872a403fbf58003b4e0065d9800347523018763201ff20c00199f0036ec01f3d80690ca40330a8403f7425b00000fff28a7040308f26403fff453980006e92460286d0403fdd31800182600c1130006f2a48028ace403c,0xea300ffe7b9800327963016594201ffffe6d2e402f30a403ff847c0007fb5e00d95e4c060d24807f9563c0003fc10bac0000692ca4032ac6403ffa01e000fba2c180c9bc100fa7b800f89f0038543720173846201ffffeaf2c602e8ca403ff8e1800facc0070e4c6028c6e4036780795cdf00000fff0d286030f2c403fe1800706b000eab007e115c805a114807c01800337d17800007ff748920145672019fb003485d800067b00e8f0068eca6032e84603c,0xfffd600e8aa67800001ba94180c3ab180e1601b08e000ffe8b30c402b270c403fffe03e00387462016843201fa71ae000075f7000eb7b00070e846030ace4032efe0006106003ff9cab100bab1900ff34c01f40dc00193b2180bcc2100ff67807fac9b100c1b2900fffff45392013745201ffffec86e4026d0a403f4b00fffd521d880524dd4807fa65c00390ec001c4a67b00000369234014628301f8df8007ffe70f2402b0ce403c,0xfffc098006f0d2640330ca6403fffd9c01f5934720139754201ffe03006787000e125588061da54807ffffbc1cb100c239a900fb6d5300003ffaa31b900cba42900ff10e000fff1c43800035839720196543201f8d651800007ff74593019682301ffa3001fffb932980c321900f864db00003ffb43a180c1cb900cfec006319658000031a60062b600369473016593201aaf0037cdb80007ff45923015496201ffffee92c4026f0c403c,0x3f7ac01fc098007e4e11d480625d194807c5470007fcb006d3bc000d60dd8805625cc807ffe20830000cde118804d1a54807fdb600ff30d8006ed268402ad2e64034]]) (by decide +kernel)

private def q95 : List Packet := ([0x46033210,0x46133210,0x46233210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v95 : Ready 2 q95 := playPackets_sound (bs := [[0x384f003ffcf6c00345793016735201a5300374c60006c2b000f6d801cba3180ac23100ffe34f000fbc23100bab2100ebcc006416003ecbd9300000e1e54c06551c8071b00f99b0031da5b8000072d04802ec92403e657b80003feab00685306032ac4603fc0878001ffcca190055920c07fb33003fcfec00668f040306ce403ff530073d803fce2490061648c07ffffa31c900b242900fffff79253015947201ffffed08e602b2ec603c,0x67e007dc81600003fe150dc806618d4807fc1600ffd5de0006c50a602cf28403ffffca118c051648c07ff9ef0003ffb4b9200a9cc100ffffdde00d9214c051964807c6e4fbc000007c8b80192a4980bb21180ffffccc0358643015924301ff55803ffc14a180a43c900cef007e79801b52fc0003786240194523018e470003e5670001ffd4920c05d4d0807fb8e00ff836006d084602b2ce403b],[0xfff8d807e15a4804dd90807ff9938007e19d0c055d90c07ffbdc0038d807de0c90059e24c07fcc93c0003f886003e8c5260312a8603fcad6001c2c03e4d2860290c4603fff13e007e1d64c05d18c807ffffa433980a1b3900ffc9807dd3b00064930602a50c603fffeed24802b2e8403fe27007ff62793015824301b1600fbbe60001b5e00c469f800019ba3100b3c2100d7b006d042c0000fff248c60268b2403c,0x3fd6c01e4c03fe190dc80590e54807fcee00fffa3001bb42980b13a980ffffb9e00d1a1c804d158807fb5c007c0eb2e00001a1329809abb100ffff99600d4e09005189cc07ffffbb41180abcc100fff2300ff87463016384201ffff1a6006b12c602a6f2403ff38c007fb4ee000d4a24c051da4807fc6c03f1b00fc3a4980a4bb100caf007ff07800f528ec00007124860312e8403b],[0x7dcc01fffabc4980ba2c100d0b801ba618000c6ec006e829c0000e2558805a0d4807fe4cc003fbf00fcb14180a4ac100ffff9d9800e15e480524d4807fde01ffe5e10c061194807ffa5806df00d90a0c056590c07ffff9b3a100b39a100f4e01ffd0ce001f54892017963201fa7003fff0c98006ed12602b072403ffe3007ff54792017569201fffd18efc0000379653018597201a9600c6a98001f6db8006d2e8602d12e403c,0xfff79e00692f0c402eb2c8403ffffd8920c0619d0807fc3f15800001feea2300001a34b9809b3a900fff6e007fd26c00378624013487201f8718007fd2c03ec8ea6028f0a403998060c23e00003fda958001cc39180a4b2900fd7c03fc2473c00006e84c602b068403febb8019f16000f416b00006e490602b28c403ebc01ffff78623018459201f06e007de56001f29873018643201ffffef290402708c403b]]) (by decide +kernel)

private def q96 : List Packet := ([0x46333210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v96 : Ready 2 q96 := playPackets_sound (bs := [[0x3927d8000f1ac00786f80039678301769520195e00f9145e00001bdc03ef2ac602ecb2403f9300ffff580387234017648201eaf003fff09ac0019a4b100bc9b100ff20cc001ff15c00cd15c805d64c807fffca14d0049e18c07ffcf660000ff26ae0006f30a6026d0a403e39803ffeab00385392013458201ff62c00ffcd806eac4802cb28603fffec300d50a0c05d254807c69bc0007f8c700327634015247301fffff2b04802cf12603c,0x28600c292dc00007ff5978320148973201ffffe4cea602d2ea403fa0c60003fcb27000672ec40290ca403ffffd90a0c06550c807fbbe001fea7e00374563016583201fa5807fd7000f9ff0038f6006eb2460286ac403ec5803ffcb5800de0c90051c98c07ffffa9b4900b424900ff465e0007ff25734014758301f91e007fa5a6000e251cc05c990c07fadc007fefc03eaec6402d0a6403b]]) (by decide +kernel)

private def q97 : List Packet := ([0x46533210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v97 : Ready 2 q97 := playPackets_sound (bs := [[0xfda1b60001fe53d800389543018759201f047001ffddf007290a602a6ce403fff1106600006930c602e528603f099db00000ffea8f0402ed0a403fd03801ff11b38000346592016738201feb06003ffb2cc180bc9a900ffe0b5c000c9a49c00006eb086032eca403eb3d8003ffc32b900bb1a100e530061ace0003ffb992a00a42b100f90600fff0b00e11648055e4c807ffe8dee000369324018532401fffce01fe4ce8602ad2e403c,0xffffc9d18c05a610c07ff31800ffe6cae4026ce8403e2078b60000039b5c001ac83c000349683019658201f1c58007ff74953018643201fe95d8003fc838b8000194b2180b9a4900c19801fce9c000359c01a15fe0000e18e508055a4d0807f90df8000ec160019c33000385243014938201ffffe7092402a8ce403fcc7801f64e007d0a5cc04959cc078f803fffa2f8006af126030eac603ffffe258900559e4807ffe87803ef124802d2e4803c,0xeef5c000f88eb70000396754017245301f8ec0182600d45d60001bc49180a4a9900ff601acfe000fff0a68402ad26403ffffca54d0060d58807fffceb801b239180a1b4100ffe15f000c25b8001b44b980a4c3980fac1a180000fa90c780000e4d5880660d8807a6d80038cab0001b3e00ff85273015938201fedf3000e68f000734dc000d659cc05e258c07fd2c03ffba94200b2bc180ffb378007ccf801f59823019583201ff6cc00ff45e0072b0e403126e403c,0x7fff46e006e528602e72a403fc9eb0007ff79263014796201821800c196f00007ff57263015783201fbaf60007cf601f64792019385201ffffeaf30602ead0403e2f780039818006043000ce1a48061cd4807ff07b8007d94c90064a1cc07fffcc1700066cf2402a930403fffe3fc00de4950059164c07ebe01fb23a60000712e4802ad0e603ffb1b800c137c00068b2ec4032d0a64037f8079bc00fff0c6a402f0c8403c,0x3fffa1c007d1964c051da0807fd4f800fec52c000326873017845201fff87ec003f1264802e92a403ff829800df40d80001ca33a900a1cb2900c3338001d3409f000003025800634c00da614c05e114c0649c00ff49e00712ac602a92c4038ec01fffb291a00abb4180ffb0b001f9e8b6000064e926029306403fe0d80187600ff63982017963201f91e007ffea704802e8d0403e556003ffc2c0363824017698301ffffe8af260326ac403c,0xf37803fff78953018347201c2c03ff9ff003e8d2a60330a8603ff85b003ea1800706ea802530a603ef5803ff8ce00d095cc04e254806bd803ff9ec03f30ca60272ae403f780697b000ff2d7001a934180b9cb100ffefc01ffdbb000d259cc05a4d0807ffe787000dd894c05a254807f9ab003ffc22b900c4a3100ffff8c700387423019846201ffff68324016528301ffffed0e480270e4803c,0x3ffff84293016758201844700039bcf0001f3442ac00001c3249809c33900ffff935800d9e24c0661cc807ffff9232980b49a100fffc19801f86953014865301f5cd8007f8e9800d5a24805cd50806eb00e29e001fe9700de518c065608c07fffb380354783019675201ffff678070e8ac4032ad06403ffffe9e00376592016983201f2fc018e600ff2060072ca8402f0c6403ffc72c0038bb3e00006ac724028e70403c,0x7ff0bc007d75800372693012875301fee3803ffc1aa3100c4b1a900ff03e007eee98001f56783013694201ffffe8cae6030c92403ffffcda24805d650807ffffbc4a18094aa180fffdc01ffe15c9005cd50807ffff9433980abc4900dc70063be003ff9242980c249180eb6f000750c00ede01829800cda5c804e558807fef3003ffca3c1009cab900fff6f00c1ec4c00006ceb2403268c403c,0x31f00614c5600003ffbaa3180cbb1900ffff83ee000e61d0c04d524807ff6bee00071d80357324016749201ff44e003fd57006ae90402b0c6403ffffd909cc04d5d0807ff75bc001d4d870000379483018475301f32d8007ff7ac01b242980a432980fe5e00ffe53600372583018573201f666007ffb59800712c4802e692403fc1fc007f9676000e1188c05950c807d6970007dd601f42873018357201ffffef250602e4ac603c,0x3f090e0007e7b006ad0e60312e8603c9de0007f8e2af80000d5d890054a1cc06c300ffffc314980ba2c900fa56001ffdd601cc19200b2c1900fffff85972019874201efc038eb39e000006358c000d2011c00006af046032a8c403ffe9c007fd8d800cd520804da50807ffeee70001a32c980b4a4100ca30075904c0000ffea93060292ca403ffff84c00d9208c05610c807eb83c7000007ff69453013756201ff52c60003fe1cb000712ae8402af0c8403c,0x246001cf6c003e84fbe0000347293019854301ffff18e00692ea6030f28403ffff124a602906a4031a580078632e00003ffcab3980acb9900fffe2e1bd800001c4b1200ab41180ff7bb8000fff26ce4026d0a4037b807ff61807d9208c05d914807fffe5890c0519cc807fc57003fcb7c3e00001c1a39009bc2900ffaf807f0601f3869420146893201f75807ffe6d2e4030b2c403e56703800003fd1803eac90403068a403c,0x1ffffb3a4180c321900ce2e001bb8b2b000003ffcac3180b249900ede01b50b0003ffa2b41809ab4100f993c003ffbb14180bc92980fffff35462016783201ffffee4c860252a8603fda3f0007cda6001f72654019563401fec7c00f92cce0000fc9aba100c49b2100cb8c007ffecae460270ca403e3e360003ffcc12180ba4c100fffff84293012974301ffffb7806ae506028d2e403c,0xf1c0064b803ffc9a3900a1bb100e0b700071d803ee7c00d965c805524c807c26b0007f8bf800d61a48064d14807e49801fffdff000692d060312a6403ffffdce090054d20807cef007df3007fa9a4b100a4a9b100f9efcf00003ffb2a4980ca43980ff412f80007fa85800e4d20804d5d8807fffd94c006c526802a8d2603ffffde118c05cd60807fbe82b800001b7c03ecf0a603268a403fff91806f0926026d0e403c,0x4f600e7798001f8b0a300001ab4b980c29c900ffff81f00343852013645201fe93803e93f800375492019786201b7cc003536c001fc4e007e2595c806521d8807a700c489c7800001adc034085c0001a1c3100cb1a900fff5f803156006c90e602b2ce403e9c1c000f88b003ea904602c690403ffffda508c05cd64807f82600d93801e3b7000358492014387201fffff07248030d28403fe3b007ff36582016895201f2916b6000007c349ff000006e6c8402af06403c,0x7660036bbf0001fe34c00e59c90049a5cc07e65801fe666e00038593420196783201fbc034758007ff54392015973201fd4c01fffb1cc100a32b900fffcd070007d19e08065d18807ffee6600379423016735201feb700ffd898007286a4032ac8403fd1cbc00069700ff69573019857201fd86007ffe930e602acf2403fe85801ff25678000337942015374201fea300ffe4c6a8026ad2403fffeca48602d2a8403c,0x2570063630e00003ffac13180c1ca100c276001b1600fb0c0345682014367201fa5807cc4c007f92c3180ab44900ff49c01ffe6150c050d94807ffffba99200b229900e6601d4652600000ff07800dce5508061164c807c5b007fc08e000c9d14c05a1e4807c0f6001ff1d80384573017493201feeb00ffeb08e6028cb2403ffff2300e2518c061d188070460035944f800007ff96753016873201fffff12a4802a492603c,0xfc6ec007e49801f84763012754301fffff000ff01f001a39c3100a44b9900f9ab003c3b0019975c000353892016749201ffffea6d0402c728403ffdbc0363c600070d2a4030c86403ea7fc2c00000ffecb046032c6a403fc17007f99b00376853016485201ffffee91260268f2403e0669c0000fff06ce40270ec403fe5e70007f9eac00386357201578462018e9800d2e01ffd2158c05224c807fe6c03e23803e8ad240268ac403c,0x3fb4e007f8b8dce00000c95a4c055d0c807feab003fefcb8001bb1aa0093c3180ffffc39d8000d1960c064d5c807ffffb24a900ac31900f04c00687749800003e3b8035ec01bb49180c234900ffff9bc2b100c33ca100ffff27afc000066b24802f28c403ffe1801ff4f0019bc4900aa49900fffff63524012475301fffa1e00f9cab100acc1900ff0ec01ffe25c9004d9e48072ac00f34460001fe52ec602c8ea403c,0x7fd4601bfc0356983013895201bab003d958007ff8754620198645201ffffe72ce4026a8e40326b001bd8b8000ff79f80070c926028f26403aac01fa3807d22588051a14807fffd4601943b180bcab180ffffb5700383562015846201d5cc003ed9c00df2bc300000686d0402f2b0403fffe4af800358263016974201faf807ffa7160006a870e40272eac403fd9f801fea4e00396724016973201fe92b30000ffe72a48030ace603c,0x7fffe68d0a402caf08403fe7b007f841800de125880661d90807ffffbcb22900cb42a100f8f9800fd3b0038639420159674201fe566003fd09801b239a900cb9c2100fb7c03e6ec001f9546320194653201ff8300f7e01ff04ce602c8724035b807ff13945800006850e602ae72403fffd37001a4349809a34900ff7abe0007f9de00e4c99005d0a0c07fff55803ecaf06032ace603fffa860070ec4803072c403c,0x3ff1ec00ee3c8600001b9b2c2100b3c249900ff6d260007e9601f7493520195873201f7f7001ff61e0034698720159764201a5c03fff5d80690c6e402a730c4034]]) (by decide +kernel)

private def q98 : List Packet := ([0x46043210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v98 : Ready 2 q98 := playPackets_sound (bs := [[0x1f811e000ffe8ac46032d0e403fdaf007ffc600d5da0c06594c807f883e000ff180e0006a86e40272ec403fd1cc0072e6003f468f8000068cf2402f0ca403ff9f801ff1d80346953013498201fffff086c4026b284038c3001871d8000ff46e000d1da080522588078fc00fff0b00da2490056520807dcf007ff0cce0006eb068026d28403c1807fffd1a54c052588c07ff46e000ff2c0c0019439a00ab4b980ffcde007e41e8c0000730a46030ace403c,0x3f7ac01ffd18dc80564d8807fcc770003cde007cde490058a60c07fa8c03ffcb92980cc1b100fffff28573014276301ffffee4ca802a72e403ffffd50d9c805d224c80687803066180007c2315f00000712ac60308a4603fd4601ffd4d2480611d8807fe0c03fd65bcc000070c64802b2e8403fc467c0007f942360000dd920c06549cc07fe6c03feb300724d06032e90603ff9ec034025180000670d2402c708403c,0x1c62bf00007f87600d5924c05d4e4807f88b003e8bc00fc9aa100cba9900fff5b001fe3b80349763014925301fe17001ffde614c0564d8807fbcac003fd7601c2a3900cc1b900f9a30007aed96000037f3c001f34692014975201fe021c000fe8378000d9d248056610807ffedf00fa939a009b3a900fffffec0395873017948201ff6300ffbcf001bacc180b21b900fb0c03fff56824016598201ffff998068b2e602b2ec403c,0x3fff8fdc00396254018749201ffec01fffe300652c8602708a403e9700ffeaf2c60330a8603af80649f6000371c0182078000e1d18c051e54c07d8ce780001ffd5d88c0594d0807f7e01fe3bec000e1a54c050de4807f4f801ffe9e00329783019643201ff4ae003fd6098c05a610807f9f5c003fccf801a1ac900acb9900ffee5c00c7cc006b0c6802f128603ffffdd5a0c80611d8c807ffecf803e69124028b06403c,0x38da8300003ffaa34980acb3980c167c0007f335c0000ffeec92402ad26403ddb001fb6c01a1e00dd248c05a0e4807e20c007c6d3b700000728d0a402eb128403bb806d618003ffbc29200a41b100fbdc03fff63952017943201feeeec000ff6978006a712403086e403fffd9c019c4b100cab2100fffff5c0372863018653201ffffed08e40330c6403fe96c007ff52983014527301ffffece6480330ce603c,0x1fd6e00fd69800fb4a2900cb21900fffff24583015879201ff9f00e8fc006ff5800359683014953201f96b001b99800d379060000194a4180cbb4100fc2f800f84f00382493013987201ffffecf046026d08403fca630007fa1e00e2558c059e54806c580316af0001ffd9e54c06195c8067b00ccb6001fe8d0e6024b2c603eccfe0003fdbe01a134980c14a980ffffb8031d18006d290602ecb0403e15cfc0000ffe4f2c6030c4a603c,0xea59998000035d4c001f87563017894201fe08ac000fc8f00397843017492301f99807ffe72ec4030a86403a16007ffe77dc000cd60900594c9007fb3c03fc770070c72402870a403ffdc600e01cbc00006ca64802a850603fffe593800347283018643201cee00c03060001ffe494d004dd50807fff0c60038749620134985201f969eb00001f0ac4a70000019bc9200ac3a180fffff48753019275301fffff0c5260272ca403c,0x3cb00775fc000ffed0f26026ad2403ffffda1d148055e18c807feb8003a14ef00001f66f80068af0402ce86403ffffe0d9c8066158807ffff9b3c100ba9a100f8f64b5800000ff19e6000692ae602ce8460351f80061e5c3800003ffabcc180b23c100fffff65723015673201d5f6000fffd95e48056190807ca7c007ffe8cae40328ae40327980060980e00003fb7c6000357263015724301f6e18007ccdc00724906026f08403c,0xff0ae001fe8c600324783018952301fcd7001ace00cec18001924c180abb4900ff8c3001fef980347823015943201fffe503e0000e0924c055a50807ff623001ae74a600000c9e24c05a09cc07f0cf8001fc278006d06480308c4603acc01bdecc0003ff8b801ab93180bc24900fffff24893017456201fe33803fc87600192a3180b9c3100ff0bb001ffc9950c05258c807ff7b806903800327963013498201ffffec68e4030b2c403c,0x3ffe79180019ab4100cbb2900fddc03ffcb12a009cbb100ffffaec0349852014653201ffdd5801f57863017956201ffffe8e4c6030a72403f9b00ff3878006f04a802e924603fffec580356724016543201b1a6000d1bfb80001fadc01f86793017863201fa9d4560000066b8039781300001a2c1180c9b3900c7f801d0f7980000fa5600fc24b980ca32980ff766c001fe837000d1e24c05d254c07f10c007ffe86d0e403306ce403c,0x1ff57b001f25973013687201ffef00ffb7e1600000ca5e0c052194c07f9a9800f9d7003f2a50602b048603ffffe248d0059ce0807fffd0de60000367324012847301ff3fc00fff2f0a402b0e64030a7001877f8000feb7670000359743018769201ffc606001a3a58000c9964c05261880639803d321c0001ffc9254c058e1c807ff9c030d3001d7c034563920174586201ff6f00ffe8c52603248c60316c01d5502e00000ffeceb26028ec6403c,0x1d81ffe00001ffdca54c05d618807ffff9ca39009aca100fefc03ed6c00fae01c93a180c49b900ffffe5d800e5d14c05d094c07d2e01fff4dc0070ae860308c6403ffe0580003ffc923180a4b3900ffde6007fe6c0376253015348201fb8630001f1077e00006a912c40292cea403b7807e9601f3060e00006c64a802d046803f0d78003b5980062b630000e5ce08050dd8807f953003fd7e70006e6c8402ae684038360066118fc00000ffcbc003f0eb2602c8f2403c,0x1c5b007ffed0a8602cb30403fffb27c001924a980b24b900ffff82e00d61e4c062514c07ffe8b8c000e4d9c80655d8807e0b007ffdf806f04a60328ae4030fe007200f0000ffeac68e402c68ea403eee460003eff00fcf2e000e5518c05ca10c07ffffc4b2980b392980fa31800fffa2c00e4960c04e5a0807b3803dade0007d9e01f62583016987201fe77803e2265b80000356283018693201ffff81e00690f24026eb2403c,0x7fff6660070c684028f26403e27fe0003fef930000c9d94c06615c807fffa32bc0000d161c805921c807ffffca9b2100abb41900fffffef800e1d94c04d964807ffff3601c49a900a439900fffff25893012469301fffb487c000396832018543201fe1a6003ffa3c9900a439900ffffd8c0385943014657201db600d22be0001ffc780356873015643201ff6f00ffe4b0c60250ea603c,0xffffd9ce4805d214807ffffa3cc2900b44a1900ff69fe0007ff47c00364853015624301fe4df380003ffa1bc100bac9900fffff97624015738201c2c03a9a180007da1ec0007ca19cc04da54807fa8c0380c01ff04ea602b2ec403fcf3f8001fe1c600393524012756301fdcc01fffb439180a449900ff4b807ff35792017934201ffff45963017436201ffffef268402a926403c,0x7fffe8eca4030ca84038db001fa45e0000ffe8cb2402ead0403eeb00ffef0a8402aec6403e4d4f0000ffe70ac402e6a8403fd1b007fdb2c00379834014269301ffffe8ea6c4032a8c6403ffffce124804e190807f8d16000ff4ac01a94b180cb22900ffb8f8000fb2d800e4918c05e254807fc25800ff5180690ec6030ae8403e25b000f170065f80347923017954201fffbf006cea86031268403c,0x72f6007fff2ca4602ec6a403eccf8003f358037463820193784201fffff2e8c40328e6403ffffd2158c055a10c07c8170007f873c00393852017954201fffd227c000356834018497301ffff35c01ba34980abb4180ffd3800ffe22c00e5914c064d18806ef7000fff4780328543019746201ffff17fbe000072ec8a402f2c6a403ff13801ffa180343972018967201ffffbb806906c402c70a403c,0x1ffffb2c2180a1c3100ff8d807fc8c0328473017396201851800d3870006ccb8003ecea860312ce403ffff0b00d0da4804d254807ffffa4c2980abca180e23801929ef600000ffeace70402e912a403eeb00febf92c0000374962014985201fffbfc03f08ea4028f06403e27dc000fff863c000dcd890055258c07fd6e00fff30ea602d2e46031dc01b68f380000fa7b800fa34c180ba34100fae03b80000ffeaed04026f2c403c,0x1fffde79c00064f306030c72403ffffd58e108065914c807ffffb2cb980b4aa180fffff45962019765201ffffe84d26024b2c603fef7801f3d807d21800378693014792301f1dc01f0adc001f436000d5d890061164807fff4e000fbdc03e6cb040286ea403ffffdca50c065520807ff3c03ff9cc3b100b3c4a100fffff34582014573201febb00ff4e87800068f246028ac6403c,0x7ffb2b7d80000d1d6588059d214807fe6c0375806e89c000d5ce58804e59d4807ffffcc3a2900ba4b1900ff51807ff8745620157463201ffffead28e402a6d08403fc93801ffade0036583720145796201ff59803ebb00faa3b100a9ca100ffe3fc00f4279e00001b11aa00c2b2180fffd591e0001c3a9a00ca2c100ffff29b8001ba2c980a341900fffff87243016845201fffff2b0e60284ca603c,0xffff7700d6520d88051a0dd4807b78c000d27007eab0072c8ea403128c6403fc13007ff8746320195463201ffff7f806f2b0c40312ca64034]]) (by decide +kernel)

private def q99 : List Packet := ([0x46143210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v99 : Ready 2 q99 := playPackets_sound (bs := [[0xefb92600003fb46f300000d9c90c056258807ffffa41b900b39a900ff110c001ff978007e099d0054d1c806edc00c70e001f91d37800006cb246028f0a403fe4601ffd195c8065610807ffffc22b980aca3900ffffe4b800c99e0c0614e4807fffee9c006a8f0402cae6403ffffca5d4c061d90807fffe1094c065160807fffe499cc04e164807fc31800ffeca8e602692e403c,0x1ffffc3b1180acc1900fffff84293014275301da7003aa695c00001ff8300d9520804d590807fec3800fb7b800fb29ba00b2a4100fffff94872013475201ffff491c001c3b1a900cb229900ff8aeb700000339f800625558000329563015438201fffa81d8000e258d005519cc07fffc65c006cf0a6032ec6403fff381800670b2402906e403fd07007f8ee00c9e54c06558c807ffe1d803eb306802d264803c,0x7ff8675b600000e0e54804e190807c77f0007f53007d8e1c8051d58807ff421800654c00e5a1c8065610807f9ae00ff794ec0001b23a980c24b100ffebb8007ff72543013758201ffffe90c4602b26c403fce3c007be9b0000c99d4c04d224807ffb6c01b0c0336782018496201fffff2a64802d128403ffd6600c11c006c92a402ac86403ffffde0e480655e0807f9d7003e1958003f2ca4802cb2e403c,0x3ffcb3007ce114805624c807d339c0007dbe01f39752015683201ffffed12a6026ad0403f6300ff6f78006e92c602f06a403f93c00ffee8ca602b0e8403ffffc9520c04e51880698e00325c01f7e29f00001c3ac980c49b900fa3600fd5c0180000e14d88058d50807c7f801fe3f38003ee72480304f2603ee5c00fa1ab8000e4a14c055d90c07fffc65c0070872c402eac6840316c01e05560000ffe52ce6028b24603c,0x34c001cb8f43000003fcef006eca860290e4603ffffc9a5cc061924807fffdd138001c234980c4bb180ffc3b001ffd94e5c805a11d4807cbf007fff0a8c602cae8603fc1ce001fe7f60034275301758620196600e0b007ff75863017425301ffdd7c000fffd79600006b12e603126c403e28b000ffeb3f800356923015873201ff55803fc83006f04a6026d08403ffffde194c06619c807dd601ffc5fc006ea906028f2a403c,0x46c01d5b003c43001ab5800e60d88060e5480686780033151f800007c220f80001ca1b900cb2a100ff79ab0001c4e00ff47683017685201d9b003e7e007ff67923017695201ffffcf806ac86402ca86403ffffd09d8c04de18807ebf007ffb3800fbcb1200a3ac100ffe13c00ed258001ab94980a2c3100fffe1e49005e589007ffec03fce06001c23b100c33a900f85e2f80000f9309b80000cd524805d254807ce993c0000687803977eb800006490c602530a603c,0x3d7e00fff48600348273012756301ff0378003fe1601a392980cb39900fffff79483018936201fffaa289c0000385763014956201fe016003ff0a700064ad060268d240328f8006981f9c00000c83c007f9f0b80000329683012654301aaf0038ccb0001fe849800365243015462301fec56003fd9e24c05950c807f82e00fff2ac8e402af2c8403ffcb006ff00fa2fe0001a493980c1a2900ff7ec003ffc24b900b2ca100ffff8bc00684ea602b12c403c,0x1fd6600ff89c01c932980b241900ff7a6c001f11c01f4835620157643201fe8ac00f9f801e26c780000e2494c062508c07fb7c03ffa942180ca39900d2f801cf600ffea70e4028ec6403ffff8c01f63592014765201fe6cb8003ff81e001b29c100c4bb100fb9f003ffceb800e5a1c806190c807f17007ffdc0c001ab3c980b22c980ff463001ffa83000da51cc06115c807ff2eee0006fd600365392019684201fe95803d4c01fe528a6032a6c403c,0x7fffe7304802c6924036df001d3c7000320c01951f000358624018653201ffff51807128e602c48e603c26007c677700000ffb780692ea602e6d0403ffc47c003ab6c6000068c6a4030c68403ec6e003f0c9c000d5890c05e4d88074700e19b2f000007ff96573015894201ffff28963014256301fef9c00ff69dc001acc3980ac12180e9601841cc600000ffeb0e460268ea403fffe45c00d25d8c05964c8076f00f09801bac03a1780072aec603286c403c,0x1fd55800f8e7bd80000d2558c05a1cc807ccb007ffbc4380006ae6480272f0403eedc00ffef0a84028d0640328c01b3d6c0003ffc1ab100bab2100fffff42973014389201e17e000ec8cfc000071b00f591ce00001caba18093b2180dad6001ffebe0192cb180ca41900ff716c001fb593800072eb0402e8ac403ffffdd164806550c807ffecb306028cf0403ff8ce00ffeab00006b2c8602ca68403fffca8e00068ed0a402d2ae6403c,0x485e000c759e30000062c7000c93801a33c1009a3c100fed42c0003ff9ab4900cba1900ff066007ff35724012965301ffffeb7001c29b900b4aa100cd3006206ac0000ffed2b0602a90e603f8aee0003fec6300068a4c60308e4603c98069a58600003f9300d5e24c060a50c07ffeadd8003e90d26032e70403ebb00fffc9d4d0061258c07fffd1b801b2c1a100ab3c1900ff2cc01ffdf80352634019826301ffffeb2ec602eb28403c,0x7b98006ab8dfc00000ffe8aec6032b0e403fffec300d8d50805d4d0807ffffa494180a4b3980fb7c03fe024b00006c4a86032ec8403ffffe619480595cc80617600313e50f000001fe8b2e602d248603fda770007fd1c0349782017438201e6c03fd9e01f8439720134796201ffffeca526028e6a403fde1c007f8ce00d5da0c05921c807ffe359800356483019678201ffffe6b2480326c8403c,0xf8c792c00000fa3f000772600362843013756201f1c89e00007f48c000fb4ba980bc4a900feaec003fcdb6001f38924014738201fffa1c58000d9208c05e610807ff4c007ff2f6006709240312ca403f35803fbeb000fc21ba900cb43a100fffff84352018634201feedc00ff3fe006f2b0402c8e6403fe4601ffe4a1cc054d24807fa4f003fdfa30006af3040268ea403ffffd659c80659cc807fd73003fc89b00072ca4802c492603c,0xea738003fe6601b41398093a3180fffff97863014375201fbbc01ffdf300650f26028ce4603fe25f8001f94c01c1a2b9009a43b100ff33e007fe7b0006e8a4602f06c403fc2b1c0007fc5700325763015698201ff523c600003ffac49900c2b9900ffeb83000e4601cbac100b29b900ced7000752370000fcdd0f80000da4a0c05a1d4c07ffff2f006ca4680328ce403fd5bc60001a58c003fdd48d00518a4c07d7e2bc00007e2b25c00006ed086030c68403c,0x1ff062c00184f00376824018269301fe0338003ffe9c006c6a92402870ec403ffff1380387463017496201ffffeb092402c730403fd3d0d9800001d8d800ff84923019752301f95db0001d43c00318c980006d0b26028ad2403e217000ffea300e55e0805da4c807ffffab43900a3c1900ffa5806c460035fec001bab4900acb1900fd51de7000003eda31c0000e49d4c0515a4807ffe53e00338452016954201ffffeca92402ed06403c,0x369e001be0fbc00003ffb14a980ac1b900ffefe9c0001ff5dee000375324018974301fe63c00ff618072cae602528e60326ec001d225e0000ffed0b2602ae92603ffffae007cd2608061a5c8079f00dfe01a5c03fe251cc8052594c807fffe9601b129a00c31c900c5b00636016c00000ffe4cea60286f0403ffffd659cc04e550807ffe25ef380000345692018497201fa8e00699e003cbc01a341180a1bb100fffb60076d8033560066c90402a68e403c,0x7e41803ffbc92180b3a4900fd4a7b600000fff268ec40306e8c403ffffd5a5cc05a60c807ffffcc3b180b3ca180ff5918007ff849620178352019ec03c9807f34300070ca480248ec603e1af8003fd7601f34572016845201ffe80c007b16c000dda09005d960806a300e47bb3000007ff34562019436201fe43180007c3bbc000670e8c4032eca8403ffffde1a480558d0807fcde00ffeecb040330ca403c,0xffffe5218c05a514c07e18c007ff92763013649201ffffecb08402ac68403fffef41800365983014735201ffa43000fb33003e4cae6028f24603ffb3c03cd57c0001c349a900c1bca100fffff53982013967201fffff30ac402906a403fff1b7001f62843013465201f61807fb3c03e490e60328ce403ffc62f0003c26ee000070ea8602d128403f966c000ffd098006d12a602e8b2403c,0xd1b8001ed1800ffe50ce60328ca403ffffce1d908056118c807ffffa2bc180b3ca900ff0918006a300ee9e001b23c900bb2a100d2e01984fab000003fd5e58805258c807ffe5f470000c91a0c0659d0c07ffffc319200bc2c900fffff78623016854201fff58039bc01fe52e860330a6403ffffd90dd4805d20d4807ffffa4c3180a29b100ff32c01b29800c980c00070cea602d0f2403c,0x7eee007ff7cc01b9c32900bc322900fa941f00003ffa4b1c100c9c32900fffe77007d4d25c80650dd4807fffe3dec0006b12ce40272ae8403ffffe611d480551a4c806fe7000d792f80001ffe50d5c805259d4807fd07003ffcb91a00ac31900fe4770003ffa1c4900c9a3900fffff48263015384201ffffeeb2c602f2ac603fe48c007d5d801f93672018956201f94e007ebb801fe90d2602af26403c,0xffff6f00cdda550805d9214c807ff8f53000007ff8547620198345201f19570001f084d3800006f12c6402af0c6403ffff28ace402eb0684034]]) (by decide +kernel)

private def q100 : List Packet := ([0x46243210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v100 : Ready 2 q100 := playPackets_sound (bs := [[0x3fcf000372f6000605600300407000019abc900ba49900dd6018d86c0003e24c00dd894c05e5a0807ffffc314980ac23980ff1cc01f487e000712ca4026f08403eaae003ffb026000da148c04d518807ffff76c006b2ce40270e8403ffffc994d0059660807fbff9e0000f0601f26783012458301feff00ffe68d2402692a403ffffdd2608059260807f81f30003ffb06001c942180b292180d0370007ffee712402e70c403c,0x7fff998068ad040330e8403ffffe0994c055924807fb9f98000ff4aec0019c32900ab49900fd57d980000ff7098000d4a1cc052158c07f8ce00fff24ec60292f0403ffffe519d4805a5d50807ffffcc3a980a4c3100fdbf003ffdc6e000e1c8d00658e0807ffffb43a180c33a180fff2dc00c0410f0000072eb0602eac4603e9e4e0003fde52080559d0807d93801fe65803f2b04602e872403c,0xffffe125c8065cd4807ffffb13c180c3a2900fc11800ffee52a602d092403ec8e003fd9e01ab24100acc3900fffff53672019786201ff3ad8003fdca14c059ce48067b00f0ae0018e600dccc007124c602f0a6403fe39c007fb0e6000da4c90055e4c807e3601ffd51d8c065cd0807cc8db00007cfa58001c33a100a3b1900ff0698007ff28534015743201f7ce007d4d1c0006ed08602a90e403c,0x3fa07001ffda5148054e10807ffffa1cb9009bca100fd5600fff08b26030a8c403ffffdd588c060dd4807fb47800fad60e0000c9610c051d64807ffc980668fc3e00000397283016427301ffffeea52602d08a403ffffdd960c055098c066b8031b6f80007d8ce001f76492016843201d53c00325570001f26ec001b943180abc9900ca3007ff0b6006c730e402f2b06403fffec70e402c68e403c,0x1ffffa29b900a39a900ffefc01f2cec001f48592017583201f01bb7800007fcc2a1809cb3900f9ec03fd1cc007d24e1880619e54807f98f003ffa9c1200ca1c100f2601fffc34f8000d22548064d908064960034aee0007c02c00708ce602f30c403e2d75e00003e03c00d21c8c05e590807ffffcba4180a1ac900fffc37226000019cac100b3a9900f953003fff52973015468201fef700fdbc03f092e602ceb2403c,0x7fffe92f0602f290603fd8eab00007fdacc00359623017853201ff383800332c01ff30ac6028ed0403fffe780652b06030f28603ffff5f00e249d0059d50807ffffba99200cb42180fef3003fff76283018473201ffffeea4c602a6d2403fd6e01fe12c00c99e0c0491d4c07fdbfc003ffa2bc180c24b900ff28c01f909f8000646ea802e704803e40bf0000ffe92ce402e90a403c,0xfff7abc001c3ca980a932180fcb0076957300000fe8f800d5a1cc065e14c07fbd3c7800001ffd5ca0c04a618c07fde5800ff61806cb2e4030cae403fdb96001ffd64e0805e190807eee01f3c03fd841c0000cd9648058e5c807ffe692f8000374263015946201ffff3c0372364018964301fbd3eb00001ffe7c00e5a11c80562590807dc4c007fcee00ce254806258c807d86f8001feeb00d18a4c052614c07d158e0001f155600064b0e6030f26403c,0x3ae01cf600e3601bfb6180000d588d005da24807ff76e0078e7000dcd254805e594c807406003fff46952017465201ff3300d178019f9c003842630147653019d7c00357260007ff43652019684201ff4f6003ffa9cb900a1c3900f57801cb07c000362c01fec90a4028f26403f7700fffd9ca0c0619d4807fffd59d0c05d658807c13007ede01b1c2900cb21900ff746007ff5c0357683013986201ffbf00ff156006af0c40308a6403c,0x3ffff86593014687301fffc7600fb42c900baa3100dbb007c389c0000fce01f78263016492301fe99e003ffca3a980baa4900ff677c001fe9ee00372843015892301e0c03fff25673017654201ffffe52ac602d26a403eaa72e00003e1c7800363724019762401ffd1803ffb4b9200ab4b900fffede01f65324015782301ffff64352018754201fffff124a6031286403c,0x3dbc03ffd91f000378624015642301feb7001f19c0380000725068024b30603fffef2e00346753014795201c166000ffe0980357834016784301ffeae6001f56783018926301fea5803fe17c0072eac802cb2e403ff90895800001ff7807d09d8c05a14c807cbd801ffca124c066188c07fefc03ffaa3c980c22c900fff8c01ffe1499005e149007fc2c03fc839c0006ec5060308a6403fffd330e000070926c4032d0a8403c,0xe90ca8c00000ffa4ab0000382653017893201ffeee01c77800d6590806158c8067b00c3278001ffda0c9004d610807ffffa34c180cba9180fff9f00ff62543019672301f09ef0001ffe51e0c05a254807fd6e00ffec84e6030a92403ffdcf0006cf00cab953000006a52e602f0ca403fcf3f8001fe2380364792019738201fee44700001ffe5d5208061e550807f81f003ffa12b180c93a180ffe04b000c459b00007306480272ea403c,0x94e006205b0000ffee528602f26c403ff2601ffcd1a0804e59c807fdb600ffe4c8a6027290403fdcdc007b82ae0000336824015874301fe536003fc5b0068e72402ea6c403ffffe0e49006495cc07ffcd7001efc0368543015437201f59c01ffd60c006872ce402cf128403fd60c007ff54783017496201ffdb6600184f00354893016485201f256580007fcc0f000397524012896301ffff64e00684ec6026a90403c,0xfff793ee60000064a8c602ce4a603ffffda248c051964807c47007fff0eb2402af08403fffa5807cd1d8804d5d0807f9a2c003e2f600378324016794301ffff8ec019ba32900b4ba1900fde01cb3e000e03c0073e05700000e5d89004a5d0c07e6efe0001ffda15cc049d90c07fff6cc00e1590c0619cc807fffb9803f08ec60306ce403ffffe1a4900524a0c07ffff5bc00708724032c6e403c,0x3f656007fb93cc000354823014976201f03e0061fc00d87c9c00006a8d2402a6e8403eadce0003e90c0018ba38000da495004d224807fffe03006ad26e402ad286403ffffce164805a5cc807ffaf6000f8b600f933c180c2b9180ffe97c00c5a4a600001b9cc1009cc3100fffff76534016789201feaae003fc6cbd80001b92c980b2b9180ffb4ae0007ff79824018576301ffffe508e602e48a603ebb00ff5e00d343000690b2602af2c603c,0x3b3c03ff99600c9520c049e50c07cc158001ffd4b0072c6ae402d2e8a403e70d60003ffcb3a980b4c2100fffff78324018967301935e000ec99c0007ff8cb8000e19cd005660c807ffffabc1900aa41900ffa8160000fe09800c9a50c0651e08073d803cfdc001f16c01f56972014735201ffff40c01a4b3980a42c900ffff9fbe000e5d9480660d4807ff8498007b399c0000dd224804d158807ffdf6000fff0cea602a8c6403c,0x3c0cb380000e96019cde000d95248064d60807ffffabcb180a344900ffe4fb000f066001a429180cc2b100ff87c003b7807f93a3180c3c9900ffed8001cc19380000ff75362019475201fffff3068e402eb08c403eb700fff0180376453015674301f0bd0e000063fc00d29655800001a4b4180c24b180fb99cb80000ff5c03eb06480272ea403fe4601cb7003e05f0001c322980abc1180ff00dc001ffb13000d1a2480521e4807fb89800ffea48e602b2c8603c,0x1ff73c01899e000e196480658e0807efd801ff8f803e90e6a402f30a8403fffe8ac00e1498c05d914c063d58003e82bb00001ffe1098c05d5a4807fa0e00fff2ca86032ce6403ff9d58001ffdcd608059cd480636e003420e0007ff92643017938201ffee3007fa9a49009abb100fffe2dd8001b1cb900ab43900fb9b800fffe4d51880519e4c8067b00d6670007ff76823017864201fe8f3180003e73060003ea4ce6028ac4603c,0x3a8c03ffe2ff8000da0e48055a50806343000daf6001ffd1a1c8061d14806ff00ec3c007ffec6f2402f0ac403fd87e60001feb5d6f80000346953015674201ff2300ff69873018756201fff9188e0000e1255c80654dd0807c43801ffd64a0c064dd0807fffcef0070cea602d126403ffffe4e09004dd89007d6e01fffb4c2180c39a900fffff67952016853201ffffe48b0602e730403c,0x3fe7b00c67b99800001924a980a4b2980ecd70007ffec712a402f270a403ffffc9160c049610c07f9d7c003fc44e380001b142980ca39900ff4bcf1e000007ff26973018762301fe81803ffbb12980b3aa180fae4f8000f23b000620b000c9158c054990c07ffffacc3900b44a900fffff24763018463201ffffe9126a402f0ca6403ed531c0000ffe48d060330ea4032e7c001fffdb700068b2c6026ad2403c,0xfffa5807e4d15c805219d4806eb00fff0f26a4032ace8403fdd630007f9e01f5498620169785201fffff28cb040270cea403ffffce55d880565cd8807ffffb3cc29009b422900fe8370003ffbb42180bc2c900fd301f00003918063ab2dc00000e0a54c055a50807eab6001fe1a5a5600000379853016745301fffe4f003ee730402ae68403fff35c01bc9c100bc4a100fb59c980000ffe4b2e602b08c603c,0xfff1cc01b3c4a2900c39b22900ffffb7c035893720135496201fffccc035937620198675201ff56c00fff2906a402d2f064034]]) (by decide +kernel)

private def q101 : List Packet := ([0x46343210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v101 : Ready 2 q101 := playPackets_sound (bs := [[0x1c216001fffb4bc100b4b9900ffff5a8c600001c1a9200cab1180fffff69324016487201ffffeaec4802c8ae603fff601f33c7160000072f048032a90403ffffe18a4c04d59c807e606001fe837000fc9b1200944b980fffff65892014938201ffff41c01b42b900b4a3900ffff83300378634012847301f5c337800007ff78643018462301ffffec48e6026eac403c,0x7050d600007cdb38001aca1180c4ab900fd3ec2c00003ff9424980c9a3900fffff46753016479201ffffe84d26028d2e603ffffd099cc055e08c07fff4b00fa4a9b1009ac4a100ffffe840c000368524016584201ffe700ff0077c0001bb4a180b1c2900ffb3d60007fa2a4c000357463016742301ffffea8e46032ace4038c78006fff000e3601d5de000e0c9d0054c9d007ffe4b803e8eb06026e8a403c,0x3cd600e57006672b8000348523019387201f0af8007ceb801bb19200c2a4900fffff387520158932018c07000384b001ffde548c04d61c807fffe28b0006ac8e402e708403c5c01f05c003ffb4a4180acb1900ffe1d80385e006724a802f08a40328e0069850c0000fff0f26802b2f0403fd5700771e003057a5800006cea6802ac68403ffffe16588056618807ffffbac3180b429900ffe97c00d82f000730486030d28403c,0x1ff733001b6a58000da5d4804e5d4807ff85f001feead060306e8403ffffe61590051cd4807f864c003e416003eed04802f2a8403ffffe0e54806250c807fffc27801944a9809b42900fffff85493019753201f55c01ffe44c0072f04802e72a403f2c01ffa4a8fc00000d948d0052594c07ccb007fffdc01ba43180c9c3900fffff6793820163975201ffffeae846026cae403c,0x1fffc13006f1248024f12603fcdd5e00003f604b0000dd4a4c0651d4807ffaab0019a2c00357634014867201fe8d98003e4ec00f9a3ca900a349a900fdf56000ffeebb000c9d90c055d0c807ffea300fbca4100a29b900fffedae001f29473019825301ffffead248032e70403fe77007ff78253018697201ffffac98006ae9260330c8603ffefc03ddbfac00001ac12180ba9b100fca5ae0000ffed2e86026a92403c,0x67c00ef828600001bd600ebe01cc31180cbb2900fffff86492018473201fffff0a92402cb2e40328c01b37a780000ffe490c6028eca40381e006b700ffc9806f264802e84c603f201c000fa3600c9e24c051e08c07ffff94bc180b42a100f74b0007a3079800003ffcbc21809aca100ff08270001fd0f001f48953016749201f527001fffb43a900b3ca100fffff96853019284301f046cc0001963003ed0f2602512e603c,0xeb8061ecc8e000003fe03c0064eb2602c4b0603fdd601fe7fd70000e59e0c0559d0807ffeb96003f28ec602a8f2403fdad801feec7000d95d0c04dda08071bf000deb3c0007ff67592018573201ffffe6ad2403092a403fdf3007ff89234014657201ffdd8980003f6fc00f9cb2a00a344900fffff8396720196347201ffffe8ace4026ac8403ffce01ffdd5a0c0560e4807ff1e00ffef28c602d308603c,0x1ddfcc0007f223f00006f0ac80290ce403ffffde151880515a0c807ffffa1cb900ba43100ffbb807f9a3800d58dc805a25080784c00ec9b0007c653000706a48032c4e603fffe31c00de560c05a5d4c07c6bb37000007ff28493019436201fe5c01ffd90e4805da54807f8b6a300003ffcc121809ca4100fffff68952017864201fb16007ff9cf8c0001bcb1a00a342980fa53003f3300ffb006a4d2602712a403c,0xffffde09500518e0807ebf007fc31800f932b980c293980ffecf00dabc006712c8024912603e000c5e000003fd0eb0006b24e602ed06403fe0b007ff83964014596301ffff197c001c3b2a00cab3900ffffbc46000e6158c04d51c8068d803fccd801f9300389562017635201fffe14e2e00000da11c80655d0807fd2c03fe9d4f0000686f24026a8c403ffffda150c04e250807dee01f28c01fea4d26028eb2603c,0x1e76b9600001ffe18dc804d194807fe4c039ac01ff6ad80000e1d14c055e18807d78038fd8007ff24653013647201ff9dc001ea3003f3f360003f28ca64270e8043fffe5780389743019748201feff00f9de00fba34100cba2900fffdd15f000068eb260306ca403337800640960003ff3ac006490e602c6e8403fd166001ffe5d14c061254807ff0038007da608c04d51c807fff9d600392873018695301fedf00ff4338006ac86e4032690a403c,0x1ee42c0007f5ffa600001c2ba180cb12180fffff86572017896201ffff32c01b42c900b1aa100fffb6eb000003fa180348253017854301fe3c01e9c03e123000fab9c900b1ac100ff15f800643b000f04e001aa3c980b43a100c25b8001ce518000de1c00608600359863019785201fefdc00ffdcc01cc21180ac49900fffff89643013749201fe98e003ff0578001b9ac2100a3ac1900fac54e0000fb2638000d1660c055d0c807c04ee0001ffc470068c4a602cf04603c,0x1c0f801ffe3b006ae72402b2e8403fbf00fff9f00d189cc061a54c071098003956007fa5300328653018467201ffbf860003fd1b30006652c802b2c6403ffeb600f9ab1200934a980dcb801851d60000f9577980000da61c80565d0807fffee7007284c6032c8e403f5718003ffc1baa100b3a9a100fffff78952017843201f51807bf00ff51806ca6480324ec603fffff4b000c95d8c05a254807e655af000006f700cb88a300000672d0402f2b0403c,0x7e57803ef700fcaba180b4c3900ff15b001ffec01f68243013987201f0398007ff76593018467301ffc83007cba3d80000343782018734201ffffec5306028d2a403ffd69800d81c006a8d2e402e72ac403f6fc00fab60018e600da549006591cc07fffe71c006f05260292e6403b1807ffd16007d19e480565cc807fffea1801cc2b980aa34100ffee7c00fbc780019abc900a2b3900f81f003fe401c00070cea6028ae6403c,0x3f206007ff45283018572301ffffe492a6030ea8603fffe7b00e5d60c055a5cc07faed800ff0ec01c9abc100c329a100ffc7930001ff3780394283019468201fe7fc00fa5600da0dc80611d8807fe4c03faf55cc00000dd4a0c065894c07677000c857b00007dd0df80001cb23980ac23900ff37c380007ff42963018694301ffffef2a68028ca4603c7c019e1d2600000c5b0066160039465301846720198f00351fb0001b7c034b8064c8a6026cf2403c,0x3a3600ffe4be00367392015863201ffffe8b2e6402930a64033d980064444600003ffc39b100bb1a900fffff58692017485201fb0580066ac00cb16980001a9cb100a341900ffff8147000382673015842301fff813003e6cf2402ac90403fc77007fe0c0397463017465201feeb00ffeace4602730a403ffff0be00359624013598201ffffe8eb24030ca6403ffc4e00e5970006cf06402eb06403c,0xfcef30000f9de00fc212980bca2900ff4e3e0007fa3007da1d4805d4d0807e1de001fffb439a00c9c3900d4601feca6003bc7e0006c5126030f2a403e8f6003edc0bf00000c9e50c054da0807e1a0d600001f24a8e0000670f2c402e86ca403e0dc00fffe0de48051a60807fdc7800ffeb12e402ad2e403ffffcda09005a4d4807f87ee000ffa0b6000730e480270ca403fc97007ff92683016582301fee7803e7be003eb04e6028f2a403c,0xfffea180357682016395201ff69c00ffc7e006912ac40286d2a403fe87c007cb3007e1cc900590a0c07fd8c03fdee01cc32980c24b100fffff85472019356201ffffeed086032c90403ffffd8920c05da10807fffc45600194b398093aa180cfd801fddb001f36524018697201fe1d803ffa339a900bb2c9900fa2b82c00003e5296000358973017539201ffd700ff61806b2c8602e90a403c,0x390dbc0003ff9ac1200cb41900fdd65eb000003ffc33a980b229180ffb8c01869800e1d45c00006ac9240326f0403ffffd219c80514dc806658039ac01ff5f00dd158805d20c807cd1b8001fff9c32a100c4ba9900fffccf4980001abcc180ac1b900f9636000ffe70ea402ad06403ffa8b800d9254c05e614806da7000e9a6780001ffd2494c05e0d0807ffffb24b900cba9900fffe4fa6c000068e5060312a4603c,0xfdd3d800192fc003eb0c680312a4803fd4a6001fe7b00d1a5d4805a0e50807ffec0325c01af164c0000339672014976201fe3eb30000ffb1806a8f2602e92a603ed46003ffc8f00385972015346201ffff76492017896201fafc01fffa293980c4b9900f76f0006b7560003fd700e149cc05da14c07ffffba34900a329900fffff6834520165483201ffff4c3001a42b900cac2100fdc3c9e00000ffe8f0a60326b0403c,0x25e6001e052b00003ffac9bb100cb21a900fffff6978420189764201b9b800efbb8001ffd20d948065e150807ffffa44b2900c3a32900ff293001ffde259080515e0c807e7b007fff2ad0e402ead28403a5807ffe31b000e5208c058e24807fff6300fb492980b1a4900fcb038000d8601ffd9e49005951cc07ffffcb121809c2a100fbf0e000ffe5f80328463016594201ffffee50a602ce72403c,0x1ffffb2c3c9900baa4c1900fffff9536720189457201fed46003f0e160003eea68c402cf306403e3177300000ffec8f0a402a8d064034]]) (by decide +kernel)

private def q102 : List Packet := ([0x46443210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v102 : Ready 2 q102 := playPackets_sound (bs := [[0x3f13370001ffe5160805520c80739600315c1c0001f3426e000064a8e60304e8603337001fb5ac0003ffca32980a2c3100ff433c001c23003a8980070ace6030f28403fe57007f88e00de090c064d18807d51801fffcbb1a00a49a900ff8c18007ff35624016384201fff8f0072dc00da0c9005d58c807fffc77006e6b0402ce8a403eaf5e0003ef700fcbc2180b3a9900ffffaa3c900c3b2900fa0600ff5a0e0006cf12602b12e603c,0x1ffe54c00fb3ac980c314980ff9ac01fcbc01f94753015984201ff4f6003b18061a600349263015984201aef003fd6d30006c6a480292c460379e007110c000fdbc0372534019574301fbfde0007c1130006f2d084032e8a6403f77803e4bb70000e4a18c050e58807ff7f8068b97800036573401598320189f003aa470001ffa0770000da0c9005ca10c07e8f007ff446006a48c6026d0e403ffffd9d50c05658c807fe2f800fff2cea402d08a403c,0x7f0b00ffe8ad24028ca6403ff0b000ff0eec001bb24180b4ba100fffff9c0387263019524301ff35ad800007fa8600da5e0c059148c07ff2ef001a806bc0000394873017965301f46b8007ffee00fb2bc100a4bb100ffddf001ff9c7e0003287630149872018226000dc4d8001ffd58a4c060950c07ff5c03e7807f53006a8ce6026cb2403ffffd4dc9004a11cc07fd5b003fef00fc33a180bb2a100ff7b38006f760033bee0006a4e6802ec90403c,0x7fd03007d25c8c06611c807fffb9803ecb126026b30403fca30700007dbb0064ece000328593014965201fff90fc003eea92602c86e403ffffc9218c04e518807ff9c03f9b00fbb29a00ca3c100ffb57001feabc00e515cc04a518c07f8f070003eb807d03800362753019683201fc458007ff1465300001c214980b44b980ffe453000e64dc0006ea648032eac603fff43c01f3568720198654201f0938006ff00fb3e00deb0070c8e60306b2403c,0xfdd601f583001aca39009ba3100ffffa75800d1e54c04e1508077ce003f6e007e9385b000006d30e602af30403fedb007fe9c039348720134986201ff7ef000fff2f048024b12603fffe72c480330ae403e5f98600003ffb1bc1009c2a100ffffd803fca61cc0514e4807ffffa993200a342980ffc1807ff95782014675201ffd3dc0073ee00368952017593201ffff6ae006f264803284c603c,0x7cd0c001f99807d15e0c0661c8c0623803e53001ff1b00e509cc04dda48070b00fb570007ff79453016974301f95c01fffaca1180c32c900ffffbfc0398624018456201ffff16c01cb3a980ab12180fefc03ffcc32900c3b2900fffff82954014763201fffff780650ac603250a603e8318003ff8dae000cd60900618dc807c9d801ffd9e148058e10807fd2c03fee9c006512e602c6f0403c,0x38913c0003fc3f700072ad060330ea603fec96001ffde4d8805d254807f5ab0007fd1c0378392017593201ff59803ff27801b41a900a329900f3e01ffe95f0007cdd608064d14807cfc00ebb8ec00007ff59834012745301fec300cf8b00060882300000d0e188061d58807fa73c003fff601c2bc9809a3a900ff7b4f80007fe4e300034796520154783201fffd803e95803f248c602f284603fffe0c5800345783016473201ffffcf806ec8a6030cea403c,0xecf00fffd5e508058e10807f69e001fffcc232900cabc2100ff55c01f8ae00684f0602e8ac403fedb007fb1600dd649004921cc07fe6c03ffac24980ba1c900fd6e00fffd61e4805d96080667c00fffe25490051a54807fffe5cc006d12a60324ca603067001aadbe0000f92b800d149cc061d64806ff00fffe4d49004e520807fb0be000ffe4d2a602b28c403e50aab00000ffef08c602a8c6403c,0x3fff96600e595cc049e18c07f8b4c003fdb380193ac180cbb2100f9d801f359b80000ffed2ea60326ce403fd4b007ff47293014375201ffffea48c602ae72403fc6dc007f9cec00396452015683201fed6b000fa97800f944a980ca32980fbe218000fe2cafc0000369843017348201ffff8ec019343980c322900ff4c7001ffcd1e08050e14807f83700355cc001dd6ab0000376582019874201ffffe6930402a906403c,0x7e41e003fdfaec0006690e402a70c403ffd46001f9ac01bb211809cc2100f88e00fffdd8e480558dc807fb836000ffef04a6024d28603fec5c007ff96872019657201a0600e15ee0001fa0e007e151c80619d4806ad7000feb007fcae00dda48c04de18807df3007ff65793015387201ffffe8cea602b126403fddf007f53007ca54d004d95c807f83f800ffe6ed0402f06c403eb4cc300000fff08f2c4030ad28403c,0x746c01fff4e01cac21809b4b900fffff52463015967201fe95803aac0199600cd5e480561a4807fdc600ff3c380068cea60326ec403ffffd8d248055ce4807da203000070b00fc23c980cc1a900fffff87923013849201f1cc01ffd255cc051d94807ff49e006c0e00362753018374201ffff77b70001c3acb100bcab1900fa8d70003ffcb22980bc9a900f99388600000ffe4f2c802e6b2403c,0x3ffff64372018375201f5760075f00c4b6001ae7bee00000e4a0d00615d8807e8b05600001fc45700019bb4900bc49900fa5abfc00003fc2d801cc12980a34a900f83b6000ede0182d77e00000e1890c0660d8807fe1b00072b8034af001bc22980bc21180fa99800fbdc03e92c460328ae403fff7ee00615d9c0000d164e0805a1cd4807d59e001fea01800363924019674301f1a42600007ff249800019aba100a2c1900d73c006cae980003ffb424980c9c2100f82e00dbe01fed2e48032ed0603c,0xeeac00fffd9d60804d91c807c0458001b3c0310c74e000006ec724026e8c403ffffd1a5cc061a54c07fc9b00340760006485b0000dd60c806610c807ffffbaa1180b44a900fffff3897620137895201d04e000d01de0001c3f0036338006e8d26026b0e403ffa7d30003d2d7c0001bb1a900bca9900d0b801b03c003fa050c0000e50d8806560c806398033a49ec00001ffd1e24c059d64807ffef466180000334972019734201ffffead2e602d0ea403c,0x1ffff9c33900ba41900d7601b5f0b600000fbe600cd920804de14807ffe81803e8ad24032f06403fcb3007fa6fe000da5d5080659cd0807ffffb12c180aa31180ffe41e003ea4ce602930e403ffffd9660805e10c807fff61cec0000e591cc059524807f5c3780001bdc03d9730001c92a180b242900fffff3c0339472013586201ffeee01db0ab0000336782017638201ff9300ffed0ea802e526803c,0x3ff24600395a278000064b2c602930a403ffff61e0036538720167945201f0ec01fffa2c9900aa31900ff59b8007d43007dd4c9006495cc07fff9780356472019685201ffd0bb00079bc00d4da0804d1d4807c84ac0007fb15800e1508c0610d8807c4658001fffacb4180ac3c900fffff42583017389201fea4b000f9ff003eac8e60330ea40395c01e46c003d2180062fe00347563016547201fffff3084602a68e403c,0x1ffffc943180ba1c900ff25c01ff1b00d1d58c064a14c07f88e00ffeb08e6032eca403ffae01ff24600365273016574201fe93803fc5e003ed30e40330ac403ffffd6259c804e1e58806ab803d6760007ff84973016534201ffffec69040328ce403e69803e60c00f0af00072ec4602a70c403503001bac03f5f00f9abc900b9a2900ffffd7c03753920197482018c70032e3001f70a60007290a402c6e8403c,0x3ffff48653014365201ffca3801b8be580000d5259c8054dd90807fc1600fe4f003e4b086030d26403fc3b0065f8032f5b8000704ea6032a8e403ffffc91d4c0615e4807ffffa4c3100ba49900ffff81300345963016452301fffff04ec60312ce403fcddc300007b3803fc9d20c05a0d0807ffff9e01b1bc2900c2339900e72c006cac00c3b00647f800398463018653201ffffee530602f2d0603c,0xff53007f94600d5e608051d60807f9ec03eeb00e8e01bb12980ba34100ff22e007d07006eca4802c872403ffffd49a4c05ce10807fffbcc00fc324980c392980fffff9348720167534201d6e00d65bcc000063fc00e211d700000724ca60312e4603f7618003c7e00663e76c00000dd5a08054dd8807ffffcab4180abc2180ffebb00d69aec000072b0860272d0403ec333f8000038a1c00197adc000345963017483201ffffecea480248ca603c,0x3ffff92654018926301ff758007ff230b0001ca1c29009c2ca100fb5e00ffa86007d21e4c055da0807ff601ffdee01b412a009c3c900ff2f6007f934a980cc21180fffff86573014962301f02460007c564d80001a1c3900c3b2900ffff8ee00e6194c0565a0807fffebe0194aa180acb2100ffd9c01fed7180034378520145983201e4c03756007fa93c180a2c1180fb7093c00003eab803e5306802af28603c,0x7ffffd8070d28a403126a840325c01fe41803ef2a8c402f308a403feb8e001851800fabcc3100bc4a9900f73007d76e0003f3d380038354720179634201fffff0ea6c4032c6e8403ffffe10e54805e54d0807df9f0007fc8c0378462018693201e4c03e1a48dc00000feb007ecde001caba180a2c3900ff42e007eb3007dc950c0615e4806abc00eab7e0001ffe19d4c05e508c07ffc3b001c0600de50c805e10c807c3aa23000006f1b000ead9dc000066d2e4028ac6403c,0x1d9f007ffece6b28402c8af26403f79ec000f9588fc000035847620193654201fec7c00fb8e001b3f0035943720147983201ff3807fff0e6ac402ed08a4034]]) (by decide +kernel)

private def q103 : List Packet := ([0x46543210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v103 : Ready 2 q103 := playPackets_sound (bs := [[0x3fffb5e00d64990060d24807efd801ffdabc0066cb24028f0c403fff2134c0001f68752018673201ffffe72d040328b0403d3807fff4700e4d148056190807fce01ffee9f0006b0ec6028b2c403fc07c007ff29783016487201f929d600007ff79583019453201ffff1cf60000d65d8c05619080677803fff43792015378201ffae007fff2a84602a70c403ffa8270003c2c6b800006a8ce6025308603c,0xff7418001ff249c000cd5e4804dda0807ffffb1c3900ca43100fcf658000fff4780374283014573201fe51803ffa344980c22b100fffc688cc00006f28c603092c403e58c00ffe343000cda24806191c807fe8600fc6c03ed0a460308ac403fc20c007f959800d609cc054e108067b00ffff9cb1200ac13980fffff97523019837201fffff28b0e402e692a403ffae01fec6f0402690a403c,0x1c9e3300007ff68423014685201f51ca5800007ff75463012674301fffa5c03f270a402ac68403ffdef003fac01b422980a429900fffdad801f86243016972301ffff73c019bc9200abc1200fcf2fab000003ffc92b980ba1c100fddc006e9430000ffee9046030f28403e9700ffe7b00e1ce548061d58c807ff03e00797600374592013865201fea1803fcaf2c600001bcb1180a2b4100ffffff08526030c8e603c,0x1c022afc000007ff28963014678201fffff048c602f308603ffff6d80359273015827301ff3300ff0a5800724d060308d2403e67230000fff0c52602b30c60307f001da4f0003b7e006f7ec000dd8a0c052158807ffffb9c32100c23a9900fffff72564013587201ff8b803fdf3801bb1c9009ac3100fffff53824013645201c9b0039c799800007d223de00001a144980ac39180fe386000ffee4b2602a92c403c,0xffa4e00cbef00068d2a6028ace403d460078fca5800003ffcb24100b241900ffffa8c0379263017689201ff6cc00fff04926026c8e4031a6006b3803e0bba7800003578962017395420197e00d2230007ff78492015347201ffffe4e6c80308ea4037e98007fbc00c4070007e165cc059164807ffffa3b4100c9ac100ff51807ff48673015793201f2a6007ffe52ca602a4c86037ee007d13000ffeceb0402f2ca403c,0x1ffe85d800389532014953201ffff556e0007304a6030eca403f3300fffce1a5c805e521480741c00c160e0001ffa700d5a60c0561e4807c739c0007fa2f00397853015694201ffbf00d53d8001b8f6780000d4d89004d524807f8fec60000ffa5dc001b14c180bb2c180fe9c03ffd5600dc98d005e254c07d7e7fc00006106003ece52602ae90403feb30068ac00ff69842017964201c07800e3c3f00006e4e003d1270001b4a3900a29b900fffcdff700006b08c6030f28403c,0x7ea180070460036278300001a9ba3100a4bc1900eedc006984db800003f059800348263012764301ffffe6d2e402d06a403fd5fe001fe0cc00e5a150065c90c07aa7000f6ad8e00001ffde1490064d14807fe4c03fd46019434980b1ba900ff107001f5b807de190c0515d8807f53007ffee912402eb26403fc6c00fffd94e48062514807fd6ac003ffcb39200a2c9900ff4bfe0007ff64923019346201fffff0eb24027128403c,0x1fffe700fac31200baa1900ffff98f00367893018769301b1600e15e93000007ff67382014653201ff662c0001ffda520c0565d8c07ff5b807fb29c3900aa4b3900f87f21c00003fe6b006eca6402c8a6403ffabb003082fe00006ea8c602c68e403fff1e00e8f0f3000006ce64802ecb2603fe3b007dd601f96573013789201fffff3806ca90602b308403ffffe5d90c0550e0807fc4a30003fcdd72c00006a8c460326a8403c,0x3fff2601f9385620184573201ffffe8f3060250ea603ffffe5610c061950807ffffc9431809ab4900ff5fd380007eb7007e1649005e1a4c07fcde00ff8d80730ce4026cae403ffffd1da08061d58807e4601fffa133980b4aa100fffff6359720163784201865e000cb3007c09801f96543014679201fffd1c03e92ca60308a6403ffdb600f85c006b0ec40292ea403c,0x396e4f00003ff94b9a00c249180fffff49872019764201cee00faedc0007ff86943018659201fe93803a0e00791d58000384293019276301ffffeb0e6c402c70a8403e9700fffe9bb0000e4a14c051894c07fcee00fff0cb2402eac6403fc75b0007fde01f84573013769201fffff0cb2402ce72403ffffcdd20805921c807e4eb0007ff65243017452301a0c6000eb9801c8dc0032031f800007306c402ad28403c,0xfd95801febdc001f3596720193476201f574fe00007ece00347bc001c9b1200bb29200fe7c03ffc06f000369273017926301ffec601fef0c6802ad30403ffffe0994c065e10807f84870003fc2fc006a692402ca8e403fd62f8001fe9a0c000d5ca0c055c98c0684c00cebc5b000007ff85973016945301fff8c3800ce1d58805a4d14807ffffc313980ab12180c803c0007b7a780003ff93c9a00a41b100e8fe0018059c600000fff0d24802b052603c,0x3f3458007ff5893720147893201ffff7369520147835201f6fd9300001ffce115c806124d8807ffffbb1a4100cbc29900fffff9654720185743201f2e00c3f3700007ff83492017635201ffffe6e92402ae90403ffffe50d8804d1d4807ca7c0068e5c000d8c4580001a4bc100c349900e4601cfbf0003fe09800375293015769201f2cc01ffd96508059d50807feb007ffea68c40330ea403c,0x7ffff2ae6803308a403fc25b8001fc9e007e165cc05e150c07ffffc4b1900bc21900ff26bc001fe9cf000da4e0805d4d88076d803d862c0001f606007da090c050d64807fece00ff6bc01922c180c239900fffeb99e0001b291a00b3ac100f3e01ffc08d37000006f3086a4032cb0e8403ff73007ff9647520184735201e4c034aec001ffde592080551d8c807ffffcb2c3900abca3100f41b8001a21800fff2e6ca402e9126403c,0x3ffff48672017693201fec5803ffb214980c233980d83dc0007bbe003ff92a4980a4b3900ff55dc001fef9c00cd9d0805d590807ffefff8780000359263018425301fe7b00ffea708c402ac708403ffffde514805610c807d774c0007ff46593015867301ffff6b800d5218c05a4d0807c73007ffe4ea8602ac86403ff1f006878036180686b2402d06e403a09c001dc1e000ff4b80704ca602aec6403c,0xffffdd9648051d60807fffe346001a9bc900a32c100edb006f3c00ff473001c492980c1a3100fffff8436520146783201fbc6007ffe873040312e6403fd700caf006753800385435e00000724ce6028d2a603ffae01f3ae007dc924c0519e4807eee01ffd438003eeb268024d0a603f0b00fffe0958c05a548c07ffec8e003ed12a6026ce8403fffffee00394823019742301f41a380007feff0c0003f290c602caf2403c,0x1fffd6e01c2a39809abc900ff61807ff5943720154786201f7cc01fff8f006e87040286ae40395c018065f600000f87600fbb12180cb24100fffff56892019857201fffb001ffd1a60c05cd24807ff6af80075580362793016583201ffff32c01c324900a29c100ff337001ad9800c07801c32b980a9a4900ff20b001ff72600368593017486301fffa8c03f2cea8032ac6403ffff0f8006b0ec6028730403c,0x1dac00c7e70006fdc00fd211600001c3a3100bcc2100f87d5ff000003c7c01f46753018563201b71e000d9c460001ffd5d20c064a1cc07ffe41803eb2f040268ce40353d8006683b0000f84a7000394263015796201fe4d600342aab800006cb12402d270403fce1801f222698000072ea46026f28403fff1d3001f59473019483201ff1de003ffb922980ca31900fffca3007d59c90064d60807ebee0f000007f81f00384623015349201ffffdf806c72e40326ca403c,0xfff5ec01f28693013547201ffff05c01ac33900a4a9900fffff98654012593401fed7803ffd0c006b30e603128c603e8f6003e078ee0000386473012896301ffffeb2ec80270c4803ffc25800c6407c00007128e4028d2a403e19a57800003fc4ff000704ea602e924603fffef3c00e09d4c06558c807c5eac0007fc9b00384653018356201fcf807d5e0c0006926a402ed28403ff81ec003ee72ac4026f28c403c,0x1eab007fb03003f0e52602ea70403ffffdd914c061e48c07ffe4514b00000dca0d0064920c07fffd092e0001923a980a3ac900fffff92583016438201f0a7001fc7c01a412980acbb100c97006c46003fc10e000384973015347201a0600e08860001fea300e15e4c0655d0c07fffc780382693019752301983003ffa5c034976520179435201fffff052a602870e403fffd5dd600006a8ec4032f08403c,0x3c6f2980000fff2ea48026a92403ee4c00fffd1e60c05590c807fb192c0003fc5e460001ab11a0094aa180fffff79624018947201a9ec003938136000007ff52673014635201ff3ae003ffbacb180cc12980ff99807facf800d91d4c05da4c807ffffb239c100aca1b900ffbc03fff97284015973201dbc03575fb800007ff62793019862301fe24c00fb3b7000372834015749301ffffe692a402e728403c,0x117c000fff363000faba4180c29a100fd79eac00003ffb2cc180ba34180ff67f001ff4e007dd524c0558e08071d803fffcfb001ab3c1900cac39900ff875b0001fc77001f62853015497201ffffe3c01a12c980aa1c900fc6c03ffbafd8000ce550805d950807ffff9a3c900aba4900fa3bddc0000324e0073a4f0000e5a08c065d88c07ffffb44b980cbb1900fffc1ee001f48793018763201dfb00341c01e16c003e872ec402926ca403c,0xffd598001fe232c000cd650806158c807d03007fefc03e52f0602e904603f6f00ffe04c00d1a54805660c807ffffbb4c180ca2b180ffffb4c2980ab1a100ff9818007ffc2c00336942016754201f12b0003361c001f0a0df00001cbb4180c943180ffffb429a100bc249900fffff86493018947201ff8658003fd73c006f04c602f2a8603fc2fc007ff48962018654201ffffec91240270c8403c,0x7fe854f9800001932c980cac3180fd607c0003c9807fb00e251cc054918c07ffffb1ac900acb1900d9f0077809b00000fdce00fc229b100b22b9900ffa7003fcde24804d164807d87af600001fcd807d9ca4c061158c07f95fc003ff9234980bcb1900ffff3ec00730ea4031268403f1b00fffd89cd0055da4807de8dec00007ff33dc00006a49260306ca403fe9fc006b700ff45293015439201fffff0a6c8402c92e6403c,0x3cd801b99c003b1700199c8c000369853017963201bdc03fff57864015896301fcc5c7e0000072b380034529b8000064f08602ae48603ebca5e00003fa40d780000398573018746301f83f20e000007c2a5c0006ec506030ec8403ffd1c007ff48753016845201fe945ee00003f08c00fb14c180cac2100ffff9b518000d219cc8051d94c807e7b006f5803e8ac00fb9c9200c4a9180ffeb9600363730001bac1180c4a3900fffff86943016483201fed7803fe12b0006528e60292f0403c,0x1ffffa12c180a93a180ffe5bf000f17006c4b2602ace4603fffe77803978635201356984201fef9c00ff9435820167495201fe0a6003e95b018000033594720156374201ffffe6a92c4030eca6403fff119600067092a40328f06403fe27007d1ec00692e704030ad2e403ea62c000ffeafb000d15cd88065d214807da3c007ffdf8072a6f0402f308c403ffffe1159c806118d4807ffe056003ee68ca402e90a6403c,0x3ffc67006a926c4032eb064030cce00069eaf0000fd1fc00397563013694201ff66c00ffe4af060286b0403ffffde5490061a50c07ff785c001c8c0359723014589201fffa54230000353724017936201fffc8c03ea68e40308ac403d4c01fff9de00c9cd50055a1c807fb84c003ff79801aa44980cab2180ffff9dd4c000369523018576201fe09803b8c01e5858000cda4900591d4c07c0ac0073ee003cb0780006cb28602a8f2403c,0x7e24f000ff34c01a3cb180b2c9900fffff64982016458201feb700ffeb0d26028cf0403ffffc9618c064e148071af000d7cf0007ff56792015873201fa3807ff083001933a980aca3900c77007683eb00000ffadc01ab3a180a3a9900fffdfe01f73524016859201ffffeeca48032b08403ffffce6090058e10807f27801fff94c3180bcb1180ff898d80000ffeed3040268f0403c,0x3ffff72983018357201fa7b001fff7e019cc3900a4c3100ff63ccc00003ffac3a1809c32900ff28e007c5b007d651c8058e50807ffff924b980b42b980fffff25893014876201ffc07c0078998b00000de514c055da0807ffffbc349009a33900ff85e007ff7c007d649cc0551cc807ffffb3c1a00bab4100ffffaf600ce11d4805d920c807fc8c03fc0ac0072af0402ac90403c,0x3fe598033847700001acc3180ba4a980ff2c6c001fb4e007cda54804de14807fff600ffd56007308e6032cea403fd95801fff9a70000c9e18c064990c07fe5e00fff0c526028ed0403e3cf000ff863c001ba31180c3ca100fa3600fff6d80389372017384201a8c03537c1c00001ffc91e4c04da54807fffd14da0804de610807f844e000f8bb003ec53060312ec403ffffe0d64805d5a0807c3906600001ef5e000c6adf000064cf060328d0403c,0x75bbac0001fffa7c0070ce4802c72a403ffff124c602d04a603fffe08600349863016745301ffabc00fff2eca8030e86403fce6f0006dd803cbec001ab13980cc23900fd0b8300003ffd227c000354863014865301fe5ec00fff0e8ac402aec86403fca6c007f73007d2588c04d224807ffffb229180b3ac100ff46fc001ffd962480550e4807ccc701c0000062ac00f4f9ce000019234980b3a4900e27007ffea930602ad26403c,0xfe3601f126007c9da4c05518c807fff9c7e000342573016847301f28e007fee600de560c051e2480658d80039629d6000006a580307f001a94b180b41c900ff09ac001ffd194dc80655d8c807f9f3b8000fbac03ed28a602e8b2403f0b98003ffaa31180cbb1900f896c003af807f923b180b1ca900ff2d7001ffc9218c051d588067ebe0003a40c001f13f001f89472013547201ffff67482018967201ffc6a780003fdf4c00668ae402728a403c,0xf44e003fddcc007da4e0804dd18807ffff5803eb084602a70e403fff7eb001f7348620149765201ff01803ffa4c3900bb41900fad370003fc3b007e0a54c05e114807fbb698000ff08160006f30c602a8ec603ffaec036d4c001ba3298093b2180ff746007f9a0e000e0da48055d90807ffffac33980cbb2980fa530038d8066b600357493019384201ffffeca84602a6d04036cae0007ddc00fff304a603068c403c,0x1e2fc007ff18e0068eac402ad26403ffff2300dd650c05d4d8807c23a2c00007cf6d80019b39200ca93980fe5a24c00003e22c00f924b980ba32980fffff24973014857201b0cc00336928c00001ffdd9490061964807ffffcc1ab100a4b1a900f39b0006cb9d300000ff67c01c399200b42c900faa3003ff9bc1200cac3100fc3801d3bf0003ff93c3180c29b900ff8bf70001fe1d80374392014857201c6c03fff726006ad2e402728c403c,0x25c03726cd800007ff42873019745201fef5803ffa34b900a42b900f4b801fbc03ffa44ba900ba41a900ff3bc01f87453013865201ffff5838006d128402a728403fffeb37000da4dc804e590807fffcca0c00068d04602ad0e4030bb001880add800000fff28c4602b2ce403fff1dc01b129a00ba31180fffff67483016587201f11697600000688600385806912ec4032c90640324e007cab30000fff0eac402e86a403c,0x3f0b6007f89300342793019785301ffc7300787600357243017569201d5600d3e98001ffcd5a48061e4c807ff25c01fe6d2a402a6e8403fd8601ffd49a4c04d590807ffffc1a3100cbb1900c56600199918000ffecaf2840290b26403fff3c1e00068b24602f2a6403fd3fc007ff27683015876201fe4cd8003ff8f0068e6c402af26403fc5470006eb00ff26943015783201f6f80654c00ff758068d126026cf2403c,0x1fa5c03ff1560019ca3900a41b900fffff47683019652301fffaf0066ed0a402f126a403e3b803fe95c007d8de08065618807d77801ffe1601c2a3900cb9a100ff15b4a7000001ff8d8e000359243013698201fe95803fd8601aa43980ac49180ffff8e8c00334872018693201f51807f860730000373824019625301fd86007fbf0e000f92a3980c3a9180dfdb00069bd9f00000fe3f003ee708a402af128403ffff304860312e4603c,0x3fff4e01f5468720193647201970b000303339800007dee2ce00001ca43b100b1bca100ff337c001fe818033584920186973201fffff28ad040270b2c403fffb1806e90ac4026f28c403fff1c2fd80000726d0a40306ce8403fec5801fbc6007e51a14805521cc807ffd49300003ffb4c2180b22c100e7f801a8b39e00000fedb003f2d08602ae84603efc019803e0000ff33e0068eb26032ed06036bc01870f7e00000ffc8f000379253018645201feff00ff9f003e50926028c50603c,0x77f800d8601ffda124c05951c807d17801ffd0a5cc0561a4807ffffc14b980cb43980fffff46892014598201fffff2f06802a708403fd875bc00007f99e3c000356423018746201f88c7300001ffe6094c060d94807fffc91e001c4b1180ab3c100fffff47962017436201fff93a9780000d1da24c806151d8c807ff12fe0007b6c00e25cd480559e50807ffe8d803f12cea4032eac6403c,0x1fffcc998001943c980bc2b100fffff72853019835201fffff048e6030a4e603fc5b007e8f007ca11cc05e54c807fd9b003ffb3c4900c39c900fffff53742016793201fe715c000fff06d2402ae90403fffbe6580006ce86a402cb268403feb36600003ffb29a100bb21900ffffde9b000327834016539201fffdf73380000d0a24c06125cc07fffcf600001fbd9ed800006c506802af08603c,0x3fe3660007fcd7e000d159c806164c807cd7007ff50c01bc93180ba2c900ff426007ff49873019572301ff4018c000019ad800c0d1b000068d30602af26403fc456001ffe164d005d20c807f903003fc4298001c49aa100cc2b9900ff4e780070598003ea870402b06c4036b8c001878f0003ffcb1c100cab2100fffff86392018396201ffffe90ce602ae68403fffe2380369742014693201fffc83003e728a40328c6403c,0x3ffff57482013965201ffff918068530602a90e403fffe3980328963013765201feb3e003eff00fc3b4a900bc4a1900ffebc01ffe5d90c04d914807ffd3800ffdf980068a52602930c403ff52b700007f81f00328643017694201ffbbe00399807f94ac180aba4100ffed6c00c5ae60001bca11809bac100fff383800301e006b0c4803286e403a038006c0e003eb807fbc29a00b1a4900fff598038ffd800069072402ad08403c,0x3f980038837b00001ffe1d88c05215c807f8d3003ffacc3a100a4b29900c5fc0077da60003fcf7e60001cab1200bca9200fdbc036af001f906007d9e248066114807a7c00cd3ecd800001ffdd650c065e10c07ddb801ffc77c006b2c4802d0e4603ffffe2498c0515a08060b803af599e000007d2e01f92753017245301f836007ff95643014985201fef10b1c00000fa26c003e5092602cf0860355f8006acb000ff601bfc0325973018359201f4b80681803f73803eeb2c602d2b0403c,0xec0c00faf007c2ec007121800364723014367201ff53dc000ffec7048032ae4803ffffda15cc05d618807fffddde001a143180ba9c100fe51d57000003e9700dd8a0c05925cc07993000e0b3e0001fa238007e19e4c049da0c07c485c0007ffef04a602ae90403e926003ffcade000e6149004e51c807ff96b001d573bc0000324573013894201f67e00671c2c0000ffe2430001aa14980b3c1900fb7d700033506000648e00365293019847201fffff0ec6402cea6403c,0xfc368c0007fcf600d15e0c05590c807ffffbb42180a41b100fffee90fc00006e72c402e90a403aab001ffeaac00670ea802e68c403ffffe25d0c060e54807fed5800ffee6b240326ae40373c018d9fd80000ffef052602cae4603e77488c00000d2e01a918d80000d19e0c064e10807fffc1b801b299200ab3a180fffeee13000066f12402b0d2403f08c00fa26c00398524014865201ffffb78072c68e402f06a8403c,0x3f4aec001fe20e00324593014983201fffe6af00036743820163894201bb7800d1a4cf000007ff24763017463201fad800ff0753b00001ab9c100c4ab100ebcc007ae1d800037b9800766c5f00000e1a54c04a194c07fcf801ffe5618805d950807ffffacc3900cb41900fc89f0003ff933c980ba4a900ffffeaf00398563015647201ffff91806d12ea402b0c86403fe46b0007fd3dc00398724012586301ffffeb26c402e906403c,0x1fff96cc000d9cc90065914c07ffffb2c9200c3b4980f2601eb2123000003e616c000e1094c04e520807fe8600ffed28e402ca86403ffffd619c804e114807fa928e0000ffc999e00006d086e402a6f0c403ff13c007ff62943018394201d2c030bc60007c5e003f5b001abc3100bcaa100fffff68743017483201ffffe8f12403306c403ffbb801ffca618c051e0c807fffc5b006af0640328e6403c,0x3be00ffa5ab0e000006ac5060250ae603febf007faa30035697420157843201fffff2cf04030ca8403fc1469c00000e3b0062407c600000376893018645301ffffe4b2c602a6904033f38007c0f801b1cc30000378534015743201fe49c00c81801b8b6e300000357493018795301fffdb5e60000de08d005d5a0c07e37d8001ffda5d0c05951c807ffff9b2c3900a3cc2900ff8a960007fa21800e50e080619d4807fffe570064f286028af0403c,0x7ffff30ce6028eca603fc0e6001fe49c00e5e18805a54c807f82b8001fffac939809a4b900f386001bd00fc00003ffab4a180cc3a100cacc0065f803fd0300672c4802ae48603fffed9c00de10d880611cd4807fce28b80000ff12d8007092e6030ac8603fd8ac007ff62593014683201fcadb0001ffd9c94c04de54807fff2c0183e78000d21e48059e50807f88198000f97546700000385973016354201fff903003f06c480250ce603c,0x3fd700076d7000ffe6f308402930c6403fffff58036849720136847201ff6300ffee5306028af040357b001b6478000ffeca92602912a603fd09fe0001fe602e000379543019473201d4ce000fe3007ff46523015384201ffffe92d0402ed06403fd7601f7cc01f69273018537201ff84f000ffd718006a4e6802ca52603f37803fff7469520147683201fffff08ce4028f2c40300f8006f84c000ffecb0e602f068403c,0xfffeeb00e24c9005194c807f7e01ffd37c00712a48026ed2403fe5970007f9c9f000369583019584201f289c001ffca5ac000670ce402e90a40391806a3f7e00003feb70068c72ea402d0e6a8403a8e007ff353001a4c33900b449b900fae5800ffe1c9c000e19d14805d94d0807c25801fe398037459620159734201ffdfe01f3ab780000d50d9c80661d1480703c00dece001b6f3000359e30001bb1ca100a33c1900fffff8593620168743201841800fbfc03fd700c2edc00072c86a4026d0e8403c,0x77ae300018b600c8950c000070ac6802d2e4603f54d5bc00000f87ee000e551cc05e608c07dc7007fd6600d18dd48059224c807d3da6e00001f7f67300001c2cb9809bb2900ff2d3ac0001f7eb001f52693013675201febb00fff0c926028ac6403eb2c00fffda164c05e164807fffdc918c061cd8807ffbb807fa2bc980b2bc900fe6b800fcf600fb249180a341900ff5d807ff97652018674201ffc1e003fd8eec000712ca602ed0a403c,0x1ddd70007ff4b807308ea402c90e6403fff12af0001cb29180abca100f89f800fffe5214c064a14c07ffffaba3180c49b100f8838780000ffeb12e403286a403ffffe61d8c0661cc807ff9f003044c001cfb800d8a1cc0661d08062d803fdbe01f49352016593201ff0bc00f4f801c497000368932017543201edb00310b2f00001fca6c001bc91a00c4ab100fffff95743014675201feaec00fe7c03f0d2a4032c6a403c,0xffffd9ce4805a560807f94730003fec6f0006a92c602ed30403e146003feb70069380376824013746201ffff1323c0000354893012986301f656007fa1fb780000de5a080594dc807e56f0007ff52673016378201ffffe50ae602d124603ff8c3800cf8300072ace402a92c403ffff2ca860290ec403fffe0b80348692015687201821800fbf006df00f0e9d9800001b213980a4b9180e7b007ffec692402f30a403c,0x3ffffec0336782019635201f22225c00001fed248602712e403fff2721600007250a60304c8603f64d8003fd1803f0af2402c6f2403fe17c007e6a6001f94672019485201ffff8f600648ce602f306403ffffd9260c061d08c07fff1133c0000e4d8900614d0807f0f3a3800001ffe59d4c04d260807fffd93e001c123180ac3a100ffb7807fff8700039347520138945201fec27000ffe90d24026e8a403c,0x1fffd1b00650f26028c72403fca5e001fe7f06000392854014298301d2c0317b5700001eaf003f1ccc0001c3c9a00cac2100ffffcb43000392734014356201e9c03dd6c001fe63c001c23b100cab2100fffff45782015497201fee66003ffa44b900ab9b100fffc5c00e2ad8001b411a00cb1a100ffe6cf000c6a560001c323a900c9ac2100ff52c01fe2ac00dc924c0661d8807ffe62e21600000365873016475301ffd50c000ff6180672ce402ed2a403c,0x3e3838000ffe86ec4032ec84037136000673f9b00000ffe50ea6030a92403ffff18f000d5a0d005661cc07c43801fed290602f126403fff1dad6e000006ecb260330e8403ffffdd4c90049e14c07fffbe370000d920dc806114dc807cce5b7000007ff72953014725301ff366c000ffeac92403126a403656c00192578000f96600faa3b1009bca100fffff79863016834201f1a6007c07c006ad0e402a6ce403c,0x1f39b0007f57ae0001c2c9a00a4b3900fff9258003473f6c00001b2bc100b43a100ffcf807ff47263018524301fd0c01f62c01f47392013478201ffff19c01ca42b900cbb22900fffff74932019743201ffff66980070c72402f08a403aac01f35f8000ff043001a344980934a980ffffa1700375283015397201ffff96e00668f24026e92403fff05c01f26943017865201ff7fda6c00000ff5e00e03006eca46030e92403c,0xffffd195e08059e254807fb5b003fdf803ec6f2402ce72403ffff3580378592019573201ffff5d8064ea68032e8a403c980772c41c00000fff2e8a6032ac6403fee3007e0f580019244980acc3100f12e001dac0980000ffeca926028ae6403adc01d432eb000003ffa133980ba1b100fbfc006bc43f800003fe1601bc9ab100c3cb2900fffff68293017548301f1fe007ffb4780072ca6802d06480367c0195178000fc6c03eeb0c60270b2403c,0xe0d5c000fffd6609005e164807ffffcb41900ab21900ff60f8007ff67483017846201f0ec01ffe78c0068b2e6028ed240310e006c90c000fff2708e402ae8c6403fffe2380362873015946201ca7003d2a3e00006a4e0036fe0070ac8402ce86403f3b98003ffc1cb900aa31900ff0bc0033d8062380328653016938201b5e00dd830007ff76283016824301ffc07c00655bc8600000326493019278301ffffee6d24030c92403c,0x157801cd06000ff85f001aa49b100cc3b2100f9a600fb89800ed3801acc3900ac9b900fff31e003c06b0001c92b180ba31180ff97160007ff69854014259301fedf00ff967001bb4a980b39c100c8bf00074fae0003ffcbac1009ca3100fd2898000fffd5e0d00655cc807ffffca33980b122980fffff7439520174985201ffffeea9240326ce4030b30018ba98000ffb18070ace602530c603fec2c007c544070000066eca402d2e6403c,0x1ee4c007ff75824014975201ffd807ffee8b24028a72403fcb36001fe3380329843019847201ffe3db0007ab01380000354692019368201ff6f00e0d801ea600dd50e080526194806e36003fcf1c00706f2402eb28403ebdd05800003ffbac49809aa3900fe7618000ffee9046028b06403f45b000ffe70d2402b26c403ffffe189cc05a090c07c75d8001ffe5218c05e188c07f8b2ec0003ecf803e4b2860292ac403c,0x3faf807f2601f8576420198643201fffa5c0358947201489362018c3800ff0a3fc00019b24a900ca431900ff817001f0c98007dd5258806159cc80756c00e1578001fe7b00e51cd4806614d0807f8e600ff5c03eae70c4032e8ca403f8300ffe98e0035768420168574201fffff28f0c40312c68403e8700195fc003fdd601bca1c100ca39a900c278019705c00036bc01c64f8000e18e4805e4d0807fd13800fecb0007605800374392013475201fffff30e86032d04603c,0x1d03801ff7807d9e09004dd94807ccdbe5800001fb6ddf800006d2e68032c4a603fffb007f853800e4918c04e55c807fa37003ff0bc006ec90402f086403e5de003ffc7b00342763019284301feab803fc830072a90602a712403ffff293000e61d8c059094c07fe7c03ff74f0006cae68032a64803e67c00ffe3b80334572014856201ffb3803ffa413980b9ca900fffff69752016935201fe48f000ffe8cf306402e92ac6403c,0xfe216001ffd6618c058dd4807face00ffef3086028a7240316f80073362f800003ffb94b180c212980ff41c01ffe5d18c059214c07fddc007f94600dc700712ec602cb26403fc82c007ffbf7000369823017496201ace00ff41c01ff28ae402e8a6403ffff14dc000c9e10c04da60806a2e003fffe68ce4028f2a403ebb00ff49c01f3458620189635201fffff26a48026f0a403e5cb36c00000ffea92460328c6403c,0x670062918003e94e38000368392019354201f4df001fffa31c900cc3a900d1180193c92e00000fcf3003ecea86026ce8403ffffcd618805e190807ec8e001ffdbb00692ac60328ce403f4af8003ff944b980c9c3900c6338001b03800d8f801969770000354372015476201f5cb001fff9c22b900cab9b100fbd2e000ffe86b2402d12e403f3cc00fffd4dc9004a59cc07fd2c03ffc131a00cac1200ffd3806ff00e36c00670c84032e68403c,0xffff7180394782018945201ff6ae003ff9233980a42b900fffff72653016947201ffffeac8e6032e6c403ffffc98d5006514c807ffffc24bb100b21ca900ff11c01f1cac001c13a980ab39180ffa0ee0007ff52783019467201ffffeae70402cea640334be00079f00fce567300000349673015947301fe24f000fb7c03f0e8a602c924603fbf00fa8c03eb124802a92c603c,0xffa3007ff65492016483201ff40b000ff29f9c0001a314980c2a3100fb7c03fff72963019843201ffffeb06ec403128ea403fffea300da0d4805d610807fd9b003ffabb4180ac39180fb350ac00003ffa2cc1809abc100ffecf00e4601c3ca100aa31900d3370007cd385c00000de7801bc51380000c99e4c066108c07fca7003fe700fac23180a1cb100fa397e600000ffeb04c602d06a403066006da427800003fcef00648f06032a8c603c,0xffffe1964805cd18807f842c003ff9e01a1cac100c4a2b900ffa27001fe5980364793016492301fc876b6000007ff9f00385623019873201fe5438003ff94bb180a42b900e20c00742c00ff2b38007068e4032e6a403fffb4a30001b39aa0094ab180ffffcc3b180caba180fffc1000c00006e92c402e6ca403f697ac0000fbbe00faa1398092cb180fb675d600000ffeb0e86030cf240334f8007ffecb048032b0c403c,0x3e800e0000f94d96e00000d9d248055a5c807ffffac23100a449900f9ef58000ff34c01b4c1a00cb1a100ffcd807ff46973015764201f01e007ff8ec01a343980aa31180ff2b9c001ffd964900521cc807c7d1700007fe978c00006852c602ed04603fff2fde000650ce60286d0403fdd601fe527800348653017395201fffff28ae602ae92403fdbb007ff87352017943201feb700ffe6d3040268d0403c,0x1fcd8c003fe030068f0a6028cae403fff51807dce490064d58807e1b58001c6c03e4b28602c90a403f3b803fff5468320187563201fe578030918007ece00387963019364201ffff1cc01ba2c900ab4c100fffff7269301297630193b0036ed800603e00359c3000192ca180bc9a900f10c0060dcd700000f8ce00fab42100bc31900fa8c03fff57392018974201ffffe6eb2402f28a403fffcde0068f2ac402f2ac6403c,0x16e01dc64380000f6ac0068fae60000396253018956201b0dc0034f9580007ff62473014825301ffffe508c6026f08403feaf70007fa97d0c000035728301758230195e00ec601fec59800358963017539201ff3e007f89d6000fa9b4900c4b9900fe7cc00380c01ff1d80383524017684201e4c034d5580007cf601f8749320154873201f9bc01ffd1d64c059e54c06e3803ebc01ffe700e61d8c064958c07fff508d8000347863019435201a0dc003b17dfc00001b5d800d4bc006b12e6026cb0403c,0xffffe1e588061cd4807ffffa43c900b3a4900e31e001983003ffcbac180ac3b180fffff8953620193485201fab41600007e2f801c3aa1809bc2900ffff83300339862017586201ffffe492c60272e8403fffe8ac00cd15c80525cc807fd8f160000ffa58072490602e50c6037f38007532d5800003ea6b800372843016948201ffff45872016784201fbf2980007a1803f08cea4030ec8a403c,0x3f95c01f7f807d59c900590e0806cf80349e007fbfc0359473013597201fff2601fe8c4a603068a403fe8e01ffd2618c05da48c07ffffc23c900a39c900fffdd601a9c1200c3ab180ffffafae000da55c8051e14807fffd45e001b2a1b900b3a41900fffff24653013769201ffff42563017982301ff51c00ffb180724f06028e50603e88c00ffec8f040326e8403c,0x1fbb7003eabc00f9a3439009b42b900fff3e007e61cd08052254c807ffe7f600369437201847932018ee00ffaf3800712e8c4032ea86403ffffe25c9005d624c07ffffb13a180cb1a900ff72e007ff29683016573201ff8300ffecb306024e8a603ffff9b00dd8a0c04d224807c1ba55c000007ff94523017984201ff8300fff068c40268ea403fff856fb800006e708a402d12a6403c,0x1f8a5800ff7c3001b42c980a1bc900fb0cc003ffb3c1a00b39a900fffff75893018735201f67807f1f007761b8000365934018974301f32300033378007ff46382015973201ffb9803fdc01dce00d5c98c066114c07fb23800ffdf806f26ca8402ac8f26403fe07801ff7700cde5188065d0d4807fff018006ee3c000e1a5d48055e250807ffff9a32b900a2c4b100fffff9374820196735201ffff206006c926e4030eac8403c,0x1ff79e007ca00d80000364793016527301ffcff801a9bc1009b43900ffffe7700066b2ce4032d086403ffffd249cc04e51480624c00e8a1380001ffdda14c0651cc807cc938001ffd4d1c8065194807fff26c00fb3c4900bc9a900fd2c0305c01fa5807d09a4c051a5cc07fa7f800fff0a8c602b126403fb282700000ff2a6006a850602ac90403ffffde25588054d9d0807e5ac007ff18727800006b2e4802b072403c,0x1ffffabc1200ac4a100d7e5800198020600000ffe52ac6030ca8403ffffe59e0c0559cc807ccb007ff70f80072a8c6028a4c603ffff5f00d9d6480614d8807fa5600ffe72f0402cb26403e565de00003f4ec00fc2ca3100c4b21900ff40e0074700ff48723019584201f99807ac8c000e397380001b12b9809b3a100ff57ec0003e11d2980000335792017653201f61807fc1f000770a6300000e1924c061ca4c07fbfc03dcd600072af060292ca403c,0x1fff5f803eed12603270a403ffffe1194c051d64807d0038001fe8b3000e1164c805d950c807fe79c003ffcb2c100c39b100ff7f807e3601f86734017369201ffff8f60066c924033086403fbcc001c25800ff229d700000396824017249301ffff557001b14a180bca2900fffff39624018643201fe3a6003efe4e000329873019378201ffe49801837d780000d5224c8059260c807fd1e00ffeae8c602d2e4603c,0x3f7ee007dc6c007d894d00655c8c06a93000dc670007c40cc00068af0402d0684035b8066e7e0003ffc32a1809bb4100fffe73dc000728d060250ae603fd6e01ff9b00d519cc0590e0806f3e00387860c00001fe9700ca114c055924807fffe80e001c4a1b1009cc3a100ffffc3f6000d4de48065920806535c000d518018ff003130b4e000006490e6032ec8603e82a180003e178cc0000d1a14c065a1c807ff737001f98243015783201fffff28ae602ea92403c,0x7ffa94c003eecb2602a904603ffcd600d8fac00066f28ca402cea708403fe33f0007ff719e0000de0d948060d590807fc7600fff0b28e4026af0c403ffffd92254806521d480693803058f80007ff8537620194675201ff35803fd2e01aa1b3900cbb1a100f9d7e000e4d801b0c033978620185473201ffffe2e006ac72e4026b2ec403ffffdf8038493720187953201ff6f00ff85807072ea403086ea403feb700693803ec55600006a8d260328d0603c,0x3afc001d30de7000003ffa34a980a43a900fffff7892301476820191bc003f1ce0007f9bc2100cb21900fffff73524019285301fef3c00c17007f9b3c100b4c3900ffeaf60035678006eb08c402b12c8403fed5f0007ff74923019475201f6067ac00001ffe1148c0521a4807ffffcbc2980a439180fa3970003ffc491a00bca9900fb3e00fffd2258806118c807fca2c003fe6b006ca4e60330ca403c,0x7fff8b7001b92a180c4bb100ffffa7c00730cae40330ea64034b807fbe70032ab001922b980ca9b100fee7003ff9a600dd94900658c9007d6befc00006eb00c0938f0000065092602e912403fff214c001a13c180bc32900ff19c01fe0b80364983013958201da70034a4bc000184f00307b80072c4e6030d2e403ffffe251c806164c807fff600ffda160006ce7284032f068403fc7cc007fd7700358734014695201fffff2d0a60312c4603c,0xebb00ff116007de0d50058e54807ffff9c34900aa41900ff35c01ffd525cc049d58c07ffff9ac1200bc2a100fc6c03fd45c00704ac6030ec860328c01b866000f2601b51800ce56188050e194807ffe3380364523015986201f18b29800007f8870006ae904027128403ffffe58a0c065cd4807fae01ffd670066ce480312ac603ffffcdd4900565cc807f959800ffe72ec402f0ca403c,0x1ffff9ac2100b3a9900fffff8469520179463201f6d9c001fe14e00392783017695201ff3d803ee1f000fa32b900c2bb100ff25f001f1a6006cea460286ce403f53e003feba70000d8a1cc04de18807fc77800ff8d806c48a60290a6403ffeb801ffd5d890059490c07ffffc933980c34a100fb839700003ffabca3100cb2b9900ffffb61c00359762013695201f66d8007ffe8eb240272a8403c,0x1ffffb4baa100b2cc1900ff7cce0007fa9600e255cc8056610c807fffcf601b23ca900b3a41900ff7cb8007ccacfc0000730cea402c8e6a403fff53800c348780001c9bc31009b242900ff2318007f9e01f5497620138475201fffff126c40326c8403ffffe54a0c052618c0609803093800713803578a1800006530a6030ce8403fe30c007cbd801f29683019684201ffffe8c50602c72e4038580662effc00000ffe8b30602a690403c,0x3b1f003fc78038564720194573201f726007fcff003f2e506028cb2403ff971800c70f700006e93060270ca403fc56c007f96600cd5890052494c066b803fd1b30006007000de518c04e61080651803dce007c7803f0d248032e50603fc246001e3e00c130064b126032e6c403fd57801ffe55c9004d59c807f97ec003fc320c00070c6ae8402f12a86403f4b00fffd5e1188055d18c807fa4f003fd77000fa9c4b900c49ab900fff8b9800077458003e930ae402708ae403c,0xffcf600f5f33000066f124028c72403fd5d801f427001ba34180b9c2900fffcb80373c01a41b900c3aa100fffff1b00378352016874201f855e0007ff8576420195763201fc1807ff3bc01c2bc900c39a900ff8f6007a1803afe91c00001ac23980ca2b100ffd9730001f27ec78000064d2a602f06c403ebd803ffb65800d9224c061648c07f927003e4ec00fc4ba180b4a9180fffff65392018736201adc039b2abc00001fa580684ca60292d0403c,0x676e000721cc000ff2418006b126e402f126a403f6f00ff91807d8de08060dd0807f88ae000ffea52e60286ea4039cf80061d803ffca13980c1bc900fffff86523017859201f11d15800007ff62783019475301fefdc00ff5b80708ae6032eac403ff5cb0007ff25983018349201f5b807d97000ffd600fa1cb3900abb21900c49f00075622bc00000ffe84ce602b2c86033fe0060ba0be000003e99e00384763014659201fecf00ff346e0006a92c4030f28403c,0x7fff4ae7300000367853016852301ffceab00075980352483018549201f8d807ffe8a7240312864038830018ee00ffecf306032c50603726006beff0000ff67e006d06ea402c8ae6403ff875f0003e6b048024cf0603fd03007fb8e00d91e480558e4807ffffbc24980cb1c100fef3003fff45983019346201f24309800006578036e6b0001ac32100cc31900fa35c003d398007d8a60c0594e4807fffc16300068ace402af0c403c,0x3fe585c000d7de001a44b1900cc3b1900ffffd803f355300001a41c900a44a900ffffb29c100bb22900fca43300003f363000dca60c0595d0807e487700007ffeae684030f2640351807fffd780382754018754201f883001fffb942180bb1c900fffff4ac00348253019867201fffff0f28a402ac906403fff2b4d700001ab41180cb24100fff3e007ff67824019758201fffff0a92602b2c8403c,0x7fffcb470001bcaa180c3b1900d45c00798b08c00000ffecae86032d0e403ffffe58d0806518c807fd8c03ffb9cc32100cc3b2a100fff9f00d2eb000706ca8403128e6403fff71c01f4598320195483201ff7ec00fff28eac40270d28403ffc2c03fd4e61c805d20d4807fff600cdb600188438000cd5a5c805d624c807cc1801ffdf30066cf0a402d0e68403fd7601ffd18034935820189463201fff3e01fe6ea8c40268cea403c,0x3fffcabc100b3c9900fa9600ff446006d30e402ca684030798006f501ac00000fccf9c000378963016824301ff77803ff558019a43900c1a2900ff85807c95c007da61cc04e164807ec39c0007fe298001c1cb100b449900ffffa3c006ac906028f26403ffe76001f01f001f6359720169387201ff1b00ff193c001bcac180c293980fff23c00f92a49809b24900fffff63824013867201ccc03ffe7c03e70924029306403c,0xfd4601ffdda54c062494c07ffffa2c3900acb3900ffebadf000003ffcac3980c4ab980ffff9a600e5d5908061d590807fffe6f0068af2402ad28403fc97007c47007da614c058d1c807fff3300fc312180b4a1900ff126007ff84963018475201fff909cfc0000365943014658201fef9c00ffe904a602d126403ffffe095cc054e1c807fdb600ffe8d0ae402b0e8c403c,0x3ffff89753018653201d5600dde6eb000007fa5c03f4e00684ae6030ad2403ffffd0a54c056490c07ffffbab2100cc31900ff53d8007ff0b800d51a4c06551cc07e0b0067d7000ffdf806e4d060330e6403e05b580003f8c019474f0000389753018274301fffff0ea8c4030872a403f29803ffca1b100c23a900ffbff001ffeee00398653016975201fe32698000321d80064e56000339524017986201fe3eb000ff0fe007048e603084e603c,0x7e2b8007fe9f003e52ce6028d12403f32c001dc085f000003ffba34980a9a3100fa1298000c03b0007d4a5cc05ca10c0666c00ff13e0068b2d040268eac403ff91ae000d7b3f80001cb1b900cbc1900ffee4c00ff83972014835201ffff4b4c001aa3b180cc3b100fffff58462019783201fc9a13c00001ffe5194c056590807ffffaa34900c1b2100fffc1570007dd1648062518807fa5600ffe68f2c402af2c6403c,0x1ffeb3e0035839620156743201fed46003ffc21ab100a3c31900fffff6347520149763201fffff072ae402b08c6403ffffe10d94805a10d48064b9c000c1700658fc000f452b00006f30ac40308c6a4032fc0184cbf00003ffc9a2b100caa1b100f7e01b5ff8000fff08a6c40292ac6403e41803ffaf600e561cc05a24c807ffffca29180baca100fffef2c007da520c06151c807fdb9c003ff1ac006e690402906e403c,0xff95f800ec5801baa41809cb2900fffc83007e11d4c0560d0807ffffce01a9ca3900bb1ca900fffff47953015849201ef3003e3fc00ee2d63000006ea92602f2a8403e76006b4a30000e078018c6f8000e5188c058e1080742f000cde5c0007f60060001b924180aa49900fffff87692015963201c98c003ffff2d0640292e6403931c001847dce00000f970078be00345263017985301fb3ae0007ff574893201574983201fffff2c68a402730e8403c,0xbb807ffe8c506030b28603fff6a1c0019b4c100c4a2900ff05ab0001ffe189cc05261c807f83f5f80000ff81230001942a1809a33900f9de00ffeceb0602f092403ffffdd214c0499d0c07fff9a780036389520167854201aec03f9c4300001ffdcd90806590c807ffffa49b900bb41900ff02dec0001ffd9d4900614d08075f8036d1e9c00001ffd5da0c0525d4c07f97e00ff0f180070e72402a690403c,0x3f91807f9abc00376593016542301fe6278003ff4b3e0001c24b980c339900fb0c03ff815800cd519c80625590807fcae00fd8d800d5e248050e24807fffd4b0064c9260252ce603ffffd95c8c05e518807e736980001fe9c3e000363542014683201fe6b803fd27006872e402f0ca403e6d12600003ffc32a100cbc1900fffff53482013874201ffdf300626dc000d0d9d48061d8d0807fc389e0000ff0e78006a68c4028e6a403c,0x1df2e00182600d95801bca9900c229900fffff94863017854201ffffef06c40292c6403f9b0c000ffe0dc00cda150061e58807ffff92c4980cb9b100fffff79682013568201fff90600d25e1480525cd4807fffeaac0064f126030f2c4037ee006d7560003b6600653940c00000e1e50c05a150807ffffb394180c29b100fdd30380000fe30067e56000346853013768201fe81c00ff7c00728f04028d06403c,0x3faf806646c000e29a6c000070e68a402d2b08403fc43801fe6b8037839620165934201ff8300d286001f7435620167894201f306007ff46283016935201ffffe6f1240268b2403fd4b007fc7ec00387923014579201fffe51c0036387201934520193b003ffb3c03eaed04032ea8403ffffd95e0c0591e0807ffe94a6000345792015496201ffa2c00ff37ef000038763520175893201ffff9518006ecb2602e70c403c,0x1fffecbe001ba49180b9cb100fffff42753016784201a3430003debcd800007e4601c39a100ca31900ffffa4c3000396752016593201d1df0003076c001f8ec01f48953014378201ffdd601fee92c6a4032ca6e8403ffbf0c0035d4580006930ca402e70ca403fc306001feb060035647320187563201fffff2c70e402f308a403fffe6c90a4028b306403fe5dc007fc7600e5a1d0805a164c807fba300319c01fee692a4026c90a403c,0x7f76e003f1b00fbf6001c3a91809c32900ffffa2b9c1009b3a2900f9ec03e1d803e50e00362953014389201ffd700ffecb2860270d2403fffe177000d0da48065e14807ffd6ac0003fc09801ba49180a9b2100fffff92483017924301ffffed08e603306e403ffffe25d4c05e190807f9f4b0003de6007e618d48061650c807efa9e0001ffd9148c050d60807f8d46000ffe90e4602ec8a403c,0x7eab803fec9b8001bac9200bb2c980fffff65743013658201f6748b800007ff84253016475201ffa700f8e1800f93ab18094b2180f30d8001a2c360000fff12ea6032690403518063e09700000ff51806d06ae40292eca403b78063fe60003ffa32c900a3b1900fffff96324016387201ffffe512e6024e8a603ffffe5d4900651d8c07ffffbb22980a33a900ff2f5de00000fff2cf06032e8a403c,0x11ec00ebb801f3b3001f87942016593201ee600c9f6001f1a580068f12c4032e70c403fffc465700001c2b1180cb2a100ff6fe007fa486000e2588c051ce480712d80034a870001ffbf00d5cc9005661c807f9ec03c5c01fee4ac602c8ea403ffffde588c05d660807fc2c03ffcb2b900cc3a900ebb801806d05800000ffeec4a6030eb2403fd865f00007ff8653720138496201fffffb6006af28402e8a64033c38007ffee852602a8f2403c,0x3a7c006abc00fce01912f000326453018274301ddfc003fe6601ff0e8460330ea403fff91806b29060308f2403ffffe49d4c0551e4807ffffba1a900a3a9900d7138001da2ddc00003ffeb801cba9b100bc2a1900ff58f8007c0e7f600001c392980c3a1900ff9c03f293000c07801c32a100b449900ffffce5800ce099005e1a4807c1b801fffa432980bab2100fffff68734019643201ffffe8d2e402c92a403c,0x14b00fffd5da6108061d650c807d67c007ffe90a6e4026a92c403ffffe51cd8805e560c807ff50c01af217000036948720158463201fe6b803f55a70000dd0e58804e5950807fffe3601b41ca100b1baa100fffffb70036954720147953201ffff91806ce92a4032e6c8403906006e36003e26380033984720186973201ffffeb06e840330c86403fd46d8001fed780345263014963201fffffd806b0648028d0e403c,0x3bc3800fff401800349872013865201fe6b803f23bb0000d1a24c055a48c07feab003f5b803e50ea602ae72403ef5a6f800003e4aa7b00000c9950c0518e4807fd8c03fd0700672c9040308cae403fff137001bac2180b92a180ffe7b00db1dec0000690b2402d0e6403ffffa31800379563014576201fedfc00ffe4cae602f12c403ffff2ace4032f06403fffaee006d0ae602f08c603f1d803feacb00068b12602d06a403c,0x1f6e2c0007ffec039685720146735201fffecfc00387324014697201f5cf001fd70c001b399200cb2b900fffd807ff43592014587201fffff30648028c52603ff0dfc0007d1ec007e6188c05219c807fff587fc0000dcda4805d254807ffffa3ac980b4c2900fbcf003f3807fe270034938720149356201fb7807fb19c00386574015732401b2ac003096007ff25834016584301fffff0ace60250ac603c,0x3fa938007fbac0346792019683201fffe1c000ffbc03f7806c90e602e72a403ffff6d80387293018476301ff35cc000fff12c8402d286403f7f6003ffca9bb100c3a9b100ffd69e0007ff84953016983201f973be00007736003a7d80066ca48026eca403e57803ff944a980a9c4900ffffc4ab180bab1180fffff62753013984201fc68de00007ff65324019387201ffff85e006c68a402cae6403c,0x3ffff5864720146785201e4c03fffea4ce60252e8603ffb5d800e567f600001b139a00c1a9200ff01f001fe67c00d1a1cc04d9d4807f17007fff12ec402a72840332c01ffff5c0369482014876201fb0b001fff030e0001c23c980cb3a100f8f3c003e8180326583013678201f3bc01f3712f00001b39c2900a2c49900fffc4f801f43862015693201ffe1cb0007f5f800354963018753201ffa4b8003fd087c000652d0602c4b0603c,0xfd43b0007c1130007e1d24c805d914c807ffffa9a43900cab23900ffffa9a3b100c49a2900fffff4985720154683201ffeee01fef0c8a402ac708403e57803fe8e01f57463019463201f1ec62c00001ffde0c90051e0c807fd8c03ffcc2b980c2a3100fd5b2b00003ffc232980cc1a100ff026007ff62583019574201ffffeeac86026b2c403fdee01ff758006b0e8602af30403c,0x3bbe00ffece68a4030eb26403fe9c00ffed126e402f30a8403fffe08980038639720195783201fffd7c03ecf2a84032eac6403b18069c681800003ffb2a4c100ab249900ff6398007cacc007de611480561e50807fffe89c006c6a904030b2c8403fd57760001ffd651a0c80521d94c8061fc00ce8df00007ff3845720194863201ffafb000fe6c03ef128c402e926c403fe0b007ff8593720147583201fffff268ae4032e70a403c,0x7fff79a30001c21ba900cc3a2900ff3c03fff758364201673954201fd46007faa0c003eeac904032a8ce403fffeabf000da24d48059d64c807de7e001ff9b00dd50e08051d58c807f88e00ff07621800006ad08e402c7308403ffff28eca402ed28640332360006076f7800003fdaec00726eac4030d268403fe96c007c2e003fd25a1c8054de50807ffacc01f5846720157684201ff6d803e16ec000fbc2b4a100b49bc2100fe0c03ff607dc000072c6ea4030a926403c,0xffffcd525c8058d1d4807f78700065f803ef7800730a6e4032eb08403ffa85800c42c8f0000070e6ca402ec8a6403ffff5b8037936820195387201fffff308eca40330a8e6403ffffd50dd88061da50807f87f003fcf6019b4a39009a4b2900f8d6d780000ffec70ae4026d28e403ffffd6251c80552618807f5cb0007ff9573620139654201bac03c31e0007ff9758620183456201fce30c0001f9ef600068b06c403308ca403c,0x3fe3098003566c001b22c3900b49c3900e46018588300003ff9cc32900a2b39900fffff7863520198435201ffffe72f0c40330ce840359c019fd800ce4f8001989800d518dc806615d8807fa6f800ff9ac019bac2100cb241900fffff5389420147953201ff93c00f53007d61e58c805e2590c807c92c007ff9684520174963201fffd9f7c00006f0c6a402a9126403ffffe1ce50806615d0807fcae00fff086ae402ec70a403c,0x7ffcb9f8000d164d88061a5d4807ffffbc1caa100cc2b39900ff8d807cd12c000670f2c402f2c6a403ffeb007fa2f0035798620153984201fcd807f90600fcc33a900b4c3a100fffff8439520196574201fe41803ffb1a4a900a3b41900fffff9465720138976201f1cc01ffd965d0805e194c807ffffb9ab2100c9b2a100f9e01ba570600000fe899700003836754201987463201a5300315b001c3f003ea86ce402a9306403c,0x7fffe6d2b0402b26ce403ffffdd8e148059260c807fc0600fff12eca4026f128403f1fb000e7dc007ce19d4805d920c807ff9c03c10c0018a0e730000033896452019586342019ab003023c001895b000319c01bcc1b100a1cb2900ffff90ec0037693420157643201fffbb7003f2a6ec4030a6ec403cb30018286000f80807000038496720169374201f7a8c001ff7960039638420147863201f49c01fff9c3ab100c32c9900f0ae0018a5800ffe6b0ce402a8e6c403c,0xec04180003a6ee00065c6003963784201763954201b96e000e3601a7b800e33f0006926cea402d2a6e8403ef0e003ffca3ab1900ca33a9900ff94e007c5c30006a6f1284032d08a6403fff3f1300019ab3ca100ab4c3a100ec6c00764a7600003fd94e2508051a560c807ffffa3439a900a42cb1900ffb8c01ffe0d5d90805a551cc807f99f003f1b00fca1c3900b4aa3900ff6f560007fe780c00038954620138694201fffff0eca840328ce6403fffeb08ce40308ca6403c,0x1fa8600fd6e00fa34bc1a900c24abb1900ffee9fc0001ff29a49800003563974201589764201fffff12ac68402ad30864033]]) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem qcomplete : ((((((q0 ++ (q1 ++ q2)) ++ (q3 ++ (q4 ++ q5))) ++ ((q6 ++ (q7 ++ q8)) ++ ((q9 ++ q10) ++ (q11 ++ q12)))) ++ (((q13 ++ (q14 ++ q15)) ++ (q16 ++ (q17 ++ q18))) ++ ((q19 ++ (q20 ++ q21)) ++ ((q22 ++ q23) ++ (q24 ++ q25))))) ++ ((((q26 ++ (q27 ++ q28)) ++ (q29 ++ (q30 ++ q31))) ++ ((q32 ++ (q33 ++ q34)) ++ ((q35 ++ q36) ++ (q37 ++ q38)))) ++ (((q39 ++ (q40 ++ q41)) ++ (q42 ++ (q43 ++ q44))) ++ ((q45 ++ (q46 ++ q47)) ++ ((q48 ++ q49) ++ (q50 ++ q51)))))) ++ (((((q52 ++ (q53 ++ q54)) ++ (q55 ++ (q56 ++ q57))) ++ ((q58 ++ (q59 ++ q60)) ++ ((q61 ++ q62) ++ (q63 ++ q64)))) ++ (((q65 ++ (q66 ++ q67)) ++ (q68 ++ (q69 ++ q70))) ++ ((q71 ++ (q72 ++ q73)) ++ ((q74 ++ q75) ++ (q76 ++ q77))))) ++ ((((q78 ++ (q79 ++ q80)) ++ (q81 ++ (q82 ++ q83))) ++ ((q84 ++ (q85 ++ q86)) ++ ((q87 ++ q88) ++ (q89 ++ q90)))) ++ (((q91 ++ (q92 ++ q93)) ++ (q94 ++ (q95 ++ q96))) ++ ((q97 ++ (q98 ++ q99)) ++ ((q100 ++ q101) ++ (q102 ++ q103))))))) = starters := by decide +kernel

private theorem verified : Ready 2 starters := qcomplete ▸ (readyJoin (readyJoin (readyJoin (readyJoin (readyJoin (readyJoin v0 (readyJoin v1 v2)) (readyJoin v3 (readyJoin v4 v5))) (readyJoin (readyJoin v6 (readyJoin v7 v8)) (readyJoin (readyJoin v9 v10) (readyJoin v11 v12)))) (readyJoin (readyJoin (readyJoin v13 (readyJoin v14 v15)) (readyJoin v16 (readyJoin v17 v18))) (readyJoin (readyJoin v19 (readyJoin v20 v21)) (readyJoin (readyJoin v22 v23) (readyJoin v24 v25))))) (readyJoin (readyJoin (readyJoin (readyJoin v26 (readyJoin v27 v28)) (readyJoin v29 (readyJoin v30 v31))) (readyJoin (readyJoin v32 (readyJoin v33 v34)) (readyJoin (readyJoin v35 v36) (readyJoin v37 v38)))) (readyJoin (readyJoin (readyJoin v39 (readyJoin v40 v41)) (readyJoin v42 (readyJoin v43 v44))) (readyJoin (readyJoin v45 (readyJoin v46 v47)) (readyJoin (readyJoin v48 v49) (readyJoin v50 v51)))))) (readyJoin (readyJoin (readyJoin (readyJoin (readyJoin v52 (readyJoin v53 v54)) (readyJoin v55 (readyJoin v56 v57))) (readyJoin (readyJoin v58 (readyJoin v59 v60)) (readyJoin (readyJoin v61 v62) (readyJoin v63 v64)))) (readyJoin (readyJoin (readyJoin v65 (readyJoin v66 v67)) (readyJoin v68 (readyJoin v69 v70))) (readyJoin (readyJoin v71 (readyJoin v72 v73)) (readyJoin (readyJoin v74 v75) (readyJoin v76 v77))))) (readyJoin (readyJoin (readyJoin (readyJoin v78 (readyJoin v79 v80)) (readyJoin v81 (readyJoin v82 v83))) (readyJoin (readyJoin v84 (readyJoin v85 v86)) (readyJoin (readyJoin v87 v88) (readyJoin v89 v90)))) (readyJoin (readyJoin (readyJoin v91 (readyJoin v92 v93)) (readyJoin v94 (readyJoin v95 v96))) (readyJoin (readyJoin v97 (readyJoin v98 v99)) (readyJoin (readyJoin v100 v101) (readyJoin v102 v103)))))))


end MiddleSymbolWide

namespace MiddleSymbolWide
open OMA.S_oeis_a376118
open CryptPrime CryptPrime.Stream CryptPrime.Exclusion

theorem solve : OMA.R_oeis_a376118_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro p hp hb hcard
  apply excludeWide verified hp hb (by omega) (digit_card_le_ten p)
  intro t j jsmall jlen tl hs eq
  have ct := symbolsCount hs
  have diff : t.toFinset.card ≠ 6 := by omega
  simp [group,diff]

end MiddleSymbolWide

theorem OMA.solution : OMA.R_oeis_a376118_R1_H3_R1_H1_R1_H4_R1.H3 := MiddleSymbolWide.solve
