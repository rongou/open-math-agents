import OMAReductions.R_oeis_a376118_R1_H3_R1_H1_R1_H4_R1

-- Reuses the merged census by @lastguru-net, with its original credits below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a376118.R1.H2.R1.H4.R1.H1.lean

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
private def v0 : Ready 0 q0 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q1 : List Packet := ([0x4000110,0x4001110,0x4003110,0x4000210,0x4001210,0x4002210,0x4003210,0x5000000,0x5040000,0x5003000,0x5033000,0x5043000,0x5000200,0x5020200,0x5040200,0x5002200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v1 : Ready 0 q1 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q2 : List Packet := ([0x5022200,0x5042200,0x5003200,0x5023200,0x5033200,0x5043200,0x5000010,0x5010010,0x5040010,0x5001010,0x5011010,0x5041010,0x5003010,0x5013010,0x5033010,0x5043010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v2 : Ready 0 q2 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q3 : List Packet := ([0x5000110,0x5010110,0x5040110,0x5001110,0x5011110,0x5041110,0x5003110,0x5013110,0x5033110,0x5043110,0x5000210,0x5010210,0x5020210,0x5040210,0x5001210,0x5011210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v3 : Ready 0 q3 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q4 : List Packet := ([0x5021210,0x5041210,0x5002210,0x5012210,0x5022210,0x5042210,0x5003210,0x5013210,0x5023210,0x5033210,0x5043210,0x6000000,0x6500000,0x6040000,0x6440000,0x6540000] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v4 : Ready 0 q4 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q5 : List Packet := ([0x6003000,0x6303000,0x6503000,0x6033000,0x6333000,0x6533000,0x6043000,0x6343000,0x6443000,0x6543000,0x6000200,0x6200200,0x6500200,0x6020200,0x6220200,0x6520200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v5 : Ready 0 q5 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q6 : List Packet := ([0x6040200,0x6240200,0x6440200,0x6540200,0x6002200,0x6202200,0x6502200,0x6022200,0x6222200,0x6522200,0x6042200,0x6242200,0x6442200,0x6542200,0x6003200,0x6203200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v6 : Ready 0 q6 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q7 : List Packet := ([0x6303200,0x6503200,0x6023200,0x6223200,0x6323200,0x6523200,0x6033200,0x6233200,0x6333200,0x6533200,0x6043200,0x6243200,0x6343200,0x6443200,0x6543200,0x6000010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v7 : Ready 0 q7 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q8 : List Packet := ([0x6100010,0x6500010,0x6010010,0x6110010,0x6510010,0x6040010,0x6140010,0x6440010,0x6540010,0x6001010,0x6101010,0x6501010,0x6011010,0x6111010,0x6511010,0x6041010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v8 : Ready 0 q8 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q9 : List Packet := ([0x6141010,0x6441010,0x6541010,0x6003010,0x6103010,0x6303010,0x6503010,0x6013010,0x6113010,0x6313010,0x6513010,0x6033010,0x6133010,0x6333010,0x6533010,0x6043010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v9 : Ready 0 q9 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q10 : List Packet := ([0x6143010,0x6343010,0x6443010,0x6543010,0x6000110,0x6100110,0x6500110,0x6010110,0x6110110,0x6510110,0x6040110,0x6140110,0x6440110,0x6540110,0x6001110,0x6101110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v10 : Ready 0 q10 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q11 : List Packet := ([0x6501110,0x6011110,0x6111110,0x6511110,0x6041110,0x6141110,0x6441110,0x6541110,0x6003110,0x6103110,0x6303110,0x6503110,0x6013110,0x6113110,0x6313110,0x6513110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v11 : Ready 0 q11 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q12 : List Packet := ([0x6033110,0x6133110,0x6333110,0x6533110,0x6043110,0x6143110,0x6343110,0x6443110,0x6543110,0x6000210,0x6100210,0x6200210,0x6500210,0x6010210,0x6110210,0x6210210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v12 : Ready 0 q12 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q13 : List Packet := ([0x6510210,0x6020210,0x6120210,0x6220210,0x6520210,0x6040210,0x6140210,0x6240210,0x6440210,0x6540210,0x6001210,0x6101210,0x6201210,0x6501210,0x6011210,0x6111210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v13 : Ready 0 q13 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q14 : List Packet := ([0x6211210,0x6511210,0x6021210,0x6121210,0x6221210,0x6521210,0x6041210,0x6141210,0x6241210,0x6441210,0x6541210,0x6002210,0x6102210,0x6202210,0x6502210,0x6012210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v14 : Ready 0 q14 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q15 : List Packet := ([0x6112210,0x6212210,0x6512210,0x6022210,0x6122210,0x6222210,0x6522210,0x6042210,0x6142210,0x6242210,0x6442210,0x6542210,0x6003210,0x6103210,0x6203210,0x6303210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v15 : Ready 0 q15 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q16 : List Packet := ([0x6503210,0x6013210,0x6113210,0x6213210,0x6313210,0x6513210,0x6023210,0x6123210,0x6223210,0x6323210,0x6523210,0x6033210,0x6133210,0x6233210,0x6333210,0x6533210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v16 : Ready 0 q16 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q17 : List Packet := ([0x6043210,0x6143210,0x6243210,0x6343210,0x6443210,0x6543210,0x16000000,0x16500000,0x16040000,0x16440000,0x16540000,0x16003000,0x16303000,0x16503000,0x16033000,0x16333000] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v17 : Ready 0 q17 := playPackets_sound (bs := [[],[],[],[],[],[0x1fff0ca8032486031],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q18 : List Packet := ([0x16533000,0x16043000,0x16343000,0x16443000,0x16543000,0x16000200,0x16200200,0x16500200,0x16020200,0x16220200,0x16520200,0x16040200,0x16240200,0x16440200,0x16540200,0x16002200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v18 : Ready 0 q18 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q19 : List Packet := ([0x16202200,0x16502200,0x16022200,0x16222200,0x16522200,0x16042200,0x16242200,0x16442200,0x16542200,0x16003200,0x16203200,0x16303200,0x16503200,0x16023200,0x16223200,0x16323200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v19 : Ready 0 q19 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q20 : List Packet := ([0x16523200,0x16033200,0x16233200,0x16333200,0x16533200,0x16043200,0x16243200,0x16343200,0x16443200,0x16543200,0x16000010,0x16100010,0x16500010,0x16010010,0x16110010,0x16510010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v20 : Ready 0 q20 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[0x1ffe724c032904031],[],[],[],[],[],[]]) (by decide +kernel)

private def q21 : List Packet := ([0x16040010,0x16140010,0x16440010,0x16540010,0x16001010,0x16101010,0x16501010,0x16011010,0x16111010,0x16511010,0x16041010,0x16141010,0x16441010,0x16541010,0x16003010,0x16103010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v21 : Ready 0 q21 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q22 : List Packet := ([0x16303010,0x16503010,0x16013010,0x16113010,0x16313010,0x16513010,0x16033010,0x16133010,0x16333010,0x16533010,0x16043010,0x16143010,0x16343010,0x16443010,0x16543010,0x16000110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v22 : Ready 0 q22 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0x1fff2cea02ec86031],[]]) (by decide +kernel)

private def q23 : List Packet := ([0x16100110,0x16500110,0x16010110,0x16110110,0x16510110,0x16040110,0x16140110,0x16440110,0x16540110,0x16001110,0x16101110,0x16501110,0x16011110,0x16111110,0x16511110,0x16041110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v23 : Ready 0 q23 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q24 : List Packet := ([0x16141110,0x16441110,0x16541110,0x16003110,0x16103110,0x16303110,0x16503110,0x16013110,0x16113110,0x16313110,0x16513110,0x16033110,0x16133110,0x16333110,0x16533110,0x16043110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v24 : Ready 0 q24 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q25 : List Packet := ([0x16143110,0x16343110,0x16443110,0x16543110,0x16000210,0x16100210,0x16200210,0x16500210,0x16010210,0x16110210,0x16210210,0x16510210,0x16020210,0x16120210,0x16220210,0x16520210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v25 : Ready 0 q25 := playPackets_sound (bs := [[],[],[],[0x1ffea70e02c704031],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q26 : List Packet := ([0x16040210,0x16140210,0x16240210,0x16440210,0x16540210,0x16001210,0x16101210,0x16201210,0x16501210,0x16011210,0x16111210,0x16211210,0x16511210,0x16021210,0x16121210,0x16221210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v26 : Ready 0 q26 := playPackets_sound (bs := [[],[],[],[],[0x1ffe8704028ce4031],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q27 : List Packet := ([0x16521210,0x16041210,0x16141210,0x16241210,0x16441210,0x16541210,0x16002210,0x16102210,0x16202210,0x16502210,0x16012210,0x16112210,0x16212210,0x16512210,0x16022210,0x16122210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v27 : Ready 0 q27 := playPackets_sound (bs := [[],[],[],[],[],[0x1ffe924a02f046031],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q28 : List Packet := ([0x16222210,0x16522210,0x16042210,0x16142210,0x16242210,0x16442210,0x16542210,0x16003210,0x16103210,0x16203210,0x16303210,0x16503210,0x16013210,0x16113210,0x16213210,0x16313210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v28 : Ready 0 q28 := playPackets_sound (bs := [[],[],[],[],[],[],[0x1fff0e680290c6031],[],[],[],[],[0x1fff2ce802b304031],[],[],[],[]]) (by decide +kernel)

private def q29 : List Packet := ([0x16513210,0x16023210,0x16123210,0x16223210,0x16323210,0x16523210,0x16033210,0x16133210,0x16233210,0x16333210,0x16533210,0x16043210,0x16143210,0x16243210,0x16343210,0x16443210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v29 : Ready 0 q29 := playPackets_sound (bs := [[0x1ffe4b260312e4031],[],[],[],[],[0x1ffeeb2c02f0ac031],[],[],[],[],[0x1ffe512802d246031],[0x1fff290602a6c4031],[0x1ffe490c02a708031],[0x1ffe52ac02e68c031],[0x1ffec4ea026ce8031],[0x1ffe846c02708a031]]) (by decide +kernel)

private def q30 : List Packet := ([0x16543210,0x26000000,0x26500000,0x26040000,0x26440000,0x26540000,0x26003000,0x26303000,0x26503000,0x26033000,0x26333000,0x26533000,0x26043000,0x26343000,0x26443000,0x26543000] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v30 : Ready 0 q30 := playPackets_sound (bs := [[0x1ffe4cea02cea4031],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0x7f4e00693803ea90e02490e031]]) (by decide +kernel)

private def q31 : List Packet := ([0x26000200,0x26200200,0x26500200,0x26020200,0x26220200,0x26520200,0x26040200,0x26240200,0x26440200,0x26540200,0x26002200,0x26202200,0x26502200,0x26022200,0x26222200,0x26522200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v31 : Ready 0 q31 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[0x7fcacc006508e0326ca031],[],[],[],[],[],[]]) (by decide +kernel)

private def q32 : List Packet := ([0x26042200,0x26242200,0x26442200,0x26542200,0x26003200,0x26203200,0x26303200,0x26503200,0x26023200,0x26223200,0x26323200,0x26523200,0x26033200,0x26233200,0x26333200,0x26533200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v32 : Ready 0 q32 := playPackets_sound (bs := [[],[],[],[0x1c43801f51806a5260272e4031],[],[],[],[0x1e3601feae900270a8031],[],[],[],[0x1d1b007556003f290a02f04a031],[],[],[],[0x1ffdce0070e86030684031]]) (by decide +kernel)

private def q33 : List Packet := ([0x26043200,0x26243200,0x26343200,0x26443200,0x26543200,0x26000010,0x26100010,0x26500010,0x26010010,0x26110010,0x26510010,0x26040010,0x26140010,0x26440010,0x26540010,0x26001010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v33 : Ready 0 q33 := playPackets_sound (bs := [[0x1ffe650e0308ae031],[0x2ce00fff0e8a03268a031],[0x1f5b007c170072a4e032a6c031],[0x1ffe70ea0270e4031],[0x3ff47e003392501672401f9ac01ff04c802728403e07c00ff295301963201f996007fbcc200b29900c17007f9ab6000d095806588c07ffe6a4e027048036],[],[],[],[],[],[],[],[],[],[0x1fff0c6802a468031],[]]) (by decide +kernel)

private def q34 : List Packet := ([0x26101010,0x26501010,0x26011010,0x26111010,0x26511010,0x26041010,0x26141010,0x26441010,0x26541010,0x26003010,0x26103010,0x26303010,0x26503010,0x26013010,0x26113010,0x26313010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v34 : Ready 0 q34 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[0x1fe8b0032a6006912e0306ac031],[],[],[],[0x1ffcd80712ce028b04031],[],[],[]]) (by decide +kernel)

private def q35 : List Packet := ([0x26513010,0x26033010,0x26133010,0x26333010,0x26533010,0x26043010,0x26143010,0x26343010,0x26443010,0x26543010,0x26000110,0x26100110,0x26500110,0x26010110,0x26110110,0x26510110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v35 : Ready 0 q35 := playPackets_sound (bs := [[0x724b001bb7003e72ea0284ca031],[],[],[],[0x1ffe528a02eca8031],[0x1fff265002ae6c031],[0x1fff304a026d08031],[0x1fff2eca02a8e6031],[0x1ffee6ac02ae4c031],[0xfff238901523901fffba4c009ab100fffda25c054d9c07ffa76006864e02ad2403fff542801378501ffc73006eb28030468036],[],[],[],[],[],[]]) (by decide +kernel)

private def q36 : List Packet := ([0x26040110,0x26140110,0x26440110,0x26540110,0x26001110,0x26101110,0x26501110,0x26011110,0x26111110,0x26511110,0x26041110,0x26141110,0x26441110,0x26541110,0x26003110,0x26103110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v36 : Ready 0 q36 := playPackets_sound (bs := [[],[],[],[0x1fff248c032c6a031],[],[],[],[],[],[],[],[],[],[0x1ffeb128026e48031],[],[]]) (by decide +kernel)

private def q37 : List Packet := ([0x26303110,0x26503110,0x26013110,0x26113110,0x26313110,0x26513110,0x26033110,0x26133110,0x26333110,0x26533110,0x26043110,0x26143110,0x26343110,0x26443110,0x26543110,0x26000210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v37 : Ready 0 q37 := playPackets_sound (bs := [[],[0x1ffe9250032f0c031],[],[],[],[0x7fd807c3b00724ac0250e6031],[],[],[],[0x1ffef29002ae64031],[0x1fff24ec0292ea031],[0x1ffe64e8028724031],[0x1ffe6b3002e730031],[0x1ffecb2402a724031],[0x3ffde560050e0807ffec65002728a03fff637201965201fffbc4b00bcc200fffe49d804ca5007ffecf3003268a036],[]]) (by decide +kernel)

private def q38 : List Packet := ([0x26100210,0x26200210,0x26500210,0x26010210,0x26110210,0x26210210,0x26510210,0x26020210,0x26120210,0x26220210,0x26520210,0x26040210,0x26140210,0x26240210,0x26440210,0x26540210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v38 : Ready 0 q38 := playPackets_sound (bs := [[],[],[0x1ffe512a028f2a031],[],[],[],[0x1ffead300292b0031],[],[],[],[0x1fff0e6c02c6a4031],[0x1fff2c4a024a68031],[0x1fff0e8602eb04031],[0x1ff3ae006d0ae0292ec031],[0x1ffec46e02e46a031],[0x1ffe684e0264e803fbf00fc0600d165806590807ffece7002f0a803cbc01fffb19400b49180fffd14a004e55007ffe64d002846c036]]) (by decide +kernel)

private def q39 : List Packet := ([0x26001210,0x26101210,0x26201210,0x26501210,0x26011210,0x26111210,0x26211210,0x26511210,0x26021210,0x26121210,0x26221210,0x26521210,0x26041210,0x26141210,0x26241210,0x26441210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v39 : Ready 0 q39 := playPackets_sound (bs := [[],[],[],[0x1ffe528c02aec8031],[],[],[],[0x1ffe692c02c708031],[],[],[],[0x1fe18018bb003f12e402a8e4031],[0x1fff0e8a032684031],[0x1ffe8d0602c4a6031],[0x1ffe8b2c02728c031],[0x1ffef06a02e508031]]) (by decide +kernel)

private def q40 : List Packet := ([0x26541210,0x26002210,0x26102210,0x26202210,0x26502210,0x26012210,0x26112210,0x26212210,0x26512210,0x26022210,0x26122210,0x26222210,0x26522210,0x26042210,0x26142210,0x26242210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v40 : Ready 0 q40 := playPackets_sound (bs := [[0x3ffda1d406149007ffeb28e02e72a03fff958701659401fffa4b380a1ab00fffca25805d61007ffe6aec032648036],[],[],[],[0x1ffe86b0032ea8031],[],[],[],[0x1ffec46e028e64031],[],[],[],[0x1ffee4ca02d0a8031],[0x1ffe50c6030ca6031],[0x1ffeac6e02af28031],[0x1fff2a46032c84031]]) (by decide +kernel)

private def q41 : List Packet := ([0x26442210,0x26542210,0x26003210,0x26103210,0x26203210,0x26303210,0x26503210,0x26013210,0x26113210,0x26213210,0x26313210,0x26513210,0x26023210,0x26123210,0x26223210,0x26323210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v41 : Ready 0 q41 := playPackets_sound (bs := [[0x1ffed24802e724031],[0x3ffd24e004a19407fff0f2a0324c603fff724801629501fff92bb00ac4a00fffe5ca00561d007ffe86d002490a036],[0x1ffea84e032e6c031],[0x1ffe6e4a026f24031],[0x1fde01fed29003284e031],[0x1ffe492e02f124031],[0x3ffcd9e005a4a007e3601feca8e028e6a03fff469701428301fffac3a00caba00ffb66007dd25404e1d407fff072e02e924036],[0x1ffeb30c024ac6031],[0x1ff360e0007286c03284c031],[0x1ffef2ac032506031],[0x1ffe512802e4c6031],[0xfff985401974201fff9b2280c4b100fffc991c0594c807d6e01feb2ce02a8640362c01ffc9d18048d9407fff068c0270a8036],[0x1fff2a7002ae48031],[0x1fff290a02c84a031],[0x1ffe472e032e6c031],[0x1ffe925002ca46031]]) (by decide +kernel)

private def q42 : List Packet := ([0x26523210,0x26033210,0x26133210,0x26233210,0x26333210,0x26533210,0x26043210,0x26143210,0x26243210,0x26343210,0x26443210,0x26543210,0x36000000,0x36500000,0x36040000,0x36440000] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v42 : Ready 0 q42 := playPackets_sound (bs := [[0xfdbe01f756401754201fffb49380c3a900fffce618055e0807cd5b000665803356c001cc3b00ba9180fffc9e18065d0807ffe4b2c0246ec036],[0x1fff0cea026eca031],[0x1ffe490c02e708031],[0x1ffe70ac02704a031],[0x1fff306a02ca48031],[0x3ffd1e4c055a4807ffeaf280304a803fff943601762501fff9bcb00b22900fffdd09806509407fff0c6e02a4c6036],[0xfff752801243601f61807fa9c100ba3100fffd24d8064d4807ffe7250026f2403fff239801479301a3600ffc3960006f2ac0328c6036],[0xfff293601786401fffc93a80a31a80fffde0d804a1d007fb9300071b00f91ca00b42100fffc95d806251407ffecf2a030f26036],[0xbf007ff654701469501f73c01fe4eca0286ca03fff683701695301fff9bab009bb200fffc8e5c05920c07ffee46802cb24036],[0x3fe8d803342501859301fffb21c00aa4100dfe01ff37803287401784201fffa3ca80942a00fffd5e18065cd807fff264802a904036],[0x3fe057000d9e10048d5007ffe68b002a84603ffa0e00e58dc04e24807fe9c007faa4b00992b00fffc8e54050e4807d7601feb24c0324e6036],[0x3ffda4a006150c07ffe8a7202a53003fff267401964301ffff7801c99300c4ba00fffd0dd805254807ffea51202af2c036],[],[],[],[]]) (by decide +kernel)

private def q43 : List Packet := ([0x36540000,0x36003000,0x36303000,0x36503000,0x36033000,0x36333000,0x36533000,0x36043000,0x36343000,0x36443000,0x36543000,0x36000200,0x36200200,0x36500200,0x36020200,0x36220200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v43 : Ready 0 q43 := playPackets_sound (bs := [[0x1ece8ec00007e10b00070a68032a64031],[],[],[0x1d7a50600001b7c03290600072a4c032e84031],[],[],[0x7d64d800060b803603e0007124e0268ea031],[0x1f9ff003fec9f00070e5202f084031],[0x3bd600fff12c80328e6031],[0x7b9d8007ca270006ca90028a70031],[0x1d81801ffaee0006cf1202f306035d80699e003c98067e79600003362901237801fe59b600007ce9633000006c85003126c03257001ff43e3f00000d651805da5007f5078001f3ada1f000001b44900a9b900fb0c03e20b000c8d6404e19407f0c38001f00f8007c91a004a25407d11801f28c01c924009ac100f949e17000003eb54e0003328901457201fe94c00ff6f8072aec02c64a03a],[],[],[0x7fc83006e47002684e031],[],[]]) (by decide +kernel)

private def q44 : List Packet := ([0x36520200,0x36040200,0x36240200,0x36440200,0x36540200,0x36002200,0x36202200,0x36502200,0x36022200,0x36222200,0x36522200,0x36042200,0x36242200,0x36442200,0x36542200,0x36003200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v44 : Ready 0 q44 := playPackets_sound (bs := [[0x1f87600df87000726ac030926031],[0x1d04360001fb238006650a0270a4031],[0x7ed3c00ffbb8072ae802a906031],[0x1ffecd458000066a9003086c031],[0xffd7e00fd398001939c00cab180fa4fc003fda09405a5cc07d45f8001ff2e460270a403fff99600646ae0328ec03f06c00fbc46000e55008618dc07e803700007e7fb0006a70e02c52803fff5b807e0d6404dd9007d3ac007f580c00066ace02a50c03f6238003ff4917c00000ce59005e24c07263c000e78c00608e0035c8e0006926a02cb2403a],[],[],[0x762312c00001f8a78006af26024ea6031],[],[],[0xfffe52ac02b268031],[0x7353001f29160006530e028a6e031],[0x1ffb9160006eb120268ce031],[0x1c4130007ec5c00668f002470e031],[0x1e6c16e00001f7b3800730e8030ae403ed216c0000fe39f8000e10d805625007f99600cfd801a44b80c34900e7b00695803e899f80003756801879601ffdebf60001b1ca80ab2180fd0b92c00003f3c18003845601639501ffffe8d0402ea6403ffd8c0315bc001acbc00a49900ff492300003e52bc000c921c04a61806fdc00ffe652c026f0403a],[0x761807e0ce700006a870025086031]]) (by decide +kernel)

private def q45 : List Packet := ([0x36203200,0x36303200,0x36503200,0x36023200,0x36223200,0x36323200,0x36523200,0x36033200,0x36233200,0x36333200,0x36533200,0x36043200,0x36243200,0x36343200,0x36443200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v45 : Ready 0 q45 := playPackets_sound (bs := [[0x3ffd62dc0006ae52024930031],[0x3fffe929c00006846c028cea031],[0xe6e7e0003ff91c380a9b900ff773b0001ffde520060d0807fff9235e00003382501697201e0c03a90c9e0000071060034ff001ba2990a3ac80ccf801c33c003e41e003892401462301f2a7f700001f010e000686b00328ea03f50c00ff369701358701fc600dee4e0001faa718000708ce0312c403a8e007e77007dd0e00609d007eef007d8b00646f002ea4c03a],[0x75b90c0001d8c03f8a600068b2e0270a8031],[0x1e9601efc03ee4860268c4031],[0x70518007dcf00664d002b284031],[0xe33095800003e4798003823501632401faf807e9601a3cc00a3c100fb41fae00000fbeeb6300000324860193460187600e5ff8001fba260006530c02b30803719c001a37003ffb92300994280fe59ef00003ffcb9b009bb200f982e000d4601cf3003947501357401f3ee580007f9e05c000068c7202f12403fca6cb00000fac98f600000e5c9404994c07e4253000062bf000d630c0006c50602ca6403a],[0x3fff97f00072cea024f06031],[0xc300d4300616c00c7070006cf24030ea4031],[0x1c1eac0007ce3c0070ca4027084031],[0x386b86c00003fe9e003492501942501f028c001fd56006c4b202a65203e3e670000ffe927003264e03fff3680c6000006ea900284e603e13c00ff87003953601593201f0660073d803047001c9b40092cb80ca9801fec03e7549f00000d1ce406150c07ffe3563d800003859701769301fec300fd7d6300003432701543601f47cb0001df3800df3006d052024b2e03a],[0x117801a36cb00003ff9a2c00bcc100d3370007b8860003ffcb1a80acc100f815c003f787e7800003538901527801f5f160007dc8e00193c980ca1900ff2cc01fc988f00001a14280b92280ffe63e003892701896501fe0b380007e540ec000064cb20284c603e2b02dc00000fce998000e49d405960c07fffbf030000d14d8051cc8071b00faec03cb62980000672ce03284e03a],[0x8ec00729fc000fa0e00d1a60064d0807ff6f806c90a02ce8403e2259c0000fc70e000e4e1004e1c807d94c0077700fbb4200cbb200c91c006dc870000ff5db8000dcd5005c94c07f143f00007cd97c0007126e02a4ec03ea6770000fa9e3b00003279601968501a8b800df4c007ff368501736201cab003043001f726000fc4a380b9a100c42e001f13e000ffe6ad002cb0603a],[0x1c17cc0007d5fe001cc1200c23980fce3800fa47fec00003387601763201f34270001c60c003e6a8e02b24c03ff5238c00000f839c003294801645701fc8fd80006bb00ebfe001ac1b00c1a280fffe1924051a5c07fb5801f666007052e0330c603ffffdd0e40614d007c390c600001ff7bc00d09d405d14c07c7403000065b6c000d2b00686f003072403a],[0x71a58007f7af0006a92e024d0803e95e003d3e007933c000d4ca406494c07c3e78001f864e000670f20330c603ffd1e00ee46001b9a400ba9400e570060984b800003f4f18003346701983601b0c03d0a060000603e003f17c0019ca400c2b200fc1770003fcb803234501934201fec0e003f304e02ac6803e2de2b800003ee03e0003835901867201fc2fa360000069260033c2de00006684a0324a803a]]) (by decide +kernel)

private def q46 : List Packet := ([0x36543200,0x36000010,0x36100010,0x36500010,0x36010010,0x36110010,0x36510010,0x36040010,0x36140010,0x36440010,0x36540010,0x36001010,0x36101010,0x36501010,0x36011010,0x36111010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v46 : Ready 0 q46 := playPackets_sound (bs := [[0x72af8007d667000668520330e603e48f000fdb3003782901569201f8df8007fb41a00c23180fd3caee00000e3601eab003289701328501f443001f01e00706b20312a603e21429c00000d24c0077e7df800003276801398201fc37db00001f1f330001cb2400c21a80f9a1c00340c01f234801683701f2bc01f0601b80000668520324b003ff8f9800dd478001b24c00cb4200fffc925805209407ffef2d0026ca403c,0xfc1130000fdf06ae00000d492404961c07f9ec03eeb00fc49a80c2b900ffb63ac00003f93ef0000d64d004958c0620e003fc28c007072e02c4e803fff683021293401d7e00ceb801f078c260000070c6e02d0e603cd806a0819c00000fa6f03e00000cc924059e5007d7601fb03001a29400994b80fbc4cf00003f89c00c8e5005a1c807c4ab800194600d736001c12b00cb1180d7530007ffdf38000d0a5c06115c078300dee01f24e0068e70030ce803c,0xff45801e8c1300003897501238401f1eb001b1f00312ef8c00001934280c3a980f9e01fb2f8000f95630003329801739601fd0a6c0001f6370019a2b00a1a900ffb7003071c001e4e9c0003265801694301ffffb16006ea6c02e6ca03fc71800343c019b26000c9960060a5007ff02df80006b2d00330ca03f07c00193cb0003ffba9200ca4100fffff592401897201ffc55801aed4c0003342801637501f9530c0001f3d46600006cea8030e6803c],[],[],[0xe75c00ffe4ea60328c4031],[],[],[0x1ced78001f918072a7002ed08031],[0x12300ff81cf600006904c02a8e6031],[0x1e229e0001fed26a032f08031],[0xe12cf0000ffe70c80268c4031],[0x1f57801f418c001924a809a2900fa2b003e71bc000e109404e25007feb0078300fc2bc80c4b900fffc5be001b44810cab010ffed5c00f923a80cb2980f9316000fff600dd4e005d21407ff7006e36003f0872026d3003ffe4f003e4d2a02a648032fc01cde00e0b007d4e50048e500621c00e8b6001ffa58006852c0250c603a],[],[],[0x725c01ff084e030684031],[],[]]) (by decide +kernel)

private def q47 : List Packet := ([0x36511010,0x36041010,0x36141010,0x36441010,0x36541010,0x36003010,0x36103010,0x36303010,0x36503010,0x36013010,0x36113010,0x36313010,0x36513010,0x36033010,0x36133010,0x36333010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v47 : Ready 0 q47 := playPackets_sound (bs := [[0x39a06000ffee530032e4c031],[0x1fc8b8001b65800fa7c0065308026e48031],[0x1ff601fc98072a8c02a704031],[0x41c00684ff0000fff26e8027284031],[0x1c5b007f666001c39c809a4c00eee01ff3ee003964701824301fff994300b92a00fffee5c000cc9240495e006d5c00c19801e9c0341c01ac1480cbb400dd5801fe7be003935801235701ffd7601837003578601594201f5ec01f518064ace026f2803feee003f9300d5d180588d007fbcf003eb250026f2803a],[0x1fee860001f51806f30a033046031],[0x1f3e01adc03ef08c02724a031],[0x76ec01fe64c8028ac4031],[0xee7803ec300d4e1c05158806b2c00e6601f52c01bc18109c3c80faae00ff458301549201fff91cc00cbc100daf007f5803e926003862501964301f6f807f7e0193ca80bcb280ffd1800fa37c003598601897501f6b40e00007dc778001a92300cc3a00fa6c2180000ffe9270032c6403e2c7000ffcf80664ec02c6a803a],[0x1ff3a3f800072c60424af2031],[0x1d81e001ff26ca02e704031],[0x7b8c01f4fd1e00006ea4c032ea8031],[0x7fd65801f462701943501ea3003e5780380c019c3280993200fffc3f801a41480aa1300ff1a6007ce25805518807ffe3518003327901734501fbeee0007fb29c8093c980dee01adc03e0121c0000d5d2005d94c07ffffb91a80bc4a00fd666000d09801f439601634201f047001e3e00cd7006d2e04304b203a],[0x1d4601f67e0072a50032a8e031],[0x1d29801fead2402b284031],[0x79bc01f6c2d80006730e02ca86031]]) (by decide +kernel)

private def q48 : List Packet := ([0x36533010,0x36043010,0x36143010,0x36343010,0x36443010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v48 : Ready 0 q48 := playPackets_sound (bs := [[0x1fcf5b00007c443000726ae024d28033578007e93980003473001e0cc003743501643201fefc01fcd80728ac026ea403ea87000f1f00747803457801573601a8c03b7807ff496301286301f0d3001fe8f0c02526a03f9c3000f977800c94e4049a5007fffe51d406618c07fe558001f0d1ee0000646ae0286ec03fffe684e0330e803a],[0xeccfc000e1601c4dad80000ca59c04e15007fddc03e6eca0284e603eb2c00eab007aae60003462801289501ea3003b16e0007ccabe0001a99400a4b180fff20c00e98ac00066d2402f264034e78006c300ff398501834501ffc8cec00066ae802c4a803e4a18003e3e8bc0000cc9d006195007c34c007fa9cb80aa1b00fb7c03f4b00f92f0006468e02ace403a],[0x7fdaf00664ac02ad0403f15d0e00003f0ef000e58d4049d5007e49801f8d806b28c02e50803fff725401365201e4c03043001f3d806e8a602912403f4b00ede01f742601347201f808e0007c34c007290e03052a03f6de003fd8d60003529301489201fff9986e0000d0d6006114807efec007cb82ec00006ad2e02e90403a],[0x3aec03fe61d805248c07e4601f1fe0070a72026aec03ffffe589c05095807ffe777000c95a005a25007fdb801ffe4dd4048d90072980319c01ff2c01cb9200a3c900fcf801ffca4d404914c07ff85807ca51c050dc807fff305f80003623801748301f53b7f00001f026006e50a02d30803a],[0x7bb807f7e01b12480cb9400ca5e001fe25b000d099405d50c07c4b05c00007e25f8001aa1c80b39400ffe8bc00cf1dc0006852e032ca8030fe006dfd60003518066b803273901984701fe63001c89800cc4c006f052032eac03e5cf800377c01f856901754801fcbc01ffd0a140590d4063d60037b660007ff869401965201a53003f3d803ae3800708d202a4d003a]]) (by decide +kernel)

private def q49 : List Packet := ([0x36543010,0x36000110,0x36100110,0x36500110,0x36010110,0x36110110,0x36510110,0x36040110,0x36140110,0x36440110,0x36540110,0x36001110,0x36101110,0x36501110,0x36011110,0x36111110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v49 : Ready 0 q49 := playPackets_sound (bs := [[0x9e3800304ce0007d496001a94380b39200fffff236701487501f973001fec9060324a6030ec01f95800fe8600dd0e405d61807d76c007ff746301825301c57003fef5e001994200bb2a00d0f007a9470000ff348601483201fd5e007f91a30093ca00fb3f003ea06003934501247301fd039e00007e17f0006472c02e48603eb806a06003e3a6003483701987201f010fe00007ea31c0006a8ce03064803c,0x70a3001fe526a02af0603f904d80003f7806b2fc000d921405e51407ffec87002a684036ae007feab003493801962801ffd55c007092e0246c803ffb3c03e6bf0001ca3c00cb9b00c19801947003e43060003362401954201fff46e001a9cb80acb980fa13003fd8a1004918c07cbf007c216001bc2c80c3b180d49c007f95e00cd22404e11c07abc00ffe4d0a026c8a03c,0x7686b0001f2b9f0001a94b8092c200f81f003f3300c9960065e1407cfb6001f0ec01b94300b12280fe8600fd55800d0da405649c07ffffa43980bca980fffff729501568201fffc9ab809a2b00f8db3c0003e7c9b80003976501283501f0b2e0007faaff00007064802af2603e4c460003fed6003356701953701fab18007ff623501256301ffffe6c4a02d26403c],[],[],[0x7797001f28e0072470028e64031],[],[],[0x7c600fccb003e7308024926031],[0x71c1c001ff12ec02f2c4031],[0x1fff9d8007284c02b2c4031],[0x1f76c00737803ea930030f2a031],[0x3ffff873021764501fffc1a30094c180ffe94c00dcd080520c807ffc13001f853901273801fffff12ce0292ce03fe4d801f768021486701f2d530001e79c003e46ac0312c803fffd7003537801687301ae5e000fffd0a5405164807fbac03e684a0324c603a],[],[],[0x7349800759803ecf2802d248031],[],[]]) (by decide +kernel)

private def q50 : List Packet := ([0x36511110,0x36041110,0x36141110,0x36441110,0x36541110,0x36003110,0x36103110,0x36303110,0x36503110,0x36013110,0x36113110,0x36313110,0x36513110,0x36033110,0x36133110,0x36333110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v50 : Ready 0 q50 := playPackets_sound (bs := [[0x1ffe712a02d2ea031],[0x24e00ffe6b0e032c84031],[0xfffe52ac02b2e4031],[0xfffef28a02ace8031],[0x2a38003ff92ca009ab900fff4b00d0e5c04a59407ffead300312c403eab803fe4c00d208c04e18807ffffbc2a00c13180ff126006e5c00d2164065d4c07ffed0ae02a8e403f796003ff994c00b9ca00fffd25a0058c9407fb00ffa380728ec0272c403a],[0x381f6000fff2a70032e84031],[0xfffe692e0290ac031],[0xfffb9180068c70031268031],[0x66007fd6e00e4c9c0614d807ffee6c802a92603fc49801f425601759401ffff798501896501fffc11b00acb980fffe591c04a5d406d5c00ff411f8000664c80284a603e59803f8f803536801893401ffc87e001f285701846301ffd2b006c472028ce403a],[0x1ffecea6032ec4031],[0x756006baf000ffed0b203052c031],[0x1ffea87002b268031],[0x1c7007ff723501297401fe83803f046e032a4e03e7ecc000fa9600d164805a1c807fff290a0312ea03ffffe5a14065c9007ffe8eca02eb2803ffbfc03984501874301ffdfe01a94980ac4900ee7007fd3801f624301592301fff82f00072aec02b30603a],[0x71c1c001fef08402ea84031],[0x6e600ffa5c003ece4a0330a6031],[0x3fe4b8036ae006d0ae02b06e031]]) (by decide +kernel)

private def q51 : List Packet := ([0x36533110,0x36043110,0x36143110,0x36343110,0x36443110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v51 : Ready 0 q51 := playPackets_sound (bs := [[0x1ffe78066a5002d30e03ffda7003734601586201f19c01feac900290ae03ffb001ff4e007e4d2006491407ff5c1e0006924e0250c603fff759401853401c1600db52cf000007f9bc010ab1380fffff4526013465019636000face00fcb1c00921c00fcc8b8000ffee4920328ea03a],[0x1fff30ec0324ac03ffa1700316380070f2602ac8603fffeac90032ae403fd4601f827401298301bac0357f60006416003e4cf202aed203e43d8003f5f00d165805d14807d670072dc00fc99380b41280f8226000ffef0ca02ca8603b1807ff238901794801f50c01db600e72c0064d26032ac403a],[0x7fd2e01f329601834201b5e00ff701c00193a280c23180f9fcc0034be00610d8003298701456301fffb41200c24900ffbc03fd5a600650c80609803fd2bc006ecb002648a03fff52c0191ac00cb3a00c8ec00713803ffcac300cb1900ffffc1ca80a3c980f8e1800ffea50c030ca403a],[0x12c00fff2a6c026c4803ffc6c03563401483201ffff693801475601f296b0001feca8e03250803fff594801693501829800f6dc007c97c006864a02cb0803fec5c00631c00e19d4050d9407ebe01f9fe0070cae02906e03c18061fc00e1601f694701685301fedf00c5ef000706ca02d2a603a],[0x64c03f3807fb9b480943a00fffe60d40560d007fff556003425601837501ece00fb7b800f9c3380c93980fffda5d406518807d23560001fec03e4a8602912403e1b38003ea5803583901489301f2c6007ec0f00066c4e02c68403e57e003fdc918064994062df000c83006566003f06b2028ca403a]]) (by decide +kernel)

private def q52 : List Packet := ([0x36543110,0x36000210,0x36100210,0x36200210,0x36500210,0x36010210,0x36110210,0x36210210,0x36510210,0x36020210,0x36120210,0x36220210,0x36520210,0x36040210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v52 : Ready 0 q52 := playPackets_sound (bs := [[0x1fae01fe48b202d0ae03b7807cd1800387e0076cc00ca4d405658807c9c960001fc430019acb80c39900fffd52240519d407ffe8af002e50603ffbdfc003d09c001b9ac00b14980fff03b000e0d9006595007d5d8018f5800f83c006f26c032ca603f9b00fc2f800e491c0564980736b000ff176007268402926403e52f000ff529801624801fff04c00726d002b12403c,0x3f51807d51d805e0900667c00fff2ca60286c4031dc01fffa43480b11b80fa356000c836001d1c03625901482701e4c03b1807f942280a39280fffff869201456201fffb992009bc900fffcd598001cb9180a39180fcb7003fd09cc0560c807fffe099404a5900694c00ff601ffc9ce004d89007fff287002652a03c,0x1db2c007d86b00070872028ec403fff1c3f0001c1a380aa1380fffcdd580651d407fca600f9b2400a11c00ffa3807cd19c05d60c07ffeb12c02a86c03ffe9c03457801375601fef700d0be001ca3380c22980fffff237601584301fffff2eac026b0403fe700ff754801683201f7f807fcb006b25002870a03c],[0x7ffff0ace03248e031],[0x3ffc29c0064c900330c6031],[0x76a3001f19ee00066a8e02a704031],[0x483000cbf007f17006a6ce0246c80377c01a95eb80000fff250e02ca48032f6006bb00f4e019a13c0003872401857201dbc031b70c0001f2d660006468e0272ec03e15d9600003ecff8003486901956301f77300199b800c198019a4c00c49900ffffbc9b00b9b100fa61800f84b003649801783201f172c001ff308a026f0403fffa50e000690ea02c6a403a],[0x5b0038ec01bfc036f806f06c030c8a031],[0x1ffe8c5002c648031],[0x7ffff0f2c0306ea031],[0xffffd9ce004965807f11f0006bbc00c05d800191b3809c4a80fffff524601832401fffca9200bc9900d9f801ffdaf8003987601347601b3c03fef2c006ea6802eac603f11be000316c01f482901894201f04c01f066007246a0252a8031fe0071b00ff583901852701feff00f04c006ad2e02a92c03a],[0x7fffeae804328c6031],[0x1ff8a41600006a46802cb26031],[0x76c38007ca4c0064930027248031],[0x18601ffe5cd805164807fffd1e180655d807f9ab8001ffd8070e4c0306e803fd9218001f624501478201f4b807ff265901867201977800d4fc0070be003e6ad20304b203ffffe4d5c05e14807ffffa4bc00ca4300f89f00362c01fef003834901765801ffffeb04e02d0e403a],[0x1ffeed1202870403fc2a60003e04d8003593601758301fbb807e9601c4b200ac1a00f93b003ecfc00de25804dc9007fa39800faa1b0091b200fffff793801438601fe7fe0007f9cc380c3c980d6e01bad6380000ffec4b20328ec03ffffe4d5805c8d007fffe7f60000724ac02ec8603a]]) (by decide +kernel)

private def q53 : List Packet := ([0x36140210,0x36240210,0x36440210,0x36540210,0x36001210,0x36101210,0x36201210,0x36501210,0x36011210,0x36111210,0x36211210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v53 : Ready 0 q53 := playPackets_sound (bs := [[0xef007ff896701483601f7b807d57801c9ab00a44900fffd25e005624807ffed5c00199340094a180ff2e00fb7c18000d9ca405a49c07ff3cac0019c9400a42900fde01db4b0003e445fc0000e492006149007e2eb60001f6f80684ca02ad2803fff478601728501f74bc001fea64e02ce6803a],[0x7ffcc2b00cb1a80fffff974601824601fadc01b47800d760193c200ac2180f81598000f9e01f793801942601e8600ff99600690e602ed2403ff935800e5b80194a380a4c280da5e001ff556ec0000e1e580658d007feccc003f2e9002c4ea03fff573901478201fffff2f00432e8c03a],[0x61807fb5e00cde1405d94806681800373c01fa3806f24a03284603f5560030c18007e249c064d1807d57801fc67c001b14180bb1900fc3bc003ff9b1280b3c900fffd1c98055e4c07ffffa44900bc2900fb0c03443001f954701563201fffa8c03536801356401f73380070b00fe17000652b0030a6803a],[0xe6b803f7807cde540659cc07ffffc22b00a2c900f7e01fffaa4300c21300fffff428601345601d1fc003ffa300724b002d08a03fdaac000ffea4d00326ac03ffb0c03398401789301fff0601ab4980c2c900f9ae00f89f800d15e005d4a006f5803fff859701842301f6cec001ffd94a4048e5807cabe001f2df80070ace0304ec03c,0xe778035d807c8d5c05a5d007e700d94c007f921a80b42180cacc0071d803ff994a00b94200ffffa49380cac180fffca1e405d61006e6e00338ff0001f46f8006c912026cea03e449f80003fcd1d40588d007ffea4700272ea03df806fd6b0000f827800d09a0051c9407dee01f68060006872e0324ea032bc01faf807cdd1405d8d407d4601fa43d8000668ca02d28603c,0x3ffe3ab0006a4ec02f26803518062fe003ed5e003683901835601ffc38c006ce7202b0c403f29c00ff965701943601f46c01fed12a028e6403ef700ff528901398601b1600f108180001ffd90dc0655c807ffffb42280a9ca00ddb801f64e007d9c9405254c060980315f8007f9abc00b3a180deb007ff379401598301ffc65c00704a802d06803c],[0x7cd807de20c00068b2c02cb06031],[0x7fffed2ae032a48031],[0x11b00f3f70007eeac0068cae0270ec031],[0x3f996000ff5c03253901967301f11c01ffd1cd40651c807fffd89e0065d0c07cf00f813003eea68030ea403473001a2b003ed06c000c8de4051d6407df278001fe6ed20264ea03e843000f88b003496301245301f1df001ff0468032e8403ffa0dc003738501927501ff6d803ec8ae030a4603a],[0x1d7b007f2bc00730ec02e506031],[0x25c0301f001fea8c40330a4031],[0x1ffea4ec030e68031]]) (by decide +kernel)

private def q54 : List Packet := ([0x36511210,0x36021210,0x36121210,0x36221210,0x36521210,0x36041210,0x36141210,0x36241210,0x36441210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v54 : Ready 0 q54 := playPackets_sound (bs := [[0x3ece00ff824501893501f7b807c462b000072cf002f24a03ff8930c0003825601729501f34c01fdf806ed08024a8603e0bbc000d5ac007d8a5c05ce5407ff907001993200ab1a00fb5fb000335c01ec3003237901539801ffedb1e0001ba3400b4a180c2ec007fd5600cd92005a25c07ff998066e4c02c8a403a],[0x1f236001a23003ec93002a6c4031],[0x7156007cacc00730e0424b0e031],[0x253006a300ffec8b00290c6031],[0x3ffad803927801732401fffccc4e0000e5ce00525d807ff19c01b9c100b4b900faf600ff946801492601f7c3001fd37001cc1380b29900ffee26003ad660006f08a02724a03e1d803e12c00d15e405da5407e1c00cc4c006583000d127f00006ac68030ae603ec73000fb21e000d14dc06559007c9d801feca7202f0ca03a],[0x7b6c01f2e6c001931a80b14a00fc95800ffe4b0e030e4803e536003ed27000c9d1405659006b3803ff57801b11c809b9480f87c3000398f001f456701295301b11800ffe4ca803086403fc8270000fb0c03732801732601f41c01f7e00c686001b9a480a34a80fffe509404d60807daf6001ff04e602af2403a],[0x1ffe41803ece4802f12403ffffcd5d00589d007e8b6001fea6e802ae8603ebc01ffcd1580550c807c0fb0007e030066ca4030c8403ecf00ff93780192360197e00ffd86006d2f00290ec03ff85b003f0ad20264d003fe960180238000d8c94059e4c07eeac007eab006e48c0270e403a],[0xe6b6003fdd09804e11407ffe8aec03092a0303e007ff538701258401d55800f1e1f00007c8300652ae02e46a03eb66003ffcbab00b9c200ffbb800f09801f524801678301faac01f606006ce50026ce403ff94f800cdc9404e14807fffe49a00519d407c3e30007c74c00692500270ec03a],[0x7f5f803eceb202eac403b9c01fdb003f66c00dd4a405a0d407c28c006556003f248e02728c03f7dc00ff237501382501bfc03d0c01ffcdd6006495007cf6019aec0037fac001b24c00b12400fdbc03ffa4b280cb3a00f4f801fffb11a80b2a180fffb0c00d4ca005d4c807c218f00007e12c006a6520290c403a]]) (by decide +kernel)

private def q55 : List Packet := ([0x36541210,0x36002210,0x36102210,0x36202210,0x36502210,0x36012210,0x36112210,0x36212210,0x36512210,0x36022210,0x36122210,0x36222210,0x36522210,0x36042210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v55 : Ready 0 q55 := playPackets_sound (bs := [[0x1ffcd806684a02c8a40326b001f32c01a53003784501648201f24e007d7803ad0f0001c29c80ba2b00fffd1a5c05d254079f00f5898001aaee000fc3b200bc9900f99600ff569401362401e5e00ffc1806652a032e8403e2de3e00003fcd91c04c95807cc7801c2ac003ef26c026f2803f2dc00f8f8e000e19d405610807dc7cc0007d2e01b39a00a94980fffc395c000650ca032b0603c,0x7fff495201645201aec03feb87000690ce024f2803f4b00eb3007070e0003423801684501fb3780079300ceb801b1a280b93200fc4e00ed5d8001f928701938501ffcf601942b80bc1a80fb0cfc0003e178c000e1ca404a0d407e7dc00717e003e68ec030c4a03ff8d801f986501598401ffffeae50028f2a03f6d7000dbb007c92600518c807e9601fe52900324ca03c,0x3ffe251805d49007ffb1807072a0328ca03fffcddc001a9c200aa1900ffeaf18003327501479301c0f003ff7fc0001f7b807cd91c04d65807fffc9e5005e19007dc7f000683803e8cf202a4ec03f026e0003f73803783401492301ffcd658001b91a00c23180ddf007ff274601692401ffecd801d9bc003394601579301a0e00fb8e00d4fc006c7080308a603c],[0x1e47801fdf806a4e60306a4031],[0x3e5e00fff28ac02e6a8031],[0x796b001f6547800068730032a6c031],[0x738600641803e84e602ce8403e3bae0003df9800697c00d18e004d91407c1b801ffcd58805214807dabe001f05c2e000070ac8032ac603f58f8003e93f000dda6006164c07da9d8001fe924a0252a803ffd3b003967801378201f1dc01ffd8a60060c94072ad800331e00658c00d4601939c00ca3100fee9e000fff26f002f0c403a],[0xd0c00340dc001f69fd80006a51202a4c8031],[0x1ffec4f00304e6031],[0x729b460000683803ea4f202690c031],[0x3fea5803297801487301fffc4a380a91a00ff5dc003e5d6c000da12405d8a407ffffb24c00c93c00fffff524601653401f5b807e3d801a3b480c93280fbd2c003fc922404d21c07ffea53002ec4803edf00c31f8001f467501985301f250c001f95c60006cb3002473003a],[0x3feef803eb068030a48031],[0x16300d2c6001fecf060290c4031],[0x16c00f2b5dc00007d7803ea50e028ec6031],[0x7549e0007c3c6001acb200932a00fffff863401945301f6180641803f0e4c02c70a037cc01b1600f858b0003957401547301ffd86019a3480a2c300f918c003fdd9140519c807fffb82c000dce1805a54c06def000ff6195600006f124028b2403fff278301845201ffa1803e6d2e0312a603a],[0x3fbd98007faa3003589601863201fffb9cc00aa4b00fa4cc003206007d51e006259407ffffc3a180a42900ff1b003e51c00d20dc05588c07fff304c028f2403fffee00de5a005209807d95801fec530028eac03eca870000fdff800dc8e005499007c9c6001fed0e802ce4803a]]) (by decide +kernel)

private def q56 : List Packet := ([0x36142210,0x36242210,0x36442210,0x36542210,0x36003210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v56 : Ready 0 q56 := playPackets_sound (bs := [[0x38001c0003fbeb000c996404da1007dee01f6f8068a7002652c0374600690860003e38560003567801645801ffae0072b803d3806853002c50803e18e60003e39803673901437201fbc7b0001fca4b0001ba4180a12980ff6bc01f234801348701f0d63c00018a5800ddadfc00006c4f20252ae03fa700deb0064afb0000e55a006151c066ac00ccf801f04f6e00006508e02e92603a],[0x9f0035d807e8fc00708ae02b12803fff3c03ae6006846a02b26803a3c0190f6000ffef0680308e403e6cdc000f83a9c0003594701287501cd600d8738001f292f300001b2b980b12180d2bc006c8b000fb4530003974801392501fff666001b91c80c2c980e06f0006cd5f0000ff246701679201ffff795801536701ea3003b0f001fea8d202e69003a],[0x7f600deb007e9ec00668e042d2e803fff679401256401fb177600007ff674021759401f199b80007ebe01b14280baa180fd2c03de18007d519c05e51807c65c007e4601c94380cb2b80fff588c000cd4900660c807e8f007fb39c00b24a80ffe20b000ca5200521c807f2601ff2a9002cf0a03a],[0x757130001fe6f2c0246e803fffe72ca0326a803f8fac000ffee72802b12403e033fc0000d7601fb3800e49cc05d48c07c77007e3601a49c00cb1c00f893c0032fc0185f98000c9d2405649c07ffe6c4a02aec403fec601f725801768201fbf6007e8e01a34380b23980ffe54b8003654801823401fa8e007d0ce001b42480bc9200ffe5f80341b800672f00306e803c,0xfd1b801f437801273801f4ff001f512c001ab4b80caa180f923800dee0189cc003584901953801f397e0006cac00cf1dc0006ad2e02f12c03e703000ffece92026ce403fc93000fd15e000dd094065d4807e43ce0001fe6ace02b26403c180636b8003ffb91a80baa180f968f8000fff046c0252e803fff235c0019b2400bc9300ffe16cc600003732501678301f43c019de00fa300647120264f003c,0xfff328501978401fe8b60006c67000ca3801941a80baca00f97bb0003e07c00d1e08051d4807fffd491c04a19407ffe8a4c026e4a03ea300f3e01f825601768201ffeb56001a5d70003435201763201fffb11c809c4a80fd7fc0037b807e9c00cd09404e19007ffe68f00304ec03e0cc00f90ec003497501685301f85a0c0001fdee60006b08e02af2603c],[0x1ff87d8007286a02ec4a031abf0001f46c01f327601643201f2d7001fea6500248ca03e32ec000f9c56e0000cca580660d007d2e01f7f806a4ec0268ea03fad803fdcef0000c8e1805950c07ffffac9300941a80fb7c03fbf00cde4804de0807d13000fffd49a004ca1007e0d801ff0c4e02f30603a]]) (by decide +kernel)

private def q57 : List Packet := ([0x36103210,0x36203210,0x36303210,0x36503210,0x36013210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v57 : Ready 0 q57 := playPackets_sound (bs := [[0x1fb3c03f12ec03064a03cbc0195e00ffef29002e50603ffff0eb2028a6e03ffc396000d0e600614d007eb795c00007deb0070c6e02d30803381800737803fe1d6405925c07ffffba1280c99200f8fdb0003ffa9a300bb2900cbb30006f580371c01d2b800d625806614807ffe728c02b04603a],[0x3d807ec0c007d0c9404959007a83000ffaf806870e02b26e03ec15c000ffdf6000d0ca40495cc076300ecee001f5e00ccd801c23380c92300faf600f887003786401268301903003a9d9b00001ffd651c06259407fbdc03500d8000730e8028ce403eeac00fe3ad700003458701867401f91807f9c1280b91a00dfe01f05e000faec03f092e02e68a03a],[0x3ffdc01b3c03827301574201fe5b380007d59e001a4c100c3b100d2bc006406cc0000fff2a8602cf2403ff99b003295e0006a4ec02e4ac03ff43007e589405d49007f2601f5ce000fc234809bcb00fb0c03e77803284601294501efc03255b0001f2fd8007046e032e6a03fb5bc000fffca5a005ce5807d30b4c00007db58c000708f2028d2a03a],[0x7797001e97003ee490030a4c03f80b6000362c01cea30003745901849201f5642b00001f04e1c0001ca1b80a41300f26018f35e0000cda6001d1e00e58dc052548064b803ffbc00c1b801b44980a29900ffeeebc000e5d90060c9007fc7600fa9cb80c21900f09801b5e00fde3b8000e0e58061d9007d03801b3c03afc01cb9b00b2c980fffd18a40561cc07ffe21af0000c9e58049cd407cee70007d9f0064e6a03286a03c,0x52c03fdd4b0006a6520292c4039a98007ffe864a030f2403e3f560003fd591c06498c07e30c007fbb1a80c29a00fffff248501697301ffaac00e7b0072d0802e6c403f9e7000fe1d800d49d005260c07ffe8ec042e6d003ffcdd98000d9d6404a15c07d778018ce00f9cac00cbc100f801fc0003e5ba70000e165c0490d80637600346f7000181300399600692c602f2a603c,0x3ffdc1b1c00006cb2e02c64e03e1a1f80003fa2c00d52600508d406d7803fe2b8019bb480b9a480fffff764201953201fffc29200aba100fefc03e41e003536401594201ffe8f0061d803397801286401fffb23c00ca9c00fffd9d1404e58807ffffb49280cb2980f9216000ff923801675201f9ec01f77b80072a6c0328c603c],[0x62c01ff3fc00c9960048e5c07ea70c0007ebf0070ad202c49203ff90600d25d405cd4807edf8018b600fa9a4009a4900fffca54c061d0807ffec85002cea803ead360003b78068f6003437801374801f115c001ff064e030ce403858076300f8b8019d36000d9d2405c96007f0601aec03ece6042924603a]]) (by decide +kernel)

private def q58 : List Packet := ([0x36113210,0x36213210,0x36313210,0x36513210,0x36023210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v58 : Ready 0 q58 := playPackets_sound (bs := [[0x3fe65803598301459201f6af001f115c001ca9200cb2100c34c0069166000388e007da0dc0625d007c7ee001e9cc003e6d30026ae403ffa170034385018425019ae00ff7f58006512c02e92603fff853601396401ffe7f7c000686ce0286ec0355c01f00b001f973601659201fffff2d0802526803a],[0xffa1f800c97006ec6402ea6403fffe8f2c02e4860389c01f9db0003ff993400b1ab80fbfc03e01d8003376501964501a0e00fff0c7202468a03f87de00031fe007f23c000d8ca005d0d807d43007ff937801423601f40f30001ff0852028ed003cbc01aae00dc8e001967260000d611c049d1807fff2c90028a7003a],[0xfbf00ff983601876201f41c0192b800f9b9480943280fc2c03fddc00d5d8c84a118068d803fdbc8b000068cb00250c603b9c01f0a700187a18000d219405658c07fff00de0003287901892301fa238006d1e003f06d2024ac803e38060003fca55004d6080693803b4f8007fc49810a4b400feb007fff246c02e86a03a],[0x1cabe001fe8a5002708a03ffff7806c8b002c92a03ffffe552004d9c807d1ce300007d1de60001a9c480b19380fb9f003c6b001f285701867201a0e00ff21f800692ea0328a603f1de003e466c000da4dc06095807ca0f13000007e3870006cb2042a8d203fd57007d21d806495807eaa38001fe780670ec02650a03f3806cf00cd70070be003972501475301ffd3fc0072c06428b2e03c,0x3feb2c00c94e00193a480b1c200fffff789301674301f2b5b0001f926006712a0250a803fffb60b8000690ec02ae4c03f6bb80032a6007cdd9405914807ffe9ee003768501632401ffc8530006506a0330e803ffa5c03358601938401c4e00ff85f001c1ba80c33980ffe4180387e006684c024f0803fff284601468301fff215300006a6ce02728e03c,0xf57d60003ea87f0000d9d50059e0807ced18001833003c4f80070f2c024b280317f001ace00ffe68500330ae03e9218003e98e003836901369801f3d8068c6003e530e030eca03e83d8003fe50d80591c807ffbff00007ca30068d2e030ae603feedc007c830072ae60286a403e51c00ff987401569201f2fc01fe7806692e028a4e03fffe8ed2030c4603e14e003fcaf006850e028f0603c],[0x1ccb30007ccb006f2b0026f2c03ffffdd1a006249007f9ec03e50d202a730039c78007ff468021583201857c003d460075b803fa4600066e8a030e8603f84b80030a7001d246000e1cd80525c807fffd0d5c060e4807fca4c003ec9120286f203bfb001b5d800fadc03685701298301f8ec01f55e006a53002b12e03a]]) (by decide +kernel)

private def q59 : List Packet := ([0x36123210,0x36223210,0x36323210,0x36523210,0x36033210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v59 : Ready 0 q59 := playPackets_sound (bs := [[0x7c77001f87180064f3003064a03fc3b0077700cc914058e4807c41c007fa9b380cb2280c5ec006a5e003eeac00d0a4c05a1c807fffe4dd805d25406ef803a27001f4a6b0001c4a300c12280fc50700038fd8007ce51c05e190075cc00cd3007cfd801c13380a4a900fffe559005d18c07c97007d1c3c0006693002f08403a],[0x3ffdc95806189407ffffc31280bc3100fffff7e00e5520051a0807cfa30007fb9ca80ca9900fffd19d404a10c067b00ffe6490032a8c03fa7f000fc1f1e0000d25600608dc07d7601fe8c70032f0803df807353000e29e001e94f0003723901685301de30034c7001f2b9800664d002e87003a],[0x1cfac007fa44a80a94980fa93800ff879601972501e3b800efb801f11ecc0001b92300b92a00fffcabf60001bac900c4a100ffff992b00c3ca80e276001b7bc003e2e3c000ce15c05619007f0c00d6df0007db258001c19200a1a900fffff973601738201b2430003fff369501792501f46c01fea4c803286403a],[0xd0c018cb800f906c003382501486201ffffe46b2024ac80385807ff392601845201fc3003fec77000670ea02d0a80367c0194070003e7de003968501347501f7ff8007e66180019ac900cba100fffe115c0494d007ea1801af600dbfd8001c3ab009ca900f8f238000f97c7e0000e1ca405225407aac00dfeb0006f3f000fcaa38093a180fffcd5a006165c07fb803151c001fe692a02864a03c,0xf08a30000ff5ee000d64d00588d0067b00ff80c01bcb280cb9180ffe88ff0000d1a1c05159c0665803ffc92b00c4ba80fa9c007ff2098000dd65804e18807f656c0007df3801b4c380c2b980fb33f8000fb3e00c9e1405e10807f79801f99806526e02906403fead801f963801632801f3bdf700001ffd525c050d9407fd78e0001ffe5d6005209407dd601f159800704b202690e03c,0x7b7ef0001d3f800fcb9b00b94a80fe3e00ffeb12e0326e403e75f80038ec01baa9e0000d659c064c980706b000fd1e00caf0072d08032a4603ffcde00cc99004dd4807c9cac00069700e20fc0007128c02926c03e48e003facb30000c91a0065a1c07e700ecd8018e600fcc3b00992300f9ec03f69c00e509404d9d006cf00cb3007ed9801b9a4009b4900fffe0c9405e60c07dc7007f5b006e50c028b0403c],[0x75c58007d570066b28024ea603ffffdce18065d8c07ffeb806e490026f0803a1780066b6003fcc9a4065cd00670c00f19160001893003ad0c00191bc00b3a180ffa7003f087c000d50a005a4c807e90c007edb006b25003290e03ffffe609804d5d007ffffaa3180bca900fca600ffee692028b0603a]]) (by decide +kernel)

private def q60 : List Packet := ([0x36133210,0x36233210,0x36333210,0x36533210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v60 : Ready 0 q60 := playPackets_sound (bs := [[0xfffa3c01b493809b1200fffff327401523401f71270001f2fc01a1ab80ca1300fffe886b00006e8ca02c68403ffb3f003547201645201f18e007fb9ac80a94b00fffc3af8001a4b280abc900f9de00fa5a6000d215c04961807c65c006a5803e4b2c032d0403fffa3800ebcc0068af002c84e03a],[0x75cb580007f9c2300c2ba00ffffac230091c200f0601a7598000fa8600d1cd405208c06e1f000ff3bfc001b19400a43980eb70065ac30000ffe6cf002d06a0349c01b5e00ffe6a4802f3060385807ff326701784601fe59803ee912030b2803fff17b8000e61d8065d1407ff5b80648ea02e8c603a],[0xf8d6003f247d80003249701468701d6600ffeb7001a93c00a43380e8e01ace00ff429501562301fffcbab009b3900cd5801fe12460003395401486301f752b80007ff635801594701ffd67007308e02a7080375807cffe00199600e596005518807ffe21c00e492005d21807ffeb806b04c02f24803a],[0xfffe472c02924a03f0cf000ff637401862401fff67006b06e024b2603e39803f364e00032495015782018ef800fc516000fcab3809b2900f1f007c7f801c1b003437501693201ffe8e7380001a493809c1300ffffdc1e000e552004e51807e35e001ffd4e60050a5407c5b00604c00da14f00007264e02f0c403473001d1c033d807c8e1805a6080641803c43001f7f0a60000648b002f12603c,0x2d803ffa2b400ab4900fffff7801ab3c80b9a100fb8d800ff863021396401f229e96000006c300df358001baa010a9ca00e3601f5b807d8a140625cc076f00ffeeb30032c9003fff342901483201f8f6007b3803ea4ec028d0a03f5b8038c3001f694801254801f817001a2ee000fb29380923a80fa5c03fdda54054c9007e886001f30d80068c52024ac603c,0x3ffa700e61d804994c07ffffcb3c00b29a00fffca60c058d0807fb00ff896c001bc4a00c31a00c8b801c2c039e3001c35e000d18dc05c94c07e84b8001fdc760007128a03048603ffbf007ff495601346201f3d807df99c000670c802cae403fff657901692401fd358007ef1801a1ac00b14380c3b007b9803fd0dd804e11807ea1e001b67003e469202c8ea03c]]) (by decide +kernel)

private def q61 : List Packet := ([0x36043210,0x36143210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v61 : Ready 0 q61 := playPackets_sound (bs := [[0x76e006e2db0000dfce001f536701785201ffff329801326501ffe126001c9a010c1ca80ff5c03fcd19405d8d407ff1939800066c4e02b0c403fff956801672501f7f807ec601c99300c1aa00e54f0007d198003eb37000c922404961c07d8dcc0007fb3a9809b2100fce5800ff98e000e5cd806190c07fffd1ce005cc900630e003ec098003e6eca024d0803c,0x1ece0031c38007bf00fb22c00a44b80ffffb00cca18065d0807ffb7806708c02ad04034eb001ab4b580000e7dc00791d8003982701975301fbc7e0007dfdc00650920312ec03fff892301735201f52c01f0917f00001aa3c80ac1b80fd53c003fd225c05a0d407fd76c0007fcf000f91a300a4ba80feedc003ffd803267801283701b04c003a35800701803e8c4e0252ec03bf3600063fc00fff2c7002ea7003c,0x7ffcba280c12280fc47003fe08e4049e58071ec00de130007f7c30006490c0284a603f55803f23c00e5d20060e500693c00ff5d2c001ba9400934180fd1c03e40c00d91640525cc07ffffa923009c1300fffa3e003983501935401c9d800c02c007ff923801328401fffc93280b39280e03007046003f7fe003425901596701d8c03b8f001ffde00730ce02e72403c],[0xe180cc0000fdb2c003325901943701aa3003514e0007eb7006b30c0306ea03e5c01c0de000dfe01d6e00e58c0865a0c07e12c007f4e01ba2c00b24980ffe03c00ce4a00619d007fffd07006d060430e9203ea53000f94600d4c98055a5007ffbe5380006ca52030eac03ff2f007cdc980659d007efe70007d3570006a8f20284f20346e00625b000fd7e00d6518049e4c07cb3007d18c006acf20246ea03c,0x1cafc007c82c00724a802ca4803ff937e000d5258065d1807ffffc49280b94180f8bb003e8dc00dd8e004d58806147000fff06ae0264ac03ffe2e00fa2bb00ca9b00fa6f800fae5800dd5a00565c807d64b8001f1160072e9003068e0340e007f14c000ff790321584701bdc038d806e7803e4ae802ae4603e573000d00f00065818003274801897401ff4b00fff0eca030b2803c,0xfffe50ec0304ac03eb700ff973801256401fff9abb00bc9b00fad3e000f8d0c003397501397201a4fc003fff682701689301fffba4280b1ca00fdb57c0003f4700e4e18064d1807f7e01f583001c9428092c980ffaee007de25804a15007d49c007e3b006a93002b04603ffc1b003362801268301f09e00735803eb04803308603c]]) (by decide +kernel)

private def q62 : List Packet := ([0x36243210,0x36343210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v62 : Ready 0 q62 := playPackets_sound (bs := [[0x1ff49c01ca9400cb1a00f2cc007ff524801968401fff35f0006a92e02d2ea03fe9601f694301672301fffaa1c00bb4180fe0c0328c0188b8c0003387401529301ffda7801a19400a91b00fa30060160030ec01f458301872301ffc57e001def003765901463201fa3807fa4e00fbcb400cc1900f8a2c003fe1e5805ce0807ff5c03f12c4028ca403c,0x1dbde001fea8ce02870c03f2ed8003f29803428601349501abb00352c0194f800c9d801ba4b00c31200e47801eb1800ff693801453601f0c18007f9c560001c11a80b22900faae00ff837401975201f235b80007e23801a91c00c3a300ee7007fc83003483501364201ffd1b0079b00d8c9c05ce1007e1970007f92cb00c31900f38c00658c00fe0c03694501732401f67807246003df806872e02a8c603c,0xfcb803fd94a0055d8c0789c00caef80019170031c160006486c030cea03fe4c00ff356701387501f221c0018c3800f42d8001bc9c00b12b80f9136000ff536901642501f1dc01feea5002c72403fff743801237501b3300345af0001f25c01a29b80c1ba00fccc03eff00da12406189c07fe4c03e870e026e8c0304c01ff2300d24dc0654d807f2601feb30602b0e603c],[0x1ff72780072c4e02b2c403e4e560003e1dec000d9cd4065d4c07dc730007d391c0006c53002b24603f2afc000ffe8472028f26030ec01f4ede0000cd6b8001e9c03359401547201fc998007c00e001c2938094ba80ffe39803359201973201aaf003fd807d912f000066eb002b2900367e006c73000ff245601748201ffffed0ea026ac403ee4c00c5b0066bb000e249c04dd0807fd80359c01a17003f128402a68403c,0xfffe6a5202eb0803e0e5580003f7dc00d24dc05649807ddfcc0007f943b00b9c900fb3e00e17801f4765013925018bb0030fae0007f9a0c0006e6b002ae6403ffffc91a404d51c065780337fc700001ffe150084e54807ff2a5c001a94b80a13a80fffce19405a1d007feb600fa94380a32b80fffcdfb0000e1914051a0807d8bcc0007f5e7000652d002d0e803c,0x2f600340c01feec4a028d0403e1c6003ecb6003528901237601a27e000dd1801ff26ce0290ca03fff453801254701ffffe4e8c030b2603fc92c007e0a58054dd807d7b007ffdc0070e720248f0035e3001fff932480a4ab80d27007ff968701273601f918062d80359c01bb4900c1a100f989e000ff764301736201ffffe108642a85003c]]) (by decide +kernel)

private def q63 : List Packet := ([0x36443210,0x36543210,0x46000000,0x46500000,0x46040000,0x46440000] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v63 : Ready 0 q63 := playPackets_sound (bs := [[0xffffe125805a4d407ff7801ff9ae0006e65002ca8603fffbbc01b92280ac4900fea718000ff738401783201fe3eec000cc7801c22900b39900fff91b000f93cb00b2c900f91c98000f43007ce61006615007ef9b8001fcde006ce7202c92a03f7700ff738601872401fed5c00f91bb00bc2b00de96001fe7b00dcd1806254c077700ff5b8064eca026ce803c,0xfdc01a39800d9f0066b3e0003289701962301fe34c00fc13b0094c200e1601ff31e003437801593601ffe3601f327501843501f858079b00fcb2c00cab100fa650580000fb2b003368701467501f3d807dbe01ba1a80b29200fe1898000d1b007da5d00549d007e28ae0001f73c019ca280caa100fd77003fc2be0019c2a00a3c980cb3007ff978301758201ff2300f68c00668d0030a6c03c,0x7491c001fe4298003632901597801f95c01fe4f26030a6403fe49801ffd892006119c07fcee00dbe01929c003857901879601ffcc5d380001a1ac00a29300f875f0003fd806709b80003367201386201fffb640180000e495805d58c06c2b000ea830007fc9b3809baa00c55801c45360000ffdb003693701783201ffda7801b92480a1cc00fe3007ff784601258401f6660061fc00d0f007290e02506803c],[0x7456007fc12300b93180d9030007ff17800d18a00660dc07fffdd518051a0807cecc007d06e001a11c00c4ba80fffe49d405490c07a700fbac03b9c01ab4b809b2100ff80b8000eee01ff600e0918050e0807e2b801fb78070f26030ca40331e006021c000fbbe00d50e405159c07ffef62380003345801698201f10e007ff623401762401be5c003fcb30070492030ea603c,0x717003fff643701273501f9fe007e68f0006930402d0a403ee2d800310b8007c90e005d90c07d0fc007c07801c9c28093b200ffffa19400bcab00fa146000ffead2e0292e603e81803fd9ce00614d007ffffab1480c91a80ff618060d3000cd52005659007ceb801fa5806a73002f26c03fb131600003e40570000cd624061cd407ff9fe006d0e4032a8403c,0x7a84f0001ffe11c8064d4807ffeb1f000d4a58065c9007d3b98001cee00fab40109a3a80f8bb003287001f687501394501ffd8b006704c024f2a03f4700f9a4c00395760163420197e00c3c7c0007ff264301692301ffef00fa1cb00c3a100ffffbc00d909405624807ef14c0007c0ac006d12a032a8603fffb86000d0c9404de1007ffea84c02e70803c],[],[0x7fff45f7e00006ed2802af26031],[0x7ac0064099600003fca4c00652ca02ad04031],[0x67807d63cd98000003fdf4c00664c8028526031]]) (by decide +kernel)

private def q64 : List Packet := ([0x46540000,0x46003000,0x46303000,0x46503000,0x46033000,0x46333000,0x46533000,0x46043000,0x46343000,0x46443000] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v64 : Ready 0 q64 := playPackets_sound (bs := [[0x1ffff9bc1009a4100fff1b8007ff857401684301fe2f6003ffac9b80a11b80ffffca600e2500851e5807fd1c03fdd0b0006c65202e50a03456006720e8c00000ead801fad7586000000dd1408518dc07f913de0000fef3003eae700264ca03ef9364fc000000ff43260006d12e03052603e517276000003ffaa3980ac1180ff3f6e0007ae60032b64696000000650d202ceb203fe6601cdac00349c080600000070eca028a4603ff0bc0060ce003fc7b80006e68a02e92603c,0x8e6003d85be700000190f300030e872b6000000664f00328e4031],[0x1fa39800dbe01fec8520248f0031],[0x3d653780000fd7c03e4a7202e4ca031],[0x3fb0b001ff6d803359801987401ffc13c00600166c00000d2258058dd007c0fb00064f120c00000fa9bc00310b8006e0c642f27003fee3007ff857601943601ff2a46700000fb06cf80000e4e180611d407fa88d60000ffe178006c6ea03048a03fee3007faf97e0000d25d4050a0c07fea3003ff9b1400c32a00fb0c03ff92158000e4d50055c9007fffddf00646b002904c03ff887a7000007ff794601928301f3c038ab69c00001bfc038d8066ea0424e9003c,0xfee5ce0001fd7003028a78000064a9202a4ce031],[0x198b0001a4e88f000003fd085c0006a70e032ac8031],[0x393fb4470000003fcaf006f0d20270e4031],[0x73e160007ff31c9e00006e72c026ca403eff00d0270007db320f000000d260806618807ffff929c00ac1180ffff8e9800d590085659c07fffec601c1c900cc1900ffffc1b003574321923601fe8585c00001ff6cc00cc9e004e11406698035d3bc0001f4600ff784901634901cd2b000356d9e00007d3dcc000708ce02eca603fd09801fb5800f4270006871202ce4803fd718180001ff3cc00ce59406189007fa1cd80001e9f00344fcc60000066f00428b0603c,0x7fffe6ec0426ec4031],[0x7e647d8000395c01ffcf70001b4c380929a00ff20f001ffd0ca405d95007f833800cf7300069a29e00003736801965201fff77000ff3dcc001bb4c00ba1400ff8be006f700dcf006e85202d29003e52630000ff306006904e02e64803fd8601cde00ff483901958601fd8dc001ffd08d804995007c70fc0007f88a1f00003627901495701ffffe728c02ca4603fe0f58001fe77803852401837201827800e9c300063b8030b5aa98000006b2500268ca03c,0x7fff99806512e02ca48031],[0xfc64e60001f75807de1240550e007fc3ec003ff9c4a80b9aa00ffa3c01fe7b00e589004d90807ffffca019091cb00f5f6001b2b003fdcf006f06c024e8603f867000fff54a2c0000c94e0065cd007c85d6e70000007d1a77c00007068e02b2e603fff386f61e000000692ca02cb0603fede019a830003c70c001a11b00cb9180ff426007f88f38000d1a1406518c07ffec67ec0000d521c04915c07f38060001f90977180000064a6c030d2603c,0x1cf601ffedc70006709202e52c031],[0x3f230d80007f9400f80000e1894060dd007d77801f99807a6ab3b000000da4e00659cc07fdc3f8000c3f6001b2b003276801493801ff41b8003ffb5c007286a0330e803f3e0064343b00000ff9b5c001a11c80c92a00f91d800fffe0a5c06499c07f8e0e000fa8c03eca804330ce03fd8601ff4b00e09d8049e1407facf800ffea4700308ea03fede018e600cfad6cb8000001acba00c92980ff7ec003e2f8ec0000e099404de4807fff8f803eae92032c6a03c,0x3fbee007c98b00068ac042850a031]]) (by decide +kernel)

private def q65 : List Packet := ([0x46543000,0x46000200,0x46200200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v65 : Ready 0 q65 := playPackets_sound (bs := [[0x7f6318003ffa19300cab180ff07b8006698032f97df000001ca3400ab9900ff46f8007f8ab003268701782301fff8abef7000003693701435601fe327e0003ff76e0019aa480cbb400fffd9f007d24c0855a4c07f5d060001ccc03fcfda580001c9bb00cab980fff3807e8b18001f594601276401ff71803fe366001b298109ab380ff6098007d2ab80019c9380a93180ff64e007fa7f800dda5404d25407fd1e00ff0fd8006a652026eb003c,0x3f91d8000fff9c7380003946801524701fff2e1c0000f8b600fe30066e8c03264a03fd65801f604c001a11a8092ca00ffffdb3003682701382701fda3001f52010b000001943b0093a280ff5daf80007c7e18001f895021852701fffcfb800f91ac80b94180c02c0061bc3e00003ffcaa380b9ab00fffff823501859401fe1e069cc000000fffe08e405ca0c077700c45801fee3ae0003678901758301f54333800007fdc600c6dc00728a042e86a03c,0x1ffea1803e692e024f2603fc38ec0007fa7ff0003678401783201f8ae007ff1bb00191c380a1bb00f93118000ff9600ff869501983401fde6007ff4473fbc000001a92300a31900fa13a2e00000f8b48180000ce560059d5007ffe40b70000c98e404a15807fffcfc00fb1a40092cb00fffff643501587301fe27e003eef803f12a043306a03fa700c845c0007fab1eb00003768901329601a3d800e7c4c000686ac000d711c0006685002ec6a03c,0x3f4be007f812c00368390192450188530003fff928601347201ffdc01ffd27006b12c0306ea03fe7d063000007d7d1c0007cc96405209c07e49801fffbcb400c1a900fffff678501936201ff50c00f8beedbc000003289401627401f4b8067b00de56d600001b3c480c49a00ff5b807ff349501834501fe5356c0000fc6c03a380670e0424d1203ea1803fff795601593401ff47803e73580033078006a5300306ea03c,0xd16000eb260019ec0317bc0019a4b80942b00ffe5ce0007ee7007d5e18059e4807ffff9a4b80ac3900fffff893601485301ff29c00fd8c03f052802a4e803ee2d380003ffa49180a34900ff293001fd9ce97000001a3c810a94180fffc5089e00001b9ac80b22c00ff9541c0001ffac060003539021247801ff6f00ff73e006492a032e8403fffead93700000de0c08624dc07f9a600ff5e27e00006f2a642ace603c,0xfe04e001fe70f000d9260065c8c06727000e9fc00774f000fa1c006e8d2032b0603fff88b4e000070a80426ce803ffb00ffe5ec00d0a1805618c07ffff45801c1a010ca9a00ff4c006bfe65800003e0329758000003856321374021f91e007fff9180064a9002e70c03ffff4700cde24048dd407fd51ff70000007f99600c11cc84d0a407fdf3800ff02bf0001944b00cc1b00ff0398007ff77003528401936401ff137000ffeb280428cf003c,0x1f9ec03ffc9bc00ac1200fbe600fffcf00de54c06558807fb0c03ff1f00670ea02cae403fff71d4b0e000000652ca028ec6034],[0x1fae5800ffe4d12030d28031],[0x1fd7e00fff2cb002eca6031]]) (by decide +kernel)

private def q66 : List Packet := ([0x46500200,0x46020200,0x46220200,0x46520200,0x46040200,0x46240200,0x46440200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v66 : Ready 0 q66 := playPackets_sound (bs := [[0x5f070003e391b00001d7e00fa39300b21180fffe55cd670000006712a026c4a03fdbb007f9ace000dcd50065d4807cecf780001ffdd0a005915c07fbf7fc0003fe1e2f80001a41b809a4900ff6f91f00001fe04be0003658901395601ff557000d15801feceb2024a7003ff753a9800001f028f800073300d8d480610c807ff07f60000ffd4b7180000686b002af0803fd50b300007ff752901462301fdbdc001f2e00e4b09c00006b060432e8403fd3ba300007ca02dc00006f28a032ae403c,0x7eaff000ff126006a70c0326e8031],[0x1fffec0b000708ce0270c4031],[0x3f031c001c24c0034567e60000070c864308c4031],[0x7f2e47f00000ff166fc0001a41180a1c900ffffd26c003429701984701960c00348f5b00001b0c03e5c01bacb00cb2a00ca4c00607e0e98000003febe01929c00c33980ffd9c01ffc978003743901342701ffffe47120292c603fffefd0c000de150065a0c07d5c0e0001f593c001a30190b39810fff8b803e5042e000006b0ce0312a803fcc36001ff9560007d14e4061d5807fa7506e000001fe39803765901926301fe303000ffa86006f12a028b2403c,0x3fe098035538cce000000724ce03124e031],[0x3ffe2b801f345801835701f3568700001ffd700d14e0058dc807c865793000000663e003451b80006652a0304e6033fe007fb803fdfe01c1a01091ab80fbad519b0000003e890ec0000ca59005208c07ffe278e600003647301439201fffd80359c018fce000d1ca0065e0807fa669780000ff085fe00006ae4c030c8403ffffcd09805cd4807fe3fe7c0000324e007f9bc300ac1900f82e00f93ec003765901594801ffff21eb80006c8a04246c803c,0x1fece00ffcb58006ce92030c72031],[0x7e7ec00ff9a3f8000712ae028f2603fc8cd8001fee7803948301657301f06fe0007d6634600001bb2c009a9400fff2b001f33e00615f000d9e4c055e4807ffd3e0060c38003564801692501ffffcd80708f2024a8603f6378003ffaddc003587601987201f2c600742c00f83d78000e4d90065e0807fa85c003fc02c580001b2a010ac1200ff787001a9600ff634021578901ffd4601ea5ed3000003372501976301fe22c00ff4458006c52a02730403c,0x7e6ba980003e398038da580006caf202e84a031],[0x7ea1ac000ff03e006b286032a6403fd5d801ffc9e4c065c8c07fd87800ffe70520326a803fc5ec0071d58003d1340e00000728ca024b060345980064ac980003e49c00fa9b010b3a400ff8bfe0007f9376000e5d9406508c07ff62fc0003b03001a0018000e4c9804dd8807f82600ff20d780006ce4802ad2603fd8601fffd7000c9d140624d007ffff9cc200cb2a00ffffcd600de54085a24c07ffffe77000664a8026c4803c,0xed9c00ff4321d78000006ace6026924031]]) (by decide +kernel)

private def q67 : List Packet := ([0x46540200,0x46002200,0x46202200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v67 : Ready 0 q67 := playPackets_sound (bs := [[0x23600c7ad2c000077700f870b00006a69202d2a603e24f3b800003ff6ac006b06802f06403f08d5e00003fc07c007d611805099407f87600f812c003682701378501ea600fb34060000182e00ff285601396401fea738003ff73006ce5202649003bc6006d318de000003ffabc180cb2180ff5b807f81d4e0000d4ca0049658060b803acc01fb011e0000724e6032684035b807a6c6e00003ffa41810bb2280ffe4f8007fd6bc003397601765301fe1dd8003fc92c0068c7202ac6403c,0xee88070c000000ffe8ec402ac6403fe49c3c00000f9d83d80000d0e5c05659007dd7fc7800001f3eef12c000001923480c39480ff3bdb0001ffd89e004e09807fffdf001fe50b203268e039180777c8e00003fc745380001949b00c29300f85c006ff00e3601dba32b000003549601459301ffe08c006b6ac000d09e404d90807fa8c03fce1801ca1380c9b200f998afcc0000036560061750c0000e491c065d8c07fff01f60003ead2e028eca0328c0193d3980000ff1a6006e4920304ea03c,0x303003809e35e0000007ff764901935401f80f001ffcb1801a2b980bc3100ffef6f80036bf64de000000704ce0292c403fdd8e001fff23000e4dc0850a5407f9a600ff32c01c11a80ac9a00fc72c2e00000ff733001cb9400bca180ff3b003ffeb36000cca1404914c07fb2818000f8b801fe6e50024e8a03f826003fff564321745301ffffe70d202e6d003096007ffeeacb600003893021289701fffff26a043270803c,0x1fceb800ffea6d202b28603ff973e000c00ad2f8000001993400993200f92372c00003ffb9b480a3c980ff5116c0001fe59803735901693701829800fbf007d11e11c000006c6f0024b2e037f807ff6edb0001a48190c39180ffa67f600007faec03963021984301fe29b0c0000ff761c001a2bb00c29180fffff598601329401ffc5b007f9b9280a92180fd45e000ffee00e10c086109407e94a580001f2b58006ca9002d26403c,0x7e2ac00ff5e3001aa1c00b39280fffcd580007ff65c003692801429601ff78c00fff12e602d2a403a0300195cb28e000000f9786000ce1a4061a4807fbc3800ff6af00191ba00cac100ffafbb600007fcf3003923701439601fec9ee0003fe652e0001ca1a80c13980fffc4b4cc00006a4f2026d2a03fe276001ff37a980003569701967201c930036e18007e9eb38c000006cb280290a403ffa86001ffce1d805961007c13007ffee712024aec03c,0x3fc4f001fffa7000d5a1c0611d407e8ce4e00001f4eb001c2a19092bc80ff3fe007fb8e00cda6004d58807eb3006084c000f4e019ad7c0003693701932601feda7000f80fc003754801543201f20c01fe727000d4d18061a4807fa3c78000ff2e85600006526c03286c0362c018831af00000316f80060f16300000c961805491807e06b8001964e000d6ae79c000006b12042c90e03a2c60007ca6003ef3c00fa92480a39480f81f18de000000f96d5f00003536901273801ffff79cd58000066ac043048e03c,0x3fb7807fab5c003832901459201f11e85060000007ff845321584201ffca3007ab94b00000d255c05d25807f8d10f80000ffa70031a360006f2c642f0d2034],[0x1fe1ec003fe3b006eb3002684e031],[0x7f2300ffe8ca602ae84031]]) (by decide +kernel)

private def q68 : List Packet := ([0x46502200,0x46022200,0x46222200,0x46522200,0x46042200,0x46242200,0x46442200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v68 : Ready 0 q68 := playPackets_sound (bs := [[0x3fa2c60007ff326401852401ffffe73004270ca03eb7f2578000003fcf56001b2a400a41900ff52c01febb6003923501672501fe8f2fb800003ffbc49809b2900ffad58007fc1498000dc8e40654d807fff7700facba00941a00fffff452801568401fe6ede0003fc02b80019b4010c11c80ffb4111800007f8c0c003358601932601f688fc0001ffa757e00003472601672401ffa58c000fb0c03eb8070c8a02cf2603c,0x1ffff1f0068d060270e4031],[0x7e3838003feffc006c84e028724031],[0xec64978c000000ff56580066af002d308031],[0xfffe7af8003623801357601ffff347c001c13a00cab900c7cc0071b3000ffaccc00182a190cb2400ff6ec01ffcde408654d8062d803eddc001ffd51a4050de007fb5ac003db38007aaf380003238901586901f61807ffeeac802f2a403fe1601ffe58c08590dc07ff5c03ff5b0070f2602ea8603e77d1f6000003fc7cc00706ce02c6ea03fcd6b8001fe7ef8003649701746501f75807ff69e0072e86430ec603c,0x1fffc11c006ca804248ce031],[0x30dc00383f26c00001ff7e5c000e54a0060d9c07f542c0007ff23b5c00003257901825601fe49230000feaf003f04ac032a6c03ff8397000314c1afc0000019a3480ba9200ff44fc001ffe08dc04d89007fffcab6f00000d1da00608dc07fff9300fa19300c2b200eee01fffb9f003472901695801a4f003fff32c01ab1380bc9180ffb3800ff35c01f983401593201fe4be003fe0d9b00006c87202e8c403ebd8036f806edc00d5ae7dc0000072cb0024d2603c,0x1f84d4f00003e3b803f30ae0308e4031],[0x1c13b380001f0ef0180000724ca03264803fde96001ffe338003598701953701ae5800e7378001db600ef0d8001b3cc00c49b80ffbb807c7c70007d16408565a007f8189e0000c13007fc9a810bcb280ff1e780070298003745801842301d2c03692971e0000007c2bcf800019c3a00cbb100ff9c0e0007fd2c03429501497301d2c03fce46001aad7dc00003536901459301ffd700ffea64802af0403ff94bb0003a40593000001bc1300b1c200cbf007ffe4e8a02cb2403c,0x5b8075b10f00000fff0ec802d304031],[0x1e6a6001e796000ffe29d1e000006a4720324ce03fc1ecd80001fee5c00cc9a0064950071d7000c53a5600001ddc03b86e600006912042ea9003ff8d38001f87dc001f635801725301fe0980344580068845ae000003735021863501fb6c01fff0a70006ca8e0330a803fe55801ffef00ca518051e0c07ee78003426b50e0000007feb9800da60c0595cc06da7000d340f00007ff968401824301ff54de0003fd2f6001994a00c23980ffdb7001ffc6c00d4d1806618c07fc12be0000ffe68ca0284ca03c,0x1d5f2f3000007f9791c00006b26802d084031]]) (by decide +kernel)

private def q69 : List Packet := ([0x46542200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v69 : Ready 0 q69 := playPackets_sound (bs := [[0xff8b801ffc94e4061c9407fffcaf00646ea0250c803ffffc921804a50c07fb8198000ff540980006c528032ae403fc6dc007e77007de56004e58807ff9f003fc6c70006ac7202728a03fd38b60001f27f9a6c000001923c00a9bc00f9ce76600000ffe6b1202f2ac0393b001bd38380000fff26ea0272c803fd9f007cb1f8001f362901826501ff3db000ff671c001b3ac00b41180c02c006b03ec0000ff2cf2b80000728f00308a403c,0x396600fd9c007fdf5f0003348501859401fdd12c0001efcc0031be60006470e02c64803fffe93c00de0d0061d0c07fbe600ffe9f001923a8094b980c7ac006382180003ffa1b400ba2980ff40e007f90e6300003325801857601f75806c0c00ff0e69c00019c2b009c3900ffffe8600d0de404e56006bce003f094c0001fe5a6c6c000001a4b810921c80ff930980007ff7006ab803238701687201af6b0003655b600007b8180035fd688e00000066c4e030b2403f373b0000ffea6f002ac7003c,0x7efb34e00003f3580326b001ab1200bc1900ff64e007fbf46000dd6240565d007fa38460000f87eb13800000d49e004a59407e269700006eb00e9a6001c49280cc2100ff9fe007fcb3800e24d405cd4807c335c36000001c95800c5a3f8d8000001994c00b4ba80fe3007e6601fefc2e0003235701756301a3600e0b4780001fe2038003946321567301ffff0530019ca010923180ff4bd8007ff835901653801f582c1800007fa39f8000da254065a0807f9139e0000ff88e007052802ae4603c,0x7e63c00ff576006c64e0246ac03cd8065faa300000ff43570001ab9b00931a00ff69ef0001ff5f00d5e24058e1c07dd601bbe00ff52b80070f2802a90403fb3803e1c3f0000d9cc08659cc07fbe07e0000cbb300067faedd8000003679021827901fe09ac000ffeb28c02af2403fdbe01fe3bc8c0000e551c05a0dc0677803fffc92c001c3138094a280fcbb800ff4600daf006e50a03290603e5c01bb700336ce00077393600003385701437601febbc00ffe6ec042c6ae03c,0x767807ff0b9c001c23380cc3a00ffb62f0001ff97370000d218c858d50068d7000cd713b6000001d6e00c13e6e30000006d2b002492c03fc3f801fef5803436201743201ff6300ca30066e775c00000cd19c0650d407ffe6ed72c00000e515806194807ff2bc01848af3000003589701853401f09e007ffe6b2e0326ea03b4e0062d2fd8000039ef001912aec00003647801493801fe16c00f9f8e000fc13c80a39c00ff7278007fbdc03354801872601ffffece52032ad003c,0x1fc2d8e0000ff3b003ea87203284603ffaec0338a5ecc000001bb2980b2a100ff90ac001fec03cb10e000065270032e4c036ce0064bccc0000ffeca4e026c4803ff50f0007ff524701395201fee83000fea3003ea47202c72e03ffffd50a4055e4c07ff3f6300003ffb1c480a9a480fffff643801623801f1cc01ffff601bb4480993a80fa36c31c000003fe07801c1ba80ab3900fe387300003fcc4c00668f202f26c03c,0x7fff4db8000de4e005ce4807fb2dac0003a3807477b5800003975801764201fee5fc000fbb75bc00003468701639401f16c01fffecb0006f048032c48034]]) (by decide +kernel)

private def q70 : List Packet := ([0x46003200,0x46203200,0x46303200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v70 : Ready 0 q70 := playPackets_sound (bs := [[0xfc2898001f54f60006e8b2026d0803fd1ec007ffbc03285901247801fe7807ff879401576201fa16007ff523901423501fe87803fe6095800019ba480c29180ffb8c01ffd215c060dd807ffc4f00184b7b80000d612405cda007fd26c003ff9c3b00abca00fffffbc03249701358201fe9359bf000000ff1f338000668d202d28603e94c00fe453496000000d4d1c048dd007fd4058000ff5c03a3806930042a65203c,0x7fffe730042e4b0031],[0x49c01f0e41b000003ffae01abcc00ab4b80c17006d1ad00c000000ffe4ed0024f2a03fe839e0001ff80160003362901685201f98dca58000007a5c00e2181658000001b2a380b9ca80ff7a6a66000007fee96000e49d805c98c07fab2c003fd86b300006ea4602e6a403fd79b0007fe24560000d224085ca5407e79801b5e00cd7c73700000068a5002870c03f35803f106003fe6094059e1007feda9ac00003facd8003f30c602d24603fd0f007ff594601692301b3e00e5e70006ccc00f06743000006527002a84c03c,0x3fe32e003723d80006ce500330a4031],[0x3fffd47003694301972301fe31c00fc3437c00003870321327901a9f800ce54180001f91807e1da405a54c07ff9c03fd207c0006491202ce5003fdd0b0007fbffc003547601689401f4abab00001f25c01f846901247801a8c035d807ff754321463801ffff9d2060000712ae02c48a03f9818b3800000319b800615dfc3c000000dce600551880659803fffe8d0a02cf2603fffed68e0003478901457301ffffe86ea0330c803c,0x143007c5c00ffbc600668f0028eb0031]]) (by decide +kernel)

private def q71 : List Packet := ([0x46503200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v71 : Ready 0 q71 := playPackets_sound (bs := [[0xfd1ef0007fb9e00d491c04915807e3d801ffdd140858e1407f91bc0036f80773ad17000000d8e2406521407fb71d8000ff4bbf0001ba1a80a2c100fffff950321529601f8d78007ffec90a030a6403e6d7de7000000ff026006b2480292a603ffa47180001feb3803398601953401f5d44600007ff645801349201ff6601e00003ff9366000193c480a34900fcf600ffb57001bc31809cc100fefc03ffcb006ac9202850c03c,0x1f86e44c00003feb8e001b3a810a1bc80fb723ebc000003ffb4c100bc1900ffcdc1600007f9baf0003635701532401b7c03fff427001cb12009a3900ff846007f0601f398701568201fe453000ffe6aec032468037e1800722060003f1f59c0000dd65805d60807face00ffe84f202692403fffbfd33e0000072b0c026a4c03fcfec007ff948601685201ffe07801bd770003483701329601f68cbc0001b05e000d14dc00068ad002c6ea03c,0x7c1807ff2af8006e4d2032ea603f5ce7700000d96c007284dc0000d64d80660c807f99600ffe4ed2028c5003fc9cd1600001ffed5fc0000e2514048d5007fb65800ff6cf60007250e02af0803fff140c5f8000006a4f003304803ff4e01ffdd8e0051a5c07ffff55801b22c80b41c80ff3b1f80007ff4600e61900549cc07f9c3003e307cc0000cde5804915807fc3bc003ffc9b900bab100ffe0fe0037dee0007086043268c03c,0x3f99807f8e600dcd640560c807c1aaae000019f5c0034e95a98000006472a02c84603fdc1cb80001ff4378003726501678401fff0af0006f837c0000e55c086561007fc1600d8601970b95c000003498301945201fe77803ffa11b00b12280ffcbb001fe69803853021834201ace00d99801ffc9d2006521407fa5f003f71e003ec512032a4c03fff34c01f572901392401fbb807ff1e970001ab94009b9300f97b003ff41f1b00000648f002850603c,0xfd3a2a3000006a5803336961e0000006d26043304803fc2b6700007c974170000064c9202b25003fffef700c98e004dd1407e53006ff00ffe067ea6000003528601743601ff8fc00fb924c0003539601465201fd7003c94c001ffd09a404e5c8067b00ffe81803f128e02f06a03fe20c007ff546300003534021845301f6753378000007ff672301436201ff0e3000f060194600d5ce0061cd407d82d23f0000007ff25f8000e5214055a0807fc37af80000f982e000f1700712a0430eac03c,0x1fffdfb700064ad0026a4803e11de000311be00066699e78000003239801692501ff2c01fe016003e72d00286c403fff63e007cc9900495cc07f9d370003ff2bc006cb2802912403ff50cc00062a9c000f63a380001cc0210b82190fa002780000fbb7800f994a00ab3980f9478380000ff2fd8006ecb0026f2403f713980003977001838d300003670321374601ffffef24a02ed0803fffa077e000072a90028e6403a3807b5284c00000fff0b2042d24a03c,0x3fffa5c03649701783401c4e00fff726003567901742901e27c0039f53d8000061d8035658006ae920312ac03fffa178007046a032864034]]) (by decide +kernel)

private def q72 : List Packet := ([0x46023200,0x46223200,0x46323200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v72 : Ready 0 q72 := playPackets_sound (bs := [[0x7456007ff28f80072c804252b003fd13ec0007fb0def00003369701598201ddc034cde4760000007ff582701496301fd3c3300001f80c003f78068e4c0252c603ffff96f000da124048de007fffa5c00eab00690a602b28403eb96003ff9216c0003952601964301f4193f00001f4c7001b92a009ac900ff463001fe029800372950185720182e00e0e11d70000006ff98003efba898000006e6ac0286ea03ffffd4d9c06549007fffcb30068eb002b0ce03c,0x7fff73b60006649002f2a6031],[0x3f32c01fe6838003639801467201ffff2087000191cc00b2c180ff4ff001fe41803346501675401f91807fa3600fc3b200ab9a00fa63800ffe81bb0000dd164051d4806526003184f9800007ff728601248501fffa5600fb9ca80c21900c45700070148e00003ef7460003389601396201feff00ff47d60006e71202b2840325c01cee847800000ff5830019cc100a9b900fff8c01fee2a70000d92240611d407f8ee00ff73e0072b0e02a70803c,0x7fcec00ff6315800072ace03126a031],[0x7fffe470c02b0e603fd62a700007fd0f800ca0e405619c07f9e56000ff23930001a9a010b3ac00ffffb3f800e61d806109407d237c3000007a7f000c106f80001c4a990cb2180ff386007c02c007ce61005d64807fb0c03e8dc00fa13c8094c380ffc4f001ffbb98003752601786501fe40360003fea5b980001aa3810b94980fcef0007b81e600003ffb9430094a280f88dd8e00000f3e01fbf9300003374021375901fe2c7000ffe4c8602c6e403c,0xd31c001c2cdd80000ff0f55e00007084e02508a031]]) (by decide +kernel)

private def q73 : List Packet := ([0x46523200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v73 : Ready 0 q73 := playPackets_sound (bs := [[0xef9803fff342901469301fbc6007ff606006a84602e8c403ffffda09c04d91407d37bc0007fbd600d162405609007fe3f003ff942b00c9aa00ffd4c01f8b7001c24b00994280ceee001b74049c000003ffbb1c00ca2900ff8ec01fec6e003892301647201ffffeb2f0028ace03fe9d801ffcd5e005499c07ffe78062ec00dcd4084995007fe8b003fc07c006ecb2028c5003c,0x1cc01bec5580000da958001c8a99600000c90d8051d4807fffc67006b24802cf060320c01de982e00000fb27ee0000d0e1404d5d007c426180001fdcc01f326401478301fc600c426df000007ff549701289601ff4b8300001ff5f803629701852401ca7003fff61ce00064cf002a52603fffe66d6600003342601426501ff238c700000f82e00d86b0007126042729003606006658fefc000000face00d9f0068d064270d20364e006f838003fd2f1c000692ea024c6a03fdd198001a2438000f7a33bc00000728a042e52a03c,0x1fffda7801c1ac80cb9a00c47006b8fc000ff9798006af2c02692c03ff2bc007d4601f297501942501ffec77000662cc53000000e4dc086194807fb58bfe00000d29801ea3003348901427501ffffda58006eb2042b0f203fe8698001ffb6c00d5a5c065c9407fa9c960000ffec4b20270ca03ffd77003fc8d600590e007f0601fffeb8019cb380cc3a00fb5e00ffb1807dc8e0064d1407f955800ffe1380072c8a02e84603c,0x7eb998003fc2fc006492c03052603ffffdd14084d65807f9e82c0003fea61380001bb4280a11a80fffd6e01f549021348601f8527c0001ff29c00c94dc0549cc0705803fff918070cae028c4a03e17545f000000ff64e0066c8e02650803ffffe596006619407f1f007f97498000da0d405649007feb5b8000ff8c78006d12802f2a603fd6e003c7e007fe18f0003785401759201cd600fff6538003e530a02eca603c,0x381667600000fc187b00003546701589601ffffec6b202506e03ffde01ff6300e550086098c07cf00e1e2cc00007fa8c060000e1a50049a100683803fff91806ac52032c8a03fffe57e60003295801758401ace00ece695800001feb4af0000d61a40654e007fb2b003ff92cb80c39300fbb7003ffd6600dd50c84e10087fc7b003ffcc3380cb1200ffffa5600dd5240560c807ff05e000fff072e0270c403c,0x3f8e55600007ff4600d09a405966007f919e000ff22fc0019aa300944a80ff1dc01fe416003263501496201aa9800e9d660001fe07d8003462501894301fbb807fed92a600000ce5d804c95807f13801fe166003986501946501fff87600dca600590a007d42c007ff45ec001c4b010a99380ff6e4e600007fd686000c9e58050e4807ff4b807fb23a80921a80ffb7807fa4fc003657021587601feaeba300000d15801fe90c042ec4603c,0x1d0f00663c00ffee00fcba190cc1900faf600ff8ec01d7c03672901987401f21f8007f9bdb9fc000003274501539201fffbc00ffe8e70026a8c034]]) (by decide +kernel)

private def q74 : List Packet := ([0x46033200,0x46233200,0x46333200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v74 : Ready 0 q74 := playPackets_sound (bs := [[0x7159283e0000006086003f770dac000001c92380b21b80ffefc01fa8edb00001c2b010b19280ffe63001ff77ee0003524301834201ffb13000ff3a3cc00019ab810c21b80ff35c01ffe5803869301964301f2c9c001f293001cae94de000000d61008649d807f91ef0003f1b00fba0290982a10ff81dc0018d4e000d356c2b0000006f24a02d08403fd8601fe296003425901326701ffee3007fcab400b92280e3601e32ab3800000ffeb0ec03126a03fd807ffd57e0006c926032ea403c,0x3ffdd63000726b003304e031],[0x75807c97f6e000003efa9c838000003348021634801ffffd7d8006f2c042c8f203fe6601ffdcda4048d1807fa61800ff1dc0191c300a43900fdb46000ffc18068eca025068032cd800610355e0000034b80602c180003235801943801bac03fff1a1b6000068f1202cea803ea300ff24e0064a9002e4ca03fccf801f0b6bfe000007087202aec60365b001adc03fcd6c006d06e024b2803ffccb0007f8f5800e0d9c05149c07f8d5c003fd3dc006ac6042a46e03c,0x7ec6e003ffeb006b24c031246031],[0xff8f0f0003d54e600007248c0312a603eb700cb7b0007f91e5580000e60dc05da5407ffffc11a80a42900f85b003fff745021493501fea17000ffe70e042b28603e382389c000000ffe685203124c03e337000ffe08e003429701783501ff6daddb000000f8a5800cf6019ba280acc180ffffadcb8000d4e58064d1407c5344e98000001ffdc96004e61c07d4e00321d356000007c90e94e000001ac1b00b2ba00ffe1660007ca6cf00006ea804248ae03c,0x1def2c58000019ec03357c260000068e60428d30031]]) (by decide +kernel)

private def q75 : List Packet := ([0x46533200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v75 : Ready 0 q75 := playPackets_sound (bs := [[0xeff00fffdcd0085d4c807ffffcbb400ab4900fffff324901659801c4e00ffff1803ea52c02690a03fe700ffeb6d8003906321879401fe51c00ffe8cb00250ae03e84e003ffa1cb00aa3180d43007030081c000000cd4c006ff3dc0000e55a0055c8c07f8ad78000ffb15598000066f0802eca803f4b00fff0b00d4e50051e0807fd666000fba4847000003298701974301fec3dc000fff4ed80006a4d0030ca603c,0x1fce6001fd0f30001922c00a94b00ff6ec01f7326e0000690ec0252e803ecf00ff6f807cd58084a5d007c69f2fc000007cf601c1cb00cba100fffe4cc5c00006f12a02eb2403fce46001fcb3001f596021654801d21800eb0ac600001ffef00dd0d805624c07ffffc9b380b14a00fff7b8007ff723401947301ff26007ff1698007128c030e8a03e6a8580003e1a7980003936701285701ff59f000ff12ae0006a4d203284c03c,0x212c006289437c000000fd6e00fba2810c9a280fc586000ffe6e9002f06403ffffc8e540559d007ffff6dc006c730032f0a03fe50b8001ffe60d805cd5007e0ff05c000007ff958201936201ff32c00eb70068a1927000000d15a004dd6007d60c007c49801fe92c40290c403fedec007ff234801674301ffeef6db0000066cf003306e03fd1cc007f878f0003487901295701ffff6ce0070872028af003c,0xfe6f00673f000f29db300000684ac02f0ca03fcfac007fd10c003839501285301c8d6000cc6aeb000007ff953801854601f4045796000000683803d3430001922b80b2c900ff1b25700001f6138007e54c085e15007ffe5f803ec8f002650803ffd15e000c26fb0000727080246e803ffffcdc9806619007ee9c007fbff70003f0ed20264ce03fd8b0060dc00d681f7000006b250032b0403e00c6f00000ffee528028ce6036b8c001f12c003fde6ac0006486c0328ea03c,0x750e7b00001ffd8920061cd807fe9f003fff860019b481091c380fffeb7006b700d65d8055cd007fffc5b00648ac030f2803ffffe55a005189407fd930007d1ab00076b260003536021786401fe888c000ffe4b2802ae8603e940aa3c000000ff7f80726e802f06803fe3b007e83de7c000006a4d20270c403ff90b0007ff249601395601fb306b00001ff7807d20c086251807f9845886000000f971800d8b006d30e02690e03c,0x3f61807ff834501739401ff5e070000ffad78006b2d002e4ac03fa9d3c0000ff61806b26802ea4603518070f1adf000000ffe0a8643092043fff5cb001b2a010941c80d78c007fecd87000000ffe90b202b2e403fd27007fc5b800e60c084e5e007ff5c03ff9ac38094c280fffff63c003759601934201ffaace0003fc5470006a80642912e03fff71542d60000006e65202c93003fff8e655960000006aed2024ed003c,0x3e1b58000fbd718000d5e6004e118067be003507228e0000007ff947601645301f54614c00001f00f0003036e0006ed064246ce0317f001cfcd5bc000003fc83300066e5202e6b0034]]) (by decide +kernel)

private def q76 : List Packet := ([0x46043200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v76 : Ready 0 q76 := playPackets_sound (bs := [[0xfc13007fc9af8000ca25c04919407e03007ff07e8600006e712030e8603ecf00ffedd803862301347201ffff825901243601fffd77003ec90a02e4a803fd27007f91d800dcc9804d9d007fbd9c003fe6601a4ac00932b80ffffedb003825701452601ff1b6003fcf601994c00b12280ffff971800dd0a005ca5007f85b00362c01b665d80000d22540559c807f9ca70003ffe3007072042ca8403c,0x1ffffb14380943980d94b8001fffa31480bcb180f9eae5600000ff5f5c001a3cc00a14c00fdb8f23800000d349c00075c56de000003527901923501ffbfacc0000ffe8b0c024b0603cd807dd601c38c003867e6160000006c6e80286c403f921c000fc487780000d24a00558d007fc2058000ffc3b001931c00b4a100ffb93001c3f0039daf6c00001a4ab80bab180f9ec03fc97006a86042d28403ffdbd8001fe16b6c0000ce12404c95c07f9e01fe9be003eaed202870a03c,0x3f64c70001fe36e003632901452301ffff77786000066eca0330c403ffffe58dc0615c80713803c3fe0007b9803906006b0c042f2a803fff0a6eae000007308643086403ef8823800003ffab2380ca4100fffe8330007cd51806189007f84b003ff4249c0000730ec032a8603fffb007fb07c003473801329401fe42160003f5ef8003f072e0270c803ff3938001feddf8003427601497201fedaa70000ff5b8072eb0026d0e03c,0xd9c01ba0b0003feeea980001ba2b00b44980fffff482901836201f703c001f11c01a13003635021954801ff23c00ffe48ec032c8603fd54c007ebee001f283401267301ff62e003fef89c0006c6f20272b003fe59f0007fae36000e14dc05524807fb270032b580074b59dc00000d5a4c84c91807f845f300003e086003e92d002492603ffa17003a2d26e0000072f08030c4603347001b3c6b80000cd5801808ae370000003623901793201ffff88860006f05202d12803c,0x1fcfe0ac00003fd2cbdb000006e4ac030a4c03fff0b67fe000006f30602f08603fffe4692024ca803ffffd5c98055c8c07fffceff00068b0c0324a803e8883c0000ff0afac0001b82190cc1b80ffc458007f8ec78000e5d6005d19407f17007f8b4c003279801295601ffff8d8066e52028c6a03febe01ffd09a00565cc07fd07003f4dcd600003394501796301ff4bf20c00000fd601300003ef0c8428cb003c,0x1c98160001ffaa7000dd8a0064d5807c14c007ffe851202a48603ff2bc007ff849201543201f5460077ef000ffc4e007284a03284603f2b8039ec01ffca15c05a48c07fee600fff26ac02b304039db8006b5c6ec00000c83c007e6c6c0000d166005188c07ff89c01d07291800000d509c060e5807fac7c380000e90d8001e3fef80000e4da005619007fffc5b00672a8028b2403ffc53c003bed01d80000070c6e02492603f11c00fb42700039833600006c6e802e90403c,0xfd9d8003637001e6c03254701678201ae5800f550f9c0000075b803242b0001a44b80cc1300ffc380019a2460000f8d68700003632701253401f03e006d46003ff67ac0007248c028f26034]]) (by decide +kernel)

private def q77 : List Packet := ([0x46243200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v77 : Ready 0 q77 := playPackets_sound (bs := [[0x1f9cfc003fdcf0070ea8032c8403e1b60d58000003f2695ce000003542601792401fe163000ffc180708ac0290e403fff9ac01813003654301584201ff7cde0003fdc35700006cb2602f2c403fdeb760001ffe6140855098079300feef800ff5df767000001ac2300c13a00ffc2600644bc000f3f4c00066e4c0328e403c8d8006916fd800003fc1c70006905202a4d003fdabf3e00001fe012dc0000e24c08518a007d012ce00001fe103c000dd2600525d407f8fac003fd8bfc00066eca02b0e603c,0x1f8c030003ff992a00c3c900ffffb5e00ca56006195007fd7eaae000001fe6dbe0003738401843201f428dbc00001f51611c00001b82990b21280f8ce00f8ee00e563ad800001a2b380bc2100ff4a960007ff647501246301fdec9b00001fc9806d87000d25e004e1c807ff06e006fdf7d3000000d611c05a0c807fa8c03ffb14b80c1a380fe3f260000ffee7c001a49a80a99200fff4260007e89613c000006aed20246a80377c019b76000fff268e02d06a03c,0x7e8eb000fa146000fac2010c3ab00ffbf6007c14c007d1e1805164c07f8ab3a3000003ef700facba00c22980fffff432901528701fe08ac000ffad800f9a4900c31900fba8f0003f2300fa4b810c29480fff2c01ff7f6003839501283401fe40c00ff205b80006705202ace603fde7801f3bc01f364901354701fe03c00ffb0b001bb4980b43980ff62a60007d87f7000068e720312ac03fffe8f800692c602f12403c,0x1fc8ac003fcb7e001b4ba8094a980ffff47c007d88e0050e4807fc0600ffe4d0802e50803fe3601fe1498003649801593401bdc031a1358c000001feb06003369021243501fffff08d202e6d203fff37f460000668ea03306403fc3bb0007fdf7003758901659401fe9f2380003b9c01c25b00037498013862018b600fff11c00fc3b480ba9900fffff382701435601ffffeec7002526803c,0xffff06cb80003724501359401fe1c1800358ce0006657076000003463901452301f69e007ffea6ce02eac603e21c00ffeb700d8a2404a55807fd3c6000ff88f800706ca03126803fd8f801ff003580003576801853201d03800e992700007f85b003756801754601fafc01b6111c00003fd99a47000006ad30032c8403e253c300000ffe528602ce6403ff79801a7f800c2129600001ba2990b9c810ffd3807ff795021928301d1c0354bb00018fbe000e03006c92a02e70403c,0xeedc00ffe02003800003247501564301f713001e15e000edaf69f0000006a4e8030ea603ecfe003fff374601748201fe958035cf001e736000d21e405a11407f558d76000001ff2300e150c865d8087fb7600ff367800648a6032c8403fe77ac000697c00cc309bc000006b12043052803fdbb007f8a830003542901953701f8532600007e74eb000068ac0428a5003fcd5801ffdd4d8049a0c07fe17800ff896c0019b3a80c92180faf039600000ffe526a032b0603c,0x31c70007709e0003ee6889b8000003486501956401ffff11c019b2b80a49a80ffffadb6000d91e406609807fa49800ff96e4e00006d2b00284ae034]]) (by decide +kernel)

private def q78 : List Packet := ([0x46343200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v78 : Ready 0 q78 := playPackets_sound (bs := [[0x393ee000f8c270003ebe51800007304e02f12403fe9812c00007fd1c03705421389401ffff053360000712e6028ec6038b38006b6c4b7000000ff05c01942b00b91a00fffc0e4a1b00000068cf0024ac803a58073454558000003e76c381c000000e5d0086496007faa195c00003ff177b00006b08c02aec603febe01fe70ea030ea603ec6e003ff8a13180000d8e6005491807ffe99cd600003736201953201fff975b300003897601748301ffff52b80072a4c0330a803c,0x7fd700fff28ae02b12403fffe8b3000e11d804e49807fe3df0003fc7ee001bcb010cc1b00c19801abc9e7000003fcbe38001c92b00ab9b00ffea018003ebffe000064cea026ca403e69803a2ac001d683c0003938021248501ffff2b58006684c02b0e603ffffd9524058e6007c179cc00007eb76c0007d611c04964c07f806001fe5de003053421872301fb8f001f8e467780000072a8e02a6ec03eb05b9c00000ffea51202a50803c,0xfdc6560001fef9803247801627501f5a5c001ffd6398001a94b80cc1200fd6600fff096003275801578601ffffe780672ec030ec603e7e955f000000fff08ae02eca603e120a600003fc793000704ca02d08a0355c01fffa0398000dce58060d1407df5e736000001e8600e9e58001a91c8091c280fa10cc0003ffb103c0003837021256801ffff4ec5d800006cf2a02a8c603ea8504cc000000ff7ac01b9a810a4b980c5fc007ef06bd8000003feadf00068c46028ac403c,0x23470003db7001fe6b803685701592601ff1b00ff837800664b002c64803639800737a3c0000eb7006639ac0000dce6005d65807fd407b00003fd0c98001ac3380acbb00ffd6130001ff46d8003832901357801ffc3160003f8b78003e64b2024c9203ffffdca6004d4a007cd0f570000076300dd8178000191a400a93a00d8b00662ccbc00000ffe3c01aa1480b3c280fffff695701954701ffff46343000003354801865401fe37930000ffc2b800724b0024f0803c,0x38c2e000fff05e60003576021628701bdc033df6478000007f9c8d60000dd5a0065d9406ff00c7c6c00063af000d21a5b800001a34380a4b280ffff923800d1d6404952407feba3c0003ffb3a480a34100ff34ce0006073000ff6b6000191b280b39280fe4c03ffb99800d90a00491d807fff3e00777a7b00000e191c05cd5007c23360c00000684e003d9c0194b380aa3100ff92ec001feff00d64dc04e1d407f95ac003bbc01f0f66ae000000ce61005a4d007fa73f0003fdf7cc0006d26e026ae403c,0x7fd80683803af0a418000006d20642d04603ffb00e2cf0007c7f801f725801372401ffff4ff0019a43009a3a80fffff278901892601fec13000fcc72a96000000c966005e61007ffffcbb280ab1180fffd83000cee490f0000006b08c026a8c03ffffae006a08642b26c03e1262f800003e1f2e0003e64c80306a403fec601ffda0dc055d0807f9ff003ff69e001b21c00c2a380d0c300060f1d700000ffe4eb20290a403c,0x3c11c7000035918006f758003348501635201ffa56003fecd801c3cb00c31900ffce3001fe9cdcb00000e1650059cd007c58203800001f99ce0006e90a0248ea034]]) (by decide +kernel)

private def q79 : List Packet := ([0x46443200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v79 : Ready 0 q79 := playPackets_sound (bs := [[0x1df4c007dc7006a507c0000e4ca004dc9807f82130003eb8330000d92408615cc074b00e291eb800001ffd8ca006150c07d32e001ffd73c006b0d2032c6803fffe93803657321489301a46c00339c42e000007fa53003283701482701fe6b80311c01caf1700003723401843201fe554ec0000ffb8c01aca180cc1900fa3c68300000318e007435c000c8dd005964807f39cb3000007fae2b8000e552004e11407ef00fffd593e0001ba9c80b14980fc4e043800000ffb06138000068b0e0328c403c,0x3ffff679501784501ff9b00ffe4aec032ce803f1d803ffddc03576321278301fe8cae00032bc01f0201f0000036590214658018efb000317b1cc00001e476000c8ef7a6000001c4ab80944a80f95be41800000c0d300064cd8003976021975201ff1fb000f3e0183538000e52008548e007fa2ec70000303d80079102c0000d18d4059c9406c0c00c28bfe30000006837000f7e01c49300a94980d67006fb660003f3aa2338000003749021568201ff714d80003ffc3a300a3c100fd5600fb670038f7e5e000006e6d202704803c,0x1fffc56c0066a8e02704803fff5d807dcd2405921c07fa53003ff3ac006712e028c6e03f096003e0a11f800003267801395401feb998003ff9ed60001ba3180c1c900ffe7807c58eb00006ae5002a8c403fa1e003ffb12480b2a380c70e001f039300003ffbaa480c4b380fffff854901796501f02b001fffc21480c19300ff51807ff394501476301b51800e32eac00007f07d57c00000686c0428eca03c,0x3d1381e6000000c4ad8001a9f145e000000c9a2406250807fa3bcc0003fc86924c000006490e02cea603ffffe4920048dd407d779980001ff47e003346801349201ffff426006a68c02468c03ffffd51c805d58807fcfe4c0003ff9a4480c9b280ff52700182600d4c462c0000072c9003268a03fcc79e0001ff9c6c000dcd0084d91c07fffcd93c00064ed202eb2403fffd87001f945601769401ff8db980003fd76c00708ca02e70403c,0x1c7b3ac00007fb3e00d5c980590d407f859800fc1600fb9ac00aa3180ff2e5c0003fee3007308e032f0403fffe416003289501894301ffffe48ac02ea6403fdf46f00007d1e79d6000001cba010a31380ff25e9ac00001ff065e0003529601687401feca60037f807fba2c0093cb00f9fd800df2600182a34f000003283901972401ff32c00d7601e43160000da56005e19407e700f7cc006db3000db996a38000001a4c300acb200c02c006dfecfe000003ff04c006f04c02f0a403c,0x1ffe0cc00f93b200baa100fae5d780000fdc617c00003285901593601fffa0600fa42b80ba9180ffe0f001ff8338003895601975201ffffd15c001a2b4809abc00ffeb3e0035d9dee000006d04a032ea603e69803fff19dc0003789601859401f17f001ffc8e5c0564dc07f82d4600001ffe195004950c07e0b007ffe46ce03304a037b807bbf70000ffe724e03128c0364e007551c5b000000ffe4f2a02ae6403c,0x1f84f003fdc0f00068af20252ec03ebb8006a7b7af000000fb5c007ca6003423801942701ffff738501238501f67c01fa4c003fc17006a6ec02ec84034]]) (by decide +kernel)

private def q80 : List Packet := ([0x46543200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v80 : Ready 0 q80 := playPackets_sound (bs := [[0x1e8e01fbc03fd28d980001a9a480a19400fc8c03fc809c6c00000690e042ce7203fcc7801ffd20e405098c07fd6e00ff29f001b4a190b24280f9ec037f807fb693e0000e4d40849e5807fd0b00342f800791d12f000000ca5e004de1007fc3ad63800000ffb021600007086e02d0e803c9807fffd21e4049d2407e8f87ff0000007ff965321953801985b00030785c0001fc87a8d800000726b002aec403fff4b807d4c9c054e1807f8d3c003fdab8003e70ae0250a803c,0x3fc13001fea8df0000d8a240509cc07fd6f6000ff3e1e0006ed3002a8ec03c5580077ba75f8000003fc5bb800191a480b44900fe3e00ff50c01f324501598401fe84c00ff15b001a9b010b49a80fb1f36ef0000003e77803e4d2a0304ea03ffffe14a40490d807fcb9800ffec65202527003fd4cc007ff463021739601a8600e4ce001f0e3001f473021873901fcf807ff0fe006528e02c8a403eb807ffa18e00066f0c02e8ca03c,0x1178018afb0003e050c1dc000000d48e40649e0073cc00cd3007ff452801359201fa3807ff6180646b20250ce03f23a2c0000ffea48c02486c03fee3dc0007fc5fb8000c919405950c07fb0c03ffac9380a41300ff9ecd80007caf007d6610051a0c07fa5c03ff9a4c00942b80ff61f70001febf24f800003238901456701feccfc000ffee6d202b06803e07e9e0000375807cc6003645321592701f2a060007c7803fa158003bb80730c042c90a03c,0xfd6a2c0007f73007d0ca404c91c07f83d78000faec03ed2604308c603e8e6003fc67007da49005c90c07ffeed380000ff68270001c3a01091ca00fa7039be000000f92e00de49005094c07faa36c0003eff00fc9b200ab4100ff87e00604c00c471b3000006af30026b2803e4b987c00000cd30060043f58000003798021754601fffffe6c001993480ab3a00ffff5b00652ae0330c603fcbbc007fc56b8000cd6580619cc07de7c007ffbc6006ae06432ad003c,0x3f067001daee000c1e7130000064ec802690403fc5b5d80001fe8d40600003238901834201ffffe5c01b29c80b92400fd1c03ff9ac480993a00ffffeb007e249005d4c807fd5f0c000317f001e266000d140c848da4075cc00e7ecab000007f17c007dd4a005095c069700f5b0c0007faae00d8a6004e60807fcdeac8c000003f03c00f9b2b80b2c180fbb801fffa9318000dda5004a60c07f9b9ce0000ff6c6eb000019bab00cb9180fffeb8efc00006ad0e02b04803c,0xe81803a3c0180f003ca10c0001a94380c32380ff34c01feebb000dd0a00651580638bc000f606b600001f89077800006c4920330c803c1806beb75e000003ea1bc000d89640619d407fa8c03fdabc006c6900250ea03fff848e4cc0000019bb40094c200ff1d2ab58000007ff637501284501fe6278003fe3060019a2810c9ab00fbac03fff675901467801f4bac001ffd7803e8a5002d2a603fef149c00007db4365f8000001ac3480cb1180ff1cc01f8267718000006ae4c02ad2803c,0x1d721780001fda208b000001cc3280993200ff85807f8f5800ce09805d60807fe4178000fb5e00fc29200bb2100fa0600fa0600e7806b8000019ab480cc2300ffc9e007ff834501865401ff3fc00ff35c019c2010924980fffdcea14e000001ac9b00b9a100ffef800e2b801ffcd8900660c807f978ab00003f9f00fb01a10941a80ff601ffe9601f742501947301ffef00ffea6ec032f0803cd7001e00b780000fff126e02d08403c,0xff95e00fba4300c21b00ff41c01febbabc0000e149c064dc807e56e001fe11de0003275801698301fffd82579c000003873601374201fe0518003fdf3b8001c23010ca1b80ff78360007f9fb003762501258301ffc1e28c0000652ac02f24803fe33453f0000007ff932701423501fff3b000ff2431c0001c3ac80b41b80ff85f001fc6b001f274601738401f4899800061f18003237700019a4300bac180ff50660007c67007085202d28403c,0xfff612cb18000006c68e0312e403fcbf007fbc00ff728601758301fe5138003ffa12c80941a00ff9a3f0001ff796db800003297801946501f489ec000183b6000ea3801932280a1c100ff8ec01ffd165c049e5807ffee6230000c99d4058d5007df3007ffed07202690c03ffd1b8001ffda0a404d9d407fa26c003ffe553800019c9280cb9a00ff5beb0001fe6d8e0003395021735801faab8006436c000cef0062d803f2a8042c92e03c,0x31600c10ae3000007ff854021853901fe4d6003ff94ba809a2900ff353001ffd0d9c05e09407f15260001ff9f00d619c06519c07fc7600ff75600690e603270403fce1e001ff7c2bb800003635021362401ff8b803f9fe0c0000c9e60064c9407fd7e00fee600faba010b3c280fffda486c6000001c13280aa1900ff29ffb00001fd63001f895321527301fe49c00ff9960070ed202a87203e0bf5d800003ec5803f0e4c024d2603c,0x6b8033ae007ff893401865201ffff176006b290028b0603fccb1f9e000001fecdb7f00000cde2406491807fe1ec003ff4e0193a480ba2980fff6300fa91c80ca3400ffb7807ff3b003862701245601f918069758003e9700fa414809b2400df3801a38a9e00000ffef26a030ac603ff73007fa2b003854901624801fe4b803fdfe01a9a38091ba80fddc03fff66780001b3ac009bab00ffee6e003fa5ef6000006c50a032f0603c,0x1ffffa41b009ab100ff7bb001fdf3001b13c80a93c00ffd7b80064f580035b05ce00000652ae02c92a03fdd601ffd0a1c05661807f90600fc6c03ee4900284ea03fdc9c007ff492701365201f71c01f3c03fca0300070528032ae803fff2e6c001ca81909bc280fffc24a670000070ea642f28c03ffb5c007f837003625801582601fe1b38003fd2e01ca9380ca3900f060197612bc000003fc3b006cf3002f2c403c,0x7ffe6958000da09c050e5406e5c00c778dc00007cc600348c6b00001cac0109c2810fe07b8000ffe33803498601948501fe7e4f0000ff32630001c99400b22900ff99060007ffbc03729601983501ff554f80003edf00f932280b12a00fffca3007e119405e4d406398031b370001ff6d803925301749201f32a7c0001fcc7e0ac000001a43980c1a900ff77fae00007fbe220c000006cae042648c03f05484f000000faf4ff00003472501859301fed1f8003fc4fc007046803124803c,0xfe1601db600cd9e001ba9480c39280ffe6ec001fe1fc00c961c04d65807c74c007f947003436701279601ffff55c01b92a00aa3980fffdf001e0c037ef6600007068a02c50803ffd458001ff6cc00e595c0608d807ffe4438003e64b002470c03f0a6688c000000ff90cdc00019a2b0094a180ffffd2530003243601257401ffffea92c024f2a03fe03c007ff658901532701fe7742e00003e3e7e0003e84f202846a03c,0x10b00eb578001ffe495004c95006d780384f380007e591580001aa4480ac2480ffdc911800007fa685c0003824701752401ff73803ef78006be283380000034367018753018a1e000c175fdf0000007fdbc03834901785601f51807046003fd463c0006926e0252e603fff75807d09a4054e1807cc0afc00007ff985321476021fffcc7800fc39480a42900f296001cee00f4300697de0003427901649301f7ac01fe41803e8d0e030b2803fffcb58006d26e03128403c,0x3d1418000fff269002e8c603f36007584b8b000000fc56c003f28d00312ac0354600698f1c0000ff1e28c0001b3a480cc1200ff493001fe303000d526006515807ff091800601f23800003354601359401fedd803e9838003ea92c0292c403fd2e01fbf93600006692042d06803e943000fffe4d2005209c07fb1ec003ef98033d9e0006c870026a5003d13c001e71af9800000fd3c006dd7380003839501796501ff06c00fff7806e6d00251280307ce00064100eb000000ff76d580006ec9002b04e03c,0xff69ec0007ff77c003245701389501ff2b78003ff703cc000070c68032e8403e9700dbe6001f2fc01cb5800d50a405a4d007fbc57f00003ffc94300c29b00ff255b0001f0eec001f625701485301ffc7dc000fff28a6030ac403ec300ffe54fb600003278601862501f40c01fbee0074307f00000de4c08551c807c876001ffe700fcba400c49180dabc007ebcd43000000ffe8ace02c72403efd3ad3000000ff0878006a4f00250ce03f8f803ffb2300068cf2024a6803c,0x1fe35800ffe758000d099405e51407cde47598000001bfc033cb66ae0000006e90c0284ea03ebb00e8f006b6600351c5c7600000066b0c024ea603fd806592c000ff6ec01bb28109c9400ebe01ffff259701896301ffe946001f8dfedc000003263801834601f491c001ffc102e0001a44b80a94a00fffd33c007dca18050dd407f77000d337600018d8e000c876001ca2b0091c200d96c007d2673e000003ffb12c0094ab00f952e000fff05803643801523601ffff4338006d1280324a603c]]) (by decide +kernel)

private def q81 : List Packet := ([0x46000010,0x46100010,0x46500010,0x46010010,0x46110010,0x46510010,0x46040010,0x46140010,0x46440010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v81 : Ready 0 q81 := playPackets_sound (bs := [[0x7fbf00fff0ed202a84e031],[0x3ffe1e3c000648b202aed0031],[0xffffbf00e0dc8065588079d6003fd7b007da540855d8807ffffcdcc0006691202ead203e71e003edd80344fb0001bb44809b3900ffffcd600c258c8614e407f8e698000ffe6eca02ac4803fc5b007f5174c00006a492032a640328760006204c000c5b00649b93800003836201543201fb5800e03c00780b80034260072c4e03248603e1a33b00000fe4c03ed2860272c4036cb30001c9edc0003f740c000d588c06590807f91d800ff3d807246c028b2403c,0xe6cac000ffe84ca02e6a4031],[0x7fffe46d002a8c4031],[0x1ffe2d803f2c6e03124a031],[0xfff8ad800720864246ea03fffe50e003965021457201f9c03b058007ff543601483201f3f9980007f83c007247002926a03d4c018d88e0000fd2a76f000003934801728301ffc1e003fc38bc00066b00426f2c03e759c000ffd600cc9200588d0069ec60003dfd780007ff832701936201ffffe927002470803ffffe24c0859e48062ec00fffd4ca005d14c07ffef86003e52d0028a6c03c,0x1ab8007ff10e006512a0306a4031],[0x1b96001acfe000cd1600180433c00003683901839201ffe5803ffab2480caa300ff6ae007cf601f628901389701ff84f000fff2b0c02ac6403fe6f007ff472901892501fff360184134e00000e591405cd8807ffe81c00e4ca006611407a1803fff1f670001a49180c1b900fd5658000ff20c01c9a400c93380fff36007fa6bb8000e500c85659c07ffed6c00ca594065cd407e2b801ffc77006a6c0430c6403c,0x39bdef00003fdc1b00068e4602ac84031],[0x7f3d803ffb9a810c3b280cfd8018a60b00003ff9caa00c2a180ff0518007c326001f785201853201ffff59c01baa300ba4a80ffffcb7003894501948301f5c030f8c001ffcd1a405920c069700d5cf7e00001f1a6007de50084925806a0b000d7b9c3800001ffd6124064a1c07de24cb000007d393818000019a3a80caa180c55801c0600ffec4f0026b2c03ffa46c00329e9ff0000019aba00cba100fb5d800ffec6a0426cf203c,0x1f818e000ff6938006a8e40308c4031],[0x3f4b807f94bc003503421625801fe4ec00ffefc01aa3c00943a00fffddd7000690ea02b0e803fe30d60001cd1c0036fcf5c00001a39c00ba2980ff8ec01ff9f00d580c85099c0603e003823001f05cc001ba4810bca280fb7600fffd5d8c8561d007fe0d6000ff9b3c001994b8091cb00fffff864701837501f93b001f826000cacfe0001c39300cba100ff671c001fe2d803347601746201ff35f70000ffe4f2a0252a603c,0xfff13b0e000070c9202f28a031]]) (by decide +kernel)

private def q82 : List Packet := ([0x46540010,0x46001010,0x46101010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v82 : Ready 0 q82 := playPackets_sound (bs := [[0x3ff8300fa4b190a43c80fbc268c00003f7a38003942701846501fef3e980003ffc21480a93980fffcc7f000672b0032c6803fca9f0007fffd800c9d240525d407ffffa14180c3c900c7bb0006ac97e000031a6006bc3e2c00000da0dc05c95807fbd2c003ffa29810b41b80ffe7ae0036b6006cb204272ea03fd03007c27000cef006cb2802e68403e30e003ffebd877000003857301627301ffffead060304c603c,0x1d5ba1e00001f09c98000708f202725003ffd803fff726801296501fe3c01fffa29c00aa4180fffc233600019c92809b9280fcc6c60000ffeea9002d086034c1c001a53003fe03c006b0c602906403fd8601ffd8e10064d5007f9a95c0003febee001ba181092b380fffff539701238401fe7f3000fff4f0019bca80a31900ff46c01fe16c00d51c085214807fe3e00ffece50024f2603c,0x7ffff0a8c0304a803fe1df0007ebe01d7c03376801273401ffffaa270001aa4300a4a900ffde6007f95a0fc00003429801249701ff22560003fc5edc000650ae02a50c03ffffe2588059cc807fdbf003fd7de0019ac200a2b900fffff798501438201ff9f00fc56e780000d0de00590e007ffffbc00cd4a4061a4c0693c00d75e001ffe251c0648d807d77801ffb9803e4c6e03246e03c,0x1f8c7003fc6163000066e50026d0a03ffffd619c054e5807fffef00fa1a810ab1380fffd7e49f00000708ce0328ec034c3001e8515c00003ff5d5c000646b003052803ff903003446dac00001c34810c1a900fffe306001b4c280c3a980ff8d807ff9827016435019de00d3a4fe00001ffd188c051a4806cfe0035efc1c00001c83800c626b00006872c02f06803f03c00fffdd88c05610807ffffcb006d0a04326d003c,0x7f03c00ffe6ad002a68e03fdc1d8001fe83803956801467301ff0aac000ffe78072ec802cae603fdd601fea5803598701679401ffff42e00646ca02ed2603fff6aae460000072a7002c50e03094e000713803ffa992009cb100f9de00ff173180006847203268e03fd09f800181fc003fc99cc04a58c07fde1d700003fc4bc4e00001a1b280b14200f88e4de00000f26018f158000d20dc051c9807ffffd0c006a90c02912a03c,0x7fffe8470030e8403e1ed666000003f544e0003596801249701fc4eb0001f9600cef8c0006f2a64250e803ffffda11c04a0d007c43801fff9cb010c29900fffff284701462501febd803ff7eb0006870042a4d203fff29ae0006e8700312a803fff22fb2f000001b49810b3ca00ff42e007fa07003475201543201ffd4870000d2158001f927601497301fffa22c003e8f2042d2e043c,0x7fffae60068a6e026ce403fd0f0073f18003e6b1202d24e03fd6fee0001ff29803674801624701f857346000007eef0070ca4031264034],[0x3bb4b5600000ffe912c02652a031],[0x7fb63f80003e84e003ec680425290031]]) (by decide +kernel)

private def q83 : List Packet := ([0x46501010,0x46011010,0x46111010,0x46511010,0x46041010,0x46141010,0x46441010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v83 : Ready 0 q83 := playPackets_sound (bs := [[0x1fac1c003ffca9380c12280fffe276001cb40109bc300ff1cc01fe1cf000d91e4058d2007fa5c03ffa39400cba180ffda016e000007ff490321238701fecf803ff9a1300abc980ffafc01ffe0d2406099c07ffffc4aa00ca3900ffffafb78000c925404a4d407ffff939a00943980ffff94ba80a34900fa5600dabe001b51800cd6f97000006c64e02cb2803c,0x7fcd2b80003fcc6ec000664d202a924031],[0x3ffc806c00070ec0426ec0431],[0x1fffc4fc00664c802f0a4031],[0x3f85806576c000e66b000708ae026ea403fee7007fa3600d94c086116407ffb5dc001cd0df80000c8e5c04d15807fff77803e8ed202692a03f1a3000ffeac864306c803febe01d97c00349909800006904c024b0803e3b803fff425601642301ff81cd80003fd007000728ac030ec6036ec01f7742c00003ffb92c00a1ca80ffb15b0001ffd589005d8c807ec9f0007fc0600da15005660c07593000c2e70007e3fdaf000006d28042730a03c,0x7f600fffddcc00684b002a4e8031],[0x1c88e001ffdcd5805209407d60c00625b000eb398001b3ca00ac2180fffff2759017432019b3c003b9683800007ff536901963801fe6b30001ffe11640654c806b660032eed8000709b000f92b400aa4100ff6398007ff563801452801ff73803fedec00686ae02ce8a03ff95e00cccddc0000670ca02ea8403fc686001fe85c00de25405a55007d2c61e00001acf800f22cbb000006c4ae0270ac03fc0ac0061d78003fa580068b0642493003c,0xfe53801b9f003eae520284c6031],[0x3fd600ff9600c9bf00068b2c0246e803ffffd4e1805e15807fffc9e60019b2c00a2cb80ffe0fe003211487000001a43280bca280fffff893401762401ffffacc0194a280a11a80d0f006196cc0000f97006ded30000dd4e005895007c74360001f9ccac00019b2b80bc9200ff67807fd8b003578901496301d56c003fff697801345601f32431c00001fa53e0006ea70026f2803d0c01ffe6b0066ad202c90403c,0x1fffc73006ec7202ac8e031],[0x3f64e007ff46280183970199600ebe01ffe49d006609007ffffba4010b19200f917003fff086321532701f2d430001fff9b2480c12a00cfd801ba93180000e1601f487601965401ffff6ce006c53002872a03ffff8b803758901763201fffc2c03e84e602930403e6b6003ffc5f800d24dc0559cc07ffffddc00690b202ea7003ecfeac0000ffeac500264c803c,0x75807a4ce0003febf006f2a042ec46031]]) (by decide +kernel)

private def q84 : List Packet := ([0x46541010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v84 : Ready 0 q84 := playPackets_sound (bs := [[0x3ffff397801675301ffc38c007bb6003364901783601ffeee003fff70064cb002872403fe7470007fd263c0003648701689401ffffe912c0250a603fff07800d7d4e0001943280ab9180f1f006af6003e049cae000003645801936401f2738007ff4473800064af0026e4803fdbf801ffc9a5c05659c07fa0e00ffc3b001bcc280c49200ff57eb0001ffd4d9c0508d8075f00c79e001b0c030e859800006c70a02b2c403c,0x1d4bfe00018c1c00365300191a380aca300ff213b0001f68f001b0c03963801968501f80c01fff060191c380b42180fc1ac003e5feb0000d618806514807f9f770003fd54c00686f0026c50030f4c0018d5b8000ff532901923701ffc7b000fbbe00f943180c3b180ff77c01ff0cea028c6a03f3fc00ff11c01bb1400c94280fffff294601958301ff03b000dc6c0079f81c0000cc96405255807c4570007d1171c000066e8a030ae803c,0xffffd099c0565cc07ffe9800ffe6aec026b0403fff25966c00001992300932280fb1fbc0003ffa9c300bc2980fff6f00c922f80001993c00bc1a80fdab6000e46e0018ce00d64d805e58c07ec601faf80603c00d48e405ca1407cf00e79801e1ec0030a0e000726e803308403ffffdcda006591407ffffcc1810ca2c00ffe63c00f9a860001b9a010cb9200fb5f8001967e000ffe6ed002e8c403c,0x7520580007d899780001a3b400c92b80fcba87000030260078ee003345201843201fffff0a5202a84603fffe9be003892701276501bfac00371019800007ff492701382501ffffee4d002f3060313700183b8a3800000ff9c03f30a6030a8603fca9801eb600cb4e93c000006471202f04c03fdf86001aec03fd48e006615807fd2d800ffe6e5002d30803e2e9c600003efa6003954021695301f846007ff61807068c02e90a03c,0x5a3800fffe56003e4f2802912403fe216c0007fe1d800d60a4055cd807c4e6001fd24380006f12c02e4c603ee7803ffad3e000d196005d65007ff3b003fd807555b0000d88e004c91c07ffffb2ca009aa100ffe1660030141260000068b0e028c4a03f8300ffeead202d0e803fe1601b99800d15801c1bb00cb2a00efd801fbc03ff934c00b99280ff7f25c0001ffaf7000d8dd00558d007f701780001fde7478000068a700292e603c,0x3ffff986401469301ffff31e0064cf203270e03fc97007f81f003497501986501f6b6007fff2b0042e48a03fff5f2380006872e0286e403ffff1276e00003628901935601fd1b74e000007fb3c03984021286701ff47803e40360003693801483701ffffee5120252a803ffffd8d5c064a1807ecaa6e00001ffd0d6405e4d007fc5d0d80000ff265e0007304802e68403c,0x1fe9c03fc130070eca0306e403fe442e0001ffd66180610d807f53006f98037d97e00006e8a643250e03d4c0195898000ffecaf20284f2034]]) (by decide +kernel)

private def q85 : List Packet := ([0x46003010,0x46103010,0x46303010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v85 : Ready 0 q85 := playPackets_sound (bs := [[0x7fffeecb002c64a03fddf0076300c0bf60001cabb00ab4980faaa27c00003f97619c00000de158065d9007f9910f600000ff3005b00001bb1a00b2c180ffff37801f428601954601fffcd600d966005e0d807ffee8b3c0000e118085648c07fa8600ff517001b93400cb9c00fd0f800ffec4b000c8d5805e25407fa8c038ae00623b7e00003247601968501ffdbe01fecea80292a403ebba7c0000ffeae8c02906a03c,0x7fcf601fe6f00430ec8031],[0x79b70003187001ffd249805e58807fd56c003fc770072ca0432a4803ff2618c00007d6323e00001b1b900bc2900ff46f30001ffedc00e24d8058a0c07fc4ec003fe81c006d12e026e4c03fc13b380001ff0b00e24dc05890c07d5f6001fffeb52b0000070cf2026eb003fe49801fc1807d8d64050e1c07ffffaf007290e03126a03fffa7b001f342801458701fffff084e032ea403f0eedc0000ffa3f8006526c032e4c03c,0x73d807c62a4cc000006ce6043270c031],[0x1fb67003fd4ae001ca9380ac1180ff1c1c001fe23803649201764201ffffe7052028e4c03206006eb00e8f00767fe0003483021468901ffff90600686ec024d2803e0f3000e6601f72e00784f000d9c8c05d20807f67007ffd56006c6f00246ec03f4eb6700000fff072a02724803257001a61d300003ff3e01c21a80c99280fffff958701352401ffe9ec007df803426501759201fe8d803ffeb0072eb0026e4a03c,0x1fac1800f8d3003e650a028ea4031]]) (by decide +kernel)

private def q86 : List Packet := ([0x46503010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v86 : Ready 0 q86 := playPackets_sound (bs := [[0x17f0019c2ab00003ffa9b480b91c80fe6070003ff9b1380a94200ffa34c001ffca114051e0c076300ffffcb1a00cb4100ffae6007fbfae700003493021395601ffffe70c042a65003e0658003a76007503c000e24d4055d0c07ffffcabb00c1ca80fffff247801895701ff73803fd700f9a2b00a2c100fffff593801945701f1818007ffb01600064cb002a64c03c,0x3f2fbc001fc5ea600006c68042492603e1d803ff97e00d0a6005e0c807d288c0007ff936701798201ff55803e176003eac5202924c03fff909d700001c91b80924b00ff07f001e7c03fd14e004c9d807ff67c01f958401652401f2f6007fbdc03f2ec642870403ffff9300d0da004c9500750c00d24c007ff286701674501ffffbb80684ce02d248031c38006df00ffc1806e48c02c52803c,0x19e01bf22ec0000335c01d79800e1da40520a407ca9801ffc223c0006c47002e84a0308c30001ffcf1c007d159c05609c07ffe40cd80003935801756301f62c0035069d6000007fdc9800d9d00858d5007f8bb3000385807ff601a49b809a9200ca9801ea96000ff34c01b2bc80cc3280e9e300068292c0000f8c9c0e00000d64d8054c9007feb1c003fe35e001b9a400c39a00fb0e18000ff40e0066d0a02912403e7b00fffe240c859e4087fffcd3006cf26030d2603c,0xffffe589405e61007fc6c03fcd58019a1480a1ab00e0300798d1b00000ffef2a6428ad00330600727d0bc00000ffcd8066e920306e403fe5db0007ff582901796401f2cc01fff65b0006c70e02a68e03fe5cc0060b803fe592005492007e838019ae00ff7ce00648d2032e8c03fe73e001ffce4a004a0d407fffc28c00652b002ae6803ffffa700dcd94049d4c07d103c0007fadc03f0a6e032b0803c,0x3fffaadae00001a4ac00acb200e77007fbfc0325b2780000730a802852603e693c000fa8c03549301659201ffffea4d20250ce03ff1f007df467b000006d06042912603a178006048af00000fac8c003eae7002e72403fd157c0007ff743501792501fe7806ff00fff0852032a7003f82515c00000ff532c001c31380c4ba80cf670006d7803fc326c00072e4c0326a403fd7138001f756007e091804d1d407c03e001fff8f006f24a0304c803c,0x12e018d2cf00003e4f3000fb93480994200fd1b6000f2601fffaa4c009a4b00ff096007e0b70006930c02eb0403f6fe3c0000ff07800fb21400b2c100fd6276e00000ffe90b2028ad003f52b580003fe23801c3a480b9a280ffb7807cf00c4fac6c000006a72c026f2a03ffffde1a40654e007f806be00001fecf00cdc9004a54c07ff5c03ffa91c80aa1480fa112f80000fe87800d659006114c07fe8f800fff2ac042e72c03c,0x3f726007fdffb0003649701529301c6c03ffd8c03e64d0032b0c03ffd3dc00326ec001c34b80aa4100c17007ffc18066c84032e64034]]) (by decide +kernel)

private def q87 : List Packet := ([0x46013010,0x46113010,0x46313010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v87 : Ready 0 q87 := playPackets_sound (bs := [[0xfd27e001ffd1e58061cc807d6e01ffc29f000706c042ac4603fed5a60001fe7fc00d1d640651cc07aa6c000ed61700007ff258601856401821800d480580001ffd8964050a6007f8e7f8000faa3003f306c02c508032bc01990f1e00000ffc4b80064d3002512a03ffffd700e124c0550c807faaab8000ffec8a0428a4e03e2b8980003e65803f2eb0030d2403f72fb0000ff67806a4f202a64803f2c099c00000ffe692a024d2603c,0x38b600ffeec64028c64031],[0x1496001f9600ffe68d2032cae03ffffd758003372601738501fffca600cd8a00614d007ff20c01b516c0003543901542701fe4a660003fbf00ee70064cb0026b2c038d806d27000fff12480326c40326ec001fe891c000e18a405521c07fffd8601a11c00acc180c07801f4f800ff9ec01a43380abc200fccd8be00000f82770003623801782601b3c03bc170001ffd25d8065208079b00d193978000018ee00f008300006f2604292f003c,0x7fff3f600648d202e486031],[0xfe0d801ffd5098064c9406a13800328c70001f5e7ab00001a4a980b3c900ffffd83660000da4e0048e14073b80346a6ee000007ff257801956801f40e007c7838001a9a0e0000cdda006149807fb8df0003e3b2580003753801572301ffff1c1c00191a280b3a900d570063573c0000ffc67c001b42380c4a180cbbc007e376b00000ff22ac0003639801953401fe07c00ffeae9202eb0c03fcc170007ff679801634801aec03fffec03eb0460292e403c,0x3f1dc01f22c95800006712e02f304031]]) (by decide +kernel)

private def q88 : List Packet := ([0x46513010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v88 : Ready 0 q88 := playPackets_sound (bs := [[0xfff3c6f4b80000060ea642b12043e975800345e007fd6600d2540851ca407ffa7800ff18e006728e026d2403fd96c007fa29dc0000728ca030ae403ff7c30007d2bc007e190085a4900742c00d50e001ffcc92004dd9407fa2b003e5c6003f06e04250ca03e95803fff257801869301ff4fe003e2f19e00003569301693201ff08c00c4f8018e423b000003239601354201fffe22c003576301785201e7c0320c019f6c003be9d600006b0c6032a8603c,0x1fcf9b8000ffe871202cb3003fe0403b000007ff526901859201fef76003ffba14009cc300ffd8ce0007ff627801254301ff6b3000ffc52fc0001a31380a33900ff33e0070be003f2c6042f06c03ffffa9803749501395201fefdc00ffe6a5002e92603f447000fd70e000f9bac80b92180ffaac01ffe514805e4c807fff0e007ade003582701246301ffffec4f202930e03c,0x24e007fc68abf000003854901592601fb27180007ff783401867201ffa7f000ffa806c00003379021539021ffa56003ff9a2c00ac3380ffc77001fffd38003973801643501ff616003f9cab6c00000e595c0611cc07fcae00ff9ac01cb2a00b1a900fff29c00d1ec006529002a84603ffff2a7003286e03fd27007fb57800ce59c0594d007f87b38000fcd600fa2cc009b2c00fffc4970006a70042ace603c,0xe303000ffe17e003354021839501bdc035d807d8601923280b1ca00ffff81f003958701782401ff087000ffe8ae603308403ffffd95240655d007ffe8e67700000c8e10055a4807c8c19b000007ff579321539401fecdf000ff99a30001bc2c809a9300ff206007ff538601536401f73976c00001ffde4d805e54c07f73f0006c560030cac001acb400cb2980fa36360000ffecb3002a48c03c,0x1d7b0062d8033bc01fd87001c2b480c14b00ff2bf001fec9c00e54d0854de007fffcfec006ad08030c4603ffcf600d27006b0f202872c03ffffd18e006514807ffff9acc00abb100fffff632501289401e7ee000e1594600001f61807d8d200558a007e7b007ffe48720252a603ffffdd16404a51c07e0b007ff4600e195c065cd007fffe6b00670f20246ec03c,0x7e4ec00fa6f000750c00dd8e00591c807fbdc03fe49801b1c480b9b200fffff269501572401fe9bf8003fcee4180001c31b80a31380ffffb7e3c0003269801732601ffff737001ba1480ab4380ffea300c3d300070b2e024f2c03ebfe8ac00000c69801cd1e000e5c9804dd5007fd6600f841800c8b801c21810b22c00ff46c0198670003f08d20268ea03e45f8003fff248701495701ffec601fe650e02a48603c,0xffff4b00e55cc06150807d6e45600001ffe48d80649d407ffffca1400c94200f8f20c7000003fc1db0006ac70024d28034]]) (by decide +kernel)

private def q89 : List Packet := ([0x46033010,0x46133010,0x46333010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v89 : Ready 0 q89 := playPackets_sound (bs := [[0xcd3000f793ab000007ff749601875401ffff11c01923180bca180f8ab003f0fb8003478301427301fffff092c0284ec03e1ade0003ffb14380acc100ffb36007f0abb78000019a4b00c39280fffe3601f267801597401f00166e0000067e7000e0bdc00072d0e02cf0403fd27007ff354601527301fe4b803fede01a13c00939b00fb138980000caf006a23580003489501438501ffffea18006526c02b30603c,0x1fb3e00fff0ace0308a4031],[0xfca6b8001ff4f60034537013276019ab0037638007fa16e000dd9080618c807c19c007c972b00006c906028e6403e1ce580003e73f580003249501682401f27a85f000001ff2b803468301248301ffd2e0192a90d800000c9da406495c07d700ff7c007f73801f354901574601ffffec6f002a6e403fffa4aec0001a1b480bcb180ffffb2b00345820159420188e00fffc4f7c0006acf0024e7003ffeab003a1248e00000646f202cb0603c,0x78d807ffea52e03268e031],[0xffe76001faf807ca12404e14807e03007ff4b807285002f24803fc17007ff609321678321ff05803ff9c3b00c9a900ffcd807c03b0007304e032a6803fe8fc007ff67850167820189b800ca7760001ff3fc00e164c05c90c07faa3003ffe66001924c00ac9380ffedfc00d2bb3f0000066eca032a4803e09803ffd8c03584321734201f6d070001f8393ec00001933c009b4280d81f00068fbc000ffee0c64250a603c,0x3fa58077dc00c56e300006e530028d2e031]]) (by decide +kernel)

private def q90 : List Packet := ([0x46533010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v90 : Ready 0 q90 := playPackets_sound (bs := [[0xf058036098007dea780003498701273601d8c030b6007fbb918000dd94c85214807fe2e00ff35b001934c009acb00ff656007f2601f362401957301fffddc03ee512026af203ffffdd650055d8807ffccdc001b9f0380000d60dc0648d807fffe6f006509202e52c03ffffcc9e004a25007fb61f0003e469cc0000cc95c04da1007ffff942c8093ac00ff126006073000d924c0006530c02f26a03c,0x195801f65fdc00003fff3d8001aa4300cac100ff3c03e1b001b5d800d5924055ce4065c6003ec90b00001f2a3978000072a9002af2803fff044c001f273801456301ff5d7980003eda98003297801958401fff0e9d9800001ba4a80b2c200c70c0067562600003ff9c4b00cc2a00fce01fffbe8d2c00003745901984501feab803ffb49280c49900ffe5b70001ffd619005cd4807d4601ffc95200515d807fafab8000ffeac4e02468a03c,0x58c0369b8b800007ff627401493201ff9300df070006f636700000e115c06559007fb9bb0003fccdf00072ca64252ea03fbad8003eb89c000da164058a1c07fb3e00ffe6930026d0803fffe88c00d1e60054a1807f8c898000ff7d580064e7202865203fff026007ca25c04e14807e1a30007fb97003369701275301ffc73007a83f0000d90dc05525807ff2e00fdb1fe600000e4d9c05d08c0614e00371764c0000185b0035de006a85202d25003c,0xffffd9e6004925407e20c007cdee180001ca299094bb00ffe3be0038b760006a85002ce6a03ffffd0c9405964c0636e003579780007fc466000cd22404d1d407ffff37f0006ce6802930603ffffca51c0590c807ffdb003fc899c0000e024c85d61807ffffc29b009cb280fffe9601f657901789601ffbe6003e21c70000fabb480aba100ff9ac01fe4ed202d04a03c,0xfff10acc0001ac9c00bb1c00f994da600000fab630003576401358201ffffe8d2e030a6403ffffe115c04c9d807ffdce007cda6005a09407c443300007cf3efc000070b2c024c6a03fffd7701800006af3002a4ce03ffffe125c0559cc075f803c2a79e000007d91b8001b94280b93280fc7600fb6f800c0e6b38000019acc0093a980ff46c01ffe109c05921407e9f460001e4f00380f80e000006d26403086403c,0x7e5e0b0000ff05c01a93c0094b980c17006e3803fcd6260001bc93009ca900ffffae01e0c03859201548201fedf00ff3360064ed0032ea403fffeeebc000e5d5006520c07ffe8010dc00000cd6240494dc07fcd600c9700709ac600003796801624301ffe700ff64e00728604290ec03fe700fa8600d76d8001c34b80934280ff2cc01ff20e003527801857201ffff517e0006d28642eac4031f3001e45fc0003ff5b006730042650a03c,0x3fffa8c03487501942301f336006658038d807fb4ba00cc2100ffffbac03527901869501fed53000ffa3860006b04e026d2a034]]) (by decide +kernel)

private def q91 : List Packet := ([0x46043010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v91 : Ready 0 q91 := playPackets_sound (bs := [[0x3ff6300ff497801786401fc6770001ff5f00d4da0049cd407fb22c003fc160e0001a33c80993a80cf601ffff345901873401ff6f00ff6de600064f30030a4603fcc998001ffdda0c854ca407fd77003f7700fa4ac009aba00dd760019e3800fff0ce6030ec603ffffe54c08611d407c3f39e00001ffe24d805924c07fabec003fd59e001b821909b2400fffe77006c49202865003c,0x1f27801fffab1c00ac4a00ff60c003fdd5801f548701935401ff3300ff1f570001831a909bb210fdb600ffeea6c02ca84030ec01f9c03ffaf006f0d202ca4e03e7e7c000ff5ec01a31c80bb2280ff9600fffd25d80594c807fbcf003f8300f92bc80b39200ff7f807c17000d37c00690ea02c8e403ffff3d803769501692401f5da5bc00001ffaac00d4e5805e58c07f99b9c0003fc3002c00006ac06424ca803c,0x2ec03fff156006730e030c68038ec01ab719c00003fc4bb60001a13400a2bb00f84542c00003e0b803ed0a6030e8403ffde01ffd525c050e1c07ffe21b7c0000e1d0086115c078718003afc01ffe0d24055d9007ffffb42900b1a100ffe87803f0e5202506803ffffd1cc085949007fffd07006c46e032ca403d4c01fce3e0000ffc600c67006b12e024e8a03ff8327000379a60006870e030b2603c,0x1fb7600ffbd48b000003463501542301ffffec87202528a03fc07801fe0a6003375801679301fdcc01fff770c0006ca70030ace03fe1601fd87001cc2a00b9c900ff5cb001ffd0e1c06549807f91e6000ff1a9c001a11c809c4900ffba0c0003356007796003735021874301f7fbaf00001f3bc01f359701692501fea8c00ffea52c02e4ca03ffffd25e004a58c07fffdbb0072e8a02846a03c,0xb270007f38c000ffef30a0292c403ffffd509c05660807faa1c003fd1780193c480ba4280ff6a8e00068d803ee6c80312a803fd807abc00ffeace802ae8403fffb006147000d4df80019b4480a43280ff67c01efc03d8b600072ca8028ac603fee0f0007f98a6000d162405588c07fbe4d80001ffc90e005e48c07c0f801ffd58a00660d007ff32c01e3f003493801936501f1b36dc000018f16000d8065c00006e47203308e03c,0x3fe7807e4d63800019bc900c1b900ffffa8c03239501429501fda58007ff2cc019b4480b94280fffde72b300000652a802b2e4038170019ff003fc28e001c23b00cb9200ffa643300001ff08c00d9e4084d5e407ffe24c00e10940509cc07d6e01fff9cbb00cb2900ffff2f30006e492024c6e03fffb007e7cd8001b12c80cbaa00ff4dfc001f20c01f396501569401feb3803ffcb006e6c803308403c,0x7bc6007ffec03eec4a0272e403fd68f8001ff1d803598401356201fffd7c03c1e70001a92480942b00fff1a30001bfc0387ab8600000664a802af06034]]) (by decide +kernel)

private def q92 : List Packet := ([0x46143010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v92 : Ready 0 q92 := playPackets_sound (bs := [[0xffffdd4c0864da007d7601ffffb0070ec0428e6403fdb7c007ff845321596021f4d89e000078f803fac01ab9300c33980f90fc003fd700f9a48109c2900ffbc03ea300dd4e404914c079f00fa466c00007ff347601624501ffff09e0068ad002e65003fd51801ff1b00d8d200550d8065ae00362c01ffd24dc0648dc0634f000c3eaac00007ff5c03765021632801f19315c00001f4b806d0b2024b2c03c,0xfff1278006493002e70c03fff4df001932c00b14a80ffffda7003387901576201f91e0074700ffc9e006e48c0328e603e03c00fbb0ae0000cde2405e11807f4cf0007fd4570003584201963201fec03f20600066ac00fc13b00b13a80ffffef030003476301592301ff5dc00fa6c1e0000d4a1006610807dffe001facc01f83670182950188e00e3b007ff462801926701fe48f000fff0e006f2a802506803c,0x4d6000f43007ff957801295401ffffd7003749501564201fffff08520270ec03ffffca0e40549cc068c6003d15eb00001ffe491405d18c07fdde00ffe8ce0428af003ffcde00c37a38c000006d0ea028ec403fe3b007fa3600d950805d8c807f3618001fff4f5ec00006906042a46c03ffffd19e006254807fa5fb8000d27007cd1d404e15007fec3003fcbf006a46803250603c,0xd9c00e12d8001fd79c001a43190c12280ff659c001feedc00ca0d40564d007fc21c003feebed80001a9b200932a00f8c93dc000033fb001ec3003730421538201fe58c00ffea48c02492a0371c01aa03f00003fc0f801bacb00cc1b00ffea29c0001ffd21cc850d4087ffffcabb00a29180ffffcb1f0003273601267501faf807fedb003ed2b003270403ffd756380000d8c94065a0807fbdd800ffd95d80006926a02a6c403c,0x7f78f6c0000fa5600cc964054a4c07c3b007ffef26c032ea403fd2bc007f87600cd15805260807fb98dc0003fc09801a31c80b12280f9ae00fffc98d004964c07eb66f80001ff24c00e619c0565d807f837003ffaa3c809aa300fccc03e93803f2c8a02ce8603e4be003ffcc3810cc3a00ff7b95600007fb69c003652901964201ffa237800007fadc03798021964701ffffa0580064cf00312ce03c,0xfffed30a032c68031b1e0006d96003fe7cdc0006cf300306c803fff16808f000001bc9200a4a980ff6b6007ead801f395701274301ffe5803ff48e001bc4b00ab9b00f93e9300003e40d99800003527601658401fff670072ee60003426801574201feccc00ffb49e0006a8f20252b003fe7bc007fccc03865701957601ffffe4a90030ace03fddd70007fce01f264501462301ffffe4d2e02c48e03c,0x1d3b199800001ffe55d805e24c065f803e276c0001ffd4a5c054a1c07ff6ec018f26000c99e006590807fffdaf00726d002c468034]]) (by decide +kernel)

private def q93 : List Packet := ([0x46343010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v93 : Ready 0 q93 := playPackets_sound (bs := [[0x3fa5807ff732401635201ff9b00ffea6c042b30e03fd09c007fa94480a3c900fffdc9801cba280ba1280fddc03fc0d16cc000006ae4802e86403fff49e0072cae024d2803fd6e01c8c031b7e00066cf0030a480390600693803fe1b4cc00000cd65c05d60c07fb4f003febf006ace642ea5203f89c00fbef38000c158c86596007fd1e00ff95c01b9ab00b4a100ff0c3d8000797803c0ce0006f2c043249003c,0x15b001aa76000ffe50ca0330a803ffff7d30001c24b80a9cb80f966460000ff4b80664f202708403fca9801ffd4a1005590807df99c0007d3bc3e00001ab4810b39480ff956007ff493501942501ffd8130006b8330000d51a005499007f9a679c00003e8860035b806e850030f2a03fc82c007caddc1c0000068f2642692403fe9fc007ff694021739601ff36b000ca6b8001c6c03698201384201ffffdce0072c700324ea03c,0x7ffff26c802e4c803f11860003fd2e01f236501874501ffec6c007fb4b980bc9900ff156007fd77003495021862701f8d807ffec8a4032a6403fffe4798003579301986301ff5bac000ff37b8006926e032a4603ff67007ff824901478201ffffe64b202f30a03ffe3007fe6c03834701629301fe3660007ff735021326701fea8c00ff678064c7002d12403c,0x1fd6e00fde2ac0003243801835601f0fe007fffe8b800066c52032ea403ffffad58003523701985401f3f6007fff08c0426b0403fff209f0001b12b80bc9280fffe9f6001a1b810b23980ff116007ff846701432601ae6c003fce780007ff652901368501ffd700ff6f8070472030a8403f8b41300000f85070003495301739201f99807ffe68500286e403637001808f8000fd01c003e64d003046e03c,0x3fffcf7800d4a100560d007ffffa34380929a00ffffd3ec0032478019576018aff0003a6de56000006bb0c000fbe5b00006a47202e90a03ffa3600c6d70006468c0330a403ff96d38000fa7d80019cc380a39b00ff9ec01ffc925804d89007fee600fff0af202c65003fc43801feeb00e509405c98c07c321fdc000007fb9f003875021649501f44d60007ff732601795301fe51c00ffe6af202528a03c,0x1fffdc918058a5007ffe97005800003958701238701f91807fb0c03852401765201ffff4758006685003308e03fe76e001fe812a432b0403ffa7c007fe3f003927401546201fffff06ea02ce6403ffff396003473901394801ff5b001fffde01b44a00b1aa00fffdeb007e4e1c0564d007ffffa1b400941a00fffbe60037115ee000006a4700268ae03c,0x1ff09d8006325180003437501485201f29163800007d3dc00712ce032f0c03e1868600003fef1801cb4380bc3180ffe88c00e8b5ec00007284e02ec64034]]) (by decide +kernel)

private def q94 : List Packet := ([0x46443010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v94 : Ready 0 q94 := playPackets_sound (bs := [[0x7e54c00ffe70c802c64803ff94700335f8700001cc1b00a11b00fde01d930eb000003ffbc3190944a80fffcbfc870000068af2030a4e03fff91807da0d405649007ffe4e0dcc00000ce594049a1007c00e001ff21d8003f07204272ca03fb0e003fff297401735401c25b00034be90c00001ff5cc00dd2408498dc07fffc3338001bb12809ca900ffe459e0003e5c01c4b190acb380cecc00793c00ffeb0ce02a52c03c,0x12b803e94bc0001ffc98d4048d5007ffd3807f9b9200bb1200da8c007d1b8003ff91b200a92180ff41c01ffe08dc05225407f91f5c0003fc0b18001c394809c2b80fffc73007e4d6005e60c07ff1e00ffa3dd3800006d1260304a603f93ae0003ffb3ca00ac9900feab4d80000ffef12a02eac803ffffcdca006514c07efec007fa5ec003328701854601fffff0852026eb003c,0xf2392d800003fca7c0064c6e02e52a0301f80061f47fe000003e87803e4cb202d1240300f800737a51800003ffa93400abc100ff35c01ff8b803927801239401ffa700fc7b003eb07202912403e89caee000003e0e2a8c00000cd500861d9407e77006ab803febee001c9ba00c2b900ff6bc01fe1b8180003378601386201f68ec700001fffb21b80c3b280fffd140e0001b41280939a00fffff928701594301fffff26ac02cf0603c,0x1feb1800c82c00607f000d8a5004e1c80651803e7cce000063f7000e8e01b4a980b9c100feb600e9d8019260bb000003582701734201fecfc00ff73c01c121809cb100fa37003ff8e600e15900525cc07e88bc0007ff564021895601ffff25a18000672ec02b12403ffbbe001ff5b803632801286701b61c003dcdc001f55e007068e02528a03e84c00f871800c69b23000006872e026b2403ffffe0a58064e1007c09801826f8000fff2c4802b08603c,0x7a238007cd3e001cb74380000e55d8061d1807ffe20f60003263701623501fe63c00c4dc007fb00e164084a0e4072300f9db6000fa4e00fa41b8094a300ff72d8000ffe90ea030b2603ff8e600c2d4e7000006ea9003250c03feee01ffd0a180588d4066b803ffa37003e68d002eb0803ffffd4e6005cda007fffe770066d2a02b30603fdf4fc0007f92e00e249c0651c807fde01bdd800ff3cb6000648b202b06e03c,0x3c6c03fff674021854701f116007c5bb8001dc3763000003463701659301fe5ae003f61e003e84ae02f24803fdf4b0007df6dc00064a6e024c6803ffffc96500521c807ffeec06d800003637801852301ff01803fd06300064690028d060389c01e1f31b000003fdf803276401695301ff951b0000ff6ec019b2c80a33a80ddf00666e003ff92bb00a9a100fa6bcc0003befc001a0774600000e1da405ce0807fffc34300066cb202c70e03c,0x7f37803ff94a3809c3b00ffff9216000da4dc05498c07e1a4c0007f929c003725601586201f33611f000001a5f00399769800006d2ea032e48034]]) (by decide +kernel)

private def q95 : List Packet := ([0x46543010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v95 : Ready 0 q95 := playPackets_sound (bs := [[0xfff6575b00001b9c300b9ca00f9e12ee00000d9f801dd5a7c00003982501483201ffffef04c03126803ffffc8de404c96007fff5f00fa94300ac3100fff2300d4567b800001c2b01094c300ff9ec01ffce1c084e11407d596001ffde59405c95007cd3007ffed06a02e50803ffce01fe8ac00d64a005588c07df97cd800001ffcd65c05248c07fffc970068ed203124c03c,0x7f186c000ffa12e00064870026ce803ffffc4b000c9a240514e0079d60036ce007d51801c1cb80b1ab80f8d630003ffba1810abc100c30600182be700003fca970006468e02cb2603fff71948c0000191ab80b9aa00dcf0061a65be000003eacb000dd59005098c060b803dcc01fe4b8033284017523019f8e000ee4660001ff1eb000e10c0860d1407ffffca9b80b4c200ffe8f6003c465b600000712ec02a84603ffff600ee3006f0b2032a6803c,0x3f03d8007ff268301578201fe7c6f0000ff38f001c23c8092a400f9af6700003de5c001a60e000cdd8084e54087e1c6001fff97006708e02930603fec601ffd18a005a50807fffc4e6001b91c00b1c280ff1b7001ffdfe003763401947301ffffe48ce024c6803eaf6003e3910f00000d0d4085261407ffffc93b0092ba00fbb9133000003fdcb60003743901629401f55c0182600cc29d7000006c490032a4c03c,0x7ff75b00001e2e00c246001a1ca80bcc180fac10b80000fff06e042652e03ff940700034587ae0000066c8e02e92403ff827800cae1380001aba30093aa00fd347c600000ff846000e1da40514a407eab007fbe07e0000d624805e508075cc00d4b38001fe89f60003835401923401fffe4770003482601378401fe4d6003ffcab990cb2990ffe97b000e24d4e00001c1ca809aba00ffff87f003342801493601ffc96003e39803eb0ec02d24a03c,0x1ffffc9ac00a1a900fffff649301594301ff071be00003e23470000fab2380cb3980ff1cc01ffde61805660806bd8039e6007ff324801736401f75e58000667c00c472980001acb180c12980ff393180000f805800e1a5005590807c25801aaee000dfac00712ac02f30a03fff11df8000687120324a803fd93801ff8300c9d940490d407d9fb7e00001ffdd0980525880669803fffec50a02c68403c,0x1fb9e00ff1e00fb2cc0091c380f9e01d3e7e0000f45801ee7003246801694301ffc4b000ffba4e000686f2026d2e03e106003fff437501536401ff600cc304c00007c13c007d14c084a4e007fcc96000f84f003ead0e02a6ec038ec01960f00030e3c001bef1b600000cdd2404a55806abc00e76f5c00007c19c007ce1c804d5c807fa5600ffed2ae03092603fffef3f000d650c05e60807ffffabc180b94180e456001d6c78000fd2c03e8a5002a6ce03c,0x3f0b18007ff742901692401ffffe70f202a90403ffff36b8003372901574801b33003adcec00018f56000c0459600001a943009bc280cafc0076fc00ffe64d2024f0803fff38865800006f0c6030ea603fe2ce001ffe615c061cd807fb7c03fcc7801c92c00a19300faf006b37000fff048e032b0403eb02ec0000ff4b80724ce03126803fff4c3001f936701437501fcbb001fff918003f0a4802b2c603c,0x1f994e000ff8d180066e8c02c724034be006f9c00face00fba1c00b22b80fffff456201543201ccc03401180007fc2c03394601873201fe871bc0000faf006c06c000de25005d4c807ffffb12a00c3a100fce01e7d800ffec6e04292b003f5f00fa996000ddcc0068f0c0268c40391e0063e38003fc204fc00000d5d0085610c07fd21800fbc4f0003247601859301858b0003de6007ff867901984701ffaf7000ffec4b0030c8e03c,0xc580315438000703c00ddea1f800001c33a80cbc180ed98018f769f000003ffa9bb00c4a100ff21ec001ffe0de405a5e007f9d7003ff921c00b2c100ffc53c001ff0b98003865701846201c5b800e79f7c00007ff9600e1924064ca007f833003ffc1ba80a9b900fffc0ac007d14e405da4807fd1e00fadc03ee930028a6e03fffee8a60326a403fff4b807e1d8c05a54807fc426000e11801ff28b0028cea03c,0x70567e00007e2eefb00000706ac031268038e7001fff84f003236801456301ffffe690a02e92403f62e003ffab3c80c13c80c2cc0074138003eb7460003257301265301fea1803fc43801a14300a31900d1b801f9cf2c00003ffc92400bc1900fffe6b007c9e54049a4c07fffdf2e001a9a480a2b180f88ac003f5e6003735021783601fffe5ac9f000003576801389501ffffe8a4e02af2403c,0x1ea0ab80001b7c039cb001a14480a1bc80fffff645701876201ff375e3c00000ff2b3f0001b1ac80b3ca00ffffa3f00066c8e02cf2803acc01fff968c003326701257601f125580007ff465801438201f295b80006687000cd5801c11c80ac9900ffd7003fd07006ca8e02c48e03ffffd5c98060d9007ff4fe000ff8438006cea602926403ff6e30007e1601f246501427301ff0b00ffe4f2c02f12a03c,0x1f853e000fc72e300003928701839201fe9700ffb9b001b9c810bb2a00ffe7f3000f8f006e528030c6803fe65801ff41b8003258701897401febd803fd2595c00006492e02e6c403fff4fc84e000006a65202c70e03ffff8998003487501287501ffd66003ffcbac00abc200fffff546801867201ffffe86ac0328ca03fff227c47000001992480aba300f4e01ade0f80000ffe6a90028b2e03c,0x1fd23e07000003ec1f000fb4bc00c21b00c8a18001e645c0003e4e430000e5a1c065d8c07e72b700007fa1e00d1e4086259407ffb7003ffe75c000648b003308a03ffff92330000e4a1406518c07fe0c03fe1f801a4a810a29480ffffb5e00c9d640550dc07c4b000e4bb8600001ffdd4e40519c806a7b000f52e2c00006441800336df0001c11b00ac3a00ffa5807d10c580001bb1280ca4180ffffb91a80b1ca00ff9adc001de300360a266000006b12802a8c603c,0x7eb807a8c00c72b0006c90e03246c03f62c00ffe4b803549801296801873c003539f8e000007ff256901957401fffc003a7f001e21800e8f4d80001b4a810a94300c2d801fffaea3b00003956801384201fe34b000ff2ac60007048e02ae4803ffaae00c03e001a41810caa380ffffe6c03754301485201f80c01fffac13809ba100ff5d807fae7800cd96005a14c07ffffaa4480caa100cc9e0018b39380000ffed2a642e93003c,0x7e2e47e00003d52c001cbcee0000d1d6406095807c74c007d18038f6007facb980c31180fb4030003f1b8980003623901973801f1fe007eb6a180001c2bc809a4c00ff7006cb0780003ffcb43809a4a80ffbcf001f5ea60006d12a02b084038ec01f71c003fed0600192c480cc1b00ffffdce00c9a5c049a14066580376d7e00007ff387601847301ff697ac0000ff3d2600067250024d0e03ff92c007f8b4c003984701584301955800fd5600fa0b70000690d203064e03c,0xfd27801fb7807cd6180661d007e20c007ff296801937501f89c01feba18f800003698301562301f35c01ffcb30068ea602b08403efa91600003ffbb4480b44a80fb11800de7801ffe1194065a0c07fffe9601a9a380c39b00ffff90600d1e2406259c07c2d13000064ec00caf5fe000019ba010b21380ff41c01ffec01f534601325401feeb00c3c600189f0035496014392018b600ef30c0007d526b00006eb2802ea8603c,0x1eb0066f34d800003ffb9ca00c13200ff610380007f44f0007269002a70e0377c01865e000f8cb6dc00003695301943201859800ff601ffe5d60060dd807ffffa31400c1b200fffe6601f764801346501f55e007c830064f06024ea60382c01b34c00303e006ce060003382901452301ffff9bc01abc980a43180f82600fff5b803382901964201ffff7b318000670c4032c6403fd72c007bbe0032079800068ca6032e8603c,0xe7af800340c01b2cd7600000ce60084a19006e038003e525b800007abb000ef3c0066d0042f08c03f592ae00003fce0b8001c9a280bac100fffc81380019a3480bb4a80ff527001ffca19c05da5407ed56001f4a73e000072b0042a724038858006fdc00ffeb08e02d24a03fbf00ffef700d8d6006119407fffeae6001bb4c00923180fffff276901438601ff396003ecf803f0ed2026b2c03fffef07202e48c03c]]) (by decide +kernel)

private def q96 : List Packet := ([0x46000110,0x46100110,0x46500110,0x46010110,0x46110110,0x46510110,0x46040110,0x46140110,0x46440110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v96 : Ready 0 q96 := playPackets_sound (bs := [[0x74b807ffe48b00290e4031],[0xef006538f0000ffeace042728c031],[0xffffe59c08565cc0740b000f7e6001ffe54a006109c07fbc00ebe3e0001f3ac30001c19200a31180ffffd8ee000d161c06148c07e3601ffca9801c29200aa4900ffffadc03238601284301f6fdf0001ffd24a005ca54060160036b93f00001f1dc01994300ba2980fffff968701475201fe9700f97e00f9bb28094b180fffff763501524301fffff284e02490a03c,0xfffc2ae0006730e032708031],[0x38b600ffe6e5002cae4031],[0x1faf600fff2cf00272ac031],[0x1fbe600f97007bb7000d8c9c0611c807ffffc13c80924b80ff57dc001febb6003765801934701f7b807ffe86d202f0b203fffe95803625701956201fe95803fd2700690ae02e8a403ffffd0d5c06151c07ffeabf000e18c08560d807f8e0e000fa8c03f2c4a026c4a031b70018a230003ffc32480ab9900fffff0b800e49e0058e1c07fb9e00ffeca52024e9003c,0x1fdcd800fff0e920304ea031],[0x3ffe5600311a380006ae520304ae03cb5800726d4600003ff992480aa4380c6d58001ffde56001bc34809b4900fffff389021486701fff830460000d9c9005490c07e8e01fe183000c99d4064d1407ffaf3c001bd06000dc8e005da5007d31c007fd7e00d25a00551c807fcb007fff268c02d12803ffffcd9e4056090076f00ffffca9380b3c200fffe2fc006ac9002c90603c,0x7fffec87002eac4031],[0x1f95f800edce001924a80a3b280fffe8e01bca280a32980fffff859701263401fdcc01ffd1803987501478301ffff583001b3ac00c22980eb30074e18003116007d08d405498c07fd1c03f5c7000e50980565900738f000ffe8d0e0290ca03e472c000d91600182670003259701249301fc19800688c00ebe360001c2c980b9b100ffffa23003759801643801ffffeb0ce02ca8e03c,0xffd49c003f64f8000664ca032e48031],[0x70a7c001ffd25d805d14c07ffe7b00f949b80a11b80c1ee001cd32b80000ffe8ca043068e03f3806b56e8b000000fed801c26c003683021924701f247e0007ff926701982301fedd803ffb41480c91c00ff1b7001fea300e61d8050dc80607c00f7b73c00007fc8c03589701786401fe97c00ffea48602d28403e22c00fff290a02cf0603761c001e7678000ffe6af20284f003eb807bd38c0000ffe650c032f0a03c,0x7ffc2c03ec47002f064031]]) (by decide +kernel)

private def q97 : List Packet := ([0x46540110,0x46001110,0x46101110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v97 : Ready 0 q97 := playPackets_sound (bs := [[0xfffd0bc600006900642cb0e03ffffd418c8551e007fba3003ffab2180b21180ff463001f3f6007dcd58064c9807f940c0007ff456901274601ffd15801feea6c03084a03fffe376003584301564201b8e00ff4e7e0006b12e03048603ea18037b807d149804d60807e49f780001e5e00fc7938000194a3809ba900fc71e000ffe4f30024c6e03e585f0000fd1c03f28d0030ac803c,0x3d1e00f81fc003529601953601ffd4a60018887380000e4d60048d1807d43007dbe01d10f0003486701427501ffff5de006ea5002526a03ffffd5a6006118c07d2e01ffe19e001aa1c0093c200fffed9801bc1200ba9900fffff475901286301fa43001e3e00c980c0006e8c043284603e5bd180003ff993c0094ac00ffe4b803f26a803084603ffffae006d04e030b2603c,0xffffd209804a4d407fffe35e0003672501526401f2250d38000007eacb60001bab010c21b00dd601b7600f805e300003935401876201f6a4ab00001f2c0f600006526e030846035b3001c56c003ffcba400ab2400ff67e007fe736000dc8e0050d4807dfe01ffef1801a93400b41900cef0067d6003ffb423809ca280fab23c0003ffb2b980cc1900f947003ffba4b00aa4100c9698001aaf9e0000ffe8e06430b2e03c,0x1ffea93000e60d8060e5407fffd700d51e005261807ffff06019aca0092b200fffeb418001c32b80ab4980ffffaa4980c3b180fb386000ff84b001bb2010ab9a00fffee9c006a90e0324a803ffffdf803935701823401896c00317df700001ffcc99c0559c807fffeb98019c3b009b1200fffff278601973501ffffe6cb00326e403c,0x3f4a18007ff5246014952018ef800e78c007ff748021684901ffff589601625401ffff8bf00193b480b3a180f656001fbf78007c9e18061d9407fe6c03fc8b801c19300ac9200fffebe01f378601983501ffffeae7202a70803fff7cc01993b00ac4980fffff423501528401ffffef0ca028a4603ffce330003f0cea03286a03c,0x3ffff674801593201fee7803ef578003627301543201fffff24ea0268ca03b660063d570000cd070007d159c0589d007fffdaf00668b002c70403fd57007ff652701275601ffc83c0077f4c000d1a1c05218c07ff4600ffea9040306a403fffe4d8006cf2a032c4a03ffd38019c6f0003e930c032ec803fee6c007f5c6001ac9c00cbaa00fffe1f70006712c0286e403c,0x7b7807ff09860006852c02e48a03ffffc8d60050e5807ffffa41b809ca900fffe2fc006f2a042c86e034],[0x7e3af000fadc03f28ce02852c031],[0x1fe71800ffea52c02af26031]]) (by decide +kernel)

private def q98 : List Packet := ([0x46501110,0x46011110,0x46111110,0x46511110,0x46041110,0x46141110,0x46441110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v98 : Ready 0 q98 := playPackets_sound (bs := [[0x7ebb00ffe704c02e8c403df807fff0c003594601294501ffffeac70030e6a03fffea5803946321562301fffa4f003286401936201fff73006cb6003867901754301fffd803ffaa4380c33900fffff352401295301bbae000fffe18dc05491807ffffb39c00b49280fffff5c03678301985201ffffe68ce02e6ca03c,0x7fffe46b2030a48031],[0x3ffe8f0068cf002cf06031],[0x7fffe50ce02cf2a031],[0x3b3c03ff9b9480a43980fffff972401456201b3c03fd2e01f965401947201ffffed0b20330ac03ffabb003ef12402c68403ff27801fcf807d9e600515d807dbb007faec03f08ce02c68e03ffffdc8d805a09407ffffb1a380c24b00fffff564801834201ffffe50ae0324e803fff770036fe006f28a02a70403c,0x2d803ffb3c007250c02ce84031],[0xffea600f3e0193b480ca4280fffff569401562401ffff7e00cd5e40548d807ff032c001a32f0003745901473801fea300ffe64ac030e6403ffffd59240589d407c73007ffea6e403268403ffffe095805c9940660c00c10c007f970072c8e02d24a03f1b00ff975601827501f7ad70001ffd21e40498d007cbf007ffed26a02af0803c,0x7fffec4e80330c4031],[0x1ffff932b80a32900fffff452701937201ffffe47120272c403181800600fe0003fd591c05188c07fffc3f600193a400b2cb80fffff529401376201fe626003feee0193b40091ba80f8ff003fff965801386501b5c6000fffd1960060dd007fce01fffc93200aca100c1e6001b51800ff425901934601ffffe50c6032e6403c,0xfff3d9800692b0025086031],[0x1ffffb4ba00bc2a00fffff625801975401ffdaf6001f532701872401fa5807ffee52c032d0803ffffc91a005d16007046003e178007f0f6001aa3380b42980ff6660078ffe0003693801458301eb600f43c007ff695701962701ffff637801639401ffffea0c642864c03e5bf000f837003438901493701ffff618072ae802f0c403c,0x7fffe469002f0a8031]]) (by decide +kernel)

private def q99 : List Packet := ([0x46541110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v99 : Ready 0 q99 := playPackets_sound (bs := [[0x7fdf57000614e003496701529601ffff77b8006690a030d2803feee01e6f0031c9b80006492603290603ebb00fe1d800d4ca405d19407fffead8019b2480993200f869f0003623001d2c03384901456701fffc51b0003376801953701ffffe6a900290a403ffa99800ca30070c6a03286a03ffffd8a5405d50807f82600ffe4d0a02eac8038df8007fff26ec03250603c,0xfff2b3001f493801284501e3e00d4b007ff497601462501ffffe506c02e92a03ff9f9c003023c001aa1c00ca9b00fe300768f8003ffb14c00c2bb00fffff326801824601fffff284a03304803e59803fff348501683401e39c003e28f000cd5801abca00bb2900fcab0036f8065180380c0191cc009b3a80fffff964701952401ffffea65002ac8e03c,0x3ffff284501964201e21800c5d801ffd661c054e1c07fffdd50c054dc807ffffa9bc0093b200ff35c01ffc959c050a540684c00c6c70007ff598701374601ffffe8c4e03286a03fd39e001ffde00c85d158079d6003fff783601579401fffa0e00f9cba80934980fa5600fff06d202f04603ffff2a8e02f06803c,0x1ffffba4280b99280fffff258901986301ffff998064e6c028f0a03b1807a6ec000ffe724e03246803fe57007ff284601862301ffffef2a402926403fffe83803847901895301ffcd3007dc9180619d407fdf7003e57e003269801842701ff23c00f98c007fac2300ba4980fffff465801638701ffffe8f0c028ce603c,0xffffcd49005d90c07fffd94a004d5d007f458019de00fba18109b1480ffe7780389c019a3a80c2c900fffe2e700070c480330e603ffffd4ca00590c807ffe9d6003947801276401ffffd860066a5002ea860399f6000717c00fff2e6c02f0ca03fff6df0019943809a3380fffff253901386501febb00ffeceb202864c03c,0x1fffebe01b14380c9ab00ffffc1bb00933a00fffff9576013982018ee00fffc9e54064c9407d43000c5fc007ff689501926501f7b807faf600de594060d0807ffff923480a99300ffe1e7000f9433809cba80fd47003ffaec03293601352401ffffe6a80428f2c03ff9cfc00332780064a6e02eb0603fffd4ee00064eb002ad0e03c,0x397e00fffc9d2004de5007ffffc3b200ab4900f8930036ce0062b6003268701586701ffffe50ca030ae6034]]) (by decide +kernel)

private def q100 : List Packet := ([0x46003110,0x46103110,0x46303110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v100 : Ready 0 q100 := playPackets_sound (bs := [[0x130c0061fc00fd7aa60000d0ca4054a1c07ffe1e7000fc3b180c3a180d6e01f7e00fff26c8030c8603ffffda4e005891407ffffbb2c00b92400fffe2d58001a19280ba4180ffffaca30093a280fffff83e000d2594059d0c07ffffc31480944b00f82600fff8fc00d89d00661c807ffff1f007268e02c84a0324e007fff2ace02ae6403c,0x7ffff24b00270a8031],[0x7fcafe001eb72b00003453901482901fe3b803ff9cb4009c4b80f90eef80000ffe4cf202f12803f90c60003ffbb4280cb1200fffeaac007128c024c86034b960007ef00f9ec03893401437201feeb00fb830007d1a4c0524c807ffdf807c8dd805924807fffa1803265401485201ff71e003fede01abc980c9a900ffa03001f0f38007cd1e406515807ebf007ffea69002aec603c,0x7fff75806a46c02526a031],[0x1faec03fd9e01aa1b80acb100ffffaf007e54d8065a1407cbf007ff453021478501ff37803ffa1c2809bb280fffff263801672401ffb9c00ff1560068eb002492603443001839c003ffb9cc00aa1b00c5b007e4cb80003ffa1ab809ac900c93801cf59c0003ffb41c80b19480fe326000ff6ae007c9a1c061e4807f90600d0f007ef00d65a005d24c07e53007ffef26c0308e403c,0x7116007ffe650c02728c031]]) (by decide +kernel)

private def q101 : List Packet := ([0x46503110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v101 : Ready 0 q101 := playPackets_sound (bs := [[0x1e1c007011e0003fddf006a86e026c8403fff947801958401f52c01ffe5d4805e4c807e6f007ffe50c60304c603f077000fff1d803928701862301ffffe7248030ce603ffffcd21c05609807ffffac1810c91a80ff996007fde3003239701645201ffffed2604330c803ffffe4ca0048d9007f97e00ffe4a9202eb2603c,0x3ffcf2f0000c90d805094c07ffffc13480ca4100fffe65801f25390173580182e00e07801fea49202850e0350b001a98b0003ff9ba280931a80ffaf807ff398701795401fffa0600dc950060c9007ffffc4a300acb200fba3ae0000fbf7003743021826901ffdf380194600c8d5004a14c07ffa9f001fd7003946501864301fb17001fe4e8c02508a03c,0xe9c38003ffc23480a13b00fffff569401723401ffffe87120304f203ffffd509c05255807ff601fff92a480abb180fffff569701257601817b0003f3b803c77001b9ac00bb2900cddf0006b978003e5f803624801729601fffd7c03384701597601b3e00f2601ff7700c9e5805d24c07fd50d8000ffe48b003270a03e96274f000000ffecf0042c64e03c,0x1c278019ae00d75e001ab140093c980ff2ed60007efec007e58d40564d0060ff8003a2bc001b7c03eac9002684a03ffbb801ffc92c000dd8a4050e4807ffffac9b80a34100cfec006a59c000ffed07202b2ec03ec64d800035460062d3000e591c06548c07fefc03ff92cb809cc100fae01b03800ffef2860330e403e57f000ffe9ee003258901289301fc60de00007ff945021624301fe8c01ffcd3006930c02e68a03c,0xffffd215c054a5807dd18b80001ffde0e4065d2007ffff91b380ca4280fffc77007ce19c05e08c07fea0c003fcd3006e49203308403ffffdd920058a5c07c227c00071998003a38068e72030b2c030a700198f800ffeec8042a8e403e07470000ffe904a024ce803fff20d80066cea02b12803fd8f000ff096007dca6004d9500631c00c6f6180001fc3b60006ec7202b12603c,0xfe9601fe4cb202e6c403e4398c0000fdac0070378003534901528601fffff0ec402ca8403eeb00ffedf00dce5804c914065d6c000f567180001ffcd9e405a09007ffffacc200c31900ff906007ff7526017453018c0c003cd807ff385701539401ffffe847202d08603fffae6007ce56004d94807fb3c03ffb394009ab200c92c007591c000fff30e803072403c,0x7fffee4b2024a8c03ffffdca0c064dc807ffffc39c80922b00ffeb807bf00e7afc0006ca4e02ae48034]]) (by decide +kernel)

private def q102 : List Packet := ([0x46013110,0x46113110,0x46313110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v102 : Ready 0 q102 := playPackets_sound (bs := [[0x7541e0007ff732801365401f666007fb3e00d1da404ca1807fffe8e01929c8094c300dd601ffdfb860001932380cb9280ffffebb8001923180a3c900ff61807ff347021473201ffffe6492032c6803ffffd609c059c9407ff4b80659dc000ca1180564d807f73006cac00ffe8d0a024d060375807faa28c0003843701428501ffffe6cf202924e03c,0x1f97e00ffef06c0312c4031],[0x1da770007fe5f6000c9524064dd8079300edb006c5803ea72402a8c403ffff84c00d966004a0d8078300f3e01c4e00e8367c00006b28642c8a043fbb060003e51c00ff467801896501ffffdf806508a02d08603fff34c01f438021837401ffffeaf12030e6a03066007ffe730c032e8603ffffd5e100611c807ffef4d8003749601782401ffffe4f08028b0603c,0x28b60019beef00003ffe3006b30c024b26031],[0x1c36003977001f3fe007d625c05a4d407ffaf80712b5600003457801492301ffffee65202c90a03019e0007ff482901265801ffff9c03e925002ea6803ecf00ffee6b0032a8c03fffe24c00dd60c05188c07ffff992400ab9900fd1c03fff382501985201ffffe708c02cf0803c7c01e6df2b800000ffeac8042ad2603fffe52d003072a03c,0x146019a600ffec6f202508e031]]) (by decide +kernel)

private def q103 : List Packet := ([0x46513110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v103 : Ready 0 q103 := playPackets_sound (bs := [[0x3fffbdc03462901795301c0f003e8c01ffd096405d66007ffe81803632701795401ffff4ac01a4b9809a2900efb8018c1c003955e00074a3000d4dd806614807ff55f80072b803495801793601ff8fc00cc1801b806000c8d5804e14807ff601cf600f924c0092bb00ffe8758003ef3fc0001924300abc100fffff987021253401ffffcf8072e7002472a03fff22e006ec9003126e03c,0x1ffffca3c00a4b280e46018c270003fcd1a404995007ffffa34c00bc9200ffff4e01a4b400a43900fffff627501895301dff800dbe01ffe494c060e4806f860031253c3000001ffe1e408490e007e2f801fff994380a93980fb7c0357d8007c47007ca52005920c07ffa5b001f964701923401c0600ff066007d09a0060e5807cf3fe630000006c6e003ec8604290e403c,0x52c03443001ffe18e4060a5007ffffcba280caba00ebfffda11c064dd807ff1c16000628bb80003482501956201f6f807ffec6500248ca03ffffcd90084a2580647980031efd300001f5b58007d8a5c05d0d807ffffb9a480bab400fffff486901895401f6bc01f1fe0068c4e02ce4603ffffd894c05618807fffdf803eb26e032c6803c,0xe60260003ff91b480921b80fd6600fffe5d9406499007ffe2f7c000d218084a59007fcf000c232c0007ff247801429601fbee007ffef052030b2403fd2c6001f12470001f726401938201ffff53290156340183f800e1a7c0007f161600019a2c00c9ab00ffffbfc03435801986501ffffe52ec02f30803fd6838001fe1d803326401957201ff4700ff9b003e64b002e8c603c,0xfffdcc01923280abb100ffbcb001f75807e4d6005d25807c0f801ffdc994049d1407ffe63b98000334270196250185b0031dc01ffd950c054e0807fd9ae000ff03d80068a6c0268c403fd9be001c8c03eeb00d522404d5d806a060038d806d46003ab600728d0024c6803fe53007ff865701372401f45e007e80c0066f1202ed1203fff206007d15a4048da407c1b05c00007d5fdc0006c91202691203c,0x1ffffcba300c23100fb9b800fff41fc000d260c05d94c07ffe566003457201743201ffffd560068652030e4c03ffbf70031fe006912e02b2ec03fffed76003347901269701ffffea8f202a8c603f1fb000fffd800c9260065c9407fa10c003fd65e001b4c380c4ba00ffee7803463f0001b4ac00b12b80fffc19c007d214084a61407f9d56000dbe01fec8ea026ca803c,0x7ffb27003eca06424e6c03ffd2c03fca0d4058dd007dbb007ff379601597401ffffeec7202b0e6034]]) (by decide +kernel)

private def q104 : List Packet := ([0x46033110,0x46133110,0x46333110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v104 : Ready 0 q104 := playPackets_sound (bs := [[0x3ffff342701953401ffffed0a602eca603ffffd4a58065e0807ffffc22b80b1c280fc8e1e0000fc5ff0003764801297601f8a6f6f8000007ff9840213526019ec03ef700ff2e23800066d2a030a6403fe11801fe9cf000e4e18049d1807ffffb91c00bac980fffff243901529601c31800d2bc007f81f003649701389201ffffeb12e02728a03c,0x7fffea72e02c724031],[0x1ffff92cc00941a80ca9801b33e000ffee4680284c603ffffd15a005225c07d2f801f1cc01f342801739201ffd8e6001c14a00c93a00fffff523801589201fed3d7b000001ffcd5c084995c07ffffb39400993280ffffb1600dd094061c9007fe9c03ffbc3480c14980ffe09803fce56004de5807f859800ffe70e802506803c,0xe8efc000ffe4e90027084031],[0x7f9b00ffe72d0032a7003ffffd0ca404c9e007fff917000ca4d805a60807fffe0e5c05a14807ffe7b00fa39c00c4a100ff4f7001ddc03fc96600548e007e5670007ff987021842901ffffe925002ad2403fff81e00692f002a92603fffe22b000d0dd80651d407ffaee006bb00dd2540520c807fca600fff249002eb0603c,0x1f9de00ffec6ae02a4e8031]]) (by decide +kernel)

private def q105 : List Packet := ([0x46533110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v105 : Ready 0 q105 := playPackets_sound (bs := [[0x3ccc03ffb43a809b1200ff756007ff605321594801f63e007ffe86b203268e03ffffc9a5c04e11407caf007ff236801643701f026007dd8df00007248e02872403fd76c007ff478901768401ffffecb0603126403f616003ffce019b24809b1380fcbb38000dbe01cab003573021582901fea0b000cb8c007c4f8003469021295301ffffe6c8a02ac8603c,0xe73ef80003e073000d4a1c0625cc07fff5998003973501459301fffbf007d5ca005c95007ff3d43c0001abcc00aa1c00c9378001fffc11b00a3c980fe9c00607f000ffee72a03124a03ffb7c03e46a802e48603fd9e01ccc03d9cf0001ac1b00bb4280fffff745801832601ffeffc00759803783501583401be9800fffd891c06499007f8b600ff46e006e86a02e92403c,0x1fffc2d801a9a48094a280e7a70007ffe4f1203304c03ffffe114c86515807fcf1800fff126a030d240307380065fb000c5db00069a78003346021739801ffc6ec007c45f0000cd8a005ca5407aa7000c1b801f75807de12406099c07ffffacb380ab4a00ffffa49800dc92404c9500720e003c9a7c0001ff26a04250ea03f32c00f3601f483701257601ffffec472032d0a03c,0x3ffeb7b0006cae6026ac403f986c000fff268e02d0a803ffffc9e60054dd807fffca9801bc1c80b9a900fd74cc0003ffa91a0093a980ffe0f001fa16007e1ce40648e007e1ace0001f0f8c001c3a30092c980fffff375801235401ffffe86d0028a6403f35803ff9b3c00b49c00fffff736401674301fffff0a6e0328ca03c,0xfa97000fffd8dd006098c07c17007fff308e03308a03ffffcde6004d18807fffc9a600491e007d59b0007ff676000f9ac380ba9a00fffff289701275601f8872700001ffc2b3000648b00312ce03ba780064ae003ffcaa300932280f8e600ffe8c6a02f0a803e0a18003f080380003497301265301ffffe4b0602c8a403b03001e95560000fff3806f052024d2803c,0x24601a57800f1f801f524601462501f4600cf91c0007ff532701379601f82cc001ffcd224050e0807ffce180071a0c000ce254049d9007ffe81c00fab9c009a9200fd6e00fffd50e0064dd807ffffa1ca80c39900ff5dc003ffbf9c003926801952601ff0b00fff2f0c02ae8603fd8b007fc9b003758901534201b2b003b6f001fb4e0064aec026cea03fdfe01f41766000068c5002ac8403c,0x7fffec03ea90602d2e603f9300fcf78001bba70003967801687401fffb0df0003427901548201ffffe68d202d2a4034]]) (by decide +kernel)

private def q106 : List Packet := ([0x46043110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v106 : Ready 0 q106 := playPackets_sound (bs := [[0xffffdcd2005a4c8067fc00ffe09803382901376401ffff80c01929b80c23a80fffff536701248301ffadb0001ffe5cd885a1e407ffffa9cb00aa3180fffe8f007d88e405ca1407fffc91a0050c9407ffffb0018df58000d64a00649d807ffff9b2c80c99300ebe01837f0003fec601b29c009c4a80ffff01f0c0000648ac030ac603c,0x3ffccd801f396401956201ffffef2d00304ce03fffb9c01f632901573601f8be007ff867901529401ffdf0c006ec3b600003582701942301feb807a1803f2300fc932809ac100fffff862701938401b89800ffdce0064a8e030ea803fafd8de000003ffc49810ca3100ffffa49b009b3a00ffffe0c03392801743501fffff048a02f04803c,0x55801fffc13480942300fffff375601769301ffff325701753401fe2398003e81c00f9acb00a42b00fc0ec003e33803572901589201bfd6000cd5fcbc000007fba2810943980fffff693501843501feab8033918006ea38003236801986501fa86007fff2f04028c6403fffe8f3002c90a03446007ffe68ce02c8a603fffe8a4e02cf0403c,0x7300607f30000cad5800187b5e0000dd18c064d8807ffffa92380ca1b80c24e001ff5c003ffac1a00a34900f86f7580000ffe6b0e0328ea03f6e7c47000000ffeb2e04264e803fffe03c00e25880650c807ff1818007de49806494c07fbdc03ffb11c00c32980fffe3601f4789014786018ee00ffe877000fa99480932400ffff934280c31a80cfd80183cc003fcd300646e8028ea403c,0x7fffed24a0270c803ed9c00ffea300e09900651c807fffd0ce00199430091aa00fffff927501624501832d8000dad38001f746006eb2043128c03fc1ce001feac360003398701475601ffff5e6000c95200498dc07ea3801fffba9b00ba4a80fffd806818034a08c000191bc80a41b80fffe03000f7e01ba9c00a93b00ff20c01ffcde6005249407fde7800f542c0007246c0250c603c,0x7fd09c007d50e4065c9007ffffc1a300c9ba80feb007fa4e00e58dc04e49006abf000ff67e006d0ae03248a03ffffe08dc05e49407fffd1a1c04d09407ffff9b13809ab100fe75800ffed04e0304ac03fede01ae5800fa9bb009a1280fff4b00f3ab8001b12b80ca1b80fff3ee00330f1c0001c12c809cb280dbe01a6f800d6e01fef0a4030ca403c,0x7fe1530006df00d09d406108c062ac00cb1f8001f9b003382e0006b27002cea403fc4f801fe33803863021264301fecfc00ffe84d002cb28034]]) (by decide +kernel)

private def q107 : List Packet := ([0x46143110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v107 : Ready 0 q107 := playPackets_sound (bs := [[0x7ecba380003e416003e6e4c02d24803ffa75800cd030006ea68028b0403ffa4e00cff801b92400ca1b00f90f5c0003aa35c003f0eb202b08c03e14eb0000fb8c2c0003238401587401c56c00393e9c0001ee600ec1bbc000064c7002e90603ffff573f0000da55006158807fffe115c060e580755803fff764801457601bac036158007ff459801758401ffff957801783201fecf00dfe01fee8500312ea03c,0x3fffa34180acb900fffff732901694801ffffed2700270c803e6cbf80003fd43006650a028c6a032fc0181ccc0003fbb68600003749801924701f31c6ac00001fc3003f36006f2c042d2e403ffffdd9200564c807fe7c000cdf1b00007bf00c4c700072b0e03092403ffff2e6c02c68a0335c01fffc49b80c32980fffff847501873201ffffea50802ce8403c,0xfcdcf8001fafc01f389701795601ffffef09202ce9203fff044c001a43b00b9b280fffff783601679401ffffe50ac02b12603fffffd803785401536201f048e600007ff725901649501fffde36000d5ce406520c0688c00fffcca5c05da5406bce003fff943501768301fedd803fc583c00064c8a032ec603fffb73e0006e4c803128603c,0x1ffffa94b00bb1a00f86ce000ffe6c4e032ac803ffffd48e405218c07fbfc03ff9c3380b41a00c03bc0006f789ee000003ffa84190cb9200fffd1b007d255c04965007a700ccb007db92b80001ca1a80a3b100fbac03ffc4e00d0c98060d4807f9a3800faf600fabcc00c3aa00ffbe030001fe84c00cd224061a4807ffffca9400a4a900fffdc798c00006ae8c0330a603c,0x7fff243801352401ffffe50c60330a603e93803ffa9a380ba4300fffff549801593401ffffe8a4e02c52a03ff86c007ff679801654201821800fa1c007ff583901752801f443001fffb23c00a4bb00fffeb7007dd61806250807ffef9803657201736201983003fff659021986701fefd6003fd2700692a042704c03c,0x65803f67001f7f700193a300ac3900dbde001dfb003ffc93280a33900fb3c03ff941a80934200ffff8bf78000e0914051cc807ffff9a2c809a4a80ff87d8007ff754021985601ffff670321524901ffac01f0300e00006ca9202a68c03f3300ffece52030e8603e8fc70000ffe72b002c84603ffffcd19404d89007f9de00ffe8cb20304ac03c,0x3fe5f803ac98006a6d2024a8603fffeec9003086e03ff94c007fadc03538701934201ffffeea4c030c46034]]) (by decide +kernel)

private def q108 : List Packet := ([0x46343110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v108 : Ready 0 q108 := playPackets_sound (bs := [[0x3a235300003eeb00cd65c048e5007caf007ff1dc01aba300a3c980fddaec000306e006963380003974801593801fffff2eca02d0e403fd8067d2c000cc4c0062ea60003627501827301a6f800fffc91a004d14807cb8037c54c0001fea8c00cca1406190807e24b8001812c0038ec01bcc280b39200fa5c03fff876901234901ffec5801a4fc003273901479601fab80300001ff106003526701263401f517d300001ff0492030f2c03c,0xff8b600fb4ac00992a00fe3cb5d800000f88e00d19c085d14807ff3b5c001badae0000d916005948c07ffffabb210aa4980ff446007fd1f800cd65804e190063b803ffa4c300c39900fffff479601942501fc3fb0001ffd64d8064dd007ffffa19480abca00fffff293401643201ffe6601f8a0c0003748601785201ffffe46d002e70c03c,0xec01180003ff9a13809ab200fffff456701748501ffff88e0064f2a02aec803fcaf007ff596801462701f781e0007fb1600dc924060d5007fbeac003fc91c006e50c02aec603ffffce15c049a1007ffeaff000d8a6006509407fe45ee0000ffe46ce02f0c603f4b00ff4b807cd8940614d007ffffb41380ba4a80f5bc00751c00fff0f2c02512a03c,0x56b000e5c9300007b6c00f037700006caf20286ce03ffffc9da005c99007ffff3e01a41a80c9ba00fcf6c0039b18006476003925301984201fffbd600fa41b80b9c900d1ec0067178003ffc1b010cb1a00fffff952701849601f6458007fb94a80abb200e360185bd60000d27801f326701278501ffffed0a402ae6403f780771db0000ceaf8001ddb7f00003625701259301ffffe68d20330ae03c,0xffffc8d9005a60c07ff0ec019f9c003879301786201ffff1dc01aa1480b4a180fffff65380159840192e00d43007ff946701698201fff9a9800f9ba280ac4980fffff975801572301f936007fb3f003f2eac03308403ff8f007ff396801236401bc16000ff5ec01f246801365401fe1c18003e2d803f086e026d24039d7001af95c0003fcc7c0072a9002b24c03c,0x7ffc33c003276801946201ffffe48700328ac03fffe470a02ace803fffe171c000d24d4065948060b803fff5178006472c02c92403ed5c00fd8c03fce514051e4c07cddf0007ff756006648e02b08c03ffffcd19405d60c07df3801ffd716001cba280ca3100fa5c03f73803645801265401fffc9d800c9ce0059608075f00f84f003ead2802a90403c,0x3fffaec03326401643201ffff64e00648e602b06403fff7b807de5580658d407ff9600ffeb30c026b04034]]) (by decide +kernel)

private def q109 : List Packet := ([0x46443110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v109 : Ready 0 q109 := playPackets_sound (bs := [[0x3ffac01fee3803374601289401ffffe926c028f2403fff64580072690030d2403d2b001eb600ffe471203126403ffffed6003629301495301ffffe52ce02b12c0316c01fffbcac00caa400fcf2f3000037f8066ac00ca0dc058d0806d9c00d37ccc00007ff65432167280186af0003aebd80007ccb006a84c02f12a03fd5e78001ff31e003834901264801fffff30e0428e6043c,0x7fff26b001b1cc0092a300fffff649701239401ffe8d6001f354901945201ffff697801539201fffff12ec02c6ea03ffffe59200651d807ffffcba400aa1380fffff789301985201ffc5c00ffec87202e47003f9a76c0000ffe64b002d24a03fdf278001ffd81cc854dd807df0c007c8300700c64292ac03c,0x7ffcac0077180358260172950195e00d17e3530000007876003c4f001acb010a3b480ffe360073300ff593601254301ff1b00e3b007fac2480caa380ff76e007fdbc03485021537901fe87001ffd12580019aca009b4100fffff867201864201ff9300ffe84ea02ce6803fffd79600066c9002ad0603ffffd48e0064c94078b803fff283501984301fe22c00ffeeb0c0324ea03c,0x1ff63e0001ffc90e006091c07fffd5d801c2b010cba400dad801e7d800fff2c6e032d0603ffffce15c04d9480759803720780007ff968301563201ffffe926c02d2a403fffe646c000cd59c054a580666980030f860007ff748901253801ffff34c01bb1c809b4200fffff673501675201d55800d0ce001ffd8e1405508c07ff7e00ffec52e032b0403c,0x1fffe160194a180cc3100fffff842901874301ffffe46f0032d0403e1abc000e9601839e000d9d2406249c07e9601f05c01fee00cca1005d18807fff2300d2b006e6c043270e03ffffd59e0060c9007fffd8b006af1202470c03ffffdcd2005254807ffffca3400a2c180ff46b800634c00ff935601964301ffffe6a5202708c03c,0x1f1803fff1e00ce09c06509807c5462c00007fbac03539701947301ffff5ec01c1aa00c9a100fb8d800d6e018ff003263501657401f1d3001f3bc01b42c80c24980ffc20c001ffcc92005e0d807ffffcb1b80c13b00fffe8e01f397401892401f09d8007df4c007250c02e8a603ffff08c00e194c0595c806e38030608c0001ffce61004a60c07db49e0001f0798006ad120270a803c,0x1ff59c01c51060000d9cc084e59c06b1f000eb3007ff257801384201fffae170003273401497301fffff2906032ea6034]]) (by decide +kernel)

private def q110 : List Packet := ([0x46543110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v110 : Ready 0 q110 := playPackets_sound (bs := [[0x3db600fff71803654901847601ffffee8ac02b08c03fffb918007d1a1404c99007ffffca3a8092b180ff176007f88e00c8d6006251807ffa1800ff359801978201fffe51c003286701796401f229747000001ffd8d0085e0c807fffede019ba4009ca100f8ecf8000ff834701349201ffffe6a4e03248a03fffe68ac030d2a03c,0x3fbc03fff985701598601ffff576901683201eb1c0037ee9c0001ffd4d0085d50807fffff673801947601ffff376501753401ffffe4eb0026eac03fff4e6c600006f08c02af0403fef6bc0007fa5c03973801842601febc01ffd89e004d9c807ffff3601a43810c1a900d916001fffaa4380c94200e03007ffeec46028f2403c,0x7ffccc03ed2500286ca038c3001cfbdc0003ffac94009ca900fffff659201547201ffffe8e5202526803f9913e00003ef530600003549301285301fffa23003758601728401fff953a60000d61e405260c07dd601ffda4e0051ca007ffffa4ba80c3b280fffff479021657801fffa8c03729501549201f5ebdc0001f67e006490a02e4a603c,0x1ddb801ffd10c00652f002725003fffe92500328c403ffffde59405619007ffff9bb200b9c900ff26b001fea5803935801398201f7bf8007ffbff0019aa480b99280ffe67c00dcf006e73002e48c03fe8e01f6e9ec00019c3c80934280ffffc6c03978601968401953003427e00061d8034b18006ace6026f2403ffffd096404966006a2e00381e0066ac00d94c006486c02a50603c,0xf596c000ff1e00d20d4055d0c07fb0c03fcd7007246a0246a803e97c00fffc7803976801569301f244b1b8000007ff958021634801ffffe6a8c0292e603ffffc992004925807fd8c03ffc39300bc1a80fffff675301783201ff8b4c000ff0313c0001a2940093a980fffff257901382401ffffec85002d04803fcef0064d6003e68ce02ea4603c,0x1fff9f00fca9b00b3c280fffff496701937601f06e007c08f0006b04602b30403ffffcca18051a1407ffffbacc00bc2180ff463001feedb60003769021937801ffff265701237501f31f001ffe10e405ca5007186003a89ce00007dfd60019cba00a99200ffdb7001ffb13000d49a004d5d007fffe41c00670b2024ae6032cec001cd09780000ffea85202a4c603c,0x1ffffc12b80c29900fc9d800ff002b0001f675901763801ff6d803a3807ca518065d9007fdb600eb700752d8003452901789501ffffe84b202f12c03fff77003e59e0006850e02d0ae03ff9ab300035bff0001cbc180bab180fe9c03ff9cac00ba4180ffff9ca280b2b900fffcd70072a7002ad0e03ffffd09a0054c9807fad3e000ffe68a0430e8403c,0x4cc03e878032b9c0019a3400c4a280fffff478201378201ffffe4f0a028f2403e81c00ffee48c028ce603ffffca1d406258c07ffffa7c006f29002692a03ffffca0d4058c9407ff0f18007d909c0514d807fffd90dc062518062fe0030bb001fcb3001bab180ac9180fffff654901263901ffffea70c0328ea03c,0x3e6f003e4bf000e249005e0c807ff4260061c6003539601897201ffffcace0006a692026af003ffffd6258064d4807fffef180191ac00944980ffffdb7800c99d40610c807eb4c00784c00caf370000672d00246c803fc2298001ffd8a5405e09007f0a70007ff264501926301f7278007ff986701925401ffff764021724601ffffe870e024c6803c,0x72fc60007ff489201738201ffffe8b1202c92403ffffd5d2005e10807d07007fff308e02f0a803ceb001fffc93400b1ba80fd71c003ffdf3800de254048d9407fff4578003865301967201ffffeca52032a8403ffffe4da00509a007ffff9bca80c9b900fab92e0000fb7a7f00003870321738201f1070018ee00c8bf0006a48c02c50a03c,0x876c000dcce001ffd50e0050a1c07ffc02c001adc03957301956201f20cc001ff2c50032e4803ff8ce00faa3380b1a280fa99800ff6df001f496201946201ff29c00fc2c03f286a0246e803ffffe12540591d407e6601ffc470072eb0026f2a0369830001fef9ac000e61d404c9d407d086001905800cfb78001c22b80a91a00fff9300dabc006e72a02c46803c18066db000ffe92ae02b28603c,0x7f8d6003f3300fc13c809c1380ffff9a3800ce49804de5407f32b0007ff478901759801f1bbf600007faa9800d41cc859d20073cc00e12c007e20fc00070c9202690c03fff9ec01f648501768201f6ec01fffac1200ac3900ffffadc03382601279501fff96ae000c9d64049d0c07fffdccc006ce5002864c03ecab000fd1f4f00003325801634701fee5c00c82c00670ea02526803c,0xffffdca5404d65007c5b007ff51806d0ea0312a603ffffe18e4064d9007cf7066f0000007ee9c006ae60424ca603ffc7600df098001c91c00943380ff1558000f953003538601425301fff88e00d58e006561807c3f801ffd9fc0070ea603128603ffffe516005499c07ffffb9ac00ab4900fffff246901826301ffffef04c02cf0803c,0xfc2d801ffcde60065cd407d07007fff04ca02ae86039c7001ee0dc0003ffc3c810944a80de7801fffa32c00c12b00fffff469501379201fffb00d2b006dfc00d0e14054d0807fffc97e001cb3900b9a900fa9600fffdd4e0059e4807fffd43006930a026f0403ffffdd25405d88c07e1601fadc01ff26b002f30803d3807ffef30a030a8603c,0x7f99b0001ffe11e404d15c07c83007ff396501345201f31800ed38c00065ec00c09801c31a80ac1a00ffbbc01ff4b00d14d805cd8807fffff7006a92c0292a403ffff0fc00e09d404da5007ffffba2c00939c00f9fc54f000003fdc0700072ea0426ca403ffe3007ff396701976301f63e007ff673801968501ffffe4ea802c8e403fffd2e007264e032ac403c,0x1fb3e00f99600fa31c80b23c00fffff658701923601ffffe4af0032e5003ffa50c0032c600672ce0330ea03fff24978000684ac030c6403ffffd1a600655cc07ffff91ba00c33900e9601a48e000e23801f642801795301f90f780007ff496801986501fffe9c03e8a4e024eca03ffffcd65005c99007eab007ffcf8070e6c032e6403c,0x1ff02b001b57003475301794301c5f800ee890600001fe14e003463021483201ffffee86c02d08603fe57007fa366000d0e2405255c07fb7c03ff9c9380cb1380ff936006ad7000dc990060d5007ff307800641ec000e1894054c9007fffb0c00c952406109407faf007ff473601864501f463001fffa49c0091b280e72c006ef803e6a1380003427801872301fea300ffee930024b0603c,0x7ff8c9e000e4ca004e51c07ffffa1ab80b9a280f80f800ed9801cdfd8000c9d24050d6007ffeab803429801523701ffffec90e03284a03fbb98003ffa42810c22900fffff564901926701fffbade000c992005225c07ffff939b00cba180fffff793801583701ff978007fadc03346201875201ffffef2ac0286ca03c]]) (by decide +kernel)

private def q111 : List Packet := ([0x46000210,0x46100210,0x46200210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v111 : Ready 0 q111 := playPackets_sound (bs := [[0xe67c00ffef072024ca803fca9801ff8b803384601372401ffffec033eb001a3cc00abc200ffe78072f9c000d4b006a72c02c52a03f0e28300000d94c0064af8003243901349201fff8817b00003875601468301ffffa2f38000724ec02e72a03ffffe0e580589d007fa9fec0003fc3dce0001b94c00aba100ff8d807ff927801687201fed7803eb6d8003057321457801ffffd8600652e8026ce803c,0x7fff42e0070ce402e6a4031],[0x3fd3e0063dd800373c01923c80994200fffff965701854201fe7b00e7b0074f6003496301694201ffa1e003142c001fe4a8c02d12403fff41809c00001a49300c39a00ff1dbe0007fb596000cc91c060a5007f903003f72d780003749801938401fef700ff9c03e6d2a0312a403fffe5c01f589401268401ff1bbc000ffff6000fcc1300cb9280ffbc6c001ffdb4180003594321658401fe11b8c0000fe19c0033f6006486e030eac03c,0x7fe6c00f8d3003e652e024926031],[0xee5c00fffe4a1c058e5007ff2e00f9ab003e486c024d2a03e508d80003fe16019cab009bb280fffff934501984201fc599d6000007ff682701986501ffffec72042e92a03fff6003fcd7007dcd6406150806f2e00399e8fc00001f2e00e8d9b80001922c80c13980fffc276e00019a2c00bb4a80ff63cb0001fd06e0007ce150054d0806dd803ce3001ff68e003859701956301ffffea64c02730403c,0x7ffff2c900328ca031]]) (by decide +kernel)

private def q112 : List Packet := ([0x46500210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v112 : Ready 0 q112 := playPackets_sound (bs := [[0x1fffdb3b00068ea042852c03ff8b600e96b8001c11a00a43180faff6000ffe4c70032c6a03ffff95b8003368501356201fe1fc00ff0738006486a02eac603ffff4d7000d20dc04a15007fa0f7f000007d1b4330000072870030cae03ffff77803860321697021ffffea930028c7003ffffd0a5c05d8d407ff1fb800665961800003578901785901fe6f0c000ec601ff270e0272a803c,0x3ffebe01f956321426501ffffe3c01c32180abb100f96600fffd08e404d14807d27007ff397401586201fe4b803fd7601ac4a00c49a00fd7c03ffddb800e51c80524c807fffde60806158807fd2af60000fff2a86426e9203fffec51202ae64032c18006a65b80003f8f803f284e02684e03e7cde0003ffc3a190ba4a80ff09e00661b000d1bcc0006ac92026d0e03c,0x3ffff659301584201fe42dc000ffeac500304ea03ffe98e000fb81a10ca3380fffff349201794201b2070003a6d780007c6dc007072c03308c03851c00185f800fff2c500306ca0362c01a9f800e90c0069fac000c91a4051e4807c881c0007e1623c00006692e0326ce03e1fb000fffb60064c7002ae5003fffb78064eca0250a803fd9e01ffcd9c80558c807fa1e00fff06d20264a803c,0x7ebb00fbac03f2c7002ad2e03ffffcd91406560807ffffba1a80b2c900ca1c0069851e00003f486003836901534801f08e64b000001ffdd1a404e59007ffffa11b00b4a180ffffe3549c00003265901253601f6ae007ff5ec01c9a400aa3380e87c0062f56c0000ffee492032a4c03b9c01cfab1e00000fc5f90c00003562801427501af600d92e3c00007dea58001921a80cb2a00f953003fe79dc0006905202ac4e03c,0x1fffd8dc007300a42ad2e03fff244c160000066c50028ec6039b8e0006193000fff250e02508a03ff8ee00fc13380a9a300e48c0060fc253000000ff24e0068e60432ea803fff34c01f236801938201fffff04ce033084030b60068a87c0000fff270a030ac403fff398001ffd5e60050ca007ff503001f398501692301ffff9fe0064c8e02f2ca03ffbdfc0032df8006f0920328d003c,0xe2f7cdc00000ffe46f002e52603fe6f30007fc2f0035479013958018d9f00030ec01ffce09805d88c07ff9c03ffba9480a34380ff4127c0001ffa700c90dc059e1407ce1e001ffd5a00850e5807f9dc5c0003feee01932c00c32280fb7b800fffe0e54065e0c07f949800e4601fe84f202873003e7b00fffe50a006561807efab0007fc21c003837601956301faf807ffec730028cf003c,0x38ce00fffdcd9004d20807dfb801ffc94d8065d5007f805800fa8c03ecb0402c8e403fd8f6001feec86026d04034]]) (by decide +kernel)

private def q113 : List Packet := ([0x46010210,0x46110210,0x46210210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v113 : Ready 0 q113 := playPackets_sound (bs := [[0x3fa370003ffbcc010cc1b80fffff853701326501fe66c00ffe8ec042ed2603e41803eff001ffdd0e004da4807fd4cc0007ff458701863501f6f807ff859401396201f30d8007df3006f0920270ce03fffeb96003965201784201f1691498000007ff654021947801ffdfdc006fbdc000cca5c05524c07ffff92b200bc2100d4b00687aec0000ff9980724b0030c4e03c,0x7fffed27002d2e4031],[0x3f53800fff26d002f12c03ff6b2c0007fd1c03273901476501da3800d59600185ce000de1ff000068730026b2403e5a3000ffbf6006ad2402a6c403cb78007ffe704e024b0603ffffc92180625cc07f94c007ffe52ca0292e603ffffe611805225407fd3b003aac01a13003596021869701fed4600363560006304ae00003538601369401f51807fd9b003342601345201fdcc01ffee7006e0a642b12803c,0x7fffed05202d284031],[0x7eedc00ffeecb00306ea03e536003ffa41280c31900dad801bbe00ffe506e02e86403ffb29bc00000fda0c003264901683501ffc7803e9700c9924059cc8078218003b9fc001ffd4a5805e10c07fa37e000ff29b001b1c480c13180ed5c00626cdc0000c93801b106000e189c0618d007fffd65d804a19007ffffc91b00b3c180ff964c001fe4a7000da0d406495007fffc13006d2ae0292ac03c,0xee02c000fff12ac02708c031]]) (by decide +kernel)

private def q114 : List Packet := ([0x46510210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v114 : Ready 0 q114 := playPackets_sound (bs := [[0x7ffc2c9380000cd2180610d807f9468b80000ffed3040286c403feee4e00003eb1e7700000ce55804a10c07fc23003ffbac30091bb00fdbc03fcd2f8001c19480ba3100fff66c00ed78b000070ac8024f0603fdae003a7b8007cda4804e10807fd2b800ffeaf240308c403fc2fec0007e974c0007da48c04e18807ffdf807cecc000dd8a004d65007c38ec0007f8ce00d21d406594c07ffe926003f30a6032e8403c,0xfcf601fef9803693701439501b7600fffd4601ab1480b22c00fffc730067b00e549005d50807f98300314b001b2e237000003938601278301fe518039ad60007d50dc0661d807d1118001fe93c00c924c05650c07cbe2380001ffd61180565c806df00c4d0830000063fc00e497c00068c4e0328ec03ffffd9ce004e49007f963003ffc14a80b23a80fffff467501567201ff77803fe3b1c0006f12802f2a403c,0x1c0393f6000001f427001f570321478501ffff27600687240286a403fd93801ffd895c04e588071b00ffc7b80001ffd0e58054c9807c2d801fffca9180ba1900fffff847021432501fffeb9d8000dca1006148c060478003fb0076000007ff578901325901fffff26e042cb12036780729b88c00000fc2118000e10e4058d4807c8b801ffca5e0049da007ccdc007ffb83800670d2032e4a03c,0x7fffd560072eac0292e603ffedb800cbdd800192a300c9b200f6700712bab00000ff5b8068d30030ace03fffe0e38003975301358201cde00ff46cf8000704ac02a92403f0e007c4b000e498018037c0003836501546301fee3803ff9b2480a4a980ffff849c003826701976501fff9d8c180000d0e0085e25007fb9e00fffc5cd8000072ec0432ca80304c01ce3800ffea730032a8e03cf807ffe8d2a030f2403c,0x1c9e001eed260000fff28ae02eb0803fc67007fa07e000e414c85ca4c07ffffddc00712c802d12403eae721c00000dfe0194600e249c060d1407d62a380001ffdcda405ca5007fb3878000ff59800f934380c93b00fffcfc00fc93280a93180ffe9700fcbb010a49400fb04fc0003ffca9c009a2b80fffd6fcc000704ec02650a03e09803fff365801649701ffff5d8066c8e02492c03c,0xffffd51e405a08c07fc5f800ff754801456301fffff0b28028a6403ea8c00fd73003ef28c0308c403fe3601fa16007e5d2004d588075dc00f3e01a8c03b3bbf8000072e6a02cb0803ffff32c00d5e240615a407f4e01fff922b0094a300fffff342701375201fffe8600faca300cc2300fffd2f801f894501754201f386007ffa2bd80006a6c80306c403c,0x6f80788ac000fa4eac0003475801238701fe9f001ff7f6003f2c5002924c0355e007fffd8920051d8807e9d09b00000651f000cb348c0000664d002c906034]]) (by decide +kernel)

private def q115 : List Packet := ([0x46020210,0x46120210,0x46220210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v115 : Ready 0 q115 := playPackets_sound (bs := [[0x41c01fffabb003375801265701fffdde00fa3ab00949b00dffe001f9258000ffe724e02870a03b2f800775f60003ff9a438091ba00ffe0fe003f5bcc00019a9480923400ff9158007ff47800d50d805890c065180369de0007ff328401276301ffffee47202c73003ffffce550061d5007d5ec00669f000db235e00001b2cb80b42900fffff264701723601fd9c01ffd8b0066c480250e603c,0xf23c00fb3c03f2ed0030a64031],[0x1ffff992280a1c100d4601cc5927000003ffcc3010b41900ff4ff001ff05803479601734501ff5f7000f9ec03f2cf002a46803026006670f8c00000ffe4eb202b06e03fe1c00fff97803359801435701f68060007dfe01f543801574201f59c01fff71300066af202f28c03fe936001ff1d803753901752401fe1fc00ffeb06c030e8403ffbfc0337e180006f0ac02c68a03e75c00ffe86b2026c9003c,0x1f9e01fbec9800072e8a028f24031],[0xff7e01fef700cdd1805da4c07c0bd8001f2bc01f458601947601ff9300fff0e8602f12403f00180030fd8006edebb00000dd194058d48066af000c2558001ffe499c054e5007f99b003fe55801cc20109ca280ff28f8007ff590321345601ff9a18003fd67180019b2c80ac3100ffea580358b2300001943a009ac900fd6f56f00000337b80077333e00003863701874201ffff469301758201ffff38600670d202e85203c,0x7e54c00f9ec03f249002ace8031]]) (by decide +kernel)

private def q116 : List Packet := ([0x46520210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v116 : Ready 0 q116 := playPackets_sound (bs := [[0xfcaf007c231dcc00000708d202e8b203fccb006afb000c3578001ba9400c31a80ff5438007f92b800d0c9c0661d807fc5b800fb65800ce124061d8807fccc03e071e0003375901762501fee378003fe4780191cb80c94180ff25c01feb3803236901467501ffffecb120252c803607001a356000ffef06c0292a40377c01de86c0003ffab9810cc1b00ff956007ff789201658201f1a6007ffef28a026f2803c,0x1fff99b30000fa34c00acc380fffff452901963201febbbc000fc5cc003f0e9202ae6c03fff3eb001cbb400943b00ff71c01ffd0a6005249807c81bc0007fc4076c00003923801735401fed3ff0000ffaf806ec52026ae403fc73007fe97003567901389601fedf5c000ffc2f001992300bb1a80fffff279401472301fb8c01ffeff9c000706f202912e03fff123980006caf003290c03c,0x7fffe508c02850a03fcb3007e95c007d4a5c05e51807fffdda24055cd807c47007f95dcbf000003947501942301feeb00ffa0e0066cae02cae403ea1803fc8bebc00006e4ac0250e603fade003ffa9a300ba4100fffe3d801f728301827301fea0de0003f6f00dd8e006109c07ec601ffd1803869021924601f87f80068d803fdd8e006509407f88e00ff28e0064eb2028a6e03c,0x247801f5a29c00003fe8e01b1cb80bc9280ffffccc03942801762501fffff0ce602e8c403fff7cc01a3d800dd618051d4807e155300007d7be7e00001c92b80c14a00ffffba1400b23980ffffd2c03375801923401ffffe4c9003072c03fff76e0064f0602e8460342e0077ec00ff9260070ce8026f2403ffffcd1d405659007fddc03fecd2c0006b28e02eb0403c,0x4ab0003fb4e0007ff582701752601badb000310870001fbbc01f768021639801ff20d5c0000ff19c01a4b400bc4b00ff64e007fbfb800d24d4049d5007f6317c00007ff694801289601fe84c00ffe46ac032f0a03fffedd60e00003892301965201f58587d80000076300e3288ee000001b83190a9b810fffe43b000730ec0292ac03fffe57803295401378201d1e00ceb801ffdd52405590c07fa8600ffec4ea032c6803c,0x7ffa600319b8007ca19c06515807ffff3e01b9ca80942980eb57800182e00ff7eb001a41810b42900ff116007fbbe00cdd9005624807dee01fe1fb8003ece5202c8e403f9cf60003ffa9c380942300fccc03ffb33003534021867301ff0b00ffeac480268e403f8243f00000fb67003e712a02a8c403ec78007ffe84ce030f2603ee4c00fd13800fc2bc809c2b00fff50f000c65c0072f04030ac403c,0x1ffeeb00cde5805c95807fffcb1801a93b00c92b00ffe7807fdbc03534701239501ffe6601ff0a4e0330ac034]]) (by decide +kernel)

private def q117 : List Packet := ([0x46040210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v117 : Ready 0 q117 := playPackets_sound (bs := [[0x7ebb9180003ffac3b00cc1b00dcf00738ab0000fa8600fb14a00a2b900ff0738007d57801f765801879401ffffe6a52030ea403fffe723000ca24c0520c807f91df0003fd7b0070d2802e6c403f7c272c00000ffe6c4e02684c03ffffd8066b2e02f28c03fc8527c00007f67007cd2580625cc07e278c0007ff576401856201fed6c00dbe01b019c0003847301756201a21800e5a7730000061d803e870e0312c803c,0x1ffff13801c9b280aa3900c63801d73003ffbcac00942300fffff259401753201ffdae003ff2f006ae9202648a03fd83000ffe4e8a032a840346c01ffd11801f723801958701ffffe904c02eac80372e007ffb6c01a43100ab1900ffffd0c0070e064286ae03f89c00ffed06e03306a03ffffd1e40851d9407fa07003fe7b006d26042ce6403c,0xbb807d66003ffbaa400a49280fc83003feb34780001f873401258301e9c03b56cf00001f7ac01f394801593401ffffe50ec0252a603fff794c001924280ba2980d6ee00184adc0003fd7601c1b480c9c100ff4c070001fd3430001aa4b80b41280dfb801f5fb4e00000dad801adcbe0000c9e60059e5006bb00c02b8001ff93c00c8d200648d807fff8f803f2e8c02d12603023c0018eb2cf000003ffcc2810bab100f943800ffec492032ca403c,0x7946c001fba78006f086026ea4033c7001bfc03ffb14480a43280ffffa9930091a280ffcd807f915c003843701396401ff819c000fffd380072ec043308603546007ff489e0007264e0306a403fdab8003ffd1630003836901563201ff2300fa8c033840217693018b600e8718001e8600dba9f000072c7002d30403fff466000ff7006a4920325060332c019ec6cf800000fcff003758901628501ffffe8e60430f2c03c,0xfffa5807ca614059e0c07fffd71f8001923a809c4a00fdaee000ffee4d2030f2c030c2c001dbc03ffc3b100cb2100fffff532701723601ff5b78003ff5d18001a13c80ac2480fffff852701724601ffffead0402b06403fcc2d8001ffd8d5c050c9807ccb007f9a3800f9ca300cc2280ff7f807fb03003643901647501ffffead2402b2c403c,0x36ac000d1f6b00007fddc0349702179620181f00392d59c00001dc600deb00648b002ae8c03fd99801fe908e0003275801586301fd8aa60000674d8003adc01c9428093a280fd3b003fffa4c003573801587401eaf00310ed4c00001fe59803395401539201f20c01ffe1f18001c9b81094aa00c4130006282e0003ffba1480c13980ffff8a3c003962501837201fc600ff288af00001c4b3809bb100fffff678401538401febb00ff10e006a06842b0e643c,0xf05803e35060003263401943201f204d3c00001ffe1e50049d4c07ff87003ffbc49809cc100ffe93803a3806c47202ac70034]]) (by decide +kernel)

private def q118 : List Packet := ([0x46140210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v118 : Ready 0 q118 := playPackets_sound (bs := [[0x7f2d18003fc0f801b93400ca1280c00e0018b600fff06a8030e4603e1a7c000fffe18dc06151807fffc90b00066ce8024ca803998069088b8000032978007fc4b010b9b280ff14780069fe003a0615800006ec52026a8403eaae003fff254701475601fefc01fffed801ab4c0093b280ffe6460000dfe0196fc003432501963201a8c03fff45ec001cbc200a2c900ff75807ff594601879501f72260007d58b00070c6a0264c803c,0x77923700001fe3ddc700000c8d240654d806a300cbb58c000067fc00c7f801c21a80b19200de7801aed800d76d8001cfcb700003876901928401fffdce56c00003578421763401fffbcf0c0003638401479201ffffc1806ac700308ac03ff88e00d4c1de00001a41b8094a980d9ed8001a9600fe35800d1a600548d807da7801883800caad8d800001acbb00bc3200ff09c003f77933800003248901496801ffffeb806d0b202eca403e2672e00003fc7700692e0426ea803c,0x1ffff949c00c39a00fffff465701964301ffffbaec001cb2400cb1c00fffff348901923801fffd02c0038675015632019966000daeac8e000001ff7700d650c854c9807ffff9b43809cc200ff3d807fdc600de5a005d8a007903000ea251600001ffde12405195c0755803d7319e000007ce4a0f000007268042ca6803ffffca1d405659007d1b007ffe870a024a6803c,0xfffe84c00d18a0060d1807fffc19801abb400c4a100fbc47b00003e062c9800003349501684301ffff29800f9a4480ca3a80f13801e6e38000ffea65202d2ea0395c019ae9780000f9e01f683701597301fcd70be0000073d8031868600006f0d202ae4803f4b00ffe7be003728901574601fffd7c5f80000ca61804d5c807ffffeb0069126024ec603fd15801fe4198003896321769401febbc00ff87d8006c6ae0286ac03c,0x1ebcc007ff96e006c90e032a4c039ec01db258000f5c60018286000e251c05225807ffec13c000e4d9405e49407e68e001ffa56003590321248601d6fe000fffd0a18050a14061c6003f9e856000007ff475901574301ffffead0e03124e03ebafc000fe6b800fcb9b00ab9b00c36b0006ee29e00003ffa99480921b80c74f00066d3000ffec48e0328ea03fcca70007d813000668ae0304c603fae3000fff2ea0432e9003c,0x3fe050e0003687b600006e85002c72803fc3f801ff563000e1cd80561d007ffff91ab00c4a300ff1058007ff736901582601fddf001ff933000ce25005cd0807fffde007dffe0003823501265301fffc2f003fdd8a00595d007fff71803e4b2c032f0c03ffff6300c98dc054d0807ffff9a4280ca1280ffa3c01f7ac01f463901284601ffffee48c02aec403c,0xffffef00cd8a005d65807c62d2600001f36d8007ca5d80549cc061598003bd78007ff947301294301ff03c00ffe473002a724034]]) (by decide +kernel)

private def q119 : List Packet := ([0x46240210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v119 : Ready 0 q119 := playPackets_sound (bs := [[0x3f64fc001feb3803792801387601fe76bdc0000ff460c001c9b380aa1180e4ce0019170038b70019cde000c9d58048e1407ffff92b480cc2300ff27bc001f7ac01f754321482301f04bdc0001ffd60c085cc9807ff55e006f34e5800003524801632401fed46003fbf00f931c80cc3100cc7c00699bb0000e26e001f2278000d261405214c07d27007ffea50802af2403fc8ef8001f2695c0001a44a80b1c900ffc8ef80000ffe92d002846e03c,0x7e0232c0000ffaf8072a7002f24c03fe7b006238031fe00668c042c8b203fff04c01c93a809c2280fffff873901934801ff976003e45fb80003273501698401ff1b00fe3e00fbc9200ca3980e6601a0600ffe52d00270a803fdc298c00007fa4ad8000ce61c06551c07fd5b003f4700fa32b80bca300f5ee0019e277c00003ece40f00000d1d94061e4c07ff1ad430000193ab009b2900c8ec0076c995800003ffacc006af2803306403c,0x7d0c01fffb16001993280a94980fd8b003fd2c6001f294701276301fb36007ef00fdcbec0003e6f2402a86403f01a7c0000fff04ea03084a031eac0018046000ff3df00193a400cbb200ffe90580031aa278000070a680306e403302c001f13fc001a8db300003297801457301fcf807ff5c03ec6ae02e50c03ffffda52005a24c07fdf8b300003e5ec00cc618001a1cb80b3c100ffc9807ff457601627301ffffb8bf80006ca7002ea6803c,0x3ffe552b000072a5002c48603ed46003c98062df000fc64980001a1ac80b11a00fffff743501382401ff480c000fe2e00f9a2c80934380fbf1760000ff228d80006af2802b30803f61b780003ffb41a80c22900fffff342801768501ffffec4f0028f2a03fc78034b806d7803fd8a14065d5007ff1ab800641803839701793601c856000c2b8980001ffe0990059c9007d2cc8600001f1df600064eb0028ae603c,0x2f1800d9402c00007fff36000d189c0624d407c44b0007f26018b38300003348701265401fffe3006f298003762801837601f11c01fff5ee001c3ca00b49900faa7c5e00000ff86cf80000cd9e004de10076fc00cbe0c0c000007ffd7003536701483201aa76000eddc380001ffe4da004e25807f6b30006a660030938007072802ec6803ffb380f80000e1a5c04dd5807fff2ad8003632501976201ff2b430000fe8600fac2300a9ca00ffe9d5800308a4f8000068f2a0328a603c,0x3ffff248501659201ffcc1801b0be000de58085a54807c4ff00071d8039bfc001c49a00943180fbc6c003fe2f801f863401348201fed678000693803095780006aec642e52803e22b000ffeb06c024c86031160061c134c00000fc11800fa32c00cba180fd724e0000ffec47002ed260385807fff0f2c0286e403fffecf803894601427501fef27800355c01f7580670b2032ae603e1777f00000fff06f202e70403c,0x1ffffcc22809aa100f67007fff284c0286e40322e0064e9e0003ffa159800003597021289401ffffe6ae8030ac4034]]) (by decide +kernel)

private def q120 : List Packet := ([0x46440210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v120 : Ready 0 q120 := playPackets_sound (bs := [[0xfef7801fe07f000d925c064c9407fff3eceb00000d51c08490d407e3d801ff6f6003e704a02526803dcc01947c1c000030f18007237c300000e124085d25807fc932e0000fff24b00246ac03ff99b800f5300730ec02e84a03fffdf0c001f258701729301fffff264a02ca8603ed5402c00000fff2c604264b003fdbb006b66003472801732801ff5778003ffa133809cab00d52600183e5c0003fcaf00726b002ad0803c,0xffc1b003894a760000066c52028d2603ff13801fee92c02e86c03fd9fc007fc83003649701793501fecb6003fc67f800192b380b13a80ffffa43900c9b900fc6c03adc01bcdc003249801453801fbac003695b80007ff695801596401ff95e003ff92a480ca9200ff2391b00001fe47dcc0000d5a24058e4807f9a600ff24de00066e9002c64803e961c000ff22e006ce6a03072803ffa8c03a38064d2a03128603c,0x3f51807e3601a13003934601725401fe463000ff23fc001c3ac80cc1900ff2e3001f116007e4de0065c9807ffffc39480ac3b00fffff549701897201f4b368c00001ffd2164048d5c07f994e000fc3f003246501326401ffd4cc006d7803369401748201fedd803f5f00f9cab80b9a100ffff9a9800d651c04991407ffe763b5800003975601672301ff1af000ffed25003052803c,0x7e68e003ffacbc00cc2b00ff01f8007fb67003967801469201ff85b000ff73e006f12c0286ca03ffffda1d406499007faec03ffa9c300bab200f58e0019fcc60000ff32c01b13a80943980dc7007d66003ff9a4280cb9180ffff923a80c23280fff20c00fd5b2c00006d24802b04603ecb80078c16c0000ffece6802b26403ff8f006867000c38c006a86e0248c603ffaaf003bd3f80006ae7002a50803c,0x3d600ffff9c3200b29180fadc03fea00180001b9c480cbb200fffe311c00064eb20286b003fdb3801fe777000e51d4049d1407fb3c03ffa13400a49c00ff5cb001ffe4dd4060dd007ffffa44b80aa3100ff540fdc00001fe302e0003583021972301f7d734c00001ffda0dc065d8c07fe97003ff939c00ca1b80fe2f47000031260078dfec0000dd0e006125807fb803fffe50ea02ce6403c,0x3f9dc01ff2d6c000c919c055a1007fe6c03e3aae0003764901498301fffca430003534801846201ffff1c30019abb00c31180ffc548c0001fe6345300000cd5e005649007dfb801fa43de00006e64c02d30a03bcf001b8cee3800000ff25c01a9c010c9a300de7e001fcc02c00003ffa31c00ac3180f8af6000ff50c01cc2b80bb4a80ff7e00f93b003734601675401ffff1160068e7202c4a803c18072d630000fff286e02a50603c,0xfccb007ff359701376501c8c03818a700001f5d807e515805a50807fc39060000ffee87002cf2403e498007ffe4d0a03124a034]]) (by decide +kernel)

private def q121 : List Packet := ([0x46540210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v121 : Ready 0 q121 := playPackets_sound (bs := [[0x3ffde318001ca2980c21900f8c3800fffc8d9004e58807fdb600ff3198006c5080324a80301e007936fb00000dfe01883800d5924048dd807fffc7f801b9cc00b29180ffff917003283601685301fff06019f918000dd6600609d807f5803109afc00001f76d580006e652032a480306d300019a600ff5eb0003294601382601f28c01fffcc1300cab900fffff850321437021fe3fc00ffe498006d04a02b0e803c,0x1ffe4ec00ca4dc0615d807ffba7c001a4f0c0003743601387501febd803ec300f93cc00c49a00ff35c01f52edb8000066a8c0270a803fffe75c00e55d005e50c07fab3c003ff91c380c2c980fa8c03ffc83003253701482301ffffb28600068af20306ae03233600071b26c0000f927377000003756901492801fcf807fff0492032ca403ffffd94e40491e007fa0e00ff6ae006e72802cb2403c,0xffc5d300035f330001a41a80baa180ff6df001fe23803428701984701f88e007ff576006c86e02728c03fc0bfc0007ff629501564301ffff85290136920187e3000381d8007ff832601438501ff4d7000c77007fa41380c1cb00ff936007fbbae000e4d1c05e25807ffffb92c80cb2b80e6f3000762c00ff23b001bcb180cba900ff34c01ffd61c8065cc807ff5e6000ffee860430a4c03c,0x1fc6c03ff5b00706ec030e6c03ef5803fff329801296801ffffeaf0c03246803ffff8fc00e50e00659d007ff2bf001f40b0003289601927601f64e006edd55800003f0c5c000dfe01b924809b4c00ff6cb001fe45c00e4e180564d806eb00cd7007fa39b00b21900ffffd07003968701398601a0e00f0bc0060b803fe149c05e59007fa3c007ff258601829401f6cb001d7e00c2593c00007269003124803c,0x7fabb000ffd4c01a12c80c4b280f3770006d0fbc0000ff546006b08e02e8a603edf5c000fba87180000e11808514e007ffff9cb900aa3100c170067427e00003adc01b5f6b00003529601572301fe1d803ffa1cb00ca4300ffebd803aaef0001ba1300c32980fffa79800334be0006c4b203126803f6e5f9800003fc2838001931c00baa300ff2bc01ff15c00da25405920807f4e01cf1800fb3a400a4b100ffdfa60006238035ff8980000668d002d26a03c,0xff96b0007ff784021938201ffccb300062bc62c00000de5200591cc07ffea0b000e1098051e4807fd4ee000ffb0f001c9b400b23a80fffff576401258301f5b807fff3048026ae403fdf86001fe77803784901742801f3a46b3c000001db7800d5c59d8000019aa010ba4980c19801dd86bb000003ffc29810c3a900fb1d8001d5e4fd800000fff2c804324ea03fff2da30001c22810b12980f905800ff5e00c73006acf20292ae03c,0xf885e3800003ff934c00b3a400fffd807cf601f289601926401ffffe708403126403fe9601fe1d803724501984201fffac1f0003852601723501f4a6007ff279601462501ffffee652032ea603f89c00ffed30802f30403f3cc00fbfc03fca124064ca007fef3003ffcc33809a9300ff40c01ffd0e0804d90807fffeb3006c4a8032d0403c,0x7fc13006cd0ee00003523901768401ff0b00ff0fe006ac92024d2803fffe4cae030f2a03ffadee000fa1ca80c4aa00ec2b80019a2c003fb9803eea8c028e4a03ffffaac00ca558064d8807ffffa9a3009b4900ff04f001ff56c00c9524065cc807fffcf5c006871202b06403fffc7460006c4f202f06803ff51801f18e007ca5d00611cc07fb5e00ffd3806a6f002ad2403c,0x27c00fffdca500659cc076fc00d9ff0007fa3600cd8a005c90c07ffff94ac00994300f43007ff71e00003feb5e001c943809ba900ffffaf600da14c06594807ff7749f8000066ad002704a03e97160003fdb3801a49300941a80ff3d807ff394021728501ffffe850e03124c03f293000ffee84c03264a032a1c001a2f003fe9ee001b29b80992300fffc65c007308c028e4a03c,0x3fff91bb00c3ca00fffff928401287401ffffe4eac02c50803df806f19c780000323b70001c209f00003457301786201f2f4b0001ea5c003f48f7e0000072650024d2e03fe8f007ff396701586401fff83f7c0003634901863401ffff22ec0003472501962401d1c0330d0e00007ff465901396501fff85b003879401798401f386007ff5d78006b0f202ae4803fe85801b3c03e7806ec8a030a6803c,0xfe91fe0001b47800d7de001bc9810bb4280fffff754021629401f2e3001ffd5a4805d90807fc8030003fe42b0006f04802ace403fffffd803298501973201ffd60b0000ff527001a13380994280fffff247801647201fff9ae00f91bc80a2b180fffff829601865201a7b800c56f0007f9639e00001939b00921b00fc237f00003e4b930000d92240509580693803c64c001a5c030573f800006a46802704803c,0x1ffffba4480b9c300ff33f70001ff5cac000d491c048d9407c69801fe09670000fa1b480c29300ff3698007ff524901437801ffffe712402ed2403fffb4e6c0001b2a010cb3a00fe9e78000ff656006a6f003268403ed73380003f03b000e1e54060e4807ffff9ca810ba1a80ffffe9c03963021945701f7fe70001ffe14e405225807e18f0006eb00cb300668b002684a03c,0x7ff2f007ce15c051e5807ffffb1a810a39b00ffe4bf000d6afc00066a4e03284603ff17007ff746501648201fe20bc000ff46e60006b0920270ce03ff43007ff842601928501fff83c70c00003436021847601c89800c2b8a3000007ff832701349201f5d807f9fd800f9bca80992280ff951380007ff486321832501f583001f3d80737c60003624901683401ffffea86e024e6803c,0xfc88e001fe4be003648301876301ffffeec5202870a03ffb1600e87c006872e03308e03ff0338001ffcd188058d0807ffffba1c00b1c100ffe4bb8003eea4c02b0c603ebf97e00003acc01ff28ca0324a603fff5b806692c030ae403ffe9c007ff374501368201a23003ff9466000fc2a380c39b00ff04c01ff1d0f0000cc91806549807fffe53007064802a52603c,0x49c018c00300003ff9ca010c2b380ff9bc01fed7803946701385201fdf6000cda2ac00007ff239701597601fe08e003fcc67c000670ea026c4a03ffce01ffdcd200648d407ffec0c00d188c06514807fd7c03fca9801992280ba4980ff0a26000624c00fc92c00acc300c63801b0c031bb001f4f800e614084ca5407eee019d7003fc10c006b260432ac603746007ff4be0072c4e02924a03fffcde9780000708ec0286c403c,0xec2f8003ffa3600d4a58065cc807fce01fe81c00fa43280b39900fffff864901749801f5b807eb30061230c0000cdca005209407ffff9b2c00ab4a00ff2e34c0001fe9f001f728901936201f93b001ff9b00e1258059cc807ffc18075e6003743601792301f90ec001fffb21380c23180ffb0b001ff1eab0000d25d805a10c07fffc45801b39810bcb400ffee7803f0f2042852a03c,0x389800c99adb800001fe147000c224c84e12406c300c25501800001f10158000692a042c68a03ff2601ffa43000c91d8065e1407fffda5e001bc11809a2900ffdc58007fde3003327801598301ffff7bb001cb9300a14280ff0b9c001ffd807dda100519c807ca86380001f226c001c233809a4900febb9c0003c9806697c000d6518055cd807ffff923c809c1280ffd7cde00007f96db0003486021635801ffffec46a02e52603c,0xffffe4e1005ca0c07f67007ff9d70019a4a80a31280f3601b94f7e00000ffec8e602692403fd6e01c0600d3070006e47202ec68033560078cc8600003d0c01f798501582401adc030bf001ffa700e141085d90087ff26c003fd4601abca00a42900ff4b80627c00c77c0066d0802c52603fc6be00033b3001f472601536201fffff2a8643065203ffffcd260054dd007fff05803ea86042e68c03c]]) (by decide +kernel)

private def q122 : List Packet := ([0x46001210,0x46101210,0x46201210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v122 : Ready 0 q122 := playPackets_sound (bs := [[0x1fffcf00c8d9004a15007fff3a9f700000cd92005ce5407ffff9b4480c3ca00fffff346701492701ff7700f84a95c00003847901492801ff6f00dad801d98ccc00003284601967201fe57e003fdcdc006a49002f25003fe1730007d5ac007e152406588c07ffffba2c00b3a980ffff98f003289501963201ffff948501268401ffffed12e02508603c,0xf98b8003fea7c007269003286a031],[0xfffee8c00d49900561c807636003497cb00001ffdd6500564c807d9ec9e00001fc6bc001a92380942b00efb801bbe00ffe8ad002d0ae03fffb7806b3803536401279301fec7c00f17006c818003924801862401f974c001ff882c000cd25c06099c0647ce0003ac087800007ff276901897401fe03c00ffe8ac6428aec03fd9e01ffc9da005cda007ffe67c00d219c0609d007fffcbbc006526e024a8c03c,0x7eaae003ff51d7000068d26032ea6031],[0x3fff9c3200aa4100f9a8ddc00003fab95c0000e5610062588071d803fff970321234501fe2b78003fd700dca1806498c07ffff934c00b14280ffffaa3003834701634501fdf807fa7958000e11c804dd4807fe66f8000ff8ec01b29c00caba00fffff593601385201fe9ee003ffb4c200ca9900ffffff3c003492701849201eaf003e76006818031dff180000730ce030a4c03c,0x1f86c007ffeea7002c72a031]]) (by decide +kernel)

private def q123 : List Packet := ([0x46501210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v123 : Ready 0 q123 := playPackets_sound (bs := [[0x239800c881780001acfe000cf1b700006508a03304a03f1afc000ff0ef0003267301859201ffff5b806487202ea6c03ffae01c89800dce22c00006a85202ec8403f87a960000328c01baec003246301865201fff95e00e07801a41c80923380fad39e0000c6670007dc14c858e0807ffffca1c00c19200fffffbc03326901645901f0218007dee01f5489017945019de00e53007f9a3800ce4940565c807dce15b000006f0e00309380069126028b2603c,0x7ffff26e0428ace03fffe93803274601568401f583001f5b9e00071d9c000d88d405a0c8079300fffe83801a1ab00ba4a80ffffc23003379501873401acb0032c6007ff625901752401ffcf5f000638070000cde60064a1407d7601fc9e00673b70000d4e1805d51807fc6fc003ff9abc80a39b00fd1c03fff0b800dd94c0591c807f81f003f13803ee4ac026e84035b807677000ffef2b002b0e803c,0x3fff1b3ec00006f26802eb2403eb83c000ffe12a642f00643fe10e001ffe25d00659c807ff6ec01c92cc0003234701485601ff0b00fb3bc2c00003247501473201ffffb007fa19380c2bb00fbe600fce477c00003946701972601fe51c00ffed09202708c03ff1838001feff00d65d8061e5407ffffa99480ab4200fffff975321745201ffffed30e02728a03c,0x1b9c00c0f6e0001f53800f7a5fc00006c68042cb0403ff829800f60700068ac60312e403ffdb600e456001c2a48094aa00fffde34380001c34a00a4b180f2d6001f79f380000ff1818006af30032cf003fffea138003652801856401fffcaa32e00000cd09c04c95807ffff6dc00648d0024f2a03fed3801ffd909405194807fdd6260000e36019a1c003963501682401fc1807fffb58006ce500272e403e88875800003fc5470006e71202b0c603c,0x3b7bc003ffba2c0092b980ffff96b800e165006258c07f9ae00fffac0191bc80c32100ff7f807fa4e00c8d200625d407fb5e00fff12ec02e4c803e79fc000fd07003874501627401ffff8af8600006af080290c403fff40c01c3cb00ba9b00fff4dac000f3ac006a5260252a603fdcb801fe9cf000d9e4c05a50807ff88cc001e3b800d519c064d1c07fb8e00ffef2ca032ae803c,0x1f810d8000ff458b00019c9380b29a00f9f9c003406c0019fce1c00003834201573201f6d66f00001f8c8980006729002f26a03fd0b700070fb000e606001cb9a80c21a80fb3c03fff768901342901f32c0183b6000ffd3e007124e02ac4603e49c00ff826000f5ecf700000664ec0248ac03e3278003fd7b007ce15004d94807fc3801ffc8300648ea0286a403ffb23800ff0a5b00000706f2030ce403fe466e0001ffd6118065e1007c1be180001c0f0038b046000066a8e02af0803c,0x3ffa1e003a580672ce02ca6e03e908e0003f3ff580003475801947301af3800f7bb180001fb93001f743501953401ffffe691203068a034]]) (by decide +kernel)

private def q124 : List Packet := ([0x46011210,0x46111210,0x46211210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v124 : Ready 0 q124 := playPackets_sound (bs := [[0x6db000c75b0007db619e00001ac9400bc3100d2b007fff78c00cdda004e49c07f9a9800ff9abdc0001a9cb80abc900fffff425801598601ffe700e3601ff2ec642c47003f8142600003fca1a40549a007ffd3807f92b380b41900f0ec0075956700000dfe0184ec003329601897401fef00310263800007ce0c780001ac4a00abb100e5e70006d658003febe01ba4300923180ead8018fe2d0e000000ffbcbe0006f2084252ac03e7c58003fe5cc007264c0306e403c,0x1ffc600ffea692030c46031],[0x1bb0072300ffe4d0e03068a03fcecc007ff942501657301ffff3ef001c31b809a9380f9f78e5800000fd9df3c00003546321462901902e000e9601ffcd5e405d26007ccdc007ffa58068cf002b0c603fe6601ffe48dc0494d807fae01feb06003842601237501fcd807ff427001a94980a9c900ff16c01e6c03fce254064d8807ff5ec01f239501847301ffffe512c026ac803c,0x7eff00ffef0b2024d30031],[0x1ff95c01d9328e00000dc8d806150c07fffc77006c6e802a90403e33e7ac00000fc86b8000d9d6404c96407ffffb9cc00b99200dfd6001e586c0003ffc29480c92180fc137c0003ee582700000d218c06490c07fbfd8001f2fcc001c29b00aa3900fff3e0069700d7b006d12a02eb2603fccdc007fbb7003962501652401bc26000eae30007ede01f642501459301ffff16dc001cb13809ac300ff9748c0001af1800cef0070ac602e6a403c,0x1f9fd800ff1278006a472030d26031]]) (by decide +kernel)

private def q125 : List Packet := ([0x46511210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v125 : Ready 0 q125 := playPackets_sound (bs := [[0x3ecb98000fb3d760000da4a006255807ffffba9480aa1400fffceef00064c920268d003e95e003febe01f387901569201aec03fffea7300328e603ffffd966004dd5807f83dc003ff92b480c2c900fa465700003ffb99480a3b400ec601fed3c00f2a1a3000006a8f002c8e403fc77c007f8b1c003254801937201ffffee512030c6a03fede01f81f18000648f00292a603c,0xfae46600003eeb00d90a006099407fa9bc003ff45801bb2c80a49180ffeb807f838e000d5da004e19007fc73800ffd3806c69002cb0803ff9066000c6a2f7000006c4ae032e4803fd9e01ffe49e0052614066bb000caf00631c00ff935801954201fdde30001ffdab801b11c00c22980c07e001f5a9d80000fc459ae00000d164c05254c0763bc000fffe55e005da1407ffff9b2c80bb4200ff0b18007dc9c006eca04292ac03c,0x40e0075f00dd18019758c0003639401796201ffd207000740d980003356401375401ffffcb8e0000cdd6006560807c7070007ff753901478301c95800eac5f600001ff6300d25d40660d407ffffbb4480baa100ffec5803a7b001b4c3809bc100ffeb2c00e73e001c34b80c13280ff8d807ff952601538201fe6bb000fd602580000cd16005891407ff5b8065f5d600003876501239401fe9f7c000ffeeb1202728e03c,0x7fc96003fc1ce001a2c3809c3a00fffdeec007d89d406588c07cfea380001ffcd52404d49807c4430006c300ca9f0006a92c02b24c03ffffd700d50e40654a007ffe703000e24dc06515807f58f700006df00f4e5b80001ba4480bac180fffe2b25c00006ac6e0270e8036bc01d25e000ffec6b202a85203ffbac032bad80006c9300328e403f604b0000ffea512026e4a03ea300ff6a760007284e02d0e803c,0x3fd46b0001fe58c00dd5a4054d1c0645c00f94d800eea1a3800001b3ca80b4b980ffc043e00007e53801efc03326901687401f34f8007ff0d9c001c21a80bc1280fffdd601f935401473201ffffe4cae0290ca03fc0f000fffbf00e494c05248c07ffffb9c2809c3280ffff8ad800d189404e1c807f82600ffe72500326ce03ffffeb6003742901529301ffff10a60006ec9002b28403c,0x1fbac03fdee01c29b00abb100ffb246c0001fe7be003859301982301fef3c00ffeed0a02ec4803fed3d6c00007fbc3800cd9e40615c806d96003d25ec00019fd800cd3423000006d0e8030d24032fc01ffff432901523401fcb5800651803c9adc0001bc3480931c80ff5c03ff8ff003465801428701ffb6c00ff22fc0019b3c80aa3980fffdb3801bb1a80ca1900fffff392701483201ffffec4b0032a5003c,0xedc3c000ff3bc01cbac00a31380fb8cd1c00003fc27801a4c100ab3900ffc73980007fdf998000d4da00499cc07f9adf00007feea0c00006ac5002468a034]]) (by decide +kernel)

private def q126 : List Packet := ([0x46021210,0x46121210,0x46221210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v126 : Ready 0 q126 := playPackets_sound (bs := [[0x7fffeace0428f1203ffffdd920049e1007fccb003ffcc0190ba2900ffff2d72b000006512c03128603ffaec03e926c024e6c03fffea1ac000d0da005e25407ffffb944809b4100fdbf003ffb21b80b24a80fdee970000393380066a0f76000003892701932701ffffec72a0328ea03fda8c007fd718c0003372901967201fcd807ff4be006cea6432c6043c,0x751807ffeae6c030ac6031],[0x7fffed07202e4d003fff8055800068af0032e4803ffffdd4d8064dc807fffc14c006648a028f2403ffff2e6003829601562401fe67c00eee01fef0c6026b2403fffb2ebc0001a2b400c92280ffffa08f0003564701975301fe543c000ff2a8580006eca802ca6403ffffd261c054e0807a560033f230001fe8f001924380b19280cfbc006e6b8300000fff1280432ac403c,0x7e7be003fe6f00724b002eb0c031],[0x1fdab800ffa518006eb0642f12803e926003fdc781f0000070c6a024b2603e0f51c0000ffee00d0e60048d5807ffa760068b28700000da14c0520c807ffe7db000fb43c80b1ab80ff82c01ff40e003453801784501e3e00c3296c00007fa9600c8da00648dc07fffd06e001b14480c14a80fffff657301853201f0d8b0001feaa6003637501964301ffbf00ff5f9f0001932c80ac1b80fffe700fd8dc0006a69002a86e03c,0x1cb8018e1800ffeb07202e6d0031]]) (by decide +kernel)

private def q127 : List Packet := ([0x46521210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v127 : Ready 0 q127 := playPackets_sound (bs := [[0x3ffff758301538201f6b600627e0039b180066d040272e403ebf3780003ffac3200cc2100ff703c001fe4de180003527601758301fff9b30700003849601683501f853a600007c0eab00006ec9203064e03fc56c007e3b007cde1804e09406a8c00d4b543000006f2b000cae3d80001a9bc80bc9400fcff78000c13006d1f8003649501754301ffffee92c02ed2a03e59803f0db30000c915c0524d807f80b2780000ff40a1e000064ce603308403c,0x1fef3003fdd601c32280bc9180ffffb0e6000c8d2004ca5007ff34c01feca8e026ae403ffffd8d5004e54807f894d8000ffe5072026c4803fe936001fee64c000da4a0048d9007c6e6dbc000006c300d0b700066cae032a6403e24c00fff9300e1c94055a4807f0601fff92ba00924180f82e00fffce1e405d14807ffff932c00994b80c1a6001a5a10d6000000fff08e0426f2c03c,0x7f66c00fc6ef980000d8dc8054dc807f977800ff1cc019b2b80b41180f88e00fffcc95c06520c07ffff9a3400ba1400c28300073823600003ffaa40109cb400d1b007fffca5d806158c074b00e6e8b00007ff326901527401ff8300ffb6f001b94c00abb200c73007fffd89e00551c807ffffa9420091ba00fae4a97000003fede019a1380923a80c92c006500b0000ffe68f002e68c03c,0xb6c01ffc74c007086e0264c803f0b00fffd964c054dc807f8b70007ff759801728501ffbbe003fe6a6001a29480992400ffa3807ff00c003342901946201ff3d80380c01c810c0003362801267301fffff4700c8d200498d007f9aec003f5c9460000362780194870182e00c703580001fb2f80068e7203086a03dce00622cf0000ffe6eb0030c8403edee01c00000e0b0072553b00000e519c050d9407c60fb3c000007cfc00eb2323000006650e02512c03c,0xfffee4c00dd894049a1006a2e003053ff3000001d8c037b67000191a3809a9380ffeee007fa0600ca5a004e61407c5fc37800001ff0ca602c8a403e22cc000ffb47001cc23809a9300ff9c03ffe6c03376501956201c6c034546ac00001aae00ff6034214293018e600ffffc32b80b49b80ff7ca180006476003fdc9a00521d807fffc5b006a87002a4c803fddee001f9ec01f439801837601fe6d80064ae003e46d002d04603c,0x1fccb003ffa34c00c39900ffffe9c03286701538401fff8bb003e724c032c4803e38945800003efb2c000ca158064e1007fff1ef1b00000e4d5805d09407cdacc0007ff732601689201ffffec68042d04a030b300198dd8000ff44600704a8024d0603ff8bb003af8068d3002e47003fe9601fe5f803972801954201ffff85e006ed2a03306a03facc001b18460000ffe87204328ca03c,0xffb4f8001fb7807d9d6005651c07fffccb00692b002528a03f3774ec00000d46019a001c000036389017436018ee00eccf9c00007cacdc0007080642c6e8034]]) (by decide +kernel)

private def q128 : List Packet := ([0x46041210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v128 : Ready 0 q128 := playPackets_sound (bs := [[0x3892d070000039e6007371f80003264901682701feb2b0001ffd8d6406495807fff15a0e00003247801458301f11c01ff32c00ca5e005649c07e9a7b600001907800fc1b8001a2cb009a2b00ff606007ff523401486201fb70037eb001b52b0003c4f001ba2c00c12b00ffefc01f19a4e00006e4d203286403e08e00376f001dc8c003765401469301f0cfe600007ff9600e08d006594c07fffc5f78001b02190c1bb00ffc1807d57006b0ce02aec803c,0x7ffff286e0250ea03ffffdca24048d6007fdb2c003eee6003eb2e042d28e035b807ff8460066c900252ca03ffffd50dc04c99407fffd9e01a9b40093b280f9cfc003ef2ec1800003869701374201fe6cf000ffe690c02b12603e37c580003fe126001ac13009cb280fffcd97b00007cd1e0049e4c07caa5f00007d0fee00019ca300a49300cecc0066e3956000003fdeb00686d20328ec03c,0xeb00ec2c007ff639801453201f19c01fffa94a00a44980fb6398000ffee50802cf2403fc28a300007c3b00648d202ec8a03fff2ecc001f67430145920197b003dcc01fe87803948501634201f4e3e0007ff589601632501aa26000eb7007ff586301576301fe97c00ffe6d0e024f2a0359c01833003ff993a80cc3a00fff1b8007ff925701269501f101c001f157f3800006a7300250ce03c,0xe693c000fff24b002c4b003fca4e0003fe6b007d4d2405d51807ffff923c00933a80ffdebc001ffdcc9004a18c071ce003206007d682c0006a8e042e8ac03336007404c000ff67e0066cf002912a03ffffda150058d4807fc5bb0003fd86019cbb00b9a900fffff763901867501fffffdc01bb24009ba280fffff743901569201ffffe90ec0264e803c,0x1e59c007fb7c03ea692025308039a9800607b82c00000c970061543d800003954601584301ff3db000ff94c01a2cb00b44a00fffffb007d4e5c05d65007ef7801ffdc070006d2ae0270ca03e14e00351807f93b280b2a100fffe77e7c00006906a026ae8035438007921c000f8b600fb92c00c9ab00fe2c6e600000ffe68ac02c4a603d4c01fff4e01f734501743501fffff287002ae4603e5fae0003fd6cc006e91202c69003c,0x7578b0001b5e00fff0e0064ec802c68403ff8c26000d6e01b9ca00b49200ff05c01ff2300da1640525c807fffdc18003ea70019bc480b4ab80dd1801af82300003ffb2a400cb9400ffffc0600d659005520c07cec00e55801f88e007c9d5806509406d6180036a63b800007ebe01f867901364901fffff04e80272e403eb96003fdd630006f26802eb0403ffff1b00c96600561d807fae7800ff1cbe0006512c02e50603c,0x7e14b000ff3c7001934980c22900da7780018c3800ffec48a032ae803ffff01803895701637501ffff5b8072cb002c704034]]) (by decide +kernel)

private def q129 : List Packet := ([0x46141210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v129 : Ready 0 q129 := playPackets_sound (bs := [[0x79e6007ff857901597401c24c003fe325e0001b142809b2a00ffec9c00c9ff380001c21810ab2480ffaf807ff748501983401ffa2c00ffd46b0001a2bc00a4b180fffff859701748501ffe6c00fff380712ce02e68403fe9ec007ff32570136950180b6000c0a98001fc600fc4ab80c31900ff97cc001f909e0007304e03064c03fcb10b00007ff539701895201fffff2a0642f08c03c,0x7ffca7003e4cae032f0a03fd2230007ff486301836201ff6d970000ffe930e024b0e030660068dd0c6000003ffaa1810b1a900c63801c1e95dc0000037ee00797803758021732401f1b29600007ff968021498201ffff7ce006ce7202c50e03fc77007fe46cc0003786021467301fee338003e4be003f30ca0273080370fc0019581980000ffeea50032648038e580065387ec00000fff30e4026ec403fc77c006eac00dc0f00064a6c03064c03c,0x797623800007fa61800d520c0655cc07fff40e003f0c9202648a03bd960007fa7f800e1650049cd006da7000d54e0600001ffdd9640654d007ffe699c000d1e1405e4d407fc130007ff569701435601f2c6007e270067c58003326901635901b2b003a4ff0001f43c01f642901237501f0f5fee000007ff456701862701bdc03357f80007de66798000019ca4009cb380fbb70037cc01f36ac001f725901476301fffff12ce024cea03c,0x3578019c5147000003ff923c80b44a80ffffccc03972801485301ffffe70e80272a803fff9c03b460b000019cc200c49900ffbc3600061d8030398006e65002c4e803ecac00fffdc92004c9d007d94c007ff137001b124809a3280faddc0034b807fb2ba00b42980cd3007fff0c60427092035b807886003ea38c000c94e0050d8807ff91806057000d61d005cd5007fd8c03fd2089c000068ed00290ae03c,0x1d894300007ff9374016573018370038bf001ffcdd200589d007fa8c03fc2c6001934b80993a80ffffc11800d1a2404e49407cf8b33000007c17006e6b2024e7003fd11801ff50f000e495c05e09007fc7600ffecb2e0312ea03fff7778006e65002f26403e90f4c0000ffa078000d658804d50807ffffac1300ab4200fe6c03fcde18001f437501267401f7b55c00018c70037c0c5800006b0ec030ca403c,0x2a6000658f4e00003ad3001d1d29c00003875901398501ffffeacf202870c03fd8601ffe4d5804a4d807e3601dbc03fcd30072ec802e6c803ff927003b478006a64e02f2c803f59803ff4e01f564801723501f0b3001fe0fe003ea47002724a03fff1790c0001bc2a00c3a100ff603e0007ff9357014752019fb0039d2b1800007fe04c003976401542301fff0ec0070f48d8000034876018673019de00f92158000ff91806e69202cb2e03c,0xff83f0007ffe2e000d51e0061158060898003604c0019ec03f30ae032ca603e8d803ebb00fb21400944b00ffc7e007c0fbf00006d06042f286034]]) (by decide +kernel)

private def q130 : List Packet := ([0x46241210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v130 : Ready 0 q130 := playPackets_sound (bs := [[0x3f156007b3803fd1a6005d20807ffff55801a93c00c3aa00fffe5e831800001c23980b13980fc4ec003fffcfb8000cdda005ca5007ffdb380069698003728501579301f2c960007ff375601583201f546007ffe8c6a02e8c603fcaf007ff398401568401ff4700ffed12a02b06803fff039800668b20284b2031cc019d2d2c00003e1be6e00003586301798201ffffa86006c46802e48603c,0x3fff9f06000d895c0590d407fa2f003ffab1380993a00ffcf807f9ffb0003352601293501f00dc001ffe6b0064f2a02cf0803ffff3de003493501378401f666007ff0d8b0001ab1400c3cb00fffb6007ff384601297301feef803f4a8e0003e8ace0304ea03ffffca60c059d0807fe6c03fdd06001cb3a80bb4200ff22b8007c96003dc7600064b1202e86c0353d8006eb00ffe6c80428ac603c,0xffffc91e40550a007faec03ee7c00f9cc380b21280fffad80373996c00001baca00bb2900e5380196c3c0003ffa3ab00cc2300ffff833800c9d9405a25007fa49800ffeac8e03086a03e27c00fff0be003397601578401fee36003c198006b4b70000cdd5006508c07df7ee0001fecd3000cc9d804d60807ffff9e01bb2980ba9900fffff678501768401ffffe64ec0312a603c,0x1ffffb3c980abb100d7de001e70a780000fd3801dfff60000dce14055a4807ffffbc9b0092b180fffff928701368201fc1807cc7801fee4b0032e5003ffd7f0007ff856701923601fffff308c026c8403fe1c00e4f0dc00007fc8c03435601542601ff10df80003fd94c00652ec02b26803ffffd521c04a19007f3601ff35f8003782601578401fe04c00ffea6c80292e403c,0x3fe9a60007ff597601945201f6258007fffd80708520250e603ffbd600cd1c00686ea024d0603fda7e001f642fac00001a39280a32980ffd9c01fe7b00d099c06549807b38030698007ff867501794301a9938000eb5e001ffd4c9c0525cc07fb970300003e3f1b0000f0601c3c810c3a300ff7ac01ffe24d804d91407fffe8e01ab9c80c99400fffff765901427501fe6ac00ffe8eca026c8403c,0x1c5b0074b00f4c60c00006a86e02b08603d3807df803e18860003359701384201fff95f78000007ee93f000066ea8420a6843fea26001fe84e003875021968501fed3c00fff0e7202e6c803f58d8003fc49801cc3b0003983501592401cf600ffff91b480bc9200fce54a600000ff41c01a42c80cab400d8b007fffd0d8086609007fb7b800faae00f9bcc00c24980d760184b003e16ea600003932801573201feabf000ffec72802b04803c,0x3f25ac001fec13000cdd94058d1407fa5c03fe52f60001b2cc00b39280fffff639501278501d6e00fff6e98003a3806e51202ea84034]]) (by decide +kernel)

private def q131 : List Packet := ([0x46441210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v131 : Ready 0 q131 := playPackets_sound (bs := [[0x7fe0cc000ffcf806924c02c90403fcaf007ff7936012354019ec03fff5460066b3002e8ac03fc70e001fda2c001c31b80923980ff083001feeb00dce1006118c07ffffcab400c24900ffe573000c3cb000686f002d04603ffffe414c855e0807fa7730003ffb3ca00934a00fffff327401694201fe056003ecfac000d9d0c06150c067b00f69e001f5d8066b2c02b12803c,0x1ffffb12280b2c100fff15c00f9c2b80bca280ffffe6c03426901324901ff20c00c4700798e60003862501395401ff2b803ea7589800003729401874201c1600de286ee000001ffdd58085e4d407c1630007ff368701647501f99807ffecbc001b3aa00a3c980ffa8e007ff853901483201f2eff0001ffdc92004dd5007ff023c00181fc003782601369401ffffee69202493003c,0xe93803fff347601573401fed46003e9be003e84ca032e4803ff7380180f003fe0a50055a4c07fff67001853dc0003245801459701ffff16c01acc190b9c280fffe777b8000194c380bb1a00ff85807ff764021387601ff3d38003febe01a11c00abc200ff8df8007ff764801537601f8552d800007f71db600001b9ac00b49c00fffff752801389501fb66007f836f0003e4f2a024ac803c,0x7f780651803fd9e1005d60807e414ae00001ffda548051d4807ffffa9ca00aa4180fffa1803eeb2c026a4803f6d803ffac2480a99400ffe7807ff823901563401ffffea8500326e803e016003ffe9f003627901273501ff56c00fcf600fb49200ac9900fffff762501876301fff4e003ffab2400a93200cc7801e39f8000ffea68e02e4c803c,0x1fffebe01bb4200b12a00ffffe4f00394870197620190600cf7c0068bc00e7cd2e00001cb81909cb280d1ec007ab8f5800003ffa29b00a29900ffffbc1480c9bc00fffff534021569301ffffe930a032c4603fff5b800c7acc0006930c028ec603fde9660001fa18e0007d88e40589cc07fd3801a5c03fc2fec0006e6ac02f28a03e8823700000ffeac92026f2a03fff095b80006d270030e6a03c,0xff9f801ff045180003254701523601fffff2b0042cf0a03ea300fa343c0003328901649501fe04b000ffadc01b2c480a39900fffff487601843601f433c001ffcd5d80625cc07ffffc99400cbc200fec26fe00000d86019d9800e589c04d58806cb60036f8077dc00d3b29c00007048c028ec403f9300fe6c0320cb1f000001c2b200bc1180fdbd7e0000ffe4e86032ac403ff666001fd15980006a7080286a403c,0xfff647001f936801584201971800ec5801fb1807ce59c04dd1807e1dd60001fe2b78003456701294601f8438007ff04ce0006a6f002c64a034]]) (by decide +kernel)

private def q132 : List Packet := ([0x46541210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v132 : Ready 0 q132 := playPackets_sound (bs := [[0x3fffda7003246901467801ffd700fb7c03eea6c030ca403e1f9e0c00000fa6381600000cd14084ca5c07f90030003be7001bfb5bc00003856901379801fa143de000007ff346701786201fe60f000ffef83e00000e192405508c07ffffa1bb00cc1b00d27801ffcf00cdd2005a5d007dfe01ffd8f2f000072c700304ce03fca9801f79e007c98e4058a5007fd43003fd03801ab0190a49900fffcd12c0006ae52026a5203c,0x2ee01ea600fff0f2802e4c803ffffe0e500624d007fffc29c00686d2032ae803fffe7b00d90a405259407e9ee001ff5f00d4da00651c807ff4b7c00183cc003893601279301fffc83003427301548201fffff26a042469003ffffce520061e5407ffffb3a010b41810fadc03fff526901586301fffb00ffe6c900264ea03c,0x1ffe51f000fca9400bcb100ff31e0067fc00f63c87800001a9a380931b80fffa700c999e0001b2c380c92980ffcde007ff532601269401f936007f2f00686d97c00000d48e4064c9c07fffd65801a31b80bc3180ffff823800c91e004dd60061d803ecec001ffcd658061d5807ff05f300019730f80000e09d405d94c07f82e00ffe50e6032ae403fd57007fbf007cca18060e5007ff1e00fff2eca02a52603c,0x7eb807ffeace802ae4603e95e003ffcee00cdd94060dd007fffcb6b80003978401256301aaf0033b34600007f8bd800e118085c92007ffffa93c00a31400fffff437901239501ffff79a30001a11c80ac4b00fd097380000ffebc01c9c010c4a380ffe8c01fedb3000c8de004d1d407f9ec03fbd78003ef0ca024ca803ff8ce00d5bee0001942b80cb1a80ffffec001f64fb80006eb0402f08403c,0x11d7000dcf801a5c0345230001ba34009ba100fffddf006b0f2024b0c03fcd2bc0007d95b0007cd49c04e55007f8a7e000ffb6c01c3ab00a9c200fda7003fe81f0007d1ca405a5d007fb9e00fb4f003e6528032e8603fff2abb0001ac3b00a49280ff4eb001ffad803738021389601fe79fc000ff9ec019b3c00a41280ff8ef001ffe08d405208c075d58003accc001ffef00e521804e15807c6ec007fff12ca030ca603c,0xffff50c00d92140625c807fbc3f700003fce1801c49200c9b100ffed6b000d07006ac4e0312ca03fd1b007fb03003583601837501be7003fc09b00001f32c01993280b9c200fd5600ff9ac70001bc9a809ab200fffe63c0070c8e02c46803ea1803ff927003643901325701ffffd38070a4c02e72a03d718006790580003ed76003849601875201f6098007f848c003436801283401ffffe86ea02f28a03c,0xfd3001a7ff0003ffb91c00a3b180fffd2bc007d4a60065d9007e04dc0007ff798201578201ffff9bc01bab180ca1900fa0bd8000fd31cc0003684901735401ff3fb000e41300072eeb0000da09005a50807f85c0e0000ff7d300193b480cc3200ff4a42c0001fef9803842501729301f85807d96700075b01c0000e24d00521cc07cbbc007ff398701895201fbe297800007d3af00072e70026f2a03ffb5b0037c59800072a6802d2e603c,0x1ffffcb3a00c33900ffff8d3003924801654301ffffed7001a9b380a1b380fffe6b007d94a004a4d007ffffbb1c0092c200ff456007fccc03796501259401cbcc003b04cb00001b866000e47801ba448091aa00f7ff0007f885c003678901742801ff7700c130060f9c000c91d806491407c6d2ec00006ab803fa7001b39200ab3900fffc0d2b00006ae500330ea03b1807d8c8c0000ffe92ec0304c803c,0x1f2f007606003b7ef00019bcb00c94180fffed34e00019c9300a12980ff71c01d0de000da1d404d59007ffffa1b400b1ac00fe5e00fffe509c05ce1407dbe01ffee4c006f0c402f0a403ffffd0e5405ca4c07c77c007ff695801354601fff9016000fa39400b29380ffff0c00fba3480c93400fffff469501483501ffffe8cb002c4ae03c,0x32601ae79bc00003fc81801a49280bcb200f97e8f0000393260007f0f2300000dd2580619cc07f88e00ffadc01bb2280a44980fffff746501752401fee5c00ffeb26c024b2803fff6be6c0001993380abb180fffe4601f738201875201f9ec01ff2300f9cc3809c9200ff07800f9b0cf80000de09405a4c80627e003ff92a400a31c00fbfc03fff435901674301ffffeec7203048603c,0x1f53007fdc1c003e6aec02cea803e03e003ffd02c003946801543701ffffe872a02e6a403fc167c0007ff756401683201c23003ffff306802f26403fff906000fab4a00bb1180fb3c006e28c000ffeac80428ec60395c01921cec00003e3f98003683901935601ffffee4c602a8e403feb418001ab5800d8bff0000724a602ae8603f4b00f9876d80000e49d00558d007deb007ffece4a02eb2403c,0xe44c00194dfafc000003fc5b006a680430af203feb3007ca6af3000006f30a02ea4803ffff1b00d5a4c06608c07fec4c003ea5c30000f931a00a94180ff7cc01f09c00333d98000673080248a603fd54c007f8af6000e1ce404e11407cdee001ffc638019bac0091c380fffff352801349701fff87600fbb2c00b24b80fb9f003fff473901725401fe9b001f06e007fc92c00cc1280fff8b803f0c5203128c03c,0xee13000ffeae6c030a4603ff45801ffd8d2005a09407ffff9a3400a4bb00ff4bd8007ff946201835201fff2601c266ac00003984701986501f156007f88e00fbaa400bac200fd26001fffbb2400ca2b00ffffa5c03762501697201fe70c00ff116006653002eca403fff32d5f00001924280ca4100ffb61980007fe2db700003958021538201ffbeb000fff08ac026b2803c,0x1ffed12fc0000d0dd406254807c5f000f44f0007d707e0001cc1280a33900fbc730003fcfd45800003567901728301fffa97800fc22c80cc3980e69b8001b36e000f83f800fb4c280a3c100fffff852601248501fff8b4c003928501347501ffff386006e52a0272a803f24ce3800003e92970000da09c05509c07c8a98fc000007ff358701738201f1398007e08e980001bb2400cbc300ff2fc01d1c0304fe0006924a02f04a03c,0x1fff2300fc11c809b2380ffffa67800e611804c9d007ffff17c006d2a042ac7203fe68f0007ff748901793801ffffec72a0304c803ffee6e000fa32c80c12480f9ee4c0003e20f8003906321382901fec300ff2e00fb39200c21180ffb1807ff682501486201f0038007ff243901493201ffccb6001f369401598301ffb6e00332c01fea72e0252ac03c,0x1fb67003e23803ee8b2026a9003fd42e001ffd261c05164807fff55803683021745801bbdc003460c001f57df700001ca9b00993a80f93d1c0003ffba3480ba3100f8e30006e3803ff9c2480b41180fffff639401946301fb1807febf6000e5d5805651807dbf801f0e914e000006c5120268c403f3b803fff597801287401fe165c000f2601921b0003743801984601fe5ec00ff4bfe00068e4a02b2e603c,0x7fabc00ffe8a6c02712403fe6b007ff562801473501fff24780003ffe18019bc480ac3a00fccc03ffb2070003647801253601f39ac300001feff00d24d806610c07f805800ff7eb8000d0c9406118c076ae0034598007f2c78001bc3280a43980ffe8f001f79ff0001aa1810bcaa00ff2fc01fb71f0001823190bc2180ff2b7fc0001ff8418003389201695201fe10b000ff8ef00192b400944b00ff4be007f759b00006d2ae030a6c03c,0x7fa1e003fec601b39c80c11b00fffe1fb000686ea032d0603fe18c007ffec03537801645201ffff1bb001b9a010bcc300fffff957801264801feabeb0000f959c003eb04802a64803fdee0185b003a1d180006e8d2026a8c0330b001fffff600cdd1805cd1407ff9c03ff9cab00c23a80fa61800f965cb600000d592004a59c07d43a60001ffe11d805e0d807fffccb00726b00330a803c]]) (by decide +kernel)

private def q133 : List Packet := ([0x46002210,0x46102210,0x46202210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v133 : Ready 0 q133 := playPackets_sound (bs := [[0x1ff5b580072c7002648c03fc77c007fe6f003842501437201ffffe692a030e4a03fff8304700001a194009cc300ffddf001fed7803942501672301fdf580065cf8003aee007052a02f2a803fe45cf00000fc2c03e50ea02ae4603fd7601fc5c01f750321675801fed8c30000f81ec00350c01b94980b43900ffd0c01ff796003629401753401f67bac0001ffd9e54061d9007fffc21b0006e6c802d08603c,0x7ffffd38007087202b124031],[0x3cad98000ff460c0019a3c80b1b900fcb37580000c5b0065dbe0003654021942301fffff26a802e4a603fda5e001febc01f532901894301f21f8006b8b000e253ec00007290e02912403fe6601ffd261c060e5007fffe30c0066f0a0284e603eabab56000003ff1803950321932601ea3003677af7000001ffe5cd084d49807f9de00ff78d8006f28c032a8403f4b00ff700c001f347801729401ff3fc00fff2a68026e4803c,0xfec358001f27380070c6e028e6a031],[0x1e6b007fbf0072c6dc0000e61d005a49007fffcef006e92c0268ec03ffffd9e6005d26007fd6e00fa5c03f0a6802d12403ffffe591c059cd007fdb600f670079b00dce5805921407ffff91bb00949a00fffff567801357601ff5f00ff07b8006926a026b2803ffff6a7c000d48e406521806c9f000c2907600001ffd1d8c055cc807e4368600001f5d1b800064b0c032c4a03c,0x74a6007ffeaf3003046c031]]) (by decide +kernel)

private def q134 : List Packet := ([0x46502210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v134 : Ready 0 q134 := playPackets_sound (bs := [[0x3ffdf36f800019a3c00a34980ffaac01ffe091406589007fb0ac003ff9bcc00942a00fff13803846006f0c043084e03ffffabc00d0da404c9a4074b00edd94600001ffde608064e0807e4601ff6598003783601346501c9b003e995b6000007d6e01f978301598201ffffeea5202a4e803fcb803fff973401365201fe23803f0b00fa9c380cac100d1b801bd958000ffec6e802e6c803c,0x7ac46b00001f674c00183b1909c2810fcc438000ffa7600648720304ea03e31c00ff082700019b9200cab100ffbee007ff386901983501984300039ac01a1e00cfd5980001b22c80943a80fa5c03fff657021927801ffa5c00fe8600fca9c00bb1200ff665c001fd0c01f645701826501f61807ff65ecc0001a93180bb2900ce3c0071678003f9b00fc391809ab900ffc9806bd8031a6006872a032ec40301c30001fe9800ffea8d0030cae03c,0x135800e03c007ff574021253401ffffe68d20308e603ffffcda408615a407ffffc32b80ba9300fffff754301592301ff6300ff16c01bca180cc2100dbf8018b3f9b00000320f001cf5f8000ce1d804da5007fffc8b801a31c80bc9a80ffffcb7003397801793601ffffe64ae02a8ec03f77803fede01abc010ba3180fa5c03fd598cc00006af08032a6403c,0x1fffc88e001ac9200ba9180fffcfcedbc0000072c06428ac04325c01b34cc0003fed56001caa300b1ba00fd22f3c00003e6331c0000d6240860d5007ffffc12b00b4a180c5b007f9ae00fcb4200c4ba00fffff249701654701ff6300fee06000dfe019a9380c9aa00ff49160007f5b007dd5a404e59407ffff86c00726ec032e4603f9f00ffeccc00d8924060d0807f9f16000ff49e00664d2026f0a03c,0x1ce9ae000192b800dbb006d24a0308a603ffffd4d1c055c9007d48fa7b0000007c2c6001b3c810a9c100f902e13800000f17007372d80003283701548601fffa4e00fab1480bac200ffe058000ff0fe006a8ce026f2a03fffe4b803764901375401ff9780382c01886e000d4da0061d5007f2f007ff19c01cb1810c2b180ffdb0e0007f9ffc003653701259601ffff81700191b400c29b00d3af0006e0a70000ffeb30802a70803c,0x3fffd606000c99200618d007ffff923a80b44900dc9801c5527b000003ff9ab380a2c300ff4758007fb07c003963021253801fffb1fcc0003982501369401fffbe1800fca1b00c49280fffff347601873401fffff28ce030a8e03e4b40c0000ffe780648f003264803ffffc921c05d21407ffb4960006caf003285003fffeea4802eb0403c,0xfe2d58001ffd099c06115c07fc7600fc9be000fa3ac00cb2a00fffff689701872601b47800f7a3de00001cf6c003013b80006c8b2024e72034]]) (by decide +kernel)

private def q135 : List Packet := ([0x46012210,0x46112210,0x46212210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v135 : Ready 0 q135 := playPackets_sound (bs := [[0x9dc01e046fc00003f16411800003934701895301ffd700ffb780686f00286ac03fde7801fe7bdc000d25a00655d007f61e001ffe109405950c07c2e6e000188e00cbd801b39c00c2a100ff19c01849c003ed120430ce603f05803ffcae00d0d8804dd0807fd8c03e9fe003ec4f202eb2803fd35c60001ffe515c04c9d006df00cb9ef00007f9ec03935601645301cf600f6b2c0007e1601f952801439201ff9300ffaf8d800072eb00250a603c,0x7fffe8d2e02eac4031],[0x3fa3807f8b600e4e1c05d5180683803898c3800006e83000ccecf00006c84e032a4c03fffff7bc000d5d2005949007f807f7000006e3803599e580000664ae030aec03fffe09803928701289301ffff94c01c9a38092c180fc7600ffe71e003685901934701c4e00ffe6b803564801492601ffffe4cf0030b2c035178007ffc7e00726d002f28403ff1f007ff259801683201f11c01f0a7001fea528032e8603c,0x1f8f9800ffa58070492026f0a031],[0x1ffea66cb800003629801538201ffffe4b0c028ec603fe6b007cd76001f756901287601ff6f00ffb18068c4e02e50c03f02e003e70c00ff478601392401fffaf600e9fc006f06802f24803fff5258007ce5e004a5d007fff84c00e1098064a0c07ea1801fff7e01c29380b92280ff5e6c001ffdd8c086116407f55f8001ffdd25805c8d807f9de00fd8c03ea65202a8d003c,0x7fffeca50030e4c031]]) (by decide +kernel)

private def q136 : List Packet := ([0x46512210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v136 : Ready 0 q136 := playPackets_sound (bs := [[0xff25c007fe660019a4300a4b280ff9cd0dc00001f15b001e8600e11e4060e4807ffffaba300b44900d8b006240980003ff9cc300b3aa00ff1e00f85f800de61805e61007fb8e00ffec49202c46a03ffffd6730000ca59404a24c07d669380001f96b001cb4200b4b980f8ce00ffe75f000d5cd805e60c07fa5c03ff994a80c4ba80fae01c0f0300003ffd9c0066ca042eb0803a76006481c000ff15600652b00306e803c,0x3f1ce60007fbbe00c962405c914064b803fff293601436501fff92b800d25e006248c07deb007ffeb08042d12e03ffd1c007e157800191ba00cbaa00ff4cf001ff6f00de51404e58806d5c00fff0afb8000068ca0428eb203fdee01fe0ce003342801584201fff94470003257901784501ffffeb072030f2a03ff8a16000c0812f000006ea6c02b30403e0d26700000ffe46ce02b24803c,0x7fcfaf8001813003259801849701fed5c00fff780650a8030ae603fffe2bf000c95a006124807ef50c000659803df806ace8028ae403ffffd8de0049d9407e10b0007facc0072cf002b28603ffffce09c060d4807ffe7dbfc0000d90a404a4d007fffcf1c0066c4e02a6c8032a3e00073fb000ffee70a0330c803ff9e01ffe5d6006164c07fffc17006ae9003290a03c,0x1ff601fff94ac00c91a00fd698c0003ff0ce001caba00b4a980ffffee9e000e4e1404960c07ffff92a480cac180fffff294601824501fe7b00ffb1806b072024b0c03ffffd961005e09006745c000d8f5a600001f006000d39a2c000064cae026ea803ffffdd8c08549a007fead80c00003fd4bc006c680428d3003fc19801f50c01f235701235601ffffe4f12024ace03c,0x38e00ccb4f3800001ffca15c06189c07fe3e00fff06520328ca03ffccc0324070001993400a2c100c5be001bb52cc00003e812b5800003432601495301ffabc00f8d3003f0e5202ce7003fcc7f0007ff9c03649801786201ffca9801fd53780000d9ce406492007ffffc23980a1b900fa1a1e0000fa2470003298501786501fe4c2e0003ff7e01a4c300c39280eb30067bf30000ffeb3040328e403ed70019f5c003e416003ea8ec0272ea03c,0x3f85807ff6749015396018ce00ffe65b000dca6005e60807ff6b0033df8006c20e300000d4de005e54807fa5c03fc381e0001ca9c00cc3100c17006e02ef800003fdd601cc2300cb2980ffd600fff0e8a02c90403fe7b007ff863901256801ffff9cc6000706c042af2c03ff9698001ffd0d58048d900766c00d7b9300006a4e0035e7001b42990a2b180ffffd2c03397501927401ffffeb0c802e4c603c,0x1fffebee001a93c00a32900f9430700003efdec000dd4a4050d6007fff7b3000e54d8061cc807f8ce00ffee50c02b0ec034]]) (by decide +kernel)

private def q137 : List Packet := ([0x46022210,0x46122210,0x46222210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v137 : Ready 0 q137 := playPackets_sound (bs := [[0x1ffe53c001c2898000d498c05624807ffffbaa190a91c00fffdabe001f354901954801ffff6315800066eb002a8e603fe8be001f290cb00001994280c4b980fffff492801359401ffff20c01a43c80cc3900ffffa8b800ca61c049d1407fa5f003fceb801a31c00b1c280fffff738501473501ffdbb000ffec65002904603ffb836000ed1d0c0000690ec02486c03c,0x36e003f398007ca270006b12e02c864031],[0xfe6b007ff649021672801ffc13c0067d970000c921404d49007c45801fffc24a80c29200faec03b93001ff8b67c0000de52004951807fce0192b800ffe6d0802d08403fd072c000637cc000d19e4048e5007fff36007616003843501463201fff6700633155800003927401253401feaa9dc0000e6601fe6ad2024b3003fdfe01f31800f9bf00068cb0032c4e039fe007392980003f2ee003458601798301fe7ec00fff2cb0030a6e03c,0x193c00dcc1780001fe905202c46e031],[0x38e9800ff72e00663c00cd9e004d94807f09801ffd158019cb900ca2900ffffa9600d0d9c059208074700dca56c00007ff592601873201f8a361800007ff398601685401fffe6f0006049ee00003548601862401ffd1d6001f2fe000cca240565c807ffe39ac000d5c980494d007d8c6380001fec46003794801384601f2bc01ffcd070006e87202d12403bf6007fffa87380003952801639401ff86007ffe8f2c02c68a03c,0xfc5d801905800e0ba3f00000647080308a6031]]) (by decide +kernel)

private def q138 : List Packet := ([0x46522210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v138 : Ready 0 q138 := playPackets_sound (bs := [[0x3b803fffe846c02a64803ede4ef00000ef46001cf62c0003784021932601fffbdad37000003625401489301ffdf803e83803e52f0032c7003ffffd48d806494c063538003fff075321934501fe7b00f8ef800fcab100bc9900ffab0180007cef007dd6600591e007ff14db0001cd258000dd0e006150807ffff932c00bc3280ff6bc01fea5803749501256301ff98b0001f0b1800692c6428cb003c,0x3b0c03ff89b70003984601256401fffd47003f04ae0268ac03eac1e0003fbf00f993a00b9b100ff75807f96600e609405e50c07fc5cc003ef76003e704e02506803fd8601ffd649004a58c06afb8003fcbd911c000007248a0248a603f97803ffea600d4c9c0648d407e6b007f4e01f859301789201ffff73c0194a380acc180ff0a7c001ff1998003387501392401ffffeea7002724803c,0x1f827800ff41c01a13b00ac9a00ffc9807fbbe00e0d0084d09407ffffc1ac80a29c00fffff248601384501fee47000ffb6c01abc480a41900f8951236000000ff8630019c2810aa4c00d29801d37358c000003ffa4b990b12a00f73007527f80003bde00717e57800003934021496701ffff28c0193cc00a14b00fffff279801348501f3d98007ff853401579201f89c01ffc130068f2c030b2c03c,0x1f8cd6000d79c007f91b480cab980ff2f60064b80339470001c3b200c13180ff3c03fee3007ce5e0060a5807ff28e006254b0000d25d804a51807ffff9ac010ba4900ffee67000f0ae001cc2300c31a80d43006228c000f0601f3c03476901736801ffffe730802d2e803ff8f007ff942601597201ffffe4690030d2a03ffffe2514059e4c07f97e00ffe48f20292f003c,0x7fffec65202506c03ff4b70007fa86f0003549701926301fffb9e1dc00003267501734201ff8d78003e2b6003793801723401f6ec01fffb9ca00ba4180fffff785901432701fff89f003897501547301ffec01ffedb006d28a0292c603ffffc9a60064a1807186003d8d53800007ff357021352401ff074c000ffec65002a4c603fff661358000064d2a0306c403c,0x3f0a7180007fb22d8000c9d6005e4e007ffff5c00fcbb280acc200ff596007fc7600d50e4058a4c07da7e001fffabcc00cb2100e4c6001f4600ff4b806b092030e6a03fc83007fd1e00cc9a404a0d407f893003ffb9a300c12180ff86460007fc76e000e125405ca1407d8956b000007e581f00007052c02924c03fe0b007c0f801f645801692501ffff79f001ca1b80c31180ffffb5c006653002f2a603c,0x3fffb0c03834901594601ff75ccc0000fc59c003f0ca802a86403fffefd18003487601237501f82f300018ce00dfeb00068af2032650034]]) (by decide +kernel)

private def q139 : List Packet := ([0x46042210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v139 : Ready 0 q139 := playPackets_sound (bs := [[0x1f84f003f486003e912a02eca803fffec94f0000ce55806499007da3c007daaa270000070e72028ea40351807ffee7f8003756021975301ffffd63001993c00c3c980f82cf8000c6258001f328501763501fffb2efb00003258401983401ffffecf2802eb0403fe97000ffe10f6600003236501635201f8078007ff983701429501ffff6ae0068e70026ae4034ac01baec003e81803f30ea0304ca03c,0xffffdcda4049a1c07fffef4cc0000ce59405e19407fff5af000fb2bc00c24b80fffff985701852701ffff11c01cbac00ba4a80ffe2f001ffd9d5004a1cc07ffb6b800670f000dcd640560d007f98b98000f8b4c003259601743201fed5c00fffc660006a730030ce603ffff2b803236901534601fffff0c6e0328ca03ffa5c0388e0064d0e02aec803c,0x3ffff64380165740188e00f1abc0007fa5c03645701789201fc0660007d9e01f528601837501f848d80007facb003975601267301ffe6601fe70c0430a6803ffffdcd6005491807fff0f460003465801352701ffe53801d464b00003467021863021ffffe528a02b2e4032d7001d8b0035b806ff860003946021653701fe24b8003e4ae0006af18003286701785201ff0bc00fff2e8a0252e803c,0x3fdb7001ff05803356801674301f34c01ffe9601a9b010c93180ff62d180007c03e001f964801732401b1f003d0fe0007ff475021925701ffff7f8070a8c0270a403f24c00ff56b001aa4c00c9aa00cbf006df00dabc0073300c190c856588060e3e00035de007d7601f942501759401ffff490e00070ad202487203ffffe25d0054d880626e003576007ff273601259401ffabc00fff047203128603c,0x3f71c01fd0c01f2358012756019f8e000c1430007d6e01f289701276401f80c01fffb1cc00bcb100fffff653021935601f0e960007fe9b800e8ef8001cc2a00a4c100ff22e007ff846901827401ff186003f28025c00000d94e0065a0c06ccf800369e007ff625701852701ff3300ff59c019924009a2900fffff423701493201fece18003f2c0192b98000e5d18065c9407d9898001f7e83b80000690ae02d06a03c,0x1ffff992400c9b280d270070b00fb3c03ed12a02e6c803fc47007686c000d27e001ca3010b43a80ffffb0c7e00001aba400c31a80ffe7b00ff938701263401feb630001ffd50e004a0d007fbe4f0003f6300f9bac00c21180f9fd800ffcbce9c00001b41a80abc900ff77e23800007fb1b800d4ca404d51807ffffcba40094ba00fa7b800f99e33c00003657801972801ffcdb80007d687dc000066b3002b30e03c,0x7f77c001f8ae006eca802ae4603fef9c007e55b0007072e0292a403fc77007c13007c90d404c9d007ff7007ffeed2802cea8034]]) (by decide +kernel)

private def q140 : List Packet := ([0x46142210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v140 : Ready 0 q140 := playPackets_sound (bs := [[0x7ec300f93d12600000e24c08499e007ffffa2bc0091aa00ffaac01fae6007e700d225405c90c07c416001ffd59e004ca5007ffffb4a810bc1a80e8fc006b700ffec528030c4603fff9ac01f695801493601fffff2d08030a6803fff57dc001b23c80abcc00ffffa4e00d661c049a0c07fa4e00ffee50802e92603b1806a6857c00000ff55e0072e06432d0603c,0x79edf80007ff468901327801ffff64580066d0a030eca03ffff8c01bb2a00ac2100ffffe5a1c0003537801986501fe83803ffc9ba80b9aa00fffff849601286401fffff2eb003246803aad8007c67007d1da005d95007ffe07bc000e091c06119407ffe63b8003693701273501f86d60007de9ac0006873002e6b003e70c00ffe907202685003c,0x1d81801fe5c0180778000d15a406595007e257380001f99807e254c86099c07d03801fffbc1b00a9ba00fff3807ff867501963401fe0a6003fcdee0019c3200a32980ffff943800e4c940565d0070fc00ffe1d803358701752601ff036780003ed1dc000fa19300c12a00fbfc03eecd8003269701842601adc03033980007573000c7d51c00006ca8642c46a03fe6c6001ff4e4e0003325401985201fc3dc4c00001b47800e138b00006f0860270c403c,0x11b00710d6c0000ffe92f002eb0603f0f800e000003fd45c007120842e49003ffd803fee3c007dc8e40655c807fe57800ff82c01a9bc00994200ff47800ff85b18000664f002f2a803fe0cf0007ff11b8000c95a0054e1c07f833003fcd7006a6f0026ec403f0be92c00000ff546701529401f67e007ff486698000064a72032c6403f5f803fd0b801f742801625401f182780007fbbbb0003e6a8042708a03f353000faa3003451cf8000068ca6428eca03c,0x3ffff946701465201febb00fff2cf002e72403733001d85800ff46c01c14a80aa4100e816001957c60000fff2f0a02c52803fcc2c007fe536000c8da406609c07fffdd601c2a480bb1c00ffead600329f001a3b400c1b380fd9e460000ffeae92030b2e03ff09801f04c01f634801963701fffff28ea02a86403fff4d800d4601c12b00b41a00ee7007ff53700036180686ea02f0c403c,0x1c07801ffd84e001939c00b1ca00d2bc006cc26e00003e2ac00fcc1200c24900fffd65601800001c12b80c4a980fffff763801635201c28e000c276001fec56003257401527401fe1a18003fc6c8c0006a70e0252ae03ffffd0de00564a007f2601ffeefe001a44b009abb00f8cc860000ff298501458201f2fd8007ffefc01a4ac00a11a80fffff576201856201fffc5cfc0003eea7003072803c,0x3fee3803817001cbc100c9b100fffff389201675201ffd03006f97000c98d005e0c807fdf7003fd52f0006730a02e724034]]) (by decide +kernel)

private def q141 : List Packet := ([0x46242210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v141 : Ready 0 q141 := playPackets_sound (bs := [[0xff1f801ffd926006496007fffde56001ac3480cab980ff596db00001fe4d78003345901367801ffffea64802d08403b1ac001a2300396e0066d019800003284701675301f80c01fffc9ba80c4a900ffff0e35c000070a7202653003fdaf007ff947801694201fe51803ff922c00932400fac9b0003ec4b000c9d2404c914065d98003689780007ff659021764901ffffe92700306e403c,0x7fff263901437601f2e04b00001fec300dca14065a1007ed3e001ffe36019c1480cbb400fffff963501942501fffff43001ca9b8091aa00ff967c001ffe195c060c9007fb9e00ffecaf2030b2803fa5c00fff3e0070e8042ed1203fc4570007f88e00c996006099c07f39ce0001ff9b00c1d8c86165c07ffffaca01094a180fffc3e770000706b2026e5203c,0x3fca0c001f066007f5c00d60c08609a407ffed00c000fc91b00abca00c70e00197ea4c000031fe0067424d800003758201853201dbc037edc001fe8d803764901367201d7c035b86e00007ff347601867201ffffed27003086403ec300ff17c003937601543201ffc67007fc3a480cb2a00d7b007ffb6600650680324e603fffe1d803698021483901ff79e003fd9e01a1cc00cb2a00d2980182fae600000ffee4b0026b0803c,0x7fb6c00ff5e130001c39280b4a100fa497b80000f81f003e872e026ea803fe216001ffd8e5005d50c07fea3003ffc11c80c3ca00fffff682501482501f2baff00001ffe59d404e0940732c00ed3801ff2f0c0264e803353001ffcbef0006c52602f0c4037c260006ace580003ff9b2400bac180ff6dac001f74b580006712c02f04803fffe46b202ce8403f7dc00ffe12e6428c6403c,0xffffde24c054d8807e77007ffee6ca02cb0403ffffd25d405d65007c29f0007ffe4a9202cf2403ffff3d803283901627501ffe700fa07003ea90c02b04803ffffcc9640655d007f9c3003ffc34a80b1aa00ffffbfc0066b3002ad2e03fc81801fe23803795801798401fffff17c00191a280943200ff176007a038003e4d8006c8a042870403c,0x3f46c01fffbc00c9a1004d95007dffe001ffccf801ab4200a91a00ff576007fdfd800e619c05a61407d888d530000007ff458021689301a8c0304d2ac00001ffcd5a4064c9407b9803fa3e00376e00670e8024ec803fe2870007ff468901479301f0918007ff958021968301adc0372e0064f3000dd157f800001ba9400aa1180fffdf62bc00006c6e043270e03fe1601f2fc01f739021859701fedf00ffea52c02a4c803c,0x2170030299c0001ffdc91405924c07fff600fcd2b0003ece700306ac031dc01aa3003bc6007ea3bf800003364801589601ffff8d3e0006c4ea02e468034]]) (by decide +kernel)

private def q142 : List Packet := ([0x46442210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v142 : Ready 0 q142 := playPackets_sound (bs := [[0xe391c000fff246e0326a80301e006412ec0000ff675021763501fb7b001f6978007ca0d8060c9407ffffacb8109cab80fff1b00c699b00006ea48032c4603fffb007ead801a2c300cba900fffff754901356801fffff0180068eac02708403977001d77003ffbcb400bcc300fb9478000ff0398006851202468a03e8efc000f92f800f994b0091b280fd1c14e00000ffea872030b2e03c,0x361f00039e3001f9b9c001b24480c2b900fffff568401265401ffff92b001ba9b009a9200fffff325901359701fe1fc00ffeb30042d27003ffe8b00300201800006ae7002c6a803fffedd803359021675901ffffec4f2032e6803fff257001f592401495201ffdda98001d55c003785021256901fef9803f29803e6f1202f0a803ffb0c03e852c032b0803c,0x777a1c0001ff9300e4e14061cd407fb27003ff994280a4ba80ff2db60007c696001f238901892501fe31c00ffd0c01c348109a3480fffff768501497501feef80309e006262f0000da4dc06499407f89278000ff3326600006506802ce4603fcef007f92e00d65d805590c07fff186003289701942501feef803ffabb010c31280fffef66001f296801965201ffffe704a03068403c,0x794084c00001f3c03150780006ead202a864031cc0190eb380000f6730007e551c04e09807fffea4e001a39400a4a900ff2b3001f82c01f789401539401e57800c87e001fe56f60003847601358201a82c003fdb130006b290030ea403ce180062672600003fd99801ab2480a91b80fffcc6600191b400aa3900ff1c7c001fe21c00d196005cca007fd53c003ffb9b010924980fff9f00f5300646b002e52803fff9eae000684d203264a03c,0xffffe09d4059cd006b07000cc9e001a4e00f6b4b000064a8c030f2403fe1f801ffca52006109407caac007fff0af202ae480337ac00195cc003e3c72c0000dd59004a0d007fbeac00336d8007899c000e514085d09807f849c003fc906001c33a80b49a00fffe48c006d26e02d0a60307f001fff9b4b80b24180ffffc2f003236901925401f0e3001fbff001da9ab00003964021562401fdd6c001fa3c01f6f806870a03072803c,0x7e1a6003ee9d8003574601792601ffffea49002c4e603fe6b007ff469801459701ffdfe01f5b800c964c06518c0747f000c9ecb3000007ff945801983401fea1803ffc21c80a19400fc966000fa4fc003485901625401ffffe64d003250c03ffffe5da006255807ce81c3000007f371b80001ab4480ca9b00fa32f000311c01acb003598601735601f5a75700001f949800728ae028f2a03c,0xfc43801ffd6190058d4807ffd41800789c00d94a406258c07f45c5b800001ffd49a4050e5807fc6c03fc38c006b128030728034]]) (by decide +kernel)

private def q143 : List Packet := ([0x46542210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v143 : Ready 0 q143 := playPackets_sound (bs := [[0x70fee6c00001f52b8006ad12032c8e03ff893003eca8042b30c03ffd9c007ff948501784301fb8889c00001fe487202d06403ffffd0da4065a1407e7e30007e8e01fb18068eac03128603ff69e001feca6003635901679201ffffea8ce03250803ffc63c0037cc01a92480bb2900ff4324c0001fe90b70000d8d1c04d61007f00cf80001ffe5e0084dd94063380371c01fec037f560006ac7202c90403c,0xea6ff600003ffa14380ba4280ffeb5180007fa07003680421809321f3a8a2e00000622c00ed9dc000664d20286b203ffd2e001ff4700d1a240611a407ffff94ba00a9b100fc2c03fff326901369801fe8ac00ffe760068730032ec403fc2fc007ff584321936201e7c0351ab600007ff735601358401b1f00308d980007facb003348501732501ffff8d8064692030c4603e0cc00ffc2d8006692a0272a803c,0xffffae6003923701624301ff3300ffb7cc0003376801524301fab4dcc00001ffd3df5e00001ca2c00cba100ff0a8e600007faa3003297601738401fffff2a4e02c90403fff7f806a68c0252ca03fd2b0068d803f20c00cdd880614c806afec000cf601fecfe9c0000194b280c3b100d7601ffff436901537601f4762c0001ffe2580861164079f00ffe29f8003389021962801feff00f4e01fe4930024b2c03c,0xfff6b0c7800006f2500252c803ffb9b8001f7cc01f740321495301fec78007ff5516000019cab00bb2180ff7f58007fc1600e5d580615cc07fff8b803e8a72030ca403fd3a8e0001ffcd5e404d58807fe21800ffe4d0e02870a038c780073cfb0000ff9980650d2024ae803ff1f801ffc018003956801237401fed22e0003e51c00d9be00191c480941c80ffa7800fffd4da004d90807e028e0001fe4b0e02904e03c,0xb3803409c001ffcd61004e19007e354b00007fd77003687501973501fffbac03e0ac642ce7203ffffcdd18058d5007ffe777000e08d4061cd007ff2b3001e25c003427601576301ffff1d3001ca3c00a4b900fffc7f801f967401852401f337c001d6e00fb9aa00b1a900ffff955800e4c9005d60c07ff2ea300018b6e000dd8a405224c07ceca700007f0cad30000065308032e8603c,0x3ff36007fa97800d8d20059e4c07faf600e3601feb25002652a03ff79801ff5f803273401965301ffe700fff0e520292ca03e9682600003fc49e001a4c380cab380ffffbf006ca06432b0c03ffff2300e4d200614d007ff2778000ffdf3001c2cb80c24b00f981d91800000f97b003ea9260250a603fe6d6001f697401574201fffff0af202a46e03fe5b801e4c03e86500252e603c,0x1ff9bcc001b3ec60000dd4a40660c80708c00fcac007a6b000cbf7e3000006ec5002a70c03ffffe700d0d5c059e4c07fffe558019c9400aa3980ffbd5c001fea17000cd9e004de0807fffc2fc007128c02e86a03ff3601f287600064cea024e6a033278006ffbf600003ffc39c80b3a280f06018318c0003e496003243901457201fea300ff5b806ec6802b24603fdaf007ff483021246501ffff6780684d202ed0603c,0x3ffff863901354201fffff092c02e50603fe700f94467600000e51e0054a5c07ffffaa3c8091a300e9601ffec01cbb4f00003398701894701f443001fe5f803964701597601c8c03bbc01ffd48d804dc9407ffff944a00a9c200fa49c7600000ff3d7001b13c80b21400cb5c00654a6300000ffe7e006cf2602b30403f6acb6000030a3001ee600e0c9c05c95007c4dc007ff885f800070a8e02eb2403c,0x3c4e00fffe4d60051c9407ff6f807de194054a1007ffffb9ab00c14a00f58c0073fc00dd601f463901456801ec4c003e7f7e000061d4c000e5420e000019cbc00a3ac00ff0ec01ffc95a40650d407fff390d80003384701794501ffec601fef2a042ca9203fff1437e00006e50a02c46a03ffffce59004e09007fb2b003fd98ec00072e5002852a03fffe91260328e403c,0xae001b4ee000ff5d80706d20290c403ffffb8b000d8d1405254807ffffeb0072e46028e4603f55de0003fc3ce001c33a009aba00ffb4e007f8ab003872601863401e9c0345975800007833000e07801bc1a8092ca00ffa1e000ffe491202f0d203b17001fffa1ab0003695701978401fe386003fd73c006e72c026d2803fffab180064c8a02704a03ffffd0a1405d94c07d2230007ff868380006c7240328e403c,0xfffbee007d5a5004e49007faa0c003ecf00fa33a80bc9280ffffb7c03769401368401ffffe63001944a80c49200ff77003fd04cc0006c0e642530603ffd6ac003657cb00001bb4a8093c980fffc8b801f468501872301ffffffec001cc1b009a1280ee178001bee78000e516001ee7003890321482701a8c031ec4980000643f000cc2c006eb2c0264a803fdec2b00007fb3c03347901382601ffffec52a024d0a03c,0x1fadee000ffc600faa4810b2a180ff6a3001ffd49a0054e0807fc5b70003fdbe0191cb80caa380fffff637901897401ffffe52ae032d0403ffffdd21405da0807fcdce000ffe6a5202490603ec300fffd89500591c806beb8003ffc8c03782501746301ff6fc00ffe724c0264ca03e1fb000ff67807cd09405e60c07f9a600ff54600652d002d12e03c,0x1ccb007ff526701496501fff92b800fc22810ca9b00ffcde6e00007d6e01f495801697401ff1ce003f9300fbaa480939c80dee01dfeb0003ffca9b80ac1300e72c00640c00ffed2a6032e6403adc01d3acf80000f31700060167d800003378901982301f358980007cdb1c0006d2f002ea5003fcd68f80001fe2d803726901795401ffee3007fbab4009c2380f4e01858b0003012b0001a8770003957601875301ffffe6e80424f0803c,0x3ffff437801942501fffff2a80430c6803f71803b9b001ee28980000da25c060dd807d67007ff452701987401db600c2688600001fef3e003976801967401b67003eb807ff5397013645019d4e000f0a01c00007ffbc03987601437201f2fc01fffb9a400c29b00ffff96600d95e0048d9c07fdbc03ff924b00aa4100fffff385021453801fff5c00ffea5300292f003c,0xfffce82e000064e90030c8e03ffffc8e5804e18807fffd65e0048e1407ff80c01c3f003759801486201ff5f00ffe4b30026c4803ffffd4dc805d58807fffe55801c33a009c3900ff787001ff8358003965801982601ffffe8c6e026eac03e7780343b8007fca5ec0003947321843021fec0c00ff3d580066f300324ec03fffea70c02872a03c,0x1f8e1800ff13730001cbc280c94180f8436000fffd924c06588c07fece00ff66dc001a93c00b21900ff7cf8000ff37e000dd254051e4c07fff0f8c000e1158061a5007fb7600fff2a4602cf0403e9f1cb00000ffed12a024d2603fe8e01ffad803392801276301fe81803fe8e01b23c80a3ac80fffa180341c01bb2c00ca3180ffffc4130003478901628301ffffe8e70032a4803c,0x1d45e001f36f980006c4f002506a03ffffc925406491407ffa580769f000c9520048e5807f9ae00ff94c01ab1c80c93a80ed5c0062c260003ffb9b400b11a00fff42f000ce3c00704ae02a4e603fe8e01ffd8ca4050ca4072ac00edd30007eb7007290a02f0a603fdcf007fe0c03736501732401ffffe68f0028f2a03ffffd3e003539701943601ffffec86043286403c,0x1fcb007c10c00669f000de4d005588c071b00fffac01b93280c2a100fd8b003ffbe96000d89e0055908074700ffffb92400c9c100fd53c003ffc7b003876301845301ffffe470c02ae4803fffcc17b00001acb400a33900fffc101d800019b9480c49a00ffffb8970003243901469301ffffed0e042e46a03fdf3801fe99e003867401629301fffff30e802e50603c]]) (by decide +kernel)

private def q144 : List Packet := ([0x46003210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v144 : Ready 0 q144 := playPackets_sound (bs := [[0x1f09fb00007ca9801844990a4c300fffdcf007cd4a404919407fffe10e0019a3380c2b180ff40fc00195e00d3fbe00019c3810a2cb80fffff589701352401ffffaf806f2d00270a803e68e003fff738601968501aa26000d286300007ff634801649501f31e007db67580001a2c980ab4100f805800ff1a2c0019b1200ba3100f82c7580000f8e9800e559c06091807ffee36003ecf30026d2a03c,0x1ff50c01a3600d65e0061a5407eef007ff57b0019acb009c1200ff61807fbfd6000d6580864d1807fe9c03eca604330ac03fdeb007fcf3003352801382501f438ac0001ffdc90c065a0807decac0007ff638701746501fffa4578000d915c05d58807d2f801feeb18b800003238401796201ffffe8c01943200b1b900fe1801ce7c5c00003ff9c3480c9c300ffff5c8cc00006ec9002ea8603c,0x3ff89c00f9a4b0092c200faf600ffd2e007cde5804d50807fcae00fd8c03574901243901f940c3800007d6aa5b000006c9120252a8033f6006bd803ffc92c00abcb00e5b801fffc9a400b3c900f903b0003ff94c200c3a900ff862b00003fe936001bac180ba4100f3e019c7800fec3003795021395601ffff99806924a02c70803ff5c00fd8c03f28500308a603f0cec000e4601fe92ce02530c03c,0x7fffe4f300306ec03fae6003ff9ba280b11a00ff5b807fbb7800e24d404e10807f84f003fc3b0070f28024f0803e33803fff17003285601976201944700037ca6b00001ff5b001b40190a33c00fa4e00d7b007fa5600e59c8061d8807ff1b003ff922c009ca380fb7f003fff369201594201ffea4e001d5fb6c00003297401967201feaf6003ff6d801a1bb00ba1a80cecc007ffece52028b2403c,0x3ffec2c007e196405a5d407fffdab801c4bb00b22900ffb9c01f00498000668ac02f26403feb8e001ffd1a1404d60807ffe6ce516000003498321847901cb26000df670007ff427801397201f0acc001ffe4c980609140729803fff6780646ac0330a803f9300ff5b807dce2405094c07ffffa300646f2024b2603fffe376003842701795401f6ae00796b000ff6180652e8024a6803c,0xcf00c14f780001ff0b00d88e4064e10067db000e0d801ffce4980649d407ffffc3948092c300ff43c01ffc9d0c050e4807ffffcb9b00bc2280ff47cb0001fe4afe0003850321853021fffff2ed002a72e032e3001d9bc003eeb00fb3c180c2c900fa0c6000ffefc01f793801638401fe3fc00ffe46ac02eb0803fffaf807c91940499d007fb7600fa5c03e72ce02f0ac03c,0xffa3600d43006ac70030ca403f16bc000ffe83803934701325601fe6b8034260078f803894501498301ff0b00ffeace602f0a4034]]) (by decide +kernel)

private def q145 : List Packet := ([0x46103210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v145 : Ready 0 q145 := playPackets_sound (bs := [[0x7456007fefc03e64f202729003e186980003ffa9b200992a00f9fbb666000000fa2b003376021386701e6c03fda8c0066d2e030ac403ffff6300d1a6005254807feb8c0031260064edb0000e0e5805a08c07fb1600fe5e00fb2c01092b200fffff837501934501f156007c97007cd518054a1007f4e01e4c03fc92c00690c642470e03fc19801fe2a160003385601825301febce003f9f6003e6cb002c4e803c,0x3fbbc01ffddc00c8dd805a60807f67007fff28064309240361b80065de003e8038003e850c02e6a803fe8fc007ff758021436901f73e007ffed30a0312a403ffffde4a00660c807ffff9b3810cb2c00fa756000ffbc60072eac02a8c603e1fb000ffe41b000d0a6005160c078aec000f4d6001f27b8f80000686b202ace603fe4ce001fed87000e195c04e54807fffee81300006a85002ea4c03c,0x1ffffb1ac00cb2a00fffff436501486301ffffd4c01929c80a93b00ff5b3001f40e007e4d2004a1d807fde01ffe05d8e00001a4ac00bc2100ff9f130001ffe190085225c07fffbf00fc11c80b19400ff51807fca8c003769501289301feeb00ffe924c02d2a40360600777f30000ffee8720326a803fffe712c02c6a403fffe84ca03084a03c,0x9700689765800003ec938003826301497201f470580007ff28490192360193de000e2e6001ffd949005d4c807ffffbb2190c32900fffebe89b80000182b210b21810ffea1600361d2c000194c380994280dcf801887b7e00000ffe52900292ea03fd4b73000079f00ff572801462801ff6d803ffc31a00a42900ff67d60006bd803a52c001cb2380b94280fff6e007ff349501829501fec300ffe8c4e02872c03c,0x3f1af30001f04c01f436701425701fffe1c000ff92ec001c4b380942b80fd1c006a18b80003fd526001c91c00a31400cb300629d1580000335b001e35800e1d408650e007da98c3000007fa56001a91c80cb1400ff11d70001fecfc00e5cc0864d9407fe7bd60000ff9a5430000192cb8092cb00fc4c0d80000fff9dc001c92c00bb2980fd02c003ffc4e00ca1d405948c07f97e00ff10e0066cea432e4a0338f600074b00fb4f003348021387201f21ec001ffd24ebc0000652c8032ca603c,0x1ffffc12b80aba100d6e01fe40c00f0350600001a41c80b2cb80ffffbac03923801259701f5d806295c000f9a600fac4a00929a00f9a600fff8058003972601598401fffdb600fab2480c3a280ffffadc03583401897301fffbfe6b00003652401594301fb76e0007fc4e00f9a9380c1b100fe7c03f87b000d8613000066920426a9203ffff68e003528901645801f3c0309070001a65c003e8ac402906403c,0x73e7fe00007ff376501378401fffa446000dd4a404e5900742c00f79801ff35803752901765801bd2e000df3007d16870000670ea02c48a034]]) (by decide +kernel)

private def q146 : List Packet := ([0x46203210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v146 : Ready 0 q146 := playPackets_sound (bs := [[0x1e5cc007ff953801346701ff8c01fb7003f6b001b13a00ab2180df3801ffd700f934980bab180ffffd1c03754801623501f00b001f5b807da51c05cd4807ffffa34a80a49180ff3fbf0001ff714180003376801642801ff53e003fa98037f806926042d2a403fad803fc85c7c00006a86c02e86403ff9ab00310742c00001b4a400bc4b00ff3c036877e00007ffe6ce042a48603ea53000ffe84b0028f2403c,0x3f18e007ff743501738401ffffe52ac02ed0403fbbcde00003ffcb4200b4c180fffc49801f287501579301ffffec708024d0603fffe6e4a028b04034c7001c63760000ff571c001c29b00ca3980fffff493021467801fffcae00f9ab400b19400fffff738901495301fffd56c003649701359201ffffb418006c73002ae6403c,0x3ffff632501926301f89c01fffd6c006e6b002c72e03e0405c0000ffeaed20326ec03f26c00fff89c00ce5a00654c807fffc14c006b1260250e6031760061440be000003fcb1801a13180b9c100fffff736201835201ffffe6c5202cf2403ee54ac0000fc2b3c600000d1d940659d007fb3c031dc01acc180ac4900fffa6e0007ff573401264301ffffe6b0802f0c803c,0x1fffcfec006a6ec0328ca03fff73c01f462801745601ffd03007d9ca405a5e007ff3341f00001b1ca80a3a900ffe1660037fee00068e4a02d0a8031fe0077c7ce00003eb99e0003ec692024ed003ff85f800de5600192c1809a3100fffb0c00d752780001a29b80bb4180fa7d99c00003ffa9ba00bb2100fffd30c007d60d806591407f8ad800ffe0f001c4b01094ac00fffc9a637000006530a032c8403c,0xffffe491c05a15007ffff9b3810b44980ffe7807ff387501598401fe6d3000ffe6e92026b0403ffff89e60003634801493601dde00d4b007c68b0006486e02af280311c01c8dc003287001a8c03926501984501ffffe84d202652a03ffffdd5a0050dd406f9c00f1f007ddf006712a02a6e403fdbe01ffd51e0064dd407ffcbce0000fea3003ead0e0272ca03c,0x67c03fff73e007248a02ed040371c01ffed5b0007d59e406195c07f5d6001f20c01c49810b49a80fff3300db532e00001ca9400ab1900fffff987021783901f0a7c001cbb800e1b6600019c4810a14300fff3c180031fe0066a9002f26a03f4978003ebe09d800003643021269301f23d070c000001ffe610084a60c07e4d801ffe36c0072906028d2403dce00676b8003f0d78003754801782501f51807ffb7806acf2030c5203c,0x1ff89c019b4900ba4100fffff734801475201f01e007ff70fc001cbb180923180ff61b60007d3d3f0000664f00330ea034]]) (by decide +kernel)

private def q147 : List Packet := ([0x46303210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v147 : Ready 0 q147 := playPackets_sound (bs := [[0x1ffffbc930091ba80fffe1cd8001ca3990cb1a00fffc6ff8b00000652f002ae6403fd57801ffc94e00595c8061c6c000c65cb80001f9bc018b600d91e406490c068180371270001ffd0de4051ca007c1f800310e007ff739601864201fdce007ffe4ac802ea48035180610e70000fff304602eca403fffeacf000d0d5c05095c07ffffb9ac00cc2a00fb85b8600000ffead0642a6d203c,0xffffcd5e004dc9407ffffc39c8094ab00eb7006bd803fd9f0070eb2024ac803fff61807e499c058d4807ffea1803972801592701ffff1fb8006e8c6432a6803fdc7007ff764901457801ffffe6ad003246a032ef001abcf0003ff9caa00922980fffff596321532601ffffe648e0312a403e7d6d300000ffe730e02cae803c,0x1ffff9b3a80b43a00ffff924b00acc300fe684f00003ffb92300a44a80fe31a5c00003fd0f0072eb0030e6403ffffd099c06251406f700c8a6001f5c031c1c001ba1a80b49280ff91807ff943601275301fc6b001ffd2600851c8c07ffee00fa9eb8000fcb9c00bc4a00fffff7983018952018cd6000d43007e6cf000712e602ac6403af807ffeea6c028f0603c,0x7fff596006a86e024b2603feab007ea70f80001c318109bc280ffd6c01ffcd810864d4807fddc03ffa923809c2b00d9f007bb780039980766c00ce51406108c0677803ccb180007ff36702154720197670003814d600007f81fc003358021469301fe07cc000fea600f992480b21900fffff972801985201ffffe4cae02a86403ff53007f98300392750197320197e00d53eee00001fc6878000706ca02c48a03c,0x7e71e003fe8e01ba1280ac3980ffb36007ff983501745201ffffeb04e030f2c03ffffd8a60052558079b00fffd1e0c8519d407fffd338003594601724301ffb89f80003e463000ed5c00726f003308a03fd9a6001e6c036ff9e00006f25002692403e176003ffc14b00cbaa00fffff392401698201fa69b600007fd8b003978501837201fef700ffeea7002c85003c,0xff5cec0007c3b007dd180854a5807c1d16bc000007f915c003968701695701ffffe4b2e02c68403ffffe091406614807e77007fd6b3b80000c9cd8065e0c07fffebf00646f2032a7003ffff35803586401853401fe633000ffec8720306e403fcbf3c600001f49160007e4d58065a1007e05c007ff275901536801f746007ff274801849701f446007ff8d8070926028ca603c,0x3ff77001fef700e1940859e1407fc7ec003fec6c006a69202e84c0302b8006146c3800003e3d6003f064e02508a039c0e000631760003fd67c0070cf202690e034]]) (by decide +kernel)

private def q148 : List Packet := ([0x46503210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v148 : Ready 0 q148 := playPackets_sound (bs := [[0x3fffdbc03642801496501f22b8007ff67806a72e02c72403ffeb007ff365701487501fe30e003e7f6003ed6006f07202b24e03ffe27003f0e6c02650803f1d58003ff8374b00003758321862401ffffee69202ed2803fc5470007f833003429601582301fe2d803ff9a140093a280ffff97b003398701945601ff600d5d801fd87001f796501968401ac1800fbdc03e70ec02b30603c,0x1ff2fc01f264701483501fba70019ec03a0dc0019acb80922b00ff756007fdb9c003235901493601ae2c003d6460007ff349601269501ffff25f80068ed003084a03feb8e001f6fe007de0d40518d407fd98b000073478003f2a6c030b2803e505b0000ffe53080250c803fc09801ffc9a6005e54807d15801ffd95801b24980cb2100cf3b0006222cc0000efb8019a4f0003256701936701805800f54e7b000006b1fc000e68f0006e68c02e72803c,0x3f0cce0007ff842501768401ffffe4cf002ac6e03feee01ece00f9b1400b9ca00c61c007fc1b0034df001b11c00c32180ffc78b00003fca9801ca1810c21c80f93179e00000ffed2b0028b0c03ffffcca24050d480750c00f26385800001f52c01a28190a2b480fffff895601435201f4ac01fff94b400cb2100fff6300c0bd60001ba31909a2b80ff2c6ae00007e4df0006c4f0026b0803c,0xab0030d3001ffec01924b00a99300fffff942801387401ffffb8c01c12b80c9a900fd7b70003fff937401968301fe24f000fc0f003f072e02f24a03fc60e001fe4d6003526801956301f2bc01ffd8601b294009cc380fffff498021324601fffc8c03f04ec024ce803347001e75800ffe652c0268ca03fc0f801f4600f941f0003287901837601f95c01fffd803eca8e02eb0c03c,0x1ffffb2cc00c93a80ffd3807ff954301945201ffffee4d00328a403fd0f007feb007e5ce006561807ffe6546c0000d8a24061d9007ffffbac480c29200fffff973601568401fffff2b0e0284c603e1046700000ffe4a72032a7003ffcab6000fac31f000006caf0030f2803ffffd4e2405520807ffff64300068650024f0c03c,0x1fb11bc0003e7b00f9a2c80a93b00fffff328701793201ff636003fec6c0068d300326c803fd7601fe1e7c000e55c0858d5007f7e01fff0601abcb00ba1280f89e23c00003e0f62600003354901376501ffdf803f4ec00f9c9400c1ca80fffff582901782401fe1d803f2c2b600003827501295401feb3803fc13006f2ca0304e603ffffe1d4084925807ffe6ac802ed2403c,0x3fe30e00393060006912c0252a803e57803fff439021964021f13fc001f0bb001b21b80cc3a00ffffd87800e1d8805518807d180347b001ffd64dc05e6100613c00c39df30000068b8c000fb2a380ab9b00f887b8000fff04ac02ce6a03fb9ce0003f31d6e00003859701728601f61fc300001ffcdd0086518806f5803128edc00001ffdce240596500631c00f09e00181630003058c001c33c80cba300ff75807d1c06f0000072e50032a4603c,0x1fffe165805a14807fa8c038d807d9e0086518807ffff921b00ca4100ffe2ac00de86c00068c50024b2e0311c018f3c003f51b30000cc9e005a5d406f98037eec001f287770000192348091ba00ff6143c0001fe8318003964801235601f61807d1030006f9803489601429501ff4b00fff092e02528e03fffe23803694501974301f751fc0001feeb00e595c04e61407fb7600fff0ce80304e803c,0xff8ffe6d800000ce25c05a15c07ffec3dc000d5ce405a4c806386003382c9e000007ff367801462501a93800d0af6c00007fc31480b3a900fb27003ff9cb280cb2a00fc3f003fedb007d0de404da5007ff3c03fc6b30007270802cb06035de007ff267501489201ffdc01ffe14e404918c07c0bf13800001d1e00fc1ba00c3c900ff4ebc001bdc03aaf99c0000194348093c300ffd0a2e00000f93b003e4e8c024eca03c,0x3ff1380393469800006906e02af0603fd700ed618001fe9700d4d2005949007e49ec0007ff438021456701f94c01a0600ff6b60070e4c02d0e403fec9b8001ff3300ca1e4049a5007fffecd06c00000d8d4085a09c0626e003fffe8f0a02a8c6033fb001ee830003ecd1180003365701876501ffff987601573601f746007fff0a6e02a64803ffffa1803354701378501ffffe84b00290ec03c,0x3fb1807ff435901738501fffff308e02d26403ff6b30007c1609c000068eb202650803f5f803ffbade000cc9d404991407ff28f8007d50e404c95007e960199f40ec00000325c01f620f0001c39810cbaa00fffdbb007de18c05e08c07fff600fcf2e9b000003258701586301fefdc00ffea4f2030e7203f2980350c01ffe50c0855208063e60035ec580007fda3800e119405d48c07fffdcf006486c02a8e403c,0x8b80191ae000ffcf806a48e030ae803f35803fff628501768401ff23c00ffeae920308ec039798006b7630000cbd8018375c0003458021586701fffff12ea0265080370cc001d01c003fc8c6001c92400cc2b00fd4b18000fff0f2602e70403fb33000ffe81c00d624806124807faf600ffee46c02e92a03ffffd4d0085d09406b07000e11801c5f003ecb0602d04603ffac2b0003e728042730c03c,0x3fffdce00dce60055d8c07ffff45801923c8094b200eb7006b581b00000ffeea7203290403fffefcf8003695801652401fe6a9b0000ffee4ac0268a403ffa1c007ff495701726401ff35260003fc8d4300007286c030a8403fea3fe0001fd9b4c0001f496801627401ffffe872a02ae4803ec818003fd8601bb240091a300fffff395801479601f9f060007faec0336d8006ea4802728403c,0x1faec03f396003e68ea032e4803fe2218001fe2d803527901742801ffffb6c01a43b00aa3100f929c003ffe656000cdda00520d8078538003b66006bb6003d16006ec5202ad0e03f39cb0000ffe8af202e8c603f24c00fffde2408495e407fffc80b0006c490032ec6037ac01e59800ffee9120272ae03ff92c007ff4558000e165c06589c07ffffc21180c1a100ffe7b00c415f00006b2e602ac8603c,0x6f80609803fd9e0194c380aa3180ffffc56c003036421896501ff6f00ffb16007284e03048a03e0e67c0000ff77c01b94180a12980fffff847501928401f2e3001fffb23c00cbc280ffff9ffc003635701723601b526000df2e001ffe50a0059e0c07cd8a980001c6c03fe10d405e59007ffffa13c8093ca00ffffa67800c991c058d1407fcf600ff9960066eac0304e603c,0x75c03ffa49400992380fedbcc0003ffc9a300cb9a00ffffd59800192a480a32c00fffff532701745601f20c01ae7800f72c60001baa180bc9900d45e001ab43180000ce9b0006a2f000d22580609d807f907b0003e59803e4b3002e92a03ff8a630003d0bcb00001a294009cc300fbcdc003ffa1e00c8dd4058c9407fa03a6c00003fc3b92c000064d0a02f26803fff6003ffbfc03796801438501ff3300ffee6c802f2a403c,0x3ffff297301579201f7981c0001ffd4dd804d25407c95f0007ff729601428601f91807fff2ad003072e03f723000d27007b74bc0000e2518065e14074700d2ebf00007ff283501548201fffff0e460312e403fcd7007e56003ee49002930a03fc77c007f17007e149c0515c8061c600395b8007cd18003c6f7e000070e72026a8e0346c01fffbfc03938701623701fec300ff61807068c028b2603c,0x1ff7958006ff00cd91405d65007fff7e235800003495321839021fe4ec00d4601e8938000cd6500549d007fddc03ff0b6001c12b80b94980ff46c01a8e62600000cc958049cd007db54e0001a3600e61d80019aca00c39a00f85d5dc00003e6f4780003749501768501ffffe4eca02f2c403fac01d63e000fb9478000dc90c05648c07ffffa9b200ac4900fd53c003fff685701384501ffffe48ac02c72403c]]) (by decide +kernel)

private def q149 : List Packet := ([0x46013210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v149 : Ready 0 q149 := playPackets_sound (bs := [[0x7fffec12642ac6043ffd3801f3ae007e24d8060d9007ffbdc003ffb21480a2bc00fffff384601372601cde6000d2bb8001fe8ac00dd0d404e58807fba3003ffcc3990992c00d4960019b0b2c00003ff93cc00ac1180f84b003fe7f801f895401896301c5f800ce9918c000007df2e001c23c80bb4100f7e98001fff92cc00a3ab00ff8a6fec000003f13803eac604250680310e007f99600c3b006a4f0028c6403c,0x7c7d180007ff537601896201f8b98007ebf007c118003378901725601ff6d1c0001f5ec019243809ba280fffff572601928501f8bcfcc00001ffd164c065d8c07ffffc3a100c2a100fcf600fa0e00fbaa400a9c200f8c630f000003ffba1480ab1900fffd07007d21580498d007fffca380191cb80a42b80fffff974801237601fffff068a0270c403c,0x58ee000df86001ffd8dd0065d080700d8003fe9cc0001ffd15e004d09807f963d8000f80f800fa9bc00acb380c746001b065980000fff069202c4f003fe6f007c74d8001a9c380bc9a00ff85cc001f6b58007e096405d52007fff75ec000cd16006114807dd830007fff86006c4f002a4d003f8300ffe273000cd094058a4c07978035ff8a6000007ff769021372401ffffe5c01a29c00b9a300ff4858000fff24ce03284a03c,0x7fc5db0006f8d7600003298601376401fffbac03468901362801ffdef000ff35c01c9a100bc1900fe7c03ffb03800d0de005610807f7300695803f13f0001ac2480a14b80fff6f60007ff549601457601f3ef001ffd96c0072e60426b2403ff97007fcc9b0003769021763401c0600de83000728b000e306001b11a00b94980ff5ec01ffe25d80525d407f8cd6000ffa38068ed0032c9003fff7c98006e5120326a803c,0xe10460003ffa1c480cc1b00fc44aa600000fff308c02d0e803e6c0c000fff306e02ec4a03e403cb00000fff286042725003ebb00ffedd803926801253701fc9807ff726006e930028eac03fe3d801fedf00e49d005a1cc07c10fc0007f9d9800d8de40590c807e75c007fb3c03e6d28030ca403ffffd1894059e5007ffff9b4c00b19280fefc03fd72c006acf0024f0803c,0x7ff9fc09c00003927401682301ffffe4d0e0272e403eb700f903003d0670001a91c80bc9180e1230006215a63000000ffed30043286403a58079b0c000ffee90c02ae8603fff24dc00192bb00bb1200ffc212b00001fe2ec00e10e40518dc07ffffb22c80a1ac80ffffc3a560000ca19406109407ffffa29400cbb180fff26007faae00e519c0619c807fb54c003fcacc006e72a024a8603c,0xffb36e000d99801b41b80a49900ff219380007ff967801472801ffe0d801a993009c1200f6ce001d34c003e51803e5308030ec4034]]) (by decide +kernel)

private def q150 : List Packet := ([0x46113210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v150 : Ready 0 q150 := playPackets_sound (bs := [[0x1ffff80bc0006ce900290a603ffffdc9640650e007f8e600fff2c8042904a03c43001fff8d0f00000c99d006560807f97b003fdc70068eb002d24a03fcf7c007fde01f325801974501fffff26ac02d28a03ffd9e001fee4c00d9d0085d52007ffb03001e7c03643801437501ffffef0680286c4039a38007ad58c0000fc57660000c98e004ca1407fffedbc006e4c802ce6803c,0x1cd3007ff7f806f28c028d2a03ffffd949c04a19007fffd0b70006a6d202e84a03fffef700ce52005ce5407ffff9c3480943200ffffb9e00dd0e004d20807ffffc9bc00943a00ffe93803e728c0270c403ffffca11804a55007ffff923b00924280ff68fc001f7b807cd0a0064dd407fcf600fff04ec0330ac03c,0x17601a4de700003ff994b80943380ffff963003387501698201aaf003b739700001ffe5c8c05160807ffffb29b8094b980ffff2237c00006e4d2024b28035fec001c93003fe0b006ea52028d2603f6300fd81800d80d8001ba9c00b13a80f9c0c003e02cc3800003367901736801ffffed09202d26403ffecc006ca600337a1660000070e804252a803e8b12c0000ffed2ae02b06403fe1601f607cb8000069270030a6803c,0x7ff6700706c00d8a24064d1807ffa89800624c00d611c0520c807fd2c03b9c01aa5e000cca1805d8c807ffffc1bb00b92a00f8d028e00000e12c006977e0003645701824701f3ae007ff0a3001a9ca009aba00ff82c01ff5b001f786501394501fb58a26000007ff253701842701f076c001fa636fc000019b4380c92180ffe13b000d8601b42380b3ca00fffcbef0006c48a02872403fe178019a600ca352c0000728f0032d0e03c,0x1cc020cc000007c5f78001ac3480a4c380f853800fffda164065d2007fff3c003ff921c00a4bb00ff6af8007cc7801f732901376401fbcb001ffebee001ca1280c12a00fffbf00dcf801a9b400abc300fa13003ff8a46000d50a404961007e9770007ff952701368201fecf803ffb9cb009a4280ffec03e67c00d618805cd8807fb3c03e2b6003729801749301fec300fff9d8006730a024ae603c,0xfdffe001ffdef000e48d405e61007fc5cc0039ac01a1516c00003738901469201fffff064e02c4ea03fffe3c58003498301698201fea300ffeca50028e6403e922bee000003ff9b2010939c80ffd46007ff456901836201fa468e00007d53b0006f2b0024ce803ffffde4a005649007ffffae01b24c0093ac00f88e00fffd18e004951c07f9de00fa5c03e52a802ac4803c,0xfffd6346000070ace026f2c03fe4601fe8b20430c5203ffffd19e004d14807faae00fa5b70003ed08e02ca8e034]]) (by decide +kernel)

private def q151 : List Packet := ([0x46213210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v151 : Ready 0 q151 := playPackets_sound (bs := [[0x7d3807fbe600fcb1400b9c300ffe58c00f7380194ba80bc1a80ca3006117c000fff2c4802ae6403ffffd2094051cc807c2ee001ffe521404959007fffd50e001a33c8094ab00fffc02c007e140c84de5007ffebb00cca58059cc807fffcf601c92b80aa1b00ffb7806d898003e26cf00001cba010cb1c00c2bf0006732b06000003f25d8003286701389601fedf00ffe490c024b2803c,0xfd49f00074d7000f2601ba1280bca180fffff427501468301ffff2b3f800066f28024b2603f8060f00000ff4718006ac8e02ca8e03449600060970c0000fd122c0003274501296301febd760003ffc2b100a3a900ff4b530001fe705c000d0da0061c9807fdb600ffee7080326e803ffa19c0037130019b2810ca4300e1fe001f7814c00003ffcac3809bc300ff19ad80007ff5c03364701498601ffff8d8064a8e02490603c,0xec300fffcdd2005e4d0073300ffcde000f36a5800019c4b00bc2b00fb27ad600000c8c6001f3c03975401963201b93003fd5f6001ff2e90032ec803fc51c5800003ff94ac009c9200ff7b807ff539701782501fffff0e8a02d2e403ffffc9618065c9807fffd4cc006f29002b2e603fd4601ffb9c00dd21405e59407fc8f003ff19f000668ce02846a03cf807ffe3fee000068cf002cea603c,0x1fac1800c01c4c000072c4e02ec4803bd7800790a87800003f9300fbaa48091ba80febfbcc00003ffc4a3009c3a80f92241600000ffe4a8e0306ac03fc03000fff695c000c8e1804a11407256003af807cdbbf0000684b002b28403e044d3800003ffbac180923180ffb160070180377c01a1c480a2bc80ff11c01d2c03fd14a006099407fb2d800ff358f0001aa3c00c1a280ff1cc01fe843000e561c04d19c07ce04b600001cedc0031818006f2a4030a6403c,0x3ffff937501372501f3b2e8f000001f25800fa4ab80acb200ffff9ac900a3b100fa5c03fff694501849201f59c01e6c03fd9bd800191a480cc1300ff99807ff586901532401f62c01ffcde0085d5a0063e6003d6c01ffcf601b9cc00bca280f8ee00fd7dc0034286018764019c3003fd807face00e1e5804a4d007ffe10870000cd09c06490c07fb4d35800001fa5960007046e026d2a03c,0x1f0601ff5ab000d4a6004d0a007ca0560001f598c001939b00a13980f99600ffecbb2c0000de550061e4c07ea1801ffcdd8084a11c0604c00ee46001f2cc3b800006a85202cf2803e09d7e00003ffa9c010cc3180fa8c03fff86250176430188e00fffd09801992b009ab900fdc600ffe75c00e19e40495a4073d80350b001fc600ff584701645201f89c01f5b8062db380003689201584201ffa3e003fd7b007250c032c6a03c,0xff5bc007d92c700006e48c02712803ffffc90e405e60807ff446007765b0000d225c06515c07fffd88c00726b0031248034]]) (by decide +kernel)

private def q152 : List Packet := ([0x46313210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v152 : Ready 0 q152 := playPackets_sound (bs := [[0x1a600fffcd1a405a0900703c00c568c0007404c000d2f1c000686c0426a8e03ebb00f8f007ff349601729401fff80f003706321629501fffff246c03304803e6b803ffadc03926801928601b626000d67c006edc00cd8d80019a9300cab900ffff9ff003476501746201f47b001f3bc01924480b2ca00cb6d8001ce64c0003ff9a4480bb4900fffff9c03983701857401ff0bc00fbcf003f2c8a02b2c803c,0x1ffffca9a00c39200ffaee007fa6f800e49d805c8d007ffffab1b80934200fffff346501934501f3d807ff1cc01a99400ba4100fde47980000c03e0018802580000d61008651cc06eb00ce8c580001f50c003c818006487002b25003fc3a0e1800001ff14f70000de61805d61007ffffac2010cc2300dfe01dfd4300003ffc4a810bc2810ff446007ff678501987501ccc03ffe7c0349e006e73003092a03c,0x7198003fff273501896301ff71803fe4de004e4a007ffff0b000e15d806258c07ffffb13c00ba1a80fffff698401769201f7b2f76000006f700cde427000006a86042a86c03ffffd51d804a5cc07ff8d18000f801fc0003279801834601ffe6601f275401873401fff99600fb994809ba280ff0738007ff489601487501f7c98007ffe4930026d0a03c,0xe837000fffdac00ce558048d9407e3b007ffeb2ec02b1240387e007fffdd4980588d407e6601fffbc9b00b19200fcae00f4b801ffabc00e1a4085961c07f96600ff7cc01cbb280c94180f6070007b277c0000fff0e7202e4a803ff784e0001f91e007de550850ca007c3cb0007f8e7f8000d261805658807ffeb4dbf800003273901836201feb6df80003ffc39480c2cb80ff6f807c50b0006ed30030c4e03c,0x1fdef003ff9abc00c19280fffec9ee0001b39400934b80ff24b0003ffc93b00a42b00fffff672801498601fe12c00ff67e0064af202a53003ffffcd1e0048d9407fae01ffd09c00726900272ca03e1fcc000fff600e00006473003286e03fffeff00e25008549e007fde3003ff91b280cb9900ff6f807ff962701785301ffff67e006ae4c0330c803c,0x1cc003feb3f8000075f803bb2bc00019229809b4900fe719ec00003e5f360003723901583601ff5e9180003fcfce001949c00941a80fffdd601f764901683701ffffe6512028e4a03fcd6c007ff857901759801fe39803fe41801cb2280c2c900ff67807ff489601956401aa3003d8c6e00007876003eace6032ae603073c001f3f003ffbc9280ac3200ffff7e01aca40091ba80fffec01f360600064d0802ae4803c,0x3fffca94009cb900f8f26000ffce3001c1cb00b3c980fffff853901543201ffff3af8006ea604292ac034]]) (by decide +kernel)

private def q153 : List Packet := ([0x46513210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v153 : Ready 0 q153 := playPackets_sound (bs := [[0x7ffe6cc580000ca0e405498c07ffffacba00bab180ff44c003ffa31400b21900fff5f00e12b0006692e02486c03fdb2c007fc9d800d95e005161807fa0fe000ffea50c02f26403fdf0c007e5ac007de4a004e25807d330b600001ffc9618054dd807fa8600ffef280432b0803ffffdd51804d18807fa5600fcde00fa49c00ba3100fc75de0000fff092a02ed0a03c,0x7fd806cf00fd6c63e00000e1c9804d65007fa81800f95f800d9d1404da1007ffffca2c00b94280fcff003fff758021756401fffc8f003e46ac02472803ff1f801fe3b803736801824501f02b8007ff983401369201fff99e70003496801692301fbc030d9c001ffda4a006518806ba98003f391e00007ff742901657401f897eb00001ffc8e18065d5807fac1800ffe6f3003286c03c,0xe6b0006a66003ffb9ac00a34900fcfae000ffe506e026d2803e00df0000ffecaf202c6b203546007ff6003f85860003950321529701e4c0309e007ccddff00000708d20328d00305c01857c0035de00688bc000d1a5405a10c07fffa6e003e8a6e02f2c603f17e003ff95f800cde10060d9007fde36000f01f8001ec06300003896201675201fe8d803fe53801bb4c00ac9200da9b0007ff01f001f347601823401ffffe46ce032c6403c,0x1fd5b003ff485c000704ae030d2603b660060944600003247001ee198000ca16405a24c07fc25b0003ffc3ca00c24900ff205c001ee600ff385021685301fef6cf0000ffd47e00064eb002ad2603ff6dc007ddb801f539401863201fffff270a032a6403ffc38c0007fd3dc003748501958201fffff0a06430e8a03ffa876000d7925800019bab00cc3a00ffffa8c03749601329401ffcf00ffeb08c02a52803c,0x1ffa0e007d1ca006259407d29f130000062d803494ff00001acb810b41200ffec33000c0685c00006cae402d0a403fdb2c007ff457321345201fea300ff768901357601f85e007fff2e70026a8403fc2ec007ff9236018475018e8c003bde007ff627501392401f308b93000001ffd21e406559007ffff94ab809cbb00fffff864021234501f04f001fa114f800006e6ca02e4ca03c,0x3fc1807fbfc03247801462701ffffef12c02a90403f9f00fffc9d2405916007c86c600019a4c0035de006a84e02c68403ffffd619c05d0d407f80f800cfac007a8c00ce5c08589cc06df3000e68fd600001f2cc01f729301943201ff1d803ff0ec006e49202685003fd7d5c0007fc85e000d4a6005908c07ffff618019bca80b22980fcae00c4c98001947003692401479301f24b001ff66c00cbf006f04802ae4803c,0x7fffe8cb00312a403bb8072b505800003ffbf006ac6802ce4803e14f8003e53001b55ec0003572301385201f4def0001b0c03f26d0032ec403f677000ffef3c00d08dc0551c807ffe8f001edd860000dd5180524c807c45801ffe516005960c079f00c12f700007fe6c03352601863501d6e00fffe149c05a24807ffff944b80992380ff06e007ff286701268301ff0bc00fff04c802f0a803c,0xffffd18d405a5d007cbe1c0007f8f9800d8d5c0548dc07fffade00340c01c21810cb3980ffff9d801f324801395601ffff3c03325801492301ff8b780032b30018e2ddc00003264701584201ffff13f70001cac380a3ca80fe900c0003e44eb0000e249805c8d0072b8038d3e000793c00d25cc0006650e032e6803ffec3c003a31600070c72024e6803f1b00d9f0069a75c0000d8d1405508c07fded8001ffd806f0ac024e8603c,0x38c9e000fb89800da1d00525c807a700c2e38001f59180064c72028f0c03ffeb801ffc0f000d22540615c807e33300075b803e9d6003a58068e520284b003fde1c007fbac03246701789401fffffacc001a94b80c91a00d57006cdf6c0000ff6efc001c21810cbb180fd34d1e00000ffee8b20246b003fff9600db0e00191ba80b44980c45801de1b0003ff93a480c2bb00ffffaec03732401369201ffffd380670ac02cf0803c,0x773c01ffcba7300006e69002a84603fffffd803374801943201fee8c00fbdc0328c01b94c00942b00ffaac01ffe0c9005a4c807ffff9cb380a3c300ff51831800007f82bd8000c9a5c04d5d00661b000fb930007ff674901495201d8c03fffe72d002d26403e3a6003e2b460003764901396201fea300ffe46ac032ae803e93b60003e78e003598301672301fe88c00fb97003ec8ea02a52803c,0x7fffd18c001c3b20094a980cb30066142600003fc93801ab4980a31900ffffb29800e4e1c064d4807fa7598000fff3e0068d2a02e468033cb600071c28c0000f8bb003672801759601fffff30a802e906039730018c8b0003ffb9cb00c32a00ffa118007ff1ae000cdd64058d2007ffff9a13809cab00fffff457801863501fffc583700003432501678401ffffe708a0304a803c,0x1e09ee0001aec0360eec00019a9380c13280ffff9ae00ce0940551c807c941c0007ff479801459201fffff246e02708a03fee9f0007276003fd18e4061e5007ffffa2bc00ab4900ffa5807d8b007d5ce405d89407ffe4aac000e4ca005cd5007ea378001b1600fce01bcc200c34900fb09c003e476780003326701853701fffdbc03e648c02cf0803d56006ff00ff5d806b07202b30803c,0x1fcb19f00003ed7803e8a7002930a039ac01d050f00003ff9abb00bc1900d95801fc830003ff9bb400cc1280f810693000003fcd30070cb202ec6a03fccd801f1fa3a600000648f0028e4c03ffffca1240509d407f8cb800f9ec03f284a02926403fcd6c007edf801f926501953201ffff00fe000712ca02724803fdfce001fe0a6003253801376501fea66003f7807c68f80003934701723601fec2f8003fc3b006d09202f2a803c,0x7ffc6cf4600000d965c054d8807cb8c007ff46f8006ea8c028f0603e6ebc000ffeaeb8003456021459701fffc53c003eae90026c9003ffffd18e005609c07ffffbc3180caa100fffc980fec0000068f0602b0e603ffffd225c05d8d407ffec33000fab9c00b99300fffc29d8001abcb00c32980fcc0c003ff09e001c34b80cb1a80fffe8c7270000066a9002a84c03c,0x1fa81800d0c98001f453701783201f9bc01fe60c00e08d806191407ffe01f000d14d8049a1407fb0c03ff807780001ac3c80ab4100ff00b001f05b2f800006e6b00326ec03ff2558001ffca56005225407fe6f003fea7c00726d0028b0403febe01ffd1d60060a5c07ffff934280ac1900f822de3000003ffbaa480ab9a00feb230003ff94bc003684901892701ff5ab000fa8c03e8ad2028ace03c,0x7fc4a5800192d960000d099c051a4c07fddfc003fd1803ef26c02d2e803e63c00ffe70d202ea64037ac01fff8e600d1660055a0c075b803ff985800f91ba00cb1180ffef3b70000d624c05e10c07ffbd9ac000193ab00cb9b00fcedafac000003ffa2b010b49400fa3ac003ff81cc003749501893201ffff7cc01ab9400ca9b80f260183f30003ffa2bc80cc3a00fffc92c00724b002486c03c,0x1fffc81801cb2400921b00ffffb54c00328560184360185d800c8a4e780000188b003d5e006e87002a48e03ff4e01dfce000f76eb00007128642ed30037bf8007f375f00000fff26ae024a6c03fff0e3c001bac480b3ca80fffca3801f534701396401f29b001ffade003e873002846c03ffffd1d600520c807c1f96c00007ff526701487201f761c001ffda0e404994c07f8007c0003ffa6003eac5202f29003c,0x71059758000007c104c0006e8a642d0e403df80783f9c0000ff66600706a042c52803fff76d78000650ac028d0a0331e0061ef7c0000ffafc01c3a010b94a80c4f80187a6000fbb801f97dc000332560159720182d700035bd5dc00001f0bbbf800006907202506c03fffd9c01f532701984301ffdbf801b5d5b00003794801839601f949800779e00316be0006872c03246803efdc00e1f801f9348015823019de00f2f007ff283701923701f88f8007fa5c03e64f00306ac03c]]) (by decide +kernel)

private def q154 : List Packet := ([0x46023210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v154 : Ready 0 q154 := playPackets_sound (bs := [[0x7e1fc00ff03e00692d00284a603ffff600e0293f0000068cb0024f0c03be7001f44c003fd4e6004e25407fb99800fb2af0003497801487301f746007fbe9800c8830006e6b002ea4c03e4b803ffe8600ca51c0651d806f580313e45800007fb57003523701562401f5695700001fa3807ca1a405659007fea3003fd7d8b000070a8c02492603fe8e01f156007d4e00865a1c07ff7e00ffc7c01cbc010c21b80e2160019251980000ffea4d202492e03c,0x29bc003bd8a600007fe5e00cdd8085896007ffebb00cd70068a700246ec03ffffd648c05524807cfe3b3000007ff045321928401ff37803ef00e0003798301598301ffffeaed202924a03ffe16001ff4700d5a500564c807ffffbca280b23980e2fc006d46003ff941b80949a00fff4e007fd4f800e0dd8065c9007ccb30007fa39800fc1ab00c32980fff890c000cf3e3000072af00304ca03c,0x1ffffb12c80c49280fcfec003fc0ac007e1e5805cd140689f8003e9b001ffdcda4061d1407ffff932380939a00c56c006106003ff00b0007085202e90403e63c00fb30b70000384970143570189300325ed700001ffce59404d09407f82e00fff0e5203250603fd18035b807e4ac007d189c0591c807ede018b600ff47e380006846e032c4803ffc1600f9fe59800001acb190932380fabae4e00000fff30ae02730a03c,0xe16c00ffe39803425901327401fadc01ffdee01b24c0092c180ff9bc01ffc95a00590e007ffe8ac00fb1a400b42a00ffff0601a1ac00c31200fffff9b003879021973501ffffc278006c71203304a03ff8d30034db4c000192a300c2ba00ff7d43600007f96a98000d9cc086609807f68914c000007d849e0001ca9810a4b400ffec300ff738501786401fe2c7000ff51806d0a6026e8403c,0x2738007cec00ff42e0064d0a02f24803ea3ac9800003ef2e003276301926301ffff4b8064ad002c8a603c9807abb000ffea4d002d26a03e2b6003e0dc00ff534801879401f9c05f00001ffe0c9805260807ff5b800ff3df001a99400c2b100fb4178000fff7a98003926801864201fffff0d2a02c72403ffffd65e00499d407ffe9c560003689501592301fed42b0000fc6c03e512a02b12803c,0xfff9bc01c24b00cc1200fffc5d801f532801784501fe5867c00001ff0aac000da16406114807ce1801f1d3001ca2b00b93280dee0196fc003edfc00facbb00b93200fffff837501284501efc0316f8007ff275801658301fecbef800007ff439021253601fefc01fffa13400c99200ff842c001a85c003e69120270f203fdee01f5ec01f524901432501fffff398007284c02704a03c,0x1de94f00007fbcb800e499c064c9007e83801ff8b803587601485601fffc830007d254084ca1407fe99e000ffec4ae02a704034]]) (by decide +kernel)

private def q155 : List Packet := ([0x46123210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v155 : Ready 0 q155 := playPackets_sound (bs := [[0x1fffc19c006850a0248e603fa318600003ffbc2c80ca9200ff94e007ff368501578401b8e00d939e0001f9ac01ab9480cb9900f4e01e0bef00003f43c4700000d966004d21807fc938001ff5af000e1da40648d807ffff923480acb200ff72e007fca600e4a1805d2480737803df806a300f6b98c00006e64c0308a603fd77801ffd580c858a5c07fffa9ec000e195c05964c07f953003fe90c006f2a642ca7203c,0xd8600651c00d4b00786ee0003576021649701ffff49c01923280942280ff03d8007fd07003568401456201fffddc03e648c02d0e803ffa3c007357000c4f8019aa380a1c900ff032c001ffda5500650c807ca3007ffe898006ed00426b2803e0a6003cf80639803532701296301fa3807ff549800664d002ac5003ee99ec0000fffc98e00590c807fca2c003ff1dc006cea8026ac403fef46b0000641803688b60000712ac0324a803c,0x1fe2e00e17801fe49300330ac03fccb007fa00e000dd4a005e55007ffffba9200a3c900f8dc60c00003e8c01f753801589601fe69f8003fd4b006652e0330ca03fffffce01a2c810c9ab80ffe8c01ffe11d805a60807ffeb5c00032cc01fd46006ca4802ae8603eab803ffcee00d5d20059e5007fafdf0003fd2d30006d0f202b0e403fdc7007ff732901783401fe7de003fe030066ca8028e6403c,0xeb420e00003ffa94c00c93980cd5e001d96ac0003ffa91b8091b280ffff9ec03642301489201ff9300ff7cd60006e8604330c8038778007fff2ec0426cea03ffff966003957801874601ff9418003ffc2ba00a39180dfe01ddc4cc00003e40ef0000d20d8065214071b00e1601ffa43000e195005d4c807ffff923c0093a980ffeb3001ffd161c060dd807fffd1b0072b0c02e84c03c,0x1ff369580000ffe90ec032e8c03e483000fffd18e00519d407e5e5f00007dc6177000006506802b306035d8061138003ff9c1200ab1900c51600180fbbc6000000f963003e6c804330ac0375806dcd60003ffa4ac00b21900fa13003fe18e405cd0807ffff92c480b1cc00ffffaf600d5da006496007077000fe59700007ff385021974201ffe01b0000ffee84602c6e403fff45d8e0000652d00326ec03c,0xff83fdc0003875901278301fefa1fd800003ffab4c009c1380d1ec007a7c00ffe6eac02a50603fff7801f52c01f649801937401b3c03fffe8f001c33c80c9b400ffffaa3003547801394501ffffea8e04264f003e2858003febf007c9d14064a0c06d9d8003e08cb800006d7803709800648f202a69203fffcbc003e486c026f0403fdafd8001ffa7c00d4e1c05165807c49801ffef2c0070ae042708e03c,0x7427001fe52f000cd900859d5007ff62c01f923801549601f5d807fb04c003ef27003286403ffae96000d8b9c0006b26e02f28a034]]) (by decide +kernel)

private def q156 : List Packet := ([0x46223210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v156 : Ready 0 q156 := playPackets_sound (bs := [[0x186019019ef6000000fd07003687021529801fee7c001fffa4bc00cc3a00fffd2b007dce50058e4807fe1618000f947c003eeb26424cf003fffe6ac00d91c0849a2407fa176000ffd63001aa3c80921c80fb54c003ff94ab80b39200ffb8c01ffd59e40651c807e9d801ff390d80003f2ae042904a03fff72cec0001bc2480a43380ffffa0e00c9da006521807c3f801f05bee00006a7300250a603c,0x7fffe6ce0428c7003ff925800e5cc0066f1203270e03ece3f80003ffa2948091bc00fdc0bc0003ff9b381092c480fe3e00e3bc0064274ec00000dce5804d60807ef00c1ce0018ee00d0ac7800019bab009b9300fffe47801bc2810b94b00fffff765801675401ffffe865002f30a03aad800658bfc0000d4601fe46f002d2a603fffe32e003745801269501ffffe86d0024f2a03c,0x1fb5e00ffe4e8c0250ca03ffffdd8e0048d1c07c8b0bf800001ffce618049a10069700d3f5b3000007ff324901674301a1dc0030d9bec00001ffdd224060e5807fc9bb00007d1f2c00072a5002490c03fcbf00627c00e56210c0000066d2042a92043fffe78e003348021972601f9b180068818003a6b8006ec604290d203f106003f3ae003578601258401ffffeead0026d0403a3806dc3000f927003f2eac02864a03c,0xfc13007fb16001ca3380b41280fffff654901639801f0fe007ffe4870030f2403fe6b007ff950321763801f75807ddbc00609a780003473801862501ffffe6c8a02b06403e5c01ea68c0003836007e7360003234901589401e4c03b11f0001ffb3001c1b280a49a80fa1e00ff61807d24d404dd5007ffffca1280c4b100fe0d5bdc000003fd650084a5d807f7e01ffd20cb000064f3002ace603c,0x55e0069700fa26c003867501745201ffffec52e030a8403fc3670007fb27c003456801642501feeb00fcc7800fb2981092a300ff0518007c10ac0007f5c00d4dd8049254078b80390b05c00001ffbcc00dd4e404e51c07ffff9234009cc200ff2e00fffcdd240648d007e84cc0007ed9801b9ca80ba3100fcd600fffe091c0660d807ffe87803368201475201ffffeae4602d30403c,0xffffd25a00514a007f8ee00c1b801d463f80000ca55c06250c07f9a4f0003fc962c0007124c02648a0385806ef22c0000e41801d5fc65800000e410c84e5c086e36003152780007fc6c03972601326501ffff0ec01934380c9a280f999b0003fff847901497201ff01803ed5c00c5d8019c9300a92180ffecf00196cb00038c26e00006730e0286a4033fb001c893e0000fff128a032c6403fd1b007f9e1c003756321256401fffff270a032ca403c,0x3fffa5c03879301793201ff41c00ff0b60072a7002b2c403fdd601fe016003632901839401ffff456006e68c02b06c034]]) (by decide +kernel)

private def q157 : List Packet := ([0x46323210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v157 : Ready 0 q157 := playPackets_sound (bs := [[0x3fbc0394e007fbac03498501529301fe943000ff2bc01b2c810b4a400fa22c003fc50dc0000d1da004d9c807ffffc4bb00b92280ffe0a3000cc1801ba4300c1b100fffff735901495701f57d8007ff453701278301ff86007ff435021489201ffe7c00d4601b4c180ac3980fb5064c00003f3900f00000ca0dc049d9407ffeb80612c6700000e5c9404d5c807fece00ffee53002650a03c,0x7fdac00ffea49002b2e4034b8070bf8003ffa11b00ab9900fffff759801947601c41800d6e01f44270001b04190aca380c80b0006a7e003efb130000ca1580548d807ffff94ba80b9b100f86c007e89df00000ffe4e8a02d12403ffffe41cc85d65807ffff91b380a2b980ff19c01ff4700e164c055e48079b00fb5c007ff928701639501ffffead2402f28403c,0x1ebe01f666007fabca00a39900e0300621c00feda9e0000cda50065d500688180031271cc00001fe45c00e10a406590c07fd606000ffa0e006d27003072403fcff801ffd24e0048d9007e0b007ffeec72028f2c037cee0006c5e60003ffb2a480cb3900fae01d54acc00003f9b00f91a280c49a00cc1801ff13803fd1ca405e10807f977800e51b0006eb00d25c085a14c06d78039e460007ff528601437501ffffe46b203128c03c,0x3fffaec03935601695301f1f74600006dd7000c220c0006a92c02c50603f6fc00ff968dc00003798401975201ffff57f8007092c02c92a03e15ac000fff2f0043304a03fd9f007fc2c03875901785601ffffe9270026cea03f97803ffa416000d5a60050e5807ceea2c00007ff758021536401f39c4c0001935800ce9eac00006ea9202e70803fff50c01f942801584701fff813003e8e72032c4e03c,0x45f800c53d0d800001c5700384d80066f2802930403feee01cb5800d0eb0006e6ac028b0403fef538001fe48e003278601372401ffffe08c642c4f203fc2d801ffe5ca006251407f2470007ffd160072cf002cb0e03ff69580003ffdee0019b2c80b12380ff3b003ff9cbb00944a00fd6600ffe69803495701896301fe4b803ffb39400b41380ffff885c003327401675301e87800fbec980001f3a46000652ca0290c603c,0x3f92b001ff6300cd59c049e0c07ffffbb2480b49c00fffff493601837201feff58003fed66001c29c80a9b200fe10f0003ffcde00e25d804a4d807ffffc91b80ca9900fadc03fff723901943701ffffe526e02a72803fffe54c00dd96005a51c07ffeb23000d8a1c05d8c807fdbc03ff51801b49380b42180ffe0e7000eef006a6c403126403c,0x1fffd5700704f2032c8603e871c000ffe65803294801479201fffbfac003f2ca8028f2603fd67007f3784c00006d30a032648034]]) (by decide +kernel)

private def q158 : List Packet := ([0x46523210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v158 : Ready 0 q158 := playPackets_sound (bs := [[0x2360195e00ffd678000c8d64049d8c07ff09f6000766460003534901583901ffda930006df00d5cc085a1d007ffebddf0000d1e18055d18060b803919dc0001ffc951c0654c807fc242f000007daf007d4a1c051e0c07e8651c00007e9972600001aa1810b29400ffe4a7000c58e001bb14009c2a00cfec0071607e00003ffab4480bca300fffff435701974501a93e000da870007f9d801f435801589401adc030258007fabb003ec5300284ea03c,0x2460184f9300003ffab2190b44b80caf007fffb6a2700000de09404de1007fd1c03fa57e0003867401986301ffffec84a02712403ffffd59e40655d007fd07003ed5e003e84ea02912603ff4418001fd3e007d940c861d240622b80030c16c0001ffd0a5805098c0723c00ffff93b180c49180fbe7003fde4d805e09407c67007ff268901235401ffff3d80706e802eb2403c,0xfe4601fbde007c9d18049a4c07ffd73001a5ec003783021583201ffff7b8064cb20312860305c01f6f760000f92cb8000dce6006610c07ea3bf1800001f5b807d4a5c06098c07fb37c003e49c00fa29b80b1a100ef46001d8b003f8300d49e404e15807d09801f89c01bac03724901245601ffffec4f202c93003fe1601f3d7c001c39200c9a900ff026007ff297501825401ffff64f80064e6a030ac803c,0x1e700d4a6001ffdc24c85261407fd43c003ffb22810aca100fffff537801326701ff6300f4e01fead0603072403ffffda0d0051d8807efae2f000007ff493021897501fe3c58003fec66c000706ca02ae4803ffffd0da405c9a407ffff9cb810bc9200ff45e007f99600e51d405589007cf7c006d6b000d2db380001a13b00cc3a00ff43c01c1600c53f000652d002e4ca03c,0x7ef9803ffb9c8109b4b80fffff423501952401fb18c001fff76c0072d0a024d0803f6f00fffe5803437801293701ffffe8e5202ea8c03ffb9e00d2e01b3a480cbc280ff2fc01ffe7c00de4e005658807fca600ff7cce00064af00330ae03ea216d8000031fe0075e6003495801748201fef058003ff932980c2a180fffff468501827401feff00ff4b80706e042e4b203c,0x3f733001fef1b000e491406249007c27801fe6598003ea8d2024e8603fffe0b18003827501689301fe80bb0000d0f007f934a80c13980ffff1f007e12540625d407ee0f0007ff735801962801fffa5c03e4a9202c50a03ffffd700ce2408649a007b4b000e20c007fa8c03392601489201f4df001fee87002ea8403e566b6c00000ff7b806c6b002f2c403fffe86f202c50803c,0x1c13007ff91806652e02b30603fffead00426ea403ffffe58c08565cc07c937000624c00f8e2e00019c2c80a9ba00fffff397501862301fe59b000fad852c00003469801864201ffff6b6006692e03052c03a0700188c6000f8547300003928501538401fbed7ec00001f6f04300001c1ab80bc1300dfe01f0038007d1e5804e1d807ffff0601934480a12b00f9e013600000ffdf58006ac8602e70403c,0x7ee1f000fbf007fa6e0c00000e4dd405a48c07ffff922980a9c900fffe8e01f894501287401f9b2a600007f1af0006c6e0426cf003fcbf007ff5c03753901259801fe8318003ee3803642901527601fe45c00ff631e000650ec02690403ffe75d80001ff001b0000e591405da0807e27007ffe4ac80326c803fff0ddf0001b19400c31280fffff234801893601ffffe930a026eca03c,0x1f38c007e8f006dceb600003527801297401fff82ddc0003524601296401cb700345ec001ffd24940614d007ffff2601921a80b29200fffd4601f562701985601fd4c01ffd61a405224c07ffecfc00fca3280ab1900d07006a9879c00000e8e01f528901248501ffffe652c0286ea03ecf00ff0ec01f256801753401ffffe92f0028f2a035c160007ffe4ed0028ac403c,0xffe46001fec0e003962301463201ff35f8003ffa0700068a4e0330ea03ffffde25805d89007ffff8be001a91c009c2900fffff729601534201ffff1b7001b24280b4b980f813ec0003ffc3ca80aa4900ff7b807ff786401942301fffff2c4602ec8403fff9600ce4c980001b42c80b49a80ff3d75600000fde3003e6f300250ec03f43001e98c8d800000ffeac0842e4d003c,0x7ecbcb0000fff2eb00272ea03eeec30000f7d6001cbf67c00003832901328601f77f90c00001fe28780036729018465018b600d172ec00007c760f800019ba01092cc00de7e001bf398000ffaf806e6a403268403e29600301e00702e003572801864201f347001ffdcca4064e1407ffffa12b80ba9a00ffa8e007fe6c03456801489701ffb9803ff9cba80b11a80fffff943801324601f80c01ffeb1f0006850e0252a803c,0x7ff8bf800d1c9404e10807d700c4ea3e00001fb4fb0001b94280c4a280fffff463501945201ffffe4c6e032ec603fe6ac000ffe64a8030d2603fffe2b600373840179640198a6000fccacf800001f5aabb00001ba1480ab3c00fab5800fffc91d406560c07fffe3601acb380aa3100fffce1d80019322809baa00fa3d800c6670007ff358701398601ffffe780672a042b30603c,0x3f2fc01f0038006712a02ce6803ffffd51a4064d1c07ffdb003fe6f00712ea0324c603ff5c00ffe1d803480321652301fffff080642728c03fffe23f60003238601568401ffffef0b2024f2603ffdc30007ff698501756301a5c03901fcc00001f757f0001b49810b29a00fb5c6000ffea68e03124803fc1b78001f170cc0001acc300ca3180eef006fcc6e00003fc83006b2e602f2c603c,0x1ffffb39c809c4b00f2f0073976700000ffe8d2a02c6ea03fe8d6001dd3800c498019c3c80ca3a80ffc5c01ffe552005491c07ffd43c00196b800d0a1805d94807f4d013800001fe056003765321568201f7816c0001f0cb3c600000646b202a70e037f8060cfeb00000ffeac7002ad2603ffffe55d8050e0807f8b6e000ff75806e6b0026f0a034b807738035ac60007530c700000e1e4c06560807fc7600fff9d800646f2024ec603c,0xfc7300699e003888600070ec80264a803e95e003ffc1cb80c22980c5b006595dbc00000ffe86f0028b2c03049f0001d8c03f0fb000fa94380a92180ff105800797803fdcca005e09407ff09f93800006b12c032f0803d6c01ffd59b0007d949c06561007ffffb12400c24a80ff57d8007fa3600d896406164c07ffffa1ac80acc200fe09800fff89d60003649501793401fe6cf000fc23003e86d002e4ca03c,0xab7c000c096001d6600c470066d0e02b04c03eb3e00305c01dba6000c9520061d8807f85db8000ff43c01c32010b2b980ff51807ff745901568401ff6f00ffea86e03306c03fd9fc007cb40370000070a6e0330a603e6b803ff8f5800c99600521c807e53006c300ff6bf6000724b0026cae03170c001f574e0000ffeb06c0326e803fff7d300192cc00b93400ff12860007f8568ee00000e58e0050e1807c7b2c0007ef00d9f0064b0e02f2a803c,0x758ce0007fb0b00070ea802c86403f396003fcbd801acb200b22900fa07003e30e003f286c026f0a03ea138003ffb44b80c34a00ffff382c000724ae02ce4603fed78003fff601a33c00a14a80fffff985601765301f716c001ffd0a140655c807f81a6000ffe6e4c028b0403ffffd0de405189406df00c7f801fea8c00d966005649807f828c003fd243000686d0028c6403c,0xd300359963600000668f80037f807264e02c46803ffffdd0e4064d94064b8039b0d80007ff962801328401f57349800007ff643701697301fffc8ac003684201854201fffff08ca02d26403fffebb00d8e1c04e59c07ffff9bcc00b1cc00fffe18007fd77003856701964701f49c01ffd95e004dd9407ffe5ec00facc300929a00f9d7003fd5ac006a6e402f08403c]]) (by decide +kernel)

private def q159 : List Packet := ([0x46033210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v159 : Ready 0 q159 := playPackets_sound (bs := [[0x7f4ee0007fff600ca1a405095807ffffeb006eac80312e403fe76e001ffca60c049d0c07fbe600f999b0003f26f003246e03fffb1f00033a6c0019bcb00a9ca00c14c006ad71c0000ffee9120248e603ff6db0000f9aefbc00003735801739501ffff60f8006c528024d0803ffffd649c04da5407d67007cbd801f793601726501f680e30000181d70003456006c7004270a803e4a660003ff1ac0068cf002a8d003c,0x1d6b46b800001f884ec0001aa3c80bc9400e1601fffcb24009b3900d998019e2c60000fbef38000c9d6406092407e2418001dd5800ffb0068b0e026ac803337001f346000e5700633160003947601623501c1b003031c001ff24700284ca03effce0003ff95e38000e4a1c05d95007fa73c0034be007d0d5c05e0c807fb33c0007fb12380cc2280ffdb6007f8a3c003964501869301f3f9fde000007ff548021835701fe7b00ced64c00006492602d2e603c,0x1fb7600ffe72ac024a8c03fcbc3300007ff349601538401ffffbc03eace8028a4603feef007ff435801654201f6bbe0007e570068d1c000fb9a810ab1a00ff116007f9d170003597601392501fb20ff00001f73c0191ac00a1cb00ffc7e007ff469501837401fd9c01fffcb9400a4ab00fffff374501372501fffeee30003742801943201fe93c00ffcf8068a4c02c72a03c,0xffffd4de006608c07fffc9c60019ca8109b9280ffedfc00f799f0000730ac02d08a03fc6d70007ff576801672801fe07b000ffeae50024b2e03fdfe01ffce150051cc807fe3f003fcd5801b1ba809c1280ffa58061ea30000d09a0055d2007fb0c03ffb19480b1ba00fee70038d807f9da30003384021748501ffff7ec003862301473201ffff862e0006ad0802eb2403c,0x3bd600fffe0e5405c8d407f89f003e12c00f994a80bca900ffffa2b400bca300f576001d5600f7c300074be2600003853601942301959800e99c90c0000070bc00d33c006b26042470a03ffffc9da404c95007f97e00ffe873002cb0e03ff7cc007ff524901734501ae5800ecc4b00007ff867901624301f490c001ffe19e405a09007f8ce00fff284a02d306033fe006682bf00000fff308042c6a403c,0x1f93d6000ff773001a34280ac3a00ff77c01ff8300c8e5c06091407ff5c03e5c01a27fe0000d9240865d8807cb12a600001fde98c0001931c00943a80f850b5f800000ffe528e024a6e03f5b803fff268501496501ffcf00ff75600690ae0304a603ffffe619c05661806dd803e5c01ffc925c048e1407fada6000ffee8c0430e5203ffffcd90085a52007fa00e000f9f6c003ef24c02eca403c,0x12df0006cab000ffb57001b29b80b29200fae5800ffe892c000e615c06191407ffffb123809ba100fffc34c006c6e802e8c4034]]) (by decide +kernel)

private def q160 : List Packet := ([0x46133210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v160 : Ready 0 q160 := playPackets_sound (bs := [[0x1fffe6078001b449009c3100fffffbc03784601962501915c003e53d8003174700019b3c00b24980ffffd7a460000cd61c06609c07ffffb3a190a4c380fffd1cc0068730030a4e03fcdfb8001fe2ac00e5e00850e5807d1e003a1bcc0001ffae007cd92405c8d807d944cf800001fec5803926301369201f88e006cf00eeede0001b9a400b1cb80ff4b80693803fc921404a24c07fff6238003eae8642c4e603c,0xe2f6c73000000e743000709360003057321796321fff4e01f197c001a14b00992b00ffb007fef3003890321278901f91e006df00ffff4c001c91b00c93a80d0f007f716001c2f81f000003467501654301ffffee90a02650803fff02b001b3a480cac200f8f070003ffc12380a3c180ffffdb600d1c8c05ce4807ffffba9200c39180fffff374801278401ffffe4f1202468c03c,0x3ffff436701745301ffffeb0c402a6c403fe4ce001fea300da4dc065a1407c1b755c000007f92a480aca300fffdaf007cdd14061e4807f9e01ffcb30068a70028d2e03ffac1800e2f801a31a8093a180ffc525600007d4601e4b800d88dc04d9d007faec03ffb4c1809c2900ffbbc01fff3af80003572901365701ffff601f784501462301f7a58007ffe70ac0250e603c,0x7fff395601276501bfc03a5481c00001ffde560048d9407d4976b000007fb33003635901579401fe51803fca3006a71202530c03e221980003ff992b00a44900fffff327501763201f3b6c001f21038c00001b21c00bc2180ff24e0076d8039b360006a468028c640394c019f5800f8a9d60000c919c051e1807ffffbc9c00929b80f84b003fff698501782401ffffe927002b2c803c,0x1fffd1b00686ce032eca03fe59c007f897f0003385901268501fe60f000fb57003593701529601f7f807f997bab000003675901263401ffffe46c8026d2403f9b00edb007fb99800c921805d91407f9ef800ffec70e028eac03d098007ff54b000324680186320185a70003451580007fbc2a00a4b900ffe8f6003d81c001c19380b9ca00ffffbd600e5c0c8550e006416003fffe6ec0432ea803c,0x7ffd5dc4e00000d908c050e0807fde6d8000ffe84b003092e03fe17801ffcfd70000ce55805650c07faef160000ff6ae0064ac6032a8403c9807f0b000ff05c01bb24009c3a80ff623001ffe1e540525cc07f9a600ffe870e032e6403eb80672fb80003e886003542701298401ffe3601812c003657901629801f14fc001ffdca1804918c0669803897e0007fb778c0003546701684301ffffe4d120290ae03c,0x1ffffcc2010baa100ff9cb001ff2d6003736901932401f76b6d0c000001ffd5e00859d0c07d700ffe59803e528a02906a034]]) (by decide +kernel)

private def q161 : List Packet := ([0x46233210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v161 : Ready 0 q161 := playPackets_sound (bs := [[0x7ffdbf003f0a460312e40335c01902b700003f70f980003965801536701fe2d6c000ff93dc001a32b80b21380fffff793801695401ff7807ff293401523401ff137000fadc03e530602d12403fe46dc0007fc21c003498601584201fff77c007478e0003293601276301fe41e003fe8fc00668ea0250a603ff2601f0830019b3c00a94980fffdcf560001ac9400ba4b00ffc600ff6ae0066a9002f28a03c,0xf7860b00000f88e00e59e0060e4806778037534300001ffe49a006514807fffe1601ba4b00b49a80f860c003ee4760003894501854201fff8f31f00003874601423501f3fb001ffe584c0007124a02a72803ff4e01ffe561c04a1d407e7b007fff12a042692e03f407000fa8378000dc6e60001b1ba80baa180fee0dac00003ed3c00fabcb00c91a80fffff879021278501ffffe7280424b0e03c,0x7fe8e01f367901694201ffffec6f2028d2403fcff801ff20e003375801582701f126007ffd2b001cbc01091c380ff4b807ff3c0363980125380180db00036b2c001feb700d5cd805e0d407fc7b003ff9cac009c9200fffff987501752401f80f001ffe2dc0070a6e032ea803e8e238e000003ffbc2810cbb100fadc03fff497501893401ff9300ffe46ac02a8c603c,0x7e04d8003ffba1c00c4b900fcb38e0000fa85f27000003235801458301ffffec4b0028b0c03fd15801fe703000e1cc084d95007eaae001ff29c00dca5006520807f9f801f6ec01c32380aa4b00dbb007d055c0000ff43f001c11c80c9c200fffff564801954801f126007ff9bc01924b809ca100ff18e007ff756801726501a37c00318d8007ff394021976301ffffe912402ac6403c,0xffffde158049d5007ffbc03e29eb0000dd16405e0d407fce1a700003ffaa3010c2c900fffff938601386501ffffea68e0326ea03ffffda514058dd007f9bb9e0000ff0a7001ab3c00c33a80fffe6601f728901273501db30030c0e7e0000067be003110c001cb2380c21280ffffc3c810b21c00fffff538601943601f9dc01f2bc01fe4e9002b06e03c,0xfdb71c0007d7b007e18e40624d807fffcaac007304c02cea803fc08f0007ffbc03632501852301fe88c00ffbab0003e729002cf2403ef8960003ef700fb4c280a4b100ffffc2c03694321329801fe7ef8003feb5e001a34c00a9bc00e36018b33e0000ffe4872026eac03ffffcdc94065d8807c28c007c8df380001a99380bc4a80ffffe4cf0003562801286301bdd800d6e0199600ccb0072e50028b0e03c,0xe9ee003fd3600390d698000066f3002b08603ffffd4e1006090c07fd98c003ff97006a4f002b08403ffa5600f7e1c000650ca0306ca034]]) (by decide +kernel)

private def q162 : List Packet := ([0x46333210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v162 : Ready 0 q162 := playPackets_sound (bs := [[0x3f1eb001ffcd4a005c95807f9ae00ff2bc019ab010ac4b00fbb23b00003ffc33a00ca4100f51801dde70003ffcb1a80c4b200f6d801f773001f2778000c91d406250c07ffff824190c92180fffff682701365201fe7b13800007ff725601382501feb3803eeb00fc4ab00b9a280e6601d4022c00003ff94b400b11c00e5300762a8e000032ab001d508c0003467021264701feff00ffed0e842e6c403c,0x1ff4b807faba400c2c900fffef2dc00070d2a0328a403d86007bf00f9ff4bc00003732401956201c9be000ff24afe00006eb2042a6e043fe606001ff795b0000e0da404925c07fae5800cb3006e43c000d65d805a10c07ffff94a400c4b900fffe4601f875021478301f0d3001ffd8a1c06595007fe8600ffa3c0191bc00ba1180fffc1935bc000007064c02e8c6032978007ffe8b2e0330a403c,0x7f4700cef00671e003245901724801f20c01b7c03e165c000fb2ca00cc2180fffff839601579401f9c03986580007ff497301687201ff12de0003ff2c78001992c80c39300ffcf8d80007fbbe00d95cc06118c07ff1b003fdba700070ec8028f0603ffbf8003fdfe01932380bc3280fffff456901675201ffffeea6c02d2e403fff47180068e52026b0e03ffa9600f148f00006926a02ec4603c,0x3ffc9c560001aca3009a1280fffff72b000066930026f2a03fde858001ffdd8e406499407fefc0394c01feae08426eac03fd6f5b00007ca3801f548701957301fe59803e176e0003749021627901ff88600352fc001c7600cde408560c807ff1b003fc95c006af30028e6a03ffffe119405e54807ffff93a300934200fff8c01f9d1c001a29380cab100ff38160000fbe7003ef2ca03128403c,0x1ffe23125c00000d22580660d007c5b007fe6c03f2b00432e6a03eb21ec0000ffbee0072a4c02ce8603e77803ff0c00c97633000006c72a0247280351807d7803ffcbac00921a80fffff836501962401ffc170076dc5c0000c8e58064dd806fdc00d15801a8c034f97300001931c00b94280f9636000fa8c03eb30c032c4a03fe530066a6003c9ace0000664b202c86a03edb38003f2cf8003496801756201fed9c00fff2c0643246803c,0x1ffffa3c100b29900ffb5930001ffc9d6404a0d807fdce00ffe4c7002ace603ec0e003ffc1cb00922980f83cc003fff452801523401ff71803fdf30068f120264ae03fec6c007e8e01f728301534201ffffa3f80066b0e02a46e03a9f001903003e8eab1800003832701698301ff380626780036baf8000672480308e603febe01e7c03f4f001a93380a42900fffe77006cf0402b06403c,0x3ffe1f4b80001bcc3009b9300fffff439601743501f0bf001ffd18a005e18807f8ee00ffe6a5202e4ca034]]) (by decide +kernel)

private def q163 : List Packet := ([0x46533210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v163 : Ready 0 q163 := playPackets_sound (bs := [[0xfc7658600001ffe1b000d4a4c0591cc07fb3e00ffecae40272a403f0b00ff6f70019ac200ca1900ff95e000fff018007e5d408525a007ffffb2a400bab200ff4010b00001ffd5ca004961c07ffe8dc00da494060dc807faef003ffba2980ba1180fffff463501957201fe92f70000ff9f7001c32980c4a100fef3003ffb219700003480321493201f4e78006dc3000f81a2c0003f250e026e4a03c,0x7b6c01fe7b00fb29c00a4b280ffe387000d1464c0000686b202ae4c03890600064873c0000d57801ab2c003764901289601f34f686000007fd598001c92300944a00fffff398601628401ffff28e00730ea02d26803f2ec8c0000ff6ae007072e030c6a03f886003e435c000ce61c06095007ffffc13b0091ba00ff3bc01b15800c57fe600001c19480bb4980ff6ec01fe5318003826701356201ffffec5080308a403c,0x1ff1760070b0f0000d0e240625cc07e8f007ff834d80006d0e6030c4603fcb06001ffd255805960807f8ee00ea380186667f000003358901645801ff5f803e14b000fb1bc0092c980fb70c003f77803753801827301f42b7700001f1b003e690e0252ac03fbf00fffd658085a61c07fb1f003fce7e001b39480c22980fffff427601276301dfb00379491800007ff483901567201fffff306e02f08c03c,0xfc09801ff4b00da100860dd007ffbb8063638003972401984301b0c03697f0001ffc9260054dd807378031fccc0001f77b1f00001a9a010b39400de560018738c0003ff924480b1ac80dd0600192b800ff5bb8006e860424eb003ffffca52005a09c07ff31e007826003853601984501fff0cd80003fc07ac000729064246ca03fc96003ffb49a109ab400ffffc53c003658301593201ffffef052026b2c03c,0xff082b00000ffe8cb2028a7003eab46c0000f98f003e904c02f30803ffffc99e006518c07d63cbb000007ea22ef800001aa4b80ac4980fffff369701984501cb7003fff4568015927018a930003a77e0006a300c0b63600001c33c80acc380fb3c03fe700c58e001c49a00a32900ff03d8007fe9cc003936021324501ffe6b0073258003653021742801b3e00c1cf0007fe0c03572801594201f48db7800007fdff000686b2026ea403c,0xd6c01fff8f007d94e405260807fb1a6000f88969600000cdd008594a407f853800fffae0067052032c4a03ffffca1d405e0c807ffca6c001ebb5700003589401278401ff35803ffa49c00cc1900ffb57b0001ffe5520060d4807fffc0670006c6f003308a03fcecc007fe6f00356480187260183ee000eab160001ffac6003346021984021949800c8174b000007d9f007d8d640649a007fb63f0003fd51b7000072a900330a803c,0x7ff8ebc003973021475801fffff0846026ae403ffffe5a0c05610807d4b007ff9c7001b3a1909ab010ffeb807fae01f684901972501fffdb300353300192bc80a9c300ff791f0001ffde1940559cc0777580035a67f00001ff3b803475801362701e4c03f5db0001ffc90e4054e5007ffffb16001c21a80c49200fffdb3801c4930092b200e6ae001a3a70003ffeb0064d12024ac803c,0x7e97c00d03007f9a3400c31180d4cc00693c00fa2b003367501692301ff018033578007d48d805a0d007e29e001ffe5d58065d1407ffe85c00fb99200bc4980fffff534801269401f2cc01fe58c00fb24280c93a80fdf4a60000ffe46ea02d08a03e3a600377c01f9bc01d6e3c0003834901938701ffff483601562401fe9700f9ae00cc9d805218c07f5d6001c70e000d9b0bc000066ad0032b0803c,0x3f49c01ffd20e405258c07ffffaa14809cb400ffffb99c003927601392501f5b807ff4eb00192c300bcb280ffc1807fbcf800d961c06250c07d93c380001ffcde08065d4807f8b600e6f007f9baa00cb9a00fffff847501937501ee600f7800600001fe5c01f532901396801b8d800fb88e0001fe9800d4fc0070a6042b2f003364c001801c003e2c860003496701837601ff11c001f17f0003f30864246e803c,0x3ffc3b006a4d202b08c03fceb801ffde14c861d5007fe3e00fc822bc00003293801342701f35c019b76000e5896600001c83190a38190cfae001a58f0003ffcabc00a4c280fffff725801632801935800d506001ace00fe3006ac604312ea03fc8b801fff1803546901748501fff862f8000cd52404d61007ffe436ec0000dc8d405260c07ffff9bf000724ce02e8ca03ff9f5f00034b18006d248030ae403c,0xffc1600c5b0066ad002ec4a03ffa5c03e4f2c026f0a03e1f59cc00000f90600fb421009b2100c970062aa5f00000ffef0ac0290e403ff80f003a670d800006c86a024f2803f3300ffe6e9202b12c03ffffe1d900624d007f869800fff306c02ae4603fffee38006c46e02eb2803fff4a71c0001ba1180acb100ffe89f80031f977600000730a80250a603fff6e8e00064a720328ce03c,0x1ff601ff8ab000c9158065d9007f9eea700003ffa14c00949b00d8830007ac170000ffecaf002526a03ffffd509c060e5807fffe0d801a19380c93280fff3300e0fb000652b0032f0c031760060b803e45c00d5e5004de4807dbe01ff9300fac1300bb4280fffff576401295301a8978000fa07f00007ff796501749301f527916000007fb7c03756301869201fffff2ce602a68403c,0x40600ff0a70018737e600000dd4d8054e1007faa9800ffe6e5002a4e603eff00fffefce0003759401295301ffffe4cae0312e403f7700ff3d807da1500589cc07f9eb800faaf003f2ec8024c6803e26b9c0000ff762401652401fbeb63b000001c0f00379f1c0001ac3990a93c00e0f58001fec03a5807e3c4c0000da54c04950c07ffffbc34809a4a80fffff387901435901fffff0ec042526c03c,0xfc61501800001ff4e007c959c06495007fb8670003ffc49300a43900ff0fe007fbb7003985401583401ffff84b60006872042c73003ffe16c003212ec0001bb12809c4900ff8a78007fecb1f00003564701832701fef5060003ffb94b00ca9900fffeb300652ec024aec03ff5ee001ffd4a600611c807d95b0007f82600d8c940559080745f000fff55803834501456201ffffec87203246a03c,0xb7806b700ff29b8600000dd5a0065d5007cde9b18000018d66000ef9d8001c2a480cb1a80fffff683401582401ff71803fd807706a0c00000d509c051e0c074700ee7007faa3003536901428501f75807c97006846dc0000e08d0054e4807ffd1f0018dbf0003258701796401fffaec03e68b00252ca03e12c2bc00000ffe64f2024ae6030a46000740e003ffab3c80b1a380fffff378901634201ffffe64b0032ea403c,0x1fff600ff359c001b1bc8091c280f8a8e980000fc2c03432801459601fe766003ee83000e0d640494d007d7601ffda54c05e14807ff9600fff048a0248a603fffb18075f00cd1a4050dd807fab5800fb7c03f072a02730403ea300fff256003673801482301ffffe724802c92403fc5a6001fe110f8000066f080330e803fffe95803532701956401f3d807fff06ea03308a03c,0x14700ca9801f6df001b39200c39900ff8d807fb3e00d9ce404c99c07fd1e00fe6c03672801372501ff40f80032fc01864b0003832601963401fe2b3000fe90c003e92604330e603fffe766003687501867501d08c0030c26b800007fc1dc003645901985401bcf003076c001ffd09d40610d4061e3c000c3b007efa38001bca400a34100ff418380007fca36000e4c9c0611cc07fd1f800ffeec5202eb0603e939c000ffea8520272c403c,0x1fb9e00ffef12a02872a03f8218003ffb7c03986701657401ff596c000d9e01ef10c0003436801685301f6a1c001efc033fcb0001abc980c1b900fb73ebe00000ffe86e0428d2603ffffd4990050d8807fcd06000ffa38070c6e0264e803d3806a242c0000c15700061f8df00000da5d405e54c07faec03f56c00f9aa380c91b00e03006adeb0000fbfbde600000ca0dc055a080751c00de22f0000648e00333a5bc00001a49280c24980ffc18064b803e492a032e6803c]]) (by decide +kernel)

private def q164 : List Packet := ([0x46043210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v164 : Ready 0 q164 := playPackets_sound (bs := [[0x7e65803fe66019bc280bc9180fadc03ffa5c03964321936201c930035a6c9800007ef178001923280ab3a00f017000646c0d800003ffb1d8001cbac009c9380ffd3807ddee001f867201853201fff80f003ec93002ac8403fc3b007c83c006a49002b08c0373e0065f803ffaa1b00a2b980ff533001ffcd1e404a25c06ab803fffa366c0001a4bc00c3b100fffff396701439501fe69803f4af8003f28a6432e8603c,0x3a67000636546c00000fa0600fc9c380a3ab00fffff598601896401ffffe709202e52603ffffd5d8c0624c807ff7f8062d803846501492501ffda7e00007ff298401364201ffff91e0070c720308ac03ffcae00db3801abb0109ba400ffffca9b0092b200e1601fffb8e00e19e4065d2007ff9600fd8a1b80000f992400c34980ff3060072980349746000066aec0286ec03c,0xf3a28f800003fdc01960723000003657801594301fbc03c5c01ffc9d2404de5007fb3c03feee003e64ce02708a03f8c018fac003ff92cb809abb00fffff876501982401b7600ff23172e000006b30602ae8603fd2e01e270036f44600006af0c02704c03fff4d8e0006056003842501486301ffffee48c02a8c4032d7001b826300003eb07b80003329801753201ffffe64ea0292e403fd700ffe472c0284ea03c,0xffb7b800e4601a11c80a3ab00dd5801c2f003fe118003458601387601feb807ff472801659301f20c01ff9bd4e00003758901784201e9c03d6b780006a58036520980000650ca030e6803f9bc00ffe53080290e603fc1218001feeb00d0da005d0a007fd8c03ffa91b00a41900ffb6c01f59c01f476801465201fe34b000ff295701245601f135f5b8000007ff985021256801ffff2cd8006c69203250603c,0x7ea6b8003fda0dc055e5007fffce3c00668d2024cb203f73803c2d80064b803526901835401ff498007f8cb800fc4b380a4c300ffb7807fb3e00da56005e14c06cfc00c98cc0007dc700684ea02b08603fa700ffe6ac00d960c05524807fee070003fe4398001c31b809b9200fe9874f000003ffa2c810b14c00fbac03feaaf380001c11b00a1c900f6070006d27000ffe8cb00306ca035b7c00183f7c0003e63e003e92c602b26403c,0xfff199c0019c3280cc2180ccd801be600fb97f0003732401345201fe8f6003aac01918bcf800000d952405960c07f88e00ffba4c0019c3b00ba4a80ff9cb001f52b8007c921c04d09807d29801f7870018af9f00003435201853201fff87600f9a2c8093b180ffacc01ffe55c8059d0807ffffcab400942380fffff793021765201ccc03f3300fff2e4a0272e403ff9d801f59800c12c5b00000692a642cf0603c,0x1e1f801ffca5e00610d406b19c000c3338001f55c019bb400cc1180fece00fffca4d40614d007f8a5800fc8c03f052802872403ffffc99e004c95c07ffffcb9400cab200fffff389601259401ffffdb4e600000d9c94059d0807ff59c01aa0c003674021536201ffffe84f00284ec03fc34c007fcb9800e1500855a1c0687803fffea68e02906c03c,0x7edf00eab0067538003945801926501ca70030ec01ffdc95005890c07b98031630e6000007c59a700006c72e03052c03eabc00ffea6f20286ce03ffffc91e0060e5407ef00c2cc0076300ff870321293601ffe8e01d34e000e159c04c9500713803fff2a6006a85002b0c603fe8e01fe056003986401496201fffb33003f268a02cea403ffff1b00e5d1806491407ffa7560000ff74df78000070c6a02a6c803c,0x1ffffb1ba00a3c980fea0eac00003e770e0003428301895301f04f001ffc05660001c91a00bc1180fffeb7007c90e004a5d0079fb8003e5d0b00001fe08e003453801345601ff872c000ffeea4c02b0c403fcc8bc0007bf00ff985601573601ffff247001cb2900c9a900fffcb7e001cc2380b9c900ffff983003532801829401fffa2ae4e00000de4e005920807e3b007ff87780070a5202a72403c,0x1cc87e0001ffdd5a406114807fc2c03e9d8f0000d15a406561807fff6f00fb9b480aca400ff40e007ff537601326501fc1f30001a230031458006d2b002ca6803ffff368c000d50a0048e18079b00fffeefe001a29b00c24900f907b47800000ffe708e02512c03fca3801ffe5960058e1407ff7007ffed25002e64a03fffe1d803972801968701fffff264c0330a803c,0x7ec300ffee492024ec803fffe8a5002e92a031a780073279c0000ffb78070ac04290ac03f1d803fff465801583601ffe700fd776000f94a400c9bb00fffff387601827501ffff3d80708ca024a8603ff1dc007e9a5c0006852e032c8a03ffffc96240619d407f917003fcf601cc1200aa3100fef27b80000f90e6c0003546901725601ffffeaec04284ac03c,0x3f596007ff629501429301fa1ab3c00001ffd9224064d5807fff0c003ffb39c809c3900f917003ffb67003234601529401ffffc18066cb2026b0c030670018411c0003e2b21600003487601854601f7e00e9601f2fc01a9a010b22b80fffdcf007cd1a004a4dc07ffe63f8003426901275801fe77803ff9ba010ab3c80fffff425701279601f3cafc0001fba4e0006873002692403c,0xf601839aec00003fdfbb0006904c02ad2803f64f800395c01f398021657201ffc3378001f296801843201ffff4600c4f801a1b010bc2b00df9f000744bb600003ea17000cc9a004d1c807fd0c007fd03800d9cd405e2500705803179d8c00001ff71803258601659401fffe9c03837901935201ffff7b80672ec028c6a03ffffce5580521c807ffffa42c80c1ba80f37801b504e0000ffe78064ae60248c603c,0x7ed06de0000331e007fc9ab00994280ff51807fd6438000d5da006561007f97742c00003e1591600003589601784201d73003479b5800007ff59602124960187600fff3807e50dc051a1407e53801ffda0f0006a72e02e84603fcaf007ff652901562301ffffeed0802b28403fec601de7800c87b00070c6042b08e03ffffcc9d8064d9407fda31f00003e40eaf00000fb91c80c4ab80d4b007bff75800003fc5b006e70c024f0603c,0x3ffe2430006cf0a02b2c403fd9e01ffd0e6005e5a007ffffb91c00b9c280ff016c001aa9f00032e892c00001a9cc00b1c100fffff473901452601ff3a38003ff656c00068d2402f2a403fffee5c00e4e1405a11407fd546000fa4f003e4a720326ca0395c01cf7800ffd9cc001a3c4809ca380ff932f0001ffdcd500495cc07ffe85fd3800003645701827301dfb0032d700198300349e0070d2802c4e803c,0x39de00ffef5803536801428601fffb810e0000d261805cd1407fff77803ef0b20330e603ff8b801ffdc92405cca407fa3007c49801feb306030c8603fc69801ffba5c000cc92406559c07fd73003ff993480b13980fffff498601356401fffff4e006a8e602cb0403f52453800003620c001c583180000cd18805cd0807fd7c03fc2e70007269003048603fff51806470c02eb2403c,0x1fc83003fdee01a1b280aa3900ffee38007dcb801f924601863201fe66c00fc2c03c98065308026c4803eae9f0000ffee4d20330ce031560076bc2b00000ffe8ace03052c03ff07be0001fe4c8e02f04803fd95801ff822600000da0c085c96407cc92f00007ffe6d0a0324c803fff5e00c5a38001b9a400c2bb00fbac03ff94ab80b24180fa9600ffe6a9202e65003fffe847202c92a03c,0x1ffffcaa300a4a900ffae6000cf0e001821a300003587401567201f2f59a6000007dbb80034e7e0006690e024c8e0318e00696970000ffee50a030b2403ce4e0006886003faeb000de15805d89407e0b007ff7d3001949a009b2100ff043001ff8300d5ce404d49007c0ac007ffb9d8006b08e02c64a03ffeab0039686000686ae026e8a03e60c00c1ee001ff0bbdc0000ca5e00558d007fffc470064ad20292ac03ffd1c03f0e4a024ec803c]]) (by decide +kernel)

private def q165 : List Packet := ([0x46143210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v165 : Ready 0 q165 := playPackets_sound (bs := [[0x1d6e01e5e00eb35380001b1bc809aca00d7601986b8000c63801a93800ca15c0519d407d0f007ff9dc01c24810c13480fdbc35e00000fd7e00d926005095807ffffb3b8001b93400c92b80ffdcc01ffc960c05ce480695803aaa22e000007ff326901927601ffff25800fb2bc00a1ba80fb1dd8000fffece003893021852301ffffeb2e843290e03fc733e0001ffe84e0003234801845701fe68b000ff92160006a52c02a6e803c,0x1ffffac1c00066ed202f24803ffffd661c05189407fece00ff11c01cb3a80c1c900f899e000ff70f8007d612405518c07fffebe01a94c00b49280fffff429701986501ffff8d806c85203128403fd0938001feca9180003973501628401fdf807fc9b003ecf2802f24803ffe0c0350738000648d0026c5003fc3b007c5b00708ca02e6a803ff96600d9d477000006cea042a46e03c,0x1ffff994c00bb4900ff9f7001c0600f194c000668d0030f240359c01f427b00003fc28c006f07202ce6403ffddc036773c0001b9c480ac2100de6e001f31e0073abf600003698401364201fcc2dac00001ffcc9e0064a1407a8c00e6734b80000185d800fd603000068ed202b12603ffc09c003f092a030e4a03fdfe01ffd50e004d94807fa31f000385807fab4b809bc100ffffdbc03549601682501bb7003d998007ae60031e2600066ce80304e803c,0x71638007cbd801929b0092a180fa8c03fff863421487501ffdf300750be0003539801856301ffff54890196270193b003fff91806d2b00328ac03e5f80311c01ca600d25d804a1d007fa8c0352c01fbb80708d202e8d003fffe71280264c803e0ce003fff356401468301ff7dac000ffe8eb002512c03f97db80003e4678003954801549301fffff0cea02ca6403c,0x7e936f0000ff8dbcc0001cb9810992b80d956001d1c03ffcba010a94200fffff856901528401893e000e8631600001f2b3001ddc03794601962401fe4ec00f8bbec0003528901592401925800c8a9ac00007f4a8c0006f12802cf2403ff2f007fe0c03452701246501f9b46b00001f906000fa41380b21a80fa21800c8de001f432801864501ffffe4d2a0250e603ffffd64d804e59407d86e0018776000d8d9c0006ca7003086403c,0x3bfac003ffc21480ab4a00c67007b5f8003f2ba1600003257601923401f6ec01f1f4e70000192a400922b80c9d801e82d180000ffeea52028ea603fffeddf8003273501589401f733001fff944b00bcc200fa752f00003ffb1ac80992c00c00e001ace00ff67806c8720324c803ffffe258085e19007c14c007ff678064870026ae803ffffe19d405624807c73007ffa1e30000066eb002b0c603c,0xfffbb807c8e2406590807ec77b9800001f1eb001cac180c93180ffc21e0007f0601f327601695301ffffe50ec02cf0403fc2cc007ff957301982301fbb7f0001f3d807d0da0061a5c07deb007bf00fe6f003f064e02b04c03287001e9c30003ffbc9b00b1ba80ff7eec001ffcd2008625d807f827b8000ff9dff800066850026d2a03fc17007f87d6000cd8a406498c07fffd55c006c80643290e03c,0x7ff8ee00fb41280b3c980ff569b0001ffcd914064d0807cc07bec000007ff596701457301ff0e3000ffec60842f08603ffffd1658059e4c07d4601ffe26e001934b80b2c980f90b70003db600756c00d4e5c060d5007d08dcf000007ff956701865401fe2c7000ffe690042c86e03ff9d7003ee80643064803e2d803ffc372c0003985021438901fffe570000ffee6ca02ed2803c,0x1f97007ffeaec602cf0403fe57007ff573801367501fffff265003270403ffffd8e1c06595c07f9de00ffdd030001cb2b80a29300f90030003e0b803453801298301ffa700f9d9800fc9c380cb1200ff35c01a5ec00325cf700001bacc00a42980ff50c01ffce5d40625c807ffffa3ab00a41900ff5aac001ffe50e00515d807f82e00fff126a02e70803c,0x1fccc03ffcc3b00c4ba00ffec9c00d35ebc000072a6c026a4803fd8f83c000073b803f66b8003528901345201fee4f000ffea69002b12403fffee906024ac603fd6e01ffdf803873421485901ffffe4692030cae03756006b66003ffb13c80ac1b00fc72c003edb3000d9e54060dc807fffdcb801cba9809a2900ff19bb0001ffabc00c925c04e51c07fa9398000ff7262600006ca8042d26043c,0x177801969960000ff495021692501a17c003452b8e000007c6faeb0000060ca6432ec043e1e6f80003ecdf000fba28109b2900fffff758901583601ffd6700766c00e0a5c050a0c07f6b79600001ff6ab000e60d804de5407fc883e0000ff7958006eac80270a803f78c00ffeea604292ac03ffc06001ff167f0000e11d4050a0c07fddc036c530001c9b400a9bb00ff5872c0001ff43e00385740143620199600e1c78001a5c03a0a18000650ea0284ca03c,0x7f7ce00361807fb21480b24b80fffff945801524801fffcd01e0000e0a5c060a5007ffffc3c900b42100f893003fff937601793401fd3800e7e9180001ffd48e4051c8c07fd6600f887f0003ea86c0250ca03fc93d8001ff1de003739201736201f176007f93b003f249003092e03e27e003ebce003325701268401ffffc5f001b21c00c21280f827800ffeac7002526a03c,0x7fffe526a02eb2603e1dc0600003ffde01b12c0091a400fffff347601658401fffff0e720248ae03fff89c01b1ba80a43180fa7b800ff9180664b202f24a03fc19801f127c001f374601847201803700030d062e00000667c00d176380001c2a300c9b900e538018336f3000003ffa43810ba3280ffff7a78001c9ba80ba1180dbb0074b00ffe6c4e02f12c03af30019316000fff2e6a02d08403c,0xffb476000c43801a1bc00ac9b00fa34d1b000003ffac3c80a1b400ffac98007f87600cda1c05a5cc07fd11c003ffbc1c80cc3980fae01f5a59e00000f1f0066c95f800003576901375601fe84e003ffc4ab00c22900fadf00079bfc000eb7006edab0000d4de006099407ffe13c00c96580610940621c00d12cf3000007dfce001a9c380c22b80ffff931c80a4ab80ffffe4c03587901357201fe5cde0003fcd7006e8b2026ace03c,0x3f7f807ff528701695201fffff264a026d2403fd14f180001f424e0007e19cc061d4c07ffd2e00646780033459017346018b600fffcb3b0006b052030a8603ff3601ffe5e180519c807fb8d800fcf801fe64ec02d06803ecac00ff201e0007e1cd405d58c07ffff9bca00bc1200fe9c03fc8ec007da1e40515cc07fcde00ffe8e520250a803eb4dc000ffe6ed202c68a03c,0x1ff9980776e003483701697301fe52f000fb34c003e506e02cb2803fe6601ff6f00d64e0061e4807ffffc9ba80cb1a00ffff89f800c9e2404d20807d10c007f9e2cc00006472e02f08403ffffe248c065d0807fffc2b30006e4ac030e6c03fd2b007fa97800c918c05d14c07fffc1ff80003ec6b0032eac03ff2830007ff962701463201fffff0a4c02926a03c,0x36b30007005dc0000fff2b0e02a50e0338f00199f18000ff4ac01ac1480b2ba00fffff825401982301ffffeea52032c4a03ffffcd5d80619cc07caf007f85f800de56004e15007e20c00703c00fce01c9b400acbb00ff345c600000fd9b003ee6d202c84a03fcd930007cd3007d18a404a52007ffff94b180a42980fffff268501795201ffffb780672ec028d2603c,0x7fffe50ea02d08a03ec121600003fe85801a314809a3400f95e00f2601834c00330353c00001b22c8091a380fa42fe0000fa5c03eecb2028e5203ffffd49a005659007fa8c03fdb4e001a1ac80929a00ffd6c01fc1807d915c0654dc060ce0034ac01f07d18000648ea0328e603fe4601fe703000ca19c059d4807e53007ff25c019c9380c12980ff684e0007fb5e00e596004d4a007f73007ff1b003e4a6802a6c403c]]) (by decide +kernel)

private def q166 : List Packet := ([0x46243210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v166 : Ready 0 q166 := playPackets_sound (bs := [[0x73438007f97e00e49a006559c07ff139c001f5c03489601283501fe3be003e0b803f0c8e0264ca03e2d803fff950321627501ff13803fc5b0066ce803068403ff8eae7b800000e0d1805e18c0687803fe828780001c94200c19200ffa7003f1d803fdd4d08654d807c448c00060dc00c1f98001a39300a4c100ebb801aa0e000fedee000d94a006124807ffeede003497501278301bdc03fffec84a02ae4603c,0xf9a370000f91d800ff564701675201ffe9c00f953260000d492004a6180735803306007ff4568019673018316000fe9b8001971800c2be001941b80b3a900f9eb800ff5767800064b2e032a4803fffe83803396401483201fec01c000f914c003e4f28030f2603ffffd8e240561c807ffea75f0000ce09006590c07fccc03fe8e01a4bc00b9ac00fffff853901935601feb700ffeed300290ec03c,0x1de7f9c00007c5fb2600001a1ab00cc3280ffe13c00e6f006a80642507203ffae01f7427c0001ab3c80a29180fb09c003fb718003fd60d8058dd007fd5600ffe6d30026ea403ffffdd0a0050a1407e3601fe356e600003946801865301ff66c00fff06c042ec9203ffffd58dc055a0807fffdee01aa1380bc9b00ff3ae007ff235601728501f2782700001873c0038d9800704b202728a03c,0x3a69e000fffec019aa400b21c00fff69f000c1dc3600001cb0190c23010fa82c003e49c00fb82190ac4980fffff826901483901f7aee2c00001ffd08dc05ca1407fb23800ff29b001bcc200929a00c63801d771380000fff30ec02ec4a03fffeb6ef0000e0d9005cd4807ffff939b00bc3200fffd807fa1e00d180c861cd807cf601f3e65f000019ab810ca3c00fffdefb0c00006ac064330ce03c,0xffffc7803349801234601ff96b000ff85e0064c9202ae6403ff61801ffee18003369021857901ca2c003fb13e00007ff582601698401fff8e62c0003789321960321fea300ff781e0006c90402c864031478007279d80003fdf300704ec028f2603ffe4c032676b00001923180a41900ddb801b0ab0003126006782b0000dc8e00619d007dee01ffe1601c39480933a00fffff925401946301ffffe86f2032f0c03c,0x78d78007ff789501279401ffcbd801f279501857301f3d430001f5cc0078000006b006428ce043ff4e01ff966003392801958401cd5c003c4a14f8000007f4ac00668c042f0c803fc07c007c243c98000019ac20094aa00fcff003fff1e00e0c9805c8d007ffffca9810c9b100f9f92e0000feea2180000d5ce405650807ffea2eb0000d51a005a4c807f5bc007d2e01f468901489201ffffecaf002730a03c,0xb6c01af2b8000fdef003eb2ce02b30403ffffca56005a51407fffccb0066f2a03250603fff12a580006b0ce02ae4603ffe75800e7cd8001a91b00c13200f90600fffd89d406550c07fc8c03ffbcaa00b29200ffffbb801f298401879301ffd3f0001ffd5ca405e55007fb1600ffc9806f0a04268a403ed6258000323b001a39800e48d8065c9007fb67b0003e83803f26ae032b0603c,0x3fe18cab00000d24e00518c807edb007f839c003ec8b202ca7003ee7803eff00ff827501862501f67c01fec03ffcba300cb1180fce5800fffdd81085a60807fffe2958001aca380b99200ffff9ec03526401497301ffffe48ec03126403775e00076cc00ffe92ea028f2603fefc5b00000fff0eb2028b0c03f9cfc000f8717f00003437021425601ffffea4c602ed0403c,0x3f7f800fff47ce600003584701524601a22c0036c16b800007fcde00d4e5005218c07ebcc00694bc000da89f800019abc80cb9b00ffdf807fb0c037946012435019c3b0003b8b6dc00001ffd61a4058e1007fffd0f006b24e0248c603fcef007ff247301486301fff86c00677ae0003873501389201ffffec712028cf203a3807fffe495805619007eb7007ffea8f002472a03afc01e93cc000343c01fe650c03086403c,0x1e8098001ffde18086491407ffff942c80b21c00fffff579801923401ffffee6b203308a03ff0b000fabf18000dd16404996007f31877000007f8e600e24c0864d1807fff7180367c01b11b80cab200ff11c01ff2ac00e5e1805d15807ffffb12280b3c900f83b6000f977eb600000dcd6404e0a407fac1800ffee85002926a03ff8d3003931800668b202b0c803c,0x7ef86003ffcb2010b49380fffe11801f249601382601f280a300001fe63e003762401689201ff1b6003edee003ea46e02468c03ffffdd8e0048d1807faf3800ff82c0191c20093c980fcb006f62e0003f3fc00d5e0c0551cc07fd01c003ffa11b80c9a900ff7e18007f977f0003725901632801ffffed12a028f0a03f08c00fce01f8ae007cd61c060dd407f8f5800ffeea80430ec603c,0x3ffff647801324501fffb552b80000c91a00589d007fff600ff74f60006d28a026f0403ebd0c000ff91807da490054a0c07f3bf5c00007fc8300068d12030ca8037278006cb6003ffaf0064ed00326ea032a600681803ef4b8003369401268401ffcf601fece7002904c03fff831180006490c0248c603e64f000ffe730e03246a03e31c00ffea7ff80003768901346501ffffe6b2e026aec03c,0x38d801b8dcce00000ffeea520308ca03ffffc9d2004c95006cf00c77007ff436501573201eccc00329b001ff886003479601978201f9c7001ffd51a405525807ffebaf8f800003459601648201fb9c01ffcaa2b80001a42b009cb280eb030006fa2e0003f5ab000fc24b80934200ff08be000766180034cff300001a9c480c9a280fff45b000f0980184b190a41c80ff35c01ffd25a0055e0c07fffc02c0069052030c4803c,0x3ffff495601879201ffffe70b202b0ec03fd6ad8001ff16dc000e0a5c05194807046003cc32c0001f04c01f359021897501f0f1b8000627c00c02c00730ec030ec603fd79c007f9e01f247901796801b8e00fcfec0037e1278000068ad0026c8403f8718003ff94ac00a99200fffff792501489301d1c0391807ebe01f809321258601fec300f9a06000fb3a900b9a100fa0e00ffe4ac80292c603c,0x7fd6460019136000d215805964c061d80318b35c00001ffc95200521d80732c00d8c47c000067b00fb139800019b2c00a2b900fffe79d6e00001c12480baca00e2b8019f9f5c00003e33803ed2804304ec031f3001fa7003ffaca400c93180fffff859601972601fff8593ce00000d24d40549cc07cfdf9e00001fa9960e000006e46a02b28603d1600696c380003e0dc180003624701659301f973001fff931c80a4ab80fff30f600000ffe64ce028cae03c,0xf1ce003ffb23c809ba480fff5f803ea850028c6a03fff0d94600006927002b2ce03fff1cce9800006d072028d3003fcd2f0000ffeaf0c02d04603fd2f801ffe19e405249407fffc8b8019b9280aa4900ff49f8007fa92c003487601934601f5e08700001f05c9600006704c026b2803ffffdca6005cd9407fd5600ff9cf8006d27002ca4e03f2638003fcb3006712c02528603c,0xf9c00ffe0bc001f387601238401f7f8074b6003806c001f0f30003768901436201f2b84c0001f87f80070c6802f2c603fd826001fee5c00e4d5805590c07fe6c03ffb39480bc2300ff773001fe3fc00da61c061d9407fd34c003ffab6001b11a009c4900ff6ec01ffbb6003738021654901fc45b0001f57660007264a030a4803ffffde5180609d4064760033bc01ffdcd1806258807fffe48c006eb2c02a52803c,0x1fdf7003e0bc07800003246801356701fffc3f003ee72c02e4a603ffffdc958055d0807fe406000fff04ec030ec603f334a3800003ffab3980c2b100ff09e007fbfc03463021825401ff0fb8003f1b00fa13b00bc9a00fffff524801237501ffffe8af002684e03fe0b007fb3e00e610c85254087fdbc03ffa39810ab4480fffcef007086e02ac8603c]]) (by decide +kernel)

private def q167 : List Packet := ([0x46343210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v167 : Ready 0 q167 := playPackets_sound (bs := [[0x1ff0d800ffe86b002b06c03fd4608c00007fb9f003689701352701fffff8c01c4b1009ba900fc9ae000ff91806d28042c4e803f37803ffe7c03458701473201d296000e85d37000006dee0038b38006ad04026ce403f35803ffab1c809c3a80ee3007f8e1800cd0a005ca1007ffffb00fac3200a4b900ffff9d7003856321372901f0eddab000001858c003e3c01a44980ba1900fffd28f000686f2026aec03c,0x1fdbc03fccd801cc281093ca00ffa3c01f553001f897021485901ffff53f00194c280b14980fffff635901687501f4fa5c0001feba98003672801536401ff8300feb3b0003853701264301fe9f9c000ff4eb001b3ac00c4a180ffffb7600e55d8055c9007fa9ec003ffbc31009c2900ffd370003ff943380aa1180f813003e46df00001ffde16404e25807fffef3c006ce8042ca4e03c,0x7fb3803e97c00fb12b80c24a80ff6d6000e8f007f3601936b0003458701564201fe1530001f047001c124809c2100ffffd1c03762401264301ff018030ec01ff0ac602528603f32f000ffee91202926a03e2d803ffa13003943701832401ffffed2a80312e403eeac00fff120643126e03fedb007fa146000dcda005a55007c67007fd1c03876501924301fff5e1c0000ff0258006926042f0ca03c,0x1ff89c01a9c5ae00000e18e405d50c07cfc360001fffb9ac80a1b100fffff264501679201ffffee70402c8e403ee3803ffb92c00933a00ff977001d6600ff438601427501ffd0e003fdaec006caf002f08a03ff67007fc8c03569801849201fffb084f00003642501584201f7b807ff542701583601f22e007ff376501963201fffddc03ed2ae02e92403c,0x45801fb977600000ffea4c602a70403fff4cf001ac1a00bc1200fffff7653019253018b600c6c35d800001838e000cde18001ba9a00a1a900fc4430003ffa4b280b23980ee30075e6003f4d3380003523601294501ffffe930602692403fffd3807c926004d9d00606be0003d8860007d7601f850321345601f19c01ffe3b00670ac02906a03ffffcc99c0651d407f80f003fc52c006ad0042acf203c,0x7fffe692c02904c03fe9601cace000f0fb0007249002f12a03fffecf803354901264801fed96003ffbc9180cb4100fffff874601546201821800ffe107180003584021349201fff0c00c413000742f000d926004e25807ff19c01f724601532401ffeeb000ffc2c3000191a400cabb00fa4fe000ffaf80672ea02ce4a03ec7c00ff7b807d254c86189007ffe3a6003e4e6c024ac803c,0x3fffa2ee000dcd94060d5007f983003ff94a280c2c900f837003e77803792801759401f164126000007c56c007d509c054e4807ffed7803ec7300292ca03e83803ffec3800d9ca40610d407fce5800f9c8c003278401869201fed96003fd3db8001ab9c80a49300cc7801fffb9e00e5d5084d1a007fe5e00ffe6e4802ac4803b91800706830000c876001a438e0000d2158055d8c07698c000c3f6001ff24e00070f2c02730403c,0x1f9f45c0003ffb44980c32180fffff256801247601ffffe5ac00193b280b14200ff34970001fe66c00d65d004a55007c47007ffec03f0f28024ce803fd43b0007caf007d096004ca1407e3438001a5c0312e2c0001b21380c29180fff77803fe4da004a15807c66b0007ff865901692801ffff579801693401fe32e003f32be600003472801632701f67c01e4c03d86006c90e0306ac03c,0x3fffe9f003928501624301925800ffd70032bc69800006f08c032f0403ffaebc003133c001b9b280abb200f8e300062763c0000ffe648e032ac403fff4b807de0d006189007fff47803eb2ec030ce803fff596007d51c804d58807ff4998007e61d40619c807ffffc3c900cb1900f53006d2b1f00000ff9dc01b39480c39180fffc09801f432501352401fe0f3000fff072e02a90e03c,0x1c9801a0370003ffac3810c9c280fa5c03ed5c00c1bc7e00001a43b00c49900f975b0003fe521806249007dd1801ffe6a6001a9b480bc9200ff84b001fe146003576801874201ffff6ec01922b00a39180ff79f001837003fd9e6005149c07ffff992b80c12380ffffc2c03768501783501ffa8c00f99600fa9b400c2b200fffff659021748301fffbdc03ec69002b0ce03c,0x7e7c58003e1d803f2c500248ac03ffdb600f814e0001a1b280a32900fc47000721d8003fe16019243009cab00feaf5fc00003ffb00c9e600519d407ffffbcb400c34a80ff7874300001957c003727001cba980cac100fffe59f0007e1d8084d8a007ffffb9a810933a00ff43b8007fbd9b8000cdc9406560c07a97000cd5e001f4e38006a50802e4a8038d4c001b24e000fff08ce02472c03ff2f006a18037a3780006d26802a72403c,0x7e80860003fd656e0001a43480b99280ffff925ec0003389701628701f67807fbdc03e864a0306a803ff8cad4e00000d4de406259c07fff17dc000e509c0595cc07fecfc003f32b8003738601782401ff7e6c000f80f003e6eb202af0603fcaac0074ec00d48e405895c07fb22f0003fd57006e50a02b06403fffe7ec00fde019abb00c9b900ff28f8007ff742901892601fe4bf000fff3600706ce024f2c03c,0x7b1807fff1ce0006b280428ad003fca9801ffd6124058e5c07e8f007fc6c03867301245301ff63b8003ffb15580001c92b80a13280feccc003fc529e0001ba3400b23980ff7b807ff926401625401ffffe8e5002704803ff51801ff3ee003672401867301ffff64e006b0c603084603e4b001de30ee00000ff4ac01b43a00c24980fffff763021932401f52ac001f382e0006ecb0030c8a03c,0x7e31c00f95f800fa93380b3c980fbb1c003ff992b809c4a00fffff658401638201f90bedc00001fd6c01f453901793401fe82760003ff4ac006847202d30603fffff1803368901549201f7230b6000007ff897301348201971800c4772b000006eb00d288c0006c90042b30403eeb00fffd949c061e5407ffffc9ac00b19400ffec300f1cb8001a99380b9c300ff4eece00000ffea652028ac603c,0xf1eb000f2bc007df3007d0da005a55c07f9f8e000fbac03ea4d20272a803fd29801fcd807e10e404a56006bb00cf7ac0007ff624701936201ffffeb3001993a80a11a80fffff243901856401f9ec01ffd0458001924280cbb100ffffc7600d4a5804925407e32f8001ffe495804991407fdb600ffe708a024ca80343c01c246a600000ffecb1202ae5003ffadc0310e91800006ea500306c403c,0x7d38061a6003fc4aa60001bc2190cbac00e3bc00680969e000003ffb1c010c14b80e49801a8462f00000358f8007de4c085d25407fbe600fff284e02d0ea03ecf00fff24c00d4d240659c807fffc5b0065306024ae603fffe87803438601234601f5612c0001ffdd624065e0c07ffffb1a38094c280f8e1800ffe9e98003375401795201c2c0381e007f9ec03856901497601ffffe4b12028c6a03c,0x3d17160000fb87e000cd1d804da48074700fff0ef8003965801439701f7e7c001a0e00f349f000064e8c03072403ffce01ffce51c06520807fece6000ff04ce0006846a0312e603fffbc60064cb002649003a380667c00f85dc003639701839201febd803eaec00fc3b480bb4c00ffdb6007ff695401298301ff4c98003fffec00686d002d2a403fedb007f88e00d8e5405a5d007ff9600fdbf003e64b0026f0803c,0x7fff4b806a8ce02eb08033b36000737803ffb2ba009ab900ff5de007ff527801852401ffd84380003ff798019a3280a19280ffffa49800d509c05ce0807f8ce00ff733001993380993b00dfe01e66e000c73007e25d406118807f7cc007277e0003fc63801bc9400c31380ffd258e00007ff948501648201ff9300ff9ed800690a042c6e803fffe457b80003568021473021ffffe924a0326e403c]]) (by decide +kernel)

private def q168 : List Packet := ([0x46443210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v168 : Ready 0 q168 := playPackets_sound (bs := [[0xffffd4a5c05ca5407fffca030006650c03046a03e7b00fffe4dd006610c07fbfc03ff7e01ca2810994200ff1bb001fe69803368901735201feef803fca3006a8ec02b124034b80667c00ff7560068b2e0304ac03ffffcd5240654c807fa13003fb56003ec87002d0ea03fff98f001f732801946301ffbe6003fceb801ba9300b92980fff86007ff700670ae02b24603c,0x1f903003f47803e4eb002c8e403f9300fffc2e003537901247601ffff8ae0072ac042b04603ffffd4dd805d58c07f013c0007fabb4009bc280f888bd8c000003e144c000d60c08495e407fffd218085254c07fd2d86000019ae00e1bfd8000192c480a1b100ee9e0018b1c0038580609db0000d9d0085da6007fd6c007ff496801764801ff6300f8a830003793501325401fffff30ae026f0a03c,0xfffe93c00e0d1c06558c07f8e1c003ff938180001ca12809bc100df56001e407980000ff67e0064f30026e8403ff1ac007ff835901789201fd7f460000675f8003f0ec0019b24009b2a00fffff953801675401ffffa7003ec50a024e8603e6ec0018dd800ffe7e006e72802e4a603ef5f3ac00000ff0a7001cab190caa380fd0af0003fa8c00ff793601872401ffd441800186d5e0000d964c060d8807d9f801fe81803f0cf202b12c03c,0x1fffcfd801b142009b4100ffffcb70039264015342019357000350b9ac00001ffe51e0061e5007fffc02ae0001bcc300bc9180ff2e3001fc998007da1c085491c07fffdcdc006509202d0a403fac01ad9800fc11800e1e4c058e0807fc3801ffd1da4064d08060a6003a25b0001ffd50e40592140769c00d9e01f43c01f527901632501f565dc0001b6398000f932c80924b00fa46860000fff0e0842e46a03c,0x71e960007c8f9c0006e8d002b30803ffff9300d8dd405d4c807ef00c10b8001ffe50a0050e4807b538003701c001ff3d803786321639201e59800ca804f800001fe41e003352701528601fe54c00ffee4b0030e6403fef00ff3f6006f2d002c72a03ffffe151c0651d807ff13e006aff0f00000dc9a005d0a0068d803609f80007fb03003639701352601f9ac70001ff13803736801954701f4b80695803d2e006f12c02ad0803c,0xe6b90700000c0ae001f534801932601f8a78007eb56001b49c00a41b00f8f9800fffd92480520c807fd07003fde5c00724d003246a03f6b3000ff473501578201fff807c003582401748201f35c01fffeb801aa3400b3c100f899cc0003ff91ba00ab4180fffff629701539601ffec601b274c0003427901467301ff85b000ffe50ea03270803ffd1c03eaec64306ac03c,0x7e04c00ffeec500250c803ffffd1e2405d94c073b803fff914c001b21a809c2a00ffffe4cc003374501783201f5c039458007ff538901496201ffff306006a8f0028b2c03fd03801ffe15a405d4c807f5b007ffa4bc001b2a380a29380e78c006e8c00ef3c0062338f00000e619005948c07fb57003ffc30190ac3900fffff496801293801fffff0a6c02d12603c,0xf6f00ff5450d8000064ea802e6c40393b001958f8000ff05c003652701745601ffffec8b002ad0e03fb1cb0000fc77dc0003896321698301fffb65800ce15c05649007dcf007fcf7800f942b80c9b200ff16130001fb9fc001f269801695201841800c0a196c000007fac938093b200c4f801f16e3600000ff9a98006690e03284c037ce002f41d60000ffeca9002c52a03ffffcd914065c9407f87c6000ff7b8066cae0326ca03c,0xa6f000d678e0001ffe595c05589007ffec13000e552004e1c807f83df0003fdfe01922b80bc1200ff7cc01ff6b3000c9da406095007ffffc2ca00ac2180ff79260007f8d3003742801672301b0c03b8c01f0bdcae0000072eac02708c03fec738001f25f001f742801458301ffff5e7001b92b00ca3280ffffb1f003638021273901fffdabb0003497501845201ffd8ec000ffe4af002c8ea03c,0xfffeab803386401465301f247e0007ff35c01a1ba80bcc200fcde00c64f0007f91fe000d0a1c051cd407f983003f6300fb9ab00932280ff6bc01f1e78007d9e540611d407f8a5800fffe4a1c051c9807e290580001ff42c00e49cc0561c807f837003ff94c380aca300fffe18007ff495601352401f8199b00001f956b0001a94380a1ab80fc42db00003f912c000dce58060d1807f9d1cf000007c7dcc0006ae4c030a4803c,0x1ede01a8c03fe1c00dbe01c33c809bb480ffffbc3800e595c05a1d007ffebc01b59dc0003693701679501ffffe8c6042d2a403e44f60003eda7e0003594601637401fff951f0003239701852301f3d7b0001f05c01f438701428701ffff48250146230197e00d5295e00001a63e000d3ab00072ec043270c03fcef007ff692501836201859800c1553c0000609803fda12405e15807f944e000fff2ae042e52c03c,0xfc3f801ffc9164050a180797803649c001ffde4a0061894061d803b6f001ffe614c058e0807ffe23acc0000e48e0058e4807ffe3d8006e7803687501769401ff20e003fd28f000670ec03068c03f588c000c17007d89140619d007fb9f30003e83803e9126028ac603ff97007ff594601385401df70031b4e0007f9bab00c33900ff09ac001fe8bd8003954801734601fc4e007ffe8cea02b24603c,0x3ffff429701487301f65b001ffde7801c3a190943200faaf003e9cf000df559b000006900642a47003026007fff13803908321873601ffffe4c6a026c8403fff88e007d51c085659c06ca6003fff9c1b800064b28030ea403ffffa7c00d418c8558c807fd5600ff96b60006c64a02c86403fff11c01f238901789601ea600ffe207e0003864701563201ffffc1806b0e6030e8403c,0xffffce5a004a19407c276001ffe615c04d14807fff993000fb84990931c80ff35c01fb581df000001a2b990a4b010fffff478901589201fef2e0031560061e27e00003867201856201ffff71c019ac380b12280ffdcc01f4bd8006aed002c92603ffcb1f000311a3800064d0a032c4603ffff8b803276801936401ffff7ee006c4ae024c8a03f6300ff96e007248e02d08403c,0x3fa57001fd758007cda40861a5007fa0218000ffee530032e5003f3c0c000fd01800dd4d80548d807f810c003ff7038001cb9c00bb1900fffff7569014978018fdc0031b4f0001ffde15006248c07fecb0007fc77c0006af1202472a03e3459f800003e2fe003342801427301f7cc01fffcc3280a91a00ffffc2c03986401534201ffd27006142c000d25940518d407cd89de00001b4f003e6852032a6803c,0xfcb1801fb36b0001bc2010b14b80ffffac4f8000ce098061d4c07ffffc93c00924b80f98f48c00003ffb1c200bca900fffff795801486201fff8e679c00003762401794201f926007f823800e1d0c058d48066b8036fcc7c00001a5c03fd5a5c051d8807ffffa91b80cab180ff3d807fe3b800e10a404d96006e6e0034bdd8c00001ffd14dc05214c07fdacbe0000ff9f003eac9202a65003c,0xfe6c6001ffc8d1406090c07ffe6aec02c52a03fffebdc0019a2c009a2900fffff24960167250188700350c01f59c01f289401769401fffff12ae028aec03f478039ac01feea6802cea403fcbd801ffce51405e58807c08cc0007e613e0001a32810b4a380f8c3800ff942701493601f54980074b00dd6019bc280b39180ff4cd980000fff306803092603c,0x7ac00770d7c0000fff2e8a02c46803fc3b007ff4568018624019a600f917003ecf00fb831909abc00ff67807ff345601945301ffff1cc01b92300a41a80ff3e060007fbe600d209c06610807fd0b003fe8e0194c280ab4200ff51ee0000ffc5c01ca9380bca180c57d8001fff9cab00bb4980ff89c01a4cc0031a470001a13400c9b380ffda78007d2e01f762501386201ffffe708042906c03c]]) (by decide +kernel)

private def q169 : List Packet := ([0x46543210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private def v169 : Ready 0 q169 := playPackets_sound (bs := [[0x7e32e003ff1803e72ea0272a403fffe39803873601584201858c0030d3001ffd50a40499d406cf00f9ec03fd387000690ae028ae603fffe3e6003365801975301fffcb00616c67800003789601832401f99807faa1b009b2100fc6c03fc3de60001b92280c32100ffffae01f572801374601ffffdab00192bc009b4a00ffa27001ff5b803532701382401ff3738003fe81c00684ca032ce803c,0x3fffc8c03549201349201fffff0cb20312ec0328c01840f0003d9c01d36fbb000003538701489301f1a18007fbfc03326501569401ffffee6b002ace603fffb4f7000194ba80bac980fd01800fffc8d1405e4d007fb3e00ffeec5003124e03f47cf700000fd07003287601538201ffffe8f0402f0c403fffea300dca6006251407e8dda3000007d700d1cc006a87202730a03c,0x1db21980001edbc00353f60006692c028ec603fc09801fe57803583701248501fe886003ffc93380b11a80ff9fe007c549a7000006c650032ce603fc246001fe09803956801489501f0a3001fff6d801cbc300a94180fb1bb60000fff28ec028e6a03ffffdcd140550c807fc2c03fe9e3000646f202ea8c03ffff1b00d8a1405e0d407dc030007fe75800e515806509807f947003e8d803f308c02b06c03c,0xfe6f007f8b96000da108055908063b80355a8c0001ffd58a405964c07ffe24fac6000003297601264301ffffa2f800672c802d12603b1807fc6e001f62c01f0b800d1a140609d407c3f801ffe515804e61407fedb6be000001f6f807d4d0085652007ff318001ffd08dc051d4807ffffcb1810c29200f852360000ff493001cb4380a41b00fffff782501347201f67807ffe68d002c90603c,0xff00e29f0b800001ffd0de405ce0807d9c89600001ffdce2405a11c0642dc000feb30007ff942701937201fec6e003ffab4980a32980fffff265701249501b1b800fffe25cc06518c07fff89c00d09e4064c9007fffcc7c0064d2602b28403fd6ee001bac03369800686d20328ca03fd9fc007c8ae001f674901236801f2cc01ffdc7006ae804290f203fa700ffe6d08030ce403c,0xe76fb80003e5c01aded8600000e58e004964c060a6003e73bc0001ffe0d90060d0807c45801ffade003ea9040312e403176c001dbc037ac018976c0003369501958301f276007ffcf806ae5202d08e03ffffd0ca404d89407ffffa99400924a80ffe7807ff972801753601fffe6c03273901435601f1d4cb00001fbdf60007e118c84a25c07fd6470003fdfdc0068ad00272ec03fdd601e4cc00354fc18000068b30032ca803c,0xfd03801ffd896404e61007ffedd803e4c9002cb0e0371c01e1ec003ffb13a80a99200c7f801b3c5e0000ffec6f2030c6803fece003fc438003869301364201ffe5160018f6f980000d2180858d5007ffe5a3000faa4c00aa4300fc2417e00000f9cbd180000e589c04dd9407fe3e00ffe64ac030ca403fffed078003496701628401ffffec4f202e4720394c018e67b80000ffee4b202f04a03c,0x3fffaf1800d5d20051618079f00f4c00b800001bbdc00324e4700001ca3010c94300fec3800f80f003e7600664ac02b0c403ffffce19406108c07f170065f4c000dae58001a34380944b00ffaf807ca9801f684901492801ffffe68d002486e03ffff8300d9660054e6007c77b4c00007ff679501948501fffdb08e0000dd89405158807ffe146003965801983501f4a83cc00001f0322b6000006728043290e03c,0x3ffff729601879501ffd2de001919af80000e15a404e50807ce546600001ff2cb00270ea03fd7b007fb7600c961c05591c0675c00f38c007ff687401935401feb3803ffd4300072eb0030a8e03fe700ff66ef0001924300b41900f925ae0000ff5b80684d0028f2403ffffca25c065a1407fffd1f6780001b12480bac980fffff257601946301f49690fc0000019a600f7c25c00006c8a042ec7203c,0xf3cb8003fff6b800d4920048d5807ff1bb0003ffc93c00c94280fffff639501934201f434de00007ff085c3e00000726ca03084603e3a8c1c00000fff084c02e904039a0c001ace00fc0de000d61a4066190078f803ffbab003e8c700324e603b9b001a234e0000dc7006238a7800003526901824701dc1e000d6cc007ff529601825601f112e0006bb6003c93bc0001ca9810abcc00fbd600ff25c01bcb400b9c200ffee0c001f5e89ce0000072870032ac603c,0x3f43b8007fb3f800dcd640551c807fdcfe000ffece9203264a03ffffd5ca004e258068df000ddd860001ffcd51805d61007f0df0007fb93c003ec68a02730403fe478018a2c003a1600708ce0328c603fde1c007cc40c0007dca100658c807fd6600f8d1b0003872901734801fcb8e0007e3d6001c1cb80c2b900ff6ec01ffe14d804d5c807fdce00ffe486e02e64c03ff9eac00309e006f24a02eb0803c,0xfdaf007fcf600d64dc04d61007e8fe001f49e007dd8e006610807ffffc31b809a3b00f88f9e0000ffe4e7202c48a03fffef2ca0308c403ffffdd4a006495807ffffce01a41b80a1b100ffffb3c037463016392018886000dc7007fc22b80c99280ff2ef001ff9b00d5a5c065e1007fce01fefab000fa49b00a9c900ffe183000e6b00726f002904e03c,0xf104c000cfce001f9030003345701957301fe94c00ff2cc01b12c80a1c380f61801fff8ae001f693501852401fe10fc000fff285002cf0403ffffe5a14065e1007ffffb21b80a11a80ffffbcab00b4b980fb9b17000037cc01f946701873201fffa8020c00003986501582301b0c03ffe64c003785301435201fffba5f8000de158058e1407fbdd6380000fff08ce03286c03c,0x720f001fffbc4a80acb900fffff879301647301ffe0b0067ecc000d24dc062548066b803db78007ff946701567201ffffe86b2032c6a03fccf801ffd0d94065d0c078fc00c1c7be00001fffff000d60e40591d407fc7600fd5ee180000d0d6005d25807ffe67c00fa12b80baa100ffff84b003726801643201ece00eb5e001ffe189405d60c07fe8600ffec4f0030ca803c,0xffffe124084e25807db1e9e00001ffda4c08654d007fc8c03ffbc9b00bc1a80fd1178000f8b50c0003627901769401fe3b8032c18007be6003754901938201fff5803ff9bab00a42900ffea5803083001b12480aa1c80fffff738501528401f5b807ff2c0c001a1c01093ca80fe2e00ffe1a6003726301476201ffbd78003ffc29380a4c280ff05c01fa7800d211fc00006e52a02b0e603c,0xffffe521404d50807ffec006c0000dc99406164807ffe1e3000f92c4809cc200fdfaf0003fd7b006e8ca0304c803e7b98003fca7b0006a72e02ad0803a17800696c9c0000f85dc003ef0b2024ce803fff9c7001f837501479201ffef00fdcdf8000de4c0860e5407ffb9e000ffe5c01b41b80cb2900ffa380660c00cbbb80019c4b80949a00ffd63001ffcf00d8e50055e4807ccb007ffe64900246ac03c,0x11b00fffd4dd805e18c07fd7c03ffba4b00992280ffcbb001ff600fc9a4009b3900ffff9a600d611805a15006c300ffffc49300ab9900fffd90b980001a44b00922b00ff25870001ffc961805e10807c67007ffe72c802704803fffecf00d0a580661d407fc25800fff08c6424c9203ffffe108c065d8807fbdd800ffdf807084e032d0803c,0x1ffffcc1b00c3c900fffff627801679301fffff0ca802728403ee7803fff367801539401ff69f000ffa3806b12602ea6403ffff7cec000e59d405cd5007ffffb294009acb80fffff5e00e1d1404a58c06748c000c6c2c0007ff623701475201ba16000c67007d67007e619404d90807c8ec007e846001f547301275301fb16007ff3d80692ca028b0403c]]) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem qcomplete : (((((((q0 ++ q1) ++ (q2 ++ (q3 ++ q4))) ++ ((q5 ++ q6) ++ (q7 ++ (q8 ++ q9)))) ++ (((q10 ++ q11) ++ (q12 ++ (q13 ++ q14))) ++ ((q15 ++ (q16 ++ q17)) ++ (q18 ++ (q19 ++ q20))))) ++ ((((q21 ++ q22) ++ (q23 ++ (q24 ++ q25))) ++ ((q26 ++ q27) ++ (q28 ++ (q29 ++ q30)))) ++ (((q31 ++ q32) ++ (q33 ++ (q34 ++ q35))) ++ ((q36 ++ (q37 ++ q38)) ++ (q39 ++ (q40 ++ q41)))))) ++ (((((q42 ++ q43) ++ (q44 ++ (q45 ++ q46))) ++ ((q47 ++ q48) ++ (q49 ++ (q50 ++ q51)))) ++ (((q52 ++ q53) ++ (q54 ++ (q55 ++ q56))) ++ ((q57 ++ (q58 ++ q59)) ++ (q60 ++ (q61 ++ q62))))) ++ ((((q63 ++ q64) ++ (q65 ++ (q66 ++ q67))) ++ ((q68 ++ (q69 ++ q70)) ++ (q71 ++ (q72 ++ q73)))) ++ (((q74 ++ q75) ++ (q76 ++ (q77 ++ q78))) ++ ((q79 ++ (q80 ++ q81)) ++ (q82 ++ (q83 ++ q84))))))) ++ ((((((q85 ++ q86) ++ (q87 ++ (q88 ++ q89))) ++ ((q90 ++ q91) ++ (q92 ++ (q93 ++ q94)))) ++ (((q95 ++ q96) ++ (q97 ++ (q98 ++ q99))) ++ ((q100 ++ (q101 ++ q102)) ++ (q103 ++ (q104 ++ q105))))) ++ ((((q106 ++ q107) ++ (q108 ++ (q109 ++ q110))) ++ ((q111 ++ q112) ++ (q113 ++ (q114 ++ q115)))) ++ (((q116 ++ q117) ++ (q118 ++ (q119 ++ q120))) ++ ((q121 ++ (q122 ++ q123)) ++ (q124 ++ (q125 ++ q126)))))) ++ (((((q127 ++ q128) ++ (q129 ++ (q130 ++ q131))) ++ ((q132 ++ q133) ++ (q134 ++ (q135 ++ q136)))) ++ (((q137 ++ q138) ++ (q139 ++ (q140 ++ q141))) ++ ((q142 ++ (q143 ++ q144)) ++ (q145 ++ (q146 ++ q147))))) ++ ((((q148 ++ q149) ++ (q150 ++ (q151 ++ q152))) ++ ((q153 ++ (q154 ++ q155)) ++ (q156 ++ (q157 ++ q158)))) ++ (((q159 ++ q160) ++ (q161 ++ (q162 ++ q163))) ++ ((q164 ++ (q165 ++ q166)) ++ (q167 ++ (q168 ++ q169)))))))) = starters := by decide +kernel

private theorem verified : Ready 0 starters := qcomplete ▸ (readyJoin (readyJoin (readyJoin (readyJoin (readyJoin (readyJoin (readyJoin v0 v1) (readyJoin v2 (readyJoin v3 v4))) (readyJoin (readyJoin v5 v6) (readyJoin v7 (readyJoin v8 v9)))) (readyJoin (readyJoin (readyJoin v10 v11) (readyJoin v12 (readyJoin v13 v14))) (readyJoin (readyJoin v15 (readyJoin v16 v17)) (readyJoin v18 (readyJoin v19 v20))))) (readyJoin (readyJoin (readyJoin (readyJoin v21 v22) (readyJoin v23 (readyJoin v24 v25))) (readyJoin (readyJoin v26 v27) (readyJoin v28 (readyJoin v29 v30)))) (readyJoin (readyJoin (readyJoin v31 v32) (readyJoin v33 (readyJoin v34 v35))) (readyJoin (readyJoin v36 (readyJoin v37 v38)) (readyJoin v39 (readyJoin v40 v41)))))) (readyJoin (readyJoin (readyJoin (readyJoin (readyJoin v42 v43) (readyJoin v44 (readyJoin v45 v46))) (readyJoin (readyJoin v47 v48) (readyJoin v49 (readyJoin v50 v51)))) (readyJoin (readyJoin (readyJoin v52 v53) (readyJoin v54 (readyJoin v55 v56))) (readyJoin (readyJoin v57 (readyJoin v58 v59)) (readyJoin v60 (readyJoin v61 v62))))) (readyJoin (readyJoin (readyJoin (readyJoin v63 v64) (readyJoin v65 (readyJoin v66 v67))) (readyJoin (readyJoin v68 (readyJoin v69 v70)) (readyJoin v71 (readyJoin v72 v73)))) (readyJoin (readyJoin (readyJoin v74 v75) (readyJoin v76 (readyJoin v77 v78))) (readyJoin (readyJoin v79 (readyJoin v80 v81)) (readyJoin v82 (readyJoin v83 v84))))))) (readyJoin (readyJoin (readyJoin (readyJoin (readyJoin (readyJoin v85 v86) (readyJoin v87 (readyJoin v88 v89))) (readyJoin (readyJoin v90 v91) (readyJoin v92 (readyJoin v93 v94)))) (readyJoin (readyJoin (readyJoin v95 v96) (readyJoin v97 (readyJoin v98 v99))) (readyJoin (readyJoin v100 (readyJoin v101 v102)) (readyJoin v103 (readyJoin v104 v105))))) (readyJoin (readyJoin (readyJoin (readyJoin v106 v107) (readyJoin v108 (readyJoin v109 v110))) (readyJoin (readyJoin v111 v112) (readyJoin v113 (readyJoin v114 v115)))) (readyJoin (readyJoin (readyJoin v116 v117) (readyJoin v118 (readyJoin v119 v120))) (readyJoin (readyJoin v121 (readyJoin v122 v123)) (readyJoin v124 (readyJoin v125 v126)))))) (readyJoin (readyJoin (readyJoin (readyJoin (readyJoin v127 v128) (readyJoin v129 (readyJoin v130 v131))) (readyJoin (readyJoin v132 v133) (readyJoin v134 (readyJoin v135 v136)))) (readyJoin (readyJoin (readyJoin v137 v138) (readyJoin v139 (readyJoin v140 v141))) (readyJoin (readyJoin v142 (readyJoin v143 v144)) (readyJoin v145 (readyJoin v146 v147))))) (readyJoin (readyJoin (readyJoin (readyJoin v148 v149) (readyJoin v150 (readyJoin v151 v152))) (readyJoin (readyJoin v153 (readyJoin v154 v155)) (readyJoin v156 (readyJoin v157 v158)))) (readyJoin (readyJoin (readyJoin v159 v160) (readyJoin v161 (readyJoin v162 v163))) (readyJoin (readyJoin v164 (readyJoin v165 v166)) (readyJoin v167 (readyJoin v168 v169))))))))


end MiddleSymbolWide

namespace MiddleSymbolWide
open OMA.S_oeis_a376118
open CryptPrime CryptPrime.Stream CryptPrime.Exclusion

theorem solve : OMA.R_oeis_a376118_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro p hp hb hcard
  dsimp only
  intro cond
  apply excludeWide verified hp hb (by omega) (digit_card_le_ten p)
  intro t j jsmall jlen tl hs eq
  have ct := symbolsCount hs
  let w := Nat.digits 10 p
  let half := w.take ((w.length+1)/2)
  change t=signature half at eq
  have hn : half ≠ [] := by
    intro empty
    have et : t=[] := by simpa [empty,signature] using eq
    simp [et] at tl
  have rep : t.getLastD 0 ∈ t.dropLast ↔ half.getLastD 0 ∈ half.dropLast := by
    rw [eq]
    exact sig_center_repeated hn
  have ce : t.toFinset.card=6 := ct.symm.trans hcard
  have outer : t.getLastD 0 = t.headD 0 ↔ half.getLastD 0 = half.headD 0 := by
    rw [eq]
    exact sig_center_outermost hn
  rcases cond with fresh | sameCenter
  · have nt : t.getLastD 0 ∉ t.dropLast := fun h => fresh (rep.mp h)
    rw [group,if_pos ce,if_pos (Or.inl nt)]
  · have e := outer.mpr sameCenter
    rw [group,if_pos ce,if_pos (Or.inr e)]

end MiddleSymbolWide

theorem OMA.solution : OMA.R_oeis_a376118_R1_H3_R1_H1_R1_H4_R1.H1 := MiddleSymbolWide.solve
