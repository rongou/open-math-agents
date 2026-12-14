import OMAReductions.R_oeis_a376118_R1_H3_R1_H1_R1_H3_R1

-- Reuses the merged census by @lastguru-net, with its original credits below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a376118.R1.H2.R1.H3.R1.H4.lean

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

end CompactPainting

namespace CryptPrime.Stream
open OMA.S_oeis_a376118

def symbols (t : List Nat) := t.map t.eraseDups.idxOf
def scanKey (t : List Nat) := mirror (symbols t)
def positions (t : List Nat) := t.eraseDups.map t.idxOf

def assignment (k rank : Nat) := ((List.range k).foldl (fun state j =>
  let ds := state.1
  let r := state.2
  let b := (9-j).factorial / (10-k).factorial
  let pool := if j=0 then [1,3,7,9] else (List.range 10).filter (fun a => !(ds.contains a))
  (ds++[pool.getD (r/b) 0],r%b)) (([] : List Nat),rank)).1

def fromRank (t : List Nat) (r : Nat) := value (scanKey t) (assignment t.eraseDups.length r)
def seed (t : List Nat) := value (scanKey t) ((List.range t.eraseDups.length).map (·+1))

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
    if a != b && signature t == t && CompactPainting.check key ds && CompactPainting.check key es then some r else none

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
      if a != c && signature t == t && CompactPainting.check key ds && CompactPainting.check key es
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
          obtain ⟨⟨⟨ne, can⟩, ck1⟩, ck2⟩ := cond
          exact List.not_mem_nil ((twice a c v (verifyFast_sound ha) (verifyFast_sound hc)
            (paintShape can ck1) (paintShape can ck2) ne).upper p hp hs)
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


theorem eleven : IsTerm 11 := by
  refine ⟨by decide, by decide, fun q hq same => ?_⟩
  have len : (Nat.digits 10 q).length = 2 := same.1.symm.trans (by decide)
  have eq := (same.2 0 1 (by decide) (by decide)).mp (by decide)
  have pal : (Nat.digits 10 q).reverse = Nat.digits 10 q := by
    obtain ⟨a,b,ab⟩ := List.length_eq_two.mp len
    rw [ab] at eq ⊢
    have hab : a = b := by simpa using eq
    subst b
    rfl
  obtain h | h := hq.eq_one_or_self_of_dvd _
    (Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq pal) (by rw [len]; decide))
  · omega
  · exact h.symm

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
  (children t.length t).filter (fun u => decide (u.toFinset.card ≤ 5))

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

theorem in_grow {n : Nat} {t : List Nat} (h : t ∈ keysOf n) (h4 : t.toFinset.card ≤ 5) :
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
  if t.length < 10 ∨ t.getLastD 0 ∉ t.dropLast then 0 else
    let r := t.idxOf (t.getLastD 0)
    if r<2 then 1 else if r<5 then 2 else 3

def couldGroup (g : Nat) (q : Packet) : Bool :=
  decide (g=0 ∨ q.1+q.2.length=10)

def segment (g : Nat) (q : Packet) : List (List Nat) :=
  if couldGroup g q then (grow q.1 q.2).filter (fun t => decide (5 ≤ t.toFinset.card ∧ group t = g))
  else []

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
    (ht : t ∈ grow (j+1) []) (hc : 5 ≤ t.toFinset.card) :
    ∃ q ∈ starters, t ∈ segment (group t) q := by
  let k := min 6 (j+1)
  let r := j+1-k
  have hkr : k+r=j+1 := by dsimp [k, r]; omega
  rw [← hkr, grow_add] at ht
  obtain ⟨pre, hpre, hg⟩ := List.mem_flatMap.mp ht
  refine ⟨(r,pre), ?_, ?_⟩
  · exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ⟨pre, hpre, rfl⟩⟩
  · have elig : couldGroup (group t) (r,pre) = true := by
      simp only [couldGroup,decide_eq_true_eq]
      by_cases z : group t=0
      · exact Or.inl z
      · right
        have len := grow_length hg
        have pr := grow_length hpre
        simp only [List.length_nil,zero_add] at pr
        unfold group at z
        have tlen : 10 ≤ t.length := by
          by_contra h
          simp [Nat.lt_of_not_ge h] at z
        change r + pre.length = 10
        omega
    unfold segment
    rw [if_pos elig]
    exact List.mem_filter.mpr ⟨hg,by simpa using hc⟩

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

theorem sigTake_card (w : List Nat) (k : Nat) :
    ((signature w).take k).toFinset.card = (w.take k).toFinset.card := by
  classical
  have eq : ((signature w).take k).toFinset = (w.take k).toFinset.image w.idxOf := by
    ext v
    simp [signature,← List.map_take]
  rw [eq]
  apply Finset.card_image_of_injOn
  intro x hx y _ h
  exact (List.idxOf_inj (List.mem_of_mem_take (List.mem_toFinset.mp hx))).mp h

theorem excludeWide {g p : Nat} (done : Ready g starters) (hp : IsTerm p) (hb : p < 100^10)
    (hlow : 5 ≤ (Nat.digits 10 p).toFinset.card) (hhigh : (Nat.digits 10 p).toFinset.card ≤ 5)
    (pick : ∀ (t : List Nat) (j : Nat), j < 10 → (Nat.digits 10 p).length = 2*j+1 →
      t.length = j+1 → signature (Nat.digits 10 p) = mirror t →
      t = signature ((Nat.digits 10 p).take (((Nat.digits 10 p).length+1)/2)) → group t = g) : False := by
  let w := Nat.digits 10 p
  have hlen : w.length ≤ 20 := (Nat.digits_length_le_iff (by decide : 1 < 10) p).mpr hb
  by_cases he : Even w.length
  · rw [even_term hp he] at hlow
    exact (by decide : ¬ 5 ≤ (Nat.digits 10 11).toFinset.card) hlow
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
private theorem v0 : Ready 3 q0 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q1 : List Packet := ([0x4000110,0x4001110,0x4003110,0x4000210,0x4001210,0x4002210,0x4003210,0x5000000,0x5040000,0x5003000,0x5033000,0x5043000,0x5000200,0x5020200,0x5040200,0x5002200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v1 : Ready 3 q1 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q2 : List Packet := ([0x5022200,0x5042200,0x5003200,0x5023200,0x5033200,0x5043200,0x5000010,0x5010010,0x5040010,0x5001010,0x5011010,0x5041010,0x5003010,0x5013010,0x5033010,0x5043010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v2 : Ready 3 q2 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q3 : List Packet := ([0x5000110,0x5010110,0x5040110,0x5001110,0x5011110,0x5041110,0x5003110,0x5013110,0x5033110,0x5043110,0x5000210,0x5010210,0x5020210,0x5040210,0x5001210,0x5011210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v3 : Ready 3 q3 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q4 : List Packet := ([0x5021210,0x5041210,0x5002210,0x5012210,0x5022210,0x5042210,0x5003210,0x5013210,0x5023210,0x5033210,0x5043210,0x6000000,0x6500000,0x6040000,0x6440000,0x6540000] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v4 : Ready 3 q4 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q5 : List Packet := ([0x6003000,0x6303000,0x6503000,0x6033000,0x6333000,0x6533000,0x6043000,0x6343000,0x6443000,0x6543000,0x6000200,0x6200200,0x6500200,0x6020200,0x6220200,0x6520200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v5 : Ready 3 q5 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q6 : List Packet := ([0x6040200,0x6240200,0x6440200,0x6540200,0x6002200,0x6202200,0x6502200,0x6022200,0x6222200,0x6522200,0x6042200,0x6242200,0x6442200,0x6542200,0x6003200,0x6203200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v6 : Ready 3 q6 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q7 : List Packet := ([0x6303200,0x6503200,0x6023200,0x6223200,0x6323200,0x6523200,0x6033200,0x6233200,0x6333200,0x6533200,0x6043200,0x6243200,0x6343200,0x6443200,0x6543200,0x6000010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v7 : Ready 3 q7 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q8 : List Packet := ([0x6100010,0x6500010,0x6010010,0x6110010,0x6510010,0x6040010,0x6140010,0x6440010,0x6540010,0x6001010,0x6101010,0x6501010,0x6011010,0x6111010,0x6511010,0x6041010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v8 : Ready 3 q8 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q9 : List Packet := ([0x6141010,0x6441010,0x6541010,0x6003010,0x6103010,0x6303010,0x6503010,0x6013010,0x6113010,0x6313010,0x6513010,0x6033010,0x6133010,0x6333010,0x6533010,0x6043010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v9 : Ready 3 q9 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q10 : List Packet := ([0x6143010,0x6343010,0x6443010,0x6543010,0x6000110,0x6100110,0x6500110,0x6010110,0x6110110,0x6510110,0x6040110,0x6140110,0x6440110,0x6540110,0x6001110,0x6101110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v10 : Ready 3 q10 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q11 : List Packet := ([0x6501110,0x6011110,0x6111110,0x6511110,0x6041110,0x6141110,0x6441110,0x6541110,0x6003110,0x6103110,0x6303110,0x6503110,0x6013110,0x6113110,0x6313110,0x6513110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v11 : Ready 3 q11 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q12 : List Packet := ([0x6033110,0x6133110,0x6333110,0x6533110,0x6043110,0x6143110,0x6343110,0x6443110,0x6543110,0x6000210,0x6100210,0x6200210,0x6500210,0x6010210,0x6110210,0x6210210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v12 : Ready 3 q12 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q13 : List Packet := ([0x6510210,0x6020210,0x6120210,0x6220210,0x6520210,0x6040210,0x6140210,0x6240210,0x6440210,0x6540210,0x6001210,0x6101210,0x6201210,0x6501210,0x6011210,0x6111210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v13 : Ready 3 q13 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q14 : List Packet := ([0x6211210,0x6511210,0x6021210,0x6121210,0x6221210,0x6521210,0x6041210,0x6141210,0x6241210,0x6441210,0x6541210,0x6002210,0x6102210,0x6202210,0x6502210,0x6012210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v14 : Ready 3 q14 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q15 : List Packet := ([0x6112210,0x6212210,0x6512210,0x6022210,0x6122210,0x6222210,0x6522210,0x6042210,0x6142210,0x6242210,0x6442210,0x6542210,0x6003210,0x6103210,0x6203210,0x6303210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v15 : Ready 3 q15 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q16 : List Packet := ([0x6503210,0x6013210,0x6113210,0x6213210,0x6313210,0x6513210,0x6023210,0x6123210,0x6223210,0x6323210,0x6523210,0x6033210,0x6133210,0x6233210,0x6333210,0x6533210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v16 : Ready 3 q16 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q17 : List Packet := ([0x6043210,0x6143210,0x6243210,0x6343210,0x6443210,0x16000000,0x16500000,0x16040000,0x16440000,0x16540000,0x16003000,0x16303000,0x16503000,0x16033000,0x16333000,0x16533000] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v17 : Ready 3 q17 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q18 : List Packet := ([0x16043000,0x16343000,0x16443000,0x16543000,0x16000200,0x16200200,0x16500200,0x16020200,0x16220200,0x16520200,0x16040200,0x16240200,0x16440200,0x16540200,0x16002200,0x16202200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v18 : Ready 3 q18 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q19 : List Packet := ([0x16502200,0x16022200,0x16222200,0x16522200,0x16042200,0x16242200,0x16442200,0x16542200,0x16003200,0x16203200,0x16303200,0x16503200,0x16023200,0x16223200,0x16323200,0x16523200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v19 : Ready 3 q19 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q20 : List Packet := ([0x16033200,0x16233200,0x16333200,0x16533200,0x16043200,0x16243200,0x16343200,0x16443200,0x16543200,0x16000010,0x16100010,0x16500010,0x16010010,0x16110010,0x16510010,0x16040010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v20 : Ready 3 q20 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q21 : List Packet := ([0x16140010,0x16440010,0x16540010,0x16001010,0x16101010,0x16501010,0x16011010,0x16111010,0x16511010,0x16041010,0x16141010,0x16441010,0x16541010,0x16003010,0x16103010,0x16303010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v21 : Ready 3 q21 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q22 : List Packet := ([0x16503010,0x16013010,0x16113010,0x16313010,0x16513010,0x16033010,0x16133010,0x16333010,0x16533010,0x16043010,0x16143010,0x16343010,0x16443010,0x16543010,0x16000110,0x16100110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v22 : Ready 3 q22 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q23 : List Packet := ([0x16500110,0x16010110,0x16110110,0x16510110,0x16040110,0x16140110,0x16440110,0x16540110,0x16001110,0x16101110,0x16501110,0x16011110,0x16111110,0x16511110,0x16041110,0x16141110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v23 : Ready 3 q23 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q24 : List Packet := ([0x16441110,0x16541110,0x16003110,0x16103110,0x16303110,0x16503110,0x16013110,0x16113110,0x16313110,0x16513110,0x16033110,0x16133110,0x16333110,0x16533110,0x16043110,0x16143110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v24 : Ready 3 q24 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q25 : List Packet := ([0x16343110,0x16443110,0x16543110,0x16000210,0x16100210,0x16200210,0x16500210,0x16010210,0x16110210,0x16210210,0x16510210,0x16020210,0x16120210,0x16220210,0x16520210,0x16040210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v25 : Ready 3 q25 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q26 : List Packet := ([0x16140210,0x16240210,0x16440210,0x16540210,0x16001210,0x16101210,0x16201210,0x16501210,0x16011210,0x16111210,0x16211210,0x16511210,0x16021210,0x16121210,0x16221210,0x16521210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v26 : Ready 3 q26 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q27 : List Packet := ([0x16041210,0x16141210,0x16241210,0x16441210,0x16541210,0x16002210,0x16102210,0x16202210,0x16502210,0x16012210,0x16112210,0x16212210,0x16512210,0x16022210,0x16122210,0x16222210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v27 : Ready 3 q27 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q28 : List Packet := ([0x16522210,0x16042210,0x16142210,0x16242210,0x16442210,0x16542210,0x16003210,0x16103210,0x16203210,0x16303210,0x16503210,0x16013210,0x16113210,0x16213210,0x16313210,0x16513210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v28 : Ready 3 q28 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q29 : List Packet := ([0x16023210,0x16123210,0x16223210,0x16323210,0x16523210,0x16033210,0x16133210,0x16233210,0x16333210,0x16533210,0x16043210,0x16143210,0x16243210,0x16343210,0x16443210,0x26000000] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v29 : Ready 3 q29 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q30 : List Packet := ([0x26500000,0x26040000,0x26440000,0x26540000,0x26003000,0x26303000,0x26503000,0x26033000,0x26333000,0x26533000,0x26043000,0x26343000,0x26443000,0x26543000,0x26000200,0x26200200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v30 : Ready 3 q30 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q31 : List Packet := ([0x26500200,0x26020200,0x26220200,0x26520200,0x26040200,0x26240200,0x26440200,0x26540200,0x26002200,0x26202200,0x26502200,0x26022200,0x26222200,0x26522200,0x26042200,0x26242200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v31 : Ready 3 q31 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q32 : List Packet := ([0x26442200,0x26542200,0x26003200,0x26203200,0x26303200,0x26503200,0x26023200,0x26223200,0x26323200,0x26523200,0x26033200,0x26233200,0x26333200,0x26533200,0x26043200,0x26243200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v32 : Ready 3 q32 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q33 : List Packet := ([0x26343200,0x26443200,0x26543200,0x26000010,0x26100010,0x26500010,0x26010010,0x26110010,0x26510010,0x26040010,0x26140010,0x26440010,0x26540010,0x26001010,0x26101010,0x26501010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v33 : Ready 3 q33 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q34 : List Packet := ([0x26011010,0x26111010,0x26511010,0x26041010,0x26141010,0x26441010,0x26541010,0x26003010,0x26103010,0x26303010,0x26503010,0x26013010,0x26113010,0x26313010,0x26513010,0x26033010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v34 : Ready 3 q34 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q35 : List Packet := ([0x26133010,0x26333010,0x26533010,0x26043010,0x26143010,0x26343010,0x26443010,0x26543010,0x26000110,0x26100110,0x26500110,0x26010110,0x26110110,0x26510110,0x26040110,0x26140110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v35 : Ready 3 q35 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q36 : List Packet := ([0x26440110,0x26540110,0x26001110,0x26101110,0x26501110,0x26011110,0x26111110,0x26511110,0x26041110,0x26141110,0x26441110,0x26541110,0x26003110,0x26103110,0x26303110,0x26503110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v36 : Ready 3 q36 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q37 : List Packet := ([0x26013110,0x26113110,0x26313110,0x26513110,0x26033110,0x26133110,0x26333110,0x26533110,0x26043110,0x26143110,0x26343110,0x26443110,0x26543110,0x26000210,0x26100210,0x26200210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v37 : Ready 3 q37 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q38 : List Packet := ([0x26500210,0x26010210,0x26110210,0x26210210,0x26510210,0x26020210,0x26120210,0x26220210,0x26520210,0x26040210,0x26140210,0x26240210,0x26440210,0x26540210,0x26001210,0x26101210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v38 : Ready 3 q38 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q39 : List Packet := ([0x26201210,0x26501210,0x26011210,0x26111210,0x26211210,0x26511210,0x26021210,0x26121210,0x26221210,0x26521210,0x26041210,0x26141210,0x26241210,0x26441210,0x26541210,0x26002210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v39 : Ready 3 q39 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q40 : List Packet := ([0x26102210,0x26202210,0x26502210,0x26012210,0x26112210,0x26212210,0x26512210,0x26022210,0x26122210,0x26222210,0x26522210,0x26042210,0x26142210,0x26242210,0x26442210,0x26542210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v40 : Ready 3 q40 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q41 : List Packet := ([0x26003210,0x26103210,0x26203210,0x26303210,0x26503210,0x26013210,0x26113210,0x26213210,0x26313210,0x26513210,0x26023210,0x26123210,0x26223210,0x26323210,0x26523210,0x26033210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v41 : Ready 3 q41 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q42 : List Packet := ([0x26133210,0x26233210,0x26333210,0x26533210,0x26043210,0x26143210,0x26243210,0x26343210,0x26443210,0x36000000,0x36500000,0x36040000,0x36440000,0x36540000,0x36003000,0x36303000] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v42 : Ready 3 q42 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q43 : List Packet := ([0x36503000,0x36033000,0x36333000,0x36533000,0x36043000,0x36343000,0x36443000,0x36543000,0x36000200,0x36200200,0x36500200,0x36020200,0x36220200,0x36520200,0x36040200,0x36240200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v43 : Ready 3 q43 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q44 : List Packet := ([0x36440200,0x36540200,0x36002200,0x36202200,0x36502200,0x36022200,0x36222200,0x36522200,0x36042200,0x36242200,0x36442200,0x36542200,0x36003200,0x36203200,0x36303200,0x36503200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v44 : Ready 3 q44 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q45 : List Packet := ([0x36023200,0x36223200,0x36323200,0x36523200,0x36033200,0x36233200,0x36333200,0x36533200,0x36043200,0x36243200,0x36343200,0x36443200,0x36543200,0x36000010,0x36100010,0x36500010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v45 : Ready 3 q45 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q46 : List Packet := ([0x36010010,0x36110010,0x36510010,0x36040010,0x36140010,0x36440010,0x36540010,0x36001010,0x36101010,0x36501010,0x36011010,0x36111010,0x36511010,0x36041010,0x36141010,0x36441010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v46 : Ready 3 q46 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q47 : List Packet := ([0x36541010,0x36003010,0x36103010,0x36303010,0x36503010,0x36013010,0x36113010,0x36313010,0x36513010,0x36033010,0x36133010,0x36333010,0x36533010,0x36043010,0x36143010,0x36343010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v47 : Ready 3 q47 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q48 : List Packet := ([0x36443010,0x36543010,0x36000110,0x36100110,0x36500110,0x36010110,0x36110110,0x36510110,0x36040110,0x36140110,0x36440110,0x36540110,0x36001110,0x36101110,0x36501110,0x36011110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v48 : Ready 3 q48 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q49 : List Packet := ([0x36111110,0x36511110,0x36041110,0x36141110,0x36441110,0x36541110,0x36003110,0x36103110,0x36303110,0x36503110,0x36013110,0x36113110,0x36313110,0x36513110,0x36033110,0x36133110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v49 : Ready 3 q49 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q50 : List Packet := ([0x36333110,0x36533110,0x36043110,0x36143110,0x36343110,0x36443110,0x36543110,0x36000210,0x36100210,0x36200210,0x36500210,0x36010210,0x36110210,0x36210210,0x36510210,0x36020210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v50 : Ready 3 q50 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q51 : List Packet := ([0x36120210,0x36220210,0x36520210,0x36040210,0x36140210,0x36240210,0x36440210,0x36540210,0x36001210,0x36101210,0x36201210,0x36501210,0x36011210,0x36111210,0x36211210,0x36511210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v51 : Ready 3 q51 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q52 : List Packet := ([0x36021210,0x36121210,0x36221210,0x36521210,0x36041210,0x36141210,0x36241210,0x36441210,0x36541210,0x36002210,0x36102210,0x36202210,0x36502210,0x36012210,0x36112210,0x36212210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v52 : Ready 3 q52 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q53 : List Packet := ([0x36512210,0x36022210,0x36122210,0x36222210,0x36522210,0x36042210,0x36142210,0x36242210,0x36442210,0x36542210,0x36003210,0x36103210,0x36203210,0x36303210,0x36503210,0x36013210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v53 : Ready 3 q53 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q54 : List Packet := ([0x36113210,0x36213210,0x36313210,0x36513210,0x36023210,0x36123210,0x36223210,0x36323210,0x36523210,0x36033210,0x36133210,0x36233210,0x36333210,0x36533210,0x36043210,0x36143210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v54 : Ready 3 q54 := playPackets_sound (bs := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) (by decide +kernel)

private def q55 : List Packet := ([0x36243210,0x36343210,0x36443210,0x46000000,0x46500000,0x46040000,0x46440000,0x46540000,0x46003000,0x46303000] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v55 : Ready 3 q55 := playPackets_sound (bs := [[],[],[],[],[0x1e386c5e000001feb660037980146201ff480c000ff89c01984a8cb918f8d91d80000ffa3806c06a268c43ff5b007e03c006b2c628a4034],[0x7f3e6b80003ff3c7df000006c4e026ea03fff4dc0007c11c007de0105650c7fffddbc00704a82904633],[0x7fc078018d4e1600000ca5505c8107fe1d800c3278001c6c032395140631f306006d9c00ffe728428c4033],[0x1ebe01ba3003fc152580001a9c20cb018fc75c00353780064299c0000e25145d0087facb003eec91460000036380156401fe296003ffb8037b80610482c9203ffffd1d485a5407fb4dd8000ffe0ec62a5203fe342c0007fefc037985190351f606007ffec086260c43ffffcd608658c87fe13003ffc81b0b9a28ffcdab0001fe633000c11d44a4d07fffc47300060ac62e8c03c,0x3f110c001ffd1c14625c87f0601ffbf00fb1ca8c3390fc41340c000003fd41bc0006f0ca292a43fe10580003fd21c2c00000d920c58a007e1601ffda61450194705803b824c0001f04fe0007e5d904d5006a06003ffff20682ea863fdf2560001feef8035837195721ffff6736c00019ab1092980fffe9601a9020a4118fde3003ffa2b0033206134701ffffec906320e43c,0x1d4fb4d70000007ffd600e61cc65d887f8053e0000fb3f0035b8070a4828ea43ffffca50c54d0874700ffea1ac000ce150565c07caf0060f95700000ff64fc001b2b98a8118ff0d9c0018ff003418373000001ca428bab10ff21ec001fe9700c81d4648147fffedec00712ac20c843f0cec000cecc007fbb8cc0c0000033564132401ab2c0037fc806000006bb00d52dc4c000006e0ca2e6043fdc4c007ff9765120531ffffac98006a864326403c],[0x76cb001dbf003f447000fc23989a310ff137001f3d4111600000066a84326a03fe8580199f003675800641283124633],[0x7fffed046308e43ff23266c000007f8a743000038456139601ff667e0003e29d8003e610a204c833]]) (by decide +kernel)

private def q56 : List Packet := ([0x46503000,0x46033000,0x46333000,0x46533000] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v56 : Ready 3 q56 := playPackets_sound (bs := [[0xcfb001f26cc0003fe42ee0001b3a90a3900f9d63380000f984c87c0000038745194531fe7d6003fe27199e000001bac80ba480fdfda300003ffa1930a3298d6700733e61f000000ffec70a250803feb7007ff3874197541ff59ef00001fe1660039564135921feef5c000ffe2f001b9298c9180ff49e007fb8e00e094c514c867b00d0e65d800001fee6e0032983148031f956007fb5dcc00030923169031f9cb42c00001f1fab218000006ed0826ca03c,0xe2457c0000dbb00698a53e0000030825159631f737001f11aee7000001a2c18a4490fe84c003ff88d38000d4dd05a1cc7ff5270003ffc9030aa418ff5854cc00001ffe49d05d1887d4601f126007435c000d60984e4907fd9b003febee001c8428acc00ff01970001fa42ad60000068d2a326ea3ffe9c03c10bbec000001a02b0c3290fbdc03fff8325186031ff12d8003fcbef0006652a2520a3fe4ec007c452b30000066ea826f203c,0x3bb7800fb4f003d502c0001c3118cc010ffef59b78000036034104931ffa1803ff9b020b3c98ff9d7fc0001fe6772c0000cd8945018c7cf4f0007ff5983156831ffff4460072a46265003e6a6003ffa72d8000e59d45d2407ffe3358003ec48a2490636af001fb1807ff4056163751ff86f0001f9e20700001ab83084928d2e018836e0000f9f898000e255855d007fcaaee0000ff4a6006cae8300a83c],[0x34c00306a3c9c000001e2700394ef660000068f0a301243ffcf600c2a77ec000007080a32ea83ffb4b700033d806d0a82e4a633],[0xfd1bf0007ff5e00c098c5080c7ffe5e630000c1618642107cac8f7800001d01300036a958000700ea30c4033],[0x3ffdac9180001b9c90ca280ff51807feed800c9d505c9807fbc838000fbdc03e4f062e6803fff601f85807e4a10426087fd6230003ec8780030723183601fa380742c00ff89c0184ba8b1ca0fff31e003dab380006850624e803ffffcc214421507fffebe01c4b90a3100f904ac0003fc02c006f2ca260c43fffe86ac000d5098501c87fb57800ffe0ac82ec803c,0x3f67807fba0c0038704154821ffc7b000ff1a60072460292403fffb007cf00ff4532127901ffcd3007d09946498068d80317b37060000007fdc600ce2504a4107fde0b8000ffea80c2b2c63e10230000fff8860039436108541fd52c001fed09c000e5a085e5807fa0600ff73300181a28a4a90fc2c03b8c01ffb1230000d5c185d48c7fe4f003fd807f83a90b1280fff8f80371a4ef8000006ac082b2463c,0xffffacbc000dd4905e4c87fcf600ff17b0019c028acb80ffe357000d3baac18000001b3a80a4180c96b000694c6bcc000000c47006bb9cc0000c914c659c074fe00365170001caaf0003cbc01942a0cb120ff6f98007ffb133000036453163021ff06c00feb600f84320b0290fcb7d2bc000003e59803e40e62f0643fd5d801fe06fc000c94c0660807e8a0c0007ff3f38006700826ca43f64e60003fff5894198431fe22c00ff5b806860a28f203c]]) (by decide +kernel)

private def q57 : List Packet := ([0x46043000,0x46343000,0x46443000] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v57 : Ready 3 q57 := playPackets_sound (bs := [[0x2a3003253800677803a7fd91c000001943a8b2010fcb0067e62180000365d60007de176e0000039036165721f85807dd601f9f5f80000dc0d4562507c0661f000007c278019482081b10ffd958007ff8236195041fe8d7000ffb8c019cb28c1b90ff7bd70001ffc994c50d487ffe85d8003ee08c306483fd2e01f98f001f3245105621bc3800c6c2c180000183e98000cf489600001a9810b9c00f976f60000fd3dc0035704132601ffffb5158000610a626a843c,0x1ffffc9428c3100fa427c0003ec13000f993209ac10ff90070001fea997000019ba30a3918df3801fffea30034795130941fc3f0b600000620e003a5708e0000068ec632ea43e33dc000d9e0190600e02506114c6af6003a9dde00007ff3580174601ff8fc00ff427001bcab0a3418de8b000725e5d60000038c180061af85ac000000e10c854c807f86178000ffe4b28210c63e90fc000ffe322c000cd014625007fbf007ffea08632ec03c],[0x1fc19b0003ecaec000d8dd06141071ce00374f78000628f000c22700066f002e5003fd03007fa50300030465109531fffbdb300032965180251fe05dfc0000ff0bdbcb000001bc818c4b80fa486000fff778030682107321f75807ff289c001829b0a3c18ff260db00001ff4f60036783143501feb06003fed398001942a099300fa27e000ffc8b1af80000065208312043ffbc3180001fe3aa70000e518c525c07fffd72c00652082d0603c,0xf29803fff6874152631fff84807000032890127301febafc000fff6b001ba400a1380fffc8b801f7594153601fee7803ffb3b8001a3828c4a80ffe2b60033192d80000604a6320a63e444eb6c000000ff081e000604a6208e43fe7b007fb4f0032805148931ffdac00ffea6c42f2803f195864c000000fff2e0c2c1263e40c00d57007fb21f8000ce014595cc6f700ffee3803a92e000706e42ae643c],[0xe1b38003ffcc363c000037984126741ff4b00fff0e0060cea2f2083fc2ea3c00007ff2706197631f210b0001ffb33600006c80a2a5283e78065b68bdc000000fff06e82ac683e2f80076f830000c70c007a0060003374514305182600e6b007f92e00dcd08660087fffc063180001931a8c3990f7c30007c57000d9f8018272f80000c1254594107fff636b0000cdd905c94c7eea7de00001fe81c00cda40551807f95bd8000ff4bd80064eca2a6e03c,0x7ff5803ff236001ba018bb410fdaf70003fddf006d246252063fe700fbe4c0038d89f00001cbc28b3aa0ffd3e007ff7854187431faf807ed7c7c00006610a20cea3fca3801fed27000d20d8581147f83c007ffe5ac001c49a0a9c90ff3df8007e3601a65c0038493152601ff93c00fff0b2826ce43ffffdc19458e507dd586600001f59800e5fd9fc000006b2e02a8c03e0dc00ffb3b8006412c2e8043c]]) (by decide +kernel)

private def q58 : List Packet := ([0x46543000] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v58 : Ready 3 q58 := playPackets_sound (bs := [[0x1d279c0007e85801b11a8bb018f953003fff7504197631fedfc00ffe0a862d1203e3b803feee01f3705154701fe73b000c73007efb801aa11882190ffe460e00007ff3856169341ffd7601ae7004c0000036975138541fecdf000fb4f003e6e8428a043fe9ae001bcb800dfa600182a10a2990fffc9d9f0000728062f2603fc92c007ff4693196721fe0cc00ff295e00068e0a292643c,0x7f9e2b0000fff2ce826ec03eb66003eda5bc0000ce614502487ff5e00fa860019804830000033926163801fe4b3f0000c830066206e000038705146901f61807ff42de0006926a210643fdf2b60001903003edd8038564149531ff0b00fb7600f0fa7000066ac82b0c4325f800653ecc0000f170067fa138000034208138641fe633000fff04ca2e9003fd40ad80001ffca1506420868bc00cf48ec00007ff2037108731ffffe72ac250a83c,0x3c380067de003ffa4298b9c90d73c007d2e01febfb6300000d4c085a5407fffe6601b41a8a9b10ff1ec60007d736001c2118a1c90fceb78000ff6ec01c29a0c2920ffff90edc00035724143801f91cc300001fc600d03006680a20ec43fcf7b700007fe4718000dc8d44d2087fffd01b8001904a8c8218f9f9c003f5ff93f000000d9d504090c7fffe0cd4f80000037304197831ffc748f800003fc970072708326e03c,0x1ffffc9b28c12a0cb658001f50e000ffeea6c2e5003e8e7180003e9382b7000000e50d8564107c4518001fff904a8ba318f830f9c00003ffca9b094c20ffcf807fb1de000d40d86618c7fc93003ffd9c0064a6c210a43ffffdce505e40c7fff000d25f60001b7c03d3da600006724a32ec43e697ff00000fff04862ace43f04427c00000fa3600fcb810c9200fe8ad3c00003fc118c0006b12820e683c,0x3ff6d803884ae0000712042b1203fcb5c007ff8954182301fef700e48d8001bc71c600000e40d0652007f901560000fff00e428ae03ffffd9c145a15067780367807ee780035bed8000680ca32e043e9380307b8007c73007558039425182941fff877af80000dd09460e407ffe8a37d8000038504195601ffdf803fcdc98001c149893200d94c0065955c0000c8bf0006463000e0c944e4907ffff67006c06a2f1283c,0xf05803ff67007ed1e00035794195701ffff2d450c0000035826165931ffffbd98007268c2e068355c01ffeee01a170030463164031fffb330000ffe50ea240863ff45a3c00007fb7600c9a106410c7fb1530003fefb4b00006a604249203fff5a23c000184128a1b00c9ab8001d16e0e00000ff998060d08330a83fff99807ce2545d6507f821800ff05fb00019a2b091b20ffcaaf0001bfc0387966600000720ce24a8e3c,0x16d803d9d30001fe465cc0000d608c561007f8c7003ff90398b4b80ffde6007ff2778000d0a4c614c87f817b0003d560073182c580000034365198301f88f8007cd83983000000700e6290403fc83007ff0742164201fffbdd6000de4104248c7ffff811a09c210fffff2065139701fe51c00ff2ed2e00006ae682d2e63fdaf007fd2c033582132401ffffe36006d0a82f0643c,0x3fffc7600c0a144224c7fffe698c0006a4c6280c63fe03c007f9ec032304153901f5b806ca6003ff1f8e000194820a4810ff12f73800007fda7bc00032874106231feebb000ff74ec0019a1309c2a0ff3c03ffd7c035604135901f12c70001adc0371bc001bc9a881298ffffc9b0039275159401f2c6b0001ffc54180019a130b2b98ff9ac01fe658030534172041fffff0e0a2eb263c,0x1fb0030162700001ffd60184c2107ff6b6007f93c20bcc00ffdd5f8000653e003b7ecc0001acb90a3900ff4f9c001f20c019f9c0039046149351ffaa1780003fe1105b000006804e2a60e3fddee001ffe41504d6007f93b0039b18006a2806000030794105921f20c01fb2f98180000066a48212c436180718325800003fdfc5800194228bc118ffbb1d80007ff2486174931ffffeb2e430a603313001c4578000ffe0f28328e43c,0x3fbfb001ffccce260000034263137901f079ce00007663000ff6835178431ffffeb6000ca240492007f87e0c6000001cee00cd60d3000006ce68308403f3cc00ff43fa9780000072c682ae483ff8b801ff5cfe00036954189031f6078007c072de00001a02b0b1920ff6ec01ff98b80035374157621fff6fd80003fc0ffb000070a682c5263fc65c0064f780032cc01abc20c0290ff386007df5c2c00006d06a2ec643ff841800cca34cc000006526c2ce603c,0x3f00c003ff9cc28b0190ff46c01fe493e78000006b2e82a8e032]]) (by decide +kernel)

private def q59 : List Packet := ([0x46000200,0x46200200,0x46500200,0x46020200,0x46220200,0x46520200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v59 : Ready 3 q59 := playPackets_sound (bs := [[0x7fff15bc001b84b093420fe8b003fff7865120541ff4700ffcd8070ec62e84633],[0xfe936001dde00ca2ff80001c90289bc80ff96dd80000ff9e0c001a4a909a380ff700c001f631e000706e42f30033],[0x1ffa3807256003042616453188700320201760000007ff438512784183fe000cee1fbf8000001fe7470e000032894159341fff8dc9cfc0000032476185701ffffea508260c83fad803fe33f0007c94d86254c7f81ef0003ffb83289b200fa3a5de00000ff5c18006840c2c8063ff52e001ffc8dd0514807fe71800ffd15a78000060e4c26d003fd2b007fcd600c248c5c08c7f0af0007fd8b003f2a082d2863c,0x3f3bc01fef9ac000c25c85d0c87fffd19960001cbc20b4180fffae007f843f00037984106821ffffaac01b4818cc310ff353001ffd164c609807f55801feb66003d9c01c02a0abb00c0ae001a4763600000ffaf860007048c2ae063fffff8160003234514835199600d16fc3000006147000d2257300000712c8250c03fddb801ffe18945c0907ff5fb8000ff0a760007012a30728328c01928d8000ffee9042ea043c,0x1e5c4c418000001f89c01f2346174201fe915e0003ffc20189a410ff48d8007f4e00334fb4b80000060e4620ea43537e00077ec00f9accc1800000d9014409506f5803ffae7800cf1c006f2c6304603a878006a44a63000000faf1774300000038645195421f9518007fa0e00e52145ce007f813003fc1778001924a881b90f8b96000ff01e007d9c144de407e1f6001fffb5801829a0bc100f8eab5b800000fd2898000e4e10411cc7fe97003f71b8003eb2c82a8e43c],[0x7e01f000f8ede2b0000036374178341ffb4f000ff85f001b8128cac10fe259cb000003fd79c00730c430ac033],[0xe6ba8e00003fedf801c1318c3118faae00ffe463000dc9944094c7f46003fbd3e3000001d7c03f2f0a2046a33],[0x7fffe6a4c28c643ffff3ee003346217052194600ca40ed6000001f197aa7c00000183930b2a10f9ae00fff9f00ca4d461d807f523b9e000001fe78ff0000d491864c107e6b007fee600f9b380cc100fffff9563183401ffff4672145601c72c003aac01c5b800d843b80001c4a2894a18ffd81c001ff3c3b0000c965054dd07b81c000ce8828e000001fedbd80006e7282ed003ffa896000c13b7db000000690062b2843c,0x3f21f8007ffddc0037834156241f0bf001ffd3c70006a84c269243ffa2e60001ff6f00c8194618947f301700007e57cc8e00000183918a3280d7601fae27b800000ffe52a626ce03f548c000ffc5c01ed9c0033875102631d94e000d9fc006ef803b0876c00001a03289c300cf601fffe9ad3800001bcab0abc10ffff95e00d26085d4807f9e01f2a2600076f00de0d05cd407ffe89fbc0000dd2585ca587fd55800ff7338006a104306a43c,0xfddde001ff6e38e000036495135641f523c700001f63258000668ca2e1043e2e774ec000000f85ce000d94d0582487fb33003fda5cc4d6087ffc600f8f330003eed08320c43e97caeb000000fbc16000d16004d1c07e85801f8580612e9060000039765154021fe58c00ffe64c8246c03ff17007d62630b00000072b042aec43ff887f00031edd2ce000000690ca26ec8367806d4b6000352ac001df94c00035723125901ffff42e006e92a30ae03c]]) (by decide +kernel)

private def q60 : List Packet := ([0x46040200,0x46240200,0x46440200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v60 : Ready 3 q60 := playPackets_sound (bs := [[0xfeb7007e580325c01c2300ca900fbe7cb2f0000003f9f00fa31a8841a0fbeb3780000ffe470a30e683fce4f8001ffb4580033602149501f92d9fec000001f7e00df638001bc228b4a10ff69e007fb6e983c0000033854193201fe40c00ff410c0019cba0a4b18ff85be0007d9fc007d5c90625c07fc7e2f6000001ff32f70000c225058a007fffe8fe001cab18ba280ff70491800007f9cf5c00033054193241ffffe8b2e26c483c,0xfede01f4b807c16485d0087ffff84a28cc120f85970003fc89059e000001ac13884210fd87800ff2aa0c0001c1ca8a1c90ff8118b00001f8f6c001f4526163251ffff3cd86000060c4a2ac463fffe358c000dc090518c07cb3007ffd735e00006d1242b2c43ffe2e00c46978c0000060f2a306e430a38006917b77c000000ff255600072f0628b063eeb00ffeb9e0034960183401ffa8a70000ff10e00610a630e843c],[0x3f51b580007fd6600cd008625c07d8601febf2298000039504159031ffcf00ff8d9e00068cea2f0463fccf801ffd78032360159301f35c01fffbc130b0428fbfc03ff81c90c8290fcd600ffe40c600030864185241ffffa95700019bb28c9a90ff178e0007ff43821892018b1c003494c53000001a31800c9279ec000006a0c620ae43ff73801ff17380035270127501fea3c7600003fefc2c00067308320863c,0xffffcfc00c9e0c5ce407fffccd801a1830b2920fa86b0003fc17007dd8d4564907fffeafb00070608246a03fcc36001fed17c000d081840a107f88f38000fe35860000e4214611807cc9a3f000007ff6295174621a22c003785e218000007683000cf69ffe00000181920a9018ff08660007ff2903126401ff0b00ff3984132401fef700f9ec03eb24c304603fc77007c78c5c00006806a2ae863c],[0x7425687000001ff8dbb800032675176351ffff8ec0181ab8ca390ff49e007fae0c0030934127301febb00c8300672a5c0000de49065c8c79300d813ce00001f92653800007268430c603fffa972c0001834a0a9b20ff2c6007c130060ce82a8603fc2be001ff13eec0000ca600490c07c83007ffef2ca328643fe55801fecec9e000030923108231febbec000ffe8720304e03eb80613c00fdd2b0003ee70a2c1063c,0x39c5c003ffb9be000ca1905240c7d18030ef60007d51801ccc033265126031ff1618003fc1ee00193a189b490fff3807fe6c039635159241ffff9e6006b0c6270c430a7001c36f11f0000003ffc9ba093380fcab003e5980328c0182298c2310fffa7f000ead80ce000001c01a0a2b00fffebcc007992f0000e50945c2086c0c00f8b1d8c000007ff8395180651f9c0359c6600007e1f74c0000705262f0a43e1fc650c000000ec601ff26ac2528c3c]]) (by decide +kernel)

private def q61 : List Packet := ([0x46540200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v61 : Ready 3 q61 := playPackets_sound (bs := [[0x6e600fffeb700611282d1243e04d29c00000f87600ebf006604e2d2e03e626cc7000000ffecf2a2ac06391807ffd7580065f8037235187631ff02e003b0f001c48450c0000037826176401fe8ac00fb20a7e300000033724179801f66dc001fe3be0032694168501ffb3803fd1ef00064ca82b2403fe50b8001fd4c018158f80000ce6104148c7ffe32485b000000dce08518c07f8c9e000e6601befcdc000030953145701fef9a3600003e87803ee52a2aec83c,0xad6001b351c0003fc77707000006c48a30e403ffff2300e5e08591c07ff9c03fc97e0018129884a18fff7fc00182e00ff3854153621ffad3980003ff4eb1b0000060e8a252e63fe6298001eb4c00332c01bc4989ab10ffaee007fa5030f0000039234162801f5438007ffb1806d04a2f0043fed2cc0007f935800ca1144920c7fabdb0003ffba418b8490c77007ff2fc01f6432173201ffac01ff3b803f30ac2124a3c,0xfff5c03ad19b00001901b09caa0fffdfce001f5982146821ff0c6003ea835b00000da54c5a4806eac00fbf4c0036a89600006812a2ed0a31acc001f0cea0c000003f3b7000fa3028b4810fffff8245176241842c0037cbd1460000007fb57800d5240524807fffc96d8001aa410a1810fa42330b0000003f056c000dd64865d806ad600373e007c8c01180000184aa0caa18ff726007ff8246130621c930030b01bc00001fd0b780006e60a250603c,0x3f1a70003ff86784600000da4d0494107faafc003fc4730006480c2906a3fc27801fee47000d22545c94c7f89f003ffab918b0290ff104d7c00001fe491e00039856156431fffc6c03df806860c20c6a3fc5b007fc7b300033092190821fe583c000e3601cade2c000033645146531ffeab006c5780032074139821fe70c00ffca0c001b04a8ab818fffd738c000704ca2ad003b7807f84fb0003c13e00068ec62ae463c,0x3fffefc032984196801feca1d80003fe0a0e0001a1328ac118ff3fb001ffde0084e0087ff5e00e2b801931439e000000e0158659c07ffedf3000fb2028acb20ffffb3f0036754143721b7c036d980062f7800362942c000019aba0b2018fab34f80000ffe0906328e03ffffd02485e1487fcb1f0003ffb9360001b9028c3a98fb3e00f97007fd28700032593189621f7ac01bd9c003ffdac0070a40308403c,0x3f048c780000660c00ff9834134201ffd38007ffe0e4a30c4a3e6e7380003ffcc1a0a9200d31c00666560003eb8079c2c000d5a0c41e487fffcef0070c68290063fde530007f3e01f5374172501aec03ff0601fec06826c043ffff65f000c8c185d4907fa6ac003fdd08f80001c49a0b2980ff669dc0001ffe49d0542487c6582d700000064cd80036a3d38e00000068c4a304803fcffe001a2f0030e61600006648a2ad003c,0x37e01ffc17007d5c105410c7f8f9894c000003fc883d3000006e90a280c63ffffc090c5588c7f83be000ffa4770001a402892298ffff918c36000001ac12081c10ff12c4ff000001f5b80657e0033754172931feb2c00f87600fac398b2190fad77b00003fddbc006b30832e063ffa8770003831ab80000652e824c063ff6d801f4da5a98000006f06c284063fd9a7e0001ffaae458000036825163801ffcb803fdd630006050624c863c,0x3dc03c84df00001ffca018661907fffe07801a1418a1298f80b5c000395f600071616cf000000e148c5d24869700f23ec9800001f4e660006112820c683fd67007f892e000c818c5d4086338032cd8007fe3f0039704176901fffbce0003fc2d801b9480a4380ff2f59700001f69e006aecc000d65d050c087378035f2fc000189f003cfc02f00000184228ca418fcc0e256000000f868281c0000032843198701f446006bbc00ff0ec019203093b18f813cae00000ff6b58006852a270803c,0xfff726007978038935127051ffff04c01b482884190da87000724c00fc550c4c0000034793156231fe1c760003ff934a0cbb10ff20b001d7c03d59d8d80000066f0a309243ffb8e00da003478000001cb9a8bac80ff0f18007d27007c251451c947fd3e73dc000003fd0bb00070e4a260c43ff798003f2d180039574184901ff087000ffeb2e0290e03fffd926cbc0000019203081920d57007ffec508326c43c,0x41600ffffde019a328b2c10f85b003cb3001fbbc01f4392125801bbe00f10ba3000007fa3600cd218560807fee6e000ffbc6006ce8a24b063fffe7de0032764147501feeb00fff06a8293043fef46001fe1d803836217590185b003fff126006c6a82ae843fd4618001efc03fd19c84d2007fe613be00000ff9acbfb00000193c209cb20c97006f94518c000000faa854600000d95c0549007fb1600ffe4f8007124826a483c,0x7fe3601fe4c0e2f24c311d70001ffc970068e6a2104a32]]) (by decide +kernel)

private def q62 : List Packet := ([0x46002200,0x46202200,0x46502200,0x46022200,0x46222200,0x46522200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v62 : Ready 3 q62 := playPackets_sound (bs := [[0x7fbf00fd1c03f0ec6292043fff32c01f0892162901fffcf000fff2ec628a0433],[0x7ffba9f4fe000000c188c565c87dccc007ff8c87c0001b0120bc018ffb5800ff2d42e00006528c24ae633],[0x33c0300b001ffd4090420c87fd8ab0003fe70a9a6000001ca818c1b80ff206006c0e0032760060d042c6403ffffd96505158c7fc6d800ff9c039ac01bac80cbc00ff313001ff2300d0e404e0807fcde00c97e001ed150c000032084197631b0c03fffab600613042c8e4334c01807c003ffab190ba400ff998063e6003736a4e000006f286292063ffffc20c851640687803ae8c53000001f754980006a728248603c,0x25c03ffb0c03e8ae6264803fc1980e00001ff4b00c11d859d0c7d49c007ff533001a8320ba990ffaac01fe5c01f7683145921fe18fe4f000000fa176000d658c5d4c87ff5e00fff2108306e034260062e770000d416001f146eac0000035074196231fef1b000ff6660072ec4270a43fdabe001fe99b80033845109841c8c03feb5e001da298000c1648559c07ecc869f0000007ff8324124831ffea8b80003f718032a600650062a6803c,0xfca1c007ff8093108631ff7758003fc326001841189ca10ffff9a600d90d440e087d4601ff6b9c000f812309c4a8ff3ef001fe17e0039275154731e4cc0032cec001ff738036394189701ff070e000335ae00077ff53c00000e14d8509807fefc03ed730a3000000e09cc660806cf00fbf5800ff347001ca3189cc00faec03fff3945160251fd9c01fe8e0b0000e158c5d90070b00fbc43b000007e71c006a06824ca63c],[0x1ec7c8c00007ff6524103821ff726003ffbc22883c18ffb1806f3e0030260066a4c2108433],[0x7fff33e00712c632ea43ff1f007ff3065180251f7b98a960000007e032c0006f0c42e08433],[0x3ffff5472182301ff7a760003fdc01ce957000032863197431faf9e4c000019ec033e32c000191c209c2a0f99a08570000003fd0b801bc1b0c4b90f8cf5700003f907ec0000c15185c9147f6dc007fb0c03f08ca2684a34ac01e82b0003fe572c00064a6826f043e14e003fedf801b012098120ffff0bc007d90084d8807df8033ce4cb60000007ff9823168231ff1618003ffb93289cc20fc1b003fe9f35c00006520a208a43c,0x7f7fbc000ff59f001ab3a0c9018ffe2e007feef800e14904148c7fc8c0393b00199bc0036754120931f5b807ff46c0194b20b8410fda76b1c000003d380762c00e0194595007c27000ef385600001859800d9a0fc58000001c32a0a2b18ff10e00640c00ff5863185031fffff246c212643e3ddb57000000fc2e1380000dc20c499007f8b0af00003fd4601a04a8bb480ff1d8f0001fea58030683145831ff3c0c000fff120c3084a3c,0x1f1f007e5a3000674aaddc000000ce414654d07ffffb3ca0a0390fb1600fff7f60030385154621ffffe68e42c920379e007ffe398035493154831ff3300ffe6d0a20d0438d80733e4a1c000000ffdaa7700001ca428c3aa0d518018146000fff00462af003ff1db8001fd71af00001a3298cba18fd70548e000000ffd0c0193298ba410eb700657803fff9845159821ffffed20a2a9263c]]) (by decide +kernel)

private def q63 : List Packet := ([0x46042200,0x46242200,0x46442200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v63 : Ready 3 q63 := playPackets_sound (bs := [[0xf4b00d8f801f0b6007de18c58a4064ec00f62c83000007ff6753138921f9ec01d9b003ffb11a093298fffff0285192801fee8c00ff1bc78000712c42e6043fe79801ffdac00cd64841cc87fa3d800ffe50c8212e63ebaf000ffe22b000032945156941c52e000cb6f3c00007df2ec0007c0dd0516407ec5801f8ae007fca428b42a0ffae130001ffd5c0c60e407fb8278000ffe106a290a63c,0x103700074367c0000ddee001f3e0b80000d9c945490c69700f74488c000007ff2805183051fe8c6003eab8035e70019b2009b100ff46e70001fe838037384172801f216f818000007fe84c0037435139701fe18d9c0000ff80c01ca028aa398d0f006255406000003feee01b9328a3128f8f246be000000ffee526326803fffc9c366000006408c2e4863fc5be001ffc9e504a5cc7ffffb01a0a2b98ff5d370001fede545800000728ca326403c],[0xffa48e0001f095b80006872c2920c367e007614bce000003e6ade00036375184521ff1d7000fcf198000e4c185cc907fecc1b00003ff6b58001c4a10c8210ff97f3e00007ecf000ff2734174621ff352cd7000000ff568380006900a32b083fffed5c00ca4d4659d06ebcc000c713ce30000007f90600d021465c0c78e7000f3070007caf006e1082f0a83fab4fb00000ff38600675a7700000d5cd05658c6c27000fc698001fb8c01f7204168201ffffe4a6c30eca3c,0x7f8ee2c0000ff573758000060904306043ffff7d6e00039564173421fffccc03e12ca28c463ebb00f4e01fe84f2b00000dda10549007ffe549e00033694142531ffffd978000e5cd455a087fffe36019b420a1300ff6ae007f4270007cc150565cc7fbe600fcc7800faa03098128fddc030765e00007ff2465184201ffffcf8070c0a2ce8633df001aab407000003e5f803f0f80060e4c250e03c],[0xfce1801fe03c00d21d454a4c7ffff4e01c321093c80ffff81ef00035743146021c2c03fff68be0006ad062a9243ffff686c000e55904c9907c7a701800001ffc25cc5d0c07fc2c4c0003fcb80e180000184aa0b2010cd3007715d80003f25e89c00000e25d44e1807fb45af00003ff6c13e00001b1020aa390d0ee0018168b970000003fc91c006648a2b0403fca4c00638f8003a372e60000060a48207043fa24ec0000dbe01feac082b0e63c,0x1ffe58ce54c000000ca2506240c7f87600ffda2c00183290bac80fb4f77000037f807e5d884e1c07c67007ffed0ea2cf043fc190e0001fe8d8038094104321fa62356000007ff9053189421fffb5e00fc1828b4820fb57003ffe326000de09458d087ffff983a092318fa9c7b6e000000fc1f00062ee48380000039235130921ffffb006b56f6000037342194801fffc23003e104c26a4c3c]]) (by decide +kernel)

private def q64 : List Packet := ([0x46542200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v64 : Ready 3 q64 := playPackets_sound (bs := [[0xc4e00667935800003066006b3830000d9410415887ffe278000f963003aac01b4a1091c00d8ac006c1de2ac000000ff4c1c001b9328bcb10ff4043b00001ff1b00cc214496007f4b323000007fa956000c21cc501886745c000e007b600001f906e9de0000006d26a28a643fd199f600001ffd1d4c5a5487c7ebae00001fedd8037583150631e79c003a0aade000007ff4526106741fe176003fd4b00730a830ea43ffffd201c55c187cd0e001fad780061264210643c,0x3f62360007d8ac007c0a10565007fa4fe000f8c7003e50a824ea83fc061300007c55801f0876190721ff724380003fc830070a86326843fe7b007fbf9c0030583197031aec03ffe7fb8000ca5904e6087fffea7c006a4862cea43ea300fffcc1944254c66160037b01300001ad3e000d2de95600000184190ac010fffdf8037916000726c432ea43e0d269dc000000dc9801e6fe000dd5185e5007fa8600fb3c03eea4c268e03c,0x3fa3807f1803b5bf558000007080a261243ec0c00d7601ff4d7000ce1504dc907ff0a70003fc827c0006ca48300643e70c00ffe3a60037405153401b15800ff4c007ff0834176401fe24f000c91c00691d5d8000030436158601fffd37cc30000039864108521b4230003a4b30001ff538600039084136721ffcfc00fdbc03ec8e630c403ff564ec00007ff7634154031c7600ffff91838bb028fffd7b80035314f9800000650a6300643c,0x1fd1c03fc5be00194830bab20ca1c00786313c00000e0e300078b10cf000000e4d1849e4c74b00fdecb0000613b000fb3665800001b03a0a2c80ffbf7fe00007fd72025c0000035243148301f306007f8c1c0035324172401ff2300c81801ddf2380000de1085e4c87fef3003e9380391806c804252a03ff1ce001f13f001b0c034925137901fe9700fff0d80072b0828ce63ff913c000699e003ba3a18c000001c9a0092180ffbee007f89b800d590c426087faae00ffeb806d2a4252e03c,0x7ef700ff91806c70424ce03fc08e8e00001fa7b8007de118411cc7cc00fae000001b6700360db578000006af26247203ec7760003ff926b8000dcc9060d007ee157f000006c8dc000d7530006ae0c2e7003fd65801ffd424c50a007fff7f6003e10ea252ca349e006fc870000ff247001a81a0ab218ffef3c00c4298001c49a0b2480f87425f800000ffe3600700c62f0a43fd6e01fef10c000e58105ca0c7f88f91e00000ffcd8072ea630b203c,0x696001f3de000ffef0a832506357600744c580003e405c000c9c0c624c87c08c5ed8000001e4c037be08f80000066e0830a063ffe30065980372dedc00001baa1884b90d9d6001a63800ffe4b282a0c63f079f97000000fff2e6a2084a3fc47007feb9800e5a08655c07faf600ff33600646ea2846a3fff7b807d51c84e5c07ffffecb00060d2a2a0e43653001f5e00c4700730570000d1e185508c7fe21800ffe0f04268a43c,0x232c000d9d6001a6ae000e71c006b286290603ffffc818c59d087f88970003fc7f3000610c6312a43fc811c0007f85d97000033742163021fd8e1600007fa2f300035302139801ffe3d8018b245c000039324138721fe5ae003ff1027000060eca2e86a3fffed5c00d5cd841a087dcf0070b00ff6b4ec0001ca918ab200ffee2600382ee00064728308063364c001e214580000ffecae6285003ea7001d35c003fca30068cea2ec8a3c,0xffffc6c00cca504d4907fd10d580000ffb4ea600006864e2cb283ee7c00faae00fd692600001a84a0b1380da7801860b780000f38c0077a92d8000036734107521fe40c00ff35ef0001a0118ba300ffb418007ff37bfc000034095129531fec300ff9060072108306403fb3803ff918c0039874180721f1e19d1e0000007ff0974157201fcc427800006f9803ea10e2a6483fd085c00076f00cfdebde000001bc210a4810fc7a0f00003fee4c00612ea212643c,0xfcc780187600c54a87000007284c320843fc82c007ff8635109721ffa700fd7d2c00035936130821ffffeed062cae63ffffd438700000cd2145480c7f96600ffcf806e124292e03518064cb380003fdcc0580001ab4909ab10fa09ff1c000003fd644e0001b04a094200ff481c001ffc81d45c10c7ffff6700704e0246c03fffef48098000039023185401fe23f60003e33803f2608250e63c,0x7fff133c001bc218ac818dc7007b04f0000ffacc01ba29893a00fff4700d21b3800019c32883420ff0908c0001eedc0032c6c0019041882b90f0f980018a74300003ffb29a0b2a10fff423000dc3694300000066e0c28ec638d807e74f700000ff28e00648ca326c83ffffcb8034583145601f7e98007dbb00723f04b000000d4a0c4210c7d390980001fe8bc00d8208421887faec03cd807fb4c28abb00fcc9160000ffec10a2d0a03c,0x1fc93d8000fef3003eeb0630e863e16043800003fe570064ac83080632]]) (by decide +kernel)

private def q65 : List Packet := ([0x46003200,0x46203200,0x46303200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v65 : Ready 3 q65 := playPackets_sound (bs := [[0x1f9ec034be00695bf3f000000c918c4d0087cdab0007ff799e700001c49a89b390ffffffd800e180c4dd407fa9600ff7f806e8c6208c63b180667a8c5c000000f88ac0038293198421ffffeec46269003ff4e01fe454600033075106941aa3003b1f2a5c0000018a5800eb7b00070f282e1043fca96c0007fddc039564135021ff2fdc000ff562c00191b28a4b18fffb59e00007fc1b8f80000dd58c65d407e0b007fbfc03ee84c2d2e83c,0xfcaf007f97e7bc000038364180521ff5e6003feafb000730c632a863fd2278001fed6007c0d48501487ffde6000fe3e00f82ba0ba820fffffbc038573165921ea600c4fb16e000001f7fd155e0000007268a20ec63fec26c0007f9f4e60000da40c4c2086f5803ffff30482f0a03ffd0c70003fb38cc0000192a18b2c80fffe079faf000000612a6212c432c9c001e016000fac7c4c000034370192501ffffe0ec6308a43c],[0xfff283f6c00001b1480ca980ffb6c01ff978035273178501feccc00ffd63001c8428ab210e47801d14e04c000003ffa4380ac180c4e70006ade5c0000ff94c01c9aa0aa410fffc63801f2904183721ffff0fb60c00001c4a909bb00fffff6034175931ffd2fb80003ffd803e924c2c64a3fdee01ff15a378000034506127651f053001ffd5258420987fcde00fff012a32e0a3c,0x19c007d491e0001fcbb001dc9800d2594590c87f88c6000ff7cb800680c62ae043e3be003ffc3a90a3190ff1396f00001fefd3000de58840d087c436580001ffef00e5008609007ffe40570000e59cc5890c7a9803f9b00f98120a0398f170075a4bc0000efe70006737d98000034032123901f4600d5a0e0001bab00301c560000686c42e0c43fcf66001ff306e300000ce4905a2407ffffb9428a0328ff73118000687803ed8580006412826d083c],[0x1fb052d80000fa7ff00039572152401fe98df80003ffacc18ba118ff0bc003e8a4c000ee87c00068e0a30ae436470018c7b00032bc01cd600e1c10559c87ff7670003fd1181800019c928c9418cfec007476fc0000f0bc007635f8980000033850187501ffc5b8003e4618d8000037942137201ffff906006528c261283ffe8c007fa5c038735108931ff77f000ff40d6000606e82a6e43fd60c007ff0254107821ffff7338006692e250ce3c,0x705c01cf3003fcd278001ca1b0a8318fffff6423184501d8c03a69f2dc000001f656007e4108596407ffffca9b0b1aa0ff0f8c001fe69f000d81084e1007ffff929b0aca10eae6001c9bf8000ff41c01cb2189c480fd0b003fff8563186421f9ac01fadc01ddc037964105421ffdd0c000ff202eec00001c4ba89b020ff6b800ffdf353c0000039574183641fee3803fcca9c0006412c330ec3c]]) (by decide +kernel)

private def q66 : List Packet := ([0x46503200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v66 : Ready 3 q66 := playPackets_sound (bs := [[0x7fc7803febe019c828b1aa0ff4bf0003ffcc794c000033684192741fed96003ea5803b18072e4a204c63efdc00fff557e00030624148521fe3b9e00036eb8007aff600030324159401ff342180003feff4d80001ac13082310ff2dfc700001ffd4730000c80d84d6507fae01ff0ed600030526104231fe8d803fe0f28e00001a01a8994a0ff2c6007ff8026135841ff73803fe05bb000072c8a304863ff963003eaec0292403c,0x1ff7e00ff0af8006ae60304603f7700fffd1588661407ff601ffca78003ec468272803eff00ffffd8038963143901ffff87c0600006904c28f043f47803fedc70007da4904d5807f99600fd1c03fd3001bcaa0c0298c66e001af6976c000003fb0c00ce1145c9407fffe17801cac00a2980fb97803000003ff989800033804159431ffeb3006b98fcb80000037604189301fe51803fdfdc007304c2b0803c,0x18b0065490700000ffe650a32ce63fe0f30007c93ae70000066a08312e03fc4fc007f9530035094192601c4e00d389086000001a5c03a3c01cab2083490ffd853300001ff9300dc2145e2407ccb2e0001f8ab60006526c30c603eedb60003fe4601f6324137401fe8ac00ffe6c482e926385e007fff2300dcc1449e507ffe4b803ef1282d2e63fc413f00007ff4600d1c984d5c07fd7e00fff87198000064d28304063c,0xfca3e001fea8b80034803193801ff183000ffa5ae0006e4a62ac8635b806198a600003156006148554c000000e48144214c7fffb3c001e8dfc30000038394186431fff598003b36007fc3830b43a8f886df3c00000320c019e087000039704167521d85800fefb0007f88e00d9e50519c87d67007fb67380001cb9a8a9480ff4be007c5b007c81905d1807fee600ffe092430ac03f4b00edfe001fb7807c8e58541907fd1e00ffef12432ea43c,0x9380197d37600000ffe40a626f203e5c01d678d9800000ff1d78006cb08324c03e2f6003e9c7000d80d0596087cf78003fff9825126931fe2857e000007f95e00c24d05c98c7dec7c86000001bcdc0036d88b00001aba00ab200ffe53001ffcc114565807f8ee00ffe0c862e6803fc0a30007e8b7dc0000605062ac803fd72d300007fb1600e0c185180c7fadc03fc58c300007210a2c5003ee9794f000000ff3d8060f282a0c43c,0x3fff9fb0037325120631f0a6000e116b9d8000001b686000c3bfc000692ca206ca3e956e378000003cadc001c955ec000039652153801ffffa3800fc4920acb18fb3c03cf807ff0283130921ff29c580003e07c00f82428c4990ec601ffea3801a7158000da1cc59c0c7f98f800fb6f800f92c98a4390fe71800ffe58f1800032584103841be70038faf0e000007fa6ac0038235169241fe1c6003fe64d800184c18ca418ff4338007f46795c000006f0482a5063c,0x1fe4c03ffcac18bb190fffff00e6c000036384105931f69b7b5c000001f46b80066e0a2ea063fcea2c0000d88c00691fbc0000e58d05d88c7fd1c303000003ffc4818ac100ffffce01f7056193521c4e00fffc5b006092a2684a3fc66b0007ce54f1d8000001a0328c4a10f83167ce000000d73c006954c300000e081055c807d9ea0ac000007f8f27f80000d20185d8c07fe5e00ff1842e00006eac8284603f01803f73803b3478000724a8290e03c,0x7fc96bc000641307f000000e18d449a007fa5600ffb180712482d00837a2c001d04f8000ff4df001b3c9891a80ffe2380332770001b94989c480fa6d3cc00003ffcc1a0ba918fa72428c000003ffffb000660a8312643fe9a70007ff2670196501f4b807ff53d8006e0a8270a43ff55801fff3f30000dd590411887fcf1800ffc89600060b282ed003ffffce0946590c7bf00fece300007f08b6cc00000646a8327043c,0xf84c000ca29700007e7d70007060a240683e2c860003f4700fa1c2893180ffddb8007cc189ec000006650a301283fc83006c1f000c4fc006a0c828d243fe3601ffc0a584e6147d51801f44d80061e11060000038725160421feb72180003fc70afd800001b0398bc210dcb801beac003e7343800030326107321f28c01ffcf00da0d054d8878300c60e001f71139800006604e26a483b180616e9cf8000003e9ea6c0000d890c595c07f823800fff0a4626c843c,0x36f800c2aaabb8000001ffc21d461e507f8bb003cbc01b528f80000e25c854d007ffffca030ba820ff067001fe9ab80034703179521e27003b988b00001fdf80684ca2ad2637f806a7380030d0c001c2f0037093149301ff4b00ffb36006e4a8272a43fdf3007c0b1180001c2830c2810fef638000ffe0f0c0001b148093a00fff807b00001ff28430000dc194419cc6cf00c612c7800001fe77f80035243178621fecf803ff47c006b0462b2403c,0x1c34c007ffc933800072c462af203ffe270038e7180006126a2ad0432]]) (by decide +kernel)

private def q67 : List Packet := ([0x46023200,0x46223200,0x46323200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v67 : Ready 3 q67 := playPackets_sound (bs := [[0x3f1a780063a60032e21c0001a1030b1018fb7c03ff844a0bc980f819cc8e000000e6b700074c0b0000de60c4de407fffe886001c4b28b1a28f2601b6e23c00003adc019d6c2600000da08c4c9007f84f003fa1803e0e6a2c64a3fc484e0001f749d06000006f008208e43ffabb0036d8b33000001c829094980fe7c03ff18039621e0000724ca2804a3e445f0000ff0960064a6c3120c3e7780349c01ff69c00dd518481d07c50649800001ffe73d300006104a2d3083c,0x3ffff9046148751fff0bf0006745b2b000000e150c65d087c21b0007ffd9bb0001a4498b1218ff223580007f02dbd800001a3c9881b10fcac006ada12f000000ffc77001bc22883a98ffd0eb0001ffe18945e6107fdf29c0003e61456bc000000d15884d0087f80f003f727600036285138251ffff55c0184b989bb00ffe40c00c48e0600001bc210b9400ffe8d803e0f60007124632a643fe6b007c538af0000064c8a24f083c],[0x3f5ea60007ff4592157421fffff4f001a13b081328fdc9800ffe6eb76000030354178031fffa0e3777000000303841093219de00f19cd7800001fdc6dd7c000001c9930c8398faee0018d7b1600000fe3484c000033745182501917e000cd03980001fef58030584158231fa878007ffea960006810a2a4c83ff37801fe5b180037594164731fe8dcc000ffadc01cbb1884a98ffa5b001fe888e00039324136801ffff67580060a8c30a043c,0xfdc7f0007f457a600001a11809a100ff34c01f16c01f2086152731fee7803ff674360000183498b8298d8f18001cf600fff2d0a2eb083fd57801ffdd6506508c7ffe8be70000c0a544218c7db2c006df00f942a0b39a0ff61807fc80300030824160321f797be00007ff9864124701b87e000c17ed600001eb96000c1938001b903082128ff726007f9efc0035982194321ffff4b806c84e286403c],[0x3f660e7800007d5d801f4762138421ff598035d807dee01c0128b4120ff877ac0001ec3003fd201858a147fe04f0003fdee019a4b0bcc10ffa5e7e00007fd2c033974193521fedd803eeb00fa4ba8b39a0fef492f000003fca3e001cb40093380fffec01f5d4c00191b28c8398ff64f636000000fb4fc003e7128330a83fffe958032507174501ffff0ec01834a8cc200f55801b295cb30000003fd5700708ce30cea3c,0xf4c730000f90318000d9648656007e13e5c00007fa78df300000064b282c6803ffffd160c519c87df1f5c00007d09801f0854152731ff6300f4b801eb925c000030386174651fe4b803feb70060486324063d38065faf9c00000fff008a2a0c43ecf51cdc000000f87cd27800000c8d8065d007f579746000001f4718007e42144e1147fffe08ac0006c128290c63ffaec03fc0e104e1d0684c00c36700070180376d2eb6000000612e62f2a03c]]) (by decide +kernel)

private def q68 : List Packet := ([0x46523200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v68 : Ready 3 q68 := playPackets_sound (bs := [[0x1fb835f00003ff68df3e00000184a98c9900ff01f001f0ec01f6372180321ffff19c01a43289ab90ff8edcb00001fe1660038204106321ffd4e003e2f6003ed0a8248c030218006faa6000346c01928d92b00000038723145621ffff11c01a9810bc480f0e58001e934fec000003ff9a028b2820f8024300003fd387000670ca2b1263e83803efe780032f0180006f0642d0403ffa3f0007ff5903143021ffc97e0003fc4156c00006c8e62a8463c,0x777ae0007f8130034af001aba18aa380ff26b001fee4c00c211458e507ebb801ffe52144d2007fab6e600001f8bd9ace0000006ec46273003f1045600003fa2780038026127431ff5a870000fa9f800fbc1b0ab420ff1598007d8f801f2794183901813003fff287f0001833a8abc10ff0c614c00001fe5a3000d01d45a4d076ab000c58e001b4f003e1d5600006a7282c0643fdeb007ede01f9486128931ff97803fdbb0060468209063c,0x3feecee00007d7601f2064194701aef003e93f93000001dcd800e0aa700007124c3284c37f8068bf5c0000ff247800706c832c083fc94e001fefdd80036305197531fead4c000ff0f75800072846300843fdce5c0007fa4cc0038694132041ff498007fccc03ec48a2e4a83fffedfc00cc9d0614d07fffd32ec00070a6832ec43fcdde5ec00000665803f0c60039875179651fff87600fa4c309cb28ff42b580007e24cc00060c64304e03c,0xfcf8b0007fa93800e58106094c7e9ccd600001f7f9c13600000071268249263bf6006d53000fa5600f921b0c24a8f89ce000ffeed062ce643e66e003f7807c9d801f8495167021fea2f000ff1c6b600000da5d45e1907ffe87a7800033094105621fe41d8e000007c27c61800001b482090398faec03ffde01f6485198631fe361cb00000fc4e7ac300000038963157631ff0b00ee7007d9e01c9030b0490c4c70007cefea98000003fd52bf0000612e8205063c,0x1f3e01f23b001cb2c60000e51945c9907f9dcde0000ff20c0191ba894a28ff19c01f28e006a0c830c603fdebdbc00007fabc58000e150c521407fb38bd80000fcee00fc81a8bb100e77006071f6000034ff001f7892185401ffd2c780003fccb6001ca310b4a90dd1801d6af0003e4e163c00000d940c521887d5d57ce000001ffda1d0655c07ffff82c90ba280ff1b5c001f67807e09584189077ce0033c81600007afdc000d582730000072ce820e683c,0xfd72c006a8c00edff9b6000001c04989c900fb8e00fffc1d4c610c87c77d1598000001fbc656c00001841a0b39a0ff4998007fa3600d51cc4a1807ff9d909ac00000191c80a4b80d356001fffd8383e00000d8c90412087f4f801ffd3430006e0c620a863f2300daf007f80d27000032645128731fffffa3001b01a094200ffffdb2b1c000006490c2a7003fdee01bb7800c6ab4358000001941a090418ffe68e00392bb266000000680ea292c43c,0x7092376000007ff0534160521fe963000d95d80018213b9800000d894c4ca007f8dd800fffefb80006ce4830e083fd2fcec00007c2d801f5c037403107321ffbcc00ff87e006e486312463977001d3c04f800000ff80c0181a28b9828ffd84980000ffece482c8463ff44f0007fe5e00e249051600693f800386eb9800007e71c007c1890496007f89cc003fcfae001c29b0b4aa0ff91e006cac00f1daddf00000072a082f0863e5a0ce5c000000ff6ff9e00007286c32ec43c,0x3f67807ff7094156921b4f003904d600007ff8253170531fea8c00f8ce00fb9300b1200fe6c03fff6935184901f7f807ffed2a832f003fffe8d8035943178431fed14183000000ff2101a8c000001c3298a9c10feb007fd7c03fb560039753197801fb064b00001ffc9a4c5a08c7e79801ffddf006ce082c4e03bde007ffe098037803198721fd1ae0007ff85e0065006251203c,0xfdf0c007ff5736134021fe57803fc7d5c0006a72426ce03e9c93c0000ffe4d06212a433d8060ec458000030adc001c19581c0000037493125701ffca9e0003ffce01b2990c2300ff0ec01ff7807c9cd05820c7ffff43006406a32e083fdc9c007fac398000cd65865cd87f8ce00fff0c8a2ce643e536003eaec00f1f80184498cb410ff053001ffe6098654987fe736000ffc180712e626ac03c,0xffbeac0030b42018000006ae4830c863fe07e60001ffd64d061c087ffacc01e51c0030684146701fffff072828d063ff2601c7b003cfaa08c00000182b98b9400ff9bc01ffdca54525c07e3ae001dce00ffec70003356006c50a208ca3fc55801fff4b000e098c651c87fcd638000f45801f4376106421f2fc01ffc7ee001a43a884c18ffff91e00007faf8fb000034897140931fffff280a307243c,0x7e8bc00fdc9412c0000039675186701ff15c00ffeb0c62ed0032]]) (by decide +kernel)

private def q69 : List Packet := ([0x46033200,0x46233200,0x46333200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v69 : Ready 3 q69 := playPackets_sound (bs := [[0xfd60037a866b8000007ff2694174931dc600e29e001f99807dc90c658087f9d158000ffe6e4c300e83ffffca0d050d407e49801fa3c018a2c0035674182341fe62d9f8000030fe007fb1928c1b10ff6b8ab800007f138018d4ac00039875173651f3f3499800000627e00365d4580000660842ce043f398007222b0000ff9e60064906240a63fff601e1300329b001a81a09b400ffff9a9800d4e0065d007fffe771c0007008c2d3003c,0x3ab5c003fd6e01c9820c8210fffd03f1fd8000001a81309bb20fffff09db000032634109531ff05803f73dc000fa13b0a9c90ffec0060e78003ffcb3a8b3ca0d67007ff403c001f6492135421fe0898003ff931a0c2010ffe4b001ffdd88c524c07cb4360001fff1ac00730a632e603fdc9801ff65f000e25946580c7ff20b0019cff0c000033504147821feb807ffe52e82e6843c],[0x7fc3b0076b9e00038073176501fe40c00ff5df7cc0000191c28acc10fd1c03fe930001ffa47000e141861a507fb3c033d8077e824b80000035203124901fe41803fddb8019b4a0bca18fffc6980182c10c2180ff31ce0007fdb600d1c0860e406bb00d2d41e00001c2f003f6d797800000612e62cf003fffea83000c11c85cc08774e003b558006d7803b0a03380000072804308c03ff5b007ff6394182341ffffec1042ae843c,0x1ffede55c0000dd08c5d2006b66003c7cb13000001ffc0d50516487fd43003fc1db0006c0842c8403fd6e01f2bc01f7293139721f82c01fefc01f14a180000cdc90609807f52b9e00001f05aec0001aa490cbb00fe4c03ef51800341873c00001c2930c2c90ffffa8c032853196421fcd807f5c00ff993ce00007092630c643fd700fc4e00d859016000001a14a8c3228ff5c0359ef0001feb7b70000e614c5a0c87dd179b800001f24ad4e600000072c082ed243c],[0xff13c007fb270034573156421f23d7616000000773803a0630380000064e8a2724833b3001fc09df6000000fdc2ff000035782198601febbc00ffe72a82a0e43ff3102c00000fceb700037563163421ff570c000ff42d2600006cb0432a843ffe8c007dbf801f4872136721f7d9e73000001d5cc00375b1f960000006684c252ea3ff8d2c0007ff2034169801fffff0e462a9043fc4b0b00007f1f007cda10418d06ff00fc61800f904ac00006f24c3080a3c,0x7f15060003ff3098b80000034726176341fec300ff4fcd7800006e08c24c6a3fd27006cf00cb3006610a2ac803fd4601c2c03d0ed260000060f08212463e1138003ff98f0033705186231f517001f5b807ce514658907ffff9cbb0c3480fe7380018df7fdc000003e068fb580000036974197231ff2098003ffb8310a9300f0601829800fff24ea309243fe07801fe0d9600038305176031ff7700ffe46082ca603c]]) (by decide +kernel)

private def q70 : List Packet := ([0x46533200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v70 : Ready 3 q70 := playPackets_sound (bs := [[0xfc516001f4b397c00001a0398a9480ff19c01d1c03fc0a50619c07f94600ffd38066e0a32ae63fff3dc5ad600000068b262af003b26c001a38c003ffa3c2883928ff2ea780007fa186000c1cd84e59477fe0037e12dc00001f7b807e58906500c7ca9801c6c03e3380324b001b23a8a2c98ff63103800007c2cc007ce49454dd07fd15b60000ffe50ea3048a3e7de003fc17007c0c94649007f88b003efd6003f24c8270403c,0x37c032f6fd6000007def6f18000019a3a8cb280ffd16007c200b00006720c2f1283e8db8003ff026001c33a882918fe45c003fdc8e001c12a0b3980f94a1c000389c01cf618000c9418648187ffffa01a8a4010c77c006b9860003c45800643dfaf000000dca0c4d9007fe2e00ff73e0070c8a2c1243ffffc81cc492407fffc19801a3928a3410ff7449e00007fba30037084184031f5fab00019eac0036935600006704a26d283c,0x1cddfbc00007f9c2fc00037236172451d0b003703c001f0660072a682ad043edc2980003fcaf006a1282d0a0332c01fffbc1b0902a0ff681380007ff8936108751ff74f000ff28432e000000dd81458e506163000dcb19ce0000018aef00033cb4700001c12a0cba18fa3f63e00000fb930036375194301a67800e082ac000070b00d13ff00006cae428f003fff37c2af000001aba10bc100fcde00f9f5c0036145800060d26326c03fa5c00ff1fe006e06a24ca83c,0x739db8000776e0033fb893c000001824a8b9300ff823001ffc14d0655cc7ffc600ff42dc001b9820c0310f0430006e198003fc688260000036345126431eb8c0038fbe0007c6afd600001bc020c8218ff247001ffda50c55a407fe7c030f2c001acf2136000000e61c85c9807ffffac4a0ac480ffdcc70001f3c4380006728c2a6483fff05c89860000006690c250803fca3007fa70300035746169751aec035caedae0000006f5803bfc3180000664c824f003c,0xfe07801ffe024c655087f8a76000ff904f0001a41a898490ff62c01f44e0f00001f6942198701f9fa9fe0000067f60034dda938000006a48c2ce043fc0f801ffd48d840c907f9abfc000328c01adac0036380178501fe7ec00ffda78007092a20e643ffff56c578000032485198321feef803727001fe2ae8c0000037045128341ff3300ffb8ed800066b28261243fc7803fccdc007e1c08610087fffc07c006d08a32e6a3c,0xab803abdac0001ca2c003e4a8c2cae03fd24dc0007fa98b00039275190431faac01ffef00fbc498b4190fbc3800ffef700e14d8421087fa12de0000ff823d1800006e4ca240c63fc6a70007ff05c0039823130921fd73001ff91b000fc29a0b4820f6d80187dfb6c000003083001c3852a700000034685143651ce7c003933b0001fffbc00c18d45094c75dc00d2d747800001f800a7800006924c20ea63f6300d974980001f32cc001f7562126401966c00336d8007cb8d3b000006d1242c0a43c,0x7d3807ff303d3c00001ca92094380ff3ce2e00007c47007c9e105d24c7ffff9bb20a1900ff09e007c4d611800001b4b80aa100ff4ac30001fffb8037534193701fec0e003f36d36000033562132401f4d58007fcd2f00039875186521e71800c493700007fcb2e000d9c9061c086419800358abe4c000001ffcd650548c07ffe18e600037936134701ff77803ffacba0aa010fffec01bd600ee69c7c000006b2ce306c83c,0xfc58f8001ff93c00ce114411887fff0c53c0000e14d8648187d34300065f80349f77800006e4ca2d0803f826003ffe1ec0033974169041ffff34c01ab3a0a4b98ff746007dfe01f0763145231f02ff16000007fa5a38000e49905e58c7fc8c03f44e003ec4a820ea43fd700ff571c001f8974134721ff8fc00fe6f003726006d306330c03f6d803ffda7300039635127831ffffcf806d06a309263c,0x1ffffb3820b4c00ffc818007f2bc007e51484c9c07ff3d8062a0f0000cc9d8490147ca193d6000001fc9dcb800006e7282c0a8399807ffeb2c00e4d94480d07ff2bc01ccd6000c91d8655cc7a1803c1ce600007f845f00033642147901fffa0dc0038034162401fe4b803fc1db000700ea300843fc6ec007fc3498000d89d050a0c7fe19c00328c01fe6f0a321063e93803fe75c006e4ca206843c,0x7ffae0185d48c700000037946164301ffef00ffe04a62ea843feb7006a18033c7cbae0000006ce0a32c043fcaac007d57007c99d45008c72300c17be7800001ff15c00e59485cd4860b803ffafbc003f2508252a63fff3bd2afe0000006e80a2a4063fff5e00c5e42c000066a0428e603fc43d60001fc796038000006cb28290c63fe8e01ff718036325152601fffff30a82c0a83fff6b2758000072f06268a43c,0x3f6ce007ff5236136951f02ac2ec000001e22c0038835b8e000000704c6286c432]]) (by decide +kernel)

private def q71 : List Packet := ([0x46043200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v71 : Ready 3 q71 := playPackets_sound (bs := [[0x393f58f6000000ffe8d062ae463df80732f8003ebeceb8000034976173421ea600f36a1600001feb8060a4c250e6391807b474c0000d88c00713266000038745173541fcf807d43007ed99c0000e5e185e018621c00eef98001fe8dc00d8a10411487f7e01ffc9199800019cc20b9b00ffb03001fe7a3e00038350146201fed5c00ff6f780068e4a32a063fcb1801fc7c01f5394146821ff40b580003e426e0003e072a2c0483fed3801a7ce000d5c00b000007308a330483c,0x28f006a73ddc00000ff01e006c5262a8043fd1803fff3645182541f74830001fef7a1b380000030463143501fd37001fffc3aa0a1b90f90600fe9c03f286a269243fc09801ff2e60034603135721fe376003ffb0db0000672e432ac0329b001fa3c01e8378000d194c591487da3c007e6601f684516982195df00035fe02e000006698035e062f8000006b00c2e4683fd8601fe9a88e000036725196051ff246003d1f001fe8f0a264e83c,0x10bc00cba1c0007f81ef00037426109851fe41e003ffc1ca8c39a0ff3c039dc01ff8860036893120731feeb00fe9c039065182741ffff6ae0068ea62cae438d806cff30000e1f801f38ef9800000e08d06594c7f9a5fb00003f6f00f94c20c9aa0fca600ffec0328e006ae6c2a4803fd40c007fc9fe3c000037284130241fe2c7000c75e001bd6f00030394149531ff186003f05803ec90a250c83e8078003fe881c00068a462ae063c,0xfe9fc007ffef0039875198431fffdf25700003f264c205283ff1f007ff9654186931fef700d4b007f941a8a1318ff6f98007f816d60000de5904a0d07c11c007fffebe000726e42608436e9c001ed5bdfc000003fd7d7000684e62c0e63fffb007fbfb800e24d4412487f8693f80000ff746c1800006840c312603faa3ea7000000cd1c006eee5ce0000038736173941f1d67d7000001ffcf00e48d4499507d75bb00007d8470006a6e82a0463c,0x1fd13800fff2c6a2c9243f61130000fff210820ae63fc61c006a58032e67bdc000001a1418c9298ff352f80007ff6543176921fe9ccc000e6f006aec8c60000035984163021f4dcca78000007fd49e3600000d00d465a00737803e3b803fe08560001a3c10aca00ff21660007ffe101d800000de0d44de507d206b60000196ae000e99360001c3228bb128ff228ff800007d9badc000070ec4270a43ffcbee0001ff2b8030324124301fe051c000ffe112626a403c,0x7f3ae003fc95f0006f3082f08031]]) (by decide +kernel)

private def q72 : List Packet := ([0x46243200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v72 : Ready 3 q72 := playPackets_sound (bs := [[0xfea3801f7c04c0001cac209c300ffadc01fefd60034386102631ace00d506001feeb00dce0849d007fb166000ffe6084304e03fc746001fe1e7c000e5a105d00c7ffffaa310b9180fffc09349c000006b048212a43f29803ff83c10c8310dcf007795a8f000000fefc03115c001c01a8992a0ff5ac60007f9e3800e114c5e00c67b00ffff83298a9b90fffe700ef470006e704326c43c,0x7fee70063d8c000d18c84a1407fe1801dfde000ff7ce0070eac24a863279e000608ab0ac000000ffe64ca3268a3f93bc000ff68be0007d00d85c1507ca898001ffc917300006a068300c43fffe5b4ce000037206167031fe5c6003e7b00d94c0070e4c312683836006d08c000dd6018c4d60000c9a10619487c69801ffcff801a281094b80fa85c003ffbc818baa00fffff3982142301fffdbc03e93042ac643c,0xffff7c2bc0000d098055d007caed8001887003febbdf7000007306e26f203ffffc1cd4549cc7f8b801ffc6a7000604a628c643ffffa5c00da54c611487fffd93e001bb018aa018c1700729b803c000000ffecf2628e643fd8d19800003da3001edd23c000039872163501fff3b000fe7c03eb0482cf203ffffc1914482107f8e600dd5801dcc079c0000039265124351ffe5cb0000ff95f600066e482c5203c,0x3f1910f00001b3e00fc2c039724198031f15253800007f2cee000184318a8310f94600fffe491455d807e1ddd4c000007ff230615094184b00331ac001f06290b000001cba1092b00ff32660007ff4783190831ff947c000ff10a60006a40c2e6a43f01803ffcf600e2494481907fbd5e000fff7b9600006a04c2c0ea3ff27b0007f9ef98000e1c905d20c701e003c1807ff7e00d0814615807ff7007ff40e006c46a246c03c,0x1cf801c42547800000ffeb00c240c63e70c00f9038d600000d0c944d50869118003a837c00019fb003d398006c64a210843f23afc0000ff41c01984a89caa0ff20f001fe9700da50854d807d03801f1dc01d85a47800000c2498650947fffade003f21082e0a83fce1ac0007fbd7fc00006130628ec03eb037700000ff3e8c001b2c10a9200fffe158b80001a9320aa390ffee7803fd48d0592487c3f801ffc6700712e62ca063c,0x7f4406b800003fddf6c000612c632e6431]]) (by decide +kernel)

private def q73 : List Packet := ([0x46343200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v73 : Ready 3 q73 := playPackets_sound (bs := [[0x1fa1e00ffe04ea208a43ff8c700340bd7d80000070ea02e4603ff939c003050d83000001b04a8c1a80ffe4b001d43003acf51fc000001a9400c1180ffffa070039703158421f7ef5600007d8a714e00000199428a9c10fffeee01c4b989cc00f8a5800ffa0b600060ae628ac43e59803ff9f4bc00035683186321fe4ec00ffc0f7000181a28b41a8f8efd5600000fd21800fc4a30cc318d43b000764a9e18000003fd6700680c630a463c,0x7fe41f800032bc01ff068c26ce83fc67007f3e01f6293192801ffd1bbf80001b0498a3980c65c0061b46600003fc300e0001c9428a9b90fca08180000f892060000de098648187c70c007ffed12a272843fe1df0007fc8c034982106821f72370001fed74b800035873186431f725286000006127000e9dd9f000006c708264c03ff209b00007f938ac00039603150721feae70c0000f94df380000e5d8c5490c7ed4e3e00001a5600c8c7b00006a4ec328403c,0x7fffece8a2d0803ff13801ff685600035627170921e17e000dc1f3c58000001fe08e0035463153901ff38078b803f9b00f9a3a8cc020fffff8245106721ffef00ff2760070d2a280ca3fd98ae0001fb6c01f4275127841ffff0960070e48204e63fc41c007eca98001c2b90bb400fff8300c23acf800001a842099020ff956007cd76c5800001c29a09bb00fa905580000ffea6e82b0483c,0x7fa700ffe70ea330c63fc9c6001fe06f1300000da014564907ff28c019ad827e000000e09906498c7d672980001ffd601c495d87ffeff00e25cc4e5c07f957c003fbcb80032670158301fe6cdc000fc6c03eac68300e63e7b00fffb771800037824138621fe9edc000eb300691ffb00000d1418609d07f83f860000ffb03001ac1309b3a0ff347001ffb2f00019ca90b2010e29e001c6789600000ffef06a250683c,0x3fde6007f973e000c15cc6098c7ffe038000ffb1b00183c10c8410fea31b00003ff2e8b8000039284179501fe29f8003e2bd8003e8eca2c4e83fcb300720c00d253d80001c13a098290fc2058000d67007a02cbf000000e5a1058a406afb000cedbf00007f9766000de54c49d4c7fff0f087b000000da094658107c13c007cf6d8001ad0fcf0000030842128501ffc50af800000617600386d6000670e8312c03fd9bb0000ecbe00190dc2c000039325180421ffffe6ae0306c03c,0xe67c00ffe720a2ec0631]]) (by decide +kernel)

private def q74 : List Packet := ([0x46443200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v74 : Ready 3 q74 := playPackets_sound (bs := [[0xeb8e843c000000ffe70ac250e63ff5b007cfafaf000006c708206a43f3fc00ffe1d8037326128031feb3ba600003eeb00f4f801b92b09ab00e94b00073f18003ff82118bc190c25b80018c70ccb0000003ffca328a3400ffb47c001f2cc01f9570156201fe886003ffabb20b2290d0b8018ed0c0003ffc1b10a4b80fb0c03ffb7c034253183721fe07c00ffeb2e62cb243ff95e00d1fa2c00006e4ca252e63c,0x1e57007ffdb6006c0a82704037b806b5ac600003fedb00640a62a4603fd73c007f9de00e00904210c7fee600ff0744380000612c630d243e41e003ea300ff7456194061fe1fc00fcabff000038945184301ffcf00fffdf001a3380c2b00fffface00c1a0c4d1487ff1ec003e7806af2f0000d9c90649407f83df580000d06e001e3b800c1e585a410675f000d874b00007fe6c033802195301ff8300ffeea6c210c83c,0x1fd7c03fcdd14520807e189976000001fe13f798000037035105821f941b80006abc00fac98f8000019ca90a1a90fd360b1800000ffec0e8326083fff51807d49d04dd486afb8003a8ca46000007c8018001f7984148701ffcec00f87600fcc218c4a00ff385f0001db300307dc4b000001bc9a0a4a80fffdbe01f0473187321ffffe0ca424ca03fd9e01ffc18c8550c07fb5d800ff5599e0000648ac272ca3c,0x3f147800723580034000ff000001839a8c1380ff57f8007fefc036534127601fffff04c627284359c018bf0bc00003ffb9c30c2498fb476000ffa3c0194830b8210fffff9285139541f306007ff53d8006f04a2ec403fdaf7b00007fc73800d2254590147f0970007ff8423180921ffffe4728272e43fffe2d8038463127901ffffe652a30eca3c,0x1fae01ffcb21f000068eac325083156007c83c007dae0034065134201fffc3000fa49800d8c945da007f81598000fbb8018e35a600000dda4c592007fdb4e60000ff56ec0019bc90b4390ffb47f0001fdab001f9053136501ff9b00ffeace82f086377c01fffbca28901a0fd1c0077142af000000ffed0e628d243ea300fff53b80030875164501fee66003fe77006530a2b0c03f059f0000ff484e0006d28a32e603c,0x787d8007ff46d2e00006f30a2e04a31]]) (by decide +kernel)

private def q75 : List Packet := ([0x46543200] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v75 : Ready 3 q75 := playPackets_sound (bs := [[0x1fbab003fee3006f26a264803fd65e001fe8ad8c0000e095854e407f9a600ff8d4c001cb9a8a9820fb5f5a1800000fff8c01c1a809b100ff176007c74c006810c251203f62c001b36860000ffeb2802d0603e4a03eb000000f4e01bdc03f284a2f0843fa8dbb800003ffcc290cba10fff7807f67007de5145c2507fb124c0003ffc29a0c3c98c97c007917a838000003d52c001ae8e000cdc98558087ffff53006720c26a0c3c,0xe9fa3c0000fff290c301263fcec4d3000007fd7dc0038625156031ff2ac00fccc03ee64820ac63fcc71c0007d5d801f709512893187600e0a673000007ff8975195401fe777000f909cf00003eac08312a43ffb03003546b0001c2128a1b80fb3e00ffe8ae62af043fd4601f43c01f4806197521fc2b8007ffa21800604c62a6043fc696001fe425600032065169041ff2300ffe6c48210c63c,0xe3c01fffa81800e4194492407f99600f8bb6000c15d05c98c7fffe39c006e0a826c083fe801b98000003ff99300ca900fffff2806196301f5b807ffe9f001ac31881a10f9c22700003ece536b80000033672169021f69a58b000001f69790560000006f086240863f6f00fc458f80000dda0c60d007ffffb042883290ff21f8007fab5800dcc144148c7fb7600f99bc003e10ca2d2403c,0x1f83676c00003fe66180019a130a1900f9a600d9e01fe25b000de01840d907fccc03ff43c006d2e62a0c63fd43007f8f4b00037905127341ff47803fddb80183b20b0118f0601c0f760000fff286a2f2603ea300fddc03bf9760000606ca210e43ffbaf8001ff86007c09946414c7e49801d6e00ff1a5800672ea292463ff85dc0006fa6003866d47000001a8320b3918ffffed051600000dc1185c090641600321ff4b60000007d700cbd712f0000006900c24ea03c,0x1fffd2f80181298b4490f829800fd1c03f8d60032034174201ffc0d300071e34f7000000cd254521887fbcb800ffd6f001c14a8bc818ff3c7001ffd82544a18c7ff1e00ff1d06c000191c28bcc18ff918069218003a1cae580000070e4a26e803e81803ffa49800ca1d8625087fd1c03ff0601a9020cb298fd47003fff1938000e5914496507fb476000f9cfc0039873136521ffffe08ca204c83c,0x7fff59180060e6830ae035e7001edc4a9800000fff2e4c284e63fffe51ac7000001a49a8c2398ffe2e007f8e53c00039706107321bf700337756c00001ffc017800039036173651f02fc001ff5f8035642185321ffebe0185a5fac0000032495179801d5b00348717bc000001fff18032864169301fecf803ff2bc00640a624ea03f11686e000003fa665c0000e1c985c8d07fb95e0001ffe0d9054e407fffed5c006a10430ac03c,0x1ffb00687803fd7b00664082a6843eeea1e7000000ffe652a2d2063ffffc95d05948c7f0601ad9800ff07bde000068b042b0043fc4f7c0007f87f4b000038965157041ffffe06ac286a03fffec007ff9872167521ff42f000ff63670001b9b2898120ff57fb00003e0e3efd80000033806148751a61800edf78001ffca24058a007f9abd3800001ffce5d04e0087fffc4bb300006c0ea2f3083c,0x46c035a3172c000001d3f800da3230c0000060526272a03e51803ffc6adc00032693186431fe7b00fbfac0032834197831fef518e00003a3807cb18019b410a3290ffffa13800c10944e1487fffce46001c2b10c8290fb5e00f7e01fc4f001bac038592165801feeac00ff03258e000006c724268e03f4b39c0000ede01afc6f9800000d4dc8615086d6c00f0601ffcd1d4414d07ec9f0007ffed600640c8320a63fff4961cc6000000692e420ac43c,0x7ff9eb800fabb20c4990ffc0f70001feb700e094c4d5c87ffffc9c20c9180ff3d80649c00d236001bc128b3a18ff4be007fba2700039426168251ffedb0062ac6fdc000000c0a1455c107fc8f003fed5b00064f2a320a83f8c460003bbc01fe24f80037392105621fb402600006dd8033a9f83800000708e424b203fec230007fa2b0037635153841ffff6f807248c2c64a3a860065b9b80003e23803e9004270803c,0x3e7c03ff2f00650e00395461584319ff0034e6b918000007ff9642149201ffcaf006187858000030682187321f3478f800007e4e16b6000001b82109b280ff306e0007ff4892178421fef3e003edf00feb0068eca268c43fffe0a6432ec03fd291e0001fea4e0033240156301fed8180007f8a2c0037092107821f9cbde6000007d85fb80001c3128cab18fa97800fffcf5f0000d09d448dc07ffffcb006648a2c0463c,0x7ee4c00ff46a07800006ea602a6403ffa430007fce86000d61cc5e6087fffec60184b28a2b80ffe0f001c396000dc7bef80000194318cc018ffdf807d03ebc3000000611262a86435]]) (by decide +kernel)

private def q76 : List Packet := ([0x46000010,0x46100010,0x46500010,0x46010010,0x46110010,0x46510010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v76 : Ready 3 q76 := playPackets_sound (bs := [[0x3f863001ff69cc000c81144d4107ffffeb007008a320e43e4bc0cac000000ffe40862e72433],[0x75b807ffda3001a1b1091a00ff41c01ffce0144e408640c00e77007a43000c720ac0000690ea3306433],[0x3fffd732700003456316570188b003fd1f8e0001cc130a2990f9f89700003eea7c000c1a5465e087fb9b800ff71c01a2b9082b10fffdcf0068f04330e43a3807fa1c007c7179b000006a8ec2c4a03ffbcf800fb9920b4810ffeb807d9fc4600001b9928bac98fd8c039dc01febd8038952143901f66846d8000007f2601c9b28921a8fc68fc0003f7a2eb8000037683182301e7c03fff91e006f2c432c843c,0x3f10e007e3c18001cb3a0b1a10fffff6590158701f28cf0001f4ff153000001bc028a9c20ffff857e000c225841e487f977800ef2c00664e0300000e59c85814873780369bb1c00001ffc20c8491807e1c4106000001ffc80d8565807fe9c03ea300fc8390b3c00d27e001cd638000d2c60019a4c0034203157821fffff08a432c803fe3438001fef9c00c8e54559c07f3211f80000190db0003d669be00000608c626ae43c,0x6e000d3b5c8e000001ffc82505e0c07fffd7b0068f2a312c43fd4bc007f9a3800d08184e5d07ffff9b128b9a90fff2b8038db00184320c2480ffd2e007fdfaf00039347158341fffce01ad34c00037425170251fffd803ffc0320c0190ffd0c01fedb6e00036394162731febc01ffc8bb0000dd240611807fc0f003ffb281093280ffe20e00331aba7800000650a82b0863c],[0x7fffe6d202ce603fffed5f000d48d0640c87dd558001fea4e02506033],[0x1fffdbe0198410a1b90ffb8c30001fea30600037495157601fe0af8f00000fff8719800006ed06312c033],[0xfffedf00c2594422507cdb000e9601ff3fb000e5d885e4c07fece00fadc03f206a2d2403fd057b80001ff1b00dc2546118c7fde01e9c03e6a6003f30a632ac43ffec001d20960000ed5c0069bf918000036743129501ffec01fff4e01a491899480fffc5e5c70000068e0a2e0c43f9e7000f8c4210300000037605170531fe144c000ff1fe00640e62b0043712c001d1c03e322600032650158201ff37803feef006b20830ce43c,0x3fba4c001f42e007dce0854e0879f00ff03e007f832189a290fffff6254130821fee7803fff601c2018bc180fffff9043197621fb8c01fff43c0064728328403ffe20c0007fd5f5580000d9e4c4da486db38003028c001fee7e600034862125401ffffd38060b04286e03fef1f8001fe4e5600033862182501e0c03fc943000627f3860000034762138701fb1807ffb782e0000650ea2cf283c,0x1c4630007db9ef0000672c82b2683ffff208432a403e8f7f0000fffd806a126285003ffffde248655007ebe01fff983a892a00ffd9f8007fcc9c0037284109621ffe66b0007093000cc094499007ffe0b5c000dca0c58c08756c00ffffcdbdc0000668ca309243fe6a4580001ff2300d25c85e0c070bc00e6e0c0007ff5c036583189621ffd807ffe6a4c2ac603c]]) (by decide +kernel)

private def q77 : List Packet := ([0x46040010,0x46140010,0x46440010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v77 : Ready 3 q77 := playPackets_sound (bs := [[0x7e69803fdb3801832289c490ff7b807f91a28ab100fbe1760000fb2b6000d8e08558087fc30fc0003ec283300000d1a4c625407ffec300fc9300aba00ffff8ab0037862134501fe70c00fe7c03f048c2e9203e3d6003fff6052156421f32c01a3e18000fb3c03f0d2a2b2e03e0e814c00000fff2d0a2c1243ffd030007f8f9800cd9d04d9c87f8bd800ffd3e00608ca290463c,0x91b8006b8a8d80000359c01b3c032490153201b1b800ffffca318acc00fe6b800ffb36007c9d4c58e407f43006a5803fe46b0006e6042f1203ff5780184f003a6061c00001cb92893aa0ffffee600c259041c8c7fb47e000ff191f0001a2930a9ba0ffff8dd800dcc945188c65780303ec001ff018036395184531f75d8006d27000fe4b800c03f60001a1928b9c10e1230006162f80003fdd950542087ffe93803f246a252083c],[0xfc67007fc8f0030263128701fbc03fd6e78001802ff4e000000dd1584120c7fd55800ffff5c001c2180ac100fda6f0f0000036660079d60038064145321ffffea900264803f2300ffe8d7000c15d05080c6296003ffa8c037824174201fb95e600007f3601f0982172601ff137000ff1c3001c3120ac480ff720bc0001f28e006c7c00e490c659c07fdeae000f2d70006a97a3380000032365128731ff2dc00ffe126a2d0483c,0xacc0185131600000ff0c9b0001a83209ba90ff784c001d15e000d430070e6c2b0863fcc170007c77007d0c144d5c07d7601fb7003fdcfbf600001b9200cc180ffffec4c0039765187231fb0260c00001f326f47c00000183b2090320f3ec0075b7c9800003c7c01d64cf000035803150721b81e000c220b80001ffcc9d051a486cf80397a36c00001ffd01945cd887d5700645c00ffcd53e00006a4682d0043ffdd660001ffd700e0250558107f8226000fff8600648ea2a5203c],[0x1ffffcaa3084c28fffff7234152031ffff19c01a8130cab18fd5d55fc00000364fc001d69ce30000036574198431ffff5d806610a250e035b806cba380003ff833909cb00ffbd8c600007fbb618000d8e505d5887fb36e000ff61806c64828e403f2300ffa1d180006ae6426ce03fffe958033802156901ffff0398006728a26c8a3fd47b76000003fdcf0072a0824a803c,0x3f04930001f04c01f2390142701ffffe5128312a63ffffda6106010870558003be4e5800007fbc00f90fec00006c70032e603ffaf600f812600018132892a18ff9ac01fe37fc6000033895189501f55fb8000738f000ca22c0006e5262ace03f694ec0000fe51c003230614580199b003fff2865135801faab001fe7cee00035032157201fe0aa1c0000fb978c00037283164321ff02ee0003ffbf006a460290403c]]) (by decide +kernel)

private def q78 : List Packet := ([0x46540010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v78 : Ready 3 q78 := playPackets_sound (bs := [[0x1ffafe000ff6f806a8c62c7043ffffdfe0032394148901fd8b86e000006cab000ff2705156241fe87803fc5fc006ce04286a0389c01e0c03fcc150625c07cf7e1e00001f67807dcd585d0947cb318001fe6b8037306164031f3bc01ffe11517000000dd8144820c78fc00d178b00007fc0600d214c54a007da298001ff1b00ce5885c9807fa4e00ffe0ac82a9243ff37f4e000003fc1f8003eca4832b003c,0xc2c0060049b800003ffc1020a4a90fe1801e5e00ffea408269043e4c0ee00003ff9b428cb218ff3818007ff6043196421ff06b000fff9060006900a2c4a03ed5e0032cee0007f95eac00038502193701fffc081c00035374104321ffffb6c01a3810b4b80fffff8453173601dfbc0038a8cf00001ae7800db119b0000068ae62b1203ffff11f000d0e0849e407f94600ffa5806526830a863c,0x7f92e003fede01a342881c20ff833b80007d4601f0673139421fd418007f53007fca128ba018dd060019b8c01800000ff903d80006e04a306a03fffecf00d1d404a0c07fffed1c0070c482e0c63f3300ffcbc01a070037984160821f99807ffdb003e6b0426ca43fc97007ff0695182501ffff1760072c4a2e84a3ffffdcc905a5007c91ae9e000001f47b1258000006c60a20e863c,0xffff28a9800038406107421f206f0001f0ee379c000001bc828b4b98ff206007ff7406184601ff6ef70000ffee486264a03e54c70000fc6c7780000d80d0518807e53801ffd8e6001b9a28c1b10fbfc03fff7632142801ffe6a6001b793c600000c21d4641c87b9803fff9b9c001b1a90caa00fffff9270172501efc03b1ff80007e4601f7594198321ffbe18003fe1530006e60a320463c,0x7ffe71800fb2028aa490d0b801ce3800ffea506246c03f47f000fe5670003ed0e630ec63fd39e001ffe59d458c807f99b003ffc19e000182b90bb480fe70c00303e007e09d465e107f9cd2b00003febb80198230bb290ffedde0007c389f0000730682aec636bb001cf7f19800000fff2f0826f2033878006d163700000ffa10c0003462319620180f800c2ece2c000007ff9805168721f0eb6b800007c77c0066904320c43c,0x1fadac003fdbe6001c2ca0b3c80e03c007f9fd800e2730006ae482e8463fef2c007d5d801f390516792192e00ceb801fe778038902165901fffbb7003f0ca820f043fe77007ca6003d6919c00001ba930944a0e8e01fd86007e06bc0007e0dd4549cc7fffebf006c0ea2c5003fffe03e0036795192741ffffeeac632a043f8d6003fcf00ff4892175621ffcec00ffe6a0830c603c,0x7fff7b8066f0424d203fff9b0037ce006a506246a03feae18001adc031f1a1800006c408308e03f5bac000c3b007202439800000302641875319de00df3db00007ff3265107621fe17dc0001fe0d3800070f282ea803ffffef00c950c61e407faef003ff2bc0066a0c30e6436780604fab00000fff284c212a83ffe35800c5b789800001b4490b4990ffffa0e00cd0945520c7fa3c007c130072ca8273003c,0x3fff8f007c08d8548107ffffa8120aba00fffff0245190741b9b800e0ba580001eb9800ed194b800001abc00bca00d67007f595f800003feaae001813a8c9a10ff69e007d6ee001f5670134501fdf807ff51806c68a250c63ffffec01f3026102341ff5b803fcf00dc0d04d6087fe6c03ff7300720e628a403ea1803ffdce00d0e1448dd47fffedb0060e84291203c,0x3f50b001ff738037593146321ffff4b8070a0828ec03fc67007fae6c0032394189721cee00fff94d80039770019a030b4a00c8a6001a7b47c00003fd9e0199328caa10fff74e0030675b6000006c8e4292c43ecfb5c0000f80aee0000cd648525487ffff904a0bcc10fffff0972124901ff3300ff1e00f90328ba310fffff5436146951ffff2f6006c50a250ea3c,0x45c00f09e001ff4e007c11d450dc8675f000e17c007ff7065198601ffff38600704c8272a03bde0071b00ff5d806b008328643ffffc14d865a0c7d88acc6000001ffd820c4a5007ffffac918b0390f9ec03fff9630147201fc9807ff6234194021ffffb57001c23a8c8418c19801ffffe3dc00039762185621ffffea108210483c,0xfd87b8001fe5110300000e2518524c87edb007ffb4f8006cb002f04032]]) (by decide +kernel)

private def q79 : List Packet := ([0x46001010,0x46101010,0x46501010,0x46011010,0x46111010,0x46511010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v79 : Ready 3 q79 := playPackets_sound (bs := [[0x7fffe48ac2ac643fd8601ff5dc00e5d8c51cc07fea600ff99807092a2d04833],[0x1ddc003dcfc001f11cc001f2384149531f8177d800007fb7c0387351590218ee00f8d801f87f8007250a26e8033],[0x3fc4f001febdd600033984145021fe0bc70000fa665696000000d4a104990c7fffee30064b00284a03fd8f801ff76e0038025168341fe22c00fff2bc001c94289c900fffff8306193621fffff2a68304a638d80622d92c00000ffeb806412a2a4683fdc9c007f871800de40c561c87ffff65760001ba1289ac90fcd6e000fc4efefe000000de41849a107f8616000ff72e006af24270043c,0x3f3078007fadd58000dd214514c87fe2798000fdb46000fac810bab00fffff6793176531fe0d3000ffee06824ae63e93803ffc3ee000c8e505ce407f9320fe00000fb0c03f26ea30e643ff52e001ffdac00e5e1054980688c00dca060001f30beac000019ab2081298ffff99600cda00615807e47801aec03f758f3c00000d9cc8551807e7eac2c000006926003adc9d80000692c42b24035d807636fef000000ffec8a630ce43c,0xda58007ffd8fe00070c4a2860a3fff10e007e0d94600c87cd5801fef5803f0b24285003fd18c007ff9324179421fe0d36c0000ffe6c48264c03fef00ff1b7cd3000001b49a8944a0ff503001b08e000c9d24f800001c329091c00ffffaec036925105731ffcb3006a300d61805e4c06237c000cb7e001fe5f8033560182501ff8300ffe4920330403f89e003fc79fc0006810a3006a3c],[0x7e8dc00ffef28420a643f4f001b656700003e046f0000d1408565807ff8ff8000ff14aab80000701262ad2433],[0x387e83600000daf00714ac000e521458a4c7ffffca3a8bb1a0f99f18000ffc8d8007060c20ea433],[0x3f6fce0007f8e88c00037584194021ffffe0f062a7243cd80706e96c00000fd41eb80000de548609c07c13007f8ee00c67007250824ce83fda3f0007fb62cf000007240a284a03fd8dc0062f60036b87d700000193830c1ca8f52e001d62fc0003fd2c6001abb1098310ff9ac01ff7f60036475162351f7e8c001fe60ca24ec63fffad00f9c0000019b4209bb20ff7b807ff0785179341fe61b000ffee60a2b0403c,0xfc6ec007c48383000006810a32ce43e3958003ff89f8e0000e098c659006587e0003fff2865195321ffffe126c212ca3fc7f300074700f8d75bc0000064e0a32d083fc0ac007ff9305159021f76f001e4c030352e00006e8a4330643fcd7007fc26c0039562149521fec16d80003fd85f000641262e0863fe85d8001d5600f87f0036845109321ff636003e7d7000f90428a1298f981760000fd73003e0ea8324a83c,0x1f87600ffe6d0a20d243ab2c00195d8700003e17e003ee0c82d2a03eb2c00dcb801fe3427fc00000e6150518c87eb26001f32c01f09e0064b0c30aec3f6300fffa98032634135601fe4d980038d807c4eb0006ac4820d06317b001bb63380000ff9bfc0019a3b0a9c90ffb7f0278000007ff5178000dc10c6540c7f97e00fff30e8249203ffffd508c5da407f3670007ff70ab000182ba0a2c10d0700711dc000fff080a24d263c]]) (by decide +kernel)

private def q80 : List Packet := ([0x46041010,0x46141010,0x46441010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v80 : Ready 3 q80 := playPackets_sound (bs := [[0x7e0b1f0000ffe506824e603fffb292600007e1018655907ffff81a3081298ffb7807ffee00c0e105418c75f00fe57800fa2cc00334c01922989c280ff202c001ffa5c00e5188660c87fe196000ff257001bac10a4300fffd75e001f3694165021ffffe0c4a290c03fe1bf0007f9f8e000e4c98661c87d7148e00001ffe4994501887ffe87803ee80c328e03c,0x1fffd700fb9418b0118ff8f15c0001ffca5506010c7fb2d800e6b006dae28e0000030284193541ff5b80351807e02e00037635190721aec030f7ceac000001fe7d60036894176801be600d107700007ff3294165701fffd6e00fba810bca00fc232e0000ffe4f2a270e03fff91807d25944da407d506001b6700367807d4601ab400a9c00ff25330001fef700c0dc855a007ffff8f00706e82e7203c],[0xf951b0000ffffb00e60d84dd147f8e018000ffd0c019b4a0a4298ffe3960007dcf007da00c526007fef9800ffeed042d0643ecf00ffc180604c00da5d4659147fdaac003fc57e001c0318c9c00ff46ea86000007c285b00007ca0104958c7f8ab0036e5800625020c00000dd900498c07ffff932a0c3a00fffff083510763188b003ffb586000ca1805c8c07ffec03fc3e3000724a832ca43c,0x7ecdb8003fec601ac9a0c3490ff4d30003ffd7e00c099459c087fbcb800fff12062cae43ffff4d65800034072192701fe05070000ff34dc00190328c0498ff0e3001ffa300181b20abc10ff0ed60007ff7df00038390167501c1600ffff7a5f0000720e4306e03ff9856000e8cedc00006680432a403e2e378000314c600069a2c000c21cc55a407fc5b6000f94a29af00000037094120531ffc17000ffecb8006af062ad203c],[0x715bc001ffdcd8058c806d5c00fffb38032345194631fe5700c0000ffedc9d800007284c312e03fff33b4ae00000708462e4a03fe9601f0d8ae00006c04a312863fff3b2b80006e0462eb243f058dc0000ffe4086306803fe6601fe8df80037435168531fe0cc00ffed20a241283ffff058037340173201ffff6f80724862cf243426007e4c00ffeb00c246e03c,0x1ffba7001a6b89e00000d1d5851cc07f87a6000ff2bb600068ec428b203fdaa6001feb6b000c0a5441e4c7d27801ffe960181328c9180fffff2083138901ffff27dc00191ca8c1928ff1a830001fe449b0000c825461a487c7ac007dfe01f2964106931ffff08300183ab081218f83cc003ff829fb000036934198621ffffe850a2cae63b7807cc160003feef0066e4c324603c]]) (by decide +kernel)

private def q81 : List Packet := ([0x46541010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v81 : Ready 3 q81 := playPackets_sound (bs := [[0x1ffe6a33d8000039623106821fe70f000ff1dc0194b00c9a00fff7807fa230030853127531a9600fff9b00e541841e487fcc72c0003fce17800191a28ca318ffff5e260001949b0a3480ffff90791c00000606e82f0863fd11801f1bb001f6485190731ffffeb0082e4083fd2e01f616e0006412c270a03fff9e6007ca01049d407ffec5803e106a24c803c,0x7fffe72e82a0c83fe2c30007ff0492174801ffd0260003ffcc210b4480ffff37801f2064169241fffb803fcd30064c8a2f0403ff7e6001fe687c000d1e40521807fbb36000ff493001ab9a0c2c90ffa3806d5c00ff4025149601ffffe70a4268403e1cf000fffe0c94542507faaf9380000d3fc0074d8df3000000c0d906410c7fe326000ff46f800681062d2e03c,0xffffdc81841094698e00348e3e58000007ff9382136021fe8d803ff83420b9a80ff89c01ffd581054dc87fffc5b007250830a083e2d803fff2836162301f846007276003151c001a39309b280ff1d8f0001fefd60034725173051ff8300edfe001a88460000dd6104260c7cc7801fffb49209ac00ffa16007fa9600d9d1455cc07f89b800ffe8ca62e8c43c,0x1ff190e000643f36000035976164721fea93000fe3007ca14049d407fffcf3978000184928a1b80ff35c01fe8d580032645105431ffff31e0068eac2924a3ff9e01f59b80070d2a2d28037238007d9e01b29f970000037825168521fe54f8003febf007124a2ae803a3c01b538b9800000ff0660072ac624a603fffcfc10c00001c02a0c31a0ffff9465c00030596148601ffd2bc000ff85806d128206e83c,0x7b9c01ffd67006680c2cb243ffbac037a580070e06286e03fc2c6001b2b003ff70019ba30c3a18e0d801a6ae6e00000ffe6c4828ce63fdf9c300007e5b801f2803143201ffff67806c04828ec03fdf3801ffd02485e5407f98f800ffe846a286403fcb3007d07b980001b3ca8c9280fb15800ffec07c000c9a10524c87ffb8380061bbe00039206126741d506000eaa288f0000006cd3000c3fcec000070ca6304863c,0xfcc6003fd254c5e4807c43801fff94498a9900c18b000687803f773e4c00000c94d8625c87c67007ffe8cea300c43ef700fff3b8034603159721ffff51806ca48308c03fc3ea0e00001fe58c00e149850c807fa5600fff300428a043ffffd881460c107cc5b4de000001ffc0e4865cc87fff5cfe00039256120361fe0f7000ffe500c268c43c,0xffff1060036892179821ffffb9b001cbc00b9300f851800ff52d780006c80a26b003fffe04c00d8d08650c87fb1a02600000ff20600706482c1063ecfe003ffa65c0039054189041fff863fd6c0000033694148631fe22960003ffb4928bb120fe3f003ffb69700037254128901fe2ec00fff06ac28b20380c01fffcd600d580c4e6087f86d6000cd300612a42e4603c,0x1fffedce001b4828a9ca0fded78000ff9ec01cc010c4a80ffff7001fe35180037483136401ff57d70000ff23be00064e862ce463fd8069a01700000ffbe70019b2a0ab820ff2f6007ff6024139801f773753000001bdc030289c0001b9230c1828eb3007fffcca5840a547fea9c003fe9601a9c90cbc10ff41fc001ffade0038234108621fe933000ffe0f2a2ec64380780065cfdbb000000ffe0926270c03c,0x7fff5972138621f3bc01a99800faec031cac001a13a89b120ff976c001fe28580036853165421fff9a02c00033845136021ffe32e00036098007e1a1800032935192701fff53007551f0000d1d8c5da087fcb007ff7fac001b0420a1b10fffc20c006eca0292403fc67007ff0894184201ffd0f006c300ce610561887ffffae01b3ca0a4c18df3801940df9c000003fc517700006864a30a843c,0x1ff601fffc8428a49a8fffe7f80007f92f800d6490414907f84a70003f5b803f04082b2c03fff093998000068eac30ce63e2850dc00000fff30842cae03ffffe2558609c07fe59800ffed308212a63ffffd201848d507fdb9c003e0b803ee0a826ec03fe26e001c5b800c956c0006c4062c6403ff21b0000f9c1e3000036490197801eef800cd8613e000001fbb95800072c682c8603c,0x1c4474e6000001ffd61d04d8107ffffeb006c1062470032]]) (by decide +kernel)

private def q82 : List Packet := ([0x46003010,0x46103010,0x46303010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v82 : Ready 3 q82 := playPackets_sound (bs := [[0xff81f0030d7858000068e60306403e1f5c000ff93b001b04a0bb180fdab800fb7aef000034726148051fff96600f994a8c9828f97d7c0003e7f9cfc00000c90d45ce106c5803fc11c0070fd80036590139201f10983800007ff0645175341ff557000ffdf300193c20caa10ffb6c01ff4860036205165731fff805800fbc498a0390d3458001859d700003ea5803e8ae626f003f9c6bfc00000fff280a252683c,0x95c01ff8a60000e41801ad25c00039073173621fe57803e51803f0d262d2e63fd1cc006d6b000e8e01ba4a8cb1a0ff8358007ff0246159431ffdd60196f5c00032394187601ff914e0003ff94ba89c128ffe2ac00ce61e0001ca990cc380fca7b60000e6b00614e9060000032704169301fe60f8003f496dc0000ce1c84d1407ffe56dc000de48c564c07d27007fc0600f842a0ab990ebe01c692300003fcd4c00606a82ace03c],[0x1fc4e00ffea8e42d2803fff199c001a3a8093180ff0017c00003c5c0192f800da55050dc0701803fff9ea2c0001941a8aa480ff0284c0001ffe1c00ce194601887fffc81801a1928a8320ffffcde00d9e485c1487f827800ff48d80060528307203fffee5c00e1d1459d0c7f9c3003ffaf006ce4a312083fd7f30007f97e00cd89459e087f88e00ffec12a246ca3c,0x3ffff6904143921fa1f001fef3fc0001c02a0b0118ff4600fff0ae63064037bb001e88c5e00000ffe7806e68c264083f6d803fff8043173621fffd4b408e000000cd1944a4107f8e600ffaac01c829094c00fcde00fffd91d4602507ffff9a130cc380c7f8018ced03000003ff9bc8092400ffff9830038935175321ffffec06428e603c],[0x1f887003fedb006c40a264e03fffeb807ce1d4658087c67007ff13ac00193c80cba80edb0071398003ffed6001a39909ca00f969a77000003e298c000e4a1050d4876fc00f3601f00116c00001a402894028cbf007f598003fdc090581487f11f0007ff2906184301f4b807fff040624b203d86007fa8600ff7490153601ffffece0424ec030cac0018d07d3000003fc13007260c2c9063c,0x1ffffba310c3290fffff9265198401e5e00ccf70007ffd2c0038965109541ff8c01cccc003d25c00182b18b2810cf601a977c0003ecf3e700000e14d865e0072300c7cfc0007fc26c0032653136821a4f00335fdb00001f26ac47000001cb918a3400fa5c039c7001f495bc0001f6534145601ffffeb2e4268a43fee3007ff9264167031ffffc278006a04c2c06831ef80075deee00003ff67006508a2d1263c]]) (by decide +kernel)

private def q83 : List Packet := ([0x46503010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v83 : Ready 3 q83 := playPackets_sound (bs := [[0x7fff1a600726a8269203fc16b8001feeb00d0208651807ffff92a18b1a80ffc2d8007fbfc038543128901ffffec92a252c03ffffd4d88609807ff83b80071bbc000e4098661c06d7803532864c000001a5600dd5a580001ab418c3210ff2538007ca5e001f8205136401fffe108f000039305148901f5cb001fe043000e25946610c7fffe6b0066ec02e8403c,0x1fbca6000fcc117c000037365130621ffffec40832d043fff71abc0001c2818a1b90fefc03ffd25f00032936186051ffec3e0003e4c580030245190241f1e7f0c00001fe99e0037952125801ffffe4ec8246e03f26c00fbac03fd9208609406057000df5dac00007ff0945149821f9a38007f8f26000dca4c4994065ae0035b58007e8e01f9045157601adc0336dcc0001fae5af78000006a0ec2a6083c,0xe1d78003fe4ac006d20830b2632bc0191b760000fbcdc0035724102431feaa560003ffbc1289b4a0ff43c01f5b807d49c0548c07c1fc007f04e60001c9928aa418ff02b001fe88436000038964176831f5c9b0001fc13001f786314832198f3000370c4d800007f923800c160c6408c7fcd600ffeb300192c00c2300fffc1b78001c02a0c2280e570065bf000eab00631df98000037923197031ff3d803ffb03c000606ea2cf203c,0x3f28f8007fb9938000d2608619487deb007ff3bbc001901b09b3a0fffff7064106231aa0c00393060007ff8053148521d8c036c22700001ffdd89054dc07ffffca2b098390fffd1e0031aee9f80000066ce426a843fe87721800001ee600fb35fb000038692150921ff867000ff797001849a8a4b10fffc5359c00006cb0428b003ff131f00007ff8342156301febb00fff308a2c4683c,0xffffc15d0640c87c7f760001ffe520c5640c7ff7bb001e41c7c000030736139021f18a0f00001fea300cc25455d00639803c2960007f9cde000dc2145c0d07ffff696001abc1091a00ffe648b00001fa5807e700d1c0850e407ff69b8000ffbcb001a4b989a390fffc7ee001983a8811a0fffff7325182741af5f00033cfa3c00001ffd700d189454a007fc8f003e65803e086a2c6e43c,0xfff61807dce0865e007fa70f0003ffbb2a0bb400fffff3592136201ffa6b000ff456007048c2528a3fffe6160034972175601f9f2180007f379c0006912430a603ece6c3e000003ffa8490c3280f730066545600003ff670064ae8306a43fffff660036903104521ffb56003f95e00336780072e6430a603fe7f801fec9c00e08d464c807ea1801ffc4700610c820a483c,0x3fffeed58000d518c5a0c87fcee00ff62bc001b0128b1018ffaf807fd1418000e0c14602487fc35e000ffc55f0001b84a8cc380fab3c0037d580077625c0000c9d18564107fa21800ffe608426a043e3929600003fa700c254c659407f987ae0000fd9b0035de0070d2a2ec0a3feee01ff8260032984172831ffb9c00ffe0d2420a643e1d78003ff9e01f2083130721ffffbb806c68a2d0643c,0x1fffdd590625407f8b1f0003fe7b6001b0418a8390cb92c00060fe20c00000fa260c00033625169521a8330003022380007faae00d8a504e1d07fffdee0194818b3990ff67807d1b98001cb29894b80feb006ecd8003fd8ce001bc918b2480ff3df8007fa8600c9158625c87f67007ffbe4c00193b28bc820ff61807feaac40c0000039325156341f241a96000007ffd1800e4d50619087f8c48e0000ffb1806a4c030e403c,0x7e35bec0000185b003fe10d45218c7fe08bc0003fca9801811b0c9ba8ff473001ffd5a484a1007ff7f8079300e41944a60c7fa37003ff066001c4b80cb380fa25e000ff7ab1c0001f9c034632146201ff71c9300000ff701600060ca6306803fdb2c007cd0e001a9b20bab00c0ae001c30aac00003ff4f801bc318a4a80ff4b807fcaba081b90ff9ec01ffa7c00de5946094c7fff92e003f12ca32e6a3c,0xffffedc00ce25851c987fb03003fc6ec0064ae8292c63fff42978e0000064f062b2e03e4ec00f823800ff6943149031b47800d10bab000007fddc037965139541ffff024600068526328043fffebde7800034026146931fa34cd800007ffec036784156901ff6f00ffb6c01941a8a3480ff3c38007d8f801f25041793218acc003e9b91c00001fefdc00d2014590147c77007ff64e00692e42f0843c,0xfe24f0007ff9026159641ff7700ff4e38006130a2e10a32]]) (by decide +kernel)

private def q84 : List Packet := ([0x46013010,0x46113010,0x46313010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v84 : Ready 3 q84 := playPackets_sound (bs := [[0x1f935800ffc46380006b1262ca603f0d2b0e000003e8111800030534196821fffff0b28312e43b780744c580003fe7f6001bab20ba980fffc17006ce4a265003fd63e001ffd61c8560807ffe34a617000000dce484e4087fff4a63800035346156401fe85f000fd73003ee80c241083ffffd1814649407ffffa1bb0b2c00cdb38001b49d8000ffe640a312043c,0x3ffec0c007d25cc65d0c7fd10300007ff8725145301ffff1f300181a289b420ff599c001fe0560032560158301810c0030ec01f2c0c001ac210b2980ff34c01b8e00e492db000006050a328043ffe3007facb0032584182901ffcfc00ff50c0184918c4b10ff904c001fe9c6f7c00000c10945e6087ffb86000ff36e5f00001b3c90b2980ff451e0007fdb30034083130621ff7af000ffeb206271203c],[0xfc9bb0007db121980000194328992a0fffff9063134601ffffeee0066e0a2480a3f1ec00ffee38036583157821ffffd74bc0001b4ba8b03a8ffe81c00fee46000183410b9c80e0300628b000ff95e32c0000030473108531c2c03f2fb8c0000fa916c0003e46a820c843fffec007fc0f0030563193801ff976003ff8122893b20fffff4082167421fe23803fc7930006128c28ae03c,0x1f5f55e00001adc03745370000181230b1c20ffa20d80007f8dd800dc90c6148c7f87ec003ffa39b0cb1a0fa0e00ffff58033906180951ffff94c0194b00a1180ffb71c0019d7003aac97800006526a28d063fd0b801ffd024848d807d9ff0007093000d5bb0006e50c20a8435d806c9c8600003ffbc290b4190fe3bb5f000003ffcb418a0490f808de0000f9d58001f17800d80d45ca007f9678001f32d8006480a26d003c],[0x7fff7ac01c3020c3480fe5dcd5800000ffeeac4290043ffddc007f97e00c8e5449d4c7fe97003ff9a32882ca0fffcd700622c00da548526007c8a9d3000007ff7805137521fffc1ccd30000037592184021fffb00ff25f0019bab0a8318ff9318007f907800dc0d4624c07fe27003fcd3f0006c8ea24b003fd1b007e9fbb800019c320aa390ff85807fb188c000066f242f0843c,0x3838ee9e000000d1bdc00077e8e00030284109241a1e00c476ee00001ffd081864dc87c81bc0007d2a9c00068b062ec80349e006906d600003ff1b4c000640a628e403fed3801ffd49d841cc87ff46c01e9afd80000cca50659507ff9fec000305c01fef12a2af083fff6bc01f6405198621ffc83006d1e003450614285195630003d01d700001ffdc0d85d8d47f8d3003ff92a30c2900f8e638d6000000ff7b980060ac62e0863c]]) (by decide +kernel)

private def q85 : List Packet := ([0x46513010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v85 : Ready 3 q85 := playPackets_sound (bs := [[0x7f10600365bc001b0d160000da480654807fffc1ca4b000000c981065c8c67e2600031e470001947c003b87f0001b29a0a3a98fc9b003ff9b2a0c1820fff468c000cd11d30000060cea2cea03fffe891e00036283170321b07c00339ccdc00001c47003678061286284c03fa3001a6ff04c000003ebdc001f7345185721fedd8038360066a60033956165201fe7f6003fdbb00648a02a8603f3806706d80003fc470072ca8286e0371c01b1f003fe365c0007280c30c403c,0x1fff9300fa2830bb190ffb7e007ff9364105431ff738036180631cc000dcc90615c07eee01b5fdc0003fe4ec006904a2d0603e386003ffad0fc00035407184621ffffed28628ae030bf001913db80000ec598001d34c0034962136021fb1807ff8b6c001a9218ba980ff8a360007ff4763143201fc97c001ffddc00c160c502487fbd0fc0003f13803f12a42eca43fd6e003fedb0064b082f2a03c,0x33ac006cff8003ffc1b10a0290fffff5486176021ff0b00ffc24b0001a4118bc900fffff6394185721f98dde00007f8348c00034963108231fffbe003fce05f00006e704272043fff30d80068ea62c6043adc01fffbf70036702143501fe67b30000ffdae0c000190420ca318d38700079b00f1f801eea760000d01945e50863380390b3600007ff6493158201fffd8c03f20a6300e43c,0x3f05c01fef3e003953412890188b003fff598c001ab120b0390fffff9807132041f1e086060000007f855cc00036823137621ffffe10c824d203fcd338001ffe5d885a0087e700c13c007cc53ffc00000670c0250a03a31600076c8e0003f410fc0000ca19458a4c6d1e003092ef7c000001ffd4dd05a1507e567fc00007d310cc0000684e02f2a03a52c001881fe2c000003ed83d6180000033745167031ffff0fd800712a82ae863c,0x3ffff153f000033592103721ffff4ac01944a0c3100ff442e0007f9cd6000e4c106608c7ffffb99289c820ff0e78007f85dc0030926176401fffffb3001a4130b0418fa6f5780000feb0071469800035936197801e21800da51300007ff7245186401fe00780007ceff00072c08260843fec0f0007fdc600de588561887fa97e000fb7c03f00a8304c63fcd4c006e79800331206600000706ea2a7203c,0x7f8f803fdf9f0006d0a824ac0346c01ac05fb800000fccfb380000d08d44a50c7fa37003feabac0000ca5d05cd907df620b000007ff4600dc24851e087fcb7003f1e250e000003647514802199b0035cf001ffc1d9060e407ffffc3c989b100fba16000fffd0a14421c865f980033589f7000001ffd18d4524807c45af00007f81228cb280ffe92aa7980000039356182531ffff37ee0006a08c268e03c,0xf87cc000fff3806470c3040c35b8071038003ff09801b0398b1400ff7ac01ffc260c4d88063a600345edf800007fa42bb000035490132501fee4c00ffc21df00001c9218a2b80ff64c70001ff8300e0d8051c807ffea66003f264c24a0c3fff71c01f3405183541ff3c6600035d807f9c028b4190fffff8794125601ffff85806c60a28e403f860073276c0000ffe8ea0290603c,0xed346bb000000ff67c01b9298a4010ff4758007e15cbc00006c124330603ffae01ffc45c000d00d4551c87ff785c001fb5129800000e48d45a1d07fa40e000f81f003ea68c30ae03ed333bb8000003eccb8003e6ea824ce63fc7e70007f17c007e5c08658c07eb3007ff0b1800668e0312603ff43007c13007c811854dd07ffecab000ccb006924a2e6843ffffcc8184d2007fe1230003f3d803f2cea272403c,0x1c9ac007eb7007f5300640e626920319fe0006d6c00fb4332c000039452125401fffa5937600000d0d405e0807fffe1601c2328c8410fffd4d99fe000001cc2a0b8120ffc6b001ffdc0c859c087fbf29e0000fbd40070000033765129051fc1807e90c00644a4c0000cc9506540c7fd7c03fdfac00706c0248a03e3c0185380600000ffe8ca42c6e03fffed5c00cda0064dc07f9c9fec00000789c00c8a653c000006d3082e5083c,0x7c29411c000001ffcc950550c87fb52fc0003ec7c00f918289a400fffff9425148521fedbe003ff982a0c3280ff2238007d6e0031726f80000670842b2c03ff54b0007f060192e00ce0145e1807f827800fe3970003ee064312603fff628a6600000612ac28b003fffe46b5800037923178621fe619c000fe2038000d91cc594c87ffffbc1289b410ffe9be003aa9b80007126a2e0a83c,0x18f8031749f7000001ff86007d648c4108c70bc00fffec6b0006e70a28c0632]]) (by decide +kernel)

private def q86 : List Packet := ([0x46033010,0x46133010,0x46333010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v86 : Ready 3 q86 := playPackets_sound (bs := [[0xfe3601fe32f80035460197301fea87000ffe10ca270043026007c6cc000cf5c006a58039326186431fec300ff7bc70001813989b280ffffbfcf8000e51d851d487fa3007cbb3000666f000dd0946548c7e5e6001fffbcb20b8290ffc77001ffe59d05d80c7fc23003ff9a1309bc90fffec601f8754170531ff4fb000fff068a28d263ffa0e00f04c00652ca28b243c,0xffffd25c8655c07ffd1800ffbc58006c12a330e03f9b00fff8cac000c250854e007ffffbb428b9418f8030dc00003e3bc1800036925172401b3f003a3807ff0acc001c2a30c23a8f865ffec000003fd9a8e0001b1420a1b10fea600fff46e8c0000cc1d054a4c7fe6c03fd760193020b4818ff843e0007fc12fc00037536195601fffffea98000680ca24ce63f6a59b00000ffe064c249003c],[0x7b1807ff70f8007068c2d2403ffffd4dd8594c07ffff84a2883490ff503001ffd5890581c87fb93003ff94020b2390ffffda70038025198051812c0030880b7000001ffcd188514c87ffff81a30c0490eab006ff1dc6000003ea1b50e0000038207187251fce060007fdc600f9a830944a0ff7801f0e3001e97f3000034682139021ffa700ffe0ea426a803c,0x5b003c8a9e3000001d79800d1bf0006e4682b2043ffe96001fe2b4600033827183401f67807f9fcc003eb3082c5063fecd801adc030f17c3000001ba1a8c3a00ff071c001ffcd6085e1487f9336000ff17f0003e90e4306a03fd8e8b80001fc8b8007d618c499007ffff92428bb2a0d45c0069bc0600003ffb448093380feee00181910730000003fc38c007304626b243e1089f00000f8a89e0000d9d40659007f9a0d580000ffee80a2ac603c],[0xfd8260018c3800cdba2e6000001cb2289b928ff6978007ff5372169321ffffe870e30c6e3fdd20c000683803361d6000064e8c2d0863fff61807c81145a6087fb0c03ffa4918c3480fffe1f801f2573149721ac8c00376d7600007fccc035943106321ff2b803956007b2b600039064179301ff1b00ffe604c300e43fc08f0007fde01f5283172801ffff4b8068e4c330643c,0x7e3cc7c0000f859800f841a0bca90fffff6572149301c3f00332d8007ff8973168321ff197fc0000e460184a0eb0000035924129701fe5ec00ffa5c003e4ec830c603feda30007ccb007de558651807c5b006ff00ffdec70001b2490c2190ff9600ffe130c26a8c3fff214a5700000194300ca180fff20c00d356001c9a10c3a80fe0c03ffddc034390197801bac03a8600621b8003870780006104c32ea43c]]) (by decide +kernel)

private def q87 : List Packet := ([0x46533010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v87 : Ready 3 q87 := playPackets_sound (bs := [[0x3fffae7800e5d085648075e7000d926700007ff7095152301fe8eb000fff008a272403fdbc3e0001b0c033ac30001ab4a09b290ffeda7000db3ea70000066e4a286043fff67807d5a4c58dc87c17007d0e003f1ec00d270069120304e03ffffe1d94420d07fbb7003fc96980019bb10c4900ff71c01ffc21cc5d8807ffffb4390c9400fd5d0700003fe1205f000006ec4a207283c,0x7e04c00ff1af3fc0000039725196831fe012f0000ff3ec30001c24a884b20ffe0dc00c4b6001ca918c3a80ffc13001fe31c00d9cc8612407fdb3003e8618003e0a682ca483ff57801f2a6007d0a404a5007ee70072cb8003ee52828ae03fc0ac007ce1b1e00001bc928bb480fd4fee0000fff2a0628d243e2101cf000000f3601ad73c00033874154621fa3807ffc866000670ea260c830a700199c20e00000ffe700a30a843c,0xfcacc007fb7c035086130761f06e007fff0d2a2650a3e4ec00ffcbc0183aa0b2c00fffff86c0036254143701ffff569013970194600d2202718000001ffd8e1c51d947c2cc007ffcec30001a3480b3900fd71f1e00000ffe0d2a32e863ff79801ffd410c5c9807dfe01fb6c01f5b800d0994421887f966c003678063388c0000e251441d147fcfb800ffece86291203c,0x3f6f807e3d17c0000708e4264a03f8d391800003fd030064f0a246a03ffffc1a544e1147d09801ffd5f6001994a0982a0ffef580399806720c26f00384600641170000ffecea8269243ff77c007ff5890195401ffdfae0003fc2898001bc1a0b2100ffffc7de000d2194558107d7601fff1f006e0a826ce03fd17bc0007f9de00d9c1058c107fd77003fc41f00068ac6304803c,0x7338006423c000ff9f003ecf0624700328c01fa3c380000fde30035903196721fffa8298000d1c1454e406eb00f9830036e3c001cc030a1b10d40c007fb5e00e5094611887c83c007ff242c001b0490c3010ff596007ff8542138901fffff2684328a03fffe4df80030392183521f28f5e3000001fe27e0036524147201ffffc9807126432ca033458006caf47c00000ffeae68320c63c,0x25c01eda1380000ffe526c312ea3fdee01ffd9c085d50063af000ea5b980001fe0bdc000dd4d8519c07fff0f4c000007fe2e00d80d44d9007fe672f00003ffa94a0c3b00e0738001c03f9c000031a60073c69c0000dcd4861d807ffe53e003e68ca24a083f9e2b0000ff0a3001839a8ac310fcf3003fff7046179231d8c03104284c000001e4c03fe5d4c5d5887fffe4ce001a138094980ff677b80000ffee04c20e843c,0x3fc43001fe02780039052164901ffaa4f300000f82600f94bb094b18ffe40c00f2372c00006612a260e43fc2618001fe14180033862178601fb6c01ffae60031cc0184320b4a00fff5cc001f16c01f3892127801b36e000d702c0007ff7236175921fff3e018db669800000e1cd4616487fffe7c00fc1480a4180ff9b567000003ff940a30000072f042c064383600757a88c00000d6df0006c2302780000036735107541ffcbdf3b000006d28a309243c,0x7ffbdc03e7300290c03ff7e01ffe53007a18038540157301ff4700fe92b780000c2614640d47cc4c007ff85580060f08320e43ffb16001c83003d369a60000064806210c43fc13007f9c5c0038295145621fe41e00387e007fa01b0bc190fb5563f000003ffb0210ba100ffceff0001ffedbc000cde544a40c7c67007ff3bd6e0000712ca260c83ffffd64d85e50c7fab8e000ffe7e00672ea2d0683c,0xfff07e90b000001b14a8b0228fffff7082197521ffdc01fffc9a10aa190fd7e00cf601a53b00037206180721fffc8c03e104a20c483ffffe4a14495907f9e49c0003fe6601bc9909b810ff01f80074b00e0d6001844a883298fee02b7000003fdd5801c3c809ca00fff3807f99be000c9194624907ffffbc230a01a8eab00651803fc3b0070e062ca643c,0xa3007e3b700074d3000e098c610087fff7f00007c43801f9582193821fee14c000ffea06830a843e9f37300000ffe6e40326403feb9801f80c01f5984106241fffd803ffa39a8b1820fbf33000320c019e44c70000032684165731893c0035bbc79c000001da7003fde1505a4907fcb1f0003fe700f3601b019094c00fff11c00f9ab20bac00ff066007fae01f5682146821ff8c01fe0906308c43c,0xfb9c00fffdc8145a6107fcf71e0000ffeac643206432]]) (by decide +kernel)

private def q88 : List Packet := ([0x46043010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v88 : Ready 3 q88 := playPackets_sound (bs := [[0x1f9db7800019530037338006b0c032a803e4fb8003ffcb9a8b0290ff923001f456007d608c5d1487f826d580000ff2b11f8000072086290c03ddb80061f6b2e000003d5e007d0acc0000d01c8659c07d76c007fe0c03e4f2a30e0a3ffffcd650654086c300e8ce380001ff44580036782176801f6ade97000001fe27030000d81d4525c87fc33c003ebe530000fc4a28cac20ff39d8006cf803fc124c618c87fd79800ffecb8006c84a2a1083c,0x3ffff5432190321fde6007ffeb0642ca403ff50f0007f856e000da4c850a007ff15c003e122a58000033094104831ff1d803fb46003e0ae432ce03ffde01ff6300c900c50d4074b6003fff2306106351f0a66c0001fe34c00ca61058dc87f88e00f9cfc003e8e6a305263e960b80003ffb9020cbb00ffff923800d2594549cc7d0e003aadd3e000006c8e0039077ae000007040c2e8403c,0xf8c8e0003e74aad8000033594127841ffff63c0037635130521fe59960003fc803c00068c642ec403fff4f7001f3524159021f2f7e0007ff9253146721fffffdc0193ca8bb200f841800fff113c000d8e1051e407cc7160001fb62fc0001b84a8ac498fff1b00ff8532187021ff7807ff9d7001993a0a4900f90600fae01fe030c000c1148618807fc95ee0000ffead80060d242a1243c,0x1fc7b3000379f001b75d9c000030736106531f0e3001feeac00cca10661c87ce3c0073c3b0000ffac526000070a0c2d0ea3ef700fae01fe5f803239418760190a6000cc45a1c000007fe6b800d520c55a007fe17800fbfc03e852a2b2403fc97007ff3482145801f3bb8007fa8a700030546164751ffffe84c62ac843fb028b00000f85b003ef0c8204683fc4ff0007f986700035036193741c8f003c006b00001853800db59c000609042e0c43c,0xd38064ed0b800003fd83e001cb218c8118ffe838033ae7b80000692a632f003ef76003fd5dc81800001c1ba893a00ff727001fe22580033504192401fff8d2c0039406106831dd16000d8ab38c000007f73007ca6144e5947c50df80001fe6dfb0000d4c1061d8874b00d540380001db300346f82b0000018432881c90ffaee007ff6473169301ff224f80003fcbf00704ea2d0803ffffc99cc588c07f9ef800fe0c03ea4c6328603c,0x7fffe460e2c68031]]) (by decide +kernel)

private def q89 : List Packet := ([0x46143010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v89 : Ready 3 q89 := playPackets_sound (bs := [[0x1c3dd60001ffc2594524147fe7c03ffcf801b8430cc3b0e4601fbadf80000ce0b8001c68525800000dd0185008c7ffc26007fa1828ac398ffa938007fa070032536174261febd803fcd03000604a82ca863fd807fffd158c5d6007dcf00723c00ee62d80001c9b28c9320fe30062826700000c5b0063b8034893106321fea9ec000ff805580006d286287043fc07801ffc20905e1887fffe75c0060f0a2a5083c,0x24c00c45afc00007c3b006704c2c8e43feb8e001fe1dc600032904193701fe2e3c000d09801a2438000d5d885d4087c78036e48f58000007ff9836168021fe4ec00ff6ce006e40c306e038f60071838418000003e14a76000036374135601f7b807ff3246169851c7600fff01803f0f262872437cc01c0ff180000ff61807006c24b203ff4e01a37003b2d838000066e8c2d1263ffff4e007dc8145e14c7f8c070003e34060003f064a30c683c,0x1ffe1f0cc0000d640c50a4071ec00c5c8c0007ff0682167421fffc9978000e2514590087fd3b003fe54600192c20ac120fdb600fffe09cc4d2007fffd09801ba430c3a98f73006cf5b0000fc8c03e0b2824ec03fff19cc63000001a9920b4390fffff4870152701a1300376560007ff6082138501f3b4c05c000001ff3807d48dc421487ffe4aae0003e08e426ca03c,0x7ed393c0000ffb0b001c3390c2990ff4b78007f89ce000e498058d007dc6c007ff90bc001aa318cab00ffebc01d47003b3fca78000006f2ac2d2483ffffde250654107ed14bc00007ff9584165901ff13803feb7b0006f30832508390bc001970b0003febe0193820a9480c4430007ffeac682e1243fd49c007fb63ee0000dd194600c87fbe9800ffd4c01cc018bb100cb8c006a36813000000ffe106a324e03c,0x1fff40ce00039345107351f20870001ffd4923c00006692424b003fca4c007fe6acb000036934180421febb960003ffb570006a40c2f3083fc3962c00000f8b600f9a480a3100ff91807ffd600d901c61c987ffff8f006e0c6285003ffca600ded01600001993b0839a0fb0c03fd43007c1e14540907fffe2f7c0006d30832a643fd67f0007f8ff33000032945160731ffff68a60006e126292a63c,0x3af0075043ff000000ff4b806c1262648031]]) (by decide +kernel)

private def q90 : List Packet := ([0x46343010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v90 : Ready 3 q90 := playPackets_sound (bs := [[0x3f3bc01fe60c00e4c185a5506df00fffef00f91cb0c1830f885c003e9700ff4858000e1c1458c107c4e0ba6000001ef30039ba33e00000606ea212483ffff4b00d82485d6007e43e0600001ff6300da494581087c5dcf4c000007cbd5cc00006c72426a803fffe09e0037945179301fe60c00ffea506204a63120e0007fff7807052630ce43ff2f007ff3750134501fe42caf00000ffd38068a4c312c83c,0x3f3d807c49801f7246159061febcae0003ffdad8001b14a8b2c90ffecf00c46f800193400a3180d74b0006c5803e67c00d1c14582487fb5e00d2e01a82c0036407153861ffc658003fd123c0006c60a2a0683ffffbcc00c224865c087f4e01fff9b4a0b1b90fbb470003ffa11a8cc318f1f801fff9c0c0037294190341f340dd800007ff9683175601ffffe90e626ae03c,0x3fff4c001ffd66084e6087ff9fd8006883898000034260156301f319e0007ff6095178321fe1fc00ffe4d08269243ffffcc2505cd507fe6be000ffa3806046c26f0a3fff119f0001a82309c830ffeb807ff3075134021f16ee0007ff4d67700001ba820abb18fffff5394193721fffcae00e262e0001c14a8c4a80ffc6b001f16cd4e000006406a26e043c,0x397cdb80000d2b0069f5e00030654137421fffc6c03eea8c2cb003fe03007c52c006e0ca2c6a83ffffdc1184e5d47f2601ff73803f2a862ca603fda6ec0007c67007e618851a4073c6003d6c82b000001d3ec0038b7001b10189a010fdff18000ffe4ffb0000ce1485d60079300c7a5c0007fa31800d4e10625907407000f4f5de00001ffd1c8c525487ff25800fff7b80066c0a2f2a43fff37b8006a1282ae863c,0x7ee66003ef5a0560000034785129041fea1803ffacb80a3900e07801a7eb0003e2b3000fba31883b10ff68f001fe60f000e61944c99479f6003605b80007fe0c0398531682018b1c00340cd1b000001fd3807c0d94650947fde7b0003f4700d2e01c213094828c4700729803fec2c00660ea2e6843fffe52f000da14c65a007f7e6001fff1c30006f08c2912a3fe38f0007febf700038305156721f5ec01ffe6f30006b24c2b0803c,0x1fb7f003fdcf006e4a02924031]]) (by decide +kernel)

private def q91 : List Packet := ([0x46443010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v91 : Ready 3 q91 := playPackets_sound (bs := [[0x3fffc3498cb900ffbbc019d7003ea486212643fc73007f882c0030372180721f8f7c13000001ffc08d854e007ff63e007088d4c00000c1a0c619007fffc14c0068f04326a03fffea6b80035076168401ffd7601833800d920c541cc7ffffb1c00bca80c1630006b23000ffe4b001cb3a8cb200ffff0ff8001f7042127901ffffc9806c8e6207043c,0xe343000fffae180039283147901ff857000ff258e0006e926250063ee6260003fcd5801c1ba0982a0fffff5892103821ffe9c00ff0852158401ffd9e01983635800000cd9145618c6543800385e180007c8e2b000068cea28c643b4f80075dc00ffaf806e704272403fcc018001ffdce58595c07c69ddbc00000696f000ef657c0000726c8292c63fcf1c007fb7c036592153721fe2d803fdb7c0070e6c210683c,0x3fffb1028bc490fffddb801cb9a0bb210fffdd601f5236195741fe86ae0003fc5138001c941882a10ff89c01ffd501c64d487f93ec003ffae01c39a8aa010ffd0f001fef9c00d9e404a5c0714580031f7c001fd600c9eb0006cb282b0083fffea5fe00032935198321fe814c000ff0b8e0007204a2c8603ffffc1a485c2486f9803c7a30001adc03c09a580000687242eac43c,0x3fb08b800068d803fd94c858d007cc1801ffd9e01b9498b4480ff2e00fff7700cda1451cc07c4f801fe26cc560000034075183941fa7a1c0001f5de007c25d4408d47faaf003ec5803eac4824e803133c001be218000ffa1f001a49a8a0390ff7c98007ff9643106521ffff4dfc001a9a309a930ffdb78007f96600c1194591487fc57003ffbac90b4010fa4e97c00003ecfe003e8ca4308643c,0x377c00795e003fefd801c9b28b2418ffedc60007fa0e00d5c98500c8659803ff2f007fc01a8b3a18ffb058007e41801f2834142901fe71f800076b3000f0c78001a3398ba118ff2f6007ff3692154801fe60c00ffe8ce0264c03ff806001fe0c93800033756127641feebd70000e63c007c4fb0000cc1d85d5187ffffb0490a4b10fe3e00e076001eb1c0035702138601ffffeae4c2870a3c,0x1f871800fff0b2830ca031]]) (by decide +kernel)

private def q92 : List Packet := ([0x46543010] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v92 : Ready 3 q92 := playPackets_sound (bs := [[0x3fbff001fdf807dc09441d887ffeafec000007ff8904106821f7eb001fff831a8b3c20fffff8672105621ffffeb286269003fff443001f3265158301fea774c0000ff7f806ac6428b003fafe30000fff0ac620ac43e58c00fffd1a084d9c07fb8fb0003fdc8e00183410c4b00c326001a42dc0003ff9432893380ffe34c00d15cf000070720293003c,0x1fffff601a49b0cb920ffffb3cb8000e6018619d07f90600fffd8064e682d2843fcff801fc56c180000692c626900350c018979cc6000000f871800f9b020c4a98ff336007ff8473138501fe13c00ffbc03e4c0a28ae43ffffdc114411c87f94bc003ffa3410ab380fffcdf101800001a3830a3818ff50c01fe48be00036435167021ffffea70832a463c,0x17700efd801ffc11885a0c07fff08c00fc2918a9810fc3f003e8c01ffd5d1859d14737980030b4f6e000007c4bd7000060d26265003e7b00ffe412632ca63fdc4c007d7de001c2010ac100ff596007ff0694189521ff97803e65803f260a2ec083e5ea536000003fc2b70006d20426e403ff97f0007fa62de0000e51c8591c87fcde00ff7b806690032ea03ffd2b800cff3b00006a804285203c,0x7fe1f000ffe700a280643858076f00ffec0682eb203feedc007fcfb800c10d859e107fc6c0347580069fcf38000038302183601f2ab001f6e987c00001c1498cba80f911f5de000000f9e4bc00038364176421ffdae003546007743d8c00000de108564807d6e01fff9cba8ca290ffcf807707000e4c105408c7ffea160038375127901ff7bc00ff1df001cc398b9c80d57007ab0bd6000003fc4dc0064b2c212c63c,0xffffce4184e1407fc166000ff06e006064a2b0803ffffe0e40589007ffff92c8093c00fb7c03fff8974126401f606007ff7cc01b941898310fb61c60000ffe4c8028a603fffe6066000066c8a2ae083fd8601ffc19cc4d9c07fffc2d801cb1a091b00ffff5385800019ba28811a8ffacc01f38180060ca4252c03c,0xbf001ffff7530186201fa0dc001f67807ca614515c87fffdfac0072c0a306843f89e003fff8503109521ffffe4ec6292403ffffe1018596507ff156006d317e000036924148531ea600d48299800001f85807cd610481907c30e580001ffcde4048d0069700dda38001ff8d60039243157321f1a6007ffecd1c0001ab820aa410d09c00773bc000ffd718006e604328403c,0x29600f3e01a8bf0003d4727e000006af262e8c63f1f7cc0000c07801c50a3000035706190431f28c01a5c03ed6c00d958019cb28b8190ffff3601f4832196501f926006ff00cd29180001a2830cc018ff47e1b00001ffde10c419487faf600ff49c0183c28b9428fffff8235136041fd6c01fffac1b0ba818f8bb5e0000ffc2c30001934a083aa0fff7807ff8475186341ffffc9806810a261043c,0x3e8dc003fd60c007d609854d807d8dc007ff72e0064d26268403ec300fffe1908515c07fae01fff9a290b1a90ffffcab0038506162341ffffbb8068e0a2f0643fffeeb20329003fe9601a0e00d02a6cb800000194c28c1398ff7b807f8a7e000d8a5041d4c7e886001fb75b000193828b3810ff6f807ff2890198501fea4e003fc1fc0068b2430c803c,0xbb8063edee00003e6a60033450183201e6c03fffb7b0019b4a894b80fffff5732158701f91b8007ff5892135721ffff3d806c12a2d2803f50b780003ff9c2a0b1a10d67b0007c3b007fce8b00030874183901fe1738003f5f00fc1a30bb498ff4962e00007fa98f3000035492197301f7b807fc3fc0037892134021fe88c00dad801e22a7ce000000dda506090c7fddc03fec6f00066d2832ca43c,0x3ffabc00fbfc006e52a2ed203ffff9dd8003687517082188700371fc001ffd24985a5007f945660000ff0da63d80000060b082eac63e04c00ffe4f2c000dc108491807fc79f6b000003ffde01a4118a1c00fe5d800ffef0a630e843fffe5260036745173051fea300ffe8c4a286403ffffe1cd4660c8653d80037141178000007bf00ff8463154601ff7b3000ffe8cae2ad243c,0xffff7700d520060c807ffffd803ee70a26ce83fff596006e10624700395c01da9867000003ffa9c90c1900ff7596000609803bb6ad800006104c30ac835]]) (by decide +kernel)

private def q93 : List Packet := ([0x46000110,0x46100110,0x46500110,0x46010110,0x46110110,0x46510110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v93 : Ready 3 q93 := playPackets_sound (bs := [[0x1f838660000ff084b000182418ac210fff8300e4150661007fffc97006f300290a033],[0x4bac00192e63d800000ffee106285003fffe34f000c90d44818c7fffc70700064c86300c433],[0x3f54f180007ddb93c000064a08250803ffffca0d0611407ec5801fcf806bf1172c000000e4d9461c8c7fd73003ffcac20c1a80d03007686beb000000fd8c03f12c62f0603ffbf007ff2764147501fffff2c4a286a0379e007df830000caf0062407c0000c90184ca007f838e000ffece082cb203a380644b40e000003fdaf00612e82e4a63fc0a38001f6458007d95c0661007f67006633000fece00db7c007068a2b0e03c,0xe060018912c0003ffcac20982a0f89f94fc000003ffa9938b1c90f92c006b474f800003ffa9ca098410ff3136c0001ffc25944d8147f9d9800ff456006130c30c063ea17000ffef98030723126801f6524c0001fc98070c4a2ec403fff703ba86000000670e828e063fc2e003ff9216000e4c9841cc86bb00d218bb000007f95fc0039854184301ff5f803eb06003ea724301243fd18fe00003fdbb006704c2b1203c,0x1f9e01fffc3480b4100ffe59803c11ec0001a3c98b4190ff9f97300001fed66600037643173901b7600c26dd1c000007ff365418203180ce000fc87ae00001fff6c00de0c8588c07f9f7800facab8000d8c1051a487ebe01fff82e0019c210a9200c5b0068a60c0000fff2f0626c803ff3430007db3cec00006ae642d2803fffaedeb00001c193098228ff41c01fea8380034906148601ffffcd806a10c286403c],[0xe3d6003ff83a30aba10fffff7594146021fe22c00ffe7120328c033],[0xe51803fff3876195761fee93d3f000000ff1f1c001bcc10bac00fffec129bc000006a0c82ce8433],[0xffab6001f2077d6c000001bc2a0a4b90ff61807c49faf000006608a329043fffe3bae00038304198721fb5b2a860000007ffd70034973162301ffffea7002b2403e4c7e0003e411be000036483179401ffff07f001a3a80ac200ff7b807f99600cd490565c06c8b000c68f7070000007ff9263136501f6315d800007fc7600d158c59600797803079f300001ffdd188495807fffddf0066f0a20ae83c,0xfef1f8001f936007dda005cd007d3e003c31cf800007ff3684127901fbd430001fe48e0038275125431df3800cf23c0007c19801f2745173801fc2f001fba78007b98030785127931f92b1c0001ffd2014522406f9803bd98007ff5826136041de30038b38007ff8523124301e5e00fe20c0007d7b007cd814499c07ffa3806d7ba6000038453162031f116007fce3800d1cd44da007faac4c0003ff1ac006c06a2f1263c,0x1f57801feab8038430167201fe4b803fcfec00646ea326a03fc8b5fc00000f3e01ab7dc00034036198651f3bc01fffa9380a1380ffbab001fe51f000c14d05d40c7c779a7000007dcb0380001ca1a8b3c18d570064b0e00034458007fa7000dda5064d007e6c9c0007ff7956165701ffff41c01b901882b90fffec01ffc1a4c50e407db94d3000007fa3600e61145d6007d4601f0d800ff6560060ec832e683c]]) (by decide +kernel)

private def q94 : List Packet := ([0x46040110,0x46140110,0x46440110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v94 : Ready 3 q94 := playPackets_sound (bs := [[0x734c01b65800c88e001984a8c3990fffff9752163521fe7e570000ff62a600070ce82e8c03feab0780001c7600ff2936186021ff966003fe270060e8a26a083e03c00ff00a380007e1c1458dc07c58e001ffc81d0609c07e2fc007ff10dc001b92a090398ffe36e0037c0f0001a1018a8390ff24146c00001fedac7c0000e5890421087ffffbb200a3980f5300615f000fff00ea2c0e83c,0x3eab003ffbf70034395130941fffd1c03eca082a6e03ff5803ffc4e00e4c9041a0c7fade70003ffab9a0b1400fc1600d9f007fff04ec000034735153821fc1807fa5980018f1300036274174021ffffe70c428b003fef00d8f6001ff78590e0000036482189021ffd6e01fdd0e0000d5a485a5c07fffe5803e930626b243f35803fff7805148521b89800fffe40b26c00000726ea2ed243c],[0x7e20e003fdcf0068f002cb003df807ffe1d8038790179401ffff4f1c001ac498b2380ffaac01ff3300d8a54650c07fa85800ffee6a42a4c03e51c00ff46c01f9c036285167841f067001ffc3bd800191b2090320ff4df001ff03c00cd418564107ffe1b0e00036594136741f1fb80072300ffe530a26b203f183e300000d0f0067e330000d08184de487c7beb00006e8c00c791c0006f208330e43c,0x7e51bb0000ff5a6e000712ea2f2a43fff416bdc00001811b0b3c18f81f003fff1e00de614412487fa7b8300003ff921a8ba300ff56b001ff917d6000038236159061fe706d80003fdd18019a838b4a10fff775800310dc001c3ca8a9ba0fb8467fc00000300c600061247b180000037425147231f242cf58000006578032f2b80006b06c20d043ffffe08d44160c7ff0d800fbbe00d02145cd407d6e01c5cc003fec0f0006a08c291243c],[0x1f9535700003ff5ed4600001824289b810fffff0543128031ff527000ffe11262c7203fef470007e71c007d4e585d4807ffffc3020c3b10ff5180756f800329f001901b0b4020e33f0006d86236000003ffbaa30a1380ffcf807e45a600019c820b1200fffff0852149701ff7807ffe480a264083e4e5eb00000ee3007f8329891a80ff06d30001f352f800060528300a83c,0x1ffffaa03094c20e4c600186bc91800000ffb67d8000704e82d3043e550b9f000000fff052a30b283e5980353f001f6780715b000d0e14525cc7f813003fd6e01ca3a8bcc18fffca630006e12424ea03fe4d801ffca010551c86ff00e95be6d8000001f24e007d418c561887cf00cad454e000001ffd25d85d9007ccb007fb1a4eec0000034706185731fb0eb17000001ffd8dc85d5007f8ce00ffef3002d2603c]]) (by decide +kernel)

private def q95 : List Packet := ([0x46540110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v95 : Ready 3 q95 := playPackets_sound (bs := [[0xfe8178001ffc124c4a2407fcde00ffbf8c001c03189ac00fffff9370123701ffff89c01b2c20b9b20f92fc00331e007fb8678000d14d854d08742f000c1fc007f9de00c19d4420947e3d4b80001febd8033762167501fe5f803ffa4480bab00fffc5ec007de60c588c07ffffa9930c3920fd8b003ffbc1a8c1028ff5e00faa4c003f0e042f0c03c,0x1f8c3e700003fd87b800183228b9a00ffff8bd800c90d455a0c7f681df000007fd7c037234152031ffe8860018e5300037635195801f0f38007fa8c035d806f1282c0a63f2300ffe460c309263ff1f007fb030032693134821fffae5800f83190cba80f9f801ddc03053001be2cc00030485153721d1f800cc464d80000190600c2cc006e4862c6e438d807ffe23f600035406179431fee4e003fe1cb0006a708248e63c,0x1f9ec03fe36019c228aa480f833003f138030309700001b149883118f8d9060000e7f8019563c00030362128501ffffe5a0c0001bcc00c9200ffb351c0001fffadc000d160c54d087ff35780063760036275189321b0c03284bc0001f18d8007cca10412086129c000dda44cc000007ff8945162831ffff4b806e0a42e5203fff7cc018330037365127301de5800f4f3ef800001fe19ae300000d24d841d907d9e01fefee003e4f0828b263c,0x73bc01ffcfec006a468211243e55d00e000003ffa83189bc80c4e60019f6eb9800000ffee064324603f17c00fffc1648559087c47007fb5a700038492143701fff9c3a60000d0c9860c807fff2300f82490b1180fffff6270123401fe3a6003ff06600193180bc100f9ab003fff5864180631ff74e00359c01c0b800d64c850e007e65b8001f35d780006e60a320863c,0xfc93801dfce000e3f6001ca028c2318ff24e007f7e01c3c80c3280ffe78c001fe04b000e4914649407d1db0007d69f00068ce030e403fd0be001ff8d60032573189231f851d48e0000007ff8263132501a17c003a8e3fc00001f49e007e59504a4c07fffe5700708ac32a603fe61060001ffdc1505a0807ffff81298ac380fffff7394126801ff8a1b0000ff565800730c82aec43c,0x14600c65c007ff3485196531fd785600007fb38d3000039574165021ff293000ff50c01ca930b4390ff4d6b06000000fcb89980000c09d8498c07fdb0cd80000ff667c00183ab083aa0ede01cab99c00003fdb05f300000680e6270843fe07bf00007e0a548c000006e48a212a83fe8698001ffdd640561006ed1c000d4821f000007ff8924148621f4a11d6000007a980309d8007250a286043fc679e0001fe29c001f4675149301ffff7c9e0006e684287003c,0x1fff97803e6d08270c43fff80064b7afb000000c1b801b9e00d1cc8659407fc36001ffd4601aba10aa100ff38f001f9c7001bc4a094818fffff6b800e0190419cc7f927003fcaf8780001bc328abc18fffec01ffde614416507d6fc1fc000007d03007e24d059e0c7ff81e006db3ac0000c9e5064dc07ffffbf00692c42ce803d638006c33000ff6895156301fe1b4c000ffe46ec286403c,0x38046000ee4c0075dfc000dd14c4c1087fef0c003fce1d8001ac820b4b98f887207e000000f85d800d0098524147ffffa8218b4a00c97007ff73c01ab380ba980fffff2584176341f06e007c24b2130000006e50a320a43fe19e001f55e007e1e505d2407f00bc00069700ff7e8c001b1ca0b9180f9ba9c0003ffab830cab20fa2ec70000391807389d8380000038354196321ffb9803fc970070608308a43c,0x3fff9ec038274136041f4c9ec6000007f87600cc81849a407c27801ffe11d454a007fa19c003fe7b0060a6c261083f8b803ff2f00630380037304184521f4147f00001fff84498b9b10fbc26000ffe500a205083e6d3000fbd47c00034763193421fffff26482ca803fcc9e300007f808b0003495319342198f3000322c7300001f36ec001f5843165321ffffeaf20253003c,0xe9c5f80003fcfffc0000dd8d45d18c7fa3600ff3278006ce64269003ffccc038ec0181920c9298fffd67007c9c10649807f80f003fe6a6001cba9894200d570077f18003fdd601c29309cb00fffec01f85806f040270403ffffe09d0655007fffc02c00652ca26ec03ffffd9d40651407fc1988f000003fc576d3c000007286c2126832538007bfaf0000ffeb248290e03c,0x1fabdb0003ffe4860001c83a89b390f97007926af00000fff060824f2032]]) (by decide +kernel)

private def q96 : List Packet := ([0x46001110,0x46101110,0x46501110,0x46011110,0x46111110,0x46511110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v96 : Ready 3 q96 := playPackets_sound (bs := [[0xffadf0007fed761e00000e49505660c7fc3801f7f807ca1805d8c07f88e00ffec4e0304a033],[0x1e85f37000007d1178001b4c2094980ec3c006925953000000ffec926272043fe79801fec03a3fe00070e4a24ea633],[0x33803c1980072300d49035e000001a3cb0aa1b0ffd718007ccb007dc1945cd807ea26001c8c034f7001b11a8b2c80fffff2034153401f61c30001ffcd6504c9807fe9630003ffac9a0c2300ff87e007ff5782134621fef7d8003aac01ba028a3c00c43801fffeb1800e1408649007f917003fe93b00070a0c250063fffebbc00c0dd05ca4070b00d99396c000006a660033d05800060a8428ce03c,0x85807b33000c68d800188dfc00033642138201fe311b0000ffec04628a603ffd7e00c3c2c0006cf0820b063347001c341c0003ffb2a109b810ffffc830030936186951ff5f00ffec80a2e8603f8b8033d7001ffc9218652087ffbcf001ff124c3040a3ffffca4dc4c9c07c973c0007ff3890169201ff952e0003f3cc00fbca98c1300d0f006643a600003fd29bb0000690c6269043c,0x963000dd11d1800001a21800ff7834138901fec030df4bf000001850b0003f4300183b10cb180f93dbc0003ffcb42899300ffffaae00e4e004a1c07fe8600ffe8b26264e03fff3c03fe09cc5e0807cc019e00001ffc19d04a1807fffacc001cf600e0e404e1807dbe0183ee000e19e00199322e00000e4918640d87fffede01a2b90ac180fbfc03fe41c007e08d065d407f902e000ffe68ea271203c],[0x3ffff9480184201fa5807ffe8b0030a603ff4a30007c7138f000006ea0c20ac833],[0x1fa3a58000ffeaec6272043ffffda0084a5007fda1b0003fc731ec0000720ca20c8a33],[0xffffcdd40624c07fcbb800ffea46826ca03fcc1801ff3300e59cc6614c7ff2ab001d5f25600000dce184e5907d4b007fff0ea82a4e03fcf00fd2c03fdd8d464d807fffe4a00609007cd7007facf800d41904d1807fcb5b0003fdeec0060e482e4063ffe3006c0c00c1d8970000068aec2e8ac3fd57007ff5982139201f6d47a4c000001b15800c2b30006c4e62ca603c,0x1f84f003ff9ab20b9a10fffff5790132501e87800c83b5a30000007ff8056169021fee3ec000fccc03ed2ea260c83f2e57e00003ff99428cb920fffff9570195601fffff2ae02a4803fd2e01fe70e42ac803ffffe1e405cd407fb34c0036bc01fe70ea30ca83ffffdd88c4d5c064af80031698007cddbc000646ea312a83c,0x7fffee4c6308a43ffffc19506098c7fd986c00036ec0183420e00000e55c85d9087ffffb2298bac80c5be001fa9360000f9072d1800000cd1d45008c7ff4be00744ad800035706107541fff9a600f9e0192a00bc100fffff7893197301faedd5e0000065de0039ec0182990acc00ffffbe600d4a50549cc7e5a6580001ffd880c561006d27000fdffb00034b806f0c028ac03c]]) (by decide +kernel)

private def q97 : List Packet := ([0x46041110,0x46141110,0x46441110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v97 : Ready 3 q97 := playPackets_sound (bs := [[0x1fe3e00fe3e00fa4128cba80fc8c03ff841a8c1928fffffec030786102461fffb0c03ea70430ce03fd6f38001ffd960848d0064b803b7542c00001ffcc95055c807fd9ca6c00003fc70c007068a2ca403ffffe50185600c7fdbf003ffc2380c9300fc4e00e3b007fd6600cd914520147ffff83128a4300ffe5de0030ede18000064e0632ce43c,0x1f9ec03fd631c00060f0a2c64a3e1dc1300000cea18001a7ff00039653194821fff6c00ff69360006724c20eca3ffffd0e084d8807fe76001fffca280b9280fffff9265192601f4eebac00001ffc0a14641147fa9530003ffc04a093980ffc62d80007fb6b0007de548614807fa1b0007fadc03eec8632ca43ffffda140518c07f97007ff3ae006ce86330e43c],[0x1e8e01fffa9420ba820ff09df0001ffce5d04c1907ffff91b809a900fcaeccc000032cbc00194b58000d0958650c87e57007fe09800f9c480c9c00e77007ffe26e0036374190721ffffe8d00312603fa1cca6000003e573000f81c28acc20ffeb2c00e8f006108a312063fff5b807dda085e1407fdf7c003e26e0039024128401ff93d3cc000001f157b960000061246260e43c,0x3fffbbe00e614c499c07fc8c03ffabb10b2380fffc07801f356219670192e78000eb3007ff6472149501fe6be00075f8034cf0cc00001aa318b2a10ffe5ae00320c01a2830c2280fffc84ac0007d61c050dc07fb9b800fd8c03ea04626b20357f8007cafecc00000ff09e006480a287003fcc7801ffda6105a6007ffe1d803ec9002f2c03156006939c000ffb4f8006d28a28ac63c],[0x3d5600fff28e024e803fe2fca6c000007fb4d69f6000000c21586498c7ff906007d0d62780000038094186031ddc032c0bc0001fee60c2f2803f3f22e0000328c01f5034175201ffffeeca826c803ffffe114c50c807ffffacc006f04a32ac43ffffaa580033675102531fff0c00ffe1b0019c130b4a98ff1cc01ff882b0000c915c425d87ff15c003e386003e52a82f3003c,0x3f956007ff5203128701f884c001d116000fab810b3a80f94da580000fff00c42d2a03fca9801f836007d624c619c07fc2a78000ff85e0060d04300643fa97a1e000003fe41c006f04c212643e2646fc00000fb7d700033526148951b7600fddc03e7b37300000cc99054d087d745c0007faec0310e00672c0330a0352c018679ebe000000fff2a862e4803f4b00fffe08d8609007ffc600fd8c03e6ec4312e03c]]) (by decide +kernel)

private def q98 : List Packet := ([0x46541110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v98 : Ready 3 q98 := playPackets_sound (bs := [[0x3fa7800ff81e00724c82af043ffffd1a545e60872300ffff94ba0c3c80fffff8795128351a9600f62a8c00007ff8356138501ffe960196600cd64065d407fd1c03ebd17800032934123041fe2c7000c14c007a7dc000cca54420d07fdcd58000fff0c48272403fdbdc007e3ae001f2073162301ff9300fff04a6246a03fe0d801ffd8068a0c20ce83c,0xffffe0a50654907ffffc1380c4a00fffffbc032703196321f9180649c00ffee128328603a7d8006189980003d0f001f9725169201ffffece602f0403e93afc0000fb9e00fb949892418ffd5d80060e380030e01e00006d1242c1243fe23801ffe40d848e547fb29800ffe6a84309203ffffd64c851d407cb5c007e9601fea5262ae463c,0xf5db5700000fff2c082c9203e1f58003fe4ec007e4d185d8d47c8ae8c00007ff8532175801ff9f00d76c00776180035290138201f433d600007ff5623187401fe57803ff5ee001aa130c31a0f5e70007b4b000fc73800dcc1849cc07ffc600fd0b003e480a328c63e686b0000ff18700194ba8c9020fffc3d300068eca2468a3ffffe608065c806cf8038897c0001f57d8006d2ea3306a3c,0x7acc01fffb21a899200ffffa0600e1814614107d43007fa1e00f9c300bc180ffcde007d8b000fc3b18c9380feb9d8000fb51800f9b120b1900fffd6cc0069120330e03ea658003fd95801f6740174201ffffe6f00264a03fd9e003f6300ff9485163801fe0b803f3300fc0490ac200fff7807ff8694165041fe776d300000ff4b80670e4253003c,0x7fffeb0682a5203ffffe49c0490c07ff5d806578038705125031fe81f580003fc7749b0000066d0820a863e1e12e00003e2eee700000cc1945020c7c5c00d4b39eb0000007ff0382152801fffff04c8251203e87803ff8ce00ce150610087d700ffed8001ff67001f9572103521f4856f00001ffcda545ce48638f8003d098c6000007f0c00dec8b30000072c8a20f043fc380300000ff63f78000604e826b203c,0x7f210ee00003ffcb228ba180ffd87001f55c01f8053156901ff59f000ff84d80072ec432ae0340c01e1031f800000fa73c003e12c8326c03e83803ee7803e870a32e403fe0d801fe7b00d25d8654987c830060e3de00003fc7fc1600001c0128c8218fb07c003fc77c007da1cc558807fffd3ac006e6c82a1243fdcf801fe5ec00c9610522407fffe251449d807f852c00341c01fe8ca02ea803c,0x1f907800ffab98006e90630ea6368f001ff53f00003f20980039356156931f81d80068f6003ec104268403e1da5c6000003ffc12a0b1a80e5e6001fffaa480b1380edb0073d2a8c00000ffec60a2e8603e12c853000000c3b007a35ad3000000e5c94601cc7fffeb8007de508590c07fddb800ffe684c293003ff932c0007ff9805164901fe939c000ffbf08c000181ab09c120ffceb001fe4ac62c4803c,0xe41be63c000000ffaf80648e6304803ffffdd208514c07ff6780759980035906186351fe0c7180003fea3801cb820ab980ffeaf6003d1605c00001b23a8b9218f8c03e600000ff3982179801fffeb80037f807f81e001824909c210ff5d6000dd1801ff6300dc210419487fb56d300003ffd26001acba0aa380ff1058007d08960001c8428c4b20ff80c01fe57e0039065103541fffff00ec26f203c,0x3bfc03ffa29b0b4a80ffff81230c1498ff446007ffe2700032394123641ffd9e003ffc9bb099200c34c00695e003ffb0428b4228f8bf800ffe598032785176201f3dbf13000001ffdda4c5e08061e3c000c6d2ec000072d600319fd778000006c8062b2e43ee8c00fffdca505808c7d611ace000001c8f00368a6000649262ec803ffdbc03fe0d0855d807dcf30007ff560e5800006f26a32ce83c,0x7a698007ff0892139401fe692780003e9700e4c6001bac98c9380fffff9054135401f0218007ffe4e6a330a03fffe703000d90c05e4807f9636000fdc600c67007280c30ea83f0280600003f813000ce1884d580687e0035dd96f000001ffd20d848dd07fb9b800fff26ec24ae03e5f803ffe6c034370143501ffc5fc00665b807000000d1c186490c7fb5e00ff9c03e0f0624ae03c,0x1ffff91ca0a1a80f81b6ab800000fff008c2cf2432]]) (by decide +kernel)

private def q99 : List Packet := ([0x46003110,0x46103110,0x46303110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v99 : Ready 3 q99 := playPackets_sound (bs := [[0xf3d803fff379514620180f800ed06001f012b0001bcc00ac980ff1398007fd6bc0032370187301d8d800d5f6001ffe5d50564087c47007ffb17001a9bb0a4b28fff24e000632980030e9cc00018242883218fffc023b000066d0426ec43fe6601ffd1a40520c07fb5b44e00000ffe383f00001c2920ba190ff13e007fd4ee000e1590595cc7ffa5807d9ac000cdd144e0107fea600ffec8062a6403c,0xff8c6c003f0ce8292c03fc818019a9b35800000c99d06090c7e05c007fbac036704173801fe63e003fd1be001ca1b09aba0cd7007ffe222c000de0185ce507ffe81b80039270173201fffff124026c403773001bf499f000003fc73006068a330a03f0458e00003ffac020b2820fffff6974164521fed76786000003ffb230006812a20ca83ef33b80003fd10c007092a2d0a03c],[0x7fd3e003fdf3801bb48093180fdce00fffdca0060d407fb9e00ff347001c1aa0b9180fffff6803194601f8bf380007e95f000721042a8603ff86b0007f57801f3874150821f96e007ffe652826d203e5f803c1807fb9920ab900ff9b003eeb00ff5782169801fc7260007fa97800d4c104d5c87c69c700007fb00f811a8aba18f9d4a580000ffe900a32e403c,0xfe7b007ff9624184601f1f9b698000007ff4635130621fffe4c03ed26a32d063f9020c0000ffeaf002d0603eff00fffe4dd4524c87fe9c03fd0ee0019c028a4118ff00b9300001ff3fc00c260c5a0c07fd6600fa53003e528c307203e7807f1803ff84920a2c98faacf8cb0000003ffca398c1300fffff3280124601ff2bcdc0000ffeb268330c03c],[0x7e499c300000fff04ea284e03fc91c00759803fd1cd44a6007ff606006084ab00000e509458e487ffefc380037346165941fe21c00ffe492a28b26372700182600fff2c4a32ea03fd807ff601f936007d6490615007ca3007ffec038065102431f294380007ff9362176301f170035fc0c0001fdce006e48c2520c3fc73007f8e6d3000033254175401f05c01ffc4dc0068a6026c403c,0x1fffe2dc0060906330e43fdf3007ff4526180741ffdc3e001ace00c1e544c9907f97b18000fb0c03f304830c843f9b00f8ee00fcbc28bb400ffcf807ff8205123601fdeeec0001fc3ed80006084624b003f1b00fffe58d44d65070b00f7fe3e00001f5b807e15d8608d87fbd06000ffbcb00193480b3900fffff4036157321ffffe64c0330a03c]]) (by decide +kernel)

private def q100 : List Packet := ([0x46503110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v100 : Ready 3 q100 := playPackets_sound (bs := [[0x1f95e00c4070006a58032084190541ff1872c0000ffcf807304830a483fffe0be600033580189601ff6fc00ff51806486a308643f7b460003ffcb1a8a1c90ccf801a46ef600000fff0ec824c683ff9e01ffca1905c98c66a60033198007ff3852173601fc4f8007ffdfebc0001c02a0acc18ff7238007cbbc007c19d45d2407cd7ce7000007ff0395146321ffffe0704284c03c,0x7eb44c000ff98180070d2a2c4603ecf803ffe3007d0a1861a507fc6c03ffa4930ba9a0ffdbf70001ffca590495cc7fffecd801cb380b1a00c27801b49c003fc97c0072f00264a03e15e9700000fff26006a924206c43fffefa60037325167041ffcec00ff04c01c4ba8ca920fa4e00ffe80ca2e6a436f8073cc00e27006da180038426138401fe03e003ffeb006a6c0290603c,0x7ed6b000fcf600f83a28a39a8f87551e00000ffe046a2ca043ffffd51c84d940717c00c7dbf00007fd8ab00032730157201ffcd58018130032945135241ffff5b806ca08320843b2f8007573000ebf007298034963146901ffd0700692cfef000000e5d8c5188c7ff49c01f816000c11945c1487f90600ff400e00068c0430640385807de23000617e7800030693162401ff54eac0000ff3560067204285003c,0x1fbc00cae660001fffb00e54c85a0806ef803f26c00c7700646c030c403fc03e001ffce6005d5807fccb5380000ffbc6006526c32ae83fd46019ec03366485c000001c49b8a4310feb600ffee0a4312043fffcf807d188c4c980623803e24c00fff9bc00184398b1398fb8f13000036138006b2270000ce588520c86e3803914006000007ecf000cb3933000007240830ac63ffee600e6d759800001904a0b4c18fc13fe0000e4601fe7304264803c,0x7f5f00fff5b001a44a8caba0ffbc3c0003fa47000d1c14652087e2f801e086000ffbaec0003e6d002f2a03ffaf007ff7325167531f9acf0001ff1678003e8a062cf003fe4cec0007ff6945192341fffc8c032674170821f65870001ffd020c619c07dc4b0007ffe48a630ea03feee01ffd524c495c07e4332d800001f139bac00001ab4a0c2c90fffc18c49c0000064a862e0c43c,0x1f883e000fb03003e51203250034c3001fb3ac0003ffb84209bc90ff482b80007f83cac00032063156201ff3ee003e14e003e5286330a03ff38c007fcf600ce0984d9c87f93b003e447000f91828cba00fffff5824128401ffe88b00069104e000036294102731ff20e003ffa391892480ff3f23000191370003fd64d8492007fe71800ffef04c2af043ebc30600003fc730060a4828ea03c,0x767f001ffc500600019cc30bc318ff62c01feef8035290126301fe57803f9df65b000000e6190661c87f97e00ffd6fcf00001b4118ac490ff6af001908f0003e5e5c0001c31a09a390fffd90f000725002c8603ffffc9d1458c087f4e01ffa700f994a0ac300fffff29800dc14c551887fd43003313001db4bb000033674107421f611d80007ff6245138241feabc00ffe6e4830c803c,0x131f0007923800302b001c0711c000036895156941fe109a700000ffd430c0001c2b1092980ff9c03ff93398ab190ffec03fff7490168201ca600d7601f9e600646c026a803ff8f00649c00c3adfc00006b30c2f12a3fc7bb0006ec3800328e24700000191c28c4b10deb006612c8b000000ff42e0060c48326a03fd30c007face00e40d44a5d07ffe14e0037fc70001b82b0ab190ff736f800076fc00ff2930156201fe8bc00ffe04c6312e43c,0x3f8be007fabb0032385158941fca176f8000007ff6853194821ffe44c006801c000ce4985a5407f7143600001f3e060007210c2b0e03fc75b0007fd9f7c00030783156421ff56c00ff67806906a2860a3bcf001fef003ff93420abb00d2b007fffe5214564d07f79560001ffc0d904de007f8ebbc0003fe4601b4210a2980fffff9350143501f875718000073300ddbbaa30000006b0e6304863c,0x7fe7d7000696408e0000038974176831ffff03e0064c68268a03fff4bac001931a8ab9a0ffffbfc039063123401ff20e00399807fcb428c0390f82600fffda140594807fc0600ff3db380006e06a326a83d0f001f6570003ffa9c20c2ba0fb00ebb00000328c01c83800d009c5a4807ff25e000ff79f00194aa09c380ff0fb9c0001cee00ff0752184501ffff1058006ae8426d003c,0x3f65760007ff9735167341f91807fffd8072a842d0a032]]) (by decide +kernel)

private def q101 : List Packet := ([0x46013110,0x46113110,0x46313110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v101 : Ready 3 q101 := playPackets_sound (bs := [[0xffffcd158494107ffec6a600030835197341ffccb006135d3f000000e6018559c87c38f0007ff9472174801f4afb300001ffdc818650c07fc9aaf80000ff9e0db00001cc230c8118fb03003fc29c006c06426a403ffffca60049a007d2e01ffc5b00612ca2cb04311c01db1381800000fa9670003e06e42e6403f9f00c83007f8c7300034925140531ffffeef8007084a2e4c83c,0x7e64f6000399807fb4028b4398ff72600773803b03001c9a909cc00ffec5803589c001c3120b4c00fffff8453194701ffff1d1800606e82ae403fe5b4e0001fea23000cdd18651d47ffffa2c80caa00fbe130003ff99420b0210fcd801c63965800000ff19c0184a109bb00d30c0076e7d638000003ff942b092280dc7006a6bf098000003ffba1b0bb280f01f8001b8f4dd800000ffaf80712e62a6803c],[0x7efe2c000ffadc01811a0bc100ff1f3001ffe560033904197501feeb8fc0000ff1dc01a3c28bac00ff70ae0000ff17a7bc0000034625108931ffff1b30e000072e0a209063fd7d70006426e0003e86a424a803ff95e00c08ec0006e106328643ffc9801f22b2fcc000001b1cb89bc10ffe6b8033eb001a1810b2480ff89c01ffe01904e5506b700e20f046000001fedfd600034837179841ffff7b660006d12a2e50a3c,0x38ef800ffe10e70000d4c9861cd07fb836000ff29b001ab12094c00fffc97007e5d94562487c87b11e00000188e00ff7962173201f4f4c001fffac218a9400ffe6d8006b700d9b18001c8128c3810ffe3d8007fac1800c924c425cc7b560035e333c00001ffe0c145d4c07fa176000ffe684c3308a3fa553c0000ffec8a62f0803fff49c01f3274183641fffff12a6286e43c],[0x1fec72c0003ff61801ca380b1900ff667c001feff00d914851c087ffffcb410cbb00fffff0894194801fffff38070c082ea463fff77c01f60941576319ec03fffe68ca2804a3ffc3801ffdd9505a5407dfe01f3c03fe0d801931a0c3180d99801a8f8f5800000fff24e82cae43fc69801fe3be0032780168301feaec00ff3ffe0007060a30e483c,0xffffd5e4c611407fb67b0003ffc3a10bc100fbdfb6be000000fe0a69c000032483178021ff4700ff52c0183420c11a0fffddf007dc1505cd887fa60ec0003f3807fb0128a2c00ff84ac001f7b807da2545d24c7d27801fffacc0093a80fbaf4780000fa0e00fa4030b1400fffed82e0001c81b0c3b00ff0070f800007f93e0019630034602136801ff03c00ff5b806f04c208ea3c]]) (by decide +kernel)

private def q102 : List Packet := ([0x46513110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v102 : Ready 3 q102 := playPackets_sound (bs := [[0x7ebb00f88b003e0ae6292c03eaecc000feb801f6435195421fb16007ff16270001a4028c9400ff8eb8007ff0754137501b9e00da18b3000007ef7801a34a89a900fffcf48b00006f0062f2403ffffcc25055d0c7e5803bd18007f9030038365192301f16c01ffe5814618c07d18c006ae930000fa8600c770068704330e43fdc9801ff4700e4210641c87fffc3830006a0c8328463c,0x7f6f00fc9486c000034562130421ff50c00ff22a1e0000672e4292e03c7e007e136001ff0a6e326ec3fde007ef1801fe1060033746149301ffdf803e23803e4eac32f003f95ff0000e27007f83920ba490ff9ec01ffd081c4c9807fffdebb8001b1028a4b00fdde00ffef2a628b003eaa90738000003fc7300692e4252e03fff7f58007e50984c940607780031dc9f9c000001fe128626ec03c,0x199801ffae000ffe468c324083e7378003ffd430034265127901fe23803fcb09c0000e1c8c4a5806147000ccb007f217e970000006f068248c63f3300ffe17bb800030972159421f28db0001feb38030853179401fe88c00fa618ceb00000038374195431ffa700ffc2f001c482093200ffff949800c9014588c07ffff8431891a00f848c003fff5960159401fec0c00ff936006cf08252c83c,0x3a7da0d800000fed985b0000032534128431ec3003c7f83800007f97e00e608c4e5087e89c007ffef208250c03fe3b0074700d0f8b00006128a2ac403ffffe14d855c807f8d858000c94e001d2a78000ca194499c0620e0038d115c00001ffc914c525487fd2c0312f60007778036043143501fe3075f800003ea300ec2c006e8c42f0843fd7448f800001f386007de24c4194c7d72d60001f1f3c98000066ac8306c43fffaa780070ca828c403c,0x38a5800ffec7bab80000379841653419d7003992ec0001fffb00d9d08410c8671e0037d3f0001ffcd0945520c724c00fa229ee000001ffc1e4c596007ff4f1c001b76b7000036925196821f28c01ffdbe019c930b3a98faae00d33c007c10c0063df000d894c5408c72ce003c7b33800007f8f3c0030985132601ff71e003083001a036000d14d84994c7a7c00d587e0001fe7affe0000068c0a26c483f29803fff706000d92405e54077700e1a717000007ea56b00006f04826ac03c,0x7ffc0031957598000007ff7306176231ffffead282a6403ffffe51d44dd947ffff9c4a8c2318fffe79801f4290147801ffc81801c68b60000d01945d810768b8003ebf70001f5d14ec00001c39289cb20ffff95e00ca2544918c7ffb7003ffcc228b0118ff4718007ff0986159631fffaa3003e71202b280361807fff2b08260843c,0xf700cf601ffcd2485a1c07ce715ae000001c5f003c9806eac82a8e63fff54d3800070e4a312c43fef7801ffd080c658c06b660037686d800007ff8702123801ffb0c00ffcd806cea628ac03f81b7c0000ff26b001c03a8c1b20fe7c03e40c00d349a7f0000006092a309263ff82cf8000ddc359e0000019a4a8a8118ff59c01fec300d940c656007fcdf7e0000ff09ac001ab120bc300ffe8dc00d3dc006050a2a8603c,0x1ffffba128b4a80ff1d3c001ffe49d0581c87fbacf0003e83803f24a8328a03fd0300665803fc981c5e50c7f9ffc003ffa11b0cba28d2b00763b8003f37ac000c0dd44e1507fdea6000fdff800f92c20813a0ffeb807fa7000fb9420c3280ff20c01ff4f180038356168401fffbb128cac00fdc600ffe238039640162401ffffe0c642d2803c,0x72bc01fffa1c00c9380de1c0074fe180003ffac190c1a80ff6ec01ff138037896160431ff9300ffe930028ca037ac01e5d4300003ffac820aba18ffa16007fa230030783124601f2ecc001fff9b29093a80fdce00fffe1a40616407fffde1c0070e4a30e843fe8f8df000007ff7395109321ff78c00d42c007870b0000d6410625007f2601ffc1fc006930a26d003c,0x1ff29780071c6600038926135641fffff28a02c6803ffef8e000c51e00194ba0c9b10ffcd807c4195c70000006e0862c0643e40b8003ffbd600d82505d4c064b803fff2675174651f053001fe578032854146801f433dc0001fcd807d1c08499407fd803fffe12e82ca043fff5a8b0001a293084b20ff6758007ff7345198341f49304b8000007db68fc00006506a28c043c,0xfee3c007ff7206145601fffdbc03e612420ac432]]) (by decide +kernel)

private def q103 : List Packet := ([0x46033110,0x46133110,0x46333110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v103 : Ready 3 q103 := playPackets_sound (bs := [[0x1ffeff00f82b90c1380ffffc9b0030253162801f9bfee6000006838039dc01b3918c3190ff9d7001dde00d9543130000006f08a2c8e63fff8ec01f2985185631fff2601e8a98000e1890610c062d803fffc09800652e6264803fd6e01f6df001f5308189701f95c01fff92280b4a00d93801b60c06c00000362b001d35c0030746134721f3a7f718000007ceb801f4902176401801c003c71e0e000006e78037418006e46a252e03c,0xfe8e01f5b806e90626a403e67c00ff2d70019b380a4b00dee01f63e0063efd800035462187021f3d4d07c000001ffe11485cd487ffe03f000dcc18514c87d2eb0007ffdd3d80006090c2ae6c3ff7e01b0ac0034c64600006cf0a30ce43ffff17c00d64d054c087fb80304441800007c4f80199020c3a10e2cf000696af7e000003ff9cb28c4b80ffaf807fbb1cc00034652167021fffff304026a403c],[0x3fff2601f9032167801f7e00c9479d800001febb00d88d059c907f55801fff2601812a099400fffe178019c3a881ba8ffff95e00d5d1840d947ffff15f8001994a8aa418f99e3cf000003fc1b801bca90c9900fadc03ffeb1c0034380175401fefff000ffe6d04324a03ff94e780001fe61b000d4d8849e0065f80339b580007e5bd4600001a31a8a4310fffd961c0006092a2cae03c,0x20600ffffc1320b2480fd5de11800000d0f0061fbbdc00000d8c1441d8c7ffffc49b0941a8ff3d807c130072ac00da150590c07ffffab2189b200ffff1f007c0d145e1007fda3c003f3b803e90642a5003e9580340c01fefa60037365178301fed76003e7fc00fa823092380ffe3298003bd780072a8c24e603ffffd261461c807ffff2f00664e02ca803c],[0xffffc091454c907f3601fe7b00fa4180bc900f2601fca970001cd600fc9801f7350187401ffffeb8068c0a26a483fc7ac007ff9523169501ffab960003fc97006e68a253003fff72e007da4d449e407fffc10c006e6c028ca03c1807bcf30000fc4b6000dc21065d407ffee8c5e000036534162301fecf803e241c000c15186408c7fb9e00ffe700c2a6403c,0x1fc8c03ffcc2a0cb380ff8d807ff4065180631fe7342d8000007ed25800181a30b3aa0fffff9284174321c1600f722b630000007ff4873189021fe3a5c000fddc03ee5262c5263fdd601ffcd2405a5007f0601ffe46e001bc918a2c90c4fc00730d57dc000000cdee001ad5af000030893174321f23dd4580000070fb80038ec18c00001b9328ac990cfec006748387000000fe3006fd0be000032405162941ffffeed08287003c]]) (by decide +kernel)

private def q104 : List Packet := ([0x46533110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v104 : Ready 3 q104 := playPackets_sound (bs := [[0x3f11c01ff405b0000e54d05d0807ff00f80064ffeef80000035082183021ff5d58003ffa4c109ba80ff3458007f8ce00c194865a007f940700037cc01ff1268320683fff1c3001bb4a8acc18ffe56600385b4e00006852a2d2a63ffbf007fd670e0000c08d061a407ff55dc001a861e0000c14d0652087e77007f58c006f304247203fa700f3efc0007ff98e2600000e50984108c7fb1b800ffea08c265283c,0x60c03b0b001fe66580032453187401f72c67dc000001fff8c001b0210a3400ff0da7800076ff000fa088c000060a4c208c43ee3803fff3704129801ff976003ff2f00706c82d2e43fe23801ff1c780036093145801fff95ebf000037590168301ffe37000ffeb26828f203ffb00ff4458007092432ae03fd7601ffe5d885d0807ffffbcc3082390cfac006dde5b5c000000ffe4a062d3003c,0x3f5a7c001f6af001f9463163501ffffed2a426b203ffffcc250640c87f853e000d27007fb41289c900fffff3954174031fe6a6003f62c00f9bb28bc900ce1801f4600ffcf8068b0024c603ffffe601054d007fca7003f6fc00fc3aa091b80ff3498007da657f000006720828ca43ff86c007fa4e00d8a54558d07ffff1ac0064f0624c803c,0x7fff1c5d800060c4a320e63fc97007ff976417534196f6000fffd2540661407f9ae00ffe0ec82ce803ffff614c000d16405258072ee00366e3a6000007d030066e482cf203db7001c0c0cb000003ff9b42893420fffdfe01f0295143601fffdb3003e412632c863fd8a98001ffe5d9050d807fffca60034856108321fe727000ffe8c6a2a8043c,0x3861fd600000ffef2c6306e43fef2c007fe60e000c9610625c87fffa5cc000fbaca0a94a0fcb1457e000000f82600d0f007080424b203fe697fb0000065f803536c001f6903145201ffa58006cf00ff9a9800730ea26ac031f1c0019d36000ff1e00f8322882418f87600fadc03e42293000001a1428bc228ff176007fbaf5c00034765130721ffffe124a2f2603ffbf007c6ec007dd00c624c07fe71ce0000ff02600712082ea463c,0x3ffe9e58001f9834108241f59800c18c60001ff0bc00c8e5048d807fa06e000ffe92e4284a03766c0018db0700003ff9b010b3a00e3601b823b7000003ff839a8a2c00ff46c01ffc920c4c2087ffffa9ca094480ff59e1c0001f67807e0d14418d07fff0298003ec6e426f003fedf5c0007fd666000de608558c87ffff813a0cc280ffff0b80039cc3800072e4a328e63c,0x7c198007feccc003e812a2b2043fc70e001feaae5300000dcd144e4147ffffb2810a3b00e2dc006cf12f00000fff0ce632f043ffff0cea2d0403fe6b007fdb30032635125831ffffe6ae02b2403ffffcd65849d94622c00eaac007e0798001bb02893180ff75807fdc6e000c901851a0c7fe7ee000f9fa9d70000035837160251ffffd638006c4682a4083c,0x1ffffa841898210ff564ec0001fe27f80030265163241f80c01fff06019ba109c480c28e001e1f017000003ff83ab0ab180ffffc0f0032370148301fe469b0000ff04f001b4aa0c81a0ffe5c01ffca55855a007fc2c03ffb39a094a00ff187001f7f806f860039603147021f4eb001ffc17006f0ac284ac3ffffc0dd0548107fd8c03e6158003e4d00325003c,0x2d9800d3c146e000001f0dcd9c00001ba920acb98fadde1c00003e1c6003f00c82d2603fca3007ff7063179231fe51c00d4601fee08a2ea403ffabd800fb24989cb00fffff4682192601f891ef00001fecf00c98d449d807ffa7003fcc4c006924a2a9063756007fffb1f30000c1c90501c87fbc430003ff91838bc030f8f0bdb800000fd47ae0000d500c561007ff0438000fff250a2e4083c,0xf1210600003e1691e000039806147901f1298c0001f0c98007c1d505600c7fff1f27800030794148321ffcfac006969e00036492136901f6b4d7000019c3003b29c001c9230ca180fc1600fff079e00030952159601f8d3ff7000001ffd51cc615c07ffffcb0070c0826e843ffffca0d451e487fa19c003ff5ab0006650030ea03ff16f0007f852c0035284145921ff93c00ffe12e4248e03c,0x1d45d33000007d17801f4926126301ffffea0e82d06432]]) (by decide +kernel)

private def q105 : List Packet := ([0x46043110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v105 : Ready 3 q105 := playPackets_sound (bs := [[0x7478f838000006476003bc60068b24287203fe0de001feb700dd2545020c7e802a3800001f13730001b21a8a3c90ffc33d3800000f8d6ca600000ce4906124873418003bb807e38f0007dc090596407ffff9a400b3980ffe9c3800362b70001a9938bc318ff8bf001ffca5946494c7fffd32e001901a082990fff4f001f04c01f2894195031ffffe06c1e000006c8ea304063e70c00ffe11282a7243c,0xeb807fffd8c1048c107303000fc69e0001ffd81485e0c07c836001ffd8dd45e58c7ffffab9a0a3398ffe3c01ffe4a1441a507f8a7a30000362c01f8394134601ffff6987000032634180931ffcce18001f5064183041ff92e003ffcd801a2b10c3190fffff8492148301ffe86003f3b803cd806852a2f24635ec01ba4f4be000000ff85806f24c205083c,0x3f726007fb7600e18085e5407f457c0007f8930037596156031ffccb007f90228c81a0ff9e6007f3e01f0526198501ff406003e23180033425150941fe8d803fd99801ab02082c10fffd807c5ec0066ce02f2603ffffe4a10491c07fe9f003ec300fc02289b400fffff9354127341ffc3b0064760030435187531fb4e007ffe718006720c2d0e43c,0x7fff606006806c2e6843fc90d8001f41c01a4c289c480fffff6785124501ffffe3c01bc22883298dcf0073d2cfc00000c13007beb000d1c8c60d007ffff929a0a4390ff576007fb2ac0037850127301f4b807ffea60c28ce03fd76c007ff4285108651ffff33e006a520330603febb801ff4476c0000c25184d6087fa0e00ffea408291243c,0xffc830007d430077700da114661007fffc63801acc00b3c00fffff6384187901d9bc00309f59c00001ff6300e61085a6007fffc9ebc0006648a2b008377c01f0c8f00003f0a9e00037380162801fff88b003f26c028e403dcc01ffff71700032396153841e2e00dd3d8001d0700341c0183210ca980fffc762b0000724ea272083ffe3007f9a600ca190421cc7fe9f003fde5c0064ca62b0643c,0x732589800007ce4a3c000060f282692431]]) (by decide +kernel)

private def q106 : List Packet := ([0x46143110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v106 : Ready 3 q106 := playPackets_sound (bs := [[0x3ffffbc033246137541ffffe04682b2c03fede01f11c01f0654104731ffff07b8006ae68306083116007546f0000f9c118000e18905160c7ffffca820a3480f8537c0003fd820c4a1007f9f5800ff895d36000006e04c328c43fdcf98001fee7c00e2498491807fc8c03ffac820b9a00ff75807ff5804140631ffff8d806ed042ae603c,0x1f9f4b0b000003fc6980181930cc328c67007fffa700c8dd85c0d07ff1cc01ff2ac82ec403fc5118001c0ec003025beb800000700c42a0643e10f000f93b003fd15cc5e0807ffff841b0c1b80f5b0073050c0000ffe092a2b0c03fdbe01ffe1d9049d007fa2f003fca2b300006924a270c43a1180069237b6000003ffb2c20c9a00fffff9546162451f07970001f0ea93e000006c64a2eca43c,0xe42c001b25883800000fc2c03e60c4306a43e057000caf007cc9d8565c061fc00e079780001ffc248c4e5407fbdd18000ff4ff001a9018c1280ff45ddc0001f6e2c001f48731839218e600dc5ff7000007ff5473168901ff413600007fa93800d658c518c07f99b003fef78019b128ba100fd66d7c00003b78064ece00037842125701fffece00fc84189ac00fbac03ff9c9f00038635178051f5b806d7b000ff446006a6c8300e63c,0x3ffd10c00640682ce803fd27007fb1600cdd1464d887ffffb0128b3a80ff0bf001feabc4c0000de0144148c7d5a98001ffdcf006ea6826f203e9a78003ffcb028abb18fccb0037b807d9be001f2795127531feb3803ffb4c28a2900fffff3254168501ffff29e000fb12a0a2c00fffff7465164501feb2fc000ffee08a28e043c,0x1ffffc21a89b200f8bb003fdfb801f6490125401ff52c600037ee00626c0e000032946138651feab98003ffac39893c80f837003ffce01849a8b42a0fffff62741926418d9f0003d06bac00001ffc9658624087fcb7003ff51801aa130bc100f8fd660000ffe6ec030c603fffe68e030ca0328e00662af0000ffee64a2c526388e00769c67800003fd67006086a2c8e03c,0x7e09e003fd55c00692462f2a031]]) (by decide +kernel)

private def q107 : List Packet := ([0x46343110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v107 : Ready 3 q107 := playPackets_sound (bs := [[0xefc01fa1800fff08a6326403ddb001e13003ffca380c1900ffa5b001ffd240c559007f9c7800ff73e0060e4a212e63fffe0b8030934187901ff077000d81c006b4dbee0000036845136041ff0b00ff997c0019c2b0c1828f4fe001fffcba98a4300ffffc4e00c8d185180c684c00e1e18001ffde254659407ffff91c80cab00d2e01c1ac003ff1f00610e4306a03c,0xfd266001ffd0e1850e147ffeccf8003e84ea2c5203fff0afc001f7902162501f246adb000001ffe0c184dd807cb8032e1600076cc00c64f00066f08326803ffffef00d21d44d5807fffe9601c13989a380fffff2893157431ff26c00ffe0d2a308a03e70030000f9de00c0dd064d407fd7e00ff275c00037936184521f9c03fffef2482cb203c,0x3ffff2670176401fe4be003fc1700680ac264e83ffffd18039764192501efcc00351807ffa1800d8e005d8807cf3b8b800001fe49c00ca14c48e407ffff84120ac318fb03800fffca24c4958c778c00c13181c000007e4601f6204156801fa2dbf800007f8f76000e5590619007ffff949a0c2300ff62b001fee6e0039503176921f356007ff9a38007260c320c43c,0x8d807fffe119465c8c7ec4dcdc000007eeedb380000193a28a9ba0ffe77803946f000192cb0c2bb0f3e01a88f8000ffc3ee0000ca01048e407ccd801fff5f000e11d85d1887fe6c03fd7601b13a8bb228e53007ffebd8037395185241fff959800dc248581c87fa85800ffd600fcc328c2498fffd6e0007fa9600c260c4de087fa330007f9ef800e0d1865d147fee7003fd27006a5262ec803c,0x60700069f25c0000fff0520306403fe700fbf007fecc007e0918650807ffffac1909b400facb003784c001d1e00e4ae0c70000006a6e8260a43e65803ffe2700368721734018b600fffe94f8001b102881c90ff87e007ff6894179421c826000d85f0007ff74821892019ae00f415cf000007ff5823159301ffff26bc00183ab0b3c80ffa3807fd070030425128941ff1b00fff0e8a2a1083c,0x1f983be0000ffef2462d24031]]) (by decide +kernel)

private def q108 : List Packet := ([0x46443110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v108 : Ready 3 q108 := playPackets_sound (bs := [[0x74600c0258001a3ac003ef30430a80329b001e2b505800000ff6060060c48270c03ffffe418861cc07ff82c01ed2c0039402194601ffffe5008292403f4576000301f980007f67e001e69e000c90144d4087db13000771803fd1a00655c07ff17f001f7235136721fe6698003fd0bb0006086c30f263e51803efa80e000039045190241fe7b00fce01f3065162801ffffef3062c5203c,0x5f803ffd4f800da4d05a6007faae00fcc3809ba80f06018b7e60000ffece8a250a03ffffdca50614807fff357498000037654136021fe4f3000fd7e00fcaa30b2298ff04c01ffcc1145cc947ff2b580075405800039473108721fe12c00ffc6b001c3a109ba10fffe4d801f5782193601ffff0218006064c252a83e12ed4c00000ff420e0007092630b243c,0x3ffedec007ce6084d5007ffffbcaa0b3900c4eb000628b000fdbf003e0b082ae403e2bd8003ff92380c2980fbd3930000350c01ad20980000ca11c5e5487f992e000fd73003e6e8a326803fc2d801ff288c000e258c61c8c7ffffc9b00bb180ffffbe70039682135801ffff73e0066b0826c403ffffc21506114c7fa82c003fc3d3000730a6284063c,0x3f60078a270000ffeaf082eca63ec5803d73001f3c032765160421f67cd5800007ff7682172501f2d18007eb3007d8e5061cd07ffbbc01ff08a02ca803ffd1c034dde36000006e48a212863fc03bd80001ff8300d1a4c5ca007fdd58c0003e3a6003f0ce8264803e33803e3be003a7f63b8000006cae8272e43ff22e001ffdcd50615007fd10c0007f8c09c0003ee48a24f263ee84980003fc67006d04828ec03c,0x1fe1d800fbe600fc91a8a0318ff5b807fc49e000dc9585d5887ffff236001bcc30c2030fec8416c000003ff824989ba00ff8acc0003ea1803f2ea820e863fd81801ffce5d050a007ffe8ac00f91ca8c3a80ff33e007face00c9cd041e487ffff98228b8498ffe258007fa6ac0035647128501fffff012c2ace43ffa97e000e5cc006cb062b2c03c,0xc7c01bd06000fff0a0830ae031]]) (by decide +kernel)

private def q109 : List Packet := ([0x46543110] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v109 : Ready 3 q109 := playPackets_sound (bs := [[0x1ffdf807e43ae000035294152041ffc1700791dc000e611441d087fc1dc003ff9bc009cb00ffbe7001ffe0194490147ffff83490a2980ff445e0007fa530035084157341ffffea70032a403febf007fa3600d64d8595d07fffd6d60019bc2884920fbc7735c000003fb98038905123701fffebf4ab0000033254193821ff84c00ffe460a20ce63c,0x756b001ffdcd1859e547ffff81a28c4a80ff5c03fd908e1180000019182082b18fffec601f7894109341ffef00ffe04c826e043fd0f2e0001ffe5508614807fa9eb8000ffe718006d24a2f3083edd80308270001ffc1a10589507d59b23000007ff8293135901f9ec01e7c03e69803e4a0e304863fdfe01ffd81504950c7ffff5300730e630d203c,0x40fc001a5dcd80000ffadc01ab390b4b80ea770007e131700000f9a194c000037635158621f066006ddb000ffc69d800072e682af24340c01ce22f30000036ec01e4c034725184301c6c0337bb0001f57700c00001b1aa0ac390ff52c01cb3800f9d98001b4a28a0498fbe600ff553001a93b00035394163821ffbf7c000ffe0d282e1243fff47c309c000001ac9b0b0218fff6b3000c10c00648a02ca803fe1601fe3fc00cdd805e1407ffb5e000d7d202f0000006640a2ea863c,0x7fffaf806b30826ca83e6dece00003ffc8410c3280fadc03fd4601f2435160941f1c3001fff92300a3280ff617c001fb9c01f5843163401b3f003df807fb5b0033204129801f6b8c001ff527000fa31289bca0eef0079b00ebe01feca482d2043fc17007fb3ac0034283126431f71c01ffc77006810a20b283fc584c0007ce1801f6395104751807c00329fbc00018fc30003908960000726ea30a843c,0x1f43007d93801f6873169231ffa9803e5de003e712a247003fd82f00067780340c01f8962183021fe88c00ffe906a2ea643c998006e858003ff67006f12826ce03fff7888c3000001a9c909a310ff1da81800007f9940dc000039684126341fffff0a0428c4033d806b20d600003ffa29909a900fffde1053800001939a8a3828fbfc03ffe5e00e2414609d07fe8fb60000c45801fe12e62aec03c,0x69b800fffde140611406217000c27801ffd5240525c07e5ac007ffb360070608290403fff15670001bc4a8cb280ffffe9c039385175031ffffe0b2832c403ffff4ec00da5c04e0807ffebb00fa4290bcb00fa5f003e476003fd4e00495807fb258e0000f97e00fca318b1a00ffffc4dc0036780197301fe87e003ea4e003eb2862ed003c,0x7fdd1801af5a70000357421650219c0b0003127db00001fe36f0001b4218c0118fffc3aa3000060eca24ac63fe2d78001fa5b001f9462126901ff55803ff1c0e0001a1498a2980ff43c01ffe098c522407ffffa3128b9a10f8db800fffcda0c0000cd6104a1506cad8003b52d2e000007ff8624139701fed46003fc86fc000660a8308a43fd4b007ffd600e1810425087fe3e00fe8b003e93062e4803c,0x7f2625f00000e4ec0069d36660000038596173841fe62996000032ab001fe0ca8308a63fdfbb0007c2980030f1800664ea2a0643fca3007fadb6000e54084a6007ffffa33989cb00ffe1e60007face00d9240508c07ffe33803e6048281263ffc230007ca9801f2035162051fffd6600fc4a80a1a80fffff4862179501ff5f803f0f0c000e4e0848d807ffd600fff246a253063c,0x3b3e00ffeba2e00036052108421ffff288e000662780033594158301ff43e003f8bc4c0000e5580615007fc57003ff83c20aa398fb7600ff4b807c1d94416107ddde001ffc924c520c07ffffcb1a0b1200ffe1b316000000ff49300183b18c1b90ffe61180007ff4892167201fe93c00ffe608c284c03ffffca18058d407c38c007ffe4ec024e603c,0x1fb7c03ffac9b0b9ca0ff43260007d646001f7425134601e46c00359f3c000183dc003608838000060e8c30c863e87803fff5790127601ff08c001ffa700cc7801b9828c9020ff91807ff4593196021fe2d803fc44b8001ca328c9020fffff3706190751fe0ce003ffcc228a3398fff42c00cbbb8001bc1a0a0398ff446007ff8937157401ffffe47002eca03c,0x16cc00c90d9e000018943000350b001993289c280fffff7950127301fd418007ffec8e4326a03eff00c7f801ff69c600037956180941ff3300ff09e006f12a3290035]]) (by decide +kernel)

private def q110 : List Packet := ([0x46000210,0x46100210,0x46200210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v110 : Ready 3 q110 := playPackets_sound (bs := [[0x3ffe6b007e124c40dc87fbd9c003f66c00f91c20b9c90ff8993600006a300f8e7b00006ed262e0a43ff1e0980001fe9380379641963019ae00cfffec0000705803b4e60006652826ac03ffffc38f0006ec68212463ffe16001f9ac01f7625175321f583001ffcd48c00066cea248ca3f5cc00ff1fe0064e082af203af300187600fadc03f0e4c285263fff37a180006c4e6252a63e78077b9f7b000000ff6458006af262b2c03c,0xfe2acbc00007fcf1800de4c854a407fff4b00fc91b082c20ff854d80007ff7364147801f25330001fd39dd800006f048268a0332d8007fff2f0a312ea3c9806588b80003fd93e001a13b081a90fffac01ffe51d45ce107ffff903a8bc4a0f935800fffd81505d0807fc47003ff93218aca00ff6b06b98000007d88c007de50c54e407fa5570003fcb7664c0000072b0620b043c],[0x3fee38007e6601f2364136521ff2b803fe57006c0862e9203fb98038ec01f4dfc001f9385172901fffff38070ec630c603fc77007fc230036284139621ffffeeb2032a803ff1f801fe7db000e614849a007ffff93a28ac390fa3ffbae000000d9d6001efecd80000e0dd05e5007ffff81a28b4128fa6bb00033c38006457000d5c1858d487f1ed54e000001d40f000301863800006680c30a803c,0x1ffb66c001842c8e00000d0e48641887ff15c003ffbf6001c2310bb290ff7eb001fe2e580034825176231fed5c00ffe78070a0c2d28a3ffffc1cd46518c7ffffb9028cc380cd1b8001b6330003fd4cb00066e0a2c9203fd1cc007ff7592168521ffff678070926208c63f19130000dc878001a3d800c9d944d9507dd601ffe61805c8c07f8f76000ffea7202f0803c],[0x7412fc0001ffdda506164c7f4133f000007ff6804182031fe10f000f97e00d90d4625907ff1e00ffc26006b0062cae03fce53e0001f6a7cc00019ba90cb980fbdf6cb000003fd1763800019a290b9300c50f00064681b80000341c01b8d800dd8d44c2087e606001fbf09b0000182c109ba10fffe1b000c223300006f24a2e9243fc170068860030399800064ce02a6c03ec5803ffbac037045127901fe72fb80003fda9b0006804a2b3003c,0x1f1638001ff478030863178921ffffe8d0a320643e57803fe8c70007d40d04e0107fd6f6000ffaf806e408269003fc70c007ff4892142701fff95e00de4d8481cc7fb684b600000fa7ab8000fde0192b98a3010ffeb2c00cdb6001a4a8094180ffa178006bb00d52c3f00000724e6287203ffffc1cd8615007bf00d6b499800001ffe4d185e5007ff5e00ff6d980072d06268403c]]) (by decide +kernel)

private def q111 : List Packet := ([0x46500210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v111 : Ready 3 q111 := playPackets_sound (bs := [[0x1fb7c03fd4601c3120a8190ff7c3001f9dc01f0936193741ffffe8b262cf003e7b513c00000f94c6000c158c661807ffff7980181c1084390fd606000fff9b00dc0d8600987ffff903a8a2c00ffffcb3a8cc320ffe69c0003ffb92a0ca100fffff8904197631ffffb7806528a2c60a3fff206600064e86273003c,0x2b8e0018d3003fcd81800182118c3290ff80b3c0001f6d260007dc0d850d887d441a3000007f815800d500c5a1487fc8c03f9300fc39a8c9380fa39800fffdd0945d9507edb1380001ace00c529d600001c21a8bca10ff9600fda7003fdd88c5d1887e96ab00007dac00e3630006ec4a2e8463ff8bc007f9a9800d19484d9c07f9ae00ff9c7001b1428a4480ebe0180f800fff947000037985175201ffffef2ca2c0843c,0x3f73e007f1f801c04a0c3900ffff92e00d8914490d47fe3007ffcd8070ec6320863fd95801fe6b8037406157641d2c03a5a580007efbd30000709242ec043ff4b801fe36e0037683154721fe146003fec5801cc1a0c9280ff35c01ffe0c944ca107fc7600ff7cc01b2428cb398fdc600ffeff00c1a104994c7fffd34b8001b9920a9c90ff19c01d5600d287faf0000006c1282b3063c,0x7ec878003fe2777000065268308063f2300ffdf806ad08329063ba4c00180a2ce00000ff6d9e0006e68a290043fb35e0003fa98b800038245187421fe7ae003706c001f0763137021fe505b0000ff9d6f0001cbb189c300ffffcb3800d880c5d6487f03b780001f7588c000193c18c4a10ff14fc001d7838e000e18d455c0c7cb1801ffec3c0064e8a2c0e83fca3007b6dc000d570064c0824a86318e006722b0000ff2c1380006084c30c0a3c,0x1fd6858000dfe01fe6048270c03eb96793000000fff072a284e03fca3801f28e60007064c208463ffffc160858c807ffebce003ee64a2d0603e5697c0000cb30076fc00e48d4509807f09e001fffc9c00cc300fffd8f801832a0a0318ff5e7001fe8007800030354176241fffaae00fabc20c9a00ff4b8b0001ffc18945240878fc00c06fe0001a8c0328099800006c0a82eac03c,0x213800d55c0068d8034547780000668e4324c03fffe4b8035964169801f57730001fc96e6000070b24330043b6c01b56a4c00003fc6d58001aa318b1180ff67c01fecf8038564197601ffff7425126841ff3c7180003ff4476000199030b2980cf730006dd803eb2c00f9a820cb280fa3600ffe12a4304603e1e106000036560077bcab00000dc08c426087f772f80001feaa60037625186041fffff2d0430ae03c,0x7fffee52a32e4a3ffffd7803327015640188e00c371780001feef8034653184901ffff7bb001a4a90c9b80fffff3054127501ffff9ac01ab3a0c4820ff61ac001f9ec01f2064163501fecf00ff67c01b2480a1c80f9c0789c000003290600066d885f000000d0a545ce147ffffb39a8c1820ffd86007fe5e2c00037024138421ffffe6508212a63c,0xfe5ff8001fcf34e00006f300290e03e84c00fff91d80039725198201b03800c0eabc00007e5d983800001c3ca884a90fff737d160000034906103851fffff304a2f2863fe41801d6600d64fb80001cbb20cc280ffe51c00c086001bc810c1900ff700f0001feea670000e5014609507fc49e000e27006233bc0000d58105e1807fecfc003f3300fb04a0b0418fffff2370137401fe5f803ffd3c00701242e4603c,0xe96b2a78000003ffa0118b4100d33c007867fc0000fff2e4a2e0a43ff2601fe2df000c9d8c55c807e3bd4b000007fd2c037695127041fdea5dc00001fde1bf6000006f2a8287203fffb007fbb70037824148601fc5c01ffc7f8019c8209a390ffe16600318d8006e860330403fce3e000311c01f4885e00000d4210558087ffffc83909b100ffc198007fae01f6572189321ff5ff000ffe480a306e03c,0x3ffff7652134201c2f003a9c09800007fec3800da1404a5007f192ac00007f8bc007080a300e83fffe1fc00d024c6594064798003b8d556000007dc9801f4572107321fe49c00fb8e6000f92028b4390f88375f800000ffee60a2cea63fffe93c00dce48660c07ffffb8420cb980f8577b80000ffe8f0032a403ffa1e00e56cc000668042a8403fdfb801b9e00cc6571c00000728ac284c63c,0x7ec46003febe019ab90b2290fb507e600000ffeca862904032]]) (by decide +kernel)

private def q112 : List Packet := ([0x46010210,0x46110210,0x46210210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v112 : Ready 3 q112 := playPackets_sound (bs := [[0x14b00ff5e3001c70d8000d924c490c07ff09d80072ce0039504192801fffaad8c0003829515803184ec0034ac0300001f64106b800000692ea2cae83ffffd821051d487fe7d800ff13700194320a4a80fb04c003ffa0e00e1e4850c087ffff84930c9380ff426dc0001fe398039582108521ffc96003ffc8120cb200ff5b807f95cc0037963146901fea300ffe92ac320c43c,0x1fe6c035d807f92a30c9280c4730006a658003ff7980181c90c4b80ffceae0007ceb801f3645168351ffff6a3001cb2289aba0fb3c035b807f8ab38000e4d88625c07fff867000c990c5d5887fd156000ff211e00060f2a28d003e3aef0000fb0ac0030624164721ff677000f18b00068379800039583156401fe2d1c000ffeee006810a2ec403e1d803ff87c6000d61884e5c07e87505800001fc585800072408300a63c],[0x16cb000ca8f8001ffc360038726170451f50bb13000001ffd50d861d487faf138000fff8f3000193a1881c90ff1ab8007fea600da508616407fece00f9cec003e8d042b3003f3fc00ffed9c00cc9d448e507fda0c003ffac1a0c9a00ffdcc01ff9b00c900c566007fd43003fde96001b982892c98ff3f6007f80f0035694173201c63c0035bb8007ff2975187651ffffe490032c403c,0x3f736f0001febc60039502179801fb1e9c0001ff44e0037365196541e7d800cbf30007f99600d61cc5d5007f8ee00fffec01c31a881a90c5af800195b70003fca5e0019449882418ff77c01ffd25d45a40c7ffe719600033684168041ddb800d17638000189f800ffae00183b18b2400ffd0c01ffe0814540907fffe4c98482107fe64c003e0cc00f849b0c9400f984f5f800000fff2408291203c],[0xfdd601f6f807c8dd865c107ffec3974f80000039583159231f32c01fff9e01ca938ba900f9a600fdf70031188b300000194c20b8420ff4c3001fea180305931835018e600fce01f576007ce2504e1c07fda8dc00007ff5046178251ff9300d4cc00644ddc0000e19d458dd07f950e000ff386006f286291243fd6e01f4b807de54858a407fbcf003f0b00de48c4188c7fb5e00fff06e4304603c,0x3983003ffceec60000d008c5d8087ffffc9920ba100ffffc346000c0dd858a0c7fffffb0070e4a2c6843ffc1600ff0265183401ffffec708306043ffffc4bd800030756129431fd3806c2b000ff16e000f3601a9b10a9c80fe6ccc0003e69af0000dc25449a007ee3007ff597800680ac2e8643fdee01ff89e0039075160731ff4fb000fe7c03e124a2f0483c]]) (by decide +kernel)

private def q113 : List Packet := ([0x46510210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v113 : Ready 3 q113 := playPackets_sound (bs := [[0x3f503001f02b8007ca19440d507e686e0001f6e1e000691242ac603ae1c001c8aef00003d560067ccf3b80000035483189031fffff2c8626b243fc49801ff827c000d4dc85e4807fc4e00fd5600fa4398a9c80ff41c01fe7b00e241051e0c7fffe8d6001ba49099380fce01fade60000f93497000039654187631f34c01fff9812881418ff6bb001f073c001f9745129601ffffdf8068ea42eca03c,0x7fbbcbc0000fb64760000e149054e487f8f20e0000ff05c0033d806af0826b243fbf00f95e00e4858001982a0ac300ffee3803fd1a0059d407fb5b003ff91a80bb100faa9800ff01e0078b8035236136801fff5803f47803f0728312a43fd03007fd7c036735154821ff1b00fc2c03e690a28e603653001f73e000fff2a0c330c03fcad6001f6b800fdd2fc00006f120290603fd8b007c91a27000007250a324e03c,0x43d800335af3b000001ffce1944e1c87dd89eb000007dfff40c000006806c290ca3f992cc0000ff5e670001bcb28a0128ff75fb0001ffd90945d650773803068f3c00001ffc18d46480c7fecac003fd6eac0006640826a8431c58007ffe8ce42eca03fdaf007fb7600ca610419507e9c00c271c0007f8c8dc00037862145621fe66f580003fdee0181218c2980ff32d8007ff6475194601e6c03fff386006a0e82f2a83c,0x7eb807ff9938006f2c82a1263ffff24c00c0d90501c87fcf378000e1601cdae000d9cd451c087dfe003e720f00001f756007da410661c07c24e001fffcc3b0ca118ff9e6007ff5493197431fd4c01ff69f000d93f000612a826c803ffffd880c654c07ffe7797f8000039285148231fe3b7c000f8c2e000f94c20a1b90ffffa0e00c20d84dc907fa37003fd430066e0a2eb083c,0x7fffe48ea2b2c03ffffd4a0051cc07df5532e000001ffc0d5841a087ffffc0218ac390f73007fff104c000d8c9064d007d5aea9800001f6f807d24d44a1007c516001fffeb006846c28ce03f6554ce000003ffbc228cab18fcd600fff1ec00cda1459e407ffe69af0000fa1498b0498ff99807f2f0067fc00e249854e00778c00e474336000001fa71ace0000072ca8320863c,0xd6ac001fffc93a8c81a0ffffd3730000640c82a1063edd803ffa8a700032083154201ff3b80394c01b36c0036082187021ffffcbc019ca1094b00fe13003fd5978001f3704160721f51e7600007ff5436197301fe661cbc00000ff1e00ff601aa1b0cb190ffa2f8007ff170037293103721f13f001ffb0c00fc01b0ca818fffff2586138721f31e007fa8c03e10ea306e03c,0xfe7d70007ff7894149801ffffe84e6265003fb398003ff8156c00037264198421ffff965c001a301894380ffff720b00006b2e62a8063fc6130007f46b07000006c08a2f2483fdd7c000ff24de0007de4c8499007ffffb4a98c3a10fa51b60000ff6533c0001a8390ab100ff5e3001ffde0d060a4c64e3000fa26001ffe1650609407fbd600fccc03ed12432a603c,0xfc11c007f819b8000d91c85ce407fb8218000ffbfe000fa4b98ca318fc8c03fff4260172401fe1e98003febe01b4010b1a80ffe925c000fb07b8f0000006c06828ce63fe78be0001ffc1d485964074700c03ff80001f2cc01f0935169521a5c0329c780007ff8274184601a7b800ec6b300007f3ebc0006500a328e43e77803ff96600dcc944d5007d6e01fffa5b0006d26a271203a76007caecc0000ffe904a286e03c,0x41c0187478000fff248c20c863f15b30000ffbbc01ca028c0190ffffabb0030246138251ffffc98064608269003fd4601f1b89d8c000001a93a0c4a98f8e9637800000f8ed0c0003f0526326403fff0135e000070c64304803fffbc03fcd6104d5007ca3007fff20c00193ca8cc100fd3ec003ffd2c039235132741fcce1e00007f9a600c11c851c087fcad9980000ffe648c24c6a3c,0x1ffbb807fab480baa00f9a600ffefab80032953193801fffb00fff270a2ce8033ff80062fd1f00000ff3fe006d20629004331e0069aa8300000d030076e7000e0e544e49076f00fa6460001ffc990c524c07cd7cd600001be600d4b0066d2a2ce6a3ee48a1c00000fd2ddf3300000039264156931ceb800d27007ff9025195801ffffe104a28b003ffffd498059d406b2fc000e3ebe830000007e821cc000068ac62ae843c,0xff58c007ccb0071ec00c958c618c87fe3e00ffd3806e6c0286a032]]) (by decide +kernel)

private def q114 : List Packet := ([0x46020210,0x46120210,0x46220210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v114 : Ready 3 q114 := playPackets_sound (bs := [[0x3fe69b80031e15c600000640c82f2843ff5f6001ffe248c525407c521d600001fec0c00cd1885d0087f8cce000ff252860000726c828a4639960067d9780003ff990289ab80dfb801ffede01f9685145031ff37803ffacb20cb820ffff97e00c95d860d487face00ff0bf0018412093020ffe60f000d3258c0000708ea207043fe83801fe5360030573179521b05e000ef0a4e00001c8ac003e718006a80e2604a3c,0x1e85801f9b003ffde01c103083c28c3b007fff78c00c1e10661c07f2470007fb1600ce49065cc874b00fffb3803f06a42d1203ff82600ce8c88b00000068a4c32ac43fede01cd1300033fb7700001c992082310ff6956600007fb429e0000c8e14551c87ec08c0007ff6382149501ff2300fff20ea2b2c03fccb007fb7c038094197501ffffece4a2ea403144600074d7f0000ff94e006a06c292e43c],[0x3f4a6007f9c9f000338451049218c3800cf13cee000001db600c52e60001a399094200fc8118000ffe8c04306803e13b000ff1cc01a02b0839b0fa5c03ef9c00c0f5cc000066a4820f063ffd3c007f8ee00e25904de007ffefcb07f000000dc81460c9074700c636001ffc1d8c4d6407fccbc003fee300730a4285003e7c2c000ff1dc01b403894498ffffa8c035460136401fe12570000fff12c62e6043c,0x78a1c001ff6c7ede0000035962180621b9e00d1bcc0007e700cb509f0000060e682d26030b3001c3bc003ffc123092ca0fffff3025195201fe23803d38062a7f8c00000c1c905d50c78ee0036016038000007bf00fac930cc300ffb918007fcd801f8640185201ffff270d800060a682ea46355570001bc3cc0003ffae01c4ba09a010fea600dccc007f9ef800cd81065d4c7ffee00d6e01b415c00037325124801fecfc00ff5f9780006864a206c83c],[0x1ce17e0001fff81ba8c2a00fffef00fca0109a480ff13e007ff7253186201fec300ffe730828d243fcef00755b000d0e366000019c82899200fffff2960147501fe638b0000ff3178e000070a0626f003fef16001fe1f180036572176501fee96c0001fee8c00c25505a54c7ffffb2118ca380ff658f0001ffde548550807f952e000ffe8ca6271243c,0x1d60e001dd5800fc9ff80001aa03094c00ffbb807f8b1f00034026137521ffc73f7800003fe36c006c0ea2c0843feb4c007d38e001f2493139801f3639f18000007ff7035194531ff84c00d1b006098eb00000ca018499d47fccc03fd27007280a28ce03e33803ff8ff6c00038475173241fe666c000ff506f0001c2830c8290ff116007a700ff3702184201ffffaa7800706ea32b043f73638c00000ffee86c2ea063c]]) (by decide +kernel)

private def q115 : List Packet := ([0x46520210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v115 : Ready 3 q115 := playPackets_sound (bs := [[0x7fade003fd11801cbb10cb290d27007ffe7d180032743154821fe07d8003e3b803ef3002e6a03ffff6f00d8e144ca007ffffc2b90cc290fa2f053c000003ff296001ba3189cc00ff1f3001ffca1945080c7f919e000ffec04824b003ff88e00e0a6180001a0428b8298fc9b003fff925019420190600ff1f0e000725f97c00000e1d88591c07f856e000ffead24268a43c,0x7fff30fb30000184130bc328f9a085e00000f83dc0034497e00006e5082c6a83e3ef8003ff833a0c4b20e6f007ffbeab300001a4bb081b90fffddee001ac1b084318f9f801a3f19ce000000ffe4c6826ea43ffffdd214424d46cf00ff3c03f344418000038094182301fc0c4c0001ece00c6521c0000660a820f043fdbde001f5b8075dc00dda405cd807fcd5c003ffb3c189a900f73801b7600ffeeb06284a63c,0x1fbe770003ff2ec0064ec6324a63ffffd22545d5807fce01ffc52c00700e620b04328c01ddbe7dc000003ff9421882310ffff8e600e4c984820c67fc00ff2e00ffa166000720a62a9243fb6e003ffcff0038256180341ffdd601fa35b000039204129301ffffe50ea2e80a3fff6bc01f2364148031fee3803ffc91a8cbb10f8ee00ffb838de000006e50824e083c,0xebd803ffb927e0000dca144a18c7fd01c003ffaf300072ec832ea83ff2601f42e007d424858d487fffd8dd4495c0665803ff82d70003f0ec826e403fff6abd80006a4682e0483ff022c0007ff7594189201fff81e6e1800000c2150592487ffff92b00b1a00ffa7b00188e00f375ec000064d0a250a63f4700ffed4d80037593142301fff948b0003e126a26ae83c,0x7fffe480e28ac43fff156006508a2ea803e2b6003fcde00518c07fb206000cfd801c6cc0037836149501d846000c32f0007e05c007e10185d0187f8f7c003e60c00f82418c3c90fffff2043187521f69e007ffca13b00001b84209cc10ff1c66b800007ff0963169521fecf00ff89c01a2b9099480e59c007256003ff811a0a1398fe276d1800000ffe60ca2c1063c,0xfc25801fc738007d209854e007fffe9d801a3ca890420ffffb7c036025108741fe381f0000fa5600fbc480a1280fffc65c006f04a28ce43fe763e0001f3ba60007e149060d807feed2f600000ffb643c7000001b81a0cab10ffffccb0038953128501ff1ec00ff537800680ca2cb003ffff341800380541980319ec03bbc01fe273000e25d05a1cc7fa75800ffef2862ce403c,0x1ffad800ff067001a1ca8b9b10ff0ec01f67807c78034365179501ffffec7242a6803fc6a70007fbac0367041049218a5800d11801f9f00305db300001983289b810f983c003fff6924107631e8600ec0a60001fe41e0006406a3068433ae0067c2c000fa2492600000e58d46240c7fd47003fd6e0038694185931ff6e38003ff6d93000072e082c4803fffea7e0035284148621fef700ffe728a2eb203c,0x7e5c01fef9803e648a246c03ffff08c00cd24064dc07ffff81498b9280ff1f3001ffae007c9d14581487f825c300003fe02dfc00007084a2ce643eeb00fffce15055d007fffc25801bb290ca280ffd91c001ffcec00d248c4dd887feb007ff4a2eec00001c4a18cc380f2f007ff5b806cea026c803e70c00e6601cae00dab615c00000606ea271243f55b000ff964e6000066e082aec63c,0x3fac7c001ffdce544814c7ffeb47cc0000c25944188c7ffff9432093498ffe99c001ff905e00038042174501f8378007ff5342197321fefe78003eddf8003e068432ec036f80660a60003fd2e01ba318caa18fa37c003ffe8b0033925137051fe0b803ffb13a883498fea600ff41c019a290c2300f90ec003e7e007fe16ec9800000da5d0589507fc0d060000ff470ae000070ac82e1243c,0x3f032ccc00001f98060007b98037043136921f1e0c06000007ff5e00c20d05a08c7faa3003a4b36c00001b2128b8490ff42de0007f813003803519543198370003bc66c0001ff5dc00cd1c0609c07fe5a3f80000ff09180066a0c204c63fd08ceb000007ff2365174931ff68f3e00003e93c00f9ba30cb9a0ff8e7001fe616003623518042182ae000caf006e4e0036b2c00184c20bc900ff5d807f85b0030254134601fedfc00ff8e5800720a82a8e63c,0xc0f000c7238001ffd1c94425507f8c7003fe44c0070c48308c032]]) (by decide +kernel)

private def q116 : List Packet := ([0x46040210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v116 : Ready 3 q116 := playPackets_sound (bs := [[0x8d8071a3000fd7c03ed0e0246e03fffe9ab80038295176541ff1ce003ffae01813a8b9020fffff4375178251fffffd806d24a2e04a3fd583a6000003ff82e001a4118b4210fc6cc003ff9932892a00ffff8330037942146201ff6dccc00001d69800c162700006112a2ea483fced70007c0878001f3964179041fe9f057800003ffbc320ba900e1730007ffeb806e84a320c63c,0x1fd8c03e714f0000e58104d2007ffffb282092b80f8bd800fffb6f000cc914565cc7dfe01c5ce000ff1dc01a3b00c3a80ffc25c001feec7000d81cc520c07ffac4c0003ffc2b209bc10ffba7e0007f9dd300036845197841fb3c15c00001ffd5e0c4c18860dc00d4ee60001f3afc001bc300b9900fffff2536193251ff1ce003fdad801ab420ab980f934ae600000ffee9062a1063c,0xfff2540c000007fa848c00032605138401ca600e4e8026000001ff86f80037246193501fe14e003f92e003ee46c2a7243fc02c007ffbb800cd94058d407ffffca930ac480fe2e00ffe93062cae03fc2d801f31e0067d60036275184051ffeb8007f833003aeec001b9920acb10ffffa00700030435178241ffff6003ffc3028b1920e3601a5bed80000ff22e006c12a20ca83f692c000fff120a240c83c,0x39b09c0003fdfe01922b083c20ff01f001f1dc01f9842186901f52c01ff039c000cdd00610807f859800ff1df001949a0bab00fffe3601f7495185731fe6d3000ffafb8006d004326403ffa670007fb9e00d580854d807fb27003ff4ac0068ce42e6043fffcf8061d8034952165201f2e00cc7f0006acd800347e3b980000060a68250863fe8e003ec300fe23e000d140850e407d65801ffc3e3000604c6330e03c,0xfd881eb800001fe0f81e000036094137621ff01803fdc6f00072cea320c83f0d8006ae54c0000ffe61282e6803fdd601f3bc019ec039054157401f80c01fe0cc00fcb128bab00fff8a380007ede01a8c030253186501f1972e00007ff4732126401ff985c0001ff5cc00d60d8425507ff7bc003fc2d8019ca10b2900ff5b807ff5692186521fffc82ce0000d5c0c641087fc1600ff30d80064ae6284e63c,0x738b8006f5803fe313ac00006506a2c72431]]) (by decide +kernel)

private def q117 : List Packet := ([0x46140210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v117 : Ready 3 q117 := playPackets_sound (bs := [[0x1fffe46e001c3930ac4a0ffe5b1800375729800006490a28ca03fd5ac007d8ac00612a62f2843ff19ce1800001fedee0038254184231ffffef2802ca803ff9cd8001f29d4e00006846c3124c3fe7b6001f2fc01f6285175921ffffcf807084a304c8317f0019fccb80000ff35d8006e04624e603fe4601ffce6145c98c747e003d156e00007fe4c038945189741ff35803fdb2c00604a6290463c,0x1d139f00007dd5801f0836156341ffface00fc182081a90ffffcb70038694134501ffd4bc007b6e0036492195401c2c03fffe612a287243fdd8fc0007e57007cdc904d5c07fa0600e75c0066beb0000c0e146420c73300ccd167800001f9ac70001bc9a091a80ffffcff0038934156931fe5c6003ff7e019b8109ba00ffffeab0036740135201ffffe41282cae03c,0x7e0ce0039060060b8034392198421fff1223c0000704082e0a63fedd30007fddfc0039274137801b5e00fffc4dc00610a42cae03ffe3007fe7c032584182631fe3098003ffa192892180ff87ec001ffe519459e007f95e6b00003e67c00fc4828b0490ffffcb5800e558c6514c784c00cdd68c30000007f902a0ab400ff206007ff5624180721fe398030ec01fe06c828a063c,0x1ff9600ffeae8630c643fd2e01ffde0d0408d07fdabf380000ff0b2c1800000d5d8c4c2087fc03d60000ff59800f82930b8490ffaf670001ff4700e19d45cd807f91b41c00003fd4ae001c1b10bc200ffffeb600d020c4148c7e79801a58c003fa8c00f94c28b9320ffffaf600d098c660c07ffbc7e000601256b000000d2548624087fc5cc003e3c7600030432198021ffffc18072e4a3204a3c,0x7fff1d3c001ab9a09a290fffff9856185701ff380753380037f806526a24ce83fc91160001feda7000d21c849a007fcf3003ff83228a4028ff4b807ff6723198601ffc17006a5e0037852165701fe5672e000007fb29800d21c85148074700c2fc007ff0345182051ffffe9006260a43feb3bb00007fef6fe0000e54c860d807fffd72c006e4c0284603c,0x7fffed00a3128031]]) (by decide +kernel)

private def q118 : List Packet := ([0x46240210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v118 : Ready 3 q118 := playPackets_sound (bs := [[0x1ffff948389bc90ffe7807f97b0039253165821e4c03bed9178000006367c000c073c00070c0432ec03fd13000fe4c032bcc83800000684ca301263e67c00dac7b00007fb79300033026179401fe04c00faf00719d1300000e4c08548c07ead80190600cf60199f0037026153941f29b001ffd76ab00006e4a8286a03ffffdcc1050e007fe845d80000ffee84c2d26a3f0f67dc00000ffea7282c4e03ffe17e0001f8b9800606e82b0e03c,0x8e00d9e15e00001fe66660000690ea28ec43fe594b00007f4e01f2560154201fec9c00ff84ac001b1428a3018f851800fe2e00ff5384182401f44c0de000006b700ccb0060c862f0a43febe01fefab000d01485e5087f9cec003ff94c20b1418f6430007c78b0007dc8104d0807fc7600ff2546152401f3c03b7cedac000001ffcca505e4107fb029e0000ff02b8e0000606e82e0a63ff9cc000ffe70ec24a803c,0x1fbdc2c0003ffc13a0cc190dc7007ffe8d42f8000030625123541f34f8006da7000f18f6e00001c9228a9810ffe69803c06600064d26269203fffea57000e51d8542107f90600ecd80194781e00000dc14859d007fffdc9801ab918bca90fd46001ffe700d3dc006f30828e463f8b8030c180068d8030496142831f0db287000001ffe590c5e5487fbfc03ffb9c80a3a80ee8b000718f000fff2ce426ac03c,0x3f817001ff26007c10d4655c87ffffb38209ab00f9ef4dd800000fff008a286c43ffce01ffda490659c87ffecf6fc0000c24906188c7cf601f678076ef70000c24d44d65065d98003809d700001ffc09cc562407fc41800f8ee00fc0290c9300ffb71c0018f3c0033dd9600006c0ea208c63ff81b0007fbcb2881c20fa37003ea5803740e86000006070a328643cde007639c000ffee68a2c6a03c,0x11b98001d546000ff7506148251fd70737000001facc01f5834189041be600cd0e001fa86000e239c00060d0a326083fffeb700dd40864c087f1ce001b80e000d5e058000193ca8a0328ff5d807fa7f800c9c184a5d07fb93800ffce180070c802c6403fcb1801fe0fe0032906149601ee26000fc53000751c00ff6980125601f926007d52600192e00e0e405d6007ffffa1028c9900fc7ec003ec0f000f8bc00607082ed203c,0x3c5451d6000000ffe04e82610431]]) (by decide +kernel)

private def q119 : List Packet := ([0x46440210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v119 : Ready 3 q119 := playPackets_sound (bs := [[0x3a19c00324b001a3d800f27378000194aa0c1380ffdf807fcbb4c00033065106521fea17000dd601dc2b380000cd1c8520c87df0e4f800001f8c9819c000001c839881318ffff95e00e4a144d0947fa0d1c0003fdbe01cc3a092b00fffb3c001ffd78033954189701faf807fff0e6a2f0403ffffda4145d2487ffffc1c90bc180fffd7601f8692195701fffd8c03e860c24f003c,0xfa5a09800003fe472e000184a28c3200fb29800fffd4d084a2407fa979d5c000003ff81b10c2480d02700060c9c000ffef12a2ae403fff72e006c80a2d1243fcce18001fe7870b00000d40904a60c7d0ac9b800001ffc1c904a5007d84e001ffcb24300006410628e403025800639803e2766700000e5d58548d07fa5c03e7c5e83c000000d89d05950c79f00c036d3800001ffd5a48658807fb19c003f47803ec84630a063c,0xfddee001f3022c0001a84a0a8390ff02ffc0001ffe5bf0000e418c64188729803fff5b80700c62a90430f8c001a5140c00003e295c000ca614524947ffffb4128a9c10ff7ac30001fe2ac00d62404d880675c00ecad580001fe694c000c0e105e4907ff6ae006d2fe00039683174201ff9b00f83f800fba41883490f979ce0000ff1d3001b9428bca98fffff9385194301fe909c000ffeb30628ca43c,0xfddf007ff9c039054185921d1c03417d4b8000007c605d600001cb920b1a00c13b8001bb043c00003fdd601bac10a4900fffc1f98001b3c28cb100ff9ec01fe5e5c000d94d051d807f9ec03fddf006a0c826e043fdb4b800199600c67007dcd90659507fffc52300060a84312a03fffcf806920a2c8e03f1a860003fff4ed8000d61c86558069700ffeedc00e0dd45a6007fdc600ffa1600660c828ca43c,0xffffc09d458a407cc96380001fe2f5600039870148501fe086003b9b0018177ff0000033504145031ff47e003fdb3801c04909ac80fffff5604145321f1f3001fe0860038974174501cf600d08d1b000007f3e78001c02a0c1200ffe05600302ae258000006904a290e43fff92600664ac2412a3ffffc0a546194c7fc2c03fc24fbc00006e7242cb043f91b000ffee64a2c5283c,0x7ffff2a6824a8631]]) (by decide +kernel)

private def q120 : List Packet := ([0x46540210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v120 : Ready 3 q120 := playPackets_sound (bs := [[0x7f29c00fff0e482a920311c019a8c7670000003fed3801ba918b2290ffff968c0037283129801e0c038ae3b800006cef80034c55fbc000001b142082118ef1801d957e0000ffd3806a72828e0637eb001e071ae00000d57801fef0036385154301fea5f800320c01e95f8000c161040c907fc7b003fded9c0006d1242eb203fc11c007f83658000cdd585d8947c2b6c0007ff2504184931ffa3e003e883803000000d9d4c4d1c87da74cc00007e318aac0000072e4a2b2463c,0x7fd7803ffcc128c2918ff73130001f0cde600007d1cd460a507ffffc8120bc200d2e01d4cf0003ffca390c1480f8bef0003e75f000fa43a8c9828e0b006eedfd800003e41803f08a62d2a03fc17007ffec037206169321ff05dc000ffa518006ea062b0c03fc13c007bb980037ab34b0000019c3a8bb4a0f7e01ffff8905194301ff3a430000fec24e0000c1148558087e78655800001be600e5a87cc000006ae682d0a43c,0x1c97e001f4b807e118850e007f0601fe97de0003960513754191d800da9d17c000007ff8062137901ffd703c0000ffb41256000006472c30e8a3ff8f007f8ec6000d6490415cc7f982bbe00000f9a3800fa4328b4a98d4fc007175e0003fdb7c006c4a62c8643fffecf8032843156321f61807fff2b082ae603e019eb7000000fff0f2a28ce03ffffc821065c807f93c78000ff15fae00006492a326e03c,0x7f9d6003ffa8420b2990f83de7c00003f492358000034582176401feb06003fc6c980018192082b18ffe13c00f2edc6c0000060d062e6043fd670068e3000fcb0067008304c63fc03e001ff6f60035763167901ffdf001ff1d803e6c0a3124037b806708e0003e46148bc000000de4906108c7edb007fd8c03e12ec30d2a35b8067ca780003ffa430007064a308043fe64d8001f1d3001860c0034803157821fe23803ed498003e4c8a2a6083c,0x7ece5f0000ffe4926306c4367806b3803ff903a8a1928fffac01fffb8032734153601f28c01b27003ffa0328b9a00ffffe87800c259465d947ecee001ffebf00648ec2a8403e7fc00dbb007feaa6000d5e10501c87ff4600d81801caf44bc0000036354148321f1c7c001ff3cef7c00000ce4944e4147fccc03fc6530006c8e6320e43ebce003ff94600d90145d2007dd2ac00062fe0036f806ed242a6e03c,0x3fb57001f51260007c22546248c7f925380001ffde0c858dc07facf18000ff50b001b94a0cb398fffb13000fdc300066c4a26ce03e7b00ffe357000d0e14661947ffff98230c8320fffff2645186501ffffec8e426ce03fdaa38001ffd4dc000da1d440d887ffea16003f2a8628d003656007fffe51d45d4c87f9ae00ff3938006a46c2ace83c,0x7ef700fe6b6cb0000039274169721f456007ffea0c630ea03c5c01d0c8b3000003ff82498b9280fd3c006f912d3000000ff34c01aa318a1a80fffff9073169521fffff2ec42a6e03fefb4c0007dee160001f8405148031f9c03ef67fc0000ff4477f00001a982098310ffe22c00f2f58001c92a0b9180fccc03ffe130034865165341fffe599e0000c11d44a1d07f97b003fe6b70006ec6a312083c,0x1cf601ffd4601c3820aa380fd1e00d57007ff9745163901ff3418003936006389ea7000000e5d945c1947aa98003f11bc0001ffc8118590947c45801fec5803eb0082a4c03feef8003ef2a0b60000038425153741b4f003fff9654160541ffffa1f001c901883c10ffc1807ffb1f00033295157631ffff5e3001a43b0ac310ff1cc01ffd194c415c87fffc34c00668e0326403c,0xf36007df1d600003ffac118bca00ffffbfc037205173801fffbc00ff6aa6000684ca20ea83e0b803ff9ae00d4d906100c7ffff98c007284c2b2e43fd002e0001f07b8007d66105a1cc7f901a6c00003446007f84c20a9300ff2c0c001fe3b8037645173421fecf803fe0470006e46a20f283e12c00fff3300dd8944dd087fff267000d201c649407fa5bdc0003fd27006684a286a03c,0x3f85e007f8c70037465169501fffe2e00f983a893820fffbe180036da6b800006124a2a6c03ff1638001ff65380037084175601f42f8007f983003ef28026c80343c018eef316000000ffea7282e1063fd81801ffe4118409947fe9b800ffc5c019b928c9828ef1801b1f003ff94ba092820fffe6e078e000001a8490ba190ffa3807ff3254158041ffb6f000ff3d8066f0820d263c,0x2db00747318e000003e9cf000d009860d407f63e60001f0550a30000019c128bca18ff3fe007fe8bb00033974180431d79800e6f007ff7485120531ffd43000ffec4a030a4035]]) (by decide +kernel)

private def q121 : List Packet := ([0x46001210,0x46101210,0x46201210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v121 : Ready 3 q121 := playPackets_sound (bs := [[0x1ff5c03e81803f124a2d1263eddc001cafb0003ffb9920ba310fffff5026183241b03800c5e3f0c000007fc3f0035892145021ffffe604a26f203fc98160001ff0b7c000d2158651c07fa8fc003ff82118b1480ffb7807d28f1d30000006e72a2a7043ffffb9c00c9d905d9487d8b007cee58d80000183aa0ac9a0ff137001f305c001f6745157941fe04c00c81801fe6b082f1203c,0x3f3ae007fa5c030792194021fd90f80007cb47c000690e42c8e03ffffe490c5d9407f7d6001fef9803b180708ea290643fe4438001fe6dd80039352182601ffc0f801c92e780000d94105218c76d80352c018c6c003a160070ca832a063ff743ec00007fe2dfc00038653162801b57003fff0a4c0019b928a2b98e6b0065e570000fb0c03f08ca312c83fffe0dc00e1a504e1507fa7658000ffe690426e803c],[0x1f9ab0c0003edf3000f90230c8210ffdac003fff7825120841ffc6b8003fe5db000648ac240ea393b001be3803c000003ffa9a1093a00ffc5c01fff7980033085176421ffef6c000ff128b0001a11a8bab10ff445e0007fb00ff6534150321f033ba5c000001ffe024c50dc87ff88e00776e0030632176901f2760076f00e2ce001ca1b0b4010ff95800ff836007e0a405a4807fcae00ff2fd8007264c26c803c,0x272c0067f57c0000f84d6000da4944d1c07fc804c0003ffbcb10b3980ff46f30001ffc9d9461d0c76f78003ad0f0001882c0030a5800664ca300c63fc674c0007fdd26000d025c4d1407c5b007c27d8001c4b20bc120ff1790c0001febc01f8036182701feb6600337260007084a2f2c43b16007e5803fde780192c80a1c00ff1d8c001fecc4c000d80905e0c87fdb600c79e0019a92bc000030743129501fee7c00ffeca68291243c],[0x7fc6ae00180f6e8c0000039764197021fe95803f42c00fc4928b4120ff04c01ff9300dd08c48dc07ccf28b800001fc0f5bc00001c2ca0c4a90ff4d58007d176380001c31a090218f947003ffce7c0039682174201fffd064980000c1a4c4d5887cbd801ffd18300060e482a6803e9be003ffe95f8000e0c08522407fa6bb8000fbdc03db6006a40c2a5063fc1098001ff44df0000e5014559cc7fd34e000f8cbb0003eec842c4e03c,0x1fffe2c582c000006c60e292ca3ecb26f180000036d9800764b000c190c514087fcee00c1b801d2d800c0990425487fffe570060d26284c03fed6003ff029c3000006c6482c5063fca901c00000cebe0019c138c00003670313490187600eb90580001f670f0001c2298c3190ffe13c00d006c000612e4268c03fcfbc007f0bc0072e4c308ca3fff1e00fb192881b10fff86c001ffde490614107fffef3c006ec4a30d203c]]) (by decide +kernel)

private def q122 : List Packet := ([0x46501210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v122 : Ready 3 q122 := playPackets_sound (bs := [[0xfc64b9b000007ff2745195021a4f003ee8880c000001f96f3bee0000006d28630c4632798006447f3e000003fcf00fca318bb490ffffd2c032964175421fffc0f003e6a482d2643fcd78dc00007d2f6001ba1b0a2918ca3801e1ebce00000e7980192781ec0000032536164831f06e007d10c007c69600039425147321c1dc003eda8978000007f9a600d50085a5007f80f003fdaf600194ab0b8328ffff7e01f8043179321fe64b8003fd103000669242a0e43c,0x36cc003a4071c00001ffd9d08659007fb1f003ffb00cee7f000070ec6308063feb1b0007f94f800c19d4499147ffffb1aa0ac1a0ff7bc5c0001ffc99d061cc06abc00c9978001ffd81c840d487d6ec60001f19c01b01a883418ffffed801f0654182901fff9aa7b80000dcc984210c7c0f801cae00ffe408a2a8463f2ed0f00000ff7c00634d2f00000de6004e1007fe6c03fc5db0006612832e803c,0x3fffd5cc003573214890186e98000c92c007ff0426124531fe9700ffe40682e0c43fff541c001f9845198041fe38b000ff67c01ab390bc810fa8b800fdb600db6e00184490b4190fb586000feb80189f0037864167501ccc03ea300ffaf806912a270e43feef007f7e01f0794102631935800c97007ff0345167531fd3807ffece062e9243f06c00fdfbc003cb94de0000060ae62e7043c,0x7fffe6b20306803fe65e001feebb000c9cd0594107f83353e00000fd8c03f3060272403fc95c007ff0634198701ff7807a7dc000ff5178007008a2cf003f5a868e000003fe65801ac230c9328facb003fff5846149831ff6ac5c0000ff4be006f00a2f0483ffffd4a004d4807ff6560064fb000cc19049cd0643d8003de65c0001feccf80033285150621ffd09d80003fde130007064a20e683c,0x7f455e0003ffc4b20b2400f67007feaa6070000038562174901ff32f8003ffacc10a1c00fffff2583145601f30c9d800007fc1600dd1405d0c07feef2f00003ff99480bca00f5b007fff4b00c95d85194071ecc000c1bad600001feceb000d5cc84e5007fa4fe000fcbb800fbc1a8c1200fd7c03ff61e001c82a0b4490ffd3807fca70037036132851fe9700ff10e0060e4830e803c,0x9fe00686f70000fa2648c000039382139801fe1d803eadd8003e9204286c03ff17007ff7036176251fe6b803d9c01e220580000c25d44e18860b803fffd878006e86c28ac43fe700fff24c00dc9146014c7fb84c003fd919300006c92a2e1043edf87cf000000ff2298006ca6832a603ffffca55860c147ff3b003fc55801aba18bb180ffe7e007f96cb8000e558c49cc0732c00fa41f80001f3f5a60000604a628ec03c,0x388e00ff9060063be0033946147951f0a68f78000007f0d4f0000612a62f0643fd65801f5cf001f0923104321f377c001de3003fc7cc006f2a632e403ffffd00c85c9007fad56000ffeb80700c82c5203ec5803f35803fd5e1049d407c41dcb000007ff5c038034136501fa5807ff2bc01a1928c2018f902fc0003fd278019b2909ca80ffca6c001fe2d8030685149651ffffea900270803c,0x7fffe7208292643fca9ff80001fe3af000c150c5e1487f994e000ffec0a42d2803fe4d8018c0c003e084c26eca3fe14ad80001f197600076ad80035630139201ff08c00ff18e006f00c330043ffff89c00c194858d406056003ffbcf800e1e5441c907ffff904a8c3018ffa6a180007fd0b300035937132451ffa318003ffca298aa190fd6a2b00003fedaeb000070ec62eb243c,0xfa09c1e000003ffc9830b3a98fa31800ffefdd80039740158201f67807fff2a84250803ffd7c03dcc01b9c30c1bb0f983003ffabb189c200f9ec038138007dd18018e518000d8e104a18c7f98cc003fdcce001814b0c3a30ff0b3001fecd3000e61085e4c07f81300362c01f981b000038634165921fe671f7c00000ffadd6000670482b0043a64c001d15357800000fff4b800728ca2c4803fc63801f566767800000712ca2eb243c,0x7fd286001d43c0036275149351f6ec01fed96003eace420ac43e6af000fccbc0034863143801f61807ffcb00b800000e094c65d087fb3c03fd43006c904246803fedafe00003fe7b60019bb20b1820fb6ba4f000003de6007d660037365126901ffade003ffc4a18c2190ff0512c0001fe9f5e00039752172301fcbec001ffc9cd4525887ffe13270000cde084a0c07ffe93803e0d0a30ea63c,0x1ff5c180071cfb18000035260125301ffffe8e4a30ca032]]) (by decide +kernel)

private def q123 : List Packet := ([0x46011210,0x46111210,0x46211210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v123 : Ready 3 q123 := playPackets_sound (bs := [[0xfd55c83000007f9205b000037063180421ffea8b4b000006652a20e863e42160003e58c00f833a8cc128fffff6874174321f8d807c6c00ff6ce006f28a30ca03fff6fe00672a430ac03ff700e7000007ff3645198251ffff5986109431f600e0007c83007e519458d407fffcfa3000720ca2e6403fecde001ffc0616000034953136421ff4b00ffe0f06212a63c,0xfc130079b00cf4b60001ba918ab480ff72dc001ffe5cd8611c8668e003ffa57800e615851cc87ffe63c70000de19460dc064ec00f4e35c00007fb0c038592153701ffbf00ff8c18006b2c42aec43fdc9c007f0fb00066f2430a603e84e003fff5264170231f85807f94600f81428b4a80fef5767000003ff92ca0c2180ffe7807de11c0006472a28b003f636e4c00000ffee6842cf003c],[0x1ffff82b909a290ffff81f0030245187641ffff8024156921fadc01fdce0064690c0000c158c65e087d4270007ffe10c82f2c43fc51e0019c30031919ee000007040c2d08a3265c0018f3f8000ff19c01c9ba8a9c80fffff0456123541ff2300ffe0468330e03e8bd8003ffa12b09aa00ffba69600007fdb600d81c85cd407db3801ff35803f270c304c03c,0x1faa3003ffa1ba8a49a8ffd63001ffc118c661c07fa17003ffab018c9a00fffff2934164901f43fd7800007ca2df80001b03a8a3c80ff7f807e5670007052a28c60306e007ff2d0e0007c99505ca0064a7000e2413a7000000683803b1560007128c328c43fffecf00d4900558807d4601fffaba18abc10ffcf8061d8031bcec0001c2b18a9318d15801b053ec00003fcef006f2a820c843c],[0xef058003ff170068f262e0c63ec13000ffefd60034895192751fa3800e3b007fbeac0030594175401ddc0310430001ffe09505cc907f828c003ffa04a89b928fb27003f06f000d9e01c2280b3980d2e01fa0f5c00003ffc8430b8128fffff9062143601ffddf000ff03e00728a4265003fd2f801ff7700d02144e4947ffa5807f91830811a8dc70075a89f00000ffe8f062b0603c,0x4fb800da17b7c00000624f000c9ac00610e830ea03e12c00ff06f6000720a8205063e886003fff2485183501fe9c003ef78007f8b5f00034580129401f67807ffec64a24ce6300b001fe81803f24ac2f1243ffd0b003a8bbe00007240a264803fcae6001f8d807e4dd4615c87fa4e00ffe6d2828a603ecf00fb670032ecc001841a0a0410ff9f003fff2603179321ffd6e01fef2c82d2a83c]]) (by decide +kernel)

private def q124 : List Packet := ([0x46511210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v124 : Ready 3 q124 := playPackets_sound (bs := [[0xeb8069356818000003ffa83a0bab18ff6938007f9f5800d5a504a5c07e7db1f000007f99b0030324165821ff3d803ffba83094c00fd10160000ffed20830e86335300187d6000ffeb0482d0e43fddc00fffbf00e41d44c2487fede0dc00003ffcaa309c010ff703c001fe3c01f9453179801fe2d730000fd8c03f0d28250c03fc629c0007fdd0300036295182341fe298180003ff580c0006f26a2604a3c,0x130f0007a1f2b00000ffe640820f263ffffe0914615c87fbe7003fc9de60001ca11884190ff3c0375807ff9624174631ffffe0d062d0e63f73803e70bc000c19504e1407d97047f0000007d72f0007c9e18525d87fc56c003ffca118abc00fffff9683185201f773001ffc763c0006c60a2af063f968dad8000003ffae0181ba0b9318de6e0018449e0000ffea60424b003c,0xfd30c0078ee003dd2db800007304c2eb263fffe78068c6a2d0603f72b06f000000ffe68ec208ac340a600067b270000fb0b490300000037495125831ffffe70482f2a03ffc6c03a031d800006870a28c043ffa3c007ff8935135721feaec00ffe46ea2aec83ffffce0106258c7f35c007ff3df800724ea206e43fc90b0006a300ff4260137201fffff27082ce403c,0xebede0003ffacb20a4c00fffff0286149301ffffe684c2ec863fff7a4317000001c31289aba0fffd2e01f3475178601ff69c00ffa8980072eca28d243e1a91f00000fff290a30c483fce1801ff6fc00e4dc8411487fddc035ec01aaf0038023186521fedbbe0003fc36003eb2c82f2603fdd5801ffde594520c87dce5c0007ff6daf60000712ca284a63c,0xfff2318007e520c4e1807fabb003ea2580039685179051ffff18cf8000690e42ce403ffffd948c41d887fc9978000ffea4e0330a03e963c000ffe018007ce114611807fefcc003fe6b006e508320a434b807ffeff980039704189031ffe93000d4601fe4d08290643ffffd50d84c098747803136e0007ff3426150741ffffee46828f003c,0x72bd30001ffcd64861c087fabb003fa700fa4928ba480ccb007dc7000fff26c82ace63d6c01d6600ffe0e46270403fcd598001ffe4d804dd007a9803f6fe000713b000e3b40c00006126a28a403fdeb8380001f42e006bb00c120c5a1087fc3f003fdf49460000182c90c3010fffff3f0037384186241ffffd90c001c3b189a400f82e6000ff307c001f4862146901da70030b9336000007edd961c00000646e8246a83c,0x3fffadc032635152341fffe014e0000d9e4c5a40c7c470079f00fa8c032fc01bc480b9900ff9f7001fe24f000d1e4c5a48c7fd1e00c93801f8e1fc000037492186501fffff0ae62a6803f7d9e0003ff81c909b390ff18e007f898e000d91d44a5946df00dfe3dc00006bb00d432980001c0490ab400ff7fccdc00001fe2f5600039823139601ffffe65202f0c03337001c8ef8000ff5c03ef208307243c,0x1fce8e000fffd8070c0832704357b0018dfd980000ffe512830a64379f001807233000003fe23801b92a0b2280cf601b2c78000ffc7c01b182891a80fffff4270185201fffeaf003e900a28c0a3eb807405db5c000000ffe52c6327043247001fffc9400c1a80f989800fff68e0034270172501ff8f803e633000f91ab0a4928ffed3c00d9726c000070ec6210e43fffec46a2aec83c,0x1ffb18075cc00d94106018c7feff300038d807fac3a0bac00ffbcb001d6600ff2046185741ffd2e01a5c037390127301fdac003053fef80000066a8c000f2095c0000700a6308e03ef92abd8000003e58c00e540c50a407f2afb600001ff6f00cc148619007ffffc81a89b400fd403300003eede003f3068306043ff96600fcb9a892b00ff3458007cf601f5034134601ff01803fd114c0006e60828d003c,0x3d3f800ff57b00193c00a9180fffff8634175301ffff42e00670ea210843ffffd41905e1087fffe8f006a8c628064362bc001b3ff0003ef435b980000039504102931fe6e22e00003fce036e30000006e10828ec439ed8006cf00ff72e006e92c2d0603f0bc00fa6c007fbff7b80000cd09c520947ffce3001e0c038423164921ffd2a60003fe86003e8a062c0643f71803ff1651f0000060ac82b3063c,0x7fcf601fe0e68260e43ec9c00fe04c003ec4ea2a48032]]) (by decide +kernel)

private def q125 : List Packet := ([0x46021210,0x46121210,0x46221210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v125 : Ready 3 q125 := playPackets_sound (bs := [[0x3f3a0ac0001fe343f0000c1d9451e087a3e0032a0f80007ff0346160931fea5803ff9cba8a4b10ff94e007ff3804173801fe782e0003ffc492894a80fb3ac003de6006d27600034602156701fffff0ec8292a03febf007d9e85c0000649002ae803fffe878038964145301ffff0ec019b010bb400fffff9472128401fe79bf0000ff63db800066b28330c83c,0x74de000f716001ffd01cc55d007fd9b003fca878001cac209bc80ff105e0007fcae00e5cc85a5c07ffff9b4109c100fffffc600cc098418907fd9b003fc9f70006870a32ae03f62c00fff9b00e181c64c1c7fffd0f006a10c2e1063ff4b801ffe700da094619007e6601ccb003ff9c128c2818ffe73fde000033906127631ffcdb000cc1801fee60a2c7203c],[0x1ff24c003f0e23800038345153901ffd13f0007ce4b800036834195631f5038cc00001fffb3300001c4930b8128ff61807c82c00610ac2a48c3ffff4b00d9d1455c807f9d7003ecdf000f91c20c4b20fffff5764124301ffffe84ac281043f052780003fdece0019ca80c9a80ff0960079e580038103800066cea2e0483ff58c007dc7007cf00e480c4a5807f9f4dc0003fe5700610e428f003c,0xfca9801c57003af989e00000700ea2086a3b6f001fff9382092c80e2fb80019a3800ffe6c4820ac63b4e007333000cafc007e4a1800036280178201fee00e531cb000007ff9326174301fe77bf60000328e006e83000da51451e007ffff90430c1028ffe0f001ffa0380039304189501983003d0560007e9601a0e00e59d44dc947c4b86b800001f036380006a6c02ea403ff7e01f5418007d8c90625807f95e00fff0ce82cf203c],[0x1ffffbc9a8b9320ff6f807cfa6e0001cb410b3c80ff797001ffc0d1465cc86c9c00d250de00001fec300ce58051cc0687803fff2ab001c01b8a9180ff99807ff4035139801fa3c01ffd0f00650ac20ea63ffe0c03fc1c94625907d58060001f247001f0634149201fe7bf30000fbdc03823001c81a0ca810fffff9246168031ffef00ff8d180066e8c2d0483c,0x6bc01cafc07800000fb69e28e000000ce2505a0087d01b0006a16003e5780325c018239094980d09801c8c03f180180003924315782182e00d34f0007ff3065160721ffffe8ca42e8603ffbbe00c2a9eb0000072eca2a8c43ffff0aa70000cc108558c07ffffb41a09a400ffd28006000007fb0c036074149731fee978003fcef007126a312603ff28e001fe5e180038293195231ffffeb2e832f003c]]) (by decide +kernel)

private def q126 : List Packet := ([0x46521210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v126 : Ready 3 q126 := playPackets_sound (bs := [[0xebadbff000000ff9180730c42a6c43e5ec00cd3007f8370033792127601ffd07007fbc498cc398ff75bc00191d800c19801bb418c2980fe6c0304c01ffe14d05a248654c00c6c2c0007fb05e000ca4145080c7ff2e00fffed60006d2e828c063fc2ec007fbac038902185601ff2300ff52c019a390b4100fffff6835139621f9b18007ff893c001a3038cab80ff593c001f7ff80072700308603c,0x24ce0019d0bc0003e89cf800038635127931f576007ff443001b4118b4210ffe6460007f810c0030675136501c8c032bbce3000001fe4c8a2804a3ffb930007ec601dbc038235170941fe3cf000ff2cc0193b28a4380feef18000f90600fab010aa380c276001ff9ecbf8000037496169701fceb001fd46007e25906240c7e226d80001f0a4c001cac18b9a80ff0e35700001f0b18007d80d05960c7face00ffe6a4c2a0863c,0x385b003fff7902157801ff9f00ffe8b0426b203f29870000ffe8b726000036024145701fe250c000fff30ea28c063e0ed30000df56001fe551a73000000e188c541087ffffd93e000183928b9418fba2a59e000000ef16001a64b8000de10850e006bce00373e007f871b00032740136201fffe2980003e629e0003e046a2f2603fd27801ffcd1c051c807fffdd894481907ffe6bfe0003f0a682f0a43c,0x1ef00e1a58c00007db961ab0000006f2a82ac043ff4e01fed9c00c158c4e1007fa7578000f81cc003ef12c286ec3fe527980001fef40fc0000c95d85c19462ac00e9a6b00007ff396514025182e00eb80e0001f53ba0c00001a11a884a18ffd47e0007e6f007e0d50560d07f9ab003ff5b00605082528632d180071b8abc00000fffd8072e082f2c03f52093800003ff81ba8bc298ff52c01f6bc01f0845146901ffffe50a024e603c,0x217801d79ad600000ffef2462ea8039bc01bac0343c0192f800e5c9050d407c17007d9e01fa04e0000e10946498c7e3371e00001b0300333be3c00001bb210c2300fffff6825198401f74e0c0001c4e00fbc8c0006c0ea330a83fed11c0007e8f007e1c08651807ff476c001b1f52600000d5e4c6108c7ffffb1398cac00ff7ae980007fe47260000ce548552407f6b000c8dcd7000007f4e01f7532126901fd6380075cc00c07c00608ca2126a3c,0x1f843c003fd7de001c1328b2290fffeacb0007e0c104dd807fe3b800f7e0184651c000038375138241fbb80791b000d93e001c1a00ca980cc7801fffaca1094a00ffffca66000c99504e1886a300fff1af27980000037305158731fe16c00fc93003f308a326c83ec2fc600003fd700e5c14495007f82e00ff3e2c001c1ba890298ff6758007e9601f7023183201ffff7f8060b0826c483c,0x1fb99800fa9600fe1b00070c0e240c63ffaccc0007fe5578000d0dc84e1807f9e3800fcde00fa4b109b210ff82b60007f95e00d8d504c9807ffe85bc000c8e144d1807e80c007fff26c0284603ffffd8a14564c07fe4c0388e007fab210ab190ffdf807fe7c035694139641fe21fc000ffe6cea28ea03e7b00ff19c01f6754182301c38c003634c001f0a58006e0c6292463c,0xe2ec00ff6180680ea2c1083fd99801ffc16085d9407f9f7800ff5d80724ac2cea83fff2cc01ac830a9b80fffd0adb00007308a290403f37803fff3982197521ffff2617e000065268312063f7700ffe5ec00dd140650c06a01800367b0600007fda70035726183601ff606003f25a2b60000039284176421ffff20f001c4ba0c3b00ec601cb7003fee300650e62f3043c,0x7e539e0003fd927000712a62c0643e307bfc00000f983003e70ae2ae8c395bc001923f0003fc9e160001a3a98baa18fffc01800384f457000001813a0c3290ffff4e00362e70001cbb109ba80ff0e80e00000ffe68ac2708a3feb5e001f7f80617e0030982135421fed6007ff3095165921abec003d70b9e000007ff0365146931fe88c00ffe10c828b243ffffe1cd8425507fffc19c006b2082c1243c,0xfc91c006c818003e6a8c26ae43fc3b007fbae38000c9900650c07fb0c0371fc001887f00037286145231ff8b803ff4e0183128c3a98ff4ebc001a53003f20a62a8c03fffee2580037952165801ffff8ae006c8462f2a43fcfc00f3e01f0b18007d9d08509406a300d5359600001cd600f617b0000648c02a8603ffffe25184e0947f88a70003fd8b006c68432d003ff9d801f135176000006d120330e03c,0xffff5ff000de5585cd887fffd7b00704ea2eb2632]]) (by decide +kernel)

private def q127 : List Packet := ([0x46041210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v127 : Ready 3 q127 := playPackets_sound (bs := [[0x1f8aa70003ff9e01a1cb0903a8ff3cb580007ff2674159621ffd1803fff5de0001b14a0c3980fd6600fffe40d46018c7fcb7003e6a6003f00ca30e063f5cc00ffff2d5c0000cdd0858a407ff17f001bbb5380000e16505d0c87fffe46019b2a0ca400ffff8d66000e10d8618107cc8fdeb0000007f8bf800e18084e100623803ffbec0001ff581cc0000cde40499407fffc8b3c00070ce832ec03c,0x77a5c00199600f8cf38c000006920a2e0683f50cf37000000fab5800c1e1051a007fffcf00f9a4a8a4b00ff6f806d960036d08bb0000018432883298ff5348e00000fa0998000d24d459d487e285180001f8718007dcd4849e007ffffa9218abc90ff184c001ff308e00039826195801ff7a9c000fcb5800fa9a30b2398fffff7654182341fce330b000001f623001f3942173201ffffe780668ea2e4803c,0x1fa356000fd10c003f246a210643463001f85806fc2acc00000e25145d24c7ffffc1938c4a18fc8c03ff85d800e5d945581068ac00e9cecc00007fb3c007dcd5058d087fffd700fb3c28bca10ffffbfc032673178521fa3807fff04ac260483e28f000f9c3003f00ac2e6a03ff79801ffce54859d007d43f9c00007fb3938000c10d8661907f8b600ffef2c6324803c,0x7f4700fc0600d49c006072c208e4396e0061b7580003b47c001aa76c00036594153701ff8478003fdd8905c090769c00c75b0007ff5796135241fffff5180072a642eb003fc2d801ffe4810515c07ffffb9a90ca980ffc6d8c00003f0b00d5c906024c7fdbf003fc82c0068a6c24a803f6b19600003ffcf000dce0049d407fa3d800ffb26000dd5885e0806f76003066007f88ac00390600664ea2c0483c,0x1fbd600f8e600de7e001ba818ac980ff04c01ffa700dda544e4947fe592c0003f0558003f26c830ea43fdf7cc0007f857e000d18c8525c06eb00fffdc7000dd24c656007d7e47b000007ff9730195201ffa5c00ffe904a30ea03ea01800342e006dac263000000da6145da147c4570007ff4983190731f248b800066db000c7637f0000060e6a213083ffffb98038304147831fffd2c03ee5202e7003c,0x7e1d23b00000ffc2600724c62c90031]]) (by decide +kernel)

private def q128 : List Packet := ([0x46141210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v128 : Ready 3 q128 := playPackets_sound (bs := [[0x3f49c01ffe1094659407fc460f80000ffbc03e92ca2f28030f38006eafa6b8000003f47fc000d194c424c87ffff98490ba190ffa58060b80339830001c9230c0498ffff84b289cb20fdb600fffbac1e000039075179831f0a7001fffc1a00ba980f97aa6d70000003e0fe0030493178521ff368c000d07007fb8498c1810e0b007fffdc1144d2086df00c248f3d8000001f006e000704a6328063c,0xfc93801faf807dc114425c87d2b007f9470039864198231ffd1b006509a700000d2614649d47ffffba4989cb80d93801aa928600000ffe49202d0e03fffa70036c7fc0001bc9a8a2c98fb3c03fff3472192801f6ec01fffc3a00ac100ff440f0001f93ac001f2485182531fffb4be1c000038065197501feb81e00007ff0674198041f1c1c001ffeaef00065206328043c,0x1ffffac310aa180fde3003ff96fc0039846189621ff85b000ff0c130001c23b0a4300fe2e00fffd4d90619007d64d8001b5e00ff5624153241ffff0a5ac0001cb3a0ca990ff2bf001fe63c00e5e10591407fbb36000ffe70a8308a03ea300fff5b8030245156941ff89c00ffe0a482a4c03fd0fb8001fe3a60037985165041ff120c000ffd3806684e3092c3c,0x7ffb00fff064a2e5283ffdb801fafc01f0483183921de5800fffe09d4656087feed800fff120e306083fff1dc01f3240194301feb0fbf3000000ff866f00003ef0a6312043fc25801ffcd418652007ffffc21b082b98c25801f90e3c000035460061460038496170241febb00ffe5286329003f4e0063edbd7000000fc6fbc00035362196801fe5f803e09803f2ec826c483c,0x3a8db0003e544c000e581465c807ffae001fe6e4c000fb4120a1318facc7e0000ca3007c472df00000730c82d0043fd736001ff825c18000037054192041ffff7418006806a32ea83ffffd4c1860d007fffc8d4960000030892157821fffff7806a84c28e403ffffca59064a007fb8e6000ff5b4c001ab918c9b00fffdc01ffd700c8e145cc907fd43003e59803e486a2c0863c,0x44e00fffdbb007304832e0431]]) (by decide +kernel)

private def q129 : List Packet := ([0x46241210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v129 : Ready 3 q129 := playPackets_sound (bs := [[0x7e447000fadc03f0ec82d2603afc01d440e3800000ffe508c2a9243fd136001ffda40c659c87f89570003fcb586000184920ac900f3e01e8f8f3000003fd2f801b4aa0a3290ffe295e00007ff4735120841ff137000ff73c019cb10a1c80fbbe4f2f0000003fe53801b4398c2b80fffff6054153721ff5296000391806a9ebb00000d9cd051a4c7ffff923a881a10f8ab003e1d80376560006472824ca63c,0x7f23ac000ff89b800707282e9203ffae01ff7960034832132801aec0303a80b000001ffd4e404a1807fc5b800ffae38007012a24e063ffffe5c0c5c0c87ffff0601c83a0a4b00ffffc0ef8000d900c551887ffffb9328bac90fff3c003e4ec00ff7680146501ffffeae0c268ca3ffd4cc0007fbe6b00038936183751fe8bb1c0000ff7c98006a4c6270e03c,0x3ffff0452124601ffe23801abb0037536104351fff9ff00337f4c0001c3920c0490ff1dc01ffe1c9464d487f966c003eed7d6000030964134921fffff2b0032ca03f4b00ff89c01f9082125901fe5d0380003fd2b006eca62e0a4328c01ffff2765154721fffb3c03e48ec2e7003a2f80067ef8003e4b2cc7000000de24c411487f8cdc003f01803f2b00290e03c,0x3ffff3e7e0000194b00ab100ff18e007ffec035346137951ff372ec0000ff14ef00019aa10c3990ff34fc001ffea45b00000e61144e1c87e2cb0e00001f2ef001f4923194521ff7cf63800003eff00c45801c8210a2900c36980018bb003fe77006b0c82ae40351807ff85e00712c02e8603fc07e001d5600ff4735124831ffff0fce5800006b2e82a0483ffffd4d0865d407ff00f0003fe0b0064a682c9263c,0x1f9f45c0003ff9a2b0ab3a0ffa99e0007ff59800d14d84d4907ffffa2c10ab400ffe87dc000d11ba8c0000070a4c2a4e83fc2d801ffca4dc515d87ce1801ffd1c08508c07fbe4c003fcd70069204272043977001f4600cd9e001ca313e00000cd508609c07fff870003858065acd6000037052197201ffffee0c82f3003ee74aa3000000fff2f042ec803fff69f800730e4270a03c,0x3f907001fff5e860000070ae42506031]]) (by decide +kernel)

private def q130 : List Packet := ([0x46441210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v130 : Ready 3 q130 := playPackets_sound (bs := [[0x3ffc5303000068ea428a603e83803fff8946147231fe33803e37d5f00000d60984e0807fffe9c30006f28a32e0a3d4c0181efb7800000d3dc007dd0d8420947fbeb3ef000003fd5398001abc1883b18f85e0300003fce06001c12a0bb400fd6ac003ffca300ac900ffffd3d800d6480514807ffffab180ab900ff6ec01ffe5894424d07c338e3c0000076300ef2c006900c250803c,0x77e18007ff3294135401fe77803ffb2990ab380ffe7807d72c007e6108592007ffffa3390c2a00f3e6001fde1700003ffa4a98b3a00ff2798007ff4025182741fff9c3300033825138621fb7b001fea300cdc18418d47fffca9801b81289c3a0ffff88700066ac0330a03fdc9801b57c003185be00007304c20ec63ff2b79e000003ff8f006528e28ce63c,0x7fffe652a2c40a3fff4a2b800070e4a30ec03ec300ffe9be0037865149601ff20a4f6000003febe01b04a084310f94abb00003ff90228c3480ffedc3000f23bf56000001ba82092418fffff4672149321ff73803afc019d95c00038275137401f3e1f80007358038952700001a4918abc80ff64580077c980038b6580006ce6a2f2603fdee01f8ae007de61041d887ebf0067b3000ffe7806812a2d0483c,0x3ffae007fb7c034032167501f39f8007c0678001c39b0b14a8ffdb0031df0018930036532135601f43c01fffa22c00072c8032e603265c001b7e627000003f8b803f0d202a4803f78c00ff7f807738032735170251ff9d6003fd0b70006086a2f2463ffa4e00d0300668042a6803ff80fc0007d57007c8e005d9407c82c007ffcd7001c9920ac398ff6df001feb80660580034953140921d9b0037468f7c000001f1f0196000006cf2832ac43c,0x7e3c01ffd8601bb228b4010cd5801d118c0003ff849a8a3c00ffe64cc000e137f00006872a2a8043fe55801ffd19d4625807ffffa30068ca42ac403eac1ae00003bd18007adabfe0000033962193021ec3003f3b8036818c000193a80a3100ff77c01ffd8e5061e487ffffab480ac980fffff1e00e1c9449d807da1df9c000007fa8c032945145601f85e007fe0c03eea6028a403c,0xfea512c00000ffea4082a8c031]]) (by decide +kernel)

private def q131 : List Packet := ([0x46541210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v131 : Ready 3 q131 := playPackets_sound (bs := [[0x1fbb2b600001fec9c00d19cc64d887cb3007ffe2e00730e02f2a03ffffe1d8c60d007ffffb8118a0190fffc5667b0000068a0e32e8a3f3e190c00000fff600fa499094a80fffee3007d194060d007ffe94c00fc14b0cb280ffffe7c030975134801b29800d79dfe00001f1a1800664c024c803e7dc14f000000cbf0073300cc950650c87fae403800001f2dc180006c06a24c803c,0x3c6c036034f00001e8600fb0c036824193821febf4b80003fee038001942989ba90fb3e00fff358039532135401ff5b803e81803e720e321063ff8f007ff0435173501fe1fc00fff61c00181928c1298c8f30007b538003ffa30070e06269243ff87600fc3818cb180fc07800ffea9cbc0000c80d0659c07ff12c003edfc00fabc2084aa0ff2f6007fcfec0033274157201ff2a3000fe0c03e0ca82f1243c,0x23b6000e28c60001fc4e007d0a14581087ffe57803e124a270043fe9fc007f8a8e000c9014608147ffffba810a2810ff0c18007feab0037864180931fe58c00ff6f780060f2430e403fd1803e6980391806e40620f043f42c00ffc338007cc19064e007fffcc4c006690a32f003ff82e00f1f4f0000680462ec06333600637cc000f73007fd8036704148521ff4a3000ffe46ca2e6a83c,0xe54e980003e57e0034976136501ffff0dac001ac918a3400f8afb0003e850c000ce4906408c7fff41cc000ca10c422487d198003feca70007048a2cae03fd9f007fbb9ac00035864168021feeb00ff66660006c0ea30ea63fdbe01fe3a5b800038093168231f0b67600007ec6b0007086a213083ff2601fd7580066d2830b263ffe883000318df00019b010b9c00ff92b60000ffee10a2ce4a3c,0x1e37e300007fcf600de090519c87ff35c01f2605153821f5cbab38000007fee0039b69b0000191ca083c18fb8d800ff3942189501feeeeac0000c93801800db80000c25d0581cc7fbdc03ff94c1894218ff9158007fe70d8000ca58c498c07c2a0e0001ffedc00e50c8659007fc9bf8000ffb93001933a8b2c90dc9801d862fcc000003ffc9ba083490ffed3c00ff6254158721f7b807ff58ce0006c68a2a6e03c,0x1ffffc4918b3a10ffc1807ff4732173501ca600c45801fff6580033705158601fc600f12aaf000007fb832894828fd77003ff93b20acb00fffff2593124701ffffecb062e9203f89f000fd8ef00034306135021abfc003709d8f8000007ff0782140521fe5ec00ff6ec01a2b98c2990fffff8453104521fe89b000ff5c03e112a2ac603c,0xfff28300007ff9711600000dc1945e4087ffffb1928904a0fb67003fff5304107531febef000ffa380680a426a403fc57f8001fe8a870000e619048d507fd636000ffead2624d203ffff018030573147301ffffbf780072e8c2e9203efc01d45e000dbb006c4295b000000e00d4624147f8ab0033d580070bdc5c00000e5cd0648107fb3e00ffea8e0292c03fffe68c02f0803c,0x1fffdfb801c83a8b4928c28c00744cb78000034f6e0006a18033260197401f559c700001f1dcfb00001b2c00a3980d6e0184fb0003ef6e03e0000039235183741fed76003ff9b3a8c9180fffff43061854218ff003ee57898000007ff3426126801fcf2b80007ff5326150231ffff05c01acc10b1280fffff2365145021fffba69d80000c215854a007c29d8001f523b80006cf0a2b2463c,0x7fffeeb08285003fc246001ff18ea300000d58d04d14065f8038506c0001ffd807c15cc5e1887ff5d360006a58032064104621fed9c00ffe526a2f0c03f9177f00000ff6e5e000606a430c643fffe020e0000706e42e6403fc67007e886001f4635153641fe6dd80035b807f92bb09cb80ffab9f80007ff6705173521ffe3601fafe000dc8145c9407fe9f003fc29c0066e4c3290a3c,0x3ffe97000fa3928a8210dcf8018d9d29c00000360780079055800032984190321f78d8007ff0482125601fb28ec00018136000c1fc006e92a2a4c83ec23bbe000003ffc360019042894aa0ff1478007ff5982153401ff29c00ffce30018349099300fba19d3000003f95426c00000e58d4594d07f929c003ffe170007040c3128a3ed46003ffa4dbc00039340189201bc37000319c4f00001fee7c00de1904e5887c82c0079b00c05b00070a6424c803c,0x16600fc90700007c1fc007d61084d9c07faef003fd11801984a899428fff3300d57cf000066048270e03062c0018ab1c0003f68330000cc9d04de007fcdc18000fff204c32ea835]]) (by decide +kernel)

private def q132 : List Packet := ([0x46002210,0x46102210,0x46202210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v132 : Ready 3 q132 := playPackets_sound (bs := [[0x7ffb93003076cc0001ca1b082c18ff7091b00001f4c3001f8603154201fffff086a2f0483febf006f700c1700730e82ac603fd724c0007ffd600e4a185cd087096003176b2d8000007d15801f2954186321fe84c00ff59f001c9230ca030ff7f807f8826000d4c0849e407ca55f00007dc9801f6842154601f576007ff5824162701fe07c00f84b003e8eca2e8a43f30830000ff19b800724c62f0803c,0x7ffa5c03fd80704c826c843fc456780001fe5ec00d65905580c7fcb87c0003ff994a0b82a0ffcf9800648f000c80109e00000184aa0c4810ff1fe007fea74e0000e0d90625507ffa3c01bafae0000d9e545420861cf000d2070007c63801f2504192701ffdb2e0003c26007f9283099428ff55c01f94c01f6083140721f40e007ffc1806e8a42f1203fc67007fba4e000d921464d507f870f6d800000ffe0d38000660ac2ae863c],[0x7fff8d807308a30e483f9f3000fffda150649407c9f4e0001ff124c0001a839082b10fffff0295153921fafb8007ffe5c01a3418ac900ff287001f49c01f2764127401ff9300ff4600f99430a4190ff8d807ff5206193841fe69803b7806538d8000390351496019f5800f839e000fae01cc03094828c45801aff0d0c000003fc99d0625487f9de00ff3c38006700a293003c,0xfcc1dc0007e57007e49d44824c7ffffb82a0a4310fbf00637eb36000003ffb9328b9c80f81750b00000347b001fc8c0030875169301f5ec01fee3803ef00a30a863ec6167980000038c3001eee7e0000e0c98659507fea600f885b1c000036935156431fe2b78003ff81b20aa410fffd3db0006526a2c1283e8bc00ffed78039034189241febc01ffcfac007250a24d263f05803fd5fb30000652ca2a6e83c],[0x7e7958003ed3f000fc82a099200ffe07b000f7f38001b1ca8b81a8fa176000fdc60380000c8e1050c807c63d8001f51806c300fc3128b1180fa63a4600000cbf0066aa0f180000034536109741ff15c00ffeeb0824e803ffff00f000cdc10550c87c45801fffbc928b8320ffeb700daa8b80001a430092980ffffe982c00038975164301f32c683000001ff6160037283105821fa3807d6edc0006ce842a6403c,0x3e5fa300003ffc483082ca0ffcc5c001fff0c00d41d05da0c7ffff9b4a8bb490ffacc01f846007c21d041d087d17801ffd2bc006c86a328403ffffd51d850c807f959c003ff84a98cab00fffff7804193401fff8b600f81228c1c90ffb9f0ec00001fe16c00ca50c615c87e1e2380001ffcd09840d4861f0c000e053000693803e872a2cae03c]]) (by decide +kernel)

private def q133 : List Packet := ([0x46502210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v133 : Ready 3 q133 := playPackets_sound (bs := [[0x714e000cf5421800001fef58038503187321f89c01fe75c00fa3400b2280ff4e83c0001ff945b800038405182051fffff0e6a30724328c01fff81c8c00036493156801ff3de003fd570072ae824e803e68b580003fd7601b1820ab980f8ee00ffe69f80033674189721f0938007c73007dd894580947f4e01fff9b828b0298fffff7523157601ff9bc00ffef2a428f203c,0xffffe14185d6007fa964170000007c43801f2483193401f46e007ff7bec001b1820a0190fff6b60007fc4dc0038950178201ffcf601d276000de59061cc86838031b970001ffd0994542107d06e001ffe19c0520807f8d89c0003fde0780019b2a0ba810fffff4072197401f38b8007ffe4d0a26c803fc6d70007ffbb800dc194660c075e600334be760000073c60031a6006ce6a2a8c03c,0xe6ac67800003ffbc228c82a0ffe5bbc000fa14a8c0128ffff9ebe000cd248519487fa66e000ff84380072ea6246a03e2ed5c0000ffe104c32a803ff8a2c0037b2f9f000001bcc20b1020ffe87001ffc98d45094c7ffffb01a8a2c10fa7f11600000ffe08ea249203fdc7007ff3295183751fffd4158000d8210559007fc49e000ffec12830ca03c,0x7785ee00007ddf006b0e02ec403fe47801ff89f000d4dc8625087d236001c8f003eae68211263fffeabc00d61cc498c07ffff9c3a8ab200fffff4605187031fffff0ca8286a03fffed78030875183521fcd807f8f16000fcc3a89c920ffecf00e95026b0000006870a2b0e63fffe518030853185301fe1fc00ffed28424a803c,0x1f677a600001ccb003a79196000006124628a643313c001d0794f000003e57803e870a28a603f97803fff8504147531d2c039424e00007ff9385108651f0d306b8000007ff8534108631ff5f00ffab18006924a292e43fd1b007ff2daa9180000068c6a24c683ffe0c03ea684268403f10dc300000fd0bc0034075143901fffa49800fc24a8b9218ffba2c001f32c01f5684132901ffffee72a24ac83c,0x7edfc00dee01818e000d5c08550807ffffcb128a93a0fffff9052168701ff5cc00ff7f806812a2cea43ed09c000fffa1e0039476109361fea0ae0003e08c37e0000033075165831f04bc9f8000007e743c580000194028bb410ffe25b000cbb2a26000001c3a28c3c98fd1c03ffc5c29600000e2410551c07ffcd80722960e0000032673128531ffffb1806e1243260436ec01e21800ffe05282b0e03c,0x1ffffb4a00bc900ffa524e00007fae2b8000d914c5a0807fd201700003fe332c00060e842e6a03fd81e001f442e0006e8c6280c63e1f27d6000003ffa3830b0490fe3cc07000003ffd7000c8d94590c07ffff943a89aa00ff7eb001fbb807d61c05e5807f877b3800001858c0032b3bb60000066a08312e63f7a8b0000ffece642d0a03fc8b801f49160007d9e10590c07fe326000fb97003ed0682b0c43c,0x3dfc003fffee00d18c0558807ffa518007f94030c1a28ffffa8b800e41906090c7ce1801ffcd890416487ffff90318c2180ffffae01f8246146051fe70c00ff559e000672c820ea63fa1e003fe3d801f5093160421fcf807ff32c01a14a894398f83fe13000003fd6ee001b84a8c2900f8c1257e000000fd94640300000035294160431ffffe864c320e63c,0xff2013b000000ffe0c702d2e03ffffe25905a6007ffeab803e408a2c9003bff001dbdc980000ffe4ae82e8c03ffc28e0001ffd0dc85a5407e03c007ffe0b2c2d2803fd5ebc0007ff9673127501f9ac01efc03ff9c028a1280fffff3726156801fa8f4c0001ffe0250552007d3cf1470000007ff7503124501fea300ffef06a2ca483c,0xe5f803ffd6e00d9cd05cd007fffea4b80018213094300fffd0f007dd8904d9c07fe5ae000c7df0006d9adedc000000c91d45218c7f96c68c0000359c01fcec003eb0e826a043feb3007fa8c038970154201f04c01ffcd6c006e4ca2d24836ec01aa8b60000d95801ee79c000305431280319ae00c708e0001fd3806e684253003ffd35c003512c0019c3a8ab218ffa178007ff601f2305170521f28c01fff1f006c64a32ec03c,0x1c68b0007ff4895159641ffc9f000ff2d63380000664ca32ce632]]) (by decide +kernel)

private def q134 : List Packet := ([0x46012210,0x46112210,0x46212210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v134 : Ready 3 q134 := playPackets_sound (bs := [[0x1fd85800fb0c03e0f0a2b2803fc11c007c07801f5426192401f27a9c0001f994c0f000001c3920c9418fadcf00031d3c001f4cb8007dcc98500947f943ab80000ff01e006a526306043ffffd0c145da487fffddf006c0682f1243ff7130006056003fe11d8540d87fb07ddc00003fcef3c0007304c2cb063fd85bf00007fd43c0033406192301ffe56003fc3c6001b9428b1480ffe16c00e08c00652c624a603c,0xfff782c001b1418a1c90ff93ac001fe1b3e00032695132701b7c03fff4af0019b390a4380ffff8d257000030432135021878c003c46ff800007fdf70039583196031ff7ec00ff7560060d26324c63ffffce094651406ff00cf3677000007b0f000f1a0cc00006a920308403e8d803ffd26c0037625165721ffd8160003e3b803ee60c2652a3fd1238001d8c03d1ee3800006492a307203fd460189b800d693dc00006cb062ed243c],[0x3f51f8007ff568313460187600c56aa9e000001ffcc11858d487fdbf003fee46001903a094820ff45dc001feff00c94d0550c871b60031bef0001d47003286a6000066e4a2f0a43e6ac00ffe49c00d2148594c87f87f003ffb0210ba190fd3c0073c6003e803800360531647218d3c003dacc001fec300cd90849a407f8686000fa6f800fa34909ba80fffff7825186031fe099c000fe6c03e0e86210c43c,0x1f94600ffe410c330a03fe53801f89eb9e0000064608324603ffffd4a5061d007ffff1f801a91b09b410f89fe000ff6df001f4972104621fffa8c03ee48c2ea863ffff4475800036972158401ffaecc000ffb7806e086284603fd2e0190600c35d980001a1ba89b010fd64b60000ff19c6e00007086430ec03ea1803fff9384194521ffffd2380066d08210e43c],[0x3f5a260007fb8e001f7480186701ffdfa18001fec033865183721ffffea08c2a6483fffeb37000dd098659487e5001f000007ff9425134251f305fa5c000001fbb807e08185224875b803f289c0001ff69c00cd610594107fffd4601a4928ab390fb7c8ee00000f98cc003e6e0828ec03ffffc25d45e4947ffff8f600198120cb298ffff528970000068b242af203c,0x1e3b007fe4c0345600650862a0e43fffcd807d9d1458d487fffc17006f2ca2cf24399806a6f000fff2cea26c4a3ffffe4a0c649c078f803ab48e00007e4980191ab0b2c20ffbbc01ff1dd30000dcd1861c8c7cd63300007fccb0034756148531f85807ffe4ce02ea603ff87600e73e0019baa0c0490ff4b807ff7362136501ffffef2ac32ca43c]]) (by decide +kernel)

private def q135 : List Packet := ([0x46512210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v135 : Ready 3 q135 := playPackets_sound (bs := [[0x1ffffc2390b4480fffff9705137901fffb803fc770072e64247003116007ffe852a2c4e03fb38035d807ed3801f3825106541dc7800e4601f25160006e9002a8c03546007a36b1e000003ff93398ac180ffff86178000d948c50e487c6fd6f000007ff9482145601fe51803fc0fe0019a3a8c9a28ff63e007d4bf0007c901458dc07fe1d800ffe08ec250ea3c,0x7b180610f000ffeae462ace43fd9e01fb3800f4e60019caa0ba820fffc7d6c0006a06c2f0a0349c01a1f39ac000003ffbc2a0a1a90ca9801fff8431883a10d7601aee38000feb600fb3ca89b480f8d3257800000f9ec03e8ae6210e43fed1c007ce15fc00006a724248a03fc77c007ffd600e411465014721780033532e00007d1a8c00064c8a32e863e6580347b001fe46b80035603135621ffffe860e32f003c,0x3a7c00622e74e000003ffc9838caa30ffe76007e8f007ce550592087ffffc0120a4b00ff42e007ff8426127501f75807bcc00ffe8f001a0138ab990ccb0063f98003f8300d194c5e6007ffffc9838cb390fffff7825169741f38760007ff4290127801feab803fc970060e8a2c46a3f33e70000ffe04c82b0c43b0f0019aa30003ff537700006e60c2a0863c,0xfe515e0001fe08e0037304149801ffffe8126292403f66c00ff9764128301f3df80075a18003ea1c001cb818ab410ff87e007e72c007e40945618c6607c000d2df0007ff2804124901fea300f1977e00001c49a8b2b98ff14a0e00006bf380039037398000006a0ec281263fc08f0007ffd9800e25c060d007f8ce00ffeec4826c403ebb482c00000ff3d5800664ec306c83ffb1600e92cc0006e048280a43c,0x7e7f6003ffbf00664a8260c43ffc47c0035be7000192328831a8fc5b800fcdedb000033925123941ffc2930000ffe70e430ce03df806d8260003e5c01d8d6000e41c8550807ffffcb228cb290ed3e001afa2eb800000dfe01b8e00cd5d05da4c7f81a560000ff7bac00199328b3a80ff95c01ffcda14619007ffffabb10b4290ff93bc001fe2d80374851546318c7b0003dcfc001f79f80072f0a32e643c,0x1fdac007ff3894108941fee53c000ff80c01b3a90b9810fffeec4c0006c0e8250a63feee003ffb42a082920cbf007fca600fb1ca884ba8f026001c5b6380000f983003e04ea324c8351807e922c6000003fd3fc006708a300c43fa700f8dbfcf00000372361583219ef800f26b5b00000744e003c8d8006112426e403fdbdc007ff5360174501f22e007ff8326127531ffff936007304a252863c,0xe66c00dcf007ec601a1f800c209840dd46b700cc835578000001fd600cd9e001abb1882990fc338580000ffc43001c2b2084920d577000769febb000000ffea50632ae43fca7c007efafe600001c3980c2900fffe8f007b460035470159201ffffd36c0018142881ca0c95f0006d60fc0000fd091ff0000038072182901fed46003ffc0310ca810ffff97ef60000c98145810861e3000d8c04c00007ff4682174501fff3601fe0b282d2a03c,0x3f356007f85563000033680184301fe6ac00fb7b60c000036592168501fbee007cfd801f8256129431ff600c06adbc000007267000c92df600001a1b28a3c90f80f003e69803fe1410418c873300d414fc00007ddd95600001abca0c3200d446001b7f003f8cd7800037834172631ce070003e7f7e00007ff8075196051f6ec01ffb5adff000000da5504a58c7fffdc03000664e82d2043ffde01ffb98032703184321fe0f60007ffeaf0024ea03c,0x1fc586000ffed28a2f26a3ffffe1914424947ffbc03ffc832883128fe9c03fff7642156801ffe7f801ff304a26f243ff8bc007fcb5b00034706147901ffffe0b80068406272c03fd01660001f176007cd5c848dc07fffd0f00652ea2124a3ff8a3c003eca082f3003ffffe00d8596007ffe65803f00ea2700a3c,0x3fff28d9f000006f2a8312083a3807e9210e00000332c01d2a07000039746128361b7c03fffe470a300ca3ffffda1d45c0907d15801bac03ff0fb0006a4e8212463fc5e003fe606001a9320c9300fffff9865158341fe8d803e5c01f1e00cc1d854c087cf601fe3b803f1268271203ff91d800cd96a300000700ea210a43fec0f00079f00ff2045180241fe28b000ffecea42e7203c,0x1ffe01ce38000035764130241ffff6f8060f2a24ea032]]) (by decide +kernel)

private def q136 : List Packet := ([0x46022210,0x46122210,0x46222210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v136 : Ready 3 q136 := playPackets_sound (bs := [[0xffffca418549007fffd6e01a4310b3900d27006ca060003ffba830a9c00fffff5976170951ffffa5806a50026e403e39803ffca1a8c3918c19801ffd8b00673082a6c037f807fff7ce0030875172941f54300032298007c65c006f12432a843fd2b007c0e6001c1b10cc200e4d8018439b56000000ebe01fea906330a0351806abc00fff240a24a603c,0x7f9bc00ffeb06826f243fff6938006468a2f0a63f3b803ffa10c0034205195741ff3738003fda78019a4a8ba418ff1ae580007fd1e00e11885d0807fd18d300003facd0c0000c25084c9407c39a700007feef800e1508661406f980386d60007c0d9a3c00000648c624c6034be007fa6f800c19c8661807f6c19e00001ffc9d58421887c05026f0000007f9a600d5098655907ff2e00ff2f6006c60426a803c],[0x1f8f9800ff82c019042083a90fff9e580035d109e000006500a2ca603ffffc1cd065e0c6e8c00fffff2bc0006eb2828b063fc2eee0001ffeb7e00039307172861c6c03e1358003206007fb2c20ab190ff1bb001fff58033764149601f9e3001ffff78e0001a2c3082310fbfc03fff4382154621fe8bc00ff67f001b03a8ca1a8ff6df001fe0ed80033285176301ffffee6c42b0803c,0x7ffebcde0000d60985a5087f84f0031beb0001f9675153801bac03cb61b000019736000cb30072d06290e63fdfe01ff138039264137241fdacc600007ff76021973018afc003c59f93000001ff78070f2a2ace43fc09801fd56007dd14861c806b698003c283c0001ffc10d441d086b9e003f1d5578000007ff8953183201fe909c000ff22e0060e6c20e4c3ffffdc0944dd507fe6fe000ff5b80606c42c7003c],[0x30601ffff7304176201fffd8c03e0ce428c043e8e6003fff5dc0038463145621ffe5ff8001a3d800c0e544e1947f80fc003fee6c006c90a32e0a3fd0b801ffce498618107fadc03ec0c00f9a428b8118fffdd95ef70000006c84a20ae83d6c01d1fccf000003ff5b58001b4020cb010f360197eb8000ff3fe006e64a2cae03fd806ebd70000ff14dc0003ea520293003fffe9660006046c300e63c,0x7b918007c27000dae01c0000610462d0a43ec7330000ef2c007f5c00da4905cc806e4c00fffcf6600193a98bb210ffffdc600e1d48592407f8c0e000ffe640a286a03e4b803ff99600d641061e487ffe63c00fb0490cc200fffc2bdc00072f0a2a7243f745196c000000f841a87c00000380531896218a46000ec47fc00007ff2493186301fe3d2ee00003fdb31e0001b2c18b1418d4300628713800003fc73006e486306803c]]) (by decide +kernel)

private def q137 : List Packet := ([0x46522210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v137 : Ready 3 q137 := playPackets_sound (bs := [[0x7f212f0000ffe6f2430b2433bc0195ef70000363980073b8038260135201f37afcf000001fb6ed9c00001bc32892298ffffd6e00c81d45cc807f9b070003fd4db00072a1032ca43fc241c0007ff3095134851ffff336006930024d003fd9e01ffd160064e007f985800ff3b30019049894180ff41c01fea2e0038395186301fffc3fc0033706136451ff1b00ff0b600700ec20ea83c,0x1ff548980000ffef28c212a83eb9f0ab8000003fd4d700072e0c260a43e0298003ffa4a90b2400fffff4395149731ffff87e00730ca330843ffffd1408625807f9a600ff5cb001903a0b4a18fb5b103800000ff50c01b9ab0b0428ff61807fa27e000d021454c807fffd1b0066c8a2a6483ffffe151865c147d57801ffca8bc000650c8312603c,0x7fe7b6001bd24780000e14dc5e5187eaff380001f8dfe00068ac4249003e0b803ff3601f2935173051f2f6007e04e001f8705137501d1c03fff4526139701fee9530000ff69780068ac62a7243fffedfc00cde5061cc8698f80034cb8007e6601f0743147031f295e0007faa0af000034076187351f7ea10f60000007478034717f00001aa418c1318ff53a780007fa5600c9e144a5807dee01ffe1a30006412832a843c,0x7ecfe003ff4e01aa3189cb00fff008c000e55516000019c9209b290fffff7654160241ffff51f80065068248c03fffeff00ca254580d07c6bcd80001ffe5c0c4a2407ffe016003e60c8326a03096006f2f4c0000faf600fac930a3b10ff9dc01ffa6e0033504154031fbc584c00001f56c0039fbc6c0000191a28cab00ff4af001f206007c1a4c4dd407ffff53006e6ca2ec803c,0x3ffd8bc4d800001b1c289b120fffd807fdd3c0037953194801f6233ff000001fb1807de10c4d6407ffe5dbe00030746103921fed6b000d2b0079cf8300000e09145e0147feeb6000ff82c01b4020b1380fd5600fe5538c000034960137201fee3803fc428c00066c8a265203ffffd1c8c619c07fdc600ff247001bb4a8b92a0ff75807fa188b000030945178241feeac00ffa3807240828a063c,0xffbd4300007fce0e000e6014581507ede01fc18061460037364172301ffcec00c97007a700e11d8609d07fff600ffea0e82ac843fcd7007f2601f2904184321ffffb7e007004a30a063ffffdc254565c87fb5fc60000ff156007006832d063fff198001f28c01f0584175341ffff3d98006a8c032c803ee0e08c00000f8f1b76c0000035083157031dbc031f58007c1c57c00007068a20b063c,0x1f8ce00dc7f00075c2918000033940142301ffff1cc01b40389c130fa35c003ffbf006c40626f043fff24e007d8a0c4c9c07ff9f7e000686ea26ce0334c018b470003fdfe01bcc20aa398dbe01e05a6f000003f8b803f008a2b2483f16e003ff8c70036493165021ff3fc00ffef0a4250803107001fe04d80000ff10700181498c4b00fa2787de000000fa04d6f0000037426196851ffffeb20c2f0683c,0xfffe80ec000e5cd85a1007ff026007fab400a1180ff1dc01e8600d4e34600001b8490a1b00ff72260007fd430038054160231ffffee50a2e1063ed6b000f88e00fa8c033592169801febb00ffde1c001b3c10c3100ff381f80007c807b600001a14a8acba0f9c7bf600000fb9c40c6000000c9cd06258c7ffffc3a28c9c20ff539c001ffd409051cc07fffe48c006e0c432a643c,0xfd8130007ff3924196421fe6a460003af8072f12fc00000dd6505158c7e4298c000076cc00c2d38001aca1894018fffaa7000de8d60001a8120a3c90fffff770035794185341fe386003fd37be000193c28cbb20ffe2160007d8601f4392169401ffff31e0064b08292a63f8b1c000ffe0e64284c03fffbb807e55d0611cc7e59afa6000001ffc9a0c61c0c7fdb49e0000ffea46830ce03c,0xeb39e0003ffcb928b2918d07007f6afe00003ffac498bc300ff176007d1803b9c01ac018cbb00e53801927003ffa38289ca90fffd6e01f36851965218c7003fefb801f5693157301ed3c003769ee00007ff8324103721fdb6007ff86030001c91b0b11a8ffea8f0001ff3c14b8000036953174231f11fb0001fff38c006c40a20b283e55fb0000ff9ec01c9420ca9a0d2d300067e3ab00000ff6fe0072046287043c,0x7fffe8500284a034ac01ffeaac006126828a6032]]) (by decide +kernel)

private def q138 : List Packet := ([0x46042210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v138 : Ready 3 q138 := playPackets_sound (bs := [[0xffffdd2485a1007fee600ff7cc01b1ca8c91a0fffff4670163401ffc4fc007cf816000036370129601ffe1c00fa12260000e10c850dc07fff9f00f934a0a0490ffe098037ac01b192894200faca73cb0000003e7d7c000dc18c5500c7d2e01f8db001f4600c9c0c611487ffffc0490a4a90fffff9085108631fea738003fd76c00660ac30ea43c,0x3ffff7205197241ff4b00ff533001aba00b3980fe97003fff59800c9d905e40c6c0e00318faff000001f2a730001a2b90aa100fffe8e01f3680169501ff600cefcd600001f0b800f829b0a04a8fa506fec000003eea13c0000c2614601087fc83003fd2bc006ed2832ec63fede01ff600df0f300006506c20d083febb801ff83e600032694165821ffe860037b8071e1671c000000cc0944918c7fbf007ffe4eca312863c,0x205c00635060003ffc9320a4290ffb1807c9ce001f2506190241ffffe87042c0a43fd46018f9800ed88c0006912428ce03ff970077c980039804e0000726082ac863e6ac00ffe63cc000e5014661c061d803fff1526000704c826c803fead801ffd9e54655d0687803fff29501543018ee00dc1db600001bac03499a5c00001c383093c98ebf007fff50c00d4d08625007ffff97f0007248a2c0e43c,0x14c001fffb1c80ab200fffff6375120451a69e000f7196c00006e7c00d8b006e92628d043ffffde2504190c7ffffc0398cba90ff94c01f78b6000692ca290463e1b160003ffa73ac00030572196501fe4cb8003fd1be001aca38c3a98fffff4365169431ffffe520a270043e59803ffe6838000e5894610087fbdccc0003fec81b00006e1062b0e63c,0x3f19c01fe0860036504128601fe88c00fffec01a1400ab980ff46430001fcd806ca60036574105621fffff0e8a2a1263fd03801f57b001f6324109431fff8f90f000033425160741ffffe46c02ac8034b80668e003f6d8037a4f80006a6842ac6030e8f0001a79797800000ffeae0424ce03e9700f37801fee104326a03ffc77c0007fa51e000d64085d8c07fd5b6300003e408e0003f00ea2ec603c,0x7fffe8f202ed0031]]) (by decide +kernel)

private def q139 : List Packet := ([0x46142210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v139 : Ready 3 q139 := playPackets_sound (bs := [[0x3ec5b0003f707000d18944d1887ffea3f000f9cab0c0228ffda3001ffb2c00183398c8310fd2c0362c01ffd13ac0000e091854c187c83007fb8260001bc920ab900ff25c01fe0ce0037596105721fada21fe0000007f9a600dd58c5508068078003ced49800007cd47380001aca18b8190ff66d8007fcf600d8114424907fff8b66b60000036405179531f2bc01fffcac30984a0ca3e001a91975e000000ffb18072c04284c03c,0xfe2dd8001f3b656f0000019b410a1c80fffd2e01f7526105831def0037665c6000007ff6085183451fff86d300030783174901ffff06e007086a326a03ff5c30007ff7054149301fffe9c03e6ae42c0643fcb9b300007fddc030426158301ffffb76e0006128e32eac3fc3b007fb5c007cc8145d5087fe3f003ffcab00a4980dfe01d5cc003ff1700672c0246c03c,0x1ffffabcb093a00fbd991ac000003ffc1aa0b4810ff05c01f336007cd9085e5006df00f8b600fcab0037f80604c82a4683f0b00ffee67000e4208601c87fff4f180033280124301b970037250b800007ec5801c812899280fffdcf801f856017540196600c8fae000193b003fcd5d0424d07fe262300003fc2580182b90a1b00ff61806c46003eed0630a403ffdd5800c14c00704c8272803c,0x7f8578003efc018beb580000e4d5041c8c7f857c003fc097c0006d04a2a6803eeda4e7800000325c01fe900c2d20a3ffffd0e14661807f8f9800ff39ac001b4aa0b4c10fa0e00ffcf807d64d85825069ee003d9873800007ff807517392197e00fffdd8946248c7fc92f8000ff60ae000686e032e403fc1158001fe0ce0035806198201f2e9300018b600f356c0006b128304c03ffd6de000cbaa4c00006ac08324e63c,0x7ff83522e00000dd008589c07e534c0007ff9534187201fb7807ff7480149301ff69c00facab1e00000d8d484e1087fb8d800ffedc6000606ca30a043e40ec000ff0465e00006e708308043fdd601fb1807e1418552487c02c007ce76001a1c10b4210ff71f6000684e003fc15184d90063be003b24b0001ffd48105a0087fffc0e6001caba0bc810f9f67bf6000000fff084c2c72a3c,0x1f9965c0003f6ae003f04e82ce4831]]) (by decide +kernel)

private def q140 : List Packet := ([0x46242210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v140 : Ready 3 q140 := playPackets_sound (bs := [[0x7fd3ab00066c92700000c900c54e406fb38003546007ccf8019bc0094b00c0f801fffb34c0030754152901f207980006698039dda78000064f20264e03af807ff19c01f3895173501ffbd0a4c00000f89300366f600066a4824b263e659980003f39f000d1418589007e0bb8001f49c01ba1b092a00d11801b18fb1800000fddc03e12ca2c8403fc97007f84b0030845182631fff908d28e000000e5094661cc7ffc0bbe00000ff39c98000660ca246083c,0xffffdda54520807fbe600ff8a78006ea8c26e083ffffb5ac000d411850c947fd5600ff18e006e6a4287003fc92c007fbf76000d14985d2147ffe56de00033054153241fee60e00034a6007de2404dd807fe4a6000ff138a700001b04a8839a8fbac03febe01f3027158071fffff28ea2a6483e0527cd80000030adc00193ef8000de48c4ca0067378003612ee6e0000007dccc007246e330ec3c,0x3facc01fe7807dda146124861d80361807fe9c033254169201ffff7a2f000182130ac820ff2ab001f40e007d64c0518c07fffd4601c3c809b400ffa45c001ffdd4d865d407ffffaba30a4390ffe94c00ddace0001a3c28a2b80c2cc0067831d800003ef3db300000dcc98660d47dcb801fff0638001833a8c9c20ffffc8c038465198031ff7ec00c76ce8c000006e1262a8e03c,0x23601d4ec180000e42f000624f000d1e0851e007ffffc1ba09b490ffffc6cf00035206126041fea17000d7601f5683185601f5b807ff2374180241c31e000c9deeff0000007a13000c4f7c00066d04306a43fffe8e3000e16485e5007fffe1c00fabc90a1480fa71c003ffb01a8c1320ffd0c01882c0030d3001aba18abb10fa831dc000033fe0065e4bc0000de4d041cd07fa93800ffe5ce0006048c312e83c,0x3f926007ff7905169401ffcf00ffec1082e9063fc26b0007ffdb0030392178521fea58030d9c001c5210e00000dd894650c87daf007fffae00610e62a0c43fffca2a1c00001abb00cb180ff95c01ffd48d84de487d13000da3c007f81f0036853146921fe7b00fd1c03eed2a248c03adc01884c57000003e088ce580000033082175421c6c0303adf00001f7b807e10985d8107fff966003ec4e632ec63c,0xf543c000ff483bb800006e4c6252a631]]) (by decide +kernel)

private def q141 : List Packet := ([0x46442210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v141 : Ready 3 q141 := playPackets_sound (bs := [[0xf58031c67300001fec300c1a0c51a407fffeb56001bcc20b9020ffe9aec0001ffd64d05d8d07fffd51cc49d007f903003ff5cc006c92424ce03feb7007fd91c0037625186401ffff94c0193c20a1418d9f00752c60003ffa39a8c8120ff77c01cff0039a19c000192830934a8ffba7001ffe9c00c810c50c807d8db68c000007ff7532167501ffffe1308285003c,0x958039f72fb000001ffe5cc8615807f9a9b780000ff7bac0019c4a09aba0f8da1b66000000fd142570000036853174301ffffe0a4e24ea63fdceeb80001ffd90d45c98c7fd6a58000ffee68c2d0a43ffffd92084da007d17801f4c7001ecb1f000030492175301ffffe72a42ac403fff241ac0001c1b20941a0ff0d800fff8c270000c921865d587f862f8000ffe912a284a03c,0x1fce6f0003ed5e003e10c8300e4339d800707e5c0000fc1bd8000e25485c1087fff7ec00fc1318a2c00ff55c01fd6c01f4395123901ff91b000f88352e00000e08d85c1507fbf0c003ffb9298b1b90fffff85341795018b600ff55e007f9a280b4900ff05c01fe7807c14904e1007fa6c7980000ff0822de000006704a2a0e83fffea4b000e61d04920063e6003e0030001feb04032e403c,0x1fc0f003ffb9300064f0830d243ef700fffd014c48d007f92e00fa31800c924c5e5007fbfc03f2300fba0289c390fa62b000367807c19c00766c00e19d45160c7feb7800ff85807260c26e4a3fe9601fee1082c9203fe56f0006a6d80034365e00006104c2c9203ff9d230003ef71e7000001c9030b8420ffff905800e1cc0650807fb3e00ff6352184321fadc01ffe4df000652ea2460a3c,0x3f47b001ff20c00d209451d807ff05c01e936b80000d8d50521887ffffc03b0b8120ff6ec01f1058007c99144d9007fc8d58000ff35c01bc300ba180fff4f001ff26082ad003d6c018e472e00000ff2f870001903a0cab00fe0c03ffabdb00030283160321ffff9498006a104328043ff9830030b8ee000060f0a324863fc9aac0007ff4370153401f5b8073300ffe130a28cea3c,0x7fffe064a2ec8031]]) (by decide +kernel)

private def q142 : List Packet := ([0x46542210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v142 : Ready 3 q142 := playPackets_sound (bs := [[0x7dd3dbb000001ffd9e145a54c666e00305be70000193b003ee0682a1043f11560003e9ee0030925157031fefdc00fff126c20ac83e307000ffe9cbf00001a2c9083a10ff32c01fe20e0036482197801feedc00fe2872c000032495158401ffff53d800690ca26a48376e0070309a18000003e9f400f000000dc2505d8107fffcb46001982a0c2900fe97003fecd5c980000038326152731fffa23003e4d0630ae63c,0x1ffff9e01ab99099280fffff6380148601fefc630000fff30e426c843fffffbd600030783105321ff0bf8003fdbdd780001a33a8ab498ddbc00670f000ff32c01a82309ab00fffff2975196321ff0b00feeccf600000d88d4618947d7e700062be30000ff023830000193830ba980ff353001fab6007e01cc55c807ffe28b000fa3a98bc900ff699ec00019bbe000c01abc0000610c62c8a03c,0x7ffff2e4a240c83ffffde19059c0c7f9dfe000ffe930a30b283295e00061198b800003ffbc928bb420fffff4075143521f72f37f000001ffe1c905c8107cd700661be0003f3b8031cc01841b082ba0ff77003fc0f801f825618730191d800d4b1dec000007fda158000dc2185a0c07ffffa29b0812a0fffff4925149821fffff0520306403c,0x7e146003fd60c006e40a32b043fffe88c00dc10861e407fcfec003ffacc18b9200ffff8ee00d018c6480c7ff6daa600000fbb7003e5308326483ffffd580c614c07ffff923a8a2b80ceb8019336180000ffb8c019aba0c2100fffc25801f9524145231feb9e003ffae5580001a0390b2190ff4a6007eee01f4873128701fe6bb000fdaac003eec642c9203c,0xfc49801c0b800c276001c2ca0c3990c45801b610136000000ffee64c2f0a03ffffdd81460810609803fff548f0001cb8209b820ff9b5c001fe93803528614895187f00358091b000001ffe1cd44ca107fcab003f0378003ef08a307243983c001b87c00372e00794c2300000c80d45d4107ffff9c3a89ac90fb97003fc641f5c000006f24a261043fcfec007fd3b0036345169721ff41c00ffe6b28300a43c,0x2e00c390fdc000007fc7b0035304163721f32955ce00000063be003fe240c55e0063ad80037e2de00007f2b65d800001c3a28a9ba0fff600fffe1d8058c807ff6f8068798b00000e1580588c07d019c0007ff3afc0019032894020fffff4796175641f4c8e0007ff5d807304628c043fddf007c6a70006c90428b003ff51801fec300c24d05d50c7f965560000ffe4e682c7243ff6df800185d800c544f000072ce42a8c43c,0x3dcf000697825c00000ffece6a272403ea8c980003fc69e001cac20bc118fcf80189c6380000fa2f003eeac426e803137001a679b80000ffe068c270a03ffffcd8904d6487ffa1800fff2ec6206a43e97f5f00000ffb1806cb28306403fffd3806c528246e03e6facc0000fb3f0034536193651ffffd4c01a192882a10ffea1c001ff2300c20d8582107fb2b003fd2d30006ae68292c63c,0x3f8ec01feae68285003fcf601f1070018330035684120541fffff120c264a0374660007ca2b0000ffe108c2d2083ff3601f6b6007c8d94520147fd4818000fff2604330c03eb5bf0000fa9600f91ba892280ffbff001f3b3600066520268a03fff562c001f3456103541ffc898003ffd4ebb000006ca68290c63ffffc21904814c7fe5938000ff8d980064ec0308603c,0x3f73c01f0a38007e2550661c87f822b0003ff9b820a3a80f8bb6000ffe32ec000d81484e5807f92e00fb91ec00039764193401ffff4ac01b3a10c3210ffd13c001ffd18c865a007f9d9800fae66000fc82a0cc190ffffd03800de4945a1c07c87e001fe17e0038275146021fe51f000ffc1806804a32ae83edd803fc5fc006b0c8211243ef780060e7000fff0e08305203c,0xeb9e003ec300fab498bb418ff8a360007ff6875134501ffd8074b00ff728f0001c3020ca900fbac03e8c01ff3d8033845138901ff73dc000ff8460066b2824a8633fe007ffe098034935108741cae00c9b757800001ffe60d4650d47c6cc77000007ff7923196401fe496003fc565c00060c4a2ce463fc9e58001feee780038053169701fa1e000cd91f00007ff8492159821fe57e003fc99dc00060f2a24d063c,0x7ffa67800fb4280c1280fb8970003faffe300000e01d8609947c0cd380001ffd9d1454a507e53c0e00001ff28ea286e03fc2ec007d79c21b000000664c82f2c635]]) (by decide +kernel)

private def q143 : List Packet := ([0x46003210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v143 : Ready 3 q143 := playPackets_sound (bs := [[0xf13803fff7032154021f0219f800007d2e01b9300a4100ffff90600d1894660087ffefee003f0ce82a1243f982cdf000000ff46c01b949894a00f3e01fffb3c030725186531ffff43c01a338092300ffecf001fee6de00034380194501f72d580007ff3256192061ffcf00ff0bf00184928ba498f170065118e00003ffb831084a90fffd5ebc00066b282ed203c,0x3f0f8c001ffce5d05d1407c39019e000001bade000c2738001bcc28c9298ffb7b001fe4aac000cd1484dd807fbd89300003fcef8700006410a20c483fbcc00ff2bc01fdd13000038432128901f34c01ffddbc00612e42e6a03fc71f0007ff8937182601fffff77001b4128ca298fd1c03fff43701276018d3003053b6f8000007ff9506143501ffebf980003fdcf801c8420ba018ffefb38003f0d282eac03c,0xe79b8003ff933d8000dc1145900c7ffe04c00fc2190a4100ffcde007fc7fe000da5cc521c87e936a1c000007ff2745167301ff1ec00cf601fe4d282a0e43fff51806f700da4d458e007ede01ffcbf00724ea2e64030260062e4c3800003f3752be0000032305153941f555c1f8000007f9c7b00037235129041ffff79a6000648ec2050a3ff7e01ffe717800037986186421f571b9e0000078d6003a42b8000706842c8a03c,0x7fffb6600604c8293063fffbafec000194328cc228ff3ef001f22181ec000001ba128a8210fb1600fffc82184dc807cbff0c00007ff4982135901ff3b803fdcf006a70826c843ff37801f6fda2300000182128b4210fffff7024193041f55c01f618074700fa4498bc280c52c006bc14c0000ffe6e042f2403fc49f0007ff9436198201ffffe0c8430a603c,0x755c01fe51803ed12032ca030218006532f93000000ffa16006e64c247083fd03007fb84c0036983120531f5e00daa760c000007ff5286162501ff7fe003fcaf006b2e4248e03fbc6000691330000fc0ec0036402157201f77c01fffca428901a8c7df0007fff04e824a863ee8c00ffee64a252063e8038003e8f001c0b800d0dc85188077bc00c082c0007f2f007ca01050d887fffc89b0006f24a300a83c,0x1fa2bb8000ffe864c3268031]]) (by decide +kernel)

private def q144 : List Packet := ([0x46103210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v144 : Ready 3 q144 := playPackets_sound (bs := [[0x2b9801b8a6c0003fd64600184a289b490f8985bc00003ffc9030c13a8d2b006d7560003e8e6838000039672148621fe40b8003feeaf0c00006652c2a48c3fffe307000e01585d4c07f9ab003fdeec006864c2ea08325c01c10ddc00003ffbc018a8390fffee7007dd18c60dc07e225f00007e96c006612a2704a3d380651803f6f00fac320aca00db4e001f1278006950a38000038536148021ffffeec6a30e063c,0x7e10fc000ff8ec01cc018a4990ffadc01ffe40d05d0c876fc00ebdd64f0000007fc930036094183521ff12ab0000ff7d3001cb1a0a9b00ff2d18007c659d6000019b380ab200fffff7842196501fbde007d1b801b9a80aa180ff1d3c001f2fc01f4936162501c6d800e8398001ffd48dc5e4107fffc6c98001ac020aa400fffff0526173521ff1b00fff2aec32c403c,0xfec98003f82458c00000d164858dc86dfc00ffe1fb000e51c84d5807ee5dac00007ffb007c0e5055c807ede4e9c000007ff2084123041eb600c30ac5e000001ffe18d0658c87ae6003ff99c30003e50ac2ec603fd7601fe22c00cc1085a1006d9c00c3c31f0000065ec00cfd24160000019422881228ffba060007f85f800dc108519407ffffc9018b2c80f296001ffe8f0066d0a2ca86361cc001aea9cfe000000ffec90432d003c,0x3ffff4853185201ffff1aa6000670ea2ec683eccfc000ffe1d7c000cc210415d0658c00fffae49700000ce6105ce007ff24c003ff2fc3000060b0626e803f0ed60003ff92a3094b18ffc9807ff9746134751ffffe412828ec03fc97007ff9024189041a37c003ad4018000071b00fbf2e000184128a4b10fa5f003ff8d30038465139721e9c03ffff120a28c643c,0x7f2b803ffb9028abc90c34c006910357000000ff29800e494c4dd407fd2b800ff7b80692462f1243fc2e06c00007f3858001f8536143701ffff596006e0a8320c63fdfb801f7f806d78030594163041fffff06ea26e483eec00f7000000ffec10830d243fffef760036375180721f00dc001ff8b803e46c02b26032b3001cd04e0000ffc8765800000e10d8414987f893c003ffe770006c48a2c80a3c,0x38d9f0003fd0db0c000064c0a240e631]]) (by decide +kernel)

private def q145 : List Packet := ([0x46203210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v145 : Ready 3 q145 := playPackets_sound (bs := [[0x7fffe8c01a1398c1900ffe022c000f84ba8933a0ffd6860006e378003b8f0019bc909b810fffd337cf000006ace82c9203fd8601ff6f00e41c84c1c87fa37c003ec6e003e0ae4305203ffc31c0007f8a6d8000d520c5cc087ffef76d800032736142751f67f001e6c03fe6d70006c048292a63fff73e007e09945e14c7d4601ffcfa5e0001ba028aa100e6cd8001b2dbf80000ffe8f2028e603c,0x3f293001ff7560036784197521fe36007ff1fe0070e682d2843f89c00f9a258000e6194619c87fcab003ffab498bc900fffd9f006eb00da25465d487fffc4bf8001833a8acc10ff102d80007fe628c00039076145061faf735800007ff5c038495128051feb3803ffc2bb0811a8ff42830001f9f0039e778000672e832a483386007f828c003d9ce000692a4284c037d30019255b80000ffe470a312803c,0x7fc17007e9c00d1e584d8947fd0bb0003f358034035127601fe83803fccdc006a60424e803ffffe5e00661c07e80863800001ffe10d85d60c7e306001ffd1b00664a8285203fc8b801fb7f8007d218854d807fc1018000ff40c01ab020c2300ffffd070039645175801f4724fc00001837003e8c01ac930cb398fc2444e00000ff4780184601e9c03ff7001c7ac003406e0006f0a8326403c,0xffff24600336941387218f26000c6278001b47800de72b600001982a0c3980ffe7f3000c44331800001b03a89ba90f86d18000ffe64a0324803ffffcca40654807ffffb02109b010fe8600fff3807d2594651c87eb4c007ff05e000fba480b1900ff3f38007f9de00ca60c550c87fd7e00ff81d80064926248e03ffff598038723126701ffffe480c32c063c,0x7ffff008a285063ea701300000fe7c03ee64a28a6436180610494c00000ff433c001bb4189a810c5d801abdb0003ffd4600192c80b2a00ffffe6c034732167201ffffe0c4a30ca83e2fe003fef1801ac93099328fffff0784147231fcf807fa98cd8c0000039365106941ffffe0e6a286e43fd0430007ff0625134501fffa2f003f28c42f2c03c,0x1fffe7b006e6a42a60431]]) (by decide +kernel)

private def q146 : List Packet := ([0x46303210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v146 : Ready 3 q146 := playPackets_sound (bs := [[0x587800c49760001f09e007e1158559007f3601fd7003371cb00001b2c209bb20fffe9f1b000072e082a0e63fdc656000190600d1f6f5800001b1c28a8318ff3a4180007fb0dc0037983154831f45d1bc00001ffc8194494d07ff9c03f3b803f300a212683ff85e001ffc9214495807fefc03ffc2b2093280ff926007f81ec0038752164021f37addf8000007ff9582128701fec300ffef24a20a483c,0x3ffff2790129601fe7b00fddc03e6d082b1203fca030007fe9408c000038025187521d07003fff6bc01ab82084a98ffff87600ca190618906f67000d9898001fe51c00d01d4624107f0601ffe54105e5407ffffab820a8318d46019b13ad800000ffee68430ea03ffffd82104d1c87c20c007f914c0039463127801ffffe6ce4326a03c,0x1b8018b70e0000ffe8c46272403fc5b8003ff99600d5e485e1806d780301ff8000675c00c7cc006ea862ca803e7ec00fde01f3bc01f0526186901fdf807ffa16006e12a2c90a3fc77007fa8600ca0d8491c07fe0c03ffca128a3c90ffff94600e501848e407ffff82918c2100fde51b80000f8e8d8000fba818a2c80ffe2e007f852300034027132601ffcf00ffa3806126c2684c3c,0x7f34960003fc5bce000181b90caa00ff3c03a38067b00ff0735132601ff77803e7b00f9cc10b4900fffff7603179201fffff26c82d0863fffb36ec0001b13a89ca90ffd600ff52eae0000652ea260843fca3e001ff17c00c819465a007fffe6601903a0c2310fa5600fff167000d0c985d2547d76019a0f8000fa8978000fc2990a2c80fbe600ffe708a24c083c,0x3fff84b0035893158601fe1c78c0000fdf7e000e54d055c907c130062ec00f9ec03a17b0001bc2009b100fbbe00ff2bc01c23a8a1b00fffcc1a3c00006a4e0286a037b80604530000ffe126a30a683e354c000fa9600f81928c3a00fffc17007d24d85a6007c32a60001ffe520c525487f8b600ff096006506a2ca403ffffd5a4049cc063fc00cbc47000079bc00ca54f0000729062ac863c,0x3f24fb0001be7003045ab8000064a6c20a8631]]) (by decide +kernel)

private def q147 : List Packet := ([0x46503210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v147 : Ready 3 q147 := playPackets_sound (bs := [[0x1ffe8bc00fab1a0a3b00c97007ffe04c00cd50864e007fa7f3c0003fd43006cf24305203fff2cc01f4785163721f06e007fb3b0007072a2a5203ff5b007f98d1780000e1640516407c4b775800001fed2f000cc0945e4147fca7003fcdb600191828a9b10ff3d3c001ffe0a4c6018c7ff4f800e80e001fea0682c4803fe3601abb00363fe00072d08304803ff907800e95f0006a924326843c,0xffe34380001fe185bf00000da54c596407e8e003dd6455800000773803ed30626ea03fffe63c00c1e4864dc87c979d7800001ffc0958521d47138030d8df00001fe36bce000034073178021feb2c00fff0a462b2403ffbd60003e0dc00c18d45d40c7ffffb1a109c380ffb29f0001fe85006c00000c09d4640907fb80378e5c0001fbe6980006712a32ea6392b0019a4be0000fbd9c0030594186541ffc4b000ff0c98006d06a286043c,0xffffd9e1055a007fff37aac0000c210849cc07fe5e00ff393fb00001aa398b4218fa3f83ec000003fee300692c62c500307ab0001d496b80000ff088e000610482e8a03ef700ffe39970000d1e48490c07ffec03f9f00fcbc20bc010ffa5807cb1b0007d49d05c1907feb1800ed1c0074060037352149201d1c03fffe4b282eb003a3f001b7c4ef000003f13de00033824183521f2a0613000001f0398006106a210c63c,0xffb3c007ff5374195621aec0384583e000007ff4072169521c6cc003c17de000068180330fb1800006086426f20303e00641bb0c00000fa8600f833a8c9b00fcedc003fff9564124301fffccb60c700000034273178531ffffe8c6a30ec63fc3b00693803a02f8000672482c52631c3800648b8a6000003ffcb0189bc00ffff87600cd9504918c7d3d9fc00007fc930037543145301fefdc00ffec6042f2603c,0x3f7f807fe9c039325103841fffe38e000e6094495d07f81f003ffb21a8caa00ffffe15c0032043184231f8bfc0018c51e0000d6338001ff084c2a7003e63c00fffce18860d00604b000c682fc00007ff9026137251f99807ffea52620ac43ffff8300e5c144a5907c43801fad800ffa0cf58000060b08246c83fffedd8034790152801f88e007ffe86a02e8403c,0xfe80e001f61807c121451cc07fc0600ffec52a246e03ffffb560037490159801fefd180034f7001b836f80000c9a544a1007e53007ff3360068f2032ec0375806bbd60003ffa34809ba80fff3b803fe25905c9407d27007ffe64c8326403febe01ff378032690146701ffff3d80670a432a603f60b000ff8be00670ea26ec43fff926c78000070b262e8603c,0x3b76001e523dbc000003ef78ef8000034526109751ffb8260003fce1ce0001c1b38a84b0f986a73800000f2cc007dbaf4c00000d5d904d2407e35e001fffb1ba8c3190ff6c7e00065de0036bd8006ea0428f003fdbe01ff6360037695134701feb3803e9700f814a09a380fa289bac000003df806ab32700000d4188610c07ddb801ffdcd1841a147ffffc1b28bb298ff3d807fea5c0033074163521feaec00ff1458007208c326a03c,0x1ff4370003ffbc9a0ac818ff846007fce7c0030532162901f32b098000071d803463001a4c18b3a98f9d7003e086003e930a208a43fc81801ffbf00c1e505524c7ffffb2b98a2900ffcf98c0001facc01f5072175801f93e611e0000007ff9873147521833003055ee00007f87600e11cc4994c7ad803f0c60030d30019bc90bb410ffe9700ff3845185041ff37eecc00000fe9c30003f2e482ae843c,0x1ffec7c00e024c508c07f8f9800cc1801dce00e1a48610c0789c00d271b80001fe67c00cd4104218c7ffff84b28b9b00ffedf00c5d44c000060f2a286ea37fac001bac03fc5c00dd4985c20c7d49c007ff6ed800685002e8403eb3803fff2635176801ffffe4860312403f6ff000ffeeac82ca603f5f00fb7f003506f0001b9c909aa00cfac00648b70000ffe068a321043c,0xfffefbf70000e0e484d1807fe70c003fe70e3600001bb4a8a8390fffff3692125601fef6cc000ffef20a2d0863ebb6003fff2746175931ffe526001b315e0000c10c849a007fb1fbc0003feb30066e0832a643fd1b007c28c007e41cc521407ffff83228b3ca0ff9600fffd26145d8107ffedf32f00000c1d945d8907fd1c03feaa30006b3082ec863c,0x7ef2e003fda778001cc200cb100fffff3470138501ffce1e001a170034276195801fe1d803f111e1d80000038954192631f456006df00fffde006864c290e635]]) (by decide +kernel)

private def q148 : List Packet := ([0x46013210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v148 : Ready 3 q148 := playPackets_sound (bs := [[0x3fff7e01f3476187501f4d800c7f801ae6c003ef2482d2063e5ec00ff6c49800068c4a2724035cd8006dd38003ff9c12884a98ffb930018e600d21c7000068e4a3268439560075b78003fe3ef00060c46292a03cd807ffe418038594174021a5600f92434c000007ea49c0006530a328e43ffce01fea9de46000003603415472196600d83e5eb0000007c97007d881c40c98778c00d39f8001ffc191455d007e009f00007fb47cc00006a0e830ce63c,0x3fffc1600cda485e0c87ffffc832892818ff1b7001fe48f000e0dd45e0807ff4be006f3f47800003398614670182600ffff9c130b8320f9031936000000ff737c001a3c98bc180cd76001a9f48e00000ffee04832a843eeb00ffef73000c95d0618087fc3560001ffdcc10659007fc1dc003b467c0001b2ca0b3c10fffff3025164301ffa3f70000ff63d800700ac2eca43c,0xfff0c2c001a8310a9a00fffff7625149631ffff0bec001c3020c1b80ffd9f8007fb80f8000c9950424c861e58003a1eb1800007edb007e14c8655007ffff94820b9300fbf0069bb2b800003e266f0e0000034526136421febd803ff84aa0cab98ff4a18007dbde001f0524149501fe1ace0003ffbfc00720e632c063e65803f6300fb3c030243170521f683ad800007c7803eae08312c03c,0x3f069b0001f89d8007e240c5cd807eadf0006cf00ff8973187501ffffa5806b046291203fff55c01b832893980f84f003e3fc00d1776e00001bab10cb190ff349f0001fe7f3000c1188624807ffff9aca0bab20faf600ffbb806900a2f3083ffffe41c8649007f89dec0003e394c000fc3830a4b10fb34ee0000ffee24e00037380173401ffffef0482d0843c,0x3fb03001ffd0e00499007f923800c0dc1c000070e482ac0634b80785070000ff28c0191a30c2280fffff4306129751ffff67800f9c380a2b00ff3ce4600007cb0b8001f7326184521ffffe04ac2a1263fe41c007ff3c039764160921ff1f860003fcc7801ac230aa018ccb00617d8003e7e7c000d0e485c2087e6c3c3b0000007ff9574198501ffffed064285203c,0x7fffe0e8a3286a31]]) (by decide +kernel)

private def q149 : List Packet := ([0x46113210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v149 : Ready 3 q149 := playPackets_sound (bs := [[0x3ffd8e0007ff4600de59051d8c7fcd9b0003ffca418c4990ff817dc0001ffdc0d841a107ffc1806144c000d82545e0947ffff3e01ac9b0c1c90fffcff801f7036195801edb003d0c01ffc0d9460194681803fff4730019a328832a0cc2c006843ea0c000000ff2843124701ffff73e006e08c285203726006803b8e000003e871c000d9d0c5cd087c2b70007ff8df800712ea312403c,0x11b00cf26ab000007f9170032674184701ffc20c006918ffc00000cd814562507fb12c003fc578ec000066048308a63ec4012c00000fa5600c1d8859c8076f00fffc7630006f0ca32506380c0199c54c00003fc4700612e62ace63f3ae003ff7e01f6493147201a7a6000f0ce001f4ac01f7394156241ffff69fe000684ca206843e8bb1c0000dee01fec648320e63fff67807e1a4c5824c7ffff46003e6e4c2128a3c,0x3ff4b00de0083f00000066f0a2b1283ffffe2514500c87cd7007ffe3c01c229094200ffc933ac00001ff37f80036043169301fffe1db0b0000037694187301f71f60007ff2675132041ffff06e007264a2f3043ffffd64d04d9007ff86c003ea87000f99430b1820ffff8d2c0037854145201ffff42f80064a0e2470a3ffddfc003ea8e42d2e03c,0x3fe886003e064a250863ffffcc11864c107ff04fe0006cb60033805138201ff40b000fe9c03f246a252e63fff87c00312d8006ca862a4863fcc4c0060ff8003215a66000006a0ec3126c346e006121c000fabb0034932175901fd90c001ff56c00fb8210c4b80ffffa1c007c82545d8947c27801fffb18289b380ffd6c01fff43e00039746197021ffffe864a2ec843c,0xeb9e003fe07801cba80bc100ffe0f001ffe25d0562407fc4d0c0003fe4601bb498cbc18face00fffd90944e5807f8ff003fd8f801bc930b4820feda5c5800000ffef0862a6c43ff3bb0007ff8504164721ff6ae00387e007f9c2a091820fffc8dad270000007060a326a83fdc01dfb003b8c01ff5b8035706143651ff3cc00e2b6001d182c00035384196541fe372a46000003fc7300660ca312a63c,0x446006961c000ff5d806a1042e4c031]]) (by decide +kernel)

private def q150 : List Packet := ([0x46213210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v150 : Ready 3 q150 := playPackets_sound (bs := [[0x22f00363691c00001ffdd08c624c07fffe97000ccb00712c8328603fdc7007f885360000d499059d0c7fbac03fd29801cb3809cb00f8fac003e03f000f69c83000007048c292e43ffc198001fef67600032536198451febf2180003e633c000fba830c0328ffee6e0032852c0001bb128bb418f1f801f39d8007e2e6001c3138ca3a8fd87800fff9dd80039734179631ffc29c00697f96000030935185601f57c44b8000006aa6003e604c326083c,0x424c001c28065c000003fd014c60c087fa6cd8000ffa9f001c1830ab1a0ffe00c001f67c01f5792169821fffc21f7ae000000e610c41588659803d2260007f3d70006e864326c03fd7601fe58c00c1d946250c6933000c07fe0001d81e000f95ec0006e6ca2f2043fffe8a1e700000c8d506014c7fb5efc0003feee01cb398cba98f84f60c00003ffc202890418ff00470001ffdc0d064c107c28c007ffe804a301263c,0x7fff9ac01aca309a380ff1a58007d2e01f086510542187f003ce688e000007fe21800d650864e007ffbbe000ffe5ac001b1928c9218fffff4670182401ffffd2c0034726108741ff62e003ffbc4a094b00fffeab007cc2485a4807ff71c003eb9ae00037345179401e71800f4ebc00069be0032af8007048c330e43fffe4ae0034985154621fef700ff87fb18000066ac82ac043c,0x1fde8c003fff601a8420cbc00f8b600ffe972c000c1cc85e0087fddc03fd47b780001cb4009ac00f7e01b93003ffac490a1a90cbbc007c9b380003ffab120b3810fad9800ff5d807e4dc8514807fffcaade0001a8320829a0ff8830019843000365b001cba90b9a90ff91ac001ffd95c05a5007ffffb4980bb180ffadc01ffd25c0525807ee3c007ffea680264803c,0x3f1598007ff3045178401f7f807fff0e0060e6c2a7283fff97c0007fb7c033706196201ffffee12a330ea3fda35c0007d4de001f0543136721f2978007ff67c01c9aa0a3b10ec5801ba5e000c6398001f50c0038972198701f286cc0001983e000c98ae0001cab209b290fe95141800000f82498000cc9945d2007f883e000ffe70ca28d00371c01fff9a920a8190f960c003ffdac00700a82e0863c,0x7e9700fe0c03e640e292e631]]) (by decide +kernel)

private def q151 : List Packet := ([0x46313210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v151 : Ready 3 q151 := playPackets_sound (bs := [[0x24858001b33003fc74c006860428d203fff18770001f4265159731fe5c01ffee7006e924292a431a6007e99fe00003ffa3930a1318fffff4325146201fff8ac000ffe8eca2cf003df806718f0000ff03e00708ea264a03febce001fffb00c99c0525407fd7c03ffca300b1180ff55c01fe38b000c20d44e0947d4327ec00000726c00dcd2300007080a26a403fff77003beeae00006840a32ac03c,0x7f897000ffe070a28d203fe1f73dc000007fba1bb3800000dd65055c8c7ef00d2df0007ff3980174601feb5760003e703000f849b0a9b00fffd9e01f5834197501f635c6b80000079300d858c000706c828ae03fff20c01f4053128401ffffec6ea2e5203ff913e0001ff558037453173021ffffeb0c632ce03f2b803bb130001febf38c0000e18d45d50c7f893003ff9d97c000072eca32a043c,0x3f9800191a4ec00003febf00650e62c6043fffed60070e6c20ae43fd07007f9009f000039265128301fe7807fd8c03eac0832a843fd0fc007ff5074163501fffff2ce630ea03fc02c007d6e01f2390132801ffffbb8066e0c32c8a3fc5c30007ed6e21b00000060eac2ae4c3fb37c000fffc1780030654180231ffff04f001ba298cb900f9e87380000fff0cea326ea3c,0x7e98f380003ed5c00fc8128bc818ff0a3001ffd8a504918c7fb3f003e7b00fa8218a9b90f95a8c5800000ffa5806708c305203ee67000ffeb24e2b06c3fc93801ffe41d451d407ffff949a8b1200f95abac00003028c00192e4e0000d258864d487f94d800fff126c2af28352c01deda700003ffba310a1b00fff26007f90f6000da10861180708c00d586c0007dfb7afc000006d20a306843c,0x114fc000fff3ee0038645179201a1e00ca6243800001fe7ffc000d4a0c6414c65f8033b5e0007ff4306129751ff8070c0000d1c180018f8e000e0c9451d807d5ac007e7dc007c71cc0000dce14526007e4c6001f2cefc00019b830ba318ffd3807f670063d60034875197801ff952e0003f11c00e160194398c2c90ffb93001ffa47000cca505a4807fa8c03e09803f0a4630f203ffffd81085d8c87f959800ffec03e906c2c4e63c,0x1f8b5f0003fc0ef00070c463260431]]) (by decide +kernel)

private def q152 : List Packet := ([0x46513210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v152 : Ready 3 q152 := playPackets_sound (bs := [[0x14601df2f2e00000ffeeb24248a03fff338001d03800de8cc0006e9262ac643fffe098032963165401ffa823800031dc01ff01282a9243fe383c0007ff2904128901f67807ffc600ca59440dd07fffd9f0070cea2b0683fffecdb000d490c50dc07fff0be003e4ae0306803fd97fc00077ec00d1a18001f9085198721ffff8f770001a3b28b3c80f9c7ce0000fff046a2a9043c,0x7fffe64a032c603fcd3007ff9382186901f39ac001ff8f80320451678319c9f0003b73e0007ff7594172831b3c034af001ffbbe0039685179401ff966003ff0a70007300e2c8ea3ffff8783800037435174201fe416003ffc9b28a8320fffff7095179531fed6c00fff080c2c5063fd1d6001ff778038204169301f1d949e000006ff00def61c00006b24c2b00c3c,0x3a0f483e000000db0e001d449aec0000032643158021ff2e3300001a8c034630019c028ac018c11c006d3f000ff55e006b0e42f0a03fdbe01ffe733c0000c09d4564107fd17c003ff933a0829a0f9606000ff61cc001a8498abc18ffffa1e00e1e54412087d4d9b00007f4580184c20c3818fc23003ffd6e00c81d45e5947ffffb3990c4900ffb1807ff7925183201feaf6003fcc170006c8a0272403c,0x7ea1803ff9b010c2a00ffd3807ff3475152901fa86007ffe7208210e63fff2f6006a300e2540660807dee01ffffec00680e42c6803f4700e6f007ff0964173801ffc9c60018f23130000037203135921fe177000ffec64832ec03fcecc007fe5c5c00036735189721f03e60007ff7605149201ffffe86ea2086434d58006763b0000ffec80a2a8643c,0x1fe13003ffc4a28b1ca0f8e600ffec12a2530a3ffffd00c86258079a1800353fb0001aec03fe0e50659c87ffea0516000036395124731f4ac47800007cd7007c994c41d487d1b00687803ffbc820ab020ff2a85e00000ff6019a7e000cc090659c071d8037935df8000007ff2754143721b1600d0fc007ff6834179041ff9300cf601fe68c42ec403ffa75800dfb0b000072b0630f203c,0x7ff9f91980000dda5048d007fff8f803ee60a210a63a38061266300000ffb006fdbf5780000036972164021ffffe860a330a63f2dc00ff04c01ca128b2c18fffff7905104831e5e00c895cc00007fabdd8000e0a50654807d31660001ffce1d0618107fe7c03fd5b78001bc828cac18ffffb0be000da114609147fcd600ff9f0036703149321ffffe04c62b0643c,0x3f38ace00007caf0068d8033506174031d8b800ebe01fe658032960185401fff99f3d3800000de6104094c7fff9d5b800036875182401ff86141c00000ff68360006926a250a63fb6c00fa95c0037830184301ff5ff000ff82c0194980c3900ff023b80007c2b11bc000006e724212643fe0b007ff4975156841feebb000ffe408a249003fce1801d5b0030499718000006a08c247283e5d68b00000ffe0ea82a5003c,0x7ec0e003ffa1028ba810f993cb80000f7300759b80039724160821ffff41c0192820bac00fffff9b4c00037584187501ffff96e0070c862e9243fd675c0007eab007da60c601487f2acae000018d3003434b0001c04909b010ff00b001f1b3de000072d06306e43ffffc0dd44e1007fe35800185f800e37f8001b3c00a1300d9e01ffff6745128531ffffeeca4272043c,0xfc7f2ce00001ff3e070000e15885d8c07ffffbac98a9300ff3fe007fb3c039056175621fee7803e7b00fac820bc280ffffc25800de41061e487ffff844a8cb900ff0a58007fad51580000e5a08611487fc3f003ff1380192a00b1900ffe9d60036f9800686ea2f2043fc5b006db7000db798001bc128cab80ff4b807ff9573175431c60c0031b18a3000001f53de0006a4c832ce43c,0x1fffcd16001cb820a0490fffff5c039784189641fe9a78003ff984909cc00ff7ac01ffae3000da0105a24c7faf007ff4eac0019942099320ff6df001f9c03f66c00dc914581c875f8034c4ec0001dfb0032ba3780000612ea312803edd803fff6345196031fffe438b7800000dc0d4566107fcacec0003f29803e64ea2eb263fe6ef300007ff6854198731fffff3006292a43c,0x7e3445c0000ff391cc0001c183091b00ff75807fe38e000e5d08591c07fcb7003f6300fbcc2883928ffc62c001fe5ddc000d218c661c07ffffe32c0006612828a0435]]) (by decide +kernel)

private def q153 : List Packet := ([0x46023210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v153 : Ready 3 q153 := playPackets_sound (bs := [[0x3ffff8946196401b3c03ffcee00f9ac90a2b00ff5c03fff11f8600000c0dd04964c7e6b007cb3007e1d144d9507ffffa2c98b9280fe07d7cc000003fc730064108306843fffe0bbd800034875142601f2d9e9b8000007fdca9c00033845187241ffffb8f001c82b0aca18f9c9dc4c000003ffc2830bb290ffa31c001ffc09505590c7fffc023c0006c46a290643c,0x3f4bbb0001fe70c00d0dc05e4c07de7c006eb00ff8eb80072a8626ac43fdfe01c8c030878006c086306a03f3d0ab78000003ffbaa109b810fff3e007ff2396172451ffc11c00664fcc0000e1e58425c87f834c003fe47801bc990c2b80fff71e0037dc8f7000001a3c18a1c10c0cb00073ea30000ff50c019ac00c3280fffface00e18084ca407f17007ffe4ce62c0e63fef00ff7398c0e00000068e0a20ce63c,0x38afc003fff6475182741ffffcf3800606a82b2483f47001949800f7e01a2ee000de548624c07f9a600ffa38070c08306843c4f80074d34300000ffe4806252803fdf870007fcff0039835173401fffe6c03e0508312843fffc7c01f7580156401ff6bc6c0000fff2c0a212a63fd9f007fb8e00dda145e0947f8ce00ffe8d0a252ea3fffe48e62e6c03c,0x7fff1dc60006852a2c46a3fe6b007f4e01f0784157401fd9800f28bc3b0000007c48e60001a3b18b3c00fffff4895156301ffff0784147521f4de2e18000007fa7f800c21884e5807fcde00eb9801f6904157201ffff63700194818a8410fdb30036fe007ff8962126401fffa5683000034236132901fd50d80007ff9806160831f3bc01ffe78c00692ea291243c,0x3fff0aeac000070ca62f2c43fc2d801f03e007c94d0649807c1ec398000018dae000f17006f0a428f003ffffd25d4592007fbac03fb980373c019a480a1400f88e00fff09b000d0094564c07fffe4601cc3a893a80fffcfec00730ec330a03ffffe41505d5807fb5d800ffbbc01c2300a2900ffb8c01fed9c00c0950651407fc8dc003e81c00e90c0068c4626ec43c,0x22e006886fc0000ffeb24c2ce4831]]) (by decide +kernel)

private def q154 : List Packet := ([0x46123210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v154 : Ready 3 q154 := playPackets_sound (bs := [[0x1ffffc3a90c2180fe16f4e00000fc5cf4b0000039325104321ffff2b3001bc828ab390fe04c003fc5bb8001a9c30942b0ff187001fe0860038324140721f38459c00001fa83c38000072ea82e4603fd6db0007ff5746178201fffff086a273043f1cfb0000ff7b806e08c2e8043fef89c0007fcde00e581c618107ffe2c7ce000037824174531ffffe50e62ace03c,0x7fffe8f20328403fd1cc006d3c00d17b000712c8286e03fffeeef000dc99051d887fcd5c003fd93801cb8209a900ffffe3f0037625109841f0a58007ff491c001ac390a3100cf601a9717600000faa3003ecb06248a03fffe9c0032bc40c00001c2830c9380ffffc4e00c9c1454d087fe3e00fb03003ef30a2a8063ffff557000d90944e1807f86ef8000ffe10ca20c4a3c,0x1fc0f003f6300fb1a28b2100ffff881300034280179601f56b8007ceca60001b1ba8931a8ff80c01ffe0094564107ff1a1800609760c00000d0d805d0c07fc7600ff517001c4b009ab00fe5e00ff1a6006e084246c03fffef061780000068d2a260c43b6c01d28c003fc2ec006872024f003ff869800c821780001cc2a0ba290ff266c001f187001c7600e0194582087f82818000ff99806a06c328c63c,0x7276007ffea8042ae803ffff358038390198401f557d80c000001fece86206c43e8a270000ffff2ee00006f00c2b0083fe6b1c0007e8e01f2365109521ff57b8003ffca91884190ff59c01ffe164c491c06d96003be08b18000007ff5036135601fe41f0001b1ec003fcadee0001abc3098420e0300792e003ffbb480ab380fffff0934138041fe12c00ffb78068e6a300863c,0xf8c01eebd07000003fff601a1c28a2b80fde7800ff55c01b3a18c2b00f8d370ec000003ffb91b092280fffff3054147921ffff860018130030596194701ffffe4e0c326843fd9e01ffcb8039234128431ffffee4c8312a03fffe84c00d0dc04d4807f8196000ff38f001ba930c34a8fd1c03ff8bf800de240495007fcb5800fff250828ea03c,0x7fc041c0000ffd746000730a4328e031]]) (by decide +kernel)

private def q155 : List Packet := ([0x46223210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v155 : Ready 3 q155 := playPackets_sound (bs := [[0x3ffff7324178531fe176003fefaf80018312883920fff7807faa1b00033452174321fef003ef6fb3000001a4f00343e60b000001aa498ab990ff10e007f87f0039075187201fe2977600003f406003ef2a8312c43fc37ac0007fa1c007d0158518c07caade16000001ffef00d0a545148c7fffd0f006850a280a63214c001a910c0003ff9349881398d7601b988a7000003ffa2b90b4b80ff3ae006ed38003f6e0064a86286a43c,0x3fff98f0033490129701f99807f026001b2298cc290fae6c003170c001da3c0036705189701ffffb8f001acb909c390fac098000fff204a326c43f6d71b800003fe8370006b0ec2af243bf6007ffe45f80033564128041ff9fe4c0000f82e00fa5b000670e8307203d6c01fffa03b0a4028fbdf6000ff3878007d580854c807fa12c0007ff8724129501f3c033f2b0001f8dc003469e000612e6330863c,0x7ffff380730a026c803fcaeb2c000076f00fd1e00dda4c561807fbac03ffac9b0cb200fa2bcef800000ffe0ac82b2803fc0f801ffd2094421c87d7601fff5dbc00070eac2a6c03964c001b80cb5800000dcce0018295f000033476167351fffa6517000037803103821ff79170000ff05c01b1020a4980ff7df30001fe2ec00e42085a0087ffffab410cb810ed9801e5df5600000fff064c2e6a43c,0xffd46001ffb0c00c0a185cc907ffffa1ba8c9c20e6601fffddc030983136421fb9c01fffb4018cb410ff3d8078260037b170001bb218c3480ff31630001feff580039376160741fbfb9878000007fadc03805412350187600d69b246000001fea580329531837018ff003b42b800069580382c01c4990c3900ff9bc01ff6b77b00000d224c4e1487fcff003ffc82189cc00c56c007eee49b000000ffed600706a826ac03c,0x71638007ffae3800612e620c863f28b000f9ff00395657000019a030a3918ffc77001ff89980038795189351ff5506600003e1806300000d1498519487e6601f313001cf600e0a4c4de487cc7801e3b800e439800183920cc300ffaea8b000003ff992b0ba280fb3c0b4c000003eb700fa10189ca90ff16c01fe07042f2a03ffffc1588596007da4d8001ffd0c94625007f8886000ff64e006e92a30a643c,0x7ee26003fce65cc00006f0ac328a031]]) (by decide +kernel)

private def q156 : List Packet := ([0x46323210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v156 : Ready 3 q156 := playPackets_sound (bs := [[0x13cc00fadae0001ffd241865a007ff894600077f780037592174201f226c0018ce00ebf10f000006a06c328c03feedc007f37f8001f8375159601ffc326001ec77ce00000e14d8559c07fa37e000fae01feae0c2eac43fcb570007f95e00dc210594107fe3f003fd2e01c9a289c210ff6f807ff6824137901f7a8c001fffb482891b80ff71c01ffcd2004c9007d2e01ffd2b006f04a32b003c,0xfe6001f67e300003f83380035062180521ffbde7800007f99600c94dc54a107cc82580001fe766003946012750180f0030ef5958000007ff4205126401f540607000001ff06c00e1d945d8807fe3e00d1b00654d7800034026126931fef700e39c007d78032085196451fb78073300ff9035137021ff3d960003f0fc00f82b20ab920fffff9324145301fffff1ce0006eca8330e63fd43006114c000e1a4c00070c48269203c,0x7fe0160003ffc04a898290fffff5c035873147031fbbb6600007ff4086109341fe106003ea16003ec6482d2a03fd10c007e1601f6392123401c2c03336007ff0732189301b7c034e8248c000001ffa7c00c82185da107cb8698b0000007d0e003cc1c001a28309bb10f3ce001d3b003fdcf006e50a2d0803ffbdc03f4c4d600000706ca2a1243fd683bc00007ce1801f4236185261ff4b00f99bc003ea52624c803c,0x7fff28c019b128bc480f926b2c0000373c01af00e0000e0c14558c07ffffc003fc03e00192030b49a8ff46c01fe36e0037905192741ffffc5f00037243123401af600ffffbb420b2280f903003be7001a336b000037640125401fea300ffea9002a4603ffeb801f28c01f0293197301a99800ec52e0001da7003578760000724ca2108a3ffffde49051d407fffd037000664ea26e803c,0x1ffe78e0037935160251adc0352c01f962c8f000001982b082310ffca580070b00ff4735195701ffffe604a2d0803fc30ce0001ffe125441d487f8bb003fe0b0066e4a2ce643e4b803fc5d8019b120ca900ff8ec0184b00376038000720e4291203fd0270007fb30cc000379651827419bdc003c702e00007fcedc0036745106941fe01f000fc6b6c00035806120631ffd858003ff2f006f24a260843c,0x18e7000f32c43800001f5a799800006a92c2c64a31]]) (by decide +kernel)

private def q157 : List Packet := ([0x46523210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v157 : Ready 3 q157 := playPackets_sound (bs := [[0xfddee001feab8036784198431fffff30e0250803f9b00fbdfb00030372127601fe6fdc000fd77003e04ec330403ffff5b8035732136501ffff053001acb38a2938f82600ffe04b000d5e10525407ff19c01c88ef000034603176521fe51f000fc4aac000325641280319d36000e100116000001fa3800ccc05b000006a8c6330c43ffffc9e1064d007f92e00ffe508030c403c,0x7eb700ffe86ca32ac43fc49801ff1d8e00039762148701ffffe526a286a43e1398700000fc7b0033802172801fedf530000d70b8001c7ec0037642157401fffe733f000036802163701fe9d6003fc4579c00007304e2ea843fb46003fc7f801c232882318f8b86000fff0eca26a403feeac007ff5304147901f7358c0001ffd19484d4086bb00e2acec00006a5e00332d80066e8032c403c,0x298c000efbb8001f1c573c00001cc128bb120fa3ac0e6000000ffb87780006e5282f2c63ffffe60d0415cc7fffdeec006e60c2e8c43fd1cc007fa1f800e61cc6414c7ffff949b094b80ff11c01ff50c00dd418594807ff2ef0019ca9f70000039735104721fe51c00ff2f8e0006f246327003ffc67b80001f836007c25c8520c07ff3ed8006c386d8000039085157031f11fe8e0000063f7000d1dbd7000006692a250863c,0x1dbe01a01e000fffe700cc15858208683803ba51c7e0000007dce40c00006a1062d2063fec01cfe69d6000000f989800d8e5060c807cef007fff0a462e8a03eedc00ffdf807cd6485d4087f850f700003ffb931899280ff125c001ff7700c0a4c5a48c7d6c0c0007f907800c124c552487c6afc0007cb3007d8c945914c7f94f800ffe8ec42b0e0319c0186cdad800000ffb780647202c9003fff3d76600006a0482d2a63c,0xfc1b801ffe415860e487f833800ffeec0a2b2c03fe5118001fe88180032643103521ffff1fe006c106306a43ffc8c03e126c30ac43fd2470007ff3794159801f74a49c000018616000c4a8c00060a64249003fffe6408250e03fffcfce0006f2ac3084a3fff1700373d45c0000181c28c3a98d7de001d18c5600000c9ab8001f8256193801f75806dfc00ffc18072cea292a43c,0x3fffff3c0030975135621f73e007ffadc01b03a8a3410ff7ee007ff3764176531f55c01fff3bd8001b4c20c3c80fffdc9e001f0425126941f18dc460000078f80364e0068ca4306e03fc77007e1fcae00001b3a809b100ff67c01fafc01f9724163901fc9807ff28c0190320b1820fffff9056147301ffff8ec01b9a90bc210ffff96b00064ac826f003c,0x1ffffb942092280d9f801a342de00000fbf9d366000000e5d884dc086d78030894180000695803d38072c482eac03fe53801ff7abb0000d61905d8d07fa5c03ff94b18bb400ffb36007ff4706160541ffffeec4a211283cc360006180ad800003ff83b28994a0ffffa0e00ca610661c87fde838000ff26418000670ea3240a3fffa16007d9d08655c07fffff7c006f04a2f2c63c,0x3f5d807718030a4180006d0642a8043fc65c007f885c00382051923018ce00c6bbe0001ee600d1e7e3800001c2328c92a0ff85b80c00001ffcd01849d507ffe693e00036750198301ffffe846a3304a3fe1f801f59c01bbe00c9c1859c94649c00f94cfb800001fe0a682d2083f6300ffe2d8034862136701fe69b8003f77803c7c01ac1a0cb200fffff5083186021ff226003fe561c00066eca2e1043c,0x1ffffa3c90b2280ff8d8c001f3c6f4580000064f28328c63998077fe003ffcb2a094380ff4600fba16000c0c94519407dad6001ffc0c94589407ffff94a00ab980fe9338000ff933b0001f7563158701f7cc01ff7fe003e124630e843ffae01fef9c00de54c5254c7f9366000fb15800fbb028b1400ffa74b0001f85807e61944d9407fffd8b00670a82d1203c,0x7fc5c00ff332c001a2c18b0210f927003fff0563124801f3d9c001fe20c86000033425174501fe31c00fe1e80e00000d258c4d5007ffe54733d80000035694189741fec300d0f007441b800039706123601ff6d7000ffea52820ec432fc01a5186bc000003ffba4289ca90ff596007fccb003062315460192e00fffcaf560001c8428992a0ff6c5bc0001ffb9c00e250c550807fd5600fd07003e050a2e7283c,0x1e357a7800001a4fc003f8c01c9a28cc118fbf4a9f800000fff120c2c68a3fc6a70007fe27800ca4145e140771e0031fc30001e0c03fe5c0c5ce087fea51ec00003fde5a1300000610e8312e635]]) (by decide +kernel)

private def q158 : List Packet := ([0x46033210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v158 : Ready 3 q158 := playPackets_sound (bs := [[0xffe89e000c58e001b3c90ca900ffffc8c032406165721ffd4b00793c00e5610589cc7fa66e300003fd9b600191ca8b1820fff6f00ff7204184321ff3fc00fae362c000036754189041fff9780c00032675185601fcdc8bb000001ffc9d18562407e77007fff24ca30e0a3fe512c0007f957c0030564156241fea3dd80003ecf80340c01a4bb090328fffc34c006e84a30c683c,0x3f4045c0001ffd8f000c1e10590c86d9c00c696001ffd4a0049d007ffffeb006c64a2b2e03ffffe0e40499407fe69e000f1c700070adbb00000c2608594087fb1bf0003ff4b000f81c9092300fff2778003cd1a9e0000070a0c2a4e83fffed9c00e4c10518c07ffe26ce00037642167321f6ae007dd6019030037560070f202e8603ffffd008c4d5007f9ae00fff30682cf003c,0x1fa50c003fde1c006086c2046c3fce06001ffe61cc4090c7f8f3c003fd24c0065086250063e5279d800003fcfd801c3498b1480ff2dec001f3f98007ce5485d2007cc8bc0007ff8425154021fec56003ed7803e0e8628d043fffe54c00d8c94625487f93b003fcfd801bcc2884c10c0ef0007269e878000003fa1803e6a84308a03ffffd9e144d6107c77007ffe04c82f0643c,0x1ffffb3c006b2e4308603fd3dc007c953300006f0682ea063ffffde5184dd187fff1c5e0980000032864174531ffffe0cea2e4a039fe006103c000f9295eae000000dda5451a087fbc6c003eff00c99e3000068b262e4803ffffc1e4c592487ffff944a09a380d266001fcf90d800000ffa38070e0a2a4c83ff1803fff7964126831feeb00ffe6c4a2e8643c,0xfc27801f1e78007c0d1460c1069700fffe8e01cbab0a3028f82600ffe12a4324803fe4601fe97c00d0940558807ffba0c0003fd6a3300006d04832e483fc44b0007e4ac007da61055c087dfe01f176006ccbce000030347103761fbc0342f8007c3c81b000006500c264ea3fdbe01ffc26145e4947d9f007fbac030962175801ffffea86c250c03fc87de0001bdc03f05c8e00000680ea2c6043c,0x3fb660073b8038f20b8000066ae82ea0631]]) (by decide +kernel)

private def q159 : List Packet := ([0x46133210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v159 : Ready 3 q159 := playPackets_sound (bs := [[0x16f6003e38c718000006aae003ee0c4272a43fa9db1800003ffcc028c3900ff80c01fea18036743198501ee600fffebb801c3218a3980f4e01ffc4070007da548655087fbceb0003fc109fc000068a4628e603feb870007ff4625198231fffd3d800fca118ac310ffefc01fe5ec00d24c05d4807fe0c03ff9bb00ab900ffffabb0033624158401fe7edc000ff678070c0a280643c,0x1fffd03700070ae4265203ff9a9800d2e01cbb2890320ffffb6dc0032974125301ffffeaf082eca03ff29b0007f81e07000030294196041ffc473000729f80034975186031f6b0c001ffe41905e5487ddcc007ff8c30019932093b18ff87e007f9663d80000e600c4e1c07ff8d807d82a660000035034108931ffebf007ff268014960190600c994e0001fb1806472026ec03c,0xffffd241848e547ffff9b428b4218ffc13001fe972c000d25884e4807fd8036b6006d4d8003b7230001b1ba0c2a18c8b801c27cc0003f1fb000f993a8ba180ff4c006b3444d8000003ff812a0c2820ffff91f6000e1908614807fb3c03ff90228b2c80ff1058007c020c000730a4304603fcff801f65c41c00001b93209c480ff20b001f4bb780006c0ea2e08a3fc670062b6003cff95600000708e420ea43c,0x69730003107a578000007fd4f800d24184c91463b803ff9ab78000f84c20bc920fffff8647170851fe7d7000ffd5e0066a8c24d203f8300fc6c03e92c02ea603ef700fff5f8032735165241ffa700ff2eb60006e108205063ed50c418000003eabc00fa83a0cc320ffffd13800ca1d46518c7f8633f00003ffc2490c2190fffff8472168501ffffdf807290a3300a3c,0x7ff9e04780000de08c415887fa9600fff24ec248e03f78c00fffe581c610d47d11801ffe520865cc07fa4ccc0003fcf85800184490cb290ff9d42f00001fe97b000d8c14648d07f908f0003fde7c007072a2e1063ff2b6700007f9106000c8dd44a40c7ffe1fcfa7000000dc80c592087ffff3601c0218cb810fffff7265185721ffaac00ff17d60006eb08253003c,0x1dc4c007fbfc03e50802ce4031]]) (by decide +kernel)

private def q160 : List Packet := ([0x46233210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v160 : Ready 3 q160 := playPackets_sound (bs := [[0xfd88c007f89f800e01184da547ffff83a289a820fffff9475138701a81800dafe300007fa5600de4d4592087ffff0601829b0b9928ff5b807ec978001c82b0a43a8ff7f7001fe03e0034892195801fe0a60034ac01c092ab0000035436142361fe6b38003ff0b6001b1c289a290ff896f0001c57003a38066b24252803ff13c007ff7295187501f028c57c000001fcd806130632c643c,0xe8959be0000037ee0072300cd188559087ffe41803f0c0a28a04302600774f000fdbc03eb30026a4036ce0064336c0000ff01e006b28c2e6a43fff058c00194ba884118ff3bc01fe108e00038524195421f669996000007f9abc0038394103721ff087c000ffc980610642a6c03f3e006ec7000fbe6f8000d65085a5007daf007e7c00fc9920b4018f983003ffd6a58000d8e40658c07fffc3c92c000072e8a2a0e43c,0xd16000eedc35800001ffd00d46254c7f9e76000ff8392c0001a3a909ca80ce180181a07d30000003ffba1189ba80fff3bc001ffd9e00520807ffe0e78003eb304312c03ffffe619460dc87fb7c03fe2f801ca130a9400ff3caee00007c75e001f0872196501fe933000ffaeec001b1920abc98ff67807fbc00d141c0006a806330a435d807fff407000d608c4e5c07fc41800fe7c03f2b002e4603c,0x3f6b003ffb5caf0000070cea280a43fffec300d1e0060c807fffd3d5c000730e42c4603e3409c0000d9e01a9b460000c10d45900c7f81bf0003f8300fabc90a4c10f8620f80000ff59c01c0130a9300ff0abb0001ff5f8035072184301ffa638003fe44c006f0a63210438c8c001b2ecb00003ffa1c90aa300fffff7582175621fe20d70000fe9c034985196251f7b807ff80d2600006a46e20ac63c,0xfc4f801fea0b000e51484d1807f887003ec0e003e872a30c483f1e3fc0000d67006244600030836157401ffff1dc0191ba8cbb20c63801a9d30003ffb4838b9ca8ffd5e007f8c97c00039645123041ffe2db8001bd9de0000e1098660c07ffffb8228839a8ff3c03fdbe01f5493142601fff23000d6e01fef2c42d0803fffe0860030376192531fe4d98003fe606c0006850c264ca3c,0x7ff84b003e4ae0290a031]]) (by decide +kernel)

private def q161 : List Packet := ([0x46333210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v161 : Ready 3 q161 := playPackets_sound (bs := [[0x1fb0c03fc1cc84da007ffe25cb0000d24d854dd07fffd77801bc9a0c1b00ff8d530001ffce4c000e50d854e507f5530007dac00cc143600001b38109ab80fffff9530164301ffff1fb8006ce4a2f2a03fe1fe0018ce00ff0283194731b8fe000cf3d30c000007ff7e00d8c08615807c935c0007fab600183aa0bab00ff4fe000e4601e87800d5e4c5d0807fffc83006d2682a5003c,0xfce2e001ffb93e00038456127901ff9d6003e39803eb2e0272c03fef5e001ff7700c1c90611487fff0c003ff92a30b4900ffffcb028a0190ce1e001d1dfab000003ff9cc10cac10fffd91c007dd65048c107fc6c03c5c01c9dec00036234135701f04c01fffbf80033854154621fef700ffee684252c03fc0a30007ffec030356165041feb700ffed0082ca083c,0x76ce007fdc6c2c000033295136701fffff248a3124a324e0067b5fe00003ed5c00e11c0614807fafa38000f8d80fc000032965159621f1b4e0007ea180186b1e0000d5e48565887ffffb229083990fffff6205108321fe39803ffab1209a300ffb5e180007ff6452138601fe23803aa360006273000ce1d46254061f180033ed3818000007ff0735198401f52ac001ffcfdf000610e8325063c,0x57c03adbbd800007fdfc6000d49d064d887ffffa3b0094980c27801c38bc7c000003fca54c4d1807ffffb4828acc20ff518c5800007ffa7700033096187061fe0dec000fff39600070e8a284c03ec5803fdaf007e251c611d47d820c0007ce3c006d2e4292c43fd2e019ab003fc1a10519c87f837003fdb380181c90b1200fa8c03ff8f6300030536127831fbc03ffc8f003e85002d2403c,0x3b5b003fff4207163401be9800f68fc96000001ffd50984a0d07cd5f6000184b003fe1c8c4d5c0666c00c79e001d116000f207700006a4c82ace63fe705c0007ddacf980000198228aa410ffc4b8006777000f58b8001cc3a0ba810ffc7e007ff9702193601ff3cc00fcbece600000e18905900c7fffe75c00652062e0843ff925800e4a95d800001abc9082c10fbdc03c2c4700001ff6300e01085da007fac86bcc000003e49c00da7bc00066e4c32a803c,0x3fba2c001fc4b8006d2082f04631]]) (by decide +kernel)

private def q162 : List Packet := ([0x46533210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v162 : Ready 3 q162 := playPackets_sound (bs := [[0xffffda508610c87f6fbf270000007eb3c700006b0c62e6403ff6be6e00001ffbaae00035742129401fef700f9906f000030685106531fffff12862b2863ffd7300348dbb0c000001ca328bcc10fffff3950124301ff55803f2b7000fca310b0190fde01d9d78c70000003ffaba189c380f949800fffe41cc5a1087ffcd807ee3e00036835152741ffffe924a2e7043c,0xfdc0b8001fe48c68d80000033047142371fea66003ffcb410ac200fffff0237183901fa86000df86001ff4d2e00037862124901f8b3c001ffca00c596007fc246000ff7ff80064c6a20d263fff13bdf80000610a4272803fe3b007ff4326148031fff8fce380000c98d04e6007fffc67007240a2f0403ff17c007fd770039306160821fd9c01ffe27006d0ea2e48a3c,0x1dbe6001ffc647c0006126e210ca3fe27007f815800d5c0c550807ff5c03feb70066ae026480301e00634060003fac7000e581c5ce507ffff84928a0498ffffb7358000e4194651c87ff1e00ffe8f0a252ca367807e8e003ff98128c33a0ff34c01feb4af0000d1d58649587fffdee01a1c90b2180fffff9f0037364153201ffff9180726a8304063c,0x7fff71c01ca1a89b900fa00e000ffcbc01b11a8c83a0ffff35ead800001bc2a082b98fe6c03ef9e70000c0d946500c7ffec4cc18000039826187301fe4b4c000ffec80a2e0c43e17ef7800003e9700ea18019cb00c9b00ffe1a6003d2ff80006a0e8304603e78068d181f000000fe6c034523183921ffffe6b08325003f31667c00000ffe720a306a43ffed3c00345fae00006b00424ca03c,0x1fff0c003ffbca30bcaa0fa17003ffc2490a4990fd6dc4600000ffafc0181b289b820fbdc03ff9c30035834106231fffff600fc92b0aa318fe84c0032fc01ffe4c906258c7e9c00e0b006f5803fe00c859e407fcee00ff518072ce0306e03ff3e01f43ac0019a82083990ff737001f3c03d0c01a3c28bc9a0ff3a2b0001f1d18007d4e50551c07d0cb06000018acc00389460006a528324e03c,0x388b003fd18c006708a2506a3fcd030007ff4932135201ffffec10a24c083fd9e01fe082918000036543163721ffffece48308e03fcbf6001ffe01d04114c7fd2c03fcedb00066f202e5203ffa3c007d7fbab0000072c0626b243ffffc18d04e1407ffc600f906c003e070a2e80a31dc01e48e000ff0fd80060c6a30c803fcf601f933800610ea2b0c43c,0x7fffe508c2e4a83edd803fff9580184501ff3fc00fb4f003e108c2e4683ff7030007e531be00001c9428cb980ffffaec032584134801ffe105c0000fd07003f12ea330c83ffffd940c580c87fffdbb006cf00284603fe936001fd3e007d92084d1887fffc1e600184b20bcb10c4db8001ffa2c00fa2980c2900d2b006436c000fe8b003e652c30ac63c,0x31c00e1398001ffd4e084d2407d1f98c00007ff8023175301fff0c00ffea8e62d0e43fac01ed721600000f2bc006b6f0b00000d62505640c7ff32c01feed04320c43ffffd1e484de487f8f3c003ff84320a3290eddb8001b6b9700003e04c00cd1c064d407ffff84930ac120fd5c40b000003fff601b9c809b100ff46c01ffe1c9455e107796003449180007e110c0007046a2ae463c,0x1cb5ce0001ffd0e405d8c07ffebe2c000ce5c8425087fcab003fc57d800192418c3480ffaee007ff2053162401ffffec8ea2b2c03ebd803e07c00ff0284197421ffff34b78000652a8250063fffe40e82e0a83b1807fffd01945d8c876300d3bdf16000001fe7b00d41184250c7fffc2cc0061128292603e9700f82e00d431a70000068a0c280ea3c,0x7fdc01fe83803f20c82eca03f2b803fc970001fcd807e54c8660807ffff9e01b13a8c4a80fff9755800030784157801ffff52c01b81a8b8128fffff0374164321fe2d3000f813003f2e08206a43fcaac007dbb007d8d50595c07dc9c007ff7645156041fffff2ae42f2843fd9458001ffc90d84a1406ff00fffdf30064ac82a8403c,0xfc6efc0007fe52c0038604179601feebb000eef0068cfec0000e4dd849a107fdc600fc6bc003eb0ec2b1243fffea300e5c1450c807fa8600d8601fe520a2c08435]]) (by decide +kernel)

private def q163 : List Packet := ([0x46043210,0x46143210,0x46243210,0x46343210,0x46443210] : List Nat).map unpack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem v163 : Ready 3 q163 := playPackets_sound (bs := [[],[],[],[],[]]) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem qcomplete : (((((((q0 ++ q1) ++ (q2 ++ (q3 ++ q4))) ++ ((q5 ++ q6) ++ (q7 ++ (q8 ++ q9)))) ++ (((q10 ++ q11) ++ (q12 ++ (q13 ++ q14))) ++ ((q15 ++ q16) ++ (q17 ++ (q18 ++ q19))))) ++ ((((q20 ++ q21) ++ (q22 ++ (q23 ++ q24))) ++ ((q25 ++ q26) ++ (q27 ++ (q28 ++ q29)))) ++ (((q30 ++ q31) ++ (q32 ++ (q33 ++ q34))) ++ ((q35 ++ (q36 ++ q37)) ++ (q38 ++ (q39 ++ q40)))))) ++ (((((q41 ++ q42) ++ (q43 ++ (q44 ++ q45))) ++ ((q46 ++ q47) ++ (q48 ++ (q49 ++ q50)))) ++ (((q51 ++ q52) ++ (q53 ++ (q54 ++ q55))) ++ ((q56 ++ q57) ++ (q58 ++ (q59 ++ q60))))) ++ ((((q61 ++ q62) ++ (q63 ++ (q64 ++ q65))) ++ ((q66 ++ q67) ++ (q68 ++ (q69 ++ q70)))) ++ (((q71 ++ q72) ++ (q73 ++ (q74 ++ q75))) ++ ((q76 ++ (q77 ++ q78)) ++ (q79 ++ (q80 ++ q81))))))) ++ ((((((q82 ++ q83) ++ (q84 ++ (q85 ++ q86))) ++ ((q87 ++ q88) ++ (q89 ++ (q90 ++ q91)))) ++ (((q92 ++ q93) ++ (q94 ++ (q95 ++ q96))) ++ ((q97 ++ q98) ++ (q99 ++ (q100 ++ q101))))) ++ ((((q102 ++ q103) ++ (q104 ++ (q105 ++ q106))) ++ ((q107 ++ q108) ++ (q109 ++ (q110 ++ q111)))) ++ (((q112 ++ q113) ++ (q114 ++ (q115 ++ q116))) ++ ((q117 ++ (q118 ++ q119)) ++ (q120 ++ (q121 ++ q122)))))) ++ (((((q123 ++ q124) ++ (q125 ++ (q126 ++ q127))) ++ ((q128 ++ q129) ++ (q130 ++ (q131 ++ q132)))) ++ (((q133 ++ q134) ++ (q135 ++ (q136 ++ q137))) ++ ((q138 ++ q139) ++ (q140 ++ (q141 ++ q142))))) ++ ((((q143 ++ q144) ++ (q145 ++ (q146 ++ q147))) ++ ((q148 ++ q149) ++ (q150 ++ (q151 ++ q152)))) ++ (((q153 ++ q154) ++ (q155 ++ (q156 ++ q157))) ++ ((q158 ++ (q159 ++ q160)) ++ (q161 ++ (q162 ++ q163)))))))) = starters := by decide +kernel

private theorem verified : Ready 3 starters := qcomplete ▸ (readyJoin (readyJoin (readyJoin (readyJoin (readyJoin (readyJoin (readyJoin v0 v1) (readyJoin v2 (readyJoin v3 v4))) (readyJoin (readyJoin v5 v6) (readyJoin v7 (readyJoin v8 v9)))) (readyJoin (readyJoin (readyJoin v10 v11) (readyJoin v12 (readyJoin v13 v14))) (readyJoin (readyJoin v15 v16) (readyJoin v17 (readyJoin v18 v19))))) (readyJoin (readyJoin (readyJoin (readyJoin v20 v21) (readyJoin v22 (readyJoin v23 v24))) (readyJoin (readyJoin v25 v26) (readyJoin v27 (readyJoin v28 v29)))) (readyJoin (readyJoin (readyJoin v30 v31) (readyJoin v32 (readyJoin v33 v34))) (readyJoin (readyJoin v35 (readyJoin v36 v37)) (readyJoin v38 (readyJoin v39 v40)))))) (readyJoin (readyJoin (readyJoin (readyJoin (readyJoin v41 v42) (readyJoin v43 (readyJoin v44 v45))) (readyJoin (readyJoin v46 v47) (readyJoin v48 (readyJoin v49 v50)))) (readyJoin (readyJoin (readyJoin v51 v52) (readyJoin v53 (readyJoin v54 v55))) (readyJoin (readyJoin v56 v57) (readyJoin v58 (readyJoin v59 v60))))) (readyJoin (readyJoin (readyJoin (readyJoin v61 v62) (readyJoin v63 (readyJoin v64 v65))) (readyJoin (readyJoin v66 v67) (readyJoin v68 (readyJoin v69 v70)))) (readyJoin (readyJoin (readyJoin v71 v72) (readyJoin v73 (readyJoin v74 v75))) (readyJoin (readyJoin v76 (readyJoin v77 v78)) (readyJoin v79 (readyJoin v80 v81))))))) (readyJoin (readyJoin (readyJoin (readyJoin (readyJoin (readyJoin v82 v83) (readyJoin v84 (readyJoin v85 v86))) (readyJoin (readyJoin v87 v88) (readyJoin v89 (readyJoin v90 v91)))) (readyJoin (readyJoin (readyJoin v92 v93) (readyJoin v94 (readyJoin v95 v96))) (readyJoin (readyJoin v97 v98) (readyJoin v99 (readyJoin v100 v101))))) (readyJoin (readyJoin (readyJoin (readyJoin v102 v103) (readyJoin v104 (readyJoin v105 v106))) (readyJoin (readyJoin v107 v108) (readyJoin v109 (readyJoin v110 v111)))) (readyJoin (readyJoin (readyJoin v112 v113) (readyJoin v114 (readyJoin v115 v116))) (readyJoin (readyJoin v117 (readyJoin v118 v119)) (readyJoin v120 (readyJoin v121 v122)))))) (readyJoin (readyJoin (readyJoin (readyJoin (readyJoin v123 v124) (readyJoin v125 (readyJoin v126 v127))) (readyJoin (readyJoin v128 v129) (readyJoin v130 (readyJoin v131 v132)))) (readyJoin (readyJoin (readyJoin v133 v134) (readyJoin v135 (readyJoin v136 v137))) (readyJoin (readyJoin v138 v139) (readyJoin v140 (readyJoin v141 v142))))) (readyJoin (readyJoin (readyJoin (readyJoin v143 v144) (readyJoin v145 (readyJoin v146 v147))) (readyJoin (readyJoin v148 v149) (readyJoin v150 (readyJoin v151 v152)))) (readyJoin (readyJoin (readyJoin v153 v154) (readyJoin v155 (readyJoin v156 v157))) (readyJoin (readyJoin v158 (readyJoin v159 v160)) (readyJoin v161 (readyJoin v162 v163))))))))


end MiddleSymbolWide

namespace MiddleSymbolWide
open OMA.S_oeis_a376118
open CryptPrime CryptPrime.Stream CryptPrime.Exclusion

theorem solve : OMA.R_oeis_a376118_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro p hp hb hcard long
  dsimp only
  intro repd late
  apply excludeWide verified hp hb (by omega) (by omega)
  intro t j jsmall jlen tl hs eq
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
  have notShort : ¬ (Nat.digits 10 p).length ≤ 18 := fun s =>
    (Nat.not_lt_of_ge long) ((Nat.digits_length_le_iff (by decide : 1 < 10) p).mp s)
  have tlen : t.length = 10 := by omega
  have repeatCenter := rep.mpr repd
  have non : ¬ (t.length < 10 ∨ t.getLastD 0 ∉ t.dropLast) := by
    intro h
    exact h.elim (fun h => (Nat.not_lt.mpr tlen.ge) h) (fun h => h repeatCenter)
  have pos : t.idxOf (t.getLastD 0) = half.idxOf (half.getLastD 0) := by
    rw [eq]
    exact sig_center_position hn
  have late' : 5 ≤ half.idxOf (half.getLastD 0) := late
  have late2 : 2 ≤ half.idxOf (half.getLastD 0) := (by decide : 2 ≤ 5).trans late'
  rw [group,if_neg non,pos,if_neg (Nat.not_lt.mpr late2),if_neg (Nat.not_lt.mpr late')]

end MiddleSymbolWide

theorem OMA.solution : OMA.R_oeis_a376118_R1_H3_R1_H1_R1_H3_R1.H4 := MiddleSymbolWide.solve
