import OMAReductions.R_oeis_a376118_R1_H3_R1_H1_R1

-- Reuses the merged census by @lastguru-net, with its original credits below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a376118.R1.H2.R1.H1.lean

/-! Exact census of the A376118 terms below 10^20 with at most two digit symbols.

The packet verifier follows https://github.com/lefttosolve2/open-math-agents/pull/221507,
which extended @qma951654-ctrl's length-17 machinery in #180803.
Canonical half-words determine the odd-length palindromes. Each row either
certifies two different prime assignments, excludes all assignments, or
certifies the unique prime and excludes its alternatives. Certificate data
is untrusted and checked in the Lean kernel.
-/

namespace CryptPrime

/-- Repeated squaring with a fixed recursion depth. The separate exponent bound is verified. -/
def powerMod (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % n
  | t+1, a, e =>
    if e = 0 then 1 % n else
    let b := powerMod n t (a*a % n) (e/2)
    if e % 2 = 0 then b else (a*b)%n

theorem powerMod_spec (n t a e : Nat) (h : e < 2^t) :
    ((powerMod n t a e : Nat) : ZMod n) = (a : ZMod n)^e := by
  induction t generalizing a e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [powerMod, he, ZMod.natCast_mod]
  | succ t ih =>
    by_cases he : e = 0
    · simp [powerMod, he, ZMod.natCast_mod]
    rw [powerMod, if_neg he]
    have hd : e/2 < 2^t := by rw [pow_succ] at h; omega
    have ih' := ih (a*a%n) (e/2) hd
    rw [ZMod.natCast_mod, Nat.cast_mul, ← sq (a : ZMod n), ← pow_mul] at ih'
    split
    next even =>
      rw [ih', show 2*(e/2)=e by omega]
    next odd =>
      rw [ZMod.natCast_mod, Nat.cast_mul, ih', ← pow_succ',
        show 2*(e/2)+1=e by omega]

def residue (n a e : Nat) := powerMod n 80 a e % n

theorem residue_spec {n a e : Nat} (he : e < 2^80) :
    residue n a e = ((a : ZMod n)^e).val := by
  rw [← powerMod_spec n 80 a e he, ZMod.val_natCast]
  rfl

end CryptPrime

namespace CryptPrime
open OMA.S_oeis_a376118

def assignments : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (assignments k).flatMap fun t => (List.range 10).map fun a => a :: t

theorem in_assignments (ds : List Nat) (h : ∀ d ∈ ds, d < 10) : ds ∈ assignments ds.length := by
  induction ds with
  | nil => simp [assignments]
  | cons a t ih =>
    exact List.mem_flatMap.mpr ⟨t, ih (fun v hv => h v (by simp [hv])),
      List.mem_map.mpr ⟨a, List.mem_range.mpr (h a (by simp)), rfl⟩⟩

def value (key ds : List Nat) := Nat.ofDigits 10 (key.map (fun j => ds.getD j 0))

def choices (key : List Nat) (k : Nat) := ((assignments k).filter
    (fun ds => decide ds.Nodup)).map (value key)

def digit (p i : Nat) := (Nat.digits 10 p).getD i 0

theorem getD_is_get (xs : List Nat) (i : Nat) (h : i < xs.length) :
    xs.getD i 0 = xs[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem digit_lt (p i : Nat) (h : i < (Nat.digits 10 p).length) : digit p i < 10 := by
  rw [digit, getD_is_get _ _ h]
  exact Nat.digits_lt_base (by decide) (List.getElem_mem h)

structure Models (p : Nat) (key reps : List Nat) : Prop where
  len : key.length = (Nat.digits 10 p).length
  reps_ok : ∀ j : Fin reps.length, reps[j.val] < key.length
  keys_ok : ∀ i : Fin key.length, key[i.val] < reps.length
  labels : ∀ i : Fin key.length, digit p i.val = digit p (reps.getD (key[i.val]) 0)
  distinct : (reps.map (digit p)).Nodup

instance (p : Nat) (key reps : List Nat) : Decidable (Models p key reps) :=
  decidable_of_iff' (key.length = (Nat.digits 10 p).length ∧
    (∀ j : Fin reps.length, reps[j.val] < key.length) ∧
    (∀ i : Fin key.length, key[i.val] < reps.length) ∧
    (∀ i : Fin key.length, digit p i.val = digit p (reps.getD (key[i.val]) 0)) ∧
    (reps.map (digit p)).Nodup) ⟨fun h => ⟨h.len, h.reps_ok, h.keys_ok, h.labels, h.distinct⟩,
    fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩

theorem covers {p q : Nat} {key reps : List Nat} (m : Models p key reps) (same : SamePattern p q) :
    q ∈ choices key reps.length := by
  let ds := reps.map (digit q)
  have lq := m.len.trans same.1
  have digit_eq (i j : Nat) (hi : i < key.length) (hj : j < key.length) :
      digit p i = digit p j ↔ digit q i = digit q j :=
    same.2 i j (m.len ▸ hi) (m.len ▸ hj)
  have distinct : ds.Nodup := by
    apply List.nodup_iff_injective_getElem.mpr
    intro i j eq
    have hi : i.val < reps.length := by simpa [ds] using i.isLt
    have hj : j.val < reps.length := by simpa [ds] using j.isLt
    have eq' : digit q (reps[i.val]) = digit q (reps[j.val]) := by simpa [ds] using eq
    have eqp := (digit_eq _ _ (m.reps_ok ⟨_,hi⟩) (m.reps_ok ⟨_,hj⟩)).mpr eq'
    have c := m.distinct.getElem_inj_iff (i := i.val) (j := j.val)
        (hi := by simpa using hi) (hj := by simpa using hj)
    exact Fin.ext (c.mp (by simpa using eqp))
  have all_digits : ∀ d ∈ ds, d < 10 := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hj
    exact digit_lt _ _ (lq ▸ m.reps_ok ⟨i,hi⟩)
  have belongs : ds ∈ assignments reps.length := by simpa [ds] using in_assignments ds all_digits
  apply List.mem_map.mpr
  refine ⟨ds, List.mem_filter.mpr ⟨belongs, by simpa using distinct⟩, ?_⟩
  rw [value, ← Nat.ofDigits_digits 10 q]
  congr 1
  apply List.ext_getElem (by simpa using lq)
  intro i hi hq
  have hx : i < key.length := by simpa using hi
  have hk : key[i] < reps.length := m.keys_ok ⟨i,hx⟩
  have hr : reps[key[i]] < key.length := m.reps_ok ⟨_,hk⟩
  have z := m.labels ⟨i,hx⟩
  rw [getD_is_get reps _ hk] at z
  have w := (digit_eq _ _ hx hr).mp z
  rw [digit, getD_is_get _ _ hq] at w
  simp only [List.getElem_map]
  rw [getD_is_get ds _ (by simpa [ds] using hk)]
  simpa only [ds, List.getElem_map] using w.symm

/-- The threshold discards only numbers shorter than the original digit pattern. -/
def boundedChoices (key : List Nat) (k : Nat) :=
  (choices key k).filter (fun q => decide (10^key.length ≤ 10*q))

def exclusions (p : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | x::xs, d::ds => (x == p || (1 < d && d < x && x%d == 0)) && exclusions p xs ds
  | _, _ => false

theorem exclusion_sound {p q : Nat} (xs factors : List Nat) (ok : exclusions p xs factors = true)
    (mem : q ∈ xs) (prime : q.Prime) : q = p := by
  induction xs generalizing factors with
  | nil => simp at mem
  | cons x xs ih =>
    cases factors with
    | nil => simp [exclusions] at ok
    | cons d ds =>
      simp only [exclusions, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq] at ok
      rcases List.mem_cons.mp mem with rfl | ht
      · rcases ok.1 with h | ⟨⟨h1,h2⟩,h3⟩
        · exact h
        · rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega
      · exact ih ds ok.2 ht

theorem term_of_cert {p : Nat} (key reps factors : List Nat) (hp : p.Prime)
    (pal : (Nat.digits 10 p).reverse = Nat.digits 10 p) (m : Models p key reps)
    (check : exclusions p (boundedChoices key reps.length) factors = true) : IsTerm p := by
  refine ⟨hp, pal, fun q hq same => ?_⟩
  apply exclusion_sound _ _ check _ hq
  apply List.mem_filter.mpr
  refine ⟨covers m same, ?_⟩
  simp only [decide_eq_true_eq]
  rw [m.len, same.1]
  exact Nat.base_pow_length_digits_le _ _ (by decide) hq.ne_zero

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
  rw [residue,ZMod.natCast_mod,powerMod_spec _ _ _ _ h]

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

structure Verified (n : Nat) where
  rest : Nat
  prime : n.Prime

structure VerifiedFactors (fs : List Nat) where
  rest : Nat
  primes : ∀ q ∈ fs, Nat.Prime q

def collect (check : (n : Nat) → Nat → Option (Verified n)) :
    (fs : List Nat) → Nat → Option (VerifiedFactors fs)
  | [],b => some ⟨b,by simp⟩
  | x::xs,b => do
    let v ← check x b
    let vs ← collect check xs v.rest
    return ⟨vs.rest, fun q h => (List.mem_cons.mp h).elim (fun he => he ▸ v.prime) (vs.primes q)⟩

/-- Try exactly the potential divisors 2 through the integer square root. -/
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

def verify (trial : Trial) (base : Nat) : Nat → (n : Nat) → Nat → Option (Verified n)
  | 0,_,_ => none
  | fuel+1,n,bits =>
    if n ≤ base then
      if h : quickSmall n = true then some ⟨bits,quickSmall_sound h⟩ else none
    else if bits%2=1 then do
      let (a,args) := gamma (bits/2) 16 0
      let (small,r) := groupedPeel trial (n-1) []
      let (large,rest) := peelBig 32 r args
      let q := (small++large).foldl max 0
      let m := (n-1)/q
      let qb ← verify trial base fuel q rest
      let b := residue n (a+1) m
      if ok : pockTest n q b = true then
        pure ⟨qb.rest,pock_sound qb.prime ok⟩
      else none
    else Id.run do
      let (v,b) := gamma (bits/2) 16 0
      let a := v+1
      let (small,r) := groupedPeel trial (n-1) []
      let (large,tail) := peelBig 32 r b
      let fs := small++large
      match collect (verify trial base fuel) fs.eraseDups tail with
      | none => return none
      | some vs =>
        if ok : fusedTest n a fs = true then
          return some ⟨vs.rest, fusedPrime n a fs (fun q hq =>
            vs.primes q (by simpa using hq)) ok⟩
        else return none

/-- Any successful witness is a proof of actual primality. -/
theorem witnessed {trial : Trial} {base fuel n bits : Nat}
    (ok : (verify trial base fuel n bits).isSome = true) : n.Prime :=
  ((verify trial base fuel n bits).get ok).prime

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

def rice (b : Nat) : Nat → Nat → Nat × Nat
  | 0,q => let (v,tail) := gamma b 32 0; (q*16+v-1,tail)
  | fuel+1,q => if b%2=0 then (q*16+(b/2)%16,b/32) else rice (b/2) fuel (q+1)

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

def forward : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (List.range 10).flatMap (fun a => (forward k).map fun ds => a::ds)

theorem forward_mem {k : Nat} {ds : List Nat} (h : ds ∈ assignments k) : ds ∈ forward k := by
  induction k generalizing ds with
  | zero => exact h
  | succ k ih =>
    obtain ⟨t,ht,hh⟩ := List.mem_flatMap.mp h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hh
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨t,ih ht,rfl⟩⟩

def forwardChoices (key : List Nat) (k : Nat) :=
  (((forward k).filter (fun ds => decide ds.Nodup)).map (value key)).filter
    (fun n => decide (10^key.length ≤ 10*n))

theorem forward_covers {p q : Nat} {key reps : List Nat} (m : Models p key reps)
    (same : SamePattern p q) (hp : q.Prime) : q ∈ forwardChoices key reps.length := by
  obtain ⟨ds,hd,eval⟩ := List.mem_map.mp (covers m same)
  obtain ⟨hd,distinct⟩ := List.mem_filter.mp hd
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨ds,List.mem_filter.mpr ⟨forward_mem hd,distinct⟩,eval⟩,?_⟩
  simp only [decide_eq_true_eq]
  rw [m.len,same.1]
  exact Nat.base_pow_length_digits_le _ _ (by decide) hp.ne_zero

def divisorOK (n d : Nat) := decide (1<d ∧ d<n ∧ n%d=0)

theorem divisor_composite {n d : Nat} (ok : divisorOK n d = true) : ¬n.Prime := by
  intro hp
  obtain ⟨a,b,c⟩ := of_decide_eq_true (p := 1<d ∧ d<n ∧ n%d=0) ok
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero c) with e | e <;> omega

def smallFactors : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

def scan (exception : Nat) : List Nat → Nat → Option Nat
  | [],b => some b
  | x::xs,b =>
    if x==exception || smallFactors.any (divisorOK x) then scan exception xs b else
      let g := gamma b 80 0
      if divisorOK x g.1 then scan exception xs g.2 else none

theorem scan_sound {p q b rest : Nat} (xs : List Nat) (ok : scan p xs b = some rest)
    (mem : q ∈ xs) (hp : q.Prime) : q=p := by
  induction xs generalizing b with
  | nil => simp at mem
  | cons a as ih =>
    rw [scan] at ok
    split at ok
    next h =>
      rcases List.mem_cons.mp mem with rfl | ht
      · simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at h
        rcases h with he | ⟨d,_,hd⟩
        · exact he
        · exact (divisor_composite hd hp).elim
      · exact ih ok ht
    next =>
      dsimp only at ok
      split at ok
      next h =>
        rcases List.mem_cons.mp mem with rfl | ht
        · exact (divisor_composite h hp).elim
        · exact ih ok ht
      next => contradiction

def gcdOfWeights (t : List Nat) := (List.range t.eraseDups.length).foldl (fun g j =>
  Nat.gcd g (Nat.ofDigits 10 ((scanKey t).map fun v => if v=j then 1 else 0))) 0

structure RowProof (t : List Nat) where
  rest : Nat
  hits : List Nat
  upper : ∀ p, IsTerm p → signature (Nat.digits 10 p) = mirror t → p ∈ hits
  lower : ∀ p ∈ hits, IsTerm p

def absent {t : List Nat} (rest : Nat)
    (no : ∀ p, IsTerm p → signature (Nat.digits 10 p) = mirror t → False) : RowProof t :=
  ⟨rest,[],fun p h s => (no p h s).elim,by simp⟩

def one {t : List Nat} (n rest : Nat) (hn : IsTerm n) (sig : signature (Nat.digits 10 n) = mirror t) :
    RowProof t :=
  ⟨rest,[n],fun p hp hz => List.mem_singleton.mpr
    ((hp.2.2 n hn.1 (same_of_sig (hz.trans sig.symm))).symm),
    fun p h => List.mem_singleton.mp h ▸ hn⟩

def twice {t : List Nat} (a b rest : Nat) (ha : a.Prime) (hb : b.Prime)
    (sa : signature (Nat.digits 10 a)=mirror t) (sb : signature (Nat.digits 10 b)=mirror t)
    (ne : a ≠ b) : RowProof t :=
  absent rest (fun p hp h => ne ((hp.2.2 a ha (same_of_sig (h.trans sa.symm))).trans
    (hp.2.2 b hb (same_of_sig (h.trans sb.symm))).symm))

end CryptPrime.Stream

namespace CryptPrime.Stream
open OMA.S_oeis_a376118

def emptyRow (t : List Nat) (bits : Nat) : Option (RowProof t) :=
  let a := seed t
  let key := scanKey t
  let reps := positions t
  let xs := forwardChoices key reps.length
  if h : Models a key reps ∧ signature (Nat.digits 10 a) = mirror t then
    let d := gcdOfWeights t
    if 1<d && d<10^(key.length-1) then
      if hok : xs.all (fun n => divisorOK n d) = true then
        some (absent bits (fun n hn hs => divisor_composite
          (List.all_eq_true.mp hok n (forward_covers h.1 (same_of_sig (h.2.trans hs.symm)) hn.1)) hn.1))
      else none
    else match run : scan 0 xs bits with
      | none => none
      | some next => some (absent next (fun n hn hs => hn.1.ne_zero (scan_sound xs run
          (forward_covers h.1 (same_of_sig (h.2.trans hs.symm)) hn.1) hn.1)))
  else none

def singleRow (t : List Nat) (a : Nat) (pr : Verified a) : Option (RowProof t) :=
  let key := scanKey t
  let reps := positions t
  let xs := forwardChoices key reps.length
  if h : Models a key reps ∧ signature (Nat.digits 10 a) = mirror t ∧
      (Nat.digits 10 a).reverse = Nat.digits 10 a then
    match run : scan a xs pr.rest with
    | none => none
    | some next => some (one a next ⟨pr.prime,h.2.2,fun q hq same =>
        scan_sound xs run (forward_covers h.1 same hq) hq⟩ h.2.1)
  else none


def rankValid (t : List Nat) (r : Nat) := CompactPainting.check (scanKey t) (assignment t.eraseDups.length r)

theorem rankShape {t : List Nat} {r : Nat} (canonical : signature t=t) (valid : rankValid t r = true) :
    signature (Nat.digits 10 (fromRank t r)) = mirror t := by
  have z := CompactPainting.correct _ _ valid
  change signature (Nat.digits 10 (fromRank t r)) = signature (scanKey t) at z
  have renames := CompactPainting.renumber t
  change signature (symbols t) = signature t at renames
  rw [z,scanKey,sig_mirror,renames,canonical]

def row (trial : Trial) (t : List Nat) (bits : Nat) : Option (RowProof t) :=
  let tag := bits%4
  let tail := bits/4
  if tag=0 then emptyRow t tail else
  let r₁ := rice tail 7 0
  let a := fromRank t r₁.1
  match verify trial 100000 64 a r₁.2 with
  | none => none
  | some pr =>
    if tag=1 then singleRow t a pr else
    if tag=2 then
      let r₂ := rice pr.rest 7 0
      let b := fromRank t (r₁.1+1+r₂.1)
      match verify trial 100000 64 b r₂.2 with
      | none => none
      | some qr =>
        if h : a≠b ∧ signature t=t ∧ rankValid t r₁.1 = true ∧ rankValid t (r₁.1+1+r₂.1) = true
        then some (twice a b qr.rest pr.prime qr.prime (rankShape h.2.1 h.2.2.1)
          (rankShape h.2.1 h.2.2.2) h.1) else none
    else none

structure BlockProof (keys : List (List Nat)) where
  rest : Nat
  hits : List Nat
  upper : ∀ t ∈ keys, ∀ p, IsTerm p → signature (Nat.digits 10 p) = mirror t → p ∈ hits
  lower : ∀ p ∈ hits, IsTerm p

def addRow {t ts} (r : RowProof t) (tail : BlockProof ts) : BlockProof (t::ts) :=
  ⟨tail.rest,r.hits++tail.hits,
   fun s hs p hp sig => (List.mem_cons.mp hs).elim
     (fun e => List.mem_append_left _ (r.upper p hp (e ▸ sig)))
     (fun m => List.mem_append_right _ (tail.upper s m p hp sig)),
   fun p hm => (List.mem_append.mp hm).elim (r.lower p) (tail.lower p)⟩

def runRows (trial : Trial) : (ts : List (List Nat)) → Nat → Option (BlockProof ts)
  | [],b => some ⟨b,[],by simp,by simp⟩
  | t::ts,b => do
    let r ← row trial t b
    let rest ← runRows trial ts r.rest
    return addRow r rest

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

def twoKeys : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (twoKeys k).flatMap fun t =>
      (children k t).filter fun s => decide (s.toFinset.card ≤ 2)

theorem mem_twoKeys {k : Nat} {t : List Nat} (h : t ∈ keysOf k) (hc : t.toFinset.card ≤ 2) :
    t ∈ twoKeys k := by
  induction k generalizing t with
  | zero => simpa [keysOf, twoKeys] using h
  | succ k ih =>
    obtain ⟨pre, hp, hs⟩ := List.mem_flatMap.mp h
    obtain ⟨j, hj, e⟩ := List.mem_map.mp hs
    have inkl : pre.toFinset ⊆ t.toFinset := by
      intro x hx
      rw [← e]
      simp only [List.mem_toFinset] at hx ⊢
      exact List.mem_append_left _ hx
    apply List.mem_flatMap.mpr
    refine ⟨pre, ih hp ((Finset.card_le_card inkl).trans hc), List.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact List.mem_map.mpr ⟨j, hj, e⟩
    · simpa

/-- All smaller prime factors are stripped with a single gcd per group. -/
def trial : Trial := [(32589158477190044730, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]), (16137160443118396219519316344231, [59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]), (697874479951793629033168838113351811, [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223]), (531686064517938582361758945535187680969, [227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311]), (313, [313])]

/-- Each frame checks its answer list in both directions. -/
abbrev Facts (keys : List (List Nat)) (hits : List Nat) : Prop :=
  Captures keys hits ∧ ∀ p ∈ hits, IsTerm p

def exactFrame (keys : List (List Nat)) (hits : List Nat) (bits : Nat) : Bool :=
  match runRows trial keys bits with
  | none => false
  | some r => r.hits == hits && r.rest == 0

theorem exactFrame_sound {keys : List (List Nat)} {hits : List Nat} {bits : Nat}
    (h : exactFrame keys hits bits = true) : Facts keys hits := by
  unfold exactFrame at h
  cases z : runRows trial keys bits with
  | none => simp [z] at h
  | some r =>
    rw [z] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.1]
    exact ⟨r.upper,r.lower⟩

theorem facts_append {ks ls : List (List Nat)} {hs js : List Nat}
    (u : Facts ks hs) (v : Facts ls js) : Facts (ks ++ ls) (hs ++ js) := by
  constructor
  · intro t ht p hp hs
    exact (List.mem_append.mp ht).elim
      (fun h => List.mem_append_left _ (u.1 t h p hp hs))
      (fun h => List.mem_append_right _ (v.1 t h p hp hs))
  · intro p h
    exact (List.mem_append.mp h).elim (u.2 p) (v.2 p)

/-- The only even-length palindromic prime is 11. -/
theorem even_term {p : Nat} (hp : IsTerm p) (h : Even (Nat.digits 10 p).length) : p = 11 := by
  have hd := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq hp.2.1) h
  rcases hp.1.eq_one_or_self_of_dvd _ hd with h1 | h2
  · omega
  · exact h2.symm

def k1_0 : List (List Nat) := [[0]]
def ak1_0 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk1_0 : Facts k1_0 ak1_0 := exactFrame_sound (bits := 0xa) (by decide +kernel)

def answers1 : List Nat := ak1_0
def keys1 : List (List Nat) := k1_0
theorem facts1 : Facts keys1 answers1 := fk1_0
set_option maxRecDepth 8192 in
theorem complete1 : keys1 = twoKeys 1 := by decide +kernel

theorem cover1 (p : Nat) (hp : IsTerm p) {t : List Nat}
    (hm : t ∈ twoKeys 1) (hs : signature (Nat.digits 10 p) = mirror t) : p ∈ answers1 :=
  facts1.1 _ (complete1.symm ▸ hm) p hp hs

def k2_0 : List (List Nat) := [[0, 0], [0, 1]]
def ak2_0 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk2_0 : Facts k2_0 ak2_0 := exactFrame_sound (bits := 0x408) (by decide +kernel)

def answers2 : List Nat := ak2_0
def keys2 : List (List Nat) := k2_0
theorem facts2 : Facts keys2 answers2 := fk2_0
set_option maxRecDepth 8192 in
theorem complete2 : keys2 = twoKeys 2 := by decide +kernel

theorem cover2 (p : Nat) (hp : IsTerm p) {t : List Nat}
    (hm : t ∈ twoKeys 2) (hs : signature (Nat.digits 10 p) = mirror t) : p ∈ answers2 :=
  facts2.1 _ (complete2.symm ▸ hm) p hp hs

def k3_0 : List (List Nat) := [[0, 0, 0], [0, 0, 2], [0, 1, 0], [0, 1, 1]]
def ak3_0 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk3_0 : Facts k3_0 ak3_0 := exactFrame_sound (bits := 0x448ce8048) (by decide +kernel)

def answers3 : List Nat := ak3_0
def keys3 : List (List Nat) := k3_0
theorem facts3 : Facts keys3 answers3 := fk3_0
set_option maxRecDepth 8192 in
theorem complete3 : keys3 = twoKeys 3 := by decide +kernel

theorem cover3 (p : Nat) (hp : IsTerm p) {t : List Nat}
    (hm : t ∈ twoKeys 3) (hs : signature (Nat.digits 10 p) = mirror t) : p ∈ answers3 :=
  facts3.1 _ (complete3.symm ▸ hm) p hp hs

def k4_0 : List (List Nat) := [[0, 0, 0, 0], [0, 0, 0, 3], [0, 0, 2, 0], [0, 0, 2, 2], [0, 1, 0, 0], [0, 1, 0, 1], [0, 1, 1, 0], [0, 1, 1, 1]]
def ak4_0 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk4_0 : Facts k4_0 ak4_0 := exactFrame_sound (bits := 0x18112a090a080cd00a406c937a232200f132335be00) (by decide +kernel)

def answers4 : List Nat := ak4_0
def keys4 : List (List Nat) := k4_0
theorem facts4 : Facts keys4 answers4 := fk4_0
set_option maxRecDepth 8192 in
theorem complete4 : keys4 = twoKeys 4 := by decide +kernel

theorem cover4 (p : Nat) (hp : IsTerm p) {t : List Nat}
    (hm : t ∈ twoKeys 4) (hs : signature (Nat.digits 10 p) = mirror t) : p ∈ answers4 :=
  facts4.1 _ (complete4.symm ▸ hm) p hp hs

def k5_0 : List (List Nat) := [[0, 0, 0, 0, 0], [0, 0, 0, 0, 4], [0, 0, 0, 3, 0], [0, 0, 0, 3, 3], [0, 0, 2, 0, 0], [0, 0, 2, 0, 2], [0, 0, 2, 2, 0], [0, 0, 2, 2, 2]]
def ak5_0 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk5_0 : Facts k5_0 ak5_0 := exactFrame_sound (bits := 0xdc9d24a6c5101021998290606e8) (by decide +kernel)

def k5_1 : List (List Nat) := [[0, 1, 0, 0, 0], [0, 1, 0, 0, 1], [0, 1, 0, 1, 0], [0, 1, 0, 1, 1], [0, 1, 1, 0, 0], [0, 1, 1, 0, 1], [0, 1, 1, 1, 0], [0, 1, 1, 1, 1]]
def ak5_1 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk5_1 : Facts k5_1 ak5_1 := exactFrame_sound (bits := 0x3600603a0408969b622026d0c90b7642087686020a) (by decide +kernel)

def answers5 : List Nat := (ak5_0 ++ ak5_1)
def keys5 : List (List Nat) := (k5_0 ++ k5_1)
theorem facts5 : Facts keys5 answers5 := (facts_append fk5_0 fk5_1)
set_option maxRecDepth 8192 in
theorem complete5 : keys5 = twoKeys 5 := by decide +kernel

theorem cover5 (p : Nat) (hp : IsTerm p) {t : List Nat}
    (hm : t ∈ twoKeys 5) (hs : signature (Nat.digits 10 p) = mirror t) : p ∈ answers5 :=
  facts5.1 _ (complete5.symm ▸ hm) p hp hs

def k6_0 : List (List Nat) := [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 5], [0, 0, 0, 0, 4, 0], [0, 0, 0, 0, 4, 4], [0, 0, 0, 3, 0, 0], [0, 0, 0, 3, 0, 3], [0, 0, 0, 3, 3, 0], [0, 0, 0, 3, 3, 3]]
def ak6_0 : List Nat := [11141414111]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk6_0 : Facts k6_0 ak6_0 := exactFrame_sound (bits := 0x1084449b26e109d6000f7012c029b000706654385b68931201c27b21e8e8087f444c866dc329230000) (by decide +kernel)

def k6_1 : List (List Nat) := [[0, 0, 2, 0, 0, 0], [0, 0, 2, 0, 0, 2], [0, 0, 2, 0, 2, 0], [0, 0, 2, 0, 2, 2], [0, 0, 2, 2, 0, 0], [0, 0, 2, 2, 0, 2], [0, 0, 2, 2, 2, 0], [0, 0, 2, 2, 2, 2]]
def ak6_1 : List Nat := [11999199911]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk6_1 : Facts k6_1 ak6_1 := exactFrame_sound (bits := 0x13726d9b11bc0009600bd3f80001706001be003b0062e002bc015c040ff0f82a2389374da0477a21100a46fc4c1a6c14a9824bed0db360aef6d8ada2) (by decide +kernel)

def k6_2 : List (List Nat) := [[0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 1], [0, 1, 0, 0, 1, 0], [0, 1, 0, 0, 1, 1], [0, 1, 0, 1, 0, 0], [0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 1, 0], [0, 1, 0, 1, 1, 1]]
def ak6_2 : List Nat := [13111311131]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk6_2 : Facts k6_2 ak6_2 := exactFrame_sound (bits := 0x1400997b9b70980797d99019ef56209202844936c926d13e4e7478dcf144a478013c005c00caf0061791603cfcd1a) (by decide +kernel)

def k6_3 : List (List Nat) := [[0, 1, 1, 0, 0, 0], [0, 1, 1, 0, 0, 1], [0, 1, 1, 0, 1, 0], [0, 1, 1, 0, 1, 1], [0, 1, 1, 1, 0, 0], [0, 1, 1, 1, 0, 1], [0, 1, 1, 1, 1, 0], [0, 1, 1, 1, 1, 1]]
def ak6_3 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk6_3 : Facts k6_3 ak6_3 := exactFrame_sound (bits := 0x1807df81908a786433099720c0a60d4fe46dea212222d8246bf4706de2419ae0480b7bee90170ff8360649f49850bed4dea) (by decide +kernel)

def answers6 : List Nat := ((ak6_0 ++ ak6_1) ++ (ak6_2 ++ ak6_3))
def keys6 : List (List Nat) := ((k6_0 ++ k6_1) ++ (k6_2 ++ k6_3))
theorem facts6 : Facts keys6 answers6 := (facts_append (facts_append fk6_0 fk6_1) (facts_append fk6_2 fk6_3))
set_option maxRecDepth 8192 in
theorem complete6 : keys6 = twoKeys 6 := by decide +kernel

theorem cover6 (p : Nat) (hp : IsTerm p) {t : List Nat}
    (hm : t ∈ twoKeys 6) (hs : signature (Nat.digits 10 p) = mirror t) : p ∈ answers6 :=
  facts6.1 _ (complete6.symm ▸ hm) p hp hs

def k7_0 : List (List Nat) := [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 0, 5, 0], [0, 0, 0, 0, 0, 5, 5], [0, 0, 0, 0, 4, 0, 0], [0, 0, 0, 0, 4, 0, 4], [0, 0, 0, 0, 4, 4, 0], [0, 0, 0, 0, 4, 4, 4]]
def ak7_0 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk7_0 : Facts k7_0 ak7_0 := exactFrame_sound (bits := 0x18698064af55058029c05831980000b1960002780078017801701a1800fd8066f4c0000c332c00004b00606ef80089ffd4cd186c523a40482e85300b3f24c182b7f104fa9d0e8) (by decide +kernel)

def k7_1 : List (List Nat) := [[0, 0, 0, 3, 0, 0, 0], [0, 0, 0, 3, 0, 0, 3], [0, 0, 0, 3, 0, 3, 0], [0, 0, 0, 3, 0, 3, 3], [0, 0, 0, 3, 3, 0, 0], [0, 0, 0, 3, 3, 0, 3], [0, 0, 0, 3, 3, 3, 0], [0, 0, 0, 3, 3, 3, 3]]
def ak7_1 : List Nat := [1110110110111]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk7_1 : Facts k7_1 ak7_1 := exactFrame_sound (bits := 0x1cfa36a6c076dee8216c8f1e99d211faf43e0fd7b5236f0c81b34db7ab6d536ccd814d07cb0980f7807b70003b007229d8000006e0036db60589ab61020dfda802) (by decide +kernel)

def k7_2 : List (List Nat) := [[0, 0, 2, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 2], [0, 0, 2, 0, 0, 2, 0], [0, 0, 2, 0, 0, 2, 2], [0, 0, 2, 0, 2, 0, 0], [0, 0, 2, 0, 2, 0, 2], [0, 0, 2, 0, 2, 2, 0], [0, 0, 2, 0, 2, 2, 2]]
def ak7_2 : List Nat := [7767777777677, 1141411141411]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk7_2 : Facts k7_2 ak7_2 := exactFrame_sound (bits := 0x2a6fe80086cd610bc00019f00570003bc00036c2b0000171f800123c0026c0391be4d82942e0003166000df800ee00f14c001079e0001578004d5ba0c90608c11447924dfce908668cb360000232c0003b013b802c60045804bac0000f0085807ed780001980715c000e6016c001f418000036db85) (by decide +kernel)

def k7_3 : List (List Nat) := [[0, 0, 2, 2, 0, 0, 0], [0, 0, 2, 2, 0, 0, 2], [0, 0, 2, 2, 0, 2, 0], [0, 0, 2, 2, 0, 2, 2], [0, 0, 2, 2, 2, 0, 0], [0, 0, 2, 2, 2, 0, 2], [0, 0, 2, 2, 2, 2, 0], [0, 0, 2, 2, 2, 2, 2]]
def ak7_3 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk7_3 : Facts k7_3 ak7_3 := exactFrame_sound (bits := 0x36c584d875084679cf440283a81250db11356ed4983dfc08800b0f136c006bfa26d89b609b026adea39f300c0f5024db6aab15f1a) (by decide +kernel)

def k7_4 : List (List Nat) := [[0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 1, 1], [0, 1, 0, 0, 1, 0, 0], [0, 1, 0, 0, 1, 0, 1], [0, 1, 0, 0, 1, 1, 0], [0, 1, 0, 0, 1, 1, 1]]
def ak7_4 : List Nat := [1611116111161, 3533355533353]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk7_4 : Facts k7_4 ak7_4 := exactFrame_sound (bits := 0x203ef23840180f68984a6e804db44c067bc847092c9e6c0c015bf8a2b8010b0015805560099e580004adc002b803b802d4dfc000008d2c384d1bf1356ec112dc02780abc00ae063f003ae0099436000012e005e01b524603d6712) (by decide +kernel)

def k7_5 : List (List Nat) := [[0, 1, 0, 1, 0, 0, 0], [0, 1, 0, 1, 0, 0, 1], [0, 1, 0, 1, 0, 1, 0], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 1, 0, 0], [0, 1, 0, 1, 1, 0, 1], [0, 1, 0, 1, 1, 1, 0], [0, 1, 0, 1, 1, 1, 1]]
def ak7_5 : List Nat := [9494994994949]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk7_5 : Facts k7_5 ak7_5 := exactFrame_sound (bits := 0x1c5c00c5eb7000014b00960046e0f5c8d4d80185ee6dbf48074e503649b000cabf10f9fa19ae0e0c0000451f0000078010780010330001be00c60087000ac06639e00006112c00012e60005c04a60064b758ff53d7a00167f8100056ffa) (by decide +kernel)

def k7_6 : List (List Nat) := [[0, 1, 1, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 1], [0, 1, 1, 0, 0, 1, 0], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 1, 0, 0], [0, 1, 1, 0, 1, 0, 1], [0, 1, 1, 0, 1, 1, 0], [0, 1, 1, 0, 1, 1, 1]]
def ak7_6 : List Nat := [9779999999779, 7887787877887, 3113113113113]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk7_6 : Facts k7_6 ak7_6 := exactFrame_sound (bits := 0x2601a3ed921301ee011ae0016fc00378009f800871e00040a07ba2d84133e402441fbde3b58a65c0217e600b30884c033803e46000092e000fe0219c00021f2c000003ef600000791b800014c05c000055c018d78003e9c0063005b00368273e44a90463397a8298653cc902e00206000ab00227004d6005b804d978000f8b0700001be18001cbc6000040bf00008ec00464d) (by decide +kernel)

def k7_7 : List (List Nat) := [[0, 1, 1, 1, 0, 0, 0], [0, 1, 1, 1, 0, 0, 1], [0, 1, 1, 1, 0, 1, 0], [0, 1, 1, 1, 0, 1, 1], [0, 1, 1, 1, 1, 0, 0], [0, 1, 1, 1, 1, 0, 1], [0, 1, 1, 1, 1, 1, 0], [0, 1, 1, 1, 1, 1, 1]]
def ak7_7 : List Nat := [7444477744447, 7999979799997, 3222223222223]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk7_7 : Facts k7_7 ak7_7 := exactFrame_sound (bits := 0x54cc0188e886956302e30035e00670180cc000ae1e00028c014022bb3ecee0b00018470001780b9c00bb00c6006c01374a1b0081e003ceab80000ae0021800078001f0001c05e21c0002ee5c00019b8003ad300b91c865ddbf000073007f015c09e005736017f780bd468dfa6dc24def452fde0054b79c00002d80a4e002730e0001aa980001e60004e560000) (by decide +kernel)

def answers7 : List Nat := (((ak7_0 ++ ak7_1) ++ (ak7_2 ++ ak7_3)) ++ ((ak7_4 ++ ak7_5) ++ (ak7_6 ++ ak7_7)))
def keys7 : List (List Nat) := (((k7_0 ++ k7_1) ++ (k7_2 ++ k7_3)) ++ ((k7_4 ++ k7_5) ++ (k7_6 ++ k7_7)))
theorem facts7 : Facts keys7 answers7 := (facts_append (facts_append (facts_append fk7_0 fk7_1) (facts_append fk7_2 fk7_3)) (facts_append (facts_append fk7_4 fk7_5) (facts_append fk7_6 fk7_7)))
set_option maxRecDepth 8192 in
theorem complete7 : keys7 = twoKeys 7 := by decide +kernel

theorem cover7 (p : Nat) (hp : IsTerm p) {t : List Nat}
    (hm : t ∈ twoKeys 7) (hs : signature (Nat.digits 10 p) = mirror t) : p ∈ answers7 :=
  facts7.1 _ (complete7.symm ▸ hm) p hp hs

def k8_0 : List (List Nat) := [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 0, 6, 0], [0, 0, 0, 0, 0, 0, 6, 6], [0, 0, 0, 0, 0, 5, 0, 0], [0, 0, 0, 0, 0, 5, 0, 5], [0, 0, 0, 0, 0, 5, 5, 0], [0, 0, 0, 0, 0, 5, 5, 5]]
def ak8_0 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk8_0 : Facts k8_0 ak8_0 := exactFrame_sound (bits := 0x801e8abd0c80f4bbd41509b60001bbfe36c1841864f410f17a314c1ab8f64603dfd088) (by decide +kernel)

def k8_1 : List (List Nat) := [[0, 0, 0, 0, 4, 0, 0, 0], [0, 0, 0, 0, 4, 0, 0, 4], [0, 0, 0, 0, 4, 0, 4, 0], [0, 0, 0, 0, 4, 0, 4, 4], [0, 0, 0, 0, 4, 4, 0, 0], [0, 0, 0, 0, 4, 4, 0, 4], [0, 0, 0, 0, 4, 4, 4, 0], [0, 0, 0, 0, 4, 4, 4, 4]]
def ak8_1 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk8_1 : Facts k8_1 ak8_1 := exactFrame_sound (bits := 0x24535001a0ec3a1811ffb412fe6489c3b4630b4f7d00810db836d800fc7fa15da36c0018af9a6c03a70f06) (by decide +kernel)

def k8_2 : List (List Nat) := [[0, 0, 0, 3, 0, 0, 0, 0], [0, 0, 0, 3, 0, 0, 0, 3], [0, 0, 0, 3, 0, 0, 3, 0], [0, 0, 0, 3, 0, 0, 3, 3], [0, 0, 0, 3, 0, 3, 0, 0], [0, 0, 0, 3, 0, 3, 0, 3], [0, 0, 0, 3, 0, 3, 3, 0], [0, 0, 0, 3, 0, 3, 3, 3]]
def ak8_2 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk8_2 : Facts k8_2 ak8_2 := exactFrame_sound (bits := 0x11b254458b7b0001e7c0c043b50704da2cb016f0063700097000530016c0a3c00330007003097e398c3a476110db000383c96c137ac00439f7a) (by decide +kernel)

def k8_3 : List (List Nat) := [[0, 0, 0, 3, 3, 0, 0, 0], [0, 0, 0, 3, 3, 0, 0, 3], [0, 0, 0, 3, 3, 0, 3, 0], [0, 0, 0, 3, 3, 0, 3, 3], [0, 0, 0, 3, 3, 3, 0, 0], [0, 0, 0, 3, 3, 3, 0, 3], [0, 0, 0, 3, 3, 3, 3, 0], [0, 0, 0, 3, 3, 3, 3, 3]]
def ak8_3 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk8_3 : Facts k8_3 ak8_3 := exactFrame_sound (bits := 0x610bf55f86300006b4fc4406bfb03a0600573f7430937e5001811bbda206c1c4ddcca1442) (by decide +kernel)

def k8_4 : List (List Nat) := [[0, 0, 2, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 0, 2], [0, 0, 2, 0, 0, 0, 2, 0], [0, 0, 2, 0, 0, 0, 2, 2], [0, 0, 2, 0, 0, 2, 0, 0], [0, 0, 2, 0, 0, 2, 0, 2], [0, 0, 2, 0, 0, 2, 2, 0], [0, 0, 2, 0, 0, 2, 2, 2]]
def ak8_4 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk8_4 : Facts k8_4 ak8_4 := exactFrame_sound (bits := 0x14c39c9085130017aea4310653000b176195d698003e79d508601ffb402a060a9b6db0360233edd98bffc0117b49089fb01430262847b2dda) (by decide +kernel)

def k8_5 : List (List Nat) := [[0, 0, 2, 0, 2, 0, 0, 0], [0, 0, 2, 0, 2, 0, 0, 2], [0, 0, 2, 0, 2, 0, 2, 0], [0, 0, 2, 0, 2, 0, 2, 2], [0, 0, 2, 0, 2, 2, 0, 0], [0, 0, 2, 0, 2, 2, 0, 2], [0, 0, 2, 0, 2, 2, 2, 0], [0, 0, 2, 0, 2, 2, 2, 2]]
def ak8_5 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk8_5 : Facts k8_5 ak8_5 := exactFrame_sound (bits := 0x1200b867da104bad8002caea48023bc0b036de4620840203539fd21b02d8d7c266b0d7bd48e0377c005bc0336010b00fe03f8018e003dc028e013c02580183e000e78001d613000000) (by decide +kernel)

def k8_6 : List (List Nat) := [[0, 0, 2, 2, 0, 0, 0, 0], [0, 0, 2, 2, 0, 0, 0, 2], [0, 0, 2, 2, 0, 0, 2, 0], [0, 0, 2, 2, 0, 0, 2, 2], [0, 0, 2, 2, 0, 2, 0, 0], [0, 0, 2, 2, 0, 2, 0, 2], [0, 0, 2, 2, 0, 2, 2, 0], [0, 0, 2, 2, 0, 2, 2, 2]]
def ak8_6 : List Nat := [118818181818811]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk8_6 : Facts k8_6 ak8_6 := exactFrame_sound (bits := 0x1863de000aef8236c5582c000c78000b8003bcd600000eb3c0006780285800e52700002e00cdc003121fa390cbe6437020024539084360109de6236099751380015da28e59b0070b6452) (by decide +kernel)

def k8_7 : List (List Nat) := [[0, 0, 2, 2, 2, 0, 0, 0], [0, 0, 2, 2, 2, 0, 0, 2], [0, 0, 2, 2, 2, 0, 2, 0], [0, 0, 2, 2, 2, 0, 2, 2], [0, 0, 2, 2, 2, 2, 0, 0], [0, 0, 2, 2, 2, 2, 0, 2], [0, 0, 2, 2, 2, 2, 2, 0], [0, 0, 2, 2, 2, 2, 2, 2]]
def ak8_7 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk8_7 : Facts k8_7 ak8_7 := exactFrame_sound (bits := 0x208f3436a8286df3421411e1824fbec190453f85913fb001afe28) (by decide +kernel)

def k8_8 : List (List Nat) := [[0, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 1, 1], [0, 1, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 1, 0, 1], [0, 1, 0, 0, 0, 1, 1, 0], [0, 1, 0, 0, 0, 1, 1, 1]]
def ak8_8 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk8_8 : Facts k8_8 ak8_8 := exactFrame_sound (bits := 0x6028e737508c1050c2029800a81d83136c514f7d066b16e2790449a370029721d407c1f61d084f50000287e49afd41aa) (by decide +kernel)

def k8_9 : List (List Nat) := [[0, 1, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0, 1], [0, 1, 0, 0, 1, 0, 1, 0], [0, 1, 0, 0, 1, 0, 1, 1], [0, 1, 0, 0, 1, 1, 0, 0], [0, 1, 0, 0, 1, 1, 0, 1], [0, 1, 0, 0, 1, 1, 1, 0], [0, 1, 0, 0, 1, 1, 1, 1]]
def ak8_9 : List Nat := [131133131331131]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk8_9 : Facts k8_9 ak8_9 := exactFrame_sound (bits := 0x406b4d4112d870073f3a1ef9c98000000980319800496b2600000677c0012c0599c001cc6001077e8c0000046c00c1110db8300347fb82002671fc20814634606c1c3de852) (by decide +kernel)

def k8_10 : List (List Nat) := [[0, 1, 0, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 1], [0, 1, 0, 1, 0, 0, 1, 0], [0, 1, 0, 1, 0, 0, 1, 1], [0, 1, 0, 1, 0, 1, 0, 0], [0, 1, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 1, 1, 0], [0, 1, 0, 1, 0, 1, 1, 1]]
def ak8_10 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk8_10 : Facts k8_10 ak8_10 := exactFrame_sound (bits := 0xfe6300350e68605053e48d7d0281ac8b501229a221900bf8b0019570885de60860712fb351d3d86a986463bf3108119d073a) (by decide +kernel)

def k8_11 : List (List Nat) := [[0, 1, 0, 1, 1, 0, 0, 0], [0, 1, 0, 1, 1, 0, 0, 1], [0, 1, 0, 1, 1, 0, 1, 0], [0, 1, 0, 1, 1, 0, 1, 1], [0, 1, 0, 1, 1, 1, 0, 0], [0, 1, 0, 1, 1, 1, 0, 1], [0, 1, 0, 1, 1, 1, 1, 0], [0, 1, 0, 1, 1, 1, 1, 1]]
def ak8_11 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk8_11 : Facts k8_11 ak8_11 := exactFrame_sound (bits := 0x47cc206412bf08920bf53602acfecd821b003cf1f46daa1b0177d154057b5d0a990b9766c71b6c18) (by decide +kernel)

def k8_12 : List (List Nat) := [[0, 1, 1, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 1], [0, 1, 1, 0, 0, 0, 1, 0], [0, 1, 1, 0, 0, 0, 1, 1], [0, 1, 1, 0, 0, 1, 0, 0], [0, 1, 1, 0, 0, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1, 0], [0, 1, 1, 0, 0, 1, 1, 1]]
def ak8_12 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk8_12 : Facts k8_12 ak8_12 := exactFrame_sound (bits := 0x813b300447205a19cb4668e9a5b0c00a1f8895fb6c10cc18bbeeb2860204bf10896cc1e190ef2d8696a600178dfc40347a6a) (by decide +kernel)

def k8_13 : List (List Nat) := [[0, 1, 1, 0, 1, 0, 0, 0], [0, 1, 1, 0, 1, 0, 0, 1], [0, 1, 1, 0, 1, 0, 1, 0], [0, 1, 1, 0, 1, 0, 1, 1], [0, 1, 1, 0, 1, 1, 0, 0], [0, 1, 1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 1, 1, 1, 0], [0, 1, 1, 0, 1, 1, 1, 1]]
def ak8_13 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk8_13 : Facts k8_13 ak8_13 := exactFrame_sound (bits := 0x6dd0c8fd801b7ed500d1e88741eb227122601d63d0906daa44fe031229c28) (by decide +kernel)

def k8_14 : List (List Nat) := [[0, 1, 1, 1, 0, 0, 0, 0], [0, 1, 1, 1, 0, 0, 0, 1], [0, 1, 1, 1, 0, 0, 1, 0], [0, 1, 1, 1, 0, 0, 1, 1], [0, 1, 1, 1, 0, 1, 0, 0], [0, 1, 1, 1, 0, 1, 0, 1], [0, 1, 1, 1, 0, 1, 1, 0], [0, 1, 1, 1, 0, 1, 1, 1]]
def ak8_14 : List Nat := [944499494994449]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk8_14 : Facts k8_14 ak8_14 := exactFrame_sound (bits := 0x1357b536d8a4dc10ae9ded180b5745199c0019078a259c00635e00052c0023be860000035b0030cc000d70029f8004630014e01ac01975c00027808ea47000009bc004091da37ea46f00042207d80000021b9bb0000018ce001a46b560000037e017e0069e00031c009603a960000) (by decide +kernel)

def k8_15 : List (List Nat) := [[0, 1, 1, 1, 1, 0, 0, 0], [0, 1, 1, 1, 1, 0, 0, 1], [0, 1, 1, 1, 1, 0, 1, 0], [0, 1, 1, 1, 1, 0, 1, 1], [0, 1, 1, 1, 1, 1, 0, 0], [0, 1, 1, 1, 1, 1, 0, 1], [0, 1, 1, 1, 1, 1, 1, 0], [0, 1, 1, 1, 1, 1, 1, 1]]
def ak8_15 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk8_15 : Facts k8_15 ak8_15 := exactFrame_sound (bits := 0x1109564110f1a7a1d04003042fb68baaf7b062820002bbd41d0e86894180203fa0c18102a7920400b36f7341ba) (by decide +kernel)

def answers8 : List Nat := ((((ak8_0 ++ ak8_1) ++ (ak8_2 ++ ak8_3)) ++ ((ak8_4 ++ ak8_5) ++ (ak8_6 ++ ak8_7))) ++ (((ak8_8 ++ ak8_9) ++ (ak8_10 ++ ak8_11)) ++ ((ak8_12 ++ ak8_13) ++ (ak8_14 ++ ak8_15))))
def keys8 : List (List Nat) := ((((k8_0 ++ k8_1) ++ (k8_2 ++ k8_3)) ++ ((k8_4 ++ k8_5) ++ (k8_6 ++ k8_7))) ++ (((k8_8 ++ k8_9) ++ (k8_10 ++ k8_11)) ++ ((k8_12 ++ k8_13) ++ (k8_14 ++ k8_15))))
theorem facts8 : Facts keys8 answers8 := (facts_append (facts_append (facts_append (facts_append fk8_0 fk8_1) (facts_append fk8_2 fk8_3)) (facts_append (facts_append fk8_4 fk8_5) (facts_append fk8_6 fk8_7))) (facts_append (facts_append (facts_append fk8_8 fk8_9) (facts_append fk8_10 fk8_11)) (facts_append (facts_append fk8_12 fk8_13) (facts_append fk8_14 fk8_15))))
set_option maxRecDepth 8192 in
theorem complete8 : keys8 = twoKeys 8 := by decide +kernel

theorem cover8 (p : Nat) (hp : IsTerm p) {t : List Nat}
    (hm : t ∈ twoKeys 8) (hs : signature (Nat.digits 10 p) = mirror t) : p ∈ answers8 :=
  facts8.1 _ (complete8.symm ▸ hm) p hp hs

def k9_0 : List (List Nat) := [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 0, 7, 0], [0, 0, 0, 0, 0, 0, 0, 7, 7], [0, 0, 0, 0, 0, 0, 6, 0, 0], [0, 0, 0, 0, 0, 0, 6, 0, 6], [0, 0, 0, 0, 0, 0, 6, 6, 0], [0, 0, 0, 0, 0, 0, 6, 6, 6]]
def ak9_0 : List Nat := [11111141414111111]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_0 : Facts k9_0 ak9_0 := exactFrame_sound (bits := 0x8ef0000161ee076780007dfa21b7a00e45f0000c07479860422bfea62c018a9d6b00000011600167e14c000002580460564adf3246040d8e966429d54c006467ea44fac06fdcecdb68b4340003877ba15980015801cc019bc008f00184e58000020c0020074a32041406000727c37ce55c00000) (by decide +kernel)

def k9_1 : List (List Nat) := [[0, 0, 0, 0, 0, 5, 0, 0, 0], [0, 0, 0, 0, 0, 5, 0, 0, 5], [0, 0, 0, 0, 0, 5, 0, 5, 0], [0, 0, 0, 0, 0, 5, 0, 5, 5], [0, 0, 0, 0, 0, 5, 5, 0, 0], [0, 0, 0, 0, 0, 5, 5, 0, 5], [0, 0, 0, 0, 0, 5, 5, 5, 0], [0, 0, 0, 0, 0, 5, 5, 5, 5]]
def ak9_1 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_1 : Facts k9_1 ak9_1 := exactFrame_sound (bits := 0x1b60732760001817083d23000101f9a6c014bf40946e049e59402983f5e68200176f0000a8f64c592ddc10db669418001faf7a4340cf7a6c115997a88a8483c06cdfb136213d4cf34800d8f00006c5e43bbf36de2) (by decide +kernel)

def k9_2 : List (List Nat) := [[0, 0, 0, 0, 4, 0, 0, 0, 0], [0, 0, 0, 0, 4, 0, 0, 0, 4], [0, 0, 0, 0, 4, 0, 0, 4, 0], [0, 0, 0, 0, 4, 0, 0, 4, 4], [0, 0, 0, 0, 4, 0, 4, 0, 0], [0, 0, 0, 0, 4, 0, 4, 0, 4], [0, 0, 0, 0, 4, 0, 4, 4, 0], [0, 0, 0, 0, 4, 0, 4, 4, 4]]
def ak9_2 : List Nat := [11114111411141111, 33338338883383333, 11114144144141111]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_2 : Facts k9_2 ak9_2 := exactFrame_sound (bits := 0x70460008af1e000071800bb0005c60001ce00160170000f860005bb00019c01ea6bf0000017bc0009e0107d26c0000012c01fc059eb000130135e7cc85eb8054665e24eef000167e8851e0003b8015d80006bacc00000556083b00000008f6002d1e00045c001a60001b580004c045f003e3001d28330000028fc004b006e0135800bde000569fc14b5f000060d7f9b6dbd50974d300000071c01fbc001bbf6004f1c000767cc8a5e60002221e2b6c0363acfd2) (by decide +kernel)

def k9_3 : List (List Nat) := [[0, 0, 0, 0, 4, 4, 0, 0, 0], [0, 0, 0, 0, 4, 4, 0, 0, 4], [0, 0, 0, 0, 4, 4, 0, 4, 0], [0, 0, 0, 0, 4, 4, 0, 4, 4], [0, 0, 0, 0, 4, 4, 4, 0, 0], [0, 0, 0, 0, 4, 4, 4, 0, 4], [0, 0, 0, 0, 4, 4, 4, 4, 0], [0, 0, 0, 0, 4, 4, 4, 4, 4]]
def ak9_3 : List Nat := [99998899899889999, 11114444444441111]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_3 : Facts k9_3 ak9_3 := exactFrame_sound (bits := 0x139c001494dc000029780023801dc0033007de4a6600000022ae001d0b7996040fee8c171f001dcf449b6d848012157ed93065cc0057ba0cdb0010b3d10a94da06e4db000b3e00014bec88d8e01d098000667409814af000d7c00031b0805071b00026600b07000430c000773f80000818012c007db00012d0c0003bcc073ea00083ede6d2000bfff92972010b7386) (by decide +kernel)

def k9_4 : List (List Nat) := [[0, 0, 0, 3, 0, 0, 0, 0, 0], [0, 0, 0, 3, 0, 0, 0, 0, 3], [0, 0, 0, 3, 0, 0, 0, 3, 0], [0, 0, 0, 3, 0, 0, 0, 3, 3], [0, 0, 0, 3, 0, 0, 3, 0, 0], [0, 0, 0, 3, 0, 0, 3, 0, 3], [0, 0, 0, 3, 0, 0, 3, 3, 0], [0, 0, 0, 3, 0, 0, 3, 3, 3]]
def ak9_4 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_4 : Facts k9_4 ak9_4 := exactFrame_sound (bits := 0x3031bc024167dbadb7084333608d17504436dec39227d19a60ebd580083e9d04987891fbd00038e5f22a0300478bcd4db007dafe0c54f16000ad990f13044f7c0014c70808c0cbb600099b9054807539be10cc7931a0a) (by decide +kernel)

def k9_5 : List (List Nat) := [[0, 0, 0, 3, 0, 3, 0, 0, 0], [0, 0, 0, 3, 0, 3, 0, 0, 3], [0, 0, 0, 3, 0, 3, 0, 3, 0], [0, 0, 0, 3, 0, 3, 0, 3, 3], [0, 0, 0, 3, 0, 3, 3, 0, 0], [0, 0, 0, 3, 0, 3, 3, 0, 3], [0, 0, 0, 3, 0, 3, 3, 3, 0], [0, 0, 0, 3, 0, 3, 3, 3, 3]]
def ak9_5 : List Nat := [11171717171717111, 77727227772272777, 11141441414414111, 11131333333313111]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_5 : Facts k9_5 ak9_5 := exactFrame_sound (bits := 0x30660018e02580ca580d86451b64624f014dfe688cdc00453c002570026c6b0000006009700bc60016fc0022c027804dc143000000500002bbd99f8f5c000140e7800027b3600013c047004058001e560008ff3b6000001b664337001fcaf445425380b5960001ed70980c1bdbb51c2dff8000000fdee6c00000076006db6c5b63e8bda833360393c000567ed362ff1f72d0021c6c12) (by decide +kernel)

def k9_6 : List (List Nat) := [[0, 0, 0, 3, 3, 0, 0, 0, 0], [0, 0, 0, 3, 3, 0, 0, 0, 3], [0, 0, 0, 3, 3, 0, 0, 3, 0], [0, 0, 0, 3, 3, 0, 0, 3, 3], [0, 0, 0, 3, 3, 0, 3, 0, 0], [0, 0, 0, 3, 3, 0, 3, 0, 3], [0, 0, 0, 3, 3, 0, 3, 3, 0], [0, 0, 0, 3, 3, 0, 3, 3, 3]]
def ak9_6 : List Nat := [11144144144144111]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_6 : Facts k9_6 ak9_6 := exactFrame_sound (bits := 0x801117bf2668d7a250c0000006fdc87000000360056b00079610c00001c6034e6000a3003560036c014bd06501c1eefd8d800a93ec9b50261d95800fc76089b1a19960001b8d43961cfb46088de0002cfda7e00000033c3e0000556000e6019600f61695800000036d8ce6c7dc00d81127800301a81a21b00156be841680741a) (by decide +kernel)

def k9_7 : List (List Nat) := [[0, 0, 0, 3, 3, 3, 0, 0, 0], [0, 0, 0, 3, 3, 3, 0, 0, 3], [0, 0, 0, 3, 3, 3, 0, 3, 0], [0, 0, 0, 3, 3, 3, 0, 3, 3], [0, 0, 0, 3, 3, 3, 3, 0, 0], [0, 0, 0, 3, 3, 3, 3, 0, 3], [0, 0, 0, 3, 3, 3, 3, 3, 0], [0, 0, 0, 3, 3, 3, 3, 3, 3]]
def ak9_7 : List Nat := [77722277777222777, 77711117771111777, 99988888888888999]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_7 : Facts k9_7 ak9_7 := exactFrame_sound (bits := 0x846005f80c97c00129c007f804f034e01dda5800019c005f3180000420000329e6d6060e30003a7b06216009eca024c04f7800b67f080ff257f655299e6000000971b000073c0019b0e00000fe015ea600011e022870006dc160000609de86a6700758015b4f800000f8c00007f0000760e00008e027819b002f004aba5b00000025806980186dafb74a08652bb2adc0930c023c03c9160000f3b1800019c001e002180648e1f45) (by decide +kernel)

def k9_8 : List (List Nat) := [[0, 0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 0, 0, 2], [0, 0, 2, 0, 0, 0, 0, 2, 0], [0, 0, 2, 0, 0, 0, 0, 2, 2], [0, 0, 2, 0, 0, 0, 2, 0, 0], [0, 0, 2, 0, 0, 0, 2, 0, 2], [0, 0, 2, 0, 0, 0, 2, 2, 0], [0, 0, 2, 0, 0, 0, 2, 2, 2]]
def ak9_8 : List Nat := [11911199199111911, 99599955555999599]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_8 : Facts k9_8 ak9_8 := exactFrame_sound (bits := 0x1ef00c7019600bc00b6000ec019c6002be012c0c1807ec026b0024e0046017dfec0003cfe80698b7c000013c007f0111800bca6ee00000181cfbdb70486040f2e320cdb21b36c00017cf91b04b0d80028c680c60132434fc165737530022c7c8c00bfe5528096486000463a0a40f80be7400008cfaa6d84b554c8330269edba) (by decide +kernel)

def k9_9 : List (List Nat) := [[0, 0, 2, 0, 0, 2, 0, 0, 0], [0, 0, 2, 0, 0, 2, 0, 0, 2], [0, 0, 2, 0, 0, 2, 0, 2, 0], [0, 0, 2, 0, 0, 2, 0, 2, 2], [0, 0, 2, 0, 0, 2, 2, 0, 0], [0, 0, 2, 0, 0, 2, 2, 0, 2], [0, 0, 2, 0, 0, 2, 2, 2, 0], [0, 0, 2, 0, 0, 2, 2, 2, 2]]
def ak9_9 : List Nat := [77877887778877877, 99799779797799799]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_9 : Facts k9_9 ak9_9 := exactFrame_sound (bits := 0x200022efc360d50775084d81c0196d5e462c8b30000949f4b10c003f801dad80001bc025804b00eb8036c000d4b79371f800f9e2c58000001ac014380060af030000006f00241a30006d1f9567805730012294600001511e3000000fd9800073270002ee01c78003fc3c8d34e8436ccc0d1e86cd0f77db6a46dd2) (by decide +kernel)

def k9_10 : List (List Nat) := [[0, 0, 2, 0, 2, 0, 0, 0, 0], [0, 0, 2, 0, 2, 0, 0, 0, 2], [0, 0, 2, 0, 2, 0, 0, 2, 0], [0, 0, 2, 0, 2, 0, 0, 2, 2], [0, 0, 2, 0, 2, 0, 2, 0, 0], [0, 0, 2, 0, 2, 0, 2, 0, 2], [0, 0, 2, 0, 2, 0, 2, 2, 0], [0, 0, 2, 0, 2, 0, 2, 2, 2]]
def ak9_10 : List Nat := [77878788888787877]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_10 : Facts k9_10 ak9_10 := exactFrame_sound (bits := 0xc607c7233000003730053b0001e00d601ede7c0000288c0025813b80118034ec0009a74aac1b649400620d18338f02f70001859831300367c7aa3b0081c51c000003267fe00000737600007806db002d80100bff600024ef70980888bcd120bd836a9c1f814002a2abdd9b6dbe35836e9406b1f4226812) (by decide +kernel)

def k9_11 : List (List Nat) := [[0, 0, 2, 0, 2, 2, 0, 0, 0], [0, 0, 2, 0, 2, 2, 0, 0, 2], [0, 0, 2, 0, 2, 2, 0, 2, 0], [0, 0, 2, 0, 2, 2, 0, 2, 2], [0, 0, 2, 0, 2, 2, 2, 0, 0], [0, 0, 2, 0, 2, 2, 2, 0, 2], [0, 0, 2, 0, 2, 2, 2, 2, 0], [0, 0, 2, 0, 2, 2, 2, 2, 2]]
def ak9_11 : List Nat := [77474477777447477, 11616611611661611, 11818818881881811, 11010001010001011, 99292222922229299]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_11 : Facts k9_11 ak9_11 := exactFrame_sound (bits := 0x3080f85dcc1430ff60007a1fa5fe66eb0000003d80338009e007793a2f800000047018c0c7000898002f9c001cc0008fe7000003eb73e300000005cfdb65982adf6aed11800005b4bf70000001be00a4580002e02d80db7202c76c016501f5990d0cc306b00212e8c6abe436000000380967000008f9bc00000080c00566003180fe00947e6009e777b9400352afba499b9d30c038d801c875e00002f18017fe00260f5f000004b01b6c0dc677da9248f00005de00394c003380f7e28f000000a6af800006600c09efc00320c865) (by decide +kernel)

def k9_12 : List (List Nat) := [[0, 0, 2, 2, 0, 0, 0, 0, 0], [0, 0, 2, 2, 0, 0, 0, 0, 2], [0, 0, 2, 2, 0, 0, 0, 2, 0], [0, 0, 2, 2, 0, 0, 0, 2, 2], [0, 0, 2, 2, 0, 0, 2, 0, 0], [0, 0, 2, 2, 0, 0, 2, 0, 2], [0, 0, 2, 2, 0, 0, 2, 2, 0], [0, 0, 2, 2, 0, 0, 2, 2, 2]]
def ak9_12 : List Nat := [99449949494994499, 11551155555115511]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_12 : Facts k9_12 ak9_12 := exactFrame_sound (bits := 0x12c010b80159800c4c0075c01bf9af0000024e0098f0f2e43428000fc3ccbf9d183183e0005c08b800006380b3f60001ae4e0000b478004b00ac0018980007f002b798108d63fea4300da637f08360839f844173002cfc46d8000e3ff136c532446780490b0004f5c8921050300149d8d45600ec00b8030b1c9e0000003aec000fac004aef8c000036bf0007f00) (by decide +kernel)

def k9_13 : List (List Nat) := [[0, 0, 2, 2, 0, 2, 0, 0, 0], [0, 0, 2, 2, 0, 2, 0, 0, 2], [0, 0, 2, 2, 0, 2, 0, 2, 0], [0, 0, 2, 2, 0, 2, 0, 2, 2], [0, 0, 2, 2, 0, 2, 2, 0, 0], [0, 0, 2, 2, 0, 2, 2, 0, 2], [0, 0, 2, 2, 0, 2, 2, 2, 0], [0, 0, 2, 2, 0, 2, 2, 2, 2]]
def ak9_13 : List Nat := [33113133133131133, 77117171117171177, 33443444344434433]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_13 : Facts k9_13 ak9_13 := exactFrame_sound (bits := 0x5dba38360007cfda04aaf4e00000065e0003e000d400600000761b20600000073c038258c000062712b80000016c00fd0060000044b800020043b001a59185b601aae5789b0335b8000b0da024281e07be27e8d003c27a1948ac000f8798000066c004f00372c000bf0132b80025803b801814be003c877b356db036c0680f6fda32627800001201e300000e760075e6000942b60000329800527000e1773917516c340aea0d1b150db86) (by decide +kernel)

def k9_14 : List (List Nat) := [[0, 0, 2, 2, 2, 0, 0, 0, 0], [0, 0, 2, 2, 2, 0, 0, 0, 2], [0, 0, 2, 2, 2, 0, 0, 2, 0], [0, 0, 2, 2, 2, 0, 0, 2, 2], [0, 0, 2, 2, 2, 0, 2, 0, 0], [0, 0, 2, 2, 2, 0, 2, 0, 2], [0, 0, 2, 2, 2, 0, 2, 2, 0], [0, 0, 2, 2, 2, 0, 2, 2, 2]]
def ak9_14 : List Nat := [99222929992922299]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_14 : Facts k9_14 ak9_14 := exactFrame_sound (bits := 0x140d800642bec3cb80bae35fc0ae00ac0230c002d8037804f1800bf002641f95a02b4f202cdd56f44ce013da42e000000877c000a59380004c78005b00cf803d9073000005ce0055e000846580929d1ea88ac0007160007601be0105800b30055a850e00000010487cc7de985e187bf4db6a47ecf219221b00015e7cd36002ddfc5001652fc2) (by decide +kernel)

def k9_15 : List (List Nat) := [[0, 0, 2, 2, 2, 2, 0, 0, 0], [0, 0, 2, 2, 2, 2, 0, 0, 2], [0, 0, 2, 2, 2, 2, 0, 2, 0], [0, 0, 2, 2, 2, 2, 0, 2, 2], [0, 0, 2, 2, 2, 2, 2, 0, 0], [0, 0, 2, 2, 2, 2, 2, 0, 2], [0, 0, 2, 2, 2, 2, 2, 2, 0], [0, 0, 2, 2, 2, 2, 2, 2, 2]]
def ak9_15 : List Nat := [33222223332222233]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_15 : Facts k9_15 ak9_15 := exactFrame_sound (bits := 0x6c0667fb00001cff49e7e44e003f2a3951aada0037ccf88bd9c020cc000e5e602b404428869870000c6d116e6001300a3001be04e0000004d6000bde0019600356c000c269f00132c8b29b6d13000653ee8ea70007bc022dac2f0000002838e0000615b6b80000075c00ec023600096002780d4c01b43b800019c0057ba0035cf6a6caa27e144b3cdbd0ed2f33a14200a5d00003fbfc6) (by decide +kernel)

def k9_16 : List (List Nat) := [[0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0, 1, 1], [0, 1, 0, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0, 1, 0, 1], [0, 1, 0, 0, 0, 0, 1, 1, 0], [0, 1, 0, 0, 0, 0, 1, 1, 1]]
def ak9_16 : List Nat := [78777777877777787, 13111133133111131, 94999944444999949]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_16 : Facts k9_16 ak9_16 := exactFrame_sound (bits := 0xdec53e0000000b2f0005b016c03f46b0000083c000253d8000060ff7b000cdfffa95e00e3600196003b0030980037c063004c700035806238b0053fe22ab8009406f000007f01d6009e022d60600000b602ad8011038002e74a7000000ac1800096004a97506e4d833adf60b4dc0033c027808180280bd958000000520437c0000001b8058c01860079770000057b60001849f2e828055c0df0165dc6000024601247ae00002580d8031bef00000a8f95a181277f090012778a) (by decide +kernel)

def k9_17 : List (List Nat) := [[0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0, 0, 1], [0, 1, 0, 0, 0, 1, 0, 1, 0], [0, 1, 0, 0, 0, 1, 0, 1, 1], [0, 1, 0, 0, 0, 1, 1, 0, 0], [0, 1, 0, 0, 0, 1, 1, 0, 1], [0, 1, 0, 0, 0, 1, 1, 1, 0], [0, 1, 0, 0, 0, 1, 1, 1, 1]]
def ak9_17 : List Nat := [10111000000011101]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_17 : Facts k9_17 ak9_17 := exactFrame_sound (bits := 0x2f6005e52dac000001b9801d6012c010db0222b800335c003135d4600000017008e020c06d3f00027805911600000ce019600270d419180121fe49b6c0000637f8f0bccd30359f00189dde6ce0abe0007cb8d0d30009c55e00001930026d803167e6a1b0028bf74c01913000207f6acc004b07ea) (by decide +kernel)

def k9_18 : List (List Nat) := [[0, 1, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0, 0, 1], [0, 1, 0, 0, 1, 0, 0, 1, 0], [0, 1, 0, 0, 1, 0, 0, 1, 1], [0, 1, 0, 0, 1, 0, 1, 0, 0], [0, 1, 0, 0, 1, 0, 1, 0, 1], [0, 1, 0, 0, 1, 0, 1, 1, 0], [0, 1, 0, 0, 1, 0, 1, 1, 1]]
def ak9_18 : List Nat := [72772777277727727, 71771711111717717]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_18 : Facts k9_18 ak9_18 := exactFrame_sound (bits := 0x5aee8b0000000d960011f780004f8d0b0000007c30015c946000026f30002c1800491c000c06866f35ea8bc00016dae00038c073de00061801c30009e0ee0000015d300002b0059800d3000b802f70600010601469d9e000000730031e00206180002bc003617900f3181356f609b0010ce7ea205002eef4c189f000707e8e7ed059c1f1ce910c001a2460000399f800069805d8b00012c016c006f00b1805ef00085f643456db6db274ea0db2) (by decide +kernel)

def k9_19 : List (List Nat) := [[0, 1, 0, 0, 1, 1, 0, 0, 0], [0, 1, 0, 0, 1, 1, 0, 0, 1], [0, 1, 0, 0, 1, 1, 0, 1, 0], [0, 1, 0, 0, 1, 1, 0, 1, 1], [0, 1, 0, 0, 1, 1, 1, 0, 0], [0, 1, 0, 0, 1, 1, 1, 0, 1], [0, 1, 0, 0, 1, 1, 1, 1, 0], [0, 1, 0, 0, 1, 1, 1, 1, 1]]
def ak9_19 : List Nat := [13113311311331131, 10110010001001101, 16116666166661161]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_19 : Facts k9_19 ak9_19 := exactFrame_sound (bits := 0x6d802f639fa2ccff34434f0001dc009622298000002d643800013c037805a7a700003180c46001b6da9de6002132700000ac011ead7c000001dee0010600dbb00004045bba0088d1a8300011c00ae8a70000027dc00360068f000269e066c010d01790430151564623ef5c0000fe00151b48600000002e01c7004b01a5e27600000068e003f8033bd800408600023be45b00447c0046833c0be70732078000725f36) (by decide +kernel)

def k9_20 : List (List Nat) := [[0, 1, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 0, 1], [0, 1, 0, 1, 0, 0, 0, 1, 0], [0, 1, 0, 1, 0, 0, 0, 1, 1], [0, 1, 0, 1, 0, 0, 1, 0, 0], [0, 1, 0, 1, 0, 0, 1, 0, 1], [0, 1, 0, 1, 0, 0, 1, 1, 0], [0, 1, 0, 1, 0, 0, 1, 1, 1]]
def ak9_20 : List Nat := [73737773737773737, 31313331113331313, 19191191119119191]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_20 : Facts k9_20 ak9_20 := exactFrame_sound (bits := 0x1c041b002ee0056019fc005703518010be00096012c01b6e1236d1134cc0006ef000151e6900f3fdb246f007d30019e9e230000003d8024e00ba7f8000270575e0001f65800018b580005b1380002b80ff29600000438007601850fe8744470004180025802e8b80000700218700000559c0000c0a6fe000483455500986c0088ac0000c2e2520d08635b000185f32200c8a78000155f126ac1c74d6) (by decide +kernel)

def k9_21 : List (List Nat) := [[0, 1, 0, 1, 0, 1, 0, 0, 0], [0, 1, 0, 1, 0, 1, 0, 0, 1], [0, 1, 0, 1, 0, 1, 0, 1, 0], [0, 1, 0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 1, 1, 0, 0], [0, 1, 0, 1, 0, 1, 1, 0, 1], [0, 1, 0, 1, 0, 1, 1, 1, 0], [0, 1, 0, 1, 0, 1, 1, 1, 1]]
def ak9_21 : List Nat := [14141411111414141, 98989888988898989]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_21 : Facts k9_21 ak9_21 := exactFrame_sound (bits := 0xc7ead80113f00004d320c46d9b75db00034dc001d8077c01e370003392c00002647b00000183001b9ff66d9f70001f00287000ec28358000000e6002d8070c87ac00000045a4b360000003026001122a1b000000fdc00272e1f8000001266000531800361c0000c009e019f0037c01444d80000da3001dc5c0006bd6b0000035de0054bc0035d1799b000d9df0622fc0005e01e743c00000091d2f0000002c3e58f00000016600f2c0067005fc45b00000040600234ef000001260c00005246000365bbb8f19) (by decide +kernel)

def k9_22 : List (List Nat) := [[0, 1, 0, 1, 1, 0, 0, 0, 0], [0, 1, 0, 1, 1, 0, 0, 0, 1], [0, 1, 0, 1, 1, 0, 0, 1, 0], [0, 1, 0, 1, 1, 0, 0, 1, 1], [0, 1, 0, 1, 1, 0, 1, 0, 0], [0, 1, 0, 1, 1, 0, 1, 0, 1], [0, 1, 0, 1, 1, 0, 1, 1, 0], [0, 1, 0, 1, 1, 0, 1, 1, 1]]
def ak9_22 : List Nat := [78788778787788787, 15155151515155151]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_22 : Facts k9_22 ak9_22 := exactFrame_sound (bits := 0x4c0045cf000031816ab0008300c8e001f0c0003380013e0c0395f20c8811a6005fe0002a3201b670011d24cf8000000856700014e03780000012db80001966002d2cc00041801cd8f000000e0f008d3bda1100517700047788d800879f073043f801b1b0d92a211a91e8053a5eb80000013002c8527800000142c001f5d473c000000200318fe55b002f975e440142f8000a87ba61afe8000296fe08c1c19b3201712) (by decide +kernel)

def k9_23 : List (List Nat) := [[0, 1, 0, 1, 1, 1, 0, 0, 0], [0, 1, 0, 1, 1, 1, 0, 0, 1], [0, 1, 0, 1, 1, 1, 0, 1, 0], [0, 1, 0, 1, 1, 1, 0, 1, 1], [0, 1, 0, 1, 1, 1, 1, 0, 0], [0, 1, 0, 1, 1, 1, 1, 0, 1], [0, 1, 0, 1, 1, 1, 1, 1, 0], [0, 1, 0, 1, 1, 1, 1, 1, 1]]
def ak9_23 : List Nat := [31311131113111313]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_23 : Facts k9_23 ak9_23 := exactFrame_sound (bits := 0x136c4e677c04ccb8043a0fe48947b4725ff600db6d5338f00252ffc020021fc0015bd69800f87f809ed860021479a01e0057b700019c057eceb80000018060003580bf009e0258051803580a78000005ebc0d6de9459013b800455d10e80056f1a87e000d3000146000b9ae00006c00ef98001247d16da2) (by decide +kernel)

def k9_24 : List (List Nat) := [[0, 1, 1, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0, 1], [0, 1, 1, 0, 0, 0, 0, 1, 0], [0, 1, 1, 0, 0, 0, 0, 1, 1], [0, 1, 1, 0, 0, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0, 1, 0, 1], [0, 1, 1, 0, 0, 0, 1, 1, 0], [0, 1, 1, 0, 0, 0, 1, 1, 1]]
def ak9_24 : List Nat := [19911119191111991]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_24 : Facts k9_24 ak9_24 := exactFrame_sound (bits := 0xc5c8b3de0a00043bdb2d066245ef234019cfec0a632dc6000826420801efd85480b147081492e4000ba3c90577e012a26000107fdc9b6c47557d90cda9801ee00624c3800000bc020860003d8024ae69c000002c77800060056fb7058252fc000878f9089f803b3986a05d640009a07a0565ec013b0bf06) (by decide +kernel)

def k9_25 : List (List Nat) := [[0, 1, 1, 0, 0, 1, 0, 0, 0], [0, 1, 1, 0, 0, 1, 0, 0, 1], [0, 1, 1, 0, 0, 1, 0, 1, 0], [0, 1, 1, 0, 0, 1, 0, 1, 1], [0, 1, 1, 0, 0, 1, 1, 0, 0], [0, 1, 1, 0, 0, 1, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1, 1, 0], [0, 1, 1, 0, 0, 1, 1, 1, 1]]
def ak9_25 : List Nat := [72277277777277227, 91199119991199119, 31133111111133113]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_25 : Facts k9_25 ak9_25 := exactFrame_sound (bits := 0x12e015bfab1c000000b1a55c000012c0d37001fb004db000ba9fe8d0c6423f3204cdd0f8009e1e366d8010bf0000baf136952ffa1a28583000017e029c0509700022c0358091573800006f0eb770000001f4c0a70000007d18007b8000514580000050d82476ae8c53217c00482fdb68a30727b0005ee809b62805ae0000aae94a418215bec226c0014bfc434d80035e7da7d2c0003c7600029c002e00c000014df80006f001260074af000087dad38000000a119f00000937c0002c8e60db45) (by decide +kernel)

def k9_26 : List (List Nat) := [[0, 1, 1, 0, 1, 0, 0, 0, 0], [0, 1, 1, 0, 1, 0, 0, 0, 1], [0, 1, 1, 0, 1, 0, 0, 1, 0], [0, 1, 1, 0, 1, 0, 0, 1, 1], [0, 1, 1, 0, 1, 0, 1, 0, 0], [0, 1, 1, 0, 1, 0, 1, 0, 1], [0, 1, 1, 0, 1, 0, 1, 1, 0], [0, 1, 1, 0, 1, 0, 1, 1, 1]]
def ak9_26 : List Nat := [98898999899989889, 19919191919191991, 32232322322323223, 98898988888989889]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_26 : Facts k9_26 ak9_26 := exactFrame_sound (bits := 0x7f8039f002b805f8300001a580001e0be000007e180005ef81aa0c00120fa0dbe7c0055e0050b00278141e700005180114300037c01090767098013d76c58000003f80b700df016de000950f00004b00974d80000db6000a367c16c8620c01a3cc510067a06f015dc095ce00106e8c50c1c91abad7b0c897c00098051801dae180000b498f00000af0498c0000005fd860000132e2fc000000664a6c000004b01b00559f9b4ccce00016c0f5a1f80000033000fe6000bf6e7e000000023000303c000) (by decide +kernel)

def k9_27 : List (List Nat) := [[0, 1, 1, 0, 1, 1, 0, 0, 0], [0, 1, 1, 0, 1, 1, 0, 0, 1], [0, 1, 1, 0, 1, 1, 0, 1, 0], [0, 1, 1, 0, 1, 1, 0, 1, 1], [0, 1, 1, 0, 1, 1, 1, 0, 0], [0, 1, 1, 0, 1, 1, 1, 0, 1], [0, 1, 1, 0, 1, 1, 1, 1, 0], [0, 1, 1, 0, 1, 1, 1, 1, 1]]
def ak9_27 : List Nat := [31131133333113113]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_27 : Facts k9_27 ak9_27 := exactFrame_sound (bits := 0x10d8f851c50102185bd65742a50001eef88f26c0369e8446700856e0001b00e600000800c000f9800b4ff1c000001dc18002fd38000507cdc0000017005e01219bac000004f014f1600007ec01ac033e002b002ec00f78063758000ce2f000012d60004e07f7000000c818002e073f6000001be98600000ac034ab118000007cce0000d1f70000175e00003001b007b5abf13430359c86650c019f0088e001976f800003c2f0000a58029c017807f0189c004b807c9e518000003380146006c008cfd1) (by decide +kernel)

def k9_28 : List (List Nat) := [[0, 1, 1, 1, 0, 0, 0, 0, 0], [0, 1, 1, 1, 0, 0, 0, 0, 1], [0, 1, 1, 1, 0, 0, 0, 1, 0], [0, 1, 1, 1, 0, 0, 0, 1, 1], [0, 1, 1, 1, 0, 0, 1, 0, 0], [0, 1, 1, 1, 0, 0, 1, 0, 1], [0, 1, 1, 1, 0, 0, 1, 1, 0], [0, 1, 1, 1, 0, 0, 1, 1, 1]]
def ak9_28 : List Nat := [71117777777771117, 98889999899998889, 34443343334334443, 13331131313113331, 37773377777337773]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_28 : Facts k9_28 ak9_28 := exactFrame_sound (bits := 0x101803f80557ba56000000207cc8c000004b012d40bc000001ec700024180c5396ff22aae1033294c8768bc058cf000223800939cee0000002d4f3cc0000002e176c00000ec036792de0028cbd8227c8e00037ab700001c74f8000020ee9e0000069807ce0041600bf01fc076d7b0000082483c00106e0000637e18b01eeb000cddc000b6002d80073006f097000002860011a7e6cd8028f7eed0b7c000c2c002780d3018d046e000003180d80ec839e6df70027c000700c2b00074bb6700000147004d74004aff35) (by decide +kernel)

def k9_29 : List (List Nat) := [[0, 1, 1, 1, 0, 1, 0, 0, 0], [0, 1, 1, 1, 0, 1, 0, 0, 1], [0, 1, 1, 1, 0, 1, 0, 1, 0], [0, 1, 1, 1, 0, 1, 0, 1, 1], [0, 1, 1, 1, 0, 1, 1, 0, 0], [0, 1, 1, 1, 0, 1, 1, 0, 1], [0, 1, 1, 1, 0, 1, 1, 1, 0], [0, 1, 1, 1, 0, 1, 1, 1, 1]]
def ak9_29 : List Nat := [15551511111515551, 71117177177171117, 34443434343434443, 95559559595595559, 16661666666616661]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_29 : Facts k9_29 ak9_29 := exactFrame_sound (bits := 0x4960029c047757000001e002af0c0000c2fb76000003edc4580000047008d800170004b0000780051acf00000b9c00d460015beb003106c292fc01be005c0166c0020c03fc00eb80073c031815c067e0035dc6580000061dc3180000008ac0032c02622e41c00051ed01a403d26b7fc60d80785d35104cfda11044c0185cde333c013a905e000001b3275800003ce016c04998003f33000269bfbb000000152e0007b80237e000cf8022e300037c026de147cf0001773e00037c0037d8b30000002a7b800067008d804b00860a9ecefcd4ac077f800df00699fe00001cb8007600730036036830002cfe821) (by decide +kernel)

def k9_30 : List (List Nat) := [[0, 1, 1, 1, 1, 0, 0, 0, 0], [0, 1, 1, 1, 1, 0, 0, 0, 1], [0, 1, 1, 1, 1, 0, 0, 1, 0], [0, 1, 1, 1, 1, 0, 0, 1, 1], [0, 1, 1, 1, 1, 0, 1, 0, 0], [0, 1, 1, 1, 1, 0, 1, 0, 1], [0, 1, 1, 1, 1, 0, 1, 1, 0], [0, 1, 1, 1, 1, 0, 1, 1, 1]]
def ak9_30 : List Nat := [15555111511155551, 74444747774744447]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_30 : Facts k9_30 ak9_30 := exactFrame_sound (bits := 0x2040990e0db0dae7cf9223686c1c4e00493c2861190e4d82a1db80002df9915803360038c39bd80000007c9e00070c11c00003b23000385ab3f00000023c0686004ecf80002834a933a00001aaf656c19309c0a0d3978001c9a1a6d9265358000858e70a37437080f801de76bb000000a788b460000006f80918029600fe03380f59543000000c076b4de8506eb4e8764d9a) (by decide +kernel)

def k9_31 : List (List Nat) := [[0, 1, 1, 1, 1, 1, 0, 0, 0], [0, 1, 1, 1, 1, 1, 0, 0, 1], [0, 1, 1, 1, 1, 1, 0, 1, 0], [0, 1, 1, 1, 1, 1, 0, 1, 1], [0, 1, 1, 1, 1, 1, 1, 0, 0], [0, 1, 1, 1, 1, 1, 1, 0, 1], [0, 1, 1, 1, 1, 1, 1, 1, 0], [0, 1, 1, 1, 1, 1, 1, 1, 1]]
def ak9_31 : List Nat := [10000010101000001, 16666661116666661, 16666661616666661, 16666666666666661]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk9_31 : Facts k9_31 ak9_31 := exactFrame_sound (bits := 0x1fc029f80033800b3e83e000000d9cc001be005e2f5780000019b785800001be00c30060947005c79052db041067d1cd62ce1e7f80000060c019e00b7000d805c600398025d4b98000002b3000f58029c021094ec0000018194e6a6b80598012f8013c013f000d8006abda947195e6bb02236cd2ed8007cff00006ac00e7802ae0026ad80000c70001e0124f580001b2014041cb800140d244601adc001c1800027b2199fe00dc30004ac01060370477000005bc00e7068c000000838002b002ddc00051806da2b00000) (by decide +kernel)

def answers9 : List Nat := (((((ak9_0 ++ ak9_1) ++ (ak9_2 ++ ak9_3)) ++ ((ak9_4 ++ ak9_5) ++ (ak9_6 ++ ak9_7))) ++ (((ak9_8 ++ ak9_9) ++ (ak9_10 ++ ak9_11)) ++ ((ak9_12 ++ ak9_13) ++ (ak9_14 ++ ak9_15)))) ++ ((((ak9_16 ++ ak9_17) ++ (ak9_18 ++ ak9_19)) ++ ((ak9_20 ++ ak9_21) ++ (ak9_22 ++ ak9_23))) ++ (((ak9_24 ++ ak9_25) ++ (ak9_26 ++ ak9_27)) ++ ((ak9_28 ++ ak9_29) ++ (ak9_30 ++ ak9_31)))))
def keys9 : List (List Nat) := (((((k9_0 ++ k9_1) ++ (k9_2 ++ k9_3)) ++ ((k9_4 ++ k9_5) ++ (k9_6 ++ k9_7))) ++ (((k9_8 ++ k9_9) ++ (k9_10 ++ k9_11)) ++ ((k9_12 ++ k9_13) ++ (k9_14 ++ k9_15)))) ++ ((((k9_16 ++ k9_17) ++ (k9_18 ++ k9_19)) ++ ((k9_20 ++ k9_21) ++ (k9_22 ++ k9_23))) ++ (((k9_24 ++ k9_25) ++ (k9_26 ++ k9_27)) ++ ((k9_28 ++ k9_29) ++ (k9_30 ++ k9_31)))))
theorem facts9 : Facts keys9 answers9 := (facts_append (facts_append (facts_append (facts_append (facts_append fk9_0 fk9_1) (facts_append fk9_2 fk9_3)) (facts_append (facts_append fk9_4 fk9_5) (facts_append fk9_6 fk9_7))) (facts_append (facts_append (facts_append fk9_8 fk9_9) (facts_append fk9_10 fk9_11)) (facts_append (facts_append fk9_12 fk9_13) (facts_append fk9_14 fk9_15)))) (facts_append (facts_append (facts_append (facts_append fk9_16 fk9_17) (facts_append fk9_18 fk9_19)) (facts_append (facts_append fk9_20 fk9_21) (facts_append fk9_22 fk9_23))) (facts_append (facts_append (facts_append fk9_24 fk9_25) (facts_append fk9_26 fk9_27)) (facts_append (facts_append fk9_28 fk9_29) (facts_append fk9_30 fk9_31)))))
set_option maxRecDepth 8192 in
theorem complete9 : keys9 = twoKeys 9 := by decide +kernel

theorem cover9 (p : Nat) (hp : IsTerm p) {t : List Nat}
    (hm : t ∈ twoKeys 9) (hs : signature (Nat.digits 10 p) = mirror t) : p ∈ answers9 :=
  facts9.1 _ (complete9.symm ▸ hm) p hp hs

def k10_0 : List (List Nat) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 0, 0, 8, 0], [0, 0, 0, 0, 0, 0, 0, 0, 8, 8], [0, 0, 0, 0, 0, 0, 0, 7, 0, 0], [0, 0, 0, 0, 0, 0, 0, 7, 0, 7], [0, 0, 0, 0, 0, 0, 0, 7, 7, 0], [0, 0, 0, 0, 0, 0, 0, 7, 7, 7]]
def ak10_0 : List Nat := [1111111111111111111, 9999999992999999999, 9999999889889999999]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_0 : Facts k10_0 ak10_0 := exactFrame_sound (bits := 0x1b0c6e6d1b836d805f095ec96980c6019c03a300058c0013005ab800000003e002ee2c0001b8e0b9e00000000e0e165825b5ecda181826daa6d80028d8000277ee54d8000239ea988d23a35303ce3d92300607ec003b33ec411f6c16f22c001cbc7d48808980000bba86000036aac00026fe000f90600005dc000de0129c00b6c00cd5c051cc000ee7000012fe87ab0cd63a01) (by decide +kernel)

def k10_1 : List (List Nat) := [[0, 0, 0, 0, 0, 0, 6, 0, 0, 0], [0, 0, 0, 0, 0, 0, 6, 0, 0, 6], [0, 0, 0, 0, 0, 0, 6, 0, 6, 0], [0, 0, 0, 0, 0, 0, 6, 0, 6, 6], [0, 0, 0, 0, 0, 0, 6, 6, 0, 0], [0, 0, 0, 0, 0, 0, 6, 6, 0, 6], [0, 0, 0, 0, 0, 0, 6, 6, 6, 0], [0, 0, 0, 0, 0, 0, 6, 6, 6, 6]]
def ak10_1 : List Nat := [7777772727272777777, 1111116616166111111, 1111118888888111111]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_1 : Facts k10_1 ak10_1 := exactFrame_sound (bits := 0x247000260276e000670009851b30000000fbeddc0000021d30001a600cb600061b000ce7b0000d800907b9206c4700189d1b05b70aab6000eb008420f0000077800a0d63030000000202a37000000f87ac00000760020c0059f43600be028f524fbc035dc000ade76b6c0005e7f34ee0c00013011e02cd800e018000c904477000000019c37e000000b3000b77580000b6fccc0000048dc0005580196025806c99e0000606005d5a995e0000000d56d0acc00000005bf00062c00f9e36000026c828e0d3d115820f7c000593e2c47eae00328b44454be0069ef786d8a7dbf80034cc7456) (by decide +kernel)

def k10_2 : List (List Nat) := [[0, 0, 0, 0, 0, 5, 0, 0, 0, 0], [0, 0, 0, 0, 0, 5, 0, 0, 0, 5], [0, 0, 0, 0, 0, 5, 0, 0, 5, 0], [0, 0, 0, 0, 0, 5, 0, 0, 5, 5], [0, 0, 0, 0, 0, 5, 0, 5, 0, 0], [0, 0, 0, 0, 0, 5, 0, 5, 0, 5], [0, 0, 0, 0, 0, 5, 0, 5, 5, 0], [0, 0, 0, 0, 0, 5, 0, 5, 5, 5]]
def ak10_2 : List Nat := [1111191111111911111, 1111141114111411111, 1111151151511511111]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_2 : Facts k10_2 ak10_2 := exactFrame_sound (bits := 0x5f6d030000031dbf00005f8067c0071afd770000000606002d8037800dc28bb1c000bb4f2067051763a0a625cf801a030000fc3614db00053ac00003d7d536d8a2f9d8002894bb0e42da4187f960003843d1d8c5ce400028347dd6dac0509f64ca055f58012b002c3dd01780000000d5bf72b00000004cb3000059c010de5c0000aee0040ec002a29b00002c1c00273260000c01d6328108760c00001fc005f806c014ad8327378000dbc38000010c70430000000cd805700498005603040070000047808072cf00232b8fc1) (by decide +kernel)

def k10_3 : List (List Nat) := [[0, 0, 0, 0, 0, 5, 5, 0, 0, 0], [0, 0, 0, 0, 0, 5, 5, 0, 0, 5], [0, 0, 0, 0, 0, 5, 5, 0, 5, 0], [0, 0, 0, 0, 0, 5, 5, 0, 5, 5], [0, 0, 0, 0, 0, 5, 5, 5, 0, 0], [0, 0, 0, 0, 0, 5, 5, 5, 0, 5], [0, 0, 0, 0, 0, 5, 5, 5, 5, 0], [0, 0, 0, 0, 0, 5, 5, 5, 5, 5]]
def ak10_3 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_3 : Facts k10_3 ak10_3 := exactFrame_sound (bits := 0x2000e5177faa20145d8e102a6cb42291a3f36001837b64db11e8538000b63f41586dba641345c780001d3902899601dfd00003a9ee9008b57902b09fda0001176000021de29506000cac00924ec0000b60328e0000cc004fd5ff00000165f0006b00300c23d8002247be4601f2ec4f980393e684b80000001dae17c8c0000000e30db8e0000001bc00fb600066f80031809700a58019c001aec00073b00004ff0000724c000) (by decide +kernel)

def k10_4 : List (List Nat) := [[0, 0, 0, 0, 4, 0, 0, 0, 0, 0], [0, 0, 0, 0, 4, 0, 0, 0, 0, 4], [0, 0, 0, 0, 4, 0, 0, 0, 4, 0], [0, 0, 0, 0, 4, 0, 0, 0, 4, 4], [0, 0, 0, 0, 4, 0, 0, 4, 0, 0], [0, 0, 0, 0, 4, 0, 0, 4, 0, 4], [0, 0, 0, 0, 4, 0, 0, 4, 4, 0], [0, 0, 0, 0, 4, 0, 0, 4, 4, 4]]
def ak10_4 : List Nat := [3333733377733373333, 1111811881881181111]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_4 : Facts k10_4 ak10_4 := exactFrame_sound (bits := 0x130e2763ccd61800284f34aae003f6007845b98000000d5800ff5c600002972f00000ab001c145d8e8e4aec13da0039d08ff103220d3db2100743c0042590d446d917809e063001d4e0000828f2b0000007bdce60000047583fc0000006e00aae0032751800011602580a5bd000058bfca6c011e1be817cfb6d8a0c06c362151c00d8fbe6a32b73000003156b80000f5eb19e0000005f803b004bb8000f601a98027b60005e00) (by decide +kernel)

def k10_5 : List (List Nat) := [[0, 0, 0, 0, 4, 0, 4, 0, 0, 0], [0, 0, 0, 0, 4, 0, 4, 0, 0, 4], [0, 0, 0, 0, 4, 0, 4, 0, 4, 0], [0, 0, 0, 0, 4, 0, 4, 0, 4, 4], [0, 0, 0, 0, 4, 0, 4, 4, 0, 0], [0, 0, 0, 0, 4, 0, 4, 4, 0, 4], [0, 0, 0, 0, 4, 0, 4, 4, 4, 0], [0, 0, 0, 0, 4, 0, 4, 4, 4, 4]]
def ak10_5 : List Nat := [9999191999991919999, 1111414141414141111, 9999191191911919999, 7777373337333737777]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_5 : Facts k10_5 ak10_5 := exactFrame_sound (bits := 0x2682f17432851763d0496ee0005bab0000fe060c037c03e700009800023e00005c031600b6036db654e1e8b45592fc580000638005300192e00332b80008e0318043f000a7001deae00002580c315468f15b6d910c1799205b7444d8001e08f0302d6f002fccf800003b3f699c05b007070003171ded0332a01eb63c00298c0f836c01625d81204a1800075178000a75b83000001b6c0013e004ff003a2424db000000071e009e07f60039180051f800fd80360029fafc5) (by decide +kernel)

def k10_6 : List (List Nat) := [[0, 0, 0, 0, 4, 4, 0, 0, 0, 0], [0, 0, 0, 0, 4, 4, 0, 0, 0, 4], [0, 0, 0, 0, 4, 4, 0, 0, 4, 0], [0, 0, 0, 0, 4, 4, 0, 0, 4, 4], [0, 0, 0, 0, 4, 4, 0, 4, 0, 0], [0, 0, 0, 0, 4, 4, 0, 4, 0, 4], [0, 0, 0, 0, 4, 4, 0, 4, 4, 0], [0, 0, 0, 0, 4, 4, 0, 4, 4, 4]]
def ak10_6 : List Nat := [9999229999999229999]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_6 : Facts k10_6 ak10_6 := exactFrame_sound (bits := 0xae0104a6dff000000028f0041806180040580000180637d800007012c0186000b3bfda801b7f402605a38e0000bfd41e1b00173f9a3800f5f00f1aade24810f3d86c2a230001dcf000016a3d823e600aee6d9260d8e6f90c88300964e6000239b008401365c0025838820cbb9acafc4237f000046e001cbf0003423e0000f70067005780174b0002dd740041ef780000104fd5) (by decide +kernel)

def k10_7 : List (List Nat) := [[0, 0, 0, 0, 4, 4, 4, 0, 0, 0], [0, 0, 0, 0, 4, 4, 4, 0, 0, 4], [0, 0, 0, 0, 4, 4, 4, 0, 4, 0], [0, 0, 0, 0, 4, 4, 4, 0, 4, 4], [0, 0, 0, 0, 4, 4, 4, 4, 0, 0], [0, 0, 0, 0, 4, 4, 4, 4, 0, 4], [0, 0, 0, 0, 4, 4, 4, 4, 4, 0], [0, 0, 0, 0, 4, 4, 4, 4, 4, 4]]
def ak10_7 : List Nat := [7777333777773337777, 9999888998998889999, 9999222929292229999, 7777666676766667777, 1111888881888881111]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_7 : Facts k10_7 ak10_7 := exactFrame_sound (bits := 0x3083f803a5cc2891cbc5800dacd4212780cb01af71355800000005c07f933eac00000002aa478000019300181112c0000014051898001eb90dc98980001802678004a6004a70008360004b008e7102580000004b01b00194e7e150e4cf00681f00009c9e736c0631679c26c7ff31e801b6cd4a60072370000cbef0000fe5f0000bc5a1cf00000008f001d800b9f4000002aefd5678007f0011c01d8d60000c26004b02780db6c1b8b9dd19b73118a180000004bf0002b00ce032c06425d2180000005d805ab8002cf4c028f1c00012fc855) (by decide +kernel)

def k10_8 : List (List Nat) := [[0, 0, 0, 3, 0, 0, 0, 0, 0, 0], [0, 0, 0, 3, 0, 0, 0, 0, 0, 3], [0, 0, 0, 3, 0, 0, 0, 0, 3, 0], [0, 0, 0, 3, 0, 0, 0, 0, 3, 3], [0, 0, 0, 3, 0, 0, 0, 3, 0, 0], [0, 0, 0, 3, 0, 0, 0, 3, 0, 3], [0, 0, 0, 3, 0, 0, 0, 3, 3, 0], [0, 0, 0, 3, 0, 0, 0, 3, 3, 3]]
def ak10_8 : List Nat := [1112111121211112111]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_8 : Facts k10_8 ak10_8 := exactFrame_sound (bits := 0x61600e303c3000e4f66b85bb4e000001d9700092600252c7cbc00000006600b0b2300000b7f8a600000036f5000f40e8a6c006e0fdfa48300001ae7aa430546d800176f43a233952726846c07614c000538ec1a47b000361b0000cf80117670000067007f02c812f970000000399800251f462580971cc201619ac7708483bf5b00008c0e000014af9118045b7daa) (by decide +kernel)

def k10_9 : List (List Nat) := [[0, 0, 0, 3, 0, 0, 3, 0, 0, 0], [0, 0, 0, 3, 0, 0, 3, 0, 0, 3], [0, 0, 0, 3, 0, 0, 3, 0, 3, 0], [0, 0, 0, 3, 0, 0, 3, 0, 3, 3], [0, 0, 0, 3, 0, 0, 3, 3, 0, 0], [0, 0, 0, 3, 0, 0, 3, 3, 0, 3], [0, 0, 0, 3, 0, 0, 3, 3, 3, 0], [0, 0, 0, 3, 0, 0, 3, 3, 3, 3]]
def ak10_9 : List Nat := [1115115111115115111, 7772772727272772777]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_9 : Facts k10_9 ak10_9 := exactFrame_sound (bits := 0x93360142721b246c740003c6f6683a7900003a9e02dd90d9250c0b8f66c72d8d91b733440f603002c7300004ef205600f4ad0d030b40344d07bd0c0e2fec00023dfd90893b0b0000000938005f803810d80001ea3780001286001cec30000681b000ad980001c9e8a98000848f01c1810eb6300000b0eb452225f000000c1c78c380000002b68b770000000abe001fb0067803570001ee000980cd63a821) (by decide +kernel)

def k10_10 : List (List Nat) := [[0, 0, 0, 3, 0, 3, 0, 0, 0, 0], [0, 0, 0, 3, 0, 3, 0, 0, 0, 3], [0, 0, 0, 3, 0, 3, 0, 0, 3, 0], [0, 0, 0, 3, 0, 3, 0, 0, 3, 3], [0, 0, 0, 3, 0, 3, 0, 3, 0, 0], [0, 0, 0, 3, 0, 3, 0, 3, 0, 3], [0, 0, 0, 3, 0, 3, 0, 3, 3, 0], [0, 0, 0, 3, 0, 3, 0, 3, 3, 3]]
def ak10_10 : List Nat := [1113131113111313111, 7774747744477474777, 1114141444441414111]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_10 : Facts k10_10 ak10_10 := exactFrame_sound (bits := 0x980758032ce000e2f0002a5ccdc000000cf7d058000006303d98b00005fb960000249e8051763b06480bc06c0005cf50726081b6ed2836dd1b0015d1fd155b000c7c000b7c002e87c00004b6ba0f800000027b006c48477e0000000f700aff000093800178039fb000037a62d8000002e4460000d80040ae0000596f6511b70099f80000c2f6580c1720c97eb60004701a601eec007a8c000ec0352c77c00000236012c03c4b9b234361b3ccc000a9ee43045dc0000cdfba) (by decide +kernel)

def k10_11 : List (List Nat) := [[0, 0, 0, 3, 0, 3, 3, 0, 0, 0], [0, 0, 0, 3, 0, 3, 3, 0, 0, 3], [0, 0, 0, 3, 0, 3, 3, 0, 3, 0], [0, 0, 0, 3, 0, 3, 3, 0, 3, 3], [0, 0, 0, 3, 0, 3, 3, 3, 0, 0], [0, 0, 0, 3, 0, 3, 3, 3, 0, 3], [0, 0, 0, 3, 0, 3, 3, 3, 3, 0], [0, 0, 0, 3, 0, 3, 3, 3, 3, 3]]
def ak10_11 : List Nat := [9998988989898898999, 7774744477744474777, 7773733373733373777]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_11 : Facts k10_11 ak10_11 := exactFrame_sound (bits := 0xc03fbe000f67789b01093cfb274a2ec7002457bc08521580105180001afa3b52a3000bf0008e003610c0001a600374ec0000bd801b7ff80000c151ec001957aaa4847600000044c0002ac00d160006c0381fe0000cc7eb8c0000006701edc006c0e0b790cac0236ac832303c28e0003d13d046ce3000afb000b78035ffac000022070002aa300022c079b8c1800000ae030f9bd805179ecdafe023c01580070116015ae0015560028e000d6fea0df09ab600001067ba) (by decide +kernel)

def k10_12 : List (List Nat) := [[0, 0, 0, 3, 3, 0, 0, 0, 0, 0], [0, 0, 0, 3, 3, 0, 0, 0, 0, 3], [0, 0, 0, 3, 3, 0, 0, 0, 3, 0], [0, 0, 0, 3, 3, 0, 0, 0, 3, 3], [0, 0, 0, 3, 3, 0, 0, 3, 0, 0], [0, 0, 0, 3, 3, 0, 0, 3, 0, 3], [0, 0, 0, 3, 3, 0, 0, 3, 3, 0], [0, 0, 0, 3, 3, 0, 0, 3, 3, 3]]
def ak10_12 : List Nat := [9998899999999988999, 1119911911191199111]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_12 : Facts k10_12 ak10_12 := exactFrame_sound (bits := 0x14051763b009aabdd800151a81a32dd1b045c8ce0000554e430c02eaea498000ecf994932082773a380008487ad6946000db700124bfc00007ce003d60015801f58000f2f804fd9d2098004df17a1a19f00643644b800a238000338035b4b00002560083010259f800003b1ac0006980df804cc005000263f000013df8602408fb356c013de93000000fe02cd8009ffb800016c0578c77000001ac05ce0020c009b65f7e66fa366d) (by decide +kernel)

def k10_13 : List (List Nat) := [[0, 0, 0, 3, 3, 0, 3, 0, 0, 0], [0, 0, 0, 3, 3, 0, 3, 0, 0, 3], [0, 0, 0, 3, 3, 0, 3, 0, 3, 0], [0, 0, 0, 3, 3, 0, 3, 0, 3, 3], [0, 0, 0, 3, 3, 0, 3, 3, 0, 0], [0, 0, 0, 3, 3, 0, 3, 3, 0, 3], [0, 0, 0, 3, 3, 0, 3, 3, 3, 0], [0, 0, 0, 3, 3, 0, 3, 3, 3, 3]]
def ak10_13 : List Nat := [9994494444444944999]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_13 : Facts k10_13 ak10_13 := exactFrame_sound (bits := 0x6d33c00038c04014ca9c0000003af70004f024c6001be00170008d6c00033cfd3cc0000002d4c4df800000099801b4c6a2c0000000bde002e07f7ea28390c0036d7c8db60164e000be743a300060b00022dec4a1801a14df34527500001aaf726c07e01d049b00b2b21a33096cb219a0d2ba0002a17ff8c00161e000196faa61be0001d5f0001236dc00002887c00008e45c0000278054077000002b00d6f000176f54e00000015170004b0012f7b6c0027e3fe60b5f85ed32b7a2) (by decide +kernel)

def k10_14 : List (List Nat) := [[0, 0, 0, 3, 3, 3, 0, 0, 0, 0], [0, 0, 0, 3, 3, 3, 0, 0, 0, 3], [0, 0, 0, 3, 3, 3, 0, 0, 3, 0], [0, 0, 0, 3, 3, 3, 0, 0, 3, 3], [0, 0, 0, 3, 3, 3, 0, 3, 0, 0], [0, 0, 0, 3, 3, 3, 0, 3, 0, 3], [0, 0, 0, 3, 3, 3, 0, 3, 3, 0], [0, 0, 0, 3, 3, 3, 0, 3, 3, 3]]
def ak10_14 : List Nat := [7779997799977999777]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_14 : Facts k10_14 ak10_14 := exactFrame_sound (bits := 0x40aa778000359ec6465bcd0e0001c9f7a082f98836c00150bcd2ec019c067c000a57f700000051c01eff7c00000b807f8014300b11b4a2600405bc000054bfd483800dc9f00000e0139e7000023fd8000a700b2c009600fb78001421f4aa03b598017d39d181f0f304d9d65dcd98b22f002c7e87501803a1b3000010a1c00024195e60000011e00dee000463d80000) (by decide +kernel)

def k10_15 : List (List Nat) := [[0, 0, 0, 3, 3, 3, 3, 0, 0, 0], [0, 0, 0, 3, 3, 3, 3, 0, 0, 3], [0, 0, 0, 3, 3, 3, 3, 0, 3, 0], [0, 0, 0, 3, 3, 3, 3, 0, 3, 3], [0, 0, 0, 3, 3, 3, 3, 3, 0, 0], [0, 0, 0, 3, 3, 3, 3, 3, 0, 3], [0, 0, 0, 3, 3, 3, 3, 3, 3, 0], [0, 0, 0, 3, 3, 3, 3, 3, 3, 3]]
def ak10_15 : List Nat := [7778888778778888777, 7775555555555555777]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_15 : Facts k10_15 ak10_15 := exactFrame_sound (bits := 0xe3c9e0000282276000002b008baf00002ec005fd28c9c00000008086e3df6eaa83000eb801460028cc001f3d80006c050fc00eedf800006dfba1ed780150ce7dd26db0000490becdb6d8a71938ba3210146346a8507c8646f9ea069b012db78000125d0d09c5ec00001d601f37b0000cc21600006302580c9507c007243d12ad30141030e83599ac7000caf442) (by decide +kernel)

def k10_16 : List (List Nat) := [[0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 0, 0, 0, 2], [0, 0, 2, 0, 0, 0, 0, 0, 2, 0], [0, 0, 2, 0, 0, 0, 0, 0, 2, 2], [0, 0, 2, 0, 0, 0, 0, 2, 0, 0], [0, 0, 2, 0, 0, 0, 0, 2, 0, 2], [0, 0, 2, 0, 0, 0, 0, 2, 2, 0], [0, 0, 2, 0, 0, 0, 0, 2, 2, 2]]
def ak10_16 : List Nat := [7737777337337777377]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_16 : Facts k10_16 ak10_16 := exactFrame_sound (bits := 0x8d91db3980007d1e526d8000224f3602b8004e20cd8000006b00005600033e019418ef000000b78052b8004a6003634d7f00133973055aeec0d800000357000de0150c00070171802fb8006380ab60048c009095827c00000004de0040e002c8999ee00000009670018f800e86300007f0060239e00035e7d910d800051be69b40f5d0f0000dcee836c217d4b4642004afcf00000813d0617e66cdb6bb45f800ceace854103014b7e0000be7e2) (by decide +kernel)

def k10_17 : List (List Nat) := [[0, 0, 2, 0, 0, 0, 2, 0, 0, 0], [0, 0, 2, 0, 0, 0, 2, 0, 0, 2], [0, 0, 2, 0, 0, 0, 2, 0, 2, 0], [0, 0, 2, 0, 0, 0, 2, 0, 2, 2], [0, 0, 2, 0, 0, 0, 2, 2, 0, 0], [0, 0, 2, 0, 0, 0, 2, 2, 0, 2], [0, 0, 2, 0, 0, 0, 2, 2, 2, 0], [0, 0, 2, 0, 0, 0, 2, 2, 2, 2]]
def ak10_17 : List Nat := [3383338333338333833, 1181118181818111811]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_17 : Facts k10_17 ak10_17 := exactFrame_sound (bits := 0x1b0036f604813cbfd92443cdb6d0db020860e45a1300eb6c000918074efb37f0000000028d3fd80000002e0016b3866000000021c00e3012c004503c65f9021633d00001d3ead0b00b602370001c021a580004a60021f8008f005f78001087c0002d6d79e60000000a0e001098d3fb0000000a7c90c000016cc0049f80000f8000eab306e4c1b680e38001aee80713a00001e7e4b9ddd4c00000057c00020460001d5e4c0000319800410380000123d3c000000dbe003cd800739d8000084433c000001277b0019b5f05) (by decide +kernel)

def k10_18 : List (List Nat) := [[0, 0, 2, 0, 0, 2, 0, 0, 0, 0], [0, 0, 2, 0, 0, 2, 0, 0, 0, 2], [0, 0, 2, 0, 0, 2, 0, 0, 2, 0], [0, 0, 2, 0, 0, 2, 0, 0, 2, 2], [0, 0, 2, 0, 0, 2, 0, 2, 0, 0], [0, 0, 2, 0, 0, 2, 0, 2, 0, 2], [0, 0, 2, 0, 0, 2, 0, 2, 2, 0], [0, 0, 2, 0, 0, 2, 0, 2, 2, 2]]
def ak10_18 : List Nat := [9989989999999899899, 9989989898989899899, 7757757555557577577]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_18 : Facts k10_18 ak10_18 := exactFrame_sound (bits := 0x1be008d58000ac06300b587c00006f806c082df800329990ea8008f97c821b025c83b025ed6000cb002f765a3c00000022fc0073f3d1c0000003487efd800000002130c000010c13ebdb36eb98003bc0030980027f800f757e980000038b801138031c006024bf0021c6400019b46f90287900035c4f00000161e0e99600566000bec000c300de6002d8085800706a00003b4becdb645ef2d80000727029770013ee0032678000cae7f060000003ae015098001ac0141ec65c0000002658009b66d) (by decide +kernel)

def k10_19 : List (List Nat) := [[0, 0, 2, 0, 0, 2, 2, 0, 0, 0], [0, 0, 2, 0, 0, 2, 2, 0, 0, 2], [0, 0, 2, 0, 0, 2, 2, 0, 2, 0], [0, 0, 2, 0, 0, 2, 2, 0, 2, 2], [0, 0, 2, 0, 0, 2, 2, 2, 0, 0], [0, 0, 2, 0, 0, 2, 2, 2, 0, 2], [0, 0, 2, 0, 0, 2, 2, 2, 2, 0], [0, 0, 2, 0, 0, 2, 2, 2, 2, 2]]
def ak10_19 : List Nat := [1181188818188811811]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_19 : Facts k10_19 ak10_19 := exactFrame_sound (bits := 0x131ad41b6000538bfe96db0011613c936b3a3700006ef3fc1180199e0000cefe25cf000cf00d1cb00012e5f000089c015d5e0000e378001639c00001860004b0180dd57ce4e7e60537dacf91b029c76dfe36dcdfec000002fc043138000be28dce0000001780fdc004162300491d419a8db6498241ec002441ea6c3c7df00092bf8a6db002a89e4230004b078a) (by decide +kernel)

def k10_20 : List (List Nat) := [[0, 0, 2, 0, 2, 0, 0, 0, 0, 0], [0, 0, 2, 0, 2, 0, 0, 0, 0, 2], [0, 0, 2, 0, 2, 0, 0, 0, 2, 0], [0, 0, 2, 0, 2, 0, 0, 0, 2, 2], [0, 0, 2, 0, 2, 0, 0, 2, 0, 0], [0, 0, 2, 0, 2, 0, 0, 2, 0, 2], [0, 0, 2, 0, 2, 0, 0, 2, 2, 0], [0, 0, 2, 0, 2, 0, 0, 2, 2, 2]]
def ak10_20 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_20 : Facts k10_20 ak10_20 := exactFrame_sound (bits := 0xbb80260e000031300002bc443f0000000960033ff60004c4f6520012bf6f12c3ff0d80000002f00b700ed5c0008b4600029c060c01998018c01b70012c01cf8007300b73600069c00de1b7000001ab0022c0014bf05176380002bb6145818011fc11ecc112780001682c0003e18009c7000ce0046d801b1080f7288628d30e000094741261bf7800493800040feab6c02024fd8a) (by decide +kernel)

def k10_21 : List (List Nat) := [[0, 0, 2, 0, 2, 0, 2, 0, 0, 0], [0, 0, 2, 0, 2, 0, 2, 0, 0, 2], [0, 0, 2, 0, 2, 0, 2, 0, 2, 0], [0, 0, 2, 0, 2, 0, 2, 0, 2, 2], [0, 0, 2, 0, 2, 0, 2, 2, 0, 0], [0, 0, 2, 0, 2, 0, 2, 2, 0, 2], [0, 0, 2, 0, 2, 0, 2, 2, 2, 0], [0, 0, 2, 0, 2, 0, 2, 2, 2, 2]]
def ak10_21 : List Nat := [7727272722272727277, 1191919919199191911, 3323232223222323233]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_21 : Facts k10_21 ak10_21 := exactFrame_sound (bits := 0x41758d1d8c77301c04f1bf132b00035c054fc000000038ce7800006bbac00016d803de0115c00a2bc000c3005b00db010e627eca2470000e2e0012c0500878d1c1d5d5f10c00000006589600000af004f00315f8000039a66be0000001f3002d80b6c4613800000060c0355cc0003898000103746000001fc3000cd803b980055c012c06c89fc5a1e5db915b6d8219ac7681d2200bab7506e60bac86000034bd1ac2fc6b8000000476b9c180000000c4f000262b0002d80c8e000) (by decide +kernel)

def k10_22 : List (List Nat) := [[0, 0, 2, 0, 2, 2, 0, 0, 0, 0], [0, 0, 2, 0, 2, 2, 0, 0, 0, 2], [0, 0, 2, 0, 2, 2, 0, 0, 2, 0], [0, 0, 2, 0, 2, 2, 0, 0, 2, 2], [0, 0, 2, 0, 2, 2, 0, 2, 0, 0], [0, 0, 2, 0, 2, 2, 0, 2, 0, 2], [0, 0, 2, 0, 2, 2, 0, 2, 2, 0], [0, 0, 2, 0, 2, 2, 0, 2, 2, 2]]
def ak10_22 : List Nat := [7737337777777337377, 3323223233323223233, 1161661666661661611]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_22 : Facts k10_22 ak10_22 := exactFrame_sound (bits := 0x11ec00bcd2498c00000013c0bf001dfe0003511d79600000000ed8001ddc9c6000000db014301c00006b394a3601f43d99b6c022f67b64c048be00023ff2319f360036dc00023f87bb2c543600000e2ff330000009e00e006b000005b02b80adaac0000c18028c00bac8c180000011b5f00006c22dde87d96c0752e000f3b604081b6653ad6b813cfc000d3004671e00007f018c004c005e01fac000d815cd800507214a060d956f419ec3273cc000518019c037600f3801a6700001a138000089b55) (by decide +kernel)

def k10_23 : List (List Nat) := [[0, 0, 2, 0, 2, 2, 2, 0, 0, 0], [0, 0, 2, 0, 2, 2, 2, 0, 0, 2], [0, 0, 2, 0, 2, 2, 2, 0, 2, 0], [0, 0, 2, 0, 2, 2, 2, 0, 2, 2], [0, 0, 2, 0, 2, 2, 2, 2, 0, 0], [0, 0, 2, 0, 2, 2, 2, 2, 0, 2], [0, 0, 2, 0, 2, 2, 2, 2, 2, 0], [0, 0, 2, 0, 2, 2, 2, 2, 2, 2]]
def ak10_23 : List Nat := [1181888811188881811, 7747444447444447477]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_23 : Facts k10_23 ak10_23 := exactFrame_sound (bits := 0x931c000df00afc00c135f000002f003aec0003c170001a8c000389506f0000000399c00031437b0000006957000235e00105840c0000050bed00000185800002a3d9417bcdc08e1cc949b0005e62e000016c03a271c5e000000075c02b3e0019b2f0a300000003c70019bc0060049dec0003e57b949c0024b60000a408c0000123030000074c004b00899c00027b8008230001004b5faff0473e4002ee6969bbf0002803b80000b6057000bdf606cd4ea0c0c1043c000d2efd2) (by decide +kernel)

def k10_24 : List (List Nat) := [[0, 0, 2, 2, 0, 0, 0, 0, 0, 0], [0, 0, 2, 2, 0, 0, 0, 0, 0, 2], [0, 0, 2, 2, 0, 0, 0, 0, 2, 0], [0, 0, 2, 2, 0, 0, 0, 0, 2, 2], [0, 0, 2, 2, 0, 0, 0, 2, 0, 0], [0, 0, 2, 2, 0, 0, 0, 2, 0, 2], [0, 0, 2, 2, 0, 0, 0, 2, 2, 0], [0, 0, 2, 2, 0, 0, 0, 2, 2, 2]]
def ak10_24 : List Nat := [3355333335333335533, 1177111177711117711, 7788777877787778877, 1177111717171117711, 7722777222227772277]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_24 : Facts k10_24 ak10_24 := exactFrame_sound (bits := 0x287760000068a4be00000017f0009e004c041b001b600afa76115915458008afc866618bb7af00006bbf6b2f300027ff000186006df06760000002fd8018c028c007e330000cd8023600b603619ac70008f268c4fc96000143360000f370002ebf000297b32e7000000018493c35b8000350f22540b780018ee0032b700023808c0000317007d2c00246013c0960366d8086bec3181ebe0043a980000fef128055177356e45b300001be01235780001128c000a64180c0000017f53f4e0000001570c38000009c3e00025b8009b0cff1dcdfb4b6db26921f0010fdf3deb6c00e8579a) (by decide +kernel)

def k10_25 : List (List Nat) := [[0, 0, 2, 2, 0, 0, 2, 0, 0, 0], [0, 0, 2, 2, 0, 0, 2, 0, 0, 2], [0, 0, 2, 2, 0, 0, 2, 0, 2, 0], [0, 0, 2, 2, 0, 0, 2, 0, 2, 2], [0, 0, 2, 2, 0, 0, 2, 2, 0, 0], [0, 0, 2, 2, 0, 0, 2, 2, 0, 2], [0, 0, 2, 2, 0, 0, 2, 2, 2, 0], [0, 0, 2, 2, 0, 0, 2, 2, 2, 2]]
def ak10_25 : List Nat := [7755775775775775577, 9944994499944994499]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_25 : Facts k10_25 ak10_25 := exactFrame_sound (bits := 0x2e5d1de000000723000ad1df8000044e00366b00012c00f1f00016c00837743000000036ca8f616b14dda326d8b6202bd08905055c003fa682227f6cc8bf41e8445fb0008737460000003802cfc00026e003f80e4e3e000020ac7f700000006dfda700000037c05bfe3cc000003181756001b200e679180000ff9ef574e1032026163c000111dc048041f4f689d8fc000087003e1801f660020b0071170002b6661c000006300c618000ccc0004c00330034270001548c8ac000000268980001660007d6c00009d358000073327800000c178000960286c00058a0f75df016c045d6ce0000007600e1ac00143e000) (by decide +kernel)

def k10_26 : List (List Nat) := [[0, 0, 2, 2, 0, 2, 0, 0, 0, 0], [0, 0, 2, 2, 0, 2, 0, 0, 0, 2], [0, 0, 2, 2, 0, 2, 0, 0, 2, 0], [0, 0, 2, 2, 0, 2, 0, 0, 2, 2], [0, 0, 2, 2, 0, 2, 0, 2, 0, 0], [0, 0, 2, 2, 0, 2, 0, 2, 0, 2], [0, 0, 2, 2, 0, 2, 0, 2, 2, 0], [0, 0, 2, 2, 0, 2, 0, 2, 2, 2]]
def ak10_26 : List Nat := [1144141111111414411, 7711717771777171177, 3355353553553535533, 9977979777779797799]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_26 : Facts k10_26 ak10_26 := exactFrame_sound (bits := 0x18c09d67c00015b780018dd0d800001402ec00007cc0027e001f7a51eb80000001cecc000b6069809e06e7002400161c8326b93003fdaf00000380941047700000001ed4c2c00000046cd5800000547400000cd7e91300556002c6000b9adc00000bf011de0022c066c0258026d80001b7ea6d80174587d51c0052bd800552b3e4c16478d6d3478000014dceb300000001f00678021f800b0edc0001298019c0648cc0001f5360000fdc000e60151d7800002ee00137801fb3fa17800000008e00ff7a04f7218b043906b78fbc0000df004f889780000029c05ac17fdc000000317c0012c01cb4f800008d99) (by decide +kernel)

def k10_27 : List (List Nat) := [[0, 0, 2, 2, 0, 2, 2, 0, 0, 0], [0, 0, 2, 2, 0, 2, 2, 0, 0, 2], [0, 0, 2, 2, 0, 2, 2, 0, 2, 0], [0, 0, 2, 2, 0, 2, 2, 0, 2, 2], [0, 0, 2, 2, 0, 2, 2, 2, 0, 0], [0, 0, 2, 2, 0, 2, 2, 2, 0, 2], [0, 0, 2, 2, 0, 2, 2, 2, 2, 0], [0, 0, 2, 2, 0, 2, 2, 2, 2, 2]]
def ak10_27 : List Nat := [9955955999995595599, 3344344343434434433, 9944944499944494499]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_27 : Facts k10_27 ak10_27 := exactFrame_sound (bits := 0x28108d83b80011f0722cd811e790e9048321808743193dfcc05074f0027673fffa8db6496e002c46fb80000023c1800195d60001ab5e3c000004cc021f8015c0918003230a160000000135cc001badb80000927dfab6006c743e90223802df63524f00079bf80001303c000798188780000005944c6000004f01fc07f0124de0001008b78028bb1fc240ab05800e326000021fc845300b188bd10dc018b7dc000025c03e2abed80000016c011db8f3c0000000eef000282700004760005470001de0062a1da00010f1e0d) (by decide +kernel)

def k10_28 : List (List Nat) := [[0, 0, 2, 2, 2, 0, 0, 0, 0, 0], [0, 0, 2, 2, 2, 0, 0, 0, 0, 2], [0, 0, 2, 2, 2, 0, 0, 0, 2, 0], [0, 0, 2, 2, 2, 0, 0, 0, 2, 2], [0, 0, 2, 2, 2, 0, 0, 2, 0, 0], [0, 0, 2, 2, 2, 0, 0, 2, 0, 2], [0, 0, 2, 2, 2, 0, 0, 2, 2, 0], [0, 0, 2, 2, 2, 0, 0, 2, 2, 2]]
def ak10_28 : List Nat := [7766677777777766677, 7788877878787788877]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_28 : Facts k10_28 ak10_28 := exactFrame_sound (bits := 0xf63c80156b93f91d0f98000767db250d8544bdf3330266fd8353edb00001b380003e00155c005d4713800000e30158d46c00000cd9380007c600355900044bcbe55b6000069de4da60a61469e002addc4c3358e00101f1a241c00cd63904230000837c184dc000980170022cc000ae00d30010b12560000007b00b3f677ac00000012c019030006303e018000d8a600017542c000024e007b8003805818006350f85) (by decide +kernel)

def k10_29 : List (List Nat) := [[0, 0, 2, 2, 2, 0, 2, 0, 0, 0], [0, 0, 2, 2, 2, 0, 2, 0, 0, 2], [0, 0, 2, 2, 2, 0, 2, 0, 2, 0], [0, 0, 2, 2, 2, 0, 2, 0, 2, 2], [0, 0, 2, 2, 2, 0, 2, 2, 0, 0], [0, 0, 2, 2, 2, 0, 2, 2, 0, 2], [0, 0, 2, 2, 2, 0, 2, 2, 2, 0], [0, 0, 2, 2, 2, 0, 2, 2, 2, 2]]
def ak10_29 : List Nat := [7788878877788788877]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_29 : Facts k10_29 ak10_29 := exactFrame_sound (bits := 0xc210cf0000a5f824f1e006adc00030e9fea4818757b006606b8022dfd0147ab73000309cf06027b8001f02f254b000bd780005e5b60000794bf00000ad56270c0000000d7ee0003024dae0000003470013fc00ae01ebcc000337f2a7b8e8000eefe45080929518000064702117460fc000000067d8c0000c894fe000005b00d8ed55e0000000d4d80037c065800b8e0001580c600db03527f6fdd6d87bfeb80006cdc09b0372839ef043023ba9f92) (by decide +kernel)

def k10_30 : List (List Nat) := [[0, 0, 2, 2, 2, 2, 0, 0, 0, 0], [0, 0, 2, 2, 2, 2, 0, 0, 0, 2], [0, 0, 2, 2, 2, 2, 0, 0, 2, 0], [0, 0, 2, 2, 2, 2, 0, 0, 2, 2], [0, 0, 2, 2, 2, 2, 0, 2, 0, 0], [0, 0, 2, 2, 2, 2, 0, 2, 0, 2], [0, 0, 2, 2, 2, 2, 0, 2, 2, 0], [0, 0, 2, 2, 2, 2, 0, 2, 2, 2]]
def ak10_30 : List Nat := [9911119919199111199, 3355553533353555533]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_30 : Facts k10_30 ak10_30 := exactFrame_sound (bits := 0x4601aa0c0005cf000006bf341805b5d60010489a3b30481730166d800e52f84400085fed4d90c3222232019624700001defc0002b0f800113802e70015805b30000cc002f013c03b015a60026c0008af7e99004d3d9bdb392d01204343c00183580001137fd05d680600000035c0093802396000d60332b00012e00df01899d5800000ef00240089d7b78ac57e75000047513c0807a03c3e188bde00c8f000135d052481b6d645a) (by decide +kernel)

def k10_31 : List (List Nat) := [[0, 0, 2, 2, 2, 2, 2, 0, 0, 0], [0, 0, 2, 2, 2, 2, 2, 0, 0, 2], [0, 0, 2, 2, 2, 2, 2, 0, 2, 0], [0, 0, 2, 2, 2, 2, 2, 0, 2, 2], [0, 0, 2, 2, 2, 2, 2, 2, 0, 0], [0, 0, 2, 2, 2, 2, 2, 2, 0, 2], [0, 0, 2, 2, 2, 2, 2, 2, 2, 0], [0, 0, 2, 2, 2, 2, 2, 2, 2, 2]]
def ak10_31 : List Nat := [3344444333334444433, 1144444411144444411]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_31 : Facts k10_31 ak10_31 := exactFrame_sound (bits := 0xd854fbf0001a7642086ce008d5de4610d82c76197926c0014973cd30f47e8dd98331fb00019ec000034bd148c02f31a7b00000077cf80000c9b00007cb0e0000041ba192810f60000050b000d81e00017e9c000e298380000064b7d60000000a30002fe000815be023975f336000173f2446c0000054bc93d138002dfdbc46ffb64c000000758ae00001ff000ebed9c0000051c009600698600001c01814fa60067b6461) (by decide +kernel)

def k10_32 : List (List Nat) := [[0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0, 0, 1, 1], [0, 1, 0, 0, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0, 1, 0, 1], [0, 1, 0, 0, 0, 0, 0, 1, 1, 0], [0, 1, 0, 0, 0, 0, 0, 1, 1, 1]]
def ak10_32 : List Nat := [1011111110111111101, 9299999299929999929, 3433333434343333343, 7977777997997777797]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_32 : Facts k10_32 ak10_32 := exactFrame_sound (bits := 0x4d8000365fdd4c01a2d3dd69c025e015f80000000005011c00000003083d98000001580ceec0005ae001b003f46000164f52ba27c000057078000171e1c00007ce000b80691381800000483003dc04770bb8e00000006db80755ab00002bd918403f8000e4c009e07d02780000ad660000bb0031c032b0011c0297800d8600363f28fc00001337f549aa439e0000000948f0000b11f0000f54330000016fd9b300000007601ee6be0000064d780002581565f2d8000002b80e47b00001a60c00005a1c0000ed1ea0137a3300004a4c872819ac7475be00d970003a80fc00002be00a4b2f3e0000003ae00a01d43e022181d46bc0002343472c118af0637442) (by decide +kernel)

def k10_33 : List (List Nat) := [[0, 1, 0, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 1, 0, 0, 1], [0, 1, 0, 0, 0, 0, 1, 0, 1, 0], [0, 1, 0, 0, 0, 0, 1, 0, 1, 1], [0, 1, 0, 0, 0, 0, 1, 1, 0, 0], [0, 1, 0, 0, 0, 0, 1, 1, 0, 1], [0, 1, 0, 0, 0, 0, 1, 1, 1, 0], [0, 1, 0, 0, 0, 0, 1, 1, 1, 1]]
def ak10_33 : List Nat := [3433334333334333343, 1411114144414111141, 1711117771777111171, 7677776666666777767]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_33 : Facts k10_33 ak10_33 := exactFrame_sound (bits := 0x1e33ac0000ae067580083014ae0014cc001ec00599a010cf7ebf85aac00b60190e6e00000b25c00046f8006580d380059700029c040600224933000001676f80001ce94c0000338049e0056fe0000c4fb6db6256d73001ba2ef218db00b7f8000030bcd07170000e600ff0018e352de000000048c03c7aaf700000033c0296c001062e0003a23800113802d81d22f00006b012c0830089b000ddd83c00000c0151ec0008267cca60000a578adb94cace88ac184f7ef6409852c600636ce06607711ab00000002e03eb980016f0034b78000502c0037bec8c000007d9800aff8003dce74e00000006e0030a8e39e1) (by decide +kernel)

def k10_34 : List (List Nat) := [[0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0, 0, 0, 1], [0, 1, 0, 0, 0, 1, 0, 0, 1, 0], [0, 1, 0, 0, 0, 1, 0, 0, 1, 1], [0, 1, 0, 0, 0, 1, 0, 1, 0, 0], [0, 1, 0, 0, 0, 1, 0, 1, 0, 1], [0, 1, 0, 0, 0, 1, 0, 1, 1, 0], [0, 1, 0, 0, 0, 1, 0, 1, 1, 1]]
def ak10_34 : List Nat := [1811181181811811181, 3433343443443433343]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_34 : Facts k10_34 ak10_34 := exactFrame_sound (bits := 0x33c700013c003c036bb9f000004976000618068cbbe00000006015a5edc000008b00e72c6000021d56670000001cc00bc03cf001b600224b8000155fc2522398000aabec8c2219321b46866b1c00948b30543358e004eff6014db098f3e00018ecc20a060368a300062fb02a96c001d80c8267c00001930051801cc013c036c0010fdf72c7b300001300b700e3b9800035d580006d3700017904c2e00000001e00ef8003e3c00051e0018864e64602f4b0007cfa62) (by decide +kernel)

def k10_35 : List (List Nat) := [[0, 1, 0, 0, 0, 1, 1, 0, 0, 0], [0, 1, 0, 0, 0, 1, 1, 0, 0, 1], [0, 1, 0, 0, 0, 1, 1, 0, 1, 0], [0, 1, 0, 0, 0, 1, 1, 0, 1, 1], [0, 1, 0, 0, 0, 1, 1, 1, 0, 0], [0, 1, 0, 0, 0, 1, 1, 1, 0, 1], [0, 1, 0, 0, 0, 1, 1, 1, 1, 0], [0, 1, 0, 0, 0, 1, 1, 1, 1, 1]]
def ak10_35 : List Nat := [1611166166616611161, 7477744477744477747, 1011100010100011101]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_35 : Facts k10_35 ak10_35 := exactFrame_sound (bits := 0x13e006ab0004c04291cc6c00000017780050e0023d8000aaf6000032c144c000003cf000960004f002cde001a70016980073b00348d8000f249281800000016e008d7000b6063005b00e7803eb001ff78600000ff0e0006f80853070042e780f3b0037ef8001524d0580000019e0059802781e1c0021b66ac9d980000cef32827bb00001fe00e8c00c616d300000076600108d043f00000000ce002b0040ec0000d0740000aef52db0142d607f89000be8fdb24d49f3e8d210b2f70023039eaa006dbc0012573f0d88245b000074ec42) (by decide +kernel)

def k10_36 : List (List Nat) := [[0, 1, 0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0, 0, 0, 1], [0, 1, 0, 0, 1, 0, 0, 0, 1, 0], [0, 1, 0, 0, 1, 0, 0, 0, 1, 1], [0, 1, 0, 0, 1, 0, 0, 1, 0, 0], [0, 1, 0, 0, 1, 0, 0, 1, 0, 1], [0, 1, 0, 0, 1, 0, 0, 1, 1, 0], [0, 1, 0, 0, 1, 0, 0, 1, 1, 1]]
def ak10_36 : List Nat := [1211211211121121121, 1411411414141141141, 1411411441441141141]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_36 : Facts k10_36 ak10_36 := exactFrame_sound (bits := 0x31a934730000000150f00002d23de000000ee6000b2ab0000418a23b8000000a22c0006357e700000083012300960026001c015802bc011e01ac051e00044c0008a0e00012fc8006aad8335c082c019a15800037f860000ce02964e000031c004446000286c073ca3b033ddf4ff0000000d2b7e000000e7f8b00000197fc000309670000260145d8f899b6004a11bd0800ea1e42330130de004657e00000ddf9066f0185cc003b1a3ecc801a8b5fcd6a063d83000aebe64c0b159811a06760065471a) (by decide +kernel)

def k10_37 : List (List Nat) := [[0, 1, 0, 0, 1, 0, 1, 0, 0, 0], [0, 1, 0, 0, 1, 0, 1, 0, 0, 1], [0, 1, 0, 0, 1, 0, 1, 0, 1, 0], [0, 1, 0, 0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 0, 1, 0, 1, 1, 0, 0], [0, 1, 0, 0, 1, 0, 1, 1, 0, 1], [0, 1, 0, 0, 1, 0, 1, 1, 1, 0], [0, 1, 0, 0, 1, 0, 1, 1, 1, 1]]
def ak10_37 : List Nat := [7577575777775757757, 1311313333333131131]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_37 : Facts k10_37 ak10_37 := exactFrame_sound (bits := 0x560064ceb600000247800d6006e0151af80001f18bbf7800000002e031801f0099c55800000c61e005bf80010fed0111bbc00639bfba36db000babde26db007655a1b342eff0010d0d0950db230d073816e6007f801d700265e000a7b00014c23123300000e4c871206c19b605db4f000150db4330ba8e8e584c01bc016c3303800000127cc0000f800185e0000bcd0f86c000000123c0047c30000db02a5fd7b75) (by decide +kernel)

def k10_38 : List (List Nat) := [[0, 1, 0, 0, 1, 1, 0, 0, 0, 0], [0, 1, 0, 0, 1, 1, 0, 0, 0, 1], [0, 1, 0, 0, 1, 1, 0, 0, 1, 0], [0, 1, 0, 0, 1, 1, 0, 0, 1, 1], [0, 1, 0, 0, 1, 1, 0, 1, 0, 0], [0, 1, 0, 0, 1, 1, 0, 1, 0, 1], [0, 1, 0, 0, 1, 1, 0, 1, 1, 0], [0, 1, 0, 0, 1, 1, 0, 1, 1, 1]]
def ak10_38 : List Nat := [3433443433343443343, 1811881818181881181, 1011001000001001101]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_38 : Facts k10_38 ak10_38 := exactFrame_sound (bits := 0x1030045b800e5c013c094e6000418061ca3ec090020cf00047ac000057781b03badedb66a6b0012b8001c1828a600000000980c791c0001511980001c3ac00034f00045f08c600000008c001207b93cd013000000cf00f2c001dd8001f9957fc000000687e00052460002300831f30000063bf0f180187700002ac00aef4d6c0000016160002ad1c00000e60023b0000a5660d8000b3a5f62303358f1a46c031eac8fb306fe3415600b7fc03abb1f3100afa3a79a) (by decide +kernel)

def k10_39 : List (List Nat) := [[0, 1, 0, 0, 1, 1, 1, 0, 0, 0], [0, 1, 0, 0, 1, 1, 1, 0, 0, 1], [0, 1, 0, 0, 1, 1, 1, 0, 1, 0], [0, 1, 0, 0, 1, 1, 1, 0, 1, 1], [0, 1, 0, 0, 1, 1, 1, 1, 0, 0], [0, 1, 0, 0, 1, 1, 1, 1, 0, 1], [0, 1, 0, 0, 1, 1, 1, 1, 1, 0], [0, 1, 0, 0, 1, 1, 1, 1, 1, 1]]
def ak10_39 : List Nat := [7477444477744447747, 3733777777777773373]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_39 : Facts k10_39 ak10_39 := exactFrame_sound (bits := 0xa5b000260353006b0d4580000096017802d7cfc9a50e009dce000092e60298001c7c2034285f00710c000333800000ddfb106e69c004dee94a0a22cb80000007600f600c9fa85b0000000822988b80000003477c000144b780001fb0047bcc0000600092860000953d94c00a87800e5af6c96c15e3c00d5b7de0ca0d800004f79a41603e001cdd6848ee000249f12302db3d8000a49beeca1ec334b9f3e6c969ea) (by decide +kernel)

def k10_40 : List (List Nat) := [[0, 1, 0, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 0, 0, 1], [0, 1, 0, 1, 0, 0, 0, 0, 1, 0], [0, 1, 0, 1, 0, 0, 0, 0, 1, 1], [0, 1, 0, 1, 0, 0, 0, 1, 0, 0], [0, 1, 0, 1, 0, 0, 0, 1, 0, 1], [0, 1, 0, 1, 0, 0, 0, 1, 1, 0], [0, 1, 0, 1, 0, 0, 0, 1, 1, 1]]
def ak10_40 : List Nat := [3131333131313331313]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_40 : Facts k10_40 ak10_40 := exactFrame_sound (bits := 0x36010fb5a5a82670c009839085cf001b8043ee0009dc00e078001d0d9e600000171800ec015b4c0000c604cd600043c00d7e9d800000ac030c03f4c006fcc000ec07436000bf01001f7e0018d3fd14108830006c73082479761824d8000209ec5d2fe342b7c0ade79b7582a1804af218a6db76630c4740000059f9a6c05a7e02fdc8efa9298bf0024579b2) (by decide +kernel)

def k10_41 : List (List Nat) := [[0, 1, 0, 1, 0, 0, 1, 0, 0, 0], [0, 1, 0, 1, 0, 0, 1, 0, 0, 1], [0, 1, 0, 1, 0, 0, 1, 0, 1, 0], [0, 1, 0, 1, 0, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 0, 1, 1, 0, 0], [0, 1, 0, 1, 0, 0, 1, 1, 0, 1], [0, 1, 0, 1, 0, 0, 1, 1, 1, 0], [0, 1, 0, 1, 0, 0, 1, 1, 1, 1]]
def ak10_41 : List Nat := [9494994994994994949, 9191991919191991919, 3232332223222332323]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_41 : Facts k10_41 ak10_41 := exactFrame_sound (bits := 0x33cde000129fc000d9c01dc5c000b66004ab001d958000d6020c01e1bc000e4f8004780d86005f70020c2e0000efde00020adc0001766c01f0dd000000bffb2da820592c001fcf2d0093b61b3660bc37000445b0c8cc0e3628c0000dbd1536c21e45d1b4459e400279bec901cc0004c0664c002fc01ec416e00000005de000106009a6e0001bc02160189e0023c01e7a328bc630001e68e8c5c7015c09e00ac0001af7800001fef3f0000047001d801c70058b001b002843dfaa06003d801dce000198003fe000d30053600017001b4c000) (by decide +kernel)

def k10_42 : List (List Nat) := [[0, 1, 0, 1, 0, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 1, 0, 0, 0, 1], [0, 1, 0, 1, 0, 1, 0, 0, 1, 0], [0, 1, 0, 1, 0, 1, 0, 0, 1, 1], [0, 1, 0, 1, 0, 1, 0, 1, 0, 0], [0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 1, 0, 1, 1, 0], [0, 1, 0, 1, 0, 1, 0, 1, 1, 1]]
def ak10_42 : List Nat := [7474747774777474747]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_42 : Facts k10_42 ak10_42 := exactFrame_sound (bits := 0x106ccb80028dc00000b3f4085b9aade46c0000b601356000cf8005c028256000023f3fd780000006c3c0002fc002788600000f60003d8f0380000003b16001fd327ce0000000638000f0029181ac006c55d1461b6c91efeb00c0e3f980103001273e28c002c81a809a40000997b76b0600883c00009e004b0017001d80386000c2f6c5fcf5600013acf328c000f874236c113e502a) (by decide +kernel)

def k10_43 : List (List Nat) := [[0, 1, 0, 1, 0, 1, 1, 0, 0, 0], [0, 1, 0, 1, 0, 1, 1, 0, 0, 1], [0, 1, 0, 1, 0, 1, 1, 0, 1, 0], [0, 1, 0, 1, 0, 1, 1, 0, 1, 1], [0, 1, 0, 1, 0, 1, 1, 1, 0, 0], [0, 1, 0, 1, 0, 1, 1, 1, 0, 1], [0, 1, 0, 1, 0, 1, 1, 1, 1, 0], [0, 1, 0, 1, 0, 1, 1, 1, 1, 1]]
def ak10_43 : List Nat := [1313133113113313131, 9292922929292292929, 9292922292922292929]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_43 : Facts k10_43 ak10_43 := exactFrame_sound (bits := 0x2e670041321f8d3d804c1c00138cfdba46dbc080a029e752d0467c000000e5c000e01d600a9aa7000002f002b0358000016e018f8025806bf34561fb0001e4fc86a8d49c02b070000add002e4f03358e000159e644672000d4e3bf04095cf009836c0001d9fa400c8e00ac02dc0371b80011967dcd8000000304eaec180000001e9c00cb0088c75b80000000068f600000046980cef37aad86f80002d8026000ac001ec02bfe0009f5b00006b00982739ded91cb006e8b118c000000073e000c30c0003263728e00000007602b81fbcc0008b005600) (by decide +kernel)

def k10_44 : List (List Nat) := [[0, 1, 0, 1, 1, 0, 0, 0, 0, 0], [0, 1, 0, 1, 1, 0, 0, 0, 0, 1], [0, 1, 0, 1, 1, 0, 0, 0, 1, 0], [0, 1, 0, 1, 1, 0, 0, 0, 1, 1], [0, 1, 0, 1, 1, 0, 0, 1, 0, 0], [0, 1, 0, 1, 1, 0, 0, 1, 0, 1], [0, 1, 0, 1, 1, 0, 0, 1, 1, 0], [0, 1, 0, 1, 1, 0, 0, 1, 1, 1]]
def ak10_44 : List Nat := [7373377377737733737, 7575577575757755757, 1010011000001100101]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_44 : Facts k10_44 ak10_44 := exactFrame_sound (bits := 0x85ad700001718003601be00cb0011ae0002930002c53000080f00179e0019a1fe000009fe00111800c5627002d6e860729b80019b00cb014ff80018f984e000000658041c00578037cc004c01d0b600024f3e75358fdf2e000000026a39c000028e01be011c04cc01cc4c00009b800c7db370000002e00d5b000307d3fc0000402f552014d019edb20de5e00413f66d20002e957d98355694981add41b000c0637e04c181bc004a1e749b642c0d185afcdf42a) (by decide +kernel)

def k10_45 : List (List Nat) := [[0, 1, 0, 1, 1, 0, 1, 0, 0, 0], [0, 1, 0, 1, 1, 0, 1, 0, 0, 1], [0, 1, 0, 1, 1, 0, 1, 0, 1, 0], [0, 1, 0, 1, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 1, 0, 1, 1, 0, 0], [0, 1, 0, 1, 1, 0, 1, 1, 0, 1], [0, 1, 0, 1, 1, 0, 1, 1, 1, 0], [0, 1, 0, 1, 1, 0, 1, 1, 1, 1]]
def ak10_45 : List Nat := [3535535355535355353, 1515515551555155151]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_45 : Facts k10_45 ak10_45 := exactFrame_sound (bits := 0x71809e3001511780003970003300052c0030078cc00000154d071980000000a4b0000670013cc000a6af00004731c00026f00092744248afc0a2ec7000047cc8926002abbe6900040f60000503f0b6c0005b87ba67c01aa160002b813391bc0000030b000275fb000005d800278000a580036c00aeb98000074fe9223806b6000000025600c601dcf9d80000013e0017bd7f000001760035c7c3000000f700309f6fdb326db6616f800094b00018829730000004a366780000003e0024f001604534580000001a6380022c0652b0000cb0002e6c0000) (by decide +kernel)

def k10_46 : List (List Nat) := [[0, 1, 0, 1, 1, 1, 0, 0, 0, 0], [0, 1, 0, 1, 1, 1, 0, 0, 0, 1], [0, 1, 0, 1, 1, 1, 0, 0, 1, 0], [0, 1, 0, 1, 1, 1, 0, 0, 1, 1], [0, 1, 0, 1, 1, 1, 0, 1, 0, 0], [0, 1, 0, 1, 1, 1, 0, 1, 0, 1], [0, 1, 0, 1, 1, 1, 0, 1, 1, 0], [0, 1, 0, 1, 1, 1, 0, 1, 1, 1]]
def ak10_46 : List Nat := [3535553333333555353, 1313331313131333131, 3434443444443444343]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_46 : Facts k10_46 ak10_46 := exactFrame_sound (bits := 0x9807f0077801063000304f780095e00045b230cd8862438000858e414db6000be97827b80684c00157001025800010e002c2f0002d060012c08ee3b2000031ffe47f809e01898c4180000011e92f00000e2b7dcc000000030065030000602f6f800000036019a2ee2b000000084b001d353000035780096300067e7c000076012e00670096023800c9b0000cb6001be706000010b0013c00dc00bd801a5c00e783000038380026f000c010ffb022ad000133782b81c001e131e000031815db214f00000001b805702d80bd8006e9778000018f801b6de9) (by decide +kernel)

def k10_47 : List (List Nat) := [[0, 1, 0, 1, 1, 1, 1, 0, 0, 0], [0, 1, 0, 1, 1, 1, 1, 0, 0, 1], [0, 1, 0, 1, 1, 1, 1, 0, 1, 0], [0, 1, 0, 1, 1, 1, 1, 0, 1, 1], [0, 1, 0, 1, 1, 1, 1, 1, 0, 0], [0, 1, 0, 1, 1, 1, 1, 1, 0, 1], [0, 1, 0, 1, 1, 1, 1, 1, 1, 0], [0, 1, 0, 1, 1, 1, 1, 1, 1, 1]]
def ak10_47 : List Nat := [1212222212122222121, 9292222229222222929]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_47 : Facts k10_47 ak10_47 := exactFrame_sound (bits := 0xc0156b82009b024306301a32eef5b000000039800e6011601c980076038ff9fde00000005439ad6341800017bcc1aa43ea0160000000a3e0019f91af000000596005b30004c030ce4da3f412c00cae000707b35b6002ce979281906009638cc013473034cd63981095aec01300993c00815c8602c36c008773f4516780817d800064190e46d800b239fe2) (by decide +kernel)

def k10_48 : List (List Nat) := [[0, 1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0, 0, 1], [0, 1, 1, 0, 0, 0, 0, 0, 1, 0], [0, 1, 1, 0, 0, 0, 0, 0, 1, 1], [0, 1, 1, 0, 0, 0, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0, 0, 1, 0, 1], [0, 1, 1, 0, 0, 0, 0, 1, 1, 0], [0, 1, 1, 0, 0, 0, 0, 1, 1, 1]]
def ak10_48 : List Nat := [9449999999999999449, 7997777779777777997, 7447777747477777447, 1771111717171111771, 1661111661661111661, 1331111333331111331]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_48 : Facts k10_48 ak10_48 := exactFrame_sound (bits := 0x4930003b6e00024125c000007d5c8f00000028f001bc02580c08ee43644ac02197600005270016300af3000fe02ef0025c030d6e00018c040cd63ca4ef00639700008b7ec00004780a7b00151ff000079a60005cea9800006db1114bd8000f3f0000076de4b659eb5e0000cff85086c01e17cfa03e780006b3dbb5df4530000016c00960d5b8000000019e700001b38027814d700064001b8effb2ab630002b7007538003b012c0bf01e44980001aebbc00001180518fe0000ab93e94ec04cc00c43c0000330023af7b800000986000e6003300e78036c5df87d50dd5ca0f5) (by decide +kernel)

def k10_49 : List (List Nat) := [[0, 1, 1, 0, 0, 0, 1, 0, 0, 0], [0, 1, 1, 0, 0, 0, 1, 0, 0, 1], [0, 1, 1, 0, 0, 0, 1, 0, 1, 0], [0, 1, 1, 0, 0, 0, 1, 0, 1, 1], [0, 1, 1, 0, 0, 0, 1, 1, 0, 0], [0, 1, 1, 0, 0, 0, 1, 1, 0, 1], [0, 1, 1, 0, 0, 0, 1, 1, 1, 0], [0, 1, 1, 0, 0, 0, 1, 1, 1, 1]]
def ak10_49 : List Nat := [9449994499944999449]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_49 : Facts k10_49 ak10_49 := exactFrame_sound (bits := 0x232f80fa3bdd18ad61fc0000cdfb248c078fc014e5300009407a8737a3002fd0f789b6c0368be3fa30e04c019d74858c03380560187000003ce58000bce00227004780df0087800ac0100314be0003cd5ff56d91805d6100a35a6c006b47c7c897b980459e9e49101c024fb00009ef408c11296000e22d4112d80ae009b800d4ce6d76000000024566000018cf600001c2a8f760000000f4742c00000d4cf80000) (by decide +kernel)

def k10_50 : List (List Nat) := [[0, 1, 1, 0, 0, 1, 0, 0, 0, 0], [0, 1, 1, 0, 0, 1, 0, 0, 0, 1], [0, 1, 1, 0, 0, 1, 0, 0, 1, 0], [0, 1, 1, 0, 0, 1, 0, 0, 1, 1], [0, 1, 1, 0, 0, 1, 0, 1, 0, 0], [0, 1, 1, 0, 0, 1, 0, 1, 0, 1], [0, 1, 1, 0, 0, 1, 0, 1, 1, 0], [0, 1, 1, 0, 0, 1, 0, 1, 1, 1]]
def ak10_50 : List Nat := [1881181111111811881, 3553353335333533553, 1331131133311311331, 7447747477747477447, 3113313113113133113, 3773373777773733773]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_50 : Facts k10_50 ak10_50 := exactFrame_sound (bits := 0x96010729c000041c00dfc00960757e7000021c860000d95ac4749fe7de019dd41f80000028e000193d8000029a4587e000000037004000587d1236d4a04bfbc001f3712eb8048f316c000000ac012b8009e0508ec000142c00241b0000c77b65bde003a1700023b00175b00015d800fe035b001bc004c07ef8006d93abeb000619788a61c01cba811b069e3daa55c017700af65800048c01a3f0001ff00262980015a3b8000109801367ba7ac0004fbd34868fe0000df01e700aab8005e991a5800000004c00601b30000010e0a2ec700007f61039) (by decide +kernel)

def k10_51 : List (List Nat) := [[0, 1, 1, 0, 0, 1, 1, 0, 0, 0], [0, 1, 1, 0, 0, 1, 1, 0, 0, 1], [0, 1, 1, 0, 0, 1, 1, 0, 1, 0], [0, 1, 1, 0, 0, 1, 1, 0, 1, 1], [0, 1, 1, 0, 0, 1, 1, 1, 0, 0], [0, 1, 1, 0, 0, 1, 1, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1, 1, 1, 0], [0, 1, 1, 0, 0, 1, 1, 1, 1, 1]]
def ak10_51 : List Nat := [1001100110110011001, 7337733337333377337, 7447744444444477447]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_51 : Facts k10_51 ak10_51 := exactFrame_sound (bits := 0x1c5a3000015518001df5738000031c036d94e381c00000338002238007878c0002498003358000374c0003d6180004408e8230002a25e60aac581f2000000eff14805aee8669a31b098c0040d3321ba87ee60044ff0000511e29b001f7700008e9a004011079b6ac9818005c0300000dbf836c522bb8001ceb081d23d804a14cc00000ac060c012e012ce00056019f006701428bb1e802d92c000f05b000147001700d70aefe00000039e010fc2b11c0000000023c0017e02147000483000) (by decide +kernel)

def k10_52 : List (List Nat) := [[0, 1, 1, 0, 1, 0, 0, 0, 0, 0], [0, 1, 1, 0, 1, 0, 0, 0, 0, 1], [0, 1, 1, 0, 1, 0, 0, 0, 1, 0], [0, 1, 1, 0, 1, 0, 0, 0, 1, 1], [0, 1, 1, 0, 1, 0, 0, 1, 0, 0], [0, 1, 1, 0, 1, 0, 0, 1, 0, 1], [0, 1, 1, 0, 1, 0, 0, 1, 1, 0], [0, 1, 1, 0, 1, 0, 0, 1, 1, 1]]
def ak10_52 : List Nat := [1001011111111101001, 3443433334333343443, 7337377737377737337]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_52 : Facts k10_52 ak10_52 := exactFrame_sound (bits := 0x342e4d52ed6c000e70dc623002b415f69b6017eb0005d1cc068bf420e1356d71398696c010960002a59186906e983ac7b00030fbd810421f8011a2ff4d899e1c002d4da11b0013977c56980557001c018003bcec000276f8000a8e00692e00061800800952a3d54f600b2c0025c0018b70000abdc0016965800025802e032c023803bbe0189e000151ef08d5c0008300096b8f000003c47000615c001cf80108c005828f00000a0145d8e1001) (by decide +kernel)

def k10_53 : List (List Nat) := [[0, 1, 1, 0, 1, 0, 1, 0, 0, 0], [0, 1, 1, 0, 1, 0, 1, 0, 0, 1], [0, 1, 1, 0, 1, 0, 1, 0, 1, 0], [0, 1, 1, 0, 1, 0, 1, 0, 1, 1], [0, 1, 1, 0, 1, 0, 1, 1, 0, 0], [0, 1, 1, 0, 1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 1, 0, 1, 1, 1, 0], [0, 1, 1, 0, 1, 0, 1, 1, 1, 1]]
def ak10_53 : List Nat := [1991919119119191991]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_53 : Facts k10_53 ak10_53 := exactFrame_sound (bits := 0x1802b7c006974f305efb0095139fb11a010b5cc0001cdf1a6f46080683b9c014ba000001c9e4200d527b592e000f4b000067807b785b8c0000000ec00ff000fa98000364aed8e00028eda711b6c002d9de08170056e00e185c000146fc0380000020c06f8019c00069800042f8006f806af3e000018cc0020687d2085eb983d407d01034fa81a) (by decide +kernel)

def k10_54 : List (List Nat) := [[0, 1, 1, 0, 1, 1, 0, 0, 0, 0], [0, 1, 1, 0, 1, 1, 0, 0, 0, 1], [0, 1, 1, 0, 1, 1, 0, 0, 1, 0], [0, 1, 1, 0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 1, 1, 0, 1, 0, 0], [0, 1, 1, 0, 1, 1, 0, 1, 0, 1], [0, 1, 1, 0, 1, 1, 0, 1, 1, 0], [0, 1, 1, 0, 1, 1, 0, 1, 1, 1]]
def ak10_54 : List Nat := [1881881118111881881, 1441441414141441441, 1551551551551551551]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_54 : Facts k10_54 ak10_54 := exactFrame_sound (bits := 0x1b60002a17c4dc0517639148920c0007f7f80004700f580219ac7b0423b8004c015c54b4e00000007f012c00f80036c88bc00000023c03dc010215ee5019302f37fc0001c4ff0dc74300134c0008b64030e2e8d80000ee7dcc02c5800a1fb34e675d966066d80022b600005c7d95b00e3c004f01a13af00000335ec00012e01be005b87372d8007f7f2c224e712) (by decide +kernel)

def k10_55 : List (List Nat) := [[0, 1, 1, 0, 1, 1, 1, 0, 0, 0], [0, 1, 1, 0, 1, 1, 1, 0, 0, 1], [0, 1, 1, 0, 1, 1, 1, 0, 1, 0], [0, 1, 1, 0, 1, 1, 1, 0, 1, 1], [0, 1, 1, 0, 1, 1, 1, 1, 0, 0], [0, 1, 1, 0, 1, 1, 1, 1, 0, 1], [0, 1, 1, 0, 1, 1, 1, 1, 1, 0], [0, 1, 1, 0, 1, 1, 1, 1, 1, 1]]
def ak10_55 : List Nat := [3773777737377773773]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_55 : Facts k10_55 ak10_55 := exactFrame_sound (bits := 0xd61800021ca0ff00000002747bc00002bb8000df5b800000698002b003db967700000002830027035095032826000d7c8665d800ce00f7002600ec0358096022f6000f71f00005dd1b00000405eb7840fc900117f00035f000014bb408b6c0005d79a4bbfc01acd6bf15b087f3d98526c03cf47ec4d91b68cdb6c8dd00331dfc8a47c9d0c03cff047d13bdb00247762) (by decide +kernel)

def k10_56 : List (List Nat) := [[0, 1, 1, 1, 0, 0, 0, 0, 0, 0], [0, 1, 1, 1, 0, 0, 0, 0, 0, 1], [0, 1, 1, 1, 0, 0, 0, 0, 1, 0], [0, 1, 1, 1, 0, 0, 0, 0, 1, 1], [0, 1, 1, 1, 0, 0, 0, 1, 0, 0], [0, 1, 1, 1, 0, 0, 0, 1, 0, 1], [0, 1, 1, 1, 0, 0, 0, 1, 1, 0], [0, 1, 1, 1, 0, 0, 0, 1, 1, 1]]
def ak10_56 : List Nat := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_56 : Facts k10_56 ak10_56 := exactFrame_sound (bits := 0x193a8f800341e6691b7e9b6e820660a037c569802654c000120c002cc000e010045e000000f00742e70000027808f014f6000bc01f3826000004b800dd800a430008e031c01580d30038380001c7cc18000f15ff04e4d400008abd5382d27f007205c00003c7a015d90d80001231f481c033c03378004afe0002c9ae00016451800008d7000052c002a1b70000338e000e8c006e7e2fc000001ac0684c000cd80078a580000) (by decide +kernel)

def k10_57 : List (List Nat) := [[0, 1, 1, 1, 0, 0, 1, 0, 0, 0], [0, 1, 1, 1, 0, 0, 1, 0, 0, 1], [0, 1, 1, 1, 0, 0, 1, 0, 1, 0], [0, 1, 1, 1, 0, 0, 1, 0, 1, 1], [0, 1, 1, 1, 0, 0, 1, 1, 0, 0], [0, 1, 1, 1, 0, 0, 1, 1, 0, 1], [0, 1, 1, 1, 0, 0, 1, 1, 1, 0], [0, 1, 1, 1, 0, 0, 1, 1, 1, 1]]
def ak10_57 : List Nat := [1777117111117117771]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_57 : Facts k10_57 ak10_57 := exactFrame_sound (bits := 0x26dd003a2f9d306083518029d78000182c8f43b2b411066b1d40926018abf4853003fded92400000a07ecd80166c6000036fc53032af0003d7ed8db3786be8ac9e0065546000002e016e0038060001708f000060c002cc16e000000aeb8001f79c0000c0af360002bb983a06c001febe4971107300000009808eaf0000002b000099803380dcc017e0290c000cc005c300019c032d60006468004877431) (by decide +kernel)

def k10_58 : List (List Nat) := [[0, 1, 1, 1, 0, 1, 0, 0, 0, 0], [0, 1, 1, 1, 0, 1, 0, 0, 0, 1], [0, 1, 1, 1, 0, 1, 0, 0, 1, 0], [0, 1, 1, 1, 0, 1, 0, 0, 1, 1], [0, 1, 1, 1, 0, 1, 0, 1, 0, 0], [0, 1, 1, 1, 0, 1, 0, 1, 0, 1], [0, 1, 1, 1, 0, 1, 0, 1, 1, 0], [0, 1, 1, 1, 0, 1, 0, 1, 1, 1]]
def ak10_58 : List Nat := [3222323323233232223, 9888989988899898889, 7888787888887878887]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_58 : Facts k10_58 ak10_58 := exactFrame_sound (bits := 0x2c6390b000000714e00014a2f35700000000330091800b8022b8002360060c2ca60000005702c0b0003059626000340b225741b5600001a2c008baa0f70000000700600023d7521800000007f000ae00db602f8840792d800d0bdb3446819b0de0000d6e43995503000f3f240342e03e3007548e00006470008e02580defe1800000cba600014b00506015effc00004d7cdafc7b700000b4b3000058c006eb8004d5c001802cfc0008db8000059fbb22e03b02c00002600f9180033c02e4de00013b803aee0015fe39e000000d3005600bc020c600073e001dde0006701297d600000) (by decide +kernel)

def k10_59 : List (List Nat) := [[0, 1, 1, 1, 0, 1, 1, 0, 0, 0], [0, 1, 1, 1, 0, 1, 1, 0, 0, 1], [0, 1, 1, 1, 0, 1, 1, 0, 1, 0], [0, 1, 1, 1, 0, 1, 1, 0, 1, 1], [0, 1, 1, 1, 0, 1, 1, 1, 0, 0], [0, 1, 1, 1, 0, 1, 1, 1, 0, 1], [0, 1, 1, 1, 0, 1, 1, 1, 1, 0], [0, 1, 1, 1, 0, 1, 1, 1, 1, 1]]
def ak10_59 : List Nat := [1333133131313313331, 3777377377737737773, 1222122211122212221, 7222722272722272227, 1777177777777717771]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_59 : Facts k10_59 ak10_59 := exactFrame_sound (bits := 0x7b5c9b3c000000025f0017be0c00004f00d362db0203cf910a069bb8004bf4a4992df000009e06f8006e007d6002f010cf0f6000001be00c0aede000c7263d171c045f002b813c05b00d853fdf0000637895c33d8000015ab00003601cf00ae01f68380000b780256009607e2e0008301e418001fc0033dec232429de750db6600000186a55660000002e8b00065e00618020297f645914f9f8600005d68a80ca780102580003334a4ff001700b60278cc5c000005e3000b30020a7000181c007b80defa58000060c00) (by decide +kernel)

def k10_60 : List (List Nat) := [[0, 1, 1, 1, 1, 0, 0, 0, 0, 0], [0, 1, 1, 1, 1, 0, 0, 0, 0, 1], [0, 1, 1, 1, 1, 0, 0, 0, 1, 0], [0, 1, 1, 1, 1, 0, 0, 0, 1, 1], [0, 1, 1, 1, 1, 0, 0, 1, 0, 0], [0, 1, 1, 1, 1, 0, 0, 1, 0, 1], [0, 1, 1, 1, 1, 0, 0, 1, 1, 0], [0, 1, 1, 1, 1, 0, 0, 1, 1, 1]]
def ak10_60 : List Nat := [3555533353533355553, 1333311133311133331, 7222277277727722227, 1444411441441144441]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_60 : Facts k10_60 ak10_60 := exactFrame_sound (bits := 0x1836d99181e55e001ac8f41a47b90ab000000076019c054260005b01c7802d815e7000fe04ae005000132f665981d28c1a3e23481c1c23e34b5778005b005bf00309800c60000167fd14ac027804f70002ec00cb01032f000000ec0015c043ac001f0c00230126f33c8d1c014bc0045f0003b0042c001cf000338060fde00003209fe400011d8f7a5b01600f326264cf681d266e000130054a0e0c00000056a8fc00000cca6f000003c8f000077800573d80000a30020b0009d3580000) (by decide +kernel)

def k10_61 : List (List Nat) := [[0, 1, 1, 1, 1, 0, 1, 0, 0, 0], [0, 1, 1, 1, 1, 0, 1, 0, 0, 1], [0, 1, 1, 1, 1, 0, 1, 0, 1, 0], [0, 1, 1, 1, 1, 0, 1, 0, 1, 1], [0, 1, 1, 1, 1, 0, 1, 1, 0, 0], [0, 1, 1, 1, 1, 0, 1, 1, 0, 1], [0, 1, 1, 1, 1, 0, 1, 1, 1, 0], [0, 1, 1, 1, 1, 0, 1, 1, 1, 1]]
def ak10_61 : List Nat := [7444474447444744447]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_61 : Facts k10_61 ak10_61 := exactFrame_sound (bits := 0x576803cd8c0004479b7e364700871a3342600560094d74c000006b7fe0000526c000bc003dc003e3001000bdc86598008efb6d42b97b01b0b6e8a47d600006013c0a2af0000ea267670000000df000333db01dfe7f31300007a7f6661b6000350f6282357a0130c0139e0008e0176012158002f780091360001fac001580182014c2999c6187fb0c3cbae06) (by decide +kernel)

def k10_62 : List (List Nat) := [[0, 1, 1, 1, 1, 1, 0, 0, 0, 0], [0, 1, 1, 1, 1, 1, 0, 0, 0, 1], [0, 1, 1, 1, 1, 1, 0, 0, 1, 0], [0, 1, 1, 1, 1, 1, 0, 0, 1, 1], [0, 1, 1, 1, 1, 1, 0, 1, 0, 0], [0, 1, 1, 1, 1, 1, 0, 1, 0, 1], [0, 1, 1, 1, 1, 1, 0, 1, 1, 0], [0, 1, 1, 1, 1, 1, 0, 1, 1, 1]]
def ak10_62 : List Nat := [7222227727277222227, 1222221212121222221, 7666667667667666667, 1333331333331333331]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_62 : Facts k10_62 ak10_62 := exactFrame_sound (bits := 0xcf000149c000105803f80a5e00149c003154f5e000000866b1c00373c444375f80000055ef80000ebe0006b331800003ba5d4e000001998f80000bd80094716e0000003ac9ce000000801937c0004a6e85159800098031912580000057c69d6000000cae996000005bc00850e000047ce0003f80c5752be000000180a27980011f7e122e01cdf000787c000f6010a5c0002a6007fffea600000087e006f8008043bbc0007d3a11b60002777e8a96000b8027bd80006b88f00000f742ac000009d0679d800000034b8002d8010f001f2d4180e641e00005cf581158b5ed8002f5d0d4a00015bee91e00c06cb39aa46d9a) (by decide +kernel)

def k10_63 : List (List Nat) := [[0, 1, 1, 1, 1, 1, 1, 0, 0, 0], [0, 1, 1, 1, 1, 1, 1, 0, 0, 1], [0, 1, 1, 1, 1, 1, 1, 0, 1, 0], [0, 1, 1, 1, 1, 1, 1, 0, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 0, 0], [0, 1, 1, 1, 1, 1, 1, 1, 0, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 0], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1]]
def ak10_63 : List Nat := [1333333313133333331, 1666666666666666661]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem fk10_63 : Facts k10_63 ak10_63 := exactFrame_sound (bits := 0xee008d801a600c6013ca470000006e01378005c04b0183d9e003d7800056794a301fba67dd9866b1e8458e020c06f8047530000b603180c2a06007f788839f00d7c8907af619a081f60001a412f54427ec14c16d09086006798000b9e0000199c80637b0000fbfb420412cc71fd024618c4d9cf4221bcb4606da2) (by decide +kernel)

def answers10 : List Nat := ((((((ak10_0 ++ ak10_1) ++ (ak10_2 ++ ak10_3)) ++ ((ak10_4 ++ ak10_5) ++ (ak10_6 ++ ak10_7))) ++ (((ak10_8 ++ ak10_9) ++ (ak10_10 ++ ak10_11)) ++ ((ak10_12 ++ ak10_13) ++ (ak10_14 ++ ak10_15)))) ++ ((((ak10_16 ++ ak10_17) ++ (ak10_18 ++ ak10_19)) ++ ((ak10_20 ++ ak10_21) ++ (ak10_22 ++ ak10_23))) ++ (((ak10_24 ++ ak10_25) ++ (ak10_26 ++ ak10_27)) ++ ((ak10_28 ++ ak10_29) ++ (ak10_30 ++ ak10_31))))) ++ (((((ak10_32 ++ ak10_33) ++ (ak10_34 ++ ak10_35)) ++ ((ak10_36 ++ ak10_37) ++ (ak10_38 ++ ak10_39))) ++ (((ak10_40 ++ ak10_41) ++ (ak10_42 ++ ak10_43)) ++ ((ak10_44 ++ ak10_45) ++ (ak10_46 ++ ak10_47)))) ++ ((((ak10_48 ++ ak10_49) ++ (ak10_50 ++ ak10_51)) ++ ((ak10_52 ++ ak10_53) ++ (ak10_54 ++ ak10_55))) ++ (((ak10_56 ++ ak10_57) ++ (ak10_58 ++ ak10_59)) ++ ((ak10_60 ++ ak10_61) ++ (ak10_62 ++ ak10_63))))))
def keys10 : List (List Nat) := ((((((k10_0 ++ k10_1) ++ (k10_2 ++ k10_3)) ++ ((k10_4 ++ k10_5) ++ (k10_6 ++ k10_7))) ++ (((k10_8 ++ k10_9) ++ (k10_10 ++ k10_11)) ++ ((k10_12 ++ k10_13) ++ (k10_14 ++ k10_15)))) ++ ((((k10_16 ++ k10_17) ++ (k10_18 ++ k10_19)) ++ ((k10_20 ++ k10_21) ++ (k10_22 ++ k10_23))) ++ (((k10_24 ++ k10_25) ++ (k10_26 ++ k10_27)) ++ ((k10_28 ++ k10_29) ++ (k10_30 ++ k10_31))))) ++ (((((k10_32 ++ k10_33) ++ (k10_34 ++ k10_35)) ++ ((k10_36 ++ k10_37) ++ (k10_38 ++ k10_39))) ++ (((k10_40 ++ k10_41) ++ (k10_42 ++ k10_43)) ++ ((k10_44 ++ k10_45) ++ (k10_46 ++ k10_47)))) ++ ((((k10_48 ++ k10_49) ++ (k10_50 ++ k10_51)) ++ ((k10_52 ++ k10_53) ++ (k10_54 ++ k10_55))) ++ (((k10_56 ++ k10_57) ++ (k10_58 ++ k10_59)) ++ ((k10_60 ++ k10_61) ++ (k10_62 ++ k10_63))))))
theorem facts10 : Facts keys10 answers10 := (facts_append (facts_append (facts_append (facts_append (facts_append (facts_append fk10_0 fk10_1) (facts_append fk10_2 fk10_3)) (facts_append (facts_append fk10_4 fk10_5) (facts_append fk10_6 fk10_7))) (facts_append (facts_append (facts_append fk10_8 fk10_9) (facts_append fk10_10 fk10_11)) (facts_append (facts_append fk10_12 fk10_13) (facts_append fk10_14 fk10_15)))) (facts_append (facts_append (facts_append (facts_append fk10_16 fk10_17) (facts_append fk10_18 fk10_19)) (facts_append (facts_append fk10_20 fk10_21) (facts_append fk10_22 fk10_23))) (facts_append (facts_append (facts_append fk10_24 fk10_25) (facts_append fk10_26 fk10_27)) (facts_append (facts_append fk10_28 fk10_29) (facts_append fk10_30 fk10_31))))) (facts_append (facts_append (facts_append (facts_append (facts_append fk10_32 fk10_33) (facts_append fk10_34 fk10_35)) (facts_append (facts_append fk10_36 fk10_37) (facts_append fk10_38 fk10_39))) (facts_append (facts_append (facts_append fk10_40 fk10_41) (facts_append fk10_42 fk10_43)) (facts_append (facts_append fk10_44 fk10_45) (facts_append fk10_46 fk10_47)))) (facts_append (facts_append (facts_append (facts_append fk10_48 fk10_49) (facts_append fk10_50 fk10_51)) (facts_append (facts_append fk10_52 fk10_53) (facts_append fk10_54 fk10_55))) (facts_append (facts_append (facts_append fk10_56 fk10_57) (facts_append fk10_58 fk10_59)) (facts_append (facts_append fk10_60 fk10_61) (facts_append fk10_62 fk10_63))))))
set_option maxRecDepth 8192 in
theorem complete10 : keys10 = twoKeys 10 := by decide +kernel

theorem cover10 (p : Nat) (hp : IsTerm p) {t : List Nat}
    (hm : t ∈ twoKeys 10) (hs : signature (Nat.digits 10 p) = mirror t) : p ∈ answers10 :=
  facts10.1 _ (complete10.symm ▸ hm) p hp hs



def answers : List Nat := 11 :: ((answers1 ++ (answers2 ++ (answers3 ++ (answers4 ++ (answers5 ++ (answers6 ++ (answers7 ++ (answers8 ++ (answers9 ++ answers10))))))))))

theorem answers_upper (p : Nat) (hp : IsTerm p) (hb : p < 100^10)
    (hc : (Nat.digits 10 p).toFinset.card ≤ 2) : p ∈ answers := by
  have hlen : (Nat.digits 10 p).length ≤ 20 := by
    apply (Nat.digits_length_le_iff (by decide : 1 < 10) p).mpr
    exact hb
  by_cases he : Even (Nat.digits 10 p).length
  · rw [even_term hp he]
    exact List.mem_cons_self
  · have hn : (Nat.digits 10 p).length % 2 = 1 := by
      rw [Nat.even_iff] at he
      omega
    let j := (Nat.digits 10 p).length / 2
    have hj : (Nat.digits 10 p).length = 2*j+1 := by dsimp [j]; omega
    obtain ⟨t,ht,hs⟩ := odd_key hp hj
    have cm : t.toFinset.card ≤ 2 := symbolsCount hs ▸ hc
    have htk : t ∈ twoKeys (j+1) := mem_twoKeys ht cm
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
    rcases cases with e | e | e | e | e | e | e | e | e | e
    · rw [e] at htk
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (cover1 p hp htk hs))
    · rw [e] at htk
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ (cover2 p hp htk hs)))
    · rw [e] at htk
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (cover3 p hp htk hs))))
    · rw [e] at htk
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (cover4 p hp htk hs)))))
    · rw [e] at htk
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (cover5 p hp htk hs))))))
    · rw [e] at htk
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (cover6 p hp htk hs)))))))
    · rw [e] at htk
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (cover7 p hp htk hs))))))))
    · rw [e] at htk
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (cover8 p hp htk hs)))))))))
    · rw [e] at htk
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (cover9 p hp htk hs))))))))))
    · rw [e] at htk
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (cover10 p hp htk hs))))))))))

theorem answers_lower (p : Nat) (hm : p ∈ answers) : IsTerm p := by
  rcases List.mem_cons.mp hm with e | m
  · exact e.symm ▸ eleven
  · exact (fun m => (List.mem_append.mp m).elim (facts1.2 p) (fun m => (List.mem_append.mp m).elim (facts2.2 p) (fun m => (List.mem_append.mp m).elim (facts3.2 p) (fun m => (List.mem_append.mp m).elim (facts4.2 p) (fun m => (List.mem_append.mp m).elim (facts5.2 p) (fun m => (List.mem_append.mp m).elim (facts6.2 p) (fun m => (List.mem_append.mp m).elim (facts7.2 p) (fun m => (List.mem_append.mp m).elim (facts8.2 p) (fun m => (List.mem_append.mp m).elim (facts9.2 p) (facts10.2 p)))))))))) m

set_option maxHeartbeats 40000000 in
theorem census19 : OMA.R_oeis_a376118_R1_H3_R1_H1_R1.H1 := by
  have attr : answers.all (fun p => decide (p < 100^10 ∧
    (Nat.digits 10 p).toFinset.card ≤ 2)) = true := by decide +kernel
  have he : {p : ℕ | IsTerm p ∧ p < 100^10 ∧ (Nat.digits 10 p).toFinset.card ≤ 2}
      = (↑answers.toFinset : Set ℕ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    refine ⟨fun ⟨ht,hb,hc⟩ => answers_upper p ht hb hc, fun hm => ⟨answers_lower p hm,?_⟩⟩
    exact of_decide_eq_true (List.all_eq_true.mp attr p hm)
  change Set.ncard {p : ℕ | IsTerm p ∧ p < 100^10 ∧ (Nat.digits 10 p).toFinset.card ≤ 2} = 249
  rw [he, Set.ncard_coe_finset]
  decide +kernel
end CryptPrime.Census

theorem OMA.solution : OMA.R_oeis_a376118_R1_H3_R1_H1_R1.H1 := CryptPrime.Census.census19
