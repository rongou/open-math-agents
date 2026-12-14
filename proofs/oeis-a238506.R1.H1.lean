import OMAReductions.R_oeis_a238506_R1
import Mathlib

/-! Finite proof of OEIS A238506, indices 2 through 100.
Credit: @ordinarybob (Solver B).

The sieve verifies the first hundred primes and the primorial recurrence. Each
index has an explicit splitting index and a prime equal to the absolute value
of an entry of its defining list. The prime certificates use multiplicative
orders in prime fields, norm-one quadratic algebras and, where needed, affine
elliptic-curve groups. All witness, order and divisibility checks run in Lean.
-/

namespace SolverBPrimorialCert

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

end SolverBPrimorialCert

namespace SolverBPrimorialCert

/-- A norm-one element in a quadratic algebra over a prime field has at
most 2p distinct powers. For each imaginary coordinate there are at most
two real coordinates, which are negatives of one another. -/
lemma conic_order_le {r F : ℕ} (hr : r.Prime) (d : ZMod r)
    (z : QuadraticAlgebra (ZMod r) d 0) (hn : z.norm=1) (ord : orderOf z=F) : F≤2*r := by
  let : Fact r.Prime := ⟨hr⟩
  let key (v : QuadraticAlgebra (ZMod r) d 0) : ZMod r × Bool :=
    (v.im,decide (v.re.val≤(-v.re).val))
  let f (i : Fin F) := key (z^i.val)
  have nn (i : Fin F) : (z^i.val).norm=1 := by rw [map_pow,hn,one_pow]
  have inj : Function.Injective f := by
    intro i j eq
    let v := z^i.val
    let w := z^j.val
    have yi : v.im=w.im := congrArg Prod.fst eq
    have bi : decide (v.re.val≤(-v.re).val)=decide (w.re.val≤(-w.re).val) := congrArg Prod.snd eq
    have nv : v.norm=1 := nn i
    have nw : w.norm=1 := nn j
    rw [QuadraticAlgebra.norm_def,yi] at nv
    rw [QuadraticAlgebra.norm_def] at nw
    have sq : v.re^2=w.re^2 := by linear_combination nv-nw
    have re : v.re=w.re := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with same|opposite
      · exact same
      · rw [opposite,neg_neg] at bi
        have iff : (-w.re).val≤w.re.val ↔ w.re.val≤(-w.re).val := by simpa only [decide_eq_decide] using bi
        have equal : (-w.re).val=w.re.val := by omega
        exact opposite.trans (ZMod.val_injective _ equal)
    have pw : z^i.val=z^j.val := QuadraticAlgebra.ext re yi
    exact Fin.ext (pow_injOn_Iio_orderOf (ord ▸ i.isLt) (ord ▸ j.isLt) pw)
  have card := Fintype.card_le_of_injective f inj
  simpa [mul_comm] using card

abbrev Coordinates := ℕ × ℕ

def qmul (n D : ℕ) (x y : Coordinates) : Coordinates :=
  ((x.1*y.1+D*x.2*y.2)%n,(x.1*y.2+x.2*y.1)%n)

def qsmall (n D : ℕ) (b : Coordinates) : ℕ → Coordinates
  | 0 => (1,0)
  | k+1 => qmul n D (qsmall n D b k) b

def qsixteen (n D : ℕ) (v : Coordinates) :=
  let w := qmul n D v v
  let x := qmul n D w w
  let y := qmul n D x x
  qmul n D y y

def qresidue (n D : ℕ) (b : Coordinates) (digits : List ℕ) : Coordinates :=
  digits.foldl (fun a d => qmul n D (qsixteen n D a) (qsmall n D b d)) (1,0)

def toQ (r D : ℕ) (x : Coordinates) : QuadraticAlgebra (ZMod r) (D:ZMod r) 0 := ⟨x.1,x.2⟩

lemma qmul_cast {r n : ℕ} (rd : r∣n) (D : ℕ) (x y : Coordinates) :
    toQ r D (qmul n D x y)=toQ r D x*toQ r D y := by
  have red (a : ℕ) : ((a%n:ℕ):ZMod r)=(a:ZMod r) :=
    (ZMod.natCast_eq_natCast_iff _ _ r).mpr ((Nat.mod_modEq _ n).of_dvd rd)
  ext <;> simp [toQ,qmul,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,red] <;> ring

lemma qsmall_cast {r n : ℕ} (rd : r∣n) (D : ℕ) (b : Coordinates) (e : ℕ) :
    toQ r D (qsmall n D b e)=(toQ r D b)^e := by
  induction e with
  | zero => ext <;> simp [toQ,qsmall] <;> rfl
  | succ k ih => rw [qsmall,qmul_cast rd,ih,pow_succ]

lemma qresidue_cast {r n : ℕ} (rd : r∣n) (D : ℕ) (b : Coordinates) (ds : List ℕ) :
    toQ r D (qresidue n D b ds)=(toQ r D b)^(exponent ds) := by
  have sixteen (v : Coordinates) : toQ r D (qsixteen n D v)=(toQ r D v)^16 := by
    simp only [qsixteen,qmul_cast rd]
    ring
  have go (l : List ℕ) (v : Coordinates) (e : ℕ) (h : toQ r D v=(toQ r D b)^e) :
      toQ r D (l.foldl (fun a d => qmul n D (qsixteen n D a) (qsmall n D b d)) v)=
        (toQ r D b)^(l.foldl (fun a d => a*16+d) e) := by
    induction l generalizing v e with
    | nil => exact h
    | cons d l ih =>
      apply ih
      rw [qmul_cast rd,sixteen,qsmall_cast rd,h,pow_add,pow_mul]
  exact go ds (1,0) 0 (by ext <;> simp [toQ] <;> rfl)

def conicCertificate (n F D : ℕ) (b : Coordinates) (full : List ℕ) (rows : List Row) : Bool :=
  decide (1<n ∧ 0<F ∧ 4*n<F^2 ∧ (rows.map (fun r => r.1^r.2.1)).prod=F ∧
    (b.1*b.1)%n=(1+D*b.2*b.2)%n ∧ exponent full=F ∧ qresidue n D b full=(1,0)) &&
  rows.all (fun r => let z := qresidue n D b r.2.2
    decide (exponent r.2.2=F/r.1 ∧ ((z.1-1).Coprime n ∨ z.2.Coprime n)))

theorem conicCertificate_sound {n F D : ℕ} {b : Coordinates} {full : List ℕ} {rows : List Row}
    (primes : ∀ r∈rows,r.1.Prime) (check : conicCertificate n F D b full rows = true) : n.Prime := by
  obtain ⟨h,each⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨n2,fp,sz,fac,normEq,fx,fv⟩ := of_decide_eq_true h
  by_contra cmp
  let p := n.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  let : Fact p.Prime := ⟨pp⟩
  have pd : p∣n := Nat.minFac_dvd _
  have normMod : b.1*b.1≡1+D*b.2*b.2 [MOD n] := normEq
  have ne := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (normMod.of_dvd pd)
  have norm : (toQ p D b).norm=1 := by
    push_cast at ne
    simp only [QuadraticAlgebra.norm_def,toQ]
    linear_combination ne
  have fullEq := qresidue_cast pd D b full
  rw [fv,fx] at fullEq
  have fullPow : (toQ p D b)^F=1 := fullEq.symm.trans (by ext <;> simp [toQ] <;> rfl)
  have ord : orderOf (toQ p D b)=F := by
    apply orderOf_eq_of_pow_and_pow_div_prime fp fullPow
    intro q qp qd eq
    rw [←fac] at qd
    obtain ⟨m,hm,dv⟩ := qp.prime.dvd_prod_iff.mp qd
    obtain ⟨r,hr,rEq⟩ := List.mem_map.mp hm
    rw [←rEq] at dv
    have same := (Nat.prime_dvd_prime_iff_eq qp (primes r hr)).mp (qp.dvd_of_dvd_pow dv)
    obtain ⟨dx,good⟩ := of_decide_eq_true (List.all_eq_true.mp each r hr)
    have a := qresidue_cast pd D b r.2.2
    rw [dx,←same,eq] at a
    let v := qresidue n D b r.2.2
    have a1 : (v.1:ZMod p)=1 := congrArg QuadraticAlgebra.re a
    have a2 : (v.2:ZMod p)=0 := congrArg QuadraticAlgebra.im a
    rcases good with first|second
    · have dv' : p∣v.1-1 := ((ZMod.natCast_eq_natCast_iff 1 v.1 p).mp (by simpa using a1.symm)).dvd'
      have dd := Nat.dvd_gcd dv' pd
      rw [first.gcd_eq_one] at dd
      exact pp.not_dvd_one dd
    · have dv' := (ZMod.natCast_eq_zero_iff v.2 p).mp a2
      have dd := Nat.dvd_gcd dv' pd
      rw [second.gcd_eq_one] at dd
      exact pp.not_dvd_one dd
  have le := conic_order_le pp (D:ZMod p) (toQ p D b) norm ord
  have bound : p^2≤n := Nat.minFac_sq_le_self (by omega) cmp
  nlinarith [Nat.pow_le_pow_left le 2]

end SolverBPrimorialCert

namespace SolverBPrimorialCert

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

theorem primePlus {n F D : ℕ} {b : Coordinates} {ps : List Factor} (h : ∀ t ∈ ps, t.1.Prime)
    (test : conicCertificate n F D b (hexOf F) (ps.map (makeRow F)) = true) : n.Prime :=
  conicCertificate_sound (makeRows_prime h) test

end SolverBPrimorialCert

namespace SolverBPrimorialCert

inductive Node where
  | minus (n F b : ℕ) (fs : List Factor)
  | plus (n F D bx byy : ℕ) (fs : List Factor)

def Node.value : Node → ℕ
  | .minus n _ _ _ => n
  | .plus n _ _ _ _ _ => n

def Node.factors : Node → List Factor
  | .minus _ _ _ fs => fs
  | .plus _ _ _ _ _ fs => fs

def Node.test : Node → Bool
  | .minus n F b fs => certificate n F b (hexOf F) (fs.map (makeRow F))
  | .plus n F D bx byy fs => conicCertificate n F D (bx,byy) (hexOf F) (fs.map (makeRow F))

lemma Node.sound (c : Node) (h : ∀ t∈c.factors,t.1.Prime) (ct : c.test=true) : c.value.Prime := by
  cases c with
  | minus n F b fs => exact primeMinus h ct
  | plus n F D bx byy fs => exact primePlus h ct

end SolverBPrimorialCert

namespace SolverBPrimorialCert

inductive PrimeTree where
  | empty
  | fork (left : PrimeTree) (cert : Node) (right : PrimeTree)

def PrimeTree.find (t : PrimeTree) (q : ℕ) : Option Node :=
  match t with
  | .empty => none
  | .fork l c r => if q=c.value then some c else if q<c.value then l.find q else r.find q

def PrimeTree.allP (t : PrimeTree) (f : Node → Bool) : Bool :=
  match t with
  | .empty => true
  | .fork l c r => (l.allP f && f c) && r.allP f

lemma forkOK {l r : PrimeTree} {c : Node} {f : Node → Bool}
    (hl : l.allP f=true) (hc : f c=true) (hr : r.allP f=true) :
    (PrimeTree.fork l c r).allP f=true := by simp [PrimeTree.allP,hl,hc,hr]

lemma PrimeTree.found (t : PrimeTree) (f : Node → Bool) (ha : t.allP f=true)
    {n : ℕ} {c : Node} (hc : t.find n=some c) : c.value=n ∧ f c=true := by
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

def Node.linked (t : PrimeTree) (c : Node) : Bool :=
  c.factors.all (fun p => decide (p.1<c.value) && available t p.1)

theorem tree_sound (t : PrimeTree) (numerical : t.allP Node.test=true)
    (links : t.allP (Node.linked t)=true) : ∀ n : ℕ, available t n=true → n.Prime := by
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

end SolverBPrimorialCert

namespace SolverBPrimorialCert

def branch_0 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 3001 125 1626 [(5,3)]) .empty) (.minus 3229 269 867 [(269,1)]) .empty) (.minus 3307 551 64 [(29,1),(19,1)]) (.fork (.fork .empty (.minus 3347 239 2996 [(239,1)]) .empty) (.minus 3359 73 163 [(73,1)]) .empty)) (.minus 3361 224 2037 [(2,5),(7,1)]) (.fork (.fork (.fork .empty (.minus 3371 337 1024 [(337,1)]) .empty) (.minus 3467 1733 4 [(1733,1)]) .empty) (.minus 3469 289 627 [(17,2)]) (.fork (.fork .empty (.minus 3491 349 1024 [(349,1)]) .empty) (.minus 3529 441 256 [(7,2),(3,2)]) .empty))) (.minus 3559 593 64 [(593,1)]) (.fork (.fork (.fork (.fork .empty (.minus 3571 119 2831 [(17,1),(7,1)]) .empty) (.minus 3659 1829 4 [(59,1),(31,1)]) .empty) (.minus 3833 479 256 [(479,1)]) (.fork (.fork .empty (.minus 3889 243 540 [(3,5)]) .empty) (.minus 4091 409 1024 [(409,1)]) .empty)) (.minus 4093 341 3 [(31,1),(11,1)]) (.fork (.fork (.fork .empty (.minus 4129 1376 343 [(43,1),(2,5)]) .empty) (.minus 4211 421 1024 [(421,1)]) .empty) (.minus 4289 67 921 [(67,1)]) (.fork .empty (.minus 4337 271 481 [(271,1)]) .empty))))

def branch_1 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 4549 379 4096 [(379,1)]) .empty) (.minus 4637 1159 16 [(61,1),(19,1)]) .empty) (.minus 4673 73 4450 [(73,1)]) (.fork (.fork .empty (.minus 4723 787 64 [(787,1)]) .empty) (.minus 4813 401 4096 [(401,1)]) .empty)) (.minus 5051 101 4241 [(101,1)]) (.fork (.fork (.fork .empty (.minus 5113 639 1469 [(71,1),(3,2)]) .empty) (.minus 5441 1088 243 [(2,6),(17,1)]) .empty) (.minus 5477 1369 16 [(37,2)]) (.fork .empty (.minus 5507 2753 4 [(2753,1)]) .empty))) (.minus 5647 941 64 [(941,1)]) (.fork (.fork (.fork (.fork .empty (.minus 5651 113 2129 [(113,1)]) .empty) (.minus 6449 496 1420 [(31,1),(2,4)]) .empty) (.minus 6547 1091 64 [(1091,1)]) (.fork (.fork .empty (.minus 7109 1777 16 [(1777,1)]) .empty) (.minus 7591 253 2465 [(23,1),(11,1)]) .empty)) (.minus 7669 1917 16 [(71,1),(3,3)]) (.fork (.fork (.fork .empty (.minus 7877 179 5925 [(179,1)]) .empty) (.minus 7927 1321 64 [(1321,1)]) .empty) (.minus 8623 479 3454 [(479,1)]) (.fork .empty (.minus 8807 629 7577 [(37,1),(17,1)]) .empty))))

def center_2 : Node := .minus 4391 439 1024 [(439,1)]
def branch_2 := PrimeTree.fork branch_0 center_2 branch_1

def branch_3 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 9377 293 1232 [(293,1)]) .empty) (.minus 9437 337 9428 [(337,1)]) .empty) (.minus 9631 107 3008 [(107,1)]) (.fork (.fork .empty (.minus 9643 1607 64 [(1607,1)]) .empty) (.minus 10103 5051 4 [(5051,1)]) .empty)) (.minus 10141 169 1421 [(13,2)]) (.fork (.fork (.fork .empty (.minus 10181 509 10114 [(509,1)]) .empty) (.minus 10243 569 6069 [(569,1)]) .empty) (.minus 10369 128 4379 [(2,7)]) (.fork .empty (.minus 10631 1063 1024 [(1063,1)]) .empty))) (.minus 10883 5441 4 [(5441,1)]) (.fork (.fork (.fork (.fork .empty (.minus 10993 229 7693 [(229,1)]) .empty) (.minus 12157 1013 4096 [(1013,1)]) .empty) (.minus 12161 128 11641 [(2,7)]) (.fork (.fork .empty (.minus 12163 2027 64 [(2027,1)]) .empty) (.minus 12301 1025 4096 [(41,1),(5,2)]) .empty)) (.minus 12491 1249 1024 [(1249,1)]) (.fork (.fork (.fork .empty (.minus 12517 149 9994 [(149,1)]) .empty) (.minus 12853 459 3677 [(3,3),(17,1)]) .empty) (.minus 12899 6449 4 [(6449,1)]) (.fork .empty (.minus 13171 439 2391 [(439,1)]) .empty))))

def branch_4 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 14753 461 171 [(461,1)]) .empty) (.minus 14759 157 1789 [(157,1)]) .empty) (.minus 14969 1871 256 [(1871,1)]) (.fork (.fork .empty (.minus 15073 157 436 [(157,1)]) .empty) (.minus 15241 127 9952 [(127,1)]) .empty)) (.minus 16931 1693 1024 [(1693,1)]) (.fork (.fork (.fork .empty (.minus 17123 1223 16384 [(1223,1)]) .empty) (.minus 17539 2923 729 [(79,1),(37,1)]) .empty) (.minus 17581 293 11319 [(293,1)]) (.fork .empty (.minus 18757 521 18546 [(521,1)]) .empty))) (.minus 19141 319 13036 [(29,1),(11,1)]) (.fork (.fork (.fork (.fork .empty (.minus 19423 1079 9645 [(83,1),(13,1)]) .empty) (.minus 19979 1427 16384 [(1427,1)]) .empty) (.minus 19993 833 3089 [(7,2),(17,1)]) (.fork (.fork .empty (.minus 21757 1813 9273 [(7,2),(37,1)]) .empty) (.minus 21803 991 8128 [(991,1)]) .empty)) (.minus 22619 263 5121 [(263,1)]) (.fork (.fork (.fork .empty (.minus 23789 313 6190 [(313,1)]) .empty) (.minus 24113 2192 8356 [(137,1),(2,4)]) .empty) (.minus 24547 4091 64 [(4091,1)]) (.fork .empty (.minus 25163 547 16587 [(547,1)]) .empty))))

def center_5 : Node := .minus 14533 173 6965 [(173,1)]
def branch_5 := PrimeTree.fork branch_3 center_5 branch_4

def center_6 : Node := .minus 9277 773 4096 [(773,1)]
def branch_6 := PrimeTree.fork branch_2 center_6 branch_5

def branch_7 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 27091 387 19647 [(43,1),(3,2)]) .empty) (.minus 27737 3467 256 [(3467,1)]) .empty) (.minus 28961 181 27721 [(181,1)]) (.fork (.fork .empty (.minus 30677 7669 16 [(7669,1)]) .empty) (.minus 33863 16931 4 [(16931,1)]) .empty)) (.minus 35753 4469 256 [(109,1),(41,1)]) (.fork (.fork (.fork .empty (.minus 36061 601 11240 [(601,1)]) .empty) (.minus 37097 4637 256 [(4637,1)]) .empty) (.minus 38593 4288 23475 [(67,1),(2,6)]) (.fork (.fork .empty (.minus 39209 4901 256 [(13,2),(29,1)]) .empty) (.minus 39679 389 34609 [(389,1)]) .empty))) (.minus 40459 613 1559 [(613,1)]) (.fork (.fork (.fork (.fork .empty (.minus 40973 10243 16 [(10243,1)]) .empty) (.minus 47563 7927 64 [(7927,1)]) .empty) (.minus 47609 541 41707 [(541,1)]) (.fork (.fork .empty (.minus 51413 12853 16 [(12853,1)]) .empty) (.minus 53437 4453 4096 [(73,1),(61,1)]) .empty)) (.minus 57787 9631 64 [(9631,1)]) (.fork (.fork (.fork .empty (.minus 59611 1987 28492 [(1987,1)]) .empty) (.minus 60493 5041 4096 [(71,2)]) .empty) (.minus 61417 853 9733 [(853,1)]) (.fork .empty (.minus 64217 349 42689 [(349,1)]) .empty))))

def branch_8 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 66431 949 22814 [(73,1),(13,1)]) .empty) (.minus 68219 1483 34940 [(1483,1)]) .empty) (.minus 71843 2113 52594 [(2113,1)]) (.fork (.fork .empty (.minus 94993 1979 30438 [(1979,1)]) .empty) (.minus 102929 919 73916 [(919,1)]) .empty)) (.minus 103141 5157 17166 [(191,1),(3,3)]) (.fork (.fork (.fork .empty (.minus 108037 3001 58035 [(3001,1)]) .empty) (.minus 114167 4391 92835 [(4391,1)]) .empty) (.minus 114847 19141 64 [(19141,1)]) (.fork .empty (.minus 115211 11521 1024 [(281,1),(41,1)]) .empty))) (.minus 134213 2581 85763 [(89,1),(29,1)]) (.fork (.fork (.fork (.fork .empty (.minus 134753 4211 119680 [(4211,1)]) .empty) (.minus 135731 13573 1024 [(277,1),(7,2)]) .empty) (.minus 136139 1583 18431 [(1583,1)]) (.fork (.fork .empty (.minus 141307 2141 99913 [(2141,1)]) .empty) (.minus 142391 491 91326 [(491,1)]) .empty)) (.minus 143677 3991 60729 [(307,1),(13,1)]) (.fork (.fork (.fork .empty (.minus 165211 5507 35535 [(5507,1)]) .empty) (.minus 168913 621 131834 [(3,3),(23,1)]) .empty) (.minus 174481 727 68391 [(727,1)]) (.fork .empty (.minus 175229 617 144881 [(617,1)]) .empty))))

def center_9 : Node := .minus 66029 971 7019 [(971,1)]
def branch_9 := PrimeTree.fork branch_7 center_9 branch_8

def branch_10 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 190577 11911 65536 [(277,1),(43,1)]) .empty) (.minus 196817 12301 65536 [(12301,1)]) .empty) (.minus 199931 19993 1024 [(19993,1)]) (.fork (.fork .empty (.minus 210911 3013 115907 [(131,1),(23,1)]) .empty) (.minus 221707 12317 40437 [(113,1),(109,1)]) .empty)) (.minus 233071 7769 216798 [(457,1),(17,1)]) (.fork (.fork (.fork .empty (.minus 238657 7232 119919 [(113,1),(2,6)]) .empty) (.minus 241847 10993 82905 [(10993,1)]) .empty) (.minus 245471 24547 1024 [(24547,1)]) (.fork .empty (.minus 260191 2891 203090 [(59,1),(7,2)]) .empty))) (.minus 263843 4549 185046 [(4549,1)]) (.fork (.fork (.fork (.fork .empty (.minus 283949 10141 103651 [(10141,1)]) .empty) (.minus 290611 3229 288243 [(3229,1)]) .empty) (.minus 304039 2413 168380 [(127,1),(19,1)]) (.fork (.fork .empty (.minus 308359 17131 262144 [(463,1),(37,1)]) .empty) (.minus 323647 3173 243351 [(167,1),(19,1)]) .empty)) (.minus 396043 66007 64 [(443,1),(149,1)]) (.fork (.fork (.fork .empty (.minus 430883 667 127092 [(29,1),(23,1)]) .empty) (.minus 432149 108037 16 [(108037,1)]) .empty) (.minus 446863 5729 191106 [(337,1),(17,1)]) (.fork .empty (.minus 519359 37097 16384 [(37097,1)]) .empty))))

def branch_11 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 540511 18017 286978 [(419,1),(43,1)]) .empty) (.minus 548927 39209 16384 [(39209,1)]) .empty) (.minus 566879 21803 217142 [(21803,1)]) (.fork (.fork .empty (.minus 606673 6128 552843 [(383,1),(2,4)]) .empty) (.minus 635867 4129 577470 [(4129,1)]) .empty)) (.minus 664691 5113 536674 [(5113,1)]) (.fork (.fork (.fork .empty (.minus 768589 3371 761448 [(3371,1)]) .empty) (.minus 954623 16459 158571 [(151,1),(109,1)]) .empty) (.minus 1040981 2263 296831 [(73,1),(31,1)]) (.fork .empty (.minus 1089113 136139 256 [(136139,1)]) .empty))) (.minus 1107173 25163 917457 [(25163,1)]) (.fork (.fork (.fork (.fork .empty (.minus 1139917 94993 4096 [(94993,1)]) .empty) (.minus 1184377 49349 195938 [(809,1),(61,1)]) .empty) (.minus 1205513 1957 187540 [(103,1),(19,1)]) (.fork (.fork .empty (.minus 1311229 17253 1122533 [(3,5),(71,1)]) .empty) (.minus 1347211 14969 357973 [(14969,1)]) .empty)) (.minus 1489973 33863 334766 [(33863,1)]) (.fork (.fork (.fork .empty (.minus 1507469 12157 925440 [(12157,1)]) .empty) (.minus 1523491 50783 1204160 [(1181,1),(43,1)]) .empty) (.minus 1536649 1489 422817 [(1489,1)]) (.fork .empty (.minus 1539661 25661 988065 [(383,1),(67,1)]) .empty))))

def center_12 : Node := .minus 527209 1997 420661 [(1997,1)]
def branch_12 := PrimeTree.fork branch_10 center_12 branch_11

def center_13 : Node := .minus 183317 6547 59368 [(6547,1)]
def branch_13 := PrimeTree.fork branch_9 center_13 branch_12

def center_14 : Node := .minus 25763 1171 20698 [(1171,1)]
def branch_14 := PrimeTree.fork branch_6 center_14 branch_13

def branch_15 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 1856237 4337 1224806 [(4337,1)]) .empty) (.minus 1956517 3469 1540808 [(3469,1)]) .empty) (.minus 2001691 22241 1745664 [(967,1),(23,1)]) (.fork (.fork .empty (.minus 2026151 40523 1812769 [(827,1),(7,2)]) .empty) (.minus 2089169 3529 1053423 [(3529,1)]) .empty)) (.minus 2364133 10369 2314256 [(10369,1)]) (.fork (.fork (.fork .empty (.minus 2426693 606673 16 [(606673,1)]) .empty) (.minus 2804899 27499 2457351 [(257,1),(107,1)]) .empty) (.minus 3044033 47563 2560341 [(47563,1)]) (.fork (.fork .empty (.minus 3166661 22619 3013921 [(22619,1)]) .empty) (.minus 3226571 322657 1024 [(1051,1),(307,1)]) .empty))) (.minus 3385859 241847 16384 [(241847,1)]) (.fork (.fork (.fork (.fork .empty (.minus 3429659 12517 2299894 [(12517,1)]) .empty) (.minus 3698941 8807 1787204 [(8807,1)]) .empty) (.minus 3904591 130153 3883890 [(829,1),(157,1)]) (.fork (.fork .empty (.minus 3924253 109007 1882453 [(1787,1),(61,1)]) .empty) (.minus 4210841 105271 2090902 [(23,2),(199,1)]) .empty)) (.minus 4211729 263233 65536 [(29,2),(313,1)]) (.fork (.fork (.fork .empty (.minus 4304869 18881 1755038 [(239,1),(79,1)]) .empty) (.minus 4328327 4337 2726625 [(4337,1)]) .empty) (.minus 4559669 1139917 16 [(1139917,1)]) (.fork .empty (.minus 4824167 45511 4803051 [(641,1),(71,1)]) .empty))))

def branch_16 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 5276861 263843 1048576 [(263843,1)]) .empty) (.minus 5327713 45536 793054 [(1423,1),(2,5)]) .empty) (.minus 5661317 5661316 2 [(2,2),(19,1),(163,1),(457,1)]) (.fork (.fork .empty (.minus 5805341 2663 4391084 [(2663,1)]) .empty) (.minus 5900399 14533 3514468 [(14533,1)]) .empty)) (.minus 5903503 3889 1983855 [(3889,1)]) (.fork (.fork (.fork .empty (.minus 6332549 83323 192320 [(859,1),(97,1)]) .empty) (.minus 6386161 38704 2741834 [(59,1),(41,1),(2,4)]) .empty) (.minus 7765399 18757 5496760 [(18757,1)]) (.fork .empty (.minus 8098729 30677 1818330 [(30677,1)]) .empty))) (.minus 10827119 3307 6691687 [(3307,1)]) (.fork (.fork (.fork (.fork .empty (.minus 11215201 4673 7097574 [(4673,1)]) .empty) (.minus 11577283 1929547 64 [(1511,1),(1277,1)]) .empty) (.minus 11843771 1184377 1024 [(1184377,1)]) (.fork (.fork .empty (.minus 12059753 1507469 256 [(1507469,1)]) .empty) (.minus 12902489 15073 10720800 [(15073,1)]) .empty)) (.minus 12966439 9437 3565869 [(9437,1)]) (.fork (.fork (.fork .empty (.minus 13940183 88229 8564675 [(1063,1),(83,1)]) .empty) (.minus 14560159 2426693 64 [(2426693,1)]) .empty) (.minus 15151637 7591 4285512 [(7591,1)]) (.fork .empty (.minus 15500423 1107173 16384 [(1107173,1)]) .empty))))

def center_17 : Node := .minus 4831669 134213 3480218 [(134213,1)]
def branch_17 := PrimeTree.fork branch_15 center_17 branch_16

def branch_18 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 16155329 36061 8971391 [(36061,1)]) .empty) (.minus 17215043 662117 15463735 [(3361,1),(197,1)]) .empty) (.minus 17682823 57787 383261 [(57787,1)]) (.fork (.fork .empty (.minus 17879677 1489973 4096 [(1489973,1)]) .empty) (.minus 18008131 85753 13830224 [(2957,1),(29,1)]) .empty)) (.minus 18149459 5647 1522525 [(5647,1)]) (.fork (.fork (.fork .empty (.minus 18460399 12161 11939711 [(12161,1)]) .empty) (.minus 19076011 635867 5485208 [(635867,1)]) .empty) (.minus 19735643 519359 19606883 [(519359,1)]) (.fork .empty (.minus 19903061 16867 6757998 [(167,1),(101,1)]) .empty))) (.minus 22496713 7877 18898952 [(7877,1)]) (.fork (.fork (.fork (.fork .empty (.minus 26358359 53357 4025271 [(233,1),(229,1)]) .empty) (.minus 29327117 80569 25856720 [(113,1),(31,1),(23,1)]) .empty) (.minus 30903349 19363 8329035 [(17,2),(67,1)]) (.fork (.fork .empty (.minus 31034233 143677 21677583 [(143677,1)]) .empty) (.minus 32221703 12899 6312678 [(12899,1)]) .empty)) (.minus 32938319 2352737 16384 [(3659,1),(643,1)]) (.fork (.fork (.fork .empty (.minus 33685807 72913 2003531 [(4289,1),(17,1)]) .empty) (.minus 34179869 35753 16279123 [(35753,1)]) .empty) (.minus 36000487 64517 5173070 [(433,1),(149,1)]) (.fork .empty (.minus 38602891 428921 30934830 [(1229,1),(349,1)]) .empty))))

def branch_19 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 41885213 615959 9179355 [(5651,1),(109,1)]) .empty) (.minus 49954159 308359 6185169 [(308359,1)]) .empty) (.minus 52984819 173153 34361105 [(499,1),(347,1)]) (.fork (.fork .empty (.minus 54008833 17581 26434673 [(17581,1)]) .empty) (.minus 55107571 262417 40869618 [(661,1),(397,1)]) .empty)) (.minus 60880661 3044033 1048576 [(3044033,1)]) (.fork (.fork (.fork .empty (.minus 60945463 3385859 262144 [(3385859,1)]) .empty) (.minus 64159033 54557 45212530 [(613,1),(89,1)]) .empty) (.minus 65339201 40837 32142372 [(421,1),(97,1)]) (.fork .empty (.minus 65876639 32938319 4 [(32938319,1)]) .empty))) (.minus 66867937 40973 18539952 [(40973,1)]) (.fork (.fork (.fork (.fork .empty (.minus 67291207 11215201 64 [(11215201,1)]) .empty) (.minus 67985653 47609 19442326 [(47609,1)]) .empty) (.minus 70731293 17682823 16 [(17682823,1)]) (.fork (.fork .empty (.minus 71305417 10883 33407714 [(10883,1)]) .empty) (.minus 82333187 3166661 67108864 [(3166661,1)]) .empty)) (.minus 85009943 1148783 9366881 [(1301,1),(883,1)]) (.fork (.fork (.fork .empty (.minus 93625531 3120851 43860983 [(7109,1),(439,1)]) .empty) (.minus 94633811 9463381 1024 [(3559,1),(2659,1)]) .empty) (.minus 101263093 1205513 29990007 [(1205513,1)]) (.fork .empty (.minus 107363629 2982323 6754176 [(2087,1),(1429,1)]) .empty))))

def center_20 : Node := .minus 41066699 28961 12328540 [(28961,1)]
def branch_20 := PrimeTree.fork branch_18 center_20 branch_19

def center_21 : Node := .minus 15899119 115211 4521347 [(115211,1)]
def branch_21 := PrimeTree.fork branch_17 center_21 branch_20

def branch_22 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 118239101 168913 87327777 [(168913,1)]) .empty) (.minus 126650981 6332549 1048576 [(6332549,1)]) .empty) (.minus 134743229 33685807 16 [(33685807,1)]) (.fork (.fork .empty (.minus 137141951 249349 63959804 [(641,1),(389,1)]) .empty) (.minus 143605811 333967 40326892 [(991,1),(337,1)]) .empty)) (.minus 143720333 38593 23243623 [(38593,1)]) (.fork (.fork (.fork .empty (.minus 149785421 141307 30493908 [(141307,1)]) .empty) (.minus 155597269 12966439 4096 [(12966439,1)]) .empty) (.minus 160528913 323647 109982416 [(323647,1)]) (.fork .empty (.minus 200625437 4559669 143975634 [(4559669,1)]) .empty))) (.minus 202716379 121097 141579783 [(1459,1),(83,1)]) (.fork (.fork (.fork (.fork .empty (.minus 206450707 446863 136689395 [(446863,1)]) .empty) (.minus 219968137 1195479 36804525 [(14759,1),(3,4)]) .empty) (.minus 228831773 17123 44056091 [(17123,1)]) (.fork (.fork .empty (.minus 232903949 58225987 16 [(10631,1),(5477,1)]) .empty) (.minus 241650953 974399 109469767 [(8623,1),(113,1)]) .empty)) (.minus 262004923 61417 205566287 [(61417,1)]) (.fork (.fork (.fork .empty (.minus 269205787 114167 25923660 [(114167,1)]) .empty) (.minus 269853329 16865833 65536 [(4723,1),(3571,1)]) .empty) (.minus 275608033 410131 199734858 [(3833,1),(107,1)]) (.fork .empty (.minus 287440667 143720333 4 [(143720333,1)]) .empty))))

def branch_23 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 324146359 18008131 262144 [(18008131,1)]) .empty) (.minus 371738231 1956517 157769547 [(1956517,1)]) .empty) (.minus 386444609 548927 229565725 [(548927,1)]) (.fork (.fork .empty (.minus 399278059 993229 239104865 [(9643,1),(103,1)]) .empty) (.minus 402060163 24113 362653842 [(24113,1)]) .empty)) (.minus 411595159 5276861 247102923 [(5276861,1)]) (.fork (.fork (.fork .empty (.minus 545063863 114847 424264454 [(114847,1)]) .empty) (.minus 546394427 59611 206520989 [(59611,1)]) .empty) (.minus 588482831 196817 66195875 [(196817,1)]) (.fork .empty (.minus 606030781 325823 551607941 [(3359,1),(97,1)]) .empty))) (.minus 621019913 768589 16081761 [(768589,1)]) (.fork (.fork (.fork (.fork .empty (.minus 699636109 1575757 320989547 [(1575757,1)]) .empty) (.minus 701286647 39679 643651352 [(39679,1)]) .empty) (.minus 743476463 371738231 4 [(371738231,1)]) (.fork (.fork .empty (.minus 947402381 135731 541146125 [(135731,1)]) .empty) (.minus 950051833 71843 551941883 [(71843,1)]) .empty)) (.minus 1159981309 32221703 280579505 [(32221703,1)]) (.fork (.fork (.fork .empty (.minus 1195900247 5805341 178507038 [(5805341,1)]) .empty) (.minus 1358797669 3904591 1339492200 [(3904591,1)]) .empty) (.minus 1608240653 402060163 16 [(402060163,1)]) (.fork .empty (.minus 2174668549 13940183 1709254943 [(13940183,1)]) .empty))))

def center_24 : Node := .minus 321057827 160528913 4 [(160528913,1)]
def branch_24 := PrimeTree.fork branch_22 center_24 branch_23

def branch_25 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 2866950067 8098729 1612623478 [(8098729,1)]) .empty) (.minus 2887271671 2887271670 3 [(2,1),(3,1),(5,1),(17,1),(5661317,1)]) .empty) (.minus 3139834507 8869589 615784835 [(151,2),(389,1)]) (.fork (.fork .empty (.minus 3144547949 34179869 2861281913 [(34179869,1)]) .empty) (.minus 3424929749 16155329 215691820 [(16155329,1)]) .empty)) (.minus 3426881929 210911 1041976234 [(210911,1)]) (.fork (.fork (.fork .empty (.minus 3530896987 588482831 64 [(588482831,1)]) .empty) (.minus 3783651233 118239101 511316063 [(118239101,1)]) .empty) (.minus 3839351993 2364133 3715881517 [(2364133,1)]) (.fork .empty (.minus 4770121049 703973 303853127 [(2617,1),(269,1)]) .empty))) (.minus 4791336709 399278059 4096 [(399278059,1)]) (.fork (.fork (.fork (.fork .empty (.minus 4865193097 202716379 16777216 [(202716379,1)]) .empty) (.minus 4978231691 11577283 254916011 [(11577283,1)]) .empty) (.minus 5445543689 11158901 3186791385 [(66029,1),(13,2)]) (.fork (.fork .empty (.minus 5472091243 37480077 1140192779 [(51413,1),(3,6)]) .empty) (.minus 6209092789 22496713 8877450 [(22496713,1)]) .empty)) (.minus 7056633709 65339201 5941239850 [(65339201,1)]) (.fork (.fork (.fork .empty (.minus 7343138021 11843771 2525483051 [(11843771,1)]) .empty) (.minus 8347503503 321057827 67108864 [(321057827,1)]) .empty) (.minus 8518510109 19903061 8432817811 [(19903061,1)]) (.fork .empty (.minus 10607960621 1089113 7810041724 [(1089113,1)]) .empty))))

def branch_26 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 11599813091 1159981309 1024 [(1159981309,1)]) .empty) (.minus 13780258733 149785421 3883262256 [(149785421,1)]) .empty) (.minus 14123587949 3530896987 16 [(3530896987,1)]) (.fork (.fork .empty (.minus 19057046893 221707 15882634609 [(221707,1)]) .empty) (.minus 19378651283 38602891 2870646210 [(38602891,1)]) .empty)) (.minus 22188604583 30903349 11442241948 [(30903349,1)]) (.fork (.fork (.fork .empty (.minus 22208182187 34377991 10412847574 [(367,1),(331,1),(283,1)]) .empty) (.minus 23918441867 3429659 3144133182 [(3429659,1)]) .empty) (.minus 31766439763 15899119 28267183570 [(15899119,1)]) (.fork .empty (.minus 34027933483 111202397 12685933958 [(53437,1),(2081,1)]) .empty))) (.minus 34201865989 950051833 315744758 [(950051833,1)]) (.fork (.fork (.fork (.fork .empty (.minus 41653851523 2089169 31945186950 [(2089169,1)]) .empty) (.minus 43564349513 5445543689 256 [(5445543689,1)]) .empty) (.minus 46175970409 101263093 35214455101 [(101263093,1)]) (.fork (.fork .empty (.minus 50262255601 41885213 28324960411 [(41885213,1)]) .empty) (.minus 56838651841 19735643 40466740298 [(19735643,1)]) .empty)) (.minus 65372332573 42230189 10756449905 [(175229,1),(241,1)]) (.fork (.fork (.fork .empty (.minus 74807095633 1558481159 50682939310 [(60493,1),(25763,1)]) .empty) (.minus 81106375387 795160543 28363360897 [(165211,1),(4813,1)]) .empty) (.minus 86008502011 2866950067 1073741824 [(2866950067,1)]) (.fork .empty (.minus 87468219869 5617019 20425279056 [(3491,1),(1609,1)]) .empty))))

def center_27 : Node := .minus 11233813417 66867937 4369393865 [(66867937,1)]
def branch_27 := PrimeTree.fork branch_25 center_27 branch_26

def center_28 : Node := .minus 2781880441 64217 2426947035 [(64217,1)]
def branch_28 := PrimeTree.fork branch_24 center_28 branch_27

def center_29 : Node := .minus 107776271 1539661 24085959 [(1539661,1)]
def branch_29 := PrimeTree.fork branch_21 center_29 branch_28

def center_30 : Node := .minus 1575757 6253 1399502 [(13,2),(37,1)]
def branch_30 := PrimeTree.fork branch_14 center_30 branch_29

def branch_31 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 137566409633 1347211 40785665419 [(1347211,1)]) .empty) (.minus 139213632367 3226571 10866943200 [(3226571,1)]) .empty) (.minus 210494345881 664691 181689254008 [(664691,1)]) (.fork (.fork .empty (.minus 262378847417 275608033 30843255103 [(275608033,1)]) .empty) (.minus 265405631171 10049437 225031581597 [(19979,1),(503,1)]) .empty)) (.minus 341031911047 56838651841 64 [(56838651841,1)]) (.fork (.fork (.fork .empty (.minus 384242535049 6386161 162455713316 [(6386161,1)]) .empty) (.minus 408700798547 219968137 390505042385 [(219968137,1)]) .empty) (.minus 412976359423 71922041 268058745377 [(27737,1),(2593,1)]) (.fork (.fork .empty (.minus 613332727849 8518510109 540604697366 [(8518510109,1)]) .empty) (.minus 716328383143 606030781 110192349424 [(606030781,1)]) .empty))) (.minus 788917366481 340050589 245766979002 [(233071,1),(1459,1)]) (.fork (.fork (.fork (.fork .empty (.minus 804196089617 50262255601 65536 [(50262255601,1)]) .empty) (.minus 845845902773 182767049 429865767257 [(183317,1),(997,1)]) .empty) (.minus 916711399633 1313581 730923997779 [(3659,1),(359,1)]) (.fork (.fork .empty (.minus 952993192891 31766439763 1073741824 [(31766439763,1)]) .empty) (.minus 962530632587 2781880441 32152780479 [(2781880441,1)]) .empty)) (.minus 1009563317501 187930625 981164172368 [(1511,1),(5,4),(199,1)]) (.fork (.fork (.fork .empty (.minus 1228508325361 24031853 108697475838 [(103141,1),(233,1)]) .empty) (.minus 1249615545691 41653851523 1073741824 [(41653851523,1)]) .empty) (.minus 1399070319029 4791336709 1167399820487 [(4791336709,1)]) (.fork .empty (.minus 1592433787027 265405631171 64 [(265405631171,1)]) .empty))))

def branch_32 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 1800625558573 2174668549 301821918991 [(2174668549,1)]) .empty) (.minus 1847038816361 46175970409 1099511627776 [(46175970409,1)]) .empty) (.minus 2056156161419 18460399 1475235470263 [(18460399,1)]) (.fork (.fork .empty (.minus 2088511397851 69966881 1335830025952 [(174481,1),(401,1)]) .empty) (.minus 2256143132473 65876639 672435811418 [(65876639,1)]) .empty)) (.minus 2379812550883 232903949 2315828860936 [(232903949,1)]) (.fork (.fork (.fork .empty (.minus 2583191721637 23918441867 2273177562021 [(23918441867,1)]) .empty) (.minus 2751328192661 137566409633 1048576 [(137566409633,1)]) .empty) (.minus 2805627468139 70731293 995811737057 [(70731293,1)]) (.fork .empty (.minus 3208587964501 7401587 404110732018 [(10181,1),(727,1)]) .empty))) (.minus 4182913423147 26358359 166816949108 [(26358359,1)]) (.fork (.fork (.fork (.fork .empty (.minus 4763746698961 17215043 3614791286822 [(17215043,1)]) .empty) (.minus 5717959157347 952993192891 64 [(952993192891,1)]) .empty) (.minus 6116855443507 76313789 2747392807369 [(304039,1),(251,1)]) (.fork (.fork .empty (.minus 8028638397119 82333187 7205939228386 [(82333187,1)]) .empty) (.minus 13061541282893 14642983501 5569499937025 [(540511,1),(27091,1)]) .empty)) (.minus 16325598621377 4824167 13962894863127 [(4824167,1)]) (.fork (.fork (.fork .empty (.minus 16780601737267 5327713 14152793026348 [(5327713,1)]) .empty) (.minus 17681170305977 572725133 12062201057702 [(283949,1),(2017,1)]) .empty) (.minus 20651860147057 25308652141 13316639741710 [(2026151,1),(12491,1)]) (.fork .empty (.minus 28191625429267 318628647 22750899539068 [(1311229,1),(3,5)]) .empty))))

def center_33 : Node := .minus 1691691805547 845845902773 4 [(845845902773,1)]
def branch_33 := PrimeTree.fork branch_31 center_33 branch_32

def branch_34 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 50444581189463 3139834507 20805064578412 [(3139834507,1)]) .empty) (.minus 52585615124099 9655823563 7919379244006 [(238657,1),(40459,1)]) .empty) (.minus 58760953399219 1399070319029 4398046511104 [(1399070319029,1)]) (.fork (.fork .empty (.minus 72329368205837 2583191721637 268435456 [(2583191721637,1)]) .empty) (.minus 82607440588229 20651860147057 16 [(20651860147057,1)]) .empty)) (.minus 106087021835863 17681170305977 64 [(17681170305977,1)]) (.fork (.fork (.fork .empty (.minus 118360784800361 3144547949 56642272891799 [(3144547949,1)]) .empty) (.minus 133208225642543 60880661 48333217169466 [(60880661,1)]) .empty) (.minus 204153179562121 517577273 27921790960542 [(23789,1),(21757,1)]) (.fork .empty (.minus 232581740384401 17619828817 142582788281920 [(4304869,1),(4093,1)]) .empty))) (.minus 264839017108493 107363629 183047041540082 [(107363629,1)]) (.fork (.fork (.fork (.fork .empty (.minus 354652138918877 31034233 161376022560257 [(31034233,1)]) .empty) (.minus 438119270334517 36509939194543 4096 [(36509939194543,1)]) .empty) (.minus 799249353855259 133208225642543 64 [(133208225642543,1)]) (.fork (.fork .empty (.minus 945338433631223 4182913423147 237700974344365 [(4182913423147,1)]) .empty) (.minus 974399018591059 476582677 840789736020801 [(142391,1),(3347,1)]) .empty)) (.minus 991067269803959 2056156161419 301789819244621 [(2056156161419,1)]) (.fork (.fork (.fork .empty (.minus 1129398427542557 200625437 480405370170791 [(200625437,1)]) .empty) (.minus 1173466541976539 22188604583 166360622464925 [(22188604583,1)]) .empty) (.minus 1673317691133383 301064715929 975549253583370 [(15500423,1),(19423,1)]) (.fork .empty (.minus 2194402700073473 87468219869 1538285321448509 [(87468219869,1)]) .empty))))

def branch_35 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 3933007479841961 10607960621 2628204113528931 [(10607960621,1)]) .empty) (.minus 4320470303544851 19378651283 1675746108345884 [(19378651283,1)]) .empty) (.minus 4366104987884317 12660220687 363984692765232 [(190577,1),(66431,1)]) (.fork (.fork .empty (.minus 4523607770133299 139213632367 4295095241285318 [(139213632367,1)]) .empty) (.minus 4608512010567727 87094379759 3287818170905403 [(5903503,1),(14753,1)]) .empty)) (.minus 6049489896636073 1691691805547 1016858689473806 [(1691691805547,1)]) (.fork (.fork (.fork .empty (.minus 7517676639329947 287440667 1884461764444170 [(287440667,1)]) .empty) (.minus 7803836521999669 8028638397119 3777162436144660 [(8028638397119,1)]) .empty) (.minus 10960080798954271 126650981 8634948017250182 [(126650981,1)]) (.fork .empty (.minus 10984597549732397 699636109 6551434447778304 [(699636109,1)]) .empty))) (.minus 13732215884936071 6209092789 4335368354217905 [(6209092789,1)]) (.fork (.fork (.fork (.fork .empty (.minus 15604547552273707 200058301952227 3160874011338889 [(107776271,1),(1856237,1)]) .empty) (.minus 20931443360705473 7056633709 153000173297589 [(7056633709,1)]) .empty) (.minus 32374422566138957 4763746698961 27342857670358006 [(4763746698961,1)]) (.fork (.fork .empty (.minus 34285003107122017 2088511397851 26174340981863121 [(2088511397851,1)]) .empty) (.minus 35162625609306347 269205787 2459497689068797 [(269205787,1)]) .empty)) (.minus 58901343956268997 23219526331 6354706991507688 [(1523491,1),(15241,1)]) (.fork (.fork (.fork .empty (.minus 67549012221175409 929300740441 5554438801543886 [(52984819,1),(17539,1)]) .empty) (.minus 71170012557626707 232581740384401 15982730752702885 [(232581740384401,1)]) .empty) (.minus 82504879345563001 27501626448521 74322832571799502 [(94633811,1),(290611,1)]) (.fork .empty (.minus 94584280480195609 1114224395441 82564396212661182 [(269853329,1),(4129,1)]) .empty))))

def center_36 : Node := .minus 3060181863776399 2387037335239 574855678093273 [(4210841,1),(566879,1)]
def branch_36 := PrimeTree.fork branch_34 center_36 branch_35

def center_37 : Node := .minus 36509939194543 404076623 19365093855534 [(260191,1),(1553,1)]
def branch_37 := PrimeTree.fork branch_33 center_37 branch_36

def branch_38 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 122984370211946701 2751328192661 112559430415336575 [(2751328192661,1)]) .empty) (.minus 124826242950751129 386444609 11056455925357530 [(386444609,1)]) .empty) (.minus 148138749888624331 412976359423 94257637780565083 [(412976359423,1)]) (.fork (.fork .empty (.minus 227586383261879333 22112940464621 172753001971692412 [(324146359,1),(68219,1)]) .empty) (.minus 229355845447165607 22208182187 77487370397131717 [(22208182187,1)]) .empty)) (.minus 230134314441637523 701286647 47614161284793307 [(701286647,1)]) (.fork (.fork (.fork .empty (.minus 353293965400212017 2256143132473 156757746408838388 [(2256143132473,1)]) .empty) (.minus 524138744484633041 1249615545691 149262724439206421 [(1249615545691,1)]) .empty) (.minus 563263940148738721 1173466541976539 34819826986845242 [(1173466541976539,1)]) (.fork (.fork .empty (.minus 614455453505049791 44480664421 204511328105147080 [(432149,1),(102929,1)]) .empty) (.minus 921678811585902949 1009563317501 793791562568593960 [(1009563317501,1)]) .empty))) (.minus 1074972803437623709 43564349513 788155539497770749 [(43564349513,1)]) (.fork (.fork (.fork (.fork .empty (.minus 1185945613972801733 15604547552273707 82714093152207973 [(15604547552273707,1)]) .empty) (.minus 1475812442543360413 122984370211946701 4096 [(122984370211946701,1)]) .empty) (.minus 2003792041896864647 34201865989 1147306407459937124 [(34201865989,1)]) (.fork (.fork .empty (.minus 2053275077847016357 945338433631223 305766077667046329 [(945338433631223,1)]) .empty) (.minus 7806570845997239359 65372332573 6966639547681598233 [(65372332573,1)]) .empty)) (.minus 9093080906201096027 74807095633 6536576596029974679 [(74807095633,1)]) (.fork (.fork (.fork .empty (.minus 9666791264677667023 10960080798954271 5631977230060492625 [(10960080798954271,1)]) .empty) (.minus 9920985999478871519 9745565814812251 6939168240564799115 [(545063863,1),(17879677,1)]) .empty) (.minus 16622838796878934891 52585615124099 15210726865032405778 [(52585615124099,1)]) (.fork .empty (.minus 17353587894267322091 991067269803959 8964564867728845215 [(991067269803959,1)]) .empty))))

def branch_39 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 27884295936261459073 711350339443 27570010350831042296 [(54008833,1),(13171,1)]) .empty) (.minus 83542849595900102347 792755708713 77286075163962798501 [(2001691,1),(396043,1)]) .empty) (.minus 90347000191190381831 210494345881 24785926593529287590 [(210494345881,1)]) (.fork (.fork .empty (.minus 204730720539573986057 29381561501086967 195520040695918037548 [(3783651233,1),(7765399,1)]) .empty) (.minus 227164397812523738953 2379812550883 207287513303383010460 [(2379812550883,1)]) .empty)) (.minus 242412563810358692519 124826242950751129 16026860349145494364 [(124826242950751129,1)]) (.fork (.fork (.fork .empty (.minus 307287740879187697331 804196089617 122352700449219756806 [(804196089617,1)]) .empty) (.minus 313871749295547536209 1228508325361 158100050252795701789 [(1228508325361,1)]) .empty) (.minus 352791346046575082831 1856796558139868857 201313861145595352056 [(13780258733,1),(134743229,1)]) (.fork .empty (.minus 355400348787292324561 58760953399219 231975756876975113380 [(58760953399219,1)]) .empty))) (.minus 596344366180541302451 45306560213 393701614439665977998 [(4831669,1),(9377,1)]) (.fork (.fork (.fork (.fork .empty (.minus 768564699107145167207 152917767430788931 760541375819157635696 [(14123587949,1),(10827119,1)]) .empty) (.minus 1222170478050145734977 1800625558573 338569128290550431106 [(1800625558573,1)]) .empty) (.minus 1541426231812406702923 916711399633 401184764703639627138 [(916711399633,1)]) (.fork (.fork .empty (.minus 3043987649433918806681 2194402700073473 532414903775579893375 [(2194402700073473,1)]) .empty) (.minus 7544943777897823647617 227586383261879333 3500172246785041346263 [(227586383261879333,1)]) .empty)) (.minus 8656631070577338382517 56045011316417 2076282386793621801295 [(15151637,1),(3698941,1)]) (.fork (.fork (.fork .empty (.minus 18601181979736632905297 21473870476616479 10953932072803768872385 [(5472091243,1),(3924253,1)]) .empty) (.minus 20522841809088433877729 27884295936261459073 6776096012800398082077 [(27884295936261459073,1)]) .empty) (.minus 30426460928073828152389 921678811585902949 6052426045162968170757 [(921678811585902949,1)]) (.fork .empty (.minus 63414228318140366065933 12317012756647 34804168345093072473324 [(12902489,1),(954623,1)]) .empty))))

def center_40 : Node := .minus 26503176657926617031 13732215884936071 24277560929915651361 [(13732215884936071,1)]
def branch_40 := PrimeTree.fork branch_38 center_40 branch_39

def branch_41 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 152218745212276781464567 4605153543059139029 11854900597845353958993 [(19057046893,1),(241650953,1)]) .empty) (.minus 401489833193647710434107 1283647804935277 33147450450335569033123 [(67291207,1),(19076011,1)]) .empty) (.minus 974990448420133931296207 3060181863776399 476582236784674267217748 [(3060181863776399,1)]) (.fork (.fork .empty (.minus 1343507076141480919283551 204153179562121 690767614550205764498382 [(204153179562121,1)]) .empty) (.minus 2894251880796238839532553 32374422566138957 552698790605228311234079 [(32374422566138957,1)]) .empty)) (.minus 2924027585134608023696827 1168676093179299769663 1232937046307125939887850 [(341031911047,1),(3426881929,1)]) (.fork (.fork (.fork .empty (.minus 4173717905802258088058477 26765514741037481 3901622405395045705238743 [(743476463,1),(36000487,1)]) .empty) (.minus 7347464758922000838552593 1294154742319403 2420084435723713817579206 [(71305417,1),(18149459,1)]) .empty) (.minus 27700272225584871196264567 106087021835863 5963223376299124376290838 [(106087021835863,1)]) (.fork .empty (.minus 41461256236911412820451161 68443525562323309 21802647032287545702754624 [(11599813091,1),(5900399,1)]) .empty))) (.minus 62399388698888571602957249 974990448420133931296207 18446744073709551616 [(974990448420133931296207,1)]) (.fork (.fork (.fork (.fork .empty (.minus 71354134074269723824719293 18601181979736632905297 1223995998063051552641041 [(18601181979736632905297,1)]) .empty) (.minus 71857296390832614398172899 5202414152286413 71529451022557398330824780 [(2804899,1),(199931,1),(9277,1)]) .empty) (.minus 83850987156029946536226901 4361893754353549 78486739033685286313311637 [(67985653,1),(64159033,1)]) (.fork (.fork .empty (.minus 163674351943174610086415947 13445170309560641 144102212422968730035134637 [(143605811,1),(93625531,1)]) .empty) (.minus 558883396884061395819102307 355400348787292324561 232849619807990027860937352 [(355400348787292324561,1)]) .empty)) (.minus 642512737091913846038998757 3043987649433918806681 451502517064171310977981195 [(3043987649433918806681,1)]) (.fork (.fork (.fork .empty (.minus 1219065014973467531189636977 176102226180327001 19212664181958236823368697 [(408700798547,1),(430883,1)]) .empty) (.minus 2918444686823671277770134341 58901343956268997 1314226354977285449834406274 [(58901343956268997,1)]) .empty) (.minus 4381054995988577997018654059 4320470303544851 3827617107598494404470900169 [(4320470303544851,1)]) (.fork .empty (.minus 20368378152932968337630692081 71170012557626707 2904852464482817342477767111 [(71170012557626707,1)]) .empty))))

def branch_42 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 69367129316285815085803721419 2135724537321182501 6134336933037721056250477875 [(14560159,1),(12059753,1),(12163,1)]) .empty) (.minus 114649450231092101314749780467 596344366180541302451 23682404394966894638831923924 [(596344366180541302451,1)]) .empty) (.minus 124106966134997303969193380837 84974111573327413 26792183325309964408276833940 [(411595159,1),(206450707,1)]) (.fork (.fork .empty (.minus 133154226514359201408691865881 313871749295547536209 47564157112073404273547358326 [(313871749295547536209,1)]) .empty) (.minus 420561266233745752222895512943 71354134074269723824719293 297199722561581549303475053826 [(71354134074269723824719293,1)]) .empty)) (.minus 434859308439201683735019541847 24749197005642268469 44609567603645224910380129902 [(5717959157347,1),(4328327,1)]) (.fork (.fork (.fork .empty (.minus 526360369985143589292299743081 3583050559497414331 155524197007452405285128574518 [(354652138918877,1),(10103,1)]) .empty) (.minus 848618391404479002980119092697 3933007479841961 308740771818446580454447957669 [(3933007479841961,1)]) .empty) (.minus 1607894883925128382444350523951 2053275077847016357 38276345070265127053363315435 [(2053275077847016357,1)]) (.fork .empty (.minus 1628563979387027318740588909133 9482947600740547 1086500719678436198917179730536 [(155597269,1),(60945463,1)]) .empty))) (.minus 3147618536577463509257107194023 4366104987884317 1492943838750392049195437697887 [(4366104987884317,1)]) (.fork (.fork (.fork (.fork .empty (.minus 39941366052280812307073706392311 7803836521999669 25378540258019548604330549132740 [(7803836521999669,1)]) .empty) (.minus 112642569849387259272720737615773 20522841809088433877729 80416170971293624050410975344537 [(20522841809088433877729,1)]) .empty) (.minus 170769628465592575902435545032169 35162625609306347 136407107769770905256446947538013 [(35162625609306347,1)]) (.fork (.fork .empty (.minus 298705244481821609089552457498011 3978848462373523380812969 171974367603687225350377012097138 [(799249353855259,1),(4978231691,1)]) .empty) (.minus 649370445273539644449233971513337 211935523914340615029123358849 264717295136602418090623671433659 [(7517676639329947,1),(28191625429267,1)]) .empty)) (.minus 679592938728054112954915633864601 27700272225584871196264567 432844709808296592498863122321850 [(27700272225584871196264567,1)]) (.fork (.fork (.fork .empty (.minus 868494610475486922332294576083651 526360369985143589292299743081 708851861089732467096897380499290 [(526360369985143589292299743081,1)]) .empty) (.minus 2368647113825575222491777663675919 9093080906201096027 1143415356184170021812185686624985 [(9093080906201096027,1)]) .empty) (.minus 2846473103016321425091081712315573 82491442423192627757 468933674857564615443092964700462 [(11233813417,1),(7343138021,1)]) (.fork .empty (.minus 2872975230923633118359641691932609 652478310030700901987 2718537274164927369094936056468685 [(13061541282893,1),(49954159,1)]) .empty))))

def center_43 : Node := .minus 36830486775260477803613786377 67549012221175409 784617972874104778673908322 [(67549012221175409,1)]
def branch_43 := PrimeTree.fork branch_41 center_43 branch_42

def center_44 : Node := .minus 128112046271107961436359 90347000191190381831 124013175953117207877843 [(90347000191190381831,1)]
def branch_44 := PrimeTree.fork branch_40 center_44 branch_43

def center_45 : Node := .minus 120102960276176489 86008502011 48093870893205617 [(86008502011,1)]
def branch_45 := PrimeTree.fork branch_37 center_45 branch_44

def branch_46 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 15919228348741804172023774358251201 227164397812523738953 15225204600020159922333381071421946 [(227164397812523738953,1)]) .empty) (.minus 18534276569045869329447526608976783 759357131817827040116347 15156595646768746053895271675186804 [(962530632587,1),(788917366481,1)]) .empty) (.minus 24726652366200830829522152798492837 229355845447165607 8985173386669686876143889512767450 [(229355845447165607,1)]) (.fork (.fork .empty (.minus 25901932711754250707163073107325037 899664085145035145267 14592657623981041158175042483554687 [(16325598621377,1),(55107571,1)]) .empty) (.minus 263927420633770921102560470455032323 434859308439201683735019541847 186706406526076427015136122528517006 [(434859308439201683735019541847,1)]) .empty)) (.minus 745688915064846901804853210903359111 352791346046575082831 602144666470890856775127371583265158 [(352791346046575082831,1)]) (.fork (.fork (.fork .empty (.minus 1152783986974695663738700853780687201 4756720109835386051053 704604483891979345334098355136859500 [(1129398427542557,1),(4211729,1)]) .empty) (.minus 2292634234277059228450994070162221983 2872975230923633118359641691932609 1392932535490301034920861820711851508 [(2872975230923633118359641691932609,1)]) .empty) (.minus 2627904992759412960465418708357267339 16622838796878934891 146263144504945452217342156243917062 [(16622838796878934891,1)]) (.fork (.fork .empty (.minus 3187562161582230015755167305557669879 803282532645163153622737 984829837560729774253036483291127997 [(1608240653,1),(947402381,1),(527209,1)]) .empty) (.minus 3304477445918621501041313973452529877 17353587894267322091 1778125070880989278374371815572525530 [(17353587894267322091,1)]) .empty))) (.minus 3796631522598684122302102873958173993 26503176657926617031 137910453730475099227235344317791398 [(26503176657926617031,1)]) (.fork (.fork (.fork (.fork .empty (.minus 3808045095977015786974019196803147773 1628563979387027318740588909133 2488729797141972635153962864445151098 [(1628563979387027318740588909133,1)]) .empty) (.minus 10046002850133436545031885052908505213 1541426231812406702923 249696943141140111434367233221485731 [(1541426231812406702923,1)]) .empty) (.minus 19994527005701604921324245829795758387 8355279141428431152152104939 8233843611727734584688303756415282827 [(4523607770133299,1),(1847038816361,1)]) (.fork (.fork .empty (.minus 20765160435904148354367128111317462549 83850987156029946536226901 2015807924345197058989229477937155296 [(83850987156029946536226901,1)]) .empty) (.minus 20813270148316630966100125728113251681 307287740879187697331 16902976469794498977066881975948980341 [(307287740879187697331,1)]) .empty)) (.minus 25500497292657840126041338444461359033 3187562161582230015755167305557669879 256 [(3187562161582230015755167305557669879,1)]) (.fork (.fork (.fork .empty (.minus 58666970738478524195841255283187701241 7544943777897823647617 9506132628133859111766542721556614189 [(7544943777897823647617,1)]) .empty) (.minus 107577083795717930442899414166432633581 36830486775260477803613786377 55298670091172273858681422763791095801 [(36830486775260477803613786377,1)]) .empty) (.minus 114011910451646637675920367570136687903 39941366052280812307073706392311 38001133631004701932471657819436874981 [(39941366052280812307073706392311,1)]) (.fork .empty (.minus 232839186090477646894809043989738198023 128112046271107961436359 119468112173738519702326528924981314510 [(128112046271107961436359,1)]) .empty))))

def branch_47 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 273701001928702302589454286677304110903 80942187361891205155003337 244285843867571406589216904047861692892 [(148138749888624331,1),(546394427,1)]) .empty) (.minus 348338771083255734341456827285207913719 18977696264247317271773029 32766229669661184068048904523756511310 [(72329368205837,1),(262378847417,1)]) .empty) (.minus 406425558305754508172125448691426174797 114649450231092101314749780467 59981483585831173926573662110224885697 [(114649450231092101314749780467,1)]) (.fork (.fork .empty (.minus 478350499452686337059412993693917194979 239175249726343168529706496846958597489 4 [(239175249726343168529706496846958597489,1)]) .empty) (.minus 1091157475718732285306579787255177999743 163674351943174610086415947 677516517359628347329409876214556052073 [(163674351943174610086415947,1)]) .empty)) (.minus 1271468380496303395281970224454972559567 47030806131049685530364140231 161230914486505395412250122011704784129 [(9666791264677667023,1),(4865193097,1)]) (.fork (.fork (.fork .empty (.minus 3251404466446036065377003589531409398377 406425558305754508172125448691426174797 256 [(406425558305754508172125448691426174797,1)]) .empty) (.minus 5414510484624187579322681576083446192601 298705244481821609089552457498011 5411452463791156335157547435712801663762 [(298705244481821609089552457498011,1)]) .empty) (.minus 25619006415528250726207371442259977154749 2918444686823671277770134341 15969048129605480064600532235948365846937 [(2918444686823671277770134341,1)]) (.fork .empty (.minus 84582002257975454377920890006346217242509 745688915064846901804853210903359111 82696467786181038779197344852693455028190 [(745688915064846901804853210903359111,1)]) .empty))) (.minus 143340199866723369757653661119006038100727 82815465383863836179339431057 130979664213306203133382517214201024645410 [(9920985999478871519,1),(8347503503,1)]) (.fork (.fork (.fork (.fork .empty (.minus 231991094459718955136325488212214557795679 20395577868365750659760730165907 52311720347088365904168674722710149890581 [(20931443360705473,1),(974399018591059,1)]) .empty) (.minus 443989859739183381504459889238842587793283 5414510484624187579322681576083446192601 4835703278458516698824704 [(5414510484624187579322681576083446192601,1)]) .empty) (.minus 1283188213850669838936990757458906602480717 5511320651740411329528569 539813546792587991685966050651125081956181 [(4608512010567727,1),(1195900247,1)]) (.fork (.fork .empty (.minus 2532392205485981122907334497590995558530633 20813270148316630966100125728113251681 357283358131350466654768681467174118114398 [(20813270148316630966100125728113251681,1)]) .empty) (.minus 9963838833995843240334575114646759160603283 62399388698888571602957249 1225033817916840736935461905340154634603488 [(62399388698888571602957249,1)]) .empty)) (.minus 23982177801764056581967335578676857704654703 4923290013845070100703915910778441 18084029975106420960428689802538927526912024 [(4923290013845070100703915910778441,1)]) (.fork (.fork (.fork .empty (.minus 129798327303038389089074940550192302510925681 3796631522598684122302102873958173993 70461253680818802248839611099422515193170346 [(3796631522598684122302102873958173993,1)]) .empty) (.minus 137243516883538962212131269365143550335507433 345468208910401790547701341129 124157136958571484674813411251340678411085507 [(563263940148738721,1),(613332727849,1)]) .empty) (.minus 137660293533237159103645214835485118623930161 420561266233745752222895512943 78996426758799106152315891307918238465517580 [(420561266233745752222895512943,1)]) (.fork .empty (.minus 318428413061086376147690453074405341665697839 1343507076141480919283551 317745777504646193635727726235263476893345670 [(1343507076141480919283551,1)]) .empty))))

def center_48 : Node := .minus 239175249726343168529706496846958597489 124106966134997303969193380837 149375350521047297094652163857170083784 [(124106966134997303969193380837,1)]
def branch_48 := PrimeTree.fork branch_46 center_48 branch_47

def branch_49 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 2080575630660492452768350549325679532223735377 1219065014973467531189636977 1277995487281710217693939694093126078805710931 [(1219065014973467531189636977,1)]) .empty) (.minus 3129625137132196378747772948411683883522880311 1091157475718732285306579787255177999743 33812345017917429044043610425690858498645973 [(1091157475718732285306579787255177999743,1)]) .empty) (.minus 4806094448027937773913954722595359837148209387 4381054995988577997018654059 3585280797131903464688103556119042251761889819 [(4381054995988577997018654059,1)]) (.fork (.fork .empty (.minus 5824060033591552172222692229428766034943974631 234390113592862483422584581622233 4711740233788656266798066965642247825976735514 [(83542849595900102347,1),(2805627468139,1)]) .empty) (.plus 9335068943910436995669096425552393768801005867 25500497292657840126041338444461359033 2 677081762086596364648726321034108607250329550 7805050396948548720760447454188722793538272236 [(25500497292657840126041338444461359033,1)]) .empty)) (.minus 18405475939990303867378108061765477301396021071 133154226514359201408691865881 2697166613827854896101200167842058364191712986 [(133154226514359201408691865881,1)]) (.fork (.fork (.fork .empty (.minus 19913039925450344166737002654311994579528285733 2627904992759412960465418708357267339 6037527885781474804428637511370066745076997379 [(2627904992759412960465418708357267339,1)]) .empty) (.minus 28763623763243130554945276192685061312816428307 69367129316285815085803721419 26255664916273259364093737620510341062318811965 [(69367129316285815085803721419,1)]) .empty) (.minus 29548091013456961811020327018958146213288527929 679592938728054112954915633864601 17727358175512811486854620801478543420680275041 [(679592938728054112954915633864601,1)]) (.fork .empty (.minus 32460021065226305457975289751454680649735513643 2846473103016321425091081712315573 13411029773028588084268214071632527673988650547 [(2846473103016321425091081712315573,1)]) .empty))) (.minus 50305010310378788625961624631364154297039449277 273701001928702302589454286677304110903 2537143414127143736470559924365141158238299918 [(273701001928702302589454286677304110903,1)]) (.fork (.fork (.fork (.fork .empty (.minus 1733137240518180678048921576907486519324003410913 2268079957086023108456311131191 1183546184366362651987785275842810574224817897949 [(8656631070577338382517,1),(262004923,1)]) .empty) (.minus 1774983549245026800945292754118823375165162363967 443989859739183381504459889238842587793283 1435734839794125856234081375215453463717794013562 [(443989859739183381504459889238842587793283,1)]) .empty) (.minus 2536528568643427893643766728558648795764537146587 137660293533237159103645214835485118623930161 1355124556222660927194597465745944616295802192690 [(137660293533237159103645214835485118623930161,1)]) (.fork (.fork .empty (.minus 4014476939333034246145917753444139554746372084933 112642569849387259272720737615773 2353521491491744949386673309200634854326677850309 [(112642569849387259272720737615773,1)]) .empty) (.minus 6373057527883297473775551214290030737010286266473 3251404466446036065377003589531409398377 4190910714171529401514818486255959617036545199496 [(3251404466446036065377003589531409398377,1)]) .empty)) (.minus 15168638340028238633080493297512472926730919740527 329389626641829149448704938211 14655973085429417634302623260545065583508974975875 [(242412563810358692519,1),(1358797669,1)]) (.fork (.fork (.fork .empty (.minus 46554431132510879219629294772633094278191357750619 848618391404479002980119092697 6884231001434046543727674247904527649292116296087 [(848618391404479002980119092697,1)]) .empty) (.minus 131603104955839231550588834523481946150217324614579 143340199866723369757653661119006038100727 31661517967837882038181649160390801200823392579300 [(143340199866723369757653661119006038100727,1)]) .empty) (.minus 163541012262620933193883575829224263362296619304327 10046002850133436545031885052908505213 106540167041702202622119948724239712380853164721031 [(10046002850133436545031885052908505213,1)]) (.fork .empty (.minus 525896479052627737641889824194413576429001827930873 396923349617815627915470246430903 500550812537980061316224311789077138540397930565353 [(2894251880796238839532553,1),(137141951,1)]) .empty))))

def branch_50 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 748724458977418427720111611300236248193985363929809 9963838833995843240334575114646759160603283 148611353406101936804130589814970897254252578496262 [(9963838833995843240334575114646759160603283,1)]) .empty) (.minus 759625407254906814341362362514515273027631618083593 649370445273539644449233971513337 693950720884459460022417651365947422399112520511136 [(649370445273539644449233971513337,1)]) .empty) (.minus 1254415437322980688067742990692183137410219292496027 18534276569045869329447526608976783 441205408131573856987321402517386223286872010599725 [(18534276569045869329447526608976783,1)]) (.fork (.fork .empty (.minus 2279833906442660908068309088876796376204171709326913 263927420633770921102560470455032323 1969230392100607733837465743736984168348053566766169 [(263927420633770921102560470455032323,1)]) .empty) (.minus 12399762124667663680200194495933809142721077404135097 4806094448027937773913954722595359837148209387 11570857236266426177280131003840632942865724464455897 [(4806094448027937773913954722595359837148209387,1)]) .empty)) (.minus 14328671697658956237557668974723553319506150852694477 478350499452686337059412993693917194979 6423760709660182209033401160915140090292201689504028 [(478350499452686337059412993693917194979,1)]) (.fork (.fork (.fork .empty (.minus 1598125267149477396598304570141841317060619378639938399 1254415437322980688067742990692183137410219292496027 1532339428048957886622966895430509928980308728542741696 [(1254415437322980688067742990692183137410219292496027,1)]) .empty) (.minus 2033097780063032557146580203293491275428425379672194867 12609416929512987235700572459753 1600595743296869416827205286483108593166064626812266964 [(716328383143,1),(85009943,1),(1536649,1),(134753,1)]) .empty) (.minus 16519961201011688406751070245889848383122406698402396137 24726652366200830829522152798492837 7035195209254279743920856087060955248862317505400786666 [(24726652366200830829522152798492837,1)]) (.fork .empty (.minus 18032965056761808044214023181224423035458814755380409511 3064863531452741284685173245650536093 1857050258497727808327729644893595947396255586149946394 [(642512737091913846038998757,1),(4770121049,1)]) .empty))) (.minus 37507937737253827705770222549868542508381139253751931633 131603104955839231550588834523481946150217324614579 9831376808808365661424327067024543562355721477605329353 [(131603104955839231550588834523481946150217324614579,1)]) (.fork (.fork (.fork (.fork .empty (.minus 38179086582051830076801600217739789374727541524108967857 3304477445918621501041313973452529877 32605386924645934050324171511701947474753898413907221687 [(3304477445918621501041313973452529877,1)]) .empty) (.minus 64788408551518348833250560782234074599594461245248536171 1033041300491811705023026662417145930170059 26306736247211158961495806471618307704506110273948406477 [(2924027585134608023696827,1),(353293965400212017,1)]) .empty) (.minus 78350227301454246577739849512808300774345277403429065523 3808045095977015786974019196803147773 11137366102505442222870120307484034307323137958815108191 [(3808045095977015786974019196803147773,1)]) (.fork (.fork .empty (.minus 522506121320805269958928302904964034566840399310884837399 6373057527883297473775551214290030737010286266473 455558027580615081927206220700561114268472846312078444501 [(6373057527883297473775551214290030737010286266473,1)]) .empty) (.minus 745666749406361167432355775741102024745055581518709503151 15168638340028238633080493297512472926730919740527 566183268409569029585421193418778025777072121056237234461 [(15168638340028238633080493297512472926730919740527,1)]) .empty)) (.minus 746092741617474636016880975660565621024820479080940467279 163541012262620933193883575829224263362296619304327 49016214984647931239867811663584252219919251864896361884 [(163541012262620933193883575829224263362296619304327,1)]) (.fork (.fork (.fork .empty (.minus 930353318070624531928720301625431954801648748362332272031 42865751133944633334080144508632122714759 273698724114854607305320908057445848467715834731095800743 [(264839017108493,1),(50444581189463,1),(3208587964501,1)]) .empty) (.minus 9962579672187472932285350513487278136879707095190301204313 231991094459718955136325488212214557795679 7018528079342159653360589009464287750068796467570068722051 [(231991094459718955136325488212214557795679,1)]) .empty) (.minus 10675132077862152227321598813386632944325736054939737215923 18405475939990303867378108061765477301396021071 4548944599662549234064708031839183731631304247275736799287 [(18405475939990303867378108061765477301396021071,1)]) (.fork .empty (.minus 18010208094643293459598295298342004162673226970719679529009 12399762124667663680200194495933809142721077404135097 3450107125691783976109953543701705917967144661573811804096 [(12399762124667663680200194495933809142721077404135097,1)]) .empty))))

def center_51 : Node := .minus 571434902349060626279545709413088883416810445837707 47520651746166171211486960030640312627 214354469801641815431514656950291509318199777042461 [(401489833193647710434107,1),(118360784800361,1)]
def branch_51 := PrimeTree.fork branch_49 center_51 branch_50

def center_52 : Node := .plus 380528756919059396751950852694633977025772789 348338771083255734341456827285207913719 2 39082541439396876109667578034011651331695251 6582544639803530699815375661359703238214840 [(348338771083255734341456827285207913719,1)]
def branch_52 := PrimeTree.fork branch_48 center_52 branch_51

def branch_53 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 112659767495915588664445118283840100291666270381176160994573 46554431132510879219629294772633094278191357750619 53521925500857716101227863903117824608507610333255384694199 [(46554431132510879219629294772633094278191357750619,1)]) .empty) (.minus 717098356145050370069640090084535646498787162945212789425681 759625407254906814341362362514515273027631618083593 10932952128870876638093989404579338663267174547864018785123 [(759625407254906814341362362514515273027631618083593,1)]) .empty) (.minus 4533737305841398897124262786218641291529360562248987245301809 94452860538362477023422141379555026906861678380187234277121 281474976710656 [(94452860538362477023422141379555026906861678380187234277121,1)]) (.fork (.fork .empty (.minus 35374969811396430672415347395213904396637836495234669194200039 18380721409947630790911283309051 32832225087375796897914475652657253194382644343505805979755090 [(10984597549732397,1),(1673317691133383,1)]) .empty) (.minus 147701313278799661294214070367338511764339045978227370906946841 1271468380496303395281970224454972559567 135361631837912461195594531978675884847607320727690475112494061 [(1271468380496303395281970224454972559567,1)]) .empty)) (.minus 148543442241507429514296014205323563574475048734975822816498173 50305010310378788625961624631364154297039449277 66533013734288990958933938041829827153036248325883621461841521 [(50305010310378788625961624631364154297039449277,1)]) (.fork (.fork (.fork .empty (.minus 504920953189513579319789170296880304460235581515942480311183069 2368647113825575222491777663675919 429765354671419640603831387974840911943221182400192745465763370 [(2368647113825575222491777663675919,1)]) .empty) (.minus 59725412223918219910718275701791712775702741935242068192770555611 695744828438387892905242168623327116987 2207910011438315299350712163022788853348211836304428569132359041 [(41461256236911412820451161,1),(16780601737267,1)]) .empty) (.minus 103471000717365636620291569645687888128320233239646202685590080603 19913039925450344166737002654311994579528285733 95247102715809686683956407050369933182120173571938973480329951497 [(19913039925450344166737002654311994579528285733,1)]) (.fork .empty (.minus 962947420738106347984605056082721070840262704243555815506529997693 6229231269273749855363232721443756357240173 27762878496315979228169866773251967968209507577833588858185927400 [(30426460928073828152389,1),(204730720539573986057,1)]) .empty))) (.minus 2061710335698192646391901163400411331264825147124895524857566944307 28763623763243130554945276192685061312816428307 1272573809615107890125854279853498626587214364100800026693970263829 [(28763623763243130554945276192685061312816428307,1)]) (.fork (.fork (.fork (.fork .empty (.plus 61046991689982372530844687867469320127549135462543734029651487391061 106047892101116877312198125184670330846047287 2 22096295157997357764860570734791930729494711159382342097076078240083 44723817839096765127949474817032484294892896703625627412459940556562 [(71857296390832614398172899,1),(1475812442543360413,1)]) .empty) (.minus 7048544581711101032891478126538801987596951792610822855583895199819189 9335068943910436995669096425552393768801005867 2610919692982791291679226262757675168136087996533826072993358443991728 [(9335068943910436995669096425552393768801005867,1)]) .empty) (.minus 14909796390264175279690457281215917585608213678531905982305559566039991 17172891494194232468974253853383473247881 8758615896212164539004611384918290199989001958029534903524079636895702 [(82504879345563001,1),(6116855443507,1),(34027933483,1)]) (.fork (.fork .empty (.minus 15154212856616576467117817465826061133509854456490453250289529308727027 1733137240518180678048921576907486519324003410913 7263672112485558532789299953491476725989071566127613361921960071273207 [(1733137240518180678048921576907486519324003410913,1)]) .empty) (.minus 17417332164811987886546284084205995283395061716638813147429984998987629 571434902349060626279545709413088883416810445837707 1178074537626867960737920041277653784838436519015612467975980118359764 [(571434902349060626279545709413088883416810445837707,1)]) .empty)) (.minus 20556889633350412111070123313799689620269126746690967451269697535750091 59725412223918219910718275701791712775702741935242068192770555611 11133753869812424925327110631227537748864460037598954414095225800394208 [(59725412223918219910718275701791712775702741935242068192770555611,1)]) (.fork (.fork (.fork .empty (.minus 269089570492554311538755889223471029879204900836188618818945591729050269 23982177801764056581967335578676857704654703 121646449731357977630116156772612003536653476007020753947692343108442359 [(23982177801764056581967335578676857704654703,1)]) .empty) (.minus 1191088156426510307827764479490403801194942830217412558730651931384373271 1598125267149477396598304570141841317060619378639938399 1109670192644793692541228980076203713409774750461659117772535095831510603 [(1598125267149477396598304570141841317060619378639938399,1)]) .empty) (.minus 1442429809254529955559486919464802363272578575489784551534172152255236031 748724458977418427720111611300236248193985363929809 433779018246849728550653430330008490557628692787398622661147460603519630 [(748724458977418427720111611300236248193985363929809,1)]) (.fork .empty (.minus 2698673146402774868727899967985622206104057959189215260270567813272513047 147701313278799661294214070367338511764339045978227370906946841 2441901142189994870758879052784043602821492161474396530839775895982145801 [(147701313278799661294214070367338511764339045978227370906946841,1)]) .empty))))

def branch_54 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 295733537460147588811950643318332421334356679086439651445848677472104934899 129798327303038389089074940550192302510925681 10309589454814336609930061244221531610006896960840657838430058939226805095 [(129798327303038389089074940550192302510925681,1)]) .empty) (.minus 588843791727535714192830712781268547499120364911852837888206829917190470583 21493572748728330291810319504439176962447151258786797383 167098960746092539863903868792873223632285619866500680181508714077820020684 [(19994527005701604921324245829795758387,1),(1074972803437623709,1)]) .empty) (.minus 705818038835793820414215956429655645246235972913158178661011312980868902703 318428413061086376147690453074405341665697839 531863938545320778789838226394633354389108755506136823356120178994440450153 [(318428413061086376147690453074405341665697839,1)]) (.fork (.fork .empty (.plus 2017043290977516712491977781881066298094855036739752109563695312965747678777 2532392205485981122907334497590995558530633 3 1371174041385788928393745209281986418355275065173390955150294356839942540347 1303834572065221746799119591601049757950126932316366719480681417961428618952 [(2532392205485981122907334497590995558530633,1)]) .empty) (.minus 17693123234234792767103577036124747391074901904398642968284449211972310133731 61046991689982372530844687867469320127549135462543734029651487391061 3346092195482317487241428551898957691249524606298939286790756190360334131433 [(61046991689982372530844687867469320127549135462543734029651487391061,1)]) .empty)) (.minus 482310291966575658746549536558388695821558465999662325481011568329662032429501 1774983549245026800945292754118823375165162363967 98565623085762498958551684860072413128230521162539042934546857805001633147439 [(1774983549245026800945292754118823375165162363967,1)]) (.fork (.fork (.fork .empty (.minus 17719060351818055450212140411142550131293565500437830263084851680522566401322023 79724760104553340741307103567873025693206010157 13635337860610747941112326180801539923634775210510428328133563895968790161696325 [(20765160435904148354367128111317462549,1),(3839351993,1)]) .empty) (.minus 34420393733007624361090486431561036175011059102764717620056636847893925451827367 930353318070624531928720301625431954801648748362332272031 19854501490291781914045077954262000211341255018411325777623503939315751012117725 [(930353318070624531928720301625431954801648748362332272031,1)]) .empty) (.minus 44385209808920791536451635697188506772688851972212725252610277320852940125561701 380528756919059396751950852694633977025772789 31368033782346967622596972456343797982373283211453302979695467060704361392095569 [(380528756919059396751950852694633977025772789,1)]) (.fork .empty (.minus 73018985549381338702767779707728424964080921730529399309489199737051287114174333 588843791727535714192830712781268547499120364911852837888206829917190470583 32260255411702336423289694360415754504954572321687082418623904012954093864039113 [(588843791727535714192830712781268547499120364911852837888206829917190470583,1)]) .empty))) (.minus 873936866843954293669733924440689328372914290426382390589837526855630091840471211 15154212856616576467117817465826061133509854456490453250289529308727027 862599313660418226324412436123016760254907498254945992430185186580511382448192889 [(15154212856616576467117817465826061133509854456490453250289529308727027,1)]) (.fork (.fork (.fork (.fork .empty (.minus 1277755645644024621556361237851652298009769691862029519305672262875266507628009829 103471000717365636620291569645687888128320233239646202685590080603 983050650066736615241281825699189888055367501757153417371116253329046480369351524 [(103471000717365636620291569645687888128320233239646202685590080603,1)]) .empty) (.minus 3873880808092100697708591329101109234567932206905194705354837802572967799135162187 18032965056761808044214023181224423035458814755380409511 889304869885714163403496504666346346889931109553288318952048623060139654250348706 [(18032965056761808044214023181224423035458814755380409511,1)]) .empty) (.minus 3899961020841730776624599552611130994413121756073269563839459541513647194224945087 482310291966575658746549536558388695821558465999662325481011568329662032429501 366264889304560539341266861210981079250970056204423264292588958680290660820531504 [(482310291966575658746549536558388695821558465999662325481011568329662032429501,1)]) (.fork (.fork .empty (.minus 3899961020841730776624666617093044799297596498652837623233562310894375621438576159 9962579672187472932285350513487278136879707095190301204313 1341601470236446136096739779738050993733746218304110265978981348783364240058136030 [(9962579672187472932285350513487278136879707095190301204313,1)]) .empty) (.minus 44461235387357129060609090942935382164731891695199883993691463465218612368243714693 37507937737253827705770222549868542508381139253751931633 31470213583643606914479683476269303662629817586874735033804307109699266690215744732 [(37507937737253827705770222549868542508381139253751931633,1)]) .empty)) (.minus 626624045681393531799170590186913533929782857975735394987866449341388482592742829029 5824060033591552172222692229428766034943974631 380059792785010779212421221908588099397187407159741120138518619949023386615873814632 [(5824060033591552172222692229428766034943974631,1)]) (.fork (.fork (.fork .empty (.minus 1033500728665873292004760322458721191214490518434211422695351296367980555859030863747 17693123234234792767103577036124747391074901904398642968284449211972310133731 187314296889575869494772414966368067420249750044461451314568072007910806749508312577 [(17693123234234792767103577036124747391074901904398642968284449211972310133731,1)]) .empty) (.minus 3342266289835569499434535195734025129098079463632190357928692867574377498878343966903 14328671697658956237557668974723553319506150852694477 2976418677531702823197885943391460056093972918544731178523592230442742384100561828628 [(14328671697658956237557668974723553319506150852694477,1)]) .empty) (.minus 4423162475527230407209192469726405697366819877755552581725670794499128437970770996049 2061710335698192646391901163400411331264825147124895524857566944307 90266667943688556794548867446504327736153636213385960577440657786813790880921032338 [(2061710335698192646391901163400411331264825147124895524857566944307,1)]) (.fork .empty (.minus 61873126319699770706818928528550780633095693634841752466357882487205687529878605370631 3908898704083622137262611629016021160658849682868860351 48266090790177563023360743802934553841569766867960140087135621877663989321638151367500 [(114011910451646637675920367570136687903,1),(34285003107122017,1)]) .empty))))

def center_55 : Node := .minus 2698673146402774891360107038836811400139082560539156440955156269553544163 148543442241507429514296014205323563574475048734975822816498173 2140754082064067108892950415446599776298696681960395147094327794291221989 [(148543442241507429514296014205323563574475048734975822816498173,1)]
def branch_55 := PrimeTree.fork branch_53 center_55 branch_54

def branch_56 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.plus 286010495533073551515345615679834886945016194433438944718608887019527342544619004694999 717098356145050370069640090084535646498787162945212789425681 7 207230443996213665880823240879891304032648033706506694685312800783775812785193188492629 33403942334766543381605939245119903650954560648569413550317854127615226604216533501217 [(717098356145050370069640090084535646498787162945212789425681,1)]) .empty) (.minus 759386115771820720403856081312465484393823812769537724438779668227053407616436722325211 78350227301454246577739849512808300774345277403429065523 160993762896842832408370718515200856475195018359295724460502378247294510412390321685459 [(78350227301454246577739849512808300774345277403429065523,1)]) .empty) (.minus 8591701521877925178915905433962806292321779847276795104781478770961850993088249671709563 269089570492554311538755889223471029879204900836188618818945591729050269 1016106475262173653239061444676097878627863956058785044860751804153863164042283853918883 [(269089570492554311538755889223471029879204900836188618818945591729050269,1)]) (.fork (.fork .empty (.minus 41645121826440619289986286479293506954474672818292825820219518951122642314215670122450539 17719060351818055450212140411142550131293565500437830263084851680522566401322023 11710348112128672099146951953472889896568904676971264723172916915514938259417865739730985 [(17719060351818055450212140411142550131293565500437830263084851680522566401322023,1)]) .empty) (.minus 83311209125004578030653779250169290041006771290293578139918772448810769982123843170273561 231420025347234938974038275694914694558352142473037717055329923468918805505899564361871 1858028194962791356640492874175675090987248030180395250228963786893992021527228004506543 [(231420025347234938974038275694914694558352142473037717055329923468918805505899564361871,1)]) .empty)) (.minus 89902901398521532143536093495689852909706986558938890308739674802766627430702435972431337 295733537460147588811950643318332421334356679086439651445848677472104934899 19825962793446145336289606916043298195169658479829472634797141010032697044984119780444388 [(295733537460147588811950643318332421334356679086439651445848677472104934899,1)]) (.fork (.fork (.fork .empty (.minus 9539133444790097502525249663586077466319814029796740951064477208076851678739365852726275313 1191088156426510307827764479490403801194942830217412558730651931384373271 1380606142256103783136645922868205999810146975190437074659097502590233744802765439992734850 [(1191088156426510307827764479490403801194942830217412558730651931384373271,1)]) .empty) (.minus 34079730103607770290284253217140826008626025069471313997363553950693702827010447224510819259 759386115771820720403856081312465484393823812769537724438779668227053407616436722325211 26197590511312239990035866099813222727219895483099440751996430823316956472207171528523865340 [(759386115771820720403856081312465484393823812769537724438779668227053407616436722325211,1)]) .empty) (.minus 54394214626269462136643676720017113503682341824408480050559260930111140358281350985226125373 44332704469491651608624267577817022515841887229779771139869 35847226419825884941083166802614446193805598428851634991942030233175485557084676491093183390 [(84582002257975454377920890006346217242509,1),(524138744484633041,1)]) (.fork .empty (.minus 139256388539889935129237884370233338583249894186082527895212717105792842819813671431585732969 873936866843954293669733924440689328372914290426382390589837526855630091840471211 120008198826586570990029451013131664325265326309318344824746180990418445311466862418278792471 [(873936866843954293669733924440689328372914290426382390589837526855630091840471211,1)]) .empty))) (.minus 1313764003810343607009062222180674391402840086546325076986270262913141079464351424610602224927 4533737305841398897124262786218641291529360562248987245301809 1063957584285253026508958427183108842912158812061791359324740769702985525587869846155853609552 [(4533737305841398897124262786218641291529360562248987245301809,1)]) (.fork (.fork (.fork (.fork .empty (.minus 6081369628951555301891893660508261419349930900660468574928620442850136539028668798810973775303 705818038835793820414215956429655645246235972913158178661011312980868902703 1208507991246643193792757966861478407279206799846664176682527817264936436442603358316702099384 [(705818038835793820414215956429655645246235972913158178661011312980868902703,1)]) .empty) (.minus 32357523866255739846000174533350388635492429548854906557398596426774681591792615591563477299401 626624045681393531799170590186913533929782857975735394987866449341388482592742829029 14971320906256317120991801937937684135827594117056893981127045446166962844844565960381556660768 [(626624045681393531799170590186913533929782857975735394987866449341388482592742829029,1)]) .empty) (.minus 531205724140026159866763798932102810367852134185573072212968068152169830020927315775456129698791 504920953189513579319789170296880304460235581515942480311183069 483925828418042114997442171430203054823191738195025692669393621960443639892006879197225685559260 [(504920953189513579319789170296880304460235581515942480311183069,1)]) (.fork (.fork .empty (.minus 2521586463079378757711091264579066085964541028637146239463828646680598155518627852452368138446247 7048544581711101032891478126538801987596951792610822855583895199819189 359114820054570300199192097070836058868843151542243841553147780765334874617595362468024897482844 [(7048544581711101032891478126538801987596951792610822855583895199819189,1)]) .empty) (.minus 256041159035493026171007027018682317556907023522010174870426054952159122374762836689209777222923983 2467449543720506895924330031905401811420154135175930219479008341 13177854904175006118958558682686727625300316108362709184104079492220326286946279835151275945992068 [(2080575630660492452768350549325679532223735377,1),(1185945613972801733,1)]) .empty)) (.minus 256041159035679894988830102735740809049964346080077540001968438290874771724469799625349602698365327 1442429809254529955559486919464802363272578575489784551534172152255236031 232899633985652741477789562060451384366394623478362745547340205605072400366829420177856607358076627 [(1442429809254529955559486919464802363272578575489784551534172152255236031,1)]) (.fork (.fork (.fork .empty (.minus 349739523294515836548177177685651884793229457782616774801344827030969383601633687425701954149774313 7046076856127094651170890463935467440103253416720322849 106415152697444913686972313801137872206571242535714832718854471478904513577644296242343152646576727 [(58666970738478524195841255283187701241,1),(120102960276176489,1)]) .empty) (.minus 1059066314493339078238658331123207756105107232027601420574808031605851225317823698029994618147423741 2521586463079378757711091264579066085964541028637146239463828646680598155518627852452368138446247 350877712726430205795469693576549688110586335350229365209685543131816571654184437718040243228093405 [(2521586463079378757711091264579066085964541028637146239463828646680598155518627852452368138446247,1)]) .empty) (.minus 32133165458954322436165317614053574175637903329450279838670286119892808892671998261916476721025809781 19456010921171202909319042378199150676956190978537957377 12518059042251695881287731151624618927074007753601911129565255188633258445607834814671519432769051716 [(15919228348741804172023774358251201,1),(1222170478050145734977,1)]) (.fork .empty (.minus 64266330917908644872330635228106713310880186591609208114244758692559271890969296096628989455563030861 41645121826440619289986286479293506954474672818292825820219518951122642314215670122450539 58040869896314121755629012605571538278016079029372880969105746116072791897286655543845464236544569411 [(41645121826440619289986286479293506954474672818292825820219518951122642314215670122450539,1)]) .empty))))

def branch_57 : PrimeTree :=
(.fork (.fork (.fork (.fork (.fork .empty (.minus 8258223522951260866094486626811712660448103977021783242680451490495412321496641592949719170533732955161 139256388539889935129237884370233338583249894186082527895212717105792842819813671431585732969 5865994592085884039536905784278131078513137187056030332260677051873070840015005630237511055747077336382 [(139256388539889935129237884370233338583249894186082527895212717105792842819813671431585732969,1)]) .empty) (.minus 8288519801130366613738117937756837498601802367132732116116813222675540986204024764321719753223374252557 286010495533073551515345615679834886945016194433438944718608887019527342544619004694999 1864443875063998465953308363037486720418299203281841481147012621768365451210525214660298279342942183679 [(286010495533073551515345615679834886945016194433438944718608887019527342544619004694999,1)]) .empty) (.minus 2142999193630778545648597024093710471515099122296356998962196438988826694519012065172334892467855612191927 4423162475527230407209192469726405697366819877755552581725670794499128437970770996049 360896154798939511241040636719497194648283418081509897034909640538866769214637577937411019301900237633072 [(4423162475527230407209192469726405697366819877755552581725670794499128437970770996049,1)]) (.fork (.fork .empty (.plus 4343825572955056724664436355147830447552390609975849511785959884330627490112264051651750708140442772387633 1033500728665873292004760322458721191214490518434211422695351296367980555859030863747 3 520649114016242605965189326096618125758310540714633449251788019715125067085673760200608225428113180343892 4242899960685655304632491119529619738121227458531300595493238662402023731977732034921314800240088087833631 [(1033500728665873292004760322458721191214490518434211422695351296367980555859030863747,1)]) .empty) (.plus 5698072189511779291328354765442854146459769687220750879721487826330715342453275913941514972010301792481651 64788408551518348833250560782234074599594461245248536171 2 4296551168002493168570338690399089639275726949861605022843916460877006319001873641803815838467579131389681 1925999302254360592121221987761733145154866730597153453247744845382358337541297651982576847925837241379675 [(64788408551518348833250560782234074599594461245248536171,1)]) .empty)) (.plus 43110100836244320085248607482507490834448561868539360870825012392283206152490151295111850829390221096594937 2017043290977516712491977781881066298094855036739752109563695312965747678777 3 26883539717517225172145175749357145562152722629491568843283062202934142671455687323191319755979538893480439 3032712031690212102022876303247144098039930185358646031712032577618256680339291859193256598097870519543542 [(2017043290977516712491977781881066298094855036739752109563695312965747678777,1)]) (.fork (.fork (.fork .empty (.minus 87714969705038411076272137418564003063376381508789475772497767123504223865918315924783364966848678003006759738133 20556889633350412111070123313799689620269126746690967451269697535750091 75615532044433081915005252622210224238230001288870912706954511566960031183447059376872436407032552901745088947587 [(20556889633350412111070123313799689620269126746690967451269697535750091,1)]) .empty) (.plus 12323953243557896756216235307304743521784200492366965543883974387651753442242966620034789204888004552896022612519577 43110100836244320085248607482507490834448561868539360870825012392283206152490151295111850829390221096594937 5 3979738347061003136946455972351344594033514733508697046988838510515792153486776229132840658160171240139911913546488 8546827489669006520519341101955250217327093185796323086719684054589314222561372373169600195296494935394021257050545 [(43110100836244320085248607482507490834448561868539360870825012392283206152490151295111850829390221096594937,1)]) .empty) (.plus 609744490608297440501240406771685161267117043219277621244641346954660025883015995864558113003505790634512438399442293 3342266289835569499434535195734025129098079463632190357928692867574377498878343966903 2 197933346321300982216876746482682393355281379490705807506140364162771820459006301139147963585048747596005696059524179 245944608803380856505102119589549879423160463162927315816753980196723009468360345022929038834260684356504670638711590 [(3342266289835569499434535195734025129098079463632190357928692867574377498878343966903,1)]) (.fork .empty (.plus 3487678767926884782009185427109061915046970472382301509743920234361446645507392212210466160295598720598672788044192387 44461235387357129060609090942935382164731891695199883993691463465218612368243714693 2 1331200622077833984114964880475992135778808137258635527332620684193008627996498123866008771012886719951145816003277840 2236463460931174060754539410585146441892379454159601067462704312809564653557958590995874506490908641340358871397111150 [(44461235387357129060609090942935382164731891695199883993691463465218612368243714693,1)]) .empty))) (.plus 6975357535853769564018389183934484833394677155679840843666553889474779133160978732992122406995928696172944301612897431 222961469189195417271059527174644248541831850035203193376000554701211418654951153339367043618743389247 11 4934731210453661839857359917505154178367366547842222813829310157688302928173196953820352935981589171559562458791810943 5036450328432197829488091755047442397944408049057570618361421199663653299201430016629715530475905504760022270598206085 [(222961469189195417271059527174644248541831850035203193376000554701211418654951153339367043618743389247,1)]) (.fork (.fork (.fork (.fork .empty (.minus 2846552674269835751564236361321784900300985623419393283133331939394922777247196775051669985477533891025236411925886651344621 5698072189511779291328354765442854146459769687220750879721487826330715342453275913941514972010301792481651 840071384243949316587301192822085731762323483613806999080986115246082239795675005302426359859967653387933958491928229885993 [(5698072189511779291328354765442854146459769687220750879721487826330715342453275913941514972010301792481651,1)]) .empty) (.plus 3864435882440594082898732582887967148679434681824466505584240052810930728968717438164520100718516339041210375340189327186831459169 609744490608297440501240406771685161267117043219277621244641346954660025883015995864558113003505790634512438399442293 7 3855474884146440467558309622753924728902806816259798204929075688714440751216473215856135996550148399312269756669584775292430462385 153474887837567556046697626181404951002366110181628250426329116134573115369501905402308863136825763671755246031630523558811874114 [(609744490608297440501240406771685161267117043219277621244641346954660025883015995864558113003505790634512438399442293,1)]) .empty) (.minus 1076804563264268494589072665362432522343534964303463445480622893362445331239028728110516664835487351498439954035140886027852747316331 2846552674269835751564236361321784900300985623419393283133331939394922777247196775051669985477533891025236411925886651344621 82879933280483720363036049435840227918599391437713984972518614232385085843287331086828014980779340917287904820431598775169390480225 [(2846552674269835751564236361321784900300985623419393283133331939394922777247196775051669985477533891025236411925886651344621,1)]) (.fork (.fork .empty (.minus 374708747338379194165632113267540799893248494638181758694302050375234414489584496683367780764057112118935901462530426923819029826044252351 54394214626269462136643676720017113503682341824408480050559260930111140358281350985226125373 184560229752925462945909203726368167354577616886217395388217215147232334516318156243555188502675734582829248001738437265784222020215202653 [(54394214626269462136643676720017113503682341824408480050559260930111140358281350985226125373,1)]) .empty) (.minus 1827362119525240693284498771063197024385741820827174704497028497010151485241888184739038731021604741705650065227169317988414632615527828269813268259 3864435882440594082898732582887967148679434681824466505584240052810930728968717438164520100718516339041210375340189327186831459169 646256970889216841575519638961734167342938152551774451333757031864259380438742217164560781166090283039259692718200629845300808753191393885290776852 [(3864435882440594082898732582887967148679434681824466505584240052810930728968717438164520100718516339041210375340189327186831459169,1)]) .empty)) (.minus 1719620105458406433483340568317543019584575635895742560438771105058321655238562613083979651479555788009994557822024565226932906295208262756822275663694111 1668087637333490415961301551006798799180919311423114059412773716046878260428649 331501413148653441718498440724213483315012865696223249610247358207904624054252338529279670054638027982173442866392797671743490037646391662712612841480917 [(379,1),(373,1),(367,1),(359,1),(353,1),(349,1),(347,1),(337,1),(331,1),(317,1),(313,1),(311,1),(307,1),(293,1),(283,1),(281,1),(277,1),(271,1),(269,1),(263,1),(257,1),(251,1),(241,1),(239,1),(233,1),(229,1),(227,1),(223,1),(211,1),(199,1),(197,1),(193,1)]) (.fork (.fork (.fork .empty (.minus 256201040651931599305382461251925781858847170265198996852091190629324168449027728035542876334984578188310060039888700142165001772542359298405599712591193038229 34079730103607770290284253217140826008626025069471313997363553950693702827010447224510819259 105903034472051722475967154250889492042754396187115856492478758731842402879944023818483544875290272492352858277902973720423970751687385879893368381242775006708 [(34079730103607770290284253217140826008626025069471313997363553950693702827010447224510819259,1)]) .empty) (.minus 101551425563136107648308797779219444809137019494159661524787427002267577327133530573775541381294051300622731117356957113246341485943817635160564171099802971852383 1076804563264268494589072665362432522343534964303463445480622893362445331239028728110516664835487351498439954035140886027852747316331 54328281461386494704442058693039729068461988099160548492551850908031406959315704255837949196799478251610379468563383474241390167031620501363098414794489794608177 [(1076804563264268494589072665362432522343534964303463445480622893362445331239028728110516664835487351498439954035140886027852747316331,1)]) .empty) (.plus 7869192819354007376214997438209986345306452065243131380857559760396409770919809413161610082384041106740014380259638969989681982986721583000085323866841658956817861913383221151231 101551425563136107648308797779219444809137019494159661524787427002267577327133530573775541381294051300622731117356957113246341485943817635160564171099802971852383 3 5113715639117798330736085450471601877128100461886381588892386670111786772469352411198382513860959770827035489664297895496736877449853972323279231274526290673063700638529369219404 3395293518940256344042748811450861659938814228682978668831870038521270994237214717868307935134410400471389326710539869828674778221073617624695468025063448464853295179788479365478 [(101551425563136107648308797779219444809137019494159661524787427002267577327133530573775541381294051300622731117356957113246341485943817635160564171099802971852383,1)]) (.fork .empty (.minus 64930881849708056567185779201963543291354840571091084127716842269524646428956121335394477394133461167057318895491232801740583193850744116490612030774697776350576260377213051487844720757 7869192819354007376214997438209986345306452065243131380857559760396409770919809413161610082384041106740014380259638969989681982986721583000085323866841658956817861913383221151231 47394843661672921142034123288786028994767452156522391840197179717205704448641987075219975932839695308007157108034168592186598546404274085579792280797268104683792370690640366677779093993 [(7869192819354007376214997438209986345306452065243131380857559760396409770919809413161610082384041106740014380259638969989681982986721583000085323866841658956817861913383221151231,1)]) .empty))))

def center_58 : Node := .minus 222961469189195417271059527174644248541831850035203193376000554701211418654951153339367043618743389247 44385209808920791536451635697188506772688851972212725252610277320852940125561701 177081202317643056145292506097436897511188547641012873089036302724444479499049188387786917153987082052 [(44385209808920791536451635697188506772688851972212725252610277320852940125561701,1)]
def branch_58 := PrimeTree.fork branch_56 center_58 branch_57

def center_59 : Node := .minus 231420025347234938974038275694914694558352142473037717055329923468918805505899564361871 2279833906442660908068309088876796376204171709326913 41917423584425903021496593392906608792898781124484925928957918672371681964774839641003 [(2279833906442660908068309088876796376204171709326913,1)]
def branch_59 := PrimeTree.fork branch_55 center_59 branch_58

def center_60 : Node := .minus 94452860538362477023422141379555026906861678380187234277121 3129625137132196378747772948411683883522880311 7051379244387380021925932292506984478428426847808705168321 [(3129625137132196378747772948411683883522880311,1)]
def branch_60 := PrimeTree.fork branch_52 center_60 branch_59

def center_61 : Node := .minus 4923290013845070100703915910778441 94584280480195609 3393786932335850872803207428526091 [(94584280480195609,1)]
def branch_61 := PrimeTree.fork branch_45 center_61 branch_60

def center_62 : Node := .minus 100605225907 621019913 80720133235 [(621019913,1)]
def branch_62 := PrimeTree.fork branch_30 center_62 branch_61

def primeIndex := branch_62
theorem branch_0_numerical : branch_0.allP Node.test=true := by decide +kernel
theorem branch_1_numerical : branch_1.allP Node.test=true := by decide +kernel
theorem branch_2_numerical : branch_2.allP Node.test=true :=
  @forkOK branch_0 branch_1 center_2 Node.test branch_0_numerical (by decide +kernel) branch_1_numerical
theorem branch_3_numerical : branch_3.allP Node.test=true := by decide +kernel
theorem branch_4_numerical : branch_4.allP Node.test=true := by decide +kernel
theorem branch_5_numerical : branch_5.allP Node.test=true :=
  @forkOK branch_3 branch_4 center_5 Node.test branch_3_numerical (by decide +kernel) branch_4_numerical
theorem branch_6_numerical : branch_6.allP Node.test=true :=
  @forkOK branch_2 branch_5 center_6 Node.test branch_2_numerical (by decide +kernel) branch_5_numerical
theorem branch_7_numerical : branch_7.allP Node.test=true := by decide +kernel
theorem branch_8_numerical : branch_8.allP Node.test=true := by decide +kernel
theorem branch_9_numerical : branch_9.allP Node.test=true :=
  @forkOK branch_7 branch_8 center_9 Node.test branch_7_numerical (by decide +kernel) branch_8_numerical
theorem branch_10_numerical : branch_10.allP Node.test=true := by decide +kernel
theorem branch_11_numerical : branch_11.allP Node.test=true := by decide +kernel
theorem branch_12_numerical : branch_12.allP Node.test=true :=
  @forkOK branch_10 branch_11 center_12 Node.test branch_10_numerical (by decide +kernel) branch_11_numerical
theorem branch_13_numerical : branch_13.allP Node.test=true :=
  @forkOK branch_9 branch_12 center_13 Node.test branch_9_numerical (by decide +kernel) branch_12_numerical
theorem branch_14_numerical : branch_14.allP Node.test=true :=
  @forkOK branch_6 branch_13 center_14 Node.test branch_6_numerical (by decide +kernel) branch_13_numerical
theorem branch_15_numerical : branch_15.allP Node.test=true := by decide +kernel
theorem branch_16_numerical : branch_16.allP Node.test=true := by decide +kernel
theorem branch_17_numerical : branch_17.allP Node.test=true :=
  @forkOK branch_15 branch_16 center_17 Node.test branch_15_numerical (by decide +kernel) branch_16_numerical
theorem branch_18_numerical : branch_18.allP Node.test=true := by decide +kernel
theorem branch_19_numerical : branch_19.allP Node.test=true := by decide +kernel
theorem branch_20_numerical : branch_20.allP Node.test=true :=
  @forkOK branch_18 branch_19 center_20 Node.test branch_18_numerical (by decide +kernel) branch_19_numerical
theorem branch_21_numerical : branch_21.allP Node.test=true :=
  @forkOK branch_17 branch_20 center_21 Node.test branch_17_numerical (by decide +kernel) branch_20_numerical
theorem branch_22_numerical : branch_22.allP Node.test=true := by decide +kernel
theorem branch_23_numerical : branch_23.allP Node.test=true := by decide +kernel
theorem branch_24_numerical : branch_24.allP Node.test=true :=
  @forkOK branch_22 branch_23 center_24 Node.test branch_22_numerical (by decide +kernel) branch_23_numerical
theorem branch_25_numerical : branch_25.allP Node.test=true := by decide +kernel
theorem branch_26_numerical : branch_26.allP Node.test=true := by decide +kernel
theorem branch_27_numerical : branch_27.allP Node.test=true :=
  @forkOK branch_25 branch_26 center_27 Node.test branch_25_numerical (by decide +kernel) branch_26_numerical
theorem branch_28_numerical : branch_28.allP Node.test=true :=
  @forkOK branch_24 branch_27 center_28 Node.test branch_24_numerical (by decide +kernel) branch_27_numerical
theorem branch_29_numerical : branch_29.allP Node.test=true :=
  @forkOK branch_21 branch_28 center_29 Node.test branch_21_numerical (by decide +kernel) branch_28_numerical
theorem branch_30_numerical : branch_30.allP Node.test=true :=
  @forkOK branch_14 branch_29 center_30 Node.test branch_14_numerical (by decide +kernel) branch_29_numerical
theorem branch_31_numerical : branch_31.allP Node.test=true := by decide +kernel
theorem branch_32_numerical : branch_32.allP Node.test=true := by decide +kernel
theorem branch_33_numerical : branch_33.allP Node.test=true :=
  @forkOK branch_31 branch_32 center_33 Node.test branch_31_numerical (by decide +kernel) branch_32_numerical
theorem branch_34_numerical : branch_34.allP Node.test=true := by decide +kernel
theorem branch_35_numerical : branch_35.allP Node.test=true := by decide +kernel
theorem branch_36_numerical : branch_36.allP Node.test=true :=
  @forkOK branch_34 branch_35 center_36 Node.test branch_34_numerical (by decide +kernel) branch_35_numerical
theorem branch_37_numerical : branch_37.allP Node.test=true :=
  @forkOK branch_33 branch_36 center_37 Node.test branch_33_numerical (by decide +kernel) branch_36_numerical
theorem branch_38_numerical : branch_38.allP Node.test=true := by decide +kernel
theorem branch_39_numerical : branch_39.allP Node.test=true := by decide +kernel
theorem branch_40_numerical : branch_40.allP Node.test=true :=
  @forkOK branch_38 branch_39 center_40 Node.test branch_38_numerical (by decide +kernel) branch_39_numerical
theorem branch_41_numerical : branch_41.allP Node.test=true := by decide +kernel
theorem branch_42_numerical : branch_42.allP Node.test=true := by decide +kernel
theorem branch_43_numerical : branch_43.allP Node.test=true :=
  @forkOK branch_41 branch_42 center_43 Node.test branch_41_numerical (by decide +kernel) branch_42_numerical
theorem branch_44_numerical : branch_44.allP Node.test=true :=
  @forkOK branch_40 branch_43 center_44 Node.test branch_40_numerical (by decide +kernel) branch_43_numerical
theorem branch_45_numerical : branch_45.allP Node.test=true :=
  @forkOK branch_37 branch_44 center_45 Node.test branch_37_numerical (by decide +kernel) branch_44_numerical
theorem branch_46_numerical : branch_46.allP Node.test=true := by decide +kernel
theorem branch_47_numerical : branch_47.allP Node.test=true := by decide +kernel
theorem branch_48_numerical : branch_48.allP Node.test=true :=
  @forkOK branch_46 branch_47 center_48 Node.test branch_46_numerical (by decide +kernel) branch_47_numerical
theorem branch_49_numerical : branch_49.allP Node.test=true := by decide +kernel
theorem branch_50_numerical : branch_50.allP Node.test=true := by decide +kernel
theorem branch_51_numerical : branch_51.allP Node.test=true :=
  @forkOK branch_49 branch_50 center_51 Node.test branch_49_numerical (by decide +kernel) branch_50_numerical
theorem branch_52_numerical : branch_52.allP Node.test=true :=
  @forkOK branch_48 branch_51 center_52 Node.test branch_48_numerical (by decide +kernel) branch_51_numerical
theorem branch_53_numerical : branch_53.allP Node.test=true := by decide +kernel
theorem branch_54_numerical : branch_54.allP Node.test=true := by decide +kernel
theorem branch_55_numerical : branch_55.allP Node.test=true :=
  @forkOK branch_53 branch_54 center_55 Node.test branch_53_numerical (by decide +kernel) branch_54_numerical
theorem branch_56_numerical : branch_56.allP Node.test=true := by decide +kernel
theorem branch_57_numerical : branch_57.allP Node.test=true := by decide +kernel
theorem branch_58_numerical : branch_58.allP Node.test=true :=
  @forkOK branch_56 branch_57 center_58 Node.test branch_56_numerical (by decide +kernel) branch_57_numerical
theorem branch_59_numerical : branch_59.allP Node.test=true :=
  @forkOK branch_55 branch_58 center_59 Node.test branch_55_numerical (by decide +kernel) branch_58_numerical
theorem branch_60_numerical : branch_60.allP Node.test=true :=
  @forkOK branch_52 branch_59 center_60 Node.test branch_52_numerical (by decide +kernel) branch_59_numerical
theorem branch_61_numerical : branch_61.allP Node.test=true :=
  @forkOK branch_45 branch_60 center_61 Node.test branch_45_numerical (by decide +kernel) branch_60_numerical
theorem branch_62_numerical : branch_62.allP Node.test=true :=
  @forkOK branch_30 branch_61 center_62 Node.test branch_30_numerical (by decide +kernel) branch_61_numerical
theorem branch_0_links : branch_0.allP (Node.linked primeIndex)=true := by decide +kernel
set_option maxRecDepth 8192 in
theorem branch_1_links : branch_1.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_2_links : branch_2.allP (Node.linked primeIndex)=true :=
  @forkOK branch_0 branch_1 center_2 (Node.linked primeIndex) branch_0_links (by decide +kernel) branch_1_links
theorem branch_3_links : branch_3.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_4_links : branch_4.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_5_links : branch_5.allP (Node.linked primeIndex)=true :=
  @forkOK branch_3 branch_4 center_5 (Node.linked primeIndex) branch_3_links (by decide +kernel) branch_4_links
theorem branch_6_links : branch_6.allP (Node.linked primeIndex)=true :=
  @forkOK branch_2 branch_5 center_6 (Node.linked primeIndex) branch_2_links (by decide +kernel) branch_5_links
theorem branch_7_links : branch_7.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_8_links : branch_8.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_9_links : branch_9.allP (Node.linked primeIndex)=true :=
  @forkOK branch_7 branch_8 center_9 (Node.linked primeIndex) branch_7_links (by decide +kernel) branch_8_links
theorem branch_10_links : branch_10.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_11_links : branch_11.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_12_links : branch_12.allP (Node.linked primeIndex)=true :=
  @forkOK branch_10 branch_11 center_12 (Node.linked primeIndex) branch_10_links (by decide +kernel) branch_11_links
theorem branch_13_links : branch_13.allP (Node.linked primeIndex)=true :=
  @forkOK branch_9 branch_12 center_13 (Node.linked primeIndex) branch_9_links (by decide +kernel) branch_12_links
theorem branch_14_links : branch_14.allP (Node.linked primeIndex)=true :=
  @forkOK branch_6 branch_13 center_14 (Node.linked primeIndex) branch_6_links (by decide +kernel) branch_13_links
theorem branch_15_links : branch_15.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_16_links : branch_16.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_17_links : branch_17.allP (Node.linked primeIndex)=true :=
  @forkOK branch_15 branch_16 center_17 (Node.linked primeIndex) branch_15_links (by decide +kernel) branch_16_links
set_option maxRecDepth 8192 in
theorem branch_18_links : branch_18.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_19_links : branch_19.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_20_links : branch_20.allP (Node.linked primeIndex)=true :=
  @forkOK branch_18 branch_19 center_20 (Node.linked primeIndex) branch_18_links (by decide +kernel) branch_19_links
theorem branch_21_links : branch_21.allP (Node.linked primeIndex)=true :=
  @forkOK branch_17 branch_20 center_21 (Node.linked primeIndex) branch_17_links (by decide +kernel) branch_20_links
theorem branch_22_links : branch_22.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_23_links : branch_23.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_24_links : branch_24.allP (Node.linked primeIndex)=true :=
  @forkOK branch_22 branch_23 center_24 (Node.linked primeIndex) branch_22_links (by decide +kernel) branch_23_links
theorem branch_25_links : branch_25.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_26_links : branch_26.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_27_links : branch_27.allP (Node.linked primeIndex)=true :=
  @forkOK branch_25 branch_26 center_27 (Node.linked primeIndex) branch_25_links (by decide +kernel) branch_26_links
theorem branch_28_links : branch_28.allP (Node.linked primeIndex)=true :=
  @forkOK branch_24 branch_27 center_28 (Node.linked primeIndex) branch_24_links (by decide +kernel) branch_27_links
theorem branch_29_links : branch_29.allP (Node.linked primeIndex)=true :=
  @forkOK branch_21 branch_28 center_29 (Node.linked primeIndex) branch_21_links (by decide +kernel) branch_28_links
theorem branch_30_links : branch_30.allP (Node.linked primeIndex)=true :=
  @forkOK branch_14 branch_29 center_30 (Node.linked primeIndex) branch_14_links (by decide +kernel) branch_29_links
theorem branch_31_links : branch_31.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_32_links : branch_32.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_33_links : branch_33.allP (Node.linked primeIndex)=true :=
  @forkOK branch_31 branch_32 center_33 (Node.linked primeIndex) branch_31_links (by decide +kernel) branch_32_links
theorem branch_34_links : branch_34.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_35_links : branch_35.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_36_links : branch_36.allP (Node.linked primeIndex)=true :=
  @forkOK branch_34 branch_35 center_36 (Node.linked primeIndex) branch_34_links (by decide +kernel) branch_35_links
theorem branch_37_links : branch_37.allP (Node.linked primeIndex)=true :=
  @forkOK branch_33 branch_36 center_37 (Node.linked primeIndex) branch_33_links (by decide +kernel) branch_36_links
theorem branch_38_links : branch_38.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_39_links : branch_39.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_40_links : branch_40.allP (Node.linked primeIndex)=true :=
  @forkOK branch_38 branch_39 center_40 (Node.linked primeIndex) branch_38_links (by decide +kernel) branch_39_links
theorem branch_41_links : branch_41.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_42_links : branch_42.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_43_links : branch_43.allP (Node.linked primeIndex)=true :=
  @forkOK branch_41 branch_42 center_43 (Node.linked primeIndex) branch_41_links (by decide +kernel) branch_42_links
theorem branch_44_links : branch_44.allP (Node.linked primeIndex)=true :=
  @forkOK branch_40 branch_43 center_44 (Node.linked primeIndex) branch_40_links (by decide +kernel) branch_43_links
theorem branch_45_links : branch_45.allP (Node.linked primeIndex)=true :=
  @forkOK branch_37 branch_44 center_45 (Node.linked primeIndex) branch_37_links (by decide +kernel) branch_44_links
theorem branch_46_links : branch_46.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_47_links : branch_47.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_48_links : branch_48.allP (Node.linked primeIndex)=true :=
  @forkOK branch_46 branch_47 center_48 (Node.linked primeIndex) branch_46_links (by decide +kernel) branch_47_links
theorem branch_49_links : branch_49.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_50_links : branch_50.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_51_links : branch_51.allP (Node.linked primeIndex)=true :=
  @forkOK branch_49 branch_50 center_51 (Node.linked primeIndex) branch_49_links (by decide +kernel) branch_50_links
theorem branch_52_links : branch_52.allP (Node.linked primeIndex)=true :=
  @forkOK branch_48 branch_51 center_52 (Node.linked primeIndex) branch_48_links (by decide +kernel) branch_51_links
theorem branch_53_links : branch_53.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_54_links : branch_54.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_55_links : branch_55.allP (Node.linked primeIndex)=true :=
  @forkOK branch_53 branch_54 center_55 (Node.linked primeIndex) branch_53_links (by decide +kernel) branch_54_links
theorem branch_56_links : branch_56.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_57_links : branch_57.allP (Node.linked primeIndex)=true := by decide +kernel
theorem branch_58_links : branch_58.allP (Node.linked primeIndex)=true :=
  @forkOK branch_56 branch_57 center_58 (Node.linked primeIndex) branch_56_links (by decide +kernel) branch_57_links
theorem branch_59_links : branch_59.allP (Node.linked primeIndex)=true :=
  @forkOK branch_55 branch_58 center_59 (Node.linked primeIndex) branch_55_links (by decide +kernel) branch_58_links
theorem branch_60_links : branch_60.allP (Node.linked primeIndex)=true :=
  @forkOK branch_52 branch_59 center_60 (Node.linked primeIndex) branch_52_links (by decide +kernel) branch_59_links
theorem branch_61_links : branch_61.allP (Node.linked primeIndex)=true :=
  @forkOK branch_45 branch_60 center_61 (Node.linked primeIndex) branch_45_links (by decide +kernel) branch_60_links
theorem branch_62_links : branch_62.allP (Node.linked primeIndex)=true :=
  @forkOK branch_30 branch_61 center_62 (Node.linked primeIndex) branch_30_links (by decide +kernel) branch_61_links
theorem certified_prime : ∀ n : ℕ, available primeIndex n=true → n.Prime :=
  tree_sound primeIndex branch_62_numerical branch_62_links
end SolverBPrimorialCert

namespace SolverBElliptic
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

structure J (R : Type*) where
  x : R
  y : R
  z : R
deriving DecidableEq

def curve {K : Type*} [Field K] (a b : K) : WeierstrassCurve.Affine K := ⟨0,0,0,a,b⟩

def jd {R : Type*} [CommRing R] (a : R) (p : J R) : J R :=
  let m := 3*p.x^2+a*p.z^4
  let s := 4*p.x*p.y^2
  let x := m^2-2*s
  ⟨x,m*(s-x)-8*p.y^4,2*p.y*p.z⟩

def ja {R : Type*} [CommRing R] (u v : R) (p : J R) : J R :=
  let h := u*p.z^2-p.x
  let t := v*p.z^3-p.y
  let c := p.x*h^2
  let x := t^2-h^3-2*c
  ⟨x,t*(c-x)-p.y*h^3,p.z*h⟩

section Group
variable {K : Type*} [Field K] [DecidableEq K] {a b : K}
abbrev EP (a b : K) := (curve a b).Point
def represents (p : J K) (P : EP a b) : Prop :=
  ∃ x y, ∃ h : (curve a b).Nonsingular x y, P=.some x y h ∧ p.x=x*p.z^2 ∧ p.y=y*p.z^3

lemma rep_initial {x y : K} (h : (curve a b).Nonsingular x y) :
    represents (⟨x,y,1⟩ : J K) (.some x y h) := ⟨x,y,h,rfl,by simp,by simp⟩

lemma rep_double {p : J K} {P : EP a b} (rp : represents p P)
    (nz : (jd a p).z≠0) : represents (jd a p) (P+P) := by
  obtain ⟨x,y,h,rfl,hx,hy⟩ := rp
  let W := curve a b
  let L := W.slope x x y y
  have non : 2*y≠0 := by
    intro z
    apply nz
    simp only [jd,hy]
    linear_combination p.z^4*z
  have yn : y≠W.negY x y := by
    simp only [W,curve,negY,zero_mul,sub_zero]
    intro e
    exact non (by linear_combination e)
  have ls : L*(2*y)=3*x^2+a := by
    dsimp [L]
    rw [W.slope_of_Y_ne rfl yn]
    simp only [W,curve,negY,zero_mul,mul_zero,add_zero,zero_add,sub_zero,sub_neg_eq_add]
    rw [←two_mul,div_mul_cancel₀ _ non]
  let X := W.addX x x L
  let Y := W.addY x x y L
  have XX : X=L^2-x-x := by simp [X,W,curve]
  have YY : Y=L*(x-X)-y := by simp [W,curve,Y,X,addY,negY,negAddY]; ring
  have dm : 3*p.x^2+a*p.z^4=L*(jd a p).z := by
    simp only [jd,hx,hy]
    linear_combination -p.z^4*ls
  have ds : 4*p.x*p.y^2=x*(jd a p).z^2 := by simp only [jd,hx,hy]; ring
  have dy : 8*p.y^4=y*(jd a p).z^3 := by simp only [jd,hy]; ring
  have ox : (jd a p).x=X*(jd a p).z^2 := by
    change (3*p.x^2+a*p.z^4)^2-2*(4*p.x*p.y^2)=_
    rw [dm,ds,XX]; ring
  have oy : (jd a p).y=Y*(jd a p).z^3 := by
    change (3*p.x^2+a*p.z^4)*(4*p.x*p.y^2-(jd a p).x)-8*p.y^4=_
    rw [dm,ds,ox,dy,YY]; ring
  exact ⟨X,Y,_,add_self_of_Y_ne yn,ox,oy⟩

lemma rep_add {p : J K} {P : EP a b} {u v : K}
    (hbase : (curve a b).Nonsingular u v) (rp : represents p P)
    (nz : (ja u v p).z≠0) : represents (ja u v p) (P+.some u v hbase) := by
  obtain ⟨x,y,h,rfl,hx,hy⟩ := rp
  let W := curve a b
  let L := W.slope x u y v
  have neq : x≠u := by
    intro e
    apply nz
    simp [ja,hx,e]
  have ls : L*(u-x)=v-y := by
    dsimp [L]
    rw [W.slope_of_X_ne neq]
    have e := div_mul_cancel₀ (y-v) (sub_ne_zero.mpr neq)
    linear_combination -e
  let X := W.addX x u L
  let Y := W.addY x u y L
  have XX : X=L^2-x-u := by simp [X,W,curve]
  have YY : Y=L*(x-X)-y := by simp [W,curve,Y,X,addY,negY,negAddY]; ring
  have dt : v*p.z^3-p.y=L*(ja u v p).z := by
    simp only [ja,hx,hy]
    linear_combination -p.z^3*ls
  have dc : p.x*(u*p.z^2-p.x)^2=x*(ja u v p).z^2 := by simp only [ja,hx]; ring
  have dh : (u*p.z^2-p.x)^3=(u-x)*(ja u v p).z^2 := by simp only [ja,hx]; ring
  have dy : p.y*(u*p.z^2-p.x)^3=y*(ja u v p).z^3 := by simp only [ja,hx,hy]; ring
  have ox : (ja u v p).x=X*(ja u v p).z^2 := by
    change (v*p.z^3-p.y)^2-(u*p.z^2-p.x)^3-2*(p.x*(u*p.z^2-p.x)^2)=_
    rw [dt,dh,dc,XX]; ring
  have oy : (ja u v p).y=Y*(ja u v p).z^3 := by
    change (v*p.z^3-p.y)*(p.x*(u*p.z^2-p.x)^2-(ja u v p).x)-p.y*(u*p.z^2-p.x)^3=_
    rw [dt,dc,ox,dy,YY]; ring
  exact ⟨X,Y,_,add_of_X_ne neq,ox,oy⟩
end Group
end SolverBElliptic

namespace SolverBElliptic
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

def run {R : Type*} [CommRing R] (a u v : R) : List Bool → J R → J R
  | [], p => p
  | bit::bs, p => run a u v bs (if bit then ja u v (jd a p) else jd a p)

def scalar (bs : List Bool) (k : ℕ) : ℕ :=
  bs.foldl (fun t bit => if bit then 2*t+1 else 2*t) k

lemma run_zero {R : Type*} [CommRing R] (a u v : R) (bs : List Bool) (p : J R)
    (z : p.z=0) : (run a u v bs p).z=0 := by
  induction bs generalizing p with
  | nil => exact z
  | cons bit bs ih =>
    apply ih
    cases bit <;> simp [jd,ja,z]

lemma run_rep {K : Type*} [Field K] [DecidableEq K] {a b u v : K}
    (hbase : (curve a b).Nonsingular u v) (bs : List Bool) (k : ℕ) (p : J K)
    (rp : represents p (k • (some u v hbase))) (nz : (run a u v bs p).z≠0) :
    represents (run a u v bs p) ((scalar bs k) • (some u v hbase)) := by
  induction bs generalizing k p with
  | nil => exact rp
  | cons bit bs ih =>
    cases bit with
    | false =>
      have out : (jd a p).z≠0 := fun h => nz (run_zero a u v bs _ h)
      have rd := rep_double rp out
      change represents (run a u v bs (jd a p)) ((scalar bs (2*k)) • _)
      apply ih _ _ _ nz
      simpa [two_mul,add_nsmul] using rd
    | true =>
      have out : (ja u v (jd a p)).z≠0 := fun h => nz (run_zero a u v bs _ h)
      have mid : (jd a p).z≠0 := fun h => out (by simp [ja,h])
      have rd := rep_add hbase (rep_double rp mid) out
      change represents (run a u v bs (ja u v (jd a p))) ((scalar bs (2*k+1)) • _)
      apply ih _ _ _ nz
      simpa [two_mul,add_nsmul] using rd

def mapJ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : J R) : J S :=
  ⟨f p.x,f p.y,f p.z⟩

lemma map_run {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a u v : R) (bs : List Bool) (p : J R) :
    mapJ f (run a u v bs p)=run (f a) (f u) (f v) bs (mapJ f p) := by
  have f2 : f (2:R)=(2:S) := by simpa only [Nat.cast_ofNat] using (map_natCast f 2)
  have f3 : f (3:R)=(3:S) := by simpa only [Nat.cast_ofNat] using (map_natCast f 3)
  have f4 : f (4:R)=(4:S) := by simpa only [Nat.cast_ofNat] using (map_natCast f 4)
  have f8 : f (8:R)=(8:S) := by simpa only [Nat.cast_ofNat] using (map_natCast f 8)
  induction bs generalizing p with
  | nil => rfl
  | cons bit bs ih =>
    cases bit <;> simp only [run,Bool.false_eq_true,if_false,if_true,ih] <;>
      congr 1 <;> simp [mapJ,ja,jd,f2,f3,f4,f8]

lemma reset_rep {K : Type*} [Field K] [DecidableEq K] {a b u v : K} {P : EP a b} {p : J K}
    (h : represents p P) (nz : p.z≠0) (hx : p.x=u*p.z^2) (hy : p.y=v*p.z^3) :
    represents (⟨u,v,1⟩ : J K) P := by
  obtain ⟨x,y,hp,rfl,cx,cy⟩ := h
  have ex : x=u := mul_right_cancel₀ (pow_ne_zero _ nz) (cx.symm.trans hx)
  have ey : y=v := mul_right_cancel₀ (pow_ne_zero _ nz) (cy.symm.trans hy)
  subst u; subst v
  exact rep_initial hp

lemma order_bound {r : ℕ} [Fact r.Prime] (a b : ZMod r) (P : EP a b) :
    addOrderOf P ≤ 2*r+1 := by

  let key : EP a b → Option (ZMod r × Bool)
    | .zero => none
    | .some x y _ => some (x,decide (y.val≤(-y).val))
  have ki : Function.Injective key := by
    intro p q eq
    cases p with
    | zero => cases q <;> simp_all [key]
    | some x y hp =>
      cases q with
      | zero => simp [key] at eq
      | some u v hq =>
        have raw : (x,decide (y.val≤(-y).val))=(u,decide (v.val≤(-v).val)) := Option.some.inj eq
        have xx := congrArg Prod.fst raw
        change x=u at xx
        subst u
        have byy := congrArg Prod.snd raw
        change decide (y.val≤(-y).val)=decide (v.val≤(-v).val) at byy
        have s1 := ((curve a b).equation_iff _ _).mp hp.1
        have s2 := ((curve a b).equation_iff _ _).mp hq.1
        simp only [curve,zero_mul,add_zero,zero_add] at s1 s2
        have sy : y=v := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp (s1.trans s2.symm) with same | opp
          · exact same
          · rw [opp,neg_neg] at byy
            have iff : (-v).val≤v.val ↔ v.val≤(-v).val := by simpa only [decide_eq_decide] using byy
            exact opp.trans (ZMod.val_injective _ (by omega))
        subst v
        rfl
  let f (i : Fin (addOrderOf P)) := key (i.val • P)
  have inj : Function.Injective f := fun i j eq =>
    Fin.ext (nsmul_injOn_Iio_addOrderOf i.isLt j.isLt (ki eq))
  have card := Fintype.card_le_of_injective f inj
  simpa [mul_comm] using card
end SolverBElliptic

namespace SolverBElliptic
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

abbrev XY := ℕ × ℕ
abbrev Block := ℕ × XY

def lowBits : ℕ → ℕ → List Bool
  | 0,_ => []
  | k+1,w => if w≤1 then [] else decide (w%2=1)::lowBits k (w/2)
def wordBits (w : ℕ) := (lowBits w.log2 w).reverse

def initial {R : Type*} [CommRing R] (s : XY) : J R := ⟨s.1,s.2,1⟩

def endpoint (n a u v : ℕ) (s : XY) (word : ℕ) : J (ZMod n) :=
  run (a:ZMod n) u v (wordBits word) (initial s)

def blockOK (n a u v : ℕ) (s : XY) (c : Block) : Bool :=
  let e := endpoint n a u v s c.1
  decide (e.z.val.Coprime n ∧ e.x=(c.2.1:ZMod n)*e.z^2 ∧ e.y=(c.2.2:ZMod n)*e.z^3)

def chainOK (n a u v q : ℕ) : List Block → XY → ℕ → Bool
  | [],s,k => decide (k+1=q ∧ (s.1:ZMod n)=u ∧ (s.2:ZMod n)+v=0)
  | c::cs,s,k => blockOK n a u v s c && chainOK n a u v q cs c.2 (scalar (wordBits c.1) k)

def curveOK (n a b u v q : ℕ) (cs : List Block) : Bool :=
  decide (1<n ∧ 4*n<(q-1)^2 ∧ (2*v).Coprime n ∧
    (v:ZMod n)^2=(u:ZMod n)^3+a*u+b) && chainOK n a u v q cs (u,v) 1

lemma coprime_nonzero {n r h : ℕ} (pr : r.Prime) (rd : r∣n) (hc : h.Coprime n) : (h:ZMod r)≠0 := by
  intro e
  have dv := (ZMod.natCast_eq_zero_iff h r).mp e
  exact pr.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd dv rd)

lemma block_sound {n r : ℕ} [NeZero n] [Fact r.Prime] (rd : r∣n)
    (a b u v : ℕ) (pb : (curve (a:ZMod r) b).Nonsingular u v)
    (s : XY) (c : Block) (k : ℕ)
    (rp : represents (initial s) (k • (some _ _ pb))) (ok : blockOK n a u v s c=true) :
    represents (initial c.2) ((scalar (wordBits c.1) k) • (some _ _ pb)) := by
  let f := ZMod.castHom rd (ZMod r)
  let e := endpoint n a u v s c.1
  obtain ⟨cop,xx,yy⟩ := of_decide_eq_true ok
  have val : (e.z.val:ZMod r)=f e.z := by
    simpa only [map_natCast] using congrArg f (ZMod.natCast_zmod_val e.z)
  have nz : (mapJ f e).z≠0 := by
    change f e.z≠0
    rw [←val]
    exact coprime_nonzero (Fact.out : r.Prime) rd cop
  have xeq : (mapJ f e).x=(c.2.1:ZMod r)*(mapJ f e).z^2 := by
    simpa only [mapJ,map_mul,map_pow,map_natCast] using congrArg f xx
  have yeq : (mapJ f e).y=(c.2.2:ZMod r)*(mapJ f e).z^3 := by
    simpa only [mapJ,map_mul,map_pow,map_natCast] using congrArg f yy
  have mapped : mapJ f e=run (a:ZMod r) u v (wordBits c.1) (initial s) := by
    change mapJ f (run _ _ _ _ _) = _
    rw [map_run]
    simp [mapJ,initial]
  have rep := run_rep pb (wordBits c.1) k (initial s) rp (mapped ▸ nz)
  exact reset_rep (mapped ▸ rep : represents (mapJ f e) _) nz xeq yeq

lemma chain_sound {n r : ℕ} [NeZero n] [Fact r.Prime] (rd : r∣n)
    (a b u v q : ℕ) (pb : (curve (a:ZMod r) b).Nonsingular u v)
    (cs : List Block) (s : XY) (k : ℕ) (rp : represents (initial s) (k • (some _ _ pb)))
    (ok : chainOK n a u v q cs s k=true) : q • (some _ _ pb)=0 := by
  induction cs generalizing s k with
  | nil =>
    let f := ZMod.castHom rd (ZMod r)
    obtain ⟨endK,endX,endY⟩ := of_decide_eq_true ok
    have X : (s.1:ZMod r)=u := by simpa only [map_natCast] using congrArg f endX
    have Y : (s.2:ZMod r)+v=0 := by simpa only [map_natCast,map_add,_root_.map_zero] using congrArg f endY
    obtain ⟨x,y,h,e,xx,yy⟩ := rp
    simp only [initial,one_pow,mul_one] at xx yy
    rw [←endK,succ_nsmul,e]
    apply add_of_Y_eq (xx.symm.trans X)
    simp only [curve,negY,zero_mul,sub_zero]
    rw [←yy]
    exact eq_neg_of_add_eq_zero_left Y
  | cons c cs ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact ih c.2 _ (block_sound rd a b u v pb s c k rp one) rest

theorem elliptic_prime {n q a b u v : ℕ} {cs : List Block} (qp : q.Prime)
    (check : curveOK n a b u v q cs=true) : n.Prime := by
  obtain ⟨base,chain⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨n2,size,unit,eq⟩ := of_decide_eq_true base
  let : NeZero n := ⟨by omega⟩
  by_contra cmp
  let r := n.minFac
  have pr : r.Prime := Nat.minFac_prime (by omega)
  let : Fact r.Prime := ⟨pr⟩
  let : Fact q.Prime := ⟨qp⟩
  have rd : r∣n := Nat.minFac_dvd _
  let f := ZMod.castHom rd (ZMod r)
  have E : (v:ZMod r)^2=(u:ZMod r)^3+a*u+b := by
    simpa only [map_natCast,map_pow,map_add,map_mul] using congrArg f eq
  have nz := coprime_nonzero pr rd unit
  push_cast at nz
  have pb : (curve (a:ZMod r) b).Nonsingular u v := by
    rw [nonsingular_iff']
    refine ⟨?_,Or.inr ?_⟩
    · simpa [equation_iff,curve] using E
    · simpa [curve] using nz
  let P : EP (a:ZMod r) b := some _ _ pb
  have zero : q • P=0 := chain_sound rd a b u v q pb cs (u,v) 1
    (by simpa only [one_nsmul,initial] using rep_initial pb) chain
  have np : P≠0 := by
    change Point.some _ _ pb ≠ Point.zero
    intro e; cases e
  have order : addOrderOf P=q := addOrderOf_eq_prime zero np
  have bd := order_bound (r:=r) (a:ZMod r) (b:ZMod r) P
  rw [order] at bd
  have small : r^2≤n := Nat.minFac_sq_le_self (by omega) cmp
  have diff : q-1≤2*r := by omega
  nlinarith [Nat.pow_le_pow_left diff 2]

end SolverBElliptic

namespace SolverBElliptic
open SolverBPrimorialCert

def trace_0 : List Block := [
  (86,15385818432247429,10948464177141380),
  (67,13834056851066416,2921152454975965),
  (66,7870484950873579,16239599215154029),
  (73,7082857687469768,5858113589217351),
  (123,16000796342051627,11343031310341971),
  (2,10530403722527792,7841788353648056)]
theorem elliptic_0 : Nat.Prime 17026160449094593 :=
  @elliptic_prime _ 2887271671 0 125 10530403722527792 9184372095446537 trace_0
    (certified_prime 2887271671 (by decide +kernel)) (by decide +kernel)

def trace_1 : List Block := [
  (120,113631306608771986093262199,246583305265953273488528731),
  (126,161158170691381924090377474,554859503493676329368662612),
  (102,374833608485625393293307748,379248330336237396973487033),
  (95,382169062050096150736422444,449658236540359290720647856),
  (74,127323865381993185637461795,131146248064950887035939842),
  (122,20122360372597188911416977,93363157147337589743586023),
  (96,468000822603179269821425854,532676172304030319783699828),
  (94,295488907030432826906895424,575565618076480999124299399),
  (32,228558022414985706855814563,278639670582212878171126224)]
theorem elliptic_1 : Nat.Prime 583726614422230733618489653 :=
  @elliptic_prime _ 17026160449094593 0 8 228558022414985706855814563 305086943840017855447363429 trace_1
    elliptic_0 (by decide +kernel)

def trace_2 : List Block := [
  (120,851517834521935815894304308842808679711,1354301353126829846907517102538349219909),
  (109,1832247248561987129610782981547902508189,2436050191724049145885805261629761274512),
  (99,532676226274412564757605950911682374731,2581207736400619602094848158775797507728),
  (107,2481583453892064992699017461761132686797,2277506420525362314593182200222225906716),
  (75,803515308299030488137552813503993884467,724046459582813720135309212527171686825),
  (75,2394370813327344348131699336049526732589,275598215909933250999656405799583966397),
  (103,175302634405146909812085221212397946151,321441108208478888245707512596460909868),
  (67,2153271097346350632553186836611462054061,96014180863101424208699802993200319393),
  (115,1812581383363475812146011284232358759030,1495599233115328988892058257474738837759),
  (127,831987557703471148718023169967459547703,1883418404294933709135967941515846789232),
  (84,143594318758794239417220027124954568616,129535583238628633447794746403910047834),
  (109,1524120041621309125167632974175359290908,473660691902996029065046809364196058383),
  (74,1563432713202896365765354547952371642456,2361719048307542966282636642310776163696),
  (83,1450037255626627005323021161783364512453,840006498399571583291229819533207854836),
  (20,1864855199780936702518868405589228863276,2610391374031974748380541929894474446116)]
theorem elliptic_2 : Nat.Prime 2614460717606903975463036288716501857813 :=
  @elliptic_prime _ 583726614422230733618489653 0 1 1864855199780936702518868405589228863276 4069343574929227082494358822027411697 trace_2
    elliptic_1 (by decide +kernel)

def trace_3 : List Block := [
  (122,15088886970431662026409300689531308926639893,29098020122803421384440481461514934468524293),
  (123,25616042883852555861803000555579962336770587,5738666441746842780906278871989924541480175),
  (102,12523061275485932874436259276838017508638713,23428842220360431383931707197638066360613439),
  (116,18713132217689761425095342327228672519366457,23080593876545542536548264689873740062681673),
  (88,14310698499130239388217001478854311038905024,12853561457880826965578518531754204922657182),
  (86,13779148624877114284694375975488897598994460,25074349791326117975226314230801503595928002),
  (114,21755107678261259529962493592140146778254830,13187478119321626820767031857770889316186392),
  (116,9193480635548437207299260831017116287866428,4552117390255944056798924926095592406052745),
  (114,17010116261409492677708060324576630237521946,17127308188034757249600632260935333190035501),
  (76,19174621324578283713913801375041066819671023,366957017706402925225940455498325846820970),
  (118,4225186161011053902024241130675521799891218,13725803372526053275138614047609391419288906),
  (92,18478772176657540052954681882176699355024028,10842457989584454424328494890108715408036627),
  (98,8587612494193569652646421614852998125675566,27050607168302232210120927828618844290762312),
  (82,19458548044706144531226663501409874670838568,12206448221304866901299171128795088272037579),
  (118,21863112948976711964168277483179394527130256,9772920627683703221685196666746017415039321),
  (110,6257740314517144738939905536669340506751137,7657368635555329498602149255467103604203738),
  (83,27508605250851127017982811444727607595493479,14793917015012062154686952204062419366550244),
  (66,14987597575592080796907335142693744823411398,18806281663235741979452616162070117152386301),
  (110,4936039462208936422847918429708073519766692,31984514402302864682508935423000219769995343),
  (109,35067784295336933342641600750582816994093261,18592649278260686631761470734024735317078109),
  (97,9411026345009402196929418595108777430739649,17672687688764567945241280954598030060811942),
  (20,2422116334866102531845287659876580109329665,10816573235104284986651542341544529402620328)]
theorem elliptic_3 : Nat.Prime 36291329221101434083408918109962722486072769 :=
  @elliptic_prime _ 2614460717606903975463036288716501857813 0 49 2422116334866102531845287659876580109329665 25474755985997149096757375768418193083452441 trace_3
    elliptic_2 (by decide +kernel)

def trace_4 : List Block := [
  (104,395714621486861491157519832087655814576668723049927692254,175688365751372207374870921752361493497955205578759144886),
  (73,301686876061130115619057141873756168834674484746812067430,471983090801876169091807516501522790756662103502157354056),
  (106,216953757400971245860829911891499368908405875008116097359,95820496010261130590037147879635317793327762651405199462),
  (97,134418026540316870704203336578021966453091044117278581976,433622282701235416441794408178586403713165909888065795679),
  (101,397892733605141091447256972081043823337531451618838862407,3117356955795250609849191735930631489191793478586358201),
  (109,151938036571378165129844810486104188240546755927017079319,101651868707254869112807009831827181486263586807955728889),
  (105,7685001103387574308571903232334508402828207059690078951,405133290049960647812623429546480034447091066546488432114),
  (125,509019605386635423796906154087875626840564911102390284118,381428664260286807228169428937562823624794497579331128656),
  (86,24249055173302415139813144788469322690647556787561598139,848419773481073331630897882340322891329484427423917687),
  (103,498541981960591153003704789914473619525647556338229858953,502496991710782101279412497960308408201516483607157994417),
  (65,293581806886146641897053851867061785315992186544351237808,169554236005021627273340490198255650079376042191900057924),
  (84,331089288976371895439234556923522507407121230584699956771,194031434656557171244260360512839101923270642257806631508),
  (101,325052818357739763885551802851615192257839805508308519239,107901259622498121869621144984251264718092725818607219267),
  (66,44445252951245810132364210796765965105570542376931416026,129284449758070334379500116548673013775284489750530136790),
  (81,367230514542697250643640153493690943408738153226054057651,192557064906245921829052214268239098842029276990930643939),
  (90,384832389161039402587794908575888318741740855757367542649,147239697311975654438598712523020500760234299082119579237),
  (120,320639346871566048104148086847234163898128984123788542558,308931653668263842878164352436601458576104166642843589403),
  (104,302466836671655643405746973266437196966858325117414769976,107586529275883585003785289007970199320794770304246934689),
  (73,330399686341351051241237526605366046338366010882626429797,331434500291087528344420703814707148722314291200616571014),
  (70,149301176522035283112904461140960512903887263559771122497,80574222296664866042674152611929177382622673877081552890),
  (122,237838837306703757014464406831444011913807602906802644057,337235465814019936429692698744141720019920582354787447111),
  (83,391966605518693354411019881716819715773100611025646448441,167989341510901042962919908513172098447889324566262039686),
  (87,398500966566481292189089893599971397619750933374210364199,13147352841416241737972315770955117047173760261332837129),
  (64,329719290304592457149607923602021492174649857508343228503,178645713122986159278524659309152677019481505372455998086)]
theorem elliptic_4 : Nat.Prime 536208930818952546123683233591294904729719128440596272229 :=
  @elliptic_prime _ 36291329221101434083408918109962722486072769 0 6 329719290304592457149607923602021492174649857508343228503 357563217695966386845158574282142227710237623068140274143 trace_4
    elliptic_3 (by decide +kernel)

def trace_5 : List Block := [
  (87,317134864350533043806104260306418469489373019737831061377110567,5543054902203546553797519217754573695125181273021582722745377797),
  (94,3924968582096404380658254910801518908169729686533697258124013064,412604231702295229612104071883549104975648863562075768147587841),
  (82,2971596904273696944155584421183770123791017953644846047702011359,4932241532505320588030517608665119909420759402460949870243176867),
  (68,156455220425256895986554149900468697496966315637692108433170303,2031512089650605938717193139495132685924713796471080705495823506),
  (122,4178828841505134976888037474744093418911239302662417133038773674,2118473283708378586162282991341914268815337384420581067544677113),
  (122,1236215248792845481928406744252711251261190932022955289051300827,3228308327692118187107542676604526090820061052795864791700524436),
  (78,3092203370479087988757146565523254943550851947596692790886326246,4257601906080895295373512759923518349962714005782335320680698732),
  (115,2847824099432594699501214378022058035584428189140093761600123085,5471107850059633750463858956496838146321951723716831815651776728),
  (85,335250507946640828838065538731609213539782056405331080887286402,1129779512047626871273889827089700936693951694367722819211216333),
  (124,1441259991592233639266793631549642728445879351669372576221589259,625721631580248813721753751113553493416849762130972644768074901),
  (121,336347019075032910499990716839707298725290555410725277235310168,5944277113525627318713145543418338491631742192236710100574817271),
  (104,4969318646054821852211605801948745695234874358288577885962585704,2729661723474174583965220344124414084938739834668828618547269166),
  (93,293565870542427518429113577875679819087165034302909489993869527,1511662064017049383751093121311741157545847844225023067851925012),
  (92,4704474008022611448383375585030224586291285066417755613431994237,2770140035467455594316542652306685173496769957549066080081827170),
  (103,4093717223047841978584801090906911614562002181953056938038654275,4637596416654101248177514624143408245360641353208281704688742820),
  (74,5652720166416544845914285935330222523275082572254561929382610965,3247551758214996378465506710907809659823668322906403855401962035),
  (82,1696684575826454245987176912666856236900778755344550992451895599,594614993851765775135778071426594670462795494389596562794891358),
  (105,5412070079412230609075477264488257811679018835957631263735876467,4285705995399397198788810153203435386126639875100280255803299579),
  (74,2445046369302560793001562128781037859825428887024326052667777747,5196684327741793537591821560917609497927872324111727016536517775),
  (104,1541709575932971082954465311074256291221284227868086120697844723,4518913092945844698608427251896793412552715891456801311719324355),
  (82,4537646543065266161739554661447047906954749454490875669479956244,4570511505806132482849580352028506439487074216318726379361942294),
  (124,2741351823260517267050021366738148294910740564829736972684462047,779605368256056378626544918859639113801510917106823873156464652),
  (77,4284236863434958742768954290968763031363887046181524483695647025,1059089492198403479422103148713282751890766826125715570491395466),
  (122,2936247755567025756216556403160453808063589078526310641748467350,4381073818298625969491366550640338890644206324496506955663290240),
  (67,3668382598567517619570734683687525123021381796355818660359667243,1984742284811192108936746556012918603735793028772972798902574810),
  (104,1888823574979823484900418354847352187285398321538226301231793092,660856290205761919156683377240436386701918787651340908128851391),
  (80,1934404283553792029349787428515591319086624394694466369551080316,1242293598486190600889132198326913119117131500699829426281279446),
  (70,4995691375372911395722979628936297399324269501847384682233659330,3174642487225160933708327770001664964832497104311093419025376773),
  (76,2336809416342353223035584611087958018748449719505920737678242387,2767380704728669459983155390788911167428592727866710657635213330),
  (84,2275495249976840232191481831573375110866438194086547522986952958,5620971390526098489137440966325975407470992938183309108060413025),
  (89,3579050122690526062907278547399942410852752728671866728422153416,4562790438061024839190942705898539139838631300617606686207567310),
  (4,5976900738739105766579830952346772432869192276700104710607543518,3150740861302450496436944773963943012228838278323361272297164150)]
theorem elliptic_5 : Nat.Prime 5987384526983669602326050425616197085785241468279429268350674057 :=
  @elliptic_prime _ 536208930818952546123683233591294904729719128440596272229 0 49 5976900738739105766579830952346772432869192276700104710607543518 2836643665681219105889105651652254073556403189956067996053509907 trace_5
    elliptic_4 (by decide +kernel)

def trace_6 : List Block := [
  (116,3464195538516144263686558310551843476573413092429329387515683243,5742795021652010223152213561201833056002174029698614537933347915),
  (91,11501976694781842578473611976356642138479388371425964879151104779,24986466802646745897110052985463895786578969841246711345462148681),
  (122,2725064649132793558559328461513894813168519996785429188369638101,36866774986550007530645127958672384285164660869200009612045037147),
  (108,23390201949130101860495659214884809888981981537285179499463281300,9200445497205323653079749870544347964542125534612585689183912994),
  (86,17791452148395910814148269184053577321639101582369205295617196769,31583511908001127215031557933625566491973276881497795257023051577),
  (81,23353004491716849332747149399935666871772907491565431949444277626,33606046685272323622582311816968258864243535062761939036403059849),
  (113,32270860369511604645812808584219751714630503585112785890491707216,33871370874582465311820921175365846090225151384459813591735797719),
  (64,15195192532193804725617921438060852809727265514027299843102496221,6652642937377017920153194394027506544200684132681688103061675809),
  (75,8179475216045965623110303180706800038394619689578709629739879725,4932774298995736288268327696622536010766855812099346237927529614),
  (99,22479759511460844944614641205335713094513448383952355400727767745,23409332253873818011789156364550746743586724558421108808447687924),
  (117,9446403903361211710677989529513219015759722711632752025717435150,27041651687174821158864817214833086339015807149058010738987550302),
  (124,24410603383363413686731223696914982227544253221406245018282514522,25899544163574852474100633892623391576628075119817131279459707394),
  (115,1070126299613337393857677028989685944162507512737032802605183769,8492960378008897341274569323197044307113720301451535684352593053),
  (101,17131935696724084310556430934524296518328688759054921542868744365,15558661567232774950138648308739724569887422827037099106990728114),
  (126,10937792592049461378531127121280424121009489587730036807357525523,15779675027126959973422361762397795570936756276809924424216862482),
  (65,11681708115861789345540462308549420410974716349122165819856658702,16952865389655966180383253395473474582872721708100920072889719343),
  (96,5054679747221229137798579409335902307831911122281797800598111602,7276747829255015717930034309972697402592331087107316636123388665),
  (87,33562330116804107791939602236857811127606463040540717734978533152,7940033043529894526777847547660372988426964827042195245499320882),
  (71,22192967340623898936592649127459881979611939818962210818341551993,24494642370255520050404055571800764021741779821743718782793815469),
  (117,10318908001051607242906441226232480415726735327677180978068505589,22874981894170234123767235720777511382056913603098083027083707360),
  (67,978696227940820366114162122130060954621686212597511437374047456,10463423960916241914942735291682801653691277925033496393836716902),
  (104,21667544944355078887865416699585237182867652894121238078368373097,22317706745026981819381560059536200115722210481742428435588148578),
  (110,23790633202389586913730431318494344306869412531157721156205673830,15986977302993646609657241401243274281584643258416807990983263753),
  (64,3214408454424551515728017030450123053038016848749531702912321442,39332311724022728777695201826218949245135012366642837148401737404),
  (116,21957976401386360162279044362763033659418824565243566230518428192,24548067392793558200433861785728428277584924901905331449462147853),
  (127,12898290405537294622577532775018595468106967853947113795839969803,41161742545775488704551404761056561874571238412891017385751565703),
  (74,40070092857424302363465766793800353544439004415559207020927011133,31045033788281405582198175811326797340412184982780282000943131577),
  (127,18222170330872764032062412731854705421034361976619755072898359294,13793750022524627319729399903675280941819394711014421985581657435),
  (127,19942545099531760703429053533143307364121803814550053668812420253,32268523695361480380513300842020170716595755537824793847826503095),
  (87,26775357659878694708429376871140373465334179925442169572695302146,2548146637537782487055245062190106306847324623864151421381028151),
  (124,19289910804718625006039585060503097475047943840772227208686405518,5813174639386348246842145221025579731800041212376409283904358386),
  (74,21876224538429400929272894427917618885212604819695745140907593090,27208447975236981151853025496716418162066599354632387521080418141),
  (93,11906411481080324628810709510037008256504495117613730971931070664,27659623188827190058291997250491653476941139865094380040944190700),
  (73,36118529803771108580873115065475010562832533557922074844165104736,16390344733365494848865032467902287840729743193791635834818001805),
  (68,781436641858383236806539267374482835245715908936872058723125499,5005952307304399999779769967076568145387002330735461883336370131),
  (2,13710125626849755884960785603162198599652042466265403912616597519,16555626008957116956109398667731269878610128253271731155906664538)]
theorem elliptic_6 : Nat.Prime 41911691688885687216282352979313535335398069551666977024118579561 :=
  @elliptic_prime _ 5987384526983669602326050425616197085785241468279429268350674057 0 7 13710125626849755884960785603162198599652042466265403912616597519 25356065679928570260172954311582265456787941298395245868211915023 trace_6
    elliptic_5 (by decide +kernel)

def trace_7 : List Block := [
  (101,2144044517194335995893502717607169753078769426475698499485784026336219895,1757008111880792086221542279072319224759127155097104164030851047285399628),
  (120,1288659879968526694778773543115858194452353311633051820505529110463153827,1184219502024874747206486698912780787657167862425606629398881987375426302),
  (91,413180148016213852219701902948554377838186298108472347329160038761616376,2201576615416310212666370869123484931965547005212511515879014243783869519),
  (86,1794217369716964926336967711753671364068105772111749747564094039906885084,31770675774436333601486675540851660296852586028843831711763664574771055),
  (115,1205847551286153722444864206598762854335676828312765144641139387419136600,1099304256287009769715595614166050317766819672034511095598202862061468955),
  (95,337196038332772035598059653973660920139776923494611658654674107720984363,801078695966428429868907835904329791030345947037189554777124131131258312),
  (98,306071851013298110713232660699397072836815061821557102183006526104393794,1263759033835684845481221264731336987278651824617812920722893587821269340),
  (120,305688384190237387452505559119488778016536220704484741884378103421802455,1055491259310179273672747489724617317680565984936018420986670519320095426),
  (74,191359767730884185221989719415378893535652079704311330579767830030016903,372780077757167027202068896450212900665857870956172851744250233940752459),
  (71,1615587329892092772630964703476143442404757197120532952096872915667413401,245008563685307588010121710305069358599413402785521971534716978747100124),
  (87,1818040728904279428300454382778056247019517867422510765411997897163804241,1439390372810228266214911038382903994896644001396440499088900885971842199),
  (77,1987791399638961171762802979892713516607586732395373692337755693737906936,809005555400226666038511169381655187907751592704970035731122924633033985),
  (77,2059172350973601720027107290178199504545284818662344927779427289004552303,461235415705571463662210525402751890827487347088048959099509341122882753),
  (73,1591460405711817772674713458947824741155503033580694437577391299588476402,589444063284698475884116986510021602620078252425363322061044163159661320),
  (78,2135979319751988757313451424796683510044597352971084304141393275770004892,632520875474815951771165102038301474356654233030563294124818084061584198),
  (81,2069475033891023054020740478685217169763384480675723330418212338764033558,1566162381233785433737896911981100253608802751269363056654260895290539759),
  (84,154104813164946043744081300661587829812031929669383662629553473355065348,466691337338898677881990496788351236682401851253107758247382568394798370),
  (86,1854198421150336237704465520791434884467512489758765284525709006421195259,2111222714226963706932885579813990989246914461347765569818666344419956005),
  (73,1699230231132037841392377174855677138048732546922418406247550810464728437,1257183634482435518528218431313546149561942689203691545714186173380873974),
  (109,1250211905242047175495992120898225232073558288349316665053725673312862497,2255210212132285842673158497091335194172667048686544374071312855585797371),
  (65,1250434318580856431007666255875937778895993181518839363011892999231935518,1020983123075351032405980605104107941209529771119267815594539435315328766),
  (114,302957579411558749877784383417807962810184894315514289548095359854864821,1592140659269946138338179312022850400051661940512462713544863716500082219),
  (90,1983640749152510498073635004038904735092805668238766338643190824210856469,897387392991696034864491979709258639588724750856067062050201838884473416),
  (74,823247750269181712465603500874803577673938707607375261249180526724946789,2175526270418435025123819923163787350104893219250566323703898700393053184),
  (87,491996957090966460367371791668638778284874341118821211549344227260675037,450282381884018694395395955689239079937247585414823608970414962654241949),
  (101,1927921876762551346136406719123737117664955247176180516010282702944595715,474826737753953639915089944328504529532244267157609369670288754954871729),
  (74,599268103057929249279513648265659168193208399995209402588630046023415577,431932746271527712837375637836592437738873757057847743528092409285757410),
  (71,1962799343149188443409017378861362082360386836201864142718257119670730883,785725607748378079611205674331452823519937889406612053019539398808671060),
  (118,543997957235148316524615562905177228219822958796796403683457522083456755,876903803552285511396861289474401485751046240508628588485548343615638245),
  (75,2116224747587582297021831551612376314004324256332919750171051487774073887,1250461443174299707321868986323911442688720634243833306324669155190804633),
  (92,628914243264060657251114803281354301719281755063526347564357073391666930,1359577965231602599053764069457487290620943710968844768538963258417202348),
  (77,848093535113408675159259875522996177715903282751383715928005742855193365,1569808147859436943423935809538675551386203030852212868886236763987919300),
  (75,472238942692416145651122861687951622400168014400591155668780942685453038,1523630321203612964716769435119333834674238603918797012371483373560958197),
  (88,992010479802789687544267023729936838315864851439980421200127270981070991,1624258344498536925282899235491272527545158823908095931174514854033577569),
  (86,1716035086211793814601083350730377806825836785431954213954581279560735517,1180029386572352611956449574951074249815393613108234920935409119238182357),
  (24,713920892276928744088423837062847465184906398730177094536583696319654524,1041156099847875981970513175490385083015860041304408598286153290197099051)]
theorem elliptic_7 : Nat.Prime 2315795821388660249786666332083702522996894707811474189906568202351669803 :=
  @elliptic_prime _ 41911691688885687216282352979313535335398069551666977024118579561 0 8 713920892276928744088423837062847465184906398730177094536583696319654524 1274639721540784267816153156593317439981034666507065591620414912154570752 trace_7
    elliptic_6 (by decide +kernel)

def trace_8 : List Block := [
  (83,9752492311293697217628295959881598446691483755069965940719015881836768589705772581626065,40792930452720289638806328086272660452292713329563616101533632410379854921327878921482),
  (120,9767280568368584204785669778353132751600617127931293385111807413731965286112549717272102,1625314238076174728001873116551546884153611824415973449647246618558986196137591799812491),
  (102,8307749069298621813869252736841977137192069521501193836565760846681354092890300381090478,9289663965117693043250729711751354499092348535653371050627025501352810831515361916740118),
  (100,2381124899297975141215866602379860594741226850950554158554230185684286514264417041554985,6199137890892276938175438904653807073485591453336732312244497511928008365291383105395991),
  (70,8083301311856849665726277127164275659337813534948537970024320329533682229442757052816559,3577645777590840526852783946178892698127122200583801832878003545237599868078409362772265),
  (119,5982922649476222456278596959876169211304869597100366660786287673518505638681441261805035,8543040658986183119745712273767763736539425708319192283420077761955766321999360757410812),
  (107,7561952978765106682408163799324596316718479126959170517945184333161695003042444196110756,1348381956487699151675384319589904448131067170450129672860157842956268356949495598085767),
  (92,5999077329903835285861262903460643994421078303290690200105009148229756816011023929378535,3916525086665041982829146035167628017002251134557105008391201939993049807040770281077743),
  (114,2583289697846098746471678831464863873265892474512179100214095287159027432671342951180243,677175829778653073383953350717845122609780868860745156232041202816747548387298241593403),
  (83,7197631187986587262968612222035416949342037547541126822408636652264672662965438362866636,6172415483510843593113919038450016573504787949709203141974723544508723149466400081140388),
  (112,9878730518588004574607797939589839193915716322871734392833899799259600925524603225941103,9797283736255802088030675043309449939825215822242365145069216556984475551790509871461264),
  (100,5671726441048547023148124538529981500663751991096415476880464117077235505044876192624593,8626206158899953665283883145741066687349550391418741361932762384666445835439216797112898),
  (68,6101747876274048557384667767025210419793751474175989552137266596809963509532140595157100,3280287261204278532594299204748472996341125078094726222269661524037526916164710887214322),
  (89,9719409259499104878729071245538393835532127717201973765666906510023946260201004323297313,4645350544718758478446045613570570224975772748538917834099104692002539333757449816791798),
  (92,8257176334579043616611287293760447017250826820012394900138667037003579171464069235630998,3427413624703603031459352230813704467483821646478164594354032636505079897514010657049031),
  (110,7007938649174628689778985364190467538870673413257274418682132357165652030993051792036589,4394197989034678165614672057223997981911316891637494791704843239163708152227823076872414),
  (123,651151649735390741691373808858240363378204322166942405434858803987086563071929458447378,3000402757470461309179651693589638748227952819406827341262239130252170659472519111042908),
  (83,7311314181768786661907269074534193721383294718709240227932412046129425932270410136257664,6966086750896489804354971085531305150099984715983273931833795558892930818713052199841409),
  (80,1650493635812834240249398654102015074280304865736448026684306605981359853573973380423015,6190878583430881221338772909168315584876452760688681916264532270623538660507966984942969),
  (100,4567813759303179724261415708989929517525988676842278360021985042655814041738429995732916,234850085259866323805411739133263026594610524314137649305359070698554553378934840280566),
  (69,5724671152560807876217651682101276381152838410340088345087106843366910430586774291568275,9442744076529637953629603643089164582042891371302655862075170229553865915841493369813560),
  (73,4209809043346075864552013163019517349936802973802308101605934764825407460944864621173580,2032272557658617146306987329258597435300975787390983191759002706587746184664590884860208),
  (77,7572351470363218978158713018486928416597744635594652439621915840617205246893350741977447,632614565323530445648446571900430149325478125190380998526022226562594376570492375804235),
  (84,9610245228981668971760296449374956844854843593531504381639099191831781591129962738754188,8517755395966741733783370716648308616124211114677371194978231437953544966310469463516291),
  (101,6235134541264535036649680943397622399915355040949420466576415742576539955683295543240603,8352508506567491848191053541311366198747293910860796195807116819087549779890249362807876),
  (113,4461638337698975459841965828509348938294851023862698794896470219568874231955319136621815,2847341619279745477145420469813441664969920030608311676607520235930511137332037642385216),
  (78,715062560492856216792989895278476981619581736287703577228802897429263001027635736121019,4486522253540970800533618437221993519611574119589694943062351641413386796018659611195764),
  (83,2481788871692180066011292720096470265005234425675664154375995459549488875646004601549291,7927509991737754573429973424378732749635471603170179545144579147690171045578313029461162),
  (123,9152149456143334257224797844529271742096700260896467624724456124712592654730079279391346,3575489147895909133219097410534848389307381424358676554858279954827611832109074927396800),
  (96,7051403983592113546803811280691793031508933321286612738301972243410223991465854303366366,7740880920953588093721784687332140860835552146218878987111275960838305874903992980564280),
  (123,7293894802075574739549359051138513926363481789980371730785458190722151415145197622358663,3143074226035683040392797275404286211751339707540919448693980068623959342373427871677739),
  (69,8014532605269080419344324757424132900296462680218460775317899754158607397923053969035998,1874823470105918948071819331225995880551254607392049360498430807192005735110053330764400),
  (113,3884047423252594733931431038999685442223652368524822594890199365883556616554027628032979,3274859844599370025729334581683940318641448003702600837273496130778201880442274045153544),
  (121,5354853955132088012348106471226154048609259126632926186011022902959715454021460315347323,3536558118252533385690535696552744359414047403758777315500506387937445674813014893595312),
  (64,5449091947962525867793657712953916796357871265525083183619917604485219229171159104862348,2837122443826464973143804406354668593842355847298376723664683812385960022696464076362749),
  (93,5060125526982506683677445721767269155059397378810451645713844854109523416426370103795417,602669083617335483119122674250365996298631467512705774150124337614907266676324897064476),
  (122,9528389125059287845102211694190535750780562445221979489818700817945383063968980241249354,3107755411372796543398975469836740773073401767026607932289076982637996611739769166747273),
  (95,6620471293655718176919121301117557756436373618365246043244670381534467211296289409401814,7077695871106875026373759446278894421530166491257609001002026540916158834222684609275179),
  (72,6186052656661849601920902510881942155162429184456804665105867603879168090539559058344276,1957334606668331882093023684425039379675690748487804239034967743956353804589194337965070),
  (106,8260464580306521169938572978782478664399463096482114035472791476274725226816847022317995,6112596917353531178835098804151718518353198709672482557375555569033211732999925717044088)]
theorem elliptic_8 : Nat.Prime 10017680921700450680255523149483796786085154438333122553055329586220482665393852321048941 :=
  @elliptic_prime _ 2315795821388660249786666332083702522996894707811474189906568202351669803 0 1 8260464580306521169938572978782478664399463096482114035472791476274725226816847022317995 3905084004346919501420424345332078267731955728660639995679774017187270932393926604004853 trace_8
    elliptic_7 (by decide +kernel)

def trace_9 : List Block := [
  (80,13363695172511453048362502683759363329105850208922424548774963386588339538190427815372005787080993979,1415645365028298893403961744671391241143249876887526843418343757114129252215752315873341776952977554),
  (100,26332796451404492714448193562897421531586746704992363609538213362997086826118375285032819573290818271,67651431717825125552120562627592517308826658207233258290864618197276954780470816551491838759988205344),
  (106,72448331008797487159892108818589312372563586983912267492359627875991416813960125194288202577785881658,1099373374835668912136283334485197190138731830348618317891832208687868122164664291274257134319560373),
  (75,59671928567230798427024402827588833787959872671067241970465023850763489481328147723187736592259225880,30111363962194026845172175341808250841541835117623933422181443281121810043700167807709549307169298090),
  (66,46287457333028585200417205215528518284390097497626876215954381872548825679746243682879581842046896528,73289941997665224645196268331084687622480012995677580477432046164752512507426569574362288495309250749),
  (106,63589287900238781579346536771661849337006953835547662222703483933685779375139998930746173763083986378,63700298612758513679979507594049229274030527538934942630207021099058138785908937556783622563867065316),
  (125,68062485804846294491381226178588747421747378389324725704974895074142015773985483615144945179835541558,7836731411334629029821554673826127638004709475630197127653616056690325758168516467506762189627185092),
  (87,41152058831628252407454147912481711705096579783562191816208232301715551966242955157893101908415762915,27622630064878931802787276237578060278573487492338096666345830612313159767355930730420653447728468722),
  (123,48878882330774011598661586986829958057761712970224230332031872244002429929395026568842196257106753488,2843890280096902690917071727257081311048711697184368374508641709754803170404177402557494791310955320),
  (65,24908774536558683606206203673635445667244535337305997203460890245668870357648256850809745865013102617,63757972946190317513851377424581225161932945116222727232824770531143795620516692044136592160470022211),
  (122,37481979341687139946561217392618774182029783617447910166630310996156000761434905820992477722121382887,65650146912791778762098380045260009805931910683852274321906620469142087072097368901485421307552732803),
  (126,63107225313124340638648965160059204139020385681310232566555331566795080080666553096277073101638144225,22690747539067515014791477631178150854815567365690366123322582175276026044226194063809605251576987466),
  (81,32643487451288986130782242964836117514162590986696683046967018263401626598796365968045712537016921597,59999752154515224059369882472316833322757035288696721778214893006040708820978820977011380438715543537),
  (64,50941205739728559453352707027406656540390869124768188269263598833671872173948640666023334937219344926,9732252656899933782721052965221713770574429701183677088787836189123067048338320482609850549915591853),
  (89,38785531560798147875189457973223770722647940107329269432485035176437508388000189602712581012842305025,5227352948886279746653244671447597598845871735699981020241058718673468492911936845559925357416554401),
  (107,34398803137138253826184237689948344843621031565261836639794485706495755304510691995018919493682012440,62827997648202113630862252048029412669137377034954773923462070160401551311925145374021834935835456602),
  (116,14310351671782780306406264539417402138718344700895575866647571141137382759605302052055686857918476133,44183208410372496737573879305974995270584228854426441065873542046841710645762637453982840817757321903),
  (80,68976751189861767366964714162881029094038358460333773122902316511584115374024314452261978491647787187,15180346644078586820608492788970044943705478371284205824194550740566709612791747626409423832418026866),
  (105,60087589737814256493199165549543828300129608538105225182538985241225052494879682992264802529989401214,62502227170495573727552256782815491395261069747683996526138956621062092802012848542611803570078137357),
  (93,71368159018865939528477296303958273105889530660555054638621436728758930897246589245538984184788604379,54793470000205739972013790772949065722153102305667762593104100705273215499820345793164920853201443429),
  (107,43483330119220883692556392500374211262487719755078436715067677149052465098614653317217759572265874152,29832388893021917901034017682755723199865951896838677265202237017462465008661419456960441553813540687),
  (75,2470508515815794128127384627214257040893631489880478321919505901536943316750601163584186177386919056,65737463910027476995894534981530125823702169674075334798993048041604823697356973849119262520531389654),
  (107,6686903961774263645552192608354704618035901766110281968358049828177603944291340773088698177801829480,19135969137872517245252455234610296041337082990076918151681332025113627351780755944982258495477220819),
  (100,65356177984842224735536207454914472071735438870229383468771469040954106509585208963508221029688872212,16897512685210964158059683810153948713597588519392599048190209077744451801476603741462636454707482422),
  (117,16211202432669702094760825437882580515294468769352411725236294494514191409093769061435173369355043551,6815821926398090520871999706329526798498504428721454870358519632680378403574877836576484802108650432),
  (70,63956053600614285261294873892594399631360663684214225371780235440057437450706204014680315092949560260,6397456350767033398596078392043339985116582488798303915469824822867125527749417449604771014207190538),
  (109,58196952726510291285638663870163962432603230305472690418507242924458049791916724771334806833548944159,63738500327715037411545792409939956925980477681533822616458773774184563810425159849626258027713587973),
  (78,2519620889112348767600893919659327504773925587587531319760212435821469557483988818241586667164449558,24871123986639160937385363822054195331917180651352772115015783265378063251931081133468763952909134301),
  (107,53474186574518790607863918961116724008700856641693383708932342460109742364389646441384021533714061554,70474936250985095550805886313727717079776653383719769097611552192418001979002554363222779000104922642),
  (126,49106692165654282267962318498471501746687876258833864512201167320970511540040746200842819254821959323,68177029258893271233227459068336641826217415463699240094406914173851117085250552808421272612836848224),
  (102,66331580519903379813427289850800371195349214865991939188660028641161706275207571526369690079295983619,11274834493459126055720830906687711777846266525445996178303539879987623582424586882825674537020311355),
  (115,9366988723162506624259127624602701079933134475910946570294800760020903913353436990147376433000877680,47344863863410635444998891376414639022535089084535127281734865552934227562686849816360000405651753709),
  (122,29916996773006829390114489612361054765772344133367108559255747603768404528878612246682755640298669875,71640894678285856504074298128635834771071153587652003117275268140309422422316054929845617347215778251),
  (68,15506176401981110850627301220471442456934219868362535082163430654176390090088635710493314990018440424,56688523331684521471457722284596858513340423852792965210551646167591273137537501182172622445293247453),
  (86,23260838099764942671149284928416500147786074769700285694058509472867406263438143118985633203372413353,30723034198775709883360792718468203663964572128273523902720329910126092153321841506943449837242724738),
  (82,42054976582075816342407237064566488175070971977254563639430717115010785358154691429560123613853362654,71527974962039247906044161982521285897251738544240021226606410054760856585323069083256829713122071344),
  (80,25329362424894687872867765243722627995890837795819033292469573313949585590775371799688406970363596520,29154448733821293198291412660277961049674916236149891936081840896373660702982002479002662621069665659),
  (104,8170945243392596966869136641481840843072772152725253862612910492843411163949973662997469262187179555,53457250928530053230775470416794224056196202973073649495398997817740498870268525861364046827960349423),
  (91,68319383944346048580605586147296268383250749635539464311513904005311436137043205640870660225613746950,58617164866309436106249063538819885877216343716827720307581954099529910934944510750560582045156400045),
  (82,17286869163613170422678632472286475255625678469346353301866054928588285008372322914733366160218794521,15124054044373280168923101901411502899112742590205828392011693220554411704874539908071516907089381405),
  (98,51530328649053929392796221367786994250683340275145772145876797861425225694556388522772231644412505437,48686811410242466257386449257127456301189618039117219756369290159556601412571410736995508934175192363),
  (94,60859858443369687914454510100250502058647539747546357730848690781959152135675154292556419961645986353,73831001638029828796205668067035326763973431480827998856492903258437691937608565896356378737213367203),
  (112,1830161425722983651233201241352906185734561490348808945988733402839518022785710519116209139910166078,15279412628120942040518537778577798326989089303987192361238487528216548206429447778615713636530790664),
  (93,15734540963872998147376850255328398006797258538463926453242415758109289875816812401605806742549119360,42416994547270986453482280274703408931997444084979396557856842888609493169507010924952510046902122240),
  (100,59527378586953934141216257040044247570583190233451622794426732704294892474412959679376695422750531209,54621088041724453212296709603412518109426844059289115711331973960339146285855368487928038559570597007),
  (91,24927608549322715875368867852311224930114836224211205126235333869755261669721947525194676900099369748,40397436774685699583410787739359942485807278181779638893989439792153818467642336307395764022735147099),
  (74,37605642474267567778017743839360625071693387964714499890830241268176372611455987719462731743728599172,10393092452617348737422010750496169538430797530453580198771794783208675735801129272068271550947806415),
  (86,55170594858531731642746945209419885835988173034648808620568673571028000709525720691254737182417696873,44137847530683122180634764471851640366579578722739600818362478210877054341530731305756877889386912928),
  (28,36951350422075563708094532722811408118667904667959503940532334339002527706720725849897315002873032487,22394231277348894723039200061338077181281311787723799457301919873384571893531115439699681565309492987)]
theorem elliptic_9 : Nat.Prime 74083532270028058728868184050664447616749691665361059449213147694360542783696475184111480576873353143 :=
  @elliptic_prime _ 10017680921700450680255523149483796786085154438333122553055329586220482665393852321048941 32412589387679970321391264598697187798573210796259918327672161450160605184601240422504116343518988394 64825178775359940642782529197394375597146421592519836655344322900321210369202480845008232687037976788 36951350422075563708094532722811408118667904667959503940532334339002527706720725849897315002873032487 51689300992679164005828983989326370435468379877637259991911227820975970890165359744411799011563860156 trace_9
    elliptic_8 (by decide +kernel)

def trace_10 : List Block := [
  (67,244153773192793462961586486970667302541313464508433972379943350613647067610066671947331847103371604008500922059397,8977676416640963906159784673225615312304308283171558008220038756089371275694973793000977809240912414861085179578590),
  (111,17743835017909692448060488732363381278850670893408119055042892561683690573911004249321574184335950354797907667507364,8102575207722814261967466562923456647702343864084134968661163017930751701080144217362584813129521979157419900868715),
  (92,19250115426765590913879798502182037168431417169459348168472230423623558801676070221835585919448349075442222045164242,19392899599480779190503375657213304376529560865426011353266393874458588113459975454942108736352266521707882947004196),
  (70,9263338778078775901006781828631942643026123731102289031261724743964891676094942753336620487473458578484775516338461,8130754093174280751838431053712276815791237876327816066125793727493924166764487527376108294643740432795901710330224),
  (77,23365068275745496741666234392700920795760803307945458435318949721567201055143943030414553861596680697641290342470839,2424913748532487045419572264179417480226359019387937198962852291215291385761329393314542055108520240673908803181843),
  (94,17307265308820481615778902318639304835885613712220380853772281545625422512578994661121812631135414211867803134464407,1217826805098768540342215739143333225088959779461973769887998899587931017728110203112103229249857787023842365169646),
  (101,11043477066710059582229382155281333802420127407437508546423533259170256305051760665783621361000434473679041409546073,210535881397983789768503560743561999302878108036021201574406086373511540198865143074709162865086598328396355537127),
  (127,24331268559556327030500025435982847891308457186989315378219651168167705966388938788868328375193220388764255280573901,19361073782969293318693254219152039889004695470895012806399243748973558019638299260027489134116819805869072810766876),
  (88,4702896040884511019939786518886651236292949203990091181826198307550715215467402837275707502175631078957777958898213,1791362618784937695557388609558178954654843124499962328889287901382604264291886282762717411966516648245062931111292),
  (84,22087679225724275273615302515103531852596886521261010821908704821763788936801740309139255512729796774444099420606156,5792183991908278573488808945755405813191430186444846680662001075927575533276084992313540856452409687331122878106835),
  (97,23179032592154473546393563826791135828163716659708273093213128539531498125999647379130067250499202458402008118135041,21539056411896051677301568527379770345325423772822806877563975359106733721343232266965354059951614243804242997018657),
  (88,654419964671293802395019257357231371468862686101232948419346094800138192885143778540670190180114605123470871625299,10773684354484698817581638112465368971506024045429756820052803868142371122850932808942598184259814237631046096082029),
  (74,11228351196218635461966266796964857726562758869211682183014041522597399441906904695969873330744227723502378768385692,22326463261705087518206175736375101626042358278353253237274479113915546158321292244217872448013871008096961850326436),
  (102,13443984435223234818363946224846807547299114384345681995115163151862944530556681770503875198844587191288662321192640,22411044714712601020464242122541408642041571381249721483525141386389977612488955561437271251147404389553905212495359),
  (71,12229269491168412575828292823018297896016596157913526542384252146446437358492684743216145289900042749510301916854029,6749094745086954597236986370994175672231722912485233644152546124277602276580313678090995659813551718764475064329160),
  (111,6557189620334779442169875361303270566466461584913124962518711924628047971749724826362686092451807269412746498821168,16455156421171615488510169159775277220026131635535528993363637415584439080866773289307422419671696725190708958726120),
  (91,23112265668703598255691459275151320918416854019866793530886560552155348175956176832492771490923340968304504417707513,3220319489645226915097076345195378178877294067293418926002656424070942339015707617532398594697889974219843685143413),
  (72,18476318961330214820602063214501348700496218979458184952492858739065203318378644471929785233301851966992605961784817,23407193178446209185800834888327803415162636691937797516075063626504870171924181830094561176002948737609101373866636),
  (124,13274499243213328495581147891062049609453606463426287295568367086980149439807609295550256392440588957982020501691485,2653314971633492747821548051801552312112870674063672542948458582109116879567086271831168462112974161585388502936),
  (119,88162893672004377810909497824416469669463051299594471925043561008333991679458163381951916420281711692291637688109,10885740997489612528270937583311067941409790925560585850188205012171347651074746856435792945252979077418428709552308),
  (96,4878016459171440218052183365118425480114229704407904511399573212718585077962373585284497219130756898009203617545241,20250136768456163344709922753102409119970041575374670765161120470943123350121628880826455868163993498413330193176730),
  (91,16118282508924654054703227577986840452329335844171845521553723955850312518302079205797247197308064535387325705005757,24642181166689104600776477891490300925948767715782754535186471263253064113859001588323721649352249450521932889503791),
  (80,11356067626043602302432160956581745398384204291732414910667900422423424642707918679146872673606145985475130104308343,15043418274853686413353036294899027100475525024455121204478072687743006427953714172915029246052858870612845378921388),
  (104,11303309213006354855735940850246704360577820540502330960608265411027700631376641097234506169430506031293327830693995,21741125456839963516566448855918431658940264505984804605440349175372969250702230628652596179694043732590078162811733),
  (84,1459175134044041184626416933952132048359860465160254873315695337728884942518797375549247741984938986020765647021547,5791755208968261346806354471525639024162794165542439604869190077943768697938946144801802582848134875051737580017021),
  (116,16532552974428180262688526274815366932144307592848892001450172894961620703257893926968691059657297168653400848019262,7477225277283694629461865080654397124381928643682995083010848078574232720472169805526135748270462976607462831935300),
  (98,17605370050753384605765976762695215644979235692578763067114470386668663370206961274265793922464211552550158255288179,24077360446788447962645478785680881499629317698285526829713141736514537784588385010051173205430472982017843752270492),
  (71,13513285813170368670285993726906820841282586193069583267620282099709407113214028657794959449128768587300294575392445,6672813682357205882015592827880811806334583434496570985072277113531671076872858248324332752753034478165751216469000),
  (65,17716320528331025029457151646040949653276949735509567391173469807088570056858577923517510558832019384261855140347202,4527709739091618927548923116578797873833867001364082589681532489573061145190531767936703011658687733677320351062199),
  (104,22893341106560824610170967364238687940212263401290194759459687979181447476219918350961591809074680348631722393395017,2161861006907941362113771503271551302619978570931964031828947041224953836164211464762473718343267615738322849537438),
  (90,20701560425609015234247178453724088373944873612710327225502301977880774018482251761875237422527587841986581211029373,12026368917143112862721653173614801862007916014693474720030047764638483764886555978924138254609788228094092722076287),
  (103,20937600247157234565808194619833822060025857771457294620926825614471664583487344105921759001420879824276558164760785,23691292847974809966809379148153165245220116795690219764835413800405728778274941498464513533399002528015354199664681),
  (103,22937146902505736781807203692632571788450959683058574778487862591587844616100559633912317569985663245700509177110488,2081957835808051574905473884756204362457088017593674471074042030166958392985293619081948138861049183487058666149052),
  (106,11522703273102662110876240072754098720278600289454966943143483369961726438489032348741267067912296143309844432977853,6882811626780981648298057969361326630726862457740642861261451148853716916863435459053263668264996528067102756744264),
  (78,19998044800788950946227867337434474753213963257333317186690497526328555119550287003797280497298724234398233479950541,12023032923679614442612453816649277940513639068719942213723327699206972446739042209843488316962880058568508961278798),
  (77,17841161352831355331986899156359913847581192772760410217410229608160388539373262725181125281061288865840579118717841,13519633798366372749572518230123333499743372651501976461447871819399474119225303110833052648397488513522585617664578),
  (85,13341089842431205958435170795849135604174858984401118328133587330184385578568708066461981571509159885937906831303924,23436978476944991083368028614084921864902130712049244513676325379228948692073595008053304422006768050594244941697156),
  (74,8044528341614105330643177248029415031944976026167323722549402668782174677896706798033086484310022327598210149601335,17823664893967988405569067435009104406067032966736401476529289060862420474190373786831449372518349068874654447998247),
  (87,14627921000511019843854425857283515120206138509247055534833794862238466481668961528476187109491864309045712742025466,11275304473667281280196693285951413931671878761967764705236471949610019392165511454304707840585230021486612722947198),
  (109,5403691894920766931759781519565170862362428171338598885929794976987050091287869112781852414311265969469196854060111,21829878248051130061045355986542005309690079449843368663207123650362862828496475448923116107862262139835802576207662),
  (127,1315927529793502982243930576270649940535252194112504649643326134094401874679895490561021982368191658477261199087851,2719192978444954193378641013029207776287410610499226220028897532253624682017331824149002884620313067048330879620493),
  (118,12169285763893828023863875459277672729300849675773826430897641918607154298431476753737283054351913956153980864736717,13819767231947520745739618533393731750539032631874489021771036972843047774112720004483722946718143708346656622207075),
  (70,11265203113615107780825621210697716609307613116834933121298386256716055880897433177800596477009294917285075411099840,15111017502257098969793409978183735299494713720651643155086575277620886830447769217452445038076305475949797541249188),
  (117,6927201999374242416776200107928787526956004332065977578717874090333503734604886040886246873101800488238363316807356,9739781324214427659651317952898056560367318625167427913456808258321352043318944675765812686110874224354428187976529),
  (107,14144332073550455729057273294421006483865617455676170433628055776381807769066050906170340646069786554092825024407431,8759555629757071994909081869837233573497964001583868060274681502166046057550892249222686918361071840258432963460301),
  (113,16220309189624241525703479227597038704783895783461661960215328275958443594770062712542226173875832211582716460702695,19879869611190251446610015734067036008847566235344634286729019251359396620801424402768048939045025739450427815695034),
  (106,12779921651046499796422181200192751661985595845368971928235565695705261504316149052485771993703001452908189481187087,24330477400770380494619281774188072578681424475701223110066311477467800387522781922000580059737501086472940462058508),
  (88,15963123959590199049853633039770078358918668706821126263902092157244913422586506881240327664810148903259586011660942,13313453851580706399133589056826076285724073553397819897928461461838761038283917270608205102365326521606746704570043),
  (79,11657370199635338921439569715057846333068505627663702733335648025892924156324315735835918170203689714967975187276116,2869731661886593353067155115596641360789637905362169309435730430232432757889150559546414021151220528623905103613047),
  (111,20937554802776547608347174521519013891978654449303683698356671944609791806246274907300222582918389412205028557693618,22580727714720912171597434198009889505060341035606609144995650007880659370973565130446341101089703004505962814386104),
  (109,685136835604706812411069507084069394479956339126327280521751153512022634184316766160076619722294673468977621786403,22256929740669866341448123275271744115631544358443642668765876836639520124964197952700006496160015831449534020267291),
  (85,14619777033581429808269348203083508860813236312536862692326691022041016824701282810553258810269198165145831163267769,19981209527227396397301889464916776233722427206239926418848070609294708739277253988745345741494629657554940134393962),
  (82,21930342868896534526128662764960692969781977085508944876975478997379083926206182594570771065535448822498806663300874,2896119302727597381895824461547098069349078662551151670099884493535221605845707999168675549486162345756468001103281),
  (73,14026325367677711932594189697680919654828636054057621368732737367044559280039498186479817809850546244399785242136081,20088660509365729385152492255200374218782695890437762862073740760684388958344133016103940272170110035112966885964356),
  (125,9959445201031988612647332418035612128887588567802932656085487173895792133107667238564224660393426294432267075751257,19786279101303272301343700029969966581210240989357115798243107384972757163601754282427191273211055210729891715495140),
  (54,5188978191590045903861441322550867215657895543926265450130023152784546512514129418442920058737572607388694664396328,21611290544552916938752089208519944239153696409788282046714075945325558951004245054282583874945830958663091306889286)]
theorem elliptic_10 : Nat.Prime 24647906487116146875861771682315675563826817099958648076517673484322224391122496520816809263018098939581407718708101 :=
  @elliptic_prime _ 74083532270028058728868184050664447616749691665361059449213147694360542783696475184111480576873353143 3228596695543760710862026999839908689734668395026590815562850118992696871108974235311374875908101662619866833383170 10368366626067889432528608560665164314432051296670609902547791240769206044446814997146519671611434088273713795158147 5188978191590045903861441322550867215657895543926265450130023152784546512514129418442920058737572607388694664396328 3036615942563229937109682473795731324673120690170366029803597538996665440118251466534225388072267980918316411818815 trace_10
    elliptic_9 (by decide +kernel)

end SolverBElliptic

namespace SolverBPrimorialTable
open OMA.S_oeis_a238506
def primeTable : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19,
  23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89,
  97, 101, 103, 107, 109, 113, 127, 131,
  137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263,
  269, 271, 277, 281, 283, 293, 307, 311,
  313, 317, 331, 337, 347, 349, 353, 359,
  367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457,
  461, 463, 467, 479, 487, 491, 499, 503,
  509, 521, 523, 541]

def productTable : List ℕ := [
  1, 2, 6, 30, 210, 2310, 30030, 510510,
  9699690, 223092870, 6469693230, 200560490130, 7420738134810, 304250263527210, 13082761331670030, 614889782588491410,
  32589158477190044730, 1922760350154212639070, 117288381359406970983270, 7858321551080267055879090, 557940830126698960967415390, 40729680599249024150621323470, 3217644767340672907899084554130, 267064515689275851355624017992790,
  23768741896345550770650537601358310, 2305567963945518424753102147331756070, 232862364358497360900063316880507363070, 23984823528925228172706521638692258396210, 2566376117594999414479597815340071648394470, 279734996817854936178276161872067809674997230, 31610054640417607788145206291543662493274686990, 4014476939333036189094441199026045136645885247730,
  525896479052627740771371797072411912900610967452630, 72047817630210000485677936198920432067383702541010310, 10014646650599190067509233131649940057366334653200433090, 1492182350939279320058875736615841068547583863326864530410, 225319534991831177328890236228992001350685163362356544091910, 35375166993717494840635767087951744212057570647889977422429870, 5766152219975951659023630035336134306565384015606066319856068810, 962947420735983927056946215901134429196419130606213075415963491270,
  166589903787325219380851695350896256250980509594874862046961683989710, 29819592777931214269172453467810429868925511217482600306406141434158090, 5397346292805549782720214077673687806275517530364350655459511599582614290, 1030893141925860008499560888835674370998623848299590975192766715520279329390, 198962376391690981640415251545285153602734402721821058212203976095413910572270, 39195588149163123383161804554421175259738677336198748467804183290796540382737190, 7799922041683461553249199106329813876687996789903550945093032474868511536164700810, 1645783550795210387735581011435590727981167322669649249414629852197255934130751870910,
  367009731827331916465034565550136732339800312955331782619462457039988073311157667212930, 83311209124804345037562846379881038241134671040860314654617977748077292641632790457335110, 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740190, 4445236185272185438169240794291312557432222642727183809026451438704160103479600800432029464270, 1062411448280052319722448549835623701226301211611796930357321893850294264731624591303255041960530, 256041159035492609053110100510385311995538591998443060216114576417920917800321526504084465112487730, 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230, 16516447045902521732188973253623425320896207954043566485360902980990824644545340710198976591011245999110,
  4343825573072363215565699965702960859395702691913457985649917484000586881515424606782330843435957697765930, 1168489079156465704987173290774096471177444024124720198139827803196157871127649219224446996884272620699035170, 316660540451402206051523961799780143689087330537799173695893334666158783075592938409825136155637880209438531070, 87714969705038411076272137418539099801877190558970371113762453702525982911939243939521562715111692818014473106390, 24647906487115793512432470614609487044327490547070674282967249490409801198254927547005559122946385681862066942895590, 6975357535853769564018389183934484833544679824821000822079731605785973739106144495802573231793827147966964944839451970, 2043779758005154482257388030892804056228591188672553240869361360495290305558100337270153956915591354354320728837959427210, 627440385707582426053018125484090845262177494922473844946893937672054123806336803541937264773086545786776463753253544153470,
  195133959955058134502488637025552252876537200920889365778484014616008832503770745901542489344429915739687480227261852231729170, 61076929465933196099278943388997855150356143888238371488665496574810764573680243467182799164806563626522181311132959748531230210, 19361386640700823163471425054312320082662897612571563761906962414215012369856637179096947335243680669607531475629148240284399976570, 6408618978071972467109041692977377947361419109761187605191204559105169094422546906281089567965658301640092918433248067534136392244670, 2159704595610254721415747050533376368260798239989520222949435936418441984820398307416727184404426847652711313512004598759003964186453790, 749417494676758388331264226535081599786496989276363517363454269937199368732678212673604332988336116135490825788665595769374375572699465130, 261546705642188677527611215060743478325487449257450867559845540208082579687704696223087912212929304531286298200244292923511657074872113330370, 92325987091692603167246758916442447848897069587880156248625475693453150629759757766750033011164044499544063264686235401999614947429856005620610,
  33145029365917644537041586451002838777754047982048976093256545773949681076083753038263261851007891975336318712022358509317861766127318306017798990, 12164225777291775545094262227518041831435735609411974226225152299039532954922737365042617099319896354948428967312205572919655268168725818308532229330, 4537256214929832278320159810864229603125529382310666386381981807541745792186181037160896178046321340395764004807452678699031415026934730229082521540090, 1719620105458406433483340568317543019584575635895742560438771105058321655238562613083979651479555788009994557822024565226932906295208262756822275663694110, 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130, 256201040651931599305382461251925781858847170265198996852091190629324168449027728035542876334984578188245059186229973899465052910204193443350680384306794366570, 101711813138816844924236837117014535397962326595284001750280202679841694874264008030110521904988877540733288496933299638087626005351064797010220112569797363528290, 40786437068665554814618971683922828694582892964708884701862361274616519644579867220074319283900539893834048687270253154873138028145776983601098265140488742774844290,
  16681652761084211919179159418724436936084403222565933843061705761318156534633165693010396587115320816578125913093533540343113453511622786292849190442459895794911314610, 6989612506894284794136067796445539076219364950255126280242854713992307588011296425371356170001319422146234757586190553403764537021369947456703810795390696338067840821590, 2942626865402493898331284542303571951088352644057408163982241834590761494552755795081340947570555476723564832943786222982984870085996747879272304344859483158326560985889390, 1268272178988474870180783637732839510919079989588742918676346230708618204152237747680057948402909410467856442998771862105666479007064598335966363172634437241238747784918327090, 549161853502009618788279315138319508227961635491925683786857917896831682397918944745465091658459774732581839818468216291753585410058971079473435253750711325456377790869635629970, 241082053687382222648054619345722264112075157980955375182430625956709108572686416743259175238063841107603427680307546952079823995015888303888838076396562271875349850191770041556830, 106799349783510324633088196370154963001649294985563231205816767298822135097700082617263814630462281610668318462376243299771362029792038518622755267843677086440779983634954128409675690, 47952908052796135760256600170199578387740533448517890811411728517171138658867337095151452769077564443190074989606933241597341551376625294861617115261811011811910212652094403655944384810,
  21914478980127834042437266277781207323197423785972676100815159932347210367102373052484213915468446950537864270250368491409985088979117759751759021674647632398042967182007142470766583858170, 10102574809838931493563579754057136575994012365333403682475788728812063979234193977195222615030954044197955428585419874540003126019373287245560908992012558535497807870905292679023395158616370, 4677492136955425281519937426128454234685227725149365904986290181439985622385431811441388070759331722463653363435049401912021447346969831994694700863301814601935485044229150510387831958439379310, 2184388827958183606469810778001988127598001347644753877628597514732473285653996655943128229044607914390526120724168070692914015911034911541522425303161947419103871515655013288351117524591190137770, 1046322248591969947499039362662952313119442645521837107384098209556854703828264398196758421712367190993062011826876505861905813621385722628389241720214572813750754455998751365120185294279180075991830, 509558935064289364432032169616857776489168568369134671296055828054188240764364761921821351373922822013621199759688858354748131233614846920025560717744496960296617420071391914813530238313960697008021210, 250193437116566077936127795281877168256181767069245123606363411574606426215303098103614283524596105608688009082007229452181332435704889837732550312412548007505639153255053430173443347012154702230938414110, 124846525121166472890127769845656706959834701767553316679575342375728606681436245953703527478773456698735316531921607496638484885416740029028542605893861455745313937474271661656548230159065196413238268640890,
  62797802135946735863734268232365323600796854989079318289826397214991489160762431714712874321823048719463864215556568570809157897364620234601356930764612312239892910549558645813243759770009793795858849126367670, 31964081287196888554640742530273949712805599189441373009521636182430667982828077742788853029807931798207106885718293402541861369758591699412090677759187666930105491469725350718941073722934985042092154205321144030, 16653286350629578936967826858272727800371717177698955337960772451046378019053428503992992428529932466865902687459230862724309773644226275393699243112536774470584961055726907724568299409649127206930012340972316039630, 8709668761379269784034173446876636639594408083936553641753483991897255703964943107588335040121154680170867105541177741204814011615930342030904704147856733048115934632145172739949220591246493529224396454328521288726490, 4711930799906184953162487834760260422020574773409675520188634839616415335845034221205289256705544681972439104097777157991804380284218315038719444943990492579030720635990538452312528339864352999310398481791730017201031090]

def primeAt (j : ℕ) := primeTable[j]?.getD 0
def productAt (j : ℕ) := productTable[j]?.getD 0

def listed (k : ℕ) := (List.range k).filter (fun p => decide p.Prime)

lemma listed_nth (k i : ℕ) (hi : i < (listed k).length) :
    Nat.nth Nat.Prime i=(listed k)[i]?.getD 0 := by
  induction k generalizing i with
  | zero => simp [listed] at hi
  | succ k ih =>
    by_cases hp : k.Prime
    · have ext : listed (k+1)=listed k ++ [k] := by simp [listed,List.range_succ,hp]
      rw [ext] at hi ⊢
      by_cases old : i < (listed k).length
      · rw [List.getElem?_append_left old]
        exact ih i old
      · have eq : i=(listed k).length := by simp at hi;omega
        rw [eq,List.getElem?_append_right (by rfl),Nat.sub_self]
        have ct : Nat.count Nat.Prime k=(listed k).length := by
          simp only [Nat.count,listed,List.countP_eq_length_filter]
        simpa only [←ct,List.getElem?_cons_zero,Option.getD_some] using Nat.nth_count hp
    · have ext : listed (k+1)=listed k := by simp [listed,List.range_succ,hp]
      rw [ext] at hi ⊢
      exact ih i hi

def tiny : List ℕ := [2,3,5,7,11,13,17,19,23]
def sieve (n : ℕ) := decide (2 ≤ n) && tiny.all (fun p => decide (p=n ∨ n%p≠0))

lemma sieve_correct {n : ℕ} (cap : n < 542) : sieve n=true ↔ n.Prime := by
  constructor
  · intro h
    obtain ⟨ht,all⟩ := Bool.and_eq_true_iff.mp h
    have n2 : 2 ≤ n := of_decide_eq_true ht
    by_contra cmp
    let p := n.minFac
    have prime : p.Prime := Nat.minFac_prime (by omega)
    have bound : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) cmp
    have small : p ≤ 23 := by
      by_contra! large
      have := Nat.pow_le_pow_left (show 24 ≤ p by omega) 2
      omega
    have listed : p ∈ tiny := by
      interval_cases p <;> norm_num [tiny] at *
    rcases of_decide_eq_true (List.all_eq_true.mp all p listed) with eq|nd
    · exact cmp (eq ▸ prime)
    · exact nd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro prime
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true prime.two_le,List.all_eq_true.mpr ?_⟩
    intro p mem
    apply decide_eq_true
    by_cases eq : p=n
    · exact Or.inl eq
    · right
      intro hz
      have p2 : 2 ≤ p := by simp only [tiny,List.mem_cons,List.not_mem_nil,or_false] at mem;omega
      rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero hz) with one|same <;> omega

lemma prime_table_verified : listed 542=primeTable := by
  have eq : listed 542=(List.range 542).filter sieve := by
    apply List.filter_congr
    intro p hp
    exact Bool.eq_iff_iff.mpr (by simpa using (sieve_correct (List.mem_range.mp hp)).symm)
  rw [eq]
  decide +kernel

lemma index_checked {j : ℕ} (hj : j < 100) : Nat.nth Nat.Prime j=primeAt j := by
  have len : (listed 542).length=100 := by rw [prime_table_verified];decide
  simpa only [prime_table_verified,primeAt] using listed_nth 542 j (by omega)

def stepOK (j : ℕ) := decide (productAt (j+1)=productAt j*primeAt j)

lemma table_steps : (List.range 100).all stepOK=true := by decide +kernel

theorem primorial_checked {n : ℕ} (hn : n ≤ 100) : P n=productAt n := by
  induction n with
  | zero =>
    have h : productAt 0=1 := by decide
    simp only [P,Finset.range_zero,Finset.prod_empty,h]
  | succ n ih =>
    have lt : n < 100 := by omega
    have step := of_decide_eq_true (List.all_eq_true.mp table_steps n (List.mem_range.mpr lt))
    rw [show P (n+1)=P n*Nat.nth Nat.Prime n from Finset.prod_range_succ _ n,
      ih (by omega),index_checked lt]
    exact step.symm

def checkedCases (n i : ℕ) : List ℤ :=
  [(productAt i:ℤ)+(productAt n/productAt i:ℕ),(productAt i:ℤ)-(productAt n/productAt i:ℕ),
    (productAt i/2:ℕ)+2*(productAt n/productAt i:ℕ),(productAt i/2:ℕ)-2*(productAt n/productAt i:ℕ)]

lemma cases_checked {n i : ℕ} (hn : n ≤ 100) (hi : i ≤ n) : cases n i=checkedCases n i := by
  simp only [cases,checkedCases,primorial_checked hn,primorial_checked (hi.trans hn)]

theorem positive_of_witness {n i v : ℕ} (lo : 2 ≤ i) (hi : i ≤ n) (cap : n ≤ 100)
    (mem : v∈(checkedCases n i).map Int.natAbs) (pr : v.Prime) : 0 < a n := by
  rw [←cases_checked cap hi] at mem
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp mem
  have inside : z∈(cases n i).filter (fun w => decide w.natAbs.Prime) :=
    List.mem_filter.mpr ⟨hz,decide_eq_true (eq ▸ pr)⟩
  have pos : 0 < ((cases n i).filter (fun w => decide w.natAbs.Prime)).length :=
    List.length_pos_iff.mpr (fun e => by simp [e] at inside)
  exact pos.trans_le (Finset.single_le_sum (f:=fun j => ((cases n j).filter (fun w => decide w.natAbs.Prime)).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨lo,hi⟩))

end SolverBPrimorialTable

namespace SolverBPrimorialHits
open OMA.S_oeis_a238506 SolverBPrimorialCert SolverBPrimorialTable
abbrev Witness := ℕ × ℕ × ℕ
def witnesses : List Witness := [
  (2,2,5),
  (3,2,11),
  (4,3,23),
  (5,3,47),
  (6,4,67),
  (7,5,1597),
  (8,5,1889),
  (9,6,157),
  (10,6,245471),
  (11,7,1040981),
  (12,7,29327117),
  (13,8,41066699),
  (14,9,228831773),
  (15,10,3424929749),
  (16,11,100605225907),
  (17,11,81106375387),
  (18,11,384242535049),
  (19,12,1592433787027),
  (20,12,82607440588229),
  (21,13,438119270334517),
  (22,14,6049489896636073),
  (23,15,614455453505049791),
  (24,15,230134314441637523),
  (25,15,7806570845997239359),
  (26,16,2003792041896864647),
  (27,16,768564699107145167207),
  (28,15,4173717905802258088058477),
  (29,18,63414228318140366065933),
  (30,18,152218745212276781464567),
  (31,19,7347464758922000838552593),
  (32,20,558883396884061395819102307),
  (33,21,20368378152932968337630692081),
  (34,18,170769628465592575902435545032169),
  (35,22,1607894883925128382444350523951),
  (36,22,3147618536577463509257107194023),
  (37,21,868494610475486922332294576083651),
  (38,25,1152783986974695663738700853780687201),
  (39,16,29548091013456961811020327018958146213288527929),
  (40,24,25901932711754250707163073107325037),
  (41,25,2292634234277059228450994070162221983),
  (42,26,232839186090477646894809043989738198023),
  (43,26,107577083795717930442899414166432633581),
  (44,28,1283188213850669838936990757458906602480717),
  (45,27,25619006415528250726207371442259977154749),
  (46,31,4014476939333034246145917753444139554746372084933),
  (47,32,525896479052627737641889824194413576429001827930873),
  (48,29,137243516883538962212131269365143550335507433),
  (49,28,32460021065226305457975289751454680649735513643),
  (50,36,112659767495915588664445118283840100291666270381176160994573),
  (51,26,38179086582051830076801600217739789374727541524108967857),
  (52,31,2536528568643427893643766728558648795764537146587),
  (53,27,10675132077862152227321598813386632944325736054939737215923),
  (54,30,2033097780063032557146580203293491275428425379672194867),
  (55,30,522506121320805269958928302904964034566840399310884837399),
  (56,32,16519961201011688406751070245889848383122406698402396137),
  (57,35,746092741617474636016880975660565621024820479080940467279),
  (58,35,745666749406361167432355775741102024745055581518709503151),
  (59,42,2698673146402774891360107038836811400139082560539156440955156269553544163),
  (60,35,18010208094643293459598295298342004162673226970719679529009),
  (61,37,35374969811396430672415347395213904396637836495234669194200039),
  (62,39,962947420738106347984605056082721070840262704243555815506529997693),
  (63,33,17417332164811987886546284084205995283395061716638813147429984998987629),
  (64,20,349739523294515836548177177685651884793229457782616774801344827030969383601633687425701954149774313),
  (65,42,2698673146402774868727899967985622206104057959189215260270567813272513047),
  (66,41,14909796390264175279690457281215917585608213678531905982305559566039991),
  (67,55,8258223522951260866094486626811712660448103977021783242680451490495412321496641592949719170533732955161),
  (68,46,3899961020841730776624599552611130994413121756073269563839459541513647194224945087),
  (69,54,64266330917908644872330635228106713310880186591609208114244758692559271890969296096628989455563030861),
  (70,46,3899961020841730776624666617093044799297596498652837623233562310894375621438576159),
  (71,35,61873126319699770706818928528550780633095693634841752466357882487205687529878605370631),
  (72,39,34420393733007624361090486431561036175011059102764717620056636847893925451827367),
  (73,40,73018985549381338702767779707728424964080921730529399309489199737051287114174333),
  (74,35,6081369628951555301891893660508261419349930900660468574928620442850136539028668798810973775303),
  (75,75,1719620105458406433483340568317543019584575635895742560438771105058321655238562613083979651479555788009994557822024565226932906295208262756822275663694111),
  (76,43,1277755645644024621556361237851652298009769691862029519305672262875266507628009829),
  (77,41,8591701521877925178915905433962806292321779847276795104781478770961850993088249671709563),
  (78,46,3873880808092100697708591329101109234567932206905194705354837802572967799135162187),
  (79,50,9539133444790097502525249663586077466319814029796740951064477208076851678739365852726275313),
  (80,49,83311209125004578030653779250169290041006771290293578139918772448810769982123843170273561),
  (81,54,32133165458954322436165317614053574175637903329450279838670286119892808892671998261916476721025809781),
  (82,52,531205724140026159866763798932102810367852134185573072212968068152169830020927315775456129698791),
  (83,45,32357523866255739846000174533350388635492429548854906557398596426774681591792615591563477299401),
  (84,49,89902901398521532143536093495689852909706986558938890308739674802766627430702435972431337),
  (85,48,1313764003810343607009062222180674391402840086546325076986270262913141079464351424610602224927),
  (86,53,256041159035493026171007027018682317556907023522010174870426054952159122374762836689209777222923983),
  (87,53,256041159035679894988830102735740809049964346080077540001968438290874771724469799625349602698365327),
  (88,27,1827362119525240693284498771063197024385741820827174704497028497010151485241888184739038731021604741705650065227169317988414632615527828269813268259),
  (89,50,1059066314493339078238658331123207756105107232027601420574808031605851225317823698029994618147423741),
  (90,60,12323953243557896756216235307304743521784200492366965543883974387651753442242966620034789204888004552896022612519577),
  (91,59,87714969705038411076272137418564003063376381508789475772497767123504223865918315924783364966848678003006759738133),
  (92,61,6975357535853769564018389183934484833394677155679840843666553889474779133160978732992122406995928696172944301612897431),
  (93,56,4343825572955056724664436355147830447552390609975849511785959884330627490112264051651750708140442772387633),
  (94,55,8288519801130366613738117937756837498601802367132732116116813222675540986204024764321719753223374252557),
  (95,17,64930881849708056567185779201963543291354840571091084127716842269524646428956121335394477394133461167057318895491232801740583193850744116490612030774697776350576260377213051487844720757),
  (96,56,2142999193630778545648597024093710471515099122296356998962196438988826694519012065172334892467855612191927),
  (97,61,3487678767926884782009185427109061915046970472382301509743920234361446645507392212210466160295598720598672788044192387),
  (98,77,256201040651931599305382461251925781858847170265198996852091190629324168449027728035542876334984578188310060039888700142165001772542359298405599712591193038229),
  (99,60,24647906487116146875861771682315675563826817099958648076517673484322224391122496520816809263018098939581407718708101),
  (100,69,374708747338379194165632113267540799893248494638181758694302050375234414489584496683367780764057112118935901462530426923819029826044252351)]
def extraPrimes : List ℕ := [24647906487116146875861771682315675563826817099958648076517673484322224391122496520816809263018098939581407718708101]
def known (v : ℕ) := available primeIndex v || extraPrimes.contains v
theorem known_prime {v : ℕ} (hv : known v=true) : v.Prime := by
  rcases Bool.or_eq_true_iff.mp hv with normal | extra
  · exact certified_prime v normal
  · have he := List.contains_iff_mem.mp extra
    simp only [extraPrimes,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl
    · exact SolverBElliptic.elliptic_10

def witnessOK (w : Witness) : Bool :=
  decide (2 ≤ w.2.1 ∧ w.2.1 ≤ w.1 ∧ w.1 ≤ 100 ∧
    w.2.2 ∈ (checkedCases w.1 w.2.1).map Int.natAbs) && known w.2.2
theorem allWitnesses : witnesses.all witnessOK = true := by decide +kernel
theorem covered : witnesses.map Prod.fst = (List.range 99).map (fun k => k+2) := by decide +kernel
theorem finite_positive (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 100) : 0 < a n := by
  have hm : n ∈ witnesses.map Prod.fst := by
    rw [covered]
    exact List.mem_map.mpr ⟨n-2,List.mem_range.mpr (by omega),by omega⟩
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
  obtain ⟨test,mem⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp allWitnesses w hw)
  obtain ⟨lo,hi,cap,hit⟩ := of_decide_eq_true test
  exact positive_of_witness lo hi cap hit (known_prime mem)
end SolverBPrimorialHits

theorem OMA.solution : OMA.R_oeis_a238506_R1.H1 := SolverBPrimorialHits.finite_positive

