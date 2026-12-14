import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H4_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
The factor q = 45592577 of the tenth Fermat number is identified in
@rudyschnare-tech's note #336877. The product identity is @adammcarter's
R1 lemma. The dyadic sieve and q-adic accounting develop team notes
#420313, #420327 and #420345. If a supplies fewer than 32 powers of q,
the odd successor product supplies at least 32. A simple donor r=kq−1
has k≥64, following the finite cofactor check below. Each q-adic layer
in a supplies a new repeated seed prime of prescribed multiplicative order.
The thin product bounds the number of such layers, so both branches now
need only bound the q-free cofactor of a.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H4_R1_H3_R1
open Finset

set_option maxRecDepth 16000 in
lemma seed_prime : Nat.Prime 45592577 := by norm_num

lemma climb {q e d r n : ℕ} (hr : r.Prime) (r2 : ¬r∣2) (rn : ¬r∣n)
    (h : r∣q^d+1) (shift : q^e+1∣2*n) (hd : d∣e) : 2*d∣e := by
  obtain ⟨k,rfl⟩ := hd
  rcases Nat.even_or_odd k with ⟨v,hv⟩|ho
  · exact ⟨v,by rw [hv]; ring⟩
  · have t := ho.nat_add_dvd_pow_add_pow (q^d) 1
    rw [one_pow,←pow_mul] at t
    exact False.elim ((hr.dvd_mul.mp ((h.trans t).trans shift)).elim r2 rn)

set_option maxRecDepth 16000 in
lemma sieve {n e : ℕ} (shift : 45592577^e+1∣2*n)
    (small : ∀ r : ℕ,r.Prime → r∣n → r<5057 → r=2 ∨ r=3 ∨ r=5 ∨ r=7 ∨ r=19 ∨ r=31 ∨ r=223 ∨ r=607 ∨ r=3967) :
    64∣e ∧ (128∣e → 256∣e) := by
  have use {d r : ℕ} (cert : r.Prime ∧ ¬r∣2 ∧ r<5057 ∧
      ¬(r=2 ∨ r=3 ∨ r=5 ∨ r=7 ∨ r=19 ∨ r=31 ∨ r=223 ∨ r=607 ∨ r=3967) ∧
      r∣45592577^d+1) := climb cert.1 cert.2.1 (fun h => cert.2.2.2.1 (small r cert.1 h cert.2.2.1)) cert.2.2.2.2 shift
  have h2 := use (d:=1) (r:=23) (by decide +kernel) (one_dvd e)
  have h4 := use (d:=2) (r:=113) (by decide +kernel) h2
  have h8 := use (d:=4) (r:=41) (by decide +kernel) h4
  have h16 := use (d:=8) (r:=17) (by decide +kernel) h8
  have h32 := use (d:=16) (r:=97) (by decide +kernel) h16
  exact ⟨use (d:=32) (r:=577) (by decide +kernel) h32, use (d:=128) (r:=257) (by decide +kernel)⟩

set_option maxRecDepth 16000 in
lemma valuation {a : ℕ} (ha : a%2048=1024) :
    (2^a+1).factorization 45592577 = 1+a.factorization 45592577 := by
  let q : ℕ := 45592577
  have pp : q.Prime := seed_prime
  let _ : Fact q.Prime := ⟨pp⟩
  let k := 2*(a/2048)+1
  have hk : Odd k := ⟨a/2048, rfl⟩
  have eq : a=1024*k := by dsimp [k]; omega
  have d1 : q∣2^1024+1 := by decide +kernel
  have nd : ¬q^2∣2^1024+1 := by decide +kernel
  have v : (2^1024+1).factorization q=1 := by
    have h1 := (pp.pow_dvd_iff_le_factorization (by positivity : (2:ℕ)^1024+1≠0) (k:=1)).mp (by simpa only [pow_one] using d1)
    have h2 : ¬2≤(2^1024+1).factorization q := fun h => nd ((pp.pow_dvd_iff_le_factorization (by positivity)).mpr h)
    omega
  have nz : ¬ q∣2^1024 := fun h => (by decide : ¬45592577∣2) (pp.dvd_of_dvd_pow h)
  have lte := padicValNat.pow_add_pow (p:=q) (show Odd q from ⟨22796288,rfl⟩) d1 nz hk
  change (2^a+1).factorization q=1+a.factorization q
  rw [eq,pow_mul,Nat.factorization_def _ pp, ← one_pow k (M:=ℕ),lte]
  rw [←Nat.factorization_def _ pp, v, ←Nat.factorization_def k pp,
    Nat.factorization_mul (by decide : 1024≠0) hk.pos.ne',Finsupp.add_apply]
  have h0 : Nat.factorization 1024 q=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [h0,zero_add,one_pow]

set_option maxRecDepth 16000 in
theorem ledger {n : ℕ} (hn : n≠0)
    (bal : ∏ p∈n.primeFactors,(1+p^(n.factorization p))=2*n)
    (ha : padicValNat 2 n%2048=1024)
    (f : 2^1024+1∣2^padicValNat 2 n+1)
    (small : ∀ r : ℕ,r.Prime → r∣n → r<5057 → r=2 ∨ r=3 ∨ r=5 ∨ r=7 ∨ r=19 ∨ r=31 ∨ r=223 ∨ r=607 ∨ r=3967) :
    let q := 45592577
    let a := padicValNat 2 n
    let O := ∏p∈n.primeFactors.erase 2,(1+p^(n.factorization p))
    64∣n.factorization q ∧ (128∣n.factorization q → 256∣n.factorization q) ∧
    n.factorization q=1+a.factorization q+O.factorization q ∧
    q^63∣a*O := by
  dsimp only
  let q : ℕ := 45592577
  let a := padicValNat 2 n
  let O := ∏p∈n.primeFactors.erase 2,(1+p^(n.factorization p))
  have p := seed_prime
  have a0 : a≠0 := by intro e; change a%2048=1024 at ha; omega
  have t2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have mem2 : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    by_contra (fun h => a0 (t2 ▸ Nat.factorization_eq_zero_of_not_dvd h)), hn⟩
  have shift {r : ℕ} (h : r∈n.primeFactors) : r^n.factorization r+1∣2*n := by
    rw [←bal,add_comm (r^_)]
    exact dvd_prod_of_mem (fun p=>1+p^n.factorization p) h
  have hd : q∣n := by
    have d : q∣2^a+1 := (by decide +kernel : 45592577∣2^1024+1).trans f
    have sh := shift mem2
    rw [t2] at sh
    exact (p.dvd_mul.mp (d.trans sh)).resolve_left (by decide)
  have sq := sieve (shift (Nat.mem_primeFactors.mpr ⟨p,hd,hn⟩)) small
  have nzO : O≠0 := prod_ne_zero_iff.mpr (fun z _ => by positivity)
  have B : (2^a+1)*O=2*n := by
    change _*(∏p∈n.primeFactors.erase 2,(1+p^n.factorization p))=_
    rw [add_comm (2^a),←t2,mul_prod_erase _ (fun p=>1+p^n.factorization p) mem2,bal]
  have eq := congrArg (fun x : ℕ=>x.factorization q) B
  simp only [Nat.factorization_mul (by positivity : (2:ℕ)^a+1≠0) nzO,
    Nat.factorization_mul (by decide : 2≠0) hn,Finsupp.add_apply] at eq
  have z : Nat.factorization 2 q=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [z,zero_add,valuation ha] at eq
  have pos : 0<n.factorization q := (Nat.Prime.factorization_pos_of_dvd p hn hd)
  have bound := Nat.le_of_dvd pos sq.1
  refine ⟨sq.1,sq.2,eq.symm,(p.pow_dvd_iff_le_factorization (Nat.mul_ne_zero a0 nzO)).mpr ?_⟩
  rw [Nat.factorization_mul a0 nzO,Finsupp.add_apply]
  change 63≤a.factorization q+O.factorization q
  change 1+a.factorization q+O.factorization q=n.factorization q at eq
  omega

theorem from_target {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n%2048=1024)
    (f : 2^1024+1∣2^padicValNat 2 n+1)
    (small : ∀ r : ℕ,r.Prime → r∣n → r<5057 → r=2 ∨ r=3 ∨ r=5 ∨ r=7 ∨ r=19 ∨ r=31 ∨ r=223 ∨ r=607 ∨ r=3967) :
    let q := 45592577
    let a := padicValNat 2 n
    let O := ∏p∈n.primeFactors.erase 2,(1+p^(n.factorization p))
    64∣n.factorization q ∧ (128∣n.factorization q → 256∣n.factorization q) ∧
    n.factorization q=1+a.factorization q+O.factorization q ∧
    q^63∣a*O :=
  ledger h.2.ne' (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h) ha f small

theorem donor {n a : ℕ} (ha : a≠0)
    (d : (45592577:ℕ)^63∣a*(∏p∈n.primeFactors.erase 2,(1+p^(n.factorization p)))) :
    let q := 45592577
    q^32∣a ∨ (q^32∣∏p∈n.primeFactors.erase 2,(1+p^(n.factorization p))) ∧
      ∃r∈n.primeFactors.erase 2, q∣1+r^(n.factorization r) := by
  dsimp only
  let q : ℕ := 45592577
  let O := ∏p∈n.primeFactors.erase 2,(1+p^(n.factorization p))
  have pp : q.Prime := seed_prime
  have ho : O≠0 := prod_ne_zero_iff.mpr (fun z _ => by positivity)
  have sum := (pp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero ha ho)).mp d
  change 63≤(a*O).factorization q at sum
  rw [Nat.factorization_mul ha ho,Finsupp.add_apply] at sum
  by_cases h : 32≤a.factorization q
  · exact Or.inl ((pp.pow_dvd_iff_le_factorization ha).mpr h)
  have cum : 32≤O.factorization q := by omega
  have dvdO := (pp.dvd_iff_one_le_factorization ho).mpr ((by decide : 1≤32).trans cum)
  obtain ⟨r,m,hd⟩ := (pp.prime.dvd_finsetProd_iff (fun p=>1+p^n.factorization p)).mp dvdO
  exact Or.inr ⟨(pp.pow_dvd_iff_le_factorization ho).mpr cum,r,m,hd⟩

open Finset

set_option maxRecDepth 16000 in
theorem donor_distance {n r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pr : r.Prime) (dr : r∣n) (er : n.factorization r=1) (sup : 45592577∣1+r)
    (five : 5∣n) (no17 : ¬17∣n)
    (no3sq : ¬3^2∣n) (no5sq : ¬5^2∣n) : 2917924927 ≤ r := by
  have hn := h.2.ne'
  have B := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  have m := Nat.mem_primeFactors.mpr ⟨pr,dr,hn⟩
  have m5 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),five,hn⟩
  have five1 : n.factorization 5=1 := by
    have l := (by decide : Nat.Prime 5).factorization_pos_of_dvd hn five
    have u : ¬2≤n.factorization 5 := fun d => no5sq (((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn).mpr d)
    omega
  have distinct : r≠5 := by rintro rfl; norm_num at sup
  have d17 : ¬17∣1+r := by
    intro d
    have big := dvd_prod_of_mem (fun p=>1+p^n.factorization p) m
    rw [B,er,pow_one] at big
    exact no17 (((by decide : Nat.Prime 17).dvd_mul.mp (d.trans big)).resolve_left (by decide))
  have d3 : ¬3∣1+r := by
    intro d
    have b := dvd_prod_of_mem (fun p=>1+p^n.factorization p) (mem_erase.mpr ⟨distinct,m⟩)
    rw [er,pow_one] at b
    have d9 := Nat.mul_dvd_mul (show 3∣1+5^(n.factorization 5) by rw [five1]; decide) (d.trans b)
    rw [mul_prod_erase _ (fun p=>1+p^n.factorization p) m5,B] at d9
    exact no3sq ((by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left d9)
  obtain ⟨k,hk⟩ := sup
  by_contra! small
  have bound : k<64 := by omega
  have table : ∀i : Fin 64, (i:ℕ)≠6 → (i:ℕ)≠12 → (i:ℕ)≠34 →
      ∃d∈({2,3,5,7,11,13,17,19,23,29,97,181} : Finset ℕ),
      d∣(i:ℕ)*45592577-1 ∧ d≠1 ∧ d≠(i:ℕ)*45592577-1 := by decide +kernel
  have form : k*45592577-1=r := by omega
  have ex3 (z : 3∣k) : False := d3 (hk ▸ dvd_mul_of_dvd_right z _)
  have ex17 (z : 17∣k) : False := d17 (hk ▸ dvd_mul_of_dvd_right z _)
  obtain ⟨d,_,hd,h1,hr⟩ := table ⟨k,bound⟩ (fun e => ex3 (by change k=6 at e; rw [e]; decide))
    (fun e => ex3 (by change k=12 at e; rw [e]; decide)) (fun e => ex17 (by change k=34 at e; rw [e]; decide))
  exact (Nat.not_prime_of_dvd_of_ne hd h1 hr) (form ▸ pr)

theorem distance_from_target {n r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hs : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (thin : ∀p∈S,25000≤p)
    (five : 5∣n)
    (small : ∀ p : ℕ,p.Prime → p∣n → p<5057 → p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 ∨ p=3967)
    (pr : r.Prime) (dr : r∣n) (er : n.factorization r=1) (sup : 45592577∣1+r) : 2917924927 ≤ r := by
  have sq {p} (hp : Nat.Prime p) (odd : p≠2) (lo : p<25000) (d : p^2∣n) : False :=
    lo.not_ge (thin p ((hs p).mpr ⟨hp,odd,d⟩))
  exact donor_distance h pr dr er sup five (fun d => by
    have := small 17 (by decide) d (by decide); omega)
    (sq Nat.prime_three (by decide) (by decide)) (sq (by decide) (by decide) (by decide))

lemma quotient_valuation {x q m r : ℕ} (rp : r.Prime) (ro : Odd r) (qo : Odd q)
    (d : r∣x+1) (hm : x^q+1=(x+1)*m) (mp : 0 < m) :
    m.factorization r = q.factorization r := by
  let _ : Fact r.Prime := ⟨rp⟩
  have nx : ¬r∣x := fun h => rp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr d)
  have lte := padicValNat.pow_add_pow (p:=r) ro d nx qo
  rw [one_pow, ←Nat.factorization_def _ rp, ←Nat.factorization_def _ rp,
    ←Nat.factorization_def _ rp,hm,Nat.factorization_mul (Nat.succ_ne_zero _) mp.ne',Finsupp.add_apply] at lte
  exact Nat.add_left_cancel lte

lemma fresh (choose3 : ∀N:ℕ,N%3=2 → ∃p,p.Prime ∧ p∣N ∧ p%3=2) {x q : ℕ} (qp : q.Prime) (qo : Odd q) (e : Even x)
    (d : q∣x+1) (qx : q%3=2) (xx1 : x%3=1) : ∃r:ℕ,r.Prime ∧ r≠2 ∧ r%3=2 ∧ r∣x^q+1 ∧ ¬r∣x+1 := by
  obtain ⟨m,hm⟩ := (show x+1∣x^q+1 by simpa only [one_pow] using qo.nat_add_dvd_pow_add_pow x 1)
  have mp : 0 < m := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at hm; omega)
  have vm := quotient_valuation qp qo qo d hm mp
  rw [qp.factorization_self] at vm
  have dm := (qp.dvd_iff_one_le_factorization mp.ne').mpr vm.ge
  obtain ⟨u,hu⟩ := dm
  have congr := congrArg (fun z:ℕ=>z%3) hm
  change (x^q+1)%3=((x+1)*m)%3 at congr
  rw [Nat.add_mod,Nat.pow_mod,xx1,one_pow,Nat.mul_mod,Nat.add_mod x 1,xx1,
    hu,Nat.mul_mod q u,qx] at congr
  norm_num at congr
  have u3 : u%3=2 := by omega
  obtain ⟨r,rp,ru,r3⟩ := choose3 u u3
  have rm : r∣m := hu ▸ dvd_mul_of_dvd_right ru q
  have rF : r∣x^q+1 := hm ▸ dvd_mul_of_dvd_right rm (x+1)
  have oddF : Odd (x^q+1) := (e.pow_of_ne_zero qp.ne_zero).add_odd (show Odd (1:ℕ) by decide)
  have r2 : r≠2 := fun z => (Nat.not_even_iff_odd.mpr oddF) (even_iff_two_dvd.mpr (z ▸ rF))
  refine ⟨r,rp,r2,r3,rF,?_⟩
  intro common
  have vr := quotient_valuation rp (rp.odd_of_ne_two r2) qo common hm mp
  have pos := rp.factorization_pos_of_dvd mp.ne' rm
  by_cases eq : q=r
  · have sq : q^2∣m := by rw [hu,pow_two]; exact Nat.mul_dvd_mul (dvd_refl q) (eq ▸ ru)
    have le := (qp.pow_dvd_iff_le_factorization mp.ne').mp sq
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd (fun h => eq ((Nat.prime_dvd_prime_iff_eq rp qp).mp h).symm)] at vr
    omega

lemma layer_order {q r i : ℕ} (qp : q.Prime) (rp : r.Prime) (r2 : r≠2)
    (new : r∣2^(1024*q^(i+1))+1) (old : ¬r∣2^(1024*q^i)+1) :
    orderOf (2 : ZMod r) = 2048*q^(i+1) := by
  let _ : Fact r.Prime := ⟨rp⟩
  let t := 1024*q^i
  let y := (2 : ZMod r)^t
  have ne2 : (2:ZMod r)≠0 := by
    change (↑(2:ℕ):ZMod r)≠0
    exact fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have minus : (-1:ZMod r)≠1 := by intro z; apply ne2; linear_combination -z
  have div {b : ℕ} : r∣2^b+1 ↔ (2:ZMod r)^b = -1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact add_eq_zero_iff_eq_neg
  have top : (2:ZMod r)^(1024*q^(i+1)) = -1 := div.mp new
  have nonminus : y≠ -1 := fun z => old (div.mpr z)
  have yt : y^q = -1 := by
    change ((2:ZMod r)^t)^q = _
    rw [←pow_mul,show t*q=1024*q^(i+1) by dsimp [t]; rw [pow_succ,mul_assoc]]
    exact top
  have nonone : y≠1 := by intro h; rw [h,one_pow] at yt; exact minus yt.symm
  have form : 2048*q^(i+1)=2*(1024*q^(i+1)) := by ring
  have form' : 2048*q^(i+1)= (2*t)*q := by dsimp [t]; rw [pow_succ]; ring
  apply orderOf_eq_of_pow_and_pow_div_prime (Nat.mul_pos (by decide) (pow_pos qp.pos _))
  · rw [form,mul_comm,pow_mul,top]; norm_num
  intro p pp pd
  rcases pp.dvd_mul.mp pd with l|l
  · have p2 := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
      (pp.dvd_of_dvd_pow (show p∣2^11 from l))
    subst p
    rw [form,Nat.mul_div_cancel_left _ (by decide),top]
    exact minus
  · have pq := (Nat.prime_dvd_prime_iff_eq pp qp).mp (pp.dvd_of_dvd_pow l)
    subst p
    rw [form',Nat.mul_div_cancel _ qp.pos,mul_comm,pow_mul]
    change y^2≠1
    exact fun h => (sq_eq_one_iff.mp h).elim nonone nonminus

set_option maxRecDepth 16000 in
lemma towers (choose3 : ∀N:ℕ,N%3=2 → ∃p,p.Prime ∧ p∣N ∧ p%3=2)
    {a : ℕ} (res : a%2048=1024) (i : ℕ) (idx : i<a.factorization 45592577) :
    let q : ℕ := 45592577
    ∃r:ℕ,r.Prime ∧ 5 < r ∧ r%3=2 ∧ r∣2^a+1 ∧ r∣2^(1024*q^(i+1))+1 ∧
      ¬r∣2^(1024*q^i)+1 ∧ orderOf (2:ZMod r)=2048*q^(i+1) := by
  let q : ℕ := 45592577
  have qp : q.Prime := by norm_num [q]
  have qo : Odd q := ⟨22796288,rfl⟩
  let x := ((2:ℕ)^1024)^(q^i)
  have xo : Even x := (even_two.pow_of_ne_zero (by decide : 1024≠0)).pow_of_ne_zero (pow_ne_zero i qp.ne_zero)
  have d : q∣x+1 := (by decide +kernel : 45592577∣2^1024+1).trans
    (by simpa only [x,one_pow] using (qo.pow (n:=i)).nat_add_dvd_pow_add_pow (2^1024) 1)
  have x3 : x%3=1 := by
    dsimp only [x]; rw [Nat.pow_mod,show (2:ℕ)^1024%3=1 by decide +kernel,one_pow]; decide
  obtain ⟨r,rp,r2,mod3,new,old⟩ := fresh choose3 qp qo xo d (by decide) x3
  have fold : x^q=2^(1024*q^(i+1)) := by
    dsimp only [x]; rw [←pow_mul,←pow_mul,pow_succ]
  have old' : ¬r∣2^(1024*q^i)+1 := by simpa only [x,←pow_mul] using old
  rw [fold] at new
  have fiveN : ¬5∣2^(1024*q^(i+1))+1 := by
    rw [Nat.dvd_iff_mod_eq_zero,pow_mul,Nat.add_mod,Nat.pow_mod,show (2:ℕ)^1024%5=1 by decide +kernel,one_pow]
    decide
  have big : 5 < r := by
    by_contra! lo
    have ch : r=2 ∨ r=5 := by omega
    rcases ch with b|b
    · exact r2 b
    · exact fiveN (b ▸ new)
  let u := 2*(a/2048)+1
  have uo : Odd u := ⟨a/2048,rfl⟩
  have au : a=1024*u := by dsimp only [u]; omega
  have val : a.factorization q=u.factorization q := by
    conv_lhs => rw [au,Nat.factorization_mul (by decide : 1024≠0) uo.pos.ne',Finsupp.add_apply]
    rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬q∣1024),zero_add]
  change i<a.factorization q at idx
  obtain ⟨j,hj⟩ := (qp.pow_dvd_iff_le_factorization uo.pos.ne').mpr (val ▸ idx : i+1≤u.factorization q)
  have jo : Odd j := Odd.of_dvd_nat uo ⟨q^(i+1),by rw [hj,Nat.mul_comm]⟩
  have link : 2^(1024*q^(i+1))+1∣2^a+1 := by
    have ep : 2^a=(2^(1024*q^(i+1)))^j := by rw [←pow_mul,au,hj,mul_assoc]
    rw [ep]
    simpa only [one_pow] using jo.nat_add_dvd_pow_add_pow (2^(1024*q^(i+1))) 1
  exact ⟨r,rp,big,mod3,new.trans link,new,old',layer_order qp rp r2 new old'⟩

theorem repeated_seed {n r : ℕ} (up : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (supp : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (large : ∀p∈S, 25000≤p)
    (five : 5∣n) (a0 : padicValNat 2 n ≠ 0) (pr : r.Prime) (big : 5 < r)
    (res : r%3=2) (seed : r∣2^padicValNat 2 n+1) : r∈S := by
  have hn := up.2.ne'
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul up
  have fa := Nat.factorization_def n Nat.prime_two
  have m2 : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    by_contra (fun z => a0 (fa ▸ Nat.factorization_eq_zero_of_not_dvd z)),hn⟩
  have sd := dvd_prod_of_mem (fun p => 1+p^n.factorization p) m2
  rw [bal,fa,add_comm] at sd
  have dr : r∣n := (pr.dvd_mul.mp (seed.trans sd)).resolve_left
    (fun z => (Nat.le_of_dvd (by decide : 0<2) z).not_gt (by omega))
  have mr := Nat.mem_primeFactors.mpr ⟨pr,dr,hn⟩
  have sq {p} (pp : Nat.Prime p) (ne : p≠2) (lt : p<25000) (dv : p^2∣n) : False :=
    lt.not_ge (large p ((supp p).mpr ⟨pp,ne,dv⟩))
  have p5 : Nat.Prime 5 := by decide
  have m5 := Nat.mem_primeFactors.mpr ⟨p5,five,hn⟩
  have e5 : n.factorization 5=1 := by
    have hpos := p5.factorization_pos_of_dvd hn five
    have nn : ¬2≤n.factorization 5 := fun z => sq p5 (by decide) (by decide)
      ((p5.pow_dvd_iff_le_factorization hn).mpr z)
    omega
  apply (supp r).mpr
  refine ⟨pr, by omega, ?_⟩
  by_contra no
  have er : n.factorization r=1 := by
    have pos := pr.factorization_pos_of_dvd hn dr
    have neg : ¬2≤n.factorization r := fun h => no ((pr.pow_dvd_iff_le_factorization hn).mpr h)
    omega
  have b := dvd_prod_of_mem (fun p => 1+p^n.factorization p)
    (mem_erase.mpr ⟨show r≠5 by omega,mr⟩)
  rw [er,pow_one] at b
  have d3 : 3∣1+r := by omega
  have d9 := Nat.mul_dvd_mul (show 3∣1+5^n.factorization 5 by rw [e5]; decide) (d3.trans b)
  rw [mul_prod_erase _ (fun p => 1+p^n.factorization p) m5,bal] at d9
  exact sq Nat.prime_three (by decide) (by decide)
    ((by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left d9)
theorem layer_count {m q : ℕ} (T : ℕ → ℕ) (S : Finset ℕ) (qs : q∈S) (q0 : q∣T 0)
    (step : ∀ i, T i∣T (i+1))
    (fresh : ∀ i < m, ∃ r∈S, r∣T (i+1) ∧ ¬r∣T i) : m+1 ≤ S.card := by
  let D (i : ℕ) := S.filter (fun p => p∣T i)
  have grow (i : ℕ) (hi : i < m) : (D i).card < (D (i+1)).card := by
    obtain ⟨r,rs,r1,r0⟩ := fresh i hi
    apply Finset.card_lt_card
    refine lt_of_le_of_ne ?_ ?_
    · intro z hz
      obtain ⟨zs,zd⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨zs,zd.trans (step i)⟩
    · intro eq
      have mem : r ∈ D (i+1) := mem_filter.mpr ⟨rs,r1⟩
      rw [←eq] at mem
      exact r0 (mem_filter.mp mem).2
  have low : ∀ i ≤ m, i+1 ≤ (D i).card := by
    intro i
    induction i with
    | zero => exact fun _ => card_pos.mpr ⟨q,mem_filter.mpr ⟨qs,q0⟩⟩
    | succ i ih =>
      intro h
      exact (ih (Nat.le_of_succ_le h)).trans_lt (grow i h) |> Nat.succ_le_of_lt
  exact (low m le_rfl).trans (card_le_card (filter_subset _ _))
theorem repeated_card_cap (S : Finset ℕ) (qs : 45592577 ∈ S)
    (ad : ∀ p∈S, 128≤p ∧ S.card+3≤p)
    (thin : ∏ p∈S, ((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ)) ≤ 2101/2097) :
    S.card ≤ 86798 := by
  let f (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ))
  have pos {p : ℕ} (hp : p∈S) : (0:ℚ) < (p:ℚ)-2-(S.card:ℚ) := by
    have h : (S.card:ℚ)+3≤(p:ℚ) := by exact_mod_cast (ad p hp).2
    linarith
  have one {p : ℕ} (hp : p∈S) : 1≤f p := by
    apply (le_div_iff₀ (pos hp)).mpr
    have h : 0≤(S.card:ℚ) := by positivity
    linarith
  have other : 1≤∏p∈S.erase 45592577, f p :=
    Finset.one_le_prod (fun p hp => one (mem_of_mem_erase hp))
  have h : f 45592577 ≤ ∏p∈S,f p := by
    rw [← mul_prod_erase _ _ qs]
    exact le_mul_of_one_le_right (zero_le_one.trans (one qs)) other
  have t := (div_le_iff₀ (pos qs)).mp (h.trans thin)
  norm_num at t
  have bound : (S.card:ℚ) < 86799 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast bound)

theorem orbit_profile {n : ℕ} (up : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (supp : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (large : ∀p∈S,25000≤p)
    (five : 5∣n) (res : padicValNat 2 n%2048=1024) (qs : 45592577∈S) :
    let q : ℕ := 45592577
    let a := padicValNat 2 n
    a.factorization q+1≤S.card ∧ ∀i<a.factorization q, ∃r∈S,
      r%3=2 ∧ r∣2^a+1 ∧ orderOf (2:ZMod r)=2048*q^(i+1) := by
  let q : ℕ := 45592577
  let a := padicValNat 2 n
  let T (i : ℕ) := 2^(1024*q^i)+1
  have a0 : a≠0 := by intro z; change a%2048=1024 at res; omega
  have layers (i) (hi : i<a.factorization q) :
      ∃r∈S,r%3=2 ∧ r∣2^a+1 ∧ r∣T (i+1) ∧ ¬r∣T i ∧ orderOf (2:ZMod r)=2048*q^(i+1) := by
    obtain ⟨r,rp,big,h3,seed,next,old,ord⟩ := towers
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 res i hi
    exact ⟨r,repeated_seed up S supp large five a0 rp big h3 seed,h3,seed,next,old,ord⟩
  have step (i) : T i∣T (i+1) := by
    have h := (show Odd q from ⟨22796288,rfl⟩).nat_add_dvd_pow_add_pow (2^(1024*q^i)) 1
    simpa only [T,one_pow,←pow_mul,pow_succ q i,mul_assoc] using h
  constructor
  · apply layer_count T S qs (by decide +kernel : 45592577∣T 0) step
    intro i hi
    obtain ⟨r,h,_,_,new,old,_⟩ := layers i hi
    exact ⟨r,h,new,old⟩
  · intro i hi
    obtain ⟨r,h,hr,seed,_,_,ord⟩ := layers i hi
    exact ⟨r,h,hr,seed,ord⟩

theorem restore {a q b t : ℕ} (pp : q.Prime) (az : a≠0)
    (cap : a.factorization q≤t) (cofactor : a/q^(a.factorization q)≤b) :
    a≤b*q^t := by
  calc
    a = (a/q^(a.factorization q))*q^(a.factorization q) :=
      (Nat.div_mul_cancel ((pp.pow_dvd_iff_le_factorization az).mpr (le_refl _))).symm
    _ ≤ b*q^t := Nat.mul_le_mul cofactor (Nat.pow_le_pow_right pp.pos cap)

/-- Bound the q-free cofactor when the dyadic exponent supplies at least 32 copies of q. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 256 ≤ padicValNat 2 n → 256 ∣ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 1536 = 1025) →
    padicValNat 2 n % 2048 = 1024 →
    2 ^ 1024 + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    let q : ℕ := 45592577
    let a := padicValNat 2 n
    let E := n.factorization q
    let O := ∏ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p)
    q∈S → 64∣E → (128∣E → 256∣E) →
    E=1+a.factorization q+O.factorization q → q^63∣a*O →
    a.factorization q+1≤S.card → S.card≤86798 →
    (∀i<a.factorization q, ∃r∈S, r%3=2 ∧ r∣2^a+1 ∧ orderOf (2:ZMod r)=2048*q^(i+1)) →
    q^32∣a → q^33∣2^a+1 → a/q^(a.factorization q)≤A

/-- Bound the q-free cofactor when the odd prime-power shifts must supply at least 32 copies of q. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 256 ≤ padicValNat 2 n → 256 ∣ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 1536 = 1025) →
    padicValNat 2 n % 2048 = 1024 →
    2 ^ 1024 + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    let q : ℕ := 45592577
    let a := padicValNat 2 n
    let E := n.factorization q
    let O := ∏ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p)
    q∈S → 64∣E → (128∣E → 256∣E) →
    E=1+a.factorization q+O.factorization q → q^63∣a*O →
    a.factorization q+1≤S.card → S.card≤86798 →
    (∀i<a.factorization q, ∃r∈S, r%3=2 ∧ r∣2^a+1 ∧ orderOf (2:ZMod r)=2048*q^(i+1)) →
    ¬q^32∣a → q^32∣O →
    (∃ r∈n.primeFactors.erase 2, q∣1+r^n.factorization r ∧
        (r∈S ∨ (n.factorization r=1 ∧ 2917924927 ≤ r))) → a/q^(a.factorization q)≤A

set_option maxRecDepth 16000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H4_R1.H3 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  let q : ℕ := 45592577
  let cap : ℕ := 86797
  refine ⟨max A B * q^cap,?_⟩
  intro n up nonsq S supp admiss thin four three five seven nineteen universal sixteen mod64 thirtyone small p223 p607 p3967 a256 div256 thin5 large no8191 p7933 s7933 witness residue fermat
  let a := padicValNat 2 n
  let E := n.factorization q
  let O := ∏ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p)
  have pp : q.Prime := seed_prime
  have az : a≠0 := ((by decide : 0<256).trans_le a256).ne'
  obtain ⟨div64,div256',ledger,div63⟩ := from_target up residue fermat small
  change E=1+a.factorization q+O.factorization q at ledger
  change 64∣E at div64
  have positive : 0<E := by rw [ledger]; exact Nat.add_pos_left (Nat.add_pos_left (by decide) _) _
  have low := Nat.le_of_dvd positive div64
  have qs : q∈S := (supp q).mpr ⟨pp,by decide,
    (pp.pow_dvd_iff_le_factorization up.2.ne').mpr ((by decide : 2≤64).trans low)⟩
  obtain ⟨rank,layers⟩ := orbit_profile up S supp large five residue qs
  have size := repeated_card_cap S qs admiss thin
  have short : a.factorization q≤86797 := Nat.le_of_lt_succ (rank.trans size)
  refine restore (a:=a) (q:=q) (b:=max A B) (t:=cap) pp az short ?_
  by_cases high : q^32∣a
  · have v := (pp.pow_dvd_iff_le_factorization az).mp high
    have extra : q^33∣2^a+1 := by
      apply (pp.pow_dvd_iff_le_factorization (by positivity)).mpr
      change 33≤(2^a+1).factorization 45592577
      rw [valuation residue]
      change 32≤a.factorization q at v
      exact (Nat.add_le_add_left v 1)
    exact (hA n up nonsq S supp admiss thin four three five seven nineteen universal sixteen mod64 thirtyone small p223 p607 p3967 a256 div256 thin5 large no8191 p7933 s7933 witness residue fermat qs div64 div256' ledger div63 rank size layers high extra).trans (le_max_left _ _)
  · obtain ⟨power,r,mr,donates⟩ := (donor az div63).resolve_left high
    have split : r∈S ∨ (n.factorization r=1 ∧ 2917924927 ≤ r) := by
      by_cases repeated : r∈S
      · exact Or.inl repeated
      have ⟨odd,mem⟩ := Finset.mem_erase.mp mr
      have ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp mem
      have one : n.factorization r=1 := by
        have l := prime.factorization_pos_of_dvd up.2.ne' dvd
        have u : ¬2≤n.factorization r := fun e => repeated ((supp r).mpr
          ⟨prime,odd,(prime.pow_dvd_iff_le_factorization up.2.ne').mpr e⟩)
        exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge u)) l
      have supply : 45592577∣1+r := by simpa only [one,pow_one] using donates
      exact Or.inr ⟨one,distance_from_target up S supp large five small prime dvd one supply⟩
    exact (hB n up nonsq S supp admiss thin four three five seven nineteen universal sixteen mod64 thirtyone small p223 p607 p3967 a256 div256 thin5 large no8191 p7933 s7933 witness residue fermat qs div64 div256' ledger div63 rank size layers high power ⟨r,mr,donates,split⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H4_R1_H3_R1
