import OMAReductions.R_Erdos470_erdos_470_parts_ii_R2
import Mathlib

/-!
A tangent to the small-excess hyperbola gives the unequal prime candidates
p = 96h² − 1 + 2t and q = 192h² − 5 − 8t. They satisfy 4p+q = 9M
for M = 64h²−1. Their excess is exactly M+(4t+1)².

For h=2^(3j), sieve both linear forms through z=6*2^(2j). Since z³ is
larger than either value, a surviving composite has a unique prime divisor
r with r² at most the value. H1 and H2 concern separate sums of congruence
counts, one for each linear form. The first strict inequality also requires
a nonempty sifted interval. Both estimates at unbounded scales are open.

At j=4 the checked census is 184 survivors, 68 and 72 composites on the
two sides, and 66 simultaneous prime pairs. For every j, at least 2^j offsets survive
trial division of both forms through j, by CRT and the primorial bound.

The small-excess criterion is the merged R2 construction by @OrangeHeadz.
-/


namespace OMA.R_Erdos470_erdos_470_parts_ii_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ J : ℕ, ∃ j ≥ J,
    let h := 2^(3*j)
    let z := 6*2^(2*j)
    let p := fun t : ℕ => 96*h^2-1+2*t
    let q := fun t : ℕ => 192*h^2-5-8*t
    let T := (range h).filter fun t => z < (p t).minFac ∧ z < (q t).minFac
    2*(∑ r ∈ (Ioc z (10*h)).filter Nat.Prime,
      (T.filter fun t => r^2≤p t ∧ r∣p t).card) < T.card

def H2 : Prop :=
  ∃ J : ℕ, ∀ j ≥ J,
    let h := 2^(3*j)
    let z := 6*2^(2*j)
    let p := fun t : ℕ => 96*h^2-1+2*t
    let q := fun t : ℕ => 192*h^2-5-8*t
    let T := (range h).filter fun t => z < (p t).minFac ∧ z < (q t).minFac
    2*(∑ r ∈ (Ioc z (14*h)).filter Nat.Prime,
      (T.filter fun t => r^2≤q t ∧ r∣q t).card) ≤ T.card

lemma tangent_identity (M d r u q : ℕ)
    (line : q + r^2*d = (2*r+1)*M)
    (offset : u+M = r*d ∨ u+r*d = M) :
    M*(M+d+1)*(q+1) = (M+1)*(M+d)*q + M + u^2 := by
  zify at line offset ⊢
  have hq : (q:ℤ) = (2*r+1)*M - r^2*d := by linarith only [line]
  rw [hq]
  rcases offset with plus | minus
  · have hu : (u:ℤ) = r*d-M := by linarith only [plus]
    rw [hu]
    ring
  · have hu : (u:ℤ) = M-r*d := by linarith only [minus]
    rw [hu]
    ring

lemma tangent_window (h t : ℕ) (ht : t < h) :
    let N := 64*h^2
    let p := 96*h^2-1+2*t
    let q := 192*h^2-5-8*t
    let S := (N-1)*(p+1)*(q+1)
    N < p ∧ p < q ∧ 2 ≤ p ∧
      S = N*p*q+(N-1)+(4*t+1)^2 ∧
      N*p*q < S ∧ S < N*p*q+q ∧ N ≤ (S-N*p*q)%p := by
  intro N p q S
  let M := N-1
  let d := 32*h^2+2*t
  have hh : h ≤ h^2 := by
    simpa [pow_two] using Nat.mul_le_mul_left h (show 1 ≤ h by omega)
  have hM : M+1=N := by dsimp [M,N]; omega
  have hp : p=M+d := by dsimp [p,M,N,d]; omega
  have qp : q+2^2*d=(2*2+1)*M := by dsimp [q,M,N,d]; omega
  have ud : 4*t+1+M=2*d := by dsimp [M,N,d]; omega
  have ident := tangent_identity M d 2 (4*t+1) q qp (Or.inl ud)
  have m : S=N*p*q+M+(4*t+1)^2 := by
    change M*(p+1)*(q+1)=N*p*q+M+(4*t+1)^2
    simpa only [hp,hM] using ident
  have sq := Nat.pow_le_pow_left (show 4*t+1 ≤ 4*h by omega) 2
  have bound : (4*t+1)^2 < d := by dsimp [d]; nlinarith only [sq,hh,ht]
  have gap : N ≤ M+(4*t+1)^2 := by nlinarith only [hM, Nat.one_le_pow 2 (4*t+1) (by omega)]
  have lo : N<p := by dsimp [p,N]; omega
  have order : p<q := by dsimp [p,q]; omega
  refine ⟨lo,order,by omega,m,by omega,by omega,?_⟩
  rw [m,show N*p*q+M+(4*t+1)^2-N*p*q=M+(4*t+1)^2 by omega,
    Nat.mod_eq_of_lt (show M+(4*t+1)^2<p by omega)]
  exact gap

lemma rough_factor {n z : ℕ} (hn : 2 ≤ n) (rough : z < n.minFac)
    (cap : n < z^3) (comp : ¬ n.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ z<a ∧ a≤b ∧ n=a*b := by
  let a := n.minFac
  let b := n/a
  have ap : a.Prime := Nat.minFac_prime (by omega)
  have eqn : b*a=n := Nat.div_mul_cancel (Nat.minFac_dvd n)
  have ab : a≤b := Nat.minFac_le_div (by omega) comp
  have bp : b.Prime := by
    by_contra h
    have bpos : 0<b := lt_of_lt_of_le ap.pos ab
    have sd := Nat.minFac_sq_le_self bpos h
    have sdv : b.minFac ∣ n := (Nat.minFac_dvd b).trans (eqn ▸ dvd_mul_right b a)
    have lb : a ≤ b.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (show b≠1 by have := ap.two_le; omega)).two_le sdv
    have cube : a^3 ≤ n := by
      rw [← eqn, pow_succ]
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left lb 2).trans sd)
    exact (not_lt_of_ge ((Nat.pow_le_pow_left rough.le 3).trans cube)) cap
  exact ⟨a,b,ap,bp,rough,ab,by simpa [mul_comm] using eqn.symm⟩

lemma prime_divisor_unique {n z a b : ℕ} (hn : 2≤n) (hz : z<n.minFac)
    (cap : n<z^3) (ha : a.Prime) (hb : b.Prime)
    (da : a∣n) (db : b∣n) (sa : a^2≤n) (sb : b^2≤n) : a=b := by
  have composite : ¬n.Prime := by
    intro np
    have same := (Nat.prime_dvd_prime_iff_eq ha np).mp da
    subst a
    nlinarith only [sa,hn, Nat.mul_le_mul_left n hn]
  obtain ⟨u,v,hu,hv,_,uv,eqn⟩ := rough_factor hn hz cap composite
  have small (p : ℕ) (hp : p.Prime) (dvd : p∣n) (sq : p^2≤n) : p=u := by
    rw [eqn] at dvd sq
    rcases hp.dvd_mul.mp dvd with d | d
    · exact (Nat.prime_dvd_prime_iff_eq hp hu).mp d
    · have pv := (Nat.prime_dvd_prime_iff_eq hp hv).mp d
      rw [pv,pow_two] at sq
      exact pv.trans (le_antisymm ((Nat.le_of_mul_le_mul_right · hv.pos) sq) uv)
  exact (small a ha da sa).trans (small b hb db sb).symm

lemma incidence_count (T : Finset ℕ) (f : ℕ → ℕ) (z U : ℕ)
    (bounds : ∀ t∈T, 2≤f t ∧ z<(f t).minFac ∧ f t<z^3 ∧ f t≤U^2) :
    (∑ r ∈ (Ioc z U).filter Nat.Prime,
      (T.filter fun t => r^2≤f t ∧ r∣f t).card) =
      (T.filter fun t => ¬ (f t).Prime).card := by
  let C := T.filter fun t => ¬ (f t).Prime
  let P := (Ioc z U).filter Nat.Prime
  have memP (t : ℕ) (ht : t∈C) : (f t).minFac ∈ P := by
    obtain ⟨htT,hc⟩ := mem_filter.mp ht
    obtain ⟨lo,rough,_,hi⟩ := bounds t htT
    have sq := Nat.minFac_sq_le_self (by omega : 0<f t) hc
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨rough,by nlinarith only [sq,hi]⟩,
      Nat.minFac_prime (by omega)⟩
  have fiber (r : ℕ) (hr : r∈P) :
      (T.filter fun t => r^2≤f t ∧ r∣f t) =
      (C.filter fun t => (f t).minFac = r) := by
    have rp := (mem_filter.mp hr).2
    ext t
    simp only [C,mem_filter]
    constructor
    · rintro ⟨ht,sq,dv⟩
      obtain ⟨lo,rough,cap,_⟩ := bounds t ht
      have comp : ¬(f t).Prime := by
        intro hp
        have same := (Nat.prime_dvd_prime_iff_eq rp hp).mp dv
        rw [same] at sq
        nlinarith only [sq,lo,Nat.mul_le_mul_left (f t) lo]
      exact ⟨⟨ht,comp⟩,prime_divisor_unique lo rough cap (Nat.minFac_prime (by omega))
        rp (Nat.minFac_dvd _) dv (Nat.minFac_sq_le_self (by omega) comp) sq⟩
    · rintro ⟨⟨ht,comp⟩,rfl⟩
      exact ⟨ht,Nat.minFac_sq_le_self (by have := (bounds t ht).1; omega) comp,Nat.minFac_dvd _⟩
  change (∑ r ∈ P, _) = C.card
  calc
    _ = ∑ r ∈ P, (C.filter fun t => (f t).minFac=r).card :=
      sum_congr rfl fun r hr => congrArg Finset.card (fiber r hr)
    _ = (C.filter fun t => (f t).minFac∈P).card := sum_card_fiberwise_eq_card_filter _ _ _
    _ = C.card := by rw [filter_eq_self.mpr memP]

lemma sifted_intersection {T : Finset ℕ} {p q : ℕ → ℕ}
    (left : 2*(T.filter fun t => ¬(p t).Prime).card < T.card)
    (right : 2*(T.filter fun t => ¬(q t).Prime).card ≤ T.card) :
    ∃ t∈T, (p t).Prime ∧ (q t).Prime := by
  by_contra! no
  let L := T.filter fun t => ¬(p t).Prime
  let R := T.filter fun t => ¬(q t).Prime
  have sub : T ⊆ L∪R := by
    intro t ht
    by_cases hp : (p t).Prime
    · exact mem_union_right _ (mem_filter.mpr ⟨ht,no t ht hp⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,hp⟩)
  have bound := (card_le_card sub).trans (card_union_le L R)
  change T.card ≤ (T.filter fun t => ¬(p t).Prime).card +
    (T.filter fun t => ¬(q t).Prime).card at bound
  omega

lemma local_classes (ell : ℕ) [Fact ell.Prime] (odd : 2<ell) (A C : ZMod ell) :
    (univ.filter fun t : ZMod ell => A+2*t ≠ 0 ∧ C-4*(A+2*t) ≠ 0).card =
      if C=0 then ell-1 else ell-2 := by
  classical
  have two : (2 : ZMod ell) ≠ 0 := by
    intro h
    have hh : ((2:ℕ) : ZMod ell)=0 := by simpa using h
    have dvd := (ZMod.natCast_eq_zero_iff 2 ell).mp hh
    exact (not_le_of_gt odd) (Nat.le_of_dvd (by decide) dvd)
  have four : (4 : ZMod ell) ≠ 0 := by
    rw [show (4:ZMod ell)=2*2 by norm_num]
    exact mul_ne_zero two two
  let a := -A/2
  let b := (C/4-A)/2
  have lzero (t : ZMod ell) : A+2*t=0 ↔ t=a := by
    change _ ↔ t = -A/2
    rw [eq_div_iff two]
    constructor <;> intro h <;> linear_combination h
  have rzero (t : ZMod ell) : C-4*(A+2*t)=0 ↔ t=b := by
    change _ ↔ t=(C/4-A)/2
    rw [eq_div_iff two,eq_sub_iff_add_eq,eq_div_iff four]
    constructor <;> intro h <;> linear_combination -h
  have coll : a=b ↔ C=0 := by
    rw [← rzero, (lzero a).mpr rfl]
    simp
  have setEq : (univ.filter fun t : ZMod ell => A+2*t ≠ 0 ∧ C-4*(A+2*t) ≠ 0) =
      (univ.erase a).erase b := by
    ext t
    simp only [mem_filter,mem_univ,true_and,mem_erase,and_true,ne_eq,lzero,rzero]
    tauto
  rw [setEq]
  by_cases zero : C=0
  · rw [if_pos zero, ← coll.mpr zero, erase_idem,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  · have diff : b≠a := fun h => zero (coll.mp h.symm)
    rw [if_neg zero,card_erase_of_mem (mem_erase.mpr ⟨diff,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
    omega

lemma fixed_sieve (h y : ℕ)
    (wide : (∏ r ∈ (Ioc 2 y).filter Nat.Prime, r) ≤ h) :
    ∃ t < h, y < (96*h^2-1+2*t).minFac ∧ y < (192*h^2-5-8*t).minFac := by
  classical
  let R := (Ioc 2 y).filter Nat.Prime
  let A := 96*h^2-1
  let C := 9*(64*h^2-1)
  have positive (r : ℕ) (hr : r∈R) : r≠0 := (mem_filter.mp hr).2.ne_zero
  have cop : Set.Pairwise (↑R : Set ℕ) (fun i j : ℕ => i.Coprime j) := by
    intro i hi j hj diff
    exact (Nat.coprime_primes (mem_filter.mp hi).2 (mem_filter.mp hj).2).mpr diff
  have res (r : ℕ) (hr : r∈R) :
      ∃ a : ℕ, (A : ZMod r)+2*a ≠ 0 ∧ (C : ZMod r)-4*(A+2*(a : ZMod r))≠0 := by
    have : Fact r.Prime := ⟨(mem_filter.mp hr).2⟩
    have odd := (mem_Ioc.mp (mem_filter.mp hr).1).1
    have eqn := local_classes r odd (A : ZMod r) (C : ZMod r)
    have nonempty : 0 < (univ.filter fun t : ZMod r => (A : ZMod r)+2*t ≠ 0 ∧
        (C : ZMod r)-4*(A+2*t)≠0).card := by rw [eqn]; split <;> omega
    obtain ⟨a,ha⟩ := card_pos.mp nonempty
    exact ⟨a.val,by simpa using (mem_filter.mp ha).2⟩
  let b (r : ℕ) := if hr : r∈R then (res r hr).choose else 0
  let t := Nat.chineseRemainderOfFinset b id R positive cop
  have lt : (t:ℕ) < h := lt_of_lt_of_le (Nat.chineseRemainderOfFinset_lt_prod b id positive cop) wide
  have hh : h≤h^2 := by simpa [pow_two] using Nat.mul_le_mul_left h (show 1≤h by omega)
  let P := A+2*(t:ℕ)
  let Q := 192*h^2-5-8*(t:ℕ)
  have sum : Q+4*P=C := by dsimp [P,Q,C,A]; omega
  have safe (r : ℕ) (hr : r∈R) : ¬r∣P ∧ ¬r∣Q := by
    have good := (res r hr).choose_spec
    have same : ((t:ℕ):ZMod r) = ((res r hr).choose : ZMod r) := by
      have eqn := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (t.property r hr)
      simpa [b,hr] using eqn
    have pp : (P:ZMod r)=(A:ZMod r)+2*(res r hr).choose := by simp [P,same]
    have qq : (Q:ZMod r)=(C:ZMod r)-4*(A+2*((res r hr).choose : ZMod r)) := by
      have eqn := congrArg (fun n : ℕ => (n:ZMod r)) sum
      push_cast at eqn
      rw [← pp]
      exact eq_sub_of_add_eq eqn
    exact ⟨fun dv => good.1 (pp.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr dv)),
      fun dv => good.2 (qq.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr dv))⟩
  have pair (n : ℕ) (large : 2≤n) (odd : n%2=1) (s : ∀ r∈R, ¬r∣n) : y<n.minFac := by
    by_contra! fail
    have hp := Nat.minFac_prime (show n≠1 by omega)
    have gt : 2<n.minFac := by
      have lo := hp.two_le
      have d := Nat.minFac_dvd n
      by_contra! le
      have eqn : n.minFac=2 := by omega
      rw [eqn] at d
      omega
    exact s n.minFac (mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt,fail⟩,hp⟩) (Nat.minFac_dvd n)
  refine ⟨t,lt,pair P ?_ ?_ (fun r hr => (safe r hr).1),pair Q ?_ ?_ (fun r hr => (safe r hr).2)⟩
  all_goals dsimp [P,Q,A] <;> omega

lemma growing_sieve (j : ℕ) :
    let h := 2^(3*j)
    let y := 3*j/2
    ∃ t<h, y<(96*h^2-1+2*t).minFac ∧ y<(192*h^2-5-8*t).minFac := by
  intro h y
  apply fixed_sieve
  calc
    _ ≤ primorial y := by
      unfold primorial
      apply prod_le_prod_of_subset_of_one_le'
      · intro r hr
        obtain ⟨hi,hp⟩ := mem_filter.mp hr
        exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Ioc.mp hi).2; omega),hp⟩
      · intro r hr _
        exact (mem_filter.mp hr).2.pos
    _ ≤ 4^y := primorial_le_four_pow y
    _ ≤ h := by
      rw [show (4:ℕ)=2^2 by decide,←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (show 2*y≤3*j by dsimp [y]; omega)

lemma many_rough (j : ℕ) :
    let h := 2^(3*j)
    2^j ≤ ((range h).filter fun t => j<(96*h^2-1+2*t).minFac ∧
      j<(192*h^2-5-8*t).minFac).card := by
  intro h
  obtain ⟨t,lt,lp,lq⟩ := growing_sieve j
  let P := primorial j
  let point (i : ℕ) := t%P+i*P
  have pos : 0<P := primorial_pos j
  have cap : 2^j*P≤h := by
    calc
      _ ≤ 2^j*4^j := Nat.mul_le_mul_left _ (primorial_le_four_pow j)
      _ = h := by rw [←mul_pow,show (2:ℕ)*4=2^3 by decide,←pow_mul]
  have hh : h≤h^2 := by
    simpa [pow_two] using Nat.mul_le_mul_left h (show 0<h from Nat.two_pow_pos _)
  have transfer (a b : ℕ) (bpos : 2≤b) (rough : j<a.minFac)
      (same : b ≡ a [MOD P]) : j<b.minFac := by
    by_contra! le
    have bp := Nat.minFac_prime (show b≠1 by omega)
    have divP : b.minFac ∣ P := bp.dvd_primorial_iff.mpr le
    have dv := (same.dvd_iff divP).mp (Nat.minFac_dvd b)
    have minle := Nat.minFac_le_of_dvd bp.two_le dv
    omega
  have sub : (range (2^j)).image point ⊆ ((range h).filter fun t =>
      j<(96*h^2-1+2*t).minFac ∧ j<(192*h^2-5-8*t).minFac) := by
    intro s hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    have le := Nat.mul_le_mul_right P (show i+1≤2^j from mem_range.mp hi)
    have modlt := Nat.mod_lt t pos
    have slt : point i<h := by dsimp [point]; rw [Nat.succ_mul] at le; omega
    have same : point i ≡ t [MOD P] := by simp [Nat.ModEq,point,Nat.add_mod]
    have sp := (same.mul_left 2).add_left (96*h^2-1)
    have left : j<(96*h^2-1+2*t).minFac := by change 3*j/2<(96*h^2-1+2*t).minFac at lp; omega
    have right : j<(192*h^2-5-8*t).minFac := by change 3*j/2<(192*h^2-5-8*t).minFac at lq; omega
    have tlt : t<h := lt
    have sq : 192*h^2-5-8*point i ≡ 192*h^2-5-8*t [MOD P] := by
      apply Nat.ModEq.add_right_cancel (same.mul_left 8)
      rw [Nat.sub_add_cancel (show 8*point i ≤ 192*h^2-5 by omega),
        Nat.sub_add_cancel (show 8*t≤192*h^2-5 by omega)]
    exact mem_filter.mpr ⟨mem_range.mpr slt,transfer _ _ (by omega) left sp,
      transfer _ _ (by omega) right sq⟩
  have inj : Function.Injective point := by
    intro i l eqn
    exact Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel eqn)
  simpa only [card_image_of_injective _ inj,card_range] using card_le_card sub

-- Uses note #934910 by animeinc on the parent.
lemma trial_iff {n b : ℕ} (lo : b<n) (large : 2≤n) (upper : n<(b+1)^2) :
    n.Prime ↔ n.Coprime b.factorial := by
  constructor
  · intro hp
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have := (Nat.Prime.dvd_factorial hp).mp h
    omega
  · intro cop
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨large, ?_⟩
    intro d hd hroot hdn
    have small : Nat.sqrt n < b+1 := Nat.sqrt_lt.mpr (by simpa [pow_two] using upper)
    have df := Nat.dvd_factorial (by omega : 0<d) (by omega : d≤b)
    have divides := Nat.dvd_gcd hdn df
    rw [cop.gcd_eq_one] at divides
    have := Nat.dvd_one.mp divides
    omega

lemma rough_iff_coprime {n y : ℕ} (hn : 2≤n) :
    y<n.minFac ↔ n.Coprime y.factorial := by
  constructor
  · intro gt
    by_contra h
    obtain ⟨r,hp,dn,df⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have lo := Nat.minFac_le_of_dvd hp.two_le dn
    have hi := hp.dvd_factorial.mp df
    omega
  · intro cop
    by_contra! le
    have fp := Nat.minFac_prime (show n≠1 by omega)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨_,fp,Nat.minFac_dvd n,fp.dvd_factorial.mpr le⟩) cop

lemma census (h z U : ℕ) (enough : 14*h ≤ U) (lo : U < 96*h^2-1)
    (width : 0<h) :
    let p := fun t : ℕ => 96*h^2-1+2*t
    let q := fun t : ℕ => 192*h^2-5-8*t
    let R := (range h).filter fun t => z<(p t).minFac ∧ z<(q t).minFac
    let V := (range h).filter fun t => ((p t)*(q t)).Coprime (Nat.factorialBinarySplitting z)
    let b := Nat.factorialBinarySplitting U
    (R.card, (R.filter fun t => ¬(p t).Prime).card,
      (R.filter fun t => ¬(q t).Prime).card,
      (R.filter fun t => (p t).Prime ∧ (q t).Prime).card) =
    (V.card,(V.filter fun t => ¬(p t).Coprime b).card,
      (V.filter fun t => ¬(q t).Coprime b).card,
      (V.filter fun t => ((p t)*(q t)).Coprime b).card) := by
  intro p q R V b
  have hh : h≤h^2 := by simpa [pow_two] using Nat.mul_le_mul_left h width
  have bounds (t : ℕ) (ht : t<h) : U<p t ∧ U<q t ∧ p t<(U+1)^2 ∧ q t<(U+1)^2 := by
    have sq := Nat.pow_le_pow_left enough 2
    have lt : U^2<(U+1)^2 := by nlinarith
    dsimp [p,q]
    have hsub := Nat.sub_add_cancel (show 1≤96*h^2 by omega)
    have hsub' := Nat.sub_add_cancel (show 5≤192*h^2 by omega)
    have hsub'' := Nat.sub_add_cancel (show 8*t≤192*h^2-5 by omega)
    constructor
    · omega
    constructor
    · omega
    constructor <;> nlinarith only [sq,lt,hh,ht,width,hsub,hsub',hsub'']
  have RV : R=V := by
    apply filter_congr
    intro t ht
    have e := bounds t (mem_range.mp ht)
    rw [rough_iff_coprime (n:=p t) (by omega),rough_iff_coprime (n:=q t) (by omega),
      ← Nat.factorial_eq_factorialBinarySplitting, Nat.coprime_mul_iff_left]
  rw [RV]
  have test (t : ℕ) (ht : t∈V) : ((p t).Prime ↔ (p t).Coprime b) ∧
      ((q t).Prime ↔ (q t).Coprime b) := by
    have e := bounds t (mem_range.mp (mem_filter.mp ht).1)
    dsimp [b]
    rw [← Nat.factorial_eq_factorialBinarySplitting]
    exact ⟨trial_iff e.1 (by omega) e.2.2.1,
      trial_iff e.2.1 (by omega) e.2.2.2⟩
  have l := @filter_congr ℕ (fun t => ¬(p t).Prime) (fun t => ¬(p t).Coprime b) _ _ V
  have r := @filter_congr ℕ (fun t => ¬(q t).Prime) (fun t => ¬(q t).Coprime b) _ _ V
  have lr : (V.filter fun t => (p t).Prime ∧ (q t).Prime) =
      V.filter fun t => ((p t)*(q t)).Coprime b := by
    apply filter_congr
    intro t ht
    rw [(test t ht).1,(test t ht).2,Nat.coprime_mul_iff_left]
  rw [l (fun t ht => not_congr (test t ht).1),r (fun t ht => not_congr (test t ht).2),lr]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 80000 in
theorem scale_4 :
    let p := fun t : ℕ => 96*4096^2-1+2*t
    let q := fun t : ℕ => 192*4096^2-5-8*t
    let R := (range 4096).filter fun t => 1536<(p t).minFac ∧ 1536<(q t).minFac
    (R.card, (R.filter fun t => ¬(p t).Prime).card,
      (R.filter fun t => ¬(q t).Prime).card,
      (R.filter fun t => (p t).Prime ∧ (q t).Prime).card) = (184,68,72,66) := by
  dsimp only
  exact (census 4096 1536 57344 (by decide) (by decide) (by decide)).trans (by decide +kernel)

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_ii_R2.H2 := by
  intro left right K
  obtain ⟨J,right⟩ := right
  obtain ⟨j,hj,hhit⟩ := left (max J K)
  have hright := right j ((le_max_left J K).trans hj)
  let h : ℕ := 2^(3*j)
  let z : ℕ := 6*2^(2*j)
  let p := fun t : ℕ => 96*h^2-1+2*t
  let q := fun t : ℕ => 192*h^2-5-8*t
  let T := (range h).filter fun t => z < (p t).minFac ∧ z < (q t).minFac
  have hc : z^3=216*h^2 := by
    dsimp [z,h]
    rw [mul_pow,←pow_mul,←pow_mul,show 2*j*3=3*j*2 by omega]
    norm_num
  have base : 2^(6*j+5+1)=64*h^2 := by
    rw [show 6*j+5+1=6+(3*j)*2 by omega,pow_add,pow_mul]
    rfl
  have hpos : 0<h := Nat.two_pow_pos _
  have hh : h≤h^2 := by
    simpa [pow_two] using Nat.mul_le_mul_left h (show 1≤h by omega)
  have lcount := incidence_count T p z (10*h) (by
    intro t ht
    obtain ⟨hr,hp,_⟩ := mem_filter.mp ht
    have lt := mem_range.mp hr
    refine ⟨?_,hp,?_,?_⟩ <;> dsimp [p] <;> try rw [hc]
    all_goals nlinarith only [hh,lt,hpos,Nat.sub_add_cancel (show 1≤96*h^2 by omega)]
    )
  have rcount := incidence_count T q z (14*h) (by
    intro t ht
    obtain ⟨hr,_,hq⟩ := mem_filter.mp ht
    have lt := mem_range.mp hr
    refine ⟨?_,hq,?_,?_⟩ <;> dsimp [q] <;> try rw [hc]
    all_goals nlinarith only [hh,lt,hpos,Nat.sub_add_cancel (show 5≤192*h^2 by omega),
      Nat.sub_add_cancel (show 8*t≤192*h^2-5 by omega)]
    )
  change 2*(_ : ℕ)<T.card at hhit
  change 2*(_ : ℕ)≤T.card at hright
  rw [lcount] at hhit
  rw [rcount] at hright
  obtain ⟨t,ht,pp,qp⟩ := sifted_intersection hhit hright
  have tw := tangent_window h t (mem_range.mp (mem_filter.mp ht).1)
  obtain ⟨lo,order,_,_,pos,hi,res⟩ := tw
  refine ⟨6*j+5,p t,q t,?_,pp,qp,?_,?_,?_,?_,?_,?_⟩
  · have := (le_max_right J K).trans hj
    omega
  · simpa only [base] using lo
  · simpa only [base] using lo.trans order
  · exact ne_of_lt order
  · simpa only [base] using pos
  · simpa only [base] using hi
  · simpa only [base] using res


end OMA.R_Erdos470_erdos_470_parts_ii_R2_H2_R1
