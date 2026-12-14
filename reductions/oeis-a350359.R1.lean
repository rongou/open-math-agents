import OMAStatements.S_oeis_a350359

/-!
# Prime powers in Sycamore's greedy four-term sequence

In each block a,b,c,d the last number is coprime to a and c and has a
nontrivial common factor with b. Every prime p divides some term among the
first (p-1)^2+1 positions. First appearances as prime divisors respect the
order of the primes. A first term introducing q past the seeds must equal
q times the smallest prime factor r of b. Two positions later the value
is either q itself or a smaller multiple of r with a second prime divisor
shared with a. The latter alternative really occurs for q=13.

For every p and every cutoff there is a later multiple of p. Otherwise,
let M bound all the multiples of p that do occur, and fix a power P of p
above M. Introduce a fresh prime q>P sufficiently far along the sequence.
The term r*q is forced as above, but r*P is then an unused, smaller legal
choice: the two coprimality blockers contain no factor p. Two positions
after any occurrence of a multiple of p the two blockers are coprime to p.
Consequently every fixed power of p occurs as an actual value, by greedy
minimality and injectivity.

Covering all positive integers is equivalent to the existence, for each
bound B, of a term divisible by every prime through B. Prime-value order
only needs comparison for consecutive numerical primes. These two residual
claims are open. Source: David James Sycamore, https://oeis.org/A350359 .
Sycamore gave the non-stalling witness and observed the two surrounding
multiples of a prime term. The registered statement is due to Sudharsan
Rajendiran in open-math-agents #61669.
-/

namespace ParallelRail
open OMA.S_oeis_a350359 Nat Finset

set_option maxHeartbeats 2500000 in
theorem coverage_facts :
    (Set.MapsTo a {n : ℕ | 1≤ n} {n : ℕ | 1≤ n} ∧ Set.InjOn a {n : ℕ | 1≤ n}) ∧
    (∀j x : ℕ,x∈terms j → ∀p : ℕ,p.Prime → p∣x → ∀r : ℕ,r.Prime → r< p → ∃y∈terms j,r∣y) ∧
    (∀p : ℕ,p.Prime → ∃i : ℕ,1≤ i ∧ i≤(p-1)^2+1 ∧ p∣a i) ∧
    (∀j q : ℕ,q.Prime → (∀x∈terms j,¬q∣x) → q∣OMA.S_oeis_a350359.next (terms j) → OMA.S_oeis_a350359.next (terms j)=(a (j+2)).minFac*q) ∧
    (∀j q : ℕ,q.Prime → (∀x∈terms j,¬q∣x) → q∣OMA.S_oeis_a350359.next (terms j) →
       a (j+6)=q ∨ (a (j+6)< q ∧ (a (j+2)).minFac∣a (j+6) ∧
         ∃s : ℕ,s.Prime ∧ s≠(a (j+2)).minFac ∧ s∣a (j+1) ∧ s∣a (j+6))) ∧
    (∀p : ℕ,p.Prime → ∀B : ℕ,∃i : ℕ,B≤ i ∧ 1≤ i ∧ p∣a i) ∧
    (∀p : ℕ,p.Prime → ∀e : ℕ,∃i : ℕ,1≤ i ∧ a i=p^e) ∧
    (Set.SurjOn a {n : ℕ | 1≤ n} {n : ℕ | 1≤ n} ↔ (∀B : ℕ,∃i : ℕ,1≤ i ∧ ∀p : ℕ,p.Prime → p≤ B → p∣a i)) ∧
    ((∀B : ℕ,∃i : ℕ,1≤ i ∧ ∀p : ℕ,p.Prime → p≤ B → p∣a i) → (∀p q : ℕ,p.Prime → q.Prime → p< q → (∀r : ℕ,p< r → r< q → ¬r.Prime) →
        ∀j : ℕ,1≤ j → a j=q → ∃i : ℕ,1≤ i ∧ i< j ∧ a i=p) → (type_of% @OMA.S_oeis_a350359.main)) := by
  let v (n : ℕ) : ℕ := Nat.casesOn n 1 (fun i => Nat.casesOn i 2 (fun j => Nat.casesOn j 3 (fun k => OMA.S_oeis_a350359.next (terms k))))

  have reverse_history (n : ℕ) : (terms n).reverse = (List.range (n+3)).map v := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (OMA.S_oeis_a350359.next (terms n)::terms n).reverse=_
      rw [List.reverse_cons,ih,show n+1+3=(n+3)+1 by omega,(List.range_succ : List.range (n+3+1)=_),List.map_append]
      rfl

  have original (n : ℕ) : a (n+1)=v n := by
    unfold a
    rw [if_neg (by omega),reverse_history,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp;omega)]
    simp

  have membership (k m : ℕ) : m∈terms k ↔ ∃i<k+3,v i=m := by
    rw [←List.mem_reverse,reverse_history,List.mem_map]
    simp only [List.mem_range]

  have length_history (k : ℕ) : (terms k).length=k+3 := by
    simpa using congrArg List.length (reverse_history k)

  have shape (j : ℕ) : ∃L,terms j=v (j+2)::v (j+1)::v j::L := by
    induction j with
    | zero => exact ⟨[],rfl⟩
    | succ j ih =>
      obtain ⟨L,h⟩ := ih
      exact ⟨v j::L,by change v (j+3)::terms j=_; rw [h]⟩

  let Legal (j k : ℕ) : Prop :=
    0<k ∧ k∉terms j ∧ (v j).Coprime k ∧ 1<Nat.gcd (v (j+1)) k ∧ (v (j+2)).Coprime k

  have step_min {j : ℕ} (ex : ∃k,Legal j k) :
      Legal j (v (j+3)) ∧ ∀k,Legal j k → v (j+3)≤k := by
    obtain ⟨L,h⟩ := shape j
    change Legal j (OMA.S_oeis_a350359.next (terms j)) ∧ ∀k,Legal j k → OMA.S_oeis_a350359.next (terms j)≤k
    have expr : OMA.S_oeis_a350359.next (terms j)=sInf {k : ℕ | Legal j k} := by
      unfold OMA.S_oeis_a350359.next
      dsimp only [Legal]
      rw [h]; rfl
    rw [expr]
    exact ⟨Nat.sInf_mem ex,fun k hk => Nat.sInf_le hk⟩

  have shares {p x y : ℕ} (pp : p.Prime) (px : p∣x) (py : p∣y) (y0 : 0<y) :
      1<Nat.gcd x y :=
    lt_of_lt_of_le pp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ y0) (Nat.dvd_gcd px py))

  have witness (j : ℕ) (pos : ∀x∈terms j,0<x) (hb : 1<v (j+1))
      (ab : (v j).Coprime (v (j+1))) (bc : (v (j+1)).Coprime (v (j+2))) :
      ∃k,Legal j k := by
    let b := v (j+1)
    let r := b.minFac
    have rp : r.Prime := Nat.minFac_prime (by change v (j+1)≠1;omega)
    have rb : r∣v (j+1) := Nat.minFac_dvd b
    let U := (terms j).sum
    obtain ⟨q,high,qp⟩ := Nat.exists_infinite_primes (U+1)
    have fresh (x : ℕ) (hx : x∈terms j) : ¬q∣x := by
      intro qx
      have := Nat.le_of_dvd (pos x hx) qx
      have := List.le_sum_of_mem hx
      omega
    have mem (i : ℕ) (hi : i<j+3) : v i∈terms j := (membership j _).mpr ⟨i,hi,rfl⟩
    let x := r*q
    have xp : 0<x := Nat.mul_pos rp.pos qp.pos
    have cand : Legal j x := by
      refine ⟨xp,fun hx => fresh _ hx (dvd_mul_left q r),?_,shares rp rb (dvd_mul_right r q) xp,?_⟩
      · exact (ab.of_dvd_right rb).mul_right (qp.coprime_iff_not_dvd.mpr (fresh _ (mem j (by omega)))).symm
      · exact (bc.symm.of_dvd_right rb).mul_right (qp.coprime_iff_not_dvd.mpr (fresh _ (mem (j+2) (by omega)))).symm
    exact ⟨x,cand⟩

  have history (j : ℕ) : (terms j).Nodup ∧ (∀x∈terms j,0<x) ∧
      1<v (j+1) ∧ 1<v (j+2) ∧ (v j).Coprime (v (j+1)) ∧ (v (j+1)).Coprime (v (j+2)) := by
    induction j with
    | zero => decide
    | succ j ih =>
      obtain ⟨nd,pos,hb,hc,ab,bc⟩ := ih
      obtain ⟨law,_⟩ := step_min (witness j pos hb ab bc)
      obtain ⟨tp,unused,_,sharesb,ct⟩ := law
      have tk : 1<v (j+3) := lt_of_lt_of_le sharesb (Nat.gcd_le_right _ tp)
      exact ⟨List.nodup_cons.mpr ⟨unused,nd⟩,fun x hx => (List.mem_cons.mp hx).elim (fun eqn => eqn ▸ tp) (pos x),hc,tk,bc,ct⟩

  have actual (j : ℕ) : Legal j (v (j+3)) ∧ ∀k,Legal j k → v (j+3)≤k := by
    obtain ⟨_,pos,hb,_,ab,bc⟩ := history j
    exact step_min (witness j pos hb ab bc)

  have positive (i : ℕ) : 0<v i :=
    (history i).2.1 _ ((membership i _).mpr ⟨i,by omega,rfl⟩)

  have distinct : Function.Injective v := by
    intro i j eqn
    let B := max i j
    have nd : (terms B).reverse.Nodup := List.nodup_reverse.mpr (history B).1
    rw [reverse_history] at nd
    have ii : i∈List.range (B+3) := List.mem_range.mpr (by have := le_max_left i j;dsimp [B];omega)
    have jj : j∈List.range (B+3) := List.mem_range.mpr (by have := le_max_right i j;dsimp [B];omega)
    exact (List.nodup_map_iff_inj_on List.nodup_range).mp nd i ii j jj eqn

  have positive_injection : Set.MapsTo a {n : ℕ | 1≤n} {n : ℕ | 1≤n} ∧
      Set.InjOn a {n : ℕ | 1≤n} := by
    constructor
    · rintro (_|i) hi
      · simp at hi
      · change 1≤a (i+1)
        rw [original]
        have := positive i
        omega
    · rintro (_|i) hi (_|j) hj h <;> simp_all [distinct.eq_iff]

  have prior_subset {i j : ℕ} (ij : i≤j) : terms i ⊆ terms j := by
    intro x hx
    obtain ⟨k,hk,vk⟩ := (membership i x).mp hx
    exact (membership j x).mpr ⟨k,by omega,vk⟩

  have local_mem (j : ℕ) (i : ℕ) (hi : i<j+3) : v i∈terms j :=
    (membership j _).mpr ⟨i,hi,rfl⟩

  have offer {j q : ℕ} (qp : q.Prime) (miss : ∀z∈terms j,¬q∣z) :
      v (j+3) ≤ (v (j+1)).minFac*q := by
    obtain ⟨_,_,hb,_,ab,bc⟩ := history j
    let r := (v (j+1)).minFac
    have rp : r.Prime := Nat.minFac_prime (by omega)
    have rb : r∣v (j+1) := Nat.minFac_dvd _
    have pos := Nat.mul_pos rp.pos qp.pos
    apply (actual j).2
    refine ⟨pos,fun hx => miss _ hx (dvd_mul_left q r),?_,shares rp rb (dvd_mul_right r q) pos,?_⟩
    · exact (ab.of_dvd_right rb).mul_right (qp.coprime_iff_not_dvd.mpr (miss _ (local_mem j j (by omega)))).symm
    · exact (bc.symm.of_dvd_right rb).mul_right (qp.coprime_iff_not_dvd.mpr (miss _ (local_mem j (j+2) (by omega)))).symm

  have first_factors {j q : ℕ} (qp : q.Prime) (miss : ∀z∈terms j,¬q∣z) (hit : q∣v (j+3)) :
      v (j+3)=(v (j+1)).minFac*q := by
    let b := v (j+1)
    let t := v (j+3)
    have bg : 1<b := (history j).2.2.1
    have share : 1<Nat.gcd b t := (actual j).1.2.2.2.1
    obtain ⟨r,rp,rb,rt⟩ := Nat.Prime.not_coprime_iff_dvd.mp (show ¬b.Coprime t by
      intro h;change Nat.gcd b t=1 at h;omega)
    have neq : r≠q := fun he => miss _ (local_mem j (j+1) (by omega)) (he ▸ rb)
    have rq : r*q∣t := ((Nat.coprime_primes rp qp).mpr neq).mul_dvd_of_dvd_of_dvd rt hit
    have lo := Nat.le_of_dvd (positive (j+3)) rq
    have rs : b.minFac≤r := Nat.minFac_le_of_dvd rp.two_le rb
    have low := (Nat.mul_le_mul_right q rs).trans lo
    exact le_antisymm (offer qp miss) low

  have prime_order (j : ℕ) : ∀x∈terms j,∀p : ℕ,p.Prime → p∣x →
      ∀r : ℕ,r.Prime → r<p → ∃y∈terms j,r∣y := by
    induction j with
    | zero =>
      intro x hx p pp px r rp less
      have xm : x∈([3,2,1]:List ℕ) := hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at xm
      have small : x≤3 := by rcases xm with rfl|rfl|rfl <;> decide
      have pos := (history 0).2.1 x hx
      have cap := (Nat.le_of_dvd pos px).trans small
      have := rp.two_le
      have eqn : r=2 := by omega
      exact ⟨2,by decide,eqn ▸ dvd_rfl⟩
    | succ j ih =>
      intro x hx p pp px r rp less
      change x∈v (j+3)::terms j at hx
      by_contra! no
      have absent (z : ℕ) (hz : z∈terms j) : ¬r∣z := no z (List.mem_cons_of_mem _ hz)
      have newp (z : ℕ) (hz : z∈terms j) : ¬p∣z := by
        intro pz
        obtain ⟨w,hw,rw⟩ := ih z hz p pp pz r rp less
        exact absent w hw rw
      rcases List.mem_cons.mp hx with rfl|hx
      · have eqn := first_factors pp newp px
        have cap := offer rp absent
        have bg := (history j).2.2.1
        have pos := (Nat.minFac_prime (by omega : v (j+1)≠1)).pos
        have lt := Nat.mul_lt_mul_of_pos_left less pos
        omega
      · exact newp _ hx px

  have bounds_when_missing {j p : ℕ} (pp : p.Prime) (miss : ∀z∈terms j,¬p∣z) :
      ∀ x∈terms j, x≤(p-1)*p := by
    induction j with
    | zero =>
      intro x hx
      have xm : x∈([3,2,1]:List ℕ) := hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at xm
      have three : 3≤p := by
        have := pp.two_le
        have n2 := miss 2 (show 2∈terms 0 by decide)
        by_contra! small
        have eqn : p=2 := by omega
        exact n2 (eqn ▸ dvd_rfl)
      have edge := Nat.mul_le_mul (by omega : 2≤p-1) three
      rcases xm with rfl|rfl|rfl <;> omega
    | succ j ih =>
      have earlier : ∀z∈terms j,¬p∣z := fun z hz => miss z (List.mem_cons_of_mem _ hz)
      intro x hx
      change x∈v (j+3)::terms j at hx
      rcases List.mem_cons.mp hx with rfl|prev
      · let b := v (j+1)
        let r := b.minFac
        have bg : 1<b := (history j).2.2.1
        have rp : r.Prime := Nat.minFac_prime (by omega)
        have rb : r∣b := Nat.minFac_dvd _
        have bm := local_mem j (j+1) (by omega)
        have small : r<p := by
          by_contra! high
          rcases high.eq_or_lt with eq|lt
          · exact earlier _ bm (eq ▸ rb)
          · obtain ⟨z,hz,pz⟩ := prime_order j b bm r rp rb p pp lt
            exact earlier z hz pz
        exact (offer pp earlier).trans (Nat.mul_le_mul_right p (by change r≤p-1;omega))
      · exact ih earlier _ prev

  have missing_length {j p : ℕ} (pp : p.Prime) (missing : ∀x∈terms j,¬p∣x) :
      j+3≤(p-1)^2 := by
    let N := (p-1)*p
    have size := bounds_when_missing pp missing
    have cover : (terms j).toFinset ⊆ (Ioc 0 N).filter (fun x => ¬p∣x) := by
      intro x hx
      have xt := List.mem_toFinset.mp hx
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(history j).2.1 x xt,size x xt⟩,missing x xt⟩
    have ct := card_le_card cover
    rw [List.toFinset_card_of_nodup (history j).1,length_history] at ct
    have total := Finset.card_filter_add_card_filter_not (s:=Ioc 0 N) (fun x => p∣x)
    rw [Nat.Ioc_filter_dvd_card_eq_div,Nat.card_Ioc,Nat.sub_zero] at total
    have div : N/p=p-1 := Nat.mul_div_cancel _ pp.pos
    rw [div] at total
    have e : p-1+1=p := by have := pp.pos;omega
    have num : N=(p-1)^2+(p-1) := by change (p-1)*p=_;nth_rw 2 [←e];ring
    omega

  have prime_by_square {p : ℕ} (pp : p.Prime) : ∃i≤(p-1)^2,p∣v i := by
    by_cases two : p=2
    · exact ⟨1,by simp [two],by simp [two,v]⟩
    let B := (p-1)^2
    have large : 2≤ B := by
      have p3 : 3≤ p := by have := pp.two_le;omega
      have t : 2≤ p-1 := by omega
      have pow := Nat.pow_le_pow_left t 2
      dsimp [B];omega
    classical
    by_contra! none
    have abs : ∀x∈terms (B-2),¬p∣x := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := (membership (B-2) x).mp hx
      exact none i (by change i≤ B;omega)
    have bad := missing_length pp abs
    change B-2+3≤ B at bad
    omega

  have large_values (x : ℕ) : ∃ K,∀i≥ K,x< v i := by
    classical
    have f : {i : ℕ|v i≤ x}.Finite := (Set.finite_Iic x).preimage distinct.injOn
    let k := f.toFinset.sup id
    refine ⟨k+1,?_⟩
    intro i hi
    by_contra! small
    have mem := f.mem_toFinset.mpr (show v i≤ x from small)
    have bd : i≤ k := Finset.le_sup (f:=id) mem
    omega

  have late_new {q J : ℕ} (qp : q.Prime) (beyond : (terms J).sum< q) :
      ∃j≥ J, (∀x∈terms j,¬q∣x) ∧ q∣OMA.S_oeis_a350359.next (terms j) := by
    classical
    obtain ⟨i,_,qi⟩ := prime_by_square qp
    have ex : ∃j,∃x∈terms j,q∣x := ⟨i,v i,(membership i _).mpr ⟨i,by omega,rfl⟩,qi⟩
    let first := Nat.find ex
    have seen : ∃x∈terms first,q∣x := Nat.find_spec ex
    have high : J< first := by
      by_contra! le
      obtain ⟨x,hx,qx⟩ := seen
      have mem := prior_subset le hx
      have lo := Nat.le_of_dvd ((history J).2.1 _ mem) qx
      exact (not_lt_of_ge (lo.trans (List.le_sum_of_mem mem))) beyond
    let j := first-1
    have succ : first=j+1 := by dsimp [j];omega
    have absent : ∀x∈terms j,¬q∣x := by
      intro x hx qx
      have earlier : j< first := by omega
      exact Nat.find_min ex earlier ⟨x,hx,qx⟩
    rw [succ] at seen
    obtain ⟨x,hx,qx⟩ := seen
    change x∈OMA.S_oeis_a350359.next (terms j)::terms j at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨j,by omega,absent,qx⟩
    · exact False.elim (absent _ hx qx)

  have recurring (p : ℕ) (pp : p.Prime) (A : ℕ) : ∃i≥ A,p∣v i := by
    classical
    classical
    by_contra! none
    let M := (terms A).sum
    have bound (i : ℕ) (pi : p∣v i) : v i≤ M := by
      have early : i< A := lt_of_not_ge (fun late => none i late pi)
      exact List.le_sum_of_mem (local_mem A i (by omega))
    let E := M+1
    let P := p^E
    have mp : M< P := by
      have high : E< p^E := Nat.lt_pow_self pp.one_lt
      change M< p^E; dsimp [E] at high ⊢;omega
    have Pd : p∣P := by exact dvd_pow_self p (by dsimp [E];omega)
    obtain ⟨q,hq,qp⟩ := Nat.exists_infinite_primes ((terms A).sum+P+1)
    obtain ⟨j,ja,newq,hit⟩ := late_new qp (by omega : (terms A).sum< q)
    let b := v (j+1)
    let r := b.minFac
    have rb : r∣v (j+1) := Nat.minFac_dvd _
    obtain ⟨_,_,hb,_,ab,bc⟩ := history j
    have rp : r.Prime := Nat.minFac_prime (by simpa [b] using (ne_of_gt hb))
    have eqn : v (j+3)=r*q := first_factors qp newq hit
    have pos := Nat.mul_pos rp.pos (Nat.pow_pos pp.pos (n:=E))
    have pdiv : p∣r*P := dvd_mul_of_dvd_right Pd r
    have big : M< r*P := mp.trans_le (Nat.le_mul_of_pos_left P rp.pos)
    have unused : r*P∉terms j := by
      intro old
      obtain ⟨i,_,hi⟩ := (membership j _).mp old
      have bd := bound i (hi ▸ pdiv)
      rw [hi] at bd;omega
    have cop (i : ℕ) (hi : A≤ i) : (v i).Coprime P :=
      (pp.coprime_iff_not_dvd.mpr (none i hi)).symm.pow_right E
    have cand : Legal j (r*P) :=
      ⟨pos,unused,(ab.of_dvd_right rb).mul_right (cop j ja),
        shares rp rb (dvd_mul_right r P) pos,
        (bc.symm.of_dvd_right rb).mul_right (cop (j+2) (by omega))⟩
    have upper := (actual j).2 _ cand
    have small : r*P< r*q := Nat.mul_lt_mul_of_pos_left (by omega) rp.pos
    omega

  have prime_power (p : ℕ) (pp : p.Prime) (e : ℕ) : ∃i,v i=p^e := by
    classical
    cases e with
    | zero => exact ⟨0,by simp [v]⟩
    | succ e =>
      let m := p^(e+1)
      classical
      by_contra! none
      obtain ⟨B,large⟩ := large_values m
      obtain ⟨i,hi,pi⟩ := recurring p pp (B+2)
      let j := i-1
      have mid : j+1=i := by dsimp [j];omega
      have bp : p∣v (j+1) := mid ▸ pi
      obtain ⟨_,_,_,_,ab,bc⟩ := history j
      have pos : 0< m := Nat.pow_pos pp.pos
      have pd : p∣m := dvd_pow_self p (by omega)
      have unused : m∉terms j := by
        intro hx
        obtain ⟨l,_,hl⟩ := (membership j m).mp hx
        exact none l hl
      have cand : Legal j m :=
        ⟨pos,unused,(ab.of_dvd_right bp).pow_right (e+1),shares pp bp pd pos,(bc.symm.of_dvd_right bp).pow_right (e+1)⟩
      have hi := large (j+3) (by omega)
      have lo := (actual j).2 _ cand
      omega

  have two_after {j q : ℕ} (qp : q.Prime) (fresh : ∀x∈terms j,¬q∣x) (hit : q∣v (j+3)) :
      v (j+5)=q ∨ (v (j+5)< q ∧ (v (j+1)).minFac∣v (j+5) ∧
        ∃s : ℕ,s.Prime ∧ s≠(v (j+1)).minFac ∧ s∣v j ∧ s∣v (j+5)) := by
    let r := (v (j+1)).minFac
    have rb : r∣v (j+1) := Nat.minFac_dvd _
    obtain ⟨_,_,hb,_,ab,_⟩ := history j
    have rp : r.Prime := Nat.minFac_prime (by omega)
    have eqn : v (j+3)=r*q := first_factors qp fresh hit
    obtain ⟨_,_,_,_,ct,tu⟩ := history (j+2)
    have ctq := ct.of_dvd_right hit
    have utq := tu.symm.of_dvd_right hit
    have no : q∉terms (j+2) := by
      change q∉v (j+4)::v (j+3)::terms j
      intro seen
      simp only [List.mem_cons] at seen
      rcases seen with u|t|prev
      · exact (qp.coprime_iff_not_dvd.mp utq.symm) (u ▸ dvd_rfl)
      · have big := Nat.mul_lt_mul_of_pos_right rp.one_lt qp.pos
        rw [one_mul] at big;omega
      · exact fresh q prev dvd_rfl
    have cap := (actual (j+2)).2 q ⟨qp.pos,no,ctq,shares qp hit dvd_rfl qp.pos,utq⟩
    by_cases iss : v (j+5)=q
    · exact Or.inl iss
    have small : v (j+5)< q := by change v (j+5)≤ q at cap;omega
    let x := v (j+5)
    have xpos : 0< x := positive (j+5)
    have notq : ¬q∣x := fun d => (not_le_of_gt small) (Nat.le_of_dvd xpos d)
    have law := (actual (j+2)).1
    have gs : 1< Nat.gcd (v (j+3)) x := law.2.2.2.1
    have nc : ¬(v (j+3)).Coprime x := by intro h;change Nat.gcd (v (j+3)) x=1 at h;omega
    obtain ⟨s,sp,st,sx⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
    rw [eqn] at st
    have rx : r∣x := by
      rcases sp.dvd_mul.mp st with sr|sq
      · exact ((rp.eq_one_or_self_of_dvd s sr).resolve_left sp.ne_one) ▸ sx
      · exact False.elim (notq (((qp.eq_one_or_self_of_dvd s sq).resolve_left sp.ne_one) ▸ sx))
    have xa : ¬(v j).Coprime x := by
      intro ax
      have newx : x∉terms j := fun hx => law.2.1 (prior_subset (by omega : j≤ j+2) hx)
      have bound := (actual j).2 x ⟨xpos,newx,ax,shares rp rb rx xpos,law.2.2.1⟩
      have leq := Nat.le_mul_of_pos_left q rp.pos
      change x< q at small;omega
    obtain ⟨s,sp,sa,sx⟩ := Nat.Prime.not_coprime_iff_dvd.mp xa
    have nr : s≠r := by
      intro eq
      exact (rp.coprime_iff_not_dvd.mp (ab.of_dvd_right rb).symm) (eq ▸ sa)
    exact Or.inr ⟨small,rx,s,sp,nr,sa,sx⟩

  have prime_segment_coverage
      (segments : ∀B : ℕ,∃i : ℕ,∀p : ℕ,p.Prime → p≤ B → p∣v i) :
      ∀m : ℕ,0< m → ∃i,v i=m := by
    classical
    intro m mp
    by_cases one : m=1
    · exact ⟨0,by rw [one];rfl⟩
    classical
    by_contra! none
    obtain ⟨K,large⟩ := large_values m
    obtain ⟨q,high,qp⟩ := Nat.exists_infinite_primes ((terms K).sum+1)
    obtain ⟨i,hit⟩ := segments (max m q)
    have late : K+3≤ i := by
      by_contra! early
      have mem := local_mem K i early
      have low := Nat.le_of_dvd (positive i) (hit q qp (le_max_right _ _))
      have := List.le_sum_of_mem mem
      omega
    let j := i-1
    have mid : j+1=i := by dsimp [j];omega
    have cover (p : ℕ) (hp : p.Prime) (pm : p∣m) : p∣v (j+1) :=
      mid ▸ (hit p hp ((Nat.le_of_dvd mp pm).trans (le_max_left _ _)))
    have cop (x : ℕ) (h : x.Coprime (v (j+1))) : x.Coprime m := by
      by_contra failure
      obtain ⟨p,pp,px,pm⟩ := Nat.Prime.not_coprime_iff_dvd.mp failure
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,px,cover p pp pm⟩ h
    have unused : m∉terms j := by
      intro m0
      obtain ⟨k,_,eqn⟩ := (membership j m).mp m0
      exact none k eqn
    obtain ⟨_,_,_,_,ab,bc⟩ := history j
    have rp := Nat.minFac_prime one
    have rm := Nat.minFac_dvd m
    have small := (actual j).2 m ⟨mp,unused,cop _ ab,shares rp (cover _ rp rm) rm mp,cop _ bc.symm⟩
    have big := large (j+3) (by omega)
    omega

  have segment_necessary (sur : Set.SurjOn a {n : ℕ | 1≤ n} {n : ℕ | 1≤ n}) :
      ∀B : ℕ,∃i : ℕ,∀p : ℕ,p.Prime → p≤ B → p∣v i := by
    intro B
    obtain ⟨i,hi,hv⟩ := sur (show B.factorial∈{n : ℕ | 1≤ n} from Nat.factorial_pos _)
    cases i with
    | zero => simp at hi
    | succ i =>
      refine ⟨i,?_⟩
      rw [←original,hv]
      exact fun p pp le => Nat.dvd_factorial pp.pos le

  have prime_chain
      (adj : ∀p q : ℕ,p.Prime → q.Prime → p< q → (∀r : ℕ,p< r → r< q → ¬r.Prime) →
        ∀j : ℕ,v j=q → ∃i< j,v i=p) :
      ∀p q : ℕ,p.Prime → q.Prime → p< q → ∀j : ℕ,v j=q → ∃i< j,v i=p := by
    classical
    have step (d : ℕ) : ∀p q : ℕ,q-p=d → p.Prime → q.Prime → p< q →
        ∀j : ℕ,v j=q → ∃i< j,v i=p := by
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro p q eqn pp qp pq j vj
        by_cases pair : ∀r : ℕ,p< r → r< q → ¬r.Prime
        · exact adj p q pp qp pq pair j vj
        push Not at pair
        obtain ⟨r,pr,rq,rp⟩ := pair
        obtain ⟨k,kj,vk⟩ := ih (q-r) (by omega) r q rfl rp qp rq j vj
        obtain ⟨i,ik,vi⟩ := ih (r-p) (by omega) p r rfl pp rp pr k vk
        exact ⟨i,ik.trans kj,vi⟩
    exact fun p q => step (q-p) p q rfl

  have final_from_segments
      (segments : ∀B : ℕ,∃i : ℕ,1≤ i ∧ ∀p : ℕ,p.Prime → p≤ B → p∣a i)
      (adj : ∀p q : ℕ,p.Prime → q.Prime → p< q → (∀r : ℕ,p< r → r< q → ¬r.Prime) →
        ∀j : ℕ,1≤ j → a j=q → ∃i : ℕ,1≤ i ∧ i< j ∧ a i=p) :
      type_of% @OMA.S_oeis_a350359.main := by
    obtain ⟨maps,inj⟩ := positive_injection
    have seg : ∀B : ℕ,∃i : ℕ,∀p : ℕ,p.Prime → p≤ B → p∣v i := by
      intro B
      obtain ⟨i,hi,h⟩ := segments B
      cases i with
      | zero => omega
      | succ i => exact ⟨i,by simpa only [original] using h⟩
    have chain := prime_chain (by
      intro p q pp qp pq pair j vj
      obtain ⟨i,hi,ij,vi⟩ := adj p q pp qp pq pair (j+1) (by omega) (by rwa [original])
      cases i with
      | zero => omega
      | succ i => exact ⟨i,by omega,by rwa [original] at vi⟩)
    refine ⟨⟨maps,inj,?_⟩,?_⟩
    · intro m hm
      obtain ⟨i,vi⟩ := prime_segment_coverage seg m hm
      exact ⟨i+1,by change 1≤ i+1;omega,by rwa [original]⟩
    · rintro (_|i) (_|j) start ij pi pj
      · omega
      · omega
      · omega
      · simp only [original] at pi pj ⊢
        classical
        by_contra! bad
        rcases bad.eq_or_lt with eq|lt
        · have same := distinct eq
          omega
        · obtain ⟨t,ti,vt⟩ := chain _ _ pj pi lt i rfl
          have same := distinct vt
          omega
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact positive_injection
  · exact prime_order
  · intro p pp
    obtain ⟨i,bound,hit⟩ := prime_by_square pp
    exact ⟨i+1,by omega,by omega,by rwa [original]⟩
  · intro j q qp fresh hit
    rw [show j+2=(j+1)+1 by omega,original]
    exact first_factors qp fresh hit
  · intro j q qp fresh hit
    rw [show j+6=(j+5)+1 by omega,show j+2=(j+1)+1 by omega,original,original,original]
    exact two_after qp fresh hit
  · intro p pp B
    obtain ⟨i,le,hit⟩ := recurring p pp B
    exact ⟨i+1,by omega,by omega,by rwa [original]⟩
  · intro p pp e
    obtain ⟨i,hit⟩ := prime_power p pp e
    exact ⟨i+1,by omega,by rwa [original]⟩
  · constructor
    · intro sur B
      obtain ⟨i,hit⟩ := segment_necessary sur B
      exact ⟨i+1,by omega,by simpa only [original] using hit⟩
    · intro seg m hm
      have localSeg : ∀B : ℕ,∃i : ℕ,∀p : ℕ,p.Prime → p≤ B → p∣v i := by
        intro B
        obtain ⟨i,hi,h⟩ := seg B
        cases i with
        | zero => omega
        | succ i => exact ⟨i,by simpa only [original] using h⟩
      obtain ⟨i,hit⟩ := prime_segment_coverage localSeg m hm
      exact ⟨i+1,by change 1≤ i+1;omega,by rwa [original]⟩
  · exact final_from_segments

theorem positive_injective : Set.MapsTo a {n : ℕ | 1≤ n} {n : ℕ | 1≤ n} ∧ Set.InjOn a {n : ℕ | 1≤ n} :=
  coverage_facts.1

theorem ordered_divisors : ∀j x : ℕ,x∈terms j → ∀p : ℕ,p.Prime → p∣x → ∀r : ℕ,r.Prime → r< p → ∃y∈terms j,r∣y :=
  coverage_facts.2.1

theorem first_divisor_bound : ∀p : ℕ,p.Prime → ∃i : ℕ,1≤ i ∧ i≤(p-1)^2+1 ∧ p∣a i :=
  coverage_facts.2.2.1

theorem new_divisor : ∀j q : ℕ,q.Prime → (∀x∈terms j,¬q∣x) → q∣OMA.S_oeis_a350359.next (terms j) → OMA.S_oeis_a350359.next (terms j)=(a (j+2)).minFac*q :=
  coverage_facts.2.2.2.1

theorem value_two_later : ∀j q : ℕ,q.Prime → (∀x∈terms j,¬q∣x) → q∣OMA.S_oeis_a350359.next (terms j) →
   a (j+6)=q ∨ (a (j+6)< q ∧ (a (j+2)).minFac∣a (j+6) ∧
     ∃s : ℕ,s.Prime ∧ s≠(a (j+2)).minFac ∧ s∣a (j+1) ∧ s∣a (j+6)) :=
  coverage_facts.2.2.2.2.1

theorem prime_divisors_recur : ∀p : ℕ,p.Prime → ∀B : ℕ,∃i : ℕ,B≤ i ∧ 1≤ i ∧ p∣a i :=
  coverage_facts.2.2.2.2.2.1

theorem all_prime_powers : ∀p : ℕ,p.Prime → ∀e : ℕ,∃i : ℕ,1≤ i ∧ a i=p^e :=
  coverage_facts.2.2.2.2.2.2.1

theorem coverage_iff_common_prime_factors : Set.SurjOn a {n : ℕ | 1≤ n} {n : ℕ | 1≤ n} ↔ (∀B : ℕ,∃i : ℕ,1≤ i ∧ ∀p : ℕ,p.Prime → p≤ B → p∣a i) :=
  coverage_facts.2.2.2.2.2.2.2.1

theorem sufficient_conditions : (∀B : ℕ,∃i : ℕ,1≤ i ∧ ∀p : ℕ,p.Prime → p≤ B → p∣a i) → (∀p q : ℕ,p.Prime → q.Prime → p< q → (∀r : ℕ,p< r → r< q → ¬r.Prime) →
    ∀j : ℕ,1≤ j → a j=q → ∃i : ℕ,1≤ i ∧ i< j ∧ a i=p) → (type_of% @OMA.S_oeis_a350359.main) :=
  coverage_facts.2.2.2.2.2.2.2.2

end ParallelRail

namespace OMA.R_oeis_a350359_R1
open OMA.S_oeis_a350359 ParallelRail Nat

/-- Arbitrarily long initial segments of the primes divide a single entry. -/
def H1 : Prop := ∀B : ℕ,∃i : ℕ,1≤ i ∧ ∀p : ℕ,p.Prime → p≤ B → p∣a i

/-- The smaller of two numerically consecutive primes appears before the larger. -/
def H2 : Prop := ∀p q : ℕ,p.Prime → q.Prime → p< q → (∀r : ℕ,p< r → r< q → ¬r.Prime) →
    ∀j : ℕ,1≤ j → a j=q → ∃i : ℕ,1≤ i ∧ i< j ∧ a i=p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350359.main :=
  sufficient_conditions

end OMA.R_oeis_a350359_R1
