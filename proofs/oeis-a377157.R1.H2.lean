import OMAReductions.R_oeis_a377157_R1



/-!
The proof reduces the permutation claim to infinitely many prime-valued terms. After
all terms are larger than a fixed missing number, each prime predecessor is
coprime to that number, so another prime hit would force the next term below it.

If prime hits stop, any two consecutive late composite terms have a common prime.
An unused common prime bounds the next term by the previous one. A used common
prime is bounded, and some one of its first linearly many multiples is unused.
This bounds all terms linearly in their indices.

Choose a product R of unused large primes for which the proportion of integers
coprime to R is small. No divisor prime of R can divide two consecutive late
terms, since that prime would be an admissible unused candidate. A sufficiently
large power of R therefore never appears. That power would be admissible after
any two consecutive terms both having a common factor with R. At least one term
in each sufficiently late pair is thus coprime to R, contradicting the count of
such integers in the linear range.
-/

open OMA.S_oeis_a377157
namespace Astra377157
noncomputable def b (n:ℕ) := (terms n).headD 0
theorem bzero : b 0=3 := rfl
theorem bs (j:ℕ) : b (j+1)=next (terms j) := rfl
theorem pen (j:ℕ) : ((terms (j+1)).drop 1).headD 0=b j := rfl

theorem fresh (L:List ℕ) (u v:ℕ) (hu:1 < u) (hv:1 < v) :
    ∃x:ℕ,0<x ∧ x∉L ∧ Ok x u v := by
  classical
  let M:=L.sum+u+v+1
  obtain ⟨q,le,pr⟩:=Nat.exists_infinite_primes M
  have uq:u<q := by dsimp [M] at le;omega
  have vq:v<q := by dsimp [M] at le;omega
  have lq:L.sum<q := by dsimp [M] at le;omega
  have unused {x:ℕ} (hx:q≤x) : x∉L := fun mem=>
    (not_le_of_gt (lt_of_lt_of_le lq hx)) (List.single_le_sum (fun _ _=>Nat.zero_le _) _ mem)
  by_cases has:u.Prime ∨ v.Prime
  · refine ⟨q,pr.pos,unused le_rfl,fun pu=>?_,fun pv=>?_,fun h1 h2=>(has.elim h1 h2).elim⟩
    · exact (pr.coprime_iff_not_dvd.mpr (fun d=>by have := Nat.le_of_dvd (by omega) d;omega))
    · exact (pr.coprime_iff_not_dvd.mpr (fun d=>by have := Nat.le_of_dvd (by omega) d;omega))
  · have qpos:=pr.pos
    refine ⟨q*(u*v),by positivity,unused (Nat.le_mul_of_pos_right _ (by positivity)),?_,?_,?_⟩
    · exact fun h=>(has (Or.inl h)).elim
    · exact fun h=>(has (Or.inr h)).elim
    · intro _ _
      rw [Nat.gcd_eq_right ((dvd_mul_right u v).trans (dvd_mul_left (u*v) q)),
          Nat.gcd_eq_right ((dvd_mul_left v u).trans (dvd_mul_left (u*v) q))]
      exact ⟨hu,hv⟩

theorem term_info (j:ℕ) : 1 < b j ∧ 1 < ((terms j).drop 1).headD 0 ∧ 1∈terms j := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨x,hx,un,ok⟩:=fresh (terms j) (b j) ((terms j).drop 1 |>.headD 0) ih.1 ih.2.1
    have existsOk : {x:ℕ | 0<x ∧ x∉terms j ∧ Ok x (b j) ((terms j).drop 1 |>.headD 0)}.Nonempty := ⟨x,hx,un,ok⟩
    have h:=Nat.sInf_mem existsOk
    change 0<b (j+1) ∧ b (j+1)∉terms j ∧ _ at h
    refine ⟨?_,ih.1,List.mem_cons_of_mem _ ih.2.2⟩
    by_contra! hh
    have eq:b (j+1)=1 := by omega
    exact h.2.1 (by rw [eq];exact ih.2.2)

theorem next_info (j:ℕ) : b (j+1)∉terms j ∧ Ok (b (j+1)) (b j) ((terms j).drop 1 |>.headD 0) := by
  obtain ⟨x,hx,un,ok⟩:=fresh (terms j) (b j) ((terms j).drop 1 |>.headD 0) (term_info j).1 (term_info j).2.1
  exact (Nat.sInf_mem (s:={x:ℕ | 0<x ∧ x∉terms j ∧ Ok x (b j) ((terms j).drop 1 |>.headD 0)}) ⟨x,hx,un,ok⟩).2

theorem adjacent (j:ℕ) : Ok (b (j+2)) (b (j+1)) (b j) := (next_info (j+1)).2
theorem minimal {j m:ℕ} (pos:0 < m) (un:m∉terms (j+1)) (ok:Ok m (b (j+1)) (b j)) :
    b (j+2) ≤ m :=
  Nat.sInf_le (s:={x:ℕ | 0<x ∧ x∉terms (j+1) ∧ Ok x (b (j+1)) (b j)}) ⟨pos,un,ok⟩

theorem mem_terms {j m:ℕ} : m∈terms j ↔ m=1 ∨ m=2 ∨ ∃k≤j,b k=m := by
  induction j with
  | zero => simp [terms,b,or_comm,eq_comm,or_assoc]
  | succ j ih =>
    rw [terms,List.mem_cons,←bs,ih]
    constructor
    · rintro (eq|h)
      · exact Or.inr (Or.inr ⟨_,le_rfl,eq.symm⟩)
      · rcases h with a|b|⟨k,hk,e⟩
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr ⟨k,by omega,e⟩)
    · rintro (a|b|⟨k,hk,e⟩)
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl b))
      · rcases Nat.eq_or_lt_of_le hk with rfl|lt
        · exact Or.inl e.symm
        · exact Or.inr (Or.inr (Or.inr ⟨k,by omega,e⟩))

theorem b_inj : Function.Injective b := by
  suffices inc : ∀ i j,i < j → b i≠b j by
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (inc _ _ h eq).elim
    · exact h
    · exact (inc _ _ h eq.symm).elim
  intro i j lt eq
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  exact (next_info k).1 (mem_terms.mpr (Or.inr (Or.inr ⟨i,by omega,eq⟩)))
theorem a_shift (i:ℕ) : a (i+3)=b i := by
  cases i with
  | zero => rfl
  | succ i => simp [a,b,show ¬ (i+1+3≤3) by omega]
end Astra377157

open OMA.S_oeis_a377157
namespace Astra377157
def Seen (m:ℕ) : Prop := m=1 ∨ m=2 ∨ ∃j,b j=m
theorem seen_mem {j m:ℕ} (h:m∈terms j) : Seen m := by
  rcases mem_terms.mp h with a|a|⟨i,_,e⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr ⟨_,e⟩)
theorem escapes (T:ℕ) : ∃N,∀n≥N,T < b n := by
  have h := (Filter.tendsto_atTop.1 b_inj.nat_tendsto_atTop) (T+1)
  simpa only [Filter.eventually_atTop,Nat.succ_le_iff] using h

theorem forced {m:ℕ} (hm:0 < m) (ok:∀N,∃j≥N,Ok m (b (j+1)) (b j)) : Seen m := by
  by_contra unseen
  obtain ⟨N,hN⟩:=escapes m
  obtain ⟨j,hj,can⟩:=ok N
  have unused : m∉terms (j+1) := fun h=>unseen (seen_mem h)
  have := minimal hm unused can
  have := hN (j+2) (by omega)
  omega

theorem all_seen_prime_hits (hits:∀N,∃j≥N,(b j).Prime) (m:ℕ) (hm:0 < m) : Seen m := by
  apply forced hm
  intro N
  obtain ⟨M,larg⟩:=escapes m
  obtain ⟨j,hj,pr⟩:=hits (max M N)
  refine ⟨j,by omega,?_,?_,?_⟩
  · intro p
    exact (p.coprime_iff_not_dvd.mpr (fun d=>by have h:=Nat.le_of_dvd hm d;have := larg (j+1) (by omega);omega)).symm
  · intro p
    exact (p.coprime_iff_not_dvd.mpr (fun d=>by have h:=Nat.le_of_dvd hm d;have := larg j (by omega);omega)).symm
  · exact fun _ no=>(no pr).elim

theorem gcd_gt_of_dvd {p x y:ℕ} (h:1 < p) (px:p∣x) (py:p∣y) (xy:0 < x) :
    1 < x.gcd y := lt_of_lt_of_le h (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ xy) (Nat.dvd_gcd px py))

theorem ok_composite {x u v:ℕ} (nu:¬u.Prime) (nv:¬v.Prime) (hu:1 < x.gcd u) (hv:1 < x.gcd v) :
    Ok x u v := ⟨fun h=>(nu h).elim,fun h=>(nv h).elim,fun _ _=>⟨hu,hv⟩⟩

theorem pair_gcd {J:ℕ} (tail:∀i≥J,¬(b i).Prime) {j:ℕ} (hj:J < j) :
    1 < (b (j+1)).gcd (b j) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  exact ((adjacent k).2.2 (tail _ (by omega)) (tail _ (by omega))).1

theorem length_terms (j:ℕ) : (terms j).length=j+3 := by
  induction j <;> simp_all [terms]

theorem positive_inj : Set.InjOn a (Set.Ici 1) := by
  intro i hi j hj eq
  change 1  ≤  i at hi
  change 1  ≤  j at hj
  have ge3 {k:ℕ} (h:3 ≤ k) : 3 ≤ a k := by
    obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le h
    rw [Nat.add_comm,a_shift]
    by_contra! bad
    have g:=(term_info r).1
    have e:b r=2 := by omega
    cases r with
    | zero => simp [bzero] at e
    | succ r => exact (next_info r).1 (mem_terms.mpr (Or.inr (Or.inl e)))
  by_cases a3:3 ≤ i
  · have b3:3 ≤ j := by
      by_contra! h
      have e:a j=j := by simp [a,show j ≤ 3 by omega]
      have := ge3 a3
      omega
    have e : b (i-3)=b (j-3) := by
      rw [←a_shift,←a_shift,show i-3+3=i by omega,show j-3+3=j by omega]
      exact eq
    have := b_inj e
    omega
  · have e:a i=i := by simp [a,show i ≤ 3 by omega]
    by_cases b3:3 ≤ j
    · have := ge3 b3;omega
    · have ej:a j=j := by simp [a,show j ≤ 3 by omega]
      omega
end Astra377157

open OMA.S_oeis_a377157 Finset
namespace Astra377157

theorem unused_multiple (L:List ℕ) {p:ℕ} (hp:0 < p) :
    ∃ k:ℕ, 0 < k ∧ k  ≤  L.length+1 ∧ p*k∉L := by
  classical
  by_contra! bad
  let f (n:ℕ) := p*(n+1)
  have maps : Set.MapsTo f (range (L.length+1)) L.toFinset := by
    intro n hn
    simp only [mem_coe,mem_range] at hn
    exact List.mem_toFinset.mpr (bad (n+1) (by omega) (by omega))
  have inj : Function.Injective f := by
    intro j k e
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hp e)
  have hc:=card_le_card_of_injOn f maps inj.injOn
  rw [card_range] at hc
  have :=List.toFinset_card_le L
  omega

noncomputable def prefixMax (j:ℕ) := (terms j).sum
theorem prefix_le {i j:ℕ} (ij:i ≤ j) : b i  ≤  prefixMax j := by
  exact List.single_le_sum (fun _ _=>Nat.zero_le _) _
      (mem_terms.mpr (Or.inr (Or.inr ⟨i,ij,rfl⟩)))
theorem prime_bound (J:ℕ) (tail:∀i≥J,¬(b i).Prime) :
    ∃P, 2 ≤ P ∧ ∀p:ℕ,p.Prime → Seen p → p ≤ P := by
  refine ⟨max 2 (prefixMax J),le_max_left ..,?_⟩
  rintro p pr (rfl|rfl|⟨i,rfl⟩)
  · omega
  · exact le_max_left .. 
  · by_cases e:i ≤ J
    · exact (prefix_le e).trans (le_max_right ..)
    · exact ((tail i (by omega)) pr).elim

theorem linear_growth {P J:ℕ} (tail:∀i≥J,¬(b i).Prime)
    (cap:∀p:ℕ,p.Prime → Seen p → p ≤ P) :
    ∃C:ℕ,0 < C ∧ ∀n,b n ≤ C*(n+5) := by
  let C:=P+prefixMax (J+3)+1
  have cpos:0 < C := by dsimp [C];omega
  refine ⟨C,cpos,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small:n ≤ J+3
    · have a:=prefix_le small
      have pc:prefixMax (J+3) ≤ C := by dsimp [C];omega
      exact (a.trans pc).trans (Nat.le_mul_of_pos_right C (by omega))
    · let j:=n-2
      have idx:n=j+2 := by dsimp [j];omega
      have jgt:J < j := by omega
      have cg:=pair_gcd tail jgt
      obtain ⟨p,pr,dv⟩:=Nat.exists_prime_and_dvd (by omega : (b (j+1)).gcd (b j)≠1)
      have pa:=Nat.dvd_trans dv (Nat.gcd_dvd_left ..)
      have pb:=Nat.dvd_trans dv (Nat.gcd_dvd_right ..)
      have can {x:ℕ} (px:p∣x) (xp:0 < x) : Ok x (b (j+1)) (b j) :=
        ok_composite (tail _ (by omega)) (tail _ (by omega))
          (gcd_gt_of_dvd pr.one_lt px pa xp) (gcd_gt_of_dvd pr.one_lt px pb xp)
      by_cases present:Seen p
      · have pC:p ≤ C := by have :=cap p pr present;dsimp [C];omega
        obtain ⟨k,hk,bd,new⟩:=unused_multiple (terms (j+1)) pr.pos
        have px:=Nat.mul_pos pr.pos hk
        have g:=minimal px new (can (dvd_mul_right p k) px)
        rw [length_terms] at bd
        rw [idx]
        exact g.trans (Nat.mul_le_mul pC (by omega))
      · have g:=minimal pr.pos (fun h=>present (seen_mem h)) (can dvd_rfl pr.pos)
        have pprev := Nat.le_of_dvd (by have:= (term_info j).1;omega) pb
        have prev := ih j (by omega)
        rw [idx]
        exact g.trans (pprev.trans (prev.trans (Nat.mul_le_mul_left _ (by omega))))
end Astra377157

open OMA.S_oeis_a377157 Finset
namespace Astra377157

theorem rare_common {P J:ℕ} (tail:∀i≥J,¬(b i).Prime) (cap:∀p:ℕ,p.Prime → Seen p → p ≤ P)
    (R:ℕ) : ∃K,∀j≥K,∀q:ℕ,q.Prime → P < q → q ≤ R → ¬(q∣b j ∧ q∣b (j+1)) := by
  obtain ⟨M,late⟩:=escapes R
  refine ⟨max M J,?_⟩
  rintro j hj q pr hi lo ⟨dq,dq'⟩
  have unseen : ¬Seen q := fun h=>Nat.not_lt_of_ge (cap q pr h) hi
  have can := ok_composite (tail (j+1) (by omega)) (tail j (by omega))
    (gcd_gt_of_dvd pr.one_lt (dvd_refl q) dq' pr.pos) (gcd_gt_of_dvd pr.one_lt (dvd_refl q) dq pr.pos)
  have lim:=minimal pr.pos (fun mem=>unseen (seen_mem mem)) can
  have big:=late (j+2) (by omega)
  omega

theorem power_missing {P J R:ℕ} (rgt:1 < R) (large:∀p∈R.primeFactors,P < p)
    (tail:∀i≥J,¬(b i).Prime) (cap:∀p:ℕ,p.Prime → Seen p → p ≤ P) :
    ∃k:ℕ,0 < k ∧ ¬Seen (R^k) := by
  obtain ⟨K,rare⟩:=rare_common tail cap R
  let M:=max K J+3
  let k:=prefixMax M+3
  have kp:0 < k := by dsimp [k];omega
  have largepow:prefixMax M+2 < R^k := by
    have hp : k < R^k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        nlinarith [Nat.mul_le_mul (show k+1≤R^k by omega) (show 2≤R by omega)]
    exact lt_trans (by dsimp [k];omega) hp
  refine ⟨k,kp,?_⟩
  rintro (u|u|⟨j,ej⟩)
  · omega
  · omega
  · have late:M < j := by
      by_contra! h
      have z:=prefix_le h
      omega
    let i:=j-1
    have ij:j=i+1 := by dsimp [i];dsimp [M] at late;omega
    have cg:=pair_gcd tail (j:=i) (by dsimp [M] at late;omega)
    obtain ⟨q,pr,dvd⟩:=Nat.exists_prime_and_dvd (show (b (i+1)).gcd (b i)≠1 by omega)
    have v1:=Nat.dvd_trans dvd (Nat.gcd_dvd_left ..)
    have v2:=Nat.dvd_trans dvd (Nat.gcd_dvd_right ..)
    have qr:q∣R := pr.dvd_of_dvd_pow (by simpa [←ij,ej] using v1)
    have qf:=Nat.mem_primeFactors.mpr ⟨pr,qr,show R≠0 by omega⟩
    exact rare i (by dsimp [M] at late;omega) q pr (large q qf) (Nat.le_of_dvd (by omega) qr) ⟨v2,v1⟩

theorem pair_avoids {P J R:ℕ} (rgt:1 < R) (large:∀p∈R.primeFactors,P < p)
    (tail:∀i≥J,¬(b i).Prime) (cap:∀p:ℕ,p.Prime → Seen p → p ≤ P) :
    ∃N,∀j≥N,R.Coprime (b j) ∨ R.Coprime (b (j+1)) := by
  obtain ⟨k,kp,un⟩:=power_missing rgt large tail cap
  obtain ⟨M,late⟩:=escapes (R^k)
  refine ⟨max M J,?_⟩
  intro j hj
  by_contra! no
  have gt {x:ℕ} (h:¬R.Coprime x) : 1 < Nat.gcd (R^k) x := by
    change ¬R.gcd x=1 at h
    have gz:=Nat.gcd_pos_of_pos_left x (show 0 < R by omega)
    apply gcd_gt_of_dvd (p:=R.gcd x) (by omega)
    · exact (Nat.gcd_dvd_left R x).trans (dvd_pow_self R kp.ne')
    · exact Nat.gcd_dvd_right R x
    · exact pow_pos (by omega) _
  have can:=ok_composite (tail (j+1) (by omega)) (tail j (by omega)) (gt no.2) (gt no.1)
  have lim:=minimal (pow_pos (by omega) _) (fun mem=>un (seen_mem mem)) can
  have big:=late (j+2) (by omega)
  omega
end Astra377157

open OMA.S_oeis_a377157 Finset
namespace Astra377157

theorem pair_count {R C K:ℕ} (linear:∀j,b j ≤ C*(j+5))
    (h:∀j≥K,R.Coprime (b j) ∨ R.Coprime (b (j+1))) (T:ℕ) :
    T ≤ ((range (C*(K+2*T+5)+1)).filter (fun z=>R.Coprime z)).card := by
  classical
  let sel (j:ℕ) := if R.Coprime (b (K+2*j)) then K+2*j else K+2*j+1
  have span (j:ℕ) : K+2*j ≤ sel j ∧ sel j ≤ K+2*j+1 := by
    dsimp [sel];split_ifs <;> omega
  have inj:Function.Injective sel := by
    intro j k e
    have:=span j
    have:=span k
    omega
  have val (j:ℕ) : R.Coprime (b (sel j)) := by
    dsimp [sel]
    split_ifs with yes
    · exact yes
    · exact (h (K+2*j) (by omega)).resolve_left yes
  have maps : Set.MapsTo (b ∘ sel) (range T)
      ((range (C*(K+2*T+5)+1)).filter (fun z=>R.Coprime z)) := by
    intro j hj
    simp only [mem_coe,mem_range] at hj
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_,val _⟩
    have hz:=span j
    have p:= (linear (sel j)).trans (Nat.mul_le_mul_left C (show sel j+5 ≤ K+2*T+5 by omega))
    exact Nat.lt_succ_of_le p
  simpa only [card_range] using card_le_card_of_injOn _ maps (b_inj.comp inj).injOn

theorem density_contra {R C K L:ℕ} (linear:∀j,b j ≤ C*(j+5))
    (avoids:∀j≥K,R.Coprime (b j) ∨ R.Coprime (b (j+1)))
    (sparse:∀N:ℕ,((range N).filter (fun z=>R.Coprime z)).card ≤ N/(4*C+4)+L) : False := by
  let T:=C*(K+5)+L*(4*C+4)+2
  let N:=C*(K+2*T+5)+1
  have h:T ≤ N/(4*C+4)+L := (pair_count linear avoids T).trans (sparse N)
  have hh:=Nat.mul_le_mul_right (4*C+4) h
  have rem:=Nat.div_mul_le_self N (4*C+4)
  have bound : T*(4*C+4) ≤ N+L*(4*C+4) := by
    calc T*(4*C+4) ≤ (N/(4*C+4)+L)*(4*C+4) := hh
         _ = (N/(4*C+4))*(4*C+4)+L*(4*C+4) := Nat.add_mul ..
         _ ≤ N+L*(4*C+4) := Nat.add_le_add_right rem _
  have ee : N=2*C*T+C*(K+5)+1 := by dsimp [N];ring
  have te : C*(K+5)+L*(4*C+4) < T := by dsimp [T];omega
  nlinarith only [bound,ee,te,Nat.zero_le (C*T)]

theorem maps_positive : Set.MapsTo a (Set.Ici 1) (Set.Ici 1) := by
  intro i hi
  change 1 ≤ i at hi
  change 1 ≤ a i
  by_cases h:i≤3
  · simpa [a,h] using hi
  · rw [show i=(i-3)+3 by omega,a_shift]
    exact (term_info _).1.le

theorem bij_of_seen (h:∀m:ℕ,0 < m→Seen m) : Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  refine ⟨maps_positive,positive_inj,?_⟩
  intro m hm
  change 1 ≤ m at hm
  rcases h m (by omega) with rfl|rfl|⟨k,rfl⟩
  · exact ⟨1,by simp,rfl⟩
  · exact ⟨2,by simp,rfl⟩
  · exact ⟨k+3,by change 1 ≤ k+3;omega,a_shift k⟩
end Astra377157

namespace Astra377157
open Finset Set Filter

theorem large_reciprocals (P : ℕ) (M : ℝ) :
    ∃ s : Finset ℕ,(∀p∈s,p.Prime ∧ P<p) ∧ M<∑p∈s,(p:ℝ)⁻¹ := by
  classical
  let f (p : ℕ) := if p.Prime ∧ P<p then (p:ℝ)⁻¹ else 0
  have diverges : ¬Summable f := by
    intro h
    apply not_summable_one_div_on_primes
    apply (summable_congr_cofinite ?_).mp h
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop P] with n hn
    by_cases pr : n.Prime <;> simp [f,hn,pr,Set.indicator,one_div]
  have big : ∃ u : Finset ℕ,M < ∑p∈u,f p := by
    by_contra! bd
    exact diverges (summable_of_sum_le (fun p => by dsimp [f];split <;> positivity) bd)
  obtain ⟨u,hu⟩ := big
  refine ⟨u.filter (fun p => p.Prime ∧ P<p),fun p h => (mem_filter.mp h).2,?_⟩
  simpa [sum_filter,f] using hu

theorem prod_recip (s : Finset ℕ) (pr : ∀p∈s,p.Prime) :
    (1+∑p∈s,(p:ℝ)⁻¹)*(∏p∈s,(1-(p:ℝ)⁻¹))≤1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s new ih =>
    have prp := pr p (mem_insert_self _ _)
    have sub := fun q (h:q∈s) => pr q (mem_insert_of_mem h)
    have prev := ih sub
    have invle {q : ℕ} (hp : q.Prime) : (q:ℝ)⁻¹≤1 := by
      apply inv_le_one_of_one_le₀
      exact_mod_cast hp.pos
    have nn : 0≤∏q∈s,(1-(q:ℝ)⁻¹) := prod_nonneg (fun q h => sub_nonneg.mpr (invle (sub q h)))
    have sumpos : 0≤∑q∈s,(q:ℝ)⁻¹ := sum_nonneg (fun _ _ => by positivity)
    have single : (1+((p:ℝ)⁻¹+∑q∈s,(q:ℝ)⁻¹))*(1-(p:ℝ)⁻¹) ≤ 1+∑q∈s,(q:ℝ)⁻¹ := by
      nlinarith only [mul_nonneg (by positivity : 0≤(p:ℝ)⁻¹) sumpos,sq_nonneg ((p:ℝ)⁻¹)]
    rw [sum_insert new,prod_insert new,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right single nn).trans prev

theorem sparse_filter (P C : ℕ) : ∃ R L : ℕ,1<R ∧ (∀p∈R.primeFactors,P<p) ∧
    ∀N : ℕ,((range N).filter (fun z => R.Coprime z)).card ≤ N/(4*C+4)+L := by
  classical
  let D := 4*C+4
  obtain ⟨s,props,large⟩ := large_reciprocals P (D:ℝ)
  let R := ∏p∈s,p
  have prs := fun p (h:p∈s) => (props p h).1
  have fac : R.primeFactors=s := Nat.primeFactors_prod prs
  have rp : 0<R := Finset.prod_pos (fun p h => (prs p h).pos)
  have rr : 1<R := by
    by_contra! small
    have eq : R=1 := by omega
    rw [eq,Nat.primeFactors_one] at fac
    rw [←fac] at large
    simp [D] at large
    linarith [Nat.cast_nonneg (α:=ℝ) C]
  have rpos : (0:ℝ)<R := by exact_mod_cast rp
  have tot : (R.totient:ℝ)=(R:ℝ)*∏p∈s,(1-(p:ℝ)⁻¹) := by
    have eq := Nat.totient_eq_mul_prod_factors R
    rw [fac] at eq
    have lifted := congrArg (fun z : ℚ => (z:ℝ)) eq
    push_cast at lifted
    exact lifted
  have pnn : 0≤∏p∈s,(1-(p:ℝ)⁻¹) := prod_nonneg fun p h => by
    apply sub_nonneg.mpr
    apply inv_le_one_of_one_le₀
    exact_mod_cast (prs p h).pos
  have prod := prod_recip s prs
  have frac : (D:ℝ)*(∏p∈s,(1-(p:ℝ)⁻¹))≤1 :=
    (mul_le_mul_of_nonneg_right (by linarith : (D:ℝ)≤1+∑p∈s,(p:ℝ)⁻¹) pnn).trans prod
  have cap : D*R.totient ≤ R := by
    have h := mul_le_mul_of_nonneg_left frac rpos.le
    rw [mul_one] at h
    exact_mod_cast (show (D:ℝ)*R.totient≤R by rw [tot];nlinarith only [h])
  refine ⟨R,R.totient,rr,fun p h => (props p (fac ▸ h)).2,?_⟩
  intro N
  have bound := Nat.Ico_filter_coprime_le (a:=R) 0 N rp.ne'
  simp only [Nat.zero_add,←Finset.range_eq_Ico,Nat.mul_add,Nat.mul_one] at bound
  apply bound.trans (Nat.add_le_add_right ?_ _)
  apply (Nat.le_div_iff_mul_le (by dsimp [D];omega : 0<D)).mpr
  calc
    R.totient*(N/R)*D = (N/R)*(D*R.totient) := by ring
    _ ≤ N/R*R := Nat.mul_le_mul_left _ cap
    _ ≤ N := Nat.div_mul_le_self _ _
end Astra377157

open OMA.S_oeis_a377157
namespace Astra377157
theorem infinitely_many_primes : ∀N,∃j≥N,(b j).Prime := by
  by_contra! no
  obtain ⟨J,tail⟩:=no
  obtain ⟨P,_,cap⟩:=prime_bound J tail
  obtain ⟨C,_,lin⟩:=linear_growth tail cap
  obtain ⟨R,L,rgt,large,sparse⟩:=sparse_filter P C
  obtain ⟨K,avoids⟩:=pair_avoids rgt large tail cap
  exact density_contra lin avoids sparse
theorem permutation : Set.BijOn a (Set.Ici 1) (Set.Ici 1) :=
  bij_of_seen (all_seen_prime_hits infinitely_many_primes)
end Astra377157

theorem OMA.root : type_of% @OMA.S_oeis_a377157.main := Astra377157.permutation

theorem OMA.solution : OMA.R_oeis_a377157_R1.H2 := by
  have hbij := OMA.root
  intro hfin
  have himg_fin : (OMA.S_oeis_a377157.a '' {n : ℕ | 1 ≤ n ∧ (OMA.S_oeis_a377157.a n).Prime}).Finite :=
    hfin.image _
  have hsub : {p : ℕ | p.Prime} ⊆ OMA.S_oeis_a377157.a '' {n : ℕ | 1 ≤ n ∧ (OMA.S_oeis_a377157.a n).Prime} := by
    intro p hp
    have hp1 : p ∈ Set.Ici 1 := Nat.one_le_of_lt hp.one_lt
    obtain ⟨n, hn1, hnp⟩ := hbij.2.2 hp1
    exact ⟨n, ⟨hn1, hnp.symm ▸ hp⟩, hnp⟩
  exact Nat.infinite_setOf_prime (himg_fin.subset hsub)
