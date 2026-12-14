import OMAReductions.R_oeis_a379440_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a379440.lean (author @cdev9)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_oeis_a379440), followed by this step's proof.


open OMA.S_oeis_a379440
namespace Astra379440
lemma mem_le_sum {x : ℕ} {L : List ℕ} (hx : x∈L) : x≤L.sum := by
  induction L with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|inl
    · omega
    · have := ih inl;omega

theorem fresh (L : List ℕ) (hh : 1<L.headD 0) :
    ∃ m, m ∉ L ∧ Adm (L.headD 0) m := by
  let h := L.headD 0
  have pos : 1<h := hh
  obtain ⟨p,pr,pd⟩ := Nat.exists_prime_and_dvd (show h≠1 by omega)
  obtain ⟨q,large,qr⟩ := Nat.exists_infinite_primes (L.sum+h+p+1)
  have pq : p≠q := by omega
  let e := h.factorization p+1
  have ep : 0<e := by dsimp [e];omega
  have pp : 0<p^e := pow_pos pr.pos _
  refine ⟨p^e*q,?_,Nat.mul_pos pp qr.pos,?_,?_⟩
  · intro mem
    have le := mem_le_sum mem
    have qle := Nat.le_of_dvd (Nat.mul_pos pp qr.pos) (dvd_mul_left q (p^e))
    omega
  · intro eq
    have dvd := Nat.dvd_gcd ((dvd_pow_self p ep.ne').trans (dvd_mul_right (p^e) q)) pd
    rw [eq] at dvd
    exact pr.not_dvd_one dvd
  · intro s hs
    rw [Nat.primeFactors_mul pp.ne' qr.ne_zero,Nat.primeFactors_prime_pow ep.ne' pr,qr.primeFactors] at hs
    simp only [Finset.mem_union,Finset.mem_singleton] at hs
    rw [Nat.factorization_mul pp.ne' qr.ne_zero,pr.factorization_pow,qr.factorization,Finsupp.add_apply]
    rcases hs with eq|eq <;> subst s
    · simp [Finsupp.single_apply,pq,Ne.symm pq,e,h]
    · have zero := Nat.factorization_eq_zero_of_lt (show h<q by omega)
      change h.factorization q = 0 at zero
      rw [show (L.headD 0).factorization q=0 from zero]
      simp [Finsupp.single_apply,pq,Ne.symm pq]

noncomputable def b (k : ℕ) := (terms k).headD 0
@[simp] theorem bzero : b 0=2 := rfl
theorem bs (k : ℕ) : b (k+1)=OMA.S_oeis_a379440.next (terms k) := rfl
theorem chain (k : ℕ) : 1<b k ∧ b (k+1)∉terms k ∧ Adm (b k) (b (k+1)) := by
  have advance {j : ℕ} (h : 1<b j) : b (j+1)∉terms j ∧ Adm (b j) (b (j+1)) := by
    exact Nat.sInf_mem (s:={m | m∉terms j ∧ Adm (b j) m}) (fresh (terms j) h)
  have all : ∀j,1<b j := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      obtain ⟨_,pos,gd,_⟩ := advance ih
      by_contra! small
      have one : b (j+1)=1 := by omega
      simp [one] at gd
  exact ⟨all _,advance (all _)⟩
theorem minimal {j m : ℕ} (new : m∉terms j) (can : Adm (b j) m) : b (j+1) ≤ m :=
  Nat.sInf_le (s:={x | x∉terms j ∧ Adm (b j) x}) ⟨new,can⟩
theorem mem_terms {j m : ℕ} : m∈terms j ↔ m=1 ∨ ∃ i≤j,b i=m := by
  induction j with
  | zero => simp [terms,b,eq_comm,or_comm]
  | succ j ih =>
    rw [terms,List.mem_cons,←bs,ih]
    constructor
    · rintro (eq|one|⟨i,le,e⟩)
      · exact Or.inr ⟨_,le_rfl,eq.symm⟩
      · exact Or.inl one
      · exact Or.inr ⟨i,by omega,e⟩
    · rintro (one|⟨i,le,e⟩)
      · exact Or.inr (Or.inl one)
      · rcases Nat.eq_or_lt_of_le le with eq|lt
        · exact Or.inl (eq ▸ e.symm)
        · exact Or.inr (Or.inr ⟨i,by omega,e⟩)
theorem b_inj : Function.Injective b := by
  suffices inc : ∀ i j,i<j → b i≠b j by
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (inc _ _ h eq).elim
    · exact h
    · exact (inc _ _ h eq.symm).elim
  intro i j less eq
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  exact (chain k).2.1 (mem_terms.mpr (Or.inr ⟨i,by omega,eq⟩))
theorem a_shift (i : ℕ) : a (i+2) = b i := by
  cases i with
  | zero => rfl
  | succ i => simp [a,b,show ¬ (i+1+2≤2) by omega]
end Astra379440

open OMA.S_oeis_a379440
namespace Astra379440
def Seen (m : ℕ) : Prop := ∃ j,b j=m
def Model (h : ℕ) : Prop := ∀ B : ℕ,∃j,B≤j ∧ ∀p≤B,p.Prime → (b j).factorization p=h.factorization p
def ValBound : Prop := ∀p : ℕ,p.Prime → ∃M,∀j,(b j).factorization p≤M
end Astra379440

open OMA.S_oeis_a379440 Finset Filter
namespace Astra379440
noncomputable def prefixBound (N : ℕ) := ∑i∈range N,b i
theorem index_ge {N j : ℕ} (h : prefixBound N < b j) : N ≤ j := by
  by_contra! small
  exact (Nat.not_le_of_lt h) (single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (mem_range.mpr small))

theorem force_seen {m : ℕ} (h : ∀N,∃j,N≤j ∧ Adm (b j) m) : Seen m := by
  by_contra no
  obtain ⟨N,hN⟩ := eventually_atTop.1 (b_inj.nat_tendsto_atTop.eventually_gt_atTop m)
  obtain ⟨j,le,ad⟩ := h N
  have unused : m∉terms j := by
    intro inside
    rcases mem_terms.mp inside with rfl|⟨i,_,e⟩
    · have gd := ad.2.1;simp at gd
    · exact no ⟨i,e⟩
  exact (Nat.not_le_of_lt (hN (j+1) (by omega))) (minimal unused ad)

theorem model_of_large_power {h : ℕ} (hh : 0<h)
    (unb : ∀ B : ℕ, ∃ p > B, p.Prime ∧ ∃ e > 0, Seen (h*p^e)) : Model h := by
  intro B
  obtain ⟨p,big,pr,e,ep,j,eq⟩ := unb (max B (prefixBound B))
  have p_le : p≤h*p^e := Nat.le_of_dvd (Nat.mul_pos hh (pow_pos pr.pos _)) ((dvd_pow_self p ep.ne').trans (dvd_mul_left _ _))
  refine ⟨j,index_ge (by rw [eq];omega),?_⟩
  intro q qB _
  have diff : p≠q := by omega
  rw [eq,Nat.factorization_mul hh.ne' (pow_ne_zero _ pr.ne_zero),Finsupp.add_apply,pr.factorization_pow]
  simp [Finsupp.single_apply,diff,Ne.symm diff]

theorem model_of_large_prime {h : ℕ} (hh : 0<h)
    (unb : ∀ B : ℕ,∃p>B,p.Prime ∧ Seen (h*p)) : Model h := by
  apply model_of_large_power hh
  intro B
  obtain ⟨p,lt,pr,seen⟩ := unb B
  exact ⟨p,lt,pr,1,by decide,by simpa using seen⟩

theorem fresh_divisor_unbounded (hb : ValBound) (N : ℕ) : ∃ q > N,q.Prime ∧ ∃ j,q ∣ b j := by
  classical
  by_contra! never
  let powB (p : ℕ) := if hp : p.Prime then p^(hb p hp).choose else 1
  let C := ∏p∈range (N+1),powB p
  have cpos : 0<C := Finset.prod_pos (fun p _ => by
    unfold powB;split
    · rename_i hp;exact pow_pos hp.pos _
    · decide)
  obtain ⟨j,hj⟩ := eventually_atTop.1 (b_inj.nat_tendsto_atTop.eventually_gt_atTop C)
  have bj := (chain j).1
  have div : b j ∣ C := by
    apply (Nat.factorization_le_iff_dvd (by omega) cpos.ne').mp
    intro p
    by_cases z : (b j).factorization p=0
    · simp [z]
    have pr : p.Prime := by
      by_contra notp
      exact z (Nat.factorization_eq_zero_of_not_prime _ notp)
    have d : p ∣ b j := by
      by_contra no; exact z (Nat.factorization_eq_zero_of_not_dvd no)
    have le : p≤N := by by_contra! gt;exact never p gt pr j d
    apply (pr.pow_dvd_iff_le_factorization cpos.ne').mp
    have pd : powB p ∣ C := Finset.dvd_prod_of_mem powB (mem_range.mpr (by omega))
    rw [show powB p=p^(hb p pr).choose by simp [powB,pr]] at pd
    exact (pow_dvd_pow p ((hb p pr).choose_spec j)).trans pd
  exact (Nat.not_le_of_lt (hj _ le_rfl)) (Nat.le_of_dvd cpos div)
end Astra379440

open OMA.S_oeis_a379440
namespace Astra379440

theorem before_prime {h p : ℕ} (pr : p.Prime) (hh : 0<h) (ad : Adm h p) : p^2∣h := by
  have pd : p∣h := by
    by_contra no
    exact ad.2.1 (pr.coprime_iff_not_dvd.mpr no)
  have gap := ad.2.2 p (Nat.mem_primeFactors.mpr ⟨pr,dvd_rfl,pr.ne_zero⟩)
  rw [pr.factorization_self,Int.natAbs_eq_iff] at gap
  have pos := pr.factorization_pos_of_dvd hh.ne' pd
  apply (pr.pow_dvd_iff_le_factorization hh.ne').mpr
  omega

theorem square_adm {h p : ℕ} (pr : p.Prime) (pd : p∣h) (v : h.factorization p=1) :
    Adm h (p^2) := by
  refine ⟨pow_pos pr.pos _,?_,?_⟩
  · intro e
    have d := Nat.dvd_gcd (dvd_pow_self p (by decide : 2≠0)) pd
    exact pr.not_dvd_one (e ▸ d)
  · intro q hq
    rw [Nat.primeFactors_prime_pow (by decide) pr,Finset.mem_singleton] at hq
    subst q
    simp [pr.factorization_pow,v]

theorem prime_adm {p : ℕ} (pr : p.Prime) : Adm (p^2) p := by
  refine ⟨pr.pos,?_,?_⟩
  · rw [Nat.gcd_eq_left (dvd_pow_self p (by decide : 2≠0))]
    exact pr.ne_one
  · intro q hq
    rw [pr.primeFactors,Finset.mem_singleton] at hq
    subst q
    simp [pr.factorization_pow,pr.factorization_self]

theorem after_prime {p m : ℕ} (pr : p.Prime) (ad : Adm p m) : p^2 ∣ m := by
  have pm : p∣m := by
    by_contra no
    exact ad.2.1 (pr.coprime_iff_not_dvd.mpr no).symm
  have hm := ad.1
  have ep := pr.factorization_pos_of_dvd hm.ne' pm
  have gap := ad.2.2 p (Nat.mem_primeFactors.mpr ⟨pr,pm,hm.ne'⟩)
  rw [pr.factorization_self,Int.natAbs_eq_iff] at gap
  apply (pr.pow_dvd_iff_le_factorization hm.ne').mpr
  omega

theorem twice_adm {p : ℕ} (pr : p.Prime) (large : 2<p) : Adm p (2*p^2) := by
  have pp : p^2≠0 := pow_ne_zero _ pr.ne_zero
  have two : (2:ℕ).Prime := Nat.prime_two
  have diff : p≠2 := by omega
  refine ⟨Nat.mul_pos (by decide) (pow_pos pr.pos _),?_,?_⟩
  · intro eq
    have dv := Nat.dvd_gcd ((dvd_pow_self p (by decide : 2≠0)).trans (dvd_mul_left (p^2) 2)) (dvd_refl p)
    exact pr.not_dvd_one (eq ▸ dv)
  · intro q hq
    rw [Nat.primeFactors_mul (by decide) pp,Nat.primeFactors_prime_pow (by decide) pr,two.primeFactors] at hq
    simp only [Finset.mem_union,Finset.mem_singleton] at hq
    rw [Nat.factorization_mul (by decide) pp,Finsupp.add_apply,pr.factorization_pow,pr.factorization,two.factorization]
    rcases hq with e|e <;> subst q <;> simp [Finsupp.single_apply,diff,Ne.symm diff]

theorem first_square {p j : ℕ} (pr : p.Prime) (large : 2<p) (sq : p^2 ∣ b j)
    (first : ∀ i<j,¬p^2∣b i) : b j=p^2 := by
  cases j with
  | zero => have le := Nat.le_of_dvd (by decide : 0<b 0) sq;rw [bzero] at le;nlinarith
  | succ j =>
    have hh := (chain j).1
    have hm := (chain (j+1)).1
    have vc := (pr.pow_dvd_iff_le_factorization (by omega : b (j+1)≠0)).mp sq
    have pd : p∣b (j+1) := (dvd_pow_self p (by decide : 2≠0)).trans sq
    have gap := (chain j).2.2.2.2 p (Nat.mem_primeFactors.mpr ⟨pr,pd,by omega⟩)
    rw [Int.natAbs_eq_iff] at gap
    have less : ¬2≤(b j).factorization p := fun h => first j (by omega) ((pr.pow_dvd_iff_le_factorization (by omega)).mpr h)
    have v : (b j).factorization p=1 := by omega
    have pd' : p∣b j := by
      by_contra no
      have := Nat.factorization_eq_zero_of_not_dvd no
      omega
    have unused : p^2∉terms j := by
      intro inside
      rcases mem_terms.mp inside with one|⟨i,lt,eq⟩
      · nlinarith
      · exact first i (by omega) (eq ▸ dvd_rfl)
    exact Nat.le_antisymm (minimal unused (square_adm pr pd' v)) (Nat.le_of_dvd (by omega) sq)

theorem first_follow {p j : ℕ} (pr : p.Prime) (large : 2<p) (h : b j=p^2)
    (first : ∀i<j,¬p^2∣b i) : b (j+1)=p := by
  have unused : p∉terms j := by
    intro mem
    rcases mem_terms.mp mem with one|⟨i,le,e⟩
    · omega
    · cases i with
      | zero => rw [bzero] at e;omega
      | succ i =>
        have ad := (chain i).2.2
        rw [e] at ad
        exact first i (by omega) (before_prime pr (by have := (chain i).1;omega) ad)
  have le := minimal unused (h ▸ prime_adm pr)
  have ad := (chain j).2.2
  rw [h] at ad
  have pd : p ∣ b (j+1) := by
    by_contra no
    have cp := (pr.coprime_iff_not_dvd.mpr no).pow_left 2
    exact ad.2.1 cp.symm
  exact Nat.le_antisymm le (Nat.le_of_dvd ad.1 pd)
end Astra379440

open OMA.S_oeis_a379440 Finset
namespace Astra379440

theorem adm_primepow_of_gap {h p e:ℕ} (pr:p.Prime) (ph:p∣h) (he:0<e)
    (gap:((e:ℤ)-h.factorization p).natAbs=1) : Adm h (p^e) := by
  refine ⟨pow_pos pr.pos _,?_,?_⟩
  · intro hh
    exact pr.not_dvd_one (hh ▸ Nat.dvd_gcd (dvd_pow_self p he.ne') ph)
  · intro q hq
    rw [Nat.primeFactors_prime_pow he.ne' pr,mem_singleton] at hq
    subst q
    simpa [pr.factorization_pow] using gap

theorem reach_some_prime {S:ℕ→Prop} (seed:∃h, 1 < h ∧ S h)
    (step:∀h m,S h→Adm h m→S m) : ∃p,p.Prime ∧ S p := by
  obtain ⟨h,hh,sh⟩:=seed
  obtain ⟨p,pr,ph⟩:= Nat.exists_prime_and_dvd (by omega : h≠1)
  have sn : S (p^(h.factorization p+1)) := step _ _ sh
    (adm_primepow_of_gap pr ph (by omega) (by simp))
  have down (e:ℕ) : S (p^(e+1))→S p := by
    induction e with
    | zero => simpa
    | succ e ih =>
      intro sp
      apply ih
      apply step _ _ sp
      apply adm_primepow_of_gap pr (dvd_pow_self p (by omega)) (by omega)
      simp [pr.factorization_pow,Int.natAbs_eq_iff]
  exact ⟨p,pr,down _ sn⟩

theorem reach_change_prime {S:ℕ→Prop} (step:∀h m,S h→Adm h m→S m)
    {p q:ℕ} (pr:p.Prime) (qr:q.Prime) (sp:S p) : S q := by
  by_cases same:p=q
  · simpa [same] using sp
  have sq : p^2≠0 := pow_ne_zero _ pr.ne_zero
  have qp : q∣q*p^2 := dvd_mul_right _ _
  have ad : Adm p (q*p^2) := by
    refine ⟨Nat.mul_pos qr.pos (pow_pos pr.pos _),?_,?_⟩
    · intro eq
      have dv := Nat.dvd_gcd ((dvd_pow_self p (by decide : 2≠0)).trans (dvd_mul_left (p^2) q)) (dvd_refl p)
      exact pr.not_dvd_one (eq ▸ dv)
    · intro t ht
      rw [Nat.primeFactors_mul qr.ne_zero sq,Nat.primeFactors_prime_pow (by decide) pr,qr.primeFactors] at ht
      simp only [mem_union,mem_singleton] at ht
      rw [Nat.factorization_mul qr.ne_zero sq,Finsupp.add_apply,pr.factorization_pow,pr.factorization,qr.factorization]
      rcases ht with e|e <;> subst t <;> simp [Finsupp.single_apply,same,Ne.symm same]
  have sq' : (q*p^2).factorization q=1 := by
    simp [Nat.factorization_mul qr.ne_zero sq,pr.factorization_pow,qr.factorization_self,Finsupp.single_apply,same,Ne.symm same]
  exact step _ _ (step _ _ (step _ _ sp ad) (square_adm qr qp sq')) (prime_adm qr)

def pfProduct (m:ℕ) : ℕ := ∏p∈m.primeFactors,p
theorem pfProduct_valuation {m p:ℕ} (hp:p∈m.primeFactors) :
    (pfProduct m).factorization p=1 := by
  rw [pfProduct,Nat.factorization_prod_apply (fun i hi=>(Nat.prime_of_mem_primeFactors hi).ne_zero)]
  rw [sum_eq_single_of_mem p hp]
  · exact (Nat.prime_of_mem_primeFactors hp).factorization_self
  · intro q hq hqp
    rw [(Nat.prime_of_mem_primeFactors hq).factorization]
    simp [Finsupp.single_apply,hqp]

theorem all_of_closed {S : ℕ → Prop} (seed : ∃ h, 1 < h ∧ S h)
    (step : ∀ h m, S h → Adm h m → S m) : ∀ m, 1 < m → S m := by
  obtain ⟨p,pr,sp⟩:=reach_some_prime seed step
  have allp {q:ℕ} (qr:q.Prime) : S q := reach_change_prime step pr qr sp
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    obtain ⟨q,qr,qm⟩ := Nat.exists_prime_and_dvd (by omega : m≠1)
    have nz : m≠0 := by omega
    have qf := Nat.mem_primeFactors.mpr ⟨qr,qm,nz⟩
    have rd : pfProduct m∣m := Nat.prod_primeFactors_dvd m
    have dpos : 1 < pfProduct m := lt_of_lt_of_le qr.one_lt (Nat.le_of_dvd
        (Finset.prod_pos (fun j hj=>(Nat.prime_of_mem_primeFactors hj).pos)) (Finset.dvd_prod_of_mem _ qf))
    let t := m/pfProduct m
    have tp : 0<t := Nat.div_pos (Nat.le_of_dvd (by omega) rd) (by omega)
    have td : t∣m := Nat.div_dvd_of_dvd rd
    have tv {i:ℕ} (hi:i∈m.primeFactors) : t.factorization i=m.factorization i-1 := by
      simp only [t,Nat.factorization_div rd,Finsupp.tsub_apply,pfProduct_valuation hi]
    by_cases one:t=1
    · have sq := step _ _ (allp qr) (square_adm qr dvd_rfl qr.factorization_self)
      apply step _ _ sq
      refine ⟨by omega,?_,?_⟩
      · intro he
        exact qr.not_dvd_one (he ▸ Nat.dvd_gcd qm (dvd_pow_self q (by decide)))
      · intro i hi
        have vip:0 < m.factorization i := (Nat.prime_of_mem_primeFactors hi).factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hi)
        have hvi:=tv hi
        rw [one] at hvi
        simp only [Nat.factorization_one,Finsupp.zero_apply] at hvi
        have v:m.factorization i=1 := by omega
        rw [v,qr.factorization_pow]
        by_cases eq:q=i <;> simp [eq,Finsupp.single_apply]
    · apply step _ _ (ih t (Nat.div_lt_self (by omega) dpos) (by omega))
      refine ⟨by omega,?_,?_⟩
      · simpa [Nat.gcd_eq_right td] using one
      · intro i hi
        have vip:0 < m.factorization i := (Nat.prime_of_mem_primeFactors hi).factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hi)
        rw [tv hi,Int.natAbs_eq_iff]
        omega
end Astra379440

open OMA.S_oeis_a379440
namespace Astra379440

theorem force_of_model {h m : ℕ} (hh : 0<h) (mh : Model h) (ad : Adm h m) : Seen m := by
  apply force_seen
  intro N
  obtain ⟨j,jlo,agree⟩ := mh (max N m)
  refine ⟨j,by omega,ad.1,?_,?_⟩
  · obtain ⟨p,pr,pd⟩ := Nat.exists_prime_and_dvd ad.2.1
    have pm := pd.trans (Nat.gcd_dvd_left m h)
    have ph := pd.trans (Nat.gcd_dvd_right m h)
    have eq := agree p (by have := Nat.le_of_dvd ad.1 pm;omega) pr
    have vp := pr.factorization_pos_of_dvd hh.ne' ph
    have pj : p∣b j := by
      by_contra no
      have z := Nat.factorization_eq_zero_of_not_dvd no
      omega
    intro e
    exact pr.not_dvd_one (e ▸ Nat.dvd_gcd pm pj)
  · intro p inc
    have e := agree p (by have := Nat.le_of_mem_primeFactors inc;omega) (Nat.prime_of_mem_primeFactors inc)
    rw [e]
    exact ad.2.2 p inc

theorem append_prime {h m p : ℕ} (ad : Adm h m) (pr : p.Prime) (hm : m<p) (hh : h<p) :
    Adm h (m*p) := by
  refine ⟨Nat.mul_pos ad.1 pr.pos,?_,?_⟩
  · intro eq
    have div := Nat.dvd_gcd ((Nat.gcd_dvd_left m h).trans (dvd_mul_right m p)) (Nat.gcd_dvd_right m h)
    exact ad.2.1 (Nat.dvd_one.mp (eq ▸ div))
  · intro q inc
    rw [Nat.primeFactors_mul ad.1.ne' pr.ne_zero,pr.primeFactors] at inc
    rw [Nat.factorization_mul ad.1.ne' pr.ne_zero,Finsupp.add_apply]
    rcases Finset.mem_union.mp inc with old | fresh
    · have diff : q≠p := by have := Nat.le_of_mem_primeFactors old;omega
      simpa [pr.factorization,diff,Ne.symm diff] using ad.2.2 q old
    · have same := Finset.mem_singleton.mp fresh
      subst q
      simp [pr.factorization_self,Nat.factorization_eq_zero_of_lt hm,Nat.factorization_eq_zero_of_lt hh]

theorem model_step {h m : ℕ} (hh : 0<h) (mh : Model h) (ad : Adm h m) : Model m := by
  apply model_of_large_prime ad.1
  intro B
  obtain ⟨p,le,pr⟩ := Nat.exists_infinite_primes (B+h+m+1)
  exact ⟨p,by omega,pr,force_of_model hh mh (append_prime ad pr (by omega) (by omega))⟩

theorem all_seen (seed : ∃h,1<h ∧ Model h) : ∀m,1 < m → Seen m := by
  let good (h : ℕ) := 1<h ∧ Model h ∧ Seen h
  have step : ∀ h m, good h → Adm h m → good m := by
    rintro h m ⟨hl,mh,_⟩ ad
    have gt : 1 < m := by
      have pos := ad.1
      have ne : m≠1 := by rintro rfl; have := ad.2.1; simp at this
      omega
    exact ⟨gt,model_step (by omega) mh ad,force_of_model (by omega) mh ad⟩
  obtain ⟨h,gt,mh⟩ := seed
  obtain ⟨m,_,can⟩ := fresh [h] (by simpa using gt)
  change Adm h m at can
  have gm : 1 < m := by
    have pos := can.1
    have ne : m≠1 := by rintro rfl; have := can.2.1;simp at this
    omega
  have s : ∃h,1<h ∧ good h := ⟨m,gm,gm,model_step (by omega) mh can,force_of_model (by omega) mh can⟩
  exact fun m hp => (all_of_closed s step m hp).2.2
end Astra379440

open OMA.S_oeis_a379440
namespace Astra379440

theorem new_multiple_unused {q j m : ℕ} (hq : q.Prime)
    (prev : ∀ i ≤ j, ¬ q ∣ b i) (div : q ∣ m) : m ∉ terms j := by
  intro used
  rcases mem_terms.mp used with rfl | ⟨i,hi,eq⟩
  · exact hq.not_dvd_one div
  · apply prev i hi
    simpa [eq] using div

theorem prime_power_factor_adm {h p q e : ℕ} (pp : p.Prime) (pq : q.Prime) (hne : p ≠ q)
    (ep : 0 < e) (pd : p ∣ h) (nqd : ¬q ∣ h)
    (gap : ((e:ℤ) - h.factorization p).natAbs = 1) : Adm h (p^e*q) := by
  have hp := pow_pos pp.pos e
  refine ⟨Nat.mul_pos hp pq.pos,?_,?_⟩
  · intro eq
    have dvd := Nat.dvd_gcd ((dvd_pow_self p ep.ne').trans (dvd_mul_right (p^e) q)) pd
    exact pp.not_dvd_one (eq ▸ dvd)
  · intro s hs
    rw [Nat.primeFactors_mul hp.ne' pq.ne_zero,Nat.primeFactors_prime_pow ep.ne' pp,pq.primeFactors] at hs
    simp only [Finset.mem_union,Finset.mem_singleton] at hs
    rw [Nat.factorization_mul hp.ne' pq.ne_zero,pp.factorization_pow,pq.factorization,Finsupp.add_apply]
    rcases hs with eq|eq <;> subst s
    · simpa [Finsupp.single_apply,hne,Ne.symm hne] using gap
    · simp [Ne.symm hne,Nat.factorization_eq_zero_of_not_dvd nqd]

theorem first_factor_shape {q j : ℕ} (pq : q.Prime) (qm : q ∣ b (j+1))
    (prev : ∀ i ≤ j, ¬q ∣ b i) :
    ∃ p e : ℕ, p.Prime ∧ p ≠ q ∧ p ∣ b j ∧ 0 < e ∧ e=(b (j+1)).factorization p ∧
      ((e:ℤ)-(b j).factorization p).natAbs=1 ∧ b (j+1)=p^e*q := by
  let m := b (j+1)
  let h := b j
  have ad : Adm h m := (chain j).2.2
  obtain ⟨p,pp,pg⟩ := Nat.exists_prime_and_dvd ad.2.1
  have pm : p ∣ m := pg.trans (Nat.gcd_dvd_left _ _)
  have ph : p ∣ h := pg.trans (Nat.gcd_dvd_right _ _)
  have nqh : ¬q ∣ h := prev j le_rfl
  have diff : p ≠ q := by rintro rfl; exact nqh ph
  let e := m.factorization p
  have ep : 0 < e := pp.factorization_pos_of_dvd ad.1.ne' pm
  have gap := ad.2.2 p (Nat.mem_primeFactors.mpr ⟨pp,pm,ad.1.ne'⟩)
  have pe : p^e ∣ m := (pp.pow_dvd_iff_le_factorization ad.1.ne').mpr le_rfl
  have cp : Nat.Coprime p q := Nat.coprime_primes pp pq |>.mpr diff
  have div : p^e*q ∣ m := (cp.pow_left e).mul_dvd_of_dvd_of_dvd pe qm
  have good := prime_power_factor_adm pp pq diff ep ph nqh gap
  have notused := new_multiple_unused pq prev (dvd_mul_left q (p^e))
  exact ⟨p,e,pp,diff,ph,ep,rfl,gap,Nat.le_antisymm (minimal notused good) (Nat.le_of_dvd ad.1 div)⟩

theorem first_prime_event {q : ℕ} (_pq : q.Prime) (gt : 2<q)
    (someEvent : ∃ j, q ∣ b j) :
    ∃ j, q ∣ b (j+1) ∧ ∀ i ≤ j, ¬q ∣ b i := by
  classical
  let k := Nat.find someEvent
  have h : q ∣ b k := Nat.find_spec someEvent
  have hk : k ≠ 0 := by
    intro e
    rw [e,bzero] at h
    have := Nat.le_of_dvd (by decide : 0<2) h
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hk
  refine ⟨j,by simpa only [hj] using h,?_⟩
  intro i hi
  exact Nat.find_min someEvent (show i<k by omega)

end Astra379440

open OMA.S_oeis_a379440
namespace Astra379440

theorem uniform_small_prime_powers (hb : ValBound) (C : ℕ) :
    ∃ M, ∀ p ≤ C, p.Prime → ∀ j, p^((b j).factorization p) ≤ M := by
  induction C with
  | zero =>
    exact ⟨0,by intro p hp pp; have := pp.two_le; omega⟩
  | succ c ih =>
    obtain ⟨M,hM⟩ := ih
    by_cases hp : (c+1).Prime
    · obtain ⟨u,hu⟩ := hb (c+1) hp
      refine ⟨max M ((c+1)^u),?_⟩
      intro p hbound pp j
      rcases Nat.eq_or_lt_of_le hbound with rfl | h
      · exact (Nat.pow_le_pow_right (by omega) (hu j)).trans (le_max_right ..)
      · exact (hM p (by omega) pp j).trans (le_max_left ..)
    · refine ⟨M,?_⟩
      intro p hbound pp j
      apply hM p _ pp j
      by_contra! large
      have eq : p=c+1 := by omega
      exact hp (eq ▸ pp)

theorem fresh_factor_even {q j d : ℕ} (pr : q.Prime) (big : 2<q)
    (prev : ∀ i≤j, ¬q ∣ b i) (heven : 2 ∣ b j) (hm : b (j+1)=d*q) :
    d ≤ 2^((b j).factorization 2 + 1) := by
  let e := (b j).factorization 2+1
  have gap : ((e:ℤ)-(b j).factorization 2).natAbs=1 := by simp [e]
  have good := prime_power_factor_adm Nat.prime_two pr (by omega : 2≠q)
    (show 0<e by simp [e]) heven (prev j le_rfl) gap
  have no := new_multiple_unused pr prev (dvd_mul_left q (2^e))
  have le := minimal no good
  rw [hm] at le
  exact Nat.le_of_mul_le_mul_right le pr.pos

theorem fresh_factor_odd {p q j e : ℕ} (pp : p.Prime) (big : 2<q) (ep : 0<e)
    (pd : p ∣ b j) (hodd : ¬2 ∣ b j) (hm : b (j+1)=p^e*q)
    (gap : ((e:ℤ)-(b j).factorization p).natAbs=1) : Seen (2*p^e) := by
  have pne : p≠2 := by rintro rfl; exact hodd pd
  have good := prime_power_factor_adm pp Nat.prime_two pne ep pd hodd gap
  have mem : p^e*2 ∈ terms j := by
    by_contra no
    have le := minimal no good
    rw [hm] at le
    exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left big (pow_pos pp.pos e))) le
  rcases mem_terms.mp mem with one | ⟨i,_,hh⟩
  · omega
  · exact ⟨i,hh.trans (Nat.mul_comm _ _)⟩

/-- No model at a fixed integer gives an upper bound on all its one-prime-power decorations. -/
theorem cutoff_of_no_model
    (link : ∀ {h : ℕ}, 0<h → (∀ B : ℕ, ∃ p>B, p.Prime ∧ ∃ e>0, Seen (h*p^e)) → Model h)
    (no : ∀ h : ℕ, 1<h → ¬Model h) (H : ℕ) :
    ∃ K, ∀ h ≤ H, 1<h → ∀ p>K, p.Prime → ∀ e>0, ¬Seen (h*p^e) := by
  classical
  have one (h : ℕ) (hh : 1<h) : ∃ K, ∀ p>K, p.Prime → ∀ e>0, ¬Seen (h*p^e) := by
    have hn : ¬ (∀ B : ℕ, ∃ p>B, p.Prime ∧ ∃ e>0, Seen (h*p^e)) := fun unb =>
      no h hh (link (by omega) unb)
    push Not at hn
    exact hn
  induction H with
  | zero => exact ⟨0,by intro h h0 hh;omega⟩
  | succ h ih =>
    obtain ⟨prev,hprev⟩ := ih
    by_cases useful : 1<h+1
    · obtain ⟨cur,hcur⟩ := one (h+1) useful
      refine ⟨max prev cur,?_⟩
      intro d hd hdpos p hp hpprime e he
      rcases Nat.eq_or_lt_of_le hd with rfl | hd
      · exact hcur p (by omega) hpprime e he
      · exact hprev d (by omega) hdpos p (by omega) hpprime e he
    · exact ⟨prev,by intro d hd hpos;omega⟩

theorem find_bounded_seed
    (link : ∀ {h : ℕ}, 0<h → (∀ B : ℕ, ∃ p>B, p.Prime ∧ ∃ e>0, Seen (h*p^e)) → Model h)
    (newPrime : ∀ N : ℕ, ∃ q>N, q.Prime ∧ ∃ j, q ∣ b j)
    (hb : ValBound) : ∃ h, 1<h ∧ Model h := by
  classical
  by_contra! no
  obtain ⟨C,hC⟩ := cutoff_of_no_model @link no 2
  obtain ⟨M,hM⟩ := uniform_small_prime_powers hb C
  obtain ⟨a,ha⟩ := hb 2 Nat.prime_two
  let D := max M (2^(a+1))
  obtain ⟨K,hK⟩ := cutoff_of_no_model @link no D
  obtain ⟨q,hq,pq,someEvent⟩ := newPrime (max K 2)
  have big : 2<q := by omega
  obtain ⟨j,hj,prev⟩ := first_prime_event pq big someEvent
  obtain ⟨p,e,pp,_,pd,ep,ev,gap,eq⟩ := first_factor_shape pq hj prev
  have dgt : 1<p^e := one_lt_pow₀ pp.one_lt ep.ne'
  have dsmall : p^e≤D := by
    by_cases heven : 2 ∣ b j
    · have le := fresh_factor_even pq big prev heven eq
      have hpow : 2^((b j).factorization 2+1) ≤ 2^(a+1) :=
        Nat.pow_le_pow_right (by decide) (by have := ha j; omega)
      exact le.trans (hpow.trans (le_max_right ..))
    · have seen := fresh_factor_odd pp big ep pd heven eq gap
      have small : p ≤ C := by
        by_contra! large
        exact hC 2 le_rfl (by decide) p large pp e ep seen
      rw [ev]
      exact (hM p small pp (j+1)).trans (le_max_left ..)
  apply hK (p^e) dsmall dgt q (by omega) pq 1 (by decide)
  exact ⟨j+1,by simpa using eq⟩

end Astra379440

namespace Astra379440

theorem bounded_seed (hb : ValBound) : ∃ h, 1<h ∧ Model h :=
  find_bounded_seed @model_of_large_power (fresh_divisor_unbounded hb) hb

end Astra379440

namespace Astra379440
open OMA.S_oeis_a379440

def Unlimited (p : ℕ) := ∀ k : ℕ, ∃ j : ℕ, p^k∣b j

theorem find_unlimited (unb : ¬ ValBound) : ∃ p : ℕ, p.Prime ∧ Unlimited p := by
  classical
  unfold ValBound at unb
  push_neg at unb
  obtain ⟨p,pr,wide⟩ := unb
  refine ⟨p,pr,?_⟩
  intro k
  obtain ⟨j,hj⟩ := wide k
  have := (chain j).1
  exact ⟨j,(pr.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)⟩

theorem power_neighbor {p k h : ℕ} (pr : p.Prime) (hk : 2 ≤ k)
    (v : h.factorization p+1=k) : Adm h (p^k) := by
  have pd : p∣h := by
    by_contra no
    have := Nat.factorization_eq_zero_of_not_dvd no
    omega
  refine ⟨pow_pos pr.pos _,?_,?_⟩
  · intro eq
    have dv := Nat.dvd_gcd (dvd_pow_self p (by omega : k≠0)) pd
    exact pr.not_dvd_one (eq ▸ dv)
  · intro q hq
    rw [Nat.primeFactors_prime_pow (by omega) pr,Finset.mem_singleton] at hq
    subst q
    rw [pr.factorization_pow,Finsupp.single_eq_same,Int.natAbs_eq_iff]
    omega

theorem first_power {p k j : ℕ} (pr : p.Prime) (hk : 2 ≤ k) (div : p^k∣b j)
    (prior : ∀ i : ℕ, i<j → ¬p^k∣b i) : b j=p^k := by
  have grow : 4 ≤ p^k := (Nat.pow_le_pow_right (by decide : 0<2) hk).trans (Nat.pow_le_pow_left pr.two_le k)
  cases j with
  | zero =>
    have le := Nat.le_of_dvd (by decide : 0<b 0) div
    rw [bzero] at le
    omega
  | succ j =>
    have hm := (chain (j+1)).1
    have hh := (chain j).1
    have vc := (pr.pow_dvd_iff_le_factorization (by omega : b (j+1)≠0)).mp div
    have pd := (dvd_pow_self p (by omega : k≠0)).trans div
    have gap := (chain j).2.2.2.2 p (Nat.mem_primeFactors.mpr ⟨pr,pd,by omega⟩)
    rw [Int.natAbs_eq_iff] at gap
    have small : ¬ k ≤ (b j).factorization p :=
      fun h=>prior j (by omega) ((pr.pow_dvd_iff_le_factorization (by omega)).mpr h)
    have unused : p^k ∉ terms j := by
      intro mem
      rcases mem_terms.mp mem with one|⟨i,il,e⟩
      · omega
      · exact prior i (by omega) (e ▸ dvd_rfl)
    exact Nat.le_antisymm (minimal unused (power_neighbor pr hk (by omega))) (Nat.le_of_dvd (by omega) div)

theorem earliest {p k : ℕ} (pr : p.Prime) (hk : 2 ≤ k) (exists_ : ∃ j : ℕ, p^k∣b j) :
    ∃ j : ℕ, b j=p^k ∧ ∀ t : ℕ, p^k∣b t → j ≤ t := by
  classical
  let j := Nat.find exists_
  exact ⟨j,first_power pr hk (Nat.find_spec exists_) (fun i hi=>Nat.find_min exists_ hi),
    fun t ht=>Nat.find_min' exists_ ht⟩

theorem mixed_adm {p q k : ℕ} (pr : p.Prime) (qr : q.Prime) (diff : p≠q) (pos : 0<k) :
    Adm (p^(k+1)) (q*p^k) := by
  have pk := pow_ne_zero k pr.ne_zero
  refine ⟨Nat.mul_pos qr.pos (pow_pos pr.pos _),?_,?_⟩
  · intro eq
    have dv := Nat.dvd_gcd ((dvd_pow_self p pos.ne').trans (dvd_mul_left (p^k) q))
      (dvd_pow_self p (by omega : k+1≠0))
    exact pr.not_dvd_one (eq ▸ dv)
  · intro s hs
    rw [Nat.primeFactors_mul qr.ne_zero pk,Nat.primeFactors_prime_pow pos.ne' pr,qr.primeFactors] at hs
    simp only [Finset.mem_union,Finset.mem_singleton] at hs
    rw [Nat.factorization_mul qr.ne_zero pk,Finsupp.add_apply,qr.factorization,pr.factorization_pow,
      pr.factorization_pow]
    rcases hs with e|e <;> subst s <;> simp [Finsupp.single_apply,diff,Ne.symm diff,Int.natAbs_eq_iff]

end Astra379440

namespace Astra379440
open OMA.S_oeis_a379440
theorem mixed_seen {p q k : ℕ} (pr : p.Prime) (qr : q.Prime) (diff : p≠q)
    (other : (p=2 ∧ q=3) ∨ q=2) (hk : 2 ≤ k) (un : Unlimited p) : Seen (q*p^k) := by
  classical
  obtain ⟨j,pureNext,_⟩ := earliest pr (k:=k+1) (by omega) (un _)
  obtain ⟨i,pure,small⟩ := earliest pr hk (un _)
  have earlier : i ≤ j := small j (by rw [pureNext,pow_succ];exact dvd_mul_right _ _)
  have adm : Adm (b j) (q*p^k) := pureNext ▸ mixed_adm pr qr diff (by omega)
  by_cases used : q*p^k∈terms j
  · rcases mem_terms.mp used with one|⟨a,_,e⟩
    · have ql := Nat.le_of_dvd (Nat.mul_pos qr.pos (pow_pos pr.pos _)) (dvd_mul_right q (p^k))
      have := qr.two_le;omega
    · exact ⟨a,e⟩
  let m := b (j+1)
  have cap : m ≤ q*p^k := minimal used adm
  have ad : Adm (p^(k+1)) m := pureNext ▸ (chain j).2.2
  have pm : p∣m := by
    by_contra ndiv
    have cp := (pr.coprime_iff_not_dvd.mpr ndiv).pow_left (k+1)
    exact ad.2.1 cp.symm
  have gap := ad.2.2 p (Nat.mem_primeFactors.mpr ⟨pr,pm,ad.1.ne'⟩)
  rw [pr.factorization_pow,Finsupp.single_eq_same,Int.natAbs_eq_iff] at gap
  have mk : p^k ∣ m := (pr.pow_dvd_iff_le_factorization ad.1.ne').mpr (by omega)
  have distinct : m ≠ p^k := by
    intro e
    apply (chain j).2.1
    rw [show b (j+1)=p^k from e]
    exact mem_terms.mpr (Or.inr ⟨i,earlier,pure⟩)
  have current : m ≠ p^(k+1) := by
    intro e
    exact Nat.succ_ne_self j (b_inj (e.trans pureNext.symm))
  obtain ⟨t,tm⟩ := mk
  have pos := pow_pos pr.pos k
  have smallt : t ≤ q := by
    rw [tm,Nat.mul_comm q] at cap
    exact Nat.le_of_mul_le_mul_left cap pos
  have tpos : 0<t := by by_contra! e;have := ad.1;simp [show t=0 by omega] at tm;omega
  have tone : t≠1 := by intro e;exact distinct (by simpa [e] using tm)
  have teq : t=q := by
    rcases other with ⟨hp,hq⟩|hq
    · have ttwo : t≠2 := by
        intro et
        apply current
        rw [tm,et,pow_succ,←hp]
      omega
    · omega
  exact ⟨j+1,by simpa [teq,Nat.mul_comm] using tm⟩

theorem mixed_later {p q : ℕ} (pr : p.Prime) (qr : q.Prime)
    (all : ∀k : ℕ, 2 ≤ k → Seen (q*p^k)) (N : ℕ) :
    ∃ j k : ℕ, N ≤ j ∧ 2 ≤ k ∧ b j=q*p^k := by
  let k := (terms N).sum+2
  obtain ⟨j,hj⟩ := all k (by dsimp [k];omega)
  refine ⟨j,k,?_,by dsimp [k];omega,hj⟩
  by_contra! early
  have inside := mem_terms.mpr (Or.inr ⟨j,early.le,hj⟩)
  have ub := mem_le_sum inside
  have high : k < p^k := (show k < 2^k from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left pr.two_le _)
  have le : p^k ≤ q*p^k := Nat.le_of_dvd (Nat.mul_pos qr.pos (pow_pos pr.pos _)) (dvd_mul_left _ _)
  have bound : (terms N).sum < k := by dsimp [k];omega
  omega

end Astra379440

namespace Astra379440
open OMA.S_oeis_a379440

theorem mixed_square_adm {p q r k : ℕ} (pr : p.Prime) (qr : q.Prime) (rr : r.Prime)
    (pq : p≠q) (rp : r≠p) (rq : r≠q) : Adm (q*p^k) (q^2*r) := by
  have pp := pow_ne_zero k pr.ne_zero
  have qq := pow_ne_zero 2 qr.ne_zero
  refine ⟨Nat.mul_pos (pow_pos qr.pos _) rr.pos,?_,?_⟩
  · intro eq
    have dv := Nat.dvd_gcd ((dvd_pow_self q (by decide : 2≠0)).trans (dvd_mul_right (q^2) r))
      (dvd_mul_right q (p^k))
    exact qr.not_dvd_one (eq ▸ dv)
  · intro s hs
    rw [Nat.primeFactors_mul qq rr.ne_zero,Nat.primeFactors_prime_pow (by decide) qr,rr.primeFactors] at hs
    simp only [Finset.mem_union,Finset.mem_singleton] at hs
    rw [Nat.factorization_mul qq rr.ne_zero,Nat.factorization_mul qr.ne_zero pp,Finsupp.add_apply,
      Finsupp.add_apply,qr.factorization_pow,pr.factorization_pow,rr.factorization,qr.factorization]
    rcases hs with e|e <;> subst s <;> simp [Finsupp.single_apply,pq,Ne.symm pq,rp,Ne.symm rp,rq,Ne.symm rq]

theorem seed_from_unlimited {p q : ℕ} (pr : p.Prime) (qr : q.Prime) (diff : p≠q)
    (other : (p=2 ∧ q=3) ∨ q=2) (un : Unlimited p) : Model (q^2) := by
  apply model_of_large_prime (pow_pos qr.pos _)
  intro B
  obtain ⟨r,hi,rr⟩ := Nat.exists_infinite_primes (B+p+q+1)
  refine ⟨r,by omega,rr,force_seen (fun N=>?_)⟩
  obtain ⟨j,k,hj,_,eq⟩ := mixed_later pr qr (fun _ hk=>mixed_seen pr qr diff other hk un) N
  refine ⟨j,hj,?_⟩
  rw [eq]
  exact mixed_square_adm pr qr rr diff (by omega) (by omega)

theorem unbounded_seed (hn : ¬ValBound) : ∃h,1<h ∧ Model h := by
  obtain ⟨p,pr,un⟩ := find_unlimited hn
  by_cases two : p=2
  · subst p
    exact ⟨3^2,by decide,seed_from_unlimited pr (by decide : Nat.Prime 3) (by decide) (Or.inl ⟨rfl,rfl⟩) un⟩
  · exact ⟨2^2,by decide,seed_from_unlimited pr Nat.prime_two two (Or.inr rfl) un⟩

end Astra379440

open OMA.S_oeis_a379440
namespace Astra379440

theorem neighbors_on_b {i p:ℕ} (pr:p.Prime) (hp:2 < p) (bi:b (i+1)=p) :
    b i=p^2 ∧ b (i+2)=2*p^2 := by
  classical
  have ad:Adm (b i) p := bi ▸ (chain i).2.2
  have existsSquare : ∃j,p^2∣b j :=
    ⟨i,before_prime pr (by have h:=(chain i).1;omega) ad⟩
  let j:=Nat.find existsSquare
  have first : ∀t < j,¬p^2∣b t := fun t h=>Nat.find_min existsSquare h
  have atj : b j=p^2 := first_square pr hp (Nat.find_spec existsSquare) first
  have following := first_follow pr hp atj first
  have ji : j=i := by have eq:=b_inj (following.trans bi.symm);omega
  have ai:=ji ▸ atj
  have firsti := ji ▸ first
  refine ⟨ai,?_⟩
  have unused : 2*p^2∉terms (i+1) := by
    intro hm
    rcases mem_terms.mp hm with one|⟨t,ht,bt⟩
    · nlinarith [Nat.le_mul_self p]
    · by_cases small:t < i
      · apply firsti t small
        rw [bt];exact dvd_mul_left _ _
      · rcases (show t=i ∨ t=i+1 by omega) with rfl|rfl
        · rw [ai] at bt;nlinarith [Nat.le_mul_self p]
        · rw [bi] at bt;nlinarith [Nat.le_mul_self p]
  have up:=minimal unused (show Adm (b (i+1)) (2*p^2) by rw [bi];exact twice_adm pr hp)
  have nextadm := (chain (i+1)).2.2
  rw [bi] at nextadm
  obtain ⟨k,hk⟩:=after_prime pr nextadm
  have distinct : b (i+2)≠p^2 := by
    intro h
    have eq:=b_inj (h.trans ai.symm)
    omega
  have kpos : 0 < k := by
    by_contra! h
    have e:k=0 := by omega
    rw [e,mul_zero] at hk
    have hpos:=nextadm.1
    omega
  have k2 : 2 ≤ k := by
    by_contra! h
    have e:k=1 := by omega
    rw [e,mul_one] at hk
    exact distinct hk
  exact Nat.le_antisymm up (by rw [hk,Nat.mul_comm 2];exact Nat.mul_le_mul_left _ k2)

theorem prime_neighbors : ∀ n : ℕ, 1  ≤  n → (a n).Prime → 2  <  a n →
    a (n-1)=a n^2 ∧ a (n+1)=2*a n^2 := by
  intro n hn pr hp
  have hn3 : 3 ≤ n := by
    by_contra! hh
    have : a n=n := by simp [a,show n ≤ 2 by omega]
    omega
  let j:=n-3
  have idx:n=j+3 := by dsimp [j];omega
  have e:a n=b (j+1) := by rw [idx];exact a_shift (j+1)
  obtain ⟨pre,post⟩:=neighbors_on_b pr hp e.symm
  have bef : a (n-1)=b j := by rw [show n-1=j+2 by omega,a_shift]
  have aft : a (n+1)=b (j+2) := by rw [show n+1=(j+2)+2 by omega,a_shift]
  exact ⟨bef.trans pre,aft.trans post⟩

theorem positive_inj : Set.InjOn a {n:ℕ | 1 ≤ n} := by
  intro n hn m hm eq
  change 1 ≤ n at hn
  change 1 ≤ m at hm
  have gt {k:ℕ} (h:2 ≤ k) : 1 < a k := by
    have idx:k=(k-2)+2 := by omega
    rw [idx,a_shift]
    exact (chain _).1
  by_cases en:n=1
  · subst n
    have u:a 1=1 := rfl
    by_contra! h
    have := gt (show 2 ≤ m by omega)
    omega
  by_cases em:m=1
  · subst m
    have u:a 1=1 := rfl
    have := gt (show 2 ≤ n by omega)
    omega
  have ns:n=(n-2)+2 := by omega
  have ms:m=(m-2)+2 := by omega
  have e : b (n-2)=b (m-2) := by
    rw [←a_shift,←a_shift,←ns,←ms];exact eq
  have z:=b_inj e
  omega
end Astra379440

open OMA.S_oeis_a379440
namespace Astra379440
theorem complete : (∀ n : ℕ, 1 ≤ n → (a n).Prime → 2 < a n →
    a (n-1) = a n ^ 2 ∧ a (n+1) = 2 * a n ^ 2) ∧
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  have seed : ∃ h,1<h ∧ Model h := by
    by_cases bounded : ValBound
    · exact bounded_seed bounded
    · exact unbounded_seed bounded
  refine ⟨prime_neighbors,?_,positive_inj,?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n
    rcases n with _|(_|j)
    · omega
    · decide
    · rw [a_shift]
      exact (chain j).1.le
  · intro m hm
    change 1 ≤ m at hm
    rcases eq_or_lt_of_le hm with one|more
    · exact ⟨1,by decide,one⟩
    · obtain ⟨j,eq⟩ := all_seen seed m more
      exact ⟨j+2,(show 1 ≤ j+2 by omega),(a_shift j).trans eq⟩
end Astra379440

theorem OMA.rootSolution_oeis_a379440 : type_of% @OMA.S_oeis_a379440.main := Astra379440.complete

-- Step proof (proverF2s for @YevhenDiachenko0): such an m is positive, and the copied root theorem
-- says a maps {n | 1 <= n} onto {m | 1 <= m}.
theorem OMA.solution : OMA.R_oeis_a379440_R1.H2 := by
  intro m hm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      simp at hm
    · exact h
  obtain ⟨n, hn, hnm⟩ := OMA.rootSolution_oeis_a379440.2.surjOn (show m ∈ {m : ℕ | 1 ≤ m} from hm1)
  exact ⟨n, hn, hnm⟩
