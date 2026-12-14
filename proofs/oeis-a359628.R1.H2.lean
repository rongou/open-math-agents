import OMAReductions.R_oeis_a359628_R1
import Mathlib

/-! Occupied-head merging reuses the project’s accepted H1 proof. -/

section AcceptedHeadMerge
namespace OMA.H1Concentration
open Function OMA.S_oeis_a359628
variable {n : ℕ} {a b x y r : Fin n} {h f g : Fin n → Fin n}
private abbrev IsHead (a b x : Fin n) : Prop :=x=a∨x=b
private def zcl (a b : Fin n) (f : Fin n → Fin n) (x : Fin n) : Fin n :=
  if IsHead a b x∨IsHead a b (f x) then x else f x
private theorem zpo (hx : ¬ IsHead a b x) :
    ¬ IsHead a b (zcl a b f x) := by
  by_cases hf : IsHead a b (f x) <;> simp [zcl,hx,hf]
private theorem zjd (hx : ¬ IsHead a b x) (k : ℕ) :
    ¬ IsHead a b ((zcl a b f)^[k] x) := by
  induction k generalizing x with
  | zero=> exact hx
  | succ k ih=> exact ih (zpo hx)
private def zhR (p : Fin n → Fin n) (x r : Fin n) : Prop :=
  ∃ k : ℕ,p^[k] x=r∧p r=r
private theorem zoY {p : Fin n → Fin n}
    (hr : zhR p x r) (hy : zhR p x y) : r=y := by
  obtain ⟨i,hi,hr⟩ :=hr
  obtain ⟨j,hj,hy⟩ :=hy
  have fixed_iterate {v : Fin n} (hv : p v=v) (k : ℕ) : p^[k] v=v := by
    induction k with
    | zero=> rfl
    | succ k ih=> rw [iterate_succ_apply,hv,ih]
  calc
    r=p^[j+i] x := by rw [iterate_add_apply,hi,fixed_iterate hr]
    _=p^[i+j] x := by rw [Nat.add_comm]
    _=y := by rw [iterate_add_apply,hj,fixed_iterate hy]
private noncomputable def sink (p : Fin n → Fin n) (x : Fin n) : Option (Fin n) := by
  classical
  exact if hs : ∃ r,zhR p x r then some (Classical.choose hs) else none
private theorem zdO {p : Fin n → Fin n} :
    sink p x=some r↔zhR p x r := by
  classical
  unfold sink
  split
  next hs=>
    have he :=Classical.choose_spec hs
    constructor
    · intro hr
      rw [← Option.some.inj hr]
      exact he
    · intro hr
      exact congrArg some (zoY he hr)
  next hs=>
    simp only [reduceCtorEq,false_iff]
    exact fun hr=> hs ⟨r,hr⟩
private theorem zrt {p : Fin n → Fin n} (hx : p x=x) :
    sink p x=some x :=zdO.mpr ⟨0,rfl,hx⟩
private theorem zsK (p : Fin n → Fin n) (x : Fin n) :
    sink p (p x)=sink p x := by
  have step (r : Fin n) : zhR p (p x) r↔zhR p x r := by
    constructor
    · rintro ⟨k,hk,hr⟩
      exact ⟨k+1,hk,hr⟩
    · rintro ⟨k,hk,hr⟩
      cases k with
      | zero=>
        have e : x=r :=hk
        subst r
        exact ⟨0,hr,hr⟩
      | succ k=> exact ⟨k,hk,hr⟩
  cases hs : sink p x with
  | none=>
    cases ht : sink p (p x) with
    | none=> rfl
    | some r=>
      have hc :=zdO.mpr ((step r).mp (zdO.mp ht))
      rw [hs] at hc
      cases hc
  | some r=> exact zdO.mpr ((step r).mpr (zdO.mp hs))
private theorem zho (hx : ¬ IsHead a b x)
    (hs : sink (zcl a b f) x=some r) : ¬ IsHead a b r := by
  obtain ⟨k,hk,_⟩ :=zdO.mp hs
  rw [← hk]
  exact zjd hx k
private theorem zeO (hf : ∀ i,f i≠i) (hx : ¬ IsHead a b x)
    (hs : sink (zcl a b f) x=some r) : IsHead a b (f r) := by
  have hr :=zho hx hs
  have ⟨_,_,hfix⟩ :=zdO.mp hs
  by_contra hn
  exact hf r (by simpa [zcl,hr,hn] using hfix)
private theorem arc (f : Fin n → Fin n) (x : Fin n) : (funGraph f).Reachable x (f x) := by
 by_cases hx : x=f x
 · rw [← hx]
 · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hx,Or.inl rfl⟩)
private theorem zpt (x : Fin n) (k : ℕ) :
    (funGraph f).Reachable x ((zcl a b f)^[k] x) := by
  have step (i : Fin n) : (funGraph f).Reachable i (zcl a b f i) := by
    unfold zcl
    split
    · rfl
    · exact arc f i
  induction k generalizing x with
  | zero=> rfl
  | succ k ih=> exact (step x).trans (ih (zcl a b f x))
private theorem zrG (hs : sink (zcl a b f) x=some r) :
    (funGraph f).Reachable x r := by
  obtain ⟨k,rfl,_⟩ :=zdO.mp hs
  exact zpt x k
private theorem send (q : Fin n → Fin n)
    (hq : ∀ i,(funGraph g).Reachable (q i) (q (f i)))
    (hr : (funGraph f).Reachable x y) : (funGraph g).Reachable (q x) (q y) := by
  obtain ⟨w⟩ :=hr
  induction w with
  | nil=> rfl
  | @cons u v z edge _ ih=>
    obtain ⟨_,he | he⟩ :=(SimpleGraph.fromRel_adj _ _ _).mp edge
    · exact (he ▸ hq u).trans ih
    · exact (he ▸ hq v).symm.trans ih
private def aims (a b : Fin n) (h f : Fin n → Fin n) (c : Fin n) : Prop :=
  ∃ i r,IsHead a b i∧ ¬ IsHead a b (f i)∧
    sink (zcl a b f) (f i)=some r∧h r=c
private noncomputable def zaY (a b : Fin n) (h f : Fin n → Fin n) : Equiv.Perm (Fin n) := by
  classical
  exact if aims a b h f a then Equiv.refl _ else Equiv.swap a b
private theorem zfC (x : Fin n) :
    zaY a b h f (zaY a b h f x)=x := by
  classical
  by_cases he : aims a b h f a <;> simp [zaY,he,Equiv.swap_apply_self]
private theorem zcA (hx : ¬ IsHead a b x) : zaY a b h f x=x := by
 classical
 by_cases he : aims a b h f a
 · simp [zaY,he]
 · simp [zaY,he,Equiv.swap_apply_of_ne_of_ne (fun e=> hx (Or.inl e))
     (fun e=> hx (Or.inr e))]
private theorem zdX : IsHead a b (zaY a b h f x)↔IsHead a b x := by
 classical
 by_cases hx : IsHead a b x
 · simp only [hx,iff_true]
   by_cases he : aims a b h f a <;> rcases hx with rfl | rfl <;>
     simp [zaY,he,IsHead]
 · rw [zcA hx]
private noncomputable def zaz (a b : Fin n) (h f : Fin n → Fin n) (i : Fin n) : Fin n :=
  if IsHead a b i then zaY a b h f (f (zaY a b h f i))
  else if IsHead a b (f i)∧IsHead a b (h i) then b else zaY a b h f (f i)
private theorem zdb (hx : IsHead a b x) :
    zaz a b h f (zaY a b h f x)=zaY a b h f (f x) := by
  rw [zaz,if_pos (zdX.mpr hx),zfC]
private theorem zcq (hx : ¬ IsHead a b x) (hfx : ¬ IsHead a b (f x)) :
    zaz a b h f x=f x := by
  simp [zaz,hx,hfx,zcA hfx]
private theorem zbI (hx : ¬ IsHead a b x) :
    IsHead a b (zaz a b h f x)↔IsHead a b (f x) := by
  rw [zaz,if_neg hx]
  split
  next hh=> exact ⟨fun _=> hh.1,fun _=> Or.inr rfl⟩
  next _=> exact zdX
private theorem zej (hx : ¬ IsHead a b x) (hfx : IsHead a b (f x))
    (hhx : IsHead a b (h x)) : zaz a b h f x=b := by
  simp [zaz,hx,hfx,hhx]
private theorem zcP (hx : ¬ IsHead a b x) (hhx : ¬ IsHead a b (h x)) :
    zaz a b h f x=zaY a b h f (f x) := by
  simp [zaz,hx,hhx]
private theorem zeJ (a b : Fin n) (h f : Fin n → Fin n) :
    zcl a b (zaz a b h f)=zcl a b f := by
  funext i
  by_cases hi : IsHead a b i
  · simp [zcl,hi]
  · by_cases hf : IsHead a b (f i)
    · have hg :=(zbI (h :=h) hi).mpr hf
      simp [zcl,hi,hf,hg]
    · simp [zcl,hi,hf,zcq hi hf]
private theorem zjm (a b : Fin n) (h f : Fin n → Fin n) (c : Fin n) :
    aims a b h (zaz a b h f) c↔aims a b h f c := by
  constructor
  · rintro ⟨i,r,hi,hgi,hr,hc⟩
    let j :=zaY a b h f i
    have hj : IsHead a b j :=zdX.mpr hi
    have he : zaz a b h f i=zaY a b h f (f j) := by
      simpa only [j,zfC] using (zdb (h :=h) (f :=f) hj)
    have hfj : ¬ IsHead a b (f j) :=fun hn=> hgi (he ▸ zdX.mpr hn)
    have he' : zaz a b h f i=f j :=he.trans (zcA hfj)
    exact ⟨j,r,hj,hfj, by simpa only [zeJ,he'] using hr,hc⟩
  · rintro ⟨i,r,hi,hfi,hr,hc⟩
    have he : zaz a b h f (zaY a b h f i)=f i :=
      (zdb hi).trans (zcA hfi)
    exact ⟨zaY a b h f i,r,zdX.mpr hi,he ▸ hfi,
      by simpa only [zeJ,he] using hr,hc⟩
private theorem zpy {f₁ f₂ : Fin n → Fin n}
    (hf₁ : ∀ i,f₁ i≠h i) (hf₂ : ∀ i,f₂ i≠h i)
    (he : zaz a b h f₁=zaz a b h f₂) : f₁=f₂ := by
  classical
  have haim : aims a b h f₁ a↔aims a b h f₂ a :=
    (zjm a b h f₁ a).symm.trans (he ▸ zjm a b h f₂ a)
  have hperm : zaY a b h f₁=zaY a b h f₂ := by
    by_cases ha : aims a b h f₁ a
    · simp [zaY,ha,haim.mp ha]
    · have hb : ¬ aims a b h f₂ a :=fun hh=> ha (haim.mpr hh)
      simp [zaY,ha,hb]
  funext i
  by_cases hi : IsHead a b i
  · have hh :=congrFun he (zaY a b h f₁ i)
    rw [zdb hi,hperm,zdb hi] at hh
    exact (zaY a b h f₂).injective hh
  · have hh :=congrFun he i
    by_cases hfi : IsHead a b (f₁ i)
    · have hfi' : IsHead a b (f₂ i) :=(zbI hi).mp
        (hh ▸ (zbI hi).mpr hfi)
      by_cases hhi : IsHead a b (h i)
      · rcases hhi with ha | hb
        · exact (hfi.resolve_left (ha ▸ hf₁ i)).trans (hfi'.resolve_left (ha ▸ hf₂ i)).symm
        · exact (hfi.resolve_right (hb ▸ hf₁ i)).trans (hfi'.resolve_right (hb ▸ hf₂ i)).symm
      · rw [zcP hi hhi,zcP hi hhi,hperm] at hh
        exact (zaY a b h f₂).injective hh
    · have hfi' : ¬ IsHead a b (f₂ i) :=fun h₂=> hfi ((zbI hi).mp
        (hh.symm ▸ (zbI hi).mpr h₂))
      simpa only [zcq hi hfi,zcq hi hfi'] using hh
private theorem zoc (hfree : ∀ i,h i≠i) (heq : h a=h b)
    (hx : IsHead a b x) : ¬ IsHead a b (h x) := by
  have ha : ¬ IsHead a b (h a) :=fun hh=>
    hh.elim (hfree a) (fun he=> hfree b (heq.symm.trans he))
  rcases hx with rfl | rfl
  · exact ha
  · exact heq ▸ ha
private theorem zmY (hab : a≠b) (hfree : ∀ i,h i≠i)
    (heq : h a=h b) (hf : ∀ i,f i≠i∧f i≠h i) (i : Fin n) :
    zaz a b h f i≠i∧zaz a b h f i≠(if h i=b then a else h i) := by
  let e :=zaY a b h f
  by_cases hi : IsHead a b i
  · have hei : IsHead a b (e i) :=zdX.mpr hi
    have hhi :=zoc hfree heq hi
    have hsame : h (e i)=h i := by
      rcases hi with hi | hi <;> rcases hei with hei | hei <;> rw [hei,hi] <;> simp only [heq]
    rw [zaz,if_pos hi,if_neg (fun eq=> hhi (Or.inr eq))]
    change e (f (e i))≠i∧e (f (e i))≠h i
    refine ⟨fun eq=> (hf (e i)).1 (e.injective (eq.trans (zfC i).symm)), ?_⟩
    intro eq
    apply (hf (e i)).2
    rw [hsame]
    exact e.injective (eq.trans (zcA hhi).symm)
  · by_cases hhi : IsHead a b (h i)
    · have hforb : (if h i=b then a else h i)=a := by
        rcases hhi with he | he <;> simp [he,hab]
      rw [hforb]
      by_cases hfi : IsHead a b (f i)
      · rw [zej hi hfi hhi]
        exact ⟨fun he=> hi (Or.inr he.symm),hab.symm⟩
      · rw [zcq hi hfi]
        exact ⟨(hf i).1,fun eq=> hfi (Or.inl eq)⟩
    · rw [zcP hi hhi,if_neg (fun eq=> hhi (Or.inr eq))]
      exact ⟨fun eq=> (hf i).1 (e.injective (eq.trans (zcA hi).symm)),
        fun eq=> (hf i).2 (e.injective (eq.trans (zcA hhi).symm))⟩
private theorem zdA (hs : sink (zcl a b f) x=some r) :
    (funGraph (zaz a b h f)).Reachable x (zaz a b h f r) := by
  have hr : (funGraph (zaz a b h f)).Reachable x r :=
    zrG (a :=a) (b :=b) (by simpa only [zeJ] using hs)
  exact hr.trans (arc _ _)
private theorem zpE (hab : a≠b) (hf : ∀ i,f i≠i)
    (ha : aims a b h f a) (hb : aims a b h f b) :
    (funGraph (zaz a b h f)).Reachable a b := by
  classical
  have ha' : zaz a b h f a=f a := by
    simp [zaz,IsHead,zaY,ha]
  have reach {i r : Fin n} (hia : i=a) (hfi : ¬ IsHead a b (f i))
      (hs : sink (zcl a b f) (f i)=some r) (hr : IsHead a b (h r)) :
      (funGraph (zaz a b h f)).Reachable a b := by
    subst i
    have hpath :=zdA (h :=h) hs
    rw [zej (zho hfi hs) (zeO hf hfi hs) hr] at hpath
    have harc :=arc (zaz a b h f) a
    rw [ha'] at harc
    exact harc.trans hpath
  obtain ⟨i,r,hi,hfi,hsr,hha⟩ :=ha
  obtain ⟨j,s,hj,hfj,hss,hhb⟩ :=hb
  have hij : i≠j := by
    intro he
    subst j
    have hrs :=Option.some.inj (hsr.symm.trans hss)
    exact hab (hha.symm.trans ((congrArg h hrs).trans hhb))
  rcases hi with hia | hib
  · exact reach hia hfi hsr (Or.inl hha)
  · exact reach (hj.resolve_right (fun hjb=> hij (hib.trans hjb.symm))) hfj hss (Or.inr hhb)
private theorem zjz (hab : a≠b) (hf : ∀ i,f i≠i∧f i≠h i)
    (hx : IsHead a b x) (hfx : ¬ IsHead a b (f x))
    (hs : sink (zcl a b f) (f x)=some r) :
    (funGraph (zaz a b h f)).Reachable (f x) (zaY a b h f (f r)) := by
  classical
  have hpath :=zdA (h :=h) hs
  have hr :=zho hfx hs
  have hfr :=zeO (fun i=> (hf i).1) hfx hs
  by_cases hh : IsHead a b (h r)
  · rw [zej hr hfr hh] at hpath
    rcases hh with ha | hb
    · have haim : aims a b h f a :=⟨x,r,hx,hfx,hs,ha⟩
      have hfb : f r=b :=hfr.resolve_left (ha ▸ (hf r).2)
      simpa [zaY,haim,hfb] using hpath
    · have hfa : f r=a :=hfr.resolve_right (hb ▸ (hf r).2)
      by_cases haim : aims a b h f a
      · have hb' :=zpE hab (fun i=> (hf i).1) haim ⟨x,r,hx,hfx,hs,hb⟩
        simpa [zaY,haim,hfa] using hpath.trans hb'.symm
      · simpa [zaY,haim,hfa] using hpath
  · simpa only [zcP hr hh] using hpath
private noncomputable def zgh (a b : Fin n) (h f : Fin n → Fin n) (x : Fin n) : Fin n :=
  if IsHead a b x then zaY a b h f x
  else match sink (zcl a b f) x with
    | none=> x
    | some r=> zaY a b h f (f r)
private theorem zse (hab : a≠b) (hf : ∀ i,f i≠i∧f i≠h i) (x : Fin n) :
    (funGraph (zaz a b h f)).Reachable (zgh a b h f x) (zgh a b h f (f x)) := by
  by_cases hx : IsHead a b x
  · have step :=arc (zaz a b h f) (zaY a b h f x)
    rw [zdb hx] at step
    by_cases hfx : IsHead a b (f x)
    · simpa [zgh,hx,hfx] using step
    · rw [zcA hfx] at step
      cases hs : sink (zcl a b f) (f x) with
      | none=> simpa [zgh,hx,hfx,hs] using step
      | some r=> simpa [zgh,hx,hfx,hs] using
          step.trans (zjz hab hf hx hfx hs)
  · by_cases hfx : IsHead a b (f x)
    · have hstop : zcl a b f x=x := by simp [zcl,hfx]
      simp [zgh,hx,hfx,zrt hstop]
    · have hstop : zcl a b f x=f x := by simp [zcl,hx,hfx]
      have hs' : sink (zcl a b f) (f x)=sink (zcl a b f) x := by
        simpa only [hstop] using zsK (zcl a b f) x
      cases hs : sink (zcl a b f) x with
      | none=>
        have step :=arc (zaz a b h f) x
        rw [zcq hx hfx] at step
        simpa [zgh,hx,hfx,hs,hs'] using step
      | some r=> simp [zgh,hx,hfx,hs,hs']
private theorem zjg (hf : ∀ i,f i≠i) (x : Fin n) :
    ∃ j,(funGraph (zaz a b h f)).Reachable x (zgh a b h f j) := by
  have hhead {j : Fin n} (hj : IsHead a b j) : zgh a b h f (zaY a b h f j)=j := by
    rw [zgh,if_pos (zdX.mpr hj),zfC]
  by_cases hx : IsHead a b x
  · exact ⟨zaY a b h f x, by rw [hhead hx]⟩
  · cases hs : sink (zcl a b f) x with
    | none=> exact ⟨x, by simp [zgh,hx,hs]⟩
    | some r=>
      have hfr :=zeO hf hx hs
      have hgr :=(zbI (h :=h) (zho hx hs)).mpr hfr
      exact ⟨zaY a b h f (zaz a b h f r), by
        rw [hhead hgr]
        exact zdA hs⟩
private theorem zjV (hab : a≠b) (hf : ∀ i,f i≠i∧f i≠h i)
    (hc : (funGraph f).Connected) : (funGraph (zaz a b h f)).Connected := by
  have : Nonempty (Fin n) :=⟨a⟩
  apply SimpleGraph.Connected.mk
  intro i j
  obtain ⟨u,hu⟩ :=zjg (a :=a) (b :=b) (h :=h) (fun k=> (hf k).1) i
  obtain ⟨v,hv⟩ :=zjg (a :=a) (b :=b) (h :=h) (fun k=> (hf k).1) j
  exact hu.trans ((send _ (zse hab hf) (hc u v)).trans hv.symm)
end OMA.H1Concentration
open OMA.H1Concentration OMA.S_oeis_a359628
theorem OMA.a359628_checked_H1 : OMA.R_oeis_a359628_R1.H1 := by
 classical
 intro n _ h a b hfree _ _ hab heq
 unfold countConn
 refine Finset.card_le_card_of_injOn (zaz a b h) ?_ ?_
 · intro f hf
   simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and,
     Finset.mem_erase,and_true] at hf ⊢
   have hold (i : Fin n) : f i≠i∧f i≠h i :=⟨(hf.1 i).2,(hf.1 i).1⟩
   have hnew :=zmY hab hfree heq hold
   exact ⟨fun i=> ⟨(hnew i).2,(hnew i).1⟩,zjV hab hold hf.2⟩
 · intro f hf g hg e
   simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and,
     Finset.mem_erase,and_true] at hf hg
   exact zpy (fun i=> (hf.1 i).1) (fun i=> (hg.1 i).1) e
end AcceptedHeadMerge
namespace zaa
open Function
def graph {V : Type*} (f : V → V) : SimpleGraph V :=
  SimpleGraph.fromRel (fun a b=> f a=b)
def Join {V : Type*} (f : V → V) (x y : V) : Prop :=
  ∃ a b : ℕ,f^[a] x=f^[b] y
theorem zfN {V : Type*} (f : V → V) (x : V) : Join f x x :=
  ⟨0,0,rfl⟩
theorem zkm {V : Type*} {f : V → V} {x y : V} : Join f x y → Join f y x
  | ⟨a,b,e⟩=> ⟨b,a,e.symm⟩
theorem zeQ {V : Type*} {f : V → V} {x y z : V}
    (h : Join f x y) (h' : Join f y z) : Join f x z := by
  rcases h with ⟨a,b,e⟩
  rcases h' with ⟨c,d,g⟩
  refine ⟨c+a,b+d,?_⟩
  calc
    f^[c+a] x=f^[c] (f^[a] x) :=Function.iterate_add_apply f c a x
    _=f^[c] (f^[b] y) :=congrArg (f^[c]) e
    _=f^[c+b] y :=(Function.iterate_add_apply f c b y).symm
    _=f^[b+c] y := by rw [Nat.add_comm c b]
    _=f^[b] (f^[c] y) :=Function.iterate_add_apply f b c y
    _=f^[b] (f^[d] z) :=congrArg (f^[b]) g
    _=f^[b+d] z :=(Function.iterate_add_apply f b d z).symm
theorem zfT {V : Type*} (f : V → V) (x : V) : Join f x (f x) :=
  ⟨1,0,rfl⟩
theorem zfd {V : Type*} {f : V → V} {x y : V}
    (h : (graph f).Adj x y) : Join f x y := by
  obtain ⟨_,e|e⟩ :=(SimpleGraph.fromRel_adj _ _ _).1 h
  · exact e ▸ zfT f x
  · exact e ▸ zkm (zfT f y)
theorem zaP {V : Type*} {f : V → V} {x y : V}
    (h : (graph f).Reachable x y) : Join f x y := by
  obtain ⟨w⟩ :=h
  induction w with
  | nil=> exact zfN _ _
  | cons h w ih=> exact zeQ (zfd h) ih
theorem zau {V : Type*} (f : V → V) (x : V) :
    (graph f).Reachable x (f x) := by
  by_cases e : x=f x
  · rw [←e]
  · exact (SimpleGraph.Adj.reachable (by
      exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨e,Or.inl rfl⟩ : (graph f).Adj x (f x)))
theorem zaA {V : Type*} (f : V → V) (x : V) (k : ℕ) :
    (graph f).Reachable x (f^[k] x) := by
  induction k with
  | zero=> rfl
  | succ k ih=>
    rw [Function.iterate_succ_apply']
    exact ih.trans (zau f _)
theorem zec {V : Type*} {f : V → V} {x y : V} (h : Join f x y) :
    (graph f).Reachable x y := by
  obtain ⟨a,b,e⟩ :=h
  exact (zaA f x a).trans (e ▸ (zaA f y b).symm)
theorem zca {V : Type*} (f : V → V) (x y : V) :
    (graph f).Reachable x y↔Join f x y :=
  ⟨zaP,zec⟩
theorem zbF {V : Type*} {f : V → V} {x : V} (h : f x=x) (k : ℕ) :
    f^[k] x=x := by
  induction k with
  | zero=> rfl
  | succ k ih=> rw [Function.iterate_succ_apply',ih,h]
def hits {V : Type*} (f : V → V) (S : Set V) (x : V) : Prop :=
  ∃ k : ℕ,(f^[k]) x∈S
theorem zcW {V : Type*} {f : V → V} {S : Set V}
    (h : Set.MapsTo f S S) {x : V} (hx : x∈S) (k : ℕ) :
    (f^[k]) x∈S := by
  induction k with
  | zero=> exact hx
  | succ k ih=> rw [Function.iterate_succ_apply']; exact h ih
def zar {V : Type*} (f : V → V) (x : V) : Prop :=
  ∃ d : ℕ,0 < d∧(f^[d]) x=x
theorem zeN {V : Type*} [Finite V] (f : V → V) (x : V) :
    ∃ k : ℕ,zar f ((f^[k]) x) := by
  obtain ⟨a,b,hne,he⟩ :=Finite.exists_ne_map_eq_of_infinite (fun k : ℕ=> (f^[k]) x)
  have help (a b : ℕ) (hab : a < b) (e : (f^[a]) x=(f^[b]) x) :
      zar f ((f^[a]) x) := by
    refine ⟨b-a,Nat.sub_pos_of_lt hab, ?_⟩
    rw [← Function.iterate_add_apply,show b-a+a=b by omega]
    exact e.symm
  by_cases hab : a < b
  · exact ⟨a,help a b hab he⟩
  · exact ⟨b,help b a (by omega) he.symm⟩
theorem zbU {V : Type*} {f : V → V} {S : Set V}
    (hS : Set.MapsTo f S S) {x : V} (hp : zar f x) (hh : hits f S x) :
    x∈S := by
  obtain ⟨d,hd,e⟩ :=hp
  obtain ⟨k,hk⟩ :=hh
  have dle : k≤ d*k := by
    exact Nat.le_mul_of_pos_left k hd
  have ha :=zcW hS hk (d*k-k)
  rw [← Function.iterate_add_apply,show d*k-k+k=d*k by omega,Function.iterate_mul] at ha
  rw [zbF e k] at ha
  exact ha
theorem zhi {V : Type*} {f g : V → V} (S : Set V)
    (h : ∀ x∉S,f x=g x) (x : V) :
    hits f S x↔hits g S x := by
  have one {u v : V → V} (h : ∀ x∉S,u x=v x) (k : ℕ) :
      ∀ x,(u^[k]) x∈S → hits v S x := by
    induction k with
    | zero=> intro x hx; exact ⟨0,hx⟩
    | succ k ih=>
      intro x hx
      by_cases hx0 : x∈S
      · exact ⟨0,hx0⟩
      · rw [Function.iterate_succ_apply,h x hx0] at hx
        obtain ⟨t,ht⟩ :=ih (v x) hx
        exact ⟨t+1, by rwa [Function.iterate_succ_apply]⟩
  constructor
  · rintro ⟨k,hk⟩
    exact one h k x hk
  · rintro ⟨k,hk⟩
    exact one (fun i hi=> (h i hi).symm) k x hk
abbrev Basin {V : Type*} (f : V → V) (q x : V) :=hits f {q} x
theorem zbL {V : Type*} {f : V → V} {q x : V} (hq : f q=q) :
    Basin f q x↔(graph f).Reachable x q := by
  constructor
  · rintro ⟨k,e⟩
    have he : (f^[k]) x=q :=e
    exact he ▸ zaA f x k
  · intro h
    obtain ⟨a,b,he⟩ :=zaP h
    rw [zbF hq b] at he
    exact ⟨a,he⟩
theorem zat {V : Type*} {f : V → V} {q x : V} (hq : f q=q)
    (k : ℕ) :
    Basin f q ((f^[k]) x)↔Basin f q x := by
  simp_rw [zbL hq]
  have e :=zaA f x k
  exact ⟨e.trans,e.symm.trans⟩
theorem zdu {V : Type*} {f : V → V} {q x : V}
    (hq : f q=q) (hx : zar f x) :
    Basin f q x↔x=q := by
  constructor
  · intro h
    exact zbU (show Set.MapsTo f {q} {q} from by
      intro y hy
      have e : y=q :=hy
      exact e.symm ▸ hq) hx h
  · rintro rfl
    exact ⟨0,rfl⟩
noncomputable def graft {V : Type*} (f : V → V) (x a t : V) : V → V := by
  classical
  exact fun y=> if y=x then f a else if y=a then f t else if y=t then a else f y
theorem ziO {V : Type*} (f : V → V) (x a t y : V)
    (h : ∀ k,(f^[k]) y≠x∧(f^[k]) y≠a∧(f^[k]) y≠t) (k : ℕ) :
    ((graft f x a t)^[k]) y=(f^[k]) y := by
  classical
  induction k with
  | zero=> rfl
  | succ k ih=>
    obtain ⟨hx,ha,ht⟩ :=h k
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    simp [graft,hx,ha,ht]
theorem zlP {V : Type*} (f : V → V) (q x a t : V)
    (hq : f q=q) (hfx : f x=a) (hx : x≠q) (ha : a≠q)
    (hxb : Basin f q x) (ht : ¬ Basin f q t) :
    Basin (graft f x a t) q (f a) := by
  have hAb : Basin f q a := by
    have h :=(zat hq 1).mpr hxb
    simpa [hfx] using h
  have hKb : Basin f q (f a) := by simpa using (zat hq 1).mpr hAb
  have avoid (k : ℕ) : (f^[k]) (f a)≠x∧(f^[k]) (f a)≠a∧(f^[k]) (f a)≠t := by
    refine ⟨?_,?_,?_⟩
    · intro hk
      have hxper : zar f x := by
        refine ⟨k+2, by omega,?_⟩
        rw [show k+2=k+1+1 by omega,Function.iterate_succ_apply,
          Function.iterate_succ_apply,hfx,hk]
      exact hx ((zdu hq hxper).mp hxb)
    · intro hk
      have haper : zar f a :=⟨k+1, by omega, by rw [Function.iterate_succ_apply,hk]⟩
      exact ha ((zdu hq haper).mp hAb)
    · intro hk
      exact ht (hk ▸ (zat hq k).mpr hKb)
  obtain ⟨k,hk⟩ :=hKb
  exact ⟨k, by rw [ziO f x a t _ avoid]; exact hk⟩
theorem zrL {V : Type*} (f g : V → V) (S D : Set V) (x : V)
    (hD : ∀ y∈D,hits g S y)
    (hstep : ∀ y∉D,hits f S y → f y=g y)
    (h : hits f S x) :
    hits g S x := by
  have hh (k : ℕ) : ∀ y,(f^[k]) y∈S → hits g S y := by
    induction k with
    | zero=> exact fun y hy=> ⟨0,hy⟩
    | succ k ih=>
      intro y hy
      by_cases d : y∈D
      · exact hD y d
      · have he :=hstep y d ⟨k+1,hy⟩
        rw [Function.iterate_succ_apply,he] at hy
        obtain ⟨j,hj⟩ :=ih (g y) hy
        exact ⟨j+1, by rwa [Function.iterate_succ_apply]⟩
  obtain ⟨k,hk⟩ :=h
  exact hh k x hk
theorem zcM {V : Type*} (f : V → V) (q c x a t : V)
    (hq : f q=q) (hfx : f x=a) (hx : x≠q) (ha : a≠q)
    (hxa : x≠a) (hxb : Basin f q x)
    (ht : ¬ Basin f q t) (hc : ¬ Basin f q c)
    (hcover : ∀ y, ¬ Basin f q y → (graph f).Reachable y c) :
    let g :=graft f x a t
    g q=q∧Basin g q x∧ ¬ Basin g q c∧
      ∀ y,(graph g).Reachable y q∨(graph g).Reachable y c := by
  classical
  let g :=graft f x a t
  have hAb : Basin f q a := by
    have h :=(zat hq 1).mpr hxb
    simpa [hfx] using h
  have hqB : Basin f q q :=⟨0,rfl⟩
  have htq : t≠q :=fun e=> ht (e.symm ▸ hqB)
  have hxt : x≠t :=fun e=> ht (e ▸ hxb)
  have hat : a≠t :=fun e=> ht (e ▸ hAb)
  have hgq : g q=q := by simp [g,graft,hx.symm,ha.symm,htq.symm,hq]
  have hgx : g x=f a := by simp [g,graft]
  have hga : g a=f t := by simp [g,graft,hxa.symm]
  have hgt : g t=a := by simp [g,graft,hxt.symm,hat.symm]
  have hxtree : Basin g q x := by
    obtain ⟨k,hk⟩ :=zlP f q x a t hq hfx hx ha hxb ht
    exact ⟨k+1, by rw [Function.iterate_succ_apply,hgx]; exact hk⟩
  have nextB (y : V) (hy : ¬ Basin f q y) : ¬ Basin f q (f y) := by
    intro h
    exact hy ((zat hq 1).mp (by simpa using h))
  let SB : Set V := {y | ¬ Basin f q y∨y=a}
  have sbclose : Set.MapsTo g SB SB := by
    intro y hy
    change (¬ Basin f q y∨y=a) at hy
    change ¬ Basin f q (g y)∨g y=a
    rcases hy with h | rfl
    · by_cases ht' : y=t
      · exact Or.inr (ht' ▸ hgt)
      · have hxy : y≠x :=fun e=> h (e.symm ▸ hxb)
        have hay : y≠a :=fun e=> h (e.symm ▸ hAb)
        left
        simpa [g,graft,hxy,hay,ht'] using nextB y h
    · exact Or.inl (hga.symm ▸ nextB t ht)
  have hctree : ¬ Basin g q c := by
    rintro ⟨k,hk⟩
    have hh : q∈SB :=(show (g^[k]) c=q from hk) ▸ zcW sbclose (Or.inl hc) k
    exact hh.elim (fun hh=> hh hqB) ha.symm
  have g_on_cyclic_edges (y : V) (hy : ¬ Basin f q y) :
      (graph g).Reachable y (f y) := by
    by_cases h : y=t
    · subst y
      have e1 : (graph g).Reachable t a :=hgt ▸ zau g t
      have e2 : (graph g).Reachable a (f t) :=hga ▸ zau g a
      exact e1.trans e2
    · have hxy : y≠x :=fun e=> hy (e.symm ▸ hxb)
      have hay : y≠a :=fun e=> hy (e.symm ▸ hAb)
      have e : g y=f y := by simp [g,graft,hxy,hay,h]
      exact e ▸ zau g y
  have grow (y : V) (hy : ¬ Basin f q y) (k : ℕ) :
      (graph g).Reachable y ((f^[k]) y) := by
    induction k with
    | zero=> exact SimpleGraph.Reachable.refl _
    | succ k ih=>
      rw [Function.iterate_succ_apply']
      exact ih.trans (g_on_cyclic_edges _ (fun he=> hy ((zat hq k).mp he)))
  have bconn (y : V) (hy : ¬ Basin f q y) : (graph g).Reachable y c := by
    obtain ⟨i,j,e⟩ :=zaP (hcover y hy)
    exact (grow y hy i).trans (e.symm ▸ (grow c hc j).symm)
  have haC : (graph g).Reachable a c :=
    (hga ▸ zau g a).trans (bconn (f t) (nextB t ht))
  have hab (y : V) (h : hits f ({q,a} : Set V) y) : Basin f q y := by
    obtain ⟨k,hk⟩ :=h
    apply (zat hq k).mp
    have he : (f^[k]) y=q∨(f^[k]) y=a := by simpa using hk
    exact he.elim (fun e=> e.symm ▸ hqB) (fun e=> e.symm ▸ hAb)
  refine ⟨hgq,hxtree,hctree,?_⟩
  intro y
  by_cases hy : Basin f q y
  · have hm : hits g ({q,a} : Set V) y := by
      apply zrL f g {q,a} {x,a}
      · intro z hz
        have he : z=x∨z=a := by simpa using hz
        rcases he with rfl | rfl
        · obtain ⟨k,hk⟩ :=hxtree
          exact ⟨k,Or.inl hk⟩
        · exact ⟨0, by simp⟩
      · intro z hz he
        have hn : z≠x∧z≠a := by simpa using hz
        have hzt : z≠t :=fun e=> ht (e ▸ hab z he)
        simp [g,graft,hn.1,hn.2,hzt]
      · obtain ⟨k,hk⟩ :=hy
        exact ⟨k,Or.inl hk⟩
    obtain ⟨k,hk⟩ :=hm
    have e : (g^[k]) y=q∨(g^[k]) y=a := by simpa using hk
    rcases e with h | h
    · exact Or.inl (h ▸ zaA g y k)
    · exact Or.inr ((h ▸ zaA g y k).trans haC)
  · exact Or.inr (bconn y hy)
noncomputable def zch {V : Type*} (f : V → V) (R : Set V) (c : V) : V → V := by
  classical
  exact fun y=> if y∈R then c else f y
theorem zaR {V : Type*} {f : V → V} {q y : V} (hq : f q=q) :
    Basin f q (f y)↔Basin f q y := by
  simpa using zat (x:=y) hq 1
theorem zfm {V : Type*} (f : V → V) (R : Set V) (q c v : V)
    (hq : f q=q) (hv : v≠q) (hvB : Basin f q v) (hcB : ¬ Basin f q c)
    (hbranch : ∀ y∈R,f y=v)
    (hcover : ∀ y, ¬ Basin f q y → (graph f).Reachable y c) :
    let g :=zch f R c
    g q=q∧Basin g q v∧ ¬ Basin g q c∧
      ∀ y,(graph g).Reachable y q∨(graph g).Reachable y c := by
  classical
  let g :=zch f R c
  have hqN : q∉R :=fun h=> hv ((hbranch q h).symm.trans hq)
  have hgq : g q=q := by simp [g,zch,hqN,hq]
  have fbranch (y : V) (hy : y∈R) : Basin f q y := by
    exact (zaR hq).mp ((hbranch y hy).symm ▸ hvB)
  have ht (k : ℕ) : (f^[k]) v∉R := by
    intro he
    have hp : zar f v :=⟨k+1, by omega, by rw [Function.iterate_succ_apply']; exact hbranch _ he⟩
    exact hv ((zdu hq hp).mp hvB)
  have hgv : Basin g q v := by
    obtain ⟨k,hk⟩ :=hvB
    have e (j : ℕ) : (g^[j]) v=(f^[j]) v := by
      induction j with
      | zero=> rfl
      | succ j ih=>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
        simp [g,zch,ht j]
    exact ⟨k,e k ▸ hk⟩
  have eB (y : V) (hy : ¬ Basin f q y) : g y=f y := by
    have hR : y∉R :=fun hr=> hy (fbranch y hr)
    simp [g,zch,hR]
  have eI (y : V) (hy : ¬ Basin f q y) (k : ℕ) : (g^[k]) y=(f^[k]) y := by
    induction k with
    | zero=> rfl
    | succ k ih=>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      exact eB _ (fun hb=> hy ((zat hq k).mp hb))
  have hcN : ¬ Basin g q c := by
    rintro ⟨k,hk⟩
    exact hcB ⟨k,(eI c hcB k) ▸ hk⟩
  have gC (y : V) (hy : ¬ Basin f q y) : (graph g).Reachable y c := by
    obtain ⟨i,j,e⟩ :=zaP (hcover y hy)
    apply zec
    exact ⟨i,j,(eI y hy i).trans (e.trans (eI c hcB j).symm)⟩
  refine ⟨hgq,hgv,hcN,?_⟩
  intro y
  by_cases hy : Basin f q y
  · have hm : hits g ({q,c} : Set V) y := by
      apply zrL f g {q,c} R
      · intro z hz
        exact ⟨1,Or.inr (by simp [g,zch,hz])⟩
      · intro z hz _
        simp [g,zch,hz]
      · obtain ⟨k,hk⟩ :=hy
        exact ⟨k,Or.inl hk⟩
    obtain ⟨k,hk⟩ :=hm
    have he : (g^[k]) y=q∨(g^[k]) y=c := by simpa using hk
    rcases he with h | h
    · exact Or.inl (h ▸ zaA g y k)
    · exact Or.inr (Eq.mp (congrArg (fun z=> (graph g).Reachable y z) h) (zaA g y k))
  · exact Or.inr (gC y hy)
def zaK {V : Type*} (e : Equiv.Perm V) (f : V → V) (y : V) : V :=e (f (e.symm y))
theorem zcE {V : Type*} (e : Equiv.Perm V) (f : V → V) (y : V) (k : ℕ) :
    ((zaK e f)^[k]) (e y)=e ((f^[k]) y) := by
  induction k with
  | zero=> rfl
  | succ k ih=>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,zaK,e.symm_apply_apply]
theorem zaV {V : Type*} (e : Equiv.Perm V) (f : V → V) (q y : V) :
    Basin (zaK e f) (e q) (e y)↔Basin f q y := by
  constructor <;> rintro ⟨k,h⟩
  · refine ⟨k,e.injective ?_⟩
    rw [← zcE]
    exact h
  · exact ⟨k, by rw [zcE]; exact congrArg e h⟩
theorem zdU {V : Type*} (e : Equiv.Perm V) (f : V → V) (x y : V) :
    (graph (zaK e f)).Reachable (e x) (e y)↔(graph f).Reachable x y := by
  rw [zca,zca]
  constructor <;> rintro ⟨i,j,h⟩
  · rw [zcE,zcE] at h
    exact ⟨i,j,e.injective h⟩
  · refine ⟨i,j,?_⟩
    rw [zcE,zcE,h]
def Off {V : Type*} (h f : V → V) (q x : V) : Prop :=
  f q=q∧(∀ y,y≠q → f y≠y)∧(∀ y,y≠q → y≠x → f y≠h y)
theorem ziV {V : Type*} (h f : V → V) (q x a b t : V)
    (hOff : Off h f q x)
    (hx : x≠q) (ha : a≠q) (htq : t≠q)
    (hxa : x≠a) (hxt : x≠t) (hat : a≠t)
    (hfx : f x=a) (hxa' : h x=a) (hab' : h a=b)
    (htb : f t≠b) (hta : h t≠a)
    (hxb : Basin f q x) (ht : ¬ Basin f q t) :
    let g :=graft f x a t
    g q=q∧ ∀ y,y≠q → g y≠y∧g y≠h y := by
  classical
  let g :=graft f x a t
  have hAb : Basin f q a := by simpa [hfx] using (zaR hOff.1).mpr hxb
  have hfa : f a≠x := by
    intro e
    have hp : zar f x :=⟨2, by omega, by rw [show 2=1+1 by norm_num,Function.iterate_succ_apply,hfx];simpa using e⟩
    exact hx ((zdu hOff.1 hp).mp hxb)
  have hft : f t≠a := by
    intro e
    exact ht ((zaR hOff.1).mp (e.symm ▸ hAb))
  refine ⟨by simp [g,graft,hx.symm,ha.symm,htq.symm,hOff.1],?_⟩
  intro y hY
  by_cases ex : y=x
  · subst y
    simp [g,graft,hfa,hxa',hOff.2.1 a ha]
  by_cases ea : y=a
  · subst y
    simp [g,graft,hxa.symm,hft,hab',htb]
  by_cases et : y=t
  · subst y
    simp [g,graft,hxt.symm,hat.symm,hat,Ne.symm hta]
  exact ⟨by simpa [g,graft,ex,ea,et] using hOff.2.1 y hY,
    by simpa [g,graft,ex,ea,et] using hOff.2.2 y hY ex⟩
theorem zdS {V : Type*} [DecidableEq V]
    (h f : V → V) (q x a b t : V)
    (hOff : Off h f q x)
    (hqa : q≠a) (hqb : q≠b) (hxq : x≠q)
    (hxa : x≠a) (hxb : x≠b)
    (hfx : f x=a) (hft : f t=b)
    (hxa' : h x=a) (hab' : h a=b)
    (preA : ∀ y,y≠q → h y=a → y=x)
    (preB : ∀ y,y≠q → h y=b → y=a)
    (hxT : Basin f q x) (htT : ¬ Basin f q t) :
    let g :=zaK (Equiv.swap a b) f
    Off h g q b∧g x=b∧g a≠h b := by
  let e :=Equiv.swap a b
  let g :=zaK e f
  have haT : Basin f q a := by simpa [hfx] using (zaR hOff.1).mpr hxT
  have hbT : ¬ Basin f q b := by
    intro H
    exact htT ((zaR hOff.1).mp (hft.symm ▸ H))
  have hab : a≠b :=fun E=> hbT (E ▸ haT)
  have eq : e q=q :=Equiv.swap_apply_of_ne_of_ne hqa hqb
  have ex : e x=x :=Equiv.swap_apply_of_ne_of_ne hxa hxb
  have gq : g q=q := by simp [g,zaK,e,Equiv.swap_apply_of_ne_of_ne,hqa,hqb,hOff.1]
  have gx : g x=b := by simp [g,zaK,e,Equiv.swap_apply_of_ne_of_ne,hxa,hxb,hfx]
  have noBA : f b≠a := by
    intro E
    exact hbT ((zaR hOff.1).mp (E.symm ▸ haT))
  have noBB : f b≠b :=hOff.2.1 b hqb.symm
  have ga : g a=f b := by
    simp [g,zaK,e,Equiv.swap_apply_of_ne_of_ne,noBA,noBB]
  change Off h g q b∧g x=b∧g a≠h b
  refine ⟨⟨gq,?_,?_⟩,gx,?_⟩
  · intro y hy e'
    have hYe : e.symm y≠q := by
      intro he
      have ee :=congrArg e he
      simp [eq] at ee
      exact hy ee
    change e (f (e.symm y))=y at e'
    have he :=congrArg e.symm e'
    rw [e.symm_apply_apply] at he
    exact hOff.2.1 _ hYe he
  · intro y hy hYb
    by_cases e' : y=a
    · subst y
      rw [ga,hab']
      exact noBB
    · by_cases e'' : y=x
      · subst y
        rw [gx,hxa']
        exact hab.symm
      · have hA : h y≠a :=fun H=> e'' (preA y hy H)
        have hB : h y≠b :=fun H=> e' (preB y hy H)
        intro hG
        have he :=congrArg e hG
        simp [g,zaK,e,Equiv.swap_apply_of_ne_of_ne,e',hYb,hA,hB] at he
        exact hOff.2.2 y hy e'' he
  · rw [ga]
    exact hOff.2.2 b hqb.symm hxb.symm
end zaa
namespace zam
variable {V : Type*} [DecidableEq V]
def zaN (a b : V) (f : V → V) (y : V) :=Equiv.swap a b (f (Equiv.swap a b y))
theorem zhA (a b : V) (f : V → V) :
    zaN a b (zaN a b f)=f := by
  funext x
  simp [zaN]
theorem znE (a b : V) (f : V → V) (y : V)
    (hy : y≠a∧y≠b) (hf : f y≠a∧f y≠b) :
    zaN a b f y=f y := by
  simp [zaN,Equiv.swap_apply_of_ne_of_ne,hy.1,hy.2,hf.1,hf.2]
def graft (f : V → V) (i a t : V) (y : V) :=
  if y=i then f a else if y=a then f t else if y=t then a else f y
def zna (f : V → V) (i a t : V) (y : V) :=
  if y=i then a else if y=a then f i else if y=t then f a else f y
theorem znu (f : V → V) (i a t : V)
    (hia : i≠a) (hat : a≠t) (hti : t≠i) (hf : f i=a) :
    zna (graft f i a t) i a t=f := by
  funext x
  by_cases hi : x=i
  · subst x;simp [zna,graft,hf]
  by_cases ha : x=a
  · subst x;simp [zna,graft,hia,hia.symm,hat]
  by_cases ht : x=t
  · subst x;simp [zna,graft,hti,hat,hat.symm,hia.symm]
  simp [zna,graft,hi,ha,ht]
def zaE (L : List (V × V)) : Finset V :=
  match L with
  | [] => ∅
  | (a,b)::ls=> insert a (insert b (zaE ls))
def repair : List (V × V) → V → V → (V → V) → (V → V)
  | [],_,_,f=> f
  | (a,b)::ls,i,t,f=>
    if f i≠a then f
    else if f t≠b then graft f i a t
    else repair ls b a (zaN a b f)
def undo : List (V × V) → V → V → (V → V) → (V → V)
  | [],_,_,f=> f
  | (a,b)::ls,i,t,g=>
    if g t≠a then g
    else if g i≠b then zna g i a t
    else zaN a b (undo ls b a g)
theorem zdp (L : List (V × V)) (i t : V) (f : V → V) (y : V)
    (hy : y≠i∧y≠t∧y∉zaE L) (hf : f y∉zaE L) :
    repair L i t f y=f y := by
  induction L generalizing i t f with
  | nil=> rfl
  | cons pair ls ih=>
    obtain ⟨a,b⟩ :=pair
    have h1 : y≠a∧y≠b∧y∉zaE ls := by simpa [zaE] using hy.2.2
    have h2 : f y≠a∧f y≠b∧f y∉zaE ls := by simpa [zaE] using hf
    by_cases hx : f i≠a
    · simp [repair,hx]
    by_cases ht : f t≠b
    · simp [repair,hx,ht,graft,hy.1,hy.2.1,h1.1]
    have e :=znE a b f y ⟨h1.1,h1.2.1⟩ ⟨h2.1,h2.2.1⟩
    rw [repair,if_neg hx,if_neg ht,
      ih b a (zaN a b f) ⟨h1.2.1,h1.1,h1.2.2⟩ (e.symm ▸ h2.2.2),e]
def Valid : List (V × V) → V → V → (V → V) → Prop
  | [],_,_,_=> True
  | (a,b)::ls,i,t,f=>
    i≠t∧i≠a∧i≠b∧t≠a∧t≠b∧a≠b∧
    i∉zaE ls∧t∉zaE ls∧a∉zaE ls∧b∉zaE ls∧
    f t≠a∧(f i=a → f t≠b → f a≠b)∧
    (f i=a → f t=b → Valid ls b a (zaN a b f))
theorem zpx (L : List (V × V)) (i t : V) (f : V → V) (h : Valid L i t f) :
    undo L i t (repair L i t f)=f := by
  induction L generalizing i t f with
  | nil=> rfl
  | cons pair ls ih=>
    obtain ⟨a,b⟩ :=pair
    obtain ⟨hit,hia,hib,hta,htb,hab,hi,ht,ha,hb,htf,hg,hr⟩ :=h
    by_cases e : f i=a
    · by_cases e' : f t=b
      · let m :=zaN a b f
        have mi : m i=b := by simp [m,zaN,Equiv.swap_apply_of_ne_of_ne,hia,hib,e]
        have mt : m t=a := by simp [m,zaN,Equiv.swap_apply_of_ne_of_ne,hta,htb,e']
        have hmi :=zdp ls b a m i ⟨hib,hia,hi⟩ (mi.symm ▸ hb)
        have hmt :=zdp ls b a m t ⟨htb,hta,ht⟩ (mt.symm ▸ ha)
        rw [repair,if_neg (by simpa using e),if_neg (by simpa using e'),undo]
        change (if repair ls b a m t≠a then _ else _)=_
        rw [hmt,mt,hmi,mi]
        simp only [ne_self_iff_false,if_false]
        rw [ih _ _ _ (hr e e'),zhA]
      · have hti : t≠i :=hit.symm
        have hat : a≠t :=hta.symm
        rw [repair,if_neg (by simpa using e),if_pos e',undo]
        have et : graft f i a t t=a := by simp [graft,hti,hta]
        have ei : graft f i a t i=f a := by simp [graft]
        rw [et,ei]
        simp only [ne_self_iff_false,if_false]
        rw [if_pos (hg e e'),znu f i a t hia hat hti e]
    · rw [repair,if_pos e,undo,if_pos htf]
theorem zgU (L : List (V × V)) (i t : V) :
    Set.InjOn (repair L i t) {f | Valid L i t f} := by
  intro f hf g hg e
  exact (zpx L i t f hf).symm.trans ((congrArg (undo L i t) e).trans (zpx L i t g hg))
end zam
namespace zam
variable {V : Type*} [DecidableEq V]
def zeF (h : V → V) (q v c y : V) : Prop :=
  y≠q∧y≠v∧y≠c∧h y=v
noncomputable def zaL (h f : V → V) (q v c : V) (y : V) : V := by
  classical
  let f' :=zaN v c f
  exact if zeF h q v c y∧f' y=v then c else f' y
noncomputable def zga (h g : V → V) (q v c : V) : V → V := by
  classical
  exact zaN v c (fun y=> if zeF h q v c y∧g y=c then v else g y)
theorem zgT (h f : V → V) (q v c : V)
    (hne : v≠c) (hF : ∀ y,zeF h q v c y → f y≠v) :
    zga h (zaL h f q v c) q v c=f := by
  classical
  unfold zga
  rw [show (fun y=> if zeF h q v c y∧zaL h f q v c y=c then v
    else zaL h f q v c y)=zaN v c f from ?_,zhA]
  funext y
  by_cases hh : zeF h q v c y
  · have hs : Equiv.swap v c y=y :=Equiv.swap_apply_of_ne_of_ne hh.2.1 hh.2.2.1
    have hp : zaN v c f y≠c := by
      intro e
      have ex :=congrArg (Equiv.swap v c) e
      simp [zaN,hs] at ex
      exact hF y hh ex
    by_cases he : zaN v c f y=v
    · simp [zaL,hh,he]
    · simp [zaL,hh,he,hp]
  · simp [zaL,hh]
theorem zfR (h f : V → V) (q v c y : V) :
    ¬ zeF h q v c y → zaL h f q v c y=zaN v c f y := by
  classical
  intro hq
  simp [zaL,hq]
theorem zgM (h f : V → V) (q v c y : V)
    (hY : y≠q∧y≠v∧y≠c)
    (hH : h y≠c)
    (hF : f y≠h y) :
    zaL h f q v c y≠h y := by
  classical
  have hs : Equiv.swap v c y=y :=Equiv.swap_apply_of_ne_of_ne hY.2.1 hY.2.2
  by_cases hV : h y=v
  · have hP : zeF h q v c y :=⟨hY.1,hY.2.1,hY.2.2,hV⟩
    by_cases he : zaN v c f y=v
    · simpa [zaL,hP,he] using hH.symm
    · simpa [zaL,hP,he,hV] using he
  · have hP : ¬ zeF h q v c y :=fun he=> hV he.2.2.2
    rw [zfR h f q v c y hP]
    intro e
    have ex :=congrArg (Equiv.swap v c) e
    simp [zaN,hs,Equiv.swap_apply_of_ne_of_ne,hV,hH] at ex
    exact hF ex
theorem zgY (h f : V → V) (q v c : V)
    (hqv : q≠v) (hqc : q≠c) (hf : ∀ y,y≠q → f y≠y) :
    ∀ y,y≠q → zaL h f q v c y≠y := by
  classical
  intro y hy
  by_cases hP : zeF h q v c y∧zaN v c f y=v
  · simpa [zaL,hP] using hP.1.2.2.1.symm
  · rw [zaL,if_neg hP]
    intro e
    have ex :=congrArg (Equiv.swap v c) e
    simp [zaN] at ex
    apply hf _ _ ex
    intro eq
    have eq' :=congrArg (Equiv.swap v c) eq
    simp [Equiv.swap_apply_of_ne_of_ne,hqv,hqc] at eq'
    exact hy eq'
end zam
namespace zaa
section ChangeRow
variable {V : Type*} [DecidableEq V]
abbrev zaD (h : V → V) :=
  {f : V → V//(graph f).Connected∧ ∀ i,f i≠i∧f i≠h i}
abbrev zcf (h : V → V) (q : V) :=
  {f : V → V//f q=q∧ ∀ i,i≠q → f i≠i∧f i≠h i}
abbrev fill (f : V → V) (q u : V) :=Function.update f q u
def zdh (h : V → V) (q : V) (f : zaD h) : zcf h q :=
  ⟨fill f.1 q q, by
    refine ⟨by simp,fun i hi=> ?_⟩
    simpa [Function.update_of_ne hi] using f.2.2 i⟩
theorem zjM (h : V → V) (q : V) (f : zaD h) :
    fill (zdh h q f).1 q (f.1 q)=f.1 := by
  funext i
  by_cases e : i=q
  · subst i;simp [zdh]
  · simp [zdh,Function.update_of_ne e]
theorem znG (h : V → V) (q : V) (f : zcf h q) (a : V) :
    fill (fill f.1 q a) q q=f.1 := by
  funext i
  by_cases e : i=q
  · subst i;simp [f.2.1]
  · simp [Function.update_of_ne e]
abbrev Lost (h : V → V) (q v c : V) :=
  {p : zcf h q//(graph (fill p.1 q v)).Connected∧ ¬ (graph (fill p.1 q c)).Connected}
abbrev Gained (h : V → V) (q v c : V) :=
  {p : zcf h q//(graph (fill p.1 q c)).Connected∧ ¬ (graph (fill p.1 q v)).Connected}
theorem zlH (h : V → V) (q v : V) (f : zcf h q) :
    ∀ i,i≠q → (fill f.1 q v) i≠i∧(fill f.1 q v) i≠h i := by
  intro i hi
  simpa [Function.update_of_ne hi] using f.2.2 i hi
noncomputable def zdx (h : V → V) (q v : V) (f : zaD h)
    (hf : f.1 q≠v) : zaD (fill h q v) :=
  ⟨f.1,f.2.1,fun i=> by
    by_cases e : i=q
    · subst i; exact ⟨(f.2.2 q).1, by simpa using hf⟩
    · simpa [Function.update_of_ne e] using f.2.2 i⟩
def zbZ (h : V → V) (q v c : V) (p : zcf h q)
    (hcq : c≠q) (hcv : c≠v) (hc : (graph (fill p.1 q c)).Connected) :
    zaD (fill h q v) :=
  ⟨fill p.1 q c,hc,fun i=> by
    by_cases e : i=q
    · subst i;simp [hcq,hcv]
    · simpa [Function.update_of_ne e] using zlH h q c p i e⟩
theorem zdF (h : V → V) (q v : V) :
    Function.Injective (fun p : zcf h q=> fill p.1 q v) := by
  intro p r e
  apply Subtype.ext
  have e' :=congrArg (fun a=> fill a q q) e
  rwa [znG,znG] at e'
theorem zgP [Finite V] (h : V → V) (q v c : V)
    (hqc : h q=c) (hcq : c≠q) (hcv : c≠v)
    (φ : Lost h q v c → Gained h q v c) (hφ : Function.Injective φ) :
    Nat.card (zaD h)≤ Nat.card (zaD (fill h q v)) := by
  classical
  have pos (f : zaD h) (e : f.1 q=v) : (graph (fill (zdh h q f).1 q v)).Connected := by
    rw [← e,zjM]
    exact f.2.1
  let forward (f : zaD h) : zaD (fill h q v) :=
    if hq : f.1 q=v then
      if hc : (graph (fill (zdh h q f).1 q c)).Connected then
        zbZ h q v c (zdh h q f) hcq hcv hc
      else
        let r :=φ ⟨zdh h q f,pos f hq,hc⟩
        zbZ h q v c r.1 hcq hcv r.2.1
    else zdx h q v f hq
  apply Nat.card_le_card_of_injective forward
  intro f g e
  have en :=congrArg Subtype.val e
  by_cases hf : f.1 q=v <;> by_cases hg : g.1 q=v
  · by_cases fc : (graph (fill (zdh h q f).1 q c)).Connected <;>
      by_cases gc : (graph (fill (zdh h q g).1 q c)).Connected
    · have er : zdh h q f=zdh h q g := by
        apply zdF h q c
        simpa [forward,hf,hg,fc,gc,zbZ] using en
      apply Subtype.ext
      rw [← zjM h q f, ← zjM h q g,hf,hg,er]
    · have er : zdh h q f=(φ ⟨zdh h q g,pos g hg,gc⟩).1 := by
        apply zdF h q c
        simpa [forward,hf,hg,fc,gc,zbZ] using en
      exact False.elim ((φ ⟨zdh h q g,pos g hg,gc⟩).2.2 (er ▸ pos f hf))
    · have er : (φ ⟨zdh h q f,pos f hf,fc⟩).1=zdh h q g := by
        apply zdF h q c
        simpa [forward,hf,hg,fc,gc,zbZ] using en
      exact False.elim ((φ ⟨zdh h q f,pos f hf,fc⟩).2.2 (er.symm ▸ pos g hg))
    · have er : (φ ⟨zdh h q f,pos f hf,fc⟩).1=(φ ⟨zdh h q g,pos g hg,gc⟩).1 := by
        apply zdF h q c
        simpa [forward,hf,hg,fc,gc,zbZ] using en
      have ep : zdh h q f=zdh h q g :=congrArg Subtype.val (hφ (Subtype.ext er))
      apply Subtype.ext
      rw [← zjM h q f, ← zjM h q g,hf,hg,ep]
  · have hh : g.1 q≠c :=hqc ▸ (g.2.2 q).2
    apply False.elim ∘ hh
    have eq :=congrFun en q
    by_cases fc : (graph (fill (zdh h q f).1 q c)).Connected <;>
      simpa [forward,hf,hg,fc,zbZ,zdx] using eq.symm
  · have hh : f.1 q≠c :=hqc ▸ (f.2.2 q).2
    apply False.elim ∘ hh
    have eq :=congrFun en q
    by_cases gc : (graph (fill (zdh h q g).1 q c)).Connected <;>
      simpa [forward,hf,hg,gc,zbZ,zdx] using eq
  · exact Subtype.ext (by simpa [forward,hf,hg,zdx] using en)
theorem zhu (p : V → V) (q u : V) (hq : p q=q) {x y : V}
    (h : (graph p).Reachable x y) : (graph (fill p q u)).Reachable x y := by
  apply h.mono
  intro a b hab
  obtain ⟨hne,h'|h'⟩ :=(SimpleGraph.fromRel_adj _ _ _).1 hab
  · have ea : a≠q := by
      intro e
      subst a
      exact hne (hq.symm.trans h')
    exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne,Or.inl (by simpa [Function.update_of_ne ea] using h')⟩
  · have eb : b≠q := by
      intro e
      subst b
      exact hne (h'.symm.trans hq)
    exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne,Or.inr (by simpa [Function.update_of_ne eb] using h')⟩
theorem zhk [Nonempty V] (p : V → V) (q u : V) (hq : p q=q) :
    (graph (fill p q u)).Connected↔
      ∀ x,(graph p).Reachable x q∨(graph p).Reachable x u := by
  let g :=fill p q u
  have had : g q=u := by simp [g]
  constructor
  · intro h
    let C : V → Prop :=fun x=> (graph p).Reachable x q∨(graph p).Reachable x u
    have he (a : V) : C (g a)↔C a := by
      by_cases ea : a=q
      · subst a
        constructor
        · intro _; exact Or.inl (SimpleGraph.Reachable.refl _)
        · intro _;rw [had]; exact Or.inr (SimpleGraph.Reachable.refl _)
      · have hg : g a=p a := by simp [g,Function.update_of_ne ea]
        rw [hg]
        have hp :=zau p a
        exact ⟨fun e=> e.elim (fun j=> Or.inl (hp.trans j)) (fun j=> Or.inr (hp.trans j)),
          fun e=> e.elim (fun j=> Or.inl (hp.symm.trans j)) (fun j=> Or.inr (hp.symm.trans j))⟩
    have hi (x : V) (k : ℕ) : C ((g^[k]) x)↔C x := by
      induction k with
      | zero=> rfl
      | succ k ih=> rw [Function.iterate_succ_apply',he,ih]
    intro x
    obtain ⟨i,j,e⟩ :=zaP (h x q)
    exact (hi x i).mp (e.symm ▸ (hi q j).mpr (Or.inl (SimpleGraph.Reachable.refl _)))
  · intro h
    have e : (graph g).Reachable q u :=had ▸ zau g q
    apply SimpleGraph.Connected.mk
    have toq (x : V) : (graph g).Reachable x q :=
      (h x).elim (zhu p q u hq)
        (fun h' => (zhu p q u hq h').trans e.symm)
    exact fun a b=> (toq a).trans (toq b).symm
theorem zdW [Nonempty V] {h : V → V} {q v c : V} (p : zcf h q) :
    ((graph (fill p.1 q v)).Connected∧ ¬ (graph (fill p.1 q c)).Connected)↔
    Basin p.1 q c∧ ¬ Basin p.1 q v∧
      ∀ y, ¬ Basin p.1 q y → (graph p.1).Reachable y v := by
  rw [zhk _ _ _ p.2.1,zhk _ _ _ p.2.1]
  simp only [zbL p.2.1]
  constructor
  · rintro ⟨hV,hC⟩
    refine ⟨?_,?_,fun y hy=> (hV y).resolve_left hy⟩
    · by_contra hc
      have he :=(hV c).resolve_left hc
      exact hC (fun y=> (hV y).imp_right (fun hy=> hy.trans he.symm))
    · intro hv
      exact hC (fun y=> Or.inl ((hV y).elim id (fun he=> he.trans hv)))
  · rintro ⟨hc,hv,h⟩
    classical
    refine ⟨fun y=> or_iff_not_imp_left.mpr (h y), ?_⟩
    exact fun hC=> hv ((hC v).elim id (fun he=> he.trans hc))
end ChangeRow
end zaa
namespace zaa
open zam
variable {V : Type*} [DecidableEq V] [Nonempty V]
theorem zhH (h : V → V) (q v c : V) (p : Lost h q v c)
    (hqv : q≠v) (hqc : q≠c) (hvc : v≠c)
    (hcv : h c=v∨h c=q)
    (hvA : h v≠v∧h v≠c)
    (hPre : ∀ y,y≠q → y≠v → y≠c → h y≠c) :
    let g :=zaL h p.1.1 q v c
    Off h g q v∧g c≠h v∧Basin g q v∧ ¬ Basin g q c∧
      ∀ y, ¬ Basin g q y → (graph g).Reachable y c := by
  classical
  let f :=p.1.1
  let e :=Equiv.swap v c
  let s :=zaK e f
  let g :=zaL h f q v c
  let R : Set V := {y | zeF h q v c y∧s y=v}
  have sr (y : V) : s y=zaN v c f y := by
    simp [s,zaK,e,zaN]
  have gr : g=zch s R c := by
    funext y
    simp [g,zaL,zch,R,sr]
  have eQ : e q=q :=Equiv.swap_apply_of_ne_of_ne hqv hqc
  have eV : e v=c := by simp [e]
  have eC : e c=v := by simp [e]
  have eqs : s q=q := by
    simp [s,zaK,e,Equiv.swap_apply_of_ne_of_ne,hqv,hqc,f,p.1.2.1]
  obtain ⟨hc,hv,hall⟩ :=(zdW p.1).mp p.2
  have sv : Basin s q v := by
    have E :=(zaV e f q c).mpr hc
    rwa [eQ,eC] at E
  have sc : ¬ Basin s q c := by
    have E :=zaV e f q v
    rw [eQ,eV] at E
    exact fun H=> hv (E.mp H)
  have sCover (y : V) (hy : ¬ Basin s q y) : (graph s).Reachable y c := by
    let z :=e.symm y
    have ez : e z=y :=e.apply_symm_apply y
    have E :=zaV e f q z
    rw [eQ,ez] at E
    have hf : ¬ Basin f q z :=fun h' => hy (E.mpr h')
    have F :=(zdU e f z v).mpr (hall z hf)
    rwa [ez,eV] at F
  have hg :=zfm s R q c v eqs hqv.symm sv sc
    (fun _ he=> he.2) sCover
  change Off h g q v∧g c≠h v∧Basin g q v∧ ¬ Basin g q c∧
    ∀ y, ¬ Basin g q y → (graph g).Reachable y c
  rw [← gr] at hg
  have gc : g c=s c := by
    rw [sr]
    apply zfR
    intro H
    exact H.2.2.1 rfl
  have gcV : g c≠v := by
    rw [gc]
    intro he
    exact sc ((zaR eqs).mp (he.symm ▸ sv))
  have gcQ : g c≠q := by
    rw [gc]
    intro he
    exact sc ((zaR eqs).mp (he.symm ▸ (show Basin s q q from ⟨0,rfl⟩)))
  have gca : g c≠h v := by
    rw [gc]
    intro he
    have he' :=congrArg e.symm he
    have hV : e.symm (h v)=h v := by
      simp [e,Equiv.swap_apply_of_ne_of_ne,hvA.1,hvA.2]
    rw [hV] at he'
    have hcv' : e.symm c=v := by simp [e]
    change e.symm (e (f (e.symm c)))=h v at he'
    rw [e.symm_apply_apply,hcv'] at he'
    exact (p.1.2.2 v hqv.symm).2 he'
  refine ⟨⟨hg.1,zgY h f q v c hqv hqc (fun y hy=> (p.1.2.2 y hy).1),?_⟩,
    gca,hg.2.1,hg.2.2.1,?_⟩
  · intro y hy hyv
    by_cases he : y=c
    · subst y
      exact hcv.elim (fun e' => e'.symm ▸ gcV) (fun e' => e'.symm ▸ gcQ)
    · exact zgM h f q v c y ⟨hy,hyv,he⟩ (hPre y hy hyv he) (p.1.2.2 y hy).2
  · intro y hy
    exact (hg.2.2.2 y).resolve_left (fun he=> hy ((zbL hg.1).mpr he))
end zaa
namespace zaa
open zam
open Function
variable {V : Type*} [DecidableEq V]
def zkT (h : V → V) (q c : V) : List (V × V) → V → V → Prop
  | [],_,_=> False
  | (a,b)::ls,i,t=>
    i≠t∧i≠a∧i≠b∧t≠a∧t≠b∧a≠b∧
    i∉zaE ls∧t∉zaE ls∧a∉zaE ls∧b∉zaE ls∧
    q≠i∧q≠a∧c≠a∧c≠b∧h i=a∧h a=b∧
    (∀ y,y≠q → h y=a → y=i)∧
    (b=q∨(∀ y,y≠q → h y=b → y=a)∧zkT h q c ls b a)
def zcn (f : V → V) (w x t : V) (L : List (V × V)) : Prop :=
  ∃ k,(f^[k]) w=x∧ ∀ j < k,(f^[j]) w≠x∧(f^[j]) w≠t∧(f^[j]) w∉zaE L
theorem zcn.self (f : V → V) (x t : V) (L : List (V × V)) :
    zcn f x x t L :=⟨0,rfl, by omega⟩
theorem zcn.zkr {f : V → V} {w x t a b : V} {L : List (V × V)}
    (h : zcn f w x t ((a,b)::L)) :
    ∃ k,((zaa.graft f x a t)^[k]) w=x := by
  obtain ⟨k,he,hk⟩ :=h
  have path (j : ℕ) (hj : j≤ k) :
      ((zaa.graft f x a t)^[j]) w=(f^[j]) w := by
    induction j with
    | zero=> rfl
    | succ j ih=>
      obtain ⟨hx,ht,ha⟩ :=hk j (by omega)
      have hA : (f^[j]) w≠a := by
        intro e
        exact ha (by simp [zaE,e])
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega)]
      simp [zaa.graft,hx,ht,hA]
  exact ⟨k,(path k le_rfl).trans he⟩
theorem zcn.zmB {f : V → V} {w x t a b : V} {L : List (V × V)}
    (h : zcn f w x t ((a,b)::L)) (hxA : x≠a) (hxB : x≠b)
    (hxL : x∉zaE L) (he : f x=a) :
    zcn (zaK (Equiv.swap a b) f) w b a L := by
  obtain ⟨k,heK,hK⟩ :=h
  let e :=Equiv.swap a b
  have avoidance (j : ℕ) (hj : j≤ k) : (f^[j]) w≠a∧(f^[j]) w≠b := by
    rcases lt_or_eq_of_le hj with hh | rfl
    · have E :=(hK j hh).2.2
      have F : (f^[j]) w≠a∧(f^[j]) w≠b∧(f^[j]) w∉zaE L := by simpa [zaE] using E
      exact ⟨F.1,F.2.1⟩
    · simpa [heK] using And.intro hxA hxB
  have hW : e w=w := by
    have e0 :=avoidance 0 (Nat.zero_le _)
    exact Equiv.swap_apply_of_ne_of_ne e0.1 e0.2
  have old (j : ℕ) (hj : j≤ k) : ((zaK e f)^[j]) w=(f^[j]) w := by
    conv_lhs=> rw [← hW]
    rw [zcE]
    exact Equiv.swap_apply_of_ne_of_ne (avoidance j hj).1 (avoidance j hj).2
  refine ⟨k+1,?_,?_⟩
  · rw [Function.iterate_succ_apply',old k le_rfl,heK]
    simp [zaK,e,Equiv.swap_apply_of_ne_of_ne,hxA,hxB,he]
  · intro j hj
    rw [old j (by omega)]
    rcases lt_or_eq_of_le (show j≤ k by omega) with hl | rfl
    · have E : (f^[j]) w≠a∧(f^[j]) w≠b∧(f^[j]) w∉zaE L :=
        by simpa [zaE] using (hK j hl).2.2
      exact ⟨E.2.1,E.1,E.2.2⟩
    · rw [heK]
      exact ⟨hxB,hxA,hxL⟩
theorem zcO {f : V → V} {w x t q : V} {L : List (V × V)}
    (h : zcn f w x t L) (hq : f q=q) (hx : Basin f q x) :
    Basin f q w := by
  obtain ⟨k,he,_⟩ :=h
  apply (zat hq k).mp
  rwa [he]
theorem zkB (h : V → V) (q c w : V) (L : List (V × V)) (i t : V)
    (f : V → V) (plan : zkT h q c L i t)
    (hoff : Off h f q i) (hmark : f t≠h i)
    (hiT : Basin f q i) (htT : ¬ Basin f q t) (hcT : ¬ Basin f q c)
    (hcover : ∀ y, ¬ Basin f q y → (graph f).Reachable y c)
    (hprot : zcn f w i t L) :
    let g :=repair L i t f
    Valid L i t f∧g q=q∧(∀ y,y≠q → g y≠y∧g y≠h y)∧
      Basin g q w∧ ¬ Basin g q c∧
      ∀ y,(graph g).Reachable y q∨(graph g).Reachable y c := by
  induction L generalizing i t f with
  | nil=> exact False.elim plan
  | cons pair L ih=>
    obtain ⟨a,b⟩ :=pair
    obtain ⟨hit,hia,hib,hta,htb,hab,hi,ht,ha,hb,hqi,hqa,hca,hcb,hia',hab',preA,endPlan⟩ :=plan
    have hMark : f t≠a :=hia' ▸ hmark
    have htq : t≠q :=fun e=> htT (e.symm ▸ (show Basin f q q from ⟨0,rfl⟩))
    have hFa : f a≠b :=hab' ▸ hoff.2.2 a hqa.symm hia.symm
    have validAux (next : f i=a → f t=b → Valid L b a (zaN a b f)) :
        Valid ((a,b)::L) i t f :=
      ⟨hit,hia,hib,hta,htb,hab,hi,ht,ha,hb,hMark,fun _ _=> hFa,next⟩
    change Valid ((a,b)::L) i t f∧
      (repair ((a,b)::L) i t f) q=q∧_∧_∧_∧_
    by_cases H : f i=a
    · by_cases J : f t=b
      · have hbq : b≠q := by
          intro e
          have hz : f t=q :=J.trans e
          exact htT ⟨1,hz⟩
        obtain ⟨preB,pNext⟩ :=endPlan.resolve_left hbq
        let e :=Equiv.swap a b
        let m :=zaK e f
        have ms : m=zaN a b f := by funext y;simp [m,e,zaK,zaN]
        have eq : e q=q :=Equiv.swap_apply_of_ne_of_ne hqa hbq.symm
        have ec : e c=c :=Equiv.swap_apply_of_ne_of_ne hca hcb
        have ea : e a=b :=Equiv.swap_apply_left _ _
        have eb : e b=a :=Equiv.swap_apply_right _ _
        obtain ⟨mh,_,mMark⟩ :=zdS h f q i a b t hoff
          hqa hbq.symm hqi.symm hia hib H J hia' hab' preA preB hiT htT
        have haT : Basin f q a := by simpa [H] using (zaR hoff.1).mpr hiT
        have hbT : ¬ Basin f q b :=fun E=> htT ((zaR hoff.1).mp (J.symm ▸ E))
        have mbT : Basin m q b := by
          have E :=(zaV e f q a).mpr haT
          rwa [eq,ea] at E
        have maT : ¬ Basin m q a := by
          have E :=zaV e f q b
          rw [eq,eb] at E
          exact fun he=> hbT (E.mp he)
        have mcT : ¬ Basin m q c := by
          have E :=zaV e f q c
          rw [eq,ec] at E
          exact fun he=> hcT (E.mp he)
        have mCover (y : V) (hy : ¬ Basin m q y) : (graph m).Reachable y c := by
          let z :=e.symm y
          have ez : e z=y :=e.apply_symm_apply y
          have E :=zaV e f q z
          rw [eq,ez] at E
          have F :=(zdU e f z c).mpr (hcover z (fun he=> hy (E.mpr he)))
          rwa [ez,ec] at F
        have mProt :=zcn.zmB hprot hia hib hi H
        have rr :=ih b a m pNext mh mMark mbT maT mcT mCover mProt
        have hv : Valid ((a,b)::L) i t f :=validAux (fun _ _=> ms ▸ rr.1)
        rw [repair,if_neg (by simpa using H),if_neg (by simpa using J), ← ms]
        exact ⟨hv,rr.2⟩
      · have htA : h t≠a :=fun E=> hit ((preA t htq E).symm)
        have gg :=ziV h f q i a b t hoff hqi.symm hqa.symm htq hia hit hta.symm H hia' hab' J htA hiT htT
        have gm :=zcM f q c i a t hoff.1 H hqi.symm hqa.symm hia hiT htT hcT hcover
        have hv : Valid ((a,b)::L) i t f :=validAux (fun _ he=> False.elim (J he))
        have eG : zam.graft f i a t=zaa.graft f i a t := by
          classical
          funext y
          by_cases h1 : y=i <;> by_cases h2 : y=a <;> by_cases h3 : y=t <;>
            simp [zam.graft,zaa.graft,h1,h2,h3]
        obtain ⟨k,hk⟩ :=zcn.zkr hprot
        have hw : Basin (zaa.graft f i a t) q w := by
          apply (zat gm.1 k).mp
          rw [hk]; exact gm.2.1
        rw [repair,if_neg (by simpa using H),if_pos J,eG]
        exact ⟨hv,gg.1,gg.2,hw,gm.2.2.1,gm.2.2.2⟩
    · rw [repair,if_pos H]
      refine ⟨validAux (fun e _=> False.elim (H e)),hoff.1,?_,
        zcO hprot hoff.1 hiT,hcT,?_⟩
      · intro y hy
        refine ⟨hoff.2.1 y hy,?_⟩
        by_cases e : y=i
        · subst y;rwa [hia']
        · exact hoff.2.2 y hy e
      · intro y
        classical
        by_cases hy : Basin f q y
        · exact Or.inl ((zbL hoff.1).mp hy)
        · exact Or.inr (hcover y hy)
theorem zjt [Finite V] [Nonempty V] (h : V → V) (q v c : V)
    (L : List (V × V)) (plan : zkT h q c L v c)
    (hQc : h q=c) (hqv : q≠v) (hqc : q≠c) (hvc : v≠c)
    (hcv : h c=v∨h c=q)
    (hvA : h v≠v∧h v≠c)
    (hPre : ∀ y,y≠q → y≠v → y≠c → h y≠c) :
    Nat.card (zaD h)≤ Nat.card (zaD (fill h q v)) := by
  classical
  let map (p : Lost h q v c) : V → V :=repair L v c (zaL h p.1.1 q v c)
  have facts (p : Lost h q v c) :
      Valid L v c (zaL h p.1.1 q v c)∧
      (map p) q=q∧(∀ y,y≠q → (map p) y≠y∧(map p) y≠h y)∧
        Basin (map p) q v∧ ¬ Basin (map p) q c∧
      ∀ y,(graph (map p)).Reachable y q∨(graph (map p)).Reachable y c := by
    obtain ⟨ho,hm,hvT,hcT,hcov⟩ :=zhH h q v c p hqv hqc hvc hcv hvA hPre
    exact zkB h q c v L v c _ plan ho hm hvT hcT hcT hcov (zcn.self _ _ _ _)
  let result (p : Lost h q v c) : zcf h q :=⟨map p,(facts p).2.1,(facts p).2.2.1⟩
  let φ (p : Lost h q v c) : Gained h q v c :=⟨result p, by
    apply (zdW (v:=c) (c:=v) (result p)).mpr
    refine ⟨(facts p).2.2.2.1,(facts p).2.2.2.2.1,?_⟩
    intro y hy
    exact ((facts p).2.2.2.2.2 y).resolve_left
      (fun he=> hy ((zbL (facts p).2.1).mpr he))⟩
  apply zgP h q v c hQc hqc.symm hvc.symm φ
  intro p p' e
  have E : map p=map p' :=congrArg (fun a : Gained h q v c=> a.1.1) e
  have E1 : zaL h p.1.1 q v c=zaL h p'.1.1 q v c :=
    zgU L v c (facts p).1 (facts p').1 E
  have E2 :=congrArg (fun y=> zga h y q v c) E1
  have inv (p : Lost h q v c) :
      zga h (zaL h p.1.1 q v c) q v c=p.1.1 := by
    apply zgT h _ q v c hvc
    intro y hy
    have e :=(p.1.2.2 y hy.1).2
    rwa [hy.2.2.2] at e
  rw [inv p,inv p'] at E2
  exact Subtype.ext (Subtype.ext E2)
end zaa
namespace zaa
open zam
variable {V : Type*} [DecidableEq V]
def zcK (v : ℕ → V) (s : ℕ) : ℕ → List (V × V)
  | 0=> []
  | r+1=> (v (s+1),v (s+2)) :: zcK v (s+2) r
theorem zek (v : ℕ → V) (s r : ℕ) (x : V)
    (hx : x∈zaE (zcK v s r)) :
    ∃ j,s < j∧j≤ s+2*r∧v j=x := by
  induction r generalizing s with
  | zero=> simp [zcK,zaE] at hx
  | succ r ih=>
    have h : x=v (s+1)∨x=v (s+2)∨x∈zaE (zcK v (s+2) r) := by
      simpa [zcK,zaE] using hx
    rcases h with e|e|h
    · exact ⟨s+1, by omega, by omega,e.symm⟩
    · exact ⟨s+2, by omega, by omega,e.symm⟩
    · obtain ⟨j,h1,h2,h3⟩ :=ih (s+2) h
      exact ⟨j, by omega, by omega,h3⟩
theorem zpq (h : V → V) (v : ℕ → V) (M : ℕ)
    (vinj : ∀ ⦃i j⦄,i≤ M+1 → j≤ M+1 → v i=v j → i=j)
    (vh : ∀ j < M+1,h (v j)=v (j+1))
    (vp : ∀ j,0 < j → j≤ M+1 → ∀ y,h y=v j → y=v (j-1))
    (s r : ℕ) (hr : 0 < r) (hs : s+2*r=M) (t : V)
    (htSafe : ∀ j,s≤ j → j≤ M → t≠v j) :
    zkT h (v M) (v (M+1)) (zcK v s r) (v s) t := by
  induction r generalizing s t with
  | zero=> omega
  | succ r ih=>
    let a :=v (s+1)
    let b :=v (s+2)
    have slot (i j : ℕ) (hi : i≤ M+1) (hj : j≤ M+1) (hij : i≠j) :
        v i≠v j :=fun e=> hij (vinj hi hj e)
    have nTail (i : ℕ) (hi : i≤ s+2) :
        v i∉zaE (zcK v (s+2) r) := by
      intro e
      obtain ⟨j,hj,hj',he⟩ :=zek v (s+2) r _ e
      exact slot j i (by omega) (by omega) (by omega) he
    have tTail : t∉zaE (zcK v (s+2) r) := by
      intro e
      obtain ⟨j,hj,hj',he⟩ :=zek v (s+2) r _ e
      exact htSafe j (by omega) (by omega) he.symm
    change zkT h (v M) (v (M+1)) ((a,b)::zcK v (s+2) r) (v s) t
    unfold zkT
    refine ⟨(htSafe s le_rfl (by omega)).symm,slot s (s+1) (by omega) (by omega) (by omega),
      slot s (s+2) (by omega) (by omega) (by omega),htSafe (s+1) (by omega) (by omega),
      htSafe (s+2) (by omega) (by omega),slot (s+1) (s+2) (by omega) (by omega) (by omega),
      nTail s (by omega),tTail,nTail (s+1) (by omega),nTail (s+2) le_rfl,
      slot M s (by omega) (by omega) (by omega),slot M (s+1) (by omega) (by omega) (by omega),
      slot (M+1) (s+1) (by omega) (by omega) (by omega),
      slot (M+1) (s+2) (by omega) (by omega) (by omega),
      vh s (by omega),vh (s+1) (by omega),?_,?_⟩
    · intro y _ hy
      simpa using vp (s+1) (by omega) (by omega) y hy
    · by_cases zz : r=0
      · left
        change v (s+2)=v M
        congr 1
        omega
      · right
        refine ⟨?_,ih (s+2) (Nat.pos_of_ne_zero zz) (by omega) a ?_⟩
        · intro y _ hy
          simpa [show s+2-1=s+1 by omega] using vp (s+2) (by omega) (by omega) y hy
        · intro j hj hj'
          exact slot (s+1) j (by omega) (by omega) (by omega)
theorem shorten_even_cycle [Finite V] [Nonempty V] (h : V → V) (v : ℕ → V) (r : ℕ)
    (hr : 0 < r)
    (vinj : ∀ ⦃i j⦄,i≤2*r+1 → j≤2*r+1 → v i=v j → i=j)
    (vh : ∀ j < 2*r+1,h (v j)=v (j+1))
    (vp : ∀ j,0 < j → j≤2*r+1 → ∀ y,h y=v j → y=v (j-1))
    (close : h (v (2*r+1))=v 0) :
    Nat.card (zaD h)≤ Nat.card (zaD (fill h (v (2*r)) (v 0))) := by
  have slot (i j : ℕ) (hi : i≤2*r+1) (hj : j≤2*r+1) (hij : i≠j) :
      v i≠v j :=fun e=> hij (vinj hi hj e)
  have plan :=zpq h v (2*r) vinj vh vp 0 r hr (by omega) (v (2*r+1))
    (fun j _ hj=> slot (2*r+1) j (by omega) (by omega) (by omega))
  apply zjt h (v (2*r)) (v 0) (v (2*r+1)) (zcK v 0 r) plan
    (vh (2*r) (by omega)) (slot (2*r) 0 (by omega) (by omega) (by omega))
    (slot (2*r) (2*r+1) (by omega) (by omega) (by omega))
    (slot 0 (2*r+1) (by omega) (by omega) (by omega)) (Or.inl close)
  · rw [vh 0 (by omega)]
    exact ⟨slot 1 0 (by omega) (by omega) (by omega),
      slot 1 (2*r+1) (by omega) (by omega) (by omega)⟩
  · intro y hy _ _ he
    apply hy
    simpa using vp (2*r+1) (by omega) (by omega) y he
end zaa
namespace zaa
open zam
open Function
variable {V : Type*} [DecidableEq V]
def zcU (h : V → V) (q c z : V) : List (V × V) → V → V → Prop
  | [],i,_=> i=z
  | (a,b)::ls,i,t=>
    i≠t∧i≠a∧i≠b∧t≠a∧t≠b∧a≠b∧
    i∉zaE ls∧t∉zaE ls∧a∉zaE ls∧b∉zaE ls∧
    q≠i∧q≠a∧c≠a∧c≠b∧h i=a∧h a=b∧
    (∀ y,y≠q → h y=a → y=i)∧
    (∀ y,y≠q → h y=b → y=a)∧zcU h q c z ls b a∧
    z≠i∧z≠t∧z≠a∧z≠q
def znF : List (V × V) → V → V → (V → V) → Prop
  | [],_,_,_=> True
  | (a,b)::ls,i,t,f=>
    f i=a∧f t=b∧znF ls b a (zaN a b f)
theorem zlL (h : V → V) (q c w z : V) (L : List (V × V)) (i t : V)
    (f : V → V) (plan : zcU h q c z L i t)
    (hoff : Off h f q i) (hmark : f t≠h i)
    (hiT : Basin f q i) (htT : ¬ Basin f q t) (hcT : ¬ Basin f q c)
    (hcover : ∀ y, ¬ Basin f q y → (graph f).Reachable y c)
    (hprot : zcn f w i t L)
    (hzq : h z=q) :
    let g :=repair L i t f
    Valid L i t f∧g q=q∧(∀ y,y≠q → g y≠y∧(y≠z → g y≠h y))∧
      Basin g q w∧ ¬ Basin g q c∧
      (∀ y,(graph g).Reachable y q∨(graph g).Reachable y c)∧
      (g z=q → znF L i t f) := by
  induction L generalizing i t f with
  | nil=>
    have ez : i=z :=plan
    have :=zcO hprot hoff.1 hiT
    refine ⟨trivial,hoff.1,?_,this,hcT,?_,fun _=> trivial⟩
    · exact fun y hy=> ⟨hoff.2.1 y hy,fun he=> hoff.2.2 y hy (fun E=> he (E.trans ez))⟩
    · intro y
      classical
      by_cases hy : Basin f q y
      · exact Or.inl ((zbL hoff.1).mp hy)
      · exact Or.inr (hcover y hy)
  | cons pair L ih=>
    obtain ⟨a,b⟩ :=pair
    obtain ⟨hit,hia,hib,hta,htb,hab,hi,ht,ha,hb,hqi,hqa,hca,hcb,hia',hab',preA,preB,pNext,zi,zt,za,zq⟩ :=plan
    have hMark : f t≠a :=hia' ▸ hmark
    have htq : t≠q :=fun e=> htT (e.symm ▸ (show Basin f q q from ⟨0,rfl⟩))
    have hFa : f a≠b :=hab' ▸ hoff.2.2 a hqa.symm hia.symm
    have validAux (next : f i=a → f t=b → Valid L b a (zaN a b f)) :
        Valid ((a,b)::L) i t f :=
      ⟨hit,hia,hib,hta,htb,hab,hi,ht,ha,hb,hMark,fun _ _=> hFa,next⟩
    change Valid ((a,b)::L) i t f∧
      (repair ((a,b)::L) i t f) q=q∧_∧_∧_∧_∧_
    by_cases H : f i=a
    · by_cases J : f t=b
      · have hbq : b≠q := by
          intro e
          have hz : f t=q :=J.trans e
          exact htT ⟨1,hz⟩
        let e :=Equiv.swap a b
        let m :=zaK e f
        have ms : m=zaN a b f := by funext y;simp [m,e,zaK,zaN]
        have eq : e q=q :=Equiv.swap_apply_of_ne_of_ne hqa hbq.symm
        have ec : e c=c :=Equiv.swap_apply_of_ne_of_ne hca hcb
        have ea : e a=b :=Equiv.swap_apply_left _ _
        have eb : e b=a :=Equiv.swap_apply_right _ _
        obtain ⟨mh,_,mMark⟩ :=zdS h f q i a b t hoff
          hqa hbq.symm hqi.symm hia hib H J hia' hab' preA preB hiT htT
        have haT : Basin f q a := by simpa [H] using (zaR hoff.1).mpr hiT
        have hbT : ¬ Basin f q b :=fun E=> htT ((zaR hoff.1).mp (J.symm ▸ E))
        have mbT : Basin m q b := by
          have E :=(zaV e f q a).mpr haT
          rwa [eq,ea] at E
        have maT : ¬ Basin m q a := by
          have E :=zaV e f q b
          rw [eq,eb] at E
          exact fun he=> hbT (E.mp he)
        have mcT : ¬ Basin m q c := by
          have E :=zaV e f q c
          rw [eq,ec] at E
          exact fun he=> hcT (E.mp he)
        have mCover (y : V) (hy : ¬ Basin m q y) : (graph m).Reachable y c := by
          let z :=e.symm y
          have ez : e z=y :=e.apply_symm_apply y
          have E :=zaV e f q z
          rw [eq,ez] at E
          have F :=(zdU e f z c).mpr (hcover z (fun he=> hy (E.mpr he)))
          rwa [ez,ec] at F
        have mProt :=zcn.zmB hprot hia hib hi H
        have rr :=ih b a m pNext mh mMark mbT maT mcT mCover mProt
        have hv : Valid ((a,b)::L) i t f :=validAux (fun _ _=> ms ▸ rr.1)
        rw [repair,if_neg (by simpa using H),if_neg (by simpa using J), ← ms]
        refine ⟨hv,rr.2.1,rr.2.2.1,rr.2.2.2.1,rr.2.2.2.2.1,rr.2.2.2.2.2.1,?_⟩
        exact fun D=> ⟨H,J,ms ▸ rr.2.2.2.2.2.2 D⟩
      · have htA : h t≠a :=fun E=> hit ((preA t htq E).symm)
        have gg :=ziV h f q i a b t hoff hqi.symm hqa.symm htq hia hit hta.symm H hia' hab' J htA hiT htT
        have gm :=zcM f q c i a t hoff.1 H hqi.symm hqa.symm hia hiT htT hcT hcover
        have hv : Valid ((a,b)::L) i t f :=validAux (fun _ he=> False.elim (J he))
        have eG : zam.graft f i a t=zaa.graft f i a t := by
          classical
          funext y
          by_cases h1 : y=i <;> by_cases h2 : y=a <;> by_cases h3 : y=t <;>
            simp [zam.graft,zaa.graft,h1,h2,h3]
        obtain ⟨k,hk⟩ :=zcn.zkr hprot
        have hw : Basin (zaa.graft f i a t) q w := by
          apply (zat gm.1 k).mp
          rw [hk]; exact gm.2.1
        rw [repair,if_neg (by simpa using H),if_pos J,eG]
        refine ⟨hv,gg.1,fun y hy=> ⟨(gg.2 y hy).1,fun _=> (gg.2 y hy).2⟩,
          hw,gm.2.2.1,gm.2.2.2,?_⟩
        intro e
        exact False.elim ((gg.2 z zq).2 (e.trans hzq.symm))
    · rw [repair,if_pos H]
      refine ⟨validAux (fun e _=> False.elim (H e)),hoff.1,?_,
        zcO hprot hoff.1 hiT,hcT,?_,?_⟩
      · intro y hy
        refine ⟨hoff.2.1 y hy,fun _=> ?_⟩
        by_cases e : y=i
        · subst y;rwa [hia']
        · exact hoff.2.2 y hy e
      · intro y
        classical
        by_cases hy : Basin f q y
        · exact Or.inl ((zbL hoff.1).mp hy)
        · exact Or.inr (hcover y hy)
      · intro e
        exact False.elim (hoff.2.2 z zq zi (e.trans hzq.symm))
end zaa
namespace zaa
open zam
open Function
variable {V : Type*} [DecidableEq V]
theorem zdj {V : Type*} {f : V → V} {x : V} (h : zar f x) (k : ℕ) :
    zar f ((f^[k]) x) := by
  obtain ⟨d,hd,H⟩ :=h
  exact ⟨d,hd, by rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,H]⟩
theorem zhv {V : Type*} (f : V → V) (q x a t : V)
    (hq : f q=q) (hxa : x≠a) (hx : Basin f q x) (ha : Basin f q a) (ht : ¬ Basin f q t) :
    zar (graft f x a t) a↔zar (graft f x a t) t := by
  classical
  let g :=graft f x a t
  let S : Set V := {z | ¬ Basin f q z∨z=a}
  have htx : t≠x :=fun e=> ht (e.symm ▸ hx)
  have hta : t≠a :=fun e=> ht (e.symm ▸ ha)
  have Hg : g t=a := by simp [g,graft,htx,hta]
  have Ha : g a=f t := by simp [g,graft,hxa.symm]
  have nextB (y : V) (hy : ¬ Basin f q y) : ¬ Basin f q (f y) := by
    intro H
    exact hy ((zat hq 1).mp (by simpa using H))
  have clo : Set.MapsTo g S S := by
    intro y hy
    change (¬ Basin f q y∨y=a) at hy
    change ¬ Basin f q (g y)∨g y=a
    rcases hy with h | rfl
    · by_cases h2 : y=t
      · exact Or.inr (h2 ▸ Hg)
      · have hxy : y≠x :=fun e=> h (e.symm ▸ hx)
        have hay : y≠a :=fun e=> h (e.symm ▸ ha)
        left
        simpa [g,graft,hxy,hay,h2] using nextB y h
    · exact Or.inl (Ha.symm ▸ nextB t ht)
  have pred (y : V) (hy : y∈S) (e : g y=a) : y=t := by
    change (¬ Basin f q y∨y=a) at hy
    rcases hy with H | rfl
    · by_contra h
      have hx' : y≠x :=fun eq=> H (eq.symm ▸ hx)
      have ha' : y≠a :=fun eq=> H (eq.symm ▸ ha)
      have hf : f y=a := by simpa [g,graft,hx',ha',h] using e
      exact nextB y H (hf.symm ▸ ha)
    · exact False.elim (nextB t ht ((Ha.symm.trans e).symm ▸ ha))
  constructor
  · intro HA
    obtain ⟨d,hd,hD⟩ :=HA
    have hIt : (g^[d-1]) a∈S :=zcW clo (Or.inr rfl) _
    have eq : g ((g^[d-1]) a)=a := by
      have Eq :=Function.iterate_succ_apply' g (d-1) a
      rw [show (d-1).succ=d by omega,hD] at Eq
      exact Eq.symm
    exact Eq.mp (congrArg (zar g) (pred _ hIt eq))
      (zdj (f:=g) ⟨d,hd,hD⟩ (d-1))
  · intro Ht
    have H : zar g ((g^[1]) t) :=zdj Ht 1
    simpa [Hg] using H
theorem zfr (L : List (V × V)) (i t a b : V) (f : V → V)
    (hit : i≠t) (hia : i≠a) (hib : i≠b) (hta : t≠a) (htb : t≠b)
    (hi : i∉zaE L) (ht : t∉zaE L) (ha : a∉zaE L) (hb : b∉zaE L)
    (H : f i=a) (J : f t=b) :
    let g :=repair ((a,b)::L) i t f
    g i=b∧g t=a := by
  let m :=zaN a b f
  have mi : m i=b := by simp [m,zaN,Equiv.swap_apply_of_ne_of_ne,hia,hib,H]
  have mt : m t=a := by simp [m,zaN,Equiv.swap_apply_of_ne_of_ne,hta,htb,J]
  rw [repair,if_neg (by simpa using H),if_neg (by simpa using J)]
  exact ⟨(zdp L b a m i ⟨hib,hia,hi⟩ (mi.symm ▸ hb)).trans mi,
    (zdp L b a m t ⟨htb,hta,ht⟩ (mt.symm ▸ ha)).trans mt⟩
theorem zjp (h : V → V) (q c z i t a b : V) (L : List (V × V))
    (f : V → V) (plan : zcU h q c z ((a,b)::L) i t)
    (hq : f q=q) (hiT : Basin f q i) (htT : ¬ Basin f q t) (htf : f t≠a) :
    let g :=repair ((a,b)::L) i t f
    g t≠a∨g i=b∨(zar g a↔zar g t) := by
  obtain ⟨hit,hia,hib,hta,htb,hab,hi,ht,ha,hb,_⟩ :=plan
  by_cases H : f i=a
  · by_cases J : f t=b
    · exact Or.inr (Or.inl (zfr L i t a b f hit hia hib hta htb hi ht ha hb H J).1)
    · have eG : zam.graft f i a t=zaa.graft f i a t := by
        classical
        funext y
        by_cases h1 : y=i <;> by_cases h2 : y=a <;> by_cases h3 : y=t <;>
          simp [zam.graft,zaa.graft,h1,h2,h3]
      have haT : Basin f q a :=H ▸ (zaR hq).mpr hiT
      rw [repair,if_neg (by simpa using H),if_pos J,eG]
      exact Or.inr (Or.inr (zhv f q i a t hq hia hiT haT htT))
  · rw [repair,if_pos H]
    exact Or.inl htf
theorem zeU (h : V → V) (q c z i t a b : V) (L : List (V × V))
    (f : V → V) (plan : zcU h q c z ((a,b)::L) i t)
    (trace : znF ((a,b)::L) i t f) :
    let g :=repair ((a,b)::L) i t f
    g i=b∧g t=a := by
  obtain ⟨hit,hia,hib,hta,htb,hab,hi,ht,ha,hb,_⟩ :=plan
  exact zfr L i t a b f hit hia hib hta htb hi ht ha hb trace.1 trace.2.1
theorem zhI (h : V → V) (q c z i t a b d e : V) (L : List (V × V))
    (f : V → V) (plan : zcU h q c z ((a,b)::(d,e)::L) i t)
    (trace : znF ((a,b)::(d,e)::L) i t f) :
    let g :=repair ((a,b)::(d,e)::L) i t f
    g i=b∧g t=a∧g b=e∧g a=d := by
  have top :=zeU h q c z i t a b ((d,e)::L) f plan trace
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pn,_⟩ :=plan
  have sub :=zeU h q c z b a d e L (zaN a b f) pn trace.2.2
  change repair ((a,b)::(d,e)::L) i t f i=b∧
    repair ((a,b)::(d,e)::L) i t f t=a∧
    repair ((a,b)::(d,e)::L) i t f b=e∧repair ((a,b)::(d,e)::L) i t f a=d
  refine ⟨top.1,top.2,?_⟩
  rw [repair,if_neg (by simpa using trace.1),if_neg (by simpa using trace.2.1)]
  exact sub
end zaa
namespace zaa
open Function
variable {V : Type*}
theorem zdE [Finite V] {f : V → V} {S : Set V}
    (hc : Set.MapsTo f S S) (hi : Set.InjOn f S) (x : S) :
    zar f x := by
  let g : S → S :=hc.restrict
  have hG : Function.Injective g :=fun a b e=>
    Subtype.ext (hi a.2 b.2 (congrArg Subtype.val e))
  obtain ⟨d,hd,e⟩ :=Function.mem_periodicPts.mp (hG.mem_periodicPts x)
  refine ⟨d,hd,?_⟩
  rw [← hc.coe_iterate_restrict x d]
  exact congrArg Subtype.val e.eq
theorem zbP {f g : V → V} {S : Set V}
    (hc : Set.MapsTo f S S) (step : ∀ x∈S,(graph g).Reachable x (f x))
    {x y : V} (hx : x∈S) (hy : y∈S)
    (h : (graph f).Reachable x y) : (graph g).Reachable x y := by
  have I (x : V) (hx : x∈S) (k : ℕ) : (graph g).Reachable x ((f^[k]) x) := by
    induction k with
    | zero=> exact SimpleGraph.Reachable.refl _
    | succ k ih=>
      rw [Function.iterate_succ_apply']
      exact ih.trans (step _ (zcW hc hx k))
  obtain ⟨i,j,e⟩ :=zaP h
  exact (I x hx i).trans (e.symm ▸ (I y hy j).symm)
noncomputable def zbR (f : V → V) (t a : V) (x : V) : V := by
  classical
  exact if x=t then a else if x=a then f t else f x
theorem zfo [Finite V] (f : V → V) (t a : V) (S : Set V)
    (ht : t∈S) (ha : a∉S) (hc : Set.MapsTo f S S) (hi : Set.InjOn f S) :
    let g :=zbR f t a
    Set.MapsTo g (insert a S) (insert a S)∧
    (∀ x∈insert a S,zar g x)∧
    (∀ x∈S, ∀ y∈S,(graph f).Reachable x y → (graph g).Reachable x y) := by
  classical
  let g :=zbR f t a
  have hat : a≠t :=fun e=> ha (e.symm ▸ ht)
  have htA : g t=a := by simp [g,zbR]
  have haT : g a=f t := by simp [g,zbR,hat]
  have oth (x : V) (hx : x∈S) (he : x≠t) : g x=f x := by
    have hh : x≠a :=fun e=> ha (e ▸ hx)
    simp [g,zbR,he,hh]
  have cl : Set.MapsTo g (insert a S) (insert a S) := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · rw [haT]; exact Set.mem_insert_of_mem _ (hc ht)
    · by_cases he : x=t
      · subst x;rw [htA]; exact Set.mem_insert _ _
      · rw [oth x hx he]; exact Set.mem_insert_of_mem _ (hc hx)
  have iG : Set.InjOn g (insert a S) := by
    intro x hx y hy e
    rcases Set.mem_insert_iff.mp hx with ex|hxS
    · subst x
      rcases Set.mem_insert_iff.mp hy with ey|hyS
      · exact ey.symm
      · by_cases he : y=t
        · subst y;rw [haT,htA] at e
          exact False.elim (ha (e ▸ hc ht))
        · rw [haT,oth y hyS he] at e
          exact False.elim (he (hi hyS ht e.symm))
    · rcases Set.mem_insert_iff.mp hy with ey|hyS
      · subst y
        by_cases he : x=t
        · subst x;rw [haT,htA] at e
          exact False.elim (ha (e.symm ▸ hc ht))
        · rw [haT,oth x hxS he] at e
          exact False.elim (he (hi hxS ht e))
      · by_cases he : x=t <;> by_cases hy' : y=t
        · exact he.trans hy'.symm
        · subst x;rw [htA,oth y hyS hy'] at e
          exact False.elim (ha (e.symm ▸ hc hyS))
        · subst y;rw [htA,oth x hxS he] at e
          exact False.elim (ha (e ▸ hc hxS))
        · rw [oth x hxS he,oth y hyS hy'] at e
          exact hi hxS hyS e
  refine ⟨cl,fun x hx=> zdE cl iG ⟨x,hx⟩,?_⟩
  intro x hx y hy he
  apply zbP hc _ hx hy he
  intro z hz
  by_cases e : z=t
  · subst z
    exact (htA ▸ zau g t).trans (haT ▸ zau g a)
  · exact oth z hz e ▸ zau g z
noncomputable def zaW (f : V → V) (w c : V) (x : V) : V := by
  classical
  exact if x=w then f c else f x
theorem zil [Finite V] (f : V → V) (w c : V) (S : Set V)
    (hw : w∈S) (hC : c∈S) (hwc : w≠c) (hfc : f c≠c) (hW : f w=c)
    (hc : Set.MapsTo f S S) (hi : Set.InjOn f S) :
    let g :=zaW f w c
    Set.MapsTo g (S \ {c}) (S \ {c})∧
    (∀ x∈S \ {c},zar g x)∧
    ¬ zar g c∧
    (∀ x∈S, ∀ y∈S,(graph f).Reachable x y → (graph g).Reachable x y) := by
  classical
  let g :=zaW f w c
  have hgw : g w=f c := by simp [g,zaW]
  have hgc : g c=f c := by simp [g,zaW,hwc.symm]
  have oth (x : V) (h : x≠w) : g x=f x := by simp [g,zaW,h]
  have cl : Set.MapsTo g (S \ {c}) (S \ {c}) := by
    intro x hx
    by_cases he : x=w
    · subst x
      rw [hgw]
      exact ⟨hc hC,hfc⟩
    · rw [oth x he]
      exact ⟨hc hx.1,fun e=> he (hi hx.1 hw (e.trans hW.symm))⟩
  have iG : Set.InjOn g (S \ {c}) := by
    intro x hx y hy e
    by_cases ex : x=w <;> by_cases ey : y=w
    · exact ex.trans ey.symm
    · subst x
      rw [hgw,oth y ey] at e
      exact False.elim (hy.2 (hi hy.1 hC e.symm))
    · subst y
      rw [hgw,oth x ex] at e
      exact False.elim (hx.2 (hi hx.1 hC e))
    · rw [oth x ex,oth y ey] at e
      exact hi hx.1 hy.1 e
  refine ⟨cl,fun x hx=> zdE cl iG ⟨x,hx⟩,?_,?_⟩
  · intro hp
    have hc' : c∈S \ {c} :=zbU cl hp ⟨1, by rw [Function.iterate_one,hgc]; exact ⟨hc hC,hfc⟩⟩
    exact hc'.2 rfl
  · intro x hx y hy he
    apply zbP hc _ hx hy he
    intro z hz
    by_cases e : z=w
    · subst z
      rw [hW]
      exact (hgw ▸ zau g w).trans (hgc ▸ zau g c).symm
    · exact oth z e ▸ zau g z
end zaa
namespace zaa
open Function
variable {V : Type*}
theorem zax {f : V → V} {x : V} :
    zar f x↔x∈periodicPts f := by
  rw [mem_periodicPts]
  rfl
theorem zlU (f : V → V) (a : V) (ha : zar f a) :
    ∃! w,zar f w∧f w=a := by
  have hf :=bijOn_periodicPts f
  obtain ⟨w,hw,he⟩ :=hf.surjOn (zax.mp ha)
  exact ⟨w,⟨zax.mpr hw,he⟩,fun w' hw' =>
    hf.injOn (zax.mp hw'.1) hw (hw'.2.trans he.symm)⟩
theorem zhN [Finite V] (f : V → V) (q c : V)
    (hq : f q=q) (hc : ¬ Basin f q c) :
    ∃ w,zar f w∧ ¬ Basin f q w := by
  obtain ⟨k,hk⟩ :=zeN f c
  exact ⟨(f^[k]) c,hk,fun e=> hc ((zat hq k).mp e)⟩
theorem zaF {f : V → V} {q y : V} (hq : f q=q) :
    Basin f q (f y)↔Basin f q y := by
  simpa using zat (x:=y) hq 1
theorem zen {f g : V → V} {q : V} (hq : f q=q)
    (same : ∀ x,Basin f q x → g x=f x)
    (off : ∀ x, ¬ Basin f q x → ¬ Basin f q (g x)) :
    ∀ x,Basin g q x↔Basin f q x := by
  intro x
  by_cases hx : Basin f q x
  · have along (k : ℕ) : (g^[k]) x=(f^[k]) x := by
      induction k with
      | zero=> rfl
      | succ k ih=>
        rw [iterate_succ_apply',iterate_succ_apply',ih,
          same _ ((zat hq k).mpr hx)]
    refine ⟨fun _=> hx,?_⟩
    rintro ⟨k,hk⟩
    exact ⟨k,(along k).trans hk⟩
  · have stay (k : ℕ) : ¬ Basin f q ((g^[k]) x) := by
      induction k with
      | zero=> exact hx
      | succ k ih=>
        rw [iterate_succ_apply']
        exact off _ ih
    refine ⟨?_,fun h=> False.elim (hx h)⟩
    rintro ⟨k,hk⟩
    exact False.elim (stay k (hk.symm ▸ (show Basin f q q from ⟨0,rfl⟩)))
theorem zov [Finite V] (f : V → V) (q w c a : V)
    (hq : f q=q) (hc : ¬ Basin f q c) (hw : zar f w) (hwp : f w=c)
    (hcP : zar f c) (hca : f c=a) (hca' : a≠c) :
    let g :=zaW f w c
    (∀ x,Basin g q x↔Basin f q x)∧zar g w∧
    zar g a∧ ¬ zar g c∧g w=a∧
    (∀ x,(graph f).Reachable x c → (graph g).Reachable x c) := by
  classical
  let g :=zaW f w c
  have hwc : w≠c :=fun e=> hca' (hca.symm.trans (e ▸ hwp))
  have H : g w=a := by simp [g,zaW,hca]
  have Hc : g c=a := by simp [g,zaW,hwc.symm,hca]
  have hwB : ¬ Basin f q w :=fun b=> hc ((zaF hq).mpr b |> fun hh=> hwp ▸ hh)
  have haB : ¬ Basin f q a :=fun b=> hc ((zaF hq).mp (hca.symm ▸ b))
  let S := {x | zar f x}
  have cl : Set.MapsTo f S S :=fun _ hx=> zax.mpr
    ((bijOn_periodicPts f).mapsTo (zax.mp hx))
  have hi : Set.InjOn f S :=fun _ hx _ hy e=> (bijOn_periodicPts f).injOn
    (zax.mp hx) (zax.mp hy) e
  have props :=zil f w c S hw hcP hwc (hca ▸ hca') hwp cl hi
  have ga :=props.2.1 a ⟨hca ▸ cl hcP,hca'⟩
  have side : ∀ x,(graph g).Reachable x (f x) := by
    intro x
    by_cases e : x=w
    · subst x
      rw [hwp]
      exact (H ▸ zau g w).trans (Hc ▸ zau g c).symm
    · have eq : g x=f x := by simp [g,zaW,e]
      exact eq ▸ zau g x
  have bg :=zen (g:=g) hq
    (fun x hx=> by
      have e : x≠w :=fun E=> hwB (E ▸ hx)
      simp [g,zaW,e])
    (fun x hx=> by
      by_cases e : x=w
      · subst x;rwa [H]
      · have eq : g x=f x := by simp [g,zaW,e]
        rw [eq]; exact fun hh=> hx ((zaF hq).mp hh))
  refine ⟨bg,props.2.1 w ⟨hw,hwc⟩,ga,props.2.2.1,H,?_⟩
  exact fun x hx=> zbP (S:=Set.univ)
    (fun _ _=> Set.mem_univ _) (fun y _=> side y) (Set.mem_univ x) (Set.mem_univ c) hx
theorem zgo {f : V → V} {a w : V}
    (hp : zar f w) (hr : (graph f).Reachable a w) : hits f {w} a := by
  obtain ⟨k,l,e⟩ :=zaP hr
  obtain ⟨d,hd,he⟩ :=hp
  have hpos : l≤ d*l :=Nat.le_mul_of_pos_left _ hd
  refine ⟨d*l-l+k,?_⟩
  change (f^[d*l-l+k]) a=w
  rw [iterate_add_apply,e,← iterate_add_apply,show d*l-l+l=d*l by omega,
    iterate_mul,zbF he]
theorem znN [Finite V] (f : V → V) (q w a : V)
    (hq : f q=q) (ha : ¬ Basin f q a) (hw : ¬ Basin f q w)
    (hwP : zar f w) (haP : ¬ zar f a)
    (reach : (graph f).Reachable a w) :
    let g :=zbR f w a
    (∀ x,Basin g q x↔Basin f q x)∧zar g w∧zar g a∧
    g w=a∧g a=f w∧
    (∀ c x,(graph f).Reachable x c → (graph g).Reachable x c) := by
  classical
  let g :=zbR f w a
  let S := {x | zar f x}
  have hwa : w≠a :=fun e=> haP (e ▸ hwP)
  have H : g w=a := by simp [g,zbR]
  have Ha : g a=f w := by simp [g,zbR,hwa.symm]
  have cl : Set.MapsTo f S S :=fun _ hx=> zax.mpr
    ((bijOn_periodicPts f).mapsTo (zax.mp hx))
  have hi : Set.InjOn f S :=fun _ hx _ hy e=> (bijOn_periodicPts f).injOn
    (zax.mp hx) (zax.mp hy) e
  obtain ⟨clg,hP,rel⟩ :=zfo f w a S hwP haP cl hi
  have other (x : V) (e : x≠w) (e' : x≠a) : g x=f x := by simp [g,zbR,e,e']
  have bg :=zen (g:=g) hq
    (fun x hx=> other x (fun e=> hw (e ▸ hx)) (fun e=> ha (e ▸ hx)))
    (fun x hx=> by
      by_cases e : x=w
      · subst x;rwa [H]
      · by_cases E : x=a
        · subst x;rw [Ha]; exact fun hh=> hw ((zaF hq).mp hh)
        · rw [other x e E]; exact fun hh=> hx ((zaF hq).mp hh))
  have fst : (graph g).Reachable (f a) w := by
    have oldReach : (graph f).Reachable (f a) w :=(zau f a).symm.trans reach
    obtain ⟨k,hk⟩ :=zgo hwP oldReach
    have agree : ∀ x∉({w,a} : Set V),f x=g x := by
      intro x hx
      exact (other x (fun e=> hx (Or.inl e)) (fun e=> hx (Or.inr e))).symm
    have hhit :=(zhi ({w,a} : Set V) agree (f a)).mp ⟨k,Or.inl hk⟩
    obtain ⟨i,hi⟩ :=hhit
    rcases (show (g^[i]) (f a)=w∨(g^[i]) (f a)=a from hi) with e|e
    · exact e ▸ zaA g (f a) i
    · exact (e ▸ zaA g (f a) i).trans (H ▸ zau g w).symm
  have side : ∀ x,(graph g).Reachable x (f x) := by
    intro x
    by_cases e : x=w
    · subst x
      exact (H ▸ zau g w).trans (Ha ▸ zau g a)
    · by_cases E : x=a
      · subst x
        exact (H ▸ zau g w).symm.trans fst.symm
      · exact other x e E ▸ zau g x
  refine ⟨bg,hP w (Set.mem_insert_of_mem _ hwP),hP a (Set.mem_insert _ _),H,Ha,?_⟩
  exact fun c x hx=> zbP (S:=Set.univ)
    (fun _ _=> Set.mem_univ _) (fun y _=> side y) (Set.mem_univ x) (Set.mem_univ c) hx
end zaa
namespace zaa
open Function
variable {V : Type*}
theorem zgW {f g : V → V} {q : V} {S : Set V}
    (hq : f q=q) (hGq : g q=q) (hS : ∀ x∈S,Basin f q x∧Basin g q x)
    (same : ∀ x∉S,g x=f x) :
    (∀ x,Basin g q x↔Basin f q x)∧
      (∀ x y, ¬ Basin f q x → ¬ Basin f q y → 
        (graph f).Reachable x y → (graph g).Reachable x y) := by
  have convert (u v : V → V) (hu : u q=q) (hVq : v q=q)
      (su : ∀ x∈S,Basin u q x) (sv : ∀ x∈S,Basin v q x)
      (agree : ∀ x∉S,u x=v x) (x : V) (b : Basin u q x) :
      Basin v q x := by
    have agree' (z : V) (hz : z∉insert q S) : u z=v z :=
      agree z (fun he=> hz (Set.mem_insert_of_mem _ he))
    have ht : hits u (insert q S) x := by
      obtain ⟨k,hk⟩ :=b
      exact ⟨k,hk.symm ▸ Set.mem_insert _ _⟩
    obtain ⟨k,hk⟩ :=(zhi (insert q S) agree' x).mp ht
    apply (zat hVq k).mp
    rcases Set.mem_insert_iff.mp hk with h|h
    · exact ⟨0,h⟩
    · exact sv _ h
  refine ⟨fun x=> ⟨convert g f hGq hq (fun j hj=> (hS j hj).2)
      (fun j hj=> (hS j hj).1) same x,
      convert f g hq hGq (fun j hj=> (hS j hj).1)
      (fun j hj=> (hS j hj).2) (fun j hj=> (same j hj).symm) x⟩,?_⟩
  let C := {x : V | ¬ Basin f q x}
  have cl : Set.MapsTo f C C := by
    intro x hx he
    exact hx ((zat hq 1).mp (by simpa using he))
  have step (x : V) (hx : x∈C) : (graph g).Reachable x (f x) :=
    (same x (fun e=> hx (hS x e).1)) ▸ zau g x
  exact fun x y hx hy hr=> zbP cl step hx hy hr
theorem zky {f g : V → V} {S : Set V}
    (hf : Set.MapsTo f S S) (e : ∀ x∈S,g x=f x) (x : V) (hx : x∈S) :
    zar g x↔zar f x := by
  have along (k : ℕ) : (g^[k]) x=(f^[k]) x := by
    induction k with
    | zero=> rfl
    | succ k ih=>
      rw [iterate_succ_apply',iterate_succ_apply',ih,e _ (zcW hf hx k)]
  constructor <;> rintro ⟨d,hd,he⟩
  · exact ⟨d,hd,(along d).symm.trans he⟩
  · exact ⟨d,hd,(along d).trans he⟩
noncomputable def zdt (f : V → V) (q v b z : V) (mode : Fin 3) (x : V) : V := by
  classical
  exact if x=v then q else if x=b then (if mode=1 then q else v)
    else if x=z then (if mode=2 then b else v) else f x
theorem ziX (f h : V → V) (q v b z : V) (mode : Fin 3)
    (hq : f q=q) (qv : q≠v) (qb : q≠b) (qz : q≠z)
    (vb : v≠b) (vz : v≠z) (bz : b≠z)
    (hv : Basin f q v) (hb : Basin f q b) (hz : Basin f q z)
    (fo : ∀ x≠q,x≠z → f x≠x∧f x≠h x)
    (hV : h v≠q) (hB : h b≠q∧h b≠v) (hZ : h z≠v∧h z≠b) :
    let g :=zdt f q v b z mode
    g q=q∧g v=q∧g b=(if mode=1 then q else v)∧g z=(if mode=2 then b else v)∧
    (∀ x≠q,g x≠x∧g x≠h x)∧
    (∀ x,Basin g q x↔Basin f q x)∧
    (∀ x y, ¬ Basin f q x → ¬ Basin f q y → 
      (graph f).Reachable x y → (graph g).Reachable x y) := by
  classical
  let g :=zdt f q v b z mode
  have Hq : g q=q := by simp [g,zdt,qv,qb,qz,hq]
  have Hv : g v=q := by simp [g,zdt]
  have Hb : g b=(if mode=1 then q else v) := by simp [g,zdt,vb.symm]
  have Hz : g z=(if mode=2 then b else v) := by simp [g,zdt,vz.symm,bz.symm]
  have hvg : Basin g q v :=⟨1, by simpa using Hv⟩
  have hbG : Basin g q b := by
    apply (zat Hq (x:=b) 1).mp
    rw [iterate_one,Hb]
    split
    · exact ⟨0,rfl⟩
    · exact hvg
  have hzG : Basin g q z := by
    apply (zat Hq (x:=z) 1).mp
    rw [iterate_one,Hz]
    split
    · exact hbG
    · exact hvg
  let S := {x : V | x=v∨x=b∨x=z}
  have hs (x : V) (hx : x∈S) : Basin f q x∧Basin g q x := by
    rcases (show x=v∨x=b∨x=z from hx) with rfl|rfl|rfl
    · exact ⟨hv,hvg⟩
    · exact ⟨hb,hbG⟩
    · exact ⟨hz,hzG⟩
  have same (x : V) (hx : x∉S) : g x=f x := by
    have h : ¬ (x=v∨x=b∨x=z) :=hx
    simp only [not_or] at h
    simp [g,zdt,h.1,h.2.1,h.2.2]
  have law (x : V) (hx : x≠q) : g x≠x∧g x≠h x := by
    by_cases e : x=v
    · subst x;simp [Hv,qv,hV.symm]
    · by_cases e' : x=b
      · subst x;rw [Hb];split <;> simp [qb,vb,hB.1.symm,hB.2.symm]
      · by_cases e'' : x=z
        · subst x;rw [Hz];split <;> simp [bz,vz,hZ.1.symm,hZ.2.symm]
        · rw [same x (by simpa [S,e,e',e''])]; exact fo x hx e''
  exact ⟨Hq,Hv,Hb,Hz,law,zgW hq Hq hs same⟩
end zaa
namespace zaa
open Function
variable {V : Type*}
structure zdI (f k : V → V) (q c a d : V) (m : Fin 3) : Prop where
  sameBasin : ∀ x,Basin k q x↔Basin f q x
  toC : ∀ x,(graph f).Reachable x c → (graph k).Reachable x c
  marker : k c=a
  aPeriodic : zar k a
  cBranch : ¬ zar k c
  edit :
    (m=0∧k=f)∨
    (m=1∧ ∃ w, ¬ Basin f q w∧zar k w∧k w=a∧f w=c∧
      ∀ x≠w,k x=f x)∨
    (m=2∧ ∃ w, ¬ Basin f q w∧zar k w∧k w=a∧f w=k a∧f a=d∧zar f w∧ ¬ zar f a∧
      ∀ x≠w,x≠a → k x=f x)
theorem zke [Finite V] (f : V → V) (q c a d : V)
    (hq : f q=q) (hc : ¬ Basin f q c) (ca : f c=a) (ad : f a=d)
    (ac : a≠c) (dc : d≠c)
    (cover : ∀ x, ¬ Basin f q x → (graph f).Reachable x c) :
    ∃ k m,zdI f k q c a d m := by
  classical
  have hAa : ¬ Basin f q a :=fun h=> hc ((zaF hq).mp (ca.symm ▸ h))
  by_cases ha : zar f a
  · by_cases hcP : zar f c
    · obtain ⟨w,⟨hw,hW⟩,_⟩ :=zlU f c hcP
      have hwB : ¬ Basin f q w :=fun h=> hc (hW ▸ (zaF hq).mpr h)
      have hwc : w≠c :=fun e=> ac (ca.symm.trans (e ▸ hW))
      let k :=zaW f w c
      have props :=zov f q w c a hq hc hw hW hcP ca ac
      refine ⟨k,1,⟨props.1,props.2.2.2.2.2,?_,props.2.2.1,props.2.2.2.1,?_⟩⟩
      · simp [k,zaW,hwc.symm,ca]
      · exact Or.inr (Or.inl ⟨rfl,w,hwB,props.2.1,props.2.2.2.2.1,hW,
          fun x hx=> by simp [k,zaW,hx]⟩)
    · exact ⟨f,0,⟨fun _=> Iff.rfl,fun _ h=> h,ca,ha,hcP,Or.inl ⟨rfl,rfl⟩⟩⟩
  · have hcP : ¬ zar f c :=fun h=> ha (by simpa [ca] using zdj h 1)
    obtain ⟨w,hwP,hwB⟩ :=zhN f q c hq hc
    let k :=zbR f w a
    have reach :=(cover a hAa).trans (cover w hwB).symm
    have ps :=znN f q w a hq hAa hwB hwP ha reach
    have wc : w≠c :=fun E=> hcP (E ▸ hwP)
    have cw : k c=a := by simp [k,zbR,wc.symm,ac.symm,ca]
    have cmp : ¬ zar k c := by
      have clF : Set.MapsTo f {x | zar f x} {x | zar f x} :=
        fun _ hx=> zax.mpr ((bijOn_periodicPts f).mapsTo (zax.mp hx))
      have injF : Set.InjOn f {x | zar f x} :=fun _ hx _ hy e=>
        (bijOn_periodicPts f).injOn (zax.mp hx) (zax.mp hy) e
      have clK : Set.MapsTo k (insert a {x | zar f x}) (insert a {x | zar f x}) :=
        (zfo f w a _ hwP ha clF injF).1
      intro hp
      have R :=zbU clK hp ⟨1, by rw [iterate_one,cw]; exact Set.mem_insert _ _⟩
      exact (Set.mem_insert_iff.mp R).elim ac.symm hcP
    refine ⟨k,2,⟨ps.1,ps.2.2.2.2.2 c,cw,ps.2.2.1,cmp,?_⟩⟩
    exact Or.inr (Or.inr ⟨rfl,w,hwB,ps.2.1,ps.2.2.2.1,ps.2.2.2.2.1.symm,ad,hwP,ha,
      fun x hw' ha' => by simp [k,zbR,hw',ha']⟩)
theorem zdI.zsG {f k : V → V} {q c a d : V} {m : Fin 3}
    (D : zdI f k q c a d m) (hq : f q=q)
    (hc : ¬ Basin f q c) (ca : f c=a) (x : V) (hx : Basin f q x) : k x=f x := by
  rcases D.edit with ⟨_,rfl⟩|⟨_,w,hw,_,_,_,hm⟩|⟨_,w,hw,_,_,_,_,_,_,hm⟩
  · rfl
  · exact hm x (fun E=> hw (E ▸ hx))
  · exact hm x (fun E=> hw (E ▸ hx))
      (fun E=> hc ((zaF hq).mp (ca.symm ▸ (E ▸ hx))))
theorem zdI.legal {f k h : V → V} {q v b z c a d : V} {m : Fin 3}
    (D : zdI f k q c a d m)
    (hq : f q=q) (hc : ¬ Basin f q c) (ca : f c=a) (ad : f a=d)
    (dc : d≠c) (hv : Basin f q v) (hb : Basin f q b) (ha : h a=b)
    (forb : ∀ x,h x=a → x=v)
    (law : ∀ x≠q,x≠z → f x≠x∧f x≠h x) :
    ∀ x≠q,x≠z → k x≠x∧k x≠h x := by
  intro x hx hz
  rcases D.edit with ⟨_,rfl⟩|⟨_,w,hw,_,kw,fw,hm⟩|⟨_,w,hw,hPw,kw,fw,_,wPerF,notAPerF,hm⟩
  · exact law x hx hz
  · by_cases E : x=w
    · subst x
      rw [kw]
      exact ⟨fun e=> dc (ad.symm.trans (e ▸ fw)),
        fun e=> hw ((forb w e.symm).symm ▸ hv)⟩
    · rw [hm x E]; exact law x hx hz
  · have offA : ¬ Basin f q a :=fun H=> hc ((zaF hq).mp (ca.symm ▸ H))
    by_cases E : x=w
    · subst x
      rw [kw]
      refine ⟨?_,fun e=> hw ((forb w e.symm).symm ▸ hv)⟩
      intro e
      exact notAPerF (e.symm ▸ wPerF)
    · by_cases A : x=a
      · subst x
        rw [← fw,ha]
        refine ⟨?_,fun e=> hw ((zaF hq).mp (e.symm ▸ hb))⟩
        intro e
        exact notAPerF (by simpa [e] using zdj wPerF 1)
      · rw [hm x E A]; exact law x hx hz
end zaa
namespace zaa
open Function
variable {V : Type*}
structure zfX (f g : V → V) (q v b z c a d e : V) (m : Fin 3) : Prop where
  treeSource : f v=b∧f b=e∧f z=q
  treeImage : g v=q∧g b=(if m=1 then q else v)∧g z=(if m=2 then b else v)
  recover :
    (m=0∧ ∀ x≠v,x≠b → x≠z → g x=f x)∨
    (m=1∧ ∃ w,zar g w∧g w=a∧f w=c∧
      ∀ x≠v,x≠b → x≠z → x≠w → g x=f x)∨
    (m=2∧ ∃ w,zar g w∧g w=a∧f w=g a∧f a=d∧
      ∀ x≠v,x≠b → x≠z → x≠w → x≠a → g x=f x)
theorem ziu {f f' g : V → V} {q v b z c a d e : V} {m m' : Fin 3}
    (D : zfX f g q v b z c a d e m) (D' : zfX f' g q v b z c a d e m')
    (qv : q≠v) (bv : b≠v) : f=f' := by
  have hm : m=m' := by
    have h1 :=D.treeImage.2.1.symm.trans D'.treeImage.2.1
    have h2 :=D.treeImage.2.2.symm.trans D'.treeImage.2.2
    fin_cases m <;> fin_cases m' <;> simp_all
  subst m'
  have unique (x y : V) (hp : zar g x) (hp' : zar g y) (hx : g x=a) (hy : g y=a) : x=y := by
    exact (bijOn_periodicPts g).injOn (zax.mp hp) (zax.mp hp')
      (hx.trans hy.symm)
  funext x
  by_cases v' : x=v
  · subst x; exact D.treeSource.1.trans D'.treeSource.1.symm
  by_cases b' : x=b
  · subst x; exact D.treeSource.2.1.trans D'.treeSource.2.1.symm
  by_cases z' : x=z
  · subst x; exact D.treeSource.2.2.trans D'.treeSource.2.2.symm
  rcases D.recover with ⟨m0,S⟩|⟨m1,w,wp,wg,wf,S⟩|⟨m2,w,wp,wg,wf,af,S⟩ <;>
    rcases D'.recover with ⟨m0',T⟩|⟨m1',w',wp',wg',wf',T⟩|⟨m2',w',wp',wg',wf',af',T⟩
  · exact (S x v' b' z').symm.trans (T x v' b' z')
  · exact False.elim ((show (0 : Fin 3)≠1 by decide) (m0.symm.trans m1'))
  · exact False.elim ((show (0 : Fin 3)≠2 by decide) (m0.symm.trans m2'))
  · exact False.elim ((show (1 : Fin 3)≠0 by decide) (m1.symm.trans m0'))
  · have W :=unique w w' wp wp' wg wg'
    subst w'
    by_cases H : x=w
    · subst x; exact wf.trans wf'.symm
    · exact (S x v' b' z' H).symm.trans (T x v' b' z' H)
  · exact False.elim ((show (1 : Fin 3)≠2 by decide) (m1.symm.trans m2'))
  · exact False.elim ((show (2 : Fin 3)≠0 by decide) (m2.symm.trans m0'))
  · exact False.elim ((show (2 : Fin 3)≠1 by decide) (m2.symm.trans m1'))
  · have W :=unique w w' wp wp' wg wg'
    subst w'
    by_cases H : x=w
    · subst x; exact wf.trans wf'.symm
    · by_cases A : x=a
      · subst x; exact af.trans af'.symm
      · exact (S x v' b' z' H A).symm.trans (T x v' b' z' H A)
set_option maxHeartbeats 1500000 in
theorem zqv [Finite V] (f h : V → V) (q v b z c a d e : V)
    (hq : f q=q) (qv : q≠v) (qb : q≠b) (qz : q≠z)
    (vb : v≠b) (vz : v≠z) (bz : b≠z)
    (bv : Basin f q v) (bb : Basin f q b) (bz' : Basin f q z)
    (bc : ¬ Basin f q c) (ac : a≠c) (dc : d≠c)
    (Vb : f v=b) (Be : f b=e) (Zq : f z=q) (Ca : f c=a) (Ad : f a=d)
    (hV : h v≠q) (hB : h b≠q∧h b≠v) (hZ : h z≠v∧h z≠b)
    (ha : h a=b) (forb : ∀ x,h x=a → x=v)
    (law : ∀ x≠q,x≠z → f x≠x∧f x≠h x)
    (cover : ∀ x, ¬ Basin f q x → (graph f).Reachable x c) :
    ∃ g m,zfX f g q v b z c a d e m∧
      g q=q∧(∀ x≠q,g x≠x∧g x≠h x)∧
      Basin g q v∧ ¬ Basin g q c∧
      (∀ x, ¬ Basin g q x → (graph g).Reachable x c)∧
      g c=a∧zar g a∧ ¬ zar g c := by
  classical
  obtain ⟨k,m,K⟩ :=zke f q c a d hq bc Ca Ad ac dc cover
  have kq :=(K.zsG hq bc Ca q ⟨0,rfl⟩).trans hq
  have old : ∀ x,Basin f q x↔Basin k q x :=fun x=> (K.sameBasin x).symm
  have bvK :=(old v).mp bv
  have bbK :=(old b).mp bb
  have bzK :=(old z).mp bz'
  have bcK : ¬ Basin k q c :=fun R=> bc ((K.sameBasin c).mp R)
  have baK : ¬ Basin k q a :=fun R=> bcK ((zaF kq).mp (K.marker.symm ▸ R))
  let g :=zdt k q v b z m
  have hx :=ziX k h q v b z m kq qv qb qz vb vz bz bvK bbK bzK
    (K.legal hq bc Ca Ad dc bv bb ha forb law) hV hB hZ
  obtain ⟨gq,gv,gb,gz,gLaw,gB,gConn⟩ :=hx
  let S := {x : V | ¬ Basin k q x}
  have clS : Set.MapsTo k S S :=fun x hx H=> hx ((zaF kq).mp H)
  have outside (x : V) (v' : x≠v) (b' : x≠b) (z' : x≠z) : g x=k x := by
    simp [g,zdt,v',b',z']
  have ag (x : V) (hx : x∈S) : g x=k x :=
    outside x (fun E=> hx (E.symm ▸ bvK)) (fun E=> hx (E.symm ▸ bbK))
      (fun E=> hx (E.symm ▸ bzK))
  have p (x : V) (hx : x∈S) : zar g x↔zar k x :=zky clS ag x hx
  have data : zfX f g q v b z c a d e m := by
    refine ⟨⟨Vb,Be,Zq⟩,⟨gv,gb,gz⟩,?_⟩
    rcases K.edit with ⟨m0,KE⟩|⟨m1,w,hw,wp,wk,wf,KE⟩|⟨m2,w,hw,wp,wk,wf,af,_,_,KE⟩
    · exact Or.inl ⟨m0,fun x hx hy hz=> (outside x hx hy hz).trans (congrFun KE x)⟩
    · have wS : w∈S :=fun E=> hw ((K.sameBasin w).mp E)
      exact Or.inr (Or.inl ⟨m1,w,(p w wS).mpr wp,(ag w wS).trans wk,wf,
        fun x hx hy hz hw' => (outside x hx hy hz).trans (KE x hw')⟩)
    · have wS : w∈S :=fun E=> hw ((K.sameBasin w).mp E)
      exact Or.inr (Or.inr ⟨m2,w,(p w wS).mpr wp,(ag w wS).trans wk,wf.trans (ag a baK).symm,af,
        fun x hx hy hz hw' ha' => (outside x hx hy hz).trans (KE x hw' ha')⟩)
  refine ⟨g,m,data,gq,gLaw,(gB v).mpr bvK,fun H=> bcK ((gB c).mp H),?_,
    (ag c bcK).trans K.marker,(p a baK).mpr K.aPeriodic,
    fun H=> K.cBranch ((p c bcK).mp H)⟩
  intro x H
  have off : ¬ Basin k q x :=fun E=> H ((gB x).mpr E)
  exact gConn x c off bcK (K.toC x (cover x (fun E=> off ((old x).mp E))))
end zaa
namespace zaa
open zam
open Function
variable {V : Type*} [DecidableEq V]
theorem zqq (h : V → V) (v : ℕ → V) (M : ℕ)
    (vinj : ∀ ⦃i j⦄,i≤ M+2 → j≤ M+2 → v i=v j → i=j)
    (vh : ∀ j < M+2,h (v j)=v (j+1))
    (vp : ∀ j,0 < j → j≤ M+2 → ∀ y,h y=v j → y=v (j-1))
    (s r : ℕ) (hs : s+2*r=M) (t : V)
    (htSafe : ∀ j,s≤ j → j≤ M → t≠v j) :
    zcU h (v (M+1)) (v (M+2)) (v M) (zcK v s r) (v s) t := by
  induction r generalizing s t with
  | zero=>
    change v s=v M
    exact congrArg v (by omega)
  | succ r ih=>
    let a :=v (s+1)
    let b :=v (s+2)
    have slot (i j : ℕ) (hi : i≤ M+2) (hj : j≤ M+2) (hne : i≠j) :
        v i≠v j :=fun E=> hne (vinj hi hj E)
    have nTail (i : ℕ) (hi : i≤ s+2) :
        v i∉zaE (zcK v (s+2) r) := by
      intro e
      obtain ⟨j,hj,hj',he⟩ :=zek v (s+2) r _ e
      exact slot j i (by omega) (by omega) (by omega) he
    have tTail : t∉zaE (zcK v (s+2) r) := by
      intro e
      obtain ⟨j,hj,hj',he⟩ :=zek v (s+2) r _ e
      exact htSafe j (by omega) (by omega) he.symm
    change zcU h (v (M+1)) (v (M+2)) (v M)
      ((a,b)::zcK v (s+2) r) (v s) t
    unfold zcU
    refine ⟨(htSafe s le_rfl (by omega)).symm,slot s (s+1) (by omega) (by omega) (by omega),
      slot s (s+2) (by omega) (by omega) (by omega),htSafe (s+1) (by omega) (by omega),
      htSafe (s+2) (by omega) (by omega),slot (s+1) (s+2) (by omega) (by omega) (by omega),
      nTail s (by omega),tTail,nTail (s+1) (by omega),nTail (s+2) le_rfl,
      slot (M+1) s (by omega) (by omega) (by omega),slot (M+1) (s+1) (by omega) (by omega) (by omega),
      slot (M+2) (s+1) (by omega) (by omega) (by omega),
      slot (M+2) (s+2) (by omega) (by omega) (by omega),
      vh s (by omega),vh (s+1) (by omega),?_,?_,?_,
      slot M s (by omega) (by omega) (by omega),(htSafe M (by omega) le_rfl).symm,
      slot M (s+1) (by omega) (by omega) (by omega),slot M (M+1) (by omega) (by omega) (by omega)⟩
    · intro y _ hy
      simpa [a] using vp (s+1) (by omega) (by omega) y hy
    · intro y _ hy
      simpa [b,show s+2-1=s+1 by omega] using vp (s+2) (by omega) (by omega) y hy
    · exact ih (s+2) (by omega) a
        (fun j hj hj' => slot (s+1) j (by omega) (by omega) (by omega))
end zaa
namespace zaa
open zam
open Function
variable {V : Type*} [DecidableEq V]
set_option maxHeartbeats 3000000 in
theorem zjv [Finite V] [Nonempty V] (h : V → V) (q v b z c a d e : V)
    (L : List (V×V)) (plan : zcU h q c z ((a,b)::(d,e)::L) v c)
    (qv : q≠v) (qb : q≠b) (qz : q≠z) (qc : q≠c)
    (vb : v≠b) (vz : v≠z) (bz : b≠z) (vc : v≠c) (ac : a≠c) (dc : d≠c)
    (hqc : h q=c) (hcv : h c=v) (hVa : h v=a) (ha : h a=b) (hzq : h z=q)
    (hV : h v≠q) (hB : h b≠q∧h b≠v) (hZ : h z≠v∧h z≠b)
    (hvA : h v≠v∧h v≠c) (forb : ∀ x,h x=a → x=v)
    (hPre : ∀ y,y≠q → y≠v → y≠c → h y≠c) :
    Nat.card (zaD h)≤ Nat.card (zaD (fill h q v)) := by
  classical
  let ls :=(a,b)::(d,e)::L
  let start (p : Lost h q v c) :=zaL h p.1.1 q v c
  let u (p : Lost h q v c) :=repair ls v c (start p)
  have st (p : Lost h q v c) :=zhH h q v c p qv qc vc (Or.inl hcv) hvA hPre
  have facts (p : Lost h q v c) :=zlL h q c v z ls v c (start p) plan
    (st p).1 (st p).2.1 (st p).2.2.1 (st p).2.2.2.1 (st p).2.2.2.1 (st p).2.2.2.2
    (zcn.self _ _ _ _) hzq
  have ordinary (p : Lost h q v c) :
      u p c≠a∨u p v=b∨(zar (u p) a↔zar (u p) c) :=
    zjp h q c z v c a b ((d,e)::L) (start p) plan
      (st p).1.1 (st p).2.2.1 (st p).2.2.2.1 (hVa ▸ (st p).2.1)
  have cert (p : Lost h q v c) : ∃ g : V → V,
      g q=q∧(∀ x≠q,g x≠x∧g x≠h x)∧Basin g q v∧ ¬ Basin g q c∧
      (∀ x, ¬ Basin g q x → (graph g).Reachable x c)∧
      (g=u p∨(∃ m,zfX (u p) g q v b z c a d e m∧
        g c=a∧zar g a∧ ¬ zar g c)) := by
    obtain ⟨valid,uQ,uLaw,uB,uC,uCov,uTrace⟩ :=facts p
    change u p q=q at uQ
    change ∀ x≠q,u p x≠x∧(x≠z → u p x≠h x) at uLaw
    change Basin (u p) q v at uB
    change ¬ Basin (u p) q c at uC
    change ∀ x,(graph (u p)).Reachable x q∨(graph (u p)).Reachable x c at uCov
    have cov (x : V) (hx : ¬ Basin (u p) q x) : (graph (u p)).Reachable x c :=
      (uCov x).resolve_left (fun H=> hx ((zbL uQ).mpr H))
    by_cases zq : u p z=q
    · have mark :=zhI h q c z v c a b d e L (start p) plan (uTrace zq)
      have bB : Basin (u p) q b :=
        mark.1 ▸ (zaF uQ).mpr uB
      obtain ⟨g,m,M,gQ,gLaw,gB,gC,gCov,gCa,gAp,gCp⟩ :=
        zqv (u p) h q v b z c a d e uQ qv qb qz vb vz bz
          uB bB ⟨1,zq⟩ uC ac dc mark.1 mark.2.2.1 zq mark.2.1 mark.2.2.2
          hV hB hZ ha forb (fun x hx hz=> ⟨(uLaw x hx).1,(uLaw x hx).2 hz⟩) cov
      exact ⟨g,gQ,gLaw,gB,gC,gCov,Or.inr ⟨m,M,gCa,gAp,gCp⟩⟩
    · have law (x : V) (hx : x≠q) : u p x≠x∧u p x≠h x := by
        refine ⟨(uLaw x hx).1,?_⟩
        by_cases H : x=z
        · subst x;simpa [hzq] using zq
        · exact (uLaw x hx).2 H
      exact ⟨u p,uQ,law,uB,uC,cov,Or.inl rfl⟩
  choose g P using cert
  let part (p : Lost h q v c) : zcf h q :=⟨g p,(P p).1,(P p).2.1⟩
  let φ (p : Lost h q v c) : Gained h q v c :=
    ⟨part p,(zdW (v:=c) (c:=v) (part p)).mpr
      ⟨(P p).2.2.1,(P p).2.2.2.1,(P p).2.2.2.2.1⟩⟩
  apply zgP h q v c hqc qc.symm vc.symm φ
  intro p p' equiv
  have eq : g p=g p' :=congrArg (fun x : Gained h q v c=> x.1.1) equiv
  have cross (x : Lost h q v c) (G : V → V)
      (mark : G c=a) (per : zar G a) (notPer : ¬ zar G c) (atV : G v=q)
      (E : u x=G) : False := by
    have M :=ordinary x
    rw [E,mark,atV] at M
    exact M.elim (fun H=> H rfl) (fun H=> H.elim qb (fun J=> notPer (J.mp per)))
  have equal : u p=u p' := by
    rcases (P p).2.2.2.2.2 with E|⟨m,M,C,A,N⟩ <;>
      rcases (P p').2.2.2.2.2 with E'|⟨m',M',C',A',N'⟩
    · exact E.symm.trans (eq.trans E')
    · exact False.elim (cross p (g p') C' A' N' M'.treeImage.1 (E.symm.trans eq))
    · exact False.elim (cross p' (g p) C A N M.treeImage.1 (E'.symm.trans eq.symm))
    · exact ziu M (eq.symm ▸ M') qv vb.symm
  have Hs : start p=start p' :=zgU ls v c (facts p).1 (facts p').1 equal
  have He :=congrArg (fun x=> zga h x q v c) Hs
  have inv (x : Lost h q v c) : zga h (start x) q v c=x.1.1 := by
    apply zgT h _ q v c vc
    intro y hy
    have e' :=(x.1.2.2 y hy.1).2
    rwa [hy.2.2.2] at e'
  rw [inv p,inv p'] at He
  exact Subtype.ext (Subtype.ext He)
end zaa
namespace zaa
open zam
open Function
variable {V : Type*} [DecidableEq V]
set_option maxHeartbeats 1200000 in
theorem shorten_odd_cycle [Finite V] [Nonempty V] (h : V → V) (v : ℕ → V) (r : ℕ)
    (hr : 2≤ r)
    (vinj : ∀ ⦃i j⦄,i≤2*r+2 → j≤2*r+2 → v i=v j → i=j)
    (vh : ∀ j<2*r+2,h (v j)=v (j+1))
    (vp : ∀ j,0 < j → j≤2*r+2 → ∀ y,h y=v j → y=v (j-1))
    (close : h (v (2*r+2))=v 0) :
    Nat.card (zaD h)≤ Nat.card (zaD (fill h (v (2*r+1)) (v 0))) := by
  let M :=2*r
  have hM : 4≤ M := by dsimp [M];omega
  have slot (i j : ℕ) (hi : i≤ M+2) (hj : j≤ M+2) (hne : i≠j) :
      v i≠v j :=fun E=> hne (vinj hi hj E)
  have plan :=zqq h v M vinj vh vp 0 r (by simp [M]) (v (M+2))
    (fun j _ hj=> slot _ _ le_rfl (by omega) (by omega))
  obtain ⟨s,es⟩ : ∃ s,r=s+2 :=⟨r-2, by omega⟩
  have ls : zcK v 0 r=(v 1,v 2)::(v 3,v 4)::zcK v 4 s := by
    rw [es,show s+2=(s+1)+1 by omega]
    rfl
  rw [ls] at plan
  apply zjv h (v (M+1)) (v 0) (v 2) (v M) (v (M+2)) (v 1)
    (v 3) (v 4) (zcK v 4 s) plan
    (slot _ _ (by omega) (by omega) (by omega)) (slot _ _ (by omega) (by omega) (by omega))
    (slot _ _ (by omega) (by omega) (by omega)) (slot _ _ (by omega) (by omega) (by omega))
    (slot _ _ (by omega) (by omega) (by omega)) (slot _ _ (by omega) (by omega) (by omega))
    (slot _ _ (by omega) (by omega) (by omega)) (slot _ _ (by omega) (by omega) (by omega))
    (slot _ _ (by omega) (by omega) (by omega)) (slot _ _ (by omega) (by omega) (by omega))
    (vh (M+1) (by omega)) close (vh 0 (by omega)) (vh 1 (by omega)) (vh M (by omega))
    _ _ _ _ _ _
  · rw [vh 0 (by omega)]; exact slot _ _ (by omega) (by omega) (by omega)
  · rw [vh 2 (by omega)]
    exact ⟨slot _ _ (by omega) (by omega) (by omega),slot _ _ (by omega) (by omega) (by omega)⟩
  · rw [vh M (by omega)]
    exact ⟨slot _ _ (by omega) (by omega) (by omega),slot _ _ (by omega) (by omega) (by omega)⟩
  · rw [vh 0 (by omega)]
    exact ⟨slot _ _ (by omega) (by omega) (by omega),slot _ _ (by omega) (by omega) (by omega)⟩
  · intro y hy; exact vp 1 (by omega) (by omega) y hy
  · intro y hy _ _ eq
    exact hy (by simpa [show M+2-1=M+1 by omega] using vp (M+2) (by omega) (by omega) y eq)
end zaa
namespace zam
variable {V : Type*} [DecidableEq V]
def zkY (q : V) : List (V × V) → V → V → (V → V) → (V → V)
  | [],_,_,f=> f
  | (a,b)::ls,i,t,g=>
    if g t≠a then g
    else if b=q∨g i≠b then zna g i a t
    else zaN a b (zkY q ls b a g)
def zeE (q : V) : List (V × V) → V → V → (V → V) → Prop
  | [],_,_,_=> True
  | (a,b)::ls,i,t,f=>
    i≠t∧i≠a∧i≠b∧t≠a∧t≠b∧a≠b∧
    i∉zaE ls∧t∉zaE ls∧a∉zaE ls∧b∉zaE ls∧
    f t≠a∧(b=q → f t≠b)∧(b≠q → f i=a → f t≠b → f a≠b)∧
    (f i=a → f t=b → zeE q ls b a (zaN a b f))
theorem zkz (q : V) (L : List (V × V)) (i t : V) (f : V → V) (h : zeE q L i t f) :
    zkY q L i t (repair L i t f)=f := by
  induction L generalizing i t f with
  | nil=> rfl
  | cons pair ls ih=>
    obtain ⟨a,b⟩ :=pair
    obtain ⟨hit,hia,hib,hta,htb,hab,hi,ht,ha,hb,htf,hSent,hg,hr⟩ :=h
    by_cases e : f i=a
    · by_cases e' : f t=b
      · have hnq : b≠q :=fun hu=> hSent hu e'
        let m :=zaN a b f
        have mi : m i=b := by simp [m,zaN,Equiv.swap_apply_of_ne_of_ne,hia,hib,e]
        have mt : m t=a := by simp [m,zaN,Equiv.swap_apply_of_ne_of_ne,hta,htb,e']
        have hmi :=zdp ls b a m i ⟨hib,hia,hi⟩ (mi.symm ▸ hb)
        have hmt :=zdp ls b a m t ⟨htb,hta,ht⟩ (mt.symm ▸ ha)
        rw [repair,if_neg (by simpa using e),if_neg (by simpa using e'),zkY]
        change (if repair ls b a m t≠a then _ else _)=_
        rw [hmt,mt,hmi,mi]
        simp only [ne_self_iff_false,if_false,or_false,if_neg hnq]
        rw [ih _ _ _ (hr e e'),zhA]
      · have hti : t≠i :=hit.symm
        have hat : a≠t :=hta.symm
        rw [repair,if_neg (by simpa using e),if_pos e',zkY]
        have et : graft f i a t t=a := by simp [graft,hti,hta]
        have ei : graft f i a t i=f a := by simp [graft]
        rw [et,ei]
        simp only [ne_self_iff_false,if_false]
        have hc : b=q∨f a≠b := by
          by_cases hnq : b=q
          · exact Or.inl hnq
          · exact Or.inr (hg hnq e e')
        rw [if_pos hc,znu f i a t hia hat hti e]
    · rw [repair,if_pos e,zkY,if_pos htf]
theorem ziH (q : V) (L : List (V × V)) (i t : V) :
    Set.InjOn (repair L i t) {f | zeE q L i t f} := by
  intro f hf g hg e
  exact (zkz q L i t f hf).symm.trans ((congrArg (zkY q L i t) e).trans (zkz q L i t g hg))
end zam
namespace zaa
open zam
open Function
variable {V : Type*} [DecidableEq V]
def zhf (h : V → V) (q c w : V) : List (V × V) → V → V → Prop
  | [],i,_=> i≠q∧h i=w
  | (a,b)::ls,i,t=>
    i≠t∧i≠a∧i≠b∧t≠a∧t≠b∧a≠b∧
    i∉zaE ls∧t∉zaE ls∧a∉zaE ls∧b∉zaE ls∧
    q≠i∧q≠a∧c≠a∧c≠b∧h i=a∧
    (∀ y,y≠q → h y=a → y=i)∧
    ((b=q∧(h a=q∨h a=w))∨
      (b≠q∧h a=b∧(∀ y,y≠q → h y=b → y=a)∧zhf h q c w ls b a))
theorem zkj (h : V → V) (q c w : V) (L : List (V × V)) (i t : V)
    (f : V → V) (plan : zhf h q c w L i t)
    (hoff : Off h f q i) (hmark : f t≠h i)
    (hiT : Basin f q i) (htT : ¬ Basin f q t) (hcT : ¬ Basin f q c)
    (hcover : ∀ y, ¬ Basin f q y → (graph f).Reachable y c)
    (hprot : zcn f w i t L) :
    let g :=repair L i t f
    zeE q L i t f∧g q=q∧(∀ y,y≠q → g y≠y∧g y≠h y)∧
      Basin g q w∧ ¬ Basin g q c∧
      ∀ y,(graph g).Reachable y q∨(graph g).Reachable y c := by
  induction L generalizing i t f with
  | nil=>
    obtain ⟨iq,hi⟩ :=plan
    have hfi : f i≠h i := by
      rw [hi]
      intro fi
      obtain ⟨k,hk,_⟩ :=hprot
      have hp : zar f i :=⟨k+1, by omega, by rw [Function.iterate_succ_apply,fi,hk]⟩
      exact iq ((zdu hoff.1 hp).mp hiT)
    change True∧f q=q∧_∧_∧_∧_
    refine ⟨trivial,hoff.1,?_,zcO hprot hoff.1 hiT,hcT,?_⟩
    · intro y hy
      refine ⟨hoff.2.1 y hy,?_⟩
      by_cases e : y=i
      · subst y
        exact hfi
      · exact hoff.2.2 y hy e
    · intro y
      classical
      by_cases hy : Basin f q y
      · exact Or.inl ((zbL hoff.1).mp hy)
      · exact Or.inr (hcover y hy)
  | cons pair L ih=>
    obtain ⟨a,b⟩ :=pair
    obtain ⟨hit,hia,hib,hta,htb,hab,hi,ht,ha,hb,hqi,hqa,hca,hcb,hia',preA,endPlan⟩ :=plan
    have hMark : f t≠a :=hia' ▸ hmark
    have htq : t≠q :=fun e=> htT (e.symm ▸ (show Basin f q q from ⟨0,rfl⟩))
    have hSent : b=q → f t≠b :=fun e' fte=> htT ⟨1,fte.trans e'⟩
    have hFa (ne : b≠q) : f a≠b := by
      obtain ⟨_,hab',_,_⟩ :=endPlan.resolve_left (fun hu=> ne hu.1)
      exact hab' ▸ hoff.2.2 a hqa.symm hia.symm
    have validAux (next : f i=a → f t=b → zeE q L b a (zaN a b f)) :
        zeE q ((a,b)::L) i t f :=
      ⟨hit,hia,hib,hta,htb,hab,hi,ht,ha,hb,hMark,hSent,fun ne _ _=> hFa ne,next⟩
    change zeE q ((a,b)::L) i t f∧
      (repair ((a,b)::L) i t f) q=q∧_∧_∧_∧_
    by_cases H : f i=a
    · by_cases J : f t=b
      · have hbq : b≠q := by
          intro e
          have hz : f t=q :=J.trans e
          exact htT ⟨1,hz⟩
        obtain ⟨_,hab',preB,pNext⟩ :=endPlan.resolve_left (fun hh=> hbq hh.1)
        let e :=Equiv.swap a b
        let m :=zaK e f
        have ms : m=zaN a b f := by funext y;simp [m,e,zaK,zaN]
        have eq : e q=q :=Equiv.swap_apply_of_ne_of_ne hqa hbq.symm
        have ec : e c=c :=Equiv.swap_apply_of_ne_of_ne hca hcb
        have ea : e a=b :=Equiv.swap_apply_left _ _
        have eb : e b=a :=Equiv.swap_apply_right _ _
        obtain ⟨mh,_,mMark⟩ :=zdS h f q i a b t hoff
          hqa hbq.symm hqi.symm hia hib H J hia' hab' preA preB hiT htT
        have haT : Basin f q a := by simpa [H] using (zaR hoff.1).mpr hiT
        have hbT : ¬ Basin f q b :=fun E=> htT ((zaR hoff.1).mp (J.symm ▸ E))
        have mbT : Basin m q b := by
          have E :=(zaV e f q a).mpr haT
          rwa [eq,ea] at E
        have maT : ¬ Basin m q a := by
          have E :=zaV e f q b
          rw [eq,eb] at E
          exact fun he=> hbT (E.mp he)
        have mcT : ¬ Basin m q c := by
          have E :=zaV e f q c
          rw [eq,ec] at E
          exact fun he=> hcT (E.mp he)
        have mCover (y : V) (hy : ¬ Basin m q y) : (graph m).Reachable y c := by
          let z :=e.symm y
          have ez : e z=y :=e.apply_symm_apply y
          have E :=zaV e f q z
          rw [eq,ez] at E
          have F :=(zdU e f z c).mpr (hcover z (fun he=> hy (E.mpr he)))
          rwa [ez,ec] at F
        have mProt :=zcn.zmB hprot hia hib hi H
        have rr :=ih b a m pNext mh mMark mbT maT mcT mCover mProt
        have hv : zeE q ((a,b)::L) i t f :=validAux (fun _ _=> ms ▸ rr.1)
        rw [repair,if_neg (by simpa using H),if_neg (by simpa using J), ← ms]
        exact ⟨hv,rr.2⟩
      · have htA : h t≠a :=fun E=> hit ((preA t htq E).symm)
        have fta : f t≠h a := by
          rcases endPlan with ⟨_,e|e⟩ | ⟨_,e,_,_⟩
          · intro hh
            exact htT ⟨1,hh.trans e⟩
          · have hw0 :=zcO hprot hoff.1 hiT
            intro hh
            exact htT ((zaR hoff.1).mp ((hh.trans e).symm ▸ hw0))
          · intro hh
            exact J (hh.trans e)
        have gg :=ziV h f q i a (h a) t hoff hqi.symm hqa.symm htq hia hit hta.symm H hia' rfl fta htA hiT htT
        have gm :=zcM f q c i a t hoff.1 H hqi.symm hqa.symm hia hiT htT hcT hcover
        have hv : zeE q ((a,b)::L) i t f :=validAux (fun _ he=> False.elim (J he))
        have eG : zam.graft f i a t=zaa.graft f i a t := by
          classical
          funext y
          by_cases h1 : y=i <;> by_cases h2 : y=a <;> by_cases h3 : y=t <;>
            simp [zam.graft,zaa.graft,h1,h2,h3]
        obtain ⟨k,hk⟩ :=zcn.zkr hprot
        have hw : Basin (zaa.graft f i a t) q w := by
          apply (zat gm.1 k).mp
          rw [hk]; exact gm.2.1
        rw [repair,if_neg (by simpa using H),if_pos J,eG]
        exact ⟨hv,gg.1,gg.2,hw,gm.2.2.1,gm.2.2.2⟩
    · rw [repair,if_pos H]
      refine ⟨validAux (fun e _=> False.elim (H e)),hoff.1,?_,
        zcO hprot hoff.1 hiT,hcT,?_⟩
      · intro y hy
        refine ⟨hoff.2.1 y hy,?_⟩
        by_cases e : y=i
        · subst y;rwa [hia']
        · exact hoff.2.2 y hy e
      · intro y
        classical
        by_cases hy : Basin f q y
        · exact Or.inl ((zbL hoff.1).mp hy)
        · exact Or.inr (hcover y hy)
end zaa
namespace zaa
open zam
variable {V : Type*} [DecidableEq V]
theorem zjw [Finite V] [Nonempty V] (h : V → V) (q v c : V)
    (L : List (V × V)) (plan : zhf h q c v L v c)
    (hQc : h q=c) (hqv : q≠v) (hqc : q≠c) (hvc : v≠c)
    (hcv : h c=v∨h c=q)
    (hvA : h v≠v∧h v≠c)
    (hPre : ∀ y,y≠q → y≠v → y≠c → h y≠c) :
    Nat.card (zaD h)≤ Nat.card (zaD (fill h q v)) := by
  classical
  let map (p : Lost h q v c) : V → V :=repair L v c (zaL h p.1.1 q v c)
  have facts (p : Lost h q v c) :
      zeE q L v c (zaL h p.1.1 q v c)∧
      (map p) q=q∧(∀ y,y≠q → (map p) y≠y∧(map p) y≠h y)∧
        Basin (map p) q v∧ ¬ Basin (map p) q c∧
      ∀ y,(graph (map p)).Reachable y q∨(graph (map p)).Reachable y c := by
    obtain ⟨ho,hm,hvT,hcT,hcov⟩ :=zhH h q v c p hqv hqc hvc hcv hvA hPre
    exact zkj h q c v L v c _ plan ho hm hvT hcT hcT hcov (zcn.self _ _ _ _)
  let result (p : Lost h q v c) : zcf h q :=⟨map p,(facts p).2.1,(facts p).2.2.1⟩
  let φ (p : Lost h q v c) : Gained h q v c :=⟨result p, by
    apply (zdW (v:=c) (c:=v) (result p)).mpr
    refine ⟨(facts p).2.2.2.1,(facts p).2.2.2.2.1,?_⟩
    intro y hy
    exact ((facts p).2.2.2.2.2 y).resolve_left
      (fun he=> hy ((zbL (facts p).2.1).mpr he))⟩
  apply zgP h q v c hQc hqc.symm hvc.symm φ
  intro p p' e
  have E : map p=map p' :=congrArg (fun a : Gained h q v c=> a.1.1) e
  have E1 : zaL h p.1.1 q v c=zaL h p'.1.1 q v c :=
    ziH q L v c (facts p).1 (facts p').1 E
  have E2 :=congrArg (fun y=> zga h y q v c) E1
  have inv (p : Lost h q v c) :
      zga h (zaL h p.1.1 q v c) q v c=p.1.1 := by
    apply zgT h _ q v c hvc
    intro y hy
    have e :=(p.1.2.2 y hy.1).2
    rwa [hy.2.2.2] at e
  rw [inv p,inv p'] at E2
  exact Subtype.ext (Subtype.ext E2)
end zaa
namespace zaa
open zam
variable {V : Type*} [DecidableEq V]
def zeo (v : ℕ → V) (q : V) (b : Bool) (s : ℕ) : ℕ → List (V×V)
  | 0=> if b then [(v (s+1),q)] else []
  | r+1=> (v (s+1),v (s+2)) :: zeo v q b (s+2) r
theorem zhn (v : ℕ → V) (q : V) (b : Bool) (s r : ℕ) (x : V)
    (hx : x∈zaE (zeo v q b s r)) :
    x=q∨ ∃ j,s < j∧j≤ s+2*r+(if b then 1 else 0)∧v j=x := by
  induction r generalizing s with
  | zero=>
    cases b
    · simp [zeo,zaE] at hx
    · have hs : x=v (s+1)∨x=q := by simpa [zeo,zaE] using hx
      rcases hs with he | he
      · exact Or.inr ⟨s+1, by omega, by simp,he.symm⟩
      · exact Or.inl he
  | succ r ih=>
    have he : x=v (s+1)∨x=v (s+2)∨x∈zaE (zeo v q b (s+2) r) := by
      simpa [zeo,zaE] using hx
    rcases he with he | he | he
    · exact Or.inr ⟨s+1, by omega, by omega,he.symm⟩
    · exact Or.inr ⟨s+2, by omega, by omega,he.symm⟩
    · obtain h | ⟨j,hj,hj',e⟩ :=ih (s+2) he
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, by omega,e⟩
theorem zsH (h : V → V) (v : ℕ → V) (q c : V) (b : Bool) (M : ℕ)
    (qc : q≠c)
    (vinj : ∀ ⦃i j⦄,i≤ M → j≤ M → v i=v j → i=j)
    (qout : ∀ j≤ M,q≠v j) (cout : ∀ j≤ M,c≠v j)
    (vh : ∀ j < M,h (v j)=v (j+1))
    (vp : ∀ j,0 < j → j≤ M → ∀ y,h y=v j → y=v (j-1))
    (close : h (v M)=v 0)
    (s r : ℕ) (hs : s+2*r+(if b then 1 else 0)=M) (t : V)
    (tq : t≠q) (tsafe : ∀ j,s≤ j → j≤ M → t≠v j) :
    zhf h q c (v 0) (zeo v q b s r) (v s) t := by
  induction r generalizing s t with
  | zero=>
    cases b
    · have e : s=M := by simpa using hs
      exact ⟨(qout s (by omega)).symm,e.symm ▸ close⟩
    · have e : s+1=M := by simpa using hs
      change zhf h q c (v 0) [(v (s+1),q)] (v s) t
      unfold zhf
      simp only [zaE,Finset.notMem_empty,not_false_eq_true,true_and,and_true]
      refine ⟨(tsafe s le_rfl (by omega)).symm,
        (fun E=> by have e' :=vinj (by omega) (by omega) E;omega),
        (qout s (by omega)).symm,tsafe (s+1) (by omega) (by omega),tq,(qout (s+1) (by omega)).symm,
        qout s (by omega),qout (s+1) (by omega),cout (s+1) (by omega),qc.symm,vh s (by omega),?_,?_⟩
      · intro y _ hy
        simpa using vp (s+1) (by omega) (by omega) y hy
      · exact Or.inl (Or.inr (e.symm ▸ close))
  | succ r ih=>
    have slot (i j : ℕ) (hi : i≤ M) (hj : j≤ M) (ne : i≠j) : v i≠v j :=
      fun e=> ne (vinj hi hj e)
    have nTail (i : ℕ) (hi : i≤ s+2) : v i∉zaE (zeo v q b (s+2) r) := by
      intro he
      obtain h | ⟨j,hj,hj',h⟩ :=zhn v q b (s+2) r _ he
      · exact qout i (by omega) h.symm
      · exact slot j i (by omega) (by omega) (by omega) h
    have tTail : t∉zaE (zeo v q b (s+2) r) := by
      intro he
      obtain h | ⟨j,hj,hj',h⟩ :=zhn v q b (s+2) r _ he
      · exact tq h
      · exact tsafe j (by omega) (by omega) h.symm
    change zhf h q c (v 0) ((v (s+1),v (s+2))::zeo v q b (s+2) r) (v s) t
    unfold zhf
    refine ⟨(tsafe s le_rfl (by omega)).symm,slot s (s+1) (by omega) (by omega) (by omega),
      slot s (s+2) (by omega) (by omega) (by omega),tsafe (s+1) (by omega) (by omega),
      tsafe (s+2) (by omega) (by omega),slot (s+1) (s+2) (by omega) (by omega) (by omega),
      nTail s (by omega),tTail,nTail (s+1) (by omega),nTail (s+2) le_rfl,
      qout s (by omega),qout (s+1) (by omega),cout (s+1) (by omega),cout (s+2) (by omega),
      vh s (by omega),?_,?_⟩
    · intro y _ hy
      simpa using vp (s+1) (by omega) (by omega) y hy
    · right
      refine ⟨(qout (s+2) (by omega)).symm,vh (s+1) (by omega),?_,
        ih (s+2) (by omega) (v (s+1)) (qout (s+1) (by omega)).symm ?_⟩
      · intro y _ hy
        simpa [show s+2-1=s+1 by omega] using vp (s+2) (by omega) (by omega) y hy
      · intro j hj hj'
        exact slot (s+1) j (by omega) hj' (by omega)
theorem zrZ [Finite V] [Nonempty V] (h : V → V) (v : ℕ → V) (M : ℕ) (q c : V)
    (Mpos : 0 < M) (qc : q≠c) (hqc : h q=c) (hcq : h c=q)
    (vinj : ∀ ⦃i j⦄,i≤ M → j≤ M → v i=v j → i=j)
    (qout : ∀ j≤ M,q≠v j) (cout : ∀ j≤ M,c≠v j)
    (vh : ∀ j < M,h (v j)=v (j+1))
    (vp : ∀ j,0 < j → j≤ M → ∀ y,h y=v j → y=v (j-1))
    (close : h (v M)=v 0)
    (only : ∀ y,h y=c → y=q) :
    Nat.card (zaD h)≤ Nat.card (zaD (fill h q (v 0))) := by
  obtain ⟨r,b,hM⟩ : ∃ (r : ℕ) (b : Bool),0+2*r+(if b then 1 else 0)=M := by
    refine ⟨M/2,decide (M%2=1),?_⟩
    by_cases e : M%2=1 <;> simp [e] <;> omega
  have plan :=zsH h v q c b M qc vinj qout cout vh vp close 0 r hM c qc.symm
    (fun j _ hj=> cout j hj)
  apply zjw h q (v 0) c (zeo v q b 0 r) plan hqc
    (qout 0 (by omega)) qc (cout 0 (by omega)).symm (Or.inr hcq) _ _
  · rw [vh 0 Mpos]
    refine ⟨fun E=> ?_,(cout 1 (by omega)).symm⟩
    have e :=vinj (i:=1) (j:=0) (by omega) (by omega) E
    omega
  · exact fun y hy _ _ e=> hy (only y e)
end zaa
namespace zaS
open Function
def graph {V : Type*} (f : V → V) : SimpleGraph V :=
  SimpleGraph.fromRel (fun a b=> f a=b)
def Join {V : Type*} (f : V → V) (x y : V) : Prop :=
  ∃ a b : ℕ,f^[a] x=f^[b] y
theorem zfN {V : Type*} (f : V → V) (x : V) : Join f x x :=
  ⟨0,0,rfl⟩
theorem zkm {V : Type*} {f : V → V} {x y : V} : Join f x y → Join f y x
  | ⟨a,b,e⟩=> ⟨b,a,e.symm⟩
theorem zeQ {V : Type*} {f : V → V} {x y z : V}
    (h : Join f x y) (h' : Join f y z) : Join f x z := by
  rcases h with ⟨a,b,e⟩
  rcases h' with ⟨c,d,g⟩
  refine ⟨c+a,b+d,?_⟩
  calc
    f^[c+a] x=f^[c] (f^[a] x) :=Function.iterate_add_apply f c a x
    _=f^[c] (f^[b] y) :=congrArg (f^[c]) e
    _=f^[c+b] y :=(Function.iterate_add_apply f c b y).symm
    _=f^[b+c] y := by rw [Nat.add_comm c b]
    _=f^[b] (f^[c] y) :=Function.iterate_add_apply f b c y
    _=f^[b] (f^[d] z) :=congrArg (f^[b]) g
    _=f^[b+d] z :=(Function.iterate_add_apply f b d z).symm
theorem zfT {V : Type*} (f : V → V) (x : V) : Join f x (f x) :=
  ⟨1,0,rfl⟩
theorem zfd {V : Type*} {f : V → V} {x y : V}
    (h : (graph f).Adj x y) : Join f x y := by
  obtain ⟨_,e|e⟩ :=(SimpleGraph.fromRel_adj _ _ _).1 h
  · exact e ▸ zfT f x
  · exact e ▸ zkm (zfT f y)
theorem zaP {V : Type*} {f : V → V} {x y : V}
    (h : (graph f).Reachable x y) : Join f x y := by
  obtain ⟨w⟩ :=h
  induction w with
  | nil=> exact zfN _ _
  | cons h w ih=> exact zeQ (zfd h) ih
theorem zau {V : Type*} (f : V → V) (x : V) :
    (graph f).Reachable x (f x) := by
  by_cases e : x=f x
  · rw [←e]
  · exact (SimpleGraph.Adj.reachable (by
      exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨e,Or.inl rfl⟩ : (graph f).Adj x (f x)))
theorem zbF {V : Type*} {f : V → V} {x : V} (h : f x=x) (k : ℕ) :
    f^[k] x=x := by
  induction k with
  | zero=> rfl
  | succ k ih=> rw [Function.iterate_succ_apply',ih,h]
theorem zcx {V : Type*} {f : V → V} {x y : V}
    (hxy : x≠y) (hx : f x=x) (hy : f y=y) : ¬ (graph f).Reachable x y := by
  intro hh
  obtain ⟨a,b,e⟩ :=zaP hh
  rw [zbF hx a,zbF hy b] at e
  exact hxy e
theorem zdv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (q : V → W) (hedge : ∀ a b,G.Adj a b → H.Reachable (q a) (q b))
    {a b : V} (h : G.Reachable a b) : H.Reachable (q a) (q b) := by
  obtain ⟨w⟩ :=h
  induction w with
  | nil=> rfl
  | cons h w ih=> exact (hedge _ _ h).trans ih
theorem zcD {V W : Type*} [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (q : V → W) (hq : Function.Surjective q)
    (hf : ∀ a b,q a=q b → G.Reachable a b)
    (push : ∀ a b,G.Adj a b → H.Reachable (q a) (q b))
    (lift : ∀ a b,H.Adj a b → ∃ x y,q x=a∧q y=b∧G.Reachable x y) :
    G.Connected↔H.Connected := by
  constructor
  · intro h
    apply SimpleGraph.Connected.mk
    intro a b
    obtain ⟨x,rfl⟩ :=hq a
    obtain ⟨y,rfl⟩ :=hq b
    exact zdv q push (h x y)
  · intro h
    classical
    choose rep hrep using hq
    have hl (a b : W) (e : H.Adj a b) : G.Reachable (rep a) (rep b) := by
      obtain ⟨x,y,hx,hy,hh⟩ :=lift a b e
      have e1 :=hf (rep a) x ((hrep a).trans hx.symm)
      have e2 :=hf y (rep b) (hy.trans (hrep b).symm)
      exact e1.trans (hh.trans e2)
    apply SimpleGraph.Connected.mk
    intro x y
    have h1 : G.Reachable x (rep (q x)) :=hf _ _ (hrep _).symm
    have h2 : G.Reachable (rep (q y)) y :=hf _ _ (hrep _)
    exact h1.trans ((zdv rep hl (h (q x) (q y))).trans h2)
noncomputable def patch {V : Type*} (f : V → V) (x y u v : V) : V → V := by
  classical
  exact fun a=> if a=x then u else if a=y then v else f a
def zco {W : Type*} (x y u v : W) : SimpleGraph W :=
  SimpleGraph.fromRel fun a b=> (a=x∧b=u)∨(a=y∧b=v)
theorem zpD {W : Type*} (x y u v : W) :
    (zco x y u v).Reachable x u := by
  by_cases e : x=u
  · rw [e]
  · exact (SimpleGraph.Adj.reachable
      ((SimpleGraph.fromRel_adj _ _ _).2 ⟨e,Or.inl (Or.inl ⟨rfl,rfl⟩)⟩))
theorem zpv {W : Type*} (x y u v : W) :
    (zco x y u v).Reachable y v := by
  by_cases e : y=v
  · rw [e]
  · exact (SimpleGraph.Adj.reachable
      ((SimpleGraph.fromRel_adj _ _ _).2 ⟨e,Or.inl (Or.inr ⟨rfl,rfl⟩)⟩))
theorem znK {V : Type*} (f : V → V) (x y u v : V)
    (hx : f x=x) (hy : f y=y) {a b : V} :
    (graph f).Reachable a b → (graph (patch f x y u v)).Reachable a b := by
  classical
  let g :=patch f x y u v
  have harc (i : V) : (graph g).Reachable i (f i) := by
    by_cases e : i=x
    · subst i
      rw [hx]
    · by_cases e' : i=y
      · subst i
        rw [hy]
      · simpa [g,patch,e,e'] using zau g i
  apply zdv id
  intro i j hij
  obtain ⟨_,h|h⟩ :=(SimpleGraph.fromRel_adj _ _ _).1 hij
  · exact h ▸ harc i
  · exact h ▸ (harc j).symm
theorem zmK {V W : Type*} [Nonempty V] [Nonempty W]
    (f : V → V) (x y u v : V) (q : V → W)
    (hq : Function.Surjective q)
    (hf : ∀ a b,q a=q b↔(graph f).Reachable a b)
    (hxy : x≠y) (hx : f x=x) (hy : f y=y) :
    (graph (patch f x y u v)).Connected↔
      (zco (q x) (q y) (q u) (q v)).Connected := by
  classical
  let g :=patch f x y u v
  let C :=zco (q x) (q y) (q u) (q v)
  apply zcD (graph g) C q hq
  · intro a b h
    exact znK f x y u v hx hy ((hf a b).mp h)
  · have harc (i : V) : C.Reachable (q i) (q (g i)) := by
      by_cases e : i=x
      · subst i
        simpa [g,patch,C] using zpD (q x) (q y) (q u) (q v)
      · by_cases e' : i=y
        · subst i
          simpa [g,patch,C,Ne.symm hxy] using zpv (q x) (q y) (q u) (q v)
        · have hgg : q i=q (g i) := by
            apply (hf _ _).mpr
            simpa [g,patch,e,e'] using zau f i
          rw [hgg]
    intro i j e
    obtain ⟨_,hh|hh⟩ :=(SimpleGraph.fromRel_adj _ _ _).1 e
    · exact hh ▸ harc i
    · exact hh ▸ (harc j).symm
  · have h1 : (graph g).Reachable x u := by
      simpa [g,patch] using zau g x
    have h2 : (graph g).Reachable y v := by
      simpa [g,patch,Ne.symm hxy] using zau g y
    intro a b h
    have hh :
        ((a=q x∧b=q u)∨(a=q y∧b=q v))∨
        ((b=q x∧a=q u)∨(b=q y∧a=q v)) :=
      ((SimpleGraph.fromRel_adj _ _ _).1 h).2
    rcases hh with (⟨hxa,hub⟩ | ⟨hya,hvb⟩) | (⟨hxb,hua⟩ | ⟨hyb,hva⟩)
    · exact ⟨x,u,hxa.symm,hub.symm,h1⟩
    · exact ⟨y,v,hya.symm,hvb.symm,h2⟩
    · exact ⟨u,x,hua.symm,hxb.symm,h1.symm⟩
    · exact ⟨v,y,hva.symm,hyb.symm,h2.symm⟩
theorem zij {W : Type*} [Fintype W] (x y u v : W)
    (h : (zco x y u v).Connected) : Nat.card W≤3 := by
  classical
  let G :=zco x y u v
  have es : G.edgeFinset ⊆ {s(x,u),s(y,v)} := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b=>
      intro he
      have hh : G.Adj a b := by simpa only [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet] using he
      have hp :
          ((a=x∧b=u)∨(a=y∧b=v))∨
          ((b=x∧a=u)∨(b=y∧a=v)) :=
        ((SimpleGraph.fromRel_adj _ _ _).1 hh).2
      rcases hp with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · simp
      · simp
      · rw [Sym2.eq_swap]
        simp
      · rw [Sym2.eq_swap]
        simp
  have hc : Nat.card G.edgeSet≤2 := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    exact (Finset.card_mono es).trans (by exact Finset.card_le_two)
  change G.Connected at h
  exact h.card_vert_le_card_edgeSet_add_one.trans (by omega)
instance zsA {W : Type*} [DecidableEq W] (x y u v : W) :
    DecidableRel (zco x y u v).Adj :=
  fun a b=> decidable_of_iff
    (a≠b∧(((a=x∧b=u)∨(a=y∧b=v))∨
      ((b=x∧a=u)∨(b=y∧a=v))))
    (SimpleGraph.fromRel_adj (fun a b : W=> (a=x∧b=u)∨(a=y∧b=v)) a b).symm
def score {W : Type*} [Fintype W] [DecidableEq W] (x y u v : W) : ℤ :=
  if (zco x y u v).Connected then 1 else 0
theorem zjl {W Z : Type*} [Nonempty W] [Nonempty Z]
    (e : W ≃ Z) (x y u v : W) :
    (zco x y u v).Connected↔
      (zco (e x) (e y) (e u) (e v)).Connected := by
  let G :=zco x y u v
  let H :=zco (e x) (e y) (e u) (e v)
  have compat (a b : W) : G.Adj a b↔H.Adj (e a) (e b) := by
    simp [G,H,zco,SimpleGraph.fromRel_adj,Ne,EmbeddingLike.apply_eq_iff_eq]
  apply zcD G H e e.surjective
  · intro a b h
    have hh :=e.injective h
    subst b
    rfl
  · intro a b h
    exact ((compat a b).mp h).reachable
  · intro a b hh
    obtain ⟨p,hp⟩ :=e.surjective a
    obtain ⟨q,hq⟩ :=e.surjective b
    refine ⟨p,q,hp,hq, ?_⟩
    apply SimpleGraph.Adj.reachable
    exact (compat _ _).mpr (by simpa only [hp,hq] using hh)
theorem zsg {W Z : Type*} [Fintype W] [Fintype Z] [DecidableEq W]
    [DecidableEq Z] [Nonempty W] [Nonempty Z]
    (e : W ≃ Z) (x y u v : W) :
    score (e x) (e y) (e u) (e v)=score x y u v := by
  unfold score
  by_cases h : (zco x y u v).Connected
  · simp [h,(zjl e x y u v).mp h]
  · have hn : ¬ (zco (e x) (e y) (e u) (e v)).Connected :=
      fun e' => h ((zjl e x y u v).mpr e')
    simp [h,hn]
theorem znl (k : ℕ) (hk : k≤3) :
    ∀ x y u v : Fin k,x≠y → 
      score x y u v+score x y v u≤ score x y u u+score x y v v := by
  interval_cases k <;> decide
theorem zhd {W : Type*} [Fintype W] [DecidableEq W]
    (x y u v : W) (hxy : x≠y) :
    score x y u v+score x y v u≤ score x y u u+score x y v v := by
  classical
  by_cases h : Fintype.card W≤3
  · let e :=Fintype.equivFinOfCardEq (rfl : Fintype.card W=Fintype.card W)
    have hneW : Nonempty W :=⟨x⟩
    have hneF : Nonempty (Fin (Fintype.card W)) :=⟨e x⟩
    have hh :=znl (Fintype.card W) h (e x) (e y) (e u) (e v)
      (fun hEq=> hxy (e.injective hEq))
    simpa only [zsg e] using hh
  · have h0 (a b : W) : ¬ (zco x y a b).Connected := by
      intro hc
      apply h
      simpa only [Nat.card_eq_fintype_card] using zij x y a b hc
    simp [score,h0]
noncomputable def zee {V : Type*} (f : V → V) (x y u v : V) : ℤ := by
  classical
  exact if (graph (patch f x y u v)).Connected then 1 else 0
theorem zkh {V : Type*} [Fintype V] (f : V → V)
    (x y U V' : V) (hxy : x≠y) (hx : f x=x) (hy : f y=y) :
    zee f x y U V' +zee f x y V' U≤
      zee f x y U U+zee f x y V' V' := by
  classical
  letI : Nonempty V :=⟨x⟩
  let G :=graph f
  let W :=G.ConnectedComponent
  letI : Fintype W :=Fintype.ofFinite W
  let q : V → W :=G.connectedComponentMk
  have hq : Function.Surjective q := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ v=> exact ⟨v,rfl⟩
  have hqeq (a b : V) : q a=q b↔G.Reachable a b :=
    SimpleGraph.ConnectedComponent.eq
  have hnew (u v : V) : zee f x y u v=score (q x) (q y) (q u) (q v) := by
    have hi :=zmK f x y u v q hq hqeq hxy hx hy
    unfold zee score
    by_cases h : (graph (patch f x y u v)).Connected
    · simp [h,hi.mp h]
    · have hn : ¬ (zco (q x) (q y) (q u) (q v)).Connected :=fun hh=> h (hi.mpr hh)
      simp [h,hn]
  simp only [hnew]
  exact zhd (q x) (q y) (q U) (q V')
    (fun h=> zcx hxy hx hy ((hqeq x y).mp h))
open scoped BigOperators
theorem zhM {V : Type*} [DecidableEq V] (K : V → V → ℤ)
    (A B : Finset V) (x y : V) (hxA : x∈A) (hyA : y∈A)
    (hxB : x∈B) (hyB : y∈B)
    (hK : K x y+K y x≤ K x x+K y y) :
    (∑ a∈A.erase x, ∑ b∈B.erase y,K a b)
      +(∑ a∈A.erase y, ∑ b∈B.erase x,K a b)
      ≤(∑ a∈A.erase x, ∑ b∈B.erase x,K a b)
      +(∑ a∈A.erase y, ∑ b∈B.erase y,K a b) := by
  have expansion (u v : V) (hu : u∈A) (hv : v∈B) :
      (∑ a∈A.erase u, ∑ b∈B.erase v,K a b)=
      (∑ a∈A, ∑ b∈B,K a b) -
        (∑ b∈B,K u b) - (∑ a∈A,K a v)+K u v := by
    have h1 :=Finset.sum_erase_add A (fun a=> ∑ b∈B.erase v,K a b) hu
    have h2 :=Finset.sum_erase_add B (fun b=> K u b) hv
    have h3 : ∑ a∈A,((∑ b∈B.erase v,K a b)+K a v)=
        ∑ a∈A, ∑ b∈B,K a b := by
      apply Finset.sum_congr rfl
      intro a ha
      exact Finset.sum_erase_add B (K a) hv
    rw [Finset.sum_add_distrib] at h3
    linarith
  rw [expansion _ _ hxA hyB,expansion _ _ hyA hxB,expansion _ _ hxA hxB,
    expansion _ _ hyA hyB]
  linarith
section Choices
variable {V : Type*}
abbrev zic (x y : V) := {f : V → V//f x=x∧f y=y}
noncomputable def zhY (x y : V) (hxy : x≠y) :
    (zic x y × (V × V)) ≃ (V → V) where
  toFun a :=patch a.1 x y a.2.1 a.2.2
  invFun f :=(⟨patch f x y x y, by classical simp [patch,Ne.symm hxy]⟩,f x,f y)
  left_inv := by
    classical
    rintro ⟨⟨f,h₁,h₂⟩,u,v⟩
    apply Prod.ext
    · apply Subtype.ext
      funext i
      by_cases hi : i=x
      · subst i
        simp [patch,h₁]
      · by_cases hj : i=y
        · subst i
          simp [patch,Ne.symm hxy,h₂]
        · simp [patch,hi,hj]
    · simp [patch,Ne.symm hxy]
  right_inv f := by
    classical
    funext i
    by_cases hi : i=x
    · subst i
      simp [patch]
    · by_cases hj : i=y
      · subst i
        simp [patch,Ne.symm hxy]
      · simp [patch,hi,hj]
def zaD (h f : V → V) : Prop := ∀ i,f i≠i∧f i≠h i
def zfy (h f : V → V) (x y : V) : Prop :=
  ∀ i,i≠x → i≠y → f i≠i∧f i≠h i
theorem zez (h f : V → V) (x y u v X Y : V) (hxy : x≠y) :
    zaD (patch h x y X Y) (patch f x y u v)↔
      (u≠x∧u≠X)∧(v≠y∧v≠Y)∧zfy h f x y := by
  classical
  constructor
  · intro hh
    refine ⟨?_,?_,?_⟩
    · simpa [patch] using hh x
    · simpa [patch,Ne.symm hxy] using hh y
    · intro i hi hj
      simpa [patch,hi,hj] using hh i
  · rintro ⟨hu,hv,hf⟩ i
    by_cases hi : i=x
    · subst i
      simpa [patch] using hu
    · by_cases hj : i=y
      · subst i
        simpa [patch,Ne.symm hxy] using hv
      · simpa [patch,hi,hj] using hf i hi hj
variable [Fintype V] [DecidableEq V]
noncomputable instance zsE (x y : V) : Fintype (zic x y) :=
  Fintype.ofFinite _
noncomputable instance zsM (h f : V → V) (x y : V) :
    Decidable (zfy h f x y) :=Classical.propDecidable _
noncomputable def tally (h : V → V) : ℤ := by
  classical
  exact ∑ f : V → V,if zaD h f∧(graph f).Connected then 1 else 0
theorem zjN (h : V → V) (x y X Y : V) (hxy : x≠y) :
    tally (patch h x y X Y)=
      ∑ f : zic x y,
        if zfy h f x y then
          ∑ u∈(Finset.univ.erase x).erase X,
            ∑ v∈(Finset.univ.erase y).erase Y,
              zee f x y u v
        else 0 := by
  classical
  unfold tally
  rw [← Equiv.sum_comp (zhY x y hxy)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro f hf
  rw [Fintype.sum_prod_type]
  by_cases hb : zfy h f x y
  · simp only [hb,if_pos]
    rw [show (Finset.univ.erase x).erase X=Finset.univ.filter (fun u=> u≠x∧u≠X) by
      ext u;simp [and_comm]]
    rw [show (Finset.univ.erase y).erase Y=Finset.univ.filter (fun v=> v≠y∧v≠Y) by
      ext v;simp [and_comm]]
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u hu
    by_cases hU : u≠x∧u≠X
    · rw [if_pos hU]
      apply Finset.sum_congr rfl
      intro v hv
      by_cases hV : v≠y∧v≠Y
      · simp [zhY,zez,hxy,hU,hV,hb,zee]
      · simp [zhY,zez,hxy,hU,hV,hb]
    · simp [zhY,zez,hxy,hU,hb]
  · simp [zhY,zez,hxy,hb]
noncomputable def zdr (h : V → V) (x y X Y : V) (f : zic x y) : ℤ :=
  if zfy h f x y then
    ∑ u∈(Finset.univ.erase x).erase X, ∑ v∈(Finset.univ.erase y).erase Y,
      zee f x y u v
  else 0
theorem zfD (h : V → V) (x y X Y : V) (hxy : x≠y) :
    tally (patch h x y X Y)= ∑ f : zic x y,zdr h x y X Y f :=
  zjN h x y X Y hxy
set_option maxHeartbeats 500000 in
theorem zjx (h : V → V) (x y X Y : V)
    (hxy : x≠y) (hXx : X≠x) (hXy : X≠y) (hYx : Y≠x) (hYy : Y≠y)
    (f : zic x y) :
    zdr h x y X Y f+zdr h x y Y X f≤
    zdr h x y X X f+zdr h x y Y Y f := by
  unfold zdr
  by_cases hb : zfy h f x y
  · simp only [if_pos hb]
    have hm :=zkh f.val x y X Y hxy f.property.1 f.property.2
    have hxa : X∈Finset.univ.erase x :=Finset.mem_erase.mpr ⟨hXx,Finset.mem_univ X⟩
    have hya : Y∈Finset.univ.erase x :=Finset.mem_erase.mpr ⟨hYx,Finset.mem_univ Y⟩
    have hxb : X∈Finset.univ.erase y :=Finset.mem_erase.mpr ⟨hXy,Finset.mem_univ X⟩
    have hyb : Y∈Finset.univ.erase y :=Finset.mem_erase.mpr ⟨hYy,Finset.mem_univ Y⟩
    exact zhM (fun u v=> zee f.val x y u v)
      (Finset.univ.erase x) (Finset.univ.erase y) X Y hxa hya hxb hyb hm
  · simp [hb]
theorem zkG (h : V → V) (x y X Y : V) (hxy : x≠y)
    (hXx : X≠x) (hXy : X≠y) (hYx : Y≠x) (hYy : Y≠y) :
    tally (patch h x y X Y)+tally (patch h x y Y X)≤
      tally (patch h x y X X)+tally (patch h x y Y Y) := by
  rw [zfD h x y X Y hxy,zfD h x y Y X hxy,
      zfD h x y X X hxy,zfD h x y Y Y hxy]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun f _=> zjx h x y X Y hxy hXx hXy hYx hYy f
def zaK (e : V ≃ V) (f : V → V) (x : V) : V :=
  e (f (e.symm x))
theorem zmL (e : V ≃ V) (f : V → V) :
    (graph (zaK e f)).Connected↔(graph f).Connected := by
  by_cases nv : Nonempty V
  · letI :=nv
    let G :=graph f
    let H :=graph (zaK e f)
    have comp (a b : V) : G.Adj a b↔H.Adj (e a) (e b) := by
      simp [G,H,graph,zaK,SimpleGraph.fromRel_adj,Ne,EmbeddingLike.apply_eq_iff_eq]
    symm
    apply zcD G H e e.surjective
    · intro a b h
      have hh :=e.injective h
      subst b
      rfl
    · intro a b h
      exact ((comp a b).mp h).reachable
    · intro a b h
      obtain ⟨p,hp⟩ :=e.surjective a
      obtain ⟨q,hq⟩ :=e.surjective b
      exact ⟨p,q,hp,hq,((comp p q).mpr (by simpa only [hp,hq] using h)).reachable⟩
  · constructor <;> intro h <;> exact False.elim (nv h.nonempty)
theorem zjQ (e : V ≃ V) (h f : V → V) :
    zaD (zaK e h) (zaK e f)↔zaD h f := by
  constructor
  · intro hh i
    simpa [zaK,Ne,EmbeddingLike.apply_eq_iff_eq] using hh (e i)
  · intro hh i
    obtain ⟨j,rfl⟩ :=e.surjective i
    simpa [zaK,Ne,EmbeddingLike.apply_eq_iff_eq] using hh j
theorem zpd (e : V ≃ V) (h : V → V) :
    tally (zaK e h)=tally h := by
  classical
  unfold tally
  rw [← Equiv.sum_comp (Equiv.arrowCongr e e)]
  apply Finset.sum_congr rfl
  intro f hf
  change (if zaD (zaK e h) (zaK e f)∧
      (graph (zaK e f)).Connected then (1:ℤ) else 0)=
    (if zaD h f∧(graph f).Connected then 1 else 0)
  simp [zjQ,zmL]
theorem zlO (h : V → V) (x y X Y : V) (hxy : x≠y)
    (hXx : X≠x) (hXy : X≠y) (hYx : Y≠x) (hYy : Y≠y)
    (hLeaf : ∀ i,i≠x → i≠y → h i≠x∧h i≠y) :
    zaK (Equiv.swap x y) (patch h x y X Y)=patch h x y Y X := by
  classical
  funext i
  by_cases hi : i=x
  · subst i
    simp [zaK,patch,Ne.symm hxy,Equiv.swap_apply_of_ne_of_ne hYx hYy]
  · by_cases hj : i=y
    · subst i
      simp [zaK,patch,Ne.symm hxy,Equiv.swap_apply_of_ne_of_ne hXx hXy]
    · obtain ⟨h1,h2⟩ :=hLeaf i hi hj
      simp [zaK,patch,hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj,
        Equiv.swap_apply_of_ne_of_ne h1 h2]
theorem zjr (h : V → V) (x y X Y : V) (hxy : x≠y)
    (hXx : X≠x) (hXy : X≠y) (hYx : Y≠x) (hYy : Y≠y)
    (hLeaf : ∀ i,i≠x → i≠y → h i≠x∧h i≠y) :
    tally (patch h x y X Y)=tally (patch h x y Y X) := by
  symm
  rw [← zlO h x y X Y hxy hXx hXy hYx hYy hLeaf]
  exact zpd _ _
theorem zkk (h : V → V) (x y X Y : V) (hxy : x≠y)
    (hXx : X≠x) (hXy : X≠y) (hYx : Y≠x) (hYy : Y≠y)
    (hLeaf : ∀ i,i≠x → i≠y → h i≠x∧h i≠y) :
    2*tally (patch h x y X Y)≤ tally (patch h x y X X)+tally (patch h x y Y Y) := by
  have h1 :=zkG h x y X Y hxy hXx hXy hYx hYy
  have h2 :=zjr h x y X Y hxy hXx hXy hYx hYy hLeaf
  linarith
theorem zgs (F : ℕ → ℤ) (n : ℕ)
    (h : ∀ i,i+2≤ n → F i+F (i+2)≥2*F (i+1)) :
    ∀ k≤ n,F k≤ max (F 0) (F n) := by
  have hm (i j : ℕ) (hij : i≤ j) (hjn : j < n) :
      F (i+1) - F i≤ F (j+1) - F j := by
    induction j,hij using Nat.le_induction with
    | base=> exact le_rfl
    | succ j hij ih=>
        have :=h j (by omega)
        have hh :=ih (by omega)
        linarith
  intro k hk
  by_cases hl : ∀ i < k,F (i+1)≤ F i
  · have left : ∀ j≤ k,F j≤ F 0 := by
      intro j hj
      induction j with
      | zero=> rfl
      | succ j ih=>
          exact le_trans (hl j (by omega)) (ih (by omega))
    exact le_trans (left k le_rfl) (le_max_left _ _)
  · push Not at hl
    obtain ⟨i,hik,hi⟩ :=hl
    have right : ∀ j,k≤ j → j≤ n → F k≤ F j := by
      intro j hj
      induction j,hj using Nat.le_induction with
      | base=> intros; exact le_rfl
      | succ j hj ih=>
          intro h'
          have hh :=hm i j (by omega) (by omega)
          have prev :=ih (by omega)
          linarith
    exact le_trans (right n hk le_rfl) (le_max_right _ _)
section Colour
variable {m : ℕ}
noncomputable def colour (h : V → V) (order : Fin m ↪ V) (X Y : V) (k : ℕ) (x : V) : V := by
  classical
  exact if ∃ j : Fin m,order j=x∧j.val < k then X
    else if x∈Set.range order then Y else h x
theorem zgR (h : V → V) (order : Fin m ↪ V) (X Y : V) (k : ℕ) (i : Fin m) :
    colour h order X Y k (order i)=if i.val < k then X else Y := by
  classical
  have h₁ : (∃ j : Fin m,order j=order i∧j.val < k)↔i.val < k := by
    constructor
    · rintro ⟨j,e,hl⟩
      simpa [order.injective e] using hl
    · intro hi
      exact ⟨i,rfl,hi⟩
  have h₂ : order i∈Set.range order :=⟨i,rfl⟩
  simp [colour,h₁,h₂]
theorem zlE (h : V → V) (order : Fin m ↪ V) (X Y : V) (k : ℕ) (i : V)
    (hi : i∉Set.range order) : colour h order X Y k i=h i := by
  classical
  have hh : ¬ ∃ j : Fin m,order j=i∧j.val < k :=
    fun ⟨j,e,_⟩=> hi ⟨j,e⟩
  simp [colour,hi,hh]
theorem zhq (h : V → V) (order : Fin m ↪ V) (X Y : V) (k : ℕ)
    (h0 : ∀ x j,h x≠order j) (hX : ∀ j,X≠order j) (hY : ∀ j,Y≠order j) :
    ∀ x j,colour h order X Y k x≠order j := by
  classical
  intro x j
  unfold colour
  split_ifs <;> first | exact hX j | exact hY j | exact h0 x j
set_option maxHeartbeats 1000000 in
theorem zkx (h : V → V) (order : Fin m ↪ V) (X Y : V)
    (k j : ℕ) (hm : k+2≤ m) (hj : j≤2) :
    patch (colour h order X Y k) (order ⟨k, by omega⟩) (order ⟨k+1, by omega⟩)
      (if 0 < j then X else Y) (if 1 < j then X else Y)=
      colour h order X Y (k+j) := by
  classical
  let a : Fin m :=⟨k, by omega⟩
  let b : Fin m :=⟨k+1, by omega⟩
  change patch (colour h order X Y k) (order a) (order b) _ _=_
  have hab : order a≠order b := by
    intro e
    have e' : a.val=b.val :=congrArg Fin.val (order.injective e)
    change k=k+1 at e'
    omega
  funext i
  by_cases hr : i∈Set.range order
  · obtain ⟨t,rfl⟩ :=hr
    by_cases hta : t.val=k
    · have ht : t=a :=Fin.ext hta
      subst t
      rw [zgR]
      change patch _ (order a) (order b) _ _ (order a)=(if k < k+j then X else Y)
      simp [patch,show (k < k+j)↔0 < j by omega]
    · by_cases htb : t.val=k+1
      · have ht : t=b :=Fin.ext htb
        subst t
        rw [zgR]
        change patch _ (order a) (order b) _ _ (order b)=(if k+1 < k+j then X else Y)
        simp [patch,Ne.symm hab,show (k+1 < k+j)↔1 < j by omega]
      · have e₁ : order t≠order a :=fun h=> hta (congrArg Fin.val (order.injective h))
        have e₂ : order t≠order b :=fun h=> htb (congrArg Fin.val (order.injective h))
        simp [patch,e₁,e₂,zgR,show t.val < k+j↔t.val < k by omega]
  · have e₁ : i≠order a :=fun e=> hr ⟨a,e.symm⟩
    have e₂ : i≠order b :=fun e=> hr ⟨b,e.symm⟩
    simp [patch,e₁,e₂,zlE _ _ _ _ _ _ hr]
set_option maxHeartbeats 4000000 in
theorem zhL (h : V → V) (order : Fin m ↪ V) (X Y : V)
    (h0 : ∀ x j,h x≠order j) (hX : ∀ j,X≠order j) (hY : ∀ j,Y≠order j) :
    ∀ k≤ m,tally (colour h order X Y k)≤
      max (tally (colour h order X Y 0)) (tally (colour h order X Y m)) := by
  apply zgs _ m
  intro k hk
  let a : Fin m :=⟨k, by omega⟩
  let b : Fin m :=⟨k+1, by omega⟩
  have hab : order a≠order b := by
    intro e
    have e' : a.val=b.val :=congrArg Fin.val (order.injective e)
    change k=k+1 at e'
    omega
  have hstep :=zkk (colour h order X Y k) (order a) (order b) X Y
    hab (hX a) (hX b) (hY a) (hY b) (fun i _ _=>
      ⟨zhq h order X Y k h0 hX hY i a,
       zhq h order X Y k h0 hX hY i b⟩)
  have p0 : patch (colour h order X Y k) (order a) (order b) Y Y=colour h order X Y k := by
    simpa using zkx h order X Y k 0 hk (by omega)
  have p1 : patch (colour h order X Y k) (order a) (order b) X Y=colour h order X Y (k+1) := by
    simpa using zkx h order X Y k 1 hk (by omega)
  have p2 : patch (colour h order X Y k) (order a) (order b) X X=colour h order X Y (k+2) := by
    simpa using zkx h order X Y k 2 hk (by omega)
  rw [p0,p1,p2] at hstep
  linarith
private noncomputable def zoA (A : Finset V) : Fin A.card ↪ V :=
  ⟨fun j=> ((A.equivFinOfCardEq rfl).symm j).val, by
    intro a b e
    apply (A.equivFinOfCardEq rfl).symm.injective
    exact Subtype.ext e⟩
private theorem zfz (A : Finset V) (j : Fin A.card) : zoA A j∈A :=
  ((A.equivFinOfCardEq rfl).symm j).property
private theorem zoI (A : Finset V) (i : V) (hi : i∈A) :
    ∃ j : Fin A.card,zoA A j=i := by
  refine ⟨(A.equivFinOfCardEq rfl) ⟨i,hi⟩,?_⟩
  exact congrArg Subtype.val ((A.equivFinOfCardEq rfl).symm_apply_apply ⟨i,hi⟩)
noncomputable def zds (A B : Finset V) (hd : Disjoint A B) :
    Fin (A.card+B.card) ↪ V :=
  ⟨Fin.append (zoA A) (zoA B),Fin.append_injective_iff.mpr
    ⟨(zoA A).injective,(zoA B).injective,fun i j he=>
      (Finset.disjoint_left.mp hd) (zfz A i) (he ▸ zfz B j)⟩⟩
theorem zoN (A B : Finset V) (hd : Disjoint A B) (i : V) :
    i∈Set.range (zds A B hd)↔i∈A∨i∈B := by
  constructor
  · rintro ⟨j,rfl⟩
    refine Fin.addCases ?_ ?_ j
    · intro k
      exact Or.inl (by simpa [zds] using zfz A k)
    · intro k
      exact Or.inr (by simpa [zds] using zfz B k)
  · intro hi
    rcases hi with ha | hb
    · obtain ⟨j,e⟩ :=zoI A i ha
      exact ⟨Fin.castAdd B.card j, by simpa [zds] using e⟩
    · obtain ⟨j,e⟩ :=zoI B i hb
      exact ⟨Fin.natAdd A.card j, by simpa [zds] using e⟩
theorem zjJ (h : V → V) (A B : Finset V) (hd : Disjoint A B)
    (X Y : V) (ha : ∀ i∈A,h i=X) (hb : ∀ i∈B,h i=Y) :
    colour h (zds A B hd) X Y A.card=h := by
  classical
  funext i
  by_cases hi : i∈Set.range (zds A B hd)
  · obtain ⟨j,rfl⟩ :=hi
    refine Fin.addCases ?_ ?_ j
    · intro k
      rw [zgR]
      have hm : zds A B hd (Fin.castAdd B.card k)∈A := by
        simpa [zds] using zfz A k
      simpa [k.isLt] using (ha _ hm).symm
    · intro k
      rw [zgR]
      have hm : zds A B hd (Fin.natAdd A.card k)∈B := by
        simpa [zds] using zfz B k
      have he : ¬ (Fin.natAdd A.card k).val < A.card := by simp
      simpa [he] using (hb _ hm).symm
  · exact zlE _ _ _ _ _ _ hi
def zbz (H : Finset V) (h : V → V) : Finset V :=
  (Finset.univ \ H).image h
theorem zfg (H : Finset V) (h : V → V) (x : V) :
    x∈zbz H h↔ ∃ i,i∉H∧h i=x := by
  simp [zbz]
theorem zfY (h : V → V) (o : Fin m ↪ V) (X Y i : V)
    (hi : i∈Set.range o) :
    colour h o X Y 0 i=Y∧colour h o X Y m i=X := by
  obtain ⟨j,rfl⟩ :=hi
  rw [zgR,zgR]
  simp [j.isLt]
set_option maxHeartbeats 2000000 in
theorem zje (H : Finset V) (h : V → V) (hH : ∀ i,h i∈H)
    (X Y : V) (hXY : X≠Y) (hX : X∈zbz H h) (hY : Y∈zbz H h) :
    ∃ g : V → V,(∀ i∈H,g i=h i)∧(∀ i,g i∈H)∧
      tally h≤ tally g∧(zbz H g).card < (zbz H h).card := by
  classical
  let A :=(Finset.univ \ H).filter (fun i=> h i=X)
  let B :=(Finset.univ \ H).filter (fun i=> h i=Y)
  have A_mem (i : V) : i∈A↔i∉H∧h i=X := by simp [A]
  have B_mem (i : V) : i∈B↔i∉H∧h i=Y := by simp [B]
  have hd : Disjoint A B :=Finset.disjoint_left.mpr (fun i hi hj=>
    hXY (((A_mem i).mp hi).2.symm.trans ((B_mem i).mp hj).2))
  let o :=zds A B hd
  have rge (i : V) : i∈Set.range o↔i∉H∧(h i=X∨h i=Y) := by
    simp only [o,zoN,A_mem,B_mem]
    tauto
  have old : colour h o X Y A.card=h :=
    zjJ h A B hd X Y (fun i hi=> ((A_mem i).mp hi).2)
      (fun i hi=> ((B_mem i).mp hi).2)
  have oi (j : Fin (A.card+B.card)) : o j∉H :=((rge _).mp ⟨j,rfl⟩).1
  have eH (z : V) (hz : z∈zbz H h) : z∈H := by
    obtain ⟨i,_,e⟩ :=(zfg H h z).mp hz
    rw [← e]
    exact hH i
  have hno (i : V) (j : Fin (A.card+B.card)) : h i≠o j :=
    fun e=> oi j (e ▸ hH i)
  have hXno (j : Fin (A.card+B.card)) : X≠o j :=fun e=> oi j (e ▸ eH X hX)
  have hYno (j : Fin (A.card+B.card)) : Y≠o j :=fun e=> oi j (e ▸ eH Y hY)
  have le :=zhL h o X Y hno hXno hYno A.card (by omega)
  rw [old] at le
  have finish (g : V → V) (keep drop : V) (hkdrop : keep≠drop)
      (hkeep : keep∈zbz H h) (hdrop : drop∈zbz H h)
      (hon : ∀ i,i∈Set.range o → g i=keep)
      (hoff : ∀ i,i∉Set.range o → g i=h i)
      (hsplit : drop=X∨drop=Y)
      (htally : tally h≤ tally g) :
      (∀ i∈H,g i=h i)∧(∀ i,g i∈H)∧
        tally h≤ tally g∧(zbz H g).card < (zbz H h).card := by
    refine ⟨?_,?_,htally,?_⟩
    · intro i hi
      exact hoff i (fun hr=> ((rge i).mp hr).1 hi)
    · intro i
      by_cases hr : i∈Set.range o
      · rw [hon i hr]
        exact eH keep hkeep
      · rw [hoff i hr]
        exact hH i
    · have sub : zbz H g ⊆ (zbz H h).erase drop := by
        intro z hz
        obtain ⟨i,hi,rfl⟩ :=(zfg H g z).mp hz
        by_cases hr : i∈Set.range o
        · rw [hon i hr]
          exact Finset.mem_erase.mpr ⟨hkdrop,hkeep⟩
        · rw [hoff i hr]
          refine Finset.mem_erase.mpr ⟨?_,(zfg H h _).mpr ⟨i,hi,rfl⟩⟩
          intro ee
          exact hr ((rge i).mpr ⟨hi,hsplit.imp (ee.trans ·) (ee.trans ·)⟩)
      exact lt_of_le_of_lt (Finset.card_mono sub) (Finset.card_erase_lt_of_mem hdrop)
  rcases le_max_iff.mp le with hl | hr
  · refine ⟨colour h o X Y 0,finish _ Y X (Ne.symm hXY) hY hX ?_ ?_ (Or.inl rfl) hl⟩
    · intro i hi
      exact (zfY h o X Y i hi).1
    · exact fun i hi=> zlE h o X Y 0 i hi
  · refine ⟨colour h o X Y (A.card+B.card),finish _ X Y hXY hX hY ?_ ?_ (Or.inr rfl) hr⟩
    · intro i hi
      exact (zfY h o X Y i hi).2
    · exact fun i hi=> zlE h o X Y _ i hi
theorem zgp (H : Finset V) (h : V → V) (hH : ∀ i,h i∈H) :
    ∃ g : V → V,(∀ i∈H,g i=h i)∧(∀ i,g i∈H)∧
      tally h≤ tally g∧(zbz H g).card≤1 := by
  classical
  let P (n : ℕ) := ∀ h' : V → V,(∀ i,h' i∈H) → (zbz H h').card=n → 
    ∃ g : V → V,(∀ i∈H,g i=h' i)∧(∀ i,g i∈H)∧
      tally h' ≤ tally g∧(zbz H g).card≤1
  have HP (n : ℕ) : P n := by
    induction n using Nat.strong_induction_on with
    | _ k ih=>
      intro h' hh' he
      by_cases hk : k≤1
      · exact ⟨h',fun _ _=> rfl,hh',le_rfl,he ▸ hk⟩
      · have hcard : 1 < (zbz H h').card := by omega
        obtain ⟨X,hX,Y,hY,hXY⟩ :=Finset.one_lt_card.mp hcard
        obtain ⟨g,ha,hb,hc,hd⟩ :=
          zje H h' hh' X Y hXY hX hY
        have hless : (zbz H g).card < k :=hd.trans_eq he
        obtain ⟨g',heq,hI,hIneq,hl⟩ :=ih _ hless g hb rfl
        exact ⟨g',fun i hi=> (heq i hi).trans (ha i hi),hI,hc.trans hIneq,hl⟩
  exact HP _ h hH rfl
end Colour
end Choices
end zaS
namespace zbS
open Function
variable {V : Type*}
theorem zfG [Finite V] (h : V → V) (hi : Set.InjOn h (Set.range h))
    (x : V) (hx : x∈Set.range h) : x∈periodicPts h := by
  let f : Set.range h → Set.range h :=fun y=> ⟨h y,⟨y,rfl⟩⟩
  have hf : Injective f :=fun a b e=> Subtype.ext (hi a.2 b.2 (congrArg Subtype.val e))
  have hff : (⟨x,hx⟩ : Set.range h)∈periodicPts f :=hf.mem_periodicPts _
  have semi : Semiconj (Subtype.val : Set.range h → V) f h :=fun _=> rfl
  obtain ⟨n,hn,he⟩ :=hff
  exact ⟨n,hn,he.map semi⟩
theorem zrH [Finite V] (h : V → V) (hi : Set.InjOn h (Set.range h))
    (nf : ∀ y,h y≠y) (x : V) (hx : x∈Set.range h)
    (hub : ∀ y∉Set.range h,h y=x∨h y∉Set.range (fun j : ℕ=> h^[j] x)) :
    ∃ M : ℕ,0 < M∧M+1=minimalPeriod h x∧
      let v :=fun j : ℕ=> h^[j] x
      (∀ ⦃i j⦄,i≤ M → j≤ M → v i=v j → i=j)∧
      (∀ j < M,h (v j)=v (j+1))∧
      (∀ j,0 < j → j≤ M → ∀ y,h y=v j → y=v (j-1))∧
      h (v M)=v 0 := by
  have hp :=zfG h hi x hx
  have pos :=(minimalPeriod_pos_iff_mem_periodicPts.mpr hp)
  have ne : minimalPeriod h x≠1 := by
    intro e
    have hh :=iterate_minimalPeriod (f:=h) (x:=x)
    rw [e,iterate_one] at hh
    exact nf x hh
  let M :=minimalPeriod h x - 1
  have he : M+1=minimalPeriod h x := by dsimp [M];omega
  refine ⟨M, by dsimp [M];omega,he,?_⟩
  dsimp only
  have inj (i j : ℕ) (hi' : i≤ M) (hj' : j≤ M) (e : h^[i] x=h^[j] x) : i=j :=
    (iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega) (by omega)).mp e
  have step (j : ℕ) : h (h^[j] x)=h^[j+1] x := by rw [iterate_succ_apply']
  have rge (j : ℕ) : h^[j] x∈Set.range h := by
    cases j with
    | zero=> exact hx
    | succ k=> exact ⟨h^[k] x,step k⟩
  refine ⟨?_,fun j _=> step j,?_,?_⟩
  · intro i j hi' hj' e
    exact inj i j hi' hj' e
  · intro j hj hjM y hy
    have yr : y∈Set.range h := by
      by_contra hyR
      rcases hub y hyR with H|H
      · have E : h^[j] x=h^[0] x :=hy.symm.trans H
        have z :=inj j 0 hjM (by omega) E
        omega
      · exact H ⟨j,hy.symm⟩
    apply hi yr (rge (j-1))
    rw [hy,step,show j-1+1=j by omega]
  · rw [step,he,iterate_minimalPeriod,iterate_zero_apply]
noncomputable def zdZ (h : V → V) (q v : V) : V → V := by
  classical
  exact fun x=> if x=q then v else h x
theorem znb (h : V → V) (q c v : V)
    (nf : ∀ x,h x≠x) (hi : Set.InjOn h (Set.range h))
    (hq : h q=c) (hc : h c=v) (qc : q≠c) (qv : q≠v)
    (only : ∀ y,h y=c → y=q) :
    let g :=zdZ h q v
    Set.range g=Set.range h \ {c} ∧(∀ x,g x≠x)∧Set.InjOn g (Set.range g) := by
  classical
  let g :=zdZ h q v
  have vc : v≠c :=hc ▸ nf c
  have eq : g q=v := by simp [g,zdZ]
  have other (x : V) (hx : x≠q) : g x=h x := by simp [g,zdZ,hx]
  have rg : Set.range g=Set.range h \ {c} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      by_cases ey : y=q
      · subst y;rw [eq]; exact ⟨⟨c,hc⟩,vc⟩
      · rw [other y ey]; exact ⟨⟨y,rfl⟩,fun e=> ey (only y e)⟩
    · rintro ⟨⟨y,hy⟩,hx⟩
      have neq : y≠q :=fun e=> hx (hy.symm.trans (e ▸ hq))
      exact ⟨y,(other y neq).trans hy⟩
  refine ⟨rg,?_,?_⟩
  · intro x
    change g x≠x
    by_cases e : x=q
    · subst x;rw [eq]; exact qv.symm
    · rw [other x e]; exact nf x
  · intro x hx y hy e
    change x∈Set.range g at hx
    change y∈Set.range g at hy
    change g x=g y at e
    have hx' :=rg ▸ hx
    have hy' :=rg ▸ hy
    by_cases ex : x=q <;> by_cases ey : y=q
    · exact ex.trans ey.symm
    · subst x;rw [eq,other y ey] at e
      exact False.elim (hy'.2 (hi hy'.1 ⟨q,hq⟩ (e.symm.trans hc.symm)))
    · subst y;rw [eq,other x ex] at e
      exact False.elim (hx'.2 (hi hx'.1 ⟨q,hq⟩ (e.trans hc.symm)))
    · rw [other x ex,other y ey] at e
      exact hi hx'.1 hy'.1 e
theorem zdn (h : V → V) (x : V) (hx : x∈periodicPts h)
    (y : V) (hy : y∈Set.range (fun j : ℕ=> h^[j] x)) :
    Set.range (fun j : ℕ=> h^[j] x)=Set.range (fun j : ℕ=> h^[j] y) := by
  obtain ⟨j,rfl⟩ :=hy
  obtain ⟨d,hd,ep⟩ :=hx
  have hpos : j≤ d*j :=Nat.le_mul_of_pos_left _ hd
  have rev : h^[d*j-j] (h^[j] x)=x := by
    rw [← iterate_add_apply,show d*j-j+j=d*j by omega]
    exact (ep.mul_const j).eq
  ext z
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k+(d*j-j), by dsimp only;rw [iterate_add_apply,rev]⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k+j,iterate_add_apply h k j x⟩
theorem zpn [Finite V] (h : V → V) (hi : Set.InjOn h (Set.range h))
    (x : V) (hx : x∈Set.range h) (b : V) (conc : ∀ y∉Set.range h,h y=b) :
    ∃ u∈Set.range h,
      Set.range (fun j : ℕ=> h^[j] x)=Set.range (fun j : ℕ=> h^[j] u)∧
      ∀ y∉Set.range h,h y=u∨h y∉Set.range (fun j : ℕ=> h^[j] u) := by
  by_cases hb : b∈Set.range (fun j : ℕ=> h^[j] x)
  · refine ⟨b,?_,zdn h x (zfG h hi x hx) b hb,?_⟩
    · obtain ⟨j,rfl⟩ :=hb
      cases j with
      | zero=> exact hx
      | succ k=> exact ⟨h^[k] x, by dsimp only;rw [iterate_succ_apply']⟩
    · exact fun y hy=> Or.inl (conc y hy)
  · refine ⟨x,hx,rfl,fun y hy=> Or.inr ?_⟩
    rw [conc y hy]
    exact hb
noncomputable def zeZ (h : V → V) (p q : V) : V → V := by
  classical
  exact fun x=> if h x=q then p else h x
theorem zjE (h : V → V) (p q c v : V)
    (nf : ∀ x,h x≠x) (hi : Set.InjOn h (Set.range h))
    (hp : h p=v) (hq : h q=c) (hc : h c=q)
    (pc : p≠c) (pq : p≠q) (qc : q≠c) (qv : q≠v) (cv : c≠v)
    (pR : p∈Set.range h) (only : ∀ x,h x=c → x=q) :
    let g :=zeZ (zdZ h q v) p q
    Set.range g=Set.range h \ ({q,c} : Set V)∧
    (∀ x,g x≠x)∧Set.InjOn g (Set.range g) := by
  classical
  let f :=zdZ h q v
  let g :=zeZ f p q
  have fq : f q=v := by simp [f,zdZ]
  have ff (x : V) (hx : x≠q) : f x=h x := by simp [f,zdZ,hx]
  have fr : Set.range f=Set.range h \ {c} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      by_cases e : y=q
      · subst y;rw [fq]; exact ⟨⟨p,hp⟩,cv.symm⟩
      · rw [ff y e]; exact ⟨⟨y,rfl⟩,fun H=> e (only y H)⟩
    · rintro ⟨⟨y,hy⟩,hx⟩
      have e : y≠q :=fun H=> hx (hy.symm.trans (H ▸ hq))
      exact ⟨y,(ff y e).trans hy⟩
  have pr' : p∈Set.range f :=fr.symm ▸ (show p∈Set.range h \ {c} from ⟨pR,pc⟩)
  have gc (x : V) (e : f x=q) : g x=p := by simp [g,zeZ,e]
  have ge (x : V) (e : f x≠q) : g x=f x := by simp [g,zeZ,e]
  have rg : Set.range g=Set.range h \ ({q,c} : Set V) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      by_cases e : f y=q
      · rw [gc y e]; exact ⟨pR, by simp [pq,pc]⟩
      · rw [ge y e]
        have hx :=fr ▸ (show f y∈Set.range f from ⟨y,rfl⟩)
        exact ⟨hx.1, by simpa [e] using hx.2⟩
    · rintro ⟨hx,hnot⟩
      have hn : x≠q∧x≠c := by simpa using hnot
      obtain ⟨y,hy⟩ :=fr.symm ▸ (show x∈Set.range h \ {c} from ⟨hx,hn.2⟩)
      exact ⟨y,(ge y (fun H=> hn.1 (hy.symm.trans H))).trans hy⟩
  have changeHead (x : V) (hx : x∈Set.range g) : g x=h x := by
    have hh :=rg ▸ hx
    have hn : x≠q∧x≠c := by simpa using hh.2
    have hfx :=ff x hn.1
    have hno : h x≠q :=fun E=> hn.2 (hi hh.1 ⟨q,hq⟩ (E.trans hc.symm))
    exact (ge x (hfx.symm ▸ hno)).trans hfx
  change Set.range g=_∧(∀ x,g x≠x)∧Set.InjOn g (Set.range g)
  refine ⟨rg,?_,?_⟩
  · intro x
    by_cases e : f x=q
    · rw [gc x e]
      intro E
      subst x
      exact qv (e.symm.trans ((ff p pq).trans hp))
    · rw [ge x e]
      by_cases E : x=q
      · subst x;rw [fq]; exact qv.symm
      · rw [ff x E]; exact nf x
  · intro x hx y hy E
    exact hi (rg ▸ hx).1 (rg ▸ hy).1 ((changeHead x hx).symm.trans (E.trans (changeHead y hy)))
end zbS
namespace zaa
open Function Finset
open zbS
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem zjj (h : V → V) :
    zaS.tally h=(Nat.card (zaD h) : ℤ) := by
  classical
  let E : zaD h ≃ {f : V → V//zaS.zaD h f∧
      (zaS.graph f).Connected} :=
    Equiv.subtypeEquivRight (fun f=> by
      change ((graph f).Connected∧ ∀ i,f i≠i∧f i≠h i)↔
        (∀ i,f i≠i∧f i≠h i)∧(graph f).Connected
      exact and_comm)
  rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold zaS.tally
  simp only [Finset.sum_boole]
theorem zgZ (h : V → V) (hi : Set.InjOn h (Set.range h))
    (x : V) (hx : x∈Set.range h) :
    ∃ y∈Set.range h,h y=x := by
  let f : (Set.range h) → (Set.range h) :=fun y=> ⟨h y,⟨y,rfl⟩⟩
  have fi : Injective f :=fun a b eq=> Subtype.ext (hi a.2 b.2 (congrArg Subtype.val eq))
  obtain ⟨y,hy⟩ :=Finite.surjective_of_injective fi ⟨x,hx⟩
  exact ⟨y,y.2,congrArg Subtype.val hy⟩
theorem zjs [Nonempty V] (h : V → V)
    (nf : ∀ x,h x≠x) (hi : Set.InjOn h (Set.range h)) :
    ∃ g : V → V, ∃ b : V,
      (∀ x∈Set.range h,g x=h x)∧Set.range g=Set.range h∧
      (∀ x,g x≠x)∧Set.InjOn g (Set.range g)∧
      (∀ x∉Set.range g,g x=b)∧Nat.card (zaD h)≤ Nat.card (zaD g) := by
  classical
  let H :=(univ : Finset V).filter (fun x=> x∈Set.range h)
  have hH (x : V) : x∈H↔x∈Set.range h := by simp [H]
  obtain ⟨g,agree,inH,le,only⟩ :=
    zaS.zgp H h (fun x=> (hH _).mpr ⟨x,rfl⟩)
  have rg : Set.range g=Set.range h := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (hH _).mp (inH y)
    · intro hx
      obtain ⟨y,hy,he⟩ :=zgZ h hi x hx
      exact ⟨y,(agree y ((hH _).mpr hy)).trans he⟩
  have same (x : V) (hx : x∈Set.range h) : g x=h x :=agree x ((hH _).mpr hx)
  have nfg (x : V) : g x≠x := by
    by_cases hx : x∈Set.range h
    · rw [same x hx]; exact nf x
    · intro he; exact hx ((hH _).mp (he ▸ inH x))
  have gi : Set.InjOn g (Set.range g) := by
    rw [rg]
    intro x hx y hy e
    exact hi hx hy ((same x hx).symm.trans (e.trans (same y hy)))
  rw [zjj,zjj] at le
  have L :=Int.ofNat_le.mp le
  by_cases hn : ∃ x,x∉Set.range g
  · obtain ⟨x,hx⟩ :=hn
    have h_leaf (y : V) (hy : y∉Set.range g) :
        g y∈zaS.zbz H g :=
      (zaS.zfg H g _).mpr
        ⟨y,fun H' => hy (rg.symm ▸ (hH _).mp H'),rfl⟩
    refine ⟨g,g x,same,rg,nfg,gi,fun y hy=> ?_,L⟩
    exact Finset.card_le_one.mp only _ (h_leaf _ hy) _ (h_leaf _ hx)
  · exact ⟨g,Classical.choice inferInstance,same,rg,nfg,gi,
      fun x hx=> False.elim (hn ⟨x,hx⟩),L⟩
theorem zjk (h : V → V) (q v : V) : fill h q v=zdZ h q v := by
 classical
 funext x
 by_cases H : x=q <;> simp [fill,zdZ,H]
theorem ziv [Nonempty V] (h : V → V) (x : V) (M : ℕ) (hM : 3≤ M)
    (not5 : M≠4) (hi : Set.InjOn h (Set.range h)) (nf : ∀ x,h x≠x)
    (vinj : ∀ ⦃i j⦄,i≤ M → j≤ M → h^[i] x=h^[j] x → i=j)
    (vh : ∀ j < M,h (h^[j] x)=h^[j+1] x)
    (vp : ∀ j,0 < j → j≤ M → ∀ y,h y=h^[j] x → y=h^[j-1] x)
    (close : h (h^[M] x)=x) :
    ∃ g : V → V, ∃ c : V,c∈Set.range h∧
      Set.range g=Set.range h \ {c} ∧(∀ x,g x≠x)∧Set.InjOn g (Set.range g)∧
      Nat.card (zaD h)≤ Nat.card (zaD g) := by
  let v :=fun j : ℕ=> h^[j] x
  let c :=v M
  let q :=v (M-1)
  let g :=zdZ h q x
  have rQ : h q=c := by
    dsimp [q,c,v]
    simpa only [show M-1+1=M by omega] using vh (M-1) (by omega)
  have only : ∀ y,h y=c → y=q :=vp M (by omega) le_rfl
  have qx : q≠x :=fun E=> by
    have EE : v (M-1)=v 0 :=E
    have :=vinj (by omega) (by omega) EE
    omega
  have qc : q≠c :=fun E=> by
    have EE : v (M-1)=v M :=E
    have :=vinj (by omega) (by omega) EE
    omega
  have st :=znb h q c x nf hi rQ close qc qx only
  refine ⟨g,c,⟨q,rQ⟩,st.1,st.2.1,st.2.2,?_⟩
  change Nat.card (zaD h)≤ Nat.card (zaD (zdZ h q x))
  rw [← zjk]
  by_cases p : M%2=0
  · have e : M=2*(M/2-1)+2 := by omega
    have r : 2≤ M/2-1 := by omega
    have z :=shorten_odd_cycle h v (M/2-1) r
    rw [← e] at z
    simpa only [show 2*(M/2-1)+1=M-1 by omega,q,v,iterate_zero_apply] using z vinj vh vp close
  · have e : M=2*(M/2)+1 := by omega
    have r : 0 < M/2 := by omega
    have z :=shorten_even_cycle h v (M/2) r
    rw [← e] at z
    simpa only [show 2*(M/2)=M-1 by omega,q,v,iterate_zero_apply] using z vinj vh vp close
end zaa
namespace zaa
open Function Finset
open zbS
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def zdd (h : V → V) : ℕ := by
  classical
  exact ((univ : Finset V).filter (· ∈Set.range h)).card
theorem zqV {g h : V → V} (c : V) (hc : c∈Set.range h)
    (rg : Set.range g=Set.range h \ {c}) : zdd g < zdd h := by
  classical
  unfold zdd
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx
    have H : x∈Set.range g := by simpa using hx
    exact mem_filter.mpr ⟨mem_univ _,(rg ▸ H).1⟩
  · intro E
    have H : c∈((univ : Finset V).filter (·∈Set.range g)) :=E.symm ▸ (mem_filter.mpr ⟨mem_univ _,hc⟩)
    have H' : c∈Set.range g := by simpa using H
    exact (rg ▸ H').2 rfl
end zaa
namespace zaa
open Function Finset
open zbS
variable {V : Type*} [Fintype V] [DecidableEq V]
def zex (V : Type*) [Fintype V] : Prop :=
  ∀ (h : V → V) (a b : V),(∀ i,h i≠i) → 
    a∈Set.range h → b∈Set.range h → a≠b → h a=h b → 
    Nat.card (zaD h)≤ Nat.card (zaD (zeZ h a b))
theorem zng {g h : V → V} (c q : V) (hc : c∈Set.range h)
    (rg : Set.range g=Set.range h \ ({q,c} : Set V)) : zdd g < zdd h := by
  classical
  unfold zdd
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx
    have H : x∈Set.range g := by simpa using hx
    exact mem_filter.mpr ⟨mem_univ _,(rg ▸ H).1⟩
  · intro E
    have H : c∈((univ : Finset V).filter (·∈Set.range g)) :=
      E.symm ▸ (mem_filter.mpr ⟨mem_univ _,hc⟩)
    have H' : c∈Set.range g := by simpa using H
    exact (rg ▸ H').2 (Set.mem_insert_of_mem _ rfl)
theorem zjq [Nonempty V] (h : V → V) (x q c : V) (M : ℕ) (hM : 0 < M)
    (merge : zex V)
    (nf : ∀ x,h x≠x) (hi : Set.InjOn h (Set.range h))
    (qc : q≠c) (hqc : h q=c) (hcq : h c=q)
    (vinj : ∀ ⦃i j⦄,i≤ M → j≤ M → h^[i] x=h^[j] x → i=j)
    (vh : ∀ j < M,h (h^[j] x)=h^[j+1] x)
    (vp : ∀ j,0 < j → j≤ M → ∀ y,h y=h^[j] x → y=h^[j-1] x)
    (close : h (h^[M] x)=x)
    (qOut : q∉Set.range (fun i : ℕ=> h^[i] x))
    (cOut : c∉Set.range (fun i : ℕ=> h^[i] x))
    (only : ∀ y,h y=c → y=q) :
    ∃ g : V → V,zdd g < zdd h∧
      (∀ x,g x≠x)∧Set.InjOn g (Set.range g)∧
      Nat.card (zaD h)≤ Nat.card (zaD g) := by
  let v :=fun j : ℕ=> h^[j] x
  let p :=v M
  let f :=zdZ h q x
  let g :=zeZ f p q
  have qa (j : ℕ) : q≠v j :=fun E=> qOut ⟨j,E.symm⟩
  have ca (j : ℕ) : c≠v j :=fun E=> cOut ⟨j,E.symm⟩
  have qx : q≠x :=qa 0
  have cx : c≠x :=ca 0
  have pq : p≠q :=(qa M).symm
  have pc : p≠c :=(ca M).symm
  have pR : p∈Set.range h := by
    refine ⟨v (M-1),?_⟩
    simpa only [show M-1+1=M by omega] using vh (M-1) (by omega)
  have step :=zrZ h v M q c hM qc hqc hcq vinj
    (fun j _=> qa j) (fun j _=> ca j) vh vp close only
  rw [zjk] at step
  have fq : f q=x := by simp [f,zdZ]
  have ff (y : V) (hy : y≠q) : f y=h y := by simp [f,zdZ,hy]
  have nfF (y : V) : f y≠y := by
    by_cases e : y=q
    · subst y;rw [fq]; exact qx.symm
    · rw [ff _ e]; exact nf _
  have pF : p∈Set.range f := by
    obtain ⟨y,hy⟩ :=pR
    exact ⟨y,(ff y (fun E=> pc (hy.symm.trans (E ▸ hqc)))).trans hy⟩
  have qF : q∈Set.range f :=⟨c,(ff c qc.symm).trans hcq⟩
  have dia : f p=f q :=((ff p pq).trans close).trans fq.symm
  have z :=zjE h p q c x nf hi close hqc hcq pc pq qc qx cx pR only
  exact ⟨g,zng c q ⟨q,hqc⟩ z.1,z.2.1,z.2.2,step.trans (merge f p q nfF pF qF pq dia)⟩
theorem zrq [Nonempty V] (h : V → V)
    (hFree : ∀ x,h x≠x) (hI : Set.InjOn h (Set.range h)) (b : V)
    (hub : ∀ x∉Set.range h,h x=b) (q0 x : V)
    (period : minimalPeriod h q0=2) (xR : x∈Set.range h)
    (ne1 : x≠q0) (ne2 : x≠h q0) (merge : zex V) :
    ∃ g : V → V,zdd g < zdd h∧
      (∀ x,g x≠x)∧Set.InjOn g (Set.range g)∧
      Nat.card (zaD h)≤ Nat.card (zaD g) := by
  have base : h (h q0)=q0 := by
    have E :=iterate_minimalPeriod (f:=h) (x:=q0)
    rw [period] at E
    exact E
  let q :=if b=h q0 then h q0 else q0
  let c :=h q
  have Q (j : ℕ) : h^[j] q0=q0∨h^[j] q0=h q0 := by
    rw [← iterate_mod_minimalPeriod_eq,period]
    have jlt : j%2<2 :=Nat.mod_lt _ (by decide)
    interval_cases h' : j%2 <;> simp_all
  have qc : q≠c :=(hFree q).symm
  have cq : h c=q := by
    dsimp [q,c]
    split <;> simp [base]
  have cb : c≠b := by
    dsimp [q,c]
    split
    · rename_i bb;rw [base]; exact fun E=> hFree q0 (bb.symm.trans E.symm)
    · rename_i bb; exact fun H=> bb H.symm
  have only (y : V) (hy : h y=c) : y=q := by
    have yR : y∈Set.range h := by
      by_contra e
      exact cb (hy.symm.trans (hub y e))
    exact hI yR ⟨c,cq⟩ hy
  obtain ⟨u,uR,orb,uHub⟩ :=zpn h hI x xR b hub
  have noPair (y : V) (hy : y=q0∨y=h q0) : y∉Set.range (fun j : ℕ=> h^[j] u) := by
    intro H
    have Hp : y∈Set.range (fun j : ℕ=> h^[j] q0) :=
      hy.elim (fun E=> ⟨0,E.symm⟩) (fun E=> ⟨1,E.symm⟩)
    have pp : q0∈periodicPts h :=⟨2, by decide,base⟩
    have h1 :=zdn h u (zfG h hI u uR) y H
    have h2 :=zdn h q0 pp y Hp
    have X : x∈Set.range (fun j : ℕ=> h^[j] q0) :=
      (orb.trans (h1.trans h2.symm)) ▸ ⟨0,rfl⟩
    obtain ⟨j,ej⟩ :=X
    exact (Q j).elim (fun H=> ne1 (ej.symm.trans H)) (fun H=> ne2 (ej.symm.trans H))
  have qOut : q∉Set.range (fun j : ℕ=> h^[j] u) := by
    apply noPair
    dsimp [q]
    split <;> simp
  have cOut : c∉Set.range (fun j : ℕ=> h^[j] u) := by
    apply noPair
    dsimp [q,c]
    split <;> simp [base]
  obtain ⟨M,hM,_,J,H,I,K⟩ :=zrH h hI hFree u uR uHub
  exact zjq h u q c M hM merge hFree hI qc rfl cq J H I K qOut cOut only
end zaa
namespace zaa
open Function Finset
open zbS
variable {V : Type*} [Fintype V] [DecidableEq V]
def zfU (h : V → V) : Prop :=
  (∀ x∈Set.range h,minimalPeriod h x=2∨minimalPeriod h x=3∨minimalPeriod h x=5)∧
  (∀ q∈Set.range h,minimalPeriod h q=2 → ∀ x∈Set.range h,x=q∨x=h q)
theorem stable_cycles [Nonempty V] (h : V → V) (merge : zex V)
    (nf : ∀ x,h x≠x) (hi : Set.InjOn h (Set.range h)) :
    ∃ g : V → V, ∃ b : V,(∀ x,g x≠x)∧Set.InjOn g (Set.range g)∧
      (∀ x∉Set.range g,g x=b)∧zfU g∧
      Nat.card (zaD h)≤ Nat.card (zaD g) := by
  classical
  let P (k : ℕ) := ∀ h : V → V,zdd h=k → (∀ x,h x≠x) → Set.InjOn h (Set.range h) → 
    ∃ g : V → V, ∃ b : V,(∀ x,g x≠x)∧Set.InjOn g (Set.range g)∧
      (∀ x∉Set.range g,g x=b)∧zfU g∧
      Nat.card (zaD h)≤ Nat.card (zaD g)
  have T (k : ℕ) : P k := by
    induction k using Nat.strong_induction_on with
    | _ k ih=>
      intro h kH nf hi
      obtain ⟨g,b,_,rg,ng,ig,hub,le⟩ :=zjs h nf hi
      have kG : zdd g=k := by simpa [zdd,rg] using kH
      have red (f : V → V) (lt : zdd f < zdd g)
          (nf' : ∀ x,f x≠x) (iF : Set.InjOn f (Set.range f))
          (lF : Nat.card (zaD g)≤ Nat.card (zaD f)) :
          ∃ g' : V → V, ∃ b : V,(∀ x,g' x≠x)∧Set.InjOn g' (Set.range g')∧
            (∀ x∉Set.range g',g' x=b)∧zfU g' ∧
            Nat.card (zaD h)≤ Nat.card (zaD g') := by
        obtain ⟨r,a,nr,ir,ar,periods,fin⟩ :=ih _ (lt.trans_eq kG) f rfl nf' iF
        exact ⟨r,a,nr,ir,ar,periods,le.trans (lF.trans fin)⟩
      by_cases good : ∀ x∈Set.range g,minimalPeriod g x=2∨minimalPeriod g x=3∨minimalPeriod g x=5
      · by_cases rest : ∀ q∈Set.range g,minimalPeriod g q=2 → ∀ x∈Set.range g,x=q∨x=g q
        · exact ⟨g,b,ng,ig,hub,⟨good,rest⟩,le⟩
        · push_neg at rest
          obtain ⟨q,hq,hq2,x,hx,xq,xc⟩ :=rest
          obtain ⟨f,lt,fN,fI,fL⟩ :=zrq g ng ig b hub q x hq2 hx xq xc merge
          exact red f lt fN fI fL
      · push_neg at good
        obtain ⟨x,hx,n2,n3,n5⟩ :=good
        obtain ⟨u,hu,horbit,huc⟩ :=zpn g ig x hx b hub
        have hxU : x∈Set.range (fun j : ℕ=> g^[j] u) :=horbit ▸ ⟨0,rfl⟩
        obtain ⟨j,hj⟩ :=hxU
        have same : minimalPeriod g x=minimalPeriod g u := by
          rw [← hj]
          exact minimalPeriod_apply_iterate (zfG g ig u hu) j
        obtain ⟨M,Mpos,hM,I,H,J,K⟩ :=zrH g ig ng u hu huc
        have three : 3≤ M := by omega
        have four : M≠4 := by omega
        obtain ⟨f,c,hc,rf,nf',iF,lF⟩ :=ziv g u M three four ig ng I H J K
        exact red f (zqV c hc rf) nf' iF lF
  exact T _ h rfl nf hi
end zaa
namespace zaa
open OMA.S_oeis_a359628 Finset
open zbS
theorem zcS {n : ℕ} (h : Fin n → Fin n) :
    countConn (fun i=> (Finset.univ.erase i).erase (h i))=Nat.card (zaD h) := by
  classical
  rw [Harrary.card_witness]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro f
  change ((∀ i,f i∈(Finset.univ.erase i).erase (h i))∧(funGraph f).Connected)↔
    ((graph f).Connected∧ ∀ i,f i≠i∧f i≠h i)
  have ee : funGraph f=graph f :=rfl
  simp only [ee,Finset.mem_erase,Finset.mem_univ,and_true]
  exact and_comm.trans (and_congr_right fun _=> forall_congr' fun _=> and_comm)
theorem znT {n : ℕ} (hn : 2 < n) : zex (Fin n) := by
 classical
 intro h p q nf hp hq pq e
 have H :=OMA.a359628_checked_H1 n hn h p q nf hp hq pq e
 rw [zcS,zcS] at H
 have E : zeZ h p q=(fun i=> if h i=q then p else h i) := by
   funext i
   by_cases Q : h i=q <;> simp [zeZ,Q]
 rw [E]
 exact H
private noncomputable def cutRows {n : ℕ} (r : Fin n → Finset (Fin n)) : ℤ := by
  classical
  exact ∑ P ∈ ((Finset.univ : Finset (Finset (Fin n))).filter
    (fun S => S.Nonempty ∧ S ≠ Finset.univ)).powerset,
    (-1 : ℤ)^P.card * ∏ i : Fin n,
    (((r i).filter fun j => ∀ S∈P, i∈S ↔ j∈S).card : ℤ)
private theorem ceq {n : ℕ} (r : Fin n → Finset (Fin n)) (z : Fin n) :
  cutRows r=(countConn r:ℤ) := by
  classical
  refine Eq.trans ?_ (Harrary.cutCount_eq r z)
  unfold cutRows
  apply Finset.sum_congr
  · apply congrArg Finset.powerset
    exact Finset.filter_congr (fun _ _=> Iff.rfl)
  · intro P _
    apply congrArg ((-1:ℤ)^P.card * ·)
    apply Finset.prod_congr rfl
    intro i _
    apply congrArg (fun s : Finset (Fin n)=> (s.card:ℤ))
    exact Finset.filter_congr (fun _ _=> Iff.rfl)
set_option maxHeartbeats 2000000 in
theorem close_H2_from_stable (last :
    ∀ n : ℕ,2 < n → ∀ (h : Fin n → Fin n) (b : Fin n),
      (∀ x,h x≠x) → Set.InjOn h (Set.range h) → 
      (∀ x∉Set.range h,h x=b) → zfU h → 
      Nat.card (zaD h)≤ A000435 (n-1)*(n-2)) :
    OMA.R_oeis_a359628_R1.H2 := by
  classical
  intro n hn h nf hi
  letI : Nonempty (Fin n) :=⟨⟨0, by omega⟩⟩
  let row (i : Fin n) :=(Finset.univ.erase i).erase (h i)
  have C : cutRows row = (countConn row : ℤ) :=
    ceq row ⟨0, by omega⟩
  have ee : countConn row=Nat.card (zaD h) := zcS h
  rw [ee] at C
  obtain ⟨g,b,ng,ig,hub,periods,hg⟩ := stable_cycles h (znT hn) nf hi
  have E :
    (∑ P∈((univ : Finset (Finset (Fin n))).filter fun S=> S.Nonempty∧S≠univ).powerset,
      (-1:ℤ)^P.card*∏ i : Fin n,(((row i).filter fun j=> ∀ S∈P,i∈S↔j∈S).card:ℤ))=cutRows row := by
    unfold cutRows
    apply Finset.sum_congr rfl
    intro P _
    apply congrArg ((-1:ℤ)^P.card * ·)
    apply Finset.prod_congr rfl
    intro i _
    apply congrArg (fun s : Finset (Fin n)=> (s.card:ℤ))
    exact Finset.filter_congr (fun _ _=> Iff.rfl)
  dsimp only
  exact E.trans_le (C.trans_le (Int.ofNat_le.mpr (hg.trans (last n hn g b ng ig hub periods))))

end zaa
namespace zaa
open OMA.S_oeis_a359628 Finset
def starForbidden {m : ℕ} (u : Fin m) : Fin (m+1) → Fin (m+1) :=
  Fin.cases u.succ (fun _=> 0)
def triangleForbidden {m : ℕ} (u x : Fin m) : Fin (m+1) → Fin (m+1) :=
  Fin.cases u.succ (fun j=> if j=u then x.succ else 0)
private def zsk {m : ℕ} (u : Fin m) : Fin (m+1) → Finset (Fin (m+1)) :=
  Fin.cases ((Finset.univ.erase u).map (Fin.succEmb m))
   (fun v=> (Finset.univ.erase v).map (Fin.succEmb m))
private def zkA {m : ℕ} (u x : Fin m) : Fin (m+1) → Finset (Fin (m+1)) :=
  Fin.cases ((Finset.univ.erase u).map (Fin.succEmb m))
   (fun v=> if v=u then insert 0 (((Finset.univ.erase u).erase x).map (Fin.succEmb m))
       else (Finset.univ.erase v).map (Fin.succEmb m))
theorem zlQ {m : ℕ} (u : Fin m) :
    Nat.card (zaD (starForbidden u))=A000435 m*(m-1) := by
  classical
  rw [← zcS]
  have e : (fun i=> (univ.erase i).erase (starForbidden u i))=zsk u := by
    funext i
    ext j
    induction i using Fin.cases <;> induction j using Fin.cases <;> simp [starForbidden,zsk]
  rw [e]
  exact Harrary.sharp_star u
theorem zhT {m : ℕ} (u x : Fin m) (hx : u≠x) :
    Nat.card (zaD (triangleForbidden u x))=A000435 m*(m-1) := by
  classical
  rw [← zcS]
  have e : (fun i=> (univ.erase i).erase (triangleForbidden u x i))=zkA u x := by
    funext i
    ext j
    induction i using Fin.cases with
    | zero=> induction j using Fin.cases <;> simp [triangleForbidden,zkA]
    | succ i=>
      by_cases h : i=u <;> induction j using Fin.cases <;>
        simp [triangleForbidden,zkA,h,and_comm,Ne.symm (Fin.succ_ne_zero u),Ne.symm (Fin.succ_ne_zero x)]
  rw [e]
  exact Harrary.sharp_triangle u x hx
end zaa
namespace zaa
open Function
variable {U V : Type*}
def zei (e : U ≃ V) (f : U → U) (x : V) :=e (f (e.symm x))
theorem zfq (e : U ≃ V) (f : U → U) (x : U) (k : ℕ) :
    ((zei e f)^[k]) (e x)=e ((f^[k]) x) := by
  induction k with
  | zero=> rfl
  | succ k ih=> rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,zei,e.symm_apply_apply]
theorem zhW (e : U ≃ V) (f : U → U) (x y : U) :
    (graph (zei e f)).Reachable (e x) (e y)↔(graph f).Reachable x y := by
  rw [zca,zca]
  constructor <;> rintro ⟨i,j,h⟩
  · rw [zfq,zfq] at h
    exact ⟨i,j,e.injective h⟩
  · exact ⟨i,j, by rw [zfq,zfq,h]⟩
theorem zoj (e : U ≃ V) [Nonempty U] [Nonempty V] (f : U → U) :
    (graph (zei e f)).Connected↔(graph f).Connected := by
  constructor
  · intro H
    exact SimpleGraph.Connected.mk fun x y=> (zhW e f x y).mp (H (e x) (e y))
  · intro H
    apply SimpleGraph.Connected.mk
    intro x y
    obtain ⟨u,rfl⟩ :=e.surjective x
    obtain ⟨v,rfl⟩ :=e.surjective y
    exact (zhW e f u v).mpr (H u v)
theorem zoH (e : U ≃ V) (f : U → U) : zei e.symm (zei e f)=f := by
 funext x
 simp [zei]
theorem zsd (e : U ≃ V) [Nonempty U] [Nonempty V] (f h : U → U) :
    ((graph (zei e f)).Connected∧ ∀ i,zei e f i≠i∧zei e f i≠zei e h i)↔
    ((graph f).Connected∧ ∀ i,f i≠i∧f i≠h i) := by
  rw [zoj]
  constructor
  · rintro ⟨hc,hA⟩
    refine ⟨hc,fun i=> ?_⟩
    simpa [zei] using hA (e i)
  · rintro ⟨hc,hA⟩
    refine ⟨hc,fun j=> ?_⟩
    obtain ⟨i,rfl⟩ :=e.surjective j
    simpa [zei] using hA i
theorem zph (e : U ≃ V) [Nonempty U] [Nonempty V] (h : U → U) :
    Nat.card (zaD h)=Nat.card (zaD (zei e h)) := by
  let E : (U → U) ≃ (V → V) :=
    ⟨zei e,zei e.symm,zoH e,zoH e.symm⟩
  exact Nat.card_congr (Equiv.subtypeEquiv E (fun f=> (zsd e f h).symm))
end zaa
namespace zaa
open Function
variable {U V : Type*}
theorem allowed_semiconj (e : U ≃ V) [Nonempty U] [Nonempty V]
    (f : U → U) (g : V → V) (h : Semiconj e f g) :
    Nat.card (zaD f)=Nat.card (zaD g) := by
  have E : zei e f=g := by
    funext x
    obtain ⟨y,rfl⟩ :=e.surjective x
    simpa [zei] using h y
  rw [← E]
  exact zph e f
end zaa
namespace zad
open Function
def uGraph {V : Type*} (f : V → V) : SimpleGraph V :=
  SimpleGraph.fromRel (fun a b=> f a=b)
def Join {V : Type*} (f : V → V) (x y : V) : Prop :=
  ∃ a b : ℕ,f^[a] x=f^[b] y
theorem zfN {V : Type*} (f : V → V) (x : V) : Join f x x :=
  ⟨0,0,rfl⟩
theorem zkm {V : Type*} {f : V → V} {x y : V} : Join f x y → Join f y x
  | ⟨a,b,e⟩=> ⟨b,a,e.symm⟩
theorem zeQ {V : Type*} {f : V → V} {x y z : V}
    (h : Join f x y) (h' : Join f y z) : Join f x z := by
  rcases h with ⟨a,b,e⟩
  rcases h' with ⟨c,d,g⟩
  refine ⟨c+a,b+d,?_⟩
  calc
    f^[c+a] x=f^[c] (f^[a] x) :=Function.iterate_add_apply f c a x
    _=f^[c] (f^[b] y) :=congrArg (f^[c]) e
    _=f^[c+b] y :=(Function.iterate_add_apply f c b y).symm
    _=f^[b+c] y := by rw [Nat.add_comm c b]
    _=f^[b] (f^[c] y) :=Function.iterate_add_apply f b c y
    _=f^[b] (f^[d] z) :=congrArg (f^[b]) g
    _=f^[b+d] z :=(Function.iterate_add_apply f b d z).symm
theorem zfT {V : Type*} (f : V → V) (x : V) : Join f x (f x) :=
  ⟨1,0,rfl⟩
theorem zfd {V : Type*} {f : V → V} {x y : V}
    (h : (uGraph f).Adj x y) : Join f x y := by
  obtain ⟨_,e|e⟩ :=(SimpleGraph.fromRel_adj _ _ _).1 h
  · exact e ▸ zfT f x
  · exact e ▸ zkm (zfT f y)
theorem zaP {V : Type*} {f : V → V} {x y : V}
    (h : (uGraph f).Reachable x y) : Join f x y := by
  obtain ⟨w⟩ :=h
  induction w with
  | nil=> exact zfN _ _
  | cons h w ih=> exact zeQ (zfd h) ih
theorem zau {V : Type*} (f : V → V) (x : V) :
    (uGraph f).Reachable x (f x) := by
  by_cases e : x=f x
  · rw [←e]
  · exact (SimpleGraph.Adj.reachable (by
      exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨e,Or.inl rfl⟩ : (uGraph f).Adj x (f x)))
theorem zaA {V : Type*} (f : V → V) (x : V) (k : ℕ) :
    (uGraph f).Reachable x (f^[k] x) := by
  induction k with
  | zero=> rfl
  | succ k ih=>
    rw [Function.iterate_succ_apply']
    exact ih.trans (zau f _)
theorem zec {V : Type*} {f : V → V} {x y : V} (h : Join f x y) :
    (uGraph f).Reachable x y := by
  obtain ⟨a,b,e⟩ :=h
  exact (zaA f x a).trans (e ▸ (zaA f y b).symm)
theorem zca {V : Type*} (f : V → V) (x y : V) :
    (uGraph f).Reachable x y↔Join f x y :=
  ⟨zaP,zec⟩
theorem zbF {V : Type*} {f : V → V} {x : V} (h : f x=x) (k : ℕ) :
    f^[k] x=x := by
  induction k with
  | zero=> rfl
  | succ k ih=> rw [Function.iterate_succ_apply',ih,h]
theorem zcx {V : Type*} {f : V → V} {x y : V}
    (hxy : x≠y) (hx : f x=x) (hy : f y=y) : ¬ (uGraph f).Reachable x y := by
  intro hh
  obtain ⟨a,b,e⟩ :=zaP hh
  rw [zbF hx a,zbF hy b] at e
  exact hxy e
theorem zcF {V : Type*} [Nonempty V] (f : V → V) :
    (uGraph f).Connected↔ ∀ x y,Join f x y := by
  constructor
  · intro h x y
    exact zaP (h x y)
  · intro h
    exact SimpleGraph.Connected.mk fun x y=> zec (h x y)
def hits {V : Type*} (f : V → V) (S : Set V) (x : V) : Prop :=
  ∃ k : ℕ,(f^[k]) x∈S
theorem zcW {V : Type*} {f : V → V} {S : Set V}
    (h : Set.MapsTo f S S) {x : V} (hx : x∈S) (k : ℕ) :
    (f^[k]) x∈S := by
  induction k with
  | zero=> exact hx
  | succ k ih=> rw [Function.iterate_succ_apply']; exact h ih
theorem zdl {V : Type*} [Nonempty V] (f : V → V) (S : Set V)
    (hS : S.Nonempty) (hclosure : Set.MapsTo f S S)
    (hjoin : ∀ x∈S, ∀ y∈S,Join f x y) :
    (uGraph f).Connected↔ ∀ x,hits f S x := by
  constructor
  · intro h x
    obtain ⟨a,ha⟩ :=hS
    obtain ⟨i,j,e⟩ :=zaP (h x a)
    exact ⟨i,e.symm ▸ zcW hclosure ha j⟩
  · intro h
    apply (zcF f).mpr
    intro a b
    obtain ⟨i,hi⟩ :=h a
    obtain ⟨j,hj⟩ :=h b
    have left : Join f a ((f^[i]) a) :=⟨i,0,rfl⟩
    have right : Join f ((f^[j]) b) b :=⟨0,j,rfl⟩
    exact zeQ left (zeQ (hjoin _ hi _ hj) right)
def zar {V : Type*} (f : V → V) (x : V) : Prop :=
  ∃ d : ℕ,0 < d∧(f^[d]) x=x
def orbit {V : Type*} (f : V → V) (x : V) : Set V :=
  Set.range (fun k : ℕ=> (f^[k]) x)
theorem zoF {V : Type*} (f : V → V) (x : V) :
    Set.MapsTo f (orbit f x) (orbit f x) := by
  rintro _ ⟨k,rfl⟩
  exact ⟨k+1,Function.iterate_succ_apply' f k x⟩
theorem zso {V : Type*} (f : V → V) (x : V) :
    ∀ a∈orbit f x, ∀ b∈orbit f x,Join f a b := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  exact zeQ ⟨0,a,rfl⟩ ⟨b,0,rfl⟩
theorem zeN {V : Type*} [Finite V] (f : V → V) (x : V) :
    ∃ k : ℕ,zar f ((f^[k]) x) := by
  obtain ⟨a,b,hne,he⟩ :=Finite.exists_ne_map_eq_of_infinite (fun k : ℕ=> (f^[k]) x)
  have help (a b : ℕ) (hab : a < b) (e : (f^[a]) x=(f^[b]) x) :
      zar f ((f^[a]) x) := by
    refine ⟨b-a,Nat.sub_pos_of_lt hab, ?_⟩
    rw [← Function.iterate_add_apply,show b-a+a=b by omega]
    exact e.symm
  by_cases hab : a < b
  · exact ⟨a,help a b hab he⟩
  · exact ⟨b,help b a (by omega) he.symm⟩
theorem zbU {V : Type*} {f : V → V} {S : Set V}
    (hS : Set.MapsTo f S S) {x : V} (hp : zar f x) (hh : hits f S x) :
    x∈S := by
  obtain ⟨d,hd,e⟩ :=hp
  obtain ⟨k,hk⟩ :=hh
  have dle : k≤ d*k := by
    exact Nat.le_mul_of_pos_left k hd
  have ha :=zcW hS hk (d*k-k)
  rw [← Function.iterate_add_apply,show d*k-k+k=d*k by omega,Function.iterate_mul] at ha
  rw [zbF e k] at ha
  exact ha
theorem zhB {V : Type*} [Nonempty V] (f : V → V)
    (hc : (uGraph f).Connected) {x : V} (hx : zar f x) :
    {i | zar f i} =orbit f x := by
  ext y
  constructor
  · intro hy
    have h0 : (orbit f x).Nonempty :=⟨x,⟨0,rfl⟩⟩
    exact zbU (zoF f x) hy
      ((zdl f _ h0 (zoF f x) (zso f x)).mp hc y)
  · rintro ⟨k,rfl⟩
    obtain ⟨d,hd,e⟩ :=hx
    refine ⟨d,hd,?_⟩
    rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,e]
theorem zka {V W : Type*} {f : V → V} {g : W → W}
    (q : V → W) (w : W) (S : Set V) (hq : ∀ x,q x=w↔x∈S)
    (hm : ∀ x∉S,q (f x)=g (q x)) (x : V) :
    hits f S x↔hits g {w} (q x) := by
  have left (k : ℕ) : ∀ x,(f^[k]) x∈S → hits g {w} (q x) := by
    induction k with
    | zero=>
      intro x hx
      exact ⟨0,(hq x).mpr hx⟩
    | succ k ih=>
      intro x hx
      by_cases hs : x∈S
      · exact ⟨0,(hq x).mpr hs⟩
      · rw [Function.iterate_succ_apply] at hx
        obtain ⟨t,ht⟩ :=ih (f x) hx
        exact ⟨t+1, by rwa [Function.iterate_succ_apply, ← hm x hs]⟩
  have right (k : ℕ) : ∀ x,(g^[k]) (q x)∈({w} : Set W) → hits f S x := by
    induction k with
    | zero=>
      intro x hx
      exact ⟨0,(hq x).mp hx⟩
    | succ k ih=>
      intro x hx
      by_cases hs : x∈S
      · exact ⟨0,hs⟩
      · rw [Function.iterate_succ_apply, ← hm x hs] at hx
        obtain ⟨t,ht⟩ :=ih (f x) hx
        exact ⟨t+1, by rwa [Function.iterate_succ_apply]⟩
  exact ⟨fun ⟨k,hk⟩=> left k x hk,fun ⟨k,hk⟩=> right k x hk⟩
theorem zhb {V : Type*} [Fintype V] [Nonempty V]
    (f : Equiv.Perm V) :
    (uGraph f).Connected↔f.IsCycleOn Set.univ := by
  constructor
  · intro hc
    refine ⟨f.bijective.bijOn_univ, ?_⟩
    intro a _ b _
    obtain ⟨i,j,e⟩ :=zaP (hc a b)
    apply Equiv.Perm.SameCycle.trans (y :=(f^[i]) a)
    · exact ⟨i, by simp [Equiv.Perm.coe_pow]⟩
    · rw [e]
      exact Equiv.Perm.SameCycle.symm ⟨j, by simp [Equiv.Perm.coe_pow]⟩
  · intro hc
    apply (zcF f).mpr
    intro a b
    obtain ⟨n,hn⟩ :=hc.exists_pow_eq' (s :=Set.univ) Set.finite_univ (Set.mem_univ a) (Set.mem_univ b)
    refine ⟨n,0,?_⟩
    simpa [Equiv.Perm.coe_pow] using hn
theorem zlV {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (hV : 2≤ Fintype.card V) :
    Nat.card {f : Equiv.Perm V//(uGraph f).Connected} =(Fintype.card V - 1).factorial := by
  classical
  have hc : ∀ f : Equiv.Perm V,(uGraph f).Connected↔f.cycleType= {Fintype.card V} := by
    intro f
    rw [zhb]
    constructor
    · intro hf
      have hnt : (Set.univ : Set V).Nontrivial := by
        haveI : Nontrivial V :=Fintype.one_lt_card_iff_nontrivial.mp hV
        exact Set.nontrivial_univ
      have hs : f.support=Finset.univ := by
        ext i
        simp [Equiv.Perm.mem_support,hf.apply_ne hnt (Set.mem_univ i)]
      rw [← Finset.card_univ, ← hs]
      exact (Equiv.Perm.isCycle_iff_exists_isCycleOn.mpr ⟨Set.univ,hnt,hf, by simp⟩).cycleType
    · intro e
      have hz : f.support.card=Fintype.card V := by rw [← f.sum_cycleType,e];simp
      have hs : f.support=Finset.univ :=Finset.eq_univ_of_card f.support hz
      have hcy : f.IsCycle :=Equiv.Perm.card_cycleType_eq_one.mp (by rw [e];simp)
      have hset : {x | f x≠x} =Set.univ := by
        ext i
        simp [← Equiv.Perm.mem_support,hs]
      exact hset ▸ hcy.isCycleOn
  rw [Nat.card_congr (Equiv.subtypeEquivRight hc),Nat.card_eq_fintype_card,Fintype.card_of_subtype]
  · simpa using Equiv.Perm.card_of_cycleType_singleton hV (le_refl (Fintype.card V))
  · intro i
    simp
theorem zjo {V : Type*} {f : V → V} {x : V} (hx : zar f x) (k : ℕ) :
    zar f ((f^[k]) x) := by
  obtain ⟨d,hd,h⟩ :=hx
  exact ⟨d,hd, by rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,h]⟩
theorem zqd {V : Type*} {f : V → V} {x : V} (hx : zar f x) :
    zar f (f x) := by simpa using zjo hx 1
theorem zqg {V : Type*} {f : V → V} :
    Set.BijOn f {x | zar f x} {x | zar f x} := by
  refine ⟨fun _ hx=> zqd hx,?_,?_⟩
  · intro a ha b hb e
    obtain ⟨i,hi,ea⟩ :=ha
    obtain ⟨j,hj,eb⟩ :=hb
    have hpos : 0 < i*j :=Nat.mul_pos hi hj
    have ha' : (f^[i*j]) a=a := by rw [Function.iterate_mul,zbF ea]
    have hb' : (f^[i*j]) b=b := by rw [Nat.mul_comm,Function.iterate_mul,zbF eb]
    rw [show i*j=(i*j-1)+1 by omega,Function.iterate_succ_apply,e] at ha'
    rw [show i*j=(i*j-1)+1 by omega,Function.iterate_succ_apply] at hb'
    exact ha'.symm.trans hb'
  · intro a ha
    obtain ⟨d,hd,e⟩ :=ha
    refine ⟨(f^[d-1]) a,zjo ⟨d,hd,e⟩ _,?_⟩
    change f ((f^[d-1]) a)=a
    calc
      f ((f^[d-1]) a)=(f^[Nat.succ (d-1)]) a :=(Function.iterate_succ_apply' f (d-1) a).symm
      _=a := by rw [show Nat.succ (d-1)=d by omega,e]
theorem zjU {V : Type*} [Finite V] [Nonempty V] (f : V → V)
    (h : (uGraph f).Connected) :
    ({x | zar f x} : Set V).Nonempty∧
    (∀ a,hits f {x | zar f x} a)∧
    ∀ a,zar f a → ∀ b,zar f b → ∃ n,(f^[n]) a=b := by
  let S : Set V := {x | zar f x}
  have every : ∀ a,hits f S a :=zeN f
  refine ⟨?_,every,?_⟩
  · obtain ⟨k,hk⟩ :=every (Classical.choice inferInstance)
    exact ⟨_,hk⟩
  · intro a ha b hb
    have he :=zhB f h ha
    have hb' : b∈orbit f a :=he ▸ (show b∈ {x | zar f x} from hb)
    exact hb'
theorem zkI {V : Type*} [Nonempty V] (f : V → V) (S : Set V)
    (_hS : S.Nonempty) (hc : Set.MapsTo f S S)
    (hret : ∀ x∈S,zar f x)
    (h : ∀ a,hits f S a) :
    S= {x | zar f x} := by
  ext x
  exact ⟨hret x,fun hx=> zbU hc hx (h x)⟩
theorem zel {V : Type*} [Nonempty V] (f : V → V)
    (S : Set V) [Nonempty S] (hc : Set.MapsTo f S S) :
    (uGraph f).Connected↔(uGraph (hc.restrict : S → S)).Connected∧ ∀ a,hits f S a := by
  have non : S.Nonempty :=⟨(Classical.choice inferInstance : S).val,(Classical.choice (inferInstance : Nonempty S)).property⟩
  have eqv (a b : S) : Join (hc.restrict : S → S) a b↔Join f a b := by
    constructor
    · rintro ⟨i,j,e⟩
      refine ⟨i,j,?_⟩
      rw [← hc.coe_iterate_restrict a i, ← hc.coe_iterate_restrict b j,e]
    · rintro ⟨i,j,e⟩
      refine ⟨i,j,Subtype.ext ?_⟩
      rw [hc.coe_iterate_restrict a i,hc.coe_iterate_restrict b j,e]
  constructor
  · intro hf
    have j : ∀ a∈S, ∀ b∈S,Join f a b :=fun a _ b _=> zaP (hf a b)
    refine ⟨(zcF _).mpr (fun a b=> (eqv a b).mpr (zaP (hf a b))), ?_⟩
    exact (zdl f S non hc j).mp hf
  · rintro ⟨hS,hall⟩
    refine (zdl f S non hc (fun a ha b hb=> ?_)).mpr hall
    exact (eqv ⟨a,ha⟩ ⟨b,hb⟩).mp ((zcF _).mp hS _ _)
noncomputable def zba {V : Type*} (S : Set V) (x : V) : Option {x : V//x∉S} := by
  classical
  exact if h : x∈S then none else some ⟨x,h⟩
theorem zih {V : Type*} (S : Set V) (x : V) :
    zba S x=none↔x∈S := by
  classical
  by_cases h : x∈S <;> simp [zba,h]
theorem zie {V : Type*} (S : Set V) (x : {x : V//x∉S}) :
    zba S x=some x := by
  classical
  simp [zba,x.property]
noncomputable def zrm {V : Type*} (f : V → V) (S : Set V)
    (a : Option {x : V//x∉S}) : Option {x : V//x∉S} :=
  a.bind (fun i=> zba S (f i))
theorem zgS {V : Type*} (f : V → V) (S : Set V) (x : {x : V//x∉S}) :
    hits f S x↔ ∃ k,((zrm f S)^[k]) (some x)=none := by
  have hm : ∀ y∉S,zba S (f y)=zrm f S (zba S y) := by
    intro y hy
    rw [show zba S y=some ⟨y,hy⟩ from zie S ⟨y,hy⟩]
    rfl
  simpa only [zie,Set.mem_singleton_iff,hits] using
    zka (zba S) none S (zih S) hm x
theorem zcu {V : Type*} [Nonempty V] (f : V → V)
    (S : Set V) [Nonempty S] (hc : Set.MapsTo f S S) :
    (uGraph f).Connected↔(uGraph (hc.restrict : S → S)).Connected∧
      ∀ x : {x : V//x∉S}, ∃ k,((zrm f S)^[k]) (some x)=none := by
  rw [zel f S hc]
  refine and_congr_right (fun _=> ⟨fun hh x=> (zgS f S x).mp (hh x), ?_⟩)
  intro hh x
  by_cases h : x∈S
  · exact ⟨0,h⟩
  · exact (zgS f S ⟨x,h⟩).mpr (hh ⟨x,h⟩)
end zad
namespace zaB
open Matrix Finset Function
open scoped BigOperators
section Independent
variable {I A R : Type*} [Fintype I] [DecidableEq I] [Fintype A] [CommRing R]
def zkv (E : I → A → I → R) (f : I → A) : Matrix I I R :=
  fun i j=> E j (f j) i
def ziC (E : I → A → I → R) : Matrix I I R :=
  Matrix.of fun i j=> ∑ a : A,E j a i
theorem zjb (E : I → A → I → R) :
    (∑ f : I → A,(zkv E f).det)=
      (ziC E).det := by
  classical
  simp only [Matrix.det_apply',zkv,ziC,Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [← Finset.mul_sum]
  congr 1
  simpa only [Fintype.piFinset_univ] using
    (Finset.sum_prod_piFinset (Finset.univ : Finset A) (fun i a=> E i a (σ i)))
end Independent
section Weighted
variable {I : Type*} [Fintype I] [DecidableEq I]
def outMat (f : I → Option I) : Matrix I I ℚ :=
  fun i j=> (if i=j then 1 else 0) - (if f j=some i then 1 else 0)
def zeK {Y : Type*} [Fintype Y] (t : Y → Option I) (i : I) : ℚ :=
  ∑ y : Y,if t y=some i then 1 else 0
theorem znW {Y : Type*} [Fintype Y] (t : Y → Option I) :
    ∑ f : I → Y,(outMat (t ∘ f)).det=
      (((Fintype.card Y : ℚ) • (1 : Matrix I I ℚ)) -
        Matrix.vecMulVec (zeK t) (fun _=> 1)).det := by
  classical
  have he (i j : I) :
      (∑ a : Y,((if i=j then 1 else 0) - (if t a=some i then 1 else 0)) : ℚ)=
      (((Fintype.card Y : ℚ) • (1 : Matrix I I ℚ)) -
        Matrix.vecMulVec (zeK t) (fun _=> 1) : Matrix I I ℚ) i j := by
    simp [zeK,Finset.sum_sub_distrib,Matrix.one_apply,Matrix.vecMulVec_apply]
  let E : I → Y → I → ℚ :=
    fun j a i=> (if i=j then 1 else 0) - (if t a=some i then 1 else 0)
  have hcols (f : I → Y) : zkv E f=outMat (t ∘ f) := by
    ext i j
    rfl
  have mE : ziC E=
        ((Fintype.card Y : ℚ) • (1 : Matrix I I ℚ)) - Matrix.vecMulVec (zeK t) (fun _=> 1) := by
    ext i j
    exact he i j
  simpa only [hcols,mE] using zjb E
theorem ziy (N : ℚ) (hN : N≠0) (w : I → ℚ) :
    (N • (1 : Matrix I I ℚ) - Matrix.vecMulVec w (fun _=> 1)).det=
      N^(Fintype.card I)*(1 - (∑ i,w i)/N) := by
  let a : I → ℚ :=fun i=> -(w i)/N
  have e : N • (1 : Matrix I I ℚ) - Matrix.vecMulVec w (fun _=> 1)=
      N • (1+Matrix.vecMulVec a (fun _=> 1)) := by
    ext i j
    simp [a,Matrix.one_apply,Matrix.vecMulVec_apply]
    split_ifs <;> field_simp [hN] <;> ring
  rw [e,Matrix.det_smul,Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  simp [a,dotProduct, ← Finset.sum_div,Finset.sum_neg_distrib,sub_eq_add_neg,neg_div]
def step (f : I → Option I) (x : Option I) : Option I :=x.bind f
def zdY (f : I → Option I) (i : I) : Prop :=
  ∃ k : ℕ,(step f)^[k] (some i)=none
theorem step_some (f : I → Option I) (i : I) : step f (some i) = f i := rfl
theorem zsb (f : I → Option I) (i : I) (h : f i=none) : zdY f i :=
  ⟨1,h⟩
theorem zsi (f : I → Option I) (i j : I) (h : f i=some j) :
    zdY f i↔zdY f j := by
  constructor
  · rintro ⟨k,hk⟩
    cases k with
    | zero=> simp at hk
    | succ k=>
      refine ⟨k, ?_⟩
      simpa only [Function.iterate_succ_apply,step_some,h] using hk
  · rintro ⟨k,hk⟩
    refine ⟨k+1,?_⟩
    simpa only [Function.iterate_succ_apply,step_some,h] using hk
theorem zrb (f : I → Option I) (h : ∀ i,zdY f i) :
    (outMat f).det=1 := by
  classical
  let d (i : I) : ℕ :=Nat.find (h i)
  have hd (i j : I) (he : f i=some j) : d j < d i := by
    have hi :=Nat.find_spec (h i)
    change (step f)^[d i] (some i)=none at hi
    cases hdi : d i with
    | zero=>
      rw [hdi] at hi
      simp at hi
    | succ k=>
      rw [hdi] at hi
      have w : (step f)^[k] (some j)=none := by
        simpa only [Function.iterate_succ_apply,step_some,he] using hi
      exact Nat.lt_succ_of_le (Nat.find_min' (h j) w)
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single (1 : Equiv.Perm I)]
  · have hself i : f i≠some i :=fun he=> (lt_irrefl _) (hd i i he)
    simp [outMat,hself]
  · intro σ hσ hn
    obtain ⟨j,hj⟩ : ∃ j,σ j≠j := by
      by_contra hh
      push Not at hh
      exact hn (Equiv.ext fun j=> hh j)
    have hz : ∃ i,outMat f (σ i) i=0 := by
      by_contra hh
      push Not at hh
      have weight_drop (i : I) : d (σ i)≤ d i := by
        by_cases zz : σ i=i
        · rw [zz]
        · have e : f i=some (σ i) := by
            by_contra h'
            exact hh i (by simp [outMat,zz,h'])
          exact (hd i (σ i) e).le
      have wj : d (σ j) < d j := by
        have e : f j=some (σ j) := by
          by_contra h'
          exact hh j (by simp [outMat,hj,h'])
        exact hd _ _ e
      have hl : ∑ i,d (σ i) < ∑ i,d i :=
        Finset.sum_lt_sum (fun i _=> weight_drop i) ⟨j,Finset.mem_univ j,wj⟩
      rw [Equiv.sum_comp σ d] at hl
      exact (lt_irrefl _) hl
    obtain ⟨i,hi⟩ :=hz
    have hz : (∏ j,outMat f (σ j) j)=0 :=Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [hz,mul_zero]
  · simp
theorem zoV (f : I → Option I) (h : ∃ i, ¬ zdY f i) :
    (outMat f).det=0 := by
  classical
  let w (i : I) : ℚ :=if zdY f i then 0 else 1
  have hw : w≠0 := by
    obtain ⟨i,hi⟩ :=h
    intro eq
    have ee :=congrFun eq i
    simpa [w,hi] using ee
  have hz : (outMat f).transpose*ᵥ w=0 := by
    funext i
    change (∑ j,((if j=i then 1 else 0)-(if f i=some j then 1 else 0))*w j)=0
    cases he : f i with
    | none=>
      have e :=zsb f i he
      calc
        _=w i := by
          have q (j : I) : (if (none : Option I)=some j then (1:ℚ) else 0)=0 := by simp
          simp only [q,sub_zero,ite_mul,zero_mul,one_mul,
            Finset.sum_ite_eq',Finset.mem_univ,if_true]
        _=0 := by simp [w,e]
    | some j=>
      have e :=zsi f i j he
      have ee : w i=w j := by
        by_cases H : zdY f i
        · simp [w,H,e.mp H]
        · have h' : ¬ zdY f j :=fun z=> H (e.mpr z)
          simp [w,H,h']
      simp [he,sub_mul,Finset.sum_sub_distrib,ite_mul,ee,eq_comm]
  by_contra hn
  have hunit : (outMat f).transpose.det∈nonZeroDivisors ℚ := by
    simpa [Matrix.det_transpose] using hn
  exact hw (Matrix.eq_zero_of_det_mem_nonZeroDivisors_of_mulVec_eq_zero hunit hz)
noncomputable def zeu (f : I → Option I) : ℚ := by
  classical
  exact if ∀ i,zdY f i then 1 else 0
theorem zsC (f : I → Option I) : (outMat f).det=zeu f := by
 classical
 unfold zeu
 by_cases h : ∀ i,zdY f i
 · simp [h,zrb f h]
 · rw [if_neg h]
   push Not at h
   exact zoV f h
theorem zoo {Y : Type*} [Fintype Y] (t : Y → Option I)
    (hY : 0 < Fintype.card Y) :
    ∑ f : I → Y,zeu (t ∘ f)=
      (Fintype.card Y : ℚ)^(Fintype.card I)*
        (1 - (∑ i,zeK t i)/(Fintype.card Y : ℚ)) := by
  simp_rw [← zsC]
  rw [znW,ziy]
  exact_mod_cast (Nat.ne_of_gt hY)
noncomputable def zey {Y : Type*} [Fintype Y] (t : Y → Option I) : ℚ := by
  classical
  exact ∑ y : Y,if t y=none then 1 else 0
theorem zqm {Y : Type*} [Fintype Y] (t : Y → Option I) :
    (∑ i,zeK t i)+zey t=(Fintype.card Y : ℚ) := by
  classical
  unfold zeK zey
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  rw [show (Fintype.card Y : ℚ)= ∑ _ : Y,(1:ℚ) by simp]
  apply Finset.sum_congr rfl
  intro y hy
  cases e : t y with
  | none=> simp [e]
  | some i=> simp [e,eq_comm]
theorem zhZ {Y : Type*} [Fintype Y] (t : Y → Option I)
    (hY : 0 < Fintype.card Y) :
    ∑ f : I → Y,zeu (t ∘ f)=
      (Fintype.card Y : ℚ)^(Fintype.card I)*(zey t/(Fintype.card Y : ℚ)) := by
  rw [zoo t hY]
  have hn : (Fintype.card Y : ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hY)
  congr 1
  have hc :=zqm t
  field_simp [hn]
  linarith
theorem zgi {Y : Type*} [Fintype Y] (t : Y → Option I)
    (hY : 0 < Fintype.card Y) :
    (Nat.card {f : I → Y// ∀ i,zdY (t ∘ f) i} : ℚ)=
      (Fintype.card Y : ℚ)^(Fintype.card I)*(zey t/(Fintype.card Y : ℚ)) := by
  classical
  rw [← zhZ t hY,Nat.card_eq_fintype_card,
      Fintype.card_of_subtype (Finset.univ.filter (fun f : I → Y=> ∀ i,zdY (t ∘ f) i))]
  · unfold zeu
    rw [← Finset.sum_filter]
    simp
  · simp
end Weighted
end zaB
namespace zeV
open zad zaB
theorem zjI {I : Type*} (f : I → Option I) :
    (uGraph (step f)).Connected↔ ∀ i,zdY f i := by
  have core : (uGraph (step f)).Connected↔ ∀ i,hits (step f) {none} i :=
    zdl (step f) {none} ⟨none,rfl⟩
      (by intro x hx;have e : x=none :=hx;subst x;rfl)
      (by intro x hx y hy;have e : x=y :=(show x=none from hx).trans (show y=none from hy).symm
          exact e ▸ zfN (step f) x)
  rw [core]
  constructor
  · intro h i
    obtain ⟨k,hk⟩ :=h (some i)
    exact ⟨k,hk⟩
  · intro h i
    cases i with
    | none=> exact ⟨0,rfl⟩
    | some i=>
      obtain ⟨k,hk⟩ :=h i
      exact ⟨k,hk⟩
theorem zjC {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y]
    (t : Y → Option I) (hY : 0 < Fintype.card Y) :
    (Nat.card {a : I → Y//(uGraph (step (t ∘ a))).Connected} : ℚ)=
      (Fintype.card Y : ℚ)^(Fintype.card I)*(zey t/(Fintype.card Y : ℚ)) := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun a=> zjI (t ∘ a))),
    zgi t hY]
end zeV
namespace zad
open scoped BigOperators
abbrev zeB {V U : Type*} (q : U → V) :=
  Σ f : {f : Equiv.Perm V//(uGraph f).Connected},
    (i : V) → {u : U//q u=f.1 i}
theorem ziZ {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (q : U → V) (f : Equiv.Perm V) :
    (∏ i : V,Fintype.card {u : U//q u=f i})=
      ∏ i : V,Fintype.card {u : U//q u=i} := by
  exact Equiv.prod_comp f (fun i=> Fintype.card {u : U//q u=i})
theorem ziF {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (q : U → V) :
    Nat.card (zeB q)=
      Nat.card {f : Equiv.Perm V//(uGraph f).Connected} *
        ∏ i : V,Fintype.card {u : U//q u=i} := by
  classical
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_pi,ziZ]
  simp
theorem zkn {U V : Type*}
    [Fintype U] [Fintype V] [DecidableEq V] [Nonempty V]
    (q : U → V) (hV : 2≤ Fintype.card V) :
    Nat.card (zeB q)=(Fintype.card V - 1).factorial*
      ∏ i : V,Fintype.card {u : U//q u=i} := by
  rw [ziF,zlV hV]
def zdw {U V : Type*} (q : U → V) (a : V → U) : Prop :=
  ∃ f : Equiv.Perm V,(uGraph f).Connected∧ ∀ i,q (a i)=f i
noncomputable def zrU {U V : Type*} (q : U → V) :
    {a : V → U//zdw q a} ≃ zeB q := by
  classical
  let chosen :=fun a : {a : V → U//zdw q a} => Classical.choose a.2
  have props (a : {a : V → U//zdw q a}) :
      (uGraph (chosen a)).Connected∧ ∀ i,q (a.1 i)=chosen a i :=
    Classical.choose_spec a.2
  let put : zeB q → {a : V → U//zdw q a} :=fun g=>
    ⟨fun i=> (g.2 i).1,⟨g.1.1,g.1.2,fun i=> (g.2 i).2⟩⟩
  let lifting : {a : V → U//zdw q a} → zeB q :=fun a=>
    ⟨⟨chosen a,(props a).1⟩,fun i=> ⟨a.1 i,(props a).2 i⟩⟩
  have eqFibre {f g : {f : Equiv.Perm V//(uGraph f).Connected}}
      (e : f=g) (a : (i : V) → {u : U//q u=f.1 i})
      (b : (i : V) → {u : U//q u=g.1 i})
      (h : ∀ i,(a i).1=(b i).1) : HEq a b := by
    subst g
    exact heq_of_eq (funext fun i=> Subtype.ext (h i))
  refine ⟨lifting,put,fun a=> Subtype.ext rfl,?_⟩
  intro g
  have e : chosen (put g)=g.1.1 := by
    ext i
    exact ((props (put g)).2 i).symm.trans (g.2 i).2
  apply Sigma.ext
  · exact Subtype.ext e
  · exact eqFibre (Subtype.ext e) _ _ (fun _=> rfl)
theorem zrB {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V] [Nonempty V]
    (q : U → V) (hV : 2≤ Fintype.card V) :
    Nat.card {a : V → U//zdw q a} =
      (Fintype.card V-1).factorial* ∏ i : V,Fintype.card {u : U//q u=i} := by
  rw [Nat.card_congr (zrU q),zkn q hV]
end zad
namespace zcT
variable {V Y : Type*}
abbrev Tail (S : Set V) := {x : V//x∉S}
noncomputable def zgm (S : Set V) (a : S → Y) (b : Tail S → Y) (x : V) : Y := by
  classical
  exact if h : x∈S then a ⟨x,h⟩ else b ⟨x,h⟩
@[simp] theorem joinRows_head (S : Set V) (a : S → Y) (b : Tail S → Y) (x : S) :
    zgm S a b x=a x := by
  classical
  simp [zgm,x.property]
@[simp] theorem joinRows_tail (S : Set V) (a : S → Y) (b : Tail S → Y) (x : Tail S) :
    zgm S a b x=b x := by
  classical
  simp [zgm,x.property]
noncomputable def zsJ (S : Set V) : (V → Y) ≃ (S → Y) × (Tail S → Y) where
  toFun f :=(fun i=> f i,fun i=> f i)
  invFun p :=zgm S p.1 p.2
  left_inv f := by
    classical
    funext x
    by_cases h : x∈S <;> simp [zgm,h]
  right_inv p := by
    apply Prod.ext <;> funext x <;> simp
noncomputable def zhU (S : Set V) (C : (S → Y) → Prop) (F : (Tail S → Y) → Prop) :
    {a : V → Y//C (fun x=> a x)∧F (fun x=> a x)} ≃
      {a : S → Y//C a} × {b : Tail S → Y//F b} where
  toFun a :=⟨⟨fun x=> a.1 x,a.2.1⟩,⟨fun y=> a.1 y,a.2.2⟩⟩
  invFun p :=⟨zgm S p.1.1 p.2.1, by
    have h : (fun x : S=> zgm S p.1.1 p.2.1 x)=p.1.1 :=funext fun x=> joinRows_head S _ _ x
    have g : (fun x : Tail S=> zgm S p.1.1 p.2.1 x)=p.2.1 :=funext fun x=> joinRows_tail S _ _ x
    rw [h,g]; exact ⟨p.1.2,p.2.2⟩⟩
  left_inv f :=Subtype.ext ((zsJ S).left_inv f.1)
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> funext x <;> simp
theorem znq (S : Set V) [Finite V] [Finite Y]
    (C : (S → Y) → Prop) (F : (Tail S → Y) → Prop) :
    Nat.card {a : V → Y//C (fun x=> a x)∧F (fun x=> a x)} =
      Nat.card {a : S → Y//C a} *Nat.card {b : Tail S → Y//F b} := by
  rw [Nat.card_congr (zhU S C F),Nat.card_prod]
end zcT
namespace zaq
open scoped BigOperators
open zad zaB zcT
variable {Y V : Type*}
abbrev zeb (q : Y → V) (S : Set V) := {y : Y//q y∈S}
def zlD (q : Y → V) (S : Set V) (y : zeb q S) : S :=⟨q y,y.2⟩
abbrev CHead (q : Y → V) (S : Set V) := {a : S → zeb q S//zdw (zlD q S) a}
abbrev CTail (q : Y → V) (S : Set V) := {b : Tail S → Y// ∀ i,zdY (zba S ∘ q ∘ b) i}
def zro (q : Y → V) (S : Set V) (a : S → Y) : Prop :=
  ∃ h : ∀ i,q (a i)∈S,zdw (zlD q S) (fun i=> ⟨a i,h i⟩)
noncomputable def zsL (q : Y → V) (S : Set V) : {a : S → Y//zro q S a} ≃ CHead q S := by
  classical
  let build (a : {a : S → Y//zro q S a}) : S → zeb q S :=
    fun i=> ⟨a.1 i,Classical.choose a.2 i⟩
  refine ⟨fun a=> ⟨build a,Classical.choose_spec a.2⟩,
    fun a=> ⟨fun i=> (a.1 i).1,⟨fun i=> (a.1 i).2,a.2⟩⟩, ?_,?_⟩
  · intro a
    exact Subtype.ext rfl
  · intro a
    apply Subtype.ext
    funext i
    exact Subtype.ext rfl
def zdR (q : Y → V) (S : Set V) :=
  {a : V → Y//(uGraph (q ∘ a)).Connected∧ {x | zar (q ∘ a) x} =S}
theorem zok {S : Set V} [Finite V] {f : V → V}
    (hc : Set.MapsTo f S S) (g : Equiv.Perm S)
    (e : ∀ i : S,(hc.restrict : S → S) i=g i) (i : S) :
    zar f i := by
  obtain ⟨k,hk,hg⟩ :=Function.mem_periodicPts.mp (g.injective.mem_periodicPts i)
  refine ⟨k,hk,?_⟩
  have er : (hc.restrict : S → S)=g :=funext e
  rw [← hc.coe_iterate_restrict i k,er,hg.eq]
theorem zsf {q : Y → V} {S : Set V} [Fintype V] [Nonempty V] [Nonempty S] (a : V → Y) :
    ((uGraph (q ∘ a)).Connected∧ {x | zar (q ∘ a) x} =S)↔
      zro q S (fun x=> a x)∧ ∀ i : Tail S,zdY (zba S ∘ q ∘ (fun x : Tail S=> a x)) i := by
  classical
  let f :=q ∘ a
  constructor
  · rintro ⟨hConn,hSet⟩
    have hBij : Set.BijOn f S S :=hSet ▸ zqg (f :=f)
    let hR :=Set.BijOn.equiv f hBij
    have hRest : (hBij.mapsTo.restrict : S → S)=hR := by funext i;rfl
    have hC :=(zcu f S hBij.mapsTo).mp hConn
    refine ⟨⟨(fun i=> hBij.mapsTo i.2),hR, ?_,fun _=> rfl⟩,hC.2⟩
    rw [← hRest]
    exact hC.1
  · rintro ⟨⟨hh,g,hConn,hg⟩,hTail⟩
    have hc : Set.MapsTo f S S :=fun x hx=> hh ⟨x,hx⟩
    have he : ∀ i : S,(hc.restrict : S → S) i=g i :=hg
    have non : S.Nonempty :=⟨(Classical.choice (inferInstance : Nonempty S)).val,(Classical.choice (inferInstance : Nonempty S)).property⟩
    have hA : (uGraph (hc.restrict : S → S)).Connected := by rw [show (hc.restrict : S → S)=g from funext he]; exact hConn
    have hf :=(zcu f S hc).mpr ⟨hA,hTail⟩
    have hHit :=((zel f S hc).mp hf).2
    exact ⟨hf,(zkI f S non hc (fun x hx=> zok hc g he ⟨x,hx⟩) hHit).symm⟩
noncomputable def zrS {q : Y → V} {S : Set V} [Fintype V] [Nonempty V] [Nonempty S] :
    zdR q S ≃ CHead q S × CTail q S :=
  (Equiv.subtypeEquivRight (zsf (q:=q) (S:=S))).trans
    ((zhU S (zro q S) (fun b=> ∀ i,zdY (zba S ∘ q ∘ b) i)).trans
      (Equiv.prodCongr (zsL q S) (Equiv.refl _)))
def zrk (q : Y → V) (S : Set V) (i : S) :
    {y : zeb q S//zlD q S y=i} ≃ {y : Y//q y=i} where
  toFun y :=⟨y.1.1,congrArg Subtype.val y.2⟩
  invFun y :=⟨⟨y.1,y.2.symm ▸ i.2⟩,Subtype.ext y.2⟩
  left_inv _ :=rfl
  right_inv _ :=rfl
theorem zsD [Fintype V] [Fintype Y] [DecidableEq V]
    (q : Y → V) (S : Set V) [DecidablePred (· ∈S)] [Nonempty S]
    (hS : 2≤ Fintype.card S) :
    Nat.card (CHead q S)=(Fintype.card S-1).factorial*
      ∏ i : S,Fintype.card {y : Y//q y=i} := by
  letI : Fintype (zeb q S) :=
    Subtype.fintype (fun y=> q y∈S)
  rw [zrB (zlD q S) hS]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact Fintype.card_congr (zrk q S i)
theorem zrl [Fintype V] [Fintype Y]
    (q : Y → V) (S : Set V) [DecidablePred (· ∈S)]
    (hY : 0 < Fintype.card Y) :
    (Nat.card (CTail q S) : ℚ)=
      (Fintype.card Y : ℚ) ^ Fintype.card (Tail S)*
        (zey (zba S ∘ q)/(Fintype.card Y : ℚ)) := by
  classical
  exact zgi (zba S ∘ q) hY
theorem zks [Fintype V] [Fintype Y] [DecidableEq V]
    (q : Y → V) (S : Set V) [DecidablePred (· ∈S)] :
    zey (zba S ∘ q)= ∑ i : S,(Fintype.card {y : Y//q y=i} : ℚ) := by
  classical
  letI : Fintype (zeb q S) :=Subtype.fintype (fun y=> q y∈S)
  have h1 : zey (zba S ∘ q)=(Fintype.card (zeb q S) : ℚ) := by
    unfold zey
    simp_rw [Function.comp_apply,zih]
    rw [← Finset.sum_filter]
    rw [Fintype.card_of_subtype (Finset.univ.filter fun y=> q y∈S)]
    · simp
    · simp
  rw [h1, ← Fintype.card_congr (Equiv.sigmaFiberEquiv (zlD q S)),Fintype.card_sigma]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.card_congr (zrk q S i)]
theorem zrK [Fintype V] (S : Set V) [DecidablePred (· ∈S)] :
    Fintype.card (Tail S)=Fintype.card V - Fintype.card S := by
  classical
  have h :=Fintype.card_congr (Equiv.sumCompl (fun i : V=> i∈S))
  rw [Fintype.card_sum] at h
  change Fintype.card S+Fintype.card (Tail S)=Fintype.card V at h
  omega
end zaq
namespace zaq
open scoped BigOperators
open zad
variable {Y V : Type*}
abbrev zdf (q : Y → V) := {a : V → Y//(uGraph (q ∘ a)).Connected}
noncomputable def zeC [Fintype V] (q : Y → V) (a : zdf q) : Finset V := by
  classical
  exact Finset.univ.filter (fun i=> zar (q ∘ a.1) i)
theorem zif [Fintype V] (q : Y → V) (a : zdf q) (S : Finset V) :
    zeC q a=S↔ {i | zar (q ∘ a.1) i} =(S : Set V) := by
  classical
  rw [← Finset.coe_inj]
  have h : (zeC q a : Set V)= {i | zar (q ∘ a.1) i} := by
    ext i
    simp [zeC]
  rw [h]
noncomputable def zrM [Fintype V] (q : Y → V) (S : Finset V) :
    {a : zdf q//zeC q a=S} ≃ zdR q (S : Set V) where
  toFun a :=⟨a.1.1,a.1.2,(zif q a.1 S).mp a.2⟩
  invFun a :=⟨⟨a.1,a.2.1⟩,(zif q ⟨a.1,a.2.1⟩ S).mpr a.2.2⟩
  left_inv _ :=rfl
  right_inv _ :=rfl
theorem zik [Fintype V] [Fintype Y] [DecidableEq V] (q : Y → V) :
    Nat.card (zdf q)= ∑ S : Finset V,Nat.card (zdR q (S : Set V)) := by
  classical
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (zeC q))]
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Nat.card_eq_fintype_card,Nat.card_congr (zrM q S)]
theorem zoM [Fintype V] [Nonempty V] (q : Y → V) :
    Nat.card (zdR q ∅)=0 := by
  have hf (a : zdR q ∅) : False := by
    obtain ⟨x,hx⟩ :=((zjU (q ∘ a.1) a.2.1).1)
    have he : x∈(∅ : Set V) :=a.2.2 ▸ hx
    exact he
  haveI : IsEmpty (zdR q ∅) :=⟨hf⟩
  simp
end zaq
namespace zaq
open scoped BigOperators
open zad zaB zcT
variable {Y V : Type*}
theorem zlW {U W : Type*} [Nonempty W] [Subsingleton W] (q : U → W) (a : W → U) :
    zdw q a := by
  refine ⟨1,(zcF _).mpr ?_,fun _=> Subsingleton.elim _ _⟩
  intro i j
  exact (Subsingleton.elim i j : i=j) ▸ zfN _ i
noncomputable def znB {q : Y → V} {S : Set V} [Nonempty S] [Subsingleton S] :
    CHead q S ≃ zeb q S := by
  let x : S :=Classical.choice inferInstance
  refine ⟨fun a=> a.1 x,fun y=> ⟨fun _=> y,zlW _ _⟩, ?_,fun _=> rfl⟩
  intro a
  exact Subtype.ext (funext fun i=> congrArg a.1 (Subsingleton.elim x i))
theorem zqX [Fintype V] [Fintype Y] [DecidableEq V]
    (q : Y → V) (S : Set V) [DecidablePred (· ∈S)] [Nonempty S] :
    Nat.card (CHead q S)=(Fintype.card S-1).factorial*
      ∏ i : S,Fintype.card {y : Y//q y=i} := by
  by_cases hs : 2≤ Fintype.card S
  · exact zsD q S hs
  · classical
    have hc : Fintype.card S=1 := by
      have hpos : 0 < Fintype.card S :=Fintype.card_pos
      omega
    haveI : Subsingleton S :=Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let i : S :=Classical.choice inferInstance
    letI : Unique S :=⟨⟨i⟩,fun j=> Subsingleton.elim j i⟩
    letI : Fintype (zeb q S) :=Subtype.fintype (fun y=> q y∈S)
    let e : zeb q S ≃ {y : Y//q y=i} := {
      toFun :=fun y=> ⟨y.1,congrArg Subtype.val (Subsingleton.elim (zlD q S y) i)⟩
      invFun :=fun y=> ⟨y.1,y.2.symm ▸ i.2⟩
      left_inv :=fun _=> rfl
      right_inv :=fun _=> rfl }
    rw [Nat.card_congr znB,hc,Nat.sub_self,Nat.factorial_zero,one_mul,
      Fintype.prod_unique,Nat.card_eq_fintype_card]
    exact Fintype.card_congr e
def zde [Fintype Y] [Fintype V] [DecidableEq V] (q : Y → V)
    (S : Finset V) : ℚ :=
  if S.Nonempty then
    ((S.card - 1).factorial : ℚ)*(∏ i∈S,(Fintype.card {y : Y//q y=i} : ℚ))*
      ((Fintype.card Y : ℚ)^(Fintype.card V - S.card)*
        ((∑ i∈S,(Fintype.card {y : Y//q y=i} : ℚ))/(Fintype.card Y : ℚ)))
  else 0
theorem zlG [Fintype V] [Fintype Y] [DecidableEq V] [Nonempty V]
    (q : Y → V) (S : Finset V) (hY : 0 < Fintype.card Y) :
    (Nat.card (zdR q (S : Set V)) : ℚ)=zde q S := by
  classical
  unfold zde
  by_cases hS : S.Nonempty
  · letI : Nonempty ((S : Set V)) :=⟨⟨hS.choose,hS.choose_spec⟩⟩
    rw [if_pos hS,Nat.card_congr (zrS (q:=q) (S:=(S:Set V))),Nat.card_prod,Nat.cast_mul,
      zqX q (S:Set V),zrl q (S:Set V) hY,
      zrK,zks]
    letI : Fintype ((S : Set V)) :=
      @Subtype.fintype V (fun x=> x∈(S:Set V)) (fun x=> Finset.decidableMem' x S) inferInstance
    have hCard : Fintype.card ((S : Set V))=S.card :=Fintype.card_of_subtype S (by simp)
    rw [hCard]
    push_cast
    let w : V → ℚ :=fun i=> (Fintype.card {y : Y//q y=i} : ℚ)
    have hp : (∏ i : (S : Set V),w i)= ∏ i∈S,w i :=
      (Finset.prod_subtype (F :=inferInstance) S (fun _=> Iff.rfl) w).symm
    have hs : (∑ i : (S : Set V),w i)= ∑ i∈S,w i :=
      (Finset.sum_subtype (F :=inferInstance) S (fun _=> Iff.rfl) w).symm
    change ((S.card-1).factorial : ℚ)*(∏ i : (S : Set V),w i)*
        ((Fintype.card Y : ℚ)^(Fintype.card V-S.card)*
          ((∑ i : (S : Set V),w i)/(Fintype.card Y : ℚ)))=
      ((S.card-1).factorial : ℚ)*(∏ i∈S,w i)*
        ((Fintype.card Y : ℚ)^(Fintype.card V-S.card)*
          ((∑ i∈S,w i)/(Fintype.card Y : ℚ)))
    rw [hp,hs]
  · rw [if_neg hS,Finset.not_nonempty_iff_eq_empty.mp hS]
    simpa using congrArg (fun n : ℕ=> (n : ℚ)) (zoM q)
theorem zgc [Fintype V] [Fintype Y] [DecidableEq V] [Nonempty V]
    (q : Y → V) (hY : 0 < Fintype.card Y) :
    (Nat.card (zdf q) : ℚ)= ∑ S : Finset V,zde q S := by
  rw [zik q,Nat.cast_sum]
  exact Finset.sum_congr rfl (fun S _=> zlG q S hY)
end zaq
namespace zaI
open Finset
open scoped BigOperators
variable {I R : Type*} [DecidableEq I] [CommRing R]
def e (S : Finset I) (w : I → R) (k : ℕ) : R :=
  ∑ T∈S.powersetCard k, ∏ j∈T,w j
def u (S : Finset I) (w : I → R) (k : ℕ) : R :=
  ∑ T∈S.powersetCard k,(∑ i∈T,w i)*(∏ j∈T,w j)
theorem zoa (S : Finset I) (w : I → R) (k : ℕ) :
    ∑ T∈S.powersetCard k, ∑ i∈S \ T,w i* ∏ j∈T,w j=
      ∑ T∈S.powersetCard (k+1), ∑ _i∈T, ∏ j∈T,w j := by
  classical
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij (fun a _=> ⟨insert a.2 a.1,a.2⟩) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hA,hj⟩ :=Finset.mem_sigma.mp ha
    obtain ⟨hs,hk⟩ :=Finset.mem_powersetCard.mp hA
    obtain ⟨hjs,hjn⟩ :=Finset.mem_sdiff.mp hj
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩, by simp⟩
    · exact Finset.insert_subset_iff.mpr ⟨hjs,hs⟩
    · simp [Finset.card_insert_of_notMem hjn,hk]
  · intro a ha b hb e
    rcases a with ⟨A,i⟩
    rcases b with ⟨B,j⟩
    have hij : i=j :=congrArg Sigma.snd e
    subst j
    have hs : insert i A=insert i B :=congrArg Sigma.fst e
    have hna : i∉A :=(Finset.mem_sdiff.mp (Finset.mem_sigma.mp ha).2).2
    have hnb : i∉B :=(Finset.mem_sdiff.mp (Finset.mem_sigma.mp hb).2).2
    have e' :=congrArg (fun K : Finset I=> K.erase i) hs
    simpa [Finset.erase_insert hna,Finset.erase_insert hnb] using e'
  · intro y hy
    rcases y with ⟨B,j⟩
    obtain ⟨hA,hj⟩ :=Finset.mem_sigma.mp hy
    obtain ⟨hs,hk⟩ :=Finset.mem_powersetCard.mp hA
    refine ⟨⟨B.erase j,j⟩,Finset.mem_sigma.mpr ⟨?_,?_⟩,?_⟩
    · refine Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hs,?_⟩
      change (B.erase j).card=k
      have hh :=Finset.card_erase_add_one hj
      change (B.erase j).card+1=B.card at hh
      change B.card=k+1 at hk
      omega
    · exact Finset.mem_sdiff.mpr ⟨hs hj,Finset.notMem_erase _ _⟩
    · rw [Finset.insert_erase hj]
  · intro a ha
    have he : a.2∉a.1 :=(Finset.mem_sdiff.mp (Finset.mem_sigma.mp ha).2).2
    rw [Finset.prod_insert he]
theorem u_eq (S : Finset I) (w : I → R) (k : ℕ) :
    u S w k=(∑ i∈S,w i)*e S w k - (k+1:R)*e S w (k+1) := by
  classical
  have h1 :
      (∑ T∈S.powersetCard k, ∑ i∈S \ T,w i* ∏ j∈T,w j)=
        (k+1:R)*e S w (k+1) := by
    rw [zoa]
    unfold e
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    simp [(Finset.mem_powersetCard.mp hT).2,nsmul_eq_mul]
  have h2 : (∑ i∈S,w i)*e S w k=
      u S w k+ ∑ T∈S.powersetCard k, ∑ i∈S \ T,w i* ∏ j∈T,w j := by
    unfold e u
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T hT
    have hh : ∑ i∈S \ T,w i=(∑ i∈S,w i) - ∑ i∈T,w i :=
      Finset.sum_sdiff_eq_sub (Finset.mem_powersetCard.mp hT).1
    rw [← Finset.sum_mul,hh]
    ring
  rw [h1] at h2
  exact (eq_sub_iff_add_eq).2 h2.symm
end zaI
namespace zfl
open scoped BigOperators
theorem zgF (R : Type*) [CommRing R] (a : ℕ → R) (x n : R)
    (hn : x*n=1) (k : ℕ) :
    (∑ j∈Finset.range (k+1),(j.factorial : R)*x^(j+2)*
      (n*a (j+1) - (j+2 : ℕ)*a (j+2)))=
    x*a 1 - (∑ j∈Finset.range (k+1),(j.factorial : R)*x^(j+2)*a (j+2)) -
      (((k+1).factorial : R)*x^(k+2)*a (k+2)) := by
  have step (j : ℕ) :
      (j.factorial : R)*x^(j+2)*(n*a (j+1) - (j+2 : ℕ)*a (j+2))=
      (j.factorial : R)*x^(j+1)*a (j+1) -
       ((j+1).factorial : R)*x^(j+2)*a (j+2) -
       (j.factorial : R)*x^(j+2)*a (j+2) := by
    have top : x ^ (j+2)*n=x ^ (j+1) := by
      rw [pow_succ,mul_assoc,hn,mul_one]
    rw [Nat.factorial_succ,Nat.cast_mul]
    push_cast
    calc
      _=(j.factorial : R)*(x^(j+2)*n)*a (j+1) -
          (j.factorial : R)*x^(j+2)*(j+2 : ℕ)*a (j+2) := by simp only [Nat.cast_add,Nat.cast_ofNat];ring
      _=_ := by rw [top];simp only [Nat.cast_add,Nat.cast_ofNat];ring
  induction k with
  | zero=>
    simpa using step 0
  | succ k ih=>
    rw [Finset.sum_range_succ _ (k+1),ih,Finset.sum_range_succ _ (k+1),step]
    ring
end zfl
namespace zaq
open scoped BigOperators
open zad
theorem zsQ {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R]
    (f : Finset V → R) :
    (∑ S : Finset V,f S)=
      ∑ j∈Finset.range (Fintype.card V+1), ∑ S∈(Finset.univ : Finset V).powersetCard j,f S := by
  have hm : Set.MapsTo (Finset.card : Finset V → ℕ) (Finset.univ : Finset (Finset V))
      (Finset.range (Fintype.card V+1)) := by
    intro S _
    simp only [Finset.coe_range,Set.mem_Iio]
    exact Nat.lt_succ_of_le (Finset.card_le_univ _)
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  ext S
  simp [Finset.mem_powersetCard]
theorem znA (n : ℚ) (hn : n≠0) (k j : ℕ) (hj : j≤ k) :
    n ^ (k-j)/n=n ^ k*(n⁻¹) ^ (j+1) := by
  conv_rhs=> rw [← Nat.sub_add_cancel hj,pow_add]
  rw [inv_pow,pow_succ n j]
  field_simp [hn]
noncomputable def zaC {V Y : Type*} [Fintype Y] [DecidableEq V] (q : Y → V) (i : V) : ℚ :=
  (Fintype.card {y : Y//q y=i} : ℚ)
theorem zht {Y V : Type*} [Fintype V] [Fintype Y] [DecidableEq V] (q : Y → V) :
    ∑ x : V,zaC q x=(Fintype.card Y : ℚ) := by
  classical
  unfold zaC
  rw [← Nat.cast_sum, ← Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv q)]
theorem zry {Y V : Type*} [Fintype V] [Fintype Y] [DecidableEq V] [Nonempty V]
    (q : Y → V) (hY : 0 < Fintype.card Y) :
    let n : ℚ :=Fintype.card Y
    let k :=Fintype.card V
    let e :=zaI.e (Finset.univ : Finset V) (zaC q)
    (Nat.card (zdf q) : ℚ)=
      n^k* ∑ j∈Finset.range k,(j.factorial : ℚ)*(n⁻¹)^(j+2)*
        (n*e (j+1) - (j+2 : ℕ)*e (j+2)) := by
  dsimp only
  let n : ℚ :=Fintype.card Y
  let k :=Fintype.card V
  let w :=zaC q
  let e :=zaI.e (Finset.univ : Finset V) w
  have hn : n≠0 := by dsimp [n]; exact_mod_cast (Nat.ne_of_gt hY)
  rw [zgc q hY,zsQ,Finset.sum_range_succ']
  have hzero : (∑ S∈(Finset.univ : Finset V).powersetCard 0,zde q S)=0 := by
    simp [zde]
  rw [hzero,add_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < k :=Finset.mem_range.mp hj
  have hF (S : Finset V) (hS : S∈(Finset.univ : Finset V).powersetCard (j+1)) :
      zde q S=
        (n^k*(j.factorial : ℚ)*(n⁻¹)^(j+2))*
          ((∑ i∈S,w i)* ∏ i∈S,w i) := by
    have hc :=(Finset.mem_powersetCard.mp hS).2
    have hne : S.Nonempty :=Finset.card_pos.mp (by omega)
    unfold zde
    rw [if_pos hne,hc,Nat.add_sub_cancel]
    change (↑j.factorial : ℚ)*(∏ i∈S,w i)*
        (n ^ (k-(j+1))*((∑ i∈S,w i)/n))=_
    rw [show n ^ (k-(j+1))*((∑ i∈S,w i)/n)=
      (n ^ (k-(j+1))/n)* ∑ i∈S,w i by ring,
      znA n hn k (j+1) (by omega)]
    ring
  rw [Finset.sum_congr rfl hF, ← Finset.mul_sum]
  change (n^k*(j.factorial : ℚ)*(n⁻¹)^(j+2))*
      zaI.u (Finset.univ : Finset V) w (j+1)=_
  rw [zaI.u_eq]
  have hw : ∑ i : V,w i=n :=zht q
  rw [hw]
  change (n^k*(j.factorial : ℚ)*(n⁻¹)^(j+2))*
      (n*e (j+1) - ((j+1 : ℕ)+1 : ℚ)*e (j+1+1))=
    n^k*((j.factorial : ℚ)*(n⁻¹)^(j+2)*
      (n*e (j+1) - (j+2 : ℕ)*e (j+2)))
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  ring
theorem e_one {V R : Type*} [DecidableEq V] [CommRing R] (S : Finset V) (w : V → R) :
    zaI.e S w 1= ∑ i∈S,w i := by
  classical
  unfold zaI.e
  rw [Finset.powersetCard_one,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i hi
  simp
theorem zgX {Y V : Type*} [Fintype V] [Fintype Y] [DecidableEq V] [Nonempty V]
    (q : Y → V) (hY : 0 < Fintype.card Y) :
    let n : ℚ :=Fintype.card Y
    let k :=Fintype.card V
    let e :=zaI.e (Finset.univ : Finset V) (zaC q)
    (Nat.card (zdf q) : ℚ)=
      n^k*(1 - ∑ j∈Finset.range k,(j.factorial : ℚ)*(n⁻¹)^(j+2)*e (j+2)) := by
  dsimp only
  let n : ℚ :=Fintype.card Y
  let k :=Fintype.card V
  let e :=zaI.e (Finset.univ : Finset V) (zaC q)
  have hn : n≠0 := by dsimp [n]; exact_mod_cast (Nat.ne_of_gt hY)
  have hx : n⁻¹*n=1 :=inv_mul_cancel₀ hn
  have h_one : e 1=n := by unfold e;rw [e_one]; exact zht q
  have kpos : 0 < k :=Fintype.card_pos
  obtain ⟨r,hr⟩ :=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt kpos)
  have hd : e (r+2)=0 := by
    unfold e zaI.e
    rw [Finset.powersetCard_eq_empty.mpr]
    · simp
    · simp only [Finset.card_univ]
      change k < r+2
      omega
  rw [zry q hY]
  change (n^k* ∑ j∈Finset.range k,(j.factorial : ℚ)*(n⁻¹)^(j+2)*
    (n*e (j+1) - (j+2 : ℕ)*e (j+2)))=_
  rw [hr,zfl.zgF ℚ e n⁻¹ n hx r,hd,h_one,hx]
  simp [n,k,hr,e]
end zaq
namespace zaq
open scoped BigOperators
open zad zaB zcT
variable {Y V : Type*}
abbrev zoy (q : Y → V) (l : V → Y) (x : V) :=
  {a : V → Y//(uGraph (q ∘ a)).Connected∧a x=l x}
abbrev znp (l : V → Y) (x : V) :=
  {a : ({x} : Set V) → Y// ∀ i,a i=l x}
theorem zmy (l : V → Y) (x : V) : Nat.card (znp l x)=1 := by
 letI : Unique (znp l x) :=
   ⟨⟨⟨fun _=> l x,fun _=> rfl⟩⟩,fun a=> Subtype.ext (funext a.2)⟩
 simp
theorem znD {q : Y → V} {l : V → Y} (ql : ∀ x,q (l x)=x)
    [Nonempty V] (x : V) (a : V → Y) :
    ((uGraph (q ∘ a)).Connected∧a x=l x)↔
      (∀ i : ({x} : Set V),a i=l x)∧ ∀ i : Tail ({x} : Set V),
        zdY (zba {x} ∘ q ∘ (fun u : Tail ({x} : Set V)=> a u)) i := by
  have both (ha : a x=l x) :
      (uGraph (q ∘ a)).Connected↔ ∀ i : Tail ({x} : Set V),
        zdY (zba {x} ∘ q ∘ (fun u : Tail ({x} : Set V)=> a u)) i := by
    have hx : (q ∘ a) x=x := by simp [ha,ql]
    have cl : Set.MapsTo (q ∘ a) ({x} : Set V) {x} := by
      intro y hy
      have e : y=x :=hy
      subst y
      exact hx
    letI : Nonempty (({x} : Set V)) :=⟨⟨x,rfl⟩⟩
    rw [zcu (q ∘ a) {x} cl]
    have hCh : (uGraph (cl.restrict : ({x} : Set V) → ({x} : Set V))).Connected := by
      apply (zcF _).mpr
      intro u v
      have e : u=v :=Subtype.ext ((show u.val=x from u.2).trans (show v.val=x from v.2).symm)
      exact e ▸ zfN _ u
    exact and_iff_right hCh
  constructor
  · rintro ⟨hConn,ha⟩
    exact ⟨fun i=> (show i.val=x from i.2).symm ▸ ha,(both ha).mp hConn⟩
  · rintro ⟨hh,ht⟩
    have ha : a x=l x :=hh ⟨x,rfl⟩
    exact ⟨(both ha).mpr ht,ha⟩
theorem zqo [Fintype V] [Fintype Y] [DecidableEq V] [Nonempty V]
    (q : Y → V) (l : V → Y) (ql : ∀ x,q (l x)=x) (x : V) (hY : 0 < Fintype.card Y) :
    (Nat.card (zoy q l x) : ℚ)=
      (Fintype.card Y : ℚ)^(Fintype.card V - 1)*
        ((Fintype.card {y : Y//q y=x} : ℚ)/(Fintype.card Y : ℚ)) := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (znD ql x)),
    znq ({x} : Set V) (fun a=> ∀ i,a i=l x)
      (fun b=> ∀ i,zdY (zba {x} ∘ q ∘ b) i),
    zmy,one_mul,zrl q {x} hY,
    zrK,zks]
  letI : Unique (({x} : Set V)) :=
    ⟨⟨⟨x,rfl⟩⟩,fun a=> Subtype.ext (show a.val=x from a.2)⟩
  simp [Fintype.card_unique,Fintype.sum_unique]
end zaq
namespace zaq
open scoped BigOperators
open zad zaB zcT
variable {Y V : Type*}
theorem zkF {q : Y → V} {l : V → Y} (ql : ∀ x,q (l x)=x)
    (a : V → Y) (h : (uGraph (q ∘ a)).Connected) {x y : V}
    (hx : a x=l x) (hy : a y=l y) : x=y := by
  by_contra hn
  apply zcx (f:=q ∘ a) hn _ _ (h x y)
  · simp [hx,ql]
  · simp [hy,ql]
abbrev zib (q : Y → V) (l : V → Y) :=
  {a : V → Y//(uGraph (q ∘ a)).Connected∧ ∃ x,a x=l x}
abbrev zlm (q : Y → V) (l : V → Y) :=
  {a : V → Y//(uGraph (q ∘ a)).Connected∧ ∀ x,a x≠l x}
noncomputable def zsO {q : Y → V} {l : V → Y} (ql : ∀ x,q (l x)=x) :
    zib q l ≃ (Σ x : V,zoy q l x) := by
  classical
  let invert : (Σ x : V,zoy q l x) → zib q l :=fun a=>
    ⟨a.2.1,a.2.2.1,⟨a.1,a.2.2.2⟩⟩
  let give : zib q l → (Σ x : V,zoy q l x) :=fun a=>
    ⟨Classical.choose a.2.2,⟨a.1,a.2.1,Classical.choose_spec a.2.2⟩⟩
  refine ⟨give,invert,fun _=> rfl,?_⟩
  have align {x y : V} (h : x=y) {a : zoy q l x} {b : zoy q l y}
      (e : a.1=b.1) : HEq a b := by
    subst y
    exact heq_of_eq (Subtype.ext e)
  intro a
  have e : (give (invert a)).1=a.1 :=
    zkF ql a.2.1 a.2.2.1 (Classical.choose_spec (invert a).2.2) a.2.2.2
  exact Sigma.ext e (align e rfl)
theorem zpY [Fintype V] [Fintype Y] [DecidableEq V] (q : Y → V) :
    ∑ x : V,(Fintype.card {y : Y//q y=x} : ℚ)=(Fintype.card Y : ℚ) := by
  classical
  rw [← Nat.cast_sum, ← Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv q)]
theorem zsF [Fintype V] [Fintype Y] [DecidableEq V] [Nonempty V]
    (q : Y → V) (l : V → Y) (ql : ∀ x,q (l x)=x) (hY : 0 < Fintype.card Y) :
    (Nat.card (zib q l) : ℚ)=(Fintype.card Y : ℚ)^(Fintype.card V - 1) := by
  classical
  rw [Nat.card_congr (zsO ql),Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum]
  simp_rw [← Nat.card_eq_fintype_card,zqo q l ql _ hY]
  have hn : (Fintype.card Y : ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hY)
  rw [← Finset.mul_sum, ← Finset.sum_div,zpY q,div_self hn,mul_one]
  simp only [Nat.card_eq_fintype_card]
end zaq
namespace zaq
open scoped BigOperators
open zad
variable {Y V : Type*}
abbrev zeT (q : Y → V) := {a : V → Y//(uGraph (q ∘ a)).Connected}
noncomputable def zrC (q : Y → V) (l : V → Y) :
    zlm q l ⊕ zib q l ≃ zeT q := by
  classical
  let p : zeT q → Prop :=fun a=> ∀ x,a.1 x≠l x
  let eg : zlm q l ≃ {a : zeT q//p a} := {
    toFun :=fun a=> ⟨⟨a.1,a.2.1⟩,a.2.2⟩
    invFun :=fun a=> ⟨a.1.1,a.1.2,a.2⟩
    left_inv :=fun _=> rfl
    right_inv :=fun _=> rfl }
  have he (a : zeT q) : (∃ x,a.1 x=l x)↔ ¬ p a := by simp [p]
  let eb : zib q l ≃ {a : zeT q// ¬ p a} := {
    toFun :=fun a=> ⟨⟨a.1,a.2.1⟩,(he ⟨a.1,a.2.1⟩).mp a.2.2⟩
    invFun :=fun a=> ⟨a.1.1,a.1.2,(he a.1).mpr a.2⟩
    left_inv :=fun _=> rfl
    right_inv :=fun _=> rfl }
  exact (Equiv.sumCongr eg eb).trans (Equiv.sumCompl p)
theorem zjZ [Fintype V] [Fintype Y] [DecidableEq V] [Nonempty V]
    (q : Y → V) (l : V → Y) (ql : ∀ x,q (l x)=x) (hY : 0 < Fintype.card Y) :
    (Nat.card (zlm q l) : ℚ)=
      (Nat.card (zeT q) : ℚ) - (Fintype.card Y : ℚ) ^ (Fintype.card V - 1) := by
  have h :=Nat.card_congr (zrC q l)
  rw [Nat.card_sum] at h
  have h' :=congrArg (fun n : ℕ=> (n : ℚ)) h
  push_cast at h'
  rw [zsF q l ql hY] at h'
  linarith
end zaq
namespace zad
open Function
theorem zdv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (q : V → W) (hedge : ∀ a b,G.Adj a b → H.Reachable (q a) (q b))
    {a b : V} (h : G.Reachable a b) : H.Reachable (q a) (q b) := by
  obtain ⟨w⟩ :=h
  induction w with
  | nil=> rfl
  | cons h w ih=> exact (hedge _ _ h).trans ih
theorem zcD {V W : Type*} [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (q : V → W) (hq : Function.Surjective q)
    (hf : ∀ a b,q a=q b → G.Reachable a b)
    (push : ∀ a b,G.Adj a b → H.Reachable (q a) (q b))
    (lift : ∀ a b,H.Adj a b → ∃ x y,q x=a∧q y=b∧G.Reachable x y) :
    G.Connected↔H.Connected := by
  constructor
  · intro h
    apply SimpleGraph.Connected.mk
    intro a b
    obtain ⟨x,rfl⟩ :=hq a
    obtain ⟨y,rfl⟩ :=hq b
    exact zdv q push (h x y)
  · intro h
    classical
    choose rep hrep using hq
    have hl (a b : W) (e : H.Adj a b) : G.Reachable (rep a) (rep b) := by
      obtain ⟨x,y,hx,hy,hh⟩ :=lift a b e
      have e1 :=hf (rep a) x ((hrep a).trans hx.symm)
      have e2 :=hf y (rep b) (hy.trans (hrep b).symm)
      exact e1.trans (hh.trans e2)
    apply SimpleGraph.Connected.mk
    intro x y
    have h1 : G.Reachable x (rep (q x)) :=hf _ _ (hrep _).symm
    have h2 : G.Reachable (rep (q y)) y :=hf _ _ (hrep _)
    exact h1.trans ((zdv rep hl (h (q x) (q y))).trans h2)
theorem zjB {U : Type*} (p f : U → U)
    (h : ∀ i,p i≠i → f i=p i) {a b : U} :
    (uGraph p).Reachable a b → (uGraph f).Reachable a b := by
  have hf (i : U) : (uGraph f).Reachable i (p i) := by
    by_cases he : p i=i
    · rw [he]
    · rw [← h i he]
      exact zau f i
  apply zdv id
  intro i j h'
  obtain ⟨_,e|e⟩ :=(SimpleGraph.fromRel_adj _ _ _).1 h'
  · exact e ▸ hf i
  · exact e ▸ (hf j).symm
theorem zdm {U W : Type*} [Nonempty U] [Nonempty W]
    (p f : U → U) (g : W → W) (q : U → W)
    (hq : Surjective q)
    (hfiber : ∀ a b,q a=q b↔(uGraph p).Reachable a b)
    (hf : ∀ i,p i≠i → f i=p i)
    (hfree : ∀ i,p i=i → g (q i)=q (f i))
    (hclosed : ∀ c,g c≠c → ∃ i,q i=c∧p i=i) :
    (uGraph f).Connected↔(uGraph g).Connected := by
  apply zcD (uGraph f) (uGraph g) q hq
  · intro a b h
    exact zjB p f hf ((hfiber a b).mp h)
  · have step (i : U) : (uGraph g).Reachable (q i) (q (f i)) := by
      by_cases he : p i=i
      · rw [← hfree i he]
        exact zau g (q i)
      · have h : q i=q (f i) := by
          rw [hf i he]
          exact (hfiber _ _).mpr (zau p i)
        rw [h]
    intro a b ha
    obtain ⟨_,e|e⟩ :=(SimpleGraph.fromRel_adj _ _ _).1 ha
    · exact e ▸ step a
    · exact e ▸ (step b).symm
  · intro a b ha
    obtain ⟨hab,e|e⟩ :=(SimpleGraph.fromRel_adj _ _ _).1 ha
    · obtain ⟨i,hi,hp⟩ :=hclosed a (by rw [e]; exact hab.symm)
      refine ⟨i,f i,hi, ?_,zau f i⟩
      rw [← hfree i hp,hi,e]
    · obtain ⟨i,hi,hp⟩ :=hclosed b (by rw [e]; exact hab)
      refine ⟨f i,i, ?_,hi,(zau f i).symm⟩
      rw [← hfree i hp,hi,e]
def zgI {U : Type*} (p : U → U) :=
  { f : U → U// ∀ i,p i≠i → f i=p i }
noncomputable def zdg {U : Type*} (p : U → U) :
    zgI p ≃ ({i : U//p i=i} → U) := by
  classical
  refine ⟨fun f i=> f.1 i,fun a=> ⟨fun i=> if h : p i=i then a ⟨i,h⟩ else p i, ?_⟩, ?_, ?_⟩
  · intro i hi
    simp [hi]
  · intro f
    apply Subtype.ext
    funext i
    by_cases h : p i=i
    · simp [h]
    · simp [h,f.2 i h]
  · intro a
    funext i
    simp [i.property]
abbrev Free {U : Type*} (p : U → U) := {i : U//p i=i}
def zav {U : Type*} (p : U → U) : Prop :=
  ∀ x : U, ∃ k : ℕ,p ((p^[k]) x)=(p^[k]) x
noncomputable def zao {U : Type*} {p : U → U} (h : zav p) (x : U) : Free p :=
  ⟨(p^[Classical.choose (h x)]) x,Classical.choose_spec (h x)⟩
theorem zbA {U : Type*} {p : U → U} (h : zav p) (x : U) :
    (uGraph p).Reachable x (zao h x) :=
  zaA p x (Classical.choose (h x))
theorem zcB {U : Type*} {p : U → U} (h : zav p) (x : Free p) :
    zao h x=x := by
  apply Subtype.ext
  exact zbF x.property _
theorem zea {U : Type*} {p : U → U} (h : zav p) (x y : U) :
    zao h x=zao h y↔(uGraph p).Reachable x y := by
  constructor
  · intro e
    exact (zbA h x).trans (e.symm ▸ zbA h y).symm
  · intro hxy
    apply Subtype.ext
    by_contra hne
    exact zcx hne (zao h x).property (zao h y).property
      ((zbA h x).symm.trans (hxy.trans (zbA h y)))
theorem zpC {U : Type*} {p : U → U} (h : zav p) :
    Function.Surjective (zao h) :=fun i=> ⟨i,zcB h i⟩
abbrev zbb {U : Type*} (p : U → U) :=
  {f : zgI p//(uGraph f.1).Connected∧ ∀ x,f.1 x≠x}
noncomputable def zii {U : Type*} [Nonempty U] {p : U → U}
    (h : zav p) :
    zbb p ≃
      {a : Free p → U//(uGraph (zao h ∘ a)).Connected∧ ∀ i,a i≠i} := by
  classical
  haveI : Nonempty (Free p) :=⟨zao h (Classical.choice inferInstance)⟩
  have eqv (f : zgI p) :
      ((uGraph f.1).Connected∧ ∀ x,f.1 x≠x)↔
        ((uGraph (zao h ∘ (zdg p f))).Connected∧
          ∀ i,zdg p f i≠i) := by
    refine and_congr ?_ ?_
    · apply zdm p f.1 _ (zao h) (zpC h) (zea h) f.2
      · intro i hi
        rw [show zao h i=(⟨i,hi⟩ : Free p) from zcB h ⟨i,hi⟩]
        rfl
      · intro c _
        exact ⟨c,zcB h c,c.property⟩
    · refine ⟨fun hl i=> hl i,?_⟩
      intro hl i
      by_cases hi : p i=i
      · exact hl ⟨i,hi⟩
      · rw [f.2 i hi]; exact hi
  exact (Equiv.subtypeEquivRight eqv).trans (Equiv.subtypeEquiv (zdg p) (fun _=> Iff.rfl))
def zgt {I : Type*} (a : I → Option I) : Option I → Option I :=fun i=> i.bind a
theorem zjA {I : Type*} {a : I → Option I}
    (h : (uGraph (zgt a)).Connected) (i : I) : a i≠some i := by
  intro e
  have h1 : zgt a (some i)=some i :=e
  have h2 : zgt a none=none :=rfl
  exact zcx (by simp) h1 h2 (h (some i) none)
noncomputable def zhV {U : Type*} [Nonempty U]
    {p : U → U} (q : U → Option (Free p)) (hq : Function.Surjective q)
    (hfiber : ∀ a b,q a=q b↔(uGraph p).Reachable a b)
    (hf : ∀ i : Free p,q i=some i) :
    zbb p ≃
      {a : Free p → U//(uGraph (zgt (q ∘ a))).Connected} := by
  classical
  have eqv (f : zgI p) :
      ((uGraph f.1).Connected∧ ∀ x,f.1 x≠x)↔
        (uGraph (zgt (q ∘ (zdg p f)))).Connected := by
    have hcc : (uGraph f.1).Connected↔(uGraph (zgt (q ∘ (zdg p f)))).Connected := by
      apply zdm p f.1 _ q hq hfiber f.2
      · intro i hi
        rw [show q i=some (⟨i,hi⟩ : Free p) from hf ⟨i,hi⟩]
        rfl
      · intro c hc
        cases c with
        | none=> exact False.elim (hc rfl)
        | some i=> exact ⟨i,hf i,i.property⟩
    refine ⟨fun h1=> hcc.mp h1.1,fun h1=> ⟨hcc.mpr h1,?_⟩⟩
    intro i
    by_cases hi : p i=i
    · intro hl
      apply zjA h1 ⟨i,hi⟩
      change q (f.1 i)=some ⟨i,hi⟩
      rw [hl]
      exact hf ⟨i,hi⟩
    · rw [f.2 i hi]; exact hi
  exact (Equiv.subtypeEquivRight eqv).trans (Equiv.subtypeEquiv (zdg p) (fun _=> Iff.rfl))
end zad
namespace zes
open scoped BigOperators
noncomputable def weight (P : Prop) : ℚ := by classical exact if P then 1 else 0
lemma zoB (P Q : Prop) : weight (P∧Q)=weight P*weight Q := by
  classical
  by_cases hP : P <;> by_cases hQ : Q <;> simp [weight,hP,hQ]
lemma zjP {A : Type*} [Fintype A] (P : A → Prop) :
    (∑ a : A,weight (P a))=(Nat.card {a : A//P a} : ℚ) := by
  classical
  unfold weight
  rw [← Finset.sum_filter,Nat.card_eq_fintype_card,
    Fintype.card_of_subtype (Finset.univ.filter P)]
  · simp
  · simp
lemma zpF {I : Type*} (T : Finset I) (B : I → Prop) (c : ℚ) :
    (∏ i∈T,c*weight (B i))=
      c ^ T.card*weight (∀ i∈T,B i) := by
  classical
  induction T using Finset.induction_on with
  | empty=> simp [weight]
  | insert x T hx ih=>
    rw [Finset.prod_insert hx,ih,Finset.card_insert_of_notMem hx,pow_succ,Finset.forall_mem_insert,
        zoB]
    ring
lemma zoL {I : Type*} [Fintype I] [DecidableEq I] (B : I → Prop) :
    weight (∀ i, ¬ B i)=
      ∑ T : Finset I,(-1 : ℚ)^T.card*weight (∀ i∈T,B i) := by
  classical
  have point (i : I) : (-1 : ℚ)*weight (B i)+1=weight (¬ B i) := by
    by_cases h : B i <;> simp [weight,h]
  have factors : (∏ i : I,((-1 : ℚ)*weight (B i)+1))=weight (∀ i, ¬ B i) := by
    simp_rw [point]
    simpa using zpF (Finset.univ : Finset I) (fun i=> ¬ B i) (1 : ℚ)
  rw [← factors,Finset.prod_add]
  simp only [Finset.prod_const_one,mul_one,Finset.powerset_univ]
  exact Finset.sum_congr rfl (fun T _=> zpF T B (-1))
theorem zny {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    (P : A → Prop) (B : A → I → Prop) :
    (Nat.card {a : A//P a∧ ∀ i, ¬ B a i} : ℚ)=
      ∑ T : Finset I,(-1 : ℚ)^T.card*(Nat.card {a : A//P a∧ ∀ i∈T,B a i} : ℚ) := by
  rw [← zjP]
  simp_rw [zoB,zoL,Finset.mul_sum,mul_left_comm (weight _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  rw [← Finset.mul_sum]
  congr 1
  rw [← zjP]
  simp_rw [zoB]
end zes
namespace zad
open scoped BigOperators
variable {V : Type*} [DecidableEq V]
def force (h : V → V) (T : Finset V) (x : V) : V :=if x∈T then h x else x
theorem zoG (h : V → V) (h0 : ∀ x,h x≠x) (T : Finset V) (x : V) :
    force h T x≠x↔x∈T := by
  by_cases hx : x∈T <;> simp [force,hx,h0]
abbrev zrs (h : V → V) (T : Finset V) :=
  {f : V → V//((uGraph f).Connected∧ ∀ i,f i≠i)∧ ∀ i∈T,f i=h i}
def zrQ (h : V → V) (h0 : ∀ x,h x≠x) (T : Finset V) :
    zrs h T ≃ zbb (force h T) where
  toFun f :=⟨⟨f.1,fun i hi=> by
    have hm :=(zoG h h0 T i).mp hi
    simpa [force,hm] using f.2.2 i hm⟩,f.2.1⟩
  invFun f :=⟨f.1.1,f.2,fun i hi=> by
    simpa [force,hi] using f.1.2 i ((zoG h h0 T i).mpr hi)⟩
  left_inv _ :=rfl
  right_inv _ :=rfl
theorem zqe [Fintype V] (h : V → V) (h0 : ∀ x,h x≠x) :
    (Nat.card {f : V → V//((uGraph f).Connected∧ ∀ i,f i≠i)∧ ∀ i,f i≠h i} : ℚ)=
      ∑ T : Finset V,(-1 : ℚ)^T.card*(Nat.card (zbb (force h T)) : ℚ) := by
  rw [zes.zny
    (fun f : V → V=> (uGraph f).Connected∧ ∀ i,f i≠i)
    (fun f i=> f i=h i)]
  apply Finset.sum_congr rfl
  intro T _
  rw [Nat.card_congr (zrQ h h0 T)]
end zad
namespace zaq
open scoped BigOperators
open zad zaB zeV
theorem zkd {Y V : Type*} [Fintype V] [Fintype Y] [DecidableEq V] [Nonempty V]
    (q : Y → V) (l : V → Y) (ql : ∀ x,q (l x)=x) (hY : 0 < Fintype.card Y) :
    let n : ℚ :=Fintype.card Y
    let k :=Fintype.card V
    let e :=zaI.e (Finset.univ : Finset V) (zaC q)
    (Nat.card (zlm q l) : ℚ)=
      n^k*(1 - n⁻¹ - ∑ j∈Finset.range k,(j.factorial : ℚ)*(n⁻¹)^(j+2)*e (j+2)) := by
  dsimp only
  rw [zjZ q l ql hY,zgX q hY]
  let n : ℚ :=Fintype.card Y
  let k :=Fintype.card V
  have hn : n≠0 := by dsimp [n]; exact_mod_cast (Nat.ne_of_gt hY)
  have kpos : 0 < k :=Fintype.card_pos
  have hN : n^(k-1)=n^k*n⁻¹ := by
    obtain ⟨m,hm⟩ :=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt kpos)
    rw [hm,Nat.succ_sub_one,pow_succ,mul_assoc,mul_inv_cancel₀ hn,mul_one]
  change _ - n^(k-1)=_
  rw [hN]
  ring
theorem zhK {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    (p : U → U) (h : zav p) :
    let n : ℚ :=Fintype.card U
    let k :=Fintype.card (Free p)
    let e :=zaI.e (Finset.univ : Finset (Free p)) (zaC (zao h))
    (Nat.card (zbb p) : ℚ)=
      n^k*(1 - n⁻¹ - ∑ j∈Finset.range k,(j.factorial : ℚ)*(n⁻¹)^(j+2)*e (j+2)) := by
  letI : Nonempty (Free p) :=⟨zao h (Classical.choice inferInstance)⟩
  dsimp only
  rw [Nat.card_congr (zii h)]
  exact zkd (zao h) (fun i : Free p=> i) (zcB h) Fintype.card_pos
theorem zhx {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    (p : U → U) (q : U → Option (Free p))
    (hq : Function.Surjective q) (hfibre : ∀ a b,q a=q b↔(uGraph p).Reachable a b)
    (hfix : ∀ i : Free p,q i=some i) :
    (Nat.card (zbb p) : ℚ)=
      (Fintype.card U : ℚ)^(Fintype.card (Free p))*
        (zey q/(Fintype.card U : ℚ)) := by
  rw [Nat.card_congr (zhV q hq hfibre hfix)]
  exact zjC q Fintype.card_pos
end zaq
namespace zad
open Function
variable {U : Type*}
def zaw (p : U → U) (i : Free p) : (uGraph p).ConnectedComponent :=
  (uGraph p).connectedComponentMk i
theorem ziK (p : U → U) : Function.Injective (zaw p) := by
 intro a b e
 apply Subtype.ext
 by_contra h
 exact zcx h a.2 b.2 (SimpleGraph.ConnectedComponent.exact e)
abbrev zah (p : U → U) :=
  {c : (uGraph p).ConnectedComponent//c∉Set.range (zaw p)}
noncomputable def zbQ (p : U → U) :
    (Free p ⊕ zah p) ≃ (uGraph p).ConnectedComponent := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective (zaw p) (ziK p))
    (Equiv.refl _)).trans (Equiv.sumCompl (· ∈Set.range (zaw p)))
theorem zmE (p : U → U) (i : Free p) :
    zbQ p (Sum.inl i)=zaw p i := by
  classical
  simp [zbQ,Equiv.ofInjective]
noncomputable def zaJ (p : U → U) (x : U) : Free p ⊕ zah p :=
  (zbQ p).symm ((uGraph p).connectedComponentMk x)
theorem zfc (p : U → U) (a b : U) :
    zaJ p a=zaJ p b↔(uGraph p).Reachable a b := by
  unfold zaJ
  constructor
  · intro h
    exact SimpleGraph.ConnectedComponent.exact ((zbQ p).symm.injective h)
  · intro h
    exact congrArg (zbQ p).symm (SimpleGraph.ConnectedComponent.sound h)
theorem zfs (p : U → U) : Function.Surjective (zaJ p) := by
 intro x
 let c :=zbQ p x
 obtain ⟨u,hu⟩ : ∃ u,(uGraph p).connectedComponentMk u=c :=
   SimpleGraph.ConnectedComponent.ind (fun u=> ⟨u,rfl⟩) c
 exact ⟨u, by unfold zaJ;rw [hu]; exact (zbQ p).symm_apply_apply x⟩
theorem zeh (p : U → U) (i : Free p) :
    zaJ p i=Sum.inl i := by
  unfold zaJ
  rw [show (uGraph p).connectedComponentMk i=zaw p i from rfl, ← zmE]
  exact (zbQ p).symm_apply_apply (Sum.inl i)
noncomputable def znH {p : U → U} (a : Free p → U) :
    Free p ⊕ zah p → Free p ⊕ zah p
  | Sum.inl i=> zaJ p (a i)
  | Sum.inr c=> Sum.inr c
theorem znd {p : U → U} [Nonempty U] (f : zgI p) :
    (uGraph f.1).Connected↔(uGraph (znH (zdg p f))).Connected := by
  letI : Nonempty (Free p ⊕ zah p) :=
    ⟨zaJ p (Classical.choice inferInstance)⟩
  apply zdm p f.1 _ (zaJ p)
    (zfs p) (zfc p) f.2
  · intro i hi
    rw [show zaJ p i=Sum.inl (⟨i,hi⟩ : Free p) from zeh p ⟨i,hi⟩]
    rfl
  · intro c h
    cases c with
    | inl i=> exact ⟨i,zeh p i,i.2⟩
    | inr c=> exact False.elim (h rfl)
theorem zfP [Nonempty U] (p : U → U)
    (a b : zah p) (h : a≠b) :
    Nat.card (zbb p)=0 := by
  haveI : IsEmpty (zbb p) :=⟨fun f=> by
    have hf :=(znd f.1).mp f.2.1
    have hn : (Sum.inr a : Free p ⊕ zah p)≠Sum.inr b :=fun e=> h (Sum.inr.inj e)
    exact zcx hn rfl rfl (hf _ _)⟩
  simp
def zfE (I C : Type*) [Unique C] : I ⊕ C ≃ Option I where
  toFun :=Sum.elim some (fun _=> none)
  invFun :=fun a=> a.elim (Sum.inr default) Sum.inl
  left_inv := by
    rintro (i|c)
    · rfl
    · exact congrArg Sum.inr (Unique.default_eq c)
  right_inv := by
    rintro (_|_) <;> rfl
noncomputable def zaG (p : U → U) [Unique (zah p)] :
    U → Option (Free p) :=
  zfE _ _ ∘ zaJ p
theorem zgG (p : U → U) [Unique (zah p)] :
    Function.Surjective (zaG p) :=
  (zfE _ _).surjective.comp (zfs p)
theorem zgr (p : U → U) [Unique (zah p)] (a b : U) :
    zaG p a=zaG p b↔(uGraph p).Reachable a b := by
  unfold zaG
  rw [Function.comp_apply,Function.comp_apply,Equiv.apply_eq_iff_eq,zfc]
theorem zgq (p : U → U) [Unique (zah p)] (i : Free p) :
    zaG p i=some i := by
  simp [zaG,zeh,zfE]
end zad
namespace zad
open Function
variable {U : Type*}
theorem zhh {p : U → U} (x : U) (i : Free p) :
    (uGraph p).Reachable x i↔ ∃ k,(p^[k]) x=i := by
  constructor
  · intro h
    obtain ⟨a,b,e⟩ :=zaP h
    rw [zbF i.2 b] at e
    exact ⟨a,e⟩
  · rintro ⟨k,hk⟩
    exact hk ▸ zaA p x k
theorem zcC (p : U → U) :
    zav p↔IsEmpty (zah p) := by
  constructor
  · intro h
    refine ⟨fun c=> ?_⟩
    obtain ⟨u,hu⟩ : ∃ u,(uGraph p).connectedComponentMk u=c.1 :=
      SimpleGraph.ConnectedComponent.ind (fun u=> ⟨u,rfl⟩) c.1
    apply c.2
    refine ⟨zao h u,?_⟩
    exact (SimpleGraph.ConnectedComponent.sound (zbA h u)).symm.trans hu
  · intro h x
    have hmem : (uGraph p).connectedComponentMk x∈Set.range (zaw p) := by
      classical
      by_contra he
      exact h.false ⟨_,he⟩
    obtain ⟨i,hi⟩ :=hmem
    obtain ⟨k,hk⟩ :=(zhh x i).mp (SimpleGraph.ConnectedComponent.exact hi.symm)
    exact ⟨k,hk.symm ▸ i.2⟩
theorem zhS {p : U → U} {x : U} (hx : zar p x) (i : Free p)
    (h : (uGraph p).Reachable x i) : x=i := by
  obtain ⟨k,hk⟩ :=(zhh x i).mp h
  have hc : Set.MapsTo p ({i.val} : Set U) {i.val} := by
    intro y hy
    have hE : y=i.val :=hy
    subst y
    exact i.2
  exact zbU hc hx ⟨k,hk⟩
theorem zeH {p : U → U} {x : U} (hx : zar p x) (hn : p x≠x) :
    (uGraph p).connectedComponentMk x∉Set.range (zaw p) := by
  rintro ⟨i,hi⟩
  have h :=zhS hx i (SimpleGraph.ConnectedComponent.exact hi.symm)
  exact hn (h.symm ▸ i.2)
end zad
namespace zad
open Function
variable {U : Type*} [DecidableEq U]
end zad
namespace zae
open scoped BigOperators Polynomial
open Polynomial
variable {I : Type*} [DecidableEq I]
noncomputable def zbJ (n : ℚ) (w : I → ℚ) (S : Finset I) : ℚ[X] :=
  C (n^S.card)* ∏ i∈S,(C (w i/n)*X+1)
theorem zox (n : ℚ) (w : I → ℚ) (S : Finset I) :
    zbJ n w S=C (n^S.card)*
      ∑ T∈S.powerset,C (∏ i∈T,w i/n)*X^T.card := by
  classical
  unfold zbJ
  rw [Finset.prod_add]
  simp only [Finset.prod_const_one,mul_one,Finset.prod_mul_distrib,
    Finset.prod_const]
  simp_rw [map_prod]
theorem zge (n : ℚ) (w : I → ℚ) (S : Finset I) (k : ℕ) :
    (zbJ n w S).coeff k=
      n^S.card* ∑ T∈S.powersetCard k, ∏ i∈T,w i/n := by
  classical
  rw [zox,coeff_C_mul,finset_sum_coeff]
  congr 1
  simp_rw [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext T
  simp [Finset.mem_powersetCard,eq_comm]
@[simp] theorem forestPoly_const (n : ℚ) (w : I → ℚ) (S : Finset I) :
    (zbJ n w S).coeff 0=n^S.card := by
  rw [zge]
  simp
noncomputable def zbp (n : ℚ) (b : ℕ) (P : ℚ[X]) : ℚ :=
  (1-n⁻¹)*P.coeff 0 -
    ∑ j∈Finset.range b,(j.factorial : ℚ)*P.coeff (j+2)
theorem zpw (n : ℚ) (b : ℕ) (P Q : ℚ[X]) :
    zbp n b (P+Q)=zbp n b P+zbp n b Q := by
  unfold zbp
  simp_rw [coeff_add,mul_add,Finset.sum_add_distrib]
  ring
theorem zoR (n k : ℚ) (b : ℕ) (P : ℚ[X]) :
    zbp n b (C k*P)=k*zbp n b P := by
  unfold zbp
  simp_rw [coeff_C_mul]
  rw [mul_sub,Finset.mul_sum]
  simp_rw [mul_left_comm _ k]
  try ring
theorem zpB {J : Type*} (n : ℚ) (b : ℕ) (S : Finset J) (P : J → ℚ[X]) :
    zbp n b (∑ i∈S,P i)= ∑ i∈S,zbp n b (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty=> simp [zbp]
  | insert i S hi ih=> simp [Finset.sum_insert,hi,zpw,ih]
def zfQ (n : ℚ) (R : ℚ) : ℚ :=R/n^2
noncomputable def tally (n : ℚ) (b : ℕ) (P : ℚ[X]) (R : ℚ) : ℚ :=
  zbp n b P+zfQ n R
end zae
namespace zae
open scoped BigOperators Polynomial
open Polynomial zad zaq zaB
theorem zkC {I : Type*} [DecidableEq I]
    (n : ℚ) (w : I → ℚ) (S : Finset I) (k : ℕ) :
    (zbJ n w S).coeff k=
      n^S.card*((n⁻¹)^k*zaI.e S w k) := by
  classical
  rw [zge]
  unfold zaI.e
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  simp only [div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_const,(Finset.mem_powersetCard.mp hT).2]
  exact mul_comm _ _
theorem ziS {I : Type*} [DecidableEq I]
    (n : ℚ) (w : I → ℚ) (S : Finset I) (k : ℕ) (hk : S.card < k) :
    (zbJ n w S).coeff k=0 := by
  rw [zge,Finset.powersetCard_eq_empty.mpr hk]
  simp
theorem zgn {I : Type*} [DecidableEq I]
    (n : ℚ) (w : I → ℚ) (S : Finset I) (b : ℕ) (hb : S.card≤ b) :
    zbp n b (zbJ n w S)=zbp n S.card (zbJ n w S) := by
  unfold zbp
  congr 1
  symm
  apply Finset.sum_subset (Finset.range_mono hb)
  intro j _ hj
  have hJ : S.card≤ j :=Nat.le_of_not_gt (fun he=> hj (Finset.mem_range.mpr he))
  rw [ziS n w S _ (by omega)]
  simp
theorem zlM {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    (p : U → U) (h : zav p) :
    let n : ℚ :=Fintype.card U
    let S : Finset (Free p) :=Finset.univ
    (Nat.card (zbb p) : ℚ)=
      zbp n (Fintype.card U) (zbJ n (zaC (zao h)) S) := by
  dsimp
  let n : ℚ :=Fintype.card U
  let S : Finset (Free p) :=Finset.univ
  let w :=zaC (zao h)
  change _=zbp n (Fintype.card U) (zbJ n w S)
  have hle : S.card≤ Fintype.card U := by
    dsimp [S]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  rw [zgn n w S _ hle,zhK p h]
  unfold zbp
  rw [forestPoly_const]
  change n^S.card*(1-n⁻¹-∑ j∈Finset.range S.card,(j.factorial : ℚ)*n⁻¹^(j+2)*
      zaI.e S w (j+2))=_
  rw [mul_sub,Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro j _
    rw [zkC]
    ring
end zae
namespace zae
open scoped BigOperators Polynomial
open Polynomial zad zaq zaB
noncomputable def zhs {U : Type*} (p : U → U) (h : ¬ zav p)
    (hs : Subsingleton (zah p)) : Unique (zah p) :=
  ⟨⟨Classical.choice (not_isEmpty_iff.mp (fun hE=> h ((zcC p).mpr hE)))⟩,
    fun _=> hs.elim _ _⟩
noncomputable def zgQ {U : Type*} [Fintype U] [DecidableEq U]
    (p : U → U) [Unique (zah p)] : ℚ :=
  let n : ℚ :=Fintype.card U
  n*n^Fintype.card (Free p)*zey (zaG p)
noncomputable def entry {U : Type*} [Fintype U] [DecidableEq U] (p : U → U) : ℚ[X] × ℚ := by
  classical
  exact if h : zav p then
    (zbJ (Fintype.card U) (zaC (zao h)) Finset.univ,0)
  else if hs : Subsingleton (zah p) then
    letI :=zhs p h hs
    (0,zgQ p)
  else (0,0)
theorem zru {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U] (p : U → U) :
    (Nat.card (zbb p) : ℚ)=
      tally (Fintype.card U) (Fintype.card U) (entry p).1 (entry p).2 := by
  classical
  by_cases hf : zav p
  · simp [entry,hf,tally,zfQ,zlM p hf]
  · by_cases hs : Subsingleton (zah p)
    · letI :=zhs p hf hs
      rw [zhx p (zaG p)
        (zgG p) (zgr p) (zgq p)]
      rw [entry,dif_neg hf,dif_pos hs]
      simp only [Prod.fst,Prod.snd,zgQ,tally,zfQ,zbp,
        coeff_zero,mul_zero,Finset.sum_const_zero,sub_zero,zero_add]
      have hn : (Fintype.card U : ℚ)≠0 := by exact_mod_cast (Fintype.card_ne_zero)
      field_simp [hn]
      try ring
    · letI : Nontrivial (zah p) :=not_subsingleton_iff_nontrivial.mp hs
      obtain ⟨a,b,hab⟩ :=exists_pair_ne (zah p)
      rw [zfP p a b hab]
      simp [entry,hf,hs,tally,zfQ,zbp]
noncomputable def znv {U : Type*} [Fintype U] [DecidableEq U] (h : U → U) : ℚ[X] :=
  ∑ T : Finset U,C ((-1 : ℚ)^T.card)*(entry (force h T)).1
noncomputable def ziM {U : Type*} [Fintype U] [DecidableEq U] (h : U → U) : ℚ :=
  ∑ T : Finset U,(-1 : ℚ)^T.card*(entry (force h T)).2
theorem zoT {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    (h : U → U) (hh : ∀ x,h x≠x) :
    (Nat.card {f : U → U//((uGraph f).Connected∧ ∀ i,f i≠i)∧ ∀ i,f i≠h i} : ℚ)=
      tally (Fintype.card U) (Fintype.card U) (znv h) (ziM h) := by
  rw [zqe h hh]
  simp_rw [zru]
  unfold tally znv ziM zfQ
  rw [zpB,Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T _
  rw [zoR]
  ring
end zae
namespace zad
open Function
variable {V W : Type*}
theorem zfe (p : V → V) (q : W → W) (x : V) (k : ℕ) :
    ((Sum.map p q)^[k]) (Sum.inl x)=Sum.inl ((p^[k]) x) := by
  induction k with
  | zero=> rfl
  | succ k ih=> rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih];rfl
theorem zfp (p : V → V) (q : W → W) (x : W) (k : ℕ) :
    ((Sum.map p q)^[k]) (Sum.inr x)=Sum.inr ((q^[k]) x) := by
  induction k with
  | zero=> rfl
  | succ k ih=> rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih];rfl
theorem zfB (p : V → V) (q : W → W) (x y : V) :
    (uGraph (Sum.map p q)).Reachable (Sum.inl x) (Sum.inl y)↔(uGraph p).Reachable x y := by
  simp_rw [zca,Join,zfe,Sum.inl.injEq]
theorem zfw (p : V → V) (q : W → W) (x y : W) :
    (uGraph (Sum.map p q)).Reachable (Sum.inr x) (Sum.inr y)↔(uGraph q).Reachable x y := by
  simp_rw [zca,Join,zfp,Sum.inr.injEq]
theorem zfh (p : V → V) (q : W → W) (x : V) (y : W) :
    ¬ (uGraph (Sum.map p q)).Reachable (Sum.inl x) (Sum.inr y) := by
  simp_rw [zca,Join,zfe,zfp]
  simp
theorem zcz (p : V → V) (q : W → W) :
    zav (Sum.map p q)↔zav p∧zav q := by
  constructor
  · intro h
    constructor
    · intro x
      obtain ⟨k,hk⟩ :=h (Sum.inl x)
      rw [zfe] at hk
      exact ⟨k,Sum.inl.inj hk⟩
    · intro x
      obtain ⟨k,hk⟩ :=h (Sum.inr x)
      rw [zfp] at hk
      exact ⟨k,Sum.inr.inj hk⟩
  · rintro ⟨hp,hq⟩ (x|y)
    · obtain ⟨k,hk⟩ :=hp x
      exact ⟨k, by rw [zfe]; exact congrArg Sum.inl hk⟩
    · obtain ⟨k,hk⟩ :=hq y
      exact ⟨k, by rw [zfp]; exact congrArg Sum.inr hk⟩
def zgN (p : V → V) (q : W → W) (i : Free p) : Free (Sum.map p q) :=
  ⟨Sum.inl i,congrArg Sum.inl i.2⟩
def zgH (p : V → V) (q : W → W) (i : Free q) : Free (Sum.map p q) :=
  ⟨Sum.inr i,congrArg Sum.inr i.2⟩
def zfS (p : V → V) (q : W → W) : Free p ⊕ Free q ≃ Free (Sum.map p q) where
  toFun :=Sum.elim (zgN p q) (zgH p q)
  invFun :=fun i=> match i with
    | ⟨Sum.inl x,h⟩=> Sum.inl ⟨x,Sum.inl.inj h⟩
    | ⟨Sum.inr x,h⟩=> Sum.inr ⟨x,Sum.inr.inj h⟩
  left_inv := by rintro (i|i) <;> rfl
  right_inv := by rintro ⟨(x|y),h⟩ <;> rfl
theorem zfW {p : V → V} {q : W → W} (hh : zav (Sum.map p q)) (hp : zav p) (x : V) :
    zao hh (Sum.inl x)=zgN p q (zao hp x) := by
  have he : (uGraph (Sum.map p q)).Reachable (Sum.inl x) (Sum.inl (zao hp x : V)) :=
    (zfB p q _ _).mpr (zbA hp x)
  have ee :=(zea hh _ _).mpr he
  exact ee.trans (zcB hh (zgN p q (zao hp x)))
theorem zhj {p : V → V} {q : W → W} (hh : zav (Sum.map p q)) (hq : zav q) (x : W) :
    zao hh (Sum.inr x)=zgH p q (zao hq x) := by
  have he : (uGraph (Sum.map p q)).Reachable (Sum.inr x) (Sum.inr (zao hq x : W)) :=
    (zfw p q _ _).mpr (zbA hq x)
  have ee :=(zea hh _ _).mpr he
  exact ee.trans (zcB hh (zgH p q (zao hq x)))
theorem zoh (p : V → V) (q : W → W) : Function.Injective (zgN p q) := by
 intro x y e
 exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val e))
theorem zow (p : V → V) (q : W → W) : Function.Injective (zgH p q) := by
 intro x y e
 exact Subtype.ext (Sum.inr.inj (congrArg Subtype.val e))
def zoJ {p : V → V} {q : W → W} (hh : zav (Sum.map p q))
    (hp : zav p) (hq : zav q) (i : Free p) :
    {x : V ⊕ W//zao hh x=zgN p q i} ≃ {x : V//zao hp x=i} where
  toFun z := by
    rcases z with ⟨(x|y),he⟩
    · exact ⟨x,zoh p q ((zfW hh hp x).symm.trans he)⟩
    · exact False.elim (Sum.inr_ne_inl (congrArg Subtype.val ((zhj hh hq y).symm.trans he)))
  invFun x :=⟨Sum.inl x.1,(zfW hh hp x.1).trans (congrArg (zgN p q) x.2)⟩
  left_inv := by
    rintro ⟨(x|y),he⟩
    · rfl
    · exact False.elim (Sum.inr_ne_inl (congrArg Subtype.val ((zhj hh hq y).symm.trans he)))
  right_inv _ :=rfl
def zoK {p : V → V} {q : W → W} (hh : zav (Sum.map p q))
    (hp : zav p) (hq : zav q) (i : Free q) :
    {x : V ⊕ W//zao hh x=zgH p q i} ≃ {x : W//zao hq x=i} where
  toFun z := by
    rcases z with ⟨(x|y),he⟩
    · exact False.elim (Sum.inl_ne_inr (congrArg Subtype.val ((zfW hh hp x).symm.trans he)))
    · exact ⟨y,zow p q ((zhj hh hq y).symm.trans he)⟩
  invFun x :=⟨Sum.inr x.1,(zhj hh hq x.1).trans (congrArg (zgH p q) x.2)⟩
  left_inv := by
    rintro ⟨(x|y),he⟩
    · exact False.elim (Sum.inl_ne_inr (congrArg Subtype.val ((zfW hh hp x).symm.trans he)))
    · rfl
  right_inv _ :=rfl
end zad
namespace zae
open scoped BigOperators Polynomial
open Polynomial zad zaq
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
set_option maxHeartbeats 900000 in
theorem zpe (n : ℚ) (p : V → V) (q : W → W)
    (hp : zav p) (hq : zav q) (hh : zav (Sum.map p q)) :
    zbJ n (zaC (zao hh)) Finset.univ=
      zbJ n (zaC (zao hp)) Finset.univ*
      zbJ n (zaC (zao hq)) Finset.univ := by
  classical
  let ep :=zfS p q
  let w :=zaC (zao hh)
  let w1 :=zaC (zao hp)
  let w2 :=zaC (zao hq)
  have hc : Fintype.card (Free (Sum.map p q))=Fintype.card (Free p)+Fintype.card (Free q) :=
    (Fintype.card_congr ep).symm.trans Fintype.card_sum
  have h1 (i : Free p) : w (ep (Sum.inl i))=w1 i := by
    change (Fintype.card {x : V ⊕ W//zao hh x=zgN p q i} : ℚ)=
      (Fintype.card {x : V//zao hp x=i} : ℚ)
    exact_mod_cast Fintype.card_congr (zoJ hh hp hq i)
  have h2 (i : Free q) : w (ep (Sum.inr i))=w2 i := by
    change (Fintype.card {x : V ⊕ W//zao hh x=zgH p q i} : ℚ)=
      (Fintype.card {x : W//zao hq x=i} : ℚ)
    exact_mod_cast Fintype.card_congr (zoK hh hp hq i)
  have he : (∏ i,(C (w i/n)*X+1))=
      (∏ i,(C (w1 i/n)*X+1))*(∏ i,(C (w2 i/n)*X+1)) := by
    rw [← Equiv.prod_comp ep (fun i=> C (w i/n)*X+1),Fintype.prod_sum_type]
    simp_rw [h1,h2]
  unfold zbJ
  rw [Finset.card_univ,Finset.card_univ,Finset.card_univ,hc,pow_add,C_mul]
  change _*(∏ i,(C (w i/n)*X+1))=
    (_*(∏ i,(C (w1 i/n)*X+1)))*(_*(∏ i,(C (w2 i/n)*X+1)))
  rw [he]
  ring
end zae
namespace zae
open scoped BigOperators Polynomial
open Polynomial zad zaq
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
noncomputable def zas {U : Type*} [Fintype U] [DecidableEq U] (n : ℚ) (p : U → U) : ℚ[X] := by
  classical
  exact if h : zav p then zbJ n (zaC (zao h)) Finset.univ else 0
theorem znz (n : ℚ) (p : V → V) (q : W → W) :
    zas n (Sum.map p q)=zas n p*zas n q := by
  classical
  by_cases hp : zav p <;> by_cases hq : zav q
  · have hh :=(zcz p q).mpr ⟨hp,hq⟩
    rw [zas,zas,zas,dif_pos hh,dif_pos hp,dif_pos hq]
    exact zpe n p q hp hq hh
  · have hh : ¬ zav (Sum.map p q) :=fun hh=> hq ((zcz p q).mp hh).2
    simp [zas,hh,hp,hq]
  · have hh : ¬ zav (Sum.map p q) :=fun hh=> hp ((zcz p q).mp hh).1
    simp [zas,hh,hp,hq]
  · have hh : ¬ zav (Sum.map p q) :=fun hh=> hp ((zcz p q).mp hh).1
    simp [zas,hh,hp,hq]
theorem zrW (p : V → V) (q : W → W) (T : Finset (V ⊕ W)) :
    force (Sum.map p q) T=Sum.map (force p T.toLeft) (force q T.toRight) := by
  funext x
  rcases x with x|x
  · by_cases h : Sum.inl x∈T <;> simp [force,h]
  · by_cases h : Sum.inr x∈T <;> simp [force,h]
noncomputable def zaQ {U : Type*} [Fintype U] [DecidableEq U] (n : ℚ) (h : U → U) : ℚ[X] :=
  ∑ T : Finset U,C ((-1 : ℚ)^T.card)*zas n (force h T)
theorem zrr (n : ℚ) (p : V → V) (q : W → W) :
    zaQ n (Sum.map p q)=zaQ n p*zaQ n q := by
  classical
  unfold zaQ
  let e : Finset (V ⊕ W) ≃ Finset V × Finset W :=Finset.sumEquiv.toEquiv
  conv_lhs=> rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B _
  rw [zrW,znz,← Finset.card_toLeft_add_card_toRight,pow_add,C_mul]
  have ea : (e.symm (A,B)).toLeft=A :=congrArg Prod.fst (e.apply_symm_apply (A,B))
  have eb : (e.symm (A,B)).toRight=B :=congrArg Prod.snd (e.apply_symm_apply (A,B))
  rw [ea,eb]
  ring
end zae
namespace zad
open Function
variable {V W : Type*}
def zrR (p : V → V) (q : W → W) :
    (uGraph p).ConnectedComponent → (uGraph (Sum.map p q)).ConnectedComponent :=
  Quot.lift (fun x=> (uGraph (Sum.map p q)).connectedComponentMk (Sum.inl x))
    (fun x y hr=> SimpleGraph.ConnectedComponent.sound ((zfB p q x y).mpr hr))
def zrN (p : V → V) (q : W → W) :
    (uGraph q).ConnectedComponent → (uGraph (Sum.map p q)).ConnectedComponent :=
  Quot.lift (fun x=> (uGraph (Sum.map p q)).connectedComponentMk (Sum.inr x))
    (fun x y hr=> SimpleGraph.ConnectedComponent.sound ((zfw p q x y).mpr hr))
noncomputable def zbk (p : V → V) (q : W → W) :
    (uGraph p).ConnectedComponent ⊕ (uGraph q).ConnectedComponent ≃
      (uGraph (Sum.map p q)).ConnectedComponent := by
  let f :=Sum.elim (zrR p q) (zrN p q)
  apply Equiv.ofBijective f
  constructor
  · rintro (a|b) (c|d)
    · exact SimpleGraph.ConnectedComponent.ind₂ (fun a c he=> congrArg Sum.inl
        (SimpleGraph.ConnectedComponent.sound ((zfB p q a c).mp
          (SimpleGraph.ConnectedComponent.exact he)))) a c
    · refine SimpleGraph.ConnectedComponent.ind (G :=uGraph p) (fun a=> ?_) a
      exact SimpleGraph.ConnectedComponent.ind (G :=uGraph q) (fun d he=> False.elim
        (zfh p q a d (SimpleGraph.ConnectedComponent.exact he))) d
    · refine SimpleGraph.ConnectedComponent.ind (G :=uGraph q) (fun b=> ?_) b
      exact SimpleGraph.ConnectedComponent.ind (G :=uGraph p) (fun c he=> False.elim
        (zfh p q c b (SimpleGraph.ConnectedComponent.exact he.symm))) c
    · exact SimpleGraph.ConnectedComponent.ind₂ (fun b d he=> congrArg Sum.inr
        (SimpleGraph.ConnectedComponent.sound ((zfw p q b d).mp
          (SimpleGraph.ConnectedComponent.exact he)))) b d
  · intro c
    refine SimpleGraph.ConnectedComponent.ind (G :=uGraph (Sum.map p q)) (fun z=> ?_) c
    rcases z with x|y
    · exact ⟨Sum.inl ((uGraph p).connectedComponentMk x),rfl⟩
    · exact ⟨Sum.inr ((uGraph q).connectedComponentMk y),rfl⟩
theorem zeq (p : V → V) (q : W → W) (i : Free p) :
    zbk p q (Sum.inl (zaw p i))=zaw (Sum.map p q) (zgN p q i) :=rfl
theorem zep (p : V → V) (q : W → W) (i : Free q) :
    zbk p q (Sum.inr (zaw q i))=zaw (Sum.map p q) (zgH p q i) :=rfl
theorem zhO (p : V → V) (q : W → W) (a : (uGraph p).ConnectedComponent) :
    a∉Set.range (zaw p)↔
      zbk p q (Sum.inl a)∉Set.range (zaw (Sum.map p q)) := by
  constructor
  · intro h
    rintro ⟨i,hi⟩
    obtain ⟨u,hu⟩ :=(zfS p q).surjective i
    subst i
    cases u with
    | inl z=>
      change zaw (Sum.map p q) (zgN p q z)=_ at hi
      rw [← zeq] at hi
      exact h ⟨z,Sum.inl.inj ((zbk p q).injective hi)⟩
    | inr z=>
      change zaw (Sum.map p q) (zgH p q z)=_ at hi
      rw [← zep] at hi
      exact Sum.inr_ne_inl ((zbk p q).injective hi)
  · intro h
    rintro ⟨i,hi⟩
    exact h ⟨zgN p q i,(zeq p q i).symm.trans
      (congrArg (fun x=> zbk p q (Sum.inl x)) hi)⟩
theorem zmg (p : V → V) (q : W → W) (a : (uGraph q).ConnectedComponent) :
    a∉Set.range (zaw q)↔
      zbk p q (Sum.inr a)∉Set.range (zaw (Sum.map p q)) := by
  constructor
  · intro h
    rintro ⟨i,hi⟩
    obtain ⟨u,hu⟩ :=(zfS p q).surjective i
    subst i
    cases u with
    | inl z=>
      change zaw (Sum.map p q) (zgN p q z)=_ at hi
      rw [← zeq] at hi
      exact Sum.inl_ne_inr ((zbk p q).injective hi)
    | inr z=>
      change zaw (Sum.map p q) (zgH p q z)=_ at hi
      rw [← zep] at hi
      exact h ⟨z,Sum.inr.inj ((zbk p q).injective hi)⟩
  · intro h
    rintro ⟨i,hi⟩
    exact h ⟨zgH p q i,(zep p q i).symm.trans
      (congrArg (fun x=> zbk p q (Sum.inr x)) hi)⟩
noncomputable def zqM (p : V → V) (q : W → W) :
    zah p ⊕ zah q ≃ zah (Sum.map p q) := by
  let e :=zbk p q
  let P :=fun x=> x∉Set.range (zaw (Sum.map p q))
  let e1 :=Equiv.subtypeEquivRight (zhO p q)
  let e2 :=Equiv.subtypeEquivRight (zmg p q)
  exact (Equiv.sumCongr e1 e2).trans
    ((Equiv.subtypeSum (p :=fun c=> P (e c))).symm.trans
      (Equiv.subtypeEquiv e (fun _=> Iff.rfl)))
theorem zfO {U : Type*} (p : U → U) (i : zah p) :
    zbQ p (Sum.inr i)=i.1 := by
  classical
  simp [zbQ]
theorem zmU {U : Type*} (p : U → U) [Unique (zah p)] (x : U) :
    zaG p x=none↔
      (uGraph p).connectedComponentMk x=(default : zah p).1 := by
  have hE : zaG p x=none↔zaJ p x=Sum.inr default := by
    let E :=zfE (Free p) (zah p)
    change E (zaJ p x)=E (Sum.inr default)↔_
    exact E.apply_eq_iff_eq
  rw [hE]
  constructor
  · intro hh
    have he :=congrArg (zbQ p) hh
    simpa [zaJ,zfO] using he
  · intro hh
    apply (zbQ p).injective
    simpa [zaJ,zfO] using hh
end zad
namespace zae
open scoped BigOperators Polynomial
open Polynomial zad zaq zaB
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
abbrev zbm {U : Type*} (p : U → U) :=
  {x : U//(uGraph p).connectedComponentMk x∉Set.range (zaw p)}
def zlY (p : V → V) (q : W → W) :
    zbm (Sum.map p q) ≃ zbm p ⊕ zbm q :=
  Equiv.subtypeSum.trans <| Equiv.sumCongr
    (Equiv.subtypeEquivRight (fun i=> (zhO p q ((uGraph p).connectedComponentMk i)).symm))
    (Equiv.subtypeEquivRight (fun i=> (zmg p q ((uGraph q).connectedComponentMk i)).symm))
theorem zpQ (p : V → V) (q : W → W) :
    Nat.card (zbm (Sum.map p q))=
      Nat.card (zbm p)+Nat.card (zbm q) :=
  (Nat.card_congr (zlY p q)).trans Nat.card_sum
theorem zme (p : V → V) (q : W → W) :
    Nat.card (zah (Sum.map p q))=
      Nat.card (zah p)+Nat.card (zah q) :=
  (Nat.card_congr (zqM p q)).symm.trans Nat.card_sum
theorem zmf (p : V → V) (q : W → W) :
    Fintype.card (Free (Sum.map p q))=Fintype.card (Free p)+Fintype.card (Free q) :=
  (Fintype.card_congr (zfS p q)).symm.trans Fintype.card_sum
theorem zaT {U : Type*} [Fintype U] (p : U → U) :
    Nat.card (zah p)=0↔zav p := by
  classical
  letI : Fintype (zah p) :=Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_eq_zero_iff,zcC]
theorem zdG {U : Type*} [Fintype U] (p : U → U) :
    Nat.card (zah p)=1↔ ¬ zav p∧Subsingleton (zah p) := by
  classical
  letI : Fintype (zah p) :=Fintype.ofFinite _
  constructor
  · intro he
    have nn :=Fintype.card_eq_one_iff_nonempty_unique.mp (Nat.card_eq_fintype_card.symm.trans he)
    obtain ⟨u⟩ :=nn
    exact ⟨fun hf=> by have hz :=(zaT p).mpr hf;omega,
      Subsingleton.intro (fun x y=> (u.uniq x).trans (u.uniq y).symm)⟩
  · rintro ⟨hf,hs⟩
    letI :=zhs p hf hs
    rw [Nat.card_eq_fintype_card,Fintype.card_unique]
noncomputable def zan {U : Type*} [Fintype U] [DecidableEq U] (n : ℚ) (p : U → U) : ℚ :=
  if Nat.card (zah p)=1 then
    n^(Fintype.card (Free p)+1)*(Nat.card (zbm p) : ℚ)
  else 0
theorem zkl {U : Type*} [Fintype U] [DecidableEq U] (n : ℚ) (p : U → U) :
    (zas n p).coeff 0=
      if Nat.card (zah p)=0 then n^Fintype.card (Free p) else 0 := by
  classical
  by_cases h : zav p
  · rw [zas,dif_pos h,if_pos ((zaT p).mpr h),forestPoly_const,Finset.card_univ]
  · have hn : ¬ Nat.card (zah p)=0 :=fun he=> h ((zaT p).mp he)
    rw [zas,dif_neg h,if_neg hn,coeff_zero]
theorem zfj {U : Type*} (f : U → U) (hf : zav f) :
    Nat.card (zbm f)=0 := by
  haveI : IsEmpty (zbm f) :=⟨fun x=> ((zcC f).mp hf).false ⟨_,x.2⟩⟩
  simp
theorem zjh (n : ℚ) (p : V → V) (q : W → W) :
    zan n (Sum.map p q)=
      zan n p*(zas n q).coeff 0+(zas n p).coeff 0*zan n q := by
  classical
  rw [zkl,zkl]
  unfold zan
  rw [zme,zmf,zpQ,Nat.cast_add]
  let a :=Nat.card (zah p)
  let b :=Nat.card (zah q)
  let A :=Fintype.card (Free p)
  let B :=Fintype.card (Free q)
  let P :=Nat.card (zbm p)
  let Q :=Nat.card (zbm q)
  change (if a+b=1 then n^(A+B+1)*(↑P+↑Q) else 0)=
    (if a=1 then n^(A+1)*↑P else 0)*(if b=0 then n^B else 0)+
      (if a=0 then n^A else 0)*(if b=1 then n^(B+1)*↑Q else 0)
  by_cases ha : a=0
  · have hP : P=0 :=zfj p ((zaT p).mp ha)
    by_cases hb : b=1
    · simp [ha,hP,hb,pow_add];ring
    · simp [ha,hP,hb]
  · by_cases hb : b=0
    · have hQ : Q=0 :=zfj q ((zaT q).mp hb)
      by_cases hc : a=1
      · simp [hb,hQ,hc,pow_add];ring
      · simp [hb,hQ,hc,ha]
    · have hab : ¬ a+b=1 := by omega
      simp [ha,hb,hab]
theorem zlS {U : Type*} [Fintype U] (p : U → U) [Unique (zah p)] :
    zey (zaG p)=(Nat.card (zbm p) : ℚ) := by
  classical
  have h (x : U) : zaG p x=none↔
      (uGraph p).connectedComponentMk x∉Set.range (zaw p) := by
    rw [zmU]
    constructor
    · intro hx
      exact hx ▸ (default : zah p).2
    · intro hx
      exact congrArg Subtype.val ((Unique.default_eq (⟨_,hx⟩ : zah p)).symm)
  unfold zey
  simp_rw [h]
  rw [← Finset.sum_filter,Nat.card_eq_fintype_card,
    Fintype.card_of_subtype (Finset.univ.filter fun x : U=> (uGraph p).connectedComponentMk x∉Set.range (zaw p))]
  · simp
  · simp
theorem zpp {U : Type*} [Fintype U] [DecidableEq U] (p : U → U) :
    (entry p).2=zan (Fintype.card U) p := by
  classical
  by_cases h : zav p
  · have hz :=(zaT p).mpr h
    rw [entry,dif_pos h,zan,if_neg (by omega)]
  · by_cases hs : Subsingleton (zah p)
    · letI :=zhs p h hs
      have ho :=(zdG p).mpr ⟨h,hs⟩
      rw [entry,dif_neg h,dif_pos hs,zan,if_pos ho]
      simp only [Prod.snd,zgQ,zlS,pow_succ]
      ring
    · have ho : ¬ Nat.card (zah p)=1 :=
        fun he=> hs ((zdG p).mp he).2
      rw [entry,dif_neg h,dif_neg hs,zan,if_neg ho]
end zae
namespace zae
open scoped BigOperators Polynomial
open Polynomial zad zaq zaB
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
noncomputable def zaM {U : Type*} [Fintype U] [DecidableEq U] (n : ℚ) (h : U → U) : ℚ :=
  ∑ T : Finset U,(-1 : ℚ)^T.card*zan n (force h T)
theorem zpi (n : ℚ) (p : V → V) (q : W → W) :
    zaM n (Sum.map p q)=
      zaM n p*(zaQ n q).coeff 0+(zaQ n p).coeff 0*zaM n q := by
  classical
  unfold zaM zaQ
  simp_rw [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul]
  let e : Finset (V ⊕ W) ≃ Finset V × Finset W :=Finset.sumEquiv.toEquiv
  conv_lhs=> rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A _
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro B _
  rw [zrW,zjh,← Finset.card_toLeft_add_card_toRight,pow_add]
  have ea : (e.symm (A,B)).toLeft=A :=congrArg Prod.fst (e.apply_symm_apply (A,B))
  have eb : (e.symm (A,B)).toRight=B :=congrArg Prod.snd (e.apply_symm_apply (A,B))
  rw [ea,eb]
  ring
theorem zgV {U : Type*} [Fintype U] [DecidableEq U] (h : U → U) :
    ziM h=zaM (Fintype.card U) h := by
  unfold ziM zaM
  simp_rw [zpp]
theorem zrx {U : Type*} [Fintype U] [DecidableEq U] (p : U → U) :
    (entry p).1=zas (Fintype.card U) p := by
  classical
  by_cases h : zav p
  · simp [entry,zas,h]
  · by_cases hh : Subsingleton (zah p) <;> simp [entry,zas,h,hh]
theorem zju {U : Type*} [Fintype U] [DecidableEq U] (h : U → U) :
    znv h=zaQ (Fintype.card U) h := by
  unfold znv zaQ
  simp_rw [zrx]
theorem znM {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    (h : U → U) (hh : ∀ x,h x≠x) :
    (Nat.card {f : U → U//((uGraph f).Connected∧ ∀ i,f i≠i)∧ ∀ i,f i≠h i} : ℚ)=
      tally (Fintype.card U) (Fintype.card U) (zaQ (Fintype.card U) h) (zaM (Fintype.card U) h) := by
  rw [← zju, ← zgV,zoT h hh]
end zae
namespace zad
open Function
variable {V : Type*}
def zbi (p : V → V) (a : V) : V ⊕ Unit → V ⊕ Unit
  | Sum.inl x=> Sum.inl (p x)
  | Sum.inr _=> Sum.inl a
def zcN (a : V) : V ⊕ Unit → V :=Sum.elim id (fun _=> a)
theorem zew (p : V → V) (a x : V) (k : ℕ) :
    ((zbi p a)^[k]) (Sum.inl x)=Sum.inl ((p^[k]) x) := by
  induction k with
  | zero=> rfl
  | succ k ih=> rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih];rfl
theorem zgf (p : V → V) (a : V) (x y : V ⊕ Unit) :
    (uGraph (zbi p a)).Reachable x y↔(uGraph p).Reachable (zcN a x) (zcN a y) := by
  have collapse (x : V ⊕ Unit) :
      (uGraph (zbi p a)).Reachable x (Sum.inl (zcN a x)) := by
    cases x with
    | inl x=> exact SimpleGraph.Reachable.refl _
    | inr u=> exact zau (zbi p a) (Sum.inr u)
  constructor
  · intro h
    apply zdv (zcN a) _ h
    intro z w e
    obtain ⟨_,e|e⟩ :=(SimpleGraph.fromRel_adj _ _ _).1 e
    · subst w
      cases z with
      | inl z=> exact zau p z
      | inr u=> exact SimpleGraph.Reachable.refl _
    · subst z
      cases w with
      | inl w=> exact (zau p w).symm
      | inr u=> exact SimpleGraph.Reachable.refl _
  · intro h
    refine (collapse x).trans ((?_ : (uGraph (zbi p a)).Reachable
      (Sum.inl (zcN a x)) (Sum.inl (zcN a y))).trans (collapse y).symm)
    obtain ⟨i,j,e⟩ :=zaP h
    apply zec
    exact ⟨i,j, by rw [zew,zew,e]⟩
noncomputable def zcL (p : V → V) (a : V) :
    (uGraph (zbi p a)).ConnectedComponent ≃ (uGraph p).ConnectedComponent := by
  let e :=Quot.lift (fun x=> (uGraph p).connectedComponentMk (zcN a x))
      (fun x y r=> SimpleGraph.ConnectedComponent.sound ((zgf p a x y).mp r))
  apply Equiv.ofBijective e
  constructor
  · exact SimpleGraph.ConnectedComponent.ind₂ (fun x y hr=>
      SimpleGraph.ConnectedComponent.sound ((zgf p a x y).mpr
        (SimpleGraph.ConnectedComponent.exact hr)))
  · refine SimpleGraph.ConnectedComponent.ind (fun x=> ?_)
    exact ⟨(uGraph (zbi p a)).connectedComponentMk (Sum.inl x),rfl⟩
def zaU (p : V → V) (a : V) : Free p ≃ Free (zbi p a) where
  toFun i :=⟨Sum.inl i,congrArg Sum.inl i.2⟩
  invFun :=fun i=> match i with
    | ⟨Sum.inl x,h⟩=> ⟨x,Sum.inl.inj h⟩
    | ⟨Sum.inr _,h⟩=> False.elim (Sum.inl_ne_inr h)
  left_inv _ :=rfl
  right_inv := by
    rintro ⟨(x|y),h⟩
    · rfl
    · exact False.elim (Sum.inl_ne_inr h)
theorem zfL (p : V → V) (a : V) : zav (zbi p a)↔zav p := by
 constructor
 · intro hy x
   obtain ⟨k,hk⟩ :=hy (Sum.inl x)
   rw [zew] at hk
   exact ⟨k,Sum.inl.inj hk⟩
 · rintro hx (x|u)
   · obtain ⟨k,hk⟩ :=hx x
     exact ⟨k, by rw [zew]; exact congrArg Sum.inl hk⟩
   · obtain ⟨k,hk⟩ :=hx a
     refine ⟨k+1, ?_⟩
     rw [Function.iterate_succ_apply, show zbi p a (Sum.inr u) = Sum.inl a from rfl, zew]
     exact congrArg Sum.inl hk
theorem zfn (p : V → V) (a : V) (h : zav p)
    (h' : zav (zbi p a)) (x : V ⊕ Unit) :
    zao h' x=zaU p a (zao h (zcN a x)) := by
  let i :=zao h (zcN a x)
  have he : (uGraph (zbi p a)).Reachable x (Sum.inl (i : V)) :=
    (zgf p a x (Sum.inl i)).mpr (zbA h (zcN a x))
  have er :=(zea h' _ _).mpr he
  exact er.trans (zcB h' (zaU p a i))
end zad
namespace zae
open scoped BigOperators Polynomial
open Polynomial zad zaq zaB
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem zku (p : V → V) (a : V) (h : zav p)
    (h' : zav (zbi p a)) (i : Free p) :
    zaC (zao h') (zaU p a i)=
      zaC (zao h) i+(if i=zao h a then 1 else 0) := by
  classical
  let E : {y : V ⊕ Unit//zao h' y=zaU p a i} ≃
      {x : V//zao h x=i} ⊕ {u : Unit//i=zao h a} :=
    Equiv.subtypeSum.trans (Equiv.sumCongr
      (Equiv.subtypeEquivRight (fun x=> by
        rw [zfn p a h h' (Sum.inl x)]
        exact (zaU p a).apply_eq_iff_eq))
      (Equiv.subtypeEquivRight (fun u=> by
        rw [zfn p a h h' (Sum.inr u)]
        exact ((zaU p a).apply_eq_iff_eq).trans eq_comm)))
  unfold zaC
  rw [Fintype.card_congr E,Fintype.card_sum,Nat.cast_add]
  by_cases e : i=zao h a
  · have hu : Fintype.card {u : Unit//i=zao h a} =1 := by
      have H : ∀ u : Unit,i=zao h a :=fun _=> e
      rw [Fintype.card_congr (Equiv.subtypeUnivEquiv H)]
      simp
    rw [hu,if_pos e];norm_num
  · haveI : IsEmpty {u : Unit//i=zao h a} :=⟨fun y=> e y.2⟩
    rw [show Fintype.card {u : Unit//i=zao h a} =0 from Fintype.card_eq_zero,if_neg e]
    norm_num
noncomputable def factor (n w : ℚ) : ℚ[X] :=C n+C w*X
theorem zdV {I : Type*} [DecidableEq I]
    (n : ℚ) (hn : n≠0) (w : I → ℚ) (S : Finset I) :
    zbJ n w S= ∏ i∈S,factor n (w i) := by
  unfold zbJ
  rw [C_pow, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _=> ?_
  unfold factor
  have hh : n*(w i/n)=w i := by field_simp
  rw [mul_add,mul_one,← mul_assoc,← C_mul,hh,add_comm]
noncomputable def zag (n : ℚ) (p : V → V) (a : V) : ℚ[X] := by
  classical
  exact if h : zav p then
    ∏ i : Free p,(if i=zao h a then 1 else factor n (zaC (zao h) i))
  else 0
theorem zhl {I R : Type*} [Fintype I] [DecidableEq I] [CommMonoid R]
    (r : I) (f : I → R) :
    (∏ i : I,f i)=f r* ∏ i : I,(if i=r then 1 else f i) := by
  classical
  have h1 : (∏ i : I,(if i=r then 1 else f i))= ∏ i∈Finset.univ.erase r,f i := by
    have work (i : I) : (if i=r then 1 else f i)=(if i≠r then f i else 1) := by
      by_cases e : i=r <;> simp [e]
    simp_rw [work]
    rw [← Finset.prod_filter]
    congr 1
    ext i
    simp
  rw [h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
theorem zrI (n : ℚ) (hn : n≠0) (p : V → V) (a : V) :
    zas n (zbi p a)=zas n p+X*zag n p a := by
  classical
  by_cases h : zav p
  · have h' :=(zfL p a).mpr h
    rw [zas,dif_pos h',zas,dif_pos h,zag,dif_pos h,
      zdV n hn,zdV n hn]
    let W : Free p → ℚ :=zaC (zao h)
    let r :=zao h a
    rw [← Equiv.prod_comp (zaU p a) (fun i=> factor n (zaC (zao h') i))]
    simp_rw [zku p a h h']
    change (∏ i : Free p,factor n (W i+if i=r then 1 else 0))=
      (∏ i : Free p,factor n (W i))+X* ∏ i : Free p,(if i=r then 1 else factor n (W i))
    rw [zhl r (fun i=> factor n (W i+if i=r then 1 else 0)),
      zhl r (fun i=> factor n (W i))]
    have hh : (∏ i : Free p,(if i=r then 1 else factor n (W i+if i=r then 1 else 0)))=
        ∏ i : Free p,(if i=r then 1 else factor n (W i)) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases e : i=r <;> simp [e]
    rw [hh]
    simp only [if_pos rfl]
    unfold factor
    simp only [C_add,if_true,C_1]
    ring
  · have h' : ¬ zav (zbi p a) :=fun hx=> h ((zfL p a).mp hx)
    simp [zas,zag,h,h']
theorem zrn (n : ℚ) (p : V → V) (a : V) :
    zag n (zbi p a) (Sum.inl a)=zag n p a := by
  classical
  by_cases h : zav p
  · have h' :=(zfL p a).mpr h
    rw [zag,dif_pos h',zag,dif_pos h]
    rw [← Equiv.prod_comp (zaU p a)]
    have hr : zao h' (Sum.inl a)=zaU p a (zao h a) :=
      zfn p a h h' (Sum.inl a)
    simp_rw [hr,(zaU p a).apply_eq_iff_eq,zku p a h h']
    apply Finset.prod_congr rfl
    intro i _
    by_cases e : i=zao h a <;> simp [e]
  · have h' : ¬ zav (zbi p a) :=fun hx=> h ((zfL p a).mp hx)
    simp [zag,h,h']
end zae
namespace zae
open scoped BigOperators Polynomial
open Polynomial Function zad zaq
theorem zdH {U : Type*} (p : U → U) (k : ℕ)
    (hh : ∀ i,p ((p^[k]) i)=(p^[k]) i)
    (hf : zav p) (i : U) :
    zao hf i=(⟨(p^[k]) i,hh i⟩ : Free p) := by
  have he :=(zea hf i ((p^[k]) i)).mpr (zaA p i k)
  exact he.trans (zcB hf ⟨_,hh i⟩)
def zap {U : Type*} [Fintype U] [DecidableEq U] (p : U → U) : Finset U :=
  Finset.univ.filter (fun i=> p i=i)
def zab {U : Type*} [Fintype U] [DecidableEq U] (p : U → U) (k : ℕ) (i : U) : ℕ :=
  (Finset.univ.filter fun x=> (p^[k]) x=i).card
theorem zjR {U : Type*} [Fintype U] [DecidableEq U] (p : U → U) (k : ℕ)
    (hh : ∀ i,p ((p^[k]) i)=(p^[k]) i) (hf : zav p) (i : Free p) :
    zaC (zao hf) i=(zab p k i : ℚ) := by
  unfold zaC zab
  congr 1
  exact Fintype.card_of_subtype _ (fun x=> by
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [zdH p k hh hf x]
    exact ⟨fun e=> Subtype.ext e,congrArg Subtype.val⟩)
theorem zal {U : Type*} [Fintype U] [DecidableEq U]
    (n : ℚ) (hn : n≠0) (p : U → U) (k : ℕ)
    (hh : ∀ i,p ((p^[k]) i)=(p^[k]) i) :
    zas n p= ∏ i∈zap p,(C n+C (zab p k i : ℚ)*X) := by
  classical
  let hf : zav p :=fun i=> ⟨k,hh i⟩
  rw [zas,dif_pos hf]
  unfold zbJ
  simp_rw [zjR p k hh hf]
  let g : U → ℚ[X] :=fun i=> C ((zab p k i : ℚ)/n)*X+1
  have hg : (∏ i : Free p,g i)= ∏ i∈zap p,g i :=
    (Finset.prod_subtype (F :=inferInstance) (zap p) (by simp [zap]) g).symm
  change C (n^(Finset.univ : Finset (Free p)).card)*(∏ i : Free p,g i)=_
  rw [hg]
  have hex : Fintype.card (Free p)=(zap p).card :=Fintype.card_of_subtype _ (by simp [zap])
  rw [Finset.card_univ,hex,C_pow, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold g
  have hh' : n*((zab p k i : ℚ)/n)=(zab p k i : ℚ) := by field_simp
  rw [mul_add,mul_one,← mul_assoc,← C_mul,hh',add_comm]
theorem zfV {U : Type*} [Fintype U] [DecidableEq U]
    (n : ℚ) (p : U → U) (x : U) (hp : zar p x) (hn : p x≠x) :
    zas n p=0 := by
  have hf : ¬ zav p := by
    intro h
    exact ((zcC p).mp h).false ⟨_,zeH hp hn⟩
  simp [zas,hf]
end zae
namespace zae
open scoped BigOperators Polynomial
open Polynomial Function zad zaq
variable {U : Type*} [Fintype U] [DecidableEq U]
theorem zai (n : ℚ) (p : U → U) (a : U) (k : ℕ)
    (hh : ∀ i,p ((p^[k]) i)=(p^[k]) i) :
    zag n p a=
      ∏ i∈(zap p).erase ((p^[k]) a),(C n+C (zab p k i : ℚ)*X) := by
  classical
  let hf : zav p :=fun i=> ⟨k,hh i⟩
  rw [zag,dif_pos hf]
  simp_rw [zjR p k hh hf]
  let r :=(p^[k]) a
  have he (i : Free p) : i=zao hf a↔i.val=r := by
    rw [zdH p k hh hf a]
    exact ⟨congrArg Subtype.val,fun e=> Subtype.ext e⟩
  simp_rw [he]
  let g : U → ℚ[X] :=fun i=> if i=r then 1 else factor n (zab p k i)
  have hg : (∏ i : Free p,g i)= ∏ i∈zap p,g i :=
    (Finset.prod_subtype (F :=inferInstance) (zap p) (by simp [zap]) g).symm
  change (∏ i : Free p,g i)=_
  rw [hg]
  unfold g factor
  have work (i : U) : (if i=r then (1:ℚ[X]) else C n+C (zab p k i : ℚ)*X)=
      if i≠r then C n+C (zab p k i : ℚ)*X else 1 := by
    by_cases e : i=r <;> simp [e]
  simp_rw [work]
  rw [← Finset.prod_filter]
  congr 1
  ext i
  simp [r,and_comm]
theorem zfu (n : ℚ) (p : U → U) (a x : U) (hp : zar p x) (hn : p x≠x) :
    zag n p a=0 := by
  have hf : ¬ zav p :=fun he=> ((zcC p).mp he).false ⟨_,zeH hp hn⟩
  simp [zag,hf]
noncomputable def zbu (n : ℚ) (p : U → U) (a : U) : ℚ[X] :=
  ∑ T : Finset U,C ((-1:ℚ)^T.card)*zag n (force p T) a
end zae
namespace zae
open scoped BigOperators Polynomial
open Polynomial zad zaq
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
theorem zmF (n : ℚ) (hn : n≠0) (p : V → V) (q : W → W) (a : V) :
    zag n (Sum.map p q) (Sum.inl a)=zag n p a*zas n q := by
  classical
  by_cases h : zav p <;> by_cases k : zav q
  · have hk :=(zcz p q).mpr ⟨h,k⟩
    rw [zag,dif_pos hk,zag,dif_pos h,zas,dif_pos k]
    let e :=zfS p q
    let w :=zaC (zao hk)
    let w1 :=zaC (zao h)
    let w2 :=zaC (zao k)
    have f1 (i : Free p) : w (e (Sum.inl i))=w1 i := by
      unfold w w1 zaC
      exact_mod_cast Fintype.card_congr (zoJ hk h k i)
    have f2 (i : Free q) : w (e (Sum.inr i))=w2 i := by
      unfold w w2 zaC
      exact_mod_cast Fintype.card_congr (zoK hk h k i)
    have r : zao hk (Sum.inl a)=e (Sum.inl (zao h a)) :=zfW hk h a
    rw [r,← Equiv.prod_comp e (fun i=> if i=e (Sum.inl (zao h a)) then 1 else factor n (w i)),
      Fintype.prod_sum_type]
    simp_rw [e.apply_eq_iff_eq,Sum.inl.injEq,Sum.inr_ne_inl,if_false,f1,f2]
    rw [zdV n hn]
  · have hh : ¬ zav (Sum.map p q) :=fun hh=> k ((zcz p q).mp hh).2
    simp [zag,zas,hh,h,k]
  · have hh : ¬ zav (Sum.map p q) :=fun hh=> h ((zcz p q).mp hh).1
    simp [zag,zas,hh,h,k]
  · have hh : ¬ zav (Sum.map p q) :=fun hh=> h ((zcz p q).mp hh).1
    simp [zag,zas,hh,h,k]
theorem zfA (n : ℚ) (hn : n≠0) :
    zas n (id : Unit → Unit)=factor n 1 := by
  have h (i : Unit) : id (((id : Unit → Unit)^[0]) i)=((id : Unit → Unit)^[0]) i :=rfl
  rw [zal n hn _ 0 h]
  rw [show zap (id : Unit → Unit)= {()} by decide,Finset.prod_singleton,
    show zab (id : Unit → Unit) 0 ()=1 by decide]
  norm_num [factor]
theorem zrD (p : V → V) (a : V) (T : Finset (V ⊕ Unit)) :
    force (zbi p a) T=
      if Sum.inr ()∈T then zbi (force p T.toLeft) a else Sum.map (force p T.toLeft) id := by
  funext v
  by_cases h : Sum.inr ()∈T <;> rcases v with v|u
  · by_cases hh : Sum.inl v∈T <;> simp [force,zbi,h,hh]
  · cases u;simp [force,zbi,h]
  · by_cases hh : Sum.inl v∈T <;> simp [force,zbi,h,hh]
  · cases u;simp [force,zbi,h]
theorem zfM {R : Type*} [CommRing R] (p : V → V) (a : V) (P : ((V ⊕ Unit) → (V ⊕ Unit)) → R) :
    (∑ T : Finset (V ⊕ Unit),(-1:R)^T.card*P (force (zbi p a) T))=
      ∑ T : Finset V,(-1:R)^T.card*
        (P (Sum.map (force p T) id) - P (zbi (force p T) a)) := by
  classical
  let e : Finset (V ⊕ Unit) ≃ Finset V × Finset Unit :=Finset.sumEquiv.toEquiv
  conv_lhs=> rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro A _
  have ee : (Finset.univ : Finset (Finset Unit))= {∅,{()}} := by decide
  rw [ee,Finset.sum_insert (by decide),Finset.sum_singleton]
  have ev (B : Finset Unit) : (e.symm (A,B)).toLeft=A :=
    congrArg Prod.fst (e.apply_symm_apply (A,B))
  have ew (B : Finset Unit) : (e.symm (A,B)).toRight=B :=
    congrArg Prod.snd (e.apply_symm_apply (A,B))
  have mem (B : Finset Unit) : Sum.inr ()∈e.symm (A,B)↔()∈B := by
    calc
      Sum.inr ()∈e.symm (A,B)↔()∈(e.symm (A,B)).toRight := by simp
      _↔()∈B := by rw [ew B]
  simp_rw [zrD,← Finset.card_toLeft_add_card_toRight,ev,ew,mem]
  simp only [Finset.notMem_empty,if_false,Finset.mem_singleton,if_true,Finset.card_empty,
    Finset.card_singleton,add_zero,pow_succ]
  ring
theorem zoD (n : ℚ) (hn : n≠0) (p : V → V) (a : V) :
    zaQ n (zbi p a)=
      (factor n 1 - 1)*zaQ n p - X*zbu n p a := by
  unfold zaQ zbu
  simp only [map_pow,map_neg,map_one]
  rw [zfM]
  simp_rw [znz,zfA n hn,zrI n hn]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro T _
  ring
theorem zms (n : ℚ) (hn : n≠0) (p : V → V) (a : V) :
    zbu n (zbi p a) (Sum.inl a)=
      (factor n 1 - 1)*zbu n p a := by
  unfold zbu
  simp only [map_pow,map_neg,map_one]
  rw [zfM p a (fun f=> zag n f (Sum.inl a))]
  simp_rw [zmF n hn,zfA n hn,zrn]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  ring
end zae
namespace zad
open Function
variable {V : Type*}
theorem zem (p : V → V) (a : V)
    (c : (uGraph (zbi p a)).ConnectedComponent) :
    c∉Set.range (zaw (zbi p a))↔
      zcL p a c∉Set.range (zaw p) := by
  have equiv (i : Free p) :
      zcL p a (zaw (zbi p a) (zaU p a i))=zaw p i :=rfl
  constructor
  · intro hc
    rintro ⟨i,hi⟩
    exact hc ⟨zaU p a i,(zcL p a).injective ((equiv i).trans hi)⟩
  · intro hc
    rintro ⟨i,hi⟩
    obtain ⟨j,rfl⟩ :=(zaU p a).surjective i
    exact hc ⟨j,(equiv j).symm.trans (congrArg (zcL p a) hi)⟩
noncomputable def zhm (p : V → V) (a : V) :
    zah (zbi p a) ≃ zah p :=
  Equiv.subtypeEquiv (zcL p a) (zem p a)
theorem zdC (p : V → V) (a : V) (x : V ⊕ Unit) :
    (uGraph (zbi p a)).connectedComponentMk x∉Set.range (zaw (zbi p a))↔
      (uGraph p).connectedComponentMk (zcN a x)∉Set.range (zaw p) :=
  zem p a _
end zad
namespace zae
open scoped BigOperators Polynomial
open Polynomial zad zaq zaB
variable {V : Type*} [Fintype V] [DecidableEq V]
def zfi (p : V → V) (a : V) : Prop :=
  (zad.uGraph p).connectedComponentMk a∉Set.range (zaw p)
noncomputable def zin (p : V → V) (a : V) : ℕ := by
  classical
  exact if zfi p a then 1 else 0
theorem znx (p : V → V) (a : V) :
    Nat.card (zbm (zbi p a))=
      Nat.card (zbm p)+zin p a := by
  classical
  let e : zbm (zbi p a) ≃ zbm p ⊕ {u : Unit//zfi p a} :=
    Equiv.subtypeSum.trans <| Equiv.sumCongr
      (Equiv.subtypeEquivRight (fun x=> zdC p a (Sum.inl x)))
      (Equiv.subtypeEquivRight (fun u=> zdC p a (Sum.inr u)))
  rw [Nat.card_congr e,Nat.card_sum]
  congr 1
  unfold zin
  by_cases he : zfi p a
  · rw [if_pos he]
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv (fun _=> he))).trans (by simp)
  · rw [if_neg he]
    haveI : IsEmpty {u : Unit//zfi p a} :=⟨fun x=> he x.2⟩
    simp
theorem zhX (p : V → V) (a : V) :
    Fintype.card (Free (zbi p a))=Fintype.card (Free p) :=
  Fintype.card_congr (zaU p a).symm
noncomputable def zaf (n : ℚ) (p : V → V) (a : V) : ℚ := by
  classical
  exact if Nat.card (zah p)=1∧zfi p a then n^(Fintype.card (Free p)+1) else 0
theorem zmO (n : ℚ) (p : V → V) (a : V) :
    zan n (zbi p a)=zan n p+zaf n p a := by
  classical
  rw [zan,Nat.card_congr (zhm p a),zhX,znx]
  unfold zan zaf zin
  by_cases h : Nat.card (zah p)=1
  · by_cases hh : zfi p a
    · rw [if_pos h,if_pos h,if_pos hh,if_pos ⟨h,hh⟩,Nat.cast_add]
      push_cast
      ring
    · rw [if_pos h,if_pos h,if_neg hh,if_neg (fun h' => hh h'.2),add_zero,add_zero]
  · rw [if_neg h,if_neg h,if_neg (fun e=> h e.1),zero_add]
theorem zma (n : ℚ) (p : V → V) (a : V) :
    zaf n (zbi p a) (Sum.inl a)=zaf n p a := by
  classical
  unfold zaf zfi
  rw [Nat.card_congr (zhm p a),zhX,zdC]
  rfl
end zae
namespace zae
open scoped BigOperators Polynomial
open Polynomial zad zaq zaB
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem zjL (n : ℚ) : zan n (id : Unit → Unit)=0 := by
 have h : zav (id : Unit → Unit) :=fun i=> ⟨0,rfl⟩
 have hz :=(zaT (id : Unit → Unit)).mpr h
 rw [zan,if_neg (by omega)]
theorem zia (n : ℚ) (hn : n≠0) (p : V → V) :
    zan n (Sum.map p (id : Unit → Unit))=n*zan n p := by
  rw [zjh,zjL,zfA n hn]
  simp [factor,mul_comm]
theorem zhC (n : ℚ) (p : V → V) (a : V) :
    zaf n (Sum.map p (id : Unit → Unit)) (Sum.inl a)=
      n*zaf n p a := by
  classical
  have hF : zav (id : Unit → Unit) :=fun _=> ⟨0,rfl⟩
  have hZ :=(zaT (id : Unit → Unit)).mpr hF
  have hc : Fintype.card (Free (id : Unit → Unit))=1 := by decide
  unfold zaf zfi
  rw [zme,hZ,add_zero,zmf,hc]
  have he :=(zhO p (id : Unit → Unit) ((zad.uGraph p).connectedComponentMk a)).symm
  change ((zad.uGraph (Sum.map p (id : Unit → Unit))).connectedComponentMk (Sum.inl a)∉
      Set.range (zaw (Sum.map p (id : Unit → Unit))))↔
      (zad.uGraph p).connectedComponentMk a∉Set.range (zaw p) at he
  rw [he]
  split <;> simp [pow_succ,mul_comm,mul_left_comm,mul_assoc]
noncomputable def zaO (n : ℚ) (p : V → V) (a : V) : ℚ :=
  ∑ T : Finset V,(-1:ℚ)^T.card*zaf n (force p T) a
theorem zne (n : ℚ) (hn : n≠0) (p : V → V) (a : V) :
    zaM n (zbi p a)=(n-1)*zaM n p - zaO n p a := by
  unfold zaM zaO
  rw [zfM]
  simp_rw [zia n hn,zmO]
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro T _
  ring
theorem zhP (n : ℚ) (p : V → V) (a : V) :
    zaO n (zbi p a) (Sum.inl a)=(n-1)*zaO n p a := by
  unfold zaO
  rw [zfM p a (fun f=> zaf n f (Sum.inl a))]
  simp_rw [zhC,zma]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  ring
end zae
namespace zae
open scoped BigOperators Polynomial
open Polynomial zad
theorem zji {R : Type*} [CommRing R] (d s : R) (P T : ℕ → R)
    (hp : ∀ k,P (k+1)=d*P k - s*T k) (ht : ∀ k,T (k+1)=d*T k) :
    (∀ k,T k=d^k*T 0)∧
      ∀ k,P k=d^k*P 0 - (k:R)*s*d^(k-1)*T 0 := by
  have H (k : ℕ) : T k=d^k*T 0 := by
    induction k with
    | zero=> simp
    | succ k ih=> rw [ht k,ih,pow_succ];ring
  refine ⟨H,?_⟩
  intro k
  cases k with
  | zero=> simp
  | succ k=>
    induction k with
    | zero=> simp [hp 0]
    | succ k ih=>
      rw [hp (k+1),H (k+1)]
      rw [show P (k+1)=d^(k+1)*P 0 - (k+1:R)*s*d^k*T 0 by simpa using ih]
      push_cast
      simp only [pow_succ]
      ring
def zdc (V : Type*) : ℕ → Type _
  | 0=> V
  | k+1=> zdc V k ⊕ Unit
instance zsn {V : Type*} [Fintype V] (k : ℕ) : Fintype (zdc V k) :=
  match k with
  | 0=> inferInstanceAs (Fintype V)
  | k+1=>
    letI : Fintype (zdc V k) := @zsn V ‹Fintype V› k
    inferInstanceAs (Fintype (zdc V k ⊕ Unit))
instance zri {V : Type*} [DecidableEq V] (k : ℕ) : DecidableEq (zdc V k) :=
  match k with
  | 0=> inferInstanceAs (DecidableEq V)
  | k+1=>
    letI : DecidableEq (zdc V k) := @zri V ‹DecidableEq V› k
    inferInstanceAs (DecidableEq (zdc V k ⊕ Unit))
def fanHub {V : Type*} (a : V) : (k : ℕ) → zdc V k
  | 0=> a
  | k+1=> Sum.inl (fanHub a k)
def fanMap {V : Type*} (p : V → V) (a : V) : (k : ℕ) → zdc V k → zdc V k
  | 0=> p
  | k+1=> zbi (fanMap p a k) (fanHub a k)
theorem zpa {V : Type*} [Fintype V] (k : ℕ) : Fintype.card (zdc V k)=Fintype.card V+k := by
 induction k with
 | zero=> rfl
 | succ k ih=>
   change Fintype.card (zdc V k ⊕ Unit)=_
   simp [Fintype.card_sum,ih,Nat.add_assoc]
set_option maxHeartbeats 1000000 in
theorem zko {V : Type*} [Fintype V] [DecidableEq V]
    (n : ℚ) (hn : n≠0) (p : V → V) (a : V) (k : ℕ) :
    zaQ n (fanMap p a k)=(factor n 1-1)^k*zaQ n p -
        (k:ℚ[X])*X*(factor n 1-1)^(k-1)*zbu n p a∧
    zaM n (fanMap p a k)=(n-1)^k*zaM n p -
        (k:ℚ)*(n-1)^(k-1)*zaO n p a := by
  have op : ∀ k,zaQ n (fanMap p a (k+1))=
      (factor n 1-1)*zaQ n (fanMap p a k) - X*zbu n (fanMap p a k) (fanHub a k) :=
    fun k=> zoD n hn (fanMap p a k) (fanHub a k)
  have om : ∀ k,zbu n (fanMap p a (k+1)) (fanHub a (k+1))=
      (factor n 1-1)*zbu n (fanMap p a k) (fanHub a k) :=
    fun k=> zms n hn (fanMap p a k) (fanHub a k)
  have qp : ∀ k,zaM n (fanMap p a (k+1))=
      (n-1)*zaM n (fanMap p a k) - 1*zaO n (fanMap p a k) (fanHub a k) := by
    intro j
    rw [one_mul]
    exact zne n hn (fanMap p a j) (fanHub a j)
  have qm : ∀ k,zaO n (fanMap p a (k+1)) (fanHub a (k+1))=
      (n-1)*zaO n (fanMap p a k) (fanHub a k) :=
    fun k=> zhP n (fanMap p a k) (fanHub a k)
  refine ⟨?_,?_⟩
  · exact (zji (factor n 1-1) X (fun j=> zaQ n (fanMap p a j))
      (fun j=> zbu n (fanMap p a j) (fanHub a j)) op om).2 k
  · have he :=(zji (n-1) (1:ℚ)
      (fun j=> zaM n (fanMap p a j))
      (fun j=> zaO n (fanMap p a j) (fanHub a j)) qp qm).2 k
    rw [mul_one] at he
    exact he
end zae
namespace zae
open scoped BigOperators Polynomial
open Polynomial Function zad zaB
theorem zdL {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    (n : ℚ) (p : U → U) (a : U) (h : (zad.uGraph p).Connected) (hp : ∀ i,p i≠i) :
    zaf n p a=n := by
  classical
  haveI : IsEmpty (Free p) :=⟨fun i=> hp i i.2⟩
  letI : Subsingleton ((zad.uGraph p).ConnectedComponent) :=h.preconnected.subsingleton_connectedComponent
  haveI : Subsingleton (zah p) :=inferInstance
  have hf : ¬zav p := by
    intro he
    exact isEmptyElim (zao he (Classical.choice inferInstance))
  have hc : Nat.card (zah p)=1 :=(zdG p).mpr ⟨hf,inferInstance⟩
  have hv : zfi p a :=fun ⟨i,_⟩=> isEmptyElim i
  rw [zaf,if_pos ⟨hc,hv⟩,Fintype.card_eq_zero]
  simp
theorem zaj {U : Type*} [Fintype U] [DecidableEq U]
    (n : ℚ) (p : U → U) (a : U) (h : zav p) : zaf n p a=0 := by
  unfold zaf
  rw [if_neg (fun he=> by have h' :=(zaT p).mpr h; exact (by omega : False))]
end zae
namespace zae
open scoped BigOperators Polynomial
open Polynomial Function zad
def rot (l : ℕ) (i : Fin (l+1)) : Fin (l+1) :=
  ⟨(i.val+1) % (l+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
private abbrev zbW : Finset (Fin 3) := ∅
private abbrev zcm : Finset (Fin 3) := {0}
private abbrev zck : Finset (Fin 3) := {1}
private abbrev zct : Finset (Fin 3) := {0,1}
private abbrev zci : Finset (Fin 3) := {2}
private abbrev zcw : Finset (Fin 3) := {0,2}
private abbrev zcv : Finset (Fin 3) := {1,2}
private abbrev zdz : Finset (Fin 3) := {0,1,2}
private theorem znV (n : ℚ) : zaf n (force (rot 2) zbW) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 3,(force (rot 2) zbW) (((force (rot 2) zbW)^[3]) i)=((force (rot 2) zbW)^[3]) i := by decide
 exact fun i=> ⟨3,he i⟩
private theorem znL (n : ℚ) : zaf n (force (rot 2) zcm) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 3,(force (rot 2) zcm) (((force (rot 2) zcm)^[3]) i)=((force (rot 2) zcm)^[3]) i := by decide
 exact fun i=> ⟨3,he i⟩
private theorem znX (n : ℚ) : zaf n (force (rot 2) zck) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 3,(force (rot 2) zck) (((force (rot 2) zck)^[3]) i)=((force (rot 2) zck)^[3]) i := by decide
 exact fun i=> ⟨3,he i⟩
private theorem zot (n : ℚ) : zaf n (force (rot 2) zct) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 3,(force (rot 2) zct) (((force (rot 2) zct)^[3]) i)=((force (rot 2) zct)^[3]) i := by decide
 exact fun i=> ⟨3,he i⟩
private theorem znR (n : ℚ) : zaf n (force (rot 2) zci) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 3,(force (rot 2) zci) (((force (rot 2) zci)^[3]) i)=((force (rot 2) zci)^[3]) i := by decide
 exact fun i=> ⟨3,he i⟩
private theorem zoq (n : ℚ) : zaf n (force (rot 2) zcw) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 3,(force (rot 2) zcw) (((force (rot 2) zcw)^[3]) i)=((force (rot 2) zcw)^[3]) i := by decide
 exact fun i=> ⟨3,he i⟩
private theorem zob (n : ℚ) : zaf n (force (rot 2) zcv) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 3,(force (rot 2) zcv) (((force (rot 2) zcv)^[3]) i)=((force (rot 2) zcv)^[3]) i := by decide
 exact fun i=> ⟨3,he i⟩
private theorem zoe (n : ℚ) : zaf n (force (rot 2) zdz) 0=n := by
 have hf : force (rot 2) zdz=rot 2 := by
   funext x
   have hh : ∀ y : Fin 3,y∈zdz := by decide
   simp [force,hh x]
 rw [hf]
 have hr : ∀ y : Fin 3, ∃ k : Fin 3,(((rot 2)^[k.val]) (0 : Fin 3))=y := by decide
 have hconn : (zad.uGraph (rot 2)).Connected := by
   apply SimpleGraph.Connected.mk
   have e (y : Fin 3) : (zad.uGraph (rot 2)).Reachable 0 y := by
     obtain ⟨k,hk⟩ :=hr y
     exact hk ▸ zaA (rot 2) 0 k.val
   exact fun x y=> (e x).symm.trans (e y)
 rw [zdL n (rot 2) 0 hconn (by decide)]
private theorem zeL : (Finset.univ : Finset (Finset (Fin 3)))= {zbW,zcm,zck,zct,zci,zcw,zcv,zdz} := by decide
theorem zlJ (n : ℚ) : zaO n (rot 2) 0= -n := by
 unfold zaO
 rw [zeL]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_singleton]
 rw [znV n,znL n,znX n,zot n,znR n,zoq n,zob n,zoe n]
 rw [show zdz.card=3 by decide]
 norm_num
 try ring
private abbrev zbB : Finset (Fin 5) := ∅
private abbrev zbN : Finset (Fin 5) := {0}
private abbrev zbO : Finset (Fin 5) := {1}
private abbrev zbX : Finset (Fin 5) := {0,1}
private abbrev zbK : Finset (Fin 5) := {2}
private abbrev zbY : Finset (Fin 5) := {0,2}
private abbrev zbV : Finset (Fin 5) := {1,2}
private abbrev zcj : Finset (Fin 5) := {0,1,2}
private abbrev zbM : Finset (Fin 5) := {3}
private abbrev zbT : Finset (Fin 5) := {0,3}
private abbrev zbd : Finset (Fin 5) := {1,3}
private abbrev zbt : Finset (Fin 5) := {0,1,3}
private abbrev zbf : Finset (Fin 5) := {2,3}
private abbrev zbv : Finset (Fin 5) := {0,2,3}
private abbrev zby : Finset (Fin 5) := {1,2,3}
private abbrev zbE : Finset (Fin 5) := {0,1,2,3}
private abbrev zaZ : Finset (Fin 5) := {4}
private abbrev zbc : Finset (Fin 5) := {0,4}
private abbrev zbg : Finset (Fin 5) := {1,4}
private abbrev zbq : Finset (Fin 5) := {0,1,4}
private abbrev zbh : Finset (Fin 5) := {2,4}
private abbrev zbr : Finset (Fin 5) := {0,2,4}
private abbrev zbs : Finset (Fin 5) := {1,2,4}
private abbrev zbC : Finset (Fin 5) := {0,1,2,4}
private abbrev zbe : Finset (Fin 5) := {3,4}
private abbrev zbw : Finset (Fin 5) := {0,3,4}
private abbrev zbo : Finset (Fin 5) := {1,3,4}
private abbrev zbG : Finset (Fin 5) := {0,1,3,4}
private abbrev zbn : Finset (Fin 5) := {2,3,4}
private abbrev zbH : Finset (Fin 5) := {0,2,3,4}
private abbrev zbD : Finset (Fin 5) := {1,2,3,4}
private abbrev zcI : Finset (Fin 5) := {0,1,2,3,4}
private theorem zom (n : ℚ) : zaf n (force (rot 4) zbB) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbB) (((force (rot 4) zbB)^[5]) i)=((force (rot 4) zbB)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zod (n : ℚ) : zaf n (force (rot 4) zbN) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbN) (((force (rot 4) zbN)^[5]) i)=((force (rot 4) zbN)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem znP (n : ℚ) : zaf n (force (rot 4) zbO) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbO) (((force (rot 4) zbO)^[5]) i)=((force (rot 4) zbO)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zof (n : ℚ) : zaf n (force (rot 4) zbX) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbX) (((force (rot 4) zbX)^[5]) i)=((force (rot 4) zbX)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zoi (n : ℚ) : zaf n (force (rot 4) zbK) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbK) (((force (rot 4) zbK)^[5]) i)=((force (rot 4) zbK)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem znZ (n : ℚ) : zaf n (force (rot 4) zbY) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbY) (((force (rot 4) zbY)^[5]) i)=((force (rot 4) zbY)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zog (n : ℚ) : zaf n (force (rot 4) zbV) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbV) (((force (rot 4) zbV)^[5]) i)=((force (rot 4) zbV)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem znS (n : ℚ) : zaf n (force (rot 4) zcj) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zcj) (((force (rot 4) zcj)^[5]) i)=((force (rot 4) zcj)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zoE (n : ℚ) : zaf n (force (rot 4) zbM) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbM) (((force (rot 4) zbM)^[5]) i)=((force (rot 4) zbM)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem znY (n : ℚ) : zaf n (force (rot 4) zbT) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbT) (((force (rot 4) zbT)^[5]) i)=((force (rot 4) zbT)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmr (n : ℚ) : zaf n (force (rot 4) zbd) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbd) (((force (rot 4) zbd)^[5]) i)=((force (rot 4) zbd)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zni (n : ℚ) : zaf n (force (rot 4) zbt) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbt) (((force (rot 4) zbt)^[5]) i)=((force (rot 4) zbt)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmv (n : ℚ) : zaf n (force (rot 4) zbf) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbf) (((force (rot 4) zbf)^[5]) i)=((force (rot 4) zbf)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmC (n : ℚ) : zaf n (force (rot 4) zbv) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbv) (((force (rot 4) zbv)^[5]) i)=((force (rot 4) zbv)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmJ (n : ℚ) : zaf n (force (rot 4) zby) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zby) (((force (rot 4) zby)^[5]) i)=((force (rot 4) zby)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmA (n : ℚ) : zaf n (force (rot 4) zbE) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbE) (((force (rot 4) zbE)^[5]) i)=((force (rot 4) zbE)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmH (n : ℚ) : zaf n (force (rot 4) zaZ) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zaZ) (((force (rot 4) zaZ)^[5]) i)=((force (rot 4) zaZ)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmD (n : ℚ) : zaf n (force (rot 4) zbc) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbc) (((force (rot 4) zbc)^[5]) i)=((force (rot 4) zbc)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmz (n : ℚ) : zaf n (force (rot 4) zbg) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbg) (((force (rot 4) zbg)^[5]) i)=((force (rot 4) zbg)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmQ (n : ℚ) : zaf n (force (rot 4) zbq) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbq) (((force (rot 4) zbq)^[5]) i)=((force (rot 4) zbq)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmw (n : ℚ) : zaf n (force (rot 4) zbh) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbh) (((force (rot 4) zbh)^[5]) i)=((force (rot 4) zbh)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmt (n : ℚ) : zaf n (force (rot 4) zbr) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbr) (((force (rot 4) zbr)^[5]) i)=((force (rot 4) zbr)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmZ (n : ℚ) : zaf n (force (rot 4) zbs) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbs) (((force (rot 4) zbs)^[5]) i)=((force (rot 4) zbs)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmW (n : ℚ) : zaf n (force (rot 4) zbC) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbC) (((force (rot 4) zbC)^[5]) i)=((force (rot 4) zbC)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmG (n : ℚ) : zaf n (force (rot 4) zbe) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbe) (((force (rot 4) zbe)^[5]) i)=((force (rot 4) zbe)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmT (n : ℚ) : zaf n (force (rot 4) zbw) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbw) (((force (rot 4) zbw)^[5]) i)=((force (rot 4) zbw)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmN (n : ℚ) : zaf n (force (rot 4) zbo) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbo) (((force (rot 4) zbo)^[5]) i)=((force (rot 4) zbo)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem znc (n : ℚ) : zaf n (force (rot 4) zbG) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbG) (((force (rot 4) zbG)^[5]) i)=((force (rot 4) zbG)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmX (n : ℚ) : zaf n (force (rot 4) zbn) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbn) (((force (rot 4) zbn)^[5]) i)=((force (rot 4) zbn)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmV (n : ℚ) : zaf n (force (rot 4) zbH) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbH) (((force (rot 4) zbH)^[5]) i)=((force (rot 4) zbH)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem znj (n : ℚ) : zaf n (force (rot 4) zbD) 0=0 := by
 apply zaj
 have he : ∀ i : Fin 5,(force (rot 4) zbD) (((force (rot 4) zbD)^[5]) i)=((force (rot 4) zbD)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmu (n : ℚ) : zaf n (force (rot 4) zcI) 0=n := by
 have hf : force (rot 4) zcI=rot 4 := by
   funext x
   have hh : ∀ y : Fin 5,y∈zcI := by decide
   simp [force,hh x]
 rw [hf]
 have hr : ∀ y : Fin 5, ∃ k : Fin 5,(((rot 4)^[k.val]) (0 : Fin 5))=y := by decide
 have hconn : (zad.uGraph (rot 4)).Connected := by
   apply SimpleGraph.Connected.mk
   have e (y : Fin 5) : (zad.uGraph (rot 4)).Reachable 0 y := by
     obtain ⟨k,hk⟩ :=hr y
     exact hk ▸ zaA (rot 4) 0 k.val
   exact fun x y=> (e x).symm.trans (e y)
 rw [zdL n (rot 4) 0 hconn (by decide)]
private theorem zeM : (Finset.univ : Finset (Finset (Fin 5)))= {zbB,zbN,zbO,zbX,zbK,zbY,zbV,zcj,zbM,zbT,zbd,zbt,zbf,zbv,zby,zbE,zaZ,zbc,zbg,zbq,zbh,zbr,zbs,zbC,zbe,zbw,zbo,zbG,zbn,zbH,zbD,zcI} := by decide
theorem zlZ (n : ℚ) : zaO n (rot 4) 0= -n := by
 unfold zaO
 rw [zeM]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_singleton]
 rw [zom n,zod n,znP n,zof n,zoi n,znZ n,zog n,znS n,zoE n,znY n,zmr n,zni n,zmv n,zmC n,zmJ n,zmA n,zmH n,zmD n,zmz n,zmQ n,zmw n,zmt n,zmZ n,zmW n,zmG n,zmT n,zmN n,znc n,zmX n,zmV n,znj n,zmu n]
 rw [show zcI.card=5 by decide]
 norm_num
 try ring
end zae
namespace zae.OpenMasks
open scoped BigOperators Polynomial
open Polynomial Function zad
def rot (l : ℕ) (i : Fin (l+1)) : Fin (l+1) :=
  ⟨(i.val+1) % (l+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
private abbrev zbW : Finset (Fin 3) := ∅
private abbrev zcm : Finset (Fin 3) := {0}
private abbrev zck : Finset (Fin 3) := {1}
private abbrev zct : Finset (Fin 3) := {0,1}
private abbrev zci : Finset (Fin 3) := {2}
private abbrev zcw : Finset (Fin 3) := {0,2}
private abbrev zcv : Finset (Fin 3) := {1,2}
private abbrev zdz : Finset (Fin 3) := {0,1,2}
private theorem zkE (n : ℚ) (hn : n≠0) :
    zas n (force (rot 2) zbW)=(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 3,(force (rot 2) zbW) (((force (rot 2) zbW)^[3]) i)=((force (rot 2) zbW)^[3]) i := by decide
  rw [zal n hn _ 3 he]
  rw [show zap (force (rot 2) zbW)= {0,1,2} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 2) zbW) 3 (0 : Fin 3)=1 by decide]
  rw [show zab (force (rot 2) zbW) 3 (1 : Fin 3)=1 by decide]
  rw [show zab (force (rot 2) zbW) 3 (2 : Fin 3)=1 by decide]
  norm_num
  try ring
private theorem zkf (n : ℚ) (hn : n≠0) :
    zas n (force (rot 2) zcm)=(C n+C (2 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 3,(force (rot 2) zcm) (((force (rot 2) zcm)^[3]) i)=((force (rot 2) zcm)^[3]) i := by decide
  rw [zal n hn _ 3 he]
  rw [show zap (force (rot 2) zcm)= {1,2} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 2) zcm) 3 (1 : Fin 3)=2 by decide]
  rw [show zab (force (rot 2) zcm) 3 (2 : Fin 3)=1 by decide]
  norm_num
  try ring
private theorem zkg (n : ℚ) (hn : n≠0) :
    zas n (force (rot 2) zck)=(C n+C (1 : ℚ)*X)*(C n+C (2 : ℚ)*X) := by
  have he : ∀ i : Fin 3,(force (rot 2) zck) (((force (rot 2) zck)^[3]) i)=((force (rot 2) zck)^[3]) i := by decide
  rw [zal n hn _ 3 he]
  rw [show zap (force (rot 2) zck)= {0,2} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 2) zck) 3 (0 : Fin 3)=1 by decide]
  rw [show zab (force (rot 2) zck) 3 (2 : Fin 3)=2 by decide]
  norm_num
  try ring
private theorem zkc (n : ℚ) (hn : n≠0) :
    zas n (force (rot 2) zct)=(C n+C (3 : ℚ)*X) := by
  have he : ∀ i : Fin 3,(force (rot 2) zct) (((force (rot 2) zct)^[3]) i)=((force (rot 2) zct)^[3]) i := by decide
  rw [zal n hn _ 3 he]
  rw [show zap (force (rot 2) zct)= {2} by decide]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 2) zct) 3 (2 : Fin 3)=3 by decide]
  norm_num
  try ring
private theorem zjO (n : ℚ) (hn : n≠0) :
    zas n (force (rot 2) zci)=(C n+C (2 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 3,(force (rot 2) zci) (((force (rot 2) zci)^[3]) i)=((force (rot 2) zci)^[3]) i := by decide
  rw [zal n hn _ 3 he]
  rw [show zap (force (rot 2) zci)= {0,1} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 2) zci) 3 (0 : Fin 3)=2 by decide]
  rw [show zab (force (rot 2) zci) 3 (1 : Fin 3)=1 by decide]
  norm_num
  try ring
private theorem zjK (n : ℚ) (hn : n≠0) :
    zas n (force (rot 2) zcw)=(C n+C (3 : ℚ)*X) := by
  have he : ∀ i : Fin 3,(force (rot 2) zcw) (((force (rot 2) zcw)^[3]) i)=((force (rot 2) zcw)^[3]) i := by decide
  rw [zal n hn _ 3 he]
  rw [show zap (force (rot 2) zcw)= {1} by decide]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 2) zcw) 3 (1 : Fin 3)=3 by decide]
  norm_num
  try ring
private theorem zjX (n : ℚ) (hn : n≠0) :
    zas n (force (rot 2) zcv)=(C n+C (3 : ℚ)*X) := by
  have he : ∀ i : Fin 3,(force (rot 2) zcv) (((force (rot 2) zcv)^[3]) i)=((force (rot 2) zcv)^[3]) i := by decide
  rw [zal n hn _ 3 he]
  rw [show zap (force (rot 2) zcv)= {0} by decide]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 2) zcv) 3 (0 : Fin 3)=3 by decide]
  norm_num
  try ring
private theorem zjF (n : ℚ) (_hn : n≠0) :
    zas n (force (rot 2) zdz)=0 := by
  apply zfV n (force (rot 2) zdz) (0 : Fin 3)
  · exact ⟨3, by decide, by decide⟩
  · decide
private theorem zeL : (Finset.univ : Finset (Finset (Fin 3)))= {zbW,zcm,zck,zct,zci,zcw,zcv,zdz} := by decide
theorem zrT (n : ℚ) (hn : n≠0) :
    zaQ n (rot 2)=
      C (1 : ℚ)*(C n)^3+C (3 : ℚ)*(C n)^2*X+C (-3 : ℚ)*(C n)^2+C (3 : ℚ)*(C n)*X^2+C (-9 : ℚ)*(C n)*X+C (3 : ℚ)*(C n)+C (1 : ℚ)*X^3+C (-6 : ℚ)*X^2+C (9 : ℚ)*X := by
  unfold zaQ
  rw [zeL]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  rw [zkE n hn,zkf n hn,zkg n hn,zkc n hn,zjO n hn,zjK n hn,zjX n hn,zjF n hn]
  rw [show zbW.card=0 by decide]
  rw [show zcm.card=1 by decide]
  rw [show zck.card=1 by decide]
  rw [show zct.card=2 by decide]
  rw [show zci.card=1 by decide]
  rw [show zcw.card=2 by decide]
  rw [show zcv.card=2 by decide]
  rw [show zdz.card=3 by decide]
  simp only [Polynomial.C_ofNat,map_neg,map_one,map_zero]
  norm_num
  try ring
private abbrev zbB : Finset (Fin 5) := ∅
private abbrev zbN : Finset (Fin 5) := {0}
private abbrev zbO : Finset (Fin 5) := {1}
private abbrev zbX : Finset (Fin 5) := {0,1}
private abbrev zbK : Finset (Fin 5) := {2}
private abbrev zbY : Finset (Fin 5) := {0,2}
private abbrev zbV : Finset (Fin 5) := {1,2}
private abbrev zcj : Finset (Fin 5) := {0,1,2}
private abbrev zbM : Finset (Fin 5) := {3}
private abbrev zbT : Finset (Fin 5) := {0,3}
private abbrev zbd : Finset (Fin 5) := {1,3}
private abbrev zbt : Finset (Fin 5) := {0,1,3}
private abbrev zbf : Finset (Fin 5) := {2,3}
private abbrev zbv : Finset (Fin 5) := {0,2,3}
private abbrev zby : Finset (Fin 5) := {1,2,3}
private abbrev zbE : Finset (Fin 5) := {0,1,2,3}
private abbrev zaZ : Finset (Fin 5) := {4}
private abbrev zbc : Finset (Fin 5) := {0,4}
private abbrev zbg : Finset (Fin 5) := {1,4}
private abbrev zbq : Finset (Fin 5) := {0,1,4}
private abbrev zbh : Finset (Fin 5) := {2,4}
private abbrev zbr : Finset (Fin 5) := {0,2,4}
private abbrev zbs : Finset (Fin 5) := {1,2,4}
private abbrev zbC : Finset (Fin 5) := {0,1,2,4}
private abbrev zbe : Finset (Fin 5) := {3,4}
private abbrev zbw : Finset (Fin 5) := {0,3,4}
private abbrev zbo : Finset (Fin 5) := {1,3,4}
private abbrev zbG : Finset (Fin 5) := {0,1,3,4}
private abbrev zbn : Finset (Fin 5) := {2,3,4}
private abbrev zbH : Finset (Fin 5) := {0,2,3,4}
private abbrev zbD : Finset (Fin 5) := {1,2,3,4}
private abbrev zcI : Finset (Fin 5) := {0,1,2,3,4}
private theorem zki (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbB)=(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbB) (((force (rot 4) zbB)^[5]) i)=((force (rot 4) zbB)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbB)= {0,1,2,3,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbB) 5 (0 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbB) 5 (1 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbB) 5 (2 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbB) 5 (3 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbB) 5 (4 : Fin 5)=1 by decide]
  norm_num
  try ring
private theorem zkb (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbN)=(C n+C (2 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbN) (((force (rot 4) zbN)^[5]) i)=((force (rot 4) zbN)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbN)= {1,2,3,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbN) 5 (1 : Fin 5)=2 by decide]
  rw [show zab (force (rot 4) zbN) 5 (2 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbN) 5 (3 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbN) 5 (4 : Fin 5)=1 by decide]
  norm_num
  try ring
private theorem zjW (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbO)=(C n+C (1 : ℚ)*X)*(C n+C (2 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbO) (((force (rot 4) zbO)^[5]) i)=((force (rot 4) zbO)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbO)= {0,2,3,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbO) 5 (0 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbO) 5 (2 : Fin 5)=2 by decide]
  rw [show zab (force (rot 4) zbO) 5 (3 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbO) 5 (4 : Fin 5)=1 by decide]
  norm_num
  try ring
private theorem zjH (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbX)=(C n+C (3 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbX) (((force (rot 4) zbX)^[5]) i)=((force (rot 4) zbX)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbX)= {2,3,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbX) 5 (2 : Fin 5)=3 by decide]
  rw [show zab (force (rot 4) zbX) 5 (3 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbX) 5 (4 : Fin 5)=1 by decide]
  norm_num
  try ring
private theorem zkD (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbK)=(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (2 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbK) (((force (rot 4) zbK)^[5]) i)=((force (rot 4) zbK)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbK)= {0,1,3,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbK) 5 (0 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbK) 5 (1 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbK) 5 (3 : Fin 5)=2 by decide]
  rw [show zab (force (rot 4) zbK) 5 (4 : Fin 5)=1 by decide]
  norm_num
  try ring
private theorem zkH (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbY)=(C n+C (2 : ℚ)*X)*(C n+C (2 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbY) (((force (rot 4) zbY)^[5]) i)=((force (rot 4) zbY)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbY)= {1,3,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbY) 5 (1 : Fin 5)=2 by decide]
  rw [show zab (force (rot 4) zbY) 5 (3 : Fin 5)=2 by decide]
  rw [show zab (force (rot 4) zbY) 5 (4 : Fin 5)=1 by decide]
  norm_num
  try ring
private theorem zjT (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbV)=(C n+C (1 : ℚ)*X)*(C n+C (3 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbV) (((force (rot 4) zbV)^[5]) i)=((force (rot 4) zbV)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbV)= {0,3,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbV) 5 (0 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbV) 5 (3 : Fin 5)=3 by decide]
  rw [show zab (force (rot 4) zbV) 5 (4 : Fin 5)=1 by decide]
  norm_num
  try ring
private theorem zkp (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zcj)=(C n+C (4 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zcj) (((force (rot 4) zcj)^[5]) i)=((force (rot 4) zcj)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zcj)= {3,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zcj) 5 (3 : Fin 5)=4 by decide]
  rw [show zab (force (rot 4) zcj) 5 (4 : Fin 5)=1 by decide]
  norm_num
  try ring
private theorem zkt (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbM)=(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (2 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbM) (((force (rot 4) zbM)^[5]) i)=((force (rot 4) zbM)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbM)= {0,1,2,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbM) 5 (0 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbM) 5 (1 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbM) 5 (2 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbM) 5 (4 : Fin 5)=2 by decide]
  norm_num
  try ring
private theorem zjD (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbT)=(C n+C (2 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (2 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbT) (((force (rot 4) zbT)^[5]) i)=((force (rot 4) zbT)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbT)= {1,2,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbT) 5 (1 : Fin 5)=2 by decide]
  rw [show zab (force (rot 4) zbT) 5 (2 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbT) 5 (4 : Fin 5)=2 by decide]
  norm_num
  try ring
private theorem ziG (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbd)=(C n+C (1 : ℚ)*X)*(C n+C (2 : ℚ)*X)*(C n+C (2 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbd) (((force (rot 4) zbd)^[5]) i)=((force (rot 4) zbd)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbd)= {0,2,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbd) 5 (0 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbd) 5 (2 : Fin 5)=2 by decide]
  rw [show zab (force (rot 4) zbd) 5 (4 : Fin 5)=2 by decide]
  norm_num
  try ring
private theorem zio (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbt)=(C n+C (3 : ℚ)*X)*(C n+C (2 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbt) (((force (rot 4) zbt)^[5]) i)=((force (rot 4) zbt)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbt)= {2,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbt) 5 (2 : Fin 5)=3 by decide]
  rw [show zab (force (rot 4) zbt) 5 (4 : Fin 5)=2 by decide]
  norm_num
  try ring
private theorem ziB (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbf)=(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (3 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbf) (((force (rot 4) zbf)^[5]) i)=((force (rot 4) zbf)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbf)= {0,1,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbf) 5 (0 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbf) 5 (1 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbf) 5 (4 : Fin 5)=3 by decide]
  norm_num
  try ring
private theorem ziU (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbv)=(C n+C (2 : ℚ)*X)*(C n+C (3 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbv) (((force (rot 4) zbv)^[5]) i)=((force (rot 4) zbv)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbv)= {1,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbv) 5 (1 : Fin 5)=2 by decide]
  rw [show zab (force (rot 4) zbv) 5 (4 : Fin 5)=3 by decide]
  norm_num
  try ring
private theorem ziI (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zby)=(C n+C (1 : ℚ)*X)*(C n+C (4 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zby) (((force (rot 4) zby)^[5]) i)=((force (rot 4) zby)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zby)= {0,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zby) 5 (0 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zby) 5 (4 : Fin 5)=4 by decide]
  norm_num
  try ring
private theorem ziT (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbE)=(C n+C (5 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbE) (((force (rot 4) zbE)^[5]) i)=((force (rot 4) zbE)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbE)= {4} by decide]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbE) 5 (4 : Fin 5)=5 by decide]
  norm_num
  try ring
private theorem ziL (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zaZ)=(C n+C (2 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zaZ) (((force (rot 4) zaZ)^[5]) i)=((force (rot 4) zaZ)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zaZ)= {0,1,2,3} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zaZ) 5 (0 : Fin 5)=2 by decide]
  rw [show zab (force (rot 4) zaZ) 5 (1 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zaZ) 5 (2 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zaZ) 5 (3 : Fin 5)=1 by decide]
  norm_num
  try ring
private theorem ziE (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbc)=(C n+C (3 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbc) (((force (rot 4) zbc)^[5]) i)=((force (rot 4) zbc)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbc)= {1,2,3} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbc) 5 (1 : Fin 5)=3 by decide]
  rw [show zab (force (rot 4) zbc) 5 (2 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbc) 5 (3 : Fin 5)=1 by decide]
  norm_num
  try ring
private theorem ziP (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbg)=(C n+C (2 : ℚ)*X)*(C n+C (2 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbg) (((force (rot 4) zbg)^[5]) i)=((force (rot 4) zbg)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbg)= {0,2,3} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbg) 5 (0 : Fin 5)=2 by decide]
  rw [show zab (force (rot 4) zbg) 5 (2 : Fin 5)=2 by decide]
  rw [show zab (force (rot 4) zbg) 5 (3 : Fin 5)=1 by decide]
  norm_num
  try ring
private theorem ziJ (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbq)=(C n+C (4 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbq) (((force (rot 4) zbq)^[5]) i)=((force (rot 4) zbq)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbq)= {2,3} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbq) 5 (2 : Fin 5)=4 by decide]
  rw [show zab (force (rot 4) zbq) 5 (3 : Fin 5)=1 by decide]
  norm_num
  try ring
private theorem ziq (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbh)=(C n+C (2 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (2 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbh) (((force (rot 4) zbh)^[5]) i)=((force (rot 4) zbh)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbh)= {0,1,3} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbh) 5 (0 : Fin 5)=2 by decide]
  rw [show zab (force (rot 4) zbh) 5 (1 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbh) 5 (3 : Fin 5)=2 by decide]
  norm_num
  try ring
private theorem zip (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbr)=(C n+C (3 : ℚ)*X)*(C n+C (2 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbr) (((force (rot 4) zbr)^[5]) i)=((force (rot 4) zbr)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbr)= {1,3} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbr) 5 (1 : Fin 5)=3 by decide]
  rw [show zab (force (rot 4) zbr) 5 (3 : Fin 5)=2 by decide]
  norm_num
  try ring
private theorem zit (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbs)=(C n+C (2 : ℚ)*X)*(C n+C (3 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbs) (((force (rot 4) zbs)^[5]) i)=((force (rot 4) zbs)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbs)= {0,3} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbs) 5 (0 : Fin 5)=2 by decide]
  rw [show zab (force (rot 4) zbs) 5 (3 : Fin 5)=3 by decide]
  norm_num
  try ring
private theorem zir (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbC)=(C n+C (5 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbC) (((force (rot 4) zbC)^[5]) i)=((force (rot 4) zbC)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbC)= {3} by decide]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbC) 5 (3 : Fin 5)=5 by decide]
  norm_num
  try ring
private theorem zim (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbe)=(C n+C (3 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbe) (((force (rot 4) zbe)^[5]) i)=((force (rot 4) zbe)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbe)= {0,1,2} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbe) 5 (0 : Fin 5)=3 by decide]
  rw [show zab (force (rot 4) zbe) 5 (1 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbe) 5 (2 : Fin 5)=1 by decide]
  norm_num
  try ring
private theorem zjc (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbw)=(C n+C (4 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbw) (((force (rot 4) zbw)^[5]) i)=((force (rot 4) zbw)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbw)= {1,2} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbw) 5 (1 : Fin 5)=4 by decide]
  rw [show zab (force (rot 4) zbw) 5 (2 : Fin 5)=1 by decide]
  norm_num
  try ring
private theorem zja (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbo)=(C n+C (3 : ℚ)*X)*(C n+C (2 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbo) (((force (rot 4) zbo)^[5]) i)=((force (rot 4) zbo)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbo)= {0,2} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbo) 5 (0 : Fin 5)=3 by decide]
  rw [show zab (force (rot 4) zbo) 5 (2 : Fin 5)=2 by decide]
  norm_num
  try ring
private theorem ziD (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbG)=(C n+C (5 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbG) (((force (rot 4) zbG)^[5]) i)=((force (rot 4) zbG)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbG)= {2} by decide]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbG) 5 (2 : Fin 5)=5 by decide]
  norm_num
  try ring
private theorem ziR (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbn)=(C n+C (4 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbn) (((force (rot 4) zbn)^[5]) i)=((force (rot 4) zbn)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbn)= {0,1} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbn) 5 (0 : Fin 5)=4 by decide]
  rw [show zab (force (rot 4) zbn) 5 (1 : Fin 5)=1 by decide]
  norm_num
  try ring
private theorem ziY (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbH)=(C n+C (5 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbH) (((force (rot 4) zbH)^[5]) i)=((force (rot 4) zbH)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbH)= {1} by decide]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbH) 5 (1 : Fin 5)=5 by decide]
  norm_num
  try ring
private theorem ziz (n : ℚ) (hn : n≠0) :
    zas n (force (rot 4) zbD)=(C n+C (5 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbD) (((force (rot 4) zbD)^[5]) i)=((force (rot 4) zbD)^[5]) i := by decide
  rw [zal n hn _ 5 he]
  rw [show zap (force (rot 4) zbD)= {0} by decide]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbD) 5 (0 : Fin 5)=5 by decide]
  norm_num
  try ring
private theorem ziN (n : ℚ) (_hn : n≠0) :
    zas n (force (rot 4) zcI)=0 := by
  apply zfV n (force (rot 4) zcI) (0 : Fin 5)
  · exact ⟨5, by decide, by decide⟩
  · decide
private theorem zeM : (Finset.univ : Finset (Finset (Fin 5)))= {zbB,zbN,zbO,zbX,zbK,zbY,zbV,zcj,zbM,zbT,zbd,zbt,zbf,zbv,zby,zbE,zaZ,zbc,zbg,zbq,zbh,zbr,zbs,zbC,zbe,zbw,zbo,zbG,zbn,zbH,zbD,zcI} := by decide
theorem zrE (n : ℚ) (hn : n≠0) :
    zaQ n (rot 4)=
      C (1 : ℚ)*(C n)^5+C (5 : ℚ)*(C n)^4*X+C (-5 : ℚ)*(C n)^4+C (10 : ℚ)*(C n)^3*X^2+C (-25 : ℚ)*(C n)^3*X+C (10 : ℚ)*(C n)^3+C (10 : ℚ)*(C n)^2*X^3+C (-45 : ℚ)*(C n)^2*X^2+C (50 : ℚ)*(C n)^2*X+C (-10 : ℚ)*(C n)^2+C (5 : ℚ)*(C n)*X^4+C (-35 : ℚ)*(C n)*X^3+C (75 : ℚ)*(C n)*X^2+C (-50 : ℚ)*(C n)*X+C (5 : ℚ)*(C n)+C (1 : ℚ)*X^5+C (-10 : ℚ)*X^4+C (35 : ℚ)*X^3+C (-50 : ℚ)*X^2+C (25 : ℚ)*X := by
  unfold zaQ
  rw [zeM]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  rw [zki n hn,zkb n hn,zjW n hn,zjH n hn,zkD n hn,zkH n hn,zjT n hn,zkp n hn,zkt n hn,zjD n hn,ziG n hn,zio n hn,ziB n hn,ziU n hn,ziI n hn,ziT n hn,ziL n hn,ziE n hn,ziP n hn,ziJ n hn,ziq n hn,zip n hn,zit n hn,zir n hn,zim n hn,zjc n hn,zja n hn,ziD n hn,ziR n hn,ziY n hn,ziz n hn,ziN n hn]
  rw [show zbB.card=0 by decide]
  rw [show zbN.card=1 by decide]
  rw [show zbO.card=1 by decide]
  rw [show zbX.card=2 by decide]
  rw [show zbK.card=1 by decide]
  rw [show zbY.card=2 by decide]
  rw [show zbV.card=2 by decide]
  rw [show zcj.card=3 by decide]
  rw [show zbM.card=1 by decide]
  rw [show zbT.card=2 by decide]
  rw [show zbd.card=2 by decide]
  rw [show zbt.card=3 by decide]
  rw [show zbf.card=2 by decide]
  rw [show zbv.card=3 by decide]
  rw [show zby.card=3 by decide]
  rw [show zbE.card=4 by decide]
  rw [show zaZ.card=1 by decide]
  rw [show zbc.card=2 by decide]
  rw [show zbg.card=2 by decide]
  rw [show zbq.card=3 by decide]
  rw [show zbh.card=2 by decide]
  rw [show zbr.card=3 by decide]
  rw [show zbs.card=3 by decide]
  rw [show zbC.card=4 by decide]
  rw [show zbe.card=2 by decide]
  rw [show zbw.card=3 by decide]
  rw [show zbo.card=3 by decide]
  rw [show zbG.card=4 by decide]
  rw [show zbn.card=3 by decide]
  rw [show zbH.card=4 by decide]
  rw [show zbD.card=4 by decide]
  rw [show zcI.card=5 by decide]
  simp only [Polynomial.C_ofNat,map_neg,map_one,map_zero]
  norm_num
  try ring
end zae.OpenMasks
namespace zae.MarkedMasks
open scoped BigOperators Polynomial
open Polynomial Function zad
def rot (l : ℕ) (i : Fin (l+1)) : Fin (l+1) :=
  ⟨(i.val+1) % (l+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
private abbrev zbW : Finset (Fin 3) := ∅
private abbrev zcm : Finset (Fin 3) := {0}
private abbrev zck : Finset (Fin 3) := {1}
private abbrev zct : Finset (Fin 3) := {0,1}
private abbrev zci : Finset (Fin 3) := {2}
private abbrev zcw : Finset (Fin 3) := {0,2}
private abbrev zcv : Finset (Fin 3) := {1,2}
private abbrev zdz : Finset (Fin 3) := {0,1,2}
private theorem zkE (n : ℚ) (hn : n≠0) :
    zag n (force (rot 2) zbW) 0=(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 3,(force (rot 2) zbW) (((force (rot 2) zbW)^[3]) i)=((force (rot 2) zbW)^[3]) i := by decide
  rw [zai n _ 0 3 he]
  rw [show (zap (force (rot 2) zbW)).erase (((force (rot 2) zbW)^[3]) (0 : Fin 3))= {1,2} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 2) zbW) 3 (1 : Fin 3)=1 by decide]
  rw [show zab (force (rot 2) zbW) 3 (2 : Fin 3)=1 by decide]
  try norm_num
  try ring
private theorem zkf (n : ℚ) (hn : n≠0) :
    zag n (force (rot 2) zcm) 0=(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 3,(force (rot 2) zcm) (((force (rot 2) zcm)^[3]) i)=((force (rot 2) zcm)^[3]) i := by decide
  rw [zai n _ 0 3 he]
  rw [show (zap (force (rot 2) zcm)).erase (((force (rot 2) zcm)^[3]) (0 : Fin 3))= {2} by decide]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 2) zcm) 3 (2 : Fin 3)=1 by decide]
  try norm_num
  try ring
private theorem zkg (n : ℚ) (hn : n≠0) :
    zag n (force (rot 2) zck) 0=(C n+C (2 : ℚ)*X) := by
  have he : ∀ i : Fin 3,(force (rot 2) zck) (((force (rot 2) zck)^[3]) i)=((force (rot 2) zck)^[3]) i := by decide
  rw [zai n _ 0 3 he]
  rw [show (zap (force (rot 2) zck)).erase (((force (rot 2) zck)^[3]) (0 : Fin 3))= {2} by decide]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 2) zck) 3 (2 : Fin 3)=2 by decide]
  try norm_num
  try ring
private theorem zkc (n : ℚ) (hn : n≠0) :
    zag n (force (rot 2) zct) 0=1 := by
  have he : ∀ i : Fin 3,(force (rot 2) zct) (((force (rot 2) zct)^[3]) i)=((force (rot 2) zct)^[3]) i := by decide
  rw [zai n _ 0 3 he]
  rw [show (zap (force (rot 2) zct)).erase (((force (rot 2) zct)^[3]) (0 : Fin 3))=(∅ : Finset (Fin 3)) by decide]
  rw [Finset.prod_empty]
  try norm_num
  try ring
private theorem zjO (n : ℚ) (hn : n≠0) :
    zag n (force (rot 2) zci) 0=(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 3,(force (rot 2) zci) (((force (rot 2) zci)^[3]) i)=((force (rot 2) zci)^[3]) i := by decide
  rw [zai n _ 0 3 he]
  rw [show (zap (force (rot 2) zci)).erase (((force (rot 2) zci)^[3]) (0 : Fin 3))= {1} by decide]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 2) zci) 3 (1 : Fin 3)=1 by decide]
  try norm_num
  try ring
private theorem zjK (n : ℚ) (hn : n≠0) :
    zag n (force (rot 2) zcw) 0=1 := by
  have he : ∀ i : Fin 3,(force (rot 2) zcw) (((force (rot 2) zcw)^[3]) i)=((force (rot 2) zcw)^[3]) i := by decide
  rw [zai n _ 0 3 he]
  rw [show (zap (force (rot 2) zcw)).erase (((force (rot 2) zcw)^[3]) (0 : Fin 3))=(∅ : Finset (Fin 3)) by decide]
  rw [Finset.prod_empty]
  try norm_num
  try ring
private theorem zjX (n : ℚ) (hn : n≠0) :
    zag n (force (rot 2) zcv) 0=1 := by
  have he : ∀ i : Fin 3,(force (rot 2) zcv) (((force (rot 2) zcv)^[3]) i)=((force (rot 2) zcv)^[3]) i := by decide
  rw [zai n _ 0 3 he]
  rw [show (zap (force (rot 2) zcv)).erase (((force (rot 2) zcv)^[3]) (0 : Fin 3))=(∅ : Finset (Fin 3)) by decide]
  rw [Finset.prod_empty]
  try norm_num
  try ring
private theorem zjF (n : ℚ) (_hn : n≠0) :
    zag n (force (rot 2) zdz) 0=0 := by
  apply zfu n (force (rot 2) zdz) 0 (0 : Fin 3)
  · exact ⟨3, by decide, by decide⟩
  · decide
private theorem zeL : (Finset.univ : Finset (Finset (Fin 3)))= {zbW,zcm,zck,zct,zci,zcw,zcv,zdz} := by decide
theorem zqW (n : ℚ) (hn : n≠0) :
    zbu n (rot 2) 0=
      (C n)^2+C (2 : ℚ)*(C n)*X+C (-3 : ℚ)*(C n)+X^2+C (-4 : ℚ)*X+C (3 : ℚ) := by
  unfold zbu
  rw [zeL]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  rw [zkE n hn,zkf n hn,zkg n hn,zkc n hn,zjO n hn,zjK n hn,zjX n hn,zjF n hn]
  rw [show zbW.card=0 by decide]
  rw [show zcm.card=1 by decide]
  rw [show zck.card=1 by decide]
  rw [show zct.card=2 by decide]
  rw [show zci.card=1 by decide]
  rw [show zcw.card=2 by decide]
  rw [show zcv.card=2 by decide]
  rw [show zdz.card=3 by decide]
  simp only [Polynomial.C_ofNat,map_neg,map_one,map_zero]
  norm_num
  try ring
private abbrev zbB : Finset (Fin 5) := ∅
private abbrev zbN : Finset (Fin 5) := {0}
private abbrev zbO : Finset (Fin 5) := {1}
private abbrev zbX : Finset (Fin 5) := {0,1}
private abbrev zbK : Finset (Fin 5) := {2}
private abbrev zbY : Finset (Fin 5) := {0,2}
private abbrev zbV : Finset (Fin 5) := {1,2}
private abbrev zcj : Finset (Fin 5) := {0,1,2}
private abbrev zbM : Finset (Fin 5) := {3}
private abbrev zbT : Finset (Fin 5) := {0,3}
private abbrev zbd : Finset (Fin 5) := {1,3}
private abbrev zbt : Finset (Fin 5) := {0,1,3}
private abbrev zbf : Finset (Fin 5) := {2,3}
private abbrev zbv : Finset (Fin 5) := {0,2,3}
private abbrev zby : Finset (Fin 5) := {1,2,3}
private abbrev zbE : Finset (Fin 5) := {0,1,2,3}
private abbrev zaZ : Finset (Fin 5) := {4}
private abbrev zbc : Finset (Fin 5) := {0,4}
private abbrev zbg : Finset (Fin 5) := {1,4}
private abbrev zbq : Finset (Fin 5) := {0,1,4}
private abbrev zbh : Finset (Fin 5) := {2,4}
private abbrev zbr : Finset (Fin 5) := {0,2,4}
private abbrev zbs : Finset (Fin 5) := {1,2,4}
private abbrev zbC : Finset (Fin 5) := {0,1,2,4}
private abbrev zbe : Finset (Fin 5) := {3,4}
private abbrev zbw : Finset (Fin 5) := {0,3,4}
private abbrev zbo : Finset (Fin 5) := {1,3,4}
private abbrev zbG : Finset (Fin 5) := {0,1,3,4}
private abbrev zbn : Finset (Fin 5) := {2,3,4}
private abbrev zbH : Finset (Fin 5) := {0,2,3,4}
private abbrev zbD : Finset (Fin 5) := {1,2,3,4}
private abbrev zcI : Finset (Fin 5) := {0,1,2,3,4}
private theorem zki (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbB) 0=(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbB) (((force (rot 4) zbB)^[5]) i)=((force (rot 4) zbB)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbB)).erase (((force (rot 4) zbB)^[5]) (0 : Fin 5))= {1,2,3,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbB) 5 (1 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbB) 5 (2 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbB) 5 (3 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbB) 5 (4 : Fin 5)=1 by decide]
  try norm_num
  try ring
private theorem zkb (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbN) 0=(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbN) (((force (rot 4) zbN)^[5]) i)=((force (rot 4) zbN)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbN)).erase (((force (rot 4) zbN)^[5]) (0 : Fin 5))= {2,3,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbN) 5 (2 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbN) 5 (3 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbN) 5 (4 : Fin 5)=1 by decide]
  try norm_num
  try ring
private theorem zjW (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbO) 0=(C n+C (2 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbO) (((force (rot 4) zbO)^[5]) i)=((force (rot 4) zbO)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbO)).erase (((force (rot 4) zbO)^[5]) (0 : Fin 5))= {2,3,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbO) 5 (2 : Fin 5)=2 by decide]
  rw [show zab (force (rot 4) zbO) 5 (3 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbO) 5 (4 : Fin 5)=1 by decide]
  try norm_num
  try ring
private theorem zjH (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbX) 0=(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbX) (((force (rot 4) zbX)^[5]) i)=((force (rot 4) zbX)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbX)).erase (((force (rot 4) zbX)^[5]) (0 : Fin 5))= {3,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbX) 5 (3 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbX) 5 (4 : Fin 5)=1 by decide]
  try norm_num
  try ring
private theorem zkD (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbK) 0=(C n+C (1 : ℚ)*X)*(C n+C (2 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbK) (((force (rot 4) zbK)^[5]) i)=((force (rot 4) zbK)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbK)).erase (((force (rot 4) zbK)^[5]) (0 : Fin 5))= {1,3,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbK) 5 (1 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbK) 5 (3 : Fin 5)=2 by decide]
  rw [show zab (force (rot 4) zbK) 5 (4 : Fin 5)=1 by decide]
  try norm_num
  try ring
private theorem zkH (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbY) 0=(C n+C (2 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbY) (((force (rot 4) zbY)^[5]) i)=((force (rot 4) zbY)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbY)).erase (((force (rot 4) zbY)^[5]) (0 : Fin 5))= {3,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbY) 5 (3 : Fin 5)=2 by decide]
  rw [show zab (force (rot 4) zbY) 5 (4 : Fin 5)=1 by decide]
  try norm_num
  try ring
private theorem zjT (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbV) 0=(C n+C (3 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbV) (((force (rot 4) zbV)^[5]) i)=((force (rot 4) zbV)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbV)).erase (((force (rot 4) zbV)^[5]) (0 : Fin 5))= {3,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbV) 5 (3 : Fin 5)=3 by decide]
  rw [show zab (force (rot 4) zbV) 5 (4 : Fin 5)=1 by decide]
  try norm_num
  try ring
private theorem zkp (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zcj) 0=(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zcj) (((force (rot 4) zcj)^[5]) i)=((force (rot 4) zcj)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zcj)).erase (((force (rot 4) zcj)^[5]) (0 : Fin 5))= {4} by decide]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zcj) 5 (4 : Fin 5)=1 by decide]
  try norm_num
  try ring
private theorem zkt (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbM) 0=(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (2 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbM) (((force (rot 4) zbM)^[5]) i)=((force (rot 4) zbM)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbM)).erase (((force (rot 4) zbM)^[5]) (0 : Fin 5))= {1,2,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbM) 5 (1 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbM) 5 (2 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbM) 5 (4 : Fin 5)=2 by decide]
  try norm_num
  try ring
private theorem zjD (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbT) 0=(C n+C (1 : ℚ)*X)*(C n+C (2 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbT) (((force (rot 4) zbT)^[5]) i)=((force (rot 4) zbT)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbT)).erase (((force (rot 4) zbT)^[5]) (0 : Fin 5))= {2,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbT) 5 (2 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbT) 5 (4 : Fin 5)=2 by decide]
  try norm_num
  try ring
private theorem ziG (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbd) 0=(C n+C (2 : ℚ)*X)*(C n+C (2 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbd) (((force (rot 4) zbd)^[5]) i)=((force (rot 4) zbd)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbd)).erase (((force (rot 4) zbd)^[5]) (0 : Fin 5))= {2,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbd) 5 (2 : Fin 5)=2 by decide]
  rw [show zab (force (rot 4) zbd) 5 (4 : Fin 5)=2 by decide]
  try norm_num
  try ring
private theorem zio (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbt) 0=(C n+C (2 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbt) (((force (rot 4) zbt)^[5]) i)=((force (rot 4) zbt)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbt)).erase (((force (rot 4) zbt)^[5]) (0 : Fin 5))= {4} by decide]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbt) 5 (4 : Fin 5)=2 by decide]
  try norm_num
  try ring
private theorem ziB (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbf) 0=(C n+C (1 : ℚ)*X)*(C n+C (3 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbf) (((force (rot 4) zbf)^[5]) i)=((force (rot 4) zbf)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbf)).erase (((force (rot 4) zbf)^[5]) (0 : Fin 5))= {1,4} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbf) 5 (1 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbf) 5 (4 : Fin 5)=3 by decide]
  try norm_num
  try ring
private theorem ziU (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbv) 0=(C n+C (3 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbv) (((force (rot 4) zbv)^[5]) i)=((force (rot 4) zbv)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbv)).erase (((force (rot 4) zbv)^[5]) (0 : Fin 5))= {4} by decide]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbv) 5 (4 : Fin 5)=3 by decide]
  try norm_num
  try ring
private theorem ziI (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zby) 0=(C n+C (4 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zby) (((force (rot 4) zby)^[5]) i)=((force (rot 4) zby)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zby)).erase (((force (rot 4) zby)^[5]) (0 : Fin 5))= {4} by decide]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zby) 5 (4 : Fin 5)=4 by decide]
  try norm_num
  try ring
private theorem ziT (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbE) 0=1 := by
  have he : ∀ i : Fin 5,(force (rot 4) zbE) (((force (rot 4) zbE)^[5]) i)=((force (rot 4) zbE)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbE)).erase (((force (rot 4) zbE)^[5]) (0 : Fin 5))=(∅ : Finset (Fin 5)) by decide]
  rw [Finset.prod_empty]
  try norm_num
  try ring
private theorem ziL (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zaZ) 0=(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zaZ) (((force (rot 4) zaZ)^[5]) i)=((force (rot 4) zaZ)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zaZ)).erase (((force (rot 4) zaZ)^[5]) (0 : Fin 5))= {1,2,3} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zaZ) 5 (1 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zaZ) 5 (2 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zaZ) 5 (3 : Fin 5)=1 by decide]
  try norm_num
  try ring
private theorem ziE (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbc) 0=(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbc) (((force (rot 4) zbc)^[5]) i)=((force (rot 4) zbc)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbc)).erase (((force (rot 4) zbc)^[5]) (0 : Fin 5))= {2,3} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbc) 5 (2 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbc) 5 (3 : Fin 5)=1 by decide]
  try norm_num
  try ring
private theorem ziP (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbg) 0=(C n+C (2 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbg) (((force (rot 4) zbg)^[5]) i)=((force (rot 4) zbg)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbg)).erase (((force (rot 4) zbg)^[5]) (0 : Fin 5))= {2,3} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbg) 5 (2 : Fin 5)=2 by decide]
  rw [show zab (force (rot 4) zbg) 5 (3 : Fin 5)=1 by decide]
  try norm_num
  try ring
private theorem ziJ (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbq) 0=(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbq) (((force (rot 4) zbq)^[5]) i)=((force (rot 4) zbq)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbq)).erase (((force (rot 4) zbq)^[5]) (0 : Fin 5))= {3} by decide]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbq) 5 (3 : Fin 5)=1 by decide]
  try norm_num
  try ring
private theorem ziq (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbh) 0=(C n+C (1 : ℚ)*X)*(C n+C (2 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbh) (((force (rot 4) zbh)^[5]) i)=((force (rot 4) zbh)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbh)).erase (((force (rot 4) zbh)^[5]) (0 : Fin 5))= {1,3} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbh) 5 (1 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbh) 5 (3 : Fin 5)=2 by decide]
  try norm_num
  try ring
private theorem zip (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbr) 0=(C n+C (2 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbr) (((force (rot 4) zbr)^[5]) i)=((force (rot 4) zbr)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbr)).erase (((force (rot 4) zbr)^[5]) (0 : Fin 5))= {3} by decide]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbr) 5 (3 : Fin 5)=2 by decide]
  try norm_num
  try ring
private theorem zit (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbs) 0=(C n+C (3 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbs) (((force (rot 4) zbs)^[5]) i)=((force (rot 4) zbs)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbs)).erase (((force (rot 4) zbs)^[5]) (0 : Fin 5))= {3} by decide]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbs) 5 (3 : Fin 5)=3 by decide]
  try norm_num
  try ring
private theorem zir (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbC) 0=1 := by
  have he : ∀ i : Fin 5,(force (rot 4) zbC) (((force (rot 4) zbC)^[5]) i)=((force (rot 4) zbC)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbC)).erase (((force (rot 4) zbC)^[5]) (0 : Fin 5))=(∅ : Finset (Fin 5)) by decide]
  rw [Finset.prod_empty]
  try norm_num
  try ring
private theorem zim (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbe) 0=(C n+C (1 : ℚ)*X)*(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbe) (((force (rot 4) zbe)^[5]) i)=((force (rot 4) zbe)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbe)).erase (((force (rot 4) zbe)^[5]) (0 : Fin 5))= {1,2} by decide]
  rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbe) 5 (1 : Fin 5)=1 by decide]
  rw [show zab (force (rot 4) zbe) 5 (2 : Fin 5)=1 by decide]
  try norm_num
  try ring
private theorem zjc (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbw) 0=(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbw) (((force (rot 4) zbw)^[5]) i)=((force (rot 4) zbw)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbw)).erase (((force (rot 4) zbw)^[5]) (0 : Fin 5))= {2} by decide]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbw) 5 (2 : Fin 5)=1 by decide]
  try norm_num
  try ring
private theorem zja (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbo) 0=(C n+C (2 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbo) (((force (rot 4) zbo)^[5]) i)=((force (rot 4) zbo)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbo)).erase (((force (rot 4) zbo)^[5]) (0 : Fin 5))= {2} by decide]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbo) 5 (2 : Fin 5)=2 by decide]
  try norm_num
  try ring
private theorem ziD (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbG) 0=1 := by
  have he : ∀ i : Fin 5,(force (rot 4) zbG) (((force (rot 4) zbG)^[5]) i)=((force (rot 4) zbG)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbG)).erase (((force (rot 4) zbG)^[5]) (0 : Fin 5))=(∅ : Finset (Fin 5)) by decide]
  rw [Finset.prod_empty]
  try norm_num
  try ring
private theorem ziR (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbn) 0=(C n+C (1 : ℚ)*X) := by
  have he : ∀ i : Fin 5,(force (rot 4) zbn) (((force (rot 4) zbn)^[5]) i)=((force (rot 4) zbn)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbn)).erase (((force (rot 4) zbn)^[5]) (0 : Fin 5))= {1} by decide]
  rw [Finset.prod_singleton]
  rw [show zab (force (rot 4) zbn) 5 (1 : Fin 5)=1 by decide]
  try norm_num
  try ring
private theorem ziY (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbH) 0=1 := by
  have he : ∀ i : Fin 5,(force (rot 4) zbH) (((force (rot 4) zbH)^[5]) i)=((force (rot 4) zbH)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbH)).erase (((force (rot 4) zbH)^[5]) (0 : Fin 5))=(∅ : Finset (Fin 5)) by decide]
  rw [Finset.prod_empty]
  try norm_num
  try ring
private theorem ziz (n : ℚ) (hn : n≠0) :
    zag n (force (rot 4) zbD) 0=1 := by
  have he : ∀ i : Fin 5,(force (rot 4) zbD) (((force (rot 4) zbD)^[5]) i)=((force (rot 4) zbD)^[5]) i := by decide
  rw [zai n _ 0 5 he]
  rw [show (zap (force (rot 4) zbD)).erase (((force (rot 4) zbD)^[5]) (0 : Fin 5))=(∅ : Finset (Fin 5)) by decide]
  rw [Finset.prod_empty]
  try norm_num
  try ring
private theorem ziN (n : ℚ) (_hn : n≠0) :
    zag n (force (rot 4) zcI) 0=0 := by
  apply zfu n (force (rot 4) zcI) 0 (0 : Fin 5)
  · exact ⟨5, by decide, by decide⟩
  · decide
private theorem zeM : (Finset.univ : Finset (Finset (Fin 5)))= {zbB,zbN,zbO,zbX,zbK,zbY,zbV,zcj,zbM,zbT,zbd,zbt,zbf,zbv,zby,zbE,zaZ,zbc,zbg,zbq,zbh,zbr,zbs,zbC,zbe,zbw,zbo,zbG,zbn,zbH,zbD,zcI} := by decide
theorem zqA (n : ℚ) (hn : n≠0) :
    zbu n (rot 4) 0=
      (C n)^4+C (4 : ℚ)*(C n)^3*X+C (-5 : ℚ)*(C n)^3+C (6 : ℚ)*(C n)^2*X^2+C (-18 : ℚ)*(C n)^2*X+C (10 : ℚ)*(C n)^2+C (4 : ℚ)*(C n)*X^3+C (-21 : ℚ)*(C n)*X^2+C (30 : ℚ)*(C n)*X+C (-10 : ℚ)*(C n)+X^4+C (-8 : ℚ)*X^3+C (21 : ℚ)*X^2+C (-20 : ℚ)*X+C (5 : ℚ) := by
  unfold zbu
  rw [zeM]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  rw [zki n hn,zkb n hn,zjW n hn,zjH n hn,zkD n hn,zkH n hn,zjT n hn,zkp n hn,zkt n hn,zjD n hn,ziG n hn,zio n hn,ziB n hn,ziU n hn,ziI n hn,ziT n hn,ziL n hn,ziE n hn,ziP n hn,ziJ n hn,ziq n hn,zip n hn,zit n hn,zir n hn,zim n hn,zjc n hn,zja n hn,ziD n hn,ziR n hn,ziY n hn,ziz n hn,ziN n hn]
  rw [show zbB.card=0 by decide]
  rw [show zbN.card=1 by decide]
  rw [show zbO.card=1 by decide]
  rw [show zbX.card=2 by decide]
  rw [show zbK.card=1 by decide]
  rw [show zbY.card=2 by decide]
  rw [show zbV.card=2 by decide]
  rw [show zcj.card=3 by decide]
  rw [show zbM.card=1 by decide]
  rw [show zbT.card=2 by decide]
  rw [show zbd.card=2 by decide]
  rw [show zbt.card=3 by decide]
  rw [show zbf.card=2 by decide]
  rw [show zbv.card=3 by decide]
  rw [show zby.card=3 by decide]
  rw [show zbE.card=4 by decide]
  rw [show zaZ.card=1 by decide]
  rw [show zbc.card=2 by decide]
  rw [show zbg.card=2 by decide]
  rw [show zbq.card=3 by decide]
  rw [show zbh.card=2 by decide]
  rw [show zbr.card=3 by decide]
  rw [show zbs.card=3 by decide]
  rw [show zbC.card=4 by decide]
  rw [show zbe.card=2 by decide]
  rw [show zbw.card=3 by decide]
  rw [show zbo.card=3 by decide]
  rw [show zbG.card=4 by decide]
  rw [show zbn.card=3 by decide]
  rw [show zbH.card=4 by decide]
  rw [show zbD.card=4 by decide]
  rw [show zcI.card=5 by decide]
  simp only [Polynomial.C_ofNat,map_neg,map_one,map_zero]
  norm_num
  try ring
end zae.MarkedMasks
namespace zae.ScalarMasks
open scoped BigOperators Polynomial
open Polynomial Function zad zaB
theorem zdP {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    (n : ℚ) (p : U → U) (h : (zad.uGraph p).Connected) (hp : ∀ i,p i≠i) :
    zan n p=n*(Fintype.card U : ℚ) := by
  classical
  haveI : IsEmpty (Free p) :=⟨fun i=> hp i i.2⟩
  have hs0 : ∀ x : (zad.uGraph p).ConnectedComponent,x∉Set.range (zaw p) :=
    fun _ ⟨i,_⟩=> isEmptyElim i
  letI : Subsingleton ((zad.uGraph p).ConnectedComponent) :=h.preconnected.subsingleton_connectedComponent
  haveI : Subsingleton (zah p) :=inferInstance
  have hf : ¬zav p := by
    intro he
    exact isEmptyElim (zao he (Classical.choice inferInstance))
  have hc : Nat.card (zah p)=1 :=(zdG p).mpr ⟨hf,inferInstance⟩
  have hv : Nat.card (zbm p)=Fintype.card U :=
    (Nat.card_congr (Equiv.subtypeUnivEquiv (fun i=> hs0 _))).trans Nat.card_eq_fintype_card
  rw [zan,if_pos hc,hv,Fintype.card_eq_zero]
  simp
theorem zak {U : Type*} [Fintype U] [DecidableEq U]
    (n : ℚ) (p : U → U) (h : zav p) : zan n p=0 := by
  unfold zan
  rw [if_neg (by have h' :=(zaT p).mpr h;omega)]
end zae.ScalarMasks
namespace zae.ScalarMasks
open scoped BigOperators Polynomial
open Polynomial Function zad
def rot (l : ℕ) (i : Fin (l+1)) : Fin (l+1) :=
  ⟨(i.val+1) % (l+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
private abbrev zbW : Finset (Fin 3) := ∅
private abbrev zcm : Finset (Fin 3) := {0}
private abbrev zck : Finset (Fin 3) := {1}
private abbrev zct : Finset (Fin 3) := {0,1}
private abbrev zci : Finset (Fin 3) := {2}
private abbrev zcw : Finset (Fin 3) := {0,2}
private abbrev zcv : Finset (Fin 3) := {1,2}
private abbrev zdz : Finset (Fin 3) := {0,1,2}
private theorem znV (n : ℚ) : zan n (force (rot 2) zbW)=0 := by
 apply zak
 have he : ∀ i : Fin 3,(force (rot 2) zbW) (((force (rot 2) zbW)^[3]) i)=((force (rot 2) zbW)^[3]) i := by decide
 exact fun i=> ⟨3,he i⟩
private theorem znL (n : ℚ) : zan n (force (rot 2) zcm)=0 := by
 apply zak
 have he : ∀ i : Fin 3,(force (rot 2) zcm) (((force (rot 2) zcm)^[3]) i)=((force (rot 2) zcm)^[3]) i := by decide
 exact fun i=> ⟨3,he i⟩
private theorem znX (n : ℚ) : zan n (force (rot 2) zck)=0 := by
 apply zak
 have he : ∀ i : Fin 3,(force (rot 2) zck) (((force (rot 2) zck)^[3]) i)=((force (rot 2) zck)^[3]) i := by decide
 exact fun i=> ⟨3,he i⟩
private theorem zot (n : ℚ) : zan n (force (rot 2) zct)=0 := by
 apply zak
 have he : ∀ i : Fin 3,(force (rot 2) zct) (((force (rot 2) zct)^[3]) i)=((force (rot 2) zct)^[3]) i := by decide
 exact fun i=> ⟨3,he i⟩
private theorem znR (n : ℚ) : zan n (force (rot 2) zci)=0 := by
 apply zak
 have he : ∀ i : Fin 3,(force (rot 2) zci) (((force (rot 2) zci)^[3]) i)=((force (rot 2) zci)^[3]) i := by decide
 exact fun i=> ⟨3,he i⟩
private theorem zoq (n : ℚ) : zan n (force (rot 2) zcw)=0 := by
 apply zak
 have he : ∀ i : Fin 3,(force (rot 2) zcw) (((force (rot 2) zcw)^[3]) i)=((force (rot 2) zcw)^[3]) i := by decide
 exact fun i=> ⟨3,he i⟩
private theorem zob (n : ℚ) : zan n (force (rot 2) zcv)=0 := by
 apply zak
 have he : ∀ i : Fin 3,(force (rot 2) zcv) (((force (rot 2) zcv)^[3]) i)=((force (rot 2) zcv)^[3]) i := by decide
 exact fun i=> ⟨3,he i⟩
private theorem zoe (n : ℚ) : zan n (force (rot 2) zdz)=n*3 := by
 have hf : force (rot 2) zdz=rot 2 := by
   funext x
   have hh : ∀ y : Fin 3,y∈zdz := by decide
   simp [force,hh x]
 rw [hf]
 have hr : ∀ y : Fin 3, ∃ k : Fin 3,(((rot 2)^[k.val]) (0 : Fin 3))=y := by decide
 have hconn : (zad.uGraph (rot 2)).Connected := by
   apply SimpleGraph.Connected.mk
   have e (y : Fin 3) : (zad.uGraph (rot 2)).Reachable 0 y := by
     obtain ⟨k,hk⟩ :=hr y
     exact hk ▸ zaA (rot 2) 0 k.val
   exact fun x y=> (e x).symm.trans (e y)
 rw [zdP n (rot 2) hconn (by decide)]
 simp
private theorem zeL : (Finset.univ : Finset (Finset (Fin 3)))= {zbW,zcm,zck,zct,zci,zcw,zcv,zdz} := by decide
theorem zqD (n : ℚ) : zaM n (rot 2)= -(3:ℚ)*n := by
 unfold zaM
 rw [zeL]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_singleton]
 rw [znV n,znL n,znX n,zot n,znR n,zoq n,zob n,zoe n]
 rw [show zdz.card=3 by decide]
 norm_num
 try ring
private abbrev zbB : Finset (Fin 5) := ∅
private abbrev zbN : Finset (Fin 5) := {0}
private abbrev zbO : Finset (Fin 5) := {1}
private abbrev zbX : Finset (Fin 5) := {0,1}
private abbrev zbK : Finset (Fin 5) := {2}
private abbrev zbY : Finset (Fin 5) := {0,2}
private abbrev zbV : Finset (Fin 5) := {1,2}
private abbrev zcj : Finset (Fin 5) := {0,1,2}
private abbrev zbM : Finset (Fin 5) := {3}
private abbrev zbT : Finset (Fin 5) := {0,3}
private abbrev zbd : Finset (Fin 5) := {1,3}
private abbrev zbt : Finset (Fin 5) := {0,1,3}
private abbrev zbf : Finset (Fin 5) := {2,3}
private abbrev zbv : Finset (Fin 5) := {0,2,3}
private abbrev zby : Finset (Fin 5) := {1,2,3}
private abbrev zbE : Finset (Fin 5) := {0,1,2,3}
private abbrev zaZ : Finset (Fin 5) := {4}
private abbrev zbc : Finset (Fin 5) := {0,4}
private abbrev zbg : Finset (Fin 5) := {1,4}
private abbrev zbq : Finset (Fin 5) := {0,1,4}
private abbrev zbh : Finset (Fin 5) := {2,4}
private abbrev zbr : Finset (Fin 5) := {0,2,4}
private abbrev zbs : Finset (Fin 5) := {1,2,4}
private abbrev zbC : Finset (Fin 5) := {0,1,2,4}
private abbrev zbe : Finset (Fin 5) := {3,4}
private abbrev zbw : Finset (Fin 5) := {0,3,4}
private abbrev zbo : Finset (Fin 5) := {1,3,4}
private abbrev zbG : Finset (Fin 5) := {0,1,3,4}
private abbrev zbn : Finset (Fin 5) := {2,3,4}
private abbrev zbH : Finset (Fin 5) := {0,2,3,4}
private abbrev zbD : Finset (Fin 5) := {1,2,3,4}
private abbrev zcI : Finset (Fin 5) := {0,1,2,3,4}
private theorem zom (n : ℚ) : zan n (force (rot 4) zbB)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbB) (((force (rot 4) zbB)^[5]) i)=((force (rot 4) zbB)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zod (n : ℚ) : zan n (force (rot 4) zbN)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbN) (((force (rot 4) zbN)^[5]) i)=((force (rot 4) zbN)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem znP (n : ℚ) : zan n (force (rot 4) zbO)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbO) (((force (rot 4) zbO)^[5]) i)=((force (rot 4) zbO)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zof (n : ℚ) : zan n (force (rot 4) zbX)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbX) (((force (rot 4) zbX)^[5]) i)=((force (rot 4) zbX)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zoi (n : ℚ) : zan n (force (rot 4) zbK)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbK) (((force (rot 4) zbK)^[5]) i)=((force (rot 4) zbK)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem znZ (n : ℚ) : zan n (force (rot 4) zbY)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbY) (((force (rot 4) zbY)^[5]) i)=((force (rot 4) zbY)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zog (n : ℚ) : zan n (force (rot 4) zbV)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbV) (((force (rot 4) zbV)^[5]) i)=((force (rot 4) zbV)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem znS (n : ℚ) : zan n (force (rot 4) zcj)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zcj) (((force (rot 4) zcj)^[5]) i)=((force (rot 4) zcj)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zoE (n : ℚ) : zan n (force (rot 4) zbM)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbM) (((force (rot 4) zbM)^[5]) i)=((force (rot 4) zbM)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem znY (n : ℚ) : zan n (force (rot 4) zbT)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbT) (((force (rot 4) zbT)^[5]) i)=((force (rot 4) zbT)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmr (n : ℚ) : zan n (force (rot 4) zbd)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbd) (((force (rot 4) zbd)^[5]) i)=((force (rot 4) zbd)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zni (n : ℚ) : zan n (force (rot 4) zbt)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbt) (((force (rot 4) zbt)^[5]) i)=((force (rot 4) zbt)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmv (n : ℚ) : zan n (force (rot 4) zbf)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbf) (((force (rot 4) zbf)^[5]) i)=((force (rot 4) zbf)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmC (n : ℚ) : zan n (force (rot 4) zbv)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbv) (((force (rot 4) zbv)^[5]) i)=((force (rot 4) zbv)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmJ (n : ℚ) : zan n (force (rot 4) zby)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zby) (((force (rot 4) zby)^[5]) i)=((force (rot 4) zby)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmA (n : ℚ) : zan n (force (rot 4) zbE)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbE) (((force (rot 4) zbE)^[5]) i)=((force (rot 4) zbE)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmH (n : ℚ) : zan n (force (rot 4) zaZ)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zaZ) (((force (rot 4) zaZ)^[5]) i)=((force (rot 4) zaZ)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmD (n : ℚ) : zan n (force (rot 4) zbc)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbc) (((force (rot 4) zbc)^[5]) i)=((force (rot 4) zbc)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmz (n : ℚ) : zan n (force (rot 4) zbg)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbg) (((force (rot 4) zbg)^[5]) i)=((force (rot 4) zbg)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmQ (n : ℚ) : zan n (force (rot 4) zbq)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbq) (((force (rot 4) zbq)^[5]) i)=((force (rot 4) zbq)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmw (n : ℚ) : zan n (force (rot 4) zbh)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbh) (((force (rot 4) zbh)^[5]) i)=((force (rot 4) zbh)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmt (n : ℚ) : zan n (force (rot 4) zbr)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbr) (((force (rot 4) zbr)^[5]) i)=((force (rot 4) zbr)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmZ (n : ℚ) : zan n (force (rot 4) zbs)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbs) (((force (rot 4) zbs)^[5]) i)=((force (rot 4) zbs)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmW (n : ℚ) : zan n (force (rot 4) zbC)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbC) (((force (rot 4) zbC)^[5]) i)=((force (rot 4) zbC)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmG (n : ℚ) : zan n (force (rot 4) zbe)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbe) (((force (rot 4) zbe)^[5]) i)=((force (rot 4) zbe)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmT (n : ℚ) : zan n (force (rot 4) zbw)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbw) (((force (rot 4) zbw)^[5]) i)=((force (rot 4) zbw)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmN (n : ℚ) : zan n (force (rot 4) zbo)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbo) (((force (rot 4) zbo)^[5]) i)=((force (rot 4) zbo)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem znc (n : ℚ) : zan n (force (rot 4) zbG)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbG) (((force (rot 4) zbG)^[5]) i)=((force (rot 4) zbG)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmX (n : ℚ) : zan n (force (rot 4) zbn)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbn) (((force (rot 4) zbn)^[5]) i)=((force (rot 4) zbn)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmV (n : ℚ) : zan n (force (rot 4) zbH)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbH) (((force (rot 4) zbH)^[5]) i)=((force (rot 4) zbH)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem znj (n : ℚ) : zan n (force (rot 4) zbD)=0 := by
 apply zak
 have he : ∀ i : Fin 5,(force (rot 4) zbD) (((force (rot 4) zbD)^[5]) i)=((force (rot 4) zbD)^[5]) i := by decide
 exact fun i=> ⟨5,he i⟩
private theorem zmu (n : ℚ) : zan n (force (rot 4) zcI)=n*5 := by
 have hf : force (rot 4) zcI=rot 4 := by
   funext x
   have hh : ∀ y : Fin 5,y∈zcI := by decide
   simp [force,hh x]
 rw [hf]
 have hr : ∀ y : Fin 5, ∃ k : Fin 5,(((rot 4)^[k.val]) (0 : Fin 5))=y := by decide
 have hconn : (zad.uGraph (rot 4)).Connected := by
   apply SimpleGraph.Connected.mk
   have e (y : Fin 5) : (zad.uGraph (rot 4)).Reachable 0 y := by
     obtain ⟨k,hk⟩ :=hr y
     exact hk ▸ zaA (rot 4) 0 k.val
   exact fun x y=> (e x).symm.trans (e y)
 rw [zdP n (rot 4) hconn (by decide)]
 simp
private theorem zeM : (Finset.univ : Finset (Finset (Fin 5)))= {zbB,zbN,zbO,zbX,zbK,zbY,zbV,zcj,zbM,zbT,zbd,zbt,zbf,zbv,zby,zbE,zaZ,zbc,zbg,zbq,zbh,zbr,zbs,zbC,zbe,zbw,zbo,zbG,zbn,zbH,zbD,zcI} := by decide
theorem zpR (n : ℚ) : zaM n (rot 4)= -(5:ℚ)*n := by
 unfold zaM
 rw [zeM]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_insert (by decide)]
 rw [Finset.sum_singleton]
 rw [zom n,zod n,znP n,zof n,zoi n,znZ n,zog n,znS n,zoE n,znY n,zmr n,zni n,zmv n,zmC n,zmJ n,zmA n,zmH n,zmD n,zmz n,zmQ n,zmw n,zmt n,zmZ n,zmW n,zmG n,zmT n,zmN n,znc n,zmX n,zmV n,znj n,zmu n]
 rw [show zcI.card=5 by decide]
 norm_num
 try ring
end zae.ScalarMasks
namespace zac
open scoped Polynomial BigOperators
open Polynomial
def NN (P : ℚ[X]) : Prop := ∀ j,0≤ P.coeff j
def CL (P Q : ℚ[X]) : Prop := ∀ j,P.coeff j≤ Q.coeff j
theorem nn_add {P Q : ℚ[X]} (hP : NN P) (hQ : NN Q) : NN (P+Q) :=
  fun j=> by rw [coeff_add]; exact add_nonneg (hP j) (hQ j)
theorem nn_mul {P Q : ℚ[X]} (hP : NN P) (hQ : NN Q) : NN (P*Q) := by
 intro k
 rw [coeff_mul]
 exact Finset.sum_nonneg (fun ij _=> mul_nonneg (hP _) (hQ _))
theorem cl_mul {P Q R S : ℚ[X]} (hP : NN P) (hR : NN R) (hPQ : CL P Q) (hRS : CL R S) :
    CL (P*R) (Q*S) := by
  intro i
  rw [coeff_mul,coeff_mul]
  exact Finset.sum_le_sum (fun ij _=> mul_le_mul (hPQ _) (hRS _) (hR _) ((hP _).trans (hPQ _)))
theorem cl_pow {P Q : ℚ[X]} (hP : NN P) (hle : CL P Q) (k : ℕ) : CL (P^k) (Q^k) := by
 have H (j : ℕ) : NN (P^j) := by
   induction j with
   | zero=> intro i;simp [coeff_one];positivity
   | succ j ih=> rw [pow_succ]; exact nn_mul ih hP
 induction k with
 | zero=> intro i;rfl
 | succ k ih=>
   rw [pow_succ,pow_succ]
   exact cl_mul (H k) hP ih hle
noncomputable def lam (b : ℕ) (P : ℚ[X]) : ℚ :=
  ∑ j∈Finset.range b,(j.factorial : ℚ)*P.coeff (j+2)
theorem znh (b : ℕ) (P Q : ℚ[X]) : lam b (P+Q)=lam b P+lam b Q := by
 unfold lam
 simp_rw [coeff_add,mul_add,Finset.sum_add_distrib]
theorem zsR (b : ℕ) (P Q : ℚ[X]) : lam b (P-Q)=lam b P - lam b Q := by
 unfold lam
 simp_rw [coeff_sub,mul_sub,Finset.sum_sub_distrib]
theorem zpc (b : ℕ) {P Q : ℚ[X]} (h : CL P Q) : lam b P≤ lam b Q := by
 unfold lam
 exact Finset.sum_le_sum (fun j _=> mul_le_mul_of_nonneg_left (h _) (by positivity))
theorem zsq (b : ℕ) (hb : 0 < b) {P : ℚ[X]} (h : NN P) : P.coeff 2≤ lam b P := by
 unfold lam
 have hu : (0:ℕ)∈Finset.range b :=Finset.mem_range.mpr hb
 have hp :=Finset.single_le_sum
   (fun j (hj : j∈Finset.range b)=> mul_nonneg (by positivity : (0:ℚ)≤ j.factorial) (h (j+2))) hu
 simpa using hp
theorem zkw {P Q : ℚ[X]} (hP : NN P) (hQ : NN Q) (a b : ℕ) :
    P.coeff a*Q.coeff b≤(P*Q).coeff (a+b) := by
  rw [coeff_mul]
  have hm : (a,b)∈Finset.HasAntidiagonal.antidiagonal (a+b) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  change P.coeff a * Q.coeff b ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (a+b), P.coeff ij.1 * Q.coeff ij.2
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => P.coeff ij.1 * Q.coeff ij.2)
    (fun ij _ => mul_nonneg (hP ij.1) (hQ ij.2)) hm
noncomputable def eval (n : ℚ) (b : ℕ) (P : ℚ[X]) (C0 : ℚ) :=
  (1-n⁻¹)*P.coeff 0 - lam b P+C0/n^2
theorem zkO (n : ℚ) (b : ℕ) (P Q : ℚ[X]) (A B : ℚ) :
    eval n b Q B - eval n b P A=
      -(1-n⁻¹)*(P-Q).coeff 0+lam b (P-Q)+(B-A)/n^2 := by
  unfold eval
  rw [coeff_sub,zsR,sub_div]
  ring
theorem zhJ (n : ℚ) (hn : 0 < n) (b : ℕ) (hb : 0 < b)
    (P Q W B : ℚ[X]) (cOld cNew : ℚ) (hDiff : P-Q=W*B)
    (hw : NN W) (hB : NN B) (hw0 : 0 < W.coeff 0) (hB0 : 0 < B.coeff 0)
    (hQuad : W.coeff 0≤ W.coeff 2) (hclosed : cOld≤ cNew) :
    eval n b P cOld < eval n b Q cNew := by
  have hc : (W*B).coeff 0=W.coeff 0*B.coeff 0 := by simp [coeff_mul]
  have h0 : 0 < (W*B).coeff 0 := by rw [hc];positivity
  have h2 :=zkw hw hB 2 0
  have hLambda : (W*B).coeff 0≤ lam b (W*B) := by
    rw [hc]
    exact (mul_le_mul_of_nonneg_right hQuad hB0.le).trans (h2.trans (zsq b hb (nn_mul hw hB)))
  have hdelta : 0 < eval n b Q cNew - eval n b P cOld := by
    rw [zkO,hDiff]
    have c : 0≤(cNew-cOld)/n^2 :=div_nonneg (sub_nonneg.mpr hclosed) (by positivity)
    have pos : 0 < n⁻¹*(W*B).coeff 0 :=mul_pos (inv_pos.mpr hn) h0
    linarith
  exact sub_pos.mp hdelta
theorem zft (n : ℚ) (hn : 0 < n) (b : ℕ)
    (P Q : ℚ[X]) (cOld cNew : ℚ) (gain : ℚ)
    (hclosed : gain*n*(P-Q).coeff 0≤ cNew-cOld)
    (hLambda : (1 - (gain+1)/n)*(P-Q).coeff 0 < lam b (P-Q)) :
    eval n b P cOld < eval n b Q cNew := by
  have hc :=div_le_div_of_nonneg_right hclosed (show 0≤ n^2 by positivity)
  have E : gain*n*(P-Q).coeff 0/n^2=(gain/n)*(P-Q).coeff 0 := by field_simp
  rw [E] at hc
  have hh : 0 < eval n b Q cNew - eval n b P cOld := by
    rw [zkO]
    have t : ((1 - (gain+1)/n)*(P-Q).coeff 0)=
        (1-n⁻¹)*(P-Q).coeff 0 - (gain/n)*(P-Q).coeff 0 := by
      rw [add_div,one_div]
      ring
    linarith
  exact sub_pos.mp hh
end zac
namespace zaX
open scoped BigOperators
def zbj (n s k : ℕ) : ℚ :=(s.descFactorial k : ℚ)/(n:ℚ)^k
def ser (n s : ℕ) : ℚ := ∑ k∈Finset.range (s+1),zbj n s k
theorem zcX (n s k : ℕ) : 0≤ zbj n s k := by unfold zbj;positivity
@[simp] theorem falling_zero (n s : ℕ) : zbj n s 0=1 := by simp [zbj]
theorem zqy (n s k : ℕ) (hk : s < k) : zbj n s k=0 := by
 simp [zbj,Nat.descFactorial_eq_zero_iff_lt.mpr hk]
theorem zhg (n s k : ℕ) (hn : 0 < n) (hk : k≤ s) :
    (n:ℚ)*zbj n s (k+1)=((s:ℚ)-k)*zbj n s k := by
  have hn' : (n:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [zbj,zbj,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hk,pow_succ]
  field_simp [hn']
theorem zmb (n s : ℕ) (hn : 0 < n) :
    ser n (s+1)=1+((s+1:ℕ):ℚ)/n*ser n s := by
  have hn' : (n:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
  unfold ser
  rw [Finset.sum_range_succ',falling_zero,add_comm,Finset.mul_sum]
  apply congrArg (fun r : ℚ=> 1+r)
  apply Finset.sum_congr rfl
  intro i _
  simp only [zbj,Nat.succ_descFactorial_succ,Nat.cast_mul,pow_succ]
  field_simp [hn']
theorem zrP (n s : ℕ) (hn : 0 < n) :
    ∑ k∈Finset.range (s+1),(k:ℚ)*zbj n s k=n - ((n:ℚ)-s)*ser n s := by
  have A : (∑ k∈Finset.range (s+1),zbj n s (k+1))=ser n s - 1 := by
    have ht :=Finset.sum_range_succ' (zbj n s) (s+1)
    rw [Finset.sum_range_succ (zbj n s) (s+1),zqy n s (s+1) (by omega),add_zero,
      falling_zero] at ht
    linarith [show (∑ k∈Finset.range (s+1),zbj n s k)=ser n s from rfl]
  have B : (n:ℚ)*(ser n s - 1)=
      (s:ℚ)*ser n s - ∑ k∈Finset.range (s+1),(k:ℚ)*zbj n s k := by
    rw [← A,Finset.mul_sum]
    conv_rhs=> rw [ser,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [zhg n s k hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    ring
  linarith
theorem zpl (n s : ℕ) (hn : 0 < n) (hs : s≤ n) :
    ∑ k∈Finset.range (s+1),((k:ℚ)+1)*zbj n s k≤ ser n s+n := by
  simp_rw [add_mul,one_mul,Finset.sum_add_distrib]
  rw [zrP n s hn]
  change (n:ℚ) - ((n:ℚ)-s)*ser n s+ser n s≤_
  have H : 0≤ ser n s :=Finset.sum_nonneg (fun k _=> zcX n s k)
  have H' : (s:ℚ)≤ n := by exact_mod_cast hs
  linarith [mul_nonneg (sub_nonneg.mpr H') H]
theorem zhe (n k j : ℕ) (hj : 3≤ j) (hn : k+j-2≤ n) :
    ((k+j-2).factorial : ℚ)≤ k.factorial*(k+1:ℕ)*(n:ℚ)^(j-3) := by
  obtain ⟨l,hl⟩ : ∃ l,j=l+3 :=⟨j-3, by omega⟩
  subst j
  induction l with
  | zero=>
    have h : k+(0+3)-2=k+1 := by omega
    rw [h,Nat.factorial_succ,Nat.cast_mul]
    norm_num
    ring_nf
    rfl
  | succ l ih=>
    have h : k+(l+1+3)-2=(k+(l+3)-2)+1 := by omega
    have h' : l+1+3-3=(l+3-3)+1 := by omega
    rw [h,h',Nat.factorial_succ,Nat.cast_mul,pow_succ]
    have A : (↑(k+(l+3)-2+1):ℚ)≤ n := by exact_mod_cast (by omega : k+(l+3)-2+1≤ n)
    have B :=ih (by omega) (by omega)
    calc
      _≤(n:ℚ)*(↑k.factorial* ↑(k+1 : ℕ)*(n:ℚ)^(l+3-3)) :=
        mul_le_mul A B (by positivity) (by positivity)
      _=_ := by ring
end zaX
namespace zdQ
open scoped BigOperators
theorem zgF (R : Type*) [CommRing R] (a : ℕ → R) (x n : R)
    (hn : x*n=1) (k : ℕ) :
    (∑ j∈Finset.range (k+1),(j.factorial : R)*x^(j+2)*
      (n*a (j+1) - (j+2 : ℕ)*a (j+2)))=
    x*a 1 - (∑ j∈Finset.range (k+1),(j.factorial : R)*x^(j+2)*a (j+2)) -
      (((k+1).factorial : R)*x^(k+2)*a (k+2)) := by
  have step (j : ℕ) :
      (j.factorial : R)*x^(j+2)*(n*a (j+1) - (j+2 : ℕ)*a (j+2))=
      (j.factorial : R)*x^(j+1)*a (j+1) -
       ((j+1).factorial : R)*x^(j+2)*a (j+2) -
       (j.factorial : R)*x^(j+2)*a (j+2) := by
    have top : x ^ (j+2)*n=x ^ (j+1) := by
      rw [pow_succ,mul_assoc,hn,mul_one]
    rw [Nat.factorial_succ,Nat.cast_mul]
    push_cast
    calc
      _=(j.factorial : R)*(x^(j+2)*n)*a (j+1) -
          (j.factorial : R)*x^(j+2)*(j+2 : ℕ)*a (j+2) := by simp only [Nat.cast_add,Nat.cast_ofNat];ring
      _=_ := by rw [top];simp only [Nat.cast_add,Nat.cast_ofNat];ring
  induction k with
  | zero=>
    simpa using step 0
  | succ k ih=>
    rw [Finset.sum_range_succ _ (k+1),ih,Finset.sum_range_succ _ (k+1),step]
    ring
end zdQ
namespace zac
open scoped Polynomial BigOperators
open Polynomial zaX
noncomputable def zay (n s : ℕ) : ℚ[X] :=
  (1+C ((n:ℚ)⁻¹)*X)^s
theorem zcg (n s k : ℕ) (hn : 0 < n) :
    (zay n s).coeff k=(s.choose k : ℚ)*(n:ℚ)⁻¹^k := by
  have hne : (n:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have h0 : 1+C ((n:ℚ)⁻¹)*X=C ((n:ℚ)⁻¹)*(X+C (n:ℚ)) := by
    rw [mul_add,← C_mul,inv_mul_cancel₀ hne,C_1,add_comm]
  unfold zay
  rw [h0,mul_pow,← C_pow,coeff_C_mul,coeff_X_add_C_pow]
  by_cases h : k≤ s
  · have hx : ((n:ℚ)⁻¹)^s*(n:ℚ)^(s-k)=((n:ℚ)⁻¹)^k := by
      conv_lhs=> arg 1;rw [← Nat.sub_add_cancel h,pow_add]
      rw [mul_right_comm,← mul_pow,inv_mul_cancel₀ hne,one_pow,one_mul]
    rw [← mul_assoc,hx,mul_comm]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h),Nat.cast_zero,mul_zero,mul_zero,zero_mul]
theorem znn (n j : ℕ) :
    n*n.choose (j+1)=(j+2)*n.choose (j+2)+(j+1)*n.choose (j+1) := by
  cases n with
  | zero=> simp [Nat.choose_zero_succ]
  | succ n=>
    change (n+1)*(n+1).choose (j+1)=
      (j+2)*(n+1).choose (j+2)+(j+1)*(n+1).choose (j+1)
    calc
      _=(n+1)*(n.choose j+n.choose (j+1)) := by rw [Nat.choose_succ_succ]
      _=_ := by
        rw [Nat.mul_add,Nat.add_one_mul_choose_eq,Nat.add_one_mul_choose_eq]
        ring
theorem zgl (n : ℕ) (hn : 2≤ n) :
    lam n (zay n n)=1 - (n:ℚ)⁻¹ - ((n:ℚ)-1)/(n:ℚ)^2*ser n (n-2) := by
  let x : ℚ :=(n:ℚ)⁻¹
  have hne : (n:ℚ)≠0 := by exact_mod_cast (by omega : n≠0)
  have hx : x*(n:ℚ)=1 :=inv_mul_cancel₀ hne
  have hn' : 0 < n := by omega
  let a : ℕ → ℚ :=fun j=> (n.choose j : ℚ)
  have hb (j : ℕ) : (n:ℚ)*a (j+1) - (j+2 : ℕ)*a (j+2)=(j+1:ℕ)*a (j+1) := by
    have he :=congrArg (fun z : ℕ=> (z:ℚ)) (znn n j)
    push_cast at he ⊢
    dsimp [a]
    linarith
  have last : a (n-1+2)=0 := by
    dsimp [a]
    rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
  have hT :=zdQ.zgF ℚ a x n hx (n-1)
  simp_rw [hb] at hT
  rw [last,mul_zero,sub_zero,show n-1+1=n by omega] at hT
  unfold lam
  simp_rw [zcg n n _ hn']
  change (∑ j∈Finset.range n,(j.factorial:ℚ)*(a (j+2)*x^(j+2)))=_
  have hL : (∑ j∈Finset.range n,(j.factorial:ℚ)*(a (j+2)*x^(j+2)))=
      ∑ j∈Finset.range n,(j.factorial:ℚ)*x^(j+2)*a (j+2) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hL]
  have hOne : x*a 1=1 := by simpa [a,Nat.choose_one_right] using hx
  rw [hOne] at hT
  have LHS : (∑ j∈Finset.range n,(j.factorial:ℚ)*x^(j+2)*((j+1:ℕ)*a (j+1)))=
      x+((n:ℚ)-1)/(n:ℚ)^2*ser n (n-2) := by
    have hrec (j : ℕ) :
        (j.factorial:ℚ)*x^(j+2)*((j+1:ℕ)*a (j+1))=
          (n.descFactorial (j+1):ℚ)*x^(j+2) := by
      unfold a
      rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.factorial_succ,Nat.cast_mul,Nat.cast_mul]
      ring
    simp_rw [hrec]
    conv_lhs=> rw [← Nat.sub_add_cancel (show 1≤ n by omega),Finset.sum_range_succ']
    rw [Nat.descFactorial_one]
    have hx2 : (n:ℚ)*x^2=x := by nth_rw 1 [pow_two];rw [mul_comm _ (x*x),mul_assoc,hx,mul_one]
    simp only [Nat.sub_add_cancel (show 1≤ n by omega),zero_add,hx2]
    rw [show n-1=n-2+1 by omega,add_comm (a:=x)]
    congr 1
    unfold ser
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have de : n.descFactorial (j+1+1)=n*(n-1)*(n-2).descFactorial j := by
      obtain ⟨m,rfl⟩ : ∃ m,n=m+2 :=⟨n-2, by omega⟩
      rw [show m+2=m.succ.succ by rfl,Nat.succ_descFactorial_succ,Nat.succ_descFactorial_succ]
      simp
      ring
    rw [de,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1≤ n)]
    dsimp [zbj,x]
    rw [pow_add,inv_pow]
    field_simp [hne]
    ring
  rw [LHS] at hT
  change _=1-x-((n:ℚ)-1)/(n:ℚ)^2*ser n (n-2)
  linarith
end zac
namespace zac
open scoped Polynomial BigOperators
open Polynomial zaX
noncomputable def lm (n s j : ℕ) : ℚ :=
  ∑ k∈(Finset.range (s+1)).filter (fun k=> 2≤ k+j),
    ((k+j-2).factorial : ℚ)*(s.choose k : ℚ)*(n:ℚ)⁻¹^k
theorem zda (n s j b : ℕ) (hn : 0 < n) (hsize : s+j≤ b+1) :
    lam b (X^j*zay n s)=lm n s j := by
  classical
  unfold lam lm
  let ser :=(Finset.range b).filter (fun t=> j≤ t+2∧t+2-j≤ s)
  have ht (t : ℕ) (htb : t∈Finset.range b) (htt : t∉ser) :
      (t.factorial:ℚ)*(X^j*zay n s).coeff (t+2)=0 := by
    rw [coeff_X_pow_mul']
    by_cases hh : j≤ t+2
    · have hs : s < t+2-j := by
        by_contra h
        exact htt (Finset.mem_filter.mpr ⟨htb,hh, by omega⟩)
      simp [hh,zcg n s _ hn,Nat.choose_eq_zero_of_lt hs]
    · simp [hh]
  rw [← Finset.sum_subset (show ser ⊆ Finset.range b from Finset.filter_subset _ _) ht]
  refine Finset.sum_bij (fun t _=> t+2-j) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨htb,hj,hs⟩ :=Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  · intro t ht u hu e
    have hA :=(Finset.mem_filter.mp ht).2.1
    have hB :=(Finset.mem_filter.mp hu).2.1
    omega
  · intro k hk
    obtain ⟨hks,hkj⟩ :=Finset.mem_filter.mp hk
    have hks' :=Finset.mem_range.mp hks
    exact ⟨k+j-2,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩, by omega⟩
  · intro t ht
    obtain ⟨_,hj,hs⟩ :=Finset.mem_filter.mp ht
    rw [coeff_X_pow_mul',if_pos hj,zcg n s _ hn,
      show t+2-j+j-2=t by omega]
    ring
theorem lm_two (n s : ℕ) (hn : 0 < n) : lm n s 2=ser n s := by
 unfold lm ser
 rw [Finset.filter_true_of_mem (by intro i hi;omega)]
 apply Finset.sum_congr rfl
 intro k hk
 rw [show k+2-2=k by omega,zbj,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
   inv_pow,div_eq_mul_inv]
theorem zrJ (n s : ℕ) (hn : 0 < n) : lm n s 1≤ ser n s := by
 unfold lm ser
 trans ∑ k∈(Finset.range (s+1)).filter (fun k=> 2≤ k+1),zbj n s k
 · apply Finset.sum_le_sum
   intro k hk
   rw [zbj,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,inv_pow,div_eq_mul_inv]
   have hh : ((k+1-2).factorial : ℚ)≤ k.factorial := by exact_mod_cast Nat.factorial_le (by omega)
   gcongr
 · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _=> zcX n s i)
theorem zsw (n s j : ℕ) (hn : 0 < n) (hj : 3≤ j) (hs : s+j-2≤ n) (hsn : s≤ n) :
    lm n s j≤(n:ℚ)^(j-3)*(ser n s+n) := by
  unfold lm
  rw [Finset.filter_true_of_mem (by intro i hi;omega)]
  have he : (∑ k∈Finset.range (s+1),((k+j-2).factorial : ℚ)*(s.choose k : ℚ)*(n:ℚ)⁻¹^k)≤
      (n:ℚ)^(j-3)*(∑ k∈Finset.range (s+1),(k+1:ℚ)*zbj n s k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk' :=Finset.mem_range.mp hk
    have h :=zhe n k j hj (by omega)
    have g :=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity : 0≤(s.choose k:ℚ)))
       (by positivity : 0≤(n:ℚ)⁻¹^k)
    rw [zbj,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,div_eq_mul_inv,← inv_pow]
    push_cast at g
    convert g using 1 <;> ring
  exact he.trans (mul_le_mul_of_nonneg_left (zpl n s hn hsn) (by positivity))
end zac
namespace zdT
theorem zoS (n C M ser d : ℚ)
    (hn : 100≤ n) (hC : 0≤ C∧C≤36) (hM : 0≤ M∧M≤466)
    (hT : 4≤ ser) (hd : d≤9) :
    d - 5+M/n < (3-C/n-M/n^2)*ser := by
  have hn0 : 0 < n := by linarith
  have hn2 : 10000≤ n^2 := by nlinarith
  have c : C/n≤(36:ℚ)/100 := by
    calc
      _≤36/n :=div_le_div_of_nonneg_right hC.2 hn0.le
      _≤36/100 :=div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn
  have m : M/n≤(466:ℚ)/100 := by
    calc
      _≤466/n :=div_le_div_of_nonneg_right hM.2 hn0.le
      _≤466/100 :=div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn
  have m2 : M/n^2≤(466:ℚ)/10000 := by
    calc
      _≤466/n^2 :=div_le_div_of_nonneg_right hM.2 (by positivity)
      _≤466/10000 :=div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn2
  have low : (12967:ℚ)/5000≤3-C/n-M/n^2 := by linarith
  have hmul :=mul_le_mul low hT (by norm_num : (0:ℚ)≤4) (by linarith)
  norm_num at hmul
  linarith
theorem zsI :
    (4:ℚ) < ∑ i∈Finset.range 6,((87:ℚ)/100)^i := by
  norm_num [Finset.sum_range_succ]
theorem zpX (ser : ℕ → ℚ) (n s t : ℕ) (hst : s≤ t) (ht : t≤ n)
    (hT : ∀ i≤ n,0≤ ser i)
    (hrec : ∀ i < n,ser (i+1)=1+((i+1 : ℕ) : ℚ)/n*ser i) :
    ser t≤ ser s+(t - s : ℕ) := by
  have step (i : ℕ) (hi : i < n) : ser (i+1)≤ ser i+1 := by
    rw [hrec i hi]
    have hc : ((i+1 : ℕ) : ℚ)≤(n:ℚ) := by exact_mod_cast (by omega : i+1≤ n)
    have hn : (0:ℚ) < n := by exact_mod_cast (by omega : 0 < n)
    have hh : ((i+1 : ℕ) : ℚ)/n≤1 :=(div_le_one hn).2 hc
    have hh' :=mul_le_mul_of_nonneg_right hh (hT i (by omega))
    linarith
  induction t,hst using Nat.le_induction with
  | base=> simp
  | succ j hj ih=>
      have hprev :=ih (by omega)
      have hstep :=step j (by omega)
      have he : j+1-s=(j-s)+1 := by omega
      rw [he]
      push_cast
      linarith
end zdT
namespace zac
open scoped Polynomial BigOperators
open Polynomial zaX
theorem zsS (n d : ℕ) (hn : 100≤ n) (hd : d≤9) :
    4≤ ser n (n-d) := by
  have N : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have D : (d:ℚ)≤9 := by exact_mod_cast hd
  have N100 : (100:ℚ)≤ n := by exact_mod_cast hn
  have H (j : ℕ) (hj : j≤5) : ((87:ℚ)/100)^j≤ zbj n (n-d) j := by
    induction j with
    | zero=> simp
    | succ j ih=>
      have hNext : (n:ℚ)*zbj n (n-d) (j+1)=(((n-d:ℕ):ℚ)-j)*zbj n (n-d) j :=
        zhg n (n-d) j (by omega) (by omega)
      have hs : (((n-d:ℕ):ℚ)-j)/(n:ℚ)≥(87:ℚ)/100 := by
        apply (le_div_iff₀ N).mpr
        rw [Nat.cast_sub (by omega : d≤ n)]
        have J : (j:ℚ)≤4 := by exact_mod_cast (by omega : j≤4)
        linarith
      have E : zbj n (n-d) (j+1)=(((n-d:ℕ):ℚ)-j)/(n:ℚ)*zbj n (n-d) j := by
        field_simp [N.ne']
        linarith
      rw [pow_succ,E]
      exact mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num) |>.trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hs (zcX n (n-d) j))
  have C : ∑ i∈Finset.range 6,((87:ℚ)/100)^i≤
      ∑ i∈Finset.range 6,zbj n (n-d) i :=
    Finset.sum_le_sum (fun i hi=> H i (by have :=Finset.mem_range.mp hi;omega))
  have C' : (∑ i∈Finset.range 6,zbj n (n-d) i)≤ ser n (n-d) := by
    unfold ser
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun i _ _=> zcX n (n-d) i)
  exact zdT.zsI.le.trans (C.trans C')
noncomputable def bump (n d : ℕ) : ℚ[X] :=
  1+C (((d:ℚ)-1)/(n:ℚ))*X+C (5/(n:ℚ))*X^2
theorem zpU (n d : ℕ) (hn : 0 < n) :
    zay n d= ∑ j∈Finset.range (d+1),C ((d.choose j:ℚ)*(n:ℚ)⁻¹^j)*X^j := by
  ext k
  rw [zcg n d k hn,Polynomial.finsetSum_coeff]
  by_cases h : k≤ d
  · rw [Finset.sum_eq_single k]
    · simp only [coeff_C_mul_X_pow,if_true]
    · intro j _ he
      simp only [coeff_C_mul_X_pow,if_neg he,if_neg he.symm]
    · intro he; exact (he (Finset.mem_range.mpr (by omega))).elim
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h),Nat.cast_zero,zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have h' : k≠j := by have :=Finset.mem_range.mp hj;omega
    simp only [coeff_C_mul_X_pow,if_neg h',if_neg h'.symm]
theorem zet (b : ℕ) (c : ℚ) (P : ℚ[X]) : lam b (C c*P)=c*lam b P := by
 unfold lam
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw [coeff_C_mul]
 ring
theorem zrY {J : Type*} (b : ℕ) (S : Finset J) (P : J → ℚ[X]) :
    lam b (∑ j∈S,P j)= ∑ j∈S,lam b (P j) := by
  classical
  induction S using Finset.induction_on with
  | empty=> simp [lam]
  | insert j S hj ih=> simp [Finset.sum_insert,hj,znh,ih]
theorem zoU (n s d : ℕ) (hn : 0 < n) (hsize : s+d≤ n+1) :
    lam n (zay n (s+d))=
      ∑ j∈Finset.range (d+1),((d.choose j:ℚ)*(n:ℚ)⁻¹^j)*lm n s j := by
  have H : zay n (s+d)=zay n d*zay n s := by unfold zay;rw [pow_add,mul_comm]
  rw [H,zpU n d hn,Finset.sum_mul,zrY]
  apply Finset.sum_congr rfl
  intro j hj
  have J :=Finset.mem_range.mp hj
  rw [mul_assoc,zet,zda n s j n hn (by omega)]
theorem zsN (n s d : ℕ) (hn : 0 < n) (hs : s+2≤ n+1) :
    lam n (bump n d*zay n s)=
      lm n s 0+((d:ℚ)-1)/n*lm n s 1+(5/(n:ℚ))*lm n s 2 := by
  have H0 : lam n (zay n s)=lm n s 0 := by
    simpa only [pow_zero,one_mul] using zda n s 0 n hn (by omega)
  have H1 : lam n (X*zay n s)=lm n s 1 := by
    simpa only [pow_one] using zda n s 1 n hn (by omega)
  unfold bump
  rw [add_mul,add_mul,znh,znh,mul_assoc,mul_assoc,zet,zet,
    one_mul,H0,H1,zda n s 2 n hn hs]
end zac
namespace zac
open scoped Polynomial BigOperators
open Polynomial zaX
theorem zqr {R : Type*} [AddCommMonoid R] (F : ℕ → R) (d : ℕ) (hd : 2≤ d) :
    ∑ j∈Finset.range (d+1),F j=
      F 0+F 1+F 2+ ∑ k∈Finset.range (d-2),F (k+3) := by
  rw [show d+1=(d-2)+1+1+1 by omega,Finset.sum_range_succ',Finset.sum_range_succ',Finset.sum_range_succ']
  ac_rfl
def zeS (d : ℕ) : ℕ := ∑ j∈Finset.range (d-2),d.choose (j+3)
theorem zoO (d : ℕ) (hd : d≤9) : zeS d≤466 := by
 interval_cases d <;> decide
theorem zpf (d : ℕ) (hd : d≤9) : d.choose 2≤36 := by
 interval_cases d <;> decide
theorem zhz (n s d : ℕ) (hn : 0 < n) (hd : 2≤ d) (hsn : s+d=n) :
    lam n (zay n n) - lam n (bump n d*zay n s)≤
      - (4/(n:ℚ) - (d.choose 2:ℚ)/(n:ℚ)^2 - (zeS d:ℚ)/(n:ℚ)^3)*ser n s+
        (zeS d:ℚ)/(n:ℚ)^2 := by
  let v : ℚ :=n
  have hv : 0 < v := by dsimp [v]; exact_mod_cast hn
  let x :=v⁻¹
  let R :=ser n s
  let C : ℚ :=d.choose 2
  let M : ℚ :=zeS d
  let F (j : ℕ) :=((d.choose j:ℚ)*x^j)*lm n s j
  have sumF : lam n (zay n n)=F 0+F 1+F 2+ ∑ j∈Finset.range (d-2),F (j+3) := by
    rw [← hsn,zoU _ s d (by omega) (by omega)]
    rw [show s+d=n by omega]
    exact zqr F d hd
  have zF : F 0=lm n s 0 := by simp [F]
  have oF : F 1=(d:ℚ)*x*lm n s 1 := by simp [F,Nat.choose_one_right]
  have tF : F 2=C*x^2*R := by simp [F,C,R,lm_two n s hn]
  have tail : (∑ j∈Finset.range (d-2),F (j+3))≤ M*(R+n)/v^3 := by
    have comp (j : ℕ) (hj : j∈Finset.range (d-2)) :
        F (j+3)≤(d.choose (j+3):ℚ)*((R+n)/v^3) := by
      have hJ :=Finset.mem_range.mp hj
      have hh :=zsw n s (j+3) hn (by omega) (by omega) (by omega)
      have hh' :=mul_le_mul_of_nonneg_left hh
        (show 0≤(d.choose (j+3):ℚ)*x^(j+3) by positivity)
      have e : x^(j+3)*v^j=1/v^3 := by
        dsimp [x]
        rw [pow_add,inv_pow,inv_pow,div_eq_mul_inv]
        field_simp [hv.ne']
      unfold F
      calc
        _≤((d.choose (j+3):ℚ)*x^(j+3))*((n:ℚ)^(j+3-3)*(ser n s+n)) :=hh'
        _=_ := by
          change ((d.choose (j+3):ℚ)*x^(j+3))*(v^(j+3-3)*(R+n))=_
          rw [show j+3-3=j by omega,← mul_assoc,mul_assoc (d.choose (j+3):ℚ),e]
          ring
    have hh :=Finset.sum_le_sum comp
    rw [mul_div_assoc]
    change _≤ M*((R+n)/v^3)
    unfold M zeS
    rw [Nat.cast_sum,Finset.sum_mul]
    exact hh
  have oBound : x*lm n s 1≤ x*R :=
    mul_le_mul_of_nonneg_left (zrJ n s hn) (by positivity)
  rw [sumF,zF,oF,tF,zsN n s d hn (by omega),lm_two n s hn]
  change lm n s 0+(d:ℚ)*x*lm n s 1+C*x^2*R+
      (∑ j∈Finset.range (d-2),F (j+3)) -
      (lm n s 0+((d:ℚ)-1)/v*lm n s 1+(5/v)*R)≤_
  have dif : (d:ℚ)*x*lm n s 1 - ((d:ℚ)-1)/v*lm n s 1=x*lm n s 1 := by
    dsimp [x];ring
  have e : x*R+C*x^2*R - 5/v*R+M*(R+n)/v^3=
      -(4/(n:ℚ)-(d.choose 2:ℚ)/(n:ℚ)^2-(zeS d:ℚ)/(n:ℚ)^3)*ser n s+
        (zeS d:ℚ)/(n:ℚ)^2 := by
    dsimp [x,C,M,R,v]
    field_simp [show (n:ℚ)≠0 from hv.ne']
    ring
  rw [← e]
  linarith
theorem zjG (n d : ℕ) (hn : 100≤ n) (hd : 2≤ d) (hd9 : d≤9) :
    1 - 4/(n:ℚ) < lam n (bump n d*zay n (n-d)) := by
  let v : ℚ :=n
  let s :=n-d
  let R :=ser n s
  let C : ℚ :=d.choose 2
  let M : ℚ :=zeS d
  have hv : 0 < v := by dsimp [v]; exact_mod_cast (by omega : 0 < n)
  have cv : 0≤ C∧C≤36 :=⟨by positivity, by dsimp [C]; exact_mod_cast zpf d hd9⟩
  have mv : 0≤ M∧M≤466 :=⟨by positivity, by dsimp [M]; exact_mod_cast zoO d hd9⟩
  have hv100 : 100≤ v := by dsimp [v]; exact_mod_cast hn
  have hD : (d:ℚ)≤9 := by exact_mod_cast hd9
  have hR : 4≤ R :=zsS n d hn hd9
  have mrg :=zdT.zoS v C M R d hv100 cv mv hR hD
  have g : ((d:ℚ)-5)/v+M/v^2 < (3/v-C/v^2-M/v^3)*R := by
    have hl : ((d:ℚ)-5)/v+M/v^2=((d:ℚ)-5+M/v)/v := by field_simp [hv.ne'] <;> ring
    have hr : (3/v-C/v^2-M/v^3)*R=((3-C/v-M/v^2)*R)/v := by field_simp [hv.ne'] <;> ring
    rw [hl,hr]
    exact div_lt_div_of_pos_right mrg hv
  have base : 1-1/v-(R+((d:ℚ)-2))/v≤ lam n (zay n n) := by
    rw [zgl n (by omega)]
    change 1-1/v-(R+((d:ℚ)-2))/v≤1-v⁻¹-(v-1)/v^2*ser n (n-2)
    have bT : ser n (n-2)≤ R+((d:ℚ)-2) := by
      have H :=zdT.zpX (ser n) n s (n-2) (by dsimp [s];omega) (by omega)
        (fun i _=> Finset.sum_nonneg (fun j _=> zcX n i j))
        (fun i _=> zmb n i (by omega))
      have hEq : n-2-s=d-2 := by dsimp [s];omega
      rw [hEq,Nat.cast_sub hd] at H
      exact H
    have Tpos : 0≤ ser n (n-2) :=Finset.sum_nonneg (fun j _=> zcX n (n-2) j)
    have hc : (v-1)/v^2≤1/v := by
      apply (div_le_iff₀ (by positivity : 0 < v^2)).2
      field_simp [hv.ne']
      linarith
    have hh :=(mul_le_mul_of_nonneg_right hc Tpos).trans
      (mul_le_mul_of_nonneg_left bT (show 0≤1/v by positivity))
    rw [one_div] at hh ⊢
    have e : (R+((d:ℚ)-2))/v=v⁻¹*(R+((d:ℚ)-2)) := by ring
    rw [e]
    linarith
  have dd :=zhz n s d (by omega) hd (by dsimp [s];omega)
  change _≤ -(4/v-C/v^2-M/v^3)*R+M/v^2 at dd
  change 1-4/v < _
  have gt : 1-4/v < (1-1/v-(R+((d:ℚ)-2))/v)+
      (4/v-C/v^2-M/v^3)*R-M/v^2 := by
    have eq : (1-1/v-(R+((d:ℚ)-2))/v)+(4/v-C/v^2-M/v^3)*R-M/v^2=
      1-4/v+((3/v-C/v^2-M/v^3)*R-((d:ℚ)-5)/v-M/v^2) := by ring
    rw [eq]
    linarith
  linarith
end zac
namespace zac
open scoped Polynomial BigOperators
open Polynomial
noncomputable def Q3 (n : ℚ) : ℚ[X] :=(1:ℚ[X])*(C n)^3+(3:ℚ[X])*(C n)^2*X^1+(-3:ℚ[X])*(C n)^2+(3:ℚ[X])*(C n)^1*X^2+(-9:ℚ[X])*(C n)^1*X^1+(3:ℚ[X])*(C n)^1+(1:ℚ[X])*X^3+(-6:ℚ[X])*X^2+(9:ℚ[X])*X^1
noncomputable def M3 (n : ℚ) : ℚ[X] :=(1:ℚ[X])*(C n)^2+(2:ℚ[X])*(C n)^1*X^1+(-3:ℚ[X])*(C n)^1+(1:ℚ[X])*X^2+(-4:ℚ[X])*X^1+(3:ℚ[X])
noncomputable def Q5 (n : ℚ) : ℚ[X] :=(1:ℚ[X])*(C n)^5+(5:ℚ[X])*(C n)^4*X^1+(-5:ℚ[X])*(C n)^4+(10:ℚ[X])*(C n)^3*X^2+(-25:ℚ[X])*(C n)^3*X^1+(10:ℚ[X])*(C n)^3+(10:ℚ[X])*(C n)^2*X^3+(-45:ℚ[X])*(C n)^2*X^2+(50:ℚ[X])*(C n)^2*X^1+(-10:ℚ[X])*(C n)^2+(5:ℚ[X])*(C n)^1*X^4+(-35:ℚ[X])*(C n)^1*X^3+(75:ℚ[X])*(C n)^1*X^2+(-50:ℚ[X])*(C n)^1*X^1+(5:ℚ[X])*(C n)^1+(1:ℚ[X])*X^5+(-10:ℚ[X])*X^4+(35:ℚ[X])*X^3+(-50:ℚ[X])*X^2+(25:ℚ[X])*X^1
noncomputable def M5 (n : ℚ) : ℚ[X] :=(1:ℚ[X])*(C n)^4+(4:ℚ[X])*(C n)^3*X^1+(-5:ℚ[X])*(C n)^3+(6:ℚ[X])*(C n)^2*X^2+(-18:ℚ[X])*(C n)^2*X^1+(10:ℚ[X])*(C n)^2+(4:ℚ[X])*(C n)^1*X^3+(-21:ℚ[X])*(C n)^1*X^2+(30:ℚ[X])*(C n)^1*X^1+(-10:ℚ[X])*(C n)^1+(1:ℚ[X])*X^4+(-8:ℚ[X])*X^3+(21:ℚ[X])*X^2+(-20:ℚ[X])*X^1+(5:ℚ[X])
noncomputable def D (n : ℚ) : ℚ[X] :=C (n-1)+X
noncomputable def Q (L : ℕ) (n : ℚ) : ℚ[X] :=if L=3 then Q3 n else Q5 n
noncomputable def M (L : ℕ) (n : ℚ) : ℚ[X] :=if L=3 then M3 n else M5 n
noncomputable def W0 (L R : ℕ) (n : ℚ) : ℚ[X] :=
  Q L n*(Q R n - D n^R)+C (R:ℚ)*X*M L n*D n^(R-1)
noncomputable def Wpos (L R : ℕ) (n l : ℚ) : ℚ[X] :=
  (D n*Q L n-C l*X*M L n)*(Q R n - D n^R)+C (R:ℚ)*X*M L n*D n^R
private def zed (u r : ℚ) : ℚ :=(1:ℚ)*r^3+(15:ℚ)*r^2+(75:ℚ)*r^1+(126:ℚ)
private def zfa (u r : ℚ) : ℚ :=(6:ℚ)*r^2+(54:ℚ)*r^1+(126:ℚ)
private def zeX (u r : ℚ) : ℚ :=(6:ℚ)*r^2+(51:ℚ)*r^1+(108:ℚ)
private def zlx (u r : ℚ) : ℚ :=(12:ℚ)*r^1+(46:ℚ)
private def zlc (u r : ℚ) : ℚ :=(6:ℚ)
set_option maxHeartbeats 3000000 in
private theorem zeg (u r : ℚ) :
    W0 3 3 (6+r)=C (zed u r)*X^0+C (zfa u r)*X^1+C (zeX u r)*X^2+C (zlx u r)*X^3+C (zlc u r)*X^4 := by
  norm_num [W0,Wpos,Q,M,Q3,Q5,M3,M5,D,
    zed,zfa,zeX,zlx,zlc]
  all_goals simp only [map_add,map_sub,map_mul,map_pow,Polynomial.C_ofNat,map_neg,map_one,map_zero]
  all_goals ring
private theorem zfI (u r : ℚ) :
    (W0 3 3 (6+r)).coeff 0=zed u r := by
  rw [zeg u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zhQ (u r : ℚ) :
    (W0 3 3 (6+r)).coeff 1=zfa u r := by
  rw [zeg u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zhD (u r : ℚ) :
    (W0 3 3 (6+r)).coeff 2=zeX u r := by
  rw [zeg u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zre (u r : ℚ) :
    (W0 3 3 (6+r)).coeff 3=zlx u r := by
  rw [zeg u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqB (u r : ℚ) :
    (W0 3 3 (6+r)).coeff 4=zlc u r := by
  rw [zeg u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
theorem zsz (u r : ℚ) (hu : 0≤ u) (hr : 0≤ r) :
    NN (W0 3 3 (6+r)) := by
  intro i
  by_cases hi : i≤4
  · interval_cases i
    · rw [zfI u r];unfold zed;positivity
    · rw [zhQ u r];unfold zfa;positivity
    · rw [zhD u r];unfold zeX;positivity
    · rw [zre u r];unfold zlx;positivity
    · rw [zqB u r];unfold zlc;positivity
  · rw [zeg u r]
    have h0 (j : ℕ) (hj : j≤4) : ¬ i=j := by omega
    have h1 (j : ℕ) (hj : j≤4) : ¬ j=i := by omega
    simp [coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_X,h0,h1]
theorem zpj (u r : ℚ) (hu : 0≤ u) (hr : 0≤ r) :
    (5:ℚ)*(W0 3 3 (6+r)).coeff 0≤(6+r)*(W0 3 3 (6+r)).coeff 1 := by
  rw [zfI u r,zhQ u r]
  apply sub_nonneg.mp
  have e : (6+r)*zfa u r - (5:ℚ)*zed u r=(1:ℚ)*r^3+(15:ℚ)*r^2+(75:ℚ)*r^1+(126:ℚ) := by
    unfold zfa zed
    ring
  rw [e]
  positivity
theorem zps (u r : ℚ) (hu : 0≤ u) (hr : 0≤ r) :
    (5:ℚ)*(W0 3 3 (6+r)).coeff 0≤(6+r)*(W0 3 3 (6+r)).coeff 2 := by
  rw [zfI u r,zhD u r]
  apply sub_nonneg.mp
  have e : (6+r)*zeX u r - (5:ℚ)*zed u r=(1:ℚ)*r^3+(12:ℚ)*r^2+(39:ℚ)*r^1+(18:ℚ) := by
    unfold zeX zed
    ring
  rw [e]
  positivity
private def zdJ (u r : ℚ) : ℚ :=(1:ℚ)*u^4+(4:ℚ)*u^3*r^1+(24:ℚ)*u^3+(6:ℚ)*u^2*r^2+(72:ℚ)*u^2*r^1+(216:ℚ)*u^2+(4:ℚ)*u^1*r^3+(72:ℚ)*u^1*r^2+(432:ℚ)*u^1*r^1+(865:ℚ)*u^1+(1:ℚ)*r^4+(24:ℚ)*r^3+(216:ℚ)*r^2+(865:ℚ)*r^1+(1302:ℚ)
private def zgD (u r : ℚ) : ℚ :=(6:ℚ)*u^3+(19:ℚ)*u^2*r^1+(108:ℚ)*u^2+(20:ℚ)*u^1*r^2+(227:ℚ)*u^1*r^1+(648:ℚ)*u^1+(7:ℚ)*r^3+(119:ℚ)*r^2+(679:ℚ)*r^1+(1302:ℚ)
private def zeR (u r : ℚ) : ℚ :=(3:ℚ)*u^4+(9:ℚ)*u^3*r^1+(57:ℚ)*u^3+(9:ℚ)*u^2*r^2+(123:ℚ)*u^2*r^1+(409:ℚ)*u^2+(3:ℚ)*u^1*r^3+(75:ℚ)*u^1*r^2+(562:ℚ)*u^1*r^1+(1320:ℚ)*u^1+(9:ℚ)*r^3+(153:ℚ)*r^2+(865:ℚ)*r^1+(1631:ℚ)
private def zlu (u r : ℚ) : ℚ :=(9:ℚ)*u^3+(18:ℚ)*u^2*r^1+(120:ℚ)*u^2+(9:ℚ)*u^1*r^2+(147:ℚ)*u^1*r^1+(528:ℚ)*u^1+(27:ℚ)*r^2+(286:ℚ)*r^1+(755:ℚ)
private def zlF (u r : ℚ) : ℚ :=(9:ℚ)*u^2+(9:ℚ)*u^1*r^1+(72:ℚ)*u^1+(27:ℚ)*r^1+(139:ℚ)
private def zln (u r : ℚ) : ℚ :=(3:ℚ)*u^1+(9:ℚ)
set_option maxHeartbeats 3000000 in
private theorem zdB (u r : ℚ) :
    Wpos 3 3 (7+u+r) (1+u)=C (zdJ u r)*X^0+C (zgD u r)*X^1+C (zeR u r)*X^2+C (zlu u r)*X^3+C (zlF u r)*X^4+C (zln u r)*X^5 := by
  norm_num [W0,Wpos,Q,M,Q3,Q5,M3,M5,D,
    zdJ,zgD,zeR,zlu,zlF,zln]
  all_goals simp only [map_add,map_sub,map_mul,map_pow,Polynomial.C_ofNat,map_neg,map_one,map_zero]
  all_goals ring
private theorem zfJ (u r : ℚ) :
    (Wpos 3 3 (7+u+r) (1+u)).coeff 0=zdJ u r := by
  rw [zdB u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zmo (u r : ℚ) :
    (Wpos 3 3 (7+u+r) (1+u)).coeff 1=zgD u r := by
  rw [zdB u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zhw (u r : ℚ) :
    (Wpos 3 3 (7+u+r) (1+u)).coeff 2=zeR u r := by
  rw [zdB u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zpM (u r : ℚ) :
    (Wpos 3 3 (7+u+r) (1+u)).coeff 3=zlu u r := by
  rw [zdB u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqk (u r : ℚ) :
    (Wpos 3 3 (7+u+r) (1+u)).coeff 4=zlF u r := by
  rw [zdB u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqx (u r : ℚ) :
    (Wpos 3 3 (7+u+r) (1+u)).coeff 5=zln u r := by
  rw [zdB u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
theorem zsu (u r : ℚ) (hu : 0≤ u) (hr : 0≤ r) :
    NN (Wpos 3 3 (7+u+r) (1+u)) := by
  intro i
  by_cases hi : i≤5
  · interval_cases i
    · rw [zfJ u r];unfold zdJ;positivity
    · rw [zmo u r];unfold zgD;positivity
    · rw [zhw u r];unfold zeR;positivity
    · rw [zpM u r];unfold zlu;positivity
    · rw [zqk u r];unfold zlF;positivity
    · rw [zqx u r];unfold zln;positivity
  · rw [zdB u r]
    have h0 (j : ℕ) (hj : j≤5) : ¬ i=j := by omega
    have h1 (j : ℕ) (hj : j≤5) : ¬ j=i := by omega
    simp [coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_X,h0,h1]
theorem zpA (u r : ℚ) (hu : 0≤ u) (hr : 0≤ r) :
    (6:ℚ)*(Wpos 3 3 (7+u+r) (1+u)).coeff 0≤(7+u+r)*(Wpos 3 3 (7+u+r) (1+u)).coeff 1 := by
  rw [zfJ u r,zmo u r]
  apply sub_nonneg.mp
  have e : (7+u+r)*zgD u r - (6:ℚ)*zdJ u r=(1:ℚ)*u^3*r^1+(6:ℚ)*u^3+(3:ℚ)*u^2*r^2+(36:ℚ)*u^2*r^1+(108:ℚ)*u^2+(3:ℚ)*u^1*r^3+(54:ℚ)*u^1*r^2+(324:ℚ)*u^1*r^1+(648:ℚ)*u^1+(1:ℚ)*r^4+(24:ℚ)*r^3+(216:ℚ)*r^2+(865:ℚ)*r^1+(1302:ℚ) := by
    unfold zgD zdJ
    ring
  rw [e]
  positivity
theorem zpg (u r : ℚ) (hu : 0≤ u) (hr : 0≤ r) :
    (5:ℚ)*(Wpos 3 3 (7+u+r) (1+u)).coeff 0≤(7+u+r)*(Wpos 3 3 (7+u+r) (1+u)).coeff 2 := by
  rw [zfJ u r,zhw u r]
  apply sub_nonneg.mp
  have e : (7+u+r)*zeR u r - (5:ℚ)*zdJ u r=(3:ℚ)*u^5+(12:ℚ)*u^4*r^1+(73:ℚ)*u^4+(18:ℚ)*u^3*r^2+(223:ℚ)*u^3*r^1+(688:ℚ)*u^3+(12:ℚ)*u^2*r^3+(231:ℚ)*u^2*r^2+(1472:ℚ)*u^2*r^1+(3103:ℚ)*u^2+(3:ℚ)*u^1*r^4+(85:ℚ)*u^1*r^3+(880:ℚ)*u^1*r^2+(3959:ℚ)*u^1*r^1+(6546:ℚ)*u^1+(4:ℚ)*r^4+(96:ℚ)*r^3+(856:ℚ)*r^2+(3361:ℚ)*r^1+(4907:ℚ) := by
    unfold zeR zdJ
    ring
  rw [e]
  positivity
private def zgy (u r : ℚ) : ℚ :=(1:ℚ)*r^3+(21:ℚ)*r^2+(147:ℚ)*r^1+(344:ℚ)
private def zla (u r : ℚ) : ℚ :=(8:ℚ)*r^2+(104:ℚ)*r^1+(344:ℚ)
private def zgC (u r : ℚ) : ℚ :=(15:ℚ)*r^4+(385:ℚ)*r^3+(3705:ℚ)*r^2+(15843:ℚ)*r^1+(25398:ℚ)
private def zkX (u r : ℚ) : ℚ :=(60:ℚ)*r^3+(1140:ℚ)*r^2+(7230:ℚ)*r^1+(15296:ℚ)
private def zlo (u r : ℚ) : ℚ :=(90:ℚ)*r^2+(1125:ℚ)*r^1+(3525:ℚ)
private def zkW (u r : ℚ) : ℚ :=(60:ℚ)*r^1+(370:ℚ)
private def zlB (u r : ℚ) : ℚ :=(15:ℚ)
set_option maxHeartbeats 3000000 in
private theorem zcY (u r : ℚ) :
    W0 3 5 (8+r)=C (zgy u r)*X^0+C (zla u r)*X^1+C (zgC u r)*X^2+C (zkX u r)*X^3+C (zlo u r)*X^4+C (zkW u r)*X^5+C (zlB u r)*X^6 := by
  norm_num [W0,Wpos,Q,M,Q3,Q5,M3,M5,D,
    zgy,zla,zgC,zkX,zlo,zkW,zlB]
  all_goals simp only [map_add,map_sub,map_mul,map_pow,Polynomial.C_ofNat,map_neg,map_one,map_zero]
  all_goals ring
private theorem zmq (u r : ℚ) :
    (W0 3 5 (8+r)).coeff 0=zgy u r := by
  rw [zcY u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqK (u r : ℚ) :
    (W0 3 5 (8+r)).coeff 1=zla u r := by
  rw [zcY u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zmd (u r : ℚ) :
    (W0 3 5 (8+r)).coeff 2=zgC u r := by
  rw [zcY u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqh (u r : ℚ) :
    (W0 3 5 (8+r)).coeff 3=zkX u r := by
  rw [zcY u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqQ (u r : ℚ) :
    (W0 3 5 (8+r)).coeff 4=zlo u r := by
  rw [zcY u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqL (u r : ℚ) :
    (W0 3 5 (8+r)).coeff 5=zkW u r := by
  rw [zcY u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqE (u r : ℚ) :
    (W0 3 5 (8+r)).coeff 6=zlB u r := by
  rw [zcY u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
theorem zsy (u r : ℚ) (hu : 0≤ u) (hr : 0≤ r) :
    NN (W0 3 5 (8+r)) := by
  intro i
  by_cases hi : i≤6
  · interval_cases i
    · rw [zmq u r];unfold zgy;positivity
    · rw [zqK u r];unfold zla;positivity
    · rw [zmd u r];unfold zgC;positivity
    · rw [zqh u r];unfold zkX;positivity
    · rw [zqQ u r];unfold zlo;positivity
    · rw [zqL u r];unfold zkW;positivity
    · rw [zqE u r];unfold zlB;positivity
  · rw [zcY u r]
    have h0 (j : ℕ) (hj : j≤6) : ¬ i=j := by omega
    have h1 (j : ℕ) (hj : j≤6) : ¬ j=i := by omega
    simp [coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_X,h0,h1]
theorem znU (u r : ℚ) (hu : 0≤ u) (hr : 0≤ r) :
    (W0 3 5 (8+r)).coeff 0≤(W0 3 5 (8+r)).coeff 2 := by
  rw [zmq u r,zmd u r]
  apply sub_nonneg.mp
  have e : zgC u r - zgy u r=(15:ℚ)*r^4+(384:ℚ)*r^3+(3684:ℚ)*r^2+(15696:ℚ)*r^1+(25054:ℚ) := by
    unfold zgC zgy
    ring
  rw [e]
  positivity
private def zgu (u r : ℚ) : ℚ :=(1:ℚ)*u^4+(4:ℚ)*u^3*r^1+(32:ℚ)*u^3+(6:ℚ)*u^2*r^2+(96:ℚ)*u^2*r^1+(384:ℚ)*u^2+(4:ℚ)*u^1*r^3+(96:ℚ)*u^1*r^2+(768:ℚ)*u^1*r^1+(2049:ℚ)*u^1+(1:ℚ)*r^4+(32:ℚ)*r^3+(384:ℚ)*r^2+(2049:ℚ)*r^1+(4104:ℚ)
private def zlt (u r : ℚ) : ℚ :=(8:ℚ)*u^3+(25:ℚ)*u^2*r^1+(192:ℚ)*u^2+(26:ℚ)*u^1*r^2+(399:ℚ)*u^1*r^1+(1536:ℚ)*u^1+(9:ℚ)*r^3+(207:ℚ)*r^2+(1593:ℚ)*r^1+(4104:ℚ)
private def zgv (u r : ℚ) : ℚ :=(5:ℚ)*u^6+(25:ℚ)*u^5*r^1+(210:ℚ)*u^5+(50:ℚ)*u^4*r^2+(860:ℚ)*u^4*r^1+(3650:ℚ)*u^4+(50:ℚ)*u^3*r^3+(1340:ℚ)*u^3*r^2+(11705:ℚ)*u^3*r^1+(33510:ℚ)*u^3+(25:ℚ)*u^2*r^4+(960:ℚ)*u^2*r^3+(13215:ℚ)*u^2*r^2+(78425:ℚ)*u^2*r^1+(170749:ℚ)*u^2+(5:ℚ)*u^1*r^5+(290:ℚ)*u^1*r^4+(5915:ℚ)*u^1*r^3+(56320:ℚ)*u^1*r^2+(256930:ℚ)*u^1*r^1+(455439:ℚ)*u^1+(20:ℚ)*r^5+(755:ℚ)*r^4+(11405:ℚ)*r^3+(86181:ℚ)*r^2+(325778:ℚ)*r^1+(492885:ℚ)
private def zlp (u r : ℚ) : ℚ :=(25:ℚ)*u^5+(100:ℚ)*u^4*r^1+(850:ℚ)*u^4+(150:ℚ)*u^3*r^2+(2650:ℚ)*u^3*r^1+(11455:ℚ)*u^3+(100:ℚ)*u^2*r^3+(2850:ℚ)*u^2*r^2+(25905:ℚ)*u^2*r^1+(76175:ℚ)*u^2+(25:ℚ)*u^1*r^4+(1150:ℚ)*u^1*r^3+(17445:ℚ)*u^1*r^2+(109835:ℚ)*u^1*r^1+(248528:ℚ)*u^1+(100:ℚ)*r^4+(2995:ℚ)*r^3+(33660:ℚ)*r^2+(168229:ℚ)*r^1+(315453:ℚ)
private def zls (u r : ℚ) : ℚ :=(50:ℚ)*u^4+(150:ℚ)*u^3*r^1+(1310:ℚ)*u^3+(150:ℚ)*u^2*r^2+(2820:ℚ)*u^2*r^1+(12695:ℚ)*u^2+(50:ℚ)*u^1*r^3+(1710:ℚ)*u^1*r^2+(17150:ℚ)*u^1*r^1+(53555:ℚ)*u^1+(200:ℚ)*r^3+(4455:ℚ)*r^2+(33110:ℚ)*r^1+(82091:ℚ)
private def zlr (u r : ℚ) : ℚ :=(50:ℚ)*u^3+(100:ℚ)*u^2*r^1+(930:ℚ)*u^2+(50:ℚ)*u^1*r^2+(1130:ℚ)*u^1*r^1+(5620:ℚ)*u^1+(200:ℚ)*r^2+(2945:ℚ)*r^1+(10855:ℚ)
private def zlg (u r : ℚ) : ℚ :=(25:ℚ)*u^2+(25:ℚ)*u^1*r^1+(280:ℚ)*u^1+(100:ℚ)*r^1+(730:ℚ)
private def zkU (u r : ℚ) : ℚ :=(5:ℚ)*u^1+(20:ℚ)
set_option maxHeartbeats 3000000 in
private theorem zcH (u r : ℚ) :
    Wpos 3 5 (9+u+r) (1+u)=C (zgu u r)*X^0+C (zlt u r)*X^1+C (zgv u r)*X^2+C (zlp u r)*X^3+C (zls u r)*X^4+C (zlr u r)*X^5+C (zlg u r)*X^6+C (zkU u r)*X^7 := by
  norm_num [W0,Wpos,Q,M,Q3,Q5,M3,M5,D,
    zgu,zlt,zgv,zlp,zls,zlr,zlg,zkU]
  all_goals simp only [map_add,map_sub,map_mul,map_pow,Polynomial.C_ofNat,map_neg,map_one,map_zero]
  all_goals ring
private theorem zmi (u r : ℚ) :
    (Wpos 3 5 (9+u+r) (1+u)).coeff 0=zgu u r := by
  rw [zcH u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqZ (u r : ℚ) :
    (Wpos 3 5 (9+u+r) (1+u)).coeff 1=zlt u r := by
  rw [zcH u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zmm (u r : ℚ) :
    (Wpos 3 5 (9+u+r) (1+u)).coeff 2=zgv u r := by
  rw [zcH u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqH (u r : ℚ) :
    (Wpos 3 5 (9+u+r) (1+u)).coeff 3=zlp u r := by
  rw [zcH u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zpV (u r : ℚ) :
    (Wpos 3 5 (9+u+r) (1+u)).coeff 4=zls u r := by
  rw [zcH u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zrh (u r : ℚ) :
    (Wpos 3 5 (9+u+r) (1+u)).coeff 5=zlr u r := by
  rw [zcH u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zpS (u r : ℚ) :
    (Wpos 3 5 (9+u+r) (1+u)).coeff 6=zlg u r := by
  rw [zcH u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqz (u r : ℚ) :
    (Wpos 3 5 (9+u+r) (1+u)).coeff 7=zkU u r := by
  rw [zcH u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
theorem zsx (u r : ℚ) (hu : 0≤ u) (hr : 0≤ r) :
    NN (Wpos 3 5 (9+u+r) (1+u)) := by
  intro i
  by_cases hi : i≤7
  · interval_cases i
    · rw [zmi u r];unfold zgu;positivity
    · rw [zqZ u r];unfold zlt;positivity
    · rw [zmm u r];unfold zgv;positivity
    · rw [zqH u r];unfold zlp;positivity
    · rw [zpV u r];unfold zls;positivity
    · rw [zrh u r];unfold zlr;positivity
    · rw [zpS u r];unfold zlg;positivity
    · rw [zqz u r];unfold zkU;positivity
  · rw [zcH u r]
    have h0 (j : ℕ) (hj : j≤7) : ¬ i=j := by omega
    have h1 (j : ℕ) (hj : j≤7) : ¬ j=i := by omega
    simp [coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_X,h0,h1]
theorem zoz (u r : ℚ) (hu : 0≤ u) (hr : 0≤ r) :
    (Wpos 3 5 (9+u+r) (1+u)).coeff 0≤(Wpos 3 5 (9+u+r) (1+u)).coeff 2 := by
  rw [zmi u r,zmm u r]
  apply sub_nonneg.mp
  have e : zgv u r - zgu u r=(5:ℚ)*u^6+(25:ℚ)*u^5*r^1+(210:ℚ)*u^5+(50:ℚ)*u^4*r^2+(860:ℚ)*u^4*r^1+(3649:ℚ)*u^4+(50:ℚ)*u^3*r^3+(1340:ℚ)*u^3*r^2+(11701:ℚ)*u^3*r^1+(33478:ℚ)*u^3+(25:ℚ)*u^2*r^4+(960:ℚ)*u^2*r^3+(13209:ℚ)*u^2*r^2+(78329:ℚ)*u^2*r^1+(170365:ℚ)*u^2+(5:ℚ)*u^1*r^5+(290:ℚ)*u^1*r^4+(5911:ℚ)*u^1*r^3+(56224:ℚ)*u^1*r^2+(256162:ℚ)*u^1*r^1+(453390:ℚ)*u^1+(20:ℚ)*r^5+(754:ℚ)*r^4+(11373:ℚ)*r^3+(85797:ℚ)*r^2+(323729:ℚ)*r^1+(488781:ℚ) := by
    unfold zgv zgu
    ring
  rw [e]
  positivity
private def zef (u r : ℚ) : ℚ :=(1:ℚ)*r^5+(35:ℚ)*r^4+(490:ℚ)*r^3+(3430:ℚ)*r^2+(12005:ℚ)*r^1+(16808:ℚ)
private def zeY (u r : ℚ) : ℚ :=(8:ℚ)*r^4+(216:ℚ)*r^3+(2192:ℚ)*r^2+(9904:ℚ)*r^1+(16808:ℚ)
private def zfb (u r : ℚ) : ℚ :=(6:ℚ)*r^4+(172:ℚ)*r^3+(1845:ℚ)*r^2+(8769:ℚ)*r^1+(15570:ℚ)
private def zlw (u r : ℚ) : ℚ :=(24:ℚ)*r^3+(466:ℚ)*r^2+(3044:ℚ)*r^1+(6674:ℚ)
private def zli (u r : ℚ) : ℚ :=(36:ℚ)*r^2+(443:ℚ)*r^1+(1380:ℚ)
private def zlh (u r : ℚ) : ℚ :=(24:ℚ)*r^1+(142:ℚ)
private def zle (u r : ℚ) : ℚ :=(6:ℚ)
set_option maxHeartbeats 3000000 in
private theorem zcV (u r : ℚ) :
    W0 5 3 (8+r)=C (zef u r)*X^0+C (zeY u r)*X^1+C (zfb u r)*X^2+C (zlw u r)*X^3+C (zli u r)*X^4+C (zlh u r)*X^5+C (zle u r)*X^6 := by
  norm_num [W0,Wpos,Q,M,Q3,Q5,M3,M5,D,
    zef,zeY,zfb,zlw,zli,zlh,zle]
  all_goals simp only [map_add,map_sub,map_mul,map_pow,Polynomial.C_ofNat,map_neg,map_one,map_zero]
  all_goals ring
private theorem zfF (u r : ℚ) :
    (W0 5 3 (8+r)).coeff 0=zef u r := by
  rw [zcV u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zhE (u r : ℚ) :
    (W0 5 3 (8+r)).coeff 1=zeY u r := by
  rw [zcV u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zhy (u r : ℚ) :
    (W0 5 3 (8+r)).coeff 2=zfb u r := by
  rw [zcV u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqJ (u r : ℚ) :
    (W0 5 3 (8+r)).coeff 3=zlw u r := by
  rw [zcV u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zrd (u r : ℚ) :
    (W0 5 3 (8+r)).coeff 4=zli u r := by
  rw [zcV u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zpP (u r : ℚ) :
    (W0 5 3 (8+r)).coeff 5=zlh u r := by
  rw [zcV u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zql (u r : ℚ) :
    (W0 5 3 (8+r)).coeff 6=zle u r := by
  rw [zcV u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
theorem zsp (u r : ℚ) (hu : 0≤ u) (hr : 0≤ r) :
    NN (W0 5 3 (8+r)) := by
  intro i
  by_cases hi : i≤6
  · interval_cases i
    · rw [zfF u r];unfold zef;positivity
    · rw [zhE u r];unfold zeY;positivity
    · rw [zhy u r];unfold zfb;positivity
    · rw [zqJ u r];unfold zlw;positivity
    · rw [zrd u r];unfold zli;positivity
    · rw [zpP u r];unfold zlh;positivity
    · rw [zql u r];unfold zle;positivity
  · rw [zcV u r]
    have h0 (j : ℕ) (hj : j≤6) : ¬ i=j := by omega
    have h1 (j : ℕ) (hj : j≤6) : ¬ j=i := by omega
    simp [coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_X,h0,h1]
theorem zpu (u r : ℚ) (hu : 0≤ u) (hr : 0≤ r) :
    (7:ℚ)*(W0 5 3 (8+r)).coeff 0≤(8+r)*(W0 5 3 (8+r)).coeff 1 := by
  rw [zfF u r,zhE u r]
  apply sub_nonneg.mp
  have e : (8+r)*zeY u r - (7:ℚ)*zef u r=(1:ℚ)*r^5+(35:ℚ)*r^4+(490:ℚ)*r^3+(3430:ℚ)*r^2+(12005:ℚ)*r^1+(16808:ℚ) := by
    unfold zeY zef
    ring
  rw [e]
  positivity
theorem zpJ (u r : ℚ) (hu : 0≤ u) (hr : 0≤ r) :
    (5:ℚ)*(W0 5 3 (8+r)).coeff 0≤(8+r)*(W0 5 3 (8+r)).coeff 2 := by
  rw [zfF u r,zhy u r]
  apply sub_nonneg.mp
  have e : (8+r)*zfb u r - (5:ℚ)*zef u r=(1:ℚ)*r^5+(45:ℚ)*r^4+(771:ℚ)*r^3+(6379:ℚ)*r^2+(25697:ℚ)*r^1+(40520:ℚ) := by
    unfold zfb zef
    ring
  rw [e]
  positivity
private def zdM (u r : ℚ) : ℚ :=(1:ℚ)*u^6+(6:ℚ)*u^5*r^1+(48:ℚ)*u^5+(15:ℚ)*u^4*r^2+(240:ℚ)*u^4*r^1+(960:ℚ)*u^4+(20:ℚ)*u^3*r^3+(480:ℚ)*u^3*r^2+(3840:ℚ)*u^3*r^1+(10240:ℚ)*u^3+(15:ℚ)*u^2*r^4+(480:ℚ)*u^2*r^3+(5760:ℚ)*u^2*r^2+(30720:ℚ)*u^2*r^1+(61440:ℚ)*u^2+(6:ℚ)*u^1*r^5+(240:ℚ)*u^1*r^4+(3840:ℚ)*u^1*r^3+(30720:ℚ)*u^1*r^2+(122880:ℚ)*u^1*r^1+(196609:ℚ)*u^1+(1:ℚ)*r^6+(48:ℚ)*r^5+(960:ℚ)*r^4+(10240:ℚ)*r^3+(61440:ℚ)*r^2+(196609:ℚ)*r^1+(262152:ℚ)
private def zgA (u r : ℚ) : ℚ :=(8:ℚ)*u^5+(41:ℚ)*u^4*r^1+(320:ℚ)*u^4+(84:ℚ)*u^3*r^2+(1311:ℚ)*u^3*r^1+(5120:ℚ)*u^3+(86:ℚ)*u^2*r^3+(2013:ℚ)*u^2*r^2+(15721:ℚ)*u^2*r^1+(40960:ℚ)*u^2+(44:ℚ)*u^1*r^4+(1373:ℚ)*u^1*r^3+(16082:ℚ)*u^1*r^2+(83791:ℚ)*u^1*r^1+(163840:ℚ)*u^1+(9:ℚ)*r^5+(351:ℚ)*r^4+(5481:ℚ)*r^3+(42831:ℚ)*r^2+(167481:ℚ)*r^1+(262152:ℚ)
private def zeP (u r : ℚ) : ℚ :=(3:ℚ)*u^6+(15:ℚ)*u^5*r^1+(123:ℚ)*u^5+(30:ℚ)*u^4*r^2+(501:ℚ)*u^4*r^1+(2096:ℚ)*u^4+(30:ℚ)*u^3*r^3+(774:ℚ)*u^3*r^2+(6654:ℚ)*u^3*r^1+(19047:ℚ)*u^3+(15:ℚ)*u^2*r^4+(546:ℚ)*u^2*r^3+(7386:ℚ)*u^2*r^2+(44037:ℚ)*u^2*r^1+(97703:ℚ)*u^2+(3:ℚ)*u^1*r^5+(159:ℚ)*u^1*r^4+(3194:ℚ)*u^1*r^3+(30933:ℚ)*u^1*r^2+(145870:ℚ)*u^1*r^1+(269611:ℚ)*u^1+(9:ℚ)*r^5+(366:ℚ)*r^4+(5943:ℚ)*r^3+(48167:ℚ)*r^2+(194858:ℚ)*r^1+(314777:ℚ)
private def zlA (u r : ℚ) : ℚ :=(15:ℚ)*u^5+(60:ℚ)*u^4*r^1+(492:ℚ)*u^4+(90:ℚ)*u^3*r^2+(1521:ℚ)*u^3*r^1+(6374:ℚ)*u^3+(60:ℚ)*u^2*r^3+(1611:ℚ)*u^2*r^2+(14121:ℚ)*u^2*r^1+(40638:ℚ)*u^2+(15:ℚ)*u^1*r^4+(627:ℚ)*u^1*r^3+(9120:ℚ)*u^1*r^2+(56388:ℚ)*u^1*r^1+(126952:ℚ)*u^1+(45:ℚ)*r^4+(1373:ℚ)*r^3+(15750:ℚ)*r^2+(80479:ℚ)*r^1+(154499:ℚ)
private def zkK (u r : ℚ) : ℚ :=(30:ℚ)*u^4+(90:ℚ)*u^3*r^1+(747:ℚ)*u^3+(90:ℚ)*u^2*r^2+(1584:ℚ)*u^2*r^1+(6809:ℚ)*u^2+(30:ℚ)*u^1*r^3+(927:ℚ)*u^1*r^2+(8807:ℚ)*u^1*r^1+(26612:ℚ)*u^1+(90:ℚ)*r^3+(1998:ℚ)*r^2+(14838:ℚ)*r^1+(36854:ℚ)
private def zlj (u r : ℚ) : ℚ :=(30:ℚ)*u^3+(60:ℚ)*u^2*r^1+(519:ℚ)*u^2+(30:ℚ)*u^1*r^2+(609:ℚ)*u^1*r^1+(2843:ℚ)*u^1+(90:ℚ)*r^2+(1302:ℚ)*r^1+(4728:ℚ)
private def zlz (u r : ℚ) : ℚ :=(15:ℚ)*u^2+(15:ℚ)*u^1*r^1+(150:ℚ)*u^1+(45:ℚ)*r^1+(319:ℚ)
private def zlf (u r : ℚ) : ℚ :=(3:ℚ)*u^1+(9:ℚ)
set_option maxHeartbeats 3000000 in
private theorem zcG (u r : ℚ) :
    Wpos 5 3 (9+u+r) (1+u)=C (zdM u r)*X^0+C (zgA u r)*X^1+C (zeP u r)*X^2+C (zlA u r)*X^3+C (zkK u r)*X^4+C (zlj u r)*X^5+C (zlz u r)*X^6+C (zlf u r)*X^7 := by
  norm_num [W0,Wpos,Q,M,Q3,Q5,M3,M5,D,
    zdM,zgA,zeP,zlA,zkK,zlj,zlz,zlf]
  all_goals simp only [map_add,map_sub,map_mul,map_pow,Polynomial.C_ofNat,map_neg,map_one,map_zero]
  all_goals ring
private theorem zfH (u r : ℚ) :
    (Wpos 5 3 (9+u+r) (1+u)).coeff 0=zdM u r := by
  rw [zcG u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zmj (u r : ℚ) :
    (Wpos 5 3 (9+u+r) (1+u)).coeff 1=zgA u r := by
  rw [zcG u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zhF (u r : ℚ) :
    (Wpos 5 3 (9+u+r) (1+u)).coeff 2=zeP u r := by
  rw [zcG u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqY (u r : ℚ) :
    (Wpos 5 3 (9+u+r) (1+u)).coeff 3=zlA u r := by
  rw [zcG u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqp (u r : ℚ) :
    (Wpos 5 3 (9+u+r) (1+u)).coeff 4=zkK u r := by
  rw [zcG u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqC (u r : ℚ) :
    (Wpos 5 3 (9+u+r) (1+u)).coeff 5=zlj u r := by
  rw [zcG u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqN (u r : ℚ) :
    (Wpos 5 3 (9+u+r) (1+u)).coeff 6=zlz u r := by
  rw [zcG u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqj (u r : ℚ) :
    (Wpos 5 3 (9+u+r) (1+u)).coeff 7=zlf u r := by
  rw [zcG u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
theorem zsB (u r : ℚ) (hu : 0≤ u) (hr : 0≤ r) :
    NN (Wpos 5 3 (9+u+r) (1+u)) := by
  intro i
  by_cases hi : i≤7
  · interval_cases i
    · rw [zfH u r];unfold zdM;positivity
    · rw [zmj u r];unfold zgA;positivity
    · rw [zhF u r];unfold zeP;positivity
    · rw [zqY u r];unfold zlA;positivity
    · rw [zqp u r];unfold zkK;positivity
    · rw [zqC u r];unfold zlj;positivity
    · rw [zqN u r];unfold zlz;positivity
    · rw [zqj u r];unfold zlf;positivity
  · rw [zcG u r]
    have h0 (j : ℕ) (hj : j≤7) : ¬ i=j := by omega
    have h1 (j : ℕ) (hj : j≤7) : ¬ j=i := by omega
    simp [coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_X,h0,h1]
theorem zpH (u r : ℚ) (hu : 0≤ u) (hr : 0≤ r) :
    (8:ℚ)*(Wpos 5 3 (9+u+r) (1+u)).coeff 0≤(9+u+r)*(Wpos 5 3 (9+u+r) (1+u)).coeff 1 := by
  rw [zfH u r,zmj u r]
  apply sub_nonneg.mp
  have e : (9+u+r)*zgA u r - (8:ℚ)*zdM u r=(1:ℚ)*u^5*r^1+(8:ℚ)*u^5+(5:ℚ)*u^4*r^2+(80:ℚ)*u^4*r^1+(320:ℚ)*u^4+(10:ℚ)*u^3*r^3+(240:ℚ)*u^3*r^2+(1920:ℚ)*u^3*r^1+(5120:ℚ)*u^3+(10:ℚ)*u^2*r^4+(320:ℚ)*u^2*r^3+(3840:ℚ)*u^2*r^2+(20480:ℚ)*u^2*r^1+(40960:ℚ)*u^2+(5:ℚ)*u^1*r^5+(200:ℚ)*u^1*r^4+(3200:ℚ)*u^1*r^3+(25600:ℚ)*u^1*r^2+(102400:ℚ)*u^1*r^1+(163840:ℚ)*u^1+(1:ℚ)*r^6+(48:ℚ)*r^5+(960:ℚ)*r^4+(10240:ℚ)*r^3+(61440:ℚ)*r^2+(196609:ℚ)*r^1+(262152:ℚ) := by
    unfold zgA zdM
    ring
  rw [e]
  positivity
theorem zpG (u r : ℚ) (hu : 0≤ u) (hr : 0≤ r) :
    (5:ℚ)*(Wpos 5 3 (9+u+r) (1+u)).coeff 0≤(9+u+r)*(Wpos 5 3 (9+u+r) (1+u)).coeff 2 := by
  rw [zfH u r,zhF u r]
  apply sub_nonneg.mp
  have e : (9+u+r)*zeP u r - (5:ℚ)*zdM u r=(3:ℚ)*u^7+(18:ℚ)*u^6*r^1+(145:ℚ)*u^6+(45:ℚ)*u^5*r^2+(729:ℚ)*u^5*r^1+(2963:ℚ)*u^5+(60:ℚ)*u^4*r^3+(1470:ℚ)*u^4*r^2+(12059:ℚ)*u^4*r^1+(33111:ℚ)*u^4+(45:ℚ)*u^3*r^4+(1490:ℚ)*u^3*r^3+(18606:ℚ)*u^3*r^2+(103770:ℚ)*u^3*r^1+(217926:ℚ)*u^3+(18:ℚ)*u^2*r^5+(765:ℚ)*u^2*r^4+(13094:ℚ)*u^2*r^3+(112644:ℚ)*u^2*r^2+(486306:ℚ)*u^2*r^1+(841738:ℚ)*u^2+(3:ℚ)*u^1*r^6+(165:ℚ)*u^1*r^5+(3791:ℚ)*u^1*r^4+(46422:ℚ)*u^1*r^3+(318834:ℚ)*u^1*r^2+(1162899:ℚ)*u^1*r^1+(1758231:ℚ)*u^1+(4:ℚ)*r^6+(207:ℚ)*r^5+(4437:ℚ)*r^4+(50454:ℚ)*r^3+(321161:ℚ)*r^2+(1085454:ℚ)*r^1+(1522233:ℚ) := by
    unfold zeP zdM
    ring
  rw [e]
  positivity
private def zgB (u r : ℚ) : ℚ :=(1:ℚ)*r^5+(45:ℚ)*r^4+(810:ℚ)*r^3+(7290:ℚ)*r^2+(32805:ℚ)*r^1+(59050:ℚ)
private def zlq (u r : ℚ) : ℚ :=(10:ℚ)*r^4+(350:ℚ)*r^3+(4600:ℚ)*r^2+(26900:ℚ)*r^1+(59050:ℚ)
private def zgE (u r : ℚ) : ℚ :=(15:ℚ)*r^6+(775:ℚ)*r^5+(16710:ℚ)*r^4+(192440:ℚ)*r^3+(1248390:ℚ)*r^2+(4324975:ℚ)*r^1+(6251000:ℚ)
private def zkJ (u r : ℚ) : ℚ :=(90:ℚ)*r^5+(3830:ℚ)*r^4+(65320:ℚ)*r^3+(558000:ℚ)*r^2+(2387290:ℚ)*r^1+(4091590:ℚ)
private def zkR (u r : ℚ) : ℚ :=(225:ℚ)*r^4+(7570:ℚ)*r^3+(95725:ℚ)*r^2+(539115:ℚ)*r^1+(1140805:ℚ)
private def zlk (u r : ℚ) : ℚ :=(300:ℚ)*r^3+(7480:ℚ)*r^2+(62330:ℚ)*r^1+(173546:ℚ)
private def zlC (u r : ℚ) : ℚ :=(225:ℚ)*r^2+(3695:ℚ)*r^1+(15215:ℚ)
private def zlv (u r : ℚ) : ℚ :=(90:ℚ)*r^1+(730:ℚ)
private def zkS (u r : ℚ) : ℚ :=(15:ℚ)
set_option maxHeartbeats 3000000 in
private theorem zcs (u r : ℚ) :
    W0 5 5 (10+r)=C (zgB u r)*X^0+C (zlq u r)*X^1+C (zgE u r)*X^2+C (zkJ u r)*X^3+C (zkR u r)*X^4+C (zlk u r)*X^5+C (zlC u r)*X^6+C (zlv u r)*X^7+C (zkS u r)*X^8 := by
  norm_num [W0,Wpos,Q,M,Q3,Q5,M3,M5,D,
    zgB,zlq,zgE,zkJ,zkR,zlk,zlC,zlv,zkS]
  all_goals simp only [map_add,map_sub,map_mul,map_pow,Polynomial.C_ofNat,map_neg,map_one,map_zero]
  all_goals ring
private theorem zml (u r : ℚ) :
    (W0 5 5 (10+r)).coeff 0=zgB u r := by
  rw [zcs u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqc (u r : ℚ) :
    (W0 5 5 (10+r)).coeff 1=zlq u r := by
  rw [zcs u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zmh (u r : ℚ) :
    (W0 5 5 (10+r)).coeff 2=zgE u r := by
  rw [zcs u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqU (u r : ℚ) :
    (W0 5 5 (10+r)).coeff 3=zkJ u r := by
  rw [zcs u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zpL (u r : ℚ) :
    (W0 5 5 (10+r)).coeff 4=zkR u r := by
  rw [zcs u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zra (u r : ℚ) :
    (W0 5 5 (10+r)).coeff 5=zlk u r := by
  rw [zcs u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zpZ (u r : ℚ) :
    (W0 5 5 (10+r)).coeff 6=zlC u r := by
  rw [zcs u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zpN (u r : ℚ) :
    (W0 5 5 (10+r)).coeff 7=zlv u r := by
  rw [zcs u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqI (u r : ℚ) :
    (W0 5 5 (10+r)).coeff 8=zkS u r := by
  rw [zcs u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
theorem zss (u r : ℚ) (hu : 0≤ u) (hr : 0≤ r) :
    NN (W0 5 5 (10+r)) := by
  intro i
  by_cases hi : i≤8
  · interval_cases i
    · rw [zml u r];unfold zgB;positivity
    · rw [zqc u r];unfold zlq;positivity
    · rw [zmh u r];unfold zgE;positivity
    · rw [zqU u r];unfold zkJ;positivity
    · rw [zpL u r];unfold zkR;positivity
    · rw [zra u r];unfold zlk;positivity
    · rw [zpZ u r];unfold zlC;positivity
    · rw [zpN u r];unfold zlv;positivity
    · rw [zqI u r];unfold zkS;positivity
  · rw [zcs u r]
    have h0 (j : ℕ) (hj : j≤8) : ¬ i=j := by omega
    have h1 (j : ℕ) (hj : j≤8) : ¬ j=i := by omega
    simp [coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_X,h0,h1]
theorem zou (u r : ℚ) (hu : 0≤ u) (hr : 0≤ r) :
    (W0 5 5 (10+r)).coeff 0≤(W0 5 5 (10+r)).coeff 2 := by
  rw [zml u r,zmh u r]
  apply sub_nonneg.mp
  have e : zgE u r - zgB u r=(15:ℚ)*r^6+(774:ℚ)*r^5+(16665:ℚ)*r^4+(191630:ℚ)*r^3+(1241100:ℚ)*r^2+(4292170:ℚ)*r^1+(6191950:ℚ) := by
    unfold zgE zgB
    ring
  rw [e]
  positivity
private def zgz (u r : ℚ) : ℚ :=(1:ℚ)*u^6+(6:ℚ)*u^5*r^1+(60:ℚ)*u^5+(15:ℚ)*u^4*r^2+(300:ℚ)*u^4*r^1+(1500:ℚ)*u^4+(20:ℚ)*u^3*r^3+(600:ℚ)*u^3*r^2+(6000:ℚ)*u^3*r^1+(20000:ℚ)*u^3+(15:ℚ)*u^2*r^4+(600:ℚ)*u^2*r^3+(9000:ℚ)*u^2*r^2+(60000:ℚ)*u^2*r^1+(150000:ℚ)*u^2+(6:ℚ)*u^1*r^5+(300:ℚ)*u^1*r^4+(6000:ℚ)*u^1*r^3+(60000:ℚ)*u^1*r^2+(300000:ℚ)*u^1*r^1+(600001:ℚ)*u^1+(1:ℚ)*r^6+(60:ℚ)*r^5+(1500:ℚ)*r^4+(20000:ℚ)*r^3+(150000:ℚ)*r^2+(600001:ℚ)*r^1+(1000010:ℚ)
private def zkN (u r : ℚ) : ℚ :=(10:ℚ)*u^5+(51:ℚ)*u^4*r^1+(500:ℚ)*u^4+(104:ℚ)*u^3*r^2+(2039:ℚ)*u^3*r^1+(10000:ℚ)*u^3+(106:ℚ)*u^2*r^3+(3117:ℚ)*u^2*r^2+(30571:ℚ)*u^2*r^1+(100000:ℚ)*u^2+(54:ℚ)*u^1*r^4+(2117:ℚ)*u^1*r^3+(31142:ℚ)*u^1*r^2+(203719:ℚ)*u^1*r^1+(500000:ℚ)*u^1+(11:ℚ)*r^5+(539:ℚ)*r^4+(10571:ℚ)*r^3+(103719:ℚ)*r^2+(509091:ℚ)*r^1+(1000010:ℚ)
private def zgw (u r : ℚ) : ℚ :=(5:ℚ)*u^8+(35:ℚ)*u^7*r^1+(360:ℚ)*u^7+(105:ℚ)*u^6*r^2+(2180:ℚ)*u^6*r^1+(11270:ℚ)*u^6+(175:ℚ)*u^5*r^3+(5520:ℚ)*u^5*r^2+(57705:ℚ)*u^5*r^1+(200105:ℚ)*u^5+(175:ℚ)*u^4*r^4+(7500:ℚ)*u^4*r^3+(119475:ℚ)*u^4*r^2+(839795:ℚ)*u^4*r^1+(2200386:ℚ)*u^4+(105:ℚ)*u^3*r^5+(5800:ℚ)*u^3*r^4+(126250:ℚ)*u^3*r^3+(1358130:ℚ)*u^3*r^2+(7237328:ℚ)*u^3*r^1+(15310322:ℚ)*u^3+(35:ℚ)*u^2*r^6+(2460:ℚ)*u^2*r^5+(69900:ℚ)*u^2*r^4+(1036670:ℚ)*u^2*r^3+(8509668:ℚ)*u^2*r^2+(36792495:ℚ)*u^2*r^1+(65628135:ℚ)*u^2+(5:ℚ)*u^1*r^7+(480:ℚ)*u^1*r^6+(18045:ℚ)*u^1*r^5+(357605:ℚ)*u^1*r^4+(4108896:ℚ)*u^1*r^3+(27654024:ℚ)*u^1*r^2+(101581646:ℚ)*u^1*r^1+(157760058:ℚ)*u^1+(20:ℚ)*r^7+(1355:ℚ)*r^6+(39375:ℚ)*r^5+(636170:ℚ)*r^4+(6171851:ℚ)*r^3+(35953511:ℚ)*r^2+(116444919:ℚ)*r^1+(161749099:ℚ)
private def zkZ (u r : ℚ) : ℚ :=(35:ℚ)*u^7+(210:ℚ)*u^6*r^1+(2160:ℚ)*u^6+(525:ℚ)*u^5*r^2+(10940:ℚ)*u^5*r^1+(56685:ℚ)*u^5+(700:ℚ)*u^4*r^3+(22300:ℚ)*u^4*r^2+(234805:ℚ)*u^4*r^1+(818430:ℚ)*u^4+(525:ℚ)*u^3*r^4+(23000:ℚ)*u^3*r^3+(372370:ℚ)*u^3*r^2+(2649060:ℚ)*u^3*r^1+(7003144:ℚ)*u^3+(210:ℚ)*u^2*r^5+(12200:ℚ)*u^2*r^4+(275130:ℚ)*u^2*r^3+(3036600:ℚ)*u^2*r^2+(16491518:ℚ)*u^2*r^1+(35385493:ℚ)*u^2+(35:ℚ)*u^1*r^6+(2860:ℚ)*u^1*r^5+(88945:ℚ)*u^1*r^4+(1399740:ℚ)*u^1*r^3+(11973604:ℚ)*u^1*r^2+(53330772:ℚ)*u^1*r^1+(97237178:ℚ)*u^1+(140:ℚ)*r^6+(8065:ℚ)*r^5+(193770:ℚ)*r^4+(2485230:ℚ)*r^3+(17945279:ℚ)*r^2+(69166414:ℚ)*r^1+(111166269:ℚ)
private def zkQ (u r : ℚ) : ℚ :=(105:ℚ)*u^6+(525:ℚ)*u^5*r^1+(5420:ℚ)*u^5+(1050:ℚ)*u^4*r^2+(22100:ℚ)*u^4*r^1+(115350:ℚ)*u^4+(1050:ℚ)*u^3*r^3+(34200:ℚ)*u^3*r^2+(366050:ℚ)*u^3*r^1+(1291535:ℚ)*u^3+(525:ℚ)*u^2*r^4+(24200:ℚ)*u^2*r^3+(406050:ℚ)*u^2*r^2+(2964445:ℚ)*u^2*r^1+(7988441:ℚ)*u^2+(105:ℚ)*u^1*r^5+(7100:ℚ)*u^1*r^4+(175350:ℚ)*u^1*r^3+(2054285:ℚ)*u^1*r^2+(11628466:ℚ)*u^1*r^1+(25706710:ℚ)*u^1+(420:ℚ)*r^5+(20000:ℚ)*r^4+(381375:ℚ)*r^3+(3640025:ℚ)*r^2+(17388626:ℚ)*r^1+(33258604:ℚ)
private def zld (u r : ℚ) : ℚ :=(175:ℚ)*u^5+(700:ℚ)*u^4*r^1+(7300:ℚ)*u^4+(1050:ℚ)*u^3*r^2+(22600:ℚ)*u^3*r^1+(119930:ℚ)*u^3+(700:ℚ)*u^2*r^3+(24000:ℚ)*u^2*r^2+(266310:ℚ)*u^2*r^1+(964510:ℚ)*u^2+(175:ℚ)*u^1*r^4+(9400:ℚ)*u^1*r^3+(172830:ℚ)*u^1*r^2+(1339765:ℚ)*u^1*r^1+(3763660:ℚ)*u^1+(700:ℚ)*r^4+(26450:ℚ)*r^3+(375255:ℚ)*r^2+(2368986:ℚ)*r^1+(5614674:ℚ)
private def zkM (u r : ℚ) : ℚ :=(175:ℚ)*u^4+(525:ℚ)*u^3*r^1+(5600:ℚ)*u^3+(525:ℚ)*u^2*r^2+(11900:ℚ)*u^2*r^1+(65490:ℚ)*u^2+(175:ℚ)*u^1*r^3+(7000:ℚ)*u^1*r^2+(85165:ℚ)*u^1*r^1+(327615:ℚ)*u^1+(700:ℚ)*r^3+(19675:ℚ)*r^2+(184590:ℚ)*r^1+(578031:ℚ)
private def zkL (u r : ℚ) : ℚ :=(105:ℚ)*u^3+(210:ℚ)*u^2*r^1+(2360:ℚ)*u^2+(105:ℚ)*u^1*r^2+(2780:ℚ)*u^1*r^1+(16785:ℚ)*u^1+(420:ℚ)*r^2+(7805:ℚ)*r^1+(36315:ℚ)
private def zlb (u r : ℚ) : ℚ :=(35:ℚ)*u^2+(35:ℚ)*u^1*r^1+(460:ℚ)*u^1+(140:ℚ)*r^1+(1290:ℚ)
private def zkP (u r : ℚ) : ℚ :=(5:ℚ)*u^1+(20:ℚ)
set_option maxHeartbeats 3000000 in
private theorem zce (u r : ℚ) :
    Wpos 5 5 (11+u+r) (1+u)=C (zgz u r)*X^0+C (zkN u r)*X^1+C (zgw u r)*X^2+C (zkZ u r)*X^3+C (zkQ u r)*X^4+C (zld u r)*X^5+C (zkM u r)*X^6+C (zkL u r)*X^7+C (zlb u r)*X^8+C (zkP u r)*X^9 := by
  norm_num [W0,Wpos,Q,M,Q3,Q5,M3,M5,D,
    zgz,zkN,zgw,zkZ,zkQ,zld,zkM,zkL,zlb,zkP]
  all_goals simp only [map_add,map_sub,map_mul,map_pow,Polynomial.C_ofNat,map_neg,map_one,map_zero]
  all_goals ring
private theorem zmn (u r : ℚ) :
    (Wpos 5 5 (11+u+r) (1+u)).coeff 0=zgz u r := by
  rw [zce u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zrg (u r : ℚ) :
    (Wpos 5 5 (11+u+r) (1+u)).coeff 1=zkN u r := by
  rw [zce u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zmp (u r : ℚ) :
    (Wpos 5 5 (11+u+r) (1+u)).coeff 2=zgw u r := by
  rw [zce u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqG (u r : ℚ) :
    (Wpos 5 5 (11+u+r) (1+u)).coeff 3=zkZ u r := by
  rw [zce u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqw (u r : ℚ) :
    (Wpos 5 5 (11+u+r) (1+u)).coeff 4=zkQ u r := by
  rw [zce u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqR (u r : ℚ) :
    (Wpos 5 5 (11+u+r) (1+u)).coeff 5=zld u r := by
  rw [zce u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zpO (u r : ℚ) :
    (Wpos 5 5 (11+u+r) (1+u)).coeff 6=zkM u r := by
  rw [zce u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqu (u r : ℚ) :
    (Wpos 5 5 (11+u+r) (1+u)).coeff 7=zkL u r := by
  rw [zce u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqO (u r : ℚ) :
    (Wpos 5 5 (11+u+r) (1+u)).coeff 8=zlb u r := by
  rw [zce u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
private theorem zqs (u r : ℚ) :
    (Wpos 5 5 (11+u+r) (1+u)).coeff 9=zkP u r := by
  rw [zce u r]
  norm_num [coeff_add,coeff_C_mul_X_pow]
theorem zsl (u r : ℚ) (hu : 0≤ u) (hr : 0≤ r) :
    NN (Wpos 5 5 (11+u+r) (1+u)) := by
  intro i
  by_cases hi : i≤9
  · interval_cases i
    · rw [zmn u r];unfold zgz;positivity
    · rw [zrg u r];unfold zkN;positivity
    · rw [zmp u r];unfold zgw;positivity
    · rw [zqG u r];unfold zkZ;positivity
    · rw [zqw u r];unfold zkQ;positivity
    · rw [zqR u r];unfold zld;positivity
    · rw [zpO u r];unfold zkM;positivity
    · rw [zqu u r];unfold zkL;positivity
    · rw [zqO u r];unfold zlb;positivity
    · rw [zqs u r];unfold zkP;positivity
  · rw [zce u r]
    have h0 (j : ℕ) (hj : j≤9) : ¬ i=j := by omega
    have h1 (j : ℕ) (hj : j≤9) : ¬ j=i := by omega
    simp [coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_X,h0,h1]
theorem znO (u r : ℚ) (hu : 0≤ u) (hr : 0≤ r) :
    (Wpos 5 5 (11+u+r) (1+u)).coeff 0≤(Wpos 5 5 (11+u+r) (1+u)).coeff 2 := by
  rw [zmn u r,zmp u r]
  apply sub_nonneg.mp
  have e : zgw u r - zgz u r=(5:ℚ)*u^8+(35:ℚ)*u^7*r^1+(360:ℚ)*u^7+(105:ℚ)*u^6*r^2+(2180:ℚ)*u^6*r^1+(11269:ℚ)*u^6+(175:ℚ)*u^5*r^3+(5520:ℚ)*u^5*r^2+(57699:ℚ)*u^5*r^1+(200045:ℚ)*u^5+(175:ℚ)*u^4*r^4+(7500:ℚ)*u^4*r^3+(119460:ℚ)*u^4*r^2+(839495:ℚ)*u^4*r^1+(2198886:ℚ)*u^4+(105:ℚ)*u^3*r^5+(5800:ℚ)*u^3*r^4+(126230:ℚ)*u^3*r^3+(1357530:ℚ)*u^3*r^2+(7231328:ℚ)*u^3*r^1+(15290322:ℚ)*u^3+(35:ℚ)*u^2*r^6+(2460:ℚ)*u^2*r^5+(69885:ℚ)*u^2*r^4+(1036070:ℚ)*u^2*r^3+(8500668:ℚ)*u^2*r^2+(36732495:ℚ)*u^2*r^1+(65478135:ℚ)*u^2+(5:ℚ)*u^1*r^7+(480:ℚ)*u^1*r^6+(18039:ℚ)*u^1*r^5+(357305:ℚ)*u^1*r^4+(4102896:ℚ)*u^1*r^3+(27594024:ℚ)*u^1*r^2+(101281646:ℚ)*u^1*r^1+(157160057:ℚ)*u^1+(20:ℚ)*r^7+(1354:ℚ)*r^6+(39315:ℚ)*r^5+(634670:ℚ)*r^4+(6151851:ℚ)*r^3+(35803511:ℚ)*r^2+(115844918:ℚ)*r^1+(160749089:ℚ) := by
    unfold zgw zgz
    ring
  rw [e]
  positivity
end zac
namespace zac
open scoped Polynomial BigOperators
open Polynomial
noncomputable def H (L : ℕ) (n : ℚ) (l : ℕ) : ℚ[X] :=
  D n^l*Q L n - C (l:ℚ)*X*D n^(l-1)*M L n
noncomputable def K (L : ℕ) (n : ℚ) (l : ℕ) : ℚ :=
  -n*((L:ℚ)*(n-1)^l - (l:ℚ)*(n-1)^(l-1))
theorem ziw (L R : ℕ) (n : ℚ) :
    H L n 0*Q R n - H L n R=W0 L R n := by
  unfold H W0
  simp
  ring
theorem zjS (L R : ℕ) (n : ℚ) (l : ℕ) :
    H L n (l+1)*Q R n - H L n (l+1+R)=
      D n^l*Wpos L R n ((l+1:ℕ):ℚ) := by
  unfold H Wpos
  rw [show l+1-1=l by omega,show l+1+R-1=l+R by omega]
  simp only [Nat.cast_add,map_add,pow_add,pow_one]
  ring
theorem zkV (L : ℕ) (n : ℚ) (hL : L=3∨L=5) :
    (Q L n).coeff 0=(n-1)^L+1 := by
  have cc (j : ℕ) : (C n^j : ℚ[X]).coeff 0=n^j := by
    change constantCoeff (C n^j)=n^j
    rw [map_pow];change (C n : ℚ[X]).coeff 0 ^ j=_;simp
  rcases hL with rfl|rfl <;> norm_num [Q,Q3,Q5,coeff_add,coeff_mul,cc] <;> ring
theorem zpb (L : ℕ) (n : ℚ) (l : ℕ) (hL : L=3∨L=5) :
    (H L n l).coeff 0=((n-1)^L+1)*(n-1)^l := by
  have hQ : constantCoeff (Q L n)=(n-1)^L+1 :=zkV L n hL
  have hD : constantCoeff (D n)=n-1 := by simp [D]
  change constantCoeff (H L n l)=_
  unfold H
  have hX : constantCoeff (X : ℚ[X])=0 := by change X.coeff 0=0;simp
  simp only [map_sub,map_mul,map_pow,hX,mul_zero,zero_mul,sub_zero,hQ,hD,mul_comm]
theorem zrw (L R : ℕ) (n : ℚ) (l : ℕ) (hR : R>0) :
    K L n (l+R) - K L n l*((n-1)^R+1)=
      n*((L:ℚ)*(n-1)^l-(l:ℚ)*(n-1)^(l-1)+(R:ℚ)*(n-1)^(l+R-1)) := by
  cases l with
  | zero=>
    unfold K
    simp
    ring
  | succ l=>
    unfold K
    rw [show l.succ+R-1=l+R by omega,Nat.succ_sub_one]
    simp only [Nat.cast_add,Nat.cast_succ,pow_succ,pow_add]
    ring
theorem znt (L R : ℕ) (n : ℚ) (l : ℕ) (hR : R>0)
    (hn : 1≤ n) (hl : (l:ℚ)≤ L*(n-1)) :
    0≤ K L n (l+R) - K L n l*((n-1)^R+1) := by
  rw [zrw L R n l hR]
  have nb : 0≤ n-1 :=sub_nonneg.mpr hn
  have part : 0≤(L:ℚ)*(n-1)^l-(l:ℚ)*(n-1)^(l-1) := by
    cases l with
    | zero=> simp
    | succ l=>
      rw [Nat.succ_sub_one,pow_succ]
      apply sub_nonneg.mpr
      calc
        _≤((L:ℚ)*(n-1))*(n-1)^l :=mul_le_mul_of_nonneg_right hl (by positivity)
        _=_ := by ring
  exact mul_nonneg (by linarith) (add_nonneg part (by positivity))
noncomputable def zcZ (L R : ℕ) (n : ℚ) (l : ℕ) (B0 KB : ℚ) : ℚ :=
  K L n l*((n-1)^R+1)*B0+((n-1)^L+1)*(n-1)^l*(-(R:ℚ)*n)*B0+
    ((n-1)^L+1)*(n-1)^l*((n-1)^R+1)*KB
noncomputable def zdy (L R : ℕ) (n : ℚ) (l : ℕ) (B0 KB : ℚ) : ℚ :=
  K L n (l+R)*B0+((n-1)^L+1)*(n-1)^(l+R)*KB
theorem zgb (L R : ℕ) (n : ℚ) (l : ℕ) (B0 KB : ℚ) (hR : R>0)
    (hn : 1≤ n) (hl : (l:ℚ)≤ L*(n-1)) (hB : 0≤ B0) (hK : KB≤0) :
    (R:ℚ)*n*(((n-1)^L+1)*(n-1)^l*B0)≤
      zdy L R n l B0 KB-zcZ L R n l B0 KB := by
  have hPos :=mul_nonneg (znt L R n l hR hn hl) hB
  have b : 0≤ n-1 :=sub_nonneg.mpr hn
  have hPos' :=mul_nonneg
    (show 0≤((n-1)^L+1)*(n-1)^l by positivity) (neg_nonneg.mpr hK)
  unfold zcZ zdy
  rw [pow_add]
  nlinarith
end zac
namespace zac
open scoped Polynomial BigOperators
open Polynomial
theorem D_nn (n : ℚ) (hn : 1≤ n) : NN (D n) := by
 intro i
 unfold D
 rw [coeff_add]
 simp only [coeff_C,coeff_X]
 exact add_nonneg (by split <;> linarith) (by split <;> norm_num)
theorem zrA (n : ℚ) (hn : 1≤ n) (l : ℕ) : NN (D n^l) := by
 induction l with
 | zero=> intro i;simp [coeff_one];positivity
 | succ l h=> rw [pow_succ]; exact nn_mul h (D_nn n hn)
theorem zdN (P Q : ℚ[X]) : (P*Q).coeff 0=P.coeff 0*Q.coeff 0 := by
 simp [coeff_mul]
theorem zhr (P Q : ℚ[X]) (hp : NN P) (hq : NN Q)
    (he : Q.coeff 0≤ Q.coeff 2) :
    (P*Q).coeff 0≤(P*Q).coeff 2 := by
  rw [zdN]
  have hh :=zkw hp hq 0 2
  exact (mul_le_mul_of_nonneg_left he (hp 0)).trans hh
theorem zgL (L R : ℕ) (n : ℚ) (l : ℕ) (hL : L=3∨L=5) (hR : R=3∨R=5) :
    (H L n l*Q R n-H L n (l+R)).coeff 0=((n-1)^L+1)*(n-1)^l := by
  rw [coeff_sub,zdN,zkV R n hR,zpb L n l hL,zpb L n (l+R) hL,pow_add]
  ring
theorem zid (L : ℕ) (n : ℚ) (l : ℕ) (hL : L=3∨L=5)
    (hn : (L:ℚ)+5+l≤ n) :
    NN (H L n l*Q5 n-H L n (l+5))∧
    (H L n l*Q5 n-H L n (l+5)).coeff 0≤(H L n l*Q5 n-H L n (l+5)).coeff 2 := by
  have E : Q 5 n=Q5 n := by simp [Q]
  rw [← E]
  have h0 : 1≤ n := by rcases hL with rfl|rfl <;> push_cast at hn <;> linarith
  cases l with
  | zero=>
    rw [ziw]
    rcases hL with rfl|rfl
    · have hr : 0≤ n-8 := by push_cast at hn;linarith
      have e : 8+(n-8)=n := by ring
      rw [← e]
      exact ⟨zsy 0 (n-8) (by norm_num) hr,znU 0 (n-8) (by norm_num) hr⟩
    · have hr : 0≤ n-10 := by push_cast at hn;linarith
      have e : 10+(n-10)=n := by ring
      rw [← e]
      exact ⟨zss 0 (n-10) (by norm_num) hr,zou 0 (n-10) (by norm_num) hr⟩
  | succ j=>
    rw [zjS]
    rcases hL with rfl|rfl
    · let r :=n-(9+(j:ℚ))
      have hr : 0≤ r := by dsimp [r];push_cast at hn;linarith
      have eq : 9+(j:ℚ)+r=n := by dsimp [r];ring
      have eJ : ((j+1:ℕ):ℚ)=1+(j:ℚ) := by push_cast;ring
      have hw : NN (Wpos 3 5 n ((j+1:ℕ):ℚ)) := by
        rw [eJ,← eq]
        exact zsx j r (by positivity) hr
      have hW : (Wpos 3 5 n ((j+1:ℕ):ℚ)).coeff 0≤(Wpos 3 5 n ((j+1:ℕ):ℚ)).coeff 2 := by
        rw [eJ,← eq]
        exact zoz j r (by positivity) hr
      exact ⟨nn_mul (zrA n h0 j) hw,zhr _ _ (zrA n h0 j) hw hW⟩
    · let r :=n-(11+(j:ℚ))
      have hr : 0≤ r := by dsimp [r];push_cast at hn;linarith
      have eq : 11+(j:ℚ)+r=n := by dsimp [r];ring
      have eJ : ((j+1:ℕ):ℚ)=1+(j:ℚ) := by push_cast;ring
      have hw : NN (Wpos 5 5 n ((j+1:ℕ):ℚ)) := by
        rw [eJ,← eq]
        exact zsl j r (by positivity) hr
      have hW : (Wpos 5 5 n ((j+1:ℕ):ℚ)).coeff 0≤(Wpos 5 5 n ((j+1:ℕ):ℚ)).coeff 2 := by
        rw [eJ,← eq]
        exact znO j r (by positivity) hr
      exact ⟨nn_mul (zrA n h0 j) hw,zhr _ _ (zrA n h0 j) hw hW⟩
theorem zlR (L : ℕ) (n : ℚ) (l b : ℕ) (B : ℚ[X]) (KB : ℚ)
    (hL : L=3∨L=5) (hn : (L:ℚ)+5+l≤ n) (hb : b>0)
    (hB : NN B) (hB0 : 0 < B.coeff 0) (hKB : KB≤0) :
    eval n b (H L n l*Q5 n*B) (zcZ L 5 n l (B.coeff 0) KB) <
      eval n b (H L n (l+5)*B) (zdy L 5 n l (B.coeff 0) KB) := by
  have hn1 : 1 < n := by rcases hL with rfl|rfl <;> push_cast at hn <;> linarith
  have hl : (l:ℚ)≤ L*(n-1) := by rcases hL with rfl|rfl <;> norm_num at* <;> linarith
  have hb0 : 0 < n-1 :=sub_pos.mpr hn1
  let W :=H L n l*Q5 n-H L n (l+5)
  have e : Q5 n=Q 5 n := by simp [Q]
  have hW0 : W.coeff 0=((n-1)^L+1)*(n-1)^l := by
    change (H L n l*Q5 n-H L n (l+5)).coeff 0=_
    rw [e,zgL L 5 n l hL (Or.inr rfl)]
  obtain ⟨hW,hQ⟩ :=zid L n l hL hn
  have hc :=zgb L 5 n l (B.coeff 0) KB (by omega) hn1.le hl hB0.le hKB
  apply zhJ n (by linarith) b hb _ _ W B _ _
    (by dsimp [W];ring) hW hB (by rw [hW0];positivity) hB0 hQ
  nlinarith [show 0≤(5:ℚ)*n*(((n-1)^L+1)*(n-1)^l*B.coeff 0) by positivity]
end zac
namespace zac
open scoped Polynomial BigOperators
open Polynomial
theorem nn_C (c : ℚ) (h : 0≤ c) : NN (C c) := by
 intro j
 simp only [coeff_C]
 split <;> simp [h]
theorem zeW (n s : ℕ) (hn : 0 < n) : NN (zay n s) := by
 intro j
 rw [zcg n s j hn]
 positivity
theorem zsU (n d : ℕ) (hn : 0 < n) (hd : 1≤ d) : NN (bump n d) := by
 have hdn : (1:ℚ)≤ d := by exact_mod_cast hd
 have h₀ : (0:ℚ) < n := by exact_mod_cast hn
 have h1 : NN (1:ℚ[X]) := by intro i;simp [coeff_one];positivity
 have hX (k : ℕ) : NN ((X:ℚ[X])^k) := by intro i;simp [coeff_X_pow];positivity
 exact nn_add (nn_add h1 (nn_mul (nn_C _ (div_nonneg (sub_nonneg.mpr hdn) h₀.le)) (by simpa using hX 1)))
   (nn_mul (nn_C _ (by positivity)) (hX 2))
theorem zrX (n : ℚ) :
    Q3 n=C ((n-1)^3+1)+C (3*n^2-9*n+9)*X+C (3*n-6)*X^2+X^3 := by
  unfold Q3
  simp only [map_add,map_sub,map_mul,map_pow,C_ofNat,map_one]
  ring
theorem zgk (n : ℕ) (hn : 3≤ n) :
    CL (C (((n:ℚ)-1)^3+1)*zay n 3) (Q3 n) := by
  intro j
  rw [coeff_C_mul,zcg n 3 j (by omega),zrX]
  simp only [coeff_add,coeff_C,coeff_C_mul,coeff_X,coeff_X_pow]
  have N : (3:ℚ)≤ n := by exact_mod_cast hn
  have ne : (n:ℚ)≠0 := by linarith
  by_cases h : j≤3
  · interval_cases j
    · norm_num
    · norm_num
      apply le_of_eq
      field_simp [ne] <;> ring
    · norm_num [Nat.choose]
      field_simp [ne]
      nlinarith
    · norm_num [Nat.choose]
      field_simp [ne]
      nlinarith
  · have A0 : j≠0 := by omega
    have A1 : j≠1 := by omega
    have A2 : j≠2 := by omega
    have A3 : j≠3 := by omega
    simp [Nat.choose_eq_zero_of_lt (by omega : 3 < j),A0,A1,A2,A3,A1.symm,A2.symm,A3.symm]
theorem zmP (n : ℕ) (hn : 1≤ n) :
    CL (C ((n:ℚ)-1)*zay n 1) (D (n:ℚ)) := by
  intro j
  rw [coeff_C_mul,zcg n 1 j (by omega),D]
  simp only [coeff_add,coeff_C,coeff_X]
  have N : (1:ℚ)≤ n := by exact_mod_cast hn
  by_cases h : j≤1
  · interval_cases j
    · norm_num
    · norm_num
      have hn' : (0:ℚ) < n := by linarith
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ hn').mpr
      linarith
  · have h0 : j≠0 := by omega
    have h1 : j≠1 := by omega
    simp [h0,h1,h1.symm,Nat.choose_eq_zero_of_lt (by omega : 1 < j)]
theorem zqf (n d : ℕ) (hn : 0 < n) (U : ℚ[X]) (hU : NN U)
    (h1 : ((d:ℚ)-1)*U.coeff 0≤(n:ℚ)*U.coeff 1)
    (h2 : 5*U.coeff 0≤(n:ℚ)*U.coeff 2) :
    CL (C (U.coeff 0)*bump n d) U := by
  intro j
  rw [coeff_C_mul,bump]
  have N : (0:ℚ) < n := by exact_mod_cast hn
  by_cases h : j≤2
  · interval_cases j
    · simp [coeff_add,coeff_one,coeff_C_mul,coeff_X,coeff_X_pow]
    · simp [coeff_add,coeff_one,coeff_C_mul,coeff_X,coeff_X_pow]
      rw [← mul_div_assoc,mul_comm (U.coeff 0)]
      exact (div_le_iff₀ N).2 (by simpa [mul_comm] using h1)
    · simp [coeff_add,coeff_one,coeff_C_mul,coeff_X,coeff_X_pow]
      rw [← mul_div_assoc,mul_comm (U.coeff 0)]
      exact (div_le_iff₀ N).2 (by simpa [mul_comm] using h2)
  · have h0 : j≠0 := by omega
    have h1 : j≠1 := by omega
    have h2 : j≠2 := by omega
    simpa [coeff_add,coeff_one,coeff_C_mul,coeff_X,coeff_X_pow,h0,h1,h2,h1.symm,h2.symm] using hU j
end zac
namespace zac
open scoped Polynomial BigOperators
open Polynomial
theorem zsc (n s t : ℕ) : zay n (s+t)=zay n s*zay n t := by
 unfold zay
 exact pow_add _ _ _
theorem zsh (n s k : ℕ) : zay n (s*k)=(zay n s)^k := by
 unfold zay
 exact pow_mul _ _ _
theorem zfk (n : ℕ) (hn : 3≤ n) (k : ℕ) :
    CL (C ((((n:ℚ)-1)^3+1)^k)*zay n (3*k)) (Q3 n^k) := by
  rw [C_pow,zsh,← mul_pow]
  have hh : (1:ℚ)≤ n := by exact_mod_cast (by omega : 1≤ n)
  have hp : 0≤((n:ℚ)-1)^3+1 := by positivity
  exact cl_pow (nn_mul (nn_C _ hp)
    (zeW n 3 (by omega))) (zgk n hn) k
theorem zol (n : ℕ) (hn : 1≤ n) (k : ℕ) :
    CL (C (((n:ℚ)-1)^k)*zay n k) (D (n:ℚ)^k) := by
  rw [C_pow,show zay n k=(zay n 1)^k by simp [zay],← mul_pow]
  have hh : (1:ℚ)≤ n := by exact_mod_cast hn
  exact cl_pow (nn_mul (nn_C _ (sub_nonneg.mpr hh))
    (zeW n 1 (by omega))) (zmP n hn) k
theorem zev (n j k : ℕ) (hn : 3≤ n) :
    CL (C (((n:ℚ)-1)^j*(((n:ℚ)-1)^3+1)^k)*zay n (j+3*k))
      (D (n:ℚ)^j*Q3 (n:ℚ)^k) := by
  let A :=C (((n:ℚ)-1)^j)*zay n j
  let B :=C ((((n:ℚ)-1)^3+1)^k)*zay n (3*k)
  have hn' : (1:ℚ)≤ n := by exact_mod_cast (show 1≤ n by omega)
  have hA : NN A :=nn_mul (nn_C _ (by positivity)) (zeW n j (by omega))
  have hB : NN B :=nn_mul (nn_C _ (by positivity)) (zeW n _ (by omega))
  have g :=cl_mul hA hB (zol n (by omega) j) (zfk n hn k)
  have e : C (((n:ℚ)-1)^j*(((n:ℚ)-1)^3+1)^k)*zay n (j+3*k)=A*B := by
    rw [C_mul,zsc]
    unfold A B
    ring
  rwa [e]
theorem zeA (n s d : ℕ) (hn : 0 < n) (hd : 1≤ d)
    (U A : ℚ[X]) (c : ℚ) (hc : 0≤ c) (hU : NN U)
    (h1 : ((d:ℚ)-1)*U.coeff 0≤(n:ℚ)*U.coeff 1)
    (h2 : 5*U.coeff 0≤(n:ℚ)*U.coeff 2)
    (hA : CL (C c*zay n s) A) :
    CL (C (U.coeff 0*c)*(bump n d*zay n s)) (U*A) := by
  have g :=cl_mul (nn_mul (nn_C _ (hU 0)) (zsU n d hn hd))
    (nn_mul (nn_C _ hc) (zeW n s hn))
    (zqf n d hn U hU h1 h2) hA
  have e : C (U.coeff 0*c)*(bump n d*zay n s)=
      (C (U.coeff 0)*bump n d)*(C c*zay n s) := by rw [C_mul];ring
  rwa [e]
theorem zdD (n d : ℕ) (hn : 100≤ n) (hd : 2≤ d) (hd9 : d≤9)
    (P Q : ℚ[X]) (old new : ℚ) (hp : 0 < (P-Q).coeff 0)
    (hclosed : 3*(n:ℚ)*(P-Q).coeff 0≤ new-old)
    (hB : CL (C ((P-Q).coeff 0)*(bump n d*zay n (n-d))) (P-Q)) :
    eval n n P old < eval n n Q new := by
  apply zft _ (by positivity) _ _ _ _ _ 3 hclosed
  have ser :=zjG n d hn hd hd9
  have hm :=zpc n hB
  rw [zet] at hm
  have H :=mul_lt_mul_of_pos_left ser hp
  calc
    _=(P-Q).coeff 0*(1 - 4/(n:ℚ)) := by norm_num;ring
    _ < _ :=lt_of_lt_of_le H hm
end zac
namespace zac
open scoped Polynomial BigOperators
open Polynomial
theorem zgd (L : ℕ) (n r : ℕ) (hn : n=L+3+r) (hL : L=3∨L=5) :
    let U :=W0 L 3 n
    NN U∧((L+3:ℕ):ℚ)-1≥0∧
      (((L+3:ℕ):ℚ)-1)*U.coeff 0≤(n:ℚ)*U.coeff 1∧
      5*U.coeff 0≤(n:ℚ)*U.coeff 2 := by
  subst n
  rcases hL with rfl | rfl
  · push_cast
    exact ⟨zsz 0 r (by norm_num) (by positivity), by norm_num,
      (by simpa only [show (6:ℚ)-1=5 by norm_num] using zpj 0 r (by norm_num) (by positivity)),zps 0 r (by norm_num) (by positivity)⟩
  · push_cast
    exact ⟨zsp 0 r (by norm_num) (by positivity), by norm_num,
      (by simpa only [show (8:ℚ)-1=7 by norm_num] using zpu 0 r (by norm_num) (by positivity)),zpJ 0 r (by norm_num) (by positivity)⟩
theorem zff (L : ℕ) (n r l : ℕ) (hn : n=L+4+l+r) (hL : L=3∨L=5) :
    let U :=Wpos L 3 n ((l+1:ℕ):ℚ)
    NN U∧
      (((L+4:ℕ):ℚ)-1)*U.coeff 0≤(n:ℚ)*U.coeff 1∧
      5*U.coeff 0≤(n:ℚ)*U.coeff 2 := by
  subst n
  rcases hL with rfl | rfl
  · push_cast
    rw [show (l:ℚ)+1=1+l by ring]
    exact ⟨zsu l r (by positivity) (by positivity),
      (by simpa only [show (7:ℚ)-1=6 by norm_num] using zpA l r (by positivity) (by positivity)),zpg l r (by positivity) (by positivity)⟩
  · push_cast
    rw [show (l:ℚ)+1=1+l by ring]
    exact ⟨zsB l r (by positivity) (by positivity),
      (by simpa only [show (9:ℚ)-1=8 by norm_num] using zpH l r (by positivity) (by positivity)),zpG l r (by positivity) (by positivity)⟩
theorem ziW (L : ℕ) (n l k : ℕ) (hL : L=3∨L=5)
    (hn : n=L+3+l+3*k) (hn100 : 100≤ n) (KB : ℚ) (hKB : KB≤0) :
    let B :=Q3 (n:ℚ)^k
    eval n n (H L n l*Q3 n*B) (zcZ L 3 n l (B.coeff 0) KB) <
      eval n n (H L n (l+3)*B) (zdy L 3 n l (B.coeff 0) KB) := by
  let B :=Q3 (n:ℚ)^k
  let P :=H L n l*Q3 n*B
  let S :=H L n (l+3)*B
  have E : Q3 (n:ℚ)=Q 3 n := by simp [Q]
  have hdiff : P-S=(H L n l*Q3 n-H L n (l+3))*B := by dsimp [P,S];ring
  have hB0 : B.coeff 0=(((n:ℚ)-1)^3+1)^k := by
    have he : constantCoeff (Q3 (n:ℚ))=((n:ℚ)-1)^3+1 := by
      change (Q3 (n:ℚ)).coeff 0=_
      rw [E,zkV 3 n (Or.inl rfl)]
    change constantCoeff (Q3 (n:ℚ)^k)=_
    rw [map_pow,he]
  have hn1 : (1:ℚ) < n := by exact_mod_cast (show 1 < n by omega)
  have h0 : (P-S).coeff 0=(((n:ℚ)-1)^L+1)*((n:ℚ)-1)^l*B.coeff 0 := by
    rw [hdiff,zdN,E,zgL L 3 n l hL (Or.inl rfl)]
  have pos : 0 < (P-S).coeff 0 := by rw [h0,hB0];positivity
  have cs : (3:ℚ)*n*(P-S).coeff 0≤
      zdy L 3 n l (B.coeff 0) KB-zcZ L 3 n l (B.coeff 0) KB := by
    rw [h0]
    apply zgb L 3 n l (B.coeff 0) KB (by omega) hn1.le _ _ hKB
    · have nn : (l:ℚ)+(L:ℚ)+3+3*(k:ℚ)=(n:ℚ) := by exact_mod_cast (by omega : l+L+3+3*k=n)
      rcases hL with rfl|rfl <;> norm_num at* <;> linarith
    · rw [hB0];positivity
  cases l with
  | zero=>
    let U :=W0 L 3 n
    let d :=L+3
    have d2 : 2≤ d := by dsimp [d];omega
    have d9 : d≤9 := by dsimp [d];rcases hL with rfl|rfl <;> decide
    have hs : n-d=3*k := by dsimp [d];omega
    have ⟨nu,_,u1,u2⟩ :=zgd L n (3*k) (by omega) hL
    have de : P-S=U*B := by
      rw [hdiff,E,ziw]
    have da : (P-S).coeff 0=U.coeff 0*(((n:ℚ)-1)^3+1)^k := by rw [de,zdN,hB0]
    refine zdD n d hn100 d2 d9 P S _ _ pos cs ?_
    rw [da,de,hs]
    exact zeA n (3*k) d (by omega) (by omega) U B _ (by positivity) nu u1 u2
      (zfk n (by omega) k)
  | succ j=>
    let U :=Wpos L 3 n ((j+1:ℕ):ℚ)
    let d :=L+4
    let m : ℚ :=((n:ℚ)-1)^j*(((n:ℚ)-1)^3+1)^k
    have d2 : 2≤ d := by dsimp [d];omega
    have d9 : d≤9 := by dsimp [d];rcases hL with rfl|rfl <;> decide
    have hs : n-d=j+3*k := by dsimp [d];omega
    have ⟨nu,u1,u2⟩ :=zff L n (3*k) j (by omega) hL
    have de : P-S=U*(D n^j*B) := by
      rw [hdiff,E,zjS]
      change D n^j*U*B=U*(D n^j*B)
      ring
    have da : (P-S).coeff 0=U.coeff 0*m := by
      rw [de,zdN,zdN,hB0]
      have e0 : (D (n:ℚ)^j).coeff 0=((n:ℚ)-1)^j := by
        change constantCoeff (D (n:ℚ)^j)=_
        rw [map_pow]
        congr 1
        change (D (n:ℚ)).coeff 0=_
        simp [D]
      rw [e0]
    refine zdD n d hn100 d2 d9 P S _ _ pos cs ?_
    rw [da,de,hs]
    exact zeA n (j+3*k) d (by omega) (by omega) U (D n^j*B) m
      (by dsimp [m];positivity) nu u1 u2 (zev n j k (by omega))
end zac
namespace zac
open scoped Polynomial BigOperators
open Polynomial zaX
def zbl (L : ℕ) (pos : Bool) : ℕ :=L+3+(if pos then 1 else 0)
def zcJ (n L : ℕ) (pos : Bool) (j : ℕ) : ℚ :=
  let r : ℚ :=(n-zbl L pos : ℕ)
  if L=3 then
    if pos then
      if j=0 then zdJ 0 r
      else if j=1 then ((zbl L pos:ℚ)-1)/(n:ℚ)*zdJ 0 r
      else zeR 0 r
    else
      if j=0 then zed 0 r else if j=1 then zfa 0 r else zeX 0 r
  else
    if pos then
      if j=0 then zdM 0 r
      else if j=1 then ((zbl L pos:ℚ)-1)/(n:ℚ)*zdM 0 r
      else zeP 0 r
    else
      if j=0 then zef 0 r else if j=1 then zeY 0 r else zfb 0 r
def zpK (n s j : ℕ) : ℚ :=
  ∑ k∈Finset.range (min (s+1) 5),
    if 2≤ k+j then ((k+j-2).factorial:ℚ)*(s.choose k:ℚ)*(n:ℚ)⁻¹^k else 0
def zly (n L : ℕ) (pos : Bool) : ℚ :=
  ∑ j∈Finset.range 3,zcJ n L pos j*zpK n (n-zbl L pos) j
def zgx (n L : ℕ) (pos : Bool) : Bool :=
  if n < zbl L pos then true else
    decide ((1-4/(n:ℚ))*zcJ n L pos 0 < zly n L pos)
def zdq (start len : ℕ) : Bool :=
  (List.range' start len).all fun n=> zgx n 3 false && zgx n 3 true &&
    zgx n 5 false && zgx n 5 true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem zrv : zdq 0 10=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem zqa : zdq 10 10=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem zqS : zdq 20 10=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem zqt : zdq 30 10=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem zqn : zdq 40 10=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem zqi : zdq 50 10=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem zqF : zdq 60 10=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem zpT : zdq 70 10=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem zrf : zdq 80 10=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem zqP : zdq 90 10=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem zjy (n L : ℕ) (pos : Bool) (hn : n<100)
    (hL : L=3∨L=5) (hn0 : zbl L pos≤ n) :
    (1-4/(n:ℚ))*zcJ n L pos 0 < zly n L pos := by
  have hq : n/10 < 10 := by omega
  have hb : zdq (n/10*10) 10=true := by
    generalize n/10=i at hq ⊢
    interval_cases i <;> first | exact zrv | exact zqa | exact zqS | exact zqt | exact zqn | exact zqi | exact zqF | exact zpT | exact zrf | exact zqP
  unfold zdq at hb
  have h :=(List.all_eq_true.mp hb) n (List.mem_range'_1.2 (by omega))
  have he : zgx n L pos=true := by
    rcases hL with rfl | rfl <;> cases pos <;> simp_all
  unfold zgx at he
  rw [if_neg (Nat.not_lt_of_ge hn0)] at he
  exact of_decide_eq_true he
end zac
namespace zac
open scoped Polynomial BigOperators
open Polynomial
noncomputable def zfv (n s : ℕ) : ℚ[X] :=
  ∑ k∈Finset.range (min (s+1) 5),C ((s.choose k:ℚ)*(n:ℚ)⁻¹^k)*X^k
noncomputable def zdk (n L : ℕ) (pos : Bool) : ℚ[X] :=
  ∑ j∈Finset.range 3,C (zcJ n L pos j)*X^j
theorem zcQ (ser : ℕ) (c : ℕ → ℚ) (k : ℕ) :
    (∑ j∈Finset.range ser,C (c j)*X^j).coeff k=if k < ser then c k else 0 := by
  classical
  rw [Polynomial.finsetSum_coeff]
  by_cases h : k < ser
  · rw [if_pos h,Finset.sum_eq_single k]
    · simp only [coeff_C_mul_X_pow,if_pos,if_true]
    · intro j _ he
      simp only [coeff_C_mul_X_pow,if_neg he,if_neg he.symm]
    · intro he
      exact (he (Finset.mem_range.mpr h)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j hj
    have e : k≠j := by have :=Finset.mem_range.mp hj;omega
    simp only [coeff_C_mul_X_pow,if_neg e,if_neg e.symm]
theorem znr (b j : ℕ) (c : ℚ) :
    lam b (C c*X^j)=if 2≤ j∧j-2 < b then ((j-2).factorial:ℚ)*c else 0 := by
  classical
  unfold lam
  by_cases h : 2≤ j∧j-2 < b
  · rw [if_pos h,Finset.sum_eq_single (j-2)]
    · have e : j-2+2=j := by omega
      simp only [coeff_C_mul_X_pow,e,if_pos,if_true]
    · intro i _ he
      have e : i+2≠j := by omega
      simp only [coeff_C_mul_X_pow,if_neg e,if_neg e.symm,mul_zero]
    · exact fun he=> (he (Finset.mem_range.mpr h.2)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    have ht :=Finset.mem_range.mp hi
    have e : i+2≠j := by omega
    simp only [coeff_C_mul_X_pow,if_neg e,if_neg e.symm,mul_zero]
theorem zpr (n s : ℕ) (hn : 0 < n) :
    CL (zfv n s) (zay n s) := by
  intro j
  rw [zfv,zcQ,zcg n s j hn]
  split
  · exact le_rfl
  · positivity
theorem zsV (n s : ℕ) : NN (zfv n s) := by
 intro j
 rw [zfv,zcQ]
 split <;> positivity
theorem zor (n L : ℕ) (pos : Bool) (hn : 6≤ n) :
    lam n (zdk n L pos*zfv n (n-zbl L pos))=zly n L pos := by
  classical
  let s :=n-zbl L pos
  unfold zdk zfv zly zpK
  rw [Finset.sum_mul,zrY]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum,zrY,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have J :=Finset.mem_range.mp hj
  have K :=(Finset.mem_range.mp hk).trans_le (min_le_right _ _)
  have e :
      (C (zcJ n L pos j)*X^j)*(C (((n-zbl L pos).choose k:ℚ)*(n:ℚ)⁻¹^k)*X^k)=
      C (zcJ n L pos j*(((n-zbl L pos).choose k:ℚ)*(n:ℚ)⁻¹^k))*X^(k+j) := by
    rw [pow_add]
    simp only [map_mul]
    ring
  rw [e,znr]
  by_cases h : 2≤ k+j
  · rw [if_pos h,if_pos ⟨h, by omega⟩]
    ring
  · rw [if_neg h,if_neg (fun h' => h h'.1),mul_zero]
theorem zoW (n L : ℕ) (pos : Bool) (hn : n<100) (hL : L=3∨L=5)
    (h0 : zbl L pos≤ n) (U : ℚ[X])
    (hz : U.coeff 0=zcJ n L pos 0)
    (hu : CL (zdk n L pos) U)
    (hp : NN (zdk n L pos)) :
    (1-4/(n:ℚ))*U.coeff 0 < lam n (U*zay n (n-zbl L pos)) := by
  have h6 : 6≤ n := by rcases hL with rfl|rfl <;> cases pos <;> simp [zbl] at h0 <;> omega
  rw [hz]
  refine (zjy n L pos hn hL h0).trans_le ?_
  rw [← zor n L pos h6]
  exact zpc n (cl_mul hp (zsV n _) hu (zpr n _ (by omega)))
end zac
namespace zac
open scoped Polynomial BigOperators
open Polynomial
noncomputable def zgK (L : ℕ) (n : ℚ) : ℚ[X] :=
  -X*M L n*(Q3 n-D n^3)
theorem znm (L : ℕ) (n l : ℚ) :
    Wpos L 3 n (1+l)=Wpos L 3 n 1+C l*zgK L n := by
  unfold Wpos zgK
  simp [Q,map_add]
  ring
theorem zqb (L : ℕ) (n : ℚ) : (zgK L n).coeff 0=0 := by
 have hX : constantCoeff (X : ℚ[X])=0 := by change X.coeff 0=0;simp
 change constantCoeff (zgK L n)=0
 simp [zgK,map_neg,map_mul,hX]
theorem zmR (L : ℕ) (n : ℚ) (hL : L=3∨L=5) (hn : (L:ℚ)+4≤ n) :
    0≤(zgK L n).coeff 2 := by
  have E : Q3 n-D n^3=1+C (6-3*n)*X - 3*X^2 := by
    unfold Q3 D
    simp [map_sub,map_mul,Polynomial.C_ofNat]
    ring
  have ME3 : M3 n=C (n^2-3*n+3)+C (2*n-4)*X+X^2 := by
    unfold M3
    simp only [map_add,map_sub,map_mul,map_pow,C_ofNat]
    ring
  have ME5 : M5 n=
      C (n^4-5*n^3+10*n^2-10*n+5)+C (4*n^3-18*n^2+30*n-20)*X+
        C (6*n^2-21*n+21)*X^2+C (4*n-8)*X^3+X^4 := by
    unfold M5
    simp only [map_add,map_sub,map_mul,map_pow,C_ofNat]
    ring
  have mul1 (P Q : ℚ[X]) :
      (P*Q).coeff 1=P.coeff 0*Q.coeff 1+P.coeff 1*Q.coeff 0 := by
    rw [coeff_mul,show Finset.HasAntidiagonal.antidiagonal 1= {(0,1),(1,0)} by decide,Finset.sum_pair (by decide)]
  unfold zgK
  rw [show -X*M L n*(Q3 n-D n^3)= -(X*(M L n*(Q3 n-D n^3))) by ring,coeff_neg,
    show X*(M L n*(Q3 n-D n^3))=X^1*(M L n*(Q3 n-D n^3)) by rw [pow_one],
    show (2:ℕ)=1+1 by rfl,coeff_X_pow_mul,E,mul1]
  rcases hL with rfl | rfl
  · have hr : 0≤ n-7 := by norm_num at hn;linarith
    rw [show M 3 n=M3 n by simp [M],ME3]
    simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow,coeff_one]
    norm_num
    have e : -( (n^2-3*n+3)*(6-3*n)+(2*n-4))=
      3*(n-7)^3+48*(n-7)^2+256*(n-7)+455 := by ring
    have hh : 0≤3*(n-7)^3+48*(n-7)^2+256*(n-7)+455 := by positivity
    linarith
  · have hr : 0≤ n-9 := by norm_num at hn;linarith
    rw [show M 5 n=M5 n by simp [M],ME5]
    simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow,coeff_one]
    norm_num
    have e : -((n^4-5*n^3+10*n^2-10*n+5)*(6-3*n)+(4*n^3-18*n^2+30*n-20))=
      3*(n-9)^5+114*(n-9)^4+1730*(n-9)^3+13104*(n-9)^2+49536*(n-9)+74753 := by ring
    have hh : 0≤3*(n-9)^5+114*(n-9)^4+1730*(n-9)^3+13104*(n-9)^2+49536*(n-9)+74753 := by positivity
    linarith
theorem ziA (L : ℕ) (n l : ℚ) (hL : L=3∨L=5)
    (hn : (L:ℚ)+4≤ n) (hl : 0≤ l) :
    (Wpos L 3 n (1+l)).coeff 0=(Wpos L 3 n 1).coeff 0∧
      (Wpos L 3 n 1).coeff 2≤(Wpos L 3 n (1+l)).coeff 2 := by
  rw [znm]
  simp only [coeff_add,coeff_C_mul,zqb,mul_zero,add_zero,true_and]
  exact le_add_of_nonneg_right (mul_nonneg hl (zmR L n hL hn))
end zac
namespace zac
open scoped Polynomial BigOperators
open Polynomial
set_option maxHeartbeats 1000000 in
theorem znJ (n L j : ℕ) (hL : L=3∨L=5) (hn : L+3≤ n) (hj : j<3) :
    zcJ n L false j=(W0 L 3 n).coeff j := by
  rcases hL with rfl|rfl
  · have hN : (n:ℚ)=6+(n-6:ℕ) := by exact_mod_cast (by omega : n=6+(n-6))
    interval_cases j
    · change zed 0 (↑(n-6))=(W0 3 3 n).coeff 0
      rw [hN]
      exact (zfI 0 (n-6:ℕ)).symm
    · change zfa 0 (↑(n-6))=(W0 3 3 n).coeff 1
      rw [hN]
      exact (zhQ 0 (n-6:ℕ)).symm
    · change zeX 0 (↑(n-6))=(W0 3 3 n).coeff 2
      rw [hN]
      exact (zhD 0 (n-6:ℕ)).symm
  · have hN : (n:ℚ)=8+(n-8:ℕ) := by exact_mod_cast (by omega : n=8+(n-8))
    interval_cases j
    · change zef 0 (↑(n-8))=(W0 5 3 n).coeff 0
      rw [hN]
      exact (zfF 0 (n-8:ℕ)).symm
    · change zeY 0 (↑(n-8))=(W0 5 3 n).coeff 1
      rw [hN]
      exact (zhE 0 (n-8:ℕ)).symm
    · change zfb 0 (↑(n-8))=(W0 5 3 n).coeff 2
      rw [hN]
      exact (zhy 0 (n-8:ℕ)).symm
set_option maxHeartbeats 1000000 in
theorem zop (n L : ℕ) (hL : L=3∨L=5) (hn : L+4≤ n) :
    zcJ n L true 0=(Wpos L 3 n 1).coeff 0∧
      zcJ n L true 1=(((L+4:ℕ):ℚ)-1)/(n:ℚ)*(Wpos L 3 n 1).coeff 0∧
      zcJ n L true 2=(Wpos L 3 n 1).coeff 2 := by
  rcases hL with rfl|rfl
  · have hN : (n:ℚ)=7+(n-7:ℕ) := by exact_mod_cast (by omega : n=7+(n-7))
    have h0 : zcJ n 3 true 0=(Wpos 3 3 n 1).coeff 0 := by
      change zdJ 0 (↑(n-7))=(Wpos 3 3 n 1).coeff 0
      rw [hN]
      simpa only [add_zero,zero_add] using (zfJ 0 (n-7:ℕ)).symm
    have h2 : zcJ n 3 true 2=(Wpos 3 3 n 1).coeff 2 := by
      change zeR 0 (↑(n-7))=(Wpos 3 3 n 1).coeff 2
      rw [hN]
      simpa only [add_zero,zero_add] using (zhw 0 (n-7:ℕ)).symm
    refine ⟨h0,?_,h2⟩
    change ((7:ℚ)-1)/n*zcJ n 3 true 0=_
    rw [h0]
    norm_num
  · have hN : (n:ℚ)=9+(n-9:ℕ) := by exact_mod_cast (by omega : n=9+(n-9))
    have h0 : zcJ n 5 true 0=(Wpos 5 3 n 1).coeff 0 := by
      change zdM 0 (↑(n-9))=(Wpos 5 3 n 1).coeff 0
      rw [hN]
      simpa only [add_zero,zero_add] using (zfH 0 (n-9:ℕ)).symm
    have h2 : zcJ n 5 true 2=(Wpos 5 3 n 1).coeff 2 := by
      change zeP 0 (↑(n-9))=(Wpos 5 3 n 1).coeff 2
      rw [hN]
      simpa only [add_zero,zero_add] using (zhF 0 (n-9:ℕ)).symm
    refine ⟨h0,?_,h2⟩
    change ((9:ℚ)-1)/n*zcJ n 5 true 0=_
    rw [h0]
    norm_num
theorem zno (n L : ℕ) (hL : L=3∨L=5) (hn : L+3≤ n) :
    NN (zdk n L false)∧CL (zdk n L false) (W0 L 3 n)∧
      (zdk n L false).coeff 0=(W0 L 3 n).coeff 0 := by
  let r :=n-(L+3)
  have hn' : n=L+3+r := by dsimp [r];omega
  have hW :=(zgd L n r hn' hL).1
  have hs (j : ℕ) :
      (zdk n L false).coeff j=if j<3 then (W0 L 3 n).coeff j else 0 := by
    rw [zdk,zcQ]
    split
    · exact znJ n L j hL hn ‹_›
    · rfl
  refine ⟨fun j=> ?_,fun j=> ?_, by rw [hs,if_pos (by omega)]⟩
  · rw [hs];split
    · exact hW j
    · norm_num
  · rw [hs];split
    · exact le_rfl
    · exact hW j
theorem zos (n L k : ℕ) (hL : L=3∨L=5) (hn : L+4+k≤ n) :
    NN (zdk n L true)∧CL (zdk n L true) (Wpos L 3 n ((k+1:ℕ):ℚ))∧
      (zdk n L true).coeff 0=(Wpos L 3 n ((k+1:ℕ):ℚ)).coeff 0 := by
  let r :=n-(L+4+k)
  let r0 :=n-(L+4)
  have hr : n=L+4+k+r := by dsimp [r];omega
  have hr0 : n=L+4+0+r0 := by dsimp [r0];omega
  obtain ⟨hW,hM,_⟩ :=zff L n r k hr hL
  have hB :=(zff L n r0 0 hr0 hL).1
  norm_num at hB
  obtain ⟨e0,e1,e2⟩ :=zop n L hL (by omega)
  have hN : ((L:ℚ)+4)≤ n := by exact_mod_cast (by omega : L+4≤ n)
  have hs :=ziA L n k hL hN (by positivity)
  rw [show (1:ℚ)+k=((k+1:ℕ):ℚ) by push_cast;ring] at hs
  have hZ : (n:ℚ)>0 := by exact_mod_cast (by omega : n>0)
  have hL1 : (1:ℚ)≤((L+4:ℕ):ℚ) := by exact_mod_cast (by omega : 1≤ L+4)
  have nh (j : ℕ) (hj : j<3) : 0≤ zcJ n L true j := by
    interval_cases j
    · rw [e0]; exact hB 0
    · rw [e1]; exact mul_nonneg (div_nonneg (sub_nonneg.mpr hL1) hZ.le) (hB 0)
    · rw [e2]; exact hB 2
  have hh (j : ℕ) (hj : j<3) : zcJ n L true j≤(Wpos L 3 n ((k+1:ℕ):ℚ)).coeff j := by
    interval_cases j
    · rw [e0,hs.1]
    · rw [e1,← hs.1,div_mul_eq_mul_div]
      exact (div_le_iff₀ hZ).mpr (by simpa [mul_comm] using hM)
    · rw [e2]; exact hs.2
  refine ⟨fun j=> ?_,fun j=> ?_,?_⟩
  · rw [zdk,zcQ]
    split
    · exact nh j ‹_›
    · norm_num
  · rw [zdk,zcQ]
    split
    · exact hh j ‹_›
    · exact hW j
  · rw [zdk,zcQ,if_pos (by omega),e0,hs.1]
end zac
namespace zac
open scoped Polynomial BigOperators
open Polynomial
theorem zeI (n L : ℕ) (pos : Bool) (hn100 : n<100) (hL : L=3∨L=5)
    (hn0 : zbl L pos≤ n)
    (P S U A : ℚ[X]) (old new c : ℚ) (hc : 0 < c)
    (he : P-S=U*A) (h0 : (P-S).coeff 0=U.coeff 0*c)
    (huc : U.coeff 0=zcJ n L pos 0) (hU : NN U)
    (hLowN : NN (zdk n L pos)) (hLow : CL (zdk n L pos) U)
    (hA : CL (C c*zay n (n-zbl L pos)) A)
    (hclosed : 3*(n:ℚ)*(P-S).coeff 0≤ new-old) :
    eval n n P old < eval n n S new := by
  have hn6 : 6≤ n := by rcases hL with rfl|rfl <;> cases pos <;> simp [zbl] at hn0 <;> omega
  apply zft _ (by positivity) _ _ _ _ _ 3 hclosed
  have H :=zoW n L pos hn100 hL hn0 U huc hLow hLowN
  have G :=cl_mul hU (nn_mul (nn_C c hc.le) (zeW n _ (by omega))) (fun _=> le_rfl) hA
  have ev : U*(C c*zay n (n-zbl L pos))=C c*(U*zay n (n-zbl L pos)) := by ring
  rw [ev] at G
  have G' :=zpc n G
  rw [zet] at G'
  rw [he,show (3+1:ℚ)=4 by norm_num]
  have hh : (U*A).coeff 0=U.coeff 0*c :=he ▸ h0
  rw [hh]
  calc
    _=c*((1-4/(n:ℚ))*U.coeff 0) := by ring
    _ < _ :=lt_of_lt_of_le (mul_lt_mul_of_pos_left H hc) G'
theorem ziQ (L : ℕ) (n l k : ℕ) (hL : L=3∨L=5)
    (hn : n=L+3+l+3*k) (hn100 : n<100) (KB : ℚ) (hKB : KB≤0) :
    let B :=Q3 (n:ℚ)^k
    eval n n (H L n l*Q3 n*B) (zcZ L 3 n l (B.coeff 0) KB) <
      eval n n (H L n (l+3)*B) (zdy L 3 n l (B.coeff 0) KB) := by
  let B :=Q3 (n:ℚ)^k
  let P :=H L n l*Q3 n*B
  let S :=H L n (l+3)*B
  have E : Q3 (n:ℚ)=Q 3 n := by simp [Q]
  have hdiff : P-S=(H L n l*Q3 n-H L n (l+3))*B := by dsimp [P,S];ring
  have hB0 : B.coeff 0=(((n:ℚ)-1)^3+1)^k := by
    have he : constantCoeff (Q3 (n:ℚ))=((n:ℚ)-1)^3+1 := by
      change (Q3 (n:ℚ)).coeff 0=_
      rw [E,zkV 3 n (Or.inl rfl)]
    change constantCoeff (Q3 (n:ℚ)^k)=_
    rw [map_pow,he]
  have hn1 : (1:ℚ) < n := by exact_mod_cast (show 1 < n by omega)
  have h0 : (P-S).coeff 0=(((n:ℚ)-1)^L+1)*((n:ℚ)-1)^l*B.coeff 0 := by
    rw [hdiff,zdN,E,zgL L 3 n l hL (Or.inl rfl)]
  have cs : (3:ℚ)*n*(P-S).coeff 0≤
      zdy L 3 n l (B.coeff 0) KB-zcZ L 3 n l (B.coeff 0) KB := by
    rw [h0]
    apply zgb L 3 n l (B.coeff 0) KB (by omega) hn1.le _ _ hKB
    · have nn : (l:ℚ)+(L:ℚ)+3+3*(k:ℚ)=(n:ℚ) := by exact_mod_cast (by omega : l+L+3+3*k=n)
      rcases hL with rfl|rfl <;> norm_num at* <;> linarith
    · rw [hB0];positivity
  cases l with
  | zero=>
    let U :=W0 L 3 n
    let c :=(((n:ℚ)-1)^3+1)^k
    have hs : n-zbl L false=3*k := by simp [zbl];omega
    have hn6 : zbl L false≤ n := by simp [zbl];omega
    have ⟨nu,cl,hc0⟩ :=zno n L hL (by omega)
    have hUz :=(zgd L n (3*k) (by omega) hL).1
    have de : P-S=U*B := by rw [hdiff,E,ziw]
    have da : (P-S).coeff 0=U.coeff 0*c := by rw [de,zdN,hB0]
    apply zeI n L false hn100 hL hn6 P S U B _ _ c (by positivity) de da
      (znJ n L 0 hL (by omega) (by decide)).symm hUz nu cl _ cs
    rw [hs]
    exact zfk n (by omega) k
  | succ j=>
    let U :=Wpos L 3 n ((j+1:ℕ):ℚ)
    let A :=D (n:ℚ)^j*B
    let c : ℚ :=((n:ℚ)-1)^j*(((n:ℚ)-1)^3+1)^k
    have hs : n-zbl L true=j+3*k := by simp [zbl];omega
    have hn6 : zbl L true≤ n := by simp [zbl];omega
    have ⟨nu,cl,hc0⟩ :=zos n L j hL (by omega)
    have hUz :=(zff L n (3*k) j (by omega) hL).1
    have de : P-S=U*A := by
      rw [hdiff,E,zjS]
      change D n^j*U*B=U*(D n^j*B)
      ring
    have da : (P-S).coeff 0=U.coeff 0*c := by
      rw [de,zdN]
      unfold A
      rw [zdN,hB0]
      have e0 : (D (n:ℚ)^j).coeff 0=((n:ℚ)-1)^j := by
        change constantCoeff (D (n:ℚ)^j)=_
        rw [map_pow]
        congr 1
        change (D (n:ℚ)).coeff 0=_
        simp [D]
      rw [e0]
    have u0 : U.coeff 0=zcJ n L true 0 := by
      rw [← hc0,zdk,zcQ,if_pos (by omega)]
    apply zeI n L true hn100 hL hn6 P S U A _ _ c (by dsimp [c];positivity) de da
      u0 hUz nu cl _ cs
    rw [hs]
    exact zev n j k (by omega)
theorem zkq (L : ℕ) (n l k : ℕ) (hL : L=3∨L=5)
    (hn : n=L+3+l+3*k) (KB : ℚ) (hKB : KB≤0) :
    let B :=Q3 (n:ℚ)^k
    eval n n (H L n l*Q3 n*B) (zcZ L 3 n l (B.coeff 0) KB) <
      eval n n (H L n (l+3)*B) (zdy L 3 n l (B.coeff 0) KB) := by
  by_cases he : n<100
  · exact ziQ L n l k hL hn he KB hKB
  · exact ziW L n l k hL hn (by omega) KB hKB
end zac
namespace zac
open scoped Polynomial BigOperators
open Polynomial zaX
noncomputable def zfx (n : ℚ) : ℚ[X] :=
  C (-n*(n-2)*(n-1))+C (-5*n*(n-2))*X+C (2*n^3-15*n^2+30*n-28)*X^2+
    C ((n-2)*(4*n-15))*X^3+C (2*n-7)*X^4
theorem zoQ (j : ℕ) : let n : ℚ :=(j:ℚ)+6
    H 5 n (j+1)-H 3 n (j+3)=D n^j*zfx n := by
  dsimp only
  unfold H zfx
  rw [show j+1-1=j by omega,show j+3-1=j+2 by omega]
  simp only [Nat.cast_add,map_add,map_ofNat,map_one,pow_add,pow_one]
  unfold Q M Q3 Q5 M3 M5 D
  norm_num
  simp only [map_add,map_sub,map_mul,map_pow,Polynomial.C_ofNat,map_neg,map_one,map_zero]
  ring
theorem znC (j : ℕ) : let n : ℚ :=(j:ℚ)+6
    K 3 n (j+3)-K 5 n (j+1)= -2*n^2*(n^2-2*n-1)*(n-1)^j := by
  dsimp only
  unfold K
  rw [show j+1-1=j by omega,show j+3-1=j+2 by omega]
  simp only [Nat.cast_add,pow_add,pow_one]
  norm_num
  ring
theorem zlT (n j : ℕ) (hn : 2≤ n) :
    D (n:ℚ)^j=C (((n:ℚ)-1)^j)*zay (n-1) j := by
  have N : (2:ℚ)≤ n := by exact_mod_cast hn
  have nz : 0 < (n:ℚ)-1 := by linarith
  have BB : ((n-1:ℕ):ℚ)=(n:ℚ)-1 := by rw [Nat.cast_sub (show 1≤ n by omega),Nat.cast_one]
  have h : D (n:ℚ)=C ((n:ℚ)-1)*(1+C ((n-1:ℕ):ℚ)⁻¹*X) := by
    unfold D
    rw [mul_add,mul_one,← mul_assoc,← C_mul,BB,mul_inv_cancel₀ nz.ne',C_1,one_mul]
  unfold zay
  rw [h,mul_pow,C_pow]
theorem zrc (n : ℚ) : (zfx n).coeff 0= -n*(n-2)*(n-1) := by
 unfold zfx
 norm_num [coeff_add,coeff_C,coeff_C_mul,coeff_X,coeff_X_pow,coeff_C_mul_X_pow]
theorem zis (b : ℕ) (hb : 7≤ b) : (9:ℚ)/4≤ ser b (b-2) := by
 have hbp : (0:ℚ) < b := by exact_mod_cast (show 0 < b by omega)
 have h7 : (7:ℚ)≤ b := by exact_mod_cast hb
 have G : (∑ i∈Finset.range 4,zbj b (b-2) i)≤ ser b (b-2) := by
   unfold ser
   exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
     (fun i _ _=> zcX b (b-2) i)
 refine le_trans ?_ G
 rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
 simp only [Finset.sum_range_zero,zero_add,falling_zero]
 have h1 : (5:ℚ)/7≤ zbj b (b-2) 1 := by
   unfold zbj
   rw [Nat.descFactorial_one,pow_one,Nat.cast_sub (by omega : 2≤ b)]
   apply (le_div_iff₀ hbp).mpr
   linarith
 have h2 : (20:ℚ)/49≤ zbj b (b-2) 2 := by
   have a : (4:ℚ)/7≤((b:ℚ)-3)/b :=(le_div_iff₀ hbp).mpr (by linarith)
   have c : zbj b (b-2) 2=(((b:ℚ)-3)/b)*zbj b (b-2) 1 := by
     have e :=zhg b (b-2) 1 (by omega) (by omega)
     rw [Nat.cast_sub (by omega : 2≤ b)] at e
     field_simp [hbp.ne']
     norm_num at e
     nlinarith
   rw [c]
   have h :=mul_le_mul a h1 (by norm_num : (0:ℚ)≤5/7) (by linarith)
   norm_num at h
   exact h
 have h3 : (60:ℚ)/343≤ zbj b (b-2) 3 := by
   have a : (3:ℚ)/7≤((b:ℚ)-4)/b :=(le_div_iff₀ hbp).mpr (by linarith)
   have c : zbj b (b-2) 3=(((b:ℚ)-4)/b)*zbj b (b-2) 2 := by
     have e :=zhg b (b-2) 2 (by omega) (by omega)
     rw [Nat.cast_sub (by omega : 2≤ b)] at e
     field_simp [hbp.ne']
     norm_num at e
     nlinarith
   rw [c]
   have h :=mul_le_mul a h2 (by norm_num : (0:ℚ)≤20/49) (by linarith)
   norm_num at h
   exact h
 linarith
theorem zhG (n : ℚ) (hn : 8≤ n) :
    0 < n*(n-2)*(n-1)*((1-1/n)-(1-1/(n-1)-((n-2)/(n-1)^2)*(9/4))) -
      2*(n^2-2*n-1) := by
  have hb : 0 < n-1 := by linarith
  apply (mul_pos_iff_of_pos_right hb).mp
  have hne : n≠0 := by linarith
  have he : (n*(n-2)*(n-1)*((1-1/n)-(1-1/(n-1)-((n-2)/(n-1)^2)*(9/4))) -
      2*(n^2-2*n-1))*(n-1)=
      32+20*(n-8)^1+4*(n-8)^2+(1/4:ℚ)*(n-8)^3 := by
    field_simp [hne,hb.ne']
    ring
  rw [he]
  have hr : 0≤ n-8 := by linarith
  positivity
end zac
namespace zac
open scoped Polynomial BigOperators
open Polynomial zaX
theorem znQ (n s t : ℕ) (hn : 0 < n) (h : s≤ t) :
    CL (zay n s) (zay n t) := by
  intro k
  rw [zcg n s k hn,zcg n t k hn]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.choose_le_choose k h)) (by positivity)
theorem zgj (b n j m : ℕ) (hn : 0 < n) :
    0≤ lam b (X^m*zay n j) := by
  have hX : NN ((X:ℚ[X])^m) := by intro i;simp [coeff_X_pow];positivity
  have h :=nn_mul hX (zeW n j hn)
  unfold lam
  exact Finset.sum_nonneg (fun i _=> mul_nonneg (by positivity) (h _))
theorem zmM (n : ℕ) (hn : 8≤ n) :
    -((n:ℚ)*((n:ℚ)-2)*((n:ℚ)-1))*lam n (zay (n-1) (n-1))≤
      lam n (zfx n*zay (n-1) (n-6)) := by
  let b :=n-1
  let j :=n-6
  let v :=(n:ℚ)
  let u0 := -(v*(v-2)*(v-1))
  let u1 := -5*v*(v-2)
  let u2 :=2*v^3-15*v^2+30*v-28
  let u3 :=(v-2)*(4*v-15)
  let u4 :=2*v-7
  have hn8 : (8:ℚ)≤ v := by dsimp [v]; exact_mod_cast hn
  have hb : 0 < b := by dsimp [b];omega
  have hs : j+4≤ n+1 := by dsimp [j];omega
  have h0 : u0≤0 := by
    dsimp [u0]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  have h1 : u1≤0 := by dsimp [u1];nlinarith
  have h2 : 0≤ u1+u2 := by
    let r :=v-8
    have hr : 0≤ r := by dsimp [r];linarith
    have E : u1+u2=2*r^3+28*r^2+104*r+36 := by dsimp [u1,u2,r];ring
    rw [E];positivity
  have h3 : 0≤ u3 := by dsimp [u3]; exact mul_nonneg (by linarith) (by linarith)
  have h4 : 0≤ u4 := by dsimp [u4];linarith
  have eW : zfx n*zay b j=
      C u0*zay b j+C u1*(X*zay b j)+C u2*(X^2*zay b j)+
        C u3*(X^3*zay b j)+C u4*(X^4*zay b j) := by
    unfold zfx
    dsimp only [u0,u1,u2,u3,u4,v]
    ring
  have hm : lam n (zay b j)≤ lam n (zay b b) :=
    zpc n (znQ b j b hb (by dsimp [j,b];omega))
  have H1 : lam n (X*zay b j)≤ ser b j := by
    rw [show X*zay b j=X^1*zay b j by simp,
      zda b j 1 n hb (by omega)]
    exact zrJ b j hb
  have H2 : lam n (X^2*zay b j)=ser b j := by
    rw [zda b j 2 n hb (by omega),lm_two b j hb]
  have H :=mul_le_mul_of_nonpos_left hm h0
  have H' :=mul_le_mul_of_nonpos_left H1 h1
  have hT : 0≤ ser b j :=Finset.sum_nonneg (fun k _=> zcX b j k)
  have f2 :=mul_nonneg h2 hT
  have f3 :=mul_nonneg h3 (zgj n b j 3 hb)
  have f4 :=mul_nonneg h4 (zgj n b j 4 hb)
  change u0*lam n (zay b b)≤ lam n (zfx n*zay b j)
  rw [eW,znh,znh,znh,znh,zet,zet,zet,zet,zet,H2]
  linarith
theorem zlK (n : ℕ) (hn : 8≤ n) :
    lam n (zay (n-1) (n-1))≤
      1-1/((n:ℚ)-1)-(((n:ℚ)-2)/((n:ℚ)-1)^2)*(9/4) := by
  let b :=n-1
  have hb : 7≤ b := by dsimp [b];omega
  have e : lam n (zay b b)=lam b (zay b b) := by
    unfold lam
    rw [show n=b+1 by dsimp [b];omega,Finset.sum_range_succ,
      zcg b b _ (by omega),Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [e,zgl b (by omega)]
  have hT :=zis b hb
  have hp : 0≤((b:ℚ)-1)/(b:ℚ)^2 := by
    have b' : (1:ℚ)≤ b := by exact_mod_cast (by omega : 1≤ b)
    positivity
  have K :=mul_le_mul_of_nonneg_left hT hp
  have hB : (b:ℚ)=(n:ℚ)-1 := by dsimp [b]; exact Nat.cast_sub (by omega)
  rw [hB] at K ⊢
  have he : (n:ℚ)-1-1=(n:ℚ)-2 := by ring
  rw [he] at K ⊢
  rw [← one_div]
  linarith
theorem zhc (j : ℕ) (hj : 2≤ j) :
    let n :=j+6
    eval n n (H 5 n (j+1)) (K 5 n (j+1)) <
      eval n n (H 3 n (j+3)) (K 3 n (j+3)) := by
  dsimp only
  let n :=j+6
  let v : ℚ :=n
  let b : ℚ :=v-1
  have hn : 8≤ n := by dsimp [n];omega
  have hn8 : (8:ℚ)≤ v := by dsimp [v]; exact_mod_cast hn
  have hb : 0 < b := by dsimp [b];linarith
  have e1 : H 5 v (j+1) - H 3 v (j+3)=D v^j*zfx v := by
    dsimp [v,n]
    rw [Nat.cast_add]
    exact zoQ j
  have e2 : K 3 v (j+3) - K 5 v (j+1)= -2*v^2*(v^2-2*v-1)*b^j := by
    dsimp [b,v,n]
    rw [Nat.cast_add]
    exact znC j
  have e3 : D v^j*zfx v=C (b^j)*(zfx v*zay (n-1) (n-6)) := by
    rw [zlT n j (by omega),show n-6=j by dsimp [n];omega]
    change C (b^j)*zay (n-1) j*zfx v=_
    ring
  have H : 0 < eval v n (H 3 v (j+3)) (K 3 v (j+3)) -
      eval v n (H 5 v (j+1)) (K 5 v (j+1)) := by
    rw [zkO,e1,e3,e2,coeff_C_mul,zdN,zrc,
      zcg (n-1) (n-6) 0 (by omega),zet]
    simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,mul_one]
    have H2 :=zmM n hn
    have H3 :=zlK n hn
    have hneg : -(v*(v-2)*(v-1))≤0 := by nlinarith
    have G : -(v*(v-2)*(v-1))*
         (1-1/b-(v-2)/b^2*(9/4))≤ lam n (zfx v*zay (n-1) (n-6)) :=
      (mul_le_mul_of_nonpos_left H3 hneg).trans H2
    have L : 0 < v*(v-2)*b*((1-1/v)-(1-1/b-(v-2)/b^2*(9/4))) - 2*(v^2-2*v-1) :=
      zhG v hn8
    have BP : 0 < b^j := by positivity
    have E3 : -2*v^2*(v^2-2*v-1)*b^j/v^2=b^j*(-2*(v^2-2*v-1)) := by
      field_simp [show v≠0 by linarith] <;> ring
    rw [E3]
    have h :=mul_le_mul_of_nonneg_left G BP.le
    have h' :=mul_pos BP L
    dsimp [b] at*
    rw [← one_div v]
    nlinarith
  exact sub_pos.mp H
end zac
namespace zac
open scoped Polynomial BigOperators
open Polynomial
theorem znf :
    eval 5 5 (H 5 5 0) (K 5 5 0) <
      eval 5 5 (H 3 5 2) (K 3 5 2) := by
  have E : H 5 5 0-H 3 5 2=C (-15:ℚ)*X^0+C (-15:ℚ)*X^1+C (3:ℚ)*X^2+C (3:ℚ)*X^3 := by
    norm_num [H,Q,M,Q3,Q5,M3,M5,D,map_neg,Polynomial.C_ofNat]
    ring
  apply sub_pos.mp
  rw [zkO,E]
  norm_num [K,lam,Finset.sum_range_succ,coeff_add,coeff_C,coeff_X,coeff_X_pow,
    coeff_C_mul,coeff_C_mul_X_pow,Polynomial.C_ofNat]
theorem zmx :
    eval 6 6 (H 5 6 1) (K 5 6 1) <
      eval 6 6 (H 3 6 3) (K 3 6 3) := by
  have E : H 5 6 1-H 3 6 3=C (-120:ℚ)*X^0+C (-120:ℚ)*X^1+C (44:ℚ)*X^2+C (36:ℚ)*X^3+C (5:ℚ)*X^4 := by
    norm_num [H,Q,M,Q3,Q5,M3,M5,D,map_neg,Polynomial.C_ofNat]
    ring
  apply sub_pos.mp
  rw [zkO,E]
  norm_num [K,lam,Finset.sum_range_succ,coeff_add,coeff_C,coeff_X,coeff_X_pow,
    coeff_C_mul,coeff_C_mul_X_pow,Polynomial.C_ofNat]
theorem znk :
    eval 7 7 (H 5 7 2) (K 5 7 2) <
      eval 7 7 (H 3 7 4) (K 3 7 4) := by
  have E : H 5 7 2-H 3 7 4=C (-1260:ℚ)*X^0+C (-1260:ℚ)*X^1+C (623:ℚ)*X^2+C (523:ℚ)*X^3+C (107:ℚ)*X^4+C (7:ℚ)*X^5 := by
    norm_num [H,Q,M,Q3,Q5,M3,M5,D,map_neg,Polynomial.C_ofNat]
    ring
  apply sub_pos.mp
  rw [zkO,E]
  norm_num [K,lam,Finset.sum_range_succ,coeff_add,coeff_C,coeff_X,coeff_X_pow,
    coeff_C_mul,coeff_C_mul_X_pow,Polynomial.C_ofNat]
theorem zlX (n : ℕ) (hn : 5≤ n) :
    eval n n (H 5 n (n-5)) (K 5 n (n-5)) <
      eval n n (H 3 n (n-3)) (K 3 n (n-3)) := by
  by_cases h : n≤7
  · interval_cases n
    · exact znf
    · exact zmx
    · exact znk
  · let j :=n-6
    have hj : 2≤ j := by dsimp [j];omega
    have eN : j+6=n := by dsimp [j];omega
    have el : j+1=n-5 := by omega
    have el' : j+3=n-3 := by omega
    have hh :=zhc j hj
    rw [eN,el,el'] at hh
    exact hh
end zac
namespace zac
open scoped Polynomial BigOperators
open Polynomial zaX
abbrev Block :=ℚ[X] × ℚ
noncomputable def zaH (p q : Block) : Block :=
  (p.1*q.1,p.2*q.1.coeff 0+p.1.coeff 0*q.2)
theorem zgJ (p q r : Block) :
    zaH (zaH p q) r=zaH p (zaH q r) := by
  apply Prod.ext
  · exact mul_assoc _ _ _
  · simp only [zaH,mul_coeff_zero];ring
theorem zpW (p q : Block) : zaH p q=zaH q p := by
 apply Prod.ext
 · exact mul_comm _ _
 · simp only [zaH];ring
noncomputable def zer : Block :=(1,0)
@[simp] theorem joinBlock_neutral (p : Block) : zaH p zer=p := by
  apply Prod.ext <;> simp [zaH,zer]
noncomputable def zcr (r : ℕ) (n : ℚ) : Block :=
  (Q r n,-(r:ℚ)*n)
noncomputable def zdi (L : ℕ) (n : ℚ) (l : ℕ) : Block :=
  (H L n l,K L n l)
noncomputable def zeD (n : ℚ) : ℕ → Block
  | 0=> zer
  | k+1=> zaH (zcr 3 n) (zeD n k)
noncomputable def zcR (n : ℚ) (k : ℕ) : ℕ → Block
  | 0=> zeD n k
  | j+1=> zaH (zcr 5 n) (zcR n k j)
noncomputable def zix (L n l k j : ℕ) : ℚ :=
  let p :=zaH (zdi L n l) (zcR n k j)
  eval n n p.1 p.2
theorem zns (n : ℕ) (hn : 3≤ n) : NN (Q3 n) := by
 have N : (3:ℚ)≤ n := by exact_mod_cast hn
 have hN : 0≤(n:ℚ)-1 := by linarith
 have hp : 0≤((n:ℚ)-1)^3+1 := by positivity
 have first :=nn_mul (nn_C _ hp) (zeW n 3 (by omega))
 exact fun j=> (first j).trans (zgk n hn j)
theorem zoZ (t : ℚ) :
    Q5 (t+5)=
    C (1025+1280*t+640*t^2+160*t^3+20*t^4+t^5)+
    C (1025+1075*t+425*t^2+75*t^3+5*t^4)*X+
    C (450+375*t+105*t^2+10*t^3)*X^2+
    C (110+65*t+10*t^2)*X^3+C (15+5*t)*X^4+X^5 := by
  unfold Q5
  simp only [map_add,map_sub,map_mul,map_pow,C_ofNat,map_one]
  ring
set_option maxHeartbeats 1200000 in
theorem znw (n : ℚ) (hn : 5≤ n) : NN (Q5 n) := by
 rw [show n=(n-5)+5 by ring,zoZ]
 have H : 0≤ n-5 := by linarith
 intro j
 simp only [coeff_add,coeff_C,coeff_C_mul,coeff_X,coeff_X_pow]
 split_ifs <;> positivity
def zig (b : Block) : Prop :=
  NN b.1∧0 < b.1.coeff 0∧b.2≤0
theorem zrV {p q : Block} (hp : zig p) (hq : zig q) :
    zig (zaH p q) := by
  refine ⟨nn_mul hp.1 hq.1,?_,?_⟩
  · change 0<(p.1*q.1).coeff 0
    rw [mul_coeff_zero]; exact mul_pos hp.2.1 hq.2.1
  · exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hp.2.2 hq.2.1.le)
      (mul_nonpos_of_nonneg_of_nonpos hp.2.1.le hq.2.2)
theorem zrj (R n : ℕ) (hn : 3≤ n) (hR : R=3∨(R=5∧5≤ n)) :
    zig (zcr R n) := by
  have HR : R=3∨R=5 :=hR.imp_right And.left
  have N : (3:ℚ)≤ n := by exact_mod_cast hn
  have np : 0≤(n:ℚ)-1 := by linarith
  refine ⟨?_,?_,?_⟩
  · rcases hR with rfl|⟨rfl,hn5⟩
    · simpa [zcr,Q] using zns n hn
    · simpa [zcr,Q] using znw (n:ℚ) (by exact_mod_cast hn5)
  · change 0<(Q R n).coeff 0
    rw [zkV R n HR]
    positivity
  · dsimp [zcr]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg R)) (Nat.cast_nonneg n)
theorem zsj (n : ℕ) (hn : 3≤ n) (k : ℕ) : zig (zeD n k) := by
 induction k with
 | zero=>
   exact ⟨fun j=> by simp [zeD,zer,coeff_one];positivity,
     by simp [zeD,zer], by simp [zeD,zer]⟩
 | succ k ih=> exact zrV (zrj 3 n hn (Or.inl rfl)) ih
theorem zsr (n : ℕ) (hn : 5≤ n) (k j : ℕ) : zig (zcR n k j) := by
 induction j with
 | zero=> exact zsj n (by omega) k
 | succ j ih=> exact zrV (zrj 5 n (by omega) (Or.inr ⟨rfl,hn⟩)) ih
theorem zsP (n : ℚ) (k : ℕ) : (zeD n k).1=Q3 n^k := by
 induction k with
 | zero=> rfl
 | succ k ih=>
   change Q 3 n*(zeD n k).1=_
   rw [ih,pow_succ',Q,if_pos rfl]
theorem zmk {L R : ℕ} (n : ℕ) (l : ℕ) (B : Block)
    (hL : L=3∨L=5) (hR : R=3∨R=5) :
    zaH (zdi L n l) (zaH (zcr R n) B)=
      (H L n l*Q R n*B.1,zcZ L R n l (B.1.coeff 0) B.2)∧
    zaH (zdi L n (l+R)) B=
      (H L n (l+R)*B.1,zdy L R n l (B.1.coeff 0) B.2) := by
  rw [← zgJ]
  constructor
  · apply Prod.ext
    · rfl
    · simp only [zaH,zdi,zcr,mul_coeff_zero,zkV R _ hR,
        zpb L _ l hL,zcZ]
      ring
  · apply Prod.ext
    · rfl
    · simp [zaH,zdi,zdy,zpb L _ (l+R) hL]
theorem zmS (L n l k j : ℕ) (hL : L=3∨L=5)
    (hn : n=L+l+3*k+5*(j+1)) :
    zix L n l k (j+1) < zix L n (l+5) k j := by
  let B :=zcR (n:ℚ) k j
  have G :=zsr n (by omega) k j
  obtain ⟨F,H'⟩ :=zmk (R:=5) n l B hL (Or.inr rfl)
  unfold zix
  dsimp only [zcR]
  change eval n n (zaH (zdi L n l) (zaH (zcr 5 n) B)).1
      (zaH (zdi L n l) (zaH (zcr 5 n) B)).2 <
    eval n n (zaH (zdi L n (l+5)) B).1 (zaH (zdi L n (l+5)) B).2
  rw [F,H']
  have le : (L:ℚ)+5+l≤ n := by exact_mod_cast (show L+5+l≤ n by omega)
  exact zlR L n l n B.1 B.2 hL le (by omega) G.1 G.2.1 G.2.2
theorem zlN (L n l k : ℕ) (hL : L=3∨L=5)
    (hn : n=L+l+3*(k+1)) :
    zix L n l (k+1) 0 < zix L n (l+3) k 0 := by
  let B :=zeD (n:ℚ) k
  have N : 3≤ n := by omega
  have G :=zsj n N k
  obtain ⟨F,H'⟩ :=zmk (R:=3) n l B hL (Or.inl rfl)
  change eval n n (zaH (zdi L n l) (zaH (zcr 3 n) B)).1
      (zaH (zdi L n l) (zaH (zcr 3 n) B)).2 <
    eval n n (zaH (zdi L n (l+3)) B).1 (zaH (zdi L n (l+3)) B).2
  rw [F,H']
  have p : B.1=Q3 (n:ℚ)^k :=zsP n k
  rw [p]
  exact zkq L n l k hL (by omega) B.2 G.2.2
theorem profile_bound (L n l k j : ℕ) (hL : L=3∨L=5)
    (hn : n=L+l+3*k+5*j) :
    zix L n l k j≤ eval n n (H 3 n (n-3)) (K 3 n (n-3)) := by
  induction j generalizing l with
  | succ j ih=>
    exact (zmS L n l k j hL hn).le.trans (ih (l+5) (by omega))
  | zero=>
    induction k generalizing l with
    | succ k ih=>
      exact (zlN L n l k hL (by omega)).le.trans (ih (l+3) (by omega))
    | zero=>
      have el : l=n-L := by omega
      simp only [zix,zcR,zeD,joinBlock_neutral,zdi,el]
      rcases hL with rfl|rfl
      · exact le_rfl
      · exact (zlX n (by omega)).le
end zac
namespace zbx
open Function
variable {V : Type*}
def zdo (h : V → V) (x : V) : Set V :=Set.range (fun j : ℕ=> h^[j] x)
theorem zhp (h : V → V) (x : V) (hx : x∈periodicPts h)
    (y : V) (hy : y∈zdo h x) : zdo h x=zdo h y := by
  obtain ⟨j,rfl⟩ :=hy
  obtain ⟨d,hd,ep⟩ :=hx
  have hpos : j≤ d*j :=Nat.le_mul_of_pos_left _ hd
  have rev : h^[d*j-j] (h^[j] x)=x := by
    rw [← iterate_add_apply,show d*j-j+j=d*j by omega]
    exact (ep.mul_const j).eq
  ext z
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k+(d*j-j), by dsimp only;rw [iterate_add_apply,rev]⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k+j,iterate_add_apply h k j x⟩
theorem znI [Finite V] (h : V → V) (inj : Set.InjOn h (Set.range h))
    (x : V) (hx : x∈Set.range h) : x∈periodicPts h := by
  let f : Set.range h → Set.range h :=fun y=> ⟨h y,⟨y,rfl⟩⟩
  have hf : Injective f :=fun a b e=> Subtype.ext (inj a.2 b.2 (congrArg Subtype.val e))
  obtain ⟨n,hn,he⟩ :=hf.mem_periodicPts ⟨x,hx⟩
  have semi : Semiconj (Subtype.val : Set.range h → V) f h :=fun _=> rfl
  exact ⟨n,hn,he.map semi⟩
end zbx
namespace zbx
open Function
variable {V : Type*}
noncomputable def zsv (h : V → V) (x : V) (pos : 0 < minimalPeriod h x) :
    Fin (minimalPeriod h x) ≃ zdo h x := by
  classical
  refine Equiv.ofBijective (fun j=> ⟨h^[j.val] x,⟨j.val,rfl⟩⟩) ⟨?_,?_⟩
  · intro i j eq
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp
      (congrArg Subtype.val eq))
  · rintro ⟨y,⟨k,he⟩⟩
    exact ⟨⟨k%minimalPeriod h x,Nat.mod_lt _ pos⟩,
      Subtype.ext ((iterate_mod_minimalPeriod_eq (f:=h) (x:=x) (n:=k)).trans he)⟩
end zbx
namespace zbx
open Function
universe u
def zgO (r : ℕ) (i : Fin (r+1)) : Fin (r+1) :=
  ⟨(i.val+1) % (r+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
theorem zpm {V : Type u} (h : V → V) (x : V) (r : ℕ)
    (he : minimalPeriod h x=r+1) :
    ∃ e : Fin (r+1) ≃ zdo h x,
      Semiconj (fun i=> (e i : V)) (zgO r) h∧((e 0 : V)=x) := by
  have pos : 0 < minimalPeriod h x := by omega
  let e :=(finCongr he.symm).trans (zsv h x pos)
  have val (j : Fin (r+1)) : (e j : V)=h^[j.val] x :=rfl
  refine ⟨e,?_,val 0⟩
  intro j
  simp only [val]
  change h^[(j.val+1)%(r+1)] x=h (h^[j.val] x)
  rw [show (j.val+1)%(r+1)=(j.val+1)%minimalPeriod h x from congrArg (fun t=> (j.val+1)%t) he.symm,
    iterate_mod_minimalPeriod_eq,iterate_succ_apply']
theorem zeG {V W : Type*} {f : V → V} {g : W → W} {e : V → W}
    (ei : Injective e) (es : Semiconj e f g) (x : V) :
    minimalPeriod f x=minimalPeriod g (e x) := by
  apply Nat.dvd_antisymm
  · apply (isPeriodicPt_iff_minimalPeriod_dvd).mp
    have H :=iterate_minimalPeriod (f:=g) (x:=e x)
    change f^[minimalPeriod g (e x)] x=x
    apply ei
    rw [es.iterate_right _ x,H]
  · apply (isPeriodicPt_iff_minimalPeriod_dvd).mp
    change g^[minimalPeriod f x] (e x)=e x
    rw [← es.iterate_right _ x,iterate_minimalPeriod]
def zcd : List ℕ → Type
  | [] => Empty
  | r::rs=> Fin (r+1) ⊕ zcd rs
def zfK : (rs : List ℕ) → zcd rs → zcd rs
  | [],x=> x
  | r::rs,x=> Sum.map (zgO r) (zfK rs) x
instance zrO (rs : List ℕ) : Fintype (zcd rs) :=
  match rs with
  | [] => inferInstanceAs (Fintype Empty)
  | r::rs=>
    letI : Fintype (zcd rs) :=zrO rs
    inferInstanceAs (Fintype (Fin (r+1) ⊕ zcd rs))
instance zsm (rs : List ℕ) : DecidableEq (zcd rs) :=
  match rs with
  | [] => inferInstanceAs (DecidableEq Empty)
  | r::rs=>
    letI : DecidableEq (zcd rs) :=zsm rs
    inferInstanceAs (DecidableEq (Fin (r+1) ⊕ zcd rs))
theorem zha {V : Type u} (h : V → V) (x : V)
    (hx : x∈periodicPts h) (all : ∀ y,y∈periodicPts h) :
    Set.MapsTo h (zdo h x)ᶜ (zdo h x)ᶜ := by
  intro y out H
  have A :=zhp h x hx (h y) H
  have B :=zhp h y (all y) (h y) ⟨1,rfl⟩
  exact out ((B.trans A.symm) ▸ (show y∈zdo h y from ⟨0,rfl⟩))
set_option maxHeartbeats 1100000 in
theorem zsa {V : Type u} [Fintype V] (h : V → V)
    (per : ∀ x,minimalPeriod h x=3∨minimalPeriod h x=5) :
    ∃ rs : List ℕ,(∀ r∈rs,r=2∨r=4)∧
      ∃ e : zcd rs ≃ V,Semiconj e (zfK rs) h := by
  classical
  let P (m : ℕ) := ∀ (U : Type u) [Fintype U] (g : U → U),
    Fintype.card U=m → (∀ x,minimalPeriod g x=3∨minimalPeriod g x=5) → 
    ∃ rs : List ℕ,(∀ r∈rs,r=2∨r=4)∧
      ∃ e : zcd rs ≃ U,Semiconj e (zfK rs) g
  have T (m : ℕ) : P m := by
    induction m using Nat.strong_induction_on with
    | _ m ih=>
      intro U Ufin g card period
      rcases isEmpty_or_nonempty U with iz|nz
      · letI :=iz
        exact ⟨[], by simp,Equiv.equivOfIsEmpty Empty U,fun y=> y.elim⟩
      · obtain ⟨x⟩ :=nz
        let r :=minimalPeriod g x-1
        have rr : r=2∨r=4 := by
          dsimp [r]
          rcases period x with E|E <;> simp [E]
        have he : minimalPeriod g x=r+1 := by
          dsimp [r]
          rcases period x with E|E <;> omega
        let S :=zdo g x
        have L : Set.MapsTo g S S := by
          rintro _ ⟨j,rfl⟩
          exact ⟨j+1,iterate_succ_apply' g j x⟩
        have H (y : U) : y∈periodicPts g :=minimalPeriod_pos_iff_mem_periodicPts.mp
          (by rcases period y with E|E <;> omega)
        have R : Set.MapsTo g Sᶜ Sᶜ :=zha g x (H x) H
        let g' : (Sᶜ : Set U) → (Sᶜ : Set U) :=R.restrict
        have sem : Semiconj (Subtype.val : (Sᶜ : Set U) → U) g' g :=fun _=> rfl
        have rp (y : (Sᶜ : Set U)) : minimalPeriod g' y=3∨minimalPeriod g' y=5 := by
          rw [zeG Subtype.val_injective sem]
          exact period y
        letI : Fintype (Sᶜ : Set U) :=Fintype.ofFinite _
        have lt : Fintype.card (Sᶜ : Set U) < m := by
          rw [← card]
          exact Fintype.card_subtype_lt (x:=x) (fun N=> N ⟨0,rfl⟩)
        obtain ⟨rs,rsGood,E,eSem⟩ :=ih _ lt _ g' rfl rp
        obtain ⟨C,cSem,c0⟩ :=zpm g x r he
        let e : zcd (r::rs) ≃ U :=(Equiv.sumCongr C E).trans (Equiv.Set.sumCompl S)
        refine ⟨r::rs,?_,e,?_⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl|rr'
          · exact rr
          · exact rsGood _ rr'
        · rintro (i|i)
          · exact cSem i
          · exact congrArg Subtype.val (eSem i)
  exact T _ V h rfl per
end zbx
namespace zbx
open Function
universe u
def zpz (r l : ℕ) :=Fin (r+1) ⊕ Fin l
def hubMap (r l : ℕ) : zpz r l → zpz r l :=
  Sum.elim (Sum.inl ∘ zgO r) (fun _=> Sum.inl 0)
set_option maxHeartbeats 1200000 in
theorem stable_decompose {V : Type u} [Fintype V] [Nonempty V] (h : V → V) (b0 : V)
    (inj : Set.InjOn h (Set.range h)) (conc : ∀ x∉Set.range h,h x=b0)
    (small : ∀ x∈Set.range h,minimalPeriod h x=2∨minimalPeriod h x=3∨minimalPeriod h x=5)
    (onlyPair : ∀ q∈Set.range h,minimalPeriod h q=2 → ∀ x∈Set.range h,x=q∨x=h q) :
    ∃ (r l : ℕ) (rs : List ℕ),(r=1∨r=2∨r=4)∧(∀ j∈rs,j=2∨j=4)∧(r=1 → rs=[])∧
      ∃ e : zpz r l ⊕ zcd rs ≃ V,Semiconj e (Sum.map (hubMap r l) (zfK rs)) h := by
  classical
  have chooseHub : ∃ b∈Set.range h, ∀ x∉Set.range h,h x=b := by
    by_cases H : b0∈Set.range h
    · exact ⟨b0,H,conc⟩
    · let x : V :=Classical.choice inferInstance
      exact ⟨h x,⟨x,rfl⟩,fun y hy=> False.elim (H ((conc y hy) ▸ ⟨y,rfl⟩))⟩
  obtain ⟨b,hb,hub⟩ :=chooseHub
  let O :=zdo h b
  let S : Set V := {x | x∈O∨x∉Set.range h}
  have ocl : Set.MapsTo h O O := by
    rintro _ ⟨j,rfl⟩
    exact ⟨j+1,iterate_succ_apply' h j b⟩
  have Rge (x : V) (hx : x∈O) : x∈Set.range h := by
    obtain ⟨j,rfl⟩ :=hx
    cases j with
    | zero=> exact hb
    | succ j=> exact ⟨h^[j] b,(iterate_succ_apply' h j b).symm⟩
  have L : Set.MapsTo h S S := by
    intro x hx
    change x∈O∨x∉Set.range h at hx
    change h x∈O∨h x∉Set.range h
    exact Or.inl (hx.elim (fun R=> ocl R) (fun N=> (hub x N).symm ▸ (show b∈O from ⟨0,rfl⟩)))
  have R : Set.MapsTo h Sᶜ Sᶜ := by
    intro x hx H
    change h x∈O∨h x∉Set.range h at H
    have xR : x∈Set.range h := by by_contra N; exact hx (Or.inr N)
    rcases H with HO|HN
    · have a :=zhp h b (znI h inj b hb) (h x) HO
      have c :=zhp h x (znI h inj x xR) (h x) ⟨1,rfl⟩
      apply hx
      left
      change x∈zdo h b
      exact (c.trans a.symm) ▸ (show x∈zdo h x from ⟨0,rfl⟩)
    · exact HN ⟨x,rfl⟩
  let hS : S → S :=L.restrict
  let hR : (Sᶜ : Set V) → (Sᶜ : Set V) :=R.restrict
  have tR : Semiconj (Subtype.val : (Sᶜ : Set V) → V) hR h :=fun _=> rfl
  let r :=minimalPeriod h b-1
  have rh : minimalPeriod h b=r+1 := by
    dsimp [r]
    rcases small b hb with H|H|H <;> omega
  have rSmall : r=1∨r=2∨r=4 := by
    dsimp [r]
    rcases small b hb with H|H|H <;> simp [H]
  have r2 (x : (Sᶜ : Set V)) (hx : minimalPeriod h x=2) : False := by
    have xR : (x:V)∈Set.range h := by by_contra e; exact x.2 (Or.inr e)
    have bb :=onlyPair x xR hx b hb
    have ox : (x:V)∈O := by
      rcases bb with E|E
      · exact ⟨0,E⟩
      · refine ⟨1,?_⟩
        have ret :=iterate_minimalPeriod (f:=h) (x:=(x:V))
        rw [hx] at ret
        change h^[1] b=(x:V)
        rw [iterate_one,E]
        exact ret
    exact x.2 (Or.inl ox)
  have rightPer (x : (Sᶜ : Set V)) : minimalPeriod hR x=3∨minimalPeriod hR x=5 := by
    rw [zeG Subtype.val_injective tR]
    have xR : (x:V)∈Set.range h := by by_contra e; exact x.2 (Or.inr e)
    exact (small _ xR).resolve_left (r2 x)
  letI : Fintype (Sᶜ : Set V) :=Fintype.ofFinite _
  obtain ⟨rs,rsSmall,eR,eRS⟩ :=zsa hR rightPer
  have hPair (hr : r=1) : rs=[] := by
    have hp : minimalPeriod h b=2 := by omega
    have empty : IsEmpty (Sᶜ : Set V) :=⟨fun x=> by
      have xR : (x:V)∈Set.range h := by by_contra e; exact x.2 (Or.inr e)
      rcases onlyPair b hb hp x xR with E|E
      · exact x.2 (Or.inl ⟨0,E.symm⟩)
      · exact x.2 (Or.inl ⟨1,E.symm⟩)⟩
    cases rs with
    | nil=> rfl
    | cons x xs=> exact False.elim (empty.false (eR (Sum.inl 0)))
  let OS : Set S := {x | (x:V)∈O}
  let eO : O ≃ OS :=
    {toFun :=fun x=> ⟨⟨x,Or.inl x.2⟩,x.2⟩
     invFun :=fun x=> ⟨x.1,x.2⟩
     left_inv :=fun _=> rfl
     right_inv :=fun _=> rfl}
  letI : Fintype (OSᶜ : Set S) :=Fintype.ofFinite _
  let l :=Fintype.card (OSᶜ : Set S)
  let eL : Fin l ≃ (OSᶜ : Set S) :=(Fintype.equivFin _).symm
  obtain ⟨eC,hC,hC0⟩ :=zpm h b r rh
  let eH : zpz r l ≃ S :=
    (Equiv.sumCongr (eC.trans eO) eL).trans (Equiv.Set.sumCompl OS)
  have hH : Semiconj eH (hubMap r l) hS := by
    rintro (i|j)
    · exact Subtype.ext (hC i)
    · apply Subtype.ext
      change (eC 0 : V)=h (eL j : S).val
      rw [hC0]
      have U :=(eL j : S).2
      have outside : (eL j : S).val∉O :=(eL j).2
      exact (hub _ (U.resolve_left outside)).symm
  let e : zpz r l ⊕ zcd rs ≃ V :=
    (Equiv.sumCongr eH eR).trans (Equiv.Set.sumCompl S)
  refine ⟨r,l,rs,rSmall,rsSmall,hPair,e,?_⟩
  rintro (i|j)
  · exact congrArg Subtype.val (hH i)
  · exact congrArg Subtype.val (eRS j)
end zbx
namespace zfZ
open Function Polynomial zae zac zad
open scoped Polynomial BigOperators
noncomputable def zdK {V : Type*} [Fintype V] [DecidableEq V] (n : ℚ) (f : V → V) : Block :=
  (zaQ n f,zaM n f)
theorem zmc {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (n : ℚ) (f : V → V) (g : W → W) :
    zdK n (Sum.map f g)=zaH (zdK n f) (zdK n g) := by
  exact Prod.ext (zrr n f g) (zpi n f g)
theorem zgg (n : ℚ) (hn : n≠0) (r : ℕ) (hr : r=2∨r=4) :
    zdK n (rot r)=zcr (r+1) n := by
  rcases hr with rfl|rfl
  · apply Prod.ext
    · change zaQ n (rot 2)=Q 3 n
      rw [Q,if_pos rfl]
      change zaQ n (OpenMasks.rot 2)=Q3 n
      rw [OpenMasks.zrT n hn]
      simp [Q3,C_ofNat]
    · exact ScalarMasks.zqD n
  · apply Prod.ext
    · change zaQ n (rot 4)=Q 5 n
      rw [Q,if_neg (by decide)]
      change zaQ n (OpenMasks.rot 4)=Q5 n
      rw [OpenMasks.zrE n hn]
      simp [Q5,C_ofNat]
    · exact ScalarMasks.zpR n
theorem zlI (n : ℚ) (hn : n≠0) (r : ℕ) (hr : r=2∨r=4) :
    zbu n (rot r) 0=M (r+1) n∧zaO n (rot r) 0= -n := by
  rcases hr with rfl|rfl
  · refine ⟨?_,zlJ n⟩
    change zbu n (rot 2) 0=M 3 n
    rw [M,if_pos rfl]
    change zbu n (MarkedMasks.rot 2) 0=M3 n
    rw [MarkedMasks.zqW n hn]
    simp [M3,C_ofNat]
  · refine ⟨?_,zlZ n⟩
    change zbu n (rot 4) 0=M 5 n
    rw [M,if_neg (by decide)]
    change zbu n (MarkedMasks.rot 4) 0=M5 n
    rw [MarkedMasks.zqA n hn]
    simp [M5,C_ofNat]
theorem graphBlock_fan (n : ℚ) (hn : n≠0) (r l : ℕ) (hr : r=2∨r=4) :
    zdK n (fanMap (rot r) 0 l)=zdi (r+1) n l := by
  obtain ⟨O,S⟩ :=zko n hn (rot r) 0 l
  obtain ⟨MM,CMM⟩ :=zlI n hn r hr
  have pp :=congrArg Prod.fst (zgg n hn r hr)
  have kk :=congrArg Prod.snd (zgg n hn r hr)
  change zaQ n (rot r)=Q (r+1) n at pp
  change zaM n (rot r)=-(↑(r+1):ℚ)*n at kk
  have Dn : zae.factor n 1-1=D n := by
    unfold zae.factor D
    simp only [map_one,one_mul,map_sub]
    ring
  apply Prod.ext
  · change zaQ n (fanMap (rot r) 0 l)=H (r+1) n l
    rw [O,pp,MM,Dn]
    unfold H
    rfl
  · change zaM n (fanMap (rot r) 0 l)=K (r+1) n l
    rw [S,kk,CMM]
    unfold K
    ring
theorem zoP (n : ℚ) (f : Empty → Empty) : zdK n f=zer := by
 classical
 have forest (g : Empty → Empty) : zav g :=fun x=> x.elim
 apply Prod.ext
 · change zaQ n f=1
   unfold zaQ
   rw [Fintype.sum_unique]
   have e : (default : Finset Empty)= ∅ :=Subsingleton.elim _ _
   rw [e]
   simp only [Finset.card_empty,pow_zero,map_one,one_mul]
   rw [zas,dif_pos (forest _)]
   simp [zbJ]
 · change zaM n f=0
   unfold zaM
   simp_rw [ScalarMasks.zak n _ (forest _),mul_zero]
   simp
open zbx
theorem zrz (n : ℚ) (k j : ℕ) :
    zaH (zcr 3 n) (zcR n k j)=zcR n (k+1) j := by
  induction j with
  | zero=> rfl
  | succ j ih=>
    change zaH _ (zaH (zcr 5 n) _)=zaH (zcr 5 n) _
    rw [← zgJ,zpW (zcr 3 n),zgJ,ih]
theorem cycle_list_block (n : ℚ) (hn : n≠0) (rs : List ℕ) (h : ∀ r∈rs,r=2∨r=4) :
    zdK n (zfK rs)=zcR n (rs.count 2) (rs.count 4) := by
  induction rs with
  | nil=> exact zoP n _
  | cons r rs ih=>
    have hr :=h r (by simp)
    have hs :=ih (fun x hx=> h x (by simp [hx]))
    change zdK n (Sum.map (rot r) (zfK rs))=_
    rw [zmc,zgg n hn r hr,hs]
    rcases hr with rfl|rfl
    · simp only [List.count_cons_self,List.count_cons_of_ne (by decide : 2≠4)]
      exact zrz n _ _
    · simp only [List.count_cons_self,List.count_cons_of_ne (by decide : 4≠2)]
      rfl
theorem zjY (rs : List ℕ) (h : ∀ r∈rs,r=2∨r=4) :
    Fintype.card (zcd rs)=3*rs.count 2+5*rs.count 4 := by
  induction rs with
  | nil=> rfl
  | cons r rs ih=>
    have hr :=h r (by simp)
    have hs :=ih (fun x hx=> h x (by simp [hx]))
    change Fintype.card (Fin (r+1) ⊕ zcd rs)=_
    rw [Fintype.card_sum,Fintype.card_fin,hs]
    rcases hr with rfl|rfl <;>
      simp only [List.count_cons_self,List.count_cons_of_ne (by decide : 2≠4),
        List.count_cons_of_ne (by decide : 4≠2)] <;> omega
theorem fan_with_cycles_profile (r l : ℕ) (rs : List ℕ) (hr : r=2∨r=4)
    (rsSmall : ∀ j∈rs,j=2∨j=4) :
    let n :=Fintype.card (zdc (Fin (r+1)) l ⊕ zcd rs)
    let p :=Sum.map (fanMap (rot r) 0 l) (zfK rs)
    tally n n (zaQ n p) (zaM n p)=zix (r+1) n l (rs.count 2) (rs.count 4) := by
  intro n p
  have N : n=(r+1)+l+3*rs.count 2+5*rs.count 4 := by
    dsimp [n]
    rw [Fintype.card_sum,zpa,Fintype.card_fin,zjY rs rsSmall]
    omega
  have hn : (n:ℚ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have G : zdK n p=
      zaH (zdi (r+1) n l) (zcR n (rs.count 2) (rs.count 4)) := by
    dsimp only [p]
    rw [zmc,graphBlock_fan n hn r l hr,cycle_list_block n hn rs rsSmall]
  change zac.eval n n (zdK n p).1 (zdK n p).2=
    zac.eval n n
      (zaH (zdi (r+1) n l) (zcR n (rs.count 2) (rs.count 4))).1
      (zaH (zdi (r+1) n l) (zcR n (rs.count 2) (rs.count 4))).2
  rw [G]
end zfZ
namespace zcb
open Function
open zae zad
def zpI {V : Type*} (f : V → V) (a : V) (l : ℕ) : V ⊕ Fin l → V ⊕ Fin l :=
  Sum.elim (Sum.inl ∘ f) (fun _=> Sum.inl a)
def zcp (V : Type*) : (l : ℕ) → zdc V l ≃ V ⊕ Fin l
  | 0=> (Equiv.sumEmpty V (Fin 0)).symm
  | l+1=>
    ((Equiv.sumCongr (zcp V l) finOneEquiv.symm).trans (Equiv.sumAssoc V (Fin l) (Fin 1))).trans
      (Equiv.sumCongr (Equiv.refl V) (finSumFinEquiv (m:=l) (n:=1)))
theorem zll {V : Type*} (l : ℕ) (x : zdc V l) :
    zcp V (l+1) (Sum.inl x)=Sum.map id Fin.castSucc (zcp V l x) := by
  change (Equiv.sumCongr (Equiv.refl V) (finSumFinEquiv (m:=l) (n:=1)))
    (Equiv.sumAssoc V (Fin l) (Fin 1) (Sum.inl (zcp V l x)))=
      Sum.map id Fin.castSucc (zcp V l x)
  cases zcp V l x <;> rfl
theorem zqT {V : Type*} (a : V) (l : ℕ) :
    zcp V l (fanHub a l)=Sum.inl a := by
  induction l with
  | zero=> rfl
  | succ l ih=>
    change zcp V (l+1) (Sum.inl (fanHub a l))=_
    rw [zll,ih]
    rfl
theorem zmI {V : Type*} (f : V → V) (a : V) (l : ℕ) :
    Semiconj (zcp V l) (fanMap f a l) (zpI f a l) := by
  induction l with
  | zero=> intro x;rfl
  | succ l ih=>
    rintro (x|u)
    · change zcp V (l+1) (Sum.inl (fanMap f a l x))=
        zpI f a (l+1) (zcp V (l+1) (Sum.inl x))
      rw [zll,zll,ih x]
      cases zcp V l x <;> rfl
    · change zcp V (l+1) (Sum.inl (fanHub a l))=
        zpI f a (l+1) (zcp V (l+1) (Sum.inr u))
      rw [zll,zqT]
      rfl
end zcb
namespace zcy
open Function
def zgO (r : ℕ) (i : Fin (r+1)) : Fin (r+1) :=
  ⟨(i.val+1) % (r+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
def hubMap (r l : ℕ) : Fin (r+1) ⊕ Fin l → Fin (r+1) ⊕ Fin l :=
  Sum.elim (Sum.inl ∘ zgO r) (fun _=> Sum.inl 0)
def starForbidden {m : ℕ} (u : Fin m) : Fin (m+1) → Fin (m+1) :=
  Fin.cases u.succ (fun _=> 0)
def triangleForbidden {m : ℕ} (u x : Fin m) : Fin (m+1) → Fin (m+1) :=
  Fin.cases u.succ (fun j=> if j=u then x.succ else 0)
def zcc (r l : ℕ) : Fin (r+1) ⊕ Fin l ≃ Fin ((r+l)+1) :=
  finSumFinEquiv.trans (finCongr (by omega))
theorem zrp (l : ℕ) (p : 0<1+l) :
    Semiconj (zcc 1 l) (hubMap 1 l) (starForbidden (⟨0,p⟩ : Fin (1+l))) := by
  rintro (i|j)
  · fin_cases i
    · rfl
    · have J : zcc 1 l (Sum.inl (1 : Fin 2))=((⟨0,p⟩ : Fin (1+l)).succ) := by
        apply Fin.ext
        rfl
      change zcc 1 l (Sum.inl (0 : Fin 2))=
        starForbidden ⟨0,p⟩ (zcc 1 l (Sum.inl (1 : Fin 2)))
      rw [J]
      unfold starForbidden
      rw [Fin.cases_succ]
      apply Fin.ext
      simp [zcc]
  · change (0 : Fin (1+l+1))=starForbidden ⟨0,p⟩ (zcc 1 l (Sum.inr j))
    have h : ∃ k : Fin (1+l),zcc 1 l (Sum.inr j)=k.succ := by
      refine ⟨⟨1+j.val, by omega⟩,?_⟩
      apply Fin.ext
      change 2+j.val=1+j.val+1
      omega
    obtain ⟨k,hk⟩ :=h
    rw [hk]
    rfl
theorem zoC (l : ℕ) (p : 0<2+l) (q : 1<2+l) :
    Semiconj (zcc 2 l) (hubMap 2 l) (triangleForbidden (⟨0,p⟩ : Fin (2+l)) ⟨1,q⟩) := by
  rintro (i|j)
  · fin_cases i
    · rfl
    · rfl
    · have J : zcc 2 l (Sum.inl (2 : Fin 3))=((⟨1,q⟩ : Fin (2+l)).succ) := by
        apply Fin.ext
        rfl
      change zcc 2 l (Sum.inl (0 : Fin 3))=
        triangleForbidden ⟨0,p⟩ ⟨1,q⟩ (zcc 2 l (Sum.inl (2 : Fin 3)))
      rw [J]
      have ne : (⟨1,q⟩ : Fin (2+l))≠⟨0,p⟩ :=fun e=> by
        have E :=congrArg Fin.val e
        exact Nat.one_ne_zero E
      simp [triangleForbidden,ne]
      apply Fin.ext
      simp [zcc]
  · change (0 : Fin (2+l+1))=triangleForbidden ⟨0,p⟩ ⟨1,q⟩ (zcc 2 l (Sum.inr j))
    let k : Fin (2+l) :=⟨2+j.val, by omega⟩
    have ne : k≠⟨0,p⟩ :=fun e=> by
      have h :=congrArg Fin.val e
      dsimp [k] at h
      omega
    have h : zcc 2 l (Sum.inr j)=k.succ := by
      apply Fin.ext
      change 3+j.val=2+j.val+1
      omega
    rw [h]
    unfold triangleForbidden
    rw [Fin.cases_succ,if_neg ne]
end zcy
namespace zjn
open Function Polynomial Finset
open zaa zbx zae
open zac zfZ
open OMA.S_oeis_a359628
theorem zpk {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (f : V → V) (nf : ∀ x,f x≠x) :
    (Nat.card (zaD f) : ℚ)=tally (Fintype.card V) (Fintype.card V)
      (zaQ (Fintype.card V) f) (zaM (Fintype.card V) f) := by
  have E : zaD f ≃
      {g : V → V//((zad.uGraph g).Connected∧ ∀ i,g i≠i)∧ ∀ i,g i≠f i} :=
    Equiv.subtypeEquivRight (fun g=> by
      change ((zaa.graph g).Connected∧ ∀ i,g i≠i∧g i≠f i)↔
        ((zaa.graph g).Connected∧ ∀ i,g i≠i)∧ ∀ i,g i≠f i
      constructor
      · rintro ⟨C,valid⟩
        exact ⟨⟨C,fun x=> (valid x).1⟩,fun x=> (valid x).2⟩
      · rintro ⟨⟨C,valid⟩,valid'⟩
        exact ⟨C,fun x=> ⟨valid x,valid' x⟩⟩)
  rw [Nat.card_congr E]
  exact znM f nf
instance zsT {V : Type*} [Nonempty V] (l : ℕ) : Nonempty (zdc V l) :=
  ⟨fanHub (Classical.choice inferInstance) l⟩
theorem zjf (r l : ℕ) :
    Semiconj (zcb.zcp (Fin (r+1)) l)
      (fanMap (rot r) 0 l) (hubMap r l) :=
  zcb.zmI (rot r) 0 l
theorem zst (l : ℕ) :
    Nat.card (zaD (fanMap (rot 1) 0 l))=A000435 (1+l)*((1+l)-1) := by
  let u : Fin (1+l) :=⟨0, by omega⟩
  let e : zdc (Fin 2) l ≃ Fin ((1+l)+1) :=
    (zcb.zcp (Fin 2) l).trans (zcy.zcc 1 l)
  have a :=zjf 1 l
  have b :=zcy.zrp l u.isLt
  have E : Semiconj e (fanMap (rot 1) 0 l) (starForbidden u) := by
    intro x
    exact (congrArg (zcy.zcc 1 l) (a x)).trans (b _)
  rw [allowed_semiconj e _ _ E,zlQ]
theorem zrF (l : ℕ) :
    Nat.card (zaD (fanMap (rot 2) 0 l))=A000435 (2+l)*((2+l)-1) := by
  let u : Fin (2+l) :=⟨0, by omega⟩
  let w : Fin (2+l) :=⟨1, by omega⟩
  have diff : u≠w :=fun h=> by
    have H :=congrArg Fin.val h
    change (0:ℕ)=1 at H
    omega
  let e : zdc (Fin 3) l ≃ Fin ((2+l)+1) :=
    (zcb.zcp (Fin 3) l).trans (zcy.zcc 2 l)
  have a :=zjf 2 l
  have b :=zcy.zoC l u.isLt w.isLt
  have E : Semiconj e (fanMap (rot 2) 0 l) (triangleForbidden u w) := by
    intro x
    exact (congrArg (zcy.zcc 2 l) (a x)).trans (b _)
  rw [allowed_semiconj e _ _ E,zhT u w diff]
theorem zon (l : ℕ) :
    ∀ x,fanMap (rot 2) 0 l x≠x := by
  intro x hx
  have H :=zjf 2 l x
  rw [hx] at H
  cases h : zcb.zcp (Fin 3) l x with
  | inl i=>
    rw [h] at H
    change Sum.inl i=Sum.inl (zgO 2 i) at H
    have e :=Sum.inl.inj H
    have d :=congrArg Fin.val e
    fin_cases i <;> norm_num [zgO] at d
  | inr j=>
    rw [h] at H
    cases H
theorem triangle_exact_profile (n : ℕ) (hn : 3≤ n) :
    zac.eval n n (H 3 n (n-3)) (K 3 n (n-3))=
      ((A000435 (n-1)*(n-2) : ℕ):ℚ) := by
  let l :=n-3
  let p :=fanMap (rot 2) 0 l
  have card : Fintype.card (zdc (Fin 3) l)=n := by
    rw [zpa,Fintype.card_fin]
    omega
  have neq : (n:ℚ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have formula :=zpk p (zon l)
  rw [card] at formula
  have F :=graphBlock_fan (n:ℚ) neq 2 l (Or.inl rfl)
  have openF :=congrArg Prod.fst F
  have closedF :=congrArg Prod.snd F
  change zaQ n p=H 3 n l at openF
  change zaM n p=K 3 n l at closedF
  rw [openF,closedF] at formula
  change (Nat.card (zaD p):ℚ)=zac.eval n n (H 3 n l) (K 3 n l) at formula
  rw [← formula]
  have e :=zrF l
  change Nat.card (zaD p)=_ at e
  rw [e]
  rw [show 2+l=n-1 by omega,show n-1-1=n-2 by omega]
theorem zoX (r l : ℕ) (rs : List ℕ) :
    Semiconj (Equiv.sumCongr (zcb.zcp (Fin (r+1)) l)
      (Equiv.refl (zcd rs)))
      (Sum.map (fanMap (rot r) 0 l) (zfK rs))
      (Sum.map (hubMap r l) (zfK rs)) := by
  rintro (x|y)
  · exact congrArg Sum.inl (zjf r l x)
  · rfl
set_option maxHeartbeats 1500000 in
theorem sharp_stable (n : ℕ) (hn : 2 < n) (h : Fin n → Fin n) (b : Fin n)
    (nf : ∀ x,h x≠x) (hi : Set.InjOn h (Set.range h))
    (hub : ∀ x∉Set.range h,h x=b) (stab : zfU h) :
    Nat.card (zaD h)≤ A000435 (n-1)*(n-2) := by
  classical
  letI : Nonempty (Fin n) :=⟨⟨0, by omega⟩⟩
  obtain ⟨r,l,rs,hr,rsSmall,pairOnly,E,eSem⟩ :=stable_decompose h b hi hub stab.1 stab.2
  let W :=zdc (Fin (r+1)) l ⊕ zcd rs
  let p : W → W :=Sum.map (fanMap (rot r) 0 l) (zfK rs)
  let T :=Equiv.sumCongr (zcb.zcp (Fin (r+1)) l) (Equiv.refl (zcd rs))
  let E' : W ≃ Fin n :=T.trans E
  have N : Nonempty W :=⟨Sum.inl (fanHub 0 l)⟩
  letI : Nonempty W :=N
  have Ap : Semiconj E' p h := by
    intro x
    exact (congrArg E (zoX r l rs x)).trans (eSem _)
  have card :=Fintype.card_congr E'
  rw [Fintype.card_fin] at card
  have allowed :=allowed_semiconj E' p h Ap
  have noP (x : W) : p x≠x :=fun eq=>
    nf (E' x) ((Ap x).symm.trans (congrArg E' eq))
  rw [← allowed]
  by_cases hpair : r=1
  · subst r
    have R :=pairOnly rfl
    subst rs
    let Erase : zdc (Fin 2) l ≃ W :=(Equiv.sumEmpty (zdc (Fin 2) l) Empty).symm
    have er : Semiconj Erase (fanMap (rot 1) 0 l) p :=fun _=> rfl
    rw [← allowed_semiconj Erase _ _ er,zst]
    have Q :=Fintype.card_congr Erase
    rw [zpa,Fintype.card_fin,card] at Q
    rw [show 1+l=n-1 by omega,show n-1-1=n-2 by omega]
  · have hR : r=2∨r=4 :=hr.resolve_left hpair
    have Z :=zpk p noP
    rw [card] at Z
    have P :=fan_with_cycles_profile r l rs hR rsSmall
    change tally (Fintype.card W) (Fintype.card W) (zaQ (Fintype.card W) p) (zaM (Fintype.card W) p)=
      zix (r+1) (Fintype.card W) l (rs.count 2) (rs.count 4) at P
    rw [card] at P
    rw [P] at Z
    have C : n=(r+1)+l+3*rs.count 2+5*rs.count 4 := by
      rw [← card]
      change Fintype.card (zdc (Fin (r+1)) l ⊕ zcd rs)=_
      rw [Fintype.card_sum,zpa,Fintype.card_fin,zjY rs rsSmall]
      omega
    have fin :=profile_bound (r+1) n l (rs.count 2) (rs.count 4)
      (hR.imp (congrArg (·+1)) (congrArg (·+1))) C
    rw [← Z,triangle_exact_profile n (by omega)] at fin
    exact_mod_cast fin
theorem exact_H2 : OMA.R_oeis_a359628_R1.H2 :=
    close_H2_from_stable sharp_stable
end zjn

theorem OMA.solution : OMA.R_oeis_a359628_R1.H2 :=zjn.exact_H2
