import OMAStatements.S_mo_184814
import Mathlib

/- The boundary of a simplex deletes each vertex in turn. In characteristic two the boundary squares to zero. Barycentric subdivision commutes with this operation. -/

namespace OMA.Aux184814.Parity
open Multiset
noncomputable section
abbrev F₂ := ZMod 2
abbrev Co (X : Type*) := Multiset X→F₂
def cone {X : Type*} (v : X) (f : Co X) : Co X := fun s => f (v::ₘs)
def delta {X : Type*} (f : Co X) (s : Multiset X) : F₂ := by
  classical
  exact (s.map fun v => f (s.erase v)).sum
theorem delta_add {X : Type*} (f g : Co X) : delta (f+g)=delta f+delta g := by
  classical
  funext s; exact Multiset.sum_map_add ..
theorem delta_congr {X : Type*} [DecidableEq X] (s : Multiset X) {f g : Co X}
    (h : ∀ v∈s,f (s.erase v)=g (s.erase v)) : delta f s=delta g s := by
  unfold delta
  have he : (fun a b : X => Classical.propDecidable (a=b))=inferInstanceAs (DecidableEq X) := Subsingleton.elim ..
  rw [he]; exact congrArg Multiset.sum (Multiset.map_congr rfl h)
theorem delta_empty {X : Type*} (f : Co X) : delta f 0=0 := by simp [delta]
theorem delta_cons {X : Type*} (f : Co X) (v : X) (s : Multiset X) :
    delta f (v::ₘs)=f s+delta (cone v f) s := by
  classical
  simp only [delta,Multiset.map_cons,Multiset.sum_cons,Multiset.erase_cons_head]
  congr 1
  exact congrArg Multiset.sum (Multiset.map_congr rfl (fun x hx => congrArg f (Multiset.erase_cons_tail_of_mem hx)))
theorem cone_delta {X : Type*} (f : Co X) (v : X) : cone v (delta f)=f+delta (cone v f) :=
  funext (delta_cons f v)
theorem delta_sq {X : Type*} (f : Co X) (s : Multiset X) : delta (delta f) s=0 := by
  induction s using Multiset.induction_on generalizing f with
  | empty => exact delta_empty _
  | cons v s ih => rw [delta_cons,cone_delta,delta_add,Pi.add_apply,ih,add_zero,CharTwo.add_self_eq_zero]
def pull {X Y : Type*} (q : X→Y) (f : Co Y) : Co X := fun s => f (s.map q)
theorem delta_pull {X Y : Type*} (q : X→Y) (f : Co Y) : delta (pull q f)=pull q (delta f) := by
  classical
  funext s
  unfold delta pull
  dsimp only
  rw [Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro x hx
  exact congrArg f (Multiset.map_erase_of_mem q s hx)
def subd {X : Type*} (mid : Multiset X → X) : ℕ → Co X → Co X
  | 0,f => fun _ => f 0
  | k+1,f => fun s => delta (subd mid k (cone (mid s) f)) s
theorem subd_add {X : Type*} (mid : Multiset X→X) (k : ℕ) (f g : Co X) :
    subd mid k (f+g)=subd mid k f+subd mid k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    funext s
    change delta (subd mid k (cone (mid s) f+cone (mid s) g)) s=_
    rw [ih,delta_add]; rfl
theorem subd_delta {X : Type*} (mid : Multiset X→X) (k : ℕ) (f : Co X) :
    subd mid (k+1) (delta f)=delta (subd mid k f) := by
  induction k generalizing f with
  | zero =>
    funext s
    change delta (fun _ => (cone (mid s) (delta f)) 0) s=_
    simp only [cone_delta,Pi.add_apply,delta_empty,add_zero]; rfl
  | succ k ih =>
    funext s
    change delta (subd mid (k+1) (cone (mid s) (delta f))) s=_
    rw [cone_delta,subd_add,ih,delta_add,Pi.add_apply,delta_sq,add_zero]
theorem subd_pull {X Y : Type*} (a : Multiset X→X) (b : Multiset Y→Y) (q : X→Y)
    (hq : ∀ s,q (a s)=b (s.map q)) (k : ℕ) (f : Co Y) : subd a k (pull q f)=pull q (subd b k f) := by
  induction k generalizing f with
  | zero => funext s; simp [subd,pull]
  | succ k ih =>
    funext s
    have hc : cone (a s) (pull q f)=pull q (cone (b (s.map q)) f) := by funext z; simp [cone,pull,hq]
    change delta (subd a k (cone (a s) (pull q f))) s=_
    rw [hc,ih,delta_pull]; rfl
def refineCo {X : Type*} (mid : Multiset X→X) (k l : ℕ) (f : Co X) : Co X := (subd mid k)^[l] f
theorem refine_add {X : Type*} (mid : Multiset X→X) (k l : ℕ) (f g : Co X) :
    refineCo mid k l (f+g)=refineCo mid k l f + refineCo mid k l g := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [refineCo,Function.iterate_succ_apply'] at ih ⊢; rw [ih,subd_add]
theorem refine_delta {X : Type*} (mid : Multiset X→X) (k l : ℕ) (f : Co X) :
    refineCo mid (k+1) l (delta f)=delta (refineCo mid k l f) := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [refineCo,Function.iterate_succ_apply'] at ih ⊢; rw [ih,subd_delta]
theorem refine_pull {X Y : Type*} (a : Multiset X→X) (b : Multiset Y→Y) (q : X→Y)
    (hq : ∀ s,q (a s)=b (s.map q)) (k l : ℕ) (f : Co Y) :
    refineCo a k l (pull q f)=pull q (refineCo b k l f) := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [refineCo,Function.iterate_succ_apply'] at ih ⊢; rw [ih,subd_pull a b q hq]
end
end OMA.Aux184814.Parity

/- Split each invariant coboundary across the two-element orbits of signed label multisets. Repeated labels vanish in the resulting cochains. -/

namespace OMA.Aux184814.Parity
open Multiset
noncomputable section
abbrev Lab (n : ℕ) := Fin n × Bool
def flip {n : ℕ} (x : Lab n) : Lab n:=(x.1,!x.2)
theorem flip_twice {n : ℕ} (x : Lab n) : flip (flip x)=x := by rcases x with ⟨a,b⟩; simp [flip]
def mirror {n : ℕ} (s : Multiset (Lab n)) := s.map flip
theorem mirror_twice {n : ℕ} (s : Multiset (Lab n)) : mirror (mirror s)=s := by simp [mirror,Multiset.map_map,Function.comp_def,flip_twice]
def good {n : ℕ} (s : Multiset (Lab n)) := ∀ x∈s,flip x∉s
theorem good_sub {n : ℕ} {s t : Multiset (Lab n)} (h : good s) (ht : t ≤ s) : good t :=
  fun x hx hf => h x (Multiset.mem_of_le ht hx) (Multiset.mem_of_le ht hf)
theorem not_mirror {n : ℕ} {s : Multiset (Lab n)} (hs : good s) (hne : s≠0) : s≠mirror s := by
  intro h
  obtain ⟨v,hv⟩:=Multiset.exists_mem_of_ne_zero hne
  exact hs v hv (h ▸ Multiset.mem_map_of_mem flip hv)
theorem card_good {n : ℕ} {s : Multiset (Lab n)} (h : good s) (hd : s.Nodup) : s.card≤n := by
  have hi : Set.InjOn Prod.fst {x | x∈s} := by
    rintro ⟨a,b⟩ hu ⟨a',b'⟩ hv he
    change a=a' at he; subst a'
    cases b <;> cases b' <;> first | rfl | exact (h _ hu hv).elim
  have hh := hd.map_on hi
  simpa [Multiset.toFinset_card_of_nodup hh] using (Finset.card_le_univ (s.map Prod.fst).toFinset)
def pick {X : Type*} (a b : X) := (show ({a,b}:Set X).Nonempty from ⟨a,by simp⟩).choose
theorem pick_mem {X : Type*} (a b : X) : pick a b =a ∨ pick a b=b := by
  simpa [pick] using (show ({a,b}:Set X).Nonempty from ⟨a,by simp⟩).choose_spec
theorem pick_comm {X : Type*} (a b : X) : pick a b=pick b a := by
  unfold pick
  congr 1
  ext; simp [or_comm]
theorem delta_zero {X : Type*} : delta (0 : Co X)=0 := by funext s; simp [delta]
theorem delta_nodup {X : Type*} (f : Co X) (hf : ∀ s,¬s.Nodup→f s=0) (s : Multiset X)
    (hs : ¬s.Nodup) : delta f s=0 := by
  classical
  induction s using Multiset.induction_on generalizing f with
  | empty => simp at hs
  | cons v s ih =>
    by_cases h : v∈s
    · let r:=s.erase v
      have H : v::ₘr=s := Multiset.cons_erase h
      rw [←H,delta_cons,delta_cons]
      have hc : cone v (cone v f)=0 := by funext u; apply hf; simp
      rw [hc,delta_zero]
      change f (v::ₘr)+(f (v::ₘr)+0)=0
      rw [add_zero,CharTwo.add_self_eq_zero]
    · have hnd : ¬s.Nodup := by simpa [h] using hs
      rw [delta_cons,hf _ hnd,zero_add]
      exact ih _ (fun u hu => hf (v::ₘu) (by simp [hu])) hnd
def index {n : ℕ} : ℕ → Co (Lab n)
  | 0 => fun s => if s=0 then 1 else 0
  | k+1 => fun s => if s.Nodup ∧ pick s (mirror s)=s then delta (index k) s else 0
theorem index_degenerate {n : ℕ} (k : ℕ) (s : Multiset (Lab n)) (h : ¬s.Nodup) : index k s=0 := by
  cases k with
  | zero => simp [index,show s≠0 by rintro rfl; simp at h]
  | succ k => simp [index,h]
theorem index_step_of_inv {n : ℕ} (k : ℕ) {s : Multiset (Lab n)} (hs : good s)
    (hinv : delta (index k) s=delta (index k) (mirror s)) :
    delta (index k) s=index (k+1) s+index (k+1) (mirror s) := by
  classical
  by_cases h0 : s=0
  · subst s; simp [index,mirror,delta_empty]
  have hne:=not_mirror hs h0
  have hnd : (mirror s).Nodup ↔ s.Nodup := Multiset.nodup_map_iff_of_injective (Function.Involutive.injective flip_twice)
  by_cases hd : s.Nodup
  · simp only [index,mirror_twice,pick_comm (mirror s) s]
    rcases pick_mem s (mirror s) with h|h
    · simp [h,hd,hne]
    · simp [h,hd,hnd.mpr hd,hne.symm,hinv]
  · rw [delta_nodup _ (index_degenerate k) _ hd,index_degenerate _ _ hd,index_degenerate _ _ (fun h => hd (hnd.mp h)),add_zero]
theorem index_step {n : ℕ} (k : ℕ) {s : Multiset (Lab n)} (hs : good s) :
    delta (index k) s=index (k+1) s+index (k+1) (mirror s) := by
  classical
  apply index_step_of_inv k hs
  induction k generalizing s with
  | zero =>
    have H : pull (flip (n:=n)) (index 0)=index 0 := by funext z; simp [pull,index]
    change _=pull flip (delta (index 0)) s
    rw [←delta_pull,H]
  | succ k ih =>
    let P:=index (n:=n) (k+1)
    have hco : delta (P+pull flip P) s=delta (delta (index k)) s := by
      apply delta_congr
      intro v hv
      have ht:=good_sub hs (Multiset.erase_le v s)
      exact (index_step_of_inv k ht (ih ht)).symm
    rw [delta_add,Pi.add_apply,delta_pull,delta_sq] at hco
    change delta P s+delta P (mirror s)=0 at hco
    have H:=congrArg (fun x : F₂=>x+delta P (mirror s)) hco
    simpa [add_assoc,CharTwo.add_self_eq_zero] using H
end
end OMA.Aux184814.Parity

/- Right multiplication by a transposition negates the alternating orbit sum. -/

namespace OMA.Aux184814
open Equiv Equiv.Perm Set
open scoped BigOperators Topology
noncomputable section
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S (n : ℕ) := Metric.sphere (0 : V (n+1)) 1
abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)
abbrev Action (m n : ℕ) := Perm m →* (S n ≃ₜ S n)
def alt {m n : ℕ} {E : Type*} [AddCommGroup E] (ρ : Action m n) (f : S n→E) (x : S n) : E :=
  ∑ g : Perm m,(sign g : ℤ) • f (ρ g x)
def τ {m : ℕ} (hm : 2 ≤ m) : Perm m := swap (⟨0,by omega⟩ : Fin m) ⟨1,by omega⟩
theorem tau_sign {m : ℕ} (hm : 2 ≤ m) : sign (τ hm) = -1 := sign_swap (by simp [Fin.ext_iff])
theorem tau_sq {m : ℕ} (hm : 2 ≤ m) : τ hm * τ hm=1 := swap_mul_self ..
theorem invol_action {m n : ℕ} (hm : 2 ≤ m) (ρ : Action m n) : Function.Involutive (ρ (τ hm)) := by
  intro x
  change (ρ (τ hm) * ρ (τ hm)) x=x
  rw [←map_mul,tau_sq,map_one]; rfl
theorem alt_transpose {m n : ℕ} {E : Type*} [AddCommGroup E] (hm : 2 ≤ m)
    (ρ : Action m n) (f : S n→E) (x : S n) : alt ρ f (ρ (τ hm) x)= -alt ρ f x := by
  let F (g : Perm m) := (sign g : ℤ) • f (ρ g x)
  have h (g : Perm m) : (sign g : ℤ) • f (ρ g (ρ (τ hm) x))= -F (g*τ hm) := by
    simp [F,map_mul,tau_sign]
  unfold alt
  simp_rw [h]
  rw [Finset.sum_neg_distrib]
  exact congrArg Neg.neg (Equiv.sum_comp (Equiv.mulRight (τ hm)) F)
theorem alt_cont {m n : ℕ} {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (ρ : Action m n) {f : S n→E} (hf : Continuous f) : Continuous (alt ρ f) := by
  unfold alt
  fun_prop (disch:=exact (ρ _).continuous)
end
end OMA.Aux184814

/- A smooth approximation from a lower-dimensional space misses a nearby vector. Translate it, then correct its restriction to the compact set and normalize. -/

namespace OMA.Aux184814
open Set Metric Filter Topology
open scoped BigOperators Topology ContDiff
noncomputable section
abbrev D (k : ℕ) := Fin k→ℝ
theorem noZeroApprox {k n : ℕ} (hkn : k≤n) (K : Set (D k)) (hK : IsCompact K) (f : C(D k,V (n+1))) :
    ∃ g : D k→V (n+1),Continuous g ∧ (∀ x,g x≠0) ∧ ∀ x∈K,dist (g x) (f x)<1/4 := by
  have H:=ContinuousMap.dense_setOfPred_contDiff (E:=D k) (F:=V (n+1)) f
  rw [mem_closure_iff_nhds_basis
    (nhds_basis_uniformity uniformity_basis_dist.compactConvergenceUniformity)] at H
  obtain ⟨g,hg,he⟩:=H (⟨K,1/8⟩ : Set (D k) × ℝ) ⟨hK,by norm_num⟩
  have hd := (show ContDiff ℝ ∞ g from hg).of_le (by decide : (1:WithTop ℕ∞)≤∞) |>.dimH_range_le
  have hcor : dimH (range g)<Module.finrank ℝ (V (n+1)) := by
    apply hd.trans_lt; simp [D,V]; exact_mod_cast (show k<n+1 by omega)
  obtain ⟨y,hmiss,hy⟩:=(dense_compl_of_dimH_lt_finrank hcor).exists_mem_open
    (isOpen_ball (x:=0) (ε:=1/8)) (nonempty_ball.mpr (by norm_num))
  refine ⟨fun x => g x-y,g.continuous.sub continuous_const,fun x h => hmiss ⟨x,sub_eq_zero.mp h⟩,?_⟩
  intro x hx
  have hy' : ‖y‖<1/8 := by simpa using hy
  have hsum : dist (g x - y) (g x)+dist (g x) (f x)<1/4 := by
    have he' : dist (g x) (f x)<1/8 := he x hx
    rw [show dist (g x-y) (g x)=‖y‖ by rw [dist_eq_norm,show (g x-y)-g x = -y by abel,norm_neg]]
    linarith
  exact (dist_triangle _ _ _).trans_lt hsum
theorem extend_sphere {k n : ℕ} (hkn : k≤n) (K : Set (D k)) (hK : IsCompact K) (f : K→S n) (hf : Continuous f) :
    ∃ F : D k→S n,Continuous F ∧ ∀ x : K,F x=f x := by
  let C : C(K,D (n+1)) := ⟨fun x i => (f x).val i,continuous_pi (fun i => (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp hf))⟩
  obtain ⟨b₀,hb₀⟩:=C.exists_restrict_eq hK.isClosed
  let b : C(D k,V (n+1)) := ⟨fun x => WithLp.toLp 2 (b₀ x),(PiLp.continuous_toLp _ _).comp b₀.continuous⟩
  have hbf (x : K) : b x=(f x).val := by
    have H:=congrArg (fun h : C(K,D (n+1)) => h x) hb₀
    exact congrArg (WithLp.toLp 2) H
  obtain ⟨g,hg,hne,hgK⟩:=noZeroApprox hkn K hK b
  let R (x : D k):=max ‖g x‖ (2*‖b x-g x‖)
  have hR (x : D k) : 0<R x := (norm_pos_iff.mpr (hne x)).trans_le (le_max_left ..)
  let t (x : D k) := ‖g x‖/R x
  let F (x : D k):=g x+t x • (b x-g x)
  have hc : Continuous F := by dsimp [F,t,R]; fun_prop (disch:=intro x; exact (hR x).ne')
  have hF (x : D k) : F x≠0 := by
    intro h
    have h' : t x • (b x-g x) = -g x := eq_neg_of_add_eq_zero_right h
    have ht : 0≤t x := div_nonneg (norm_nonneg _) (hR x).le
    have H:=congrArg norm h'
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,norm_neg] at H
    have hle:=mul_le_mul_of_nonneg_left (show 2*‖b x-g x‖≤R x from le_max_right ..) ht
    have heq:t x*R x=‖g x‖ := div_mul_cancel₀ _ (hR x).ne'
    nlinarith only [H,hle,heq,norm_pos_iff.mpr (hne x)]
  let Q (x : D k) : S n:=⟨‖F x‖⁻¹ • F x,by
    simp [Metric.mem_sphere,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),norm_ne_zero_iff.mpr (hF x)]⟩
  refine ⟨Q,((hc.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hF x))).smul hc).subtype_mk _,?_⟩
  intro x
  have hb : ‖b x‖=1 := by rw [hbf]; simpa using (f x).property
  have hh:=hgK x x.property
  rw [dist_eq_norm,norm_sub_rev] at hh
  have htri := norm_add_le (b x-g x) (g x)
  rw [sub_add_cancel,hb] at htri
  have hs : t x=1 := by dsimp [t,R]; rw [max_eq_left (by linarith)]; exact div_self (norm_ne_zero_iff.mpr (hne x))
  have he : F x=b x := by simp [F,hs]
  apply Subtype.ext
  change ‖F x‖⁻¹ • F x=_
  simp [he,hb,hbf x]
end
end OMA.Aux184814

/- Extend over the positive half of each cross-polytope and reflect using the given involution. -/

namespace OMA.Aux184814
open Set
open scoped BigOperators Topology
noncomputable section
def surf (k : ℕ) : Set (D k) := {x | ∑ i,|x i|=1}
theorem surf_neg {k : ℕ} {x : D k} (h : x∈surf k) : -x∈surf k := by simpa [surf] using h
theorem surf_compact (k : ℕ) : IsCompact (surf k) := by
  apply (isCompact_Icc (α:=D k) (a:=fun _=> -1) (b:=fun _=>1)).of_isClosed_subset
  · exact isClosed_eq (by fun_prop) continuous_const
  · intro x hx
    have h (i : Fin k) : |x i|≤1 := (Finset.single_le_sum (s:=Finset.univ) (f:=fun i => |x i|) (fun _ _=>abs_nonneg _) (Finset.mem_univ i)).trans_eq hx
    exact ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩
def opp {k : ℕ} (x : surf k) : surf k:=⟨-x.val,surf_neg x.property⟩
theorem lift_cross {n : ℕ} (t : S n ≃ₜ S n) (ht : Function.Involutive t) (k : ℕ) (hk : k≤n+1) :
    ∃ f : surf k→S n, Continuous f ∧ ∀ x,f (opp x)=t (f x) := by
  induction k with
  | zero =>
    have empty (x : surf 0) : False:=by have H:=x.property; simp [surf] at H
    refine ⟨fun x => (empty x).elim,?_,fun x => (empty x).elim⟩
    exact continuous_iff_continuousAt.mpr (fun x => (empty x).elim)
  | succ k ih =>
    obtain ⟨f,hf,ho⟩:=ih (by omega)
    obtain ⟨F,hF,hb⟩:=extend_sphere (by omega : k≤n) (surf k) (surf_compact _) f hf
    let tail (x : surf (k+1)) : D k:=fun i=> x.val i.succ
    have htail : Continuous tail:=continuous_pi (fun i => (continuous_apply i.succ).comp continuous_subtype_val)
    let g (x : surf (k+1)):=if 0≤x.val 0 then F (tail x) else t (F (-tail x))
    have ht1 (x : surf (k+1)) (h : x.val 0=0) : tail x∈surf k := by
      have H:=x.property; change (∑ i,|x.val i|)=1 at H; rw [Fin.sum_univ_succ,h,abs_zero,zero_add] at H; exact H
    have hface (x : surf (k+1)) (h : x.val 0=0) : F (tail x)=t (F (-tail x)) := by
      let y : surf k:=⟨tail x,ht1 x h⟩
      have h1 : F (-tail x)=f (opp y) := hb (opp y)
      rw [h1,ho,ht]; exact hb y
    refine ⟨g,?_,?_⟩
    · exact continuous_if_le continuous_const ((continuous_apply 0).comp continuous_subtype_val)
        (hF.comp htail).continuousOn (t.continuous.comp (hF.comp htail.neg)).continuousOn
        (fun x h => hface x h.symm)
    · intro x
      change (if 0≤ -x.val 0 then F (-tail x) else t (F (- -tail x)))=t (g x)
      dsimp only [g]
      rcases lt_trichotomy (x.val 0) 0 with h|h|h
      · simp [h.le,not_le.mpr h]; exact (ht _).symm
      · simp [h]; exact (hface x h) ▸ (ht _).symm
      · simp [h.le,h,ht]
end
end OMA.Aux184814

/- Label a nonzero vector by a signed coordinate of maximum absolute value. Compactness and uniform continuity prevent complementary labels on a sufficiently short edge. -/

namespace OMA.Aux184814
open Set Metric Filter Parity
open scoped BigOperators Topology
noncomputable section
def best {n : ℕ} (hn : 0<n) (v : D n) : Fin n :=
  (Finset.exists_max_image Finset.univ v (Finset.univ_nonempty_iff.mpr ⟨⟨0,hn⟩⟩)).choose
theorem best_le {n : ℕ} (hn : 0<n) (v : D n) (i : Fin n) : v i≤v (best hn v) :=
  (Finset.exists_max_image Finset.univ v (Finset.univ_nonempty_iff.mpr ⟨⟨0,hn⟩⟩)).choose_spec.2 i (Finset.mem_univ _)
def topIdx {n : ℕ} (hn : 0<n) (v : D n) := best hn (fun i => |v i|)
theorem top_norm {n : ℕ} (hn : 0<n) (v : D n) : |v (topIdx hn v)|=‖v‖ := by
  apply le_antisymm
  · exact (norm_le_pi_norm v _)
  · apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro i; exact best_le hn (fun i => |v i|) i
def label {n : ℕ} (hn : 0<n) (v : D n) : Lab n :=
  (topIdx hn v,decide (0<v (topIdx hn v)))
theorem label_neg {n : ℕ} (hn : 0<n) (v : D n) (hv : v≠0) : label hn (-v)=flip (label hn v) := by
  have he : topIdx hn (-v)=topIdx hn v := by simp [topIdx]
  have hpos:=norm_pos_iff.mpr hv
  rw [←top_norm hn v] at hpos
  have hne:=abs_pos.mp hpos
  by_cases h : 0<v (topIdx hn v)
  · simp [label,Parity.flip,he,h,not_lt.mpr h.le]
  · have h':=lt_of_le_of_ne (le_of_not_gt h) hne
    simp [label,Parity.flip,he,h,h']
theorem label_dist {n : ℕ} (hn : 0<n) {v w : D n} {r : ℝ} (hr : 0<r) (hb : r≤‖v‖)
    (h : flip (label hn v)=label hn w) : r≤dist v w := by
  have hi:=congrArg Prod.fst h
  change topIdx hn v=topIdx hn w at hi
  have hs:=congrArg Prod.snd h
  change (Bool.not (decide (0<v (topIdx hn v))))=decide (0<w (topIdx hn w)) at hs
  rw [←hi] at hs
  have hl:=norm_le_pi_norm (v-w) (topIdx hn v)
  change |v (topIdx hn v)-w (topIdx hn v)|≤‖v-w‖ at hl
  rw [dist_eq_norm]
  apply le_trans _ hl
  rw [←top_norm hn v] at hb
  by_cases h0 : 0<v (topIdx hn v)
  · have h1 : ¬0<w (topIdx hn v) := by simpa [h0] using hs.symm
    rw [abs_of_pos h0] at hb
    linarith [le_abs_self (v (topIdx hn v)-w (topIdx hn v))]
  · have h1 : 0<w (topIdx hn v) := by simpa [h0] using hs.symm
    rw [abs_of_nonpos (le_of_not_gt h0)] at hb
    linarith [neg_le_abs (v (topIdx hn v)-w (topIdx hn v))]
theorem surf_nonempty (p : ℕ) : (surf (p+1)).Nonempty := by
  refine ⟨Pi.single (0 : Fin (p+1)) 1,?_⟩
  simp [surf,Pi.single_apply,Fin.sum_univ_succ]
theorem labeling {n : ℕ} (hn : 0<n) (f : surf (n+1)→D n) (hf : Continuous f)
    (hF : ∀ x,f x≠0) (hodd : ∀ x,f (opp x)= -f x) :
    ∃ (tag : D (n+1)→Lab n) (ε : ℝ),0<ε ∧
      (∀ x∈surf (n+1),tag (-x)=flip (tag x)) ∧
      ∀ x∈surf (n+1),∀ y∈surf (n+1),dist x y<ε → flip (tag x)≠tag y := by
  classical
  letI : CompactSpace (surf (n+1)) := isCompact_iff_compactSpace.mp (surf_compact _)
  letI : Nonempty (surf (n+1)) := (surf_nonempty n).coe_sort
  obtain ⟨x₀,_,hmin⟩:=(isCompact_univ : IsCompact (univ : Set (surf (n+1)))).exists_isMinOn univ_nonempty hf.norm.continuousOn
  have hpos:=norm_pos_iff.mpr (hF x₀)
  obtain ⟨ε,hε,hclose⟩:=Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hf) _ hpos
  let tag (x : D (n+1)) := if h : x∈surf (n+1) then label hn (f ⟨x,h⟩) else (⟨0,hn⟩,false)
  refine ⟨tag,ε,hε,?_,?_⟩
  · intro x hx
    simp only [tag,dif_pos hx,dif_pos (surf_neg hx)]
    change label hn (f (opp ⟨x,hx⟩))=_
    rw [hodd,label_neg hn _ (hF _)]
  · intro x hx y hy hxy hh
    simp only [tag,dif_pos hx,dif_pos hy] at hh
    have h:=hclose (a:=⟨x,hx⟩) (b:=⟨y,hy⟩) hxy
    exact h.not_ge (label_dist hn hpos (hmin (mem_univ (⟨x,hx⟩ : surf (n+1)))) hh)
end
end OMA.Aux184814

/- Successive barycenters of nested faces form a subdivided simplex. Its diameter decreases by a uniform factor depending only on dimension. -/

namespace OMA.Aux184814.Parity
open Multiset Set
open scoped BigOperators Topology
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
def mid (s : Multiset X) : X := (s.card:ℝ)⁻¹ • s.sum
theorem card_mid (s : Multiset X) : (s.card:ℝ) • mid s=s.sum := by
  by_cases h : s=0
  · simp [h,mid]
  · have hc : (s.card:ℝ)≠0 := by exact_mod_cast (Multiset.card_pos.mpr h).ne'
    simp [mid,smul_smul,hc]
theorem mid_neg (s : Multiset X) : -(mid s)=mid (s.map Neg.neg) := by
  have h : (s.map Neg.neg).sum = -s.sum := by induction s using Multiset.induction_on <;> simp_all [add_comm]
  simp [mid,h]
theorem norm_sum_le (s : Multiset X) (z : X) (r : ℝ) (h : ∀ x∈s,‖x-z‖≤r) :
    ‖s.sum-(s.card:ℝ) • z‖ ≤ s.card*r := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have h1 := h x (Multiset.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
    have he : x+s.sum-((s.card:ℝ) • z+z)=(x-z)+(s.sum-(s.card:ℝ) • z) := by abel
    rw [he]; linarith only [norm_add_le (x-z) (s.sum-(s.card:ℝ) • z),h1,h2]
theorem dist_mid_le {s : Multiset X} (hs : s≠0) (z : X) (r : ℝ) (h : ∀ x∈s,dist x z≤r) : dist (mid s) z≤r := by
  have hc : 0<(s.card:ℝ) := by exact_mod_cast Multiset.card_pos.mpr hs
  have H:=norm_sum_le s z r (by simpa only [dist_eq_norm] using h)
  rw [←card_mid s,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hc] at H
  rw [dist_eq_norm]; exact le_of_mul_le_mul_left H hc
def diamLE (s : Multiset X) (r : ℝ) := ∀ x∈s,∀ y∈s,dist x y≤r
theorem diam_sub {s t : Multiset X} {r : ℝ} (h : diamLE s r) (h' : t ≤ s) : diamLE t r :=
  fun x hx y hy => h x (Multiset.mem_of_le h' hx) y (Multiset.mem_of_le h' hy)
def factor (n : ℕ) : ℝ := n/(n+1)
theorem factor_nn (n : ℕ) : 0≤factor n := by unfold factor; positivity
theorem factor_lt (n : ℕ) : factor n<1 := by unfold factor; rw [div_lt_one (by positivity)]; linarith
theorem mid_nested {u s : Multiset X} (hu : u≠0) (hle : u ≤ s) {n : ℕ} (hc : s.card≤n+1) {r : ℝ} (hr : 0≤r) (hD : diamLE s r) :
    dist (mid s) (mid u)≤factor n*r := by
  obtain ⟨t,rfl⟩:=Multiset.le_iff_exists_add.mp hle
  have hu' : 0<(u.card:ℝ) := by exact_mod_cast Multiset.card_pos.mpr hu
  have hu1 : 1≤(u.card:ℝ) := by exact_mod_cast Multiset.card_pos.mpr hu
  have ht' : 0≤(t.card:ℝ) := by positivity
  have hs : 0<((u+t).card:ℝ) := by simp; positivity
  have hb : ∀ y∈t,dist y (mid u)≤r := by
    intro y hy; rw [dist_comm]; apply dist_mid_le hu
    exact fun x hx => hD x (Multiset.mem_add.mpr (Or.inl hx)) y (Multiset.mem_add.mpr (Or.inr hy))
  have H:=norm_sum_le t (mid u) r (by simpa only [dist_eq_norm] using hb)
  have he : ((u+t).card:ℝ) • (mid (u+t)-mid u)=t.sum-(t.card:ℝ) • mid u := by
    rw [smul_sub,card_mid,Multiset.card_add,Nat.cast_add,add_smul,card_mid,Multiset.sum_add]; abel
  have hE:=congrArg norm he
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs] at hE
  have hG:=hE.le.trans H
  apply le_of_mul_le_mul_left _ hs
  rw [dist_eq_norm]
  apply hG.trans
  have hsn : (u.card:ℝ)+(t.card:ℝ)≤n+1 := by exact_mod_cast (show u.card+t.card≤n+1 by simpa using hc)
  have hrat : (t.card:ℝ)≤(u+t).card*factor n := by
    rw [factor,←mul_div_assoc,le_div_iff₀ (by positivity),Multiset.card_add,Nat.cast_add]
    nlinarith only [hsn,hu1,mul_le_mul_of_nonneg_left hu1 (Nat.cast_nonneg n)]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right hrat hr
theorem mid_mem {A : Set X} (hA : Convex ℝ A) (s : Multiset X) (hs : s≠0) (hm : ∀ x∈s,x∈A) : mid s∈A := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | cons x s ih =>
    by_cases h : s=0
    · simpa [h,mid] using hm x (Multiset.mem_cons_self ..)
    have hx:=hm x (Multiset.mem_cons_self ..)
    have hs' := ih h (fun y hy => hm y (Multiset.mem_cons_of_mem hy))
    let a:=1/((s.card:ℝ)+1)
    let b:=(s.card:ℝ)/((s.card:ℝ)+1)
    have hden : (s.card:ℝ)+1≠0 := by positivity
    have Hab : a+b=1 := by dsimp [a,b]; field_simp; ring
    have hcv:= hA hx hs' (a:=a) (b:=b) (by dsimp [a]; positivity) (by dsimp [b]; positivity) Hab
    have he : mid (x::ₘs) = a • x+b • mid s := by
      change _=a • x+_
      rw [mid,Multiset.card_cons,Nat.cast_add,Nat.cast_one,Multiset.sum_cons,smul_add]
      rw [show a=((s.card:ℝ)+1)⁻¹ by simp [a]]
      rw [←card_mid s,smul_smul]
      congr 2; dsimp [b]; ring
    rwa [he]
inductive Flag {Y : Type*} [DecidableEq Y] (m : Multiset Y→Y) : ℕ→Multiset Y→Multiset Y→Prop where
  | empty (s) : Flag m 0 s 0
  | cons {k s t v} (hv : v∈s) (ht : Flag m k (s.erase v) t) : Flag m (k+1) s (m s::ₘt)
theorem flag_card {Y : Type*} [DecidableEq Y] {m : Multiset Y→Y} {k s t} (H : Flag m k s t) : t.card=k := by
  induction H with | empty => rfl | cons _ _ ih => simp [ih]
theorem flag_vertex [DecidableEq X] {k s t} (H : Flag (mid (X:=X)) k s t) {x : X} (hx : x∈t) :
    ∃ u : Multiset X,u≠0 ∧ u ≤ s ∧ x=mid u := by
  induction H with
  | empty => simp at hx
  | @cons k s t v hv H ih =>
    rcases Multiset.mem_cons.mp hx with rfl|h
    · exact ⟨s,fun he => by simp [he] at hv,le_rfl,rfl⟩
    · obtain ⟨u,hu,hsub,he⟩:=ih h
      exact ⟨u,hu,hsub.trans (Multiset.erase_le v s),he⟩
theorem flag_diam [DecidableEq X] {k s t} (H : Flag (mid (X:=X)) k s t) {n : ℕ} (hc : s.card≤n+1)
    {r : ℝ} (hr : 0≤r) (hd : diamLE s r) : diamLE t (factor n*r) := by
  induction H with
  | empty => simp [diamLE]
  | @cons k s t v hv H ih =>
    have hsub:=Multiset.erase_le v s
    have hrest:=ih ((Multiset.card_le_card hsub).trans hc) (diam_sub hd hsub)
    have hcross (x : X) (hx : x∈t) : dist (mid s) x≤factor n*r := by
      obtain ⟨u,hu,hsub',rfl⟩:=flag_vertex H hx
      exact mid_nested hu (hsub'.trans hsub) hc hr hd
    intro x hx y hy
    rcases Multiset.mem_cons.mp hx with rfl|hx <;> rcases Multiset.mem_cons.mp hy with rfl|hy
    · simp [mul_nonneg (factor_nn n) hr]
    · exact hcross _ hy
    · rw [dist_comm]; exact hcross _ hx
    · exact hrest _ hx _ hy
theorem flag_convex [DecidableEq X] {k s t} (H : Flag (mid (X:=X)) k s t) {A : Set X} (hc : Convex ℝ A)
    (h : ∀ x∈s,x∈A) : ∀ x∈t,x∈A := by
  intro x hx
  obtain ⟨u,hu,hsub,rfl⟩:=flag_vertex H hx
  exact mid_mem hc u hu (fun v hv => h v (Multiset.mem_of_le hsub hv))
theorem subd_congr {Y : Type*} [DecidableEq Y] (m : Multiset Y→Y) (k : ℕ) (s : Multiset Y) {f g : Co Y}
    (h : ∀ t,Flag m k s t → f t=g t) : subd m k f s=subd m k g s := by
  induction k generalizing f g s with
  | zero => exact h 0 (.empty _)
  | succ k ih =>
    apply delta_congr
    intro v hv
    apply ih
    intro t ht; exact h _ (.cons hv ht)
end
end OMA.Aux184814.Parity

/- Sum a cochain over the signed coordinate simplices. The positive hemisphere has the equatorial sum as its boundary. -/

namespace OMA.Aux184814.Parity
open Multiset
noncomputable section
variable {X : Type*} [AddCommGroup X]
def rim (a : ℕ→X) : ℕ → Co X → F₂
  | 0,f => f 0
  | k+1,f => rim a k (cone (a k) f)+rim a k (cone (-a k) f)
def cap (a : ℕ→X) (k : ℕ) (f : Co X) := rim a k (cone (a k) f)
theorem rim_add (a : ℕ→X) (k : ℕ) (f g : Co X) : rim a k (f+g)=rim a k f+rim a k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [rim,rim,rim]
    change rim a k (cone _ f+cone _ g)+rim a k (cone _ f+cone _ g)=_
    rw [ih,ih]; abel
theorem cap_add (a : ℕ→X) (k : ℕ) (f g : Co X) : cap a k (f+g)=cap a k f+cap a k g :=
  rim_add a k (cone _ f) (cone _ g)
theorem rim_cycle (a : ℕ→X) (k : ℕ) (f : Co X) : rim a k (delta f)=0 := by
  induction k generalizing f with
  | zero => exact delta_empty _
  | succ k ih => simp only [rim,cone_delta,rim_add,ih,add_zero,CharTwo.add_self_eq_zero]
theorem cap_delta (a : ℕ→X) (k : ℕ) (f : Co X) : cap a k (delta f)=rim a k f := by
  rw [cap,cone_delta,rim_add,rim_cycle,add_zero]
theorem cone_flip (a : X) (f : Co X) : cone a (pull Neg.neg f)=pull Neg.neg (cone (-a) f) := by
  funext s; simp [cone,pull]
theorem rim_flip (a : ℕ→X) (k : ℕ) (f : Co X) : rim a k (pull Neg.neg f)=rim a k f := by
  induction k generalizing f with
  | zero => simp [rim,pull]
  | succ k ih => rw [rim,rim,cone_flip,cone_flip,ih,ih,neg_neg,add_comm]
theorem rim_decomp (a : ℕ→X) (k : ℕ) (f : Co X) : rim a (k+1) f=cap a k f+cap a k (pull Neg.neg f) := by
  rw [rim,cap,cap,cone_flip,rim_flip]
inductive Start (a : ℕ→X) : ℕ→Multiset X→Prop where
  | zero : Start a 0 0
  | pos {k s} : Start a k s → Start a (k+1) (a k::ₘs)
  | neg {k s} : Start a k s → Start a (k+1) (-a k::ₘs)
theorem start_card {a : ℕ→X} {k s} (H : Start a k s) : s.card=k := by
  induction H with | zero => rfl | pos _ ih => simp [ih] | neg _ ih => simp [ih]
theorem rim_congr (a : ℕ→X) (k : ℕ) {f g : Co X} (h : ∀ s,Start a k s → f s=g s) : rim a k f=rim a k g := by
  induction k generalizing f g with
  | zero => exact h _ .zero
  | succ k ih =>
    rw [rim,rim]
    exact congrArg₂ (·+·) (ih (fun s hs => h _ (.pos hs))) (ih (fun s hs => h _ (.neg hs)))
theorem cap_congr (a : ℕ→X) (k : ℕ) {f g : Co X} (h : ∀ s,Start a (k+1) s → f s=g s) : cap a k f=cap a k g :=
  rim_congr _ _ (fun s hs => h _ (.pos hs))
end
end OMA.Aux184814.Parity

/- Each original simplex is in a convex orthant face of the cross-polytope. Refinement stays in that face and controls the diameter. -/

namespace OMA.Aux184814
open Set Multiset Parity
open scoped BigOperators Topology
noncomputable section
def axis (p i : ℕ) (j : Fin p) : ℝ := if j.val=i then 1 else 0
def sgn (b : Bool) : ℝ := if b then 1 else -1
def face {p : ℕ} (σ : ℕ→Bool) : Set (D p) :=
  {x | (∀ j : Fin p,0 ≤ sgn (σ j)*x j) ∧ (∑ j : Fin p,sgn (σ j)*x j)=1}
theorem face_convex {p : ℕ} (σ : ℕ→Bool) : Convex ℝ (face (p:=p) σ) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1,hx2⟩:=hx
  obtain ⟨hy1,hy2⟩:=hy
  have he (j : Fin p) : sgn (σ j)*(a • x+b • y) j=a*(sgn (σ j)*x j)+b*(sgn (σ j)*y j) := by
    change _*(a*x j+b*y j)=_; ring
  constructor
  · intro j; rw [he]; positivity [hx1 j,hy1 j]
  · simp only [he,Finset.sum_add_distrib,←Finset.mul_sum,hx2,hy2,mul_one,hab]
theorem face_sub {p : ℕ} (σ : ℕ→Bool) : face (p:=p) σ ⊆ surf p := by
  rintro x ⟨hx,hs⟩
  change ∑ i,|x i|=1
  apply Eq.trans _ hs
  apply Finset.sum_congr rfl
  intro i _
  have h:=hx i
  cases he:σ i <;> simp [sgn,he] at h ⊢ <;> assumption
theorem axis_in {p i : ℕ} (hi : i<p) (σ : ℕ→Bool) : sgn (σ i) • axis p i∈face σ := by
  let t : Fin p:=⟨i,hi⟩
  have he (j : Fin p) : sgn (σ j)*(sgn (σ i) • axis p i) j=if j=t then 1 else 0 := by
    by_cases h : j=t
    · subst j; change sgn (σ i)*(sgn (σ i)*(if i=i then 1 else 0))=_; cases he:σ i <;> simp [sgn,he]
    · have hne : j.val≠i := by intro hj; exact h (Fin.ext hj)
      simp [axis,h,hne]
  constructor
  · intro j; rw [he]; split <;> norm_num
  · simp only [he]; simp
theorem start_sign {p k : ℕ} {s : Multiset (D p)} (H : Start (axis p) k s) :
    ∃ σ : ℕ→Bool,∀ v∈s,∃ i<k,v=sgn (σ i) • axis p i := by
  classical
  induction H with
  | zero => exact ⟨fun _=>false,by simp⟩
  | @pos k s H ih =>
    obtain ⟨σ,hσ⟩:=ih
    refine ⟨Function.update σ k true,?_⟩
    intro v hv
    rcases Multiset.mem_cons.mp hv with rfl|h
    · exact ⟨k,by omega,by simp [sgn]⟩
    · obtain ⟨i,hi,rfl⟩:=hσ v h
      exact ⟨i,by omega,by rw [Function.update_of_ne hi.ne]⟩
  | @neg k s H ih =>
    obtain ⟨σ,hσ⟩:=ih
    refine ⟨Function.update σ k false,?_⟩
    intro v hv
    rcases Multiset.mem_cons.mp hv with rfl|h
    · exact ⟨k,by omega,by simp [sgn]⟩
    · obtain ⟨i,hi,rfl⟩:=hσ v h
      exact ⟨i,by omega,by rw [Function.update_of_ne hi.ne]⟩
theorem start_face {p k : ℕ} {s : Multiset (D p)} (hk : k≤p) (H : Start (axis p) k s) :
    ∃ σ : ℕ→Bool,∀ v∈s,v∈face σ := by
  obtain ⟨σ,h⟩:=start_sign H
  refine ⟨σ,?_⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩:=h v hv
  exact axis_in (hi.trans_le hk) σ
theorem surf_norm {p : ℕ} {x : D p} (h : x∈surf p) : ‖x‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  exact (Finset.single_le_sum (s:=Finset.univ) (f:=fun j=>|x j|) (fun _ _=>abs_nonneg _) (Finset.mem_univ i)).trans_eq h
theorem geom_refine {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set X} (hA : Convex ℝ A) (n k l : ℕ) (hk : k≤n+1) {s : Multiset X}
    (hc : s.card=k) (hS : ∀ v∈s,v∈A) {r : ℝ} (hr : 0≤r) (hd : diamLE s r)
    {f g : Co X} (H : ∀ t : Multiset X,t.card=k → (∀ v∈t,v∈A) → diamLE t ((factor n)^l*r) → f t=g t) :
    refineCo mid k l f s=refineCo mid k l g s := by
  classical
  induction l generalizing s r with
  | zero => exact H s hc hS (by simpa using hd)
  | succ l ih =>
    simp only [refineCo,Function.iterate_succ_apply']
    apply subd_congr
    intro t ht
    apply ih (flag_card ht) (flag_convex ht hA hS) (mul_nonneg (factor_nn n) hr) (flag_diam ht (hc.le.trans hk) hr hd)
    intro u hcu hA' hd'
    apply H u hcu hA'
    simpa [pow_succ,mul_assoc] using hd'
theorem localized {n k l : ℕ} (hk : k≤n+1) {s : Multiset (D (n+1))} (hs : Start (axis (n+1)) k s)
    {f g : Co (D (n+1))} (H : ∀ t : Multiset (D (n+1)),t.card=k → (∀ v∈t,v∈surf (n+1)) →
      diamLE t (factor n^l*2) → f t=g t) : refineCo mid k l f s=refineCo mid k l g s := by
  obtain ⟨σ,hσ⟩:=start_face hk hs
  have hNorm (v) (hv : v∈s) := surf_norm (face_sub σ (hσ v hv))
  have hd : diamLE s 2 := by
    intro x hx y hy
    rw [dist_eq_norm]; exact (norm_sub_le ..).trans (by linarith [hNorm x hx,hNorm y hy])
  apply geom_refine (face_convex σ) n k l hk (start_card hs) hσ (by norm_num) hd
  exact fun t hc hm => H t hc (fun v hv=>face_sub σ (hm v hv))
end
end OMA.Aux184814

/- On successively larger equators, the parity index stays one. In the top dimension there are too few distinct noncomplementary labels, forcing the index to vanish. -/

namespace OMA.Aux184814
open Multiset Set Filter Parity
open scoped Topology
noncomputable section
theorem tucker {n : ℕ} (tag : D (n+1)→Lab n) {ε : ℝ} (hε : 0<ε)
    (hOdd : ∀ x∈surf (n+1),tag (-x)=Parity.flip (tag x))
    (hlocal : ∀ x∈surf (n+1),∀ y∈surf (n+1),dist x y<ε → Parity.flip (tag x)≠tag y) : False := by
  classical
  have ht : Tendsto (fun l : ℕ => factor n^l*2) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (factor_nn n) (factor_lt n)).mul_const (2:ℝ)
  obtain ⟨l,hl⟩:=(ht.eventually (gt_mem_nhds hε)).exists
  let a:=axis (n+1)
  let P (k : ℕ) := pull tag (index (n:=n) k)
  let R (k : ℕ) := refineCo mid k l (P k)
  have gs (s : Multiset (D (n+1))) (hs : ∀ v∈s,v∈surf (n+1)) (hD : diamLE s (factor n^l*2)) : good (s.map tag) := by
    intro v hv hf
    obtain ⟨x,hx,rfl⟩:=Multiset.mem_map.mp hv
    obtain ⟨y,hy,he⟩:=Multiset.mem_map.mp hf
    exact (hlocal x (hs _ hx) y (hs _ hy) ((hD _ hx _ hy).trans_lt hl)) he.symm
  have mirrorMap (s : Multiset (D (n+1))) (hs : ∀ v∈s,v∈surf (n+1)) : (s.map Neg.neg).map tag=mirror (s.map tag) := by
    simp only [mirror,Multiset.map_map]
    apply Multiset.map_congr rfl
    exact fun x hx => hOdd x (hs x hx)
  have loc (k : ℕ) (s : Multiset (D (n+1))) (hs : ∀ v∈s,v∈surf (n+1)) (hD : diamLE s (factor n^l*2)) :
      (P (k+1) + pull Neg.neg (P (k+1))) s=delta (P k) s := by
    rw [show delta (P k) s=delta (index k) (s.map tag) from congrFun (delta_pull tag (index k)) s,
      index_step k (gs s hs hD)]
    change _ + index (k+1) ((s.map Neg.neg).map tag)=_
    rw [mirrorMap s hs]; rfl
  have cycle (k : ℕ) (hk : k+1≤n+1) : rim a (k+1) (R (k+1))=rim a k (R k) := by
    rw [rim_decomp]
    have hnatur : pull Neg.neg (R (k+1))=refineCo mid (k+1) l (pull Neg.neg (P (k+1))) :=
      (refine_pull mid mid Neg.neg mid_neg _ _ _).symm
    rw [hnatur,←cap_add]
    change cap a k (refineCo mid (k+1) l (P (k+1)) + refineCo mid (k+1) l (pull Neg.neg (P (k+1))))=_
    rw [←refine_add]
    calc
      _ = cap a k (refineCo mid (k+1) l (delta (P k))) := cap_congr a k (fun s hs => localized hk hs (fun t _ ht' hd => loc k t ht' hd))
      _ = _ := by rw [refine_delta,cap_delta]
  have ebase (j : ℕ) : refineCo mid 0 j (P 0) 0=1 := by
    induction j with
    | zero => simp [refineCo,P,pull,index]
    | succ j ih => simpa [refineCo,Function.iterate_succ_apply',subd] using ih
  have hh (k : ℕ) (hk : k≤n+1) : rim a k (R k)=1 := by
    induction k with
    | zero => exact ebase l
    | succ k ih => rw [cycle k hk,ih (by omega)]
  have z (k j : ℕ) : refineCo mid k j (0 : Co (D (n+1)))=0 := by
    have h:=refine_add (mid (X:=D (n+1))) k j 0 0
    simpa [CharTwo.add_self_eq_zero] using h
  have rz (k : ℕ) : rim a k (0 : Co (D (n+1)))=0 := by
    have h:=rim_add a k 0 0
    simpa [CharTwo.add_self_eq_zero] using h
  have htop : rim a (n+1) (R (n+1))=0 := by
    calc
      _ = rim a (n+1) (refineCo mid (n+1) l 0) := by
        apply rim_congr
        intro s hs
        apply localized le_rfl hs
        intro t hc ht' hd
        have hbad : ¬(t.map tag).Nodup := by
          intro h
          have hcard:=card_good (gs t ht' hd) h
          simp [hc] at hcard
        exact index_degenerate (n+1) _ hbad
      _ = _ := by rw [z,rz]
  exact zero_ne_one (htop.symm.trans (hh _ le_rfl))
end
end OMA.Aux184814

open OMA.Aux184814 in
theorem OMA.solution : type_of% @OMA.S_mo_184814.main := by
  intro m n hm hn ρ f hf
  have hn0 : 0<n := by omega
  obtain ⟨U,hUc,hU⟩:=lift_cross (ρ (τ hm)) (invol_action hm ρ) (n+1) le_rfl
  change ∃ x,alt ρ f x=0
  by_contra! h
  let g (x : surf (n+1)) : D n := WithLp.ofLp (alt ρ f (U x))
  have hg : Continuous g := (PiLp.continuous_ofLp 2 _).comp ((alt_cont ρ hf).comp hUc)
  have hge (x) : g x≠0 := by
    intro hw
    exact h (U x) (WithLp.ofLp_injective 2 hw)
  have ho (x) : g (opp x)= -g x := by
    dsimp only [g]; rw [hU,alt_transpose]; rfl
  obtain ⟨tag,ε,hε,hodd,hlocal⟩:=labeling hn0 g hg hge ho
  exact tucker tag hε hodd hlocal
