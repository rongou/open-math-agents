import OMAStatements.S_oeis_a273464
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Group.ForwardDiff

/-! # Deletion identities for finite matchings

An edge is recorded by its two endpoints. A matching is a subset
whose distinct edges share no endpoint. Deleting a vertex splits the
matchings according to the unique incident edge, if there is one.
Marking one of the k edges gives the second identity.
-/

namespace Conjectures.Matching
open Finset
noncomputable section
open scoped Classical
variable {V : Type*} [DecidableEq V]
abbrev Edge (V : Type*) := V × V

def touches (e : Edge V) (v : V) := e.1=v ∨ e.2=v
def apart (e f : Edge V) := ¬touches f e.1 ∧ ¬touches f e.2
def legal (s : Finset (Edge V)) := ∀ e∈s, ∀ f∈s, e≠f → apart e f
def family (B : Finset (Edge V)) := B.powerset.filter legal

def hide (B : Finset (Edge V)) (v : V) := B.filter fun e => ¬touches e v
def eraseEnds (B : Finset (Edge V)) (e : Edge V) := hide (hide B e.1) e.2
def incident (B : Finset (Edge V)) (v : V) := B.filter fun e => touches e v

omit [DecidableEq V] in
theorem apart_symm {e f : Edge V} (h : apart e f) : apart f e := by
  unfold apart touches at *
  grind

omit [DecidableEq V] in
theorem mem_family {B s : Finset (Edge V)} : s∈family B ↔ s⊆B ∧ legal s := by
  simp [family]

omit [DecidableEq V] in
theorem mem_hide {B : Finset (Edge V)} {e : Edge V} {v : V} :
    e∈hide B v ↔ e∈B ∧ ¬touches e v := Finset.mem_filter

omit [DecidableEq V] in
theorem mem_erase {B : Finset (Edge V)} {e f : Edge V} :
    f∈eraseEnds B e ↔ f∈B ∧ apart e f := by
  simp only [eraseEnds,hide,mem_filter,apart]
  tauto

omit [DecidableEq V] in
theorem erased_absent {B : Finset (Edge V)} {s : Finset (Edge V)} {e : Edge V}
    (h : s∈family (eraseEnds B e)) : e∉s := by
  intro he
  exact (mem_erase.mp ((mem_family.mp h).1 he)).2.1 (Or.inl rfl)

theorem insert_bijection {B : Finset (Edge V)} {e : Edge V} (he : e∈B) :
    (family B).filter (fun s => e∈s) =
      (family (eraseEnds B e)).image (insert e) := by
  ext s
  constructor
  · intro h
    obtain ⟨hs,hes⟩ := mem_filter.mp h
    obtain ⟨hb,hl⟩ := mem_family.mp hs
    apply mem_image.mpr
    refine ⟨s.erase e,mem_family.mpr ⟨?_,?_⟩,insert_erase hes⟩
    · intro f hf
      obtain ⟨hne,hf⟩ := Finset.mem_erase.mp hf
      exact (Conjectures.Matching.mem_erase).mpr ⟨hb hf,hl _ hes _ hf hne.symm⟩
    · intro f hf g hg hne
      exact hl _ (Finset.mem_of_mem_erase hf) _ (Finset.mem_of_mem_erase hg) hne
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    obtain ⟨hb,hl⟩ := mem_family.mp ht
    refine mem_filter.mpr ⟨mem_family.mpr ⟨?_,?_⟩,mem_insert_self ..⟩
    · intro f hf
      rcases mem_insert.mp hf with rfl | hf
      · exact he
      · exact (mem_erase.mp (hb hf)).1
    · intro f hf g hg hne
      rcases mem_insert.mp hf with heq | hft <;> rcases mem_insert.mp hg with geq | hgt
      · exact False.elim (hne (heq.trans geq.symm))
      · exact heq ▸ (mem_erase.mp (hb hgt)).2
      · exact geq ▸ apart_symm (mem_erase.mp (hb hft)).2
      · exact hl _ hft _ hgt hne

theorem insert_inj {B : Finset (Edge V)} (e : Edge V) :
    Set.InjOn (insert e) (family (eraseEnds B e) : Set (Finset (Edge V))) := by
  intro s hs t ht h
  have e' := congrArg (fun x : Finset (Edge V) => x.erase e) h
  simpa only [erase_insert (erased_absent hs),erase_insert (erased_absent ht)] using e'

theorem weighted_insert {B : Finset (Edge V)} {e : Edge V} (he : e∈B) (f : ℕ → ℤ) :
    ∑ s ∈ (family B).filter (fun s => e∈s), f s.card =
      ∑ t ∈ family (eraseEnds B e), f (t.card+1) := by
  rw [insert_bijection he,sum_image (insert_inj e)]
  exact sum_congr rfl fun t ht => by rw [card_insert_of_notMem (erased_absent ht)]

def count (B : Finset (Edge V)) (k : ℕ) : ℤ := ∑ s∈family B, if s.card=k then 1 else 0

theorem marked {V : Type*} [DecidableEq V] (B : Finset (Edge V)) (k : ℕ) :
    ((k+1 : ℕ) : ℤ)*count B (k+1)=∑ e∈B, count (eraseEnds B e) k := by
  let f (j : ℕ) : ℤ := if j=k+1 then 1 else 0
  have single (e : Edge V) (he : e∈B) :
      count (eraseEnds B e) k=∑ s∈(family B).filter (fun s => e∈s), f s.card := by
    rw [weighted_insert he]
    simp [count,f]
  rw [sum_congr rfl single]
  simp_rw [sum_filter]
  rw [sum_comm,count,mul_sum]
  apply sum_congr rfl
  intro s hs
  have sub := (mem_family.mp hs).1
  have eq : B.filter (fun e => e∈s)=s := by ext x; simp; exact fun h => sub h
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul]
  by_cases h : s.card=k+1 <;> simp [f,h]

omit [DecidableEq V] in
theorem family_hide (B : Finset (Edge V)) (v : V) :
    family (hide B v)=(family B).filter (fun s => ∀ e∈s, ¬touches e v) := by
  ext s
  simp only [mem_family,mem_filter,hide]
  constructor
  · rintro ⟨h,hl⟩
    exact ⟨⟨fun _ he => (mem_filter.mp (h he)).1,hl⟩,fun _ he => (mem_filter.mp (h he)).2⟩
  · rintro ⟨⟨h,hl⟩,hv⟩
    exact ⟨fun _ he => mem_filter.mpr ⟨h he,hv _ he⟩,hl⟩

omit [DecidableEq V] in
theorem clash {e f : Edge V} {v : V} (h : apart e f) (he : touches e v) (hf : touches f v) :
    False := by
  rcases he with he|he
  · exact h.1 (he ▸ hf)
  · exact h.2 (he ▸ hf)

theorem weighted_hide (B : Finset (Edge V)) (v : V) (f : ℕ → ℤ) :
    ∑ s∈family B, f s.card = ∑ s∈family (hide B v), f s.card +
      ∑ e∈incident B v, ∑ t∈family (eraseEnds B e), f (t.card+1) := by
  have bridge (e : Edge V) (he : e∈incident B v) :
      ∑ t∈family (eraseEnds B e), f (t.card+1)=
        ∑ s∈family B, if e∈s then f s.card else 0 := by
    rw [← weighted_insert (mem_filter.mp he).1,sum_filter]
  rw [sum_congr rfl bridge,sum_comm (s := incident B v),family_hide,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro s hs
  obtain ⟨sub,hl⟩ := mem_family.mp hs
  by_cases clean : ∀ e∈s, ¬touches e v
  · rw [if_pos clean]
    have z : ∑ e∈incident B v, (if e∈s then f s.card else 0)=0 :=
      sum_eq_zero fun e he => if_neg (fun hes => clean _ hes (mem_filter.mp he).2)
    rw [z,add_zero]
  · rw [if_neg clean,zero_add]
    push Not at clean
    obtain ⟨e,hes,hev⟩ := clean
    rw [sum_eq_single e,if_pos hes]
    · intro g hg hge
      exact if_neg (fun hgs => clash (hl g hgs e hes hge) (mem_filter.mp hg).2 hev)
    · exact fun h => (h (mem_filter.mpr ⟨sub hes,hev⟩)).elim

theorem delete_count (B : Finset (Edge V)) (v : V) (k : ℕ) :
    count B (k+1)=count (hide B v) (k+1)+∑ e∈incident B v, count (eraseEnds B e) k := by
  simpa only [count,Nat.add_right_cancel_iff] using
    weighted_hide B v (fun j : ℕ => if j=k+1 then 1 else 0)

omit [DecidableEq V] in
theorem zero_count (B : Finset (Edge V)) : count B 0=1 := by
  unfold count
  rw [sum_eq_single ∅]
  · simp
  · intro s _ hn
    simp [hn]
  · intro h
    exact (h (mem_family.mpr ⟨empty_subset _,by simp [legal]⟩)).elim

end
end Conjectures.Matching

/-! # Lozenges in a triangle in barycentric coordinates

For side length m+2, downward unit triangles have nonnegative integer
coordinates adding to m. Upward triangles have coordinate sum m+1.
A lozenge joins a downward triangle to the upward triangle obtained by
increasing one coordinate. A matching of such pairs specifies a unique
tiling, with all remaining unit triangles used singly.
-/

namespace Conjectures.Lozenge
open Finset Conjectures.Matching
abbrev Pos := ℤ × ℤ × ℤ
abbrev Facing := OMA.S_oeis_a273464.Facing
abbrev Vtx := Facing × Pos

def nonneg (p : Pos) := 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2
instance (p : Pos) : Decidable (nonneg p) := by unfold nonneg; infer_instance
def total (p : Pos) := p.1+p.2.1+p.2.2

def dir : Fin 3 → Pos
  | 0 => (1,0,0)
  | 1 => (0,1,0)
  | 2 => (0,0,1)

theorem dir_total (i : Fin 3) : total (dir i)=1 := by fin_cases i <;> rfl
theorem dir_nonneg (i : Fin 3) : nonneg (dir i) := by fin_cases i <;> decide +revert
theorem dir_inj : Function.Injective dir := by decide +revert

theorem total_add (p q : Pos) : total (p+q)=total p+total q := by dsimp [total]; ring
theorem total_sub (p q : Pos) : total (p-q)=total p-total q := by dsimp [total]; ring

theorem nonneg_add {p q : Pos} (hp : nonneg p) (hq : nonneg q) : nonneg (p+q) := by
  dsimp [nonneg] at *
  omega

def step : Vtx → Fin 3 → Vtx
  | (.down,p),i => (.up,p+dir i)
  | (.up,p),i => (.down,p-dir i)

def edge (p : Pos) (i : Fin 3) : Edge Vtx := ((.down,p),(.up,p+dir i))

def around : Vtx → Fin 3 → Edge Vtx
  | (.down,p),i => edge p i
  | (.up,p),i => edge (p-dir i) i

def coords (a b c : ℕ) : Pos := ((a : ℤ),(b : ℤ),(c : ℤ))

def bases (m : ℕ) : Finset Pos := (range (m+1)).biUnion fun a =>
  (range (m-a+1)).image fun b => coords a b (m-a-b)

theorem mem_bases {m : ℕ} {p : Pos} : p∈bases m ↔ nonneg p ∧ total p=m := by
  rcases p with ⟨a,b,c⟩
  simp only [bases,mem_biUnion,mem_image,mem_range,coords,Prod.mk.injEq,nonneg,total]
  constructor
  · rintro ⟨i,hi,j,hj,ha,hb,hc⟩
    omega
  · rintro ⟨hp,h⟩
    exact ⟨a.toNat,by omega,b.toNat,by omega,by omega,by omega,by omega⟩

theorem sum_bases {A : Type*} [AddCommMonoid A] (m : ℕ) (f : Pos → A) :
    ∑ p∈bases m, f p=∑ a∈range (m+1), ∑ b∈range (m-a+1), f (coords a b (m-a-b)) := by
  rw [bases,sum_biUnion]
  · apply sum_congr rfl
    intro a _
    rw [sum_image]
    intro i _ j _ eq
    have h : (i:ℤ)=(j:ℤ) := congrArg (fun p : Pos => p.2.1) eq
    exact_mod_cast h
  · intro a _ b _ h
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,eq⟩ := mem_image.mp hy
    have e : (a:ℤ)=(b:ℤ) := (congrArg (fun p : Pos => p.1) eq).symm
    exact h (by exact_mod_cast e)

def board (m : ℕ) := (bases m).biUnion fun p => univ.image (edge p)

theorem edge_inj (p : Pos) : Function.Injective (edge p) := by
  intro i j h
  have hh := congrArg (fun e : Edge Vtx => e.2.2) h
  exact dir_inj (add_left_cancel hh)

theorem sum_board {A : Type*} [AddCommMonoid A] (m : ℕ) (f : Edge Vtx → A) :
    ∑ e∈board m, f e=∑ p∈bases m, ∑ i : Fin 3, f (edge p i) := by
  rw [board,sum_biUnion]
  · exact sum_congr rfl fun p _ => sum_image (edge_inj p).injOn
  · intro p _ q _ hp
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,eq⟩ := mem_image.mp he'
    exact hp (congrArg (fun e : Edge Vtx => e.1.2) eq).symm

theorem mem_board {m : ℕ} {e : Edge Vtx} : e∈board m ↔
    ∃ p∈bases m, ∃ i : Fin 3, edge p i=e := by simp [board]

def level (m : ℕ) (v : Vtx) := total v.2=(m : ℤ)+if v.1=.up then 1 else 0
def inside (m : ℕ) (v : Vtx) := nonneg v.2 ∧ level m v

theorem step_level {m : ℕ} {v : Vtx} (h : level m v) (i : Fin 3) : level m (step v i) := by
  rcases v with ⟨_ | _,p⟩ <;> simp [level,step,total_add,total_sub,dir_total] at * <;> omega

theorem around_incident (v : Vtx) (i : Fin 3) : touches (around v i) v := by
  rcases v with ⟨_ | _,p⟩ <;> simp [touches,around,edge]

theorem around_vertices (v x : Vtx) (i : Fin 3) :
    touches (around v i) x ↔ x=v ∨ x=step v i := by
  rcases v with ⟨_ | _,p⟩ <;> simp only [touches,around,edge,step,sub_add_cancel] <;> grind

theorem around_inj (v : Vtx) : Function.Injective (around v) := by
  rcases v with ⟨_ | _,p⟩
  · exact edge_inj p
  · intro i j h
    have e := congrArg (fun e : Edge Vtx => e.1.2) h
    exact dir_inj (sub_right_injective e)

theorem around_mem {m : ℕ} (v : Vtx) (i : Fin 3) :
    around v i∈board m ↔ inside m v ∧ inside m (step v i) := by
  have ed (p : Pos) : edge p i∈board m ↔ p∈bases m := by
    rw [mem_board]
    constructor
    · rintro ⟨q,hq,j,h⟩
      have e : q=p := congrArg (fun e : Edge Vtx => e.1.2) h
      exact e ▸ hq
    · exact fun h => ⟨p,h,i,rfl⟩
  rcases v with ⟨_ | _,p⟩
  · change edge p i∈board m ↔ _
    rw [ed,mem_bases]
    simp only [inside,level,step,reduceCtorEq,if_false,add_zero,if_true,total_add,dir_total]
    exact ⟨fun ⟨h,e⟩ => ⟨⟨h,e⟩,nonneg_add h (dir_nonneg i),by omega⟩,fun h => h.1⟩
  · change edge (p-dir i) i∈board m ↔ _
    rw [ed,mem_bases]
    simp only [inside,level,step,reduceCtorEq,if_false,add_zero,if_true,total_sub,dir_total]
    refine ⟨fun ⟨h,e⟩ => ⟨⟨?_,by omega⟩,h,e⟩,fun h => h.2⟩
    exact sub_add_cancel p (dir i) ▸ nonneg_add h (dir_nonneg i)

theorem covers {m : ℕ} {e : Edge Vtx} (he : e∈board m) {v : Vtx} (hv : touches e v) :
    ∃ i, around v i=e := by
  obtain ⟨p,_,i,rfl⟩ := mem_board.mp he
  rcases hv with rfl|rfl <;> exact ⟨i,by simp [around,edge]⟩

end Conjectures.Lozenge

/-! # Local evaluation by deleting triangles

Deleting a finite list of vertices changes each matching count by a
sum of smaller matching counts. At a fixed order the recursion only
inspects a bounded neighborhood of the list. Global matching numbers
enter as the values on the empty deletion list.
-/

namespace Conjectures.Lozenge
open Finset Conjectures.Matching

def translate (p : Pos) (v : Vtx) : Vtx := (v.1,p+v.2)
theorem translate_inj (p : Pos) : Function.Injective (translate p) := by
  rintro ⟨g,a⟩ ⟨h,b⟩ e
  obtain ⟨rfl,eq⟩ : g=h ∧ p+a=p+b := Prod.mk.inj e
  exact Prod.ext rfl (add_left_cancel eq)

theorem translate_step (p : Pos) (v : Vtx) (i : Fin 3) :
    step (translate p v) i=translate p (step v i) := by
  rcases v with ⟨_ | _,q⟩ <;> simp [translate,step,add_assoc,add_sub_assoc]

noncomputable def blocked (B : Finset (Edge Vtx)) : List Vtx → Finset (Edge Vtx)
  | [] => B
  | v::F => hide (blocked B F) v

theorem blocked_mem (B : Finset (Edge Vtx)) (F : List Vtx) (e : Edge Vtx) :
    e∈blocked B F ↔ e∈B ∧ ∀ v∈F, ¬touches e v := by
  induction F with
  | nil => simp [blocked]
  | cons v F ih => simp only [blocked,hide,mem_filter,ih,List.forall_mem_cons]; tauto

def allowedStep (p : Pos) (F : List Vtx) (v : Vtx) (i : Fin 3) :=
  nonneg (p+v.2) ∧ nonneg (p+(step v i).2) ∧ v∉F ∧ step v i∉F

instance (p : Pos) (F : List Vtx) (v : Vtx) (i : Fin 3) : Decidable (allowedStep p F v i) := by
  unfold allowedStep; infer_instance

theorem level_trans {m : ℕ} {p : Pos} (hp : p∈bases m) {v : Vtx} (hv : level 0 v) :
    level m (translate p v) := by
  have e := (mem_bases.mp hp).2
  dsimp [level,translate] at *
  rw [total_add,e,hv]
  simp

theorem available {m : ℕ} {p : Pos} (hp : p∈bases m) (F : List Vtx)
    (v : Vtx) (hv : level 0 v) (i : Fin 3) :
    around (translate p v) i∈blocked (board m) (F.map (translate p)) ↔ allowedStep p F v i := by
  classical
  rw [blocked_mem,around_mem,translate_step]
  have lev := level_trans hp hv
  have lev' := level_trans hp (step_level hv i)
  simp only [inside,lev,lev',and_true,List.forall_mem_map,around_vertices,translate_step,
    (translate_inj p).eq_iff,allowedStep]
  dsimp only [translate]
  grind

theorem incident_blocked {m : ℕ} {p : Pos} (hp : p∈bases m) (F : List Vtx)
    (v : Vtx) (hv : level 0 v) :
    incident (blocked (board m) (F.map (translate p))) (translate p v)=
      (univ.filter (allowedStep p F v)).image (around (translate p v)) := by
  classical
  ext e
  constructor
  · intro h
    obtain ⟨hm,ht⟩ := mem_filter.mp h
    obtain ⟨i,rfl⟩ := covers ((blocked_mem ..).mp hm).1 ht
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(available hp F v hv i).mp hm⟩,rfl⟩
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(available hp F v hv i).mpr (mem_filter.mp hi).2,around_incident ..⟩

theorem erase_around (B : Finset (Edge Vtx)) (v : Vtx) (i : Fin 3) :
    eraseEnds B (around v i)=hide (hide B v) (step v i) := by
  classical
  rcases v with ⟨_ | _,q⟩
  · rfl
  · ext e
    simp only [eraseEnds,mem_hide,around,edge,step,sub_add_cancel]
    tauto

def three {A : Type*} [Add A] (f : Fin 3 → A) := f 0+f 1+f 2

theorem sum_three {A : Type*} [AddCommMonoid A] (f : Fin 3 → A) :
    (∑ i : Fin 3, f i)=three f := by simp [Fin.sum_univ_three,three,add_assoc]

def removeValues {A : Type*} [AddCommGroup A] (p : Pos) (prev : List Vtx → A) (start : A) :
    List Vtx → A
  | [] => start
  | v::F => removeValues p prev start F - three (fun i =>
      if allowedStep p F v i then prev (step v i::v::F) else 0)

def localValue {A : Type*} [AddCommGroup A] (p : Pos) (c : ℕ → A) : ℕ → List Vtx → A
  | 0 => fun _ => c 0
  | k+1 => removeValues p (localValue p c k) (c (k+1))

noncomputable def remaining (m : ℕ) (p : Pos) (F : List Vtx) := blocked (board m) (F.map (translate p))

theorem local_count {m : ℕ} {p : Pos} (hp : p∈bases m) (k : ℕ) (F : List Vtx)
    (hF : ∀ v∈F, level 0 v) :
    localValue p (count (board m)) k F=count (remaining m p F) k := by
  induction k generalizing F with
  | zero => simp [localValue,zero_count]
  | succ k ih =>
    induction F with
    | nil => rfl
    | cons v F htail =>
      obtain ⟨hv,hs⟩ := List.forall_mem_cons.mp hF
      have h := delete_count (remaining m p F) (translate p v) k
      change localValue p (count (board m)) (k+1) F - three _=
        count (hide (remaining m p F) (translate p v)) (k+1)
      rw [htail hs]
      apply sub_eq_of_eq_add
      convert h using 1
      rw [remaining,incident_blocked hp F v hv,sum_image (around_inj _).injOn,sum_filter,sum_three]
      congr 1
      apply congrArg three
      funext i
      by_cases ok : allowedStep p F v i
      · simp only [if_pos ok]
        rw [ih _ (by simp only [List.forall_mem_cons]; exact ⟨step_level hv i,hv,hs⟩)]
        rw [erase_around,translate_step]
        rfl
      · simp only [if_neg ok]

def seeds (i : Fin 3) : List Vtx := [(.up,dir i),(.down,0)]

theorem seed_level (i : Fin 3) : ∀ v∈seeds i, level 0 v := by
  simp [seeds,level,dir_total,show total 0=0 from rfl]

theorem root_count {m : ℕ} {p : Pos} (hp : p∈bases m) (i : Fin 3) (k : ℕ) :
    localValue p (count (board m)) k (seeds i)=count (eraseEnds (board m) (edge p i)) k := by
  rw [local_count hp _ _ (seed_level i)]
  simp [remaining,seeds,translate,blocked,eraseEnds,edge]

theorem lozenge_count (m k : ℕ) :
    ((k+1 : ℕ) : ℤ)*count (board m) (k+1)=
      ∑ p∈bases m, three (fun i => localValue p (count (board m)) k (seeds i)) := by
  rw [marked,sum_board]
  apply sum_congr rfl
  intro p hp
  simp_rw [root_count hp]
  apply sum_three

end Conjectures.Lozenge

/-! # Range and linearity of matching deletion

At order k every recursive deletion can move at most k coordinate
units from its initial triangles. The coefficients of the resulting
linear combination of global counts are therefore constant once
all distances to the corresponding sides exceed this range.
-/

namespace Conjectures.Lozenge
open Finset Conjectures.Matching

def cap (L : ℕ) (p : Pos) : Pos := (min p.1 L,min p.2.1 L,min p.2.2 L)
def below (d : ℕ) (v : Vtx) :=
  -(d:ℤ) ≤ v.2.1 ∧ -(d:ℤ) ≤ v.2.2.1 ∧ -(d:ℤ) ≤ v.2.2.2

theorem below_mono {d e : ℕ} (h : d ≤ e) {v : Vtx} (hv : below d v) : below e v := by
  dsimp [below] at *; omega

theorem below_step {v : Vtx} {d : ℕ} (hv : below d v) (i : Fin 3) : below (d+1) (step v i) := by
  rcases v with ⟨_ | _,p⟩ <;> fin_cases i <;> dsimp [below,step,dir] at * <;> omega

theorem cap_visible {L d : ℕ} {p q : Pos} (e : cap L p=cap L q) {v : Vtx}
    (hd : d ≤ L) (hv : below d v) : nonneg (p+v.2) ↔ nonneg (q+v.2) := by
  simp only [cap,Prod.mk.injEq] at e
  dsimp [nonneg,below] at *
  omega

theorem local_cap {A : Type*} [AddCommGroup A] (c : ℕ → A) {L : ℕ} {p q : Pos}
    (e : cap L p=cap L q) (k d : ℕ) (hkd : d+k ≤ L) (F : List Vtx)
    (hb : ∀ v∈F, below d v) : localValue p c k F=localValue q c k F := by
  induction k generalizing d F with
  | zero => rfl
  | succ k ih =>
    induction F with
    | nil => rfl
    | cons v F tail =>
      obtain ⟨hv,hF⟩ := List.forall_mem_cons.mp hb
      change localValue p c (k+1) F - three _=localValue q c (k+1) F - three _
      rw [tail hF]
      congr 1
      apply congrArg three
      funext i
      have ho : allowedStep p F v i ↔ allowedStep q F v i := by
        unfold allowedStep
        rw [cap_visible e (by omega) hv,cap_visible e (by omega) (below_step hv i)]
      by_cases ok : allowedStep p F v i
      · rw [if_pos ok,if_pos (ho.mp ok)]
        apply ih (d+1) (by omega)
        simp only [List.forall_mem_cons]
        exact ⟨below_step hv i,below_mono (by omega) hv,fun x hx => below_mono (by omega) (hF x hx)⟩
      · rw [if_neg ok,if_neg (fun h => ok (ho.mpr h))]

theorem local_ext {A : Type*} [AddCommGroup A] {b c : ℕ → A} (p : Pos) (k : ℕ)
    (eq : ∀ j ≤ k, b j=c j) (F : List Vtx) : localValue p b k F=localValue p c k F := by
  induction k generalizing F with
  | zero => exact eq _ le_rfl
  | succ k ih =>
    induction F with
    | nil => exact eq _ le_rfl
    | cons v F tail =>
      change localValue p b (k+1) F - three _=localValue p c (k+1) F - three _
      rw [tail]
      congr 1
      apply congrArg three
      funext i
      split
      · exact ih (fun j h => eq _ (by omega)) _
      · rfl

theorem local_hom {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B)
    (p : Pos) (c : ℕ → A) (k : ℕ) (F : List Vtx) :
    φ (localValue p c k F)=localValue p (fun n => φ (c n)) k F := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    induction F with
    | nil => rfl
    | cons v F tail =>
      change φ (localValue p c (k+1) F - three _)=localValue p (fun n => φ (c n)) (k+1) F - three _
      rw [map_sub,tail]
      congr 1
      simp only [three,map_add,apply_ite φ,map_zero,ih]

def unitAt (j n : ℕ) : ℤ := if n=j then 1 else 0

theorem local_linear (p : Pos) (c : ℕ → ℤ) (k : ℕ) (F : List Vtx) :
    localValue p c k F=∑ j : Fin (k+1), localValue p (unitAt j.val) k F*c j.val := by
  let vec (n : ℕ) (j : Fin (k+1)) := unitAt j.val n
  let dot : (Fin (k+1) → ℤ) →+ ℤ :=
    { toFun := fun u => ∑ j, u j*c j.val
      map_zero' := by simp
      map_add' := by intro a b; simp [add_mul,sum_add_distrib] }
  have hd (n : ℕ) (hn : n ≤ k) : dot (vec n)=c n := by
    let t : Fin (k+1) := ⟨n,by omega⟩
    change (∑ j : Fin (k+1), unitAt j.val n*c j.val)=_
    rw [sum_eq_single t]
    · simp [unitAt,t]
    · intro j _ h
      have ne : n≠j.val := fun eq => h (Fin.ext eq.symm)
      simp [unitAt,ne]
    · simp
  rw [local_ext p k (fun j h => (hd j h).symm) F,← local_hom dot]
  change (∑ j : Fin (k+1), (localValue p vec k F) j*c j.val)=_
  apply sum_congr rfl
  intro j _
  have e := local_hom (Pi.evalAddMonoidHom (fun _ : Fin (k+1) => ℤ) j) p vec k F
  exact congrArg (fun z => z*c j.val) e

theorem seed_below (i : Fin 3) : ∀ v∈seeds i, below 0 v := by
  fin_cases i <;> simp [seeds,below,dir]

def localWeight (k j : ℕ) (p : Pos) := three (fun i => localValue p (unitAt j) k (seeds i))

theorem weight_cap (k j : ℕ) {L : ℕ} (hk : k ≤ L) {p q : Pos} (e : cap L p=cap L q) :
    localWeight k j p=localWeight k j q := by
  apply congrArg three
  funext i
  exact local_cap _ e k 0 (by omega) _ (seed_below i)

def kernelSum (m k j : ℕ) := ∑ p∈bases m, localWeight k j p

theorem count_kernel (m k : ℕ) :
    ((k+1 : ℕ) : ℤ)*count (board m) (k+1)=
      ∑ j : Fin (k+1), kernelSum m k j.val*count (board m) j.val := by
  rw [lozenge_count]
  simp only [local_linear (c := count (board m)),← sum_three]
  simp_rw [sum_comm (s := (univ : Finset (Fin 3))) (t := (univ : Finset (Fin (k+1))))]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [kernelSum,localWeight,← sum_three,sum_mul]

end Conjectures.Lozenge

/-! # Integer combinations of coordinate lower bounds

For a fixed finite relative configuration, requiring that all its
triangles lie in the board imposes three lower bounds on the root.
Intersection takes the larger bound in each coordinate. This gives
a finite arithmetic representation of every local deletion weight.
-/

namespace Conjectures.Lozenge
abbrev Bound := ℕ × ℕ × ℕ
abbrev Terms := List (Bound × ℤ)

def fits (p : Pos) (a : Bound) :=
  (a.1 : ℤ) ≤ p.1 ∧ (a.2.1 : ℤ) ≤ p.2.1 ∧ (a.2.2 : ℤ) ≤ p.2.2

instance (p : Pos) (a : Bound) : Decidable (fits p a) := by unfold fits; infer_instance

def joinBound (a b : Bound) : Bound := (max a.1 b.1,max a.2.1 b.2.1,max a.2.2 b.2.2)

theorem fits_join (p : Pos) (a b : Bound) : fits p (joinBound a b) ↔ fits p a ∧ fits p b := by
  dsimp [fits,joinBound]
  omega

def needed (v w : Vtx) : Bound :=
  ((max (-v.2.1) (-w.2.1)).toNat,(max (-v.2.2.1) (-w.2.2.1)).toNat,
    (max (-v.2.2.2) (-w.2.2.2)).toNat)

theorem fits_needed {p : Pos} (hp : nonneg p) (v w : Vtx) :
    fits p (needed v w) ↔ nonneg (p+v.2) ∧ nonneg (p+w.2) := by
  dsimp [fits,needed,nonneg] at *
  omega

def value (p : Pos) : Terms → ℤ
  | [] => 0
  | (a,c)::xs => (if fits p a then c else 0)+value p xs

theorem value_append (p : Pos) (xs ys : Terms) :
    value p (xs++ys)=value p xs+value p ys := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih => rcases x with ⟨a,c⟩; simp [value,ih,add_assoc]

def gate (a : Bound) (xs : Terms) : Terms := xs.map fun t => (joinBound a t.1,t.2)
def negative (xs : Terms) : Terms := xs.map fun t => (t.1,-t.2)

theorem value_gate (p : Pos) (a : Bound) (xs : Terms) :
    value p (gate a xs)=if fits p a then value p xs else 0 := by
  induction xs with
  | nil => simp [gate,value]
  | cons x xs ih =>
    rcases x with ⟨b,c⟩
    change (if fits p (joinBound a b) then c else 0)+value p (gate a xs)=_
    rw [ih]
    by_cases ha : fits p a <;> by_cases hb : fits p b <;> simp [value,fits_join,ha,hb]

theorem value_neg (p : Pos) (xs : Terms) : value p (negative xs)= -value p xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨a,c⟩
    change (if fits p a then -c else 0)+value p (negative xs)=_
    by_cases h : fits p a <;> simp [value,ih,h,add_comm]

def before (a b : Bound) := a.1<b.1 ∨ (a.1=b.1 ∧
    (a.2.1<b.2.1 ∨ (a.2.1=b.2.1 ∧ a.2.2<b.2.2)))
instance (a b : Bound) : Decidable (before a b) := by unfold before; infer_instance

def addTerm (a : Bound) (c : ℤ) : Terms → Terms
  | [] => if c=0 then [] else [(a,c)]
  | (b,d)::xs => if a=b then (if c+d=0 then xs else (a,c+d)::xs)
    else if c=0 then (b,d)::xs else if before a b then (a,c)::(b,d)::xs else (b,d)::addTerm a c xs

theorem value_addTerm (p : Pos) (a : Bound) (c : ℤ) (xs : Terms) :
    value p (addTerm a c xs)=(if fits p a then c else 0)+value p xs := by
  induction xs with
  | nil => by_cases h : c=0 <;> simp [addTerm,value,h]
  | cons x xs ih =>
    rcases x with ⟨b,d⟩
    by_cases eq : a=b
    · subst b
      by_cases hz : c+d=0 <;> by_cases ha : fits p a <;> simp [addTerm,value,hz,ha] <;> omega
    · by_cases z : c=0
      · simp [addTerm,eq,z,value]
      · by_cases ord : before a b <;> simp [addTerm,eq,z,ord,value,ih,add_left_comm]

def collect : Terms → Terms
  | [] => []
  | (a,c)::xs => addTerm a c (collect xs)

theorem value_collect (p : Pos) (xs : Terms) : value p (collect xs)=value p xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨a,c⟩; simp [collect,value_addTerm,value,ih]

def mask (v : Vtx) (F : List Vtx) (i : Fin 3) (xs : Terms) :=
  if v∈F ∨ step v i∈F then [] else gate (needed v (step v i)) xs

theorem value_mask {p : Pos} (hp : nonneg p) (v : Vtx) (F : List Vtx) (i : Fin 3) (xs : Terms) :
    value p (mask v F i xs)=if allowedStep p F v i then value p xs else 0 := by
  by_cases a : v∈F <;> by_cases b : step v i∈F <;>
    simp [mask,a,b,allowedStep,value,value_gate,fits_needed hp]

def combine (base a b c : Terms) := collect (base++negative (a++b++c))

theorem value_combine (p : Pos) (base a b c : Terms) :
    value p (combine base a b c)=value p base-(value p a+value p b+value p c) := by
  simp [combine,value_collect,value_append,value_neg,sub_eq_add_neg,add_assoc]

def compileNext (prev : List Vtx → Terms) : List Vtx → Terms
  | [] => []
  | v::F => combine (compileNext prev F)
      (mask v F 0 (prev (step v 0::v::F))) (mask v F 1 (prev (step v 1::v::F)))
      (mask v F 2 (prev (step v 2::v::F)))

def compile : ℕ → List Vtx → Terms
  | 0 => fun _ => [((0,0,0),1)]
  | k+1 => compileNext (compile k)

theorem compile_cons (k : ℕ) (v : Vtx) (F : List Vtx) :
    compile (k+1) (v::F)=combine (compile (k+1) F)
      (mask v F 0 (compile k (step v 0::v::F))) (mask v F 1 (compile k (step v 1::v::F)))
      (mask v F 2 (compile k (step v 2::v::F))) := rfl

theorem value_compile {p : Pos} (hp : nonneg p) (k : ℕ) (F : List Vtx) :
    value p (compile k F)=localValue p (unitAt 0) k F := by
  induction k generalizing F with
  | zero => simp [compile,localValue,value,unitAt,fits,nonneg] at *; tauto
  | succ k ih =>
    induction F with
    | nil => simp [compile,compileNext,localValue,removeValues,value,unitAt]
    | cons v F tail =>
      rw [compile_cons,value_combine,tail]
      simp only [value_mask hp,ih]
      rfl

def rootTerms (k : ℕ) := collect (compile k (seeds 0)++compile k (seeds 1)++compile k (seeds 2))

theorem root_value {p : Pos} (hp : nonneg p) (k : ℕ) :
    value p (rootTerms k)=localWeight k 0 p := by
  simp [rootTerms,value_collect,value_append,value_compile hp,localWeight,three,add_assoc]

end Conjectures.Lozenge

/-! # Certificates for the local matching coefficients

Each equality checks one finite deletion state from the symbolic
orthant algorithm. The integers in the lists are coefficients of the
indicated triples of coordinate lower bounds. Every computation uses
kernel reduction on its already verified immediate predecessors.
-/

namespace Conjectures.Lozenge
namespace FiveData
private abbrev d (a b c : ℤ) : Vtx := (.down,a,b,c)
private abbrev u (a b c : ℤ) : Vtx := (.up,a,b,c)

private theorem state1 : compile 1 [d 0 0 0] = [((0,0,0),(-3))] := by
  change combine [] (gate (0,0,0) [((0,0,0),1)]) (gate (0,0,0) [((0,0,0),1)]) (gate (0,0,0) [((0,0,0),1)]) = _
  decide +kernel

private theorem state2 : compile 1 [u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((0,1,0),(-1))] := by
  change combine (compile 1 [d 0 0 0]) [] (gate (0,1,0) [((0,0,0),1)]) (gate (0,0,1) [((0,0,0),1)]) = _
  rw [state1]
  decide +kernel

private theorem state3 : compile 1 [u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((1,0,0),(-1))] := by
  change combine (compile 1 [d 0 0 0]) (gate (1,0,0) [((0,0,0),1)]) [] (gate (0,0,1) [((0,0,0),1)]) = _
  rw [state1]
  decide +kernel

private theorem state4 : compile 1 [u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-1)),((1,0,0),(-1))] := by
  change combine (compile 1 [d 0 0 0]) (gate (1,0,0) [((0,0,0),1)]) (gate (0,1,0) [((0,0,0),1)]) [] = _
  rw [state1]
  decide +kernel

private theorem state5 : compile 2 [d 0 0 0] = [((0,0,0),9),((0,0,1),2),((0,1,0),2),((1,0,0),2)] := by
  change combine [] (gate (0,0,0) (compile 1 [u 1 0 0,d 0 0 0])) (gate (0,0,0) (compile 1 [u 0 1 0,d 0 0 0])) (gate (0,0,0) (compile 1 [u 0 0 1,d 0 0 0])) = _
  rw [state2,state3,state4]
  decide +kernel

private theorem state6 : compile 1 [d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((0,1,0),(-3))] := by
  change combine (compile 1 [u 1 0 0,d 0 0 0]) (gate (0,1,0) [((0,0,0),1)]) [] (gate (0,1,0) [((0,0,0),1)]) = _
  rw [state2]
  decide +kernel

private theorem state7 : compile 1 [d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-3)),((0,1,0),(-1))] := by
  change combine (compile 1 [u 1 0 0,d 0 0 0]) (gate (0,0,1) [((0,0,0),1)]) (gate (0,0,1) [((0,0,0),1)]) [] = _
  rw [state2]
  decide +kernel

private theorem state8 : compile 2 [u 1 0 0,d 0 0 0] = [((0,0,0),9),((0,0,1),8),((0,1,0),8),((0,1,1),2),((1,0,0),2)] := by
  change combine (compile 2 [d 0 0 0]) [] (gate (0,1,0) (compile 1 [d 1 (-1) 0,u 1 0 0,d 0 0 0])) (gate (0,0,1) (compile 1 [d 1 0 (-1),u 1 0 0,d 0 0 0])) = _
  rw [state5,state6,state7]
  decide +kernel

private theorem state9 : compile 1 [d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((1,0,0),(-3))] := by
  change combine (compile 1 [u 0 1 0,d 0 0 0]) [] (gate (1,0,0) [((0,0,0),1)]) (gate (1,0,0) [((0,0,0),1)]) = _
  rw [state3]
  decide +kernel

private theorem state10 : compile 1 [d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-3)),((1,0,0),(-1))] := by
  change combine (compile 1 [u 0 1 0,d 0 0 0]) (gate (0,0,1) [((0,0,0),1)]) (gate (0,0,1) [((0,0,0),1)]) [] = _
  rw [state3]
  decide +kernel

private theorem state11 : compile 2 [u 0 1 0,d 0 0 0] = [((0,0,0),9),((0,0,1),8),((0,1,0),2),((1,0,0),8),((1,0,1),2)] := by
  change combine (compile 2 [d 0 0 0]) (gate (1,0,0) (compile 1 [d (-1) 1 0,u 0 1 0,d 0 0 0])) [] (gate (0,0,1) (compile 1 [d 0 1 (-1),u 0 1 0,d 0 0 0])) = _
  rw [state5,state9,state10]
  decide +kernel

private theorem state12 : compile 1 [d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-1)),((1,0,0),(-3))] := by
  change combine (compile 1 [u 0 0 1,d 0 0 0]) [] (gate (1,0,0) [((0,0,0),1)]) (gate (1,0,0) [((0,0,0),1)]) = _
  rw [state4]
  decide +kernel

private theorem state13 : compile 1 [d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-3)),((1,0,0),(-1))] := by
  change combine (compile 1 [u 0 0 1,d 0 0 0]) (gate (0,1,0) [((0,0,0),1)]) [] (gate (0,1,0) [((0,0,0),1)]) = _
  rw [state4]
  decide +kernel

private theorem state14 : compile 2 [u 0 0 1,d 0 0 0] = [((0,0,0),9),((0,0,1),2),((0,1,0),8),((1,0,0),8),((1,1,0),2)] := by
  change combine (compile 2 [d 0 0 0]) (gate (1,0,0) (compile 1 [d (-1) 0 1,u 0 0 1,d 0 0 0])) (gate (0,1,0) (compile 1 [d 0 (-1) 1,u 0 0 1,d 0 0 0])) [] = _
  rw [state5,state12,state13]
  decide +kernel

private theorem state15 : compile 3 [d 0 0 0] = [((0,0,0),(-27)),((0,0,1),(-18)),((0,1,0),(-18)),((0,1,1),(-2)),((1,0,0),(-18)),((1,0,1),(-2)),((1,1,0),(-2))] := by
  change combine [] (gate (0,0,0) (compile 2 [u 1 0 0,d 0 0 0])) (gate (0,0,0) (compile 2 [u 0 1 0,d 0 0 0])) (gate (0,0,0) (compile 2 [u 0 0 1,d 0 0 0])) = _
  rw [state8,state11,state14]
  decide +kernel

private theorem state16 : compile 1 [u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((0,1,0),(-3)),((0,1,1),(-1)),((0,2,0),(-1))] := by
  change combine (compile 1 [d 1 (-1) 0,u 1 0 0,d 0 0 0]) [] (gate (0,2,0) [((0,0,0),1)]) (gate (0,1,1) [((0,0,0),1)]) = _
  rw [state6]
  decide +kernel

private theorem state17 : compile 1 [u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((0,1,0),(-4)),((0,2,0),(-1))] := by
  change combine (compile 1 [d 1 (-1) 0,u 1 0 0,d 0 0 0]) (gate (0,1,0) [((0,0,0),1)]) (gate (0,2,0) [((0,0,0),1)]) [] = _
  rw [state6]
  decide +kernel

private theorem state18 : compile 2 [d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),9),((0,0,1),8),((0,1,0),21),((0,1,1),5),((0,2,0),2),((1,0,0),2)] := by
  change combine (compile 2 [u 1 0 0,d 0 0 0]) (gate (0,1,0) (compile 1 [u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0])) [] (gate (0,1,0) (compile 1 [u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0])) = _
  rw [state8,state16,state17]
  decide +kernel

private theorem state19 : compile 1 [u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-3)),((0,0,2),(-1)),((0,1,0),(-1)),((0,1,1),(-1))] := by
  change combine (compile 1 [d 1 0 (-1),u 1 0 0,d 0 0 0]) [] (gate (0,1,1) [((0,0,0),1)]) (gate (0,0,2) [((0,0,0),1)]) = _
  rw [state7]
  decide +kernel

private theorem state20 : compile 1 [u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-4)),((0,0,2),(-1)),((0,1,0),(-1))] := by
  change combine (compile 1 [d 1 0 (-1),u 1 0 0,d 0 0 0]) (gate (0,0,1) [((0,0,0),1)]) [] (gate (0,0,2) [((0,0,0),1)]) = _
  rw [state7]
  decide +kernel

private theorem state21 : compile 2 [d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),9),((0,0,1),21),((0,0,2),2),((0,1,0),8),((0,1,1),5),((1,0,0),2)] := by
  change combine (compile 2 [u 1 0 0,d 0 0 0]) (gate (0,0,1) (compile 1 [u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0])) (gate (0,0,1) (compile 1 [u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0])) [] = _
  rw [state8,state19,state20]
  decide +kernel

private theorem state22 : compile 3 [u 1 0 0,d 0 0 0] = [((0,0,0),(-27)),((0,0,1),(-48)),((0,0,2),(-2)),((0,1,0),(-48)),((0,1,1),(-28)),((0,2,0),(-2)),((1,0,0),(-18)),((1,0,1),(-4)),((1,1,0),(-4))] := by
  change combine (compile 3 [d 0 0 0]) [] (gate (0,1,0) (compile 2 [d 1 (-1) 0,u 1 0 0,d 0 0 0])) (gate (0,0,1) (compile 2 [d 1 0 (-1),u 1 0 0,d 0 0 0])) = _
  rw [state15,state18,state21]
  decide +kernel

private theorem state23 : compile 1 [u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((1,0,0),(-3)),((1,0,1),(-1)),((2,0,0),(-1))] := by
  change combine (compile 1 [d (-1) 1 0,u 0 1 0,d 0 0 0]) (gate (2,0,0) [((0,0,0),1)]) [] (gate (1,0,1) [((0,0,0),1)]) = _
  rw [state9]
  decide +kernel

private theorem state24 : compile 1 [u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((1,0,0),(-4)),((2,0,0),(-1))] := by
  change combine (compile 1 [d (-1) 1 0,u 0 1 0,d 0 0 0]) (gate (2,0,0) [((0,0,0),1)]) (gate (1,0,0) [((0,0,0),1)]) [] = _
  rw [state9]
  decide +kernel

private theorem state25 : compile 2 [d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),9),((0,0,1),8),((0,1,0),2),((1,0,0),21),((1,0,1),5),((2,0,0),2)] := by
  change combine (compile 2 [u 0 1 0,d 0 0 0]) [] (gate (1,0,0) (compile 1 [u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0])) (gate (1,0,0) (compile 1 [u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0])) = _
  rw [state11,state23,state24]
  decide +kernel

private theorem state26 : compile 1 [u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-4)),((0,0,2),(-1)),((1,0,0),(-1))] := by
  change combine (compile 1 [d 0 1 (-1),u 0 1 0,d 0 0 0]) [] (gate (0,0,1) [((0,0,0),1)]) (gate (0,0,2) [((0,0,0),1)]) = _
  rw [state10]
  decide +kernel

private theorem state27 : compile 1 [u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-3)),((0,0,2),(-1)),((1,0,0),(-1)),((1,0,1),(-1))] := by
  change combine (compile 1 [d 0 1 (-1),u 0 1 0,d 0 0 0]) (gate (1,0,1) [((0,0,0),1)]) [] (gate (0,0,2) [((0,0,0),1)]) = _
  rw [state10]
  decide +kernel

private theorem state28 : compile 2 [d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),9),((0,0,1),21),((0,0,2),2),((0,1,0),2),((1,0,0),8),((1,0,1),5)] := by
  change combine (compile 2 [u 0 1 0,d 0 0 0]) (gate (0,0,1) (compile 1 [u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0])) (gate (0,0,1) (compile 1 [u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0])) [] = _
  rw [state11,state26,state27]
  decide +kernel

private theorem state29 : compile 3 [u 0 1 0,d 0 0 0] = [((0,0,0),(-27)),((0,0,1),(-48)),((0,0,2),(-2)),((0,1,0),(-18)),((0,1,1),(-4)),((1,0,0),(-48)),((1,0,1),(-28)),((1,1,0),(-4)),((2,0,0),(-2))] := by
  change combine (compile 3 [d 0 0 0]) (gate (1,0,0) (compile 2 [d (-1) 1 0,u 0 1 0,d 0 0 0])) [] (gate (0,0,1) (compile 2 [d 0 1 (-1),u 0 1 0,d 0 0 0])) = _
  rw [state15,state25,state28]
  decide +kernel

private theorem state30 : compile 1 [u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-1)),((1,0,0),(-4)),((2,0,0),(-1))] := by
  change combine (compile 1 [d (-1) 0 1,u 0 0 1,d 0 0 0]) (gate (2,0,0) [((0,0,0),1)]) [] (gate (1,0,0) [((0,0,0),1)]) = _
  rw [state12]
  decide +kernel

private theorem state31 : compile 1 [u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-1)),((1,0,0),(-3)),((1,1,0),(-1)),((2,0,0),(-1))] := by
  change combine (compile 1 [d (-1) 0 1,u 0 0 1,d 0 0 0]) (gate (2,0,0) [((0,0,0),1)]) (gate (1,1,0) [((0,0,0),1)]) [] = _
  rw [state12]
  decide +kernel

private theorem state32 : compile 2 [d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),9),((0,0,1),2),((0,1,0),8),((1,0,0),21),((1,1,0),5),((2,0,0),2)] := by
  change combine (compile 2 [u 0 0 1,d 0 0 0]) [] (gate (1,0,0) (compile 1 [u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0])) (gate (1,0,0) (compile 1 [u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0])) = _
  rw [state14,state30,state31]
  decide +kernel

private theorem state33 : compile 1 [u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-4)),((0,2,0),(-1)),((1,0,0),(-1))] := by
  change combine (compile 1 [d 0 (-1) 1,u 0 0 1,d 0 0 0]) [] (gate (0,2,0) [((0,0,0),1)]) (gate (0,1,0) [((0,0,0),1)]) = _
  rw [state13]
  decide +kernel

private theorem state34 : compile 1 [u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-3)),((0,2,0),(-1)),((1,0,0),(-1)),((1,1,0),(-1))] := by
  change combine (compile 1 [d 0 (-1) 1,u 0 0 1,d 0 0 0]) (gate (1,1,0) [((0,0,0),1)]) (gate (0,2,0) [((0,0,0),1)]) [] = _
  rw [state13]
  decide +kernel

private theorem state35 : compile 2 [d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),9),((0,0,1),2),((0,1,0),21),((0,2,0),2),((1,0,0),8),((1,1,0),5)] := by
  change combine (compile 2 [u 0 0 1,d 0 0 0]) (gate (0,1,0) (compile 1 [u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0])) [] (gate (0,1,0) (compile 1 [u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0])) = _
  rw [state14,state33,state34]
  decide +kernel

private theorem state36 : compile 3 [u 0 0 1,d 0 0 0] = [((0,0,0),(-27)),((0,0,1),(-18)),((0,1,0),(-48)),((0,1,1),(-4)),((0,2,0),(-2)),((1,0,0),(-48)),((1,0,1),(-4)),((1,1,0),(-28)),((2,0,0),(-2))] := by
  change combine (compile 3 [d 0 0 0]) (gate (1,0,0) (compile 2 [d (-1) 0 1,u 0 0 1,d 0 0 0])) (gate (0,1,0) (compile 2 [d 0 (-1) 1,u 0 0 1,d 0 0 0])) [] = _
  rw [state15,state32,state35]
  decide +kernel

private theorem state37 : compile 4 [d 0 0 0] = [((0,0,0),81),((0,0,1),114),((0,0,2),4),((0,1,0),114),((0,1,1),36),((0,2,0),4),((1,0,0),114),((1,0,1),36),((1,1,0),36),((2,0,0),4)] := by
  change combine [] (gate (0,0,0) (compile 3 [u 1 0 0,d 0 0 0])) (gate (0,0,0) (compile 3 [u 0 1 0,d 0 0 0])) (gate (0,0,0) (compile 3 [u 0 0 1,d 0 0 0])) = _
  rw [state22,state29,state36]
  decide +kernel

private theorem state38 : compile 1 [d 2 (-2) 0,u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((0,1,0),(-3)),((0,1,1),(-1)),((0,2,0),(-3))] := by
  change combine (compile 1 [u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0]) (gate (0,2,0) [((0,0,0),1)]) [] (gate (0,2,0) [((0,0,0),1)]) = _
  rw [state16]
  decide +kernel

private theorem state39 : compile 1 [d 2 (-1) (-1),u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((0,1,0),(-3)),((0,1,1),(-3)),((0,2,0),(-1))] := by
  change combine (compile 1 [u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0]) (gate (0,1,1) [((0,0,0),1)]) (gate (0,1,1) [((0,0,0),1)]) [] = _
  rw [state16]
  decide +kernel

private theorem state40 : compile 2 [u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),9),((0,0,1),8),((0,1,0),21),((0,1,1),15),((0,2,0),11),((0,2,1),3),((1,0,0),2)] := by
  change combine (compile 2 [d 1 (-1) 0,u 1 0 0,d 0 0 0]) [] (gate (0,2,0) (compile 1 [d 2 (-2) 0,u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0])) (gate (0,1,1) (compile 1 [d 2 (-1) (-1),u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0])) = _
  rw [state18,state38,state39]
  decide +kernel

private theorem state41 : compile 1 [d 0 (-1) 1,u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((0,1,0),(-6)),((0,2,0),(-1))] := by
  change combine (compile 1 [u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0]) [] (gate (0,1,0) [((0,0,0),1)]) (gate (0,1,0) [((0,0,0),1)]) = _
  rw [state17]
  decide +kernel

private theorem state42 : compile 1 [d 1 (-2) 1,u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((0,1,0),(-4)),((0,2,0),(-3))] := by
  change combine (compile 1 [u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0]) (gate (0,2,0) [((0,0,0),1)]) [] (gate (0,2,0) [((0,0,0),1)]) = _
  rw [state17]
  decide +kernel

private theorem state43 : compile 2 [u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),9),((0,0,1),8),((0,1,0),30),((0,1,1),6),((0,2,0),13),((0,2,1),1),((1,0,0),2)] := by
  change combine (compile 2 [d 1 (-1) 0,u 1 0 0,d 0 0 0]) (gate (0,1,0) (compile 1 [d 0 (-1) 1,u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0])) (gate (0,2,0) (compile 1 [d 1 (-2) 1,u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0])) [] = _
  rw [state18,state41,state42]
  decide +kernel

private theorem state44 : compile 3 [d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),(-27)),((0,0,1),(-48)),((0,0,2),(-2)),((0,1,0),(-117)),((0,1,1),(-65)),((0,2,0),(-26)),((0,2,1),(-4)),((1,0,0),(-18)),((1,0,1),(-4)),((1,1,0),(-8))] := by
  change combine (compile 3 [u 1 0 0,d 0 0 0]) (gate (0,1,0) (compile 2 [u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0])) [] (gate (0,1,0) (compile 2 [u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0])) = _
  rw [state22,state40,state43]
  decide +kernel

private theorem state45 : compile 1 [d 2 (-1) (-1),u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-3)),((0,0,2),(-1)),((0,1,0),(-1)),((0,1,1),(-3))] := by
  change combine (compile 1 [u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0]) (gate (0,1,1) [((0,0,0),1)]) [] (gate (0,1,1) [((0,0,0),1)]) = _
  rw [state19]
  decide +kernel

private theorem state46 : compile 1 [d 2 0 (-2),u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-3)),((0,0,2),(-3)),((0,1,0),(-1)),((0,1,1),(-1))] := by
  change combine (compile 1 [u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0]) (gate (0,0,2) [((0,0,0),1)]) (gate (0,0,2) [((0,0,0),1)]) [] = _
  rw [state19]
  decide +kernel

private theorem state47 : compile 2 [u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),9),((0,0,1),21),((0,0,2),11),((0,1,0),8),((0,1,1),15),((0,1,2),3),((1,0,0),2)] := by
  change combine (compile 2 [d 1 0 (-1),u 1 0 0,d 0 0 0]) [] (gate (0,1,1) (compile 1 [d 2 (-1) (-1),u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0])) (gate (0,0,2) (compile 1 [d 2 0 (-2),u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0])) = _
  rw [state21,state45,state46]
  decide +kernel

private theorem state48 : compile 1 [d 0 1 (-1),u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-6)),((0,0,2),(-1)),((0,1,0),(-1))] := by
  change combine (compile 1 [u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0]) [] (gate (0,0,1) [((0,0,0),1)]) (gate (0,0,1) [((0,0,0),1)]) = _
  rw [state20]
  decide +kernel

private theorem state49 : compile 1 [d 1 1 (-2),u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-4)),((0,0,2),(-3)),((0,1,0),(-1))] := by
  change combine (compile 1 [u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0]) (gate (0,0,2) [((0,0,0),1)]) (gate (0,0,2) [((0,0,0),1)]) [] = _
  rw [state20]
  decide +kernel

private theorem state50 : compile 2 [u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),9),((0,0,1),30),((0,0,2),13),((0,1,0),8),((0,1,1),6),((0,1,2),1),((1,0,0),2)] := by
  change combine (compile 2 [d 1 0 (-1),u 1 0 0,d 0 0 0]) (gate (0,0,1) (compile 1 [d 0 1 (-1),u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0])) [] (gate (0,0,2) (compile 1 [d 1 1 (-2),u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0])) = _
  rw [state21,state48,state49]
  decide +kernel

private theorem state51 : compile 3 [d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),(-27)),((0,0,1),(-117)),((0,0,2),(-26)),((0,1,0),(-48)),((0,1,1),(-65)),((0,1,2),(-4)),((0,2,0),(-2)),((1,0,0),(-18)),((1,0,1),(-8)),((1,1,0),(-4))] := by
  change combine (compile 3 [u 1 0 0,d 0 0 0]) (gate (0,0,1) (compile 2 [u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0])) (gate (0,0,1) (compile 2 [u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0])) [] = _
  rw [state22,state47,state50]
  decide +kernel

private theorem state52 : compile 4 [u 1 0 0,d 0 0 0] = [((0,0,0),81),((0,0,1),258),((0,0,2),30),((0,1,0),258),((0,1,1),262),((0,1,2),6),((0,2,0),30),((0,2,1),6),((1,0,0),114),((1,0,1),62),((1,1,0),62),((1,1,1),8),((2,0,0),4)] := by
  change combine (compile 4 [d 0 0 0]) [] (gate (0,1,0) (compile 3 [d 1 (-1) 0,u 1 0 0,d 0 0 0])) (gate (0,0,1) (compile 3 [d 1 0 (-1),u 1 0 0,d 0 0 0])) = _
  rw [state37,state44,state51]
  decide +kernel

private theorem state53 : compile 1 [d (-2) 2 0,u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((1,0,0),(-3)),((1,0,1),(-1)),((2,0,0),(-3))] := by
  change combine (compile 1 [u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0]) [] (gate (2,0,0) [((0,0,0),1)]) (gate (2,0,0) [((0,0,0),1)]) = _
  rw [state23]
  decide +kernel

private theorem state54 : compile 1 [d (-1) 2 (-1),u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((1,0,0),(-3)),((1,0,1),(-3)),((2,0,0),(-1))] := by
  change combine (compile 1 [u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0]) (gate (1,0,1) [((0,0,0),1)]) (gate (1,0,1) [((0,0,0),1)]) [] = _
  rw [state23]
  decide +kernel

private theorem state55 : compile 2 [u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),9),((0,0,1),8),((0,1,0),2),((1,0,0),21),((1,0,1),15),((2,0,0),11),((2,0,1),3)] := by
  change combine (compile 2 [d (-1) 1 0,u 0 1 0,d 0 0 0]) (gate (2,0,0) (compile 1 [d (-2) 2 0,u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0])) [] (gate (1,0,1) (compile 1 [d (-1) 2 (-1),u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0])) = _
  rw [state25,state53,state54]
  decide +kernel

private theorem state56 : compile 1 [d (-2) 1 1,u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((1,0,0),(-4)),((2,0,0),(-3))] := by
  change combine (compile 1 [u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0]) [] (gate (2,0,0) [((0,0,0),1)]) (gate (2,0,0) [((0,0,0),1)]) = _
  rw [state24]
  decide +kernel

private theorem state57 : compile 1 [d (-1) 0 1,u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((1,0,0),(-6)),((2,0,0),(-1))] := by
  change combine (compile 1 [u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0]) (gate (1,0,0) [((0,0,0),1)]) [] (gate (1,0,0) [((0,0,0),1)]) = _
  rw [state24]
  decide +kernel

private theorem state58 : compile 2 [u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),9),((0,0,1),8),((0,1,0),2),((1,0,0),30),((1,0,1),6),((2,0,0),13),((2,0,1),1)] := by
  change combine (compile 2 [d (-1) 1 0,u 0 1 0,d 0 0 0]) (gate (2,0,0) (compile 1 [d (-2) 1 1,u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0])) (gate (1,0,0) (compile 1 [d (-1) 0 1,u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0])) [] = _
  rw [state25,state56,state57]
  decide +kernel

private theorem state59 : compile 3 [d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),(-27)),((0,0,1),(-48)),((0,0,2),(-2)),((0,1,0),(-18)),((0,1,1),(-4)),((1,0,0),(-117)),((1,0,1),(-65)),((1,1,0),(-8)),((2,0,0),(-26)),((2,0,1),(-4))] := by
  change combine (compile 3 [u 0 1 0,d 0 0 0]) [] (gate (1,0,0) (compile 2 [u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0])) (gate (1,0,0) (compile 2 [u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0])) = _
  rw [state29,state55,state58]
  decide +kernel

private theorem state60 : compile 1 [d 1 0 (-1),u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-6)),((0,0,2),(-1)),((1,0,0),(-1))] := by
  change combine (compile 1 [u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0]) (gate (0,0,1) [((0,0,0),1)]) [] (gate (0,0,1) [((0,0,0),1)]) = _
  rw [state26]
  decide +kernel

private theorem state61 : compile 1 [d 1 1 (-2),u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-4)),((0,0,2),(-3)),((1,0,0),(-1))] := by
  change combine (compile 1 [u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0]) (gate (0,0,2) [((0,0,0),1)]) (gate (0,0,2) [((0,0,0),1)]) [] = _
  rw [state26]
  decide +kernel

private theorem state62 : compile 2 [u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),9),((0,0,1),30),((0,0,2),13),((0,1,0),2),((1,0,0),8),((1,0,1),6),((1,0,2),1)] := by
  change combine (compile 2 [d 0 1 (-1),u 0 1 0,d 0 0 0]) [] (gate (0,0,1) (compile 1 [d 1 0 (-1),u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0])) (gate (0,0,2) (compile 1 [d 1 1 (-2),u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0])) = _
  rw [state28,state60,state61]
  decide +kernel

private theorem state63 : compile 1 [d (-1) 2 (-1),u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-3)),((0,0,2),(-1)),((1,0,0),(-1)),((1,0,1),(-3))] := by
  change combine (compile 1 [u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0]) [] (gate (1,0,1) [((0,0,0),1)]) (gate (1,0,1) [((0,0,0),1)]) = _
  rw [state27]
  decide +kernel

private theorem state64 : compile 1 [d 0 2 (-2),u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-3)),((0,0,2),(-3)),((1,0,0),(-1)),((1,0,1),(-1))] := by
  change combine (compile 1 [u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0]) (gate (0,0,2) [((0,0,0),1)]) (gate (0,0,2) [((0,0,0),1)]) [] = _
  rw [state27]
  decide +kernel

private theorem state65 : compile 2 [u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),9),((0,0,1),21),((0,0,2),11),((0,1,0),2),((1,0,0),8),((1,0,1),15),((1,0,2),3)] := by
  change combine (compile 2 [d 0 1 (-1),u 0 1 0,d 0 0 0]) (gate (1,0,1) (compile 1 [d (-1) 2 (-1),u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0])) [] (gate (0,0,2) (compile 1 [d 0 2 (-2),u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0])) = _
  rw [state28,state63,state64]
  decide +kernel

private theorem state66 : compile 3 [d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),(-27)),((0,0,1),(-117)),((0,0,2),(-26)),((0,1,0),(-18)),((0,1,1),(-8)),((1,0,0),(-48)),((1,0,1),(-65)),((1,0,2),(-4)),((1,1,0),(-4)),((2,0,0),(-2))] := by
  change combine (compile 3 [u 0 1 0,d 0 0 0]) (gate (0,0,1) (compile 2 [u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0])) (gate (0,0,1) (compile 2 [u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0])) [] = _
  rw [state29,state62,state65]
  decide +kernel

private theorem state67 : compile 4 [u 0 1 0,d 0 0 0] = [((0,0,0),81),((0,0,1),258),((0,0,2),30),((0,1,0),114),((0,1,1),62),((0,2,0),4),((1,0,0),258),((1,0,1),262),((1,0,2),6),((1,1,0),62),((1,1,1),8),((2,0,0),30),((2,0,1),6)] := by
  change combine (compile 4 [d 0 0 0]) (gate (1,0,0) (compile 3 [d (-1) 1 0,u 0 1 0,d 0 0 0])) [] (gate (0,0,1) (compile 3 [d 0 1 (-1),u 0 1 0,d 0 0 0])) = _
  rw [state37,state59,state66]
  decide +kernel

private theorem state68 : compile 1 [d (-2) 1 1,u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-1)),((1,0,0),(-4)),((2,0,0),(-3))] := by
  change combine (compile 1 [u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0]) [] (gate (2,0,0) [((0,0,0),1)]) (gate (2,0,0) [((0,0,0),1)]) = _
  rw [state30]
  decide +kernel

private theorem state69 : compile 1 [d (-1) 1 0,u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-1)),((1,0,0),(-6)),((2,0,0),(-1))] := by
  change combine (compile 1 [u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0]) (gate (1,0,0) [((0,0,0),1)]) (gate (1,0,0) [((0,0,0),1)]) [] = _
  rw [state30]
  decide +kernel

private theorem state70 : compile 2 [u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),9),((0,0,1),2),((0,1,0),8),((1,0,0),30),((1,1,0),6),((2,0,0),13),((2,1,0),1)] := by
  change combine (compile 2 [d (-1) 0 1,u 0 0 1,d 0 0 0]) (gate (2,0,0) (compile 1 [d (-2) 1 1,u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0])) [] (gate (1,0,0) (compile 1 [d (-1) 1 0,u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0])) = _
  rw [state32,state68,state69]
  decide +kernel

private theorem state71 : compile 1 [d (-2) 0 2,u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-1)),((1,0,0),(-3)),((1,1,0),(-1)),((2,0,0),(-3))] := by
  change combine (compile 1 [u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0]) [] (gate (2,0,0) [((0,0,0),1)]) (gate (2,0,0) [((0,0,0),1)]) = _
  rw [state31]
  decide +kernel

private theorem state72 : compile 1 [d (-1) (-1) 2,u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-1)),((1,0,0),(-3)),((1,1,0),(-3)),((2,0,0),(-1))] := by
  change combine (compile 1 [u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0]) (gate (1,1,0) [((0,0,0),1)]) [] (gate (1,1,0) [((0,0,0),1)]) = _
  rw [state31]
  decide +kernel

private theorem state73 : compile 2 [u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),9),((0,0,1),2),((0,1,0),8),((1,0,0),21),((1,1,0),15),((2,0,0),11),((2,1,0),3)] := by
  change combine (compile 2 [d (-1) 0 1,u 0 0 1,d 0 0 0]) (gate (2,0,0) (compile 1 [d (-2) 0 2,u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0])) (gate (1,1,0) (compile 1 [d (-1) (-1) 2,u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0])) [] = _
  rw [state32,state71,state72]
  decide +kernel

private theorem state74 : compile 3 [d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-27)),((0,0,1),(-18)),((0,1,0),(-48)),((0,1,1),(-4)),((0,2,0),(-2)),((1,0,0),(-117)),((1,0,1),(-8)),((1,1,0),(-65)),((2,0,0),(-26)),((2,1,0),(-4))] := by
  change combine (compile 3 [u 0 0 1,d 0 0 0]) [] (gate (1,0,0) (compile 2 [u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0])) (gate (1,0,0) (compile 2 [u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0])) = _
  rw [state36,state70,state73]
  decide +kernel

private theorem state75 : compile 1 [d 1 (-2) 1,u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-4)),((0,2,0),(-3)),((1,0,0),(-1))] := by
  change combine (compile 1 [u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0]) (gate (0,2,0) [((0,0,0),1)]) [] (gate (0,2,0) [((0,0,0),1)]) = _
  rw [state33]
  decide +kernel

private theorem state76 : compile 1 [d 1 (-1) 0,u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-6)),((0,2,0),(-1)),((1,0,0),(-1))] := by
  change combine (compile 1 [u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0]) (gate (0,1,0) [((0,0,0),1)]) (gate (0,1,0) [((0,0,0),1)]) [] = _
  rw [state33]
  decide +kernel

private theorem state77 : compile 2 [u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),9),((0,0,1),2),((0,1,0),30),((0,2,0),13),((1,0,0),8),((1,1,0),6),((1,2,0),1)] := by
  change combine (compile 2 [d 0 (-1) 1,u 0 0 1,d 0 0 0]) [] (gate (0,2,0) (compile 1 [d 1 (-2) 1,u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0])) (gate (0,1,0) (compile 1 [d 1 (-1) 0,u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0])) = _
  rw [state35,state75,state76]
  decide +kernel

private theorem state78 : compile 1 [d (-1) (-1) 2,u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-3)),((0,2,0),(-1)),((1,0,0),(-1)),((1,1,0),(-3))] := by
  change combine (compile 1 [u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0]) [] (gate (1,1,0) [((0,0,0),1)]) (gate (1,1,0) [((0,0,0),1)]) = _
  rw [state34]
  decide +kernel

private theorem state79 : compile 1 [d 0 (-2) 2,u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-3)),((0,2,0),(-3)),((1,0,0),(-1)),((1,1,0),(-1))] := by
  change combine (compile 1 [u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0]) (gate (0,2,0) [((0,0,0),1)]) [] (gate (0,2,0) [((0,0,0),1)]) = _
  rw [state34]
  decide +kernel

private theorem state80 : compile 2 [u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),9),((0,0,1),2),((0,1,0),21),((0,2,0),11),((1,0,0),8),((1,1,0),15),((1,2,0),3)] := by
  change combine (compile 2 [d 0 (-1) 1,u 0 0 1,d 0 0 0]) (gate (1,1,0) (compile 1 [d (-1) (-1) 2,u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0])) (gate (0,2,0) (compile 1 [d 0 (-2) 2,u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0])) [] = _
  rw [state35,state78,state79]
  decide +kernel

private theorem state81 : compile 3 [d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-27)),((0,0,1),(-18)),((0,1,0),(-117)),((0,1,1),(-8)),((0,2,0),(-26)),((1,0,0),(-48)),((1,0,1),(-4)),((1,1,0),(-65)),((1,2,0),(-4)),((2,0,0),(-2))] := by
  change combine (compile 3 [u 0 0 1,d 0 0 0]) (gate (0,1,0) (compile 2 [u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0])) [] (gate (0,1,0) (compile 2 [u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0])) = _
  rw [state36,state77,state80]
  decide +kernel

private theorem state82 : compile 4 [u 0 0 1,d 0 0 0] = [((0,0,0),81),((0,0,1),114),((0,0,2),4),((0,1,0),258),((0,1,1),62),((0,2,0),30),((1,0,0),258),((1,0,1),62),((1,1,0),262),((1,1,1),8),((1,2,0),6),((2,0,0),30),((2,1,0),6)] := by
  change combine (compile 4 [d 0 0 0]) (gate (1,0,0) (compile 3 [d (-1) 0 1,u 0 0 1,d 0 0 0])) (gate (0,1,0) (compile 3 [d 0 (-1) 1,u 0 0 1,d 0 0 0])) [] = _
  rw [state37,state74,state81]
  decide +kernel

theorem roots_0 : rootTerms 0 = [((0,0,0),3)] := by
  decide +kernel

theorem roots_1 : rootTerms 1 = [((0,0,0),(-9)),((0,0,1),(-2)),((0,1,0),(-2)),((1,0,0),(-2))] := by
  change collect ((compile 1 [u 1 0 0,d 0 0 0])++(compile 1 [u 0 1 0,d 0 0 0])++(compile 1 [u 0 0 1,d 0 0 0])) = _
  rw [state2,state3,state4]
  decide +kernel

theorem roots_2 : rootTerms 2 = [((0,0,0),27),((0,0,1),18),((0,1,0),18),((0,1,1),2),((1,0,0),18),((1,0,1),2),((1,1,0),2)] := by
  change collect ((compile 2 [u 1 0 0,d 0 0 0])++(compile 2 [u 0 1 0,d 0 0 0])++(compile 2 [u 0 0 1,d 0 0 0])) = _
  rw [state8,state11,state14]
  decide +kernel

theorem roots_3 : rootTerms 3 = [((0,0,0),(-81)),((0,0,1),(-114)),((0,0,2),(-4)),((0,1,0),(-114)),((0,1,1),(-36)),((0,2,0),(-4)),((1,0,0),(-114)),((1,0,1),(-36)),((1,1,0),(-36)),((2,0,0),(-4))] := by
  change collect ((compile 3 [u 1 0 0,d 0 0 0])++(compile 3 [u 0 1 0,d 0 0 0])++(compile 3 [u 0 0 1,d 0 0 0])) = _
  rw [state22,state29,state36]
  decide +kernel

theorem roots_4 : rootTerms 4 = [((0,0,0),243),((0,0,1),630),((0,0,2),64),((0,1,0),630),((0,1,1),386),((0,1,2),6),((0,2,0),64),((0,2,1),6),((1,0,0),630),((1,0,1),386),((1,0,2),6),((1,1,0),386),((1,1,1),24),((1,2,0),6),((2,0,0),64),((2,0,1),6),((2,1,0),6)] := by
  change collect ((compile 4 [u 1 0 0,d 0 0 0])++(compile 4 [u 0 1 0,d 0 0 0])++(compile 4 [u 0 0 1,d 0 0 0])) = _
  rw [state52,state67,state82]
  decide +kernel

private theorem state83 : compile 5 [d 0 0 0] = [((0,0,0),(-243)),((0,0,1),(-630)),((0,0,2),(-64)),((0,1,0),(-630)),((0,1,1),(-386)),((0,1,2),(-6)),((0,2,0),(-64)),((0,2,1),(-6)),((1,0,0),(-630)),((1,0,1),(-386)),((1,0,2),(-6)),((1,1,0),(-386)),((1,1,1),(-24)),((1,2,0),(-6)),((2,0,0),(-64)),((2,0,1),(-6)),((2,1,0),(-6))] := by
  change combine [] (gate (0,0,0) (compile 4 [u 1 0 0,d 0 0 0])) (gate (0,0,0) (compile 4 [u 0 1 0,d 0 0 0])) (gate (0,0,0) (compile 4 [u 0 0 1,d 0 0 0])) = _
  rw [state52,state67,state82]
  decide +kernel

private theorem state84 : compile 1 [u 3 (-2) 0,d 2 (-2) 0,u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((0,1,0),(-3)),((0,1,1),(-1)),((0,2,0),(-3)),((0,2,1),(-1)),((0,3,0),(-1))] := by
  change combine (compile 1 [d 2 (-2) 0,u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0]) [] (gate (0,3,0) [((0,0,0),1)]) (gate (0,2,1) [((0,0,0),1)]) = _
  rw [state38]
  decide +kernel

private theorem state85 : compile 1 [u 2 (-2) 1,d 2 (-2) 0,u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((0,1,0),(-3)),((0,1,1),(-1)),((0,2,0),(-4)),((0,3,0),(-1))] := by
  change combine (compile 1 [d 2 (-2) 0,u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0]) (gate (0,2,0) [((0,0,0),1)]) (gate (0,3,0) [((0,0,0),1)]) [] = _
  rw [state38]
  decide +kernel

private theorem state86 : compile 2 [d 2 (-2) 0,u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),9),((0,0,1),8),((0,1,0),21),((0,1,1),15),((0,2,0),30),((0,2,1),8),((0,3,0),2),((1,0,0),2)] := by
  change combine (compile 2 [u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0]) (gate (0,2,0) (compile 1 [u 3 (-2) 0,d 2 (-2) 0,u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0])) [] (gate (0,2,0) (compile 1 [u 2 (-2) 1,d 2 (-2) 0,u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0])) = _
  rw [state40,state84,state85]
  decide +kernel

private theorem state87 : compile 1 [u 3 (-1) (-1),d 2 (-1) (-1),u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((0,1,0),(-3)),((0,1,1),(-3)),((0,1,2),(-1)),((0,2,0),(-1)),((0,2,1),(-1))] := by
  change combine (compile 1 [d 2 (-1) (-1),u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0]) [] (gate (0,2,1) [((0,0,0),1)]) (gate (0,1,2) [((0,0,0),1)]) = _
  rw [state39]
  decide +kernel

private theorem state88 : compile 1 [u 2 0 (-1),d 2 (-1) (-1),u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-2)),((0,0,2),(-1)),((0,1,0),(-3)),((0,1,1),(-3)),((0,2,0),(-1))] := by
  change combine (compile 1 [d 2 (-1) (-1),u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0]) (gate (0,0,1) [((0,0,0),1)]) [] (gate (0,0,2) [((0,0,0),1)]) = _
  rw [state39]
  decide +kernel

private theorem state89 : compile 2 [d 2 (-1) (-1),u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),9),((0,0,1),8),((0,1,0),21),((0,1,1),36),((0,1,2),2),((0,2,0),11),((0,2,1),6),((1,0,0),2)] := by
  change combine (compile 2 [u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0]) (gate (0,1,1) (compile 1 [u 3 (-1) (-1),d 2 (-1) (-1),u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0])) (gate (0,1,1) (compile 1 [u 2 0 (-1),d 2 (-1) (-1),u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0])) [] = _
  rw [state40,state87,state88]
  decide +kernel

private theorem state90 : compile 3 [u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),(-27)),((0,0,1),(-48)),((0,0,2),(-2)),((0,1,0),(-117)),((0,1,1),(-139)),((0,1,2),(-2)),((0,2,0),(-86)),((0,2,1),(-52)),((0,3,0),(-2)),((1,0,0),(-18)),((1,0,1),(-4)),((1,1,0),(-8)),((1,1,1),(-2)),((1,2,0),(-2))] := by
  change combine (compile 3 [d 1 (-1) 0,u 1 0 0,d 0 0 0]) [] (gate (0,2,0) (compile 2 [d 2 (-2) 0,u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0])) (gate (0,1,1) (compile 2 [d 2 (-1) (-1),u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0])) = _
  rw [state44,state86,state89]
  decide +kernel

private theorem state91 : compile 1 [u 0 0 1,d 0 (-1) 1,u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((0,1,0),(-6)),((0,2,0),(-1)),((1,0,0),(-1))] := by
  change combine (compile 1 [d 0 (-1) 1,u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0]) (gate (1,0,0) [((0,0,0),1)]) [] [] = _
  rw [state41]
  decide +kernel

private theorem state92 : compile 1 [u 0 (-1) 2,d 0 (-1) 1,u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((0,1,0),(-6)),((0,2,0),(-2)),((1,1,0),(-1))] := by
  change combine (compile 1 [d 0 (-1) 1,u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0]) (gate (1,1,0) [((0,0,0),1)]) (gate (0,2,0) [((0,0,0),1)]) [] = _
  rw [state41]
  decide +kernel

private theorem state93 : compile 2 [d 0 (-1) 1,u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),9),((0,0,1),8),((0,1,0),48),((0,1,1),8),((0,2,0),16),((0,2,1),1),((1,0,0),2),((1,1,0),2)] := by
  change combine (compile 2 [u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0]) [] (gate (0,1,0) (compile 1 [u 0 0 1,d 0 (-1) 1,u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0])) (gate (0,1,0) (compile 1 [u 0 (-1) 2,d 0 (-1) 1,u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0])) = _
  rw [state43,state91,state92]
  decide +kernel

private theorem state94 : compile 1 [u 2 (-2) 1,d 1 (-2) 1,u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((0,1,0),(-4)),((0,2,0),(-4)),((0,3,0),(-1))] := by
  change combine (compile 1 [d 1 (-2) 1,u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0]) [] (gate (0,3,0) [((0,0,0),1)]) (gate (0,2,0) [((0,0,0),1)]) = _
  rw [state42]
  decide +kernel

private theorem state95 : compile 1 [u 1 (-2) 2,d 1 (-2) 1,u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((0,1,0),(-4)),((0,2,0),(-4)),((0,3,0),(-1))] := by
  change combine (compile 1 [d 1 (-2) 1,u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0]) (gate (0,2,0) [((0,0,0),1)]) (gate (0,3,0) [((0,0,0),1)]) [] = _
  rw [state42]
  decide +kernel

private theorem state96 : compile 2 [d 1 (-2) 1,u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),9),((0,0,1),8),((0,1,0),30),((0,1,1),6),((0,2,0),35),((0,2,1),3),((0,3,0),2),((1,0,0),2)] := by
  change combine (compile 2 [u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0]) (gate (0,2,0) (compile 1 [u 2 (-2) 1,d 1 (-2) 1,u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0])) [] (gate (0,2,0) (compile 1 [u 1 (-2) 2,d 1 (-2) 1,u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0])) = _
  rw [state43,state94,state95]
  decide +kernel

private theorem state97 : compile 3 [u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),(-27)),((0,0,1),(-48)),((0,0,2),(-2)),((0,1,0),(-174)),((0,1,1),(-81)),((0,2,0),(-116)),((0,2,1),(-22)),((0,3,0),(-2)),((1,0,0),(-18)),((1,0,1),(-4)),((1,1,0),(-12)),((1,2,0),(-2))] := by
  change combine (compile 3 [d 1 (-1) 0,u 1 0 0,d 0 0 0]) (gate (0,1,0) (compile 2 [d 0 (-1) 1,u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0])) (gate (0,2,0) (compile 2 [d 1 (-2) 1,u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0])) [] = _
  rw [state44,state93,state96]
  decide +kernel

private theorem state98 : compile 4 [d 1 (-1) 0,u 1 0 0,d 0 0 0] = [((0,0,0),81),((0,0,1),258),((0,0,2),30),((0,1,0),603),((0,1,1),578),((0,1,2),12),((0,2,0),232),((0,2,1),80),((0,3,0),4),((1,0,0),114),((1,0,1),62),((1,1,0),118),((1,1,1),18),((1,2,0),4),((2,0,0),4)] := by
  change combine (compile 4 [u 1 0 0,d 0 0 0]) (gate (0,1,0) (compile 3 [u 2 (-1) 0,d 1 (-1) 0,u 1 0 0,d 0 0 0])) [] (gate (0,1,0) (compile 3 [u 1 (-1) 1,d 1 (-1) 0,u 1 0 0,d 0 0 0])) = _
  rw [state52,state90,state97]
  decide +kernel

private theorem state99 : compile 1 [u 3 (-1) (-1),d 2 (-1) (-1),u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-3)),((0,0,2),(-1)),((0,1,0),(-1)),((0,1,1),(-3)),((0,1,2),(-1)),((0,2,1),(-1))] := by
  change combine (compile 1 [d 2 (-1) (-1),u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0]) [] (gate (0,2,1) [((0,0,0),1)]) (gate (0,1,2) [((0,0,0),1)]) = _
  rw [state45]
  decide +kernel

private theorem state100 : compile 1 [u 2 (-1) 0,d 2 (-1) (-1),u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-3)),((0,0,2),(-1)),((0,1,0),(-2)),((0,1,1),(-3)),((0,2,0),(-1))] := by
  change combine (compile 1 [d 2 (-1) (-1),u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0]) (gate (0,1,0) [((0,0,0),1)]) (gate (0,2,0) [((0,0,0),1)]) [] = _
  rw [state45]
  decide +kernel

private theorem state101 : compile 2 [d 2 (-1) (-1),u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),9),((0,0,1),21),((0,0,2),11),((0,1,0),8),((0,1,1),36),((0,1,2),6),((0,2,1),2),((1,0,0),2)] := by
  change combine (compile 2 [u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0]) (gate (0,1,1) (compile 1 [u 3 (-1) (-1),d 2 (-1) (-1),u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0])) [] (gate (0,1,1) (compile 1 [u 2 (-1) 0,d 2 (-1) (-1),u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0])) = _
  rw [state47,state99,state100]
  decide +kernel

private theorem state102 : compile 1 [u 3 0 (-2),d 2 0 (-2),u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-3)),((0,0,2),(-3)),((0,0,3),(-1)),((0,1,0),(-1)),((0,1,1),(-1)),((0,1,2),(-1))] := by
  change combine (compile 1 [d 2 0 (-2),u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0]) [] (gate (0,1,2) [((0,0,0),1)]) (gate (0,0,3) [((0,0,0),1)]) = _
  rw [state46]
  decide +kernel

private theorem state103 : compile 1 [u 2 1 (-2),d 2 0 (-2),u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-3)),((0,0,2),(-4)),((0,0,3),(-1)),((0,1,0),(-1)),((0,1,1),(-1))] := by
  change combine (compile 1 [d 2 0 (-2),u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0]) (gate (0,0,2) [((0,0,0),1)]) [] (gate (0,0,3) [((0,0,0),1)]) = _
  rw [state46]
  decide +kernel

private theorem state104 : compile 2 [d 2 0 (-2),u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),9),((0,0,1),21),((0,0,2),30),((0,0,3),2),((0,1,0),8),((0,1,1),15),((0,1,2),8),((1,0,0),2)] := by
  change combine (compile 2 [u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0]) (gate (0,0,2) (compile 1 [u 3 0 (-2),d 2 0 (-2),u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0])) (gate (0,0,2) (compile 1 [u 2 1 (-2),d 2 0 (-2),u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0])) [] = _
  rw [state47,state102,state103]
  decide +kernel

private theorem state105 : compile 3 [u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),(-27)),((0,0,1),(-117)),((0,0,2),(-86)),((0,0,3),(-2)),((0,1,0),(-48)),((0,1,1),(-139)),((0,1,2),(-52)),((0,2,0),(-2)),((0,2,1),(-2)),((1,0,0),(-18)),((1,0,1),(-8)),((1,0,2),(-2)),((1,1,0),(-4)),((1,1,1),(-2))] := by
  change combine (compile 3 [d 1 0 (-1),u 1 0 0,d 0 0 0]) [] (gate (0,1,1) (compile 2 [d 2 (-1) (-1),u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0])) (gate (0,0,2) (compile 2 [d 2 0 (-2),u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0])) = _
  rw [state51,state101,state104]
  decide +kernel

private theorem state106 : compile 1 [u 0 2 (-1),d 0 1 (-1),u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-6)),((0,0,2),(-2)),((0,1,0),(-1)),((1,0,1),(-1))] := by
  change combine (compile 1 [d 0 1 (-1),u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0]) (gate (1,0,1) [((0,0,0),1)]) [] (gate (0,0,2) [((0,0,0),1)]) = _
  rw [state48]
  decide +kernel

private theorem state107 : compile 1 [u 0 1 0,d 0 1 (-1),u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-6)),((0,0,2),(-1)),((0,1,0),(-1)),((1,0,0),(-1))] := by
  change combine (compile 1 [d 0 1 (-1),u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0]) (gate (1,0,0) [((0,0,0),1)]) [] [] = _
  rw [state48]
  decide +kernel

private theorem state108 : compile 2 [d 0 1 (-1),u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),9),((0,0,1),48),((0,0,2),16),((0,1,0),8),((0,1,1),8),((0,1,2),1),((1,0,0),2),((1,0,1),2)] := by
  change combine (compile 2 [u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0]) [] (gate (0,0,1) (compile 1 [u 0 2 (-1),d 0 1 (-1),u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0])) (gate (0,0,1) (compile 1 [u 0 1 0,d 0 1 (-1),u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0])) = _
  rw [state50,state106,state107]
  decide +kernel

private theorem state109 : compile 1 [u 2 1 (-2),d 1 1 (-2),u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-4)),((0,0,2),(-4)),((0,0,3),(-1)),((0,1,0),(-1))] := by
  change combine (compile 1 [d 1 1 (-2),u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0]) [] (gate (0,0,2) [((0,0,0),1)]) (gate (0,0,3) [((0,0,0),1)]) = _
  rw [state49]
  decide +kernel

private theorem state110 : compile 1 [u 1 2 (-2),d 1 1 (-2),u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-4)),((0,0,2),(-4)),((0,0,3),(-1)),((0,1,0),(-1))] := by
  change combine (compile 1 [d 1 1 (-2),u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0]) (gate (0,0,2) [((0,0,0),1)]) [] (gate (0,0,3) [((0,0,0),1)]) = _
  rw [state49]
  decide +kernel

private theorem state111 : compile 2 [d 1 1 (-2),u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),9),((0,0,1),30),((0,0,2),35),((0,0,3),2),((0,1,0),8),((0,1,1),6),((0,1,2),3),((1,0,0),2)] := by
  change combine (compile 2 [u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0]) (gate (0,0,2) (compile 1 [u 2 1 (-2),d 1 1 (-2),u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0])) (gate (0,0,2) (compile 1 [u 1 2 (-2),d 1 1 (-2),u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0])) [] = _
  rw [state50,state109,state110]
  decide +kernel

private theorem state112 : compile 3 [u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),(-27)),((0,0,1),(-174)),((0,0,2),(-116)),((0,0,3),(-2)),((0,1,0),(-48)),((0,1,1),(-81)),((0,1,2),(-22)),((0,2,0),(-2)),((1,0,0),(-18)),((1,0,1),(-12)),((1,0,2),(-2)),((1,1,0),(-4))] := by
  change combine (compile 3 [d 1 0 (-1),u 1 0 0,d 0 0 0]) (gate (0,0,1) (compile 2 [d 0 1 (-1),u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0])) [] (gate (0,0,2) (compile 2 [d 1 1 (-2),u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0])) = _
  rw [state51,state108,state111]
  decide +kernel

private theorem state113 : compile 4 [d 1 0 (-1),u 1 0 0,d 0 0 0] = [((0,0,0),81),((0,0,1),603),((0,0,2),232),((0,0,3),4),((0,1,0),258),((0,1,1),578),((0,1,2),80),((0,2,0),30),((0,2,1),12),((1,0,0),114),((1,0,1),118),((1,0,2),4),((1,1,0),62),((1,1,1),18),((2,0,0),4)] := by
  change combine (compile 4 [u 1 0 0,d 0 0 0]) (gate (0,0,1) (compile 3 [u 2 0 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0])) (gate (0,0,1) (compile 3 [u 1 1 (-1),d 1 0 (-1),u 1 0 0,d 0 0 0])) [] = _
  rw [state52,state105,state112]
  decide +kernel

private theorem state114 : compile 5 [u 1 0 0,d 0 0 0] = [((0,0,0),(-243)),((0,0,1),(-1314)),((0,0,2),(-296)),((0,0,3),(-4)),((0,1,0),(-1314)),((0,1,1),(-2058)),((0,1,2),(-128)),((0,2,0),(-296)),((0,2,1),(-128)),((0,3,0),(-4)),((1,0,0),(-630)),((1,0,1),(-618)),((1,0,2),(-10)),((1,1,0),(-618)),((1,1,1),(-184)),((1,2,0),(-10)),((2,0,0),(-64)),((2,0,1),(-10)),((2,1,0),(-10))] := by
  change combine (compile 5 [d 0 0 0]) [] (gate (0,1,0) (compile 4 [d 1 (-1) 0,u 1 0 0,d 0 0 0])) (gate (0,0,1) (compile 4 [d 1 0 (-1),u 1 0 0,d 0 0 0])) = _
  rw [state83,state98,state113]
  decide +kernel

private theorem state115 : compile 1 [u (-2) 3 0,d (-2) 2 0,u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((1,0,0),(-3)),((1,0,1),(-1)),((2,0,0),(-3)),((2,0,1),(-1)),((3,0,0),(-1))] := by
  change combine (compile 1 [d (-2) 2 0,u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0]) (gate (3,0,0) [((0,0,0),1)]) [] (gate (2,0,1) [((0,0,0),1)]) = _
  rw [state53]
  decide +kernel

private theorem state116 : compile 1 [u (-2) 2 1,d (-2) 2 0,u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((1,0,0),(-3)),((1,0,1),(-1)),((2,0,0),(-4)),((3,0,0),(-1))] := by
  change combine (compile 1 [d (-2) 2 0,u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0]) (gate (3,0,0) [((0,0,0),1)]) (gate (2,0,0) [((0,0,0),1)]) [] = _
  rw [state53]
  decide +kernel

private theorem state117 : compile 2 [d (-2) 2 0,u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),9),((0,0,1),8),((0,1,0),2),((1,0,0),21),((1,0,1),15),((2,0,0),30),((2,0,1),8),((3,0,0),2)] := by
  change combine (compile 2 [u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0]) [] (gate (2,0,0) (compile 1 [u (-2) 3 0,d (-2) 2 0,u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0])) (gate (2,0,0) (compile 1 [u (-2) 2 1,d (-2) 2 0,u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0])) = _
  rw [state55,state115,state116]
  decide +kernel

private theorem state118 : compile 1 [u 0 2 (-1),d (-1) 2 (-1),u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-2)),((0,0,2),(-1)),((1,0,0),(-3)),((1,0,1),(-3)),((2,0,0),(-1))] := by
  change combine (compile 1 [d (-1) 2 (-1),u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0]) [] (gate (0,0,1) [((0,0,0),1)]) (gate (0,0,2) [((0,0,0),1)]) = _
  rw [state54]
  decide +kernel

private theorem state119 : compile 1 [u (-1) 3 (-1),d (-1) 2 (-1),u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((1,0,0),(-3)),((1,0,1),(-3)),((1,0,2),(-1)),((2,0,0),(-1)),((2,0,1),(-1))] := by
  change combine (compile 1 [d (-1) 2 (-1),u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0]) (gate (2,0,1) [((0,0,0),1)]) [] (gate (1,0,2) [((0,0,0),1)]) = _
  rw [state54]
  decide +kernel

private theorem state120 : compile 2 [d (-1) 2 (-1),u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),9),((0,0,1),8),((0,1,0),2),((1,0,0),21),((1,0,1),36),((1,0,2),2),((2,0,0),11),((2,0,1),6)] := by
  change combine (compile 2 [u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0]) (gate (1,0,1) (compile 1 [u 0 2 (-1),d (-1) 2 (-1),u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0])) (gate (1,0,1) (compile 1 [u (-1) 3 (-1),d (-1) 2 (-1),u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0])) [] = _
  rw [state55,state118,state119]
  decide +kernel

private theorem state121 : compile 3 [u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),(-27)),((0,0,1),(-48)),((0,0,2),(-2)),((0,1,0),(-18)),((0,1,1),(-4)),((1,0,0),(-117)),((1,0,1),(-139)),((1,0,2),(-2)),((1,1,0),(-8)),((1,1,1),(-2)),((2,0,0),(-86)),((2,0,1),(-52)),((2,1,0),(-2)),((3,0,0),(-2))] := by
  change combine (compile 3 [d (-1) 1 0,u 0 1 0,d 0 0 0]) (gate (2,0,0) (compile 2 [d (-2) 2 0,u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0])) [] (gate (1,0,1) (compile 2 [d (-1) 2 (-1),u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0])) = _
  rw [state59,state117,state120]
  decide +kernel

private theorem state122 : compile 1 [u (-2) 2 1,d (-2) 1 1,u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((1,0,0),(-4)),((2,0,0),(-4)),((3,0,0),(-1))] := by
  change combine (compile 1 [d (-2) 1 1,u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0]) (gate (3,0,0) [((0,0,0),1)]) [] (gate (2,0,0) [((0,0,0),1)]) = _
  rw [state56]
  decide +kernel

private theorem state123 : compile 1 [u (-2) 1 2,d (-2) 1 1,u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((1,0,0),(-4)),((2,0,0),(-4)),((3,0,0),(-1))] := by
  change combine (compile 1 [d (-2) 1 1,u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0]) (gate (3,0,0) [((0,0,0),1)]) (gate (2,0,0) [((0,0,0),1)]) [] = _
  rw [state56]
  decide +kernel

private theorem state124 : compile 2 [d (-2) 1 1,u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),9),((0,0,1),8),((0,1,0),2),((1,0,0),30),((1,0,1),6),((2,0,0),35),((2,0,1),3),((3,0,0),2)] := by
  change combine (compile 2 [u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0]) [] (gate (2,0,0) (compile 1 [u (-2) 2 1,d (-2) 1 1,u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0])) (gate (2,0,0) (compile 1 [u (-2) 1 2,d (-2) 1 1,u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0])) = _
  rw [state58,state122,state123]
  decide +kernel

private theorem state125 : compile 1 [u 0 0 1,d (-1) 0 1,u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((0,1,0),(-1)),((1,0,0),(-6)),((2,0,0),(-1))] := by
  change combine (compile 1 [d (-1) 0 1,u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0]) [] (gate (0,1,0) [((0,0,0),1)]) [] = _
  rw [state57]
  decide +kernel

private theorem state126 : compile 1 [u (-1) 0 2,d (-1) 0 1,u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((1,0,0),(-6)),((1,1,0),(-1)),((2,0,0),(-2))] := by
  change combine (compile 1 [d (-1) 0 1,u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0]) (gate (2,0,0) [((0,0,0),1)]) (gate (1,1,0) [((0,0,0),1)]) [] = _
  rw [state57]
  decide +kernel

private theorem state127 : compile 2 [d (-1) 0 1,u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),9),((0,0,1),8),((0,1,0),2),((1,0,0),48),((1,0,1),8),((1,1,0),2),((2,0,0),16),((2,0,1),1)] := by
  change combine (compile 2 [u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0]) (gate (1,0,0) (compile 1 [u 0 0 1,d (-1) 0 1,u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0])) [] (gate (1,0,0) (compile 1 [u (-1) 0 2,d (-1) 0 1,u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0])) = _
  rw [state58,state125,state126]
  decide +kernel

private theorem state128 : compile 3 [u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),(-27)),((0,0,1),(-48)),((0,0,2),(-2)),((0,1,0),(-18)),((0,1,1),(-4)),((1,0,0),(-174)),((1,0,1),(-81)),((1,1,0),(-12)),((2,0,0),(-116)),((2,0,1),(-22)),((2,1,0),(-2)),((3,0,0),(-2))] := by
  change combine (compile 3 [d (-1) 1 0,u 0 1 0,d 0 0 0]) (gate (2,0,0) (compile 2 [d (-2) 1 1,u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0])) (gate (1,0,0) (compile 2 [d (-1) 0 1,u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0])) [] = _
  rw [state59,state124,state127]
  decide +kernel

private theorem state129 : compile 4 [d (-1) 1 0,u 0 1 0,d 0 0 0] = [((0,0,0),81),((0,0,1),258),((0,0,2),30),((0,1,0),114),((0,1,1),62),((0,2,0),4),((1,0,0),603),((1,0,1),578),((1,0,2),12),((1,1,0),118),((1,1,1),18),((2,0,0),232),((2,0,1),80),((2,1,0),4),((3,0,0),4)] := by
  change combine (compile 4 [u 0 1 0,d 0 0 0]) [] (gate (1,0,0) (compile 3 [u (-1) 2 0,d (-1) 1 0,u 0 1 0,d 0 0 0])) (gate (1,0,0) (compile 3 [u (-1) 1 1,d (-1) 1 0,u 0 1 0,d 0 0 0])) = _
  rw [state67,state121,state128]
  decide +kernel

private theorem state130 : compile 1 [u 2 0 (-1),d 1 0 (-1),u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-6)),((0,0,2),(-2)),((0,1,1),(-1)),((1,0,0),(-1))] := by
  change combine (compile 1 [d 1 0 (-1),u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0]) [] (gate (0,1,1) [((0,0,0),1)]) (gate (0,0,2) [((0,0,0),1)]) = _
  rw [state60]
  decide +kernel

private theorem state131 : compile 1 [u 1 0 0,d 1 0 (-1),u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-6)),((0,0,2),(-1)),((0,1,0),(-1)),((1,0,0),(-1))] := by
  change combine (compile 1 [d 1 0 (-1),u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0]) [] (gate (0,1,0) [((0,0,0),1)]) [] = _
  rw [state60]
  decide +kernel

private theorem state132 : compile 2 [d 1 0 (-1),u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),9),((0,0,1),48),((0,0,2),16),((0,1,0),2),((0,1,1),2),((1,0,0),8),((1,0,1),8),((1,0,2),1)] := by
  change combine (compile 2 [u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0]) (gate (0,0,1) (compile 1 [u 2 0 (-1),d 1 0 (-1),u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0])) [] (gate (0,0,1) (compile 1 [u 1 0 0,d 1 0 (-1),u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0])) = _
  rw [state62,state130,state131]
  decide +kernel

private theorem state133 : compile 1 [u 2 1 (-2),d 1 1 (-2),u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-4)),((0,0,2),(-4)),((0,0,3),(-1)),((1,0,0),(-1))] := by
  change combine (compile 1 [d 1 1 (-2),u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0]) [] (gate (0,0,2) [((0,0,0),1)]) (gate (0,0,3) [((0,0,0),1)]) = _
  rw [state61]
  decide +kernel

private theorem state134 : compile 1 [u 1 2 (-2),d 1 1 (-2),u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-4)),((0,0,2),(-4)),((0,0,3),(-1)),((1,0,0),(-1))] := by
  change combine (compile 1 [d 1 1 (-2),u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0]) (gate (0,0,2) [((0,0,0),1)]) [] (gate (0,0,3) [((0,0,0),1)]) = _
  rw [state61]
  decide +kernel

private theorem state135 : compile 2 [d 1 1 (-2),u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),9),((0,0,1),30),((0,0,2),35),((0,0,3),2),((0,1,0),2),((1,0,0),8),((1,0,1),6),((1,0,2),3)] := by
  change combine (compile 2 [u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0]) (gate (0,0,2) (compile 1 [u 2 1 (-2),d 1 1 (-2),u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0])) (gate (0,0,2) (compile 1 [u 1 2 (-2),d 1 1 (-2),u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0])) [] = _
  rw [state62,state133,state134]
  decide +kernel

private theorem state136 : compile 3 [u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),(-27)),((0,0,1),(-174)),((0,0,2),(-116)),((0,0,3),(-2)),((0,1,0),(-18)),((0,1,1),(-12)),((0,1,2),(-2)),((1,0,0),(-48)),((1,0,1),(-81)),((1,0,2),(-22)),((1,1,0),(-4)),((2,0,0),(-2))] := by
  change combine (compile 3 [d 0 1 (-1),u 0 1 0,d 0 0 0]) [] (gate (0,0,1) (compile 2 [d 1 0 (-1),u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0])) (gate (0,0,2) (compile 2 [d 1 1 (-2),u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0])) = _
  rw [state66,state132,state135]
  decide +kernel

private theorem state137 : compile 1 [u (-1) 3 (-1),d (-1) 2 (-1),u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-3)),((0,0,2),(-1)),((1,0,0),(-1)),((1,0,1),(-3)),((1,0,2),(-1)),((2,0,1),(-1))] := by
  change combine (compile 1 [d (-1) 2 (-1),u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0]) (gate (2,0,1) [((0,0,0),1)]) [] (gate (1,0,2) [((0,0,0),1)]) = _
  rw [state63]
  decide +kernel

private theorem state138 : compile 1 [u (-1) 2 0,d (-1) 2 (-1),u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-3)),((0,0,2),(-1)),((1,0,0),(-2)),((1,0,1),(-3)),((2,0,0),(-1))] := by
  change combine (compile 1 [d (-1) 2 (-1),u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0]) (gate (2,0,0) [((0,0,0),1)]) (gate (1,0,0) [((0,0,0),1)]) [] = _
  rw [state63]
  decide +kernel

private theorem state139 : compile 2 [d (-1) 2 (-1),u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),9),((0,0,1),21),((0,0,2),11),((0,1,0),2),((1,0,0),8),((1,0,1),36),((1,0,2),6),((2,0,1),2)] := by
  change combine (compile 2 [u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0]) [] (gate (1,0,1) (compile 1 [u (-1) 3 (-1),d (-1) 2 (-1),u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0])) (gate (1,0,1) (compile 1 [u (-1) 2 0,d (-1) 2 (-1),u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0])) = _
  rw [state65,state137,state138]
  decide +kernel

private theorem state140 : compile 1 [u 1 2 (-2),d 0 2 (-2),u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-3)),((0,0,2),(-4)),((0,0,3),(-1)),((1,0,0),(-1)),((1,0,1),(-1))] := by
  change combine (compile 1 [d 0 2 (-2),u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0]) [] (gate (0,0,2) [((0,0,0),1)]) (gate (0,0,3) [((0,0,0),1)]) = _
  rw [state64]
  decide +kernel

private theorem state141 : compile 1 [u 0 3 (-2),d 0 2 (-2),u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-3)),((0,0,2),(-3)),((0,0,3),(-1)),((1,0,0),(-1)),((1,0,1),(-1)),((1,0,2),(-1))] := by
  change combine (compile 1 [d 0 2 (-2),u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0]) (gate (1,0,2) [((0,0,0),1)]) [] (gate (0,0,3) [((0,0,0),1)]) = _
  rw [state64]
  decide +kernel

private theorem state142 : compile 2 [d 0 2 (-2),u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),9),((0,0,1),21),((0,0,2),30),((0,0,3),2),((0,1,0),2),((1,0,0),8),((1,0,1),15),((1,0,2),8)] := by
  change combine (compile 2 [u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0]) (gate (0,0,2) (compile 1 [u 1 2 (-2),d 0 2 (-2),u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0])) (gate (0,0,2) (compile 1 [u 0 3 (-2),d 0 2 (-2),u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0])) [] = _
  rw [state65,state140,state141]
  decide +kernel

private theorem state143 : compile 3 [u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),(-27)),((0,0,1),(-117)),((0,0,2),(-86)),((0,0,3),(-2)),((0,1,0),(-18)),((0,1,1),(-8)),((0,1,2),(-2)),((1,0,0),(-48)),((1,0,1),(-139)),((1,0,2),(-52)),((1,1,0),(-4)),((1,1,1),(-2)),((2,0,0),(-2)),((2,0,1),(-2))] := by
  change combine (compile 3 [d 0 1 (-1),u 0 1 0,d 0 0 0]) (gate (1,0,1) (compile 2 [d (-1) 2 (-1),u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0])) [] (gate (0,0,2) (compile 2 [d 0 2 (-2),u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0])) = _
  rw [state66,state139,state142]
  decide +kernel

private theorem state144 : compile 4 [d 0 1 (-1),u 0 1 0,d 0 0 0] = [((0,0,0),81),((0,0,1),603),((0,0,2),232),((0,0,3),4),((0,1,0),114),((0,1,1),118),((0,1,2),4),((0,2,0),4),((1,0,0),258),((1,0,1),578),((1,0,2),80),((1,1,0),62),((1,1,1),18),((2,0,0),30),((2,0,1),12)] := by
  change combine (compile 4 [u 0 1 0,d 0 0 0]) (gate (0,0,1) (compile 3 [u 1 1 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0])) (gate (0,0,1) (compile 3 [u 0 2 (-1),d 0 1 (-1),u 0 1 0,d 0 0 0])) [] = _
  rw [state67,state136,state143]
  decide +kernel

private theorem state145 : compile 5 [u 0 1 0,d 0 0 0] = [((0,0,0),(-243)),((0,0,1),(-1314)),((0,0,2),(-296)),((0,0,3),(-4)),((0,1,0),(-630)),((0,1,1),(-618)),((0,1,2),(-10)),((0,2,0),(-64)),((0,2,1),(-10)),((1,0,0),(-1314)),((1,0,1),(-2058)),((1,0,2),(-128)),((1,1,0),(-618)),((1,1,1),(-184)),((1,2,0),(-10)),((2,0,0),(-296)),((2,0,1),(-128)),((2,1,0),(-10)),((3,0,0),(-4))] := by
  change combine (compile 5 [d 0 0 0]) (gate (1,0,0) (compile 4 [d (-1) 1 0,u 0 1 0,d 0 0 0])) [] (gate (0,0,1) (compile 4 [d 0 1 (-1),u 0 1 0,d 0 0 0])) = _
  rw [state83,state129,state144]
  decide +kernel

private theorem state146 : compile 1 [u (-2) 2 1,d (-2) 1 1,u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-1)),((1,0,0),(-4)),((2,0,0),(-4)),((3,0,0),(-1))] := by
  change combine (compile 1 [d (-2) 1 1,u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0]) (gate (3,0,0) [((0,0,0),1)]) [] (gate (2,0,0) [((0,0,0),1)]) = _
  rw [state68]
  decide +kernel

private theorem state147 : compile 1 [u (-2) 1 2,d (-2) 1 1,u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-1)),((1,0,0),(-4)),((2,0,0),(-4)),((3,0,0),(-1))] := by
  change combine (compile 1 [d (-2) 1 1,u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0]) (gate (3,0,0) [((0,0,0),1)]) (gate (2,0,0) [((0,0,0),1)]) [] = _
  rw [state68]
  decide +kernel

private theorem state148 : compile 2 [d (-2) 1 1,u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),9),((0,0,1),2),((0,1,0),8),((1,0,0),30),((1,1,0),6),((2,0,0),35),((2,1,0),3),((3,0,0),2)] := by
  change combine (compile 2 [u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0]) [] (gate (2,0,0) (compile 1 [u (-2) 2 1,d (-2) 1 1,u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0])) (gate (2,0,0) (compile 1 [u (-2) 1 2,d (-2) 1 1,u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0])) = _
  rw [state70,state146,state147]
  decide +kernel

private theorem state149 : compile 1 [u 0 1 0,d (-1) 1 0,u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((0,1,0),(-1)),((1,0,0),(-6)),((2,0,0),(-1))] := by
  change combine (compile 1 [d (-1) 1 0,u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0]) [] [] (gate (0,0,1) [((0,0,0),1)]) = _
  rw [state69]
  decide +kernel

private theorem state150 : compile 1 [u (-1) 2 0,d (-1) 1 0,u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-1)),((1,0,0),(-6)),((1,0,1),(-1)),((2,0,0),(-2))] := by
  change combine (compile 1 [d (-1) 1 0,u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0]) (gate (2,0,0) [((0,0,0),1)]) [] (gate (1,0,1) [((0,0,0),1)]) = _
  rw [state69]
  decide +kernel

private theorem state151 : compile 2 [d (-1) 1 0,u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),9),((0,0,1),2),((0,1,0),8),((1,0,0),48),((1,0,1),2),((1,1,0),8),((2,0,0),16),((2,1,0),1)] := by
  change combine (compile 2 [u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0]) (gate (1,0,0) (compile 1 [u 0 1 0,d (-1) 1 0,u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0])) (gate (1,0,0) (compile 1 [u (-1) 2 0,d (-1) 1 0,u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0])) [] = _
  rw [state70,state149,state150]
  decide +kernel

private theorem state152 : compile 3 [u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-27)),((0,0,1),(-18)),((0,1,0),(-48)),((0,1,1),(-4)),((0,2,0),(-2)),((1,0,0),(-174)),((1,0,1),(-12)),((1,1,0),(-81)),((2,0,0),(-116)),((2,0,1),(-2)),((2,1,0),(-22)),((3,0,0),(-2))] := by
  change combine (compile 3 [d (-1) 0 1,u 0 0 1,d 0 0 0]) (gate (2,0,0) (compile 2 [d (-2) 1 1,u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0])) [] (gate (1,0,0) (compile 2 [d (-1) 1 0,u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0])) = _
  rw [state74,state148,state151]
  decide +kernel

private theorem state153 : compile 1 [u (-2) 1 2,d (-2) 0 2,u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-1)),((1,0,0),(-3)),((1,1,0),(-1)),((2,0,0),(-4)),((3,0,0),(-1))] := by
  change combine (compile 1 [d (-2) 0 2,u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0]) (gate (3,0,0) [((0,0,0),1)]) [] (gate (2,0,0) [((0,0,0),1)]) = _
  rw [state71]
  decide +kernel

private theorem state154 : compile 1 [u (-2) 0 3,d (-2) 0 2,u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-1)),((1,0,0),(-3)),((1,1,0),(-1)),((2,0,0),(-3)),((2,1,0),(-1)),((3,0,0),(-1))] := by
  change combine (compile 1 [d (-2) 0 2,u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0]) (gate (3,0,0) [((0,0,0),1)]) (gate (2,1,0) [((0,0,0),1)]) [] = _
  rw [state71]
  decide +kernel

private theorem state155 : compile 2 [d (-2) 0 2,u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),9),((0,0,1),2),((0,1,0),8),((1,0,0),21),((1,1,0),15),((2,0,0),30),((2,1,0),8),((3,0,0),2)] := by
  change combine (compile 2 [u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0]) [] (gate (2,0,0) (compile 1 [u (-2) 1 2,d (-2) 0 2,u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0])) (gate (2,0,0) (compile 1 [u (-2) 0 3,d (-2) 0 2,u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0])) = _
  rw [state73,state153,state154]
  decide +kernel

private theorem state156 : compile 1 [u 0 (-1) 2,d (-1) (-1) 2,u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-2)),((0,2,0),(-1)),((1,0,0),(-3)),((1,1,0),(-3)),((2,0,0),(-1))] := by
  change combine (compile 1 [d (-1) (-1) 2,u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0]) [] (gate (0,2,0) [((0,0,0),1)]) (gate (0,1,0) [((0,0,0),1)]) = _
  rw [state72]
  decide +kernel

private theorem state157 : compile 1 [u (-1) (-1) 3,d (-1) (-1) 2,u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-1)),((1,0,0),(-3)),((1,1,0),(-3)),((1,2,0),(-1)),((2,0,0),(-1)),((2,1,0),(-1))] := by
  change combine (compile 1 [d (-1) (-1) 2,u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0]) (gate (2,1,0) [((0,0,0),1)]) (gate (1,2,0) [((0,0,0),1)]) [] = _
  rw [state72]
  decide +kernel

private theorem state158 : compile 2 [d (-1) (-1) 2,u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),9),((0,0,1),2),((0,1,0),8),((1,0,0),21),((1,1,0),36),((1,2,0),2),((2,0,0),11),((2,1,0),6)] := by
  change combine (compile 2 [u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0]) (gate (1,1,0) (compile 1 [u 0 (-1) 2,d (-1) (-1) 2,u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0])) [] (gate (1,1,0) (compile 1 [u (-1) (-1) 3,d (-1) (-1) 2,u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0])) = _
  rw [state73,state156,state157]
  decide +kernel

private theorem state159 : compile 3 [u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-27)),((0,0,1),(-18)),((0,1,0),(-48)),((0,1,1),(-4)),((0,2,0),(-2)),((1,0,0),(-117)),((1,0,1),(-8)),((1,1,0),(-139)),((1,1,1),(-2)),((1,2,0),(-2)),((2,0,0),(-86)),((2,0,1),(-2)),((2,1,0),(-52)),((3,0,0),(-2))] := by
  change combine (compile 3 [d (-1) 0 1,u 0 0 1,d 0 0 0]) (gate (2,0,0) (compile 2 [d (-2) 0 2,u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0])) (gate (1,1,0) (compile 2 [d (-1) (-1) 2,u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0])) [] = _
  rw [state74,state155,state158]
  decide +kernel

private theorem state160 : compile 4 [d (-1) 0 1,u 0 0 1,d 0 0 0] = [((0,0,0),81),((0,0,1),114),((0,0,2),4),((0,1,0),258),((0,1,1),62),((0,2,0),30),((1,0,0),603),((1,0,1),118),((1,1,0),578),((1,1,1),18),((1,2,0),12),((2,0,0),232),((2,0,1),4),((2,1,0),80),((3,0,0),4)] := by
  change combine (compile 4 [u 0 0 1,d 0 0 0]) [] (gate (1,0,0) (compile 3 [u (-1) 1 1,d (-1) 0 1,u 0 0 1,d 0 0 0])) (gate (1,0,0) (compile 3 [u (-1) 0 2,d (-1) 0 1,u 0 0 1,d 0 0 0])) = _
  rw [state82,state152,state159]
  decide +kernel

private theorem state161 : compile 1 [u 2 (-2) 1,d 1 (-2) 1,u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-4)),((0,2,0),(-4)),((0,3,0),(-1)),((1,0,0),(-1))] := by
  change combine (compile 1 [d 1 (-2) 1,u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0]) [] (gate (0,3,0) [((0,0,0),1)]) (gate (0,2,0) [((0,0,0),1)]) = _
  rw [state75]
  decide +kernel

private theorem state162 : compile 1 [u 1 (-2) 2,d 1 (-2) 1,u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-4)),((0,2,0),(-4)),((0,3,0),(-1)),((1,0,0),(-1))] := by
  change combine (compile 1 [d 1 (-2) 1,u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0]) (gate (0,2,0) [((0,0,0),1)]) (gate (0,3,0) [((0,0,0),1)]) [] = _
  rw [state75]
  decide +kernel

private theorem state163 : compile 2 [d 1 (-2) 1,u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),9),((0,0,1),2),((0,1,0),30),((0,2,0),35),((0,3,0),2),((1,0,0),8),((1,1,0),6),((1,2,0),3)] := by
  change combine (compile 2 [u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0]) (gate (0,2,0) (compile 1 [u 2 (-2) 1,d 1 (-2) 1,u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0])) [] (gate (0,2,0) (compile 1 [u 1 (-2) 2,d 1 (-2) 1,u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0])) = _
  rw [state77,state161,state162]
  decide +kernel

private theorem state164 : compile 1 [u 2 (-1) 0,d 1 (-1) 0,u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-6)),((0,1,1),(-1)),((0,2,0),(-2)),((1,0,0),(-1))] := by
  change combine (compile 1 [d 1 (-1) 0,u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0]) [] (gate (0,2,0) [((0,0,0),1)]) (gate (0,1,1) [((0,0,0),1)]) = _
  rw [state76]
  decide +kernel

private theorem state165 : compile 1 [u 1 0 0,d 1 (-1) 0,u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,0,1),(-1)),((0,1,0),(-6)),((0,2,0),(-1)),((1,0,0),(-1))] := by
  change combine (compile 1 [d 1 (-1) 0,u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0]) [] [] (gate (0,0,1) [((0,0,0),1)]) = _
  rw [state76]
  decide +kernel

private theorem state166 : compile 2 [d 1 (-1) 0,u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),9),((0,0,1),2),((0,1,0),48),((0,1,1),2),((0,2,0),16),((1,0,0),8),((1,1,0),8),((1,2,0),1)] := by
  change combine (compile 2 [u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0]) (gate (0,1,0) (compile 1 [u 2 (-1) 0,d 1 (-1) 0,u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0])) (gate (0,1,0) (compile 1 [u 1 0 0,d 1 (-1) 0,u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0])) [] = _
  rw [state77,state164,state165]
  decide +kernel

private theorem state167 : compile 3 [u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-27)),((0,0,1),(-18)),((0,1,0),(-174)),((0,1,1),(-12)),((0,2,0),(-116)),((0,2,1),(-2)),((0,3,0),(-2)),((1,0,0),(-48)),((1,0,1),(-4)),((1,1,0),(-81)),((1,2,0),(-22)),((2,0,0),(-2))] := by
  change combine (compile 3 [d 0 (-1) 1,u 0 0 1,d 0 0 0]) [] (gate (0,2,0) (compile 2 [d 1 (-2) 1,u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0])) (gate (0,1,0) (compile 2 [d 1 (-1) 0,u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0])) = _
  rw [state81,state163,state166]
  decide +kernel

private theorem state168 : compile 1 [u (-1) 0 2,d (-1) (-1) 2,u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-3)),((0,2,0),(-1)),((1,0,0),(-2)),((1,1,0),(-3)),((2,0,0),(-1))] := by
  change combine (compile 1 [d (-1) (-1) 2,u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0]) (gate (2,0,0) [((0,0,0),1)]) [] (gate (1,0,0) [((0,0,0),1)]) = _
  rw [state78]
  decide +kernel

private theorem state169 : compile 1 [u (-1) (-1) 3,d (-1) (-1) 2,u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-3)),((0,2,0),(-1)),((1,0,0),(-1)),((1,1,0),(-3)),((1,2,0),(-1)),((2,1,0),(-1))] := by
  change combine (compile 1 [d (-1) (-1) 2,u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0]) (gate (2,1,0) [((0,0,0),1)]) (gate (1,2,0) [((0,0,0),1)]) [] = _
  rw [state78]
  decide +kernel

private theorem state170 : compile 2 [d (-1) (-1) 2,u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),9),((0,0,1),2),((0,1,0),21),((0,2,0),11),((1,0,0),8),((1,1,0),36),((1,2,0),6),((2,1,0),2)] := by
  change combine (compile 2 [u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0]) [] (gate (1,1,0) (compile 1 [u (-1) 0 2,d (-1) (-1) 2,u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0])) (gate (1,1,0) (compile 1 [u (-1) (-1) 3,d (-1) (-1) 2,u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0])) = _
  rw [state80,state168,state169]
  decide +kernel

private theorem state171 : compile 1 [u 1 (-2) 2,d 0 (-2) 2,u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-3)),((0,2,0),(-4)),((0,3,0),(-1)),((1,0,0),(-1)),((1,1,0),(-1))] := by
  change combine (compile 1 [d 0 (-2) 2,u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0]) [] (gate (0,3,0) [((0,0,0),1)]) (gate (0,2,0) [((0,0,0),1)]) = _
  rw [state79]
  decide +kernel

private theorem state172 : compile 1 [u 0 (-2) 3,d 0 (-2) 2,u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-3)),((0,1,0),(-3)),((0,2,0),(-3)),((0,3,0),(-1)),((1,0,0),(-1)),((1,1,0),(-1)),((1,2,0),(-1))] := by
  change combine (compile 1 [d 0 (-2) 2,u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0]) (gate (1,2,0) [((0,0,0),1)]) (gate (0,3,0) [((0,0,0),1)]) [] = _
  rw [state79]
  decide +kernel

private theorem state173 : compile 2 [d 0 (-2) 2,u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),9),((0,0,1),2),((0,1,0),21),((0,2,0),30),((0,3,0),2),((1,0,0),8),((1,1,0),15),((1,2,0),8)] := by
  change combine (compile 2 [u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0]) (gate (0,2,0) (compile 1 [u 1 (-2) 2,d 0 (-2) 2,u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0])) [] (gate (0,2,0) (compile 1 [u 0 (-2) 3,d 0 (-2) 2,u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0])) = _
  rw [state80,state171,state172]
  decide +kernel

private theorem state174 : compile 3 [u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),(-27)),((0,0,1),(-18)),((0,1,0),(-117)),((0,1,1),(-8)),((0,2,0),(-86)),((0,2,1),(-2)),((0,3,0),(-2)),((1,0,0),(-48)),((1,0,1),(-4)),((1,1,0),(-139)),((1,1,1),(-2)),((1,2,0),(-52)),((2,0,0),(-2)),((2,1,0),(-2))] := by
  change combine (compile 3 [d 0 (-1) 1,u 0 0 1,d 0 0 0]) (gate (1,1,0) (compile 2 [d (-1) (-1) 2,u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0])) (gate (0,2,0) (compile 2 [d 0 (-2) 2,u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0])) [] = _
  rw [state81,state170,state173]
  decide +kernel

private theorem state175 : compile 4 [d 0 (-1) 1,u 0 0 1,d 0 0 0] = [((0,0,0),81),((0,0,1),114),((0,0,2),4),((0,1,0),603),((0,1,1),118),((0,2,0),232),((0,2,1),4),((0,3,0),4),((1,0,0),258),((1,0,1),62),((1,1,0),578),((1,1,1),18),((1,2,0),80),((2,0,0),30),((2,1,0),12)] := by
  change combine (compile 4 [u 0 0 1,d 0 0 0]) (gate (0,1,0) (compile 3 [u 1 (-1) 1,d 0 (-1) 1,u 0 0 1,d 0 0 0])) [] (gate (0,1,0) (compile 3 [u 0 (-1) 2,d 0 (-1) 1,u 0 0 1,d 0 0 0])) = _
  rw [state82,state167,state174]
  decide +kernel

private theorem state176 : compile 5 [u 0 0 1,d 0 0 0] = [((0,0,0),(-243)),((0,0,1),(-630)),((0,0,2),(-64)),((0,1,0),(-1314)),((0,1,1),(-618)),((0,1,2),(-10)),((0,2,0),(-296)),((0,2,1),(-10)),((0,3,0),(-4)),((1,0,0),(-1314)),((1,0,1),(-618)),((1,0,2),(-10)),((1,1,0),(-2058)),((1,1,1),(-184)),((1,2,0),(-128)),((2,0,0),(-296)),((2,0,1),(-10)),((2,1,0),(-128)),((3,0,0),(-4))] := by
  change combine (compile 5 [d 0 0 0]) (gate (1,0,0) (compile 4 [d (-1) 0 1,u 0 0 1,d 0 0 0])) (gate (0,1,0) (compile 4 [d 0 (-1) 1,u 0 0 1,d 0 0 0])) [] = _
  rw [state83,state160,state175]
  decide +kernel

theorem roots_5 : rootTerms 5 = [((0,0,0),(-729)),((0,0,1),(-3258)),((0,0,2),(-656)),((0,0,3),(-8)),((0,1,0),(-3258)),((0,1,1),(-3294)),((0,1,2),(-148)),((0,2,0),(-656)),((0,2,1),(-148)),((0,3,0),(-8)),((1,0,0),(-3258)),((1,0,1),(-3294)),((1,0,2),(-148)),((1,1,0),(-3294)),((1,1,1),(-552)),((1,2,0),(-148)),((2,0,0),(-656)),((2,0,1),(-148)),((2,1,0),(-148)),((3,0,0),(-8))] := by
  change collect ((compile 5 [u 1 0 0,d 0 0 0])++(compile 5 [u 0 1 0,d 0 0 0])++(compile 5 [u 0 0 1,d 0 0 0])) = _
  rw [state114,state145,state176]
  decide +kernel

end FiveData
end Conjectures.Lozenge

/-! # Summing a local deletion over a triangular board

An orthant with lower bounds a,b,c cuts out a smaller triangle
whose side parameter is reduced by a+b+c. This gives a finite sum
of shifted triangular numbers for each matching recurrence coefficient.
-/

namespace Conjectures.Lozenge
open Finset Conjectures.Matching

def boundSize (a : Bound) := a.1+a.2.1+a.2.2

def tri2 (m s : ℕ) : ℤ :=
  if s≤m then ((m:ℤ)-s+1)*((m:ℤ)-s+2) else 0

theorem bases_card (m : ℕ) : 2*(bases m).card=(m+1)*(m+2) := by
  have e := sum_bases m (fun _ => (1:ℕ))
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at e
  change (bases m).card=∑ x∈range (m+1), (m-x+1) at e
  rw [e]
  have hr := sum_range_reflect (fun i => i+1) (m+1)
  simp only [Nat.add_sub_cancel] at hr
  rw [hr,sum_add_distrib]
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
  have h := sum_range_id_mul_two (m+1)
  simp only [Nat.add_sub_cancel] at h
  nlinarith

theorem filtered_bases (m : ℕ) (a : Bound) :
    (bases m).filter (fun p => fits p a)=if boundSize a≤m then
      (bases (m-boundSize a)).image (fun q => q+coords a.1 a.2.1 a.2.2) else ∅ := by
  ext p
  rw [mem_filter,mem_bases]
  by_cases h : boundSize a≤m
  · rw [if_pos h,mem_image]
    constructor
    · rintro ⟨⟨hp,ht⟩,ha⟩
      refine ⟨p-coords a.1 a.2.1 a.2.2,mem_bases.mpr ⟨?_,?_⟩,sub_add_cancel ..⟩
      · dsimp [nonneg,coords,fits] at *; omega
      · rw [total_sub,ht,Nat.cast_sub h]; simp [total,coords,boundSize]
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨hq,ht⟩ := mem_bases.mp hq
      rw [total_add,ht,Nat.cast_sub h]
      dsimp [nonneg,coords,fits,total,boundSize] at *
      omega
  · rw [if_neg h]
    simp only [notMem_empty,iff_false]
    rintro ⟨⟨_,ht⟩,ha⟩
    dsimp [total,fits,boundSize] at *
    omega

theorem sum_indicator (m : ℕ) (a : Bound) (c : ℤ) :
    2*(∑ p∈bases m, if fits p a then c else 0)=c*tri2 m (boundSize a) := by
  rw [← sum_filter,filtered_bases]
  by_cases h : boundSize a≤m
  · rw [if_pos h]
    simp only [sum_const,nsmul_eq_mul,card_image_of_injective _ (add_left_injective _)]
    have e : 2*((bases (m-boundSize a)).card:ℤ)=
        ((m:ℤ)-boundSize a+1)*((m:ℤ)-boundSize a+2) := by
      have f := bases_card (m-boundSize a)
      simpa only [Nat.cast_sub h] using
        (show (2:ℤ)*((bases (m-boundSize a)).card:ℤ)=
          (((m-boundSize a:ℕ):ℤ)+1)*(((m-boundSize a:ℕ):ℤ)+2) by exact_mod_cast f)
    unfold tri2
    rw [if_pos h,← e]
    ring
  · simp [h,tri2]

def termSum (m : ℕ) : Terms → ℤ
  | [] => 0
  | (a,c)::xs => c*tri2 m (boundSize a)+termSum m xs

theorem sum_value (m : ℕ) (xs : Terms) :
    2*(∑ p∈bases m, value p xs)=termSum m xs := by
  induction xs with
  | nil => simp [value,termSum]
  | cons x xs ih =>
    rcases x with ⟨a,c⟩
    simp only [value,termSum,sum_add_distrib,mul_add,sum_indicator,ih]

theorem kernel_roots (m k : ℕ) : 2*kernelSum m k 0=termSum m (rootTerms k) := by
  rw [←sum_value,kernelSum]
  congr 1
  exact sum_congr rfl fun p hp => (root_value (mem_bases.mp hp).1 k).symm

theorem local_shift (p : Pos) (j k : ℕ) (F : List Vtx) :
    localValue p (unitAt (j+1)) (k+1) F=localValue p (unitAt j) k F := by
  induction k generalizing F with
  | zero =>
    induction F with
    | nil => simp [localValue,removeValues,unitAt,eq_comm]
    | cons v F ih =>
      change localValue p (unitAt (j+1)) 1 F-three _=_
      rw [ih]
      simp [localValue,unitAt,three]
  | succ k ih =>
    induction F with
    | nil => simp [localValue,removeValues,unitAt]
    | cons v F tail =>
      change localValue p (unitAt (j+1)) (k+2) F-three _=localValue p (unitAt j) (k+1) F-three _
      rw [tail]
      congr 1
      apply congrArg three
      funext i
      split <;> first | apply ih | rfl

theorem kernel_shift (m k j : ℕ) (h : j≤k) : kernelSum m k j=kernelSum m (k-j) 0 := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.succ_sub_succ_eq_sub,←ih k (by omega)]
      apply sum_congr rfl
      intro p _
      apply congrArg three
      funext i
      exact local_shift .. 

theorem tri2_polynomial {m s : ℕ} (h : s≤m+2) :
    tri2 m s=((m:ℤ)-s+1)*((m:ℤ)-s+2) := by
  unfold tri2
  split
  · rfl
  · have e : (s:ℤ)=m+1 ∨ (s:ℤ)=m+2 := by omega
    rcases e with e|e <;> rw [e] <;> ring

end Conjectures.Lozenge

/-! # The first six columns of the triangular lozenge matching table

The doubled recurrence sums over the lozenge marked in a matching.
Each coefficient is a finite linear combination of shifted triangular
numbers, determined by the certified local deletions.
-/

namespace Conjectures.Lozenge
open Finset Conjectures.Matching
noncomputable section

theorem doubled_count (m k : ℕ) :
    2*((k+1:ℕ):ℤ)*count (board m) (k+1)=
    ∑ j∈range (k+1), termSum m (rootTerms (k-j))*count (board m) j := by
  rw [mul_assoc,count_kernel,mul_sum]
  calc
    _ = ∑ j : Fin (k+1), termSum m (rootTerms (k-j.val))*count (board m) j.val := by
      apply sum_congr rfl
      intro j _
      rw [←mul_assoc,kernel_shift m k j.val (by omega),kernel_roots]
    _ = _ := Fin.sum_univ_eq_sum_range (fun j => termSum m (rootTerms (k-j))*count (board m) j) (k+1)

theorem kernel0 (m : ℕ) : termSum m (rootTerms 0)=(3)*tri2 m 0 := by
  rw [FiveData.roots_0]
  simp only [termSum,boundSize]
  norm_num1 <;> ring

theorem kernel1 (m : ℕ) : termSum m (rootTerms 1)=(-9)*tri2 m 0 + (-6)*tri2 m 1 := by
  rw [FiveData.roots_1]
  simp only [termSum,boundSize]
  norm_num1 <;> ring

theorem kernel2 (m : ℕ) : termSum m (rootTerms 2)=(27)*tri2 m 0 + (54)*tri2 m 1 + (6)*tri2 m 2 := by
  rw [FiveData.roots_2]
  simp only [termSum,boundSize]
  norm_num1 <;> ring

theorem kernel3 (m : ℕ) : termSum m (rootTerms 3)=(-81)*tri2 m 0 + (-342)*tri2 m 1 + (-120)*tri2 m 2 := by
  rw [FiveData.roots_3]
  simp only [termSum,boundSize]
  norm_num1 <;> ring

theorem kernel4 (m : ℕ) : termSum m (rootTerms 4)=(243)*tri2 m 0 + (1890)*tri2 m 1 + (1350)*tri2 m 2 + (60)*tri2 m 3 := by
  rw [FiveData.roots_4]
  simp only [termSum,boundSize]
  norm_num1 <;> ring

theorem kernel5 (m : ℕ) : termSum m (rootTerms 5)=(-729)*tri2 m 0 + (-9774)*tri2 m 1 + (-11850)*tri2 m 2 + (-1464)*tri2 m 3 := by
  rw [FiveData.roots_5]
  simp only [termSum,boundSize]
  norm_num1 <;> ring

def qcount (m k : ℕ) : ℚ := (count (board m) k : ℤ)

theorem cast_count (m k : ℕ) : ((count (board m) k:ℤ):ℚ)=qcount m k := rfl

theorem qcount0 (m : ℕ) : qcount m 0=1 := by simp [qcount,zero_count]

def poly1 (n : ℚ) := 3*n*(n-1)/2

theorem qcount1 (m : ℕ) : qcount m 1=poly1 ((m:ℚ)+2) := by
  have e := doubled_count m 0
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub,zero_add,
    kernel0] at e
  rw [tri2_polynomial (m:=m) (s:=0) (by omega)] at e
  have h := congrArg (fun z : ℤ => (z:ℚ)) e
  push_cast at h
  simp only [cast_count,qcount0] at h
  unfold poly1 at *
  linear_combination (1/2:ℚ)*h

def poly2 (n : ℚ) := 3*(n-1)*(n-2)*(3*n^2+3*n-4)/8

theorem qcount2 (m : ℕ) : qcount m 2=poly2 ((m:ℚ)+2) := by
  have e := doubled_count m 1
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub,zero_add,
    kernel0,kernel1] at e
  rw [tri2_polynomial (m:=m) (s:=0) (by omega),tri2_polynomial (m:=m) (s:=1) (by omega)] at e
  have h := congrArg (fun z : ℤ => (z:ℚ)) e
  push_cast at h
  simp only [cast_count,qcount0,qcount1 m] at h
  simp only [poly1,poly2] at *
  linear_combination (1/4:ℚ)*h

def poly3 (n : ℚ) := (n-2)*(9*n^5-9*n^4-81*n^3+81*n^2+160*n-192)/16

theorem qcount3 (m : ℕ) : qcount m 3=poly3 ((m:ℚ)+2) := by
  have e := doubled_count m 2
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub,zero_add,
    kernel0,kernel1,kernel2] at e
  rw [tri2_polynomial (m:=m) (s:=0) (by omega),tri2_polynomial (m:=m) (s:=1) (by omega),tri2_polynomial (m:=m) (s:=2) (by omega)] at e
  have h := congrArg (fun z : ℤ => (z:ℚ)) e
  push_cast at h
  simp only [cast_count,qcount0,qcount1 m,qcount2 m] at h
  simp only [poly1,poly2,poly3] at *
  linear_combination (1/6:ℚ)*h

def poly4 (n : ℚ) := 3*(n-2)*(n-3)*(9*n^6+9*n^5-135*n^4-81*n^3+670*n^2+104*n-1216)/128

theorem qcount4 (m : ℕ) : qcount m 4=poly4 ((m:ℚ)+2) := by
  have e := doubled_count m 3
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub,zero_add,
    kernel0,kernel1,kernel2,kernel3] at e
  rw [tri2_polynomial (m:=m) (s:=0) (by omega),tri2_polynomial (m:=m) (s:=1) (by omega),tri2_polynomial (m:=m) (s:=2) (by omega)] at e
  have h := congrArg (fun z : ℤ => (z:ℚ)) e
  push_cast at h
  simp only [cast_count,qcount0,qcount1 m,qcount2 m,qcount3 m] at h
  simp only [poly1,poly2,poly3,poly4] at *
  linear_combination (1/8:ℚ)*h

def poly5 (n : ℚ) := 3*(n-3)*(n+3)*(27*n^8-135*n^7-387*n^6+2835*n^5-168*n^4-18732*n^3+19568*n^2+36992*n-56320)/1280

theorem qcount5 (m : ℕ) (hm : 1≤m) : qcount m 5=poly5 ((m:ℚ)+2) := by
  have e := doubled_count m 4
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub,zero_add,
    kernel0,kernel1,kernel2,kernel3,kernel4] at e
  rw [tri2_polynomial (m:=m) (s:=0) (by omega),tri2_polynomial (m:=m) (s:=1) (by omega),tri2_polynomial (m:=m) (s:=2) (by omega),tri2_polynomial (m:=m) (s:=3) (by omega)] at e
  have h := congrArg (fun z : ℤ => (z:ℚ)) e
  push_cast at h
  simp only [cast_count,qcount0,qcount1 m,qcount2 m,qcount3 m,qcount4 m] at h
  simp only [poly1,poly2,poly3,poly4,poly5] at *
  linear_combination (1/10:ℚ)*h

def poly6 (n : ℚ) := (81*n^12-486*n^11-2835*n^10+21870*n^9+26775*n^8-384786*n^7+131751*n^6+3275730*n^5-3798716*n^4-13254088*n^3+22481984*n^2+19678080*n-42024960)/5120

theorem qcount6 (m : ℕ) (hm : 1≤m) : qcount m 6=poly6 ((m:ℚ)+2) := by
  have e := doubled_count m 5
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub,zero_add,
    kernel0,kernel1,kernel2,kernel3,kernel4,kernel5] at e
  rw [tri2_polynomial (m:=m) (s:=0) (by omega),tri2_polynomial (m:=m) (s:=1) (by omega),tri2_polynomial (m:=m) (s:=2) (by omega),tri2_polynomial (m:=m) (s:=3) (by omega)] at e
  have h := congrArg (fun z : ℤ => (z:ℚ)) e
  push_cast at h
  simp only [cast_count,qcount0,qcount1 m,qcount2 m,qcount3 m,qcount4 m,qcount5 m hm] at h
  simp only [poly1,poly2,poly3,poly4,poly5,poly6] at *
  linear_combination (1/12:ℚ)*h

end
end Conjectures.Lozenge

/-! # Mathar's binomial forms for the fifth and sixth columns

Equations (123) and (124) first subtract intersecting pairs from the
unrestricted binomial counts and then apply a polynomial correction.
This verifies these first displayed expressions as well as the
expanded column polynomials.
-/

namespace Conjectures.Lozenge
open Finset Conjectures.Matching
noncomputable section

def binPoly (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | k+1 => binPoly x k*(x-k)/(k+1)

theorem binPoly_choose (n k : ℕ) : binPoly n k=(n.choose k:ℚ) := by
  induction k with
  | zero => simp [binPoly]
  | succ k ih =>
    rw [binPoly,ih]
    by_cases h : k≤n
    · have eq := congrArg (fun i : ℕ => (i:ℚ)) (n.choose_succ_right_eq k)
      push_cast [Nat.cast_sub h] at eq
      apply (div_eq_iff (by positivity)).mpr
      linarith
    · simp [Nat.choose_eq_zero_of_lt (by omega : n<k),Nat.choose_eq_zero_of_lt (by omega : n<k+1)]

def edgeNumber (m : ℕ) := 3*(bases m).card

theorem edgeNumber_eq (m : ℕ) : (edgeNumber m:ℚ)=3*((m:ℚ)+2)*((m:ℚ)+1)/2 := by
  have h := congrArg (fun i : ℕ => (i:ℚ)) (bases_card m)
  push_cast at h
  simp only [edgeNumber,Nat.cast_mul,Nat.cast_ofNat]
  linear_combination (3/2:ℚ)*h

theorem edgeNumber_ge (m : ℕ) : 2≤edgeNumber m := by
  have h := bases_card m
  unfold edgeNumber
  nlinarith

def correction5 (n : ℚ) :=
  (4704-3102*n+1845*n^3-2031*n^2+60*n^4-315*n^5+63*n^6)/4

def correction6 (n : ℚ) :=
  (-131088+61472*n-41206*n^3+69420*n^2-90*n^6-918*n^7+153*n^8-10851*n^4+9828*n^5)/16

theorem mathar_five (m : ℕ) (hm : 1≤m) :
    qcount m 5=((edgeNumber m).choose 5:ℚ)
      -3*((m:ℚ)+1)^2*((edgeNumber m-2).choose 3:ℚ)+correction5 ((m:ℚ)+2) := by
  rw [qcount5 m hm,←binPoly_choose,←binPoly_choose,Nat.cast_sub (edgeNumber_ge m),edgeNumber_eq]
  norm_num [binPoly,poly5,correction5] <;> ring

theorem mathar_six (m : ℕ) (hm : 1≤m) :
    qcount m 6=((edgeNumber m).choose 6:ℚ)
      -3*((m:ℚ)+1)^2*((edgeNumber m-2).choose 4:ℚ)+correction6 ((m:ℚ)+2) := by
  rw [qcount6 m hm,←binPoly_choose,←binPoly_choose,Nat.cast_sub (edgeNumber_ge m),edgeNumber_eq]
  norm_num [binPoly,poly6,correction6] <;> ring

end
end Conjectures.Lozenge

/-! # Eventual polynomiality of every column

A translated orthant contributes a quadratic once the board contains
its corner. In the recurrence for column k+1 only the term from
column k can contribute to degree 2k+2. Its quadratic coefficient
is three, the number of orientations of the marked lozenge.
-/

namespace Conjectures.Lozenge
open Finset Conjectures.Matching Polynomial
noncomputable section

def quadPoly (s : ℕ) : ℚ[X] := (X-C ((s:ℚ)+1))*(X-C (s:ℚ))

def termsPoly : Terms → ℚ[X]
  | [] => 0
  | (a,c)::xs => C (c:ℚ)*quadPoly (boundSize a)+termsPoly xs

def threshold : Terms → ℕ
  | [] => 0
  | (a,_)::xs => max (boundSize a) (threshold xs)

theorem degree_quad (s : ℕ) : (quadPoly s).natDegree≤2 := by
  unfold quadPoly
  apply natDegree_mul_le.trans
  have h (c : ℚ) : (X-C c).natDegree≤1 := natDegree_sub_le .. |>.trans (by simp)
  exact Nat.add_le_add (h _) (h _)

theorem degree_terms (xs : Terms) : (termsPoly xs).natDegree≤2 := by
  induction xs with
  | nil => simp [termsPoly]
  | cons x xs ih =>
    rcases x with ⟨a,c⟩
    exact (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans (degree_quad _)) ih)

theorem eval_terms (xs : Terms) (m : ℕ) (h : threshold xs≤m) :
    (termsPoly xs).eval ((m:ℚ)+2)=(termSum m xs:ℤ) := by
  induction xs with
  | nil => simp [termsPoly,termSum]
  | cons x xs ih =>
    rcases x with ⟨a,c⟩
    obtain ⟨ha,hh⟩ := max_le_iff.mp (show max (boundSize a) (threshold xs)≤m from h)
    simp only [termsPoly,termSum,eval_add,eval_mul,eval_C,ih hh,Int.cast_add,Int.cast_mul]
    rw [tri2_polynomial (by omega : boundSize a≤m+2)]
    simp only [quadPoly,eval_mul,eval_sub,eval_X,eval_C,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat,Int.cast_one]
    ring

theorem root_top : (termsPoly (rootTerms 0)).coeff 2=3 := by
  rw [FiveData.roots_0]
  simp [termsPoly,boundSize,quadPoly,sub_mul,mul_sub]

def topCoeff (k : ℕ) : ℚ := (3/2)^k/k.factorial

theorem top_succ (k : ℕ) : (2*((k+1:ℕ):ℚ))⁻¹*(3*topCoeff k)=topCoeff (k+1) := by
  have hk : (k.factorial:ℚ)≠0 := by positivity
  have hj : ((k:ℚ)+1)≠0 := by positivity
  simp only [topCoeff,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  field_simp

theorem qrecurrence (m k : ℕ) :
    2*((k+1:ℕ):ℚ)*qcount m (k+1)=
    ∑ j : Fin (k+1), (termSum m (rootTerms (k-j.val)):ℤ)*qcount m j.val := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ((termSum m (rootTerms (k-j)):ℤ):ℚ)*qcount m j) (k+1)]
  unfold qcount
  exact_mod_cast doubled_count m k

theorem eventual_column (k : ℕ) : ∃ (P : ℚ[X]) (M : ℕ),
    P.natDegree≤2*k ∧ P.coeff (2*k)=topCoeff k ∧
    ∀ m≥M, qcount m k=P.eval ((m:ℚ)+2) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact ⟨1,0,by simp,by simp [topCoeff],fun m _ => by simp [qcount0]⟩
    | succ k =>
      have prev (j : Fin (k+1)) := ih j.val j.isLt
      choose P M deg coeff ev using prev
      let K (j : Fin (k+1)) := termsPoly (rootTerms (k-j.val))
      let B (j : Fin (k+1)) := max (M j) (threshold (rootTerms (k-j.val)))
      let top : Fin (k+1) := ⟨k,by omega⟩
      let s : ℚ := (2*((k+1:ℕ):ℚ))⁻¹
      let Q : ℚ[X] := ∑ j, K j*P j
      refine ⟨C s*Q, ∑ j, B j, ?_, ?_, ?_⟩
      · apply (natDegree_C_mul_le ..).trans
        apply natDegree_sum_le_of_forall_le
        intro j _
        have d := degree_terms (rootTerms (k-j.val))
        have hp := deg j
        have hj := j.isLt
        exact (natDegree_mul_le.trans (Nat.add_le_add d hp)).trans (by omega)
      · rw [coeff_C_mul]
        change s*(∑ j : Fin (k+1), K j*P j).coeff (2*(k+1))=_
        rw [finsetSum_coeff,sum_eq_single top]
        · have idx : 2*(k+1)=2+2*top.val := by dsimp [top]; omega
          rw [idx,coeff_mul_add_eq_of_natDegree_le (degree_terms _) (deg top),coeff]
          have ke : K top=termsPoly (rootTerms 0) := by simp [K,top]
          change s*((K top).coeff 2*topCoeff k)=_
          rw [ke,root_top]
          exact top_succ k
        · intro j _ jne
          have hj : j.val<k := by
            have hn : j.val≠top.val := fun h => jne (Fin.ext h)
            dsimp [top] at hn
            omega
          apply coeff_eq_zero_of_natDegree_lt
          exact (natDegree_mul_le.trans (Nat.add_le_add (degree_terms _) (deg j))).trans_lt (by omega)
        · simp
      · intro m hm
        have le (j : Fin (k+1)) : B j≤m := (single_le_sum (fun i _ => Nat.zero_le (B i)) (mem_univ j)).trans hm
        have ke (j : Fin (k+1)) : (K j).eval ((m:ℚ)+2)=(termSum m (rootTerms (k-j.val)):ℤ) :=
          eval_terms _ _ ((le_max_right ..).trans (le j))
        have pe (j : Fin (k+1)) : (P j).eval ((m:ℚ)+2)=qcount m j.val :=
          (ev j m ((le_max_left ..).trans (le j))).symm
        simp only [eval_mul,eval_C,Q,eval_finsetSum,ke,pe]
        rw [← qrecurrence]
        dsimp [s]
        have hn : (2*((k+1:ℕ):ℚ))≠0 := by positivity
        rw [←mul_assoc,inv_mul_cancel₀ hn,one_mul]

end
end Conjectures.Lozenge

/-! # OEIS A273464 — lozenge tilings of an equilateral triangle

The fifth- and sixth-column formulas are Conjectures 1 and 2 of
R. J. Mathar, "Lozenge tilings of the equilateral triangle" (2019).
The fourth-column formula was previously proved by Dresden and Sijaric.
Hadjicostas's two universal difference formulas fail at their first
permitted board sizes for column three. Both formulas hold eventually
in every column, with the predicted sextuple-factorial constant.
-/

namespace Conjectures.Lozenge
open Finset Conjectures.Matching Polynomial
noncomputable section

def sideBoard : ℕ → Finset (Edge Vtx)
  | 0 => ∅
  | 1 => ∅
  | m+2 => board m

def tilings (n k : ℕ) : ℚ := (count (sideBoard n) k : ℤ)

theorem tilings_card (n k : ℕ) :
    tilings n k=(((family (sideBoard n)).filter fun s => s.card=k).card:ℚ) := by
  classical
  unfold tilings count
  rw [←sum_filter]
  simp

theorem tilings_shift (m k : ℕ) : tilings (m+2) k=qcount m k := rfl

theorem four (n : ℕ) (h : 2≤n) : tilings n 4=poly4 n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
  simpa only [tilings_shift,Nat.cast_add,Nat.cast_ofNat] using qcount4 m

theorem five (n : ℕ) (h : 3≤n) : tilings n 5=poly5 n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2≤n)
  simpa only [tilings_shift,Nat.cast_add,Nat.cast_ofNat] using qcount5 m (by omega)

theorem six (n : ℕ) (h : 3≤n) : tilings n 6=poly6 n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2≤n)
  simpa only [tilings_shift,Nat.cast_add,Nat.cast_ofNat] using qcount6 m (by omega)

def backDiff (k d n : ℕ) : ℚ := ∑ s∈range (d+1), (-1:ℚ)^s*d.choose s*tilings (n-s) k

def sextuple (k : ℕ) : ℚ := ∏ i∈range k, (6*(i:ℚ)+3)

theorem top_factorial (k : ℕ) : topCoeff k*((2*k).factorial:ℚ)=sextuple k := by
  induction k with
  | zero => simp [topCoeff,sextuple]
  | succ k ih =>
    rw [←top_succ,show 2*(k+1)=2*k+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
    simp only [Nat.cast_mul,Nat.cast_succ,Nat.cast_ofNat,sextuple,prod_range_succ] at *
    rw [← ih]
    have h : (k:ℚ)+1≠0 := by positivity
    field_simp
    <;> ring

theorem polynomial_column (k : ℕ) : ∃ (P : ℚ[X]) (N : ℕ),
    P.natDegree=2*k ∧ P.leadingCoeff=topCoeff k ∧ ∀ n≥N, tilings n k=P.eval (n:ℚ) := by
  obtain ⟨P,M,deg,cf,ev⟩ := eventual_column k
  have nz : topCoeff k≠0 := by unfold topCoeff; positivity
  have exactDeg : P.natDegree=2*k := le_antisymm deg (by
    by_contra! lt
    exact nz (cf.symm.trans (coeff_eq_zero_of_natDegree_lt lt)))
  refine ⟨P,M+2,exactDeg,?_,?_⟩
  · simpa only [←exactDeg,coeff_natDegree] using cf
  · intro n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2≤n)
    simpa only [tilings_shift,Nat.cast_add,Nat.cast_ofNat] using ev m (by omega)

theorem backDiff_eq_poly (k d n N : ℕ) (P : ℚ[X]) (hn : N+d≤n)
    (h : ∀ i≥N, tilings i k=P.eval (i:ℚ)) :
    backDiff k d n=(fwdDiff (1:ℚ))^[d] P.eval ((n-d:ℕ):ℚ) := by
  rw [fwdDiff_iter_eq_sum_shift,backDiff,←sum_range_reflect
    (fun s => (-1:ℚ)^s*d.choose s*tilings (n-s) k) (d+1)]
  simp only [Nat.add_sub_cancel]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have he : n-(d-i)=n-d+i := by omega
  rw [he,h _ (by omega),Nat.choose_symm (by omega : i≤d)]
  push_cast
  simp [zsmul_eq_mul]

theorem eventual_differences (k : ℕ) : ∃ N, ∀ n≥N,
    backDiff k (2*k+1) n=0 ∧ backDiff k (2*k) n=sextuple k := by
  obtain ⟨P,M,hd,hl,h⟩ := polynomial_column k
  refine ⟨M+2*k+1,fun n hn => ⟨?_,?_⟩⟩
  · rw [backDiff_eq_poly k _ n M P (by omega) h,←hd,P.fwdDiff_iter_degree_add_one_eq_zero]
    rfl
  · rw [backDiff_eq_poly k _ n M P (by omega) h,←hd,P.fwdDiff_iter_degree_eq_factorial]
    change P.leadingCoeff*(P.natDegree.factorial:ℚ)=_
    rw [hl,hd,top_factorial]

theorem unit_triangle (k : ℕ) : tilings 1 k=if k=0 then 1 else 0 := by
  classical
  have hb : family (∅ : Finset (Edge Vtx))={∅} := by
    ext s
    simp only [mem_family,subset_empty,mem_singleton]
    exact ⟨And.left,fun eq => ⟨eq,eq ▸ (by simp [legal])⟩⟩
  rw [tilings]
  change ((count (∅ : Finset (Edge Vtx)) k:ℤ):ℚ)=_
  unfold count
  rw [hb,sum_singleton,card_empty]
  by_cases h : k=0 <;> simp [h,eq_comm]

theorem col3_literal (m : ℕ) : tilings (m+2) 3=poly3 ((m:ℚ)+2) := qcount3 m

theorem third_column_exceptions : backDiff 3 7 8=2 ∧ backDiff 3 6 7=403 ∧ sextuple 3=405 := by
  have tab (n : ℕ) (hn : 2≤n) : tilings n 3=poly3 n := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa only [Nat.cast_add,Nat.cast_ofNat] using col3_literal m
  norm_num [backDiff,sextuple,sum_range_succ,prod_range_succ,Nat.choose,unit_triangle,
    tab 2 (by decide),tab 3 (by decide),tab 4 (by decide),tab 5 (by decide),
    tab 6 (by decide),tab 7 (by decide),tab 8 (by decide),poly3]

theorem maximum_bound (m : ℕ) {s : Finset (Edge Vtx)} (hs : s∈family (board m)) :
    s.card≤(bases m).card := by
  obtain ⟨sub,leg⟩ := mem_family.mp hs
  apply card_le_card_of_injOn (fun e : Edge Vtx => e.1.2)
  · intro e he
    obtain ⟨p,hp,i,rfl⟩ := mem_board.mp (sub he)
    exact hp
  · intro e he f hf eq
    by_contra ne
    obtain ⟨p,_,i,rfl⟩ := mem_board.mp (sub he)
    obtain ⟨q,_,j,rfl⟩ := mem_board.mp (sub hf)
    exact (leg _ he _ hf ne).1 (Or.inl (Prod.ext rfl eq.symm))

theorem maximum_attained (m : ℕ) : ∃ s∈family (board m), s.card=(bases m).card := by
  let f (p : Pos) := edge p 0
  have inj : Function.Injective f := fun _ _ h => congrArg (fun e : Edge Vtx => e.1.2) h
  refine ⟨(bases m).image f,mem_family.mpr ⟨?_,?_⟩,card_image_of_injective _ inj⟩
  · intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact mem_board.mpr ⟨p,hp,0,rfl⟩
  · rintro e he g hg ne
    obtain ⟨p,_,rfl⟩ := mem_image.mp he
    obtain ⟨q,_,rfl⟩ := mem_image.mp hg
    have h : p≠q := fun e => ne (congrArg f e)
    simp [f,edge,apart,touches,h,Ne.symm h]

end
end Conjectures.Lozenge

open Conjectures.Lozenge in
theorem OMA.solution : type_of% @OMA.S_oeis_a273464.main := by
  classical
  have boards (n : ℕ) : OMA.S_oeis_a273464.board n=sideBoard n := by
    match n with
    | 0 | 1 | _+2 => rfl
  have sets (n : ℕ) : OMA.S_oeis_a273464.placements n=Conjectures.Matching.family (sideBoard n) := by
    unfold OMA.S_oeis_a273464.placements
    rw [boards]
    unfold Conjectures.Matching.family
    first | rfl | exact @Finset.filter_congr_decidable _ _ _ _ _
  have values (n k : ℕ) : OMA.S_oeis_a273464.T n k=tilings n k := by
    rw [tilings_card,OMA.S_oeis_a273464.T,sets]
  have diffs (k d n : ℕ) : OMA.S_oeis_a273464.D k d n=backDiff k d n := by
    simp only [OMA.S_oeis_a273464.D,backDiff,values]
  simp only [values,diffs]
  refine ⟨four,five,six,third_column_exceptions,eventual_differences,polynomial_column,?_,?_⟩
  · norm_num [unit_triangle]
  · intro m
    rw [sets,←bases_card]
    constructor
    · intro s hs
      exact Nat.mul_le_mul_left 2 (maximum_bound m hs)
    · obtain ⟨s,hs,e⟩ := maximum_attained m
      exact ⟨s,hs,congrArg (2*·) e⟩
