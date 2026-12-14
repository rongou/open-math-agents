import OMAStatements.S_opg_seymours_self_minor_conjecture
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
A proper self-minor in one factor lifts to a Cartesian product with any
nonempty graph. In particular every cylinder over the two-way infinite
path has a model contracting just one pair of consecutive layers.
Source: https://www.openproblemgarden.org/op/seymours_self_minor_conjecture.
-/
namespace OMA.R_opg_seymours_self_minor_conjecture_R7
open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

private def proper {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

/-- Move a proper model along a graph isomorphism. -/
theorem proper_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (good : proper G) : proper H := by
  obtain ⟨B,⟨conn,disj,edges⟩,changed⟩ := good
  let C (w : W) : Set W := {x | e.symm x∈B (e.symm w)}
  refine ⟨C,⟨?_,?_,?_⟩,?_⟩
  · intro w
    let f : G.induce (B (e.symm w)) →g H.induce (C w) :=
      { toFun := fun x => ⟨e x.val,by simp [C, x.property]⟩
        map_rel' := fun h => e.map_rel_iff.mpr h }
    apply (conn (e.symm w)).map f
    intro x
    exact ⟨⟨e.symm x.val,x.property⟩,Subtype.ext (e.apply_symm_apply _)⟩
  · intro x y ne
    apply Set.disjoint_left.mpr
    intro z zx zy
    exact Set.disjoint_left.mp (disj (fun eq => ne (e.symm.injective eq))) zx zy
  · intro x y xy
    obtain ⟨a,ha,b,hb,ab⟩ := edges _ _ (e.symm.map_rel_iff.mpr xy)
    exact ⟨e a,by simpa [C] using ha,e b,by simpa [C] using hb,e.map_rel_iff.mpr ab⟩
  · rcases changed with ⟨a,ha⟩|⟨a,x,hx,y,hy,ne⟩|⟨a,b,x,y,ne,nab,hx,hy,xy⟩
    · left
      exact ⟨e a,fun w => by simpa [C] using ha (e.symm w)⟩
    · right; left
      exact ⟨e a,e x,by simpa [C] using hx,e y,by simpa [C] using hy,
        fun eq => ne (e.injective eq)⟩
    · right; right
      exact ⟨e a,e b,e x,e y,fun eq => ne (e.injective eq),fun eq => nab (e.map_rel_iff.mp eq),
        by simpa [C] using hx,by simpa [C] using hy,e.map_rel_iff.mpr xy⟩

/-- Lift the actual branch sets into each slice. -/
private def lifted {V W : Type} (B : V → Set V) (v : V × W) : Set (V × W) :=
  {z | z.1∈B v.1 ∧ z.2=v.2}

theorem product_model {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    {B : V → Set V} (model : IsSelfMinorModel G B) :
    IsSelfMinorModel (G □ H) (lifted (W:=W) B) := by
  obtain ⟨conn,sep,edges⟩ := model
  constructor
  · rintro ⟨v,w⟩
    let f : G.induce (B v) →g (G □ H).induce (lifted B (v,w)) :=
      { toFun := fun x => ⟨(x.val,w),x.property,rfl⟩
        map_rel' := fun h => Or.inl ⟨h,rfl⟩ }
    apply (conn v).map f
    rintro ⟨⟨a,b⟩,ha,hb⟩
    exact ⟨⟨a,ha⟩,Subtype.ext (Prod.ext rfl hb.symm)⟩
  constructor
  · rintro ⟨v,w⟩ ⟨v',w'⟩ ne
    apply Set.disjoint_left.mpr
    rintro ⟨a,b⟩ ⟨ha,hb⟩ ⟨ha',hb'⟩
    have hs : w=w' := hb.symm.trans hb'
    exact Set.disjoint_left.mp (sep (fun eq => ne (Prod.ext eq hs))) ha ha'
  · rintro ⟨v,w⟩ ⟨v',w'⟩ (⟨adj,eq⟩|⟨adj,eq⟩)
    · obtain ⟨x,hx,y,hy,xy⟩ := edges _ _ adj
      exact ⟨(x,w),⟨hx,rfl⟩,(y,w'),⟨hy,rfl⟩,Or.inl ⟨xy,eq⟩⟩
    · have hw := (conn v).nonempty
      obtain ⟨⟨x,hx⟩⟩ := hw
      exact ⟨(x,w),⟨hx,rfl⟩,(x,w'),⟨eq ▸ hx,rfl⟩,Or.inr ⟨adj,rfl⟩⟩

theorem product_properness {V W : Type} [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W)
    {B : V → Set V} (changed : IsProperModel G B) :
    IsProperModel (G □ H) (lifted B) := by
  obtain ⟨w⟩ := ‹Nonempty W›
  rcases changed with ⟨z,missing⟩|⟨a,x,hx,y,hy,ne⟩|⟨a,b,x,y,ne,nab,hx,hy,xy⟩
  · exact Or.inl ⟨(z,w),fun u h => missing u.1 h.1⟩
  · exact Or.inr (Or.inl ⟨(a,w),(x,w),⟨hx,rfl⟩,(y,w),⟨hy,rfl⟩,fun eq => ne (congrArg Prod.fst eq)⟩)
  · exact Or.inr (Or.inr ⟨(a,w),(b,w),(x,w),(y,w),fun eq => ne (congrArg Prod.fst eq),
        fun edge => nab (boxProd_adj_left.mp edge),⟨hx,rfl⟩,⟨hy,rfl⟩,boxProd_adj_left.mpr xy⟩)

/-- Proper self-minors persist under Cartesian product with any nonempty graph. -/
def H1 : Prop := ∀ (V W : Type) [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W),
  proper G → proper (G □ H)

theorem H1_holds : H1 := by
  rintro V W _ G H ⟨B,model,changed⟩
  exact ⟨lifted B,product_model G H model,product_properness G H changed⟩

theorem right_factor {V W : Type} [Nonempty V] (G : SimpleGraph V) (H : SimpleGraph W)
    (good : proper H) : proper (G □ H) :=
  proper_iso (boxProdComm H G) (H1_holds W V H G good)

private def line : SimpleGraph ℤ where
  Adj a b := b=a+1 ∨ a=b+1
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => by rcases h with h|h <;> omega⟩

/-- Collapse the edge from zero to one, fixing the negative half and
shifting the positive half by one. -/
private def lineBranch (z : ℤ) : Set ℤ := {x | (if x≤0 then x else x-1)=z}

theorem line_model : IsSelfMinorModel line lineBranch := by
  let lo (z : ℤ) := if z≤0 then z else z+1
  let hi (z : ℤ) := if z<0 then z else z+1
  have hlo (z : ℤ) : lo z∈lineBranch z := by
    simp only [lo,lineBranch,Set.mem_ofPred_eq]; split_ifs <;> omega
  have hhi (z : ℤ) : hi z∈lineBranch z := by
    simp only [hi,lineBranch,Set.mem_ofPred_eq]; split_ifs <;> omega
  have step (z : ℤ) : line.Adj (hi z) (lo (z+1)) := by
    left
    simp only [hi,lo]; split_ifs <;> omega
  refine ⟨?_,?_,?_⟩
  · intro v
    by_cases eq : v=0
    · subst v
      have branch : lineBranch 0={0,1} := by
        ext x
        simp only [lineBranch,Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
        split_ifs <;> omega
      rw [branch]
      exact induce_pair_connected_of_adj (show line.Adj 0 1 from Or.inl rfl)
    · have branch : lineBranch v={lo v} := by
        ext x
        simp only [lo,lineBranch,Set.mem_ofPred_eq,Set.mem_singleton_iff]
        split_ifs <;> omega
      rw [branch]
      exact ⟨Preconnected.of_subsingleton⟩
  · intro u v ne
    exact Set.disjoint_left.mpr (fun x hu hv => ne (hu.symm.trans hv))
  · intro u v uv
    rcases uv with eq|eq
    · subst v
      exact ⟨hi u,hhi u,lo (u+1),hlo _,step u⟩
    · subst u
      exact ⟨lo (v+1),hlo _,hi v,hhi v,(step v).symm⟩

theorem line_changed : IsProperModel line lineBranch :=
  Or.inr (Or.inl ⟨0,0,by simp [lineBranch],1,by simp [lineBranch],by decide⟩)

/-- For any nonempty cross-section the two-way cylinder has an explicit
proper self-model, even if the section is infinite or disconnected. -/
theorem cylinder {W : Type} [Nonempty W] (H : SimpleGraph W) :
    IsSelfMinorModel (line □ H) (lifted lineBranch) ∧ IsProperModel (line □ H) (lifted lineBranch) :=
  ⟨product_model line H line_model,product_properness line H line_changed⟩

/-- Every vertex of the cylinder is used. Exactly the branches indexed by
the zero layer are non-singletons. -/
theorem cylinder_footprint {W : Type} (w : W) (z : ℤ) :
    (∃ v, (z,w)∈lifted lineBranch v) ∧ ((lifted lineBranch (z,w)).Nontrivial ↔ z=0) := by
  refine ⟨⟨(if z≤0 then z else z-1,w),rfl,rfl⟩,?_⟩
  constructor
  · rintro ⟨⟨a,s⟩,⟨ha,hs⟩,⟨b,t⟩,⟨hb,ht⟩,ne⟩
    change (if a≤0 then a else a-1)=z at ha
    change (if b≤0 then b else b-1)=z at hb
    have ab : a≠b := fun eq => ne (Prod.ext eq (hs.trans ht.symm))
    split_ifs at ha hb <;> omega
  · rintro rfl
    exact ⟨(0,w),⟨by simp [lineBranch],rfl⟩,(1,w),⟨by simp [lineBranch],rfl⟩,
      fun eq => (show (0:ℤ)≠1 by decide) (congrArg Prod.fst eq)⟩

/-- In a connected graph of finite constant degree an injective
edge-preserving endomorphism is surjective and reflects adjacency. -/
theorem regular_endomorphism {V : Type} (G : SimpleGraph V) [G.LocallyFinite]
    {d : ℕ} (reg : G.IsRegularOfDegree d) (connected : G.Connected)
    (f : G →g G) (inj : Function.Injective f) :
    Function.Surjective f ∧ ∀ a b, G.Adj (f a) (f b) → G.Adj a b := by
  have full (a : V) {z : V} (edge : G.Adj (f a) z) : ∃ b, G.Adj a b ∧ f b=z := by
    let m : G.neighborSet a → G.neighborSet (f a) := fun b => ⟨f b.val,f.map_rel b.property⟩
    have im : Function.Injective m := fun a b eq => Subtype.ext (inj (congrArg Subtype.val eq))
    have cards : Fintype.card (G.neighborSet a)=Fintype.card (G.neighborSet (f a)) := by
      rw [G.card_neighborSet_eq_degree,G.card_neighborSet_eq_degree,reg a,reg (f a)]
    obtain ⟨b,h⟩ := ((Fintype.bijective_iff_injective_and_card m).mpr ⟨im,cards⟩).2 ⟨z,edge⟩
    exact ⟨b.val,b.property,congrArg Subtype.val h⟩
  have along {x y : V} (p : G.Walk x y) (start : ∃ a, f a=x) : ∃ b, f b=y := by
    induction p with
    | nil => exact start
    | cons uv p ih =>
      obtain ⟨a,ha⟩ := start
      obtain ⟨b,_,hb⟩ := full a (ha.symm ▸ uv)
      exact ih ⟨b,hb⟩
  refine ⟨?_,?_⟩
  · intro y
    obtain ⟨p⟩ := connected (f y) y
    exact along p ⟨y,rfl⟩
  · intro a b edge
    obtain ⟨b',adj,eq⟩ := full a edge
    exact inj eq ▸ adj

private theorem line_connected : line.Connected := by
  apply (connected_iff_exists_forall_reachable (G:=line)).mpr
  refine ⟨0,?_⟩
  have up (n : ℕ) : line.Reachable 0 (n:ℤ) := by
    induction n with
    | zero => exact Reachable.refl _
    | succ n ih =>
      exact ih.trans (Adj.reachable (G:=line) (Or.inl (by omega)))
  have down (n : ℕ) : line.Reachable 0 (-(n:ℤ)) := by
    induction n with
    | zero => exact Reachable.refl _
    | succ n ih =>
      exact ih.trans (Adj.reachable (G:=line) (Or.inr (by omega)))
  intro y
  cases y with
  | ofNat n => exact up n
  | negSucc n => exact down (n+1)

private noncomputable def lineNeighborEquiv (z : ℤ) : Bool ≃ line.neighborSet z where
  toFun b := if b then ⟨z+1,Or.inl rfl⟩ else ⟨z-1,Or.inr (by omega)⟩
  invFun x := decide (x.val=z+1)
  left_inv b := by cases b <;> simp; omega
  right_inv x := by
    apply Subtype.ext
    have hx : x.val=z+1 ∨ z=x.val+1 := x.property
    by_cases h : x.val=z+1
    · simp [h]
    · simp [h]; omega

/-- On a cylinder with connected, locally finite, regular cross-section,
every singleton-branch self-model is induced by a graph automorphism.
The explicit contraction above still gives a proper model. -/
theorem cylinder_endomorphism {W : Type} (H : SimpleGraph W) [H.LocallyFinite]
    {d : ℕ} (reg : H.IsRegularOfDegree d) (connected : H.Connected)
    (f : (line □ H) →g (line □ H)) (inj : Function.Injective f) :
    Function.Surjective f ∧ ∀ a b, (line □ H).Adj (f a) (f b) → (line □ H).Adj a b := by
  let _ : line.LocallyFinite := fun z => Fintype.ofEquiv Bool (lineNeighborEquiv z)
  let _ : (line □ H).LocallyFinite := fun v => boxProdFintypeNeighborSet (G:=line) (H:=H) v
  have r (z : ℤ) : line.degree z=2 := by
    rw [← line.card_neighborSet_eq_degree,Fintype.card_congr (lineNeighborEquiv z).symm]
    decide
  apply regular_endomorphism (line □ H) (d:=2+d) _ (connected_boxProd.mpr ⟨line_connected,connected⟩) f inj
  intro v
  rw [degree_boxProd,r,reg]

/-- A Cartesian factorization with at least two cross-section vertices. -/
private def covered {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (A T : Type) (_ : Nontrivial T) (P : SimpleGraph A) (Q : SimpleGraph T),
    proper P ∧ Nonempty ((P □ Q) ≃g G)

/-- The remaining countable graphs admit no such proper-model factorization. -/
def H2 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
  ¬covered G → proper G

theorem main : H1 → H2 → type_of% @OMA.S_opg_seymours_self_minor_conjecture.main := by
  intro lift residual V _ _ G
  by_cases c : covered G
  · obtain ⟨A,T,nontrivial,P,Q,good,⟨e⟩⟩ := c
    let _ : Nontrivial T := nontrivial
    exact proper_iso e (lift A T P Q good)
  · exact residual V G c

end OMA.R_opg_seymours_self_minor_conjecture_R7
