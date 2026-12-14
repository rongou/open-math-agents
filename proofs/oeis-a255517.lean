import OMAStatements.S_oeis_a255517
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

namespace Astra255517
open OMA.S_oeis_a255517
open SimpleGraph

noncomputable def rootPath {n k : ℕ} (t : Presentation n k) (v : Fin n) :
    t.graph.Walk t.root v := (t.tree.existsUnique_path t.root v).choose

theorem rootPath_simple {n k : ℕ} (t : Presentation n k) (v : Fin n) :
    (rootPath t v).IsPath := (t.tree.existsUnique_path t.root v).choose_spec.1

noncomputable def parent {n k : ℕ} (t : Presentation n k) (v : Fin n) : Fin n :=
  (rootPath t v).penultimate

theorem parent_root {n k : ℕ} (t : Presentation n k) : parent t t.root = t.root := by
  unfold parent
  rw [((rootPath_simple t t.root).nil_iff_eq.mpr rfl).eq_nil]
  rfl

theorem parent_adj {n k : ℕ} (t : Presentation n k) (v : Fin n) (hv : v≠t.root) :
    t.graph.Adj (parent t v) v := Walk.adj_penultimate (Walk.not_nil_of_ne hv.symm)

theorem parent_fixed {n k : ℕ} (t : Presentation n k) (v : Fin n) :
    parent t v=v ↔ v=t.root := by
  constructor
  · intro e
    by_contra hn
    exact (parent_adj t v hn).ne e
  · rintro rfl
    exact parent_root t

theorem adj_iff_parent {n k : ℕ} (t : Presentation n k) (x y : Fin n) :
    t.graph.Adj x y ↔ x≠y ∧ (parent t x=y ∨ parent t y=x) := by
  constructor
  · intro h
    refine ⟨h.ne,?_⟩
    by_cases hx : x ∈ (rootPath t y).support
    · exact Or.inr (t.tree.isAcyclic.eq_penultimate_of_adj_end (rootPath_simple t y) h.symm hx).symm
    · have hy := t.tree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
        (rootPath_simple t x) (rootPath_simple t y) h hx
      exact Or.inl (t.tree.isAcyclic.eq_penultimate_of_adj_end (rootPath_simple t x) h hy).symm
  · rintro ⟨hne,he|he⟩
    · have hx : x≠t.root := fun h=>(hne (he ▸ ((parent_fixed t x).2 h).symm))
      simpa only [he] using (parent_adj t x hx).symm
    · have hy : y≠t.root := fun h=>hne (he ▸ (parent_fixed t y).2 h)
      simpa only [he] using parent_adj t y hy

theorem nonroot_color {n k : ℕ} (t : Presentation (n+1) k) (j : Fin n) :
    ∃ c, t.color (t.root.succAbove j)=some c := by
  cases he : t.color (t.root.succAbove j) with
  | none => exact False.elim (Fin.succAbove_ne _ _ ((t.uncolored _).mp he))
  | some c => exact ⟨c,rfl⟩

noncomputable def colorCode {n k : ℕ} (t : Presentation (n+1) k) (j : Fin n) : Fin k :=
  (nonroot_color t j).choose

theorem colorCode_spec {n k : ℕ} (t : Presentation (n+1) k) (j : Fin n) :
    t.color (t.root.succAbove j)=some (colorCode t j) := (nonroot_color t j).choose_spec

noncomputable def upperCode {n k : ℕ} (t : Presentation (n+1) k) :
    (Fin (n+1)→Fin (n+1)) × (Fin n→Fin k) := (parent t,colorCode t)

theorem upperCode_injective {n k : ℕ} : Function.Injective (@upperCode n k) := by
  intro s t he
  have h₁ : parent s = parent t := congrArg Prod.fst he
  have h₂ : colorCode s = colorCode t := congrArg Prod.snd he
  have hr : s.root=t.root := (parent_fixed t s.root).mp ((congrFun h₁ s.root).symm.trans (parent_root s))
  have hg : s.graph=t.graph := by
    ext x y
    rw [adj_iff_parent s,adj_iff_parent t,h₁]
  have hc : s.color=t.color := by
    funext u
    by_cases h : u=s.root
    · exact ((s.uncolored _).mpr h).trans ((t.uncolored _).mpr (h.trans hr)).symm
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
    rw [colorCode_spec,hr,colorCode_spec,h₂]
  cases s
  cases t
  cases hr
  cases hg
  cases hc
  rfl

theorem finite_presentation (n k : ℕ) : Finite (Presentation n k) := by
  cases n with
  | zero => exact Finite.of_injective (fun t : Presentation 0 k=>t.root) (fun t=>t.root.elim0)
  | succ n => exact Finite.of_injective upperCode upperCode_injective

theorem card_rigid_upper (n k : ℕ) :
    Nat.card {t : Presentation (n+1) k // Rigid t} ≤ (n+1)^(n+1)*k^n := by
  let code (s : {t : Presentation (n+1) k // Rigid t}) := upperCode s.val
  have h := Nat.card_le_card_of_injective code (upperCode_injective.comp Subtype.val_injective)
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_fin] using h

theorem upper_factorial {n k : ℕ} (hn : 0<n) :
    A n k * n.factorial ≤ n^n*k^(n-1) := by
  cases n with
  | zero => omega
  | succ n =>
    exact (Nat.div_mul_le_self _ _).trans (card_rigid_upper n k)

theorem upper_bound {n k : ℕ} (hn : 0<n) :
    A n k ≤ n^n*k^(n-1)/n.factorial := by
  exact (Nat.le_div_iff_mul_le (Nat.factorial_pos _)).2 (upper_factorial hn)

end Astra255517

open OMA.S_oeis_a255517 SimpleGraph
namespace Astra255517.LowerBound
structure Rooted (V : Type) where
  root : V
  depth : V→ℕ
  parent : V→V
  rootDepth : depth root=0
  decrease : ∀x,x≠root → depth (parent x)+1=depth x
namespace Rooted
variable {V W : Type}
def graph (T : Rooted V) : SimpleGraph V where
  Adj x y := (x≠T.root ∧ T.parent x=y) ∨ (y≠T.root ∧ T.parent y=x)
  symm := ⟨fun _ _=>Or.symm⟩
  loopless := ⟨fun x h=>by
    have ⟨hx,he⟩ := h.elim id id
    have := T.decrease x hx
    rw [he] at this
    omega⟩

theorem adj_depth (T : Rooted V) {x y : V} (h : T.graph.Adj x y) : T.depth x≤T.depth y+1 := by
  rcases h with ⟨hn,he⟩|⟨hn,he⟩
  · have hh := T.decrease x hn;rw [he] at hh;omega
  · have hh := T.decrease y hn;rw [he] at hh;omega

theorem parentAdj (T : Rooted V) {x : V} (h : x≠T.root) : T.graph.Adj x (T.parent x) := Or.inl ⟨h,rfl⟩

theorem reaches (T : Rooted V) (x : V) : T.graph.Reachable T.root x := by
  by_cases hx : x=T.root
  · subst x;exact Reachable.refl _
  · exact (reaches T (T.parent x)).trans (T.parentAdj hx).symm.reachable
termination_by T.depth x
decreasing_by have := T.decrease x hx;omega

noncomputable def edgeEquiv (T : Rooted V) : {x : V // x≠T.root} ≃ T.graph.edgeSet := by
  let edge (x : {x : V // x≠T.root}) : T.graph.edgeSet := ⟨s(x.1,T.parent x.1),T.parentAdj x.2⟩
  apply Equiv.ofBijective edge
  constructor
  · intro a b he
    have h : s(a.1,T.parent a.1)=s(b.1,T.parent b.1) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp h with ⟨hab,_⟩|⟨h₁,h₂⟩
    · exact Subtype.ext hab
    · have ha := T.decrease _ a.2
      have hb := T.decrease _ b.2
      rw [←h₁] at hb
      rw [h₂] at ha
      omega
  · rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | _ x y =>
      change T.graph.Adj x y at he
      rcases he with ⟨hx,h⟩|⟨hy,h⟩
      · exact ⟨⟨x,hx⟩,Subtype.ext (h ▸ rfl)⟩
      · refine ⟨⟨y,hy⟩,Subtype.ext ?_⟩
        change s(y,T.parent y)=s(x,y)
        rw [h,Sym2.eq_swap]

theorem tree (T : Rooted V) [Finite V] : T.graph.IsTree := by
  classical
  letI := Fintype.ofFinite V
  haveI : Nonempty V := ⟨T.root⟩
  apply isTree_iff_connected_and_card.mpr
  constructor
  · exact ⟨fun x y=>(T.reaches x).symm.trans (T.reaches y)⟩
  · rw [←Nat.card_congr T.edgeEquiv,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    have hc := Fintype.card_subtype_compl (fun x : V=>x=T.root)
    have hc' : Fintype.card {x : V // x≠T.root}=Fintype.card V-1 := by
      simpa only [Fintype.card_subtype_eq] using hc
    have pos := Fintype.card_pos (α:=V)
    omega

theorem depth_le (T : Rooted V) (S : Rooted W) (f : V→W) (root : f T.root=S.root)
    (adj : ∀x y,T.graph.Adj x y→S.graph.Adj (f x) (f y)) (x : V) : S.depth (f x)≤T.depth x := by
  by_cases hx : x=T.root
  · subst x;rw [root,S.rootDepth,T.rootDepth]
  · have ih := depth_le T S f root adj (T.parent x)
    have one := S.adj_depth (adj _ _ (T.parentAdj hx))
    have h := T.decrease x hx
    omega
termination_by T.depth x
decreasing_by have := T.decrease x hx;omega

theorem depth_eq (T : Rooted V) (S : Rooted W) (f : V≃W) (root : f T.root=S.root)
    (adj : ∀x y,T.graph.Adj x y↔S.graph.Adj (f x) (f y)) (x : V) : S.depth (f x)=T.depth x := by
  apply Nat.le_antisymm (T.depth_le S f root (fun a b=>(adj a b).mp) x)
  have rev (a b : W) : S.graph.Adj a b → T.graph.Adj (f.symm a) (f.symm b) := by
    simpa using (adj (f.symm a) (f.symm b)).mpr
  simpa using S.depth_le T f.symm (f.symm_apply_eq.mpr root.symm) rev (f x)

theorem parent_eq (T : Rooted V) (S : Rooted W) (f : V≃W) (root : f T.root=S.root)
    (adj : ∀x y,T.graph.Adj x y↔S.graph.Adj (f x) (f y)) (x : V) (hx : x≠T.root) :
    S.parent (f x)=f (T.parent x) := by
  have d := T.depth_eq S f root adj
  rcases (adj _ _).mp (T.parentAdj hx) with ⟨_,he⟩|⟨hn,he⟩
  · exact he
  · have h := S.decrease _ hn
    rw [he,d,d] at h
    have h₁ := T.decrease _ hx
    omega
end Rooted
end Astra255517.LowerBound

namespace Astra255517.LowerBound
open OMA.S_oeis_a255517 SimpleGraph
abbrev Vertex (t w : ℕ) := Option (Fin (t+1) × Fin w)
abbrev Palette (k w : ℕ) := {s : Finset (Fin k) // s.card=w}
abbrev Choices (t k w : ℕ) := (Fin (t+1) → Palette k w) × (Fin t → Fin w → Fin w)
variable {t k w : ℕ}
def layerParent (p : Fin t → Fin w → Fin w) : Vertex t w → Vertex t w
  | none => none
  | some (i,a) => Fin.cases none (fun j => some (j.castSucc,p j a)) i

def ranked (p : Fin t → Fin w → Fin w) : Rooted (Vertex t w) where
  root := none
  depth x := x.elim 0 (fun v=>v.1.val+1)
  parent := layerParent p
  rootDepth := rfl
  decrease x hx := by
    obtain ⟨⟨i,a⟩,rfl⟩ := Option.ne_none_iff_exists'.mp hx
    induction i using Fin.cases with
    | zero => rfl
    | succ j => rfl

noncomputable def hue (C : Fin (t+1) → Palette k w) : Vertex t w → Option (Fin k)
  | none => none
  | some (i,a) => some ((C i).1.orderEmbOfFin (C i).2 a)

theorem hue_root (C : Fin (t+1)→Palette k w) (v : Vertex t w) : hue C v=none ↔ v=none := by
  cases v with
  | none => simp [hue]
  | some z => rcases z with ⟨i,a⟩;simp [hue]

theorem hue_level {C : Fin (t+1)→Palette k w} {i : Fin (t+1)} (s : Fin k) :
    s∈(C i).1 ↔ ∃a : Fin w,hue C (some (i,a))=some s := by
  change _ ↔ ∃a : Fin w,some ((C i).1.orderEmbOfFin (C i).2 a)=some s
  simp only [Option.some.injEq]
  exact Set.ext_iff.mp (Finset.range_orderEmbOfFin (C i).1 (C i).2).symm s

theorem layer_iso {X Y : Choices t k w} (f : Vertex t w ≃ Vertex t w) (root : f none=none)
    (adj : ∀a b,(ranked X.2).graph.Adj a b ↔ (ranked Y.2).graph.Adj (f a) (f b))
    (colors : ∀a,hue Y.1 (f a)=hue X.1 a) :
    X=Y ∧ ∀v,f v=v := by
  have depth := (ranked X.2).depth_eq (ranked Y.2) f root adj
  have fw (i : Fin (t+1)) (a : Fin w) : ∃b : Fin w,f (some (i,a))=some (i,b) := by
    cases hx : f (some (i,a)) with
    | none =>
      exact False.elim (Option.some_ne_none _ (f.injective (hx.trans root.symm)))
    | some z =>
      rcases z with ⟨j,b⟩
      have h := depth (some (i,a))
      rw [hx] at h
      change j.val+1=i.val+1 at h
      have ij : j=i := Fin.ext (by omega)
      exact ⟨b,by rw [ij]⟩
  have bk (i : Fin (t+1)) (b : Fin w) : ∃a : Fin w,f (some (i,a))=some (i,b) := by
    obtain ⟨v,hv⟩ := f.surjective (some (i,b))
    cases v with
    | none => rw [root] at hv;contradiction
    | some z =>
      rcases z with ⟨j,a⟩
      obtain ⟨u,hu⟩ := fw j a
      have ji : j=i := congrArg Prod.fst (Option.some.inj (hu.symm.trans hv))
      exact ⟨a,ji ▸ hv⟩
  have paletteEq : X.1=Y.1 := by
    funext i
    apply Subtype.ext
    ext s
    rw [hue_level,hue_level]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨b,hb⟩ := fw i a
      exact ⟨b,by rw [←hb,colors,ha]⟩
    · rintro ⟨b,hb⟩
      obtain ⟨a,ha⟩ := bk i b
      exact ⟨a,by rw [←colors,ha,hb]⟩
  have fixed (v : Vertex t w) : f v=v := by
    cases v with
    | none => exact root
    | some z =>
      rcases z with ⟨i,a⟩
      obtain ⟨b,hb⟩ := fw i a
      have h := colors (some (i,a))
      rw [hb,←paletteEq] at h
      have ba : b=a := ((X.1 i).1.orderEmbOfFin (X.1 i).2).injective (Option.some.inj h)
      rwa [ba] at hb
  have par := (ranked X.2).parent_eq (ranked Y.2) f root adj
  have pEq : X.2=Y.2 := by
    funext i a
    have h := par (some (i.succ,a)) (by simp [ranked])
    rw [fixed,fixed] at h
    change some (i.castSucc,Y.2 i a)=some (i.castSucc,X.2 i a) at h
    exact congrArg Prod.snd (Option.some.inj h.symm)
  exact ⟨Prod.ext paletteEq pEq,fixed⟩
end Astra255517.LowerBound

namespace Astra255517.LowerBound
open OMA.S_oeis_a255517 SimpleGraph
variable {t k w N : ℕ}
noncomputable def presentation (X : Choices t k w) (σ : Vertex t w ≃ Fin N) : Presentation N k where
  graph := (ranked X.2).graph.comap σ.symm
  tree := (Iso.comap σ.symm (ranked X.2).graph).isTree_iff.mpr (ranked X.2).tree
  root := σ none
  color i := hue X.1 (σ.symm i)
  uncolored i := (hue_root _ _).trans (by simp [Equiv.symm_apply_eq])

theorem rigid (X : Choices t k w) (σ : Vertex t w ≃ Fin N) : Rigid (presentation X σ) := by
  intro z hz hc hg i
  let f := (σ.trans z).trans σ.symm
  have rt : f none=none := by
    change σ.symm (z (σ none))=none
    change z (σ none)=σ none at hz
    rw [hz,σ.symm_apply_apply]
  have adj (a b) : (ranked X.2).graph.Adj a b ↔ (ranked X.2).graph.Adj (f a) (f b) := by
    have h := (hg (σ a) (σ b)).symm
    change (ranked X.2).graph.Adj (σ.symm (σ a)) (σ.symm (σ b)) ↔ (ranked X.2).graph.Adj (σ.symm (z (σ a))) (σ.symm (z (σ b))) at h
    simpa only [f,Equiv.trans_apply,Equiv.symm_apply_apply] using h
  have col (a) : hue X.1 (f a)=hue X.1 a := by
    have h := hc (σ a)
    change hue X.1 (σ.symm (z (σ a)))=hue X.1 (σ.symm (σ a)) at h
    simpa only [f,Equiv.trans_apply,Equiv.symm_apply_apply] using h
  have fixed := (layer_iso (X:=X) (Y:=X) f rt adj col).2 (σ.symm i)
  change σ.symm (z (σ (σ.symm i)))=σ.symm i at fixed
  simpa using σ.symm.injective fixed

noncomputable def make (p : Choices t k w × (Vertex t w ≃ Fin N)) : {T : Presentation N k // Rigid T} :=
  ⟨presentation p.1 p.2,rigid _ _⟩

theorem make_inj : Function.Injective (make (t:=t) (k:=k) (w:=w) (N:=N)) := by
  rintro ⟨X,σ⟩ ⟨Y,τ⟩ heq
  have h : presentation X σ=presentation Y τ := congrArg Subtype.val heq
  let f := σ.trans τ.symm
  have hr : σ none=τ none := congrArg Presentation.root h
  have rt : f none=none := by simp [f,hr]
  have adj (a b) : (ranked X.2).graph.Adj a b ↔ (ranked Y.2).graph.Adj (f a) (f b) := by
    have hrel := congrArg (fun p : Presentation N k => p.graph.Adj (σ a) (σ b)) h
    change (ranked X.2).graph.Adj (σ.symm (σ a)) (σ.symm (σ b)) = (ranked Y.2).graph.Adj (τ.symm (σ a)) (τ.symm (σ b)) at hrel
    simpa only [f,Equiv.trans_apply,Equiv.symm_apply_apply] using Iff.of_eq hrel
  have col (a) : hue Y.1 (f a)=hue X.1 a := by
    have hcol := congrArg (fun p : Presentation N k => p.color (σ a)) h
    change hue X.1 (σ.symm (σ a))=hue Y.1 (τ.symm (σ a)) at hcol
    simpa only [f,Equiv.trans_apply,Equiv.symm_apply_apply] using hcol.symm
  obtain ⟨inputs,fixed⟩ := layer_iso f rt adj col
  apply Prod.ext inputs
  exact Equiv.ext (fun a=>τ.symm_apply_eq.mp (fixed a))

theorem card_vertex : Fintype.card (Vertex t w)=1+(t+1)*w := by
  simp [Vertex,Nat.add_comm]

theorem card_choices : Fintype.card (Choices t k w)=(k.choose w)^(t+1)*(w^w)^t := by
  simp [Choices,Palette,Fintype.card_fun]

theorem count_lower (t w k : ℕ) :
    (k.choose w)^(t+1)*(w^w)^t ≤ A (1+(t+1)*w) k := by
  classical
  let N := 1+(t+1)*w
  letI : Finite (Presentation N k) := finite_presentation N k
  let σ : Vertex t w ≃ Fin N := (Fintype.equivFin _).trans (finCongr card_vertex)
  have count := Nat.card_le_card_of_injective (make (t:=t) (w:=w) (k:=k) (N:=N)) make_inj
  rw [Nat.card_eq_fintype_card (α:=Choices t k w × (Vertex t w ≃ Fin N)),
      Fintype.card_prod,card_choices,Fintype.card_equiv σ,card_vertex] at count
  exact (Nat.le_div_iff_mul_le (Nat.factorial_pos N)).mpr count

end Astra255517.LowerBound

namespace Astra255517
open OMA.S_oeis_a255517 Real
theorem A_pos {n k : ℕ} (hn : 0<n) (hk : 0<k) : 0<A n k := by
  rcases n with _|n
  · omega
  cases n with
  | zero => have h : 1≤A 1 k := by simpa using LowerBound.count_lower 0 0 k
            exact Nat.lt_of_succ_le h
  | succ t =>
    have h := LowerBound.count_lower t 1 k
    simp only [Nat.choose_one_right,one_pow,mul_one] at h
    rw [Nat.add_comm 1] at h
    exact lt_of_lt_of_le (pow_pos hk _) h

theorem width_choose {k w : ℕ} {d : ℝ} (hw : 0<w) (hkw : w≤k) (hd : 0<d)
    (bound : ∀n : ℕ, 0<n → (k:ℝ)*(A n k:ℝ)≤d^n) :
    (w:ℝ)*(k.choose w:ℝ)^(1/(w:ℝ))≤d := by
  let c : ℝ := k.choose w
  have cp : 0 < c := by dsimp [c];exact_mod_cast Nat.choose_pos hkw
  have wp : 0 < (w:ℝ) := by exact_mod_cast hw
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have bp : 0 < d^w := pow_pos hd _
  have lepow : c*(w:ℝ)^w≤d^w := by
    by_contra! h
    obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (d^(1+w)/((k:ℝ)*c)) ((one_lt_div bp).mpr h)
    rw [div_pow] at ht
    have hl : c^(t+1)*((w:ℝ)^w)^t ≤ (A (1+(t+1)*w) k:ℝ) := by
      dsimp [c];exact_mod_cast LowerBound.count_lower t w k
    have hb := (mul_le_mul_of_nonneg_left hl kp.le).trans (bound _ (by omega))
    rw [show 1+(t+1)*w=1+w+w*t by ring,pow_add d (1+w),pow_mul d w t,pow_succ c t] at hb
    have hc : (k:ℝ)*c * (c*(w:ℝ)^w)^t ≤ d^(1+w)*(d^w)^t := by
      rw [mul_pow];nlinarith only [hb]
    have strict := (div_lt_div_iff₀ (mul_pos kp cp) (pow_pos bp t)).mp ht
    linarith
  have hroot := Real.rpow_le_rpow (mul_nonneg cp.le (pow_nonneg wp.le _)) lepow
    (show 0≤((w:ℝ)⁻¹) by positivity)
  rw [Real.mul_rpow cp.le (pow_nonneg wp.le _),Real.pow_rpow_inv_natCast wp.le hw.ne',
      Real.pow_rpow_inv_natCast hd.le hw.ne'] at hroot
  simpa [one_div,mul_comm,c] using hroot

theorem width_factorial {k w : ℕ} {d : ℝ} (hw : 0<w) (hkw : w≤k) (hd : 0<d)
    (bound : ∀n : ℕ, 0<n → (k:ℝ)*(A n k:ℝ)≤d^n) :
    ((k:ℝ)+1-w)*w/(w.factorial:ℝ)^(1/(w:ℝ))≤d := by
  have h := k.pow_sub_le_descFactorial w
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  have mul : ((k+1-w:ℕ):ℝ)^w ≤ (w.factorial:ℝ)*(k.choose w:ℝ) := by exact_mod_cast h
  have nn : 0≤((k+1-w:ℕ):ℝ) := by positivity
  have hroot := Real.rpow_le_rpow (pow_nonneg nn w) mul (show 0≤((w:ℝ)⁻¹) by positivity)
  rw [Real.pow_rpow_inv_natCast nn hw.ne',Real.mul_rpow (by positivity) (by positivity),
      Nat.cast_sub (by omega : w≤ k+1),Nat.cast_add,Nat.cast_one] at hroot
  have use := width_choose hw hkw hd bound
  simp only [one_div] at use ⊢
  have hfac : 0 < (w.factorial:ℝ)^((w:ℝ)⁻¹) := Real.rpow_pos_of_pos (by positivity) _
  apply (div_le_iff₀ hfac).mpr
  calc
    _ ≤ ((w.factorial:ℝ)^((w:ℝ)⁻¹)*(k.choose w:ℝ)^((w:ℝ)⁻¹))*w :=
      mul_le_mul_of_nonneg_right hroot (by positivity)
    _ = ((w:ℝ)*(k.choose w:ℝ)^((w:ℝ)⁻¹))*(w.factorial:ℝ)^((w:ℝ)⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right use hfac.le

end Astra255517

namespace Astra255517
namespace Graft
open OMA.S_oeis_a255517 SimpleGraph
variable {m n k : ℕ}
abbrev V (m n : ℕ) := Fin m ⊕ Fin n
def graph (a : Presentation m k) (b : Presentation n k) : SimpleGraph (V m n) :=
  a.graph.sum b.graph ⊔ edge (Sum.inl a.root) (Sum.inr b.root)

theorem graph_LL (a : Presentation m k) (b : Presentation n k) (x y : Fin m) :
    (graph a b).Adj (.inl x) (.inl y) ↔ a.graph.Adj x y := by
  simp [graph,edge,Sym2.eq_iff]
theorem graph_RR (a : Presentation m k) (b : Presentation n k) (x y : Fin n) :
    (graph a b).Adj (.inr x) (.inr y) ↔ b.graph.Adj x y := by
  simp [graph,edge,Sym2.eq_iff]
theorem graph_LR (a : Presentation m k) (b : Presentation n k) (x : Fin m) (y : Fin n) :
    (graph a b).Adj (.inl x) (.inr y) ↔ x=a.root ∧ y=b.root := by
  simp [graph,edge,Sym2.eq_iff]

theorem graph_tree (a : Presentation m k) (b : Presentation n k) : (graph a b).IsTree := by
  classical
  apply isTree_iff_connected_and_card.mpr
  refine ⟨a.tree.connected.sum_sup_edge b.tree.connected,?_⟩
  let G := a.graph.sum b.graph
  have h₁ := a.tree.card_edgeFinset
  have h₂ := b.tree.card_edgeFinset
  have h₃ := Fintype.card_congr (edgeSetSumEquiv (G:=a.graph) (H:=b.graph))
  have h₄ := G.card_edgeFinset_sup_edge (by simp [G] : ¬G.Adj (Sum.inl a.root) (.inr b.root)) (by simp)
  simp only [Fintype.card_sum,←edgeFinset_card,Fintype.card_fin] at h₁ h₂ h₃
  change Nat.card (G ⊔ edge (Sum.inl a.root) (.inr b.root)).edgeSet + 1 = Nat.card (Fin m ⊕ Fin n)
  simp only [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin,←edgeFinset_card]
  change G.edgeFinset.card = _ at h₃
  omega

def color (a : Presentation m k) (b : Presentation n k) (c : Fin k) : V m n → Option (Fin k)
  | .inl x=>a.color x
  | .inr x=>if x=b.root then some c else b.color x

theorem color_none (a : Presentation m k) (b : Presentation n k) (c : Fin k) (v : V m n) :
    color a b c v=none ↔ v=Sum.inl a.root := by
  cases v with
  | inl x => simp [color,a.uncolored]
  | inr x => by_cases h : x=b.root <;> simp [color,h,b.uncolored]

noncomputable def glued (a : Presentation m k) (b : Presentation n k) (c : Fin k)
    (e : V m n ≃ Fin (m+n)) : Presentation (m+n) k where
  graph := (graph a b).map e.toEmbedding
  tree := (Iso.map e (graph a b)).isTree_iff.mp (graph_tree a b)
  root := e (.inl a.root)
  color u := color a b c (e.symm u)
  uncolored u := by rw [color_none,Equiv.symm_apply_eq]

theorem glued_adj (a : Presentation m k) (b : Presentation n k) (c : Fin k)
    (e : V m n ≃ Fin (m+n)) (x y : V m n) :
    (glued a b c e).graph.Adj (e x) (e y) ↔ (graph a b).Adj x y := (Iso.map e (graph a b)).map_rel_iff

structure Blocks (e : V m n ≃ V m n) where
  left : Equiv.Perm (Fin m)
  right : Equiv.Perm (Fin n)
  L : ∀x,e (.inl x)=.inl (left x)
  R : ∀x,e (.inr x)=.inr (right x)

theorem preservation {a a' : Presentation m k} {b b' : Presentation n k} (hsize : m<n)
    (e : V m n ≃ V m n) (eroot : e (.inl a.root)=.inl a'.root)
    (eadj : ∀x y,(graph a b).Adj x y → (graph a' b').Adj (e x) (e y)) :
    Nonempty (Blocks e) := by
  classical
  have noRoot (y : Fin n) : e (.inr y)≠.inl a'.root := fun h=>by
    have := e.injective (h.trans eroot.symm)
    contradiction
  have edgeSides {i j : Fin n} (h : b.graph.Adj i j) :
      (e (.inr i)).isLeft=(e (.inr j)).isLeft := by
    have h' := eadj _ _ ((graph_RR a b i j).mpr h)
    cases hi : e (.inr i) with
    | inl x =>
      cases hj : e (.inr j) with
      | inl y => rfl
      | inr y =>
        rw [hi,hj] at h'
        exact (noRoot i (hi.trans (congrArg Sum.inl ((graph_LR ..).mp h').1))).elim
    | inr x =>
      cases hj : e (.inr j) with
      | inr y => rfl
      | inl y =>
        rw [hi,hj] at h'
        exact (noRoot j (hj.trans (congrArg Sum.inl ((graph_LR ..).mp h'.symm).1))).elim
  have constant (i j : Fin n) : (e (.inr i)).isLeft=(e (.inr j)).isLeft := by
    obtain ⟨p⟩ := b.tree.connected i j
    induction p with
    | nil => rfl
    | cons h p ih => exact (edgeSides h).trans ih
  have allRight (i : Fin n) : ∃x:Fin n,e (.inr i)=.inr x := by
    cases hi : e (.inr i) with
    | inr x => exact ⟨x,rfl⟩
    | inl x =>
      have each (j : Fin n) : ∃v:Fin m,e (.inr j)=.inl v := by
        have hh := constant i j
        cases hj : e (.inr j) with
        | inl v => exact ⟨v,rfl⟩
        | inr v => simp [hi,hj] at hh
      choose f hf using each
      have hinj : Function.Injective f := fun u v h=>Sum.inr_injective (e.injective ((hf u).trans ((congrArg Sum.inl h).trans (hf v).symm)))
      have hh := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_fin] at hh
      omega
  choose r hr using allRight
  have hir : Function.Injective r := fun u v h=>Sum.inr_injective (e.injective ((hr u).trans ((congrArg Sum.inr h).trans (hr v).symm)))
  let R := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hir)
  have allLeft (i : Fin m) : ∃x:Fin m,e (.inl i)=.inl x := by
    cases hi : e (.inl i) with
    | inl x => exact ⟨x,rfl⟩
    | inr x =>
      obtain ⟨y,hy⟩ := R.surjective x
      change r y=x at hy
      have hh := e.injective (hi.trans ((congrArg Sum.inr hy.symm).trans (hr y).symm))
      contradiction
  choose l hl using allLeft
  have hil : Function.Injective l := fun u v h=>Sum.inl_injective (e.injective ((hl u).trans ((congrArg Sum.inl h).trans (hl v).symm)))
  exact ⟨⟨Equiv.ofBijective l (Finite.injective_iff_bijective.mp hil),R,hl,hr⟩⟩
end Graft
end Astra255517

namespace Astra255517.Graft
open OMA.S_oeis_a255517 SimpleGraph
variable {m n k : ℕ}
structure Pieces (a a' : Presentation m k) (b b' : Presentation n k) (c c' : Fin k)
    (q : V m n ≃ V m n) extends Blocks q where
  lr : left a.root=a'.root
  rr : right b.root=b'.root
  lc : ∀x,a'.color (left x)=a.color x
  rc : ∀x,b'.color (right x)=b.color x
  lg : ∀x y,a'.graph.Adj (left x) (left y) ↔ a.graph.Adj x y
  rg : ∀x y,b'.graph.Adj (right x) (right y) ↔ b.graph.Adj x y
  ce : c=c'

theorem splitGraft {a a' : Presentation m k} {b b' : Presentation n k} {c c' : Fin k} (hsize : m<n)
    (q : V m n ≃ V m n) (pr : q (.inl a.root)=.inl a'.root)
    (pc : ∀v,color a' b' c' (q v)=color a b c v)
    (pg : ∀v w,(graph a' b').Adj (q v) (q w) ↔ (graph a b).Adj v w) :
    Nonempty (Pieces a a' b b' c c' q) := by
  obtain ⟨d⟩ := preservation hsize q pr (fun x y=> (pg x y).mpr)
  have lr : d.left a.root=a'.root := Sum.inl.inj ((d.L _).symm.trans pr)
  have edge := (pg (.inl a.root) (.inr b.root)).mpr ((graph_LR ..).mpr ⟨rfl,rfl⟩)
  rw [d.L,d.R,graph_LR] at edge
  have rr := edge.2
  have ce := pc (.inr b.root)
  rw [d.R] at ce
  simp only [color,rr,ite_true,Option.some.injEq] at ce
  refine ⟨⟨d,lr,rr,?_,?_,?_,?_,ce.symm⟩⟩
  · intro x
    have hh := pc (.inl x)
    rwa [d.L] at hh
  · intro x
    by_cases h : x=b.root
    · subst x
      rw [rr,(b.uncolored _).mpr rfl,(b'.uncolored _).mpr rfl]
    have h' : d.right x≠b'.root := fun he=>h (d.right.injective (he.trans rr.symm))
    have hh := pc (.inr x)
    simpa only [d.R,color,if_neg h,if_neg h'] using hh
  · intro x y
    simpa only [d.L,graph_LL] using pg (.inl x) (.inl y)
  · intro x y
    simpa only [d.R,graph_RR] using pg (.inr x) (.inr y)

abbrev lifted (e f : V m n ≃ Fin (m+n)) (p : Equiv.Perm (Fin (m+n))) := (e.trans p).trans f.symm

theorem glued_parts {a a' : Presentation m k} {b b' : Presentation n k} {c c' : Fin k}
    {e f : V m n ≃ Fin (m+n)} (hsize : m<n) (p : Equiv.Perm (Fin (m+n)))
    (pr : p (glued a b c e).root = (glued a' b' c' f).root)
    (pc : ∀v,(glued a' b' c' f).color (p v)=(glued a b c e).color v)
    (pg : ∀v w,(glued a' b' c' f).graph.Adj (p v) (p w) ↔ (glued a b c e).graph.Adj v w) :
    Nonempty (Pieces a a' b b' c c' (lifted e f p)) := by
  apply splitGraft hsize
  · exact f.symm_apply_eq.mpr pr
  · intro x
    have hh := pc (e x)
    simpa only [glued,Equiv.symm_apply_apply,lifted,Equiv.trans_apply] using hh
  · intro x y
    rw [←glued_adj a' b' c' f,←glued_adj a b c e]
    simpa only [lifted,Equiv.trans_apply,Equiv.apply_symm_apply] using pg (e x) (e y)

theorem glued_rigid {a : Presentation m k} {b : Presentation n k} (c : Fin k)
    (e : V m n ≃ Fin (m+n)) (hsize : m<n) (ha : Rigid a) (hb : Rigid b) :
    Rigid (glued a b c e) := by
  intro p pr pc pg u
  obtain ⟨d⟩ := glued_parts hsize p pr pc pg
  have hl := ha d.left d.lr d.lc d.lg
  have hr := hb d.right d.rr d.rc d.rg
  obtain ⟨x,rfl⟩ := e.surjective u
  apply e.symm.injective
  rw [Equiv.symm_apply_apply]
  change lifted e e p x=x
  cases x with
  | inl x => rw [d.L,hl]
  | inr x => rw [d.R,hr]

theorem equal_parts {a a' : Presentation m k} {b b' : Presentation n k} {c c' : Fin k}
    {e f : V m n ≃ Fin (m+n)} (hsize : m<n) (h : glued a b c e=glued a' b' c' f) :
    Nonempty (Pieces a a' b b' c c' (lifted e f (Equiv.refl _))) := by
  apply glued_parts hsize (Equiv.refl _)
  · rw [h];rfl
  · intro v;rw [h];rfl
  · intro v w;rw [h];rfl

theorem pres_ext {s t : Presentation n k} (hr : s.root=t.root) (hc : s.color=t.color)
    (hg : s.graph=t.graph) : s=t := by
  cases s;cases t;cases hr;cases hc;cases hg;rfl

theorem fixed_code {a a' : Presentation m k} {b b' : Presentation n k} {c c' : Fin k}
    {e : V m n ≃ Fin (m+n)} (hsize : m<n) (h : glued a b c e=glued a' b' c' e) :
    a=a' ∧ b=b' ∧ c=c' := by
  obtain ⟨d⟩ := equal_parts hsize h
  have hl (i : Fin m) : d.left i=i := by simpa [lifted] using (d.L i).symm
  have hr (i : Fin n) : d.right i=i := by simpa [lifted] using (d.R i).symm
  refine ⟨pres_ext (by simpa only [hl] using d.lr) (funext fun x=>by simpa only [hl] using (d.lc x).symm)
    (by ext x y;simpa only [hl] using (d.lg x y).symm),?_⟩
  exact ⟨pres_ext (by simpa only [hr] using d.rr) (funext fun x=>by simpa only [hr] using (d.rc x).symm)
    (by ext x y;simpa only [hr] using (d.rg x y).symm),d.ce⟩

end Astra255517.Graft

namespace Astra255517.Graft
open OMA.S_oeis_a255517 Finset
variable {m n k : ℕ}

abbrev Cut (m n : ℕ) := ↥((univ : Finset (Fin (m+n))).powersetCard m)
abbrev Rig (n k : ℕ) := {t : Presentation n k // Rigid t}

theorem cut_card (s : Cut m n) : s.val.card=m := (mem_powersetCard.mp s.property).2

noncomputable def leftEquiv (s : Cut m n) : Fin m ≃ (s.val : Set (Fin (m+n))) :=
  Fintype.equivOfCardEq (by simp [cut_card s])

noncomputable def rightEquiv (s : Cut m n) : Fin n ≃ ((s.val:Set (Fin (m+n)))ᶜ : Set (Fin (m+n))) :=
  Fintype.equivOfCardEq (by
    rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,←Finset.coe_compl]
    simp [Nat.card_eq_fintype_card]
    have heq : univ.filter (fun x:Fin (m+n)=>x∉s.val) = s.valᶜ := by ext x;simp
    rw [heq,Finset.card_compl,Fintype.card_fin,cut_card];omega)

noncomputable def label (s : Cut m n) : V m n ≃ Fin (m+n) :=
  ((leftEquiv s).sumCongr (rightEquiv s)).trans (Equiv.Set.sumCompl (s.val:Set (Fin (m+n))))

theorem image_left (s : Cut m n) (u : Fin (m+n)) :
    u∈s.val ↔ ∃v:Fin m,label s (.inl v)=u := by
  constructor
  · intro h
    refine ⟨(leftEquiv s).symm ⟨u,h⟩,?_⟩
    simp only [label,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Equiv.apply_symm_apply]
    rfl
  · rintro ⟨v,rfl⟩
    exact ((leftEquiv s) v).property

abbrev Input (m n k : ℕ) := Cut m n × Rig m k × Rig n k × Fin k

noncomputable def encode (hsize : m<n) (u : Input m n k) : Rig (m+n) k :=
  ⟨glued u.2.1.val u.2.2.1.val u.2.2.2 (label u.1),
   glued_rigid _ _ hsize u.2.1.property u.2.2.1.property⟩

theorem encode_injective (hsize : m<n) : Function.Injective (@encode m n k hsize) := by
  rintro ⟨s,a,b,c⟩ ⟨t,a',b',c'⟩ he
  have eq : glued a.val b.val c (label s)=glued a'.val b'.val c' (label t) := congrArg Subtype.val he
  obtain ⟨d⟩ := equal_parts hsize eq
  have hmap (x : Fin m) : label s (.inl x)=label t (.inl (d.left x)) := by
    apply (label t).symm.injective
    rw [Equiv.symm_apply_apply]
    exact d.L x
  have hst : s=t := by
    apply Subtype.ext
    ext u
    rw [image_left,image_left]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,(hmap i).symm⟩
    · rintro ⟨j,rfl⟩
      refine ⟨d.left.symm j,?_⟩
      rw [hmap,Equiv.apply_symm_apply]
  subst t
  obtain ⟨ha,hb,hc⟩ := fixed_code hsize eq
  exact Prod.ext rfl (Prod.ext (Subtype.ext ha) (Prod.ext (Subtype.ext hb) hc))

theorem numerator_lower (hsize : m<n) :
    (m+n).choose m * (Nat.card (Rig m k) * (Nat.card (Rig n k) * k)) ≤ Nat.card (Rig (m+n) k) := by
  classical
  letI := finite_presentation (m+n) k
  have h := Nat.card_le_card_of_injective (@encode m n k hsize) (encode_injective hsize)
  have hcard : Nat.card (Cut m n)=(m+n).choose m := by
    change Nat.card ↥((univ : Finset (Fin (m+n))).powersetCard m)=_
    simp [Nat.card_eq_fintype_card,card_powersetCard]
  simpa only [Input,Nat.card_prod,Nat.card_fin,hcard] using h

theorem multiplicative (hsize : m<n) : k*A n k*A m k ≤ A (n+m) k := by
  rw [Nat.add_comm n m]
  apply (Nat.le_div_iff_mul_le (Nat.factorial_pos (m+n))).2
  have hfac : (m+n).choose m * m.factorial * n.factorial = (m+n).factorial := by
    simpa only [Nat.add_sub_cancel_left] using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)
  have a : A m k * m.factorial ≤ Nat.card (Rig m k) := Nat.div_mul_le_self _ _
  have b : A n k * n.factorial ≤ Nat.card (Rig n k) := Nat.div_mul_le_self _ _
  calc k*A n k*A m k*(m+n).factorial =
       (m+n).choose m * ((A m k*m.factorial)*((A n k*n.factorial)*k)) := by rw [←hfac];ring
      _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.mul_le_mul a (Nat.mul_le_mul_right _ b))).trans (numerator_lower hsize)
end Astra255517.Graft

open Filter Set Topology Real
namespace Astra255517
theorem weak_fekete {v : ℕ → ℝ} {M : ℝ}
    (nonneg : ∀ n, 0 ≤ v n) (bounded : ∀ n, v n ≤ M*n)
    (join : ∀ n m : ℕ, 0 < m → m < n → v n+v m ≤ v (n+m)) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => v n / n) atTop (𝓝 L) ∧ ∀ n : ℕ, 0 < n → v n/n ≤ L := by
  let V : Set ℝ := {x | ∃ n : ℕ, 0 < n ∧ v n/n=x}
  have bon : BddAbove V := ⟨M,fun x ⟨n,hn,eq⟩ => eq ▸ (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr (bounded n)⟩
  have non : V.Nonempty := ⟨_,1,by decide,rfl⟩
  let L := sSup V
  have le (n : ℕ) (hn : 0 < n) : v n / n ≤ L := le_csSup bon ⟨n,hn,rfl⟩
  refine ⟨L,tendsto_order.mpr ⟨?_,?_⟩,le⟩
  · intro b hb
    obtain ⟨x,hx,hb'⟩ := exists_lt_of_lt_csSup non hb
    obtain ⟨m,hm,rfl⟩ := hx
    have pos : 0 < (m:ℝ) := by exact_mod_cast hm
    let s : ℝ := v m/m
    have spos : 0 ≤ s := div_nonneg (nonneg _) pos.le
    have sm : (m:ℝ)*s = v m := by dsimp [s];field_simp
    have lo (n : ℕ) : ((n:ℝ)-2*m)*s ≤ v n := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases h : n ≤ 2*m
        · have cast : (n:ℝ) ≤ 2*m := by exact_mod_cast h
          exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr cast) spos) (nonneg n)
        · have hdiff : m < n-m := by omega
          have prev := ih (n-m) (by omega)
          have step := join (n-m) m hm hdiff
          rw [Nat.sub_add_cancel (by omega : m ≤ n)] at step
          rw [Nat.cast_sub (by omega : m ≤ n)] at prev
          nlinarith
    have lim : Tendsto (fun n : ℕ => s-(2*m*s)/(n:ℝ)) atTop (𝓝 s) := by
      simpa using (tendsto_const_nhds (x:=s)).sub ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (2*m*s))
    have low : ∀ᶠ n : ℕ in atTop, b < s-(2*m*s)/(n:ℝ) := lim.eventually (eventually_gt_nhds hb')
    filter_upwards [low,eventually_gt_atTop 0] with n hn hp
    apply hn.trans_le
    have hpos : 0 < (n:ℝ) := by exact_mod_cast hp
    have h := lo n
    rw [le_div_iff₀ hpos]
    field_simp
    linarith
  · intro u hu
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (le n hn).trans_lt hu
end Astra255517

namespace Astra255517
open Filter Topology Real Set OMA.S_oeis_a255517

theorem width_limit :
    Tendsto (fun n : ℕ => (n:ℝ) / (n.factorial:ℝ)^(1/(n:ℝ))) atTop (𝓝 (exp 1)) := by
  have natLim := tendsto_natCast_atTop_atTop (R:=ℝ)
  have small : Tendsto (fun n : ℕ => log (n:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp natLim
  obtain ⟨a,ha,hl⟩ := Stirling.stirlingSeq_has_pos_limit_a
  have remnant := (hl.log ha.ne').div_atTop natLim
  have hconst := natLim.const_div_atTop (log 2)
  have tot : Tendsto (fun n : ℕ => 1-(log (Stirling.stirlingSeq n)/n + (1/2)*(log 2/n+log n/n))) atTop (𝓝 1) := by
    simpa only [zero_add,mul_zero,sub_zero,add_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub (remnant.add ((hconst.add small).const_mul (1/2)))
  apply ((Real.continuous_exp.tendsto (1:ℝ)).comp tot).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have pf : 0 < (n.factorial:ℝ) := by positivity
  have form := Stirling.log_stirlingSeq_formula n
  rw [log_mul (by norm_num) pn.ne', log_div pn.ne' (exp_ne_zero 1), log_exp] at form
  change exp _ = _
  conv_rhs => lhs; rw [← exp_log pn]
  conv_rhs => rhs; rw [← exp_log (rpow_pos_of_pos pf (1/(n:ℝ)))]
  rw [← exp_sub,log_rpow pf]
  apply congrArg Real.exp
  field_simp
  nlinarith

theorem count_upper_real {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    (k:ℝ)*A n k ≤ ((k:ℝ)*exp 1)^n := by
  have hu := upper_factorial (k:=k) hn
  have hcast : (A n k : ℝ)*(n.factorial:ℝ) ≤ (n:ℝ)^n*(k:ℝ)^(n-1) := by exact_mod_cast hu
  have fac : 0 < (n.factorial:ℝ) := by positivity
  have hnum := Real.pow_div_factorial_le_exp (x:=(n:ℝ)) (by positivity) n
  have he : (n:ℝ)^n ≤ exp (n:ℝ)*(n.factorial:ℝ) := (div_le_iff₀ fac).mp hnum
  have ht := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (k:ℝ)^(n-1))
  have eq : (k:ℝ)^n = (k:ℝ)^(n-1)*k := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1≤n from hn)]
    rw [pow_succ]
  rw [mul_pow,Real.exp_one_pow,eq]
  apply (le_of_mul_le_mul_right (a:= (n.factorial:ℝ)) _ fac)
  nlinarith [mul_le_mul_of_nonneg_left (hcast.trans ht) (show 0≤(k:ℝ) by positivity)]

end Astra255517

namespace Astra255517
open OMA.S_oeis_a255517 Filter Set Topology Real

theorem fixed_limit {k : ℕ} (hk : 0 < k)
    (pos : ∀ n : ℕ, 0 < n → 0 < A n k)
    (join : ∀ n m : ℕ, 0 < m → m < n → k*A n k*A m k ≤ A (n+m) k) :
    ∃ d : ℝ, Tendsto (fun n : ℕ => (A n k:ℝ)^(1/(n:ℝ))) atTop (𝓝 d) ∧
      0 < d ∧ d ≤ k*exp 1 ∧ ∀ n : ℕ, 0 < n → (k:ℝ)*A n k ≤ d^n := by
  let K : ℝ := k
  let b (n : ℕ) : ℝ := K*A n k
  let v (n : ℕ) : ℝ := if n=0 then 0 else log (b n)
  have kpos : 0 < K := by dsimp [K]; exact_mod_cast hk
  have bone (n : ℕ) (hn : 0<n) : 1 ≤ b n := by
    dsimp [b,K]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hk.ne' (pos n hn).ne') : 1 ≤ k*A n k)
  have bp (n : ℕ) (hn : 0<n) : 0 < b n := lt_of_lt_of_le zero_lt_one (bone n hn)
  have nn (n : ℕ) : 0 ≤ v n := by
    by_cases hn : n=0
    · simp [v,hn]
    · simpa [v,hn] using log_nonneg (bone n (Nat.pos_of_ne_zero hn))
  have upper (n : ℕ) : v n ≤ log (K*exp 1)*n := by
    by_cases hn : n=0
    · simp [v,hn]
    · have h0 := Nat.pos_of_ne_zero hn
      have hh := log_le_log (bp n h0) (count_upper_real h0 hk)
      simpa [v,hn,log_pow,mul_comm] using hh
  have add (n m : ℕ) (hm : 0 < m) (hmn : m < n) : v n+v m ≤ v (n+m) := by
    have hn := hm.trans hmn
    have hmul : b n*b m ≤ b (n+m) := by
      have hj : K*A n k*A m k ≤ (A (n+m) k:ℝ) := by dsimp [K]; exact_mod_cast join n m hm hmn
      dsimp [b]
      nlinarith [mul_le_mul_of_nonneg_left hj kpos.le]
    have hh := log_le_log (mul_pos (bp n hn) (bp m hm)) hmul
    simpa [v,hn.ne',hm.ne',show n+m ≠ 0 by omega,log_mul (bp n hn).ne' (bp m hm).ne'] using hh
  obtain ⟨L,lim,hL⟩ := weak_fekete nn upper add
  refine ⟨exp L,?_,exp_pos _,?_,?_⟩
  · have l2 : Tendsto (fun n : ℕ => v n/n - log K/n) atTop (𝓝 L) := by
      simpa using lim.sub ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (log K))
    apply ((continuous_exp.tendsto _).comp l2).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have pa : 0 < (A n k:ℝ) := by exact_mod_cast pos n hn
    change exp _ = _
    rw [rpow_def_of_pos pa]
    apply congrArg exp
    simp only [v,if_neg hn.ne',b,log_mul kpos.ne' pa.ne']
    ring
  · have lbound : L ≤ log (K*exp 1) := by
      apply le_of_tendsto lim
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr (upper n)
    exact (exp_le_exp.mpr lbound).trans_eq (exp_log (mul_pos kpos (exp_pos 1)))
  · intro n hn
    have raw := (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mp (hL n hn)
    rw [show v n = log (b n) by simp [v,hn.ne']] at raw
    calc
      _ = exp (log (b n)) := (exp_log (bp n hn)).symm
      _ ≤ exp (L*n) := exp_le_exp.mpr raw
      _ = _ := by rw [mul_comm,exp_nat_mul]
end Astra255517

namespace Astra255517
open OMA.S_oeis_a255517 Filter Set Topology Real

theorem universal_of_join
    (join : ∀ k n m : ℕ, 0 < k → 0 < m → m < n → k*A n k*A m k ≤ A (n+m) k) :
    ∃ d : ℕ → ℝ,
      (∀ k : ℕ, 0 < k → Filter.Tendsto
        (fun n : ℕ => (A n k : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds (d k))) ∧
      Filter.Tendsto (fun k : ℕ => d k / ((k : ℝ) * Real.exp 1))
        Filter.atTop (nhds 1) := by
  classical
  let d (k : ℕ) : ℝ := if hk : 0 < k then
    (fixed_limit hk (fun n hn => A_pos hn hk) (fun n m hm hmn => join k n m hk hm hmn)).choose else 0
  have specs (k : ℕ) (hk : 0 < k) : Tendsto (fun n : ℕ => (A n k:ℝ)^(1/(n:ℝ))) atTop (𝓝 (d k)) ∧
      0 < d k ∧ d k ≤ k*exp 1 ∧ ∀ n : ℕ, 0 < n → (k:ℝ)*A n k ≤ d k^n := by
    simpa only [d,dif_pos hk] using (fixed_limit hk (fun n hn => A_pos hn hk) (fun n m hm hmn => join k n m hk hm hmn)).choose_spec
  refine ⟨d,fun k hk => (specs k hk).1,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro lo hlo
    have approaching : Tendsto (fun w : ℕ => ((w:ℝ)/(w.factorial:ℝ)^(1/(w:ℝ)))/exp 1) atTop (𝓝 1) := by
      simpa [exp_ne_zero] using width_limit.div_const (exp 1)
    obtain ⟨w,hw,strict⟩ := ((eventually_gt_atTop (0:ℕ)).and (approaching.eventually (eventually_gt_nhds hlo))).exists
    let D := ((w:ℝ)/(w.factorial:ℝ)^(1/(w:ℝ)))/exp 1
    have small : Tendsto (fun k : ℕ => D+(1-w)*D/(k:ℝ)) atTop (𝓝 D) := by
      simpa using (tendsto_const_nhds (x:=D)).add ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop ((1-w)*D))
    have better : ∀ᶠ k : ℕ in atTop, lo < D+(1-w)*D/(k:ℝ) := small.eventually (eventually_gt_nhds strict)
    filter_upwards [better,eventually_ge_atTop w] with k hl hkw
    have hk := hw.trans_le hkw
    have kp : 0 < (k:ℝ) := by exact_mod_cast hk
    have spec := specs k hk
    have lower := width_factorial hw hkw spec.2.1 spec.2.2.2
    apply hl.trans_le
    apply (le_div_iff₀ (mul_pos kp (exp_pos 1))).mpr
    calc
      _ = ((k:ℝ)+1-w)*w/(w.factorial:ℝ)^(1/(w:ℝ)) := by
        dsimp [D]
        field_simp
        ring
      _ ≤ _ := lower
  · intro hi hhi
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    have kp : 0 < (k:ℝ) := by exact_mod_cast hk
    exact lt_of_le_of_lt ((div_le_one (mul_pos kp (exp_pos 1))).mpr (specs k hk).2.2.1) hhi
end Astra255517

theorem OMA.solution : type_of% @OMA.S_oeis_a255517.main := by
  apply Astra255517.universal_of_join
  intro k n m hk hm hmn
  exact Astra255517.Graft.multiplicative hmn
