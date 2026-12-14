import OMAReductions.R_arxiv_2009_03418_R1_H2_R2_H1_R1_H2_R1
import Mathlib
/-! Adapted from OpenAI openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (CompleteCrossing). Apache-2.0. -/
section
namespace Qt
namespace Y
end Y
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
abbrev P0 := ℝ × ℝ
abbrev QN (m n : ℕ) := Fin m ⊕ Fin n
abbrev QS (m n : ℕ) := Fin m × Fin n
structure X0 (m n : ℕ) where
 vertex : QN m n → P0
 vertex_injective : Function.Injective vertex
 edge : ∀ e : QS m n, Path (vertex (.inl e.1)) (vertex (.inr e.2))
 edge_injective : ∀ e, Function.Injective (edge e)
 interior_avoids_vertices : ∀ e t, t ∈ Set.Ioo (0 : unitInterval) 1 →
  ∀ v, edge e t ≠ vertex v
def E0 {m n : ℕ} (D : X0 m n) (e : QS m n) : Set P0 :=
 D.edge e '' Set.Ioo (0 : unitInterval) 1
def ProperCrossing (A B : Set P0) (x : P0) : Prop :=
 ∃ chart : OpenPartialHomeomorph P0 P0,
  x ∈ chart.source ∧ chart x = (0,0) ∧
  chart '' (chart.source ∩ A) = chart.target ∩ {y | y.2 = 0} ∧
  chart '' (chart.source ∩ B) = chart.target ∩ {y | y.1 = 0}
def C0 {m n : ℕ} (D : X0 m n) : Set P0 :=
 {x | ∃ e f : QS m n, e ≠ f ∧ x ∈ E0 D e ∧ x ∈ E0 D f}
structure Y0 (m n : ℕ) extends X0 m n where
 crossings_finite : (C0 toX0).Finite
 crossings_proper : ∀ e f, e ≠ f → ∀ x,
  x ∈ E0 toX0 e → x ∈ E0 toX0 f →
  ProperCrossing (E0 toX0 e) (E0 toX0 f) x
 no_triples : ∀ e f g, e ≠ f → e ≠ g → f ≠ g →
  E0 toX0 e ∩ E0 toX0 f ∩
   E0 toX0 g = ∅
end Y
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Set
open scoped BigOperators Classical
namespace Qd
abbrev P0 := ℝ × ℝ
def Qg (x : P0) : ℝ := x.1 ^ 2 + x.2 ^ 2
def Xf (x y : P0) : ℝ := x.1 * y.2 - x.2 * y.1
def Qo (a b : P0) (t : ℝ) : P0 := (1 - t) • a + t • b
structure Qz (V E : Type) where
 src : E → V
 dst : E → V
 loopless : ∀ e, src e ≠ dst e
 simple : ∀ e f, ((src e = src f ∧ dst e = dst f) ∨
  (src e = dst f ∧ dst e = src f)) → e = f
abbrev CompleteEdge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
instance (n : ℕ) : Fintype (CompleteEdge n) := Fintype.ofFinite _
def completeGraph (n : ℕ) : Qz (Fin n) (CompleteEdge n) where
 src e := e.val.1
 dst e := e.val.2
 loopless e := ne_of_lt e.property
 simple e f h := by
  rcases h with h | h
  ·exact Subtype.ext (Prod.ext h.1 h.2)
  ·have he := e.property
   have hf := f.property
   rw [h.1, h.2] at he
   exact (lt_asymm he hf).elim
variable {V E : Type} (G : Qz V E)
namespace Qz
abbrev Qgh (v : V) := {e : E // G.src e = v ∨ G.dst e = v}
end Qz
structure X0 where
 vertex : V → P0
 vertex_injective : Function.Injective vertex
 edge : ∀ e : E, Path (vertex (G.src e)) (vertex (G.dst e))
 edge_injective : ∀ e, Function.Injective (edge e)
 interior_avoids_vertices : ∀ e t, t ∈ Ioo (0 : unitInterval) 1 →
  ∀ v, edge e t ≠ vertex v
variable {G}
def E0 (D : X0 G) (e : E) : Set P0 :=
 D.edge e '' Ioo (0 : unitInterval) 1
structure ProperCrossing (A B : Set P0) (x : P0) : Prop where
 chart_exists : ∃ chart : OpenPartialHomeomorph P0 P0,
  x ∈ chart.source ∧ chart x = (0, 0) ∧
  chart '' (chart.source ∩ A) = chart.target ∩ {y | y.2 = 0} ∧
  chart '' (chart.source ∩ B) = chart.target ∩ {y | y.1 = 0}
def C0 (D : X0 G) : Set P0 :=
 {x | ∃ e f : E, e ≠ f ∧ x ∈ E0 D e ∧ x ∈ E0 D f}
structure Y0 (G : Qz V E) extends X0 G where
 crossings_finite : (C0 toX0).Finite
 crossings_proper : ∀ e f, e ≠ f → ∀ x,
  x ∈ E0 toX0 e → x ∈ E0 toX0 f →
   ProperCrossing (E0 toX0 e) (E0 toX0 f) x
 no_triples : ∀ e f g, e ≠ f → e ≠ g → f ≠ g →
  E0 toX0 e ∩ E0 toX0 f ∩
   E0 toX0 g = ∅
def K0 (D : Y0 G) : ℕ := D.crossings_finite.toFinset.card
def ordinaryCrossingNumber (G : Qz V E) : ℕ := sInf (range (@K0 V E G))
structure Qk {a b : P0} (γ : Path a b) where
 pieces : ℕ
 positive : 0 < pieces
 knot : Fin (pieces + 1) → unitInterval
 increasing : StrictMono knot
 first : knot 0 = 0
 last : knot (Fin.last pieces) = 1
 affine : ∀ i : Fin pieces, ∀ t : unitInterval,
  knot i.castSucc ≤ t → t ≤ knot i.succ →
  γ t = Qo (γ (knot i.castSucc)) (γ (knot i.succ))
   (((t : ℝ) - knot i.castSucc) / ((knot i.succ : ℝ) - knot i.castSucc))
def Qk.vertices {a b : P0} {γ : Path a b}
  (P : Qk γ) (i : ℕ) : P0 :=
 γ (P.knot ⟨min i P.pieces, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
structure Qbi (G : Qz V E) extends Y0 G where
 Qan : ∀ e, Qk (edge e)
 QhB : ∀ e f, e ≠ f →
  (G.src e = G.src f ∨ G.src e = G.dst f ∨ G.dst e = G.src f ∨ G.dst e = G.dst f) →
  Disjoint (E0 toX0 e) (E0 toX0 f)
 Qfp : ∀ e (i : Fin ((Qan e).pieces + 1)),
  edge e ((Qan e).knot i) ∉ C0 toX0
def Qgi (N : Qbi G) (v : V) (e : E) : P0 :=
 if G.src e = v then (N.Qan e).vertices 1 - (N.Qan e).vertices 0
 else (N.Qan e).vertices ((N.Qan e).pieces - 1) -
  (N.Qan e).vertices (N.Qan e).pieces
def Qg4 (cut : ℝ) (a : P0) : ℝ :=
 Complex.arg (Complex.exp (-(cut : ℂ) * Complex.I) * (⟨a.1, a.2⟩ : ℂ))
structure Qh9 (N : Qbi G) where
 cut : V → ℝ
 order : ∀ v, LinearOrder (G.Qgh v)
 QiC : ∀ v (e : G.Qgh v), Qg4 (cut v) (Qgi N v e.val) ≠ Real.pi
 compatible : ∀ v (e f : G.Qgh v),
  @LT.lt _ (order v).toLT e f ↔
   Qg4 (cut v) (Qgi N v e.val) <
    Qg4 (cut v) (Qgi N v f.val)
variable [Fintype V] [Fintype E]
structure Qax (G : Qz V E) where
 length : ℕ
 three_le : 3 ≤ length
 vertex : Fin length → V
 vertex_injective : Function.Injective vertex
 edge : Fin length → E
 follows : ∀ i,
  let j : Fin length := ⟨(i.val + 1) % length,
   Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < 3) three_le)⟩
  (G.src (edge i) = vertex i ∧ G.dst (edge i) = vertex j) ∨
   (G.dst (edge i) = vertex i ∧ G.src (edge i) = vertex j)
def Qax.QhX (C : Qax G) : E → ℝ :=
 fun e => ∑ i, if C.edge i = e then (if G.src e = C.vertex i then 1 else -1) else 0
def inversion (z : P0) : P0 := (z.1 / Qg z, z.2 / Qg z)
end Qd
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
theorem XO (D : Qd.X0 graph) (e : Edge) :
  Qd.E0 D e ⊆ Set.range (D.edge e) := by
 rintro x ⟨t,_,he⟩
 exact ⟨t,he⟩
theorem XL (D : Qd.X0 graph) (e : Edge)
  (x : P0) (hx : x ∈ Set.range (D.edge e)) (hvertex : ∀ j, x ≠ D.vertex j) :
  x ∈ Qd.E0 D e := by
 obtain ⟨t,he⟩ := hx
 have ht0 : t ≠ 0 := by
  intro ht
  subst t
  exact hvertex _ (he.symm.trans (D.edge e).source)
 have ht1 : t ≠ 1 := by
  intro ht
  subst t
  exact hvertex _ (he.symm.trans (D.edge e).target)
 exact ⟨t,⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm ht0),
  lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht1⟩,he⟩
theorem ZF (D : Qd.X0 graph) (e : Edge)
  (x : P0) (hx : x ∈ Qd.E0 D e) (j : Vertex) : x ≠ D.vertex j := by
 obtain ⟨t,ht,he⟩ := hx
 exact fun hj => D.interior_avoids_vertices e t ht j (he.trans hj)
theorem Wt (D : Qd.X0 graph) (e f : Edge)
  (hef : e ≠ f) (x : P0) (he : x ∈ Set.range (D.edge e)) (hf : x ∈ Set.range (D.edge f))
  (hv : ∀ j, x ≠ D.vertex j) : x ∈ Qd.C0 D :=
 ⟨e,f,hef,XL D e x he hv,XL D f x hf hv⟩
end Qb
end
end
section
namespace Qb
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
theorem Qbk (D : Qd.X0 graph) (e : Edge)
  (t : unitInterval) (v : Vertex) (he : D.edge e t=D.vertex v) :
  (t=0 ∧ v=(graph.src e)) ∨ (t=1 ∧ v=(graph.dst e)) := by
 by_cases ht0 : t=0
 ·subst t
  exact Or.inl ⟨rfl,(D.vertex_injective ((D.edge e).source.symm.trans he)).symm⟩
 by_cases ht1 : t=1
 ·subst t
  exact Or.inr ⟨rfl,(D.vertex_injective ((D.edge e).target.symm.trans he)).symm⟩
 exact False.elim (D.interior_avoids_vertices e t
  ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),lt_of_le_of_ne t.property.2 ht1⟩ v he)
end Qb
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
structure Qc (graph : Qd.Qz Vertex Edge) extends Qd.X0 graph where
 crossings_finite : (Qd.C0 toX0).Finite
 no_triples : ∀ e f g, e ≠ f → e ≠ g → f ≠ g →
  Qd.E0 toX0 e ∩ Qd.E0 toX0 f ∩
   Qd.E0 toX0 g = ∅
abbrev toQc  (D : Qd.Y0 graph) :
  Qc graph where
 toX0 := D.toX0
 crossings_finite := D.crossings_finite
 no_triples := D.no_triples
instance QdD  :
  CoeOut (Qd.Y0 graph) (Qc graph) :=
 ⟨toQc⟩
def Qaq  (D : Qc graph) : ℕ :=
 D.crossings_finite.toFinset.card
theorem QcK  (D : Qc graph) :
  Qaq D=(Qd.C0 D.toX0).ncard :=
 (Set.ncard_eq_toFinset_card _ D.crossings_finite).symm
end Qb
namespace Qd.Y0
abbrev toQc {V E : Type} {G : Qz V E} (D : Y0 G) :
  Qb.Qc G := Qb.toQc D
end Qd.Y0
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
open scoped BigOperators Classical
theorem Qgj (D₀ : Qd.Y0 graph) :
  ∃ D : Qd.Y0 graph, Qd.K0 D = Qd.ordinaryCrossingNumber graph := by
 exact csInf_mem (show (Set.range (@Qd.K0 Vertex Edge graph)).Nonempty from
  ⟨Qd.K0 D₀, D₀, rfl⟩)
theorem Qa7 (D : Qd.Y0 graph) :
  Qd.ordinaryCrossingNumber graph ≤ Qd.K0 D :=
 csInf_le' ⟨D, rfl⟩
theorem QeN (D : Qd.Y0 graph) (x : P0)
  (e f : Edge) (hef : e ≠ f)
  (he : x ∈ Qd.E0 D.toX0 e)
  (hf : x ∈ Qd.E0 D.toX0 f) (g : Edge) :
  x ∈ Qd.E0 D.toX0 g ↔ g = e ∨ g = f := by
 constructor
 ·intro hg
  by_contra hh
  have hge : e ≠ g := by tauto
  have hgf : f ≠ g := by tauto
  have hmem : x ∈ Qd.E0 D.toX0 e ∩ Qd.E0 D.toX0 f ∩
    Qd.E0 D.toX0 g := ⟨⟨he,hf⟩,hg⟩
  rw [D.no_triples e f g hef hge hgf] at hmem
  exact hmem
 ·rintro (rfl | rfl) <;> assumption
variable [Fintype Edge]
end Qb
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open scoped BigOperators Classical
namespace Qd
variable {V E : Type} {G : Qz V E}
namespace Qax
end Qax
end Qd
end
end
section
noncomputable section
open scoped BigOperators Classical
namespace Qd
variable {V E : Type} [Fintype V] [Fintype E] (G : Qz V E)
end Qd
end
end
section
noncomputable section
namespace Qb
open Qd (Qz)
variable {V E : Type} {G : Qz V E}
structure ZT (G : Qz V E) where
 edge : E
 forward : Bool
namespace ZT
def fst (d : ZT G) : V := if d.forward then G.src d.edge else G.dst d.edge
def snd (d : ZT G) : V := if d.forward then G.dst d.edge else G.src d.edge
def symm (d : ZT G) : ZT G := ⟨d.edge,!d.forward⟩
@[simp] theorem symm_fst (d : ZT G) : d.symm.fst = d.snd := by
 cases d with | mk e b => cases b <;> rfl
@[simp] theorem symm_snd (d : ZT G) : d.symm.snd = d.fst := by
 cases d with | mk e b => cases b <;> rfl
@[simp] theorem symm_symm (d : ZT G) : d.symm.symm = d := by
 cases d with | mk e b => cases b <;> rfl
end ZT
def Qft (d : ZT G) : ℝ := if d.forward then 1 else -1
@[simp] theorem Qiy (d : ZT G) : Qft d.symm = -Qft d := by
 cases d with | mk e b => cases b <;> norm_num [Qft,ZT.symm]
end Qb
end
end
section
noncomputable section
open scoped BigOperators Classical
namespace Qd
variable {V E : Type} [Fintype E] (G : Qz V E)
end Qd
end
end
section
noncomputable section
open scoped Classical
namespace Qd
variable {V E : Type} [Fintype V] [Fintype E] (G : Qz V E)
end Qd
end
end
section
noncomputable section
open scoped Classical
namespace Qd.Qax
open Qb
variable {V E : Type} {G : Qz V E}
def dart (C : Qax G) (i : Fin C.length) : ZT G :=
 ⟨C.edge i,decide (G.src (C.edge i)=C.vertex i)⟩
theorem QiD (C : Qax G) (i : Fin C.length) : (C.dart i).edge = C.edge i := rfl
theorem Qim (C : Qax G) (i : Fin C.length) :
  Qft (C.dart i) = if G.src (C.edge i)=C.vertex i then 1 else -1 := by
 simp [dart,Qft]
end Qd.Qax
end
end
section
noncomputable section
namespace Qd
variable {V E : Type} [Fintype V] [Fintype E] (G : Qz V E)
end Qd
end
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped Classical
def Xf (u v : P0) : ℝ := u.1*v.2-u.2*v.1
def Qo (a b : P0) (t : ℝ) : P0 := (1-t) • a+t • b
def XF (a b : P0) : Set P0 := Qo a b '' Set.Ioo 0 1
def Xo (a b c d : P0) : Prop :=
 Xf (b-a) (d-c) ≠ 0 ∧
  ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ u ∈ Set.Ioo (0 : ℝ) 1,
   Qo a b t = Qo c d u
def WL (a b c d : P0) : ℝ :=
 if Xo a b c d then
  (if 0 < Xf (b-a) (d-c) then 1 else -1) else 0
@[simp] theorem Qao (a b : P0) : Qo a b 0 = a := by
 simp [Qo]
@[simp] theorem QaW (a b : P0) : Qo a b 1 = b := by
 simp [Qo]
theorem Qg5 (a b : P0) (t : ℝ) :
  Qo b a (1-t) = Qo a b t := by
 simp [Qo, add_comm]
theorem Qhs (u v : P0) : Xf v u = -Xf u v := by
 simp only [Xf]
 ring
theorem QfT (u v : P0) : Xf (-u) v = -Xf u v := by
 simp [Xf]
 ring
theorem Wm (a b c d : P0)
  (hn : Xf (b-a) (d-c) ≠ 0) (t u t' u' : ℝ)
  (h : Qo a b t = Qo c d u)
  (h' : Qo a b t' = Qo c d u') : t = t' ∧ u = u' := by
 have h₁ := congrArg Prod.fst h
 have h₂ := congrArg Prod.snd h
 have h₁' := congrArg Prod.fst h'
 have h₂' := congrArg Prod.snd h'
 change (1-t)*a.1+t*b.1 = (1-u)*c.1+u*d.1 at h₁
 change (1-t)*a.2+t*b.2 = (1-u)*c.2+u*d.2 at h₂
 change (1-t')*a.1+t'*b.1 = (1-u')*c.1+u'*d.1 at h₁'
 change (1-t')*a.2+t'*b.2 = (1-u')*c.2+u'*d.2 at h₂'
 have ht : (t-t') * Xf (b-a) (d-c) = 0 := by
  dsimp [Xf]
  linear_combination (d.2-c.2)*h₁ - (d.1-c.1)*h₂ - (d.2-c.2)*h₁' + (d.1-c.1)*h₂'
 have hu : (u-u') * Xf (b-a) (d-c) = 0 := by
  dsimp [Xf]
  linear_combination (b.2-a.2)*h₁ - (b.1-a.1)*h₂ - (b.2-a.2)*h₁' + (b.1-a.1)*h₂'
 exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hn),
  sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right hn)⟩
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open Polynomial
open scoped BigOperators Classical
def W5 (z a v : P0) : ℝ[X] :=
 C v.2 * X - C v.1 * X^2 + C (Xf (z-a) v)
theorem Qfu (z a v : P0) (t : ℝ) :
  (W5 z a v).eval t = Xf (z+(t,t^2)-a) v := by
 simp [W5,Xf]
 ring
theorem QeT (z a v : P0) (hv : v ≠ 0) :
  W5 z a v ≠ 0 := by
 intro h
 have h₁ := congrArg (fun p : ℝ[X] => p.coeff 1) h
 have h₂ := congrArg (fun p : ℝ[X] => p.coeff 2) h
 norm_num [W5,coeff_C_mul] at h₁ h₂
 apply hv
 exact Prod.ext h₂ h₁
theorem QfU {ι : Type*} [Fintype ι] (a v : ι → P0)
  (hv : ∀ i, v i ≠ 0) (z : P0) (ε : ℝ) (hε : 0 < ε) :
  ∃ o : P0, dist o z < ε ∧ ∀ i, Xf (o-a i) (v i) ≠ 0 := by
 let bad : Finset ℝ := Finset.univ.biUnion (fun i => (W5 z (a i) (v i)).roots.toFinset)
 have hδ : 0 < min ε 1 := lt_min hε (by norm_num)
 obtain ⟨t,ht⟩ := ((Set.Ioo_infinite hδ).sdiff bad.finite_toSet).nonempty
 have ht0 : 0 < t := ht.1.1
 have htε : t < ε := lt_of_lt_of_le ht.1.2 (min_le_left _ _)
 have ht1 : t < 1 := lt_of_lt_of_le ht.1.2 (min_le_right _ _)
 refine ⟨z+(t,t^2),?_,?_⟩
 ·have ht2 : t^2 < ε := by nlinarith
  simp only [Prod.dist_eq,Prod.fst_add,Prod.snd_add,Real.dist_eq,add_sub_cancel_left]
  exact max_lt (by simpa [abs_of_pos ht0] using htε) (by simpa [abs_of_nonneg (sq_nonneg t)] using ht2)
 ·intro i hi
  have hp : (W5 z (a i) (v i)).eval t = 0 := by
   rwa [Qfu]
  apply ht.2
  change t ∈ bad
  apply Finset.mem_biUnion.mpr
  refine ⟨i,Finset.mem_univ i,?_⟩
  simpa [mem_roots (QeT z (a i) (v i) (hv i))] using hp
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped Classical
theorem QfV (a b c d : P0) :
  Xo c d a b ↔ Xo a b c d := by
 constructor
 ·rintro ⟨hn,t,ht,u,hu,he⟩
  refine ⟨?_,u,hu,t,ht,he.symm⟩
  rw [Qhs] at hn
  exact neg_ne_zero.mp hn
 ·rintro ⟨hn,t,ht,u,hu,he⟩
  refine ⟨?_,u,hu,t,ht,he.symm⟩
  rw [Qhs]
  exact neg_ne_zero.mpr hn
theorem Qd6 (a b c d : P0) :
  Xo b a c d ↔ Xo a b c d := by
 have forward : ∀ a b c d : P0,
   Xo a b c d → Xo b a c d := by
  intro a b c d h
  obtain ⟨hn,t,ht,u,hu,he⟩ := h
  refine ⟨?_,1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,u,hu,?_⟩
  ·rw [← neg_sub b a, QfT]
   exact neg_ne_zero.mpr hn
  ·rwa [Qg5]
 exact ⟨forward b a c d, forward a b c d⟩
theorem QcL (r : ℝ) (hr : r ≠ 0) :
  (if 0 < -r then (1 : ℝ) else -1) = -(if 0 < r then 1 else -1) := by
 by_cases hpos : 0 < r
 ·have hn : ¬ 0 < -r := by linarith
  simp [hpos,hn]
 ·have hn : 0 < -r := by rcases lt_or_gt_of_ne hr with hh | hh <;> linarith
  simp [hpos,hn]
theorem Qh5 (a b c d : P0) :
  WL c d a b = -WL a b c d := by
 unfold WL
 rw [QfV]
 by_cases h : Xo a b c d
 ·rw [if_pos h, if_pos h, Qhs]
  exact QcL _ h.1
 ·simp [h]
theorem QhE (a b c d : P0) :
  WL b a c d = -WL a b c d := by
 unfold WL
 rw [Qd6]
 by_cases h : Xo a b c d
 ·rw [if_pos h, if_pos h, ← neg_sub b a, QfT]
  exact QcL _ h.1
 ·simp [h]
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
def Zo (a b c d : P0) : ℝ :=
 Xf (d-c) (a-c) / Xf (b-a) (d-c)
def Zl (a b c d : P0) : ℝ :=
 -Xf (b-a) (c-a) / Xf (b-a) (d-c)
theorem Qdc (a b c d : P0) (hn : Xf (b-a) (d-c) ≠ 0) :
  Qo a b (Zo a b c d) =
   Qo c d (Zl a b c d) := by
 apply Prod.ext
 ·change (1-Zo a b c d)*a.1+Zo a b c d*b.1 =
   (1-Zl a b c d)*c.1+Zl a b c d*d.1
  unfold Zo Zl
  field_simp
  dsimp [Xf]
  ring
 ·change (1-Zo a b c d)*a.2+Zo a b c d*b.2 =
   (1-Zl a b c d)*c.2+Zl a b c d*d.2
  unfold Zo Zl
  field_simp
  dsimp [Xf]
  ring
theorem QdJ (a b c d : P0) (hn : Xf (b-a) (d-c) ≠ 0) :
  Xo a b c d ↔
   Zo a b c d ∈ Set.Ioo (0 : ℝ) 1 ∧
   Zl a b c d ∈ Set.Ioo (0 : ℝ) 1 := by
 constructor
 ·rintro ⟨_,t,ht,u,hu,he⟩
  have hh := Wm a b c d hn t u
   (Zo a b c d) (Zl a b c d)
   he (Qdc a b c d hn)
  exact ⟨hh.1 ▸ ht,hh.2 ▸ hu⟩
 ·rintro ⟨ht,hu⟩
  exact ⟨hn,_,ht,_,hu,Qdc a b c d hn⟩
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
def Zy (a b c : P0) : ℝ := Xf (b-a) (c-a)
theorem Qaz (a b : P0) (t : ℝ) : Zy a b (Qo a b t) = 0 := by
 dsimp [Zy, Xf, Qo]
 ring
theorem QgJ (a b c d : P0) (u : ℝ) :
  Zy a b (Qo c d u) = (1-u)*Zy a b c+u*Zy a b d := by
 dsimp [Zy,Xf,Qo]
 ring
theorem QfH (a b c d : P0) :
  Zy a b d-Zy a b c = Xf (b-a) (d-c) := by
 dsimp [Zy,Xf]
 ring
theorem Qgk (a b c d : P0) :
  Zy c d a-Zy c d b = Xf (b-a) (d-c) := by
 dsimp [Zy,Xf]
 ring
theorem Qhr (a b c d : P0)
  (hc : Zy a b c < 0) (hd : 0 < Zy a b d)
  (ha : 0 < Zy c d a) (hb : Zy c d b < 0) :
  WL a b c d = 1 := by
 have hdiff := QfH a b c d
 have hother := Qgk a b c d
 have hdet : 0 < Xf (b-a) (d-c) := by linarith
 have hcros : Xo a b c d := by
  apply (QdJ a b c d (ne_of_gt hdet)).mpr
  constructor
  ·change 0 < Zy c d a / Xf (b-a) (d-c) ∧ Zy c d a / Xf (b-a) (d-c) < 1
   exact ⟨div_pos ha hdet, (div_lt_one hdet).mpr (by linarith)⟩
  ·change 0 < -Zy a b c / Xf (b-a) (d-c) ∧ -Zy a b c / Xf (b-a) (d-c) < 1
   exact ⟨div_pos (neg_pos.mpr hc) hdet, (div_lt_one hdet).mpr (by linarith)⟩
 simp [WL,hcros,hdet]
theorem Qhl (a b c d : P0)
  (hside : (0 < Zy a b c ∧ 0 < Zy a b d) ∨
   (Zy a b c < 0 ∧ Zy a b d < 0)) : ¬ Xo a b c d := by
 rintro ⟨_,t,ht,u,hu,he⟩
 have hzero := congrArg (Zy a b) he
 rw [Qaz,QgJ] at hzero
 have hpos : 0 < 1-u := by linarith [hu.2]
 rcases hside with ⟨hc,hd⟩ | ⟨hc,hd⟩
 ·have := add_pos (mul_pos hpos hc) (mul_pos hu.1 hd)
  linarith
 ·have := add_neg (mul_neg_of_pos_of_neg hpos hc) (mul_neg_of_pos_of_neg hu.1 hd)
  linarith
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped BigOperators
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped BigOperators
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped Classical
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped BigOperators
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped BigOperators
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped BigOperators Classical
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped BigOperators Classical
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped BigOperators
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped Topology Classical
def QaY (a b c d : P0) : Prop :=
 ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
  Qo a b t = Qo c d u →
   Xf (b-a) (d-c) ≠ 0 ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧ u ∈ Set.Ioo (0 : ℝ) 1
end Y
end
end Qt
end
section
namespace Qt
namespace Y
theorem QbF {ι : Type*} (S : Finset ι) (f : ι → ℝ)
  (hf : ∀ i ∈ S, 0 < f i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ S, ε < f i := by
 classical
 induction S using Finset.induction_on with
 | empty => exact ⟨1,by norm_num,by simp⟩
 | @insert i S hi ih =>
  obtain ⟨ε,hε,hbound⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
  have hfi := hf i (Finset.mem_insert_self i S)
  refine ⟨min (ε/2) (f i/2),lt_min (by linarith) (by linarith),?_⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | hj
  ·exact (min_le_right _ _).trans_lt (by linarith)
  ·exact (min_le_left _ _).trans_lt (by have hh := hbound j hj; linarith)
theorem QgO {ι : Type*} [Fintype ι] [DecidableEq ι]
  (node : ι → ℝ) (hn : Function.Injective node) :
  ∃ ε : ℝ, 0 < ε ∧ ∀ i j, i ≠ j → ε < |node i-node j| := by
 obtain ⟨ε,hε,hb⟩ := QbF
  (Finset.univ.filter (fun ij : ι × ι => ij.1 ≠ ij.2))
  (fun ij => |node ij.1-node ij.2|) (by
   intro ij hij
   exact abs_pos.mpr (sub_ne_zero.mpr (hn.ne (Finset.mem_filter.mp hij).2)))
 exact ⟨ε,hε,fun i j hij => hb (i,j) (by simpa using hij)⟩
end Y
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped Classical BigOperators
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped Topology Classical
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped Classical
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
namespace Y
def QY (a b t : unitInterval) : unitInterval :=
 ⟨(1-t.val)*a.val+t.val*b.val,by
  constructor
  ·exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) a.property.1)
    (mul_nonneg t.property.1 b.property.1)
  ·have h₀ := mul_le_mul_of_nonneg_left a.property.2 (sub_nonneg.mpr t.property.2)
   have h₁ := mul_le_mul_of_nonneg_left b.property.2 t.property.1
   linarith⟩
theorem Qbm (a b t : unitInterval) (hab : a ≤ b) :
  a ≤ QY a b t ∧ QY a b t ≤ b := by
 have hab' : a.val ≤ b.val := hab
 have h₀ := mul_nonneg t.property.1 (sub_nonneg.mpr hab')
 have h₁ := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hab')
 change a.val ≤ (1-t.val)*a.val+t.val*b.val ∧ (1-t.val)*a.val+t.val*b.val ≤ b.val
 constructor <;> nlinarith
end Y
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem WI (a b : unitInterval) (hab : a < b)
  (t : unitInterval) (ht : a ≤ t ∧ t ≤ b) : ∃ u : unitInterval, QY a b u=t := by
 have hd : 0 < b.val-a.val := sub_pos.mpr hab
 have ht0 : 0 ≤ (t.val-a.val)/(b.val-a.val) := div_nonneg (sub_nonneg.mpr ht.1) hd.le
 have ht1 : (t.val-a.val)/(b.val-a.val) ≤ 1 :=
  (div_le_one hd).mpr (sub_le_sub_right (show t.val ≤ b.val from ht.2) a.val)
 refine ⟨⟨(t.val-a.val)/(b.val-a.val),ht0,ht1⟩,?_⟩
 apply Subtype.ext
 change (1-(t.val-a.val)/(b.val-a.val))*a.val+((t.val-a.val)/(b.val-a.val))*b.val=t.val
 field_simp
 ring
def Qf8 {a b : P0} (γ : Path a b) (u v : unitInterval) : Path (γ u) (γ v) where
 toFun := fun t => γ (QY u v t)
 continuous_toFun := by
  apply γ.continuous.comp
  unfold QY
  fun_prop
 source' := by simp [QY]
 target' := by simp [QY]
theorem Qet {a b : P0} (γ : Path a b) (u v : unitInterval) (huv : u < v) :
  Set.range (Qf8 γ u v)=γ '' Set.Icc u v := by
 apply Set.Subset.antisymm
 ·rintro x ⟨t,rfl⟩
  exact ⟨QY u v t,Qbm u v t huv.le,rfl⟩
 ·rintro x ⟨t,ht,rfl⟩
  obtain ⟨s,hs⟩ := WI u v huv t ht
  exact ⟨s,congrArg γ hs⟩
end Y
end
end Qt
end
section
namespace Qt
namespace Y
theorem ZQ (a b t : unitInterval) (hab : a < b)
  (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
  a < QY a b t ∧ QY a b t < b := by
 have hab' : a.val < b.val := hab
 have ht0 : 0 < t.val := ht.1
 have ht1 : t.val < 1 := ht.2
 have h₀ := mul_pos ht0 (sub_pos.mpr hab')
 have h₁ := mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hab')
 change a.val < (1-t.val)*a.val+t.val*b.val ∧ (1-t.val)*a.val+t.val*b.val < b.val
 constructor <;> nlinarith
end Y
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
def Ze (t : unitInterval) : unitInterval := ⟨t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
def XS (t : unitInterval) : unitInterval := ⟨(1+t.val)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
theorem Ww : StrictMono Ze := by
 intro s t hst
 change s.val/2 < t.val/2
 exact div_lt_div_of_pos_right hst (by norm_num)
theorem Wi : StrictMono XS := by
 intro s t hst
 change (1+s.val)/2 < (1+t.val)/2
 have hh : s.val < t.val := hst
 linarith
theorem Qe4 (a b t : unitInterval) :
  QY (Ze a) (Ze b) t=Ze (QY a b t) := by
 apply Subtype.ext
 change (1-t.val)*(a.val/2)+t.val*(b.val/2)=((1-t.val)*a.val+t.val*b.val)/2
 ring
theorem QeO (a b t : unitInterval) :
  QY (XS a) (XS b) t=XS (QY a b t) := by
 apply Subtype.ext
 change (1-t.val)*((1+a.val)/2)+t.val*((1+b.val)/2)=(1+((1-t.val)*a.val+t.val*b.val))/2
 ring
theorem Wz {a b c : P0} (γ : Path a b) (η : Path b c) (t : unitInterval) :
  (γ.trans η) (Ze t)=γ t := by
 rw [← (γ.trans η).extend_extends' (Ze t)]
 rw [Path.extend_trans_of_le_half γ η (show (Ze t).val ≤ 1/2 by
  change t.val/2 ≤ 1/2
  linarith [t.property.2])]
 have he : 2*(Ze t).val=t.val := by change 2*(t.val/2)=t.val; ring
 rw [he,γ.extend_extends']
theorem Wj {a b c : P0} (γ : Path a b) (η : Path b c) (t : unitInterval) :
  (γ.trans η) (XS t)=η t := by
 rw [← (γ.trans η).extend_extends' (XS t)]
 rw [Path.extend_trans_of_half_le γ η (show 1/2 ≤ (XS t).val by
  change 1/2 ≤ (1+t.val)/2
  linarith [t.property.1])]
 have he : 2*(XS t).val-1=t.val := by change 2*((1+t.val)/2)-1=t.val; ring
 rw [he,η.extend_extends']
theorem QdK (t : unitInterval) : QY 0 1 t=t := by
 apply Subtype.ext
 change (1-t.val)*0+t.val*1=t.val
 ring
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped Topology
def Qba (O : Set P0) (a b : P0) : Prop :=
 Relation.ReflTransGen (fun x y => segment ℝ x y ⊆ O) a b
theorem QhF {O : Set P0} {a b : P0} (ha : a ∈ O) (h : Qba O a b) : b ∈ O := by
 induction h with
 | refl => exact ha
 | @tail b c hab hbc ih => exact hbc (right_mem_segment ℝ b c)
theorem Qhm (O : Set P0) (hO : IsOpen O) (a : P0) (ha : a ∈ O) :
  IsOpen {b | Qba O a b} := by
 apply Metric.isOpen_iff.mpr
 intro b hb
 obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds (QhF ha hb))
 refine ⟨ε,hε,?_⟩
 intro c hc
 apply Relation.ReflTransGen.tail hb
 exact ((convex_ball b ε).segment_subset (Metric.mem_ball_self hε) hc).trans hball
theorem QgA (O : Set P0) (hO : IsOpen O) (a : P0) :
  IsOpen (O \ {b | Qba O a b}) := by
 apply Metric.isOpen_iff.mpr
 intro b hb
 obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hb.1)
 refine ⟨ε,hε,?_⟩
 intro c hc
 refine ⟨hball hc,?_⟩
 intro hreach
 apply hb.2
 apply Relation.ReflTransGen.tail hreach
 exact ((convex_ball b ε).segment_subset hc (Metric.mem_ball_self hε)).trans hball
theorem Qg6 {a b : P0} (γ : Path a b) (O : Set P0)
  (hO : IsOpen O) (hγ : ∀ t, γ t ∈ O) : Qba O a b := by
 have ha : a ∈ O := by simpa using hγ 0
 let A : Set unitInterval := {t | Qba O a (γ t)}
 have hopen : IsOpen A := (Qhm O hO a ha).preimage γ.continuous
 have hcomp : IsOpen Aᶜ := by
  have heq : Aᶜ = γ ⁻¹' (O \ {x | Qba O a x}) := by
   ext t
   simp only [A,Set.mem_compl_iff,Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_sdiff,hγ t,true_and]
  rw [heq]
  exact (QgA O hO a).preimage γ.continuous
 have hall : A=Set.univ := (show IsClopen A from ⟨by simpa using hcomp.isClosed_compl,hopen⟩).eq_univ ⟨0,by
  change Qba O a (γ 0)
  rw [γ.source]
  exact Relation.ReflTransGen.refl⟩
 have hb : (1 : unitInterval) ∈ A := by rw [hall]; trivial
 change Qba O a (γ 1) at hb
 rwa [γ.target] at hb
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
def Xj (v : ℕ → P0) : (n : ℕ) → Path (v 0) (v n)
 | 0 => Path.refl (v 0)
 | 1 => Path.segment (v 0) (v 1)
 | n+2 => (Xj v (n+1)).trans (Path.segment (v (n+1)) (v (n+2)))
structure Qr (O : Set P0) (a b : P0) where
 pieces : ℕ
 vertices : ℕ → P0
 first : vertices 0=a
 last : vertices pieces=b
 Qap : a ∈ O
 inside : ∀ i, i < pieces → segment ℝ (vertices i) (vertices (i+1)) ⊆ O
namespace Qr
variable {O : Set P0} {a b : P0}
def point (O : Set P0) (a : P0) (ha : a ∈ O) : Qr O a a where
 pieces := 0
 vertices := fun _ => a
 first := rfl
 last := rfl
 Qap := ha
 inside := by intro i hi; omega
def append (P : Qr O a b) (c : P0) (h : segment ℝ b c ⊆ O) : Qr O a c where
 pieces := P.pieces+1
 vertices := fun i => if i ≤ P.pieces then P.vertices i else c
 first := by simp [P.first]
 last := by simp
 Qap := P.Qap
 inside := by
  intro i hi
  by_cases hin : i < P.pieces
  ·simpa only [if_pos (show i ≤ P.pieces by omega),if_pos (show i+1 ≤ P.pieces by omega)] using P.inside i hin
  ·have he : i=P.pieces := by omega
   subst i
   simpa [P.last] using h
def path (P : Qr O a b) : Path a b :=
 (Xj P.vertices P.pieces).cast P.first.symm P.last.symm
end Qr
theorem Qeu {O : Set P0} {a b : P0}
  (ha : a ∈ O) (h : Qba O a b) : Nonempty (Qr O a b) := by
 induction h with
 | refl => exact ⟨Qr.point O a ha⟩
 | @tail b c hab hbc ih =>
  obtain ⟨P⟩ := ih
  exact ⟨P.append c hbc⟩
theorem QeU {a b : P0} (γ : Path a b) (O : Set P0)
  (hO : IsOpen O) (hγ : ∀ t, γ t ∈ O) : Nonempty (Qr O a b) := by
 exact Qeu (by simpa using hγ 0) (Qg6 γ O hO hγ)
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
def Xc {a b : P0} (γ : Path a b) : Prop :=
 ∃ S : Finset (unitInterval × unitInterval),
  (∀ ab ∈ S, ab.1 < ab.2) ∧
  (∀ t : unitInterval, ∃ ab ∈ S, ab.1 ≤ t ∧ t ≤ ab.2) ∧
  (∀ ab ∈ S, ∀ t : unitInterval,
   γ (QY ab.1 ab.2 t)=Qo (γ ab.1) (γ ab.2) t.val)
theorem Qf9 (a : P0) : Xc (Path.refl a) := by
 classical
 refine ⟨{(0,1)},?_,?_,?_⟩
 ·intro ab hab
  have he : ab=(0,1) := Finset.mem_singleton.mp hab
  subst ab
  norm_num
 ·intro t
  exact ⟨(0,1),Finset.mem_singleton_self _,t.property.1,t.property.2⟩
 ·intro ab hab t
  change a=Qo a a t.val
  simp [Qo,← add_smul]
theorem WQ (a b : P0) : Xc (Path.segment a b) := by
 classical
 refine ⟨{(0,1)},?_,?_,?_⟩
 ·intro ab hab
  have he : ab=(0,1) := Finset.mem_singleton.mp hab
  subst ab
  norm_num
 ·intro t
  exact ⟨(0,1),Finset.mem_singleton_self _,t.property.1,t.property.2⟩
 ·intro ab hab t
  have he : ab=(0,1) := Finset.mem_singleton.mp hab
  subst ab
  simp only [QdK,Path.source,Path.target]
  simp only [Path.segment_apply,AffineMap.lineMap_apply_module,Qo]
theorem Xc.trans {a b c : P0} {γ : Path a b} {η : Path b c}
  (hγ : Xc γ) (hη : Xc η) : Xc (γ.trans η) := by
 classical
 obtain ⟨S,hSlt,hScov,hSaff⟩ := hγ
 obtain ⟨T,hTlt,hTcov,hTaff⟩ := hη
 let L : unitInterval × unitInterval → unitInterval × unitInterval := fun ab => (Ze ab.1,Ze ab.2)
 let R : unitInterval × unitInterval → unitInterval × unitInterval := fun ab => (XS ab.1,XS ab.2)
 refine ⟨S.image L ∪ T.image R,?_,?_,?_⟩
 ·intro ab hab
  rcases Finset.mem_union.mp hab with hab | hab
  ·obtain ⟨cd,hcd,rfl⟩ := Finset.mem_image.mp hab
   exact Ww (hSlt cd hcd)
  ·obtain ⟨cd,hcd,rfl⟩ := Finset.mem_image.mp hab
   exact Wi (hTlt cd hcd)
 ·intro t
  by_cases ht : t.val ≤ 1/2
  ·let u : unitInterval := ⟨2*t.val,by constructor <;> linarith [t.property.1]⟩
   obtain ⟨ab,hab,ha,hb⟩ := hScov u
   have hu : Ze u=t := by apply Subtype.ext; change (2*t.val)/2=t.val; ring
   refine ⟨L ab,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ab,hab,rfl⟩),?_,?_⟩
   ·change Ze ab.1 ≤ t
    rw [← hu]
    exact Ww.monotone ha
   ·change t ≤ Ze ab.2
    rw [← hu]
    exact Ww.monotone hb
  ·let u : unitInterval := ⟨2*t.val-1,by constructor <;> linarith [t.property.2]⟩
   obtain ⟨ab,hab,ha,hb⟩ := hTcov u
   have hu : XS u=t := by apply Subtype.ext; change (1+(2*t.val-1))/2=t.val; ring
   refine ⟨R ab,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ab,hab,rfl⟩),?_,?_⟩
   ·change XS ab.1 ≤ t
    rw [← hu]
    exact Wi.monotone ha
   ·change t ≤ XS ab.2
    rw [← hu]
    exact Wi.monotone hb
 ·intro ab hab t
  rcases Finset.mem_union.mp hab with hab | hab
  ·obtain ⟨cd,hcd,rfl⟩ := Finset.mem_image.mp hab
   change (γ.trans η) (QY (Ze cd.1) (Ze cd.2) t)=_
   rw [Qe4,Wz]
   exact (hSaff cd hcd t).trans (by simp only [L,Wz])
  ·obtain ⟨cd,hcd,rfl⟩ := Finset.mem_image.mp hab
   change (γ.trans η) (QY (XS cd.1) (XS cd.2) t)=_
   rw [QeO,Wj]
   exact (hTaff cd hcd t).trans (by simp only [R,Wj])
theorem Xc.cast {a b c d : P0} {γ : Path a b}
  (hγ : Xc γ) (ha : c=a) (hb : d=b) : Xc (γ.cast ha hb) := hγ
theorem Qby (v : ℕ → P0) :
  (k : ℕ) → Xc (Xj v k)
 | 0 => Qf9 _
 | 1 => WQ _ _
 | k+2 => (Qby v (k+1)).trans (WQ _ _)
theorem Qr.Qg7 {O : Set P0} {a b : P0}
  (P : Qr O a b) : Xc P.path :=
 (Qby P.vertices P.pieces).cast P.first.symm P.last.symm
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem QfI (a b u v t : unitInterval) :
  QY (QY a b u) (QY a b v) t=
   QY a b (QY u v t) := by
 apply Subtype.ext
 dsimp [QY]
 ring
theorem Qgl (a b : P0) (u v t : ℝ) :
  Qo (Qo a b u) (Qo a b v) t=
   Qo a b ((1-t)*u+t*v) := by
 ext <;> dsimp [Qo] <;> ring
theorem Qc0 {a b : P0} (γ : Path a b) (l r : unitInterval) (hlr : l < r)
  (haff : ∀ t : unitInterval, γ (QY l r t)=Qo (γ l) (γ r) t.val)
  (u v : unitInterval) (hu : l ≤ u ∧ u ≤ r) (hv : l ≤ v ∧ v ≤ r) (t : unitInterval) :
  γ (QY u v t)=Qo (γ u) (γ v) t.val := by
 obtain ⟨u',rfl⟩ := WI l r hlr u hu
 obtain ⟨v',rfl⟩ := WI l r hlr v hv
 rw [QfI,haff,haff,haff,Qgl]
 rfl
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
structure Qc (m n : ℕ) extends X0 m n where
 crossings_finite : (C0 toX0).Finite
 no_triples : ∀ e f g, e ≠ f → e ≠ g → f ≠ g →
  E0 toX0 e ∩ E0 toX0 f ∩
   E0 toX0 g = ∅
abbrev Y0.toQc {m n : ℕ} (D : Y0 m n) :
  Qc m n where
 toX0 := D.toX0
 crossings_finite := D.crossings_finite
 no_triples := D.no_triples
instance QdD {m n : ℕ} :
  CoeOut (Y0 m n) (Qc m n) :=
 ⟨Y0.toQc⟩
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped BigOperators Classical
variable {m n : ℕ}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ}
def Xr (D : Qc m n) : Set P0 :=
 Set.range D.vertex ∪ C0 D.toX0
theorem QaN (D : Qc m n) (x : P0)
  (hx : x ∈ C0 D.toX0) (v : QN m n) : x ≠ D.vertex v := by
 obtain ⟨e,f,hef,⟨t,ht,he⟩,hf⟩ := hx
 intro hh
 exact D.interior_avoids_vertices e t ht v (he.trans hh)
theorem QbJ (D : Qc m n) (e : QS m n) :
  (0 : unitInterval) ∈ (D.edge e) ⁻¹' Xr D := by
 exact Or.inl ⟨.inl e.1,(D.edge e).source.symm⟩
theorem QbY (D : Qc m n) (e : QS m n) :
  (1 : unitInterval) ∈ (D.edge e) ⁻¹' Xr D := by
 exact Or.inl ⟨.inr e.2,(D.edge e).target.symm⟩
theorem WR (D : Qc m n) (e : QS m n)
  (t : unitInterval) (ht : D.edge e t ∉ Xr D) : t ∈ Set.Ioo (0 : unitInterval) 1 := by
 have ht0 : t ≠ 0 := by
  intro he
  subst t
  exact ht (QbJ D e)
 have ht1 : t ≠ 1 := by
  intro he
  subst t
  exact ht (QbY D e)
 exact ⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm ht0),
  lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht1⟩
theorem Qa8 (D : Qc m n)
  (e f : QS m n) (s t : unitInterval)
  (he : D.edge e s=D.edge f t) (hs : D.edge e s ∉ Xr D) : e=f := by
 by_contra hef
 have hsi := WR D e s hs
 have hti := WR D f t (he ▸ hs)
 exact hs (Or.inr ⟨e,f,hef,⟨s,hsi,rfl⟩,⟨t,hti,he.symm⟩⟩)
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem WZ (S : Finset unitInterval)
  (h0 : (0 : unitInterval) ∈ S) (h1 : (1 : unitInterval) ∈ S) :
  ∃ k : ℕ, 0 < k ∧ ∃ t : Fin (k+1) → unitInterval,
   StrictMono t ∧ t 0=0 ∧ t (Fin.last k)=1 ∧ Set.range t=(S : Set unitInterval) := by
 have hc : 1 < S.card := Finset.one_lt_card.mpr ⟨0,h0,1,h1,zero_ne_one⟩
 let k := S.card-1
 have hk : 0 < k := by dsimp [k]; omega
 have hcard : S.card=k+1 := by dsimp [k]; omega
 let e := S.orderEmbOfFin hcard
 have hrange : Set.range e=(S : Set unitInterval) := Finset.range_orderEmbOfFin S hcard
 obtain ⟨i,hi⟩ : ∃ i, e i=0 := by
  have hm : (0 : unitInterval) ∈ Set.range e := hrange.symm ▸ h0
  exact hm
 obtain ⟨j,hj⟩ : ∃ j, e j=1 := by
  have hm : (1 : unitInterval) ∈ Set.range e := hrange.symm ▸ h1
  exact hm
 have he0 : e 0=0 := by
  apply le_antisymm
  ·exact (e.monotone (Fin.zero_le i)).trans_eq hi
  ·exact (e 0).property.1
 have he1 : e (Fin.last k)=1 := by
  apply le_antisymm
  ·exact (e (Fin.last k)).property.2
  ·exact hj.symm.trans_le (e.monotone (Fin.le_last j))
 exact ⟨k,hk,e,e.strictMono,he0,he1,hrange⟩
end Y
end
end Qt
end
section
namespace Qt
namespace Y
theorem QhS (r : ℝ) (u v : P0) : Xf (r • u) v = r*Xf u v := by
 dsimp [Xf]
 ring
theorem QgK (r : ℝ) (u v : P0) : Xf u (r • v) = r*Xf u v := by
 dsimp [Xf]
 ring
@[simp] theorem Qin (u : P0) : Xf u u = 0 := by
 dsimp [Xf]
 ring
@[simp] theorem Qiw (u : P0) : Xf 0 u = 0 := by simp [Xf]
@[simp] theorem Qiu (u : P0) : Xf u 0 = 0 := by simp [Xf]
end Y
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
def QfW (v : P0) : P0 := (-v.2,v.1)
def Qg (v : P0) : ℝ := v.1^2+v.2^2
theorem Qd7 (v : P0) (hv : v ≠ 0) : 0 < Qg v := by
 have hx := sq_nonneg v.1
 have hy := sq_nonneg v.2
 have hnon : 0 ≤ Qg v := by dsimp [Qg]; linarith
 rcases eq_or_lt_of_le hnon with hzero | hpos
 ·have h₁ : v.1=0 := by dsimp [Qg] at hzero; nlinarith
  have h₂ : v.2=0 := by dsimp [Qg] at hzero; nlinarith
  exact False.elim (hv (Prod.ext h₁ h₂))
 ·exact hpos
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped Topology
def Qc1 (u v : P0) : ℝ := u.1*v.1+u.2*v.2
theorem QfJ (u v : P0) :
  Qg u • v = Qc1 u v • u+Xf u v • QfW u := by
 apply Prod.ext <;> dsimp [Qg,Qc1,Xf,QfW] <;> ring
theorem QaK (u v : P0) (hu : u ≠ 0) (h : Xf u v=0) :
  v = (Qc1 u v/Qg u) • u := by
 have hs := ne_of_gt (Qd7 u hu)
 have hh := QfJ u v
 rw [h,zero_smul,add_zero] at hh
 calc
  v = (Qg u)⁻¹ • (Qg u • v) := by rw [smul_smul,inv_mul_cancel₀ hs,one_smul]
  _ = (Qg u)⁻¹ • (Qc1 u v • u) := by rw [hh]
  _ = _ := by rw [smul_smul,div_eq_mul_inv,mul_comm]
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
structure Qk {a b : P0} (γ : Path a b) where
 pieces : ℕ
 knot : Fin (pieces+1) → unitInterval
 increasing : StrictMono knot
 first : knot 0=0
 last : knot (Fin.last pieces)=1
 affine : ∀ i : Fin pieces, ∀ t : unitInterval,
  γ (QY (knot i.castSucc) (knot i.succ) t) =
   Qo (γ (knot i.castSucc)) (γ (knot i.succ)) t.val
namespace Qk
variable {a b : P0} {γ : Path a b}
def vertices (P : Qk γ) (i : ℕ) : P0 :=
 γ (P.knot ⟨min i P.pieces,Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
theorem ZW (P : Qk γ) (i : Fin (P.pieces+1)) :
  P.vertices i.val=γ (P.knot i) := by
 unfold vertices
 congr 2
 apply Fin.ext
 exact Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)
theorem QgW (P : Qk γ) : P.vertices 0=a := by
 have he := P.ZW (0 : Fin (P.pieces+1))
 rw [P.first] at he
 simpa using he.trans γ.source
theorem Qhi (P : Qk γ) : P.vertices P.pieces=b := by
 have he := P.ZW (Fin.last P.pieces)
 rw [P.last] at he
 simpa using he.trans γ.target
end Qk
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem Zp {k : ℕ} (t : Fin (k+1) → unitInterval)
  (ht : StrictMono t) (i : Fin k) (j : Fin (k+1)) :
  ¬ (t i.castSucc < t j ∧ t j < t i.succ) := by
 intro h
 have hlo : i.castSucc < j := by
  by_contra hn
  exact h.1.not_ge (ht.monotone (le_of_not_gt hn))
 have hhi : j < i.succ := by
  by_contra hn
  exact h.2.not_ge (ht.monotone (le_of_not_gt hn))
 change i.val < j.val at hlo
 change j.val < i.val+1 at hhi
 omega
theorem Xc.Qef {a b : P0} {γ : Path a b}
  (hγ : Xc γ) : Nonempty (Qk γ) := by
 classical
 obtain ⟨S,hSlt,hScov,hSaff⟩ := hγ
 let T : Finset unitInterval := insert 0 (insert 1 (S.image Prod.fst ∪ S.image Prod.snd))
 obtain ⟨k,hk,t,ht,h0,h1,hR⟩ := WZ T (by simp [T]) (by simp [T])
 have hleft (ab : unitInterval × unitInterval) (hab : ab ∈ S) : ab.1 ∈ Set.range t := by
  rw [hR]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
   (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ab,hab,rfl⟩)))
 have hright (ab : unitInterval × unitInterval) (hab : ab ∈ S) : ab.2 ∈ Set.range t := by
  rw [hR]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
   (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ab,hab,rfl⟩)))
 refine ⟨{pieces:=k,knot:=t,increasing:=ht,first:=h0,last:=h1,affine:=?_}⟩
 intro i u
 let mid : unitInterval := ⟨1/2,by norm_num⟩
 let z := QY (t i.castSucc) (t i.succ) mid
 have hz : t i.castSucc < z ∧ z < t i.succ :=
  ZQ _ _ mid (ht (by change i.val < i.val+1; omega)) (by
   constructor <;> change (_ : ℝ) < _ <;> norm_num [mid])
 obtain ⟨ab,hab,ha,hb⟩ := hScov z
 have hlo : ab.1 ≤ t i.castSucc := by
  by_contra hn
  obtain ⟨j,hj⟩ := hleft ab hab
  exact Zp t ht i j
   ⟨by rw [hj]; exact lt_of_not_ge hn,by rw [hj]; exact ha.trans_lt hz.2⟩
 have hhi : t i.succ ≤ ab.2 := by
  by_contra hn
  obtain ⟨j,hj⟩ := hright ab hab
  exact Zp t ht i j
   ⟨by rw [hj]; exact hz.1.trans_le hb,by rw [hj]; exact lt_of_not_ge hn⟩
 have hle : t i.castSucc ≤ t i.succ := ht.monotone (by change i.val ≤ i.val+1; omega)
 exact Qc0 γ ab.1 ab.2 (hSlt ab hab) (hSaff ab hab)
  (t i.castSucc) (t i.succ) ⟨hlo,hle.trans hhi⟩ ⟨hlo.trans hle,hhi⟩ u
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem QcE (v : ℕ → P0) (O : Set P0) (h0 : v 0 ∈ O) :
  (n : ℕ) → (∀ i, i < n → segment ℝ (v i) (v (i+1)) ⊆ O) →
   Set.range (Xj v n) ⊆ O
 | 0, _ => by rintro x ⟨t,rfl⟩; exact h0
 | 1, h => by
  rw [Xj,Path.range_segment]
  exact h 0 (by omega)
 | n+2, h => by
  rw [Xj,Path.trans_range,Set.union_subset_iff]
  refine ⟨QcE v O h0 (n+1) (fun i hi => h i (by omega)),?_⟩
  rw [Path.range_segment]
  exact h (n+1) (by omega)
namespace Qr
variable {O : Set P0} {a b : P0}
theorem QbU (P : Qr O a b) : Set.range P.path ⊆ O := by
 change Set.range (Xj P.vertices P.pieces) ⊆ O
 exact QcE P.vertices O (by rw [P.first]; exact P.Qap) P.pieces P.inside
end Qr
theorem QcF {O : Set P0} {a b : P0}
  (h : Nonempty (Qr O a b)) :
  ∃ P : Qr O a b, ∀ Q : Qr O a b, P.pieces ≤ Q.pieces := by
 classical
 obtain ⟨P⟩ := h
 have hex : ∃ n : ℕ, ∃ Q : Qr O a b, Q.pieces=n := ⟨P.pieces,P,rfl⟩
 obtain ⟨Q,hQ⟩ := Nat.find_spec hex
 refine ⟨Q,?_⟩
 intro R
 rw [hQ]
 exact Nat.find_min' hex ⟨R,rfl⟩
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped BigOperators
def Qbq (v w : ℕ → P0) (n : ℕ) (i : ℕ) : P0 :=
 if i<n then v i else w (i-n)
theorem Qdp (v w : ℕ → P0) (n : ℕ) (h : v n=w 0)
  (i : ℕ) (hi : i≤n) : Qbq v w n i=v i := by
 unfold Qbq
 by_cases hin : i<n
 ·rw [if_pos hin]
 ·have he : i=n := by omega
  subst i
  simp [h]
theorem Qc2 (v w : ℕ → P0) (n j : ℕ) :
  Qbq v w n (n+j)=w j := by
 simp [Qbq,show ¬ n+j<n by omega]
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qr
variable {O : Set P0} {a b c : P0}
theorem vertex_mem (P : Qr O a b) (i : ℕ) (hi : i ≤ P.pieces) : P.vertices i ∈ O := by
 by_cases h0 : i=0
 ·subst i
  rw [P.first]
  exact P.Qap
 ·have hp : 0 < i := by omega
  have hh := P.inside (i-1) (by omega) (right_mem_segment ℝ (P.vertices (i-1)) (P.vertices (i-1+1)))
  simpa [Nat.sub_add_cancel (show 1 ≤ i by omega)] using hh
def single (O : Set P0) (a b : P0) (ha : a ∈ O) (h : segment ℝ a b ⊆ O) : Qr O a b where
 pieces := 1
 vertices := fun i => if i=0 then a else b
 first := by simp
 last := by simp
 Qap := ha
 inside := by
  intro i hi
  have he : i = 0 := by omega
  subst i
  simpa using h
def take (P : Qr O a b) (k : ℕ) (hk : k ≤ P.pieces) : Qr O a (P.vertices k) where
 pieces := k
 vertices := P.vertices
 first := P.first
 last := rfl
 Qap := P.Qap
 inside := fun i hi => P.inside i (by omega)
def drop (P : Qr O a b) (k : ℕ) (hk : k ≤ P.pieces) : Qr O (P.vertices k) b where
 pieces := P.pieces-k
 vertices := fun i => P.vertices (k+i)
 first := by simp
 last := by simpa [Nat.add_sub_of_le hk] using P.last
 Qap := P.vertex_mem k hk
 inside := by
  intro i hi
  simpa [Nat.add_assoc] using P.inside (k+i) (by omega)
def join (P : Qr O a b) (Q : Qr O b c) : Qr O a c where
 pieces := P.pieces+Q.pieces
 vertices := Qbq P.vertices Q.vertices P.pieces
 first := (Qdp _ _ _ (P.last.trans Q.first.symm) 0 (Nat.zero_le _)).trans P.first
 last := (Qc2 _ _ P.pieces Q.pieces).trans Q.last
 Qap := P.Qap
 inside := by
  intro i hi
  have hglue : P.vertices P.pieces=Q.vertices 0 := P.last.trans Q.first.symm
  by_cases hin : i < P.pieces
  ·rw [Qdp _ _ _ hglue i (by omega),Qdp _ _ _ hglue (i+1) (by omega)]
   exact P.inside i hin
  ·have hbase : i=P.pieces+(i-P.pieces) := by omega
   have hnext : i+1=P.pieces+((i-P.pieces)+1) := by omega
   have h₀ : Qbq P.vertices Q.vertices P.pieces i = Q.vertices (i-P.pieces) := by
    conv_lhs => rw [hbase]
    exact Qc2 _ _ _ _
   have h₁ : Qbq P.vertices Q.vertices P.pieces (i+1) = Q.vertices ((i-P.pieces)+1) := by
    rw [hnext, Qc2]
   rw [h₀,h₁]
   exact Q.inside (i-P.pieces) (by omega)
@[simp] theorem Qiz (ha : a ∈ O) (h : segment ℝ a b ⊆ O) : (single O a b ha h).pieces=1 := rfl
@[simp] theorem Qia (P : Qr O a b) (k : ℕ) (hk : k ≤ P.pieces) : (P.take k hk).pieces=k := rfl
@[simp] theorem Qib (P : Qr O a b) (k : ℕ) (hk : k ≤ P.pieces) : (P.drop k hk).pieces=P.pieces-k := rfl
@[simp] theorem Qic (P : Qr O a b) (Q : Qr O b c) : (P.join Q).pieces=P.pieces+Q.pieces := rfl
end Y.Qr
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qr
variable {O : Set P0} {a b : P0}
def Qh3 (P : Qr O a b) {a' b' : P0}
  (ha : a'=a) (hb : b'=b) : Qr O a' b' where
 pieces := P.pieces
 vertices := P.vertices
 first := P.first.trans ha.symm
 last := P.last.trans hb.symm
 Qap := ha.symm ▸ P.Qap
 inside := P.inside
theorem Qcy (P : Qr O a b)
  (hmin : ∀ Q : Qr O a b, P.pieces ≤ Q.pieces)
  (i j : ℕ) (hij : i ≤ j) (hj : j ≤ P.pieces)
  (Q : Qr O (P.vertices i) (P.vertices j)) : j-i ≤ Q.pieces := by
 have hh := hmin (((P.take i (by omega)).join Q).join (P.drop j hj))
 simp only [Qic,Qia,Qib] at hh
 omega
theorem Qdq (P : Qr O a b)
  (hmin : ∀ Q : Qr O a b, P.pieces ≤ Q.pieces)
  (i j : ℕ) (hij : i < j) (hj : j ≤ P.pieces) : P.vertices i ≠ P.vertices j := by
 intro he
 let Q := (point O (P.vertices i) (P.vertex_mem i (by omega))).Qh3 rfl he.symm
 have hh := P.Qcy hmin i j (by omega) hj Q
 change j-i ≤ 0 at hh
 omega
theorem Qfv (P : Qr O a b)
  (hmin : ∀ Q : Qr O a b, P.pieces ≤ Q.pieces)
  (i j : ℕ) (hij : i+1 < j) (hj : j < P.pieces) :
  Disjoint (segment ℝ (P.vertices i) (P.vertices (i+1)))
   (segment ℝ (P.vertices j) (P.vertices (j+1))) := by
 apply Set.disjoint_left.mpr
 intro x hxi hxj
 have hleft : segment ℝ (P.vertices i) x ⊆ O :=
  ((convex_segment (𝕜 := ℝ) _ _).segment_subset (left_mem_segment ℝ _ _) hxi).trans
   (P.inside i (by omega))
 have hright : segment ℝ x (P.vertices (j+1)) ⊆ O :=
  ((convex_segment (𝕜 := ℝ) _ _).segment_subset hxj (right_mem_segment ℝ _ _)).trans
   (P.inside j hj)
 let Q := (single O (P.vertices i) x (P.vertex_mem i (by omega)) hleft).join
  (single O x (P.vertices (j+1)) (P.inside i (by omega) hxi) hright)
 have hh := P.Qcy hmin i (j+1) (by omega) (by omega) Q
 change j+1-i ≤ 1+1 at hh
 omega
theorem QfK (P : Qr O a b)
  (hmin : ∀ Q : Qr O a b, P.pieces ≤ Q.pieces)
  (i : ℕ) (hi : i+2 ≤ P.pieces) :
  ¬ segment ℝ (P.vertices i) (P.vertices (i+2)) ⊆ O := by
 intro h
 have hh := P.Qcy hmin i (i+2) (by omega) hi
  (single O (P.vertices i) (P.vertices (i+2)) (P.vertex_mem i (by omega)) h)
 change i+2-i ≤ 1 at hh
 omega
end Y.Qr
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem Qe5 (a b c : P0) (hac : a ≠ c)
  (h : Xf (b-a) (c-b)=0) :
  segment ℝ a c ⊆ segment ℝ a b ∪ segment ℝ b c := by
 have hd : Xf (c-a) (b-a)=0 := by
  have he : Xf (c-a) (b-a) = -Xf (b-a) (c-b) := by dsimp [Xf]; ring
  rw [he,h,neg_zero]
 have hp := QaK (c-a) (b-a) (sub_ne_zero.mpr (Ne.symm hac)) hd
 have hb : b ∈ Set.range (AffineMap.lineMap a c : ℝ → P0) := by
  refine ⟨Qc1 (c-a) (b-a)/Qg (c-a),?_⟩
  rw [AffineMap.lineMap_apply]
  change (Qc1 (c-a) (b-a)/Qg (c-a)) • (c-a)+a=b
  rw [← hp,sub_add_cancel]
 intro x hx
 rw [← insert_endpoints_openSegment] at hx
 rcases hx with hxa | hxc | hxo
 ·subst x
  exact Or.inl (left_mem_segment ℝ a b)
 ·subst x
  exact Or.inr (right_mem_segment ℝ b c)
 ·rcases openSegment_subset_union a c hb hxo with hxb | hx'
  ·subst x
   exact Or.inl (right_mem_segment ℝ a b)
  ·exact hx'.elim (fun hh => Or.inl (openSegment_subset_segment ℝ a b hh))
    (fun hh => Or.inr (openSegment_subset_segment ℝ b c hh))
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem QdX (a b c : P0)
  (h : Xf (b-a) (c-b) ≠ 0) {x : P0}
  (hx : x ∈ segment ℝ a b) (hy : x ∈ segment ℝ b c) : x=b := by
 rw [← Path.range_segment] at hx hy
 obtain ⟨s,hs⟩ := hx
 obtain ⟨t,ht⟩ := hy
 have hs' : Qo a b s.val=x := by simpa [Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using hs
 have ht' : Qo b c t.val=x := by simpa [Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using ht
 have he := Wm a b b c h s.val t.val 1 0
  (hs'.trans ht'.symm) (by simp)
 rw [he.1,QaW] at hs'
 exact hs'.symm
namespace Qr
variable {O : Set P0} {a b : P0}
theorem QgX (P : Qr O a b)
  (hmin : ∀ Q : Qr O a b, P.pieces ≤ Q.pieces)
  (i : ℕ) (hi : i < P.pieces) : P.vertices (i+1)-P.vertices i ≠ 0 := by
 exact sub_ne_zero.mpr (Ne.symm (P.Qdq hmin i (i+1) (by omega) (by omega)))
theorem Qb4 (P : Qr O a b)
  (hmin : ∀ Q : Qr O a b, P.pieces ≤ Q.pieces)
  (i : ℕ) (hi : i+2 ≤ P.pieces) :
  Xf (P.vertices (i+1)-P.vertices i) (P.vertices (i+2)-P.vertices (i+1)) ≠ 0 := by
 intro he
 apply P.QfK hmin i hi
 exact (Qe5 _ _ _ (P.Qdq hmin i (i+2) (by omega) hi) he).trans
  (Set.union_subset (P.inside i (by omega)) (P.inside (i+1) (by omega)))
theorem Qff (P : Qr O a b)
  (hmin : ∀ Q : Qr O a b, P.pieces ≤ Q.pieces)
  (i : ℕ) (hi : i+2 ≤ P.pieces) {x : P0}
  (hx : x ∈ segment ℝ (P.vertices i) (P.vertices (i+1)))
  (hy : x ∈ segment ℝ (P.vertices (i+1)) (P.vertices (i+2))) : x=P.vertices (i+1) := by
 exact QdX _ _ _ (P.Qb4 hmin i hi) hx hy
end Qr
end Y
end
end Qt
end
section
namespace Qt
namespace Y
theorem Qd1 {X : Type*} [TopologicalSpace X] {a b c : X}
  (γ : Path a b) (η : Path b c) (hγ : Function.Injective γ) (hη : Function.Injective η)
  (hm : ∀ x, x ∈ Set.range γ → x ∈ Set.range η → x=b)
  (s t : unitInterval) (he : γ s=η t) : s=1 ∧ t=0 := by
 have hx : γ s=b := hm _ ⟨s,rfl⟩ ⟨t,he.symm⟩
 exact ⟨hγ (hx.trans γ.target.symm),hη (he.symm.trans (hx.trans η.source.symm))⟩
theorem Qaa {X : Type*} [TopologicalSpace X] {a b c : X}
  (γ : Path a b) (η : Path b c) (hγ : Function.Injective γ) (hη : Function.Injective η)
  (hm : ∀ x, x ∈ Set.range γ → x ∈ Set.range η → x=b) :
  Function.Injective (γ.trans η) := by
 intro s t he
 by_cases hs : (s : ℝ) ≤ 1/2 <;> by_cases ht : (t : ℝ) ≤ 1/2
 ·simp only [Path.trans_apply,dif_pos hs,dif_pos ht] at he
  have hh := congrArg Subtype.val (hγ he)
  apply Subtype.ext
  change 2*(s : ℝ)=2*(t : ℝ) at hh
  linarith
 ·simp only [Path.trans_apply,dif_pos hs,dif_neg ht] at he
  have hh := congrArg Subtype.val (Qd1 γ η hγ hη hm _ _ he).2
  change 2*(t : ℝ)-1=0 at hh
  exfalso
  linarith
 ·simp only [Path.trans_apply,dif_neg hs,dif_pos ht] at he
  have hh := congrArg Subtype.val (Qd1 γ η hγ hη hm _ _ he.symm).2
  change 2*(s : ℝ)-1=0 at hh
  exfalso
  linarith
 ·simp only [Path.trans_apply,dif_neg hs,dif_neg ht] at he
  have hh := congrArg Subtype.val (hη he)
  apply Subtype.ext
  change 2*(s : ℝ)-1=2*(t : ℝ)-1 at hh
  linarith
end Y
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem WS (v : ℕ → P0) :
  (n : ℕ) → 0 < n → ∀ x ∈ Set.range (Xj v n),
   ∃ i, i < n ∧ x ∈ segment ℝ (v i) (v (i+1))
 | 0, hn, _, _ => by omega
 | 1, _, x, hx => by
  refine ⟨0,by omega,?_⟩
  simpa only [Xj,Path.range_segment] using hx
 | n+2, _, x, hx => by
  rw [Xj,Path.trans_range] at hx
  rcases hx with hx | hx
  ·obtain ⟨i,hi,hh⟩ := WS v (n+1) (by omega) x hx
   exact ⟨i,by omega,hh⟩
  ·exact ⟨n+1,by omega,by simpa only [Path.range_segment] using hx⟩
theorem QbN (v : ℕ → P0) : (n : ℕ) → 0 < n →
  (∀ i, i < n → v i ≠ v (i+1)) →
  (∀ i j, i < j → j < n → ∀ x,
   x ∈ segment ℝ (v i) (v (i+1)) → x ∈ segment ℝ (v j) (v (j+1)) →
   j=i+1 ∧ x=v j) → Function.Injective (Xj v n)
 | 0, hn, _, _ => by omega
 | 1, _, hn, _ => Path.segment_injective_of_ne (hn 0 (by omega))
 | n+2, _, hn, hm => by
  apply Qaa
  ·exact QbN v (n+1) (by omega)
    (fun i hi => hn i (by omega)) (fun i j hij hj => hm i j hij (by omega))
  ·exact Path.segment_injective_of_ne (hn (n+1) (by omega))
  ·intro x hx hy
   obtain ⟨i,hi,hh⟩ := WS v (n+1) (by omega) x hx
   rw [Path.range_segment] at hy
   exact (hm i (n+1) hi (by omega) x hh hy).2
namespace Qr
variable {O : Set P0} {a b : P0}
theorem Qeg (P : Qr O a b) (hab : a ≠ b)
  (hmin : ∀ Q : Qr O a b, P.pieces ≤ Q.pieces) : Function.Injective P.path := by
 have hp : 0 < P.pieces := by
  by_contra h
  have hz : P.pieces=0 := by omega
  exact hab (P.first.symm.trans (hz ▸ P.last))
 change Function.Injective (Xj P.vertices P.pieces)
 apply QbN P.vertices P.pieces hp
 ·intro i hi
  exact P.Qdq hmin i (i+1) (by omega) (by omega)
 ·intro i j hij hj x hx hy
  by_cases he : j=i+1
  ·subst j
   exact ⟨rfl,P.Qff hmin i (by omega) hx hy⟩
  ·exact False.elim ((Set.disjoint_left.mp (P.Qfv hmin i j (by omega) hj)) hx hy)
end Qr
end Y
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Set
open scoped BigOperators Classical
namespace Qd
theorem Qiv (a b : P0) (t : ℝ) :
  Qo a b t = Y.Qo a b t := rfl
theorem QiF (a b : P0) : Xf a b = Y.Xf a b := rfl
def Qfh {a b : P0} {γ : Path a b}
  (P : Y.Qk γ) : Qk γ where
 pieces := P.pieces
 positive := by
  by_contra hn
  have hp : P.pieces = 0 := by omega
  have hi : (0 : Fin (P.pieces+1)) = Fin.last P.pieces := by
   apply Fin.ext
   exact hp.symm
  have he := P.first.symm.trans ((congrArg P.knot hi).trans P.last)
  exact zero_ne_one he
 knot := P.knot
 increasing := P.increasing
 first := P.first
 last := P.last
 affine := by
  intro i t hlo hhi
  have hlt : P.knot i.castSucc < P.knot i.succ := P.increasing Fin.castSucc_lt_succ
  obtain ⟨u,hu⟩ := Y.WI
   (P.knot i.castSucc) (P.knot i.succ) hlt t ⟨hlo,hhi⟩
  have he := P.affine i u
  rw [hu] at he
  have hp := congrArg Subtype.val hu
  have hd : (P.knot i.succ : ℝ) - P.knot i.castSucc ≠ 0 := sub_ne_zero.mpr (ne_of_gt (show (P.knot i.castSucc : ℝ) < P.knot i.succ from hlt))
  have hquot : ((t : ℝ) - P.knot i.castSucc) /
    ((P.knot i.succ : ℝ) - P.knot i.castSucc) = (u : ℝ) := by
   apply (div_eq_iff hd).mpr
   dsimp [Y.QY] at hp
   nlinarith
  rw [hquot]
  exact he
end Qd
end
end
section
noncomputable section
open Set
open scoped Classical
namespace Qd
end Qd
end
end
section
noncomputable section
open Set Y
open scoped BigOperators
namespace Qb
end Qb
end
end
section
noncomputable section
open Set
namespace Qd
end Qd
end
end
section
noncomputable section
open Set Y
namespace Qd
end Qd
end
end
section
noncomputable section
open Set Y
namespace Qd
end Qd
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open scoped BigOperators Classical
namespace Qd
end Qd
end
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open Polynomial
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def QhT (node : ι → ℝ) : ℝ[X] := ∏ i, (X-C (node i))
def QhG (node : ι → ℝ) (i : ι) : ℝ :=
 (QhT node).derivative.eval (node i)
end Y
end
end Qt
end
section
namespace Qt
section
open scoped BigOperators Classical
noncomputable section
namespace Qd
abbrev Qdw := MvPolynomial (Fin 4) ℝ
def Qga {ι : Type*} [Fintype ι] (node : ι → ℝ) (i : ι) : ℝ :=
 (Y.QhG node i)⁻¹
def Qht (d : ℕ) : Submodule ℝ Qdw :=
 MvPolynomial.degreesLE ℝ (Fin 4) (d • (Finset.univ : Finset (Fin 4)).val)
def Qdd : Qdw →ₗ[ℝ] Qdw :=
 (MvPolynomial.rename (Equiv.swap (0 : Fin 4) 1)).toLinearMap
def QcM : Qdw →ₗ[ℝ] Qdw :=
 (MvPolynomial.rename (Equiv.swap (2 : Fin 4) 3)).toLinearMap
def Qal (s : ℕ) : Submodule ℝ Qdw :=
 Qht (s - 2) ⊓ LinearMap.ker (Qdd - LinearMap.id) ⊓
  LinearMap.ker (QcM - LinearMap.id)
def Qg8 (x u y v : ℝ) : Qdw →ₗ[ℝ] ℝ :=
 (MvPolynomial.aeval ![x, u, y, v]).toLinearMap
def QhY {ι : Type*} (order : LinearOrder ι) (p q : ι) : ℝ :=
 letI := order
 if p < q then 1 / 2 else if q < p then -(1 / 2) else 0
abbrev Qbr (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ
def QgY {n : ℕ} (node : Fin n → ℝ) (J : Qbr n)
  (H : Qdw) : ℝ :=
 ∑ i, ∑ p, ∑ k, ∑ q, J i p k q * Qga node i * Qga node p *
  Qga node k * Qga node q * Qg8 (node i) (node p) (node k) (node q) H
end Qd
end
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open PolynomialModule
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
def Bounded (k : ℕ) (p : PolynomialModule ℝ W) : Prop :=
 ∀ n, k ≤ n → p.coeff n = 0
theorem Qh6 (k : ℕ) : Bounded k (0 : PolynomialModule ℝ W) := by
 intro n hn
 simp
theorem Qid {k : ℕ} {p q : PolynomialModule ℝ W}
  (hp : Bounded k p) (hq : Bounded k q) : Bounded k (p + q) := by
 intro n hn
 simp [hp n hn, hq n hn]
variable {ι : Type*}
def constrained (U : ι → Submodule ℝ W) (node : ι → ℝ) (Z : Submodule ℝ W)
  (k : ℕ) : Submodule ℝ (PolynomialModule ℝ Z) where
 carrier := {p | Bounded k p ∧ ∀ i, Z.subtype (eval (node i) p) ∈ U i}
 zero_mem' := ⟨Qh6 k, by simp⟩
 add_mem' := by
  intro p q hp hq
  refine ⟨Qid hp.1 hq.1, ?_⟩
  intro i
  simpa using (U i).add_mem (hp.2 i) (hq.2 i)
 smul_mem' := by
  intro c p hp
  refine ⟨?_, ?_⟩
  ·intro n hn
   change c • p.coeff n = 0
   rw [hp.1 n hn, smul_zero]
  ·intro i
   simpa using (U i).smul_mem c (hp.2 i)
variable (U : ι → Submodule ℝ W) (node : ι → ℝ) (Z : Submodule ℝ W)
def Qd2 (k : ℕ) : constrained U node Z k →ₗ[ℝ] (Fin k → Z) where
 toFun p n := p.val.coeff n
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
theorem Qeh (k : ℕ) :
  Function.Injective (Qd2 U node Z k) := by
 intro p q he
 apply Subtype.ext
 apply PolynomialModule.ext
 apply Finsupp.ext
 intro n
 by_cases hn : n < k
 ·exact congrFun he ⟨n, hn⟩
 ·rw [p.property.1 n (by omega), q.property.1 n (by omega)]
instance QhR [FiniteDimensional ℝ W] (k : ℕ) :
  FiniteDimensional ℝ (constrained U node Z k) :=
 FiniteDimensional.of_injective (Qd2 U node Z k)
  (Qeh U node Z k)
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open PolynomialModule
open scoped BigOperators
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
variable {ι : Type*}
variable [Fintype ι]
variable (U : ι → Submodule ℝ W) (node : ι → ℝ) (Z : Submodule ℝ W)
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open PolynomialModule
end Y
end
end Qt
end
section
namespace Qt
namespace Y
open Finset
end Y
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open PolynomialModule
open Finset
end Y
end
end Qt
end
section
namespace Qt
section
open scoped BigOperators
noncomputable section
namespace Qd
theorem QgL (d : ℕ) (P : Qdw) :
  P ∈ Qht d ↔ ∀ i, P.degreeOf i ≤ d := by
 change P.degrees ≤ _ ↔ _
 rw [Multiset.le_iff_count]
 simp [← MvPolynomial.degreeOf_def]
theorem Qde (s : ℕ) (P : Qdw) :
  P ∈ Qal s ↔
   (∀ i, P.degreeOf i ≤ s - 2) ∧ Qdd P = P ∧ QcM P = P := by
 simp [Qal, QgL, sub_eq_zero, and_assoc]
end Qd
end
end
section
noncomputable section
open scoped BigOperators
namespace Qd
end Qd
end
end
section
noncomputable section
open scoped BigOperators
namespace Qd
end Qd
end
end
section
noncomputable section
open scoped BigOperators
open Module
namespace Qd
def Qhu : (Fin 2 →₀ ℕ) ≃ ℕ × ℕ where
 toFun m := (m 0, m 1)
 invFun p := Finsupp.equivFunOnFinite.symm ![p.1, p.2]
 left_inv m := by
  ext i
  fin_cases i <;> simp
 right_inv p := by simp
@[simp] theorem Qie (a b : ℕ) : Qhu.symm (a,b) 0 = a := rfl
@[simp] theorem Qig (a b : ℕ) : Qhu.symm (a,b) 1 = b := rfl
end Qd
end
end
section
noncomputable section
open scoped BigOperators
namespace Qd
end Qd
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open MvPolynomial
namespace Qd
end Qd
end
end
section
noncomputable section
open MvPolynomial
namespace Qd
end Qd
end
end
section
noncomputable section
open scoped BigOperators Classical
open Module MvPolynomial
namespace Qd
abbrev Wk (d : ℕ) := Fin 4 → Fin (d + 1)
def Wg {d : ℕ} (t : Wk d) : Fin 4 →₀ ℕ :=
 Finsupp.equivFunOnFinite.symm (fun i => (t i).val)
@[simp] lemma Qil {d : ℕ} (t : Wk d) (i : Fin 4) :
  Wg t i = (t i).val := rfl
def QhH (d : ℕ) :
  {m : Fin 4 →₀ ℕ // ∀ i, m i ≤ d} ≃ Wk d where
 toFun m i := ⟨m.val i, Nat.lt_succ_of_le (m.property i)⟩
 invFun t := ⟨Wg t, fun i => Nat.le_of_lt_succ (t i).isLt⟩
 left_inv m := by apply Subtype.ext; ext i; rfl
 right_inv t := rfl
lemma QgP (d : ℕ) :
  Qht d = MvPolynomial.restrictSupport ℝ {m | ∀ i, m i ≤ d} := by
 ext P
 rw [QgL, MvPolynomial.mem_restrictSupport_iff]
 simp only [degreeOf_le_iff, Set.subset_def, Finset.mem_coe, Set.mem_ofPred_eq]
 exact ⟨fun h m hm i => h i m hm, fun h i m hm => h m hm i⟩
def Qg9 (d : ℕ) : Basis (Wk d) ℝ (Qht d) :=
 ((MvPolynomial.basisRestrictSupport ℝ _).reindex (QhH d)).map
  (LinearEquiv.ofEq _ _ (QgP d).symm)
@[simp] lemma QiA (d : ℕ) (P : Qht d) (t : Wk d) :
  (Qg9 d).repr P t = P.val.coeff (Wg t) := by
 rfl
end Qd
end
end
section
noncomputable section
namespace Qd
@[simp] lemma Qip (P Q : Qdw) :
  Qdd (P * Q) = Qdd P * Qdd Q := by
 exact map_mul (MvPolynomial.rename (Equiv.swap (0 : Fin 4) 1)) P Q
@[simp] lemma Qio (P Q : Qdw) :
  QcM (P * Q) = QcM P * QcM Q := by
 exact map_mul (MvPolynomial.rename (Equiv.swap (2 : Fin 4) 3)) P Q
end Qd
end
end
section
noncomputable section
open MvPolynomial
namespace Qd
end Qd
end
end
section
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
namespace Qd
end Qd
end
end
section
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
namespace Qd
theorem QfL {d : ℕ} (e : Equiv.Perm (Fin 4)) (P : Qdw)
  (t : Wk d) :
  (rename e P).coeff (Wg t) =
   P.coeff (Wg (fun i => t (e i))) := by
 have he : (Wg (fun i => t (e i))).mapDomain e = Wg t := by
  ext i
  simp [Finsupp.mapDomain_equiv_apply]
 rw [← he, coeff_rename_mapDomain e e.injective]
theorem Qii {α : Type*} (t : Fin 4 → α) : ![t 0, t 1, t 2, t 3] = t := by
 funext i
 fin_cases i <;> simp
abbrev Qcf (d : ℕ) := Sym2 (Fin (d + 1)) × Sym2 (Fin (d + 1))
def Qgb {d : ℕ} (t : Wk d) : Qcf d :=
 (s(t 0, t 1), s(t 2, t 3))
theorem QgZ {s : ℕ} (P : Qal s)
  (a b c d : Fin (s - 2 + 1)) :
  P.val.coeff (Wg ![a, b, c, d]) = P.val.coeff (Wg ![b, a, c, d]) := by
 have he : (fun i => (![a, b, c, d] : Wk (s - 2))
   (Equiv.swap (0 : Fin 4) 1 i)) = ![b, a, c, d] := by
  funext i
  fin_cases i <;> simp [Equiv.swap_apply_def]
 have hp := ((Qde s P.val).mp P.property).2.1
 change rename (Equiv.swap (0 : Fin 4) 1) P.val = P.val at hp
 have hc := QfL (Equiv.swap (0 : Fin 4) 1) P.val ![a, b, c, d]
 rwa [he, hp] at hc
theorem QgQ {s : ℕ} (P : Qal s)
  (a b c d : Fin (s - 2 + 1)) :
  P.val.coeff (Wg ![a, b, c, d]) = P.val.coeff (Wg ![a, b, d, c]) := by
 have he : (fun i => (![a, b, c, d] : Wk (s - 2))
   (Equiv.swap (2 : Fin 4) 3 i)) = ![a, b, d, c] := by
  funext i
  fin_cases i <;> simp [Equiv.swap_apply_def]
 have hp := ((Qde s P.val).mp P.property).2.2
 change rename (Equiv.swap (2 : Fin 4) 3) P.val = P.val at hp
 have hc := QfL (Equiv.swap (2 : Fin 4) 3) P.val ![a, b, c, d]
 rwa [he, hp] at hc
def QeP {s : ℕ} (P : Qal s) :
  Qcf (s - 2) → ℝ := fun q =>
 Sym2.lift₂ ⟨(fun a b c d => P.val.coeff (Wg ![a, b, c, d])),
  fun a b c d => ⟨QgZ P a b c d, QgQ P a b c d⟩⟩ q.1 q.2
@[simp] theorem QhZ {s : ℕ} (P : Qal s)
  (t : Wk (s - 2)) :
  QeP P (Qgb t) = P.val.coeff (Wg t) := by
 simp [QeP, Qgb, Qii]
def Qij (d : ℕ) (f : Qcf d → ℝ) : Qht d :=
 (Qg9 d).equivFun.symm (fun t => f (Qgb t))
@[simp] theorem Qis (d : ℕ) (f : Qcf d → ℝ)
  (t : Wk d) :
  (Qij d f).val.coeff (Wg t) = f (Qgb t) := by
 change (Qg9 d).equivFun ((Qg9 d).equivFun.symm _) t = _
 rw [LinearEquiv.apply_symm_apply]
end Qd
end
end
section
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
namespace Qd
end Qd
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
namespace Qd
end Qd
end
end
section
noncomputable section
namespace Qd
@[simp] lemma QiB (x u y v : ℝ) (P Q : Qdw) :
  Qg8 x u y v (P * Q) = Qg8 x u y v P * Qg8 x u y v Q :=
 map_mul (MvPolynomial.aeval ![x, u, y, v]) P Q
end Qd
end
end
section
noncomputable section
namespace Qd
end Qd
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
namespace Qd
end Qd
end
end
section
noncomputable section
open scoped BigOperators Classical
namespace Qd
end Qd
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
namespace Qd
end Qd
end
end
section
noncomputable section
open PolynomialModule
open Y
namespace Qd
end Qd
end
end
section
noncomputable section
namespace Qd
end Qd
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open scoped Classical
namespace Qd
end Qd
end
end
section
noncomputable section
open PolynomialModule Y
namespace Qd
end Qd
end
end
section
noncomputable section
open PolynomialModule Y MvPolynomial
namespace Qd
end Qd
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open scoped BigOperators
namespace Qd
end Qd
end
end
section
noncomputable section
open scoped BigOperators
namespace Qd
end Qd
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open scoped BigOperators
namespace Qd
end Qd
end
end
section
noncomputable section
namespace Qd
end Qd
end
end
section
noncomputable section
open scoped BigOperators
namespace Qd
end Qd
end
end
section
noncomputable section
open scoped BigOperators
namespace Qd
section Qbr
variable {s : ℕ} (hs : 2 ≤ s) (node : Fin (2*s+1) → ℝ)
  (hnode : Function.Injective node) (J : Qbr (2*s+1))
  (orders : ∀i : Fin (2*s+1), LinearOrder {j : Fin (2*s+1) // j≠i})
  (hloopLeft : ∀i k q, J i i k q=0) (hloopRight : ∀i p k, J i p k k=0)
  (hreverseLeft : ∀i p k q, J p i k q = -J i p k q)
  (hreverseRight : ∀i p k q, J i p q k = -J i p k q)
  (hskew : ∀i p k q, J k q i p = -J i p k q)
  (hlocal : ∀i (p q : {j : Fin (2*s+1) // j≠i}), J i p.val i q.val=QhY (orders i) p q)
  (htests : ∀H ∈ Qht (2*s-1), QgY node J H=0)
end Qbr
end Qd
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
namespace Qd
section Qbr
variable {s : ℕ} (hs : 2 ≤ s) (node : Fin (2 * s + 1) → ℝ)
  (hnode : Function.Injective node) (J : Qbr (2 * s + 1))
  (orders : ∀ i : Fin (2 * s + 1), LinearOrder {j : Fin (2 * s + 1) // j ≠ i})
  (hloopLeft : ∀ i k q, J i i k q = 0)
  (hloopRight : ∀ i p k, J i p k k = 0)
  (hreverseLeft : ∀ i p k q, J p i k q = -J i p k q)
  (hreverseRight : ∀ i p k q, J i p q k = -J i p k q)
  (hskew : ∀ i p k q, J k q i p = -J i p k q)
  (hlocal : ∀ i (p q : {j : Fin (2 * s + 1) // j ≠ i}),
   J i p.val i q.val = QhY (orders i) p q)
  (htests : ∀ H ∈ Qht (2 * s - 1), QgY node J H = 0)
include hs hnode orders hloopLeft hloopRight hreverseLeft hreverseRight hskew hlocal htests
end Qbr
end Qd
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Set
open scoped BigOperators Classical
namespace Qd
variable {V E : Type} {G : Qz V E}
variable [Fintype V]
variable [Fintype E]
end Qd
end
end
section
noncomputable section
open Set
open scoped BigOperators Classical
namespace Qd
end Qd
end
end
section
noncomputable section
open Set
open scoped BigOperators Classical
namespace Qd
variable {V E : Type} {G : Qz V E}
theorem Qz.Qif (G : Qz V E) (e f : E) (hef : e ≠ f)
  (i v : V) (hei : G.src e = i ∨ G.dst e = i) (hfi : G.src f = i ∨ G.dst f = i)
  (hev : G.src e = v ∨ G.dst e = v) (hfv : G.src f = v ∨ G.dst f = v) : v = i := by
 by_contra hvi
 apply hef
 apply G.simple e f
 rcases hei with hei | hei <;> rcases hfi with hfi | hfi <;>
  rcases hev with hev | hev <;> rcases hfv with hfv | hfv <;> simp_all
end Qd
end
end
section
noncomputable section
open scoped BigOperators Classical
namespace Qd
variable {V E A : Type} [Fintype E] [Fintype A]
end Qd
end
end
section
noncomputable section
open scoped BigOperators
namespace Qd
variable {V E : Type} [Fintype E]
end Qd
end
end
section
noncomputable section
open scoped BigOperators Classical
namespace Qd
open Qb
variable {V E : Type} {G : Qz V E}
namespace Qax
theorem Qih (C : Qax G) :
  C.QhX = fun e => ∑ i, Qft (C.dart i) * (Pi.single (C.edge i) (1 : ℝ) : E → ℝ) e := by
 funext e
 unfold QhX
 apply Finset.sum_congr rfl
 intro i _
 by_cases h : C.edge i = e
 ·subst e
  simp [Qim]
 ·simp [h]
end Qax
variable [Fintype E]
end Qd
end
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
def QbA (t : ℝ) : P0 := ((1-t^2)/(1+t^2), 2*t/(1+t^2))
theorem QgR (t : ℝ) : 0 < 1+t^2 := by nlinarith [sq_nonneg t]
theorem Qg0 (t : ℝ) : (QbA t).2/(1+(QbA t).1) = t := by
 have h := ne_of_gt (QgR t)
 have hden : 1+(QbA t).1 = 2/(1+t^2) := by
  dsimp [QbA]
  field_simp
  ring
 rw [hden]
 dsimp [QbA]
 field_simp
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem Xc.refine {a b : P0} {γ : Path a b}
  (hγ : Xc γ) (R : Finset unitInterval) :
  ∃ P : Qk γ, (R : Set unitInterval) ⊆ Set.range P.knot := by
 classical
 obtain ⟨S,hSlt,hScov,hSaff⟩ := hγ
 let T : Finset unitInterval := insert 0 (insert 1 ((S.image Prod.fst ∪ S.image Prod.snd) ∪ R))
 obtain ⟨k,hk,t,ht,h0,h1,hR⟩ := WZ T (by simp [T]) (by simp [T])
 have hleft (ab : unitInterval × unitInterval) (hab : ab ∈ S) : ab.1 ∈ Set.range t := by
  rw [hR]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
   (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ab,hab,rfl⟩))))
 have hright (ab : unitInterval × unitInterval) (hab : ab ∈ S) : ab.2 ∈ Set.range t := by
  rw [hR]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
   (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ab,hab,rfl⟩))))
 have haff : ∀ i : Fin k, ∀ u : unitInterval,
   γ (QY (t i.castSucc) (t i.succ) u)=Qo (γ (t i.castSucc)) (γ (t i.succ)) u.val := by
  intro i u
  let mid : unitInterval := ⟨1/2,by norm_num⟩
  let z := QY (t i.castSucc) (t i.succ) mid
  have hz : t i.castSucc < z ∧ z < t i.succ :=
   ZQ _ _ mid (ht (by change i.val < i.val+1; omega)) (by
    constructor <;> change (_ : ℝ) < _ <;> norm_num [mid])
  obtain ⟨ab,hab,ha,hb⟩ := hScov z
  have hlo : ab.1 ≤ t i.castSucc := by
   by_contra hn
   obtain ⟨j,hj⟩ := hleft ab hab
   exact Zp t ht i j
    ⟨by rw [hj]; exact lt_of_not_ge hn,by rw [hj]; exact ha.trans_lt hz.2⟩
  have hhi : t i.succ ≤ ab.2 := by
   by_contra hn
   obtain ⟨j,hj⟩ := hright ab hab
   exact Zp t ht i j
    ⟨by rw [hj]; exact hz.1.trans_le hb,by rw [hj]; exact lt_of_not_ge hn⟩
  have hle : t i.castSucc ≤ t i.succ := ht.monotone (by change i.val ≤ i.val+1; omega)
  exact Qc0 γ ab.1 ab.2 (hSlt ab hab) (hSaff ab hab)
   (t i.castSucc) (t i.succ) ⟨hlo,hle.trans hhi⟩ ⟨hlo.trans hle,hhi⟩ u
 refine ⟨{pieces:=k,knot:=t,increasing:=ht,first:=h0,last:=h1,affine:=haff},?_⟩
 intro u hu
 change u ∈ Set.range t
 rw [hR]
 exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hu))
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qk
variable {a b : P0} {γ : Path a b}
def Qct (P : Qk γ) (i : Fin P.pieces) : Set P0 :=
 segment ℝ (γ (P.knot i.castSucc)) (γ (P.knot i.succ))
theorem QaA (P : Qk γ) (i : Fin P.pieces)
  (x : P0) (hx : x ∈ P.Qct i) :
  ∃ t : unitInterval, γ (QY (P.knot i.castSucc) (P.knot i.succ) t)=x := by
 rw [Qct,← Path.range_segment] at hx
 obtain ⟨t,ht⟩ := hx
 refine ⟨t,(P.affine i t).trans ?_⟩
 simpa only [Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using ht
theorem QaF (P : Qk γ) (i : Fin P.pieces) :
  P.Qct i ⊆ Set.range γ := by
 intro x hx
 obtain ⟨t,ht⟩ := P.QaA i x hx
 exact ⟨QY (P.knot i.castSucc) (P.knot i.succ) t,ht⟩
theorem QdL (P : Qk γ) (hγ : Function.Injective γ)
  (i : Fin P.pieces) (j : Fin (P.pieces+1))
  (hx : γ (P.knot j) ∈ P.Qct i) :
  γ (P.knot j)=γ (P.knot i.castSucc) ∨ γ (P.knot j)=γ (P.knot i.succ) := by
 obtain ⟨t,ht⟩ := P.QaA i _ hx
 by_cases ht0 : t=0
 ·subst t
  simpa [QY] using Or.inl ht.symm
 by_cases ht1 : t=1
 ·subst t
  simpa [QY] using Or.inr ht.symm
 have hmid := ZQ (P.knot i.castSucc) (P.knot i.succ) t
  (P.increasing (by change i.val < i.val+1; omega))
  ⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm ht0),
   lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht1⟩
 have he := hγ ht
 rw [he] at hmid
 exact False.elim (Zp P.knot P.increasing i j hmid)
theorem Qcm (P : Qk γ) (hγ : Function.Injective γ)
  (i j : Fin P.pieces) (hij : i ≠ j) (x : P0)
  (hx : x ∈ P.Qct i) (hy : x ∈ P.Qct j) :
  x=γ (P.knot i.castSucc) ∨ x=γ (P.knot i.succ) := by
 obtain ⟨s,hs⟩ := P.QaA i x hx
 obtain ⟨t,ht⟩ := P.QaA j x hy
 by_cases hs0 : s=0
 ·subst s
  exact Or.inl (by simpa [QY] using hs.symm)
 by_cases hs1 : s=1
 ·subst s
  exact Or.inr (by simpa [QY] using hs.symm)
 have hsbetween := ZQ (P.knot i.castSucc) (P.knot i.succ) s
  (P.increasing (by change i.val < i.val+1; omega))
  ⟨lt_of_le_of_ne (show 0 ≤ s from s.property.1) (Ne.symm hs0),
   lt_of_le_of_ne (show s ≤ 1 from s.property.2) hs1⟩
 have htbetween := Qbm (P.knot j.castSucc) (P.knot j.succ) t
  (P.increasing.monotone (by change j.val ≤ j.val+1; omega))
 have he := hγ (hs.trans ht.symm)
 rw [he] at hsbetween
 rcases lt_or_gt_of_ne hij with hij | hji
 ·have hgap := P.increasing.monotone (show i.succ ≤ j.castSucc by change i.val+1 ≤ j.val; exact hij)
  exact False.elim (hsbetween.2.not_ge (hgap.trans htbetween.1))
 ·have hgap := P.increasing.monotone (show j.succ ≤ i.castSucc by change j.val+1 ≤ i.val; exact hji)
  exact False.elim (hsbetween.1.not_ge (htbetween.2.trans hgap))
end Y.Qk
namespace Y
variable {m n : ℕ}
end Y
end
end Qt
end
section
namespace Qt
namespace Y
theorem QgB {a b : P0} (γ δ : Path a b)
  (hγ : Function.Injective γ) (hsub : Set.range δ ⊆ Set.range γ) :
  Set.range δ=Set.range γ := by
 apply Set.Subset.antisymm hsub
 rintro x ⟨t,rfl⟩
 have hc : IsPreconnected (γ ⁻¹' Set.range δ) :=
  (isPreconnected_range δ.continuous).preimage_of_isClosedMap hγ γ.continuous.isClosedMap hsub
 have h0 : (0 : unitInterval) ∈ γ ⁻¹' Set.range δ := ⟨0,δ.source.trans γ.source.symm⟩
 have h1 : (1 : unitInterval) ∈ γ ⁻¹' Set.range δ := ⟨1,δ.target.trans γ.target.symm⟩
 exact hc.Icc_subset h0 h1 t.property
end Y
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
def Qk.QhU {a b : P0} {γ : Path a b}
  (P : Qk γ) : Qr (Set.range γ) a b where
 pieces := P.pieces
 vertices := P.vertices
 first := P.QgW
 last := P.Qhi
 Qap := ⟨0,γ.source⟩
 inside := by
  intro i hi
  let j : Fin P.pieces := ⟨i,hi⟩
  have h0 : P.vertices i=γ (P.knot j.castSucc) := P.ZW j.castSucc
  have h1 : P.vertices (i+1)=γ (P.knot j.succ) := P.ZW j.succ
  rw [h0,h1]
  exact P.QaF j
theorem Qr.QhI {O : Set P0} {a b : P0}
  (P : Qr O a b) (hab : a ≠ b) : 0 < P.pieces := by
 by_contra hh
 have hz : P.pieces=0 := by omega
 exact hab (P.first.symm.trans (hz ▸ P.last))
theorem Qfi {a b : P0} (γ : Path a b)
  (hinj : Function.Injective γ) (hpoly : Xc γ) :
  ∃ P : Qr (Set.range γ) a b,
   Set.range P.path=Set.range γ ∧ Function.Injective P.path ∧ 0 < P.pieces ∧
   (∀ i, i < P.pieces → P.vertices (i+1)-P.vertices i ≠ 0) ∧
   (∀ i, i+2 ≤ P.pieces →
    Xf (P.vertices (i+1)-P.vertices i) (P.vertices (i+2)-P.vertices (i+1)) ≠ 0) ∧
   (∀ Q : Qr (Set.range γ) a b, P.pieces ≤ Q.pieces) := by
 have hab : a ≠ b := by
  intro h
  exact zero_ne_one (hinj (γ.source.trans (h.trans γ.target.symm)))
 obtain ⟨Q⟩ := hpoly.Qef
 obtain ⟨P,hmin⟩ := QcF ⟨Q.QhU⟩
 exact ⟨P,QgB γ P.path hinj P.QbU,
  P.Qeg hab hmin,P.QhI hab,
  P.QgX hmin,P.Qb4 hmin,hmin⟩
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
def Xk {V : Type*} (G : SimpleGraph V) (pos : V → P0) : Prop :=
 Function.Injective pos ∧
  ∀ a b c d, G.Adj a b → G.Adj c d → ∀ x,
   x ∈ segment ℝ (pos a) (pos b) → x ∈ segment ℝ (pos c) (pos d) →
   (a=c ∧ b=d) ∨ (a=d ∧ b=c) ∨
   (a=c ∧ x=pos a) ∨ (a=d ∧ x=pos a) ∨
   (b=c ∧ x=pos b) ∨ (b=d ∧ x=pos b)
def QG {V : Type*} {G : SimpleGraph V} (pos : V → P0) {a b : V} (p : G.Walk a b) :
  Path (pos a) (pos b) :=
 (Xj (fun i => pos (p.getVert i)) p.length).cast
  (congrArg pos p.getVert_zero).symm (congrArg pos p.getVert_length).symm
theorem Qd3 {V : Type*} {G : SimpleGraph V} (pos : V → P0)
  (hemb : Xk G pos) {a b : V} (hab : a ≠ b)
  (p : G.Walk a b) (hp : p.IsPath) : Function.Injective (QG pos p) := by
 have hn : 0 < p.length := by
  by_contra h
  have hz : p.length=0 := by omega
  have he := p.getVert_zero.symm.trans (hz ▸ p.getVert_length)
  exact hab he
 change Function.Injective (Xj (fun i => pos (p.getVert i)) p.length)
 apply QbN _ _ hn
 ·intro i hi he
  have hij := hp.getVert_injOn (show i ≤ p.length by omega) (show i+1 ≤ p.length by omega) (hemb.1 he)
  omega
 ·intro i j hij hj x hx hy
  have hmeet := hemb.2 _ _ _ _ (p.adj_getVert_succ (show i < p.length by omega))
   (p.adj_getVert_succ hj) x hx hy
  have hindex (r s : ℕ) (hr : r ≤ p.length) (hs : s ≤ p.length)
    (he : p.getVert r=p.getVert s) : r=s := hp.getVert_injOn hr hs he
  rcases hmeet with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,hx⟩ | ⟨h₁,hx⟩ | ⟨h₁,hx⟩ | ⟨h₁,hx⟩
  ·have hh := hindex i j (by omega) (by omega) h₁
   omega
  ·have hh := hindex i (j+1) (by omega) (by omega) h₁
   omega
  ·have hh := hindex i j (by omega) (by omega) h₁
   omega
  ·have hh := hindex i (j+1) (by omega) (by omega) h₁
   omega
  ·have hh := hindex (i+1) j (by omega) (by omega) h₁
   exact ⟨hh.symm,hx.trans (congrArg pos h₁)⟩
  ·have hh := hindex (i+1) (j+1) (by omega) (by omega) h₁
   omega
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ} {D : Y0 m n}
theorem QaB (a b c d x : P0) (hab : x=a ∨ x=b) (hcd : x=c ∨ x=d) :
  (a=c ∧ x=a) ∨ (a=d ∧ x=a) ∨ (b=c ∧ x=b) ∨ (b=d ∧ x=b) := by
 rcases hab with ha | hb <;> rcases hcd with hc | hd
 ·exact Or.inl ⟨ha.symm.trans hc,ha⟩
 ·exact Or.inr (Or.inl ⟨ha.symm.trans hd,ha⟩)
 ·exact Or.inr (Or.inr (Or.inl ⟨hb.symm.trans hc,hb⟩))
 ·exact Or.inr (Or.inr (Or.inr ⟨hb.symm.trans hd,hb⟩))
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem QdM (a b x : P0) (hx : x ∈ segment ℝ a b) :
  x=a ∨ x=b ∨ x ∈ XF a b := by
 rw [← Path.range_segment] at hx
 obtain ⟨t,ht⟩ := hx
 by_cases ht0 : t=0
 ·subst t
  exact Or.inl (by simpa only [Path.source] using ht.symm)
 by_cases ht1 : t=1
 ·subst t
  exact Or.inr (Or.inl (by simpa only [Path.target] using ht.symm))
 refine Or.inr (Or.inr ⟨t.val,⟨?_,?_⟩,?_⟩)
 ·exact lt_of_le_of_ne t.property.1 (fun he => ht0 (Subtype.ext he.symm))
 ·exact lt_of_le_of_ne t.property.2 (fun he => ht1 (Subtype.ext he))
 ·simpa only [Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using ht
def QbK {ι : Type*} (G : SimpleGraph P0) (a b : ι → P0)
  (hne : ∀ i, a i ≠ b i) : SimpleGraph P0 where
 Adj := fun x y => G.Adj x y ∨ ∃ i, (x=a i ∧ y=b i) ∨ (x=b i ∧ y=a i)
 symm := ⟨by
  rintro x y (hxy | ⟨i,⟨hx,hy⟩ | ⟨hx,hy⟩⟩)
  ·exact Or.inl hxy.symm
  ·exact Or.inr ⟨i,Or.inr ⟨hy,hx⟩⟩
  ·exact Or.inr ⟨i,Or.inl ⟨hy,hx⟩⟩⟩
 loopless := ⟨by
  rintro x (hxx | ⟨i,⟨hx,hy⟩ | ⟨hx,hy⟩⟩)
  ·exact G.loopless.irrefl x hxx
  ·exact hne i (hx.symm.trans hy)
  ·exact hne i (hy.symm.trans hx)⟩
theorem Qgm {ι : Type*} (G : SimpleGraph P0) (a b : ι → P0)
  (hne : ∀ i, a i ≠ b i) : G ≤ QbK G a b hne := fun _ _ h => Or.inl h
theorem QeV {ι : Type*} (G : SimpleGraph P0) (a b : ι → P0)
  (hne : ∀ i, a i ≠ b i) (i : ι) : (QbK G a b hne).Adj (a i) (b i) :=
 Or.inr ⟨i,Or.inl ⟨rfl,rfl⟩⟩
theorem Qcu (G : SimpleGraph P0) (U : Set P0) (a b x y z : P0)
  (hxy : G.Adj x y) (hout : ∀ x y, G.Adj x y → Disjoint (segment ℝ x y) U)
  (hin : XF a b ⊆ U)
  (ha : a ∈ segment ℝ x y → a=x ∨ a=y) (hb : b ∈ segment ℝ x y → b=x ∨ b=y)
  (hz : z ∈ segment ℝ x y) (hchord : z ∈ segment ℝ a b) :
  (z=x ∨ z=y) ∧ (z=a ∨ z=b) := by
 rcases QdM a b z hchord with rfl | rfl | hz'
 ·exact ⟨ha hz,Or.inl rfl⟩
 ·exact ⟨hb hz,Or.inr rfl⟩
 ·exact False.elim (Set.disjoint_left.mp (hout x y hxy) hz (hin hz'))
theorem QeW {ι : Type*} (G : SimpleGraph P0) (a b : ι → P0)
  (hne : ∀ i, a i ≠ b i) (hemb : Xk G id) (U : Set P0)
  (hout : ∀ x y, G.Adj x y → Disjoint (segment ℝ x y) U)
  (hin : ∀ i, XF (a i) (b i) ⊆ U)
  (hdisj : ∀ i j, i ≠ j → Disjoint (segment ℝ (a i) (b i)) (segment ℝ (a j) (b j)))
  (hend : ∀ i x y, G.Adj x y →
   (a i ∈ segment ℝ x y → a i=x ∨ a i=y) ∧
   (b i ∈ segment ℝ x y → b i=x ∨ b i=y)) :
  Xk (QbK G a b hne) id := by
 refine ⟨Function.injective_id,?_⟩
 intro x y z w hxy hzw r hrx hrz
 rcases hxy with hxy | ⟨i,hi⟩ <;> rcases hzw with hzw | ⟨j,hj⟩
 ·exact hemb.2 x y z w hxy hzw r hrx hrz
 ·have hchord : r ∈ segment ℝ (a j) (b j) := by
   rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   ·exact hrz
   ·simpa only [id_eq,segment_symm] using hrz
  obtain ⟨hold,hnew⟩ := Qcu G U (a j) (b j) x y r hxy hout
   (hin j) (hend j x y hxy).1 (hend j x y hxy).2 hrx hchord
  have hrzw : r=z ∨ r=w := by
   rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   ·exact hnew
   ·exact hnew.symm
  exact Or.inr (Or.inr (QaB x y z w r hold hrzw))
 ·have hchord : r ∈ segment ℝ (a i) (b i) := by
   rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   ·exact hrx
   ·simpa only [id_eq,segment_symm] using hrx
  obtain ⟨hold,hnew⟩ := Qcu G U (a i) (b i) z w r hzw hout
   (hin i) (hend i z w hzw).1 (hend i z w hzw).2 hrz hchord
  have hrxy : r=x ∨ r=y := by
   rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   ·exact hnew
   ·exact hnew.symm
  exact Or.inr (Or.inr (QaB x y z w r hrxy hold))
 ·by_cases hij : i=j
  ·subst j
   rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   ·exact Or.inl ⟨rfl,rfl⟩
   ·exact Or.inr (Or.inl ⟨rfl,rfl⟩)
   ·exact Or.inr (Or.inl ⟨rfl,rfl⟩)
   ·exact Or.inl ⟨rfl,rfl⟩
  ·apply False.elim
   apply Set.disjoint_left.mp (hdisj i j hij)
   ·rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    ·exact hrx
    ·simpa only [id_eq,segment_symm] using hrx
   ·rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    ·exact hrz
    ·simpa only [id_eq,segment_symm] using hrz
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
def Xl (o u v x : P0) : P0 :=
 (Xf (x-o) v/Xf u v,Xf u (x-o)/Xf u v)
def XB (o u v s : P0) : P0 := o+s.1 • u+s.2 • v
theorem Qev (o u v : P0) (h : Xf u v ≠ 0) (x : P0) :
  XB o u v (Xl o u v x)=x := by
 have hc := mul_inv_cancel₀ h
 apply Prod.ext
 ·dsimp [XB,Xl,Xf] at *
  simp only [div_eq_mul_inv]
  linear_combination (x.1-o.1)*hc
 ·dsimp [XB,Xl,Xf] at *
  simp only [div_eq_mul_inv]
  linear_combination (x.2-o.2)*hc
theorem W0 (o u v : P0) (h : Xf u v ≠ 0) (s : P0) :
  Xl o u v (XB o u v s)=s := by
 have hc := mul_inv_cancel₀ h
 apply Prod.ext
 ·dsimp [XB,Xl,Xf] at *
  simp only [div_eq_mul_inv]
  linear_combination s.1*hc
 ·dsimp [XB,Xl,Xf] at *
  simp only [div_eq_mul_inv]
  linear_combination s.2*hc
theorem Qcv (o u v : P0) : Continuous (Xl o u v) := by
 unfold Xl Xf
 fun_prop
theorem QdN (o u v : P0) : Continuous (XB o u v) := by
 unfold XB
 fun_prop
def QgC (o u v : P0) (h : Xf u v ≠ 0)
  (U : Set P0) (hU : IsOpen U) : OpenPartialHomeomorph P0 P0 where
 toFun := Xl o u v
 invFun := XB o u v
 source := Xl o u v ⁻¹' U
 target := U
 map_source' := fun {_} hx => hx
 map_target' := fun {s} hs => by
  change Xl o u v (XB o u v s) ∈ U
  rw [W0 o u v h]
  exact hs
 left_inv' := fun {x} _ => Qev o u v h x
 right_inv' := fun {s} _ => W0 o u v h s
 continuousOn_toFun := (Qcv o u v).continuousOn
 continuousOn_invFun := (QdN o u v).continuousOn
 open_source := hU.preimage (Qcv o u v)
 open_target := hU
@[simp] theorem QbO (o u v : P0) : Xl o u v o=(0,0) := by
 simp [Xl]
end Y
end
end Qt
end
section
namespace Qt
namespace Y
theorem Qew (a b c d o : P0) (t s : ℝ)
  (ho : o=Qo a b t) :
  XB o (b-a) (d-c) (s-t,0)=Qo a b s := by
 rw [ho]
 apply Prod.ext <;> dsimp [XB,Qo] <;> ring
theorem Qei (a b c d o : P0) (t s : ℝ)
  (ho : o=Qo c d t) :
  XB o (b-a) (d-c) (0,s-t)=Qo c d s := by
 rw [ho]
 apply Prod.ext <;> dsimp [XB,Qo] <;> ring
theorem ZE (a b c d o : P0) (t s : ℝ)
  (hd : Xf (b-a) (d-c) ≠ 0) (ho : o=Qo a b t) :
  Xl o (b-a) (d-c) (Qo a b s)=(s-t,0) := by
 rw [← Qew a b c d o t s ho]
 exact W0 o (b-a) (d-c) hd _
theorem Zz (a b c d o : P0) (t s : ℝ)
  (hd : Xf (b-a) (d-c) ≠ 0) (ho : o=Qo c d t) :
  Xl o (b-a) (d-c) (Qo c d s)=(0,s-t) := by
 rw [← Qei a b c d o t s ho]
 exact W0 o (b-a) (d-c) hd _
end Y
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem QbP (o u v a b : P0) (t : ℝ) :
  Xl o u v (Qo a b t)=
   Qo (Xl o u v a) (Xl o u v b) t := by
 apply Prod.ext <;> dsimp [Xl,Qo,Xf] <;>
  simp only [div_eq_mul_inv] <;> ring
theorem Qcz (a b t : ℝ) (ha : 0 < a) (hb : 0 < b)
  (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < (1-t)*a+t*b := by
 have hm : 0 < min a b := lt_min ha hb
 have hl := mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.mpr ht.2)
 have hr := mul_le_mul_of_nonneg_left (min_le_right a b) ht.1
 nlinarith
theorem QeX (a b c d : P0) (h : Xo a b c d) :
  Disjoint (segment ℝ c b) (segment ℝ a d) := by
 obtain ⟨hd,s,hs,t,ht,hst⟩ := h
 let o := Qo a b s
 let F := Xl o (b-a) (d-c)
 have hFa : F a=(-s,0) := by
  have he := ZE a b c d o s 0 hd rfl
  simpa only [Qao,zero_sub] using he
 have hFb : F b=(1-s,0) := by
  have he := ZE a b c d o s 1 hd rfl
  simpa only [QaW] using he
 have hFc : F c=(0,-t) := by
  have he := Zz a b c d o t 0 hd hst
  simpa only [Qao,zero_sub] using he
 have hFd : F d=(0,1-t) := by
  have he := Zz a b c d o t 1 hd hst
  simpa only [QaW] using he
 apply Set.disjoint_left.mpr
 intro x hleft hright
 rw [← Path.range_segment] at hleft hright
 obtain ⟨u,hu⟩ := hleft
 obtain ⟨v,hv⟩ := hright
 have hu' : Qo c b u.val=x := by
  simpa only [Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using hu
 have hv' : Qo a d v.val=x := by
  simpa only [Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using hv
 have hleftF : F x=Qo (0,-t) (1-s,0) u.val := by
  rw [← hu']
  exact (QbP o (b-a) (d-c) c b u.val).trans (by
   change Qo (F c) (F b) u.val=_
   rw [hFc,hFb])
 have hrightF : F x=Qo (-s,0) (0,1-t) v.val := by
  rw [← hv']
  exact (QbP o (b-a) (d-c) a d v.val).trans (by
   change Qo (F a) (F d) v.val=_
   rw [hFa,hFd])
 have hl : 0 < (F x).1-(F x).2 := by
  rw [hleftF]
  have hh := Qcz t (1-s) u.val ht.1 (sub_pos.mpr hs.2) u.property
  dsimp [Qo]
  nlinarith
 have hr : (F x).1-(F x).2 < 0 := by
  rw [hrightF]
  have hh := Qcz s (1-t) v.val hs.1 (sub_pos.mpr ht.2) v.property
  dsimp [Qo]
  nlinarith
 exact hl.not_ge hr.le
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
def W2 (a b : ℕ → P0) (p : ∀ i, Path (a i) (b i))
  (q : ∀ i, Path (b i) (a (i+1))) : (n : ℕ) → Path (a 0) (b n)
 | 0 => p 0
 | n+1 => ((W2 a b p q n).trans (q n)).trans (p (n+1))
theorem Qar (a b : ℕ → P0) (p : ∀ i, Path (a i) (b i))
  (q : ∀ i, Path (b i) (a (i+1))) : (n : ℕ) → ∀ x,
  x ∈ Set.range (W2 a b p q n) ↔
   (∃ i, i ≤ n ∧ x ∈ Set.range (p i)) ∨ (∃ i, i < n ∧ x ∈ Set.range (q i))
 | 0, x => by
  constructor
  ·intro h
   exact Or.inl ⟨0,le_rfl,h⟩
  ·rintro (⟨i,hi,h⟩ | ⟨i,hi,h⟩)
   ·have he : i=0 := by omega
    subst i
    exact h
   ·omega
 | n+1, x => by
  rw [W2,Path.trans_range,Path.trans_range,Set.mem_union,Set.mem_union,
   Qar a b p q n]
  constructor
  ·intro hx
   rcases hx with hx | hx
   ·rcases hx with hx | hx
    ·rcases hx with ⟨i,hi,h⟩ | ⟨i,hi,h⟩
     ·exact Or.inl ⟨i,by omega,h⟩
     ·exact Or.inr ⟨i,by omega,h⟩
    ·exact Or.inr ⟨n,by omega,hx⟩
   ·exact Or.inl ⟨n+1,le_rfl,hx⟩
  ·rintro (⟨i,hi,h⟩ | ⟨i,hi,h⟩)
   ·by_cases he : i=n+1
    ·subst i
     exact Or.inr h
    ·exact Or.inl (Or.inl (Or.inl ⟨i,by omega,h⟩))
   ·by_cases he : i=n
    ·subst i
     exact Or.inl (Or.inr h)
    ·exact Or.inl (Or.inl (Or.inr ⟨i,by omega,h⟩))
theorem QbZ (a b : ℕ → P0) (p : ∀ i, Path (a i) (b i))
  (q : ∀ i, Path (b i) (a (i+1))) : (n : ℕ) →
  (∀ i, i ≤ n → Function.Injective (p i)) → (∀ i, i < n → Function.Injective (q i)) →
  (∀ i j, i ≤ n → j ≤ n → i ≠ j → Disjoint (Set.range (p i)) (Set.range (p j))) →
  (∀ i j, i < n → j < n → i ≠ j → Disjoint (Set.range (q i)) (Set.range (q j))) →
  (∀ i j, i ≤ n → j < n → ∀ x, x ∈ Set.range (p i) → x ∈ Set.range (q j) →
   (i=j ∧ x=b j) ∨ (i=j+1 ∧ x=a (j+1))) →
  Function.Injective (W2 a b p q n)
 | 0, hp, _, _, _, _ => hp 0 le_rfl
 | n+1, hp, hq, hpp, hqq, hpq => by
  have hprev : Function.Injective (W2 a b p q n) :=
   QbZ a b p q n (fun i hi => hp i (by omega))
    (fun i hi => hq i (by omega)) (fun i j hi hj => hpp i j (by omega) (by omega))
    (fun i j hi hj => hqq i j (by omega) (by omega))
    (fun i j hi hj => hpq i j (by omega) (by omega))
  have hfirst : Function.Injective ((W2 a b p q n).trans (q n)) := by
   apply Qaa _ _ hprev (hq n (by omega))
   intro x hx hy
   rcases (Qar a b p q n x).mp hx with ⟨i,hi,hh⟩ | ⟨i,hi,hh⟩
   ·rcases hpq i n (by omega) (by omega) x hh hy with ⟨he,hx⟩ | ⟨he,hx⟩
    ·exact hx
    ·omega
   ·exact False.elim (Set.disjoint_left.mp (hqq i n (by omega) (by omega) (by omega)) hh hy)
  apply Qaa _ _ hfirst (hp (n+1) le_rfl)
  intro x hx hy
  rw [Path.trans_range] at hx
  rcases hx with hx | hx
  ·rcases (Qar a b p q n x).mp hx with ⟨i,hi,hh⟩ | ⟨i,hi,hh⟩
   ·exact False.elim (Set.disjoint_left.mp (hpp i (n+1) (by omega) le_rfl (by omega)) hh hy)
   ·rcases hpq (n+1) i le_rfl (by omega) x hy hh with ⟨he,hx⟩ | ⟨he,hx⟩ <;> omega
  ·rcases hpq (n+1) n le_rfl (by omega) x hy hx with ⟨he,hx⟩ | ⟨he,hx⟩
   ·omega
   ·exact hx
end Y
end
end Qt
end
section
namespace Qt
namespace Y
def QX (t : unitInterval) (δ : ℝ) : Set unitInterval :=
 {s | |s.val-t.val| < δ}
theorem QfX (t : unitInterval) (δ : ℝ) :
  IsOpen (QX t δ) := by
 apply isOpen_lt _ continuous_const
 fun_prop
theorem QcG (t : unitInterval) (δ : ℝ)
  (u v w : unitInterval) (hu : u ∈ QX t δ)
  (hv : v ∈ QX t δ) (huw : u ≤ w) (hwv : w ≤ v) :
  w ∈ QX t δ := by
 change |w.val-t.val| < δ
 change |u.val-t.val| < δ at hu
 change |v.val-t.val| < δ at hv
 rw [abs_lt] at hu hv ⊢
 have h₁ : u.val ≤ w.val := huw
 have h₂ : w.val ≤ v.val := hwv
 constructor <;> linarith
theorem Qfj (a b : unitInterval) (δ : ℝ) (hδ : 0 < δ)
  (hab : a < b) (hd : Disjoint (QX a δ) (QX b δ))
  (u v : unitInterval) (hu : u ∈ QX a δ)
  (hv : v ∈ QX b δ) : u < v := by
 by_contra hn
 have hvu : v ≤ u := le_of_not_gt hn
 have ha : a ∈ QX a δ := by simpa [QX] using hδ
 have hb : b ∈ QX b δ := by simpa [QX] using hδ
 by_cases hva : v ≤ a
 ·exact Set.disjoint_left.mp hd ha (QcG b δ v b a hv hb hva hab.le)
 ·have hav : a ≤ v := (lt_of_not_ge hva).le
  exact Set.disjoint_left.mp hd (QcG a δ a u v ha hu hav hvu) hv
theorem Qe6 {ι : Type*} [Fintype ι] [DecidableEq ι]
  (t : ι → unitInterval) (ht : Function.Injective t) :
  ∃ δ : ℝ, 0 < δ ∧
   (∀ i, t i ∈ QX (t i) δ) ∧
   (∀ i j, i ≠ j → Disjoint (closure (QX (t i) δ))
    (closure (QX (t j) δ))) := by
 obtain ⟨ε,hε,hsep⟩ := QgO (fun i => (t i).val)
  (Subtype.val_injective.comp ht)
 let δ := ε/3
 have hδ : 0 < δ := by dsimp [δ]; positivity
 have hclosed (i : ι) : IsClosed {s : unitInterval | |s.val-(t i).val| ≤ δ} := by
  apply isClosed_le _ continuous_const
  fun_prop
 have hcl (i : ι) : closure (QX (t i) δ) ⊆
   {s : unitInterval | |s.val-(t i).val| ≤ δ} :=
  closure_minimal (fun s hh => le_of_lt (show |s.val-(t i).val| < δ from hh)) (hclosed i)
 refine ⟨δ,hδ,fun i => by simpa [QX] using hδ,?_⟩
 intro i j hij
 apply Set.disjoint_left.mpr
 intro x hx hy
 have hx' := hcl i hx
 have hy' := hcl j hy
 have hg := hsep i j hij
 have htri := abs_sub_le (t i).val x.val (t j).val
 rw [abs_sub_comm (t i).val x.val] at htri
 change |x.val-(t i).val| ≤ δ at hx'
 change |x.val-(t j).val| ≤ δ at hy'
 dsimp [δ] at hx' hy'
 linarith
end Y
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped Classical Topology
def QO (z : P0) (r : ℝ) : Set P0 := {x | Qg (x-z) ≤ r^2}
theorem Qbb (z x : P0) (r : ℝ) (hr : 0 ≤ r)
  (hx : x ∈ QO z r) : dist x z ≤ r := by
 change (x.1-z.1)^2+(x.2-z.2)^2 ≤ r^2 at hx
 rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le]
 have h₁ := sq_nonneg (x.1-z.1)
 have h₂ := sq_nonneg (x.2-z.2)
 constructor <;> constructor <;> nlinarith
theorem QfM {ι : Type*} [Fintype ι]
  (z : ι → P0) (K : ι → Set P0) (hK : ∀ i, IsCompact (K i))
  (hz : ∀ i, z i ∉ K i) :
  ∃ r : ℝ, 0 < r ∧ ∀ i, Disjoint (QO (z i) r) (K i) := by
 have hex (i : ι) : ∃ ε : ℝ, 0 < ε ∧ Metric.ball (z i) ε ⊆ (K i)ᶜ :=
  Metric.mem_nhds_iff.mp ((hK i).isClosed.isOpen_compl.mem_nhds (hz i))
 choose radius hpos hclear using hex
 obtain ⟨r,hr,hbound⟩ := QbF Finset.univ radius (fun i _ => hpos i)
 refine ⟨r,hr,?_⟩
 intro i
 apply Set.disjoint_left.mpr
 intro x hx hmem
 have hd := Qbb (z i) x r hr.le hx
 exact hclear i (hd.trans_lt (hbound i (Finset.mem_univ _))) hmem
theorem QfN {ι : Type*} [Fintype ι] [DecidableEq ι]
  (z : ι → P0) (hz : Function.Injective z) :
  ∃ r : ℝ, 0 < r ∧ ∀ i j, i ≠ j → Disjoint (QO (z i) r) (QO (z j) r) := by
 obtain ⟨δ,hδ,hgap⟩ := QbF
  (Finset.univ.filter (fun ij : ι × ι => ij.1 ≠ ij.2)) (fun ij => dist (z ij.1) (z ij.2)) (by
   intro ij hij
   exact dist_pos.mpr (hz.ne (Finset.mem_filter.mp hij).2))
 refine ⟨δ/3,by positivity,?_⟩
 intro i j hij
 apply Set.disjoint_left.mpr
 intro x hx hy
 have h₁ := Qbb (z i) x (δ/3) (by positivity) hx
 have h₂ := Qbb (z j) x (δ/3) (by positivity) hy
 have htri := dist_triangle (z i) x (z j)
 rw [dist_comm (z i) x] at htri
 have hg := hgap (i,j) (by simpa using hij)
 linarith
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem Qc3 (z : P0) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
  QO z r ⊆ QO z s := by
 intro x hx
 change Qg (x-z) ≤ r^2 at hx
 change Qg (x-z) ≤ s^2
 nlinarith
theorem QfO {E M : Type*} [Fintype E] [Fintype M] [DecidableEq M]
  (γ : E → unitInterval → P0) (hγ : ∀ e, Continuous (γ e))
  (mark : M → P0) (hm : Function.Injective mark)
  (O : E → M → Set unitInterval) (hO : ∀ e k, IsOpen (O e k))
  (hvisit : ∀ e k t, γ e t=mark k → t ∈ O e k) :
  ∃ r : ℝ, 0 < r ∧
   (∀ k l, k ≠ l → Disjoint (QO (mark k) r) (QO (mark l) r)) ∧
   (∀ e k t, γ e t ∈ QO (mark k) r → t ∈ O e k) := by
 let K : E × M → Set P0 := fun ek => γ ek.1 '' (O ek.1 ek.2)ᶜ
 have hK (ek : E × M) : IsCompact (K ek) :=
  (hO ek.1 ek.2).isClosed_compl.isCompact.image (hγ ek.1)
 have hnot (ek : E × M) : mark ek.2 ∉ K ek := by
  rintro ⟨t,ht,he⟩
  exact ht (hvisit ek.1 ek.2 t he)
 obtain ⟨ρ,hρ,hclear⟩ := QfM (fun ek : E × M => mark ek.2) K hK hnot
 obtain ⟨σ,hσ,hdisjoint⟩ := QfN mark hm
 refine ⟨min ρ σ,lt_min hρ hσ,?_,?_⟩
 ·intro k l hkl
  exact (hdisjoint k l hkl).mono
   (Qc3 _ (le_of_lt (lt_min hρ hσ)) (min_le_right _ _))
   (Qc3 _ (le_of_lt (lt_min hρ hσ)) (min_le_right _ _))
 ·intro e k t ht
  by_contra hn
  have hd : γ e t ∈ QO (mark k) ρ :=
   Qc3 _ (le_of_lt (lt_min hρ hσ)) (min_le_left _ _) ht
  exact Set.disjoint_left.mp (hclear (e,k)) hd ⟨t,hn,rfl⟩
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem QdE {E M : Type*}
  [Fintype E] [Fintype M] [DecidableEq M]
  (γ : E → unitInterval → P0) (hc : ∀ e, Continuous (γ e))
  (hi : ∀ e, Function.Injective (γ e)) (mark : M → P0) (hm : Function.Injective mark) :
  ∃ δ : E → ℝ, ∃ r : ℝ, (∀ e, 0 < δ e) ∧ 0 < r ∧
   (∀ k l, k ≠ l → Disjoint (QO (mark k) r) (QO (mark l) r)) ∧
   (∀ e k t, γ e t ∈ QO (mark k) r →
    ∃ u : unitInterval, γ e u=mark k ∧ t ∈ QX u (δ e)) ∧
   (∀ e u v, γ e u ∈ Set.range mark → γ e v ∈ Set.range mark → u ≠ v →
    Disjoint (closure (QX u (δ e)))
     (closure (QX v (δ e)))) := by
 have hfinite (e : E) : ((γ e) ⁻¹' Set.range mark).Finite :=
  Set.Finite.preimage (hi e).injOn (Set.finite_range mark)
 have hex (e : E) : ∃ δ : ℝ, 0 < δ ∧
   ∀ u v, γ e u ∈ Set.range mark → γ e v ∈ Set.range mark → u ≠ v →
    Disjoint (closure (QX u δ)) (closure (QX v δ)) := by
  let S := (γ e) ⁻¹' Set.range mark
  let : Fintype S := (hfinite e).fintype
  let : DecidableEq S := Classical.decEq _
  obtain ⟨δ,hδ,_,hd⟩ := Qe6 (fun t : S => t.val) Subtype.val_injective
  refine ⟨δ,hδ,?_⟩
  intro u v hu hv huv
  exact hd ⟨u,hu⟩ ⟨v,hv⟩ (fun he => huv (congrArg Subtype.val he))
 choose δ hδ hseparate using hex
 let O : E → M → Set unitInterval := fun e k =>
  {t | ∃ u, γ e u=mark k ∧ t ∈ QX u (δ e)}
 have hO (e : E) (k : M) : IsOpen (O e k) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨u,hu,ht⟩
  exact Filter.mem_of_superset ((QfX u (δ e)).mem_nhds ht)
   (fun s hs => ⟨u,hu,hs⟩)
 obtain ⟨r,hr,hdisks,hvisits⟩ := QfO γ hc mark hm O hO (by
  intro e k t ht
  exact ⟨t,ht,by simpa [QX] using hδ e⟩)
 exact ⟨δ,r,hδ,hr,hdisks,hvisits,hseparate⟩
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ}
abbrev Xh (D : Qc m n) := ↥(Xr D)
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem Qgn (f : ℝ → ℝ) (hf : Continuous f) (r τ : ℝ)
  (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hvisit : f τ < r) :
  ∃ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ Set.Icc (0 : ℝ) 1 ∧
   a ≤ τ ∧ τ ≤ b ∧ f a ≤ r ∧ f b ≤ r ∧
   (∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ r → a ≤ t ∧ t ≤ b) ∧
   (0 < a → f a=r) ∧ (b < 1 → f b=r) ∧
   (0 < τ → a < τ) ∧ (τ < 1 → τ < b) := by
 let S : Set ℝ := Set.Icc 0 1 ∩ {t | f t ≤ r}
 have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le hf continuous_const)
 have hτS : τ ∈ S := ⟨hτ,hvisit.le⟩
 obtain ⟨a,ha⟩ := hS.exists_isLeast ⟨τ,hτS⟩
 obtain ⟨b,hb⟩ := hS.exists_isGreatest ⟨τ,hτS⟩
 have hfa (ha0 : 0 < a) : f a=r := by
  have hf0 : r < f 0 := by
   apply lt_of_not_ge
   intro h
   have hh := ha.2 (show (0 : ℝ) ∈ S from ⟨⟨le_rfl,zero_le_one⟩,h⟩)
   linarith
  apply le_antisymm ha.1.2
  by_contra hn
  have hlt : f a < r := lt_of_not_ge hn
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' ha.1.1.1 hf.continuousOn ⟨hlt.le,hf0.le⟩
  have hmem : t ∈ S := ⟨⟨ht.1,ht.2.trans ha.1.1.2⟩,he.le⟩
  have hta : t=a := le_antisymm ht.2 (ha.2 hmem)
  rw [hta] at he
  exact hlt.ne he
 have hfb (hb1 : b < 1) : f b=r := by
  have hf1 : r < f 1 := by
   apply lt_of_not_ge
   intro h
   have hh := hb.2 (show (1 : ℝ) ∈ S from ⟨⟨zero_le_one,le_rfl⟩,h⟩)
   linarith
  apply le_antisymm hb.1.2
  by_contra hn
  have hlt : f b < r := lt_of_not_ge hn
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hb.1.1.2 hf.continuousOn ⟨hlt.le,hf1.le⟩
  have hmem : t ∈ S := ⟨⟨hb.1.1.1.trans ht.1,ht.2⟩,he.le⟩
  have htb : t=b := le_antisymm (hb.2 hmem) ht.1
  rw [htb] at he
  exact hlt.ne he
 refine ⟨a,b,ha.1.1,hb.1.1,ha.2 hτS,hb.2 hτS,ha.1.2,hb.1.2,
  fun t ht hh => ⟨ha.2 ⟨ht,hh⟩,hb.2 ⟨ht,hh⟩⟩,hfa,hfb,?_,?_⟩
 ·intro ht0
  apply lt_of_le_of_ne (ha.2 hτS)
  intro he
  have h := hfa (he.symm ▸ ht0)
  rw [he] at h
  exact hvisit.ne h
 ·intro ht1
  apply lt_of_le_of_ne (hb.2 hτS)
  intro he
  have h := hfb (he ▸ ht1)
  rw [← he] at h
  exact hvisit.ne h
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem Qex {a b : P0} (γ : Path a b) (z : P0) :
  Continuous (fun t : ℝ => Qg (γ.extend t-z)) := by
 unfold Qg
 fun_prop
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
structure W3 {a b : P0} (γ : Path a b) (z : P0) (r : ℝ) (τ : unitInterval) where
 enter : unitInterval
 leave : unitInterval
 Qhj : enter ≤ τ
 Qhk : τ ≤ leave
 Qh0 : γ enter ∈ QO z r
 Qh1 : γ leave ∈ QO z r
 QhK : ∀ t, γ t ∈ QO z r → enter ≤ t ∧ t ≤ leave
 Qfw : 0 < enter → Qg (γ enter-z)=r^2
 Qfx : leave < 1 → Qg (γ leave-z)=r^2
 Qgo : 0 < τ → enter < τ
 Qgp : τ < 1 → τ < leave
theorem Qha {a b : P0} (γ : Path a b) (z : P0) (r : ℝ)
  (τ : unitInterval) (hτ : Qg (γ τ-z) < r^2) :
  Nonempty (W3 γ z r τ) := by
 obtain ⟨u,v,hu,hv,huτ,hτv,hfu,hfv,hall,hbu,hbv,hsu,hsv⟩ := Qgn
  (fun t => Qg (γ.extend t-z)) (Qex γ z) (r^2) τ.val τ.property
  (by simpa using hτ)
 let u' : unitInterval := ⟨u,hu⟩
 let v' : unitInterval := ⟨v,hv⟩
 have heu : γ.extend u=γ u' := γ.extend_extends' u'
 have hev : γ.extend v=γ v' := γ.extend_extends' v'
 rw [heu] at hfu hbu
 rw [hev] at hfv hbv
 exact ⟨{
  enter := u'
  leave := v'
  Qhj := huτ
  Qhk := hτv
  Qh0 := hfu
  Qh1 := hfv
  QhK := fun t ht => hall t.val t.property (by simpa [QO] using ht)
  Qfw := hbu
  Qfx := hbv
  Qgo := hsu
  Qgp := hsv }⟩
namespace W3
variable {a b z : P0} {γ : Path a b} {r : ℝ} {τ : unitInterval}
theorem QcN (P : W3 γ z r τ) : P.enter < P.leave := by
 by_cases ht : τ=0
 ·exact P.Qhj.trans_lt (P.Qgp (by rw [ht]; exact zero_lt_one))
 ·exact (P.Qgo (lt_of_le_of_ne (show 0 ≤ τ from τ.property.1) (Ne.symm ht))).trans_le P.Qhk
end W3
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem Qg1 {a b z w : P0} {γ : Path a b} {r δ : ℝ}
  {s t : unitInterval} (P : W3 γ z r s) (Q : W3 γ w r t)
  (hst : s < t) (hδ : 0 < δ)
  (hd : Disjoint (closure (QX s δ)) (closure (QX t δ)))
  (hP : P.leave ∈ QX s δ) (hQ : Q.enter ∈ QX t δ) :
  P.leave < Q.enter :=
 Qfj s t δ hδ hst (hd.mono subset_closure subset_closure) P.leave Q.enter hP hQ
def Qg2 {a b : P0} (γ : Path a b) {k : ℕ}
  (τ : Fin (k+1) → unitInterval) (r : ℝ)
  (P : ∀ i, W3 γ (γ (τ i)) r (τ i)) (i : Fin k) :
  Path (γ (P i.castSucc).leave) (γ (P i.succ).enter) :=
 Qf8 γ (P i.castSucc).leave (P i.succ).enter
theorem Qb5 {a b : P0} (γ : Path a b) {k : ℕ}
  (τ : Fin (k+1) → unitInterval) (r : ℝ) (P : ∀ i, W3 γ (γ (τ i)) r (τ i))
  (hsep : ∀ i j, i < j → (P i).leave < (P j).enter) :
  StrictMono (fun i => (P i).enter) := by
 intro i j hij
 exact (P i).QcN.trans (hsep i j hij)
theorem Qey {a b : P0} (γ : Path a b) {k : ℕ}
  (τ : Fin (k+1) → unitInterval) (r : ℝ) (P : ∀ i, W3 γ (γ (τ i)) r (τ i))
  (hsep : ∀ i j, i < j → (P i).leave < (P j).enter) :
  StrictMono (fun i => (P i).leave) := by
 intro i j hij
 exact (hsep i j hij).trans (P j).QcN
theorem Qdx {a b : P0} (γ : Path a b) {k : ℕ}
  (τ : Fin (k+1) → unitInterval) (hτ : StrictMono τ) (h0 : τ 0=0)
  (h1 : τ (Fin.last k)=1) (r : ℝ) (P : ∀ i, W3 γ (γ (τ i)) r (τ i))
  (i : Fin k) (t : unitInterval)
  (ht : t ∈ Set.Icc (P i.castSucc).leave (P i.succ).enter) : t ∉ Set.range τ := by
 rintro ⟨j,hj⟩
 have hleft : τ i.castSucc < 1 := by
  rw [← h1]
  exact hτ (show i.castSucc < Fin.last k from i.isLt)
 have hright : 0 < τ i.succ := by
  rw [← h0]
  exact hτ (show (0 : Fin (k+1)) < i.succ by change 0 < i.val+1; omega)
 by_cases hji : j ≤ i.castSucc
 ·have hh := (hτ.monotone hji).trans_lt ((P i.castSucc).Qgp hleft)
  exact hh.not_ge (ht.1.trans_eq hj.symm)
 ·have hij : i.succ ≤ j := by
   change i.val+1 ≤ j.val
   have hh : ¬ j.val ≤ i.val := hji
   omega
  have hh := ((P i.succ).Qgo hright).trans_le (hτ.monotone hij)
  exact hh.not_ge (hj.trans_le ht.2)
theorem Qak {a b : P0} (γ : Path a b) {k : ℕ}
  (τ : Fin (k+1) → unitInterval) (r : ℝ) (P : ∀ i, W3 γ (γ (τ i)) r (τ i))
  (hsep : ∀ i j, i < j → (P i).leave < (P j).enter)
  (i j : Fin k) (hij : i < j) :
  Disjoint (Set.Icc (P i.castSucc).leave (P i.succ).enter)
   (Set.Icc (P j.castSucc).leave (P j.succ).enter) := by
 have hi : i.succ ≤ j.castSucc := by change i.val+1 ≤ j.val; omega
 have hgap := ((Qb5 γ τ r P hsep).monotone hi).trans_lt (P j.castSucc).QcN
 apply Set.disjoint_left.mpr
 intro t ht hu
 exact hgap.not_ge (hu.1.trans ht.2)
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ}
structure Qa (D : Qc m n) where
 radius : ℝ
 radius_pos : 0 < radius
 XQ : ∀ x y : Xh D, x ≠ y →
  Disjoint (QO x.val radius) (QO y.val radius)
 count : QS m n → ℕ
 count_pos : ∀ e, 0 < count e
 node : ∀ e, Fin (count e+1) → unitInterval
 increasing : ∀ e, StrictMono (node e)
 first : ∀ e, node e 0=0
 last : ∀ e, node e (Fin.last (count e))=1
 Qc4 : ∀ e, Set.range (node e)=(D.edge e) ⁻¹' Xr D
 XD : ∀ e i, W3 (D.edge e) (D.edge e (node e i)) radius (node e i)
 separated : ∀ e i j, i < j → (XD e i).leave < (XD e j).enter
 Qc5 : ∀ e (x : Xh D) t,
  D.edge e t ∈ QO x.val radius → ∃ u, D.edge e u=x.val
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem Qej (u v : P0) (t : ℝ) :
  Qg (u+t • v)=Qg u+2*t*Qc1 u v+t^2*Qg v := by
 dsimp [Qg,Qc1]
 ring
theorem Qez (a b z : P0) (t : ℝ) :
  Qg (Qo a b t-z)=
   Qg (a-z)+2*t*Qc1 (a-z) (b-a)+t^2*Qg (b-a) := by
 dsimp [Qg,Qc1,Qo]
 ring
theorem QgD (z a b : P0) (r : ℝ)
  (ha : r^2 < Qg (a-z)) (hd : 0 ≤ Qc1 (a-z) (b-a)) :
  segment ℝ a b ⊆ {x | r^2 < Qg (x-z)} := by
 intro x hx
 rw [← Path.range_segment] at hx
 obtain ⟨t,rfl⟩ := hx
 simp only [Path.segment_apply,AffineMap.lineMap_apply_module]
 change r^2 < Qg (Qo a b t.val-z)
 rw [Qez]
 have h₁ : 0 ≤ 2*t.val*Qc1 (a-z) (b-a) := mul_nonneg (mul_nonneg (by norm_num) t.property.1) hd
 have h₂ : 0 ≤ t.val^2*Qg (b-a) := by dsimp [Qg]; positivity
 linarith
theorem Qhb (z x : P0) (r α : ℝ)
  (hx : Qg (x-z)=r^2) (hr : 0 < r) (hα : 0 < α) :
  segment ℝ x (x+α • (x-z)) ⊆ insert x {y | r^2 < Qg (y-z)} := by
 intro y hy
 rw [← Path.range_segment] at hy
 obtain ⟨t,rfl⟩ := hy
 simp only [Path.segment_apply,AffineMap.lineMap_apply_module]
 by_cases ht : t.val=0
 ·left
  change Qo x (x+α • (x-z)) t.val=x
  rw [ht,Qao]
 ·right
  have htpos : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm ht)
  change r^2 < Qg (Qo x (x+α • (x-z)) t.val-z)
  have he : Qg (Qo x (x+α • (x-z)) t.val-z)=
    (1+t.val*α)^2*Qg (x-z) := by
   dsimp [Qg,Qo]
   ring
  rw [he,hx]
  have hp := mul_pos htpos hα
  nlinarith [sq_pos_of_pos hr,mul_pos hp (sq_pos_of_pos hr)]
theorem QhV (z x : P0) (α : ℝ) :
  Qc1 (x-z) ((x+α • (x-z))-x)=α*Qg (x-z) := by
 dsimp [Qc1,Qg]
 ring
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped Topology
theorem Qgq (z x : P0) (r : ℝ) (hr : 0 < r)
  (hx : Qg (x-z)=r^2) (U : Set P0) (hU : IsOpen U) (hxu : x ∈ U) :
  ∃ α ρ : ℝ, 0 < α ∧ 0 < ρ ∧
   segment ℝ x (x+α • (x-z)) ⊆ U ∩ insert x {y | r^2 < Qg (y-z)} ∧
   (∀ y, dist y x < ρ → r^2 < Qg (y-z) →
    segment ℝ (x+α • (x-z)) y ⊆ U ∩ {p | r^2 < Qg (p-z)}) := by
 obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU x hxu
 have hmove : Continuous (fun α : ℝ => x+α • (x-z)) := by fun_prop
 have hevent : ∀ᶠ α : ℝ in 𝓝 0, x+α • (x-z) ∈ Metric.ball x ε :=
  hmove.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds x hε)
 obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hevent
 let α := δ/2
 have hα : 0 < α := by dsimp [α]; positivity
 have htip : x+α • (x-z) ∈ Metric.ball x ε := hd (by
  rw [Real.dist_eq,sub_zero,abs_of_pos hα]
  dsimp [α]
  linarith)
 have hdpos : 0 < Qc1 (x-z) ((x+α • (x-z))-x) := by
  rw [QhV,hx]
  exact mul_pos hα (sq_pos_of_pos hr)
 have hdot : Continuous (fun y : P0 => Qc1 (y-z) ((x+α • (x-z))-y)) := by
  unfold Qc1
  fun_prop
 have hev : ∀ᶠ y : P0 in 𝓝 x, 0 < Qc1 (y-z) ((x+α • (x-z))-y) :=
  continuousAt_const.eventually_lt hdot.continuousAt hdpos
 obtain ⟨σ,hσ,hσdot⟩ := Metric.eventually_nhds_iff.mp hev
 refine ⟨α,min ε σ,hα,lt_min hε hσ,?_,?_⟩
 ·apply Set.subset_inter
  ·exact ((convex_ball x ε).segment_subset (Metric.mem_ball_self hε) htip).trans hball
  ·exact Qhb z x r α hx hr hα
 ·intro y hy hout
  apply Set.subset_inter
  ·exact ((convex_ball x ε).segment_subset htip (hy.trans_le (min_le_left _ _))).trans hball
  ·rw [segment_symm]
   exact QgD z y (x+α • (x-z)) r hout
    (hσdot (hy.trans_le (min_le_right _ _))).le
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
def ZO {ι : Type*} (z : ι → P0) (r : ℝ) : Set P0 :=
 {x | ∀ i, r^2 < Qg (x-z i)}
theorem Qe7 (z : P0) (r : ℝ) :
  IsOpen {x | r^2 < Qg (x-z)} := by
 apply isOpen_lt continuous_const
 unfold Qg
 fun_prop
theorem Qhn {ι : Type*} [Finite ι] (z : ι → P0) (r : ℝ) :
  IsOpen (ZO z r) := by
 have he : ZO z r=⋂ i, {x | r^2 < Qg (x-z i)} := by
  ext x
  simp [ZO]
 rw [he]
 exact isOpen_iInter_of_finite (fun i => Qe7 (z i) r)
theorem Qdy {ι : Type*} [Fintype ι] [DecidableEq ι]
  (z : ι → P0) (r : ℝ) (hr : 0 < r)
  (hd : ∀ i j, i ≠ j → Disjoint (QO (z i) r) (QO (z j) r))
  (k : ι) (x : P0) (hx : Qg (x-z k)=r^2)
  (U : Set P0) (hU : IsOpen U) (hxu : x ∈ U) :
  ∃ α ρ : ℝ, 0 < α ∧ 0 < ρ ∧
   segment ℝ x (x+α • (x-z k)) ⊆ U ∩ insert x (ZO z r) ∧
   (∀ y, dist y x < ρ → y ∈ ZO z r →
    segment ℝ (x+α • (x-z k)) y ⊆ U ∩ ZO z r) := by
 let V : Set P0 := U ∩ ⋂ j : {j : ι // j ≠ k}, {y | r^2 < Qg (y-z j.val)}
 have hV : IsOpen V := hU.inter (isOpen_iInter_of_finite (fun j => Qe7 (z j.val) r))
 have hxV : x ∈ V := by
  refine ⟨hxu,Set.mem_iInter.mpr (fun j => ?_)⟩
  change r^2 < Qg (x-z j.val)
  apply lt_of_not_ge
  intro hh
  exact Set.disjoint_left.mp (hd k j.val (Ne.symm j.property)) (show x ∈ QO (z k) r from hx.le) hh
 obtain ⟨α,ρ,hα,hρ,hspur,hnear⟩ := Qgq (z k) x r hr hx V hV hxV
 have hout : V ∩ {p | r^2 < Qg (p-z k)} ⊆ U ∩ ZO z r := by
  intro p hp
  refine ⟨hp.1.1,fun j => ?_⟩
  by_cases he : j=k
  ·simpa [he] using hp.2
  ·exact Set.mem_iInter.mp hp.1.2 ⟨j,he⟩
 refine ⟨α,ρ,hα,hρ,?_,?_⟩
 ·intro p hp
  obtain ⟨hpV,hpx | hpout⟩ := hspur hp
  ·exact ⟨hpV.1,Or.inl hpx⟩
  ·exact ⟨hpV.1,Or.inr (hout ⟨hpV,hpout⟩).2⟩
 ·intro y hy hyout
  exact (hnear y hy (hyout k)).trans hout
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qa
variable {m n : ℕ} {D : Qc m n}
abbrev Xm (C : Qa D) := (e : QS m n) × Fin (C.count e)
theorem QdO (C : Qa D) (e : QS m n) (i : Fin (C.count e+1)) :
  D.edge e (C.node e i) ∈ Xr D := by
 change C.node e i ∈ (D.edge e) ⁻¹' Xr D
 rw [← C.Qc4 e]
 exact ⟨i,rfl⟩
def QbG (C : Qa D) (i : C.Xm) : Xh D :=
 ⟨D.edge i.1 (C.node i.1 i.2.castSucc),C.QdO i.1 i.2.castSucc⟩
def Qcw (C : Qa D) (i : C.Xm) : Xh D :=
 ⟨D.edge i.1 (C.node i.1 i.2.succ),C.QdO i.1 i.2.succ⟩
def Zu (C : Qa D) (i : C.Xm) : P0 :=
 D.edge i.1 (C.XD i.1 i.2.castSucc).leave
def Wv (C : Qa D) (i : C.Xm) : P0 :=
 D.edge i.1 (C.XD i.1 i.2.succ).enter
def arc (C : Qa D) (i : C.Xm) : Path (C.Zu i) (C.Wv i) :=
 Qg2 (D.edge i.1) (C.node i.1) C.radius (C.XD i.1) i.2
theorem Qdo (C : Qa D) (i : C.Xm) :
  (C.XD i.1 i.2.castSucc).leave < (C.XD i.1 i.2.succ).enter :=
 C.separated i.1 i.2.castSucc i.2.succ (by change i.2.val < i.2.val+1; omega)
theorem Qbs (C : Qa D) (i : C.Xm) : C.Zu i ≠ C.Wv i := by
 intro he
 exact (C.Qdo i).ne (D.edge_injective i.1 he)
theorem QfP (C : Qa D) (i : C.Xm) :
  Set.range (C.arc i)=D.edge i.1 '' Set.Icc (C.XD i.1 i.2.castSucc).leave (C.XD i.1 i.2.succ).enter :=
 Qet (D.edge i.1) _ _ (C.Qdo i)
theorem QeA (C : Qa D) (i : C.Xm) (x : P0)
  (hx : x ∈ Set.range (C.arc i)) : x ∉ Xr D := by
 rw [C.QfP] at hx
 obtain ⟨t,ht,rfl⟩ := hx
 intro hh
 have hp : t ∈ Set.range (C.node i.1) := by rw [C.Qc4]; exact hh
 exact Qdx (D.edge i.1) (C.node i.1) (C.increasing i.1)
  (C.first i.1) (C.last i.1) C.radius (C.XD i.1) i.2 t ht hp
theorem Qcg (C : Qa D) (i : C.Xm) :
  Qg (C.Zu i-(C.QbG i).val)=C.radius^2 := by
 exact (C.XD i.1 i.2.castSucc).Qfx
  ((C.Qdo i).trans_le (show (C.XD i.1 i.2.succ).enter ≤ 1 from (C.XD i.1 i.2.succ).enter.property.2))
theorem QcJ (C : Qa D) (i : C.Xm) :
  Qg (C.Wv i-(C.Qcw i).val)=C.radius^2 := by
 exact (C.XD i.1 i.2.succ).Qfw
  ((show 0 ≤ (C.XD i.1 i.2.castSucc).leave from (C.XD i.1 i.2.castSucc).leave.property.1).trans_lt (C.Qdo i))
end Y.Qa
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qa
variable {m n : ℕ} {D : Qc m n}
theorem QbB (C : Qa D) (p q : C.Xm) (hpq : p ≠ q) :
  Disjoint (Set.range (C.arc p)) (Set.range (C.arc q)) := by
 apply Set.disjoint_left.mpr
 intro x hx hy
 have hxm := C.QeA p x hx
 rcases p with ⟨e,i⟩
 rcases q with ⟨f,j⟩
 rw [C.QfP] at hx hy
 obtain ⟨s,hs,hsx⟩ := hx
 obtain ⟨t,ht,htx⟩ := hy
 have hef : e=f := Qa8 D e f s t (hsx.trans htx.symm)
  (hsx.symm ▸ hxm)
 subst f
 have hst : s=t := D.edge_injective e (hsx.trans htx.symm)
 rw [← hst] at ht
 have hij : i ≠ j := by
  intro he
  subst j
  exact hpq rfl
 rcases lt_or_gt_of_ne hij with hij | hji
 ·exact Set.disjoint_left.mp
   (Qak (D.edge e) (C.node e) C.radius (C.XD e) (C.separated e) i j hij) hs ht
 ·exact Set.disjoint_left.mp
   (Qak (D.edge e) (C.node e) C.radius (C.XD e) (C.separated e) j i hji) ht hs
end Y.Qa
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped Topology
theorem Qho {a b : P0} (γ : Path a b) (ρ σ : ℝ)
  (hρ : 0 < ρ) (hσ : 0 < σ) :
  ∃ u v : unitInterval, 0 < u ∧ u < v ∧ v < 1 ∧
   dist (γ u) a < ρ ∧ dist (γ v) b < σ := by
 have he0 : ∀ᶠ t : ℝ in 𝓝 0, γ.extend t ∈ Metric.ball a ρ :=
  γ.continuous_extend.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds a hρ)
 have he1 : ∀ᶠ t : ℝ in 𝓝 1, γ.extend t ∈ Metric.ball b σ :=
  γ.continuous_extend.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds b hσ)
 obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp he0
 obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp he1
 let p := min (δ/2) (1/4)
 let q := min (ε/2) (1/4)
 have hp : 0 < p := lt_min (by positivity) (by norm_num)
 have hq : 0 < q := lt_min (by positivity) (by norm_num)
 have hp4 : p ≤ 1/4 := min_le_right _ _
 have hq4 : q ≤ 1/4 := min_le_right _ _
 have hpd : p < δ := (min_le_left _ _).trans_lt (by linarith)
 have hqe : q < ε := (min_le_left _ _).trans_lt (by linarith)
 let u : unitInterval := ⟨p,hp.le,by linarith⟩
 let v : unitInterval := ⟨1-q,by linarith,by linarith⟩
 have hu : γ.extend p ∈ Metric.ball a ρ := hd (by simpa [Real.dist_eq,abs_of_pos hp] using hpd)
 have hv : γ.extend (1-q) ∈ Metric.ball b σ := he (by
  simpa [Real.dist_eq,abs_of_pos hq] using hqe)
 rw [show γ.extend p=γ u from γ.extend_extends' u] at hu
 rw [show γ.extend (1-q)=γ v from γ.extend_extends' v] at hv
 exact ⟨u,v,hp,(by change p < 1-q; linarith),(by change 1-q < 1; linarith),hu,hv⟩
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem Qgr {ι : Type*} [Fintype ι] [DecidableEq ι]
  (K O : ι → Set P0) (hK : ∀ i, IsCompact (K i))
  (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
  (hO : ∀ i, IsOpen (O i)) (hKO : ∀ i, K i ⊆ O i) :
  ∃ U : ι → Set P0, (∀ i, IsOpen (U i)) ∧ (∀ i, K i ⊆ U i) ∧
   (∀ i, U i ⊆ O i) ∧ (∀ i j, i ≠ j → Disjoint (U i) (U j)) := by
 have hex (i j : ι) : ∃ A B : Set P0, IsOpen A ∧ IsOpen B ∧ K i ⊆ A ∧ K j ⊆ B ∧
   (i ≠ j → Disjoint A B) := by
  by_cases he : i=j
  ·exact ⟨Set.univ,Set.univ,isOpen_univ,isOpen_univ,Set.subset_univ _,Set.subset_univ _,fun hn => False.elim (hn he)⟩
  ·obtain ⟨A,B,hA,hB,hi,hj,hab⟩ := normal_separation (hK i).isClosed (hK j).isClosed (hd i j he)
   exact ⟨A,B,hA,hB,hi,hj,fun _ => hab⟩
 choose A B hA hB hKA hKB hAB using hex
 let U : ι → Set P0 := fun i => O i ∩ ⋂ j, A i j ∩ B j i
 refine ⟨U,?_,?_,?_,?_⟩
 ·intro i
  exact (hO i).inter (isOpen_iInter_of_finite (fun j => (hA i j).inter (hB j i)))
 ·intro i x hx
  exact ⟨hKO i hx,Set.mem_iInter.mpr (fun j => ⟨hKA i j hx,hKB j i hx⟩)⟩
 ·intro i x hx
  exact hx.1
 ·intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact Set.disjoint_left.mp (hAB i j hij)
   (Set.mem_iInter.mp hx.2 j).1 (Set.mem_iInter.mp hy.2 i).2
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem Qfy {O : Set P0} {a b : P0} (hab : a ≠ b)
  (h : Nonempty (Qr O a b)) :
  ∃ P : Qr O a b, Function.Injective P.path ∧ Set.range P.path ⊆ O := by
 obtain ⟨P,hmin⟩ := QcF h
 exact ⟨P,P.Qeg hab hmin,P.QbU⟩
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
def Qr.widen {S T : Set P0} {a b : P0} (P : Qr S a b)
  (hST : S ⊆ T) : Qr T a b where
 pieces := P.pieces
 vertices := P.vertices
 first := P.first
 last := P.last
 Qap := hST P.Qap
 inside := fun i hi => (P.inside i hi).trans hST
theorem QdP {a b : P0} (γ : Path a b)
  (hinj : Function.Injective γ) (O : Set P0)
  (hrange : Set.range γ ⊆ insert a (insert b O))
  (t : unitInterval) (ht : t ∈ Set.Ioo (0 : unitInterval) 1) : γ t ∈ O := by
 rcases hrange ⟨t,rfl⟩ with ha | hb | ho
 ·have he := hinj (ha.trans γ.source.symm)
  exact False.elim (ht.1.ne he.symm)
 ·have he := hinj (hb.trans γ.target.symm)
  exact False.elim (ht.2.ne he)
 ·exact ho
theorem QeB (O : Set P0) (hO : IsOpen O)
  (a a' b' b : P0) (hab : a ≠ b) (γ : Path a' b')
  (hγ : ∀ t, γ t ∈ O)
  (ha : segment ℝ a a' ⊆ insert a (insert b O))
  (hb : segment ℝ b' b ⊆ insert a (insert b O)) :
  ∃ P : Qr (insert a (insert b O)) a b,
   Function.Injective P.path ∧
   (∀ t : unitInterval, t ∈ Set.Ioo (0 : unitInterval) 1 → P.path t ∈ O) := by
 obtain ⟨Q⟩ := QeU γ O hO hγ
 let S := insert a (insert b O)
 let Q' : Qr S a' b' := Q.widen (fun _ hx => Or.inr (Or.inr hx))
 let L : Qr S a a' := Qr.single S a a' (Or.inl rfl) ha
 let R : Qr S b' b := Qr.single S b' b
  (Or.inr (Or.inr (by simpa using hγ 1))) hb
 obtain ⟨P,hP,hR⟩ := Qfy hab ⟨(L.join Q').join R⟩
 exact ⟨P,hP,fun t ht => QdP P.path hP O hR t ht⟩
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem Qd8 {ι : Type*} [Fintype ι] [DecidableEq ι]
  (z : ι → P0) (r : ℝ) (hr : 0 < r)
  (hd : ∀ i j, i ≠ j → Disjoint (QO (z i) r) (QO (z j) r))
  (k l : ι) (a b : P0) (hab : a ≠ b)
  (ha : Qg (a-z k)=r^2) (hb : Qg (b-z l)=r^2)
  (γ : Path a b) (U : Set P0) (hU : IsOpen U) (hγU : ∀ t, γ t ∈ U)
  (hγout : ∀ t, t ∈ Set.Ioo (0 : unitInterval) 1 → γ t ∈ ZO z r) :
  ∃ P : Qr U a b, Function.Injective P.path ∧
   (∀ t, t ∈ Set.Ioo (0 : unitInterval) 1 → P.path t ∈ ZO z r) := by
 obtain ⟨α,ρ,hα,hρ,hspurA,hnearA⟩ := Qdy z r hr hd k a ha U hU
  (by simpa using hγU 0)
 obtain ⟨β,σ,hβ,hσ,hspurB,hnearB⟩ := Qdy z r hr hd l b hb U hU
  (by simpa using hγU 1)
 obtain ⟨u,v,hu0,huv,hv1,hu,hv⟩ := Qho γ ρ σ hρ hσ
 let a' := a+α • (a-z k)
 let b' := b+β • (b-z l)
 let O := U ∩ ZO z r
 have hO : IsOpen O := hU.inter (Qhn z r)
 have hleft : segment ℝ a' (γ u) ⊆ O := hnearA (γ u) hu (hγout u ⟨hu0,huv.trans hv1⟩)
 have hright : segment ℝ (γ v) b' ⊆ O := by
  rw [segment_symm]
  exact hnearB (γ v) hv (hγout v ⟨hu0.trans huv,hv1⟩)
 have hmiddle : Set.range (Qf8 γ u v) ⊆ O := by
  rw [Qet γ u v huv]
  rintro x ⟨t,ht,rfl⟩
  exact ⟨hγU t,hγout t ⟨hu0.trans_le ht.1,ht.2.trans_lt hv1⟩⟩
 let η : Path a' b' := (Path.segment a' (γ u)).trans
  ((Qf8 γ u v).trans (Path.segment (γ v) b'))
 have hη : Set.range η ⊆ O := by
  dsimp [η]
  rw [Path.trans_range,Path.trans_range,Path.range_segment,Path.range_segment]
  exact Set.union_subset hleft (Set.union_subset hmiddle hright)
 have hA : segment ℝ a a' ⊆ insert a (insert b O) := by
  intro x hx
  obtain ⟨hxU,hxa | hxout⟩ := hspurA hx
  ·exact Or.inl hxa
  ·exact Or.inr (Or.inr ⟨hxU,hxout⟩)
 have hB : segment ℝ b' b ⊆ insert a (insert b O) := by
  rw [segment_symm]
  intro x hx
  obtain ⟨hxU,hxb | hxout⟩ := hspurB hx
  ·exact Or.inr (Or.inl hxb)
  ·exact Or.inr (Or.inr ⟨hxU,hxout⟩)
 obtain ⟨Q,hQ,hQout⟩ := QeB O hO a a' b' b hab η
  (fun t => hη ⟨t,rfl⟩) hA hB
 have hSU : insert a (insert b O) ⊆ U := by
  intro x hx
  rcases hx with rfl | rfl | hx
  ·simpa using hγU 0
  ·simpa using hγU 1
  ·exact hx.1
 exact ⟨Q.widen hSU,hQ,fun t ht => (hQout t ht).2⟩
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem QeC {E M : Type*}
  [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M]
  (z : M → P0) (r : ℝ) (hr : 0 < r)
  (hd : ∀ i j, i ≠ j → Disjoint (QO (z i) r) (QO (z j) r))
  (k l : E → M) (a b : E → P0) (hab : ∀ e, a e ≠ b e)
  (ha : ∀ e, Qg (a e-z (k e))=r^2)
  (hb : ∀ e, Qg (b e-z (l e))=r^2)
  (γ : ∀ e, Path (a e) (b e))
  (hdisjoint : ∀ e f, e ≠ f → Disjoint (Set.range (γ e)) (Set.range (γ f)))
  (hγ : ∀ e t, t ∈ Set.Ioo (0 : unitInterval) 1 → γ e t ∈ ZO z r) :
  ∃ U : E → Set P0, ∃ P : ∀ e, Qr (U e) (a e) (b e),
   (∀ e, IsOpen (U e)) ∧ (∀ e, Function.Injective (P e).path) ∧
   (∀ e t, t ∈ Set.Ioo (0 : unitInterval) 1 → (P e).path t ∈ ZO z r) ∧
   (∀ e f, e ≠ f → Disjoint (Set.range (P e).path) (Set.range (P f).path)) := by
 obtain ⟨U,hU,hKU,_,hUU⟩ := Qgr (fun e => Set.range (γ e))
  (fun _ => Set.univ) (fun e => isCompact_range (γ e).continuous) hdisjoint
  (fun _ => isOpen_univ) (fun _ => Set.subset_univ _)
 have hex (e : E) : ∃ P : Qr (U e) (a e) (b e), Function.Injective P.path ∧
   (∀ t, t ∈ Set.Ioo (0 : unitInterval) 1 → P.path t ∈ ZO z r) :=
  Qd8 z r hr hd (k e) (l e) (a e) (b e) (hab e)
   (ha e) (hb e) (γ e) (U e) (hU e) (fun t => hKU e ⟨t,rfl⟩) (hγ e)
 choose P hP hR using hex
 exact ⟨U,P,hU,hP,hR,fun e f hef =>
  (hUU e f hef).mono (P e).QbU (P f).QbU⟩
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qa
variable {m n : ℕ} {D : Qc m n}
abbrev Port (C : Qa D) := C.Xm × Bool
def Qj (C : Qa D) (p : C.Port) : P0 :=
 if p.2 then C.Wv p.1 else C.Zu p.1
def Qab (C : Qa D) (p : C.Port) : Xh D :=
 if p.2 then C.Qcw p.1 else C.QbG p.1
theorem QbV (C : Qa D) (p : C.Port) :
  C.Qj p ∈ Set.range (C.arc p.1) := by
 rcases p with ⟨i,flag⟩
 cases flag
 ·exact ⟨0,(C.arc i).source⟩
 ·exact ⟨1,(C.arc i).target⟩
theorem Q7 (C : Qa D) : Function.Injective C.Qj := by
 rintro ⟨i,s⟩ ⟨j,t⟩ he
 have hij : i=j := by
  by_contra h
  exact Set.disjoint_left.mp (C.QbB i j h)
   (C.QbV (i,s)) (he.symm ▸ C.QbV (j,t))
 subst j
 have hst : s=t := by
  cases s <;> cases t
  ·rfl
  ·exact False.elim (C.Qbs i he)
  ·exact False.elim (C.Qbs i he.symm)
  ·rfl
 subst t
 rfl
theorem ZH (C : Qa D) (p : C.Port) :
  Qg (C.Qj p-(C.Qab p).val)=C.radius^2 := by
 rcases p with ⟨i,flag⟩
 cases flag
 ·exact C.Qcg i
 ·exact C.QcJ i
abbrev Xg (C : Qa D) (x : Xh D) := {p : C.Port // C.Qab p=x}
theorem Ws (C : Qa D) (x : Xh D) (p : C.Xg x) :
  Qg (C.Qj p.val-x.val)=C.radius^2 := by
 simpa only [p.property] using C.ZH p.val
end Y.Qa
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem Qcl (a b c d : P0)
  (ha : Zy c d a ≠ 0) (hb : Zy c d b ≠ 0)
  (hc : Zy a b c ≠ 0) (hd : Zy a b d ≠ 0) :
  QaY a b c d := by
 intro t ht u hu he
 have hdet : Xf (b-a) (d-c) ≠ 0 := by
  intro hz
  have hdiff := QfH a b c d
  have heq : Zy a b c=Zy a b d := by linarith
  have hh := congrArg (Zy a b) he
  rw [Qaz,QgJ,← heq] at hh
  apply hc
  nlinarith
 have ht0 : t ≠ 0 := by
  intro h
  subst t
  rw [Qao] at he
  exact ha (by rw [he,Qaz])
 have ht1 : t ≠ 1 := by
  intro h
  subst t
  rw [QaW] at he
  exact hb (by rw [he,Qaz])
 have hu0 : u ≠ 0 := by
  intro h
  subst u
  rw [Qao] at he
  exact hc (by rw [← he,Qaz])
 have hu1 : u ≠ 1 := by
  intro h
  subst u
  rw [QaW] at he
  exact hd (by rw [← he,Qaz])
 exact ⟨hdet,⟨lt_of_le_of_ne ht.1 ht0.symm,lt_of_le_of_ne ht.2 ht1⟩,
  ⟨lt_of_le_of_ne hu.1 hu0.symm,lt_of_le_of_ne hu.2 hu1⟩⟩
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem Qfz (z a b c : P0) (r : ℝ)
  (ha : Qg (a-z)=r^2) (hb : Qg (b-z)=r^2)
  (hc : Qg (c-z)=r^2) (hab : a ≠ b)
  (hd : Xf (b-a) (c-a)=0) : c=a ∨ c=b := by
 have hlen := Qd7 (b-a) (sub_ne_zero.mpr (Ne.symm hab))
 let t := Qc1 (b-a) (c-a)/Qg (b-a)
 have hp : c-a=t • (b-a) := QaK (b-a) (c-a)
  (sub_ne_zero.mpr (Ne.symm hab)) hd
 have hba : (a-z)+(b-a)=b-z := by abel
 have hca : c-z=(a-z)+t • (b-a) := by rw [← hp]; abel
 have h₁ := Qej (a-z) (b-a) 1
 simp only [one_smul,hba,ha,hb,one_pow,one_mul] at h₁
 rw [hca,Qej,ha] at hc
 have hh : t*(t-1)*Qg (b-a)=0 := by linear_combination hc+t*h₁
 have ht := (mul_eq_zero.mp hh).resolve_right (ne_of_gt hlen)
 rcases mul_eq_zero.mp ht with ht | ht
 ·left
  rw [ht,zero_smul] at hp
  exact sub_eq_zero.mp hp
 ·right
  have ht1 : t=1 := sub_eq_zero.mp ht
  rw [ht1,one_smul] at hp
  exact sub_left_injective hp
theorem QaL (z a b c : P0) (r : ℝ)
  (ha : Qg (a-z)=r^2) (hb : Qg (b-z)=r^2)
  (hc : Qg (c-z)=r^2) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
  Zy a b c ≠ 0 := by
 intro hd
 exact (Qfz z a b c r ha hb hc hab hd).elim
  (fun h => hac h.symm) (fun h => hbc h.symm)
theorem Qcx (z a b c d : P0) (r : ℝ)
  (ha : Qg (a-z)=r^2) (hb : Qg (b-z)=r^2)
  (hc : Qg (c-z)=r^2) (hd : Qg (d-z)=r^2)
  (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
  QaY a b c d := by
 exact Qcl a b c d
  (QaL z c d a r hc hd ha hcd hac.symm had.symm)
  (QaL z c d b r hc hd hb hcd hbc.symm hbd.symm)
  (QaL z a b c r ha hb hc hab hac hbc)
  (QaL z a b d r ha hb hd hab had hbd)
theorem Qb6 (z a b : P0) (r : ℝ)
  (ha : Qg (a-z)=r^2) (hb : Qg (b-z)=r^2)
  (hab : a ≠ b) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
  Qg (Qo a b t-z) < r^2 := by
 have he : Qg (Qo a b t-z)=
   (1-t)*Qg (a-z)+t*Qg (b-z)-t*(1-t)*Qg (b-a) := by
  dsimp [Qg,Qo]
  ring
 have hp := mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2))
  (Qd7 (b-a) (sub_ne_zero.mpr hab.symm))
 rw [he,ha,hb]
 linarith
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qa
variable {m n : ℕ} {D : Qc m n}
abbrev Qv (C : Qa D) :=
 (e : QS m n) × {i : Fin (C.count e+1) // 0 < i.val ∧ i.val < C.count e}
def Qn (C : Qa D) (p : C.Qv) : Xh D :=
 ⟨D.edge p.1 (C.node p.1 p.2.val),C.QdO p.1 p.2.val⟩
def Z1 (C : Qa D) (p : C.Qv) : C.Xm :=
 ⟨p.1,⟨p.2.val.val-1,by have h := p.2.property; omega⟩⟩
def QaO (C : Qa D) (p : C.Qv) : C.Xm :=
 ⟨p.1,⟨p.2.val.val,p.2.property.2⟩⟩
def QC (C : Qa D) (p : C.Qv) : C.Port := (C.Z1 p,true)
def QD (C : Qa D) (p : C.Qv) : C.Port := (C.QaO p,false)
theorem Qdf (C : Qa D) (p : C.Qv) :
  (C.Z1 p).2.succ=p.2.val := by
 apply Fin.ext
 change p.2.val.val-1+1=p.2.val.val
 have h := p.2.property.1
 omega
theorem QbW (C : Qa D) (p : C.Qv) :
  C.Qab (C.QC p)=C.Qn p := by
 apply Subtype.ext
 change D.edge p.1 (C.node p.1 (C.Z1 p).2.succ)=D.edge p.1 (C.node p.1 p.2.val)
 rw [C.Qdf]
theorem QbX (C : Qa D) (p : C.Qv) :
  C.Qab (C.QD p)=C.Qn p := rfl
theorem QdQ (C : Qa D) (p : C.Qv) :
  C.Qj (C.QC p)=D.edge p.1 (C.XD p.1 p.2.val).enter := by
 change D.edge p.1 (C.XD p.1 (C.Z1 p).2.succ).enter=_
 rw [C.Qdf]
theorem QdR (C : Qa D) (p : C.Qv) :
  C.Qj (C.QD p)=D.edge p.1 (C.XD p.1 p.2.val).leave := rfl
theorem Zi (C : Qa D) (p : C.Qv) :
  C.node p.1 p.2.val ∈ Set.Ioo (0 : unitInterval) 1 := by
 constructor
 ·rw [← C.first p.1]
  exact C.increasing p.1 (show (0 : Fin (C.count p.1+1)) < p.2.val from p.2.property.1)
 ·rw [← C.last p.1]
  exact C.increasing p.1 (show p.2.val < Fin.last (C.count p.1) from p.2.property.2)
theorem Wr (C : Qa D) (p : C.Qv) :
  (C.Qn p).val ∈ C0 D.toX0 := by
 have hm := (C.Qn p).property
 rcases hm with ⟨v,hv⟩ | hcross
 ·exact False.elim (D.interior_avoids_vertices p.1 (C.node p.1 p.2.val)
   (C.Zi p) v hv.symm)
 ·exact hcross
def Qy (C : Qa D) (p : C.Qv) :
  Path (C.Qj (C.QC p)) (C.Qj (C.QD p)) :=
 Path.segment _ _
theorem Qcq (C : Qa D) (p : C.Qv) :
  Function.Injective (C.Qy p) := by
 apply Path.segment_injective_of_ne
 intro he
 rw [C.QdQ,C.QdR] at he
 exact (C.XD p.1 p.2.val).QcN.ne (D.edge_injective p.1 he)
end Y.Qa
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qa
variable {m n : ℕ} {D : Qc m n}
theorem QZ (C : Qa D) (p q : C.Qv)
  (he : p.1=q.1) (hm : C.Qn p=C.Qn q) : p=q := by
 rcases p with ⟨e,i⟩
 rcases q with ⟨f,j⟩
 change e=f at he
 subst f
 congr 1
 apply Subtype.ext
 exact (C.increasing e).injective (D.edge_injective e (congrArg Subtype.val hm))
theorem QcA (C : Qa D) : Function.Injective C.QC := by
 intro p q he
 apply C.QZ p q (congrArg (fun x : C.Port => x.1.1) he)
 have hh := congrArg C.Qab he
 simpa only [C.QbW] using hh
theorem QcB (C : Qa D) : Function.Injective C.QD := by
 intro p q he
 apply C.QZ p q (congrArg (fun x : C.Port => x.1.1) he)
 have hh := congrArg C.Qab he
 simpa only [C.QbX] using hh
theorem Xt (C : Qa D) (p q : C.Qv) :
  C.QC p ≠ C.QD q := by
 intro he
 have hh : true=false := congrArg Prod.snd he
 cases hh
theorem XG (C : Qa D) (p : C.Qv) :
  Qg (C.Qj (C.QC p)-(C.Qn p).val)=C.radius^2 := by
 simpa only [C.QbW] using C.ZH (C.QC p)
theorem XH (C : Qa D) (p : C.Qv) :
  Qg (C.Qj (C.QD p)-(C.Qn p).val)=C.radius^2 := by
 simpa only [C.QbX] using C.ZH (C.QD p)
theorem Zk (C : Qa D) (p q : C.Qv)
  (hpq : p ≠ q) (hm : C.Qn p=C.Qn q) :
  QaY (C.Qj (C.QC p)) (C.Qj (C.QD p))
   (C.Qj (C.QC q)) (C.Qj (C.QD q)) := by
 apply Qcx (C.Qn p).val _ _ _ _ C.radius
 ·exact C.XG p
 ·exact C.XH p
 ·simpa only [hm] using C.XG q
 ·simpa only [hm] using C.XH q
 ·exact C.Q7.ne (C.Xt p p)
 ·exact C.Q7.ne (C.Xt q q)
 ·exact C.Q7.ne (C.QcA.ne hpq)
 ·exact C.Q7.ne (C.Xt p q)
 ·exact C.Q7.ne (Ne.symm (C.Xt q p))
 ·exact C.Q7.ne (C.QcB.ne hpq)
theorem Qbc (C : Qa D) (p q r : C.Qv)
  (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
  (hpqM : C.Qn p=C.Qn q) (hprM : C.Qn p=C.Qn r) : False := by
 have heq : p.1 ≠ q.1 := fun he => hpq (C.QZ p q he hpqM)
 have her : p.1 ≠ r.1 := fun he => hpr (C.QZ p r he hprM)
 have hqrM : C.Qn q=C.Qn r := hpqM.symm.trans hprM
 have hfr : q.1 ≠ r.1 := fun he => hqr (C.QZ q r he hqrM)
 have hp : (C.Qn p).val ∈ E0 D.toX0 p.1 :=
  ⟨C.node p.1 p.2.val,C.Zi p,rfl⟩
 have hq : (C.Qn p).val ∈ E0 D.toX0 q.1 := by
  rw [hpqM]
  exact ⟨C.node q.1 q.2.val,C.Zi q,rfl⟩
 have hr : (C.Qn p).val ∈ E0 D.toX0 r.1 := by
  rw [hprM]
  exact ⟨C.node r.1 r.2.val,C.Zi r,rfl⟩
 have hmem : (C.Qn p).val ∈ E0 D.toX0 p.1 ∩
   E0 D.toX0 q.1 ∩ E0 D.toX0 r.1 := ⟨⟨hp,hq⟩,hr⟩
 rw [D.no_triples p.1 q.1 r.1 heq her hfr] at hmem
 exact hmem
end Y.Qa
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem Qdg (v a b : P0) (hd : Xf (a-v) (b-v) ≠ 0)
  {x : P0} (ha : x ∈ segment ℝ v a) (hb : x ∈ segment ℝ v b) : x=v := by
 rw [← Path.range_segment] at ha hb
 obtain ⟨s,hs⟩ := ha
 obtain ⟨t,ht⟩ := hb
 have hs' : Qo v a s.val=x := by simpa [Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using hs
 have ht' : Qo v b t.val=x := by simpa [Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using ht
 have hp := Wm v a v b hd s.val t.val 0 0
  (hs'.trans ht'.symm) (by simp)
 rw [hp.1,Qao] at hs'
 exact hs'.symm
theorem QfQ (z v a : P0) (r : ℝ)
  (hv : Qg (v-z) < r^2) (ha : Qg (a-z)=r^2)
  (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
  Qg (Qo v a t-z) < r^2 := by
 have he : Qg (Qo v a t-z)=
   (1-t)*Qg (v-z)+t*Qg (a-z)-t*(1-t)*Qg (a-v) := by
  dsimp [Qg,Qo]
  ring
 have hpos := mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hv)
 have hnon : 0 ≤ t*(1-t)*Qg (a-v) := by
  apply mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2.le))
  dsimp [Qg]
  positivity
 rw [he,ha]
 nlinarith
theorem Qgs {ι : Type*} [Fintype ι] [DecidableEq ι]
  (z : P0) (r : ℝ) (hr : 0 < r) (p : ι → P0) (hp : Function.Injective p)
  (hcircle : ∀ i, Qg (p i-z)=r^2) :
  ∃ v : P0, Qg (v-z) < r^2 ∧
   (∀ i, v ≠ p i) ∧ (∀ i j, i ≠ j → Xf (p i-v) (p j-v) ≠ 0) := by
 classical
 let S := {ij : ι × ι // ij.1 ≠ ij.2}
 obtain ⟨v,hv,havoid⟩ := QfU
  (fun ij : S => p ij.val.1) (fun ij : S => p ij.val.2-p ij.val.1)
  (fun ij => sub_ne_zero.mpr (hp.ne (Ne.symm ij.property))) z (r/3) (by positivity)
 have hinside : Qg (v-z) < r^2 := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff,abs_lt,abs_lt] at hv
  have h₁ := mul_pos (sub_pos.mpr hv.1.2) (show 0 < r/3+(v.1-z.1) by linarith [hv.1.1])
  have h₂ := mul_pos (sub_pos.mpr hv.2.2) (show 0 < r/3+(v.2-z.2) by linarith [hv.2.1])
  change (v.1-z.1)^2+(v.2-z.2)^2 < r^2
  nlinarith [sq_pos_of_pos hr]
 refine ⟨v,hinside,?_,?_⟩
 ·intro i he
  rw [he,hcircle i] at hinside
  exact lt_irrefl _ hinside
 ·intro i j hij
  have he : Xf (p i-v) (p j-v) = -Xf (v-p i) (p j-p i) := by dsimp [Xf]; ring
  rw [he]
  exact neg_ne_zero.mpr (havoid ⟨(i,j),hij⟩)
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qa
variable {m n : ℕ} {D : Qc m n}
def QE (_C : Qa D) (v : QN m n) : Xh D :=
 ⟨D.vertex v,Or.inl ⟨v,rfl⟩⟩
theorem QaC (C : Qa D) : Function.Injective C.QE := by
 intro v w he
 exact D.vertex_injective (congrArg Subtype.val he)
theorem QaP (C : Qa D) (v : QN m n → P0)
  (hv : ∀ i, Qg (v i-D.vertex i) < C.radius^2)
  (i : QN m n) (p : C.Xg (C.QE i)) :
  Function.Injective (Path.segment (v i) (C.Qj p.val)) := by
 apply Path.segment_injective_of_ne
 intro he
 have h := hv i
 have hp : Qg (C.Qj p.val-D.vertex i)=C.radius^2 := C.Ws (C.QE i) p
 rw [he,hp] at h
 exact lt_irrefl _ h
theorem QaZ (C : Qa D) (v : QN m n → P0)
  (hv : ∀ i, Qg (v i-D.vertex i) < C.radius^2)
  (i : QN m n) (p : C.Xg (C.QE i)) (t : unitInterval)
  (ht : t < 1) : Qg ((Path.segment (v i) (C.Qj p.val)) t-D.vertex i) < C.radius^2 := by
 simp only [Path.segment_apply,AffineMap.lineMap_apply_module]
 exact QfQ (D.vertex i) (v i) (C.Qj p.val) C.radius (hv i)
  (C.Ws (C.QE i) p) t.val ⟨t.property.1,ht⟩
end Y.Qa
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem Qch (z a b : P0) (r : ℝ)
  (ha : Qg (a-z)=r^2) (hb : Qg (b-z)=r^2)
  (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
  Qg (Qo a b t-z) ≤ r^2 := by
 have he : Qg (Qo a b t-z)=
   (1-t)*Qg (a-z)+t*Qg (b-z)-t*(1-t)*Qg (b-a) := by
  dsimp [Qg,Qo]
  ring
 have hnon : 0 ≤ t*(1-t)*Qg (b-a) := by
  apply mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  dsimp [Qg]
  positivity
 rw [he,ha,hb]
 linarith
namespace Qa
variable {m n : ℕ} {D : Qc m n}
theorem Xy (C : Qa D) (p : C.Qv) :
  Set.range (C.Qy p) ⊆ QO (C.Qn p).val C.radius := by
 rintro x ⟨t,rfl⟩
 change Qg ((Path.segment _ _) t-(C.Qn p).val) ≤ C.radius^2
 simp only [Path.segment_apply,AffineMap.lineMap_apply_module]
 exact Qch _ _ _ _ (C.XG p) (C.XH p) t.val t.property
theorem ZR (C : Qa D) (p : C.Qv)
  (t : unitInterval) (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
  Qg (C.Qy p t-(C.Qn p).val) < C.radius^2 := by
 change Qg ((Path.segment _ _) t-(C.Qn p).val) < C.radius^2
 simp only [Path.segment_apply,AffineMap.lineMap_apply_module]
 exact Qb6 _ _ _ _ (C.XG p) (C.XH p)
  (C.Q7.ne (C.Xt p p)) t.val ht
theorem ZS (C : Qa D) (p q : C.Qv)
  (hm : C.Qn p ≠ C.Qn q) :
  Disjoint (Set.range (C.Qy p)) (Set.range (C.Qy q)) :=
 (C.XQ _ _ hm).mono (C.Xy p) (C.Xy q)
theorem Qbt (C : Qa D) (p : C.Port) (x : Xh D)
  (hx : C.Qab p ≠ x) : C.radius^2 < Qg (C.Qj p-x.val) := by
 apply lt_of_not_ge
 intro hh
 have hp : C.Qj p ∈ QO (C.Qab p).val C.radius := (C.ZH p).le
 exact Set.disjoint_left.mp (C.XQ _ _ hx) hp hh
theorem WT (C : Qa D) (p : C.Port) (x : Xh D) :
  C.radius^2 ≤ Qg (C.Qj p-x.val) := by
 by_cases he : C.Qab p=x
 ·have hp := C.ZH p
  rw [he] at hp
  exact hp.ge
 ·exact (C.Qbt p x he).le
theorem Zm (C : Qa D) (p : C.Qv)
  (v : QN m n) :
  Disjoint (Set.range (C.Qy p)) (QO (D.vertex v) C.radius) := by
 have hn : C.Qn p ≠ C.QE v := by
  intro he
  exact QaN D (C.Qn p).val (C.Wr p) v (congrArg Subtype.val he)
 exact (C.XQ _ _ hn).mono (C.Xy p) Set.Subset.rfl
end Qa
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ} {D : Qc m n}
structure Qe (C : Qa D) where
 chain : ∀ i : C.Xm, Qr Set.univ (C.Zu i) (C.Wv i)
 injective : ∀ i, Function.Injective (chain i).path
 outside : ∀ i t, t ∈ Set.Ioo (0 : unitInterval) 1 →
  (chain i).path t ∈ ZO (fun x : Xh D => x.val) C.radius
 disjoint : ∀ i j, i ≠ j → Disjoint (Set.range (chain i).path) (Set.range (chain j).path)
namespace Qe
variable {C : Qa D}
theorem Wa (E : Qe C) (i : C.Xm) (t : unitInterval)
  (x : Xh D) : C.radius^2 ≤ Qg ((E.chain i).path t-x.val) := by
 by_cases ht0 : t=0
 ·subst t
  rw [(E.chain i).path.source]
  exact C.WT (i,false) x
 by_cases ht1 : t=1
 ·subst t
  rw [(E.chain i).path.target]
  exact C.WT (i,true) x
 exact (E.outside i t ⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm ht0),
  lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht1⟩ x).le
theorem Qdr (E : Qe C) (v : QN m n → P0)
  (hv : ∀ i, Qg (v i-D.vertex i) < C.radius^2)
  (i : C.Xm) (t : unitInterval) (j : QN m n) : (E.chain i).path t ≠ v j := by
 intro he
 have h := E.Wa i t (C.QE j)
 rw [he] at h
 exact (hv j).not_ge h
theorem WC (E : Qe C) (i : C.Xm)
  (t : unitInterval) (x : Xh D)
  (ht : (E.chain i).path t ∈ QO x.val C.radius) : t=0 ∨ t=1 := by
 by_cases h0 : t=0
 ·exact Or.inl h0
 by_cases h1 : t=1
 ·exact Or.inr h1
 have h := E.outside i t ⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm h0),
  lt_of_le_of_ne (show t ≤ 1 from t.property.2) h1⟩ x
 exact False.elim (h.not_ge ht)
end Qe
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qe
variable {m n : ℕ} {D : Qc m n} {C : Qa D}
theorem Qb7 (E : Qe C) (i : C.Xm) (p : C.Qv)
  (s t : unitInterval) (he : (E.chain i).path s=C.Qy p t) : t=0 ∨ t=1 := by
 by_cases ht0 : t=0
 ·exact Or.inl ht0
 by_cases ht1 : t=1
 ·exact Or.inr ht1
 have h := C.ZR p t
  ⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm ht0),
   lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht1⟩
 have hx := E.Wa i s (C.Qn p)
 rw [he] at hx
 exact False.elim (h.not_ge hx)
theorem Wb (E : Qe C) (i : C.Xm) (p : C.Qv)
  (s t : unitInterval) (he : (E.chain i).path s=C.Qy p t) :
  (i=C.Z1 p ∧ s=1 ∧ t=0) ∨ (i=C.QaO p ∧ s=0 ∧ t=1) := by
 have hs := E.WC i s (C.Qn p) (by
  rw [he]
  exact C.Xy p ⟨t,rfl⟩)
 have ht := E.Qb7 i p s t he
 rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
 ·simp only [Path.source] at he
  have hp : (i,false)=C.QC p := C.Q7 he
  have hh : false=true := congrArg Prod.snd hp
  cases hh
 ·simp only [Path.source,Path.target] at he
  have hp : (i,false)=C.QD p := C.Q7 he
  exact Or.inr ⟨congrArg Prod.fst hp,rfl,rfl⟩
 ·simp only [Path.source,Path.target] at he
  have hp : (i,true)=C.QC p := C.Q7 he
  exact Or.inl ⟨congrArg Prod.fst hp,rfl,rfl⟩
 ·simp only [Path.target] at he
  have hp : (i,true)=C.QD p := C.Q7 he
  have hh : true=false := congrArg Prod.snd hp
  cases hh
end Y.Qe
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qa
variable {m n : ℕ} {D : Qc m n}
def Qbu (C : Qa D) (e : QS m n) : C.Xm :=
 ⟨e,⟨0,C.count_pos e⟩⟩
def Qa0 (C : Qa D) (e : QS m n) : C.Xm :=
 ⟨e,⟨C.count e-1,by have h := C.count_pos e; omega⟩⟩
theorem Qgt (C : Qa D) (e : QS m n) :
  (C.Qa0 e).2.succ=Fin.last (C.count e) := by
 apply Fin.ext
 have h := C.count_pos e
 change C.count e-1+1=C.count e
 omega
theorem QfY (C : Qa D) (e : QS m n) :
  C.QbG (C.Qbu e)=C.QE (.inl e.1) := by
 apply Subtype.ext
 change D.edge e (C.node e 0)=D.vertex (.inl e.1)
 rw [C.first,Path.source]
theorem Qgu (C : Qa D) (e : QS m n) :
  C.Qcw (C.Qa0 e)=C.QE (.inr e.2) := by
 apply Subtype.ext
 change D.edge e (C.node e (C.Qa0 e).2.succ)=D.vertex (.inr e.2)
 rw [C.Qgt,C.last,Path.target]
def Wd (C : Qa D) (e : QS m n) : C.Xg (C.QE (.inl e.1)) :=
 ⟨(C.Qbu e,false),C.QfY e⟩
def WE (C : Qa D) (e : QS m n) : C.Xg (C.QE (.inr e.2)) :=
 ⟨(C.Qa0 e,true),C.Qgu e⟩
end Y.Qa
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qa
variable {m n : ℕ} {D : Qc m n}
def Xd (C : Qa D) (e : QS m n) (i : ℕ) : C.Xm :=
 ⟨e,⟨min i (C.count e-1),by have h := C.count_pos e; omega⟩⟩
theorem QcO (C : Qa D) (e : QS m n) (i : ℕ)
  (hi : i < C.count e) : (C.Xd e i).2.val=i := by
 change min i (C.count e-1)=i
 omega
theorem Qbv (C : Qa D) (e : QS m n) (i j : ℕ)
  (hi : i < C.count e) (hj : j < C.count e)
  (h : C.Xd e i=C.Xd e j) : i=j := by
 have hh := congrArg (fun p : C.Xm => p.2.val) h
 simpa only [C.QcO e i hi,C.QcO e j hj] using hh
theorem QeD (C : Qa D) (e : QS m n) :
  C.Xd e 0=C.Qbu e := by
 simp [Xd,Qbu]
theorem Qe8 (C : Qa D) (e : QS m n) :
  C.Xd e (C.count e-1)=C.Qa0 e := by
 simp [Xd,Qa0]
def Xp (C : Qa D) (e : QS m n) (j : ℕ)
  (hj : j+1 < C.count e) : C.Qv :=
 ⟨e,⟨⟨j+1,by omega⟩,⟨Nat.succ_pos j,hj⟩⟩⟩
theorem Qa1 (C : Qa D) (e : QS m n)
  (j : ℕ) (hj : j+1 < C.count e) :
  C.Z1 (C.Xp e j hj)=C.Xd e j := by
 unfold Z1 Xp Xd
 congr 1
 apply Fin.ext
 change j+1-1=min j (C.count e-1)
 omega
theorem Qa2 (C : Qa D) (e : QS m n)
  (j : ℕ) (hj : j+1 < C.count e) :
  C.QaO (C.Xp e j hj)=C.Xd e (j+1) := by
 unfold QaO Xp Xd
 congr 1
 apply Fin.ext
 change j+1=min (j+1) (C.count e-1)
 omega
theorem QeE (C : Qa D) (e : QS m n) (i j : ℕ)
  (hi : i+1 < C.count e) (hj : j+1 < C.count e)
  (h : C.Xp e i hi=C.Xp e j hj) : i=j := by
 have hh : i+1=j+1 := congrArg (fun p : C.Qv => p.2.val.val) h
 omega
end Qa
namespace Qe
variable {m n : ℕ} {D : Qc m n} {C : Qa D}
def QcC (E : Qe C) (e : QS m n) (i : ℕ) :
  Path (C.Zu (C.Xd e i)) (C.Wv (C.Xd e i)) :=
 (E.chain (C.Xd e i)).path
def Qbj (C : Qa D) (e : QS m n) (i : ℕ) :
  Path (C.Wv (C.Xd e i)) (C.Zu (C.Xd e (i+1))) := Path.segment _ _
theorem WM (e : QS m n) (j : ℕ) (hj : j+1 < C.count e)
  (t : unitInterval) :
  Qbj C e j t=C.Qy (C.Xp e j hj) t := by
 change (Path.segment _ _ : Path _ _) t=(Path.segment _ _ : Path _ _) t
 have ha : C.Qj (C.QC (C.Xp e j hj))=C.Wv (C.Xd e j) := by
  change C.Wv (C.Z1 (C.Xp e j hj))=_
  rw [C.Qa1]
 have hb : C.Qj (C.QD (C.Xp e j hj))=C.Zu (C.Xd e (j+1)) := by
  change C.Zu (C.QaO (C.Xp e j hj))=_
  rw [C.Qa2]
 simp only [Path.segment_apply,ha,hb]
theorem Wn (e : QS m n) (j : ℕ) (hj : j+1 < C.count e) :
  Set.range (Qbj C e j)=Set.range (C.Qy (C.Xp e j hj)) := by
 congr 1
 funext t
 exact WM e j hj t
def Zd (E : Qe C) (e : QS m n) :
  Path (C.Zu (C.Xd e 0)) (C.Wv (C.Xd e (C.count e-1))) :=
 W2 (fun i => C.Zu (C.Xd e i))
  (fun i => C.Wv (C.Xd e i)) (E.QcC e) (Qbj C e) (C.count e-1)
end Qe
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qe
variable {m n : ℕ} {D : Qc m n} {C : Qa D}
theorem Qc6 (E : Qe C) (e : QS m n) :
  Function.Injective (E.Zd e) := by
 have hc := C.count_pos e
 apply QbZ
 ·intro i hi
  exact E.injective _
 ·intro j hj
  have h := C.Qcq (C.Xp e j (by omega))
  intro s t he
  apply h
  simpa only [WM (C:=C) e j (by omega)] using he
 ·intro i j hi hj hij
  exact E.disjoint _ _ (fun he => hij (C.Qbv e i j (by omega) (by omega) he))
 ·intro i j hi hj hij
  rw [Wn e i (by omega),Wn e j (by omega)]
  apply C.ZS
  intro he
  apply hij
  apply C.QeE e i j
  exact C.QZ _ _ rfl he
 ·intro i j hi hj x hx hy
  obtain ⟨s,hs⟩ := hx
  obtain ⟨t,ht⟩ := hy
  have hbridge := WM (C:=C) e j (by omega) t
  have hm := E.Wb (C.Xd e i)
   (C.Xp e j (by omega)) s t (hs.trans (ht.symm.trans hbridge))
  rcases hm with ⟨he,rfl,rfl⟩ | ⟨he,rfl,rfl⟩
  ·rw [C.Qa1] at he
   have hij := C.Qbv e i j (by omega) (by omega) he
   refine Or.inl ⟨hij,?_⟩
   subst i
   exact hs.symm.trans (E.QcC e j).target
  ·rw [C.Qa2] at he
   have hij := C.Qbv e i (j+1) (by omega) (by omega) he
   refine Or.inr ⟨hij,?_⟩
   subst i
   exact hs.symm.trans (E.QcC e (j+1)).source
theorem XR (E : Qe C) (e : QS m n) (x : P0) :
  x ∈ Set.range (E.Zd e) ↔
   (∃ i : C.Xm, i.1=e ∧ x ∈ Set.range (E.chain i).path) ∨
   (∃ p : C.Qv, p.1=e ∧ x ∈ Set.range (C.Qy p)) := by
 have hc := C.count_pos e
 rw [Zd,Qar]
 constructor
 ·rintro (⟨i,hi,hx⟩ | ⟨j,hj,hx⟩)
  ·exact Or.inl ⟨C.Xd e i,rfl,hx⟩
  ·exact Or.inr ⟨C.Xp e j (by omega),rfl,
    by simpa only [Wn (C:=C) e j (by omega)] using hx⟩
 ·rintro (⟨⟨f,i⟩,he,hx⟩ | ⟨⟨f,⟨j,hj⟩⟩,he,hx⟩)
  ·change f=e at he
   subst f
   refine Or.inl ⟨i.val,by omega,?_⟩
   have heq : C.Xd e i.val=⟨e,i⟩ := by
    unfold Qa.Xd
    congr 1
    apply Fin.ext
    change min i.val (C.count e-1)=i.val
    omega
   change x ∈ Set.range (E.chain (C.Xd e i.val)).path
   rw [heq]
   exact hx
  ·change f=e at he
   subst f
   refine Or.inr ⟨j.val-1,by omega,?_⟩
   rw [Wn e (j.val-1) (by omega)]
   have heq : C.Xp e (j.val-1) (by omega)=⟨e,⟨j,hj⟩⟩ := by
    unfold Qa.Xp
    congr 1
    apply Subtype.ext
    apply Fin.ext
    change j.val-1+1=j.val
    omega
   rw [heq]
   exact hx
end Y.Qe
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qe
variable {m n : ℕ} {D : Qc m n} {C : Qa D}
theorem Zn (E : Qe C)
  (v : QN m n → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (i : C.Xm) (j : QN m n) (p : C.Xg (C.QE j))
  (s t : unitInterval) (he : (E.chain i).path s=(Path.segment (v j) (C.Qj p.val)) t) :
  t=1 ∧ ((s=0 ∧ (i,false)=p.val) ∨ (s=1 ∧ (i,true)=p.val)) := by
 have ht : t=1 := by
  apply le_antisymm (show t ≤ 1 from t.property.2)
  apply le_of_not_gt
  intro ht1
  have hinside := C.QaZ v hv j p t ht1
  have hout := E.Wa i s (C.QE j)
  rw [he] at hout
  exact hinside.not_ge hout
 subst t
 rw [Path.target] at he
 have hs := E.WC i s (C.QE j) (by
  rw [he]
  exact (C.Ws (C.QE j) p).le)
 refine ⟨rfl,?_⟩
 rcases hs with rfl | rfl
 ·rw [Path.source] at he
  exact Or.inl ⟨rfl,C.Q7 he⟩
 ·rw [Path.target] at he
  exact Or.inr ⟨rfl,C.Q7 he⟩
end Y.Qe
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qa
variable {m n : ℕ} {D : Qc m n}
theorem Xn (C : Qa D)
  (v : QN m n → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (j : QN m n) (p : C.Xg (C.QE j)) :
  Set.range (Path.segment (v j) (C.Qj p.val)) ⊆ QO (D.vertex j) C.radius := by
 rintro x ⟨t,rfl⟩
 by_cases ht : t=1
 ·subst t
  rw [Path.target]
  exact (C.Ws (C.QE j) p).le
 ·exact (C.QaZ v hv j p t
   (lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht)).le
theorem ZJ (C : Qa D)
  (v : QN m n → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (j k : QN m n) (hjk : j ≠ k)
  (p : C.Xg (C.QE j)) (q : C.Xg (C.QE k)) :
  Disjoint (Set.range (Path.segment (v j) (C.Qj p.val)))
   (Set.range (Path.segment (v k) (C.Qj q.val))) :=
 (C.XQ _ _ (C.QaC.ne hjk)).mono
  (C.Xn v hv j p) (C.Xn v hv k q)
end Qa
namespace Qe
variable {m n : ℕ} {D : Qc m n} {C : Qa D}
theorem Qbd (E : Qe C)
  (v : QN m n → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (e : QS m n) (j : QN m n) (p : C.Xg (C.QE j))
  (x : P0) (hx : x ∈ Set.range (E.Zd e))
  (hy : x ∈ Set.range (Path.segment (v j) (C.Qj p.val))) : x=C.Qj p.val := by
 rcases (E.XR e x).mp hx with ⟨i,hi,⟨s,hs⟩⟩ | ⟨q,hq,hx⟩
 ·obtain ⟨t,ht⟩ := hy
  have he := E.Zn v hv i j p s t (hs.trans ht.symm)
  rw [he.1,Path.target] at ht
  exact ht.symm
 ·exact False.elim (Set.disjoint_left.mp (C.Zm q j)
   hx (C.Xn v hv j p hy))
def Qam (E : Qe C) (e : QS m n) :
  Path (C.Zu (C.Qbu e)) (C.Wv (C.Qa0 e)) :=
 (E.Zd e).cast (congrArg C.Zu (C.QeD e).symm)
  (congrArg C.Wv (C.Qe8 e).symm)
theorem Qc7 (E : Qe C) (e : QS m n) :
  Set.range (E.Qam e)=Set.range (E.Zd e) := rfl
theorem Qb8 (E : Qe C) (e : QS m n) :
  Function.Injective (E.Qam e) := E.Qc6 e
end Qe
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qe
variable {m n : ℕ} {D : Qc m n} {C : Qa D}
def QbC (C : Qa D) (v : QN m n → P0) (e : QS m n) :
  Path (v (.inl e.1)) (C.Zu (C.Qbu e)) := Path.segment _ _
def Qb9 (C : Qa D) (v : QN m n → P0) (e : QS m n) :
  Path (C.Wv (C.Qa0 e)) (v (.inr e.2)) := (Path.segment _ _).symm
def QI (E : Qe C) (v : QN m n → P0)
  (e : QS m n) : Path (v (.inl e.1)) (v (.inr e.2)) :=
 ((QbC C v e).trans (E.Qam e)).trans (Qb9 C v e)
theorem Qc8 (v : QN m n → P0)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2) (e : QS m n) :
  Function.Injective (QbC C v e) := C.QaP v hv _ (C.Wd e)
theorem Wf (v : QN m n → P0) (e : QS m n) :
  Set.range (Qb9 C v e)=Set.range (Path.segment (v (.inr e.2)) (C.Qj (C.WE e).val)) := by
 exact Path.symm_range _
theorem QdS (v : QN m n → P0)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2) (e : QS m n) :
  Function.Injective (Qb9 C v e) := by
 intro s t he
 have hh := C.QaP v hv _ (C.WE e) he
 have hval := congrArg Subtype.val hh
 apply Subtype.ext
 change 1-s.val=1-t.val at hval
 linarith
theorem Zr (E : Qe C) (v : QN m n → P0)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2) (e : QS m n) :
  Function.Injective (E.QI v e) := by
 have hfirst : Function.Injective ((QbC C v e).trans (E.Qam e)) := by
  apply Qaa _ _ (Qc8 v hv e) (E.Qb8 e)
  intro x hx hy
  exact E.Qbd v hv e _ (C.Wd e) x hy hx
 apply Qaa _ _ hfirst (QdS v hv e)
 intro x hx hy
 rw [Path.trans_range] at hx
 rw [Wf] at hy
 rcases hx with hx | hx
 ·have hd := C.ZJ v hv (.inl e.1) (.inr e.2)
   (by simp) (C.Wd e) (C.WE e)
  exact False.elim (Set.disjoint_left.mp hd hx hy)
 ·exact E.Qbd v hv e _ (C.WE e) x hx hy
theorem W7 (E : Qe C) (v : QN m n → P0)
  (e : QS m n) (x : P0) :
  x ∈ Set.range (E.QI v e) ↔
   (x ∈ Set.range (QbC C v e) ∨
    (∃ i : C.Xm, i.1=e ∧ x ∈ Set.range (E.chain i).path) ∨
    (∃ p : C.Qv, p.1=e ∧ x ∈ Set.range (C.Qy p))) ∨
   x ∈ Set.range (Qb9 C v e) := by
 simp only [QI,Path.trans_range,Set.mem_union,Qc7,E.XR]
end Y.Qe
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qa
variable {m n : ℕ} {D : Qc m n}
theorem QaQ (C : Qa D)
  (v : QN m n → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (j k : QN m n) (p : C.Xg (C.QE j))
  (hk : v k ∈ Set.range (Path.segment (v j) (C.Qj p.val))) : k=j := by
 by_contra hkj
 have hd := C.XQ _ _ (C.QaC.ne (Ne.symm hkj))
 exact Set.disjoint_left.mp hd (C.Xn v hv j p hk) (hv k).le
end Qa
namespace Qe
variable {m n : ℕ} {D : Qc m n} {C : Qa D}
theorem QbQ (E : Qe C) (v : QN m n → P0)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2) (e : QS m n)
  (j : QN m n) : v j ∉ Set.range (E.Zd e) := by
 intro hx
 rcases (E.XR e (v j)).mp hx with ⟨i,hi,⟨t,ht⟩⟩ | ⟨p,hp,hx⟩
 ·exact E.Qdr v hv i t j ht
 ·exact Set.disjoint_left.mp (C.Zm p j) hx (hv j).le
theorem Qcr (E : Qe C) (v : QN m n → P0)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2) (e : QS m n)
  (j : QN m n) (hj : v j ∈ Set.range (E.QI v e)) :
  j=.inl e.1 ∨ j=.inr e.2 := by
 rw [QI,Path.trans_range,Path.trans_range] at hj
 rcases hj with (hj | hj) | hj
 ·exact Or.inl (C.QaQ v hv _ j (C.Wd e) hj)
 ·exact False.elim (E.QbQ v hv e j hj)
 ·rw [Wf] at hj
  exact Or.inr (C.QaQ v hv _ j (C.WE e) hj)
theorem Xq (E : Qe C)
  (v : QN m n → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (e : QS m n) (t : unitInterval) (ht : t ∈ Set.Ioo (0 : unitInterval) 1)
  (j : QN m n) : E.QI v e t ≠ v j := by
 intro he
 rcases E.Qcr v hv e j ⟨t,he⟩ with rfl | rfl
 ·have hh := E.Zr v hv e (he.trans (E.QI v e).source.symm)
  exact ht.1.ne hh.symm
 ·have hh := E.Zr v hv e (he.trans (E.QI v e).target.symm)
  exact ht.2.ne hh
def Xb (E : Qe C) (v : QN m n → P0)
  (hvinj : Function.Injective v) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2) :
  X0 m n where
 vertex := v
 vertex_injective := hvinj
 edge := E.QI v
 edge_injective := E.Zr v hv
 interior_avoids_vertices := E.Xq v hv
end Qe
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qe
variable {m n : ℕ} {D : Qc m n} {C : Qa D}
theorem W8 (E : Qe C) (e : QS m n)
  (i : C.Xm) (x : P0) (hx : x ∈ Set.range (E.Zd e))
  (hy : x ∈ Set.range (E.chain i).path) : e=i.1 := by
 rcases (E.XR e x).mp hx with ⟨j,hj,hx⟩ | ⟨p,hp,hx⟩
 ·have he : j=i := by
   by_contra hji
   exact Set.disjoint_left.mp (E.disjoint j i hji) hx hy
  exact hj.symm.trans (congrArg Sigma.fst he)
 ·obtain ⟨s,hs⟩ := hy
  obtain ⟨t,ht⟩ := hx
  rcases E.Wb i p s t (hs.trans ht.symm) with
   ⟨hi,_,_⟩ | ⟨hi,_,_⟩
  ·exact hp.symm.trans (congrArg Sigma.fst hi).symm
  ·exact hp.symm.trans (congrArg Sigma.fst hi).symm
theorem Qc9 (E : Qe C)
  (v : QN m n → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (e : QS m n) (j : QN m n) (p : C.Xg (C.QE j))
  (x : P0) (hx : x ∈ Set.range (E.Zd e))
  (hy : x ∈ Set.range (Path.segment (v j) (C.Qj p.val))) : e=p.val.1.1 := by
 rcases (E.XR e x).mp hx with ⟨i,hi,⟨s,hs⟩⟩ | ⟨q,hq,hx⟩
 ·obtain ⟨t,ht⟩ := hy
  have hm := E.Zn v hv i j p s t (hs.trans ht.symm)
  rcases hm.2 with ⟨_,he⟩ | ⟨_,he⟩
  ·exact hi.symm.trans (congrArg (fun r : C.Port => r.1.1) he)
  ·exact hi.symm.trans (congrArg (fun r : C.Port => r.1.1) he)
 ·exact False.elim (Set.disjoint_left.mp (C.Zm q j)
   hx (C.Xn v hv j p hy))
theorem Qbw (E : Qe C) (e f : QS m n)
  (hef : e ≠ f) (x : P0) (hx : x ∈ Set.range (E.Zd e))
  (hy : x ∈ Set.range (E.Zd f)) :
  ∃ p q : C.Qv, p.1=e ∧ q.1=f ∧
   x ∈ Set.range (C.Qy p) ∧ x ∈ Set.range (C.Qy q) := by
 have he : ∃ p : C.Qv, p.1=e ∧ x ∈ Set.range (C.Qy p) := by
  rcases (E.XR e x).mp hx with ⟨i,hi,hh⟩ | hh
  ·exact False.elim (hef ((E.W8 f i x hy hh).trans hi).symm)
  ·exact hh
 have hf : ∃ q : C.Qv, q.1=f ∧ x ∈ Set.range (C.Qy q) := by
  rcases (E.XR f x).mp hy with ⟨i,hi,hh⟩ | hh
  ·exact False.elim (hef ((E.W8 e i x hx hh).trans hi))
  ·exact hh
 obtain ⟨p,hp,hxp⟩ := he
 obtain ⟨q,hq,hxq⟩ := hf
 exact ⟨p,q,hp,hq,hxp,hxq⟩
end Y.Qe
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem QaR (a b c d : P0)
  (h : QaY a b c d) :
  (Set.range (Path.segment a b) ∩ Set.range (Path.segment c d)).Subsingleton := by
 intro x hx y hy
 obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := hx
 obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hy
 have hxs : Qo a b s.val=x := by simpa [Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using hs
 have hxt : Qo c d t.val=x := by simpa [Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using ht
 have hyu : Qo a b u.val=y := by simpa [Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using hu
 have hyv : Qo c d v.val=y := by simpa [Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using hv
 have hdet := (h s.val s.property t.val t.property (hxs.trans hxt.symm)).1
 have he := Wm a b c d hdet s.val t.val u.val v.val
  (hxs.trans hxt.symm) (hyu.trans hyv.symm)
 exact hxs.symm.trans ((congrArg (Qo a b) he.1).trans hyu)
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qa
variable {m n : ℕ} {D : Qc m n}
theorem W9 (C : Qa D) (p q r : C.Qv)
  (hpq : p ≠ q) (hpqM : C.Qn p=C.Qn q) (hprM : C.Qn p=C.Qn r) :
  r=p ∨ r=q := by
 by_cases hrp : r=p
 ·exact Or.inl hrp
 by_cases hrq : r=q
 ·exact Or.inr hrq
 exact False.elim (C.Qbc p q r hpq (Ne.symm hrp) (Ne.symm hrq) hpqM hprM)
def Qac (C : Qa D) (w : Xh D) : Set P0 :=
 {x | ∃ p q : C.Qv, p ≠ q ∧ C.Qn p=w ∧ C.Qn q=w ∧
  x ∈ Set.range (C.Qy p) ∧ x ∈ Set.range (C.Qy q)}
theorem Qbl (C : Qa D) (w : Xh D) :
  (C.Qac w).Subsingleton := by
 rintro x ⟨p,q,hpq,hp,hq,hxp,hxq⟩ y ⟨r,s,hrs,hr,hs,hyr,hys⟩
 have hpm : C.Qn p=C.Qn q := hp.trans hq.symm
 have hrpair := C.W9 p q r hpq hpm (hp.trans hr.symm)
 have hspair := C.W9 p q s hpq hpm (hp.trans hs.symm)
 have hunique := QaR _ _ _ _
  (C.Zk p q hpq hpm)
 rcases hrpair with rfl | rfl <;> rcases hspair with rfl | rfl
 ·exact False.elim (hrs rfl)
 ·exact hunique ⟨hxp,hxq⟩ ⟨hyr,hys⟩
 ·exact hunique ⟨hxp,hxq⟩ ⟨hys,hyr⟩
 ·exact False.elim (hrs rfl)
theorem XC (C : Qa D) (p q : C.Qv) {x : P0}
  (hp : x ∈ Set.range (C.Qy p)) (hq : x ∈ Set.range (C.Qy q)) :
  C.Qn p=C.Qn q := by
 by_contra h
 exact Set.disjoint_left.mp (C.ZS p q h) hp hq
def ZD (C : Qa D) : Set P0 :=
 {x | ∃ p q : C.Qv, p ≠ q ∧ x ∈ Set.range (C.Qy p) ∧ x ∈ Set.range (C.Qy q)}
theorem Xv (C : Qa D) {x : P0} (hx : x ∈ C.ZD) :
  ∃ w : Xh D, w.val ∈ C0 D.toX0 ∧ x ∈ C.Qac w := by
 obtain ⟨p,q,hpq,hp,hq⟩ := hx
 refine ⟨C.Qn p,C.Wr p,p,q,hpq,rfl,?_,hp,hq⟩
 exact (C.XC p q hp hq).symm
end Y.Qa
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qa
open scoped Classical
variable {m n : ℕ} {D : Qc m n}
def XP (C : Qa D) (x : P0) : P0 :=
 if hx : x ∈ C.ZD then (C.Xv hx).choose.val else 0
theorem Qaf (C : Qa D) :
  Set.MapsTo C.XP C.ZD (C0 D.toX0) := by
 intro x hx
 have hh := (C.Xv hx).choose_spec.1
 simpa only [XP,dif_pos hx] using hh
theorem Qas (C : Qa D) :
  Set.InjOn C.XP C.ZD := by
 intro x hx y hy he
 let w : Xh D := (C.Xv hx).choose
 let v : Xh D := (C.Xv hy).choose
 have hwx : x ∈ C.Qac w := (C.Xv hx).choose_spec.2
 have hvy : y ∈ C.Qac v := (C.Xv hy).choose_spec.2
 have hvw : w=v := by
  apply Subtype.ext
  simpa only [XP,dif_pos hx,dif_pos hy] using he
 rw [← hvw] at hvy
 exact (C.Qbl w) hwx hvy
theorem QbL (C : Qa D) : C.ZD.Finite :=
 Set.Finite.of_injOn C.Qaf C.Qas D.crossings_finite
end Y.Qa
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qa
variable {m n : ℕ} {D : Qc m n}
theorem Qa3 (C : Qa D)
  (v : QN m n → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
  (j k : QN m n) (p : C.Xg (C.QE j)) (q : C.Xg (C.QE k))
  (hpq : p.val ≠ q.val) (x : P0)
  (hx : x ∈ Set.range (Path.segment (v j) (C.Qj p.val)))
  (hy : x ∈ Set.range (Path.segment (v k) (C.Qj q.val))) : x=v j := by
 by_cases hjk : j=k
 ·subst k
  exact Qdg _ _ _ (hdet j p q (fun he => hpq (congrArg Subtype.val he)))
   (by simpa only [Path.range_segment] using hx) (by simpa only [Path.range_segment] using hy)
 ·exact False.elim (Set.disjoint_left.mp (C.ZJ v hv j k hjk p q) hx hy)
end Qa
namespace Qe
variable {m n : ℕ} {D : Qc m n} {C : Qa D}
theorem QaG (E : Qe C)
  (v : QN m n → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
  (e : QS m n) (j : QN m n) (p : C.Xg (C.QE j))
  (hep : e ≠ p.val.1.1) (x : P0) (hx : x ∈ Set.range (E.QI v e))
  (hy : x ∈ Set.range (Path.segment (v j) (C.Qj p.val))) : x=v j := by
 rw [QI,Path.trans_range,Path.trans_range] at hx
 rcases hx with (hx | hx) | hx
 ·exact C.Qa3 v hv hdet j _ p (C.Wd e)
   (fun he => hep (congrArg (fun r : C.Port => r.1.1) he).symm) x hy hx
 ·exact False.elim (hep (E.Qc9 v hv e j p x hx hy))
 ·rw [Wf] at hx
  exact C.Qa3 v hv hdet j _ p (C.WE e)
   (fun he => hep (congrArg (fun r : C.Port => r.1.1) he).symm) x hy hx
theorem XT (E : Qe C)
  (v : QN m n → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
  (e f : QS m n) (hef : e ≠ f) (x : P0)
  (havoid : ∀ j, x ≠ v j) (hx : x ∈ Set.range (E.QI v e))
  (hy : x ∈ Set.range (E.QI v f)) :
  ∃ p q : C.Qv, p.1=e ∧ q.1=f ∧
   x ∈ Set.range (C.Qy p) ∧ x ∈ Set.range (C.Qy q) := by
 have hm (a b : QS m n) (hab : a ≠ b)
   (ha : x ∈ Set.range (E.QI v a)) (hb : x ∈ Set.range (E.QI v b)) :
   x ∈ Set.range (E.Zd a) := by
  rw [QI,Path.trans_range,Path.trans_range] at ha
  rcases ha with (ha | ha) | ha
  ·exact False.elim (havoid _ (E.QaG v hv hdet b _ (C.Wd a)
    (Ne.symm hab) x hb ha))
  ·exact ha
  ·rw [Wf] at ha
   exact False.elim (havoid _ (E.QaG v hv hdet b _ (C.WE a)
    (Ne.symm hab) x hb ha))
 exact E.Qbw e f hef x (hm e f hef hx hy) (hm f e (Ne.symm hef) hy hx)
theorem WA (E : Qe C)
  (v : QN m n → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0) :
  C0 (E.Xb v hvinj hv) ⊆ C.ZD := by
 rintro x ⟨e,f,hef,⟨s,hs,he⟩,⟨t,ht,hf⟩⟩
 obtain ⟨p,q,hp,hq,hxp,hxq⟩ := E.XT v hv hdet e f hef x
  (fun j heq => E.Xq v hv e s hs j (he.trans heq))
  ⟨s,he⟩ ⟨t,hf⟩
 exact ⟨p,q,(fun heq => hef (hp.symm.trans ((congrArg Sigma.fst heq).trans hq))),hxp,hxq⟩
theorem Qag (E : Qe C)
  (v : QN m n → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0) :
  (C0 (E.Xb v hvinj hv)).Finite :=
 C.QbL.subset (E.WA v hvinj hv hdet)
end Qe
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qe
variable {m n : ℕ} {D : Qc m n} {C : Qa D}
theorem Qda (E : Qe C)
  (v : QN m n → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
  (e f g : QS m n) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
  E0 (E.Xb v hvinj hv) e ∩
   E0 (E.Xb v hvinj hv) f ∩
   E0 (E.Xb v hvinj hv) g=∅ := by
 apply Set.eq_empty_iff_forall_notMem.mpr
 rintro x ⟨⟨⟨s,hs,he⟩,⟨t,ht,hf⟩⟩,⟨u,hu,hg⟩⟩
 have ha : ∀ j, x ≠ v j := fun j heq =>
  E.Xq v hv e s hs j (he.trans heq)
 obtain ⟨p,q,hp,hq,hxp,hxq⟩ := E.XT v hv hdet e f hef x ha ⟨s,he⟩ ⟨t,hf⟩
 obtain ⟨r,z,hr,hz,hxr,hxz⟩ := E.XT v hv hdet e g heg x ha ⟨s,he⟩ ⟨u,hg⟩
 apply C.Qbc p q z
 ·intro heq
  exact hef (hp.symm.trans ((congrArg Sigma.fst heq).trans hq))
 ·intro heq
  exact heg (hp.symm.trans ((congrArg Sigma.fst heq).trans hz))
 ·intro heq
  exact hfg (hq.symm.trans ((congrArg Sigma.fst heq).trans hz))
 ·exact C.XC p q hxp hxq
 ·exact C.XC p z hxp hxz
end Y.Qe
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qa
variable {m n : ℕ} {D : Qc m n}
def QW (C : Qa D) (p : C.Qv) : Set P0 :=
 {x | Qg (x-(C.Qn p).val) < C.radius^2}
theorem Qci (C : Qa D) (p : C.Qv) : IsOpen (C.QW p) := by
 apply isOpen_lt _ continuous_const
 unfold Qg
 fun_prop
theorem WB (C : Qa D) (p : C.Qv) :
  C.QW p ⊆ QO (C.Qn p).val C.radius := by
 intro x hx
 exact (show Qg (x-(C.Qn p).val) < C.radius^2 from hx).le
theorem XE (C : Qa D) (p : C.Qv)
  (j : QN m n) :
  Disjoint (C.QW p) (QO (D.vertex j) C.radius) := by
 have hn : C.Qn p ≠ C.QE j := by
  intro he
  exact QaN D (C.Qn p).val (C.Wr p) j (congrArg Subtype.val he)
 exact (C.XQ _ _ hn).mono (C.WB p) Set.Subset.rfl
theorem QaM (C : Qa D) (p : C.Qv)
  (x : P0) (hx : x ∈ C.QW p) :
  x ∈ Set.range (C.Qy p) ↔
   x ∈ XF (C.Qj (C.QC p)) (C.Qj (C.QD p)) := by
 constructor
 ·rintro ⟨t,ht⟩
  have ht0 : t ≠ 0 := by
   intro he
   subst t
   rw [Path.source] at ht
   change Qg (x-(C.Qn p).val) < C.radius^2 at hx
   rw [← ht,C.XG] at hx
   exact lt_irrefl _ hx
  have ht1 : t ≠ 1 := by
   intro he
   subst t
   rw [Path.target] at ht
   change Qg (x-(C.Qn p).val) < C.radius^2 at hx
   rw [← ht,C.XH] at hx
   exact lt_irrefl _ hx
  refine ⟨t.val,⟨?_,?_⟩,?_⟩
  ·exact lt_of_le_of_ne t.property.1 (fun he => ht0 (Subtype.ext he.symm))
  ·exact lt_of_le_of_ne t.property.2 (fun he => ht1 (Subtype.ext he))
  ·simpa only [Qy,Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using ht
 ·rintro ⟨t,ht,he⟩
  refine ⟨⟨t,ht.1.le,ht.2.le⟩,?_⟩
  simpa only [Qy,Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using he
end Qa
namespace Qe
variable {m n : ℕ} {D : Qc m n} {C : Qa D}
theorem ZL (E : Qe C)
  (v : QN m n → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (p : C.Qv) (x : P0) (hx : x ∈ C.QW p) :
  x ∈ Set.range (E.QI v p.1) ↔ x ∈ Set.range (C.Qy p) := by
 constructor
 ·intro he
  rcases (E.W7 v p.1 x).mp he with (he | ⟨i,hi,he⟩ | ⟨q,hq,he⟩) | he
  ·exact False.elim (Set.disjoint_left.mp (C.XE p _)
    hx (C.Xn v hv _ (C.Wd p.1) he))
  ·obtain ⟨t,rfl⟩ := he
   exact False.elim (hx.not_ge (E.Wa i t (C.Qn p)))
  ·have hm : C.Qn q=C.Qn p := by
    by_contra hn
    exact Set.disjoint_left.mp (C.XQ _ _ hn)
     (C.Xy q he) (C.WB p hx)
   have hqp := C.QZ q p hq hm
   exact hqp ▸ he
  ·rw [Wf] at he
   exact False.elim (Set.disjoint_left.mp (C.XE p _)
    hx (C.Xn v hv _ (C.WE p.1) he))
 ·intro he
  apply (E.W7 v p.1 x).mpr
  exact Or.inl (Or.inr (Or.inr ⟨p,rfl,he⟩))
theorem ZM (E : Qe C)
  (v : QN m n → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (p : C.Qv) (x : P0) (hx : x ∈ C.QW p) :
  x ∈ E0 (E.Xb v hvinj hv) p.1 ↔
   x ∈ XF (C.Qj (C.QC p)) (C.Qj (C.QD p)) := by
 have havoid : ∀ j, x ≠ v j := by
  intro j he
  exact Set.disjoint_left.mp (C.XE p j) hx (he.symm ▸ (hv j).le)
 rw [← C.QaM p x hx,← E.ZL v hv p x hx]
 constructor
 ·rintro ⟨t,ht,he⟩
  exact ⟨t,he⟩
 ·rintro ⟨t,he⟩
  have ht0 : t ≠ 0 := by
   intro ht
   subst t
   rw [Path.source] at he
   exact havoid _ he.symm
  have ht1 : t ≠ 1 := by
   intro ht
   subst t
   rw [Path.target] at he
   exact havoid _ he.symm
  exact ⟨t,⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm ht0),
   lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht1⟩,he⟩
end Qe
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qa
variable {m n : ℕ} {D : Y0 m n}
end Y.Qa
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ} {D : Y0 m n}
end Y
end
end Qt
end
section
namespace Qt
namespace Y
theorem Qhc {V : Type*} {G : SimpleGraph V} {a b : V}
  (p : G.Walk a b) (d : G.Dart) (hd : d ∈ p.darts) :
  ∃ i : ℕ, i < p.length ∧ d.fst=p.getVert i ∧ d.snd=p.getVert (i+1) := by
 obtain ⟨i,hi⟩ := List.mem_iff_get.mp hd
 have he := SimpleGraph.Walk.darts_getElem_eq_getVert (p:=p) i.val i.isLt
 have hd' := hi.symm.trans he
 refine ⟨i.val,by simpa only [p.length_darts] using i.isLt,?_,?_⟩
 ·exact congrArg (fun r : G.Dart => r.fst) hd'
 ·exact congrArg (fun r : G.Dart => r.snd) hd'
end Y
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem QaD (v : ℕ → P0) :
  (k : ℕ) → ∀ i, i < k → segment ℝ (v i) (v (i+1)) ⊆ Set.range (Xj v k)
 | 0, i, hi => by omega
 | 1, i, hi => by
  have he : i=0 := by omega
  subst i
  rw [Xj,Path.range_segment]
 | k+2, i, hi => by
  rw [Xj,Path.trans_range]
  by_cases hin : i < k+1
  ·exact (QaD v (k+1) i hin).trans Set.subset_union_left
  ·have he : i=k+1 := by omega
   subst i
   rw [Path.range_segment]
   exact Set.subset_union_right
theorem QeY {V : Type*} {G : SimpleGraph V} (pos : V → P0)
  {a b : V} (p : G.Walk a b) (d : G.Dart) (hd : d ∈ p.darts) :
  segment ℝ (pos d.fst) (pos d.snd) ⊆ Set.range (QG pos p) := by
 obtain ⟨i,hi,hfst,hsnd⟩ := Qhc p d hd
 rw [hfst,hsnd]
 exact QaD (fun i => pos (p.getVert i)) p.length i hi
theorem Qh7 {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
  (i : ℕ) (hi : i < p.length) :
  ∃ d : G.Dart, d ∈ p.darts ∧ d.fst=p.getVert i ∧ d.snd=p.getVert (i+1) := by
 have hi' : i < p.darts.length := by simpa only [p.length_darts] using hi
 refine ⟨p.darts[i],List.getElem_mem hi',?_,?_⟩
 ·rw [SimpleGraph.Walk.darts_getElem_eq_getVert]
 ·rw [SimpleGraph.Walk.darts_getElem_eq_getVert]
theorem QcP {V : Type*} {G : SimpleGraph V}
  (pos : V → P0) {a b : V} (p q : G.Walk a b) (hd : q.darts ⊆ p.darts) :
  Set.range (QG pos q) ⊆ Set.range (QG pos p) := by
 intro x hx
 by_cases hq : q.length=0
 ·change x ∈ Set.range (Xj (fun i => pos (q.getVert i)) q.length) at hx
  rw [hq] at hx
  obtain ⟨t,ht⟩ := hx
  have he : x=pos a := by simpa [Xj,q.getVert_zero] using ht.symm
  exact ⟨0,(QG pos p).source.trans he.symm⟩
 ·obtain ⟨i,hi,hxi⟩ := WS (fun i => pos (q.getVert i)) q.length (by omega) x hx
  obtain ⟨d,hdq,hfst,hsnd⟩ := Qh7 q i hi
  apply QeY pos p d (hd hdq)
  simpa only [hfst,hsnd] using hxi
theorem Qb1 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  (pos : V → P0) {a b : V} (p : G.Walk a b) :
  Set.range (QG pos p.bypass) ⊆ Set.range (QG pos p) :=
 QcP pos p p.bypass p.darts_bypass_subset_darts
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
def Qbe (G : SimpleGraph P0) (U : Set P0) : SimpleGraph P0 where
 Adj := fun a b => G.Adj a b ∧ Disjoint (segment ℝ a b) U
 symm := ⟨by
  intro a b h
  exact ⟨h.1.symm,by simpa only [segment_symm] using h.2⟩⟩
 loopless := ⟨by intro a h; exact G.loopless.irrefl a h.1⟩
theorem Qcn {G : SimpleGraph P0} {a b : P0}
  (p : G.Walk a b) (u v : P0) (huv : s(u,v) ∈ p.edges) :
  segment ℝ u v ⊆ Set.range (QG id p) := by
 obtain ⟨i,hi,he⟩ := (p.mk_mem_edges_iff_exists).mp huv
 have hpiece := QaD (fun i => p.getVert i) p.length i hi
 change segment ℝ u v ⊆ Set.range (Xj (fun i => p.getVert i) p.length)
 rcases Sym2.eq_iff.mp he with ⟨h0,h1⟩ | ⟨h0,h1⟩
 ·simpa only [h0,h1] using hpiece
 ·simpa only [h0,h1,segment_symm] using hpiece
def Zq {G : SimpleGraph P0} {a b : P0} (p : G.Walk a b)
  (U : Set P0) (h : Disjoint (Set.range (QG id p)) U) :
  (Qbe G U).Walk a b :=
 p.transfer (Qbe G U) (by
  intro e
  induction e using Sym2.inductionOn with
  | _ u v =>
   intro huv
   exact ⟨p.adj_of_mem_edges huv,h.mono_left (Qcn p u v huv)⟩)
theorem Qgc {G : SimpleGraph P0} {a b : P0} (p : G.Walk a b)
  (U : Set P0) (h : Disjoint (Set.range (QG id p)) U) (i : ℕ) :
  (Zq p U h).getVert i=p.getVert i := by
 have hlen : (Zq p U h).length=p.length := by
  simp only [Zq,SimpleGraph.Walk.length_transfer]
 have hsupport : (Zq p U h).support=p.support := by
  simp only [Zq,SimpleGraph.Walk.support_transfer]
 by_cases hi : i ≤ p.length
 ·have hi' : i ≤ (Zq p U h).length := by rw [hlen]; exact hi
  rw [SimpleGraph.Walk.getVert_eq_support_getElem _ hi',p.getVert_eq_support_getElem hi]
  simp only [hsupport]
 ·rw [SimpleGraph.Walk.getVert_of_length_le _ (by
   rw [hlen]
   omega),p.getVert_of_length_le (by omega)]
theorem Qgv {G : SimpleGraph P0} {a b : P0} (p : G.Walk a b)
  (U : Set P0) (h : Disjoint (Set.range (QG id p)) U) :
  (Zq p U h).length=p.length := by
 simp only [Zq,SimpleGraph.Walk.length_transfer]
theorem Qd4 {G : SimpleGraph P0} {a b : P0} (p : G.Walk a b)
  (U : Set P0) (h : Disjoint (Set.range (QG id p)) U) :
  Set.range (QG id (Zq p U h))=Set.range (QG id p) := by
 change Set.range (Xj (fun i => (Zq p U h).getVert i)
  (Zq p U h).length)=Set.range (Xj (fun i => p.getVert i) p.length)
 have hf : (fun i => (Zq p U h).getVert i)=(fun i => p.getVert i) :=
  funext (Qgc p U h)
 exact congrArg₂ (fun (seq : ℕ → P0) (k : ℕ) =>
  Set.range (fun t : unitInterval => Xj seq k t)) hf (Qgv p U h)
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ} {D D' : Y0 m n}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
def Xz {a b c d : P0} (γ : Path a b) (δ : Path c d) : Prop :=
 ∃ f : unitInterval → unitInterval, StrictMono f ∧ ∀ t, γ (f t)=δ t
theorem Xz.refl {a b : P0} (γ : Path a b) : Xz γ γ :=
 ⟨id,strictMono_id,fun _ => rfl⟩
theorem Xz.trans {a b c d e f : P0} {γ : Path a b} {δ : Path c d} {η : Path e f}
  (hγ : Xz γ δ) (hδ : Xz δ η) : Xz γ η := by
 obtain ⟨u,hu,he⟩ := hγ
 obtain ⟨v,hv,hf⟩ := hδ
 exact ⟨u ∘ v,hu.comp hv,fun t => (he (v t)).trans (hf t)⟩
theorem Xz.left {a b c d e : P0} {γ : Path a b} {δ : Path d e}
  (h : Xz γ δ) (η : Path b c) : Xz (γ.trans η) δ :=
 (show Xz (γ.trans η) γ from
  ⟨Ze,Ww,Wz γ η⟩).trans h
theorem Xz.right {a b c d e : P0} {γ : Path b c} {δ : Path d e}
  (h : Xz γ δ) (η : Path a b) : Xz (η.trans γ) δ :=
 (show Xz (η.trans γ) γ from
  ⟨XS,Wi,Wj η γ⟩).trans h
theorem Xz.congr_right {a b c d e f : P0} {γ : Path a b}
  {δ : Path c d} {η : Path e f} (h : Xz γ δ) (he : ∀ t, δ t=η t) :
  Xz γ η := by
 obtain ⟨u,hu,hh⟩ := h
 exact ⟨u,hu,fun t => (hh t).trans (he t)⟩
theorem Xz.Qhx {a b c d : P0} {γ : Path a b} {δ : Path c d}
  (h : Xz γ δ) :
  ∃ u v : unitInterval, u < v ∧ γ u=c ∧ γ v=d := by
 obtain ⟨f,hf,he⟩ := h
 exact ⟨f 0,f 1,hf zero_lt_one,(he 0).trans δ.source,(he 1).trans δ.target⟩
theorem Qco (a b : ℕ → P0) (p : ∀ i, Path (a i) (b i))
  (q : ∀ i, Path (b i) (a (i+1))) :
  (n : ℕ) → ∀ i, i < n → Xz (W2 a b p q n) (q i)
 | 0, i, hi => by omega
 | n+1, i, hi => by
  by_cases he : i=n
  ·subst i
   exact ((Xz.refl (q n)).right _).left _
  ·exact ((Qco a b p q n i (by omega)).left (q n)).left (p (n+1))
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qe
variable {m n : ℕ} {D : Y0 m n} {C : Qa D.toQc}
end Y.Qe
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem QcZ (a b c d x : P0) (hd : Xf (b-a) (d-c) ≠ 0)
  (hx : x ∈ XF a b) (hy : x ∈ XF c d) :
  ProperCrossing (XF a b) (XF c d) x := by
 obtain ⟨t,ht,hxt⟩ := hx
 obtain ⟨u,hu,hxu⟩ := hy
 let U : Set P0 := Set.Ioo (-t) (1-t) ×ˢ Set.Ioo (-u) (1-u)
 have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
 let chart := QgC x (b-a) (d-c) hd U hU
 have hzero : (0,0) ∈ U := ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,
  ⟨by linarith [hu.1],by linarith [hu.2]⟩⟩
 have hsource : x ∈ chart.source := by
  change Xl x (b-a) (d-c) x ∈ U
  rw [QbO]
  exact hzero
 refine ⟨chart,hsource,QbO x (b-a) (d-c),?_,?_⟩
 ·apply Set.Subset.antisymm
  ·rintro y ⟨z,hz,rfl⟩
   refine ⟨chart.map_source hz.1,?_⟩
   obtain ⟨s,hs,he⟩ := hz.2
   rw [← he]
   change (Xl x (b-a) (d-c) (Qo a b s)).2=0
   rw [ZE a b c d x t s hd hxt.symm]
  ·rintro y ⟨hy,hy0⟩
   have hs : t+y.1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1.1],by linarith [hy.1.2]⟩
   have he : chart (Qo a b (t+y.1))=y := by
    change Xl x (b-a) (d-c) (Qo a b (t+y.1))=y
    rw [ZE a b c d x t (t+y.1) hd hxt.symm]
    apply Prod.ext
    ·dsimp
     ring
    ·exact hy0.symm
   refine ⟨Qo a b (t+y.1),⟨?_,⟨t+y.1,hs,rfl⟩⟩,he⟩
   change chart (Qo a b (t+y.1)) ∈ U
   rw [he]
   exact hy
 ·apply Set.Subset.antisymm
  ·rintro y ⟨z,hz,rfl⟩
   refine ⟨chart.map_source hz.1,?_⟩
   obtain ⟨s,hs,he⟩ := hz.2
   rw [← he]
   change (Xl x (b-a) (d-c) (Qo c d s)).1=0
   rw [Zz a b c d x u s hd hxu.symm]
  ·rintro y ⟨hy,hy0⟩
   have hs : u+y.2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hy.2.1],by linarith [hy.2.2]⟩
   have he : chart (Qo c d (u+y.2))=y := by
    change Xl x (b-a) (d-c) (Qo c d (u+y.2))=y
    rw [Zz a b c d x u (u+y.2) hd hxu.symm]
    apply Prod.ext
    ·exact hy0.symm
    ·dsimp
     ring
   refine ⟨Qo c d (u+y.2),⟨?_,⟨u+y.2,hs,rfl⟩⟩,he⟩
   change chart (Qo c d (u+y.2)) ∈ U
   rw [he]
   exact hy
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem Qfq (e : OpenPartialHomeomorph P0 P0) (A L : Set P0)
  (h : e '' (e.source ∩ A)=e.target ∩ L) (x : P0) (hx : x ∈ e.source) :
  x ∈ A ↔ e x ∈ L := by
 constructor
 ·intro ha
  have hh : e x ∈ e '' (e.source ∩ A) := ⟨x,⟨hx,ha⟩,rfl⟩
  rw [h] at hh
  exact hh.2
 ·intro hl
  have hh : e x ∈ e '' (e.source ∩ A) := h.symm ▸ ⟨e.map_source hx,hl⟩
  obtain ⟨y,hy,he⟩ := hh
  have hyx : y=x := e.injOn hy.1 hx he
  exact hyx ▸ hy.2
theorem QcH (e : OpenPartialHomeomorph P0 P0)
  (A A' L U : Set P0) (hU : IsOpen U) (hA : ∀ x ∈ U, x ∈ A ↔ x ∈ A')
  (h : e '' (e.source ∩ A)=e.target ∩ L) :
  (e.restrOpen U hU) '' ((e.restrOpen U hU).source ∩ A')=(e.restrOpen U hU).target ∩ L := by
 let f := e.restrOpen U hU
 apply Set.Subset.antisymm
 ·rintro y ⟨x,hx,rfl⟩
  have hs : x ∈ e.source ∩ U := hx.1
  exact ⟨f.map_source hx.1,(Qfq e A L h x hs.1).mp ((hA x hs.2).mpr hx.2)⟩
 ·rintro y ⟨hy,hl⟩
  have hs : f.symm y ∈ f.source := f.map_target hy
  have hs' : f.symm y ∈ e.source ∩ U := hs
  have he : e (f.symm y)=y := f.right_inv hy
  have ha : f.symm y ∈ A := (Qfq e A L h _ hs'.1).mpr (he.symm ▸ hl)
  exact ⟨f.symm y,⟨hs,(hA _ hs'.2).mp ha⟩,f.right_inv hy⟩
theorem Qdh (A B A' B' : Set P0) (x : P0)
  (h : ProperCrossing A B x) (U : Set P0) (hU : IsOpen U) (hx : x ∈ U)
  (hA : ∀ z ∈ U, z ∈ A ↔ z ∈ A') (hB : ∀ z ∈ U, z ∈ B ↔ z ∈ B') :
  ProperCrossing A' B' x := by
 obtain ⟨e,hs,he,hEA,hEB⟩ := h
 refine ⟨e.restrOpen U hU,⟨hs,hx⟩,he,?_,?_⟩
 ·exact QcH e A A' {y | y.2=0} U hU hA hEA
 ·exact QcH e B B' {y | y.1=0} U hU hB hEB
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qa
variable {m n : ℕ} {D : Qc m n}
theorem WX (C : Qa D) (p q : C.Qv)
  (hpq : p ≠ q) (x : P0) (hxp : x ∈ Set.range (C.Qy p))
  (hxq : x ∈ Set.range (C.Qy q)) :
  x ∈ C.QW p ∧
   ProperCrossing
    (XF (C.Qj (C.QC p)) (C.Qj (C.QD p)))
    (XF (C.Qj (C.QC q)) (C.Qj (C.QD q))) x := by
 have hm := C.XC p q hxp hxq
 obtain ⟨s,hs⟩ := hxp
 obtain ⟨t,ht⟩ := hxq
 have hst : Qo (C.Qj (C.QC p)) (C.Qj (C.QD p)) s.val =
   Qo (C.Qj (C.QC q)) (C.Qj (C.QD q)) t.val := by
  simpa only [Qy,Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using hs.trans ht.symm
 obtain ⟨hd,hsi,hti⟩ := C.Zk p q hpq hm s.val s.property t.val t.property hst
 refine ⟨?_,?_⟩
 ·rw [← hs]
  exact C.ZR p s hsi
 ·apply QcZ _ _ _ _ x hd
  ·exact ⟨s.val,hsi,by simpa only [Qy,Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using hs⟩
  ·exact ⟨t.val,hti,by simpa only [Qy,Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using ht⟩
end Qa
namespace Qe
variable {m n : ℕ} {D : Qc m n} {C : Qa D}
theorem QbR (E : Qe C)
  (v : QN m n → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
  (e f : QS m n) (hef : e ≠ f) (x : P0)
  (hx : x ∈ E0 (E.Xb v hvinj hv) e)
  (hy : x ∈ E0 (E.Xb v hvinj hv) f) :
  ProperCrossing (E0 (E.Xb v hvinj hv) e)
   (E0 (E.Xb v hvinj hv) f) x := by
 obtain ⟨s,hs,he⟩ := hx
 obtain ⟨t,ht,hf⟩ := hy
 obtain ⟨p,q,hp,hq,hxp,hxq⟩ := E.XT v hv hdet e f hef x
  (fun j heq => E.Xq v hv e s hs j (he.trans heq)) ⟨s,he⟩ ⟨t,hf⟩
 have hpq : p ≠ q := fun heq => hef (hp.symm.trans ((congrArg Sigma.fst heq).trans hq))
 have hm := C.XC p q hxp hxq
 obtain ⟨hxin,hproper⟩ := C.WX p q hpq x hxp hxq
 apply Qdh _ _ _ _ x hproper (C.QW p) (C.Qci p) hxin
 ·intro z hz
  simpa only [hp] using (E.ZM v hvinj hv p z hz).symm
 ·intro z hz
  have hzq : z ∈ C.QW q := by
   change Qg (z-(C.Qn q).val) < C.radius^2
   rw [← hm]
   exact hz
  simpa only [hq] using (E.ZM v hvinj hv q z hzq).symm
def QV (E : Qe C)
  (v : QN m n → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0) : Y0 m n where
 toX0 := E.Xb v hvinj hv
 crossings_finite := E.Qag v hvinj hv hdet
 crossings_proper := E.QbR v hvinj hv hdet
 no_triples := E.Qda v hvinj hv hdet
end Qe
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem QbH (a b : ℕ → P0) (p : ∀ i, Path (a i) (b i))
  (q : ∀ i, Path (b i) (a (i+1))) (hp : ∀ i, Xc (p i))
  (hq : ∀ i, Xc (q i)) :
  (k : ℕ) → Xc (W2 a b p q k)
 | 0 => hp 0
 | k+1 => ((QbH a b p q hp hq k).trans (hq k)).trans (hp (k+1))
namespace Qe
variable {m n : ℕ} {D : Qc m n} {C : Qa D}
end Qe
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ}
namespace Qe
variable {D : Y0 m n} {C : Qa D.toQc}
end Qe
end Y
end
end Qt
end
section
namespace Qt
namespace Y
def QaI {V : Type*} (G : SimpleGraph V) (v : ℕ → V) :
  (k : ℕ) → (∀ i, i < k → G.Adj (v i) (v (i+1))) → G.Walk (v 0) (v k)
 | 0, _ => .nil
 | k+1, h => (QaI G v k (fun i hi => h i (by omega))).concat (h k (by omega))
theorem Qbf {V : Type*} (G : SimpleGraph V) (v : ℕ → V) :
  (k : ℕ) → (h : ∀ i, i < k → G.Adj (v i) (v (i+1))) → (QaI G v k h).length=k
 | 0, _ => rfl
 | k+1, h => by rw [QaI,SimpleGraph.Walk.length_concat,Qbf]
theorem Qdz {V : Type*} (G : SimpleGraph V) (v : ℕ → V) :
  (k : ℕ) → (h : ∀ i, i < k → G.Adj (v i) (v (i+1))) →
  ∀ i, i ≤ k → (QaI G v k h).getVert i=v i
 | 0, h, i, hi => by
  have he : i=0 := by omega
  subst i
  exact SimpleGraph.Walk.getVert_zero _
 | k+1, h, i, hi => by
  by_cases hik : i ≤ k
  ·rw [QaI,SimpleGraph.Walk.concat_eq_append,SimpleGraph.Walk.getVert_append',
    Qbf,if_pos hik]
   exact Qdz G v k _ i hik
  ·have he : i=k+1 := by omega
   subst i
   simpa only [Qbf] using (QaI G v (k+1) h).getVert_length
end Y
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ} {D : Y0 m n}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qe
variable {m n : ℕ} {D : Y0 m n} {C : Qa D.toQc}
end Y.Qe
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qa
variable {m n : ℕ} {D : Y0 m n}
end Qa
namespace Qe
variable {m n : ℕ} {D : Y0 m n} {C : Qa D.toQc}
end Qe
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qk
variable {a b : P0} {γ : Path a b}
end Y.Qk
namespace Y
variable {m n : ℕ} {D : Y0 m n}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem Qa6 {V : Type*} {G : SimpleGraph V} (pos : V → P0)
  {a b : V} (p : G.Walk a b) (x : P0) (hx : x ∈ Set.range (QG pos p)) :
  x=pos a ∨ ∃ i, i < p.length ∧ x ∈ segment ℝ (pos (p.getVert i)) (pos (p.getVert (i+1))) := by
 by_cases hp : p.length=0
 ·change x ∈ Set.range (Xj (fun i => pos (p.getVert i)) p.length) at hx
  rw [hp] at hx
  obtain ⟨t,ht⟩ := hx
  exact Or.inl (by simpa [Xj,p.getVert_zero] using ht.symm)
 ·exact Or.inr (WS _ _ (by omega) x hx)
variable {m n : ℕ} {D : Y0 m n}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qe
variable {m n : ℕ} {D : Y0 m n} {C : Qa D.toQc}
end Y.Qe
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
theorem Qcs {G : SimpleGraph P0} {a b : P0}
  (p : G.Walk a b) (x : P0) :
  x ∈ Set.range (QG id p) ↔
   x=a ∨ ∃ u v, s(u,v) ∈ p.edges ∧ x ∈ segment ℝ u v := by
 constructor
 ·intro hx
  rcases Qa6 id p x hx with h | ⟨i,hi,hx⟩
  ·exact Or.inl h
  ·refine Or.inr ⟨p.getVert i,p.getVert (i+1),?_,hx⟩
   exact (p.mk_mem_edges_iff_exists).mpr ⟨i,hi,rfl⟩
 ·rintro (rfl | ⟨u,v,h,hx⟩)
  ·exact ⟨0,(QG id p).source⟩
  ·exact Qcn p u v h hx
theorem QdT {G : SimpleGraph P0} {a b a' b' : P0}
  (p : G.Walk a b) (ha : a=a') (hb : b=b') :
  Set.range (QG id (p.copy ha hb))=Set.range (QG id p) := by
 subst a'
 subst b'
 rfl
theorem QdA {G H : SimpleGraph P0} (hle : G ≤ H)
  {a b : P0} (p : G.Walk a b) :
  Set.range (QG id (p.mapLe hle))=Set.range (QG id p) := by
 ext x
 simp only [Qcs,SimpleGraph.Walk.edges_mapLe_eq_edges]
theorem Qdi {G : SimpleGraph P0} {a b c : P0}
  (p : G.Walk a b) (q : G.Walk b c) :
  Set.range (QG id (p.append q))=
   Set.range (QG id p) ∪ Set.range (QG id q) := by
 ext x
 simp only [Set.mem_union,Qcs,SimpleGraph.Walk.edges_append,List.mem_append]
 constructor
 ·rintro (hx | ⟨u,v,h,hx⟩)
  ·exact Or.inl (Or.inl hx)
  ·rcases h with h | h
   ·exact Or.inl (Or.inr ⟨u,v,h,hx⟩)
   ·exact Or.inr (Or.inr ⟨u,v,h,hx⟩)
 ·rintro ((hx | ⟨u,v,h,hx⟩) | (hx | ⟨u,v,h,hx⟩))
  ·exact Or.inl hx
  ·exact Or.inr ⟨u,v,Or.inl h,hx⟩
  ·have hb : x ∈ Set.range (QG id p) := ⟨1,(QG id p).target.trans hx.symm⟩
   rcases (Qcs p x).mp hb with h | ⟨u,v,h,hx⟩
   ·exact Or.inl h
   ·exact Or.inr ⟨u,v,Or.inl h,hx⟩
  ·exact Or.inr ⟨u,v,Or.inr h,hx⟩
theorem QfZ {G : SimpleGraph P0} {a b : P0} (h : G.Adj a b) :
  Set.range (QG id h.toWalk)=segment ℝ a b := by
 change Set.range (Path.segment a b)=segment ℝ a b
 exact Path.range_segment a b
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ} {D D' : Y0 m n}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ} {D D' : Y0 m n}
namespace Qm
variable {C : Qa D.toQc} {P : ∀ e, Qk (D'.edge e)}
 {p q r : C.Qv}
end Qm
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ} {D D' : Y0 m n}
namespace Qm
variable {C : Qa D.toQc} {P : ∀ e, Qk (D'.edge e)}
 {r : C.Qv}
end Qm
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
def QhL (a b : P0) (r : ℝ) : P0 :=
 a+(r/Real.sqrt (Qg (b-a))) • (b-a)
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
def QgM (o u x : P0) : P0 :=
 o+(u.1*x.1-u.2*x.2,u.2*x.1+u.1*x.2)
end Y
end
end Qt
end
section
namespace Qt
namespace Y
end Y
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
section
noncomputable section
open scoped Classical
namespace Qd
def Qe9 (a : P0) : ℂ := ⟨a.1, a.2⟩
@[simp] lemma Qiq : Qe9 0 = 0 := rfl
@[simp] lemma Qir (r : ℝ) (a : P0) :
  Qe9 (r • a) = (r : ℂ) * Qe9 a := by
 apply Complex.ext <;> simp [Qe9]
end Qd
end
end
section
noncomputable section
namespace Qd
end Qd
end
end
section
noncomputable section
open scoped Classical
namespace Qd
end Qd
end
end
section
noncomputable section
open Set
open scoped Classical
namespace Qd
variable {V E : Type} {G : Qz V E}
end Qd
end
end
section
noncomputable section
open Y
namespace Qd
end Qd
end
end
end Qt
end
section
namespace Qt
namespace Y
open scoped Topology
end Y
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped Topology
theorem Qcp (a b d : P0) (U : Set P0)
  (hU : IsOpen U) (hb : b ∈ U)
  (hline : ∀ z ∈ U, z ∈ segment ℝ b a → Xf d (z-b)=0) :
  Xf d (a-b)=0 := by
 have hc : Continuous (fun t : ℝ => Qo b a t) := by dsimp [Qo]; fun_prop
 have hh : ∀ᶠ t : ℝ in 𝓝 0, Qo b a t ∈ U := by
  exact hc.continuousAt.eventually (by simpa using hU.mem_nhds hb)
 obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp hh
 let t : ℝ := min (r/2) (1/2)
 have ht : 0 < t := lt_min (by linarith) (by norm_num)
 have htr : t < r := (min_le_left _ _).trans_lt (by linarith)
 have ht1 : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
 have hm : Qo b a t ∈ U := hs (by simpa [Real.dist_eq,abs_of_pos ht] using htr)
 have hseg : Qo b a t ∈ segment ℝ b a := by
  rw [← Path.range_segment]
  exact ⟨⟨t,⟨ht.le,ht1⟩⟩,by simp only [Path.segment_apply,AffineMap.lineMap_apply_module,Qo]⟩
 have he := hline _ hm hseg
 have heq : Qo b a t-b=t • (a-b) := by
  apply Prod.ext <;> dsimp [Qo] <;> ring
 rw [heq,QgK] at he
 exact (mul_eq_zero.mp he).resolve_left (ne_of_gt ht)
theorem QfR (a b c d : P0) (hd : d ≠ 0)
  (U : Set P0) (hU : IsOpen U) (hb : b ∈ U)
  (hline : ∀ z ∈ U, z ∈ segment ℝ a b ∪ segment ℝ b c → Xf d (z-b)=0) :
  Xf (b-a) (c-b)=0 := by
 have ha := Qcp a b d U hU hb (by
  intro z hz hs
  exact hline z hz (Or.inl (by simpa only [segment_symm ℝ b a] using hs)))
 have hc := Qcp c b d U hU hb (fun z hz hs => hline z hz (Or.inr hs))
 have hba : b-a=-(a-b) := by abel
 rw [hba,QaK d (a-b) hd ha,
  QaK d (c-b) hd hc,QfT,
  QhS,QgK,Qin]
 ring
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
namespace Y
end Y
end Qt
end
section
namespace Qt
section
noncomputable section
open Y
namespace Qb
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
structure Qcj (D : Qd.Y0 graph) : Prop where
 eq_empty : ∀ e f : Edge, e≠f →
  (graph.src e=graph.src f ∨ graph.src e=graph.dst f ∨
   graph.dst e=graph.src f ∨ graph.dst e=graph.dst f) →
  Qd.E0 D.toX0 e ∩
   Qd.E0 D.toX0 f = ∅
structure WO (D : Qd.X0 graph) (e : Edge) (x : P0) : Prop where
 exists_line : ∃a b : P0, a≠b ∧ x∈XF a b ∧
  ∃U : Set P0, IsOpen U ∧ x∈U ∧
   ∀z∈U, z∈Qd.E0 D e ↔ z∈XF a b
structure Qau (D : Qd.Y0 graph) : Prop where
 QhC : ∀e f : Edge, e≠f → ∀x,
  x∈Qd.E0 D.toX0 e →
  x∈Qd.E0 D.toX0 f →
   WO D.toX0 e x ∧ WO D.toX0 f x
end Qb
end
end
section
noncomputable section
open Set Y
namespace Qb
end Qb
end
end
section
noncomputable section
open Set Y
open scoped Topology
namespace Qb
end Qb
end
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
def Qr.QdU {O : Set P0} {a b : P0} (P : Qr O a b) (r : ℝ) : P0 :=
 QhL (P.vertices 0) (P.vertices 1) r
def Qr.QfA {O : Set P0} {a b : P0} (P : Qr O a b) (r : ℝ) : P0 :=
 QhL (P.vertices P.pieces) (P.vertices (P.pieces-1)) r
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped BigOperators Classical
variable {m n : ℕ}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ}
def Qah (j : QN m n) :=
 {e : QS m n // j=Sum.inl e.1 ∨ j=Sum.inr e.2}
instance Qhd (j : QN m n) : Fintype (Qah j) := by
 classical
 unfold Qah
 infer_instance
def QeF (D : X0 m n)
  (P : ∀ e : QS m n, Qr (Set.range (D.edge e))
   (D.vertex (.inl e.1)) (D.vertex (.inr e.2)))
  (r : ℝ) (j : QN m n) (e : Qah j) : P0 :=
 if j=Sum.inl e.val.1 then (P e.val).QdU r else (P e.val).QfA r
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
def Qah (graph : Qd.Qz Vertex Edge) (j : Vertex) :=
 {e : Edge // j=(graph.src e) ∨ j=(graph.dst e)}
instance Qhd [Fintype Edge] (j : Vertex) : Fintype (Qah graph j) := by
 classical
 unfold Qah
 infer_instance
def QeF (D : Qd.X0 graph)
  (P : ∀ e : Edge, Qr (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (r : ℝ) (j : Vertex) (e : Qah graph j) : P0 :=
 if j=graph.src e.val then (P e.val).QdU r else (P e.val).QfA r
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
end Qb
end
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ}
namespace Qe
variable {D : Y0 m n} {C : Qa D.toQc}
end Qe
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ}
theorem Qf0 (a b x z : P0)
  (hx : x ∈ XF a b) (hz : z ∈ XF a b) :
  Xf (b-a) (z-x)=0 := by
 obtain ⟨t,ht,rfl⟩ := hx
 obtain ⟨u,hu,rfl⟩ := hz
 dsimp [Xf,Qo]
 ring
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ} {D D' : Y0 m n}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ} {D D' : Y0 m n}
 {C : Qa D.toQc} {P : ∀ e, Qk (D'.edge e)}
 {p q : C.Qv}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ} {D D' : Y0 m n}
 {C : Qa D.toQc} {P : ∀ e, Qk (D'.edge e)}
 {p q : C.Qv}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qa
variable {m n : ℕ} {D : Y0 m n}
end Y.Qa
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ} {D D' : Y0 m n}
 {C : Qa D.toQc} {P : ∀ e, Qk (D'.edge e)}
 {p q : C.Qv}
theorem Wq {V : Type*} (vertex : V → P0) (a b : V)
  (γ : Path (vertex a) (vertex b)) (hinj : Function.Injective γ)
  (hrange : ∀ v, vertex v ∈ Set.range γ → v=a ∨ v=b)
  (t : unitInterval) (ht : t ∈ Set.Ioo (0 : unitInterval) 1) (v : V) : γ t ≠ vertex v := by
 intro he
 rcases hrange v ⟨t,he⟩ with rfl | rfl
 ·exact ht.1.ne (hinj (he.trans γ.source.symm)).symm
 ·exact ht.2.ne (hinj (he.trans γ.target.symm))
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.X0
variable {m n : ℕ}
end Y.X0
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ} {D D' : Y0 m n}
 {C : Qa D.toQc} {P : ∀ e, Qk (D'.edge e)}
 {p q : C.Qv}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ} {D D' : Y0 m n}
 {C : Qa D.toQc} {P : ∀ e, Qk (D'.edge e)}
 {p q : C.Qv}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ} {D D' : Y0 m n}
 {C : Qa D.toQc} {P : ∀ e, Qk (D'.edge e)}
 {p q : C.Qv}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ} {D D' : Y0 m n}
 {C : Qa D.toQc} {P : ∀ e, Qk (D'.edge e)}
 {p q : C.Qv}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qe
variable {m n : ℕ} {D : Y0 m n} {C : Qa D.toQc}
end Y.Qe
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qe
variable {m n : ℕ} {D : Y0 m n} {C : Qa D.toQc}
end Y.Qe
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
namespace Qe
variable {m n : ℕ} {D : Y0 m n} {C : Qa D.toQc}
end Qe
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qm
variable {m n : ℕ} {D D' : Y0 m n}
 {C : Qa D.toQc} {P : ∀ e, Qk (D'.edge e)}
 {r : C.Qv}
end Y.Qm
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qe
variable {m n : ℕ} {D : Y0 m n} {C : Qa D.toQc}
 (E : Qe C) (v : QN m n → P0) (hvinj : Function.Injective v)
 (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
  Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
 (P : ∀ e, Qk ((E.QV v hvinj hv hdet).edge e))
 {p q : C.Qv}
end Y.Qe
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qe
variable {m n : ℕ} {D : Y0 m n} {C : Qa D.toQc}
 (E : Qe C) (v : QN m n → P0) (hvinj : Function.Injective v)
 (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
  Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
 (P : ∀ e, Qk ((E.QV v hvinj hv hdet).edge e))
 {p q : C.Qv}
end Y.Qe
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qe
variable {m n : ℕ} {D : Y0 m n} {C : Qa D.toQc}
 (E : Qe C) (v : QN m n → P0) (hvinj : Function.Injective v)
 (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
  Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
 (P : ∀ e, Qk ((E.QV v hvinj hv hdet).edge e))
 {p q : C.Qv}
end Y.Qe
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.X0
variable {m n : ℕ}
end Y.X0
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qe
variable {m n : ℕ} {D : Y0 m n} {C : Qa D.toQc}
 (E : Qe C) (v : QN m n → P0) (hvinj : Function.Injective v)
 (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
  Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
 (P : ∀ e, Qk ((E.QV v hvinj hv hdet).edge e))
 {p q : C.Qv}
end Y.Qe
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qe
variable {m n : ℕ} {D : Y0 m n} {C : Qa D.toQc}
 (E : Qe C) (v : QN m n → P0) (hvinj : Function.Injective v)
 (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
  Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
 (P : ∀ e, Qk ((E.QV v hvinj hv hdet).edge e))
 {p q : C.Qv}
end Y.Qe
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qe
variable {m n : ℕ} {D : Y0 m n} {C : Qa D.toQc}
 (E : Qe C) (v : QN m n → P0) (hvinj : Function.Injective v)
 (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
  Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
 {p q : C.Qv}
end Y.Qe
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qe
variable {m n : ℕ} {D : Y0 m n} {C : Qa D.toQc}
 (E : Qe C) (v : QN m n → P0) (hvinj : Function.Injective v)
 (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
  Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
 (P : ∀ e, Qk ((E.QV v hvinj hv hdet).edge e))
 {p q : C.Qv}
end Y.Qe
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qe
variable {m n : ℕ} {D : Y0 m n} {C : Qa D.toQc}
end Y.Qe
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
namespace Qr
variable {O : Set P0} {a b : P0}
def Qf7 (P : Qr O a b) (r : ℝ) (i : ℕ) : P0 :=
 if i=0 then P.QdU r else if i=P.pieces then P.QfA r else P.vertices i
end Qr
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qr
variable {O : Set P0} {a b : P0}
end Y.Qr
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped Topology
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped Topology Classical
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qr
variable {O : Set P0} {a b : P0}
end Y.Qr
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qr
variable {O : Set P0} {a b : P0}
end Y.Qr
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
namespace Qr
variable {O : Set P0} {a b : P0}
end Qr
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ}
structure Qw (D : X0 m n) where
 chain : ∀ e : QS m n, Qr (Set.range (D.edge e))
  (D.vertex (.inl e.1)) (D.vertex (.inr e.2))
 minimal : ∀ e, ∀ Q : Qr (Set.range (D.edge e))
  (D.vertex (.inl e.1)) (D.vertex (.inr e.2)), (chain e).pieces ≤ Q.pieces
 radius : ℝ
 radius_pos : 0 < radius
 short : ∀ e, 4*radius^2 < Qg ((chain e).vertices 1-(chain e).vertices 0) ∧
  4*radius^2 < Qg ((chain e).vertices (chain e).pieces-(chain e).vertices ((chain e).pieces-1))
 XQ : ∀ j k, j ≠ k →
  Disjoint (QO (D.vertex j) radius) (QO (D.vertex k) radius)
 QhM : ∀ j e (i : Fin (chain e).pieces),
  ¬ ((j=Sum.inl e.1 ∧ i.val=0) ∨ (j=Sum.inr e.2 ∧ i.val+1=(chain e).pieces)) →
  Disjoint (QO (D.vertex j) radius)
   (segment ℝ ((chain e).vertices i.val) ((chain e).vertices (i.val+1)))
namespace Qw
variable {D : X0 m n} (V : Qw D)
def vertices (e : QS m n) : ℕ → P0 := (V.chain e).Qf7 V.radius
def QdU (e : QS m n) : P0 := (V.chain e).QdU V.radius
def QfA (e : QS m n) : P0 := (V.chain e).QfA V.radius
end Qw
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qw
variable {m n : ℕ}
end Y.Qw
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} [Fintype Vertex] {graph : Qd.Qz Vertex Edge}
namespace Qb
theorem WO.Qhy (D : Qd.X0 graph)
  (e : Edge) (x : P0) (hx : x ∈ Qd.E0 D e)
  (h : WO D e x) :
  ∃ d : P0, d ≠ 0 ∧ ∃ U : Set P0, IsOpen U ∧ x ∈ U ∧
   ∀ z ∈ U, z ∈ Set.range (D.edge e) → Xf d (z-x)=0 := by
 obtain ⟨a,b,hab,hxab,U,hU,hxU,htrace⟩ := h.exists_line
 let V : Set P0 := Set.range D.vertex
 have hV : IsClosed V := (Set.finite_range D.vertex).isClosed
 have hxV : x ∉ V := by
  rintro ⟨j,hj⟩
  exact ZF D e x hx j hj.symm
 refine ⟨b-a,sub_ne_zero.mpr (Ne.symm hab),U ∩ Vᶜ,hU.inter hV.isOpen_compl,⟨hxU,hxV⟩,?_⟩
 intro z hz hze
 have hzi : z ∈ Qd.E0 D e := XL D e z hze (by
  intro j hj
  exact hz.2 ⟨j,hj.symm⟩)
 exact Qf0 a b x z hxab ((htrace z hz.1).mp hzi)
theorem QeG (D : Qd.X0 graph)
  (e : Edge)
  (P : Qr (Set.range (D.edge e)) (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ Q : Qr (Set.range (D.edge e)) (D.vertex ((graph.src e)))
   (D.vertex ((graph.dst e))), P.pieces ≤ Q.pieces)
  (i : ℕ) (hi : i+2 ≤ P.pieces) (hx : P.vertices (i+1) ∈ Qd.E0 D e) :
  ¬ WO D e (P.vertices (i+1)) := by
 intro h
 obtain ⟨d,hd,U,hU,hxU,hh⟩ := WO.Qhy D e _ hx h
 apply P.Qb4 hmin i hi
 apply QfR _ _ _ d hd U hU hxU
 intro z hz hseg
 apply hh z hz
 rcases hseg with hseg | hseg
 ·exact P.inside i (by omega) hseg
 ·exact P.inside (i+1) (by omega) hseg
theorem Qgd (D : Qd.Y0 graph)
  (hstraight : Qau D) (e : Edge)
  (P : Qr (Set.range (D.edge e)) (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ Q : Qr (Set.range (D.edge e)) (D.vertex ((graph.src e)))
   (D.vertex ((graph.dst e))), P.pieces ≤ Q.pieces)
  (i : ℕ) (hi : i+2 ≤ P.pieces) : P.vertices (i+1) ∉ Qd.C0 D.toX0 := by
 rintro ⟨f,g,hfg,hf,hg⟩
 have hx : P.vertices (i+1) ∈ Qd.E0 D.toX0 e :=
  XL D.toX0 e _ (P.vertex_mem (i+1) (by omega))
   (ZF D.toX0 f _ hf)
 apply QeG D.toX0 e P hmin i hi hx
 by_cases hef : e=f
 ·subst f
  exact (hstraight.QhC e g hfg _ hx hg).1
 ·exact (hstraight.QhC e f hef _ hx hf).1
theorem Qfk (D : Qd.Y0 graph)
  (hstraight : Qau D) (e : Edge)
  (P : Qr (Set.range (D.edge e)) (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ Q : Qr (Set.range (D.edge e)) (D.vertex ((graph.src e)))
   (D.vertex ((graph.dst e))), P.pieces ≤ Q.pieces)
  (i : ℕ) (hi : i ≤ P.pieces) : P.vertices i ∉ Qd.C0 D.toX0 := by
 by_cases h0 : i=0
 ·subst i
  rw [P.first]
  rintro ⟨f,g,hfg,hf,hg⟩
  exact ZF D.toX0 f _ hf ((graph.src e)) rfl
 by_cases hn : i=P.pieces
 ·subst i
  rw [P.last]
  rintro ⟨f,g,hfg,hf,hg⟩
  exact ZF D.toX0 f _ hf ((graph.dst e)) rfl
 have h := Qgd D hstraight e P hmin (i-1) (by omega)
 simpa only [show i-1+1=i by omega] using h
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} [Fintype Vertex] {graph : Qd.Qz Vertex Edge}
namespace Qb
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} [Fintype Vertex] {graph : Qd.Qz Vertex Edge}
namespace Qb
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} [Fintype Vertex] {graph : Qd.Qz Vertex Edge}
namespace Qb
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
structure Qw (D : Qd.X0 graph) where
 chain : ∀ e : Edge, Qr (Set.range (D.edge e))
  (D.vertex ((graph.src e))) (D.vertex ((graph.dst e)))
 minimal : ∀ e, ∀ Q : Qr (Set.range (D.edge e))
  (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))), (chain e).pieces ≤ Q.pieces
 radius : ℝ
 radius_pos : 0 < radius
 short : ∀ e, 4*radius^2 < Qg ((chain e).vertices 1-(chain e).vertices 0) ∧
  4*radius^2 < Qg ((chain e).vertices (chain e).pieces-(chain e).vertices ((chain e).pieces-1))
 XQ : ∀ j k, j ≠ k →
  Disjoint (QO (D.vertex j) radius) (QO (D.vertex k) radius)
 QhM : ∀ j e (i : Fin (chain e).pieces),
  ¬ ((j=(graph.src e) ∧ i.val=0) ∨ (j=(graph.dst e) ∧ i.val+1=(chain e).pieces)) →
  Disjoint (QO (D.vertex j) radius)
   (segment ℝ ((chain e).vertices i.val) ((chain e).vertices (i.val+1)))
namespace Qw
variable {D : Qd.X0 graph} (V : Qw D)
def vertices (e : Edge) : ℕ → P0 := (V.chain e).Qf7 V.radius
def QdU (e : Edge) : P0 := (V.chain e).QdU V.radius
def QfA (e : Edge) : P0 := (V.chain e).QfA V.radius
end Qw
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qw
end Qb.Qw
namespace Qb
end Qb
end
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
def Qfa (u : P0) (δ : ℝ) : P0 := Real.sqrt (1-δ^2) • u+δ • QfW u
@[simp] theorem Qhz (u : P0) : Qfa u 0=u := by
 simp [Qfa]
end Y
end
end Qt
end
section
namespace Qt
namespace Y
end Y
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped Topology
def QgN (a δ : ℝ) : ℝ :=
 (Qfa (QbA a) δ).2/(1+(Qfa (QbA a) δ).1)
@[simp] theorem Qik (a : ℝ) : QgN a 0=a := by
 simp only [QgN,Qhz,Qg0]
end Y
end
end Qt
end
section
namespace Qt
namespace Y
end Y
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {ι : Type*}
end Y
end
end Qt
end
section
namespace Qt
namespace Y
end Y
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped Topology
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped Topology
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qw
variable {D : Qd.X0 graph} (V : Qw D)
def Qhv (j : Vertex) (e : Qah graph j) : P0 :=
 QeF D V.chain V.radius j e
end Qb.Qw
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qw
variable {D : Qd.Y0 graph}
end Qb.Qw
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
variable {D : Qd.X0 graph}
structure Ql (V : Qw D) where
 frame : Vertex → P0
 Qh4 : ∀ j, frame j ≠ 0
 Qh8 : ∀ j, Qg (frame j)=V.radius^2
 node : ∀ j, Qah graph j → ℝ
 QhW : ∀ j, Function.Injective (node j)
 Qit : ∀ j e, QgM (D.vertex j) (frame j) (QbA (node j e))=V.Qhv j e
namespace Ql
variable {V : Qw D} (C : Ql V)
end Ql
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qw
open scoped BigOperators
variable {D : Qd.Y0 graph}
end Qb.Qw
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qw
variable {D : Qd.X0 graph} (V : Qw D)
end Qb.Qw
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Ql
variable {D : Qd.X0 graph} {V : Qw D}
 (C : Ql V)
end Qb.Ql
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qw
open scoped BigOperators
variable {D : Qd.X0 graph} (V : Qw D)
end Qb.Qw
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qw
end Qb.Qw
end
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qr
variable {O : Set P0} {a b c : P0}
end Y.Qr
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qr
variable {O T : Set P0} {a b c d e : P0}
end Y.Qr
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
namespace Qr
variable {O T : Set P0} {a b c d : P0}
end Qr
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped BigOperators
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qr
variable {O : Set P0} {a b a' b' : P0}
end Y.Qr
end
end Qt
end
section
namespace Qt
section
noncomputable section
namespace Qb
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
instance [Fintype Edge] : Fintype (ZT graph) :=
 Fintype.ofEquiv (Edge × Bool)
  {toFun := fun p => ⟨p.1,p.2⟩
   invFun := fun d => (d.edge,d.forward)
   left_inv := fun _ => rfl
   right_inv := fun _ => rfl }
@[simp] theorem ZT.QiE (d : ZT graph) : d.symm.edge = d.edge := rfl
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
namespace Qw
variable {D : Qd.X0 graph} (V : Qw D)
end Qw
namespace Ql
variable {D : Qd.X0 graph} {V : Qw D}
 (C : Ql V)
end Ql
end Qb
end
end
section
noncomputable section
open Y
namespace Qb
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qw
variable {D : Qd.X0 graph} (V : Qw D)
end Qw
namespace Ql
variable {D : Qd.X0 graph} {V : Qw D}
 (C : Ql V)
end Ql
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
namespace Qw
variable {D : Qd.X0 graph} (V : Qw D)
end Qw
namespace Ql
variable {D : Qd.X0 graph} {V : Qw D} (C : Ql V)
end Ql
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Ql
variable {D : Qd.Y0 graph} {V : Qw D.toX0}
 (C : Ql V)
end Qb.Ql
end
end
section
noncomputable section
open Y
open scoped Classical
namespace Qb
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Ql
variable {D : Qd.Y0 graph} {V : Qw D.toX0}
 (C : Ql V)
end Ql
end Qb
end
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped Topology
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
namespace Qw
variable {D : Qd.X0 graph} (V : Qw D)
end Qw
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qw
variable {D : Qd.X0 graph} (V : Qw D)
end Qb.Qw
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
namespace Qw
variable {D : Qd.X0 graph} (V : Qw D)
end Qw
namespace Ql
variable {D : Qd.X0 graph} {V : Qw D}
 (C : Ql V)
end Ql
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qw
variable {D : Qd.X0 graph} (V : Qw D)
end Qb.Qw
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Ql
open scoped Topology
variable {D : Qd.X0 graph} {V : Qw D}
 (C : Ql V)
end Qb.Ql
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Ql
open scoped Topology
variable {D : Qd.Y0 graph} {V : Qw D.toX0}
 (C : Ql V)
end Qb.Ql
end
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
end Y
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Ql
variable {D : Qd.X0 graph} {V : Qw D}
 (C : Ql V)
end Qb.Ql
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Ql
variable {D : Qd.X0 graph} {V : Qw D}
 (C : Ql V)
end Qb.Ql
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
namespace Qw
variable {D : Qd.X0 graph} (V : Qw D)
end Qw
namespace Ql
variable {D : Qd.X0 graph} {V : Qw D}
 (C : Ql V)
end Ql
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
namespace Ql
variable {D : Qd.X0 graph} {V : Qw D}
 (C : Ql V)
end Ql
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Ql
variable {D : Qd.Y0 graph} {V : Qw D.toX0}
 (C : Ql V)
end Qb.Ql
end
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open SimpleGraph
open scoped BigOperators
end Y
end
end Qt
end
section
namespace Qt
namespace Y
open scoped BigOperators
end Y
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ}
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qw
variable {m n : ℕ} {D : X0 m n} (V : Qw D)
def Qhv (j : QN m n) (e : Qah j) : P0 :=
 QeF D V.chain V.radius j e
end Y.Qw
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
variable {m n : ℕ} {D : X0 m n}
structure Ql (V : Qw D) where
 frame : QN m n → P0
 Qh4 : ∀ j, frame j ≠ 0
 Qh8 : ∀ j, Qg (frame j)=V.radius^2
 node : ∀ j, Qah j → ℝ
 QhW : ∀ j, Function.Injective (node j)
 Qit : ∀ j e, QgM (D.vertex j) (frame j) (QbA (node j e))=V.Qhv j e
namespace Ql
variable {V : Qw D} (C : Ql V)
end Ql
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qw
variable {m n : ℕ} {D : X0 m n} (V : Qw D)
end Y.Qw
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
namespace Qw
variable {m n : ℕ} {D : X0 m n} (V : Qw D)
end Qw
namespace Ql
variable {m n : ℕ} {D : X0 m n} {V : Qw D}
 (C : Ql V)
end Ql
end Y
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qr
open scoped BigOperators
variable {O T : Set P0} {a b c d : P0}
end Y.Qr
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y.Qr
open scoped BigOperators
variable {O T : Set P0} {a b c d : P0}
end Y.Qr
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Ql
variable {D : Qd.Y0 graph} {V : Qw D.toX0}
 (C : Ql V)
end Qb.Ql
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Ql
variable {D : Qd.Y0 graph} {V : Qw D.toX0}
 (C : Ql V)
end Qb.Ql
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Ql
variable {D : Qd.Y0 graph} {V : Qw D.toX0}
 (C : Ql V)
end Qb.Ql
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Ql
variable {D : Qd.Y0 graph} {V : Qw D.toX0}
 (C : Ql V)
end Qb.Ql
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
namespace Qr
variable {O T : Set P0} {a b c d e f : P0}
end Qr
namespace Ql
variable {D : Qd.Y0 graph} {V : Qw D.toX0}
 (C : Ql V)
end Ql
end Qb
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Ql
open scoped BigOperators
variable {D : Qd.Y0 graph} {V : Qw D.toX0}
 (C : Ql V)
end Qb.Ql
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} [Fintype Vertex] [Fintype Edge] {graph : Qd.Qz Vertex Edge}
namespace Qb.Ql
variable {D : Qd.Y0 graph} {V : Qw D.toX0}
 (C : Ql V)
end Qb.Ql
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} [Fintype Vertex] [Fintype Edge] {graph : Qd.Qz Vertex Edge}
namespace Qb.Ql
open scoped BigOperators
variable {D : Qd.Y0 graph} {V : Qw D.toX0}
 (C : Ql V)
end Qb.Ql
end
end
section
noncomputable section
open Y
open scoped Classical
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Ql
open scoped BigOperators
variable {D : Qd.Y0 graph} {V : Qw D.toX0}
 (C : Ql V)
end Qb.Ql
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Set Y
namespace Qb
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
end Qb
end
end
section
noncomputable section
open Set Y
namespace Qb
variable {Vertex Edge : Type} [Fintype Vertex] {graph : Qd.Qz Vertex Edge}
end Qb
end
end
section
noncomputable section
open Set Y
namespace Qb
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
end Qb
end
end
section
noncomputable section
open Set Y
namespace Qb
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
end Qb
end
end
section
noncomputable section
open Set Y
open scoped BigOperators
namespace Qb
variable {Vertex Edge : Type} [Fintype Vertex] {graph : Qd.Qz Vertex Edge}
end Qb
end
end
section
noncomputable section
open Set Y
namespace Qb.Qw
variable {Vertex Edge : Type} [Fintype Vertex] {graph : Qd.Qz Vertex Edge}
end Qb.Qw
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open scoped BigOperators Classical
namespace Qd
variable {Vertex Edge : Type} {graph : Qz Vertex Edge}
end Qd
namespace Qb.Ql
open Y
variable {Vertex Edge : Type} [Fintype Vertex] {graph : Qd.Qz Vertex Edge}
 {N : Qd.Qbi graph} {V : Qw N.toX0}
 (C : Ql V) (O : Qd.Qh9 N)
end Qb.Ql
end
end
section
noncomputable section
namespace Qb.Ql
variable {Vertex Edge : Type} [Fintype Vertex] [Fintype Edge]
 {graph : Qd.Qz Vertex Edge} {D : Qd.Y0 graph}
 {V : Qw D.toX0} (C : Ql V)
end Qb.Ql
end
end
section
noncomputable section
namespace Qd
open Qb
variable {Vertex Edge : Type} [Fintype Vertex] [Fintype Edge]
 {graph : Qz Vertex Edge}
end Qd
end
end
section
noncomputable section
namespace Qd
open Qb
end Qd
end
end
end Qt
end
section
namespace Qt
section
open scoped BigOperators
noncomputable section
namespace Qd
end Qd
end
end
section
noncomputable section
open scoped BigOperators
namespace Qd
end Qd
end
end
section
noncomputable section
open scoped BigOperators
namespace Qd
end Qd
end
end
section
noncomputable section
namespace Qd
end Qd
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Set
open scoped Classical
namespace Qd
end Qd
end
end
section
noncomputable section
open Set
namespace Qd
end Qd
end
end
section
noncomputable section
open Set
open scoped Classical
namespace Qd
end Qd
end
end
section
noncomputable section
open Set
open scoped Classical
namespace Qd
end Qd
end
end
section
noncomputable section
open Set
open scoped Classical
namespace Qd
@[simp] theorem Qix : inversion 0 = 0 := by
 simp [inversion, Qg]
end Qd
end
end
section
noncomputable section
open Set
open scoped Classical
namespace Qd
end Qd
end
end
section
noncomputable section
open Set
open scoped Classical
namespace Qd
end Qd
end
end
end Qt
end
section
namespace Qt
noncomputable section
namespace Y
open scoped BigOperators
end Y
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Set
open scoped Classical
namespace Qd
variable {V E : Type} {m : ℕ}
end Qd
end
end
section
noncomputable section
open Set
open scoped Classical
namespace Qd
end Qd
end
end
section
noncomputable section
open Set MvPolynomial
open scoped Classical
namespace Qd
end Qd
end
end
section
noncomputable section
open Set
open scoped Classical
namespace Qd
end Qd
end
end
section
noncomputable section
open Set
open scoped Classical
namespace Qd
end Qd
end
end
section
noncomputable section
namespace Qd
variable {V E : Type}
end Qd
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Set
open Y
open scoped Classical
namespace Qd
structure ZI {a b : P0} (γ : Path a b) where
 intervals : Finset (unitInterval × unitInterval)
 ordered : ∀ ab ∈ intervals, ab.1 < ab.2
 cover : ∀ t : unitInterval, ∃ ab ∈ intervals, ab.1 ≤ t ∧ t ≤ ab.2
 affine : ∀ ab ∈ intervals, ∀ t : unitInterval,
  γ (QY ab.1 ab.2 t) = Y.Qo (γ ab.1) (γ ab.2) t.val
def ZI.segment (a b : P0) : ZI (Path.segment a b) where
 intervals := {(0,1)}
 ordered := by
  intro ab hab
  have h : ab = (0,1) := Finset.mem_singleton.mp hab
  subst ab
  norm_num
 cover := fun t => ⟨(0,1), Finset.mem_singleton_self _, t.property⟩
 affine := by
  intro ab hab t
  have h : ab = (0,1) := Finset.mem_singleton.mp hab
  subst ab
  simp only [QdK, Path.source, Path.target, Path.segment_apply,
   AffineMap.lineMap_apply_module, Y.Qo]
def ZI.trans {a b c : P0} {γ : Path a b} {η : Path b c}
  (S : ZI γ) (T : ZI η) : ZI (γ.trans η) where
 intervals := S.intervals.image (fun ab => (Ze ab.1, Ze ab.2)) ∪
  T.intervals.image (fun ab => (XS ab.1, XS ab.2))
 ordered := by
  intro ab hab
  rcases Finset.mem_union.mp hab with hab | hab
  ·obtain ⟨cd,hcd,rfl⟩ := Finset.mem_image.mp hab
   exact Ww (S.ordered cd hcd)
  ·obtain ⟨cd,hcd,rfl⟩ := Finset.mem_image.mp hab
   exact Wi (T.ordered cd hcd)
 cover := by
  intro t
  by_cases ht : t.val ≤ 1/2
  ·let u : unitInterval := ⟨2*t.val, by constructor <;> linarith [t.property.1]⟩
   obtain ⟨ab,hab,ha,hb⟩ := S.cover u
   have hu : Ze u=t := by apply Subtype.ext; change (2*t.val)/2=t.val; ring
   refine ⟨(Ze ab.1,Ze ab.2),
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ab,hab,rfl⟩), ?_, ?_⟩
   ·change Ze ab.1 ≤ t
    rw [←hu]
    exact Ww.monotone ha
   ·change t ≤ Ze ab.2
    rw [←hu]
    exact Ww.monotone hb
  ·let u : unitInterval := ⟨2*t.val-1, by constructor <;> linarith [t.property.2]⟩
   obtain ⟨ab,hab,ha,hb⟩ := T.cover u
   have hu : XS u=t := by apply Subtype.ext; change (1+(2*t.val-1))/2=t.val; ring
   refine ⟨(XS ab.1,XS ab.2),
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ab,hab,rfl⟩), ?_, ?_⟩
   ·change XS ab.1 ≤ t
    rw [←hu]
    exact Wi.monotone ha
   ·change t ≤ XS ab.2
    rw [←hu]
    exact Wi.monotone hb
 affine := by
  intro ab hab t
  rcases Finset.mem_union.mp hab with hab | hab
  ·obtain ⟨cd,hcd,rfl⟩ := Finset.mem_image.mp hab
   rw [Qe4, Wz, Wz, Wz]
   exact S.affine cd hcd t
  ·obtain ⟨cd,hcd,rfl⟩ := Finset.mem_image.mp hab
   rw [QeO, Wj, Wj, Wj]
   exact T.affine cd hcd t
lemma ZI.QhN {a b c : P0} {γ : Path a b} {η : Path b c}
  (S : ZI γ) (T : ZI η) (B : Set P0)
  (hS : ∀ ab ∈ S.intervals, γ ab.1 ∈ B ∧ γ ab.2 ∈ B)
  (hT : ∀ ab ∈ T.intervals, η ab.1 ∈ B ∧ η ab.2 ∈ B) :
  ∀ ab ∈ (S.trans T).intervals, (γ.trans η) ab.1 ∈ B ∧ (γ.trans η) ab.2 ∈ B := by
 intro ab hab
 rcases Finset.mem_union.mp hab with hab | hab
 ·obtain ⟨cd,hcd,rfl⟩ := Finset.mem_image.mp hab
  simpa only [Wz] using hS cd hcd
 ·obtain ⟨cd,hcd,rfl⟩ := Finset.mem_image.mp hab
  simpa only [Wj] using hT cd hcd
lemma ZI.subdivision {a b : P0} {γ : Path a b}
  (S : ZI γ) (B : Set P0) (ha : a ∈ B) (hb : b ∈ B)
  (hS : ∀ ab ∈ S.intervals, γ ab.1 ∈ B ∧ γ ab.2 ∈ B) :
  ∃ P : Qk γ, ∀ i, γ (P.knot i) ∈ B := by
 let T : Finset unitInterval := insert 0 (insert 1 (S.intervals.image Prod.fst ∪ S.intervals.image Prod.snd))
 obtain ⟨k, _, t, ht, h0, h1, hR⟩ := WZ T (by simp [T]) (by simp [T])
 have hleft (ab : unitInterval × unitInterval) (hab : ab ∈ S.intervals) : ab.1 ∈ range t := by
  rw [hR]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
   (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ab,hab,rfl⟩)))
 have hright (ab : unitInterval × unitInterval) (hab : ab ∈ S.intervals) : ab.2 ∈ range t := by
  rw [hR]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
   (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ab,hab,rfl⟩)))
 let P : Y.Qk γ := {
  pieces := k
  knot := t
  increasing := ht
  first := h0
  last := h1
  affine := by
   intro i u
   let mid : unitInterval := ⟨1/2, by norm_num⟩
   let z := QY (t i.castSucc) (t i.succ) mid
   have hz : t i.castSucc < z ∧ z < t i.succ :=
    ZQ _ _ mid (ht (by change i.val < i.val+1; omega)) (by
     constructor <;> change (_ : ℝ) < _ <;> norm_num [mid])
   obtain ⟨ab,hab,ha,hb⟩ := S.cover z
   have hlo : ab.1 ≤ t i.castSucc := by
    by_contra hn
    obtain ⟨j,hj⟩ := hleft ab hab
    exact Zp t ht i j
     ⟨by rw [hj]; exact lt_of_not_ge hn, by rw [hj]; exact ha.trans_lt hz.2⟩
   have hhi : t i.succ ≤ ab.2 := by
    by_contra hn
    obtain ⟨j,hj⟩ := hright ab hab
    exact Zp t ht i j
     ⟨by rw [hj]; exact hz.1.trans_le hb, by rw [hj]; exact lt_of_not_ge hn⟩
   have hle : t i.castSucc ≤ t i.succ := ht.monotone (by change i.val ≤ i.val+1; omega)
   exact Qc0 γ ab.1 ab.2 (S.ordered ab hab) (S.affine ab hab)
    (t i.castSucc) (t i.succ) ⟨hlo,hle.trans hhi⟩ ⟨hlo.trans hle,hhi⟩ u }
 refine ⟨Qfh P, ?_⟩
 intro i
 have hi : t i ∈ T := by
  change t i ∈ (T : Set unitInterval)
  rw [←hR]
  exact ⟨i,rfl⟩
 simp only [T, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hi
 rcases hi with hi | hi | ⟨ab,hab,hi⟩ | ⟨ab,hab,hi⟩
 ·change γ (t i) ∈ B
  simpa [hi] using ha
 ·change γ (t i) ∈ B
  simpa [hi] using hb
 ·change γ (t i) ∈ B
  simpa only [←hi] using (hS ab hab).1
 ·change γ (t i) ∈ B
  simpa only [←hi] using (hS ab hab).2
end Qd
end
end
section
noncomputable section
open Set
open Y
open scoped Classical
namespace Qd
lemma QfS (v : ℕ → P0) (B : Set P0) (n : ℕ)
  (hn : 0 < n) (hv : ∀ i, i ≤ n → v i ∈ B) :
  ∃ S : ZI (Xj v n),
   ∀ ab ∈ S.intervals, Xj v n ab.1 ∈ B ∧ Xj v n ab.2 ∈ B := by
 induction n using Nat.strong_induction_on with
 | h n ih =>
  cases n with
  | zero => omega
  | succ n =>
   cases n with
   | zero =>
    refine ⟨ZI.segment (v 0) (v 1), ?_⟩
    intro ab hab
    have he : ab = (0,1) := Finset.mem_singleton.mp hab
    subst ab
    exact ⟨by simpa only [Xj, Path.source] using hv 0 (by omega),
     by simpa only [Xj, Path.target] using hv 1 le_rfl⟩
   | succ n =>
    obtain ⟨S,hS⟩ := ih (n+1) (by omega) (by omega) (fun i hi => hv i (by omega))
    let T := ZI.segment (v (n+1)) (v (n+2))
    refine ⟨S.trans T, S.QhN T B hS ?_⟩
    intro ab hab
    have he : ab = (0,1) := Finset.mem_singleton.mp hab
    subst ab
    exact ⟨by simpa only [Path.source] using hv (n+1) (by omega),
     by simpa only [Path.target] using hv (n+2) le_rfl⟩
def Qk.cast {a b c d : P0} {γ : Path a b}
  (P : Qk γ) (ha : c = a) (hb : d = b) :
  Qk (γ.cast ha hb) where
 pieces := P.pieces
 positive := P.positive
 knot := P.knot
 increasing := P.increasing
 first := P.first
 last := P.last
 affine := P.affine
lemma Qf1 {O : Set P0} {a b : P0}
  (P : Qr O a b) (hP : 0 < P.pieces) (B : Set P0)
  (hv : ∀ i, i ≤ P.pieces → P.vertices i ∈ B) :
  ∃ Q : Qk P.path, ∀ i, P.path (Q.knot i) ∈ B := by
 obtain ⟨S,hS⟩ := QfS P.vertices B P.pieces hP hv
 obtain ⟨Q,hQ⟩ := S.subdivision B (hv 0 (Nat.zero_le _)) (hv _ le_rfl) hS
 exact ⟨Q.cast P.first.symm P.last.symm, hQ⟩
end Qd
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
def Xr (D : Qc graph) : Set P0 :=
 Set.range D.vertex ∪ Qd.C0 D.toX0
theorem Qck [Fintype Vertex] (D : Qc graph) : (Xr D).Finite :=
 (Set.finite_range D.vertex).union D.crossings_finite
theorem QaN (D : Qc graph) (x : P0)
  (hx : x ∈ Qd.C0 D.toX0) (v : Vertex) : x ≠ D.vertex v := by
 obtain ⟨e,f,hef,⟨t,ht,he⟩,hf⟩ := hx
 intro hh
 exact D.interior_avoids_vertices e t ht v (he.trans hh)
theorem Qgw [Fintype Vertex] (D : Qc graph) (e : Edge) :
  ((D.edge e) ⁻¹' Xr D).Finite :=
 Set.Finite.preimage (D.edge_injective e).injOn (Qck D)
theorem QbJ (D : Qc graph) (e : Edge) :
  (0 : unitInterval) ∈ (D.edge e) ⁻¹' Xr D := by
 exact Or.inl ⟨graph.src e,(D.edge e).source.symm⟩
theorem QbY (D : Qc graph) (e : Edge) :
  (1 : unitInterval) ∈ (D.edge e) ⁻¹' Xr D := by
 exact Or.inl ⟨graph.dst e,(D.edge e).target.symm⟩
theorem WR (D : Qc graph) (e : Edge)
  (t : unitInterval) (ht : D.edge e t ∉ Xr D) : t ∈ Set.Ioo (0 : unitInterval) 1 := by
 have ht0 : t ≠ 0 := by
  intro he
  subst t
  exact ht (QbJ D e)
 have ht1 : t ≠ 1 := by
  intro he
  subst t
  exact ht (QbY D e)
 exact ⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm ht0),
  lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht1⟩
theorem Qa8 (D : Qc graph)
  (e f : Edge) (s t : unitInterval)
  (he : D.edge e s=D.edge f t) (hs : D.edge e s ∉ Xr D) : e=f := by
 by_contra hef
 have hsi := WR D e s hs
 have hti := WR D f t (he ▸ hs)
 exact hs (Or.inr ⟨e,f,hef,⟨s,hsi,rfl⟩,⟨t,hti,he.symm⟩⟩)
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
theorem QeH [Fintype Vertex] (D : Qc graph)
  (e : Edge) :
  ∃ k : ℕ, 0 < k ∧ ∃ t : Fin (k+1) → unitInterval,
   StrictMono t ∧ t 0=0 ∧ t (Fin.last k)=1 ∧
   Set.range t=(D.edge e) ⁻¹' Xr D := by
 obtain ⟨k,hk,t,ht,h0,h1,hR⟩ := WZ (Qgw D e).toFinset
  (by simpa using QbJ D e) (by simpa using QbY D e)
 exact ⟨k,hk,t,ht,h0,h1,by simpa using hR⟩
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
theorem QdB (D : Qd.Y0 graph)
  (P : ∀ e, Qk (D.edge e))
  (hmark : ∀ e t, D.edge e t ∈ Xr D.toQc → t ∈ Set.range (P e).knot)
  (e : Edge) (i : Fin (P e).pieces) (x : P0)
  (hx : x ∈ (P e).Qct i) (hm : x ∈ Xr D.toQc) :
  x=D.edge e ((P e).knot i.castSucc) ∨ x=D.edge e ((P e).knot i.succ) := by
 obtain ⟨t,ht⟩ := (P e).QaF i hx
 obtain ⟨j,hj⟩ := hmark e t (ht.symm ▸ hm)
 have he : D.edge e ((P e).knot j)=x := (congrArg (D.edge e) hj).trans ht
 have hh := (P e).QdL (D.edge_injective e) i j (he.symm ▸ hx)
 simpa only [he] using hh
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
theorem Qf2 (D : Qd.Y0 graph) (e f : Edge)
  (hef : e ≠ f) (x : P0) (hx : x ∈ Set.range (D.edge e)) (hy : x ∈ Set.range (D.edge f)) :
  x ∈ Xr D.toQc := by
 obtain ⟨s,hs⟩ := hx
 obtain ⟨t,ht⟩ := hy
 by_cases hs0 : s=0
 ·subst s
  exact Or.inl ⟨(graph.src e),by simpa using hs⟩
 by_cases hs1 : s=1
 ·subst s
  exact Or.inl ⟨(graph.dst e),by simpa using hs⟩
 by_cases ht0 : t=0
 ·subst t
  exact Or.inl ⟨(graph.src f),by simpa using ht⟩
 by_cases ht1 : t=1
 ·subst t
  exact Or.inl ⟨(graph.dst f),by simpa using ht⟩
 exact Or.inr ⟨e,f,hef,
  ⟨s,⟨lt_of_le_of_ne (show 0 ≤ s from s.property.1) (Ne.symm hs0),
   lt_of_le_of_ne (show s ≤ 1 from s.property.2) hs1⟩,hs⟩,
  ⟨t,⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm ht0),
   lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht1⟩,ht⟩⟩
abbrev QcQ {D : Qd.Y0 graph} (P : ∀ e, Qk (D.edge e)) :=
 (e : Edge) × Fin (P e).pieces
def ZK {D : Qd.Y0 graph} (P : ∀ e, Qk (D.edge e))
  (i : QcQ P) : P0 := D.edge i.1 ((P i.1).knot i.2.castSucc)
def Wh {D : Qd.Y0 graph} (P : ∀ e, Qk (D.edge e))
  (i : QcQ P) : P0 := D.edge i.1 ((P i.1).knot i.2.succ)
theorem Qge {D : Qd.Y0 graph}
  (P : ∀ e, Qk (D.edge e)) (i : QcQ P) :
  ZK P i ≠ Wh P i := by
 intro he
 have hh := D.edge_injective i.1 he
 exact ((P i.1).increasing (show i.2.castSucc < i.2.succ by change i.2.val < i.2.val+1; omega)).ne hh
theorem QeI (D : Qd.Y0 graph)
  (P : ∀ e, Qk (D.edge e))
  (hmark : ∀ e t, D.edge e t ∈ Xr D.toQc → t ∈ Set.range (P e).knot)
  (p q : QcQ P) (hpq : p ≠ q) (x : P0)
  (hx : x ∈ segment ℝ (ZK P p) (Wh P p))
  (hy : x ∈ segment ℝ (ZK P q) (Wh P q)) :
  (x=ZK P p ∨ x=Wh P p) ∧
   (x=ZK P q ∨ x=Wh P q) := by
 rcases p with ⟨e,i⟩
 rcases q with ⟨f,j⟩
 by_cases hef : e=f
 ·subst f
  have hij : i ≠ j := fun he => hpq (by subst j; rfl)
  exact ⟨(P e).Qcm (D.edge_injective e) i j hij x hx hy,
   (P e).Qcm (D.edge_injective e) j i (Ne.symm hij) x hy hx⟩
 ·have hm := Qf2 D e f hef x
   ((P e).QaF i hx) ((P f).QaF j hy)
  exact ⟨QdB D P hmark e i x hx hm,
   QdB D P hmark f j x hy hm⟩
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
variable  {D : Qd.Y0 graph}
def ZG (P : ∀ e, Qk (D.edge e)) : SimpleGraph P0 where
 Adj := fun a b => a ≠ b ∧ ∃ p : QcQ P,
  (a=ZK P p ∧ b=Wh P p) ∨
   (a=Wh P p ∧ b=ZK P p)
 symm := ⟨by
  rintro a b ⟨hab,p,hp⟩
  refine ⟨Ne.symm hab,p,?_⟩
  rcases hp with ⟨ha,hb⟩ | ⟨ha,hb⟩
  ·exact Or.inr ⟨hb,ha⟩
  ·exact Or.inl ⟨hb,ha⟩⟩
 loopless := ⟨by rintro a ⟨ha,_⟩; exact ha rfl⟩
theorem Qek (P : ∀ e, Qk (D.edge e))
  (p : QcQ P) :
  (ZG P).Adj (ZK P p) (Wh P p) :=
 ⟨Qge P p,p,Or.inl ⟨rfl,rfl⟩⟩
theorem QaB (a b c d x : P0) (hab : x=a ∨ x=b) (hcd : x=c ∨ x=d) :
  (a=c ∧ x=a) ∨ (a=d ∧ x=a) ∨ (b=c ∧ x=b) ∨ (b=d ∧ x=b) := by
 rcases hab with ha | hb <;> rcases hcd with hc | hd
 ·exact Or.inl ⟨ha.symm.trans hc,ha⟩
 ·exact Or.inr (Or.inl ⟨ha.symm.trans hd,ha⟩)
 ·exact Or.inr (Or.inr (Or.inl ⟨hb.symm.trans hc,hb⟩))
 ·exact Or.inr (Or.inr (Or.inr ⟨hb.symm.trans hd,hb⟩))
theorem Qel (P : ∀ e, Qk (D.edge e))
  (hmark : ∀ e t, D.edge e t ∈ Xr D.toQc → t ∈ Set.range (P e).knot) :
  Xk (ZG P) id := by
 refine ⟨Function.injective_id,?_⟩
 rintro a b c d ⟨hab,p,hp⟩ ⟨hcd,q,hq⟩ x hx hy
 by_cases hpq : p=q
 ·subst q
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases hq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·exact Or.inl ⟨rfl,rfl⟩
  ·exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  ·exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  ·exact Or.inl ⟨rfl,rfl⟩
 ·have hxp : x ∈ segment ℝ (ZK P p) (Wh P p) := by
   rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   ·exact hx
   ·simpa only [id_eq,segment_symm] using hx
  have hxq : x ∈ segment ℝ (ZK P q) (Wh P q) := by
   rcases hq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   ·exact hy
   ·simpa only [id_eq,segment_symm] using hy
  obtain ⟨hpe,hqe⟩ := QeI D P hmark p q hpq x hxp hxq
  have heab : x=a ∨ x=b := by
   rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   ·exact hpe
   ·exact hpe.symm
  have hecd : x=c ∨ x=d := by
   rcases hq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   ·exact hqe
   ·exact hqe.symm
  exact Or.inr (Or.inr (QaB a b c d x heab hecd))
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
variable  {D : Qd.Y0 graph}
theorem Qdj (P : ∀ e, Qk (D.edge e))
  (x : P0) (hpoint : ∀ e t, D.edge e t=x → t ∈ Set.range (P e).knot)
  (e : Edge) (i : Fin (P e).pieces) (hx : x ∈ (P e).Qct i) :
  x=D.edge e ((P e).knot i.castSucc) ∨ x=D.edge e ((P e).knot i.succ) := by
 obtain ⟨t,ht⟩ := (P e).QaF i hx
 obtain ⟨j,hj⟩ := hpoint e t ht
 have he : D.edge e ((P e).knot j)=x := (congrArg (D.edge e) hj).trans ht
 have hh := (P e).QdL (D.edge_injective e) i j (he.symm ▸ hx)
 simpa only [he] using hh
theorem Qbp (P : ∀ e, Qk (D.edge e))
  (x : P0) (hpoint : ∀ e t, D.edge e t=x → t ∈ Set.range (P e).knot)
  (a b : P0) (hab : (ZG P).Adj a b) (hx : x ∈ segment ℝ a b) :
  x=a ∨ x=b := by
 obtain ⟨hab,p,hp⟩ := hab
 rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 ·exact Qdj P x hpoint p.1 p.2 hx
 ·have hx' : x ∈ segment ℝ (ZK P p) (Wh P p) := by
   simpa only [segment_symm] using hx
  exact (Qdj P x hpoint p.1 p.2 hx').symm
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
variable  {D : Qd.Y0 graph}
theorem QgE (P : ∀ e, Qk (D.edge e))
  (e : Edge) (i : ℕ) (hi : i < (P e).pieces) :
  (ZG P).Adj ((P e).vertices i) ((P e).vertices (i+1)) := by
 let j : Fin (P e).pieces := ⟨i,hi⟩
 have h0 : (P e).vertices i=ZK P ⟨e,j⟩ := (P e).ZW j.castSucc
 have h1 : (P e).vertices (i+1)=Wh P ⟨e,j⟩ := (P e).ZW j.succ
 rw [h0,h1]
 exact Qek P ⟨e,j⟩
def QJ (P : ∀ e, Qk (D.edge e)) (e : Edge) :
  (ZG P).Walk (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))) :=
 (QaI (ZG P) (P e).vertices (P e).pieces
  (QgE P e)).copy (P e).QgW (P e).Qhi
theorem QcD (P : ∀ e, Qk (D.edge e)) (e : Edge) :
  (QJ P e).length=(P e).pieces := by
 simp only [QJ,SimpleGraph.Walk.length_copy,Qbf]
theorem Zj (P : ∀ e, Qk (D.edge e))
  (e : Edge) (i : ℕ) (hi : i ≤ (P e).pieces) :
  (QJ P e).getVert i=(P e).vertices i := by
 simp only [QJ,SimpleGraph.Walk.getVert_copy]
 exact Qdz _ _ _ _ i hi
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
variable  {D : Qd.Y0 graph}
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
theorem Qa6 {V : Type*} {G : SimpleGraph V} (pos : V → P0)
  {a b : V} (p : G.Walk a b) (x : P0) (hx : x ∈ Set.range (QG pos p)) :
  x=pos a ∨ ∃ i, i < p.length ∧ x ∈ segment ℝ (pos (p.getVert i)) (pos (p.getVert (i+1))) := by
 by_cases hp : p.length=0
 ·change x ∈ Set.range (Xj (fun i => pos (p.getVert i)) p.length) at hx
  rw [hp] at hx
  obtain ⟨t,ht⟩ := hx
  exact Or.inl (by simpa [Xj,p.getVert_zero] using ht.symm)
 ·exact Or.inr (WS _ _ (by omega) x hx)
variable  {D : Qd.Y0 graph}
theorem Qai (P : ∀ e, Qk (D.edge e))
  (e : Edge) (k : Fin ((P e).pieces+1)) :
  Set.range (QG id ((QJ P e).take k.val)) ⊆
   D.edge e '' Set.Icc (0 : unitInterval) ((P e).knot k) := by
 intro x hx
 rcases Qa6 id ((QJ P e).take k.val) x hx with he | ⟨i,hi,hxi⟩
 ·exact ⟨0,⟨le_rfl,((P e).knot k).property.1⟩,(D.edge e).source.trans he.symm⟩
 ·have hil : i < (P e).pieces := by
   rw [SimpleGraph.Walk.take_length,QcD] at hi
   omega
  have hik : i+1 ≤ k.val := by
   rw [SimpleGraph.Walk.take_length,QcD] at hi
   omega
  simp only [id_eq,SimpleGraph.Walk.take_getVert] at hxi
  rw [show min k.val i=i by omega,show min k.val (i+1)=i+1 by omega,
   Zj P e i (by omega),Zj P e (i+1) (by omega)] at hxi
  let j : Fin (P e).pieces := ⟨i,hil⟩
  have h0 : (P e).vertices i=D.edge e ((P e).knot j.castSucc) := (P e).ZW j.castSucc
  have h1 : (P e).vertices (i+1)=D.edge e ((P e).knot j.succ) := (P e).ZW j.succ
  rw [h0,h1] at hxi
  obtain ⟨t,ht⟩ := (P e).QaA j x hxi
  have hbetween := Qbm ((P e).knot j.castSucc) ((P e).knot j.succ) t
   ((P e).increasing.monotone (by change i ≤ i+1; omega))
  exact ⟨QY ((P e).knot j.castSucc) ((P e).knot j.succ) t,
   ⟨(QY _ _ t).property.1,hbetween.2.trans ((P e).increasing.monotone hik)⟩,ht⟩
theorem Qaj (P : ∀ e, Qk (D.edge e))
  (e : Edge) (k : Fin ((P e).pieces+1)) :
  Set.range (QG id ((QJ P e).drop k.val)) ⊆
   D.edge e '' Set.Icc ((P e).knot k) (1 : unitInterval) := by
 intro x hx
 rcases Qa6 id ((QJ P e).drop k.val) x hx with he | ⟨i,hi,hxi⟩
 ·refine ⟨(P e).knot k,⟨le_rfl,((P e).knot k).property.2⟩,?_⟩
  have hh : (QJ P e).getVert k.val=D.edge e ((P e).knot k) :=
   (Zj P e k.val (by omega)).trans ((P e).ZW k)
  exact hh.symm.trans he.symm
 ·have hil : k.val+i < (P e).pieces := by
   rw [SimpleGraph.Walk.drop_length,QcD] at hi
   omega
  simp only [id_eq,SimpleGraph.Walk.drop_getVert] at hxi
  rw [Zj P e (k.val+i) (by omega),
   Zj P e (k.val+(i+1)) (by omega)] at hxi
  let j : Fin (P e).pieces := ⟨k.val+i,hil⟩
  have h0 : (P e).vertices (k.val+i)=D.edge e ((P e).knot j.castSucc) := (P e).ZW j.castSucc
  have h1 : (P e).vertices (k.val+(i+1))=D.edge e ((P e).knot j.succ) := by
   have hh : (P e).vertices (k.val+i+1)=D.edge e ((P e).knot j.succ) := (P e).ZW j.succ
   simpa only [Nat.add_assoc] using hh
  rw [h0,h1] at hxi
  obtain ⟨t,ht⟩ := (P e).QaA j x hxi
  have hbetween := Qbm ((P e).knot j.castSucc) ((P e).knot j.succ) t
   ((P e).increasing.monotone (by change k.val+i ≤ k.val+i+1; omega))
  refine ⟨QY ((P e).knot j.castSucc) ((P e).knot j.succ) t,⟨?_,?_⟩,ht⟩
  ·exact ((P e).increasing.monotone (show k ≤ j.castSucc by change k.val ≤ k.val+i; omega)).trans hbetween.1
  ·exact (QY _ _ t).property.2
end Qb
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
abbrev Xh (D : Qc graph) := ↥(Xr D)
theorem QgS [Fintype Vertex] [Fintype Edge] (D : Qc graph) :
  ∃ δ : Edge → ℝ, ∃ r : ℝ, (∀ e, 0 < δ e) ∧ 0 < r ∧
   (∀ x y : Xh D, x ≠ y →
    Disjoint (QO x.val r) (QO y.val r)) ∧
   (∀ e (x : Xh D) t, D.edge e t ∈ QO x.val r →
    ∃ u : unitInterval, D.edge e u=x.val ∧ t ∈ QX u (δ e)) ∧
   (∀ e u v, D.edge e u ∈ Xr D → D.edge e v ∈ Xr D → u ≠ v →
    Disjoint (closure (QX u (δ e)))
     (closure (QX v (δ e)))) := by
 let : Fintype (Xh D) := (Qck D).fintype
 let : DecidableEq (Xh D) := Classical.decEq _
 obtain ⟨δ,r,hδ,hr,hd,hv,hs⟩ := QdE
  (fun e => D.edge e) (fun e => (D.edge e).continuous) D.edge_injective
  (fun x : Xh D => x.val) Subtype.val_injective
 refine ⟨δ,r,hδ,hr,hd,hv,?_⟩
 intro e u v hu hv huv
 exact hs e u v ⟨⟨D.edge e u,hu⟩,rfl⟩ ⟨⟨D.edge e v,hv⟩,rfl⟩ huv
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
structure Qa (D : Qc graph) where
 radius : ℝ
 radius_pos : 0 < radius
 XQ : ∀ x y : Xh D, x ≠ y →
  Disjoint (QO x.val radius) (QO y.val radius)
 count : Edge → ℕ
 count_pos : ∀ e, 0 < count e
 node : ∀ e, Fin (count e+1) → unitInterval
 increasing : ∀ e, StrictMono (node e)
 first : ∀ e, node e 0=0
 last : ∀ e, node e (Fin.last (count e))=1
 Qc4 : ∀ e, Set.range (node e)=(D.edge e) ⁻¹' Xr D
 XD : ∀ e i, W3 (D.edge e) (D.edge e (node e i)) radius (node e i)
 separated : ∀ e i j, i < j → (XD e i).leave < (XD e j).enter
 Qc5 : ∀ e (x : Xh D) t,
  D.edge e t ∈ QO x.val radius → ∃ u, D.edge e u=x.val
theorem Qca [Fintype Vertex] [Fintype Edge] (D : Qc graph) : Nonempty (Qa D) := by
 classical
 obtain ⟨δ,r,hδ,hr,hdisks,hvisits,hparam⟩ := QgS D
 choose k hk τ hτ h0 h1 hR using (fun e => QeH D e)
 have hnode (e : Edge) (i : Fin (k e+1)) : D.edge e (τ e i) ∈ Xr D := by
  change τ e i ∈ (D.edge e) ⁻¹' Xr D
  rw [← hR e]
  exact ⟨i,rfl⟩
 have hex (e : Edge) (i : Fin (k e+1)) :
   Nonempty (W3 (D.edge e) (D.edge e (τ e i)) r (τ e i)) :=
  Qha (D.edge e) (D.edge e (τ e i)) r (τ e i)
   (by simpa [Qg] using sq_pos_of_pos hr)
 let P (e : Edge) (i : Fin (k e+1)) := Classical.choice (hex e i)
 have hlocal (e : Edge) (i : Fin (k e+1)) (t : unitInterval)
   (ht : D.edge e t ∈ QO (D.edge e (τ e i)) r) :
   t ∈ QX (τ e i) (δ e) := by
  obtain ⟨u,hu,hh⟩ := hvisits e ⟨D.edge e (τ e i),hnode e i⟩ t ht
  have he : u=τ e i := D.edge_injective e hu
  simpa [he] using hh
 have hsep (e : Edge) (i j : Fin (k e+1)) (hij : i < j) :
   (P e i).leave < (P e j).enter := by
  apply Qg1 (P e i) (P e j) (hτ e hij) (hδ e)
  ·exact hparam e (τ e i) (τ e j) (hnode e i) (hnode e j) ((hτ e).injective.ne (ne_of_lt hij))
  ·exact hlocal e i _ (P e i).Qh1
  ·exact hlocal e j _ (P e j).Qh0
 exact ⟨{
  radius := r
  radius_pos := hr
  XQ := hdisks
  count := k
  count_pos := hk
  node := τ
  increasing := hτ
  first := h0
  last := h1
  Qc4 := hR
  XD := P
  separated := hsep
  Qc5 := fun e x t ht => by
   obtain ⟨u,hu,_⟩ := hvisits e x t ht
   exact ⟨u,hu⟩ }⟩
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qa
variable  {D : Qc graph}
abbrev Xm (C : Qa D) := (e : Edge) × Fin (C.count e)
theorem QdO (C : Qa D) (e : Edge) (i : Fin (C.count e+1)) :
  D.edge e (C.node e i) ∈ Xr D := by
 change C.node e i ∈ (D.edge e) ⁻¹' Xr D
 rw [← C.Qc4 e]
 exact ⟨i,rfl⟩
def QbG (C : Qa D) (i : C.Xm) : Xh D :=
 ⟨D.edge i.1 (C.node i.1 i.2.castSucc),C.QdO i.1 i.2.castSucc⟩
def Qcw (C : Qa D) (i : C.Xm) : Xh D :=
 ⟨D.edge i.1 (C.node i.1 i.2.succ),C.QdO i.1 i.2.succ⟩
def Zu (C : Qa D) (i : C.Xm) : P0 :=
 D.edge i.1 (C.XD i.1 i.2.castSucc).leave
def Wv (C : Qa D) (i : C.Xm) : P0 :=
 D.edge i.1 (C.XD i.1 i.2.succ).enter
def arc (C : Qa D) (i : C.Xm) : Path (C.Zu i) (C.Wv i) :=
 Qg2 (D.edge i.1) (C.node i.1) C.radius (C.XD i.1) i.2
theorem Qdo (C : Qa D) (i : C.Xm) :
  (C.XD i.1 i.2.castSucc).leave < (C.XD i.1 i.2.succ).enter :=
 C.separated i.1 i.2.castSucc i.2.succ (by change i.2.val < i.2.val+1; omega)
theorem Qbs (C : Qa D) (i : C.Xm) : C.Zu i ≠ C.Wv i := by
 intro he
 exact (C.Qdo i).ne (D.edge_injective i.1 he)
theorem QfP (C : Qa D) (i : C.Xm) :
  Set.range (C.arc i)=D.edge i.1 '' Set.Icc (C.XD i.1 i.2.castSucc).leave (C.XD i.1 i.2.succ).enter :=
 Qet (D.edge i.1) _ _ (C.Qdo i)
theorem QeA (C : Qa D) (i : C.Xm) (x : P0)
  (hx : x ∈ Set.range (C.arc i)) : x ∉ Xr D := by
 rw [C.QfP] at hx
 obtain ⟨t,ht,rfl⟩ := hx
 intro hh
 have hp : t ∈ Set.range (C.node i.1) := by rw [C.Qc4]; exact hh
 exact Qdx (D.edge i.1) (C.node i.1) (C.increasing i.1)
  (C.first i.1) (C.last i.1) C.radius (C.XD i.1) i.2 t ht hp
theorem Qf3 (C : Qa D) (i : C.Xm) (t : unitInterval)
  (ht : t ∈ Set.Ioo (C.XD i.1 i.2.castSucc).leave (C.XD i.1 i.2.succ).enter) :
  D.edge i.1 t ∈ ZO (fun x : Xh D => x.val) C.radius := by
 intro x
 apply lt_of_not_ge
 intro hh
 obtain ⟨u,hu⟩ := C.Qc5 i.1 x t hh
 have hmu : u ∈ Set.range (C.node i.1) := by
  rw [C.Qc4]
  change D.edge i.1 u ∈ Xr D
  rw [hu]
  exact x.property
 obtain ⟨j,hj⟩ := hmu
 have hc : D.edge i.1 (C.node i.1 j)=x.val := (congrArg (D.edge i.1) hj).trans hu
 have hv := (C.XD i.1 j).QhK t (by rw [hc]; exact hh)
 by_cases hji : j ≤ i.2.castSucc
 ·have hm := (Qey (D.edge i.1) (C.node i.1) C.radius
   (C.XD i.1) (C.separated i.1)).monotone hji
  exact ht.1.not_ge (hv.2.trans hm)
 ·have hij : i.2.succ ≤ j := by
   change i.2.val+1 ≤ j.val
   have hn : ¬ j.val ≤ i.2.val := hji
   omega
  have hm := (Qb5 (D.edge i.1) (C.node i.1) C.radius
   (C.XD i.1) (C.separated i.1)).monotone hij
  exact ht.2.not_ge (hm.trans hv.1)
theorem Qhe (C : Qa D) (i : C.Xm) (t : unitInterval)
  (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
  C.arc i t ∈ ZO (fun x : Xh D => x.val) C.radius := by
 exact C.Qf3 i _ (ZQ _ _ t (C.Qdo i) ht)
theorem Qcg (C : Qa D) (i : C.Xm) :
  Qg (C.Zu i-(C.QbG i).val)=C.radius^2 := by
 exact (C.XD i.1 i.2.castSucc).Qfx
  ((C.Qdo i).trans_le (show (C.XD i.1 i.2.succ).enter ≤ 1 from (C.XD i.1 i.2.succ).enter.property.2))
theorem QcJ (C : Qa D) (i : C.Xm) :
  Qg (C.Wv i-(C.Qcw i).val)=C.radius^2 := by
 exact (C.XD i.1 i.2.succ).Qfw
  ((show 0 ≤ (C.XD i.1 i.2.castSucc).leave from (C.XD i.1 i.2.castSucc).leave.property.1).trans_lt (C.Qdo i))
end Qb.Qa
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qa
variable  {D : Qc graph}
theorem QbB (C : Qa D) (p q : C.Xm) (hpq : p ≠ q) :
  Disjoint (Set.range (C.arc p)) (Set.range (C.arc q)) := by
 apply Set.disjoint_left.mpr
 intro x hx hy
 have hxm := C.QeA p x hx
 rcases p with ⟨e,i⟩
 rcases q with ⟨f,j⟩
 rw [C.QfP] at hx hy
 obtain ⟨s,hs,hsx⟩ := hx
 obtain ⟨t,ht,htx⟩ := hy
 have hef : e=f := Qa8 D e f s t (hsx.trans htx.symm)
  (hsx.symm ▸ hxm)
 subst f
 have hst : s=t := D.edge_injective e (hsx.trans htx.symm)
 rw [← hst] at ht
 have hij : i ≠ j := by
  intro he
  subst j
  exact hpq rfl
 rcases lt_or_gt_of_ne hij with hij | hji
 ·exact Set.disjoint_left.mp
   (Qak (D.edge e) (C.node e) C.radius (C.XD e) (C.separated e) i j hij) hs ht
 ·exact Set.disjoint_left.mp
   (Qak (D.edge e) (C.node e) C.radius (C.XD e) (C.separated e) j i hji) ht hs
end Qb.Qa
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qa
variable  {D : Qc graph}
abbrev Port (C : Qa D) := C.Xm × Bool
def Qj (C : Qa D) (p : C.Port) : P0 :=
 if p.2 then C.Wv p.1 else C.Zu p.1
def Qab (C : Qa D) (p : C.Port) : Xh D :=
 if p.2 then C.Qcw p.1 else C.QbG p.1
theorem QbV (C : Qa D) (p : C.Port) :
  C.Qj p ∈ Set.range (C.arc p.1) := by
 rcases p with ⟨i,flag⟩
 cases flag
 ·exact ⟨0,(C.arc i).source⟩
 ·exact ⟨1,(C.arc i).target⟩
theorem Q7 (C : Qa D) : Function.Injective C.Qj := by
 rintro ⟨i,s⟩ ⟨j,t⟩ he
 have hij : i=j := by
  by_contra h
  exact Set.disjoint_left.mp (C.QbB i j h)
   (C.QbV (i,s)) (he.symm ▸ C.QbV (j,t))
 subst j
 have hst : s=t := by
  cases s <;> cases t
  ·rfl
  ·exact False.elim (C.Qbs i he)
  ·exact False.elim (C.Qbs i he.symm)
  ·rfl
 subst t
 rfl
theorem ZH (C : Qa D) (p : C.Port) :
  Qg (C.Qj p-(C.Qab p).val)=C.radius^2 := by
 rcases p with ⟨i,flag⟩
 cases flag
 ·exact C.Qcg i
 ·exact C.QcJ i
abbrev Xg (C : Qa D) (x : Xh D) := {p : C.Port // C.Qab p=x}
theorem Ws (C : Qa D) (x : Xh D) (p : C.Xg x) :
  Qg (C.Qj p.val-x.val)=C.radius^2 := by
 simpa only [p.property] using C.ZH p.val
end Qb.Qa
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qa
variable  {D : Qc graph}
abbrev Qv (C : Qa D) :=
 (e : Edge) × {i : Fin (C.count e+1) // 0 < i.val ∧ i.val < C.count e}
def Qn (C : Qa D) (p : C.Qv) : Xh D :=
 ⟨D.edge p.1 (C.node p.1 p.2.val),C.QdO p.1 p.2.val⟩
def Z1 (C : Qa D) (p : C.Qv) : C.Xm :=
 ⟨p.1,⟨p.2.val.val-1,by have h := p.2.property; omega⟩⟩
def QaO (C : Qa D) (p : C.Qv) : C.Xm :=
 ⟨p.1,⟨p.2.val.val,p.2.property.2⟩⟩
def QC (C : Qa D) (p : C.Qv) : C.Port := (C.Z1 p,true)
def QD (C : Qa D) (p : C.Qv) : C.Port := (C.QaO p,false)
theorem Qdf (C : Qa D) (p : C.Qv) :
  (C.Z1 p).2.succ=p.2.val := by
 apply Fin.ext
 change p.2.val.val-1+1=p.2.val.val
 have h := p.2.property.1
 omega
theorem QbW (C : Qa D) (p : C.Qv) :
  C.Qab (C.QC p)=C.Qn p := by
 apply Subtype.ext
 change D.edge p.1 (C.node p.1 (C.Z1 p).2.succ)=D.edge p.1 (C.node p.1 p.2.val)
 rw [C.Qdf]
theorem QbX (C : Qa D) (p : C.Qv) :
  C.Qab (C.QD p)=C.Qn p := rfl
theorem QdQ (C : Qa D) (p : C.Qv) :
  C.Qj (C.QC p)=D.edge p.1 (C.XD p.1 p.2.val).enter := by
 change D.edge p.1 (C.XD p.1 (C.Z1 p).2.succ).enter=_
 rw [C.Qdf]
theorem QdR (C : Qa D) (p : C.Qv) :
  C.Qj (C.QD p)=D.edge p.1 (C.XD p.1 p.2.val).leave := rfl
theorem Zi (C : Qa D) (p : C.Qv) :
  C.node p.1 p.2.val ∈ Set.Ioo (0 : unitInterval) 1 := by
 constructor
 ·rw [← C.first p.1]
  exact C.increasing p.1 (show (0 : Fin (C.count p.1+1)) < p.2.val from p.2.property.1)
 ·rw [← C.last p.1]
  exact C.increasing p.1 (show p.2.val < Fin.last (C.count p.1) from p.2.property.2)
theorem Wr (C : Qa D) (p : C.Qv) :
  (C.Qn p).val ∈ Qd.C0 D.toX0 := by
 have hm := (C.Qn p).property
 rcases hm with ⟨v,hv⟩ | hcross
 ·exact False.elim (D.interior_avoids_vertices p.1 (C.node p.1 p.2.val)
   (C.Zi p) v hv.symm)
 ·exact hcross
def Qy (C : Qa D) (p : C.Qv) :
  Path (C.Qj (C.QC p)) (C.Qj (C.QD p)) :=
 Path.segment _ _
theorem Qcq (C : Qa D) (p : C.Qv) :
  Function.Injective (C.Qy p) := by
 apply Path.segment_injective_of_ne
 intro he
 rw [C.QdQ,C.QdR] at he
 exact (C.XD p.1 p.2.val).QcN.ne (D.edge_injective p.1 he)
end Qb.Qa
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qa
variable  {D : Qc graph}
def QE (_C : Qa D) (v : Vertex) : Xh D :=
 ⟨D.vertex v,Or.inl ⟨v,rfl⟩⟩
theorem QaC (C : Qa D) : Function.Injective C.QE := by
 intro v w he
 exact D.vertex_injective (congrArg Subtype.val he)
theorem Qa9 [Fintype Edge] (C : Qa D) :
  ∃ v : Vertex → P0, Function.Injective v ∧
   (∀ i, Qg (v i-D.vertex i) < C.radius^2) ∧
   (∀ i (p : C.Xg (C.QE i)), v i ≠ C.Qj p.val) ∧
   (∀ i (p q : C.Xg (C.QE i)), p ≠ q →
    Xf (C.Qj p.val-v i) (C.Qj q.val-v i) ≠ 0) := by
 classical
 have hex (i : Vertex) : ∃ v : P0,
   Qg (v-D.vertex i) < C.radius^2 ∧
   (∀ p : C.Xg (C.QE i), v ≠ C.Qj p.val) ∧
   (∀ p q : C.Xg (C.QE i), p ≠ q → Xf (C.Qj p.val-v) (C.Qj q.val-v) ≠ 0) :=
  Qgs (D.vertex i) C.radius C.radius_pos
   (fun p : C.Xg (C.QE i) => C.Qj p.val)
   (C.Q7.comp Subtype.val_injective) (C.Ws (C.QE i))
 choose v hv hne hdet using hex
 refine ⟨v,?_,hv,hne,hdet⟩
 intro i j he
 by_contra hij
 have hd := C.XQ (C.QE i) (C.QE j) (C.QaC.ne hij)
 have hi : v i ∈ QO (C.QE i).val C.radius := (hv i).le
 have hj : v j ∈ QO (C.QE j).val C.radius := (hv j).le
 exact Set.disjoint_left.mp hd hi (he.symm ▸ hj)
theorem QaP (C : Qa D) (v : Vertex → P0)
  (hv : ∀ i, Qg (v i-D.vertex i) < C.radius^2)
  (i : Vertex) (p : C.Xg (C.QE i)) :
  Function.Injective (Path.segment (v i) (C.Qj p.val)) := by
 apply Path.segment_injective_of_ne
 intro he
 have h := hv i
 have hp : Qg (C.Qj p.val-D.vertex i)=C.radius^2 := C.Ws (C.QE i) p
 rw [he,hp] at h
 exact lt_irrefl _ h
theorem QaZ (C : Qa D) (v : Vertex → P0)
  (hv : ∀ i, Qg (v i-D.vertex i) < C.radius^2)
  (i : Vertex) (p : C.Xg (C.QE i)) (t : unitInterval)
  (ht : t < 1) : Qg ((Path.segment (v i) (C.Qj p.val)) t-D.vertex i) < C.radius^2 := by
 simp only [Path.segment_apply,AffineMap.lineMap_apply_module]
 exact QfQ (D.vertex i) (v i) (C.Qj p.val) C.radius (hv i)
  (C.Ws (C.QE i) p) t.val ⟨t.property.1,ht⟩
end Qb.Qa
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qa
variable  {D : Qc graph}
theorem QZ (C : Qa D) (p q : C.Qv)
  (he : p.1=q.1) (hm : C.Qn p=C.Qn q) : p=q := by
 rcases p with ⟨e,i⟩
 rcases q with ⟨f,j⟩
 change e=f at he
 subst f
 congr 1
 apply Subtype.ext
 exact (C.increasing e).injective (D.edge_injective e (congrArg Subtype.val hm))
theorem QcA (C : Qa D) : Function.Injective C.QC := by
 intro p q he
 apply C.QZ p q (congrArg (fun x : C.Port => x.1.1) he)
 have hh := congrArg C.Qab he
 simpa only [C.QbW] using hh
theorem QcB (C : Qa D) : Function.Injective C.QD := by
 intro p q he
 apply C.QZ p q (congrArg (fun x : C.Port => x.1.1) he)
 have hh := congrArg C.Qab he
 simpa only [C.QbX] using hh
theorem Xt (C : Qa D) (p q : C.Qv) :
  C.QC p ≠ C.QD q := by
 intro he
 have hh : true=false := congrArg Prod.snd he
 cases hh
theorem XG (C : Qa D) (p : C.Qv) :
  Qg (C.Qj (C.QC p)-(C.Qn p).val)=C.radius^2 := by
 simpa only [C.QbW] using C.ZH (C.QC p)
theorem XH (C : Qa D) (p : C.Qv) :
  Qg (C.Qj (C.QD p)-(C.Qn p).val)=C.radius^2 := by
 simpa only [C.QbX] using C.ZH (C.QD p)
theorem Zk (C : Qa D) (p q : C.Qv)
  (hpq : p ≠ q) (hm : C.Qn p=C.Qn q) :
  QaY (C.Qj (C.QC p)) (C.Qj (C.QD p))
   (C.Qj (C.QC q)) (C.Qj (C.QD q)) := by
 apply Qcx (C.Qn p).val _ _ _ _ C.radius
 ·exact C.XG p
 ·exact C.XH p
 ·simpa only [hm] using C.XG q
 ·simpa only [hm] using C.XH q
 ·exact C.Q7.ne (C.Xt p p)
 ·exact C.Q7.ne (C.Xt q q)
 ·exact C.Q7.ne (C.QcA.ne hpq)
 ·exact C.Q7.ne (C.Xt p q)
 ·exact C.Q7.ne (Ne.symm (C.Xt q p))
 ·exact C.Q7.ne (C.QcB.ne hpq)
theorem Qbc (C : Qa D) (p q r : C.Qv)
  (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
  (hpqM : C.Qn p=C.Qn q) (hprM : C.Qn p=C.Qn r) : False := by
 have heq : p.1 ≠ q.1 := fun he => hpq (C.QZ p q he hpqM)
 have her : p.1 ≠ r.1 := fun he => hpr (C.QZ p r he hprM)
 have hqrM : C.Qn q=C.Qn r := hpqM.symm.trans hprM
 have hfr : q.1 ≠ r.1 := fun he => hqr (C.QZ q r he hqrM)
 have hp : (C.Qn p).val ∈ Qd.E0 D.toX0 p.1 :=
  ⟨C.node p.1 p.2.val,C.Zi p,rfl⟩
 have hq : (C.Qn p).val ∈ Qd.E0 D.toX0 q.1 := by
  rw [hpqM]
  exact ⟨C.node q.1 q.2.val,C.Zi q,rfl⟩
 have hr : (C.Qn p).val ∈ Qd.E0 D.toX0 r.1 := by
  rw [hprM]
  exact ⟨C.node r.1 r.2.val,C.Zi r,rfl⟩
 have hmem : (C.Qn p).val ∈ Qd.E0 D.toX0 p.1 ∩
   Qd.E0 D.toX0 q.1 ∩ Qd.E0 D.toX0 r.1 := ⟨⟨hp,hq⟩,hr⟩
 rw [D.no_triples p.1 q.1 r.1 heq her hfr] at hmem
 exact hmem
end Qb.Qa
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qa
variable  {D : Qc graph}
def Qbu (C : Qa D) (e : Edge) : C.Xm :=
 ⟨e,⟨0,C.count_pos e⟩⟩
def Qa0 (C : Qa D) (e : Edge) : C.Xm :=
 ⟨e,⟨C.count e-1,by have h := C.count_pos e; omega⟩⟩
theorem Qgt (C : Qa D) (e : Edge) :
  (C.Qa0 e).2.succ=Fin.last (C.count e) := by
 apply Fin.ext
 have h := C.count_pos e
 change C.count e-1+1=C.count e
 omega
theorem QfY (C : Qa D) (e : Edge) :
  C.QbG (C.Qbu e)=C.QE (graph.src e) := by
 apply Subtype.ext
 change D.edge e (C.node e 0)=D.vertex (graph.src e)
 rw [C.first,Path.source]
theorem Qgu (C : Qa D) (e : Edge) :
  C.Qcw (C.Qa0 e)=C.QE (graph.dst e) := by
 apply Subtype.ext
 change D.edge e (C.node e (C.Qa0 e).2.succ)=D.vertex (graph.dst e)
 rw [C.Qgt,C.last,Path.target]
def Wd (C : Qa D) (e : Edge) : C.Xg (C.QE (graph.src e)) :=
 ⟨(C.Qbu e,false),C.QfY e⟩
def WE (C : Qa D) (e : Edge) : C.Xg (C.QE (graph.dst e)) :=
 ⟨(C.Qa0 e,true),C.Qgu e⟩
end Qb.Qa
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
theorem Qch (z a b : P0) (r : ℝ)
  (ha : Qg (a-z)=r^2) (hb : Qg (b-z)=r^2)
  (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
  Qg (Qo a b t-z) ≤ r^2 := by
 have he : Qg (Qo a b t-z)=
   (1-t)*Qg (a-z)+t*Qg (b-z)-t*(1-t)*Qg (b-a) := by
  dsimp [Qg,Qo]
  ring
 have hnon : 0 ≤ t*(1-t)*Qg (b-a) := by
  apply mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  dsimp [Qg]
  positivity
 rw [he,ha,hb]
 linarith
namespace Qa
variable  {D : Qc graph}
theorem Xy (C : Qa D) (p : C.Qv) :
  Set.range (C.Qy p) ⊆ QO (C.Qn p).val C.radius := by
 rintro x ⟨t,rfl⟩
 change Qg ((Path.segment _ _) t-(C.Qn p).val) ≤ C.radius^2
 simp only [Path.segment_apply,AffineMap.lineMap_apply_module]
 exact Qch _ _ _ _ (C.XG p) (C.XH p) t.val t.property
theorem ZR (C : Qa D) (p : C.Qv)
  (t : unitInterval) (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
  Qg (C.Qy p t-(C.Qn p).val) < C.radius^2 := by
 change Qg ((Path.segment _ _) t-(C.Qn p).val) < C.radius^2
 simp only [Path.segment_apply,AffineMap.lineMap_apply_module]
 exact Qb6 _ _ _ _ (C.XG p) (C.XH p)
  (C.Q7.ne (C.Xt p p)) t.val ht
theorem ZS (C : Qa D) (p q : C.Qv)
  (hm : C.Qn p ≠ C.Qn q) :
  Disjoint (Set.range (C.Qy p)) (Set.range (C.Qy q)) :=
 (C.XQ _ _ hm).mono (C.Xy p) (C.Xy q)
theorem Qbt (C : Qa D) (p : C.Port) (x : Xh D)
  (hx : C.Qab p ≠ x) : C.radius^2 < Qg (C.Qj p-x.val) := by
 apply lt_of_not_ge
 intro hh
 have hp : C.Qj p ∈ QO (C.Qab p).val C.radius := (C.ZH p).le
 exact Set.disjoint_left.mp (C.XQ _ _ hx) hp hh
theorem WT (C : Qa D) (p : C.Port) (x : Xh D) :
  C.radius^2 ≤ Qg (C.Qj p-x.val) := by
 by_cases he : C.Qab p=x
 ·have hp := C.ZH p
  rw [he] at hp
  exact hp.ge
 ·exact (C.Qbt p x he).le
theorem Zm (C : Qa D) (p : C.Qv)
  (v : Vertex) :
  Disjoint (Set.range (C.Qy p)) (QO (D.vertex v) C.radius) := by
 have hn : C.Qn p ≠ C.QE v := by
  intro he
  exact QaN D (C.Qn p).val (C.Wr p) v (congrArg Subtype.val he)
 exact (C.XQ _ _ hn).mono (C.Xy p) Set.Subset.rfl
end Qa
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qa
variable  {D : Qc graph}
theorem W9 (C : Qa D) (p q r : C.Qv)
  (hpq : p ≠ q) (hpqM : C.Qn p=C.Qn q) (hprM : C.Qn p=C.Qn r) :
  r=p ∨ r=q := by
 by_cases hrp : r=p
 ·exact Or.inl hrp
 by_cases hrq : r=q
 ·exact Or.inr hrq
 exact False.elim (C.Qbc p q r hpq (Ne.symm hrp) (Ne.symm hrq) hpqM hprM)
def Qac (C : Qa D) (w : Xh D) : Set P0 :=
 {x | ∃ p q : C.Qv, p ≠ q ∧ C.Qn p=w ∧ C.Qn q=w ∧
  x ∈ Set.range (C.Qy p) ∧ x ∈ Set.range (C.Qy q)}
theorem Qbl (C : Qa D) (w : Xh D) :
  (C.Qac w).Subsingleton := by
 rintro x ⟨p,q,hpq,hp,hq,hxp,hxq⟩ y ⟨r,s,hrs,hr,hs,hyr,hys⟩
 have hpm : C.Qn p=C.Qn q := hp.trans hq.symm
 have hrpair := C.W9 p q r hpq hpm (hp.trans hr.symm)
 have hspair := C.W9 p q s hpq hpm (hp.trans hs.symm)
 have hunique := QaR _ _ _ _
  (C.Zk p q hpq hpm)
 rcases hrpair with rfl | rfl <;> rcases hspair with rfl | rfl
 ·exact False.elim (hrs rfl)
 ·exact hunique ⟨hxp,hxq⟩ ⟨hyr,hys⟩
 ·exact hunique ⟨hxp,hxq⟩ ⟨hys,hyr⟩
 ·exact False.elim (hrs rfl)
theorem XC (C : Qa D) (p q : C.Qv) {x : P0}
  (hp : x ∈ Set.range (C.Qy p)) (hq : x ∈ Set.range (C.Qy q)) :
  C.Qn p=C.Qn q := by
 by_contra h
 exact Set.disjoint_left.mp (C.ZS p q h) hp hq
def ZD (C : Qa D) : Set P0 :=
 {x | ∃ p q : C.Qv, p ≠ q ∧ x ∈ Set.range (C.Qy p) ∧ x ∈ Set.range (C.Qy q)}
theorem Xv (C : Qa D) {x : P0} (hx : x ∈ C.ZD) :
  ∃ w : Xh D, w.val ∈ Qd.C0 D.toX0 ∧ x ∈ C.Qac w := by
 obtain ⟨p,q,hpq,hp,hq⟩ := hx
 refine ⟨C.Qn p,C.Wr p,p,q,hpq,rfl,?_,hp,hq⟩
 exact (C.XC p q hp hq).symm
end Qb.Qa
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qa
open scoped Classical
variable  {D : Qc graph}
def XP (C : Qa D) (x : P0) : P0 :=
 if hx : x ∈ C.ZD then (C.Xv hx).choose.val else 0
theorem Qaf (C : Qa D) :
  Set.MapsTo C.XP C.ZD (Qd.C0 D.toX0) := by
 intro x hx
 have hh := (C.Xv hx).choose_spec.1
 simpa only [XP,dif_pos hx] using hh
theorem Qas (C : Qa D) :
  Set.InjOn C.XP C.ZD := by
 intro x hx y hy he
 let w : Xh D := (C.Xv hx).choose
 let v : Xh D := (C.Xv hy).choose
 have hwx : x ∈ C.Qac w := (C.Xv hx).choose_spec.2
 have hvy : y ∈ C.Qac v := (C.Xv hy).choose_spec.2
 have hvw : w=v := by
  apply Subtype.ext
  simpa only [XP,dif_pos hx,dif_pos hy] using he
 rw [← hvw] at hvy
 exact (C.Qbl w) hwx hvy
theorem QbL (C : Qa D) : C.ZD.Finite :=
 Set.Finite.of_injOn C.Qaf C.Qas D.crossings_finite
theorem QgF (C : Qa D) :
  C.ZD.ncard ≤ Qaq D := by
 calc
  C.ZD.ncard ≤ (Qd.C0 D.toX0).ncard :=
   Set.ncard_le_ncard_of_injOn C.XP C.Qaf
    C.Qas D.crossings_finite
  _ = Qaq D := Set.ncard_eq_toFinset_card _ D.crossings_finite
end Qb.Qa
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
variable  {D : Qc graph}
structure Qe (C : Qa D) where
 chain : ∀ i : C.Xm, Qr Set.univ (C.Zu i) (C.Wv i)
 injective : ∀ i, Function.Injective (chain i).path
 outside : ∀ i t, t ∈ Set.Ioo (0 : unitInterval) 1 →
  (chain i).path t ∈ ZO (fun x : Xh D => x.val) C.radius
 disjoint : ∀ i j, i ≠ j → Disjoint (Set.range (chain i).path) (Set.range (chain j).path)
theorem QbS [Fintype Vertex] [Fintype Edge] (C : Qa D) : Nonempty (Qe C) := by
 classical
 let : Fintype (Xh D) := (Qck D).fintype
 obtain ⟨U,P,hU,hP,hout,hdisjoint⟩ := QeC
  (fun x : Xh D => x.val) C.radius C.radius_pos C.XQ
  C.QbG C.Qcw C.Zu C.Wv C.Qbs
  C.Qcg C.QcJ C.arc C.QbB C.Qhe
 exact ⟨{
  chain := fun i => (P i).widen (Set.subset_univ _)
  injective := hP
  outside := hout
  disjoint := hdisjoint }⟩
namespace Qe
variable {C : Qa D}
theorem Wa (E : Qe C) (i : C.Xm) (t : unitInterval)
  (x : Xh D) : C.radius^2 ≤ Qg ((E.chain i).path t-x.val) := by
 by_cases ht0 : t=0
 ·subst t
  rw [(E.chain i).path.source]
  exact C.WT (i,false) x
 by_cases ht1 : t=1
 ·subst t
  rw [(E.chain i).path.target]
  exact C.WT (i,true) x
 exact (E.outside i t ⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm ht0),
  lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht1⟩ x).le
theorem Qdr (E : Qe C) (v : Vertex → P0)
  (hv : ∀ i, Qg (v i-D.vertex i) < C.radius^2)
  (i : C.Xm) (t : unitInterval) (j : Vertex) : (E.chain i).path t ≠ v j := by
 intro he
 have h := E.Wa i t (C.QE j)
 rw [he] at h
 exact (hv j).not_ge h
theorem WC (E : Qe C) (i : C.Xm)
  (t : unitInterval) (x : Xh D)
  (ht : (E.chain i).path t ∈ QO x.val C.radius) : t=0 ∨ t=1 := by
 by_cases h0 : t=0
 ·exact Or.inl h0
 by_cases h1 : t=1
 ·exact Or.inr h1
 have h := E.outside i t ⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm h0),
  lt_of_le_of_ne (show t ≤ 1 from t.property.2) h1⟩ x
 exact False.elim (h.not_ge ht)
end Qe
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qe
variable  {D : Qc graph} {C : Qa D}
theorem Qb7 (E : Qe C) (i : C.Xm) (p : C.Qv)
  (s t : unitInterval) (he : (E.chain i).path s=C.Qy p t) : t=0 ∨ t=1 := by
 by_cases ht0 : t=0
 ·exact Or.inl ht0
 by_cases ht1 : t=1
 ·exact Or.inr ht1
 have h := C.ZR p t
  ⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm ht0),
   lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht1⟩
 have hx := E.Wa i s (C.Qn p)
 rw [he] at hx
 exact False.elim (h.not_ge hx)
theorem Wb (E : Qe C) (i : C.Xm) (p : C.Qv)
  (s t : unitInterval) (he : (E.chain i).path s=C.Qy p t) :
  (i=C.Z1 p ∧ s=1 ∧ t=0) ∨ (i=C.QaO p ∧ s=0 ∧ t=1) := by
 have hs := E.WC i s (C.Qn p) (by
  rw [he]
  exact C.Xy p ⟨t,rfl⟩)
 have ht := E.Qb7 i p s t he
 rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
 ·simp only [Path.source] at he
  have hp : (i,false)=C.QC p := C.Q7 he
  have hh : false=true := congrArg Prod.snd hp
  cases hh
 ·simp only [Path.source,Path.target] at he
  have hp : (i,false)=C.QD p := C.Q7 he
  exact Or.inr ⟨congrArg Prod.fst hp,rfl,rfl⟩
 ·simp only [Path.source,Path.target] at he
  have hp : (i,true)=C.QC p := C.Q7 he
  exact Or.inl ⟨congrArg Prod.fst hp,rfl,rfl⟩
 ·simp only [Path.target] at he
  have hp : (i,true)=C.QD p := C.Q7 he
  have hh : true=false := congrArg Prod.snd hp
  cases hh
end Qb.Qe
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qe
variable  {D : Qc graph} {C : Qa D}
theorem Zn (E : Qe C)
  (v : Vertex → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (i : C.Xm) (j : Vertex) (p : C.Xg (C.QE j))
  (s t : unitInterval) (he : (E.chain i).path s=(Path.segment (v j) (C.Qj p.val)) t) :
  t=1 ∧ ((s=0 ∧ (i,false)=p.val) ∨ (s=1 ∧ (i,true)=p.val)) := by
 have ht : t=1 := by
  apply le_antisymm (show t ≤ 1 from t.property.2)
  apply le_of_not_gt
  intro ht1
  have hinside := C.QaZ v hv j p t ht1
  have hout := E.Wa i s (C.QE j)
  rw [he] at hout
  exact hinside.not_ge hout
 subst t
 rw [Path.target] at he
 have hs := E.WC i s (C.QE j) (by
  rw [he]
  exact (C.Ws (C.QE j) p).le)
 refine ⟨rfl,?_⟩
 rcases hs with rfl | rfl
 ·rw [Path.source] at he
  exact Or.inl ⟨rfl,C.Q7 he⟩
 ·rw [Path.target] at he
  exact Or.inr ⟨rfl,C.Q7 he⟩
end Qb.Qe
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qa
variable  {D : Qc graph}
def Xd (C : Qa D) (e : Edge) (i : ℕ) : C.Xm :=
 ⟨e,⟨min i (C.count e-1),by have h := C.count_pos e; omega⟩⟩
theorem QcO (C : Qa D) (e : Edge) (i : ℕ)
  (hi : i < C.count e) : (C.Xd e i).2.val=i := by
 change min i (C.count e-1)=i
 omega
theorem Qbv (C : Qa D) (e : Edge) (i j : ℕ)
  (hi : i < C.count e) (hj : j < C.count e)
  (h : C.Xd e i=C.Xd e j) : i=j := by
 have hh := congrArg (fun p : C.Xm => p.2.val) h
 simpa only [C.QcO e i hi,C.QcO e j hj] using hh
theorem QeD (C : Qa D) (e : Edge) :
  C.Xd e 0=C.Qbu e := by
 simp [Xd,Qbu]
theorem Qe8 (C : Qa D) (e : Edge) :
  C.Xd e (C.count e-1)=C.Qa0 e := by
 simp [Xd,Qa0]
def Xp (C : Qa D) (e : Edge) (j : ℕ)
  (hj : j+1 < C.count e) : C.Qv :=
 ⟨e,⟨⟨j+1,by omega⟩,⟨Nat.succ_pos j,hj⟩⟩⟩
theorem Qa1 (C : Qa D) (e : Edge)
  (j : ℕ) (hj : j+1 < C.count e) :
  C.Z1 (C.Xp e j hj)=C.Xd e j := by
 unfold Z1 Xp Xd
 congr 1
 apply Fin.ext
 change j+1-1=min j (C.count e-1)
 omega
theorem Qa2 (C : Qa D) (e : Edge)
  (j : ℕ) (hj : j+1 < C.count e) :
  C.QaO (C.Xp e j hj)=C.Xd e (j+1) := by
 unfold QaO Xp Xd
 congr 1
 apply Fin.ext
 change j+1=min (j+1) (C.count e-1)
 omega
theorem QeE (C : Qa D) (e : Edge) (i j : ℕ)
  (hi : i+1 < C.count e) (hj : j+1 < C.count e)
  (h : C.Xp e i hi=C.Xp e j hj) : i=j := by
 have hh : i+1=j+1 := congrArg (fun p : C.Qv => p.2.val.val) h
 omega
end Qa
namespace Qe
variable  {D : Qc graph} {C : Qa D}
def QcC (E : Qe C) (e : Edge) (i : ℕ) :
  Path (C.Zu (C.Xd e i)) (C.Wv (C.Xd e i)) :=
 (E.chain (C.Xd e i)).path
def Qbj (C : Qa D) (e : Edge) (i : ℕ) :
  Path (C.Wv (C.Xd e i)) (C.Zu (C.Xd e (i+1))) := Path.segment _ _
theorem WM (e : Edge) (j : ℕ) (hj : j+1 < C.count e)
  (t : unitInterval) :
  Qbj C e j t=C.Qy (C.Xp e j hj) t := by
 change (Path.segment _ _ : Path _ _) t=(Path.segment _ _ : Path _ _) t
 have ha : C.Qj (C.QC (C.Xp e j hj))=C.Wv (C.Xd e j) := by
  change C.Wv (C.Z1 (C.Xp e j hj))=_
  rw [C.Qa1]
 have hb : C.Qj (C.QD (C.Xp e j hj))=C.Zu (C.Xd e (j+1)) := by
  change C.Zu (C.QaO (C.Xp e j hj))=_
  rw [C.Qa2]
 simp only [Path.segment_apply,ha,hb]
theorem Wn (e : Edge) (j : ℕ) (hj : j+1 < C.count e) :
  Set.range (Qbj C e j)=Set.range (C.Qy (C.Xp e j hj)) := by
 congr 1
 funext t
 exact WM e j hj t
def Zd (E : Qe C) (e : Edge) :
  Path (C.Zu (C.Xd e 0)) (C.Wv (C.Xd e (C.count e-1))) :=
 W2 (fun i => C.Zu (C.Xd e i))
  (fun i => C.Wv (C.Xd e i)) (E.QcC e) (Qbj C e) (C.count e-1)
end Qe
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qe
variable  {D : Qc graph} {C : Qa D}
theorem Qc6 (E : Qe C) (e : Edge) :
  Function.Injective (E.Zd e) := by
 have hc := C.count_pos e
 apply QbZ
 ·intro i hi
  exact E.injective _
 ·intro j hj
  have h := C.Qcq (C.Xp e j (by omega))
  intro s t he
  apply h
  simpa only [WM (C:=C) e j (by omega)] using he
 ·intro i j hi hj hij
  exact E.disjoint _ _ (fun he => hij (C.Qbv e i j (by omega) (by omega) he))
 ·intro i j hi hj hij
  rw [Wn e i (by omega),Wn e j (by omega)]
  apply C.ZS
  intro he
  apply hij
  apply C.QeE e i j
  exact C.QZ _ _ rfl he
 ·intro i j hi hj x hx hy
  obtain ⟨s,hs⟩ := hx
  obtain ⟨t,ht⟩ := hy
  have hbridge := WM (C:=C) e j (by omega) t
  have hm := E.Wb (C.Xd e i)
   (C.Xp e j (by omega)) s t (hs.trans (ht.symm.trans hbridge))
  rcases hm with ⟨he,rfl,rfl⟩ | ⟨he,rfl,rfl⟩
  ·rw [C.Qa1] at he
   have hij := C.Qbv e i j (by omega) (by omega) he
   refine Or.inl ⟨hij,?_⟩
   subst i
   exact hs.symm.trans (E.QcC e j).target
  ·rw [C.Qa2] at he
   have hij := C.Qbv e i (j+1) (by omega) (by omega) he
   refine Or.inr ⟨hij,?_⟩
   subst i
   exact hs.symm.trans (E.QcC e (j+1)).source
theorem XR (E : Qe C) (e : Edge) (x : P0) :
  x ∈ Set.range (E.Zd e) ↔
   (∃ i : C.Xm, i.1=e ∧ x ∈ Set.range (E.chain i).path) ∨
   (∃ p : C.Qv, p.1=e ∧ x ∈ Set.range (C.Qy p)) := by
 have hc := C.count_pos e
 rw [Zd,Qar]
 constructor
 ·rintro (⟨i,hi,hx⟩ | ⟨j,hj,hx⟩)
  ·exact Or.inl ⟨C.Xd e i,rfl,hx⟩
  ·exact Or.inr ⟨C.Xp e j (by omega),rfl,
    by simpa only [Wn (C:=C) e j (by omega)] using hx⟩
 ·rintro (⟨⟨f,i⟩,he,hx⟩ | ⟨⟨f,⟨j,hj⟩⟩,he,hx⟩)
  ·change f=e at he
   subst f
   refine Or.inl ⟨i.val,by omega,?_⟩
   have heq : C.Xd e i.val=⟨e,i⟩ := by
    unfold Qa.Xd
    congr 1
    apply Fin.ext
    change min i.val (C.count e-1)=i.val
    omega
   change x ∈ Set.range (E.chain (C.Xd e i.val)).path
   rw [heq]
   exact hx
  ·change f=e at he
   subst f
   refine Or.inr ⟨j.val-1,by omega,?_⟩
   rw [Wn e (j.val-1) (by omega)]
   have heq : C.Xp e (j.val-1) (by omega)=⟨e,⟨j,hj⟩⟩ := by
    unfold Qa.Xp
    congr 1
    apply Subtype.ext
    apply Fin.ext
    change j.val-1+1=j.val
    omega
   rw [heq]
   exact hx
end Qb.Qe
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qa
variable  {D : Qc graph}
theorem Xn (C : Qa D)
  (v : Vertex → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (j : Vertex) (p : C.Xg (C.QE j)) :
  Set.range (Path.segment (v j) (C.Qj p.val)) ⊆ QO (D.vertex j) C.radius := by
 rintro x ⟨t,rfl⟩
 by_cases ht : t=1
 ·subst t
  rw [Path.target]
  exact (C.Ws (C.QE j) p).le
 ·exact (C.QaZ v hv j p t
   (lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht)).le
theorem ZJ (C : Qa D)
  (v : Vertex → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (j k : Vertex) (hjk : j ≠ k)
  (p : C.Xg (C.QE j)) (q : C.Xg (C.QE k)) :
  Disjoint (Set.range (Path.segment (v j) (C.Qj p.val)))
   (Set.range (Path.segment (v k) (C.Qj q.val))) :=
 (C.XQ _ _ (C.QaC.ne hjk)).mono
  (C.Xn v hv j p) (C.Xn v hv k q)
end Qa
namespace Qe
variable  {D : Qc graph} {C : Qa D}
theorem Qbd (E : Qe C)
  (v : Vertex → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (e : Edge) (j : Vertex) (p : C.Xg (C.QE j))
  (x : P0) (hx : x ∈ Set.range (E.Zd e))
  (hy : x ∈ Set.range (Path.segment (v j) (C.Qj p.val))) : x=C.Qj p.val := by
 rcases (E.XR e x).mp hx with ⟨i,hi,⟨s,hs⟩⟩ | ⟨q,hq,hx⟩
 ·obtain ⟨t,ht⟩ := hy
  have he := E.Zn v hv i j p s t (hs.trans ht.symm)
  rw [he.1,Path.target] at ht
  exact ht.symm
 ·exact False.elim (Set.disjoint_left.mp (C.Zm q j)
   hx (C.Xn v hv j p hy))
def Qam (E : Qe C) (e : Edge) :
  Path (C.Zu (C.Qbu e)) (C.Wv (C.Qa0 e)) :=
 (E.Zd e).cast (congrArg C.Zu (C.QeD e).symm)
  (congrArg C.Wv (C.Qe8 e).symm)
theorem Qc7 (E : Qe C) (e : Edge) :
  Set.range (E.Qam e)=Set.range (E.Zd e) := rfl
theorem Qb8 (E : Qe C) (e : Edge) :
  Function.Injective (E.Qam e) := E.Qc6 e
end Qe
end Qb
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qe
variable  {D : Qc graph} {C : Qa D}
def QbC (C : Qa D) (v : Vertex → P0) (e : Edge) :
  Path (v (graph.src e)) (C.Zu (C.Qbu e)) := Path.segment _ _
def Qb9 (C : Qa D) (v : Vertex → P0) (e : Edge) :
  Path (C.Wv (C.Qa0 e)) (v (graph.dst e)) := (Path.segment _ _).symm
def QI (E : Qe C) (v : Vertex → P0)
  (e : Edge) : Path (v (graph.src e)) (v (graph.dst e)) :=
 ((QbC C v e).trans (E.Qam e)).trans (Qb9 C v e)
theorem Qc8 (v : Vertex → P0)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2) (e : Edge) :
  Function.Injective (QbC C v e) := C.QaP v hv _ (C.Wd e)
theorem Wf (v : Vertex → P0) (e : Edge) :
  Set.range (Qb9 C v e)=Set.range (Path.segment (v (graph.dst e)) (C.Qj (C.WE e).val)) := by
 exact Path.symm_range _
theorem QdS (v : Vertex → P0)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2) (e : Edge) :
  Function.Injective (Qb9 C v e) := by
 intro s t he
 have hh := C.QaP v hv _ (C.WE e) he
 have hval := congrArg Subtype.val hh
 apply Subtype.ext
 change 1-s.val=1-t.val at hval
 linarith
theorem Zr (E : Qe C) (v : Vertex → P0)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2) (e : Edge) :
  Function.Injective (E.QI v e) := by
 have hfirst : Function.Injective ((QbC C v e).trans (E.Qam e)) := by
  apply Qaa _ _ (Qc8 v hv e) (E.Qb8 e)
  intro x hx hy
  exact E.Qbd v hv e _ (C.Wd e) x hy hx
 apply Qaa _ _ hfirst (QdS v hv e)
 intro x hx hy
 rw [Path.trans_range] at hx
 rw [Wf] at hy
 rcases hx with hx | hx
 ·have hd := C.ZJ v hv (graph.src e) (graph.dst e)
   (graph.loopless e) (C.Wd e) (C.WE e)
  exact False.elim (Set.disjoint_left.mp hd hx hy)
 ·exact E.Qbd v hv e _ (C.WE e) x hx hy
theorem W7 (E : Qe C) (v : Vertex → P0)
  (e : Edge) (x : P0) :
  x ∈ Set.range (E.QI v e) ↔
   (x ∈ Set.range (QbC C v e) ∨
    (∃ i : C.Xm, i.1=e ∧ x ∈ Set.range (E.chain i).path) ∨
    (∃ p : C.Qv, p.1=e ∧ x ∈ Set.range (C.Qy p))) ∨
   x ∈ Set.range (Qb9 C v e) := by
 simp only [QI,Path.trans_range,Set.mem_union,Qc7,E.XR]
end Qb.Qe
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qa
variable  {D : Qc graph}
theorem QaQ (C : Qa D)
  (v : Vertex → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (j k : Vertex) (p : C.Xg (C.QE j))
  (hk : v k ∈ Set.range (Path.segment (v j) (C.Qj p.val))) : k=j := by
 by_contra hkj
 have hd := C.XQ _ _ (C.QaC.ne (Ne.symm hkj))
 exact Set.disjoint_left.mp hd (C.Xn v hv j p hk) (hv k).le
end Qa
namespace Qe
variable  {D : Qc graph} {C : Qa D}
theorem QbQ (E : Qe C) (v : Vertex → P0)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2) (e : Edge)
  (j : Vertex) : v j ∉ Set.range (E.Zd e) := by
 intro hx
 rcases (E.XR e (v j)).mp hx with ⟨i,hi,⟨t,ht⟩⟩ | ⟨p,hp,hx⟩
 ·exact E.Qdr v hv i t j ht
 ·exact Set.disjoint_left.mp (C.Zm p j) hx (hv j).le
theorem Qcr (E : Qe C) (v : Vertex → P0)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2) (e : Edge)
  (j : Vertex) (hj : v j ∈ Set.range (E.QI v e)) :
  j=graph.src e ∨ j=graph.dst e := by
 rw [QI,Path.trans_range,Path.trans_range] at hj
 rcases hj with (hj | hj) | hj
 ·exact Or.inl (C.QaQ v hv _ j (C.Wd e) hj)
 ·exact False.elim (E.QbQ v hv e j hj)
 ·rw [Wf] at hj
  exact Or.inr (C.QaQ v hv _ j (C.WE e) hj)
theorem Xq (E : Qe C)
  (v : Vertex → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (e : Edge) (t : unitInterval) (ht : t ∈ Set.Ioo (0 : unitInterval) 1)
  (j : Vertex) : E.QI v e t ≠ v j := by
 intro he
 rcases E.Qcr v hv e j ⟨t,he⟩ with rfl | rfl
 ·have hh := E.Zr v hv e (he.trans (E.QI v e).source.symm)
  exact ht.1.ne hh.symm
 ·have hh := E.Zr v hv e (he.trans (E.QI v e).target.symm)
  exact ht.2.ne hh
def Xb (E : Qe C) (v : Vertex → P0)
  (hvinj : Function.Injective v) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2) :
  Qd.X0 graph where
 vertex := v
 vertex_injective := hvinj
 edge := E.QI v
 edge_injective := E.Zr v hv
 interior_avoids_vertices := E.Xq v hv
end Qe
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qe
variable  {D : Qc graph} {C : Qa D}
theorem W8 (E : Qe C) (e : Edge)
  (i : C.Xm) (x : P0) (hx : x ∈ Set.range (E.Zd e))
  (hy : x ∈ Set.range (E.chain i).path) : e=i.1 := by
 rcases (E.XR e x).mp hx with ⟨j,hj,hx⟩ | ⟨p,hp,hx⟩
 ·have he : j=i := by
   by_contra hji
   exact Set.disjoint_left.mp (E.disjoint j i hji) hx hy
  exact hj.symm.trans (congrArg Sigma.fst he)
 ·obtain ⟨s,hs⟩ := hy
  obtain ⟨t,ht⟩ := hx
  rcases E.Wb i p s t (hs.trans ht.symm) with
   ⟨hi,_,_⟩ | ⟨hi,_,_⟩
  ·exact hp.symm.trans (congrArg Sigma.fst hi).symm
  ·exact hp.symm.trans (congrArg Sigma.fst hi).symm
theorem Qc9 (E : Qe C)
  (v : Vertex → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (e : Edge) (j : Vertex) (p : C.Xg (C.QE j))
  (x : P0) (hx : x ∈ Set.range (E.Zd e))
  (hy : x ∈ Set.range (Path.segment (v j) (C.Qj p.val))) : e=p.val.1.1 := by
 rcases (E.XR e x).mp hx with ⟨i,hi,⟨s,hs⟩⟩ | ⟨q,hq,hx⟩
 ·obtain ⟨t,ht⟩ := hy
  have hm := E.Zn v hv i j p s t (hs.trans ht.symm)
  rcases hm.2 with ⟨_,he⟩ | ⟨_,he⟩
  ·exact hi.symm.trans (congrArg (fun r : C.Port => r.1.1) he)
  ·exact hi.symm.trans (congrArg (fun r : C.Port => r.1.1) he)
 ·exact False.elim (Set.disjoint_left.mp (C.Zm q j)
   hx (C.Xn v hv j p hy))
theorem Qbw (E : Qe C) (e f : Edge)
  (hef : e ≠ f) (x : P0) (hx : x ∈ Set.range (E.Zd e))
  (hy : x ∈ Set.range (E.Zd f)) :
  ∃ p q : C.Qv, p.1=e ∧ q.1=f ∧
   x ∈ Set.range (C.Qy p) ∧ x ∈ Set.range (C.Qy q) := by
 have he : ∃ p : C.Qv, p.1=e ∧ x ∈ Set.range (C.Qy p) := by
  rcases (E.XR e x).mp hx with ⟨i,hi,hh⟩ | hh
  ·exact False.elim (hef ((E.W8 f i x hy hh).trans hi).symm)
  ·exact hh
 have hf : ∃ q : C.Qv, q.1=f ∧ x ∈ Set.range (C.Qy q) := by
  rcases (E.XR f x).mp hy with ⟨i,hi,hh⟩ | hh
  ·exact False.elim (hef ((E.W8 e i x hx hh).trans hi))
  ·exact hh
 obtain ⟨p,hp,hxp⟩ := he
 obtain ⟨q,hq,hxq⟩ := hf
 exact ⟨p,q,hp,hq,hxp,hxq⟩
end Qb.Qe
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qa
variable  {D : Qc graph}
theorem Qa3 (C : Qa D)
  (v : Vertex → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
  (j k : Vertex) (p : C.Xg (C.QE j)) (q : C.Xg (C.QE k))
  (hpq : p.val ≠ q.val) (x : P0)
  (hx : x ∈ Set.range (Path.segment (v j) (C.Qj p.val)))
  (hy : x ∈ Set.range (Path.segment (v k) (C.Qj q.val))) : x=v j := by
 by_cases hjk : j=k
 ·subst k
  exact Qdg _ _ _ (hdet j p q (fun he => hpq (congrArg Subtype.val he)))
   (by simpa only [Path.range_segment] using hx) (by simpa only [Path.range_segment] using hy)
 ·exact False.elim (Set.disjoint_left.mp (C.ZJ v hv j k hjk p q) hx hy)
end Qa
namespace Qe
variable  {D : Qc graph} {C : Qa D}
theorem QaG (E : Qe C)
  (v : Vertex → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
  (e : Edge) (j : Vertex) (p : C.Xg (C.QE j))
  (hep : e ≠ p.val.1.1) (x : P0) (hx : x ∈ Set.range (E.QI v e))
  (hy : x ∈ Set.range (Path.segment (v j) (C.Qj p.val))) : x=v j := by
 rw [QI,Path.trans_range,Path.trans_range] at hx
 rcases hx with (hx | hx) | hx
 ·exact C.Qa3 v hv hdet j _ p (C.Wd e)
   (fun he => hep (congrArg (fun r : C.Port => r.1.1) he).symm) x hy hx
 ·exact False.elim (hep (E.Qc9 v hv e j p x hx hy))
 ·rw [Wf] at hx
  exact C.Qa3 v hv hdet j _ p (C.WE e)
   (fun he => hep (congrArg (fun r : C.Port => r.1.1) he).symm) x hy hx
theorem XT (E : Qe C)
  (v : Vertex → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
  (e f : Edge) (hef : e ≠ f) (x : P0)
  (havoid : ∀ j, x ≠ v j) (hx : x ∈ Set.range (E.QI v e))
  (hy : x ∈ Set.range (E.QI v f)) :
  ∃ p q : C.Qv, p.1=e ∧ q.1=f ∧
   x ∈ Set.range (C.Qy p) ∧ x ∈ Set.range (C.Qy q) := by
 have hm (a b : Edge) (hab : a ≠ b)
   (ha : x ∈ Set.range (E.QI v a)) (hb : x ∈ Set.range (E.QI v b)) :
   x ∈ Set.range (E.Zd a) := by
  rw [QI,Path.trans_range,Path.trans_range] at ha
  rcases ha with (ha | ha) | ha
  ·exact False.elim (havoid _ (E.QaG v hv hdet b _ (C.Wd a)
    (Ne.symm hab) x hb ha))
  ·exact ha
  ·rw [Wf] at ha
   exact False.elim (havoid _ (E.QaG v hv hdet b _ (C.WE a)
    (Ne.symm hab) x hb ha))
 exact E.Qbw e f hef x (hm e f hef hx hy) (hm f e (Ne.symm hef) hy hx)
theorem WA (E : Qe C)
  (v : Vertex → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0) :
  Qd.C0 (E.Xb v hvinj hv) ⊆ C.ZD := by
 rintro x ⟨e,f,hef,⟨s,hs,he⟩,⟨t,ht,hf⟩⟩
 obtain ⟨p,q,hp,hq,hxp,hxq⟩ := E.XT v hv hdet e f hef x
  (fun j heq => E.Xq v hv e s hs j (he.trans heq))
  ⟨s,he⟩ ⟨t,hf⟩
 exact ⟨p,q,(fun heq => hef (hp.symm.trans ((congrArg Sigma.fst heq).trans hq))),hxp,hxq⟩
theorem Qag (E : Qe C)
  (v : Vertex → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0) :
  (Qd.C0 (E.Xb v hvinj hv)).Finite :=
 C.QbL.subset (E.WA v hvinj hv hdet)
end Qe
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qe
variable  {D : Qc graph} {C : Qa D}
theorem Qda (E : Qe C)
  (v : Vertex → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
  (e f g : Edge) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
  Qd.E0 (E.Xb v hvinj hv) e ∩
   Qd.E0 (E.Xb v hvinj hv) f ∩
   Qd.E0 (E.Xb v hvinj hv) g=∅ := by
 apply Set.eq_empty_iff_forall_notMem.mpr
 rintro x ⟨⟨⟨s,hs,he⟩,⟨t,ht,hf⟩⟩,⟨u,hu,hg⟩⟩
 have ha : ∀ j, x ≠ v j := fun j heq =>
  E.Xq v hv e s hs j (he.trans heq)
 obtain ⟨p,q,hp,hq,hxp,hxq⟩ := E.XT v hv hdet e f hef x ha ⟨s,he⟩ ⟨t,hf⟩
 obtain ⟨r,z,hr,hz,hxr,hxz⟩ := E.XT v hv hdet e g heg x ha ⟨s,he⟩ ⟨u,hg⟩
 apply C.Qbc p q z
 ·intro heq
  exact hef (hp.symm.trans ((congrArg Sigma.fst heq).trans hq))
 ·intro heq
  exact heg (hp.symm.trans ((congrArg Sigma.fst heq).trans hz))
 ·intro heq
  exact hfg (hq.symm.trans ((congrArg Sigma.fst heq).trans hz))
 ·exact C.XC p q hxp hxq
 ·exact C.XC p z hxp hxz
end Qb.Qe
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qe
variable  {D : Qd.Y0 graph} {C : Qa D.toQc}
theorem QgT (E : Qe C) (p : C.Port) :
  C.Qj p ∈ Set.range (E.chain p.1).path := by
 rcases p with ⟨i,b⟩
 cases b
 ·exact ⟨0,(E.chain i).path.source⟩
 ·exact ⟨1,(E.chain i).path.target⟩
theorem Qf4 (E : Qe C)
  (v : Vertex → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (e : Edge) (i : C.Xm) (x : P0)
  (hx : x ∈ Set.range (E.QI v e)) (hy : x ∈ Set.range (E.chain i).path) : e=i.1 := by
 rw [QI,Path.trans_range,Path.trans_range] at hx
 rcases hx with (hx | hx) | hx
 ·obtain ⟨s,hs⟩ := hy
  obtain ⟨t,ht⟩ := hx
  have hh := E.Zn v hv i _ (C.Wd e) s t (hs.trans ht.symm)
  rcases hh.2 with ⟨_,he⟩ | ⟨_,he⟩
  ·exact (congrArg (fun p : C.Port => p.1.1) he).symm
  ·exact (congrArg (fun p : C.Port => p.1.1) he).symm
 ·exact E.W8 e i x hx hy
 ·rw [Wf] at hx
  obtain ⟨s,hs⟩ := hy
  obtain ⟨t,ht⟩ := hx
  have hh := E.Zn v hv i _ (C.WE e) s t (hs.trans ht.symm)
  rcases hh.2 with ⟨_,he⟩ | ⟨_,he⟩
  ·exact (congrArg (fun p : C.Port => p.1.1) he).symm
  ·exact (congrArg (fun p : C.Port => p.1.1) he).symm
theorem Qf5 (E : Qe C)
  (v : Vertex → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (e : Edge) (p : C.Port)
  (hp : C.Qj p ∈ Set.range (E.QI v e)) : e=p.1.1 :=
 E.Qf4 v hv e p.1 (C.Qj p) hp (E.QgT p)
end Qb.Qe
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qa
variable  {D : Qc graph}
def QW (C : Qa D) (p : C.Qv) : Set P0 :=
 {x | Qg (x-(C.Qn p).val) < C.radius^2}
theorem Qci (C : Qa D) (p : C.Qv) : IsOpen (C.QW p) := by
 apply isOpen_lt _ continuous_const
 unfold Qg
 fun_prop
theorem WB (C : Qa D) (p : C.Qv) :
  C.QW p ⊆ QO (C.Qn p).val C.radius := by
 intro x hx
 exact (show Qg (x-(C.Qn p).val) < C.radius^2 from hx).le
theorem XE (C : Qa D) (p : C.Qv)
  (j : Vertex) :
  Disjoint (C.QW p) (QO (D.vertex j) C.radius) := by
 have hn : C.Qn p ≠ C.QE j := by
  intro he
  exact QaN D (C.Qn p).val (C.Wr p) j (congrArg Subtype.val he)
 exact (C.XQ _ _ hn).mono (C.WB p) Set.Subset.rfl
theorem QaM (C : Qa D) (p : C.Qv)
  (x : P0) (hx : x ∈ C.QW p) :
  x ∈ Set.range (C.Qy p) ↔
   x ∈ XF (C.Qj (C.QC p)) (C.Qj (C.QD p)) := by
 constructor
 ·rintro ⟨t,ht⟩
  have ht0 : t ≠ 0 := by
   intro he
   subst t
   rw [Path.source] at ht
   change Qg (x-(C.Qn p).val) < C.radius^2 at hx
   rw [← ht,C.XG] at hx
   exact lt_irrefl _ hx
  have ht1 : t ≠ 1 := by
   intro he
   subst t
   rw [Path.target] at ht
   change Qg (x-(C.Qn p).val) < C.radius^2 at hx
   rw [← ht,C.XH] at hx
   exact lt_irrefl _ hx
  refine ⟨t.val,⟨?_,?_⟩,?_⟩
  ·exact lt_of_le_of_ne t.property.1 (fun he => ht0 (Subtype.ext he.symm))
  ·exact lt_of_le_of_ne t.property.2 (fun he => ht1 (Subtype.ext he))
  ·simpa only [Qy,Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using ht
 ·rintro ⟨t,ht,he⟩
  refine ⟨⟨t,ht.1.le,ht.2.le⟩,?_⟩
  simpa only [Qy,Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using he
end Qa
namespace Qe
variable  {D : Qc graph} {C : Qa D}
theorem ZL (E : Qe C)
  (v : Vertex → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (p : C.Qv) (x : P0) (hx : x ∈ C.QW p) :
  x ∈ Set.range (E.QI v p.1) ↔ x ∈ Set.range (C.Qy p) := by
 constructor
 ·intro he
  rcases (E.W7 v p.1 x).mp he with (he | ⟨i,hi,he⟩ | ⟨q,hq,he⟩) | he
  ·exact False.elim (Set.disjoint_left.mp (C.XE p _)
    hx (C.Xn v hv _ (C.Wd p.1) he))
  ·obtain ⟨t,rfl⟩ := he
   exact False.elim (hx.not_ge (E.Wa i t (C.Qn p)))
  ·have hm : C.Qn q=C.Qn p := by
    by_contra hn
    exact Set.disjoint_left.mp (C.XQ _ _ hn)
     (C.Xy q he) (C.WB p hx)
   have hqp := C.QZ q p hq hm
   exact hqp ▸ he
  ·rw [Wf] at he
   exact False.elim (Set.disjoint_left.mp (C.XE p _)
    hx (C.Xn v hv _ (C.WE p.1) he))
 ·intro he
  apply (E.W7 v p.1 x).mpr
  exact Or.inl (Or.inr (Or.inr ⟨p,rfl,he⟩))
theorem ZM (E : Qe C)
  (v : Vertex → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (p : C.Qv) (x : P0) (hx : x ∈ C.QW p) :
  x ∈ Qd.E0 (E.Xb v hvinj hv) p.1 ↔
   x ∈ XF (C.Qj (C.QC p)) (C.Qj (C.QD p)) := by
 have havoid : ∀ j, x ≠ v j := by
  intro j he
  exact Set.disjoint_left.mp (C.XE p j) hx (he.symm ▸ (hv j).le)
 rw [← C.QaM p x hx,← E.ZL v hv p x hx]
 constructor
 ·rintro ⟨t,ht,he⟩
  exact ⟨t,he⟩
 ·rintro ⟨t,he⟩
  have ht0 : t ≠ 0 := by
   intro ht
   subst t
   rw [Path.source] at he
   exact havoid _ he.symm
  have ht1 : t ≠ 1 := by
   intro ht
   subst t
   rw [Path.target] at he
   exact havoid _ he.symm
  exact ⟨t,⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm ht0),
   lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht1⟩,he⟩
end Qe
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qa
variable  {D : Qc graph}
theorem WX (C : Qa D) (p q : C.Qv)
  (hpq : p ≠ q) (x : P0) (hxp : x ∈ Set.range (C.Qy p))
  (hxq : x ∈ Set.range (C.Qy q)) :
  x ∈ C.QW p ∧
   Qd.ProperCrossing
    (XF (C.Qj (C.QC p)) (C.Qj (C.QD p)))
    (XF (C.Qj (C.QC q)) (C.Qj (C.QD q))) x := by
 have hm := C.XC p q hxp hxq
 obtain ⟨s,hs⟩ := hxp
 obtain ⟨t,ht⟩ := hxq
 have hst : Qo (C.Qj (C.QC p)) (C.Qj (C.QD p)) s.val =
   Qo (C.Qj (C.QC q)) (C.Qj (C.QD q)) t.val := by
  simpa only [Qy,Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using hs.trans ht.symm
 obtain ⟨hd,hsi,hti⟩ := C.Zk p q hpq hm s.val s.property t.val t.property hst
 refine ⟨?_,?_⟩
 ·rw [← hs]
  exact C.ZR p s hsi
 ·constructor
  apply QcZ _ _ _ _ x hd
  ·exact ⟨s.val,hsi,by simpa only [Qy,Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using hs⟩
  ·exact ⟨t.val,hti,by simpa only [Qy,Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using ht⟩
end Qa
namespace Qe
variable  {D : Qc graph} {C : Qa D}
theorem QbR (E : Qe C)
  (v : Vertex → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
  (e f : Edge) (hef : e ≠ f) (x : P0)
  (hx : x ∈ Qd.E0 (E.Xb v hvinj hv) e)
  (hy : x ∈ Qd.E0 (E.Xb v hvinj hv) f) :
  Qd.ProperCrossing (Qd.E0 (E.Xb v hvinj hv) e)
   (Qd.E0 (E.Xb v hvinj hv) f) x := by
 obtain ⟨s,hs,he⟩ := hx
 obtain ⟨t,ht,hf⟩ := hy
 obtain ⟨p,q,hp,hq,hxp,hxq⟩ := E.XT v hv hdet e f hef x
  (fun j heq => E.Xq v hv e s hs j (he.trans heq)) ⟨s,he⟩ ⟨t,hf⟩
 have hpq : p ≠ q := fun heq => hef (hp.symm.trans ((congrArg Sigma.fst heq).trans hq))
 have hm := C.XC p q hxp hxq
 obtain ⟨hxin,hproper⟩ := C.WX p q hpq x hxp hxq
 constructor
 apply Qdh _ _ _ _ x hproper.chart_exists (C.QW p) (C.Qci p) hxin
 ·intro z hz
  simpa only [hp] using (E.ZM v hvinj hv p z hz).symm
 ·intro z hz
  have hzq : z ∈ C.QW q := by
   change Qg (z-(C.Qn q).val) < C.radius^2
   rw [← hm]
   exact hz
  simpa only [hq] using (E.ZM v hvinj hv q z hzq).symm
def QV (E : Qe C)
  (v : Vertex → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0) : Qd.Y0 graph where
 toX0 := E.Xb v hvinj hv
 crossings_finite := E.Qag v hvinj hv hdet
 crossings_proper := E.QbR v hvinj hv hdet
 no_triples := E.Qda v hvinj hv hdet
theorem QbT (E : Qe C)
  (v : Vertex → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0) :
  Qd.K0 (E.QV v hvinj hv hdet) ≤ Qaq D := by
 have h := Set.ncard_le_ncard (E.WA v hvinj hv hdet) C.QbL
 have hcount : Qd.K0 (E.QV v hvinj hv hdet)=
   (Qd.C0 (E.Xb v hvinj hv)).ncard := by
  rw [Set.ncard_eq_toFinset_card _ (E.Qag v hvinj hv hdet)]
  rfl
 rw [hcount]
 exact h.trans C.QgF
end Qe
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
namespace Qe
variable  {D : Qc graph} {C : Qa D}
theorem QeZ (E : Qe C) (e : Edge) :
  Xc (E.Zd e) :=
 QbH _ _ _ _ (fun i => (E.chain (C.Xd e i)).Qg7)
  (fun _ => WQ _ _) _
theorem QaJ (E : Qe C)
  (v : Vertex → P0) (e : Edge) :
  Xc (E.QI v e) := by
 apply Xc.trans
 ·apply Xc.trans (WQ _ _)
  exact E.QeZ e
 ·simp only [Qb9,Path.segment_symm]
  exact WQ _ _
end Qe
theorem Qem [Fintype Vertex] [Fintype Edge] (D : Qc graph) :
  ∃ D' : Qd.Y0 graph,
   (∀ e, Xc (D'.edge e)) ∧ Qd.K0 D' ≤ Qaq D := by
 obtain ⟨C⟩ := Qca D
 obtain ⟨E⟩ := QbS C
 obtain ⟨v,hvinj,hv,hne,hdet⟩ := C.Qa9
 exact ⟨E.QV v hvinj hv hdet,E.QaJ v,
  E.QbT v hvinj hv hdet⟩
end Qb
end
end
section
noncomputable section
open Set
namespace Qb
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qa
variable {D : Qc graph}
theorem Qcb (C : Qa D) {y : P0}
  (hy : y ∈ C.ZD) (p : C.Qv) (hp : y ∈ Set.range (C.Qy p)) :
  C.XP y = (C.Qn p).val := by
 unfold XP
 rw [dif_pos hy]
 obtain ⟨r,s,hrs,hr,hs,hyr,hys⟩ := (C.Xv hy).choose_spec.2
 exact congrArg Subtype.val ((C.XC p r hp hyr).trans hr).symm
end Qa
namespace Qe
variable {D : Qc graph} {C : Qa D}
theorem Qgf (E : Qe C)
  (v : Vertex → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
  (e f : Edge) (hef : e ≠ f) (y : P0)
  (he : y ∈ Qd.E0 (E.Xb v hvinj hv) e)
  (hf : y ∈ Qd.E0 (E.Xb v hvinj hv) f) :
  C.XP y ∈ Qd.E0 D.toX0 e ∧
   C.XP y ∈ Qd.E0 D.toX0 f := by
 have hy := E.WA v hvinj hv hdet ⟨e,f,hef,he,hf⟩
 obtain ⟨s,hs,hys⟩ := he
 obtain ⟨t,ht,hyt⟩ := hf
 obtain ⟨p,q,hp,hq,hyp,hyq⟩ := E.XT v hv hdet e f hef y
  (fun j heq => E.Xq v hv e s hs j (hys.trans heq))
  ⟨s,hys⟩ ⟨t,hyt⟩
 constructor
 ·rw [C.Qcb hy p hyp, ← hp]
  exact ⟨C.node p.1 p.2.val,C.Zi p,rfl⟩
 ·rw [C.Qcb hy q hyq, ← hq]
  exact ⟨C.node q.1 q.2.val,C.Zi q,rfl⟩
theorem Qen (E : Qe C)
  (v : Vertex → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
  (hcount : Qd.K0 (E.QV v hvinj hv hdet) = Qaq D) :
  Set.SurjOn C.XP (Qd.C0 (E.Xb v hvinj hv))
   (Qd.C0 D.toX0) := by
 have hsub := E.WA v hvinj hv hdet
 have hmap := C.Qaf.mono_left hsub
 have hinj := C.Qas.mono hsub
 have hsize : (Qd.C0 D.toX0).ncard ≤
   (C.XP '' Qd.C0 (E.Xb v hvinj hv)).ncard := by
  rw [hinj.ncard_image, ← QcK]
  rw [Set.ncard_eq_toFinset_card _ (E.Qag v hvinj hv hdet)]
  exact hcount.ge
 have heq := Set.eq_of_subset_of_ncard_le hmap.image_subset hsize D.crossings_finite
 intro x hx
 rw [← heq] at hx
 exact hx
theorem QdY
  {D₀ : Qd.Y0 graph} {C₀ : Qa D₀.toQc}
  (E : Qe C₀) (v : Vertex → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D₀.vertex j) < C₀.radius^2)
  (hdet : ∀ j (p q : C₀.Xg (C₀.QE j)), p ≠ q →
   Xf (C₀.Qj p.val-v j) (C₀.Qj q.val-v j) ≠ 0)
  (hcount : Qd.K0 (E.QV v hvinj hv hdet) =
   Qd.K0 D₀)
  (e f : Edge) (hef : e ≠ f) (x : P0)
  (hxe : x ∈ Qd.E0 D₀.toX0 e)
  (hxf : x ∈ Qd.E0 D₀.toX0 f) :
  ∃ y, y ∈ Qd.E0 (E.Xb v hvinj hv) e ∧
   y ∈ Qd.E0 (E.Xb v hvinj hv) f := by
 obtain ⟨y,hy,hxy⟩ := E.Qen v hvinj hv hdet hcount
  (show x ∈ Qd.C0 D₀.toX0 from ⟨e,f,hef,hxe,hxf⟩)
 obtain ⟨a,b,hab,hya,hyb⟩ := hy
 have hold := E.Qgf v hvinj hv hdet a b hab y hya hyb
 rw [hxy] at hold
 have ha := (QeN D₀ x e f hef hxe hxf a).mp hold.1
 have hb := (QeN D₀ x e f hef hxe hxf b).mp hold.2
 rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
 ·exact False.elim (hab rfl)
 ·exact ⟨y,hya,hyb⟩
 ·exact ⟨y,hyb,hya⟩
 ·exact False.elim (hab rfl)
end Qe
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
theorem Qfl [Fintype Vertex] (D : Qd.Y0 graph)
  (hpoly : ∀ e, Xc (D.edge e)) (S : Set P0) (hS : S.Finite) :
  ∃ P : ∀ e, Qk (D.edge e),
   (∀ e t, D.edge e t ∈ Xr D.toQc → t ∈ Set.range (P e).knot) ∧
   (∀ e t, D.edge e t ∈ S → t ∈ Set.range (P e).knot) := by
 classical
 have hfinite (e : Edge) : ((D.edge e) ⁻¹' (Xr D.toQc ∪ S)).Finite :=
  ((Qck D.toQc).union hS).preimage (D.edge_injective e).injOn
 have hex (e : Edge) := (hpoly e).refine (hfinite e).toFinset
 choose P hP using hex
 refine ⟨P,?_,?_⟩
 ·intro e t ht
  exact hP e (by simpa using Or.inl ht)
 ·intro e t ht
  exact hP e (by simpa using Or.inr ht)
namespace Qe
variable {D : Qd.Y0 graph} {C : Qa D.toQc}
theorem Qeo [Fintype Vertex] [Fintype Edge] (E : Qe C)
  (v : Vertex → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0) :
  ∃ P : ∀ e, Qk ((E.QV v hvinj hv hdet).edge e),
   (∀ e t, E.QI v e t ∈ Xr (E.QV v hvinj hv hdet).toQc →
    t ∈ Set.range (P e).knot) ∧
   (∀ e t, E.QI v e t ∈ Set.range C.Qj → t ∈ Set.range (P e).knot) :=
 Qfl (E.QV v hvinj hv hdet)
  (E.QaJ v) (Set.range C.Qj) (Set.finite_range _)
end Qe
end Qb
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qa
variable  {D : Qd.Y0 graph}
def ZU (C : Qa D.toQc) (p q : C.Qv) (i : Bool) : P0 :=
 if i then C.Qj (C.QC p) else C.Qj (C.QC q)
def WH (C : Qa D.toQc) (p q : C.Qv) (i : Bool) : P0 :=
 if i then C.Qj (C.QD q) else C.Qj (C.QD p)
theorem QdC (C : Qa D.toQc) (p q : C.Qv) (i : Bool) :
  C.ZU p q i ≠ C.WH p q i := by
 cases i
 ·exact C.Q7.ne (C.Xt q p)
 ·exact C.Q7.ne (C.Xt p q)
theorem WK (C : Qa D.toQc) (p q : C.Qv)
  (hpq : p ≠ q) (x : P0) (hxp : x ∈ Set.range (C.Qy p))
  (hxq : x ∈ Set.range (C.Qy q)) :
  Xo (C.Qj (C.QC p)) (C.Qj (C.QD p))
   (C.Qj (C.QC q)) (C.Qj (C.QD q)) := by
 have hm := C.XC p q hxp hxq
 obtain ⟨s,hs⟩ := hxp
 obtain ⟨t,ht⟩ := hxq
 have he : Qo (C.Qj (C.QC p)) (C.Qj (C.QD p)) s.val=
   Qo (C.Qj (C.QC q)) (C.Qj (C.QD q)) t.val := by
  simpa only [Qy,Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using hs.trans ht.symm
 obtain ⟨hd,hsi,hti⟩ := C.Zk p q hpq hm s.val s.property t.val t.property he
 exact ⟨hd,s.val,hsi,t.val,hti,he⟩
theorem QcR (C : Qa D.toQc) (p q : C.Qv)
  (hcross : Xo (C.Qj (C.QC p)) (C.Qj (C.QD p))
   (C.Qj (C.QC q)) (C.Qj (C.QD q))) :
  ∀ i j : Bool, i ≠ j → Disjoint
   (segment ℝ (C.ZU p q i) (C.WH p q i))
   (segment ℝ (C.ZU p q j) (C.WH p q j)) := by
 have hh := QeX _ _ _ _ hcross
 intro i j hij
 cases i <;> cases j
 ·exact False.elim (hij rfl)
 ·exact hh
 ·exact hh.symm
 ·exact False.elim (hij rfl)
theorem Qad (C : Qa D.toQc) (p q : C.Qv)
  (hm : C.Qn p=C.Qn q) (i : Bool) :
  Qg (C.ZU p q i-(C.Qn p).val)=C.radius^2 ∧
   Qg (C.WH p q i-(C.Qn p).val)=C.radius^2 := by
 cases i
 ·change Qg (C.Qj (C.QC q)-(C.Qn p).val)=C.radius^2 ∧
   Qg (C.Qj (C.QD p)-(C.Qn p).val)=C.radius^2
  exact ⟨by simpa only [hm] using C.XG q,C.XH p⟩
 ·change Qg (C.Qj (C.QC p)-(C.Qn p).val)=C.radius^2 ∧
   Qg (C.Qj (C.QD q)-(C.Qn p).val)=C.radius^2
  exact ⟨C.XG p,by simpa only [hm] using C.XH q⟩
theorem WJ (C : Qa D.toQc) (p q : C.Qv)
  (hm : C.Qn p=C.Qn q) (i : Bool) :
  XF (C.ZU p q i) (C.WH p q i) ⊆ C.QW p := by
 rintro x ⟨t,ht,rfl⟩
 exact Qb6 _ _ _ _ (C.Qad p q hm i).1
  (C.Qad p q hm i).2 (C.QdC p q i) t ht
end Qb.Qa
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qa
variable  {D : Qd.Y0 graph}
theorem QfB (C : Qa D.toQc) (p q : C.Qv)
  (hm : C.Qn p=C.Qn q) (i : Bool) :
  segment ℝ (C.ZU p q i) (C.WH p q i) ⊆
   QO (C.Qn p).val C.radius := by
 intro x hx
 rw [← Path.range_segment] at hx
 obtain ⟨t,ht⟩ := hx
 rw [← ht]
 change Qg ((Path.segment _ _) t-(C.Qn p).val) ≤ C.radius^2
 simp only [Path.segment_apply,AffineMap.lineMap_apply_module]
 exact Qch _ _ _ _ (C.Qad p q hm i).1
  (C.Qad p q hm i).2 t.val t.property
theorem QbI (C : Qa D.toQc) (p q : C.Qv)
  (hm : C.Qn p=C.Qn q) (v : Vertex → P0)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2) (i : Bool) (j : Vertex) :
  v j ∉ segment ℝ (C.ZU p q i) (C.WH p q i) := by
 intro hx
 have hn : C.Qn p ≠ C.QE j := by
  intro he
  exact QaN D.toQc (C.Qn p).val (C.Wr p) j (congrArg Subtype.val he)
 exact Set.disjoint_left.mp (C.XQ _ _ hn)
  (C.QfB p q hm i hx) (hv j).le
end Qb.Qa
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
theorem Qb2 (f : P0 → ℝ) (a b x : P0)
  (hf : ∀ t, f (Qo a b t)=(1-t)*f a+t*f b)
  (ha : 0 < f a) (hb : 0 < f b) (hx : f x=0) : x ∉ segment ℝ a b := by
 intro h
 rw [← Path.range_segment] at h
 obtain ⟨t,ht⟩ := h
 have ht' : Qo a b t.val=x := by
  simpa only [Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using ht
 have hp := Qcz (f a) (f b) t.val ha hb t.property
 rw [← hf t.val,ht',hx] at hp
 exact lt_irrefl 0 hp
theorem Qd9 (a b c d x : P0)
  (hd : Xf (b-a) (d-c) ≠ 0) (s t : ℝ)
  (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
  (hx : x=Qo a b s) (hy : x=Qo c d t) :
  x ∉ segment ℝ c b ∧ x ∉ segment ℝ a d := by
 let F := Xl x (b-a) (d-c)
 have hFa : F a=(-s,0) := by
  simpa only [Qao,zero_sub] using ZE a b c d x s 0 hd hx
 have hFb : F b=(1-s,0) := by
  simpa only [QaW] using ZE a b c d x s 1 hd hx
 have hFc : F c=(0,-t) := by
  simpa only [Qao,zero_sub] using Zz a b c d x t 0 hd hy
 have hFd : F d=(0,1-t) := by
  simpa only [QaW] using Zz a b c d x t 1 hd hy
 have hF (u v : P0) (r : ℝ) : F (Qo u v r)=Qo (F u) (F v) r :=
  QbP x (b-a) (d-c) u v r
 have hzero : F x=(0,0) := QbO x (b-a) (d-c)
 constructor
 ·apply Qb2 (fun z => (F z).1-(F z).2) c b x
  ·intro r
   rw [hF]
   dsimp [Qo]
   ring
  ·rw [hFc]
   dsimp
   linarith [ht.1]
  ·rw [hFb]
   dsimp
   linarith [hs.2]
  ·rw [hzero]
   norm_num
 ·apply Qb2 (fun z => (F z).2-(F z).1) a d x
  ·intro r
   rw [hF]
   dsimp [Qo]
   ring
  ·rw [hFa]
   dsimp
   linarith [hs.1]
  ·rw [hFd]
   dsimp
   linarith [ht.2]
  ·rw [hzero]
   norm_num
theorem Qa.QaS  {D : Qd.Y0 graph}
  (C : Qa D.toQc) (p q : C.Qv) (hpq : p ≠ q) (x : P0)
  (hxp : x ∈ Set.range (C.Qy p)) (hxq : x ∈ Set.range (C.Qy q)) :
  x ∈ C.QW p ∧ ∀ i : Bool,
   x ∉ segment ℝ (C.ZU p q i) (C.WH p q i) := by
 have hm := C.XC p q hxp hxq
 obtain ⟨s,hs⟩ := hxp
 obtain ⟨t,ht⟩ := hxq
 have hs' : Qo (C.Qj (C.QC p)) (C.Qj (C.QD p)) s.val=x := by
  simpa only [Qa.Qy,Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using hs
 have ht' : Qo (C.Qj (C.QC q)) (C.Qj (C.QD q)) t.val=x := by
  simpa only [Qa.Qy,Path.segment_apply,AffineMap.lineMap_apply_module,Qo] using ht
 obtain ⟨hd,hsi,hti⟩ := C.Zk p q hpq hm s.val s.property t.val t.property
  (hs'.trans ht'.symm)
 constructor
 ·change Qg (x-(C.Qn p).val) < C.radius^2
  rw [← hs]
  exact C.ZR p s hsi
 ·have ha := Qd9 _ _ _ _ x hd s.val t.val hsi hti hs'.symm ht'.symm
  intro i
  cases i
  ·exact ha.1
  ·exact ha.2
end Qb
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
variable  {D D' : Qd.Y0 graph}
def Q8 (C : Qa D.toQc)
  (P : ∀ e, Qk (D'.edge e)) (p q : C.Qv) : SimpleGraph P0 :=
 QbK (Qbe (ZG P) (C.QW p))
  (C.ZU p q) (C.WH p q) (C.QdC p q)
theorem Qfb (C : Qa D.toQc)
  (P : ∀ e, Qk (D'.edge e))
  (hmark : ∀ e t, D'.edge e t ∈ Xr D'.toQc → t ∈ Set.range (P e).knot)
  (hport : ∀ e t, D'.edge e t ∈ Set.range C.Qj → t ∈ Set.range (P e).knot)
  (p q : C.Qv) (hm : C.Qn p=C.Qn q)
  (hcross : Xo (C.Qj (C.QC p)) (C.Qj (C.QD p))
   (C.Qj (C.QC q)) (C.Qj (C.QD q))) :
  Xk (Q8 C P p q) id := by
 have hemb := Qel P hmark
 have houtEmb : Xk
   (Qbe (ZG P) (C.QW p)) id := by
  refine ⟨hemb.1,?_⟩
  intro a b c d hab hcd x hx hy
  exact hemb.2 a b c d hab.1 hcd.1 x hx hy
 apply QeW _ _ _ _ houtEmb (C.QW p)
 ·intro x y hxy
  exact hxy.2
 ·exact C.WJ p q hm
 ·exact C.QcR p q hcross
 ·intro i x y hxy
  constructor
  ·apply Qbp P _ ?_ x y hxy.1
   intro e t ht
   apply hport e t
   cases i
   ·exact ⟨C.QC q,ht.symm⟩
   ·exact ⟨C.QC p,ht.symm⟩
  ·apply Qbp P _ ?_ x y hxy.1
   intro e t ht
   apply hport e t
   cases i
   ·exact ⟨C.QD p,ht.symm⟩
   ·exact ⟨C.QD q,ht.symm⟩
theorem Qcc (C : Qa D.toQc)
  (P : ∀ e, Qk (D'.edge e)) (p q : C.Qv) :
  Qbe (ZG P) (C.QW p) ≤ Q8 C P p q :=
 Qgm _ _ _ _
theorem Qbz (C : Qa D.toQc)
  (P : ∀ e, Qk (D'.edge e)) (p q : C.Qv) (i : Bool) :
  (Q8 C P p q).Adj (C.ZU p q i) (C.WH p q i) :=
 QeV _ _ _ _ i
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qe
variable  {D : Qd.Y0 graph} {C : Qa D.toQc}
theorem Qgg (E : Qe C) (p : C.Qv) :
  Xz (E.Zd p.1) (C.Qy p) := by
 rcases p with ⟨e,⟨i,hi⟩⟩
 have hj : i.val-1+1 < C.count e := by omega
 have hinner : C.Xp e (i.val-1) hj=⟨e,⟨i,hi⟩⟩ := by
  unfold Qa.Xp
  congr 1
  apply Subtype.ext
  apply Fin.ext
  change i.val-1+1=i.val
  omega
 have hpart : Xz (E.Zd e) (Qbj C e (i.val-1)) :=
  Qco _ _ _ _ (C.count e-1) (i.val-1) (by omega)
 apply hpart.congr_right
 intro t
 rw [WM (C:=C) e (i.val-1) hj t,hinner]
theorem QcS (E : Qe C)
  (v : Vertex → P0) (p : C.Qv) :
  Xz (E.QI v p.1) (C.Qy p) := by
 have h : Xz (E.Qam p.1) (C.Qy p) := E.Qgg p
 exact (h.right (QbC C v p.1)).left (Qb9 C v p.1)
theorem QeJ (E : Qe C)
  (v : Vertex → P0) (p : C.Qv) :
  ∃ u w : unitInterval, u < w ∧
   E.QI v p.1 u=C.Qj (C.QC p) ∧
   E.QI v p.1 w=C.Qj (C.QD p) :=
 (E.QcS v p).Qhx
theorem Qf6 (E : Qe C)
  (v : Vertex → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
  (P : ∀ e, Qk ((E.QV v hvinj hv hdet).edge e))
  (hport : ∀ e t, E.QI v e t ∈ Set.range C.Qj → t ∈ Set.range (P e).knot)
  (p : C.Qv) :
  ∃ i j : Fin ((P p.1).pieces+1), i < j ∧
   (QJ P p.1).getVert i.val=C.Qj (C.QC p) ∧
   (QJ P p.1).getVert j.val=C.Qj (C.QD p) := by
 obtain ⟨u,w,huw,hu,hw⟩ := E.QeJ v p
 obtain ⟨i,hi⟩ := hport p.1 u ⟨C.QC p,hu.symm⟩
 obtain ⟨j,hj⟩ := hport p.1 w ⟨C.QD p,hw.symm⟩
 have hij : i < j := by
  by_contra hn
  have hh := (P p.1).increasing.monotone (le_of_not_gt hn)
  rw [hi,hj] at hh
  exact huw.not_ge hh
 refine ⟨i,j,hij,?_,?_⟩
 ·rw [Zj P p.1 i.val (by omega)]
  have he := (P p.1).ZW i
  change (P p.1).vertices i.val=E.QI v p.1 ((P p.1).knot i) at he
  exact he.trans ((congrArg (E.QI v p.1) hi).trans hu)
 ·rw [Zj P p.1 j.val (by omega)]
  have he := (P p.1).ZW j
  change (P p.1).vertices j.val=E.QI v p.1 ((P p.1).knot j) at he
  exact he.trans ((congrArg (E.QI v p.1) hj).trans hw)
end Qb.Qe
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qe
variable  {D : Qd.Y0 graph} {C : Qa D.toQc}
theorem Qe0 (E : Qe C)
  (v : Vertex → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (e : Edge) (p : C.Qv) (x : P0)
  (hx : x ∈ Set.range (E.QI v e)) (hxin : x ∈ C.QW p) :
  ∃ r : C.Qv, r.1=e ∧ C.Qn r=C.Qn p ∧ x ∈ Set.range (C.Qy r) := by
 rcases (E.W7 v e x).mp hx with (hx | ⟨i,hi,hx⟩ | ⟨r,hr,hx⟩) | hx
 ·exact False.elim (Set.disjoint_left.mp (C.XE p _)
   hxin (C.Xn v hv _ (C.Wd e) hx))
 ·obtain ⟨t,rfl⟩ := hx
  exact False.elim (hxin.not_ge (E.Wa i t (C.Qn p)))
 ·refine ⟨r,hr,?_,hx⟩
  by_contra hn
  exact Set.disjoint_left.mp (C.XQ _ _ hn)
   (C.Xy r hx) (C.WB p hxin)
 ·rw [Wf] at hx
  exact False.elim (Set.disjoint_left.mp (C.XE p _)
   hxin (C.Xn v hv _ (C.WE e) hx))
theorem QfC (E : Qe C)
  (v : Vertex → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (p q : C.Qv) (hpq : p ≠ q) (hm : C.Qn p=C.Qn q)
  (e : Edge) (x : P0)
  (hx : x ∈ Set.range (E.QI v e)) (hxin : x ∈ C.QW p) : e=p.1 ∨ e=q.1 := by
 obtain ⟨r,hr,hrm,hxr⟩ := E.Qe0 v hv e p x hx hxin
 rcases C.W9 p q r hpq hm hrm.symm with rfl | rfl
 ·exact Or.inl hr.symm
 ·exact Or.inr hr.symm
theorem Qbg (E : Qe C)
  (v : Vertex → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (p q : C.Qv) (hpq : p ≠ q) (hm : C.Qn p=C.Qn q)
  (e : Edge) (hep : e ≠ p.1) (heq : e ≠ q.1) :
  Disjoint (Set.range (E.QI v e)) (C.QW p) := by
 apply Set.disjoint_left.mpr
 intro x hx hxin
 rcases E.QfC v hv p q hpq hm e x hx hxin with h | h
 ·exact hep h
 ·exact heq h
end Qb.Qe
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qa
variable  {D : Qd.Y0 graph}
theorem QeK (C : Qa D.toQc) (p : C.Qv)
  (t : unitInterval) (ht : C.Qy p t ∈ C.QW p) :
  t ∈ Set.Ioo (0 : unitInterval) 1 := by
 have ht0 : t ≠ 0 := by
  intro he
  subst t
  change Qg (C.Qy p 0-(C.Qn p).val) < C.radius^2 at ht
  rw [Path.source,C.XG] at ht
  exact lt_irrefl _ ht
 have ht1 : t ≠ 1 := by
  intro he
  subst t
  change Qg (C.Qy p 1-(C.Qn p).val) < C.radius^2 at ht
  rw [Path.target,C.XH] at ht
  exact lt_irrefl _ ht
 exact ⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm ht0),
  lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht1⟩
end Qa
namespace Qe
variable  {D : Qd.Y0 graph} {C : Qa D.toQc}
theorem QcY (E : Qe C)
  (v : Vertex → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (p : C.Qv) (u w : unitInterval)
  (hu : E.QI v p.1 u=C.Qj (C.QC p))
  (hw : E.QI v p.1 w=C.Qj (C.QD p))
  (t : unitInterval) (ht : E.QI v p.1 t ∈ C.QW p) : u < t ∧ t < w := by
 obtain ⟨f,hf,he⟩ := E.QcS v p
 have h0 : f 0=u := E.Zr v hv p.1
  (((he 0).trans (C.Qy p).source).trans hu.symm)
 have h1 : f 1=w := E.Zr v hv p.1
  (((he 1).trans (C.Qy p).target).trans hw.symm)
 have hmem : E.QI v p.1 t ∈ Set.range (C.Qy p) :=
  (E.ZL v hv p _ ht).mp ⟨t,rfl⟩
 obtain ⟨s,hs⟩ := hmem
 have hsint := C.QeK p s (hs.symm ▸ ht)
 have hst : f s=t := E.Zr v hv p.1 ((he s).trans hs)
 exact ⟨by simpa only [h0,hst] using hf hsint.1,by simpa only [h1,hst] using hf hsint.2⟩
theorem Qb3 (E : Qe C)
  (v : Vertex → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (p : C.Qv) (u w : unitInterval)
  (hu : E.QI v p.1 u=C.Qj (C.QC p))
  (hw : E.QI v p.1 w=C.Qj (C.QD p))
  (t : unitInterval) (ht : t ≤ u ∨ w ≤ t) : E.QI v p.1 t ∉ C.QW p := by
 intro hmem
 have hbetween := E.QcY v hv p u w hu hw t hmem
 rcases ht with ht | ht
 ·exact hbetween.1.not_ge ht
 ·exact hbetween.2.not_ge ht
end Qe
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qe
variable  {D : Qd.Y0 graph} {C : Qa D.toQc}
theorem QfD (E : Qe C)
  (v : Vertex → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
  (P : ∀ e, Qk ((E.QV v hvinj hv hdet).edge e))
  (p : C.Qv) (i j : Fin ((P p.1).pieces+1))
  (hi : (QJ P p.1).getVert i.val=C.Qj (C.QC p))
  (hj : (QJ P p.1).getVert j.val=C.Qj (C.QD p)) :
  Disjoint (Set.range (QG id ((QJ P p.1).take i.val))) (C.QW p) ∧
   Disjoint (Set.range (QG id ((QJ P p.1).drop j.val))) (C.QW p) := by
 have hki : (QJ P p.1).getVert i.val=E.QI v p.1 ((P p.1).knot i) :=
  (Zj P p.1 i.val (by omega)).trans ((P p.1).ZW i)
 have hkj : (QJ P p.1).getVert j.val=E.QI v p.1 ((P p.1).knot j) :=
  (Zj P p.1 j.val (by omega)).trans ((P p.1).ZW j)
 have hu := hki.symm.trans hi
 have hw := hkj.symm.trans hj
 constructor
 ·apply Set.disjoint_left.mpr
  intro x hx hxin
  obtain ⟨t,ht,he⟩ := Qai P p.1 i hx
  exact E.Qb3 v hv p _ _ hu hw t (Or.inl ht.2) (he.symm ▸ hxin)
 ·apply Set.disjoint_left.mpr
  intro x hx hxin
  obtain ⟨t,ht,he⟩ := Qaj P p.1 j hx
  exact E.Qb3 v hv p _ _ hu hw t (Or.inr ht.1) (he.symm ▸ hxin)
theorem Qfm (E : Qe C)
  (v : Vertex → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
  (P : ∀ e, Qk ((E.QV v hvinj hv hdet).edge e))
  (hport : ∀ e t, E.QI v e t ∈ Set.range C.Qj → t ∈ Set.range (P e).knot)
  (p : C.Qv) :
  ∃ i j : Fin ((P p.1).pieces+1), i < j ∧
   (QJ P p.1).getVert i.val=C.Qj (C.QC p) ∧
   (QJ P p.1).getVert j.val=C.Qj (C.QD p) ∧
   Disjoint (Set.range (QG id ((QJ P p.1).take i.val))) (C.QW p) ∧
   Disjoint (Set.range (QG id ((QJ P p.1).drop j.val))) (C.QW p) := by
 obtain ⟨i,j,hij,hi,hj⟩ := E.Qf6 v hvinj hv hdet P hport p
 exact ⟨i,j,hij,hi,hj,E.QfD v hvinj hv hdet P p i j hi hj⟩
end Qb.Qe
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
variable  {D D' : Qd.Y0 graph}
def Qea (C : Qa D.toQc)
  (P : ∀ e, Qk (D'.edge e)) (p q r : C.Qv)
  (i : ℕ) (hi : (QJ P r.1).getVert i=C.Qj (C.QC r))
  (hout : Disjoint (Set.range (QG id ((QJ P r.1).take i))) (C.QW p)) :
  (Q8 C P p q).Walk (D'.vertex ((graph.src r.1))) (C.Qj (C.QC r)) :=
 ((Zq ((QJ P r.1).take i) (C.QW p) hout).mapLe
  (Qcc C P p q)).copy rfl hi
def Qeb (C : Qa D.toQc)
  (P : ∀ e, Qk (D'.edge e)) (p q r : C.Qv)
  (j : ℕ) (hj : (QJ P r.1).getVert j=C.Qj (C.QD r))
  (hout : Disjoint (Set.range (QG id ((QJ P r.1).drop j))) (C.QW p)) :
  (Q8 C P p q).Walk (C.Qj (C.QD r)) (D'.vertex ((graph.dst r.1))) :=
 ((Zq ((QJ P r.1).drop j) (C.QW p) hout).mapLe
  (Qcc C P p q)).copy hj rfl
theorem QgG (C : Qa D.toQc)
  (P : ∀ e, Qk (D'.edge e)) (p q r : C.Qv)
  (i : ℕ) (hi : (QJ P r.1).getVert i=C.Qj (C.QC r))
  (hout : Disjoint (Set.range (QG id ((QJ P r.1).take i))) (C.QW p)) :
  Set.range (QG id (Qea C P p q r i hi hout))=
   Set.range (QG id ((QJ P r.1).take i)) := by
 rw [Qea,QdT,QdA,Qd4]
theorem QgH (C : Qa D.toQc)
  (P : ∀ e, Qk (D'.edge e)) (p q r : C.Qv)
  (j : ℕ) (hj : (QJ P r.1).getVert j=C.Qj (C.QD r))
  (hout : Disjoint (Set.range (QG id ((QJ P r.1).drop j))) (C.QW p)) :
  Set.range (QG id (Qeb C P p q r j hj hout))=
   Set.range (QG id ((QJ P r.1).drop j)) := by
 rw [Qeb,QdT,QdA,Qd4]
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
variable  {D D' : Qd.Y0 graph}
structure Qm (C : Qa D.toQc)
  (P : ∀ e, Qk (D'.edge e)) (r : C.Qv) where
 first : Fin ((P r.1).pieces+1)
 last : Fin ((P r.1).pieces+1)
 ordered : first < last
 QhD : (QJ P r.1).getVert first.val=C.Qj (C.QC r)
 QhO : (QJ P r.1).getVert last.val=C.Qj (C.QD r)
 QcT : Disjoint (Set.range (QG id ((QJ P r.1).take first.val))) (C.QW r)
 QcU : Disjoint (Set.range (QG id ((QJ P r.1).drop last.val))) (C.QW r)
theorem Qe.QcV {C : Qa D.toQc} (E : Qe C)
  (v : Vertex → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
  (P : ∀ e, Qk ((E.QV v hvinj hv hdet).edge e))
  (hport : ∀ e t, E.QI v e t ∈ Set.range C.Qj → t ∈ Set.range (P e).knot)
  (r : C.Qv) : Nonempty (Qm C P r) := by
 obtain ⟨i,j,hij,hi,hj,hout,hout'⟩ := E.Qfm v hvinj hv hdet P hport r
 exact ⟨⟨i,j,hij,hi,hj,hout,hout'⟩⟩
namespace Qm
variable {C : Qa D.toQc} {P : ∀ e, Qk (D'.edge e)}
 {p q r : C.Qv}
def Qfc (K : Qm C P r) (p q : C.Qv)
  (hr : C.Qn r=C.Qn p) :
  (Q8 C P p q).Walk (D'.vertex ((graph.src r.1))) (C.Qj (C.QC r)) :=
 Qea C P p q r K.first.val K.QhD (by
  simpa only [Qa.QW,hr] using K.QcT)
def Qfd (K : Qm C P r) (p q : C.Qv)
  (hr : C.Qn r=C.Qn p) :
  (Q8 C P p q).Walk (C.Qj (C.QD r)) (D'.vertex ((graph.dst r.1))) :=
 Qeb C P p q r K.last.val K.QhO (by
  simpa only [Qa.QW,hr] using K.QcU)
theorem QeQ (K : Qm C P r) (p q : C.Qv)
  (hr : C.Qn r=C.Qn p) :
  Set.range (QG id (K.Qfc p q hr))=
   Set.range (QG id ((QJ P r.1).take K.first.val)) :=
 QgG _ _ _ _ _ _ _ _
theorem QeR (K : Qm C P r) (p q : C.Qv)
  (hr : C.Qn r=C.Qn p) :
  Set.range (QG id (K.Qfd p q hr))=
   Set.range (QG id ((QJ P r.1).drop K.last.val)) :=
 QgH _ _ _ _ _ _ _ _
end Qm
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
def Qdb {G : SimpleGraph P0} {a u v b : P0}
  (A : G.Walk a u) (h : G.Adj u v) (B : G.Walk v b) : G.Walk a b :=
 (A.append h.toWalk).append B
theorem Qep {G : SimpleGraph P0} {a u v b : P0}
  (A : G.Walk a u) (h : G.Adj u v) (B : G.Walk v b) :
  Set.range (QG id (Qdb A h B))=
   (Set.range (QG id A) ∪ segment ℝ u v) ∪ Set.range (QG id B) := by
 rw [Qdb,Qdi,Qdi,QfZ]
variable  {D D' : Qd.Y0 graph}
theorem Qdk (C : Qa D.toQc)
  (p q : C.Qv) (hadj : graph.src p.1 = graph.src q.1 ∨ graph.dst p.1 = graph.dst q.1) :
  D'.vertex (graph.src p.1) ≠ D'.vertex (graph.dst q.1) := by
 intro h
 have he := D'.vertex_injective h
 rcases hadj with hs | ht
 ·exact graph.loopless q.1 (hs.symm.trans he)
 ·exact graph.loopless p.1 (he.trans ht.symm)
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
variable  {D D' : Qd.Y0 graph}
namespace Qm
variable {C : Qa D.toQc} {P : ∀ e, Qk (D'.edge e)}
 {r : C.Qv}
theorem QgU (K : Qm C P r) : (P r.1).knot K.first < 1 := by
 rw [← (P r.1).last]
 exact (P r.1).increasing (K.ordered.trans_le (Fin.le_last _))
theorem Qhw (K : Qm C P r) : 0 < (P r.1).knot K.last := by
 rw [← (P r.1).first]
 exact (P r.1).increasing ((Fin.zero_le K.first).trans_lt K.ordered)
theorem Qgx (K : Qm C P r) (v : Vertex)
  (hv : D'.vertex v ∈ Set.range (QG id ((QJ P r.1).take K.first.val))) :
  v=(graph.src r.1) := by
 obtain ⟨t,ht,he⟩ := Qai P r.1 K.first hv
 rcases Qbk D'.toX0 r.1 t v he with ⟨_,hv⟩ | ⟨ht1,_⟩
 ·exact hv
 ·exact False.elim ((ht1 ▸ ht.2).not_gt K.QgU)
theorem Qgy (K : Qm C P r) (v : Vertex)
  (hv : D'.vertex v ∈ Set.range (QG id ((QJ P r.1).drop K.last.val))) :
  v=(graph.dst r.1) := by
 obtain ⟨t,ht,he⟩ := Qaj P r.1 K.last hv
 rcases Qbk D'.toX0 r.1 t v he with ⟨ht0,_⟩ | ⟨_,hv⟩
 ·exact False.elim ((ht0 ▸ ht.1).not_gt K.Qhw)
 ·exact hv
end Qm
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qm
variable  {D D' : Qd.Y0 graph}
 {C : Qa D.toQc} {P : ∀ e, Qk (D'.edge e)}
 {r : C.Qv}
theorem Qg3 (K : Qm C P r) :
  D'.edge r.1 ((P r.1).knot K.first)=C.Qj (C.QC r) :=
 ((Zj P r.1 K.first.val (by have h := K.first.isLt; omega)).trans
  ((P r.1).ZW K.first)).symm.trans K.QhD
theorem Qhf (K : Qm C P r) :
  D'.edge r.1 ((P r.1).knot K.last)=C.Qj (C.QD r) :=
 ((Zj P r.1 K.last.val (by have h := K.last.isLt; omega)).trans
  ((P r.1).ZW K.last)).symm.trans K.QhO
theorem Qa4 (K : Qm C P r) :
  Set.range (QG id ((QJ P r.1).take K.first.val)) ⊆ Set.range (D'.edge r.1) := by
 intro x hx
 obtain ⟨t,_,he⟩ := Qai P r.1 K.first hx
 exact ⟨t,he⟩
theorem Qa5 (K : Qm C P r) :
  Set.range (QG id ((QJ P r.1).drop K.last.val)) ⊆ Set.range (D'.edge r.1) := by
 intro x hx
 obtain ⟨t,_,he⟩ := Qaj P r.1 K.last hx
 exact ⟨t,he⟩
theorem Qfr (K : Qm C P r) :
  C.Qj (C.QC r) ∉ Set.range (QG id ((QJ P r.1).drop K.last.val)) := by
 intro hx
 obtain ⟨t,ht,he⟩ := Qaj P r.1 K.last hx
 have heq := D'.edge_injective r.1 (he.trans K.Qg3.symm)
 exact ((P r.1).increasing K.ordered).not_ge (heq ▸ ht.1)
theorem Qfs (K : Qm C P r) :
  C.Qj (C.QD r) ∉ Set.range (QG id ((QJ P r.1).take K.first.val)) := by
 intro hx
 obtain ⟨t,ht,he⟩ := Qai P r.1 K.first hx
 have heq := D'.edge_injective r.1 (he.trans K.Qhf.symm)
 exact ((P r.1).increasing K.ordered).not_ge (heq ▸ ht.2)
theorem Qeq (K : Qm C P r) :
  Disjoint (Set.range (QG id ((QJ P r.1).take K.first.val)))
   (Set.range (QG id ((QJ P r.1).drop K.last.val))) := by
 apply Set.disjoint_left.mpr
 intro x hx hy
 obtain ⟨t,ht,he⟩ := Qai P r.1 K.first hx
 obtain ⟨u,hu,hf⟩ := Qaj P r.1 K.last hy
 have heq := D'.edge_injective r.1 (he.trans hf.symm)
 exact ((P r.1).increasing K.ordered).not_ge (hu.1.trans (heq ▸ ht.2))
end Qb.Qm
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
variable  {D D' : Qd.Y0 graph}
 {C : Qa D.toQc} {P : ∀ e, Qk (D'.edge e)}
 {p q : C.Qv}
theorem Qhp : (Q8 C P p q).Adj
  (C.Qj (C.QC p)) (C.Qj (C.QD q)) :=
 Qbz C P p q true
theorem Qhg : (Q8 C P p q).Adj
  (C.Qj (C.QC q)) (C.Qj (C.QD p)) :=
 Qbz C P p q false
def QaT (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q) :
  (Q8 C P p q).Walk (D'.vertex ((graph.src p.1))) (D'.vertex ((graph.dst q.1))) :=
 Qdb (Kp.Qfc p q rfl)
  Qhp (Kq.Qfd p q hm.symm)
def QaH (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q) :
  (Q8 C P p q).Walk (D'.vertex ((graph.src q.1))) (D'.vertex ((graph.dst p.1))) :=
 Qdb (Kq.Qfc p q hm.symm)
  Qhg (Kp.Qfd p q rfl)
theorem QfE (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q) :
  Set.range (QG id (QaT Kp Kq hm))=
   (Set.range (QG id ((QJ P p.1).take Kp.first.val)) ∪
    segment ℝ (C.Qj (C.QC p)) (C.Qj (C.QD q))) ∪
   Set.range (QG id ((QJ P q.1).drop Kq.last.val)) := by
 rw [QaT,Qep,
  Qm.QeQ,Qm.QeR]
theorem Qfn (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q) :
  Set.range (QG id (QaH Kp Kq hm))=
   (Set.range (QG id ((QJ P q.1).take Kq.first.val)) ∪
    segment ℝ (C.Qj (C.QC q)) (C.Qj (C.QD p))) ∪
   Set.range (QG id ((QJ P p.1).drop Kp.last.val)) := by
 rw [QaH,Qep,
  Qm.QeQ,Qm.QeR]
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
variable  {D D' : Qd.Y0 graph}
 {C : Qa D.toQc} {P : ∀ e, Qk (D'.edge e)}
 {p q : C.Qv}
def Zv (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q) : Path (D'.vertex ((graph.src p.1))) (D'.vertex ((graph.dst q.1))) := by
 classical
 exact QG id (QaT Kp Kq hm).bypass
def Zt (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q) : Path (D'.vertex ((graph.src q.1))) (D'.vertex ((graph.dst p.1))) := by
 classical
 exact QG id (QaH Kp Kq hm).bypass
theorem QaX (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q)
  (hadj : graph.src p.1 = graph.src q.1 ∨ graph.dst p.1 = graph.dst q.1)
  (hemb : Xk (Q8 C P p q) id) :
  Function.Injective (Zv Kp Kq hm) := by
 classical
 exact Qd3 id hemb (Qdk C p q hadj)
  _ (QaT Kp Kq hm).bypass_isPath
theorem QaU (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q)
  (hadj : graph.src p.1 = graph.src q.1 ∨ graph.dst p.1 = graph.dst q.1)
  (hemb : Xk (Q8 C P p q) id) :
  Function.Injective (Zt Kp Kq hm) := by
 classical
 exact Qd3 id hemb (Qdk C q p (hadj.imp Eq.symm Eq.symm))
  _ (QaH Kp Kq hm).bypass_isPath
theorem QaE (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q) :
  Set.range (Zv Kp Kq hm) ⊆
   (Set.range (QG id ((QJ P p.1).take Kp.first.val)) ∪
    segment ℝ (C.Qj (C.QC p)) (C.Qj (C.QD q))) ∪
   Set.range (QG id ((QJ P q.1).drop Kq.last.val)) := by
 classical
 exact (Qb1 id (QaT Kp Kq hm)).trans
  (by rw [QfE])
theorem ZV (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q) :
  Set.range (Zt Kp Kq hm) ⊆
   (Set.range (QG id ((QJ P q.1).take Kq.first.val)) ∪
    segment ℝ (C.Qj (C.QC q)) (C.Qj (C.QD p))) ∪
   Set.range (QG id ((QJ P p.1).drop Kp.last.val)) := by
 classical
 exact (Qb1 id (QaH Kp Kq hm)).trans
  (by rw [Qfn])
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
variable  {D D' : Qd.Y0 graph}
 {C : Qa D.toQc} {P : ∀ e, Qk (D'.edge e)}
 {p q : C.Qv}
theorem QeL (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q) (hpq : p ≠ q) (x : P0)
  (hxp : x ∈ Set.range (C.Qy p)) (hxq : x ∈ Set.range (C.Qy q)) :
  x ∉ Set.range (Zv Kp Kq hm) ∧
   x ∉ Set.range (Zt Kp Kq hm) := by
 obtain ⟨hxin,havoid⟩ := C.QaS p q hpq x hxp hxq
 have hxinq : x ∈ C.QW q := by
  simpa only [Qa.QW,hm] using hxin
 constructor
 ·intro hx
  rcases QaE Kp Kq hm hx with (hx | hx) | hx
  ·exact Set.disjoint_left.mp Kp.QcT hx hxin
  ·exact havoid true hx
  ·exact Set.disjoint_left.mp Kq.QcU hx hxinq
 ·intro hx
  rcases ZV Kp Kq hm hx with (hx | hx) | hx
  ·exact Set.disjoint_left.mp Kq.QcT hx hxinq
  ·exact havoid false hx
  ·exact Set.disjoint_left.mp Kp.QcU hx hxin
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
variable  {D D' : Qd.Y0 graph}
 {C : Qa D.toQc} {P : ∀ e, Qk (D'.edge e)}
 {p q : C.Qv}
theorem Wq {V : Type*} (vertex : V → P0) (a b : V)
  (γ : Path (vertex a) (vertex b)) (hinj : Function.Injective γ)
  (hrange : ∀ v, vertex v ∈ Set.range γ → v=a ∨ v=b)
  (t : unitInterval) (ht : t ∈ Set.Ioo (0 : unitInterval) 1) (v : V) : γ t ≠ vertex v := by
 intro he
 rcases hrange v ⟨t,he⟩ with rfl | rfl
 ·exact ht.1.ne (hinj (he.trans γ.source.symm)).symm
 ·exact ht.2.ne (hinj (he.trans γ.target.symm))
theorem QeM (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q)
  (hv : ∀ j, Qg (D'.vertex j-D.vertex j) < C.radius^2)
  (j : Vertex) (hj : D'.vertex j ∈ Set.range (Zv Kp Kq hm)) :
  j=(graph.src p.1) ∨ j=(graph.dst q.1) := by
 rcases QaE Kp Kq hm hj with (hj | hj) | hj
 ·exact Or.inl (Kp.Qgx j hj)
 ·exact False.elim (C.QbI p q hm D'.vertex hv true j hj)
 ·exact Or.inr (Kq.Qgy j hj)
theorem Qer (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q)
  (hv : ∀ j, Qg (D'.vertex j-D.vertex j) < C.radius^2)
  (j : Vertex) (hj : D'.vertex j ∈ Set.range (Zt Kp Kq hm)) :
  j=(graph.src q.1) ∨ j=(graph.dst p.1) := by
 rcases ZV Kp Kq hm hj with (hj | hj) | hj
 ·exact Or.inl (Kq.Qgx j hj)
 ·exact False.elim (C.QbI p q hm D'.vertex hv false j hj)
 ·exact Or.inr (Kp.Qgy j hj)
theorem Qay
  (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q)
  (hv : ∀ j, Qg (D'.vertex j-D.vertex j) < C.radius^2)
  (hadj : graph.src p.1 = graph.src q.1 ∨ graph.dst p.1 = graph.dst q.1)
  (hemb : Xk (Q8 C P p q) id)
  (t : unitInterval) (ht : t ∈ Set.Ioo (0 : unitInterval) 1) (j : Vertex) :
  Zv Kp Kq hm t ≠ D'.vertex j :=
 Wq D'.vertex _ _ _
  (QaX Kp Kq hm hadj hemb)
  (QeM Kp Kq hm hv) t ht j
theorem Qav
  (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q)
  (hv : ∀ j, Qg (D'.vertex j-D.vertex j) < C.radius^2)
  (hadj : graph.src p.1 = graph.src q.1 ∨ graph.dst p.1 = graph.dst q.1)
  (hemb : Xk (Q8 C P p q) id)
  (t : unitInterval) (ht : t ∈ Set.Ioo (0 : unitInterval) 1) (j : Vertex) :
  Zt Kp Kq hm t ≠ D'.vertex j :=
 Wq D'.vertex _ _ _
  (QaU Kp Kq hm hadj hemb)
  (Qer Kp Kq hm hv) t ht j
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qd.X0
def Qaw (D : Qd.X0 graph) (e f : Edge)
  (γ : Path (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (δ : Path (D.vertex ((graph.src f))) (D.vertex ((graph.dst f))))
  (g : Edge) : Path (D.vertex ((graph.src g))) (D.vertex ((graph.dst g))) := by
 classical
 exact if h : g=e then γ.cast (congrArg (fun k : Edge => D.vertex ((graph.src k))) h)
  (congrArg (fun k : Edge => D.vertex ((graph.dst k))) h)
 else if h : g=f then δ.cast (congrArg (fun k : Edge => D.vertex ((graph.src k))) h)
  (congrArg (fun k : Edge => D.vertex ((graph.dst k))) h)
 else D.edge g
theorem QbD (D : Qd.X0 graph) (e f : Edge)
  (γ : Path (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (δ : Path (D.vertex ((graph.src f))) (D.vertex ((graph.dst f)))) :
  D.Qaw e f γ δ e=γ := by
 simp only [Qaw,dif_pos rfl,Path.cast_rfl_rfl]
theorem Qbn (D : Qd.X0 graph) (e f : Edge) (hef : e ≠ f)
  (γ : Path (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (δ : Path (D.vertex ((graph.src f))) (D.vertex ((graph.dst f)))) :
  D.Qaw e f γ δ f=δ := by
 simp only [Qaw,dif_neg (Ne.symm hef),dif_pos rfl,Path.cast_rfl_rfl]
theorem QbE (D : Qd.X0 graph) (e f : Edge)
  (γ : Path (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (δ : Path (D.vertex ((graph.src f))) (D.vertex ((graph.dst f))))
  (g : Edge) (hge : g ≠ e) (hgf : g ≠ f) :
  D.Qaw e f γ δ g=D.edge g := by
 simp only [Qaw,dif_neg hge,dif_neg hgf]
def QhP (D : Qd.X0 graph) (e f : Edge)
  (γ : Path (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (δ : Path (D.vertex ((graph.src f))) (D.vertex ((graph.dst f))))
  (hγ : Function.Injective γ) (hδ : Function.Injective δ)
  (hvγ : ∀ t, t ∈ Set.Ioo (0 : unitInterval) 1 → ∀ j, γ t ≠ D.vertex j)
  (hvδ : ∀ t, t ∈ Set.Ioo (0 : unitInterval) 1 → ∀ j, δ t ≠ D.vertex j) :
  Qd.X0 graph where
 vertex := D.vertex
 vertex_injective := D.vertex_injective
 edge := D.Qaw e f γ δ
 edge_injective := by
  intro g
  classical
  by_cases hge : g=e
  ·subst g
   rw [QbD]
   exact hγ
  by_cases hgf : g=f
  ·subst g
   rw [Qbn _ _ _ (Ne.symm hge)]
   exact hδ
  ·rw [QbE _ _ _ _ _ _ hge hgf]
   exact D.edge_injective g
 interior_avoids_vertices := by
  intro g t ht j
  classical
  by_cases hge : g=e
  ·subst g
   rw [QbD]
   exact hvγ t ht j
  by_cases hgf : g=f
  ·subst g
   rw [Qbn _ _ _ (Ne.symm hge)]
   exact hvδ t ht j
  ·rw [QbE _ _ _ _ _ _ hge hgf]
   exact D.interior_avoids_vertices g t ht j
end Qd.X0
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qd.X0
theorem QcW (D : Qd.X0 graph) (e f : Edge)
  (γ : Path (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (δ : Path (D.vertex ((graph.src f))) (D.vertex ((graph.dst f))))
  (g : Edge) (x : P0) (hx : x ∈ Set.range (D.Qaw e f γ δ g)) :
  (g=e ∧ x ∈ Set.range γ) ∨ (g=f ∧ x ∈ Set.range δ) ∨
   (g ≠ e ∧ g ≠ f ∧ x ∈ Set.range (D.edge g)) := by
 classical
 by_cases hge : g=e
 ·subst g
  exact Or.inl ⟨rfl,by simpa only [QbD] using hx⟩
 by_cases hgf : g=f
 ·subst g
  exact Or.inr (Or.inl ⟨rfl,by simpa only [Qbn D e f (Ne.symm hge)] using hx⟩)
 ·exact Or.inr (Or.inr ⟨hge,hgf,by simpa only [QbE D e f γ δ g hge hgf] using hx⟩)
end Qd.X0
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
variable  {D D' : Qd.Y0 graph}
 {C : Qa D.toQc} {P : ∀ e, Qk (D'.edge e)}
 {p q : C.Qv}
def Xw (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q) (hadj : (graph.src p.1)=(graph.src q.1) ∨ (graph.dst p.1)=(graph.dst q.1)) :
  Path (D'.vertex ((graph.src p.1))) (D'.vertex ((graph.dst p.1))) := by
 classical
 exact if h : (graph.src p.1)=(graph.src q.1) then (Zt Kp Kq hm).cast
  (congrArg (fun i => D'.vertex (i)) h) rfl
 else (Zv Kp Kq hm).cast rfl
  (congrArg (fun j => D'.vertex (j)) (hadj.resolve_left h))
def Xx (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q) (hadj : (graph.src p.1)=(graph.src q.1) ∨ (graph.dst p.1)=(graph.dst q.1)) :
  Path (D'.vertex ((graph.src q.1))) (D'.vertex ((graph.dst q.1))) := by
 classical
 exact if h : (graph.src p.1)=(graph.src q.1) then (Zv Kp Kq hm).cast
  (congrArg (fun i => D'.vertex (i)) h.symm) rfl
 else (Zt Kp Kq hm).cast rfl
  (congrArg (fun j => D'.vertex (j)) (hadj.resolve_left h).symm)
theorem Qe1 (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q) (hadj : (graph.src p.1)=(graph.src q.1) ∨ (graph.dst p.1)=(graph.dst q.1))
  (hemb : Xk (Q8 C P p q) id) :
  Function.Injective (Xw Kp Kq hm hadj) := by
 unfold Xw
 split
 ·exact QaU Kp Kq hm hadj hemb
 ·exact QaX Kp Kq hm hadj hemb
theorem Qe2 (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q) (hadj : (graph.src p.1)=(graph.src q.1) ∨ (graph.dst p.1)=(graph.dst q.1))
  (hemb : Xk (Q8 C P p q) id) :
  Function.Injective (Xx Kp Kq hm hadj) := by
 unfold Xx
 split
 ·exact QaX Kp Kq hm hadj hemb
 ·exact QaU Kp Kq hm hadj hemb
theorem QdF
  (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q) (hadj : (graph.src p.1)=(graph.src q.1) ∨ (graph.dst p.1)=(graph.dst q.1))
  (hv : ∀ j, Qg (D'.vertex j-D.vertex j) < C.radius^2)
  (hemb : Xk (Q8 C P p q) id)
  (t : unitInterval) (ht : t ∈ Set.Ioo (0 : unitInterval) 1) (j : Vertex) :
  Xw Kp Kq hm hadj t ≠ D'.vertex j := by
 unfold Xw
 split
 ·exact Qav Kp Kq hm hv hadj hemb t ht j
 ·exact Qay Kp Kq hm hv hadj hemb t ht j
theorem QdG
  (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q) (hadj : (graph.src p.1)=(graph.src q.1) ∨ (graph.dst p.1)=(graph.dst q.1))
  (hv : ∀ j, Qg (D'.vertex j-D.vertex j) < C.radius^2)
  (hemb : Xk (Q8 C P p q) id)
  (t : unitInterval) (ht : t ∈ Set.Ioo (0 : unitInterval) 1) (j : Vertex) :
  Xx Kp Kq hm hadj t ≠ D'.vertex j := by
 unfold Xx
 split
 ·exact Qay Kp Kq hm hv hadj hemb t ht j
 ·exact Qav Kp Kq hm hv hadj hemb t ht j
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
variable  {D D' : Qd.Y0 graph}
 {C : Qa D.toQc} {P : ∀ e, Qk (D'.edge e)}
 {p q : C.Qv}
def XM (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q) (hadj : (graph.src p.1)=(graph.src q.1) ∨ (graph.dst p.1)=(graph.dst q.1))
  (hv : ∀ j, Qg (D'.vertex j-D.vertex j) < C.radius^2)
  (hemb : Xk (Q8 C P p q) id) : Qd.X0 graph :=
 D'.toX0.QhP p.1 q.1
  (Xw Kp Kq hm hadj) (Xx Kp Kq hm hadj)
  (Qe1 Kp Kq hm hadj hemb)
  (Qe2 Kp Kq hm hadj hemb)
  (QdF Kp Kq hm hadj hv hemb)
  (QdG Kp Kq hm hadj hv hemb)
theorem QfF (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q) (hadj : (graph.src p.1)=(graph.src q.1) ∨ (graph.dst p.1)=(graph.dst q.1))
  (hv : ∀ j, Qg (D'.vertex j-D.vertex j) < C.radius^2)
  (hemb : Xk (Q8 C P p q) id) :
  (XM Kp Kq hm hadj hv hemb).edge p.1=Xw Kp Kq hm hadj :=
 Qd.X0.QbD _ _ _ _ _
theorem Qfo (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q) (hpq : p ≠ q) (hadj : (graph.src p.1)=(graph.src q.1) ∨ (graph.dst p.1)=(graph.dst q.1))
  (hv : ∀ j, Qg (D'.vertex j-D.vertex j) < C.radius^2)
  (hemb : Xk (Q8 C P p q) id) :
  (XM Kp Kq hm hadj hv hemb).edge q.1=Xx Kp Kq hm hadj :=
 Qd.X0.Qbn _ _ _ (fun he => hpq (C.QZ p q he hm)) _ _
theorem QfG (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q) (hadj : (graph.src p.1)=(graph.src q.1) ∨ (graph.dst p.1)=(graph.dst q.1))
  (hv : ∀ j, Qg (D'.vertex j-D.vertex j) < C.radius^2)
  (hemb : Xk (Q8 C P p q) id)
  (e : Edge) (hep : e ≠ p.1) (heq : e ≠ q.1) :
  (XM Kp Kq hm hadj hv hemb).edge e=D'.edge e :=
 Qd.X0.QbE _ _ _ _ _ _ hep heq
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
variable  {D D' : Qd.Y0 graph}
 {C : Qa D.toQc} {P : ∀ e, Qk (D'.edge e)}
 {p q : C.Qv}
theorem QdV
  (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q) (hpq : p ≠ q) (hadj : (graph.src p.1)=(graph.src q.1) ∨ (graph.dst p.1)=(graph.dst q.1))
  (x : P0) (hxp : x ∈ Set.range (C.Qy p)) (hxq : x ∈ Set.range (C.Qy q)) :
  x ∉ Set.range (Xw Kp Kq hm hadj) ∧
   x ∉ Set.range (Xx Kp Kq hm hadj) := by
 have ha := QeL Kp Kq hm hpq x hxp hxq
 constructor
 ·unfold Xw
  split
  ·exact ha.2
  ·exact ha.1
 ·unfold Xx
  split
  ·exact ha.1
  ·exact ha.2
theorem Qds
  (Kp : Qm C P p) (Kq : Qm C P q)
  (hm : C.Qn p=C.Qn q) (hpq : p ≠ q) (hadj : (graph.src p.1)=(graph.src q.1) ∨ (graph.dst p.1)=(graph.dst q.1))
  (hv : ∀ j, Qg (D'.vertex j-D.vertex j) < C.radius^2)
  (hemb : Xk (Q8 C P p q) id)
  (x : P0) (hxp : x ∈ Set.range (C.Qy p)) (hxq : x ∈ Set.range (C.Qy q))
  (hother : ∀ e, e ≠ p.1 → e ≠ q.1 → x ∉ Set.range (D'.edge e)) :
  ∀ e, x ∉ Set.range ((XM Kp Kq hm hadj hv hemb).edge e) := by
 have ha := QdV Kp Kq hm hpq hadj x hxp hxq
 intro e
 classical
 by_cases hep : e=p.1
 ·subst e
  rw [QfF]
  exact ha.1
 by_cases heq : e=q.1
 ·subst e
  rw [Qfo Kp Kq hm hpq]
  exact ha.2
 ·rw [QfG Kp Kq hm hadj hv hemb e hep heq]
  exact hother e hep heq
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qe
variable  {D : Qd.Y0 graph} {C : Qa D.toQc}
end Qb.Qe
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb
theorem ZP (a b : P0) (U S : Set P0)
  (hin : XF a b ⊆ U) (hout : Disjoint S U)
  (ha : a ∉ S) (hb : b ∉ S) : Disjoint (segment ℝ a b) S := by
 apply Set.disjoint_left.mpr
 intro x hx hs
 rcases QdM a b x hx with rfl | rfl | hx
 ·exact ha hs
 ·exact hb hs
 ·exact Set.disjoint_left.mp hout hs (hin hx)
namespace Qe
variable  {D : Qd.Y0 graph} {C : Qa D.toQc}
theorem Zb (E : Qe C)
  (v : Vertex → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (e : Edge) (r : C.Port) (her : e ≠ r.1.1) :
  C.Qj r ∉ Set.range (E.QI v e) :=
 fun hx => her (E.Qf5 v hv e r hx)
theorem Qcd (E : Qe C)
  (v : Vertex → P0) (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (p q : C.Qv) (hpq : p ≠ q) (hm : C.Qn p=C.Qn q)
  (i : Bool) (e : Edge) (hep : e ≠ p.1) (heq : e ≠ q.1) :
  Disjoint (segment ℝ (C.ZU p q i) (C.WH p q i))
   (Set.range (E.QI v e)) := by
 apply ZP _ _ (C.QW p) _
  (C.WJ p q hm i)
  (E.Qbg v hv p q hpq hm e hep heq)
 ·cases i
  ·exact E.Zb v hv e (C.QC q) heq
  ·exact E.Zb v hv e (C.QC p) hep
 ·cases i
  ·exact E.Zb v hv e (C.QD p) hep
  ·exact E.Zb v hv e (C.QD q) heq
end Qe
end Qb
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qe
variable  {D : Qd.Y0 graph} {C : Qa D.toQc}
 (E : Qe C) (v : Vertex → P0) (hvinj : Function.Injective v)
 (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
  Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
 (P : ∀ e, Qk ((E.QV v hvinj hv hdet).edge e))
 {p q : C.Qv}
theorem Qdt
  (Kq : Qm C P q) (hpq : p ≠ q) (hm : C.Qn p=C.Qn q) :
  Disjoint (segment ℝ (C.Qj (C.QC p)) (C.Qj (C.QD q)))
   (Set.range (QG id ((QJ P q.1).take Kq.first.val))) := by
 have hqp : q.1 ≠ p.1 := fun he => hpq (C.QZ p q he.symm hm)
 apply ZP _ _ (C.QW p) _ (C.WJ p q hm true)
 ·simpa only [Qa.QW,hm] using Kq.QcT
 ·intro hx
  exact E.Zb v hv q.1 (C.QC p) hqp (Kq.Qa4 hx)
 ·exact Kq.Qfs
theorem Qdu
  (Kp : Qm C P p) (hpq : p ≠ q) (hm : C.Qn p=C.Qn q) :
  Disjoint (segment ℝ (C.Qj (C.QC p)) (C.Qj (C.QD q)))
   (Set.range (QG id ((QJ P p.1).drop Kp.last.val))) := by
 have hpqe : p.1 ≠ q.1 := fun he => hpq (C.QZ p q he hm)
 apply ZP _ _ (C.QW p) _
  (C.WJ p q hm true) Kp.QcU
 ·exact Kp.Qfr
 ·intro hx
  exact E.Zb v hv p.1 (C.QD q) hpqe (Kp.Qa5 hx)
theorem Qdl
  (Kp : Qm C P p) (hpq : p ≠ q) (hm : C.Qn p=C.Qn q) :
  Disjoint (segment ℝ (C.Qj (C.QC q)) (C.Qj (C.QD p)))
   (Set.range (QG id ((QJ P p.1).take Kp.first.val))) := by
 have hpqe : p.1 ≠ q.1 := fun he => hpq (C.QZ p q he hm)
 apply ZP _ _ (C.QW p) _
  (C.WJ p q hm false) Kp.QcT
 ·intro hx
  exact E.Zb v hv p.1 (C.QC q) hpqe (Kp.Qa4 hx)
 ·exact Kp.Qfs
theorem Qdm
  (Kq : Qm C P q) (hpq : p ≠ q) (hm : C.Qn p=C.Qn q) :
  Disjoint (segment ℝ (C.Qj (C.QC q)) (C.Qj (C.QD p)))
   (Set.range (QG id ((QJ P q.1).drop Kq.last.val))) := by
 have hqp : q.1 ≠ p.1 := fun he => hpq (C.QZ p q he.symm hm)
 apply ZP _ _ (C.QW p) _ (C.WJ p q hm false)
 ·simpa only [Qa.QW,hm] using Kq.QcU
 ·exact Kq.Qfr
 ·intro hx
  exact E.Zb v hv q.1 (C.QD p) hqp (Kq.Qa5 hx)
end Qb.Qe
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qe
variable  {D : Qd.Y0 graph} {C : Qa D.toQc}
 (E : Qe C) (v : Vertex → P0) (hvinj : Function.Injective v)
 (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
  Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
 (P : ∀ e, Qk ((E.QV v hvinj hv hdet).edge e))
 {p q : C.Qv}
theorem Qe3
  (Kp : Qm C P p) (Kq : Qm C P q)
  (hpq : p ≠ q) (hm : C.Qn p=C.Qn q)
  (hcross : Xo (C.Qj (C.QC p)) (C.Qj (C.QD p))
   (C.Qj (C.QC q)) (C.Qj (C.QD q)))
  (x : P0) (hx : x ∈ Set.range (Zv Kp Kq hm))
  (hy : x ∈ Set.range (Zt Kp Kq hm)) :
  (x ∈ Set.range (QG id ((QJ P p.1).take Kp.first.val)) ∧
   x ∈ Set.range (QG id ((QJ P q.1).take Kq.first.val))) ∨
  (x ∈ Set.range (QG id ((QJ P p.1).drop Kp.last.val)) ∧
   x ∈ Set.range (QG id ((QJ P q.1).drop Kq.last.val))) := by
 have hFP := E.Qdt v hvinj hv hdet P Kq hpq hm
 have hFS := E.Qdu v hvinj hv hdet P Kp hpq hm
 have hBP := E.Qdl v hvinj hv hdet P Kp hpq hm
 have hBS := E.Qdm v hvinj hv hdet P Kq hpq hm
 have hchord := C.QcR p q hcross true false (by decide)
 rcases QaE Kp Kq hm hx with (hx | hx) | hx
 ·rcases ZV Kp Kq hm hy with (hy | hy) | hy
  ·exact Or.inl ⟨hx,hy⟩
  ·exact False.elim (Set.disjoint_left.mp hBP hy hx)
  ·exact False.elim (Set.disjoint_left.mp Kp.Qeq hx hy)
 ·rcases ZV Kp Kq hm hy with (hy | hy) | hy
  ·exact False.elim (Set.disjoint_left.mp hFP hx hy)
  ·exact False.elim (Set.disjoint_left.mp hchord hx hy)
  ·exact False.elim (Set.disjoint_left.mp hFS hx hy)
 ·rcases ZV Kp Kq hm hy with (hy | hy) | hy
  ·exact False.elim (Set.disjoint_left.mp Kq.Qeq hy hx)
  ·exact False.elim (Set.disjoint_left.mp hBS hy hx)
  ·exact Or.inr ⟨hy,hx⟩
theorem QdZ
  (Kp : Qm C P p) (Kq : Qm C P q)
  (hpq : p ≠ q) (hm : C.Qn p=C.Qn q)
  (hcross : Xo (C.Qj (C.QC p)) (C.Qj (C.QD p))
   (C.Qj (C.QC q)) (C.Qj (C.QD q)))
  (x : P0) (hx : x ∈ Set.range (Zv Kp Kq hm))
  (hy : x ∈ Set.range (Zt Kp Kq hm)) :
  x ∈ Set.range (E.QI v p.1) ∧ x ∈ Set.range (E.QI v q.1) := by
 rcases E.Qe3 v hvinj hv hdet P Kp Kq hpq hm hcross x hx hy with h | h
 ·exact ⟨Kp.Qa4 h.1,Kq.Qa4 h.2⟩
 ·exact ⟨Kp.Qa5 h.1,Kq.Qa5 h.2⟩
end Qb.Qe
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qe
variable  {D : Qd.Y0 graph} {C : Qa D.toQc}
 (E : Qe C) (v : Vertex → P0) (hvinj : Function.Injective v)
 (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
  Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
 (P : ∀ e, Qk ((E.QV v hvinj hv hdet).edge e))
 {p q : C.Qv}
theorem QdW
  (Kp : Qm C P p) (Kq : Qm C P q)
  (hpq : p ≠ q) (hm : C.Qn p=C.Qn q)
  (e : Edge) (hep : e ≠ p.1) (heq : e ≠ q.1)
  (x : P0) (hx : x ∈ Set.range (Zv Kp Kq hm))
  (hy : x ∈ Set.range (E.QI v e)) :
  x ∈ Set.range (E.QI v p.1) ∨ x ∈ Set.range (E.QI v q.1) := by
 rcases QaE Kp Kq hm hx with (hx | hx) | hx
 ·exact Or.inl (Kp.Qa4 hx)
 ·exact False.elim (Set.disjoint_left.mp (E.Qcd v hv p q hpq hm true e hep heq) hx hy)
 ·exact Or.inr (Kq.Qa5 hx)
theorem QdH
  (Kp : Qm C P p) (Kq : Qm C P q)
  (hpq : p ≠ q) (hm : C.Qn p=C.Qn q)
  (e : Edge) (hep : e ≠ p.1) (heq : e ≠ q.1)
  (x : P0) (hx : x ∈ Set.range (Zt Kp Kq hm))
  (hy : x ∈ Set.range (E.QI v e)) :
  x ∈ Set.range (E.QI v p.1) ∨ x ∈ Set.range (E.QI v q.1) := by
 rcases ZV Kp Kq hm hx with (hx | hx) | hx
 ·exact Or.inr (Kq.Qa4 hx)
 ·exact False.elim (Set.disjoint_left.mp (E.Qcd v hv p q hpq hm false e hep heq) hx hy)
 ·exact Or.inl (Kp.Qa5 hx)
theorem QbM
  (Kp : Qm C P p) (Kq : Qm C P q)
  (hpq : p ≠ q) (hm : C.Qn p=C.Qn q) (hadj : (graph.src p.1)=(graph.src q.1) ∨ (graph.dst p.1)=(graph.dst q.1))
  (e : Edge) (hep : e ≠ p.1) (heq : e ≠ q.1)
  (x : P0) (hx : x ∈ Set.range (Xw Kp Kq hm hadj) ∨
   x ∈ Set.range (Xx Kp Kq hm hadj))
  (hy : x ∈ Set.range (E.QI v e)) :
  x ∈ Set.range (E.QI v p.1) ∨ x ∈ Set.range (E.QI v q.1) := by
 have hf := E.QdW v hvinj hv hdet P Kp Kq hpq hm e hep heq x
 have hb := E.QdH v hvinj hv hdet P Kp Kq hpq hm e hep heq x
 rcases hx with hx | hx
 ·unfold Xw at hx
  split at hx
  ·exact hb hx hy
  ·exact hf hx hy
 ·unfold Xx at hx
  split at hx
  ·exact hf hx hy
  ·exact hb hx hy
theorem Qbh
  (Kp : Qm C P p) (Kq : Qm C P q)
  (hpq : p ≠ q) (hm : C.Qn p=C.Qn q) (hadj : (graph.src p.1)=(graph.src q.1) ∨ (graph.dst p.1)=(graph.dst q.1))
  (hcross : Xo (C.Qj (C.QC p)) (C.Qj (C.QD p))
   (C.Qj (C.QC q)) (C.Qj (C.QD q)))
  (x : P0) (hx : x ∈ Set.range (Xw Kp Kq hm hadj))
  (hy : x ∈ Set.range (Xx Kp Kq hm hadj)) :
  x ∈ Set.range (E.QI v p.1) ∧ x ∈ Set.range (E.QI v q.1) := by
 have hh := E.QdZ v hvinj hv hdet P Kp Kq hpq hm hcross x
 by_cases h : (graph.src p.1)=(graph.src q.1)
 ·simp only [Xw,Xx,dif_pos h] at hx hy
  exact hh hy hx
 ·simp only [Xw,Xx,dif_neg h] at hx hy
  exact hh hx hy
end Qb.Qe
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qe
variable  {D : Qd.Y0 graph} {C : Qa D.toQc}
 (E : Qe C) (v : Vertex → P0) (hvinj : Function.Injective v)
 (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
  Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
 (P : ∀ e, Qk ((E.QV v hvinj hv hdet).edge e))
 {p q : C.Qv}
theorem Qdn
  (Kp : Qm C P p) (Kq : Qm C P q)
  (hpq : p ≠ q) (hm : C.Qn p=C.Qn q) (hadj : (graph.src p.1)=(graph.src q.1) ∨ (graph.dst p.1)=(graph.dst q.1))
  (hcross : Xo (C.Qj (C.QC p)) (C.Qj (C.QD p))
   (C.Qj (C.QC q)) (C.Qj (C.QD q)))
  (hemb : Xk (Q8 C P p q) id) :
  Qd.C0 (XM Kp Kq hm hadj hv hemb) ⊆
   Qd.C0 (E.QV v hvinj hv hdet).toX0 := by
 let B := (E.QV v hvinj hv hdet).toX0
 let A := XM Kp Kq hm hadj hv hemb
 intro x hx
 obtain ⟨e,f,hef,hxe,hxf⟩ := hx
 have havoid : ∀ j, x ≠ B.vertex j := ZF A e x hxe
 have hpair (hx : x ∈ Set.range (Xw Kp Kq hm hadj))
   (hy : x ∈ Set.range (Xx Kp Kq hm hadj)) : x ∈ Qd.C0 B := by
  have hh := E.Qbh v hvinj hv hdet P Kp Kq hpq hm hadj hcross x hx hy
  exact Wt B p.1 q.1
   (fun he => hpq (C.QZ p q he hm)) x hh.1 hh.2 havoid
 have hmixed (g : Edge) (hgp : g ≠ p.1) (hgq : g ≠ q.1)
   (hx : x ∈ Set.range (Xw Kp Kq hm hadj) ∨
    x ∈ Set.range (Xx Kp Kq hm hadj))
   (hy : x ∈ Set.range (B.edge g)) : x ∈ Qd.C0 B := by
  rcases E.QbM v hvinj hv hdet P Kp Kq hpq hm hadj g hgp hgq x hx hy with h | h
  ·exact Wt B p.1 g (Ne.symm hgp) x h hy havoid
  ·exact Wt B q.1 g (Ne.symm hgq) x h hy havoid
 have hcases (g : Edge) (hg : x ∈ Set.range (A.edge g)) :=
  B.QcW p.1 q.1 (Xw Kp Kq hm hadj)
   (Xx Kp Kq hm hadj) g x hg
 rcases hcases e (XO A e hxe) with ⟨hep,hx⟩ | ⟨heq,hx⟩ | ⟨hep,heq,hx⟩
 ·rcases hcases f (XO A f hxf) with ⟨hfp,hy⟩ | ⟨hfq,hy⟩ | ⟨hfp,hfq,hy⟩
  ·exact False.elim (hef (hep.trans hfp.symm))
  ·exact hpair hx hy
  ·exact hmixed f hfp hfq (Or.inl hx) hy
 ·rcases hcases f (XO A f hxf) with ⟨hfp,hy⟩ | ⟨hfq,hy⟩ | ⟨hfp,hfq,hy⟩
  ·exact hpair hy hx
  ·exact False.elim (hef (heq.trans hfq.symm))
  ·exact hmixed f hfp hfq (Or.inr hx) hy
 ·rcases hcases f (XO A f hxf) with ⟨hfp,hy⟩ | ⟨hfq,hy⟩ | ⟨hfp,hfq,hy⟩
  ·exact hmixed e hep heq (Or.inl hy) hx
  ·exact hmixed e hep heq (Or.inr hy) hx
  ·exact Wt B e f hef x hx hy havoid
end Qb.Qe
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qe
variable  {D : Qd.Y0 graph} {C : Qa D.toQc}
 (E : Qe C) (v : Vertex → P0) (hvinj : Function.Injective v)
 (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
  Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
 {p q : C.Qv}
theorem QcI (hpq : p ≠ q) (x : P0)
  (hxp : x ∈ Set.range (C.Qy p)) (hxq : x ∈ Set.range (C.Qy q)) :
  x ∈ Qd.C0 (E.QV v hvinj hv hdet).toX0 := by
 have hm := C.XC p q hxp hxq
 have hxin := (C.QaS p q hpq x hxp hxq).1
 have hxinq : x ∈ C.QW q := by
  simpa only [Qa.QW,hm] using hxin
 apply Wt (E.QV v hvinj hv hdet).toX0
  p.1 q.1 (fun he => hpq (C.QZ p q he hm)) x
  ((E.ZL v hv p x hxin).mpr hxp)
  ((E.ZL v hv q x hxinq).mpr hxq)
 intro j he
 exact Set.disjoint_left.mp (C.XE p j) hxin (he.symm ▸ (hv j).le)
theorem QaV
  (P : ∀ e, Qk ((E.QV v hvinj hv hdet).edge e))
  (Kp : Qm C P p) (Kq : Qm C P q)
  (hpq : p ≠ q) (hm : C.Qn p=C.Qn q) (hadj : (graph.src p.1)=(graph.src q.1) ∨ (graph.dst p.1)=(graph.dst q.1))
  (hemb : Xk (Q8 C P p q) id)
  (x : P0) (hxp : x ∈ Set.range (C.Qy p)) (hxq : x ∈ Set.range (C.Qy q)) :
  (Qd.C0 (XM Kp Kq hm hadj hv hemb)).Finite ∧
   (Qd.C0 (XM Kp Kq hm hadj hv hemb)).ncard <
    (Qd.C0 (E.QV v hvinj hv hdet).toX0).ncard := by
 have hcross := C.WK p q hpq x hxp hxq
 have hsub := E.Qdn v hvinj hv hdet P Kp Kq hpq hm hadj hcross hemb
 have hfinite := (E.QV v hvinj hv hdet).crossings_finite
 have hremoved := Qds Kp Kq hm hpq hadj hv hemb x hxp hxq (by
  intro e hep heq hx
  exact Set.disjoint_left.mp (E.Qbg v hv p q hpq hm e hep heq)
   hx (C.QaS p q hpq x hxp hxq).1)
 have hnot : x ∉ Qd.C0 (XM Kp Kq hm hadj hv hemb) := by
  rintro ⟨e,f,hef,hxe,hxf⟩
  exact hremoved e (XO _ e hxe)
 refine ⟨hfinite.subset hsub,Set.ncard_lt_ncard ⟨hsub,?_⟩ hfinite⟩
 intro hrev
 exact hnot (hrev (E.QcI v hvinj hv hdet hpq x hxp hxq))
end Qb.Qe
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qe
variable  {D : Qd.Y0 graph} {C : Qa D.toQc}
 (E : Qe C) (v : Vertex → P0) (hvinj : Function.Injective v)
 (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
  Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
 (P : ∀ e, Qk ((E.QV v hvinj hv hdet).edge e))
 {p q : C.Qv}
theorem Qes
  (Kp : Qm C P p) (Kq : Qm C P q)
  (hpq : p ≠ q) (hm : C.Qn p=C.Qn q) (hadj : (graph.src p.1)=(graph.src q.1) ∨ (graph.dst p.1)=(graph.dst q.1))
  (hcross : Xo (C.Qj (C.QC p)) (C.Qj (C.QD p))
   (C.Qj (C.QC q)) (C.Qj (C.QD q)))
  (hemb : Xk (Q8 C P p q) id)
  (e f g : Edge) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
  Qd.E0 (XM Kp Kq hm hadj hv hemb) e ∩
   Qd.E0 (XM Kp Kq hm hadj hv hemb) f ∩
   Qd.E0 (XM Kp Kq hm hadj hv hemb) g = ∅ := by
 let B := E.QV v hvinj hv hdet
 let A := XM Kp Kq hm hadj hv hemb
 apply Set.eq_empty_iff_forall_notMem.mpr
 intro x hx
 obtain ⟨⟨hxe,hxf⟩,hxg⟩ := hx
 have havoid : ∀ j, x ≠ B.vertex j := ZF A e x hxe
 have hthree (a b c : Edge) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
   (ha : x ∈ Set.range (B.edge a)) (hb : x ∈ Set.range (B.edge b))
   (hc : x ∈ Set.range (B.edge c)) : False := by
  have hmem : x ∈ Qd.E0 B.toX0 a ∩ Qd.E0 B.toX0 b ∩
    Qd.E0 B.toX0 c :=
   ⟨⟨XL _ a x ha havoid,
    XL _ b x hb havoid⟩,XL _ c x hc havoid⟩
  rw [B.no_triples a b c hab hac hbc] at hmem
  exact hmem
 have htwo (a : Edge) (hap : a ≠ p.1) (haq : a ≠ q.1)
   (hp : x ∈ Set.range (Xw Kp Kq hm hadj))
   (hq : x ∈ Set.range (Xx Kp Kq hm hadj))
   (ha : x ∈ Set.range (B.edge a)) : False := by
  have hh := E.Qbh v hvinj hv hdet P Kp Kq hpq hm hadj hcross x hp hq
  exact hthree p.1 q.1 a (fun he => hpq (C.QZ p q he hm))
   (Ne.symm hap) (Ne.symm haq) hh.1 hh.2 ha
 have hone (a b : Edge) (hab : a ≠ b)
   (hap : a ≠ p.1) (haq : a ≠ q.1) (hbp : b ≠ p.1) (hbq : b ≠ q.1)
   (hh : x ∈ Set.range (Xw Kp Kq hm hadj) ∨
    x ∈ Set.range (Xx Kp Kq hm hadj))
   (ha : x ∈ Set.range (B.edge a)) (hb : x ∈ Set.range (B.edge b)) : False := by
  rcases E.QbM v hvinj hv hdet P Kp Kq hpq hm hadj a hap haq x hh ha with hp | hq
  ·exact hthree p.1 a b (Ne.symm hap) (Ne.symm hbp) hab hp ha hb
  ·exact hthree q.1 a b (Ne.symm haq) (Ne.symm hbq) hab hq ha hb
 have hcases (a : Edge) (ha : x ∈ Set.range (A.edge a)) :=
  B.toX0.QcW p.1 q.1 (Xw Kp Kq hm hadj)
   (Xx Kp Kq hm hadj) a x ha
 have hec := hcases e (XO A e hxe)
 have hfc := hcases f (XO A f hxf)
 have hgc := hcases g (XO A g hxg)
 rcases hec with ⟨hep,hx⟩ | ⟨heq,hx⟩ | ⟨hep,heq,hx⟩
 ·rcases hfc with ⟨hfp,hy⟩ | ⟨hfq,hy⟩ | ⟨hfp,hfq,hy⟩
  ·exact hef (hep.trans hfp.symm)
  ·rcases hgc with ⟨hgp,hz⟩ | ⟨hgq,hz⟩ | ⟨hgp,hgq,hz⟩
   ·exact heg (hep.trans hgp.symm)
   ·exact hfg (hfq.trans hgq.symm)
   ·exact htwo g hgp hgq hx hy hz
  ·rcases hgc with ⟨hgp,hz⟩ | ⟨hgq,hz⟩ | ⟨hgp,hgq,hz⟩
   ·exact heg (hep.trans hgp.symm)
   ·exact htwo f hfp hfq hx hz hy
   ·exact hone f g hfg hfp hfq hgp hgq (Or.inl hx) hy hz
 ·rcases hfc with ⟨hfp,hy⟩ | ⟨hfq,hy⟩ | ⟨hfp,hfq,hy⟩
  ·rcases hgc with ⟨hgp,hz⟩ | ⟨hgq,hz⟩ | ⟨hgp,hgq,hz⟩
   ·exact hfg (hfp.trans hgp.symm)
   ·exact heg (heq.trans hgq.symm)
   ·exact htwo g hgp hgq hy hx hz
  ·exact hef (heq.trans hfq.symm)
  ·rcases hgc with ⟨hgp,hz⟩ | ⟨hgq,hz⟩ | ⟨hgp,hgq,hz⟩
   ·exact htwo f hfp hfq hz hx hy
   ·exact heg (heq.trans hgq.symm)
   ·exact hone f g hfg hfp hfq hgp hgq (Or.inr hx) hy hz
 ·rcases hfc with ⟨hfp,hy⟩ | ⟨hfq,hy⟩ | ⟨hfp,hfq,hy⟩
  ·rcases hgc with ⟨hgp,hz⟩ | ⟨hgq,hz⟩ | ⟨hgp,hgq,hz⟩
   ·exact hfg (hfp.trans hgp.symm)
   ·exact htwo e hep heq hy hz hx
   ·exact hone e g heg hep heq hgp hgq (Or.inl hy) hx hz
  ·rcases hgc with ⟨hgp,hz⟩ | ⟨hgq,hz⟩ | ⟨hgp,hgq,hz⟩
   ·exact htwo e hep heq hz hy hx
   ·exact hfg (hfq.trans hgq.symm)
   ·exact hone e g heg hep heq hgp hgq (Or.inr hy) hx hz
  ·rcases hgc with ⟨hgp,hz⟩ | ⟨hgq,hz⟩ | ⟨hgp,hgq,hz⟩
   ·exact hone e f hef hep heq hfp hfq (Or.inl hz) hx hy
   ·exact hone e f hef hep heq hfp hfq (Or.inr hz) hx hy
   ·exact hthree e f g hef heg hfg hx hy hz
end Qb.Qe
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qe
variable  {D : Qd.Y0 graph} {C : Qa D.toQc}
 (E : Qe C) (v : Vertex → P0) (hvinj : Function.Injective v)
 (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
  Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
 (P : ∀ e, Qk ((E.QV v hvinj hv hdet).edge e))
 {p q : C.Qv}
def QcX
  (Kp : Qm C P p) (Kq : Qm C P q)
  (hpq : p ≠ q) (hm : C.Qn p=C.Qn q) (hadj : (graph.src p.1)=(graph.src q.1) ∨ (graph.dst p.1)=(graph.dst q.1))
  (hemb : Xk (Q8 C P p q) id)
  (x : P0) (hxp : x ∈ Set.range (C.Qy p)) (hxq : x ∈ Set.range (C.Qy q)) :
  Qc graph where
 toX0 := XM Kp Kq hm hadj hv hemb
 crossings_finite := (E.QaV v hvinj hv hdet P Kp Kq hpq hm hadj hemb x hxp hxq).1
 no_triples := E.Qes v hvinj hv hdet P Kp Kq hpq hm hadj
  (C.WK p q hpq x hxp hxq) hemb
theorem QdI
  (Kp : Qm C P p) (Kq : Qm C P q)
  (hpq : p ≠ q) (hm : C.Qn p=C.Qn q) (hadj : (graph.src p.1)=(graph.src q.1) ∨ (graph.dst p.1)=(graph.dst q.1))
  (hemb : Xk (Q8 C P p q) id)
  (x : P0) (hxp : x ∈ Set.range (C.Qy p)) (hxq : x ∈ Set.range (C.Qy q)) :
  Qaq (E.QcX v hvinj hv hdet P Kp Kq hpq hm hadj hemb x hxp hxq) <
   Qd.K0 (E.QV v hvinj hv hdet) := by
 rw [QcK]
 have h := (E.QaV v hvinj hv hdet P Kp Kq hpq hm hadj hemb x hxp hxq).2
 exact h.trans_eq (Set.ncard_eq_toFinset_card _ (E.QV v hvinj hv hdet).crossings_finite)
end Qb.Qe
end
end
section
noncomputable section
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qb.Qe
variable  {D : Qd.Y0 graph} {C : Qa D.toQc}
theorem Qec [Fintype Vertex] [Fintype Edge] (E : Qe C)
  (v : Vertex → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0)
  (p q : C.Qv) (hpq : p ≠ q) (hadj : (graph.src p.1)=(graph.src q.1) ∨ (graph.dst p.1)=(graph.dst q.1))
  (x : P0) (hxp : x ∈ Set.range (C.Qy p)) (hxq : x ∈ Set.range (C.Qy q)) :
  ∃ A : Qd.Y0 graph, (∀ e, Xc (A.edge e)) ∧
   Qd.K0 A < Qd.K0 (E.QV v hvinj hv hdet) := by
 have hm := C.XC p q hxp hxq
 have hcross := C.WK p q hpq x hxp hxq
 obtain ⟨P,hmark,hport⟩ := E.Qeo v hvinj hv hdet
 obtain ⟨Kp⟩ := E.QcV v hvinj hv hdet P hport p
 obtain ⟨Kq⟩ := E.QcV v hvinj hv hdet P hport q
 have hemb := Qfb C P hmark hport p q hm hcross
 let B := E.QcX v hvinj hv hdet P Kp Kq hpq hm hadj hemb x hxp hxq
 obtain ⟨A,hpoly,hcount⟩ := Qem B
 exact ⟨A,hpoly,hcount.trans_lt
  (E.QdI v hvinj hv hdet P Kp Kq hpq hm hadj hemb x hxp hxq)⟩
end Qb.Qe
end
end
end Qt
end
section
namespace Qt
section
noncomputable section
open Set
open scoped Classical
namespace Qd
variable {V E : Type}
def Qz.reorient (G : Qz V E) (reverse : E → Bool) : Qz V E where
 src e := if reverse e = true then G.dst e else G.src e
 dst e := if reverse e = true then G.src e else G.dst e
 loopless e := by
  by_cases h : reverse e = true
  ·simpa only [if_pos h] using (G.loopless e).symm
  ·simpa only [if_neg h] using G.loopless e
 simple e f h := by
  apply G.simple e f
  by_cases he : reverse e = true <;> by_cases hf : reverse f = true <;>
   simp [he,hf] at h <;> tauto
theorem Qb0 (t : unitInterval) :
  unitInterval.symm t ∈ Ioo (0 : unitInterval) 1 ↔ t ∈ Ioo (0 : unitInterval) 1 := by
 change (0 < 1-(t : ℝ) ∧ 1-(t : ℝ) < 1) ↔ (0 < (t : ℝ) ∧ (t : ℝ) < 1)
 constructor <;> rintro ⟨h0,h1⟩ <;> constructor <;> linarith
namespace X0
variable {G : Qz V E}
def Qbx (D : X0 G) (reverse : E → Bool) (e : E) :
  Path (D.vertex ((G.reorient reverse).src e)) (D.vertex ((G.reorient reverse).dst e)) :=
 if h : reverse e = true then (D.edge e).symm.cast
  (by simp only [Qz.reorient,if_pos h]) (by simp only [Qz.reorient,if_pos h])
 else (D.edge e).cast
  (by simp only [Qz.reorient,if_neg h]) (by simp only [Qz.reorient,if_neg h])
theorem Qae (D : X0 G) (reverse : E → Bool) (e : E)
  (t : unitInterval) : D.Qbx reverse e t =
   if reverse e = true then D.edge e (unitInterval.symm t) else D.edge e t := by
 unfold Qbx
 split <;> rfl
def reorient (D : X0 G) (reverse : E → Bool) :
  X0 (G.reorient reverse) where
 vertex := D.vertex
 vertex_injective := D.vertex_injective
 edge := D.Qbx reverse
 edge_injective e := by
  intro s t hst
  rw [Qae,Qae] at hst
  by_cases h : reverse e = true
  ·rw [if_pos h,if_pos h] at hst
   exact unitInterval.symm_bijective.1 (D.edge_injective e hst)
  ·rw [if_neg h,if_neg h] at hst
   exact D.edge_injective e hst
 interior_avoids_vertices e t ht v := by
  rw [Qae]
  by_cases h : reverse e = true
  ·rw [if_pos h]
   exact D.interior_avoids_vertices e _ ((Qb0 t).mpr ht) v
  ·rw [if_neg h]
   exact D.interior_avoids_vertices e t ht v
theorem Qat (D : X0 G) (reverse : E → Bool) (e : E) :
  E0 (D.reorient reverse) e = E0 D e := by
 ext x
 by_cases h : reverse e = true
 ·constructor
  ·rintro ⟨t,ht,hx⟩
   refine ⟨unitInterval.symm t,(Qb0 t).mpr ht,?_⟩
   change D.Qbx reverse e t = x at hx
   simpa only [Qae,if_pos h] using hx
  ·rintro ⟨t,ht,hx⟩
   refine ⟨unitInterval.symm t,(Qb0 t).mpr ht,?_⟩
   change D.Qbx reverse e (unitInterval.symm t) = x
   simpa only [Qae,if_pos h,unitInterval.symm_symm] using hx
 ·constructor
  ·rintro ⟨t,ht,hx⟩
   refine ⟨t,ht,?_⟩
   change D.Qbx reverse e t = x at hx
   simpa only [Qae,if_neg h] using hx
  ·rintro ⟨t,ht,hx⟩
   refine ⟨t,ht,?_⟩
   change D.Qbx reverse e t = x
   simpa only [Qae,if_neg h] using hx
theorem Qd5 (D : X0 G) (reverse : E → Bool) :
  C0 (D.reorient reverse) = C0 D := by
 ext x
 simp only [C0, mem_ofPred_eq, Qat]
end X0
namespace Y0
variable {G : Qz V E}
def reorient (D : Y0 G) (reverse : E → Bool) :
  Y0 (G.reorient reverse) where
 toX0 := D.toX0.reorient reverse
 crossings_finite := by
  rw [X0.Qd5]
  exact D.crossings_finite
 crossings_proper e f hef x he hf := by
  rw [X0.Qat] at he hf
  rw [X0.Qat,X0.Qat]
  exact D.crossings_proper e f hef x he hf
 no_triples e f g hef heg hfg := by
  simp only [X0.Qat]
  exact D.no_triples e f g hef heg hfg
theorem QgV (D : Y0 G) (reverse : E → Bool) :
  K0 (D.reorient reverse) = K0 D := by
 unfold K0
 congr 1
 ext x
 simp only [Set.Finite.mem_toFinset, reorient, X0.Qd5]
end Y0
end Qd
end
end
section
noncomputable section
namespace Qd
variable {V E : Type}
theorem Qz.QhQ {G H : Qz V E} (hs : G.src = H.src)
  (ht : G.dst = H.dst) : G = H := by
 cases G
 cases H
 cases hs
 cases ht
 rfl
theorem Qz.QhA (G : Qz V E) (reverse : E → Bool) :
  (G.reorient reverse).reorient reverse = G := by
 apply Qz.QhQ
 ·funext e
  by_cases h : reverse e = true <;> simp [Qz.reorient,h]
 ·funext e
  by_cases h : reverse e = true <;> simp [Qz.reorient,h]
namespace Y0
variable {G H : Qz V E}
def Qh2 (h : G = H) (D : Y0 G) : Y0 H := h ▸ D
theorem QgI (h : G = H) (D : Y0 G) :
  K0 (D.Qh2 h) = K0 D := by
 cases h
 rfl
theorem QhJ (D : Y0 G) (reverse : E → Bool)
  (hmin : ∀ A : Y0 G, K0 D ≤ K0 A) :
  ∀ A : Y0 (G.reorient reverse),
   K0 (D.reorient reverse) ≤ K0 A := by
 intro A
 have h := hmin ((A.reorient reverse).Qh2 (G.QhA reverse))
 simpa only [QgI,QgV] using h
end Y0
end Qd
end
end
section
noncomputable section
open Set
open scoped Classical
namespace Qd
variable {V E : Type} {G : Qz V E}
def Zw (D : X0 G)
  (P : ∀ e, Y.Qr (range (D.edge e))
   (D.vertex (G.src e)) (D.vertex (G.dst e)))
  (hP : ∀ e, Function.Injective (P e).path) : X0 G where
 vertex := D.vertex
 vertex_injective := D.vertex_injective
 edge e := (P e).path
 edge_injective := hP
 interior_avoids_vertices e t ht v :=
  Y.Wq D.vertex (G.src e) (G.dst e)
   (P e).path (hP e) (by
    intro w hw
    obtain ⟨s, hs⟩ := (P e).QbU hw
    rcases Qb.Qbk D e s w hs with h | h
    ·exact Or.inl h.2
    ·exact Or.inr h.2) t ht v
lemma Qbo (D : X0 G)
  (P : ∀ e, Y.Qr (range (D.edge e))
   (D.vertex (G.src e)) (D.vertex (G.dst e)))
  (hP : ∀ e, Function.Injective (P e).path)
  (htrace : ∀ e, range (P e).path = range (D.edge e)) (e : E) :
  E0 (Zw D P hP) e = E0 D e := by
 ext x
 constructor
 ·intro hx
  apply Qb.XL D e x
  ·rw [← htrace e]
   exact Qb.XO _ e hx
  ·exact Qb.ZF (Zw D P hP) e x hx
 ·intro hx
  apply Qb.XL (Zw D P hP) e x
  ·change x ∈ range (P e).path
   rw [htrace e]
   exact Qb.XO D e hx
  ·exact Qb.ZF D e x hx
lemma Qce (D : X0 G)
  (P : ∀ e, Y.Qr (range (D.edge e))
   (D.vertex (G.src e)) (D.vertex (G.dst e)))
  (hP : ∀ e, Function.Injective (P e).path)
  (htrace : ∀ e, range (P e).path = range (D.edge e)) :
  C0 (Zw D P hP) = C0 D := by
 ext x
 simp only [C0, Qbo D P hP htrace]
def QeS (D : Y0 G)
  (P : ∀ e, Y.Qr (range (D.edge e))
   (D.vertex (G.src e)) (D.vertex (G.dst e)))
  (hP : ∀ e, Function.Injective (P e).path)
  (htrace : ∀ e, range (P e).path = range (D.edge e)) : Y0 G where
 toX0 := Zw D.toX0 P hP
 crossings_finite := by
  rw [Qce D.toX0 P hP htrace]
  exact D.crossings_finite
 crossings_proper := by
  intro e f hef x he hf
  simp only [Qbo D.toX0 P hP htrace] at he hf ⊢
  exact D.crossings_proper e f hef x he hf
 no_triples := by
  intro e f g hef heg hfg
  simp only [Qbo D.toX0 P hP htrace]
  exact D.no_triples e f g hef heg hfg
lemma Qhh (D : Y0 G)
  (P : ∀ e, Y.Qr (range (D.edge e))
   (D.vertex (G.src e)) (D.vertex (G.dst e)))
  (hP : ∀ e, Function.Injective (P e).path)
  (htrace : ∀ e, range (P e).path = range (D.edge e)) :
  K0 (QeS D P hP htrace) = K0 D := by
 unfold K0
 congr 1
 ext x
 simp only [Set.Finite.mem_toFinset]
 change x ∈ C0 (Zw D.toX0 P hP) ↔ _
 rw [Qce D.toX0 P hP htrace]
lemma Qfe [Fintype V] (D : Y0 G)
  (hpoly : ∀ e, Y.Xc (D.edge e))
  (hnoadj : Qb.Qcj D)
  (hstraight : Qb.Qau D) :
  ∃ N : Qbi G, K0 N.toY0 = K0 D := by
 have hp (e : E) : ∃ P : Y.Qr (range (D.edge e))
   (D.vertex (G.src e)) (D.vertex (G.dst e)),
   range P.path = range (D.edge e) ∧ Function.Injective P.path ∧ 0 < P.pieces ∧
   ∀ Q : Y.Qr (range (D.edge e))
    (D.vertex (G.src e)) (D.vertex (G.dst e)), P.pieces ≤ Q.pieces := by
  obtain ⟨P, ht, hi, hn, _, _, hm⟩ :=
   Y.Qfi (D.edge e) (D.edge_injective e) (hpoly e)
  exact ⟨P, ht, hi, hn, hm⟩
 choose P htrace hinj hpos hmin using hp
 have hq (e : E) : ∃ Q : Qk (P e).path,
   ∀ i, (P e).path (Q.knot i) ∉ C0 D.toX0 :=
  Qf1 (P e) (hpos e) {x | x ∉ C0 D.toX0}
   (Qb.Qfk D hstraight e (P e) (hmin e))
 choose Q hQ using hq
 let N : Qbi G := {
  toY0 := QeS D P hinj htrace
  Qan := Q
  QhB := by
   intro e f hef hinc
   change Disjoint (E0 (Zw D.toX0 P hinj) e)
    (E0 (Zw D.toX0 P hinj) f)
   simp only [Qbo D.toX0 P hinj htrace]
   exact Set.disjoint_iff_inter_eq_empty.mpr (hnoadj.eq_empty e f hef hinc)
  Qfp := by
   intro e i
   change (P e).path ((Q e).knot i) ∉
    C0 (Zw D.toX0 P hinj)
   rw [Qce D.toX0 P hinj htrace]
   exact hQ e i }
 exact ⟨N, Qhh D P hinj htrace⟩
end Qd
end
end
section
noncomputable section
namespace Qb
open Y
variable {Vertex Edge : Type} {graph : Qd.Qz Vertex Edge}
namespace Qe
variable {D : Qd.Y0 graph}
 {C : Qa D.toQc}
theorem Qed (E : Qe C)
  (v : Vertex → P0) (hvinj : Function.Injective v)
  (hv : ∀ j, Qg (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
   Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0) :
  Qau (E.QV v hvinj hv hdet) := by
 constructor
 intro e f hef x hx hy
 obtain ⟨s,hs,he⟩ := hx
 obtain ⟨t,ht,hf⟩ := hy
 obtain ⟨p,q,hp,hq,hxp,hxq⟩ := E.XT v hv hdet e f hef x
  (fun j heq => E.Xq v hv e s hs j (he.trans heq)) ⟨s,he⟩ ⟨t,hf⟩
 have hpq : p ≠ q := fun heq => hef (hp.symm.trans ((congrArg Sigma.fst heq).trans hq))
 have hpx := (C.WX p q hpq x hxp hxq).1
 have hqx := (C.WX q p (Ne.symm hpq) x hxq hxp).1
 have hlocal (r : C.Qv) (hr : x ∈ C.QW r)
   (hxr : x ∈ Set.range (C.Qy r)) :
   WO (E.Xb v hvinj hv) r.1 x := by
  constructor
  refine ⟨C.Qj (C.QC r),C.Qj (C.QD r),
   C.Q7.ne (C.Xt r r),
   (C.QaM r x hr).mp hxr,C.QW r,C.Qci r,hr,?_⟩
  exact E.ZM v hvinj hv r
 change WO (E.Xb v hvinj hv) e x ∧
  WO (E.Xb v hvinj hv) f x
 exact ⟨by simpa only [hp] using hlocal p hpx hxp,by simpa only [hq] using hlocal q hqx hxq⟩
end Qe
end Qb
end
end
section
noncomputable section
namespace Qb
open Y
open scoped Classical
variable {Vertex Edge : Type} [Fintype Vertex] [Fintype Edge]
 {graph : Qd.Qz Vertex Edge}
theorem Qee (D : Qd.Y0 graph)
  (hmin : ∀ A : Qd.Y0 graph,
   Qd.K0 D ≤ Qd.K0 A)
  (e f : Edge) (hef : e ≠ f)
  (hadj : graph.src e = graph.src f ∨ graph.dst e = graph.dst f) :
  Qd.E0 D.toX0 e ∩
   Qd.E0 D.toX0 f = ∅ := by
 apply Set.eq_empty_iff_forall_notMem.mpr
 rintro x ⟨hxe,hxf⟩
 obtain ⟨C⟩ := Qca D.toQc
 obtain ⟨E⟩ := QbS C
 obtain ⟨v,hvinj,hv,hne,hdet⟩ := C.Qa9
 have hcount : Qd.K0 (E.QV v hvinj hv hdet) =
   Qd.K0 D :=
  le_antisymm (E.QbT v hvinj hv hdet) (hmin _)
 obtain ⟨y,hye,hyf⟩ := E.QdY v hvinj hv hdet hcount e f hef x hxe hxf
 obtain ⟨p,q,hp,hq,hyp,hyq⟩ := E.XT v hv hdet e f hef y
  (ZF (E.Xb v hvinj hv) e y hye)
  (XO (E.Xb v hvinj hv) e hye)
  (XO (E.Xb v hvinj hv) f hyf)
 have hpq : p ≠ q := fun h => hef (hp.symm.trans ((congrArg Sigma.fst h).trans hq))
 have hadj' : graph.src p.1 = graph.src q.1 ∨ graph.dst p.1 = graph.dst q.1 := by
  simpa only [hp,hq] using hadj
 obtain ⟨R,hRpoly,hRcount⟩ := E.Qec
  v hvinj hv hdet p q hpq hadj' y hyp hyq
 rw [hcount] at hRcount
 exact (not_lt_of_ge (hmin R)) hRcount
theorem Qhq (D : Qd.Y0 graph)
  (hmin : ∀ A : Qd.Y0 graph,
   Qd.K0 D ≤ Qd.K0 A) : Qcj D := by
 constructor
 intro e f hef hadj
 obtain ⟨i,he,hf⟩ : ∃ i, (graph.src e = i ∨ graph.dst e = i) ∧
   (graph.src f = i ∨ graph.dst f = i) := by
  rcases hadj with h | h | h | h
  ·exact ⟨graph.src e,Or.inl rfl,Or.inl h.symm⟩
  ·exact ⟨graph.src e,Or.inl rfl,Or.inr h.symm⟩
  ·exact ⟨graph.dst e,Or.inr rfl,Or.inl h.symm⟩
  ·exact ⟨graph.dst e,Or.inr rfl,Or.inr h.symm⟩
 let reverse : Edge → Bool := fun a => decide (graph.dst a = i)
 have hsource (a : Edge) (ha : graph.src a = i ∨ graph.dst a = i) :
   (graph.reorient reverse).src a = i := by
  simp only [Qd.Qz.reorient,reverse,decide_eq_true_eq]
  split
  ·assumption
  ·exact ha.resolve_right (by assumption)
 have h := Qee (D.reorient reverse)
  (D.QhJ reverse hmin) e f hef
  (Or.inl ((hsource e he).trans (hsource f hf).symm))
 simpa only [Qd.Y0.reorient,
  Qd.X0.Qat] using h
theorem Qgz (D : Qd.Y0 graph) :
  ∃ (B : Qd.Y0 graph) (C : Qa B.toQc)
   (E : Qe C) (v : Vertex → P0) (hvinj : Function.Injective v)
   (hv : ∀ j, Qg (v j-B.vertex j) < C.radius^2)
   (hdet : ∀ j (p q : C.Xg (C.QE j)), p ≠ q →
    Xf (C.Qj p.val-v j) (C.Qj q.val-v j) ≠ 0),
   Qcj (E.QV v hvinj hv hdet) ∧
    Qd.K0 (E.QV v hvinj hv hdet) =
     Qd.ordinaryCrossingNumber graph := by
 obtain ⟨B,hB⟩ := Qgj D
 obtain ⟨C⟩ := Qca B.toQc
 obtain ⟨E⟩ := QbS C
 obtain ⟨v,hvinj,hv,hne,hdet⟩ := C.Qa9
 let A := E.QV v hvinj hv hdet
 have hcount : Qd.K0 A = Qd.ordinaryCrossingNumber graph := by
  apply le_antisymm
  ·exact (E.QbT v hvinj hv hdet).trans_eq hB
  ·exact Qa7 A
 refine ⟨B,C,E,v,hvinj,hv,hdet,Qhq A ?_,hcount⟩
 intro R
 rw [hcount]
 exact Qa7 R
theorem Qdv (D : Qd.Y0 graph) :
  ∃ A : Qd.Y0 graph,
   Qd.K0 A = Qd.ordinaryCrossingNumber graph ∧
   (∀ e, Xc (A.edge e)) ∧ Qcj A ∧ Qau A := by
 obtain ⟨B,C,E,v,hvinj,hv,hdet,hnorm,hcount⟩ := Qgz D
 exact ⟨E.QV v hvinj hv hdet,hcount,E.QaJ v,
  hnorm,E.Qed v hvinj hv hdet⟩
end Qb
end
end
section
noncomputable section
namespace Qd
variable {V E : Type} [Fintype V] [Fintype E] (G : Qz V E)
theorem Qd0 (D : Y0 G) :
  ∃ N : Qbi G, K0 N.toY0 ≤ K0 D := by
 obtain ⟨A, hcount, hpoly, hnoadj, hstraight⟩ :=
  Qb.Qdv D
 obtain ⟨N, hN⟩ := Qfe A hpoly hnoadj hstraight
 exact ⟨N, (hN.trans hcount).le.trans (Qb.Qa7 D)⟩
end Qd
end
end
end Qt
end
namespace CertificateRealization
open Qt Qt.Qd
end CertificateRealization

namespace NormalizationLeaf
open Qt Qt.Qd
noncomputable def push {n} (D : OMA.S_arxiv_2009_03418.AdmissibleDrawing (OMA.S_arxiv_2009_03418.completeGraph n)) : Qd.Y0 (Qd.completeGraph n) where
 vertex := D.vertex
 vertex_injective := D.vertex_injective
 edge := D.edge
 edge_injective := D.edge_injective
 interior_avoids_vertices := D.interior_avoids_vertices
 crossings_finite := D.crossings_finite
 no_triples := D.no_triples
 crossings_proper e f h x he hf := ⟨(D.crossings_proper e f h x he hf).chart_exists⟩
noncomputable def pull {n} (A : Qd.Y0 (Qd.completeGraph n)) : OMA.S_arxiv_2009_03418.AdmissibleDrawing (OMA.S_arxiv_2009_03418.completeGraph n) where
 vertex := A.vertex
 vertex_injective := A.vertex_injective
 edge := A.edge
 edge_injective := A.edge_injective
 interior_avoids_vertices := A.interior_avoids_vertices
 crossings_finite := A.crossings_finite
 no_triples := A.no_triples
 crossings_proper e f h x he hf := ⟨(A.crossings_proper e f h x he hf).chart_exists⟩
theorem leaf : OMA.R_arxiv_2009_03418_R1_H2_R2_H1_R1_H2_R1.H1 := by
 intro n
 dsimp only
 intro D
 obtain ⟨N, hN⟩ := Qd0 _ (push D)
 refine ⟨pull N.toY0, ⟨fun e f hef hadj => N.QhB e f hef hadj, fun e => ?_⟩, hN⟩
 exact ⟨(N.Qan e).pieces, (N.Qan e).positive, (N.Qan e).knot, (N.Qan e).increasing,
  (N.Qan e).first, (N.Qan e).last, N.Qfp e, fun i t h₁ h₂ => (N.Qan e).affine i t h₁ h₂⟩
end NormalizationLeaf
theorem OMA.solution : OMA.R_arxiv_2009_03418_R1_H2_R2_H1_R1_H2_R1.H1 := NormalizationLeaf.leaf

