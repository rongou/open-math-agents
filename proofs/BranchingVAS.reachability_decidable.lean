import FormalConjectures.Paper.BranchingVAS
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Partrec
import Mathlib.Computability.DFA
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Computability.NFA
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.WellQuasiOrder
import Mathlib.GroupTheory.Finiteness
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
import Mathlib.Algebra.Order.Pi
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic
import Mathlib.Order.WellFoundedSet
import Mathlib
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.List.Forall2
import Mathlib.Order.WithBot
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
section
namespace BvasReach
open BranchingVAS
abbrev Input:=Σ d:ℕ,Bvas d×(Fin d→ ℤ)
def Reach (p:Input):Prop:=p.2.1.Reachable p.2.2
end BvasReach
end
section
namespace BvasReach
open BranchingVAS
namespace REConstruction
abbrev VecCode:=List ℤ
abbrev Rows:=List VecCode
abbrev Raw:=ℕ× Rows× Rows× Rows× VecCode
def pack (p:Input):Raw:=
 (p.1,p.2.1.1.map List.ofFn,p.2.1.unaryRules.map List.ofFn,
  p.2.1.binaryRules.map List.ofFn,List.ofFn p.2.2)
def normalize (d:ℕ) (v:VecCode):VecCode:=
 (List.range d).map fun i=>v.getD i 0
def addCode (d:ℕ) (u v:VecCode):VecCode:=
 (List.range d).map fun i=>u.getD i 0+ v.getD i 0
def nonneg (v:VecCode):Bool:=
 v.all fun z=>decide (0≤ z)
def seeds (q:Raw):Rows:=
 (q.2.1.map (normalize q.1)).filter nonneg
def extendRows (d:ℕ) (s rules:Rows) (f:VecCode→ VecCode):Rows:=
 s.flatMap fun v=>rules.map (addCode d (f v))
def step (q:Raw) (s:Rows):Rows:=
  s ++(extendRows q.1 s q.2.2.1 id ++
    s.flatMap (fun u=>extendRows q.1 s q.2.2.2.1 (addCode q.1 u))).filter nonneg
def layer (q:Raw):ℕ→ Rows
 | 0=>seeds q
 | n+1=>step q (layer q n)
def accepts (q:Raw) (n:ℕ):Bool:=
 decide (normalize q.1 q.2.2.2.2∈ layer q n)
private theorem zz8a {d:ℕ} (v:Fin d→ ℤ):
  normalize d (List.ofFn v)=List.ofFn v:=by
 unfold normalize
 rw [← ofFn_vecOfList,vecOfList_ofFn]
private theorem add_spec (d:ℕ) (a b:VecCode):
  addCode d a b=List.ofFn (vecOfList d a+ vecOfList d b):=by
 unfold addCode
 rw [← List.map_coe_finRange_eq_range,List.map_map,List.ofFn_eq_map]
 rfl
private theorem nonneg_code {d:ℕ} (v:Fin d→ ℤ):
  nonneg (List.ofFn v)=true↔0≤ v:=by
 simp only [nonneg,List.all_eq_true,decide_eq_true_eq,List.mem_ofFn]
 constructor
 ·intro h i
  exact h (v i) ⟨i,rfl⟩
 ·rintro h _ ⟨i,rfl⟩
  exact h i
private theorem mem_initial {p:Input} {w:VecCode}:
    w∈ layer (pack p) 0 ↔
      (∃ v∈ p.2.1.1,List.ofFn v=w)∧ nonneg w=true:=by
  simp only [layer,seeds,pack,List.map_map,Function.comp_def,zz8a,
    List.mem_filter,List.mem_map]
private theorem mem_next {p:Input} {s:Rows} {w:VecCode}:
    w∈ step (pack p) s↔ w∈ s ∨
      (((∃ a∈ s,∃ r∈ p.2.1.unaryRules,List.ofFn (vecOfList p.1 a+ r)=w) ∨
        (∃ a∈ s,∃ b∈ s,∃ r∈ p.2.1.binaryRules,
          List.ofFn (vecOfList p.1 a+ vecOfList p.1 b+ r)=w))∧ nonneg w=true):=by
  simp only [step,extendRows,pack,List.map_map,Function.comp_def,id]
  simp only [List.mem_append,List.mem_filter,List.mem_flatMap,List.mem_map,
    add_spec,vecOfList_ofFn]
private theorem advance {q:Raw} {m n:ℕ} {w:VecCode}
  (hmn:m≤ n) (hw:w∈ layer q m):w∈ layer q n:=by
 induction hmn with
 | refl=>exact hw
 | step _ ih=>exact List.mem_append.mpr (Or.inl ih)
private theorem sound (p:Input) {n:ℕ} {w:VecCode}
    (h:w∈ layer (pack p) n):p.2.1.Reachable (vecOfList p.1 w):=by
  induction n generalizing w with
  | zero =>
    obtain ⟨⟨v,hv,rfl⟩,hc⟩:=(mem_initial (p:=p)).mp h
    rw [vecOfList_ofFn]
    exact .base hv ((nonneg_code _).mp hc)
  | succ n ih =>
    rcases (mem_next (p:=p)).mp h with old | ⟨newMem,hc⟩
    · exact ih old
    · rcases newMem with ⟨a,ha,r,hr,rfl⟩ | ⟨a,ha,b,hb,r,hr,rfl⟩
      · rw [vecOfList_ofFn]
        exact .unary (ih ha) hr ((nonneg_code _).mp hc) rfl
      · rw [vecOfList_ofFn]
        exact .binary (ih ha) (ih hb) hr ((nonneg_code _).mp hc) rfl
private theorem complete (p:Input) {v:Fin p.1→ ℤ} (h:p.2.1.Reachable v):
    ∃ n,List.ofFn v∈ layer (pack p) n:=by
  induction h with
  | @base v hv hc =>
    exact ⟨0,(mem_initial (p:=p)).mpr ⟨⟨v,hv,rfl⟩,(nonneg_code v).mpr hc⟩⟩
  | @unary v r w _ hr hc hw ih =>
    obtain ⟨n,hn⟩:=ih
    refine ⟨n+1,(mem_next (p:=p)).mpr (.inr
      ⟨.inl ⟨_,hn,r,hr,?_⟩,(nonneg_code w).mpr hc⟩)⟩
    simp only [vecOfList_ofFn,hw]
  | @binary u v r w _ _ hr hc hw ihu ihv =>
    obtain ⟨m,hm⟩:=ihu
    obtain ⟨n,hn⟩:=ihv
    refine ⟨max m n+1,(mem_next (p:=p)).mpr (.inr
      ⟨.inr ⟨_,advance (le_max_left m n) hm,_,advance (le_max_right m n) hn,
        r,hr,?_⟩,(nonneg_code w).mpr hc⟩)⟩
    simp only [vecOfList_ofFn,hw]
private theorem accepts_spec (p:Input):
  (∃ n,accepts (pack p) n=true)↔ Reach p:=by
 have test (n:ℕ):accepts (pack p) n=true↔ List.ofFn p.2.2∈ layer (pack p) n:=by
  change decide (normalize p.1 (List.ofFn p.2.2)∈ layer (pack p) n)=true↔ _
  rw [zz8a,decide_eq_true_eq]
 simp only [test]
 refine ⟨?_,complete p⟩
 rintro ⟨n,hn⟩
 simpa only [Reach,vecOfList_ofFn] using sound p hn
open Primrec
private theorem pr_pack:Primrec pack:=by
 apply Primrec.encode_iff.mp
 exact (Primrec.encode:Primrec (Encodable.encode:Input→ ℕ))
private theorem code_nat (n:ℕ):Encodable.encode (Int.ofNat n)=2* n:=rfl
private theorem code_neg (n:ℕ):Encodable.encode (Int.negSucc n)=2* n+1:=rfl
private theorem pr_sign:PrimrecPred (fun z:ℤ=>0≤ z):=by
 have he:PrimrecPred (fun z:ℤ=>Encodable.encode z % 2=0):=
  Primrec.eq.comp (nat_mod.comp Primrec.encode (const 2)) (const 0)
 refine he.of_eq fun z=>?_
 cases z <;> simp only [code_nat,code_neg] <;>
  simp only [Int.ofNat_eq_natCast,Int.negSucc_eq] <;> omega
private def balance (z:ℤ):ℕ× ℕ:=
 if 0≤ z then (Encodable.encode z,0) else (0,Encodable.encode z+1)
private theorem pr_balance:Primrec balance:=
 Primrec.ite pr_sign (Primrec.encode.pair (const 0))
  ((const 0).pair (Primrec.succ.comp Primrec.encode))
private theorem zzaf (z:ℤ):
  ((balance z).1:ℤ) - (balance z).2=2* z:=by
 cases z <;> simp only [balance,code_nat,code_neg] <;> split_ifs <;>
  simp only [Int.ofNat_eq_natCast,Int.negSucc_eq] at* <;> push_cast <;> omega
private theorem zz9v (z:ℤ) (p n:ℕ) (h:(p:ℤ) - n=2* z):
  p - n+(n - p - 1)=Encodable.encode z:=by
 cases z <;> simp only [code_nat,code_neg] <;>
  simp only [Int.ofNat_eq_natCast,Int.negSucc_eq] at h <;> omega
private theorem pr_int_add:Primrec₂ (fun a b:ℤ=>a+ b):=by
 have combine:Primrec₂ (fun p n:ℕ=>p - n+(n - p - 1)):=
  (nat_add.comp (nat_sub.comp fst snd) (nat_sub.comp (nat_sub.comp snd fst) (const 1))).to₂
 have total {f:ℤ→ ℕ} (hf:Primrec f):Primrec₂ (fun a b=>f a+ f b):=
  nat_add.comp₂ (hf.comp₂ .left) (hf.comp₂ .right)
 apply Primrec₂.encode_iff.mp
 refine (combine.comp₂ (total (fst.comp pr_balance)) (total (snd.comp pr_balance))).of_eq ?_
 intro a b
 apply zz9v
 simp only [Nat.cast_add]
 have ha:=zzaf a
 have hb:=zzaf b
 omega
private theorem pr_filter:Primrec (List.filter nonneg):=by
 have h:PrimrecPred (fun v:VecCode=>nonneg v=true):=
  pr_sign.forall_mem_list.of_eq fun v=>by simp [nonneg,List.all_eq_true]
 simpa using Primrec.listFilter h
private theorem pr_normalize:Primrec₂ normalize:=
 primrec_ofFn_vecOfList.of_eq fun d v=>ofFn_vecOfList d v
private theorem pr_addCode {α:Type*} [Primcodable α] {d:α→ ℕ} {u v:α→ VecCode}
  (hd:Primrec d) (hu:Primrec u) (hv:Primrec v):
  Primrec (fun a=>addCode (d a) (u a) (v a)):=
 list_map (list_range.comp hd) (pr_int_add.comp₂
  ((list_getD (0:ℤ)).comp₂ (hu.comp₂ .left) .right)
  ((list_getD (0:ℤ)).comp₂ (hv.comp₂ .left) .right))
private theorem pr_extend {α:Type*} [Primcodable α] {d:α→ ℕ} {s rules:α→ Rows}
  {f:α→ VecCode→ VecCode} (hd:Primrec d) (hs:Primrec s) (hr:Primrec rules)
  (hf:Primrec₂ f):Primrec (fun a=>extendRows (d a) (s a) (rules a) (f a)):=by
 unfold extendRows
 refine list_flatMap hs ?_
 exact (list_map (hr.comp fst) (pr_addCode (hd.comp (fst.comp fst))
  (hf.comp (fst.comp fst) (snd.comp fst)) snd).to₂).to₂
private theorem pr_seeds:Primrec seeds:=
 pr_filter.comp (list_map (fst.comp snd) (pr_normalize.comp₂ (fst.comp₂ .left) .right))
private theorem pr_step:Primrec₂ step:=by
 have dim:Primrec (fun x:Raw× Rows=>x.1.1):=fst.comp fst
 have ur:Primrec (fun q:Raw=>q.2.2.1):=fst.comp (snd.comp snd)
 have br:Primrec (fun q:Raw=>q.2.2.2.1):=fst.comp (snd.comp (snd.comp snd))
 change Primrec (fun x:Raw× Rows=>step x.1 x.2)
 unfold step
 refine list_append.comp snd (pr_filter.comp (list_append.comp ?_ ?_))
 ·exact pr_extend dim snd (ur.comp fst) Primrec₂.right
 ·refine list_flatMap snd ?_
  exact (pr_extend (dim.comp fst) (snd.comp fst) (br.comp (fst.comp fst))
   (pr_addCode (dim.comp (fst.comp fst)) (snd.comp fst) snd).to₂).to₂
private theorem pr_layer:Primrec₂ layer:=by
 have hs:Primrec₂ (fun q:Raw=>fun x:ℕ× Rows=>step q x.2):=
  pr_step.comp₂ .left (snd.comp₂ .right)
 refine (nat_rec pr_seeds hs).of_eq fun q n=>?_
 induction n with
 | zero=>rfl
 | succ n ih=>exact congrArg (step q) ih
private theorem pr_accepts:Primrec₂ accepts:=by
 have target:Primrec (fun q:Raw=>normalize q.1 q.2.2.2.2):=
  pr_normalize.comp fst (snd.comp (snd.comp (snd.comp snd)))
 have mem:PrimrecRel (fun (l:Rows) (v:VecCode)=>v∈ l):=
  (Primrec.eq (α:=VecCode)).exists_mem_list.of_eq fun l v=>by simp
 change Primrec (fun x:Raw× ℕ=>decide (normalize x.1.1 x.1.2.2.2.2∈ layer x.1 x.2))
 exact (mem.comp pr_layer (target.comp fst)).decide
end REConstruction
open REConstruction in
theorem reach_re:REPred Reach:=by
  have hf:Computable₂ (fun p n=>accepts (pack p) n):=
    (pr_accepts.comp₂ (pr_pack.comp₂ .left) .right).to_comp
  refine (Partrec.dom_re (Partrec.rfind hf.partrec₂)).of_eq fun p=>?_
  rw [← accepts_spec p,Nat.rfind_dom]
  exact exists_congr fun _ =>
    ⟨fun h=>(Part.mem_some_iff.mp h.1).symm,
     fun h=>⟨Part.mem_some_iff.mpr h.symm,fun {_} _=>trivial⟩⟩
end BvasReach
end
section
namespace BvasReach
open BranchingVAS
structure Separators where
 check:Input→ ℕ→ Bool
 computable:Computable₂ check
 sound:∀ p c,check p c=true→¬ Reach p
 complete:∀ p,¬ Reach p→ ∃ c,check p c=true
theorem zz93 {q:Input→ Prop} (f:Input→ ℕ→ Bool) (hf:Computable₂ f)
  (h:∀ a,q a↔ ∃ c,f a c=true):REPred q:=by
 have hpr:=Partrec.rfind hf.partrec₂
 refine (Partrec.dom_re hpr).of_eq fun a=>?_
 rw [h a]
 constructor
 ·intro hd
  have hs:=Nat.rfind_spec (Part.get_mem hd)
  exact ⟨_,(Part.mem_some_iff.1 hs).symm⟩
 ·rintro ⟨c,hc⟩
  obtain ⟨n,hn, -⟩:=Nat.rfind_min' (p:=f a) hc
  exact Part.dom_iff_mem.2 ⟨n,hn⟩
theorem not_reach_re (S:Separators):REPred fun p=>¬ Reach p:=
 zz93 S.check S.computable fun p =>
  ⟨S.complete p,fun ⟨c,hc⟩=>S.sound p c hc⟩
theorem reach_computable (S:Separators):ComputablePred Reach:=
 ComputablePred.computable_iff_re_compl_re'.2 ⟨reach_re,not_reach_re S⟩
theorem zz55 (S:Separators):
  ComputablePred fun p:Σ d:ℕ,Bvas d×(Fin d→ ℤ)=>p.2.1.Reachable p.2.2:=
 reach_computable S
end BvasReach
end
section
namespace BvasReach
open BranchingVAS
variable {d:ℕ}
def toZ (v:Fin d→ ℕ):Fin d→ ℤ:=fun i=>(v i:ℤ)
def toN (v:Fin d→ ℤ):Fin d→ ℕ:=fun i=>(v i).toNat
theorem toZ_toN {v:Fin d→ ℤ} (hv:0≤ v):toZ (toN v)=v:=by
 funext i
 exact Int.toNat_of_nonneg (hv i)
def IsInductive (b:Bvas d) (I:Set (Fin d→ ℕ)):Prop:=
 (∀ a∈ b.1,∀ w,toZ w=a→ w∈ I) ∧
 (∀ v∈ I,∀ r∈ b.unaryRules,∀ w,toZ w=toZ v+ r→ w∈ I) ∧
 (∀ v₁∈ I,∀ v₂∈ I,∀ r∈ b.binaryRules,∀ w,toZ w=toZ v₁+ toZ v₂+ r→ w∈ I)
theorem mem_of_reachable {b:Bvas d} {I:Set (Fin d→ ℕ)} (hI:IsInductive b I)
    {t:Fin d→ ℤ} (ht:b.Reachable t):∃ w∈ I,toZ w=t:=by
  induction ht with
  | base hmem hcfg =>
    exact ⟨_,hI.1 _ hmem _ (toZ_toN hcfg),toZ_toN hcfg⟩
  | unary _ hr hcfg hw ih =>
    obtain ⟨u,hu,rfl⟩:=ih
    subst hw
    exact ⟨_,hI.2.1 u hu _ hr _ (toZ_toN hcfg),toZ_toN hcfg⟩
  | binary _ _ hr hcfg hw ih₁ ih₂ =>
    obtain ⟨u₁,hu₁,rfl⟩:=ih₁
    obtain ⟨u₂,hu₂,rfl⟩:=ih₂
    subst hw
    exact ⟨_,hI.2.2 u₁ hu₁ u₂ hu₂ _ hr _ (toZ_toN hcfg),toZ_toN hcfg⟩
def Theorem33:Prop:=
  ∀ (d:ℕ) (b:Bvas d) (t:Fin d→ ℤ),¬ b.Reachable t →
    ∃ I:Set (Fin d→ ℕ),IsSemilinearSet I∧ IsInductive b I∧ ∀ w∈ I,toZ w≠ t
structure Checker where
 Code:Type
 [prim:Primcodable Code]
 denote:(d:ℕ)→ Code→ Set (Fin d→ ℕ)
 represent:∀ (d:ℕ) (I:Set (Fin d→ ℕ)),IsSemilinearSet I→ ∃ c,denote d c=I
 check:Input→ Code→ Bool
 computable : @Computable₂ Input Code Bool _ prim _ check
 spec:∀ p c,check p c=true ↔
  IsInductive p.2.1 (denote p.1 c)∧ ∀ w∈ denote p.1 c,toZ w≠ p.2.2
noncomputable def separators_of_checker (C:Checker) (h:Theorem33):Separators:=by
  letI:=C.prim
  exact
  { check:=fun p n=>(Encodable.decode (α:=C.Code) n).elim false (C.check p)
    computable:=by
      have hd:Computable₂ fun (_:Input) (n:ℕ)=>Encodable.decode (α:=C.Code) n:=
        Computable.decode.comp₂ Primrec₂.right.to_comp
      refine Computable.of_eq (Computable.option_casesOn hd (Computable.const false)
        (C.computable.comp₂ (Computable.fst.comp₂ Primrec₂.left.to_comp)
          Primrec₂.right.to_comp)) fun x=>?_
      dsimp only
      cases Encodable.decode (α:=C.Code) x.2 <;> rfl
    sound:=by
      intro p n hn hreach
      cases hdec:Encodable.decode (α:=C.Code) n with
      | none=>simp [hdec] at hn
      | some c =>
        rw [hdec] at hn
        obtain ⟨hI,hex⟩:=(C.spec p c).1 hn
        obtain ⟨w,hw,hwt⟩:=mem_of_reachable hI hreach
        exact hex w hw hwt
    complete:=by
      intro p hp
      obtain ⟨I,hsl,hI,hex⟩:=h p.1 p.2.1 p.2.2 hp
      obtain ⟨c,rfl⟩:=C.represent p.1 I hsl
      refine ⟨Encodable.encode c,?_⟩
      rw [Encodable.encodek]
      exact (C.spec p c).2 ⟨hI,hex⟩ }
theorem zz2c (C:Checker) (h:Theorem33):
  ComputablePred fun p:Σ d:ℕ,Bvas d×(Fin d→ ℤ)=>p.2.1.Reachable p.2.2:=
 zz55 (separators_of_checker C h)
end BvasReach
end
section
namespace BvasReach
open BranchingVAS
open scoped Pointwise BigOperators
namespace SemilinearCode
abbrev LinearCode:=List ℕ× List (List ℕ)
abbrev Code:=List LinearCode
def vecOfListN (d:ℕ) (l:List ℕ):Fin d→ ℕ:=
 fun i=>l.getD i 0
theorem vecOfListN_nil (d:ℕ):vecOfListN d []=0:=by
 funext i
 simp [vecOfListN]
theorem zz0v {d:ℕ} (v:Fin d→ ℕ):
  vecOfListN d (List.ofFn v)=v:=by
 funext i
 simp [vecOfListN,List.getD_eq_getElem?_getD]
def periods (d:ℕ) (ps:List (List ℕ)):Finset (Fin d→ ℕ):=
 (ps.map (vecOfListN d)).toFinset
def linearDenote (d:ℕ) (l:LinearCode):Set (Fin d→ ℕ):=
 vecOfListN d l.1 +ᵥ
  (AddSubmonoid.closure (periods d l.2:Set (Fin d→ ℕ)):
   Set (Fin d→ ℕ))
def denote (d:ℕ) (c:Code):Set (Fin d→ ℕ):=
 {w | ∃ l∈ c,w∈ linearDenote d l}
theorem periods_ofFinset {d:ℕ} (t:Finset (Fin d→ ℕ)):
  periods d (t.toList.map List.ofFn)=t:=by
 classical
 ext v
 simp only [periods,List.mem_toFinset,List.mem_map,Finset.mem_toList]
 constructor
 ·rintro ⟨p,⟨u,hu,rfl⟩,hp⟩
  rw [zz0v] at hp
  exact hp ▸ hu
 ·intro hv
  exact ⟨List.ofFn v,⟨v,hv,rfl⟩,zz0v v⟩
theorem represent_linear (d:ℕ) (I:Set (Fin d→ ℕ))
  (hI:IsLinearSet I):
  ∃ l:LinearCode,linearDenote d l=I:=by
 classical
 obtain ⟨a,t,ht⟩:=isLinearSet_iff.mp hI
 refine ⟨(List.ofFn a,t.toList.map List.ofFn),?_⟩
 change vecOfListN d (List.ofFn a) +ᵥ
  (AddSubmonoid.closure
   (periods d (t.toList.map List.ofFn):Set (Fin d→ ℕ)):
    Set (Fin d→ ℕ))=I
 rw [zz0v,periods_ofFinset]
 exact ht.symm
theorem represent (d:ℕ) (I:Set (Fin d→ ℕ))
    (hI:IsSemilinearSet I):
    ∃ c:Code,denote d c=I:=by
  classical
  rcases hI with ⟨S,hS,hlinear,rfl⟩
  have hex:
      ∀ s:Set (Fin d→ ℕ),
        ∃ l:LinearCode,s∈ S→ linearDenote d l=s:=by
    intro s
    by_cases hs:s∈ S
    · obtain ⟨l,hl⟩:=represent_linear d s (hlinear s hs)
      exact ⟨l,fun _=>hl⟩
    · exact ⟨([],[]),fun h=>False.elim (hs h)⟩
  choose f hf using hex
  refine ⟨hS.toFinset.toList.map f,?_⟩
  ext w
  simp only [denote,Set.mem_setOf_eq,List.mem_map,Finset.mem_toList,
    Set.Finite.mem_toFinset,Set.mem_sUnion]
  constructor
  · rintro ⟨l,⟨s,hs,rfl⟩,hw⟩
    rw [hf s hs] at hw
    exact ⟨s,hs,hw⟩
  · rintro ⟨s,hs,hw⟩
    refine ⟨f s,⟨s,hs,rfl⟩,?_⟩
    rw [hf s hs]
    exact hw
theorem denote_nil (d:ℕ):denote d [] = ∅ := by
 ext w
 simp only [denote,Set.mem_setOf_eq,List.not_mem_nil,false_and,
  exists_false,Set.mem_empty_iff_false]
def zeroCode:Code:=[([],[])]
theorem denote_zeroCode (d:ℕ):
  denote d zeroCode=({0}:Set (Fin d→ ℕ)):=by
 ext w
 simp [denote,zeroCode,linearDenote,periods,vecOfListN_nil]
end SemilinearCode
open SemilinearCode
structure SemilinearOps where
  inclShift:ℕ→ List ℤ→ Code→ Code→ Bool
  inclShift_computable:
    Computable fun q:ℕ× List ℤ× Code× Code=>inclShift q.1 q.2.1 q.2.2.1 q.2.2.2
  inclShift_spec:
    ∀ d r a b,inclShift d r a b=true ↔
      ∀ v∈ denote d a,∀ w,toZ w=toZ v+ vecOfList d r→ w∈ denote d b
  sum:ℕ→ Code→ Code→ Code
  sum_computable:
    Computable fun q:ℕ× Code× Code=>sum q.1 q.2.1 q.2.2
  sum_spec:
    ∀ d a b,
      denote d (sum d a b) =
        {w | ∃ u∈ denote d a,∃ v∈ denote d b,u+ v=w}
namespace CheckerConstruction
variable (O:SemilinearOps)
theorem toZ_zero (d:ℕ):toZ (0:Fin d→ ℕ)=0:=by
 rfl
theorem toZ_add {d:ℕ} (u v:Fin d→ ℕ):
  toZ (u+ v)=toZ u+ toZ v:=by
 funext i
 simp only [toZ,Pi.add_apply,Nat.cast_add]
theorem toZ_injective (d:ℕ):
  Function.Injective (@toZ d):=by
 intro u v h
 funext i
 have hi:(u i:ℤ)=(v i:ℤ):=congrFun h i
 exact_mod_cast hi
theorem zz23 {α:Type} [Primcodable α]
  {d:α→ ℕ} {r:α→ List ℤ} {a b:α→ Code}
  (hd:Computable d) (hr:Computable r) (ha:Computable a) (hb:Computable b):
  Computable fun x=>O.inclShift (d x) (r x) (a x) (b x):=
 O.inclShift_computable.comp (hd.pair (hr.pair (ha.pair hb)))
theorem sum_comp {α:Type} [Primcodable α]
  {d:α→ ℕ} {a b:α→ Code}
  (hd:Computable d) (ha:Computable a) (hb:Computable b):
  Computable fun x=>O.sum (d x) (a x) (b x):=
 O.sum_computable.comp (hd.pair (ha.pair hb))
theorem zz2l (d:ℕ) (r:List ℤ) (b:Code):
  O.inclShift d r zeroCode b=true↔ ∀ w,toZ w=vecOfList d r→ w∈ denote d b:=by
 rw [O.inclShift_spec,denote_zeroCode]
 constructor
 ·intro h w hw
  exact h 0 rfl w (by rw [toZ_zero,zero_add]; exact hw)
 ·intro h v hv w hw
  rw [Set.mem_singleton_iff] at hv
  subst hv
  exact h w (by rw [hw,toZ_zero,zero_add])
def axiomTest (q:ℕ× Code) (r:List ℤ):Bool:=
 O.inclShift q.1 r zeroCode q.2
def unaryTest (q:ℕ× Code) (r:List ℤ):Bool:=
 O.inclShift q.1 r q.2 q.2
def binaryTest (q:ℕ× Code) (r:List ℤ):Bool:=
 O.inclShift q.1 r (O.sum q.1 q.2 q.2) q.2
def targetTest (q:ℕ× Code) (r:List ℤ):Bool:=
 O.inclShift q.1 r zeroCode [] || !(O.inclShift q.1 r zeroCode q.2)
theorem zz87:Computable₂ (axiomTest O):=by
 change Computable fun x:(ℕ× Code)× List ℤ=>O.inclShift x.1.1 x.2 zeroCode x.1.2
 exact zz23 O (Computable.fst.comp Computable.fst) Computable.snd
  (Computable.const zeroCode) (Computable.snd.comp Computable.fst)
theorem zz86:Computable₂ (unaryTest O):=by
 change Computable fun x:(ℕ× Code)× List ℤ=>O.inclShift x.1.1 x.2 x.1.2 x.1.2
 exact zz23 O (Computable.fst.comp Computable.fst) Computable.snd
  (Computable.snd.comp Computable.fst) (Computable.snd.comp Computable.fst)
theorem zz7a:Computable₂ (binaryTest O):=by
 change Computable fun x:(ℕ× Code)× List ℤ =>
  O.inclShift x.1.1 x.2 (O.sum x.1.1 x.1.2 x.1.2) x.1.2
 exact zz23 O (Computable.fst.comp Computable.fst) Computable.snd
  (sum_comp O (Computable.fst.comp Computable.fst)
   (Computable.snd.comp Computable.fst) (Computable.snd.comp Computable.fst))
  (Computable.snd.comp Computable.fst)
theorem zz79:Computable₂ (targetTest O):=by
 have hd:Computable fun x:(ℕ× Code)× List ℤ=>x.1.1:=
  Computable.fst.comp Computable.fst
 have hc:Computable fun x:(ℕ× Code)× List ℤ=>x.1.2:=
  Computable.snd.comp Computable.fst
 exact Primrec.or.to_comp.comp
  (zz23 O hd Computable.snd (Computable.const zeroCode) (Computable.const []))
  (Primrec.not.to_comp.comp
   (zz23 O hd Computable.snd (Computable.const zeroCode) hc))
theorem axiomTest_true (d:ℕ) (c:Code) (r:List ℤ):
  axiomTest O (d,c) r=true ↔
   ∀ w,toZ w=vecOfList d r→ w∈ denote d c:=
 zz2l O d r c
theorem unaryTest_true (d:ℕ) (c:Code) (r:List ℤ):
    unaryTest O (d,c) r=true ↔
      ∀ v∈ denote d c,∀ w,
        toZ w=toZ v+ vecOfList d r→ w∈ denote d c:=
  O.inclShift_spec d r c c
theorem binaryTest_true (d:ℕ) (c:Code) (r:List ℤ):
    binaryTest O (d,c) r=true ↔
      ∀ u∈ denote d c,∀ v∈ denote d c,∀ w,
        toZ w=toZ u+ toZ v+ vecOfList d r→ w∈ denote d c:=by
  rw [binaryTest,O.inclShift_spec,O.sum_spec]
  constructor
  · intro h u hu v hv w hw
    exact h (u+ v) ⟨u,hu,v,hv,rfl⟩ w (by rw [toZ_add]; exact hw)
  · rintro h _ ⟨u,hu,v,hv,rfl⟩ w hw
    rw [toZ_add] at hw
    exact h u hu v hv w hw
theorem targetTest_true (d:ℕ) (c:Code) (r:List ℤ):
  targetTest O (d,c) r=true ↔
   ∀ w∈ denote d c,toZ w≠ vecOfList d r:=by
 rw [targetTest,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
  zz2l,zz2l,denote_nil]
 constructor
 ·rintro (hempty | hnot) w hw heq
  ·exact (hempty w heq).elim
  ·apply hnot
   intro u hu
   rw [toZ_injective d (hu.trans heq.symm)]
   exact hw
 ·intro h
  by_cases hex:∃ w,toZ w=vecOfList d r
  ·obtain ⟨w,hw⟩:=hex
   refine Or.inr fun hall=>h w (hall w hw) hw
  ·exact Or.inl fun w hw=>(hex ⟨w,hw⟩).elim
def allBelow (f:ℕ→ Bool) (n:ℕ):Bool:=
 Nat.rec (motive:=fun _=>Bool) true (fun k acc=>acc && f k) n
theorem allBelow_true (f:ℕ→ Bool) (n:ℕ):
    allBelow f n=true↔ ∀ k< n,f k=true:=by
  induction n with
  | zero =>
    simp [allBelow]
  | succ n ih =>
    show (allBelow f n && f n)=true↔ ∀ k< n+1,f k=true
    rw [Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,hn⟩ k hk
      by_cases hkn:k< n
      · exact h k hkn
      · have heq:k=n:=by omega
        simpa only [heq] using hn
    · intro h
      exact ⟨fun k hk=>h k (by omega),h n (by omega)⟩
theorem zz8w {α:Type} [Primcodable α]
  {n:α→ ℕ} {f:α→ ℕ→ Bool}
  (hn:Computable n) (hf:Computable₂ f):
  Computable fun a=>allBelow (f a) (n a):=by
 exact Computable.nat_rec hn (Computable.const true)
  ((Primrec.and.to_comp.comp
   (Computable.snd.comp Computable.snd)
   (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂)
def allOnList (f:List ℤ→ Bool) (l:List (List ℤ)):Bool:=
 allBelow (fun i=>f (l.getD i [])) l.length
theorem allOnList_true (f:List ℤ→ Bool) (l:List (List ℤ)):
  allOnList f l=true↔ ∀ r∈ l,f r=true:=by
 rw [allOnList,allBelow_true]
 have hget (i:ℕ) (hi:i< l.length):
   l.getD i []=l[i]:=by
  simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hi]
 constructor
 ·intro h r hr
  rcases List.mem_iff_getElem.mp hr with ⟨i,hi,heq⟩
  have hfi:=h i hi
  rw [hget i hi,heq] at hfi
  exact hfi
 ·intro h i hi
  rw [hget i hi]
  exact h _ (List.mem_iff_getElem.mpr ⟨i,hi,rfl⟩)
theorem zz1w {α:Type} [Primcodable α]
  {l:α→ List (List ℤ)} {f:α→ List ℤ→ Bool}
  (hl:Computable l) (hf:Computable₂ f):
  Computable fun a=>allOnList (f a) (l a):=by
 change Computable fun a =>
  allBelow (fun i=>f a ((l a).getD i [])) (l a).length
 exact zz8w (Computable.list_length.comp hl)
  (hf.comp Computable.fst
   ((Primrec.list_getD ([]:List ℤ)).to_comp.comp
    (hl.comp Computable.fst) Computable.snd))
abbrev RawInput:=
 ℕ× List (List ℤ)× List (List ℤ)× List (List ℤ)× List ℤ
def serialize (p:Input):RawInput:=
 (p.1,p.2.1.1.map List.ofFn,
  p.2.1.unaryRules.map List.ofFn,
  p.2.1.binaryRules.map List.ofFn,List.ofFn p.2.2)
theorem computable_serialize:Computable serialize:=by
 apply Computable.encode_iff.mp
 change Computable (fun p:Input=>Encodable.encode p)
 exact Computable.encode
def rawCheck (p:RawInput) (c:Code):Bool:=
 allOnList (axiomTest O (p.1,c)) p.2.1 &&
  (allOnList (unaryTest O (p.1,c)) p.2.2.1 &&
   (allOnList (binaryTest O (p.1,c)) p.2.2.2.1 &&
    targetTest O (p.1,c) p.2.2.2.2))
theorem zz8v:Computable₂ (rawCheck O):=by
 have hd:Computable fun x:RawInput× Code=>x.1.1:=
  Computable.fst.comp Computable.fst
 have hc:Computable fun x:RawInput× Code=>x.2:=
  Computable.snd
 have hctx:Computable fun x:RawInput× Code=>(x.1.1,x.2):=
  hd.pair hc
 have hrest:Computable fun x:RawInput× Code=>x.1.2:=
  Computable.snd.comp Computable.fst
 have ha:Computable fun x:RawInput× Code=>x.1.2.1:=
  Computable.fst.comp hrest
 have hrest₂:Computable fun x:RawInput× Code=>x.1.2.2:=
  Computable.snd.comp hrest
 have hu:Computable fun x:RawInput× Code=>x.1.2.2.1:=
  Computable.fst.comp hrest₂
 have hrest₃:Computable fun x:RawInput× Code=>x.1.2.2.2:=
  Computable.snd.comp hrest₂
 have hb:Computable fun x:RawInput× Code=>x.1.2.2.2.1:=
  Computable.fst.comp hrest₃
 have ht:Computable fun x:RawInput× Code=>x.1.2.2.2.2:=
  Computable.snd.comp hrest₃
 have hA:Computable fun x:RawInput× Code =>
   allOnList (axiomTest O (x.1.1,x.2)) x.1.2.1:=
  zz1w ha
   ((zz87 O).comp
    (hctx.comp Computable.fst) Computable.snd)
 have hU:Computable fun x:RawInput× Code =>
   allOnList (unaryTest O (x.1.1,x.2)) x.1.2.2.1:=
  zz1w hu
   ((zz86 O).comp
    (hctx.comp Computable.fst) Computable.snd)
 have hB:Computable fun x:RawInput× Code =>
   allOnList (binaryTest O (x.1.1,x.2)) x.1.2.2.2.1:=
  zz1w hb
   ((zz7a O).comp
    (hctx.comp Computable.fst) Computable.snd)
 exact Primrec.and.to_comp.comp hA
  (Primrec.and.to_comp.comp hU
   (Primrec.and.to_comp.comp hB
    ((zz79 O).comp hctx ht)))
def check (p:Input) (c:Code):Bool:=
 rawCheck O (serialize p) c
theorem computable_check:Computable₂ (check O):=
 (zz8v O).comp₂
  (computable_serialize.comp₂ Primrec₂.left.to_comp)
  Primrec₂.right.to_comp
theorem check_spec (p:Input) (c:Code):
  check O p c=true ↔
   IsInductive p.2.1 (denote p.1 c) ∧
    ∀ w∈ denote p.1 c,toZ w≠ p.2.2:=by
 change rawCheck O (serialize p) c=true↔ _
 simp only [rawCheck,serialize,Bool.and_eq_true,allOnList_true,
  List.forall_mem_map,axiomTest_true,unaryTest_true,binaryTest_true,
  targetTest_true,vecOfList_ofFn]
 constructor
 ·rintro ⟨ha,hu,hb,ht⟩
  refine ⟨⟨ha,?_,?_⟩,ht⟩
  ·intro v hv r hr w hw
   exact hu r hr v hv w hw
  ·intro u hu' v hv r hr w hw
   exact hb r hr u hu' v hv w hw
 ·rintro ⟨⟨ha,hu,hb⟩,ht⟩
  refine ⟨ha,?_,?_,ht⟩
  ·intro r hr v hv w hw
   exact hu v hv r hr w hw
  ·intro r hr u hu' v hv w hw
   exact hb u hu' v hv r hr w hw
end CheckerConstruction
def checkerOfOps (O:SemilinearOps):Checker where
 Code:=SemilinearCode.Code
 prim:=inferInstance
 denote:=SemilinearCode.denote
 represent:=SemilinearCode.represent
 check:=CheckerConstruction.check O
 computable:=CheckerConstruction.computable_check O
 spec:=CheckerConstruction.check_spec O
open BranchingVAS in
theorem zz3l (O:SemilinearOps) (h:Theorem33):
  ComputablePred fun p:Σ d:ℕ,Bvas d×(Fin d→ ℤ)=>p.2.1.Reachable p.2.2:=
 zz2c (checkerOfOps O) h
end BvasReach
end
section
namespace BvasReach
open scoped Pointwise
namespace SemilinearCode
def baseAdd (d:ℕ) (a b:List ℕ):List ℕ:=
 (List.range d).map fun i=>a.getD i 0+ b.getD i 0
theorem zz8y (d:ℕ) (a b:List ℕ):
  vecOfListN d (baseAdd d a b)=vecOfListN d a+ vecOfListN d b:=by
 funext i
 simp [vecOfListN,baseAdd,List.getD_eq_getElem?_getD,i.isLt]
def linSum (d:ℕ) (l₁ l₂:LinearCode):LinearCode:=
 (baseAdd d l₁.1 l₂.1,l₁.2 ++ l₂.2)
theorem periods_append (d:ℕ) (p q:List (List ℕ)):
  periods d (p ++ q)=periods d p∪ periods d q:=by
 simp only [periods,List.map_append,List.toFinset_append]
theorem mem_linearDenote' (d:ℕ) (l:LinearCode) (w:Fin d→ ℕ):
    w∈ linearDenote d l ↔
      ∃ p∈ AddSubmonoid.closure (periods d l.2:Set (Fin d→ ℕ)),vecOfListN d l.1+ p=w:=by
  simp only [linearDenote,Set.mem_vadd_set,vadd_eq_add,SetLike.mem_coe]
theorem zz2g (d:ℕ) (l₁ l₂:LinearCode) (w:Fin d→ ℕ):
    w∈ linearDenote d (linSum d l₁ l₂) ↔
      ∃ u∈ linearDenote d l₁,∃ v∈ linearDenote d l₂,u+ v=w:=by
  simp only [mem_linearDenote',linSum,zz8y,periods_append,Finset.coe_union,
    AddSubmonoid.closure_union,AddSubmonoid.mem_sup]
  constructor
  · rintro ⟨_,⟨p,hp,q,hq,rfl⟩,rfl⟩
    exact ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,add_add_add_comm _ _ _ _⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨p+ q,⟨p,hp,q,hq,rfl⟩,add_add_add_comm _ _ _ _⟩
def sumCode (d:ℕ) (c₁ c₂:Code):Code:=
 c₁.flatMap fun l₁=>c₂.map fun l₂=>linSum d l₁ l₂
theorem sumCode_spec (d:ℕ) (c₁ c₂:Code):
  denote d (sumCode d c₁ c₂)={w | ∃ u∈ denote d c₁,∃ v∈ denote d c₂,u+ v=w}:=by
 ext w
 constructor
 ·rintro ⟨l,hl,hw⟩
  obtain ⟨l₁,hl₁,hl'⟩:=List.mem_flatMap.1 hl
  obtain ⟨l₂,hl₂,rfl⟩:=List.mem_map.1 hl'
  obtain ⟨u,hu,v,hv,huv⟩:=(zz2g d l₁ l₂ w).1 hw
  exact ⟨u,⟨l₁,hl₁,hu⟩,v,⟨l₂,hl₂,hv⟩,huv⟩
 ·rintro ⟨u,⟨l₁,hl₁,hu⟩,v,⟨l₂,hl₂,hv⟩,huv⟩
  exact ⟨linSum d l₁ l₂,List.mem_flatMap.2 ⟨l₁,hl₁,List.mem_map.2 ⟨l₂,hl₂,rfl⟩⟩,
   (zz2g d l₁ l₂ w).2 ⟨u,hu,v,hv,huv⟩⟩
theorem primrec_baseAdd:Primrec fun q:ℕ× List ℕ× List ℕ=>baseAdd q.1 q.2.1 q.2.2:=by
 have hg:Primrec₂ fun (q:ℕ× List ℕ× List ℕ) (i:ℕ)=>q.2.1.getD i 0+ q.2.2.getD i 0:=
  Primrec.nat_add.comp₂
   ((Primrec.list_getD 0).comp₂ ((Primrec.fst.comp Primrec.snd).comp₂ Primrec₂.left)
    Primrec₂.right)
   ((Primrec.list_getD 0).comp₂ ((Primrec.snd.comp Primrec.snd).comp₂ Primrec₂.left)
    Primrec₂.right)
 exact (Primrec.list_map (Primrec.list_range.comp Primrec.fst) hg).of_eq fun _=>rfl
theorem primrec_linSum:Primrec fun q:ℕ× LinearCode× LinearCode=>linSum q.1 q.2.1 q.2.2:=
 (Primrec.pair
  (primrec_baseAdd.comp (Primrec.pair Primrec.fst
   (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
  (Primrec.list_append.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
   (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).of_eq fun _=>rfl
theorem primrec_sumCode:Primrec fun q:ℕ× Code× Code=>sumCode q.1 q.2.1 q.2.2:=by
 have hinner:Primrec₂ fun (x:(ℕ× Code× Code)× LinearCode) (l₂:LinearCode) =>
   linSum x.1.1 x.2 l₂:=
  (primrec_linSum.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
   (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂
 have hg:Primrec₂ fun (q:ℕ× Code× Code) (l₁:LinearCode) =>
   q.2.2.map fun l₂=>linSum q.1 l₁ l₂:=
  (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) hinner).to₂
 exact (Primrec.list_flatMap (Primrec.fst.comp Primrec.snd) hg).of_eq fun _=>rfl
theorem zz9f:Computable fun q:ℕ× Code× Code=>sumCode q.1 q.2.1 q.2.2:=
 primrec_sumCode.to_comp
end SemilinearCode
end BvasReach
end
section
namespace BvasReach
open BranchingVAS SemilinearCode
structure InclShiftDecider where
 f:ℕ→ List ℤ→ Code→ Code→ Bool
 computable:Computable fun q:ℕ× List ℤ× Code× Code=>f q.1 q.2.1 q.2.2.1 q.2.2.2
 spec:∀ d r a b,f d r a b=true ↔
  ∀ v∈ denote d a,∀ w,toZ w=toZ v+ vecOfList d r→ w∈ denote d b
def opsOfDecider (D:InclShiftDecider):SemilinearOps where
 inclShift:=D.f
 inclShift_computable:=D.computable
 inclShift_spec:=D.spec
 sum:=sumCode
 sum_computable:=zz9f
 sum_spec:=sumCode_spec
theorem zz2b (D:InclShiftDecider) (h:Theorem33):
  ComputablePred fun p:Σ d:ℕ,Bvas d×(Fin d→ ℤ)=>p.2.1.Reachable p.2.2:=
 zz3l (opsOfDecider D) h
end BvasReach
end
section
namespace BvasReach
open scoped BigOperators Pointwise
namespace SemilinearCode
def periodAt (d:ℕ) (ps:List (List ℕ)) (j:Fin ps.length):Fin d→ ℕ:=
 vecOfListN d (ps.get j)
def evalLinear (d:ℕ) (l:LinearCode) (coef:Fin l.2.length→ ℕ):Fin d→ ℕ:=
 vecOfListN d l.1+ ∑ j:Fin l.2.length,coef j• periodAt d l.2 j
def vmax {d:ℕ} (x:Fin d→ ℕ):ℕ:=
 Finset.univ.sup x
theorem le_vmax {d:ℕ} (x:Fin d→ ℕ) (i:Fin d):x i≤ vmax x:=
 Finset.le_sup (f:=x) (Finset.mem_univ i)
theorem zz7v (d:ℕ) (ps:List (List ℕ)):
  (periods d ps:Set (Fin d→ ℕ))=Set.range (periodAt d ps):=by
 ext x
 simp only [periods,Finset.mem_coe,List.mem_toFinset,List.mem_map,Set.mem_range,periodAt]
 constructor
 ·rintro ⟨a,ha,rfl⟩
  obtain ⟨j,rfl⟩:=List.mem_iff_get.1 ha
  exact ⟨j,rfl⟩
 ·rintro ⟨j,rfl⟩
  exact ⟨_,List.mem_iff_get.2 ⟨j,rfl⟩,rfl⟩
theorem zz07 (d:ℕ) (l:LinearCode) (x:Fin d→ ℕ):
  x∈ linearDenote d l↔ ∃ coef:Fin l.2.length→ ℕ,evalLinear d l coef=x:=by
 simp only [linearDenote,zz7v,Set.mem_vadd_set,vadd_eq_add,SetLike.mem_coe,
  AddSubmonoid.mem_closure_range_iff_of_fintype,evalLinear]
 constructor
 ·rintro ⟨_,⟨coef,rfl⟩,rfl⟩
  exact ⟨coef,rfl⟩
 ·rintro ⟨coef,rfl⟩
  exact ⟨_,⟨coef,rfl⟩,rfl⟩
def dropZero (d:ℕ) (l:LinearCode) (coef:Fin l.2.length→ ℕ):Fin l.2.length→ ℕ:=
 fun j=>if periodAt d l.2 j=0 then 0 else coef j
theorem zz8r (d:ℕ) (l:LinearCode) (coef:Fin l.2.length→ ℕ):
  evalLinear d l (dropZero d l coef)=evalLinear d l coef:=by
 simp only [evalLinear,dropZero]
 congr 1
 refine Finset.sum_congr rfl fun j _=>?_
 split_ifs with h
 ·rw [h,smul_zero,smul_zero]
 ·rfl
theorem zz1a (d:ℕ) (l:LinearCode) (x:Fin d→ ℕ):
    x∈ linearDenote d l ↔
      ∃ coef:Fin l.2.length→ ℕ,evalLinear d l coef=x∧ ∀ j,coef j≤ vmax x:=by
  rw [zz07]
  constructor
  · rintro ⟨coef,hx⟩
    refine ⟨dropZero d l coef,(zz8r d l coef).trans hx,fun j=>?_⟩
    unfold dropZero
    split_ifs with h0
    · exact Nat.zero_le _
    · obtain ⟨i,hi⟩:∃ i,periodAt d l.2 j i≠0:=by
        by_contra hall
        push_neg at hall
        exact h0 (funext hall)
      have hsum:coef j* periodAt d l.2 j i ≤
          ∑ k:Fin l.2.length,coef k* periodAt d l.2 k i:=
        Finset.single_le_sum (f:=fun k=>coef k* periodAt d l.2 k i)
          (fun k _=>Nat.zero_le _) (Finset.mem_univ j)
      have hxi:x i=vecOfListN d l.1 i+ ∑ k:Fin l.2.length,coef k* periodAt d l.2 k i:=by
        rw [← hx]
        simp only [evalLinear,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      calc coef j≤ coef j* periodAt d l.2 j i:=Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hi)
        _≤ ∑ k:Fin l.2.length,coef k* periodAt d l.2 k i:=hsum
        _≤ x i:=by rw [hxi]; exact Nat.le_add_left _ _
        _≤ vmax x:=le_vmax x i
  · rintro ⟨coef,hx, -⟩
    exact ⟨coef,hx⟩
end SemilinearCode
end BvasReach
end
section
namespace BvasReach
namespace Search
section Generic
variable {α β:Type*} [Primcodable α] [Primcodable β]
theorem zz3u {f:α→ List β} {p:α→ β→ Bool} (hf:Primrec f) (hp:Primrec₂ p):
  Primrec fun a=>(f a).all (p a):=by
 have hstep:Primrec₂ fun (a:α) (x:β× Bool)=>p a x.1 && x.2:=
  Primrec.and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
   (Primrec.snd.comp Primrec.snd)
 refine (Primrec.list_foldr hf (Primrec.const true) hstep).of_eq fun a=>?_
 generalize f a=l
 induction l with
 | nil=>rfl
 | cons b l ih=>simp only [List.foldr_cons,List.all_cons,ih]
theorem zz6c {f:α→ List β} {p:α→ β→ Bool} (hf:Primrec f) (hp:Primrec₂ p):
  Primrec fun a=>(f a).any (p a):=by
 have hstep:Primrec₂ fun (a:α) (x:β× Bool)=>p a x.1 || x.2:=
  Primrec.or.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
   (Primrec.snd.comp Primrec.snd)
 refine (Primrec.list_foldr hf (Primrec.const false) hstep).of_eq fun a=>?_
 generalize f a=l
 induction l with
 | nil=>rfl
 | cons b l ih=>simp only [List.foldr_cons,List.any_cons,ih]
theorem zz1v {f:α→ List β} {g:α→ β→ ℕ} (hf:Primrec f) (hg:Primrec₂ g):
  Primrec fun a=>((f a).map (g a)).sum:=by
 have hstep:Primrec₂ fun (a:α) (x:β× ℕ)=>g a x.1+ x.2:=
  Primrec.nat_add.comp (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
   (Primrec.snd.comp Primrec.snd)
 refine (Primrec.list_foldr hf (Primrec.const 0) hstep).of_eq fun a=>?_
 generalize f a=l
 induction l with
 | nil=>rfl
 | cons b l ih=>simp only [List.foldr_cons,List.map_cons,List.sum_cons,ih]
theorem zz70 {f:α→ List β} {g:α→ β→ ℕ} (hf:Primrec f)
  (hg:Primrec₂ g):Primrec fun a=>((f a).map (g a)).prod:=by
 have hstep:Primrec₂ fun (a:α) (x:β× ℕ)=>g a x.1* x.2:=
  Primrec.nat_mul.comp (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
   (Primrec.snd.comp Primrec.snd)
 refine (Primrec.list_foldr hf (Primrec.const 1) hstep).of_eq fun a=>?_
 generalize f a=l
 induction l with
 | nil=>rfl
 | cons b l ih=>simp only [List.foldr_cons,List.map_cons,List.prod_cons,ih]
end Generic
theorem pow_eq_iterate (a b:ℕ):a^ b=(fun x=>a* x)^[b] 1:=by
 induction b with
 | zero=>rfl
 | succ n ih=>rw [Function.iterate_succ_apply',← ih,pow_succ,Nat.mul_comm]
theorem primrec_nat_pow:Primrec₂ fun a b:ℕ=>a^ b:=
 (Primrec.nat_iterate Primrec.snd (Primrec.const 1)
  (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq
  fun p=>(pow_eq_iterate p.1 p.2).symm
private theorem zzac (n:ℕ):Encodable.encode (Int.ofNat n)=2* n:=rfl
private theorem zz8f (n:ℕ):Encodable.encode (Int.negSucc n)=2* n+1:=rfl
private theorem zz4e:PrimrecPred fun z:ℤ=>Encodable.encode z % 2=0:=
 Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0)
theorem primrec_int_toNat:Primrec Int.toNat:=by
 refine (Primrec.ite zz4e (Primrec.nat_div.comp Primrec.encode (Primrec.const 2))
  (Primrec.const 0)).of_eq fun z=>?_
 cases z with
 | ofNat n =>
   have hm:2* n % 2=0:=by omega
   have hd:2* n / 2=n:=by omega
   rw [zzac,if_pos hm,hd]
   rfl
 | negSucc n =>
   have hm:¬(2* n+1) % 2=0:=by omega
   rw [zz8f,if_neg hm]
   rfl
theorem primrec_int_negToNat:Primrec fun z:ℤ=>(-z).toNat:=by
 refine (Primrec.ite zz4e (Primrec.const 0)
  (Primrec.succ.comp (Primrec.nat_div.comp Primrec.encode (Primrec.const 2)))).of_eq fun z=>?_
 cases z with
 | ofNat n =>
   have hm:2* n % 2=0:=by omega
   rw [zzac,if_pos hm]
   symm
   rw [Int.toNat_eq_zero,Int.ofNat_eq_natCast]
   omega
 | negSucc n =>
   have hm:¬(2* n+1) % 2=0:=by omega
   have hd:(2* n+1) / 2=n:=by omega
   rw [zz8f,if_neg hm,hd]
   rfl
def boxStep (B:ℕ) (L:List (List ℕ)):List (List ℕ):=
 L.flatMap fun xs=>(List.range B).map fun x=>x :: xs
def box (B n:ℕ):List (List ℕ):=
 (boxStep B)^[n] [[]]
theorem box_zero (B:ℕ):box B 0=[[]]:=rfl
theorem box_succ (B n:ℕ):box B (n+1)=boxStep B (box B n):=
 Function.iterate_succ_apply' _ _ _
theorem mem_box_iff (B n:ℕ) (xs:List ℕ):
  xs∈ box B n↔ xs.length=n∧ ∀ x∈ xs,x< B:=by
 induction n generalizing xs with
 | zero=>cases xs <;> simp [box_zero]
 | succ n ih =>
   rw [box_succ]
   simp only [boxStep,List.mem_flatMap,List.mem_map,List.mem_range,ih]
   constructor
   ·rintro ⟨ys,⟨hlen,hys⟩,x,hx,rfl⟩
    refine ⟨by simp [hlen],fun y hy=>?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    ·exact hx
    ·exact hys y hy
   ·rintro ⟨hlen,hxs⟩
    cases xs with
    | nil=>simp at hlen
    | cons x ys =>
      exact ⟨ys,⟨by simpa using hlen,fun y hy=>hxs y (List.mem_cons_of_mem _ hy)⟩,
       x,hxs x (by simp),rfl⟩
theorem primrec_boxStep:Primrec₂ boxStep:=by
 have hg:Primrec₂ fun (q:ℕ× List (List ℕ)) (xs:List ℕ) =>
   (List.range q.1).map fun x=>x :: xs:=
  (Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
   (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂
 exact (Primrec.list_flatMap Primrec.snd hg).of_eq fun _=>rfl
theorem primrec_box:Primrec₂ box:=
 (Primrec.nat_iterate Primrec.snd (Primrec.const [[]])
  (primrec_boxStep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun _=>rfl
def combo (ps:List (List ℕ)) (coef:List ℕ) (i:ℕ):ℕ:=
 ((List.range ps.length).map fun j=>coef.getD j 0*(ps.getD j []).getD i 0).sum
def evalAt (d:ℕ) (l:List ℕ× List (List ℕ)) (coef:List ℕ):List ℕ:=
 (List.range d).map fun i=>l.1.getD i 0+ combo l.2 coef i
def trunc (d:ℕ) (w:List ℕ):List ℕ:=
 (List.range d).map fun i=>w.getD i 0
def lhsShift (d:ℕ) (r:List ℤ) (l:List ℕ× List (List ℕ)) (coef:List ℕ):List ℕ:=
 (List.range d).map fun i=>l.1.getD i 0+ combo l.2 coef i+(r.getD i 0).toNat
def rhsShift (d:ℕ) (r:List ℤ) (w:List ℕ):List ℕ:=
 (List.range d).map fun i=>w.getD i 0+(-(r.getD i 0)).toNat
def shiftEqB (d:ℕ) (r:List ℤ) (l:List ℕ× List (List ℕ)) (coef w:List ℕ):Bool:=
 decide (lhsShift d r l coef=rhsShift d r w)
def linEqB (d:ℕ) (l:List ℕ× List (List ℕ)) (μ w:List ℕ):Bool:=
 decide (evalAt d l μ=trunc d w)
def memberBelow (d B:ℕ) (b:List (List ℕ× List (List ℕ))) (w:List ℕ):Bool:=
 b.any fun l=>(box B l.2.length).any fun μ=>linEqB d l μ w
def checkLinear (d B:ℕ) (r:List ℤ) (l:List ℕ× List (List ℕ))
    (b:List (List ℕ× List (List ℕ))):Bool:=
  (box B l.2.length).all fun coef =>
    (box B d).all fun w => !(shiftEqB d r l coef w) || memberBelow d B b w
def capAt (r:List ℤ) (l:List ℕ× List (List ℕ)) (i:ℕ):ℕ:=
 l.1.getD i 0+(r.getD i 0).toNat+(-(r.getD i 0)).toNat+1 +
  (l.2.map fun p=>p.getD i 0).sum
def stateBound (d:ℕ) (r:List ℤ) (l:List ℕ× List (List ℕ)):ℕ:=
 ((List.range d).map fun i=>2* capAt r l i+2).prod
def rhsStateBound (d:ℕ) (b:List (List ℕ× List (List ℕ))):ℕ:=
 (b.map fun l=>stateBound d [] l).sum
def bound (d:ℕ) (r:List ℤ) (l:List ℕ× List (List ℕ))
    (b:List (List ℕ× List (List ℕ))):ℕ:=
  2^(stateBound d r l*2^ rhsStateBound d b)
def inclShiftSearch (d:ℕ) (r:List ℤ) (a b:List (List ℕ× List (List ℕ))):Bool:=
 a.all fun l=>checkLinear d (bound d r l b) r l b
section Primrec
variable {α:Type*} [Primcodable α]
theorem primrec_combo:
  Primrec fun q:List (List ℕ)× List ℕ× ℕ=>combo q.1 q.2.1 q.2.2:=by
 have hg:Primrec₂ fun (q:List (List ℕ)× List ℕ× ℕ) (j:ℕ) =>
   q.2.1.getD j 0*(q.1.getD j []).getD q.2.2 0:=
  (Primrec.nat_mul.comp
   ((Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
   ((Primrec.list_getD 0).comp
    ((Primrec.list_getD ([]:List ℕ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂
 exact (zz1v (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
  hg).of_eq fun _=>rfl
theorem zz4z {ps:α→ List (List ℕ)} {coef:α→ List ℕ} {i:α→ ℕ}
  (h₁:Primrec ps) (h₂:Primrec coef) (h₃:Primrec i):
  Primrec fun a=>combo (ps a) (coef a) (i a):=
 primrec_combo.comp (h₁.pair (h₂.pair h₃))
theorem primrec_evalAt:
  Primrec fun q:ℕ×(List ℕ× List (List ℕ))× List ℕ=>evalAt q.1 q.2.1 q.2.2:=by
 have hg:Primrec₂ fun (q:ℕ×(List ℕ× List (List ℕ))× List ℕ) (i:ℕ) =>
   q.2.1.1.getD i 0+ combo q.2.1.2 q.2.2 i:=
  (Primrec.nat_add.comp
   ((Primrec.list_getD 0).comp
    (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd)
   (zz4z (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)).to₂
 exact (Primrec.list_map (Primrec.list_range.comp Primrec.fst) hg).of_eq fun _=>rfl
theorem primrec_trunc:Primrec₂ trunc:=
 (Primrec.list_map (Primrec.list_range.comp Primrec.fst)
  ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).of_eq
  fun _=>rfl
abbrev ShiftIn:=ℕ× List ℤ×(List ℕ× List (List ℕ))× List ℕ× List ℕ
theorem primrec_lhsShift:
  Primrec fun q:ShiftIn=>lhsShift q.1 q.2.1 q.2.2.1 q.2.2.2.1:=by
 have hr:Primrec fun x:ShiftIn× ℕ=>x.1.2.1.getD x.2 0:=
  (Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
 have hl:Primrec fun x:ShiftIn× ℕ=>x.1.2.2.1:=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
 have hg:Primrec₂ fun (q:ShiftIn) (i:ℕ) =>
   q.2.2.1.1.getD i 0+ combo q.2.2.1.2 q.2.2.2.1 i+(q.2.1.getD i 0).toNat:=
  (Primrec.nat_add.comp
   (Primrec.nat_add.comp
    ((Primrec.list_getD 0).comp (Primrec.fst.comp hl) Primrec.snd)
    (zz4z (Primrec.snd.comp hl)
     (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
     Primrec.snd))
   (primrec_int_toNat.comp hr)).to₂
 exact (Primrec.list_map (Primrec.list_range.comp Primrec.fst) hg).of_eq fun _=>rfl
theorem primrec_rhsShift:
  Primrec fun q:ℕ× List ℤ× List ℕ=>rhsShift q.1 q.2.1 q.2.2:=by
 have hg:Primrec₂ fun (q:ℕ× List ℤ× List ℕ) (i:ℕ) =>
   q.2.2.getD i 0+(-(q.2.1.getD i 0)).toNat:=
  (Primrec.nat_add.comp
   ((Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
   (primrec_int_negToNat.comp
    ((Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
     Primrec.snd))).to₂
 exact (Primrec.list_map (Primrec.list_range.comp Primrec.fst) hg).of_eq fun _=>rfl
theorem primrec_shiftEqB:
  Primrec fun q:ShiftIn=>shiftEqB q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2:=
 (Primrec.eq.decide.comp primrec_lhsShift
  (primrec_rhsShift.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
   (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))).of_eq fun _=>rfl
theorem zz6z {d:α→ ℕ} {r:α→ List ℤ} {l:α→ List ℕ× List (List ℕ)}
  {coef w:α→ List ℕ} (hd:Primrec d) (hr:Primrec r) (hl:Primrec l)
  (hc:Primrec coef) (hw:Primrec w):
  Primrec fun a=>shiftEqB (d a) (r a) (l a) (coef a) (w a):=
 primrec_shiftEqB.comp (hd.pair (hr.pair (hl.pair (hc.pair hw))))
theorem primrec_linEqB:
  Primrec fun q:ℕ×(List ℕ× List (List ℕ))× List ℕ× List ℕ =>
   linEqB q.1 q.2.1 q.2.2.1 q.2.2.2:=
 (Primrec.eq.decide.comp
  (primrec_evalAt.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
   (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
  (primrec_trunc.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).of_eq
  fun _=>rfl
abbrev MemIn:=ℕ× ℕ× List (List ℕ× List (List ℕ))× List ℕ
theorem primrec_memberBelow:
  Primrec fun q:MemIn=>memberBelow q.1 q.2.1 q.2.2.1 q.2.2.2:=by
 have h₂:Primrec₂ fun (x:MemIn×(List ℕ× List (List ℕ))) (μ:List ℕ) =>
   linEqB x.1.1 x.2 μ x.1.2.2.2:=
  (primrec_linEqB.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
   ((Primrec.snd.comp Primrec.fst).pair (Primrec.snd.pair
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))))).to₂
 have h₁:Primrec₂ fun (q:MemIn) (l:List ℕ× List (List ℕ)) =>
   (box q.2.1 l.2.length).any fun μ=>linEqB q.1 l μ q.2.2.2:=
  (zz6c
   (primrec_box.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))) h₂).to₂
 exact (zz6c (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) h₁).of_eq fun _=>rfl
abbrev CheckIn:=ℕ× ℕ× List ℤ×(List ℕ× List (List ℕ))× List (List ℕ× List (List ℕ))
theorem primrec_checkLinear:
  Primrec fun q:CheckIn=>checkLinear q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2:=by
 have pd:Primrec fun q:CheckIn=>q.1:=Primrec.fst
 have pB:Primrec fun q:CheckIn=>q.2.1:=Primrec.fst.comp Primrec.snd
 have pr:Primrec fun q:CheckIn=>q.2.2.1:=Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
 have pl:Primrec fun q:CheckIn=>q.2.2.2.1:=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
 have pb:Primrec fun q:CheckIn=>q.2.2.2.2:=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
 have h₂:Primrec₂ fun (x:CheckIn× List ℕ) (w:List ℕ) =>
   !(shiftEqB x.1.1 x.1.2.2.1 x.1.2.2.2.1 x.2 w) || memberBelow x.1.1 x.1.2.1 x.1.2.2.2.2 w:=
  (Primrec.or.comp
   (Primrec.not.comp
    (zz6z (pd.comp (Primrec.fst.comp Primrec.fst))
     (pr.comp (Primrec.fst.comp Primrec.fst)) (pl.comp (Primrec.fst.comp Primrec.fst))
     (Primrec.snd.comp Primrec.fst) Primrec.snd))
   (primrec_memberBelow.comp ((pd.comp (Primrec.fst.comp Primrec.fst)).pair
    ((pB.comp (Primrec.fst.comp Primrec.fst)).pair
     ((pb.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd))))).to₂
 have h₁:Primrec₂ fun (q:CheckIn) (coef:List ℕ) =>
   (box q.2.1 q.1).all fun w =>
    !(shiftEqB q.1 q.2.2.1 q.2.2.2.1 coef w) || memberBelow q.1 q.2.1 q.2.2.2.2 w:=
  (zz3u (primrec_box.comp (pB.comp Primrec.fst) (pd.comp Primrec.fst)) h₂).to₂
 exact (zz3u
  (primrec_box.comp pB (Primrec.list_length.comp (Primrec.snd.comp pl))) h₁).of_eq fun _=>rfl
theorem primrec_capAt:
  Primrec fun q:List ℤ×(List ℕ× List (List ℕ))× ℕ=>capAt q.1 q.2.1 q.2.2:=by
 have hri:Primrec fun q:List ℤ×(List ℕ× List (List ℕ))× ℕ=>q.1.getD q.2.2 0:=
  (Primrec.list_getD 0).comp Primrec.fst (Primrec.snd.comp Primrec.snd)
 have hsum:Primrec fun q:List ℤ×(List ℕ× List (List ℕ))× ℕ =>
   (q.2.1.2.map fun p=>p.getD q.2.2 0).sum:=
  zz1v (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
   ((Primrec.list_getD 0).comp Primrec.snd
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂
 exact (Primrec.nat_add.comp
  (Primrec.nat_add.comp
   (Primrec.nat_add.comp
    (Primrec.nat_add.comp
     ((Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
     (primrec_int_toNat.comp hri))
    (primrec_int_negToNat.comp hri))
   (Primrec.const 1))
  hsum).of_eq fun _=>rfl
theorem primrec_stateBound:
  Primrec fun q:ℕ× List ℤ×(List ℕ× List (List ℕ))=>stateBound q.1 q.2.1 q.2.2:=by
 have hg:Primrec₂ fun (q:ℕ× List ℤ×(List ℕ× List (List ℕ))) (i:ℕ) =>
   2* capAt q.2.1 q.2.2 i+2:=
  (Primrec.nat_add.comp
   (Primrec.nat_mul.comp (Primrec.const 2)
    (primrec_capAt.comp ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
     ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))))
   (Primrec.const 2)).to₂
 exact (zz70 (Primrec.list_range.comp Primrec.fst) hg).of_eq fun _=>rfl
theorem primrec_rhsStateBound:
  Primrec₂ fun (d:ℕ) (b:List (List ℕ× List (List ℕ)))=>rhsStateBound d b:=
 (zz1v Primrec.snd
  (primrec_stateBound.comp ((Primrec.fst.comp Primrec.fst).pair
   ((Primrec.const []).pair Primrec.snd))).to₂).of_eq fun _=>rfl
abbrev DeciderIn:=ℕ× List ℤ× List (List ℕ× List (List ℕ))× List (List ℕ× List (List ℕ))
theorem primrec_bound:
  Primrec fun q:ℕ× List ℤ×(List ℕ× List (List ℕ))× List (List ℕ× List (List ℕ)) =>
   bound q.1 q.2.1 q.2.2.1 q.2.2.2:=
 (primrec_nat_pow.comp (Primrec.const 2)
  (Primrec.nat_mul.comp
   (primrec_stateBound.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
   (primrec_nat_pow.comp (Primrec.const 2)
    (primrec_rhsStateBound.comp Primrec.fst
     (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))).of_eq fun _=>rfl
theorem primrec_inclShiftSearch:
  Primrec fun q:DeciderIn=>inclShiftSearch q.1 q.2.1 q.2.2.1 q.2.2.2:=by
 have pd:Primrec fun x:DeciderIn×(List ℕ× List (List ℕ))=>x.1.1:=
  Primrec.fst.comp Primrec.fst
 have pr:Primrec fun x:DeciderIn×(List ℕ× List (List ℕ))=>x.1.2.1:=
  Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
 have pb:Primrec fun x:DeciderIn×(List ℕ× List (List ℕ))=>x.1.2.2.2:=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
 have hg:Primrec₂ fun (q:DeciderIn) (l:List ℕ× List (List ℕ)) =>
   checkLinear q.1 (bound q.1 q.2.1 l q.2.2.2) q.2.1 l q.2.2.2:=
  (primrec_checkLinear.comp (pd.pair
   ((primrec_bound.comp (pd.pair (pr.pair (Primrec.snd.pair pb)))).pair
    (pr.pair (Primrec.snd.pair pb))))).to₂
 exact (zz3u (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) hg).of_eq
  fun _=>rfl
theorem zz4t:
  Computable fun q:DeciderIn=>inclShiftSearch q.1 q.2.1 q.2.2.1 q.2.2.2:=
 primrec_inclShiftSearch.to_comp
end Primrec
theorem shift_coord (x w:ℕ) (z:ℤ):x+ z.toNat=w+(-z).toNat↔(x:ℤ)+ z=w:=by
 have h:=Int.toNat_sub_toNat_neg z
 omega
theorem shiftEqB_iff (d:ℕ) (r:List ℤ) (l:List ℕ× List (List ℕ)) (coef w:List ℕ):
  shiftEqB d r l coef w=true ↔
   ∀ i< d,((l.1.getD i 0+ combo l.2 coef i:ℕ):ℤ)+ r.getD i 0=w.getD i 0:=by
 simp only [shiftEqB,lhsShift,rhsShift,decide_eq_true_eq,List.map_inj_left,List.mem_range,
  shift_coord]
theorem linEqB_iff (d:ℕ) (l:List ℕ× List (List ℕ)) (μ w:List ℕ):
  linEqB d l μ w=true↔ ∀ i< d,l.1.getD i 0+ combo l.2 μ i=w.getD i 0:=by
 simp only [linEqB,evalAt,trunc,decide_eq_true_eq,List.map_inj_left,List.mem_range]
theorem zz7e (d B:ℕ) (b:List (List ℕ× List (List ℕ))) (w:List ℕ):
  memberBelow d B b w=true↔ ∃ l∈ b,∃ μ∈ box B l.2.length,linEqB d l μ w=true:=by
 simp only [memberBelow,List.any_eq_true]
theorem zz7l (d B:ℕ) (r:List ℤ) (l:List ℕ× List (List ℕ))
    (b:List (List ℕ× List (List ℕ))):
    checkLinear d B r l b=true ↔
      ∀ coef∈ box B l.2.length,∀ w∈ box B d,
        shiftEqB d r l coef w=true→ memberBelow d B b w=true:=by
  simp only [checkLinear,List.all_eq_true]
  refine forall₂_congr fun coef _=>forall₂_congr fun w _=>?_
  cases shiftEqB d r l coef w <;> cases memberBelow d B b w <;> simp
theorem zz8q (d:ℕ) (r:List ℤ) (a b:List (List ℕ× List (List ℕ))):
  inclShiftSearch d r a b=true↔ ∀ l∈ a,checkLinear d (bound d r l b) r l b=true:=by
 simp only [inclShiftSearch,List.all_eq_true]
theorem bound_pos (d:ℕ) (r:List ℤ) (l:List ℕ× List (List ℕ))
  (b:List (List ℕ× List (List ℕ))):0< bound d r l b:=
 Nat.two_pow_pos _
end Search
end BvasReach
end
section
namespace BvasReach
open BranchingVAS SemilinearCode
open scoped BigOperators
namespace Search
theorem zz99 (n:ℕ) (f:ℕ→ ℕ):
  ((List.range n).map f).sum = ∑ j:Fin n,f j:=by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw [List.range_succ,List.map_append,List.sum_append,ih,Fin.sum_univ_castSucc]
   simp
theorem combo_eq (d:ℕ) (l:LinearCode) (coef:List ℕ) (i:Fin d):
  l.1.getD i 0+ combo l.2 coef i=evalLinear d l (vecOfListN l.2.length coef) i:=by
 simp only [combo,evalLinear,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
  zz99]
 congr 1
 refine Finset.sum_congr rfl fun j _=>?_
 rw [List.getD_eq_getElem _ _ j.isLt]
 rfl
theorem zz6a (d:ℕ) (r:List ℤ) (l:LinearCode) (coef w:List ℕ):
  shiftEqB d r l coef w=true ↔
   toZ (vecOfListN d w)=toZ (evalLinear d l (vecOfListN l.2.length coef))+ vecOfList d r:=by
 rw [shiftEqB_iff]
 constructor
 ·intro h
  funext i
  have h1:=h i i.isLt
  rw [combo_eq] at h1
  show ((vecOfListN d w i:ℕ):ℤ) =
   ((evalLinear d l (vecOfListN l.2.length coef) i:ℕ):ℤ)+ r.getD i 0
  exact h1.symm
 ·intro h i hi
  have h1:=congrFun h ⟨i,hi⟩
  change ((w.getD i 0:ℕ):ℤ) =
   ((evalLinear d l (vecOfListN l.2.length coef) ⟨i,hi⟩:ℕ):ℤ)+ r.getD i 0 at h1
  have e:l.1.getD i 0+ combo l.2 coef i =
    evalLinear d l (vecOfListN l.2.length coef) ⟨i,hi⟩:=
   combo_eq d l coef ⟨i,hi⟩
  rw [e]
  exact h1.symm
theorem zz7f (d:ℕ) (l:LinearCode) (μ w:List ℕ):
  linEqB d l μ w=true↔ evalLinear d l (vecOfListN l.2.length μ)=vecOfListN d w:=by
 rw [linEqB_iff]
 constructor
 ·intro h
  funext i
  rw [← combo_eq d l μ i]
  exact h i i.isLt
 ·intro h i hi
  have e:l.1.getD i 0+ combo l.2 μ i =
    evalLinear d l (vecOfListN l.2.length μ) ⟨i,hi⟩:=
   combo_eq d l μ ⟨i,hi⟩
  rw [e,h]
  rfl
theorem zz7p {n B:ℕ} (c:Fin n→ ℕ) (hc:∀ j,c j< B):List.ofFn c∈ box B n:=by
 refine (mem_box_iff _ _ _).2 ⟨by simp,fun x hx=>?_⟩
 simp only [List.mem_ofFn] at hx
 obtain ⟨j,rfl⟩:=hx
 exact hc j
theorem zz5j {d B:ℕ} {w:List ℕ} (hw:w∈ box B d) (i:Fin d):
  vecOfListN d w i< B:=by
 obtain ⟨hlen,hlt⟩:=(mem_box_iff _ _ _).1 hw
 have hi:(i:ℕ)< w.length:=hlen ▸ i.isLt
 show w.getD i 0< B
 rw [List.getD_eq_getElem _ _ hi]
 exact hlt _ (List.getElem_mem hi)
def SmallCounterexample:Prop:=
  ∀ (d:ℕ) (r:List ℤ) (l:LinearCode) (b:Code) (coef:Fin l.2.length→ ℕ)
    (w:Fin d→ ℕ),
    toZ w=toZ (evalLinear d l coef)+ vecOfList d r→ w∉ denote d b →
    ∃ (coef':Fin l.2.length→ ℕ) (w':Fin d→ ℕ),
      toZ w'=toZ (evalLinear d l coef')+ vecOfList d r∧ w'∉ denote d b ∧
      (∀ k,coef' k< bound d r l b)∧(∀ i,w' i< bound d r l b)
theorem zz82 (hS:SmallCounterexample) (d:ℕ) (r:List ℤ) (a b:Code):
  inclShiftSearch d r a b=true ↔
   ∀ v∈ denote d a,∀ w,toZ w=toZ v+ vecOfList d r→ w∈ denote d b:=by
 rw [zz8q]
 constructor
 ·rintro hall v ⟨l,hl,hv⟩ w hw
  by_contra hwb
  obtain ⟨coef,rfl⟩:=(zz07 d l v).1 hv
  obtain ⟨coef',w',hw',hwb',hc',hwlt⟩:=hS d r l b coef w hw hwb
  have hcheck:=(zz7l _ _ _ _ _).1 (hall l hl)
  have hshift:shiftEqB d r l (List.ofFn coef') (List.ofFn w')=true:=by
   rw [zz6a,zz0v,zz0v]
   exact hw'
  obtain ⟨l',hl',μ, -,hlin⟩:=(zz7e _ _ _ _).1
   (hcheck _ (zz7p coef' hc') _ (zz7p w' hwlt) hshift)
  rw [zz7f,zz0v] at hlin
  exact hwb' ⟨l',hl',(zz07 d l' w').2 ⟨_,hlin⟩⟩
 ·intro hincl l hl
  rw [zz7l]
  intro coef _ wL hwL hshift
  rw [zz6a] at hshift
  obtain ⟨l',hl',hmem⟩:=
   hincl _ ⟨l,hl,(zz07 d l _).2 ⟨_,rfl⟩⟩ _ hshift
  obtain ⟨μ,hμ,hμb⟩:=(zz1a d l' _).1 hmem
  have hv:vmax (vecOfListN d wL)< bound d r l b:=
   (Finset.sup_lt_iff (by simpa using bound_pos d r l b)).2 fun i _ =>
    zz5j hwL i
  rw [zz7e]
  refine ⟨l',hl',List.ofFn μ,zz7p μ fun j=>lt_of_le_of_lt (hμb j) hv,?_⟩
  rw [zz7f,zz0v]
  exact hμ
def inclShiftDeciderOfSmall (hS:SmallCounterexample):InclShiftDecider where
 f:=inclShiftSearch
 computable:=zz4t
 spec:=zz82 hS
end Search
open Search in
theorem zz30 (hS:SmallCounterexample) (h:Theorem33):
  ComputablePred fun p:Σ d:ℕ,Bvas d×(Fin d→ ℤ)=>p.2.1.Reachable p.2.2:=
 zz2b (inclShiftDeciderOfSmall hS) h
end BvasReach
end
section
namespace BvasReach
namespace Auto
open scoped BigOperators
abbrev Bits (ι:Type*):=ι→ Bool
def wordValue {ι:Type*}:List (Bits ι)→ ι→ ℕ
 | []=>fun _=>0
 | c :: u=>fun i=>(c i).toNat+2* wordValue u i
@[simp] theorem wordValue_nil {ι:Type*} (i:ι):wordValue ([]:List (Bits ι)) i=0:=rfl
@[simp] theorem zz1e {ι:Type*} (c:Bits ι) (u:List (Bits ι)) (i:ι):
  wordValue (c :: u) i=(c i).toNat+2* wordValue u i:=rfl
theorem zz7n {ι:Type*} (u:List (Bits ι)) (i:ι):wordValue u i<2^ u.length:=by
 induction u with
 | nil=>simp
 | cons c u ih =>
   have hc:=Bool.toNat_le (c i)
   rw [zz1e,List.length_cons,pow_succ]
   omega
def lowBit (x:ℕ):Bool:=decide (x % 2=1)
theorem lowBit_toNat (x:ℕ):(lowBit x).toNat=x % 2:=by
 unfold lowBit
 rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
theorem zz5w {ι:Type*} (t:ℕ) (x:ι→ ℕ) (hx:∀ i,x i<2^ t):
  ∃ u:List (Bits ι),u.length=t∧ wordValue u=x:=by
 induction t generalizing x with
 | zero =>
   refine ⟨[],rfl,funext fun i=>?_⟩
   have:=hx i
   simp at this
   simp [this]
 | succ t ih =>
   obtain ⟨u,hlen,hu⟩:=ih (fun i=>x i / 2) fun i=>by
    have:=hx i
    rw [pow_succ] at this
    omega
   refine ⟨(fun i=>lowBit (x i)) :: u,by simp [hlen],funext fun i=>?_⟩
   rw [zz1e,lowBit_toNat,hu]
   dsimp only
   omega
theorem exists_word {ι:Type*} [Fintype ι] (x:ι→ ℕ):∃ u:List (Bits ι),wordValue u=x:=by
 obtain ⟨u, -,hu⟩:=zz5w (∑ i,x i) x fun i =>
  lt_of_lt_of_le (Nat.lt_two_pow_self)
   (Nat.pow_le_pow_right (by decide)
    (Finset.single_le_sum (f:=x) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)))
 exact ⟨u,hu⟩
theorem zz8x {κ ι:Type*} (f:κ→ ι) (u:List (Bits ι)):
  wordValue (u.map fun c=>c∘ f)=fun i=>wordValue u (f i):=by
 induction u with
 | nil=>rfl
 | cons c u ih =>
   funext i
   simp only [List.map_cons,zz1e,ih,Function.comp]
abbrev CarryState (H:ℕ):=Option (Fin (2* H+1))
theorem card_carryState (H:ℕ):Fintype.card (CarryState H)=2* H+2:=by
 simp [CarryState,Fintype.card_option,Fintype.card_fin]
def carryVal (H:ℕ) (q:Fin (2* H+1)):ℤ:=(q:ℤ) - H
def carryOf (H:ℕ) (z:ℤ):CarryState H:=
 if h : -(H:ℤ)≤ z∧ z≤ H then some ⟨(z+ H).toNat,by omega⟩ else none
theorem zz4c {H:ℕ} {z:ℤ} (hz : |z| ≤ H):
  ∃ q,carryOf H z=some q∧ carryVal H q=z:=by
 have h:=abs_le.1 hz
 refine ⟨⟨(z+ H).toNat,by omega⟩,?_,?_⟩
 ·unfold carryOf
  rw [dif_pos ⟨h.1,h.2⟩]
 ·unfold carryVal
  simp only
  omega
theorem carryOf_inj {H:ℕ} {z z':ℤ} (hz : |z| ≤ H) (hz' : |z'| ≤ H):
  carryOf H z=carryOf H z'↔ z=z':=by
 refine ⟨fun h=>?_,fun h=>h ▸ rfl⟩
 obtain ⟨q,hq,rfl⟩:=zz4c hz
 obtain ⟨q',hq',rfl⟩:=zz4c hz'
 rw [hq,hq'] at h
 cases h
 rfl
def colSum {ι:Type*} [Fintype ι] (a:ι→ ℤ) (c:Bits ι):ℤ:=
 ∑ j,a j*((c j).toNat:ℤ)
theorem abs_colSum_le {ι:Type*} [Fintype ι] (a:ι→ ℤ) (c:Bits ι) : |colSum a c| ≤ ∑ j, |a j| := by
 unfold colSum
 refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _=>?_)
 cases c j <;> simp
def carryStep {ι:Type*} [Fintype ι] (a:ι→ ℤ) (H:ℕ):CarryState H→ Bits ι→ CarryState H
 | none,_=>none
 | some q,c =>
   if (carryVal H q+ colSum a c) % 2=0 then carryOf H ((carryVal H q+ colSum a c) / 2)
   else none
def equationDFA {ι:Type*} [Fintype ι] (a:ι→ ℤ) (k:ℤ) (H:ℕ):DFA (Bits ι) (CarryState H) where
 step:=carryStep a H
 start:=carryOf H k
 accept:={carryOf H 0}
theorem evalFrom_none {ι:Type*} [Fintype ι] (a:ι→ ℤ) (k:ℤ) (H:ℕ) (u:List (Bits ι)):
  (equationDFA a k H).evalFrom none u=none:=by
 induction u with
 | nil=>rfl
 | cons c u ih=>exact ih
theorem none_not_accept {ι:Type*} [Fintype ι] (a:ι→ ℤ) (k:ℤ) (H:ℕ):
  (none:CarryState H)∉(equationDFA a k H).accept:=by
 intro h
 change (none:CarryState H)=carryOf H 0 at h
 obtain ⟨q,hq, -⟩:=zz4c (H:=H) (z:=0) (by simp)
 rw [hq] at h
 cases h
theorem zz90 {ι:Type*} [Fintype ι] (a:ι→ ℤ) (c:Bits ι) (u:List (Bits ι)):
  ∑ j,a j*(wordValue (c :: u) j:ℤ)=colSum a c+2* ∑ j,a j*(wordValue u j:ℤ):=by
 simp only [zz1e,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mul_add,colSum,
  Finset.sum_add_distrib,Finset.mul_sum]
 congr 1
 refine Finset.sum_congr rfl fun j _=>?_
 exact mul_left_comm _ _ _
theorem evalFrom_carryOf {ι:Type*} [Fintype ι] (a:ι→ ℤ) (k:ℤ) (H:ℕ) (ha : ∑ j, |a j| ≤ H)
  (u:List (Bits ι)) (v:ℤ) (hv : |v| ≤ H):
  (equationDFA a k H).evalFrom (carryOf H v) u∈(equationDFA a k H).accept ↔
   v+ ∑ j,a j*(wordValue u j:ℤ)=0:=by
 induction u generalizing v with
 | nil =>
   simp only [DFA.evalFrom_nil,wordValue_nil,Nat.cast_zero,mul_zero,
    Finset.sum_const_zero,add_zero]
   change carryOf H v=carryOf H 0↔ v=0
   exact carryOf_inj hv (by simp)
 | cons c u ih =>
   obtain ⟨q,hq,hqv⟩:=zz4c hv
   have hstep:(equationDFA a k H).evalFrom (carryOf H v) (c :: u) =
     (equationDFA a k H).evalFrom (carryStep a H (carryOf H v) c) u:=rfl
   rw [hstep,zz90,hq]
   simp only [carryStep,hqv]
   have hcs:=abs_le.1 ((abs_colSum_le a c).trans ha)
   have hvb:=abs_le.1 hv
   split_ifs with hz
   ·have hz2 : |(v+ colSum a c) / 2| ≤ H:=by
     apply abs_le.2
     constructor <;> omega
    rw [ih _ hz2]
    omega
   ·rw [evalFrom_none]
    simp only [none_not_accept,false_iff]
    omega
theorem zz8s {ι:Type*} [Fintype ι] (a:ι→ ℤ) (k:ℤ) (H:ℕ) (hk : |k| ≤ H)
  (ha : ∑ j, |a j| ≤ H) (u:List (Bits ι)):
  u∈(equationDFA a k H).accepts↔ k+ ∑ j,a j*(wordValue u j:ℤ)=0:=by
 rw [DFA.mem_accepts]
 exact evalFrom_carryOf a k H ha u k hk
section Pi
variable {α:Type*} {ι:Type*} {σ:ι→ Type*}
def piDFA (M:∀ i,DFA α (σ i)):DFA α (∀ i,σ i) where
 step s c:=fun i=>(M i).step (s i) c
 start:=fun i=>(M i).start
 accept:={s | ∀ i,s i∈(M i).accept}
theorem piDFA_evalFrom (M:∀ i,DFA α (σ i)) (s:∀ i,σ i) (u:List α):
  (piDFA M).evalFrom s u=fun i=>(M i).evalFrom (s i) u:=by
 induction u generalizing s with
 | nil=>rfl
 | cons c u ih=>exact ih _
theorem zz5t (M:∀ i,DFA α (σ i)) (u:List α):
  u∈(piDFA M).accepts↔ ∀ i,u∈(M i).accepts:=by
 simp only [DFA.mem_accepts]
 change (piDFA M).evalFrom (piDFA M).start u∈ {s | ∀ i,s i∈(M i).accept}↔ _
 rw [piDFA_evalFrom]
 rfl
end Pi
end Auto
end BvasReach
end
section
namespace BvasReach
namespace Auto
open scoped BigOperators
open Search
theorem sum_fin_get {β M:Type*} [AddCommMonoid M] (ps:List β) (f:β→ M):
  ∑ k:Fin ps.length,f (ps.get k)=(ps.map f).sum:=by
 induction ps with
 | nil=>simp
 | cons p ps ih =>
   rw [List.map_cons,List.sum_cons,← ih]
   exact Fin.sum_univ_succ (f:=fun k:Fin (ps.length+1)=>f ((p :: ps).get k))
theorem zz8p (d:ℕ) (f:ℕ→ ℕ):
  ((List.range d).map f).prod = ∏ i:Fin d,f i:=by
 induction d with
 | zero=>simp
 | succ d ih =>
   rw [List.range_succ,List.map_append,List.prod_append,ih,Fin.prod_univ_castSucc]
   simp
def srcCoef (d:ℕ) (l:List ℕ× List (List ℕ)) (i:Fin d):
    Fin l.2.length ⊕ Fin d→ ℤ
  | .inl k=>((l.2.get k).getD i 0:ℤ)
  | .inr i'=>if i'=i then -1 else 0
def srcConst (r:List ℤ) (l:List ℕ× List (List ℕ)) (i:ℕ):ℤ:=
 (l.1.getD i 0:ℤ)+ r.getD i 0
theorem sum_abs_srcCoef (d:ℕ) (l:List ℕ× List (List ℕ)) (i:Fin d):
  ∑ j, |srcCoef d l i j| = ((l.2.map fun p=>p.getD i 0).sum:ℕ)+1:=by
 rw [Fintype.sum_sum_type]
 simp only [srcCoef,abs_ite,abs_neg,abs_zero,Nat.abs_cast]
 rw [Finset.sum_ite_eq' Finset.univ i,if_pos (Finset.mem_univ i),
  sum_fin_get l.2 (fun p=>((p.getD i 0:ℕ):ℤ)),abs_of_nonneg zero_le_one,
  Nat.cast_list_sum,List.map_map]
 rfl
theorem abs_srcConst_le (r:List ℤ) (l:List ℕ× List (List ℕ)) (i:ℕ):
  |srcConst r l i| ≤ capAt r l i:=by
 have h:=Int.toNat_sub_toNat_neg (r.getD i 0)
 unfold srcConst capAt
 apply abs_le.2
 constructor <;> omega
theorem zz91 (d:ℕ) (r:List ℤ) (l:List ℕ× List (List ℕ)) (i:Fin d):
  ∑ j, |srcCoef d l i j| ≤ capAt r l i:=by
 rw [sum_abs_srcCoef]
 unfold capAt
 omega
abbrev SourceState (d:ℕ) (r:List ℤ) (l:List ℕ× List (List ℕ)):=
 ∀ i:Fin d,CarryState (capAt r l i)
def sourceDFA (d:ℕ) (r:List ℤ) (l:List ℕ× List (List ℕ)):
    DFA (Bits (Fin l.2.length ⊕ Fin d)) (SourceState d r l):=
  piDFA fun i=>equationDFA (srcCoef d l i) (srcConst r l i) (capAt r l i)
theorem zz6f (d:ℕ) (r:List ℤ) (l:List ℕ× List (List ℕ)):
  Fintype.card (SourceState d r l)=stateBound d r l:=by
 rw [Fintype.card_pi,stateBound,zz8p]
 exact Finset.prod_congr rfl fun i _=>card_carryState _
theorem srcSum_eq (d:ℕ) (l:List ℕ× List (List ℕ)) (i:Fin d)
    (x:Fin l.2.length ⊕ Fin d→ ℕ):
    ∑ j,srcCoef d l i j*(x j:ℤ) =
      ∑ k,((l.2.get k).getD i 0:ℤ)* x (.inl k) - x (.inr i):=by
  rw [Fintype.sum_sum_type]
  simp only [srcCoef,ite_mul,neg_one_mul,zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ i,if_pos (Finset.mem_univ i)]
  ring
theorem zz33 (d:ℕ) (r:List ℤ) (l:List ℕ× List (List ℕ))
    (u:List (Bits (Fin l.2.length ⊕ Fin d))):
    u∈(sourceDFA d r l).accepts ↔
      ∀ i:Fin d,srcConst r l i+ ∑ k,((l.2.get k).getD i 0:ℤ)* wordValue u (.inl k) =
        wordValue u (.inr i):=by
  rw [sourceDFA,zz5t]
  refine forall_congr' fun i=>?_
  rw [zz8s _ _ _ (abs_srcConst_le r l i) (zz91 d r l i),srcSum_eq]
  constructor <;> intro h <;> linarith
end Auto
end BvasReach
end
section
namespace BvasReach
namespace Auto
open scoped BigOperators
open Search
theorem zz9h {ι:Type*}:
    ∀ {u v:List (Bits ι)},u.length=v.length→ wordValue u=wordValue v→ u=v
  | [],[],_,_=>rfl
  | c :: u,c' :: v,hl,h=>by
      have hc:c=c':=funext fun i=>by
        have:=congrFun h i
        simp only [zz1e] at this
        cases hci:c i <;> cases hc'i:c' i <;> simp [hci,hc'i] at this ⊢ <;> omega
      subst hc
      have hu:wordValue u=wordValue v:=funext fun i=>by
        have:=congrFun h i
        simp only [zz1e] at this
        omega
      rw [zz9h (by simpa using hl) hu]
section Proj
variable {γ α σ:Type*}
def projNFA (M:DFA γ σ) (π:γ→ α):NFA α σ where
 step s a:={s' | ∃ g,π g=a∧ M.step s g=s'}
 start:={M.start}
 accept:=M.accept
theorem zz6b (M:DFA γ σ) (π:γ→ α) (S:Set σ) (u:List α) (s':σ):
  s'∈(projNFA M π).evalFrom S u ↔
   ∃ s∈ S,∃ v:List γ,v.map π=u∧ M.evalFrom s v=s':=by
 induction u generalizing S with
 | nil =>
   constructor
   ·intro h
    exact ⟨s',h,[],rfl,rfl⟩
   ·rintro ⟨s,hs,v,hv,rfl⟩
    rw [List.map_eq_nil_iff] at hv
    subst hv
    exact hs
 | cons a u ih =>
   change s'∈(projNFA M π).evalFrom ((projNFA M π).stepSet S a) u↔ _
   rw [ih]
   constructor
   ·rintro ⟨t,ht,v,rfl,hv⟩
    obtain ⟨s,hs,g,hg,rfl⟩:=(NFA.mem_stepSet).1 ht
    exact ⟨s,hs,g :: v,by simp [hg],hv⟩
   ·rintro ⟨s,hs,v,hv,rfl⟩
    cases v with
    | nil=>simp at hv
    | cons g v =>
      simp only [List.map_cons,List.cons.injEq] at hv
      exact ⟨M.step s g,(NFA.mem_stepSet).2 ⟨s,hs,g,hv.1,rfl⟩,v,hv.2,rfl⟩
theorem zz8n (M:DFA γ σ) (π:γ→ α) (u:List α):
  u∈(projNFA M π).accepts↔ ∃ v:List γ,v.map π=u∧ v∈ M.accepts:=by
 change (∃ S∈(projNFA M π).accept,S∈(projNFA M π).evalFrom {M.start} u)↔ _
 constructor
 ·rintro ⟨s',hs',hev⟩
  obtain ⟨s,hs,v,hv,rfl⟩:=(zz6b M π _ u s').1 hev
  rw [Set.mem_singleton_iff] at hs
  subst hs
  exact ⟨v,hv,(DFA.mem_accepts M).2 hs'⟩
 ·rintro ⟨v,hv,hacc⟩
  exact ⟨_,(DFA.mem_accepts M).1 hacc,
   (zz6b M π _ u _).2 ⟨M.start,rfl,v,hv,rfl⟩⟩
end Proj
theorem same_width_pure {d m:ℕ} (c:Fin d→ ℕ) (Q:Fin m→ Fin d→ ℕ) (μ:Fin m→ ℕ)
  (w:Fin d→ ℕ) (t:ℕ) (h:∀ i,(c i:ℤ)+ ∑ k,(Q k i:ℤ)* μ k=w i)
  (hw:∀ i,w i<2^ t):
  ∃ μ':Fin m→ ℕ,(∀ i,(c i:ℤ)+ ∑ k,(Q k i:ℤ)* μ' k=w i)∧ ∀ k,μ' k<2^ t:=by
 classical
 refine ⟨fun k=>if ∀ i,Q k i=0 then 0 else μ k,fun i=>?_,fun k=>?_⟩
 ·rw [← h i]
  congr 1
  refine Finset.sum_congr rfl fun k _=>?_
  dsimp only
  split_ifs with hk
  ·simp [hk i]
  ·rfl
 ·dsimp only
  split_ifs with hk
  ·exact Nat.two_pow_pos t
  ·push_neg at hk
   obtain ⟨i,hi⟩:=hk
   have hle:(Q k i:ℤ)* μ k≤ ∑ k',(Q k' i:ℤ)* μ k':=
    Finset.single_le_sum (f:=fun k'=>(Q k' i:ℤ)* μ k')
     (fun _ _=>mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ k)
   have hQ:(1:ℤ)≤ Q k i:=by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
   have hμ:(μ k:ℤ)≤(Q k i:ℤ)* μ k:=le_mul_of_one_le_left (Nat.cast_nonneg _) hQ
   have hwi:(w i:ℤ)<((2^ t:ℕ):ℤ):=Nat.cast_lt.2 (hw i)
   have hc:(0:ℤ)≤ c i:=Nat.cast_nonneg _
   have hfin:(μ k:ℤ)<((2^ t:ℕ):ℤ):=by linarith [h i]
   exact_mod_cast hfin
def InLin (d:ℕ) (l:List ℕ× List (List ℕ)) (w:Fin d→ ℕ):Prop:=
  ∃ μ:Fin l.2.length→ ℕ,
    ∀ i:Fin d,(l.1.getD i 0:ℤ)+ ∑ k,((l.2.get k).getD i 0:ℤ)* μ k=w i
def visible {m d:ℕ} (g:Bits (Fin m ⊕ Fin d)):Bits (Fin d):=g∘ Sum.inr
theorem zz1l {m d:ℕ} (v:List (Bits (Fin m ⊕ Fin d))):
  wordValue (v.map visible)=fun i=>wordValue v (.inr i):=
 zz8x Sum.inr v
def memberNFA (d:ℕ) (l:List ℕ× List (List ℕ)):
    NFA (Bits (Fin d)) (SourceState d [] l):=
  projNFA (sourceDFA d [] l) visible
theorem zz3c (d:ℕ) (l:List ℕ× List (List ℕ))
    (v:List (Bits (Fin l.2.length ⊕ Fin d))):
    v∈(sourceDFA d [] l).accepts ↔
      ∀ i:Fin d,(l.1.getD i 0:ℤ)+ ∑ k,((l.2.get k).getD i 0:ℤ)* wordValue v (.inl k) =
        wordValue v (.inr i):=by
  rw [zz33]
  simp only [srcConst,List.getD_nil,add_zero]
theorem zz9q (d:ℕ) (l:List ℕ× List (List ℕ)) (u:List (Bits (Fin d))):
  u∈(memberNFA d l).accepts↔ InLin d l (wordValue u):=by
 rw [memberNFA,zz8n]
 constructor
 ·rintro ⟨v,rfl,hv⟩
  rw [zz3c] at hv
  refine ⟨fun k=>wordValue v (.inl k),fun i=>?_⟩
  rw [hv i,zz1l]
 ·rintro ⟨μ,hμ⟩
  obtain ⟨μ',hμ',hlt⟩:=same_width_pure (fun i:Fin d=>l.1.getD i 0)
   (fun k i=>(l.2.get k).getD i 0) μ (wordValue u) u.length hμ (zz7n u)
  obtain ⟨v,hlen,hv⟩:=zz5w u.length (Sum.elim μ' (wordValue u)) fun x=>by
   cases x with
   | inl k=>exact hlt k
   | inr i=>exact zz7n u i
  have hmap:v.map visible=u:=by
   refine zz9h (by simp [hlen]) ?_
   rw [zz1l,hv]
   rfl
  refine ⟨v,hmap,(zz3c d l v).2 fun i=>?_⟩
  rw [hv]
  exact hμ' i
end Auto
end BvasReach
end
section
namespace BvasReach
namespace Auto
open scoped BigOperators
open Search
section Generic
variable {α β σ σ₁ σ₂:Type*}
def prodDFA (M₁:DFA α σ₁) (M₂:DFA α σ₂):DFA α (σ₁× σ₂) where
 step s a:=(M₁.step s.1 a,M₂.step s.2 a)
 start:=(M₁.start,M₂.start)
 accept:={s | s.1∈ M₁.accept∧ s.2∈ M₂.accept}
theorem prodDFA_evalFrom (M₁:DFA α σ₁) (M₂:DFA α σ₂) (s:σ₁× σ₂) (u:List α):
  (prodDFA M₁ M₂).evalFrom s u=(M₁.evalFrom s.1 u,M₂.evalFrom s.2 u):=by
 induction u generalizing s with
 | nil=>rfl
 | cons a u ih=>exact ih _
theorem zz8o (M₁:DFA α σ₁) (M₂:DFA α σ₂) (u:List α):
  u∈(prodDFA M₁ M₂).accepts↔ u∈ M₁.accepts∧ u∈ M₂.accepts:=by
 simp only [DFA.mem_accepts]
 change (prodDFA M₁ M₂).evalFrom (M₁.start,M₂.start) u∈ {s | s.1∈ M₁.accept∧ s.2∈ M₂.accept}↔ _
 rw [prodDFA_evalFrom]
 rfl
def comapDFA (f:β→ α) (M:DFA α σ):DFA β σ where
 step s b:=M.step s (f b)
 start:=M.start
 accept:=M.accept
theorem zz9z (f:β→ α) (M:DFA α σ) (s:σ) (u:List β):
  (comapDFA f M).evalFrom s u=M.evalFrom s (u.map f):=by
 induction u generalizing s with
 | nil=>rfl
 | cons a u ih=>exact ih _
theorem zz7y (f:β→ α) (M:DFA α σ) (u:List β):
  u∈(comapDFA f M).accepts↔ u.map f∈ M.accepts:=by
 simp only [DFA.mem_accepts]
 change (comapDFA f M).evalFrom M.start u∈ M.accept↔ _
 rw [zz9z]
 rfl
def complDFA (M:DFA α σ):DFA α σ where
 step:=M.step
 start:=M.start
 accept:=M.acceptᶜ
theorem zz7x (M:DFA α σ) (u:List α):
  u∈(complDFA M).accepts↔ u∉ M.accepts:=by
 simp only [DFA.mem_accepts]
 rfl
theorem zz9t [Fintype σ] (M:DFA α σ) (u:List α) (hu:u∈ M.accepts):
    ∃ v∈ M.accepts,v.length< Fintype.card σ:=by
  suffices H:∀ n,∀ u:List α,u.length=n→ u∈ M.accepts →
      ∃ v∈ M.accepts,v.length< Fintype.card σ from H _ u rfl hu
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro u hn hu
      by_cases hlt:u.length< Fintype.card σ
      · exact ⟨u,hu,hlt⟩
      · obtain ⟨a,b,c,rfl, -,hb,hsub⟩:=M.pumping_lemma hu (not_lt.1 hlt)
        have hac:a ++ c∈ M.accepts:=by
          apply hsub
          refine Language.mem_mul.2 ⟨a ++ [],Language.mem_mul.2
            ⟨a,Set.mem_singleton a,[],Language.nil_mem_kstar _,rfl⟩,c,Set.mem_singleton c,?_⟩
          simp
        have hb':=List.length_pos_iff.2 hb
        have hlen:(a ++ c).length< n:=by
          rw [← hn]
          simp only [List.length_append]
          omega
        exact ih _ hlen (a ++ c) rfl hac
end Generic
abbrev BadState (d:ℕ) (r:List ℤ) (l:List ℕ× List (List ℕ))
  (b:List (List ℕ× List (List ℕ))):=
 SourceState d r l× ∀ j:Fin b.length,Set (SourceState d [] (b.get j))
def badDFA (d:ℕ) (r:List ℤ) (l:List ℕ× List (List ℕ))
    (b:List (List ℕ× List (List ℕ))):
    DFA (Bits (Fin l.2.length ⊕ Fin d)) (BadState d r l b):=
  prodDFA (sourceDFA d r l)
    (comapDFA visible (piDFA fun j=>complDFA (memberNFA d (b.get j)).toDFA))
theorem zz51 (d:ℕ) (r:List ℤ) (l:List ℕ× List (List ℕ))
    (b:List (List ℕ× List (List ℕ))) (u:List (Bits (Fin l.2.length ⊕ Fin d))):
    u∈(badDFA d r l b).accepts ↔
      u∈(sourceDFA d r l).accepts ∧
        ∀ j:Fin b.length,¬ InLin d (b.get j) (fun i=>wordValue u (.inr i)):=by
  rw [badDFA,zz8o,zz7y,zz5t]
  refine and_congr Iff.rfl (forall_congr' fun j=>?_)
  rw [zz7x,NFA.toDFA_correct,zz9q,zz1l]
theorem card_badState (d:ℕ) (r:List ℤ) (l:List ℕ× List (List ℕ))
  (b:List (List ℕ× List (List ℕ))):
  Fintype.card (BadState d r l b)=stateBound d r l*2^ rhsStateBound d b:=by
 rw [Fintype.card_prod,zz6f,Fintype.card_pi]
 congr 1
 simp only [Fintype.card_set,zz6f]
 rw [Finset.prod_pow_eq_pow_sum,rhsStateBound,sum_fin_get b (fun l=>stateBound d [] l)]
theorem small_bad (d:ℕ) (r:List ℤ) (l:List ℕ× List (List ℕ))
    (b:List (List ℕ× List (List ℕ))) (x:Fin l.2.length ⊕ Fin d→ ℕ)
    (hsrc:∀ i:Fin d,srcConst r l i+ ∑ k,((l.2.get k).getD i 0:ℤ)* x (.inl k) =
      x (.inr i))
    (hnot:∀ j:Fin b.length,¬ InLin d (b.get j) (fun i=>x (.inr i))):
    ∃ x':Fin l.2.length ⊕ Fin d→ ℕ,
      (∀ i:Fin d,srcConst r l i+ ∑ k,((l.2.get k).getD i 0:ℤ)* x' (.inl k) =
        x' (.inr i)) ∧
      (∀ j:Fin b.length,¬ InLin d (b.get j) (fun i=>x' (.inr i))) ∧
      ∀ y,x' y< bound d r l b:=by
  obtain ⟨u,rfl⟩:=exists_word x
  have hu:u∈(badDFA d r l b).accepts:=
    (zz51 d r l b u).2 ⟨(zz33 d r l u).2 hsrc,hnot⟩
  obtain ⟨v,hv,hlen⟩:=zz9t _ u hu
  rw [card_badState] at hlen
  obtain ⟨hvs,hvn⟩:=(zz51 d r l b v).1 hv
  refine ⟨wordValue v,(zz33 d r l v).1 hvs,hvn,fun y=>?_⟩
  exact (zz7n v y).trans (Nat.pow_lt_pow_right (by decide) hlen)
end Auto
end BvasReach
end
section
namespace BvasReach
open BranchingVAS SemilinearCode
open scoped BigOperators
namespace Search
theorem zz27 (d:ℕ) (l:LinearCode) (coef:Fin l.2.length→ ℕ) (i:Fin d):
  ((evalLinear d l coef i:ℕ):ℤ) =
   (l.1.getD i 0:ℤ)+ ∑ k,((l.2.get k).getD i 0:ℤ)* coef k:=by
 simp only [evalLinear,periodAt,vecOfListN,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
  smul_eq_mul,Nat.cast_add,Nat.cast_sum,Nat.cast_mul]
 congr 1
 exact Finset.sum_congr rfl fun k _=>mul_comm _ _
theorem inLin_iff (d:ℕ) (l:LinearCode) (w:Fin d→ ℕ):
  Auto.InLin d l w↔ w∈ linearDenote d l:=by
 rw [zz07]
 refine exists_congr fun μ=>?_
 constructor
 ·intro h
  funext i
  have:=h i
  rw [← zz27] at this
  exact_mod_cast this
 ·rintro rfl i
  rw [zz27]
theorem zz3z (d:ℕ) (b:Code) (w:Fin d→ ℕ):
  w∈ denote d b↔ ∃ j:Fin b.length,Auto.InLin d (b.get j) w:=by
 constructor
 ·rintro ⟨l',hl',hw⟩
  obtain ⟨j,rfl⟩:=List.mem_iff_get.1 hl'
  exact ⟨j,(inLin_iff _ _ _).2 hw⟩
 ·rintro ⟨j,hj⟩
  exact ⟨_,List.mem_iff_get.2 ⟨j,rfl⟩,(inLin_iff _ _ _).1 hj⟩
theorem zz8j:SmallCounterexample:=by
 intro d r l b coef w hw hwb
 have hsrc:∀ i:Fin d,Auto.srcConst r l i +
   ∑ k,((l.2.get k).getD i 0:ℤ)*(Sum.elim coef w) (.inl k)=(Sum.elim coef w) (.inr i):=by
  intro i
  have h:=congrFun hw i
  change ((w i:ℕ):ℤ)=((evalLinear d l coef i:ℕ):ℤ)+ r.getD i 0 at h
  simp only [Sum.elim_inl,Sum.elim_inr]
  rw [h,zz27,Auto.srcConst]
  ring
 have hnot:∀ j:Fin b.length,¬ Auto.InLin d (b.get j) (fun i=>Sum.elim coef w (.inr i)):=
  fun j hj=>hwb ((zz3z d b w).2 ⟨j,hj⟩)
 obtain ⟨x',h1,h2,h3⟩:=Auto.small_bad d r l b _ hsrc hnot
 refine ⟨fun k=>x' (.inl k),fun i=>x' (.inr i),?_,?_,fun k=>h3 _,fun i=>h3 _⟩
 ·funext i
  change ((x' (.inr i):ℕ):ℤ) =
   ((evalLinear d l (fun k=>x' (.inl k)) i:ℕ):ℤ)+ r.getD i 0
  rw [zz27,← h1 i,Auto.srcConst]
  ring
 ·intro hmem
  obtain ⟨j,hj⟩:=(zz3z d b _).1 hmem
  exact h2 j hj
end Search
theorem zz22 (h:Theorem33):
  ComputablePred fun p:Σ d:ℕ,Bvas d×(Fin d→ ℤ)=>p.2.1.Reachable p.2.2:=
 zz30 Search.zz8j h
end BvasReach
end
section
namespace BvasReach.M4
open scoped BigOperators Pointwise
abbrev NVec (d:ℕ):=Fin d→ ℕ
abbrev ZVec (d:ℕ):=Fin d→ ℤ
variable {d:ℕ}
section Casts
def natToInt:NVec d →+ ZVec d where
 toFun x i:=(x i:ℤ)
 map_zero':=by
  funext i
  exact Nat.cast_zero
 map_add' x y:=by
  funext i
  exact Nat.cast_add (x i) (y i)
@[simp]
theorem zz0h (x:NVec d) (i:Fin d):
  natToInt x i=(x i:ℤ):=
 rfl
@[simp]
theorem zz68:
  natToInt (0:NVec d)=0:=
 map_zero natToInt
@[simp]
theorem zz0g (x y:NVec d):
  natToInt (x+ y)=natToInt x+ natToInt y:=
 map_add natToInt x y
theorem zz06:
  Function.Injective (natToInt:NVec d→ ZVec d):=by
 intro x y h
 funext i
 have hi:=congrFun h i
 change (x i:ℤ)=(y i:ℤ) at hi
 exact Int.ofNat.inj hi
@[simp]
theorem zz15 {x y:NVec d}:
  natToInt x=natToInt y↔ x=y:=
 ⟨fun h=>zz06 h,congrArg natToInt⟩
end Casts
section PeriodicOrder
variable {M:Type*} [AddCommMonoid M]
def PLe (P:AddSubmonoid M) (x y:M):Prop:=
 ∃ p∈ P,y=x+ p
def WQOOn {α:Type*} (S:Set α) (r:α→ α→ Prop):Prop:=
 WellQuasiOrdered (fun x y:S=>r x.val y.val)
def Cylindric (P:AddSubmonoid M) (S:Set M):Prop:=
 S+(P:Set M)⊆ S
def FinitaryCylindric (P:AddSubmonoid M) (S:Set M):Prop:=
 ∃ B:Finset M,S=(B:Set M)+(P:Set M)
theorem PLe.refl (P:AddSubmonoid M) (x:M):
  PLe P x x:=
 ⟨0,P.zero_mem,(add_zero x).symm⟩
theorem PLe.trans {P:AddSubmonoid M} {x y z:M}
  (hxy:PLe P x y) (hyz:PLe P y z):
  PLe P x z:=by
 rcases hxy with ⟨p,hp,hxy⟩
 rcases hyz with ⟨q,hq,hyz⟩
 refine ⟨p+ q,P.add_mem hp hq,?_⟩
 rw [hyz,hxy,add_assoc]
theorem PLe.add_left {P:AddSubmonoid M} {x y:M}
  (b:M) (hxy:PLe P x y):
  PLe P (b+ x) (b+ y):=by
 rcases hxy with ⟨p,hp,hxy⟩
 refine ⟨p,hp,?_⟩
 rw [hxy,add_assoc]
@[simp]
theorem pLe_zero_iff (P:AddSubmonoid M) (x:M):
  PLe P 0 x↔ x∈ P:=by
 constructor
 ·rintro ⟨p,hp,rfl⟩
  simpa only [zero_add] using hp
 ·intro hx
  exact ⟨x,hx,(zero_add x).symm⟩
theorem PLe.nat_le {P:AddSubmonoid (NVec d)} {x y:NVec d}
  (hxy:PLe P x y):
  x≤ y:=by
 rcases hxy with ⟨p,hp,rfl⟩
 intro i
 change x i≤ x i+ p i
 exact Nat.le_add_right _ _
end PeriodicOrder
section FiniteGeneration
variable {M:Type*} [AddCommMonoid M]
variable {ι:Type*} [Fintype ι]
def linearCombination (g:ι→ M):(ι→ ℕ) →+ M where
 toFun a := ∑ i,a i• g i
 map_zero':=by
  simp
 map_add' a b:=by
  change (∑ i,(a i+ b i)• g i) =
   (∑ i,a i• g i)+ ∑ i,b i• g i
  simp only [add_nsmul,Finset.sum_add_distrib]
@[simp]
theorem zz60 (g:ι→ M) (a:ι→ ℕ):
  linearCombination g a = ∑ i,a i• g i:=
 rfl
theorem zz0m (P:AddSubmonoid M)
  (g:ι→ M) (hg:∀ i,g i∈ P) (a:ι→ ℕ):
  linearCombination g a∈ P:=by
 change (∑ i,a i• g i)∈ P
 exact P.sum_mem (fun i _=>P.nsmul_mem (hg i) (a i))
theorem zz39 (g:ι→ M) (i:ι):
  ∃ a:ι→ ℕ,linearCombination g a=g i:=by
 classical
 refine ⟨fun j=>if j=i then 1 else 0,?_⟩
 change (∑ j,(if j=i then 1 else 0:ℕ)• g j)=g i
 calc
  (∑ j,(if j=i then 1 else 0:ℕ)• g j) =
    ∑ j,if j=i then g i else 0:=by
   apply Finset.sum_congr rfl
   intro j hj
   by_cases hji:j=i
   ·subst j
    simp
   ·simp [hji]
  _=g i:=by simp
theorem zz71 (g:ι→ M) (x:M):
    x∈ AddSubmonoid.closure (Set.range g) ↔
      ∃ a:ι→ ℕ,linearCombination g a=x:=by
  constructor
  · intro hx
    let R:AddSubmonoid M:=
      { carrier:=Set.range (linearCombination g)
        zero_mem':=⟨0,map_zero (linearCombination g)⟩
        add_mem':=by
          rintro u v ⟨a,rfl⟩ ⟨b,rfl⟩
          exact ⟨a+ b,map_add (linearCombination g) a b⟩ }
    have hgen:Set.range g⊆ R:=by
      rintro z ⟨i,rfl⟩
      exact zz39 g i
    have hle:AddSubmonoid.closure (Set.range g)≤ R:=
      AddSubmonoid.closure_le.mpr hgen
    exact hle hx
  · rintro ⟨a,rfl⟩
    exact zz0m
      (AddSubmonoid.closure (Set.range g)) g
      (fun i=>AddSubmonoid.subset_closure ⟨i,rfl⟩) a
theorem zz46 (P:AddSubmonoid M):
    P.FG ↔
      ∃ (k:ℕ) (g:Fin k→ M),
        AddSubmonoid.closure (Set.range g)=P:=by
  classical
  constructor
  · rintro ⟨B,hB⟩
    let e:Fin (Fintype.card ↥B) ≃ ↥B:=
      (Fintype.equivFin ↥B).symm
    let g:Fin (Fintype.card ↥B)→ M:=fun i=>(e i).val
    refine ⟨Fintype.card ↥B,g,?_⟩
    have hrange:Set.range g=(B:Set M):=by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        exact (e i).property
      · intro hx
        refine ⟨e.symm ⟨x,hx⟩,?_⟩
        simp [g]
    rw [hrange]
    exact hB
  · rintro ⟨k,g,hg⟩
    refine ⟨Finset.univ.image g,?_⟩
    have hrange:
        ((Finset.univ.image g:Finset M):Set M)=Set.range g:=by
      ext x
      simp
    rw [hrange]
    exact hg
theorem zz13 (P:AddSubmonoid M) (hP:P.FG):
    ∃ (k:ℕ) (g:Fin k→ M),
      (∀ i,g i∈ P) ∧
      ∀ x:M,x∈ P ↔
        ∃ a:NVec k,linearCombination g a=x:=by
  obtain ⟨k,g,hg⟩:=(zz46 P).mp hP
  refine ⟨k,g,?_,?_⟩
  · intro i
    rw [← hg]
    exact AddSubmonoid.subset_closure ⟨i,rfl⟩
  · intro x
    rw [← hg]
    exact zz71 g x
theorem nvec_wqo (d:ℕ):
  WellQuasiOrdered (fun x y:NVec d=>x≤ y):=
 WellQuasiOrdered.pi
  (fun _:Fin d =>
   (wellQuasiOrdered_le:
    WellQuasiOrdered (fun a b:ℕ=>a≤ b)))
theorem zz96 (P:AddSubmonoid M) (hP:P.FG):
    WQOOn (P:Set M) (PLe P):=by
  obtain ⟨k,g,hg,hrep⟩:=zz13 P hP
  let f:
      (fun a b:NVec k=>a≤ b) →r
        (fun x y:P=>PLe P x.val y.val):=
    ⟨fun a =>
        ⟨linearCombination g a,zz0m P g hg a⟩,
      by
        intro a b hab
        refine ⟨linearCombination g (b - a),
          zz0m P g hg (b - a),?_⟩
        change linearCombination g b =
          linearCombination g a+ linearCombination g (b - a)
        rw [← map_add]
        apply congrArg (linearCombination g)
        funext i
        change b i=a i+(b i - a i)
        simpa only [Nat.add_comm] using
          (Nat.sub_add_cancel (hab i)).symm⟩
  have hf:Function.Surjective f:=by
    intro x
    obtain ⟨a,ha⟩:=(hrep x.val).mp x.property
    refine ⟨a,?_⟩
    exact Subtype.ext ha
  exact (nvec_wqo k).of_surjective f hf
end FiniteGeneration
section NaturalConverse
def coordinateSum (x:NVec d):ℕ:=
 ∑ i,x i
@[simp]
theorem zz9d:
  coordinateSum (0:NVec d)=0:=by
 simp [coordinateSum]
@[simp]
theorem zz5y (x y:NVec d):
  coordinateSum (x+ y)=coordinateSum x+ coordinateSum y:=by
 change (∑ i,(x i+ y i))=(∑ i,x i)+ ∑ i,y i
 exact Finset.sum_add_distrib
theorem zz59 (x:NVec d):
  coordinateSum x=0↔ x=0:=by
 constructor
 ·intro hx
  funext i
  have hi:x i≤ coordinateSum x:=by
   exact Finset.single_le_sum
    (fun j _=>Nat.zero_le (x j)) (Finset.mem_univ i)
  rw [hx] at hi
  change x i=0
  exact le_antisymm hi (Nat.zero_le _)
 ·rintro rfl
  exact zz9d
theorem zz5x {x:NVec d} (hx:x≠0):
  0< coordinateSum x:=
 Nat.pos_of_ne_zero
  (fun h=>hx ((zz59 x).mp h))
theorem zz4s
  {P:AddSubmonoid (NVec d)} {x y:NVec d}
  (hxy:PLe P x y) (hne:x≠ y):
  coordinateSum x< coordinateSum y:=by
 rcases hxy with ⟨p,hp,rfl⟩
 have hp0:p≠0:=by
  intro hp0
  apply hne
  simp [hp0]
 have hpSum:=zz5x hp0
 rw [zz5y]
 linarith
def natMinimalNonzero (P:AddSubmonoid (NVec d)):Set (NVec d):=
 {x | x∈ P∧ x≠0 ∧
  ∀ y,y∈ P→ y≠0→ PLe P y x→ y=x}
theorem zz48
    (P:AddSubmonoid (NVec d)) {x:NVec d}
    (hx:x∈ P) (hx0:x≠0):
    ∃ m∈ natMinimalNonzero P,PLe P m x:=by
  classical
  let R:ℕ→ Prop:=fun n =>
    ∃ y:NVec d,
      y∈ P∧ y≠0∧ PLe P y x∧ coordinateSum y=n
  have hex:∃ n,R n:=
    ⟨coordinateSum x,x,hx,hx0,PLe.refl P x,rfl⟩
  obtain ⟨m,hmP,hm0,hmx,hmSum⟩:=Nat.find_spec hex
  refine ⟨m,⟨hmP,hm0,?_⟩,hmx⟩
  intro y hyP hy0 hym
  by_contra hyne
  have hlt:coordinateSum y< coordinateSum m:=
    zz4s hym hyne
  have hmin:Nat.find hex≤ coordinateSum y:=
    Nat.find_min' hex
      ⟨y,hyP,hy0,PLe.trans hym hmx,rfl⟩
  rw [hmSum] at hlt
  exact (Nat.not_lt_of_ge hmin) hlt
theorem zz5n
  (P:AddSubmonoid (NVec d))
  (hP:WQOOn (P:Set (NVec d)) (PLe P)):
  (natMinimalNonzero P).Finite:=by
 let A:Set P:={x | x.val∈ natMinimalNonzero P}
 have hanti:
   IsAntichain (fun x y:P=>PLe P x.val y.val) A:=by
  intro x hx y hy hne hxy
  apply hne
  apply Subtype.ext
  exact hy.2.2 x.val x.property hx.2.1 hxy
 have hA:A.Finite:=hanti.finite_of_wellQuasiOrdered hP
 apply (hA.image (fun x:P=>x.val)).subset
 intro x hx
 exact ⟨⟨x,hx.1⟩,hx,rfl⟩
theorem zz6k
    (P:AddSubmonoid (NVec d))
    (hP:WQOOn (P:Set (NVec d)) (PLe P)):
    P.FG:=by
  classical
  have hfinite:=zz5n P hP
  let B:Finset (NVec d):=hfinite.toFinset
  have hB:∀ x,x∈ B↔ x∈ natMinimalNonzero P:=by
    intro x
    simp [B]
  refine ⟨B,le_antisymm ?_ ?_⟩
  · apply AddSubmonoid.closure_le.mpr
    intro x hx
    exact ((hB x).mp hx).1
  · have hgen:
        ∀ n:ℕ,∀ x:NVec d,
          coordinateSum x=n →
          x∈ P →
          x∈ AddSubmonoid.closure (B:Set (NVec d)):=by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
          intro x hxn hx
          by_cases hx0:x=0
          · subst x
            exact (AddSubmonoid.closure (B:Set (NVec d))).zero_mem
          obtain ⟨m,hm,hmx⟩:=zz48 P hx hx0
          rcases hmx with ⟨p,hp,hxp⟩
          have hmPos:0< coordinateSum m:=
            zz5x hm.2.1
          have hsum:
              coordinateSum x=coordinateSum m+ coordinateSum p:=by
            rw [hxp,zz5y]
          have hpLt:coordinateSum p< n:=by
            linarith
          have hpGen:
              p∈ AddSubmonoid.closure (B:Set (NVec d)):=
            ih (coordinateSum p) hpLt p rfl hp
          have hmGen:
              m∈ AddSubmonoid.closure (B:Set (NVec d)):=
            AddSubmonoid.subset_closure ((hB m).mpr hm)
          rw [hxp]
          exact (AddSubmonoid.closure (B:Set (NVec d))).add_mem
            hmGen hpGen
    intro x hx
    exact hgen (coordinateSum x) x rfl hx
end NaturalConverse
section Orthants
def signFlip (s:Fin d→ Bool):ZVec d →+ ZVec d where
 toFun z i:=if s i then -z i else z i
 map_zero':=by
  funext i
  change (if s i then -(0:ℤ) else 0)=0
  cases s i <;> simp
 map_add' x y:=by
  funext i
  change (if s i then -(x i+ y i) else x i+ y i) =
   (if s i then -x i else x i) +
    (if s i then -y i else y i)
  cases s i <;> simp [add_comm]
@[simp]
theorem signFlip_apply (s:Fin d→ Bool) (z:ZVec d) (i:Fin d):
  signFlip s z i=if s i then -z i else z i:=
 rfl
@[simp]
theorem signFlip_signFlip (s:Fin d→ Bool) (z:ZVec d):
  signFlip s (signFlip s z)=z:=by
 funext i
 cases hs:s i <;> simp [signFlip_apply,hs]
def orthantMap (s:Fin d→ Bool):NVec d →+ ZVec d:=
 (signFlip s).comp natToInt
@[simp]
theorem orthantMap_apply (s:Fin d→ Bool) (x:NVec d) (i:Fin d):
  orthantMap s x i=if s i then -(x i:ℤ) else (x i:ℤ):=
 rfl
def orthantMonoid (P:AddSubmonoid (ZVec d))
    (s:Fin d→ Bool):AddSubmonoid (NVec d):=
  P.comap (orthantMap s)
@[simp]
theorem mem_orthantMonoid
  (P:AddSubmonoid (ZVec d)) (s:Fin d→ Bool) (x:NVec d):
  x∈ orthantMonoid P s↔ signFlip s (natToInt x)∈ P:=
 Iff.rfl
theorem orthant_pLe_iff
  (P:AddSubmonoid (ZVec d))
  (s:Fin d→ Bool)
  (x y:NVec d):
  PLe (orthantMonoid P s) x y ↔
   x≤ y ∧
   PLe P (signFlip s (natToInt x)) (signFlip s (natToInt y)):=by
 change PLe (orthantMonoid P s) x y ↔
  x≤ y∧ PLe P (orthantMap s x) (orthantMap s y)
 constructor
 ·intro hxy
  refine ⟨hxy.nat_le,?_⟩
  rcases hxy with ⟨p,hp,hxy⟩
  refine ⟨orthantMap s p,hp,?_⟩
  rw [hxy,map_add]
 ·rintro ⟨hxy,q,hq,heq⟩
  let p:NVec d:=y - x
  have hdecomp:y=x+ p:=by
   funext i
   change y i=x i+(y i - x i)
   simpa only [Nat.add_comm] using
    (Nat.sub_add_cancel (hxy i)).symm
  have hh:
    orthantMap s x+ orthantMap s p =
     orthantMap s x+ q:=by
   calc
    orthantMap s x+ orthantMap s p =
      orthantMap s (x+ p):=(map_add (orthantMap s) x p).symm
    _=orthantMap s y:=congrArg (orthantMap s) hdecomp.symm
    _=orthantMap s x+ q:=heq
  have hpmap:orthantMap s p=q:=add_left_cancel hh
  refine ⟨p,?_,hdecomp⟩
  change orthantMap s p∈ P
  rw [hpmap]
  exact hq
theorem orthant_wqo
  {P:AddSubmonoid (ZVec d)}
  (hP:WQOOn (P:Set (ZVec d)) (PLe P))
  (s:Fin d→ Bool):
  WQOOn
   (orthantMonoid P s:Set (NVec d))
   (PLe (orthantMonoid P s)):=by
 have hprod:
   WellQuasiOrdered
    (fun a b:NVec d× P =>
     a.1≤ b.1∧ PLe P a.2.val b.2.val):=
  (nvec_wqo d).prod hP
 intro f
 let F:ℕ→ NVec d× P:=fun n =>
  ((f n).val,⟨orthantMap s (f n).val,(f n).property⟩)
 obtain ⟨m,n,hmn,hle,hperiod⟩:=hprod F
 refine ⟨m,n,hmn,?_⟩
 apply (orthant_pLe_iff P s (f m).val (f n).val).mpr
 exact ⟨hle,hperiod⟩
theorem zz3n (z:ZVec d):
  ∃ (s:Fin d→ Bool) (x:NVec d),orthantMap s x=z:=by
 let s:Fin d→ Bool:=fun i =>
  match z i with
  | Int.ofNat _=>false
  | Int.negSucc _=>true
 let x:NVec d:=fun i =>
  match z i with
  | Int.ofNat n=>n
  | Int.negSucc n=>n+1
 refine ⟨s,x,?_⟩
 funext i
 change (if s i then -(x i:ℤ) else (x i:ℤ))=z i
 cases hzi:z i <;> simp only [s,x,hzi] <;> rfl
end Orthants
section IntegerConverse
theorem zz97
  (P:AddSubmonoid (ZVec d))
  (hP:WQOOn (P:Set (ZVec d)) (PLe P)):
  P.FG:=by
 classical
 have horthant:∀ s:Fin d→ Bool,(orthantMonoid P s).FG:=by
  intro s
  exact zz6k (orthantMonoid P s) (orthant_wqo hP s)
 let G:(Fin d→ Bool)→ Finset (NVec d):=
  fun s=>Classical.choose (horthant s)
 have hG:∀ s,
   AddSubmonoid.closure (G s:Set (NVec d))=orthantMonoid P s:=by
  intro s
  exact Classical.choose_spec (horthant s)
 let B:Finset (ZVec d):=
  Finset.univ.biUnion (fun s:Fin d→ Bool =>
   (G s).image (orthantMap s))
 have hBmem (s:Fin d→ Bool) (x:NVec d) (hx:x∈ G s):
   orthantMap s x∈ B:=by
  apply Finset.mem_biUnion.mpr
  exact ⟨s,Finset.mem_univ s,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩
 have hBsub:(B:Set (ZVec d))⊆ P:=by
  intro z hz
  obtain ⟨s,hs,hzs⟩:=Finset.mem_biUnion.mp hz
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hzs
  have hxcl:x∈ AddSubmonoid.closure (G s:Set (NVec d)):=
   AddSubmonoid.subset_closure hx
  rw [hG s] at hxcl
  exact hxcl
 let R:AddSubmonoid (ZVec d):=
  AddSubmonoid.closure (B:Set (ZVec d))
 have hmap (s:Fin d→ Bool):
   orthantMonoid P s≤ R.comap (orthantMap s):=by
  rw [← hG s]
  apply AddSubmonoid.closure_le.mpr
  intro x hx
  change orthantMap s x∈ R
  exact AddSubmonoid.subset_closure (hBmem s x hx)
 refine ⟨B,le_antisymm (AddSubmonoid.closure_le.mpr hBsub) ?_⟩
 intro z hz
 obtain ⟨s,x,hxz⟩:=zz3n z
 have hx:x∈ orthantMonoid P s:=by
  change orthantMap s x∈ P
  rw [hxz]
  exact hz
 have hxr:orthantMap s x∈ R:=hmap s hx
 rw [hxz] at hxr
 exact hxr
end IntegerConverse
section FiniteBases
variable {α:Type*} {r:α→ α→ Prop}
theorem WQOOn.mono {S T:Set α}
  (hS:WQOOn S r) (hTS:T⊆ S):
  WQOOn T r:=by
 intro f
 obtain ⟨m,n,hmn,hrel⟩:=
  hS (fun n=>⟨(f n).val,hTS (f n).property⟩)
 exact ⟨m,n,hmn,hrel⟩
theorem zz0e (h:WellQuasiOrdered r):
  ∃ B:Finset α,∀ x:α,∃ b∈ B,r b x:=by
 classical
 by_contra hnone
 have hstep:∀ B:Finset α,∃ x:α,∀ b∈ B,¬ r b x:=by
  intro B
  by_contra hbad
  apply hnone
  refine ⟨B,?_⟩
  intro x
  by_contra hx
  apply hbad
  refine ⟨x,?_⟩
  intro b hb hbx
  exact hx ⟨b,hb,hbx⟩
 let pick:Finset α→ α:=fun B=>Classical.choose (hstep B)
 have hpick (B:Finset α):
   ∀ b∈ B,¬ r b (pick B):=
  Classical.choose_spec (hstep B)
 let A:ℕ→ Finset α:=
  Nat.rec ∅ (fun _ B=>insert (pick B) B)
 have hsucc (n:ℕ):A n⊆ A (n+1):=by
  change A n⊆ insert (pick (A n)) (A n)
  exact Finset.subset_insert _ _
 have hmono:Monotone A:=by
  exact monotone_nat_of_le_succ hsucc
 obtain ⟨m,n,hmn,hrel⟩:=h (fun n=>pick (A n))
 have hm:pick (A m)∈ A (m+1):=by
  change pick (A m)∈ insert (pick (A m)) (A m)
  exact Finset.mem_insert_self _ _
 have hmem:pick (A m)∈ A n:=
  hmono (Nat.succ_le_of_lt hmn) hm
 exact hpick (A n) (pick (A m)) hmem hrel
theorem zz4v
    {S T:Set α} (hS:WQOOn S r) (hTS:T⊆ S):
    ∃ B:Finset α,
      (B:Set α)⊆ T ∧
      ∀ x∈ T,∃ b∈ B,r b x:=by
  classical
  obtain ⟨C,hC⟩:=
    zz0e (hS.mono hTS)
  refine ⟨C.image Subtype.val,?_,?_⟩
  · intro x hx
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hx
    exact b.property
  · intro x hx
    obtain ⟨b,hb,hbx⟩:=hC ⟨x,hx⟩
    exact ⟨b.val,Finset.mem_image.mpr ⟨b,hb,rfl⟩,hbx⟩
end FiniteBases
section CylindricSets
variable {M:Type*} [AddCommMonoid M]
variable {Q:AddSubmonoid M} {S T:Set M}
theorem FinitaryCylindric.cylindric
  (hS:FinitaryCylindric Q S):
  Cylindric Q S:=by
 rcases hS with ⟨B,rfl⟩
 rintro x ⟨y,hy,q,hq,rfl⟩
 rcases hy with ⟨b,hb,p,hp,rfl⟩
 exact ⟨b,hb,p+ q,Q.add_mem hp hq,(add_assoc b p q).symm⟩
theorem FinitaryCylindric.wqo
    (hS:FinitaryCylindric Q S) (hQ:Q.FG):
    WQOOn S (PLe Q):=by
  classical
  rcases hS with ⟨B,rfl⟩
  letI:IsPreorder ↥B (@Eq ↥B):=
    { refl:=fun _=>rfl
      trans:=fun _ _ _ h₁ h₂=>h₁.trans h₂ }
  letI:Std.Refl (@Eq ↥B):=⟨fun _=>rfl⟩
  have hB:WellQuasiOrdered (@Eq ↥B):=
    Finite.wellQuasiOrdered _
  have hQw:WellQuasiOrdered (fun p q:Q=>PLe Q p.val q.val):=
    zz96 Q hQ
  let f : ↥B× Q→((B:Set M)+(Q:Set M)):=
    fun t =>
      ⟨t.1.val+ t.2.val,
        ⟨t.1.val,t.1.property,t.2.val,t.2.property,rfl⟩⟩
  have hf:Function.Surjective f:=by
    rintro ⟨x,hx⟩
    rcases hx with ⟨b,hb,p,hp,hbp⟩
    refine ⟨(⟨b,hb⟩,⟨p,hp⟩),?_⟩
    exact Subtype.ext hbp
  let F:
      (fun a b : ↥B× Q =>
        a.1=b.1∧ PLe Q a.2.val b.2.val) →r
      (fun x y:((B:Set M)+(Q:Set M)) =>
        PLe Q x.val y.val):=
    ⟨f,by
      intro a b hab
      have hbase:a.1.val=b.1.val:=
        congrArg Subtype.val hab.1
      change PLe Q (a.1.val+ a.2.val) (b.1.val+ b.2.val)
      rw [← hbase]
      exact PLe.add_left a.1.val hab.2⟩
  exact (hB.prod hQw).of_surjective F hf
theorem zz20
  (Q:AddSubmonoid M)
  (hQ:Q.FG) (S:Set M)
  (hS:Cylindric Q S):
  FinitaryCylindric Q S↔ WQOOn S (PLe Q):=by
 constructor
 ·intro h
  exact h.wqo hQ
 ·intro h
  obtain ⟨B,hBS,hcover⟩:=
   zz4v h (Set.Subset.refl S)
  refine ⟨B,?_⟩
  apply Set.Subset.antisymm
  ·intro x hx
   obtain ⟨b,hb,p,hp,hxp⟩:=hcover x hx
   exact ⟨b,hb,p,hp,hxp.symm⟩
  ·rintro x ⟨b,hb,p,hp,rfl⟩
   exact hS ⟨b,hBS hb,p,hp,rfl⟩
theorem zz1i
  (hQ:Q.FG)
  (hS:Cylindric Q S)
  (hT:FinitaryCylindric Q T)
  (hST:S⊆ T):
  FinitaryCylindric Q S:=
 (zz20 Q hQ S hS).mpr
  ((hT.wqo hQ).mono hST)
theorem zz0w
  (hQ:Q.FG) (hS:FinitaryCylindric Q S):
  IsSemilinearSet S:=by
 rcases hS with ⟨B,rfl⟩
 exact
  (IsSemilinearSet.of_finite B.finite_toSet).add
   (IsSemilinearSet.of_fg hQ)
end CylindricSets
section VectorSemilinearity
end VectorSemilinearity
end BvasReach.M4
end
section
namespace BvasReach.M4
open BranchingVAS
variable {d:ℕ}
section Vectors
theorem toZ_injective:
  Function.Injective (BvasReach.toZ:NVec d→ ZVec d):=by
 intro x y h
 funext i
 have hi:=congrFun h i
 change (x i:ℤ)=(y i:ℤ) at hi
 exact_mod_cast hi
@[simp]
theorem toN_toZ (x:NVec d):
  BvasReach.toN (BvasReach.toZ x)=x:=by
 funext i
 simp [BvasReach.toN,BvasReach.toZ]
theorem toZ_nonneg (x:NVec d):
  0≤ BvasReach.toZ x:=by
 intro i
 change (0:ℤ)≤(x i:ℤ)
 exact_mod_cast Nat.zero_le (x i)
@[simp]
theorem toZ_add (x y:NVec d):
  BvasReach.toZ (x+ y) =
   BvasReach.toZ x+ BvasReach.toZ y:=by
 funext i
 simp [BvasReach.toZ]
theorem zz5f {v w:NVec d} {r:ZVec d}
  (h:BvasReach.toZ w=BvasReach.toZ v+ r)
  (a:NVec d):
  BvasReach.toZ (w+ a)=BvasReach.toZ (v+ a)+ r:=by
 simp only [toZ_add]
 rw [h]
 abel
theorem zz4n {v₁ v₂ w:NVec d} {r:ZVec d}
  (h:BvasReach.toZ w =
   BvasReach.toZ v₁+ BvasReach.toZ v₂+ r)
  (a₁ a₂:NVec d):
  BvasReach.toZ (w+(a₁+ a₂)) =
   BvasReach.toZ (v₁+ a₁) +
    BvasReach.toZ (v₂+ a₂)+ r:=by
 simp only [toZ_add]
 rw [h]
 abel
end Vectors
section SourcePredicates
def LeavesIn (X:Set (NVec d)) (xs:List (NVec d)):Prop:=
 ∀ x∈ xs,x∈ X
def LeavesHit (X:Set (NVec d)) (xs:List (NVec d)):Prop:=
 ∃ x∈ xs,x∈ X
@[simp]
theorem leavesIn_nil (X:Set (NVec d)):
  LeavesIn X []:=by
 simp [LeavesIn]
@[simp]
theorem zz1z (X:Set (NVec d)) (x:NVec d)
  (xs:List (NVec d)):
  LeavesIn X (x :: xs)↔ x∈ X∧ LeavesIn X xs:=by
 simp [LeavesIn,or_imp,forall_and]
@[simp]
theorem zz01 (X:Set (NVec d)) (x:NVec d):
  LeavesIn X [x]↔ x∈ X:=by
 simp
@[simp]
theorem zz00 (X:Set (NVec d))
  (xs ys:List (NVec d)):
  LeavesIn X (xs ++ ys)↔ LeavesIn X xs∧ LeavesIn X ys:=by
 simp [LeavesIn,or_imp,forall_and]
@[simp]
theorem leavesHit_nil (X:Set (NVec d)):
  ¬ LeavesHit X []:=by
 simp [LeavesHit]
@[simp]
theorem leavesHit_cons (X:Set (NVec d)) (x:NVec d)
  (xs:List (NVec d)):
  LeavesHit X (x :: xs)↔ x∈ X∨ LeavesHit X xs:=by
 simp [LeavesHit,or_and_right,exists_or]
@[simp]
theorem zz17 (X:Set (NVec d)) (x:NVec d):
  LeavesHit X [x]↔ x∈ X:=by
 simp
@[simp]
theorem zz26 (X:Set (NVec d))
  (xs ys:List (NVec d)):
  LeavesHit X (xs ++ ys)↔ LeavesHit X xs∨ LeavesHit X ys:=by
 simp [LeavesHit,or_and_right,exists_or]
theorem LeavesIn.mono {X Y:Set (NVec d)} {xs:List (NVec d)}
  (h:LeavesIn X xs) (hXY:X⊆ Y):
  LeavesIn Y xs:=by
 intro x hx
 exact hXY (h x hx)
theorem LeavesHit.mono {X Y:Set (NVec d)} {xs:List (NVec d)}
  (h:LeavesHit X xs) (hXY:X⊆ Y):
  LeavesHit Y xs:=by
 obtain ⟨x,hx,hX⟩:=h
 exact ⟨x,hx,hXY hX⟩
theorem LeavesIn.zz7o {X Y:Set (NVec d)}
  {xs:List (NVec d)}
  (h:LeavesIn (X∪ Y) xs) (hn:¬ LeavesHit X xs):
  LeavesIn Y xs:=by
 intro x hx
 rcases h x hx with hX | hY
 ·exact False.elim (hn ⟨x,hx,hX⟩)
 ·exact hY
def OneSource (X I:Set (NVec d)):List (NVec d)→ Prop
  | []=>False
  | x :: xs =>
      (x∈ X∧ LeavesIn I xs) ∨
        (x∈ I∧ OneSource X I xs)
@[simp]
theorem oneSource_nil (X I:Set (NVec d)):
  ¬ OneSource X I []:=by
 simp [OneSource]
@[simp]
theorem zz4g (X I:Set (NVec d)) (x:NVec d):
  OneSource X I [x]↔ x∈ X:=by
 simp [OneSource]
theorem zz6d (X I:Set (NVec d))
  (xs ys:List (NVec d)):
  OneSource X I (xs ++ ys) ↔
   (OneSource X I xs∧ LeavesIn I ys) ∨
    (LeavesIn I xs∧ OneSource X I ys):=by
 induction xs with
 | nil =>
   simp [OneSource]
 | cons x xs ih =>
   simp only [List.cons_append,OneSource,zz00,
    zz1z,ih]
   tauto
theorem zz0s (X I:Set (NVec d))
    (xs:List (NVec d)):
    OneSource X I xs ↔
      ∃ pre x post,
        xs=pre ++ x :: post ∧
          x∈ X∧ LeavesIn I pre∧ LeavesIn I post:=by
  induction xs with
  | nil =>
      constructor
      · intro h
        exact False.elim h
      · rintro ⟨pre,x,post,h,_,_,_⟩
        cases pre <;> simp at h
  | cons c cs ih =>
      constructor
      · intro h
        rcases h with ⟨hc,hcs⟩ | ⟨hc,hcs⟩
        · exact ⟨[],c,cs,rfl,hc,leavesIn_nil I,hcs⟩
        · obtain ⟨pre,x,post,heq,hx,hpre,hpost⟩:=ih.mp hcs
          refine ⟨c :: pre,x,post,?_,hx,?_,hpost⟩
          · simpa only [List.cons_append] using
              congrArg (List.cons c) heq
          · exact (zz1z I c pre).mpr ⟨hc,hpre⟩
      · rintro ⟨pre,x,post,heq,hx,hpre,hpost⟩
        cases pre with
        | nil =>
            have hh:c=x∧ cs=post:=List.cons.inj heq
            rcases hh with ⟨rfl,rfl⟩
            exact Or.inl ⟨hx,hpost⟩
        | cons a pre =>
            have hh:c=a∧ cs=pre ++ x :: post:=
              List.cons.inj heq
            rcases hh with ⟨rfl,htail⟩
            obtain ⟨ha,hpre'⟩:=(zz1z I _ pre).mp hpre
            exact Or.inr
              ⟨ha,ih.mpr ⟨pre,x,post,htail,hx,hpre',hpost⟩⟩
theorem OneSource.mono {X X' I I':Set (NVec d)}
  {xs:List (NVec d)}
  (h:OneSource X I xs) (hX:X⊆ X') (hI:I⊆ I'):
  OneSource X' I' xs:=by
 obtain ⟨pre,x,post,heq,hx,hpre,hpost⟩:=
  (zz0s X I xs).mp h
 exact (zz0s X' I' xs).mpr
  ⟨pre,x,post,heq,hX hx,
   LeavesIn.mono hpre hI,LeavesIn.mono hpost hI⟩
theorem zz4f (X I:Set (NVec d))
  (xs:List (NVec d)):
  OneSource X (X∪ I) xs ↔
   LeavesIn (X∪ I) xs∧ LeavesHit X xs:=by
 induction xs with
 | nil =>
   simp [OneSource]
 | cons x xs ih =>
   simp only [OneSource,zz1z,leavesHit_cons,
    ih,Set.mem_union]
   tauto
end SourcePredicates
section Runs
def Initial (b:Bvas d):Set (NVec d):=
 {x | BvasReach.toZ x∈ b.1}
theorem zz8d (b:Bvas d):(Initial b).Finite:=by
 have hfin:Set.Finite {z:ZVec d | z∈ b.1}:=
  b.1.finite_toSet
 apply (hfin.image BvasReach.toN).subset
 intro x hx
 exact ⟨BvasReach.toZ x,hx,toN_toZ x⟩
inductive Derivation (b:Bvas d):NVec d→ Type
 | leaf (c:NVec d):Derivation b c
 | unary {v w:NVec d}
   (r:ZVec d) (hr:r∈ b.unaryRules)
   (ρ:Derivation b v)
   (hw:BvasReach.toZ w=BvasReach.toZ v+ r):
   Derivation b w
 | binary {v₁ v₂ w:NVec d}
   (r:ZVec d) (hr:r∈ b.binaryRules)
   (ρ₁:Derivation b v₁)
   (ρ₂:Derivation b v₂)
   (hw:BvasReach.toZ w =
    BvasReach.toZ v₁+ BvasReach.toZ v₂+ r):
   Derivation b w
variable {b:Bvas d}
def Derivation.src:
    {x:NVec d}→ Derivation b x→ List (NVec d)
  | _, .leaf c=>[c]
  | _, .unary _ _ ρ _=>ρ.src
  | _, .binary _ _ ρ₁ ρ₂ _=>ρ₁.src ++ ρ₂.src
theorem Derivation.exists_leaf {x:NVec d} (ρ:Derivation b x):
  ∃ c,c∈ ρ.src:=by
 induction ρ with
 | leaf c =>
   exact ⟨c,by simp [Derivation.src]⟩
 | unary r hr ρ hw ih =>
   exact ih
 | binary r hr ρ₁ ρ₂ hw ih₁ ih₂ =>
   obtain ⟨c,hc⟩:=ih₁
   exact ⟨c,List.mem_append.mpr (Or.inl hc)⟩
abbrev Run (b:Bvas d):=Σ x:NVec d,Derivation b x
def Run.src (ρ:Run b):List (NVec d):=
 ρ.2.src
def Run.tgt (ρ:Run b):NVec d:=
 ρ.1
def Initialized (ρ:Run b):Prop:=
 LeavesIn (Initial b) ρ.src
abbrev IRun (b:Bvas d):={ρ:Run b // Initialized ρ}
theorem Derivation.reachable {x:NVec d} (ρ:Derivation b x):
  LeavesIn (Initial b) ρ.src →
   b.Reachable (BvasReach.toZ x):=by
 induction ρ with
 | leaf c =>
   intro h
   have hc:c∈ Initial b:=by
    simpa only [Derivation.src,zz01] using h
   exact .base hc (toZ_nonneg c)
 | @unary v w r hr ρ hw ih =>
   intro h
   exact .unary (ih h) hr (toZ_nonneg w) hw
 | @binary v₁ v₂ w r hr ρ₁ ρ₂ hw ih₁ ih₂ =>
   intro h
   obtain ⟨h₁,h₂⟩:=
    (zz00 (Initial b) ρ₁.src ρ₂.src).mp h
   exact .binary (ih₁ h₁) (ih₂ h₂) hr (toZ_nonneg w) hw
theorem zz5m {z:ZVec d} (h:b.Reachable z):
    ∃ x:NVec d,∃ ρ:Derivation b x,
      BvasReach.toZ x=z∧ LeavesIn (Initial b) ρ.src:=by
  induction h with
  | @base v hmem hcfg =>
      refine ⟨BvasReach.toN v, .leaf (BvasReach.toN v),
        BvasReach.toZ_toN hcfg,?_⟩
      change LeavesIn (Initial b) [BvasReach.toN v]
      apply (zz01 _ _).mpr
      change BvasReach.toZ (BvasReach.toN v)∈ b.1
      rw [BvasReach.toZ_toN hcfg]
      exact hmem
  | @unary v r w hv hr hcfg hw ih =>
      obtain ⟨x,ρ,hx,hρ⟩:=ih
      have heq:
          BvasReach.toZ (BvasReach.toN w) =
            BvasReach.toZ x+ r:=by
        rw [BvasReach.toZ_toN hcfg,hx]
        exact hw
      exact ⟨BvasReach.toN w, .unary r hr ρ heq,
        BvasReach.toZ_toN hcfg,hρ⟩
  | @binary v₁ v₂ r w hv₁ hv₂ hr hcfg hw ih₁ ih₂ =>
      obtain ⟨x₁,ρ₁,hx₁,hρ₁⟩:=ih₁
      obtain ⟨x₂,ρ₂,hx₂,hρ₂⟩:=ih₂
      have heq:
          BvasReach.toZ (BvasReach.toN w) =
            BvasReach.toZ x₁+ BvasReach.toZ x₂+ r:=by
        rw [BvasReach.toZ_toN hcfg,hx₁,hx₂]
        exact hw
      refine ⟨BvasReach.toN w, .binary r hr ρ₁ ρ₂ heq,
        BvasReach.toZ_toN hcfg,?_⟩
      exact (zz00 _ _ _).mpr ⟨hρ₁,hρ₂⟩
theorem reachable_iff_irun {x:NVec d}:
  b.Reachable (BvasReach.toZ x) ↔
   ∃ ρ:IRun b,ρ.val.tgt=x:=by
 constructor
 ·intro h
  obtain ⟨y,ρ,hy,hρ⟩:=zz5m h
  refine ⟨⟨⟨y,ρ⟩,hρ⟩,?_⟩
  exact toZ_injective hy
 ·rintro ⟨ρ,ht⟩
  have h:=ρ.val.2.reachable ρ.property
  change b.Reachable (BvasReach.toZ ρ.val.tgt) at h
  simpa only [ht] using h
end Runs
section Grafting
variable {b:Bvas d}
def Derivation.Replacements:
    {x:NVec d}→ Derivation b x→ Type
  | _, .leaf c=>Derivation b c
  | _, .unary _ _ ρ _=>ρ.Replacements
  | _, .binary _ _ ρ₁ ρ₂ _=>ρ₁.Replacements× ρ₂.Replacements
def Derivation.graft:
    {x:NVec d}→(ρ:Derivation b x) →
      ρ.Replacements→ Derivation b x
  | _, .leaf _,σ=>σ
  | _, .unary r hr ρ hw,s =>
      .unary r hr (ρ.graft s) hw
  | _, .binary r hr ρ₁ ρ₂ hw,s =>
      .binary r hr (ρ₁.graft s.1) (ρ₂.graft s.2) hw
theorem Derivation.graft_exists
    {P Q R:Set (NVec d)} {x:NVec d} (ρ:Derivation b x):
    (∀ c∈ ρ.src,∃ σ:Derivation b c,
      LeavesIn Q σ.src∧(c∈ P→ LeavesHit R σ.src)) →
    ∃ s:ρ.Replacements,
      LeavesIn Q (ρ.graft s).src ∧
        (LeavesHit P ρ.src→ LeavesHit R (ρ.graft s).src):=by
  induction ρ with
  | leaf c =>
      intro h
      obtain ⟨σ,hσ,hmark⟩:=h c (by simp [Derivation.src])
      refine ⟨σ,hσ,?_⟩
      intro hp
      apply hmark
      simpa only [Derivation.src,zz17] using hp
  | unary r hr ρ hw ih =>
      intro h
      exact ih h
  | binary r hr ρ₁ ρ₂ hw ih₁ ih₂ =>
      intro h
      have h₁:
          ∀ c∈ ρ₁.src,∃ σ:Derivation b c,
            LeavesIn Q σ.src∧(c∈ P→ LeavesHit R σ.src):=by
        intro c hc
        exact h c (List.mem_append.mpr (Or.inl hc))
      have h₂:
          ∀ c∈ ρ₂.src,∃ σ:Derivation b c,
            LeavesIn Q σ.src∧(c∈ P→ LeavesHit R σ.src):=by
        intro c hc
        exact h c (List.mem_append.mpr (Or.inr hc))
      obtain ⟨s₁,hs₁,hm₁⟩:=ih₁ h₁
      obtain ⟨s₂,hs₂,hm₂⟩:=ih₂ h₂
      refine ⟨(s₁,s₂),?_,?_⟩
      · exact (zz00 _ _ _).mpr ⟨hs₁,hs₂⟩
      · intro hm
        rcases (zz26 _ _ _).mp hm with hm | hm
        · exact (zz26 _ _ _).mpr (Or.inl (hm₁ hm))
        · exact (zz26 _ _ _).mpr (Or.inr (hm₂ hm))
theorem Derivation.substitute
    {P Q R:Set (NVec d)} {x:NVec d} (ρ:Derivation b x)
    (h:∀ c∈ ρ.src,∃ σ:Derivation b c,
      LeavesIn Q σ.src∧(c∈ P→ LeavesHit R σ.src)):
    ∃ σ:Derivation b x,
      LeavesIn Q σ.src ∧
        (LeavesHit P ρ.src→ LeavesHit R σ.src):=by
  obtain ⟨s,hs,hm⟩:=ρ.graft_exists h
  exact ⟨ρ.graft s,hs,hm⟩
end Grafting
section Raising
variable {b:Bvas d}
end Raising
section ReachabilitySets
def ReachAll (b:Bvas d) (X:Set (NVec d)):Set (NVec d):=
 {x | ∃ ρ:Derivation b x,LeavesIn X ρ.src}
def ReachOne (b:Bvas d) (X I:Set (NVec d)):Set (NVec d):=
 {x | ∃ ρ:Derivation b x,OneSource X I ρ.src}
def ReachMany (b:Bvas d) (X I:Set (NVec d)):Set (NVec d):=
 {x | ∃ ρ:Derivation b x,
  LeavesIn (X∪ I) ρ.src∧ LeavesHit X ρ.src}
def ReachSet (b:Bvas d):Set (NVec d):=
 ReachAll b (Initial b)
variable {b:Bvas d}
variable {X X' Y Y' I:Set (NVec d)}
theorem zz4l (b:Bvas d) (X:Set (NVec d)):
  X⊆ ReachAll b X:=by
 intro x hx
 exact ⟨.leaf x,(zz01 X x).mpr hx⟩
theorem subset_reachOne (b:Bvas d) (X I:Set (NVec d)):
  X⊆ ReachOne b X I:=by
 intro x hx
 exact ⟨.leaf x,(zz4g X I x).mpr hx⟩
theorem zzaj (b:Bvas d) (X I:Set (NVec d)):
  X⊆ ReachMany b X I:=by
 intro x hx
 refine ⟨.leaf x,?_,?_⟩
 ·exact (zz01 _ _).mpr (Or.inl hx)
 ·exact (zz17 _ _).mpr hx
theorem zz9i (h:X⊆ X'):
  ReachAll b X⊆ ReachAll b X':=by
 rintro x ⟨ρ,hρ⟩
 exact ⟨ρ,LeavesIn.mono hρ h⟩
theorem reachOne_mono (hX:X⊆ X') (hY:Y⊆ Y'):
  ReachOne b X Y⊆ ReachOne b X' Y':=by
 rintro x ⟨ρ,hρ⟩
 exact ⟨ρ,OneSource.mono hρ hX hY⟩
theorem zz5h (hX:X⊆ X') (hY:Y⊆ Y'):
  ReachMany b X Y⊆ ReachMany b X' Y':=by
 rintro x ⟨ρ,hρ,hm⟩
 refine ⟨ρ,?_,LeavesHit.mono hm hX⟩
 intro c hc
 rcases hρ c hc with hc | hc
 ·exact Or.inl (hX hc)
 ·exact Or.inr (hY hc)
theorem mem_reachOne_iff_split {x:NVec d}:
    x∈ ReachOne b X I ↔
      ∃ ρ:Derivation b x,∃ pre c post,
        ρ.src=pre ++ c :: post ∧
          c∈ X∧ LeavesIn I pre∧ LeavesIn I post:=by
  constructor
  · rintro ⟨ρ,hρ⟩
    exact ⟨ρ,(zz0s X I ρ.src).mp hρ⟩
  · rintro ⟨ρ,hρ⟩
    exact ⟨ρ,(zz0s X I ρ.src).mpr hρ⟩
theorem zz3d:
  ReachMany b X I=ReachOne b X (X∪ I):=by
 apply Set.ext
 intro x
 constructor
 ·rintro ⟨ρ,hρ,hm⟩
  exact ⟨ρ,(zz4f X I ρ.src).mpr ⟨hρ,hm⟩⟩
 ·rintro ⟨ρ,hρ⟩
  obtain ⟨hall,hhit⟩:=(zz4f X I ρ.src).mp hρ
  exact ⟨ρ,hall,hhit⟩
theorem zz56:
  ReachAll b X⊆ ReachMany b X I:=by
 rintro x ⟨ρ,hρ⟩
 obtain ⟨c,hc⟩:=ρ.exists_leaf
 refine ⟨ρ,?_,c,hc,hρ c hc⟩
 exact LeavesIn.mono hρ (fun _ h=>Or.inl h)
theorem mem_reachSet_iff_irun {x:NVec d}:
  x∈ ReachSet b↔ ∃ ρ:IRun b,ρ.val.tgt=x:=by
 constructor
 ·rintro ⟨ρ,hρ⟩
  exact ⟨⟨⟨x,ρ⟩,hρ⟩,rfl⟩
 ·rintro ⟨⟨⟨y,ρ⟩,hρ⟩,ht⟩
  change y=x at ht
  subst y
  exact ⟨ρ,hρ⟩
theorem mem_reachSet_iff_reachable {x:NVec d}:
  x∈ ReachSet b↔ b.Reachable (BvasReach.toZ x):=
 mem_reachSet_iff_irun.trans reachable_iff_irun.symm
theorem zz04:
  Initial b⊆ ReachSet b:=
 zz4l b (Initial b)
theorem zz28:
    ReachAll b (ReachAll b X)=ReachAll b X:=by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨ρ,hρ⟩
    have hrep:
        ∀ c∈ ρ.src,∃ σ:Derivation b c,
          LeavesIn X σ.src ∧
            (c∈(∅ : Set (NVec d)) →
              LeavesHit (∅ : Set (NVec d)) σ.src):=by
      intro c hc
      obtain ⟨σ,hσ⟩:=hρ c hc
      exact ⟨σ,hσ,fun h=>False.elim h⟩
    obtain ⟨σ,hσ,_⟩:=ρ.substitute hrep
    exact ⟨σ,hσ⟩
  · exact fun h=>zz9i (zz4l b X) h
@[simp]
theorem zz5s:
  ReachAll b (ReachSet b)=ReachSet b:=
 zz28
theorem zz7u:
    ReachMany b (ReachMany b X Y) (ReachAll b Y) ⊆
      ReachMany b X Y:=by
  classical
  rintro x ⟨ρ,hρ,hm⟩
  have hrep:
      ∀ c∈ ρ.src,∃ σ:Derivation b c,
        LeavesIn (X∪ Y) σ.src ∧
          (c∈ ReachMany b X Y→ LeavesHit X σ.src):=by
    intro c hc
    by_cases hmarked:c∈ ReachMany b X Y
    · obtain ⟨σ,hσ,hhit⟩:=hmarked
      exact ⟨σ,hσ,fun _=>hhit⟩
    · have hy:c∈ ReachAll b Y:=by
        rcases hρ c hc with hp | hy
        · exact False.elim (hmarked hp)
        · exact hy
      obtain ⟨σ,hσ⟩:=hy
      exact ⟨σ,LeavesIn.mono hσ (fun _ h=>Or.inr h),
        fun hp=>False.elim (hmarked hp)⟩
  obtain ⟨σ,hσ,hmark⟩:=ρ.substitute hrep
  exact ⟨σ,hσ,hmark hm⟩
theorem zz5r:
  ReachMany b (ReachMany b X Y) Y⊆ ReachMany b X Y:=by
 intro x hx
 apply zz7u
 exact zz5h (fun _ h=>h) (zz4l b Y) hx
theorem zz6x:
    ReachMany b X (ReachSet b)=ReachMany b X (Initial b):=by
  classical
  apply Set.ext
  intro x
  constructor
  · rintro ⟨ρ,hρ,hm⟩
    have hrep:
        ∀ c∈ ρ.src,∃ σ:Derivation b c,
          LeavesIn (X∪ Initial b) σ.src ∧
            (c∈ X→ LeavesHit X σ.src):=by
      intro c hc
      by_cases hX:c∈ X
      · refine ⟨.leaf c,?_,?_⟩
        · exact (zz01 _ _).mpr (Or.inl hX)
        · intro _
          exact (zz17 _ _).mpr hX
      · have hcR:c∈ ReachSet b:=by
          rcases hρ c hc with hx | hr
          · exact False.elim (hX hx)
          · exact hr
        obtain ⟨σ,hσ⟩:=hcR
        exact ⟨σ,LeavesIn.mono hσ (fun _ h=>Or.inr h),
          fun hx=>False.elim (hX hx)⟩
    obtain ⟨σ,hσ,hmark⟩:=ρ.substitute hrep
    exact ⟨σ,hσ,hmark hm⟩
  · exact fun h=>zz5h (fun _ h=>h) zz04 h
end ReachabilitySets
section Contexts
inductive Context (b:Bvas d) (x:NVec d):NVec d→ Type
 | hole:Context b x x
 | unary {v w:NVec d}
   (r:ZVec d) (hr:r∈ b.unaryRules)
   (C:Context b x v)
   (hw:BvasReach.toZ w=BvasReach.toZ v+ r):
   Context b x w
 | left {v₁ v₂ w:NVec d}
   (r:ZVec d) (hr:r∈ b.binaryRules)
   (C:Context b x v₁)
   (σ:Derivation b v₂)
   (hw:BvasReach.toZ w =
    BvasReach.toZ v₁+ BvasReach.toZ v₂+ r):
   Context b x w
 | right {v₁ v₂ w:NVec d}
   (r:ZVec d) (hr:r∈ b.binaryRules)
   (σ:Derivation b v₁)
   (C:Context b x v₂)
   (hw:BvasReach.toZ w =
    BvasReach.toZ v₁+ BvasReach.toZ v₂+ r):
   Context b x w
variable {b:Bvas d}
def Context.plug {x:NVec d}:
    {y:NVec d}→ Context b x y →
      Derivation b x→ Derivation b y
  | _, .hole,ρ=>ρ
  | _, .unary r hr C hw,ρ =>
      .unary r hr (C.plug ρ) hw
  | _, .left r hr C σ hw,ρ =>
      .binary r hr (C.plug ρ) σ hw
  | _, .right r hr σ C hw,ρ =>
      .binary r hr σ (C.plug ρ) hw
def Context.before {x:NVec d}:
    {y:NVec d}→ Context b x y→ List (NVec d)
  | _, .hole=>[]
  | _, .unary _ _ C _=>C.before
  | _, .left _ _ C _ _=>C.before
  | _, .right _ _ σ C _=>σ.src ++ C.before
def Context.after {x:NVec d}:
    {y:NVec d}→ Context b x y→ List (NVec d)
  | _, .hole=>[]
  | _, .unary _ _ C _=>C.after
  | _, .left _ _ C σ _=>C.after ++ σ.src
  | _, .right _ _ _ C _=>C.after
def Context.SideIn {x:NVec d}:
    {y:NVec d}→ Context b x y→ Set (NVec d)→ Prop
  | _, .hole,_=>True
  | _, .unary _ _ C _,I=>C.SideIn I
  | _, .left _ _ C σ _,I=>C.SideIn I∧ LeavesIn I σ.src
  | _, .right _ _ σ C _,I=>LeavesIn I σ.src∧ C.SideIn I
abbrev IContext (b:Bvas d) (x y:NVec d):=
 {C:Context b x y // C.SideIn (Initial b)}
theorem Context.src_plug {x y:NVec d} (C:Context b x y)
  (ρ:Derivation b x):
  (C.plug ρ).src=C.before ++ ρ.src ++ C.after:=by
 induction C with
 | hole =>
   simp [Context.plug,Context.before,Context.after]
 | unary r hr C hw ih =>
   simpa only [Context.plug,Derivation.src,
    Context.before,Context.after] using ih
 | left r hr C σ hw ih =>
   simp only [Context.plug,Derivation.src,Context.before,
    Context.after,ih,List.append_assoc]
 | right r hr σ C hw ih =>
   simp only [Context.plug,Derivation.src,Context.before,
    Context.after,ih,List.append_assoc]
theorem Context.sideIn_iff {x y:NVec d} (C:Context b x y)
  (I:Set (NVec d)):
  C.SideIn I↔ LeavesIn I C.before∧ LeavesIn I C.after:=by
 induction C <;>
  simp_all [Context.SideIn,Context.before,Context.after,and_assoc]
theorem Context.sideIn_mono {x y:NVec d} (C:Context b x y)
  {I J:Set (NVec d)} (h:C.SideIn I) (hIJ:I⊆ J):
  C.SideIn J:=by
 obtain ⟨hpre,hpost⟩:=(C.sideIn_iff I).mp h
 exact (C.sideIn_iff J).mpr
  ⟨LeavesIn.mono hpre hIJ,LeavesIn.mono hpost hIJ⟩
theorem Context.zz2p {x y:NVec d} (C:Context b x y)
  {I:Set (NVec d)} (hC:C.SideIn I)
  (ρ:Derivation b x) (hρ:LeavesIn I ρ.src):
  LeavesIn I (C.plug ρ).src:=by
 obtain ⟨hpre,hpost⟩:=(C.sideIn_iff I).mp hC
 rw [C.src_plug]
 exact (zz00 _ _ _).mpr
  ⟨(zz00 _ _ _).mpr ⟨hpre,hρ⟩,hpost⟩
theorem Context.zz8m {x y:NVec d}
  (C:Context b x y) {X I:Set (NVec d)}
  (hx:x∈ X) (hC:C.SideIn I):
  OneSource X I (C.plug (.leaf x)).src:=by
 obtain ⟨hpre,hpost⟩:=(C.sideIn_iff I).mp hC
 apply (zz0s X I _).mpr
 refine ⟨C.before,x,C.after,?_,hx,hpre,hpost⟩
 simpa only [Derivation.src,List.append_assoc,
  List.singleton_append] using C.src_plug (.leaf x)
theorem Derivation.zz85
  {X I:Set (NVec d)} {y:NVec d} (ρ:Derivation b y):
  OneSource X I ρ.src →
   ∃ x∈ X,∃ C:Context b x y,C.SideIn I:=by
 induction ρ with
 | leaf c =>
   intro h
   have hc:c∈ X:=by
    simpa only [Derivation.src,zz4g] using h
   exact ⟨c,hc, .hole,True.intro⟩
 | unary r hr ρ hw ih =>
   intro h
   obtain ⟨x,hx,C,hC⟩:=ih h
   exact ⟨x,hx, .unary r hr C hw,hC⟩
 | binary r hr ρ₁ ρ₂ hw ih₁ ih₂ =>
   intro h
   rcases (zz6d X I ρ₁.src ρ₂.src).mp h with h | h
   ·obtain ⟨x,hx,C,hC⟩:=ih₁ h.1
    exact ⟨x,hx, .left r hr C ρ₂ hw,hC,h.2⟩
   ·obtain ⟨x,hx,C,hC⟩:=ih₂ h.2
    exact ⟨x,hx, .right r hr ρ₁ C hw,h.1,hC⟩
theorem reachOne_iff_context {X I:Set (NVec d)} {y:NVec d}:
    y∈ ReachOne b X I ↔
      ∃ x∈ X,∃ C:Context b x y,C.SideIn I:=by
  constructor
  · rintro ⟨ρ,hρ⟩
    exact ρ.zz85 hρ
  · rintro ⟨x,hx,C,hC⟩
    exact ⟨C.plug (.leaf x),C.zz8m hx hC⟩
def ContextReach (b:Bvas d) (x y:NVec d):Prop:=
 y∈ ReachOne b {x} (Initial b)
theorem contextReach_iff_context {x y:NVec d}:
  ContextReach b x y ↔
   ∃ C:Context b x y,C.SideIn (Initial b):=by
 change y∈ ReachOne b {x} (Initial b)↔ _
 rw [reachOne_iff_context]
 constructor
 ·rintro ⟨a,ha,C,hC⟩
  have heq:a=x:=ha
  subst a
  exact ⟨C,hC⟩
 ·rintro ⟨C,hC⟩
  exact ⟨x,rfl,C,hC⟩
def Context.comp {x y:NVec d}:
    {z:NVec d}→ Context b y z→ Context b x y→ Context b x z
  | _, .hole,D=>D
  | _, .unary r hr C hw,D => .unary r hr (C.comp D) hw
  | _, .left r hr C σ hw,D => .left r hr (C.comp D) σ hw
  | _, .right r hr σ C hw,D => .right r hr σ (C.comp D) hw
theorem Context.sideIn_comp {x y z:NVec d}
  (C:Context b y z) (D:Context b x y)
  {I:Set (NVec d)}:
  C.SideIn I→ D.SideIn I→(C.comp D).SideIn I:=by
 induction C with
 | hole =>
   intro _ hD
   exact hD
 | unary r hr C hw ih =>
   exact ih
 | left r hr C σ hw ih =>
   rintro ⟨hC,hσ⟩ hD
   exact ⟨ih hC hD,hσ⟩
 | right r hr σ C hw ih =>
   rintro ⟨hσ,hC⟩ hD
   exact ⟨hσ,ih hC hD⟩
theorem Context.plug_comp {x y z:NVec d}
  (C:Context b y z) (D:Context b x y) (ρ:Derivation b x):
  (C.comp D).plug ρ=C.plug (D.plug ρ):=by
 induction C <;> simp_all [Context.comp,Context.plug]
theorem zz5z (x:NVec d):ContextReach b x x:=
 contextReach_iff_context.mpr ⟨.hole,True.intro⟩
theorem zz9e {x y z:NVec d}
  (hxy:ContextReach b x y) (hyz:ContextReach b y z):
  ContextReach b x z:=by
 obtain ⟨D,hD⟩:=contextReach_iff_context.mp hxy
 obtain ⟨C,hC⟩:=contextReach_iff_context.mp hyz
 exact contextReach_iff_context.mpr
  ⟨C.comp D,C.sideIn_comp D hC hD⟩
def Context.raise:
    {x y:NVec d}→ Context b x y →
      (a:NVec d)→ Context b (x+ a) (y+ a)
  | _,_, .hole,_ => .hole
  | _,_, .unary r hr C hw,a =>
      .unary r hr (C.raise a) (zz5f hw a)
  | _,_, .left r hr C σ hw,a =>
      .left r hr (C.raise a) σ
        (by simpa only [add_zero] using zz4n hw a 0)
  | _,_, .right r hr σ C hw,a =>
      .right r hr σ (C.raise a)
        (by simpa only [zero_add,add_zero] using zz4n hw 0 a)
theorem Context.zz1t {x y:NVec d} (C:Context b x y)
  (a:NVec d) (I:Set (NVec d)):
  (C.raise a).SideIn I↔ C.SideIn I:=by
 induction C <;> simp_all [Context.raise,Context.SideIn]
def IContext.raise {x y:NVec d} (C:IContext b x y)
    (a:NVec d):IContext b (x+ a) (y+ a):=
  ⟨C.val.raise a,(C.val.zz1t a (Initial b)).mpr C.property⟩
theorem Context.substituteSides {x y:NVec d}
  (C:Context b x y) {Y:Set (NVec d)}:
  C.SideIn (ReachAll b Y) →
   ∃ D:Context b x y,D.SideIn Y:=by
 induction C with
 | hole =>
   intro _
   exact ⟨.hole,True.intro⟩
 | unary r hr C hw ih =>
   intro h
   obtain ⟨D,hD⟩:=ih h
   exact ⟨.unary r hr D hw,hD⟩
 | @left v₁ v₂ w r hr C σ hw ih =>
   rintro ⟨hC,hσ⟩
   obtain ⟨D,hD⟩:=ih hC
   have hs:v₂∈ ReachAll b (ReachAll b Y):=⟨σ,hσ⟩
   rw [zz28] at hs
   obtain ⟨τ,hτ⟩:=hs
   exact ⟨.left r hr D τ hw,hD,hτ⟩
 | @right v₁ v₂ w r hr σ C hw ih =>
   rintro ⟨hσ,hC⟩
   obtain ⟨D,hD⟩:=ih hC
   have hs:v₁∈ ReachAll b (ReachAll b Y):=⟨σ,hσ⟩
   rw [zz28] at hs
   obtain ⟨τ,hτ⟩:=hs
   exact ⟨.right r hr τ D hw,hτ,hD⟩
theorem zz7t {X:Set (NVec d)}:
  ReachOne b X (ReachSet b)=ReachOne b X (Initial b):=by
 apply Set.ext
 intro y
 constructor
 ·intro hy
  obtain ⟨x,hx,C,hC⟩:=reachOne_iff_context.mp hy
  obtain ⟨D,hD⟩:=C.substituteSides hC
  exact reachOne_iff_context.mpr ⟨x,hx,D,hD⟩
 ·exact fun h=>reachOne_mono (fun _ h=>h) zz04 h
end Contexts
section Inductivity
variable {b:Bvas d} {I:Set (NVec d)}
theorem zz0d
  (hI:BvasReach.IsInductive b I):
  Initial b⊆ I:=by
 intro x hx
 exact hI.1 (BvasReach.toZ x) hx x rfl
theorem Derivation.mem_of_leaves
  (hI:BvasReach.IsInductive b I)
  {x:NVec d} (ρ:Derivation b x):
  LeavesIn I ρ.src→ x∈ I:=by
 induction ρ with
 | leaf c =>
   intro h
   exact (zz01 I c).mp h
 | @unary v w r hr ρ hw ih =>
   intro h
   exact hI.2.1 v (ih h) r hr w hw
 | @binary v₁ v₂ w r hr ρ₁ ρ₂ hw ih₁ ih₂ =>
   intro h
   obtain ⟨h₁,h₂⟩:=(zz00 _ _ _).mp h
   exact hI.2.2 v₁ (ih₁ h₁) v₂ (ih₂ h₂) r hr w hw
theorem zz0p
  (hI:BvasReach.IsInductive b I):
  ReachAll b I⊆ I:=by
 rintro x ⟨ρ,hρ⟩
 exact ρ.mem_of_leaves hI hρ
theorem isInductive_iff_initial_reachAll:
  BvasReach.IsInductive b I ↔
   Initial b⊆ I∧ ReachAll b I⊆ I:=by
 constructor
 ·intro hI
  exact ⟨zz0d hI,
   zz0p hI⟩
 ·rintro ⟨hinit,hclosed⟩
  refine ⟨?_,?_,?_⟩
  ·intro a ha w hw
   apply hinit
   change BvasReach.toZ w∈ b.1
   rw [hw]
   exact ha
  ·intro v hv r hr w hw
   apply hclosed
   refine ⟨.unary r hr (.leaf v) hw,?_⟩
   exact (zz01 I v).mpr hv
  ·intro v₁ hv₁ v₂ hv₂ r hr w hw
   apply hclosed
   refine ⟨.binary r hr (.leaf v₁) (.leaf v₂) hw,?_⟩
   exact (zz00 _ _ _).mpr
    ⟨(zz01 _ _).mpr hv₁,
     (zz01 _ _).mpr hv₂⟩
theorem zz4x (b:Bvas d):
  BvasReach.IsInductive b (ReachSet b):=by
 apply isInductive_iff_initial_reachAll.mpr
 refine ⟨zz04,?_⟩
 intro x hx
 rw [zz5s] at hx
 exact hx
theorem zz43
  (hI:BvasReach.IsInductive b I):
  ReachSet b⊆ I:=by
 intro x hx
 apply zz0p hI
 exact zz9i (zz0d hI) hx
end Inductivity
section Attractors
def Attractor (b:Bvas d) (A:Set (NVec d)):Prop:=
 ReachMany b A (Initial b)⊆ A
variable {b:Bvas d}
variable {A I X:Set (NVec d)}
theorem attractor_empty (b:Bvas d):
  Attractor b ∅ := by
 rintro x ⟨ρ,_,hhit⟩
 obtain ⟨c,_,hc⟩:=hhit
 exact False.elim hc
theorem attractor_univ (b:Bvas d):
  Attractor b Set.univ:=by
 intro x _
 trivial
theorem attractor_iff_reachSet:
  Attractor b A↔ ReachMany b A (ReachSet b)⊆ A:=by
 unfold Attractor
 rw [zz6x]
theorem zz2i (hA:Attractor b A):
  BvasReach.IsInductive b A↔ Initial b⊆ A:=by
 constructor
 ·exact zz0d
 ·intro hinit
  apply isInductive_iff_initial_reachAll.mpr
  refine ⟨hinit,?_⟩
  intro x hx
  exact hA (zz56 hx)
theorem zz32
  (hA:Attractor b A):
  BvasReach.IsInductive b (A∪ ReachSet b):=by
 classical
 apply isInductive_iff_initial_reachAll.mpr
 refine ⟨?_,?_⟩
 ·intro x hx
  exact Or.inr (zz04 hx)
 ·rintro x ⟨ρ,hρ⟩
  by_cases hhit:LeavesHit A ρ.src
  ·apply Or.inl
   apply (attractor_iff_reachSet.mp hA)
   exact ⟨ρ,hρ,hhit⟩
  ·apply Or.inr
   have hall:LeavesIn (ReachSet b) ρ.src:=
    LeavesIn.zz7o hρ hhit
   have hx:x∈ ReachAll b (ReachSet b):=⟨ρ,hall⟩
   rw [zz5s] at hx
   exact hx
theorem attractor_extend
  (hA:Attractor b A)
  (hI:BvasReach.IsInductive b I)
  (hAI:A⊆ I):
  Attractor b (A∪ ReachMany b X I):=by
 classical
 rintro x ⟨ρ,hρ,hhit⟩
 by_cases hnew:LeavesHit (ReachMany b X I) ρ.src
 ·apply Or.inr
  apply zz5r
  refine ⟨ρ,?_,hnew⟩
  intro c hc
  rcases hρ c hc with hE | hinit
  ·rcases hE with hA' | hnew'
   ·exact Or.inr (hAI hA')
   ·exact Or.inl hnew'
  ·exact Or.inr (zz0d hI hinit)
 ·apply Or.inl
  apply hA
  refine ⟨ρ,?_,?_⟩
  ·intro c hc
   rcases hρ c hc with hE | hinit
   ·rcases hE with hA' | hnew'
    ·exact Or.inl hA'
    ·exact False.elim (hnew ⟨c,hc,hnew'⟩)
   ·exact Or.inr hinit
  ·obtain ⟨c,hc,hE⟩:=hhit
   rcases hE with hA' | hnew'
   ·exact ⟨c,hc,hA'⟩
   ·exact False.elim (hnew ⟨c,hc,hnew'⟩)
end Attractors
section PaperInductive
end PaperInductive
end BvasReach.M4
end
section
namespace BvasReach.M4
open scoped BigOperators Pointwise
abbrev QVec (d:ℕ):=Fin d→ ℚ
variable {d k m:ℕ}
def zToQ:ZVec d →+ QVec d where
 toFun x i:=(x i:ℚ)
 map_zero':=by
  funext i
  simp
 map_add' x y:=by
  funext i
  simp
@[simp]
theorem zToQ_apply (x:ZVec d) (i:Fin d):
  zToQ x i=(x i:ℚ):=
 rfl
theorem zz5e:
  Function.Injective (zToQ:ZVec d→ QVec d):=by
 intro x y h
 funext i
 have hi:=congrFun h i
 change (x i:ℚ)=(y i:ℚ) at hi
 exact_mod_cast hi
theorem zToQ_nsmul (n:ℕ) (x:ZVec d):
  zToQ (n• x)=(n:ℚ)• zToQ x:=by
 funext i
 simp [zToQ,nsmul_eq_mul]
structure RatCone (d:ℕ) extends AddSubmonoid (QVec d) where
  smul_mem:
    ∀ {a:ℚ} {x:QVec d},
      0≤ a→ x∈ carrier→ a• x∈ carrier
namespace RatCone
instance:SetLike (RatCone d) (QVec d) where
  coe C:=C.carrier
  coe_injective C D h:=by
    cases C with
    | mk C hC =>
      cases D with
      | mk D hD =>
        have hCD:C=D:=SetLike.coe_injective h
        cases hCD
        rfl
theorem ext {C D:RatCone d}
  (h:∀ x:QVec d,x∈ C↔ x∈ D):
  C=D:=
 SetLike.ext h
instance:PartialOrder (RatCone d) where
 le C D:=∀ ⦃x:QVec d⦄,x∈ C→ x∈ D
 le_refl C:=by
  intro x hx
  exact hx
 le_trans C D E hCD hDE:=by
  intro x hx
  exact hDE (hCD hx)
 le_antisymm C D hCD hDC:=by
  apply ext
  intro x
  exact ⟨fun hx=>hCD hx,fun hx=>hDC hx⟩
@[simp]
theorem zero_mem (C:RatCone d):
  (0:QVec d)∈ C:=
 C.toAddSubmonoid.zero_mem
theorem add_mem (C:RatCone d) {x y:QVec d}
  (hx:x∈ C) (hy:y∈ C):
  x+ y∈ C:=
 C.toAddSubmonoid.add_mem hx hy
instance:Min (RatCone d) where
 min C D:=
  {carrier:={x | x∈ C∧ x∈ D}
   zero_mem':=⟨C.zero_mem,D.zero_mem⟩
   add_mem':=by
    intro x y hx hy
    exact ⟨C.add_mem hx.1 hy.1,D.add_mem hx.2 hy.2⟩
   smul_mem:=by
    intro a x ha hx
    exact ⟨C.smul_mem ha hx.1,D.smul_mem ha hx.2⟩ }
@[simp]
theorem mem_inf {C D:RatCone d} {x:QVec d}:
  x∈ C ⊓ D↔ x∈ C∧ x∈ D:=
 Iff.rfl
def span (C:RatCone d):Submodule ℚ (QVec d):=
 Submodule.span ℚ (C:Set (QVec d))
noncomputable def dim (C:RatCone d):ℕ:=
 Module.finrank ℚ C.span
end RatCone
def coneSpan (S:Set (QVec d)):RatCone d where
 carrier:={x | ∀ C:RatCone d,S⊆ C→ x∈ C}
 zero_mem':=by
  intro C hC
  exact C.zero_mem
 add_mem':=by
  intro x y hx hy C hC
  exact C.add_mem (hx C hC) (hy C hC)
 smul_mem:=by
  intro a x ha hx C hC
  exact C.smul_mem ha (hx C hC)
theorem zz0a (S:Set (QVec d)):
  S⊆ coneSpan S:=by
 intro x hx C hC
 exact hC hx
theorem coneSpan_le {S:Set (QVec d)} {C:RatCone d}:
  coneSpan S≤ C↔ S⊆ C:=by
 constructor
 ·intro h x hx
  exact h (zz0a S hx)
 ·intro h x hx
  exact hx C h
theorem zz9m {S T:Set (QVec d)}
  (hST:S⊆ T):
  coneSpan S≤ coneSpan T:=by
 apply coneSpan_le.mpr
 intro x hx
 exact zz0a T (hST hx)
@[simp]
theorem coneSpan_coe (C:RatCone d):
  coneSpan (C:Set (QVec d))=C:=by
 apply le_antisymm
 ·exact coneSpan_le.mpr (fun _ hx=>hx)
 ·exact zz0a _
def RatCone.FG (C:RatCone d):Prop:=
 ∃ B:Finset (QVec d),coneSpan (B:Set (QVec d))=C
def groupHull (P:AddSubmonoid (ZVec d)):AddSubgroup (ZVec d):=
 AddSubgroup.closure (P:Set (ZVec d))
theorem zz09 {P:AddSubmonoid (ZVec d)}
  {x:ZVec d} (hx:x∈ P):
  x∈ groupHull P:=
 AddSubgroup.subset_closure hx
def coneOf (P:AddSubmonoid (ZVec d)):RatCone d:=
 coneSpan (zToQ '' (P:Set (ZVec d)))
theorem zz05 {P:AddSubmonoid (ZVec d)}
  {x:ZVec d} (hx:x∈ P):
  zToQ x∈ coneOf P:=
 zz0a _ ⟨x,hx,rfl⟩
theorem coneOf_mono:
  Monotone (@coneOf d):=by
 intro P Q hPQ
 apply zz9m
 rintro x ⟨p,hp,rfl⟩
 exact ⟨p,hPQ hp,rfl⟩
private theorem zz6y (a:ℚ) (ha:0≤ a):
    ∃ p n:ℕ,0< n∧(n:ℚ)* a=(p:ℚ):=by
  have hnum:0≤ a.num:=Rat.num_nonneg.mpr ha
  have hden:(a.den:ℚ)≠0:=by
    exact_mod_cast (Nat.ne_of_gt a.den_pos)
  refine ⟨a.num.toNat,a.den,a.den_pos,?_⟩
  calc
    (a.den:ℚ)* a =
        (a.den:ℚ)*((a.num:ℚ) / (a.den:ℚ)):=by
      rw [Rat.num_div_den]
    _=(a.num:ℚ):=by
      field_simp [hden]
    _=(a.num.toNat:ℚ):=by
      exact_mod_cast (Int.toNat_of_nonneg hnum).symm
private def denominatorCone (P:AddSubmonoid (ZVec d)):
    RatCone d where
  carrier:=
    {x | ∃ n:ℕ,0< n∧ ∃ p∈ P,(n:ℚ)• x=zToQ p}
  zero_mem':=by
    refine ⟨1,by decide,0,P.zero_mem,?_⟩
    simp
  add_mem':=by
    rintro x y ⟨n,hn,p,hp,hpx⟩ ⟨m,hm,q,hq,hqy⟩
    refine ⟨n* m,Nat.mul_pos hn hm,m• p+ n• q,?_,?_⟩
    · exact P.add_mem (P.nsmul_mem hp m) (P.nsmul_mem hq n)
    · calc
        ((n* m:ℕ):ℚ)•(x+ y) =
            (m:ℚ)•((n:ℚ)• x) +
              (n:ℚ)•((m:ℚ)• y):=by
          simp only [Nat.cast_mul,smul_add,smul_smul,mul_comm]
        _=(m:ℚ)• zToQ p+(n:ℚ)• zToQ q:=by
          rw [hpx,hqy]
        _=zToQ (m• p+ n• q):=by
          rw [map_add,zToQ_nsmul,zToQ_nsmul]
  smul_mem:=by
    intro a x ha hx
    rcases hx with ⟨n,hn,p,hp,hpx⟩
    obtain ⟨r,s,hs,hsa⟩:=zz6y a ha
    refine ⟨n* s,Nat.mul_pos hn hs,r• p,P.nsmul_mem hp r,?_⟩
    calc
      ((n* s:ℕ):ℚ)•(a• x) =
          (r:ℚ)•((n:ℚ)• x):=by
        rw [Nat.cast_mul,smul_smul,smul_smul]
        congr 1
        calc
          (n:ℚ)*(s:ℚ)* a =
              (n:ℚ)*((s:ℚ)* a):=mul_assoc _ _ _
          _=(n:ℚ)*(r:ℚ):=by rw [hsa]
          _=(r:ℚ)*(n:ℚ):=mul_comm _ _
      _=(r:ℚ)• zToQ p:=by rw [hpx]
      _=zToQ (r• p):=(zToQ_nsmul r p).symm
theorem zz03 (P:AddSubmonoid (ZVec d)) (x:QVec d):
    x∈ coneOf P ↔
      ∃ n:ℕ,0< n∧ ∃ p∈ P,(n:ℚ)• x=zToQ p:=by
  constructor
  · intro hx
    have hle:coneOf P≤ denominatorCone P:=by
      apply coneSpan_le.mpr
      rintro y ⟨p,hp,rfl⟩
      exact ⟨1,by decide,p,hp,by simp⟩
    exact hle hx
  · rintro ⟨n,hn,p,hp,hpx⟩
    have hnq:(n:ℚ)≠0:=by
      exact_mod_cast (Nat.ne_of_gt hn)
    have hx:
        x=(n:ℚ)⁻¹• zToQ p:=by
      rw [← hpx,smul_smul,inv_mul_cancel₀ hnq,one_smul]
    rw [hx]
    exact (coneOf P).smul_mem
      (inv_nonneg.mpr (Nat.cast_nonneg n))
      (zz05 hp)
theorem coneOf_inf_le (P Q:AddSubmonoid (ZVec d)):
  coneOf (P ⊓ Q)≤ coneOf P ⊓ coneOf Q:=by
 intro x hx
 exact ⟨coneOf_mono inf_le_left hx,coneOf_mono inf_le_right hx⟩
theorem coneOf_inf (P Q:AddSubmonoid (ZVec d)):
    coneOf (P ⊓ Q)=coneOf P ⊓ coneOf Q:=by
  apply le_antisymm (coneOf_inf_le P Q)
  intro x hx
  obtain ⟨n,hn,p,hp,hpx⟩:=(zz03 P x).mp hx.1
  obtain ⟨m,hm,q,hq,hqx⟩:=(zz03 Q x).mp hx.2
  have hp':
      ((n* m:ℕ):ℚ)• x=zToQ (m• p):=by
    calc
      ((n* m:ℕ):ℚ)• x =
          (m:ℚ)•((n:ℚ)• x):=by
        simp only [Nat.cast_mul,smul_smul,mul_comm]
      _=(m:ℚ)• zToQ p:=by rw [hpx]
      _=zToQ (m• p):=(zToQ_nsmul m p).symm
  have hq':
      ((n* m:ℕ):ℚ)• x=zToQ (n• q):=by
    calc
      ((n* m:ℕ):ℚ)• x =
          (n:ℚ)•((m:ℚ)• x):=by
        simp only [Nat.cast_mul,smul_smul]
      _=(n:ℚ)• zToQ q:=by rw [hqx]
      _=zToQ (n• q):=(zToQ_nsmul n q).symm
  have hpq:m• p=n• q:=
    zz5e (hp'.symm.trans hq')
  apply (zz03 (P ⊓ Q) x).mpr
  refine ⟨n* m,Nat.mul_pos hn hm,m• p,?_,hp'⟩
  refine ⟨P.nsmul_mem hp m,?_⟩
  rw [hpq]
  exact Q.nsmul_mem hq n
private theorem zz1o
  {S T:Set (QVec d)} {f:QVec d→ QVec d}
  (hf:Continuous f) (hT:IsClosed T)
  (h:S⊆ f ⁻¹' T):
  closure S⊆ f ⁻¹' T:=
 closure_minimal h (hT.preimage hf)
namespace RatCone
def topologicalClosure (C:RatCone d):RatCone d where
 carrier:=closure (C:Set (QVec d))
 zero_mem':=subset_closure C.zero_mem
 add_mem':=by
  intro x y hx hy
  have hleft:
    ∀ a∈ C,a+ y∈ closure (C:Set (QVec d)):=by
   intro a ha
   have h:
     closure (C:Set (QVec d)) ⊆
      (fun b:QVec d=>a+ b) ⁻¹'
       closure (C:Set (QVec d)):=
    zz1o
     (continuous_const.add continuous_id)
     isClosed_closure
     (fun b hb=>subset_closure (C.add_mem ha hb))
   exact h hy
  have h:
    closure (C:Set (QVec d)) ⊆
     (fun a:QVec d=>a+ y) ⁻¹'
      closure (C:Set (QVec d)):=
   zz1o
    (continuous_id.add continuous_const)
    isClosed_closure
    hleft
  exact h hx
 smul_mem:=by
  intro a x ha hx
  have h:
    closure (C:Set (QVec d)) ⊆
     (fun y:QVec d=>a• y) ⁻¹'
      closure (C:Set (QVec d)):=
   zz1o
    (continuous_const_smul a)
    isClosed_closure
    (fun y hy=>subset_closure (C.smul_mem ha hy))
  exact h hx
@[simp]
theorem zz0k (C:RatCone d) (x:QVec d):
  x∈ C.topologicalClosure↔ x∈ closure (C:Set (QVec d)):=
 Iff.rfl
end RatCone
def lin (P:AddSubmonoid (ZVec d)):AddSubmonoid (ZVec d):=
 (groupHull P).toAddSubmonoid ⊓
  (coneOf P).toAddSubmonoid.comap zToQ
def closedLin (P:AddSubmonoid (ZVec d)):AddSubmonoid (ZVec d):=
 (groupHull P).toAddSubmonoid ⊓
  (coneOf P).topologicalClosure.toAddSubmonoid.comap zToQ
@[simp]
theorem mem_lin (P:AddSubmonoid (ZVec d)) (x:ZVec d):
  x∈ lin P↔ x∈ groupHull P∧ zToQ x∈ coneOf P:=
 Iff.rfl
@[simp]
theorem zz0c (P:AddSubmonoid (ZVec d)) (x:ZVec d):
    x∈ closedLin P ↔
      x∈ groupHull P∧ zToQ x∈ closure (coneOf P:Set (QVec d)):=
  Iff.rfl
theorem zz9k (P:AddSubmonoid (ZVec d)):
  P≤ lin P:=by
 intro x hx
 exact ⟨zz09 hx,zz05 hx⟩
theorem lin_le_closedLin (P:AddSubmonoid (ZVec d)):
  lin P≤ closedLin P:=by
 intro x hx
 exact ⟨hx.1,subset_closure hx.2⟩
theorem zz0t (P:AddSubmonoid (ZVec d)):
  P≤ closedLin P:=
 le_trans (zz9k P) (lin_le_closedLin P)
def Full (P:AddSubmonoid (ZVec d)):Prop:=
 lin P=P
theorem full_iff_lin_eq (P:AddSubmonoid (ZVec d)):
  Full P↔ lin P=P:=
 Iff.rfl
theorem full_iff_lin_le (P:AddSubmonoid (ZVec d)):
  Full P↔ lin P≤ P:=by
 constructor
 ·intro h
  exact le_of_eq h
 ·intro h
  exact le_antisymm h (zz9k P)
def dot (a x:ZVec d):ℤ:=
 ∑ i,a i* x i
@[simp]
theorem dot_zero (a:ZVec d):
  dot a 0=0:=by
 simp [dot]
theorem dot_add (a x y:ZVec d):
  dot a (x+ y)=dot a x+ dot a y:=by
 simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
theorem dot_sub (a x y:ZVec d):
  dot a (x - y)=dot a x - dot a y:=by
 simp only [dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
def dotHom (a:ZVec d):ZVec d →+ ℤ where
 toFun:=dot a
 map_zero':=dot_zero a
 map_add':=dot_add a
@[simp]
theorem dotHom_apply (a x:ZVec d):
  dotHom a x=dot a x:=
 rfl
def integerPolyhedron (a:Fin k→ ZVec d) (c:Fin k→ ℤ):
    Set (ZVec d):=
  {x | ∀ i,c i≤ dot (a i) x}
def integerRecessionCone (a:Fin k→ ZVec d):
    AddSubmonoid (ZVec d) where
  carrier:={x | ∀ i,0≤ dot (a i) x}
  zero_mem':=by
    intro i
    simp
  add_mem':=by
    intro x y hx hy i
    rw [dot_add]
    exact add_nonneg (hx i) (hy i)
@[simp]
theorem mem_integerPolyhedron
  (a:Fin k→ ZVec d) (c:Fin k→ ℤ) (x:ZVec d):
  x∈ integerPolyhedron a c↔ ∀ i,c i≤ dot (a i) x:=
 Iff.rfl
@[simp]
theorem zz12
  (a:Fin k→ ZVec d) (x:ZVec d):
  x∈ integerRecessionCone a↔ ∀ i,0≤ dot (a i) x:=
 Iff.rfl
namespace PolyhedronAux
theorem nat_family_wqo (ι:Type*) [Fintype ι]:
  WellQuasiOrdered (fun x y:ι→ ℕ=>x≤ y):=by
 classical
 let e:ι ≃ Fin (Fintype.card ι):=Fintype.equivFin ι
 intro f
 obtain ⟨p,q,hpq,hle⟩:=
  nvec_wqo (Fintype.card ι) (fun n j=>f n (e.symm j))
 refine ⟨p,q,hpq,?_⟩
 intro i
 simpa using hle (e i)
abbrev LiftIndex (d k:ℕ):=
 Fin d ⊕ (Fin d ⊕ Fin k)
abbrev LiftVec (d k:ℕ):=
 LiftIndex d k→ ℕ
def liftProject:LiftVec d k →+ ZVec d where
  toFun u j:=(u (.inl j):ℤ) - (u (.inr (.inl j)):ℤ)
  map_zero':=by
    funext j
    simp
  map_add' u v:=by
    funext j
    change
      ((u (.inl j)+ v (.inl j):ℕ):ℤ) -
          ((u (.inr (.inl j))+ v (.inr (.inl j)):ℕ):ℤ) =
        ((u (.inl j):ℤ) - (u (.inr (.inl j)):ℤ)) +
          ((v (.inl j):ℤ) - (v (.inr (.inl j)):ℤ))
    simp only [Nat.cast_add]
    ring
@[simp]
theorem liftProject_apply (u:LiftVec d k) (j:Fin d):
  liftProject u j =
   (u (.inl j):ℤ) - (u (.inr (.inl j)):ℤ):=
 rfl
def liftSystem (a:Fin k→ ZVec d):
    LiftVec d k →+(Fin k→ ℤ) where
  toFun u i:=dot (a i) (liftProject u) - (u (.inr (.inr i)):ℤ)
  map_zero':=by
    funext i
    simp
  map_add' u v:=by
    funext i
    change
      dot (a i) (liftProject (u+ v)) -
          ((u (.inr (.inr i))+ v (.inr (.inr i)):ℕ):ℤ) =
        (dot (a i) (liftProject u) - (u (.inr (.inr i)):ℤ)) +
          (dot (a i) (liftProject v) - (v (.inr (.inr i)):ℤ))
    rw [map_add,dot_add,Nat.cast_add]
    ring
@[simp]
theorem liftSystem_apply
  (a:Fin k→ ZVec d) (u:LiftVec d k) (i:Fin k):
  liftSystem a u i =
   dot (a i) (liftProject u) - (u (.inr (.inr i)):ℤ):=
 rfl
def liftEncode
    (a:Fin k→ ZVec d) (c:Fin k→ ℤ) (x:ZVec d):
    LiftVec d k:=
  fun j =>
    match j with
    | .inl t=>(x t).toNat
    | .inr (.inl t)=>(-x t).toNat
    | .inr (.inr i)=>(dot (a i) x - c i).toNat
@[simp]
theorem zz9a
  (a:Fin k→ ZVec d) (c:Fin k→ ℤ) (x:ZVec d):
  liftProject (liftEncode a c x)=x:=by
 funext j
 change ((x j).toNat:ℤ) - ((-x j).toNat:ℤ)=x j
 omega
theorem zz9s
  (a:Fin k→ ZVec d) (c:Fin k→ ℤ) (x:ZVec d)
  (hx:x∈ integerPolyhedron a c):
  liftSystem a (liftEncode a c x)=c:=by
 funext i
 change
  dot (a i) (liftProject (liftEncode a c x)) -
   ((dot (a i) x - c i).toNat:ℤ)=c i
 rw [zz9a]
 have hnonneg:0≤ dot (a i) x - c i:=sub_nonneg.mpr (hx i)
 rw [Int.toNat_of_nonneg hnonneg]
 omega
theorem project_solution
  (a:Fin k→ ZVec d) (c:Fin k→ ℤ)
  (u:LiftVec d k) (hu:liftSystem a u=c):
  liftProject u∈ integerPolyhedron a c:=by
 intro i
 have hi:=congrFun hu i
 change
  dot (a i) (liftProject u) - (u (.inr (.inr i)):ℤ)=c i at hi
 have hs:0≤(u (.inr (.inr i)):ℤ):=
  Int.ofNat_nonneg _
 omega
theorem zz8l
  (a:Fin k→ ZVec d) (u:LiftVec d k)
  (hu:liftSystem a u=0):
  liftProject u∈ integerRecessionCone a:=
 project_solution a 0 u hu
theorem zz9r
    (a:Fin k→ ZVec d) (c:Fin k→ ℤ)
    {u v:LiftVec d k}
    (hu:liftSystem a u=c)
    (hv:liftSystem a v=c)
    (huv:u≤ v):
    ∃ r∈ integerRecessionCone a,
      liftProject v=liftProject u+ r:=by
  have hdecomp:v=u+(v - u):=by
    funext j
    change v j=u j+(v j - u j)
    have hj:u j≤ v j:=huv j
    omega
  have hsystem:
      liftSystem a v =
        liftSystem a u+ liftSystem a (v - u):=
    (congrArg (liftSystem a) hdecomp).trans
      (map_add (liftSystem a) u (v - u))
  rw [hu,hv] at hsystem
  have hzero:liftSystem a (v - u)=0:=by
    have hcancel:
        c+ liftSystem a (v - u)=c+0:=by
      simpa only [add_zero] using hsystem.symm
    exact add_left_cancel hcancel
  refine ⟨liftProject (v - u),zz8l a (v - u) hzero,?_⟩
  exact (congrArg liftProject hdecomp).trans
    (map_add liftProject u (v - u))
end PolyhedronAux
theorem zz2h (a:Fin k→ ZVec d):
  (integerRecessionCone a).FG:=by
 classical
 apply zz97 (integerRecessionCone a)
 intro f
 let F:ℕ→ PolyhedronAux.LiftVec d k:=
  fun n=>PolyhedronAux.liftEncode a 0 (f n).val
 have hF (n:ℕ):
   PolyhedronAux.liftSystem a (F n)=0:=
  PolyhedronAux.zz9s a 0 (f n).val (f n).property
 obtain ⟨p,q,hpq,hle⟩:=
  PolyhedronAux.nat_family_wqo (PolyhedronAux.LiftIndex d k) F
 obtain ⟨r,hr,hdecomp⟩:=
  PolyhedronAux.zz9r a 0 (hF p) (hF q) hle
 refine ⟨p,q,hpq,r,hr,?_⟩
 simpa [F] using hdecomp
def generatorMap (g:Fin m→ ZVec d):ZVec m →+ ZVec d where
 toFun z := ∑ j,z j• g j
 map_zero':=by
  simp
 map_add' z w:=by
  change
   (∑ j,(z j+ w j)• g j) =
    (∑ j,z j• g j)+ ∑ j,w j• g j
  simp only [add_zsmul,Finset.sum_add_distrib]
@[simp]
theorem zz9c (g:Fin m→ ZVec d) (z:ZVec m):
  generatorMap g z = ∑ j,z j• g j:=
 rfl
theorem generatorMap_mem
  (G:AddSubgroup (ZVec d))
  (g:Fin m→ ZVec d) (hg:∀ j,g j∈ G)
  (z:ZVec m):
  generatorMap g z∈ G:=by
 change (∑ j,z j• g j)∈ G
 exact G.sum_mem (fun j _=>G.zsmul_mem (hg j) (z j))
def generatorGroup (g:Fin m→ ZVec d):AddSubgroup (ZVec d) where
 carrier:={x | ∃ z:ZVec m,generatorMap g z=x}
 zero_mem':=⟨0,map_zero (generatorMap g)⟩
 add_mem':=by
  rintro x y ⟨z,rfl⟩ ⟨w,rfl⟩
  exact ⟨z+ w,map_add (generatorMap g) z w⟩
 neg_mem':=by
  rintro x ⟨z,rfl⟩
  exact ⟨-z,map_neg (generatorMap g) z⟩
@[simp]
theorem mem_generatorGroup
  (g:Fin m→ ZVec d) (x:ZVec d):
  x∈ generatorGroup g↔ ∃ z:ZVec m,generatorMap g z=x:=
 Iff.rfl
theorem zz44
  (g:Fin m→ ZVec d) (j:Fin m):
  g j∈ generatorGroup g:=by
 classical
 refine ⟨fun i=>if i=j then 1 else 0,?_⟩
 change (∑ i,(if i=j then (1:ℤ) else 0)• g i)=g j
 simp [ite_smul]
theorem zz57 (g:Fin m→ ZVec d):
  generatorGroup g=AddSubgroup.closure (Set.range g):=by
 apply le_antisymm
 ·rintro x ⟨z,rfl⟩
  exact generatorMap_mem
   (AddSubgroup.closure (Set.range g)) g
   (fun j=>AddSubgroup.subset_closure ⟨j,rfl⟩) z
 ·apply (AddSubgroup.closure_le _).mpr
  rintro x ⟨j,rfl⟩
  exact zz44 g j
def pullbackRows (g:Fin m→ ZVec d) (a:Fin k→ ZVec d):
    Fin k→ ZVec m:=
  fun i j=>dot (a i) (g j)
theorem dot_generatorMap
  (a:ZVec d) (g:Fin m→ ZVec d) (z:ZVec m):
  dot a (generatorMap g z) =
   dot (fun j=>dot a (g j)) z:=by
 change
  dotHom a (∑ j,z j• g j) =
   ∑ j,dotHom a (g j)* z j
 rw [map_sum]
 apply Finset.sum_congr rfl
 intro j hj
 rw [map_zsmul,smul_eq_mul]
 exact mul_comm _ _
theorem zz14
  (g:Fin m→ ZVec d)
  (a:Fin k→ ZVec d) (z:ZVec m):
  generatorMap g z∈ integerRecessionCone a ↔
   z∈ integerRecessionCone (pullbackRows g a):=by
 change
  (∀ i,0≤ dot (a i) (generatorMap g z)) ↔
   ∀ i,0≤ dot (pullbackRows g a i) z
 simp only [dot_generatorMap]
 rfl
def latticeRecessionCone
    (G:AddSubgroup (ZVec d)) (a:Fin k→ ZVec d):
    AddSubmonoid (ZVec d):=
  G.toAddSubmonoid ⊓ integerRecessionCone a
@[simp]
theorem zz5p
    (G:AddSubgroup (ZVec d)) (a:Fin k→ ZVec d) (x:ZVec d):
    x∈ latticeRecessionCone G a ↔
      x∈ G∧ x∈ integerRecessionCone a:=
  Iff.rfl
theorem zz47
  (G:AddSubgroup (ZVec d)) (g:Fin m→ ZVec d)
  (hG:generatorGroup g=G) (a:Fin k→ ZVec d):
  latticeRecessionCone G a =
   (integerRecessionCone (pullbackRows g a)).map (generatorMap g):=by
 ext x
 constructor
 ·intro hx
  have hxG:x∈ generatorGroup g:=by
   rw [hG]
   exact hx.1
  obtain ⟨z,hz⟩:=hxG
  refine ⟨z,?_,hz⟩
  apply (zz14 g a z).mp
  rw [hz]
  exact hx.2
 ·rintro ⟨z,hz,rfl⟩
  refine ⟨?_,(zz14 g a z).mpr hz⟩
  rw [← hG]
  exact ⟨z,rfl⟩
private theorem fg_map_of_fg
  {A B:Type*} [AddCommMonoid A] [AddCommMonoid B]
  (P:AddSubmonoid A) (f:A →+ B) (hP:P.FG):
  (P.map f).FG:=by
 classical
 obtain ⟨S,hS⟩:=hP
 let T:Finset B:=S.image f
 let R:AddSubmonoid B:=AddSubmonoid.closure (T:Set B)
 have hPR:P≤ R.comap f:=by
  rw [← hS]
  apply AddSubmonoid.closure_le.mpr
  intro x hx
  change f x∈ R
  apply AddSubmonoid.subset_closure
  exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
 refine ⟨T,le_antisymm ?_ ?_⟩
 ·apply AddSubmonoid.closure_le.mpr
  intro y hy
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
  refine ⟨x,?_,rfl⟩
  rw [← hS]
  exact AddSubmonoid.subset_closure hx
 ·rintro y ⟨x,hx,rfl⟩
  exact hPR hx
theorem zz61
  (G:AddSubgroup (ZVec d)) (g:Fin m→ ZVec d)
  (hG:generatorGroup g=G) (a:Fin k→ ZVec d):
  (latticeRecessionCone G a).FG:=by
 rw [zz47 G g hG a]
 exact fg_map_of_fg
  (integerRecessionCone (pullbackRows g a))
  (generatorMap g)
  (zz2h (pullbackRows g a))
end BvasReach.M4
end
section
namespace BvasReach.M4
universe u v
inductive BTree (α:Type u):Type u
 | leaf (a:α)
 | node1 (a:α) (t:BTree α)
 | node2 (a:α) (t₁ t₂:BTree α)
namespace BTree
variable {α:Type u} {r:α→ α→ Prop}
inductive Emb (r:α→ α→ Prop):BTree α→ BTree α→ Prop
 | leaf {a b:α}:
   r a b→ Emb r (.leaf a) (.leaf b)
 | unary {a b:α} {s t:BTree α}:
   r a b→ Emb r s t→ Emb r (.node1 a s) (.node1 b t)
 | binary {a b:α} {s₁ s₂ t₁ t₂:BTree α}:
   r a b→ Emb r s₁ t₁→ Emb r s₂ t₂ →
   Emb r (.node2 a s₁ s₂) (.node2 b t₁ t₂)
 | intoUnary {a:α} {s t:BTree α}:
   Emb r s t→ Emb r s (.node1 a t)
 | intoLeft {a:α} {s t₁ t₂:BTree α}:
   Emb r s t₁→ Emb r s (.node2 a t₁ t₂)
 | intoRight {a:α} {s t₁ t₂:BTree α}:
   Emb r s t₂→ Emb r s (.node2 a t₁ t₂)
def size:BTree α→ ℕ
 | .leaf _=>1
 | .node1 _ t=>size t+1
 | .node2 _ t₁ t₂=>size t₁+ size t₂+1
def arity:BTree α→ Fin 3
 | .leaf _=>0
 | .node1 _ _=>1
 | .node2 _ _ _=>2
inductive Child:BTree α→ BTree α→ Prop
 | unary {a:α} {t:BTree α}:
   Child t (.node1 a t)
 | left {a:α} {t₁ t₂:BTree α}:
   Child t₁ (.node2 a t₁ t₂)
 | right {a:α} {t₁ t₂:BTree α}:
   Child t₂ (.node2 a t₁ t₂)
theorem Child.size_lt {s t:BTree α} (h:Child s t):
  size s< size t:=by
 cases h <;> simp only [size] <;> linarith
theorem emb_refl (hr:Reflexive r):Reflexive (Emb r):=by
 intro t
 induction t with
 | leaf a =>
   exact Emb.leaf (hr a)
 | node1 a t ih =>
   exact Emb.unary (hr a) ih
 | node2 a t₁ t₂ ih₁ ih₂ =>
   exact Emb.binary (hr a) ih₁ ih₂
theorem emb_trans (hr:Transitive r):Transitive (Emb r):=by
 intro s t u hst htu
 induction htu generalizing s with
 | leaf hbc =>
   cases hst with
   | leaf hab =>
     exact Emb.leaf (hr hab hbc)
 | unary hbc htu ih =>
   cases hst with
   | unary hab hst =>
     exact Emb.unary (hr hab hbc) (ih hst)
   | intoUnary hst =>
     exact Emb.intoUnary (ih hst)
 | binary hbc hleft hright ihleft ihright =>
   cases hst with
   | binary hab hsleft hsright =>
     exact Emb.binary (hr hab hbc) (ihleft hsleft) (ihright hsright)
   | intoLeft hst =>
     exact Emb.intoLeft (ihleft hst)
   | intoRight hst =>
     exact Emb.intoRight (ihright hst)
 | intoUnary htu ih =>
   exact Emb.intoUnary (ih hst)
 | intoLeft htu ih =>
   exact Emb.intoLeft (ih hst)
 | intoRight htu ih =>
   exact Emb.intoRight (ih hst)
theorem emb_child {s t u:BTree α}
  (h:Emb r s t) (hc:Child t u):Emb r s u:=by
 cases hc with
 | unary=>exact Emb.intoUnary h
 | left=>exact Emb.intoLeft h
 | right=>exact Emb.intoRight h
private theorem zz83 {t:BTree α}
  (h:arity t=0):∃ a,t = .leaf a:=by
 cases t with
 | leaf a=>exact ⟨a,rfl⟩
 | node1 a t=>simp [arity] at h
 | node2 a t₁ t₂=>simp [arity] at h
private theorem zz75 {t:BTree α}
  (h:arity t=1):∃ a s,t = .node1 a s:=by
 cases t with
 | leaf a=>simp [arity] at h
 | node1 a s=>exact ⟨a,s,rfl⟩
 | node2 a t₁ t₂=>simp [arity] at h
private theorem zz74 {t:BTree α}
  (h:arity t=2):∃ a s₁ s₂,t = .node2 a s₁ s₂:=by
 cases t with
 | leaf a=>simp [arity] at h
 | node1 a t=>simp [arity] at h
 | node2 a s₁ s₂=>exact ⟨a,s₁,s₂,rfl⟩
private theorem zz2r
  {γ:Type*} {q:γ→ γ→ Prop}
  (hq:WellQuasiOrdered q) (htq:∀ a b c:γ,q a b→ q b c→ q a c) (f:ℕ→ γ):
  ∃ g:ℕ ↪o ℕ,∀ i j,i< j→ q (f (g i)) (f (g j)):=by
 haveI:IsTrans γ q:=⟨htq⟩
 obtain ⟨g,hgood | hbad⟩:=
  exists_increasing_or_nonincreasing_subseq q f
 ·exact ⟨g,hgood⟩
 ·obtain ⟨i,j,hij,hrel⟩:=hq (fun n=>f (g n))
  exact False.elim (hbad i j hij hrel)
private theorem wqo_prod
  {γ δ:Type*} {q:γ→ γ→ Prop} {p:δ→ δ→ Prop}
  (hq:WellQuasiOrdered q) (htq:∀ a b c:γ,q a b→ q b c→ q a c) (hp:WellQuasiOrdered p):
  WellQuasiOrdered
   (fun x y:γ× δ=>q x.1 y.1∧ p x.2 y.2):=by
 intro f
 obtain ⟨g,hg⟩:=
  zz2r hq htq (fun n=>(f n).1)
 obtain ⟨i,j,hij,hpij⟩:=hp (fun n=>(f (g n)).2)
 exact ⟨g i,g j,g.strictMono hij,hg i j hij,hpij⟩
def immediateSubtrees (f:ℕ→ BTree α):Set (BTree α):=
 {t | ∃ n,Child t (f n)}
open Set.PartiallyWellOrderedOn
private theorem zz5o
  (f:ℕ→ BTree α)
  (hf:IsBadSeq (Emb r) Set.univ f)
  (hmin:∀ n,IsMinBadSeq (Emb r) size Set.univ n f):
  WellQuasiOrdered
   (fun s t : ↥(immediateSubtrees f)=>Emb r s.val t.val):=by
 classical
 intro c
 by_contra hpair
 have hbad:
   ∀ i j,i< j→¬ Emb r (c i).val (c j).val:=by
  intro i j hij hemb
  exact hpair ⟨i,j,hij,hemb⟩
 have hparents:∀ n,∃ k,Child (c n).val (f k):=
  fun n=>(c n).property
 let p:ℕ→ ℕ:=fun n=>Classical.choose (hparents n)
 have hp:∀ n,Child (c n).val (f (p n)):=
  fun n=>Classical.choose_spec (hparents n)
 obtain ⟨g,hg⟩:=
  (wellQuasiOrdered_le (α:=ℕ)).exists_monotone_subseq p
 let k:ℕ:=p (g 0)
 let splice:ℕ→ BTree α:=
  fun n=>if n< k then f n else (c (g (n - k))).val
 have hprefix:∀ n,n< k→ f n=splice n:=by
  intro n hn
  simp only [splice,if_pos hn]
 have hsmaller:size (splice k)< size (f k):=by
  simpa only [splice,if_neg (lt_irrefl k),Nat.sub_self,k] using
   (hp (g 0)).size_lt
 apply hmin k splice hprefix hsmaller
 refine ⟨fun n=>Set.mem_univ _,?_⟩
 intro i j hij hemb
 by_cases hj:j< k
 ·have hi:i< k:=lt_trans hij hj
  apply hf.2 i j hij
  simpa only [splice,if_pos hi,if_pos hj] using hemb
 ·by_cases hi:i< k
  ·have hparent:k≤ p (g (j - k)):=
    hg 0 (j - k) (Nat.zero_le _)
   have hchild:
     Emb r (f i) (c (g (j - k))).val:=by
    simpa only [splice,if_pos hi,if_neg hj] using hemb
   exact hf.2 i (p (g (j - k))) (lt_of_lt_of_le hi hparent)
    (emb_child hchild (hp (g (j - k))))
  ·have hik:k≤ i:=le_of_not_gt hi
   have hjk:k≤ j:=le_of_not_gt hj
   have hisub:i - k+ k=i:=Nat.sub_add_cancel hik
   have hjsub:j - k+ k=j:=Nat.sub_add_cancel hjk
   have hsub:i - k< j - k:=by
    linarith
   apply hbad (g (i - k)) (g (j - k)) (g.strictMono hsub)
   simpa only [splice,if_neg hi,if_neg hj] using hemb
private theorem zz7w
    (hrt:Transitive r)
    (hr:WellQuasiOrdered r)
    (f:ℕ→ BTree α)
    (hchildren:WellQuasiOrdered
      (fun s t : ↥(immediateSubtrees f)=>Emb r s.val t.val)):
    ∃ i j,i< j∧ Emb r (f i) (f j):=by
  classical
  have harity:WellQuasiOrdered (fun i j:Fin 3=>i=j):=
    Finite.wellQuasiOrdered _
  obtain ⟨g,hg⟩:=
    zz2r harity (fun _ _ _ h1 h2=>h1.trans h2) (fun n=>arity (f n))
  have hconstant:
      ∀ n,arity (f (g n))=arity (f (g 0)):=by
    intro n
    cases n with
    | zero=>rfl
    | succ n =>
        exact (hg 0 (n+1) (Nat.zero_lt_succ n)).symm
  let C := ↥(immediateSubtrees f)
  let q:C→ C→ Prop:=fun s t=>Emb r s.val t.val
  have hC:WellQuasiOrdered q:=hchildren
  cases hzero:f (g 0) with
  | leaf a₀ =>
      have hshape:∀ n,∃ a,f (g n) = .leaf a:=by
        intro n
        apply zz83
        simpa only [hzero,arity] using hconstant n
      let a:ℕ→ α:=fun n=>Classical.choose (hshape n)
      have ha:∀ n,f (g n) = .leaf (a n):=
        fun n=>Classical.choose_spec (hshape n)
      obtain ⟨i,j,hij,hab⟩:=hr a
      refine ⟨g i,g j,g.strictMono hij,?_⟩
      rw [ha i,ha j]
      exact Emb.leaf hab
  | node1 a₀ t₀ =>
      have hshape:
          ∀ n,∃ x:α× C,
            f (g n) = .node1 x.1 x.2.val:=by
        intro n
        have hn:arity (f (g n))=1:=by
          simpa only [hzero,arity] using hconstant n
        obtain ⟨a,t,ht⟩:=zz75 hn
        have htmem:t∈ immediateSubtrees f:=by
          refine ⟨g n,?_⟩
          rw [ht]
          exact Child.unary
        exact ⟨(a,⟨t,htmem⟩),ht⟩
      let d:ℕ→ α× C:=fun n=>Classical.choose (hshape n)
      have hd:
          ∀ n,f (g n) = .node1 (d n).1 (d n).2.val:=
        fun n=>Classical.choose_spec (hshape n)
      obtain ⟨i,j,hij,hab,hchild⟩:=(wqo_prod hr (fun _ _ _ h1 h2=>hrt h1 h2) hC) d
      refine ⟨g i,g j,g.strictMono hij,?_⟩
      rw [hd i,hd j]
      exact Emb.unary hab hchild
  | node2 a₀ t₀ u₀ =>
      have hshape:
          ∀ n,∃ x:α×(C× C),
            f (g n) = .node2 x.1 x.2.1.val x.2.2.val:=by
        intro n
        have hn:arity (f (g n))=2:=by
          simpa only [hzero,arity] using hconstant n
        obtain ⟨a,t,u,htu⟩:=zz74 hn
        have htmem:t∈ immediateSubtrees f:=by
          refine ⟨g n,?_⟩
          rw [htu]
          exact Child.left
        have humem:u∈ immediateSubtrees f:=by
          refine ⟨g n,?_⟩
          rw [htu]
          exact Child.right
        exact ⟨(a,(⟨t,htmem⟩,⟨u,humem⟩)),htu⟩
      let d:ℕ→ α×(C× C):=
        fun n=>Classical.choose (hshape n)
      have hd:
          ∀ n,f (g n) =
            .node2 (d n).1 (d n).2.1.val (d n).2.2.val:=
        fun n=>Classical.choose_spec (hshape n)
      obtain ⟨i,j,hij,hab,hleft,hright⟩:=
        (wqo_prod hr (fun _ _ _ h1 h2=>hrt h1 h2)
          (wqo_prod hC (fun _ _ _ h1 h2=>emb_trans hrt h1 h2) hC)) d
      refine ⟨g i,g j,g.strictMono hij,?_⟩
      rw [hd i,hd j]
      exact Emb.binary hab hleft hright
theorem zz7r (hrt:Transitive r) (hr:WellQuasiOrdered r):
  WellQuasiOrdered (Emb r):=by
 classical
 intro seq
 by_contra hpair
 have hbad:IsBadSeq (Emb r) Set.univ seq:=by
  refine ⟨fun n=>Set.mem_univ _,?_⟩
  intro i j hij hemb
  exact hpair ⟨i,j,hij,hemb⟩
 obtain ⟨f,hf,hmin⟩:=
  exists_min_bad_of_exists_bad (Emb r) size Set.univ ⟨seq,hbad⟩
 have hchildren:=zz5o f hf hmin
 obtain ⟨i,j,hij,hemb⟩:=zz7w hrt hr f hchildren
 exact hf.2 i j hij hemb
theorem zz42
  {β:Type v} {s:β→ β→ Prop}
  (hrt:Transitive r)
  (hr:WellQuasiOrdered r)
  (f:β→ BTree α)
  (hf:∀ x y,Emb r (f x) (f y)→ s x y):
  WellQuasiOrdered s:=by
 intro seq
 obtain ⟨i,j,hij,hemb⟩:=
  zz7r hrt hr (fun n=>f (seq n))
 exact ⟨i,j,hij,hf (seq i) (seq j) hemb⟩
end BTree
end BvasReach.M4
end
section
namespace BvasReach.M4
variable {d:ℕ}
def Diamond {T A:Type*} [Add A]
    (r:T→ T→ Prop) (f:T→ A):Prop:=
  ∀ x a b,r x a→ r x b →
    ∃ y,r a y∧ r b y∧ f x+ f y=f a+ f b
structure WSVAS (d:ℕ) where
 Transition:Type
 le:Transition→ Transition→ Prop
 refl:Reflexive le
 trans:Transitive le
 wqo:WellQuasiOrdered le
 action:Transition→ ZVec d
 action_mono:∀ {s t},le s t→ action s≤ action t
 action_diamond:Diamond le action
instance WSVAS.transitionIsPreorder (V:WSVAS d):
  IsPreorder V.Transition V.le where
 refl:=V.refl
 trans:=fun _ _ _ hab hbc=>V.trans hab hbc
inductive ListEmbedding {α β:Type*} (r:α→ β→ Prop):
  List α→ List β→ Prop where
 | nil (ys:List β):ListEmbedding r [] ys
 | skip {xs:List α} {y:β} {ys:List β}:
   ListEmbedding r xs ys→ ListEmbedding r xs (y :: ys)
 | cons {x:α} {xs:List α} {y:β} {ys:List β}:
   r x y →
   ListEmbedding r xs ys →
   ListEmbedding r (x :: xs) (y :: ys)
namespace ListEmbedding
variable {α β:Type*}
variable {r:α→ β→ Prop}
variable {xs:List α} {ys:List β}
theorem zz8t
  (h:ListEmbedding r xs []):xs=[]:=by
 cases h
 rfl
theorem prepend (pre:List β) (h:ListEmbedding r xs ys):
  ListEmbedding r xs (pre ++ ys):=by
 induction pre with
 | nil =>
   exact h
 | cons y pre ih =>
   exact .skip ih
theorem append
  {xs₁ xs₂:List α} {ys₁ ys₂:List β}
  (h₁:ListEmbedding r xs₁ ys₁)
  (h₂:ListEmbedding r xs₂ ys₂):
  ListEmbedding r (xs₁ ++ xs₂) (ys₁ ++ ys₂):=by
 induction h₁ with
 | nil ys₁ =>
   simpa only [List.nil_append] using prepend ys₁ h₂
 | skip h ih =>
   exact .skip ih
 | cons hxy h ih =>
   exact .cons hxy ih
theorem suffix (h:ListEmbedding r xs ys) (post:List β):
  ListEmbedding r xs (ys ++ post):=by
 simpa only [List.append_nil] using
  append h (ListEmbedding.nil (r:=r) post)
theorem refl {r:α→ α→ Prop} (hr:Reflexive r)
  (xs:List α):
  ListEmbedding r xs xs:=by
 induction xs with
 | nil =>
   exact .nil []
 | cons x xs ih =>
   exact .cons (hr x) ih
theorem trans {r:α→ α→ Prop} (hr:Transitive r)
  {xs ys zs:List α}
  (hxy:ListEmbedding r xs ys)
  (hyz:ListEmbedding r ys zs):
  ListEmbedding r xs zs:=by
 induction hyz generalizing xs with
 | nil zs =>
   have hx:xs=[]:=zz8t hxy
   subst xs
   exact .nil zs
 | skip h ih =>
   exact .skip (ih hxy)
 | cons hab h ih =>
   cases hxy with
   | nil =>
     exact .nil _
   | skip hxy =>
     exact .skip (ih hxy)
   | cons hxa hxy =>
     exact .cons (hr hxa hab) (ih hxy)
theorem iff_exists_forall₂_sublist:
  ListEmbedding r xs ys ↔
   ∃ zs,List.Forall₂ r xs zs∧ zs.Sublist ys:=by
 constructor
 ·intro h
  induction h with
  | nil ys =>
    exact ⟨[], .nil,List.nil_sublist ys⟩
  | @skip xs y ys h ih =>
    obtain ⟨zs,hrel,hsub⟩:=ih
    exact ⟨zs,hrel,List.Sublist.cons y hsub⟩
  | @cons x xs y ys hxy h ih =>
    obtain ⟨zs,hrel,hsub⟩:=ih
    exact ⟨y :: zs, .cons hxy hrel,List.Sublist.cons₂ y hsub⟩
 ·rintro ⟨zs,hrel,hsub⟩
  induction hsub generalizing xs with
  | slnil =>
    cases hrel
    exact .nil []
  | cons y hsub ih =>
    exact .skip (ih hrel)
  | cons_cons y hsub ih =>
    cases hrel with
    | cons hxy hrel =>
      exact .cons hxy (ih hrel)
theorem iff_sublistForall₂:
  ListEmbedding r xs ys↔ List.SublistForall₂ r xs ys:=by
 rw [List.sublistForall₂_iff]
 exact iff_exists_forall₂_sublist
end ListEmbedding
private theorem zz24 (x a:NVec d):
  x≤ x+ a:=by
 intro i
 change x i≤ x i+ a i
 omega
private theorem zz7c
  (a:NVec d) {b c:NVec d} (h:c≤ b):
  BvasReach.toZ (a+(b - c)) =
   BvasReach.toZ a+ BvasReach.toZ b - BvasReach.toZ c:=by
 funext i
 have hi:c i≤ b i:=h i
 change ((a i+(b i - c i):ℕ):ℤ) =
  (a i:ℤ)+(b i:ℤ) - (c i:ℤ)
 omega
private theorem zzag
  {a b c:NVec d} (ha:c≤ a) (hb:c≤ b):
  a+(b - c)=b+(a - c):=by
 funext i
 have hai:c i≤ a i:=ha i
 have hbi:c i≤ b i:=hb i
 change a i+(b i - c i)=b i+(a i - c i)
 omega
abbrev TransitionLabel (V:WSVAS d):=
 NVec d× V.Transition× NVec d
def transitionLabelLE (V:WSVAS d)
    (a b:TransitionLabel V):Prop:=
  a.1≤ b.1∧ V.le a.2.1 b.2.1∧ a.2.2≤ b.2.2
theorem zz2t (V:WSVAS d):
  Reflexive (transitionLabelLE V):=by
 intro a
 exact ⟨le_rfl,V.refl _,le_rfl⟩
theorem zz2f (V:WSVAS d):
  Transitive (transitionLabelLE V):=by
 intro a b c hab hbc
 exact ⟨le_trans hab.1 hbc.1,
  V.trans hab.2.1 hbc.2.1,
  le_trans hab.2.2 hbc.2.2⟩
instance transitionLabelIsPreorder (V:WSVAS d):
  IsPreorder (TransitionLabel V) (transitionLabelLE V) where
 refl:=zz2t V
 trans:=fun _ _ _ hab hbc=>zz2f V hab hbc
inductive WPath (V:WSVAS d):NVec d→ NVec d→ Type where
 | nil (c:NVec d):WPath V c c
 | cons {a b c:NVec d}
   (transition:V.Transition)
   (step:
    BvasReach.toZ b =
     BvasReach.toZ a+ V.action transition)
   (tail:WPath V b c):
   WPath V a c
namespace WPath
variable {V:WSVAS d}
variable {a b c e:NVec d}
def encode {a b:NVec d}
    (p:WPath V a b):List (TransitionLabel V):=
  match p with
  | .nil _=>[]
  | @WPath.cons _ _ x y _ t _ tail =>
      (x,t,y) :: encode tail
@[simp]
theorem encode_nil (c:NVec d):
  (WPath.nil (V:=V) c).encode=[]:=rfl
@[simp]
theorem encode_cons
  (t:V.Transition)
  (h:BvasReach.toZ b=BvasReach.toZ a+ V.action t)
  (p:WPath V b c):
  (WPath.cons t h p).encode=(a,t,b) :: p.encode:=rfl
def length (p:WPath V a b):ℕ:=
 p.encode.length
def raise {a b:NVec d}
    (p:WPath V a b) (x:NVec d):
    WPath V (a+ x) (b+ x):=
  match p with
  | .nil c => .nil (c+ x)
  | .cons t h tail =>
      .cons t (zz5f h x) (raise tail x)
def append {a b c:NVec d}
    (p:WPath V a b) (q:WPath V b c):
    WPath V a c:=
  match p with
  | .nil _=>q
  | .cons t h tail => .cons t h (append tail q)
def appendEq
    (p:WPath V a b) (q:WPath V c e)
    (h:b=c):WPath V a e:=by
  subst c
  exact p.append q
@[simp]
theorem encode_append
  (p:WPath V a b) (q:WPath V b c):
  (p.append q).encode=p.encode ++ q.encode:=by
 induction p with
 | nil =>
   rfl
 | cons t h tail ih =>
   simp only [append,encode_cons,List.cons_append,ih]
@[simp]
theorem zz7k
  (p:WPath V a b) (q:WPath V c e)
  (h:b=c):
  (p.appendEq q h).encode=p.encode ++ q.encode:=by
 subst c
 exact encode_append p q
@[simp]
theorem length_append
  (p:WPath V a b) (q:WPath V b c):
  (p.append q).length=p.length+ q.length:=by
 simp only [length,encode_append,List.length_append]
def Emb
    {a b c e:NVec d}
    (p:WPath V a b) (q:WPath V c e):Prop:=
  a≤ c∧ b≤ e ∧
    ListEmbedding (transitionLabelLE V) p.encode q.encode
theorem emb_refl (p:WPath V a b):
  Emb p p:=
 ⟨le_rfl,le_rfl,
  ListEmbedding.refl (zz2t V) p.encode⟩
theorem emb_trans
  {a₀ a₁ b₀ b₁ c₀ c₁:NVec d}
  {p:WPath V a₀ a₁}
  {q:WPath V b₀ b₁}
  {r:WPath V c₀ c₁}
  (hpq:Emb p q) (hqr:Emb q r):
  Emb p r:=
 ⟨le_trans hpq.1 hqr.1,
  le_trans hpq.2.1 hqr.2.1,
  ListEmbedding.trans (zz2f V)
   hpq.2.2 hqr.2.2⟩
theorem zz2w
  (p:WPath V a b) (x:NVec d):
  ListEmbedding (transitionLabelLE V)
   p.encode (p.raise x).encode:=by
 induction p with
 | nil c =>
   exact .nil []
 | @cons a b c t h tail ih =>
   exact .cons
    ⟨zz24 a x,V.refl t,zz24 b x⟩
    ih
end WPath
structure WRun (V:WSVAS d) where
 src:NVec d
 tgt:NVec d
 path:WPath V src tgt
namespace WRun
variable {V:WSVAS d}
def ofPath {a b:NVec d} (p:WPath V a b):WRun V:=
 ⟨a,b,p⟩
def nil (c:NVec d):WRun V:=
 ofPath (.nil c)
def encode (ρ:WRun V):List (TransitionLabel V):=
 ρ.path.encode
def length (ρ:WRun V):ℕ:=
 ρ.encode.length
def dirZ (ρ:WRun V):ZVec d× ZVec d:=
 (BvasReach.toZ ρ.src,BvasReach.toZ ρ.tgt)
def raise (ρ:WRun V) (x:NVec d):WRun V:=
 ofPath (ρ.path.raise x)
def append (ρ σ:WRun V) (h:ρ.tgt=σ.src):WRun V:=
 ofPath (ρ.path.appendEq σ.path h)
def prepend
    (a:NVec d) (t:V.Transition) (ρ:WRun V)
    (h:BvasReach.toZ ρ.src=BvasReach.toZ a+ V.action t):
    WRun V:=
  ofPath (.cons t h ρ.path)
def bridge
    (ρ σ:WRun V) (t:V.Transition)
    (h:BvasReach.toZ σ.src =
      BvasReach.toZ ρ.tgt+ V.action t):
    WRun V:=
  ofPath (ρ.path.append (.cons t h σ.path))
@[simp]
theorem src_nil (c:NVec d):
  (nil (V:=V) c).src=c:=rfl
@[simp]
theorem tgt_nil (c:NVec d):
  (nil (V:=V) c).tgt=c:=rfl
@[simp]
theorem encode_nil (c:NVec d):
  (nil (V:=V) c).encode=[]:=rfl
@[simp]
theorem length_nil (c:NVec d):
  (nil (V:=V) c).length=0:=rfl
@[simp]
theorem src_raise (ρ:WRun V) (x:NVec d):
  (ρ.raise x).src=ρ.src+ x:=rfl
@[simp]
theorem tgt_raise (ρ:WRun V) (x:NVec d):
  (ρ.raise x).tgt=ρ.tgt+ x:=rfl
@[simp]
theorem dirZ_raise (ρ:WRun V) (x:NVec d):
  (ρ.raise x).dirZ =
   ρ.dirZ+(BvasReach.toZ x,BvasReach.toZ x):=by
 apply Prod.ext
 ·exact toZ_add ρ.src x
 ·exact toZ_add ρ.tgt x
@[simp]
theorem src_append
  (ρ σ:WRun V) (h:ρ.tgt=σ.src):
  (ρ.append σ h).src=ρ.src:=rfl
@[simp]
theorem tgt_append
  (ρ σ:WRun V) (h:ρ.tgt=σ.src):
  (ρ.append σ h).tgt=σ.tgt:=rfl
@[simp]
theorem encode_append
  (ρ σ:WRun V) (h:ρ.tgt=σ.src):
  (ρ.append σ h).encode=ρ.encode ++ σ.encode:=
 WPath.zz7k ρ.path σ.path h
@[simp]
theorem length_append
  (ρ σ:WRun V) (h:ρ.tgt=σ.src):
  (ρ.append σ h).length=ρ.length+ σ.length:=by
 simp only [length,encode_append,List.length_append]
@[simp]
theorem encode_prepend
  (a:NVec d) (t:V.Transition) (ρ:WRun V)
  (h:BvasReach.toZ ρ.src=BvasReach.toZ a+ V.action t):
  (prepend a t ρ h).encode =
   (a,t,ρ.src) :: ρ.encode:=rfl
@[simp]
theorem encode_bridge
  (ρ σ:WRun V) (t:V.Transition)
  (h:BvasReach.toZ σ.src =
   BvasReach.toZ ρ.tgt+ V.action t):
  (bridge ρ σ t h).encode =
   ρ.encode ++(ρ.tgt,t,σ.src) :: σ.encode:=
 WPath.encode_append ρ.path (.cons t h σ.path)
end WRun
def WRunEmb {V:WSVAS d} (ρ σ:WRun V):Prop:=
 WPath.Emb ρ.path σ.path
variable {V:WSVAS d}
theorem zza3 (ρ:WRun V):
  WRunEmb ρ ρ:=
 WPath.emb_refl ρ.path
theorem zz9g {ρ σ τ:WRun V}
  (hρσ:WRunEmb ρ σ) (hστ:WRunEmb σ τ):
  WRunEmb ρ τ:=
 WPath.emb_trans hρσ hστ
instance wrunEmbIsPreorder:
  IsPreorder (WRun V) WRunEmb where
 refl:=zza3
 trans:=fun _ _ _ h₁ h₂=>zz9g h₁ h₂
namespace WPath
variable {a b:NVec d}
theorem split_first
    (p:WPath V a b)
    {label:TransitionLabel V}
    {rest:List (TransitionLabel V)}
    (h:
      ListEmbedding (transitionLabelLE V)
        (label :: rest) p.encode):
    ∃ (x y:NVec d) (u:V.Transition)
      (p₀:WPath V a x) (p₁:WPath V y b),
      BvasReach.toZ y=BvasReach.toZ x+ V.action u ∧
      p.encode=p₀.encode ++(x,u,y) :: p₁.encode ∧
      transitionLabelLE V label (x,u,y) ∧
      ListEmbedding (transitionLabelLE V) rest p₁.encode:=by
  revert h
  induction p with
  | nil a =>
      intro h
      change ListEmbedding (transitionLabelLE V) (label :: rest) [] at h
      cases h
  | @cons a m b u hu tail ih =>
      intro h
      change ListEmbedding (transitionLabelLE V)
        (label :: rest) ((a,u,m) :: tail.encode) at h
      cases h with
      | skip h =>
          obtain ⟨x,y,v,p₀,p₁,hv,heq,hlabel,hrest⟩:=ih h
          refine ⟨x,y,v, .cons u hu p₀,p₁,
            hv,?_,hlabel,hrest⟩
          change (a,u,m) :: tail.encode =
            (a,u,m) :: (p₀.encode ++(x,v,y) :: p₁.encode)
          exact congrArg (List.cons (a,u,m)) heq
      | cons hlabel hrest =>
          exact ⟨a,m,u, .nil a,tail,
            hu,rfl,hlabel,hrest⟩
end WPath
private theorem zza2
  {α:Type*} {r:α→ α→ Prop}
  (h:WellQuasiOrdered r):
  (Set.univ:Set α).PartiallyWellOrderedOn r:=by
 rw [Set.partiallyWellOrderedOn_iff_exists_lt]
 intro f hf
 exact h f
private theorem zz5b
  {α β:Type*}
  {r:α→ α→ Prop} {s:β→ β→ Prop}
  [IsPreorder α r]
  (hr:WellQuasiOrdered r) (hs:WellQuasiOrdered s):
  WellQuasiOrdered
   (fun a b:α× β=>r a.1 b.1∧ s a.2 b.2):=by
 intro f
 obtain ⟨g,hg⟩:=
  (zza2 hr).exists_monotone_subseq
   (f:=fun n=>(f n).1)
   (fun _=>Set.mem_univ _)
 obtain ⟨i,j,hij,hsij⟩:=hs (fun n=>(f (g n)).2)
 exact ⟨g i,g j,g.lt_iff_lt.2 hij,
  hg i j (Nat.le_of_lt hij),hsij⟩
private theorem zz5c:
    WellQuasiOrdered ((· ≤ ·):NVec d→ NVec d→ Prop):=by
  first
  | exact Pi.wellQuasiOrderedLE
  | exact (Pi.wellQuasiOrderedLE:
      WellQuasiOrderedLE (NVec d)).wqo
  | letI:WellQuasiOrderedLE (NVec d):=Pi.wellQuasiOrderedLE
    exact wellQuasiOrdered_le
theorem zz8g (V:WSVAS d):
  WellQuasiOrdered (transitionLabelLE V):=by
 exact zz5b (zz5c (d:=d))
  (zz5b V.wqo (zz5c (d:=d)))
theorem zz8z (V:WSVAS d):
  WellQuasiOrdered
   (ListEmbedding (transitionLabelLE V)):=by
 have hlabels:
   (Set.univ:Set (TransitionLabel V)).PartiallyWellOrderedOn
    (transitionLabelLE V):=
  zza2 (zz8g V)
 have hwords:
   Set.PartiallyWellOrderedOn
    {l:List (TransitionLabel V) |
     ∀ x,x∈ l→ x∈(Set.univ:Set (TransitionLabel V))}
    (List.SublistForall₂ (transitionLabelLE V)):=
  Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂
   (transitionLabelLE V) hlabels
 rw [Set.partiallyWellOrderedOn_iff_exists_lt] at hwords
 intro f
 obtain ⟨i,j,hij,hsub⟩:=
  hwords f (fun _ _ _=>Set.mem_univ _)
 exact ⟨i,j,hij,ListEmbedding.iff_sublistForall₂.2 hsub⟩
theorem wrunEmb_wqo:
  WellQuasiOrdered (@WRunEmb d V):=by
 have hp:
   WellQuasiOrdered
    (fun a b:
     NVec d× NVec d× List (TransitionLabel V) =>
     a.1≤ b.1 ∧
     a.2.1≤ b.2.1 ∧
     ListEmbedding (transitionLabelLE V) a.2.2 b.2.2):=
  zz5b (zz5c (d:=d))
   (zz5b (zz5c (d:=d))
    (zz8z V))
 intro f
 obtain ⟨i,j,hij,h⟩:=
  hp (fun n=>((f n).src,(f n).tgt,(f n).encode))
 exact ⟨i,j,hij,h⟩
namespace WPath
theorem zz6e
    (c:NVec d)
    {a₀ a₁ b₀ b₁:NVec d}
    (p:WPath V a₀ a₁) (q:WPath V b₀ b₁)
    (ha₀:c≤ a₀) (ha₁:c≤ a₁)
    (hb₀:c≤ b₀) (hb₁:c≤ b₁):
    ∃ (s t:NVec d) (r:WPath V s t),
      Emb p r∧ Emb q r ∧
      BvasReach.toZ c+ BvasReach.toZ s =
        BvasReach.toZ a₀+ BvasReach.toZ b₀ ∧
      BvasReach.toZ c+ BvasReach.toZ t =
        BvasReach.toZ a₁+ BvasReach.toZ b₁:=by
  have hjoin:
      a₁+(b₀ - c)=b₀+(a₁ - c):=
    zzag ha₁ hb₀
  let r:WPath V (a₀+(b₀ - c)) (b₁+(a₁ - c)):=
    (p.raise (b₀ - c)).appendEq (q.raise (a₁ - c)) hjoin
  have hr:
      r.encode =
        (p.raise (b₀ - c)).encode ++
          (q.raise (a₁ - c)).encode:=
    zz7k (p.raise (b₀ - c)) (q.raise (a₁ - c)) hjoin
  have hpr:Emb p r:=by
    refine ⟨zz24 a₀ (b₀ - c),?_,?_⟩
    · intro i
      have hi:c i≤ b₁ i:=hb₁ i
      change a₁ i≤ b₁ i+(a₁ i - c i)
      omega
    · rw [hr]
      exact ListEmbedding.suffix
        (zz2w p (b₀ - c))
        (q.raise (a₁ - c)).encode
  have hqr:Emb q r:=by
    refine ⟨?_,zz24 b₁ (a₁ - c),?_⟩
    · intro i
      have hi:c i≤ a₀ i:=ha₀ i
      change b₀ i≤ a₀ i+(b₀ i - c i)
      omega
    · rw [hr]
      exact ListEmbedding.prepend
        (p.raise (b₀ - c)).encode
        (zz2w q (a₁ - c))
  refine ⟨a₀+(b₀ - c),b₁+(a₁ - c),r,
    hpr,hqr,?_,?_⟩
  · rw [zz7c a₀ hb₀]
    abel
  · rw [zz7c b₁ ha₁]
    abel
theorem amalgamation
    {x y:NVec d} (p:WPath V x y):
    ∀ {a₀ a₁ b₀ b₁:NVec d}
      (α:WPath V a₀ a₁) (β:WPath V b₀ b₁),
      Emb p α→ Emb p β →
      ∃ (s t:NVec d) (σ:WPath V s t),
        Emb α σ∧ Emb β σ ∧
        BvasReach.toZ x+ BvasReach.toZ s =
          BvasReach.toZ a₀+ BvasReach.toZ b₀ ∧
        BvasReach.toZ y+ BvasReach.toZ t =
          BvasReach.toZ a₁+ BvasReach.toZ b₁:=by
  induction p with
  | nil c =>
      intro a₀ a₁ b₀ b₁ α β hα hβ
      exact zz6e c α β
        hα.1 hα.2.1 hβ.1 hβ.2.1
  | @cons x y z u hu tail ih =>
      intro a₀ a₁ b₀ b₁ α β hα hβ
      obtain ⟨ax,ay,v,α₀,α₁,
        hv,hαencode,hαlabel,hαrest⟩:=
        split_first α hα.2.2
      obtain ⟨bx,by_,w,β₀,β₁,
        hw,hβencode,hβlabel,hβrest⟩:=
        split_first β hβ.2.2
      have htailα:Emb tail α₁:=
        ⟨hαlabel.2.2,hα.2.1,hαrest⟩
      have htailβ:Emb tail β₁:=
        ⟨hβlabel.2.2,hβ.2.1,hβrest⟩
      obtain ⟨s₀,t₀,σ₀,hα₀,hβ₀,hsrc₀,htgt₀⟩:=
        zz6e x α₀ β₀
          hα.1 hαlabel.1 hβ.1 hβlabel.1
      obtain ⟨s₁,t₁,σ₁,hα₁,hβ₁,hsrc₁,htgt₁⟩:=
        ih α₁ β₁ htailα htailβ
      obtain ⟨u',hvu',hwu',hdiamond⟩:=
        V.action_diamond u v w hαlabel.2.1 hβlabel.2.1
      have hstep:
          BvasReach.toZ s₁ =
            BvasReach.toZ t₀+ V.action u':=by
        funext i
        have hgap:=congrFun htgt₀ i
        have htail:=congrFun hsrc₁ i
        have hbase:=congrFun hu i
        have ha:=congrFun hv i
        have hb:=congrFun hw i
        have hd:=congrFun hdiamond i
        simp only [Pi.add_apply] at hgap htail hbase ha hb hd ⊢
        omega
      let σ:WPath V s₀ t₁:=
        σ₀.append (.cons u' hstep σ₁)
      have hασ:Emb α σ:=by
        refine ⟨hα₀.1,hα₁.2.1,?_⟩
        change ListEmbedding (transitionLabelLE V)
          α.encode (σ₀.append (.cons u' hstep σ₁)).encode
        rw [hαencode,encode_append]
        exact ListEmbedding.append hα₀.2.2
          (.cons ⟨hα₀.2.1,hvu',hα₁.1⟩ hα₁.2.2)
      have hβσ:Emb β σ:=by
        refine ⟨hβ₀.1,hβ₁.2.1,?_⟩
        change ListEmbedding (transitionLabelLE V)
          β.encode (σ₀.append (.cons u' hstep σ₁)).encode
        rw [hβencode,encode_append]
        exact ListEmbedding.append hβ₀.2.2
          (.cons ⟨hβ₀.2.1,hwu',hβ₁.1⟩ hβ₁.2.2)
      exact ⟨s₀,t₁,σ,hασ,hβσ,hsrc₀,htgt₁⟩
end WPath
theorem zz9n
    {ρ α β:WRun V}
    (hρα:WRunEmb ρ α)
    (hρβ:WRunEmb ρ β):
    ∃ σ,WRunEmb α σ∧ WRunEmb β σ ∧
      ρ.dirZ+ σ.dirZ=α.dirZ+ β.dirZ:=by
  obtain ⟨s,t,p,hα,hβ,hsrc,htgt⟩:=
    WPath.amalgamation ρ.path α.path β.path hρα hρβ
  refine ⟨WRun.ofPath p,hα,hβ,?_⟩
  apply Prod.ext
  · exact hsrc
  · exact htgt
theorem wrun_pump
    {ρ σ:WRun V}
    (h:WRunEmb ρ σ)
    (r:ℕ) (hr:0< r):
    ∃ τ,WRunEmb σ τ ∧
      τ.dirZ=ρ.dirZ+ r•(σ.dirZ - ρ.dirZ):=by
  have aux:
      ∀ n:ℕ,∃ τ,WRunEmb σ τ ∧
        τ.dirZ=ρ.dirZ+(n+1)•(σ.dirZ - ρ.dirZ):=by
    intro n
    induction n with
    | zero =>
        refine ⟨σ,zza3 σ,?_⟩
        simp only [zero_add,one_nsmul]
        abel
    | succ n ih =>
        obtain ⟨τ,hστ,hτ⟩:=ih
        have hρτ:WRunEmb ρ τ:=zz9g h hστ
        obtain ⟨υ,hσυ,hτυ,hsum⟩:=
          zz9n h hρτ
        have hυ:
            υ.dirZ=σ.dirZ+ τ.dirZ - ρ.dirZ:=by
          calc
            υ.dirZ =
                (ρ.dirZ+ υ.dirZ) - ρ.dirZ:=by abel
            _=(σ.dirZ+ τ.dirZ) - ρ.dirZ:=by rw [hsum]
        refine ⟨υ,hσυ,?_⟩
        rw [hυ,hτ]
        simp only [Nat.succ_eq_add_one,add_nsmul,one_nsmul]
        abel
  obtain ⟨n,hn⟩:∃ n:ℕ,r=n+1:=
    ⟨r - 1,by omega⟩
  subst r
  exact aux n
end BvasReach.M4
end
section
noncomputable section
namespace BvasReach.M4
open scoped BigOperators Pointwise
universe u
variable {d:ℕ}
def dotQ (a x:QVec d):ℚ:=
 ∑ i,a i* x i
def dotZQ (a:ZVec d) (x:QVec d):ℚ:=
 dotQ (zToQ a) x
namespace MinkowskiWeylAux
noncomputable local instance propDecidable₁ (p:Prop):Decidable p:=Classical.propDecidable p
@[simp]
theorem zz3j (x:QVec d):
  dotQ (0:QVec d) x=0:=by
 simp [dotQ]
@[simp]
theorem dotQ_zero_right (x:QVec d):
  dotQ x (0:QVec d)=0:=by
 simp [dotQ]
theorem dotQ_comm (x y:QVec d):
  dotQ x y=dotQ y x:=by
 unfold dotQ
 apply Finset.sum_congr rfl
 intro i hi
 exact mul_comm _ _
theorem dotQ_add_left (a b x:QVec d):
  dotQ (a+ b) x=dotQ a x+ dotQ b x:=by
 simp [dotQ,add_mul,Finset.sum_add_distrib]
theorem zz5i (t:ℚ) (a x:QVec d):
  dotQ (t• a) x=t*(dotQ a x):=by
 simp [dotQ,Finset.mul_sum,mul_assoc]
theorem zz0o (t:ℚ) (a x:QVec d):
  dotQ a (t• x)=t*(dotQ a x):=by
 rw [dotQ_comm,zz5i,dotQ_comm x a]
theorem zz10 (a x:QVec d):
  dotQ (-a) x = -(dotQ a x):=by
 simp [dotQ,Finset.sum_neg_distrib]
theorem dotQ_sum_left {I:Type*} [Fintype I]
  (a:I→ QVec d) (x:QVec d):
  dotQ (∑ i,a i) x = ∑ i,dotQ (a i) x:=by
 classical
 simp only [dotQ,Finset.sum_apply,Finset.sum_mul]
 exact Finset.sum_comm
theorem dotQ_single (j:Fin d) (t:ℚ) (x:QVec d):
  dotQ (Pi.single j t) x=t* x j:=by
 classical
 simp [dotQ,Pi.single_apply]
theorem dotZQ_zToQ (a z:ZVec d):
  dotZQ a (zToQ z)=(dot a z:ℚ):=by
 simp [dotZQ,dotQ,dot,zToQ_apply]
def tail (x:QVec (d+1)):QVec d:=
 fun i=>x i.succ
theorem cons_head_tail (x:QVec (d+1)):
  Fin.cons (x 0) (tail x)=x:=by
 funext i
 refine Fin.cases ?_ (fun j=>?_) i <;> rfl
theorem dotQ_cons (a:QVec (d+1)) (t:ℚ) (x:QVec d):
  dotQ a (Fin.cons t x)=a 0* t+ dotQ (tail a) x:=by
 simp [dotQ,Fin.sum_univ_succ,tail]
theorem one_variable {R:Type u} [Fintype R]
  (a b:R→ ℚ):
  (∃ t:ℚ,∀ r,a r* t≤ b r) ↔
   (∀ r,a r=0→0≤ b r) ∧
   (∀ n p,a n<0→0< a p →
    0≤ a p* b n - a n* b p):=by
 classical
 constructor
 ·rintro ⟨t,ht⟩
  constructor
  ·intro r hr
   simpa [hr] using ht r
  ·intro n p hn hp
   have h₁:=
    mul_le_mul_of_nonneg_left (ht n) (le_of_lt hp)
   have h₂:=
    mul_le_mul_of_nonneg_left (ht p) (le_of_lt (neg_pos.mpr hn))
   nlinarith
 ·rintro ⟨hzero,hpair⟩
  let L:Finset ℚ:=
   (Finset.univ.filter (fun r=>a r<0)).image
    (fun r=>b r / a r)
  let U:Finset ℚ:=
   (Finset.univ.filter (fun r=>0< a r)).image
    (fun r=>b r / a r)
  have lower_mem (r:R) (hr:a r<0):
    b r / a r∈ L:=by
   exact Finset.mem_image.mpr
    ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ r,hr⟩,rfl⟩
  have upper_mem (r:R) (hr:0< a r):
    b r / a r∈ U:=by
   exact Finset.mem_image.mpr
    ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ r,hr⟩,rfl⟩
  have hLU:
    ∀ l∈ L,∀ u∈ U,l≤ u:=by
   intro l hl u hu
   rcases Finset.mem_image.mp hl with ⟨n,hn,rfl⟩
   rcases Finset.mem_image.mp hu with ⟨p,hp,rfl⟩
   have hn':a n<0:=(Finset.mem_filter.mp hn).2
   have hp':0< a p:=(Finset.mem_filter.mp hp).2
   have hn'':0< -a n:=by linarith
   rw [show b n / a n=(-b n) / (-a n) from (neg_div_neg_eq _ _).symm,
    div_le_div_iff₀ hn'' hp']
   nlinarith [hpair n p hn' hp']
  by_cases hL:L.Nonempty
  ·refine ⟨L.max' hL,?_⟩
   intro r
   rcases lt_trichotomy (a r) 0 with hr | hr | hr
   ·have hbound:b r / a r≤ L.max' hL:=by
     exact Finset.le_max' L _ (lower_mem r hr)
    have:=(div_le_iff_of_neg hr).1 hbound
    simpa [mul_comm] using this
   ·simpa [hr] using hzero r hr
   ·have hbound:L.max' hL≤ b r / a r:=by
     exact hLU _ (Finset.max'_mem L hL) _ (upper_mem r hr)
    have:=(le_div_iff₀ hr).1 hbound
    simpa [mul_comm] using this
  ·let U₀:Finset ℚ:=insert 0 U
   have hU₀:U₀.Nonempty:=⟨0,Finset.mem_insert_self _ _⟩
   refine ⟨U₀.min' hU₀,?_⟩
   intro r
   rcases lt_trichotomy (a r) 0 with hr | hr | hr
   ·exact (hL ⟨_,lower_mem r hr⟩).elim
   ·simpa [hr] using hzero r hr
   ·have hbound:U₀.min' hU₀≤ b r / a r:=by
     exact Finset.min'_le U₀ _
      (Finset.mem_insert_of_mem (upper_mem r hr))
    have:=(le_div_iff₀ hr).1 hbound
    simpa [mul_comm] using this
abbrev FMIndex {R:Type u} (a:R→ ℚ):=
 {r:R // a r=0} ⊕
  ({r:R // a r<0}× {r:R // 0< a r})
def fmWeight {R:Type u} (a:R→ ℚ):
    FMIndex a→ R→ ℚ:=by
  classical
  exact fun s r =>
    match s with
    | .inl z=>if r=z.1 then 1 else 0
    | .inr np =>
        (if r=np.1.1 then a np.2.1 else 0) +
        (if r=np.2.1 then -a np.1.1 else 0)
def mix {R:Type u} [Fintype R]
    (a f:R→ ℚ) (s:FMIndex a):ℚ:=
  ∑ r,fmWeight a s r* f r
theorem fmWeight_nonneg {R:Type u}
  (a:R→ ℚ) (s:FMIndex a) (r:R):
  0≤ fmWeight a s r:=by
 classical
 cases s with
 | inl z =>
   simp only [fmWeight]
   split_ifs <;> norm_num
 | inr np =>
   have hn:=np.1.property
   have hp:=np.2.property
   simp only [fmWeight]
   split_ifs <;> linarith
@[simp]
theorem mix_inl {R:Type u} [Fintype R]
  (a f:R→ ℚ) (z:{r:R // a r=0}):
  mix a f (.inl z)=f z.1:=by
 classical
 simp [mix,fmWeight,ite_mul]
@[simp]
theorem mix_pair {R:Type u} [Fintype R]
  (a f:R→ ℚ)
  (np:{r:R // a r<0}× {r:R // 0< a r}):
  mix a f (.inr np) =
   a np.2.1* f np.1.1 - a np.1.1* f np.2.1:=by
 classical
 simp [mix,fmWeight,add_mul,ite_mul,
  Finset.sum_add_distrib,sub_eq_add_neg]
@[simp]
theorem mix_head {R:Type u} [Fintype R]
  (a:R→ ℚ) (s:FMIndex a):
  mix a a s=0:=by
 cases s with
 | inl z =>
   simpa using z.property
 | inr np =>
   rw [mix_pair]
   ring
def mixVec {R:Type u} [Fintype R]
    (a:R→ ℚ) (B:R→ QVec d):
    FMIndex a→ QVec d:=
  fun s j=>mix a (fun r=>B r j) s
theorem mixVec_dot {R:Type u} [Fintype R]
  (a:R→ ℚ) (B:R→ QVec d)
  (s:FMIndex a) (x:QVec d):
  dotQ (mixVec a B s) x=mix a (fun r=>dotQ (B r) x) s:=by
 classical
 simp only [mixVec,mix,dotQ,Finset.sum_mul,
  Finset.mul_sum,mul_assoc]
 exact Finset.sum_comm
def fmA {R:Type u} [Fintype R]
    (A:R→ QVec (d+1)):
    FMIndex (fun r=>A r 0)→ QVec d:=
  mixVec (fun r=>A r 0) (fun r=>tail (A r))
theorem fmA_dot {R:Type u} [Fintype R]
  (A:R→ QVec (d+1))
  (s:FMIndex (fun r=>A r 0)) (x:QVec d):
  dotQ (fmA A s) x =
   mix (fun r=>A r 0) (fun r=>dotQ (tail (A r)) x) s:=
 mixVec_dot _ _ _ _
theorem mix_sum {R:Type u} [Fintype R]
  (a f:R→ ℚ) (y:FMIndex a→ ℚ):
  (∑ r,(∑ s,y s* fmWeight a s r)* f r) =
   ∑ s,y s* mix a f s:=by
 classical
 simp only [mix,Finset.sum_mul,Finset.mul_sum,mul_assoc]
 exact Finset.sum_comm
theorem zz7g {R:Type u} [Fintype R]
  (A:R→ QVec (d+1)) (c:R→ ℚ) (x:QVec d):
  (∃ t:ℚ,∀ r,dotQ (A r) (Fin.cons t x)≤ c r) ↔
   ∀ s,dotQ (fmA A s) x≤ mix (fun r=>A r 0) c s:=by
 classical
 let a:R→ ℚ:=fun r=>A r 0
 let b:R→ ℚ:=fun r=>c r - dotQ (tail (A r)) x
 have hrewrite:
   (∃ t:ℚ,∀ r,dotQ (A r) (Fin.cons t x)≤ c r) ↔
    ∃ t:ℚ,∀ r,a r* t≤ b r:=by
  constructor
  ·rintro ⟨t,ht⟩
   refine ⟨t,?_⟩
   intro r
   have h:=ht r
   rw [dotQ_cons] at h
   dsimp [a,b]
   linarith
  ·rintro ⟨t,ht⟩
   refine ⟨t,?_⟩
   intro r
   rw [dotQ_cons]
   have h:=ht r
   dsimp [a,b] at h
   linarith
 rw [hrewrite,one_variable]
 constructor
 ·rintro ⟨hz,hp⟩ s
  cases s with
  | inl z =>
    have h:=hz z.1 z.property
    simp only [fmA_dot,mix_inl]
    dsimp [b] at h
    linarith
  | inr np =>
    have h:=hp np.1.1 np.2.1 np.1.property np.2.property
    simp only [fmA_dot,mix_pair]
    dsimp [a,b] at h
    nlinarith
 ·intro h
  constructor
  ·intro r hr
   have hh:=h (.inl ⟨r,hr⟩)
   simp only [fmA_dot,mix_inl] at hh
   dsimp [b]
   linarith
  ·intro n p hn hp
   have hh:=h (.inr (⟨n,hn⟩,⟨p,hp⟩))
   simp only [fmA_dot,mix_pair] at hh
   dsimp [a,b]
   nlinarith
theorem zzab {R:Type u} [Fintype R]
    (A:R→ QVec (d+1)) (c:R→ ℚ):
    (∃ x:QVec (d+1),∀ r,dotQ (A r) x≤ c r) ↔
      ∃ x:QVec d,
        ∀ s,dotQ (fmA A s) x≤ mix (fun r=>A r 0) c s:=by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨tail x,(zz7g A c (tail x)).1 ?_⟩
    refine ⟨x 0,?_⟩
    simpa only [cons_head_tail] using hx
  · rintro ⟨x,hx⟩
    rcases (zz7g A c x).2 hx with ⟨t,ht⟩
    exact ⟨Fin.cons t x,ht⟩
end MinkowskiWeylAux
open MinkowskiWeylAux
theorem rational_farkas (d:ℕ):
    ∀ {R:Type u} [Fintype R]
      (A:R→ QVec d) (c:R→ ℚ),
      (∃ x:QVec d,∀ r,dotQ (A r) x≤ c r) ∨
      (∃ y:R→ ℚ,
        (∀ r,0≤ y r) ∧
        (∑ r,y r• A r)=0 ∧
        (∑ r,y r* c r)<0):=by
  classical
  induction d with
  | zero =>
      intro R inst A c
      by_cases hc:∀ r,0≤ c r
      · left
        refine ⟨0,?_⟩
        intro r
        simpa [dotQ] using hc r
      · push_neg at hc
        rcases hc with ⟨r,hr⟩
        right
        refine ⟨fun i=>if i=r then 1 else 0,?_,?_,?_⟩
        · intro i
          dsimp only
          split_ifs <;> norm_num
        · ext j
          exact Fin.elim0 j
        · simpa [ite_mul] using hr
  | succ n ih =>
      intro R inst A c
      let a:R→ ℚ:=fun r=>A r 0
      rcases ih (fmA A) (mix a c) with hfeasible | hcertificate
      · left
        exact (zzab A c).2 hfeasible
      · rcases hcertificate with ⟨y,hy,hyA,hyc⟩
        let Y:R→ ℚ:=fun r => ∑ s,y s* fmWeight a s r
        right
        refine ⟨Y,?_,?_,?_⟩
        · intro r
          exact Finset.sum_nonneg
            (fun s _=>mul_nonneg (hy s) (fmWeight_nonneg a s r))
        · ext j
          refine Fin.cases ?_ (fun i=>?_) j
          · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
            change (∑ r,(∑ s,y s* fmWeight a s r)* a r)=0
            rw [mix_sum]
            simp only [Fintype.sum_sum_type]
            have h1:∀ x:{r:R // a r=0},y (Sum.inl x)* a ↑x=0:=by
              intro x
              rw [x.2,mul_zero]
            have h2:∀ x:{r:R // a r<0}× {r:R // 0< a r},
                y (Sum.inr x)*(A (↑x.2) 0* a ↑x.1 - A (↑x.1) 0* a ↑x.2)=0:=by
              intro x
              change y (Sum.inr x)*(a ↑x.2* a ↑x.1 - a ↑x.1* a ↑x.2)=0
              ring
            simp [h1,h2]
          · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
            change
              (∑ r,(∑ s,y s* fmWeight a s r)* A r i.succ)=0
            rw [mix_sum]
            have hi:=congrFun hyA i
            simpa only [Finset.sum_apply,Pi.smul_apply,
              smul_eq_mul,Pi.zero_apply,fmA,mixVec,tail] using hi
        · change (∑ r,(∑ s,y s* fmWeight a s r)* c r)<0
          rw [mix_sum]
          exact hyc
namespace MinkowskiWeylAux
noncomputable local instance propDecidable₂ (p:Prop):Decidable p:=Classical.propDecidable p
theorem zz4y (n:ℕ):
    ∀ {d:ℕ} {R:Type u} [Fintype R]
      (A:R→ QVec n) (B:R→ QVec d),
      ∃ E:Finset (QVec d),
        ∀ x:QVec d,
          (∃ z:QVec n,∀ r,dotQ (A r) z≤ dotQ (B r) x) ↔
            ∀ e∈ E,0≤ dotQ e x:=by
  classical
  induction n with
  | zero =>
      intro d R inst A B
      refine ⟨Finset.univ.image B,?_⟩
      intro x
      constructor
      · rintro ⟨z,hz⟩ e he
        rcases Finset.mem_image.mp he with ⟨r,hr,rfl⟩
        simpa [dotQ] using hz r
      · intro hx
        refine ⟨0,?_⟩
        intro r
        have hr:=hx (B r)
          (Finset.mem_image.mpr ⟨r,Finset.mem_univ r,rfl⟩)
        simpa [dotQ] using hr
  | succ n ih =>
      intro d R inst A B
      rcases ih (fmA A) (mixVec (fun r=>A r 0) B) with ⟨E,hE⟩
      refine ⟨E,?_⟩
      intro x
      rw [zzab]
      simpa only [mixVec_dot] using hE x
theorem zzad {I:Type*} [Fintype I]
  (C:RatCone d) (f:I→ QVec d)
  (hf:∀ i,f i∈ C):
  (∑ i,f i)∈ C:=by
 classical
 exact C.toAddSubmonoid.sum_mem (fun i _=>hf i)
theorem zz2u {I:Type*} [Fintype I]
    (g:I→ QVec d) (x:QVec d):
    x∈ coneSpan (Set.range g) ↔
      ∃ w:I→ ℚ,(∀ i,0≤ w i)∧ ∑ i,w i• g i=x:=by
  classical
  let D:RatCone d:=
    { carrier:={x | ∃ w:I→ ℚ,
        (∀ i,0≤ w i)∧ ∑ i,w i• g i=x}
      zero_mem':=by
        refine ⟨fun _=>0,?_,?_⟩
        · intro i
          exact le_rfl
        · simp
      add_mem':=by
        rintro x y ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
        refine ⟨fun i=>u i+ v i,?_,?_⟩
        · intro i
          exact add_nonneg (hu i) (hv i)
        · simp only [add_smul,Finset.sum_add_distrib]
      smul_mem:=by
        intro a x ha
        rintro ⟨w,hw,rfl⟩
        refine ⟨fun i=>a* w i,?_,?_⟩
        · intro i
          exact mul_nonneg ha (hw i)
        · simp only [mul_smul,Finset.smul_sum] }
  have hle:coneSpan (Set.range g)≤ D:=by
    apply coneSpan_le.2
    rintro _ ⟨j,rfl⟩
    refine ⟨fun i=>if i=j then 1 else 0,?_,?_⟩
    · intro i
      dsimp only
      split_ifs <;> norm_num
    · simp [ite_smul]
  constructor
  · intro hx
    exact hle hx
  · rintro ⟨w,hw,rfl⟩
    apply zzad
    intro i
    exact (coneSpan (Set.range g)).smul_mem (hw i)
      (zz0a _ ⟨i,rfl⟩)
def halfspaceCone (x:QVec d):RatCone d where
 carrier:={a | 0≤ dotQ a x}
 zero_mem':=by simp
 add_mem':=by
  intro a b ha hb
  change 0≤ dotQ (a+ b) x
  rw [dotQ_add_left]
  exact add_nonneg ha hb
 smul_mem:=by
  intro t a ht ha
  change 0≤ dotQ (t• a) x
  rw [zz5i]
  exact mul_nonneg ht ha
theorem zz50 {S:Set (QVec d)}
  (x:QVec d) (hS:∀ a∈ S,0≤ dotQ a x)
  {a:QVec d} (ha:a∈ coneSpan S):
  0≤ dotQ a x:=by
 have hle:coneSpan S≤ halfspaceCone x:=
  coneSpan_le.2 hS
 exact hle ha
theorem zz3r {α:Type*} (s:Finset α):
  ∃ k:ℕ,∃ g:Fin k→ α,Set.range g=(s:Set α):=by
 classical
 let e:=Fintype.equivFin ↥s
 refine ⟨Fintype.card ↥s,fun i=>(e.symm i).1,?_⟩
 ext x
 constructor
 ·rintro ⟨i,rfl⟩
  exact (e.symm i).2
 ·intro hx
  refine ⟨e ⟨x,hx⟩,?_⟩
  simp
theorem zz40 {C:RatCone d} (hC:C.FG):
    ∃ k:ℕ,∃ g:Fin k→ QVec d,
      coneSpan (Set.range g)=C:=by
  classical
  rcases hC with ⟨s,hs⟩
  have hs':coneSpan (s:Set (QVec d))=C:=by
    first
    | exact hs
    | exact hs.symm
  rcases zz3r s with ⟨k,g,hg⟩
  exact ⟨k,g,by rw [hg,hs']⟩
theorem zz9y {I:Type*} [Fintype I]
  (g:I→ QVec d):
  (coneSpan (Set.range g)).FG:=by
 classical
 have he:
   ((Finset.univ.image g:Finset (QVec d)):Set (QVec d)) =
    Set.range g:=by
  ext x
  simp
 refine ⟨Finset.univ.image g,?_⟩
 first
 | exact congrArg coneSpan he
 | exact (congrArg coneSpan he).symm
end MinkowskiWeylAux
theorem zz3x {I:Type*} [Fintype I]
    (g:I→ QVec d) (x:QVec d):
    x∈ coneSpan (Set.range g) ∨
      ∃ e:QVec d,(∀ i,0≤ dotQ e (g i))∧ dotQ e x<0:=by
  classical
  let A:Option I→ QVec d
    | none=>x
    | some i => -g i
  let c:Option I→ ℚ
    | none => -1
    | some _=>0
  rcases rational_farkas d A c with hfeasible | hcertificate
  · rcases hfeasible with ⟨e,he⟩
    right
    refine ⟨e,?_,?_⟩
    · intro i
      have hi:=he (some i)
      change dotQ (-g i) e≤0 at hi
      rw [zz10,dotQ_comm (g i) e] at hi
      linarith
    · have hi:=he none
      change dotQ x e≤ -1 at hi
      rw [dotQ_comm x e] at hi
      linarith
  · rcases hcertificate with ⟨y,hy,hyA,hyc⟩
    have hn:0< y none:=by
      have h : -(y none)<0:=by
        simpa [c,Fintype.sum_option] using hyc
      linarith
    have heq:
        y none• x = ∑ i,y (some i)• g i:=by
      apply sub_eq_zero.mp
      simpa [A,Fintype.sum_option,smul_neg,
        Finset.sum_neg_distrib,sub_eq_add_neg] using hyA
    have hx:
        (y none)⁻¹•(∑ i,y (some i)• g i)=x:=by
      rw [← heq,smul_smul,inv_mul_cancel₀ (ne_of_gt hn),one_smul]
    left
    rw [← hx]
    apply (coneSpan (Set.range g)).smul_mem
      (inv_nonneg.mpr (le_of_lt hn))
    apply zzad
    intro i
    exact (coneSpan (Set.range g)).smul_mem (hy (some i))
      (zz0a _ ⟨i,rfl⟩)
namespace MinkowskiWeylAux
theorem zz0n {C:RatCone d}
    (hC:C.FG):
    ∃ E:Finset (QVec d),
      ∀ x,x∈ C↔ ∀ e∈ E,0≤ dotQ e x:=by
  classical
  rcases zz40 hC with ⟨k,g,hg⟩
  let R:=Fin d ⊕ (Fin d ⊕ Fin k)
  let A:R→ QVec k
    | .inl j=>fun i=>g i j
    | .inr (.inl j) => -(fun i=>g i j)
    | .inr (.inr i)=>Pi.single i (-1)
  let B:R→ QVec d
    | .inl j=>Pi.single j 1
    | .inr (.inl j)=>Pi.single j (-1)
    | .inr (.inr _)=>0
  have hsystem (x:QVec d):
      (∃ w:QVec k,∀ r,dotQ (A r) w≤ dotQ (B r) x) ↔
        x∈ C:=by
    rw [← hg,zz2u]
    constructor
    · rintro ⟨w,hw⟩
      refine ⟨w,?_,?_⟩
      · intro i
        have hi:=hw (.inr (.inr i))
        change dotQ (Pi.single i (-1)) w≤ dotQ (0:QVec d) x at hi
        rw [dotQ_single,zz3j] at hi
        linarith
      · ext j
        have h₁:=hw (.inl j)
        have h₂:=hw (.inr (.inl j))
        change
          dotQ (fun i=>g i j) w≤ dotQ (Pi.single j 1) x at h₁
        change
          dotQ (-(fun i=>g i j)) w ≤
            dotQ (Pi.single j (-1)) x at h₂
        rw [dotQ_single] at h₁
        rw [zz10,dotQ_single] at h₂
        have he:dotQ (fun i=>g i j) w=x j:=by
          linarith
        simpa [dotQ,Finset.sum_apply,mul_comm] using he
    · rintro ⟨w,hw,heq⟩
      refine ⟨w,?_⟩
      intro r
      cases r with
      | inl j =>
          change
            dotQ (fun i=>g i j) w≤ dotQ (Pi.single j 1) x
          rw [dotQ_single]
          have hj:=congrFun heq j
          have he:dotQ (fun i=>g i j) w=x j:=by
            simpa [dotQ,Finset.sum_apply,mul_comm] using hj
          rw [he]
          simp
      | inr r =>
          cases r with
          | inl j =>
              change
                dotQ (-(fun i=>g i j)) w ≤
                  dotQ (Pi.single j (-1)) x
              rw [zz10,dotQ_single]
              have hj:=congrFun heq j
              have he:dotQ (fun i=>g i j) w=x j:=by
                simpa [dotQ,Finset.sum_apply,mul_comm] using hj
              rw [he]
              simp
          | inr i =>
              change
                dotQ (Pi.single i (-1)) w≤ dotQ (0:QVec d) x
              rw [dotQ_single,zz3j]
              linarith [hw i]
  rcases zz4y k A B with ⟨E,hE⟩
  exact ⟨E,fun x=>(hsystem x).symm.trans (hE x)⟩
theorem zz3w (x:QVec d):
    ∃ N:ℕ,0< N ∧
      ∃ z:ZVec d,zToQ z=(N:ℚ)• x:=by
  classical
  let N:ℕ := ∏ i,(x i).den
  have hN:0< N:=by
    exact Finset.prod_pos (fun i _=>Rat.den_pos (x i))
  have hd (i:Fin d):(x i).den∣ N:=by
    exact Finset.dvd_prod_of_mem
      (fun j:Fin d=>(x j).den) (Finset.mem_univ i)
  let z:ZVec d:=
    fun i=>((N / (x i).den:ℕ):ℤ)*(x i).num
  refine ⟨N,hN,z,?_⟩
  ext i
  have hcast:
      ((N / (x i).den:ℕ):ℚ)*((x i).den:ℚ)=(N:ℚ):=by
    exact_mod_cast Nat.div_mul_cancel (hd i)
  have hden:((x i).den:ℚ)≠0:=by
    exact_mod_cast (Nat.ne_of_gt (Rat.den_pos (x i)))
  have hrat:
      ((x i).den:ℚ)* x i=((x i).num:ℚ):=by
    calc
      ((x i).den:ℚ)* x i =
          ((x i).den:ℚ) *
            (((x i).num:ℚ) / ((x i).den:ℚ)):=by
              rw [Rat.num_div_den]
      _=((x i).num:ℚ):=by
        field_simp
  change
    (z i:ℚ)=(N:ℚ)* x i
  simp only [z,Int.cast_mul,Int.cast_natCast]
  rw [← hrat]
  calc
    ((N / (x i).den:ℕ):ℚ)*(((x i).den:ℚ)* x i) =
        (((N / (x i).den:ℕ):ℚ)*((x i).den:ℚ))* x i:=by
          ring
    _=(N:ℚ)* x i:=by rw [hcast]
theorem integer_normal (a:QVec d):
    ∃ z:ZVec d,∀ x:QVec d,
      0≤ dotQ a x↔0≤ dotZQ z x:=by
  rcases zz3w a with ⟨N,hN,z,hz⟩
  have hNQ:(0:ℚ)< N:=by exact_mod_cast hN
  refine ⟨z,?_⟩
  intro x
  rw [dotZQ,hz,zz5i]
  constructor
  · exact fun h=>mul_nonneg (le_of_lt hNQ) h
  · intro h
    nlinarith
theorem zz1d
    (E:Finset (QVec d)):
    ∃ F:Finset (ZVec d),∀ x:QVec d,
      (∀ a∈ E,0≤ dotQ a x) ↔
        ∀ z∈ F,0≤ dotZQ z x:=by
  classical
  choose f hf using (fun a:QVec d=>integer_normal a)
  refine ⟨E.image f,?_⟩
  intro x
  constructor
  · intro hx z hz
    rcases Finset.mem_image.mp hz with ⟨a,ha,rfl⟩
    exact (hf a x).1 (hx a ha)
  · intro hx a ha
    exact (hf a x).2
      (hx (f a) (Finset.mem_image.mpr ⟨a,ha,rfl⟩))
theorem zz0j
  (P:AddSubmonoid (ZVec d)) (C:RatCone d)
  (h:∀ p∈ P,zToQ p∈ C):
  coneOf P≤ C:=by
 intro x hx
 rcases (zz03 P x).1 hx with ⟨N,hN,p,hp,heq⟩
 have hNQ:(0:ℚ)< N:=by exact_mod_cast hN
 have hm:=C.smul_mem (inv_nonneg.mpr (le_of_lt hNQ)) (h p hp)
 rw [← heq,smul_smul,inv_mul_cancel₀ (ne_of_gt hNQ),one_smul] at hm
 exact hm
end MinkowskiWeylAux
theorem coneOf_fg {P:AddSubmonoid (ZVec d)} (hP:P.FG):
  (coneOf P).FG:=by
 classical
 rcases hP with ⟨s,hs⟩
 have hs':AddSubmonoid.closure (s:Set (ZVec d))=P:=by
  first
  | exact hs
  | exact hs.symm
 let t:Finset (QVec d):=s.image zToQ
 let C:RatCone d:=coneSpan (t:Set (QVec d))
 have hPC:P≤ C.toAddSubmonoid.comap zToQ:=by
  rw [← hs']
  apply AddSubmonoid.closure_le.2
  intro z hz
  change zToQ z∈ C
  apply zz0a
  exact Finset.mem_image.mpr ⟨z,hz,rfl⟩
 have h₁:coneOf P≤ C:=
  zz0j P C (fun p hp=>hPC hp)
 have h₂:C≤ coneOf P:=by
  apply coneSpan_le.2
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨z,hz,rfl⟩
  apply zz05
  rw [← hs']
  exact AddSubmonoid.subset_closure hz
 have heq:C=coneOf P:=le_antisymm h₂ h₁
 refine ⟨t,?_⟩
 first
 | exact heq
 | exact heq.symm
namespace MinkowskiWeylAux
theorem zz45
  (C:RatCone d) (E:Finset (ZVec d))
  (hE:∀ x,x∈ C↔ ∀ e∈ E,0≤ dotZQ e x):
  C.FG:=by
 classical
 rcases zz3r E with ⟨k,a,ha⟩
 have hdesc (x:QVec d):
   x∈ C↔ ∀ i:Fin k,0≤ dotZQ (a i) x:=by
  rw [hE x]
  constructor
  ·intro hx i
   exact hx (a i) (by rw [← Finset.mem_coe,← ha]; exact ⟨i,rfl⟩)
  ·intro hx e he
   have her:e∈ Set.range a:=by rw [ha]; exact he
   rcases her with ⟨i,rfl⟩
   exact hx i
 let P:=integerRecessionCone a
 let H:=coneOf P
 let g:Fin k→ QVec d:=fun i=>zToQ (a i)
 let D:=coneSpan (Set.range g)
 have hH:H.FG:=coneOf_fg (zz2h a)
 have hHC:H≤ C:=by
  apply zz0j
  intro p hp
  apply (hdesc (zToQ p)).2
  intro i
  rw [dotZQ_zToQ]
  have hi:=(zz12 a p).1 hp i
  exact_mod_cast hi
 have hpolar (e:QVec d)
   (he:∀ p∈ P,0≤ dotQ e (zToQ p)):
   e∈ D:=by
  rcases zz3x g e with hed | hsep
  ·exact hed
  ·rcases hsep with ⟨v,hv,hve⟩
   rcases zz3w v with ⟨N,hN,z,hz⟩
   have hNQ:(0:ℚ)< N:=by exact_mod_cast hN
   have hzP:z∈ P:=by
    apply (zz12 a z).2
    intro i
    have hi:(0:ℚ)≤(dot (a i) z:ℚ):=by
     rw [← dotZQ_zToQ]
     change 0≤ dotQ (g i) (zToQ z)
     rw [hz,zz0o]
     apply mul_nonneg (le_of_lt hNQ)
     rw [dotQ_comm]
     exact hv i
    exact_mod_cast hi
   have hh:=he z hzP
   rw [hz,zz0o,dotQ_comm e v] at hh
   have hnegative:(N:ℚ)*(dotQ v e)<0:=
    mul_neg_of_pos_of_neg hNQ hve
   exact (not_lt_of_ge hh hnegative).elim
 rcases zz40 hH with ⟨m,b,hb⟩
 have hCH:C≤ H:=by
  intro x hx
  rcases zz3x b x with hxb | hsep
  ·rwa [hb] at hxb
  ·rcases hsep with ⟨e,he,hex⟩
   have heH (v:QVec d) (hv:v∈ H):
     0≤ dotQ e v:=by
    rw [← hb] at hv
    have hh:0≤ dotQ v e:=
     zz50 e
      (by
       rintro _ ⟨i,rfl⟩
       rw [dotQ_comm]
       exact he i)
      hv
    rwa [dotQ_comm] at hh
   have heD:e∈ D:=by
    apply hpolar
    intro p hp
    exact heH (zToQ p) (zz05 hp)
   have hnonnegative:0≤ dotQ e x:=by
    apply zz50 x ?_ heD
    rintro _ ⟨i,rfl⟩
    exact (hdesc x).1 hx i
   exact (not_lt_of_ge hnonnegative hex).elim
 have hCH_eq:C=H:=le_antisymm hCH hHC
 rw [hCH_eq]
 exact hH
end MinkowskiWeylAux
theorem zz0b (C:RatCone d):
    C.FG ↔
      ∃ E:Finset (ZVec d),
        ∀ x,x∈ C↔ ∀ e∈ E,0≤ dotZQ e x:=by
  constructor
  · intro hC
    rcases zz0n hC with ⟨E,hE⟩
    rcases zz1d E with ⟨F,hF⟩
    exact ⟨F,fun x=>(hE x).trans (hF x)⟩
  · rintro ⟨E,hE⟩
    exact zz45 C E hE
theorem zz3i {C:RatCone d} (hC:C.FG):
  IsClosed (C:Set (QVec d)):=by
 rcases (zz0b C).1 hC with ⟨E,hE⟩
 have hset:
   (C:Set (QVec d)) =
    ⋂ e∈ E,{x:QVec d | 0≤ dotZQ e x}:=by
  ext x
  simp only [Set.mem_iInter,Set.mem_setOf_eq,SetLike.mem_coe]
  exact hE x
 rw [hset]
 apply isClosed_iInter
 intro e
 apply isClosed_iInter
 intro he
 apply isClosed_le continuous_const
 unfold dotZQ dotQ
 fun_prop
def latticeConeIntersection
    (G:AddSubgroup (ZVec d)) (C:RatCone d):
    AddSubmonoid (ZVec d) where
  carrier:={z | z∈ G∧ zToQ z∈ C}
  zero_mem':=by
    exact ⟨G.zero_mem,by simpa using C.zero_mem⟩
  add_mem':=by
    intro x y hx hy
    refine ⟨G.add_mem hx.1 hy.1,?_⟩
    simpa only [map_add] using C.add_mem hx.2 hy.2
@[simp]
theorem zz1h
  (G:AddSubgroup (ZVec d)) (C:RatCone d) (z:ZVec d):
  z∈ latticeConeIntersection G C↔ z∈ G∧ zToQ z∈ C:=
 Iff.rfl
namespace MinkowskiWeylAux
theorem zz8i (G:AddSubgroup (ZVec d)):
  ∃ m:ℕ,∃ g:Fin m→ ZVec d,generatorGroup g=G:=by
 classical
 let L:Submodule ℤ (ZVec d):=
  {carrier:=G
   zero_mem':=G.zero_mem
   add_mem':=fun hx hy=>G.add_mem hx hy
   smul_mem':=by
    intro n z hz
    exact G.zsmul_mem hz n }
 have hL:L.FG:=IsNoetherian.noetherian L
 rcases hL with ⟨s,hs⟩
 have hs':Submodule.span ℤ (s:Set (ZVec d))=L:=by
  first
  | exact hs
  | exact hs.symm
 have hclosure:AddSubgroup.closure (s:Set (ZVec d))=G:=by
  apply le_antisymm
  ·apply (AddSubgroup.closure_le _).2
   intro z hz
   change z∈ L
   rw [← hs']
   exact Submodule.subset_span hz
  ·let K:=AddSubgroup.closure (s:Set (ZVec d))
   let M:Submodule ℤ (ZVec d):=
    {carrier:=K
     zero_mem':=K.zero_mem
     add_mem':=fun hx hy=>K.add_mem hx hy
     smul_mem':=by
      intro n z hz
      exact K.zsmul_mem hz n }
   have hspan:Submodule.span ℤ (s:Set (ZVec d))≤ M:=by
    apply Submodule.span_le.2
    intro z hz
    exact AddSubgroup.subset_closure hz
   intro z hz
   apply hspan
   rw [hs']
   exact hz
 rcases zz3r s with ⟨m,g,hg⟩
 refine ⟨m,g,?_⟩
 rw [zz57,hg,hclosure]
theorem zz1y
  (G:AddSubgroup (ZVec d)) (C:RatCone d)
  {k:ℕ} (a:Fin k→ ZVec d)
  (ha:∀ x,x∈ C↔ ∀ i,0≤ dotZQ (a i) x):
  latticeConeIntersection G C=latticeRecessionCone G a:=by
 ext z
 rw [zz1h,zz5p,
  zz12,ha]
 constructor
 ·rintro ⟨hzG,hz⟩
  refine ⟨hzG,?_⟩
  intro i
  have hi:=hz i
  rw [dotZQ_zToQ] at hi
  exact_mod_cast hi
 ·rintro ⟨hzG,hz⟩
  refine ⟨hzG,?_⟩
  intro i
  rw [dotZQ_zToQ]
  exact_mod_cast hz i
theorem zz38
    (C:RatCone d) (hC:C.FG):
    ∃ k:ℕ,∃ a:Fin k→ ZVec d,
      ∀ x,x∈ C↔ ∀ i,0≤ dotZQ (a i) x:=by
  classical
  rcases (zz0b C).1 hC with ⟨E,hE⟩
  rcases zz3r E with ⟨k,a,ha⟩
  refine ⟨k,a,?_⟩
  intro x
  rw [hE x]
  constructor
  · intro hx i
    apply hx
    rw [← Finset.mem_coe,← ha]
    exact ⟨i,rfl⟩
  · intro hx e he
    have he':e∈ Set.range a:=by rw [ha]; exact he
    rcases he' with ⟨i,rfl⟩
    exact hx i
end MinkowskiWeylAux
theorem zz3f
  (G:AddSubgroup (ZVec d)) {C:RatCone d} (hC:C.FG):
  (latticeConeIntersection G C).FG:=by
 classical
 rcases zz38 C hC with ⟨k,a,ha⟩
 rcases zz8i G with ⟨m,g,hg⟩
 rw [zz1y G C a ha]
 exact zz61 G g hg a
theorem zz88 (P:AddSubmonoid (ZVec d)):
  closedLin (closedLin P)=closedLin P:=by
 have hgroup:groupHull (closedLin P)≤ groupHull P:=by
  change
   AddSubgroup.closure (closedLin P:Set (ZVec d))≤ groupHull P
  apply (AddSubgroup.closure_le _).2
  intro z hz
  exact ((zz0c P z).1 hz).1
 have hcone:
   coneOf (closedLin P)≤(coneOf P).topologicalClosure:=by
  apply zz0j
  intro p hp
  apply ((coneOf P).zz0k (zToQ p)).2
  exact ((zz0c P p).1 hp).2
 have hclosures:
   closure (coneOf (closedLin P):Set (QVec d)) ⊆
    closure (coneOf P:Set (QVec d)):=by
  have hsub:
    (coneOf (closedLin P):Set (QVec d)) ⊆
     closure (coneOf P:Set (QVec d)):=by
   intro x hx
   exact ((coneOf P).zz0k x).1 (hcone hx)
  have hh:=closure_mono hsub
  simpa only [closure_closure] using hh
 apply le_antisymm
 ·intro z hz
  rcases (zz0c (closedLin P) z).1 hz with ⟨hzG,hzC⟩
  exact (zz0c P z).2 ⟨hgroup hzG,hclosures hzC⟩
 ·exact zz0t (closedLin P)
theorem zz6t
  {P:AddSubmonoid (ZVec d)} (hP:P.FG):
  closedLin P=lin P:=by
 have hclosed:=zz3i (coneOf_fg hP)
 ext z
 rw [zz0c,mem_lin,hclosed.closure_eq]
 simp only [SetLike.mem_coe]
theorem zz5q
  {P:AddSubmonoid (ZVec d)} (hP:P.FG):
  Full P↔ closedLin P=P:=by
 rw [full_iff_lin_eq,zz6t hP]
end BvasReach.M4
end
end
section
namespace BvasReach.M4
open BranchingVAS
variable {d:ℕ}
abbrev InitialLabel (b:Bvas d):=
 {x:NVec d // x∈ Initial b}
abbrev UnaryRule (b:Bvas d):=
 {r:ZVec d // r∈ b.unaryRules}
abbrev BinaryRule (b:Bvas d):=
 {r:ZVec d // r∈ b.binaryRules}
abbrev RunLabel (b:Bvas d) (L:Type*):=
  L ⊕
    ((NVec d× UnaryRule b× NVec d) ⊕
      (NVec d× BinaryRule b× NVec d× NVec d))
abbrev RawDecoration (b:Bvas d):=
 RunLabel b (NVec d)
abbrev Decoration (b:Bvas d):=
 RunLabel b (InitialLabel b)
variable {b:Bvas d}
def LabelLE {L:Type*}:
    RunLabel b L→ RunLabel b L→ Prop
  | .inl a, .inl c=>a=c
  | .inr (.inl a), .inr (.inl c) =>
      a.1≤ c.1 ∧
        a.2.1=c.2.1 ∧
        a.2.2≤ c.2.2
  | .inr (.inr a), .inr (.inr c) =>
      a.1≤ c.1 ∧
        a.2.1=c.2.1 ∧
        a.2.2.1≤ c.2.2.1 ∧
        a.2.2.2≤ c.2.2.2
  | _,_=>False
theorem zzaa {L:Type*}:
  Reflexive (LabelLE (b:=b) (L:=L)):=by
 intro a
 rcases a with a | (a | a) <;> simp [LabelLE]
theorem zz4b {L:Type*}:
  Transitive (LabelLE (b:=b) (L:=L)):=by
 intro a c e hac hce
 rcases a with a | (a | a) <;>
  rcases c with c | (c | c) <;>
  rcases e with e | (e | e) <;>
  simp only [LabelLE] at hac hce ⊢
 ·exact hac.trans hce
 ·exact ⟨le_trans hac.1 hce.1,
   hac.2.1.trans hce.2.1,
   le_trans hac.2.2 hce.2.2⟩
 ·exact ⟨le_trans hac.1 hce.1,
   hac.2.1.trans hce.2.1,
   le_trans hac.2.2.1 hce.2.2.1,
   le_trans hac.2.2.2 hce.2.2.2⟩
def forgetDecoration:Decoration b→ RawDecoration b
 | .inl a => .inl a.val
 | .inr a => .inr a
theorem zz62 (a c:Decoration b):
  LabelLE (forgetDecoration a) (forgetDecoration c) ↔
   LabelLE a c:=by
 rcases a with a | (a | a) <;>
  rcases c with c | (c | c) <;>
  simp [LabelLE,forgetDecoration,Subtype.ext_iff]
namespace BTree
variable {A B:Type*}
def mapLabels (f:A→ B):BTree A→ BTree B
 | .leaf a => .leaf (f a)
 | .node1 a t => .node1 (f a) (mapLabels f t)
 | .node2 a t u => .node2 (f a) (mapLabels f t) (mapLabels f u)
theorem emb_mapLabels
  {r:A→ A→ Prop} {s:B→ B→ Prop}
  (f:A→ B)
  (hf:∀ a c,r a c→ s (f a) (f c))
  {t u:BTree A} (h:Emb r t u):
  Emb s (mapLabels f t) (mapLabels f u):=by
 induction h with
 | leaf h =>
   exact .leaf (hf _ _ h)
 | unary h _ ih =>
   exact .unary (hf _ _ h) ih
 | binary h _ _ ih₁ ih₂ =>
   exact .binary (hf _ _ h) ih₁ ih₂
 | intoUnary _ ih =>
   exact .intoUnary ih
 | intoLeft _ ih =>
   exact .intoLeft ih
 | intoRight _ ih =>
   exact .intoRight ih
theorem zz9w
  {r:A→ A→ Prop} {s:B→ B→ Prop}
  (f:A→ B)
  (hf:∀ a c,s (f a) (f c)↔ r a c)
  (t u:BTree A):
  Emb s (mapLabels f t) (mapLabels f u)↔ Emb r t u:=by
 constructor
 ·induction u generalizing t with
  | leaf c =>
    intro h
    cases t with
    | leaf a =>
      simp only [mapLabels] at h
      cases h with
      | leaf hac =>
        exact .leaf ((hf _ _).mp hac)
    | node1 a t =>
      simp only [mapLabels] at h
      cases h
    | node2 a t₁ t₂ =>
      simp only [mapLabels] at h
      cases h
  | node1 c u ih =>
    intro h
    cases t with
    | leaf a =>
      simp only [mapLabels] at h
      cases h with
      | intoUnary h =>
        exact .intoUnary (ih _ h)
    | node1 a t =>
      simp only [mapLabels] at h
      cases h with
      | unary hac htu =>
        exact .unary ((hf _ _).mp hac) (ih _ htu)
      | intoUnary h =>
        exact .intoUnary (ih _ h)
    | node2 a t₁ t₂ =>
      simp only [mapLabels] at h
      cases h with
      | intoUnary h =>
        exact .intoUnary (ih _ h)
  | node2 c u₁ u₂ ih₁ ih₂ =>
    intro h
    cases t with
    | leaf a =>
      simp only [mapLabels] at h
      cases h with
      | intoLeft h =>
        exact .intoLeft (ih₁ _ h)
      | intoRight h =>
        exact .intoRight (ih₂ _ h)
    | node1 a t =>
      simp only [mapLabels] at h
      cases h with
      | intoLeft h =>
        exact .intoLeft (ih₁ _ h)
      | intoRight h =>
        exact .intoRight (ih₂ _ h)
    | node2 a t₁ t₂ =>
      simp only [mapLabels] at h
      cases h with
      | binary hac h₁ h₂ =>
        exact .binary ((hf _ _).mp hac)
         (ih₁ _ h₁) (ih₂ _ h₂)
      | intoLeft h =>
        exact .intoLeft (ih₁ _ h)
      | intoRight h =>
        exact .intoRight (ih₂ _ h)
 ·intro h
  exact emb_mapLabels f (fun a c hac=>(hf a c).mpr hac) h
end BTree
def Derivation.rootTarget {x:NVec d} (_:Derivation b x):
    NVec d:=
  x
def Derivation.tree:
    {x:NVec d}→ Derivation b x→ BTree (RawDecoration b)
  | _, .leaf c =>
      .leaf (.inl c)
  | w, .unary r hr ρ _ =>
      .node1 (.inr (.inl (w,⟨r,hr⟩,ρ.rootTarget))) ρ.tree
  | w, .binary r hr ρ₁ ρ₂ _ =>
      .node2
        (.inr (.inr (w,⟨r,hr⟩,ρ₁.rootTarget,ρ₂.rootTarget)))
        ρ₁.tree ρ₂.tree
def Run.tree (ρ:Run b):BTree (RawDecoration b):=
 ρ.2.tree
def Derivation.initializedTree:
    {x:NVec d}→(ρ:Derivation b x) →
      LeavesIn (Initial b) ρ.src→ BTree (Decoration b)
  | _, .leaf c,h =>
      .leaf (.inl ⟨c,h c (by simp [Derivation.src])⟩)
  | w, .unary r hr ρ _,h =>
      .node1
        (.inr (.inl (w,⟨r,hr⟩,ρ.rootTarget)))
        (ρ.initializedTree h)
  | w, .binary r hr ρ₁ ρ₂ _,h =>
      .node2
        (.inr (.inr (w,⟨r,hr⟩,ρ₁.rootTarget,ρ₂.rootTarget)))
        (ρ₁.initializedTree
          ((zz00 (Initial b) ρ₁.src ρ₂.src).mp h).1)
        (ρ₂.initializedTree
          ((zz00 (Initial b) ρ₁.src ρ₂.src).mp h).2)
def IRun.tree (ρ:IRun b):BTree (Decoration b):=
 ρ.val.2.initializedTree ρ.property
theorem Derivation.zz76
    {x:NVec d} (ρ:Derivation b x):
    ∀ h:LeavesIn (Initial b) ρ.src,
      BTree.mapLabels forgetDecoration (ρ.initializedTree h) =
        ρ.tree:=by
  induction ρ with
  | leaf c =>
      intro h
      rfl
  | unary r hr ρ hw ih =>
      intro h
      simp only [Derivation.initializedTree,BTree.mapLabels,
        forgetDecoration,Derivation.tree]
      rw [ih h]
  | binary r hr ρ₁ ρ₂ hw ih₁ ih₂ =>
      intro h
      simp only [Derivation.initializedTree,BTree.mapLabels,
        forgetDecoration,Derivation.tree,ih₁,ih₂]
theorem IRun.erase_tree (ρ:IRun b):
  BTree.mapLabels forgetDecoration (IRun.tree ρ)=ρ.val.tree:=
 ρ.val.2.zz76 ρ.property
def Subrun (ρ σ:Run b):Prop:=
 ∃ C:Context b ρ.tgt σ.tgt,C.plug ρ.2=σ.2
theorem subrun_refl:Reflexive (@Subrun d b):=by
 intro ρ
 exact ⟨.hole,rfl⟩
theorem zz5d:Transitive (@Subrun d b):=by
 intro ρ σ τ hρσ hστ
 obtain ⟨C,hC⟩:=hρσ
 obtain ⟨D,hD⟩:=hστ
 refine ⟨D.comp C,?_⟩
 exact (Context.plug_comp D C ρ.2).trans (by rw [hC]; exact hD)
theorem zza4
  {v w:NVec d} {r:ZVec d}
  {hr:r∈ b.unaryRules} {ρ:Derivation b v}
  {hw:toZ w=toZ v+ r}:
  Subrun ⟨v,ρ⟩ ⟨w, .unary r hr ρ hw⟩:=by
 exact ⟨.unary r hr .hole hw,rfl⟩
theorem subrun_left
  {v₁ v₂ w:NVec d} {r:ZVec d}
  {hr:r∈ b.binaryRules}
  {ρ₁:Derivation b v₁} {ρ₂:Derivation b v₂}
  {hw:toZ w=toZ v₁+ toZ v₂+ r}:
  Subrun ⟨v₁,ρ₁⟩ ⟨w, .binary r hr ρ₁ ρ₂ hw⟩:=by
 exact ⟨.left r hr .hole ρ₂ hw,rfl⟩
theorem zza5
  {v₁ v₂ w:NVec d} {r:ZVec d}
  {hr:r∈ b.binaryRules}
  {ρ₁:Derivation b v₁} {ρ₂:Derivation b v₂}
  {hw:toZ w=toZ v₁+ toZ v₂+ r}:
  Subrun ⟨v₂,ρ₂⟩ ⟨w, .binary r hr ρ₁ ρ₂ hw⟩:=by
 exact ⟨.right r hr ρ₁ .hole hw,rfl⟩
theorem Subrun.intoUnary
  {α:Run b} {v w:NVec d} {r:ZVec d}
  {hr:r∈ b.unaryRules} {ρ:Derivation b v}
  {hw:toZ w=toZ v+ r}
  (h:Subrun α ⟨v,ρ⟩):
  Subrun α ⟨w, .unary r hr ρ hw⟩:=
 zz5d h zza4
theorem Subrun.intoLeft
  {α:Run b} {v₁ v₂ w:NVec d} {r:ZVec d}
  {hr:r∈ b.binaryRules}
  {ρ₁:Derivation b v₁} {ρ₂:Derivation b v₂}
  {hw:toZ w=toZ v₁+ toZ v₂+ r}
  (h:Subrun α ⟨v₁,ρ₁⟩):
  Subrun α ⟨w, .binary r hr ρ₁ ρ₂ hw⟩:=
 zz5d h subrun_left
theorem Subrun.intoRight
  {α:Run b} {v₁ v₂ w:NVec d} {r:ZVec d}
  {hr:r∈ b.binaryRules}
  {ρ₁:Derivation b v₁} {ρ₂:Derivation b v₂}
  {hw:toZ w=toZ v₁+ toZ v₂+ r}
  (h:Subrun α ⟨v₂,ρ₂⟩):
  Subrun α ⟨w, .binary r hr ρ₁ ρ₂ hw⟩:=
 zz5d h zza5
theorem Context.tree_emb_plug
  {x y:NVec d} (C:Context b x y) (ρ:Derivation b x):
  BTree.Emb LabelLE ρ.tree (C.plug ρ).tree:=by
 induction C with
 | hole =>
   exact BTree.emb_refl zzaa _
 | unary r hr C hw ih =>
   exact .intoUnary ih
 | left r hr C σ hw ih =>
   exact .intoLeft ih
 | right r hr σ C hw ih =>
   exact .intoRight ih
theorem Subrun.tree_emb
  {ρ σ:Run b} (h:Subrun ρ σ):
  BTree.Emb LabelLE ρ.tree σ.tree:=by
 obtain ⟨C,hC⟩:=h
 change BTree.Emb LabelLE ρ.2.tree σ.2.tree
 rw [← hC]
 exact C.tree_emb_plug ρ.2
def RunEmb (ρ σ:Run b):Prop:=
 ρ.tgt≤ σ.tgt∧ BTree.Emb LabelLE ρ.tree σ.tree
def IRunEmb (ρ σ:IRun b):Prop:=
 RunEmb ρ.val σ.val
theorem RunEmb.tgt_le {ρ σ:Run b} (h:RunEmb ρ σ):
  ρ.tgt≤ σ.tgt:=
 h.1
theorem runEmb_refl:Reflexive (@RunEmb d b):=by
 intro ρ
 exact ⟨le_rfl,BTree.emb_refl zzaa _⟩
theorem zza6:Transitive (@RunEmb d b):=by
 intro ρ σ τ hρσ hστ
 exact ⟨le_trans hρσ.1 hστ.1,
  BTree.emb_trans zz4b hρσ.2 hστ.2⟩
theorem zz1u:Reflexive (@IRunEmb d b):=by
 intro ρ
 exact runEmb_refl ρ.val
theorem zz2q:Transitive (@IRunEmb d b):=by
 intro ρ σ τ hρσ hστ
 exact zza6 hρσ hστ
inductive RootMatch (R:Run b→ Run b→ Prop):
  Run b→ Run b→ Prop
 | leaf (c:NVec d):
   RootMatch R ⟨c, .leaf c⟩ ⟨c, .leaf c⟩
 | unary
   {v w v' w':NVec d} {r:ZVec d}
   {hr:r∈ b.unaryRules}
   {ρ:Derivation b v} {σ:Derivation b v'}
   {hw:toZ w=toZ v+ r}
   {hw':toZ w'=toZ v'+ r}:
   w≤ w' →
   R ⟨v,ρ⟩ ⟨v',σ⟩ →
   RootMatch R
    ⟨w, .unary r hr ρ hw⟩
    ⟨w', .unary r hr σ hw'⟩
 | binary
   {v₁ v₂ w v₁' v₂' w':NVec d} {r:ZVec d}
   {hr:r∈ b.binaryRules}
   {ρ₁:Derivation b v₁} {ρ₂:Derivation b v₂}
   {σ₁:Derivation b v₁'} {σ₂:Derivation b v₂'}
   {hw:toZ w=toZ v₁+ toZ v₂+ r}
   {hw':toZ w'=toZ v₁'+ toZ v₂'+ r}:
   w≤ w' →
   R ⟨v₁,ρ₁⟩ ⟨v₁',σ₁⟩ →
   R ⟨v₂,ρ₂⟩ ⟨v₂',σ₂⟩ →
   RootMatch R
    ⟨w, .binary r hr ρ₁ ρ₂ hw⟩
    ⟨w', .binary r hr σ₁ σ₂ hw'⟩
theorem RootMatch.tgt_le
  {R:Run b→ Run b→ Prop} {ρ σ:Run b}
  (h:RootMatch R ρ σ):
  ρ.tgt≤ σ.tgt:=by
 cases h with
 | leaf c=>exact le_rfl
 | unary ht _=>exact ht
 | binary ht _ _=>exact ht
theorem RootMatch.tree_emb
  {ρ σ:Run b} (h:RootMatch RunEmb ρ σ):
  BTree.Emb LabelLE ρ.tree σ.tree:=by
 cases h with
 | leaf c =>
   exact .leaf rfl
 | unary ht hc =>
   exact .unary ⟨ht,rfl,hc.1⟩ hc.2
 | binary ht h₁ h₂ =>
   exact .binary ⟨ht,rfl,h₁.1,h₂.1⟩ h₁.2 h₂.2
theorem zz08
  {ρ σ:Run b} (h:RootMatch RunEmb ρ σ):
  RunEmb ρ σ:=
 ⟨h.tgt_le,h.tree_emb⟩
theorem zz6h (σ:Run b):
    ∀ ρ:Run b,BTree.Emb LabelLE ρ.tree σ.tree →
      ∃ τ:Run b,Subrun τ σ∧ RootMatch RunEmb ρ τ:=by
  rcases σ with ⟨y,q⟩
  induction q with
  | leaf c =>
      intro ρ h
      rcases ρ with ⟨x,p⟩
      cases p with
      | leaf a =>
          simp only [Run.tree,Derivation.tree] at h
          cases h with
          | leaf hac =>
              change x=c at hac
              subst hac
              exact ⟨_,subrun_refl _, .leaf _⟩
      | unary r hr p hw =>
          simp only [Run.tree,Derivation.tree] at h
          cases h
      | binary r hr p₁ p₂ hw =>
          simp only [Run.tree,Derivation.tree] at h
          cases h
  | @unary v w r hr q hw ih =>
      intro ρ h
      rcases ρ with ⟨x,p⟩
      cases p with
      | leaf a =>
          simp only [Run.tree,Derivation.tree] at h
          cases h with
          | intoUnary h =>
              obtain ⟨τ,hτ,hm⟩:=ih ⟨x, .leaf x⟩ h
              exact ⟨τ,hτ.intoUnary,hm⟩
      | @unary v' w' r' hr' p hw' =>
          simp only [Run.tree,Derivation.tree] at h
          cases h with
          | unary hl hc =>
              simp only [LabelLE] at hl
              have heq:r'=r:=congrArg Subtype.val hl.2.1
              subst r'
              exact ⟨_,subrun_refl _,
                .unary hl.1 ⟨hl.2.2,hc⟩⟩
          | intoUnary h =>
              obtain ⟨τ,hτ,hm⟩:=ih ⟨_, .unary r' hr' p hw'⟩ h
              exact ⟨τ,hτ.intoUnary,hm⟩
      | binary r' hr' p₁ p₂ hw' =>
          simp only [Run.tree,Derivation.tree] at h
          cases h with
          | intoUnary h =>
              obtain ⟨τ,hτ,hm⟩:=ih ⟨_, .binary r' hr' p₁ p₂ hw'⟩ h
              exact ⟨τ,hτ.intoUnary,hm⟩
  | @binary v₁ v₂ w r hr q₁ q₂ hw ih₁ ih₂ =>
      intro ρ h
      rcases ρ with ⟨x,p⟩
      cases p with
      | leaf a =>
          simp only [Run.tree,Derivation.tree] at h
          cases h with
          | intoLeft h =>
              obtain ⟨τ,hτ,hm⟩:=ih₁ ⟨x, .leaf x⟩ h
              exact ⟨τ,hτ.intoLeft,hm⟩
          | intoRight h =>
              obtain ⟨τ,hτ,hm⟩:=ih₂ ⟨x, .leaf x⟩ h
              exact ⟨τ,hτ.intoRight,hm⟩
      | unary r' hr' p hw' =>
          simp only [Run.tree,Derivation.tree] at h
          cases h with
          | intoLeft h =>
              obtain ⟨τ,hτ,hm⟩:=ih₁ ⟨_, .unary r' hr' p hw'⟩ h
              exact ⟨τ,hτ.intoLeft,hm⟩
          | intoRight h =>
              obtain ⟨τ,hτ,hm⟩:=ih₂ ⟨_, .unary r' hr' p hw'⟩ h
              exact ⟨τ,hτ.intoRight,hm⟩
      | @binary v₁' v₂' w' r' hr' p₁ p₂ hw' =>
          simp only [Run.tree,Derivation.tree] at h
          cases h with
          | binary hl h₁ h₂ =>
              simp only [LabelLE] at hl
              have heq:r'=r:=congrArg Subtype.val hl.2.1
              subst r'
              exact ⟨_,subrun_refl _,
                .binary hl.1
                  ⟨hl.2.2.1,h₁⟩
                  ⟨hl.2.2.2,h₂⟩⟩
          | intoLeft h =>
              obtain ⟨τ,hτ,hm⟩:=ih₁ ⟨_, .binary r' hr' p₁ p₂ hw'⟩ h
              exact ⟨τ,hτ.intoLeft,hm⟩
          | intoRight h =>
              obtain ⟨τ,hτ,hm⟩:=ih₂ ⟨_, .binary r' hr' p₁ p₂ hw'⟩ h
              exact ⟨τ,hτ.intoRight,hm⟩
theorem zz2s (ρ σ:Run b):
  BTree.Emb LabelLE ρ.tree σ.tree ↔
   ∃ τ:Run b,Subrun τ σ∧ RootMatch RunEmb ρ τ:=by
 constructor
 ·exact zz6h σ ρ
 ·rintro ⟨τ,hsub,hm⟩
  exact BTree.emb_trans zz4b hm.tree_emb hsub.tree_emb
theorem runEmb_iff (ρ σ:Run b):
  RunEmb ρ σ ↔
   ρ.tgt≤ σ.tgt ∧
    ∃ τ:Run b,Subrun τ σ∧ RootMatch RunEmb ρ τ:=by
 constructor
 ·intro h
  exact ⟨h.1,(zz2s ρ σ).mp h.2⟩
 ·rintro ⟨ht,hm⟩
  exact ⟨ht,(zz2s ρ σ).mpr hm⟩
theorem zz3t
  {ρ σ τ:Run b}
  (hρσ:RunEmb ρ σ) (hsub:Subrun σ τ)
  (ht:ρ.tgt≤ τ.tgt):
  RunEmb ρ τ:=
 ⟨ht,BTree.emb_trans zz4b hρσ.2 hsub.tree_emb⟩
theorem zz6o (ρ σ:IRun b):
  IRunEmb ρ σ ↔
   ρ.val.tgt≤ σ.val.tgt ∧
    BTree.Emb LabelLE (IRun.tree ρ) (IRun.tree σ):=by
 have hm:
   BTree.Emb LabelLE ρ.val.tree σ.val.tree ↔
    BTree.Emb LabelLE (IRun.tree ρ) (IRun.tree σ):=by
  simpa only [IRun.erase_tree] using
   (BTree.zz9w
    (forgetDecoration (b:=b))
    (fun a c=>zz62 a c)
    (IRun.tree ρ) (IRun.tree σ))
 constructor
 ·intro h
  exact ⟨h.1,hm.mp h.2⟩
 ·rintro ⟨ht,he⟩
  exact ⟨ht,hm.mpr he⟩
private def SequenceWQO {A:Type*} (r:A→ A→ Prop):Prop:=
  ∀ f:ℕ→ A,
    ∃ g:ℕ→ ℕ,StrictMono g ∧
      ∀ i j,i≤ j→ r (f (g i)) (f (g j))
private theorem zz4j
  (P:ℕ→ Prop)
  (hP:∀ n,∃ k,n≤ k∧ P k):
  ∃ g:ℕ→ ℕ,StrictMono g∧ ∀ n,P (g n):=by
 classical
 choose next hnext using hP
 let g:ℕ→ ℕ:=
  fun n=>Nat.rec (next 0) (fun _ k=>next (k+1)) n
 have hstep:∀ n,g n< g (n+1):=by
  intro n
  change g n< next (g n+1)
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (hnext _).1
 refine ⟨g,strictMono_nat_of_lt_succ hstep,?_⟩
 intro n
 cases n with
 | zero =>
   exact (hnext 0).2
 | succ n =>
   exact (hnext (g n+1)).2
private theorem nat_sequenceWQO:
  SequenceWQO ((· ≤ ·):ℕ→ ℕ→ Prop):=by
 classical
 intro f
 have hmin:
   ∀ n,∃ k,n≤ k∧ ∀ l,k≤ l→ f k≤ f l:=by
  intro n
  let P:ℕ→ Prop:=fun v=>∃ k,n≤ k∧ f k=v
  have hex:∃ v,P v:=⟨f n,n,le_rfl,rfl⟩
  obtain ⟨k,hnk,hk⟩:=Nat.find_spec hex
  refine ⟨k,hnk,?_⟩
  intro l hkl
  rw [hk]
  exact Nat.find_min' hex ⟨l,le_trans hnk hkl,rfl⟩
 obtain ⟨g,hg,hgood⟩:=
  zz4j
   (fun k=>∀ l,k≤ l→ f k≤ f l) hmin
 exact ⟨g,hg,fun i j hij=>hgood i (g j) (hg.monotone hij)⟩
private theorem zz73
  {A:Type*} [Fintype A]:
  SequenceWQO ((· = ·):A→ A→ Prop):=by
 classical
 intro f
 have hrec:
   ∃ a:A,∀ n,∃ k,n≤ k∧ f k=a:=by
  by_contra h
  push_neg at h
  choose bound hbound using h
  let N:ℕ := ∑ a:A,bound a
  have hle:bound (f N)≤ N:=by
   exact Finset.single_le_sum
    (fun a _=>Nat.zero_le (bound a))
    (Finset.mem_univ (f N))
  exact hbound (f N) N hle rfl
 obtain ⟨a,ha⟩:=hrec
 obtain ⟨g,hg,hga⟩:=
  zz4j (fun k=>f k=a) ha
 exact ⟨g,hg,fun i j _=>(hga i).trans (hga j).symm⟩
private theorem zz25
  {A B:Type*} {r:A→ A→ Prop} {s:B→ B→ Prop}
  (hr:SequenceWQO r) (hs:SequenceWQO s):
  SequenceWQO
   (fun x y:A× B=>r x.1 y.1∧ s x.2 y.2):=by
 intro f
 obtain ⟨g,hg,hrg⟩:=hr (fun n=>(f n).1)
 obtain ⟨k,hk,hsk⟩:=hs (fun n=>(f (g n)).2)
 refine ⟨fun n=>g (k n),hg.comp hk,?_⟩
 intro i j hij
 exact ⟨hrg _ _ (hk.monotone hij),hsk _ _ hij⟩
private theorem zz4w
  {A B:Type*} {r:A→ A→ Prop} {s:B→ B→ Prop}
  (hs:SequenceWQO s)
  (f:A→ B)
  (hf:∀ a c,s (f a) (f c)→ r a c):
  SequenceWQO r:=by
 intro u
 obtain ⟨g,hg,h⟩:=hs (fun n=>f (u n))
 exact ⟨g,hg,fun i j hij=>hf _ _ (h i j hij)⟩
private theorem zz3v:
    ∀ n:ℕ,
      SequenceWQO
        ((· ≤ ·):(Fin n→ ℕ)→(Fin n→ ℕ)→ Prop)
  | 0=>by
      intro f
      refine ⟨id,?_,?_⟩
      · intro i j hij
        exact hij
      · intro i j hij k
        exact Fin.elim0 k
  | n+1=>by
      have hp:=zz25 nat_sequenceWQO
        (zz3v n)
      apply zz4w hp
        (fun x:Fin (n+1)→ ℕ =>
          (x 0,fun i:Fin n=>x i.succ))
      intro x y h i
      exact Fin.cases h.1 (fun j=>h.2 j) i
private theorem sequenceWQO_wqo
  {A:Type*} {r:A→ A→ Prop}
  (h:SequenceWQO r):
  WellQuasiOrdered r:=by
 change ∀ f:ℕ→ A,∃ i j,i< j∧ r (f i) (f j)
 intro f
 obtain ⟨g,hg,hgood⟩:=h f
 exact ⟨g 0,g 1,hg (by omega),hgood 0 1 (by omega)⟩
abbrev DecorationKey (b:Bvas d):=
 Option (InitialLabel b) ×
  Option (UnaryRule b)× Option (BinaryRule b)
def decorationKey:Decoration b→ DecorationKey b
 | .inl c=>(some c,none,none)
 | .inr (.inl a)=>(none,some a.2.1,none)
 | .inr (.inr a)=>(none,none,some a.2.1)
def decorationCoordinates:
    Decoration b→ NVec d× NVec d× NVec d
  | .inl _=>(0,0,0)
  | .inr (.inl a)=>(a.1,a.2.2,0)
  | .inr (.inr a)=>(a.1,a.2.2.1,a.2.2.2)
theorem zz9x (a c:Decoration b):
  LabelLE a c ↔
   decorationKey a=decorationKey c ∧
    (decorationCoordinates a).1 ≤
     (decorationCoordinates c).1 ∧
    (decorationCoordinates a).2.1 ≤
     (decorationCoordinates c).2.1 ∧
    (decorationCoordinates a).2.2 ≤
     (decorationCoordinates c).2.2:=by
 rcases a with a | (a | a) <;>
  rcases c with c | (c | c) <;>
  simp [LabelLE,decorationKey,decorationCoordinates,
   and_assoc,and_left_comm,and_comm]
theorem decoration_wqo:
  WellQuasiOrdered
   (LabelLE (b:=b) (L:=InitialLabel b)):=by
 classical
 letI:Fintype (InitialLabel b):=(zz8d b).fintype
 letI:Fintype (UnaryRule b):=Fintype.ofFinite (UnaryRule b)
 letI:Fintype (BinaryRule b):=Fintype.ofFinite (BinaryRule b)
 have hv:
   SequenceWQO ((· ≤ ·):NVec d→ NVec d→ Prop):=
  zz3v d
 have hcoords:
   SequenceWQO
    (fun x y:NVec d× NVec d× NVec d =>
     x.1≤ y.1∧ x.2.1≤ y.2.1∧ x.2.2≤ y.2.2):=
  zz25 hv (zz25 hv hv)
 have hcode:
   SequenceWQO
    (fun x y:
      DecorationKey b×(NVec d× NVec d× NVec d) =>
     x.1=y.1 ∧
      x.2.1≤ y.2.1 ∧
      x.2.2.1≤ y.2.2.1 ∧
      x.2.2.2≤ y.2.2.2):=
  zz25
   (zz73 (A:=DecorationKey b))
   hcoords
 have hlabels:
   SequenceWQO
    (LabelLE (b:=b) (L:=InitialLabel b)):=
  zz4w hcode
   (fun a=>(decorationKey a,decorationCoordinates a))
   (fun a c h=>(zz9x a c).mpr h)
 exact sequenceWQO_wqo hlabels
theorem irunEmb_wqo:
  WellQuasiOrdered (@IRunEmb d b):=by
 have htree:
   WellQuasiOrdered
    (fun ρ σ:IRun b =>
     BTree.Emb LabelLE (IRun.tree ρ) (IRun.tree σ)):=
  BTree.zz42
   zz4b decoration_wqo
   (IRun.tree (b:=b))
   (fun _ _ h=>h)
 change ∀ f:ℕ→ IRun b,
  ∃ i j,i< j∧ IRunEmb (f i) (f j)
 intro f
 obtain ⟨g,hg,htargets⟩:=
  zz3v d (fun n=>(f n).val.tgt)
 obtain ⟨i,j,hij,he⟩:=htree (fun n=>f (g n))
 refine ⟨g i,g j,hg hij,?_⟩
 exact (zz6o _ _).mpr
  ⟨htargets i j (le_of_lt hij),he⟩
def Derivation.size {x:NVec d} (ρ:Derivation b x):ℕ:=
 BTree.size ρ.tree
def Run.size (ρ:Run b):ℕ:=
 ρ.2.size
def IRun.size (ρ:IRun b):ℕ:=
 ρ.val.size
def IRun.tgt (ρ:IRun b):NVec d:=
 ρ.val.tgt
def Context.nodeCount {x:NVec d}:
    {y:NVec d}→ Context b x y→ ℕ
  | _, .hole=>0
  | _, .unary _ _ C _=>C.nodeCount+1
  | _, .left _ _ C σ _=>C.nodeCount+ σ.size+1
  | _, .right _ _ σ C _=>σ.size+ C.nodeCount+1
theorem Context.size_plug
  {x y:NVec d} (C:Context b x y) (ρ:Derivation b x):
  (C.plug ρ).size=ρ.size+ C.nodeCount:=by
 induction C with
 | hole =>
   change ρ.size=ρ.size+0
   exact (Nat.add_zero _).symm
 | unary r hr C hw ih =>
   change (C.plug ρ).size+1 =
    ρ.size+(C.nodeCount+1)
   rw [ih]
   omega
 | left r hr C σ hw ih =>
   change (C.plug ρ).size+ σ.size+1 =
    ρ.size+(C.nodeCount+ σ.size+1)
   rw [ih]
   omega
 | right r hr σ C hw ih =>
   change σ.size+(C.plug ρ).size+1 =
    ρ.size+(σ.size+ C.nodeCount+1)
   rw [ih]
   omega
theorem Context.zz7d
  {x y:NVec d} (C:Context b x y) (a:NVec d):
  (C.raise a).nodeCount=C.nodeCount:=by
 induction C with
 | hole =>
   simp only [Context.raise,Context.nodeCount]
 | unary r hr C hw ih =>
   simp only [Context.raise,Context.nodeCount,ih]
 | left r hr C σ hw ih =>
   simp only [Context.raise,Context.nodeCount,ih]
 | right r hr σ C hw ih =>
   simp only [Context.raise,Context.nodeCount,ih]
private theorem nvec_le_add (x a:NVec d):
  x≤ x+ a:=by
 intro i
 change x i≤ x i+ a i
 omega
private theorem nvec_exists_add
  {x y:NVec d} (h:x≤ y):
  ∃ a:NVec d,y=x+ a:=by
 refine ⟨y - x,?_⟩
 funext i
 have hi:x i≤ y i:=h i
 change y i=x i+(y i - x i)
 omega
theorem Context.zz3y
  {x y:NVec d} (C:Context b x y)
  (a:NVec d)
  (ρ:Derivation b x) (σ:Derivation b (x+ a))
  (h:RunEmb ⟨x,ρ⟩ ⟨x+ a,σ⟩):
  RunEmb
   ⟨y,C.plug ρ⟩
   ⟨y+ a,(C.raise a).plug σ⟩:=by
 induction C with
 | hole =>
   simpa only [Context.raise,Context.plug] using h
 | unary r hr C hw ih =>
   simp only [Context.raise,Context.plug]
   apply zz08
   exact .unary (nvec_le_add _ _) ih
 | left r hr C τ hw ih =>
   simp only [Context.raise,Context.plug]
   apply zz08
   exact .binary (nvec_le_add _ _) ih (runEmb_refl _)
 | right r hr τ C hw ih =>
   simp only [Context.raise,Context.plug]
   apply zz08
   exact .binary (nvec_le_add _ _) (runEmb_refl _) ih
theorem Context.zz0f
  {x y:NVec d} (C:Context b x y)
  (ρ:Derivation b x) {I:Set (NVec d)}
  (h:LeavesIn I (C.plug ρ).src):
  C.SideIn I:=by
 apply (C.sideIn_iff I).mpr
 rw [Context.src_plug] at h
 simp only [zz00] at h
 tauto
theorem zz18
    {α β α':IRun b}
    (hsub:Subrun α.val β.val)
    (hemb:IRunEmb α α'):
    ∃ β':IRun b,
      IRunEmb β β' ∧
        toZ β'.val.tgt - toZ β.val.tgt =
          toZ α'.val.tgt - toZ α.val.tgt ∧
        α.size+ β'.size=α'.size+ β.size:=by
  rcases α with ⟨⟨x,p⟩,hp⟩
  rcases β with ⟨⟨y,q⟩,hq⟩
  rcases α' with ⟨⟨x',p'⟩,hp'⟩
  change Subrun ⟨x,p⟩ ⟨y,q⟩ at hsub
  change RunEmb ⟨x,p⟩ ⟨x',p'⟩ at hemb
  obtain ⟨a,ha⟩:=nvec_exists_add hemb.1
  change x'=x+ a at ha
  subst x'
  change ∃ C:Context b x y,C.plug p=q at hsub
  obtain ⟨C,hC⟩:=hsub
  subst hC
  have hside:C.SideIn (Initial b):=
    C.zz0f p hq
  have hside':(C.raise a).SideIn (Initial b):=
    (C.zz1t a (Initial b)).mpr hside
  let β':IRun b:=
    ⟨⟨y+ a,(C.raise a).plug p'⟩,
      (C.raise a).zz2p hside' p' hp'⟩
  refine ⟨β',?_,?_,?_⟩
  · change RunEmb
      ⟨y,C.plug p⟩
      ⟨y+ a,(C.raise a).plug p'⟩
    exact C.zz3y a p p' hemb
  · change toZ (y+ a) - toZ y =
      toZ (x+ a) - toZ x
    rw [toZ_add,toZ_add]
    abel
  · change p.size+((C.raise a).plug p').size =
      p'.size+(C.plug p).size
    rw [Context.size_plug,Context.size_plug,
      Context.zz7d]
    omega
theorem zz5l
    {α β α':IRun b}
    (hsub:Subrun α.val β.val)
    (hemb:IRunEmb α α'):
    ∃ β':IRun b,
      IRunEmb β β' ∧
        toZ β'.val.tgt - toZ β.val.tgt =
          toZ α'.val.tgt - toZ α.val.tgt:=by
  obtain ⟨β',hβ',hdiff,_⟩:=
    zz18 hsub hemb
  exact ⟨β',hβ',hdiff⟩
end BvasReach.M4
end
section
namespace BvasReach.M4
open BranchingVAS
variable {d:ℕ} {b:Bvas d}
private theorem zz2j
  {x y:NVec d} (h:x≤ y):
  ∃ a:NVec d,y=x+ a:=by
 refine ⟨fun i=>y i - x i,?_⟩
 funext i
 have hi:x i≤ y i:=h i
 change y i=x i+(y i - x i)
 omega
private theorem zz4k
    {x y z:NVec d} (hxy:x≤ y) (hxz:x≤ z):
    ∃ t:NVec d,
      y≤ t∧ z≤ t ∧
        toZ x+ toZ t=toZ y+ toZ z:=by
  obtain ⟨a,rfl⟩:=zz2j hxz
  refine ⟨y+ a,?_,?_,?_⟩
  · intro i
    change y i≤ y i+ a i
    omega
  · intro i
    have hi:x i≤ y i:=hxy i
    change x i+ a i≤ y i+ a i
    omega
  · simp only [toZ_add]
    abel
private theorem zz1q
  {x y z t:NVec d}
  (heq:toZ x+ toZ t=toZ y+ toZ z)
  (hxy:x≤ y):
  z≤ t:=by
 intro i
 have hi:x i≤ y i:=hxy i
 have ei:=congrFun heq i
 change (x i:ℤ)+(t i:ℤ) =
  (y i:ℤ)+(z i:ℤ) at ei
 show z i≤ t i
 omega
private theorem zz11
  {ρ σ:Run b} (hsub:Subrun ρ σ)
  (hσ:Initialized σ):
  Initialized ρ:=by
 rcases ρ with ⟨x,p⟩
 rcases σ with ⟨y,q⟩
 change ∃ C:Context b x y,C.plug p=q at hsub
 obtain ⟨C,hC⟩:=hsub
 subst hC
 change LeavesIn (Initial b) p.src
 intro c hc
 apply hσ c
 change c∈(C.plug p).src
 rw [Context.src_plug]
 simp only [List.mem_append]
 tauto
private theorem zz41
    {α β α':IRun b}
    (hsub:Subrun α.val β.val)
    (hemb:IRunEmb α α'):
    ∃ β':IRun b,
      IRunEmb β β' ∧
      Subrun α'.val β'.val ∧
      toZ β'.val.tgt - toZ β.val.tgt =
        toZ α'.val.tgt - toZ α.val.tgt ∧
      α.size+ β'.size=α'.size+ β.size:=by
  rcases α with ⟨⟨x,p⟩,hp⟩
  rcases β with ⟨⟨y,q⟩,hq⟩
  rcases α' with ⟨⟨z,p'⟩,hp'⟩
  have hle:x≤ z:=
    (show RunEmb ⟨x,p⟩ ⟨z,p'⟩ from hemb).tgt_le
  obtain ⟨a,hz⟩:=zz2j hle
  subst z
  change ∃ C:Context b x y,C.plug p=q at hsub
  obtain ⟨C,hC⟩:=hsub
  subst q
  have hside:C.SideIn (Initial b):=
    C.zz0f p hq
  let β':IRun b:=
    ⟨⟨y+ a,(C.raise a).plug p'⟩,
      (C.raise a).zz2p
        ((C.zz1t a (Initial b)).mpr hside) p' hp'⟩
  refine ⟨β',?_,?_,?_,?_⟩
  · exact C.zz3y a p p' hemb
  · exact ⟨C.raise a,rfl⟩
  · change toZ (y+ a) - toZ y =
      toZ (x+ a) - toZ x
    simp only [toZ_add]
    abel
  · change p.size+((C.raise a).plug p').size =
      p'.size+(C.plug p).size
    simp only [Context.size_plug,Context.zz7d]
    omega
private def AmalgamationAt (ρ:Run b):Prop:=
  ∀ α β:IRun b,
    RunEmb ρ α.val →
    RunEmb ρ β.val →
    ∃ σ:IRun b,
      IRunEmb α σ∧ IRunEmb β σ ∧
      toZ ρ.tgt+ toZ σ.val.tgt =
        toZ α.val.tgt+ toZ β.val.tgt ∧
      ρ.size+ σ.size=α.size+ β.size
private theorem zz1x
    {ρ:Run b}
    (H:
      ∀ α β:IRun b,
        RootMatch RunEmb ρ α.val →
        RootMatch RunEmb ρ β.val →
        ∃ κ:IRun b,
          IRunEmb α κ∧ IRunEmb β κ ∧
          toZ ρ.tgt+ toZ κ.val.tgt =
            toZ α.val.tgt+ toZ β.val.tgt ∧
          ρ.size+ κ.size=α.size+ β.size):
    AmalgamationAt ρ:=by
  intro α β hρα hρβ
  obtain ⟨_,a,hsuba,hmatcha⟩:=
    (runEmb_iff ρ α.val).mp hρα
  obtain ⟨_,c,hsubc,hmatchc⟩:=
    (runEmb_iff ρ β.val).mp hρβ
  let aI:IRun b:=
    ⟨a,zz11 hsuba α.property⟩
  let cI:IRun b:=
    ⟨c,zz11 hsubc β.property⟩
  obtain ⟨κ,haκ,hcκ,hκt,hκs⟩:=
    H aI cI hmatcha hmatchc
  obtain ⟨τ,hατ,hκτ,hτt,hτs⟩:=
    zz41
      (α:=aI) (β:=α) (α':=κ) hsuba haκ
  have hbalanceτ:
      toZ ρ.tgt+ toZ τ.val.tgt =
        toZ α.val.tgt+ toZ cI.val.tgt:=by
    funext i
    have e₁:=congrFun hκt i
    have e₂:=congrFun hτt i
    simp only [Pi.add_apply,Pi.sub_apply] at e₁ e₂ ⊢
    omega
  have hcτ:IRunEmb cI τ:=
    zz3t hcκ hκτ
      (zz1q hbalanceτ hρα.tgt_le)
  obtain ⟨σ,hβσ,hτσ,hσt,hσs⟩:=
    zz41
      (α:=cI) (β:=β) (α':=τ) hsubc hcτ
  have hbalanceσ:
      toZ ρ.tgt+ toZ σ.val.tgt =
        toZ α.val.tgt+ toZ β.val.tgt:=by
    funext i
    have e₁:=congrFun hbalanceτ i
    have e₂:=congrFun hσt i
    simp only [Pi.add_apply,Pi.sub_apply] at e₁ e₂ ⊢
    omega
  have hασ:IRunEmb α σ:=
    zz3t hατ hτσ
      (zz1q
        (hbalanceσ.trans (add_comm _ _)) hρβ.tgt_le)
  refine ⟨σ,hασ,hβσ,hbalanceσ,?_⟩
  omega
private theorem zz3h
  {c:NVec d} {α:Run b}
  (h:RootMatch RunEmb ⟨c, .leaf c⟩ α):
  α=⟨c, .leaf c⟩:=by
 cases h
 rfl
private theorem zz2x
    {v w:NVec d} {r:ZVec d}
    {hr:r∈ b.unaryRules}
    {p:Derivation b v}
    {hw:toZ w=toZ v+ r}
    {α:Run b}
    (h:RootMatch RunEmb ⟨w, .unary r hr p hw⟩ α):
    ∃ (v' w':NVec d) (p':Derivation b v')
      (hw':toZ w'=toZ v'+ r),
      α=⟨w', .unary r hr p' hw'⟩ ∧
      w≤ w' ∧
      RunEmb ⟨v,p⟩ ⟨v',p'⟩:=by
  cases h with
  | unary ht hp =>
      exact ⟨_,_,_,_,rfl,ht,hp⟩
private theorem zz2k
    {v₁ v₂ w:NVec d} {r:ZVec d}
    {hr:r∈ b.binaryRules}
    {p₁:Derivation b v₁} {p₂:Derivation b v₂}
    {hw:toZ w=toZ v₁+ toZ v₂+ r}
    {α:Run b}
    (h:RootMatch RunEmb
      ⟨w, .binary r hr p₁ p₂ hw⟩ α):
    ∃ (v₁' v₂' w':NVec d)
      (p₁':Derivation b v₁') (p₂':Derivation b v₂')
      (hw':toZ w'=toZ v₁'+ toZ v₂'+ r),
      α=⟨w', .binary r hr p₁' p₂' hw'⟩ ∧
      w≤ w' ∧
      RunEmb ⟨v₁,p₁⟩ ⟨v₁',p₁'⟩ ∧
      RunEmb ⟨v₂,p₂⟩ ⟨v₂',p₂'⟩:=by
  cases h with
  | binary ht h₁ h₂ =>
      exact ⟨_,_,_,_,_,_,rfl,ht,h₁,h₂⟩
private theorem zz67
  {x:NVec d} (p:Derivation b x):
  AmalgamationAt ⟨x,p⟩:=by
 induction p with
 | leaf c =>
   apply zz1x
   intro α β hA hB
   have ha:α.val=⟨c, .leaf c⟩:=
    zz3h hA
   have hb:β.val=⟨c, .leaf c⟩:=
    zz3h hB
   have hab:α=β:=Subtype.ext (ha.trans hb.symm)
   subst β
   refine ⟨α,zz1u α,zz1u α,?_,?_⟩
   ·simp only [ha]
   ·simp only [IRun.size,ha]
 | @unary v w r hr p hw ih =>
   apply zz1x
   intro α β hA hB
   rcases α with ⟨α,hα⟩
   rcases β with ⟨β,hβ⟩
   obtain ⟨vA,wA,pA,hwA,rfl,htA,hpA⟩:=
    zz2x hA
   obtain ⟨vB,wB,pB,hwB,rfl,htB,hpB⟩:=
    zz2x hB
   obtain ⟨s,hAs,hBs,hchild,hsize⟩:=
    ih
     (⟨⟨vA,pA⟩,hα⟩:IRun b)
     (⟨⟨vB,pB⟩,hβ⟩:IRun b)
     hpA hpB
   change toZ v+ toZ s.val.tgt =
    toZ vA+ toZ vB at hchild
   change p.size+ s.val.2.size =
    pA.size+ pB.size at hsize
   obtain ⟨t,hAt,hBt,htarget⟩:=
    zz4k htA htB
   have hrule:toZ t=toZ s.val.tgt+ r:=by
    funext i
    have e₀:=congrFun hw i
    have eA:=congrFun hwA i
    have eB:=congrFun hwB i
    have ec:=congrFun hchild i
    have et:=congrFun htarget i
    simp only [Pi.add_apply] at e₀ eA eB ec et ⊢
    omega
   let q:IRun b:=
    ⟨⟨t, .unary r hr s.val.2 hrule⟩,s.property⟩
   refine ⟨q,?_,?_,?_,?_⟩
   ·exact zz08 (.unary hAt hAs)
   ·exact zz08 (.unary hBt hBs)
   ·exact htarget
   ·
    change (p.size+1)+(s.val.2.size+1) =
     (pA.size+1)+(pB.size+1)
    omega
 | @binary v₁ v₂ w r hr p₁ p₂ hw ih₁ ih₂ =>
   apply zz1x
   intro α β hA hB
   rcases α with ⟨α,hα⟩
   rcases β with ⟨β,hβ⟩
   obtain ⟨vA₁,vA₂,wA,pA₁,pA₂,hwA,
     rfl,htA,hpA₁,hpA₂⟩:=
    zz2k hA
   obtain ⟨vB₁,vB₂,wB,pB₁,pB₂,hwB,
     rfl,htB,hpB₁,hpB₂⟩:=
    zz2k hB
   have hαsrc:
     LeavesIn (Initial b) (pA₁.src ++ pA₂.src):=hα
   have hβsrc:
     LeavesIn (Initial b) (pB₁.src ++ pB₂.src):=hβ
   obtain ⟨hα₁,hα₂⟩:=
    (zz00 (Initial b) pA₁.src pA₂.src).mp hαsrc
   obtain ⟨hβ₁,hβ₂⟩:=
    (zz00 (Initial b) pB₁.src pB₂.src).mp hβsrc
   obtain ⟨s₁,hAs₁,hBs₁,hchild₁,hsize₁⟩:=
    ih₁
     (⟨⟨vA₁,pA₁⟩,hα₁⟩:IRun b)
     (⟨⟨vB₁,pB₁⟩,hβ₁⟩:IRun b)
     hpA₁ hpB₁
   obtain ⟨s₂,hAs₂,hBs₂,hchild₂,hsize₂⟩:=
    ih₂
     (⟨⟨vA₂,pA₂⟩,hα₂⟩:IRun b)
     (⟨⟨vB₂,pB₂⟩,hβ₂⟩:IRun b)
     hpA₂ hpB₂
   change toZ v₁+ toZ s₁.val.tgt =
    toZ vA₁+ toZ vB₁ at hchild₁
   change toZ v₂+ toZ s₂.val.tgt =
    toZ vA₂+ toZ vB₂ at hchild₂
   change p₁.size+ s₁.val.2.size =
    pA₁.size+ pB₁.size at hsize₁
   change p₂.size+ s₂.val.2.size =
    pA₂.size+ pB₂.size at hsize₂
   obtain ⟨t,hAt,hBt,htarget⟩:=
    zz4k htA htB
   have hrule:
     toZ t=toZ s₁.val.tgt+ toZ s₂.val.tgt+ r:=by
    funext i
    have e₀:=congrFun hw i
    have eA:=congrFun hwA i
    have eB:=congrFun hwB i
    have ec₁:=congrFun hchild₁ i
    have ec₂:=congrFun hchild₂ i
    have et:=congrFun htarget i
    simp only [Pi.add_apply] at e₀ eA eB ec₁ ec₂ et ⊢
    omega
   let q:IRun b:=
    ⟨⟨t, .binary r hr s₁.val.2 s₂.val.2 hrule⟩,
     (zz00
      (Initial b) s₁.val.2.src s₂.val.2.src).mpr
       ⟨s₁.property,s₂.property⟩⟩
   refine ⟨q,?_,?_,?_,?_⟩
   ·exact zz08 (.binary hAt hAs₁ hAs₂)
   ·exact zz08 (.binary hBt hBs₁ hBs₂)
   ·exact htarget
   ·
    change
     (p₁.size+ p₂.size+1) +
       (s₁.val.2.size+ s₂.val.2.size+1) =
      (pA₁.size+ pA₂.size+1) +
       (pB₁.size+ pB₂.size+1)
    omega
theorem zzak
    {ρ:Run b} {α β:IRun b}
    (hρα:RunEmb ρ α.val) (hρβ:RunEmb ρ β.val):
    ∃ σ:IRun b,
      IRunEmb α σ∧ IRunEmb β σ ∧
      toZ ρ.tgt+ toZ σ.val.tgt =
        toZ α.val.tgt+ toZ β.val.tgt ∧
      ρ.size+ σ.size=α.size+ β.size:=by
  rcases ρ with ⟨x,p⟩
  exact zz67 p α β hρα hρβ
theorem zz1r
    {ρ α β:IRun b}
    (hρα:IRunEmb ρ α) (hρβ:IRunEmb ρ β):
    ∃ σ:IRun b,
      IRunEmb α σ∧ IRunEmb β σ ∧
      toZ ρ.val.tgt+ toZ σ.val.tgt =
        toZ α.val.tgt+ toZ β.val.tgt ∧
      ρ.size+ σ.size=α.size+ β.size:=by
  exact zzak (ρ:=ρ.val) hρα hρβ
theorem zz6n
    {ρ α β:IRun b}
    (hρα:IRunEmb ρ α) (hρβ:IRunEmb ρ β):
    ∃ σ:IRun b,
      IRunEmb α σ∧ IRunEmb β σ ∧
      toZ ρ.val.tgt+ toZ σ.val.tgt =
        toZ α.val.tgt+ toZ β.val.tgt ∧
      ρ.size+ σ.size=α.size+ β.size:=
  zz1r hρα hρβ
end BvasReach.M4
end
section
namespace BvasReach.M4
open scoped BigOperators Pointwise
open MinkowskiWeylAux Filter
variable {d e:ℕ}
def zImage (S:Set (NVec d)):Set (ZVec d):=
 natToInt '' S
inductive ConeFormula (d:ℕ) where
 | half (a:QVec d)
 | neg (p:ConeFormula d)
 | conj (p q:ConeFormula d)
def ConeFormula.Holds:ConeFormula d→ QVec d→ Prop
 | .half a,x=>0≤ dotQ a x
 | .neg p,x=>¬ p.Holds x
 | .conj p q,x=>p.Holds x∧ q.Holds x
def HasConeFormula (S:Set (QVec d)):Prop:=
 ∃ p:ConeFormula d,∀ x,x∈ S↔ p.Holds x
def RatDefinableCone (C:RatCone d):Prop:=
 HasConeFormula (C:Set (QVec d))
def AsymptoticallyDefinable (P:AddSubmonoid (ZVec d)):Prop:=
 RatDefinableCone (coneOf P)
def AlmostSemilinear (S:Set (ZVec d)):Prop:=
  ∃ (k:ℕ) (a:Fin k→ ZVec d) (P:Fin k→ AddSubmonoid (ZVec d)),
    (∀ i,AsymptoticallyDefinable (P i)) ∧
    S = ⋃ i,({a i}+(P i:Set (ZVec d)))
private theorem zz3q {S T:Set (QVec d)} (h:HasConeFormula S)
  (he:∀ x,x∈ T↔ x∈ S):HasConeFormula T:=
 (Set.ext he:T=S) ▸ h
private theorem allForm {ι:Type*} (s:Finset ι) (F:ι→ Set (QVec d))
    (h:∀ i,HasConeFormula (F i)):
    HasConeFormula {x | ∀ i∈ s,x∈ F i}:=by
  classical
  induction s using Finset.induction_on with
  | empty=>exact ⟨.half 0,by simp [ConeFormula.Holds,zz3j]⟩
  | insert i s _ ih =>
    obtain ⟨p,hp⟩:=h i
    obtain ⟨q,hq⟩:=ih
    refine ⟨.conj p q,fun x=>?_⟩
    change (∀ j∈ insert i s,x∈ F j)↔ _
    rw [Finset.forall_mem_insert]
    exact and_congr (hp x) (hq x)
private theorem someForm {ι:Type*} (s:Finset ι) (F:ι→ Set (QVec d))
  (h:∀ i,HasConeFormula (F i)):
  HasConeFormula {x | ∃ i∈ s,x∈ F i}:=by
 classical
 have hc i:HasConeFormula (F i)ᶜ:=by
  obtain ⟨p,hp⟩:=h i
  exact ⟨.neg p,fun x=>not_congr (hp x)⟩
 obtain ⟨p,hp⟩:=allForm s _ hc
 refine ⟨.neg p,fun x=>?_⟩
 change (∃ i∈ s,x∈ F i)↔¬ p.Holds x
 simp [← hp]
private theorem fgFormula {C:RatCone d} (h:C.FG):RatDefinableCone C:=by
 obtain ⟨E,hE⟩:=zz0n h
 exact zz3q (allForm E (fun a=>{x | 0≤ dotQ a x})
  (fun a=>⟨.half a,fun _=>Iff.rfl⟩)) hE
private theorem dotAdd (a x y:QVec d):dotQ a (x+y)=dotQ a x+ dotQ a y:=by
 simp [dotQ,mul_add,Finset.sum_add_distrib]
private theorem dotSub (a x y:QVec d):dotQ a (x-y)=dotQ a x - dotQ a y:=by
 simp [dotQ,mul_sub,Finset.sum_sub_distrib]
private theorem dotSplit (a:QVec (d+e)) (x:QVec d) (y:QVec e):
  dotQ a (Fin.append x y) =
   dotQ (fun i=>a (Fin.castAdd e i)) x+ dotQ (fun i=>a (Fin.natAdd d i)) y:=by
 unfold dotQ
 rw [Fin.sum_univ_add]
 simp only [Fin.append_left,Fin.append_right]
private theorem dotPair (a x:QVec d) (b y:QVec e):
  dotQ (Fin.append a b) (Fin.append x y)=dotQ a x+ dotQ b y:=by
 rw [dotSplit]
 simp only [Fin.append_left,Fin.append_right]
private def weakCone (E:Finset (QVec d)):RatCone d where
 carrier:={x | ∀ a∈ E,0≤ dotQ a x}
 zero_mem':=by simp [dotQ_zero_right]
 add_mem':=fun hx hy a ha=>(dotAdd a _ _).symm ▸ add_nonneg (hx a ha) (hy a ha)
 smul_mem:=fun {t x} ht hx a ha=>by
  show 0≤ dotQ a (t• x)
  rw [zz0o]
  exact mul_nonneg ht (hx a ha)
private theorem weakFG (E:Finset (QVec d)):(weakCone E).FG:=
 (zz0b _).2 (by
  obtain ⟨F,hF⟩:=zz1d E
  exact ⟨F,hF⟩)
private def eps (n:ℕ):ℚ:=(((n+1:ℕ):ℚ))⁻¹
private theorem eps_pos (n:ℕ):0< eps n:=by unfold eps; positivity
private theorem eps_limit:Tendsto eps atTop (nhds 0):=by
 exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℚ)).congr fun n=>by simp [eps,one_div]
private theorem rayClosure {S:Set (QVec d)} {x y:QVec d}
  (h:∀ n,x+ eps n• y∈ S):x∈ closure S:=by
 have lim:Tendsto (fun n=>x+ eps n• y) atTop (nhds x):=by
  simpa using (tendsto_const_nhds (x:=x)).add
   (eps_limit.smul (tendsto_const_nhds (x:=y)))
 exact isClosed_closure.mem_of_tendsto lim (.of_forall fun n=>subset_closure (h n))
private def cut (c b:ℚ):Prop:=if c<0 then 0< b else 0≤ b
private theorem eventualRow (c b:ℚ):
  (∀ᶠ n in atTop,0≤ c* eps n+ b)↔ cut c b:=by
 have lim:Tendsto (fun n=>c* eps n+ b) atTop (nhds b):=by
  simpa using ((tendsto_const_nhds (x:=c)).mul eps_limit).add
   (tendsto_const_nhds (x:=b))
 by_cases hc:c<0
 ·rw [cut,if_pos hc]
  constructor
  ·intro h
   obtain ⟨n,hn⟩:=h.exists
   linarith [mul_neg_of_neg_of_pos hc (eps_pos n)]
  ·intro hb
   exact (lim.eventually_const_lt hb).mono fun _ h=>h.le
 ·rw [cut,if_neg hc]
  exact ⟨ge_of_tendsto lim,fun hb => .of_forall fun n =>
   add_nonneg (mul_nonneg (le_of_not_gt hc) (eps_pos n).le) hb⟩
private theorem cutForm (c:ℚ) (a:QVec d):
  HasConeFormula {x | cut c (dotQ a x)}:=by
 by_cases hc:c<0
 ·exact ⟨.neg (.half (-a)),by simp [cut,hc,ConeFormula.Holds,zz10]⟩
 ·exact ⟨.half a,by simp [cut,hc,ConeFormula.Holds]⟩
private def bias (b:Bool):ℚ:=if b then 0 else -1
private def signedRow {A:Finset (QVec d)} (s : ↥A→ Bool) (i : ↥A):QVec d:=
 if s i then i.1 else -i.1
private def cell {A:Finset (QVec d)} (s : ↥A→ Bool) (x:QVec d):Prop:=
 ∀ i,cut (bias (s i)) (dotQ (signedRow s i) x)
private theorem cell_iff {A:Finset (QVec d)} (s : ↥A→ Bool) (x:QVec d):
  cell s x↔ ∀ i,s i=true↔0≤ dotQ i.1 x:=by
 apply forall_congr'
 intro i
 cases h:s i <;> simp [cut,bias,signedRow,h,zz10]
private theorem atoms (p:ConeFormula d):
    ∃ A:Finset (QVec d),∀ x y,(∀ a∈ A,(0≤ dotQ a x↔0≤ dotQ a y)) →
      (p.Holds x↔ p.Holds y):=by
  classical
  induction p with
  | half a=>exact ⟨{a},fun x y h=>h a (by simp)⟩
  | neg _ ih =>
    obtain ⟨A,hA⟩:=ih
    exact ⟨A,fun x y h=>not_congr (hA x y h)⟩
  | conj _ _ ih jh =>
    obtain ⟨A,hA⟩:=ih
    obtain ⟨B,hB⟩:=jh
    exact ⟨A∪ B,fun x y h=>and_congr
      (hA x y fun a ha=>h a (Finset.mem_union_left _ ha))
      (hB x y fun a ha=>h a (Finset.mem_union_right _ ha))⟩
private theorem cells {S:Set (QVec d)} (h:HasConeFormula S):
    ∃ (A:Finset (QVec d)) (B:Finset (↥A→ Bool)),
      (∀ x,x∈ S↔ ∃ s∈ B,cell s x)∧ ∀ s∈ B,∃ y,cell s y:=by
  classical
  obtain ⟨p,hp⟩:=h
  obtain ⟨A,hA⟩:=atoms p
  let B:=Finset.univ.filter (fun s : ↥A→ Bool=>∃ y∈ S,cell s y)
  have spec s:s∈ B↔ ∃ y∈ S,cell s y:=by simp [B]
  refine ⟨A,B,?_,fun s hs=>?_⟩
  · intro x
    constructor
    · intro hx
      let s (i : ↥A):=decide (0≤ dotQ i.1 x)
      have hs:cell s x:=(cell_iff _ _).2 (by simp [s])
      exact ⟨s,(spec s).2 ⟨x,hx,hs⟩,hs⟩
    · rintro ⟨s,hs,hx⟩
      obtain ⟨y,hy,hsy⟩:=(spec s).1 hs
      apply (hp x).2
      apply (hA y x ?_).1 ((hp y).1 hy)
      intro a ha
      exact ((cell_iff s y).1 hsy ⟨a,ha⟩).symm.trans ((cell_iff s x).1 hx ⟨a,ha⟩)
  · obtain ⟨y,_,hy⟩:=(spec s).1 hs
    exact ⟨y,hy⟩
private theorem projectCell {A:Finset (QVec (d+e))} (s : ↥A→ Bool):
  HasConeFormula {y:QVec e | ∃ x:QVec d,cell s (Fin.append x y)}:=by
 classical
 let v:=signedRow s
 let L (i : ↥A):QVec d := -(fun j=>v i (Fin.castAdd e j))
 let R (i : ↥A):QVec (e+1):=Fin.cons (bias (s i)) (fun j=>v i (Fin.natAdd d j))
 obtain ⟨E,hE⟩:=zz4y d L R
 apply zz3q (allForm E (fun b=>{y | cut (b 0) (dotQ (tail b) y)})
  (fun b=>cutForm _ _))
 intro y
 let row (n:ℕ) (x:QVec d) (i : ↥A):=
  0≤ bias (s i)* eps n+ dotQ (v i) (Fin.append x y)
 have elim (n:ℕ):(∃ x,∀ i,row n x i) ↔
   ∀ b∈ E,0≤ b 0* eps n+ dotQ (tail b) y:=by
  simp only [← dotQ_cons,← hE]
  apply exists_congr
  intro x
  apply forall_congr'
  intro i
  change 0≤ _+ dotQ (v i) (Fin.append x y) ↔
   dotQ (-(fun j=>v i (Fin.castAdd e j))) x≤ dotQ (R i) _
  rw [dotSplit,dotQ_cons,show tail (R i)=(fun j=>v i (Fin.natAdd d j)) from rfl,
   show R i 0=bias (s i) from rfl,zz10]
  constructor <;> intro h <;> linarith
 have cert:(∀ᶠ n in atTop,∃ x,∀ i,row n x i) ↔
   ∀ b∈ E,cut (b 0) (dotQ (tail b) y):=by
  simp only [elim,eventually_all_finset,eventualRow]
 apply Iff.trans ?_ cert
 constructor
 ·rintro ⟨x,hx⟩
  have H:∀ᶠ n in atTop,∀ i,row n x i:=
   eventually_all.2 fun i=>(eventualRow _ _).2 (hx i)
  exact H.mono fun n hn=>⟨x,hn⟩
 ·intro h
  obtain ⟨n,x,hx⟩:=h.exists
  exact ⟨x,fun i=>by
   have hi:=hx i
   have ht:=eps_pos n
   change cut (bias (s i)) (dotQ (v i) (Fin.append x y))
   cases hs:s i <;> simp [row,cut,bias,hs] at hi ⊢ <;> linarith⟩
theorem zz1c {S:Set (QVec (d+ e))}
  (h:HasConeFormula S):
  HasConeFormula {y:QVec e | ∃ x:QVec d,Fin.append x y∈ S}:=by
 obtain ⟨A,B,hB,_⟩:=cells h
 apply zz3q (someForm B _ (fun s=>projectCell (d:=d) (e:=e) s))
 intro y
 change (∃ x,Fin.append x y∈ S)↔ ∃ s∈ B,∃ x,cell s (Fin.append x y)
 simp only [hB]
 exact ⟨fun ⟨x,s,hs,hx⟩=>⟨s,hs,x,hx⟩,fun ⟨s,hs,x,hx⟩=>⟨x,s,hs,hx⟩⟩
private def changeRows (f:QVec d→ QVec e):ConeFormula d→ ConeFormula e
 | .half a => .half (f a)
 | .neg p => .neg (changeRows f p)
 | .conj p q => .conj (changeRows f p) (changeRows f q)
private theorem evalRows (f:QVec d→ QVec e) (p:ConeFormula d)
  (x:QVec d) (y:QVec e) (h:∀ a,dotQ (f a) y=dotQ a x):
  (changeRows f p).Holds y↔ p.Holds x:=by
 induction p <;> simp_all [changeRows,ConeFormula.Holds]
private def PairForm (F:QVec d→ QVec e→ Prop):Prop:=
 ∃ p:ConeFormula (d+e),∀ x y,p.Holds (Fin.append x y)↔ F x y
private theorem pullPair {k:ℕ} {S:Set (QVec k)} (h:HasConeFormula S)
  (F:QVec d→ QVec e→ QVec k) (f:QVec k→ QVec (d+e))
  (hf:∀ a x y,dotQ (f a) (Fin.append x y)=dotQ a (F x y)):
  PairForm (fun x y=>F x y∈ S):=by
 obtain ⟨p,hp⟩:=h
 exact ⟨changeRows f p,fun x y =>
  (evalRows f p _ _ fun a=>hf a x y).trans (hp _).symm⟩
private theorem leftPair (e:ℕ) {S:Set (QVec d)} (h:HasConeFormula S):
  PairForm (fun x (_:QVec e)=>x∈ S):=
 pullPair h (fun x _=>x) (fun a=>Fin.append a (0:QVec e))
  (by simp [dotPair,zz3j])
private theorem projectAnd {F G:QVec d→ QVec e→ Prop} {S:Set (QVec e)}
  (hf:PairForm F) (hg:PairForm G) (h:∀ y,y∈ S↔ ∃ x,F x y∧ G x y):
  HasConeFormula S:=by
 obtain ⟨p,hp⟩:=hf
 obtain ⟨q,hq⟩:=hg
 let r:=ConeFormula.conj p q
 have hr:HasConeFormula {w | r.Holds w}:=⟨r,fun _=>Iff.rfl⟩
 apply zz3q (zz1c (d:=d) (e:=e) hr)
 intro y
 change y∈ S↔ ∃ x,r.Holds (Fin.append x y)
 simpa only [r,ConeFormula.Holds,hp,hq] using h y
private theorem fraction {P:AddSubmonoid (ZVec d)} {x:QVec d} (hx:x∈ coneOf P):
  ∃ n:ℕ,0< n∧ ∃ p∈ P,x=(n:ℚ)⁻¹• zToQ p:=by
 obtain ⟨n,hn,p,hp,he⟩:=(zz03 P x).1 hx
 refine ⟨n,hn,p,hp,?_⟩
 rw [← he,smul_smul,inv_mul_cancel₀ (by positivity:(n:ℚ)≠0),one_smul]
private theorem multiple {P:AddSubmonoid (ZVec d)} {z:ZVec d} (h:zToQ z∈ coneOf P):
  ∃ n:ℕ,0< n∧ n• z∈ P:=by
 obtain ⟨n,hn,p,hp,he⟩:=(zz03 P _).1 h
 exact ⟨n,hn,(zz5e ((zToQ_nsmul n z).trans he)).symm ▸ hp⟩
theorem zz1k {P Q:AddSubmonoid (ZVec d)}
  (hP:AsymptoticallyDefinable P) (hQ:AsymptoticallyDefinable Q):
  AsymptoticallyDefinable (P ⊓ Q):=by
 obtain ⟨p,hp⟩:=hP
 obtain ⟨q,hq⟩:=hQ
 refine ⟨.conj p q,fun x=>?_⟩
 change x∈ coneOf (P ⊓ Q)↔ _
 rw [coneOf_inf,RatCone.mem_inf]
 exact and_congr (hp x) (hq x)
theorem zz4a {P Q:AddSubmonoid (ZVec d)}
  (hP:AsymptoticallyDefinable P) (hQ:AsymptoticallyDefinable Q):
  AsymptoticallyDefinable (P ⊔ Q):=by
 apply projectAnd (leftPair d hP) (pullPair hQ (fun x y:QVec d=>y-x)
  (fun a=>Fin.append (-a) a) (by intros; rw [dotPair,zz10,dotSub]; ring))
 intro y
 constructor
 ·intro hy
  obtain ⟨n,hn,z,hz,rfl⟩:=fraction hy
  obtain ⟨p,hp,q,hq,rfl⟩:=AddSubmonoid.mem_sup.mp hz
  have ht:0≤(n:ℚ)⁻¹:=by positivity
  refine ⟨_,(coneOf P).smul_mem ht (zz05 hp),?_⟩
  have hq':=(coneOf Q).smul_mem ht (zz05 hq)
  simp only [map_add,smul_add,add_sub_cancel_left]
  exact hq'
 ·rintro ⟨x,hx,hd⟩
  have h:=(coneOf (P ⊔ Q)).add_mem (coneOf_mono (le_sup_left:P≤ P ⊔ Q) hx)
   (coneOf_mono (le_sup_right:Q≤ P ⊔ Q) hd)
  rw [add_sub_cancel] at h
  exact h
private theorem partsExt {α:Type*} {u v:Fin (d+e)→ α}
  (hl:∀ i,u (Fin.castAdd e i)=v (Fin.castAdd e i))
  (hr:∀ i,u (Fin.natAdd d i)=v (Fin.natAdd d i)):u=v:=
 funext (Fin.addCases (motive:=fun i=>u i=v i) hl hr)
theorem zz0z
  (P:AddSubmonoid (ZVec d)) (R:AddSubmonoid (ZVec (d+ e)))
  (T:AddSubmonoid (ZVec e))
  (hP:AsymptoticallyDefinable P) (hR:AsymptoticallyDefinable R)
  (hT:∀ y,y∈ T↔ ∃ x∈ P,Fin.append x y∈ R):
  AsymptoticallyDefinable T:=by
 obtain ⟨r,hr⟩:=hR
 apply projectAnd (leftPair e hP)
  (G:=fun x y=>Fin.append x y∈ coneOf R) ⟨r,fun x y=>(hr _).symm⟩
 intro y
 constructor
 ·intro hy
  obtain ⟨n,hn,b,hb,rfl⟩:=fraction hy
  obtain ⟨a,ha,hab⟩:=(hT b).1 hb
  have ht:0≤(n:ℚ)⁻¹:=by positivity
  refine ⟨_,(coneOf P).smul_mem ht (zz05 ha),?_⟩
  have he:Fin.append ((n:ℚ)⁻¹• zToQ a) ((n:ℚ)⁻¹• zToQ b) =
    (n:ℚ)⁻¹• zToQ (Fin.append a b):=by
   apply partsExt <;> intro i <;> simp only [Fin.append_left,Fin.append_right,
    Pi.smul_apply,zToQ_apply]
  rw [he]
  exact (coneOf R).smul_mem ht (zz05 hab)
 ·rintro ⟨x,hx,hxy⟩
  obtain ⟨m,hm,w,hw,he⟩:=(zz03 R _).1 hxy
  let a:ZVec d:=fun i=>w (Fin.castAdd e i)
  let b:ZVec e:=fun i=>w (Fin.natAdd d i)
  have ha:(m:ℚ)• x=zToQ a:=by
   funext i
   simpa only [a,zToQ_apply,Pi.smul_apply,Fin.append_left] using congrFun he (Fin.castAdd e i)
  have hb:(m:ℚ)• y=zToQ b:=by
   funext i
   simpa only [b,zToQ_apply,Pi.smul_apply,Fin.append_right] using congrFun he (Fin.natAdd d i)
  obtain ⟨n,hn,hp⟩:=multiple (P:=P) (z:=a)
   (ha ▸ (coneOf P).smul_mem (by positivity:0≤(m:ℚ)) hx)
  have pair:Fin.append (n• a) (n• b)=n• w:=by
   apply partsExt <;> intro i <;> simp only [a,b,Fin.append_left,Fin.append_right,Pi.smul_apply]
  refine (zz03 T y).2 ⟨n*m,Nat.mul_pos hn hm,n• b,
   (hT _).2 ⟨_,hp,pair.symm ▸ R.nsmul_mem hw n⟩,?_⟩
  rw [Nat.cast_mul,← smul_smul,hb,zToQ_nsmul]
private def coords (s:Fin e→ Fin d):ZVec d →+ ZVec e where
 toFun x:=x∘ s
 map_zero':=rfl
 map_add' _ _:=rfl
theorem zz0q {P:AddSubmonoid (ZVec d)}
  (hP:AsymptoticallyDefinable P) (f:ZVec d →+ ZVec e):
  AsymptoticallyDefinable (P.map f):=by
 let G:=(f.comp (coords (Fin.castAdd e)) - coords (Fin.natAdd d)).ker
 let R:=latticeConeIntersection G (weakCone ∅)
 have graph (x:ZVec d) (y:ZVec e):Fin.append x y∈ R↔ f x=y:=by
  have h0:zToQ (Fin.append x y)∈ weakCone ∅ := by
   show ∀ a∈(∅ : Finset (QVec (d+e))),0≤ dotQ a (zToQ (Fin.append x y))
   simp
  rw [zz1h,and_iff_left h0,AddMonoidHom.mem_ker,
   AddMonoidHom.sub_apply,sub_eq_zero]
  change f (fun i=>Fin.append x y (Fin.castAdd e i)) =
   (fun i=>Fin.append x y (Fin.natAdd d i))↔ _
  simp only [Fin.append_left,Fin.append_right]
 apply zz0z P R _ hP
  (fgFormula (coneOf_fg (zz3f G (weakFG ∅))))
 intro y
 change (∃ x∈ P,f x=y)↔ _
 simp only [graph]
theorem zz2o {P:AddSubmonoid (ZVec d)}
  (hP:AsymptoticallyDefinable P) {C:RatCone d} (hC:C.FG):
  AsymptoticallyDefinable (P ⊓ C.toAddSubmonoid.comap zToQ):=by
 apply zz1k hP
 let M:=C.toAddSubmonoid.comap zToQ
 have he:coneOf M=C:=by
  refine le_antisymm (zz0j M C fun _ h=>h) ?_
  intro x hx
  obtain ⟨n,hn,z,hz⟩:=zz3w x
  have hzC:zToQ z∈ C:=by rw [hz]; exact C.smul_mem (by positivity) hx
  exact (zz03 M x).2 ⟨n,hn,z,hzC,hz.symm⟩
 change RatDefinableCone (coneOf M)
 rw [he]
 exact fgFormula hC
private theorem closureFG {C:RatCone d} (h:RatDefinableCone C):C.topologicalClosure.FG:=by
 classical
 obtain ⟨A,B,cover,inhabited⟩:=cells h
 let K (s : ↥A→ Bool):=weakCone (Finset.univ.image (signedRow s))
 have memK (s : ↥A→ Bool) (x:QVec d):
   x∈ K s↔ ∀ i,0≤ dotQ (signedRow s i) x:=by
  change (∀ b∈ Finset.univ.image (signedRow s),0≤ dotQ b x)↔ _
  refine ⟨fun h i=>h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),fun h b hb=>?_⟩
  obtain ⟨i, -,rfl⟩:=Finset.mem_image.1 hb
  exact h i
 have fg (s : ↥A→ Bool):(K s).FG:=weakFG _
 choose G hG using fg
 have inside (s) (x:QVec d) (hx:cell s x):x∈ K s:=by
  apply (memK s x).2
  intro i
  have hi:=hx i
  unfold cut at hi
  split at hi <;> first | exact le_of_lt hi | exact hi
 have limit (s) (hs:s∈ B):K s≤ C.topologicalClosure:=by
  obtain ⟨y,hy⟩:=inhabited s hs
  intro x hx
  apply (RatCone.zz0k C x).2
  apply rayClosure (y:=y)
  intro n
  apply (cover _).2
  refine ⟨s,hs,fun i=>?_⟩
  have hl:=(memK s x).1 hx i
  have hr:=hy i
  rw [dotAdd,zz0o]
  have hn:=eps_pos n
  unfold cut at hr ⊢
  split_ifs at hr ⊢ <;> positivity
 let D:=B.biUnion G
 have contains:(C:Set (QVec d))⊆ coneSpan (D:Set (QVec d)):=by
  intro x hx
  obtain ⟨s,hs,hc⟩:=(cover x).1 hx
  apply zz9m (S:=(G s:Set (QVec d))) (fun b hb=>Finset.mem_biUnion.2 ⟨s,hs,hb⟩)
  rw [hG s]
  exact inside s x hc
 refine ⟨D,le_antisymm (coneSpan_le.2 ?_)
  (closure_minimal contains (zz3i (show (coneSpan (D:Set (QVec d))).FG from ⟨D,rfl⟩)))⟩
 intro g hg
 obtain ⟨s,hs,hm⟩:=Finset.mem_biUnion.1 hg
 apply limit s hs
 rw [← hG s]
 exact zz0a _ hm
theorem zzae {P:AddSubmonoid (ZVec d)}
  (hP:AsymptoticallyDefinable P):(closedLin P).FG:=by
 have he:closedLin P=latticeConeIntersection (groupHull P) (coneOf P).topologicalClosure:=
  SetLike.ext fun _=>Iff.rfl
 rw [he]
 exact zz3f _ (closureFG hP)
private theorem pieceForm (b:QVec d) {V:Set (QVec d)} (hV:HasConeFormula V):
  HasConeFormula {x:QVec d | ∃ t:ℚ,0< t∧ x - t• b∈ V}:=by
 have pos:HasConeFormula {u:QVec 1 | 0< u 0}:=by
  refine ⟨.neg (.half (fun _ => -1)),fun u=>?_⟩
  simp [ConeFormula.Holds,dotQ,Fin.sum_univ_one]
 refine projectAnd (leftPair d pos) (pullPair hV (fun (u:QVec 1) x=>x - u 0• b)
  (fun a=>Fin.append (fun _:Fin 1 => -dotQ a b) a) ?_) ?_
 ·intro a u x
  rw [dotPair,dotSub,zz0o]
  simp only [dotQ,Fin.sum_univ_one]
  ring
 ·intro x
  exact ⟨fun ⟨t,ht,hv⟩=>⟨fun _=>t,ht,hv⟩,fun ⟨u,hu,hv⟩=>⟨u 0,hu,hv⟩⟩
private theorem absorbPiece {P D:AddSubmonoid (ZVec d)} {a:ZVec d}
    (h:∀ q∈ D,a+ q∈ P) {w:QVec d} (hw:w∈ coneOf D):
    zToQ a+ w∈ coneOf P:=by
  obtain ⟨n,hn,q,hq,he⟩:=(zz03 D _).1 hw
  have ha:a∈ P:=by simpa using h 0 D.zero_mem
  refine (zz03 P _).2 ⟨n,hn,n• a+ q,?_,?_⟩
  · cases n with
    | zero=>omega
    | succ m =>
      rw [succ_nsmul,add_assoc]
      exact P.add_mem (P.nsmul_mem ha m) (h q hq)
  · rw [smul_add,he,map_add,zToQ_nsmul]
theorem zz0u
  (P:AddSubmonoid (ZVec d)) (h:AlmostSemilinear (P:Set (ZVec d))):
  AsymptoticallyDefinable P:=by
 obtain ⟨k,a,D,hD,hP⟩:=h
 have pieces z:z∈ P↔ ∃ i,∃ q∈ D i,a i+ q=z:=by
  change z∈(P:Set _)↔ _
  simp only [hP,Set.mem_iUnion,Set.mem_add,Set.mem_singleton_iff,exists_eq_left,
   SetLike.mem_coe]
 let S (i:Fin k):={x:QVec d | ∃ t:ℚ,0< t∧ x - t• zToQ (a i)∈ coneOf (D i)}
 have cert i:HasConeFormula (S i):=pieceForm _ (hD i)
 apply zz3q (someForm Finset.univ S cert)
 intro x
 constructor
 ·intro hx
  obtain ⟨n,hn,z,hz,rfl⟩:=fraction hx
  obtain ⟨i,q,hq,rfl⟩:=(pieces z).1 hz
  refine ⟨i,Finset.mem_univ _,(n:ℚ)⁻¹,by positivity,?_⟩
  rw [map_add,smul_add,add_sub_cancel_left]
  exact (coneOf (D i)).smul_mem (by positivity) (zz05 hq)
 ·rintro ⟨i,_,t,ht,hv⟩
  have h:=absorbPiece (P:=P) (D:=D i) (a:=a i)
   (fun q hq=>(pieces _).2 ⟨i,q,hq,rfl⟩)
   ((coneOf (D i)).smul_mem (inv_pos.mpr ht).le hv)
  have hx:=(coneOf P).smul_mem ht.le h
  simp only [smul_add,smul_smul,mul_inv_cancel₀ ht.ne',one_smul] at hx
  simp only [add_sub_cancel] at hx
  exact hx
theorem AlmostSemilinear.zz2m {S:Set (ZVec d)}
  (h:AlmostSemilinear S) (f:ZVec d →+ ZVec e):
  AlmostSemilinear (f '' S):=by
 obtain ⟨k,a,D,hD,rfl⟩:=h
 refine ⟨k,fun i=>f (a i),fun i=>(D i).map f,
  fun i=>zz0q (hD i) f,?_⟩
 simp only [Set.image_iUnion,Set.image_add f,Set.image_singleton]
 rfl
theorem AlmostSemilinear.translate {S:Set (ZVec d)}
  (h:AlmostSemilinear S) (a:ZVec d):
  AlmostSemilinear ((fun x=>a+ x) '' S):=by
 obtain ⟨k,b,D,hD,rfl⟩:=h
 refine ⟨k,fun i=>a+ b i,D,hD,?_⟩
 rw [Set.image_iUnion]
 congr 1
 funext i
 simp only [Set.singleton_add,Set.image_image,add_assoc]
private theorem finiteCore (P:AddSubmonoid (ZVec d)):
    ∃ M:AddSubmonoid (ZVec d),M≤ P∧ M.FG∧ ∃ p∈ M,
      ∀ g∈ groupHull P,∃ r:ℕ,g+ r• p∈ M:=by
  classical
  let V:=Submodule.span ℤ (P:Set (ZVec d))
  obtain ⟨s,hs,he⟩:=(Submodule.fg_span_iff_fg_span_finset_subset (R:=ℤ)
    (P:Set (ZVec d))).1 (IsNoetherian.noetherian V)
  let M:=AddSubmonoid.closure (s:Set (ZVec d))
  obtain ⟨k,b,hb⟩:=zz3r s
  have hm i:b i∈ M:=AddSubmonoid.subset_closure (hb ▸ Set.mem_range_self i)
  have hG:groupHull P≤ V.toAddSubgroup:=
    (AddSubgroup.closure_le _).2 fun _ hx=>Submodule.subset_span hx
  refine ⟨M,AddSubmonoid.closure_le.2 hs,
    (AddSubmonoid.fg_iff _).2 ⟨_,rfl,s.finite_toSet⟩,
    ∑ i,b i,M.sum_mem (fun i _=>hm i),?_⟩
  intro g hg
  have hg':g∈ Submodule.span ℤ (Set.range b):=by rw [hb,← he]; exact hG hg
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun ℤ).1 hg'
  let r := ∑ i,(-(c i)).toNat
  refine ⟨r,?_⟩
  rw [← hc,Finset.smul_sum,← Finset.sum_add_distrib]
  apply M.sum_mem
  intro i _
  have bound:(-(c i)).toNat≤ r:=
    Finset.single_le_sum (fun j _=>Nat.zero_le (-(c j)).toNat) (Finset.mem_univ i)
  have hnon:0≤ c i+(r:ℤ):=by omega
  have eq:(((c i+(r:ℤ)).toNat:ℕ):ℤ)=c i+(r:ℤ):=Int.toNat_of_nonneg hnon
  have hh:((c i+(r:ℤ)).toNat:ℕ)• b i=c i• b i+ r• b i:=by
    calc
      _=(((c i+(r:ℤ)).toNat:ℤ))• b i:=(natCast_zsmul _ _).symm
      _=_:=by rw [eq,add_smul]; simp
  exact hh ▸ M.nsmul_mem (hm i) _
private theorem buffered {P M:AddSubmonoid (ZVec d)} (hle:M≤ P) (hfg:M.FG)
  {p:ZVec d} (hp:p∈ M) (hit:∀ g∈ groupHull P,∃ r:ℕ,g+ r• p∈ M)
  {q:ZVec d} (hq:q∈ closedLin P):zToQ (p+q)∈ coneOf P:=by
 classical
 obtain ⟨E,rows⟩:=zz0n (coneOf_fg hfg)
 obtain ⟨hqg,hqc⟩:=(zz0c P q).1 hq
 have ann {a} (ha:a∈ E) (hz:dotQ a (zToQ p)=0):
   ∀ g∈ groupHull P,dotQ a (zToQ g)=0:=by
  have nn (g) (hg:g∈ groupHull P):0≤ dotQ a (zToQ g):=by
   obtain ⟨r,hr⟩:=hit g hg
   simpa only [map_add,zToQ_nsmul,dotAdd,zz0o,hz,mul_zero,add_zero]
    using (rows _).1 (zz05 hr) a ha
  intro g hg
  have neg:=nn (-g) ((groupHull P).neg_mem hg)
  rw [map_neg,dotQ_comm,zz10,dotQ_comm] at neg
  linarith [nn g hg]
 let U:Set (QVec d) := ⋂ a : ↥E,
  {y | 0< dotQ a.1 (zToQ p)→ dotQ a.1 y< dotQ a.1 (zToQ (p+q))}
 have hopen:IsOpen U:=by
  apply isOpen_iInter_of_finite
  intro a
  by_cases h:0< dotQ a.1 (zToQ p)
  ·simp only [h,true_implies]
   apply isOpen_lt _ continuous_const
   unfold dotQ
   fun_prop
  ·simp [h]
 have hnear:zToQ q∈ U:=by
  apply Set.mem_iInter.2
  intro a
  change 0< _→ _< _
  rw [map_add,dotAdd]
  exact fun h=>lt_add_of_pos_left _ h
 obtain ⟨y,hyU,hy⟩:=mem_closure_iff.1 hqc U hopen hnear
 have hd:zToQ (p+q) - y∈ coneOf M:=by
  apply (rows _).2
  intro a ha
  rw [dotSub]
  apply sub_nonneg.2
  rcases ((rows _).1 (zz05 hp) a ha).lt_or_eq with h | h
  ·exact (Set.mem_iInter.1 hyU ⟨a,ha⟩ h).le
  ·obtain ⟨n,_,z,hz,rfl⟩:=fraction hy
   rw [zz0o,ann ha h.symm z (zz09 hz),map_add,dotAdd,
    ann ha h.symm q hqg,← h]
   simp
 have hm:=(coneOf P).add_mem (coneOf_mono hle hd) hy
 simpa only [sub_add_cancel] using hm
private theorem rayFromStep (P:AddSubmonoid (ZVec d)) {x:ZVec d}
  (hx:x∈ groupHull P) {N:ℕ} (hN:0< N) (hs:N• x∈ P)
  (hit:∀ g∈ groupHull P,∃ r:ℕ,g+ r•(N• x)∈ P)
  (g:ZVec d) (hg:g∈ groupHull P):
  ∃ r:ℕ,∀ n:ℕ,g+(r+n)• x∈ P:=by
 classical
 choose r hr using fun i:Fin N =>
  hit (g+ i.val• x) ((groupHull P).add_mem hg ((groupHull P).nsmul_mem hx _))
 let R := ∑ i,r i
 refine ⟨R*N,fun n=>?_⟩
 let i:Fin N:=⟨n % N,Nat.mod_lt n hN⟩
 have bound:r i≤ R:=Finset.single_le_sum (fun j _=>Nat.zero_le (r j)) (Finset.mem_univ i)
 have hm:=P.add_mem (hr i) (P.nsmul_mem hs (R - r i+ n/N))
 have count:i.val+(R+ n/N)*N=R*N+ n:=by
  change n%N+(R+ n/N)*N=R*N+ n
  rw [Nat.add_mul]
  have h:=Nat.mod_add_div n N
  rw [Nat.mul_comm N (n/N)] at h
  omega
 rw [add_assoc,← add_nsmul,show r i+(R - r i+ n/N)=R+ n/N by omega,
  ← mul_smul,add_assoc,← add_nsmul,count] at hm
 exact hm
theorem zz63 (P:AddSubmonoid (ZVec d)):
    ∃ p∈ P,∀ g∈ groupHull P,
      ∀ x∈({p}+(closedLin P:Set (ZVec d))),
        ∃ r:ℕ,∀ n:ℕ,g+(r+ n)• x∈ P:=by
  obtain ⟨M,hle,fg,p,hp,hit⟩:=finiteCore P
  have hp':=hle hp
  refine ⟨p+p,P.add_mem hp' hp',?_⟩
  intro g hg x hx
  obtain ⟨b,hb,q,hq,rfl⟩:=hx
  have eb:b=p+p:=hb
  subst b
  obtain ⟨N,hN,hw⟩:=multiple (buffered hle fg hp hit hq)
  cases N with
  | zero=>omega
  | succ k =>
    let w:=k• p+(k+1)•(p+q)
    have hw':w∈ P:=P.add_mem (P.nsmul_mem hp' k) hw
    have step:(k+1)•(p+p+q)=p+w:=by
      rw [add_assoc p p q,nsmul_add,succ_nsmul p k]
      dsimp [w]
      abel
    apply rayFromStep P (N:=k+1) _ (Nat.succ_pos k) (step.symm ▸ P.add_mem hp' hw') _ g hg
    · exact (groupHull P).add_mem (zz09 (P.add_mem hp' hp')) ((zz0c P q).1 hq).1
    · intro z hz
      obtain ⟨r,hr⟩:=hit z hz
      refine ⟨r,?_⟩
      rw [step,nsmul_add,← add_assoc]
      exact P.add_mem (hle hr) (P.nsmul_mem hw' r)
theorem zz5a {P Q:AddSubmonoid (ZVec d)}
  {a:ZVec d} (h:{a}+(P:Set (ZVec d))⊆ Q):
  closedLin P≤ closedLin Q:=by
 have shift (p) (hp:p∈ P):a+p∈ Q:=h ⟨a,rfl,p,hp,rfl⟩
 have ha:a∈ Q:=by simpa using shift 0 P.zero_mem
 have grp:groupHull P≤ groupHull Q:=by
  apply (AddSubgroup.closure_le _).2
  intro p hp
  simpa using (groupHull Q).sub_mem (zz09 (shift p hp)) (zz09 ha)
 have sub:coneOf P≤(coneOf Q).topologicalClosure:=by
  apply zz0j
  intro p hp
  apply ((coneOf Q).zz0k _).2
  apply rayClosure (y:=zToQ a)
  intro n
  have hh:=(coneOf Q).smul_mem (eps_pos n).le
   (zz05 (shift _ (P.nsmul_mem hp (n+1))))
  simp only [map_add,zToQ_nsmul,smul_add,smul_smul,eps,
   inv_mul_cancel₀ (by positivity:((n+1:ℕ):ℚ)≠0),one_smul] at hh
  rwa [add_comm]
 intro x hx
 obtain ⟨hg,hc⟩:=(zz0c P x).1 hx
 exact (zz0c Q x).2 ⟨grp hg,closure_minimal
  (fun y hy=>((coneOf Q).zz0k y).1 (sub hy)) isClosed_closure hc⟩
end BvasReach.M4
end
section
namespace BvasReach.M4
variable {d e:ℕ}
structure VAS (d:ℕ) where
 init:List (NVec d)
 actions:List (ZVec d)
namespace VAS
def Step (A:List (ZVec d)) (x y:NVec d):Prop:=
 ∃ a∈ A,natToInt y=natToInt x+ a
def CanReach (A:List (ZVec d)):NVec d→ NVec d→ Prop:=
 Relation.ReflTransGen (Step A)
def ReachSet (V:VAS d):Set (NVec d):=
 {y | ∃ x∈ V.init,CanReach V.actions x y}
theorem zz0i {A:List (ZVec d)} {x y z:NVec d}
  (h₁:CanReach A x y) (h₂:CanReach A y z):CanReach A x z:=
 Relation.ReflTransGen.trans h₁ h₂
end VAS
def IsVASSection (X:Set (NVec d)):Prop:=
  ∃ (e:ℕ) (V:VAS (d+ e)) (z:NVec e),
    ∀ x:NVec d,x∈ X↔ Fin.append x z∈ V.ReachSet
end BvasReach.M4
end
section
namespace BvasReach.M4
variable {d:ℕ}
def VASGeometry:Prop:=
  ∀ (n:ℕ) (V:VAS n) (T:Set (NVec n)),IsSemilinearSet T →
    AlmostSemilinear (zImage (V.ReachSet∩ T))
theorem zz36 (hV:VASGeometry) {X:Set (NVec d)}
  (hX:IsVASSection X) (S:Set (NVec d)) (hS:IsSemilinearSet S):
  AlmostSemilinear (zImage (X∩ S)):=by
 obtain ⟨e,V,z,hXV⟩:=hX
 let f:NVec d →+ NVec (d+ e):=
  {toFun:=fun x=>Fin.append x (0:NVec e)
   map_zero':=by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;>
     simp only [Fin.append_left,Fin.append_right,Pi.zero_apply]
   map_add':=by
    intro u v
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;>
     simp only [Fin.append_left,Fin.append_right,Pi.add_apply,
      Pi.zero_apply,add_zero] }
 let k:NVec (d+ e):=Fin.append (0:NVec d) z
 have he (x:NVec d):k+ f x=Fin.append x z:=by
  change Fin.append (0:NVec d) z+ Fin.append x (0:NVec e)=_
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;>
   simp only [Pi.add_apply,Fin.append_left,Fin.append_right,
    Pi.zero_apply,add_zero,zero_add]
 have hL:IsSemilinearSet ((fun x=>Fin.append x z) '' S):=by
  have hs:=IsSemilinearSet.vadd k (hS.image f)
  change IsSemilinearSet ((fun u=>k+ u) '' (f '' S)) at hs
  simpa only [Set.image_image,Function.comp_def,he] using hs
 let p:ZVec (d+ e) →+ ZVec d:=
  {toFun:=fun v i=>v (Fin.castAdd e i)
   map_zero':=rfl
   map_add':=fun _ _=>rfl }
 have hs:=(hV (d+ e) V _ hL).zz2m p
 have hproj:(fun v:NVec (d+ e)=>fun i=>v (Fin.castAdd e i)) ''
   (V.ReachSet∩(fun x=>Fin.append x z) '' S)=X∩ S:=by
  ext x
  constructor
  ·rintro ⟨w,⟨hw,⟨y,hy,rfl⟩⟩,rfl⟩
   have ey:(fun i=>Fin.append y z (Fin.castAdd e i))=y:=
    funext fun i=>Fin.append_left _ _ i
   show (fun i=>Fin.append y z (Fin.castAdd e i))∈ X∩ S
   rw [ey]
   exact ⟨(hXV y).2 hw,hy⟩
  ·rintro ⟨hx,hxS⟩
   exact ⟨Fin.append x z,⟨(hXV x).1 hx,⟨x,hxS,rfl⟩⟩,
    funext fun i=>Fin.append_left _ _ i⟩
 rw [← hproj]
 simp only [zImage,Set.image_image,Function.comp_def] at hs ⊢
 exact hs
end BvasReach.M4
end
section
noncomputable section
namespace BvasReach.M4.VAS
open Relation
variable {d:ℕ}
abbrev Word (d:ℕ):=List (ZVec d)
abbrev Mark (d:ℕ):=ZVec d× NVec d
inductive Trace (A:List (ZVec d)):
  NVec d→ List (Mark d)→ NVec d→ Prop where
 | nil (x):Trace A x [] x
 | cons {x y z a rest}:
   a∈ A→ natToInt y=natToInt x+ a →
   Trace A y rest z→ Trace A x ((a,y) :: rest) z
structure Run (A:List (ZVec d)) where
 src:NVec d
 dst:NVec d
 marks:List (Mark d)
 valid:Trace A src marks dst
variable {A:List (ZVec d)}
def Run.word (r:Run A):Word d:=r.marks.map Prod.fst
def Run.ends (r:Run A):NVec (d+ d):=Fin.append r.src r.dst
def Executes (A:List (ZVec d)) (x:NVec d) (w:Word d) (y:NVec d):Prop:=
 ∃ marks:List (Mark d),marks.map Prod.fst=w∧ Trace A x marks y
def MarkLE (p q:Mark d):Prop:=p.1=q.1∧ p.2≤ q.2
def RunLE (r s:Run A):Prop:=
 r.src≤ s.src∧ r.dst≤ s.dst∧ List.SublistForall₂ MarkLE r.marks s.marks
private def Covers (A:List (ZVec d)) (ms:List (Mark d)) (x y:NVec d):=
 ∃ k,Trace A x k y∧ List.SublistForall₂ MarkLE ms k
private theorem coversEmpty:Covers A []=CanReach A:=by
 funext x y
 apply propext
 constructor
 ·rintro ⟨k,h, -⟩
  induction h with
  | nil=>exact ReflTransGen.refl
  | cons ha he _ ih=>exact ReflTransGen.head (r:=Step A) ⟨_,ha,he⟩ ih
 ·intro h
  refine ReflTransGen.head_induction_on (r:=Step A)
   (motive:=fun s _=>Covers A [] s y) h ⟨[], .nil _, .nil⟩ ?_
  rintro s u ⟨a,ha,he⟩ _ ⟨k,ht,_⟩
  exact ⟨(a,u) :: k, .cons ha he ht, .nil⟩
theorem zz02 (x y:NVec d):
  CanReach A x y↔ ∃ w,Executes A x w y:=by
 rw [← coversEmpty]
 constructor
 ·rintro ⟨k,h,_⟩; exact ⟨_,k,rfl,h⟩
 ·rintro ⟨_,k,_,h⟩; exact ⟨k,h, .nil⟩
private def Tests (s:ZVec d) (w:Word d):=
 ∀ j≤ w.length,∀ i:Fin d,0≤ s i+(w.take j).sum i
private def Admits (A:List (ZVec d)) (s:ZVec d) (w:Word d) (y:NVec d):=
 (∀ a∈ w,a∈ A)∧ natToInt y=s+ w.sum∧ Tests s w
private theorem admitsStep (x y:NVec d) (a:ZVec d) (w:Word d):
    Admits A (natToInt x) (a :: w) y↔ a∈ A∧ Admits A (natToInt x+ a) w y:=by
  have tail:Tests (natToInt x) (a :: w)↔ Tests (natToInt x+ a) w:=by
    constructor
    · intro h j hj i
      simpa only [List.take_succ_cons,List.sum_cons,Pi.add_apply,add_assoc]
        using h (j+1) (Nat.succ_le_succ hj) i
    · intro h j hj i
      cases j with
      | zero=>simp [zz0h]
      | succ j =>
        simpa only [List.take_succ_cons,List.sum_cons,Pi.add_apply,add_assoc]
          using h j (Nat.le_of_succ_le_succ hj) i
  simp only [Admits,List.forall_mem_cons,List.sum_cons,tail,add_assoc,and_assoc]
theorem zz1m (x y:NVec d) (w:Word d):
    Executes A x w y ↔
      (∀ a∈ w,a∈ A)∧ natToInt y=natToInt x+ w.sum ∧
      ∀ j≤ w.length,∀ i:Fin d,0≤ natToInt x i+(w.take j).sum i:=by
  change _↔ Admits A (natToInt x) w y
  constructor
  · rintro ⟨ms,rfl,h⟩
    induction h with
    | nil=>simp [Admits,Tests,zz0h]
    | cons ha he _ ih=>exact (admitsStep _ _ _ _).2 ⟨ha,he ▸ ih⟩
  · induction w generalizing x with
    | nil =>
      intro h
      obtain rfl:y=x:=zz06 (by simpa using h.2.1)
      exact ⟨[],rfl, .nil _⟩
    | cons a w ih =>
      intro h
      obtain ⟨ha,ht⟩:=(admitsStep _ _ _ _).1 h
      let s:=natToInt x+ a
      have hz:natToInt (fun i=>(s i).toNat)=s:=by
        funext i
        apply Int.toNat_of_nonneg
        simpa [s] using ht.2.2 0 (Nat.zero_le _) i
      change Admits A s w y at ht
      rw [← hz] at ht
      obtain ⟨ms,hm,tr⟩:=ih _ ht
      exact ⟨(a,_) :: ms,congrArg (List.cons a) hm, .cons ha hz tr⟩
private theorem shiftEq {x y:NVec d} {a:ZVec d}
  (h:natToInt y=natToInt x+ a) (t:NVec d):
  natToInt (y+ t)=natToInt (x+ t)+ a:=by
 simp only [zz0g,h,add_right_comm]
theorem zz1f {x y:NVec d} {w:Word d}
  (hw:Executes A x w y) (t:NVec d):
  Executes A (x+ t) w (y+ t):=by
 obtain ⟨ha,he,hp⟩:=(zz1m _ _ _).1 hw
 refine (zz1m _ _ _).2 ⟨ha,shiftEq he t,?_⟩
 intro j hj i
 have h:=hp j hj i
 simp only [Pi.add_apply,zz0h] at h ⊢
 omega
private theorem joinTrace {x y z:NVec d} {m n:List (Mark d)} (h:Trace A x m y):
  Trace A y n z→ Trace A x (m ++ n) z:=by
 induction h with
 | nil=>exact id
 | cons ha he _ ih=>exact fun k => .cons ha he (ih k)
private theorem zz7j {c u v s t:NVec d} {p q:Word d}
  (h:Executes A (c+ u) p (c+ v)) (k:Executes A (c+ s) q (c+ t)):
  Executes A (c+(u+ s)) (p ++ q) (c+(v+ t)):=by
 obtain ⟨m,hm,h₁⟩:=zz1f h s
 obtain ⟨n,hn,h₂⟩:=zz1f k v
 rw [show c+ s+ v=c+ v+ s by ac_rfl] at h₂
 exact ⟨m ++ n,by simp only [List.map_append,hm,hn],
  by simpa only [add_assoc,add_comm,add_left_comm] using joinTrace h₁ h₂⟩
theorem zz7i {c x y:NVec d} {w:Word d}
    (hw:Executes A (c+ x) w (c+ y)) (n:ℕ):
    Executes A (c+ n• x) (List.replicate n w).flatten (c+ n• y):=by
  induction n with
  | zero=>simpa using (show Executes A c [] c from ⟨[],rfl, .nil _⟩)
  | succ n ih =>
    simpa only [List.replicate_succ,List.flatten_cons,succ_nsmul,add_comm]
      using zz7j hw ih
theorem runLE_wqo (A:List (ZVec d)):
  WellQuasiOrdered (RunLE (A:=A)):=by
 letI:IsPreorder (Mark d) MarkLE:=
  {refl:=fun p=>⟨rfl,le_refl _⟩
   trans:=fun _ _ _ h k=>⟨h.1.trans k.1,le_trans h.2 k.2⟩ }
 have letters:Set.PartiallyWellOrderedOn {p:Mark d | p.1∈ A} MarkLE:=by
  intro f
  obtain ⟨g,hg⟩:=(nvec_wqo d).exists_monotone_subseq (fun n=>(f n).1.2)
  obtain ⟨i,j,hij,he⟩:=A.finite_toSet.exists_lt_map_eq_of_forall_mem
   (f:=fun n:ℕ=>(f (g n)).1.1) (fun n=>(f (g n)).2)
  exact ⟨_,_,g.strictMono hij,he,hg i j hij.le⟩
 let W:={l:List (Mark d) // ∀ p∈ l,p.1∈ A}
 have words:WellQuasiOrdered (fun s t:W=>List.SublistForall₂ MarkLE s.val t.val):=
  Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ MarkLE letters
 have alphabet {x y ms} (h:Trace A x ms y):∀ p∈ ms,p.1∈ A:=by
  induction h with
  | nil=>simp
  | cons ha _ _ ih=>exact List.forall_mem_cons.2 ⟨ha,ih⟩
 intro f
 exact ((nvec_wqo d).prod ((nvec_wqo d).prod words))
  (fun n=>((f n).src,(f n).dst,⟨_,alphabet (f n).valid⟩))
private theorem appendZero {M:Type*} [Zero M]:
  Fin.append (0:Fin d→ M) (0:Fin d→ M)=0:=by
 refine funext (Fin.addCases (m:=d) (n:=d) ?_ ?_) <;> intro i <;>
  simp only [Fin.append_left,Fin.append_right,Pi.zero_apply]
private theorem appendAdd {M:Type*} [Add M] (x y s t:Fin d→ M):
  Fin.append (x+ s) (y+ t)=Fin.append x y+ Fin.append s t:=by
 refine funext (Fin.addCases (m:=d) (n:=d) ?_ ?_) <;> intro i <;>
  simp only [Fin.append_left,Fin.append_right,Pi.add_apply]
def offsetPairs (A:List (ZVec d)) (c:NVec d):Set (ZVec (d+ d)):=
 {z | ∃ u v:NVec d,z=natToInt (Fin.append u v)∧ CanReach A (c+ u) (c+ v)}
def Transformer (A:List (ZVec d)) (c:NVec d):AddSubmonoid (ZVec (d+ d)) where
 carrier:=offsetPairs A c
 zero_mem':=⟨0,0,by rw [appendZero,zz68],ReflTransGen.refl⟩
 add_mem':=by
  rintro _ _ ⟨u,v,rfl,h⟩ ⟨s,t,rfl,k⟩
  obtain ⟨p,hp⟩:=(zz02 _ _).1 h
  obtain ⟨q,hq⟩:=(zz02 _ _).1 k
  exact ⟨u+s,v+t,by rw [appendAdd,zz0g],
   (zz02 _ _).2 ⟨_,zz7j hp hq⟩⟩
def relComp (R S:AddSubmonoid (ZVec (d+ d))):AddSubmonoid (ZVec (d+ d)) where
 carrier:={z | ∃ x y t:ZVec d,z=Fin.append x t ∧
  Fin.append x y∈ R∧ Fin.append y t∈ S}
 zero_mem':=⟨0,0,0,appendZero.symm,by simpa only [appendZero] using R.zero_mem,
  by simpa only [appendZero] using S.zero_mem⟩
 add_mem':=by
  rintro _ _ ⟨x,y,t,rfl,h,k⟩ ⟨u,v,w,rfl,h',k'⟩
  exact ⟨x+u,y+v,t+w,(appendAdd ..).symm,
   by simpa only [appendAdd] using R.add_mem h h',
   by simpa only [appendAdd] using S.add_mem k k'⟩
def Run.period (r:Run A):AddSubmonoid (ZVec (d+ d)):=
 r.marks.foldl (fun R p=>relComp R (Transformer A p.2)) (Transformer A r.src)
private def Models (R:AddSubmonoid (ZVec (d+ d))) (P:NVec d→ NVec d→ Prop):=
 ∀ z,z∈ R↔ ∃ u v,z=natToInt (Fin.append u v)∧ P u v
private theorem castParts {x y:ZVec d} {u v:NVec d}:
  Fin.append x y=natToInt (Fin.append u v)↔ x=natToInt u∧ y=natToInt v:=by
 simp only [funext_iff,Fin.forall_fin_add,Fin.append_left,Fin.append_right,zz0h]
private theorem modelsComp {R S:AddSubmonoid (ZVec (d+ d))} {P Q}
  (h:Models R P) (k:Models S Q):Models (relComp R S) (Comp P Q):=by
 intro z
 constructor
 ·rintro ⟨x,y,t,rfl,hx,ht⟩
  obtain ⟨u,i,hi,hp⟩:=(h _).1 hx
  obtain ⟨j,v,hj,hq⟩:=(k _).1 ht
  obtain ⟨rfl,rfl⟩:=castParts.1 hi
  obtain ⟨he,rfl⟩:=castParts.1 hj
  cases zz06 he
  exact ⟨u,v,castParts.2 ⟨rfl,rfl⟩,i,hp,hq⟩
 ·rintro ⟨u,v,rfl,i,hp,hq⟩
  have pair (s t:NVec d) := @castParts d (natToInt s) (natToInt t) s t
  exact ⟨natToInt u,natToInt i,natToInt v,((pair u v).2 ⟨rfl,rfl⟩).symm,
   (h _).2 ⟨u,i,(pair u i).2 ⟨rfl,rfl⟩,hp⟩,
   (k _).2 ⟨i,v,(pair i v).2 ⟨rfl,rfl⟩,hq⟩⟩
private def atOffsets (c f:NVec d) (P:NVec d→ NVec d→ Prop) (u v:NVec d):=
 P (c+ u) (f+ v)
private theorem modelsGap (A:List (ZVec d)) (c:NVec d):
  Models (Transformer A c) (atOffsets c c (CanReach A)):=fun _=>Iff.rfl
private theorem firstMatch {c b x z:NVec d} {a:ZVec d} {k ms:List (Mark d)}
    (hb:natToInt b=natToInt c+ a) (ht:Trace A x k z):
    List.SublistForall₂ MarkLE ((a,b) :: ms) k →
    ∃ t,CanReach A x (c+t)∧ Covers A ms (b+t) z:=by
  induction ht with
  | nil=>intro e; cases e
  | @cons x B z act rest ha hs ht ih =>
    intro e
    cases e with
    | cons hm em =>
      change a=act∧ b≤ B at hm
      obtain ⟨rfl,hle⟩:=hm
      obtain ⟨t,rfl⟩:=exists_add_of_le hle
      have hx:x=c+t:=zz06 (add_right_cancel (hs.symm.trans (shiftEq hb t)))
      subst x
      exact ⟨t,ReflTransGen.refl,rest,ht,em⟩
    | cons_right em =>
      obtain ⟨t,h,tail⟩:=ih em
      exact ⟨t,ReflTransGen.head (r:=Step A) ⟨_,ha,hs⟩ h,tail⟩
private theorem coverStep {c b f:NVec d} {a:ZVec d} {ms:List (Mark d)}
  (ha:a∈ A) (hb:natToInt b=natToInt c+ a):
  atOffsets c f (Covers A ((a,b) :: ms)) =
   Comp (atOffsets c c (CanReach A)) (atOffsets b f (Covers A ms)):=by
 funext u v
 apply propext
 constructor
 ·rintro ⟨k,ht,e⟩; exact firstMatch hb ht e
 ·rintro ⟨t,gap,k,ht,e⟩
  change CanReach A (c+u) (c+t) at gap
  rw [← coversEmpty] at gap
  obtain ⟨g,hg, -⟩:=gap
  refine ⟨g ++((a,b+t) :: k),joinTrace hg (.cons ha (shiftEq hb t) ht),?_⟩
  clear hg
  induction g with
  | nil=>exact .cons ⟨rfl,le_self_add⟩ e
  | cons _ _ ih=>exact .cons_right ih
private theorem foldModel {c f:NVec d} {ms} (h:Trace A c ms f):
    ∀ {R P},Models R (Comp P (atOffsets c c (CanReach A))) →
      Models (ms.foldl (fun S p=>relComp S (Transformer A p.2)) R)
        (Comp P (atOffsets c f (Covers A ms))):=by
  induction h with
  | nil=>simpa only [List.foldl_nil,coversEmpty] using (fun {R P} h=>h:
      ∀ {R P},Models R (Comp P (atOffsets _ _ (CanReach A)))→ Models R (Comp P (atOffsets _ _ (CanReach A))))
  | cons ha he _ ih =>
    intro R P hR
    rw [List.foldl_cons,coverStep ha he,← comp_assoc]
    exact ih (modelsComp hR (modelsGap A _))
theorem zz1g (r:Run A) (z:ZVec (d+ d)):
    z∈ r.period↔ ∃ s:Run A,RunLE r s ∧
      natToInt s.ends=natToInt r.ends+ z:=by
  have h:=foldModel r.valid (R:=Transformer A r.src) (P:=Eq)
  simp only [eq_comp] at h
  unfold Run.period
  rw [h (modelsGap A r.src) z]
  constructor
  · rintro ⟨u,v,rfl,k,ht,e⟩
    refine ⟨⟨_,_,k,ht⟩,⟨le_self_add,le_self_add,e⟩,?_⟩
    change natToInt (Fin.append (r.src+u) (r.dst+v))=_
    rw [appendAdd,zz0g]
    rfl
  · rintro ⟨s,⟨hs,hd,e⟩,he⟩
    obtain ⟨u,hu⟩:=exists_add_of_le hs
    obtain ⟨v,hv⟩:=exists_add_of_le hd
    refine ⟨u,v,?_,s.marks,?_,e⟩
    · exact add_left_cancel (by
        simpa only [Run.ends,hu,hv,appendAdd,zz0g] using he.symm)
    · simpa only [← hu,← hv] using s.valid
end BvasReach.M4.VAS
end
end
section
noncomputable section
namespace BvasReach.M4.VAS
variable {d:ℕ} {A:List (ZVec d)}
structure ProductionTriple (A:List (ZVec d)) where
 input:NVec d
 capacity:NVec d
 output:NVec d
 reachable:CanReach A (capacity+ input) (capacity+ output)
namespace ProductionTriple
variable (g:ProductionTriple A)
def runs:Set (Run A):=
 {r | ∃ n:ℕ,r.src=g.capacity+ n• g.input ∧
  r.dst=g.capacity+ n• g.output}
def visited:Set (NVec d):=
 {q | ∃ n:ℕ,CanReach A (g.capacity+ n• g.input) q ∧
  CanReach A q (g.capacity+ n• g.output)}
def intra:Set (NVec d):={h | g.capacity+ h∈ g.visited}
noncomputable def bounded:Finset (Fin d):=by
 classical
 exact Finset.univ.filter (fun i=>∃ b:ℕ,∀ q∈ g.visited,q i≤ b)
private theorem bound_iff {i:Fin d}:
  i∈ g.bounded↔ ∃ b:ℕ,∀ q∈ g.visited,q i≤ b:=by
 classical
 simp [bounded]
private theorem shiftReach {x y:NVec d} (h:CanReach A x y) (t:NVec d):
  CanReach A (x+ t) (y+ t):=by
 obtain ⟨w,hw⟩:=(zz02 _ _).1 h
 exact (zz02 _ _).2 ⟨w,zz1f hw t⟩
private theorem insertVisit {q h:NVec d} (hq:q∈ g.visited) (hh:h∈ g.intra):
  q+ h∈ g.visited:=by
 obtain ⟨n,a,b⟩:=hq
 obtain ⟨m,u,v⟩:=hh
 refine ⟨m+ n,zz0i ?_ (shiftReach a h),zz0i (shiftReach b h) ?_⟩
 ·simpa only [add_nsmul,add_assoc,add_comm,add_left_comm] using shiftReach u (n• g.input)
 ·simpa only [add_nsmul,add_assoc,add_comm,add_left_comm] using shiftReach v (n• g.output)
private theorem zz69:g.capacity∈ g.visited:=by
 refine ⟨0,?_,?_⟩ <;> simp only [zero_smul,add_zero] <;> exact Relation.ReflTransGen.refl
private def periods:AddSubmonoid (NVec d) where
 carrier:=g.intra
 zero_mem':=by change g.capacity+0∈ g.visited; simpa using g.zz69
 add_mem':=by
  intro h k hh hk
  change g.capacity+(h+ k)∈ g.visited
  rw [← add_assoc]
  exact g.insertVisit hh hk
private theorem leScale (n k:ℕ) (hk:k≠0):n≤ n* k:=by
 simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (show 1≤ k by omega)
private theorem zeroBound {h:NVec d} (hh:h∈ g.intra) {i:Fin d}
  (hi:i∈ g.bounded):h i=0:=by
 obtain ⟨b,hb⟩:=g.bound_iff.mp hi
 have hvis:g.capacity+(b+1)• h∈ g.visited:=g.periods.nsmul_mem hh _
 have small:=hb _ hvis
 simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at small
 by_contra hn
 have large:=leScale (b+1) _ hn
 omega
private theorem comparable {q t:NVec d} (hq:q∈ g.visited) (ht:t∈ g.visited)
  (hle:q≤ t):∃ k∈ g.intra,t≤ q+ k:=by
 obtain ⟨v,rfl⟩:=exists_add_of_le hle
 obtain ⟨m,qin,qout⟩:=hq
 obtain ⟨n,tin,tout⟩:=ht
 let x:=m• g.input
 let y:=m• g.output
 refine ⟨v+ x+ y,⟨n+ m,?_,?_⟩,?_⟩
 ·apply zz0i (y:=(q+ v)+ x)
  ·simpa only [x,add_nsmul,add_assoc] using shiftReach tin x
  ·simpa only [x,y,add_assoc,add_left_comm,add_comm] using shiftReach qout (v+ x)
 ·apply zz0i (y:=(q+ v)+ y)
  ·simpa only [x,y,add_assoc,add_left_comm,add_comm] using shiftReach qin (v+ y)
  ·simpa only [y,add_nsmul,add_assoc] using shiftReach tout y
 ·intro i
  change q i+ v i≤ q i+(v i+ x i+ y i)
  omega
theorem zz4d:
  ∃ h∈ g.intra,∀ i,h i=0↔ i∈ g.bounded:=by
 classical
 have hw:WellQuasiOrdered (fun x y:g.visited=>x.val≤ y.val):=
  fun f=>nvec_wqo d (fun n=>(f n).val)
 obtain ⟨B,basis⟩:=zz0e hw
 have one (i:Fin d):∃ h:g.periods,h.val i=0→ i∈ g.bounded:=by
  by_cases ex:∃ h:g.periods,h.val i≠0
  ·obtain ⟨h,hh⟩:=ex
   exact ⟨h,fun hz=>(hh hz).elim⟩
  refine ⟨0,fun _=>g.bound_iff.mpr ⟨B.sup (fun u=>u.val i),?_⟩⟩
  intro t ht
  obtain ⟨b,hb,hbt⟩:=basis ⟨t,ht⟩
  obtain ⟨k,hk,hdom⟩:=g.comparable b.property ht hbt
  have hz:k i=0:=by
   by_contra hn
   exact ex ⟨⟨k,hk⟩,hn⟩
  have h:t i≤ b.val i+ k i:=hdom i
  rw [hz,add_zero] at h
  exact h.trans (Finset.le_sup (f:=fun u:g.visited=>u.val i) hb)
 choose u hu using one
 let v:NVec d := ∑ i,(u i).val
 have hv:v∈ g.periods:=g.periods.sum_mem (fun i _=>(u i).property)
 refine ⟨v,hv,fun i=>⟨?_,g.zeroBound hv⟩⟩
 intro hz
 apply hu i
 have h:(u i).val i≤ v i:=by
  dsimp only [v]
  rw [Finset.sum_apply]
  exact Finset.single_le_sum (fun j _=>Nat.zero_le ((u j).val i)) (Finset.mem_univ i)
 omega
end ProductionTriple
abbrev Vertex (d:ℕ):=Fin d→ WithTop ℕ
def projectState (I:Finset (Fin d)) (q:NVec d):Vertex d:=
 fun i=>if i∈ I then (q i:WithTop ℕ) else ⊤
structure Arc (d:ℕ) where
 src:Vertex d
 act:ZVec d
 dst:Vertex d
structure ProductionGraph (d:ℕ) where
 vertices:Finset (Vertex d)
 edges:Finset (Arc d)
inductive Walk (G:ProductionGraph d):
  Vertex d→ List (Arc d)→ Vertex d→ Prop where
 | nil {s}:s∈ G.vertices→ Walk G s [] s
 | cons {e p t}:e∈ G.edges→ Walk G e.dst p t→ Walk G e.src (e :: p) t
def StronglyConnected (G:ProductionGraph d):Prop:=
 ∀ s∈ G.vertices,∀ t∈ G.vertices,∃ p,Walk G s p t
def projectedArcs (I:Finset (Fin d)):NVec d→ List (Mark d)→ List (Arc d)
 | _,[]=>[]
 | x,(a,y) :: rest =>
   ⟨projectState I x,a,projectState I y⟩ :: projectedArcs I y rest
namespace ProductionTriple
variable (g:ProductionTriple A)
def special:Vertex d:=projectState g.bounded g.capacity
def states:Set (Vertex d):=projectState g.bounded '' g.visited
def transitions:Set (Arc d):=
 {e | ∃ r∈ g.runs,e∈ projectedArcs g.bounded r.src r.marks}
private theorem projectEq {I:Finset (Fin d)} {x y:NVec d}:
  projectState I x=projectState I y↔ ∀ i∈ I,x i=y i:=by
 constructor
 ·intro h i hi
  simpa [projectState,hi] using congrFun h i
 ·intro h
  funext i
  by_cases hi:i∈ I <;> simp [projectState,hi,h]
private abbrev entryAt (n:ℕ):=g.capacity+ n• g.input
private abbrev exitAt (n:ℕ):=g.capacity+ n• g.output
private theorem scaledRoot (n:ℕ):
  projectState g.bounded (g.entryAt n)=g.special ∧
  projectState g.bounded (g.exitAt n)=g.special:=by
 have root (v:NVec d) (hv:v∈ g.intra):
   projectState g.bounded (g.capacity+ n• v)=g.special:=by
  apply projectEq.mpr
  intro i hi
  rw [Pi.add_apply,g.zeroBound (g.periods.nsmul_mem hv n) hi,add_zero]
 constructor <;> apply root <;> refine ⟨1,?_,?_⟩ <;>
  simp only [one_smul] <;> first | exact g.reachable | exact Relation.ReflTransGen.refl
theorem zz8k {r:Run A} (hr:r∈ g.runs):
  projectState g.bounded r.src=g.special ∧
  projectState g.bounded r.dst=g.special:=by
 obtain ⟨n,hx,hy⟩:=hr
 rw [hx,hy]
 exact g.scaledRoot n
private theorem rigid {x t:NVec d} (hx:projectState g.bounded x∈ g.states)
  (ht:t∈ g.visited) (hle:x≤ t):∀ i∈ g.bounded,x i=t i:=by
 obtain ⟨q,hq,eq⟩:=hx
 obtain ⟨v,hv,zeros⟩:=g.zz4d
 let m:=Finset.univ.sup q
 have lift:q≤ t+ m• v:=by
  intro i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hi:i∈ g.bounded
  ·have h:=projectEq.mp eq i hi
   have h':x i≤ t i:=hle i
   omega
  ·have large:=leScale m (v i) (fun hz=>hi ((zeros i).1 hz))
   have bound:q i≤ m:=Finset.le_sup (f:=q) (Finset.mem_univ i)
   omega
 obtain ⟨k,hk,dom⟩:=g.comparable hq (g.insertVisit ht (g.periods.nsmul_mem hv m)) lift
 intro i hi
 have h:(t+ m• v) i≤(q+ k) i:=dom i
 simp only [Pi.add_apply,g.zeroBound hk hi,add_zero] at h
 have hq':=projectEq.mp eq i hi
 have hx':x i≤ t i:=hle i
 omega
private theorem traceReach {x z:NVec d} {l:List (Mark d)} (t:Trace A x l z):
  CanReach A x z:=
 (zz02 _ _).2 ⟨l.map Prod.fst,l,rfl,t⟩
private theorem asTrace {x z:NVec d} (h:CanReach A x z):∃ l,Trace A x l z:=by
 obtain ⟨_,l,_,ht⟩:=(zz02 _ _).1 h
 exact ⟨l,ht⟩
private abbrev Fits (n:ℕ) (x z:NVec d):=
 CanReach A (g.entryAt n) x∧ CanReach A z (g.exitAt n)
private theorem advance {n x y z a} (w:g.Fits n x z) (ha:a∈ A)
  (hxy:natToInt y=natToInt x+ a):g.Fits n y z:=
 ⟨zz0i w.1 (Relation.ReflTransGen.single (show Step A x y from ⟨a,ha,hxy⟩)),w.2⟩
private theorem atStart {n x l z} (w:g.Fits n x z) (ht:Trace A x l z):
  x∈ g.visited:=⟨n,w.1,zz0i (traceReach ht) w.2⟩
private theorem fitsRun {r:Run A} (hr:r∈ g.runs):∃ n,g.Fits n r.src r.dst:=by
 obtain ⟨n,hs,ht⟩:=hr
 refine ⟨n,?_,?_⟩
 ·rw [hs]; exact Relation.ReflTransGen.refl
 ·rw [ht]; exact Relation.ReflTransGen.refl
private theorem headData {x z:NVec d} {m:Mark d} {l} (ht:Trace A x (m :: l) z):
  m.1∈ A∧ natToInt m.2=natToInt x+ m.1∧ Trace A m.2 l z:=by
 cases ht with | cons ha he tail=>exact ⟨ha,he,tail⟩
private theorem pullSuffix {p q} (emb:List.SublistForall₂ (MarkLE (d:=d)) p q):
    ∀ {x z X Z n},Trace A x p z→ Trace A X q Z→ g.Fits n X Z →
      projectState g.bounded z∈ g.states→ projectState g.bounded x∈ g.states:=by
  induction emb with
  | nil =>
    intro x z X Z n t _ _ hz
    cases t
    exact hz
  | cons_right _ ih =>
    intro x z X Z n t T w hz
    obtain ⟨ha,he,tail⟩:=headData T
    exact ih t tail (g.advance w ha he) hz
  | @cons m M p q hmark _ ih =>
    intro x z X Z n t T w hz
    obtain ⟨_,h,tail⟩:=headData t
    obtain ⟨ha,H,rest⟩:=headData T
    have w':=g.advance w ha H
    have same:=g.rigid (ih tail rest w' hz) (g.atStart w' rest) hmark.2
    refine ⟨X,g.atStart w T,projectEq.mpr ?_⟩
    intro i hi
    have h₁:(m.2 i:ℤ)=(x i:ℤ)+ m.1 i:=congrFun h i
    have h₂:(M.2 i:ℤ)=(X i:ℤ)+ M.1 i:=congrFun H i
    rw [same i hi,(show m.1=M.1 from hmark.1)] at h₁
    omega
private theorem maskCover (A:List (ZVec d)) (c:NVec d) (I:Finset (Fin d)):
    ∃ V:Finset (Vertex d),∀ g:ProductionTriple A,
      g.capacity=c→ g.bounded=I→ g.states⊆↑V:=by
  classical
  let S:={r:Run A | projectState I r.dst=projectState I c}
  have hw:WellQuasiOrdered (fun b r:S=>RunLE b.val r.val):=
    fun f=>runLE_wqo A (fun n=>(f n).val)
  obtain ⟨B,basis⟩:=zz0e hw
  refine ⟨B.image (fun b=>projectState I b.val.src),?_⟩
  intro g hc hI
  subst c
  subst I
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨n,hin,hout⟩:=hx
  obtain ⟨l,hl⟩:=asTrace hout
  let r:Run A:=⟨x,g.exitAt n,l,hl⟩
  have hr:r∈ S:=(g.scaledRoot n).2
  obtain ⟨b,hb,hbr⟩:=basis ⟨r,hr⟩
  have emb:RunLE b.val r:=hbr
  have root:projectState g.bounded b.val.dst∈ g.states:=by
    rw [show projectState g.bounded b.val.dst=g.special from b.property]
    exact ⟨_,g.zz69,rfl⟩
  have fit:g.Fits n r.src r.dst:=⟨hin,Relation.ReflTransGen.refl⟩
  have src:=g.pullSuffix emb.2.2 b.val.valid r.valid fit root
  exact Finset.mem_image.mpr
    ⟨b,hb,projectEq.mpr (g.rigid src (show x∈ g.visited from ⟨n,hin,hout⟩) emb.1)⟩
private def EdgeData (e:Arc d):Prop:=
  ∃ x∈ g.visited,∃ y∈ g.visited,e.src=projectState g.bounded x ∧
    e.dst=projectState g.bounded y∧ e.act∈ A∧ natToInt y=natToInt x+ e.act
private theorem inspectTrace {n x l z} (t:Trace A x l z):
    g.Fits n x z→ ∀ e∈ projectedArcs g.bounded x l,g.EdgeData e:=by
  induction t with
  | nil=>simp [projectedArcs]
  | @cons x y z a l ha he tail ih =>
    intro w e hm
    have w':=g.advance w ha he
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x,g.atStart w (.cons ha he tail),y,g.atStart w' tail,rfl,rfl,ha,he⟩
    · exact ih w' e hm
private theorem edgeData {e:Arc d} (he:e∈ g.transitions):g.EdgeData e:=by
 obtain ⟨r,hr,hm⟩:=he
 obtain ⟨_,w⟩:=g.fitsRun hr
 exact g.inspectTrace r.valid w e hm
private theorem incidence {e:Arc d} (he:e∈ g.transitions):
  e.src∈ g.states∧ e.act∈ A∧ e.dst∈ g.states:=by
 obtain ⟨x,hx,y,hy,hs,ht,ha,_⟩:=g.edgeData he
 exact ⟨⟨x,hx,hs.symm⟩,ha,⟨y,hy,ht.symm⟩⟩
private theorem covers (A:List (ZVec d)) (c:NVec d):
    ∃ (V:Finset (Vertex d)) (E:Finset (Arc d)),∀ g:ProductionTriple A,
      g.capacity=c→ g.states⊆↑V∧ g.transitions⊆↑E:=by
  classical
  choose C hC using maskCover A c
  let V:=Finset.univ.biUnion C
  let E:=(V.product (A.toFinset.product V)).image
    (fun p=>(⟨p.1,p.2.1,p.2.2⟩:Arc d))
  refine ⟨V,E,?_⟩
  intro g hc
  have hv:g.states⊆↑V:=by
    intro s hs
    exact Finset.mem_biUnion.mpr ⟨g.bounded,Finset.mem_univ _,hC _ g hc rfl hs⟩
  refine ⟨hv,?_⟩
  intro e he
  obtain ⟨hs,ha,ht⟩:=g.incidence he
  exact Finset.mem_image.mpr ⟨(e.src,e.act,e.dst),Finset.mem_product.mpr
    ⟨hv hs,Finset.mem_product.mpr ⟨List.mem_toFinset.mpr ha,hv ht⟩⟩,rfl⟩
theorem zz7q:g.states.Finite∧ g.transitions.Finite:=by
 obtain ⟨V,E,cover⟩:=covers A g.capacity
 obtain ⟨hv,he⟩:=cover g rfl
 exact ⟨V.finite_toSet.subset hv,E.finite_toSet.subset he⟩
noncomputable def graph:ProductionGraph d:=
 ⟨g.zz7q.1.toFinset,g.zz7q.2.toFinset⟩
private theorem vertex_iff {s}:s∈ g.graph.vertices↔ s∈ g.states:=
 Set.Finite.mem_toFinset _
private theorem edge_iff {e}:e∈ g.graph.edges↔ e∈ g.transitions:=
 Set.Finite.mem_toFinset _
theorem zz16:
  g.special∈ g.graph.vertices∧ ∀ e∈ g.graph.edges,
   e.src∈ g.graph.vertices∧ e.act∈ A∧ e.dst∈ g.graph.vertices:=by
 simp only [graph,Set.Finite.mem_toFinset]
 exact ⟨⟨_,g.zz69,rfl⟩,fun _=>g.incidence⟩
private theorem prependEdge (I:Finset (Fin d)) {u x p} (hp:Trace A u p x):
    ∀ {q z e},Trace A x q z→ e∈ projectedArcs I x q →
      ∃ l,Trace A u l z∧ e∈ projectedArcs I u l:=by
  induction hp with
  | nil=>exact fun ht he=>⟨_,ht,he⟩
  | cons ha heq _ ih =>
    intro q z e ht he
    obtain ⟨l,hl,hm⟩:=ih ht he
    exact ⟨_,Trace.cons ha heq hl,List.mem_cons_of_mem _ hm⟩
private theorem walkFit {n x l z} (t:Trace A x l z):
    g.Fits n x z→ Walk g.graph (projectState g.bounded x)
      (projectedArcs g.bounded x l) (projectState g.bounded z):=by
  induction t with
  | nil x =>
    intro w
    exact .nil (g.vertex_iff.mpr ⟨x,⟨n,w.1,w.2⟩,rfl⟩)
  | @cons x y z a l ha he tail ih =>
    intro w
    let e:Arc d:=⟨projectState g.bounded x,a,projectState g.bounded y⟩
    refine Walk.cons (e:=e) (g.edge_iff.mpr ?_) (ih (g.advance w ha he))
    obtain ⟨p,hp⟩:=asTrace w.1
    obtain ⟨q,hq⟩:=asTrace (zz0i (traceReach tail) w.2)
    have hm:e∈ projectedArcs g.bounded x ((a,y) :: q):=List.mem_cons.mpr (.inl rfl)
    obtain ⟨ms,hms,hm'⟩:=prependEdge g.bounded hp (Trace.cons ha he hq) hm
    exact ⟨⟨_,_,ms,hms⟩,⟨n,rfl,rfl⟩,hm'⟩
theorem run_cycle {r:Run A} (hr:r∈ g.runs):
  Walk g.graph g.special (projectedArcs g.bounded r.src r.marks) g.special:=by
 obtain ⟨hs,ht⟩:=g.zz8k hr
 obtain ⟨_,w⟩:=g.fitsRun hr
 simpa only [hs,ht] using g.walkFit r.valid w
private theorem joinWalk {G:ProductionGraph d} {s t p} (h:Walk G s p t):
  ∀ {u q},Walk G t q u→ Walk G s (p ++ q) u:=by
 induction h with
 | nil=>exact fun hq=>hq
 | cons he _ ih=>exact fun hq => .cons he (ih hq)
theorem graph_connected:StronglyConnected g.graph:=by
 have legs {s} (hs:s∈ g.graph.vertices):
   (∃ p,Walk g.graph g.special p s)∧(∃ q,Walk g.graph s q g.special):=by
  obtain ⟨x,⟨n,hin,hout⟩,rfl⟩:=g.vertex_iff.mp hs
  obtain ⟨_,hp⟩:=asTrace hin
  obtain ⟨_,hq⟩:=asTrace hout
  have left:=g.walkFit hp (n:=n) ⟨Relation.ReflTransGen.refl,hout⟩
  have right:=g.walkFit hq (n:=n) ⟨hin,Relation.ReflTransGen.refl⟩
  rw [(g.scaledRoot n).1] at left
  rw [(g.scaledRoot n).2] at right
  exact ⟨⟨_,left⟩,⟨_,right⟩⟩
 intro s hs t ht
 obtain ⟨_,hp⟩:=(legs hs).2
 obtain ⟨_,hq⟩:=(legs ht).1
 exact ⟨_,joinWalk hp hq⟩
private theorem walkValue {s t p i} (hi:i∈ g.bounded) (hp:Walk g.graph s p t):
    ∀ m:ℕ,s i=(m:WithTop ℕ)→ ∃ n:ℕ,t i=(n:WithTop ℕ) ∧
      (n:ℤ)=(m:ℤ)+(p.map Arc.act).sum i:=by
  induction hp with
  | nil=>exact fun m hm=>⟨m,hm,by simp⟩
  | @cons e p t he _ ih =>
    intro m hm
    obtain ⟨x,_,y,_,hs,ht,_,eq⟩:=g.edgeData (g.edge_iff.mp he)
    have hx:x i=m:=by simpa [hs,projectState,hi] using hm
    obtain ⟨n,hn,hsum⟩:=ih (y i) (by simp [ht,projectState,hi])
    have step:(y i:ℤ)=(x i:ℤ)+ e.act i:=congrFun eq i
    refine ⟨n,hn,?_⟩
    simp only [List.map_cons,List.sum_cons,Pi.add_apply]
    omega
theorem zzah {s:Vertex d} {p:List (Arc d)}
    (hp:Walk g.graph g.special p s):
    ∀ i∈ g.bounded,∃ n:ℕ,s i=(n:WithTop ℕ) ∧
      (n:ℤ)=natToInt g.capacity i+(p.map Arc.act).sum i:=by
  intro i hi
  exact g.walkValue hi hp (g.capacity i) (by simp [special,projectState,hi])
end ProductionTriple
structure ProductionDescription (d:ℕ) where
 graph:ProductionGraph d
 inputSupport:Finset (Fin d)
 outputSupport:Finset (Fin d)
noncomputable def productionDescription (g:ProductionTriple A):
  ProductionDescription d:=
 ⟨g.graph,Finset.univ.filter (fun i=>0< g.input i),
  Finset.univ.filter (fun i=>0< g.output i)⟩
def descriptions (A:List (ZVec d)) (c:NVec d):Set (ProductionDescription d):=
 {D | ∃ g:ProductionTriple A,g.capacity=c∧ productionDescription g=D}
theorem zz3m (A:List (ZVec d)) (c:NVec d):
    (descriptions A c).Finite:=by
  classical
  obtain ⟨V,E,cover⟩:=ProductionTriple.covers A c
  let T:=V.powerset.product (E.powerset.product
    (Finset.univ:Finset (Finset (Fin d)× Finset (Fin d))))
  let pack:Finset (Vertex d)× Finset (Arc d)× Finset (Fin d)× Finset (Fin d) →
      ProductionDescription d:=fun p=>⟨⟨p.1,p.2.1⟩,p.2.2.1,p.2.2.2⟩
  apply (T.image pack).finite_toSet.subset
  rintro _ ⟨g,hc,rfl⟩
  obtain ⟨hv,he⟩:=cover g hc
  apply Finset.mem_image.mpr
  refine ⟨(g.graph.vertices,g.graph.edges,(productionDescription g).inputSupport,
    (productionDescription g).outputSupport),?_,rfl⟩
  apply Finset.mem_product.mpr
  constructor
  · exact Finset.mem_powerset.mpr (fun _ hs=>hv (g.vertex_iff.mp hs))
  · exact Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (fun _ hs=>he (g.edge_iff.mp hs)),Finset.mem_univ _⟩
end BvasReach.M4.VAS
end
end
section
noncomputable section
namespace BvasReach.M4.VAS
open scoped BigOperators
variable {d:ℕ} {A:List (ZVec d)}
abbrev EdgeIndex (G:ProductionGraph d) := ↥G.edges
def Balanced {K:Type*} [AddCommMonoid K] (G:ProductionGraph d)
    (f:EdgeIndex G→ K):Prop:=by
  classical
  exact ∀ s∈ G.vertices,
    (∑ e:EdgeIndex G,if e.val.src=s then f e else 0) =
    (∑ e:EdgeIndex G,if e.val.dst=s then f e else 0)
def flowEffect (G:ProductionGraph d) (f:EdgeIndex G→ ℚ):
    Fin d→ ℚ:=
  fun i => ∑ e:EdgeIndex G,f e*(e.val.act i:ℚ)
def HasSupport (I:Finset (Fin d)) (x:Fin d→ ℚ):Prop:=
 ∀ i,0≤ x i∧(0< x i↔ i∈ I)
def FlowWitness (D:ProductionDescription d) (u v:Fin d→ ℚ)
    (f:EdgeIndex D.graph→ ℚ):Prop:=
  HasSupport D.inputSupport u∧ HasSupport D.outputSupport v ∧
  (∀ e,0< f e)∧ Balanced D.graph f ∧
  ∀ i,v i - u i=flowEffect D.graph f i
def region (D:ProductionDescription d):Set (Fin (d+ d)→ ℚ):=
 {z | ∃ (u v:Fin d→ ℚ) (f:EdgeIndex D.graph→ ℚ),
  z=Fin.append u v∧ FlowWitness D u v f}
namespace CirculationAux
variable {G:ProductionGraph d} {a b t:Vertex d} {p q:List (Arc d)}
def readFlow (G:ProductionGraph d) (f:EdgeIndex G→ ℚ) (w:Arc d→ ℚ):=
 ∑ e,f e* w e.val
def indicator (s x:Vertex d):ℚ:=by classical exact if x=s then 1 else 0
def boundary (s:Vertex d) (e:Arc d):=indicator s e.src - indicator s e.dst
def coord (i:Fin d) (e:Arc d):ℚ:=e.act i
def PathLaw (G:ProductionGraph d) (a b:Vertex d) (f:EdgeIndex G→ ℚ):=
 ∀ s∈ G.vertices,readFlow G f (boundary s)=indicator s a - indicator s b
theorem balance_iff (G:ProductionGraph d) (a:Vertex d) (f:EdgeIndex G→ ℚ):
  Balanced G f↔ PathLaw G a a f:=by
 classical
 simp only [Balanced,PathLaw,readFlow,boundary,indicator,mul_sub,
  Finset.sum_sub_distrib,sub_self,sub_eq_zero,mul_ite,mul_one,mul_zero]
def counts (G:ProductionGraph d) (p:List (Arc d)) (i:EdgeIndex G):ℕ:=by
 classical exact p.count i.val
def ratCounts {ι:Type*} (k:ι→ ℕ) (i:ι):ℚ:=k i
def chip {ι:Type*} (j i:ι):ℕ:=by classical exact if i=j then 1 else 0
theorem counts_cons (c:EdgeIndex G) (p:List (Arc d)):
  counts G (c.val :: p)=chip c+ counts G p:=by
 classical
 funext i
 by_cases h:i=c
 ·subst i; simp [counts,chip,List.count_cons_self,add_comm]
 ·have hn:c.val≠ i.val:=fun he=>h (Subtype.ext he.symm)
  simp [counts,chip,List.count_cons_of_ne hn,h]
theorem counts_append (G:ProductionGraph d) (p q:List (Arc d)):
  counts G (p ++ q)=counts G p+ counts G q:=by
 classical
 funext i
 simp [counts,List.count_append]
theorem read_chip (c:EdgeIndex G) (k:EdgeIndex G→ ℕ) (w:Arc d→ ℚ):
  readFlow G (ratCounts (chip c+ k)) w=w c.val+ readFlow G (ratCounts k) w:=by
 classical
 have term (i:EdgeIndex G):ratCounts (chip c+ k) i* w i.val =
   (if i=c then w c.val else 0)+ ratCounts k i* w i.val:=by
  by_cases h:i=c <;> simp [h,ratCounts,chip,add_mul]
 simp [readFlow,term,Finset.sum_add_distrib]
theorem read_counts (hp:Walk G a p b) (w:Arc d→ ℚ):
    readFlow G (ratCounts (counts G p)) w=(p.map w).sum:=by
  induction hp with
  | nil=>simp [readFlow,ratCounts,counts]
  | @cons e p t he _ ih =>
    rw [counts_cons (⟨e,he⟩:EdgeIndex G),read_chip,ih]
    rfl
theorem walk_law (hp:Walk G a p b):PathLaw G a b (ratCounts (counts G p)):=by
 intro s _
 rw [read_counts hp]
 induction hp with
 | nil=>simp
 | cons _ _ ih=>simp only [List.map_cons,List.sum_cons,ih,boundary]; ring
theorem coord_sum (p:List (Arc d)) (i:Fin d):
  (p.map (coord i)).sum=(((p.map Arc.act).sum i:ℤ):ℚ):=by
 induction p with
 | nil=>simp
 | cons e p ih=>simp [coord,ih,List.sum_cons,Pi.add_apply]
theorem joinWalk (hp:Walk G a p b):Walk G b q t→ Walk G a (p ++ q) t:=by
 induction hp with
 | nil=>exact id
 | cons he _ ih=>exact fun h => .cons he (ih h)
theorem drain (g:ProductionTriple A) (n:ℕ):
    ∀ (k:EdgeIndex g.graph→ ℕ) (a b:Vertex d),a∈ g.graph.vertices →
      (∑ i,k i)≤ n→ PathLaw g.graph a b (ratCounts k) →
      ∃ (p:List (Arc d)) (r:EdgeIndex g.graph→ ℕ),
        Walk g.graph a p b∧ k=counts g.graph p+ r ∧
        PathLaw g.graph a a (ratCounts r) ∧
        ∀ i,0< r i→ i.val.src∉ a :: p.map Arc.dst:=by
  classical
  induction n using Nat.strongRecOn
  rename_i n ih
  intro k a b ha hn law
  by_cases out:∃ c:EdgeIndex g.graph,c.val.src=a∧0< k c
  · obtain ⟨c,hca,hc⟩:=out
    subst a
    obtain ⟨l,rfl⟩:∃ l:EdgeIndex g.graph→ ℕ,k=chip c+ l:=by
      refine ⟨fun i=>k i - chip c i,funext fun i=>?_⟩
      by_cases h:i=c <;> simp [chip,h] <;> omega
    have mass:(∑ i,(chip c+ l) i)=1+ ∑ i,l i:=by
      have h1 : ∑ i,chip c i=1:=by
        rw [Finset.sum_eq_single c (fun j _ hj=>by simp [chip,hj]) (by simp)]
        simp [chip]
      simp only [Pi.add_apply,Finset.sum_add_distrib,h1]
    have lt:(∑ i,l i)< n:=by omega
    obtain ⟨p,r,hp,splitL,balanced,skipP⟩:=
      ih _ lt l c.val.dst b (g.zz16.2 _ c.property).2.2 le_rfl (by
        intro s hs
        have h:=law s hs
        rw [read_chip] at h
        dsimp only [boundary] at h
        linarith)
    have bound:(∑ i,r i)≤ ∑ i,l i:=by
      rw [splitL]
      apply Finset.sum_le_sum
      intro i _
      change r i≤ counts g.graph p i+ r i
      omega
    obtain ⟨q,u,hq,splitR,hu,skipQ⟩:=
      ih _ lt r c.val.src c.val.src ha bound (by
        intro s hs
        simpa only [sub_self] using balanced s hs)
    refine ⟨q ++(c.val :: p),u,joinWalk hq (.cons c.property hp),?_,hu,?_⟩
    · rw [counts_append,counts_cons c,splitL,splitR]
      ac_rfl
    · intro i hi
      have hr:0< r i:=by
        rw [splitR]
        change 0< counts g.graph q i+ u i
        omega
      have h₁:=skipP i hr
      have h₂:=skipQ i hi
      simp only [List.map_append,List.map_cons,List.mem_cons,List.mem_append] at h₁ h₂ ⊢
      tauto
  · have dry (i:EdgeIndex g.graph) (h:i.val.src=a):k i=0:=by
      by_contra hn
      exact out ⟨i,h,Nat.pos_of_ne_zero hn⟩
    have nonpos:readFlow g.graph (ratCounts k) (boundary a)≤0:=by
      apply Finset.sum_nonpos
      intro i _
      by_cases h:i.val.src=a
      · simp [ratCounts,dry i h]
      · by_cases ht:i.val.dst=a <;> simp [boundary,indicator,ratCounts,h,ht]
    have hab:b=a:=by
      by_contra h
      rw [law a ha] at nonpos
      norm_num [indicator,h] at nonpos
    subst b
    refine ⟨[],k, .nil ha,by funext i; simp [counts],law,?_⟩
    intro i hi
    simpa using (show i.val.src≠ a from fun h=>(ne_of_gt hi) (dry i h))
theorem positiveCircuit (g:ProductionTriple A) (k:EdgeIndex g.graph→ ℕ)
  (hk:∀ i,0< k i) (law:PathLaw g.graph g.special g.special (ratCounts k)):
  ∃ p,Walk g.graph g.special p g.special∧ counts g.graph p=k:=by
 classical
 obtain ⟨p,r,hp,splitK,_,skip⟩:=
  drain g _ k _ _ g.zz16.1 le_rfl law
 let V:=g.special :: p.map Arc.dst
 have dry (i:EdgeIndex g.graph) (h:i.val.src∈ V):r i=0:=by
  by_contra hn
  exact skip i (Nat.pos_of_ne_zero hn) h
 have step (e:Arc d) (he:e∈ g.graph.edges) (hs:e.src∈ V):e.dst∈ V:=by
  let i:EdgeIndex g.graph:=⟨e,he⟩
  have eq:=congrFun splitK i
  change k i=counts g.graph p i+ r i at eq
  rw [dry i hs,add_zero] at eq
  have pos:0< counts g.graph p i:=eq ▸ hk i
  have hm:e∈ p:=List.count_pos_iff.mp pos
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,hm,rfl⟩)
 have along {x y:Vertex d} {q:List (Arc d)} (h:Walk g.graph x q y):
   x∈ V→ y∈ V:=by
  induction h with
  | nil=>exact id
  | cons he _ ih=>exact fun hs=>ih (step _ he hs)
 refine ⟨p,hp,funext fun i=>?_⟩
 obtain ⟨q,hq⟩:=g.graph_connected _ g.zz16.1 _ (g.zz16.2 _ i.2).1
 simpa only [Pi.add_apply,dry i (along hq List.mem_cons_self),add_zero] using
  (congrFun splitK i).symm
def Measured (g:ProductionTriple A) (n:ℕ) (p:List (Arc d)):=
 Walk g.graph g.special p g.special∧ ∀ i,(p.map (coord i)).sum =
  (n:ℚ)*((g.output i:ℚ) - (g.input i:ℚ))
theorem traceDelta (I:Finset (Fin d)) {x y:NVec d} {ms:List (Mark d)}
    (h:Trace A x ms y):
    natToInt y=natToInt x+((projectedArcs I x ms).map Arc.act).sum:=by
  induction h with
  | nil=>simp [projectedArcs]
  | cons _ hstep _ ih =>
    simpa only [projectedArcs,List.map_cons,List.sum_cons,← add_assoc,← hstep] using ih
theorem measureRun (g:ProductionTriple A) (r:Run A) (n:ℕ)
  (hs:r.src=g.capacity+ n• g.input) (ht:r.dst=g.capacity+ n• g.output):
  Measured g n (projectedArcs g.bounded r.src r.marks):=by
 refine ⟨g.run_cycle (r:=r) ⟨n,hs,ht⟩,fun i=>?_⟩
 let delta:=((projectedArcs g.bounded r.src r.marks).map Arc.act).sum
 have h:(r.dst i:ℤ)=(r.src i:ℤ)+ delta i:=congrFun (traceDelta _ r.valid) i
 rw [ht,hs] at h
 simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_mul] at h
 rw [coord_sum]
 exact_mod_cast (show delta i=(n:ℤ)*((g.output i:ℤ) - (g.input i:ℤ)) by
  rw [mul_sub]; linarith only [h])
theorem zza9 (g:ProductionTriple A) (n:ℕ)
  (h:CanReach A (g.capacity+ n• g.input) (g.capacity+ n• g.output)):
  ∃ p,Measured g n p:=by
 obtain ⟨_,ms,_,hm⟩:=(zz02 _ _).mp h
 exact ⟨_,measureRun g ⟨_,_,ms,hm⟩ n rfl rfl⟩
theorem cover (g:ProductionTriple A) (S:Finset (EdgeIndex g.graph)):
    ∃ n p,0< n∧ Measured g n p∧ ∀ e∈ S,e.val∈ p:=by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨p,hp⟩:=zza9 g 1 (by simpa using g.reachable)
    exact ⟨1,p,by decide,hp,by simp⟩
  | @insert e S _ ih =>
    obtain ⟨n,p,hn,hp,hall⟩:=ih
    have he:e.val∈ g.transitions:=g.zz7q.2.mem_toFinset.mp e.property
    obtain ⟨r,⟨k,hs,ht⟩,hit⟩:=he
    have hq:=measureRun g r k hs ht
    refine ⟨n+ k,p ++ _,by omega,⟨joinWalk hp.1 hq.1,fun i=>?_⟩,?_⟩
    · simp only [List.map_append,List.sum_append,hp.2,hq.2,Nat.cast_add,add_mul]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact List.mem_append.mpr (Or.inr hit)
      · exact List.mem_append.mpr (Or.inl (hall j h))
theorem clearCosts {ι:Type*} [Fintype ι] (q:ι→ ℚ) (cost:ι→ ℕ)
    (hn:∀ i,0≤ q i) (hz:∀ i,q i=0→ cost i=0):
    ∃ N:ℕ,0< N∧ ∃ k:ι→ ℕ,
      (∀ i,(N:ℚ)* q i=(cost i:ℚ)+(k i:ℚ)) ∧
      ∀ i,0< q i→0< k i:=by
  classical
  let factor i:=(cost i+1)*(q i).den
  let N:=Finset.univ.lcm factor
  have hN:N≠0:=Finset.lcm_ne_zero_iff.mpr fun i _ =>
    ne_of_gt (Nat.mul_pos (Nat.succ_pos _) (q i).den_pos)
  have localSplit (i:ι):∃ k:ℕ,(N:ℚ)* q i=(cost i:ℚ)+ k ∧
      (0< q i→0< k):=by
    by_cases hq:q i=0
    · exact ⟨0,by simp [hq,hz i hq],by simp [hq]⟩
    obtain ⟨t,ht⟩:factor i∣ N:=Finset.dvd_lcm (f:=factor) (Finset.mem_univ i)
    have htpos:0< t:=Nat.pos_of_ne_zero (fun h=>hN (by simpa [h] using ht))
    let a:=(q i).num.toNat
    have hZ:(a:ℤ)=(q i).num:=Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hn i))
    have hQ:(a:ℚ)=((q i).num:ℚ):=by exact_mod_cast hZ
    have ha:0< a:=by
      have h:(q i).num≠0:=fun h=>hq (Rat.num_eq_zero.mp h)
      omega
    let total:=(cost i+1)*(t* a)
    have eq:(N:ℚ)* q i=(total:ℚ):=calc
      _=((cost i+1:ℕ):ℚ)*((t:ℚ)*(((q i).den:ℚ)* q i)):=by
        rw [ht]; simp only [factor,Nat.cast_mul]; ring
      _=_:=by simp only [total,Nat.cast_mul,hQ,Rat.den_mul_eq_num]
    have bound:cost i+1≤ total:=Nat.le_mul_of_pos_right _ (Nat.mul_pos htpos ha)
    refine ⟨total - cost i,eq.trans ?_,fun _=>by omega⟩
    exact_mod_cast (show total=cost i+(total - cost i) by omega)
  choose k eq pos using localSplit
  exact ⟨N,Nat.pos_of_ne_zero hN,k,eq,pos⟩
theorem walkFacts (g:ProductionTriple A) (hp:Walk g.graph a p b):
    (∀ e∈ p.map Arc.act,e∈ A)∧ ∀ j:ℕ,∃ u,Walk g.graph a (p.take j) u:=by
  induction hp with
  | @nil s hs=>exact ⟨by simp,fun j=>⟨s,by simpa using (Walk.nil (G:=g.graph) hs)⟩⟩
  | @cons e p t he _ ih =>
    constructor
    · exact List.forall_mem_cons.mpr ⟨(g.zz16.2 e he).2.1,ih.1⟩
    · rintro (_ | j)
      · exact ⟨_,by simpa using (Walk.nil (G:=g.graph) (g.zz16.2 e he).1)⟩
      · obtain ⟨u,hu⟩:=ih.2 j
        exact ⟨u,by simpa using Walk.cons he hu⟩
theorem pump (g:ProductionTriple A) (stock a b:NVec d)
    (hz:∀ i,stock i=0↔ i∈ g.bounded) (hp:Walk g.graph g.special p g.special)
    (he:∀ i,(p.map (coord i)).sum=(b i:ℚ) - (a i:ℚ)):
    ∃ m:ℕ,0< m∧ CanReach A (g.capacity+ m•(stock+ a))
      (g.capacity+ m•(stock+ b)):=by
  classical
  let w:=p.map Arc.act
  let debt (t:Fin (p.length+1)× Fin d):=(-((w.take t.1.val).sum t.2)).toNat
  let m:=(Finset.univ.sup debt).succ
  let c:=g.capacity+ m• stock
  obtain ⟨labels,walks⟩:=walkFacts g hp
  have one:Executes A (c+ a) w (c+ b):=by
    apply (zz1m _ _ _).2
    refine ⟨labels,?_,?_⟩
    · funext i
      have h:=he i
      rw [coord_sum] at h
      have hi:w.sum i=(b i:ℤ) - (a i:ℤ):=by exact_mod_cast h
      change ((c i+ b i:ℕ):ℤ)=((c i+ a i:ℕ):ℤ)+ w.sum i
      simp only [Nat.cast_add]; omega
    · intro j hj i
      have hj':j≤ p.length:=by simpa [w] using hj
      change 0≤((g.capacity i+(m• stock) i+ a i:ℕ):ℤ)+(w.take j).sum i
      simp only [Nat.cast_add]
      by_cases hi:i∈ g.bounded
      · obtain ⟨u,hu⟩:=walks j
        obtain ⟨n,_,hn⟩:=g.zzah hu i hi
        have:(n:ℤ)=(g.capacity i:ℤ)+(w.take j).sum i:=by
          simpa only [w,List.map_take,zz0h] using hn
        omega
      · let t:Fin (p.length+1)× Fin d:=(⟨j,by omega⟩,i)
        have hd:debt t≤ m:=(Finset.le_sup (f:=debt) (Finset.mem_univ t)).trans
          (Nat.le_succ _)
        have pos:0< stock i:=Nat.pos_of_ne_zero (fun h=>hi ((hz i).mp h))
        have:(-((w.take j).sum i)).toNat≤(m• stock) i:=
          hd.trans (by simpa only [Pi.smul_apply,smul_eq_mul] using Nat.le_mul_of_pos_right m pos)
        omega
  refine ⟨m,Nat.zero_lt_succ _,(zz02 _ _).2
    ⟨(List.replicate m w).flatten,?_⟩⟩
  simpa only [c,smul_add,add_assoc] using (zz7i (c:=c) one m)
theorem flank {c x y:NVec d} (h:CanReach A (c+ x) (c+ y)) (z:NVec d) (m:ℕ):
  CanReach A (c+ m•(x+ z)) (c+ m•(y+ z)):=by
 obtain ⟨w,hw⟩:=(zz02 _ _).mp h
 have leg:Executes A (c+(x+ z)) w (c+(y+ z)):=by
  simpa only [add_assoc] using zz1f hw z
 exact (zz02 _ _).2 ⟨_,zz7i (c:=c) leg m⟩
end CirculationAux
open CirculationAux
theorem zz9o (g:ProductionTriple A):
  Fin.append (fun i=>(g.input i:ℚ)) (fun i=>(g.output i:ℚ)) ∈
   region (productionDescription g):=by
 classical
 obtain ⟨n,p,hn,hp,hall⟩:=cover g Finset.univ
 have hnq:0<(n:ℚ):=by exact_mod_cast hn
 let f:=fun e=>(n:ℚ)⁻¹* ratCounts (counts g.graph p) e
 have read (w:Arc d→ ℚ):readFlow g.graph f w=(n:ℚ)⁻¹*(p.map w).sum:=by
  rw [← read_counts hp.1 w]
  simp only [readFlow,f,Finset.mul_sum,mul_assoc]
 refine ⟨(fun i=>(g.input i:ℚ)),(fun i=>(g.output i:ℚ)),f,rfl,
  ?_,?_,?_,?_,?_⟩
 ·intro i; exact ⟨Nat.cast_nonneg _,by simp [productionDescription]⟩
 ·intro i; exact ⟨Nat.cast_nonneg _,by simp [productionDescription]⟩
 ·intro e
  have h:0< counts g.graph p e:=List.count_pos_iff.mpr (hall e (Finset.mem_univ _))
  exact mul_pos (inv_pos.mpr hnq) (show (0:ℚ)<(counts g.graph p e:ℚ) by exact_mod_cast h)
 ·apply (balance_iff g.graph g.special f).mpr
  intro s hs
  have h:=walk_law hp.1 s hs
  rw [read_counts hp.1] at h
  simp only [read,h,sub_self,mul_zero]
 ·intro i
  change _=readFlow g.graph f (coord i)
  rw [read,hp.2,← mul_assoc,inv_mul_cancel₀ (ne_of_gt hnq),one_mul]
theorem region_realized (g:ProductionTriple A) {z:Fin (d+ d)→ ℚ}
    (hz:z∈ region (productionDescription g)):
    ∃ (N:ℕ) (x y:NVec d),0< N ∧
      (∀ i,(N:ℚ)* z i=((Fin.append x y i:ℕ):ℚ)) ∧
      CanReach A (g.capacity+ x) (g.capacity+ y):=by
  classical
  rcases hz with ⟨u,v,f,rfl,hu,hv,hf,hb,he⟩
  obtain ⟨stock,⟨t,hin,hout⟩,hstock⟩:=g.zz4d
  obtain ⟨p,hp⟩:=zza9 g t (zz0i hin hout)
  let x:=t• g.input
  let y:=t• g.output
  let q:(Fin d ⊕ (Fin d ⊕ EdgeIndex g.graph))→ ℚ:=Sum.elim u (Sum.elim v f)
  let cost:=Sum.elim x (Sum.elim y (counts g.graph p))
  have zeroCost {w:Fin d→ ℚ} {s:NVec d} (i:Fin d)
      (h:0< w i↔0< s i) (hw:w i=0):(t• s) i=0:=by
    have hn:¬ 0< s i:=fun hs=>(ne_of_gt (h.mpr hs)) hw
    have hs:s i=0:=by omega
    simp [Pi.smul_apply,hs]
  obtain ⟨N,hN,l,splitL,pos⟩:=clearCosts q cost (by
    rintro (i | i | e)
    · exact (hu i).1
    · exact (hv i).1
    · exact (hf e).le) (by
    rintro (i | i | e) h
    · exact zeroCost (w:=u) i (by simpa [productionDescription] using (hu i).2) h
    · exact zeroCost (w:=v) i (by simpa [productionDescription] using (hv i).2) h
    · exact ((ne_of_gt (hf e)) h).elim)
  let a:NVec d:=fun i=>l (.inl i)
  let b:NVec d:=fun i=>l (.inr (.inl i))
  let k:EdgeIndex g.graph→ ℕ:=fun e=>l (.inr (.inr e))
  have left (i):(N:ℚ)* u i=(x i:ℚ)+(a i:ℚ):=splitL (.inl i)
  have right (i):(N:ℚ)* v i=(y i:ℚ)+(b i:ℚ):=splitL (.inr (.inl i))
  have split (w:Arc d→ ℚ):(N:ℚ)* readFlow g.graph f w =
      (p.map w).sum+ readFlow g.graph (ratCounts k) w:=by
    rw [← read_counts hp.1]
    unfold readFlow
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    have h:(N:ℚ)* f e=ratCounts (counts g.graph p) e+ ratCounts k e:=
      splitL (.inr (.inr e))
    rw [← mul_assoc,h,add_mul]
  obtain ⟨s,hs,hcount⟩:=positiveCircuit g k (fun e=>pos (.inr (.inr e)) (hf e)) (by
    intro j hj
    have old:=walk_law hp.1 j hj
    rw [read_counts hp.1] at old
    have law:=(balance_iff g.graph g.special f).mp hb j hj
    simpa only [law,old,sub_self,mul_zero,zero_add] using (split (boundary j)).symm)
  obtain ⟨m,hm,mid⟩:=pump g stock a b hstock hs (by
    intro i
    rw [← read_counts hs,hcount]
    have h:=split (coord i)
    change ∀ i,v i - u i=readFlow g.graph f (coord i) at he
    rw [← he,mul_sub,right,left,hp.2,mul_sub] at h
    simp only [x,y,Pi.smul_apply,smul_eq_mul,Nat.cast_mul] at h
    linarith only [h])
  refine ⟨m* N,m•(x+ a),m•(y+ b),Nat.mul_pos hm hN,?_,
    zz0i (flank hin a m) (zz0i mid (flank hout b m))⟩
  refine Fin.addCases (m:=d) (n:=d) ?_ ?_ <;> intro i
  · simp only [Fin.append_left,Pi.smul_apply,smul_eq_mul,Pi.add_apply,
      Nat.cast_mul,Nat.cast_add,mul_assoc,left]
  · simp only [Fin.append_right,Pi.smul_apply,smul_eq_mul,Pi.add_apply,
      Nat.cast_mul,Nat.cast_add,mul_assoc,right]
end BvasReach.M4.VAS
end
end
section
noncomputable section
namespace BvasReach.M4.VAS
variable {d:ℕ} {A:List (ZVec d)}
def liftedRegion {k:ℕ} (D:ProductionDescription d)
    (idx:EdgeIndex D.graph ≃ Fin k):Set (QVec (k+(d+ d))):=
  {w | FlowWitness D
    (fun i=>w (Fin.natAdd k (Fin.castAdd d i)))
    (fun j=>w (Fin.natAdd k (Fin.natAdd d j)))
    (fun e=>w (Fin.castAdd (d+ d) (idx e)))}
private def m46t1Pred {n:ℕ} (P:QVec n→ Prop):Prop:=
 ∃ p:ConeFormula n,∀ w,P w↔ p.Holds w
private def m46t1Row {n:ℕ} (f:QVec n→ ℚ):Prop:=
 ∃ a:QVec n,∀ w,dotQ a w=f w
open scoped BigOperators
private theorem m46t1_dot {n:ℕ} (a w:QVec n):
    dotQ a w = ∑ j,a j* w j:=by
  first
  | rfl
  | change (∑ j,w j* a j) = ∑ j,a j* w j
    simp only [mul_comm]
private theorem m46t1_and {n:ℕ} {P Q:QVec n→ Prop}
  (hP:m46t1Pred P) (hQ:m46t1Pred Q):
  m46t1Pred (fun w=>P w∧ Q w):=by
 obtain ⟨p,hp⟩:=hP
 obtain ⟨q,hq⟩:=hQ
 exact ⟨.conj p q,fun w=>and_congr (hp w) (hq w)⟩
private theorem m46t1_not {n:ℕ} {P:QVec n→ Prop}
  (hP:m46t1Pred P):m46t1Pred (fun w=>¬ P w):=by
 obtain ⟨p,hp⟩:=hP
 exact ⟨.neg p,fun w=>not_congr (hp w)⟩
private theorem m46t1_ball {ι:Type*} {n:ℕ} (s:Finset ι)
  (P:ι→ QVec n→ Prop) (hP:∀ i,m46t1Pred (P i)):
  m46t1Pred (fun w=>∀ i∈ s,P i w):=by
 classical
 induction s using Finset.induction_on with
 | empty =>
   refine ⟨.half (fun _=>0),?_⟩
   intro w
   simp [ConeFormula.Holds,m46t1_dot]
 | insert i t hi ih =>
   simpa only [Finset.forall_mem_insert] using (m46t1_and (hP i) ih)
private theorem m46t1_all {ι:Type*} [Fintype ι] {n:ℕ}
  (P:ι→ QVec n→ Prop) (hP:∀ i,m46t1Pred (P i)):
  m46t1Pred (fun w=>∀ i,P i w):=by
 classical
 simpa using (m46t1_ball (Finset.univ:Finset ι) P hP)
private theorem zz3p {n:ℕ} (i:Fin n) (c:ℚ):
  m46t1Row (fun w:QVec n=>w i* c):=by
 refine ⟨fun j=>if j=i then c else 0,?_⟩
 intro w
 simpa only [m46t1_dot,ite_mul,zero_mul,Fintype.sum_ite_eq'] using
  (mul_comm c (w i))
private theorem m46t1_coord {n:ℕ} (i:Fin n):
  m46t1Row (fun w:QVec n=>w i):=by
 simpa only [mul_one] using (zz3p i 1)
private theorem m46t1_sub {n:ℕ} {f g:QVec n→ ℚ}
  (hf:m46t1Row f) (hg:m46t1Row g):
  m46t1Row (fun w=>f w - g w):=by
 obtain ⟨a,ha⟩:=hf
 obtain ⟨b,hb⟩:=hg
 refine ⟨fun j=>a j - b j,?_⟩
 intro w
 show dotQ (fun j=>a j - b j) w=f w - g w
 rw [← ha w,← hb w]
 simp only [m46t1_dot,sub_mul,Finset.sum_sub_distrib]
private theorem m46t1_sum {ι:Type*} [Fintype ι] {n:ℕ}
    (f:ι→ QVec n→ ℚ) (hf:∀ i,m46t1Row (f i)):
    m46t1Row (fun w => ∑ i,f i w):=by
  classical
  have hex:∀ i,∃ a:QVec n,∀ w,dotQ a w=f i w:=hf
  choose a ha using hex
  refine ⟨fun j => ∑ i,a i j,?_⟩
  intro w
  calc
    dotQ (fun j => ∑ i,a i j) w = ∑ j, ∑ i,a i j* w j:=by
      simp only [m46t1_dot,Finset.sum_mul]
    _ = ∑ i, ∑ j,a i j* w j:=Finset.sum_comm
    _ = ∑ i,f i w:=by
      apply Finset.sum_congr rfl
      intro i _
      exact (m46t1_dot (a i) w).symm.trans (ha i w)
private theorem m46t1_eq {n:ℕ} {f g:QVec n→ ℚ}
  (hf:m46t1Row f) (hg:m46t1Row g):
  m46t1Pred (fun w=>f w=g w):=by
 obtain ⟨a,ha⟩:=m46t1_sub hf hg
 obtain ⟨b,hb⟩:=m46t1_sub hg hf
 refine ⟨.conj (.half a) (.half b),?_⟩
 intro w
 change f w=g w↔0≤ dotQ a w∧0≤ dotQ b w
 rw [ha w,hb w]
 constructor
 ·intro h
  simp [h]
 ·intro h
  exact le_antisymm (sub_nonneg.mp h.2) (sub_nonneg.mp h.1)
private theorem m46t1_nonneg {n:ℕ} (i:Fin n):
  m46t1Pred (fun w:QVec n=>0≤ w i):=by
 obtain ⟨a,ha⟩:=m46t1_coord i
 refine ⟨.half a,?_⟩
 intro w
 change 0≤ w i↔0≤ dotQ a w
 rw [ha w]
private theorem m46t1_pos {n:ℕ} (i:Fin n):
  m46t1Pred (fun w:QVec n=>0< w i):=by
 obtain ⟨a,ha⟩:=zz3p i (-1)
 refine ⟨.neg (.half a),?_⟩
 intro w
 change 0< w i↔¬ 0≤ dotQ a w
 rw [ha w]
 simp [not_le]
private theorem zz9j {n:ℕ} (I:Finset (Fin d))
  (p:Fin d→ Fin n):
  m46t1Pred (fun w:QVec n=>HasSupport I (fun i=>w (p i))):=by
 refine m46t1_all (fun (i:Fin d) (w:QVec n) =>
  0≤ w (p i)∧(0< w (p i)↔ i∈ I)) ?_
 intro i
 refine m46t1_and (m46t1_nonneg (p i)) ?_
 by_cases hi:i∈ I
 ·simpa only [hi,iff_true] using (m46t1_pos (p i))
 ·simpa only [hi,iff_false] using (m46t1_not (m46t1_pos (p i)))
private theorem m46t1_balance {n:ℕ} (G:ProductionGraph d)
  (p:EdgeIndex G→ Fin n):
  m46t1Pred (fun w:QVec n=>Balanced G (fun e=>w (p e))):=by
 classical
 unfold Balanced
 refine m46t1_ball G.vertices _ ?_
 intro s
 refine m46t1_eq ?_ ?_
 ·refine m46t1_sum (ι:=EdgeIndex G) _ ?_
  intro e
  by_cases h:e.val.src=s
  ·simpa only [if_pos h] using (m46t1_coord (p e))
  ·simpa only [if_neg h,mul_zero] using (zz3p (p e) 0)
 ·refine m46t1_sum (ι:=EdgeIndex G) _ ?_
  intro e
  by_cases h:e.val.dst=s
  ·simpa only [if_pos h] using (m46t1_coord (p e))
  ·simpa only [if_neg h,mul_zero] using (zz3p (p e) 0)
private theorem m46t1_effect {n:ℕ} (G:ProductionGraph d)
  (p:EdgeIndex G→ Fin n) (i:Fin d):
  m46t1Row (fun w:QVec n=>flowEffect G (fun e=>w (p e)) i):=by
 exact m46t1_sum
  (fun (e:EdgeIndex G) (w:QVec n)=>w (p e)*(e.val.act i:ℚ))
  (fun e=>zz3p (p e) (e.val.act i:ℚ))
theorem zz81 {k:ℕ} (D:ProductionDescription d)
  (idx:EdgeIndex D.graph ≃ Fin k):HasConeFormula (liftedRegion D idx):=by
 classical
 let u:Fin d→ Fin (k+(d+ d)):=fun i=>Fin.natAdd k (Fin.castAdd d i)
 let v:Fin d→ Fin (k+(d+ d)):=fun i=>Fin.natAdd k (Fin.natAdd d i)
 let p:EdgeIndex D.graph→ Fin (k+(d+ d)):=
  fun e=>Fin.castAdd (d+ d) (idx e)
 change m46t1Pred (fun w:QVec (k+(d+ d)) =>
  FlowWitness D (fun i=>w (u i)) (fun i=>w (v i)) (fun e=>w (p e)))
 unfold FlowWitness
 refine m46t1_and (zz9j D.inputSupport u) ?_
 refine m46t1_and (zz9j D.outputSupport v) ?_
 refine m46t1_and (m46t1_all
  (fun (e:EdgeIndex D.graph) (w:QVec (k+(d+ d)))=>0< w (p e))
  (fun e=>m46t1_pos (p e))) ?_
 refine m46t1_and (m46t1_balance D.graph p) ?_
 refine m46t1_all (ι:=Fin d) _ ?_
 intro i
 exact m46t1_eq (m46t1_sub (m46t1_coord (v i)) (m46t1_coord (u i)))
  (m46t1_effect D.graph p i)
theorem zz9p (D:ProductionDescription d):
    ∃ (k:ℕ) (idx:EdgeIndex D.graph ≃ Fin k),
      region D={z:QVec (d+ d) |
        ∃ t:QVec k,Fin.append t z∈ liftedRegion D idx}:=by
  classical
  let k:=Fintype.card (EdgeIndex D.graph)
  let idx:EdgeIndex D.graph ≃ Fin k:=Fintype.equivFin _
  refine ⟨k,idx,Set.ext ?_⟩
  intro z
  constructor
  · rintro ⟨u,v,f,rfl,hf⟩
    refine ⟨fun j=>f (idx.symm j),?_⟩
    simpa only [liftedRegion,Set.mem_setOf_eq,Fin.append_left,
      Fin.append_right,Equiv.symm_apply_apply] using hf
  · rintro ⟨t,ht⟩
    refine ⟨fun i=>z (Fin.castAdd d i),fun j=>z (Fin.natAdd d j),
      fun e=>t (idx e),?_,?_⟩
    ·
      exact (Fin.append_castAdd_natAdd (f:=z)).symm
    · simpa only [liftedRegion,Set.mem_setOf_eq,Fin.append_left,
        Fin.append_right] using ht
theorem region_formula (D:ProductionDescription d):HasConeFormula (region D):=by
 obtain ⟨k,idx,h⟩:=zz9p D
 rw [h]
 exact zz1c (zz81 D idx)
theorem region_smul_pos (D:ProductionDescription d) {z:QVec (d+ d)}
  (hz:z∈ region D) {t:ℚ} (ht:0< t):t• z∈ region D:=by
 classical
 rcases hz with ⟨u,v,f,rfl,hw⟩
 rcases hw with ⟨hu,hv,hf,hb,he⟩
 have scaleSupport {I:Finset (Fin d)} {w:QVec d} (h:HasSupport I w):
   HasSupport I (fun i=>t* w i):=by
  intro i
  exact ⟨mul_nonneg ht.le (h i).1,
   (mul_pos_iff_of_pos_left ht).trans (h i).2⟩
 refine ⟨fun i=>t* u i,fun i=>t* v i,fun e=>t* f e,?_,
  scaleSupport hu,scaleSupport hv,fun e=>mul_pos ht (hf e),?_,?_⟩
 ·funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
   simp only [Pi.smul_apply,smul_eq_mul,Fin.append_left,Fin.append_right]
 ·intro s hs
  simpa only [Finset.mul_sum,mul_ite,mul_zero] using
   congrArg (fun q:ℚ=>t* q) (hb s hs)
 ·intro i
  change t* v i - t* u i=flowEffect D.graph (fun e=>t* f e) i
  rw [← mul_sub,he i]
  simp only [flowEffect,Finset.mul_sum,mul_assoc]
theorem zz4p (A:List (ZVec d)) (c:NVec d):
  (coneOf (Transformer A c):Set (QVec (d+ d))) =
   {z | ∃ D∈ descriptions A c,z∈ region D}:=by
 apply Set.ext
 intro z
 change z∈ coneOf (Transformer A c) ↔
  ∃ D∈ descriptions A c,z∈ region D
 constructor
 ·intro hz
  obtain ⟨n,hn,p,hp,hscale⟩:=(zz03 (Transformer A c) z).mp hz
  change ∃ x y:NVec d,p=natToInt (Fin.append x y) ∧
   CanReach A (c+ x) (c+ y) at hp
  rcases hp with ⟨x,y,rfl,hxy⟩
  let g:ProductionTriple A:=⟨x,c,y,hxy⟩
  refine ⟨productionDescription g,⟨g,rfl,rfl⟩,?_⟩
  have hscaled:(n:ℚ)• z =
    Fin.append (fun i=>(x i:ℚ)) (fun i=>(y i:ℚ)):=by
   rw [hscale]
   funext i
   change (((Fin.append x y i:ℕ):ℤ):ℚ)=_
   refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
    simp only [Fin.append_left,Fin.append_right,Int.cast_natCast]
  have hm:(n:ℚ)• z∈ region (productionDescription g):=by
   rw [hscaled]
   exact zz9o g
  have hnq:0<(n:ℚ):=by exact_mod_cast hn
  have h:=region_smul_pos (productionDescription g) hm (inv_pos.mpr hnq)
  simpa only [smul_smul,inv_mul_cancel₀ hnq.ne',one_smul] using h
 ·rintro ⟨D,hD,hz⟩
  rcases hD with ⟨g,hc,rfl⟩
  obtain ⟨n,x,y,hn,he,hr⟩:=region_realized g hz
  refine (zz03 (Transformer A c) z).mpr
   ⟨n,hn,natToInt (Fin.append x y),?_,?_⟩
  ·exact ⟨x,y,rfl,by simpa only [hc] using hr⟩
  ·funext i
   change (n:ℚ)* z i=(((Fin.append x y i:ℕ):ℤ):ℚ)
   simpa only [Int.cast_natCast] using he i
theorem zz6q {ι:Type*} {n:ℕ} (F:Set ι)
  (hF:F.Finite) (U:ι→ Set (QVec n))
  (hU:∀ i∈ F,HasConeFormula (U i)):
  HasConeFormula {z | ∃ i∈ F,z∈ U i}:=by
 classical
 letI:Fintype ↥F:=hF.fintype
 have hall:=m46t1_all (fun (i : ↥F) (w:QVec n)=>w∉ U i.val)
  (fun i=>m46t1_not (P:=fun w:QVec n=>w∈ U i.val)
   (hU i.val i.property))
 obtain ⟨q,hq⟩:=m46t1_not hall
 refine ⟨q,?_⟩
 intro w
 refine Iff.trans ?_ (hq w)
 change (∃ i∈ F,w∈ U i)↔¬ ∀ i : ↥F,w∉ U i.val
 constructor
 ·rintro ⟨i,hi,hw⟩ hn
  exact hn ⟨i,hi⟩ hw
 ·intro hn
  apply Classical.byContradiction
  intro he
  exact hn (fun i hw=>he ⟨i.val,i.property,hw⟩)
theorem zz2y (A:List (ZVec d)) (c:NVec d):
  RatDefinableCone (coneOf (Transformer A c)):=by
 change HasConeFormula (coneOf (Transformer A c):Set (QVec (d+ d)))
 rw [zz4p]
 exact zz6q _ (zz3m A c) region
  (fun D _=>region_formula D)
theorem transformer_asymptoticallyDefinable (A:List (ZVec d)) (c:NVec d):
  AsymptoticallyDefinable (Transformer A c):=
 zz2y A c
private theorem zz3o {α:Type*} (w:Fin (d+ d)→ α):
  ∃ a b:Fin d→ α,w=Fin.append a b:=
 ⟨fun i=>w (Fin.castAdd d i),fun i=>w (Fin.natAdd d i),
  Fin.append_castAdd_natAdd.symm⟩
private theorem zz0r (s:ℚ) (x y:QVec d) (a b:ZVec d):
  (s• Fin.append x y=zToQ (Fin.append a b)) ↔
   s• x=zToQ a∧ s• y=zToQ b:=by
 constructor
 ·intro h
  constructor
  ·funext i
   simpa only [Pi.smul_apply,zToQ_apply,Fin.append_left] using
    congrFun h (Fin.castAdd d i)
  ·funext i
   simpa only [Pi.smul_apply,zToQ_apply,Fin.append_right] using
    congrFun h (Fin.natAdd d i)
 ·rintro ⟨hx,hy⟩
  funext i
  refine Fin.addCases (motive:=fun j =>
   (s• Fin.append x y) j=zToQ (Fin.append a b) j) ?_ ?_ i
  ·intro j
   simpa only [Pi.smul_apply,zToQ_apply,Fin.append_left] using congrFun hx j
  ·intro j
   simpa only [Pi.smul_apply,zToQ_apply,Fin.append_right] using congrFun hy j
private theorem zz8c {k n:ℕ} {u:QVec k} {a:ZVec k}
  (m:ℕ) (h:(n:ℚ)• u=zToQ a):
  ((n* m:ℕ):ℚ)• u=zToQ (m• a):=by
 rw [zToQ_nsmul,← h,smul_smul,Nat.cast_mul,mul_comm (n:ℚ) (m:ℚ)]
theorem coneOf_relComp (R S:AddSubmonoid (ZVec (d+ d))) (z:QVec (d+ d)):
    z∈ coneOf (relComp R S)↔ ∃ x y t:QVec d,z=Fin.append x t ∧
      Fin.append x y∈ coneOf R∧ Fin.append y t∈ coneOf S:=by
  constructor
  · intro hz
    obtain ⟨x,t,hxt⟩:=zz3o z
    obtain ⟨n,hn,p,hp,he⟩:=(zz03 _ _).mp hz
    change ∃ a b c:ZVec d,p=Fin.append a c ∧
      Fin.append a b∈ R∧ Fin.append b c∈ S at hp
    obtain ⟨a,b,c,hac,hab,hbc⟩:=hp
    rw [hxt,hac] at he
    obtain ⟨hx,ht⟩:=(zz0r _ _ _ _ _).mp he
    let y:QVec d:=(n:ℚ)⁻¹• zToQ b
    have hn0:(n:ℚ)≠0:=by exact_mod_cast (ne_of_gt hn)
    have hy:(n:ℚ)• y=zToQ b:=by
      simp [y,smul_smul,hn0]
    refine ⟨x,y,t,hxt,(zz03 _ _).mpr ?_,(zz03 _ _).mpr ?_⟩
    · exact ⟨n,hn,Fin.append a b,hab,(zz0r _ _ _ _ _).mpr ⟨hx,hy⟩⟩
    · exact ⟨n,hn,Fin.append b c,hbc,(zz0r _ _ _ _ _).mpr ⟨hy,ht⟩⟩
  · rintro ⟨x,y,t,rfl,hR,hS⟩
    obtain ⟨n,hn,p,hp,ep⟩:=(zz03 _ _).mp hR
    obtain ⟨m,hm,q,hq,eqn⟩:=(zz03 _ _).mp hS
    obtain ⟨a,b,hab⟩:=zz3o (m• p)
    obtain ⟨b',c,hbc⟩:=zz3o (n• q)
    have er:=zz8c m ep
    have es:=zz8c n eqn
    rw [hab] at er
    rw [Nat.mul_comm m n,hbc] at es
    obtain ⟨hx,hy⟩:=(zz0r _ _ _ _ _).mp er
    obtain ⟨hy',ht⟩:=(zz0r _ _ _ _ _).mp es
    have hmid:b=b':=zz5e (hy.symm.trans hy')
    have hcomp:Fin.append a c∈ relComp R S:=by
      refine ⟨a,b,c,rfl,?_,?_⟩
      · rw [← hab]
        exact R.nsmul_mem hp m
      · rw [hmid,← hbc]
        exact S.nsmul_mem hq n
    exact (zz03 _ _).mpr ⟨n* m,Nat.mul_pos hn hm,Fin.append a c,
      hcomp,(zz0r _ _ _ _ _).mpr ⟨hx,ht⟩⟩
private theorem m46tc3_dot_pair {j k:ℕ} (a x:QVec j) (b y:QVec k):
  dotQ (Fin.append a b) (Fin.append x y)=dotQ a x+ dotQ b y:=by
 have h:=Fin.sum_univ_add (fun i:Fin (j+ k) =>
  Fin.append a b i* Fin.append x y i)
 simp only [Fin.append_left,Fin.append_right] at h
 exact h
private theorem m46tc3_zero_dot (x:QVec d):dotQ 0 x=0:=by
 simp [dotQ]
private theorem zz4h (p:ConeFormula (d+ d)):
    ∃ l r:ConeFormula (d+(d+ d)),∀ x y t:QVec d,
      (p.Holds (Fin.append x y)↔ l.Holds (Fin.append y (Fin.append x t))) ∧
      (p.Holds (Fin.append y t)↔ r.Holds (Fin.append y (Fin.append x t))):=by
  induction p with
  | half v =>
    obtain ⟨a,b,rfl⟩:=zz3o v
    refine ⟨.half (Fin.append b (Fin.append a (0:QVec d))),
      .half (Fin.append a (Fin.append (0:QVec d) b)),?_⟩
    intro x y t
    constructor <;>
      simp only [ConeFormula.Holds,m46tc3_dot_pair,m46tc3_zero_dot,
        add_zero,zero_add,add_comm]
  | neg p ih =>
    obtain ⟨l,r,h⟩:=ih
    refine ⟨.neg l, .neg r,?_⟩
    intro x y t
    obtain ⟨hl,hr⟩:=h x y t
    exact ⟨not_congr hl,not_congr hr⟩
  | conj p q ihp ihq =>
    obtain ⟨lp,rp,hp⟩:=ihp
    obtain ⟨lq,rq,hq⟩:=ihq
    refine ⟨.conj lp lq, .conj rp rq,?_⟩
    intro x y t
    obtain ⟨hpl,hpr⟩:=hp x y t
    obtain ⟨hql,hqr⟩:=hq x y t
    exact ⟨and_congr hpl hql,and_congr hpr hqr⟩
theorem zz2z {R S:AddSubmonoid (ZVec (d+ d))}
  (hR:AsymptoticallyDefinable R) (hS:AsymptoticallyDefinable S):
  AsymptoticallyDefinable (relComp R S):=by
 change HasConeFormula (coneOf R:Set (QVec (d+ d))) at hR
 change HasConeFormula (coneOf S:Set (QVec (d+ d))) at hS
 change HasConeFormula (coneOf (relComp R S):Set (QVec (d+ d)))
 obtain ⟨p,hp⟩:=hR
 obtain ⟨q,hq⟩:=hS
 obtain ⟨pl,pr,hliftP⟩:=zz4h p
 obtain ⟨ql,qr,hliftQ⟩:=zz4h q
 let U:Set (QVec (d+(d+ d))):={w | (ConeFormula.conj pl qr).Holds w}
 have hU:HasConeFormula U:=⟨.conj pl qr,fun _=>Iff.rfl⟩
 have heval (x y t:QVec d):
   Fin.append y (Fin.append x t)∈ U ↔
    Fin.append x y∈ coneOf R∧ Fin.append y t∈ coneOf S:=by
  exact and_congr
   ((hliftP x y t).1.symm.trans (hp _).symm)
   ((hliftQ x y t).2.symm.trans (hq _).symm)
 obtain ⟨cert,hcert⟩:=zz1c (d:=d) (e:=d+ d) hU
 refine ⟨cert,?_⟩
 intro z
 refine (coneOf_relComp R S z).trans (Iff.trans ?_ (hcert z))
 constructor
 ·rintro ⟨x,y,t,rfl,hxy,hyt⟩
  exact ⟨y,(heval x y t).mpr ⟨hxy,hyt⟩⟩
 ·rintro ⟨y,hy⟩
  obtain ⟨x,t,hz⟩:=zz3o z
  rw [hz] at hy
  exact ⟨x,y,t,hz,(heval x y t).mp hy⟩
theorem zz2a (r:Run A):
    AsymptoticallyDefinable r.period:=by
  have hfold (l:List (Mark d)):∀ R:AddSubmonoid (ZVec (d+ d)),
      AsymptoticallyDefinable R →
      AsymptoticallyDefinable (l.foldl (fun T p=>relComp T (Transformer A p.2)) R):=by
    induction l with
    | nil =>
      intro R hR
      exact hR
    | cons p l ih =>
      intro R hR
      exact ih (relComp R (Transformer A p.2))
        (zz2z hR (transformer_asymptoticallyDefinable A p.2))
  exact hfold r.marks (Transformer A r.src) (transformer_asymptoticallyDefinable A r.src)
end BvasReach.M4.VAS
end
end
section
noncomputable section
namespace BvasReach.M4.VAS
open scoped Pointwise
variable {d:ℕ} {A:List (ZVec d)}
def maskRuns (A:List (ZVec d)) (b:NVec (d+ d))
    (P:AddSubmonoid (NVec (d+ d))):Set (Run A):=
  {r | PLe P b r.ends}
def MaskLE (P:AddSubmonoid (NVec (d+ d))) (r s:Run A):Prop:=
 RunLE r s∧ PLe P r.ends s.ends
theorem zz98 (A:List (ZVec d)) (b:NVec (d+ d))
    (P:AddSubmonoid (NVec (d+ d))) (hP:P.FG)
    (s:ℕ→ ↥(maskRuns A b P)):
    ∃ (k:ℕ) (g:Fin k→ NVec (d+ d)) (a:ℕ→ NVec k),
      (∀ i,g i∈ P) ∧
      ∀ j,(s j).val.ends=b+ linearCombination g (a j):=by
  obtain ⟨k,g,hg,hgen⟩:=zz13 P hP
  have liftAt (j:ℕ):
      ∃ u:NVec k,(s j).val.ends=b+ linearCombination g u:=by
    have hj:PLe P b (s j).val.ends:=(s j).property
    obtain ⟨p,hp,he⟩:=hj
    obtain ⟨u,hu⟩:=(hgen p).mp hp
    exact ⟨u,he.trans (congrArg (fun x=>b+ x) hu.symm)⟩
  exact ⟨k,g,fun j=>Classical.choose (liftAt j),hg,
    fun j=>Classical.choose_spec (liftAt j)⟩
theorem zz6l {k:ℕ} (b:NVec (d+ d))
    (P:AddSubmonoid (NVec (d+ d))) (g:Fin k→ NVec (d+ d))
    (hg:∀ i,g i∈ P) {r s:Run A} {u v:NVec k}
    (hr:r.ends=b+ linearCombination g u)
    (hs:s.ends=b+ linearCombination g v)
    (hrs:RunLE r s) (huv:u≤ v):MaskLE P r s:=by
  let w:NVec k:=fun i=>v i - u i
  have hw:u+ w=v:=by
    funext i
    change u i+(v i - u i)=v i
    have hi:u i≤ v i:=huv i
    omega
  refine ⟨hrs,linearCombination g w,zz0m P g hg w,?_⟩
  calc
    s.ends=b+ linearCombination g v:=hs
    _=b+ linearCombination g (u+ w):=by rw [hw]
    _=r.ends+ linearCombination g w:=by
      simp only [map_add,hr,add_assoc]
theorem maskRuns_wqo (A:List (ZVec d)) (b:NVec (d+ d))
  (P:AddSubmonoid (NVec (d+ d))) (hP:P.FG):
  WQOOn (maskRuns A b P) (MaskLE P):=by
 intro s
 obtain ⟨k,g,a,hg,ha⟩:=zz98 A b P hP s
 have hprod:WellQuasiOrdered (fun x y:NVec k× Run A =>
   x.1≤ y.1∧ RunLE x.2 y.2):=
  WellQuasiOrdered.prod (nvec_wqo k) (runLE_wqo A)
 obtain ⟨i,j,hij,hc,hrun⟩:=hprod (fun n=>(a n,(s n).val))
 exact ⟨i,j,hij,zz6l b P g hg (ha i) (ha j) hrun hc⟩
theorem maskRuns_basis (A:List (ZVec d)) (b:NVec (d+ d))
    (P:AddSubmonoid (NVec (d+ d))) (hP:P.FG):
    ∃ B:Finset (Run A),(B:Set (Run A))⊆ maskRuns A b P ∧
      ∀ s∈ maskRuns A b P,∃ r∈ B,MaskLE P r s:=
  zz4v (maskRuns_wqo A b P hP) (fun _ h=>h)
def maskedRelation (A:List (ZVec d)) (b:NVec (d+ d))
    (P:AddSubmonoid (NVec (d+ d))):Set (ZVec (d+ d)):=
  zImage (Run.ends '' maskRuns A b P)
def maskPeriod (r:Run A) (P:AddSubmonoid (NVec (d+ d))):
    AddSubmonoid (ZVec (d+ d)):=
  r.period ⊓ P.map natToInt
theorem zz5u (b:NVec (d+ d))
  (P:AddSubmonoid (NVec (d+ d))) (r:Run A) (hr:r∈ maskRuns A b P):
  ({natToInt r.ends}+(maskPeriod r P:Set (ZVec (d+ d)))) =
   zImage (Run.ends '' {s:Run A | s∈ maskRuns A b P∧ MaskLE P r s}):=by
 apply Set.ext
 intro z
 constructor
 ·intro hz
  obtain ⟨x,hx,q,hq,hxq⟩:=Set.mem_add.mp hz
  rw [Set.mem_singleton_iff.mp hx] at hxq
  change q∈ r.period∧ q∈ P.map natToInt at hq
  obtain ⟨s,hrs,he⟩:=(zz1g r q).1 hq.1
  obtain ⟨p,hp,hpq⟩:=hq.2
  have hn:s.ends=r.ends+ p:=by
   apply zz06
   calc
    natToInt s.ends=natToInt r.ends+ q:=he
    _=natToInt (r.ends+ p):=by rw [zz0g,hpq]
  have hle:PLe P r.ends s.ends:=⟨p,hp,hn⟩
  have hs:s∈ maskRuns A b P:=
   PLe.trans (show PLe P b r.ends from hr) hle
  exact ⟨s.ends,⟨s,⟨hs,hrs,hle⟩,rfl⟩,he.trans hxq⟩
 ·rintro ⟨y,⟨s,hs,rfl⟩,rfl⟩
  change s∈ maskRuns A b P∧ MaskLE P r s at hs
  obtain ⟨p,hp,he⟩:=hs.2.2
  have hz:natToInt s.ends=natToInt r.ends+ natToInt p:=by
   rw [he,zz0g]
  have hper:natToInt p∈ r.period:=
   (zz1g r _).2 ⟨s,hs.2.1,hz⟩
  refine Set.mem_add.mpr ⟨natToInt r.ends,rfl,natToInt p,?_,hz.symm⟩
  exact ⟨hper,p,hp,rfl⟩
theorem zz7z (b:NVec (d+ d))
  (P:AddSubmonoid (NVec (d+ d))) (B:Finset (Run A))
  (hB:(B:Set (Run A))⊆ maskRuns A b P)
  (hc:∀ s∈ maskRuns A b P,∃ r∈ B,MaskLE P r s):
  maskedRelation A b P = ⋃ r : ↥B,
   ({natToInt r.val.ends}+(maskPeriod r.val P:Set (ZVec (d+ d)))):=by
 apply Set.ext
 intro z
 constructor
 ·rintro ⟨y,⟨s,hs,rfl⟩,rfl⟩
  obtain ⟨r,hr,hrs⟩:=hc s hs
  refine Set.mem_iUnion.mpr ⟨⟨r,hr⟩,?_⟩
  change natToInt s.ends∈ {natToInt r.ends}+(maskPeriod r P:Set (ZVec (d+ d)))
  rw [zz5u b P r (hB hr)]
  exact ⟨s.ends,⟨s,⟨hs,hrs⟩,rfl⟩,rfl⟩
 ·intro hz
  obtain ⟨r,hr⟩:=Set.mem_iUnion.mp hz
  rw [zz5u b P r.val (hB r.property)] at hr
  obtain ⟨y,⟨s,hs,rfl⟩,rfl⟩:=hr
  change s∈ maskRuns A b P∧ MaskLE P r.val s at hs
  exact ⟨s.ends,⟨s,hs.1,rfl⟩,rfl⟩
theorem zz77 {n:ℕ} (P:AddSubmonoid (NVec n))
  (hP:P.FG):AsymptoticallyDefinable (P.map natToInt):=by
 classical
 obtain ⟨k,g,hg,hmem⟩:=zz13 P hP
 let D:=Transformer ([]:List (ZVec k)) (0:NVec k)
 let leftZ:ZVec (k+ k) →+ ZVec k:=
  {toFun:=fun z i=>z (Fin.castAdd k i)
   map_zero':=rfl
   map_add':=fun _ _=>rfl }
 let f:=(generatorMap (fun i=>natToInt (g i))).comp leftZ
 have hf (u v:NVec k):
   f (natToInt (Fin.append u v))=natToInt (linearCombination g u):=by
  change generatorMap (fun i=>natToInt (g i))
   (fun i=>natToInt (Fin.append u v) (Fin.castAdd k i)) =
    natToInt (linearCombination g u)
  simp only [zz9c,zz60,zz0h,
   Fin.append_left,map_sum,map_nsmul,Nat.cast_smul_eq_nsmul ℤ]
 have hmap:D.map f=P.map natToInt:=by
  ext z
  constructor
  ·rintro ⟨w,hw,rfl⟩
   change w∈ offsetPairs ([]:List (ZVec k)) (0:NVec k) at hw
   obtain ⟨u,v,rfl,_⟩:=hw
   exact ⟨linearCombination g u,zz0m P g hg u,(hf u v).symm⟩
  ·rintro ⟨p,hp,rfl⟩
   obtain ⟨u,hu⟩:=(hmem p).1 hp
   refine ⟨natToInt (Fin.append u u),?_,by rw [hf u u,hu]⟩
   exact ⟨u,u,rfl,Relation.ReflTransGen.refl⟩
 rw [← hmap]
 exact zz0q
  (transformer_asymptoticallyDefinable ([]:List (ZVec k)) (0:NVec k)) f
theorem zz80 (r:Run A) (P:AddSubmonoid (NVec (d+ d)))
  (hP:P.FG):AsymptoticallyDefinable (maskPeriod r P):=
 zz1k (zz2a r)
  (zz77 P hP)
theorem zz5v {ι:Type*} [Fintype ι] {n:ℕ}
  (a:ι→ ZVec n) (P:ι→ AddSubmonoid (ZVec n))
  (hP:∀ i,AsymptoticallyDefinable (P i)):
  AlmostSemilinear (⋃ i,({a i}+(P i:Set (ZVec n)))):=by
 classical
 let e:ι ≃ Fin (Fintype.card ι):=Fintype.equivFin ι
 refine ⟨Fintype.card ι,fun j=>a (e.symm j),fun j=>P (e.symm j),
  fun j=>hP (e.symm j),?_⟩
 apply Set.ext
 intro z
 constructor
 ·intro hz
  obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hz
  refine Set.mem_iUnion.mpr ⟨e i,?_⟩
  simpa only [e.symm_apply_apply] using hi
 ·intro hz
  obtain ⟨j,hj⟩:=Set.mem_iUnion.mp hz
  exact Set.mem_iUnion.mpr ⟨e.symm j,hj⟩
theorem zz31 (A:List (ZVec d)) (b:NVec (d+ d))
  (P:AddSubmonoid (NVec (d+ d))) (hP:P.FG):
  AlmostSemilinear (maskedRelation A b P):=by
 obtain ⟨B,hB,hc⟩:=maskRuns_basis A b P hP
 rw [zz7z b P B hB hc]
 exact zz5v _ _ (fun r=>zz80 r.val P hP)
def outputInclusion (d:ℕ):NVec d →+ NVec (d+ d) where
 toFun v:=Fin.append (0:NVec d) v
 map_zero':=by
  funext j
  refine Fin.addCases ?_ ?_ j <;> intro i <;>
   simp only [Fin.append_left,Fin.append_right,Pi.zero_apply]
 map_add':=by
  intro x y
  funext j
  refine Fin.addCases ?_ ?_ j <;> intro i <;>
   simp only [Pi.add_apply,Fin.append_left,Fin.append_right,
    Pi.zero_apply,add_zero]
def outputProjection (d:ℕ):ZVec (d+ d) →+ ZVec d where
 toFun z j:=z (Fin.natAdd d j)
 map_zero':=rfl
 map_add':=fun _ _=>rfl
def postComponent (A:List (ZVec d)) (x b:NVec d)
    (P:AddSubmonoid (NVec d)):Set (ZVec d):=
  zImage {y | CanReach A x y∧ PLe P b y}
theorem outputMask_fg (P:AddSubmonoid (NVec d)) (hP:P.FG):
  (P.map (outputInclusion d)).FG:=by
 exact AddSubmonoid.FG.map hP (outputInclusion d)
private theorem zz4i (x b p:NVec d):
  Fin.append x b+ outputInclusion d p=Fin.append x (b+ p):=by
 change Fin.append x b+ Fin.append (0:NVec d) p=Fin.append x (b+ p)
 funext j
 refine Fin.addCases ?_ ?_ j <;> intro i <;>
  simp only [Pi.add_apply,Fin.append_left,Fin.append_right,Pi.zero_apply,add_zero]
private theorem zz3e (x b:NVec d)
    (P:AddSubmonoid (NVec d)) (r:Run A):
    r∈ maskRuns A (Fin.append x b) (P.map (outputInclusion d)) ↔
      r.src=x∧ PLe P b r.dst:=by
  constructor
  · rintro ⟨q,hq,he⟩
    obtain ⟨p,hp,rfl⟩:=AddSubmonoid.mem_map.mp hq
    rw [zz4i] at he
    constructor
    · funext i
      simpa only [Run.ends,Fin.append_left] using congrFun he (Fin.castAdd d i)
    · refine ⟨p,hp,?_⟩
      funext i
      simpa only [Run.ends,Fin.append_right] using congrFun he (Fin.natAdd d i)
  · rintro ⟨hs,p,hp,hd⟩
    refine ⟨outputInclusion d p,AddSubmonoid.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
    rw [Run.ends,hs,hd,zz4i]
private theorem zz52 (r:Run A):
  outputProjection d (natToInt r.ends)=natToInt r.dst:=by
 funext i
 change ((Fin.append r.src r.dst (Fin.natAdd d i):ℕ):ℤ)=((r.dst i:ℕ):ℤ)
 rw [Fin.append_right]
theorem zz6j (A:List (ZVec d)) (x b:NVec d)
  (P:AddSubmonoid (NVec d)):
  postComponent A x b P=outputProjection d ''
   maskedRelation A (Fin.append x b) (P.map (outputInclusion d)):=by
 apply Set.ext
 intro z
 constructor
 ·rintro ⟨y,hy,rfl⟩
  change CanReach A x y∧ PLe P b y at hy
  obtain ⟨w,marks,_,ht⟩:=(zz02 (A:=A) x y).mp hy.1
  let r:Run A:=⟨x,y,marks,ht⟩
  have hr:r∈ maskRuns A (Fin.append x b) (P.map (outputInclusion d)):=
   (zz3e x b P r).mpr ⟨rfl,hy.2⟩
  refine ⟨natToInt r.ends,?_,zz52 r⟩
  exact ⟨r.ends,⟨r,hr,rfl⟩,rfl⟩
 ·rintro ⟨u,hu,rfl⟩
  rcases hu with ⟨v,hv,rfl⟩
  rcases hv with ⟨r,hr,rfl⟩
  obtain ⟨hs,hd⟩:=(zz3e x b P r).mp hr
  have hc:CanReach A r.src r.dst:=
   (zz02 (A:=A) r.src r.dst).mpr
    ⟨r.word,r.marks,rfl,r.valid⟩
  rw [hs] at hc
  exact ⟨r.dst,⟨hc,hd⟩,(zz52 r).symm⟩
theorem zz37 (A:List (ZVec d)) (x b:NVec d)
  (P:AddSubmonoid (NVec d)) (hP:P.FG):
  AlmostSemilinear (postComponent A x b P):=by
 rw [zz6j]
 exact (zz31 A _ _ (outputMask_fg P hP)).zz2m
  (outputProjection d)
theorem mask_components (T:Set (NVec d)) (hT:IsSemilinearSet T):
    ∃ (k:ℕ) (b:Fin k→ NVec d) (P:Fin k→ AddSubmonoid (NVec d)),
      (∀ j,(P j).FG)∧ ∀ y,y∈ T↔ ∃ j,PLe (P j) (b j) y:=by
  classical
  obtain ⟨C,hC,hTC⟩:=isSemilinearSet_iff.mp hT
  let e:Fin (Fintype.card ↥C) ≃ ↥C:=(Fintype.equivFin ↥C).symm
  have pieces (i:Fin (Fintype.card ↥C)):
      ∃ (a:NVec d) (D:AddSubmonoid (NVec d)),
        D.FG∧ ∀ y,y∈(e i).val↔ PLe D a y:=by
    obtain ⟨a,D,hD,hs⟩:=
      isLinearSet_iff_exists_fg_eq_vadd.mp (hC (e i).val (e i).property)
    refine ⟨a,D,hD,?_⟩
    intro y
    rw [hs,Set.mem_vadd_set]
    constructor <;> rintro ⟨p,hp,he⟩ <;> exact ⟨p,hp,he.symm⟩
  choose b P hP hb using pieces
  refine ⟨Fintype.card ↥C,b,P,hP,?_⟩
  intro y
  rw [hTC]
  constructor
  · intro hy
    obtain ⟨s,hs,hys⟩:=Set.mem_sUnion.mp hy
    let t : ↥C:=⟨s,hs⟩
    obtain ⟨i,hi⟩:=e.surjective t
    refine ⟨i,(hb i y).mp ?_⟩
    rw [hi]
    exact hys
  · rintro ⟨i,hi⟩
    exact Set.mem_sUnion.mpr ⟨(e i).val,(e i).property,(hb i y).mpr hi⟩
theorem zz19 {ι:Type*} [Fintype ι] {n:ℕ}
  (S:ι→ Set (ZVec n)) (hS:∀ i,AlmostSemilinear (S i)):
  AlmostSemilinear (⋃ i,S i):=by
 classical
 unfold AlmostSemilinear at hS
 choose k a P hP he using hS
 have hu:(⋃ i,S i) = ⋃ t:(Σ i:ι,Fin (k i)),
   ({a t.1 t.2}+(P t.1 t.2:Set (ZVec n))):=by
  apply Set.ext
  intro z
  constructor
  ·intro hz
   obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hz
   rw [he i] at hi
   obtain ⟨j,hj⟩:=Set.mem_iUnion.mp hi
   exact Set.mem_iUnion.mpr ⟨⟨i,j⟩,hj⟩
  ·intro hz
   obtain ⟨⟨i,j⟩,hj⟩:=Set.mem_iUnion.mp hz
   refine Set.mem_iUnion.mpr ⟨i,?_⟩
   rw [he i]
   exact Set.mem_iUnion.mpr ⟨j,hj⟩
 rw [hu]
 exact zz5v (ι:=Σ i:ι,Fin (k i))
  (fun t=>a t.1 t.2) (fun t=>P t.1 t.2) (fun t=>hP t.1 t.2)
theorem zz6p (V:VAS d) (T:Set (NVec d)) {k:ℕ}
  (b:Fin k→ NVec d) (P:Fin k→ AddSubmonoid (NVec d))
  (hT:∀ y,y∈ T↔ ∃ j,PLe (P j) (b j) y):
  zImage (V.ReachSet∩ T) = ⋃ i:Fin V.init.length, ⋃ j:Fin k,
   postComponent V.actions (V.init.get i) (b j) (P j):=by
 apply Set.ext
 intro z
 constructor
 ·rintro ⟨y,⟨hr,ht⟩,rfl⟩
  rcases hr with ⟨x,hx,hxy⟩
  obtain ⟨i,rfl⟩:=List.get_of_mem hx
  obtain ⟨j,hj⟩:=(hT y).mp ht
  refine Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,?_⟩⟩
  exact ⟨y,⟨hxy,hj⟩,rfl⟩
 ·intro hz
  obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hz
  obtain ⟨j,hj⟩:=Set.mem_iUnion.mp hi
  rcases hj with ⟨y,hy,rfl⟩
  change CanReach V.actions (V.init.get i) y∧ PLe (P j) (b j) y at hy
  exact ⟨y,⟨⟨V.init.get i,List.get_mem V.init i,hy.1⟩,
   (hT y).mpr ⟨j,hy.2⟩⟩,rfl⟩
end BvasReach.M4.VAS
end
end
section
namespace BvasReach.M4
variable {d:ℕ}
theorem zz2n (V:VAS d) (T:Set (NVec d))
  (hT:IsSemilinearSet T):
  AlmostSemilinear (zImage (V.ReachSet∩ T)):=by
 obtain ⟨k,b,P,hP,hmask⟩:=VAS.mask_components T hT
 rw [VAS.zz6p V T b P hmask]
 apply VAS.zz19
 intro i
 apply VAS.zz19
 intro j
 exact VAS.zz37 V.actions (V.init.get i)
  (b j) (P j) (hP j)
theorem vasGeometry:VASGeometry:=
 fun _ V T hT=>zz2n V T hT
end BvasReach.M4
end
section
namespace BvasReach.M4
open BranchingVAS
variable {d:ℕ} {b:Bvas d}
private def absorbOne (rules:List (ZVec d)) (xs:List (NVec d)):
  List (ZVec d):=
 rules.flatMap fun r=>xs.map fun x=>r+ BvasReach.toZ x
noncomputable def extendByReachable (b:Bvas d) (F:Finset (NVec d)):
  Bvas d:=
 let xs:=F.toList
 let one:=absorbOne b.binaryRules xs
 Bvas.mk (b.1 ++ absorbOne b.unaryRules xs ++ absorbOne one xs)
  (b.unaryRules ++ one) b.binaryRules
private theorem zz2v
    (rules:List (ZVec d)) (F:Finset (NVec d)) (a:ZVec d):
    a∈ absorbOne rules F.toList ↔
      ∃ r∈ rules,∃ x∈ F,a=r+ BvasReach.toZ x:=by
  simp only [absorbOne,List.mem_flatMap,List.mem_map,Finset.mem_toList]
  constructor
  · rintro ⟨r,hr,x,hx,h⟩
    exact ⟨r,hr,x,hx,h.symm⟩
  · rintro ⟨r,hr,x,hx,h⟩
    exact ⟨r,hr,x,hx,h.symm⟩
theorem zz0x (F:Finset (NVec d)) (w:NVec d):
    w∈ Initial (extendByReachable b F) ↔
      w∈ Initial b ∨
      (∃ r∈ b.unaryRules,∃ x∈ F,
        BvasReach.toZ w=BvasReach.toZ x+ r) ∨
      (∃ r∈ b.binaryRules,∃ x∈ F,∃ y∈ F,
        BvasReach.toZ w=BvasReach.toZ x+ BvasReach.toZ y+ r):=by
  change BvasReach.toZ w ∈
    (b.1 ++ absorbOne b.unaryRules F.toList ++
      absorbOne (absorbOne b.binaryRules F.toList) F.toList)↔ _
  simp only [List.mem_append,or_assoc,zz2v]
  refine or_congr Iff.rfl (or_congr ?_ ?_)
  · constructor
    · rintro ⟨r,hr,x,hx,hw⟩
      exact ⟨r,hr,x,hx,hw.trans (add_comm _ _)⟩
    · rintro ⟨r,hr,x,hx,hw⟩
      exact ⟨r,hr,x,hx,hw.trans (add_comm _ _)⟩
  · constructor
    · rintro ⟨s,⟨r,hr,x,hx,hs⟩,y,hy,hw⟩
      refine ⟨r,hr,x,hx,y,hy,hw.trans ?_⟩
      rw [hs]
      ac_rfl
    · rintro ⟨r,hr,x,hx,y,hy,hw⟩
      refine ⟨r+ BvasReach.toZ x,⟨r,hr,x,hx,rfl⟩,
        y,hy,hw.trans ?_⟩
      ac_rfl
theorem zz1b (F:Finset (NVec d)) (a:ZVec d):
    a∈(extendByReachable b F).unaryRules ↔
      a∈ b.unaryRules ∨
      ∃ r∈ b.binaryRules,∃ x∈ F,a=r+ BvasReach.toZ x:=by
  change a∈(b.unaryRules ++ absorbOne b.binaryRules F.toList)↔ _
  rw [List.mem_append,zz2v]
private theorem zz0y {c:Bvas d}
  (h:BvasReach.IsInductive b (ReachSet c)) (ρ:IRun b):
  ∃ σ:IRun c,σ.tgt=ρ.tgt:=by
 have hρ:ρ.tgt∈ ReachSet b:=
  (mem_reachSet_iff_irun (b:=b) (x:=ρ.tgt)).mpr ⟨ρ,rfl⟩
 exact (mem_reachSet_iff_irun (b:=c) (x:=ρ.tgt)).mp
  (zz43 h hρ)
theorem lift_irun_extend (F:Finset (NVec d)) (α:IRun b):
  ∃ η:IRun (extendByReachable b F),η.tgt=α.tgt:=by
 refine zz0y (c:=extendByReachable b F) ?_ α
 have hclosed:=zz4x (extendByReachable b F)
 refine ⟨?_,?_,?_⟩
 ·intro a ha w hw
  have hi:w∈ Initial b:=by
   change BvasReach.toZ w∈ b.1
   rwa [hw]
  exact zz04
   ((zz0x (b:=b) F w).mpr (Or.inl hi))
 ·intro v hv r hr w hw
  exact hclosed.2.1 v hv r
   ((zz1b (b:=b) F r).mpr (Or.inl hr)) w hw
 ·exact hclosed.2.2
theorem zz7s (F:Finset (NVec d))
  (hF:(↑F:Set (NVec d))⊆ ReachSet b)
  (η:IRun (extendByReachable b F)):
  ∃ α:IRun b,α.tgt=η.tgt:=by
 refine zz0y (c:=b) ?_ η
 have hclosed:=zz4x b
 refine ⟨?_,?_,?_⟩
 ·intro a ha w hw
  have hi:w∈ Initial (extendByReachable b F):=by
   change BvasReach.toZ w∈(extendByReachable b F).1
   rwa [hw]
  rcases (zz0x (b:=b) F w).mp hi with
   hbase | ⟨r,hr,x,hx,hcut⟩ | ⟨r,hr,x,hx,y,hy,hcut⟩
  ·exact zz04 hbase
  ·exact hclosed.2.1 x (hF hx) r hr w hcut
  ·exact hclosed.2.2 x (hF hx) y (hF hy) r hr w hcut
 ·intro v hv a ha w hw
  rcases (zz1b (b:=b) F a).mp ha with
   horig | ⟨r,hr,x,hx,he⟩
  ·exact hclosed.2.1 v hv a horig w hw
  ·refine hclosed.2.2 v hv x (hF hx) r hr w (hw.trans ?_)
   rw [he]
   ac_rfl
 ·exact hclosed.2.2
theorem reach_extend_eq {F:Finset (NVec d)}
  (hF:(↑F:Set (NVec d))⊆ ReachSet b):
  ReachSet (extendByReachable b F)=ReachSet b:=by
 ext x
 rw [mem_reachSet_iff_irun,mem_reachSet_iff_irun]
 constructor
 ·rintro ⟨η,rfl⟩
  exact zz7s F hF η
 ·rintro ⟨α,rfl⟩
  exact lift_irun_extend F α
def IsRunBasis (S:Finset (IRun b)):Prop:=
 ∀ α:IRun b,∃ σ∈ S,IRunEmb σ α
theorem exists_run_basis (b:Bvas d):
  ∃ S:Finset (IRun b),IsRunBasis S:=by
 classical
 by_contra hnone
 have uncovered (S:Finset (IRun b)):
   ∃ α:IRun b,∀ σ∈ S,¬ IRunEmb σ α:=by
  by_contra h
  apply hnone
  refine ⟨S,?_⟩
  intro α
  by_contra hα
  exact h ⟨α,fun σ hσ hemb=>hα ⟨σ,hσ,hemb⟩⟩
 choose pick hpick using uncovered
 let seen:ℕ→ Finset (IRun b):=
  Nat.rec (motive:=fun _=>Finset (IRun b)) ∅
   (fun _ S=>insert (pick S) S)
 have mem_seen (i j:ℕ):i< j→ pick (seen i)∈ seen j:=by
  induction j with
  | zero =>
    intro hij
    omega
  | succ j ih =>
    intro hij
    change pick (seen i)∈ insert (pick (seen j)) (seen j)
    by_cases h:i=j
    ·subst i
     exact Finset.mem_insert_self _ _
    ·exact Finset.mem_insert.mpr (Or.inr (ih (by omega)))
 obtain ⟨i,j,hij,hemb⟩:=
  irunEmb_wqo (b:=b) (fun n=>pick (seen n))
 exact hpick (seen j) (pick (seen i)) (mem_seen i j hij) hemb
noncomputable def basisTargets (S:Finset (IRun b)):Finset (NVec d):=by
 classical
 exact S.image fun σ=>σ.tgt
theorem zz6v (S:Finset (IRun b)):
  (↑(basisTargets S):Set (NVec d))⊆ ReachSet b:=by
 classical
 intro x hx
 change x∈ S.image (fun σ:IRun b=>σ.tgt) at hx
 obtain ⟨σ,_,hσ⟩:=Finset.mem_image.mp hx
 exact mem_reachSet_iff_irun.mpr ⟨σ,hσ⟩
end BvasReach.M4
end
section
namespace BvasReach.M4
open BranchingVAS
variable {d:ℕ} {b:Bvas d}
def Derivation.branchDepth:
    {x:NVec d}→ Derivation b x→ ℕ
  | _, .leaf _=>0
  | _, .unary _ _ p _=>p.branchDepth
  | _, .binary _ _ p q _=>(max p.branchDepth q.branchDepth).succ
def IRun.branchDepth (α:IRun b):ℕ:=
 α.val.2.branchDepth
def DepthReach (b:Bvas d) (k:ℕ):Set (NVec d):=
 {x | ∃ α:IRun b,α.tgt=x∧ α.branchDepth≤ k}
theorem zz4r (b:Bvas d) (k:ℕ):
  DepthReach b k⊆ ReachSet b:=
 fun _ ⟨α,ht,_⟩=>mem_reachSet_iff_irun.mpr ⟨α,ht⟩
namespace DepthReduction
def SameTargetSize (α β:IRun b):Prop:=
 α.tgt=β.tgt∧ α.size=β.size
def childrenOf:
    {x:NVec d}→(p:Derivation b x) →
      LeavesIn (Initial b) p.src→ List (IRun b)
  | _, .leaf _,_=>[]
  | _, .unary _ _ p _,h=>[⟨⟨_,p⟩,h⟩]
  | _, .binary _ _ p q _,h =>
      let hs:=(zz00 (Initial b) p.src q.src).mp h
      [⟨⟨_,p⟩,hs.1⟩,⟨⟨_,q⟩,hs.2⟩]
def children (α:IRun b):List (IRun b):=
 childrenOf α.val.2 α.property
abbrev Slot (α:IRun b):=Fin (children α).length
def child (α:IRun b) (i:Slot α):IRun b:=
 (children α).get i
noncomputable def outsideCount (F:Finset (NVec d)) (α:IRun b):ℕ:=by
 classical
 exact ((children α).filter fun β=>decide (β.tgt∉ F)).length
def MinimalOutside (F:Finset (NVec d)) (α:IRun b):Prop:=
 ∀ β:IRun b,SameTargetSize α β→ outsideCount F α≤ outsideCount F β
noncomputable def support (S:Finset (IRun b)) (α:IRun b):
    Finset (IRun b):=by
  classical
  exact S.filter fun σ =>
    ∃ β τ:IRun b,
      SameTargetSize α β∧ Subrun τ.val β.val∧ IRunEmb σ τ
def HasRepresentative (S:Finset (IRun b)) (α:IRun b):Prop:=
  ∃ η:IRun (extendByReachable b (basisTargets S)),
    η.tgt=α.tgt∧ η.branchDepth<(support S α).card
theorem support_congr (S:Finset (IRun b)) {α β:IRun b}
  (h:SameTargetSize α β):support S α=support S β:=by
 classical
 obtain ⟨ht,hs⟩:=h
 apply Finset.ext
 intro σ
 simp only [support,Finset.mem_filter]
 simp only [SameTargetSize,ht,hs]
theorem zzai {S:Finset (IRun b)} (hS:IsRunBasis S)
  (α:IRun b):(support S α).Nonempty:=by
 classical
 obtain ⟨σ,hσ,hemb⟩:=hS α
 refine ⟨σ,?_⟩
 simp only [support,Finset.mem_filter]
 exact ⟨hσ,α,α,⟨rfl,rfl⟩,subrun_refl α.val,hemb⟩
private theorem zz2d {α β γ:IRun b}
  (h:Subrun α.val β.val) (heq:SameTargetSize α γ):
  ∃ δ:IRun b,SameTargetSize β δ∧ Subrun γ.val δ.val:=by
 rcases α with ⟨⟨x,p⟩,hp⟩
 rcases β with ⟨⟨y,q⟩,hq⟩
 rcases γ with ⟨⟨z,t⟩,ht⟩
 change x=z∧ p.size=t.size at heq
 obtain ⟨hx,hs⟩:=heq
 subst z
 change ∃ C:Context b x y,C.plug p=q at h
 obtain ⟨C,hplug⟩:=h
 subst q
 change LeavesIn (Initial b) (C.plug p).src at hq
 have hside:C.SideIn (Initial b):=
  C.zz0f p hq
 refine ⟨⟨⟨y,C.plug t⟩,C.zz2p hside t ht⟩,
  ⟨rfl,?_⟩,⟨C,rfl⟩⟩
 change (C.plug p).size=(C.plug t).size
 rw [C.size_plug p,C.size_plug t,hs]
theorem zz29 (S:Finset (IRun b)) {α β:IRun b}
  (h:Subrun α.val β.val):support S α⊆ support S β:=by
 classical
 intro σ hσ
 simp only [support,Finset.mem_filter] at hσ ⊢
 obtain ⟨hmem,γ,τ,heq,hτ,hemb⟩:=hσ
 obtain ⟨δ,hβδ,hγδ⟩:=zz2d h heq
 exact ⟨hmem,δ,τ,hβδ,zz5d hτ hγδ,hemb⟩
private theorem zz58 {x:NVec d}
  (p:Derivation b x) (hp:LeavesIn (Initial b) p.src)
  (γ:IRun b) (hγ:γ∈ childrenOf p hp):
  Subrun γ.val ⟨x,p⟩∧ γ.size< p.size:=by
 cases p with
 | leaf c =>
   simp [childrenOf] at hγ
 | unary r hr p hw =>
   simp only [childrenOf,List.mem_cons,List.not_mem_nil,or_false] at hγ
   subst γ
   refine ⟨zza4,?_⟩
   change p.size< p.size+1
   omega
 | binary r hr p q hw =>
   simp only [childrenOf,List.mem_cons,List.not_mem_nil,or_false] at hγ
   rcases hγ with hleft | hright
   ·subst γ
    refine ⟨subrun_left,?_⟩
    change p.size< p.size+ q.size+1
    omega
   ·subst γ
    refine ⟨zza5,?_⟩
    change q.size< p.size+ q.size+1
    omega
theorem zz1s (α:IRun b) (i:Slot α):
  Subrun (child α i).val α.val∧(child α i).size< α.size:=by
 exact zz58 α.val.2 α.property (child α i)
  (List.get_mem (children α) i)
theorem zz6r (F:Finset (NVec d)) (α:IRun b):
  ∃ β:IRun b,SameTargetSize α β∧ MinimalOutside F β:=by
 classical
 let P:ℕ→ Prop:=fun n =>
  ∃ γ:IRun b,SameTargetSize α γ∧ outsideCount F γ=n
 have hex:∃ n,P n:=
  ⟨outsideCount F α,α,⟨rfl,rfl⟩,rfl⟩
 obtain ⟨β,hαβ,hcount⟩:=Nat.find_spec hex
 refine ⟨β,hαβ,?_⟩
 intro γ hβγ
 have hαγ:SameTargetSize α γ:=
  ⟨hαβ.1.trans hβγ.1,hαβ.2.trans hβγ.2⟩
 rw [hcount]
 exact Nat.find_min' hex (show P (outsideCount F γ) from ⟨γ,hαγ,rfl⟩)
private theorem zz3g (α:IRun b) (i j:Slot α)
    (hne:i≠ j):
    ∃ r∈ b.binaryRules,
      toZ α.tgt=toZ (child α i).tgt+ toZ (child α j).tgt+ r ∧
      α.size=(child α i).size+(child α j).size+1 ∧
      (children α=[child α i,child α j] ∨
       children α=[child α j,child α i]):=by
  rcases α with ⟨⟨w,p⟩,hp⟩
  cases p with
  | leaf c =>
    exact Fin.elim0 (show Fin 0 from i)
  | unary r hr p hw =>
    have hi1:i.val<1:=i.isLt
    have hj1:j.val<1:=j.isLt
    exact (hne (Fin.ext (by omega))).elim
  | binary r hr p q hw =>
    rcases i with ⟨m,hm⟩
    rcases j with ⟨n,hn⟩
    change m<2 at hm
    change n<2 at hn
    have hmn:m≠ n:=fun h=>hne (Fin.ext h)
    have horder:(m=0∧ n=1)∨(m=1∧ n=0):=by
      omega
    rcases horder with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨r,hr,hw,rfl,Or.inl rfl⟩
    · refine ⟨r,hr,?_,?_,Or.inr rfl⟩
      · exact hw.trans (congrArg (fun z:ZVec d=>z+ r)
          (add_comm (toZ p.rootTarget) (toZ q.rootTarget)))
      · exact congrArg (fun k:ℕ=>k+1) (Nat.add_comm p.size q.size)
private theorem zz1n (F:Finset (NVec d))
  {α u v:IRun b}
  (h:children α=[u,v]∨ children α=[v,u]):
  outsideCount F α =
   (if u.tgt∈ F then 0 else 1)+(if v.tgt∈ F then 0 else 1):=by
 classical
 rcases h with h | h <;>
  by_cases hu:u.tgt∈ F <;>
  by_cases hv:v.tgt∈ F <;>
  simp [outsideCount,h,List.filter_cons,hu,hv]
private theorem zz84 {S:Finset (IRun b)}
    {p q σ:IRun b} (hemb:IRunEmb σ q) (hsupp:σ∈ support S p):
    ∃ u:IRun b,σ.tgt∈ basisTargets S ∧
      toZ p.tgt+ toZ q.tgt=toZ u.tgt+ toZ σ.tgt ∧
      p.size+ q.size=u.size+ σ.size:=by
  classical
  unfold support at hsupp
  obtain ⟨hσS,rep,τ,⟨ht,hs⟩,hsub,hστ⟩:=
    Finset.mem_filter.mp hsupp
  obtain ⟨γ,hτγ,_,hat,has⟩:=zz6n hστ hemb
  obtain ⟨u,_,hrt,hrs⟩:=
    zz18 (α:=τ) (β:=rep) (α':=γ) hsub hτγ
  refine ⟨u,?_,?_,?_⟩
  · unfold basisTargets
    exact Finset.mem_image.mpr ⟨σ,hσS,rfl⟩
  · change toZ σ.tgt+ toZ γ.tgt=toZ τ.tgt+ toZ q.tgt at hat
    change toZ u.tgt - toZ rep.tgt=toZ γ.tgt - toZ τ.tgt at hrt
    rw [← ht] at hrt
    funext k
    have ha:=congrFun hat k
    have hr:=congrFun hrt k
    simp only [Pi.add_apply,Pi.sub_apply] at ha hr ⊢
    omega
  · omega
theorem zz8h {S:Finset (IRun b)} (α:IRun b)
    (i j:Slot α) (hne:i≠ j)
    (hi:(child α i).tgt∉ basisTargets S)
    (hj:(child α j).tgt∉ basisTargets S)
    {σ:IRun b} (hemb:IRunEmb σ (child α j))
    (hsupp:σ∈ support S (child α i)):
    ∃ β:IRun b,SameTargetSize α β ∧
      outsideCount (basisTargets S) β< outsideCount (basisTargets S) α:=by
  classical
  obtain ⟨r,hr,hw,hs,hchildren⟩:=zz3g α i j hne
  obtain ⟨u,hσF,htargets,hsizes⟩:=zz84 hemb hsupp
  have hw':toZ α.tgt=toZ u.tgt+ toZ σ.tgt+ r:=
    hw.trans (congrArg (fun z:ZVec d=>z+ r) htargets)
  let β:IRun b:=
    ⟨⟨α.tgt, .binary r hr u.val.2 σ.val.2 hw'⟩,
      (zz00 (Initial b) u.val.2.src σ.val.2.src).mpr
        ⟨u.property,σ.property⟩⟩
  have hβ:children β=[u,σ]:=rfl
  refine ⟨β,⟨rfl,?_⟩,?_⟩
  · change α.size=u.size+ σ.size+1
    exact hs.trans (congrArg (fun k:ℕ=>k+1) hsizes)
  · have hold:outsideCount (basisTargets S) α=2:=by
      rw [zz1n (basisTargets S) hchildren]
      simp [hi,hj]
    rw [hold,zz1n (basisTargets S) (Or.inl hβ)]
    by_cases hu:u.tgt∈ basisTargets S <;> simp [hu,hσF]
private theorem zz78 (F:Finset (NVec d)) (α:IRun b)
  (htwo:2≤ outsideCount F α) (i:Slot α):
  ∃ j:Slot α,i≠ j∧(child α i).tgt∉ F∧(child α j).tgt∉ F:=by
 classical
 have hbound:outsideCount F α≤(children α).length:=by
  unfold outsideCount
  exact List.length_filter_le _ _
 have hlen:2≤(children α).length:=htwo.trans hbound
 obtain ⟨j,hne⟩:∃ j:Slot α,i≠ j:=by
  by_cases hz:i.val=0
  ·refine ⟨⟨1,by omega⟩,?_⟩
   intro hij
   have h1:i.val=1:=congrArg Fin.val hij
   omega
  ·refine ⟨⟨0,by omega⟩,?_⟩
   intro hij
   exact hz (congrArg Fin.val hij)
 obtain ⟨_,_,_,_,hchildren⟩:=zz3g α i j hne
 rw [zz1n F hchildren] at htwo
 refine ⟨j,hne,?_⟩
 by_cases hi:(child α i).tgt∈ F
 ·by_cases hj:(child α j).tgt∈ F <;> simp [hi,hj] at htwo
 ·refine ⟨hi,?_⟩
  intro hj
  simp [hi,hj] at htwo
theorem zz89 {S:Finset (IRun b)} (hS:IsRunBasis S)
  (α:IRun b) (hm:MinimalOutside (basisTargets S) α)
  (htwo:2≤ outsideCount (basisTargets S) α) (i:Slot α):
  support S (child α i) ⊂ support S α:=by
 classical
 obtain ⟨j,hne,hi,hj⟩:=
  zz78 (basisTargets S) α htwo i
 obtain ⟨σ,hσS,hemb⟩:=hS (child α j)
 have hparent:σ∈ support S α:=by
  unfold support
  exact Finset.mem_filter.mpr
   ⟨hσS,α,child α j,⟨rfl,rfl⟩,(zz1s α j).1,hemb⟩
 refine ⟨zz29 S (α:=child α i) (β:=α)
  (zz1s α i).1,?_⟩
 intro hback
 obtain ⟨β,heq,hlt⟩:=
  zz8h α i j hne hi hj hemb (hback hparent)
 exact (not_lt_of_ge (hm β heq)) hlt
theorem cut_at_most_one {S:Finset (IRun b)} (hS:IsRunBasis S)
  (α:IRun b) (hcount:outsideCount (basisTargets S) α≤1)
  (ih:∀ i:Slot α,(child α i).tgt∉ basisTargets S →
   HasRepresentative S (child α i)):
  HasRepresentative S α:=by
 classical
 have seed (h:α.tgt∈ Initial (extendByReachable b (basisTargets S))):
   HasRepresentative S α:=by
  refine ⟨⟨⟨α.tgt, .leaf α.tgt⟩,?_⟩,rfl,?_⟩
  ·exact (zz01 _ α.tgt).2 h
  ·exact Finset.card_pos.mpr (zzai hS α)
 have keep (i:Slot α) (hout:(child α i).tgt∉ basisTargets S)
   (a:ZVec d) (ha:a∈(extendByReachable b (basisTargets S)).unaryRules)
   (hbal:toZ α.tgt=toZ (child α i).tgt+ a):
   HasRepresentative S α:=by
  obtain ⟨η,ht,hd⟩:=ih i hout
  have hbal':toZ α.tgt=toZ η.tgt+ a:=by
   rw [ht]
   exact hbal
  have hsub:=zz29 S (α:=child α i) (β:=α)
   (zz1s α i).1
  refine ⟨⟨⟨α.tgt, .unary a ha η.val.2 hbal'⟩,η.property⟩,rfl,?_⟩
  change η.branchDepth<(support S α).card
  exact lt_of_lt_of_le hd (Finset.card_le_card hsub)
 rcases α with ⟨⟨w,p⟩,hinit⟩
 cases p with
 | leaf _ =>
   apply seed
   exact (zz0x (b:=b) (basisTargets S) _).2
    (Or.inl ((zz01 (Initial b) _).1 hinit))
 | @unary v w r hr p hw =>
   by_cases hv:v∈ basisTargets S
   ·apply seed
    exact (zz0x (b:=b) (basisTargets S) w).2
     (Or.inr (Or.inl ⟨r,hr,v,hv,hw⟩))
   ·exact keep ⟨0,by change 0<1; decide⟩ hv r
     ((zz1b (b:=b) (basisTargets S) r).2 (Or.inl hr)) hw
 | @binary x y w r hr p q hw =>
   by_cases hx:x∈ basisTargets S
   ·by_cases hy:y∈ basisTargets S
    ·apply seed
     exact (zz0x (b:=b) (basisTargets S) w).2
      (Or.inr (Or.inr ⟨r,hr,x,hx,y,hy,hw⟩))
    ·refine keep ⟨1,by change 1<2; decide⟩ hy (r+ toZ x) ?_ ?_
     ·exact (zz1b (b:=b) (basisTargets S) _).2
       (Or.inr ⟨r,hr,x,hx,rfl⟩)
     ·change toZ w=toZ y+(r+ toZ x)
      exact hw.trans (by ac_rfl)
   ·by_cases hy:y∈ basisTargets S
    ·refine keep ⟨0,by change 0<2; decide⟩ hx (r+ toZ y) ?_ ?_
     ·exact (zz1b (b:=b) (basisTargets S) _).2
       (Or.inr ⟨r,hr,y,hy,rfl⟩)
     ·change toZ w=toZ x+(r+ toZ y)
      exact hw.trans (by ac_rfl)
    ·simp [outsideCount,children,childrenOf,List.filter_cons,
      IRun.tgt,Run.tgt,hx,hy] at hcount <;> omega
theorem keep_two {S:Finset (IRun b)} (α:IRun b)
  (htwo:2≤ outsideCount (basisTargets S) α)
  (hstrict:∀ i:Slot α,support S (child α i) ⊂ support S α)
  (ih:∀ i:Slot α,HasRepresentative S (child α i)):
  HasRepresentative S α:=by
 classical
 have hlen:2≤(children α).length:=by
  refine le_trans htwo ?_
  unfold outsideCount
  exact List.length_filter_le _ _
 have join (i j:Slot α) (r:ZVec d) (hr:r∈ b.binaryRules)
   (hbal:toZ α.tgt=toZ (child α i).tgt+ toZ (child α j).tgt+ r):
   HasRepresentative S α:=by
  obtain ⟨η₁,ht₁,hd₁⟩:=ih i
  obtain ⟨η₂,ht₂,hd₂⟩:=ih j
  have hbal':toZ α.tgt=toZ η₁.tgt+ toZ η₂.tgt+ r:=by
   rw [ht₁,ht₂]
   exact hbal
  have hr':r∈(extendByReachable b (basisTargets S)).binaryRules:=hr
  have hinit:=
   (zz00 (Initial (extendByReachable b (basisTargets S)))
    η₁.val.2.src η₂.val.2.src).2 ⟨η₁.property,η₂.property⟩
  refine ⟨⟨⟨α.tgt, .binary r hr' η₁.val.2 η₂.val.2 hbal'⟩,hinit⟩,
   rfl,?_⟩
  change (max η₁.branchDepth η₂.branchDepth).succ<(support S α).card
  rcases le_total η₁.branchDepth η₂.branchDepth with h | h
  ·rw [max_eq_right h]
   exact lt_of_le_of_lt (Nat.succ_le_of_lt hd₂)
    (Finset.card_lt_card (hstrict j))
  ·rw [max_eq_left h]
   exact lt_of_le_of_lt (Nat.succ_le_of_lt hd₁)
    (Finset.card_lt_card (hstrict i))
 rcases α with ⟨⟨w,p⟩,hinit⟩
 cases p with
 | leaf c =>
   change 2≤0 at hlen
   omega
 | unary r hr p hw =>
   change 2≤1 at hlen
   omega
 | binary r hr p q hw =>
   exact join ⟨0,by change 0<2; decide⟩ ⟨1,by change 1<2; decide⟩
    r hr hw
theorem zz54 {S:Finset (IRun b)} (hS:IsRunBasis S)
    (α:IRun b):HasRepresentative S α:=by
  have bySize (n:ℕ):
      ∀ γ:IRun b,γ.size=n→ HasRepresentative S γ:=by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro γ hγ
      obtain ⟨β,heq,hmin⟩:=zz6r (basisTargets S) γ
      have hβsize:β.size=n:=heq.2.symm.trans hγ
      have hchildren (i:Slot β):HasRepresentative S (child β i):=by
        have hlt:(child β i).size< n:=calc
          (child β i).size< β.size:=(zz1s β i).2
          _=n:=hβsize
        exact ih (child β i).size hlt (child β i) rfl
      have hβ:HasRepresentative S β:=by
        by_cases hone:outsideCount (basisTargets S) β≤1
        · exact cut_at_most_one hS β hone (fun i _=>hchildren i)
        · have htwo:2≤ outsideCount (basisTargets S) β:=by omega
          exact keep_two β htwo (zz89 hS β hmin htwo) hchildren
      obtain ⟨η,ht,hd⟩:=hβ
      refine ⟨η,ht.trans heq.1.symm,?_⟩
      rw [support_congr S heq]
      exact hd
  exact bySize α.size α rfl
theorem zza1 {S:Finset (IRun b)} (hS:IsRunBasis S)
  (α:IRun b):
  α.tgt∈ DepthReach (extendByReachable b (basisTargets S)) (S.card - 1):=by
 classical
 obtain ⟨η,ht,hd⟩:=zz54 hS α
 have hcard:(support S α).card≤ S.card:=by
  unfold support
  exact Finset.card_filter_le S _
 exact ⟨η,ht,by omega⟩
end DepthReduction
theorem zz3a (b:Bvas d):
    ∃ F:Finset (NVec d),∃ k:ℕ,
      (↑F:Set (NVec d))⊆ ReachSet b ∧
      ReachSet b=DepthReach (extendByReachable b F) k:=by
  obtain ⟨S,hS⟩:=exists_run_basis b
  have hF:=zz6v S
  refine ⟨basisTargets S,S.card - 1,hF,?_⟩
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨α,rfl⟩:=mem_reachSet_iff_irun.mp hx
    exact DepthReduction.zza1 hS α
  · intro x hx
    rw [← reach_extend_eq hF]
    exact zz4r (extendByReachable b (basisTargets S)) (S.card - 1) hx
end BvasReach.M4
end
section
namespace BvasReach.M4
structure VASSEdge (Q:Type) (n:ℕ) where
 src:Q
 effect:ZVec n
 dst:Q
structure VASS (Q:Type) (n:ℕ) where
 states:Fintype Q
 init:List (Q× NVec n)
 edges:List (VASSEdge Q n)
namespace VASS
open Relation
variable {Q:Type} {n d e:ℕ}
def Step (V:VASS Q n) (s t:Q× NVec n):Prop:=
  ∃ a∈ V.edges,a.src=s.1∧ a.dst=t.1 ∧
    natToInt t.2=natToInt s.2+ a.effect
def CanReach (V:VASS Q n):(Q× NVec n)→(Q× NVec n)→ Prop:=
 Relation.ReflTransGen V.Step
def ReachSet (V:VASS Q n):Set (Q× NVec n):=
 {t | ∃ s∈ V.init,V.CanReach s t}
def slice (V:VASS Q (d+ e)) (q:Q):Set (NVec d):=
 {x | (q,Fin.append x (0:NVec e))∈ V.ReachSet}
private noncomputable def enumerate (A:Type) [Fintype A]:List A:=
 List.ofFn (Fintype.equivFin A).symm
private theorem enumerated {A:Type} [Fintype A] (a:A):a∈ enumerate A:=
 List.mem_ofFn.mpr ⟨(Fintype.equivFin A) a,(Fintype.equivFin A).symm_apply_apply a⟩
private theorem fromInit {V:VASS Q n} {s} (h:s∈ V.init):s∈ V.ReachSet:=
 ⟨s,h,ReflTransGen.refl⟩
private theorem along {V:VASS Q n} {s t} (hs:s∈ V.ReachSet)
  (h:V.CanReach s t):t∈ V.ReachSet:=by
 obtain ⟨z,hz,p⟩:=hs
 exact ⟨z,hz,ReflTransGen.trans p h⟩
private theorem advance {V:VASS Q n} {s t} (hs:s∈ V.ReachSet)
  (h:V.Step s t):t∈ V.ReachSet:=
 along hs (ReflTransGen.single h)
private theorem fire {V:VASS Q n} (a:VASSEdge Q n) (ha:a∈ V.edges)
  {x y} (h:natToInt y=natToInt x+ a.effect):V.Step (a.src,x) (a.dst,y):=
 ⟨a,ha,rfl,rfl,h⟩
private theorem reachInd {V:VASS Q n} (P:Q→ NVec n→ Prop)
    (initial:∀ s∈ V.init,P s.1 s.2)
    (edge:∀ a∈ V.edges,∀ x y,natToInt y=natToInt x+ a.effect →
      P a.src x→ P a.dst y) {s} (hs:s∈ V.ReachSet):P s.1 s.2:=by
  obtain ⟨t,ht,h⟩:=hs
  change ReflTransGen V.Step t s at h
  induction h with
  | refl=>exact initial t ht
  | tail _ step ih =>
    obtain ⟨a,ha,hp,hq,he⟩:=step
    rw [← hq]
    apply edge a ha _ _ he
    rwa [hp]
private theorem mapRun {S:Type} {m:ℕ} {V:VASS Q n} {W:VASS S m}
  (f:Q→ S) (g:NVec n→ NVec m)
  (edge:∀ a∈ V.edges,∀ x y,natToInt y=natToInt x+ a.effect →
   W.Step (f a.src,g x) (f a.dst,g y))
  {s t} (h:V.CanReach s t):W.CanReach (f s.1,g s.2) (f t.1,g t.2):=by
 refine ReflTransGen.lift (r:=V.Step) (p:=W.Step)
  (fun z=>(f z.1,g z.2)) ?_ s t h
 rintro u v ⟨a,ha,hp,hq,he⟩
 simpa only [hp,hq] using edge a ha u.2 v.2 he
private theorem splitAppend {m k:ℕ} (w:NVec (m+ k)):
  ∃ (u:NVec m) (v:NVec k),w=Fin.append u v:=
 ⟨_,_,(Fin.append_castAdd_natAdd (f:=w)).symm⟩
private theorem appendEq {A:Type} {m k:ℕ} {u x:Fin m→ A} {v y:Fin k→ A}:
  Fin.append u v=Fin.append x y↔ u=x∧ v=y:=by
 constructor
 ·intro h
  constructor
  ·funext i
   simpa only [Fin.append_left] using congrFun h (Fin.castAdd k i)
  ·funext i
   simpa only [Fin.append_right] using congrFun h (Fin.natAdd m i)
 ·rintro ⟨rfl,rfl⟩
  rfl
private theorem appendZero {A:Type} [Zero A] {m k:ℕ}:
  Fin.append (0:Fin m→ A) (0:Fin k→ A)=0:=by
 funext i
 induction i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,Pi.zero_apply]
private theorem appendAdd {A:Type} [Add A] {m k:ℕ}
  (x u:Fin m→ A) (y v:Fin k→ A):
  Fin.append x y+ Fin.append u v=Fin.append (x+ u) (y+ v):=by
 funext i
 induction i using Fin.addCases <;> simp only [Pi.add_apply,Fin.append_left,Fin.append_right]
private theorem castAppend {m k:ℕ} (x:NVec m) (y:NVec k):
  natToInt (Fin.append x y)=Fin.append (natToInt x) (natToInt y):=by
 funext i
 induction i using Fin.addCases <;> simp only [zz0h,Fin.append_left,Fin.append_right]
private theorem appendUpdate {m k:ℕ} {x y:NVec m} {u v:NVec k}
  {a:ZVec m} {b:ZVec k}:
  natToInt (Fin.append y v)=natToInt (Fin.append x u)+ Fin.append a b ↔
   natToInt y=natToInt x+ a∧ natToInt v=natToInt u+ b:=by
 simp only [castAppend,appendAdd,appendEq]
def blocks {A:Type} {m:ℕ} (x:Fin d→ A) (u v:Fin m→ A):=
 Fin.append x (Fin.append u v)
private theorem splitBlocks {m:ℕ} (w:NVec (d+(m+ m))):
  ∃ (x:NVec d) (u v:NVec m),w=blocks x u v:=by
 obtain ⟨x,b,rfl⟩:=splitAppend (m:=d) w
 obtain ⟨u,v,rfl⟩:=splitAppend (m:=m) b
 exact ⟨x,u,v,rfl⟩
private theorem blocksUpdate {m:ℕ} {x y:NVec d} {u v s t:NVec m}
  {a:ZVec d} {b c:ZVec m}:
  natToInt (blocks y s t)=natToInt (blocks x u v)+ blocks a b c ↔
   natToInt y=natToInt x+ a∧ natToInt s=natToInt u+ b ∧
   natToInt t=natToInt v+ c:=by
 simp only [blocks,appendUpdate]
private abbrev pad (e:ℕ) (u:NVec d):=Fin.append u (0:NVec e)
private theorem padZero:pad e (0:NVec d)=0:=appendZero
private theorem padAdd (a b:NVec d):pad e (a+ b)=pad e a+ pad e b:=by
 simp only [pad,appendAdd,add_zero]
private def hot {m:ℕ} (i:Fin m):NVec m:=fun j=>if j=i then 1 else 0
private def unitZ {m:ℕ} (i:Fin m):ZVec m:=fun j=>if j=i then 1 else 0
private theorem hotCast (i:Fin d):natToInt (hot i)=unitZ i:=by
 funext j
 by_cases h:j=i <;> simp [zz0h,hot,unitZ,h]
abbrev CopySpace (d e:ℕ):=(d+ e)+(d+ e)
abbrev DeltaState (Q:Type):=Option (Option (Q× Q))
def pairState (p q:Q):DeltaState Q:=some (some (p,q))
def transferState (Q:Type):DeltaState Q:=some none
def deltaOut (Q:Type):DeltaState Q:=none
private def paired (d:ℕ) (s t:Q× NVec n):=
 (pairState s.1 t.1,blocks (0:NVec d) s.2 t.2)
private def leftCopy (d:ℕ) (q:Q) (a:VASSEdge Q n):
  VASSEdge (DeltaState Q) (d+(n+ n)):=
 ⟨pairState a.src q,blocks 0 a.effect 0,pairState a.dst q⟩
private def rightCopy (d:ℕ) (p:Q) (a:VASSEdge Q n):
  VASSEdge (DeltaState Q) (d+(n+ n)):=
 ⟨pairState p a.src,blocks 0 0 a.effect,pairState p a.dst⟩
private def enter (out:Q):VASSEdge (DeltaState Q) n:=
 ⟨pairState out out,0,transferState Q⟩
private def leave (Q:Type) (m:ℕ) (r:ZVec d):VASSEdge (DeltaState Q) (d+(m+ m)):=
 ⟨transferState Q,blocks r 0 0,deltaOut Q⟩
noncomputable def binaryDelta (V:VASS Q (d+ e)) (out:Q) (r:ZVec d):
    VASS (DeltaState Q) (d+ CopySpace d e):=by
  letI:Fintype Q:=V.states
  let qs:=enumerate Q
  let loops:List (VASSEdge (DeltaState Q) (d+ CopySpace d e)):=
    (enumerate (Fin d)).flatMap fun i =>
      let take:ZVec (d+ e):=Fin.append (-unitZ i) (0:ZVec e)
      [⟨transferState Q,blocks (unitZ i) take 0,transferState Q⟩,
       ⟨transferState Q,blocks (unitZ i) 0 take,transferState Q⟩]
  exact
    { states:=inferInstance
      init:=V.init.flatMap fun s=>V.init.map (paired d s)
      edges:=(qs.flatMap fun q=>V.edges.map (leftCopy d q)) ++
        (qs.flatMap fun p=>V.edges.map (rightCopy d p)) ++
        [enter out] ++ loops ++ [leave Q (d+ e) r] }
private def debit (Q:Type) (e:ℕ) (a b:NVec d):
  VASSEdge (DeltaState Q) (d+ CopySpace d e):=
 ⟨transferState Q,blocks (natToInt (a+ b)) (-natToInt (pad e a))
  (-natToInt (pad e b)),transferState Q⟩
private theorem negCastPad (a:NVec d):
  -natToInt (pad e a)=Fin.append (-natToInt a) (0:ZVec e):=by
 funext i
 induction i using Fin.addCases <;>
  simp only [pad,Pi.neg_apply,zz0h,Fin.append_left,Fin.append_right,
   Pi.zero_apply,Nat.cast_zero,neg_zero]
private theorem debitUpdate (a b:NVec d) {x y:NVec d} {s t u v:NVec (d+ e)}:
  natToInt (blocks y s t)=natToInt (blocks x u v)+(debit Q e a b).effect ↔
   y=x+(a+ b)∧ s+ pad e a=u∧ t+ pad e b=v:=by
 simp only [debit,blocksUpdate,← sub_eq_add_neg,eq_sub_iff_add_eq,
  ← zz0g,zz15]
section
variable (V:VASS Q (d+ e)) (out:Q) (r:ZVec d)
private theorem deltaEdges (z:VASSEdge (DeltaState Q) (d+ CopySpace d e)):
    z∈(binaryDelta V out r).edges ↔
      (∃ q,∃ a∈ V.edges,leftCopy d q a=z) ∨
      (∃ p,∃ a∈ V.edges,rightCopy d p a=z) ∨
      z=enter out ∨
      (∃ i:Fin d,z=debit Q e (hot i) 0∨ z=debit Q e 0 (hot i)) ∨
      z=leave Q (d+ e) r:=by
  simp only [binaryDelta,List.mem_append,List.mem_flatMap,List.mem_map,enumerated,
    true_and,List.mem_cons,List.not_mem_nil,or_false,or_assoc,debit,add_zero,
    zero_add,negCastPad,hotCast,zz68,neg_zero,appendZero]
private def account (k:DeltaState Q) (x:NVec d) (u v:NVec (d+ e)):Prop:=
 match k with
 | some (some (p,q))=>x=0∧(p,u)∈ V.ReachSet∧(q,v)∈ V.ReachSet
 | some none=>∃ a b,x=a+ b ∧
   (out,u+ pad e a)∈ V.ReachSet∧(out,v+ pad e b)∈ V.ReachSet
 | none=>∃ a b,natToInt x=natToInt (a+ b)+ r ∧
   (out,u+ pad e a)∈ V.ReachSet∧(out,v+ pad e b)∈ V.ReachSet
private theorem accounted {k x u v}
  (h:(k,blocks x u v)∈(binaryDelta V out r).ReachSet):
  account V out r k x u v:=by
 let P (p:DeltaState Q) (w:NVec (d+ CopySpace d e)):=
  ∀ y s t,w=blocks y s t→ account V out r p y s t
 have H:P k (blocks x u v):=by
  refine reachInd P ?_ ?_ h
  ·intro z hz
   simp only [binaryDelta,List.mem_flatMap,List.mem_map] at hz
   obtain ⟨l,hl,t,ht,rfl⟩:=hz
   intro y s v eq
   change blocks 0 l.2 t.2=blocks y s v at eq
   simp only [blocks,appendEq] at eq
   obtain ⟨rfl,rfl,rfl⟩:=eq
   exact ⟨rfl,fromInit hl,fromInit ht⟩
  ·intro z hz w w' he ih y s t hw'
   obtain ⟨g,l,k,rfl⟩:=splitBlocks (d:=d) (m:=d+ e) w
   specialize ih g l k rfl
   subst w'
   have loopCase (a b:NVec d) (eq:z=debit Q e a b):
     account V out r z.dst y s t:=by
    subst z
    obtain ⟨j,f,hg,hl,hk⟩:=ih
    obtain ⟨hy,hs,ht⟩:=(debitUpdate a b).mp he
    refine ⟨a+ j,b+ f,?_,?_,?_⟩
    ·rw [hy,hg]; ac_rfl
    ·rw [padAdd,← add_assoc,hs]; exact hl
    ·rw [padAdd,← add_assoc,ht]; exact hk
   rcases (deltaEdges V out r z).mp hz with
    ⟨q,a,ha,rfl⟩ | ⟨p,a,ha,rfl⟩ | rfl | ⟨i,hi | hi⟩ | rfl
   ·obtain ⟨hy,hs,ht⟩:=blocksUpdate.mp he
    simp only [add_zero,zz15] at hy ht
    subst t
    exact ⟨hy.trans ih.1,advance ih.2.1 ⟨a,ha,rfl,rfl,hs⟩,ih.2.2⟩
   ·obtain ⟨hy,hs,ht⟩:=blocksUpdate.mp he
    simp only [add_zero,zz15] at hy hs
    subst s
    exact ⟨hy.trans ih.1,ih.2.1,advance ih.2.2 ⟨a,ha,rfl,rfl,ht⟩⟩
   ·have same:=zz06 (he.trans (add_zero _))
    simp only [blocks,appendEq] at same
    obtain ⟨rfl,rfl,rfl⟩:=same
    obtain ⟨hg,hl,hk⟩:=ih
    exact ⟨0,0,by simpa only [add_zero] using hg,
     by simpa only [padZero,add_zero] using hl,
     by simpa only [padZero,add_zero] using hk⟩
   ·exact loopCase _ _ hi
   ·exact loopCase _ _ hi
   ·obtain ⟨hy,hs,ht⟩:=blocksUpdate.mp he
    simp only [add_zero,zz15] at hs ht
    subst s
    subst t
    obtain ⟨j,f,hg,hl,hk⟩:=ih
    exact ⟨j,f,by simpa only [hg] using hy,hl,hk⟩
 exact H x u v rfl
private theorem pairReach {s t:Q× NVec (d+ e)}
  (hs:s∈ V.ReachSet) (ht:t∈ V.ReachSet):
  paired d s t∈(binaryDelta V out r).ReachSet:=by
 let D:=binaryDelta V out r
 obtain ⟨l,hl,pl⟩:=hs
 obtain ⟨k,hk,pk⟩:=ht
 have left:D.CanReach (paired d l k) (paired d s k):=by
  refine mapRun (fun p=>pairState p k.1) (fun u=>blocks (0:NVec d) u k.2) ?_ pl
  intro a ha x y he
  exact fire (leftCopy d k.1 a) ((deltaEdges V out r _).2 (.inl ⟨_,a,ha,rfl⟩))
   (blocksUpdate.mpr ⟨(add_zero _).symm,he,(add_zero _).symm⟩)
 have right:D.CanReach (paired d s k) (paired d s t):=by
  refine mapRun (pairState s.1) (fun v=>blocks (0:NVec d) s.2 v) ?_ pk
  intro a ha x y he
  exact fire (rightCopy d s.1 a) ((deltaEdges V out r _).2 (.inr (.inl ⟨_,a,ha,rfl⟩)))
   (blocksUpdate.mpr ⟨(add_zero _).symm,(add_zero _).symm,he⟩)
 refine ⟨paired d l k,?_,ReflTransGen.trans left right⟩
 exact List.mem_flatMap.mpr ⟨l,hl,List.mem_map.mpr ⟨k,hk,rfl⟩⟩
private theorem generated (P:NVec d→ Prop) (base:P 0)
    (add:∀ a b,P a→ P b→ P (a+ b)) (unit:∀ i,P (hot i)) (x:NVec d):P x:=by
  apply Pi.single_induction (M:=fun _:Fin d=>ℕ) P x base add
  intro i k
  induction k with
  | zero=>simpa using base
  | succ k ih =>
    have one:(Pi.single i (1:ℕ):NVec d)=hot i:=
      funext (Pi.single_apply i 1)
    rw [Pi.single_add,one]
    exact add _ _ ih (unit i)
private theorem withdraw (a b x:NVec d) (l k:NVec (d+ e)):
  (binaryDelta V out r).CanReach
   (transferState Q,blocks x (l+ pad e a) (k+ pad e b))
   (transferState Q,blocks (x+(a+ b)) l k):=by
 let T (g:NVec d) (s t:NVec (d+ e)):=(transferState Q,blocks g s t)
 let P (j f:NVec d):=∀ g s t,(binaryDelta V out r).CanReach
  (T g (s+ pad e j) (t+ pad e f)) (T (g+(j+ f)) s t)
 have base:P 0 0:=by
  intro g s t
  simp only [padZero,add_zero]
  exact ReflTransGen.refl
 have plus {i j k l:NVec d} (h:P i j) (h':P k l):P (i+ k) (j+ l):=by
  intro g s t
  have path:=ReflTransGen.trans (h g (s+ pad e k) (t+ pad e l)) (h' (g+(i+ j)) s t)
  simpa only [CanReach,padAdd,add_assoc,add_comm,add_left_comm] using path
 have one (i j:NVec d) (hm:debit Q e i j∈(binaryDelta V out r).edges):P i j:=by
  intro g s t
  exact ReflTransGen.single (fire _ hm ((debitUpdate i j).2 ⟨rfl,rfl,rfl⟩))
 have pureRuns (z:NVec d):P z 0∧ P 0 z:=by
  refine generated (fun f=>P f 0∧ P 0 f) ⟨base,base⟩ ?_ ?_ z
  ·intro u v hu hv
   exact ⟨by simpa only [add_zero] using plus hu.1 hv.1,
    by simpa only [add_zero] using plus hu.2 hv.2⟩
  ·intro i
   constructor
   ·exact one _ _ ((deltaEdges V out r _).2 (.inr (.inr (.inr (.inl ⟨i, .inl rfl⟩)))))
   ·exact one _ _ ((deltaEdges V out r _).2 (.inr (.inr (.inr (.inl ⟨i, .inr rfl⟩)))))
 have both:P a b:=by
  simpa only [add_zero,zero_add] using plus (pureRuns a).1 (pureRuns b).2
 exact both x l k
theorem zz7b (x:NVec d):
    x∈(binaryDelta V out r).slice (deltaOut Q) ↔
      ∃ u∈ V.slice out,∃ v∈ V.slice out,
        natToInt x=natToInt u+ natToInt v+ r:=by
  let D:=binaryDelta V out r
  have clean:Fin.append x (0:NVec (CopySpace d e))=blocks x (0:NVec (d+ e)) 0:=by
    simp only [blocks,appendZero]
  change (deltaOut Q,Fin.append x (0:NVec (CopySpace d e)))∈ D.ReachSet↔ _
  rw [clean]
  constructor
  · intro h
    obtain ⟨a,b,he,ha,hb⟩:=accounted V out r h
    simp only [zero_add] at ha hb
    exact ⟨a,ha,b,hb,by simpa only [zz0g] using he⟩
  · rintro ⟨a,ha,b,hb,he⟩
    have pair:paired d (out,pad e a) (out,pad e b)∈ D.ReachSet:=
      pairReach V out r ha hb
    have entry:(transferState Q,blocks 0 (pad e a) (pad e b))∈ D.ReachSet:=
      advance pair (fire (enter out) ((deltaEdges V out r _).2 (.inr (.inr (.inl rfl))))
        (add_zero _).symm)
    have path:=withdraw V out r a b 0 0 0
    simp only [zero_add] at path
    apply advance (along entry path)
    apply fire (leave Q (d+ e) r) ((deltaEdges V out r _).2 (.inr (.inr (.inr (.inr rfl)))))
    exact blocksUpdate.mpr ⟨by simpa only [zz0g] using he,
      (add_zero _).symm,(add_zero _).symm⟩
end
noncomputable def joinAtOutput {I:Type} [Fintype I] [Fintype Q]
  (V:I→ VASS Q (d+ e)) (out:I→ Q)
  (seeds:List (NVec d)) (unary:List (ZVec d)):
  VASS (Option (I× Q)) (d+ e):=by
 let ids:=enumerate I
 let internal:List (VASSEdge (Option (I× Q)) (d+ e)):=
  ids.flatMap fun i=>(V i).edges.map fun a =>
   ⟨some (i,a.src),a.effect,some (i,a.dst)⟩
 let exits:List (VASSEdge (Option (I× Q)) (d+ e)):=
  ids.map fun i=>⟨some (i,out i),0,none⟩
 let suffixes:List (VASSEdge (Option (I× Q)) (d+ e)):=
  unary.map fun a=>⟨none,Fin.append a (0:ZVec e),none⟩
 exact
  {states:=inferInstance
   init:=(ids.flatMap fun i=>(V i).init.map fun s=>(some (i,s.1),s.2)) ++
    seeds.map fun x=>(none,pad e x)
   edges:=internal ++ exits ++ suffixes }
section
variable {I:Type} [Fintype I] [Fintype Q]
variable (V:I→ VASS Q (d+ e)) (out:I→ Q)
variable (seeds:List (NVec d)) (unary:List (ZVec d))
private theorem joinInit (s:Option (I× Q)× NVec (d+ e)):
    s∈(joinAtOutput V out seeds unary).init ↔
      (∃ i,∃ t∈(V i).init,(some (i,t.1),t.2)=s) ∨
      (∃ y∈ seeds,(none,pad e y)=s):=by
  simp only [joinAtOutput,List.mem_append,List.mem_flatMap,List.mem_map,enumerated,true_and]
private theorem joinEdges (b:VASSEdge (Option (I× Q)) (d+ e)):
    b∈(joinAtOutput V out seeds unary).edges ↔
      (∃ i,∃ a∈(V i).edges,VASSEdge.mk (some (i,a.src)) a.effect (some (i,a.dst))=b) ∨
      (∃ i,VASSEdge.mk (some (i,out i)) 0 none=b) ∨
      (∃ a∈ unary,VASSEdge.mk none (Fin.append a (0:ZVec e)) none=b):=by
  simp only [joinAtOutput,List.mem_append,List.mem_flatMap,List.mem_map,enumerated,
    true_and,or_assoc]
theorem zz6m (x:NVec d):
    x∈(joinAtOutput V out seeds unary).slice none ↔
      ∃ y:NVec d,(y∈ seeds∨ ∃ i,y∈(V i).slice (out i)) ∧
        VAS.CanReach unary y x:=by
  let J:=joinAtOutput V out seeds unary
  let clean (y:NVec d):Option (I× Q)× NVec (d+ e):=(none,pad e y)
  have ji:=joinInit V out seeds unary
  have je:=joinEdges V out seeds unary
  constructor
  · intro hx
    let Good (z:NVec d):=∃ y:NVec d,
      (y∈ seeds∨ ∃ i,y∈(V i).slice (out i))∧ VAS.CanReach unary y z
    let Inv (p:Option (I× Q)) (w:NVec (d+ e)):=match p with
      | some (i,q)=>(q,w)∈(V i).ReachSet
      | none=>∀ z,w=pad e z→ Good z
    have H:Inv none (pad e x):=by
      refine reachInd (V:=J) Inv ?_ ?_ (s:=clean x) hx
      · intro s hs
        rcases (ji s).1 hs with ⟨i,t,ht,rfl⟩ | ⟨y,hy,rfl⟩
        · exact fromInit ht
        · intro z hz
          obtain rfl:=(appendEq.mp hz).1
          exact ⟨_,Or.inl hy,ReflTransGen.refl⟩
      · intro b hb u v he ih
        rcases (je b).1 hb with ⟨i,a,ha,rfl⟩ | ⟨i,rfl⟩ | ⟨a,ha,rfl⟩
        · exact advance ih ⟨a,ha,rfl,rfl,he⟩
        · have hv:=zz06 (he.trans (add_zero _))
          intro z hz
          have hu:u=pad e z:=hv.symm.trans hz
          rw [hu] at ih
          exact ⟨z,Or.inr ⟨i,ih⟩,ReflTransGen.refl⟩
        · intro z hz
          change v=pad e z at hz
          subst v
          obtain ⟨y,c,rfl⟩:=splitAppend (m:=d) u
          obtain ⟨hy,hc⟩:=appendUpdate.mp he
          simp only [add_zero,zz15] at hc
          subst c
          obtain ⟨w,hw,path⟩:=ih y rfl
          exact ⟨w,hw,ReflTransGen.tail path (show VAS.Step unary y z from ⟨a,ha,hy⟩)⟩
    exact H x rfl
  · rintro ⟨y,origin,path⟩
    have start:clean y∈ J.ReachSet:=by
      rcases origin with hy | ⟨i,hi⟩
      · exact fromInit ((ji _).2 (.inr ⟨y,hy,rfl⟩))
      · obtain ⟨s,hs,run⟩:=hi
        have tagged:J.CanReach (some (i,s.1),s.2) (some (i,out i),pad e y):=by
          refine mapRun (fun q=>some (i,q)) id ?_ run
          intro a ha u v he
          exact fire ⟨some (i,a.src),a.effect,some (i,a.dst)⟩
            ((je _).2 (.inl ⟨i,a,ha,rfl⟩)) he
        exact ⟨_,(ji _).2 (.inl ⟨i,s,hs,rfl⟩),ReflTransGen.tail tagged
          (fire ⟨some (i,out i),0,none⟩ ((je _).2 (.inr (.inl ⟨i,rfl⟩))) (add_zero _).symm)⟩
    apply along start
    refine ReflTransGen.lift (r:=VAS.Step unary) (p:=J.Step) clean ?_ y x path
    rintro u v ⟨a,ha,he⟩
    exact fire ⟨none,Fin.append a (0:ZVec e),none⟩ ((je _).2 (.inr (.inr ⟨a,ha,rfl⟩)))
      (appendUpdate.mpr ⟨he,(add_zero _).symm⟩)
end
end VASS
def IsVASSSection {d:ℕ} (X:Set (NVec d)):Prop:=
 ∃ (e:ℕ) (Q:Type) (V:VASS Q (d+ e)) (out:Q),X=V.slice out
namespace VASS
open Relation
variable {Q:Type} {n:ℕ}
abbrev stateCount (V:VASS Q n) := @Fintype.card Q V.states
abbrev controlCount (V:VASS Q n):=V.stateCount+ V.edges.length
noncomputable def atState (V:VASS Q n) (q:Q):NVec V.controlCount:=
 Fin.append (hot ((@Fintype.equivFin Q V.states) q)) (0:NVec V.edges.length)
def atEdge (V:VASS Q n) (i:Fin V.edges.length):NVec V.controlCount:=
 Fin.append (0:NVec V.stateCount) (hot i)
private abbrev Place (V:VASS Q n):=Q ⊕ Fin V.edges.length
private noncomputable def mark (V:VASS Q n):Place V→ NVec V.controlCount
 | .inl q=>V.atState q
 | .inr i=>V.atEdge i
private noncomputable def slot (V:VASS Q n):Place V→ Fin V.controlCount
 | .inl q=>Fin.castAdd V.edges.length ((@Fintype.equivFin Q V.states) q)
 | .inr i=>Fin.natAdd V.stateCount i
private theorem readMark (V:VASS Q n) (a b:Place V):
  mark V a (slot V b)=by classical exact if b=a then 1 else 0:=by
 classical
 cases a <;> cases b <;>
  simp [mark,slot,atState,atEdge,hot,Fin.append_left,Fin.append_right]
private theorem markInj (V:VASS Q n):Function.Injective (mark V):=by
 classical
 intro a b h
 by_contra hn
 have eq:=congrFun h (slot V a)
 simp [readMark,hn] at eq
private theorem tokenUpdate (V:VASS Q n) (a b k:Place V) (c:NVec V.controlCount)
  (hne:a≠ b):
  natToInt c=natToInt (mark V k)+(natToInt (mark V b) - natToInt (mark V a)) ↔
   k=a∧ c=mark V b:=by
 classical
 have cancel:natToInt (mark V a)+(natToInt (mark V b) - natToInt (mark V a)) =
   natToInt (mark V b):=by rw [add_comm,sub_add_cancel]
 constructor
 ·intro h
  have hk:k=a:=by
   by_contra hn
   have neg:=congrFun h (slot V a)
   simp only [zz0h,Pi.add_apply,Pi.sub_apply,readMark,if_neg hne,
    if_neg (Ne.symm hn), ↓reduceIte,Nat.cast_zero,Nat.cast_one] at neg
   omega
  subst k
  exact ⟨rfl,zz06 (h.trans cancel)⟩
 ·rintro ⟨rfl,rfl⟩
  exact cancel.symm
private noncomputable def action (V:VASS Q n) (a b:Place V) (f:ZVec n):=
 Fin.append f (natToInt (mark V b) - natToInt (mark V a))
noncomputable def encode (V:VASS Q n):VAS (n+ V.controlCount):=
 {init:=V.init.map fun s=>Fin.append s.2 (V.atState s.1)
  actions:=(List.ofFn fun i:Fin V.edges.length =>
   action V (.inl (V.edges.get i).src) (.inr i) 0) ++
   (List.ofFn fun i:Fin V.edges.length =>
    action V (.inr i) (.inl (V.edges.get i).dst) (V.edges.get i).effect) }
private theorem choiceUpdate {m:ℕ} (A B:Fin m→ ZVec n) (x y:NVec n):
  VAS.Step (List.ofFn A ++ List.ofFn B) x y ↔
   (∃ i,natToInt y=natToInt x+ A i)∨(∃ i,natToInt y=natToInt x+ B i):=by
 simp only [VAS.Step,List.mem_append,List.mem_ofFn]
 constructor
 ·rintro ⟨a,(⟨i,rfl⟩ | ⟨i,rfl⟩),h⟩
  ·exact .inl ⟨i,h⟩
  ·exact .inr ⟨i,h⟩
 ·rintro (⟨i,h⟩ | ⟨i,h⟩)
  ·exact ⟨_, .inl ⟨i,rfl⟩,h⟩
  ·exact ⟨_, .inr ⟨i,rfl⟩,h⟩
private theorem codedStep (V:VASS Q n) (k:Place V) (x y:NVec n)
  (c:NVec V.controlCount):
  VAS.Step V.encode.actions (Fin.append x (mark V k)) (Fin.append y c) ↔
   (∃ i,y=x∧ k = .inl (V.edges.get i).src∧ c=V.atEdge i) ∨
   (∃ i,natToInt y=natToInt x+(V.edges.get i).effect ∧
    k = .inr i∧ c=V.atState (V.edges.get i).dst):=by
 have reserve (i:Fin V.edges.length):=
  tokenUpdate V (.inl (V.edges.get i).src) (.inr i) k c (by intro h; cases h)
 have finish (i:Fin V.edges.length):=
  tokenUpdate V (.inr i) (.inl (V.edges.get i).dst) k c (by intro h; cases h)
 simp only [encode,choiceUpdate,action,appendUpdate,reserve,finish,add_zero,
  zz15] <;> exact Iff.rfl
private def owner (V:VASS Q n):Place V→ Q
 | .inl q=>q
 | .inr i=>(V.edges.get i).src
private theorem decodeRun (V:VASS Q n) {s:Q× NVec n} (hs:s∈ V.init) {z}
    (h:VAS.CanReach V.encode.actions (Fin.append s.2 (V.atState s.1)) z):
    ∃ k y,z=Fin.append y (mark V k)∧(owner V k,y)∈ V.ReachSet:=by
  change ReflTransGen (VAS.Step V.encode.actions) _ z at h
  induction h with
  | refl=>exact ⟨.inl s.1,s.2,rfl,fromInit hs⟩
  | @tail mid z _ step ih =>
    obtain ⟨k,x,rfl,hr⟩:=ih
    obtain ⟨y,c,rfl⟩:=splitAppend (m:=n) z
    rcases (codedStep V k x y c).mp step with ⟨i,hy,hk,hc⟩ | ⟨i,he,hk,hc⟩
    · subst k
      subst y
      subst c
      exact ⟨.inr i,_,rfl,hr⟩
    · subst k
      subst c
      exact ⟨.inl (V.edges.get i).dst,y,rfl,
        advance hr ⟨_,List.get_mem V.edges i,rfl,rfl,he⟩⟩
private theorem liftEncoded (V:VASS Q n) {s t:Q× NVec n} (h:V.CanReach s t):
    VAS.CanReach V.encode.actions (Fin.append s.2 (V.atState s.1))
      (Fin.append t.2 (V.atState t.1)):=by
  change ReflTransGen V.Step s t at h
  induction h with
  | refl=>exact ReflTransGen.refl
  | @tail u v _ step ih =>
    obtain ⟨a,ha,hp,hq,he⟩:=step
    obtain ⟨i,rfl⟩:=List.mem_iff_get.mp ha
    have firstStep:=(codedStep V (.inl u.1) u.2 u.2 (V.atEdge i)).2
      (.inl ⟨i,rfl,congrArg Sum.inl hp.symm,rfl⟩)
    have secondStep:=(codedStep V (.inr i) u.2 v.2 (V.atState v.1)).2
      (.inr ⟨i,he,rfl,congrArg V.atState hq.symm⟩)
    exact ReflTransGen.tail (ReflTransGen.tail ih firstStep) secondStep
private theorem encodedReach (V:VASS Q n) (q:Q) (y:NVec n):
  (q,y)∈ V.ReachSet↔ Fin.append y (V.atState q)∈ V.encode.ReachSet:=by
 constructor
 ·rintro ⟨s,hs,run⟩
  exact ⟨_,List.mem_map.mpr ⟨s,hs,rfl⟩,liftEncoded V run⟩
 ·rintro ⟨z,hz,run⟩
  change z∈ V.init.map (fun s=>Fin.append s.2 (V.atState s.1)) at hz
  obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hz
  obtain ⟨k,u,eq,hu⟩:=decodeRun V hs run
  obtain ⟨hy,hc⟩:=appendEq.mp eq
  have hk:Sum.inl q=k:=markInj V hc
  subst k
  subst u
  exact hu
private theorem castReach {a b:ℕ} (h:a=b) (U:VAS a) (z:NVec b):
  (z∘ Fin.cast h)∈ U.ReachSet↔ z∈(h ▸ U:VAS b).ReachSet:=by
 subst b
 exact Iff.rfl
end VASS
theorem zz5k {d:ℕ} {X:Set (NVec d)}
  (h:IsVASSSection X):IsVASSection X:=by
 obtain ⟨e,Q,V,out,rfl⟩:=h
 let dim:=Nat.add_assoc d e V.controlCount
 refine ⟨e+ V.controlCount,(dim ▸ V.encode:VAS (d+(e+ V.controlCount))),
  Fin.append (0:NVec e) (V.atState out),?_⟩
 intro x
 refine (VASS.encodedReach V out (Fin.append x (0:NVec e))).trans ?_
 rw [Fin.append_assoc]
 exact VASS.castReach dim V.encode _
end BvasReach.M4
end
section
namespace BvasReach.M4
open BranchingVAS
variable {d:ℕ}
namespace BoundedDepth
noncomputable def seeds (b:Bvas d):List (NVec d):=
 (zz8d b).toFinset.toList
noncomputable def base (b:Bvas d):VASS Unit (d+0):=
 {states:=inferInstance
  init:=(seeds b).map fun x=>((),x)
  edges:=b.unaryRules.map fun r=>⟨(),r,()⟩ }
private theorem bdB1_tree_iff {b:Bvas d} {k:ℕ} {x:NVec d}:
    x∈ DepthReach b k ↔
      ∃ p:Derivation b x,LeavesIn (Initial b) p.src∧ p.branchDepth≤ k:=by
  constructor
  · rintro ⟨⟨⟨w,p⟩,hi⟩,ht,hd⟩
    change w=x at ht
    subst x
    exact ⟨p,hi,hd⟩
  · rintro ⟨p,hi,hd⟩
    exact ⟨⟨⟨x,p⟩,hi⟩,rfl,hd⟩
private theorem zz7m {b:Bvas d} {k:ℕ} {x:NVec d}
  (hx:x∈ Initial b):x∈ DepthReach b k:=by
 exact bdB1_tree_iff.mpr
  ⟨.leaf x,(zz01 (Initial b) x).mpr hx,Nat.zero_le k⟩
private theorem bdB1_replay {b:Bvas d} {k:ℕ} {y x:NVec d}
    (hy:y∈ DepthReach b k) (h:VAS.CanReach b.unaryRules y x):
    x∈ DepthReach b k:=by
  change Relation.ReflTransGen (VAS.Step b.unaryRules) y x at h
  induction h with
  | refl=>exact hy
  | tail _ hstep ih =>
    obtain ⟨r,hr,hw⟩:=hstep
    obtain ⟨p,hi,hd⟩:=bdB1_tree_iff.mp ih
    exact bdB1_tree_iff.mpr ⟨.unary r hr p hw,hi,hd⟩
private theorem bdB1_base_init {b:Bvas d} {s:Unit× NVec d}:
  s∈(base b).init↔ ∃ y∈ Initial b,((),y)=s:=by
 classical
 change s∈(seeds b).map (fun y=>((),y))↔ _
 simp only [List.mem_map,seeds,Finset.mem_toList,Set.Finite.mem_toFinset]
private theorem bdB1_base_edge {b:Bvas d} {a:VASSEdge Unit d}:
    a∈(base b).edges ↔
      ∃ r∈ b.unaryRules,(⟨(),r,()⟩:VASSEdge Unit d)=a:=by
  change a∈ b.unaryRules.map (fun r=>(⟨(),r,()⟩:VASSEdge Unit d))↔ _
  exact List.mem_map
private theorem zza0 {b:Bvas d} {x:NVec d}
    (p:Derivation b x):
    LeavesIn (Initial b) p.src→ p.branchDepth≤0 →
      ((),x)∈(base b).ReachSet:=by
  induction p with
  | leaf c =>
    intro hi _
    have hc:=(zz01 (Initial b) c).mp hi
    exact ⟨((),c),bdB1_base_init.mpr ⟨c,hc,rfl⟩,Relation.ReflTransGen.refl⟩
  | unary r hr p hw ih =>
    intro hi hd
    obtain ⟨s,hs,hpath⟩:=ih hi hd
    refine ⟨s,hs,Relation.ReflTransGen.tail hpath ?_⟩
    exact ⟨⟨(),r,()⟩,bdB1_base_edge.mpr ⟨r,hr,rfl⟩,rfl,rfl,hw⟩
  | binary r hr p q hw ihp ihq =>
    intro _ hd
    change (max p.branchDepth q.branchDepth).succ≤0 at hd
    omega
private theorem zz6u {b:Bvas d} {s t:Unit× NVec d}
    (h:(base b).CanReach s t):VAS.CanReach b.unaryRules s.2 t.2:=by
  change Relation.ReflTransGen (base b).Step s t at h
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨a,ha,_,_,hw⟩:=hstep
    obtain ⟨r,hr,rfl⟩:=bdB1_base_edge.mp ha
    exact Relation.ReflTransGen.tail ih ⟨r,hr,hw⟩
theorem base_slice (b:Bvas d):
  DepthReach b 0=(base b).slice (d:=d) (e:=0) ():=by
 apply Set.ext
 intro x
 change x∈ DepthReach b 0 ↔
  ((),Fin.append x (0:NVec 0))∈(base b).ReachSet
 have hpad:Fin.append x (0:NVec 0)=x:=by
  funext i
  exact Fin.append_left x (0:NVec 0) i
 rw [hpad]
 constructor
 ·intro hx
  obtain ⟨p,hi,hd⟩:=bdB1_tree_iff.mp hx
  exact zza0 p hi hd
 ·rintro ⟨s,hs,hpath⟩
  obtain ⟨y,hy,rfl⟩:=bdB1_base_init.mp hs
  exact bdB1_replay (zz7m hy) (zz6u hpath)
def SucSeed (b:Bvas d) (k:ℕ) (y:NVec d):Prop:=
  y∈ Initial b ∨
    ∃ r∈ b.binaryRules,∃ u∈ DepthReach b k,∃ v∈ DepthReach b k,
      natToInt y=natToInt u+ natToInt v+ r
private theorem bdB1_strip_succ {b:Bvas d} (k:ℕ) {x:NVec d}
    (p:Derivation b x):
    LeavesIn (Initial b) p.src→ p.branchDepth≤ k+1 →
      ∃ y:NVec d,SucSeed b k y∧ VAS.CanReach b.unaryRules y x:=by
  induction p with
  | leaf c =>
    intro hi _
    exact ⟨c,Or.inl ((zz01 (Initial b) c).mp hi),
      Relation.ReflTransGen.refl⟩
  | unary r hr p hw ih =>
    intro hi hd
    obtain ⟨y,hy,hpath⟩:=ih hi hd
    exact ⟨y,hy,Relation.ReflTransGen.tail hpath ⟨r,hr,hw⟩⟩
  | @binary u v w r hr p q hw _ _ =>
    intro hi hd
    obtain ⟨hp,hq⟩:=(zz00 (Initial b) p.src q.src).mp hi
    have hm:max p.branchDepth q.branchDepth≤ k:=
      Nat.le_of_succ_le_succ hd
    have hu:u∈ DepthReach b k:=
      bdB1_tree_iff.mpr ⟨p,hp,le_trans (le_max_left _ _) hm⟩
    have hv:v∈ DepthReach b k:=
      bdB1_tree_iff.mpr ⟨q,hq,le_trans (le_max_right _ _) hm⟩
    exact ⟨w,Or.inr ⟨r,hr,u,hu,v,hv,hw⟩,Relation.ReflTransGen.refl⟩
theorem zz8u (b:Bvas d) (k:ℕ) (x:NVec d):
    x∈ DepthReach b (k+1) ↔
      ∃ y:NVec d,SucSeed b k y∧ VAS.CanReach b.unaryRules y x:=by
  constructor
  · intro hx
    obtain ⟨p,hi,hd⟩:=bdB1_tree_iff.mp hx
    exact bdB1_strip_succ k p hi hd
  · rintro ⟨y,hy,hpath⟩
    refine bdB1_replay ?_ hpath
    rcases hy with hi | ⟨r,hr,u,hu,v,hv,hw⟩
    · exact zz7m hi
    · obtain ⟨p,hp,hdp⟩:=bdB1_tree_iff.mp hu
      obtain ⟨q,hq,hdq⟩:=bdB1_tree_iff.mp hv
      exact bdB1_tree_iff.mpr
        ⟨.binary r hr p q hw,
          (zz00 (Initial b) p.src q.src).mpr ⟨hp,hq⟩,
          Nat.succ_le_succ (max_le hdp hdq)⟩
abbrev SucState (b:Bvas d) (Q:Type):=
 Option (Fin b.binaryRules.length× VASS.DeltaState Q)
noncomputable def succNet {e:ℕ} {Q:Type}
  (b:Bvas d) (V:VASS Q (d+ e)) (out:Q):
  VASS (SucState b Q) (d+ VASS.CopySpace d e):=by
 letI:Fintype Q:=V.states
 exact VASS.joinAtOutput
  (fun i:Fin b.binaryRules.length =>
   VASS.binaryDelta V out (b.binaryRules.get i))
  (fun _=>VASS.deltaOut Q) (seeds b) b.unaryRules
theorem succNet_slice {e:ℕ} {Q:Type}
    (b:Bvas d) (k:ℕ) (V:VASS Q (d+ e)) (out:Q)
    (hV:DepthReach b k=V.slice out):
    DepthReach b (k+1) =
      (succNet b V out).slice (d:=d) (e:=VASS.CopySpace d e) none:=by
  classical
  letI:Fintype Q:=V.states
  let component (i:Fin b.binaryRules.length):=
    VASS.binaryDelta V out (b.binaryRules.get i)
  have hseed (y:NVec d):
      SucSeed b k y ↔
        y∈ seeds b∨ ∃ i,y∈(component i).slice
          (d:=d) (e:=VASS.CopySpace d e) (VASS.deltaOut Q):=by
    unfold SucSeed
    rw [hV]
    apply or_congr
    · simp [seeds]
    · simp only [component,VASS.zz7b]
      constructor
      · rintro ⟨r,hr,hchildren⟩
        obtain ⟨i,hi⟩:=List.get_of_mem hr
        exact ⟨i,by simpa only [hi] using hchildren⟩
      · rintro ⟨i,hchildren⟩
        exact ⟨b.binaryRules.get i,List.get_mem b.binaryRules i,hchildren⟩
  apply Set.ext
  intro x
  simp only [zz8u b k x,hseed]
  exact (VASS.zz6m (d:=d) (e:=VASS.CopySpace d e)
    component (fun _=>VASS.deltaOut Q) (seeds b) b.unaryRules x).symm
end BoundedDepth
theorem zz49 (b:Bvas d) (k:ℕ):
    IsVASSSection (DepthReach b k):=by
  induction k with
  | zero =>
    exact ⟨0,Unit,BoundedDepth.base b,(),BoundedDepth.base_slice b⟩
  | succ k ih =>
    obtain ⟨e,Q,V,out,hV⟩:=ih
    exact ⟨VASS.CopySpace d e,BoundedDepth.SucState b Q,
      BoundedDepth.succNet b V out,none,BoundedDepth.succNet_slice b k V out hV⟩
theorem zz4u (b:Bvas d) (k:ℕ):
  IsVASSection (DepthReach b k):=
 zz5k (zz49 b k)
end BvasReach.M4
end
section
namespace BvasReach.M4
open BranchingVAS
variable {d:ℕ}
theorem zz66 (b:Bvas d):IsVASSection (ReachSet b):=by
 obtain ⟨F,k,_,h⟩:=zz3a b
 rw [h]
 exact zz4u (extendByReachable b F) k
end BvasReach.M4
end
section
namespace BvasReach.M4
open BranchingVAS
variable {d:ℕ}
def ReachIntersectionGeometry (b:Bvas d):Prop:=
  ∀ S:Set (NVec d),IsSemilinearSet S →
    AlmostSemilinear (zImage (ReachSet b∩ S))
theorem zz2e (b:Bvas d):
  ReachIntersectionGeometry b:=
 fun S hS=>zz36 vasGeometry (zz66 b) S hS
end BvasReach.M4
end
section
namespace BvasReach.M4
open BranchingVAS
open scoped Pointwise
variable {d:ℕ} {b:Bvas d}
private theorem splitPair {m n:ℕ} {α:Type*} (w:Fin (m+ n)→ α):
  ∃ x y,w=Fin.append (m:=m) (n:=n) x y:=
 ⟨_,_,Fin.append_castAdd_natAdd.symm⟩
private theorem pair_eq {α:Type*} {x y u v:Fin d→ α}:
  Fin.append x y=Fin.append u v↔ x=u∧ y=v:=by
 constructor
 ·intro h
  exact ⟨funext fun i=>by simpa only [Fin.append_left] using congrFun h (Fin.castAdd d i),
   funext fun i=>by simpa only [Fin.append_right] using congrFun h (Fin.natAdd d i)⟩
 ·rintro ⟨rfl,rfl⟩
  rfl
private theorem pair_add {α:Type*} [Add α] (x y u v:Fin d→ α):
  Fin.append x y+ Fin.append u v=Fin.append (x+ u) (y+ v):=by
 funext i
 refine Fin.addCases ?_ ?_ i <;> intro j <;>
  simp only [Pi.add_apply,Fin.append_left,Fin.append_right]
private theorem pair_cast (x y:NVec d):
  toZ (Fin.append x y)=Fin.append (toZ x) (toZ y):=by
 funext i
 change ((Fin.append x y i:ℕ):ℤ)=_
 refine Fin.addCases ?_ ?_ i <;> intro j <;>
  simp only [Fin.append_left,Fin.append_right] <;> rfl
private abbrev tag {α:Type*} (a t:α) (v:Fin d→ α):Fin (d+2)→ α:=
 Fin.cons a (Fin.cons t v)
private theorem tag_add {α:Type*} [Add α] (a t s k:α) (u v:Fin d→ α):
  tag a t u+ tag s k v=tag (a+ s) (t+ k) (u+ v):=by
 funext i
 refine Fin.cases rfl (fun j=>?_) i
 exact Fin.cases rfl (fun _=>rfl) j
private theorem tag_cast (a t:ℕ) (u:NVec d):
  toZ (tag a t u)=tag (a:ℤ) (t:ℤ) (toZ u):=by
 funext i
 refine Fin.cases rfl (fun j=>?_) i
 exact Fin.cases rfl (fun _=>rfl) j
private abbrev mcell {α:Type*} (a t:α) (x y:Fin d→ α):=
 tag a t (Fin.append x y)
private theorem parts (v:NVec (d+ d+2)):
  ∃ (a t:ℕ) (x y:NVec d),v=mcell a t x y:=by
 obtain ⟨x,y,h⟩:=splitPair (m:=d) (n:=d) (Fin.tail (Fin.tail v))
 exact ⟨v 0,(Fin.tail v) 0,x,y,by simp only [mcell,tag,← h,Fin.cons_self_tail]⟩
private theorem cell_eq {α:Type*} {a t s k:α} {x y u v:Fin d→ α}:
  mcell a t x y=mcell s k u v↔ a=s∧ t=k∧ x=u∧ y=v:=by
 simp only [mcell,tag,Fin.cons_inj,pair_eq]
private theorem cell_cast (a t:ℕ) (x y:NVec d):
  toZ (mcell a t x y)=mcell (a:ℤ) (t:ℤ) (toZ x) (toZ y):=by
 simp only [mcell,tag_cast,pair_cast]
private theorem cell_add {α:Type*} [Add α] (a t s k:α) (x y u v:Fin d→ α):
  mcell a t x y+ mcell s k u v=mcell (a+ s) (t+ k) (x+ u) (y+ v):=by
 simp only [mcell,tag_add,pair_add]
private theorem castZero:toZ (0:NVec d)=0:=rfl
private def ordinary (r:ZVec d):=mcell 0 0 0 r
private def moves (d:ℕ):List (ℤ× NVec d):=
 (1,0) :: List.ofFn fun i:Fin d=>(-1,Pi.single i 1)
private def move (p:ℤ× NVec d):=mcell p.1 (-p.1) (toZ p.2) (toZ p.2)
private def marked (b:Bvas d):Bvas (d+ d+2):=
 Bvas.mk (mcell 1 0 (0:ZVec d) 0 :: b.1.map ordinary)
  (b.unaryRules.map ordinary ++(moves d).map move) (b.binaryRules.map ordinary)
private abbrev Seen (b:Bvas d) (a t:ℕ) (x y:NVec d):=
 mcell a t x y∈ ReachSet (marked b)
private theorem runUnary {v w:NVec d} {r:ZVec d} (hr:r∈ b.unaryRules)
  (hv:v∈ ReachSet b) (e:toZ w=toZ v+ r):w∈ ReachSet b:=by
 obtain ⟨p,hp⟩:=hv
 exact ⟨.unary r hr p e,hp⟩
private theorem runBinary {u v w:NVec d} {r:ZVec d} (hr:r∈ b.binaryRules)
  (hu:u∈ ReachSet b) (hv:v∈ ReachSet b)
  (e:toZ w=toZ u+ toZ v+ r):w∈ ReachSet b:=by
 obtain ⟨p,hp⟩:=hu
 obtain ⟨q,hq⟩:=hv
 exact ⟨.binary r hr p q e,(zz00 _ _ _).mpr ⟨hp,hq⟩⟩
private theorem liftUnary {a t:ℕ} {x v w:NVec d} {r:ZVec d}
  (hr:r∈ b.unaryRules) (hv:Seen b a t x v) (e:toZ w=toZ v+ r):
  Seen b a t x w:=by
 apply runUnary (r:=ordinary r) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨r,hr,rfl⟩))) hv
 simp only [ordinary,cell_cast,cell_add,add_zero,e]
private theorem liftBinary {a t s k:ℕ} {x u y v w:NVec d} {r:ZVec d}
  (hr:r∈ b.binaryRules) (hu:Seen b a t x u) (hv:Seen b s k y v)
  (e:toZ w=toZ u+ toZ v+ r):Seen b (a+ s) (t+ k) (x+ y) w:=by
 apply runBinary (r:=ordinary r) (List.mem_map.mpr ⟨r,hr,rfl⟩) hu hv
 simp only [ordinary,cell_cast,cell_add,add_zero,Nat.cast_add,toZ_add,e]
private theorem liftPlain {v:NVec d} (p:Derivation b v):
    LeavesIn (Initial b) p.src→ Seen b 0 0 0 v:=by
  induction p with
  | leaf c =>
    intro h
    have hc:toZ c∈ b.1:=(zz01 _ c).mp h
    apply zz04
    apply List.mem_cons.mpr
    exact .inr (List.mem_map.mpr ⟨toZ c,hc,by simp [ordinary,cell_cast,castZero]⟩)
  | unary r hr p e ih=>exact fun h=>liftUnary hr (ih h) e
  | binary r hr p q e ih jh =>
    intro h
    obtain ⟨hp,hq⟩:=(zz00 _ p.src q.src).mp h
    simpa only [zero_add] using liftBinary hr (ih hp) (jh hq) e
private theorem switchSeen {a t a' t':ℕ} {s:ℤ} {u x y:NVec d}
  (hm:(s,u)∈ moves d) (h:Seen b a t x y)
  (ha:(a':ℤ)=a+ s) (ht:(t':ℤ)=t+ -s):
  Seen b a' t' (x+ u) (y+ u):=by
 apply runUnary (r:=move (s,u)) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,hm,rfl⟩))) h
 simp only [move,cell_cast,cell_add,toZ_add,ha,ht]
private theorem diagonal (b:Bvas d) (x:NVec d):Seen b 1 0 x x:=by
 let P (v:NVec d):=Seen b 1 0 v v
 have seed:P 0:=by
  apply zz04
  apply List.mem_cons.mpr
  exact .inl (by simp only [cell_cast,Nat.cast_one,Nat.cast_zero,castZero])
 let S:AddSubmonoid (NVec d):=
  {carrier:={u | ∀ v,P v→ P (v+ u)}
   zero_mem':=fun v h=>by simpa using h
   add_mem':=fun {u w} hu hw v h=>by simpa only [add_assoc] using hw _ (hu v h) }
 have step (i:Fin d):Pi.single i 1∈ S:=by
  intro v hv
  let u:NVec d:=Pi.single i 1
  have h:Seen b 0 1 (v+ u) (v+ u):=
   switchSeen (s := -1) (List.mem_cons.mpr (.inr (List.mem_ofFn.mpr ⟨i,rfl⟩)))
    hv (by decide) (by decide)
  simpa only [add_zero] using switchSeen (a':=1) (t':=0) (u:=0) (s:=1)
   (List.mem_cons.mpr (.inl rfl)) h (by decide) (by decide)
 have hx:x∈ S:=by
  rw [pi_eq_sum_univ' x]
  exact S.sum_mem fun i _=>S.nsmul_mem (step i) _
 simpa only [zero_add] using (show P (0+ x) from hx 0 seed)
private theorem liftHole {x y:NVec d} (C:Context b x y):
    C.SideIn (Initial b)→ Seen b 1 0 x y:=by
  induction C with
  | hole=>exact fun _=>diagonal b _
  | unary r hr C e ih=>exact fun h=>liftUnary hr (ih h) e
  | left r hr C q e ih =>
    intro h
    simpa only [add_zero] using liftBinary hr (ih h.1) (liftPlain q h.2) e
  | right r hr p C e ih =>
    intro h
    simpa only [zero_add] using liftBinary hr (liftPlain p h.1) (ih h.2) e
private def Reads (b:Bvas d) (mass:ℕ) (x y:NVec d):=
 (mass=0→ x=0∧ y∈ ReachSet b) ∧
 (mass=1→ ∃ C:Context b x y,C.SideIn (Initial b))
private theorem zz5g {x y z:NVec d} (h:toZ x=toZ y+ toZ z):
  x=y+ z:=toZ_injective (h.trans (toZ_add _ _).symm)
private theorem decode {w:NVec (d+ d+2)} (p:Derivation (marked b) w):
    LeavesIn (Initial (marked b)) p.src →
      ∀ a t x y,w=mcell a t x y→ Reads b (a+ t) x y:=by
  induction p with
  | leaf w =>
    intro hp a t x y ew
    have hi:toZ w∈(marked b).1:=(zz01 _ w).mp hp
    rw [ew,cell_cast] at hi
    rcases List.mem_cons.mp hi with h | h
    · obtain ⟨ha,ht,hx,hy⟩:=cell_eq.mp h
      obtain rfl:x=y:=toZ_injective (hx.trans hy.symm)
      exact ⟨fun h=>by omega,fun _=>contextReach_iff_context.mp (zz5z _)⟩
    · obtain ⟨r,hr,he⟩:=List.mem_map.mp h
      obtain ⟨ha,ht,hx,hy⟩:=cell_eq.mp he.symm
      have hy':y∈ Initial b:=by change toZ y∈ b.1; rwa [hy]
      exact ⟨fun _=>⟨toZ_injective (hx.trans castZero.symm),zz04 hy'⟩,
        fun h=>by omega⟩
  | @unary v w r hr p e ih =>
    intro hp a t x y ew
    obtain ⟨c,k,u,v',ev⟩:=parts v
    have H:=ih hp c k u v' ev
    simp only [ew,ev,cell_cast] at e
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hr
      simp only [ordinary,cell_add,add_zero,cell_eq] at e
      obtain ⟨ha,ht,hx,hy⟩:=e
      obtain rfl:x=u:=toZ_injective hx
      constructor
      · intro h
        obtain ⟨hz,hv⟩:=H.1 (by omega)
        exact ⟨hz,runUnary hs hv hy⟩
      · intro h
        obtain ⟨C,hC⟩:=H.2 (by omega)
        exact ⟨.unary s hs C hy,hC⟩
    · obtain ⟨⟨s,n⟩,hm,rfl⟩:=List.mem_map.mp hr
      have sign:s=1∨ s = -1:=by
        rcases List.mem_cons.mp hm with he | he
        · exact .inl (congrArg Prod.fst he)
        · obtain ⟨i,he⟩:=List.mem_ofFn.mp he
          exact .inr (congrArg Prod.fst he.symm)
      simp only [move,cell_add,cell_eq] at e
      obtain ⟨ha,ht,hx,hy⟩:=e
      rw [zz5g hx,zz5g hy]
      constructor
      · intro h
        rcases sign with h' | h' <;> omega
      · intro h
        obtain ⟨C,hC⟩:=H.2 (by omega)
        exact ⟨C.raise n,(C.zz1t _ _).mpr hC⟩
  | @binary u v w r hr p q e ih jh =>
    intro hpq a t x y ew
    obtain ⟨hp,hq⟩:=(zz00 _ p.src q.src).mp hpq
    obtain ⟨c,k,x₁,y₁,eu⟩:=parts u
    obtain ⟨s,l,x₂,y₂,ev⟩:=parts v
    have H:=ih hp c k x₁ y₁ eu
    have K:=jh hq s l x₂ y₂ ev
    obtain ⟨r₀,hr₀,rfl⟩:=List.mem_map.mp hr
    simp only [ew,eu,ev,cell_cast,ordinary,cell_add,add_zero,cell_eq] at e
    obtain ⟨ha,ht,hx,hy⟩:=e
    rw [zz5g hx]
    constructor
    · intro h
      obtain ⟨h₁,hv₁⟩:=H.1 (by omega)
      obtain ⟨h₂,hv₂⟩:=K.1 (by omega)
      exact ⟨by simp [h₁,h₂],runBinary hr₀ hv₁ hv₂ hy⟩
    · intro h
      by_cases hm:c+ k=1
      · obtain ⟨C,hC⟩:=H.2 hm
        obtain ⟨h₂,q',hq'⟩:=K.1 (by omega)
        rw [h₂,add_zero]
        exact ⟨.left r₀ hr₀ C q' hy,hC,hq'⟩
      · obtain ⟨h₁,p',hp'⟩:=H.1 (by omega)
        obtain ⟨C,hC⟩:=K.2 (by omega)
        rw [h₁,zero_add]
        exact ⟨.right r₀ hr₀ p' C hy,hp',hC⟩
private theorem zz8b (b:Bvas d) (x y:NVec d):
  Seen b 1 0 x y↔ ContextReach b x y:=by
 rw [contextReach_iff_context]
 constructor
 ·rintro ⟨p,hp⟩
  exact (decode p hp _ _ _ _ rfl).2 rfl
 ·rintro ⟨C,hC⟩
  exact liftHole C hC
private theorem zza8 {x y:NVec d} (h:ContextReach b x y) (a:NVec d):
  ContextReach b (x+ a) (y+ a):=by
 obtain ⟨C,hC⟩:=contextReach_iff_context.mp h
 exact contextReach_iff_context.mpr ⟨C.raise a,(C.zz1t _ _).mpr hC⟩
def Transformer (b:Bvas d) (c:NVec d):AddSubmonoid (ZVec (d+ d)) where
 carrier:={z | ∃ x y:NVec d,z=Fin.append (natToInt x) (natToInt y) ∧
  ContextReach b (c+ x) (c+ y)}
 zero_mem':=by
  refine ⟨0,0,?_,zz5z _⟩
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;>
   simp only [zz68,Fin.append_left,Fin.append_right,Pi.zero_apply]
 add_mem':=by
  rintro _ _ ⟨x,y,rfl,h⟩ ⟨u,v,rfl,k⟩
  refine ⟨x+ u,y+ v,by rw [pair_add,zz0g,zz0g],?_⟩
  apply zz9e (y:=c+ y+ u)
  ·simpa only [add_assoc] using zza8 h u
  ·simpa only [add_assoc,add_comm,add_left_comm] using zza8 k y
theorem transformer_asymptoticallyDefinable (b:Bvas d) (c:NVec d):
  AsymptoticallyDefinable (Transformer b c):=by
 let k:=Fin.append c c
 let f:NVec (d+ d) →+ NVec (d+ d+2):=
  {toFun:=tag 0 0
   map_zero':=by
    funext i
    refine Fin.cases rfl (fun j=>?_) i
    exact Fin.cases rfl (fun _=>rfl) j
   map_add':=fun u v=>by simp only [tag_add,zero_add] }
 let S:=(fun v:NVec (d+ d)=>tag 1 0 (k+ v)) '' Set.univ
 have hS:IsSemilinearSet S:=by
  have hs:=IsSemilinearSet.vadd (tag 1 0 k) (IsSemilinearSet.univ.image f)
  change IsSemilinearSet ((fun u=>tag 1 0 k+ u) '' (f '' Set.univ)) at hs
  have hf (v):tag 1 0 k+ f v=tag 1 0 (k+ v):=by
   change tag 1 0 k+ tag 0 0 v=_
   rw [tag_add,add_zero,add_zero]
  simpa only [S,Set.image_image,Function.comp_def,hf] using hs
 let proj:ZVec (d+ d+2) →+ ZVec (d+ d):=
  {toFun:=fun w i=>w i.succ.succ
   map_zero':=rfl
   map_add':=fun _ _=>rfl }
 have out (v:NVec (d+ d)):
   -toZ k+ proj (toZ (tag 1 0 (k+ v)))=toZ v:=by
  change -toZ k+ toZ (k+ v)=_
  rw [toZ_add]
  abel
 have hs:=((zz2e (marked b) S hS).zz2m proj).translate
  (-toZ k)
 apply zz0u
 suffices he:(Transformer b c:Set _)=(fun z => -toZ k+ z) ''
   (proj '' zImage (ReachSet (marked b)∩ S)) by rw [he]; exact hs
 ext z
 constructor
 ·rintro ⟨x,y,rfl,h⟩
  have hv:tag 1 0 (k+ Fin.append x y)∈ ReachSet (marked b):=by
   rw [show k+ Fin.append x y=_ from pair_add c c x y]
   exact (zz8b b _ _).mpr h
  exact ⟨_,⟨_,⟨_,⟨hv,Fin.append x y,trivial,rfl⟩,rfl⟩,rfl⟩,
   (out _).trans (pair_cast x y)⟩
 ·rintro ⟨_,⟨_,⟨_,⟨hw,v,_,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  obtain ⟨x,y,rfl⟩:=splitPair (m:=d) (n:=d) v
  exact ⟨x,y,(out _).trans (pair_cast x y),(zz8b b _ _).mp
   (by simpa only [k,pair_add] using hw)⟩
private theorem balance {a p q s:ZVec d} (h:a+ s=p+ q):s - p=q - a:=by
 calc
  s - p=(a+ s) - p - a:=by abel
  _=_:=by rw [h]; abel
def runPeriods (r:IRun b):AddSubmonoid (ZVec d) where
 carrier:={z | ∃ s:IRun b,RunEmb r.val s.val∧ z=toZ s.tgt - toZ r.tgt}
 zero_mem':=⟨r,zz1u r,(sub_self _).symm⟩
 add_mem':=by
  rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
  obtain ⟨s,hs,_,h,_⟩:=zz1r (ρ:=r) (α:=p) (β:=q) hp hq
  refine ⟨s,zza6 hp hs,?_⟩
  change toZ r.tgt+ toZ s.tgt=toZ p.tgt+ toZ q.tgt at h
  rw [← balance h]
  abel
private theorem gain_eq {n x y:NVec d}:
  toZ n=toZ y - toZ x↔ y=x+ n:=by
 constructor
 ·intro h
  apply toZ_injective
  rw [toZ_add,h]
  abel
 ·rintro rfl
  rw [toZ_add]
  abel
private theorem realized (r:IRun b) {z:ZVec d} (h:z∈ runPeriods r):
    ∃ (n:NVec d) (p:Derivation b (r.tgt+ n)),LeavesIn (Initial b) p.src ∧
      RunEmb r.val ⟨_,p⟩∧ z=toZ n:=by
  obtain ⟨⟨⟨v,p⟩,hp⟩,he,hz⟩:=h
  obtain ⟨n,rfl⟩:=exists_add_of_le (show r.tgt≤ v from he.tgt_le)
  exact ⟨n,p,hp,he,hz.trans (gain_eq.mpr rfl).symm⟩
private theorem viaRoot (ρ:IRun b) {P:AddSubmonoid (ZVec d)}
  (hP:AsymptoticallyDefinable P)
  (root:∀ a,a∈ P↔ ∃ s:IRun b,RootMatch RunEmb ρ.val s.val ∧
   a=toZ s.tgt - toZ ρ.tgt):AsymptoticallyDefinable (runPeriods ρ):=by
 apply zz0z P (Transformer b ρ.tgt) (runPeriods ρ)
  hP (transformer_asymptoticallyDefinable b ρ.tgt)
 intro z
 constructor
 ·rintro ⟨s,he,rfl⟩
  obtain ⟨_,k,⟨C,hC⟩,hm⟩:=(runEmb_iff ρ.val s.val).mp he
  have hp:LeavesIn (Initial b) (C.plug k.2).src:=by rw [hC]; exact s.property
  have hk:Initialized k:=by
   intro v hv
   apply hp v
   have h:v∈ C.before ++ k.2.src ++ C.after:=
    List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hv)))
   convert h using 1
   exact Context.src_plug C k.2
  obtain ⟨u,hu⟩:=exists_add_of_le hm.tgt_le
  obtain ⟨v,hv⟩:=exists_add_of_le he.tgt_le
  have eu:k.tgt=ρ.tgt+ u:=hu
  have ev:s.tgt=ρ.tgt+ v:=hv
  refine ⟨toZ u,(root _).mpr ⟨⟨k,hk⟩,hm,gain_eq.mpr eu⟩,u,v,?_,?_⟩
  ·rw [← gain_eq.mpr ev]
   rfl
  ·rw [← eu,← ev]
   exact contextReach_iff_context.mpr ⟨C,C.zz0f _ hp⟩
 ·rintro ⟨a,ha,u,v,ep,hc⟩
  obtain ⟨eu,ev⟩:=pair_eq.mp ep
  obtain ⟨⟨⟨k,p⟩,hk⟩,hm,h⟩:=(root _).mp ha
  obtain rfl:k=ρ.tgt+ u:=gain_eq.mp (eu.symm.trans h)
  obtain ⟨C,hC⟩:=contextReach_iff_context.mp hc
  let s:IRun b:=⟨⟨_,C.plug p⟩,C.zz2p hC p hk⟩
  have sub:Subrun (⟨_,p⟩:Run b) s.val:=⟨C,rfl⟩
  exact ⟨s,zz3t (zz08 hm) sub (le_self_add),
   ev.trans (gain_eq.mpr rfl)⟩
private theorem unaryGain {x y X Y r:ZVec d} (h:y=x+ r) (k:Y=X+ r):
  Y - y=X - x:=by rw [h,k]; abel
private theorem binaryGain {x y z X Y Z r:ZVec d}
  (h:z=x+ y+ r) (k:Z=X+ Y+ r):
  (X - x)+(Y - y)=Z - z:=by rw [h,k]; abel
private theorem periodsDef (r:IRun b):AsymptoticallyDefinable (runPeriods r):=by
  rcases r with ⟨⟨x,p⟩,hp⟩
  revert hp
  induction p with
  | leaf c =>
    intro hp
    let f:ZVec (d+ d) →+ ZVec d:=0
    let P:=(Transformer b c).map f
    apply viaRoot _ (P:=P) (zz0q (transformer_asymptoticallyDefinable b c) f)
    intro a
    constructor
    · rintro ⟨_,_,rfl⟩
      exact ⟨⟨⟨c, .leaf c⟩,hp⟩, .leaf c,(sub_self _).symm⟩
    · rintro ⟨⟨s,hs⟩,hm,ha⟩
      cases hm
      change a=toZ c - toZ c at ha
      rw [ha,sub_self]
      exact P.zero_mem
  | @unary x y r hr p hy ih =>
    intro hp
    let t:IRun b:=⟨⟨x,p⟩,hp⟩
    apply viaRoot _ (P:=runPeriods t) (ih hp)
    intro a
    constructor
    · intro ha
      obtain ⟨u,q,hq,he,rfl⟩:=realized t ha
      exact ⟨⟨⟨y+ u, .unary r hr q (zz5f hy u)⟩,hq⟩,
        .unary (le_self_add) he,gain_eq.mpr rfl⟩
    · rintro ⟨⟨s,hs⟩,hm,ha⟩
      cases hm with
      | unary ht he =>
        refine ⟨⟨⟨_,_⟩,?_⟩,he,?_⟩
        · exact hs
        · exact ha.trans (unaryGain hy (by assumption))
  | @binary x y z r hr p q hz ih jh =>
    intro h
    obtain ⟨hp,hq⟩:=(zz00 _ p.src q.src).mp h
    let s:IRun b:=⟨⟨x,p⟩,hp⟩
    let t:IRun b:=⟨⟨y,q⟩,hq⟩
    apply viaRoot _ (P:=runPeriods s ⊔ runPeriods t)
      (zz4a (ih hp) (jh hq))
    intro a
    rw [AddSubmonoid.mem_sup]
    constructor
    · rintro ⟨a₁,h₁,a₂,h₂,rfl⟩
      obtain ⟨u,p',hp',he,rfl⟩:=realized s h₁
      obtain ⟨v,q',hq',hf,rfl⟩:=realized t h₂
      exact ⟨⟨⟨z+(u+ v), .binary r hr p' q' (zz4n hz u v)⟩,
        (zz00 _ _ _).mpr ⟨hp',hq'⟩⟩, .binary (le_self_add) he hf,
        (toZ_add u v).symm.trans (gain_eq.mpr rfl)⟩
    · rintro ⟨⟨w,hw⟩,hm,ha⟩
      cases hm with
      | binary ht he hf =>
        obtain ⟨hp',hq'⟩:=(zz00 _ _ _).mp hw
        exact ⟨_,⟨⟨⟨_,_⟩,hp'⟩,he,rfl⟩,_,⟨⟨⟨_,_⟩,hq'⟩,hf,rfl⟩,
          (binaryGain hz (by assumption)).trans ha.symm⟩
structure DirectedIRun (b:Bvas d) where
 base:IRun b
 cone:RatCone d
 cone_fg:cone.FG
 cone_nonneg:∀ x∈ cone,0≤ x
def DirectedIRun.concretization (w:DirectedIRun b):Set (IRun b):=
 {r | IRunEmb w.base r∧ zToQ (toZ r.tgt - toZ w.base.tgt)∈ w.cone}
def DirectedIRun.periods (w:DirectedIRun b):AddSubmonoid (ZVec d):=
 runPeriods w.base ⊓ w.cone.toAddSubmonoid.comap zToQ
def DirectedIRun.linearPeriods (w:DirectedIRun b):AddSubmonoid (ZVec d):=
 closedLin w.periods
def linearPeriodsNat (w:DirectedIRun b):AddSubmonoid (NVec d):=
 w.linearPeriods.comap natToInt
def directedTargets (w:DirectedIRun b):Set (NVec d):=
 IRun.tgt '' w.concretization
def linearEnvelope (w:DirectedIRun b):Set (NVec d):=
 {w.base.tgt}+(linearPeriodsNat w:Set (NVec d))
def DirectedEdge (u v:DirectedIRun b):Prop:=
 ∃ α∈ u.concretization,∃ β∈ v.concretization,Subrun α.val β.val
def rebase (w:DirectedIRun b) (r:IRun b):DirectedIRun b:=
 {w with base:=r }
theorem zz53 (w:DirectedIRun b):
  directedTargets w={w.base.tgt}+(w.periods.comap natToInt:Set (NVec d)):=by
 ext y
 constructor
 ·rintro ⟨r,⟨he,hc⟩,rfl⟩
  obtain ⟨n,hn⟩:=exists_add_of_le (show w.base.tgt≤ r.tgt from he.1)
  refine ⟨_,rfl,n,?_,hn.symm⟩
  change toZ n∈ w.periods
  rw [gain_eq.mpr hn]
  exact ⟨⟨r,he,rfl⟩,hc⟩
 ·rintro ⟨a,ha,n,⟨⟨r,he,hd⟩,hc⟩,rfl⟩
  obtain rfl:a=w.base.tgt:=ha
  have e:toZ n=toZ r.tgt - toZ w.base.tgt:=hd
  exact ⟨r,⟨he,by rw [← e]; exact hc⟩,gain_eq.mp e⟩
theorem zz0l (w:DirectedIRun b):
  AsymptoticallyDefinable w.periods:=
 zz2o (periodsDef w.base) w.cone_fg
theorem zz1p (w:DirectedIRun b):
  (w.periods.comap natToInt).map natToInt=w.periods ∧
  (linearPeriodsNat w).map natToInt=w.linearPeriods:=by
 have transport (P:AddSubmonoid (ZVec d)) (h:∀ z∈ P,zToQ z∈ w.cone):
   (P.comap natToInt).map natToInt=P:=by
  apply le_antisymm
  ·rintro _ ⟨n,hn,rfl⟩
   exact hn
  ·intro z hz
   have e:natToInt (toN z)=z:=toZ_toN (by
    intro i
    have hi:(0:ℚ)≤(z i:ℚ):=w.cone_nonneg _ (h z hz) i
    exact_mod_cast hi)
   exact ⟨toN z,(show natToInt (toN z)∈ P by rwa [e]),e⟩
 have h:∀ z∈ w.periods,zToQ z∈ w.cone:=fun _ hz=>hz.2
 have H:=closure_minimal (MinkowskiWeylAux.zz0j w.periods w.cone h)
  (zz3i w.cone_fg)
 exact ⟨transport _ h,transport w.linearPeriods fun z hz=>H (((zz0c w.periods z).1 hz).2)⟩
theorem zz21 (w:DirectedIRun b):w.linearPeriods.FG:=
 zzae (zz0l w)
theorem zz1j {u v:DirectedIRun b}
  (h:DirectedEdge u v) (hC:u.cone≤ v.cone):
  u.linearPeriods≤ v.linearPeriods:=by
 obtain ⟨α,⟨hu,_⟩,β,⟨hv,hc⟩,sub⟩:=h
 let z:=toZ β.tgt - toZ v.base.tgt
 apply zz5a (P:=u.periods) (Q:=v.periods) (a:=z)
 rintro _ ⟨s,hs,p,⟨⟨γ,hg,hp⟩,hpc⟩,rfl⟩
 obtain rfl:s=z:=hs
 obtain ⟨δ,hα,_,hb,_⟩:=zz1r (ρ:=u.base) (α:=α) (β:=γ) hu hg
 obtain ⟨ε,hβ,he⟩:=zz5l (α:=α) (β:=β) (α':=δ) sub hα
 refine ⟨⟨ε,zz2q hv hβ,?_⟩,?_⟩
 ·have e:toZ ε.tgt - toZ β.tgt=p:=he.trans ((balance hb).trans hp.symm)
  change (toZ β.tgt - toZ v.base.tgt)+ p=toZ ε.tgt - toZ v.base.tgt
  rw [← e]
  abel
 ·change zToQ (z+ p)∈ v.cone
  rw [map_add]
  exact v.cone.add_mem hc (hC hpc)
theorem directed_rebase {w:DirectedIRun b} {r:IRun b}
  (hr:r∈ w.concretization):
  (rebase w r).concretization⊆ w.concretization ∧
  (rebase w r).periods≤ w.linearPeriods:=by
 constructor
 ·rintro s ⟨hs,hc⟩
  refine ⟨zz2q hr.1 hs,?_⟩
  have e:toZ s.tgt - toZ w.base.tgt =
    (toZ r.tgt - toZ w.base.tgt)+(toZ s.tgt - toZ r.tgt):=by abel
  change zToQ (toZ s.tgt - toZ w.base.tgt)∈ w.cone
  rw [e,map_add]
  exact w.cone.add_mem hr.2 hc
 ·have self:r∈(rebase w r).concretization:=by
   refine ⟨zz1u r,?_⟩
   change zToQ (toZ r.tgt - toZ r.tgt)∈ w.cone
   simp only [sub_self,map_zero,w.cone.zero_mem]
  exact (zz0t (rebase w r).periods).trans
   (zz1j (u:=rebase w r) (v:=w)
    ⟨r,self,r,hr,subrun_refl r.val⟩ le_rfl)
end BvasReach.M4
end
section
namespace BvasReach.M4
open BranchingVAS
open scoped Pointwise
variable {d:ℕ}
def closedLinNat (P:AddSubmonoid (NVec d)):AddSubmonoid (NVec d):=
 (closedLin (P.map natToInt)).comap natToInt
namespace SafeLinAux
private theorem charts {S:Set (NVec d)} (hS:IsSemilinearSet S):
    ∃ (I:Type) (_:Finite I) (a:I→ NVec d) (k:I→ ℕ)
      (D:∀ i,NVec (k i) →+ NVec d),
      ∀ x,x∈ S↔ ∃ i u,a i+ D i u=x:=by
  classical
  obtain ⟨F,hF,rfl⟩:=isSemilinearSet_iff.mp hS
  choose a k D he using fun i : ↥F =>
    isLinearSet_iff_exists_fin_addMonoidHom.mp (hF i.1 i.2)
  refine ⟨↥F,inferInstance,a,k,D,fun x=>⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨s,hs,h⟩:=Set.mem_sUnion.mp hx
    let i : ↥F:=⟨s,hs⟩
    obtain ⟨_,⟨u,rfl⟩,hu⟩:=(he i).le h
    exact ⟨i,u,hu⟩
  · rintro ⟨i,u,rfl⟩
    exact Set.mem_sUnion.mpr ⟨i.1,i.2,(he i).ge ⟨_,⟨u,rfl⟩,rfl⟩⟩
private theorem oneFiber {I X:Type} [Finite I] {F:I→ Type}
  {s:ℕ→ X} {R:(i:I)→ F i→ X→ Prop}
  (h:∀ n,∃ i u,R i u (s n)):
  ∃ (g:ℕ ↪o ℕ) (i:I) (u:ℕ→ F i),∀ n,R i (u n) (s (g n)):=by
 classical
 choose i u hu using h
 obtain ⟨g,hg⟩:=(Finite.wellQuasiOrdered (@Eq I)).exists_monotone_subseq i
 have rep (n:ℕ):∃ v,R (i (g 0)) v (s (g n)):=by
  rw [hg 0 n (Nat.zero_le n)]
  exact ⟨u _,hu _⟩
 choose v hv using rep
 exact ⟨g,i (g 0),v,hv⟩
private def fromBase (V:WSVAS d) (a:NVec d) (P:AddSubmonoid (NVec d)):
  Set (NVec d):={y | ∃ q∈ P,Nonempty (WPath V (a+ q) y)}
open AddSubmonoid in
private theorem safePaths (V:WSVAS d) (a:NVec d)
  (P:AddSubmonoid (NVec d)) (hP:AsymptoticallyDefinable (P.map natToInt))
  (T:Set (NVec d)) (hT:IsSemilinearSet T) (hs:fromBase V a P⊆ T):
  ∃ p∈ P,fromBase V (a+ p) (closedLinNat P)⊆ T:=by
 classical
 let C:=closedLin (P.map natToInt)
 have hC:C.FG:=zzae hP
 obtain ⟨l,f,hf⟩:=fg_iff_exists_fin_addMonoidHom.mp hC
 have inside (u:NVec l):f u∈ C:=by
  rw [← hf]
  exact ⟨u,rfl⟩
 obtain ⟨_,⟨p,hp,rfl⟩,center⟩:=zz63 (P.map natToInt)
 let z:=natToInt p
 have hz:z∈ C:=zz0t (P.map natToInt) ⟨p,hp,rfl⟩
 by_contra hnone
 have bad (n:ℕ):∃ (u:NVec l) (r:WRun V),
   natToInt r.src=natToInt a+(n• z+ f u)∧ r.tgt∉ T:=by
  by_contra hn
  apply hnone
  refine ⟨n• p,P.nsmul_mem hp n,?_⟩
  rintro y ⟨q,hq,⟨path⟩⟩
  have hq':natToInt q∈ AddMonoidHom.mrange f:=by rw [hf]; exact hq
  obtain ⟨u,hu⟩:=hq'
  by_contra hout
  refine hn ⟨u,⟨_,_,path⟩,?_,hout⟩
  change natToInt ((a+ n• p)+ q)=_
  simp only [map_add,map_nsmul,hu,z,add_assoc]
 choose u r src hout using bad
 obtain ⟨I,hI,b,k,D,desc⟩:=charts hT.compl
 letI:Finite I:=hI
 obtain ⟨g,i,w,hw⟩:=oneFiber (s:=fun n=>(r n).tgt)
  (R:=fun i (v:NVec (k i)) t=>b i+ D i v=t)
  (fun n=>(desc _).mp (hout n))
 let seq (j:ℕ):WRun V× NVec l× NVec (k i):=(r (g j),u (g j),w j)
 obtain ⟨m,n,hmn,emb,hle⟩:=
  ((wrunEmb_wqo (V:=V)).prod wellQuasiOrdered_le) seq
 change WRunEmb (r (g m)) (r (g n)) at emb
 obtain ⟨du,hdu⟩:=le_iff_exists_add.mp (show u (g m)≤ u (g n) from hle.1)
 obtain ⟨dw,hdw⟩:=le_iff_exists_add.mp (show w m≤ w n from hle.2)
 obtain ⟨t,ht⟩:∃ t:ℕ,g n=(g m+1)+ t:=
  ⟨g n - (g m+1),by have:=g.strictMono hmn; omega⟩
 let y:=g m• z+ f (u (g m))
 let v:=t• z+ f du
 have hy:y∈ C:=C.add_mem (C.nsmul_mem hz _) (inside _)
 have hv:v∈ C:=C.add_mem (C.nsmul_mem hz _) (inside _)
 have diff:natToInt (r (g n)).src - natToInt (r (g m)).src=z+ v:=by
  rw [src (g n),src (g m),hdu,map_add,ht]
  simp only [v,add_nsmul,one_nsmul] <;> abel
 have dt:(r (g n)).tgt=(r (g m)).tgt+ D i dw:=by
  rw [← hw n,← hw m,hdw,map_add,add_assoc]
 obtain ⟨j,hj⟩:=center y ((zz0c _ _).mp hy).1 (z+ v)
  ⟨z,rfl,v,hv,rfl⟩
 obtain ⟨q,hq,eqn⟩:=hj 1
 obtain ⟨τ,_,pump⟩:=wrun_pump emb (j+1) (by omega)
 have start:τ.src=a+ q:=by
  have e:=congrArg Prod.fst pump
  change natToInt τ.src=natToInt (r (g m)).src +
   (j+1)•(natToInt (r (g n)).src - natToInt (r (g m)).src) at e
  apply zz06
  rw [diff,src] at e
  simpa only [map_add,eqn,y,add_assoc] using e
 have finish:τ.tgt=(r (g m)).tgt+(j+1)• D i dw:=by
  have e:=congrArg Prod.snd pump
  change natToInt τ.tgt=natToInt (r (g m)).tgt +
   (j+1)•(natToInt (r (g n)).tgt - natToInt (r (g m)).tgt) at e
  apply zz06
  simpa only [dt,map_add,add_sub_cancel_left,map_nsmul] using e
 have badEnd:τ.tgt∈ Tᶜ:=(desc _).2 ⟨i,w m+(j+1)• dw,by
  rw [map_add,map_nsmul,← add_assoc,hw m,finish]⟩
 exact badEnd (hs ⟨q,hq,by rw [← start]; exact ⟨τ.path⟩⟩)
private inductive FiberLE {I:Type} (F:I→ WSVAS d):
  (Σ i,(F i).Transition)→(Σ i,(F i).Transition)→ Prop where
 | lift {i:I} {x y:(F i).Transition}:(F i).le x y→ FiberLE F ⟨i,x⟩ ⟨i,y⟩
private def bundle {I:Type} [Finite I] (F:I→ WSVAS d) (c:I→ ZVec d):
  WSVAS d where
 Transition:=Σ i,(F i).Transition
 le:=FiberLE F
 refl:=fun ⟨i,x⟩ => .lift ((F i).refl x)
 trans:=by
  intro x y z h k
  cases h with | lift h =>
   cases k with | lift k=>exact .lift ((F _).trans h k)
 wqo:=by
  intro s
  obtain ⟨g,i,t,ht⟩:=oneFiber (s:=s)
   (R:=fun i u z=>(⟨i,u⟩:Σ j,(F j).Transition)=z)
   (fun n=>⟨(s n).1,(s n).2,rfl⟩)
  obtain ⟨m,n,hmn,h⟩:=(F i).wqo t
  exact ⟨g m,g n,g.strictMono hmn,by rw [← ht m,← ht n]; exact .lift h⟩
 action s:=(F s.1).action s.2+ c s.1
 action_mono:=by
  rintro _ _ ⟨h⟩
  exact add_le_add ((F _).action_mono h) le_rfl
 action_diamond:=by
  intro x u v h k
  cases h with | @lift i x u h =>
   cases k with | lift k =>
    obtain ⟨w,hu,hv,e⟩:=(F i).action_diamond _ _ _ h k
    refine ⟨⟨i,w⟩, .lift hu, .lift hv,?_⟩
    dsimp only
    rw [add_add_add_comm _ (c i) _ (c i),e] <;> ac_rfl
private def linearAlphabet {k:ℕ} (a:NVec d) (f:NVec k →+ NVec d):WSVAS d where
 Transition:=NVec k
 le:=(· ≤ ·)
 refl:=fun _=>le_rfl
 trans:=fun _ _ _ h k=>le_trans h k
 wqo:=wellQuasiOrdered_le
 action u:=natToInt (a+ f u)
 action_mono:=by
  intro x y h
  obtain ⟨v,rfl⟩:=le_iff_exists_add.mp h
  simp only [map_add]
  exact add_le_add le_rfl (le_add_of_nonneg_right (fun i=>Int.natCast_nonneg _))
 action_diamond:=by
  intro x u v hu hv
  obtain ⟨p,rfl⟩:=le_iff_exists_add.mp hu
  obtain ⟨q,rfl⟩:=le_iff_exists_add.mp hv
  refine ⟨x+ p+ q,le_self_add,le_iff_exists_add.mpr ⟨p,by ac_rfl⟩,?_⟩
  simp only [map_add] <;> ac_rfl
private def runAlphabet (b:Bvas d):WSVAS d where
 Transition:=IRun b
 le:=IRunEmb
 refl:=zz1u
 trans:=fun _ _ _ h k=>zz2q h k
 wqo:=irunEmb_wqo
 action r:=toZ r.tgt
 action_mono:=by
  intro x y h i
  have hi:x.tgt i≤ y.tgt i:=RunEmb.tgt_le (ρ:=x.val) (σ:=y.val) h i
  change (x.tgt i:ℤ)≤(y.tgt i:ℤ)
  exact_mod_cast hi
 action_diamond:=by
  intro x u v h k
  obtain ⟨w,hu,hv,e,_⟩:=zz1r h k
  exact ⟨w,hu,hv,e⟩
private def simAlphabet (b:Bvas d) {I:Type} (a:I→ NVec d) (k:I→ ℕ)
  (D:∀ i,NVec (k i) →+ NVec d):UnaryRule b ⊕ BinaryRule b ⊕ (BinaryRule b× I)→ WSVAS d
 | .inl _=>linearAlphabet 0 (0:NVec 0 →+ NVec d)
 | .inr (.inl _)=>runAlphabet b
 | .inr (.inr (_,i))=>linearAlphabet (a i) (D i)
private def simOffset (b:Bvas d) {I:Type}:
  UnaryRule b ⊕ BinaryRule b ⊕ (BinaryRule b× I)→ ZVec d
 | .inl r=>r.val
 | .inr (.inl r)=>r.val
 | .inr (.inr (r,_))=>r.val
private def sideMove (b:Bvas d) (I:Set (NVec d)) (x y:NVec d):Prop:=
 (∃ r∈ b.unaryRules,toZ y=toZ x+ r) ∨
  ∃ r∈ b.binaryRules,∃ z∈ I,toZ y=toZ x+(toZ z+ r)
private def Simulates (V:WSVAS d) (b:Bvas d) (I:Set (NVec d)):Prop:=
 ∀ x y,sideMove b I x y↔ ∃ t,toZ y=toZ x+ V.action t
private theorem simulation (b:Bvas d) {A:Set (NVec d)} (hA:IsSemilinearSet A):
  ∃ V,Simulates V b (A∪ ReachSet b):=by
 obtain ⟨I,hI,a,k,D,desc⟩:=charts hA
 letI:Finite I:=hI
 refine ⟨bundle (simAlphabet b a k D) (simOffset b),fun x y=>⟨?_,?_⟩⟩
 ·rintro (⟨r,hr,h⟩ | ⟨r,hr,z,hz,h⟩)
  ·refine ⟨⟨.inl ⟨r,hr⟩,(0:NVec 0)⟩,?_⟩
   change toZ y=toZ x+(natToInt (0+0:NVec d)+ r)
   simpa using h
  ·rcases hz with hz | hz
   ·obtain ⟨i,u,rfl⟩:=(desc z).1 hz
    exact ⟨⟨.inr (.inr (⟨r,hr⟩,i)),u⟩,h⟩
   ·obtain ⟨s,rfl⟩:=mem_reachSet_iff_irun.mp hz
    exact ⟨⟨.inr (.inl ⟨r,hr⟩),s⟩,h⟩
 ·rintro ⟨⟨j,s⟩,h⟩
  rcases j with r | (r | ⟨r,i⟩)
  ·change toZ y=toZ x+(natToInt (0+0:NVec d)+ r.val) at h
   exact Or.inl ⟨_,r.property,by simpa using h⟩
  ·exact Or.inr ⟨_,r.property,_,Or.inr (mem_reachSet_iff_irun.mpr ⟨s,rfl⟩),h⟩
  ·exact Or.inr ⟨_,r.property,_,Or.inl ((desc _).2 ⟨i,s,rfl⟩),h⟩
variable {b:Bvas d} {I:Set (NVec d)} {V:WSVAS d}
private theorem paths_one (sim:Simulates V b I) (a:NVec d) (P:AddSubmonoid (NVec d)):
    fromBase V a P⊆ ReachOne b ({a}+(P:Set (NVec d))) I:=by
  let X:Set (NVec d):={a}+(P:Set (NVec d))
  have follow {x y} (p:WPath V x y):x∈ ReachOne b X I→ y∈ ReachOne b X I:=by
    induction p with
    | nil=>exact id
    | cons t ht tail ih =>
      rintro ⟨ρ,hρ⟩
      apply ih
      rcases (sim _ _).2 ⟨t,ht⟩ with ⟨r,hr,h⟩ | ⟨r,hr,z,hz,h⟩
      · exact ⟨.unary r hr ρ h,hρ⟩
      · exact ⟨.binary r hr ρ (.leaf z) (h.trans (add_assoc _ _ _).symm),
          (zz6d X I ρ.src [z]).2
            (Or.inl ⟨hρ,(zz01 I z).2 hz⟩)⟩
  rintro y ⟨q,hq,⟨p⟩⟩
  exact follow p (subset_reachOne b X I ⟨a,rfl,q,hq,rfl⟩)
private theorem many_paths (sim:Simulates V b I) (closed:ReachAll b I⊆ I)
    (a:NVec d) (Q:AddSubmonoid (NVec d))
    (bound:fromBase V a Q⊆ I+(Q:Set (NVec d))):
    ReachMany b ({a}+(Q:Set (NVec d))) I⊆ fromBase V a Q:=by
  let X:Set (NVec d):={a}+(Q:Set (NVec d))
  let U:=fromBase V a Q
  have step {u v} (hu:u∈ U) (h:sideMove b I u v):v∈ U:=by
    obtain ⟨q,hq,⟨p⟩⟩:=hu
    obtain ⟨t,ht⟩:=(sim _ _).1 h
    exact ⟨q,hq,⟨p.append (.cons t ht (.nil v))⟩⟩
  have combine {u v w} {r:ZVec d} (hr:r∈ b.binaryRules) (hu:u∈ U)
      (hv:v∈ I+(Q:Set (NVec d))) (h:toZ w=toZ u+ toZ v+ r):w∈ U:=by
    obtain ⟨i,hi,t,ht,rfl⟩:=hv
    refine step (u:=u+ t) ?_ (Or.inr ⟨r,hr,i,hi,?_⟩)
    · obtain ⟨q,hq,⟨p⟩⟩:=hu
      exact ⟨q+ t,Q.add_mem hq ht,by rw [← add_assoc]; exact ⟨p.raise t⟩⟩
    · simpa only [toZ_add,add_assoc,add_comm,add_left_comm] using h
  have side {v} (ρ:Derivation b v) (hall:LeavesIn (X∪ I) ρ.src)
      (ih:LeavesHit X ρ.src→ v∈ U):v∈ I+(Q:Set (NVec d)):=by
    by_cases hit:LeavesHit X ρ.src
    · exact bound (ih hit)
    · exact ⟨v,closed ⟨ρ,hall.zz7o hit⟩,0,Q.zero_mem,add_zero _⟩
  have go {v} (ρ:Derivation b v):
      LeavesIn (X∪ I) ρ.src→ LeavesHit X ρ.src→ v∈ U:=by
    induction ρ with
    | leaf c =>
      intro _ hit
      obtain ⟨x,hx,q,hq,he⟩:=(zz17 X c).1 hit
      change x=a at hx
      subst x
      have e:a+ q=c:=he
      exact ⟨q,hq,by rw [← e]; exact ⟨.nil _⟩⟩
    | unary r hr ρ h ih =>
      exact fun hall hit=>step (ih hall hit) (Or.inl ⟨r,hr,h⟩)
    | binary r hr p q h ih jh =>
      intro hall hit
      obtain ⟨hp,hq⟩:=(zz00 (X∪ I) p.src q.src).1 hall
      rcases (zz26 X p.src q.src).1 hit with left | right
      · exact combine hr (ih hp left) (side q hq (jh hq)) h
      · exact combine hr (jh hq right) (side p hp (ih hp)) (by simpa only [add_comm] using h)
  rintro v ⟨ρ,hall,hit⟩
  exact go ρ hall hit
end SafeLinAux
open SafeLinAux
variable {A:Set (NVec d)}
theorem zz65 (b:Bvas d) (hA:IsSemilinearSet A)
    (hI:IsInductive b (A∪ ReachSet b)) (a:NVec d)
    (P:AddSubmonoid (NVec d)) (hP:AsymptoticallyDefinable (P.map natToInt))
    (T:Set (NVec d)) (hT:IsSemilinearSet T)
    (hs:ReachOne b ({a}+(P:Set (NVec d))) (A∪ ReachSet b)⊆ T)
    (hb:T⊆(A∪ ReachSet b)+(closedLinNat P:Set (NVec d))):
    ∃ p∈ P,ReachMany b ({a+ p}+(closedLinNat P:Set (NVec d)))
      (A∪ ReachSet b)⊆ T:=by
  obtain ⟨V,sim⟩:=simulation b hA
  obtain ⟨p,hp,safe⟩:=safePaths V a P hP T hT ((paths_one sim a P).trans hs)
  exact ⟨p,hp,(many_paths sim (zz0p hI) (a+ p)
    (closedLinNat P) (safe.trans hb)).trans safe⟩
end BvasReach.M4
end
section
namespace BvasReach.M4
open scoped BigOperators Pointwise
open MinkowskiWeylAux
variable {d:ℕ}
def IsFace (C F:RatCone d):Prop:=
  ∃ a:ZVec d,(∀ x∈ C,0≤ dotZQ a x) ∧
    ∀ x,x∈ F↔ x∈ C∧ dotZQ a x=0
def facePeriods (Q:AddSubmonoid (ZVec d)) (F:RatCone d):
    AddSubmonoid (ZVec d):=
  Q ⊓ F.toAddSubmonoid.comap zToQ
structure FaceEnumeration (C:RatCone d) where
 length:ℕ
 face:Fin length→ RatCone d
 isFace:∀ i,IsFace C (face i)
 complete:∀ F,IsFace C F→ ∃ i,face i=F
 injective:Function.Injective face
 order:∀ i j,face j≤ face i→ i≤ j
private noncomputable def faceRow (a:ZVec d):QVec d →ₗ[ℚ] ℚ where
 toFun:=dotZQ a
 map_add' x y:=by simp [dotZQ,dotQ,mul_add,Finset.sum_add_distrib]
 map_smul' t x:=zz0o t (zToQ a) x
private theorem face_le {C F:RatCone d} (h:IsFace C F):F≤ C:=by
 obtain ⟨_,_,hf⟩:=h
 exact fun x hx=>((hf x).mp hx).1
private theorem zz9l {C F:RatCone d} (h:IsFace C F)
  {x y:QVec d} (hx:x∈ C) (hy:y∈ C) (hs:x+ y∈ F):
  x∈ F∧ y∈ F:=by
 obtain ⟨a,hn,hf⟩:=h
 have he:=((hf _).mp hs).2
 change faceRow a (x+ y)=0 at he
 rw [map_add] at he
 change dotZQ a x+ dotZQ a y=0 at he
 have nx:=hn x hx
 have ny:=hn y hy
 exact ⟨(hf x).2 ⟨hx,by linarith⟩,(hf y).2 ⟨hy,by linarith⟩⟩
private theorem unscale {C:RatCone d} {t:ℚ} {x:QVec d}
  (ht:0< t) (hx:t• x∈ C):x∈ C:=by
 have h:=C.smul_mem (inv_nonneg.mpr ht.le) hx
 rw [smul_smul,inv_mul_cancel₀ ht.ne',one_smul] at h
 exact h
private theorem zz7h {C F:RatCone d} (B:Finset (QVec d))
  (hB:coneSpan (B:Set _)=C) (hf:IsFace C F):
  ∃ T:Finset (QVec d),T⊆ B∧ coneSpan (T:Set _)=F:=by
 classical
 let T:=B.filter (· ∈ F)
 let D:=coneSpan (↑T:Set (QVec d))
 have gen:∀ ⦃x⦄,x∈(↑B:Set (QVec d))→ x∈ C:=fun x hx=>by
  rw [← hB]; exact zz0a _ hx
 let U:RatCone d:=
  {carrier:={x | x∈ C∧(x∈ F→ x∈ D)}
   zero_mem':=⟨C.zero_mem,fun _=>D.zero_mem⟩
   add_mem':=by
    rintro x y ⟨hx,ix⟩ ⟨hy,iy⟩
    refine ⟨C.add_mem hx hy,fun h=>?_⟩
    obtain ⟨fx,fy⟩:=zz9l hf hx hy h
    exact D.add_mem (ix fx) (iy fy)
   smul_mem:=by
    rintro t x ht ⟨hx,ih⟩
    refine ⟨C.smul_mem ht hx,fun h=>?_⟩
    rcases ht.eq_or_lt with he | hp
    ·rw [← he,zero_smul]; exact D.zero_mem
    ·exact D.smul_mem ht (ih (unscale hp h)) }
 have hCU:C≤ U:=by
  rw [← hB]
  exact coneSpan_le.mpr fun x hx=>⟨gen hx,fun fx =>
   zz0a (↑T:Set (QVec d)) (Finset.mem_filter.mpr ⟨hx,fx⟩:x∈ T)⟩
 exact ⟨T,Finset.filter_subset _ _,le_antisymm
  (coneSpan_le.mpr fun _ hx=>(Finset.mem_filter.mp hx).2)
  (fun _ hx=>(hCU (face_le hf hx)).2 hx)⟩
theorem zz6s {C:RatCone d} (hC:C.FG):
  Nonempty (FaceEnumeration C):=by
 classical
 let S:Set (RatCone d):={F | IsFace C F}
 obtain ⟨B,hB⟩:=hC
 have finite:S.Finite:=by
  apply (B.powerset.finite_toSet.image (fun T:Finset (QVec d)=>coneSpan (↑T:Set (QVec d)))).subset
  intro F hf
  obtain ⟨T,ht,he⟩:=zz7h B hB hf
  exact ⟨T,Finset.mem_powerset.mpr ht,he⟩
 let L:=LinearExtension (OrderDual ↥S)
 letI:Fintype L:=finite.fintype
 let e:=Fintype.orderIsoFinOfCardEq L (rfl:Fintype.card L=_)
 let val:L→ ↥S:=fun t=>t
 refine ⟨⟨_,fun i=>(val (e i)).val,fun i=>(val (e i)).property,?_,?_,?_⟩⟩
 ·intro F hf
  obtain ⟨i,hi⟩:=e.surjective (show L from (⟨F,hf⟩:S))
  exact ⟨i,congrArg (fun t=>(val t).val) hi⟩
 ·intro i j h
  exact e.injective (show val (e i)=val (e j) from Subtype.ext h)
 ·intro i j h
  apply e.le_iff_le.mp
  exact (toLinearExtension (α:=OrderDual ↥S)).monotone
   (show (show OrderDual ↥S from e i)≤(show OrderDual ↥S from e j) from h)
theorem face_fg {C F:RatCone d} (hC:C.FG) (hF:IsFace C F):F.FG:=by
 obtain ⟨B,hB⟩:=hC
 obtain ⟨T,_,ht⟩:=zz7h B hB hF
 exact ⟨T,ht⟩
theorem zz95 {C F:RatCone d} (hF:IsFace C F) (hne:F≠ C):
  F.dim< C.dim:=by
 have sub:=face_le hF
 obtain ⟨a,_,hf⟩:=hF
 have hk:F.span≤(faceRow a).ker:=
  Submodule.span_le.mpr fun x hx=>((hf x).mp hx).2
 apply Submodule.finrank_lt_finrank_of_lt
 refine lt_of_le_not_ge (Submodule.span_mono sub) fun h=>hne (le_antisymm sub ?_)
 exact fun x hx=>(hf x).mpr ⟨hx,hk (h (Submodule.subset_span hx))⟩
variable {Q:AddSubmonoid (ZVec d)} {X Y:Set (ZVec d)} {F:RatCone d}
theorem zz8e (hQ:Q.FG) (hF:IsFace (coneOf Q) F):
  (facePeriods Q F).FG:=by
 classical
 obtain ⟨B,hB⟩:=hQ
 let P:=facePeriods Q F
 let T:=B.filter (· ∈ P)
 let D:=AddSubmonoid.closure (↑T:Set (ZVec d))
 have sub:AddSubmonoid.closure (B:Set _)≤ Q:=le_of_eq hB
 refine ⟨T,le_antisymm (AddSubmonoid.closure_le.mpr fun _ hz =>
  (Finset.mem_filter.mp hz).2) ?_⟩
 intro x hx
 have hgen:x∈ AddSubmonoid.closure (B:Set _):=by rw [hB]; exact hx.1
 refine AddSubmonoid.closure_induction (motive:=fun z _=>z∈ P→ z∈ D)
  ?_ (fun _=>D.zero_mem) ?_ hgen hx
 ·intro z hz hp
  exact AddSubmonoid.subset_closure (show z∈(↑T:Set (ZVec d)) from
   Finset.mem_filter.mpr ⟨hz,hp⟩)
 ·intro u v hu hv iu iv hs
  have h:zToQ u+ zToQ v∈ F:=by rw [← map_add]; exact hs.2
  obtain ⟨fu,fv⟩:=zz9l hF (zz05 (sub hu))
   (zz05 (sub hv)) h
  exact D.add_mem (iu ⟨sub hu,fu⟩) (iv ⟨sub hv,fv⟩)
def Extract (Q:AddSubmonoid (ZVec d)) (F:RatCone d)
    (X Y:Set (ZVec d)):Set (ZVec d):=
  {s | {s}+(facePeriods Q F:Set (ZVec d))⊆ Y \ X}
private def Avoids (Q:AddSubmonoid (ZVec d)) (F:RatCone d)
  (X:Set (ZVec d)) (x:ZVec d):=∀ p∈ facePeriods Q F,x+ p∉ X
private theorem outside {x:ZVec d} (h:Avoids Q F X x):x∉ X:=by
 simpa only [add_zero] using h 0 (facePeriods Q F).zero_mem
private theorem zz3s (hY:Cylindric Q Y) {x:ZVec d}:
  x∈ Extract Q F X Y↔ x∈ Y∧ Avoids Q F X x:=by
 constructor
 ·intro h
  have shifts (p) (hp:p∈ facePeriods Q F):x+ p∈ Y \ X:=
   h ⟨x,rfl,p,hp,rfl⟩
  exact ⟨by simpa using (shifts 0 (facePeriods Q F).zero_mem).1,
   fun p hp=>(shifts p hp).2⟩
 ·rintro ⟨hx,ha⟩ z ⟨v,hv,p,hp,rfl⟩
  have he:v=x:=hv
  subst v
  exact ⟨hY ⟨x,hx,p,hp.1,rfl⟩,ha p hp⟩
private theorem zero_rows (C:RatCone d) (K:Finset (ZVec d))
  (hn:∀ x∈ C,∀ a∈ K,0≤ dotZQ a x):
  ∃ H,IsFace C H∧ ∀ x,x∈ H↔ x∈ C∧ ∀ a∈ K,dotZQ a x=0:=by
 classical
 let b:ZVec d := ∑ a:K,a.val
 have ev (x):dotZQ b x = ∑ a:K,dotZQ a.val x:=by
  simp only [b,dotZQ,map_sum,dotQ_sum_left]
 let N:=(faceRow b).ker
 let H:RatCone d:=
  {carrier:={x | x∈ C∧ x∈ N}
   zero_mem':=⟨C.zero_mem,N.zero_mem⟩
   add_mem':=fun hx hy=>⟨C.add_mem hx.1 hy.1,N.add_mem hx.2 hy.2⟩
   smul_mem:=fun {t x} ht hx=>⟨C.smul_mem ht hx.1,N.smul_mem t hx.2⟩ }
 refine ⟨H,⟨b,?_,fun _=>Iff.rfl⟩,fun x=>?_⟩
 ·intro x hx
  rw [ev]
  exact Finset.sum_nonneg fun a _=>hn x hx a a.property
 ·change (x∈ C∧ dotZQ b x=0)↔ _
  apply and_congr_right
  intro hx
  rw [ev,Finset.sum_eq_zero_iff_of_nonneg (fun (a:K) _=>hn x hx a a.property)]
  simp [Subtype.forall]
private theorem face_potential (hQ:Q.FG) (hfull:Full Q) (hX:FinitaryCylindric Q X):
    ∃ cost:ZVec d→ ℕ,∀ x∉ X,∃ H,IsFace (coneOf Q) H∧ Avoids Q H X x ∧
      ∀ p∈ Q,cost x≤ cost (x+ p)→ zToQ p∈ H:=by
  classical
  obtain ⟨B,hB⟩:=hX
  obtain ⟨E,hE⟩:=(zz0b _).mp (coneOf_fg hQ)
  let bound (a:ZVec d):=B.sup fun b=>(dot a b).toNat
  let gap (x a:ZVec d):=((bound a:ℤ) - dot a x).toNat
  have nn a (ha:a∈ E) p (hp:p∈ Q):0≤ dot a p:=by
    have h:=(hE _).mp (zz05 hp) a ha
    rw [dotZQ_zToQ] at h
    exact_mod_cast h
  refine ⟨fun x=>E.sum (gap x),fun x hx=>?_⟩
  let K:=E.filter (fun a=>dot a x<(bound a:ℤ))
  obtain ⟨H,hf,rows⟩:=zero_rows (coneOf Q) K
    (fun y hy a ha=>(hE y).mp hy a (Finset.mem_filter.mp ha).1)
  refine ⟨H,hf,?_,?_⟩
  · intro p hp hxp
    rw [hB] at hxp
    obtain ⟨b,hb,w,hw,he⟩:=hxp
    have eqn:b+ w=x+ p:=he
    apply hx
    rw [hB]
    refine ⟨b,hb,x - b,(full_iff_lin_le Q).mp hfull ((mem_lin Q _).mpr ⟨?_,?_⟩),
      by abel⟩
    · have hid:x - b=w - p:=calc
        x - b=(x+ p) - p - b:=by abel
        _=w - p:=by rw [← eqn]; abel
      rw [hid]
      exact (groupHull Q).sub_mem (zz09 hw)
        (zz09 (show p∈ Q from hp.1))
    · apply (hE _).mpr
      intro a ha
      rw [dotZQ_zToQ,dot_sub]
      suffices dot a b≤ dot a x by exact_mod_cast sub_nonneg.mpr this
      by_cases small:dot a x<(bound a:ℤ)
      · have hz:=((rows _).mp hp.2).2 a (Finset.mem_filter.mpr ⟨ha,small⟩)
        rw [dotZQ_zToQ,Int.cast_eq_zero] at hz
        have h:=congrArg (dot a) eqn
        simp only [dot_add] at h
        have:=nn a ha w hw
        omega
      · have h:(dot a b).toNat≤ bound a:=Finset.le_sup (f:=fun z=>(dot a z).toNat) hb
        omega
  · intro p hp hcost
    refine (rows _).mpr ⟨zz05 hp,fun a ha=>?_⟩
    obtain ⟨ha,small⟩:=Finset.mem_filter.mp ha
    rw [dotZQ_zToQ,Int.cast_eq_zero]
    by_contra hne
    apply (not_lt_of_ge hcost)
    apply Finset.sum_lt_sum
    · intro v hv
      have:=nn v hv p hp
      simp only [gap,dot_add]
      omega
    · refine ⟨a,ha,?_⟩
      have:=nn a ha p hp
      simp only [gap,dot_add]
      omega
def stripResidual (Q:AddSubmonoid (ZVec d)) (fs:FaceEnumeration (coneOf Q))
    (X Y:Set (ZVec d)):ℕ→ Set (ZVec d)
  | 0=>Y
  | n+1 =>
      let U:=stripResidual Q fs X Y n
      if h:n< fs.length then U \ Extract Q (fs.face ⟨n,h⟩) X U else U
def strips (Q:AddSubmonoid (ZVec d)) (fs:FaceEnumeration (coneOf Q))
    (X Y:Set (ZVec d)) (i:Fin fs.length):Set (ZVec d):=
  Extract Q (fs.face i) X (stripResidual Q fs X Y i.val)
structure FaceStrippingSpec (Q:AddSubmonoid (ZVec d)) (X Y:Set (ZVec d))
  (fs:FaceEnumeration (coneOf Q)) (S:Fin fs.length→ Set (ZVec d)):Prop where
 recursive_eq:S=strips Q fs X Y
 covers:(⋃ i,S i)=Y \ X
 disjoint:∀ i j,i≠ j→ Disjoint (S i) (S j)
 finitary:∀ i,FinitaryCylindric (facePeriods Q (fs.face i)) (S i)
 residual:∀ n,n≤ fs.length →
  FinitaryCylindric Q (stripResidual Q fs X Y n)∧ X⊆ stripResidual Q fs X Y n
 full_empty:Y⊆ X - (Q:Set (ZVec d)) →
  ∀ i,fs.face i=coneOf Q→ S i = ∅
private theorem strip_step (fs:FaceEnumeration (coneOf Q)) (X Y:Set (ZVec d))
  (i:Fin fs.length):stripResidual Q fs X Y (i.val+1) =
   stripResidual Q fs X Y i.val \ strips Q fs X Y i:=by
 simp only [stripResidual,dif_pos i.isLt,strips]
private theorem strip_test (fs:FaceEnumeration (coneOf Q))
    (hc:∀ i:Fin fs.length,Cylindric Q (stripResidual Q fs X Y i.val))
    (i:Fin fs.length) {x:ZVec d}:
    x∈ strips Q fs X Y i ↔
      (x∈ Y∧ ∀ j:Fin fs.length,j< i→¬ Avoids Q (fs.face j) X x) ∧
        Avoids Q (fs.face i) X x:=by
  let R:=stripResidual Q fs X Y
  have hist (n) (hn:n≤ fs.length):x∈ R n ↔
      x∈ Y∧ ∀ j:Fin fs.length,j.val< n→¬ Avoids Q (fs.face j) X x:=by
    induction n with
    | zero=>simp [R,stripResidual]
    | succ n ih =>
      let j:Fin fs.length:=⟨n,hn⟩
      have step:R (n+1)=R n \ strips Q fs X Y j:=strip_step fs X Y j
      rw [step]
      change (x∈ R n∧ x∉ Extract Q (fs.face j) X (R n))↔ _
      rw [zz3s (hc j)]
      have prev:=ih (Nat.le_of_lt j.isLt)
      constructor
      · rintro ⟨hr,h⟩
        refine ⟨(prev.mp hr).1,fun k hk=>?_⟩
        by_cases lt:k.val< n
        · exact (prev.mp hr).2 k lt
        · have eqn:k=j:=Fin.ext (show k.val=n by omega)
          exact eqn ▸ (fun ha=>h ⟨hr,ha⟩:¬ Avoids Q (fs.face j) X x)
      · rintro ⟨hy,h⟩
        exact ⟨prev.mpr ⟨hy,fun k hk=>h k (by omega)⟩,
          fun ha=>h j (Nat.lt_succ_self n) ha.2⟩
  exact (zz3s (hc i)).trans (and_congr (hist i.val i.isLt.le) Iff.rfl)
theorem face_stripping (hQ:Q.FG) (hfull:Full Q)
    (hX:FinitaryCylindric Q X) (hY:FinitaryCylindric Q Y)
    (hXY:X⊆ Y) (fs:FaceEnumeration (coneOf Q)):
    FaceStrippingSpec Q X Y fs (strips Q fs X Y):=by
  classical
  let R:=stripResidual Q fs X Y
  let S:=strips Q fs X Y
  have res (n) (hn:n≤ fs.length):FinitaryCylindric Q (R n)∧ X⊆ R n:=by
    induction n with
    | zero=>exact ⟨hY,hXY⟩
    | succ n ih =>
      let i:Fin fs.length:=⟨n,hn⟩
      obtain ⟨hu,hxu⟩:=ih i.isLt.le
      have test {x}:x∈ S i↔ x∈ R n∧ Avoids Q (fs.face i) X x:=
        zz3s hu.cylindric
      rw [show R (n+1)=R n \ S i from strip_step fs X Y i]
      refine ⟨zz1i hQ ?_ hu (fun _ hz=>hz.1),
        fun x hx=>⟨hxu hx,fun hs=>outside (test.mp hs).2 hx⟩⟩
      rintro _ ⟨x,⟨hr,hs⟩,q,hq,rfl⟩
      refine ⟨hu.cylindric ⟨x,hr,q,hq,rfl⟩,fun he=>hs (test.mpr ⟨hr,?_⟩)⟩
      intro p hp hxp
      apply (test.mp he).2 p hp
      rw [add_right_comm x q p]
      exact hX.cylindric ⟨_,hxp,q,hq,rfl⟩
  have hc (i:Fin fs.length):=(res _ i.isLt.le).1.cylindric
  have test (i:Fin fs.length) {x:ZVec d}:=strip_test fs hc i (x:=x)
  obtain ⟨cost,block⟩:=face_potential hQ hfull hX
  refine ⟨rfl,Set.Subset.antisymm ?_ ?_,?_,?_,res,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hx
    exact ⟨((test i).mp hi).1.1,outside ((test i).mp hi).2⟩
  · intro x hx
    obtain ⟨H,hf,ha,_⟩:=block x hx.2
    obtain ⟨k,rfl⟩:=fs.complete H hf
    let good:=Finset.univ.filter (fun i:Fin fs.length=>Avoids Q (fs.face i) X x)
    have ne:good.Nonempty:=⟨k,by simpa [good] using ha⟩
    let i:=good.min' ne
    have hi:i∈ good:=good.min'_mem ne
    refine Set.mem_iUnion.mpr ⟨i,(test i).mpr ⟨⟨hx.1,?_⟩,(Finset.mem_filter.mp hi).2⟩⟩
    intro j hj h
    exact (not_le_of_gt hj) (good.min'_le j (by simp [good,h]))
  · intro i j hne
    apply Set.disjoint_left.mpr
    intro x hi hj
    have u:=(test i).mp hi
    have v:=(test j).mp hj
    rcases lt_or_gt_of_ne hne with h | h
    · exact v.1.2 i h u.2
    · exact u.1.2 j h v.2
  · intro i
    let P:=facePeriods Q (fs.face i)
    have cyl:Cylindric P (S i):=by
      rintro _ ⟨x,hx,p,hp,rfl⟩
      obtain ⟨hr,ha⟩:=(zz3s (hc i)).mp hx
      apply (zz3s (hc i)).mpr
      exact ⟨hc i ⟨x,hr,p,hp.1,rfl⟩,fun w hw=>by
        simpa only [add_assoc] using ha (p+w) (P.add_mem hp hw)⟩
    apply (zz20 _ (zz8e hQ (fs.isFace i)) _ cyl).mpr
    intro s
    let z (n:ℕ):=(s n).val
    have ex (n):∃ k:ℕ,∃ p∈ P,cost (z n+ p)=k:=⟨_,0,P.zero_mem,rfl⟩
    choose p hp he using fun n=>Nat.find_spec (ex n)
    let t n:=z n+ p n
    have best n w (hw:w∈ P):cost (t n)≤ cost (z n+ w):=
      (he n).trans_le (Nat.find_min' (ex n) ⟨w,hw,rfl⟩)
    have ht n:t n∈ S i:=cyl ⟨_,(s n).property,_,hp n,rfl⟩
    obtain ⟨g,hg⟩:=(wellQuasiOrdered_le (α:=ℕ)).exists_monotone_subseq (fun n=>cost (t n))
    let y (n:ℕ):Y:=⟨z (g n),((test i).mp (s (g n)).property).1.1⟩
    obtain ⟨m,n,hmn,r,hr,eqn⟩:=(hY.wqo hQ) y
    let l:=g m
    let k:=g n
    change z k=z l+ r at eqn
    have mem:=(test i).mp (ht l)
    obtain ⟨H,hf,safe,dir⟩:=block _ (outside mem.2)
    obtain ⟨j,rfl⟩:=fs.complete H hf
    have sub:fs.face i≤ fs.face j:=by
      intro x hx
      obtain ⟨a,ha,w,hw,ew⟩:=(zz03 Q x).mp (face_le (fs.isFace i) hx)
      have pos:0<(a:ℚ):=by exact_mod_cast ha
      have hwF:zToQ w∈ fs.face i:=ew ▸ (fs.face i).smul_mem pos.le hx
      apply unscale pos
      rw [ew]
      apply dir w hw
      simpa only [t,add_assoc] using best l _ (P.add_mem (hp l) ⟨hw,hwF⟩)
    rcases (fs.order j i sub).lt_or_eq with earlier | rfl
    · exact False.elim (mem.1.2 j earlier safe)
    · refine ⟨l,k,g.strictMono hmn,r,⟨hr,dir r hr ?_⟩,eqn⟩
      calc
        cost (t l)≤ cost (t k):=hg m n hmn.le
        _≤ cost (z k+ p l):=best k _ (hp l)
        _=cost (t l+ r):=by rw [eqn,add_right_comm (z l) r]
  · intro bound i hi
    apply le_antisymm _ (Set.empty_subset _)
    intro x hx
    obtain ⟨⟨hy,_⟩,ha⟩:=(test i).mp hx
    obtain ⟨b,hb,q,hq,rfl⟩:=bound hy
    have hp:q∈ facePeriods Q (fs.face i):=by rw [hi]; exact ⟨hq,zz05 hq⟩
    exact False.elim (ha q hp (by simpa only [sub_add_cancel] using hb))
theorem zz6i {fs:FaceEnumeration (coneOf Q)}
  {S:Fin fs.length→ Set (ZVec d)} (h:FaceStrippingSpec Q X Y fs S)
  {i j:Fin fs.length} (hij:i< j) {x:ZVec d} (hx:x∈ S j):
  ∃ q∈ facePeriods Q (fs.face i),x+ q∈ X:=by
 rw [h.recursive_eq] at hx
 have ht:=(strip_test fs (fun k=>(h.residual _ k.isLt.le).1.cylindric) j).mp hx
 by_contra hn
 exact ht.1.2 i hij (fun q hq hmem=>hn ⟨q,hq,hmem⟩)
end BvasReach.M4
end
section
namespace BvasReach.M4
open BranchingVAS
open scoped Pointwise
variable {d:ℕ} {b:Bvas d}
def NodePath (W:Finset (DirectedIRun b)) (u v:DirectedIRun b):Prop:=
  ∃ (hu:u∈ W) (hv:v∈ W),
    Relation.ReflTransGen (fun x y : ↥W=>DirectedEdge x.val y.val)
      ⟨u,hu⟩ ⟨v,hv⟩
def Homogeneous (W:Finset (DirectedIRun b)):Prop:=
 ∀ u v,NodePath W u v→ NodePath W v u→ u.cone=v.cone
structure IsBottomSCC (W Γ:Finset (DirectedIRun b)):Prop where
 nonempty:Γ.Nonempty
 subset:Γ⊆ W
 connected:∀ u∈ Γ,∀ v∈ Γ,NodePath Γ u v
 closed_edges:∀ u∈ Γ,∀ v∈ W,DirectedEdge u v→ v∈ Γ
structure SafetyWitness (b:Bvas d) (Φ:Set (NVec d)) where
 attractor:Set (NVec d)
 nodes:Finset (DirectedIRun b)
 semilinear:IsSemilinearSet attractor
 isAttractor:Attractor b attractor
 safe:attractor⊆ Φ
 homogeneous:Homogeneous nodes
 covers:∀ r:IRun b,r.tgt∈ attractor∨ ∃ w∈ nodes,r∈ w.concretization
noncomputable def rank (W:Finset (DirectedIRun b)):Fin (d+1)→ ℕ:=by
 classical
 exact fun i=>(W.filter (fun w=>w.cone.dim=i.val)).card
def RankLT (u v:Fin (d+1)→ ℕ):Prop:=
 ∃ i,u i< v i∧ ∀ j,i< j→ u j=v j
def WitnessLT (U W:Finset (DirectedIRun b)):Prop:=
 RankLT (rank U) (rank W)
theorem zz94:WellFounded (@RankLT d):=by
 have hwf:WellFounded
   ((· < ·):Colex (Fin (d+1)→ ℕ)→ Colex (Fin (d+1)→ ℕ)→ Prop):=
  wellFounded_lt
 refine Subrelation.wf ?_
  (InvImage.wf (fun u:Fin (d+1)→ ℕ=>toColex u) hwf)
 intro u v huv
 obtain ⟨i,hlt,heq⟩:=huv
 change ∃ i:Fin (d+1),(∀ j,i< j→ u j=v j)∧ u i< v i
 exact ⟨i,heq,hlt⟩
theorem zz6w:WellFounded (@WitnessLT d b):=by
 exact InvImage.wf (@rank d b) (zz94 (d:=d))
open scoped BigOperators in
private theorem zz6g (d:ℕ):
  ∃ C:RatCone d,C.FG∧ ∀ x:QVec d,x∈ C↔0≤ x:=by
 classical
 let e (i:Fin d):QVec d:=fun j=>if i=j then 1 else 0
 have hcoords (a:QVec d):(∑ i,a i• e i)=a:=by
  funext j
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,e,mul_ite]
 refine ⟨coneSpan (Set.range e),MinkowskiWeylAux.zz9y e,?_⟩
 intro x
 rw [MinkowskiWeylAux.zz2u]
 constructor
 ·rintro ⟨a,ha,hax⟩
  have heq:a=x:=(hcoords a).symm.trans hax
  rw [← heq]
  exact ha
 ·intro hx
  exact ⟨x,hx,hcoords x⟩
theorem zz72 (b:Bvas d) (Φ:Set (NVec d)):
  ∃ s:SafetyWitness b Φ,s.attractor = ∅ := by
 classical
 obtain ⟨C,hfg,hC⟩:=zz6g d
 obtain ⟨B,hB⟩:=zz0e (irunEmb_wqo (b:=b))
 let node (a:IRun b):DirectedIRun b:=
  ⟨a,C,hfg,fun x hx=>(hC x).1 hx⟩
 refine ⟨{
  attractor := ∅
  nodes:=B.image node
  semilinear:=IsSemilinearSet.empty
  isAttractor:=attractor_empty b
  safe:=Set.empty_subset _
  homogeneous:=?_
  covers:=?_
 },rfl⟩
 ·intro u v huv _
  obtain ⟨hu,hv,_⟩:=huv
  obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hu
  obtain ⟨c,_,rfl⟩:=Finset.mem_image.mp hv
  rfl
 ·intro r
  obtain ⟨a,ha,har⟩:=hB r
  refine Or.inr ⟨node a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,?_⟩
  change IRunEmb a r∧ zToQ (toZ r.tgt - toZ a.tgt)∈ C
  refine ⟨har,(hC _).2 ?_⟩
  intro i
  have ht:a.val.tgt≤ r.val.tgt:=RunEmb.tgt_le har
  have hi:a.tgt i≤ r.tgt i:=ht i
  have hz:(0:ℤ)≤(r.tgt i:ℤ) - (a.tgt i:ℤ):=by omega
  change (0:ℚ)≤(((r.tgt i:ℤ) - (a.tgt i:ℤ):ℤ):ℚ)
  exact_mod_cast hz
theorem zz64 {Φ:Set (NVec d)} (s:SafetyWitness b Φ)
  (he:s.nodes = ∅):IsInductive b s.attractor:=by
 apply (zz2i s.isAttractor).2
 intro x hx
 let r:IRun b:=
  ⟨⟨x, .leaf x⟩,(zz01 (Initial b) x).2 hx⟩
 rcases s.covers r with hr | ⟨w,hw,_⟩
 ·exact hr
 ·simp [he] at hw
theorem zz9u (W:Finset (DirectedIRun b)) (hW:W.Nonempty):
  ∃ Γ:Finset (DirectedIRun b),IsBottomSCC W Γ:=by
 classical
 let candidates:Set (Finset (DirectedIRun b)):=
  {S | S.Nonempty∧ S⊆ W ∧
   ∀ u∈ S,∀ v∈ W,DirectedEdge u v→ v∈ S}
 have hself:W∈ candidates:=
  ⟨hW,fun _ hx=>hx,fun _ _ _ hv _=>hv⟩
 obtain ⟨Γ,hΓ,hmin⟩:=Finset.lt_wf.has_min candidates ⟨W,hself⟩
 obtain ⟨hne,hsub,hclosed⟩:=hΓ
 refine ⟨Γ,⟨hne,hsub,?_,hclosed⟩⟩
 intro u hu v hv
 let R:=Γ.filter (NodePath Γ u)
 have memR (z:DirectedIRun b):
   z∈ R↔ z∈ Γ∧ NodePath Γ u z:=
  Finset.mem_filter
 have hRu:u∈ R:=(memR u).2 ⟨hu,hu,hu, .refl⟩
 have hRsub:R⊆ Γ:=by
  intro z hz
  exact ((memR z).1 hz).1
 have hRc:R∈ candidates:=by
  refine ⟨⟨u,hRu⟩,fun z hz=>hsub (hRsub hz),?_⟩
  intro z hz t ht he
  obtain ⟨hzΓ,hu',hz',p⟩:=(memR z).1 hz
  have htΓ:t∈ Γ:=hclosed z hzΓ t ht he
  exact (memR t).2 ⟨htΓ,hu',htΓ,p.tail he⟩
 have hRΓ:R=Γ:=by
  by_contra hne'
  exact hmin R hRc (lt_of_le_of_ne hRsub hne')
 have hvR:v∈ R:=by simpa only [hRΓ] using hv
 exact ((memR v).1 hvR).2
noncomputable def sccPeriodsZ (Γ:Finset (DirectedIRun b)):
  AddSubmonoid (ZVec d):=
 ⨆ w : ↥Γ,w.val.linearPeriods
noncomputable def sccPeriods (Γ:Finset (DirectedIRun b)):
  AddSubmonoid (NVec d):=
 (sccPeriodsZ Γ).comap natToInt
def sccEnvelope (Γ:Finset (DirectedIRun b)):Set (NVec d):=
 ⋃ w∈ Γ,linearEnvelope w
private theorem zz3b {S T:Finset (DirectedIRun b)}
  (hST:S⊆ T) {u v:DirectedIRun b} (p:NodePath S u v):
  NodePath T u v:=by
 obtain ⟨hu,hv,hp⟩:=p
 let f (x : ↥S) : ↥T:=⟨x.val,hST x.property⟩
 refine ⟨hST hu,hST hv,?_⟩
 exact Relation.ReflTransGen.lift
  (r:=fun x y : ↥S=>DirectedEdge x.val y.val)
  (p:=fun x y : ↥T=>DirectedEdge x.val y.val)
  f (fun _ _ he=>he) _ _ hp
private theorem zz4o {Γ:Finset (DirectedIRun b)}
  (hC:∀ x y : ↥Γ,x.val.cone=y.val.cone)
  {x y : ↥Γ}
  (p:Relation.ReflTransGen (fun a c : ↥Γ=>DirectedEdge a.val c.val) x y):
  x.val.linearPeriods≤ y.val.linearPeriods:=by
 induction p with
 | refl=>exact le_rfl
 | @tail a c _ he ih =>
   exact le_trans ih (zz1j he (hC a c).le)
theorem zz34 {W Γ:Finset (DirectedIRun b)}
  (hW:Homogeneous W) (hΓ:IsBottomSCC W Γ):
  ∀ w∈ Γ,sccPeriodsZ Γ=w.linearPeriods:=by
 have hC (x y : ↥Γ):x.val.cone=y.val.cone:=
  hW x.val y.val
   (zz3b hΓ.subset
    (hΓ.connected x.val x.property y.val y.property))
   (zz3b hΓ.subset
    (hΓ.connected y.val y.property x.val x.property))
 intro w hw
 unfold sccPeriodsZ
 apply le_antisymm
 ·apply iSup_le
  intro x
  obtain ⟨_,_,hp⟩:=hΓ.connected x.val x.property w hw
  intro z hz
  exact zz4o hC hp hz
 ·intro z hz
  exact AddSubmonoid.mem_iSup_of_mem (S:=fun x : ↥Γ=>x.val.linearPeriods) ⟨w,hw⟩ hz
private theorem zz3k (w:DirectedIRun b):
  coneOf w.linearPeriods≤ w.cone:=by
 have hcone:coneOf w.periods≤ w.cone:=
  MinkowskiWeylAux.zz0j w.periods w.cone (fun _ hp=>hp.2)
 have hsub:(coneOf w.periods:Set (QVec d))⊆(w.cone:Set (QVec d)):=by
  intro x hx
  exact hcone hx
 apply MinkowskiWeylAux.zz0j
 intro z hz
 exact closure_minimal hsub (zz3i w.cone_fg)
  ((zz0c w.periods z).1 hz).2
theorem zz4m {W Γ:Finset (DirectedIRun b)}
  (hW:Homogeneous W) (hΓ:IsBottomSCC W Γ):
  (sccPeriodsZ Γ).FG∧ Full (sccPeriodsZ Γ) ∧
  (sccPeriods Γ).FG∧(sccPeriods Γ).map natToInt=sccPeriodsZ Γ ∧
  FinitaryCylindric (sccPeriods Γ) (sccEnvelope Γ) ∧
  ∀ w∈ Γ,coneOf (sccPeriodsZ Γ)≤ w.cone:=by
 classical
 have hZ:=zz34 hW hΓ
 have hN (w:DirectedIRun b) (hw:w∈ Γ):
   sccPeriods Γ=linearPeriodsNat w:=by
  unfold sccPeriods linearPeriodsNat
  rw [hZ w hw]
 obtain ⟨w₀,hw₀⟩:=hΓ.nonempty
 have hfg:(sccPeriodsZ Γ).FG:=by
  rw [hZ w₀ hw₀]
  exact zz21 w₀
 have hfull:Full (sccPeriodsZ Γ):=by
  rw [hZ w₀ hw₀]
  exact (zz5q (zz21 w₀)).2
   (zz88 w₀.periods)
 have hmap:(sccPeriods Γ).map natToInt=sccPeriodsZ Γ:=by
  rw [hN w₀ hw₀,hZ w₀ hw₀]
  exact (zz1p w₀).2
 refine ⟨hfg,hfull,?_,hmap,?_,?_⟩
 ·
  apply AddSubmonoid.FG.map_injective natToInt zz06
  rwa [hmap]
 ·refine ⟨Γ.image (fun w=>w.base.tgt),?_⟩
  ext x
  simp only [sccEnvelope,Set.mem_iUnion]
  constructor
  ·rintro ⟨w,hw,hx⟩
   unfold linearEnvelope at hx
   rw [← hN w hw] at hx
   obtain ⟨a,ha,p,hp,hap⟩:=hx
   have ha':a=w.base.tgt:=Set.mem_singleton_iff.mp ha
   exact ⟨a,Finset.mem_image.mpr ⟨w,hw,ha'.symm⟩,p,hp,hap⟩
  ·rintro ⟨a,ha,p,hp,rfl⟩
   obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp ha
   refine ⟨w,hw,?_⟩
   unfold linearEnvelope
   rw [← hN w hw]
   exact ⟨w.base.tgt,rfl,p,hp,rfl⟩
 ·intro w hw
  rw [hZ w hw]
  exact zz3k w
noncomputable def replaceNodes (W Γ N:Finset (DirectedIRun b)):
  Finset (DirectedIRun b):=by
 classical
 exact (W \ Γ)∪ N
theorem replaceNodes_lt {W Γ N:Finset (DirectedIRun b)} {k:ℕ}
  (hk:k≤ d) (hne:Γ.Nonempty) (hsub:Γ⊆ W)
  (hold:∀ w∈ Γ,w.cone.dim=k)
  (hnew:∀ w∈ N,w.cone.dim< k):
  WitnessLT (replaceNodes W Γ N) W:=by
 classical
 let R:=replaceNodes W Γ N
 let layer (S:Finset (DirectedIRun b)) (n:ℕ):=
  S.filter (fun w=>w.cone.dim=n)
 have mem_layer (w:DirectedIRun b) (n:ℕ) (hn:k≤ n):
   w∈ layer R n↔ w∈ layer W n∧ w∉ Γ:=by
  simp only [layer,R,replaceNodes,Finset.mem_filter,
   Finset.mem_union,Finset.mem_sdiff]
  constructor
  ·rintro ⟨hs | hN,hd⟩
   ·exact ⟨⟨hs.1,hd⟩,hs.2⟩
   ·exfalso
    have hlt:=hnew w hN
    omega
  ·rintro ⟨⟨hw,hd⟩,hΓ⟩
   exact ⟨Or.inl ⟨hw,hΓ⟩,hd⟩
 refine ⟨(⟨k,by omega⟩:Fin (d+1)),?_,?_⟩
 ·change (layer R k).card<(layer W k).card
  apply Finset.card_lt_card
  apply lt_of_le_of_ne
  ·intro w hw
   exact ((mem_layer w k le_rfl).1 hw).1
  ·intro heq
   obtain ⟨w,hw⟩:=hne
   have hwW:w∈ layer W k:=
    Finset.mem_filter.mpr ⟨hsub hw,hold w hw⟩
   have hwR:w∈ layer R k:=by simpa only [heq] using hwW
   exact ((mem_layer w k le_rfl).1 hwR).2 hw
 ·intro j hj
  have hj':k< j.val:=hj
  change (layer R j.val).card=(layer W j.val).card
  apply congrArg Finset.card
  ext w
  rw [mem_layer w j.val hj'.le]
  constructor
  ·exact And.left
  ·intro hw
   refine ⟨hw,?_⟩
   intro hΓ
   have hd:w.cone.dim=j.val:=(Finset.mem_filter.mp hw).2
   have hk':=hold w hΓ
   omega
end BvasReach.M4
end
section
namespace BvasReach.M4
open BranchingVAS
open scoped Pointwise
variable {d:ℕ} {b:Bvas d} {Φ:Set (NVec d)}
variable {W Γ:Finset (DirectedIRun b)}
private theorem pathInd {u v:DirectedIRun b} (p:NodePath W u v)
  {P:DirectedIRun b→ Prop} (start:u∈ W→ P u)
  (step:∀ x∈ W,∀ y∈ W,DirectedEdge x y→ P x→ P y):P v:=by
 obtain ⟨hu,_,h⟩:=p
 have walk {a z : ↥W}
   (t:Relation.ReflTransGen (fun i j : ↥W=>DirectedEdge i.val j.val) a z):
   P a.val→ P z.val:=by
  induction t with
  | refl=>exact id
  | @tail x y _ e ih=>exact fun ha=>step _ x.property _ y.property e (ih ha)
 exact walk h (start hu)
private theorem zza7 {V:Finset (DirectedIRun b)} {P:DirectedIRun b→ Prop}
  (mem:∀ x∈ W,P x→ x∈ V)
  (back:∀ x∈ W,∀ y∈ W,DirectedEdge x y→ P y→ P x)
  {u v:DirectedIRun b} (p:NodePath W u v):P v→ P u∧ NodePath V u v:=by
 apply pathInd p (P:=fun z=>P z→ P u∧ NodePath V u z)
 ·intro hu h
  exact ⟨h,mem u hu h,mem u hu h, .refl⟩
 ·intro x hx y hy e ih h
  obtain ⟨ha,huV,_,t⟩:=ih (back x hx y hy e h)
  exact ⟨ha,huV,mem y hy h,t.tail e⟩
private theorem inEnvelope {x:NVec d}:
  x∈ sccEnvelope Γ↔ ∃ v∈ Γ,x∈ linearEnvelope v:=by
 simp only [sccEnvelope,Set.mem_iUnion,exists_prop]
private theorem runEnvelope {v:DirectedIRun b} {r:IRun b}
  (hr:r∈ v.concretization):r.tgt∈ linearEnvelope v:=by
 have ht:r.tgt∈ directedTargets v:=⟨r,hr,rfl⟩
 rw [zz53] at ht
 obtain ⟨a,ha,p,hp,he⟩:=ht
 exact ⟨a,ha,p,zz0t v.periods (show natToInt p∈ v.periods from hp),he⟩
private theorem alongSubrun {A:Set (NVec d)} (hA:Attractor b A)
  {a c:IRun b} (e:Subrun a.val c.val) {p:NVec d}
  (ha:a.tgt+ p∈ A):c.tgt+ p∈ A:=by
 obtain ⟨C,he⟩:=e
 have hC:C.SideIn (Initial b):=by
  apply C.zz0f a.val.2
  rw [he]
  exact c.property
 apply hA
 rw [zz3d]
 exact reachOne_iff_context.mpr ⟨_,ha,C.raise p,
  (C.raise p).sideIn_mono ((C.zz1t p (Initial b)).mpr hC) (fun _ hz=>Or.inr hz)⟩
private theorem bottomStep (s:SafetyWitness b Φ) (hr:ReachSet b⊆ Φ)
  (hΓ:IsBottomSCC s.nodes Γ) {w:DirectedIRun b} (hw:w∈ Γ):
  ReachOne b (directedTargets w) (s.attractor∪ ReachSet b) ⊆
   s.attractor∪(sccEnvelope Γ∩ Φ):=by
 classical
 intro y hy
 obtain ⟨ρ,pre,x,post,hsrc,hx,hpre,hpost⟩:=mem_reachOne_iff_split.mp hy
 obtain ⟨r,hrw,rfl⟩:=hx
 have hall:LeavesIn (s.attractor∪ ReachSet b) ρ.src:=by
  rw [hsrc]
  exact (zz00 _ _ _).mpr ⟨hpre,(zz1z _ _ _).mpr
   ⟨Or.inr (mem_reachSet_iff_irun.mpr ⟨r,rfl⟩),hpost⟩⟩
 by_cases hit:LeavesHit s.attractor ρ.src
 ·exact Or.inl ((attractor_iff_reachSet.mp s.isAttractor) ⟨ρ,hall,hit⟩)
 have hi:y∈ ReachOne b (directedTargets w) (Initial b):=by
  have h:=LeavesIn.zz7o hall hit
  rw [hsrc] at h
  obtain ⟨hl,ht⟩:=(zz00 _ _ _).mp h
  rw [← zz7t]
  exact mem_reachOne_iff_split.mpr
   ⟨ρ,pre,_,post,hsrc,⟨r,hrw,rfl⟩,hl,((zz1z _ _ _).mp ht).2⟩
 obtain ⟨_,⟨a,ha,rfl⟩,C,hC⟩:=reachOne_iff_context.mp hi
 let t:IRun b:=⟨⟨y,C.plug a.val.2⟩,C.zz2p hC a.val.2 a.property⟩
 rcases s.covers t with h | ⟨v,hv,ht⟩
 ·exact Or.inl h
 ·have edge:DirectedEdge w v:=⟨a,ha,t,ht,C,rfl⟩
  exact Or.inr ⟨inEnvelope.mpr ⟨v,hΓ.closed_edges w hw v hv edge,runEnvelope ht⟩,
   hr (mem_reachSet_iff_irun.mpr ⟨t,rfl⟩)⟩
private theorem expandRegion (s:SafetyWitness b Φ) (hΦ:IsSemilinearSet Φ)
    (hr:ReachSet b⊆ Φ) (hΓ:IsBottomSCC s.nodes Γ)
    {w:DirectedIRun b} (hw:w∈ Γ):
    ∃ R:Set (NVec d),let X:=R∩ sccEnvelope Γ
      Attractor b R∧ FinitaryCylindric (sccPeriods Γ) X ∧
      Attractor b (s.attractor∪ X)∧ s.attractor∪ X⊆ Φ ∧
      zImage (sccEnvelope Γ)⊆ zImage X - (sccPeriodsZ Γ:Set (ZVec d)):=by
  let Q:=sccPeriods Γ
  let E:=sccEnvelope Γ
  let I:=s.attractor∪ ReachSet b
  let T:=s.attractor∪(E∩ Φ)
  obtain ⟨_,_,hfg,_,hfin,_⟩:=zz4m s.homogeneous hΓ
  have common {v:DirectedIRun b} (hv:v∈ Γ):linearPeriodsNat v=Q:=by
    change v.linearPeriods.comap natToInt=(sccPeriodsZ Γ).comap natToInt
    rw [zz34 s.homogeneous hΓ v hv]
  have offset {v:DirectedIRun b} (hv:v∈ Γ) {x:NVec d}
      (hx:x∈ linearEnvelope v):∃ k∈ Q,v.base.tgt+ k=x:=by
    obtain ⟨a,ha,k,hk,he⟩:=hx
    have eq:a=v.base.tgt:=ha
    exact ⟨k,by rw [← common hv]; exact hk,eq ▸ he⟩
  let P:=w.periods.comap natToInt
  have hm:P.map natToInt=w.periods:=(zz1p w).1
  have hlin:closedLinNat P=Q:=by rw [closedLinNat,hm]; exact common hw
  have hind:=zz32 s.isAttractor
  have hT:IsSemilinearSet T:=
    s.semilinear.union ((zz0w hfg hfin).inter hΦ)
  obtain ⟨p,hp,hsafe⟩:=zz65 b s.semilinear hind w.base.tgt P
    (by rw [hm]; exact zz0l w) T hT
    (by simpa only [zz53] using bottomStep s hr hΓ hw) (by
      rw [hlin]
      rintro x (ha | ⟨he,_⟩)
      · exact ⟨x,Or.inl ha,0,Q.zero_mem,add_zero _⟩
      · obtain ⟨v,hv,hx⟩:=inEnvelope.mp he
        obtain ⟨k,hk,eq⟩:=offset hv hx
        exact ⟨v.base.tgt,Or.inr (mem_reachSet_iff_irun.mpr ⟨v.base,rfl⟩),k,hk,eq⟩)
  rw [hlin] at hsafe
  let B:Set (NVec d):={w.base.tgt+ p}+(Q:Set (NVec d))
  let R:=ReachMany b B I
  have hA:Attractor b R:=by
    intro y hy
    apply zz5r (b:=b) (X:=B) (Y:=I)
    exact zz5h (fun _ hz=>hz) (fun _ hz=>Or.inr (zz04 hz)) hy
  have cyl:Cylindric Q R:=by
    have base:Cylindric Q B:=by
      rintro _ ⟨_,⟨a,ha,k,hk,rfl⟩,q,hq,rfl⟩
      exact ⟨a,ha,k+ q,Q.add_mem hk hq,(add_assoc ..).symm⟩
    change Cylindric Q (ReachMany b B I)
    rw [zz3d]
    rintro _ ⟨z,hz,q,hq,rfl⟩
    obtain ⟨x,hx,C,hC⟩:=reachOne_iff_context.mp hz
    exact reachOne_iff_context.mpr ⟨x+ q,base ⟨x,hx,q,hq,rfl⟩,
      C.raise q,(C.zz1t q (B∪ I)).mpr hC⟩
  have interCyl:Cylindric Q (R∩ E):=by
    rintro _ ⟨y,⟨hy,he⟩,q,hq,rfl⟩
    exact ⟨cyl ⟨y,hy,q,hq,rfl⟩,hfin.cylindric ⟨y,he,q,hq,rfl⟩⟩
  refine ⟨R,hA,zz1i hfg interCyl hfin (fun _ hx=>hx.2),?_,?_,?_⟩
  · have eq:s.attractor∪(R∩ E)=s.attractor∪ R:=by
      ext x
      have bound:x∈ R→ x∈ s.attractor∨(x∈ E∧ x∈ Φ):=fun h=>hsafe h
      change (_∨ _∧ _)↔ _∨ _
      tauto
    rw [eq]
    exact attractor_extend s.isAttractor hind (fun _ hx=>Or.inl hx)
  · rintro x (ha | ⟨hx,_⟩)
    · exact s.safe ha
    · exact Or.elim (hsafe hx) (fun ha=>s.safe ha) (fun h=>h.2)
  · let Touch (v:DirectedIRun b):=∃ q∈ Q,v.base.tgt+ q∈ R
    have enter {v:DirectedIRun b} (hv:v∈ Γ) {x q:NVec d}
        (hx:x∈ linearEnvelope v) (hit:v.base.tgt+ q∈ R):x+ q∈ R:=by
      obtain ⟨k,hk,rfl⟩:=offset hv hx
      exact cyl ⟨_,hit,k,hk,by change (v.base.tgt+ q)+ k=_; ac_rfl⟩
    have seed:Touch w:=by
      refine ⟨p,?_,zzaj b B I ⟨_,rfl,0,Q.zero_mem,add_zero _⟩⟩
      rw [← common hw]
      exact zz0t w.periods hp
    have touch {v:DirectedIRun b} (hv:v∈ Γ):Touch v:=by
      apply pathInd (hΓ.connected w hw v hv) (P:=Touch) (fun _=>seed)
      rintro i hi j hj ⟨a,ha,c,hc,edge⟩ ⟨q,hq,hit⟩
      obtain ⟨k,hk,eq⟩:=offset hj (runEnvelope hc)
      refine ⟨k+ q,Q.add_mem hk hq,?_⟩
      rw [← add_assoc,eq]
      exact alongSubrun hA edge (enter hi (runEnvelope ha) hit)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨v,hv,he⟩:=inEnvelope.mp hx
    obtain ⟨q,hq,hit⟩:=touch hv
    exact ⟨natToInt (x+ q),⟨_,⟨enter hv he hit,hfin.cylindric ⟨x,hx,q,hq,rfl⟩⟩,rfl⟩,
      natToInt q,hq,by simp⟩
private theorem liftFinitary {Q:AddSubmonoid (NVec d)} {A:Set (NVec d)}
  (h:FinitaryCylindric Q A):FinitaryCylindric (Q.map natToInt) (zImage A):=by
 classical
 obtain ⟨B,rfl⟩:=h
 refine ⟨B.image (fun a=>natToInt a),?_⟩
 rw [Finset.coe_image]
 exact Set.image_add natToInt
private theorem liftMem {A:Set (NVec d)} {x:NVec d}:
  natToInt x∈ zImage A↔ x∈ A:=
 ⟨fun ⟨y,hy,he⟩=>zz06 he ▸ hy,fun h=>⟨x,h,rfl⟩⟩
private structure StripNode (Γ:Finset (DirectedIRun b)) (F:RatCone d)
  (S:Set (ZVec d)) (u:DirectedIRun b):Prop where
 face:u.cone=F
 base_mem:toZ u.base.tgt∈ S
 origin:∃ w∈ Γ,u.concretization⊆ w.concretization
 targets:∀ r∈ u.concretization,toZ r.tgt∈ S
private theorem stripBasis (hW:Homogeneous W) (hΓ:IsBottomSCC W Γ)
    {F:RatCone d} (hf:IsFace (coneOf (sccPeriodsZ Γ)) F)
    {S:Set (ZVec d)} (hs:FinitaryCylindric (facePeriods (sccPeriodsZ Γ) F) S):
    ∃ N:Finset (DirectedIRun b),(∀ u∈ N,StripNode Γ F S u) ∧
      ∀ r:IRun b,(∃ w∈ Γ,r∈ w.concretization)→ toZ r.tgt∈ S →
        ∃ u∈ N,r∈ u.concretization:=by
  classical
  obtain ⟨fg,_,_,_,_,cones⟩:=zz4m hW hΓ
  have sub:F≤ coneOf (sccPeriodsZ Γ):=by
    obtain ⟨_,_,h⟩:=hf
    exact fun x hx=>((h x).mp hx).1
  obtain ⟨w₀,hw₀⟩:=hΓ.nonempty
  let D:=facePeriods (sccPeriodsZ Γ) F
  let A:={r:IRun b // (∃ w∈ Γ,r∈ w.concretization)∧ toZ r.tgt∈ S}
  let node (a:A):DirectedIRun b:=
    { base:=a.val
      cone:=F
      cone_fg:=face_fg (coneOf_fg fg) hf
      cone_nonneg:=fun x hx=>w₀.cone_nonneg x (cones w₀ hw₀ (sub hx)) }
  let L (a c:A):=IRunEmb a.val c.val∧ PLe D (toZ a.val.tgt) (toZ c.val.tgt)
  letI:IsPreorder (IRun b) (@IRunEmb d b):=
    { refl:=zz1u,trans:=fun _ _ _ h k=>zz2q h k }
  letI:IsPreorder A L:=
    { refl:=fun a=>⟨zz1u _,PLe.refl D _⟩
      trans:=fun _ _ _ h k=>⟨zz2q h.1 k.1,PLe.trans h.2 k.2⟩ }
  have order:WellQuasiOrdered L:=by
    intro f
    have ht:=hs.wqo (zz8e fg hf)
    exact ((irunEmb_wqo (b:=b)).prod ht)
      (fun n=>((f n).val,(⟨toZ (f n).val.tgt,(f n).property.2⟩ : ↥S)))
  obtain ⟨B,basis⟩:=zz0e order
  refine ⟨B.image node,?_,?_⟩
  · intro u hu
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨w,hw,hbase⟩:=a.property.1
    have leCone:=le_trans sub (cones w hw)
    obtain ⟨runs,periods⟩:=directed_rebase hbase
    refine ⟨rfl,a.property.2,⟨w,hw,fun r hr=>runs ⟨hr.1,leCone hr.2⟩⟩,?_⟩
    intro r hr
    have hd:toZ r.tgt - toZ a.val.tgt∈ D:=by
      refine ⟨?_,hr.2⟩
      rw [zz34 hW hΓ w hw]
      exact periods ⟨⟨r,hr.1,rfl⟩,leCone hr.2⟩
    exact hs.cylindric ⟨_,a.property.2,_,hd,by
      change toZ a.val.tgt+(toZ r.tgt - toZ a.val.tgt)=toZ r.tgt
      abel⟩
  · intro r hr hz
    obtain ⟨a,ha,emb,p,hp,eq⟩:=basis (⟨r,hr,hz⟩:A)
    have he:toZ r.tgt=toZ a.val.tgt+ p:=eq
    have hd:toZ r.tgt - toZ a.val.tgt=p:=by rw [he]; abel
    refine ⟨node a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,emb,?_⟩
    change zToQ (toZ r.tgt - toZ a.val.tgt)∈ F
    rw [hd]
    exact hp.2
private theorem zz9b {O:Finset (DirectedIRun b)} {n:ℕ}
  {N:Fin n→ Finset (DirectedIRun b)} {F:Fin n→ RatCone d}
  (hO:Homogeneous O) (inj:Function.Injective F)
  (label:∀ i,∀ u∈ N i,u.cone=F i)
  (old:∀ u∈ W,(¬ ∃ i,u∈ N i)→ u∈ O)
  (step:∀ i,∀ u∈ N i,∀ v∈ W,DirectedEdge u v→ ∃ j,v∈ N j∧ i≤ j):
  Homogeneous W:=by
 classical
 have forward {u v i} (p:NodePath W u v) (hi:u∈ N i):
   ∃ j,v∈ N j∧ i≤ j:=by
  apply pathInd p (P:=fun z=>∃ j,z∈ N j∧ i≤ j) (fun _=>⟨i,hi,le_rfl⟩)
  rintro x _ y hy e ⟨k,hk,hik⟩
  obtain ⟨j,hj,hkj⟩:=step k x hk y hy e
  exact ⟨j,hj,hik.trans hkj⟩
 have backward {u v} (p:NodePath W u v):=zza7
  (P:=fun x=>¬ ∃ i,x∈ N i) old (by
   rintro x _ y hy e hn ⟨i,hi⟩
   obtain ⟨j,hj,_⟩:=step i x hi y hy e
   exact hn ⟨j,hj⟩) p
 intro u v hp hq
 by_cases hu:∃ i,u∈ N i
 ·obtain ⟨i,hi⟩:=hu
  obtain ⟨j,hj,hij⟩:=forward hp hi
  obtain ⟨k,hk,hjk⟩:=forward hq hj
  have eq:k=i:=inj ((label k u hk).symm.trans (label i u hi))
  subst k
  exact (label i u hi).trans ((congrArg F (le_antisymm hij hjk)).trans (label j v hj).symm)
 ·obtain ⟨hv,q⟩:=backward hq hu
  exact hO u v (backward hp hv).2 q
theorem zz92 (s:SafetyWitness b Φ) (hΦ:IsSemilinearSet Φ)
  (hr:ReachSet b⊆ Φ) (hne:s.nodes.Nonempty):
  ∃ t:SafetyWitness b Φ,WitnessLT t.nodes s.nodes:=by
 classical
 obtain ⟨Γ,hΓ⟩:=zz9u s.nodes hne
 obtain ⟨w,hw⟩:=hΓ.nonempty
 obtain ⟨R,hR,hX,attract,safe,cofinal⟩:=expandRegion s hΦ hr hΓ hw
 let E:=sccEnvelope Γ
 let X:=R∩ E
 let Q:=sccPeriodsZ Γ
 obtain ⟨fg,full,fgN,hmap,env,cones⟩:=zz4m s.homogeneous hΓ
 obtain ⟨fs⟩:=zz6s (coneOf_fg fg)
 let S:=strips Q fs (zImage X) (zImage E)
 have lifted {A:Set (NVec d)} (h:FinitaryCylindric (sccPeriods Γ) A):
   FinitaryCylindric Q (zImage A):=by
  rw [show Q=(sccPeriods Γ).map natToInt from hmap.symm]; exact liftFinitary h
 have hs:FaceStrippingSpec Q (zImage X) (zImage E) fs S:=
  face_stripping fg full (lifted hX) (lifted env)
   (fun _ ⟨x,hx,he⟩=>⟨x,hx.2,he⟩) fs
 choose N spec cover using fun i=>stripBasis s.homogeneous hΓ (fs.isFace i) (hs.finitary i)
 let U:=Finset.univ.biUnion N
 let W:=replaceNodes s.nodes Γ U
 have memU {u}:u∈ U↔ ∃ i,u∈ N i:=by simp [U]
 have memW {u}:u∈ W↔(u∈ s.nodes∧ u∉ Γ)∨ ∃ i,u∈ N i:=by
  simp only [W,replaceNodes,Finset.mem_union,Finset.mem_sdiff,memU]
 have advance (i) (u) (hu:u∈ N i) (v) (hv:v∈ W) (edge:DirectedEdge u v):
   ∃ j,v∈ N j∧ i≤ j:=by
  obtain ⟨a,ha,c,hc,e⟩:=edge
  rcases memW.mp hv with ⟨hv,hout⟩ | ⟨j,hj⟩
  ·obtain ⟨z,hz,sub⟩:=(spec i u hu).origin
   exact (hout (hΓ.closed_edges z hz v hv ⟨a,sub ha,c,hc,e⟩)).elim
  ·refine ⟨j,hj,le_of_not_gt ?_⟩
   intro hji
   obtain ⟨q,hq,hit⟩:=
    zz6i hs hji ((spec i u hu).targets a ha)
   have hqQ:q∈(sccPeriods Γ).map natToInt:=by rw [hmap]; exact hq.1
   obtain ⟨p,_,rfl⟩:=hqQ
   have source:a.tgt+ p∈ X:=liftMem.mp (by rw [zz0g]; exact hit)
   have dest:natToInt (c.tgt+ p)∈ S j:=by
    rw [zz0g]
    exact (hs.finitary j).cylindric ⟨_,(spec j v hj).targets c hc,_,hq,rfl⟩
   have diff:natToInt (c.tgt+ p)∈ zImage E \ zImage X:=by
    rw [← hs.covers]
    exact Set.mem_iUnion.mpr ⟨j,dest⟩
   exact diff.2 (liftMem.mpr ⟨alongSubrun hR e source.1,liftMem.mp diff.1⟩)
 refine ⟨{
  attractor:=s.attractor∪ X
  nodes:=W
  semilinear:=s.semilinear.union (zz0w fgN hX)
  isAttractor:=attract
  safe:=safe
  homogeneous:=zz9b s.homogeneous fs.injective
   (fun i u hu=>(spec i u hu).face)
   (fun _ hu hn=>((memW.mp hu).resolve_right hn).1) advance
  covers:=?_
 },?_⟩
 ·intro r
  rcases s.covers r with ha | ⟨v,hv,hrv⟩
  ·exact Or.inl (Or.inl ha)
  by_cases h:v∈ Γ
  ·by_cases hx:r.tgt∈ X
   ·exact Or.inl (Or.inr hx)
   have diff:natToInt r.tgt∈ zImage E \ zImage X:=
    ⟨liftMem.mpr (inEnvelope.mpr ⟨v,h,runEnvelope hrv⟩),fun hz=>hx (liftMem.mp hz)⟩
   rw [← hs.covers] at diff
   obtain ⟨i,hi⟩:=Set.mem_iUnion.mp diff
   obtain ⟨u,hu,hru⟩:=cover i r ⟨v,h,hrv⟩ hi
   exact Or.inr ⟨u,memW.mpr (Or.inr ⟨i,hu⟩),hru⟩
  ·exact Or.inr ⟨v,memW.mpr (Or.inl ⟨hv,h⟩),hrv⟩
 ·have liftPath {u v} (p:NodePath Γ u v):NodePath s.nodes u v:=
   (zza7 (P:=fun _=>True) (fun _ h _=>hΓ.subset h)
    (fun _ _ _ _ _ _=>True.intro) p True.intro).2
  have bound:w.cone.dim≤ d:=by
   calc
    _≤ Module.finrank ℚ (Fin d→ ℚ):=Submodule.finrank_le w.cone.span
    _=d:=Module.finrank_fin_fun ℚ
  apply replaceNodes_lt bound hΓ.nonempty hΓ.subset
  ·intro v hv
   exact congrArg RatCone.dim (s.homogeneous v w (liftPath (hΓ.connected v hv w hw))
    (liftPath (hΓ.connected w hw v hv)))
  ·intro u hu
   obtain ⟨i,hi⟩:=memU.mp hu
   have node:=spec i u hi
   have proper:fs.face i≠ coneOf Q:=by
    intro he
    have hx:=node.base_mem
    simpa [hs.full_empty cofinal i he] using hx
   rw [node.face]
   apply lt_of_lt_of_le (zz95 (fs.isFace i) proper)
   have sub:(coneOf Q:Set (QVec d))⊆(w.cone:Set (QVec d)):=
    fun _ hx=>cones w hw hx
   exact Submodule.finrank_mono (Submodule.span_mono sub)
end BvasReach.M4
end
section
namespace BvasReach.M4
open BranchingVAS
theorem zz35 {d:ℕ} (b:Bvas d) (Φ:Set (NVec d))
    (hΦ:IsSemilinearSet Φ) (hr:ReachSet b⊆ Φ):
    ∃ I:Set (NVec d),IsSemilinearSet I∧ IsInductive b I∧ I⊆ Φ:=by
  classical
  let Goal:Prop:=
    ∃ I:Set (NVec d),IsSemilinearSet I∧ IsInductive b I∧ I⊆ Φ
  have descend (W:Finset (DirectedIRun b)):
      ∀ s:SafetyWitness b Φ,s.nodes=W→ Goal:=by
    induction W using (zz6w (b:=b)).induction with
    | h W ih =>
      intro s hs
      by_cases he:s.nodes = ∅
      · exact ⟨s.attractor,s.semilinear,zz64 s he,s.safe⟩
      · obtain ⟨t,ht⟩:=zz92 s hΦ hr (Finset.nonempty_iff_ne_empty.mpr he)
        exact ih t.nodes (hs ▸ ht) t rfl
  obtain ⟨s,_⟩:=zz72 b Φ
  exact descend s.nodes s rfl
theorem zz4q (d:ℕ) (b:Bvas d) (t:ZVec d)
    (ht:¬ b.Reachable t):
    ∃ I:Set (NVec d),IsSemilinearSet I∧ IsInductive b I ∧
      ∀ w∈ I,toZ w≠ t:=by
  classical
  by_cases ht0:0≤ t
  · let c:NVec d:=toN t
    have hc:toZ c=t:=toZ_toN ht0
    have hsafe:ReachSet b⊆({c}:Set (NVec d))ᶜ:=by
      intro w hw
      change w≠ c
      intro hwc
      have hreach:=mem_reachSet_iff_reachable.mp hw
      exact ht (by simpa only [hwc,hc] using hreach)
    obtain ⟨I,hsl,hi,hsub⟩:=
      zz35 b ({c}:Set (NVec d))ᶜ
        (IsSemilinearSet.singleton c).compl hsafe
    refine ⟨I,hsl,hi,?_⟩
    intro w hw he
    have hne:w≠ c:=hsub hw
    exact hne (toZ_injective (he.trans hc.symm))
  ·
    refine ⟨Set.univ,IsSemilinearSet.univ,?_,?_⟩
    · exact (zz2i (attractor_univ b)).2 (fun _ _=>Set.mem_univ _)
    · intro w _ he
      exact ht0 (he ▸ toZ_nonneg w)
theorem theorem33:BvasReach.Theorem33:=
 zz4q
end BvasReach.M4
end
theorem OMA.solution:type_of% @BranchingVAS.reachability_decidable:=
 BvasReach.zz22 BvasReach.M4.theorem33