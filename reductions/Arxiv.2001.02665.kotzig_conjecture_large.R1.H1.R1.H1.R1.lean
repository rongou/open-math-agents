import OMAReductions.R_Arxiv_2001_02665_kotzig_conjecture_large_R1_H1_R1
import Mathlib

/-!
# Splitting the leaf case at the random partial embedding

H1 embeds the core while preserving random vertex and colour pools.
H2 completes any such embedding with sufficiently many available edges of each colour.
These are the two stages of Case A in Montgomery, Pokrovskiy and Sudakov.
-/
namespace OMA.R_Arxiv_2001_02665_kotzig_conjecture_large_R1_H1_R1_H1_R1
open Filter Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
 ∀ᶠ n:ℕ in atTop,
 let d:=2^Nat.sqrt (Nat.log 2 n)
 let m:=n/d^6
 let A:=Fin (n+1)
 let B:=Fin (2*n+1)
 let F:=Fin n
 ∀ (T:SimpleGraph A) [DecidableRel T.Adj],
 T.IsTree→n/100<(univ.filter fun w=>¬(T.degree w=1∧∃ v,T.Adj v w∧d^4≤(univ.filter fun u=>T.Adj v u∧T.degree u=1).card)).card→
 (∃ S:Finset A,m≤S.card∧(∀ x∈S,T.degree x=1)∧∀ x∈S,∀ y∈S,x≠y→¬T.Adj x y∧∀ z,¬(T.Adj x z∧T.Adj y z))→
 ∃ (hn:0<n) (c:B→B→F), (∀ x,c x x=⟨0,hn⟩)∧ (∀ x y i,x≠y→(c x y=i ↔ y∈({x+⟨i.val+1,by omega⟩,x-⟨i.val+1,by omega⟩}:Finset B)))∧
 ∃ (Q:Finset A),let K:=univ \ Q
 ∃ p:Q ↪ ↥K,Q.card=m∧(∀ x:Q,T.Adj x (p x)∧∀ z,T.Adj x z→z=(p x).val)∧(T.induce (K:Set A)).IsTree∧
 ∃ (Ω:Type) (inst:Fintype Ω) (w:Ω→ℝ) (V:Ω→B→Bool) (C:Ω→F→Bool) (W:Ω→F ⊕ B→Bool) (f:Ω→↥K ↪ B),
 letI := inst
 let law:=(fun (X:Type) [Fintype X] [DecidableEq X] (U:Ω→X→Bool) (r:ℝ)=>∀ E:(X→Bool)→Prop,
   (∑ i,if E (U i) then w i else 0)=∑ t:X→Bool,if E t then ∏ x,if t x then r else 1-r else 0)
 let q:=1/(d:ℝ)^20
 let Z:=fun i=>univ.filter fun x=>W i (.inr x)
 (∀ i,0≤w i)∧law B V (1/4800)∧law F C ((1-1/(4800*16384))*(((m:ℝ)-1)/n))∧law (F ⊕ B) W (q/2)∧
 (∀ i,Disjoint (univ.filter (V i ·)) (Z i)∧Disjoint (univ.filter (C i ·)) (univ.filter fun x=>W i (.inl x)))∧
 (∑ i,if ¬(
   ((∀ ⦃a b u v:K⦄,T.Adj a b→T.Adj u v→c (f i a) (f i b)=c (f i u) (f i v)→(a=u∧b=v)∨(a=v∧b=u))∧
   (∀ a,f i a∈univ \ ((univ.filter (V i ·)) ∪ Z i))∧
   (∀ a b:K,T.Adj a b→c (f i a) (f i b)∈univ \ ((univ.filter (C i ·)) ∪ (univ.filter fun x=>W i (.inl x)))))∧
   ∀ j,q/(16*((d^128:ℕ):ℝ)^6)*n≤(((((univ.filter fun a:K=>a.val∈(univ.image fun x:Q=>(p x).val)).image (f i)) ×ˢ Z i).filter fun e=>e.1≠e.2∧c e.1 e.2=j).card:ℝ))
   then w i else 0)≤1/3

def H2 : Prop :=
 ∀ᶠ n:ℕ in atTop,
 let d:=2^Nat.sqrt (Nat.log 2 n)
 let m:=n/d^6
 let A:=Fin (n+1)
 let B:=Fin (2*n+1)
 let F:=Fin n
 ∀ (T:SimpleGraph A) [DecidableRel T.Adj],
 (
 ∃ (hn:0<n) (c:B→B→F), (∀ x,c x x=⟨0,hn⟩)∧ (∀ x y i,x≠y→(c x y=i ↔ y∈({x+⟨i.val+1,by omega⟩,x-⟨i.val+1,by omega⟩}:Finset B)))∧
 ∃ (Q:Finset A),let K:=univ \ Q
 ∃ p:Q ↪ ↥K,Q.card=m∧(∀ x:Q,T.Adj x (p x)∧∀ z,T.Adj x z→z=(p x).val)∧(T.induce (K:Set A)).IsTree∧
 ∃ (Ω:Type) (inst:Fintype Ω) (w:Ω→ℝ) (V:Ω→B→Bool) (C:Ω→F→Bool) (W:Ω→F ⊕ B→Bool) (f:Ω→↥K ↪ B),
 letI := inst
 let law:=(fun (X:Type) [Fintype X] [DecidableEq X] (U:Ω→X→Bool) (r:ℝ)=>∀ E:(X→Bool)→Prop,
   (∑ i,if E (U i) then w i else 0)=∑ t:X→Bool,if E t then ∏ x,if t x then r else 1-r else 0)
 let q:=1/(d:ℝ)^20
 let Z:=fun i=>univ.filter fun x=>W i (.inr x)
 (∀ i,0≤w i)∧law B V (1/4800)∧law F C ((1-1/(4800*16384))*(((m:ℝ)-1)/n))∧law (F ⊕ B) W (q/2)∧
 (∀ i,Disjoint (univ.filter (V i ·)) (Z i)∧Disjoint (univ.filter (C i ·)) (univ.filter fun x=>W i (.inl x)))∧
 (∑ i,if ¬(
   ((∀ ⦃a b u v:K⦄,T.Adj a b→T.Adj u v→c (f i a) (f i b)=c (f i u) (f i v)→(a=u∧b=v)∨(a=v∧b=u))∧
   (∀ a,f i a∈univ \ ((univ.filter (V i ·)) ∪ Z i))∧
   (∀ a b:K,T.Adj a b→c (f i a) (f i b)∈univ \ ((univ.filter (C i ·)) ∪ (univ.filter fun x=>W i (.inl x)))))∧
   ∀ j,q/(16*((d^128:ℕ):ℝ)^6)*n≤(((((univ.filter fun a:K=>a.val∈(univ.image fun x:Q=>(p x).val)).image (f i)) ×ˢ Z i).filter fun e=>e.1≠e.2∧c e.1 e.2=j).card:ℝ))
   then w i else 0)≤1/3) →
 ∃ g:A ↪ B,∀ a b u v,T.Adj a b→T.Adj u v→
   (g a-g b=g u-g v∨g a-g b=g v-g u)→(a=u∧b=v)∨(a=v∧b=u)

theorem main : H1 → H2 → OMA.R_Arxiv_2001_02665_kotzig_conjecture_large_R1_H1_R1.H1 := by
  intro near finish
  unfold H1 at near
  unfold H2 at finish
  unfold OMA.R_Arxiv_2001_02665_kotzig_conjecture_large_R1_H1_R1.H1
  filter_upwards [near, finish] with n h₁ h₂
  intro T dec tree large leaves
  exact h₂ T (h₁ T tree large leaves)
end OMA.R_Arxiv_2001_02665_kotzig_conjecture_large_R1_H1_R1_H1_R1
