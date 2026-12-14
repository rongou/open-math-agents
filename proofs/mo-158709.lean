import OMAStatements.S_mo_158709
import Mathlib
open OMA.S_mo_158709 Letter
namespace Counter
def P : Tree := fun _ => p
def A : Tree := fun n => if n%2=0 then a else b
def B : Tree := fun n => if n%2=0 then b else a
def Q : Tree := fun n => if n=0 then a else p
def Step (R : Tree → Tree → Prop) (x y : Tree) := ∃ (n : ℕ) (u v : Term n) (s t : Fin n → Tree), u.1 ≠ [] ∧ v.1 ≠ [] ∧ x = plug u s ∧ y = plug v t ∧ (∀ z, value u z = value v z) ∧ ∀ i, R (s i) (t i)
theorem step {R : Tree → Tree → Prop} {x y w d s t} (hw : w ≠ []) (hd : d ≠ []) (hx : x = plug (n:=1) (w,0) (fun _ => s)) (hy : y = plug (n:=1) (d,0) (fun _ => t)) (h : cost w = cost d) (hr : R s t) : Step R x y :=
  ⟨1,(w,0),(d,0),_,_,hw,hd,hx,hy,fun z => congrArg (· + z 0) h,fun _ => hr⟩
theorem selfStep {R : Tree → Tree → Prop} (h : ∀ x, R x x) (x : Tree) : Step R x x := by
  have e : x = plug (n:=1) ([x 0],0) (fun _ i => x (i+1)) := by funext i; cases i <;> rfl
  exact step (by simp) (by simp) e e rfl (h _)
theorem revStep {R : Tree → Tree → Prop} (hs : ∀ {x y}, R x y → R y x) {x y} (h : Step R x y) : Step R y x := by
  obtain ⟨n,u,v,s,t,hu,hv,hx,hy,he,hr⟩ := h
  exact ⟨n,v,u,t,s,hv,hu,hy,hx,fun z => (he z).symm,fun i => hs (hr i)⟩
theorem ep : P = plug (n:=1) ([p],0) (fun _ => P) := by funext i; cases i <;> rfl
theorem eqQ : Q = plug (n:=1) ([a],0) (fun _ => P) := by funext i; cases i <;> rfl
theorem ea : A = plug (n:=1) ([a],0) (fun _ => B) := by
  funext i; cases i with
  | zero => rfl
  | succ i => simp [plug,A,B]; split <;> split <;> (first | rfl | omega)
theorem eab : A = plug (n:=1) ([a,b],0) (fun _ => A) := by
  funext i; match i with | 0|1 => rfl | i+2 => show (if (i+1+1)%2=0 then a else b) = (if i%2=0 then a else b); rw [show (i+1+1)%2=i%2 by omega]
theorem eba : B = plug (n:=1) ([b,a],0) (fun _ => B) := by
  funext i; match i with | 0|1 => rfl | i+2 => show (if (i+1+1)%2=0 then b else a) = (if i%2=0 then b else a); rw [show (i+1+1)%2=i%2 by omega]
def R (x y : Tree) := x=y ∨ x=P ∧ y=A ∨ x=A ∧ y=P
theorem rOK : Admissible R := by
  have eqv : Equivalence R := by constructor <;> unfold R <;> grind
  refine ⟨eqv, ?_⟩
  intro x y h
  have f : Step R P A := step (by simp) (by simp) ep eab rfl (Or.inr (Or.inl ⟨rfl,rfl⟩) : R P A)
  rcases h with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · subst y; exact selfStep eqv.refl _
  · exact f
  · exact revStep eqv.symm f
def S (x y : Tree) := x=y ∨ x=A ∧ y=Q ∨ x=Q ∧ y=A ∨ x=B ∧ y=P ∨ x=P ∧ y=B
theorem sOK : Admissible S := by
  have ab : A ≠ B := fun h => by have := congrFun h 0; contradiction
  have ap : A ≠ P := fun h => by have := congrFun h 0; contradiction
  have qb : Q ≠ B := fun h => by have := congrFun h 0; contradiction
  have qp : Q ≠ P := fun h => by have := congrFun h 0; contradiction
  have eqv : Equivalence S := by constructor <;> unfold S <;> grind
  refine ⟨eqv, ?_⟩
  intro x y h
  have bp : S B P := by unfold S; tauto
  have g : Step S B P := step (by simp) (by simp) eba ep rfl bp
  have f : Step S A Q := step (by simp) (by simp) ea eqQ rfl bp
  rcases h with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · subst y; exact selfStep eqv.refl _
  · exact f
  · exact revStep eqv.symm f
  · exact g
  · exact revStep eqv.symm g
theorem prefixCost (w : List Letter) (h : ∀ i (hi : i < w.length), w[i] = p) : cost w = 2*w.length := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have hc : c = p := h 0 (by simp)
    have ht := ih (fun i hi => h (i+1) (by simpa using hi))
    subst hc; simp [cost,weight] at ht ⊢; omega
end Counter
open Counter
theorem OMA.solution : type_of% @OMA.S_mo_158709.main := by
  rintro ⟨G,hG,top⟩
  have pa := top R rOK P A (by unfold R; tauto)
  have aq := top S sOK A Q (by unfold S; tauto)
  obtain ⟨n,⟨w,i⟩,⟨d,j⟩,s,t,hw,hd,hx,hy,he,_⟩ := hG.2 _ _ (hG.1.trans pa aq)
  have cw := prefixCost w (fun k hk => by simpa [plug,hk,P] using (congrFun hx k).symm)
  cases d with
  | nil => simp at hd
  | cons c d =>
    have hc := congrFun hy 0
    change a = c at hc
    subst c
    have cd := prefixCost d (fun k hk => by simpa [plug,Q,hk] using (congrFun hy (k+1)).symm)
    have e := he (fun _ => 0)
    change cost w + 0 = (1 + cost d) + 0 at e
    omega
